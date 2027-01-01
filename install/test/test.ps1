# Installer checks for Windows x86-64. Needs python for the local release server.
# usage: test.ps1 -OldArchive PATH -NewArchive PATH
param(
    [string]$OldArchive = $env:FORTIS_TEST_OLD,
    [string]$NewArchive = $env:FORTIS_TEST_NEW,
    [string]$ReleaseArchive = $env:FORTIS_TEST_RELEASE,
    [string]$ReleaseVersion = $env:FORTIS_TEST_RELEASE_VERSION
)

$ErrorActionPreference = 'Stop'
if (-not $OldArchive) { $OldArchive = $env:FORTIS_TEST_OLD }
if (-not $NewArchive) { $NewArchive = $env:FORTIS_TEST_NEW }
if (-not $OldArchive -or -not (Test-Path -LiteralPath $OldArchive)) {
    Write-Error "usage: test.ps1 -OldArchive PATH -NewArchive PATH"
    exit 2
}
if (-not $NewArchive -or -not (Test-Path -LiteralPath $NewArchive)) {
    Write-Error "usage: test.ps1 -OldArchive PATH -NewArchive PATH"
    exit 2
}

$Here = $PSScriptRoot
$Root = (Resolve-Path (Join-Path $Here '..\..')).Path
$InstallPs1 = Join-Path $Root 'install\install.ps1'
$ServerPy = Join-Path $Here 'server.py'

$Python = $null
foreach ($candidate in @('python', 'python3')) {
    $cmd = Get-Command $candidate -ErrorAction SilentlyContinue
    if ($cmd) { $Python = $cmd.Source; break }
}
if (-not $Python) {
    Write-Error 'python is needed for the local test server'
    exit 2
}

$HostExe = (Get-Process -Id $PID).Path
$BaseWork = $env:FORTIS_TEST_WORK
if (-not $BaseWork) { $BaseWork = $env:TEMP }
$Work = Join-Path $BaseWork ('fortis-install-test-' + [Guid]::NewGuid().ToString('N'))
[void][System.IO.Directory]::CreateDirectory($Work)
$Keep = $env:FORTIS_TEST_KEEP -eq '1'

$CyrillicHome = -join @(0x0414, 0x043E, 0x043C, 0x20, 0x0441, 0x20, 0x043F, 0x0440, 0x043E, 0x0431, 0x0435, 0x043B, 0x0430, 0x043C, 0x0438 | ForEach-Object { [char]$_ })
$TestHome = Join-Path $Work $CyrillicHome
[void][System.IO.Directory]::CreateDirectory($TestHome)

$ServerRoot = Join-Path $Work 'server'
[void][System.IO.Directory]::CreateDirectory($ServerRoot)
$ServerLog = Join-Path $Work 'server.log'
$PortFile = Join-Path $Work 'port'
$ServerProc = $null
$Script:Pass = 0
$Script:Fail = 0
$Script:LastCode = 1
$Script:LastOut = ''
$Script:LastErr = ''

$Archive = 'fortis-x86_64-pc-windows-msvc.zip'
$VOld = '0.9.1'
$VNew = '0.9.2'
$VBadSum = '0.9.3'
$VCut = '0.9.4'
$VWrong = '0.9.5'
$RealPathBefore = $null
$RealKindBefore = $null
$RealKey = 'HKCU:\Environment'
$TestKey = 'HKCU:\Software\FortisInstallTest'

function Save-RealPath {
    $key = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey('Environment', $false)
    if ($null -eq $key) { return }
    try {
        if ($key.GetValueNames() -contains 'Path') {
            $script:RealKindBefore = $key.GetValueKind('Path')
            $script:RealPathBefore = [string]$key.GetValue('Path', $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        }
    } finally { $key.Close() }
}

function Assert-RealPathUnchanged {
    $key = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey('Environment', $false)
    if ($null -eq $key) { return }
    try {
        $raw = $null
        $kind = $null
        if ($key.GetValueNames() -contains 'Path') {
            $kind = $key.GetValueKind('Path')
            $raw = [string]$key.GetValue('Path', $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        }
        if ($raw -eq $script:RealPathBefore -and $kind -eq $script:RealKindBefore) {
            Ok 'real user PATH in the registry is unchanged'
        } else {
            Bad 'real user PATH in the registry changed!'
        }
    } finally { $key.Close() }
}

function Ok([string]$message) {
    $Script:Pass++
    Write-Output ("PASS: " + $message)
}

function Bad([string]$message) {
    $Script:Fail++
    [Console]::Error.WriteLine("FAIL: " + $message)
}

function Expect-True([bool]$condition, [string]$message) {
    if ($condition) { Ok $message } else { Bad $message }
}

function Expect-Code([int]$expected, [string]$label) {
    if ($Script:LastCode -eq $expected) {
        Ok $label
    } else {
        Bad ("$label (exit $($Script:LastCode), expected $expected; out='$($Script:LastOut)'; err='$($Script:LastErr)')")
    }
}

function Expect-Contains([string]$text, [string]$needle, [string]$label) {
    if ($text.Contains($needle)) { Ok $label } else { Bad ("$label (missing '$needle' in '$text')") }
}

function Expect-Equal([string]$actual, [string]$expected, [string]$label) {
    if ($actual -eq $expected) { Ok $label } else { Bad ("$label (got '$actual', expected '$expected')") }
}

function ConvertTo-ArgString([string[]]$arguments) {
    $parts = @()
    foreach ($a in $arguments) {
        if ($null -eq $a) { continue }
        if ($a.Length -eq 0) { $parts += '""'; continue }
        if ($a -notmatch '[\s"]') { $parts += $a; continue }
        $s = $a -replace '(\\*)"', '$1$1\"'
        $s = $s -replace '(\\+)$', '$1$1'
        $parts += '"' + $s + '"'
    }
    return ($parts -join ' ')
}

function Invoke-Captured {
    param(
        [Parameter(Mandatory = $true)][string]$Exe,
        [string[]]$Arguments = @(),
        [hashtable]$Env = @{},
        [string[]]$Unset = @(),
        [string]$WorkDir = $null
    )
    $saved = @{}
    $names = @()
    foreach ($k in $Env.Keys) { $names += $k }
    foreach ($k in $Unset) { $names += $k }
    foreach ($k in ($names | Select-Object -Unique)) {
        $saved[$k] = [Environment]::GetEnvironmentVariable($k, 'Process')
    }
    try {
        foreach ($k in $Unset) { [Environment]::SetEnvironmentVariable($k, $null, 'Process') }
        foreach ($k in $Env.Keys) { [Environment]::SetEnvironmentVariable($k, [string]$Env[$k], 'Process') }
        $psi = New-Object System.Diagnostics.ProcessStartInfo
        $psi.FileName = $Exe
        $psi.Arguments = ConvertTo-ArgString $Arguments
        $psi.UseShellExecute = $false
        $psi.RedirectStandardOutput = $true
        $psi.RedirectStandardError = $true
        $psi.RedirectStandardInput = $true
        $psi.CreateNoWindow = $true
        $psi.StandardOutputEncoding = [System.Text.UTF8Encoding]::new($false)
        $psi.StandardErrorEncoding = [System.Text.UTF8Encoding]::new($false)
        if ($WorkDir) { $psi.WorkingDirectory = $WorkDir }
        $proc = New-Object System.Diagnostics.Process
        $proc.StartInfo = $psi
        [void]$proc.Start()
        $proc.StandardInput.Close()
        $stdout = $proc.StandardOutput.ReadToEnd()
        $stderr = $proc.StandardError.ReadToEnd()
        $proc.WaitForExit()
        $Script:LastCode = $proc.ExitCode
        $Script:LastOut = $stdout.TrimEnd("`r", "`n")
        $Script:LastErr = $stderr.TrimEnd("`r", "`n")
    } finally {
        foreach ($k in $saved.Keys) { [Environment]::SetEnvironmentVariable($k, $saved[$k], 'Process') }
    }
}

function Start-Captured {
    param(
        [Parameter(Mandatory = $true)][string]$Exe,
        [string[]]$Arguments = @(),
        [hashtable]$Env = @{},
        [string[]]$Unset = @()
    )
    $saved = @{}
    $names = @()
    foreach ($k in $Env.Keys) { $names += $k }
    foreach ($k in $Unset) { $names += $k }
    foreach ($k in ($names | Select-Object -Unique)) {
        $saved[$k] = [Environment]::GetEnvironmentVariable($k, 'Process')
    }
    try {
        foreach ($k in $Unset) { [Environment]::SetEnvironmentVariable($k, $null, 'Process') }
        foreach ($k in $Env.Keys) { [Environment]::SetEnvironmentVariable($k, [string]$Env[$k], 'Process') }
        $psi = New-Object System.Diagnostics.ProcessStartInfo
        $psi.FileName = $Exe
        $psi.Arguments = ConvertTo-ArgString $Arguments
        $psi.UseShellExecute = $false
        $psi.RedirectStandardOutput = $true
        $psi.RedirectStandardError = $true
        $psi.RedirectStandardInput = $true
        $psi.CreateNoWindow = $true
        $psi.StandardOutputEncoding = [System.Text.UTF8Encoding]::new($false)
        $psi.StandardErrorEncoding = [System.Text.UTF8Encoding]::new($false)
        $proc = New-Object System.Diagnostics.Process
        $proc.StartInfo = $psi
        [void]$proc.Start()
        $proc.StandardInput.Close()
        return $proc
    } finally {
        foreach ($k in $saved.Keys) { [Environment]::SetEnvironmentVariable($k, $saved[$k], 'Process') }
    }
}

function Invoke-Installer {
    param([hashtable]$Env = @{}, [string[]]$Unset = @(), [string]$WorkDir = $null)
    $all = @{}
    foreach ($k in $Env.Keys) { $all[$k] = $Env[$k] }
    if (-not $all.ContainsKey('FORTIS_NO_MODIFY_PATH')) { $all['FORTIS_NO_MODIFY_PATH'] = '1' }
    Invoke-Captured -Exe $HostExe -Arguments @('-NoProfile', '-ExecutionPolicy', 'Bypass', '-File', $InstallPs1) -Env $all -Unset $Unset -WorkDir $WorkDir
}

function Invoke-Update {
    param([string[]]$Arguments = @(), [hashtable]$Env = @{}, [string[]]$Unset = @(), [string]$HomeDir = $null)
    if (-not $HomeDir) { $HomeDir = $TestHome }
    $all = @{ FORTIS_RELEASES = $Base; FORTIS_NO_MODIFY_PATH = '1'; HOME = $HomeDir; USERPROFILE = $HomeDir }
    foreach ($k in $Env.Keys) { $all[$k] = $Env[$k] }
    $exe = Join-Path $HomeDir '.fortis\bin\fortis.exe'
    Invoke-Captured -Exe $exe -Arguments (@('update') + $Arguments) -Env $all -Unset $Unset
}

function Start-Update {
    param([string[]]$Arguments = @(), [string]$HomeDir = $null)
    if (-not $HomeDir) { $HomeDir = $TestHome }
    $exe = Join-Path $HomeDir '.fortis\bin\fortis.exe'
    $all = @{ FORTIS_RELEASES = $Base; FORTIS_NO_MODIFY_PATH = '1'; HOME = $HomeDir; USERPROFILE = $HomeDir }
    Start-Captured -Exe $exe -Arguments (@('update') + $Arguments) -Env $all
}

function Clear-Log {
    Start-Sleep -Milliseconds 150
    [System.IO.File]::WriteAllText($ServerLog, '')
}

function Read-Log {
    Start-Sleep -Milliseconds 150
    if (Test-Path -LiteralPath $ServerLog) { return [System.IO.File]::ReadAllText($ServerLog) }
    return ''
}

function Get-MarkerCount([string]$path) {
    if (-not (Test-Path -LiteralPath $path)) { return 0 }
    $lines = [System.IO.File]::ReadAllLines($path)
    return @($lines | Where-Object { $_ -like '*# added by fortis installer*' }).Count
}

function Check-Clean {
    param([string]$expected, [string]$label, [switch]$AllowExeBackup)
    $exe = Join-Path $TestHome '.fortis\bin\fortis.exe'
    Invoke-Captured -Exe $exe -Arguments @('--version') -Env @{ HOME = $TestHome; USERPROFILE = $TestHome }
    if ($Script:LastCode -eq 0 -and $Script:LastOut -eq ("fortis " + $expected)) {
        Ok ($label + ': version is ' + $expected)
    } else {
        Bad ($label + ": expected fortis $expected, got exit $($Script:LastCode) out='$($Script:LastOut)' err='$($Script:LastErr)'")
    }
    $fortisDir = Join-Path $TestHome '.fortis'
    $left = @()
    if (Test-Path -LiteralPath $fortisDir) {
        $items = Get-ChildItem -LiteralPath $fortisDir -Recurse -Force -ErrorAction SilentlyContinue
        foreach ($item in $items) {
            $name = $item.Name
            if ($name -like '.tmp*' -or $name -eq '.lock') {
                $left += $item.FullName
            } elseif ($name -like '*.fortis-old') {
                if ($AllowExeBackup -and $name -eq 'fortis.exe.fortis-old' -and $item.DirectoryName -ieq (Join-Path $fortisDir 'bin')) {
                    continue
                }
                $left += $item.FullName
            }
        }
    }
    if ($left.Count -eq 0) {
        Ok ($label + ': no temporary files remain')
    } else {
        Bad ($label + ': temporary files remain: ' + ($left -join ', '))
    }
}

function Make-Sums([string]$dir, [string]$name) {
    $hash = (Get-FileHash -LiteralPath (Join-Path $dir $name) -Algorithm SHA256).Hash.ToLowerInvariant()
    [System.IO.File]::WriteAllText((Join-Path $dir 'SHA256SUMS'), "$hash  $name`n")
}

function Make-Release([string]$version, [string]$source) {
    $dir = Join-Path $ServerRoot ("releases\download\v" + $version)
    [void][System.IO.Directory]::CreateDirectory($dir)
    $target = Join-Path $dir $Archive
    Copy-Item -LiteralPath $source -Destination $target -Force
    Make-Sums $dir $Archive
}

function Remove-FortisState {
    if ($ServerProc -and -not $ServerProc.HasExited) {
        try { Stop-Process -Id $ServerProc.Id -Force -ErrorAction SilentlyContinue } catch { }
    }
    try { Remove-Item -LiteralPath $TestKey -Recurse -Force -ErrorAction SilentlyContinue } catch { }
    if ($Keep) {
        Write-Output ("work kept in " + $Work)
    } else {
        try { Remove-Item -LiteralPath $Work -Recurse -Force -ErrorAction SilentlyContinue } catch { }
    }
}

try {
    Save-RealPath
    $ctlr = [Microsoft.Win32.Registry]::CurrentUser.CreateSubKey('Software\FortisInstallTest')
    $ctlr.Close()

    $homeOld = $env:HOME
    $env:HOME = $TestHome
    $env:USERPROFILE = $TestHome

    $serverArgs = @(
        '-u', $ServerPy,
        '--root', $ServerRoot,
        '--port-file', $PortFile,
        '--log', $ServerLog
    )
    $ServerProc = Start-Process -FilePath $Python -ArgumentList ($serverArgs | ForEach-Object { if ($_ -match '\s') { '"' + $_ + '"' } else { $_ } }) -PassThru -WindowStyle Hidden
    $tries = 0
    while (-not (Test-Path -LiteralPath $PortFile) -or -not ([System.IO.File]::ReadAllText($PortFile).Trim())) {
        $tries++
        if ($tries -gt 100) { throw 'server did not start' }
        Start-Sleep -Milliseconds 100
    }
    $Port = [System.IO.File]::ReadAllText($PortFile).Trim()
    $Base = 'http://127.0.0.1:' + $Port
    $env:FORTIS_RELEASES = $Base
    $env:FORTIS_NO_MODIFY_PATH = '1'
    foreach ($name in @('FORTIS_CURRENT', 'FORTIS_VERSION', 'FORTIS_LLVM_BIN', 'LLVM_SYS_211_PREFIX', 'FORTIS_OPT')) {
        [Environment]::SetEnvironmentVariable($name, $null, 'Process')
    }

    $latestDir = Join-Path $ServerRoot 'releases\latest\download'
    [void][System.IO.Directory]::CreateDirectory($latestDir)
    Copy-Item -LiteralPath $InstallPs1 -Destination (Join-Path $latestDir 'install.ps1') -Force
    Make-Release $VOld $OldArchive
    Make-Release $VNew $NewArchive
    Make-Release $VBadSum $NewArchive
    Make-Release $VCut $NewArchive
    Make-Release $VWrong $OldArchive
    $zero = ('0' * 64)
    $badDir = Join-Path $ServerRoot ("releases\download\v" + $VBadSum)
    [System.IO.File]::WriteAllText((Join-Path $badDir 'SHA256SUMS'), "$zero  $Archive`n")
    [System.IO.File]::WriteAllText((Join-Path $ServerRoot ("truncate-" + $VCut)), '1')
    [System.IO.File]::WriteAllText((Join-Path $ServerRoot 'latest.txt'), "$VOld`n")

    # ---- first installation -------------------------------------------------
    Clear-Log
    Invoke-Installer
    Expect-Code 0 'first installation'
    Expect-Contains $Script:LastOut 'installing fortis 0.9.1' 'first installation header'
    Expect-Contains $Script:LastOut 'downloading... ok' 'first installation downloading line'
    Expect-Contains $Script:LastOut 'checksum... ok' 'first installation checksum line'
    Expect-Contains $Script:LastOut 'updated to 0.9.1' 'first installation updated line'
    Expect-Contains $Script:LastOut ("changes: " + $Base + "/tag/v0.9.1") 'first installation changes line'
    Expect-Contains $Script:LastOut 'add this folder to PATH:' 'first installation PATH hint'
    Expect-Contains $Script:LastOut '.fortis\bin' 'first installation PATH hint names bin'
    $fortisDir = Join-Path $TestHome '.fortis'
    foreach ($rel in @('bin\fortis.exe', 'bin\fortis_runtime.lib', 'llvm\bin\opt.exe', 'llvm\bin\llc.exe', 'LICENSE-APACHE', 'LICENSE-MIT', 'LLVM-LICENSE.TXT')) {
        Expect-True (Test-Path -LiteralPath (Join-Path $fortisDir $rel)) ("first installation: $rel installed")
    }
    Check-Clean $VOld 'first installation'
    Expect-True (-not (Test-Path -LiteralPath (Join-Path $TestHome '.profile')) -and -not (Test-Path -LiteralPath (Join-Path $TestHome '.bashrc'))) 'FORTIS_NO_MODIFY_PATH=1 left shell profiles untouched'

    # ---- installation again: no second PATH entry ---------------------------
    Clear-Log
    Invoke-Installer
    Expect-Code 0 'installation again'
    Expect-Contains $Script:LastOut 'installing fortis 0.9.1' 'installation again header'
    Check-Clean $VOld 'installation again'

    # ---- installer latest message, nothing downloaded -----------------------
    Clear-Log
    Invoke-Installer -Env @{ FORTIS_CURRENT = $VOld }
    Expect-Code 0 'installer latest message'
    Expect-Equal $Script:LastOut ('fortis ' + $VOld + ' is the latest version') 'installer latest output'
    $log = Read-Log
    Expect-True (-not $log.Contains('/download/')) 'installer latest downloaded no archive'
    Check-Clean $VOld 'installer latest message'

    # ---- PATH function on the test registry key -----------------------------
    $installText = [System.IO.File]::ReadAllText($InstallPs1)
    $tokens = $null
    $parseErrors = $null
    $ast = [System.Management.Automation.Language.Parser]::ParseInput($installText, [ref]$tokens, [ref]$parseErrors)
    $funcs = $ast.FindAll({ param($node) $node -is [System.Management.Automation.Language.FunctionDefinitionAst] -and $node.Name -eq 'Set-FortisPath' }, $true)
    if (@($funcs).Count -ne 1) {
        Bad 'Set-FortisPath function not found in install.ps1'
    } else {
        . ([scriptblock]::Create(@($funcs)[0].Extent.Text))
        $key = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey('Software\FortisInstallTest', $true)
        $rawBefore = '%USERPROFILE%\Tools;C:\Keep A;D:\Keep B;E:\Last'
        $key.SetValue('Path', $rawBefore, [Microsoft.Win32.RegistryValueKind]::ExpandString)
        $dirOne = 'C:\Fortis Test\bin'
        Set-FortisPath -RegistryKey $TestKey -Directory $dirOne
        $rawAfter = [string]$key.GetValue('Path', $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        $kindAfter = $key.GetValueKind('Path')
        Expect-Equal $rawAfter ($rawBefore + ';' + $dirOne) 'PATH function appends once and keeps order'
        Expect-Equal $kindAfter.ToString() 'ExpandString' 'PATH function keeps ExpandString type'
        Expect-True ($rawAfter.Contains('%USERPROFILE%')) 'PATH function keeps %NAMES% unexpanded'
        Set-FortisPath -RegistryKey $TestKey -Directory $dirOne
        $rawAgain = [string]$key.GetValue('Path', $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        Expect-Equal $rawAgain $rawAfter 'PATH function never adds twice'
        $key.SetValue('Path', 'C:\One;D:\Two', [Microsoft.Win32.RegistryValueKind]::String)
        Set-FortisPath -RegistryKey $TestKey -Directory 'E:\Three'
        $szValue = [string]$key.GetValue('Path', $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        $szKind = $key.GetValueKind('Path')
        Expect-Equal $szValue 'C:\One;D:\Two;E:\Three' 'PATH function appends to REG_SZ'
        Expect-Equal $szKind.ToString() 'String' 'PATH function keeps REG_SZ type'
        $key.DeleteValue('Path')
        Set-FortisPath -RegistryKey $TestKey -Directory 'F:\Fresh'
        $freshValue = [string]$key.GetValue('Path', $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        Expect-Equal $freshValue 'F:\Fresh' 'PATH function creates a missing Path value'
        $key.Close()
    }

    # ---- update from old to new --------------------------------------------
    [System.IO.File]::WriteAllText((Join-Path $ServerRoot 'latest.txt'), "$VNew`n")
    $oldExe = Join-Path $TestHome '.fortis\bin\fortis.exe'
    $oldCopy = Join-Path $Work 'old-fortis.exe'
    Copy-Item -LiteralPath $oldExe -Destination $oldCopy -Force
    $oldHash = (Get-FileHash -LiteralPath $oldCopy -Algorithm SHA256).Hash
    Clear-Log
    Invoke-Update
    Expect-Code 0 'update from old to new'
    Expect-Contains $Script:LastOut 'fortis 0.9.1 -> 0.9.2' 'update old to new header'
    Expect-Contains $Script:LastOut 'downloading... ok' 'update old to new downloading line'
    Expect-Contains $Script:LastOut 'checksum... ok' 'update old to new checksum line'
    Expect-Contains $Script:LastOut 'updated to 0.9.2' 'update old to new updated line'
    Expect-Contains $Script:LastOut ("changes: " + $Base + "/tag/v0.9.2") 'update old to new changes line'
    Expect-Contains $Script:LastOut 'add this folder to PATH:' 'update old to new PATH hint'
    Check-Clean $VNew 'update from old to new' -AllowExeBackup
    $leftover = Join-Path $fortisDir 'bin\fortis.exe.fortis-old'
    if (Test-Path -LiteralPath $leftover) {
        $backupHash = (Get-FileHash -LiteralPath $leftover -Algorithm SHA256).Hash
        Expect-Equal $backupHash $oldHash 'renamed running fortis.exe is the old binary'
    }

    # ---- next installation removes the renamed fortis.exe -------------------
    Clear-Log
    Invoke-Installer
    Expect-Code 0 'reinstall removes stale fortis.exe backup'
    Expect-Contains $Script:LastOut 'installing fortis 0.9.2' 'reinstall header'
    Check-Clean $VNew 'reinstall removes stale fortis.exe backup'
    Expect-True (-not (Test-Path -LiteralPath $leftover)) 'stale fortis.exe.fortis-old removed'

    # ---- update on newest version downloads nothing -------------------------
    Clear-Log
    Invoke-Update
    Expect-Code 0 'update on newest'
    Expect-Equal $Script:LastOut ('fortis ' + $VNew + ' is the latest version') 'update on newest output'
    $log = Read-Log
    Expect-True (-not ($log.Contains($Archive) -or $log.Contains('SHA256SUMS'))) 'update on newest downloaded no archive'
    Check-Clean $VNew 'update on newest'

    # ---- update to named older version --------------------------------------
    Clear-Log
    Invoke-Update -Arguments @($VOld)
    Expect-Code 0 'update to named older version'
    Expect-Contains $Script:LastOut 'fortis 0.9.2 -> 0.9.1' 'update to older header'
    Expect-Contains $Script:LastOut 'updated to 0.9.1' 'update to older updated line'
    Expect-Contains $Script:LastOut ("changes: " + $Base + "/tag/v0.9.1") 'update to older changes line'
    Check-Clean $VOld 'update to named older version' -AllowExeBackup
    Clear-Log
    Invoke-Installer -Env @{ FORTIS_CURRENT = $VOld; FORTIS_VERSION = $VOld }
    Expect-Code 0 'cleanup after named older update'
    Check-Clean $VOld 'cleanup after named older update'

    # ---- failing updates keep the old version -------------------------------
    Clear-Log
    Invoke-Update -Arguments @('9.9.9')
    Expect-Code 1 'update to missing version'
    $errLines = @($Script:LastErr -split "`r?`n" | Where-Object { $_ -like 'error: *' })
    Expect-True ($errLines.Count -eq 1) 'update to missing version: one error line'
    Check-Clean $VOld 'update to missing version'

    Clear-Log
    Invoke-Update -Arguments @($VBadSum)
    Expect-Code 1 'wrong checksum'
    Expect-Contains $Script:LastErr 'checksum mismatch' 'wrong checksum error'
    Expect-True (@($Script:LastErr -split "`r?`n" | Where-Object { $_ -like 'error: *' }).Count -eq 1) 'wrong checksum: one error line'
    Check-Clean $VOld 'wrong checksum'

    Clear-Log
    Invoke-Update -Arguments @($VCut)
    Expect-Code 1 'download cut in half'
    Expect-Contains $Script:LastErr 'cannot download' 'cut download error'
    Expect-True (@($Script:LastErr -split "`r?`n" | Where-Object { $_ -like 'error: *' }).Count -eq 1) 'cut download: one error line'
    Check-Clean $VOld 'download cut in half'

    Clear-Log
    Invoke-Update -Arguments @($VWrong)
    Expect-Code 1 'archive with another version'
    Expect-Contains $Script:LastErr ("expected 'fortis " + $VWrong + "'") 'another version error'
    Expect-True (@($Script:LastErr -split "`r?`n" | Where-Object { $_ -like 'error: *' }).Count -eq 1) 'another version: one error line'
    Check-Clean $VOld 'archive with another version'

    # ---- no right to write, simulated by an open file that cannot be moved ----
    $binDir = Join-Path $fortisDir 'bin'
    $lockedPath = Join-Path $binDir 'fortis_runtime.lib'
    $lockStream = $null
    try {
        $lockStream = [System.IO.File]::Open($lockedPath, [System.IO.FileMode]::Open, [System.IO.FileAccess]::Read, [System.IO.FileShare]::Read)
        Clear-Log
        Invoke-Update -Arguments @($VNew)
        Expect-Code 1 'file locked against replacement'
        Expect-True (@($Script:LastErr -split "`r?`n" | Where-Object { $_ -like 'error: *' }).Count -eq 1) 'locked file: one error line'
    } catch {
        Bad ('harness error in locked file test: ' + $_.Exception.Message)
    } finally {
        if ($lockStream) { $lockStream.Dispose() }
    }
    Check-Clean $VOld 'file locked against replacement'

    # ---- a stale lock does not block ---------------------------------------
    $staleLock = Join-Path $fortisDir '.lock'
    [System.IO.File]::WriteAllText($staleLock, "999999")
    Clear-Log
    Invoke-Installer -Env @{ FORTIS_VERSION = $VOld }
    Expect-Code 0 'stale lock is cleared'
    Expect-True (-not (Test-Path -LiteralPath $staleLock)) 'stale lock removed'
    Check-Clean $VOld 'stale lock is cleared'

    # ---- second run at the same time ---------------------------------------
    [System.IO.File]::WriteAllText((Join-Path $ServerRoot 'delay'), "4`n")
    Clear-Log
    $first = Start-Update -Arguments @($VNew)
    $tries = 0
    while (-not (Test-Path -LiteralPath $staleLock)) {
        $tries++
        if ($tries -gt 100) { break }
        Start-Sleep -Milliseconds 50
    }
    Invoke-Update -Arguments @($VNew)
    Expect-Code 1 'second run at the same time'
    Expect-Contains $Script:LastErr 'another fortis installation is running' 'second run clear message'
    $firstOut = $first.StandardOutput.ReadToEnd()
    $firstErr = $first.StandardError.ReadToEnd()
    $first.WaitForExit()
    Remove-Item -LiteralPath (Join-Path $ServerRoot 'delay') -Force -ErrorAction SilentlyContinue
    if ($first.ExitCode -eq 0) { Ok 'first concurrent run finished' } else { Bad ("first concurrent run exit $($first.ExitCode) out='$firstOut' err='$firstErr'") }
    Check-Clean $VNew 'second run at the same time' -AllowExeBackup
    Clear-Log
    Invoke-Installer
    Expect-Code 0 'cleanup after concurrent update'
    Check-Clean $VNew 'cleanup after concurrent update'

    # ---- home folder with spaces and Cyrillic letters -----------------------
    Expect-True (Test-Path -LiteralPath $fortisDir) 'fortis directory under a home with spaces and Cyrillic letters exists'
    $verOut = & (Join-Path $fortisDir 'bin\fortis.exe') --version
    Expect-Equal ([string]$verOut) ('fortis ' + $VNew) 'home with spaces and Cyrillic letters works'

    # ---- check, run, build with bundled LLVM, PATH free of LLVM ------------
    $project = Join-Path $Work 'project'
    [void][System.IO.Directory]::CreateDirectory($project)
    $program = @(
        'main() {',
        '    xs as List<int> = [1, 2, 3];',
        '    total as mut int = 0;',
        '    for x in xs {',
        '        total += x;',
        '    }',
        '    print(total);',
        '}'
    ) -join "`n"
    $progFile = Join-Path $project 'prog.ft'
    [System.IO.File]::WriteAllText($progFile, $program + "`n")
    $restrictedPath = (Join-Path $fortisDir 'bin') + ';' + (Join-Path $env:SystemRoot 'System32')
    $fortisExe = Join-Path $fortisDir 'bin\fortis.exe'
    Invoke-Captured -Exe $fortisExe -Arguments @('check', $progFile) -Env @{ PATH = $restrictedPath; HOME = $TestHome; USERPROFILE = $TestHome } -Unset @('FORTIS_LLVM_BIN', 'LLVM_SYS_211_PREFIX') -WorkDir $project
    Expect-Code 0 'check with bundled LLVM'
    Expect-Equal $Script:LastOut 'ok' 'check output'
    Invoke-Captured -Exe $fortisExe -Arguments @('run', $progFile) -Env @{ PATH = $restrictedPath; HOME = $TestHome; USERPROFILE = $TestHome } -Unset @('FORTIS_LLVM_BIN', 'LLVM_SYS_211_PREFIX') -WorkDir $project
    Expect-Code 0 'run with bundled LLVM'
    Expect-Equal $Script:LastOut '6' 'run output'
    Invoke-Captured -Exe $fortisExe -Arguments @('build', $progFile) -Env @{ PATH = $restrictedPath; HOME = $TestHome; USERPROFILE = $TestHome } -Unset @('FORTIS_LLVM_BIN', 'LLVM_SYS_211_PREFIX') -WorkDir $project
    Expect-Code 0 'build with bundled LLVM'
    $built = Join-Path $project 'prog.exe'
    Expect-True (Test-Path -LiteralPath $built) 'built program exists'
    Invoke-Captured -Exe $built -Arguments @() -Env @{ HOME = $TestHome; USERPROFILE = $TestHome } -WorkDir $project
    Expect-Code 0 'built program runs'
    Expect-Equal $Script:LastOut '6' 'built program output'
    $builtBytes = [System.IO.File]::ReadAllBytes($built)
    $builtText = [System.Text.Encoding]::ASCII.GetString($builtBytes)
    Expect-True (-not $builtText.Contains('VCRUNTIME140.dll') -and -not $builtText.Contains('VCRUNTIME140_1.dll')) 'built program does not need VCRUNTIME140.dll'
    Remove-Item -LiteralPath $built -Force -ErrorAction SilentlyContinue
    Invoke-Captured -Exe $fortisExe -Arguments @('build', $progFile) -Env @{ PATH = $restrictedPath; HOME = $TestHome; USERPROFILE = $TestHome; FORTIS_LLVM_BIN = (Join-Path $fortisDir 'llvm\bin') } -Unset @('LLVM_SYS_211_PREFIX') -WorkDir $project
    Expect-Code 0 'build with FORTIS_LLVM_BIN'
    Invoke-Captured -Exe $built -Arguments @() -Env @{ HOME = $TestHome; USERPROFILE = $TestHome } -WorkDir $project
    Expect-Code 0 'FORTIS_LLVM_BIN built program runs'
    Expect-Equal $Script:LastOut '6' 'FORTIS_LLVM_BIN built program output'

    # ---- build without a linker says what to install ------------------------
    $noLinkHome = Join-Path $Work 'nolink-home'
    $emptyPf = Join-Path $Work 'empty-pf'
    $emptyPf86 = Join-Path $Work 'empty-pf86'
    [void][System.IO.Directory]::CreateDirectory($noLinkHome)
    [void][System.IO.Directory]::CreateDirectory($emptyPf)
    [void][System.IO.Directory]::CreateDirectory($emptyPf86)
    $sysOnly = Join-Path $env:SystemRoot 'System32'
    Invoke-Installer -Env @{
        HOME = $noLinkHome; USERPROFILE = $noLinkHome;
        ProgramFiles = $emptyPf; 'ProgramFiles(x86)' = $emptyPf86;
        PATH = $sysOnly; LIB = '';
        FORTIS_RELEASES = $Base
    } -Unset @('FORTIS_CURRENT', 'FORTIS_VERSION')
    Expect-Code 0 'install without a linker'
    Expect-Contains $Script:LastOut 'fortis build needs' 'no linker advice'
    Expect-Contains $Script:LastOut 'Visual Studio' 'no linker install advice'
    $noLinkExe = Join-Path $noLinkHome '.fortis\bin\fortis.exe'
    Invoke-Captured -Exe $noLinkExe -Arguments @('--version') -Env @{ HOME = $noLinkHome; USERPROFILE = $noLinkHome }
    Expect-Equal $Script:LastOut ('fortis ' + $VNew) 'no linker home installed'

    # ---- fortis update outside ~/.fortis refuses ----------------------------
    $elsewhere = Join-Path $Work 'elsewhere'
    [void][System.IO.Directory]::CreateDirectory($elsewhere)
    $outsideExe = Join-Path $elsewhere 'fortis.exe'
    Copy-Item -LiteralPath $fortisExe -Destination $outsideExe -Force
    Clear-Log
    Invoke-Captured -Exe $outsideExe -Arguments @('update') -Env @{ HOME = $TestHome; USERPROFILE = $TestHome; FORTIS_RELEASES = $Base; FORTIS_NO_MODIFY_PATH = '1' }
    Expect-Code 1 'update outside ~/.fortis'
    Expect-Contains $Script:LastErr 'not installed by the install script' 'update outside message'
    Expect-Contains $Script:LastErr $outsideExe 'update outside names program'
    $log = Read-Log
    Expect-True (-not $log.Contains('GET ')) 'update outside ~/.fortis did not touch the network'
    Check-Clean $VNew 'update outside ~/.fortis'

    # ---- the packed release archive, when given -----------------------------
    if ($ReleaseArchive) {
        $relVersion = $ReleaseVersion
        if ($relVersion -and $relVersion.StartsWith('v')) { $relVersion = $relVersion.Substring(1) }
        if (-not $relVersion) {
            Bad 'ReleaseVersion is not set'
        } elseif (-not (Test-Path -LiteralPath $ReleaseArchive)) {
            Bad ("release archive not found: " + $ReleaseArchive)
        } else {
            $relDir = Join-Path $ServerRoot ("releases\download\v" + $relVersion)
            [void][System.IO.Directory]::CreateDirectory($relDir)
            Copy-Item -LiteralPath $ReleaseArchive -Destination (Join-Path $relDir $Archive) -Force
            Make-Sums $relDir $Archive
            [System.IO.File]::WriteAllText((Join-Path $ServerRoot 'latest.txt'), "$relVersion`n")
            $relHome = Join-Path $Work 'release-home'
            [void][System.IO.Directory]::CreateDirectory($relHome)
            Invoke-Installer -Env @{ HOME = $relHome; USERPROFILE = $relHome }
            Expect-Code 0 'packed release archive installs'
            Expect-Contains $Script:LastOut ("installing fortis " + $relVersion) 'packed release archive header'
            $relExe = Join-Path $relHome '.fortis\bin\fortis.exe'
            Invoke-Captured -Exe $relExe -Arguments @('--version') -Env @{ HOME = $relHome; USERPROFILE = $relHome }
            Expect-Equal $Script:LastOut ("fortis " + $relVersion) 'packed release archive version'
        }
    }

    Assert-RealPathUnchanged
} catch {
    Bad ('test harness error: ' + $_.Exception.Message + ' at ' + $_.ScriptStackTrace)
} finally {
    Remove-FortisState
    try { Remove-Item -LiteralPath $TestKey -Recurse -Force -ErrorAction SilentlyContinue } catch { }
}

Write-Output ("checks: $($Script:Pass) passed, $($Script:Fail) failed")
if ($Script:Fail -ne 0) { exit 1 }
exit 0
