# Install fortis into %USERPROFILE%\.fortis, or update an installed copy.
#
# The whole script is one function called on its last line: a download cut
# short defines no complete function, so nothing runs.

function Install-Fortis {
    $ErrorActionPreference = 'Stop'
    try { [Console]::OutputEncoding = [System.Text.Encoding]::UTF8 } catch { }
    try { Add-Type -AssemblyName System.Net.Http -ErrorAction SilentlyContinue | Out-Null } catch { }

    $defaultReleases = 'https://github.com/fortis-language/fortis/releases'
    $archiveName = 'fortis-x86_64-pc-windows-msvc.zip'
    $state = @{
        FortisDir = $null
        TmpDir = $null
        LockFile = $null
        LockHeld = $false
        ReplaceActive = $false
        Committed = $false
        Placed = (New-Object System.Collections.ArrayList)
        Backups = (New-Object System.Collections.ArrayList)
    }
    $code = 0

    function Set-FortisPath {
        param(
            [Parameter(Mandatory = $true)][string]$RegistryKey,
            [Parameter(Mandatory = $true)][string]$Directory
        )
        if ($RegistryKey -match '^HKCU:\\(.*)$') {
            $sub = $Matches[1]
        } elseif ($RegistryKey -match '^HKEY_CURRENT_USER\\(.*)$') {
            $sub = $Matches[1]
        } else {
            throw "unsupported registry key $RegistryKey"
        }
        $key = [Microsoft.Win32.Registry]::CurrentUser.OpenSubKey($sub, $true)
        if ($null -eq $key) { throw "registry key not found: $RegistryKey" }
        try {
            $kind = [Microsoft.Win32.RegistryValueKind]::ExpandString
            $current = $null
            if ($key.GetValueNames() -contains 'Path') {
                $kind = $key.GetValueKind('Path')
                $current = $key.GetValue('Path', $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
            }
            if ($null -eq $current) { $current = '' } else { $current = [string]$current }
            $dir = $Directory.TrimEnd('\')
            $found = $false
            if ($current.Length -gt 0) {
                foreach ($entry in ($current -split ';')) {
                    $item = $entry.Trim().Trim('"').TrimEnd('\')
                    if ($item.Length -gt 0 -and $item -ieq $dir) {
                        $found = $true
                        break
                    }
                }
            }
            if (-not $found) {
                if ($current.Length -eq 0) {
                    $next = $Directory
                } elseif ($current.EndsWith(';')) {
                    $next = $current + $Directory
                } else {
                    $next = $current + ';' + $Directory
                }
                $key.SetValue('Path', $next, $kind)
                if (-not ('FortisInstall.Native' -as [type])) {
                    Add-Type -Namespace FortisInstall -Name Native -MemberDefinition @'
[DllImport("user32.dll", SetLastError = true, CharSet = CharSet.Unicode)]
public static extern IntPtr SendMessageTimeout(IntPtr hWnd, uint Msg, IntPtr wParam, string lParam, uint fuFlags, uint uTimeout, out IntPtr lpdwResult);
'@ | Out-Null
                }
                $result = [IntPtr]::Zero
                [void][FortisInstall.Native]::SendMessageTimeout([IntPtr]65535, 0x001A, [IntPtr]::Zero, 'Environment', 2, 5000, [ref]$result)
            }
        } finally {
            $key.Close()
        }
    }

    function Remove-FortisState($state) {
        if ($state.ReplaceActive -and -not $state.Committed) {
            foreach ($target in $state.Placed) {
                try {
                    if (Test-Path -LiteralPath $target) {
                        Remove-Item -LiteralPath $target -Force -ErrorAction Stop
                    }
                } catch { }
            }
            for ($i = $state.Backups.Count - 1; $i -ge 0; $i--) {
                $rec = $state.Backups[$i]
                try {
                    $backup = $rec['Backup']
                    $target = $rec['Target']
                    if (Test-Path -LiteralPath $backup) {
                        if (Test-Path -LiteralPath $target) {
                            Remove-Item -LiteralPath $target -Force -ErrorAction Stop
                        }
                        [System.IO.File]::Move($backup, $target)
                    }
                } catch { }
            }
            $state.ReplaceActive = $false
        }
        if ($state.TmpDir -and (Test-Path -LiteralPath $state.TmpDir)) {
            try { Remove-Item -LiteralPath $state.TmpDir -Recurse -Force -ErrorAction Stop } catch { }
        }
        if ($state.LockHeld -and $state.LockFile) {
            try { Remove-Item -LiteralPath $state.LockFile -Force -ErrorAction Stop } catch { }
            $state.LockHeld = $false
        }
    }

    function Complete-FortisReplace($state) {
        $state.Committed = $true
        $state.ReplaceActive = $false
        foreach ($rec in $state.Backups) {
            try {
                $backup = $rec['Backup']
                if (Test-Path -LiteralPath $backup) {
                    Remove-Item -LiteralPath $backup -Force -ErrorAction Stop
                }
            } catch { }
        }
    }

    function Test-FortisVersion([string]$text) {
        return ($text -match '^[0-9]+\.[0-9]+\.[0-9]+\z')
    }

    function Get-FortisReleaseBase([string]$raw) {
        if ([string]::IsNullOrEmpty($raw)) { return $defaultReleases }
        if ($raw -match '[\s]') {
            throw 'FORTIS_RELEASES must use https, or http only for 127.0.0.1 or localhost'
        }
        $b = $raw.TrimEnd('/')
        if ($b.StartsWith('https://') -and $b.Length -gt 8) { return $b }
        if ($b.StartsWith('http://')) {
            $rest = $b.Substring(7)
            $slash = $rest.IndexOf('/')
            if ($slash -ge 0) { $auth = $rest.Substring(0, $slash) } else { $auth = $rest }
            if ($auth -match '^(127\.0\.0\.1|localhost)(:[0-9]+)?\z') { return $b }
        }
        throw 'FORTIS_RELEASES must use https, or http only for 127.0.0.1 or localhost'
    }

    function Get-FortisRedirectUrl([string]$url) {
        $handler = [System.Net.Http.HttpClientHandler]::new()
        $handler.AllowAutoRedirect = $false
        $client = [System.Net.Http.HttpClient]::new($handler)
        $client.Timeout = [TimeSpan]::FromSeconds(60)
        try {
            $resp = $client.GetAsync($url).GetAwaiter().GetResult()
            try {
                $status = [int]$resp.StatusCode
                if ($status -lt 300 -or $status -ge 400) {
                    throw "expected a redirect, got HTTP $status"
                }
                $loc = $resp.Headers.Location
                if ($null -eq $loc) { throw 'the redirect has no Location header' }
                if (-not $loc.IsAbsoluteUri) {
                    $loc = [System.Uri]::new([System.Uri]::new($url), $loc)
                }
                return $loc.AbsoluteUri
            } finally {
                $resp.Dispose()
            }
        } finally {
            $client.Dispose()
        }
    }

    function Get-FortisFile([string]$url, [string]$path) {
        $handler = [System.Net.Http.HttpClientHandler]::new()
        $client = [System.Net.Http.HttpClient]::new($handler)
        $client.Timeout = [TimeSpan]::FromHours(1)
        try {
            $resp = $client.GetAsync($url, [System.Net.Http.HttpCompletionOption]::ResponseHeadersRead).GetAwaiter().GetResult()
            try {
                if (-not $resp.IsSuccessStatusCode) {
                    throw ("HTTP " + [int]$resp.StatusCode + ' ' + $resp.ReasonPhrase)
                }
                $expectedLength = $resp.Content.Headers.ContentLength
                $stream = $resp.Content.ReadAsStreamAsync().GetAwaiter().GetResult()
                try {
                    $out = [System.IO.File]::Create($path)
                    try {
                        $buffer = New-Object byte[] 81920
                        $total = [long]0
                        while (($read = $stream.Read($buffer, 0, $buffer.Length)) -gt 0) {
                            $out.Write($buffer, 0, $read)
                            $total += $read
                        }
                        if ($null -ne $expectedLength -and $total -ne $expectedLength) {
                            throw ("download ended after $total of $expectedLength bytes")
                        }
                    } finally {
                        $out.Dispose()
                    }
                } finally {
                    $stream.Dispose()
                }
            } finally {
                $resp.Dispose()
            }
        } finally {
            $client.Dispose()
        }
    }

    function Enter-FortisLock($state) {
        [void][System.IO.Directory]::CreateDirectory($state.FortisDir)
        $lock = Join-Path $state.FortisDir '.lock'
        $state.LockFile = $lock
        $tries = 0
        while ($true) {
            $opened = $false
            try {
                $stream = [System.IO.File]::Open($lock, [System.IO.FileMode]::CreateNew, [System.IO.FileAccess]::Write, [System.IO.FileShare]::Read)
                $state.LockHeld = $true
                $opened = $true
                try {
                    $bytes = [System.Text.Encoding]::ASCII.GetBytes([string]$PID)
                    $stream.Write($bytes, 0, $bytes.Length)
                    $stream.Flush()
                } finally {
                    $stream.Dispose()
                }
                return
            } catch {
                if (-not $opened) {
                    if (-not (Test-Path -LiteralPath $lock)) { throw }
                }
            }
            $other = $null
            try {
                if (Test-Path -LiteralPath $lock) {
                    $other = ([System.IO.File]::ReadAllText($lock)).Trim()
                }
            } catch { }
            if ($other -and $other -match '^[0-9]+\z') {
                $alive = $false
                try { Get-Process -Id ([int]$other) -ErrorAction Stop | Out-Null; $alive = $true } catch { $alive = $false }
                if ($alive) {
                    $stale = $false
                    try {
                        $item = Get-Item -LiteralPath $lock -ErrorAction Stop
                        if (((Get-Date) - $item.LastWriteTime).TotalMinutes -gt 60) { $stale = $true }
                    } catch { }
                    if (-not $stale) {
                        throw "another fortis installation is running (pid $other); try again when it ends"
                    }
                }
            }
            if ($other) {
                try { Remove-Item -LiteralPath $lock -Force -ErrorAction Stop } catch { }
                continue
            }
            $tries++
            if ($tries -ge 5) {
                try { Remove-Item -LiteralPath $lock -Force -ErrorAction Stop } catch { }
                $tries = 0
            }
            Start-Sleep -Milliseconds 200
        }
    }

    function Move-FortisFiles([string]$unpack, [string]$fortisDir, $state) {
        $root = (Get-Item -LiteralPath $unpack).FullName.TrimEnd('\', '/')
        $files = @(Get-ChildItem -LiteralPath $root -Recurse -File | Sort-Object FullName)
        $state.ReplaceActive = $true
        foreach ($file in $files) {
            $full = $file.FullName
            $rel = $full.Substring($root.Length).TrimStart('\', '/')
            $target = Join-Path $fortisDir $rel
            $dir = Split-Path -Parent $target
            if ($dir) { [void][System.IO.Directory]::CreateDirectory($dir) }
            $backup = $target + '.fortis-old'
            if (Test-Path -LiteralPath $backup) {
                if (Test-Path -LiteralPath $target) {
                    try { Remove-Item -LiteralPath $backup -Force -ErrorAction Stop } catch { throw "cannot remove $backup" }
                } else {
                    try { [System.IO.File]::Move($backup, $target) } catch { throw "cannot restore $target" }
                }
            }
            $hadOld = Test-Path -LiteralPath $target
            if ($hadOld) {
                [void]$state.Backups.Add(@{ Target = $target; Backup = $backup })
                try { [System.IO.File]::Move($target, $backup) } catch { throw "cannot move $target aside" }
            }
            [void]$state.Placed.Add($target)
            try { [System.IO.File]::Move($full, $target) } catch { throw "cannot put $target in place" }
        }
    }

    function Test-FortisLinker {
        $pf = $env:ProgramFiles
        if (-not $pf) { $pf = 'C:\Program Files' }
        $pf86 = ${env:ProgramFiles(x86)}
        if (-not $pf86) { $pf86 = 'C:\Program Files (x86)' }
        if ($env:LIB) {
            $link = Get-Command link.exe -ErrorAction SilentlyContinue | Select-Object -First 1
            if ($link) {
                $at = $link.Source
                for ($i = 0; $i -lt 4; $i++) { $at = Split-Path -Parent $at }
                if ($at -and (Test-Path -LiteralPath (Join-Path $at 'lib\x64\libcmt.lib'))) { return $true }
            }
        }
        $hasMsvc = $false
        $vsRoot = Join-Path $pf 'Microsoft Visual Studio'
        if (Test-Path -LiteralPath $vsRoot) {
            foreach ($year in @(Get-ChildItem -LiteralPath $vsRoot -Directory -ErrorAction SilentlyContinue)) {
                foreach ($edition in @(Get-ChildItem -LiteralPath $year.FullName -Directory -ErrorAction SilentlyContinue)) {
                    $msvcRoot = Join-Path $edition.FullName 'VC\Tools\MSVC'
                    if (-not (Test-Path -LiteralPath $msvcRoot)) { continue }
                    foreach ($ver in @(Get-ChildItem -LiteralPath $msvcRoot -Directory -ErrorAction SilentlyContinue)) {
                        if ((Test-Path -LiteralPath (Join-Path $ver.FullName 'bin\Hostx64\x64\link.exe')) -and
                            (Test-Path -LiteralPath (Join-Path $ver.FullName 'lib\x64\libcmt.lib'))) {
                            $hasMsvc = $true
                        }
                    }
                }
            }
        }
        if (-not $hasMsvc) { return $false }
        $sdkRoot = Join-Path $pf86 'Windows Kits\10\Lib'
        if (Test-Path -LiteralPath $sdkRoot) {
            foreach ($ver in @(Get-ChildItem -LiteralPath $sdkRoot -Directory -ErrorAction SilentlyContinue)) {
                if ((Test-Path -LiteralPath (Join-Path $ver.FullName 'um\x64\kernel32.lib')) -and
                    (Test-Path -LiteralPath (Join-Path $ver.FullName 'ucrt\x64\libucrt.lib'))) {
                    return $true
                }
            }
        }
        return $false
    }

    try {
        $tls = [Net.SecurityProtocolType]::Tls12
        if ([Enum]::GetNames([Net.SecurityProtocolType]) -contains 'Tls13') {
            $tls = $tls -bor [Net.SecurityProtocolType]::Tls13
        }
        [Net.ServicePointManager]::SecurityProtocol = $tls
    } catch { }

    try {
        if ([Environment]::OSVersion.Platform -ne [PlatformID]::Win32NT) {
            throw 'unsupported system: only x86-64 Windows and x86-64 Linux are supported'
        }
        $is64 = [Environment]::Is64BitOperatingSystem
        $arch = $env:PROCESSOR_ARCHITECTURE
        $archW = $env:PROCESSOR_ARCHITEW6432
        if (-not $is64 -or (($arch -ne 'AMD64') -and ($archW -ne 'AMD64'))) {
            throw 'unsupported system: only x86-64 Windows and x86-64 Linux are supported'
        }

        $homeDir = $env:USERPROFILE
        if ([string]::IsNullOrEmpty($homeDir)) { $homeDir = $env:HOME }
        if ([string]::IsNullOrEmpty($homeDir)) { throw 'USERPROFILE is not set' }
        $homeDir = $homeDir.TrimEnd('\', '/')
        $fortisDir = Join-Path $homeDir '.fortis'
        $state.FortisDir = $fortisDir

        $base = Get-FortisReleaseBase $env:FORTIS_RELEASES
        $current = $env:FORTIS_CURRENT
        if ($null -eq $current) { $current = '' }
        $wanted = $env:FORTIS_VERSION
        if ($null -eq $wanted) { $wanted = '' }

        if ($wanted.Length -gt 0) {
            if (-not (Test-FortisVersion $wanted)) {
                throw "FORTIS_VERSION is not a version (X.Y.Z): $wanted"
            }
            $target = $wanted
        } else {
            $loc = $null
            try {
                $loc = Get-FortisRedirectUrl ($base + '/latest')
            } catch {
                $why = ($_.Exception.Message -replace '\r?\n', ' ')
                throw ("cannot read the latest version from ${base}/latest: " + $why)
            }
            $leaf = $loc.TrimEnd('/')
            $leaf = $leaf.Substring($leaf.LastIndexOf('/') + 1)
            $q = $leaf.IndexOf('?')
            if ($q -ge 0) { $leaf = $leaf.Substring(0, $q) }
            if ($leaf.StartsWith('v')) { $leaf = $leaf.Substring(1) }
            if (-not (Test-FortisVersion $leaf)) { throw "unexpected release address: $loc" }
            if ($current.Length -gt 0 -and $current -eq $leaf) {
                [Console]::Out.WriteLine("fortis $current is the latest version")
                return
            }
            $target = $leaf
        }

        if ($current.Length -gt 0) {
            [Console]::Out.WriteLine("fortis $current -> $target")
        } else {
            [Console]::Out.WriteLine("installing fortis $target")
        }

        Enter-FortisLock $state
        $tmp = Join-Path $fortisDir ('.tmp.' + $PID + '.' + [DateTime]::UtcNow.Ticks)
        [void][System.IO.Directory]::CreateDirectory($tmp)
        $state.TmpDir = $tmp

        $baseUrl = $base + '/download/v' + $target
        $archiveUrl = $baseUrl + '/' + $archiveName
        $sumsUrl = $baseUrl + '/SHA256SUMS'
        $archivePath = Join-Path $tmp $archiveName
        $sumsPath = Join-Path $tmp 'SHA256SUMS'
        try {
            Get-FortisFile $archiveUrl $archivePath
        } catch {
            $why = ($_.Exception.Message -replace '\r?\n', ' ')
            throw ("cannot download ${archiveUrl}: " + $why)
        }
        try {
            Get-FortisFile $sumsUrl $sumsPath
        } catch {
            $why = ($_.Exception.Message -replace '\r?\n', ' ')
            throw ("cannot download ${sumsUrl}: " + $why)
        }
        [Console]::Out.WriteLine('downloading... ok')

        $expected = $null
        foreach ($line in [System.IO.File]::ReadAllLines($sumsPath)) {
            $trimmed = $line.Trim()
            if (-not $trimmed) { continue }
            $parts = $trimmed -split '\s+'
            if ($parts.Length -ge 2) {
                $name = $parts[1].TrimStart('*')
                if ($name -ceq $archiveName) {
                    $expected = $parts[0].ToLowerInvariant()
                    break
                }
            }
        }
        if (-not $expected -or $expected -notmatch '^[0-9a-f]{64}\z') {
            throw "SHA256SUMS has no checksum for $archiveName"
        }
        $actual = (Get-FileHash -LiteralPath $archivePath -Algorithm SHA256).Hash.ToLowerInvariant()
        if ($actual -ne $expected) { throw "checksum mismatch for $archiveName" }
        [Console]::Out.WriteLine('checksum... ok')

        $unpack = Join-Path $tmp 'unpack'
        [void][System.IO.Directory]::CreateDirectory($unpack)
        try {
            Expand-Archive -LiteralPath $archivePath -DestinationPath $unpack -Force -ErrorAction Stop
        } catch {
            $why = ($_.Exception.Message -replace '\r?\n', ' ')
            throw ("cannot unpack ${archiveName}: " + $why)
        }
        $newFortis = Join-Path $unpack 'bin\fortis.exe'
        if (-not (Test-Path -LiteralPath $newFortis)) {
            throw 'the archive has no bin\fortis.exe'
        }
        $out = $null
        $exit = 0
        try {
            $out = & $newFortis --version 2>&1
            $exit = $LASTEXITCODE
        } catch {
            $why = ($_.Exception.Message -replace '\r?\n', ' ')
            throw ("the new fortis cannot run: " + $why)
        }
        $got = (($out | ForEach-Object { [string]$_ }) -join "`n").Trim()
        $first = (($got -split '\r?\n')[0])
        if ($exit -ne 0) {
            throw ("the new fortis cannot run: " + $first)
        }
        if ($got -ne ('fortis ' + $target)) {
            throw ("the archive contains '" + $first + "', expected 'fortis $target'")
        }

        Move-FortisFiles $unpack $fortisDir $state
        $pathNote = $null
        if ($env:FORTIS_NO_MODIFY_PATH -eq '1') {
            $pathNote = 'add this folder to PATH: ' + (Join-Path $fortisDir 'bin')
        } else {
            Set-FortisPath -RegistryKey 'HKCU:\Environment' -Directory (Join-Path $fortisDir 'bin')
        }
        Complete-FortisReplace $state

        [Console]::Out.WriteLine("updated to $target")
        [Console]::Out.WriteLine("changes: $base/tag/v$target")
        if ($pathNote) { [Console]::Out.WriteLine($pathNote) }
        if (-not (Test-FortisLinker)) {
            [Console]::Out.WriteLine('fortis build needs the MSVC linker and the Windows SDK; install Visual Studio Build Tools with the Desktop development with C++ workload.')
        }
    } catch {
        $why = $_.Exception.Message
        if (-not $why) { $why = [string]$_ }
        $why = ($why -replace '\r?\n', ' ').Trim()
        [Console]::Error.WriteLine('error: ' + $why)
        $code = 1
    } finally {
        Remove-FortisState $state
    }
    if ($code -ne 0) {
        exit $code
    }
}

Install-Fortis
