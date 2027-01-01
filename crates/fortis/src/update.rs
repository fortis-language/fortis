//! `fortis update [version]`: run the current install script.
//!
//! The script owns every decision about versions, downloads, checksums and
//! replacement. This module only checks that the running compiler was placed
//! by the install script, downloads that script into a temporary file and
//! starts it with the current and wanted versions in the environment.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{SystemTime, UNIX_EPOCH};

use fortis_diagnostics::{codes, render_in, Sink};

const DEFAULT_RELEASES: &str = "https://github.com/fortis-language/fortis/releases";

/// A version is `X.Y.Z`, ASCII digits only.
pub(crate) fn valid_version(text: &str) -> bool {
    let mut parts = text.split('.');
    let three = (0..3).all(|_| {
        parts
            .next()
            .is_some_and(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
    });
    three && parts.next().is_none()
}

fn digits(text: &str) -> bool {
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit())
}

/// Release base: HTTPS anywhere, or HTTP only to a local test server.
pub(crate) fn release_base(value: Option<&OsStr>) -> Result<String, String> {
    let Some(raw) = value.filter(|value| !value.is_empty()) else {
        return Ok(DEFAULT_RELEASES.to_string());
    };
    let text = raw
        .to_str()
        .ok_or_else(|| "FORTIS_RELEASES is not valid UTF-8".to_string())?;
    let base = text.trim_end_matches('/');
    if base.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err(bad_releases());
    }
    if let Some(rest) = base.strip_prefix("https://") {
        if !rest.is_empty() {
            return Ok(base.to_string());
        }
        return Err(bad_releases());
    }
    if let Some(rest) = base.strip_prefix("http://") {
        let authority = rest.split('/').next().unwrap_or("");
        let loopback = authority == "127.0.0.1"
            || authority == "localhost"
            || authority
                .strip_prefix("127.0.0.1:")
                .is_some_and(digits)
            || authority.strip_prefix("localhost:").is_some_and(digits);
        if loopback {
            return Ok(base.to_string());
        }
    }
    Err(bad_releases())
}

fn bad_releases() -> String {
    "FORTIS_RELEASES must use https, or http only for 127.0.0.1 or localhost".to_string()
}

fn home_directory() -> Option<PathBuf> {
    #[cfg(windows)]
    {
        std::env::var_os("USERPROFILE")
            .filter(|value| !value.is_empty())
            .or_else(|| std::env::var_os("HOME").filter(|value| !value.is_empty()))
            .map(PathBuf::from)
    }
    #[cfg(not(windows))]
    {
        std::env::var_os("HOME")
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
    }
}

fn installed_binary() -> Option<PathBuf> {
    let home = home_directory()?;
    Some(
        home.join(".fortis")
            .join("bin")
            .join(format!("fortis{}", std::env::consts::EXE_SUFFIX)),
    )
}

/// Whether `exe` is the compiler that the install script placed in the home
/// folder, compared through real paths.
fn is_installed(exe: &Path, installed: &Path) -> bool {
    match (std::fs::canonicalize(exe), std::fs::canonicalize(installed)) {
        (Ok(exe), Ok(installed)) => exe == installed,
        _ => false,
    }
}

fn fail(message: &str) -> ExitCode {
    let mut sink = Sink::new();
    sink.error(codes::E0006, message.to_string(), None);
    crate::err(format_args!(
        "{}",
        render_in(crate::format(), &[], sink.diagnostics())
    ));
    ExitCode::from(1)
}

fn first_line(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes)
        .lines()
        .find(|line| !line.trim().is_empty())
        .unwrap_or("")
        .trim()
        .to_string()
}

fn temp_script_path() -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let suffix = if cfg!(windows) { "ps1" } else { "sh" };
    std::env::temp_dir().join(format!(
        "fortis-update-{}-{nanos}.{suffix}",
        std::process::id()
    ))
}

#[cfg(unix)]
fn download(url: &str, file: &Path) -> Result<(), String> {
    let mut cmd = Command::new("curl");
    cmd.args(["-fsSL"]);
    if url.starts_with("https://") {
        cmd.args(["--proto", "=https", "--tlsv1.2"]);
    } else {
        cmd.args(["--proto", "=http"]);
    }
    cmd.arg("-o").arg(file).arg(url);
    let output = cmd
        .output()
        .map_err(|e| format!("cannot run curl: {e}"))?;
    if output.status.success() {
        Ok(())
    } else {
        let cause = first_line(&output.stderr);
        if cause.is_empty() {
            Err(format!("curl exited with {}", output.status))
        } else {
            Err(cause)
        }
    }
}

#[cfg(windows)]
fn download(url: &str, file: &Path) -> Result<(), String> {
    let script = "$ErrorActionPreference='Stop'; \
        [Net.ServicePointManager]::SecurityProtocol=[Net.SecurityProtocolType]::Tls12; \
        $ProgressPreference='SilentlyContinue'; \
        Invoke-WebRequest -UseBasicParsing -Uri $env:FORTIS_UPDATE_URL -OutFile $env:FORTIS_UPDATE_FILE";
    let output = Command::new("powershell")
        .args([
            "-NoProfile",
            "-NonInteractive",
            "-ExecutionPolicy",
            "Bypass",
            "-Command",
            script,
        ])
        .env("FORTIS_UPDATE_URL", url)
        .env("FORTIS_UPDATE_FILE", file)
        .env_remove("PSModulePath")
        .output()
        .map_err(|e| format!("cannot run PowerShell: {e}"))?;
    if output.status.success() {
        Ok(())
    } else {
        let cause = first_line(&output.stderr);
        if cause.is_empty() {
            Err(format!("PowerShell exited with {}", output.status))
        } else {
            Err(cause)
        }
    }
}

fn run_script(file: &Path, current: &str, version: Option<&str>) -> Result<i32, String> {
    let mut cmd = if cfg!(windows) {
        let mut cmd = Command::new("powershell");
        cmd.args([
            "-NoProfile",
            "-NonInteractive",
            "-ExecutionPolicy",
            "Bypass",
            "-File",
        ])
        .arg(file);
        cmd
    } else {
        let mut cmd = Command::new("sh");
        cmd.arg(file);
        cmd
    };
    cmd.env("FORTIS_CURRENT", current);
    // A parent PowerShell 7 leaves its own module path in the environment,
    // which stops Windows PowerShell from finding its own cmdlets.
    if cfg!(windows) {
        cmd.env_remove("PSModulePath");
    }
    match version {
        Some(version) => {
            cmd.env("FORTIS_VERSION", version);
        }
        None => {
            cmd.env_remove("FORTIS_VERSION");
        }
    }
    let status = cmd
        .status()
        .map_err(|e| format!("cannot start the install script: {e}"))?;
    Ok(status.code().unwrap_or(1))
}

/// Runs the install script of the current release with the wanted version.
pub(crate) fn run(version: Option<&str>) -> ExitCode {
    let current = env!("CARGO_PKG_VERSION");
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(e) => return fail(&format!("cannot find the running program: {e}")),
    };
    let installed = installed_binary();
    if !installed
        .as_deref()
        .is_some_and(|installed| is_installed(&exe, installed))
    {
        return fail(&format!(
            "{} was not installed by the install script; update works only for ~/.fortis/bin/fortis",
            exe.display()
        ));
    }
    let base = match release_base(std::env::var_os("FORTIS_RELEASES").as_deref()) {
        Ok(base) => base,
        Err(why) => return fail(&why),
    };
    let script = if cfg!(windows) { "install.ps1" } else { "install.sh" };
    let url = format!("{base}/latest/download/{script}");
    let file = temp_script_path();
    if let Err(why) = download(&url, &file) {
        let _ = std::fs::remove_file(&file);
        return fail(&format!("cannot download {url}: {why}"));
    }
    if !file.is_file() {
        let _ = std::fs::remove_file(&file);
        return fail(&format!("download of {url} wrote no file"));
    }
    let status = run_script(&file, current, version);
    let _ = std::fs::remove_file(&file);
    match status {
        Ok(0) => ExitCode::SUCCESS,
        Ok(code) if (1..=255).contains(&code) => ExitCode::from(code as u8),
        Ok(_) => ExitCode::from(1),
        Err(why) => fail(&why),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_are_three_groups_of_digits() {
        for good in ["0.1.30", "1.2.3", "10.20.30"] {
            assert!(valid_version(good), "{good}");
        }
        for bad in [
            "", "1", "1.2", "1.2.3.4", "v0.1.30", "0.1.x", " 0.1.2", "0.1.2 ",
            "0.1.2-rc", "0.1.2.3", "-1.2.3", "١.٢.٣",
        ] {
            assert!(!valid_version(bad), "{bad}");
        }
    }

    #[test]
    fn the_release_base_allows_https_or_a_local_test_server() {
        let os = |text: &str| Some(std::ffi::OsString::from(text));
        assert_eq!(
            release_base(os("https://example.org/fortis/releases").as_deref()).unwrap(),
            "https://example.org/fortis/releases"
        );
        assert_eq!(
            release_base(os("http://127.0.0.1:8123").as_deref()).unwrap(),
            "http://127.0.0.1:8123"
        );
        assert_eq!(
            release_base(os("http://localhost:9000/").as_deref()).unwrap(),
            "http://localhost:9000"
        );
        assert_eq!(release_base(None).unwrap(), DEFAULT_RELEASES);
        for bad in [
            "http://example.org",
            "http://127.0.0.1.evil",
            "http://localhost@evil.org",
            "http://localhost:x",
            "ftp://127.0.0.1",
            "https://",
            "https://example.org with space",
        ] {
            assert!(release_base(os(bad).as_deref()).is_err(), "{bad}");
        }
    }
}
