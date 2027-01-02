//! File reading and UTF-8 validation for source inputs.
use std::fmt;
use std::path::{Path, PathBuf};

/// Path as diagnostics show it: forward slashes on Windows only.
pub fn shown_path(path: &Path) -> String {
    let shown = path.display().to_string();
    if cfg!(windows) {
        shown.replace('\\', "/")
    } else {
        shown
    }
}

/// Failure kind when reading a file. Callers pick the diagnostic code
/// (`E0...` for entry files, `E8...` for modules).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReadProblem {
    /// File does not exist at this path.
    Missing,
    /// File exists but could not be read.
    Unreadable,
    /// File bytes are not valid UTF-8.
    NotUtf8,
}

/// Read error carrying a kind for the driver and message for diagnostics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadError {
    pub problem: ReadProblem,
    pub message: String,
}

impl fmt::Display for ReadError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.message)
    }
}

pub fn read_source(path: &Path) -> Result<String, ReadError> {
    let shown = shown_path(path);
    let bytes = std::fs::read(path).map_err(|why| ReadError {
        problem: if why.kind() == std::io::ErrorKind::NotFound {
            ReadProblem::Missing
        } else {
            ReadProblem::Unreadable
        },
        message: format!("cannot read {shown}: {why}"),
    })?;
    String::from_utf8(bytes).map_err(|error| {
        let byte = error.utf8_error().valid_up_to();
        ReadError {
            problem: ReadProblem::NotUtf8,
            message: format!(
                "file {shown} is not UTF-8: byte {byte}, zero-based"
            ),
        }
    })
}

/// Standard library modules embedded in the compiler binary.
const STD: &[(&str, &str)] = &[
    ("std/io.ft", include_str!("../../../std/io.ft")),
    ("std/log.ft", include_str!("../../../std/log.ft")),
    ("std/text.ft", include_str!("../../../std/text.ft")),
    ("std/parse.ft", include_str!("../../../std/parse.ft")),
    ("std/math.ft", include_str!("../../../std/math.ft")),
    ("std/list.ft", include_str!("../../../std/list.ft")),
    ("std/pool.ft", include_str!("../../../std/pool.ft")),
];

/// Read an embedded standard-library module.
///
/// `std` is reserved by the compiler; a local `std/` directory is ignored
/// for imports. Only imports whose path starts with `std` use this source.
pub fn read_embedded(path: &Path) -> Result<String, ReadError> {
    let shown = shown_path(path);
    match STD.iter().find(|(file, _)| *file == shown) {
        Some((_, text)) => Ok(text.to_string()),
        None => Err(ReadError {
            problem: ReadProblem::Missing,
            message: format!("`std` has no module {shown}"),
        }),
    }
}

/// Real path of a module whose file or directory names differ from the
/// written `use` path only in letter case.
///
/// `root` is the directory of the entry file; `steps` are the `::`
/// components of the import, with the last one naming a `.ft` file.
pub fn case_mismatch(root: &Path, steps: &[String]) -> Option<PathBuf> {
    let mut actual = root.to_path_buf();
    let mut differs = false;
    for (at, step) in steps.iter().enumerate() {
        let dir = if actual.as_os_str().is_empty() {
            Path::new(".")
        } else {
            actual.as_path()
        };
        let want = if at + 1 == steps.len() {
            format!("{step}.ft")
        } else {
            step.clone()
        };
        let folded = want.to_lowercase();
        let mut exact = None;
        let mut other = None;
        for entry in std::fs::read_dir(dir).ok()?.flatten() {
            let name = entry.file_name();
            if name == std::ffi::OsStr::new(&want) {
                exact = Some(name);
            } else if other.is_none()
                && name.to_string_lossy().to_lowercase() == folded
            {
                other = Some(name);
            }
        }
        let (name, changed) = match exact {
            Some(name) => (name, false),
            None => (other?, true),
        };
        differs |= changed;
        actual.push(name);
    }
    differs.then_some(actual)
}

/// Whether the embedded standard library contains a module at `path`.
pub fn has_standard_module(path: &[String]) -> bool {
    STD.iter().any(|(name, _)| {
        let Some(stem) = name.strip_suffix(".ft") else {
            return false;
        };
        stem.split('/').eq(path.iter().map(String::as_str))
    })
}
