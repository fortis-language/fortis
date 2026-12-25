//! File reading and UTF-8 validation for source inputs.
use std::fmt;
use std::path::Path;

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
    let shown = path.display().to_string().replace('\\', "/");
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
    ("std/text.ft", include_str!("../../../std/text.ft")),
    ("std/parse.ft", include_str!("../../../std/parse.ft")),
    ("std/math.ft", include_str!("../../../std/math.ft")),
    ("std/list.ft", include_str!("../../../std/list.ft")),
    ("std/pool.ft", include_str!("../../../std/pool.ft")),
];

/// Read a module: embedded for `std`, otherwise from disk.
///
/// `std` is reserved by the compiler; a local `std/` directory is ignored.
pub fn read_module(path: &Path) -> Result<String, ReadError> {
    if !path.starts_with("std") {
        return read_source(path);
    }
    let shown = path.display().to_string().replace('\\', "/");
    match STD.iter().find(|(file, _)| *file == shown) {
        Some((_, text)) => Ok(text.to_string()),
        None => Err(ReadError {
            problem: ReadProblem::Missing,
            message: format!("`std` has no module {shown}"),
        }),
    }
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
