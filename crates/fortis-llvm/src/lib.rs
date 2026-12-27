//! Textual LLVM AOT backend for verified Fortis MIR on x86-64.

pub mod abi;
pub mod layout;
mod lower;
pub mod sites;
pub mod toolchain;
pub mod writer;

pub use lower::{Routine, Unit, lower};
pub use toolchain::{OptLevel, build_executable, compile_to_object, link_executable, verify_ir};
pub use writer::Target;

/// A rejected MIR operation, layout, or native tool invocation.
#[derive(Debug)]
pub enum Error {
    /// A language domain this backend does not generate yet.
    Unsupported(String),
    /// A failed compiler invariant or invalid IR.
    Failed(String),
    /// Missing or incompatible native tools or a failed link.
    Tool(String),
    /// The result could not be written.
    Output(String),
}

impl Error {
    fn new(message: impl Into<String>) -> Self {
        Self::Failed(message.into())
    }

    fn unsupported(message: impl Into<String>) -> Self {
        Self::Unsupported(message.into())
    }

    /// Prepends the place being lowered and keeps the kind of the refusal.
    fn within(self, place: impl std::fmt::Display) -> Self {
        match self {
            Self::Unsupported(m) => Self::Unsupported(format!("{m} [{place}]")),
            Self::Failed(m) => Self::Failed(format!("{place}: {m}")),
            Self::Tool(m) => Self::Tool(format!("{place}: {m}")),
            Self::Output(m) => Self::Output(format!("{place}: {m}")),
        }
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported(m) => write!(f, "unsupported: {m}"),
            Self::Failed(m) | Self::Tool(m) | Self::Output(m) => f.write_str(m),
        }
    }
}

impl std::error::Error for Error {}
