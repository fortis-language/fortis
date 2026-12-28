//! Typed registers, operands, and instructions for textual LLVM IR.

use std::fmt::{self, Display, Write};

/// Module target and data layout for the Fortis x86-64 ABI.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    WindowsMsvc,
    LinuxElf,
}

impl Target {
    pub fn host() -> Result<Self, crate::Error> {
        if cfg!(all(target_arch = "x86_64", target_os = "windows", target_env = "msvc")) {
            Ok(Self::WindowsMsvc)
        } else if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
            Ok(Self::LinuxElf)
        } else {
            Err(crate::Error::Tool("textual LLVM requires x86-64 Windows MSVC or Linux".into()))
        }
    }

    pub fn triple(self) -> &'static str {
        match self {
            Self::WindowsMsvc => "x86_64-pc-windows-msvc",
            Self::LinuxElf => "x86_64-unknown-linux-gnu",
        }
    }

    pub fn datalayout(self) -> &'static str {
        match self {
            Self::WindowsMsvc => "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n8:16:32:64-S128",
            Self::LinuxElf => "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
        }
    }
}

/// LLVM's integer types carry a width and leave signedness to the instruction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LlvmTy {
    Void,
    Ptr,
    Int(u32),
    F32,
    F64,
    Packed(Vec<Self>),
    Struct(Vec<Self>),
    Array(u32, Box<Self>),
}

impl LlvmTy {
    pub fn bytes(len: u32) -> Self {
        Self::Array(len, Box::new(Self::Int(8)))
    }
}

fn list<T: Display>(elements: &[T]) -> String {
    elements.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ")
}

impl Display for LlvmTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Void => f.write_str("void"),
            Self::Ptr => f.write_str("ptr"),
            Self::Int(bits) => write!(f, "i{bits}"),
            Self::F32 => f.write_str("float"),
            Self::F64 => f.write_str("double"),
            Self::Packed(fields) => write!(f, "<{{ {} }}>", list(fields)),
            Self::Struct(fields) => write!(f, "{{ {} }}", list(fields)),
            Self::Array(n, inner) => write!(f, "[{n} x {inner}]"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reg(pub u32, pub LlvmTy);

impl Display for Reg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "%r{}", self.0)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Label(pub u32);

impl Display for Label {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "b{}", self.0)
    }
}

/// A register or LLVM constant with its operand type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Value {
    pub ty: LlvmTy,
    pub name: String,
}

impl Value {
    pub fn new(ty: LlvmTy, name: impl ToString) -> Self {
        Self { ty, name: name.to_string() }
    }

    pub fn int(bits: u32, value: impl Display) -> Self {
        Self::new(LlvmTy::Int(bits), value)
    }
}

impl From<Reg> for Value {
    fn from(reg: Reg) -> Self {
        let name = reg.to_string();
        Self { ty: reg.1, name }
    }
}

impl Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} {}", self.ty, self.name)
    }
}

macro_rules! keywords {
    ($name:ident { $($variant:ident => $keyword:literal),+ $(,)? }) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum $name { $($variant),+ }

        impl Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(match self { $(Self::$variant => $keyword),+ })
            }
        }
    };
}

keywords!(IntPred {
    Eq => "eq", Ne => "ne", Sge => "sge", Sgt => "sgt", Sle => "sle", Slt => "slt",
    Uge => "uge", Ugt => "ugt", Ule => "ule", Ult => "ult",
});
keywords!(FloatPred { Oeq => "oeq", Oge => "oge", Ogt => "ogt", Olt => "olt" });
keywords!(Binary {
    Add => "add", Sub => "sub", Mul => "mul", Sdiv => "sdiv", Udiv => "udiv",
    Srem => "srem", Urem => "urem", Fadd => "fadd", Fsub => "fsub", Fmul => "fmul",
    Fdiv => "fdiv", Frem => "frem", Shl => "shl", Ashr => "ashr", Lshr => "lshr",
    And => "and", Or => "or", Xor => "xor",
});
keywords!(Cast {
    Sext => "sext", Zext => "zext", Trunc => "trunc", Fpext => "fpext",
    Fptrunc => "fptrunc", Sitofp => "sitofp", Uitofp => "uitofp", Fptosi => "fptosi",
    Fptoui => "fptoui", Bitcast => "bitcast", Ptrtoint => "ptrtoint", Inttoptr => "inttoptr",
});
keywords!(AtomicOp { Add => "add" });
keywords!(Ordering { Monotonic => "monotonic" });

/// Encodes bytes without text transcoding, using LLVM's two-digit hex escapes.
pub fn byte_literal(bytes: &[u8]) -> String {
    let mut out = String::from("c\"");
    for &byte in bytes {
        match byte {
            b' '..=b'~' if !matches!(byte, b'"' | b'\\') => out.push(char::from(byte)),
            _ => write!(out, "\\{byte:02X}").unwrap(),
        }
    }
    out.push('"');
    out
}

#[derive(Default)]
pub struct LlvmWriter {
    text: String,
    next_reg: u32,
    next_label: u32,
    pub(crate) dbg: Option<u32>,
}

impl LlvmWriter {
    pub fn module(target: Target) -> Self {
        let mut writer = Self::default();
        writer.line(format_args!("target datalayout = {:?}", target.datalayout()));
        writer.line(format_args!("target triple = {:?}\n", target.triple()));
        writer
    }

    /// Appends a module item or function header.
    pub fn line(&mut self, line: fmt::Arguments<'_>) {
        writeln!(self.text, "{line}").unwrap();
    }

    pub fn finish(self) -> String {
        self.text
    }

    pub fn reserve_labels(&mut self, count: u32) {
        self.next_label = self.next_label.max(count);
    }

    pub fn fresh_label(&mut self) -> Label {
        let label = Label(self.next_label);
        self.next_label += 1;
        label
    }

    pub fn block(&mut self, label: Label) {
        self.line(format_args!("{label}:"));
    }

    pub fn instruction(&mut self, line: fmt::Arguments<'_>) {
        self.line(format_args!("  {line}"));
    }

    pub fn assign(&mut self, ty: LlvmTy, expr: fmt::Arguments<'_>) -> Reg {
        let reg = Reg(self.next_reg, ty);
        self.next_reg += 1;
        self.instruction(format_args!("{reg} = {expr}"));
        reg
    }



    pub fn load(&mut self, ty: LlvmTy, ptr: &Value, align: u32) -> Reg {
        self.assign(ty.clone(), format_args!("load {ty}, {ptr}, align {align}"))
    }

    pub fn store(&mut self, value: &Value, ptr: &Value, align: u32) {
        self.instruction(format_args!("store {value}, {ptr}, align {align}"));
    }

    pub fn gep(&mut self, ty: &LlvmTy, ptr: &Value, indexes: &[Value]) -> Reg {
        self.assign(LlvmTy::Ptr, format_args!("getelementptr {ty}, {ptr}, {}", list(indexes)))
    }

    pub fn binary(&mut self, op: Binary, left: &Value, right: &Value) -> Reg {
        self.assign(left.ty.clone(), format_args!("{op} {left}, {}", right.name))
    }

    pub fn cast(&mut self, op: Cast, value: &Value, to: LlvmTy) -> Reg {
        self.assign(to.clone(), format_args!("{op} {value} to {to}"))
    }

    pub fn icmp(&mut self, pred: IntPred, left: &Value, right: &Value) -> Reg {
        self.assign(LlvmTy::Int(1), format_args!("icmp {pred} {left}, {}", right.name))
    }

    pub fn fcmp(&mut self, pred: FloatPred, left: &Value, right: &Value) -> Reg {
        self.assign(LlvmTy::Int(1), format_args!("fcmp {pred} {left}, {}", right.name))
    }

    pub fn select(&mut self, cond: &Value, yes: &Value, no: &Value) -> Reg {
        self.assign(yes.ty.clone(), format_args!("select {cond}, {yes}, {no}"))
    }

    pub fn br(&mut self, next: Label) {
        self.instruction(format_args!("br label %{next}"));
    }

    pub fn branch(&mut self, cond: &Value, yes: Label, no: Label) {
        self.instruction(format_args!("br {cond}, label %{yes}, label %{no}"));
    }

    pub fn switch(&mut self, value: &Value, default: Label, cases: &[(Value, Label)]) {
        self.instruction(format_args!("switch {value}, label %{default} ["));
        for (key, label) in cases {
            self.instruction(format_args!("  {key}, label %{label}"));
        }
        self.instruction(format_args!("]"));
    }

    pub fn call(&mut self, ty: LlvmTy, callee: &str, args: &[Value]) -> Option<Reg> {
        let args = list(args);
        let dbg = match self.dbg {
            Some(id) => format!(", !dbg !{id}"),
            None => String::new(),
        };
        if ty == LlvmTy::Void {
            self.instruction(format_args!("call {ty} {callee}({args}){dbg}"));
            None
        } else {
            Some(self.assign(ty.clone(), format_args!("call {ty} {callee}({args}){dbg}")))
        }
    }

    pub fn ret(&mut self, value: Option<&Value>) {
        match value {
            Some(value) => self.instruction(format_args!("ret {value}")),
            None => self.instruction(format_args!("ret void")),
        }
    }

    pub fn atomicrmw(&mut self, op: AtomicOp, ptr: &Value, value: &Value, ordering: Ordering) -> Reg {
        self.assign(value.ty.clone(), format_args!("atomicrmw {op} {ptr}, {value} {ordering}"))
    }

    pub fn extractvalue(&mut self, aggregate: &Value, field: u32, ty: LlvmTy) -> Reg {
        self.assign(ty, format_args!("extractvalue {aggregate}, {field}"))
    }
}
