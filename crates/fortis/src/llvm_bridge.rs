//! Hands the MIR that the VM executes to the textual LLVM backend.

use std::collections::BTreeMap;
use std::path::Path;

use fortis_check::CheckArtifact;
use fortis_diagnostics::SourceFile;
use fortis_graph::UNPLACED;
use fortis_interp::{ConstValues, Frozen, MirBody};
use fortis_llvm::layout::ConstLit;
use fortis_llvm::{Error, OptLevel, Routine, Target, Unit};
use fortis_tree::Program;
// Cargo builds the static runtime archive alongside the compiler.
use fortis_runtime as _;

/// Textual LLVM module for the whole program.
pub fn module(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    files: &[SourceFile],
) -> Result<String, Error> {
    let unit = fortis_interp::lowered(program, checked, constants)
        .map_err(|e| Error::Failed(format!("no typed MIR at {:?}", e.0)))?;
    let constants = constants.entries().iter()
        .map(|(name, value, _)| Some((name.clone(), literal(value, program)?)))
        .collect::<Option<BTreeMap<_, _>>>()
        .ok_or_else(|| Error::Failed("a constant names an unknown type".into()))?;
    let mut names = (0..unit.bodies.len()).map(|i| format!("#{i}")).collect::<Vec<_>>();
    for (name, &i) in &unit.by_name {
        names[i].clone_from(name);
    }
    let routines = unit.bodies.iter().zip(&names).map(|(body, name)| {
        let MirBody { graph, facts, captures, method_targets, .. } = body;
        (name.clone(), Routine { graph, facts, captures, targets: method_targets })
    }).collect();
    let name_of = |i: usize| names[i].clone();
    let defaults = unit.field_defaults.iter()
        .map(|((owner, field), &i)| (format!("{owner}.{field}"), name_of(i)))
        .chain(unit.variant_defaults.iter()
            .map(|((owner, case, field), &i)| (format!("{owner}.{case}.{field}"), name_of(i))))
        .collect();
    fortis_llvm::lower(&Unit {
        program, sites: &checked.sites, resolution: &checked.resolution, files,
        constants: &constants, why_spans: &unit.why_spans, routines, defaults,
    }, Target::host()?)
}

/// Builds an executable from a finished module.
pub fn link(ll: &str, level: OptLevel, exe: &Path) -> Result<(), Error> {
    let runtime = fortis_llvm::toolchain::runtime_archive()?;
    fortis_llvm::build_executable(ll, level, &runtime, exe)
}

/// Values laid out in declaration order.
fn ordered<'a>(
    declared: impl Iterator<Item = &'a str>, given: &[(String, Frozen)], program: &Program,
) -> Option<Vec<ConstLit>> {
    declared.map(|name| {
        let (_, value) = given.iter().find(|(n, _)| n == name)?;
        literal(value, program)
    }).collect()
}

fn literal(value: &Frozen, program: &Program) -> Option<ConstLit> {
    Some(match value {
        Frozen::Bool(b) => ConstLit::Bool(*b),
        Frozen::Int(n, _) | Frozen::Resource(n) => ConstLit::Int(*n),
        Frozen::Float(n, _) => ConstLit::Float(*n),
        Frozen::Dec(d) => {
            let (units, scale) = d.parts();
            ConstLit::Decimal(units, scale)
        }
        Frozen::Char(c) => ConstLit::Char(*c),
        Frozen::Str(s) => ConstLit::Text(s.clone()),
        Frozen::Opt { payload: Some(inner), .. } => ConstLit::Some(Box::new(literal(inner, program)?)),
        Frozen::Opt { cause, .. } => {
            let bits = cause.map_or(u64::from(UNPLACED) << 32, |c| {
                let received = c.received().map_or(0, |n| u64::from(n) + 1);
                u64::from(c.code()) | received << 16 | u64::from(c.site()) << 32
            });
            ConstLit::Empty(bits)
        }
        Frozen::Struct { type_name, fields } => {
            let i = program.types.iter().position(|t| t.name == *type_name)?;
            let declared = program.types[i].fields.iter().map(|f| f.name.as_str());
            ConstLit::Record(i as u32, ordered(declared, fields, program)?)
        }
        Frozen::Variant { enum_name, variant, fields } => {
            let i = program.enums.iter().position(|e| e.name == *enum_name)?;
            let cases = &program.enums[i].variants;
            let case = cases.iter().position(|v| v.name == *variant)?;
            let declared = cases[case].fields.iter().map(|f| f.name.as_str());
            ConstLit::Variant(i as u32, case as u32, ordered(declared, fields, program)?)
        }
    })
}
