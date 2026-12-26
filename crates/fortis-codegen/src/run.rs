//! In-process JIT execution and object-file emission.
//!
//! The execution engine compiles a module directly in memory and calls
//! `main` without requiring an external linker. Runtime hook addresses
//! are supplied explicitly rather than resolved from Rust symbols.
use std::path::Path;

use inkwell::OptimizationLevel;
use inkwell::context::Context;
use inkwell::module::Linkage;
use inkwell::module::Module;
use inkwell::passes::PassBuilderOptions;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target,
    TargetMachine,
};

use crate::{
    Body, FileText, Planned, Refusal, Signature, Ungenerated,
    declare_all,
};

/// Selects the LLVM optimization level and pass pipeline.
///
/// Controlled by the internal `FORTIS_OPT` environment variable (`0` or `3`)
/// for differential testing without adding public CLI flags.
fn configured_opt() -> (OptimizationLevel, &'static str) {
    match std::env::var("FORTIS_OPT").as_deref() {
        Ok("0") => (OptimizationLevel::None, "default<O0>"),
        Ok("3") => (OptimizationLevel::Aggressive, "default<O3>"),
        _ => (OptimizationLevel::Default, "default<O2>"),
    }
}

/// Creates a `TargetMachine` for the host target, shared across
/// optimization passes and object-file emission.
pub(crate) fn target_machine(
    unit: &str,
) -> Result<TargetMachine, Ungenerated> {
    let refuse = |why: &str| Ungenerated {
        name: unit.to_string(),
        why: why.to_string(),
        kind: Refusal::Internal,
        at: None,
    };
    Target::initialize_x86(&InitializationConfig::default());
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple)
        .map_err(|_| refuse("the machine is not named"))?;
    let (opt_level, _) = configured_opt();
    target
        .create_target_machine(
            &triple,
            "generic",
            "",
            opt_level,
            RelocMode::Default,
            CodeModel::Default,
        )
        .ok_or_else(|| refuse("the machine was not described"))
}

/// Runs the LLVM optimization pipeline over the module.
///
/// Generated IR has no undefined behavior, so optimization preserves
/// observable semantics while selecting instructions and registers.
pub fn passes(
    module: &Module<'_>,
    unit: &str,
) -> Result<(), Ungenerated> {
    let (_, pipeline) = configured_opt();
    let machine = target_machine(unit)?;
    let options = PassBuilderOptions::create();
    options.set_verify_each(true);
    module
        .run_passes(pipeline, &machine, options)
        .map_err(|why| Ungenerated {
            name: unit.to_string(),
            why: format!(
                "LLVM passes did not fit: {}",
                why.to_string().trim()
            ),
            kind: Refusal::Internal,
            at: None,
        })
}

/// Compiles the module with JIT and calls `main` in-process.
///
/// Only runtime symbols actually declared in the module are mapped.
/// `before_run` is invoked once compilation finishes, immediately before
/// entering machine code.
pub fn jit_before(
    unit: &str,
    signatures: &[Signature],
    bodies: &[Body],
    runtime: &[(&str, usize)],
    files: &[FileText],
    planned: &[Planned],
    shapes: &[crate::Shape],
    before_run: impl FnOnce(),
) -> Result<(), Ungenerated> {
    let context = Context::create();
    let module = context.create_module(unit);
    declare_all(&context, &module, signatures, shapes)?;
    crate::body::define_all(
        &context, &module, bodies, files, planned, unit,
    )?;
    let refuse = |why: &str| Ungenerated {
        name: unit.to_string(),
        why: why.to_string(),
        kind: Refusal::Internal,
        at: None,
    };
    crate::body::whole(&module, unit)?;
    let main = module
        .get_function("main")
        .ok_or(refuse("no entry point in the module"))?;
    if main.count_basic_blocks() == 0 {
        return Err(no_body("main"));
    }
    let known: Vec<&str> = runtime.iter().map(|(n, _)| *n).collect();
    if let Some(name) = bodiless("main", signatures, bodies, &known) {
        return Err(no_body(&name));
    }
    passes(&module, unit)?;
    let (opt_level, _) = configured_opt();
    let engine = module
        .create_jit_execution_engine(opt_level)
        .map_err(|_| refuse("the engine does not start"))?;
    for (name, address) in runtime {
        if let Some(known) = module.get_function(name) {
            engine.add_global_mapping(&known, *address);
        }
    }
    unsafe {
        let entry = engine
            .get_function::<unsafe extern "C" fn()>("main")
            .map_err(|_| refuse("the entry point was not found"))?;
        before_run();
        entry.call();
    }
    Ok(())
}

/// Runs `jit_before` with an empty pre-execution callback.
pub fn jit(
    unit: &str,
    signatures: &[Signature],
    bodies: &[Body],
    runtime: &[(&str, usize)],
    files: &[FileText],
    planned: &[Planned],
    shapes: &[crate::Shape],
) -> Result<(), Ungenerated> {
    jit_before(
        unit, signatures, bodies, runtime, files, planned, shapes, || {},
    )
}

/// Constructs a refusal for a function lacking a body; the driver fills
/// in the underlying reason and location.
fn no_body(name: &str) -> Ungenerated {
    Ungenerated {
        name: name.to_string(),
        why: format!("`{name}` got no body"),
        kind: Refusal::NoBody,
        at: None,
    }
}

/// Finds the first non-runtime function without a body reachable from
/// `from`.
///
/// Unreachable ungenerated functions do not block execution, while a
/// reachable missing body must be refused cleanly before JIT jumps to a
/// null address.
fn bodiless(
    entry: &str,
    signatures: &[Signature],
    bodies: &[Body<'_>],
    runtime: &[&str],
) -> Option<String> {
    let body_of = |name: &str| bodies.iter().find(|b| b.signature.name == name);
    let declared = |name: &str| signatures.iter().any(|s| s.name == name);
    fortis_graph::bodiless_from(
        entry,
        |name| body_of(name).map(|b| b.graph),
        |caller, dest, op| {
            let body = body_of(caller)?;
            match op {
                fortis_graph::Op::Message { .. } => {
                    body.cell_messages.get(&dest).map(|m| m.handler.clone())
                }
                fortis_graph::Op::Create { name, .. } => {
                    declared(name).then(|| name.clone())
                }
                fortis_graph::Op::MethodCall { base, name, .. } => {
                    let type_name = match body.places.get(&base.0) {
                        Some(crate::Kind::Record(id)) => {
                            body.shapes.get(*id as usize)?.name.as_str()
                        }
                        Some(crate::Kind::Handle) => {
                            let sid = *body.handle_shapes.get(&base.0)?;
                            body.shapes.get(sid as usize)?.name.as_str()
                        }
                        _ => return None,
                    };
                    let callee = format!("{type_name}.{name}");
                    declared(&callee).then_some(callee)
                }
                _ => None,
            }
        },
        runtime,
    )
}

/// Lists runtime hook symbols declared (but not defined) by the module.
/// Object emission needs only the names; the linker supplies addresses.
fn runtime_names(module: &Module<'_>) -> Vec<String> {
    module
        .get_functions()
        .map(|f| f.get_name().to_string_lossy().into_owned())
        .filter(|name| crate::RUNTIME.contains(&name.as_str()))
        .collect()
}

/// Synthesizes the C-ABI process entry point.
///
/// Fortis `main` is emitted as `fortis_main`, and `main` is a wrapper
/// that calls it and returns `0` (faults exit with code `101` inside the
/// runtime).
fn entry_point<'c>(
    context: &'c Context,
    module: &inkwell::module::Module<'c>,
    main: inkwell::values::FunctionValue<'c>,
) -> Option<()> {
    main.as_global_value().set_name("fortis_main");
    let i32_t = context.i32_type();
    let entry =
        module.add_function("main", i32_t.fn_type(&[], false), None);
    let builder = context.create_builder();
    builder
        .position_at_end(context.append_basic_block(entry, "entry"));
    builder.build_call(main, &[], "").ok()?;
    builder.build_return(Some(&i32_t.const_zero())).ok()?;
    Some(())
}

/// Emits an object file for the host target.
///
/// Runtime symbols remain unresolved for the linker to satisfy.
pub fn object(
    unit: &str,
    signatures: &[Signature],
    bodies: &[Body],
    where_to: &Path,
    files: &[FileText],
    planned: &[Planned],
    shapes: &[crate::Shape],
) -> Result<(), Ungenerated> {
    let context = Context::create();
    let module = context.create_module(unit);
    declare_all(&context, &module, signatures, shapes)?;
    crate::body::define_all(
        &context, &module, bodies, files, planned, unit,
    )?;
    let refuse = |why: &str| Ungenerated {
        name: unit.to_string(),
        why: why.to_string(),
        kind: Refusal::Internal,
        at: None,
    };
    crate::body::whole(&module, unit)?;
    let main = module
        .get_function("main")
        .ok_or(refuse("no entry point in the module"))?;
    if main.count_basic_blocks() == 0 {
        return Err(no_body("main"));
    }
    let names = runtime_names(&module);
    let known: Vec<&str> = names.iter().map(String::as_str).collect();
    if let Some(name) = bodiless("main", signatures, bodies, &known) {
        return Err(no_body(&name));
    }
    entry_point(&context, &module, main)
        .ok_or(refuse("the entry point did not fit"))?;
    let machine = target_machine(unit)?;
    passes(&module, unit)?;
    bodies_local(&module);
    machine
        .write_to_file(&module, FileType::Object, where_to)
        .map_err(|why| Ungenerated {
            name: where_to.display().to_string(),
            why: format!(
                "the object file {} was not written: {why}",
                where_to.display()
            ),
            kind: Refusal::Output,
            at: None,
        })
}

/// Marks program function bodies with local linkage in the object file.
///
/// Only `main` and `fortis_main` remain exported, preventing collisions
/// with C library names such as `connect` or `atoi`.
fn bodies_local(module: &Module<'_>) {
    for function in module.get_functions() {
        let name = function.get_name().to_string_lossy();
        if function.count_basic_blocks() == 0
            || name == "main"
            || name == "fortis_main"
            || function.get_linkage() == Linkage::Private
        {
            continue;
        }
        function.set_linkage(Linkage::Internal);
    }
}
