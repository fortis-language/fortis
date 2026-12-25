//! Invariant checks between scenario steps and during invariant registration.
use std::cell::RefCell;
use crate::Scope;

use fortis_diagnostics::Span;
use fortis_tree::{Expr, Program};

use super::{Escape, Outcome, Output, Value, eval};

#[derive(Clone)]
pub(super) struct Holding {
    pub(super) root_scopes: usize,
    pub(super) conditions: Vec<(Expr, u64)>,
    pub(super) serial: u64,
    pub(super) scenario: bool,
    pub(super) checking: bool,
    /// Step after which the invariant failed. The invariant declaration span
    /// travels in the escape; the failure step span is recorded here.
    pub(super) broke_after: Option<Span>,
}

thread_local! {
    /// Invariants currently active in the running scenario.
    ///
    /// Each run maintains its own stack so nested runs do not interfere with
    /// one another.
    pub(super) static HOLDING: RefCell<Vec<Holding>> =
        const { RefCell::new(Vec::new()) };
}

/// Guards evaluation of an invariant body so its statements do not count
/// as scenario steps. Restores the previous flag even on error.
struct Checking(Option<bool>);

impl Checking {
    fn enter() -> Self {
        Self(HOLDING.with(|h| {
            h.borrow_mut()
                .last_mut()
                .map(|top| std::mem::replace(&mut top.checking, true))
        }))
    }
}

impl Drop for Checking {
    fn drop(&mut self) {
        if let Some(before) = self.0 {
            HOLDING.with(|h| {
                if let Some(top) = h.borrow_mut().last_mut() {
                    top.checking = before;
                }
            });
        }
    }
}

pub(super) fn eval_proof_condition(
    program: &Program,
    cond: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let _checking = Checking::enter();
    eval(program, cond, env, out, depth)
}

pub(super) fn begin_scenario_step(depth: u32) -> Option<u64> {
    if depth != 0 {
        return None;
    }
    HOLDING.with(|h| {
        let mut holding = h.borrow_mut();
        let top = holding.last_mut()?;
        if !top.scenario || top.checking {
            return None;
        }
        top.serial += 1;
        Some(top.serial)
    })
}

pub(super) fn finish_scenario_step(
    program: &Program,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    step: Option<u64>,
    structural: bool,
    at: Span,
) -> Outcome<()> {
    let Some(step) = step else {
        return Ok(());
    };
    let held = HOLDING.with(|h| {
        let mut holding = h.borrow_mut();
        let top = holding.last_mut()?;
        if top.serial != step {
            if structural {
                return None;
            }
            top.serial += 1;
        }
        Some(top.clone())
    });
    let Some(held) = held else {
        return Ok(());
    };
    let nested = env.split_off(held.root_scopes);
    let got = held
        .conditions
        .iter()
        .filter(|(_, registered)| *registered < held.serial)
        .try_for_each(|(cond, _)| {
            let value =
                eval_proof_condition(program, cond, env, out, 0)?;
            if value == Value::Bool(true) {
                Ok(())
            } else {
                Err(Escape::Broken(cond.span))
            }
        });
    env.extend(nested);
    if let Err(Escape::Broken(_)) = got {
        HOLDING.with(|h| {
            if let Some(top) = h.borrow_mut().last_mut() {
                top.broke_after = Some(at);
            }
        });
    }
    got
}
