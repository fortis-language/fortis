//! Postconditions: one normalized formula, proved at every exit of a body and
//! learned after every direct call.
//!
//! A formula lives beside MIR. No instruction is lowered for it, so nothing has
//! to be erased from executable code.

use std::collections::BTreeMap;

use fortis_diagnostics::Span;
use fortis_tree::BinOp;

use crate::facts::{
    Analysis, Constant, Fact, LEN, PAYLOAD, Place, Predicate, Rule,
    Solved, State, Value, comparison, normalized, valued,
};
use crate::{
    BlockId, End, Graph, MirMeta, Reg, verify_graph_analysis,
};

/// Where the value of a path starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    Result,
    Param(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// Struct field, or `Variant.field` of an enum payload.
    Field(String),
    /// Payload of a present optional.
    Payload,
    Len,
}

/// Each step says whether it reaches a scalar or an optional, which are read as
/// values, or an aggregate, which is described in place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub origin: Origin,
    pub steps: Vec<(Step, bool)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Int(i128),
    Const(String),
    Path(Path),
}

/// Normalized condition over the result and the state on exit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Formula {
    Bool(bool),
    Truth(Term),
    Compare(BinOp, Term, Term),
    WithinList(Term, Path),
    WithinMap(Term, Path),
    Present(Path),
    Is(Path, String),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    /// `match`: the first condition selects one of the two arms.
    If(Box<(Formula, Formula, Formula)>),
}

/// Postconditions of one function together with what holds on entry.
#[derive(Clone, Debug, Default)]
pub struct Contract {
    /// Clauses of `requires` that this language of formulas can state.
    pub requires: Vec<Formula>,
    pub ensures: Vec<(Formula, Span)>,
    /// Whether the signature lets the body write through a parameter.
    pub writes: bool,
}

/// Proved contracts by function name.
#[derive(Clone, Debug, Default)]
pub struct Contracts(pub BTreeMap<String, Contract>);

impl Contracts {
    /// The contract of a callee, also under the name of a generic copy.
    pub(crate) fn of(&self, callee: &str) -> Option<&Contract> {
        if let Some(contract) = self.0.get(callee) {
            return Some(contract);
        }
        let mut name = String::with_capacity(callee.len());
        let mut depth = 0usize;
        for ch in callee.chars() {
            match ch {
                '<' => depth += 1,
                '>' => depth = depth.saturating_sub(1),
                _ if depth == 0 => name.push(ch),
                _ => {}
            }
        }
        self.0.get(&name)
    }
}

/// A clause that some path to an exit does not prove.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unproved {
    pub clause: usize,
    /// The exit, unless control falls off the end of the body.
    pub exit: Option<Span>,
}

/// Longest chain of predecessors examined to separate joined paths.
const DEPTH: usize = 12;
/// Paths examined per clause and exit.
const PATHS: usize = 256;

enum Atom {
    Known(bool),
    Fact(Fact),
}

/// Values behind the names of a formula at one program point.
struct Names<'a> {
    result: Option<Place>,
    params: &'a [Place],
    /// Register that names contents nothing else describes.
    fresh: Reg,
}

impl Analysis<'_> {
    fn origin(&self, names: &Names, path: &Path) -> Option<Place> {
        match path.origin {
            Origin::Result => names.result,
            Origin::Param(i) => names.params.get(i).copied(),
        }
    }

    fn resolve(
        &self,
        s: &mut State,
        names: &Names,
        path: &Path,
    ) -> Option<Place> {
        let mut place = self.origin(names, path)?;
        let mut trail = Place::of(Value::This);
        trail = self.paths.step(
            trail,
            &match path.origin {
                Origin::Result => "result".to_string(),
                Origin::Param(i) => i.to_string(),
            },
        );
        for (step, value) in &path.steps {
            let step = match step {
                Step::Field(name) => name.as_str(),
                Step::Payload => PAYLOAD,
                Step::Len => LEN,
            };
            place = self.paths.step(place, step);
            trail = self.paths.step(trail, step);
            if *value {
                let fresh = Value::Seen(names.fresh, trail.id());
                place = Place::of(self.read(s, place, fresh));
            }
        }
        Some(place)
    }

    fn term(
        &self,
        s: &mut State,
        names: &Names,
        term: &Term,
    ) -> Option<Value> {
        match term {
            Term::Int(n) => Some(Value::Int(*n)),
            Term::Const(name) => match (self.constant)(name)? {
                Constant::Int(n, _) => Some(Value::Int(n)),
                Constant::Bool(b) => Some(Value::Bool(b)),
                Constant::Present | Constant::Empty => None,
            },
            Term::Path(path) => self.resolve(s, names, path)?.value(),
        }
    }

    /// `None` means that the formula names something unknown here.
    fn atom(
        &self,
        s: &mut State,
        names: &Names,
        formula: &Formula,
    ) -> Option<Atom> {
        let test = match formula {
            Formula::Bool(b) => return Some(Atom::Known(*b)),
            Formula::Truth(t) => {
                return Some(match self.term(s, names, t)? {
                    Value::Bool(b) => Atom::Known(b),
                    v => Atom::Fact(s.test(v)),
                });
            }
            Formula::Compare(op, a, b) => {
                let a = self.term(s, names, a)?;
                let b = self.term(s, names, b)?;
                comparison(*op, a, b)?
            }
            Formula::WithinList(at, list) => {
                let at = self.term(s, names, at)?;
                Predicate::WithinList(at, self.resolve(s, names, list)?)
            }
            Formula::WithinMap(at, map) => {
                let at = self.term(s, names, at)?;
                Predicate::WithinMap(at, self.resolve(s, names, map)?)
            }
            Formula::Present(path) => {
                Predicate::Present(self.resolve(s, names, path)?.value()?)
            }
            Formula::Is(path, variant) => {
                let variant = match variant.strip_prefix('?') {
                    Some(name) => self.paths.open_variant(name, true),
                    None => self.paths.variant(variant),
                };
                Predicate::Is(
                    self.resolve(s, names, path)?,
                    variant,
                )
            }
            _ => return None,
        };
        Some(Atom::Fact((test, true)))
    }

    /// Whether every state described by `s` gives the formula this answer.
    fn proves(
        &self,
        s: &State,
        names: &Names,
        formula: &Formula,
        answer: bool,
    ) -> bool {
        match formula {
            Formula::Not(f) => self.proves(s, names, f, !answer),
            Formula::And(a, b) if answer => {
                self.proves(s, names, a, true)
                    && self.proves(s, names, b, true)
            }
            Formula::And(a, b) => {
                self.proves(s, names, a, false)
                    || self
                        .supposed(s, names, a, true)
                        .is_some_and(|s| self.proves(&s, names, b, false))
            }
            Formula::If(arms) => {
                let (on, yes, no) = &**arms;
                [(true, yes), (false, no)].into_iter().all(|(is, arm)| {
                    self.proves(s, names, on, !is)
                        || self
                            .supposed(s, names, on, is)
                            .is_some_and(|s| {
                                self.proves(&s, names, arm, answer)
                            })
                })
            }
            _ => {
                let mut s = s.clone();
                match self.atom(&mut s, names, formula) {
                    Some(Atom::Known(b)) => b == answer,
                    Some(Atom::Fact((test, yes))) => {
                        s.holds(&self.paths, (test, yes == answer))
                    }
                    None => false,
                }
            }
        }
    }

    /// The state narrowed by an answer of the formula.
    fn supposed(
        &self,
        s: &State,
        names: &Names,
        formula: &Formula,
        answer: bool,
    ) -> Option<State> {
        let mut s = s.clone();
        let mut rules = Vec::new();
        self.imply(&mut s, names, formula, answer, &[], &mut rules)?;
        s.suppose(rules);
        Some(s)
    }

    /// States the answer of the formula as rules under the given premises.
    fn imply(
        &self,
        s: &mut State,
        names: &Names,
        formula: &Formula,
        answer: bool,
        when: &[Fact],
        out: &mut Vec<Rule>,
    ) -> Option<()> {
        match formula {
            Formula::Not(f) => {
                self.imply(s, names, f, !answer, when, out)
            }
            Formula::And(a, b) if answer => {
                self.imply(s, names, a, true, when, out)?;
                self.imply(s, names, b, true, when, out)
            }
            Formula::And(a, b) => {
                for (given, then) in [(a, b), (b, a)] {
                    if let Some(facts) = self.premises(s, names, given) {
                        let when = [when, &facts].concat();
                        self.imply(s, names, then, false, &when, out)?;
                    }
                }
                Some(())
            }
            Formula::If(arms) => {
                let (on, yes, no) = &**arms;
                let Atom::Fact((test, positive)) =
                    self.atom(s, names, on)?
                else {
                    return None;
                };
                for (is, arm) in [(true, yes), (false, no)] {
                    let fact = normalized(test, positive == is);
                    let when = [when, &[fact]].concat();
                    self.imply(s, names, arm, answer, &when, out)?;
                }
                Some(())
            }
            _ => {
                match self.atom(s, names, formula)? {
                    Atom::Known(b) if b == answer => {}
                    // The premises cannot hold together.
                    Atom::Known(_) => {
                        if let Some((last, rest)) = when.split_last() {
                            out.push(Rule {
                                when: rest.to_vec(),
                                then: normalized(last.0, !last.1),
                            });
                        }
                    }
                    Atom::Fact((test, yes)) => out.push(Rule {
                        when: when.to_vec(),
                        then: normalized(test, yes == answer),
                    }),
                }
                Some(())
            }
        }
    }

    /// Facts equivalent to the truth of a conjunction of simple conditions.
    fn premises(
        &self,
        s: &mut State,
        names: &Names,
        formula: &Formula,
    ) -> Option<Vec<Fact>> {
        match formula {
            Formula::And(a, b) => {
                let mut facts = self.premises(s, names, a)?;
                facts.extend(self.premises(s, names, b)?);
                Some(facts)
            }
            Formula::Not(f) => match self.atom(s, names, f)? {
                Atom::Fact((test, yes)) => {
                    Some(vec![normalized(test, !yes)])
                }
                Atom::Known(_) => None,
            },
            _ => match self.atom(s, names, formula)? {
                Atom::Fact((test, yes)) => {
                    Some(vec![normalized(test, yes)])
                }
                Atom::Known(_) => None,
            },
        }
    }

    /// Adds formulas that hold now about the result in `dest` and arguments.
    pub(crate) fn learn<'f>(
        &self,
        s: &mut State,
        formulas: impl Iterator<Item = &'f Formula>,
        dest: Option<Reg>,
        params: &[Place],
        fresh: Reg,
    ) {
        let result = dest.map(|r| s.place(r));
        let names = Names { result, params, fresh };
        for formula in formulas {
            let mut rules = Vec::new();
            // A clause outside the known names teaches nothing.
            if self
                .imply(s, &names, formula, true, &[], &mut rules)
                .is_some()
            {
                s.suppose(rules);
            }
        }
    }

    /// Entry states of a block, separated by paths of at most `depth` edges.
    /// `None` when there are too many paths.
    fn paths_to(
        &self,
        solved: &Solved,
        at: usize,
        depth: usize,
    ) -> Option<Vec<State>> {
        if at == 0 || depth == 0 {
            return Some(solved.entries[at].iter().cloned().collect());
        }
        let mut out = Vec::new();
        for &p in &solved.predecessors[at] {
            for s in self.paths_to(solved, p, depth - 1)? {
                out.extend(
                    self.follow(BlockId(p as u32), s)
                        .into_iter()
                        .filter(|(to, _)| to.0 as usize == at)
                        .map(|(_, s)| s),
                );
                if out.len() > PATHS {
                    return None;
                }
            }
        }
        Some(out)
    }
}

/// Checks every clause of `contract` on every exit of a verified body.
///
/// `contracts` holds only postconditions that are already proved. A failed
/// verification or an exhausted budget proves nothing.
pub fn unproved(
    graph: &Graph,
    meta: &MirMeta,
    constant: &dyn Fn(&str) -> Option<Constant>,
    contracts: &Contracts,
    contract: &Contract,
) -> Vec<Unproved> {
    let exits: Vec<_> = graph
        .blocks
        .iter()
        .enumerate()
        .zip(crate::reachable_blocks(graph))
        .filter_map(|((b, block), live)| {
            let value = match block.end {
                End::Return(value) => value,
                End::Stop if graph.result.is_none() => None,
                _ => return None,
            };
            live.then_some((b, value))
        })
        .collect();
    let failed = |clause, b: usize| Unproved {
        clause,
        exit: meta.exits.get(&BlockId(b as u32)).copied(),
    };
    let analysis = Analysis::new(graph, meta, constant, contracts);
    // No instruction defines this register.
    let fresh = Reg(u32::MAX);
    let params: Vec<_> = graph
        .params
        .iter()
        .map(|(b, _, ty)| {
            if valued(Some(ty)) {
                Place::of(Value::Entry(*b))
            } else {
                Place::bound(*b)
            }
        })
        .collect();
    let mut start = analysis.entry();
    analysis.learn(
        &mut start,
        contract.requires.iter(),
        None,
        &params,
        fresh,
    );
    let solved = (!graph.reg_types.is_empty()
        && verify_graph_analysis(graph, None).is_ok())
    .then(|| analysis.solve(start))
    .flatten();
    let mut out = Vec::new();
    for (clause, (formula, _)) in contract.ensures.iter().enumerate() {
        for &(b, value) in &exits {
            let Some(solved) = &solved else {
                out.push(failed(clause, b));
                continue;
            };
            let holds = |mut s: State| {
                analysis.run(BlockId(b as u32), &mut s);
                let names = Names {
                    result: value.map(|r| s.place(r)),
                    params: &params,
                    fresh,
                };
                analysis.proves(&s, &names, formula, true)
            };
            let proved = (0..=DEPTH).any(|depth| {
                analysis
                    .paths_to(solved, b, depth)
                    .is_some_and(|states| states.into_iter().all(holds))
            });
            if !proved {
                out.push(failed(clause, b));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn contracts_are_found_under_generic_copy_names() {
        let mut contracts = Contracts::default();
        for name in ["f", "f$0", "Box.get", "Box.get$0"] {
            contracts
                .0
                .insert(name.to_string(), Contract::default());
        }
        assert!(contracts.of("f").is_some());
        assert!(contracts.of("f<int>").is_some());
        assert!(contracts.of("f<Map<int, string>>$0").is_some());
        assert!(contracts.of("Box<int>.get").is_some());
        assert!(contracts.of("Box<int>.get$0").is_some());
        assert!(contracts.of("missing").is_none());
    }
}
