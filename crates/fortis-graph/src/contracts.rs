//! Contracts and effects: one word per bit.
//!
//! A bitmask answers "what does this word forbid" once instead of scanning
//! tables at every site. Catalog effect words and contract words remain
//! distinct sets: effects are declared on bodies, contracts on function types.

use fortis_diagnostics::Span;

/// Contract words stating what a function guarantees not to do.
pub const CONTRACT_WORDS: [(&str, &str); 7] = [
    ("no_alloc", "the body asks for no memory"),
    ("pure", "no observable actions at all"),
    ("stateless", "the body reads no external state"),
    ("idempotent", "a repeated call leaves no trace"),
    ("thread_safe", "a call from two threads is safe"),
    ("parallel", "the order of calls is not observable"),
    ("reentrant", "a call in the middle of a call is safe"),
];

/// Closed catalog of observable effects that a body may perform.
pub const OBSERVABLE: [&str; 20] = [
    "alloc", "panic", "fs", "net", "env", "proc", "signal", "hw",
    "asm", "ffi", "irq", "conc", "block", "wait", "time", "crypto",
    "rand", "nondet", "unsafe", "io",
];

/// External write trace fact (not a catalog effect name).
///
/// Write permissions are expressed via signatures (`MutRef<T>`, `MutSpan<T>`,
/// `as mut`, mutating receiver methods). Produced by place-origin analysis:
/// writing to a caller's list through a reference, an `entity` receiver, or
/// persistent cell `state` counts as `write`; mutating owned locals does not.
/// Forbidden by `pure`, `idempotent`, and `parallel`; rejected in effect lists by `E6001`.
pub const WRITE: &str = "write";

/// Effect subsumption pairs: the broader effect on the left covers the narrower
/// effect on the right (for example, `io` covers `fs`).
const WIDER: [(&str, &str); 11] = [
    ("asm", "hw"),
    ("hw", "ffi"),
    ("ffi", "io"),
    ("io", "fs"),
    ("io", "net"),
    ("ffi", "alloc"),
    ("ffi", "panic"),
    ("hw", "alloc"),
    ("hw", "panic"),
    ("asm", "alloc"),
    ("asm", "panic"),
];

/// Returns whether a declared effect covers an observed effect.
pub fn covers(declared: &str, used: &str) -> bool {
    declared == used
        || WIDER.iter().any(|(w, n)| *w == declared && covers(n, used))
}

/// Maps each contract word to the trace facts it forbids.
/// `pure` is omitted because it forbids every observable effect.
const FORBIDS: [(&str, &[&str]); 6] = [
    ("no_alloc", &["alloc"]),
    ("stateless", &READS),
    ("idempotent", &WRITES),
    (
        "thread_safe",
        &["unsafe", "ffi", "asm", "hw", "irq", "block"],
    ),
    ("parallel", &WRITES),
    (
        "reentrant",
        &["conc", "unsafe", "ffi", "asm", "hw", "irq", "block"],
    ),
];

/// Effects that read external state or introduce nondeterminism.
const READS: [&str; 13] = [
    "fs", "net", "env", "time", "rand", "nondet", "conc", "unsafe",
    "ffi", "asm", "hw", "irq", "block",
];

/// All effects in `READS` plus every externally observable side effect.
const WRITES: [&str; 16] = [
    "fs", "net", "env", "time", "rand", "nondet", "conc", "unsafe",
    "ffi", "asm", "hw", "irq", "block", "io", "panic", WRITE,
];

/// Returns whether `contract_word` forbids `fact` in the function trace.
pub fn forbidden(contract_word: &str, fact: &str) -> bool {
    if fact == "panic" {
        return false;
    }
    if contract_word == "pure" {
        return true;
    }
    FORBIDS
        .iter()
        .find(|(p, _)| *p == contract_word)
        .is_some_and(|(_, list)| list.contains(&fact))
}

/// Bitmask of effects: the twenty catalog words plus the write fact.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default,
)]
pub struct EffectMask(u32);

impl EffectMask {
    pub const EMPTY: Self = Self(0);
    /// All twenty catalog words, excluding the write fact.
    pub const ALL_OBSERVABLE: Self = Self((1 << 20) - 1);
    /// All catalog words plus the write fact: everything that can appear in a trace.
    pub const ALL: Self = Self((1 << 21) - 1);

    pub fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Reports whether `self` contains all bits of `other`.
    pub fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    pub fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub(crate) fn bits(self) -> u32 {
        self.0
    }

    fn bit(index: usize) -> Self {
        Self(1 << index)
    }
}

/// Returns the bit for a catalog effect word or the write fact.
pub fn effect_bit(name: &str) -> Option<EffectMask> {
    if let Some(index) = OBSERVABLE.iter().position(|w| *w == name)
    {
        return Some(EffectMask::bit(index));
    }
    (name == WRITE)
        .then(|| EffectMask::bit(OBSERVABLE.len()))
}

/// Reports whether `name` is a catalog effect word. `write` is excluded
/// because it cannot be declared and is handled separately by `E6001`.
pub fn is_effect_word(name: &str) -> bool {
    OBSERVABLE.contains(&name)
}

/// Returns the canonical contract word if `name` is valid in a function type.
pub fn contract_word(name: &str) -> Option<&'static str> {
    if name == "no_capture" {
        return Some("no_capture");
    }
    CONTRACT_WORDS
        .iter()
        .find_map(|(word, _)| (*word == name).then_some(*word))
}

/// Returns the effect mask forbidden by a contract word.
///
/// Uses the same table as effect checking so both agree.
pub fn contract_forbids(word: &str) -> EffectMask {
    let mut mask = EffectMask::EMPTY;
    for (index, effect) in OBSERVABLE.iter().enumerate() {
        if forbidden(word, effect) {
            mask = mask.union(EffectMask::bit(index));
        }
    }
    if forbidden(word, WRITE) {
        mask = mask.union(EffectMask::bit(OBSERVABLE.len()));
    }
    mask
}

/// Identifies the declaration and slot index of a contract effect parameter.
///
/// The declaration span distinguishes `(E)` parameters across functions so
/// identically named parameters from different declarations never merge.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash,
)]
pub struct EffectParamId {
    pub file: u32,
    pub start: u32,
    pub index: u32,
}

/// Effect parameters `(E)` in scope at a declaration: name and identity.
pub type EffectScope = [(String, EffectParamId)];

/// Substitution mapping contract effect parameters at a call site.
pub type EffectSubst =
    std::collections::BTreeMap<EffectParamId, EffectSet>;

/// Positive trace upper bound: concrete facts plus unsubstituted parameters.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct EffectSet {
    pub mask: EffectMask,
    pub vars: std::collections::BTreeSet<EffectParamId>,
    /// Declared contract words guaranteed by every source of this bound.
    pub guarantees: u8,
    /// Set once the bound has been produced by substitution and already accounts
    /// for possible writes.
    pub settled: bool,
}

impl EffectSet {
    pub fn union(&self, other: &Self) -> Self {
        Self {
            mask: self.mask.union(other.mask),
            vars: self.vars.union(&other.vars).copied().collect(),
            settled: self.settled && other.settled,
            guarantees: self.guarantees & other.guarantees,
        }
    }

    /// Reports whether this bound contains all facts and parameters of `other`.
    pub fn contains(&self, other: &Self) -> bool {
        self.mask.contains(other.mask)
            && other.vars.iter().all(|v| self.vars.contains(v))
    }

    pub fn without(&self, mask: EffectMask) -> Self {
        Self {
            mask: self.mask.without(mask),
            vars: self.vars.clone(),
            settled: self.settled,
            guarantees: self.guarantees,
        }
    }

    pub fn substituted(&self, subst: &EffectSubst) -> Self {
        let mut out = Self {
            mask: self.mask,
            settled: self.settled,
            guarantees: self.guarantees,
            ..Self::default()
        };
        let mut common = u8::MAX;
        for id in &self.vars {
            if let Some(bound) = subst.get(id) {
                out.mask = out.mask.union(bound.mask);
                out.vars.extend(bound.vars.iter().copied());
                common &= bound.guarantees;
            } else {
                out.vars.insert(*id);
                common = 0;
            }
        }
        if self.mask.is_empty() && !self.vars.is_empty() {
            out.guarantees |= common;
        }
        out
    }

    /// Iterates over the observable catalog facts present in this bound.
    pub fn facts(&self) -> impl Iterator<Item = &'static str> {
        OBSERVABLE.iter().copied().filter(|word| {
            effect_bit(word).is_some_and(|bit| self.mask.contains(bit))
        })
    }
}

/// Closes a positive effect bit under `WIDER` once, prior to comparisons.
fn widen(bit: EffectMask) -> EffectMask {
    let mut out = bit;
    loop {
        let mut grew = false;
        for (wide, narrow) in WIDER {
            let Some(wide) = effect_bit(wide) else { continue };
            let Some(narrow) = effect_bit(narrow) else { continue };
            if out.contains(wide) && !out.contains(narrow) {
                out = out.union(narrow);
                grew = true;
            }
        }
        if !grew {
            return out;
        }
    }
}

pub fn write_bit() -> EffectMask {
    effect_bit(WRITE).expect("write is a trace bit")
}

/// Function contract: declared words and the effects they forbid.
///
/// `mask` is the precomputed rejection mask for traces. `trace` is the
/// written positive bound prior to substitution: `None` means no effect list
/// was written, while `Some` with an empty set means an explicit `()`.
#[derive(Debug, Clone, Eq, Default)]
pub struct ContractSpec {
    /// Effects forbidden by the declared contract words.
    pub mask: EffectMask,
    /// Bitset of declared words, one bit per entry in `CONTRACT_WORDS`.
    words: u8,
    pub no_capture: bool,
    pub trace: Option<EffectSet>,
    /// The declaration has postconditions. It is neither an effect nor a part of
    /// a function type.
    pub ensures: bool,
}

impl PartialEq for ContractSpec {
    fn eq(&self, other: &Self) -> bool {
        (self.mask, self.words, self.no_capture, &self.trace)
            == (other.mask, other.words, other.no_capture, &other.trace)
    }
}

impl ContractSpec {
    /// Total structural order matching [`PartialEq`] field for field.
    pub(crate) fn cmp_structural(&self, other: &Self) -> std::cmp::Ordering {
        (self.mask, self.words, self.no_capture, &self.trace)
            .cmp(&(other.mask, other.words, other.no_capture, &other.trace))
    }
}

impl ContractSpec {
    pub fn from_words(words: impl Iterator<Item = &'static str>) -> Self {
        let mut spec = Self::default();
        for word in words {
            spec.add(word);
        }
        spec
    }

    /// Builds a contract from effect words already parsed into the AST.
    pub fn from_effects(
        effects: Option<&[(String, Span)]>,
        scope: &EffectScope,
    ) -> Self {
        let Some(effects) = effects else {
            return Self::default();
        };
        let mut spec = Self::default();
        let mut positive = EffectMask::EMPTY;
        let mut vars = std::collections::BTreeSet::new();
        let mut boundary_word = false;
        for (name, _) in effects {
            if is_effect_word(name) {
                boundary_word = true;
                if let Some(bit) = effect_bit(name) {
                    positive = positive.union(bit);
                }
            } else if contract_word(name).is_some() {
                spec.add(name);
            } else if let Some((_, id)) =
                scope.iter().find(|(word, _)| word == name)
            {
                boundary_word = true;
                vars.insert(*id);
            }
        }
        spec.trace = (effects.is_empty() || boundary_word).then(|| {
            EffectSet {
                mask: positive.without(spec.mask),
                vars,
                ..EffectSet::default()
            }
        });
        spec
    }

    /// Upper bound of a function type expressed in elementary effect facts.
    ///
    /// Without an explicit list, the type permits everything its contract words
    /// do not forbid. An explicit empty `()` leaves only possible writes, which
    /// are not catalog words and are not expressed in the bound. A substituted
    /// bound is already normalized so `WIDER` does not reintroduce forbidden bits.
    pub fn boundary(&self) -> EffectSet {
        let guarantees = CONTRACT_WORDS.iter().enumerate().fold(
            u8::from(self.no_capture) << CONTRACT_WORDS.len(),
            |bits, (i, (word, _))| bits | (u8::from(self.has(word)) << i),
        );
        match &self.trace {
            None => EffectSet {
                mask: EffectMask::ALL.without(self.mask),
                guarantees,
                ..EffectSet::default()
            },
            Some(trace) => {
                let mut mask = match trace.settled {
                    true => trace.mask,
                    false => widen(trace.mask),
                };
                if trace.vars.is_empty() && !trace.settled {
                    mask = mask.union(write_bit());
                }
                EffectSet {
                    mask: mask.without(self.mask),
                    vars: trace.vars.clone(),
                    settled: trace.settled,
                    guarantees,
                }
            }
        }
    }

    /// Substitutes effect parameters and re-applies the forbidden mask.
    pub fn substituted(&self, subst: &EffectSubst) -> Self {
        let Some(trace) = &self.trace else {
            return self.clone();
        };
        if !trace.vars.iter().any(|id| subst.contains_key(id)) {
            return self.clone();
        }
        let mut bound = trace.substituted(subst);
        if !trace.settled {
            bound.mask = bound.mask.union(widen(trace.mask));
        }
        let mut out = self.clone();
        for (i, (word, _)) in CONTRACT_WORDS.iter().enumerate().rev() {
            if bound.guarantees & (1 << i) != 0 && !out.has(word) {
                out.add(word);
            }
        }
        if bound.guarantees & (1 << CONTRACT_WORDS.len()) != 0 {
            out.no_capture = true;
        }
        bound.mask = bound.mask.without(out.mask);
        bound.settled = true;
        bound.guarantees = 0;
        out.trace = Some(bound);
        out
    }

    fn add(&mut self, word: &str) {
        if word == "no_capture" {
            self.no_capture = true;
            return;
        }
        if let Some(index) = contract_index(word) {
            self.words |= 1 << index;
            self.mask = self.mask.union(contract_forbids(word));
        }
    }

    fn explicit(&self, word: &str) -> bool {
        contract_index(word).is_some_and(|i| self.words & (1 << i) != 0)
    }

    pub fn words(&self) -> Vec<&'static str> {
        let mut out: Vec<&'static str> = CONTRACT_WORDS
            .iter()
            .map(|(word, _)| *word)
            .filter(|word| self.explicit(word))
            .collect();
        if self.no_capture {
            out.push("no_capture");
        }
        out.sort_unstable();
        out
    }

    pub fn has(&self, word: &str) -> bool {
        match word {
            "no_capture" => self.no_capture,
            "no_alloc" => {
                self.explicit("no_alloc") || self.explicit("pure")
            }
            "thread_safe" => {
                self.explicit("thread_safe") || self.explicit("parallel")
            }
            other => self.explicit(other),
        }
    }

    /// Reports whether this contract permits the given trace fact.
    pub fn permits(&self, effect: &str) -> bool {
        match effect_bit(effect) {
            Some(bit) => self.boundary().mask.contains(bit),
            None => false,
        }
    }

    /// Reports whether a contract word forbids this fact regardless of the trace bound.
    pub fn forbids(&self, effect: &str) -> bool {
        effect_bit(effect).is_some_and(|bit| self.mask.contains(bit))
    }

    /// Reports whether `actual` satisfies every requirement declared in `self`.
    pub fn accepts(&self, actual: &Self) -> bool {
        CONTRACT_WORDS
            .iter()
            .all(|(word, _)| !self.has(word) || actual.has(word))
            && (!self.no_capture || actual.no_capture)
            && match (&self.trace, &actual.trace) {
                (None, _) => true,
                (Some(want), None) => {
                    !want.vars.is_empty()
                        || self.boundary().contains(&actual.boundary())
                }
                (Some(want), Some(got)) => match want.vars.is_empty() {
                    true => {
                        got.vars.is_empty()
                            && self.boundary().contains(&actual.boundary())
                    }
                    false => got.vars.is_subset(&want.vars),
                },
            }
    }

    /// Exact contract key for specialization deduplication: declared words,
    /// forbidden mask, and full trace bound including `(E)` parameters.
    pub(crate) fn key(&self) -> String {
        let trace = match &self.trace {
            None => "none".to_string(),
            Some(trace) => {
                let vars: Vec<String> = trace
                    .vars
                    .iter()
                    .map(|id| {
                        format!("{}:{}:{}", id.file, id.start, id.index)
                    })
                    .collect();
                format!(
                    "{}:{}:{}",
                    trace.mask.bits(),
                    vars.join(","),
                    trace.settled
                )
            }
        };
        format!(
            "{}|{}|{}|{}",
            self.words().join(","),
            self.mask.bits(),
            self.no_capture,
            trace
        )
    }

    /// Computes the common contract: only words required by both `self` and `other`.
    pub fn common(&self, other: &Self) -> Self {
        let mut common = Self {
            mask: EffectMask::EMPTY,
            words: 0,
            ensures: false,
            no_capture: self.no_capture && other.no_capture,
            trace: match (&self.trace, &other.trace) {
                (Some(a), Some(b)) => {
                    let mut merged = a.union(b);
                    let write = write_bit();
                    if self.boundary().mask.contains(write)
                        || other.boundary().mask.contains(write)
                    {
                        merged.mask = merged.mask.union(write);
                    }
                    Some(merged)
                }
                _ => None,
            },
        };
        for (index, (word, _)) in CONTRACT_WORDS.iter().enumerate()
        {
            if (self.explicit(word) || other.explicit(word))
                && self.has(word)
                && other.has(word)
            {
                common.words |= 1 << index;
                common.mask =
                    common.mask.union(contract_forbids(word));
            }
        }
        common
    }
}

fn contract_index(word: &str) -> Option<usize> {
    CONTRACT_WORDS
        .iter()
        .position(|(known, _)| *known == word)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_mask_covers_the_catalog_and_write() {
        assert!(EffectMask::ALL.contains(EffectMask::ALL_OBSERVABLE));
        assert!(!EffectMask::ALL_OBSERVABLE.contains(EffectMask::ALL));
        assert!(
            EffectMask::ALL.contains(effect_bit(WRITE).unwrap())
        );
        assert!(EffectMask::EMPTY.is_empty());
        assert_eq!(
            EffectMask::ALL.without(EffectMask::ALL),
            EffectMask::EMPTY
        );
    }

    #[test]
    fn effects_are_not_contract_words() {
        for word in ["alloc", "io", "panic", "nondet"] {
            assert!(is_effect_word(word), "{word}");
            assert!(!is_effect_word(WRITE), "{word}");
            assert!(contract_forbids(word).is_empty(), "{word}");
        }
        for word in ["pure", "no_alloc", "no_capture"] {
            assert!(!is_effect_word(word), "{word}");
            assert!(contract_word(word).is_some(), "{word}");
        }
        assert!(contract_word("write").is_none());
    }

    #[test]
    fn pure_forbids_everything_but_panic() {
        let pure = ContractSpec::from_words(["pure"].into_iter());
        assert!(pure.has("no_alloc"));
        assert!(!pure.has("parallel"));
        assert!(pure.permits("panic"));
        for effect in OBSERVABLE.iter().filter(|e| **e != "panic")
        {
            assert!(!pure.permits(effect), "{effect}");
        }
        assert!(!pure.permits(WRITE));
    }

    #[test]
    fn a_contract_accepts_what_it_requires() {
        let pure = ContractSpec::from_words(["pure"].into_iter());
        let no_alloc = ContractSpec::from_words(["no_alloc"].into_iter());
        let none = ContractSpec::default();
        assert!(no_alloc.accepts(&pure));
        assert!(!pure.accepts(&no_alloc));
        assert!(none.accepts(&pure));
        assert!(!pure.accepts(&none));
        assert_eq!(pure.common(&no_alloc).words(), ["no_alloc"]);
        assert!(pure.common(&no_alloc).has("no_alloc"));
    }

    #[test]
    fn closure_capture_is_its_own_bit() {
        let plain = ContractSpec::from_words(["no_capture"].into_iter());
        assert!(plain.no_capture);
        assert!(plain.has("no_capture"));
        assert!(plain.words().contains(&"no_capture"));
        let empty = ContractSpec::default();
        assert!(!plain.accepts(&empty));
        assert!(empty.accepts(&plain));
    }

    #[test]
    fn substituted_widens_static_effects_and_keeps_identity() {
        let id = EffectParamId {
            file: 0,
            start: 0,
            index: 0,
        };
        let scope = vec![("E".to_string(), id)];
        let span = Span::new(0, 0, 0);
        let raw = vec![
            ("io".to_string(), span),
            ("E".to_string(), span),
        ];
        let spec = ContractSpec::from_effects(Some(&raw), &scope);

        assert_eq!(spec.substituted(&EffectSubst::new()), spec);

        let mut subst = EffectSubst::new();
        subst.insert(
            id,
            EffectSet {
                mask: EffectMask::EMPTY,
                vars: std::collections::BTreeSet::new(),
                settled: true,
                ..EffectSet::default()
            },
        );
        let applied = spec.substituted(&subst);
        assert!(applied.permits("io"));
        assert!(applied.permits("fs"));
        assert!(applied.permits("net"));
        assert!(!applied.permits("alloc"));

        let raw_ffi = vec![
            ("no_alloc".to_string(), span),
            ("ffi".to_string(), span),
            ("E".to_string(), span),
        ];
        let ffi_spec =
            ContractSpec::from_effects(Some(&raw_ffi), &scope);
        let applied_ffi = ffi_spec.substituted(&subst);
        assert!(applied_ffi.permits("ffi"));
        assert!(applied_ffi.permits("io"));
        assert!(applied_ffi.permits("fs"));
        assert!(!applied_ffi.permits("alloc"));

        let callee_raw = vec![
            ("ffi".to_string(), span),
            ("no_alloc".to_string(), span),
        ];
        let callee =
            ContractSpec::from_effects(Some(&callee_raw), &[]);
        let callee_bound = callee.boundary();
        assert!(!callee_bound.settled);
        let mut callee_subst = EffectSubst::new();
        callee_subst.insert(id, callee_bound);
        let poly_raw = vec![("E".to_string(), span)];
        let poly =
            ContractSpec::from_effects(Some(&poly_raw), &scope);
        let applied_poly = poly.substituted(&callee_subst);
        assert!(applied_poly.permits("ffi"));
        assert!(applied_poly.permits("fs"));
        assert!(!applied_poly.permits("alloc"));
    }

    #[test]
    fn substituted_carries_contract_words_and_no_capture() {
        let span = Span::new(0, 0, 0);
        let id = EffectParamId {
            file: 0,
            start: 0,
            index: 0,
        };
        let scope = vec![("E".to_string(), id)];
        let wrapper = ContractSpec::from_effects(
            Some(&[("E".to_string(), span)]),
            &scope,
        );
        let mut inner = ContractSpec::from_effects(
            Some(&[("pure".to_string(), span)]),
            &[],
        );
        inner.no_capture = true;
        let mut subst = EffectSubst::new();
        subst.insert(id, inner.boundary());
        let applied = wrapper.substituted(&subst);
        assert!(applied.has("pure"));
        assert!(applied.has("no_alloc"));
        assert!(applied.no_capture);
        assert!(applied.permits("panic"));
        assert!(!applied.permits("alloc"));
    }

    #[test]
    fn common_keeps_write_when_one_branch_allows_it() {
        let span = Span::new(0, 0, 0);
        let id = EffectParamId {
            file: 0,
            start: 0,
            index: 0,
        };
        let scope = vec![("E".to_string(), id)];
        let empty = ContractSpec::from_effects(Some(&[]), &[]);
        let sym = ContractSpec::from_effects(
            Some(&[("E".to_string(), span)]),
            &scope,
        );
        assert!(empty.boundary().mask.contains(write_bit()));
        assert!(!sym.boundary().mask.contains(write_bit()));
        assert!(
            empty.common(&sym).boundary().mask.contains(write_bit())
        );
        assert!(
            sym.common(&empty).boundary().mask.contains(write_bit())
        );

        let io = ContractSpec::from_effects(
            Some(&[("io".to_string(), span)]),
            &[],
        );
        assert!(io.boundary().mask.contains(write_bit()));
        assert!(io.common(&sym).boundary().mask.contains(write_bit()));
        assert!(sym.common(&io).boundary().mask.contains(write_bit()));
    }

    #[test]
    fn explicit_effect_boundaries_subtract_contract_words() {
        let span = Span::new(0, 0, 0);
        let ffi = ContractSpec::from_effects(
            Some(&[
                ("no_alloc".to_string(), span),
                ("ffi".to_string(), span),
            ]),
            &[],
        );
        assert!(ffi.permits("ffi"));
        assert!(ffi.permits("io"));
        assert!(ffi.permits("fs"));
        assert!(ffi.permits("net"));
        assert!(ffi.permits("panic"));
        assert!(!ffi.permits("alloc"));

        let stateless_io = ContractSpec::from_effects(
            Some(&[
                ("stateless".to_string(), span),
                ("io".to_string(), span),
            ]),
            &[],
        );
        assert!(stateless_io.permits("io"));
        assert!(!stateless_io.permits("fs"));
        assert!(!stateless_io.permits("net"));
    }
}
