//! Fault sets of `T ~ A | B | ~`.

use std::fmt;

use crate::Ty;

/// One member of a fault set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FaultAtom {
    /// A named fault: always [`Ty::Data`] or [`Ty::Enum`].
    Type(Ty),
    /// A fault-set parameter. It has no surface syntax yet.
    Var(String),
    /// The unnamed fault `~`: a cause without a payload.
    Unnamed,
}

impl FaultAtom {
    /// Canonical sort key: fault types by `(key, structural order)`, then
    /// parameters, then `~`. Structural order compares the exact same fields
    /// as `PartialEq`, so `a == b` iff their canonical positions are equal.
    fn cmp_canonical(&self, other: &Self) -> std::cmp::Ordering {
        let rank = |atom: &Self| match atom {
            FaultAtom::Type(_) => 0u8,
            FaultAtom::Var(_) => 1u8,
            FaultAtom::Unnamed => 2u8,
        };
        rank(self).cmp(&rank(other)).then_with(|| match (self, other) {
            (FaultAtom::Type(a), FaultAtom::Type(b)) => {
                a.key().cmp(&b.key()).then_with(|| a.cmp_structural(b))
            }
            (FaultAtom::Var(a), FaultAtom::Var(b)) => a.cmp(b),
            _ => std::cmp::Ordering::Equal,
        })
    }
}

/// A set of faults in canonical order: no repeats, `~` last.
///
/// Every constructor restores that order, so derived equality is set equality
/// and the written order never reaches a type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Faults(Vec<FaultAtom>);

impl Faults {
    /// The empty set: nothing can fail. Never stored in [`Ty::Optional`].
    pub fn empty() -> Self {
        Self(Vec::new())
    }

    /// The set `{~}` of a plain `~T`.
    pub fn unnamed() -> Self {
        Self(vec![FaultAtom::Unnamed])
    }

    /// Builds a set from atoms in any order, merging equal ones.
    pub fn from_atoms(atoms: impl IntoIterator<Item = FaultAtom>) -> Self {
        let mut atoms: Vec<_> = atoms.into_iter().collect();
        debug_assert!(atoms.iter().all(|atom| {
            !matches!(atom, FaultAtom::Type(ty)
                if !matches!(ty, Ty::Data(..) | Ty::Enum(_)))
        }));
        atoms.sort_by(FaultAtom::cmp_canonical);
        atoms.dedup();
        Self(atoms)
    }

    /// Atoms in canonical order.
    pub fn iter(&self) -> std::slice::Iter<'_, FaultAtom> {
        self.0.iter()
    }

    /// Types of the named faults in canonical order.
    pub fn types(&self) -> impl Iterator<Item = &Ty> {
        self.0.iter().filter_map(|atom| match atom {
            FaultAtom::Type(ty) => Some(ty),
            _ => None,
        })
    }

    /// Applies `f` to every fault type and merges faults that became equal.
    ///
    /// `f` must return a [`Ty::Data`] or [`Ty::Enum`] for every fault type.
    pub fn map(&self, f: impl Fn(&Ty) -> Ty) -> Self {
        Self::from_atoms(self.0.iter().map(|atom| match atom {
            FaultAtom::Type(ty) => FaultAtom::Type(f(ty)),
            other => other.clone(),
        }))
    }

    /// Faults of either set.
    pub fn union(&self, other: &Self) -> Self {
        Self::from_atoms(self.0.iter().chain(&other.0).cloned())
    }

    /// Reports whether `other` contains every fault of this set.
    pub fn is_subset_of(&self, other: &Self) -> bool {
        self.0.iter().all(|atom| other.0.contains(atom))
    }

    /// Reports whether the set has no faults.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Reports whether this is the set of a plain `~T`.
    pub fn is_unnamed_only(&self) -> bool {
        matches!(self.0[..], [FaultAtom::Unnamed])
    }

    /// Reports whether `~` is in the set.
    pub fn has_unnamed(&self) -> bool {
        matches!(self.0.last(), Some(FaultAtom::Unnamed))
    }

    /// Reports whether a named fault type is in the set.
    pub fn has_named(&self) -> bool {
        self.types().next().is_some()
    }

    /// Reports whether a fault-set parameter is in the set.
    pub fn has_var(&self) -> bool {
        self.0.iter().any(|atom| matches!(atom, FaultAtom::Var(_)))
    }

    /// Joins the atoms, writing each fault type with `show`.
    fn text(&self, show: impl Fn(&Ty) -> String) -> String {
        let atoms: Vec<_> = self
            .0
            .iter()
            .map(|atom| match atom {
                FaultAtom::Type(ty) => show(ty),
                FaultAtom::Var(name) => name.clone(),
                FaultAtom::Unnamed => "~".to_string(),
            })
            .collect();
        atoms.join(" | ")
    }

    /// Total structural order matching [`PartialEq`] atom for atom.
    pub(crate) fn cmp_structural(&self, other: &Self) -> std::cmp::Ordering {
        for (a, b) in self.0.iter().zip(other.0.iter()) {
            let ord = a.cmp_canonical(b);
            if ord != std::cmp::Ordering::Equal {
                return ord;
            }
        }
        self.0.len().cmp(&other.0.len())
    }

    /// Specialization key: [`Ty::key`] of every fault type, with `~name` for
    /// fault-set parameters so they never collide with nominal fault names.
    pub(crate) fn key(&self) -> String {
        let atoms: Vec<_> = self
            .0
            .iter()
            .map(|atom| match atom {
                FaultAtom::Type(ty) => ty.key(),
                FaultAtom::Var(name) => format!("~{name}"),
                FaultAtom::Unnamed => "~".to_string(),
            })
            .collect();
        atoms.join(" | ")
    }
}

/// Writes the set as it follows `T ~ `: `A | B | ~`.
impl fmt::Display for Faults {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text(Ty::name))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;
    use crate::{IntWidth, substituted};

    fn int() -> Ty {
        Ty::Int(IntWidth::signed(64))
    }

    fn data(name: &str, args: Vec<Ty>) -> Ty {
        Ty::Data(name.into(), args)
    }

    fn fault(name: &str) -> FaultAtom {
        FaultAtom::Type(data(name, vec![]))
    }

    fn card() -> FaultAtom {
        FaultAtom::Type(Ty::Enum("Card".into()))
    }

    fn var(name: &str) -> FaultAtom {
        FaultAtom::Var(name.into())
    }

    fn set(atoms: &[FaultAtom]) -> Faults {
        Faults::from_atoms(atoms.iter().cloned())
    }

    fn fallible(inner: Ty, atoms: &[FaultAtom]) -> Ty {
        Ty::Optional(Box::new(inner), set(atoms))
    }

    #[test]
    fn written_order_and_repeats_do_not_reach_the_set() {
        let one = set(&[FaultAtom::Unnamed, var("F"), fault("Short"), card(), fault("Short")]);
        let two = set(&[card(), fault("Short"), FaultAtom::Unnamed, FaultAtom::Unnamed, var("F")]);
        assert_eq!(one, two);
        assert_eq!(one.to_string(), "Card | Short | F | ~");
        assert_eq!(one.iter().last(), Some(&FaultAtom::Unnamed));
        assert_eq!(one.types().map(Ty::name).collect::<Vec<_>>(), ["Card", "Short"]);
    }

    #[test]
    fn predicates_separate_the_plain_optional() {
        let (none, plain) = (Faults::empty(), Faults::unnamed());
        assert!(none.is_empty() && !none.is_unnamed_only() && !none.has_unnamed());
        assert!(plain.is_unnamed_only() && plain.has_unnamed());
        assert!(!plain.has_named() && !plain.has_var() && !plain.is_empty());
        let mixed = set(&[card(), FaultAtom::Unnamed]);
        assert!(mixed.has_named() && mixed.has_unnamed() && !mixed.is_unnamed_only());
        let open = set(&[var("F")]);
        assert!(open.has_var() && !open.has_named() && !open.has_unnamed());
    }

    #[test]
    fn union_and_subset_follow_set_algebra() {
        let sets = [
            Faults::empty(),
            Faults::unnamed(),
            set(&[card()]),
            set(&[fault("Short"), FaultAtom::Unnamed]),
            set(&[card(), var("F")]),
        ];
        for a in &sets {
            assert_eq!(a.union(a), *a);
            assert_eq!(a.union(&Faults::empty()), *a);
            assert!(Faults::empty().is_subset_of(a) && a.is_subset_of(a));
            for b in &sets {
                let both = a.union(b);
                assert_eq!(both, b.union(a));
                assert!(a.is_subset_of(&both) && b.is_subset_of(&both));
                assert_eq!(a.is_subset_of(b), both == *b);
            }
        }
    }

    #[test]
    fn a_fault_equal_to_the_value_type_stays_a_fault() {
        let short = data("Short", vec![]);
        let ty = fallible(short.clone(), &[fault("Short")]);
        assert_ne!(ty, short);
        assert_ne!(ty, Ty::optional(short));
        assert_eq!(ty.name(), "Short ~ Short");
    }

    #[test]
    fn substitution_merges_faults_that_became_equal() {
        let bad = |arg| FaultAtom::Type(data("Bad", vec![arg]));
        let ty = fallible(
            Ty::Var("T".into()),
            &[bad(Ty::Var("T".into())), bad(Ty::Var("U".into())), var("F")],
        );
        assert!(ty.mentions_var(Some("U")) && ty.mentions_var(Some("F")));
        let with = |u| HashMap::from([("T".to_string(), int()), ("U".to_string(), u)]);
        let merged = substituted(&ty, &with(int()));
        assert_eq!(merged, fallible(int(), &[bad(int()), var("F")]));
        assert_eq!(merged.name(), "i64 ~ Bad<i64> | F");
        // The fault parameter outlives a type substitution.
        assert!(merged.mentions_var(None));
        let apart = substituted(&ty, &with(Ty::Str));
        assert_eq!(apart.name(), "i64 ~ Bad<i64> | Bad<string> | F");
    }

    #[test]
    fn substituting_a_fallible_type_keeps_two_layers() {
        let outer = fallible(Ty::Var("T".into()), &[fault("E1")]);
        let bound = HashMap::from([("T".to_string(), fallible(int(), &[fault("E2")]))]);
        assert_eq!(substituted(&outer, &bound).name(), "(i64 ~ E2) ~ E1");
    }

    #[test]
    fn plain_optionals_keep_their_text() {
        let twice = Ty::optional(Ty::optional(int()));
        assert_eq!(Ty::optional(int()).name(), "~i64");
        assert_eq!(twice.name(), "~(~i64)");
        assert_eq!(Ty::optional(int()).key(), "~(i64)");
        assert_eq!(twice.key(), "~(~(i64))");
        assert_eq!(Ty::Ptr(Box::new(Ty::optional(int()))).name(), "*~i64");
        assert_eq!(
            twice.layout_key(),
            "Optional(Optional(Int(IntWidth { bits: 64, signed: true })))"
        );
        assert_eq!(set(&[FaultAtom::Unnamed]), Faults::unnamed());
    }

    #[test]
    fn distinct_types_have_distinct_names_and_keys() {
        let short = [fault("Short")];
        let ptr = |ty| Ty::Ptr(Box::new(ty));
        let types = [
            int(),
            Ty::optional(int()),
            fallible(int(), &short),
            fallible(int(), &[fault("Short"), FaultAtom::Unnamed]),
            fallible(int(), &[card()]),
            fallible(int(), &[card(), fault("Short")]),
            Ty::optional(fallible(int(), &short)),
            fallible(Ty::optional(int()), &short),
            fallible(fallible(int(), &short), &[card()]),
            fallible(fallible(int(), &[card()]), &short),
            ptr(fallible(int(), &short)),
            fallible(ptr(int()), &short),
            fallible(Ty::List(Box::new(int())), &short),
            Ty::List(Box::new(fallible(int(), &short))),
        ];
        for show in [Ty::name, Ty::key, Ty::layout_key] {
            for (i, a) in types.iter().enumerate() {
                for b in &types[i + 1..] {
                    assert_ne!(show(a), show(b));
                }
            }
        }
    }

    #[test]
    fn colliding_keys_keep_set_equality_and_distinct_spec_keys() {
        let var_bad = FaultAtom::Type(Ty::Data(
            "Bad".into(),
            vec![Ty::Var("T".into())],
        ));
        let data_bad = FaultAtom::Type(Ty::Data(
            "Bad".into(),
            vec![Ty::Data("T".into(), vec![])],
        ));
        assert_ne!(var_bad, data_bad);
        assert_eq!(set(&[var_bad.clone(), data_bad.clone()]), set(&[data_bad.clone(), var_bad.clone()]));
        let deduped = set(&[var_bad.clone(), data_bad.clone(), var_bad]);
        assert_eq!(deduped.iter().count(), 2);

        let by_var = fallible(int(), &[var("Card")]);
        let by_enum = fallible(int(), &[card()]);
        assert_ne!(by_var.key(), by_enum.key());

        use crate::{ContractSpec, FnType};
        let mut with_ensures = ContractSpec::default();
        with_ensures.ensures = true;
        let f0 = Ty::Fn(FnType::new(vec![], None, ContractSpec::default()));
        let f1 = Ty::Fn(FnType::new(vec![], None, with_ensures));
        assert_eq!(f0, f1);
        let a = FaultAtom::Type(Ty::Data(
            "Bad".into(),
            vec![f0.clone(), Ty::Data("T".into(), vec![])],
        ));
        let b = FaultAtom::Type(Ty::Data(
            "Bad".into(),
            vec![f0, Ty::Var("T".into())],
        ));
        let c = FaultAtom::Type(Ty::Data(
            "Bad".into(),
            vec![f1, Ty::Data("T".into(), vec![])],
        ));
        assert_eq!(a, c);
        let s1 = set(&[a.clone(), b.clone(), c.clone()]);
        let s2 = set(&[c, b, a]);
        assert_eq!(s1, s2);
        assert_eq!(s1.iter().count(), 2);
    }

    #[test]
    fn pointer_to_function_preserves_contract_attachment() {
        use crate::{ContractSpec, FnType};
        let pure = ContractSpec::from_words(["pure"].into_iter());
        let plain = ContractSpec::default();
        let ret = fallible(int(), &[card()]);
        let outer_pure = Ty::Fn(FnType::new(
            vec![],
            Some(Box::new(Ty::Ptr(Box::new(Ty::Fn(FnType::new(
                vec![],
                Some(Box::new(ret.clone())),
                plain.clone(),
            )))))),
            pure.clone(),
        ));
        let inner_pure = Ty::Fn(FnType::new(
            vec![],
            Some(Box::new(Ty::Ptr(Box::new(Ty::Fn(FnType::new(
                vec![],
                Some(Box::new(ret)),
                pure,
            )))))),
            plain,
        ));
        assert_eq!(outer_pure.name(), "() as *(() as i64 ~ Card) (pure)");
        assert_eq!(inner_pure.name(), "() as *(() as i64 ~ Card (pure))");
        assert_ne!(outer_pure.name(), inner_pure.name());
    }
}
