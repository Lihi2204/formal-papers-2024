module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Kontinen, Max Sandström, Jonni
   Virtema, "A Remark on the Expressivity of Asynchronous TeamLTL and HyperLTL",
   arXiv:2406.04833, https://arxiv.org/abs/2406.04833. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Order.Lattice.Nat
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Set.Finite.Basic

/-!
# Core Definitions for Asynchronous TeamLTL and HyperLTL

This module defines the syntax, lax asynchronous team semantics, single-trace LTL semantics,
HyperLTL syntax and semantics, syntactic fragments (`∀*HyperLTL`, `∀HyperLTL`, `QHyperLTL`,
`TeamLTL`, `TeamLTL(⋎)`, `left-dc-TeamLTL(~)`), positive and full Boolean closures, and
expressivity preorders/equivalences from Juha Kontinen, Max Sandström, and Jonni Virtema,
"A Remark on the Expressivity of Asynchronous TeamLTL and HyperLTL" (`arXiv:2406.04833`,
Section 2, `main.tex:849-1139`, and Section 3, `main.tex:1161-1167, 1327-1342`).

## Main definitions

- `Trace`, `Team`, `NonemptyNatSet`, `teamShift`, `StrictBefore`: traces as
  `Cslib.ωSequence (Set AP)`, teams as sets of traces, time-evaluation shifts `T[f, ∞]`,
  and the strict ordering `f' < f`.
- `TeamLTLFormula`, `TeamLTLFormula.sat`, `TeamLTLFormula.ltlSat`: negation-normal-form
  `TeamLTL` extended with Boolean disjunction `⋎` and Boolean negation `~`, together with
  fragments `IsLTL`, `IsTeamLTLBoolOr`, and `IsLeftDC`.
- `HyperLTLQF`, `HyperLTL`, `TraceAssign`, `HyperLTL.sat`, `HyperLTL.satSentence`: syntax,
  semantics, free/all variables, `IsClosed`, `IsUniversal`, `IsOneVar`, `IsOneVarUniversal`,
  and quantifier dualization `HyperLTL.dual`.
- `PosBoolClosure`, `BoolClosure`: generic positive and full Boolean closures.
- `LogicLe`, `LogicEquiv`: semantic expressivity preorder and equivalence.
-/

public section

namespace Papers.arxiv_2406_04833

universe u v w

/-! ## Traces, Teams, and Asynchronous Shifts -/

/-- A trace over atomic propositions `AP` is an infinite sequence of subsets of `AP`
(`(2^AP)^ω`), represented via `Cslib.ωSequence`. -/
abbrev Trace (AP : Type u) : Type u :=
  Cslib.ωSequence (Set AP)

/-- A team over atomic propositions `AP` is a set of traces. -/
abbrev Team (AP : Type u) : Type u :=
  Set (Trace AP)

/-- Nonempty subsets of `ℕ`, denoted `𝒫(ℕ)⁺` in `main.tex:888`. -/
abbrev NonemptyNatSet : Type :=
  { s : Set ℕ // s.Nonempty }

/-- The constant empty-valuation trace `∅, ∅, …` over `AP`. -/
def emptyTrace (AP : Type u) : Trace AP :=
  Cslib.ωSequence.const ∅

/-- Every position of `emptyTrace AP` is the empty set. -/
@[simp]
theorem emptyTrace_apply (AP : Type u) (n : ℕ) : emptyTrace AP n = ∅ := by rfl

/-- Asynchronous team shift `T[f, ∞] = { t[s, ∞] | t ∈ T, s ∈ f(t) }` (`main.tex:894`). -/
def teamShift {AP : Type u} (T : Team AP) (f : T → NonemptyNatSet) : Team AP :=
  { u | ∃ (t : T) (s : ℕ), s ∈ (f t).val ∧ u = t.val.drop s }

/-- Membership characterization for `teamShift`. -/
theorem mem_teamShift_iff {AP : Type u} {T : Team AP} {f : T → NonemptyNatSet} {u : Trace AP} :
    u ∈ teamShift T f ↔ ∃ (t : T) (s : ℕ), s ∈ (f t).val ∧ u = t.val.drop s := by
  rfl

/-- `teamShift` is monotone in both the team and the pointwise time-set assignment. -/
theorem teamShift_mono {AP : Type u} {S T : Team AP} (hST : S ⊆ T)
    {g : S → NonemptyNatSet} {f : T → NonemptyNatSet}
    (hgf : ∀ t : S, (g t).val ⊆ (f ⟨t.val, hST t.property⟩).val) :
    teamShift S g ⊆ teamShift T f := by
  rintro u ⟨t, s, hs, rfl⟩
  exact ⟨⟨t.val, hST t.property⟩, s, hgf t hs, rfl⟩

/-- `teamShift` of the empty team is empty. -/
@[simp]
theorem teamShift_empty {AP : Type u} (f : (∅ : Team AP) → NonemptyNatSet) :
    teamShift (∅ : Team AP) f = ∅ := by
  ext u
  simp only [mem_teamShift_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro t
  exact False.elim t.property

/-- The subset `T' = { t ∈ T | max(f(t)) ≠ 0 }` appearing in the `Until` clause of lax
asynchronous `TeamLTL` semantics (`main.tex:945-946`). -/
def untilLeftTeam {AP : Type u} (T : Team AP) (f : T → NonemptyNatSet) : Team AP :=
  { t ∈ T | ∃ ht : t ∈ T, ¬ IsGreatest (f ⟨t, ht⟩).val 0 }

/-- Membership characterization for `untilLeftTeam`. -/
theorem mem_untilLeftTeam_iff {AP : Type u} {T : Team AP} {f : T → NonemptyNatSet}
    {t : Trace AP} :
    t ∈ untilLeftTeam T f ↔ ∃ ht : t ∈ T, ¬ IsGreatest (f ⟨t, ht⟩).val 0 := by
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨ht, hmax⟩
    exact ⟨ht, ht, hmax⟩

/-- `untilLeftTeam T f` is a subset of `T`. -/
theorem untilLeftTeam_subset {AP : Type u} (T : Team AP) (f : T → NonemptyNatSet) :
    untilLeftTeam T f ⊆ T :=
  fun _ ht ↦ ht.1

/-- `untilLeftTeam` of the empty team is empty. -/
@[simp]
theorem untilLeftTeam_empty {AP : Type u} (f : (∅ : Team AP) → NonemptyNatSet) :
    untilLeftTeam (∅ : Team AP) f = ∅ := by
  ext t
  simp [mem_untilLeftTeam_iff]

/-- The strict ordering `f' < f` between time-evaluation functions on `T' ⊆ T`
(`main.tex:898-904`): for every `t ∈ T'`, `min(f'(t)) ≤ min(f(t))`, and whenever
`max(f(t))` exists, `max(f'(t))` exists and satisfies `max(f'(t)) < max(f(t))`. -/
def StrictBefore {AP : Type u} {T T' : Team AP} (hT' : T' ⊆ T)
    (f' : T' → NonemptyNatSet) (f : T → NonemptyNatSet) : Prop :=
  ∀ t : T',
    sInf (f' t).val ≤ sInf (f ⟨t.val, hT' t.property⟩).val ∧
      ∀ m : ℕ, IsGreatest (f ⟨t.val, hT' t.property⟩).val m →
        ∃ m' : ℕ, IsGreatest (f' t).val m' ∧ m' < m

/-- Characterization of `StrictBefore`. -/
theorem strictBefore_iff {AP : Type u} {T T' : Team AP} (hT' : T' ⊆ T)
    (f' : T' → NonemptyNatSet) (f : T → NonemptyNatSet) :
    StrictBefore hT' f' f ↔
      ∀ t : T',
        sInf (f' t).val ≤ sInf (f ⟨t.val, hT' t.property⟩).val ∧
          ∀ m : ℕ, IsGreatest (f ⟨t.val, hT' t.property⟩).val m →
            ∃ m' : ℕ, IsGreatest (f' t).val m' ∧ m' < m := by
  rfl

/-- For a nonempty set of naturals `s`, `¬ IsGreatest s 0` holds iff `s` contains a positive
natural number (i.e., `s ≠ {0}`). -/
theorem not_isGreatest_zero_iff {s : Set ℕ} (hs : s.Nonempty) :
    ¬ IsGreatest s 0 ↔ ∃ n ∈ s, 0 < n := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    apply h
    obtain ⟨x, hx⟩ := hs
    have hx0 : x = 0 := Nat.eq_zero_of_le_zero (hall x hx)
    exact ⟨hx0 ▸ hx, fun y hy ↦ hall y hy⟩
  · rintro ⟨n, hn, hpos⟩ ⟨_, hmax⟩
    exact Nat.not_lt.mpr (hmax hn) hpos

/-- For a nonempty set `s : Set ℕ` and bound `m : ℕ`, `s` has a greatest element `< m` iff
every element of `s` is `< m`. -/
theorem exists_isGreatest_lt_iff {s : Set ℕ} (hs : s.Nonempty) (m : ℕ) :
    (∃ m', IsGreatest s m' ∧ m' < m) ↔ ∀ x ∈ s, x < m := by
  constructor
  · rintro ⟨m', ⟨_, hmax⟩, hm'⟩ x hx
    exact lt_of_le_of_lt (hmax hx) hm'
  · intro hlt
    have hfin : s.Finite := (Set.finite_lt_nat m).subset (fun x hx ↦ hlt x hx)
    let fset : Finset ℕ := hfin.toFinset
    have hfne : fset.Nonempty := by
      obtain ⟨x, hx⟩ := hs
      exact ⟨x, hfin.mem_toFinset.mpr hx⟩
    refine ⟨fset.max' hfne, ⟨?_, ?_⟩, ?_⟩
    · exact hfin.mem_toFinset.mp (Finset.max'_mem fset hfne)
    · intro x hx
      exact Finset.le_max' fset x (hfin.mem_toFinset.mpr hx)
    · exact hlt _ (hfin.mem_toFinset.mp (Finset.max'_mem fset hfne))

/-! ## Syntax and Semantics of `TeamLTL` and Its Extensions -/

/-- Formulae of `TeamLTL` in negation normal form, extended with Boolean disjunction `⋎`
(`boolOr`) and Boolean negation `~` (`boolNeg`) (`main.tex:859-877`). -/
inductive TeamLTLFormula (AP : Type u) : Type u where
  /-- Positive atomic proposition `p`. -/
  | atom (p : AP)
  /-- Negated atomic proposition `¬p`. -/
  | negAtom (p : AP)
  /-- Split disjunction `φ ∨ ψ`. -/
  | or (φ ψ : TeamLTLFormula AP)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : TeamLTLFormula AP)
  /-- Next operator `X φ`. -/
  | next (φ : TeamLTLFormula AP)
  /-- Globally operator `G φ`. -/
  | globally (φ : TeamLTLFormula AP)
  /-- Until operator `φ U ψ`. -/
  | untilOp (φ ψ : TeamLTLFormula AP)
  /-- Boolean disjunction `φ ⋎ ψ`. -/
  | boolOr (φ ψ : TeamLTLFormula AP)
  /-- Boolean negation `~ φ`. -/
  | boolNeg (φ : TeamLTLFormula AP)

namespace TeamLTLFormula

variable {AP : Type u}

/-- Base `LTL` / `TeamLTL` fragment: no Boolean disjunction `⋎` or Boolean negation `~`. -/
def IsLTL : TeamLTLFormula AP → Prop
  | atom _ => True
  | negAtom _ => True
  | or φ ψ => IsLTL φ ∧ IsLTL ψ
  | and φ ψ => IsLTL φ ∧ IsLTL ψ
  | next φ => IsLTL φ
  | globally φ => IsLTL φ
  | untilOp φ ψ => IsLTL φ ∧ IsLTL ψ
  | boolOr _ _ => False
  | boolNeg _ => False

/-- `atom p` is an `LTL` formula. -/
@[simp] theorem isLTL_atom (p : AP) : (atom p).IsLTL := by trivial
/-- `negAtom p` is an `LTL` formula. -/
@[simp] theorem isLTL_negAtom (p : AP) : (negAtom p).IsLTL := by trivial
/-- Characterization of `IsLTL` on `or`. -/
theorem isLTL_or_iff {φ ψ : TeamLTLFormula AP} : (or φ ψ).IsLTL ↔ φ.IsLTL ∧ ψ.IsLTL := by rfl
/-- Characterization of `IsLTL` on `and`. -/
theorem isLTL_and_iff {φ ψ : TeamLTLFormula AP} : (and φ ψ).IsLTL ↔ φ.IsLTL ∧ ψ.IsLTL := by rfl
/-- Characterization of `IsLTL` on `next`. -/
@[simp] theorem isLTL_next_iff {φ : TeamLTLFormula AP} : (next φ).IsLTL ↔ φ.IsLTL := by rfl
/-- Characterization of `IsLTL` on `globally`. -/
@[simp] theorem isLTL_globally_iff {φ : TeamLTLFormula AP} :
    (globally φ).IsLTL ↔ φ.IsLTL := by rfl
/-- Characterization of `IsLTL` on `untilOp`. -/
theorem isLTL_untilOp_iff {φ ψ : TeamLTLFormula AP} :
    (untilOp φ ψ).IsLTL ↔ φ.IsLTL ∧ ψ.IsLTL := by rfl
/-- `boolOr` is not an `LTL` formula. -/
@[simp] theorem not_isLTL_boolOr (φ ψ : TeamLTLFormula AP) : ¬ (boolOr φ ψ).IsLTL := by
  intro h; exact h
/-- `boolNeg` is not an `LTL` formula. -/
@[simp] theorem not_isLTL_boolNeg (φ : TeamLTLFormula AP) : ¬ (boolNeg φ).IsLTL := by
  intro h; exact h

/-- The extension `TeamLTL(⋎)`: no Boolean negation `~`. -/
def IsTeamLTLBoolOr : TeamLTLFormula AP → Prop
  | atom _ => True
  | negAtom _ => True
  | or φ ψ => IsTeamLTLBoolOr φ ∧ IsTeamLTLBoolOr ψ
  | and φ ψ => IsTeamLTLBoolOr φ ∧ IsTeamLTLBoolOr ψ
  | next φ => IsTeamLTLBoolOr φ
  | globally φ => IsTeamLTLBoolOr φ
  | untilOp φ ψ => IsTeamLTLBoolOr φ ∧ IsTeamLTLBoolOr ψ
  | boolOr φ ψ => IsTeamLTLBoolOr φ ∧ IsTeamLTLBoolOr ψ
  | boolNeg _ => False

/-- `atom p` is a `TeamLTL(⋎)` formula. -/
@[simp] theorem isTeamLTLBoolOr_atom (p : AP) : (atom p).IsTeamLTLBoolOr := by trivial
/-- `negAtom p` is a `TeamLTL(⋎)` formula. -/
@[simp] theorem isTeamLTLBoolOr_negAtom (p : AP) : (negAtom p).IsTeamLTLBoolOr := by trivial
/-- Characterization of `IsTeamLTLBoolOr` on `or`. -/
theorem isTeamLTLBoolOr_or_iff {φ ψ : TeamLTLFormula AP} :
    (or φ ψ).IsTeamLTLBoolOr ↔ φ.IsTeamLTLBoolOr ∧ ψ.IsTeamLTLBoolOr := by rfl
/-- Characterization of `IsTeamLTLBoolOr` on `and`. -/
theorem isTeamLTLBoolOr_and_iff {φ ψ : TeamLTLFormula AP} :
    (and φ ψ).IsTeamLTLBoolOr ↔ φ.IsTeamLTLBoolOr ∧ ψ.IsTeamLTLBoolOr := by rfl
/-- Characterization of `IsTeamLTLBoolOr` on `next`. -/
@[simp] theorem isTeamLTLBoolOr_next_iff {φ : TeamLTLFormula AP} :
    (next φ).IsTeamLTLBoolOr ↔ φ.IsTeamLTLBoolOr := by rfl
/-- Characterization of `IsTeamLTLBoolOr` on `globally`. -/
@[simp] theorem isTeamLTLBoolOr_globally_iff {φ : TeamLTLFormula AP} :
    (globally φ).IsTeamLTLBoolOr ↔ φ.IsTeamLTLBoolOr := by rfl
/-- Characterization of `IsTeamLTLBoolOr` on `untilOp`. -/
theorem isTeamLTLBoolOr_untilOp_iff {φ ψ : TeamLTLFormula AP} :
    (untilOp φ ψ).IsTeamLTLBoolOr ↔ φ.IsTeamLTLBoolOr ∧ ψ.IsTeamLTLBoolOr := by rfl
/-- Characterization of `IsTeamLTLBoolOr` on `boolOr`. -/
theorem isTeamLTLBoolOr_boolOr_iff {φ ψ : TeamLTLFormula AP} :
    (boolOr φ ψ).IsTeamLTLBoolOr ↔ φ.IsTeamLTLBoolOr ∧ ψ.IsTeamLTLBoolOr := by rfl
/-- `boolNeg` is not a `TeamLTL(⋎)` formula. -/
@[simp] theorem not_isTeamLTLBoolOr_boolNeg (φ : TeamLTLFormula AP) :
    ¬ (boolNeg φ).IsTeamLTLBoolOr := by
  intro h; exact h

/-- The left-downward closed fragment `left-dc-TeamLTL(~)` (`main.tex:987-990`): in every
subformula `G ψ` or `ψ U θ`, the subformula `ψ` is a `TeamLTL(⋎)`-formula. -/
def IsLeftDC : TeamLTLFormula AP → Prop
  | atom _ => True
  | negAtom _ => True
  | or φ ψ => IsLeftDC φ ∧ IsLeftDC ψ
  | and φ ψ => IsLeftDC φ ∧ IsLeftDC ψ
  | next φ => IsLeftDC φ
  | globally ψ => IsTeamLTLBoolOr ψ
  | untilOp ψ θ => IsTeamLTLBoolOr ψ ∧ IsLeftDC θ
  | boolOr φ ψ => IsLeftDC φ ∧ IsLeftDC ψ
  | boolNeg φ => IsLeftDC φ

/-- `atom p` belongs to `left-dc-TeamLTL(~)`. -/
@[simp] theorem isLeftDC_atom (p : AP) : (atom p).IsLeftDC := by trivial
/-- `negAtom p` belongs to `left-dc-TeamLTL(~)`. -/
@[simp] theorem isLeftDC_negAtom (p : AP) : (negAtom p).IsLeftDC := by trivial
/-- Characterization of `IsLeftDC` on `or`. -/
theorem isLeftDC_or_iff {φ ψ : TeamLTLFormula AP} :
    (or φ ψ).IsLeftDC ↔ φ.IsLeftDC ∧ ψ.IsLeftDC := by rfl
/-- Characterization of `IsLeftDC` on `and`. -/
theorem isLeftDC_and_iff {φ ψ : TeamLTLFormula AP} :
    (and φ ψ).IsLeftDC ↔ φ.IsLeftDC ∧ ψ.IsLeftDC := by rfl
/-- Characterization of `IsLeftDC` on `next`. -/
@[simp] theorem isLeftDC_next_iff {φ : TeamLTLFormula AP} :
    (next φ).IsLeftDC ↔ φ.IsLeftDC := by rfl
/-- Characterization of `IsLeftDC` on `globally`. -/
@[simp] theorem isLeftDC_globally_iff {ψ : TeamLTLFormula AP} :
    (globally ψ).IsLeftDC ↔ ψ.IsTeamLTLBoolOr := by rfl
/-- Characterization of `IsLeftDC` on `untilOp`. -/
theorem isLeftDC_untilOp_iff {ψ θ : TeamLTLFormula AP} :
    (untilOp ψ θ).IsLeftDC ↔ ψ.IsTeamLTLBoolOr ∧ θ.IsLeftDC := by rfl
/-- Characterization of `IsLeftDC` on `boolOr`. -/
theorem isLeftDC_boolOr_iff {φ ψ : TeamLTLFormula AP} :
    (boolOr φ ψ).IsLeftDC ↔ φ.IsLeftDC ∧ ψ.IsLeftDC := by rfl
/-- Characterization of `IsLeftDC` on `boolNeg`. -/
@[simp] theorem isLeftDC_boolNeg_iff {φ : TeamLTLFormula AP} :
    (boolNeg φ).IsLeftDC ↔ φ.IsLeftDC := by rfl

/-- Every `LTL` formula belongs to `TeamLTL(⋎)`. -/
theorem IsLTL.isTeamLTLBoolOr {φ : TeamLTLFormula AP} (h : φ.IsLTL) :
    φ.IsTeamLTLBoolOr := by
  induction φ with
  | atom _ => trivial
  | negAtom _ => trivial
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | next φ ih => exact ih h
  | globally φ ih => exact ih h
  | untilOp φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | boolOr _ _ => exact False.elim h
  | boolNeg _ => exact False.elim h

/-- Every `TeamLTL(⋎)` formula belongs to `left-dc-TeamLTL(~)`. -/
theorem IsTeamLTLBoolOr.isLeftDC {φ : TeamLTLFormula AP} (h : φ.IsTeamLTLBoolOr) :
    φ.IsLeftDC := by
  induction φ with
  | atom _ => trivial
  | negAtom _ => trivial
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | next φ ih => exact ih h
  | globally _ => exact h
  | untilOp _ ψ _ ihψ => exact ⟨h.1, ihψ h.2⟩
  | boolOr φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | boolNeg _ => exact False.elim h

/-- Every `TeamLTLFormula` contains at least one atomic proposition. -/
def someAtom : TeamLTLFormula AP → AP
  | atom p => p
  | negAtom p => p
  | or φ _ => φ.someAtom
  | and φ _ => φ.someAtom
  | next φ => φ.someAtom
  | globally φ => φ.someAtom
  | untilOp φ _ => φ.someAtom
  | boolOr φ _ => φ.someAtom
  | boolNeg φ => φ.someAtom

/-- Classical single-trace `LTL` satisfaction `t ⊨ φ`. -/
def ltlSat (t : Trace AP) : TeamLTLFormula AP → Prop
  | atom p => p ∈ t 0
  | negAtom p => p ∉ t 0
  | or φ ψ => ltlSat t φ ∨ ltlSat t ψ
  | and φ ψ => ltlSat t φ ∧ ltlSat t ψ
  | next φ => ltlSat (t.drop 1) φ
  | globally φ => ∀ i : ℕ, ltlSat (t.drop i) φ
  | untilOp φ ψ => ∃ i : ℕ, ltlSat (t.drop i) ψ ∧ ∀ j < i, ltlSat (t.drop j) φ
  | boolOr φ ψ => ltlSat t φ ∨ ltlSat t ψ
  | boolNeg φ => ¬ ltlSat t φ

/-- Single-trace satisfaction of `atom p`. -/
@[simp] theorem ltlSat_atom_iff (t : Trace AP) (p : AP) : (atom p).ltlSat t ↔ p ∈ t 0 := by rfl
/-- Single-trace satisfaction of `negAtom p`. -/
@[simp] theorem ltlSat_negAtom_iff (t : Trace AP) (p : AP) :
    (negAtom p).ltlSat t ↔ p ∉ t 0 := by rfl
/-- Single-trace satisfaction of `or`. -/
theorem ltlSat_or_iff (t : Trace AP) (φ ψ : TeamLTLFormula AP) :
    (or φ ψ).ltlSat t ↔ φ.ltlSat t ∨ ψ.ltlSat t := by rfl
/-- Single-trace satisfaction of `and`. -/
theorem ltlSat_and_iff (t : Trace AP) (φ ψ : TeamLTLFormula AP) :
    (and φ ψ).ltlSat t ↔ φ.ltlSat t ∧ ψ.ltlSat t := by rfl
/-- Single-trace satisfaction of `next`. -/
@[simp] theorem ltlSat_next_iff (t : Trace AP) (φ : TeamLTLFormula AP) :
    (next φ).ltlSat t ↔ φ.ltlSat (t.drop 1) := by rfl
/-- Single-trace satisfaction of `globally`. -/
theorem ltlSat_globally_iff (t : Trace AP) (φ : TeamLTLFormula AP) :
    (globally φ).ltlSat t ↔ ∀ i : ℕ, φ.ltlSat (t.drop i) := by rfl
/-- Single-trace satisfaction of `untilOp`. -/
theorem ltlSat_untilOp_iff (t : Trace AP) (φ ψ : TeamLTLFormula AP) :
    (untilOp φ ψ).ltlSat t ↔
      ∃ i : ℕ, ψ.ltlSat (t.drop i) ∧ ∀ j < i, φ.ltlSat (t.drop j) := by rfl

/-- Lax asynchronous team semantics `T ⊨^l φ` (`main.tex:906-959`). -/
def sat (T : Team AP) : TeamLTLFormula AP → Prop
  | atom p => ∀ t ∈ T, p ∈ t 0
  | negAtom p => ∀ t ∈ T, p ∉ t 0
  | and φ ψ => sat T φ ∧ sat T ψ
  | or φ ψ => ∃ T₁ T₂ : Team AP, T₁ ∪ T₂ = T ∧ sat T₁ φ ∧ sat T₂ ψ
  | next φ => sat ((fun t : Trace AP ↦ t.drop 1) '' T) φ
  | globally φ => ∀ f : T → NonemptyNatSet, sat (teamShift T f) φ
  | untilOp φ ψ =>
      ∃ f : T → NonemptyNatSet,
        sat (teamShift T f) ψ ∧
          (untilLeftTeam T f = ∅ ∨
            ∀ f' : untilLeftTeam T f → NonemptyNatSet,
              StrictBefore (untilLeftTeam_subset T f) f' f →
                sat (teamShift (untilLeftTeam T f) f') φ)
  | boolOr φ ψ => sat T φ ∨ sat T ψ
  | boolNeg φ => ¬ sat T φ

/-- Satisfaction of an atomic proposition under lax team semantics. -/
theorem sat_atom_iff (T : Team AP) (p : AP) :
    (atom p).sat T ↔ ∀ t ∈ T, p ∈ t 0 := by rfl

/-- Satisfaction of a negated atomic proposition under lax team semantics. -/
theorem sat_negAtom_iff (T : Team AP) (p : AP) :
    (negAtom p).sat T ↔ ∀ t ∈ T, p ∉ t 0 := by rfl

/-- Satisfaction of conjunction under lax team semantics. -/
theorem sat_and_iff (T : Team AP) (φ ψ : TeamLTLFormula AP) :
    (and φ ψ).sat T ↔ φ.sat T ∧ ψ.sat T := by rfl

/-- Satisfaction of split disjunction under lax team semantics. -/
theorem sat_or_iff (T : Team AP) (φ ψ : TeamLTLFormula AP) :
    (or φ ψ).sat T ↔ ∃ T₁ T₂ : Team AP, T₁ ∪ T₂ = T ∧ φ.sat T₁ ∧ ψ.sat T₂ := by rfl

/-- Satisfaction of the next operator under lax team semantics. -/
@[simp]
theorem sat_next_iff (T : Team AP) (φ : TeamLTLFormula AP) :
    (next φ).sat T ↔ φ.sat ((fun t : Trace AP ↦ t.drop 1) '' T) := by rfl

/-- Satisfaction of the globally operator under lax team semantics. -/
theorem sat_globally_iff (T : Team AP) (φ : TeamLTLFormula AP) :
    (globally φ).sat T ↔ ∀ f : T → NonemptyNatSet, φ.sat (teamShift T f) := by rfl

/-- Satisfaction of the until operator under lax team semantics. -/
theorem sat_untilOp_iff (T : Team AP) (φ ψ : TeamLTLFormula AP) :
    (untilOp φ ψ).sat T ↔
      ∃ f : T → NonemptyNatSet,
        ψ.sat (teamShift T f) ∧
          (untilLeftTeam T f = ∅ ∨
            ∀ f' : untilLeftTeam T f → NonemptyNatSet,
              StrictBefore (untilLeftTeam_subset T f) f' f →
                φ.sat (teamShift (untilLeftTeam T f) f')) := by rfl

/-- Satisfaction of Boolean disjunction under lax team semantics. -/
theorem sat_boolOr_iff (T : Team AP) (φ ψ : TeamLTLFormula AP) :
    (boolOr φ ψ).sat T ↔ φ.sat T ∨ ψ.sat T := by rfl

/-- Satisfaction of Boolean negation under lax team semantics. -/
@[simp]
theorem sat_boolNeg_iff (T : Team AP) (φ : TeamLTLFormula AP) :
    (boolNeg φ).sat T ↔ ¬ φ.sat T := by rfl

/-- Boolean disjunction is definable in `TeamLTL(~)` via `~(~φ ∧ ~ψ)` (`main.tex:961-966`). -/
theorem sat_boolOr_iff_boolNeg_and (T : Team AP) (φ ψ : TeamLTLFormula AP) :
    (boolOr φ ψ).sat T ↔ (boolNeg (and (boolNeg φ) (boolNeg ψ))).sat T := by
  simp only [sat_boolOr_iff, sat_boolNeg_iff, sat_and_iff]
  tauto

/-- Empty-team property for `TeamLTL(⋎)`: every `TeamLTL(⋎)` formula holds on `∅`. -/
theorem sat_empty_of_isTeamLTLBoolOr {φ : TeamLTLFormula AP} (h : φ.IsTeamLTLBoolOr) :
    φ.sat ∅ := by
  induction φ with
  | atom _ => intro t ht; exact False.elim ht
  | negAtom _ => intro t ht; exact False.elim ht
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact ⟨∅, ∅, Set.union_empty ∅, ihφ h.1, ihψ h.2⟩
  | next φ ih =>
      rw [sat_next_iff, Set.image_empty]
      exact ih h
  | globally φ ih =>
      intro f
      rw [teamShift_empty]
      exact ih h
  | untilOp φ ψ _ ihψ =>
      refine ⟨fun t ↦ False.elim t.property, ?_, Or.inl (untilLeftTeam_empty _)⟩
      rw [teamShift_empty]
      exact ihψ h.2
  | boolOr φ _ ihφ _ => exact Or.inl (ihφ h.1)
  | boolNeg _ => exact False.elim h

/-- Dualization `φ^d` pushing negation to the atomic level on `LTL` formulae
(`main.tex:1007-1011`). -/
def dual : TeamLTLFormula AP → TeamLTLFormula AP
  | atom p => negAtom p
  | negAtom p => atom p
  | or φ ψ => and (dual φ) (dual ψ)
  | and φ ψ => or (dual φ) (dual ψ)
  | next φ => next (dual φ)
  | globally φ => untilOp (or φ (dual φ)) (dual φ)
  | untilOp φ ψ => or (globally (dual ψ)) (untilOp (dual ψ) (and (dual φ) (dual ψ)))
  | boolOr φ ψ => and (dual φ) (dual ψ)
  | boolNeg φ => φ

/-- Dualization preserves the `LTL` fragment. -/
theorem IsLTL.dual {φ : TeamLTLFormula AP} (h : φ.IsLTL) : φ.dual.IsLTL := by
  induction φ with
  | atom _ => trivial
  | negAtom _ => trivial
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | next φ ih => exact ih h
  | globally φ ih => exact ⟨⟨h, ih h⟩, ih h⟩
  | untilOp φ ψ ihφ ihψ => exact ⟨ihψ h.2, ⟨ihψ h.2, ⟨ihφ h.1, ihψ h.2⟩⟩⟩
  | boolOr _ _ => exact False.elim h
  | boolNeg _ => exact False.elim h

/-- On `LTL` formulae, `dual` computes exact classical single-trace negation:
`t ⊨ φ^d ↔ ¬(t ⊨ φ)`. -/
theorem ltlSat_dual {φ : TeamLTLFormula AP} (h : φ.IsLTL) (t : Trace AP) :
    φ.dual.ltlSat t ↔ ¬ φ.ltlSat t := by
  induction φ generalizing t with
  | atom p => rfl
  | negAtom p =>
      change (p ∈ t 0) ↔ ¬ (p ∉ t 0)
      exact Classical.not_not.symm
  | or φ ψ ihφ ihψ =>
      change (φ.dual.ltlSat t ∧ ψ.dual.ltlSat t) ↔ ¬ (φ.ltlSat t ∨ ψ.ltlSat t)
      rw [ihφ h.1 t, ihψ h.2 t, not_or]
  | and φ ψ ihφ ihψ =>
      change (φ.dual.ltlSat t ∨ ψ.dual.ltlSat t) ↔ ¬ (φ.ltlSat t ∧ ψ.ltlSat t)
      rw [ihφ h.1 t, ihψ h.2 t, not_and_or]
  | next φ ih =>
      change φ.dual.ltlSat (t.drop 1) ↔ ¬ φ.ltlSat (t.drop 1)
      exact ih h (t.drop 1)
  | globally φ ih =>
      change (∃ i, φ.dual.ltlSat (t.drop i) ∧
        ∀ j < i, φ.ltlSat (t.drop j) ∨ φ.dual.ltlSat (t.drop j)) ↔
        ¬ ∀ i, φ.ltlSat (t.drop i)
      push Not
      constructor
      · rintro ⟨i, hi, _⟩
        exact ⟨i, (ih h (t.drop i)).mp hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, (ih h (t.drop i)).mpr hi, fun j _ ↦ ?_⟩
        rw [ih h (t.drop j)]
        exact Classical.em _
  | untilOp φ ψ ihφ ihψ =>
      change ((∀ i, ψ.dual.ltlSat (t.drop i)) ∨
        ∃ j, (φ.dual.ltlSat (t.drop j) ∧ ψ.dual.ltlSat (t.drop j)) ∧
          ∀ k < j, ψ.dual.ltlSat (t.drop k)) ↔
        ¬ ∃ i, ψ.ltlSat (t.drop i) ∧ ∀ j < i, φ.ltlSat (t.drop j)
      have hiff : ∀ k, ψ.dual.ltlSat (t.drop k) ↔ ¬ ψ.ltlSat (t.drop k) :=
        fun k ↦ ihψ h.2 (t.drop k)
      have hiffφ : ∀ k, φ.dual.ltlSat (t.drop k) ↔ ¬ φ.ltlSat (t.drop k) :=
        fun k ↦ ihφ h.1 (t.drop k)
      simp only [hiff, hiffφ]
      constructor
      · rintro (hnone | ⟨j, ⟨hjφ, hjψ⟩, hlt⟩) ⟨i, hiψ, hiφ⟩
        · exact hnone i hiψ
        · rcases lt_trichotomy j i with hji | rfl | hij
          · exact hjφ (hiφ j hji)
          · exact hjψ hiψ
          · exact hlt i hij hiψ
      · intro hnot
        classical
        by_cases hex : ∃ i, ψ.ltlSat (t.drop i)
        · right
          let i₀ := Nat.find hex
          have hi₀ : ψ.ltlSat (t.drop i₀) := Nat.find_spec hex
          have hmin : ∀ k < i₀, ¬ ψ.ltlSat (t.drop k) :=
            fun k hk ↦ Nat.find_min hex hk
          have hexj : ∃ j < i₀, ¬ φ.ltlSat (t.drop j) := by
            by_contra hall
            push Not at hall
            exact hnot ⟨i₀, hi₀, hall⟩
          obtain ⟨j, hji₀, hjφ⟩ := hexj
          exact ⟨j, ⟨hjφ, hmin j hji₀⟩, fun k hkj ↦ hmin k (lt_trans hkj hji₀)⟩
        · left
          push Not at hex
          exact hex
  | boolOr _ _ => exact False.elim h
  | boolNeg _ => exact False.elim h

/-- The existential shorthand `∃ β := ~ β^d` in `TeamLTL(~)` (`main.tex:1007-1011`). -/
def existsTrace (β : TeamLTLFormula AP) : TeamLTLFormula AP :=
  boolNeg (dual β)

/-- Satisfaction of `existsTrace β` equals `¬ β.dual.sat T`. -/
@[simp]
theorem sat_existsTrace_iff (T : Team AP) (β : TeamLTLFormula AP) :
    (existsTrace β).sat T ↔ ¬ β.dual.sat T := by
  rfl

/-- `existsTrace β` belongs to `left-dc-TeamLTL(~)` whenever `β` is an `LTL` formula. -/
theorem IsLTL.existsTrace_isLeftDC {β : TeamLTLFormula AP} (h : β.IsLTL) :
    (existsTrace β).IsLeftDC := by
  change β.dual.IsLeftDC
  exact h.dual.isTeamLTLBoolOr.isLeftDC

/-- Flatness of a `TeamLTL` formula (`main.tex:970-974`). -/
def IsFlat (φ : TeamLTLFormula AP) : Prop :=
  ∀ T : Team AP, φ.sat T ↔ ∀ t ∈ T, φ.sat {t}

/-- Characterization of `IsFlat`. -/
theorem isFlat_iff (φ : TeamLTLFormula AP) :
    φ.IsFlat ↔ ∀ T : Team AP, φ.sat T ↔ ∀ t ∈ T, φ.sat {t} := by rfl

/-- Downward closure of a `TeamLTL` formula (`main.tex:975-978`). -/
def IsDownwardClosed (φ : TeamLTLFormula AP) : Prop :=
  ∀ ⦃S T : Team AP⦄, S ⊆ T → φ.sat T → φ.sat S

/-- Characterization of `IsDownwardClosed`. -/
theorem isDownwardClosed_iff (φ : TeamLTLFormula AP) :
    φ.IsDownwardClosed ↔ ∀ ⦃S T : Team AP⦄, S ⊆ T → φ.sat T → φ.sat S := by rfl

end TeamLTLFormula

/-! ## Syntax and Semantics of `HyperLTL` -/

/-- Quantifier-free `HyperLTL` formulae over atomic propositions `AP` and trace variables `V`
(`main.tex:1032-1044`). -/
inductive HyperLTLQF (AP : Type u) (V : Type v) : Type (max u v) where
  /-- Indexed proposition `a_π`. -/
  | atom (a : AP) (π : V)
  /-- Negation `¬φ`. -/
  | neg (φ : HyperLTLQF AP V)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : HyperLTLQF AP V)
  /-- Next operator `X φ`. -/
  | next (φ : HyperLTLQF AP V)
  /-- Until operator `φ U ψ`. -/
  | untilOp (φ ψ : HyperLTLQF AP V)

/-- Full `HyperLTL` formulae in prenex normal form (`main.tex:1022-1031`). -/
inductive HyperLTL (AP : Type u) (V : Type v) : Type (max u v) where
  /-- Quantifier-free matrix `φ`. -/
  | qf (φ : HyperLTLQF AP V)
  /-- Existential trace quantifier `∃π. ψ`. -/
  | existsTrace (π : V) (ψ : HyperLTL AP V)
  /-- Universal trace quantifier `∀π. ψ`. -/
  | forallTrace (π : V) (ψ : HyperLTL AP V)

/-- A trace assignment `ρ : V → TR` (`main.tex:1049-1050`). -/
abbrev TraceAssign (AP : Type u) (V : Type v) : Type (max u v) :=
  V → Trace AP

namespace TraceAssign

variable {AP : Type u} {V : Type v}

/-- The default trace assignment mapping every variable to `emptyTrace AP`. -/
def empty (AP : Type u) (V : Type v) : TraceAssign AP V :=
  fun _ ↦ emptyTrace AP

/-- Evaluation of `TraceAssign.empty`. -/
@[simp]
theorem empty_apply (AP : Type u) (V : Type v) (v : V) :
    TraceAssign.empty AP V v = emptyTrace AP := by rfl

/-- Pointwise suffix shift `ρ[i, ∞](π) = ρ(π)[i, ∞]` (`main.tex:1051-1053`). -/
def drop (i : ℕ) (ρ : TraceAssign AP V) : TraceAssign AP V :=
  fun v ↦ (ρ v).drop i

/-- Evaluation of `TraceAssign.drop`. -/
@[simp]
theorem drop_apply (i : ℕ) (ρ : TraceAssign AP V) (v : V) :
    (ρ.drop i) v = (ρ v).drop i := by
  rfl

/-- `ρ[0, ∞] = ρ`. -/
@[simp]
theorem drop_zero (ρ : TraceAssign AP V) : ρ.drop 0 = ρ := by
  funext v
  exact Cslib.ωSequence.drop_zero

/-- Iterated drop `(ρ[m, ∞])[n, ∞] = ρ[m + n, ∞]`. -/
@[simp]
theorem drop_drop (n m : ℕ) (ρ : TraceAssign AP V) :
    (ρ.drop m).drop n = ρ.drop (m + n) := by
  funext v
  exact Cslib.ωSequence.drop_drop n m (ρ v)

/-- Trace assignment update `ρ[π ↦ t]` (`main.tex:1054-1056`). -/
noncomputable def update (ρ : TraceAssign AP V) (π : V) (t : Trace AP) : TraceAssign AP V :=
  fun v ↦ by classical exact if v = π then t else ρ v

/-- Reading the updated variable returns the new trace. -/
@[simp]
theorem update_same (ρ : TraceAssign AP V) (π : V) (t : Trace AP) :
    ρ.update π t π = t := by
  classical
  simp [update]

/-- Reading a different variable leaves the assignment unchanged. -/
theorem update_ne (ρ : TraceAssign AP V) {π v : V} (h : v ≠ π) (t : Trace AP) :
    ρ.update π t v = ρ v := by
  classical
  simp [update, h]

/-- Dropping commutes with updating a trace assignment. -/
theorem drop_update (i : ℕ) (ρ : TraceAssign AP V) (π : V) (t : Trace AP) :
    (ρ.update π t).drop i = (ρ.drop i).update π (t.drop i) := by
  funext v
  classical
  by_cases h : v = π
  · subst h; simp
  · simp [update_ne _ h]

/-- Overwriting the same variable twice keeps the second value. -/
@[simp]
theorem update_overwrite (ρ : TraceAssign AP V) (π : V) (t₁ t₂ : Trace AP) :
    (ρ.update π t₁).update π t₂ = ρ.update π t₂ := by
  funext v
  classical
  by_cases h : v = π
  · subst h; simp
  · simp [update_ne _ h]

/-- Updating distinct variables commutes. -/
theorem update_comm (ρ : TraceAssign AP V) {π₁ π₂ : V} (h : π₁ ≠ π₂) (t₁ t₂ : Trace AP) :
    (ρ.update π₁ t₁).update π₂ t₂ = (ρ.update π₂ t₂).update π₁ t₁ := by
  funext v
  classical
  by_cases h₁ : v = π₁
  · subst h₁
    simp [update_ne _ h]
  · by_cases h₂ : v = π₂
    · subst h₂
      simp [update_ne _ (Ne.symm h)]
    · simp [update_ne _ h₁, update_ne _ h₂]

end TraceAssign

namespace HyperLTLQF

variable {AP : Type u} {V : Type v}

/-- Derived conjunction `φ ∧ ψ := ¬(¬φ ∨ ¬ψ)` in quantifier-free `HyperLTL`. -/
def and (φ ψ : HyperLTLQF AP V) : HyperLTLQF AP V :=
  neg (or (neg φ) (neg ψ))

/-- Derived globally operator `G φ := ¬((φ ∨ ¬φ) U ¬φ)` in quantifier-free `HyperLTL`. -/
def globally (φ : HyperLTLQF AP V) : HyperLTLQF AP V :=
  neg (untilOp (or φ (neg φ)) (neg φ))

/-- Semantics of quantifier-free `HyperLTL` formulae (`main.tex:1074-1096`). -/
def sat (ρ : TraceAssign AP V) : HyperLTLQF AP V → Prop
  | atom a π => a ∈ ρ π 0
  | neg φ => ¬ sat ρ φ
  | or φ ψ => sat ρ φ ∨ sat ρ ψ
  | next φ => sat (ρ.drop 1) φ
  | untilOp φ ψ => ∃ i : ℕ, sat (ρ.drop i) ψ ∧ ∀ j < i, sat (ρ.drop j) φ

/-- Satisfaction of an atom `a_π`. -/
@[simp]
theorem sat_atom_iff (ρ : TraceAssign AP V) (a : AP) (π : V) :
    (atom a π).sat ρ ↔ a ∈ ρ π 0 := by rfl

/-- Satisfaction of negation. -/
@[simp]
theorem sat_neg_iff (ρ : TraceAssign AP V) (φ : HyperLTLQF AP V) :
    (neg φ).sat ρ ↔ ¬ φ.sat ρ := by rfl

/-- Satisfaction of disjunction. -/
theorem sat_or_iff (ρ : TraceAssign AP V) (φ ψ : HyperLTLQF AP V) :
    (or φ ψ).sat ρ ↔ φ.sat ρ ∨ ψ.sat ρ := by rfl

/-- Satisfaction of next. -/
@[simp]
theorem sat_next_iff (ρ : TraceAssign AP V) (φ : HyperLTLQF AP V) :
    (next φ).sat ρ ↔ φ.sat (ρ.drop 1) := by rfl

/-- Satisfaction of until. -/
theorem sat_untilOp_iff (ρ : TraceAssign AP V) (φ ψ : HyperLTLQF AP V) :
    (untilOp φ ψ).sat ρ ↔ ∃ i : ℕ, ψ.sat (ρ.drop i) ∧ ∀ j < i, φ.sat (ρ.drop j) := by rfl

/-- Satisfaction of derived conjunction. -/
theorem sat_and_iff (ρ : TraceAssign AP V) (φ ψ : HyperLTLQF AP V) :
    (and φ ψ).sat ρ ↔ φ.sat ρ ∧ ψ.sat ρ := by
  simp only [and, sat_neg_iff, sat_or_iff]
  tauto

/-- Satisfaction of derived globally operator. -/
theorem sat_globally_iff (ρ : TraceAssign AP V) (φ : HyperLTLQF AP V) :
    (globally φ).sat ρ ↔ ∀ i : ℕ, φ.sat (ρ.drop i) := by
  simp only [globally, sat_neg_iff, sat_untilOp_iff, sat_or_iff]
  constructor
  · intro h i
    by_contra hi
    exact h ⟨i, hi, fun j _ ↦ Classical.em _⟩
  · rintro hall ⟨i, hi, _⟩
    exact hi (hall i)

/-- Free (and all) trace variables occurring in a quantifier-free `HyperLTL` formula. -/
def freeVars : HyperLTLQF AP V → Set V
  | atom _ π => {π}
  | neg φ => freeVars φ
  | or φ ψ => freeVars φ ∪ freeVars ψ
  | next φ => freeVars φ
  | untilOp φ ψ => freeVars φ ∪ freeVars ψ

/-- Free variables of an atom. -/
@[simp] theorem freeVars_atom (a : AP) (π : V) : (atom a π).freeVars = {π} := by rfl
/-- Free variables of negation. -/
@[simp] theorem freeVars_neg (φ : HyperLTLQF AP V) : (neg φ).freeVars = φ.freeVars := by rfl
/-- Free variables of disjunction. -/
@[simp] theorem freeVars_or (φ ψ : HyperLTLQF AP V) :
    (or φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
/-- Free variables of next. -/
@[simp] theorem freeVars_next (φ : HyperLTLQF AP V) : (next φ).freeVars = φ.freeVars := by rfl
/-- Free variables of until. -/
@[simp] theorem freeVars_untilOp (φ ψ : HyperLTLQF AP V) :
    (untilOp φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

/-- Every quantifier-free `HyperLTL` formula has at least one free trace variable. -/
theorem freeVars_nonempty (φ : HyperLTLQF AP V) : φ.freeVars.Nonempty := by
  induction φ with
  | atom _ π => exact ⟨π, Set.mem_singleton π⟩
  | neg _ ih => exact ih
  | or _ _ ih _ => exact ih.mono Set.subset_union_left
  | next _ ih => exact ih
  | untilOp _ _ ih _ => exact ih.mono Set.subset_union_left

/-- The set of free variables of any quantifier-free `HyperLTL` formula is finite. -/
theorem freeVars_finite (φ : HyperLTLQF AP V) : φ.freeVars.Finite := by
  induction φ with
  | atom _ π => exact Set.finite_singleton π
  | neg _ ih => exact ih
  | or _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | next _ ih => exact ih
  | untilOp _ _ ih₁ ih₂ => exact ih₁.union ih₂

/-- Free variables of derived conjunction. -/
@[simp]
theorem freeVars_and (φ ψ : HyperLTLQF AP V) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  rfl

/-- Free variables of derived globally operator. -/
@[simp]
theorem freeVars_globally (φ : HyperLTLQF AP V) :
    (globally φ).freeVars = φ.freeVars := by
  change (φ.freeVars ∪ φ.freeVars) ∪ φ.freeVars = φ.freeVars
  simp

/-- Every quantifier-free `HyperLTL` formula contains at least one atomic proposition. -/
def someAtom : HyperLTLQF AP V → AP
  | atom a _ => a
  | neg φ => φ.someAtom
  | or φ _ => φ.someAtom
  | next φ => φ.someAtom
  | untilOp φ _ => φ.someAtom

/-- Rename trace variables inside a quantifier-free `HyperLTL` formula. -/
def rename (σ : V → V) : HyperLTLQF AP V → HyperLTLQF AP V
  | atom a π => atom a (σ π)
  | neg φ => neg (rename σ φ)
  | or φ ψ => or (rename σ φ) (rename σ ψ)
  | next φ => next (rename σ φ)
  | untilOp φ ψ => untilOp (rename σ φ) (rename σ ψ)

/-- Free variables of a renamed quantifier-free formula are the image under `σ`. -/
theorem freeVars_rename (σ : V → V) (φ : HyperLTLQF AP V) :
    (φ.rename σ).freeVars = σ '' φ.freeVars := by
  induction φ with
  | atom _ π => simp [rename, freeVars]
  | neg _ ih => exact ih
  | or _ _ ih₁ ih₂ => simp [rename, freeVars, ih₁, ih₂, Set.image_union]
  | next _ ih => exact ih
  | untilOp _ _ ih₁ ih₂ => simp [rename, freeVars, ih₁, ih₂, Set.image_union]

/-- Semantics of a renamed quantifier-free `HyperLTL` formula. -/
theorem sat_rename (σ : V → V) (ρ : TraceAssign AP V) (φ : HyperLTLQF AP V) :
    (φ.rename σ).sat ρ ↔ φ.sat (ρ ∘ σ) := by
  induction φ generalizing ρ with
  | atom a π => rfl
  | neg φ ih =>
      simp only [rename, sat_neg_iff, ih ρ]
  | or φ ψ ihφ ihψ =>
      simp only [rename, sat_or_iff, ihφ ρ, ihψ ρ]
  | next φ ih =>
      have hdrop : (ρ.drop 1) ∘ σ = TraceAssign.drop 1 (ρ ∘ σ) := rfl
      simp only [rename, sat_next_iff, ih (ρ.drop 1), hdrop]
  | untilOp φ ψ ihφ ihψ =>
      simp only [rename, sat_untilOp_iff]
      constructor
      · rintro ⟨i, hi, hj⟩
        exact ⟨i, (ihψ (ρ.drop i)).mp hi, fun j hji ↦ (ihφ (ρ.drop j)).mp (hj j hji)⟩
      · rintro ⟨i, hi, hj⟩
        exact ⟨i, (ihψ (ρ.drop i)).mpr hi, fun j hji ↦ (ihφ (ρ.drop j)).mpr (hj j hji)⟩

/-- Coincidence lemma for quantifier-free `HyperLTL`: satisfaction depends only on the
values of `ρ` on `freeVars φ`. -/
theorem sat_congr_freeVars {ρ₁ ρ₂ : TraceAssign AP V} {φ : HyperLTLQF AP V}
    (h : ∀ v ∈ φ.freeVars, ρ₁ v = ρ₂ v) :
    φ.sat ρ₁ ↔ φ.sat ρ₂ := by
  induction φ generalizing ρ₁ ρ₂ with
  | atom a π =>
      have hπ : ρ₁ π = ρ₂ π := h π (Set.mem_singleton π)
      simp only [sat_atom_iff, hπ]
  | neg φ ih =>
      simp only [sat_neg_iff, ih h]
  | or φ ψ ihφ ihψ =>
      have h₁ : ∀ v ∈ φ.freeVars, ρ₁ v = ρ₂ v := fun v hv ↦ h v (Or.inl hv)
      have h₂ : ∀ v ∈ ψ.freeVars, ρ₁ v = ρ₂ v := fun v hv ↦ h v (Or.inr hv)
      simp only [sat_or_iff, ihφ h₁, ihψ h₂]
  | next φ ih =>
      apply ih
      intro v hv
      simp only [TraceAssign.drop_apply, h v hv]
  | untilOp φ ψ ihφ ihψ =>
      have h₁ : ∀ i v, v ∈ φ.freeVars → (ρ₁.drop i) v = (ρ₂.drop i) v := fun i v hv ↦ by
        simp only [TraceAssign.drop_apply, h v (Or.inl hv)]
      have h₂ : ∀ i v, v ∈ ψ.freeVars → (ρ₁.drop i) v = (ρ₂.drop i) v := fun i v hv ↦ by
        simp only [TraceAssign.drop_apply, h v (Or.inr hv)]
      simp only [sat_untilOp_iff]
      constructor
      · rintro ⟨i, hi, hj⟩
        exact ⟨i, (ihψ (h₂ i)).mp hi, fun j hji ↦ (ihφ (h₁ j)).mp (hj j hji)⟩
      · rintro ⟨i, hi, hj⟩
        exact ⟨i, (ihψ (h₂ i)).mpr hi, fun j hji ↦ (ihφ (h₁ j)).mpr (hj j hji)⟩

end HyperLTLQF

namespace HyperLTL

variable {AP : Type u} {V : Type v}

/-- Semantics of `HyperLTL` formulae `ρ ⊨_T ψ` (`main.tex:1058-1097`). -/
noncomputable def sat (T : Team AP) (ρ : TraceAssign AP V) : HyperLTL AP V → Prop
  | qf φ => φ.sat ρ
  | existsTrace π ψ => ∃ t ∈ T, sat T (ρ.update π t) ψ
  | forallTrace π ψ => ∀ t ∈ T, sat T (ρ.update π t) ψ

/-- Satisfaction of a quantifier-free `HyperLTL` formula. -/
@[simp]
theorem sat_qf_iff (T : Team AP) (ρ : TraceAssign AP V) (φ : HyperLTLQF AP V) :
    (qf φ).sat T ρ ↔ φ.sat ρ := by rfl

/-- Satisfaction of an existentially quantified `HyperLTL` formula. -/
theorem sat_existsTrace_iff (T : Team AP) (ρ : TraceAssign AP V) (π : V)
    (ψ : HyperLTL AP V) :
    (existsTrace π ψ).sat T ρ ↔ ∃ t ∈ T, ψ.sat T (ρ.update π t) := by rfl

/-- Satisfaction of a universally quantified `HyperLTL` formula. -/
theorem sat_forallTrace_iff (T : Team AP) (ρ : TraceAssign AP V) (π : V)
    (ψ : HyperLTL AP V) :
    (forallTrace π ψ).sat T ρ ↔ ∀ t ∈ T, ψ.sat T (ρ.update π t) := by rfl

/-- Sentence satisfaction `∅ ⊨_T ψ` (`main.tex:1336`), evaluated at the default empty
assignment (which coincides with evaluation at any assignment for closed sentences). -/
noncomputable def satSentence (T : Team AP) (ψ : HyperLTL AP V) : Prop :=
  ψ.sat T (TraceAssign.empty AP V)

/-- Characterization of `satSentence`. -/
theorem satSentence_iff (T : Team AP) (ψ : HyperLTL AP V) :
    ψ.satSentence T ↔ ψ.sat T (TraceAssign.empty AP V) := by rfl

/-- Free trace variables of a `HyperLTL` formula. -/
def freeVars : HyperLTL AP V → Set V
  | qf φ => φ.freeVars
  | existsTrace π ψ => freeVars ψ \ {π}
  | forallTrace π ψ => freeVars ψ \ {π}

/-- Free variables of `qf`. -/
@[simp] theorem freeVars_qf (φ : HyperLTLQF AP V) : (qf φ).freeVars = φ.freeVars := by rfl
/-- Free variables of `existsTrace`. -/
@[simp] theorem freeVars_existsTrace (π : V) (ψ : HyperLTL AP V) :
    (existsTrace π ψ).freeVars = ψ.freeVars \ {π} := by rfl
/-- Free variables of `forallTrace`. -/
@[simp] theorem freeVars_forallTrace (π : V) (ψ : HyperLTL AP V) :
    (forallTrace π ψ).freeVars = ψ.freeVars \ {π} := by rfl

/-- All trace variables (free or bound) occurring in a `HyperLTL` formula. -/
def allVars : HyperLTL AP V → Set V
  | qf φ => φ.freeVars
  | existsTrace π ψ => insert π (allVars ψ)
  | forallTrace π ψ => insert π (allVars ψ)

/-- All variables of `qf`. -/
@[simp] theorem allVars_qf (φ : HyperLTLQF AP V) : (qf φ).allVars = φ.freeVars := by rfl
/-- All variables of `existsTrace`. -/
@[simp] theorem allVars_existsTrace (π : V) (ψ : HyperLTL AP V) :
    (existsTrace π ψ).allVars = insert π ψ.allVars := by rfl
/-- All variables of `forallTrace`. -/
@[simp] theorem allVars_forallTrace (π : V) (ψ : HyperLTL AP V) :
    (forallTrace π ψ).allVars = insert π ψ.allVars := by rfl

/-- Every free variable of a `HyperLTL` formula occurs in `allVars`. -/
theorem freeVars_subset_allVars (ψ : HyperLTL AP V) : ψ.freeVars ⊆ ψ.allVars := by
  induction ψ with
  | qf _ => exact Set.Subset.rfl
  | existsTrace π ψ ih =>
      intro v hv
      exact Or.inr (ih hv.1)
  | forallTrace π ψ ih =>
      intro v hv
      exact Or.inr (ih hv.1)

/-- The set of all variables occurring in a `HyperLTL` formula is finite. -/
theorem allVars_finite (ψ : HyperLTL AP V) : ψ.allVars.Finite := by
  induction ψ with
  | qf φ => exact φ.freeVars_finite
  | existsTrace π _ ih => exact ih.insert π
  | forallTrace π _ ih => exact ih.insert π

/-- The set of free variables of a `HyperLTL` formula is finite. -/
theorem freeVars_finite (ψ : HyperLTL AP V) : ψ.freeVars.Finite :=
  ψ.allVars_finite.subset ψ.freeVars_subset_allVars

/-- A `HyperLTL` formula is a closed sentence iff it has no free trace variables. -/
def IsClosed (ψ : HyperLTL AP V) : Prop :=
  ψ.freeVars = ∅

/-- Characterization of `IsClosed`. -/
theorem isClosed_iff (ψ : HyperLTL AP V) : ψ.IsClosed ↔ ψ.freeVars = ∅ := by rfl

/-- Every closed `HyperLTL` sentence begins with a trace quantifier (not quantifier-free). -/
theorem not_isClosed_qf (φ : HyperLTLQF AP V) : ¬ (qf φ).IsClosed := by
  intro h
  obtain ⟨π, hπ⟩ := φ.freeVars_nonempty
  have : π ∈ (∅ : Set V) := h ▸ hπ
  exact this

/-- Every `HyperLTL` formula contains at least one atomic proposition. -/
def someAtom : HyperLTL AP V → AP
  | qf φ => φ.someAtom
  | existsTrace _ ψ => ψ.someAtom
  | forallTrace _ ψ => ψ.someAtom

/-- Coincidence lemma for `HyperLTL`: satisfaction depends only on `ρ` on `freeVars ψ`. -/
theorem sat_congr_freeVars {T : Team AP} {ρ₁ ρ₂ : TraceAssign AP V} {ψ : HyperLTL AP V}
    (h : ∀ v ∈ ψ.freeVars, ρ₁ v = ρ₂ v) :
    ψ.sat T ρ₁ ↔ ψ.sat T ρ₂ := by
  induction ψ generalizing ρ₁ ρ₂ with
  | qf φ => exact HyperLTLQF.sat_congr_freeVars h
  | existsTrace π ψ ih =>
      simp only [sat_existsTrace_iff]
      apply exists_congr
      intro t
      apply and_congr_right
      intro _
      apply ih
      intro v hv
      by_cases hvπ : v = π
      · subst hvπ; simp
      · rw [TraceAssign.update_ne _ hvπ, TraceAssign.update_ne _ hvπ]
        exact h v ⟨hv, hvπ⟩
  | forallTrace π ψ ih =>
      simp only [sat_forallTrace_iff]
      apply forall_congr'
      intro t
      apply imp_congr_right
      intro _
      apply ih
      intro v hv
      by_cases hvπ : v = π
      · subst hvπ; simp
      · rw [TraceAssign.update_ne _ hvπ, TraceAssign.update_ne _ hvπ]
        exact h v ⟨hv, hvπ⟩

/-- Closed `HyperLTL` sentences have assignment-independent satisfaction. -/
theorem sat_iff_satSentence_of_isClosed {T : Team AP} {ψ : HyperLTL AP V}
    (hclosed : ψ.IsClosed) (ρ : TraceAssign AP V) :
    ψ.sat T ρ ↔ ψ.satSentence T :=
  sat_congr_freeVars (fun v hv ↦ False.elim (by rw [hclosed] at hv; exact hv))

/-- Universal fragment `∀*HyperLTL`: no existential trace quantifiers (`main.tex:1099-1103`). -/
def IsUniversal : HyperLTL AP V → Prop
  | qf _ => True
  | existsTrace _ _ => False
  | forallTrace _ ψ => IsUniversal ψ

/-- Quantifier-free formulae are universal. -/
@[simp] theorem isUniversal_qf (φ : HyperLTLQF AP V) : (qf φ).IsUniversal := by trivial
/-- Existentially quantified formulae are not universal. -/
@[simp] theorem not_isUniversal_existsTrace (π : V) (ψ : HyperLTL AP V) :
    ¬ (existsTrace π ψ).IsUniversal := by
  intro h; exact h
/-- Characterization of `IsUniversal` on `forallTrace`. -/
@[simp] theorem isUniversal_forallTrace_iff (π : V) (ψ : HyperLTL AP V) :
    (forallTrace π ψ).IsUniversal ↔ ψ.IsUniversal := by rfl

/-- One-variable fragment `QHyperLTL`: all occurring trace variables coincide
(`main.tex:1106`). -/
def IsOneVar (ψ : HyperLTL AP V) : Prop :=
  ∃ π : V, ∀ v ∈ ψ.allVars, v = π

/-- Characterization of `IsOneVar`. -/
theorem isOneVar_iff (ψ : HyperLTL AP V) :
    ψ.IsOneVar ↔ ∃ π : V, ∀ v ∈ ψ.allVars, v = π := by rfl

/-- One-variable universal fragment `∀HyperLTL` (`main.tex:1104-1105`). -/
def IsOneVarUniversal (ψ : HyperLTL AP V) : Prop :=
  ψ.IsUniversal ∧ ψ.IsOneVar

/-- Characterization of `IsOneVarUniversal`. -/
theorem isOneVarUniversal_iff (ψ : HyperLTL AP V) :
    ψ.IsOneVarUniversal ↔ ψ.IsUniversal ∧ ψ.IsOneVar := by rfl

/-- Quantifier-block negation dual `Q₁⁻π₁ … Qₙ⁻πₙ ¬φ` (`main.tex:1221-1231`). -/
def dual : HyperLTL AP V → HyperLTL AP V
  | qf φ => qf (HyperLTLQF.neg φ)
  | existsTrace π ψ => forallTrace π (dual ψ)
  | forallTrace π ψ => existsTrace π (dual ψ)

/-- `dual` on a quantifier-free formula. -/
@[simp] theorem dual_qf (φ : HyperLTLQF AP V) : (qf φ).dual = qf (HyperLTLQF.neg φ) := by rfl
/-- `dual` on an existential formula. -/
@[simp] theorem dual_existsTrace (π : V) (ψ : HyperLTL AP V) :
    (existsTrace π ψ).dual = forallTrace π ψ.dual := by rfl
/-- `dual` on a universal formula. -/
@[simp] theorem dual_forallTrace (π : V) (ψ : HyperLTL AP V) :
    (forallTrace π ψ).dual = existsTrace π ψ.dual := by rfl

/-- `dual` preserves `freeVars`. -/
@[simp]
theorem freeVars_dual (ψ : HyperLTL AP V) : ψ.dual.freeVars = ψ.freeVars := by
  induction ψ with
  | qf _ => rfl
  | existsTrace π _ ih => simp [dual, freeVars, ih]
  | forallTrace π _ ih => simp [dual, freeVars, ih]

/-- `dual` preserves `allVars`. -/
@[simp]
theorem allVars_dual (ψ : HyperLTL AP V) : ψ.dual.allVars = ψ.allVars := by
  induction ψ with
  | qf _ => rfl
  | existsTrace π _ ih => simp [dual, allVars, ih]
  | forallTrace π _ ih => simp [dual, allVars, ih]

/-- `dual` preserves closedness. -/
theorem IsClosed.dual {ψ : HyperLTL AP V} (h : ψ.IsClosed) : ψ.dual.IsClosed := by
  change ψ.dual.freeVars = ∅
  rw [freeVars_dual]
  exact h

/-- `dual` preserves the one-variable fragment. -/
theorem IsOneVar.dual {ψ : HyperLTL AP V} (h : ψ.IsOneVar) : ψ.dual.IsOneVar := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, fun v hv ↦ hπ v (allVars_dual ψ ▸ hv)⟩

/-- Remark 1 (`rem:neghyltl`, `main.tex:1221-1231`): negating a `HyperLTL` formula flips every
quantifier in the prefix and negates the quantifier-free body. -/
theorem sat_dual (T : Team AP) (ρ : TraceAssign AP V) (ψ : HyperLTL AP V) :
    ψ.dual.sat T ρ ↔ ¬ ψ.sat T ρ := by
  induction ψ generalizing ρ with
  | qf φ => rfl
  | existsTrace π ψ ih =>
      simp only [dual, sat_forallTrace_iff, sat_existsTrace_iff, not_exists, not_and]
      exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ ih (ρ.update π t)
  | forallTrace π ψ ih =>
      simp only [dual, sat_existsTrace_iff, sat_forallTrace_iff, not_forall, exists_prop]
      exact exists_congr fun t ↦ and_congr_right fun _ ↦ ih (ρ.update π t)

end HyperLTL

/-! ## Positive and Full Boolean Closures -/

/-- Positive Boolean closure `PBC(L)` of a logic `L` (`main.tex:1114-1118`): closure under
binary conjunction `∧` and disjunction `∨`. -/
inductive PosBoolClosure (L : Type w) : Type w where
  /-- Base formula from `L`. -/
  | atom (φ : L)
  /-- Conjunction `Φ ∧ Ψ`. -/
  | and (Φ Ψ : PosBoolClosure L)
  /-- Disjunction `Φ ∨ Ψ`. -/
  | or (Φ Ψ : PosBoolClosure L)

namespace PosBoolClosure

variable {L : Type w}

/-- Semantics of `PosBoolClosure L` lifted from base-logic satisfaction `sat`. -/
def eval (sat : L → Prop) : PosBoolClosure L → Prop
  | atom φ => sat φ
  | and Φ Ψ => eval sat Φ ∧ eval sat Ψ
  | or Φ Ψ => eval sat Φ ∨ eval sat Ψ

/-- Satisfaction of an atomic formula in `PosBoolClosure`. -/
@[simp]
theorem eval_atom (sat : L → Prop) (φ : L) : (atom φ).eval sat ↔ sat φ := by rfl

/-- Satisfaction of conjunction in `PosBoolClosure`. -/
theorem eval_and (sat : L → Prop) (Φ Ψ : PosBoolClosure L) :
    (and Φ Ψ).eval sat ↔ Φ.eval sat ∧ Ψ.eval sat := by rfl

/-- Satisfaction of disjunction in `PosBoolClosure`. -/
theorem eval_or (sat : L → Prop) (Φ Ψ : PosBoolClosure L) :
    (or Φ Ψ).eval sat ↔ Φ.eval sat ∨ Ψ.eval sat := by rfl

/-- Predicate stating that every atomic leaf satisfies `P`. -/
def AllAtoms (P : L → Prop) : PosBoolClosure L → Prop
  | atom φ => P φ
  | and Φ Ψ => AllAtoms P Φ ∧ AllAtoms P Ψ
  | or Φ Ψ => AllAtoms P Φ ∧ AllAtoms P Ψ

/-- Characterization of `AllAtoms` on `atom`. -/
@[simp] theorem allAtoms_atom (P : L → Prop) (φ : L) : (atom φ).AllAtoms P ↔ P φ := by rfl
/-- Characterization of `AllAtoms` on `and`. -/
theorem allAtoms_and_iff (P : L → Prop) (Φ Ψ : PosBoolClosure L) :
    (and Φ Ψ).AllAtoms P ↔ Φ.AllAtoms P ∧ Ψ.AllAtoms P := by rfl
/-- Characterization of `AllAtoms` on `or`. -/
theorem allAtoms_or_iff (P : L → Prop) (Φ Ψ : PosBoolClosure L) :
    (or Φ Ψ).AllAtoms P ↔ Φ.AllAtoms P ∧ Ψ.AllAtoms P := by rfl

/-- Monotonicity of `AllAtoms`. -/
theorem AllAtoms.mono {P Q : L → Prop} (hPQ : ∀ φ, P φ → Q φ) {Φ : PosBoolClosure L}
    (h : Φ.AllAtoms P) : Φ.AllAtoms Q := by
  induction Φ with
  | atom φ => exact hPQ φ h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- Evaluation is preserved when base satisfaction agrees on all atoms satisfying `P`. -/
theorem eval_congr_of_allAtoms {P : L → Prop} {sat₁ sat₂ : L → Prop} {Φ : PosBoolClosure L}
    (hP : Φ.AllAtoms P) (heq : ∀ φ, P φ → (sat₁ φ ↔ sat₂ φ)) :
    Φ.eval sat₁ ↔ Φ.eval sat₂ := by
  induction Φ with
  | atom φ => exact heq φ hP
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hP.1) (ih₂ hP.2)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hP.1) (ih₂ hP.2)

end PosBoolClosure

/-- Full Boolean closure `BC(L)` of a logic `L` (`main.tex:1110-1113`): closure under
conjunction `∧`, disjunction `∨`, and negation `¬`. -/
inductive BoolClosure (L : Type w) : Type w where
  /-- Base formula from `L`. -/
  | atom (φ : L)
  /-- Conjunction `Φ ∧ Ψ`. -/
  | and (Φ Ψ : BoolClosure L)
  /-- Disjunction `Φ ∨ Ψ`. -/
  | or (Φ Ψ : BoolClosure L)
  /-- Negation `¬Φ`. -/
  | neg (Φ : BoolClosure L)

namespace BoolClosure

variable {L : Type w}

/-- Semantics of `BoolClosure L` lifted from base-logic satisfaction `sat`. -/
def eval (sat : L → Prop) : BoolClosure L → Prop
  | atom φ => sat φ
  | and Φ Ψ => eval sat Φ ∧ eval sat Ψ
  | or Φ Ψ => eval sat Φ ∨ eval sat Ψ
  | neg Φ => ¬ eval sat Φ

/-- Satisfaction of an atomic formula in `BoolClosure`. -/
@[simp]
theorem eval_atom (sat : L → Prop) (φ : L) : (atom φ).eval sat ↔ sat φ := by rfl

/-- Satisfaction of conjunction in `BoolClosure`. -/
theorem eval_and (sat : L → Prop) (Φ Ψ : BoolClosure L) :
    (and Φ Ψ).eval sat ↔ Φ.eval sat ∧ Ψ.eval sat := by rfl

/-- Satisfaction of disjunction in `BoolClosure`. -/
theorem eval_or (sat : L → Prop) (Φ Ψ : BoolClosure L) :
    (or Φ Ψ).eval sat ↔ Φ.eval sat ∨ Ψ.eval sat := by rfl

/-- Satisfaction of negation in `BoolClosure`. -/
@[simp]
theorem eval_neg (sat : L → Prop) (Φ : BoolClosure L) :
    (neg Φ).eval sat ↔ ¬ Φ.eval sat := by rfl

/-- Predicate stating that every atomic leaf satisfies `P`. -/
def AllAtoms (P : L → Prop) : BoolClosure L → Prop
  | atom φ => P φ
  | and Φ Ψ => AllAtoms P Φ ∧ AllAtoms P Ψ
  | or Φ Ψ => AllAtoms P Φ ∧ AllAtoms P Ψ
  | neg Φ => AllAtoms P Φ

/-- Characterization of `AllAtoms` on `atom`. -/
@[simp] theorem allAtoms_atom (P : L → Prop) (φ : L) : (atom φ).AllAtoms P ↔ P φ := by rfl
/-- Characterization of `AllAtoms` on `and`. -/
theorem allAtoms_and_iff (P : L → Prop) (Φ Ψ : BoolClosure L) :
    (and Φ Ψ).AllAtoms P ↔ Φ.AllAtoms P ∧ Ψ.AllAtoms P := by rfl
/-- Characterization of `AllAtoms` on `or`. -/
theorem allAtoms_or_iff (P : L → Prop) (Φ Ψ : BoolClosure L) :
    (or Φ Ψ).AllAtoms P ↔ Φ.AllAtoms P ∧ Ψ.AllAtoms P := by rfl
/-- Characterization of `AllAtoms` on `neg`. -/
@[simp] theorem allAtoms_neg_iff (P : L → Prop) (Φ : BoolClosure L) :
    (neg Φ).AllAtoms P ↔ Φ.AllAtoms P := by rfl

/-- Monotonicity of `AllAtoms`. -/
theorem AllAtoms.mono {P Q : L → Prop} (hPQ : ∀ φ, P φ → Q φ) {Φ : BoolClosure L}
    (h : Φ.AllAtoms P) : Φ.AllAtoms Q := by
  induction Φ with
  | atom φ => exact hPQ φ h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | neg _ ih => exact ih h

/-- Evaluation is preserved when base satisfaction agrees on all atoms satisfying `P`. -/
theorem eval_congr_of_allAtoms {P : L → Prop} {sat₁ sat₂ : L → Prop} {Φ : BoolClosure L}
    (hP : Φ.AllAtoms P) (heq : ∀ φ, P φ → (sat₁ φ ↔ sat₂ φ)) :
    Φ.eval sat₁ ↔ Φ.eval sat₂ := by
  induction Φ with
  | atom φ => exact heq φ hP
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hP.1) (ih₂ hP.2)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hP.1) (ih₂ hP.2)
  | neg _ ih => exact not_congr (ih hP)

/-- Canonical embedding of `PosBoolClosure L` into `BoolClosure L`. -/
def ofPos : PosBoolClosure L → BoolClosure L
  | .atom φ => .atom φ
  | .and Φ Ψ => .and (ofPos Φ) (ofPos Ψ)
  | .or Φ Ψ => .or (ofPos Φ) (ofPos Ψ)

/-- `ofPos` preserves evaluation. -/
@[simp]
theorem eval_ofPos (sat : L → Prop) (Φ : PosBoolClosure L) :
    (ofPos Φ).eval sat ↔ Φ.eval sat := by
  induction Φ with
  | atom _ => rfl
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- `ofPos` preserves `AllAtoms`. -/
theorem allAtoms_ofPos {P : L → Prop} {Φ : PosBoolClosure L} :
    (ofPos Φ).AllAtoms P ↔ Φ.AllAtoms P := by
  induction Φ with
  | atom _ => rfl
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂

end BoolClosure

/-! ## Expressivity Preorder and Equivalence -/

/-- Semantic expressivity preorder `L₁ ≤ L₂` over a model domain `M`
(`main.tex:1161-1167, 1327-1342`): every formula of `L₁` in fragment `F₁` has an
equivalent formula of `L₂` in fragment `F₂` over all models `m : M`. -/
def LogicLe (M : Type w) {L₁ : Type u} {L₂ : Type v}
    (sat₁ : M → L₁ → Prop) (sat₂ : M → L₂ → Prop)
    (F₁ : L₁ → Prop) (F₂ : L₂ → Prop) : Prop :=
  ∀ φ : L₁, F₁ φ → ∃ ψ : L₂, F₂ ψ ∧ ∀ m : M, sat₁ m φ ↔ sat₂ m ψ

/-- Characterization of `LogicLe`. -/
theorem logicLe_iff (M : Type w) {L₁ : Type u} {L₂ : Type v}
    (sat₁ : M → L₁ → Prop) (sat₂ : M → L₂ → Prop)
    (F₁ : L₁ → Prop) (F₂ : L₂ → Prop) :
    LogicLe M sat₁ sat₂ F₁ F₂ ↔
      ∀ φ : L₁, F₁ φ → ∃ ψ : L₂, F₂ ψ ∧ ∀ m : M, sat₁ m φ ↔ sat₂ m ψ := by
  rfl

/-- Semantic expressivity equivalence `L₁ ≡ L₂` over a model domain `M`:
both `L₁ ≤ L₂` and `L₂ ≤ L₁`. -/
def LogicEquiv (M : Type w) {L₁ : Type u} {L₂ : Type v}
    (sat₁ : M → L₁ → Prop) (sat₂ : M → L₂ → Prop)
    (F₁ : L₁ → Prop) (F₂ : L₂ → Prop) : Prop :=
  LogicLe M sat₁ sat₂ F₁ F₂ ∧ LogicLe M sat₂ sat₁ F₂ F₁

/-- Characterization of `LogicEquiv`. -/
theorem logicEquiv_iff (M : Type w) {L₁ : Type u} {L₂ : Type v}
    (sat₁ : M → L₁ → Prop) (sat₂ : M → L₂ → Prop)
    (F₁ : L₁ → Prop) (F₂ : L₂ → Prop) :
    LogicEquiv M sat₁ sat₂ F₁ F₂ ↔
      LogicLe M sat₁ sat₂ F₁ F₂ ∧ LogicLe M sat₂ sat₁ F₂ F₁ := by
  rfl

/-- Transitivity of `LogicLe`. -/
theorem LogicLe.trans {M : Type w} {L₁ : Type u} {L₂ : Type v} {L₃ : Type _}
    {sat₁ : M → L₁ → Prop} {sat₂ : M → L₂ → Prop} {sat₃ : M → L₃ → Prop}
    {F₁ : L₁ → Prop} {F₂ : L₂ → Prop} {F₃ : L₃ → Prop}
    (h₁₂ : LogicLe M sat₁ sat₂ F₁ F₂) (h₂₃ : LogicLe M sat₂ sat₃ F₂ F₃) :
    LogicLe M sat₁ sat₃ F₁ F₃ := by
  intro φ hφ
  obtain ⟨ψ, hψ, h₁⟩ := h₁₂ φ hφ
  obtain ⟨χ, hχ, h₂⟩ := h₂₃ ψ hψ
  exact ⟨χ, hχ, fun m ↦ (h₁ m).trans (h₂ m)⟩

/-- Symmetry of `LogicEquiv`. -/
theorem LogicEquiv.symm {M : Type w} {L₁ : Type u} {L₂ : Type v}
    {sat₁ : M → L₁ → Prop} {sat₂ : M → L₂ → Prop}
    {F₁ : L₁ → Prop} {F₂ : L₂ → Prop}
    (h : LogicEquiv M sat₁ sat₂ F₁ F₂) :
    LogicEquiv M sat₂ sat₁ F₂ F₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `LogicEquiv`. -/
theorem LogicEquiv.trans {M : Type w} {L₁ : Type u} {L₂ : Type v} {L₃ : Type _}
    {sat₁ : M → L₁ → Prop} {sat₂ : M → L₂ → Prop} {sat₃ : M → L₃ → Prop}
    {F₁ : L₁ → Prop} {F₂ : L₂ → Prop} {F₃ : L₃ → Prop}
    (h₁₂ : LogicEquiv M sat₁ sat₂ F₁ F₂) (h₂₃ : LogicEquiv M sat₂ sat₃ F₂ F₃) :
    LogicEquiv M sat₁ sat₃ F₁ F₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

end Papers.arxiv_2406_04833
