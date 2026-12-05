module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thierry Coquand, "The Regular Element Property in Constructive Mathematics", arXiv:2401.15671v1
(staged source dated 2024-01-28), https://arxiv.org/abs/2401.15671v1. Original paper copyright (c)
2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import TauCeti.RingTheory.Coherent.Basic

import PaperLib.RingTheory.Coherent.Descent
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Core Definitions for the Constructive Regular Element Property

This module provides the foundational definitions, constructive predicates, orderings, and basic
APIs needed for Thierry Coquand's constructive treatment of Kaplansky's regular element property
(`main.tex`).

## Main declarations

- **Forward accessibility and well-foundedness**:
  - `Relation.ForwardAcc`, `Relation.forwardAcc_def`, `Relation.forwardAcc_iff`,
    `Relation.forwardAcc_iff_forall`, `Relation.ForwardAcc.intro`, `Relation.ForwardAcc.inv`,
    `Relation.ForwardAcc.induction`, `Relation.ForwardAcc.fix`, `Relation.ForwardAcc.mono`
  - `Relation.ForwardWF`, `Relation.forwardWF_def`, `Relation.forwardWF_iff`,
    `Relation.forwardWF_iff_forall_forwardAcc`, `Relation.ForwardWF.forwardAcc`,
    `Relation.ForwardWF.induction`, `Relation.ForwardWF.fix`, `Relation.ForwardWF.mono`
- **Orthogonal ideals and maximal orthogonal ideals**:
  - `Ideal.orthogonalIdeal`, `Ideal.orthogonalIdeal_def`, `Ideal.mem_orthogonalIdeal_iff`,
    `Ideal.orthogonalIdeal_zero`, `Ideal.orthogonalIdeal_eq_top_iff`,
    `Ideal.orthogonalIdeal_ne_top_iff`, `Ideal.orthogonalIdeal_le_mul`,
    `Ideal.orthogonalIdeal_le_mul_left`, `Ideal.orthogonalIdeal_fg`,
    `Ideal.finsetInf_orthogonalIdeal_fg`
  - `Ideal.IsOrthogonalIdeal`, `Ideal.isOrthogonalIdeal_def`, `Ideal.isOrthogonalIdeal_iff`,
    `Ideal.isOrthogonalIdeal_orthogonalIdeal`, `Ideal.IsOrthogonalIdeal.ne_top`
  - `Ideal.IsMaximalOrthogonalIdeal`, `Ideal.isMaximalOrthogonalIdeal_def`,
    `Ideal.isMaximalOrthogonalIdeal_iff`, `Ideal.IsMaximalOrthogonalIdeal.isOrthogonalIdeal`,
    `Ideal.IsMaximalOrthogonalIdeal.eq_of_le`
- **Independent ideals, independent lists, and non-decreasing lists**:
  - `Ideal.IsIndependentIdeals`, `Ideal.isIndependentIdeals_def`,
    `Ideal.isIndependentIdeals_iff`, `Ideal.isIndependentIdeals_iff_exists`
  - `Ideal.IsIndependent`, `Ideal.isIndependent_def`, `Ideal.isIndependent_iff`,
    `Ideal.isIndependent_nil`, `Ideal.isIndependent_singleton_iff`,
    `Ideal.isIndependent_iff_exists`, `Ideal.IsIndependent.ne_zero`,
    `Ideal.IsIndependent.getElem_ne_zero`, `Ideal.IsIndependent.prefix`,
    `Ideal.IsIndependent.concat_left`, `Ideal.IsIndependent.notMem_span_concat`,
    `Ideal.IsIndependent.span_lt_concat`
  - `Ideal.IsNonDecreasing`, `Ideal.isNonDecreasing_def`, `Ideal.isNonDecreasing_iff`,
    `Ideal.isNonDecreasing_nil`, `Ideal.isNonDecreasing_singleton`,
    `Ideal.isNonDecreasing_of_isIndependent`, `Ideal.isNonDecreasing_append_singleton`,
    `Ideal.isNonDecreasing_append_singleton_iff`
- **Regular ideals and regular elements**:
  - `Ideal.IsRegularIdeal`, `Ideal.isRegularIdeal_def`, `Ideal.isRegularIdeal_iff`,
    `Ideal.isRegularIdeal_iff_annihilator_eq_bot`, `Ideal.isRegularIdeal_span_iff`,
    `Ideal.isRegularIdeal_iff_finset`, `Ideal.isRegularIdeal_of_isRegular_mem`,
    `Ideal.isRegular_iff_orthogonalIdeal_eq_bot`, `Ideal.isRegular_iff_forall_mul_ne_zero`
- **Prefix and lexicographic orderings on lists of orthogonal generators**:
  - `Ideal.OrthogonalPrec`, `Ideal.not_orthogonalPrec_nil`, `Ideal.orthogonalPrec_cons_iff`,
    `Ideal.orthogonalPrec_iff_indexed`, `Ideal.OrthogonalPrec.append_singleton`,
    `Ideal.OrthogonalPrec.append_singleton_iff`, `Ideal.OrthogonalPrec.concat_left`,
    `Ideal.orthogonalPrec_append_singleton_iff`, `Ideal.OrthogonalPrec.trans`
  - `Ideal.OrthogonalLexLt`, `Ideal.orthogonalLexLt_def`, `Ideal.orthogonalLexLt_iff`,
    `Ideal.orthogonalLexLt_of_orthogonalPrec`, `Ideal.orthogonalLexLt_of_strictPrefix`,
    `Ideal.orthogonalLexLt_append_singleton`,
    `Ideal.orthogonalLexLt_of_orthogonalLexLt_of_prefix`,
    `Ideal.orthogonalLexLt_of_orthogonalLexLt_of_orthogonalPrec`, `Ideal.OrthogonalLexLt.trans`
- **Strongly discrete rings and concrete witnesses**:
  - `Ring.IsStronglyDiscrete`, `Ring.IsStronglyDiscrete.instDecidableMemSpan`,
    `Ring.IsStronglyDiscrete.decidableEq`, `Ring.IsStronglyDiscrete.decidableSpanLE`,
    `Ring.IsStronglyDiscrete.decidableSpanLT`, `Ring.IsStronglyDiscrete.decidableMemSpanList`
  - `Field.toIsStronglyDiscrete`, `Int.instIsStronglyDiscrete`,
    `Int.mem_span_finset_iff`, `ZMod.instIsStronglyDiscrete`,
    `ZMod.mem_span_finset_succ_iff`, `Prod.instIsStronglyDiscrete`
  - `Ring.isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses`

## Source correspondence

Corresponds to the definitions and introductory setup in Sections 1 and 2 of
`main.tex` (lines 255–479):

- Orthogonal ideals `v^⊥`, maximal orthogonal ideals, independent ideals, and regular ideals:
  Section 1 (lines 277–306).
- Forward accessibility and well-foundedness (`ForwardAcc`, `ForwardWF`), strongly discrete and
  coherent rings (`Ring.IsStronglyDiscrete`, `orthogonalIdeal_fg`), the relation `≺`
  (`Ideal.OrthogonalPrec`, lines 328–329 and `\label{wf1}` proof line 348), independent and
  non-decreasing lists (`Ideal.IsIndependent`, `Ideal.IsNonDecreasing`, lines 332–337), and
  lexicographic ordering `<` (`Ideal.OrthogonalLexLt`, lines 360–362): Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2401_15671

/-! ### Forward accessibility and well-foundedness -/

namespace Relation

section Forward

variable {X : Type*} {S : X → X → Prop}

/-- An element `x : X` is *forward `S`-accessible* when every `y` with `S x y` is forward
`S`-accessible, matching the constructive forward convention `Acc (fun y x ↦ S x y) x`. -/
def ForwardAcc (S : X → X → Prop) (x : X) : Prop :=
  Acc (fun y x ↦ S x y) x

/-- Definitional unfolding lemma for `Relation.ForwardAcc`. -/
theorem forwardAcc_def (S : X → X → Prop) (x : X) :
    ForwardAcc S x = Acc (fun y x ↦ S x y) x :=
  rfl

@[simp, grind =]
theorem forwardAcc_iff {x : X} : ForwardAcc S x ↔ Acc (fun y x ↦ S x y) x :=
  Iff.rfl

/-- Characterization of forward `S`-accessibility by universal quantification over
`S`-successors. -/
theorem forwardAcc_iff_forall {x : X} :
    ForwardAcc S x ↔ ∀ y, S x y → ForwardAcc S y :=
  ⟨fun h _ hxy ↦ h.inv hxy, fun h ↦ Acc.intro x h⟩

/-- Introduction rule for `Relation.ForwardAcc`. -/
theorem ForwardAcc.intro {x : X} (h : ∀ y, S x y → ForwardAcc S y) : ForwardAcc S x :=
  Acc.intro x h

/-- Inversion rule for `Relation.ForwardAcc`: every `S`-successor of a forward-accessible element
is forward-accessible. -/
theorem ForwardAcc.inv {x : X} (h : ForwardAcc S x) {y : X} (hxy : S x y) : ForwardAcc S y :=
  Acc.inv h hxy

/-- Propositional induction along forward accessibility `Relation.ForwardAcc`. -/
theorem ForwardAcc.induction {motive : X → Prop} {x : X} (hx : ForwardAcc S x)
    (step : ∀ z, (∀ y, S z y → motive y) → motive z) : motive x :=
  Acc.rec (fun z _ ih ↦ step z ih) hx

/-- Constructive recursion along forward accessibility `Relation.ForwardAcc` into an arbitrary
sort. -/
def ForwardAcc.fix {motive : X → Sort*}
    (step : ∀ z, (∀ y, S z y → motive y) → motive z) {x : X} (hx : ForwardAcc S x) :
    motive x :=
  Acc.rec (fun z _ ih ↦ step z ih) hx

/-- Forward accessibility is anti-monotone in the step relation. -/
theorem ForwardAcc.mono {S₁ S₂ : X → X → Prop} (hsub : ∀ a b, S₁ a b → S₂ a b)
    {x : X} (hx : ForwardAcc S₂ x) : ForwardAcc S₁ x :=
  hx.induction fun z ih ↦ .intro fun y hzy ↦ ih y (hsub z y hzy)

/-- A relation `S : X → X → Prop` is *forward well-founded* if `fun y x ↦ S x y` is well-founded,
equivalently every element is forward `S`-accessible. -/
def ForwardWF (S : X → X → Prop) : Prop :=
  WellFounded (fun y x ↦ S x y)

/-- Definitional unfolding lemma for `Relation.ForwardWF`. -/
theorem forwardWF_def (S : X → X → Prop) :
    ForwardWF S = WellFounded (fun y x ↦ S x y) :=
  rfl

@[simp, grind =]
theorem forwardWF_iff : ForwardWF S ↔ WellFounded (fun y x ↦ S x y) :=
  Iff.rfl

/-- A relation is forward well-founded if and only if every element is forward-accessible. -/
theorem forwardWF_iff_forall_forwardAcc : ForwardWF S ↔ ∀ x, ForwardAcc S x :=
  ⟨fun h x ↦ h.apply x, fun h ↦ ⟨h⟩⟩

/-- Every element is forward-accessible under a forward well-founded relation. -/
theorem ForwardWF.forwardAcc (h : ForwardWF S) (x : X) : ForwardAcc S x :=
  h.apply x

/-- Propositional induction principle for a forward well-founded relation. -/
theorem ForwardWF.induction {motive : X → Prop} (h : ForwardWF S)
    (step : ∀ z, (∀ y, S z y → motive y) → motive z) (x : X) : motive x :=
  (h.forwardAcc x).induction step

/-- Constructive recursion principle for a forward well-founded relation. -/
def ForwardWF.fix {motive : X → Sort*} (h : ForwardWF S)
    (step : ∀ z, (∀ y, S z y → motive y) → motive z) (x : X) : motive x :=
  (h.forwardAcc x).fix step

/-- Subrelations of forward well-founded relations are forward well-founded. -/
theorem ForwardWF.mono {S₁ S₂ : X → X → Prop} (hsub : ∀ a b, S₁ a b → S₂ a b)
    (h : ForwardWF S₂) : ForwardWF S₁ :=
  forwardWF_iff_forall_forwardAcc.mpr fun x ↦ (h.forwardAcc x).mono hsub

end Forward

end Relation

/-! ### Orthogonal ideals, independence, regularity, and list orderings -/

namespace Ideal

section OrthogonalIdeal

variable {R : Type*} [CommSemiring R]

/-- The *orthogonal ideal* `v^⊥` of `v : R`, consisting of all `x : R` with `v * x = 0`, realized
as `Submodule.torsionBy R R v`. -/
def orthogonalIdeal (v : R) : Ideal R :=
  Submodule.torsionBy R R v

/-- Definitional unfolding lemma for `Ideal.orthogonalIdeal`. -/
theorem orthogonalIdeal_def (v : R) :
    orthogonalIdeal v = Submodule.torsionBy R R v :=
  rfl

@[simp, grind =]
theorem mem_orthogonalIdeal_iff {v x : R} :
    x ∈ orthogonalIdeal v ↔ v * x = 0 := by
  simp [orthogonalIdeal, Submodule.mem_torsionBy_iff]

@[simp]
theorem orthogonalIdeal_zero : orthogonalIdeal (0 : R) = ⊤ := by
  ext x
  simp

@[simp]
theorem orthogonalIdeal_eq_top_iff {v : R} :
    orthogonalIdeal v = ⊤ ↔ v = 0 := by
  rw [_root_.Ideal.eq_top_iff_one, mem_orthogonalIdeal_iff, mul_one]

/-- The orthogonal ideal `v^⊥` is proper if and only if `v ≠ 0`. -/
theorem orthogonalIdeal_ne_top_iff {v : R} :
    orthogonalIdeal v ≠ ⊤ ↔ v ≠ 0 :=
  not_congr orthogonalIdeal_eq_top_iff

/-- Scaling `v` on the right enlarges the orthogonal ideal: `v^⊥ ≤ (v * a)^⊥`. -/
theorem orthogonalIdeal_le_mul (v a : R) :
    orthogonalIdeal v ≤ orthogonalIdeal (v * a) := fun x hx ↦ by
  rw [mem_orthogonalIdeal_iff] at hx ⊢
  rw [mul_assoc, mul_comm a x, ← mul_assoc, hx, zero_mul]

/-- Scaling `v` on the left enlarges the orthogonal ideal: `v^⊥ ≤ (a * v)^⊥`. -/
theorem orthogonalIdeal_le_mul_left (a v : R) :
    orthogonalIdeal v ≤ orthogonalIdeal (a * v) := by
  rw [mul_comm]
  exact orthogonalIdeal_le_mul v a

/-- An ideal `I : Ideal R` is an *orthogonal ideal* if `I = v^⊥` for some nonzero `v : R`. -/
def IsOrthogonalIdeal (I : Ideal R) : Prop :=
  ∃ v : R, v ≠ 0 ∧ I = orthogonalIdeal v

/-- Definitional unfolding lemma for `Ideal.IsOrthogonalIdeal`. -/
theorem isOrthogonalIdeal_def (I : Ideal R) :
    IsOrthogonalIdeal I = ∃ v : R, v ≠ 0 ∧ I = orthogonalIdeal v :=
  rfl

@[simp, grind =]
theorem isOrthogonalIdeal_iff {I : Ideal R} :
    IsOrthogonalIdeal I ↔ ∃ v : R, v ≠ 0 ∧ I = orthogonalIdeal v :=
  Iff.rfl

/-- For any nonzero element `v : R`, `v^⊥` is an orthogonal ideal. -/
theorem isOrthogonalIdeal_orthogonalIdeal {v : R} (hv : v ≠ 0) :
    IsOrthogonalIdeal (orthogonalIdeal v) :=
  ⟨v, hv, rfl⟩

/-- Every orthogonal ideal is proper (`I ≠ ⊤`). -/
theorem IsOrthogonalIdeal.ne_top {I : Ideal R} (hI : IsOrthogonalIdeal I) : I ≠ ⊤ := by
  obtain ⟨v, hv, rfl⟩ := hI
  exact orthogonalIdeal_ne_top_iff.mpr hv

/-- An ideal `P : Ideal R` is a *maximal orthogonal ideal* if it is maximal among all orthogonal
ideals under inclusion. -/
def IsMaximalOrthogonalIdeal (P : Ideal R) : Prop :=
  Maximal IsOrthogonalIdeal P

/-- Definitional unfolding lemma for `Ideal.IsMaximalOrthogonalIdeal`. -/
theorem isMaximalOrthogonalIdeal_def (P : Ideal R) :
    IsMaximalOrthogonalIdeal P = Maximal IsOrthogonalIdeal P :=
  rfl

@[simp, grind =]
theorem isMaximalOrthogonalIdeal_iff {P : Ideal R} :
    IsMaximalOrthogonalIdeal P ↔ Maximal IsOrthogonalIdeal P :=
  Iff.rfl

/-- Every maximal orthogonal ideal is in particular an orthogonal ideal. -/
theorem IsMaximalOrthogonalIdeal.isOrthogonalIdeal {P : Ideal R}
    (hP : IsMaximalOrthogonalIdeal P) : IsOrthogonalIdeal P :=
  hP.prop

/-- Any orthogonal ideal containing a maximal orthogonal ideal `P` is equal to `P`. -/
theorem IsMaximalOrthogonalIdeal.eq_of_le {P I : Ideal R} (hP : IsMaximalOrthogonalIdeal P)
    (hI : IsOrthogonalIdeal I) (hPI : P ≤ I) : P = I :=
  Maximal.eq_of_le hP hI hPI

end OrthogonalIdeal

section OrthogonalIdealCoherent

variable {R : Type*} [CommRing R] [TauCeti.IsCoherentRing R]

/-- Over a coherent commutative ring, every orthogonal ideal `v^⊥` is finitely generated. -/
theorem orthogonalIdeal_fg (v : R) : (orthogonalIdeal v).FG :=
  (TauCeti.isCoherentRing_iff_forall_fg_inf_and_annihilator (R := R).mp inferInstance).2 v

/-- Over a coherent commutative ring, every finite intersection `s.inf (fun i ↦ (v i)^⊥)` of
orthogonal ideals is finitely generated. -/
theorem finsetInf_orthogonalIdeal_fg {ι : Type*} (s : Finset ι) (v : ι → R) :
    (s.inf fun i ↦ orthogonalIdeal (v i)).FG := by
  have hchase := TauCeti.isCoherentRing_iff_forall_fg_inf_and_annihilator.mp
    (inferInstance : TauCeti.IsCoherentRing R)
  induction s using Finset.cons_induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact Module.Finite.fg_top
  | cons i s hi ih =>
    rw [Finset.inf_cons]
    exact hchase.1 (hchase.2 (v i)) ih

end OrthogonalIdealCoherent

section Independence

/-- A family of ideals `P : ι → Ideal R` is *independent* if no `P k` contains the intersection
`⨅ i ≠ k, P i` of all the remaining ideals. -/
def IsIndependentIdeals {R ι : Type*} [Semiring R] (P : ι → Ideal R) : Prop :=
  ∀ k : ι, ¬ (⨅ (i : ι) (_ : i ≠ k), P i) ≤ P k

/-- Definitional unfolding lemma for `Ideal.IsIndependentIdeals`. -/
theorem isIndependentIdeals_def {R ι : Type*} [Semiring R] (P : ι → Ideal R) :
    IsIndependentIdeals P = ∀ k : ι, ¬ (⨅ (i : ι) (_ : i ≠ k), P i) ≤ P k :=
  rfl

@[simp, grind =]
theorem isIndependentIdeals_iff {R ι : Type*} [Semiring R] {P : ι → Ideal R} :
    IsIndependentIdeals P ↔ ∀ k : ι, ¬ (⨅ (i : ι) (_ : i ≠ k), P i) ≤ P k :=
  Iff.rfl

/-- Elementwise witness characterization of `Ideal.IsIndependentIdeals`: for each `k`, there exists
an element lying in all `P i` (`i ≠ k`) and outside `P k`. -/
theorem isIndependentIdeals_iff_exists {R ι : Type*} [Semiring R] {P : ι → Ideal R} :
    IsIndependentIdeals P ↔ ∀ k : ι, ∃ u : R, (∀ i : ι, i ≠ k → u ∈ P i) ∧ u ∉ P k := by
  simp only [isIndependentIdeals_iff, IsConcreteLE.le_iff, not_forall, Submodule.mem_iInf,
    exists_prop]

variable {R : Type*} [CommSemiring R]

/-- A list `α : List R` is *independent* if the indexed family of orthogonal ideals
`i ↦ (α[i])^⊥` is independent. -/
def IsIndependent (α : List R) : Prop :=
  IsIndependentIdeals (fun i : Fin α.length ↦ orthogonalIdeal α[i])

/-- Definitional unfolding lemma for `Ideal.IsIndependent`. -/
theorem isIndependent_def (α : List R) :
    IsIndependent α = IsIndependentIdeals (fun i : Fin α.length ↦ orthogonalIdeal α[i]) :=
  rfl

@[simp, grind =]
theorem isIndependent_iff {α : List R} :
    IsIndependent α ↔
      ∀ k : Fin α.length,
        ¬ (⨅ (i : Fin α.length) (_ : i ≠ k), orthogonalIdeal α[i]) ≤ orthogonalIdeal α[k] :=
  Iff.rfl

/-- The empty list is independent. -/
theorem isIndependent_nil : IsIndependent ([] : List R) := by
  intro k
  exact Fin.elim0 k

/-- A singleton list `[v]` is independent if and only if `v ≠ 0`. -/
theorem isIndependent_singleton_iff {v : R} :
    IsIndependent [v] ↔ v ≠ 0 := by
  rw [isIndependent_def, isIndependentIdeals_iff]
  constructor
  · intro h
    have hk := h 0
    rw [← orthogonalIdeal_ne_top_iff]
    intro htop
    apply hk
    simp [htop]
  · intro hv k
    rcases Fin.eq_zero k with rfl
    have htop : (⨅ (i : Fin [v].length) (_ : i ≠ 0), orthogonalIdeal ([v])[i]) = ⊤ := by
      refine top_unique fun x _ ↦ ?_
      simp only [Submodule.mem_iInf]
      intro i hi
      exact (hi (Fin.eq_zero i)).elim
    rw [htop, top_le_iff]
    exact orthogonalIdeal_ne_top_iff.mpr hv

/-- Elementwise characterization of `Ideal.IsIndependent`: for every index `k`, there is `u : R`
satisfying `α[i] * u = 0` for all `i ≠ k` and `α[k] * u ≠ 0`. -/
theorem isIndependent_iff_exists {α : List R} :
    IsIndependent α ↔
      ∀ k : Fin α.length,
        ∃ u : R, (∀ i : Fin α.length, i ≠ k → α[i] * u = 0) ∧ α[k] * u ≠ 0 := by
  simp only [isIndependent_def, isIndependentIdeals_iff_exists, mem_orthogonalIdeal_iff]

/-- Every element of an independent list is nonzero. -/
theorem IsIndependent.ne_zero {α : List R} (h : IsIndependent α) {v : R} (hv : v ∈ α) :
    v ≠ 0 := by
  obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨u, _, hku⟩ := isIndependent_iff_exists.mp h ⟨k, ‹_›⟩
  intro hzero
  apply hku
  simp [hzero]

/-- Every indexed entry `α[i]` of an independent list is nonzero. -/
theorem IsIndependent.getElem_ne_zero {α : List R} (h : IsIndependent α)
    (i : Fin α.length) : α[i] ≠ 0 :=
  h.ne_zero (List.getElem_mem i.isLt)

/-- Every prefix of an independent list is independent. -/
theorem IsIndependent.prefix {α β : List R} (h : IsIndependent β) (hp : α <+: β) :
    IsIndependent α := by
  rw [isIndependent_iff_exists] at h ⊢
  intro k
  let k' : Fin β.length := ⟨k.1, Nat.lt_of_lt_of_le k.2 hp.length_le⟩
  obtain ⟨u, hzero, hnz⟩ := h k'
  refine ⟨u, fun i hik ↦ ?_, ?_⟩
  · let i' : Fin β.length := ⟨i.1, Nat.lt_of_lt_of_le i.2 hp.length_le⟩
    have hik' : i' ≠ k' := fun heq ↦ hik (Fin.ext (by
      have h := congrArg (Fin.val (n := β.length)) heq
      exact h))
    simpa [hp.getElem i.2] using hzero i' hik'
  · simpa [hp.getElem k.2] using hnz

/-- If `α ++ [v]` is independent, then `α` is independent. -/
theorem IsIndependent.concat_left {α : List R} {v : R} (h : IsIndependent (α ++ [v])) :
    IsIndependent α :=
  h.prefix (List.prefix_append α [v])

/-- If `α ++ [v]` is independent, then `v` does not belong to the ideal generated by `α`. -/
theorem IsIndependent.notMem_span_concat {α : List R} {v : R}
    (h : IsIndependent (α ++ [v])) :
    v ∉ _root_.Ideal.span {x : R | x ∈ α} := by
  let k : Fin (α ++ [v]).length := ⟨α.length, by simp⟩
  obtain ⟨u, hzero, hnz⟩ := isIndependent_iff_exists.mp h k
  have hk_val : (α ++ [v])[k] = v := by simp [k]
  rw [hk_val] at hnz
  intro hv
  have hle : _root_.Ideal.span {x : R | x ∈ α} ≤ orthogonalIdeal u := by
    rw [_root_.Ideal.span_le]
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    let i' : Fin (α ++ [v]).length := ⟨i, by simp [Nat.lt_succ_of_lt hi]⟩
    have hik : i' ≠ k := fun heq ↦ Nat.ne_of_lt hi (congrArg Fin.val heq)
    have hprod := hzero i' hik
    have hi'_val : (α ++ [v])[i'] = α[i] := by simp [i', List.getElem_append_left hi]
    rw [hi'_val, mul_comm] at hprod
    exact mem_orthogonalIdeal_iff.mpr hprod
  exact hnz (by rw [mul_comm]; exact mem_orthogonalIdeal_iff.mp (hle hv))

/-- The ideal generated by all entries of a list `α : List R` is finitely generated. -/
theorem span_list_fg (α : List R) : (_root_.Ideal.span {x : R | x ∈ α}).FG := by
  classical
  exact ⟨α.toFinset, by rw [List.coe_toFinset]⟩

/-- If `α ++ [v]` is independent, then the ideal generated by `α` is strictly contained in the
ideal generated by `α ++ [v]`. -/
theorem IsIndependent.span_lt_concat {α : List R} {v : R}
    (h : IsIndependent (α ++ [v])) :
    _root_.Ideal.span {x : R | x ∈ α} < _root_.Ideal.span {x : R | x ∈ α ++ [v]} := by
  refine lt_of_le_not_ge (_root_.Ideal.span_mono fun x hx ↦ ?_) fun hge ↦ ?_
  · exact List.mem_append_left [v] hx
  · exact h.notMem_span_concat (hge (_root_.Ideal.subset_span (by simp)))

/-- A list `α : List R` is *non-decreasing* if `α[i]^⊥ ≤ α[j]^⊥` implies `i ≤ j`. -/
def IsNonDecreasing (α : List R) : Prop :=
  ∀ i j : Fin α.length, orthogonalIdeal α[i] ≤ orthogonalIdeal α[j] → i ≤ j

/-- Definitional unfolding lemma for `Ideal.IsNonDecreasing`. -/
theorem isNonDecreasing_def (α : List R) :
    IsNonDecreasing α =
      ∀ i j : Fin α.length, orthogonalIdeal α[i] ≤ orthogonalIdeal α[j] → i ≤ j :=
  rfl

@[simp, grind =]
theorem isNonDecreasing_iff {α : List R} :
    IsNonDecreasing α ↔
      ∀ i j : Fin α.length, orthogonalIdeal α[i] ≤ orthogonalIdeal α[j] → i ≤ j :=
  Iff.rfl

/-- The empty list is non-decreasing. -/
theorem isNonDecreasing_nil : IsNonDecreasing ([] : List R) := fun i ↦ Fin.elim0 i

/-- Every singleton list is non-decreasing. -/
theorem isNonDecreasing_singleton (v : R) : IsNonDecreasing [v] := fun i j _ ↦ by
  fin_cases i
  fin_cases j
  exact le_rfl

/-- Every independent list is non-decreasing. -/
theorem isNonDecreasing_of_isIndependent {α : List R} (h : IsIndependent α) :
    IsNonDecreasing α := by
  intro i j hij
  by_cases heq : i = j
  · exact heq.le
  · exfalso
    apply (isIndependent_iff.mp h) j
    exact iInf₂_le_of_le i heq hij

/-- Characterization of when appending `v` to `α` preserves `Ideal.IsNonDecreasing`. -/
theorem isNonDecreasing_append_singleton_iff {α : List R} {v : R} :
    IsNonDecreasing (α ++ [v]) ↔
      IsNonDecreasing α ∧ ∀ w ∈ α, ¬ orthogonalIdeal v ≤ orthogonalIdeal w := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun w hw hvw ↦ ?_⟩
    · let i' : Fin (α ++ [v]).length := ⟨i.1, by simp⟩
      let j' : Fin (α ++ [v]).length := ⟨j.1, by simp⟩
      have hle := h i' j' (by simpa [i', j', List.getElem_append_left] using hij)
      exact hle
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
      let i' : Fin (α ++ [v]).length := ⟨α.length, by simp⟩
      let j' : Fin (α ++ [v]).length := ⟨j, by simp [Nat.lt_succ_of_lt hj]⟩
      have hle := h i' j' (by simpa [i', j', List.getElem_append_left hj] using hvw)
      exact Nat.not_le_of_gt hj hle
  · rintro ⟨hα, hv⟩ i j hij
    by_cases hj : j.1 < α.length
    · by_cases hi : i.1 < α.length
      · have hij' := hα ⟨i.1, hi⟩ ⟨j.1, hj⟩
          (by simpa [List.getElem_append_left hi, List.getElem_append_left hj] using hij)
        exact hij'
      · exfalso
        have hi_eq : i.1 = α.length := by
          have := i.isLt
          simp only [List.length_append, List.length_singleton] at this
          omega
        have hbad : orthogonalIdeal v ≤ orthogonalIdeal α[j.1] := by
          simpa [hi_eq, List.getElem_append_left hj] using hij
        exact hv α[j.1] (List.getElem_mem hj) hbad
    · have hj_eq : j.1 = α.length := by
        have := j.isLt
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hi_le : i.1 ≤ α.length := by
        have := i.isLt
        simp only [List.length_append, List.length_singleton] at this
        omega
      exact Fin.le_def.mpr (hj_eq ▸ hi_le)

/-- Appending `v` to a non-decreasing list `α` yields a non-decreasing list whenever `v^⊥` is not
contained in `w^⊥` for any `w ∈ α`. -/
theorem isNonDecreasing_append_singleton {α : List R} {v : R}
    (hα : IsNonDecreasing α) (hv : ∀ w ∈ α, ¬ orthogonalIdeal v ≤ orthogonalIdeal w) :
    IsNonDecreasing (α ++ [v]) :=
  isNonDecreasing_append_singleton_iff.mpr ⟨hα, hv⟩

end Independence

section RegularIdeal

/-- An ideal `I : Ideal R` is *regular* if for every nonzero `v : R`, there exists `x ∈ I` with
`v * x ≠ 0`. -/
def IsRegularIdeal {R : Type*} [Semiring R] (I : Ideal R) : Prop :=
  ∀ v : R, v ≠ 0 → ∃ x ∈ I, v * x ≠ 0

/-- Definitional unfolding lemma for `Ideal.IsRegularIdeal`. -/
theorem isRegularIdeal_def {R : Type*} [Semiring R] (I : Ideal R) :
    IsRegularIdeal I = ∀ v : R, v ≠ 0 → ∃ x ∈ I, v * x ≠ 0 :=
  rfl

@[simp, grind =]
theorem isRegularIdeal_iff {R : Type*} [Semiring R] {I : Ideal R} :
    IsRegularIdeal I ↔ ∀ v : R, v ≠ 0 → ∃ x ∈ I, v * x ≠ 0 :=
  Iff.rfl

/-- An ideal `I : Ideal R` is regular if and only if its annihilator ideal `I.annihilator` is
`⊥`. -/
theorem isRegularIdeal_iff_annihilator_eq_bot {R : Type*} [Semiring R] {I : Ideal R} :
    IsRegularIdeal I ↔ I.annihilator = ⊥ := by
  rw [eq_bot_iff, IsConcreteLE.le_iff]
  constructor
  · intro h v hv
    by_contra hne
    obtain ⟨x, hx, hvx⟩ := h v hne
    exact hvx ((Submodule.mem_annihilator.mp hv) x hx)
  · intro h v hv
    by_contra hnone
    push Not at hnone
    exact hv (h (Submodule.mem_annihilator.mpr hnone))

/-- Over a commutative semiring, `Ideal.span s` is a regular ideal if and only if every nonzero
`v : R` fails to annihilate some generator `x ∈ s`. -/
theorem isRegularIdeal_span_iff {R : Type*} [CommSemiring R] {s : Set R} :
    IsRegularIdeal (_root_.Ideal.span s) ↔ ∀ v : R, v ≠ 0 → ∃ x ∈ s, v * x ≠ 0 := by
  constructor
  · intro h v hv
    obtain ⟨y, hy, hvy⟩ := h v hv
    by_contra hnone
    push Not at hnone
    have hle : _root_.Ideal.span s ≤ orthogonalIdeal v :=
      _root_.Ideal.span_le.mpr fun x hx ↦ mem_orthogonalIdeal_iff.mpr (hnone x hx)
    exact hvy (mem_orthogonalIdeal_iff.mp (hle hy))
  · intro h v hv
    obtain ⟨x, hx, hvx⟩ := h v hv
    exact ⟨x, _root_.Ideal.subset_span hx, hvx⟩

/-- Over a commutative semiring, `Ideal.span (s : Set R)` for `s : Finset R` is a regular ideal
if and only if every nonzero `v : R` fails to annihilate some `x ∈ s`. -/
theorem isRegularIdeal_iff_finset {R : Type*} [CommSemiring R] {s : Finset R} :
    IsRegularIdeal (_root_.Ideal.span (s : Set R)) ↔ ∀ v : R, v ≠ 0 → ∃ x ∈ s, v * x ≠ 0 := by
  simpa only [Finset.mem_coe] using isRegularIdeal_span_iff (s := (s : Set R))

/-- Any ideal containing a regular element is a regular ideal. -/
theorem isRegularIdeal_of_isRegular_mem {R : Type*} [Semiring R] {I : Ideal R} {a : R}
    (ha : a ∈ I) (hreg : IsRegular a) : IsRegularIdeal I := by
  intro v hv
  refine ⟨a, ha, fun hzero ↦ hv ?_⟩
  exact hreg.right (hzero.trans (zero_mul a).symm)

/-- Over a commutative ring, an element `a : R` is regular if and only if `a^⊥ = ⊥`. -/
theorem isRegular_iff_orthogonalIdeal_eq_bot {R : Type*} [CommRing R] {a : R} :
    IsRegular a ↔ orthogonalIdeal a = ⊥ := by
  rw [Commute.isRegular_iff (Commute.all a), eq_bot_iff, IsConcreteLE.le_iff]
  constructor
  · intro h x hx
    rw [Submodule.mem_bot]
    exact h (by simpa using hx)
  · intro h x y hxy
    dsimp only at hxy
    have hsub : x - y ∈ orthogonalIdeal a := by
      rw [mem_orthogonalIdeal_iff, mul_sub, hxy, sub_self]
    exact sub_eq_zero.mp ((Submodule.mem_bot R).mp (h hsub))

/-- Over a commutative ring, an element `a : R` is regular if and only if `a * v ≠ 0` for all
nonzero `v : R`. -/
theorem isRegular_iff_forall_mul_ne_zero {R : Type*} [CommRing R] {a : R} :
    IsRegular a ↔ ∀ v : R, v ≠ 0 → a * v ≠ 0 := by
  rw [isRegular_iff_orthogonalIdeal_eq_bot, eq_bot_iff, IsConcreteLE.le_iff]
  simp only [Submodule.mem_bot, mem_orthogonalIdeal_iff]
  constructor
  · intro h v hv hav
    exact hv (h hav)
  · intro h v hav
    by_contra hv
    exact h v hv hav

end RegularIdeal

section OrthogonalOrders

variable {R : Type*} [CommSemiring R]

/-- The inductive predecessor-improvement relation `α ≺ β` on lists of generators:
`v :: α ≺ [w]` whenever `v^⊥ < w^⊥`, and `v :: α ≺ v :: γ` whenever `α ≺ γ`. -/
inductive OrthogonalPrec : List R → List R → Prop
  | head {v w : R} (α : List R) (h : orthogonalIdeal v < orthogonalIdeal w) :
      OrthogonalPrec (v :: α) [w]
  | tail (v : R) {α γ : List R} (h : OrthogonalPrec α γ) :
      OrthogonalPrec (v :: α) (v :: γ)

@[simp]
theorem not_orthogonalPrec_nil (β : List R) : ¬ OrthogonalPrec ([] : List R) β := by
  intro h
  cases h

/-- Inversion equivalence for `Ideal.OrthogonalPrec` on a nonempty left list `v :: α`. -/
theorem orthogonalPrec_cons_iff {v : R} {α β : List R} :
    OrthogonalPrec (v :: α) β ↔
      (∃ w, orthogonalIdeal v < orthogonalIdeal w ∧ β = [w]) ∨
        ∃ γ, OrthogonalPrec α γ ∧ β = v :: γ := by
  constructor
  · intro h
    cases h with
    | head _ hlt => exact Or.inl ⟨_, hlt, rfl⟩
    | tail _ hγ => exact Or.inr ⟨_, hγ, rfl⟩
  · rintro (⟨w, hlt, rfl⟩ | ⟨γ, hγ, rfl⟩)
    · exact OrthogonalPrec.head α hlt
    · exact OrthogonalPrec.tail v hγ

/-- Appending a single element preserves `Ideal.OrthogonalPrec` on the right when replacing
`v` by `w` with `v^⊥ < w^⊥`. -/
theorem OrthogonalPrec.append_singleton (α : List R) {v w : R}
    (hvw : orthogonalIdeal v < orthogonalIdeal w) :
    OrthogonalPrec (α ++ [v]) (α ++ [w]) := by
  induction α with
  | nil => exact OrthogonalPrec.head [] hvw
  | cons a α ih => exact OrthogonalPrec.tail a ih

/-- Equivalence for `Ideal.OrthogonalPrec (α ++ [v]) (α ++ [w])`. -/
theorem OrthogonalPrec.append_singleton_iff {α : List R} {v w : R} :
    OrthogonalPrec (α ++ [v]) (α ++ [w]) ↔ orthogonalIdeal v < orthogonalIdeal w := by
  constructor
  · induction α with
    | nil =>
      intro h
      rcases orthogonalPrec_cons_iff.mp h with ⟨w', hvw, heq⟩ | ⟨γ, hγ, _⟩
      · cases heq
        exact hvw
      · exact (not_orthogonalPrec_nil γ hγ).elim
    | cons a α ih =>
      intro h
      rcases orthogonalPrec_cons_iff.mp h with ⟨w', _, heq⟩ | ⟨γ, hγ, heq⟩
      · simp at heq
      · simp only [List.cons_append, List.cons.injEq, true_and] at heq
        subst heq
        exact ih hγ
  · exact OrthogonalPrec.append_singleton α

/-- Extending a list on the right preserves existing `Ideal.OrthogonalPrec` improvements. -/
theorem OrthogonalPrec.concat_left {α β : List R} (v : R) (h : OrthogonalPrec α β) :
    OrthogonalPrec (α ++ [v]) β := by
  induction h with
  | head α' hlt => exact OrthogonalPrec.head (α' ++ [v]) hlt
  | tail a _ ih => exact OrthogonalPrec.tail a ih

/-- Characterization of `Ideal.OrthogonalPrec (α ++ [v]) β`: either `α ≺ β` or `β = α ++ [w]`
for some `w` with `v^⊥ < w^⊥`. -/
theorem orthogonalPrec_append_singleton_iff {α β : List R} {v : R} :
    OrthogonalPrec (α ++ [v]) β ↔
      OrthogonalPrec α β ∨ ∃ w, orthogonalIdeal v < orthogonalIdeal w ∧ β = α ++ [w] := by
  constructor
  · induction α generalizing β with
    | nil =>
      intro h
      rcases orthogonalPrec_cons_iff.mp h with ⟨w, hlt, rfl⟩ | ⟨γ, hγ, _⟩
      · exact Or.inr ⟨w, hlt, rfl⟩
      · exact (not_orthogonalPrec_nil γ hγ).elim
    | cons a α ih =>
      intro h
      rcases orthogonalPrec_cons_iff.mp h with ⟨w, hlt, rfl⟩ | ⟨γ, hγ, rfl⟩
      · exact Or.inl (OrthogonalPrec.head α hlt)
      · rcases ih hγ with hαγ | ⟨w, hlt, rfl⟩
        · exact Or.inl (OrthogonalPrec.tail a hαγ)
        · exact Or.inr ⟨w, hlt, rfl⟩
  · rintro (h | ⟨w, hlt, rfl⟩)
    · exact h.concat_left v
    · exact OrthogonalPrec.append_singleton α hlt

/-- Indexed equivalence between the inductive `Ideal.OrthogonalPrec` and the pointwise index
characterization `1 ≤ m ≤ n`, `α[i] = β[i]` for `i < m - 1`, and `α[m - 1]^⊥ < β[m - 1]^⊥`. -/
theorem orthogonalPrec_iff_indexed {α β : List R} :
    OrthogonalPrec α β ↔
      1 ≤ β.length ∧ β.length ≤ α.length ∧
        (∀ (i : ℕ) (hiβ : i + 1 < β.length) (hiα : i < α.length), α[i] = β[i]) ∧
        ∀ (hβ : 0 < β.length) (hα : β.length - 1 < α.length),
          orthogonalIdeal α[β.length - 1] < orthogonalIdeal β[β.length - 1] := by
  constructor
  · intro h
    induction h with
    | @head v w α' hvw =>
      refine ⟨by simp, by simp, fun i hiβ _ ↦ by simp at hiβ, fun _ _ ↦ ?_⟩
      simpa using hvw
    | @tail v α' γ' h ih =>
      rcases ih with ⟨h1, h2, hpre, hlast⟩
      refine ⟨by simp, by simpa using Nat.succ_le_succ h2,
        fun i hiβ hiα ↦ ?_, fun hβ hα ↦ ?_⟩
      · cases i with
        | zero => rfl
        | succ i =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hiβ hiα
          exact hpre i hiβ hiα
      · have hβ' : 0 < γ'.length := h1
        have hα' : γ'.length - 1 < α'.length := Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.one_pos) h2
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
        have hrec := hlast hβ' hα'
        simpa [hm] using hrec
  · induction α generalizing β with
    | nil =>
      rintro ⟨h1, h2, _, _⟩
      simp only [List.length_nil] at h2
      omega
    | cons v α ih =>
      rintro ⟨h1, h2, hpre, hlast⟩
      cases β with
      | nil => simp at h1
      | cons u γ =>
        cases γ with
        | nil =>
          exact OrthogonalPrec.head α (hlast (by simp) (by simp))
        | cons u' γ' =>
          have huv : v = u := hpre 0 (by simp) (by simp)
          subst huv
          refine OrthogonalPrec.tail v (ih ⟨by simp, by simpa using Nat.le_of_succ_le_succ h2,
            fun i hiβ hiα ↦ ?_, fun hβ hα ↦ ?_⟩)
          · exact hpre (i + 1) (by simpa using hiβ) (by simpa using hiα)
          · have hres := hlast (by simp) (by simpa using Nat.succ_lt_succ hα)
            simpa using hres

/-- Transitivity of `Ideal.OrthogonalPrec`. -/
theorem OrthogonalPrec.trans {α β γ : List R}
    (h₁ : OrthogonalPrec α β) (h₂ : OrthogonalPrec β γ) : OrthogonalPrec α γ := by
  induction h₁ generalizing γ with
  | head α' hvw =>
    rcases orthogonalPrec_cons_iff.mp h₂ with ⟨w', hww', rfl⟩ | ⟨δ, hδ, _⟩
    · exact OrthogonalPrec.head α' (hvw.trans hww')
    · exact (not_orthogonalPrec_nil δ hδ).elim
  | tail v _ ih =>
    rcases orthogonalPrec_cons_iff.mp h₂ with ⟨w', hvw, rfl⟩ | ⟨δ, hδ, rfl⟩
    · exact OrthogonalPrec.head _ hvw
    · exact OrthogonalPrec.tail v (ih hδ)

/-- The lexicographic ordering `α < β` on lists of orthogonal generators: either `β` extends some
`γ` with `α ≺ γ`, or `β` is a strict extension of `α`. -/
def OrthogonalLexLt (α β : List R) : Prop :=
  (∃ γ, OrthogonalPrec α γ ∧ γ <+: β) ∨ (α <+: β ∧ α ≠ β)

/-- Definitional unfolding lemma for `Ideal.OrthogonalLexLt`. -/
theorem orthogonalLexLt_def (α β : List R) :
    OrthogonalLexLt α β = ((∃ γ, OrthogonalPrec α γ ∧ γ <+: β) ∨ (α <+: β ∧ α ≠ β)) :=
  rfl

@[simp, grind =]
theorem orthogonalLexLt_iff {α β : List R} :
    OrthogonalLexLt α β ↔ (∃ γ, OrthogonalPrec α γ ∧ γ <+: β) ∨ (α <+: β ∧ α ≠ β) :=
  Iff.rfl

/-- Any `Ideal.OrthogonalPrec` step yields an `Ideal.OrthogonalLexLt` step. -/
theorem orthogonalLexLt_of_orthogonalPrec {α β : List R} (h : OrthogonalPrec α β) :
    OrthogonalLexLt α β :=
  Or.inl ⟨β, h, List.prefix_refl β⟩

/-- Any strict prefix relation yields an `Ideal.OrthogonalLexLt` step. -/
theorem orthogonalLexLt_of_strictPrefix {α β : List R} (hp : α <+: β) (hne : α ≠ β) :
    OrthogonalLexLt α β :=
  Or.inr ⟨hp, hne⟩

/-- Appending a single element yields an `Ideal.OrthogonalLexLt` step. -/
theorem orthogonalLexLt_append_singleton (α : List R) (v : R) :
    OrthogonalLexLt α (α ++ [v]) :=
  orthogonalLexLt_of_strictPrefix (List.prefix_append α [v]) (fun h ↦ by
    have hlen := congrArg List.length h
    simp at hlen)

/-- Extending the right-hand side of `Ideal.OrthogonalLexLt` preserves `Ideal.OrthogonalLexLt`. -/
theorem orthogonalLexLt_of_orthogonalLexLt_of_prefix {α β γ : List R}
    (h₁ : OrthogonalLexLt α β) (h₂ : β <+: γ) : OrthogonalLexLt α γ := by
  rcases h₁ with ⟨δ, hαδ, hδβ⟩ | ⟨hαβ, hne⟩
  · exact Or.inl ⟨δ, hαδ, hδβ.trans h₂⟩
  · refine Or.inr ⟨hαβ.trans h₂, fun hαγ ↦ hne ?_⟩
    have hlen : α.length = β.length :=
      Nat.le_antisymm hαβ.length_le (hαγ ▸ h₂).length_le
    exact List.ext_getElem hlen fun i hi _ ↦ hαβ.getElem hi

/-- Composing `Ideal.OrthogonalLexLt` with `Ideal.OrthogonalPrec` yields `Ideal.OrthogonalLexLt`. -/
theorem orthogonalLexLt_of_orthogonalLexLt_of_orthogonalPrec {α β γ : List R}
    (h₁ : OrthogonalLexLt α β) (h₂ : OrthogonalPrec β γ) : OrthogonalLexLt α γ := by
  have hγ_idx := orthogonalPrec_iff_indexed.mp h₂
  rcases hγ_idx with ⟨hγ1, hγβ, hγpre, hγlast⟩
  have hprec_of_prefix :
      ∀ {δ : List R}, δ <+: β → γ.length ≤ δ.length → OrthogonalPrec δ γ := by
    intro δ hδβ hγδ
    rw [orthogonalPrec_iff_indexed]
    refine ⟨hγ1, hγδ, fun i hiγ hiδ ↦ ?_, fun hγ0 hδ0 ↦ ?_⟩
    · have hiβ : i < β.length := Nat.lt_of_lt_of_le hiδ hδβ.length_le
      rw [hδβ.getElem hiδ, hγpre i hiγ hiβ]
    · have hβ0 : γ.length - 1 < β.length := Nat.lt_of_lt_of_le hδ0 hδβ.length_le
      have hres := hγlast hγ0 hβ0
      rw [hδβ.getElem hδ0]
      exact hres
  have hprefix_of_lt :
      ∀ {δ : List R}, δ <+: β → δ.length < γ.length → δ <+: γ := by
    intro δ hδβ hδγ
    have htake : δ = γ.take δ.length := by
      refine List.ext_getElem (by simp [Nat.le_of_lt hδγ]) fun i hiδ hiT ↦ ?_
      have hiβ : i < β.length := Nat.lt_of_lt_of_le hiδ hδβ.length_le
      have hiγ' : i + 1 < γ.length := Nat.lt_of_lt_of_le (Nat.succ_lt_succ hiδ) hδγ
      rw [List.getElem_take, hδβ.getElem hiδ, hγpre i hiγ' hiβ]
    exact htake ▸ List.take_prefix δ.length γ
  rcases h₁ with ⟨δ, hαδ, hδβ⟩ | ⟨hαβ, _⟩
  · by_cases hlen : γ.length ≤ δ.length
    · exact orthogonalLexLt_of_orthogonalPrec (hαδ.trans (hprec_of_prefix hδβ hlen))
    · exact Or.inl ⟨δ, hαδ, hprefix_of_lt hδβ (Nat.lt_of_not_ge hlen)⟩
  · by_cases hlen : γ.length ≤ α.length
    · exact orthogonalLexLt_of_orthogonalPrec (hprec_of_prefix hαβ hlen)
    · have hlt : α.length < γ.length := Nat.lt_of_not_ge hlen
      exact orthogonalLexLt_of_strictPrefix (hprefix_of_lt hαβ hlt)
        (fun heq ↦ Nat.ne_of_lt hlt (congrArg List.length heq))

/-- Transitivity of `Ideal.OrthogonalLexLt`. -/
theorem OrthogonalLexLt.trans {α β γ : List R}
    (h₁ : OrthogonalLexLt α β) (h₂ : OrthogonalLexLt β γ) : OrthogonalLexLt α γ := by
  rcases h₂ with ⟨δ, hβδ, hδγ⟩ | ⟨hβγ, _⟩
  · exact orthogonalLexLt_of_orthogonalLexLt_of_prefix
      (orthogonalLexLt_of_orthogonalLexLt_of_orthogonalPrec h₁ hβδ) hδγ
  · exact orthogonalLexLt_of_orthogonalLexLt_of_prefix h₁ hβγ

end OrthogonalOrders

end Ideal

/-! ### Strongly discrete rings and concrete instances -/

namespace Ring

/-- A ring `R` is *strongly discrete* if membership `x ∈ Ideal.span (s : Set R)` in every
finitely generated left ideal is decidable. -/
class IsStronglyDiscrete (R : Type*) [Ring R] where
  /-- Decision procedure for membership in a finitely generated left ideal of `R`. -/
  decidableMemSpan : ∀ (s : Finset R) (x : R), Decidable (x ∈ _root_.Ideal.span (s : Set R))

namespace IsStronglyDiscrete

/-- Instance exposing `IsStronglyDiscrete.decidableMemSpan` to typeclass synthesis. -/
instance instDecidableMemSpan {R : Type*} [Ring R] [IsStronglyDiscrete R]
    (s : Finset R) (x : R) : Decidable (x ∈ _root_.Ideal.span (s : Set R)) :=
  IsStronglyDiscrete.decidableMemSpan s x

/-- Constructive decidable equality on a strongly discrete ring via membership in `Ideal.span ∅`. -/
def decidableEq {R : Type*} [Ring R] [IsStronglyDiscrete R] : DecidableEq R := fun x y ↦
  decidable_of_iff (x - y ∈ _root_.Ideal.span ((∅ : Finset R) : Set R)) (by
    rw [Finset.coe_empty, _root_.Ideal.span_empty, Submodule.mem_bot, sub_eq_zero])

/-- Constructive decision procedure for inclusion `Ideal.span s ≤ Ideal.span t` of finitely
generated ideals in a strongly discrete ring. -/
def decidableSpanLE {R : Type*} [Ring R] [IsStronglyDiscrete R] (s t : Finset R) :
    Decidable (_root_.Ideal.span (s : Set R) ≤ _root_.Ideal.span (t : Set R)) :=
  decidable_of_iff (∀ x ∈ s, x ∈ _root_.Ideal.span (t : Set R)) (by
    rw [_root_.Ideal.span_le, Set.subset_def]
    simp only [SetLike.mem_coe])

/-- Constructive decision procedure for strict inclusion `Ideal.span s < Ideal.span t` of finitely
generated ideals in a strongly discrete ring. -/
def decidableSpanLT {R : Type*} [Ring R] [IsStronglyDiscrete R] (s t : Finset R) :
    Decidable (_root_.Ideal.span (s : Set R) < _root_.Ideal.span (t : Set R)) :=
  let : Decidable (_root_.Ideal.span (s : Set R) ≤ _root_.Ideal.span (t : Set R)) :=
    decidableSpanLE s t
  let : Decidable (_root_.Ideal.span (t : Set R) ≤ _root_.Ideal.span (s : Set R)) :=
    decidableSpanLE t s
  decidable_of_iff
    (_root_.Ideal.span (s : Set R) ≤ _root_.Ideal.span (t : Set R) ∧
      ¬ _root_.Ideal.span (t : Set R) ≤ _root_.Ideal.span (s : Set R))
    lt_iff_le_not_ge.symm

/-- Constructive decision procedure for membership in the ideal generated by a list `α : List R`
in a strongly discrete ring. -/
def decidableMemSpanList {R : Type*} [Ring R] [IsStronglyDiscrete R] (α : List R) (x : R) :
    Decidable (x ∈ _root_.Ideal.span {y : R | y ∈ α}) :=
  let : DecidableEq R := decidableEq
  decidable_of_iff (x ∈ _root_.Ideal.span (α.toFinset : Set R)) (by rw [List.coe_toFinset])

end IsStronglyDiscrete

end Ring

section Instances

/-- Every field with decidable equality is a strongly discrete ring. -/
instance (priority := 100) Field.toIsStronglyDiscrete {K : Type*} [Field K] [DecidableEq K] :
    Ring.IsStronglyDiscrete K where
  decidableMemSpan s x :=
    decidable_of_iff (x = 0 ∨ ∃ y ∈ s, y ≠ 0) (by
      constructor
      · rintro (rfl | ⟨y, hy, hy0⟩)
        · exact _root_.Ideal.zero_mem _
        · have htop : _root_.Ideal.span (s : Set K) = ⊤ :=
            _root_.Ideal.eq_top_of_isUnit_mem _ (_root_.Ideal.subset_span hy) (Ne.isUnit hy0)
          rw [htop]
          trivial
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          by_contra hnone
          push Not at hnone
          have hbot : _root_.Ideal.span (s : Set K) = ⊥ :=
            _root_.Ideal.span_eq_bot.mpr hnone
          rw [hbot, Submodule.mem_bot] at hx
          exact hx0 hx)

private theorem int_gcd_mem_span (s : Finset ℤ) :
    ((s.gcd Int.natAbs : ℕ) : ℤ) ∈ _root_.Ideal.span (s : Set ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.gcd_insert]
    change ((Nat.gcd a.natAbs (s.gcd Int.natAbs) : ℕ) : ℤ) ∈ _
    rw [Nat.gcd_eq_gcd_ab]
    have ha_mem : (a.natAbs : ℤ) ∈ _root_.Ideal.span ((insert a s : Finset ℤ) : Set ℤ) := by
      rcases Int.natAbs_eq a with h | h
      · rw [← h]
        exact _root_.Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
      · have hneg : (a.natAbs : ℤ) = -a := by omega
        rw [hneg]
        exact Submodule.neg_mem _
          (_root_.Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self a s)))
    have hs_mem :
        ((s.gcd Int.natAbs : ℕ) : ℤ) ∈ _root_.Ideal.span ((insert a s : Finset ℤ) : Set ℤ) :=
      _root_.Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert a s)) ih
    exact _root_.Ideal.add_mem _ (_root_.Ideal.mul_mem_right _ _ ha_mem)
      (_root_.Ideal.mul_mem_right _ _ hs_mem)

/-- Membership in a finitely generated ideal of `ℤ` is characterized by divisibility by the
greatest common divisor of its generators. -/
theorem Int.mem_span_finset_iff (s : Finset ℤ) (x : ℤ) :
    x ∈ _root_.Ideal.span (s : Set ℤ) ↔ ((s.gcd Int.natAbs : ℕ) : ℤ) ∣ x := by
  constructor
  · intro hx
    have hle :
        _root_.Ideal.span (s : Set ℤ) ≤ _root_.Ideal.span {((s.gcd Int.natAbs : ℕ) : ℤ)} := by
      rw [_root_.Ideal.span_le]
      intro y hy
      exact SetLike.mem_coe.mpr
        (_root_.Ideal.mem_span_singleton.mpr (Int.natCast_dvd.mpr (Finset.gcd_dvd hy)))
    exact _root_.Ideal.mem_span_singleton.mp (hle hx)
  · rintro ⟨k, rfl⟩
    exact _root_.Ideal.mul_mem_right k _ (int_gcd_mem_span s)

/-- The ring of integers `ℤ` is strongly discrete, deciding ideal membership via `Finset.gcd`. -/
instance Int.instIsStronglyDiscrete : Ring.IsStronglyDiscrete ℤ where
  decidableMemSpan s x :=
    decidable_of_iff (((s.gcd _root_.Int.natAbs : ℕ) : ℤ) ∣ x)
      (Int.mem_span_finset_iff s x).symm

private theorem zmod_gcd_mem_span {n : ℕ} [NeZero n] (s : Finset (ZMod n)) :
    ((s.gcd ZMod.val : ℕ) : ZMod n) ∈ _root_.Ideal.span (s : Set (ZMod n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.gcd_insert]
    change ((Nat.gcd a.val (s.gcd ZMod.val) : ℕ) : ZMod n) ∈ _
    have hbez : ((Nat.gcd a.val (s.gcd ZMod.val) : ℕ) : ZMod n) =
        (a.val : ZMod n) * (Nat.gcdA a.val (s.gcd ZMod.val) : ZMod n) +
          ((s.gcd ZMod.val : ℕ) : ZMod n) * (Nat.gcdB a.val (s.gcd ZMod.val) : ZMod n) := by
      have h := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab a.val (s.gcd ZMod.val))
      simpa using h
    rw [hbez, ZMod.natCast_zmod_val]
    have ha_mem : a ∈ _root_.Ideal.span ((insert a s : Finset (ZMod n)) : Set (ZMod n)) :=
      _root_.Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    have hs_mem :
        ((s.gcd ZMod.val : ℕ) : ZMod n) ∈
          _root_.Ideal.span ((insert a s : Finset (ZMod n)) : Set (ZMod n)) :=
      _root_.Ideal.span_mono (Finset.coe_subset.mpr (Finset.subset_insert a s)) ih
    exact _root_.Ideal.add_mem _ (_root_.Ideal.mul_mem_right _ _ ha_mem)
      (_root_.Ideal.mul_mem_right _ _ hs_mem)

/-- Membership in a finitely generated ideal of `ZMod (m + 1)` is characterized by divisibility of
`x.val` by `Nat.gcd (m + 1) (s.gcd ZMod.val)`. -/
theorem ZMod.mem_span_finset_succ_iff {m : ℕ} (s : Finset (ZMod (m + 1))) (x : ZMod (m + 1)) :
    x ∈ _root_.Ideal.span (s : Set (ZMod (m + 1))) ↔
      Nat.gcd (m + 1) (s.gcd ZMod.val) ∣ x.val := by
  let d : ℕ := Nat.gcd (m + 1) (s.gcd ZMod.val)
  have hd_dvd : d ∣ m + 1 := Nat.gcd_dvd_left _ _
  constructor
  · intro hx
    let D : Ideal (ZMod (m + 1)) :=
      { carrier := {z : ZMod (m + 1) | d ∣ z.val}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change d ∣ (a + b).val
          rw [ZMod.val_add]
          exact (Nat.dvd_mod_iff hd_dvd).mpr (Nat.dvd_add ha hb)
        smul_mem' := fun a b hb ↦ by
          change d ∣ (a * b).val
          rw [ZMod.val_mul]
          exact (Nat.dvd_mod_iff hd_dvd).mpr (dvd_mul_of_dvd_right hb a.val) }
    have hle : _root_.Ideal.span (s : Set (ZMod (m + 1))) ≤ D := by
      rw [_root_.Ideal.span_le]
      intro y hy
      exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hy)
    exact hle hx
  · rintro ⟨k, hk⟩
    have hd_mem : (d : ZMod (m + 1)) ∈ _root_.Ideal.span (s : Set (ZMod (m + 1))) := by
      have hbez : (d : ZMod (m + 1)) =
          ((m + 1 : ℕ) : ZMod (m + 1)) * (Nat.gcdA (m + 1) (s.gcd ZMod.val) : ZMod (m + 1)) +
            ((s.gcd ZMod.val : ℕ) : ZMod (m + 1)) *
              (Nat.gcdB (m + 1) (s.gcd ZMod.val) : ZMod (m + 1)) := by
        have h := congrArg (Int.cast : ℤ → ZMod (m + 1))
          (Nat.gcd_eq_gcd_ab (m + 1) (s.gcd ZMod.val))
        simpa [d] using h
      rw [hbez, ZMod.natCast_self (m + 1), zero_mul, zero_add]
      exact _root_.Ideal.mul_mem_right _ _ (zmod_gcd_mem_span s)
    have hx_eq : x = (d : ZMod (m + 1)) * (k : ZMod (m + 1)) := by
      rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]
    rw [hx_eq]
    exact _root_.Ideal.mul_mem_right _ _ hd_mem

/-- Every cyclic quotient ring `ZMod n` (`n : ℕ`) is strongly discrete. -/
instance ZMod.instIsStronglyDiscrete (n : ℕ) : Ring.IsStronglyDiscrete (ZMod n) where
  decidableMemSpan s x := by
    cases n with
    | zero => exact Int.instIsStronglyDiscrete.decidableMemSpan s x
    | succ m =>
      exact decidable_of_iff (Nat.gcd (m + 1) (s.gcd _root_.ZMod.val) ∣ x.val)
        (ZMod.mem_span_finset_succ_iff s x).symm

/-- Binary products of strongly discrete commutative rings are strongly discrete. -/
instance Prod.instIsStronglyDiscrete {R S : Type*} [CommRing R] [CommRing S]
    [Ring.IsStronglyDiscrete R] [Ring.IsStronglyDiscrete S] :
    Ring.IsStronglyDiscrete (R × S) where
  decidableMemSpan s x := by
    let : DecidableEq R := Ring.IsStronglyDiscrete.decidableEq
    let : DecidableEq S := Ring.IsStronglyDiscrete.decidableEq
    refine decidable_of_iff
      (x.1 ∈ _root_.Ideal.span ((s.image Prod.fst : Finset R) : Set R) ∧
        x.2 ∈ _root_.Ideal.span ((s.image Prod.snd : Finset S) : Set S)) ?_
    have hprod : _root_.Ideal.span (s : Set (R × S)) =
        _root_.Ideal.prod (_root_.Ideal.span ((s.image Prod.fst : Finset R) : Set R))
          (_root_.Ideal.span ((s.image Prod.snd : Finset S) : Set S)) := by
      conv_lhs => rw [_root_.Ideal.ideal_prod_eq (_root_.Ideal.span (s : Set (R × S)))]
      rw [_root_.Ideal.map_span, _root_.Ideal.map_span]
      simp [Finset.coe_image]
    rw [hprod, _root_.Ideal.mem_prod]

end Instances

/-! ### Non-vacuity and intended-domain witnesses -/

namespace Ring

/-- Intended-domain sanity witness confirming that `ℤ × ZMod 6`, `ℤ × ℤ`, `ℤ × ZMod 4`, and
`ℚ × ℚ × ℚ` all inhabit `TauCeti.IsCoherentRing`, `Ring.IsStronglyDiscrete`, and
`WellFoundedGT { I : Ideal R // I.FG }`. -/
theorem isCoherentRing_stronglyDiscrete_wellFoundedGT_witnesses :
    (TauCeti.IsCoherentRing (ℤ × ZMod 6) ∧
      Nonempty (IsStronglyDiscrete (ℤ × ZMod 6)) ∧
      WellFoundedGT { I : Ideal (ℤ × ZMod 6) // I.FG }) ∧
    (TauCeti.IsCoherentRing (ℤ × ℤ) ∧
      Nonempty (IsStronglyDiscrete (ℤ × ℤ)) ∧
      WellFoundedGT { I : Ideal (ℤ × ℤ) // I.FG }) ∧
    (TauCeti.IsCoherentRing (ℤ × ZMod 4) ∧
      Nonempty (IsStronglyDiscrete (ℤ × ZMod 4)) ∧
      WellFoundedGT { I : Ideal (ℤ × ZMod 4) // I.FG }) ∧
    (TauCeti.IsCoherentRing (ℚ × ℚ × ℚ) ∧
      Nonempty (IsStronglyDiscrete (ℚ × ℚ × ℚ)) ∧
      WellFoundedGT { I : Ideal (ℚ × ℚ × ℚ) // I.FG }) :=
  ⟨⟨inferInstance, ⟨inferInstance⟩, isNoetherian_iff_fg_wellFounded.mp inferInstance⟩,
   ⟨inferInstance, ⟨inferInstance⟩, isNoetherian_iff_fg_wellFounded.mp inferInstance⟩,
   ⟨inferInstance, ⟨inferInstance⟩, isNoetherian_iff_fg_wellFounded.mp inferInstance⟩,
   ⟨inferInstance, ⟨inferInstance⟩, isNoetherian_iff_fg_wellFounded.mp inferInstance⟩⟩

end Ring

end Papers.arxiv_2401_15671
