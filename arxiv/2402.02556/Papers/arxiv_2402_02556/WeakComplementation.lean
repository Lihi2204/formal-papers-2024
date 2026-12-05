module

/- Source paper attribution (adapted work):
   Adapted from: Marcello Basili and Luca Pratelli, "A new approach for Imprecise
   Probabilities", arXiv:2402.02556 (v1), https://arxiv.org/abs/2402.02556.
   Copyright (c) 2024 Marcello Basili, Luca Pratelli. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.Setoid.Partition

import Mathlib.Order.Atoms.Finite

/-!
# Weak and $\mathcal{Z}$-Complementation on Event Algebras

This module formalizes Section 2 and Appendices 9.1–9.2 of Marcello Basili and Luca Pratelli,
*"A new approach for Imprecise Probabilities"* (`arXiv:2402.02556v1`), together with the
correspondence between finite Boolean subalgebras of `Set Ω` and finite partitions of `Ω` used in
Section 3.

Given a Boolean subalgebra `𝒜 : BooleanSubalgebra (Set Ω)` of events on a sample space `Ω`, a
map `ψ : Set Ω → Set Ω` is a *weak complementation* (`IsWeakComplementation`)
when `ψ` maps `𝒜` into `𝒜`, satisfies `ψ H ⊆ Hᶜ`, and reverses inclusion on the *set of
uncertain opportunities* `uncertainSet ψ H = Hᶜ \ ψ H`; it is *regular*
(`IsRegularWeakComplementation`) when moreover `ψ (ψ H) ⊆ H` for every `H ∈ 𝒜`.
For a family `mathcalZ : Set (Set Ω)`, the *$\mathcal{Z}$-complementation*
`zCompl mathcalZ H = ⋃ (Z ∈ mathcalZ) (_ : (H ∩ Z).Nonempty), Hᶜ ∩ Z` defines a weak
complementation on `⊤` for arbitrary families and a regular weak complementation whenever
`mathcalZ` partitions `Ω`.

## Main declarations

- **Measurable Boolean subalgebra**: `measurableBooleanSubalgebra`,
  `mem_measurableBooleanSubalgebra`.
- **Weak and regular weak complementation**: `uncertainSet`, `IsWeakComplementation`,
  `IsRegularWeakComplementation`, `union_apply_union_uncertainSet`,
  `compl_apply_eq_union_uncertainSet`, `disjoint_self_apply`, `isRegularWeakComplementation_compl`,
  `IsWeakComplementation.union_apply_mono`.
- **$\mathcal{Z}$-complementation and partition uncertainty**: `zCompl`, `zCompl_range`,
  `zCompl_mem_of_pairwiseDisjoint`, `uncertainSet_zCompl_eq_biUnion_disjoint`,
  `uncertainSet_zCompl_eq_biUnion_subset_compl`, `compl_zCompl_eq`,
  `zCompl_eq_inter_compl_of_subset`, `uncertainSet_zCompl_eq_compl_of_subset`,
  `zCompl_sUnion_of_subset`.
- **Non-isotonicity, algebraic identities, cardinality, and refinement**:
  `zCompl_range_ssubset_counterexample`, `isWeakComplementation_zCompl_top`,
  `isWeakComplementation_zCompl`, `isRegularWeakComplementation_zCompl_top`,
  `isRegularWeakComplementation_zCompl`, `nonRegularCoverFin3`,
  `not_isRegularWeakComplementation_zCompl_nonRegularCoverFin3`, `zCompl_union`,
  `zCompl_inter_zCompl`, `zCompl_inter`, `zCompl_union_zCompl`,
  `zCompl_inter_zCompl_subset_zCompl_union`, `zCompl_inter_subset_zCompl_union_zCompl`,
  `uncertainSet_zCompl_range_eq_empty_iff`, `zCompl_mono_of_le`, `uncertainSet_zCompl_anti_of_le`.
- **Four-state umbrella sample space**: `UmbrellaSpace`, `umbrellaZ0`, `umbrellaZ1`,
  `umbrellaBlock`, `umbrellaPartition`, `umbrellaBlockIndexedPartition`,
  `umbrellaPartition_isPartition`, `zCompl_singleton_univ_of_nonempty`.
- **Modified relation and operations**: `zSubset`, `zUnion`, `zInter`, `zUnion_zCompl_self`,
  `zInter_zCompl_self`, `zInter_zCompl_zCompl_compl`, `zUnion_self`, `zUnion_empty_right`,
  `zInter_zUnion_zCompl_ne`, `zSubset_umbrella_not_antisymm`, `zUnion_umbrella_not_assoc`.
- **Finite Boolean subalgebras and partitions**: `atomsOfBooleanSubalgebra`,
  `isPartition_atomsOfBooleanSubalgebra`, `eq_sUnion_atomsOfBooleanSubalgebra`,
  `booleanSubalgebraOfPartition`, `atomsOfBooleanSubalgebra_booleanSubalgebraOfPartition`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.02556v1`):

- Section 2, Definition 1 & Eq. (1) (lines 150–173): `uncertainSet`, `IsWeakComplementation`,
  `IsRegularWeakComplementation`, `union_apply_union_uncertainSet`,
  `compl_apply_eq_union_uncertainSet`, `disjoint_self_apply`,
  `isRegularWeakComplementation_compl`, `IsWeakComplementation.union_apply_mono`.
- Section 2, Definition 2 & Eqs. (2)–(4) (lines 176–191): `zCompl`, `zCompl_range`,
  `uncertainSet_zCompl_eq_biUnion_disjoint`, `uncertainSet_zCompl_eq_biUnion_subset_compl`,
  `zCompl_mem_of_pairwiseDisjoint`, `zCompl_empty`, `zCompl_univ`.
- Section 2, Remark 3 (lines 193–197): `zCompl_range_union_of_subset`,
  `zCompl_range_ssubset_counterexample`, `not_union_uncertainSet_zCompl_subset_of_ssubset`,
  `not_zCompl_subset_of_ssubset`.
- Section 2, Proposition 4, Eqs. (5)–(9), cardinality, refinement & non-disjoint remarks
  (lines 202–255) and Appendix 9.1 (lines 817–833): `isRegularWeakComplementation_zCompl`,
  `isRegularWeakComplementation_zCompl_top`, `isWeakComplementation_zCompl_top`,
  `nonRegularCoverFin3`, `not_isRegularWeakComplementation_zCompl_nonRegularCoverFin3`,
  `zCompl_union`, `zCompl_inter_zCompl`, `zCompl_inter`, `zCompl_union_zCompl`,
  `zCompl_inter_zCompl_subset_zCompl_union`, `zCompl_inter_subset_zCompl_union_zCompl`,
  `uncertainSet_zCompl_range_eq_empty_iff`, `zCompl_mono_of_le`, `uncertainSet_zCompl_anti_of_le`.
- Section 2, Example 5 (lines 241–248): `UmbrellaSpace`, `umbrellaPartition`,
  `uncertainSet_umbrella_false_true`, `zCompl_umbrella_true_false`, `uncertainSet_umbrella_pair_tt`,
  `uncertainSet_umbrella_pair_ff`, `zCompl_singleton_univ_of_nonempty`.
- Section 2, Eqs. (10)–(12) & non-distributivity (lines 256–269) and Appendix 9.2 (lines 835–840):
  `zSubset`, `zUnion`, `zInter`, `zUnion_zCompl_self`, `zInter_zCompl_self`,
  `zInter_zCompl_zCompl_compl`, `zUnion_self`, `zUnion_empty_right`, `zInter_zUnion_zCompl_ne`.
- Section 3, Proposition 13 atom–partition bridge (lines 349–373, 841–845):
  `atomsOfBooleanSubalgebra`, `isPartition_atomsOfBooleanSubalgebra`,
  `eq_sUnion_atomsOfBooleanSubalgebra`, `booleanSubalgebraOfPartition`,
  `atomsOfBooleanSubalgebra_booleanSubalgebraOfPartition`.

## Formalization Notes

Two minor algebraic statement discrepancies in the concluding paragraph of Section 2 of
`arXiv:2402.02556v1` (lines 260 and 264) are recorded with explicit counterexamples on
`umbrellaPartition` alongside their valid counterparts:

1. Line 260 refers to `H ⊆_{ψ_Z} K ↔ ψ_Z(K) ⊆ ψ_Z(H)` as a partial ordering relation. Since
   `ψ_Z(∅) = ψ_Z(Ω) = ∅` (Eq. (4)), distinct events can share the same $\mathcal{Z}$-complement,
   making `⊆_{ψ_Z}` a preorder (`zSubset_refl`, `zSubset_trans`) whose symmetric kernel equates
   events with equal $\mathcal{Z}$-complements (`zSubset_antisymm_iff_zCompl_eq`), rather than an
   antisymmetric partial order (`zSubset_umbrella_not_antisymm`).
2. Line 264 states that both `∪_{ψ_Z}` and `∩_{ψ_Z}` are associative. While `∩_{ψ_Z} = ∩` is
   associative (`zInter_assoc`) and `∪_{ψ_{Ω}}` is associative on nonempty events
   (`zUnion_singleton_univ_assoc_of_nonempty`), `∪_{ψ_Z}` is in general non-associative on
   multi-block partitions, as witnessed on `umbrellaPartition` (`zUnion_umbrella_not_assoc`).
-/

public section

namespace Papers.arxiv_2402_02556

/-! ### 1. Measurable Boolean subalgebra -/

section MeasurableBooleanSubalgebra

/-- The Boolean subalgebra of `Set Ω` consisting of measurable events `{H | MeasurableSet H}`. -/
def measurableBooleanSubalgebra (Ω : Type*) [MeasurableSpace Ω] :
    BooleanSubalgebra (Set Ω) where
  carrier := {H : Set Ω | MeasurableSet H}
  supClosed' _ h₁ _ h₂ := h₁.union h₂
  infClosed' _ h₁ _ h₂ := h₁.inter h₂
  compl_mem' h := h.compl
  bot_mem' := MeasurableSet.empty

theorem coe_measurableBooleanSubalgebra (Ω : Type*) [MeasurableSpace Ω] :
    (measurableBooleanSubalgebra Ω : Set (Set Ω)) = {H : Set Ω | MeasurableSet H} := by rfl

@[simp, grind =]
theorem mem_measurableBooleanSubalgebra {Ω : Type*} [MeasurableSpace Ω] {H : Set Ω} :
    H ∈ measurableBooleanSubalgebra Ω ↔ MeasurableSet H := by rfl

end MeasurableBooleanSubalgebra

/-! ### 2. Weak and regular weak complementation -/

section WeakComplementation

variable {Ω : Type*}

/-- The set of uncertain opportunities (indecisive eventualities) `Hᶜ \ ψ H` of `H` under `ψ`. -/
def uncertainSet (ψ : Set Ω → Set Ω) (H : Set Ω) : Set Ω := Hᶜ \ ψ H

theorem uncertainSet_def (ψ : Set Ω → Set Ω) (H : Set Ω) :
    uncertainSet ψ H = Hᶜ \ ψ H := by rfl

@[simp, grind =]
theorem mem_uncertainSet {ψ : Set Ω → Set Ω} {H : Set Ω} {ω : Ω} :
    ω ∈ uncertainSet ψ H ↔ ω ∉ H ∧ ω ∉ ψ H := by rfl

/-- The uncertain set of `H` is contained in `Hᶜ`. -/
theorem uncertainSet_subset_compl (ψ : Set Ω → Set Ω) (H : Set Ω) :
    uncertainSet ψ H ⊆ Hᶜ := Set.sdiff_subset

/-- Every event `H` is disjoint from `uncertainSet ψ H`. -/
theorem disjoint_self_uncertainSet (ψ : Set Ω → Set Ω) (H : Set Ω) :
    Disjoint H (uncertainSet ψ H) :=
  Set.disjoint_left.mpr fun _ hH hU ↦ (mem_uncertainSet.mp hU).1 hH

/-- For any operator `ψ`, `ψ H` is disjoint from `uncertainSet ψ H`. -/
theorem disjoint_apply_uncertainSet (ψ : Set Ω → Set Ω) (H : Set Ω) :
    Disjoint (ψ H) (uncertainSet ψ H) :=
  Set.disjoint_left.mpr fun _ hψ hU ↦ (mem_uncertainSet.mp hU).2 hψ

/-- A map `ψ : Set Ω → Set Ω` is a weak complementation on `𝒜` if `ψ` preserves membership in `𝒜`,
satisfies `ψ H ⊆ Hᶜ` on `𝒜`, and reverses inclusion on uncertain sets on `𝒜`. -/
def IsWeakComplementation (𝒜 : BooleanSubalgebra (Set Ω)) (ψ : Set Ω → Set Ω) : Prop :=
  (∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ H ∈ 𝒜) ∧ (∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ H ⊆ Hᶜ) ∧
    (∀ ⦃H K : Set Ω⦄, H ∈ 𝒜 → K ∈ 𝒜 → H ⊆ K → uncertainSet ψ K ⊆ uncertainSet ψ H)

theorem isWeakComplementation_def (𝒜 : BooleanSubalgebra (Set Ω)) (ψ : Set Ω → Set Ω) :
    IsWeakComplementation 𝒜 ψ = ((∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ H ∈ 𝒜) ∧
      (∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ H ⊆ Hᶜ) ∧
      (∀ ⦃H K : Set Ω⦄, H ∈ 𝒜 → K ∈ 𝒜 → H ⊆ K → uncertainSet ψ K ⊆ uncertainSet ψ H)) := by rfl

@[simp, grind =]
theorem isWeakComplementation_iff {𝒜 : BooleanSubalgebra (Set Ω)} {ψ : Set Ω → Set Ω} :
    IsWeakComplementation 𝒜 ψ ↔ (∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ H ∈ 𝒜) ∧
      (∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ H ⊆ Hᶜ) ∧
      (∀ ⦃H K : Set Ω⦄, H ∈ 𝒜 → K ∈ 𝒜 → H ⊆ K → uncertainSet ψ K ⊆ uncertainSet ψ H) := by rfl

/-- A weak complementation on `𝒜` maps events in `𝒜` back into `𝒜`. -/
theorem IsWeakComplementation.mem {𝒜 : BooleanSubalgebra (Set Ω)} {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation 𝒜 ψ) {H : Set Ω} (hH : H ∈ 𝒜) : ψ H ∈ 𝒜 := hψ.1 hH

/-- A weak complementation on `𝒜` sends every `H ∈ 𝒜` inside `Hᶜ`. -/
theorem IsWeakComplementation.subset_compl {𝒜 : BooleanSubalgebra (Set Ω)} {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation 𝒜 ψ) {H : Set Ω} (hH : H ∈ 𝒜) : ψ H ⊆ Hᶜ := hψ.2.1 hH

/-- A weak complementation on `𝒜` reverses inclusion on uncertain sets for events in `𝒜`. -/
theorem IsWeakComplementation.uncertainSet_antitone {𝒜 : BooleanSubalgebra (Set Ω)}
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation 𝒜 ψ) {H K : Set Ω}
    (hH : H ∈ 𝒜) (hK : K ∈ 𝒜) (hHK : H ⊆ K) :
    uncertainSet ψ K ⊆ uncertainSet ψ H := hψ.2.2 hH hK hHK

/-- If `ψ` is a weak complementation on `𝒜`, then `uncertainSet ψ H ∈ 𝒜` for every `H ∈ 𝒜`. -/
theorem IsWeakComplementation.uncertainSet_mem {𝒜 : BooleanSubalgebra (Set Ω)}
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation 𝒜 ψ) {H : Set Ω} (hH : H ∈ 𝒜) :
    uncertainSet ψ H ∈ 𝒜 :=
  uncertainSet_def ψ H ▸ 𝒜.sdiff_mem (𝒜.compl_mem hH) (hψ.mem hH)

/-- A map `ψ : Set Ω → Set Ω` is a regular weak complementation on `𝒜` if it is a weak
complementation on `𝒜` and satisfies `ψ (ψ H) ⊆ H` for every `H ∈ 𝒜`. -/
def IsRegularWeakComplementation (𝒜 : BooleanSubalgebra (Set Ω)) (ψ : Set Ω → Set Ω) : Prop :=
  IsWeakComplementation 𝒜 ψ ∧ ∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ (ψ H) ⊆ H

theorem isRegularWeakComplementation_def (𝒜 : BooleanSubalgebra (Set Ω)) (ψ : Set Ω → Set Ω) :
    IsRegularWeakComplementation 𝒜 ψ =
      (IsWeakComplementation 𝒜 ψ ∧ ∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ (ψ H) ⊆ H) := by rfl

@[simp, grind =]
theorem isRegularWeakComplementation_iff {𝒜 : BooleanSubalgebra (Set Ω)} {ψ : Set Ω → Set Ω} :
    IsRegularWeakComplementation 𝒜 ψ ↔
      IsWeakComplementation 𝒜 ψ ∧ ∀ ⦃H : Set Ω⦄, H ∈ 𝒜 → ψ (ψ H) ⊆ H := by rfl

/-- Every regular weak complementation is a weak complementation. -/
theorem IsRegularWeakComplementation.isWeakComplementation {𝒜 : BooleanSubalgebra (Set Ω)}
    {ψ : Set Ω → Set Ω} (hψ : IsRegularWeakComplementation 𝒜 ψ) :
    IsWeakComplementation 𝒜 ψ := hψ.1

/-- Double application of a regular weak complementation on `𝒜` is contained in the original
event. -/
theorem IsRegularWeakComplementation.apply_apply_subset {𝒜 : BooleanSubalgebra (Set Ω)}
    {ψ : Set Ω → Set Ω} (hψ : IsRegularWeakComplementation 𝒜 ψ) {H : Set Ω} (hH : H ∈ 𝒜) :
    ψ (ψ H) ⊆ H := hψ.2 hH

/-- Every sample space `Ω` decomposes as `H ∪ ψ H ∪ uncertainSet ψ H`. -/
theorem union_apply_union_uncertainSet (ψ : Set Ω → Set Ω) (H : Set Ω) :
    H ∪ ψ H ∪ uncertainSet ψ H = Set.univ := by
  ext ω
  simp only [Set.mem_union, mem_uncertainSet, Set.mem_univ, iff_true]
  tauto

/-- For a weak complementation `ψ` on `𝒜` and `H ∈ 𝒜`, `(ψ H)ᶜ = H ∪ uncertainSet ψ H`. -/
theorem compl_apply_eq_union_uncertainSet {𝒜 : BooleanSubalgebra (Set Ω)} {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation 𝒜 ψ) {H : Set Ω} (hH : H ∈ 𝒜) :
    (ψ H)ᶜ = H ∪ uncertainSet ψ H := by
  have hsub := hψ.subset_compl hH
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_union, mem_uncertainSet]
  exact ⟨fun hω ↦ by by_cases hωH : ω ∈ H <;> simp [hωH, hω],
    by rintro (hωH | ⟨_, hω⟩); exacts [fun hωψ ↦ hsub hωψ hωH, hω]⟩

/-- For a weak complementation `ψ` on `𝒜` and `H ∈ 𝒜`, `H` and `ψ H` are disjoint. -/
theorem disjoint_self_apply {𝒜 : BooleanSubalgebra (Set Ω)} {ψ : Set Ω → Set Ω}
    (hψ : IsWeakComplementation 𝒜 ψ) {H : Set Ω} (hH : H ∈ 𝒜) : Disjoint H (ψ H) :=
  Set.disjoint_left.mpr fun _ hωH hωψ ↦ hψ.subset_compl hH hωψ hωH

@[simp]
theorem uncertainSet_compl (H : Set Ω) : uncertainSet compl H = ∅ := by ext ω; simp

/-- Standard complementation is a regular weak complementation on any Boolean subalgebra. -/
theorem isRegularWeakComplementation_compl (𝒜 : BooleanSubalgebra (Set Ω)) :
    IsRegularWeakComplementation 𝒜 compl :=
  isRegularWeakComplementation_iff.mpr
    ⟨isWeakComplementation_iff.mpr ⟨fun _ hH ↦ 𝒜.compl_mem hH, fun _ _ ↦ subset_rfl,
      fun _ _ _ _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩

/-- If `ψ` is a weak complementation on `𝒜`, then `H ↦ H ∪ ψ H` is monotone on `𝒜`. -/
theorem IsWeakComplementation.union_apply_mono {𝒜 : BooleanSubalgebra (Set Ω)}
    {ψ : Set Ω → Set Ω} (hψ : IsWeakComplementation 𝒜 ψ) {H K : Set Ω}
    (hH : H ∈ 𝒜) (hK : K ∈ 𝒜) (hHK : H ⊆ K) : H ∪ ψ H ⊆ K ∪ ψ K := by
  intro ω hω
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have hωU := mem_uncertainSet.mp (hψ.uncertainSet_antitone hH hK hHK (mem_uncertainSet.mpr hnot))
  exact hω.elim hωU.1 hωU.2

end WeakComplementation

/-! ### 3. $\mathcal{Z}$-complementation -/

section ZComplementation

variable {Ω : Type*}

private lemma isPartition_range_of_indexedPartition {ι : Type*} {Z : ι → Set Ω}
    (hZ : IndexedPartition Z) : Setoid.IsPartition (Set.range Z) := by
  refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hZ.disjoint fun h ↦ hij (congrArg Z h)
  · exact fun ω ↦ ⟨Z (hZ.index ω), ⟨hZ.index ω, rfl⟩, hZ.mem_index ω⟩
  · rintro ⟨i, hi⟩
    exact Set.notMem_empty _ (hi ▸ hZ.some_mem i)

/-- The $\mathcal{Z}$-complementation of `H` with respect to `mathcalZ : Set (Set Ω)`, given by
`⋃ (Z ∈ mathcalZ) (_ : (H ∩ Z).Nonempty), Hᶜ ∩ Z`. -/
def zCompl (mathcalZ : Set (Set Ω)) (H : Set Ω) : Set Ω :=
  ⋃ (Z ∈ mathcalZ) (_ : (H ∩ Z).Nonempty), Hᶜ ∩ Z

theorem zCompl_def (mathcalZ : Set (Set Ω)) (H : Set Ω) :
    zCompl mathcalZ H = ⋃ (Z ∈ mathcalZ) (_ : (H ∩ Z).Nonempty), Hᶜ ∩ Z := by rfl

@[simp, grind =]
theorem mem_zCompl {mathcalZ : Set (Set Ω)} {H : Set Ω} {ω : Ω} :
    ω ∈ zCompl mathcalZ H ↔ ω ∉ H ∧ ∃ Z ∈ mathcalZ, (H ∩ Z).Nonempty ∧ ω ∈ Z := by
  simp only [zCompl, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, exists_prop]
  exact ⟨fun ⟨Z, hZ, hne, hωH, hωZ⟩ ↦ ⟨hωH, Z, hZ, hne, hωZ⟩,
    fun ⟨hωH, Z, hZ, hne, hωZ⟩ ↦ ⟨Z, hZ, hne, hωH, hωZ⟩⟩

/-- Representation of `zCompl` along an indexed family `Z : ι → Set Ω`. -/
theorem zCompl_range {ι : Type*} (Z : ι → Set Ω) (H : Set Ω) :
    zCompl (Set.range Z) H = ⋃ (i : ι) (_ : (H ∩ Z i).Nonempty), Hᶜ ∩ Z i := by
  ext ω
  simp only [mem_zCompl, Set.mem_range, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
    exists_prop]
  exact ⟨fun ⟨hωH, _, ⟨i, rfl⟩, hne, hωZ⟩ ↦ ⟨i, hne, hωH, hωZ⟩,
    fun ⟨i, hne, hωH, hωZ⟩ ↦ ⟨hωH, Z i, ⟨i, rfl⟩, hne, hωZ⟩⟩

/-- For every family `mathcalZ` and event `H`, `zCompl mathcalZ H ⊆ Hᶜ`. -/
theorem zCompl_subset_compl (mathcalZ : Set (Set Ω)) (H : Set Ω) :
    zCompl mathcalZ H ⊆ Hᶜ := fun _ hω ↦ (mem_zCompl.mp hω).1

@[simp]
theorem zCompl_empty (mathcalZ : Set (Set Ω)) : zCompl mathcalZ ∅ = ∅ := by ext ω; simp

@[simp]
theorem zCompl_univ (mathcalZ : Set (Set Ω)) : zCompl mathcalZ Set.univ = ∅ := by ext ω; simp

/-- Under pairwise disjointness of `mathcalZ`, any union of blocks in `mathcalZ` has empty
$\mathcal{Z}$-complement. -/
theorem zCompl_sUnion_of_subset {mathcalZ S : Set (Set Ω)} (hdisj : mathcalZ.PairwiseDisjoint id)
    (hS : S ⊆ mathcalZ) : zCompl mathcalZ (⋃₀ S) = ∅ := by
  ext ω
  simp only [mem_zCompl, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  rintro hωS Z hZ ⟨x, hxS, hxZ⟩ hωZ
  rcases Set.mem_sUnion.mp hxS with ⟨Z', hZ'S, hxZ'⟩
  have hEq : Z' = Z := hdisj.elim_set (hS hZ'S) hZ x hxZ' hxZ
  exact hωS (Set.mem_sUnion.mpr ⟨Z', hZ'S, hEq ▸ hωZ⟩)

/-- Under pairwise disjointness of `mathcalZ`, every block `Z ∈ mathcalZ` satisfies
`zCompl mathcalZ Z = ∅`. -/
theorem zCompl_mem_of_pairwiseDisjoint {mathcalZ : Set (Set Ω)}
    (hdisj : mathcalZ.PairwiseDisjoint id) {Z : Set Ω} (hZ : Z ∈ mathcalZ) :
    zCompl mathcalZ Z = ∅ := by
  simpa using zCompl_sUnion_of_subset hdisj (Set.singleton_subset_iff.mpr hZ)

/-- Every block of an indexed partition `Z` has empty $\mathcal{Z}$-complement. -/
theorem zCompl_range_apply {ι : Type*} {Z : ι → Set Ω} (hZ : IndexedPartition Z) (n : ι) :
    zCompl (Set.range Z) (Z n) = ∅ :=
  zCompl_mem_of_pairwiseDisjoint (isPartition_range_of_indexedPartition hZ).pairwiseDisjoint
    ⟨n, rfl⟩

/-- Any union of blocks of an indexed partition `Z` has empty $\mathcal{Z}$-complement. -/
theorem zCompl_range_biUnion {ι : Type*} {Z : ι → Set Ω} (hZ : IndexedPartition Z) (I : Set ι) :
    zCompl (Set.range Z) (⋃ i ∈ I, Z i) = ∅ := by
  rw [(Set.sUnion_image Z I).symm]
  exact zCompl_sUnion_of_subset (isPartition_range_of_indexedPartition hZ).pairwiseDisjoint
    (Set.image_subset_range Z I)

/-- When `mathcalZ` partitions `Ω`, `uncertainSet (zCompl mathcalZ) H` is the union of all blocks
in `mathcalZ` disjoint from `H`. -/
theorem uncertainSet_zCompl_eq_biUnion_disjoint {mathcalZ : Set (Set Ω)}
    (hZ : Setoid.IsPartition mathcalZ) (H : Set Ω) :
    uncertainSet (zCompl mathcalZ) H = ⋃ (Z ∈ mathcalZ) (_ : H ∩ Z = ∅), Z := by
  ext ω
  obtain ⟨Z₀, ⟨hZ₀, hωZ₀⟩, huniq⟩ := hZ.2 ω
  simp only [mem_uncertainSet, mem_zCompl, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hωH, hnot⟩
    exact ⟨Z₀, hZ₀, Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hnot ⟨hωH, Z₀, hZ₀, hne, hωZ₀⟩,
      hωZ₀⟩
  · rintro ⟨Z, hZm, hdisj, hωZ⟩
    have hEq : Z = Z₀ := huniq Z ⟨hZm, hωZ⟩
    subst hEq
    refine ⟨fun hωH ↦ Set.notMem_empty ω (hdisj ▸ ⟨hωH, hωZ⟩), ?_⟩
    rintro ⟨_, Z', hZ', hne, hωZ'⟩
    exact hne.ne_empty (huniq Z' ⟨hZ', hωZ'⟩ ▸ hdisj)

/-- Indexed-partition form of `uncertainSet_zCompl_eq_biUnion_disjoint`. -/
theorem uncertainSet_zCompl_range_eq_biUnion_disjoint {ι : Type*} {Z : ι → Set Ω}
    (hZ : IndexedPartition Z) (H : Set Ω) :
    uncertainSet (zCompl (Set.range Z)) H = ⋃ (i : ι) (_ : H ∩ Z i = ∅), Z i := by
  rw [uncertainSet_zCompl_eq_biUnion_disjoint (isPartition_range_of_indexedPartition hZ)]
  ext ω; simp

/-- When `mathcalZ` partitions `Ω`, `uncertainSet (zCompl mathcalZ) H` equals the union of all
blocks `Z ∈ mathcalZ` contained in `Hᶜ`. -/
theorem uncertainSet_zCompl_eq_biUnion_subset_compl {mathcalZ : Set (Set Ω)}
    (hZ : Setoid.IsPartition mathcalZ) (H : Set Ω) :
    uncertainSet (zCompl mathcalZ) H = ⋃ (Z ∈ mathcalZ) (_ : Z ⊆ Hᶜ), Z := by
  rw [uncertainSet_zCompl_eq_biUnion_disjoint hZ]
  ext ω
  simp only [Set.mem_iUnion, exists_prop, ← Set.disjoint_iff_inter_eq_empty, disjoint_comm,
    Set.subset_compl_iff_disjoint_right]

/-- Indexed-partition form of `uncertainSet_zCompl_eq_biUnion_subset_compl`. -/
theorem uncertainSet_zCompl_range_eq_biUnion_subset_compl {ι : Type*} {Z : ι → Set Ω}
    (hZ : IndexedPartition Z) (H : Set Ω) :
    uncertainSet (zCompl (Set.range Z)) H = ⋃ (i : ι) (_ : Z i ⊆ Hᶜ), Z i := by
  rw [uncertainSet_zCompl_eq_biUnion_subset_compl (isPartition_range_of_indexedPartition hZ)]
  ext ω; simp

/-- Unconditional decomposition `(zCompl mathcalZ H)ᶜ = H ∪ uncertainSet (zCompl mathcalZ) H`. -/
theorem compl_zCompl_eq_union_uncertainSet (mathcalZ : Set (Set Ω)) (H : Set Ω) :
    (zCompl mathcalZ H)ᶜ = H ∪ uncertainSet (zCompl mathcalZ) H := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_union, mem_uncertainSet]
  exact ⟨fun h ↦ by by_cases hH : ω ∈ H <;> simp [hH, h],
    by rintro (hH | ⟨_, h⟩); exacts [fun hψ ↦ (mem_zCompl.mp hψ).1 hH, h]⟩

/-- When `mathcalZ` partitions `Ω`, `(zCompl mathcalZ H)ᶜ` is the union of `H` and all blocks of
`mathcalZ` disjoint from `H`. -/
theorem compl_zCompl_eq {mathcalZ : Set (Set Ω)} (hZ : Setoid.IsPartition mathcalZ) (H : Set Ω) :
    (zCompl mathcalZ H)ᶜ = H ∪ ⋃ (Z ∈ mathcalZ) (_ : H ∩ Z = ∅), Z := by
  rw [compl_zCompl_eq_union_uncertainSet, uncertainSet_zCompl_eq_biUnion_disjoint hZ]

/-- Indexed-partition form of `compl_zCompl_eq`. -/
theorem compl_zCompl_range_eq {ι : Type*} {Z : ι → Set Ω} (hZ : IndexedPartition Z) (H : Set Ω) :
    (zCompl (Set.range Z) H)ᶜ = H ∪ ⋃ (i : ι) (_ : H ∩ Z i = ∅), Z i := by
  rw [compl_zCompl_eq (isPartition_range_of_indexedPartition hZ)]
  ext ω; simp

/-- If `mathcalZ` partitions `Ω` and `H` is a nonempty subset of `Z ∈ mathcalZ`, then
`zCompl mathcalZ H = Z ∩ Hᶜ`. -/
theorem zCompl_eq_inter_compl_of_subset {mathcalZ : Set (Set Ω)}
    (hpart : Setoid.IsPartition mathcalZ) {Z H : Set Ω} (hZ : Z ∈ mathcalZ) (hHZ : H ⊆ Z)
    (hH : H.Nonempty) : zCompl mathcalZ H = Z ∩ Hᶜ := by
  ext ω
  simp only [mem_zCompl, Set.mem_inter_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨hωH, Z', hZ', ⟨x, hxH, hxZ'⟩, hωZ'⟩
    have hEq : Z = Z' := hpart.pairwiseDisjoint.elim_set hZ hZ' x (hHZ hxH) hxZ'
    exact ⟨hEq ▸ hωZ', hωH⟩
  · rintro ⟨hωZ, hωH⟩
    exact ⟨hωH, Z, hZ, by rwa [Set.inter_eq_self_of_subset_left hHZ], hωZ⟩

/-- If `mathcalZ` partitions `Ω` and `H` is a nonempty subset of `Z ∈ mathcalZ`, then
`uncertainSet (zCompl mathcalZ) H = Zᶜ`. -/
theorem uncertainSet_zCompl_eq_compl_of_subset {mathcalZ : Set (Set Ω)}
    (hpart : Setoid.IsPartition mathcalZ) {Z H : Set Ω} (hZ : Z ∈ mathcalZ) (hHZ : H ⊆ Z)
    (hH : H.Nonempty) : uncertainSet (zCompl mathcalZ) H = Zᶜ := by
  rw [uncertainSet_def, zCompl_eq_inter_compl_of_subset hpart hZ hHZ hH]
  ext ω
  simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨hωH, hnot⟩ hωZ ↦ hnot ⟨hωZ, hωH⟩,
    fun hωZ ↦ ⟨fun hωH ↦ hωZ (hHZ hωH), fun h ↦ hωZ h.1⟩⟩

/-- Indexed-partition form of `zCompl_eq_inter_compl_of_subset`. -/
theorem zCompl_range_eq_inter_compl_of_subset {ι : Type*} {Z : ι → Set Ω}
    (hZ : IndexedPartition Z) {n : ι} {H : Set Ω} (hHZ : H ⊆ Z n) (hH : H.Nonempty) :
    zCompl (Set.range Z) H = Z n ∩ Hᶜ :=
  zCompl_eq_inter_compl_of_subset (isPartition_range_of_indexedPartition hZ) ⟨n, rfl⟩ hHZ hH

/-- Indexed-partition form of `uncertainSet_zCompl_eq_compl_of_subset`. -/
theorem uncertainSet_zCompl_range_eq_compl_of_subset {ι : Type*} {Z : ι → Set Ω}
    (hZ : IndexedPartition Z) {n : ι} {H : Set Ω} (hHZ : H ⊆ Z n) (hH : H.Nonempty) :
    uncertainSet (zCompl (Set.range Z)) H = (Z n)ᶜ :=
  uncertainSet_zCompl_eq_compl_of_subset (isPartition_range_of_indexedPartition hZ) ⟨n, rfl⟩
    hHZ hH

end ZComplementation

/-! ### 4. Failure of isotonicity and contraposition under strict inclusion -/

section RemarkCounterexample

variable {Ω : Type*} {M : ℕ}

/-- Given an indexed partition `Z : Fin (M + 1) → Set Ω` with `1 ≤ M` and a nonempty subset
`B ⊆ Z 1`, the $\mathcal{Z}$-complement of `Z 0 ∪ B` is `Z 1 \ B`. -/
theorem zCompl_range_union_of_subset {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z)
    (hM : 1 ≤ M) {B : Set Ω} (hBne : B.Nonempty) (hBsub : B ⊆ Z ⟨1, by omega⟩) :
    zCompl (Set.range Z) (Z 0 ∪ B) = Z ⟨1, by omega⟩ \ B := by
  let i1 : Fin (M + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (M + 1)) ≠ i1 := Fin.ne_of_val_ne (by simp [i1])
  ext ω
  simp only [mem_zCompl, Set.mem_union, not_or, Set.mem_range, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨hω0, hωB⟩, _, ⟨i, rfl⟩, ⟨x, hx0 | hxB, hxi⟩, hωi⟩
    · exact False.elim (hω0 (hZ.eq_of_mem hxi hx0 ▸ hωi))
    · exact ⟨hZ.eq_of_mem hxi (hBsub hxB) ▸ hωi, hωB⟩
  · rintro ⟨hω1, hωB⟩
    rcases hBne with ⟨b, hb⟩
    exact ⟨⟨Set.disjoint_right.mp (hZ.disjoint h01) hω1, hωB⟩, Z i1, ⟨i1, rfl⟩,
      ⟨b, Or.inr hb, hBsub hb⟩, hω1⟩

/-- If `1 ≤ M` and `B` is a nonempty proper subset of `Z 1`, then `H = Z 0` and `K = Z 0 ∪ B`
satisfy `H ⊂ K`, `zCompl H = ∅`, `zCompl K = Z 1 \ B`, yet neither `H ∪ H_{ψ_Z} ⊆ K ∪ K_{ψ_Z}`
nor `ψ_Z(K) ⊆ ψ_Z(H)` holds. -/
theorem zCompl_range_ssubset_counterexample {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z)
    (hM : 1 ≤ M) {B : Set Ω} (hBne : B.Nonempty) (hBsub : B ⊂ Z ⟨1, by omega⟩) :
    let H := Z 0
    let K := Z 0 ∪ B
    H ⊂ K ∧ zCompl (Set.range Z) H = ∅ ∧ zCompl (Set.range Z) K = Z ⟨1, by omega⟩ \ B ∧
      ¬ (H ∪ uncertainSet (zCompl (Set.range Z)) H ⊆
          K ∪ uncertainSet (zCompl (Set.range Z)) K) ∧
      ¬ (zCompl (Set.range Z) K ⊆ zCompl (Set.range Z) H) := by
  let i1 : Fin (M + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (M + 1)) ≠ i1 := Fin.ne_of_val_ne (by simp [i1])
  have hH : zCompl (Set.range Z) (Z 0) = ∅ := zCompl_range_apply hZ 0
  have hK : zCompl (Set.range Z) (Z 0 ∪ B) = Z i1 \ B :=
    zCompl_range_union_of_subset hZ hM hBne hBsub.subset
  have hdiff_ne : (Z i1 \ B).Nonempty := Set.nonempty_of_ssubset hBsub
  refine ⟨⟨Set.subset_union_left, fun hsub ↦ ?_⟩, hH, hK, fun hsub ↦ ?_, fun hsub ↦ ?_⟩
  · rcases hBne with ⟨b, hb⟩
    exact Set.disjoint_left.mp (hZ.disjoint h01) (hsub (Or.inr hb)) (hBsub.subset hb)
  · rw [← compl_zCompl_eq_union_uncertainSet, ← compl_zCompl_eq_union_uncertainSet, hH, hK,
      Set.compl_empty, Set.univ_subset_iff, ← Set.compl_empty, compl_inj_iff] at hsub
    exact hdiff_ne.ne_empty hsub
  · rw [hH, hK, Set.subset_empty_iff] at hsub
    exact hdiff_ne.ne_empty hsub

/-- Non-isotonicity of `H ↦ H ∪ uncertainSet (zCompl (Set.range Z)) H` when `1 ≤ M`. -/
theorem not_union_uncertainSet_zCompl_subset_of_ssubset {Z : Fin (M + 1) → Set Ω}
    (hZ : IndexedPartition Z) (hM : 1 ≤ M) {B : Set Ω} (hBne : B.Nonempty)
    (hBsub : B ⊂ Z ⟨1, by omega⟩) :
    ¬ (Z 0 ∪ uncertainSet (zCompl (Set.range Z)) (Z 0) ⊆
        (Z 0 ∪ B) ∪ uncertainSet (zCompl (Set.range Z)) (Z 0 ∪ B)) :=
  (zCompl_range_ssubset_counterexample hZ hM hBne hBsub).2.2.2.1

/-- Failure of order-reversal `zCompl K ⊆ zCompl H` for `H = Z 0 ⊂ Z 0 ∪ B = K` when `1 ≤ M`. -/
theorem not_zCompl_subset_of_ssubset {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z)
    (hM : 1 ≤ M) {B : Set Ω} (hBne : B.Nonempty) (hBsub : B ⊂ Z ⟨1, by omega⟩) :
    ¬ (zCompl (Set.range Z) (Z 0 ∪ B) ⊆ zCompl (Set.range Z) (Z 0)) :=
  (zCompl_range_ssubset_counterexample hZ hM hBne hBsub).2.2.2.2

end RemarkCounterexample

/-! ### 5. Algebraic properties, regularity, cardinality criterion, and refinement -/

section PropositionIdentities

variable {Ω : Type*}

/-- If `mathcalZ` is a finite subset of `𝒜`, then `zCompl mathcalZ` maps `𝒜` into `𝒜`. -/
theorem zCompl_mem {𝒜 : BooleanSubalgebra (Set Ω)} {mathcalZ : Set (Set Ω)}
    (hfin : mathcalZ.Finite) (hsub : mathcalZ ⊆ (𝒜 : Set (Set Ω))) {H : Set Ω} (hH : H ∈ 𝒜) :
    zCompl mathcalZ H ∈ 𝒜 := by
  have hEq : zCompl mathcalZ H = ⨆ Z ∈ {Z ∈ mathcalZ | (H ∩ Z).Nonempty}, Hᶜ ∩ Z := by
    ext ω
    simp only [mem_zCompl, Set.iSup_eq_iUnion, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_compl_iff, exists_prop]
    exact ⟨fun ⟨hωH, Z, hZ, hne, hωZ⟩ ↦ ⟨Z, ⟨hZ, hne⟩, hωH, hωZ⟩,
      fun ⟨Z, ⟨hZ, hne⟩, hωH, hωZ⟩ ↦ ⟨hωH, Z, hZ, hne, hωZ⟩⟩
  rw [hEq]
  exact 𝒜.biSup_mem (hfin.subset (Set.sep_subset _ _)) fun Z hZ ↦
    𝒜.inf_mem (𝒜.compl_mem hH) (hsub hZ.1)

/-- If `mathcalZ` is a countable family of measurable events, `zCompl mathcalZ` preserves
measurability. -/
theorem measurableSet_zCompl [MeasurableSpace Ω] {mathcalZ : Set (Set Ω)}
    (hcount : mathcalZ.Countable) (hmeas : ∀ Z ∈ mathcalZ, MeasurableSet Z)
    {H : Set Ω} (hH : MeasurableSet H) : MeasurableSet (zCompl mathcalZ H) := by
  have hEq : zCompl mathcalZ H = ⋃ Z ∈ {Z ∈ mathcalZ | (H ∩ Z).Nonempty}, Hᶜ ∩ Z := by
    ext ω
    simp only [mem_zCompl, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_compl_iff, exists_prop]
    exact ⟨fun ⟨hωH, Z, hZ, hne, hωZ⟩ ↦ ⟨Z, ⟨hZ, hne⟩, hωH, hωZ⟩,
      fun ⟨Z, ⟨hZ, hne⟩, hωH, hωZ⟩ ↦ ⟨hωH, Z, hZ, hne, hωZ⟩⟩
  rw [hEq]
  exact MeasurableSet.biUnion (hcount.mono (Set.sep_subset _ _)) fun Z hZ ↦
    hH.compl.inter (hmeas Z hZ.1)

/-- On `⊤`, `zCompl mathcalZ` is a weak complementation for any family `mathcalZ : Set (Set Ω)`,
even without pairwise disjointness or covering. -/
theorem isWeakComplementation_zCompl_top (mathcalZ : Set (Set Ω)) :
    IsWeakComplementation ⊤ (zCompl mathcalZ) := by
  refine isWeakComplementation_iff.mpr
    ⟨fun _ _ ↦ BooleanSubalgebra.mem_top, fun H _ ↦ zCompl_subset_compl mathcalZ H, ?_⟩
  intro H K _ _ hHK ω hω
  simp only [mem_uncertainSet, mem_zCompl] at hω ⊢
  exact ⟨fun hωH ↦ hω.1 (hHK hωH), fun ⟨_, Z, hZ, hne, hωZ⟩ ↦
    hω.2 ⟨hω.1, Z, hZ, hne.mono (Set.inter_subset_inter_left Z hHK), hωZ⟩⟩

/-- For a finite family `mathcalZ ⊆ 𝒜`, `zCompl mathcalZ` is a weak complementation on `𝒜`. -/
theorem isWeakComplementation_zCompl {𝒜 : BooleanSubalgebra (Set Ω)} {mathcalZ : Set (Set Ω)}
    (hfin : mathcalZ.Finite) (hsub : mathcalZ ⊆ (𝒜 : Set (Set Ω))) :
    IsWeakComplementation 𝒜 (zCompl mathcalZ) :=
  isWeakComplementation_iff.mpr
    ⟨fun _ hH ↦ zCompl_mem hfin hsub hH, fun H _ ↦ zCompl_subset_compl mathcalZ H,
      fun _ _ _ _ hHK ↦ (isWeakComplementation_zCompl_top mathcalZ).uncertainSet_antitone
        BooleanSubalgebra.mem_top BooleanSubalgebra.mem_top hHK⟩

/-- For a countable family of measurable sets `mathcalZ`, `zCompl mathcalZ` is a weak
complementation on `measurableBooleanSubalgebra Ω`. -/
theorem isWeakComplementation_zCompl_measurableBooleanSubalgebra [MeasurableSpace Ω]
    {mathcalZ : Set (Set Ω)} (hcount : mathcalZ.Countable)
    (hmeas : ∀ Z ∈ mathcalZ, MeasurableSet Z) :
    IsWeakComplementation (measurableBooleanSubalgebra Ω) (zCompl mathcalZ) :=
  isWeakComplementation_iff.mpr
    ⟨fun _ hH ↦ measurableSet_zCompl hcount hmeas hH, fun H _ ↦ zCompl_subset_compl mathcalZ H,
      fun _ _ _ _ hHK ↦ (isWeakComplementation_zCompl_top mathcalZ).uncertainSet_antitone
        BooleanSubalgebra.mem_top BooleanSubalgebra.mem_top hHK⟩

/-- If `mathcalZ` is pairwise disjoint, `zCompl mathcalZ (zCompl mathcalZ H) ⊆ H`. -/
theorem zCompl_zCompl_subset_of_pairwiseDisjoint {mathcalZ : Set (Set Ω)}
    (hdisj : mathcalZ.PairwiseDisjoint id) (H : Set Ω) :
    zCompl mathcalZ (zCompl mathcalZ H) ⊆ H := by
  intro ω hω
  rcases mem_zCompl.mp hω with ⟨hωnot, Z, hZ, ⟨x, hxψ, hxZ⟩, hωZ⟩
  rcases mem_zCompl.mp hxψ with ⟨_, Z', hZ', hne', hxZ'⟩
  have hEq : Z' = Z := hdisj.elim_set hZ' hZ x hxZ' hxZ
  subst hEq
  by_contra hωH
  exact hωnot (mem_zCompl.mpr ⟨hωH, Z', hZ', hne', hωZ⟩)

/-- For any (possibly uncountable) partition `mathcalZ` of `Ω`, `zCompl mathcalZ` is a regular weak
complementation on `⊤`. -/
theorem isRegularWeakComplementation_zCompl_top {mathcalZ : Set (Set Ω)}
    (hZ : Setoid.IsPartition mathcalZ) : IsRegularWeakComplementation ⊤ (zCompl mathcalZ) :=
  isRegularWeakComplementation_iff.mpr
    ⟨isWeakComplementation_zCompl_top mathcalZ,
      fun H _ ↦ zCompl_zCompl_subset_of_pairwiseDisjoint hZ.pairwiseDisjoint H⟩

/-- For a finite partition `mathcalZ ⊆ 𝒜`, `zCompl mathcalZ` is a regular weak complementation on
`𝒜`. -/
theorem isRegularWeakComplementation_zCompl {𝒜 : BooleanSubalgebra (Set Ω)}
    {mathcalZ : Set (Set Ω)} (hZ : Setoid.IsPartition mathcalZ) (hfin : mathcalZ.Finite)
    (hsub : mathcalZ ⊆ (𝒜 : Set (Set Ω))) :
    IsRegularWeakComplementation 𝒜 (zCompl mathcalZ) :=
  isRegularWeakComplementation_iff.mpr
    ⟨isWeakComplementation_zCompl hfin hsub,
      fun H _ ↦ zCompl_zCompl_subset_of_pairwiseDisjoint hZ.pairwiseDisjoint H⟩

/-- For a finite indexed partition `Z : Fin (M + 1) → Set Ω` whose blocks belong to `𝒜`,
`zCompl (Set.range Z)` is a regular weak complementation on `𝒜`. -/
theorem isRegularWeakComplementation_zCompl_range {𝒜 : BooleanSubalgebra (Set Ω)} {M : ℕ}
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmem : ∀ n, Z n ∈ 𝒜) :
    IsRegularWeakComplementation 𝒜 (zCompl (Set.range Z)) :=
  isRegularWeakComplementation_zCompl (isPartition_range_of_indexedPartition hZ)
    (Set.finite_range Z) (by rintro _ ⟨n, rfl⟩; exact hmem n)

/-- Overlapping two-set cover `{{0, 1}, {1, 2}}` of `Fin 3` witnessing a non-regular weak
complementation. -/
def nonRegularCoverFin3 : Set (Set (Fin 3)) := {{0, 1}, {1, 2}}

theorem nonRegularCoverFin3_def :
    nonRegularCoverFin3 = ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) := by rfl

/-- The family `nonRegularCoverFin3` covers `Fin 3`. -/
theorem sUnion_nonRegularCoverFin3 : ⋃₀ nonRegularCoverFin3 = Set.univ := by
  ext x; fin_cases x <;> simp [nonRegularCoverFin3_def]

/-- `zCompl nonRegularCoverFin3` is a weak complementation on `⊤`. -/
theorem isWeakComplementation_zCompl_nonRegularCoverFin3 :
    IsWeakComplementation ⊤ (zCompl nonRegularCoverFin3) :=
  isWeakComplementation_zCompl_top nonRegularCoverFin3

/-- `zCompl nonRegularCoverFin3` is not a regular weak complementation on `⊤`. -/
theorem not_isRegularWeakComplementation_zCompl_nonRegularCoverFin3 :
    ¬ IsRegularWeakComplementation ⊤ (zCompl nonRegularCoverFin3) := by
  intro hreg
  have hsub := hreg.apply_apply_subset (H := ({0} : Set (Fin 3))) BooleanSubalgebra.mem_top
  have h1 : (1 : Fin 3) ∈ zCompl nonRegularCoverFin3 ({0} : Set (Fin 3)) :=
    mem_zCompl.mpr ⟨by decide, {0, 1}, by simp [nonRegularCoverFin3_def], ⟨0, by simp⟩, by simp⟩
  have h2not : (2 : Fin 3) ∉ zCompl nonRegularCoverFin3 ({0} : Set (Fin 3)) := by
    rw [mem_zCompl]
    rintro ⟨-, Z, hZ, ⟨x, hx0, hxZ⟩, h2Z⟩
    rw [Set.mem_singleton_iff] at hx0; subst hx0
    rw [nonRegularCoverFin3_def] at hZ
    rcases hZ with rfl | rfl <;> simp at hxZ h2Z
  have h2 :
      (2 : Fin 3) ∈ zCompl nonRegularCoverFin3 (zCompl nonRegularCoverFin3 ({0} : Set (Fin 3))) :=
    mem_zCompl.mpr ⟨h2not, {1, 2}, by simp [nonRegularCoverFin3_def], ⟨1, h1, by simp⟩, by simp⟩
  exact absurd (hsub h2) (by simp)

/-- Formula for the $\mathcal{Z}$-complement of a union `H ∪ K`. -/
theorem zCompl_union (mathcalZ : Set (Set Ω)) (H K : Set Ω) :
    zCompl mathcalZ (H ∪ K) =
      Hᶜ ∩ Kᶜ ∩ ⋃ (Z ∈ mathcalZ) (_ : (H ∩ Z).Nonempty ∨ (K ∩ Z).Nonempty), Z := by
  ext ω
  simp only [mem_zCompl, Set.mem_union, not_or, Set.union_inter_distrib_right,
    Set.union_nonempty, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, exists_prop]

/-- Indexed-family form of `zCompl_union`. -/
theorem zCompl_range_union {ι : Type*} (Z : ι → Set Ω) (H K : Set Ω) :
    zCompl (Set.range Z) (H ∪ K) =
      Hᶜ ∩ Kᶜ ∩ ⋃ (i : ι) (_ : (H ∩ Z i).Nonempty ∨ (K ∩ Z i).Nonempty), Z i := by
  rw [zCompl_union]; ext ω; simp

/-- Formula for `zCompl mathcalZ H ∩ zCompl mathcalZ K` under pairwise disjointness of
`mathcalZ`. -/
theorem zCompl_inter_zCompl {mathcalZ : Set (Set Ω)} (hdisj : mathcalZ.PairwiseDisjoint id)
    (H K : Set Ω) :
    zCompl mathcalZ H ∩ zCompl mathcalZ K =
      Hᶜ ∩ Kᶜ ∩ ⋃ (Z ∈ mathcalZ) (_ : (H ∩ Z).Nonempty ∧ (K ∩ Z).Nonempty), Z := by
  ext ω
  simp only [Set.mem_inter_iff, mem_zCompl, Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨hωH, Z₁, hZ₁, hneH, hωZ₁⟩, ⟨hωK, Z₂, hZ₂, hneK, hωZ₂⟩⟩
    have hEq : Z₁ = Z₂ := hdisj.elim_set hZ₁ hZ₂ ω hωZ₁ hωZ₂
    subst hEq
    exact ⟨⟨hωH, hωK⟩, Z₁, hZ₁, ⟨hneH, hneK⟩, hωZ₁⟩
  · exact fun ⟨⟨hωH, hωK⟩, Z, hZ, ⟨hneH, hneK⟩, hωZ⟩ ↦
      ⟨⟨hωH, Z, hZ, hneH, hωZ⟩, ⟨hωK, Z, hZ, hneK, hωZ⟩⟩

/-- Indexed-partition form of `zCompl_inter_zCompl`. -/
theorem zCompl_range_inter_zCompl_range {ι : Type*} {Z : ι → Set Ω} (hZ : IndexedPartition Z)
    (H K : Set Ω) :
    zCompl (Set.range Z) H ∩ zCompl (Set.range Z) K =
      Hᶜ ∩ Kᶜ ∩ ⋃ (i : ι) (_ : (H ∩ Z i).Nonempty ∧ (K ∩ Z i).Nonempty), Z i := by
  rw [zCompl_inter_zCompl (isPartition_range_of_indexedPartition hZ).pairwiseDisjoint]
  ext ω; simp

/-- Formula for the $\mathcal{Z}$-complement of an intersection `H ∩ K`. -/
theorem zCompl_inter (mathcalZ : Set (Set Ω)) (H K : Set Ω) :
    zCompl mathcalZ (H ∩ K) =
      ⋃ (Z ∈ mathcalZ) (_ : (H ∩ K ∩ Z).Nonempty), (Hᶜ ∪ Kᶜ) ∩ Z := by
  ext ω; simp only [zCompl_def, Set.compl_inter]

/-- Indexed-family form of `zCompl_inter`. -/
theorem zCompl_range_inter {ι : Type*} (Z : ι → Set Ω) (H K : Set Ω) :
    zCompl (Set.range Z) (H ∩ K) =
      ⋃ (i : ι) (_ : (H ∩ K ∩ Z i).Nonempty), (Hᶜ ∪ Kᶜ) ∩ Z i := by
  rw [zCompl_inter]; ext ω; simp

/-- Decomposition of `zCompl mathcalZ H ∪ zCompl mathcalZ K` into blocks meeting exclusively `H`,
blocks meeting exclusively `K`, and blocks meeting both `H` and `K`. -/
theorem zCompl_union_zCompl (mathcalZ : Set (Set Ω)) (H K : Set Ω) :
    zCompl mathcalZ H ∪ zCompl mathcalZ K =
      ((⋃ (Z ∈ mathcalZ) (_ : (H ∩ Z).Nonempty ∧ K ∩ Z = ∅), Hᶜ ∩ Z) ∪
          (⋃ (Z ∈ mathcalZ) (_ : (K ∩ Z).Nonempty ∧ H ∩ Z = ∅), Kᶜ ∩ Z)) ∪
        ⋃ (Z ∈ mathcalZ) (_ : (H ∩ Z).Nonempty ∧ (K ∩ Z).Nonempty), (Hᶜ ∪ Kᶜ) ∩ Z := by
  ext ω
  simp only [Set.mem_union, mem_zCompl, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff,
    exists_prop]
  constructor
  · rintro (⟨hωH, Z, hZ, hneH, hωZ⟩ | ⟨hωK, Z, hZ, hneK, hωZ⟩)
    · by_cases hKZ : (K ∩ Z).Nonempty
      · exact Or.inr ⟨Z, hZ, ⟨hneH, hKZ⟩, Or.inl hωH, hωZ⟩
      · exact Or.inl (Or.inl ⟨Z, hZ, ⟨hneH, Set.not_nonempty_iff_eq_empty.mp hKZ⟩, hωH, hωZ⟩)
    · by_cases hHZ : (H ∩ Z).Nonempty
      · exact Or.inr ⟨Z, hZ, ⟨hHZ, hneK⟩, Or.inr hωK, hωZ⟩
      · exact Or.inl (Or.inr ⟨Z, hZ, ⟨hneK, Set.not_nonempty_iff_eq_empty.mp hHZ⟩, hωK, hωZ⟩)
  · rintro ((⟨Z, hZ, ⟨hneH, _⟩, hωH, hωZ⟩ | ⟨Z, hZ, ⟨hneK, _⟩, hωK, hωZ⟩) |
        ⟨Z, hZ, ⟨hneH, hneK⟩, hωHK, hωZ⟩)
    · exact Or.inl ⟨hωH, Z, hZ, hneH, hωZ⟩
    · exact Or.inr ⟨hωK, Z, hZ, hneK, hωZ⟩
    · exact hωHK.elim (fun hωH ↦ Or.inl ⟨hωH, Z, hZ, hneH, hωZ⟩)
        (fun hωK ↦ Or.inr ⟨hωK, Z, hZ, hneK, hωZ⟩)

/-- Indexed-family form of `zCompl_union_zCompl`. -/
theorem zCompl_range_union_zCompl_range {ι : Type*} (Z : ι → Set Ω) (H K : Set Ω) :
    zCompl (Set.range Z) H ∪ zCompl (Set.range Z) K =
      ((⋃ (i : ι) (_ : (H ∩ Z i).Nonempty ∧ K ∩ Z i = ∅), Hᶜ ∩ Z i) ∪
          (⋃ (i : ι) (_ : (K ∩ Z i).Nonempty ∧ H ∩ Z i = ∅), Kᶜ ∩ Z i)) ∪
        ⋃ (i : ι) (_ : (H ∩ Z i).Nonempty ∧ (K ∩ Z i).Nonempty), (Hᶜ ∪ Kᶜ) ∩ Z i := by
  rw [zCompl_union_zCompl]; ext ω; simp

/-- One-sided De Morgan inclusion `zCompl H ∩ zCompl K ⊆ zCompl (H ∪ K)` for pairwise disjoint
families `mathcalZ`. -/
theorem zCompl_inter_zCompl_subset_zCompl_union {mathcalZ : Set (Set Ω)}
    (hdisj : mathcalZ.PairwiseDisjoint id) (H K : Set Ω) :
    zCompl mathcalZ H ∩ zCompl mathcalZ K ⊆ zCompl mathcalZ (H ∪ K) := by
  rw [zCompl_inter_zCompl hdisj, zCompl_union]
  refine Set.inter_subset_inter_right _ fun ω hω ↦ ?_
  simp only [Set.mem_iUnion, exists_prop] at hω ⊢
  rcases hω with ⟨Z, hZ, ⟨hneH, _⟩, hωZ⟩
  exact ⟨Z, hZ, Or.inl hneH, hωZ⟩

/-- One-sided De Morgan inclusion `zCompl (H ∩ K) ⊆ zCompl H ∪ zCompl K`. -/
theorem zCompl_inter_subset_zCompl_union_zCompl (mathcalZ : Set (Set Ω)) (H K : Set Ω) :
    zCompl mathcalZ (H ∩ K) ⊆ zCompl mathcalZ H ∪ zCompl mathcalZ K := by
  rw [zCompl_inter, zCompl_union_zCompl]
  intro ω hω
  simp only [Set.mem_iUnion, exists_prop] at hω
  rcases hω with ⟨Z, hZ, ⟨x, ⟨hxH, hxK⟩, hxZ⟩, hω⟩
  refine Or.inr (Set.mem_iUnion.mpr ⟨Z, Set.mem_iUnion.mpr ⟨hZ, Set.mem_iUnion.mpr ⟨?_, hω⟩⟩⟩)
  exact ⟨⟨x, hxH, hxZ⟩, ⟨x, hxK, hxZ⟩⟩

/-- Indexed-partition form of `zCompl_inter_zCompl_subset_zCompl_union`. -/
theorem zCompl_range_inter_zCompl_range_subset_zCompl_range_union {ι : Type*} {Z : ι → Set Ω}
    (hZ : IndexedPartition Z) (H K : Set Ω) :
    zCompl (Set.range Z) H ∩ zCompl (Set.range Z) K ⊆ zCompl (Set.range Z) (H ∪ K) :=
  zCompl_inter_zCompl_subset_zCompl_union
    (isPartition_range_of_indexedPartition hZ).pairwiseDisjoint H K

/-- For an indexed partition `Z : Fin (M + 1) → Set Ω`, the uncertain set of `H` is empty if and
only if `H` intersects all `M + 1` blocks of `Z`. -/
theorem uncertainSet_zCompl_range_eq_empty_iff {M : ℕ} {Z : Fin (M + 1) → Set Ω}
    (hZ : IndexedPartition Z) (H : Set Ω) :
    uncertainSet (zCompl (Set.range Z)) H = ∅ ↔
      Set.ncard {n : Fin (M + 1) | (H ∩ Z n).Nonempty} = M + 1 := by
  rw [uncertainSet_zCompl_range_eq_biUnion_disjoint hZ]
  have huniv_ncard : (Set.univ : Set (Fin (M + 1))).ncard = M + 1 := by simp
  constructor
  · intro hemp
    have hEqUniv : {n : Fin (M + 1) | (H ∩ Z n).Nonempty} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_contra hnot
      have hdisj : H ∩ Z n = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
      have hmem : hZ.some n ∈ (⋃ (i : Fin (M + 1)) (_ : H ∩ Z i = ∅), Z i) :=
        Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hdisj, hZ.some_mem n⟩⟩
      exact Set.notMem_empty _ (hemp ▸ hmem)
    rw [hEqUniv, huniv_ncard]
  · intro hcard
    have hEqUniv : {n : Fin (M + 1) | (H ∩ Z n).Nonempty} = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [huniv_ncard, hcard])
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n hdisj
    have hne : (H ∩ Z n).Nonempty := by
      change n ∈ {k : Fin (M + 1) | (H ∩ Z k).Nonempty}
      rw [hEqUniv]; trivial
    exact False.elim (hne.ne_empty hdisj)

/-- For an indexed partition `Z : Fin (M + 1) → Set Ω`, the blocks meeting `H` cover `Ω` if and
only if `{n | (H ∩ Z n).Nonempty}` has cardinality `M + 1`. -/
theorem biUnion_inter_nonempty_eq_univ_iff_ncard_eq {M : ℕ} {Z : Fin (M + 1) → Set Ω}
    (hZ : IndexedPartition Z) (H : Set Ω) :
    (⋃ (n : Fin (M + 1)) (_ : (H ∩ Z n).Nonempty), Z n) = Set.univ ↔
      Set.ncard {n : Fin (M + 1) | (H ∩ Z n).Nonempty} = M + 1 := by
  rw [← uncertainSet_zCompl_range_eq_empty_iff hZ, uncertainSet_zCompl_range_eq_biUnion_disjoint hZ]
  constructor
  · intro hcov
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n hdisj hωn
    have hωcov : ω ∈ ⋃ (k : Fin (M + 1)) (_ : (H ∩ Z k).Nonempty), Z k := hcov ▸ Set.mem_univ ω
    simp only [Set.mem_iUnion, exists_prop] at hωcov
    rcases hωcov with ⟨k, hnek, hωk⟩
    exact hnek.ne_empty (hZ.eq_of_mem hωn hωk ▸ hdisj)
  · intro hemp
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    refine ⟨hZ.index ω, ?_, hZ.mem_index ω⟩
    by_contra hnot
    have hdisj : H ∩ Z (hZ.index ω) = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
    have hmem : ω ∈ ⋃ (k : Fin (M + 1)) (_ : H ∩ Z k = ∅), Z k :=
      Set.mem_iUnion.mpr ⟨hZ.index ω, Set.mem_iUnion.mpr ⟨hdisj, hZ.mem_index ω⟩⟩
    exact Set.notMem_empty _ (hemp ▸ hmem)

/-- If `p'` refines `p` (`p' ≤ p`), then `zCompl p'.toSet H ⊆ zCompl p.toSet H` for every `H`. -/
theorem zCompl_mono_of_le {p' p : Setoid.Partitions Ω} (hp : p' ≤ p) (H : Set Ω) :
    zCompl p'.toSet H ⊆ zCompl p.toSet H := by
  intro ω hω
  rcases mem_zCompl.mp hω with ⟨hωH, Z', hZ', ⟨x, hxH, hxZ'⟩, hωZ'⟩
  obtain ⟨Z, ⟨hZ, hωZ⟩, _⟩ := p.isPartition.2 ω
  have hrel' : Setoid.mkClasses p'.toSet p'.isPartition.2 ω x := fun s hs hωs ↦
    Setoid.eq_of_mem_eqv_class p'.isPartition.2 hs hωs hZ' hωZ' ▸ hxZ'
  exact mem_zCompl.mpr ⟨hωH, Z, hZ, ⟨x, hxH, hp hrel' Z hZ hωZ⟩, hωZ⟩

/-- Refining a partition (`p' ≤ p`) enlarges the uncertain set of every event `H`. -/
theorem uncertainSet_zCompl_anti_of_le {p' p : Setoid.Partitions Ω} (hp : p' ≤ p) (H : Set Ω) :
    uncertainSet (zCompl p.toSet) H ⊆ uncertainSet (zCompl p'.toSet) H := fun _ hω ↦
  mem_uncertainSet.mpr ⟨(mem_uncertainSet.mp hω).1,
    fun hω' ↦ (mem_uncertainSet.mp hω).2 (zCompl_mono_of_le hp H hω')⟩

/-- On `{Set.univ}`, `zCompl {Set.univ} H = Hᶜ` for every nonempty event `H`. -/
theorem zCompl_singleton_univ_of_nonempty {H : Set Ω} (hH : H.Nonempty) :
    zCompl {Set.univ} H = Hᶜ := by ext ω; simp [hH]

/-- On `{Set.univ}`, every nonempty event has empty uncertain set. -/
theorem uncertainSet_zCompl_singleton_univ_of_nonempty {H : Set Ω} (hH : H.Nonempty) :
    uncertainSet (zCompl {Set.univ}) H = ∅ := by
  simp [uncertainSet_def, zCompl_singleton_univ_of_nonempty hH]

end PropositionIdentities

/-! ### 6. Four-state umbrella sample space -/

section UmbrellaExample

/-- The four-element sample space `Bool × Bool` modeling pairs of binary indicators `(i, j)`. -/
abbrev UmbrellaSpace : Type := Bool × Bool

/-- Block `Z₀ = {(false, true), (true, false)}` of discordant binary outcomes. -/
def umbrellaZ0 : Set UmbrellaSpace := {(false, true), (true, false)}

theorem umbrellaZ0_def :
    umbrellaZ0 = ({(false, true), (true, false)} : Set UmbrellaSpace) := by rfl

/-- Block `Z₁ = {(true, true), (false, false)}` of concordant binary outcomes. -/
def umbrellaZ1 : Set UmbrellaSpace := {(true, true), (false, false)}

theorem umbrellaZ1_def :
    umbrellaZ1 = ({(true, true), (false, false)} : Set UmbrellaSpace) := by rfl

/-- Two-block indexed family `![umbrellaZ0, umbrellaZ1]` on `UmbrellaSpace`. -/
def umbrellaBlock : Fin 2 → Set UmbrellaSpace := ![umbrellaZ0, umbrellaZ1]

theorem umbrellaBlock_def : umbrellaBlock = ![umbrellaZ0, umbrellaZ1] := by rfl

@[simp]
theorem umbrellaBlock_zero : umbrellaBlock 0 = umbrellaZ0 := by rfl

@[simp]
theorem umbrellaBlock_one : umbrellaBlock 1 = umbrellaZ1 := by rfl

/-- The two-block partition `{umbrellaZ0, umbrellaZ1}` of `UmbrellaSpace`. -/
def umbrellaPartition : Set (Set UmbrellaSpace) := Set.range umbrellaBlock

theorem umbrellaPartition_def : umbrellaPartition = Set.range umbrellaBlock := by rfl

/-- `umbrellaBlock` forms an indexed partition of `UmbrellaSpace`. -/
def umbrellaBlockIndexedPartition : IndexedPartition umbrellaBlock where
  eq_of_mem {x i j} hxi hxj := by
    rcases x with ⟨b₁, b₂⟩
    fin_cases i <;> fin_cases j <;> cases b₁ <;> cases b₂ <;>
      simp [umbrellaBlock_def, umbrellaZ0_def, umbrellaZ1_def] at hxi hxj ⊢
  some := ![(false, true), (true, true)]
  some_mem i := by fin_cases i <;> simp [umbrellaBlock_def, umbrellaZ0_def, umbrellaZ1_def]
  index x := if x.1 == x.2 then 1 else 0
  mem_index x := by
    rcases x with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [umbrellaBlock_def, umbrellaZ0_def, umbrellaZ1_def]

/-- `umbrellaPartition` is a partition of `UmbrellaSpace`. -/
theorem umbrellaPartition_isPartition : Setoid.IsPartition umbrellaPartition :=
  umbrellaPartition_def ▸ isPartition_range_of_indexedPartition umbrellaBlockIndexedPartition

/-- In `UmbrellaSpace`, `uncertainSet (zCompl umbrellaPartition) {(false, true)} = umbrellaZ1`. -/
theorem uncertainSet_umbrella_false_true :
    uncertainSet (zCompl umbrellaPartition) {(false, true)} = umbrellaZ1 := by
  have h := uncertainSet_zCompl_range_eq_compl_of_subset umbrellaBlockIndexedPartition
    (n := 0) (H := {(false, true)}) (by simp [umbrellaZ0_def]) (Set.singleton_nonempty _)
  rw [umbrellaPartition_def, h, umbrellaBlock_zero]
  ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [umbrellaZ0_def, umbrellaZ1_def]

/-- In `UmbrellaSpace`, `zCompl umbrellaPartition {(true, false)} = {(false, true)}`. -/
theorem zCompl_umbrella_true_false :
    zCompl umbrellaPartition {(true, false)} = {(false, true)} := by
  have h := zCompl_range_eq_inter_compl_of_subset umbrellaBlockIndexedPartition
    (n := 0) (H := {(true, false)}) (by simp [umbrellaZ0_def]) (Set.singleton_nonempty _)
  rw [umbrellaPartition_def, h, umbrellaBlock_zero]
  ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [umbrellaZ0_def]

/-- The two-element event `{(false, true), (true, true)}` meeting both blocks has empty uncertain
set. -/
theorem uncertainSet_umbrella_pair_tt :
    uncertainSet (zCompl umbrellaPartition) {(false, true), (true, true)} = ∅ := by
  rw [umbrellaPartition_def,
    uncertainSet_zCompl_range_eq_biUnion_disjoint umbrellaBlockIndexedPartition]
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro i hdisj _
  fin_cases i
  · exact Set.notMem_empty (false, true) (hdisj ▸ ⟨by simp, by simp [umbrellaZ0_def]⟩)
  · exact Set.notMem_empty (true, true) (hdisj ▸ ⟨by simp, by simp [umbrellaZ1_def]⟩)

/-- The two-element event `{(false, true), (false, false)}` meeting both blocks has empty
uncertain set. -/
theorem uncertainSet_umbrella_pair_ff :
    uncertainSet (zCompl umbrellaPartition) {(false, true), (false, false)} = ∅ := by
  rw [umbrellaPartition_def,
    uncertainSet_zCompl_range_eq_biUnion_disjoint umbrellaBlockIndexedPartition]
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro i hdisj _
  fin_cases i
  · exact Set.notMem_empty (false, true) (hdisj ▸ ⟨by simp, by simp [umbrellaZ0_def]⟩)
  · exact Set.notMem_empty (false, false) (hdisj ▸ ⟨by simp, by simp [umbrellaZ1_def]⟩)

/-- Witness on `umbrellaPartition` showing strict inclusion `zCompl H ∩ zCompl K ⊂ zCompl (H ∪ K)`,
refuting the first De Morgan identity. -/
theorem umbrella_zCompl_inter_zCompl_ssubset_zCompl_union :
    zCompl umbrellaPartition {(false, true)} ∩ zCompl umbrellaPartition {(true, true)} ⊂
      zCompl umbrellaPartition ({(false, true)} ∪ {(true, true)}) := by
  refine ⟨zCompl_inter_zCompl_subset_zCompl_union
    umbrellaPartition_isPartition.pairwiseDisjoint _ _, fun hsub ↦ ?_⟩
  have hmem : (true, false) ∈ zCompl umbrellaPartition ({(false, true)} ∪ {(true, true)}) :=
    mem_zCompl.mpr ⟨by simp, umbrellaZ0, umbrellaPartition_def ▸ ⟨0, rfl⟩,
      ⟨(false, true), by simp, by simp [umbrellaZ0_def]⟩, by simp [umbrellaZ0_def]⟩
  have hmem' := (hsub hmem).2
  rw [mem_zCompl, umbrellaPartition_def] at hmem'
  rcases hmem' with ⟨-, _, ⟨i, rfl⟩, ⟨x, hx, hxi⟩, htf⟩
  rw [Set.mem_singleton_iff] at hx; subst hx
  fin_cases i <;> simp [umbrellaZ0_def, umbrellaZ1_def] at hxi htf

/-- Witness on `umbrellaPartition` showing strict inclusion `zCompl (H ∩ K) ⊂ zCompl H ∪ zCompl K`,
refuting the second De Morgan identity. -/
theorem umbrella_zCompl_inter_ssubset_zCompl_union_zCompl :
    zCompl umbrellaPartition ({(false, true)} ∩ {(true, true)}) ⊂
      zCompl umbrellaPartition {(false, true)} ∪ zCompl umbrellaPartition {(true, true)} := by
  refine ⟨zCompl_inter_subset_zCompl_union_zCompl _ _ _, fun hsub ↦ ?_⟩
  have hmem :
      (true, false) ∈
        zCompl umbrellaPartition {(false, true)} ∪ zCompl umbrellaPartition {(true, true)} :=
    Or.inl (mem_zCompl.mpr ⟨by simp, umbrellaZ0, umbrellaPartition_def ▸ ⟨0, rfl⟩,
      ⟨(false, true), by simp [umbrellaZ0_def]⟩, by simp [umbrellaZ0_def]⟩)
  have hmem' := hsub hmem
  have hinter : ({(false, true)} ∩ {(true, true)} : Set UmbrellaSpace) = ∅ := by ext x; simp
  rw [hinter, zCompl_empty] at hmem'
  exact Set.notMem_empty _ hmem'

end UmbrellaExample

/-! ### 7. Modified relation and operations -/

section ModifiedOperations

variable {Ω : Type*}

/-- The modified inclusion relation `H ⊆_{ψ_Z} K`, defined by
`zCompl mathcalZ K ⊆ zCompl mathcalZ H`. -/
def zSubset (mathcalZ : Set (Set Ω)) (H K : Set Ω) : Prop :=
  zCompl mathcalZ K ⊆ zCompl mathcalZ H

theorem zSubset_def (mathcalZ : Set (Set Ω)) (H K : Set Ω) :
    zSubset mathcalZ H K = (zCompl mathcalZ K ⊆ zCompl mathcalZ H) := by rfl

@[simp, grind =]
theorem zSubset_iff {mathcalZ : Set (Set Ω)} {H K : Set Ω} :
    zSubset mathcalZ H K ↔ zCompl mathcalZ K ⊆ zCompl mathcalZ H := by rfl

/-- The modified union `H ∪_{ψ_Z} K := (zCompl mathcalZ (H ∪ K))ᶜ`. -/
def zUnion (mathcalZ : Set (Set Ω)) (H K : Set Ω) : Set Ω := (zCompl mathcalZ (H ∪ K))ᶜ

theorem zUnion_def (mathcalZ : Set (Set Ω)) (H K : Set Ω) :
    zUnion mathcalZ H K = (zCompl mathcalZ (H ∪ K))ᶜ := by rfl

@[simp, grind =]
theorem mem_zUnion {mathcalZ : Set (Set Ω)} {H K : Set Ω} {ω : Ω} :
    ω ∈ zUnion mathcalZ H K ↔ ω ∉ zCompl mathcalZ (H ∪ K) := by rfl

/-- Commutativity of `zUnion`. -/
theorem zUnion_comm (mathcalZ : Set (Set Ω)) (H K : Set Ω) :
    zUnion mathcalZ H K = zUnion mathcalZ K H := by
  rw [zUnion_def, zUnion_def, Set.union_comm]

/-- The modified intersection `H ∩_{ψ_Z} K`, coinciding with `H ∩ K`. -/
def zInter (H K : Set Ω) : Set Ω := H ∩ K

theorem zInter_def (H K : Set Ω) : zInter H K = H ∩ K := by rfl

@[simp, grind =]
theorem zInter_eq_inter (H K : Set Ω) : zInter H K = H ∩ K := by rfl

/-- Associativity of `zInter`. -/
theorem zInter_assoc (H K L : Set Ω) : zInter (zInter H K) L = zInter H (zInter K L) := by
  simp [Set.inter_assoc]

/-- Reflexivity of `zSubset`. -/
theorem zSubset_refl (mathcalZ : Set (Set Ω)) (H : Set Ω) : zSubset mathcalZ H H :=
  zSubset_iff.mpr subset_rfl

/-- Transitivity of `zSubset`. -/
theorem zSubset_trans {mathcalZ : Set (Set Ω)} {H K L : Set Ω}
    (hHK : zSubset mathcalZ H K) (hKL : zSubset mathcalZ K L) : zSubset mathcalZ H L :=
  zSubset_iff.mpr ((zSubset_iff.mp hKL).trans (zSubset_iff.mp hHK))

/-- Mutual `zSubset` holds if and only if the two events have equal $\mathcal{Z}$-complements. -/
theorem zSubset_antisymm_iff_zCompl_eq {mathcalZ : Set (Set Ω)} {H K : Set Ω} :
    zSubset mathcalZ H K ∧ zSubset mathcalZ K H ↔ zCompl mathcalZ H = zCompl mathcalZ K := by
  simp only [zSubset_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ Set.Subset.antisymm h₂ h₁, fun h ↦ ⟨h.symm.subset, h.subset⟩⟩

/-- `Set.univ` is a maximum element with respect to `zSubset`. -/
theorem zSubset_univ (mathcalZ : Set (Set Ω)) (H : Set Ω) : zSubset mathcalZ H Set.univ := by
  simp

/-- Whenever `(zCompl mathcalZ H).Nonempty`, `∅` does not precede `H` under `zSubset`. -/
theorem not_zSubset_empty_of_nonempty {mathcalZ : Set (Set Ω)} {H : Set Ω}
    (hH : (zCompl mathcalZ H).Nonempty) : ¬ zSubset mathcalZ ∅ H := by
  rw [zSubset_iff, zCompl_empty, Set.subset_empty_iff]
  exact hH.ne_empty

/-- On `umbrellaPartition`, standard inclusion `H ⊆ K` does not imply `zSubset`. -/
theorem umbrella_subset_not_imp_zSubset :
    umbrellaZ0 ⊆ umbrellaZ0 ∪ {(true, true)} ∧
      ¬ zSubset umbrellaPartition umbrellaZ0 (umbrellaZ0 ∪ {(true, true)}) := by
  refine ⟨Set.subset_union_left, ?_⟩
  rw [zSubset_iff, umbrellaPartition_def]
  exact not_zCompl_subset_of_ssubset (M := 1) umbrellaBlockIndexedPartition le_rfl
    (Set.singleton_nonempty _) ⟨by simp [umbrellaZ1_def], fun h ↦
      absurd (h (by simp [umbrellaZ1_def] : (false, false) ∈ umbrellaZ1)) (by simp)⟩

/-- On `umbrellaPartition`, `zSubset` does not imply standard inclusion `H ⊆ K`. -/
theorem umbrella_zSubset_not_imp_subset :
    zSubset umbrellaPartition umbrellaZ1 umbrellaZ0 ∧ ¬ (umbrellaZ1 ⊆ umbrellaZ0) := by
  refine ⟨?_, fun hsub ↦ ?_⟩
  · rw [zSubset_iff, umbrellaPartition_def, ← umbrellaBlock_zero, ← umbrellaBlock_one,
      zCompl_range_apply umbrellaBlockIndexedPartition 0,
      zCompl_range_apply umbrellaBlockIndexedPartition 1]
  · have htt : (true, true) ∈ umbrellaZ0 := hsub (by simp [umbrellaZ1_def])
    simp [umbrellaZ0_def] at htt

/-- When `mathcalZ` partitions `Ω`, `H ∪_{ψ_Z} ψ_Z(H) = Set.univ`. -/
theorem zUnion_zCompl_self {mathcalZ : Set (Set Ω)} (hpart : Setoid.IsPartition mathcalZ)
    (H : Set Ω) : zUnion mathcalZ H (zCompl mathcalZ H) = Set.univ := by
  rw [zUnion_def, ← Set.compl_empty, compl_inj_iff]
  have hUnion : H ∪ zCompl mathcalZ H = ⋃₀ {Z ∈ mathcalZ | (H ∩ Z).Nonempty} := by
    ext ω
    simp only [Set.mem_union, mem_zCompl, Set.mem_sUnion, Set.mem_ofPred_eq]
    constructor
    · rintro (hωH | ⟨_, Z, hZ, hne, hωZ⟩)
      · obtain ⟨Z, ⟨hZ, hωZ⟩, _⟩ := hpart.2 ω
        exact ⟨Z, ⟨hZ, ⟨ω, hωH, hωZ⟩⟩, hωZ⟩
      · exact ⟨Z, ⟨hZ, hne⟩, hωZ⟩
    · rintro ⟨Z, ⟨hZ, hne⟩, hωZ⟩
      by_cases hωH : ω ∈ H
      · exact Or.inl hωH
      · exact Or.inr ⟨hωH, Z, hZ, hne, hωZ⟩
  rw [hUnion]
  exact zCompl_sUnion_of_subset hpart.pairwiseDisjoint (Set.sep_subset _ _)

/-- For any family `mathcalZ`, `H ∩_{ψ_Z} ψ_Z(H) = ∅`. -/
theorem zInter_zCompl_self (mathcalZ : Set (Set Ω)) (H : Set Ω) :
    zInter H (zCompl mathcalZ H) = ∅ :=
  zInter_eq_inter H (zCompl mathcalZ H) ▸
    Set.disjoint_iff_inter_eq_empty.mp
      (Set.disjoint_left.mpr fun _ hH hψ ↦ (mem_zCompl.mp hψ).1 hH)

/-- When `mathcalZ` partitions `Ω`, `ψ_Z(ψ_Z(H)) ∩_{ψ_Z} Hᶜ = ∅`. -/
theorem zInter_zCompl_zCompl_compl {mathcalZ : Set (Set Ω)} (hpart : Setoid.IsPartition mathcalZ)
    (H : Set Ω) : zInter (zCompl mathcalZ (zCompl mathcalZ H)) Hᶜ = ∅ := by
  ext ω
  simp only [zInter_eq_inter, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
    iff_false, not_and, not_not]
  exact fun hω ↦ zCompl_zCompl_subset_of_pairwiseDisjoint hpart.pairwiseDisjoint H hω

/-- Identity `H ∪_{ψ_Z} H = H ∪ uncertainSet (zCompl mathcalZ) H`. -/
theorem zUnion_self (mathcalZ : Set (Set Ω)) (H : Set Ω) :
    zUnion mathcalZ H H = H ∪ uncertainSet (zCompl mathcalZ) H := by
  rw [zUnion_def, Set.union_self, compl_zCompl_eq_union_uncertainSet]

/-- Identity `H ∪_{ψ_Z} ∅ = H ∪ uncertainSet (zCompl mathcalZ) H`. -/
theorem zUnion_empty_right (mathcalZ : Set (Set Ω)) (H : Set Ω) :
    zUnion mathcalZ H ∅ = H ∪ uncertainSet (zCompl mathcalZ) H := by
  rw [zUnion_def, Set.union_empty, compl_zCompl_eq_union_uncertainSet]

/-- Failure of distributivity of `zInter` over `zUnion` whenever `uncertainSet (zCompl mathcalZ) H`
is nonempty under a partition `mathcalZ`. -/
theorem zInter_zUnion_zCompl_ne {mathcalZ : Set (Set Ω)} (hpart : Setoid.IsPartition mathcalZ)
    {H : Set Ω} (hunc : (uncertainSet (zCompl mathcalZ) H).Nonempty) :
    zInter H (zUnion mathcalZ H (zCompl mathcalZ H)) ≠
      zUnion mathcalZ (zInter H H) (zInter H (zCompl mathcalZ H)) := by
  rw [zUnion_zCompl_self hpart H, zInter_eq_inter, Set.inter_univ, zInter_eq_inter, Set.inter_self,
    zInter_zCompl_self, zUnion_empty_right]
  intro hEq
  rcases hunc with ⟨ω, hω⟩
  have hωH : ω ∈ H := by
    have hmem : ω ∈ H ∪ uncertainSet (zCompl mathcalZ) H := Or.inr hω
    rwa [← hEq] at hmem
  exact (mem_uncertainSet.mp hω).1 hωH

/-- Concrete non-distributivity witness on `umbrellaPartition` with `H = {(false, true)}`. -/
theorem umbrella_zInter_zUnion_not_distrib :
    zInter ({(false, true)} : Set UmbrellaSpace)
        (zUnion umbrellaPartition {(false, true)} (zCompl umbrellaPartition {(false, true)})) ≠
      zUnion umbrellaPartition
        (zInter ({(false, true)} : Set UmbrellaSpace) {(false, true)})
        (zInter {(false, true)} (zCompl umbrellaPartition {(false, true)})) := by
  refine zInter_zUnion_zCompl_ne umbrellaPartition_isPartition ?_
  rw [uncertainSet_umbrella_false_true]
  exact ⟨(true, true), by simp [umbrellaZ1_def]⟩

/-- Counterexample to antisymmetry of `zSubset` on `umbrellaPartition`. -/
theorem zSubset_umbrella_not_antisymm :
    zSubset umbrellaPartition ∅ Set.univ ∧ zSubset umbrellaPartition Set.univ ∅ ∧
      (∅ : Set UmbrellaSpace) ≠ Set.univ :=
  ⟨by simp, by simp, fun hEq ↦ Set.notMem_empty (false, false) (hEq ▸ Set.mem_univ _)⟩

/-- On `{Set.univ}`, `zUnion {Set.univ}` is associative on all nonempty events. -/
theorem zUnion_singleton_univ_assoc_of_nonempty {H K L : Set Ω} (hH : H.Nonempty)
    (hL : L.Nonempty) :
    zUnion {Set.univ} (zUnion {Set.univ} H K) L =
      zUnion {Set.univ} H (zUnion {Set.univ} K L) := by
  have hHK : (H ∪ K).Nonempty := hH.mono Set.subset_union_left
  have hKL : (K ∪ L).Nonempty := hL.mono Set.subset_union_right
  have h1 : zUnion {Set.univ} H K = H ∪ K := by
    rw [zUnion_def, zCompl_singleton_univ_of_nonempty hHK, compl_compl]
  have h2 : zUnion {Set.univ} K L = K ∪ L := by
    rw [zUnion_def, zCompl_singleton_univ_of_nonempty hKL, compl_compl]
  rw [h1, h2, zUnion_def, zCompl_singleton_univ_of_nonempty (hHK.mono Set.subset_union_left),
    compl_compl, zUnion_def, zCompl_singleton_univ_of_nonempty (hH.mono Set.subset_union_left),
    compl_compl, Set.union_assoc]

/-- Counterexample to associativity of `zUnion` on `umbrellaPartition` with
`H = {(false, true)}`, `K = {(true, false)}`, and `L = {(true, true)}`. -/
theorem zUnion_umbrella_not_assoc :
    zUnion umbrellaPartition
        (zUnion umbrellaPartition {(false, true)} {(true, false)}) {(true, true)} ≠
      zUnion umbrellaPartition
        {(false, true)} (zUnion umbrellaPartition {(true, false)} {(true, true)}) := by
  intro hEq
  have hZ0Eq : ({(false, true)} ∪ {(true, false)} : Set UmbrellaSpace) = umbrellaZ0 := by
    ext x; simp [umbrellaZ0_def, or_comm]
  have hLHS :
      zUnion umbrellaPartition
          (zUnion umbrellaPartition {(false, true)} {(true, false)}) {(true, true)} =
        Set.univ := by
    rw [zUnion_def umbrellaPartition {(false, true)} {(true, false)}, hZ0Eq, umbrellaPartition_def,
      ← umbrellaBlock_zero, zCompl_range_apply umbrellaBlockIndexedPartition 0, Set.compl_empty,
      zUnion_def, Set.univ_union, zCompl_univ, Set.compl_empty]
  have hffLHS :
      (false, false) ∈
        zUnion umbrellaPartition
          (zUnion umbrellaPartition {(false, true)} {(true, false)}) {(true, true)} :=
    hLHS ▸ Set.mem_univ _
  have hffInner : (false, false) ∉ zUnion umbrellaPartition {(true, false)} {(true, true)} := by
    rw [mem_zUnion, not_not, mem_zCompl]
    exact ⟨by simp, umbrellaZ1, umbrellaPartition_def ▸ ⟨1, rfl⟩,
      ⟨(true, true), by simp, by simp [umbrellaZ1_def]⟩, by simp [umbrellaZ1_def]⟩
  have httInner : (true, true) ∈ zUnion umbrellaPartition {(true, false)} {(true, true)} := by
    rw [mem_zUnion, mem_zCompl]
    exact fun ⟨hnot, _⟩ ↦ hnot (Or.inr rfl)
  have hffRHS :
      (false, false) ∉
        zUnion umbrellaPartition
          {(false, true)} (zUnion umbrellaPartition {(true, false)} {(true, true)}) := by
    rw [mem_zUnion, not_not, mem_zCompl]
    refine ⟨?_, umbrellaZ1, umbrellaPartition_def ▸ ⟨1, rfl⟩,
      ⟨(true, true), Or.inr httInner, by simp [umbrellaZ1_def]⟩, by simp [umbrellaZ1_def]⟩
    rintro (h | h)
    · simp at h
    · exact hffInner h
  exact hffRHS (hEq ▸ hffLHS)

end ModifiedOperations

/-! ### 8. Finite Boolean subalgebras and partitions -/

section FiniteBooleanSubalgebraBridge

variable {Ω : Type*}

/-- The set of atomic events of a Boolean subalgebra `𝒲 : BooleanSubalgebra (Set Ω)`. -/
def atomsOfBooleanSubalgebra (𝒲 : BooleanSubalgebra (Set Ω)) : Set (Set Ω) :=
  {Z : Set Ω | ∃ hZ : Z ∈ 𝒲, IsAtom (⟨Z, hZ⟩ : 𝒲)}

theorem atomsOfBooleanSubalgebra_def (𝒲 : BooleanSubalgebra (Set Ω)) :
    atomsOfBooleanSubalgebra 𝒲 = {Z : Set Ω | ∃ hZ : Z ∈ 𝒲, IsAtom (⟨Z, hZ⟩ : 𝒲)} := by rfl

@[simp, grind =]
theorem mem_atomsOfBooleanSubalgebra {𝒲 : BooleanSubalgebra (Set Ω)} {Z : Set Ω} :
    Z ∈ atomsOfBooleanSubalgebra 𝒲 ↔ ∃ hZ : Z ∈ 𝒲, IsAtom (⟨Z, hZ⟩ : 𝒲) := by rfl

/-- Every atom of `𝒲` belongs to `𝒲`. -/
theorem atomsOfBooleanSubalgebra_subset (𝒲 : BooleanSubalgebra (Set Ω)) :
    atomsOfBooleanSubalgebra 𝒲 ⊆ (𝒲 : Set (Set Ω)) :=
  fun _ hZ ↦ (mem_atomsOfBooleanSubalgebra.mp hZ).1

/-- Every atom of `𝒲` is a nonempty subset of `Ω`. -/
theorem nonempty_of_mem_atomsOfBooleanSubalgebra {𝒲 : BooleanSubalgebra (Set Ω)} {Z : Set Ω}
    (hZ : Z ∈ atomsOfBooleanSubalgebra 𝒲) : Z.Nonempty := by
  rcases mem_atomsOfBooleanSubalgebra.mp hZ with ⟨hZ𝒲, hatom⟩
  exact Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hatom.ne_bot (Subtype.ext hemp)

/-- Distinct atoms of `𝒲` are pairwise disjoint subsets of `Ω`. -/
theorem pairwiseDisjoint_atomsOfBooleanSubalgebra (𝒲 : BooleanSubalgebra (Set Ω)) :
    (atomsOfBooleanSubalgebra 𝒲).PairwiseDisjoint id := by
  intro Z₁ hZ₁ Z₂ hZ₂ hne
  rcases mem_atomsOfBooleanSubalgebra.mp hZ₁ with ⟨h₁, ha₁⟩
  rcases mem_atomsOfBooleanSubalgebra.mp hZ₂ with ⟨h₂, ha₂⟩
  rw [Function.onFun, id_eq, id_eq, Set.disjoint_iff_inter_eq_empty]
  have hle₁ : (⟨Z₁ ∩ Z₂, 𝒲.inf_mem h₁ h₂⟩ : 𝒲) ≤ ⟨Z₁, h₁⟩ := Set.inter_subset_left
  rcases ha₁.le_iff.mp hle₁ with hbot | hEq₁
  · exact congrArg Subtype.val hbot
  · have hval : Z₁ ∩ Z₂ = Z₁ := congrArg Subtype.val hEq₁
    have hZ₁sub : Z₁ ⊆ Z₂ := fun _ hx ↦ by
      rw [← hval] at hx
      exact hx.2
    have hEq₂ : (⟨Z₁, h₁⟩ : 𝒲) = ⟨Z₂, h₂⟩ := (ha₂.le_iff_eq ha₁.ne_bot).mp hZ₁sub
    exact False.elim (hne (congrArg Subtype.val hEq₂))

/-- A finite Boolean subalgebra `𝒲` of `Set Ω` has finitely many atoms. -/
theorem atomsOfBooleanSubalgebra_finite (𝒲 : BooleanSubalgebra (Set Ω)) [Finite 𝒲] :
    (atomsOfBooleanSubalgebra 𝒲).Finite :=
  (Set.toFinite (𝒲 : Set (Set Ω))).subset (atomsOfBooleanSubalgebra_subset 𝒲)

/-- For a finite Boolean subalgebra `𝒲`, any union of atoms of `𝒲` belongs to `𝒲`. -/
theorem sUnion_mem_of_subset_atomsOfBooleanSubalgebra {𝒲 : BooleanSubalgebra (Set Ω)} [Finite 𝒲]
    {S : Set (Set Ω)} (hS : S ⊆ atomsOfBooleanSubalgebra 𝒲) : ⋃₀ S ∈ 𝒲 :=
  𝒲.sSup_mem ((atomsOfBooleanSubalgebra_finite 𝒲).subset hS)
    (hS.trans (atomsOfBooleanSubalgebra_subset 𝒲))

/-- Every event `W` in a finite Boolean subalgebra `𝒲` is the union of the atoms of `𝒲` contained
in `W`. -/
theorem eq_sUnion_atomsOfBooleanSubalgebra {𝒲 : BooleanSubalgebra (Set Ω)} [Finite 𝒲]
    {W : Set Ω} (hW : W ∈ 𝒲) : W = ⋃₀ {Z ∈ atomsOfBooleanSubalgebra 𝒲 | Z ⊆ W} := by
  let T : Set (Set Ω) := {Z ∈ atomsOfBooleanSubalgebra 𝒲 | Z ⊆ W}
  have hTmem : ⋃₀ T ∈ 𝒲 := sUnion_mem_of_subset_atomsOfBooleanSubalgebra (Set.sep_subset _ _)
  refine Set.Subset.antisymm ?_ (Set.sUnion_subset fun _ hZ ↦ hZ.2)
  by_contra hnot
  have hdiff_ne : W \ ⋃₀ T ≠ ∅ := fun hemp ↦
    hnot fun ω hωW ↦ by_contra fun hωT ↦ Set.notMem_empty ω (hemp ▸ ⟨hωW, hωT⟩)
  have hdiff_mem : W \ ⋃₀ T ∈ 𝒲 := 𝒲.sdiff_mem hW hTmem
  have hne_bot : (⟨W \ ⋃₀ T, hdiff_mem⟩ : 𝒲) ≠ ⊥ :=
    fun hbot ↦ hdiff_ne (congrArg Subtype.val hbot)
  obtain ⟨⟨A, hA⟩, hatom, hAle⟩ :=
    (eq_bot_or_exists_atom_le (⟨W \ ⋃₀ T, hdiff_mem⟩ : 𝒲)).resolve_left hne_bot
  have hAsub : A ⊆ W \ ⋃₀ T := hAle
  have hAT : A ∈ T := ⟨mem_atomsOfBooleanSubalgebra.mpr ⟨hA, hatom⟩, hAsub.trans Set.sdiff_subset⟩
  have hAempty : A = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω hωA ↦
      (hAsub hωA).2 (Set.mem_sUnion.mpr ⟨A, hAT, hωA⟩)
  exact hatom.ne_bot (Subtype.ext hAempty)

/-- For a finite Boolean subalgebra `𝒲` of `Set Ω`, `atomsOfBooleanSubalgebra 𝒲` partitions `Ω`. -/
theorem isPartition_atomsOfBooleanSubalgebra (𝒲 : BooleanSubalgebra (Set Ω)) [Finite 𝒲] :
    Setoid.IsPartition (atomsOfBooleanSubalgebra 𝒲) := by
  refine (pairwiseDisjoint_atomsOfBooleanSubalgebra 𝒲).isPartition_of_exists_of_ne_empty ?_ ?_
  · intro ω
    have huniv := eq_sUnion_atomsOfBooleanSubalgebra 𝒲.top_mem
    have hmem : ω ∈ ⋃₀ {Z ∈ atomsOfBooleanSubalgebra 𝒲 | Z ⊆ Set.univ} :=
      huniv ▸ Set.mem_univ ω
    rcases Set.mem_sUnion.mp hmem with ⟨Z, ⟨hZ, _⟩, hωZ⟩
    exact ⟨Z, hZ, hωZ⟩
  · exact fun hemp ↦ Set.not_nonempty_empty (nonempty_of_mem_atomsOfBooleanSubalgebra hemp)

/-- On a nonempty sample space `Ω`, `atomsOfBooleanSubalgebra ⊥ = {Set.univ}`. -/
theorem atomsOfBooleanSubalgebra_bot [Nonempty Ω] :
    atomsOfBooleanSubalgebra (⊥ : BooleanSubalgebra (Set Ω)) = {Set.univ} := by
  ext Z
  simp only [mem_atomsOfBooleanSubalgebra, BooleanSubalgebra.mem_bot, Set.bot_eq_empty,
    Set.top_eq_univ, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hatom⟩
    · exact False.elim (hatom.ne_bot rfl)
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun hEq ↦ Set.univ_nonempty.ne_empty (congrArg Subtype.val hEq), ?_⟩
    rintro ⟨B, rfl | rfl⟩ hlt
    · rfl
    · exact False.elim (lt_irrefl _ hlt)

/-- If `𝒲 = ⊥` on a nonempty sample space `Ω`, then `atomsOfBooleanSubalgebra 𝒲 = {Set.univ}`. -/
theorem atomsOfBooleanSubalgebra_eq_singleton_univ_of_eq_bot [Nonempty Ω]
    {𝒲 : BooleanSubalgebra (Set Ω)} (h𝒲 : 𝒲 = ⊥) :
    atomsOfBooleanSubalgebra 𝒲 = {Set.univ} := h𝒲 ▸ atomsOfBooleanSubalgebra_bot

private lemma setOf_exists_sUnion_eq_closure {mathcalZ : Set (Set Ω)}
    (hpart : Setoid.IsPartition mathcalZ) (hfin : mathcalZ.Finite) :
    {W : Set Ω | ∃ S ⊆ mathcalZ, W = ⋃₀ S} =
      (BooleanSubalgebra.closure mathcalZ : Set (Set Ω)) := by
  let L : BooleanSubalgebra (Set Ω) :=
    { carrier := {W : Set Ω | ∃ S ⊆ mathcalZ, W = ⋃₀ S}
      bot_mem' := ⟨∅, Set.empty_subset _, Set.sUnion_empty.symm⟩
      supClosed' := by
        rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
        exact ⟨S₁ ∪ S₂, Set.union_subset hS₁ hS₂, (Set.sUnion_union S₁ S₂).symm⟩
      compl_mem' := by
        rintro _ ⟨S, hS, rfl⟩
        refine ⟨mathcalZ \ S, Set.sdiff_subset, ?_⟩
        ext ω
        obtain ⟨Z₀, ⟨hZ₀, hωZ₀⟩, huniq⟩ := hpart.2 ω
        simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_sdiff]
        exact ⟨fun hnot ↦ ⟨Z₀, ⟨hZ₀, fun hZ₀S ↦ hnot ⟨Z₀, hZ₀S, hωZ₀⟩⟩, hωZ₀⟩,
          fun ⟨Z, ⟨hZm, hZS⟩, hωZ⟩ ⟨Z', hZ'S, hωZ'⟩ ↦
            hZS (huniq Z ⟨hZm, hωZ⟩ ▸ huniq Z' ⟨hS hZ'S, hωZ'⟩ ▸ hZ'S)⟩
      infClosed' := by
        rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
        refine ⟨S₁ ∩ S₂, Set.inter_subset_left.trans hS₁, ?_⟩
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_sUnion]
        exact ⟨fun ⟨⟨Z₁, hZ₁, hω₁⟩, ⟨Z₂, hZ₂, hω₂⟩⟩ ↦
            ⟨Z₁, ⟨hZ₁, hpart.pairwiseDisjoint.elim_set (hS₁ hZ₁) (hS₂ hZ₂) ω hω₁ hω₂ ▸ hZ₂⟩, hω₁⟩,
          fun ⟨Z, ⟨hZ₁, hZ₂⟩, hω⟩ ↦ ⟨⟨Z, hZ₁, hω⟩, ⟨Z, hZ₂, hω⟩⟩⟩ }
  have hcl_le : BooleanSubalgebra.closure mathcalZ ≤ L :=
    BooleanSubalgebra.closure_le.mpr fun Z hZ ↦
      ⟨{Z}, Set.singleton_subset_iff.mpr hZ, (Set.sUnion_singleton Z).symm⟩
  have hL_le : L ≤ BooleanSubalgebra.closure mathcalZ := by
    rintro _ ⟨S, hS, rfl⟩
    exact (BooleanSubalgebra.closure mathcalZ).sSup_mem (hfin.subset hS)
      (hS.trans BooleanSubalgebra.subset_closure)
  exact congrArg SetLike.coe (le_antisymm hL_le hcl_le)

/-- The finite Boolean subalgebra of `Set Ω` generated by a finite partition `mathcalZ`, with
carrier `{W : Set Ω | ∃ S ⊆ mathcalZ, W = ⋃₀ S}`. -/
def booleanSubalgebraOfPartition (mathcalZ : Set (Set Ω)) (hpart : Setoid.IsPartition mathcalZ)
    (hfin : mathcalZ.Finite) : BooleanSubalgebra (Set Ω) :=
  (BooleanSubalgebra.closure mathcalZ).copy {W : Set Ω | ∃ S ⊆ mathcalZ, W = ⋃₀ S}
    (setOf_exists_sUnion_eq_closure hpart hfin)

theorem coe_booleanSubalgebraOfPartition (mathcalZ : Set (Set Ω))
    (hpart : Setoid.IsPartition mathcalZ) (hfin : mathcalZ.Finite) :
    (booleanSubalgebraOfPartition mathcalZ hpart hfin : Set (Set Ω)) =
      {W : Set Ω | ∃ S ⊆ mathcalZ, W = ⋃₀ S} := by rfl

@[simp, grind =]
theorem mem_booleanSubalgebraOfPartition {mathcalZ : Set (Set Ω)}
    {hpart : Setoid.IsPartition mathcalZ} {hfin : mathcalZ.Finite} {W : Set Ω} :
    W ∈ booleanSubalgebraOfPartition mathcalZ hpart hfin ↔ ∃ S ⊆ mathcalZ, W = ⋃₀ S := by rfl

/-- `booleanSubalgebraOfPartition` agrees with `BooleanSubalgebra.closure mathcalZ`. -/
theorem booleanSubalgebraOfPartition_eq_closure (mathcalZ : Set (Set Ω))
    (hpart : Setoid.IsPartition mathcalZ) (hfin : mathcalZ.Finite) :
    booleanSubalgebraOfPartition mathcalZ hpart hfin = BooleanSubalgebra.closure mathcalZ :=
  BooleanSubalgebra.copy_eq _ _ _

/-- `booleanSubalgebraOfPartition` is contained in any Boolean subalgebra `𝒜` containing
`mathcalZ`. -/
theorem booleanSubalgebraOfPartition_le {𝒜 : BooleanSubalgebra (Set Ω)} {mathcalZ : Set (Set Ω)}
    {hpart : Setoid.IsPartition mathcalZ} {hfin : mathcalZ.Finite}
    (hsub : mathcalZ ⊆ (𝒜 : Set (Set Ω))) :
    booleanSubalgebraOfPartition mathcalZ hpart hfin ≤ 𝒜 := by
  rw [booleanSubalgebraOfPartition_eq_closure, BooleanSubalgebra.closure_le]
  exact hsub

/-- The Boolean subalgebra generated by a finite partition `mathcalZ` is finite. -/
instance instFiniteBooleanSubalgebraOfPartition (mathcalZ : Set (Set Ω))
    (hpart : Setoid.IsPartition mathcalZ) (hfin : mathcalZ.Finite) :
    Finite (booleanSubalgebraOfPartition mathcalZ hpart hfin) := by
  have hcoe : (booleanSubalgebraOfPartition mathcalZ hpart hfin : Set (Set Ω)).Finite := by
    refine (hfin.powerset.image Set.sUnion).subset ?_
    rw [coe_booleanSubalgebraOfPartition]
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨S, hS, rfl⟩
  exact hcoe.to_subtype

/-- The atoms of `booleanSubalgebraOfPartition mathcalZ hpart hfin` are precisely the blocks of
`mathcalZ`. -/
theorem atomsOfBooleanSubalgebra_booleanSubalgebraOfPartition (mathcalZ : Set (Set Ω))
    (hpart : Setoid.IsPartition mathcalZ) (hfin : mathcalZ.Finite) :
    atomsOfBooleanSubalgebra (booleanSubalgebraOfPartition mathcalZ hpart hfin) = mathcalZ := by
  let 𝒲 := booleanSubalgebraOfPartition mathcalZ hpart hfin
  ext Z
  simp only [mem_atomsOfBooleanSubalgebra]
  constructor
  · rintro ⟨hZW, hatom⟩
    obtain ⟨S, hS, hZS⟩ := mem_booleanSubalgebraOfPartition.mp hZW
    have hZne : Z ≠ ∅ := fun hemp ↦ hatom.ne_bot (Subtype.ext hemp)
    have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [hemp, Set.sUnion_empty] at hZS
      exact hZne hZS
    rcases hSne with ⟨Z₀, hZ₀S⟩
    have hZ₀Z : Z₀ ∈ mathcalZ := hS hZ₀S
    have hZ₀W : Z₀ ∈ 𝒲 :=
      mem_booleanSubalgebraOfPartition.mpr
        ⟨{Z₀}, Set.singleton_subset_iff.mpr hZ₀Z, (Set.sUnion_singleton Z₀).symm⟩
    have hZ₀ne : (⟨Z₀, hZ₀W⟩ : 𝒲) ≠ ⊥ := by
      intro hbot
      have hZ₀empty : Z₀ = ∅ := congrArg Subtype.val hbot
      exact hpart.1 (hZ₀empty ▸ hZ₀Z)
    have hle : (⟨Z₀, hZ₀W⟩ : 𝒲) ≤ ⟨Z, hZW⟩ := hZS ▸ Set.subset_sUnion_of_mem hZ₀S
    have hEq : Z₀ = Z := congrArg Subtype.val ((hatom.le_iff_eq hZ₀ne).mp hle)
    exact hEq ▸ hZ₀Z
  · intro hZ
    have hZW : Z ∈ 𝒲 :=
      mem_booleanSubalgebraOfPartition.mpr
        ⟨{Z}, Set.singleton_subset_iff.mpr hZ, (Set.sUnion_singleton Z).symm⟩
    refine ⟨hZW, ?_, fun ⟨W, hWW⟩ hlt ↦ ?_⟩
    · intro hbot
      have hZempty : Z = ∅ := congrArg Subtype.val hbot
      exact hpart.1 (hZempty ▸ hZ)
    · obtain ⟨S, hS, hWS⟩ := mem_booleanSubalgebraOfPartition.mp hWW
      have hSEq : S = ∅ := by
        by_contra hSne
        rcases Set.nonempty_iff_ne_empty.mpr hSne with ⟨Z', hZ'S⟩
        have hZ'Z : Z' ∈ mathcalZ := hS hZ'S
        rcases Setoid.nonempty_of_mem_partition hpart hZ'Z with ⟨x, hxZ'⟩
        have hxW : x ∈ W := hWS ▸ Set.mem_sUnion.mpr ⟨Z', hZ'S, hxZ'⟩
        have hEq : Z = Z' := hpart.pairwiseDisjoint.elim_set hZ hZ'Z x (hlt.le hxW) hxZ'
        have hZWsub : Z ⊆ W := by
          rw [hWS, hEq]
          exact Set.subset_sUnion_of_mem hZ'S
        exact hlt.not_ge hZWsub
      have hWempty : W = ∅ := by
        rw [hWS, hSEq, Set.sUnion_empty]
      exact Subtype.ext hWempty

end FiniteBooleanSubalgebraBridge

end Papers.arxiv_2402_02556
