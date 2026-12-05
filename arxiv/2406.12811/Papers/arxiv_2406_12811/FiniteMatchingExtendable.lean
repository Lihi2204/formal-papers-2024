module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Bowler, Attila Joó,
   "Circuit-partition of infinite matroids", arXiv:2406.12811, https://arxiv.org/abs/2406.12811v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Bowler and Attila Joó,
"Circuit-partition of infinite matroids", arXiv:2406.12811v2 (2025-09-16),
https://arxiv.org/abs/2406.12811v2. Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2406_12811/README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.SetTheory.CumulativeHierarchy.ElementarySubmodel
public import Papers.arxiv_2406_12811.ZFCoding

import PaperLib.Combinatorics.SignedMatroid.MatroidLemmas
import PaperLib.SetTheory.CumulativeHierarchy.ElementaryChain

/-!
# Finite Matching Extendable Matroids and the Komjáth–Milner–Polat Theorem

This module formalizes matchings, perfect matchings (circuit partitions), matchability, and finite
matching extendability in matroids, proves the Komjáth–Milner–Polat compactness theorem via
elementary submodels of `H_ Θ`, derives Polat's even-cocircuit characterization of matchability for
finitary binary matroids, and constructs concrete finite and uncountable witnesses:

1. **Matchings, perfect matchings, matchability, and finite matching extendability**:
   `IsMatching`, `IsPerfectMatching`, `IsMatchable`, and `IsFiniteMatchingExtendable`, together
   with subset, insertion, restriction, deletion, and disjoint-partition assembly lemmas, plus the
   coloop-free finite-matching-deletion criterion
   `isFiniteMatchingExtendable_iff_forall_not_isColoop_delete`.
2. **Restriction and deletion permanence across elementary submodels of `H_ Θ`**:
   * `IsFiniteMatchingExtendable.restrict_decodeSet_of_isElementarySubmodel`: if `M` is finitary
     and finite matching extendable and `c.encodeMatroid ∈ ℰ` for `ℰ ≺ H_ Θ` (`ℵ₀ ≤ Θ`), then
     `M ↾ c.decodeSet ℰ` is finite matching extendable (without requiring `ℰ.card.ord.toZFSet ⊆ ℰ`,
     since finite circuits encoded inside `ℰ` are automatically subsets of `ℰ`).
   * `IsFiniteMatchingExtendable.delete_decodeSet_of_isElementarySubmodel`: if in addition
     `ℰ.card.ord.toZFSet ⊆ ℰ`, then `M ＼ c.decodeSet ℰ` is finite matching extendable, proved by
     minimizing `(C₀ ∩ c.decodeSet ℰ).ncard`, applying Soukup's maximal pairwise disjoint bound to
     `ZFSet.sdiffExtFamily`, and eliminating an element of `C₀ ∩ c.decodeSet ℰ` via strong circuit
     elimination.
3. **Countable recursion and the Komjáth–Milner–Polat theorem**:
   * `IsFiniteMatchingExtendable.isMatchable_of_countable`: every finite matching extendable
     matroid on a countable ground set (`#M.E ≤ ℵ₀`) is matchable.
   * `IsFiniteMatchingExtendable.isMatchable`: every finitary finite matching extendable matroid
     (of arbitrary cardinality in any universe `u`) is matchable, proved by transfinite induction on
     `#M.E` along a continuous elementary chain `ℰ` of length `(#M.E).ord` in `H_ Θ`.
4. **Polat's binary even-cocircuit theorem and concrete benchmarks**:
   * `isFiniteMatchingExtendable_of_isBinary_of_forall_isCocircuit_even`,
     `isMatchable_iff_forall_isCocircuit_even_of_isBinary`, and
     `isFiniteMatchingExtendable_iff_isMatchable_of_isBinary`: a binary matroid is matchable
     (equivalently, finite matching extendable) if and only if every finite cocircuit has even
     cardinality.
   * `triangleSumMatroid`, `exists_uncountable_loopless_isFiniteMatchingExtendable`, and
     `not_isFiniteMatchingExtendable_unif_one_three`: uncountable loopless intended witnesses
     (`(Cardinal.aleph 1).ord.ToType × Fin 3`) and finite sharpness benchmarks
     (`unif 2 3` vs `unif 1 3`).

## Main declarations

* `IsMatching`, `IsPerfectMatching`, `IsMatchable`, `IsFiniteMatchingExtendable`: circuit matchings,
  circuit partitions, matchability, and finite matching extendability.
* `IsPerfectMatching.iUnion_of_restrict`, `isMatchable_of_restrict_partition`,
  `isFiniteMatchingExtendable_iff_forall_not_isColoop_delete`: partition assembly and coloop-free
  deletion characterization.
* `IsFiniteMatchingExtendable.restrict_decodeSet_of_isElementarySubmodel`,
  `IsFiniteMatchingExtendable.restrict_decodeSet_sdiff_of_delete`: restriction permanence under
  elementary submodels `ℰ ≺ H_ Θ`.
* `IsFiniteMatchingExtendable.delete_decodeSet_of_isElementarySubmodel`: deletion permanence under
  elementary submodels `ℰ ≺ H_ Θ` with `ℰ.card.ord.toZFSet ⊆ ℰ`.
* `IsFiniteMatchingExtendable.isMatchable_of_countable`,
  `IsFiniteMatchingExtendable.isMatchable`: countable case and general Komjáth–Milner–Polat theorem.
* `isFiniteMatchingExtendable_of_isBinary_of_forall_isCocircuit_even`,
  `IsMatchable.even_ncard_of_isBinary_of_isCocircuit`,
  `isMatchable_of_isBinary_of_forall_isCocircuit_even`,
  `isMatchable_iff_forall_isCocircuit_even_of_isBinary`,
  `isFiniteMatchingExtendable_iff_isMatchable_of_isBinary`: Polat's binary specialization and
  equivalence.
* `triangleBaseVec`, `triangleSumVec`, `triangleSumMatroid`,
  `exists_uncountable_loopless_isFiniteMatchingExtendable`,
  `exists_uncountable_loopless_isFiniteMatchingExtendable_type`,
  `isFiniteMatchingExtendable_unif_two_three`,
  `not_isFiniteMatchingExtendable_unif_one_three`: uncountable intended-domain witness and finite
  benchmarks.

## Source correspondence

* `sec: unoriented` (`IsMatching`, `IsPerfectMatching`, `IsMatchable`,
  `IsFiniteMatchingExtendable`, `isFiniteMatchingExtendable_iff_forall_not_isColoop_delete`,
  `isFiniteMatchingExtendable_of_isBinary_of_forall_isCocircuit_even`,
  `isMatchable_iff_forall_isCocircuit_even_of_isBinary`)
* `obs: down OK` (`IsFiniteMatchingExtendable.restrict_decodeSet_of_isElementarySubmodel`,
  `IsFiniteMatchingExtendable.restrict_decodeSet_sdiff_of_delete`)
* `lem: key lemma` (`IsFiniteMatchingExtendable.delete_decodeSet_of_isElementarySubmodel`)
* `thm: fme match` (`IsFiniteMatchingExtendable.isMatchable_of_countable`,
  `IsFiniteMatchingExtendable.isMatchable`,
  `exists_uncountable_loopless_isFiniteMatchingExtendable_type`)

## Formalization Notes

None.
-/

public section

universe u

open Matroid Set Function
open scoped Cardinal ZFSet

namespace Papers.arxiv_2406_12811

/-! ### 1. Matchings, Perfect Matchings, Matchability, and Finite Matching Extendability -/

section Defs

variable {α : Type*} {M : Matroid α}

/-- A matching in a matroid `M` is a family `𝒜` of pairwise disjoint circuits of `M`. -/
def IsMatching (M : Matroid α) (𝒜 : Set (Set α)) : Prop :=
  (∀ C ∈ 𝒜, M.IsCircuit C) ∧ 𝒜.PairwiseDisjoint id

/-- Unfolding equation for `IsMatching`. -/
theorem isMatching_def (M : Matroid α) (𝒜 : Set (Set α)) :
    IsMatching M 𝒜 = ((∀ C ∈ 𝒜, M.IsCircuit C) ∧ 𝒜.PairwiseDisjoint id) := by rfl

@[simp, grind =]
theorem isMatching_iff {𝒜 : Set (Set α)} :
    IsMatching M 𝒜 ↔ (∀ C ∈ 𝒜, M.IsCircuit C) ∧ 𝒜.PairwiseDisjoint id := by rfl

/-- The empty family is a matching in every matroid `M`. -/
theorem isMatching_empty (M : Matroid α) : IsMatching M ∅ :=
  ⟨fun _ h ↦ h.elim, pairwiseDisjoint_empty⟩

/-- A singleton family `{C}` is a matching in `M` if and only if `C` is a circuit of `M`. -/
theorem isMatching_singleton_iff {C : Set α} : IsMatching M {C} ↔ M.IsCircuit C :=
  ⟨fun h ↦ h.1 C rfl, fun hC ↦ ⟨fun _ h ↦ h ▸ hC, pairwiseDisjoint_singleton C id⟩⟩

/-- Every member of a matching in `M` is a circuit of `M`. -/
theorem IsMatching.isCircuit {𝒜 : Set (Set α)} (h : IsMatching M 𝒜) {C : Set α} (hC : C ∈ 𝒜) :
    M.IsCircuit C := h.1 C hC

/-- Distinct members of a matching in `M` are disjoint. -/
theorem IsMatching.pairwiseDisjoint {𝒜 : Set (Set α)} (h : IsMatching M 𝒜) :
    𝒜.PairwiseDisjoint id := h.2

/-- Every subfamily of a matching in `M` is a matching in `M`. -/
theorem IsMatching.subset {𝒜 ℬ : Set (Set α)} (h : IsMatching M 𝒜) (hsub : ℬ ⊆ 𝒜) :
    IsMatching M ℬ :=
  ⟨fun C hC ↦ h.1 C (hsub hC), h.2.subset hsub⟩

/-- Every member of a matching in `M` is contained in the ground set `M.E`. -/
theorem IsMatching.subset_ground {𝒜 : Set (Set α)} (h : IsMatching M 𝒜) {C : Set α}
    (hC : C ∈ 𝒜) : C ⊆ M.E :=
  (h.1 C hC).subset_ground

/-- The union `⋃₀ 𝒜` of any matching `𝒜` in `M` is contained in `M.E`. -/
theorem IsMatching.sUnion_subset_ground {𝒜 : Set (Set α)} (h : IsMatching M 𝒜) :
    ⋃₀ 𝒜 ⊆ M.E :=
  sUnion_subset fun _ hC ↦ h.subset_ground hC

/-- Inserting a circuit `C` disjoint from `⋃₀ 𝒜` into a matching `𝒜` yields a matching. -/
theorem IsMatching.insert {𝒜 : Set (Set α)} {C : Set α} (h : IsMatching M 𝒜)
    (hC : M.IsCircuit C) (hdisj : Disjoint C (⋃₀ 𝒜)) : IsMatching M (Set.insert C 𝒜) := by
  refine ⟨?_, h.2.insert fun D hD _ ↦ hdisj.mono_right (subset_sUnion_of_mem hD)⟩
  rintro D (rfl | hD)
  · exact hC
  · exact h.1 D hD

/-- Every matching of a restriction `M ↾ R` (`R ⊆ M.E`) is a matching of `M` whose members lie in
`R`. -/
theorem IsMatching.of_restrict {R : Set α} {𝒜 : Set (Set α)} (hR : R ⊆ M.E)
    (h : IsMatching (M ↾ R) 𝒜) : IsMatching M 𝒜 ∧ ∀ C ∈ 𝒜, C ⊆ R :=
  ⟨⟨fun C hC ↦ ((restrict_isCircuit_iff hR).mp (h.1 C hC)).1, h.2⟩,
    fun C hC ↦ ((restrict_isCircuit_iff hR).mp (h.1 C hC)).2⟩

/-- Every matching of a deletion `M ＼ D` is a matching of `M` whose members are disjoint from
`D`. -/
theorem IsMatching.of_delete {D : Set α} {𝒜 : Set (Set α)} (h : IsMatching (M ＼ D) 𝒜) :
    IsMatching M 𝒜 ∧ ∀ C ∈ 𝒜, Disjoint C D :=
  ⟨⟨fun C hC ↦ (delete_isCircuit_iff.mp (h.1 C hC)).1, h.2⟩,
    fun C hC ↦ (delete_isCircuit_iff.mp (h.1 C hC)).2⟩

/-- A perfect matching in `M` is a matching `𝒜` whose union `⋃₀ 𝒜` equals the ground set `M.E`,
that is, a partition of `M.E` into circuits of `M`. -/
def IsPerfectMatching (M : Matroid α) (𝒜 : Set (Set α)) : Prop :=
  IsMatching M 𝒜 ∧ ⋃₀ 𝒜 = M.E

/-- Unfolding equation for `IsPerfectMatching`. -/
theorem isPerfectMatching_def (M : Matroid α) (𝒜 : Set (Set α)) :
    IsPerfectMatching M 𝒜 = (IsMatching M 𝒜 ∧ ⋃₀ 𝒜 = M.E) := by rfl

@[simp, grind =]
theorem isPerfectMatching_iff {𝒜 : Set (Set α)} :
    IsPerfectMatching M 𝒜 ↔ IsMatching M 𝒜 ∧ ⋃₀ 𝒜 = M.E := by rfl

/-- Every perfect matching in `M` is a matching in `M`. -/
theorem IsPerfectMatching.isMatching {𝒜 : Set (Set α)} (h : IsPerfectMatching M 𝒜) :
    IsMatching M 𝒜 := h.1

/-- The union of a perfect matching in `M` equals `M.E`. -/
theorem IsPerfectMatching.sUnion_eq {𝒜 : Set (Set α)} (h : IsPerfectMatching M 𝒜) :
    ⋃₀ 𝒜 = M.E := h.2

/-- Assembling perfect matchings `𝒜 i` on restrictions `M ↾ S i` across a pairwise disjoint
partition `⋃ i, S i = M.E` produces a perfect matching `⋃ i, 𝒜 i` of `M`. -/
theorem IsPerfectMatching.iUnion_of_restrict {ι : Type*} {S : ι → Set α} {𝒜 : ι → Set (Set α)}
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = M.E)
    (hperf : ∀ i, IsPerfectMatching (M ↾ S i) (𝒜 i)) :
    IsPerfectMatching M (⋃ i, 𝒜 i) := by
  have hS_sub : ∀ i, S i ⊆ M.E := fun i ↦ (subset_iUnion S i).trans_eq hcov
  have hM_sub : ∀ i, IsMatching M (𝒜 i) ∧ ∀ C ∈ 𝒜 i, C ⊆ S i :=
    fun i ↦ IsMatching.of_restrict (hS_sub i) (hperf i).1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro C hC
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC
    exact (hM_sub i).1.1 C hi
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨i, hi⟩ := mem_iUnion.mp hC₁
    obtain ⟨j, hj⟩ := mem_iUnion.mp hC₂
    by_cases hij : i = j
    · subst hij
      exact (hM_sub i).1.2 hi hj hne
    · exact (hdisj hij).mono ((hM_sub i).2 C₁ hi) ((hM_sub j).2 C₂ hj)
  · refine Subset.antisymm (sUnion_subset fun C hC ↦ ?_) (fun e heE ↦ ?_)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hC
      exact ((hM_sub i).1.1 C hi).subset_ground
    · rw [← hcov] at heE
      obtain ⟨i, hei⟩ := mem_iUnion.mp heE
      have heU : e ∈ ⋃₀ (𝒜 i) := by rwa [(hperf i).2, restrict_ground_eq]
      obtain ⟨C, hC𝒜, heC⟩ := mem_sUnion.mp heU
      exact mem_sUnion.mpr ⟨C, mem_iUnion.mpr ⟨i, hC𝒜⟩, heC⟩

/-- A matroid `M` is matchable if it admits a perfect matching (a partition of `M.E` into
circuits). -/
def IsMatchable (M : Matroid α) : Prop :=
  ∃ 𝒜, IsPerfectMatching M 𝒜

/-- Unfolding equation for `IsMatchable`. -/
theorem isMatchable_def (M : Matroid α) :
    IsMatchable M = ∃ 𝒜, IsPerfectMatching M 𝒜 := by rfl

@[simp, grind =]
theorem isMatchable_iff : IsMatchable M ↔ ∃ 𝒜, IsPerfectMatching M 𝒜 := by rfl

/-- Any matroid with empty ground set `M.E = ∅` is matchable via the empty matching `∅`. -/
theorem isMatchable_of_ground_eq_empty (hE : M.E = ∅) : IsMatchable M :=
  ⟨∅, isMatching_empty M, by simp [hE]⟩

/-- If `M.E` is partitioned into pairwise disjoint pieces `S i` such that every restriction
`M ↾ S i` is matchable, then `M` is matchable. -/
theorem isMatchable_of_restrict_partition {ι : Type*} {S : ι → Set α}
    (hdisj : Pairwise (Disjoint on S)) (hcov : ⋃ i, S i = M.E)
    (hmatch : ∀ i, IsMatchable (M ↾ S i)) : IsMatchable M := by
  choose 𝒜 h𝒜 using hmatch
  exact ⟨⋃ i, 𝒜 i, IsPerfectMatching.iUnion_of_restrict hdisj hcov h𝒜⟩

private lemma mapEquiv_isCircuit_iff {β : Type*} (f : α ≃ β) {C : Set β} :
    (M.mapEquiv f).IsCircuit C ↔ M.IsCircuit (f.symm '' C) := by
  rw [isCircuit_iff, isCircuit_iff, mapEquiv_dep_iff]
  refine and_congr_right fun _ ↦ ⟨fun h D hD hDC ↦ ?_, fun h D hD hDC ↦ ?_⟩
  · have hEq := @h (f '' D) (by simpa [image_image] using hD)
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hDC hx)
    simpa [image_image] using congrArg (image f.symm) hEq
  · have hEq := @h (f.symm '' D) (mapEquiv_dep_iff.mp hD) (image_mono hDC)
    simpa [image_image] using congrArg (image f) hEq

/-- Equivalence transfer for `IsMatching` along `Equiv` (`Matroid.mapEquiv`). -/
theorem mapEquiv_isMatching_iff {β : Type*} (f : α ≃ β) {𝒜 : Set (Set β)} :
    IsMatching (M.mapEquiv f) 𝒜 ↔ IsMatching M ((image f.symm) '' 𝒜) := by
  have hinj : Injective (image f.symm : Set β → Set α) := image_injective.mpr f.symm.injective
  refine ⟨fun ⟨hcirc, hdisj⟩ ↦ ⟨?_, ?_⟩, fun ⟨hcirc, hdisj⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact (mapEquiv_isCircuit_iff f).mp (hcirc C hC)
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    exact disjoint_image_of_injective f.symm.injective (hdisj hC₁ hC₂ fun h ↦ hne (h ▸ rfl))
  · intro C hC
    exact (mapEquiv_isCircuit_iff f).mpr (hcirc _ ⟨C, hC, rfl⟩)
  · intro C₁ hC₁ C₂ hC₂ hne
    have hd : Disjoint (f.symm '' C₁) (f.symm '' C₂) :=
      hdisj ⟨C₁, hC₁, rfl⟩ ⟨C₂, hC₂, rfl⟩ (hinj.ne hne)
    change Disjoint C₁ C₂
    rw [disjoint_left] at hd ⊢
    intro y hy₁ hy₂
    exact hd (mem_image_of_mem f.symm hy₁) (mem_image_of_mem f.symm hy₂)

/-- Equivalence transfer for `IsMatchable` along `Equiv` (`Matroid.mapEquiv`). -/
theorem mapEquiv_isMatchable_iff {β : Type*} (f : α ≃ β) :
    IsMatchable (M.mapEquiv f) ↔ IsMatchable M := by
  refine ⟨fun ⟨𝒜, hmatch, hU⟩ ↦ ⟨(image f.symm) '' 𝒜, (mapEquiv_isMatching_iff f).mp hmatch, ?_⟩,
    fun ⟨𝒜, hmatch, hU⟩ ↦ ⟨(image f) '' 𝒜, ?_, ?_⟩⟩
  · ext x
    simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨C, hC, y, hyC, hyx⟩ ↦ ?_, fun hxE ↦ ?_⟩
    · subst hyx
      have hyE : y ∈ (M.mapEquiv f).E := hU ▸ mem_sUnion.mpr ⟨C, hC, hyC⟩
      rw [mapEquiv_ground_eq] at hyE
      obtain ⟨x', hx'E, rfl⟩ := hyE
      simpa using hx'E
    · have hfxE : f x ∈ (M.mapEquiv f).E := by
        rw [mapEquiv_ground_eq]; exact mem_image_of_mem f hxE
      obtain ⟨C, hC, hfxC⟩ := mem_sUnion.mp (hU.symm ▸ hfxE)
      exact ⟨C, hC, f x, hfxC, f.symm_apply_apply x⟩
  · rw [mapEquiv_isMatching_iff f]
    have heq : (image f.symm) '' ((image f) '' 𝒜) = 𝒜 := by
      ext C; simp [image_image]
    rwa [heq]
  · ext y
    simp only [mem_sUnion, mem_image, exists_exists_and_eq_and, mapEquiv_ground_eq]
    refine ⟨fun ⟨C, hC, x, hxC, hxy⟩ ↦ ⟨x, hU ▸ mem_sUnion.mpr ⟨C, hC, hxC⟩, hxy⟩, ?_⟩
    rintro ⟨x, hxE, rfl⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp (hU.symm ▸ hxE)
    exact ⟨C, hC, x, hxC, rfl⟩

/-- A matroid `M` is finite matching extendable (f.m.e.) if for every finite matching `𝒜` of `M`
and every element `e ∈ M.E \ ⋃₀ 𝒜`, there exists a circuit `C` of `M` containing `e` with
`C ⊆ M.E \ ⋃₀ 𝒜`. -/
def IsFiniteMatchingExtendable (M : Matroid α) : Prop :=
  ∀ ⦃𝒜 : Set (Set α)⦄, 𝒜.Finite → IsMatching M 𝒜 →
    ∀ ⦃e : α⦄, e ∈ M.E \ ⋃₀ 𝒜 → ∃ C, M.IsCircuit C ∧ e ∈ C ∧ C ⊆ M.E \ ⋃₀ 𝒜

/-- Unfolding equation for `IsFiniteMatchingExtendable`. -/
theorem isFiniteMatchingExtendable_def (M : Matroid α) :
    IsFiniteMatchingExtendable M =
      (∀ ⦃𝒜 : Set (Set α)⦄, 𝒜.Finite → IsMatching M 𝒜 →
        ∀ ⦃e : α⦄, e ∈ M.E \ ⋃₀ 𝒜 → ∃ C, M.IsCircuit C ∧ e ∈ C ∧ C ⊆ M.E \ ⋃₀ 𝒜) := by rfl

@[simp, grind =]
theorem isFiniteMatchingExtendable_iff :
    IsFiniteMatchingExtendable M ↔
      ∀ ⦃𝒜 : Set (Set α)⦄, 𝒜.Finite → IsMatching M 𝒜 →
        ∀ ⦃e : α⦄, e ∈ M.E \ ⋃₀ 𝒜 → ∃ C, M.IsCircuit C ∧ e ∈ C ∧ C ⊆ M.E \ ⋃₀ 𝒜 := by rfl

/-- Coloop-free deletion characterization of `IsFiniteMatchingExtendable`: `M` is finite matching
extendable if and only if for every finite matching `𝒜` of `M`, the deletion `M ＼ ⋃₀ 𝒜` has no
coloops. -/
theorem isFiniteMatchingExtendable_iff_forall_not_isColoop_delete :
    IsFiniteMatchingExtendable M ↔
      ∀ ⦃𝒜 : Set (Set α)⦄, 𝒜.Finite → IsMatching M 𝒜 →
        ∀ ⦃e : α⦄, e ∈ (M ＼ ⋃₀ 𝒜).E → ¬ (M ＼ ⋃₀ 𝒜).IsColoop e := by
  refine ⟨fun hM 𝒜 h𝒜fin h𝒜 e he ↦ ?_, fun hcol 𝒜 h𝒜fin h𝒜 e he ↦ ?_⟩
  · rw [delete_ground] at he
    obtain ⟨C, hC, heC, hCsub⟩ := hM h𝒜fin h𝒜 he
    have hCdel : (M ＼ ⋃₀ 𝒜).IsCircuit C :=
      delete_isCircuit_iff.mpr ⟨hC, (subset_sdiff.mp hCsub).2⟩
    exact hCdel.not_isColoop_of_mem heC
  · have he_del : e ∈ (M ＼ ⋃₀ 𝒜).E := by rwa [delete_ground]
    obtain ⟨C, hCdel, heC⟩ := exists_mem_isCircuit_of_not_isColoop he_del (hcol h𝒜fin h𝒜 he_del)
    obtain ⟨hC, hdisj⟩ := delete_isCircuit_iff.mp hCdel
    exact ⟨C, hC, heC, subset_sdiff.mpr ⟨hC.subset_ground, hdisj⟩⟩

/-- No finite matching extendable matroid can contain a coloop. -/
theorem IsFiniteMatchingExtendable.not_isColoop (hM : IsFiniteMatchingExtendable M) {e : α} :
    ¬ M.IsColoop e := by
  intro hcol
  have he : e ∈ (M ＼ ⋃₀ (∅ : Set (Set α))).E := by simp [hcol.mem_ground]
  have hcol' : (M ＼ ⋃₀ (∅ : Set (Set α))).IsColoop e := by simpa using hcol
  exact isFiniteMatchingExtendable_iff_forall_not_isColoop_delete.mp hM
    finite_empty (isMatching_empty M) he hcol'

/-- Any matroid with empty ground set `M.E = ∅` is vacuously finite matching extendable. -/
theorem isFiniteMatchingExtendable_of_ground_eq_empty (hE : M.E = ∅) :
    IsFiniteMatchingExtendable M :=
  fun _ _ _ _ he ↦ (notMem_empty _ (hE ▸ he.1)).elim

end Defs

/-! ### 2. Restriction and Deletion Permanence Across Elementary Submodels of `H_ Θ` -/

section ElementarySubmodels

private lemma encodeFamily_mem_of_finite_subsets {α : Type u} {E : Set α}
    (c : GroundZFCoding E) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    {𝒜 : Set (Set α)} (h𝒜fin : 𝒜.Finite) (hCfin : ∀ C ∈ 𝒜, C.Finite)
    (hCE : ∀ C ∈ 𝒜, C ⊆ E) (hCℰ : ∀ C ∈ 𝒜, C ⊆ c.decodeSet ℰ) :
    c.encodeFamily 𝒜 ∈ ℰ := by
  have hsub : c.encodeFamily 𝒜 ⊆ ℰ := by
    intro Z hZ
    obtain ⟨C, hC𝒜, _, rfl⟩ := c.mem_encodeFamily_iff.mp hZ
    exact hℰ.mem_of_subset_of_card_lt_aleph0 hΘ
      ((c.encodeSet_subset_iff_of_subset (hCE C hC𝒜)).mpr (hCℰ C hC𝒜))
      ((c.card_encodeSet_lt_aleph0_iff_of_subset (hCE C hC𝒜)).mpr (hCfin C hC𝒜))
  exact hℰ.mem_of_subset_of_card_lt_aleph0 hΘ hsub
    ((c.card_encodeFamily_lt_aleph0_iff_of_subset hCE).mpr h𝒜fin)

private lemma restrict_inter_decodeSet_isFiniteMatchingExtendable {α : Type u} {E : Set α}
    (c : GroundZFCoding E) {N : Matroid α} [N.Finitary]
    (hNE : N.E ⊆ E) (hN : IsFiniteMatchingExtendable N)
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (h𝒞ℰ : c.encodeFamily {C | N.IsCircuit C} ∈ ℰ) :
    IsFiniteMatchingExtendable (N ↾ (N.E ∩ c.decodeSet ℰ)) := by
  let R : Set α := N.E ∩ c.decodeSet ℰ
  have hRN : R ⊆ N.E := inter_subset_left
  intro 𝒜 h𝒜fin h𝒜 e he
  rw [restrict_ground_eq] at he
  obtain ⟨⟨heN, heℰ⟩, heA⟩ := he
  have heE : e ∈ E := hNE heN
  obtain ⟨h𝒜N, h𝒜R⟩ := IsMatching.of_restrict hRN h𝒜
  have h𝒜E : ∀ C ∈ 𝒜, C ⊆ E := fun C hC ↦ (h𝒜R C hC).trans (hRN.trans hNE)
  have h𝒜_z_ℰ : c.encodeFamily 𝒜 ∈ ℰ :=
    encodeFamily_mem_of_finite_subsets c hΘ hℰ h𝒜fin
      (fun C hC ↦ (h𝒜N.1 C hC).finite) h𝒜E
      (fun C hC ↦ (h𝒜R C hC).trans inter_subset_right)
  let U_z : ZFSet.{u} := ⋃₀ (c.encodeFamily 𝒜)
  have hUz_ℰ : U_z ∈ ℰ := hℰ.sUnion_mem h𝒜_z_ℰ
  have hUz_eq : U_z = c.encodeSet (⋃₀ 𝒜) := c.sUnion_encodeFamily_of_subset h𝒜E
  have hUA_E : ⋃₀ 𝒜 ⊆ E := sUnion_subset h𝒜E
  let e_z : ZFSet.{u} := c.elemZF ⟨e, heE⟩
  have hez_ℰ : e_z ∈ ℰ := c.mem_decodeSet_of_mem.mp heℰ
  let 𝒞₁ : ZFSet.{u} := (c.encodeFamily {C | N.IsCircuit C}).sep (fun W ↦ W ∩ U_z = ∅)
  have h𝒞₁_ℰ : 𝒞₁ ∈ ℰ := hℰ.sep_disjoint_mem h𝒞ℰ hUz_ℰ
  let 𝒞₂ : ZFSet.{u} := 𝒞₁.sep (fun W ↦ W ∩ {e_z} = ∅)
  have h𝒞₂_ℰ : 𝒞₂ ∈ ℰ := hℰ.sep_disjoint_mem h𝒞₁_ℰ (hℰ.singleton_mem hΘ hez_ℰ)
  let 𝒞₃ : ZFSet.{u} := 𝒞₁ \ 𝒞₂
  have h𝒞₃_ℰ : 𝒞₃ ∈ ℰ := hℰ.sdiff_mem h𝒞₁_ℰ h𝒞₂_ℰ
  obtain ⟨C₀, hC₀, heC₀, hC₀sub⟩ := hN h𝒜fin h𝒜N ⟨heN, heA⟩
  have hC₀E : C₀ ⊆ E := hC₀.subset_ground.trans hNE
  let W₀ : ZFSet.{u} := c.encodeSet C₀
  have hW₀_𝒞₃ : W₀ ∈ 𝒞₃ := by
    refine ZFSet.mem_sdiff.mpr ⟨ZFSet.mem_sep.mpr ⟨(c.encodeSet_mem_encodeFamily_iff hC₀E).mpr hC₀,
        ?_⟩, fun hmem₂ ↦ ?_⟩
    · rw [hUz_eq, c.encodeSet_inter_encodeSet_eq_empty_iff_of_subset hC₀E hUA_E]
      exact (subset_sdiff.mp hC₀sub).2
    · have hez_W₀ : e_z ∈ W₀ ∩ {e_z} :=
        ZFSet.mem_inter.mpr ⟨c.elemZF_mem_encodeSet_iff.mpr heC₀, ZFSet.mem_singleton.mpr rfl⟩
      exact ZFSet.notMem_empty e_z ((ZFSet.mem_sep.mp hmem₂).2 ▸ hez_W₀)
  have hW₀_H : W₀ ∈ H_ Θ :=
    (ZFSet.isTransitive_hereditarilyLt Θ).mem_trans hW₀_𝒞₃ (hℰ.subset h𝒞₃_ℰ)
  let D_sub : Set (H_ Θ).toSubstructure :=
    {x : (H_ Θ).toSubstructure | (x : ZFSet.{u}) ∈ 𝒞₃}
  have hD_def : (ZFSet.submodelSubstructure (H_ Θ) ℰ : Set (H_ Θ).toSubstructure).Definable₁
      FirstOrder.Language.setTheory D_sub :=
    ZFSet.definable_mem_const 0 (hℰ.subset h𝒞₃_ℰ) h𝒞₃_ℰ
  obtain ⟨W, hWℰ, _, hW𝒞₃⟩ := hℰ.exists_mem_of_definable₁ hD_def ⟨⟨W₀, hW₀_H⟩, hW₀_𝒞₃⟩
  obtain ⟨hW₁, hW₂⟩ := ZFSet.mem_sdiff.mp hW𝒞₃
  obtain ⟨hW𝒞, hWdisj⟩ := ZFSet.mem_sep.mp hW₁
  obtain ⟨C, hC, hCE, rfl⟩ := c.mem_encodeFamily_iff.mp hW𝒞
  have hCdisj : Disjoint C (⋃₀ 𝒜) := by
    rw [hUz_eq, c.encodeSet_inter_encodeSet_eq_empty_iff_of_subset hCE hUA_E] at hWdisj
    exact hWdisj
  have heC : e ∈ C := by
    rw [← c.elemZF_mem_encodeSet_iff (e := ⟨e, heE⟩)]
    by_contra hnot
    refine hW₂ (ZFSet.mem_sep.mpr ⟨hW₁, (ZFSet.eq_empty _).mpr fun z hz ↦ ?_⟩)
    obtain ⟨hzC, hze⟩ := ZFSet.mem_inter.mp hz
    have hze' : z = c.elemZF ⟨e, heE⟩ := ZFSet.mem_singleton.mp hze
    exact hnot (hze' ▸ hzC)
  have hW_ctbl : (c.encodeSet C).card ≤ Cardinal.aleph0 :=
    ((c.card_encodeSet_lt_aleph0_iff_of_subset hCE).mpr hC.finite).le
  have hCℰ : C ⊆ c.decodeSet ℰ :=
    (c.encodeSet_subset_iff_of_subset hCE).mp
      (hℰ.subset_of_mem_of_card_le_aleph0 hΘ hWℰ hW_ctbl)
  have hCR : C ⊆ R := subset_inter hC.subset_ground hCℰ
  exact ⟨C, (restrict_isCircuit_iff hRN).mpr ⟨hC, hCR⟩, heC,
    by rw [restrict_ground_eq]; exact subset_sdiff.mpr ⟨hCR, hCdisj⟩⟩

/-- **Restriction Permanence Across Elementary Submodels**: if `M` is finitary and finite matching
extendable, `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`, and `c.encodeMatroid ∈ ℰ`, then the restriction
`M ↾ c.decodeSet ℰ` is also finite matching extendable. -/
theorem IsFiniteMatchingExtendable.restrict_decodeSet_of_isElementarySubmodel
    {α : Type u} {M : Matroid α} [M.Finitary] (hM : IsFiniteMatchingExtendable M)
    (c : GroundZFCoding M.E) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hMℰ : c.encodeMatroid ∈ ℰ) :
    IsFiniteMatchingExtendable (M ↾ c.decodeSet ℰ) := by
  have h𝒞ℰ : c.encodeFamily {C | M.IsCircuit C} ∈ ℰ := by
    rw [c.encodeMatroid_def] at hMℰ
    exact hℰ.snd_mem_of_kuratowskiPair_mem hΘ hMℰ
  have h := restrict_inter_decodeSet_isFiniteMatchingExtendable c Subset.rfl hM hΘ hℰ h𝒞ℰ
  rwa [inter_eq_self_of_subset_right (c.decodeSet_subset ℰ)] at h

/-- **Relative-Slice Restriction Permanence**: if `M` is finitary, `M ＼ c.decodeSet A` is finite
matching extendable, `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`, `c.encodeMatroid ∈ ℰ`, and `A ∈ ℰ`, then
`M ↾ c.decodeSet (ℰ \ A)` is finite matching extendable. -/
theorem IsFiniteMatchingExtendable.restrict_decodeSet_sdiff_of_delete
    {α : Type u} {M : Matroid α} [M.Finitary] {c : GroundZFCoding M.E} {A : ZFSet.{u}}
    (hdel : IsFiniteMatchingExtendable (M ＼ c.decodeSet A))
    {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hMℰ : c.encodeMatroid ∈ ℰ) (hAℰ : A ∈ ℰ) :
    IsFiniteMatchingExtendable (M ↾ c.decodeSet (ℰ \ A)) := by
  have h𝒞M : c.encodeFamily {C | M.IsCircuit C} ∈ ℰ := by
    rw [c.encodeMatroid_def] at hMℰ
    exact hℰ.snd_mem_of_kuratowskiPair_mem hΘ hMℰ
  have h𝒞del : c.encodeFamily {C | (M ＼ c.decodeSet A).IsCircuit C} ∈ ℰ := by
    rw [← c.encodeFamily_circuits_delete A]
    exact hℰ.sep_disjoint_mem h𝒞M hAℰ
  have h := restrict_inter_decodeSet_isFiniteMatchingExtendable c
    (M.delete_subset_ground (c.decodeSet A)) hdel hΘ hℰ h𝒞del
  have hground : (M ＼ c.decodeSet A).E ∩ c.decodeSet ℰ = c.decodeSet (ℰ \ A) := by
    rw [delete_ground, c.decodeSet_sdiff]
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨⟨_, hxA⟩, hxℰ⟩ ↦ ⟨hxℰ, hxA⟩,
      fun ⟨hxℰ, hxA⟩ ↦ ⟨⟨c.decodeSet_subset ℰ hxℰ, hxA⟩, hxℰ⟩⟩
  have hrest : (M ＼ c.decodeSet A) ↾ c.decodeSet (ℰ \ A) = M ↾ c.decodeSet (ℰ \ A) := by
    rw [delete_eq_restrict]
    refine M.restrict_restrict_eq ?_
    rw [c.decodeSet_sdiff]
    exact sdiff_subset_sdiff (c.decodeSet_subset ℰ) Subset.rfl
  rwa [hground, hrest] at h

/-- **Deletion Permanence Across Elementary Submodels**: if `M` is finitary and finite matching
extendable, `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`, `ℰ.card.ord.toZFSet ⊆ ℰ`, and `c.encodeMatroid ∈ ℰ`, then the
deletion `M ＼ c.decodeSet ℰ` is also finite matching extendable. -/
theorem IsFiniteMatchingExtendable.delete_decodeSet_of_isElementarySubmodel
    {α : Type u} {M : Matroid α} [M.Finitary] (hM : IsFiniteMatchingExtendable M)
    (c : GroundZFCoding M.E) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hcard : ℰ.card.ord.toZFSet ⊆ ℰ) (hMℰ : c.encodeMatroid ∈ ℰ) :
    IsFiniteMatchingExtendable (M ＼ c.decodeSet ℰ) := by
  classical
  intro 𝒜 h𝒜fin h𝒜 e he
  rw [delete_ground] at he
  obtain ⟨⟨heE, heℰ⟩, heA⟩ := he
  obtain ⟨h𝒜M, _⟩ := IsMatching.of_delete h𝒜
  have hex : ∃ n : ℕ, ∃ C, M.IsCircuit C ∧ e ∈ C ∧ C ⊆ M.E \ ⋃₀ 𝒜 ∧
      (C ∩ c.decodeSet ℰ).ncard = n := by
    obtain ⟨C, hC, heC, hCsub⟩ := hM h𝒜fin h𝒜M ⟨heE, heA⟩
    exact ⟨(C ∩ c.decodeSet ℰ).ncard, C, hC, heC, hCsub, rfl⟩
  let n₀ : ℕ := Nat.find hex
  obtain ⟨C₀, hC₀, heC₀, hC₀sub, hC₀card⟩ := Nat.find_spec hex
  have hmin : ∀ C, M.IsCircuit C → e ∈ C → C ⊆ M.E \ ⋃₀ 𝒜 →
      n₀ ≤ (C ∩ c.decodeSet ℰ).ncard :=
    fun C hC heC hCsub ↦ Nat.find_min' hex ⟨C, hC, heC, hCsub, rfl⟩
  let F : Set α := C₀ ∩ c.decodeSet ℰ
  rcases F.eq_empty_or_nonempty with hF_empty | ⟨f, hfF⟩
  · have hdisj : Disjoint C₀ (c.decodeSet ℰ) := disjoint_iff_inter_eq_empty.mpr hF_empty
    refine ⟨C₀, delete_isCircuit_iff.mpr ⟨hC₀, hdisj⟩, heC₀, ?_⟩
    rw [delete_ground]
    exact subset_sdiff.mpr ⟨subset_sdiff.mpr ⟨hC₀.subset_ground, hdisj⟩, (subset_sdiff.mp hC₀sub).2⟩
  · exfalso
    have hFfin : F.Finite := hC₀.finite.subset inter_subset_left
    have hFE : F ⊆ M.E := inter_subset_left.trans hC₀.subset_ground
    let F_z : ZFSet.{u} := c.encodeSet F
    have hFz_ℰ : F_z ∈ ℰ :=
      hℰ.mem_of_subset_of_card_lt_aleph0 hΘ
        ((c.encodeSet_subset_iff_of_subset hFE).mpr inter_subset_right)
        ((c.card_encodeSet_lt_aleph0_iff_of_subset hFE).mpr hFfin)
    have h𝒞_ℰ : c.encodeFamily {C | M.IsCircuit C} ∈ ℰ := by
      rw [c.encodeMatroid_def] at hMℰ
      exact hℰ.snd_mem_of_kuratowskiPair_mem hΘ hMℰ
    let 𝒳 : ZFSet.{u} := ZFSet.sdiffExtFamily (c.encodeFamily {C | M.IsCircuit C}) F_z
    have h𝒳_ℰ : 𝒳 ∈ ℰ := hℰ.sdiffExtFamily_mem hΘ h𝒞_ℰ hFz_ℰ
    have h𝒳_char : ∀ X ∈ 𝒳, ∃ C, M.IsCircuit C ∧ F ⊆ C ∧ X = c.encodeSet (C \ F) := by
      intro X hX
      obtain ⟨W, hW𝒞, hFW, rfl⟩ := ZFSet.mem_sdiffExtFamily_iff.mp hX
      obtain ⟨C, hC, hCE, rfl⟩ := c.mem_encodeFamily_iff.mp hW𝒞
      exact ⟨C, hC, (c.encodeSet_subset_encodeSet_iff_of_subset hFE hCE).mp hFW,
        (c.encodeSet_sdiff C F).symm⟩
    have hctbl : ∀ X ∈ 𝒳, X.card ≤ Cardinal.aleph0 := by
      intro X hX
      obtain ⟨C, hC, _, rfl⟩ := h𝒳_char X hX
      exact ((c.card_encodeSet_lt_aleph0_iff_of_subset
        (sdiff_subset.trans hC.subset_ground)).mpr hC.finite.sdiff).le
    have hdisj_wit : ∃ X ∈ 𝒳, X ≠ ∅ ∧ X ∩ ℰ = ∅ := by
      let X₀ : ZFSet.{u} := c.encodeSet (C₀ \ F)
      have hC₀F_eq : C₀ \ F = C₀ \ c.decodeSet ℰ := by
        ext x; simp [F]
      have hX₀_𝒳 : X₀ ∈ 𝒳 := ZFSet.mem_sdiffExtFamily_iff.mpr
        ⟨c.encodeSet C₀, (c.encodeSet_mem_encodeFamily_iff hC₀.subset_ground).mpr hC₀,
          c.encodeSet_mono inter_subset_left, c.encodeSet_sdiff C₀ F⟩
      have hX₀_ne : X₀ ≠ ∅ := by
        have hne : (c.encodeSet (C₀ \ F)).Nonempty :=
          (c.encodeSet_nonempty_iff_of_subset (sdiff_subset.trans hC₀.subset_ground)).mpr
            ⟨e, hC₀F_eq.symm ▸ ⟨heC₀, heℰ⟩⟩
        obtain ⟨z, hz⟩ := hne
        exact fun hemp ↦ ZFSet.notMem_empty z (hemp ▸ hz)
      have hX₀_disj : X₀ ∩ ℰ = ∅ := by
        rw [c.encodeSet_inter_eq_empty_iff_disjoint_of_subset
          (sdiff_subset.trans hC₀.subset_ground), hC₀F_eq]
        exact disjoint_sdiff_left
      exact ⟨X₀, hX₀_𝒳, hX₀_ne, hX₀_disj⟩
    obtain ⟨𝒴, h𝒴ℰ, hmax⟩ := hℰ.exists_isMaximalPairwiseDisjoint_mem h𝒳_ℰ
    obtain ⟨hlt, _⟩ := hℰ.card_lt_and_card_inter_eq_of_isMaximalPairwiseDisjoint hΘ hcard
      hctbl hdisj_wit h𝒴ℰ hmax
    let S_bad : Set α := c.decodeSet ℰ ∪ (⋃₀ 𝒜 ∪ {e})
    have hS_card : #S_bad ≤ ℰ.card := by
      have hℰ_inf : Cardinal.aleph0 ≤ ℰ.card := hℰ.aleph0_le_card hΘ
      have h1 : #(c.decodeSet ℰ) ≤ ℰ.card := by
        rw [c.mk_decodeSet]
        exact ZFSet.card_mono fun _ h ↦ (ZFSet.mem_inter.mp h).1
      have hUA_fin : (⋃₀ 𝒜 ∪ {e} : Set α).Finite :=
        (h𝒜fin.sUnion fun C hC ↦ (h𝒜M.1 C hC).finite).union (finite_singleton e)
      have h2 : #(⋃₀ 𝒜 ∪ {e} : Set α) ≤ ℰ.card :=
        (Cardinal.lt_aleph0_iff_set_finite.mpr hUA_fin).le.trans hℰ_inf
      exact (Cardinal.mk_union_le _ _).trans
        ((add_le_add h1 h2).trans_eq (Cardinal.add_eq_self hℰ_inf))
    have hex_good : ∃ X ∈ 𝒴, Disjoint (c.decodeSet X) S_bad := by
      by_contra! hmeet
      have hnonempty : ∀ Y : ↥𝒴, (c.decodeSet Y.1 ∩ S_bad).Nonempty :=
        fun Y ↦ not_disjoint_iff_nonempty_inter.mp (hmeet Y.1 Y.2)
      let φ : ↥𝒴 → ULift.{u + 1} S_bad := fun Y ↦
        ULift.up ⟨(hnonempty Y).some, (hnonempty Y).some_mem.2⟩
      have hφ_inj : Injective φ := by
        intro Y₁ Y₂ heq
        have ha_eq : (hnonempty Y₁).some = (hnonempty Y₂).some :=
          congrArg Subtype.val (ULift.up.inj heq)
        let a : α := (hnonempty Y₁).some
        have ha₁ : a ∈ c.decodeSet Y₁.1 := (hnonempty Y₁).some_mem.1
        have ha₂ : a ∈ c.decodeSet Y₂.1 := by
          dsimp only [a]; rw [ha_eq]; exact (hnonempty Y₂).some_mem.1
        obtain ⟨haE, hz₁⟩ := c.mem_decodeSet_iff.mp ha₁
        have hz₂ : c.elemZF ⟨a, haE⟩ ∈ Y₂.1 := c.mem_decodeSet_of_mem.mp ha₂
        apply Subtype.ext
        by_contra hne
        have hemp := (ZFSet.isPairwiseDisjointZFSet_iff.mp
          (ZFSet.isMaximalPairwiseDisjoint_iff.mp hmax).2.1) Y₁.1 Y₁.2 Y₂.1 Y₂.2 hne
        exact ZFSet.notMem_empty (c.elemZF ⟨a, haE⟩)
          (hemp ▸ ZFSet.mem_inter.mpr ⟨hz₁, hz₂⟩)
      have hmk := Cardinal.mk_le_of_injective hφ_inj
      rw [ZFSet.cardinalMk_coe_sort, Cardinal.mk_uLift, Cardinal.lift_le] at hmk
      exact (hmk.trans hS_card).not_gt hlt
    obtain ⟨X, hX𝒴, hXdisj⟩ := hex_good
    obtain ⟨C₁, hC₁, hFC₁, rfl⟩ := h𝒳_char X ((ZFSet.isMaximalPairwiseDisjoint_iff.mp hmax).1 hX𝒴)
    rw [c.decodeSet_encodeSet_of_subset (sdiff_subset.trans hC₁.subset_ground)] at hXdisj
    have hC₁_union : C₁ = F ∪ (C₁ \ F) := (union_sdiff_cancel hFC₁).symm
    have heC₁_not : e ∉ C₁ := by
      rw [hC₁_union, mem_union]
      rintro (heF | heX)
      · exact heℰ heF.2
      · exact disjoint_left.mp hXdisj heX (Or.inr (Or.inr rfl))
    obtain ⟨C, hC_elim, hC, heC⟩ :=
      hC₀.strong_elimination hC₁ hfF.1 (hFC₁ hfF) heC₀ heC₁_not
    have hC_sub_EA : C ⊆ M.E \ ⋃₀ 𝒜 := by
      refine subset_sdiff.mpr ⟨hC.subset_ground, disjoint_left.mpr fun x hxC hxUA ↦ ?_⟩
      rcases (hC_elim hxC).1 with hxC₀ | hxC₁
      · exact (hC₀sub hxC₀).2 hxUA
      · rw [hC₁_union] at hxC₁
        rcases hxC₁ with hxF | hxX
        · exact (hC₀sub hxF.1).2 hxUA
        · exact disjoint_left.mp hXdisj hxX (Or.inr (Or.inl hxUA))
    have hC_inter_sub : C ∩ c.decodeSet ℰ ⊆ F \ {f} := by
      rintro x ⟨hxC, hxℰ⟩
      obtain ⟨hx_u, hxf⟩ := hC_elim hxC
      refine ⟨?_, hxf⟩
      rcases hx_u with hxC₀ | hxC₁
      · exact ⟨hxC₀, hxℰ⟩
      · rw [hC₁_union] at hxC₁
        rcases hxC₁ with hxF | hxX
        · exact hxF
        · exact (disjoint_left.mp hXdisj hxX (Or.inl hxℰ)).elim
    have hssub : C ∩ c.decodeSet ℰ ⊂ F :=
      ssubset_iff_subset_ne.mpr ⟨hC_inter_sub.trans sdiff_subset,
        fun hEq ↦ (hC_inter_sub (hEq ▸ hfF)).2 rfl⟩
    have hlt_ncard : (C ∩ c.decodeSet ℰ).ncard < n₀ := by
      rw [show n₀ = F.ncard from hC₀card.symm]
      exact ncard_lt_ncard hssub hFfin
    exact hlt_ncard.not_ge (hmin C hC heC hC_sub_EA)

end ElementarySubmodels

/-! ### 3. Countable Case and the Komjáth–Milner–Polat Theorem -/

section KomjathMilnerPolat

/-- **Countable Case**: every finite matching extendable matroid on a countable ground set
(`#M.E ≤ ℵ₀`) is matchable. -/
theorem IsFiniteMatchingExtendable.isMatchable_of_countable {α : Type*} {M : Matroid α}
    (hM : IsFiniteMatchingExtendable M) (hcount : #M.E ≤ Cardinal.aleph0) :
    IsMatchable M := by
  classical
  rcases M.E.eq_empty_or_nonempty with hE_empty | hE_ne
  · exact isMatchable_of_ground_eq_empty hE_empty
  · obtain ⟨enum, henum⟩ := (Cardinal.le_aleph0_iff_set_countable.mp hcount).exists_eq_range hE_ne
    let good : Set (Set α) → Prop := fun 𝒜 ↦ 𝒜.Finite ∧ IsMatching M 𝒜
    let step : ℕ → Set (Set α) → Set (Set α) := fun n 𝒜 ↦
      @dite _ (good 𝒜 ∧ enum n ∉ ⋃₀ 𝒜) (Classical.propDecidable _)
        (fun h ↦
          let hex := hM h.1.1 h.1.2 ⟨henum ▸ mem_range_self n, h.2⟩
          Set.insert (Classical.choose hex) 𝒜)
        (fun _ ↦ 𝒜)
    let seq : ℕ → Set (Set α) := fun n ↦ Nat.rec ∅ step n
    have hseq_props (n : ℕ) :
        good (seq n) ∧ (∀ m ≤ n, seq m ⊆ seq n) ∧ ∀ k < n, enum k ∈ ⋃₀ (seq n) := by
      induction n with
      | zero =>
        refine ⟨⟨finite_empty, isMatching_empty M⟩, ?_, ?_⟩
        · intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; exact Subset.rfl
        · intro _ hk; exact (Nat.not_lt_zero _ hk).elim
      | succ n ih =>
        obtain ⟨hgood, hmono, hcov_n⟩ := ih
        suffices hstep : good (seq (n + 1)) ∧ seq n ⊆ seq (n + 1) ∧
            enum n ∈ ⋃₀ (seq (n + 1)) by
          refine ⟨hstep.1, fun m hm ↦ ?_, fun k hk ↦ ?_⟩
          · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
            · exact Subset.rfl
            · exact (hmono m (Nat.le_of_lt_succ hlt)).trans hstep.2.1
          · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
            · exact hstep.2.2
            · exact sUnion_mono hstep.2.1 (hcov_n k hlt)
        change good (step n (seq n)) ∧ seq n ⊆ step n (seq n) ∧ enum n ∈ ⋃₀ (step n (seq n))
        dsimp only [step]
        cases Classical.propDecidable (good (seq n) ∧ enum n ∉ ⋃₀ (seq n)) with
        | isTrue hcond =>
          let hex := hM hcond.1.1 hcond.1.2 ⟨henum ▸ mem_range_self n, hcond.2⟩
          obtain ⟨hC₀, henum_C₀, hC₀sub⟩ := Classical.choose_spec hex
          let C₀ := Classical.choose hex
          refine ⟨⟨hgood.1.insert C₀, hgood.2.insert hC₀ (subset_sdiff.mp hC₀sub).2⟩,
            subset_insert C₀ (seq n), mem_sUnion.mpr ⟨C₀, mem_insert C₀ (seq n), henum_C₀⟩⟩
        | isFalse hcond =>
          exact ⟨hgood, Subset.rfl, by_contra fun hnot ↦ hcond ⟨hgood, hnot⟩⟩
    refine ⟨⋃ n : ℕ, seq n, ⟨?_, ?_⟩, ?_⟩
    · intro C hC
      obtain ⟨n, hn⟩ := mem_iUnion.mp hC
      exact (hseq_props n).1.2.1 C hn
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hC₁
      obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hC₂
      let k := max n₁ n₂
      exact (hseq_props k).1.2.2
        ((hseq_props k).2.1 n₁ (le_max_left n₁ n₂) hn₁)
        ((hseq_props k).2.1 n₂ (le_max_right n₁ n₂) hn₂) hne
    · refine Subset.antisymm (sUnion_subset fun C hC ↦ ?_) (fun x hxE ↦ ?_)
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hC
        exact ((hseq_props n).1.2.1 C hn).subset_ground
      · obtain ⟨n, rfl⟩ := henum ▸ hxE
        obtain ⟨C, hC, hnC⟩ := mem_sUnion.mp ((hseq_props (n + 1)).2.2 n (Nat.lt_succ_self n))
        exact mem_sUnion.mpr ⟨C, mem_iUnion.mpr ⟨n + 1, hC⟩, hnC⟩

/-- **Komjáth–Milner–Polat Theorem**: every finitary finite matching extendable matroid `M` (on a
ground set of arbitrary cardinality) is matchable, that is, admits a partition of `M.E` into
circuits. -/
theorem IsFiniteMatchingExtendable.isMatchable {α : Type u} {M : Matroid α} [M.Finitary]
    (hM : IsFiniteMatchingExtendable M) : IsMatchable M := by
  suffices hind : ∀ (κ : Cardinal.{u}) (N : Matroid α) [N.Finitary],
      #N.E = κ → IsFiniteMatchingExtendable N → IsMatchable N from
    hind #M.E M rfl hM
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro N _ hNcard hNfme
    rcases le_or_gt κ Cardinal.aleph0 with hle | hκ
    · exact hNfme.isMatchable_of_countable (hNcard ▸ hle)
    · let c : GroundZFCoding N.E := defaultGroundZFCoding N.E
      let Θ : Cardinal.{u} := regularCodingBound N.E Cardinal.aleph0
      have hΘreg : Θ.IsRegular := isRegular_regularCodingBound N.E Cardinal.aleph0
      have hΘω : Cardinal.aleph0 < Θ := aleph0_lt_regularCodingBound N.E Cardinal.aleph0
      have hκΘ : κ < Θ := hNcard ▸ mk_lt_regularCodingBound N.E Cardinal.aleph0
      have h2E : (2 : Cardinal.{u}) ^ #N.E < Θ :=
        two_power_mk_lt_regularCodingBound N.E Cardinal.aleph0
      have hcN_H : c.encodeMatroid ∈ H_ Θ := c.encodeMatroid_mem_hereditarilyLt hΘω.le h2E
      obtain ⟨ℰ, hchain⟩ := ZFSet.exists_isContinuousElementaryChain
        (Θ := Θ) (κ := κ) (lam := Cardinal.aleph0) (x := c.encodeMatroid)
        le_rfl hκ hκΘ hΘreg hcN_H
      have ⟨h0, helem, hmono, _, hx1, hstep, hcard, hord⟩ := hchain
      have hκ_inf : Cardinal.aleph0 ≤ κ := hκ.le
      have hκ_lim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ_inf
      have h1_lt : (1 : Ordinal.{u}) < κ.ord := by simpa using hκ_lim.add_one_lt hκ_lim.bot_lt
      let S : Set.Iio κ.ord → Set α := fun i ↦ c.decodeSet (ℰ (i.1 + 1) \ ℰ i.1)
      have hdel_fme : ∀ ξ < κ.ord, IsFiniteMatchingExtendable (N ＼ c.decodeSet (ℰ ξ)) := by
        intro ξ hξ
        rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ ξ) with rfl | hξ_pos
        · simpa [h0] using hNfme
        · have h1ξ : 1 ≤ ξ := by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hξ_pos
          exact hNfme.delete_decodeSet_of_isElementarySubmodel c hΘω.le
            (helem ξ h1ξ hξ) (hord ξ hξ) (hmono 1 ξ h1ξ hξ hx1)
      have hslice_fme : ∀ i : Set.Iio κ.ord, IsFiniteMatchingExtendable (N ↾ S i) := by
        intro i
        have hi1_lt : i.1 + 1 < κ.ord := hκ_lim.add_one_lt i.2
        have h1_le : (1 : Ordinal.{u}) ≤ i.1 + 1 := le_add_of_nonneg_left zero_le
        have hℰi_mem : ℰ i.1 ∈ ℰ (i.1 + 1) :=
          (hstep i.1 i.2).2 (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl)))
        exact (hdel_fme i.1 i.2).restrict_decodeSet_sdiff_of_delete hΘω.le
          (helem (i.1 + 1) h1_le hi1_lt) (hmono 1 (i.1 + 1) h1_le hi1_lt hx1) hℰi_mem
      have hslice_lt : ∀ i : Set.Iio κ.ord, #(S i) < κ := by
        intro i
        have hi1_lt : i.1 + 1 < κ.ord := hκ_lim.add_one_lt i.2
        have hle1 : #(S i) ≤ (ℰ (i.1 + 1)).card := by
          dsimp only [S]
          rw [c.mk_decodeSet]
          exact ZFSet.card_mono fun _ h ↦ (ZFSet.mem_sdiff.mp (ZFSet.mem_inter.mp h).1).1
        rw [hcard (i.1 + 1) hi1_lt] at hle1
        exact hle1.trans_lt (Cardinal.mul_lt_of_lt hκ_inf (Cardinal.lt_ord.mp hi1_lt) hκ)
      have hslice_match : ∀ i : Set.Iio κ.ord, IsMatchable (N ↾ S i) :=
        fun i ↦ ih #(S i) (hslice_lt i) (N ↾ S i) rfl (hslice_fme i)
      have hg_mem : c.groundZF ∈ ℰ 1 := by
        have hpair := hx1
        rw [c.encodeMatroid_def] at hpair
        exact (helem 1 le_rfl h1_lt).fst_mem_of_kuratowskiPair_mem hpair
      have hg_card : c.groundZF.card = κ := c.card_groundZF.trans hNcard
      have hexu := ZFSet.existsUnique_lt_mem_succ_sdiff hΘω.le hκ_inf hchain hg_mem hg_card
      have hS_disj : Pairwise (Disjoint on S) := by
        intro i j hij
        change Disjoint (S i) (S j)
        rw [disjoint_left]
        intro a hai haj
        obtain ⟨haE, hzi⟩ := c.mem_decodeSet_iff.mp hai
        have hzj : c.elemZF ⟨a, haE⟩ ∈ ℰ (j.1 + 1) \ ℰ j.1 := c.mem_decodeSet_of_mem.mp haj
        have huniq := (hexu (c.elemZF ⟨a, haE⟩) (c.elemZF_mem_groundZF ⟨a, haE⟩)).unique
          ⟨i.2, hzi⟩ ⟨j.2, hzj⟩
        exact hij (Subtype.ext huniq)
      have hS_cov : ⋃ i : Set.Iio κ.ord, S i = N.E := by
        refine Subset.antisymm (iUnion_subset fun i ↦ c.decodeSet_subset _) (fun a haE ↦ ?_)
        obtain ⟨ξ, ⟨hξ_lt, hz⟩, _⟩ := hexu (c.elemZF ⟨a, haE⟩) (c.elemZF_mem_groundZF ⟨a, haE⟩)
        exact mem_iUnion.mpr ⟨⟨ξ, hξ_lt⟩, c.mem_decodeSet_iff.mpr ⟨haE, hz⟩⟩
      exact isMatchable_of_restrict_partition hS_disj hS_cov hslice_match

end KomjathMilnerPolat

/-! ### 4. Polat's Binary Even-Cocircuit Characterization -/

section BinaryEvenCocircuits

private lemma even_ncard_biUnion_inter_of_pairwiseDisjoint {α : Type*} {𝒜 : Set (Set α)}
    {D : Set α} (h𝒜fin : 𝒜.Finite) (h𝒜disj : 𝒜.PairwiseDisjoint id)
    (hfin : ∀ C ∈ 𝒜, (C ∩ D).Finite) (heven : ∀ C ∈ 𝒜, Even (C ∩ D).ncard) :
    Even ((⋃₀ 𝒜) ∩ D).ncard := by
  revert h𝒜disj hfin heven
  refine Set.Finite.induction_on 𝒜 h𝒜fin (fun _ _ _ ↦ by simp)
    fun {C₀ s} hC₀s hsfin ih hdisj hfin heven ↦ ?_
  have hsdisj : s.PairwiseDisjoint id := hdisj.subset (subset_insert C₀ s)
  have hsfin' : ∀ C ∈ s, (C ∩ D).Finite := fun C hC ↦ hfin C (mem_insert_of_mem C₀ hC)
  have hseven : ∀ C ∈ s, Even (C ∩ D).ncard := fun C hC ↦ heven C (mem_insert_of_mem C₀ hC)
  have hC₀_disj : Disjoint C₀ (⋃₀ s) :=
    disjoint_sUnion_right.mpr fun C hC ↦
      hdisj (mem_insert C₀ s) (mem_insert_of_mem C₀ hC) (fun hEq ↦ hC₀s (hEq ▸ hC))
  have hUs_fin : ((⋃₀ s) ∩ D).Finite := by
    have heq : (⋃₀ s) ∩ D = ⋃ C ∈ s, (C ∩ D) := by
      ext x
      simp only [mem_inter_iff, mem_sUnion, mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨C, hCs, hxC⟩, hxD⟩ ↦ ⟨C, hCs, hxC, hxD⟩,
        fun ⟨C, hCs, hxC, hxD⟩ ↦ ⟨⟨C, hCs, hxC⟩, hxD⟩⟩
    rw [heq]; exact hsfin.biUnion hsfin'
  rw [sUnion_insert, union_inter_distrib_right,
    ncard_union_eq (hC₀_disj.mono inter_subset_left inter_subset_left)
      (hfin C₀ (mem_insert C₀ s)) hUs_fin]
  exact (heven C₀ (mem_insert C₀ s)).add (ih hsdisj hsfin' hseven)

/-- **Polat's Sufficiency Lemma for Binary Matroids**: every binary matroid `M` in which all finite
cocircuits have even cardinality is finite matching extendable. -/
theorem isFiniteMatchingExtendable_of_isBinary_of_forall_isCocircuit_even {α : Type*}
    {M : Matroid α} (hbin : M.IsBinary)
    (heven : ∀ ⦃D : Set α⦄, M.IsCocircuit D → D.Finite → Even D.ncard) :
    IsFiniteMatchingExtendable M := by
  have _ : M.Finitary := hbin.finitary
  rw [isFiniteMatchingExtendable_iff_forall_not_isColoop_delete]
  intro 𝒜 h𝒜fin h𝒜 e _ hcol
  let U : Set α := ⋃₀ 𝒜
  have hUfin : U.Finite := h𝒜fin.sUnion fun C hC ↦ (h𝒜.1 C hC).finite
  have hD₀ : (M ＼ U).IsCocircuit {e} := singleton_isCocircuit.mpr hcol
  obtain ⟨D, hD, hD_sdiff⟩ := hD₀.exists_isCocircuit_sdiff_eq_of_delete
  have hD_split : D = (D \ U) ∪ (U ∩ D) := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto
  have hDfin : D.Finite := by
    rw [hD_split, ← hD_sdiff]
    exact (finite_singleton e).union (hUfin.subset inter_subset_left)
  have hDeven : Even D.ncard := heven hD hDfin
  have hUD_even : Even (U ∩ D).ncard :=
    even_ncard_biUnion_inter_of_pairwiseDisjoint h𝒜fin h𝒜.2
      (fun C hC ↦ (h𝒜.1 C hC).finite.subset inter_subset_left)
      (fun C hC ↦ hbin.even_ncard_inter_of_isCircuit_of_isCocircuit (h𝒜.1 C hC) hD)
  have hdisj : Disjoint (D \ U) (U ∩ D) :=
    disjoint_sdiff_left.mono_right inter_subset_left
  have hcard_eq : D.ncard = 1 + (U ∩ D).ncard := by
    conv_lhs => rw [hD_split]
    rw [ncard_union_eq hdisj (by rw [← hD_sdiff]; exact finite_singleton e)
      (hUfin.subset inter_subset_left), ← hD_sdiff, ncard_singleton]
  obtain ⟨m, hm⟩ := hDeven
  obtain ⟨k, hk⟩ := hUD_even
  omega

/-- **Necessity of Even Finite Cocircuits in Matchable Binary Matroids**: in a matchable binary
matroid `M`, every finite cocircuit `D` has even cardinality. -/
theorem IsMatchable.even_ncard_of_isBinary_of_isCocircuit {α : Type*} {M : Matroid α}
    (hbin : M.IsBinary) (hmatch : IsMatchable M) {D : Set α} (hD : M.IsCocircuit D)
    (hDfin : D.Finite) : Even D.ncard := by
  classical
  obtain ⟨𝒜, h𝒜, hUA⟩ := hmatch
  let 𝒜' : Set (Set α) := {C ∈ 𝒜 | (C ∩ D).Nonempty}
  have h𝒜'fin : 𝒜'.Finite := by
    have hinj : ∀ C : 𝒜', ∃ x : D, (x : α) ∈ C.1 := fun C ↦
      let ⟨x, hxC, hxD⟩ := C.2.2; ⟨⟨x, hxD⟩, hxC⟩
    choose f hf using hinj
    have hf_inj : Injective f := by
      intro C₁ C₂ heq
      have hx₁ : (f C₁ : α) ∈ C₁.1 := hf C₁
      have hx₂ : (f C₁ : α) ∈ C₂.1 := heq ▸ hf C₂
      apply Subtype.ext
      by_contra hne
      exact disjoint_left.mp (h𝒜.2 C₁.2.1 C₂.2.1 hne) hx₁ hx₂
    have : Finite D := hDfin.to_subtype
    exact Finite.of_injective f hf_inj
  have hD_eq : (⋃₀ 𝒜') ∩ D = D := by
    refine Subset.antisymm inter_subset_right (fun x hxD ↦ ?_)
    have hxU : x ∈ ⋃₀ 𝒜 := hUA.symm ▸ hD.subset_ground hxD
    obtain ⟨C, hC𝒜, hxC⟩ := mem_sUnion.mp hxU
    exact ⟨mem_sUnion.mpr ⟨C, ⟨hC𝒜, ⟨x, hxC, hxD⟩⟩, hxC⟩, hxD⟩
  rw [← hD_eq]
  exact even_ncard_biUnion_inter_of_pairwiseDisjoint h𝒜'fin
    (h𝒜.2.subset fun _ h ↦ h.1)
    (fun _ _ ↦ hDfin.subset inter_subset_right)
    (fun C hC ↦ hbin.even_ncard_inter_of_isCircuit_of_isCocircuit (h𝒜.1 C hC.1) hD)

/-- Every binary matroid in which all finite cocircuits have even cardinality is matchable. -/
theorem isMatchable_of_isBinary_of_forall_isCocircuit_even {α : Type u} {M : Matroid α}
    (hbin : M.IsBinary) (heven : ∀ ⦃D : Set α⦄, M.IsCocircuit D → D.Finite → Even D.ncard) :
    IsMatchable M := by
  have _ : M.Finitary := hbin.finitary
  exact (isFiniteMatchingExtendable_of_isBinary_of_forall_isCocircuit_even hbin heven).isMatchable

/-- **Polat's Theorem for Finitary Binary Matroids**: a binary matroid `M` is matchable if and only
if every finite cocircuit of `M` has even cardinality. -/
theorem isMatchable_iff_forall_isCocircuit_even_of_isBinary {α : Type u} {M : Matroid α}
    (hbin : M.IsBinary) :
    IsMatchable M ↔ ∀ ⦃D : Set α⦄, M.IsCocircuit D → D.Finite → Even D.ncard :=
  ⟨fun h _ hD hDfin ↦ h.even_ncard_of_isBinary_of_isCocircuit hbin hD hDfin,
    isMatchable_of_isBinary_of_forall_isCocircuit_even hbin⟩

/-- For binary matroids, finite matching extendability is equivalent to matchability. -/
theorem isFiniteMatchingExtendable_iff_isMatchable_of_isBinary {α : Type u} {M : Matroid α}
    (hbin : M.IsBinary) :
    IsFiniteMatchingExtendable M ↔ IsMatchable M := by
  have _ : M.Finitary := hbin.finitary
  exact ⟨IsFiniteMatchingExtendable.isMatchable, fun hmatch ↦
    isFiniteMatchingExtendable_of_isBinary_of_forall_isCocircuit_even hbin
      fun _ hD hDfin ↦ hmatch.even_ncard_of_isBinary_of_isCocircuit hbin hD hDfin⟩

end BinaryEvenCocircuits

/-! ### 5. Uncountable Intended-Domain Witness and Finite Sharpness Benchmarks -/

section Witnesses

/-- The three nonzero vectors `(1, 0)`, `(0, 1)`, `(1, 1)` in `ZMod 2 × ZMod 2` forming a
3-element circuit over `GF(2)`. -/
def triangleBaseVec : Fin 3 → ZMod 2 × ZMod 2
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)

/-- Unfolding equation for `triangleBaseVec`. -/
theorem triangleBaseVec_def :
    triangleBaseVec = fun k : Fin 3 ↦
      match k with
      | 0 => ((1 : ZMod 2), (0 : ZMod 2))
      | 1 => (0, 1)
      | 2 => (1, 1) := by rfl

private lemma triangleBaseVec_ne_zero (k : Fin 3) : triangleBaseVec k ≠ 0 := by
  fin_cases k <;> decide

private lemma triangleBaseVec_linearIndependent_compl (k₀ : Fin 3) :
    LinearIndependent (ZMod 2) (fun k : ({k₀}ᶜ : Set (Fin 3)) ↦ triangleBaseVec k.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  fin_cases k₀
  · let a₁ : ({(0 : Fin 3)}ᶜ : Set (Fin 3)) := ⟨1, by decide⟩
    let a₂ : ({(0 : Fin 3)}ᶜ : Set (Fin 3)) := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset ({(0 : Fin 3)}ᶜ : Set (Fin 3))) = {a₁, a₂} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [a₁, a₂] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hfst : g a₂ = 0 := by simpa [a₁, a₂, triangleBaseVec] using congrArg Prod.fst hg
    have hsnd : g a₁ = 0 := by simpa [a₁, a₂, triangleBaseVec, hfst] using congrArg Prod.snd hg
    rcases k with ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · exact hsnd
    · exact hfst
  · let a₀ : ({(1 : Fin 3)}ᶜ : Set (Fin 3)) := ⟨0, by decide⟩
    let a₂ : ({(1 : Fin 3)}ᶜ : Set (Fin 3)) := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset ({(1 : Fin 3)}ᶜ : Set (Fin 3))) = {a₀, a₂} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [a₀, a₂] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hsnd : g a₂ = 0 := by simpa [a₀, a₂, triangleBaseVec] using congrArg Prod.snd hg
    have hfst : g a₀ = 0 := by simpa [a₀, a₂, triangleBaseVec, hsnd] using congrArg Prod.fst hg
    rcases k with ⟨x, hx⟩; fin_cases x
    · exact hfst
    · exact (hx rfl).elim
    · exact hsnd
  · let a₀ : ({(2 : Fin 3)}ᶜ : Set (Fin 3)) := ⟨0, by decide⟩
    let a₁ : ({(2 : Fin 3)}ᶜ : Set (Fin 3)) := ⟨1, by decide⟩
    have huniv : (Finset.univ : Finset ({(2 : Fin 3)}ᶜ : Set (Fin 3))) = {a₀, a₁} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [a₀, a₁] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have hfst : g a₀ = 0 := by simpa [a₀, a₁, triangleBaseVec] using congrArg Prod.fst hg
    have hsnd : g a₁ = 0 := by simpa [a₀, a₁, triangleBaseVec] using congrArg Prod.snd hg
    rcases k with ⟨x, hx⟩; fin_cases x
    · exact hfst
    · exact hsnd
    · exact (hx rfl).elim

/-- Vector representation `p ↦ Finsupp.single p.1 (triangleBaseVec p.2)` of `I`-many disjoint
3-element circuits over `GF(2)`. -/
noncomputable def triangleSumVec (I : Type u) (p : I × Fin 3) : I →₀ ZMod 2 × ZMod 2 :=
  Finsupp.single p.1 (triangleBaseVec p.2)

/-- Unfolding equation for `triangleSumVec`. -/
theorem triangleSumVec_def (I : Type u) (p : I × Fin 3) :
    triangleSumVec I p = Finsupp.single p.1 (triangleBaseVec p.2) := by rfl

/-- The finitary binary matroid on `I × Fin 3` given by the `I`-indexed disjoint union of
3-element circuits `{(i, 0), (i, 1), (i, 2)}`. -/
noncomputable def triangleSumMatroid (I : Type u) : Matroid (I × Fin 3) :=
  vectorMatroid (ZMod 2) (triangleSumVec I) univ

/-- Unfolding equation for `triangleSumMatroid`. -/
theorem triangleSumMatroid_def (I : Type u) :
    triangleSumMatroid I = vectorMatroid (ZMod 2) (triangleSumVec I) univ := by rfl

@[simp, grind =]
theorem triangleSumMatroid_ground (I : Type u) :
    (triangleSumMatroid I).E = univ := by rfl

/-- `triangleSumMatroid I` is finitary for every index type `I`. -/
instance instFinitaryTriangleSumMatroid (I : Type u) : (triangleSumMatroid I).Finitary := by
  rw [triangleSumMatroid_def]; infer_instance

/-- `triangleSumMatroid I` is a binary matroid for every index type `I`. -/
theorem isBinary_triangleSumMatroid (I : Type u) : (triangleSumMatroid I).IsBinary := by
  rw [isBinary_iff, triangleSumMatroid_def]
  exact vectorMatroid_isRepresentableOver (ZMod 2) (triangleSumVec I) univ

/-- `triangleSumMatroid I` is loopless for every index type `I`. -/
theorem loopless_triangleSumMatroid (I : Type u) : (triangleSumMatroid I).Loopless := by
  rw [loopless_iff_forall_isNonloop]
  intro p _
  rw [← indep_singleton, triangleSumMatroid_def, vectorMatroid_indep_iff]
  refine ⟨subset_univ _, linearIndependent_iff'.mpr fun s g hsum x₀ hx₀ ↦ ?_⟩
  have hs_eq : s = {x₀} := by
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim x x₀, fun h ↦ h ▸ hx₀⟩
  rw [hs_eq, Finset.sum_singleton] at hsum
  have hx₀p : x₀.1 = p := x₀.2
  have heval : g x₀ • triangleBaseVec p.2 = 0 := by
    have h := DFunLike.congr_fun hsum p.1
    simpa [triangleSumVec_def, hx₀p] using h
  by_contra hne
  have hg1 : g x₀ = 1 := by
    generalize g x₀ = v at hne
    fin_cases v
    · exact (hne rfl).elim
    · rfl
  rw [hg1, one_smul] at heval
  exact triangleBaseVec_ne_zero p.2 heval

/-- Each fiber `Prod.mk i '' univ = {(i, 0), (i, 1), (i, 2)}` is a circuit of
`triangleSumMatroid I`. -/
theorem isCircuit_fiber_triangleSumMatroid (I : Type u) (i : I) :
    (triangleSumMatroid I).IsCircuit (Prod.mk i '' (univ : Set (Fin 3))) := by
  classical
  let Ti : Set (I × Fin 3) := Prod.mk i '' (univ : Set (Fin 3))
  rw [isCircuit_iff_forall_ssubset]
  refine ⟨dep_iff.mpr ⟨fun hind ↦ ?_, subset_univ _⟩, fun D hD ↦ ?_⟩
  · rw [triangleSumMatroid_def, vectorMatroid_indep_iff] at hind
    let x₀ : Ti := ⟨(i, 0), 0, trivial, rfl⟩
    let x₁ : Ti := ⟨(i, 1), 1, trivial, rfl⟩
    let x₂ : Ti := ⟨(i, 2), 2, trivial, rfl⟩
    have h01 : x₀ ≠ x₁ := fun h ↦ by simpa [x₀, x₁] using congrArg Subtype.val h
    have h02 : x₀ ≠ x₂ := fun h ↦ by simpa [x₀, x₂] using congrArg Subtype.val h
    have h12 : x₁ ≠ x₂ := fun h ↦ by simpa [x₁, x₂] using congrArg Subtype.val h
    let s : Finset Ti := {x₀, x₁, x₂}
    have hsum : ∑ x ∈ s, (1 : ZMod 2) • triangleSumVec I x.1 = 0 := by
      simp only [one_smul, s]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      change Finsupp.single i (triangleBaseVec 0) +
        (Finsupp.single i (triangleBaseVec 1) + Finsupp.single i (triangleBaseVec 2)) = 0
      rw [← Finsupp.single_add, ← Finsupp.single_add]
      have hvec : triangleBaseVec 0 + (triangleBaseVec 1 + triangleBaseVec 2) = 0 := by decide
      rw [hvec, Finsupp.single_zero]
    exact one_ne_zero (linearIndependent_iff'.mp hind.2 s (fun _ ↦ 1) hsum x₀ (by simp [s]))
  · obtain ⟨y, hyTi, hyD⟩ := exists_of_ssubset hD
    obtain ⟨k₀, _, rfl⟩ := hyTi
    rw [triangleSumMatroid_def, vectorMatroid_indep_iff]
    refine ⟨subset_univ _, ?_⟩
    let f : D → ({k₀}ᶜ : Set (Fin 3)) := fun z ↦
      ⟨z.1.2, fun hk ↦ by
        obtain ⟨k, _, hkz⟩ := hD.subset z.2
        have hi_eq : z.1.1 = i := (Prod.mk.inj hkz).1.symm
        have hk_eq : z.1 = (i, k₀) := Prod.ext hi_eq hk
        exact hyD (hk_eq ▸ z.2)⟩
    have hf_inj : Injective f := by
      intro z₁ z₂ heq
      obtain ⟨_, _, hz₁⟩ := hD.subset z₁.2
      obtain ⟨_, _, hz₂⟩ := hD.subset z₂.2
      have hi₁ : z₁.1.1 = i := (Prod.mk.inj hz₁).1.symm
      have hi₂ : z₂.1.1 = i := (Prod.mk.inj hz₂).1.symm
      exact Subtype.ext (Prod.ext (hi₁.trans hi₂.symm) (congrArg Subtype.val heq))
    let L : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (I →₀ ZMod 2 × ZMod 2) := Finsupp.lsingle i
    have hL_ker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr (Finsupp.single_injective i)
    have hcomp : (fun z : D ↦ triangleSumVec I z.1) =
        L ∘ (fun k : ({k₀}ᶜ : Set (Fin 3)) ↦ triangleBaseVec k.1) ∘ f := by
      funext z
      obtain ⟨_, _, hz⟩ := hD.subset z.2
      have hi_z : z.1.1 = i := (Prod.mk.inj hz).1.symm
      simp [L, f, triangleSumVec_def, hi_z]
    rw [hcomp, LinearMap.linearIndependent_iff L hL_ker]
    exact (triangleBaseVec_linearIndependent_compl k₀).comp f hf_inj

/-- The fiber partition `{Prod.mk i '' univ | i : I}` is a perfect matching of
`triangleSumMatroid I`. -/
theorem isPerfectMatching_range_fiber_triangleSumMatroid (I : Type u) :
    IsPerfectMatching (triangleSumMatroid I)
      (range fun i : I ↦ Prod.mk i '' (univ : Set (Fin 3))) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact isCircuit_fiber_triangleSumMatroid I i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    change Disjoint _ _
    rw [disjoint_left]
    rintro _ ⟨k₁, _, rfl⟩ ⟨k₂, _, hEq⟩
    exact hne (by rw [(Prod.mk.inj hEq).1])
  · ext ⟨i, k⟩
    simp only [mem_sUnion, mem_range, exists_exists_eq_and, triangleSumMatroid_ground, mem_univ,
      iff_true]
    exact ⟨i, k, trivial, rfl⟩

/-- `triangleSumMatroid I` is matchable for every index type `I`. -/
theorem isMatchable_triangleSumMatroid (I : Type u) : IsMatchable (triangleSumMatroid I) :=
  ⟨_, isPerfectMatching_range_fiber_triangleSumMatroid I⟩

/-- `triangleSumMatroid I` is finite matching extendable for every index type `I`. -/
theorem isFiniteMatchingExtendable_triangleSumMatroid (I : Type u) :
    IsFiniteMatchingExtendable (triangleSumMatroid I) :=
  (isFiniteMatchingExtendable_iff_isMatchable_of_isBinary (isBinary_triangleSumMatroid I)).mpr
    (isMatchable_triangleSumMatroid I)

/-- **Uncountable Intended-Domain Witness (universe-polymorphic)**: in every universe `u`, there
exists an uncountable loopless finitary matroid that is both finite matching extendable and
matchable. -/
theorem exists_uncountable_loopless_isFiniteMatchingExtendable :
    ∃ (α : Type u) (M : Matroid α) (_ : M.Finitary),
      M.Loopless ∧ Cardinal.aleph0 < #M.E ∧ IsFiniteMatchingExtendable M ∧ IsMatchable M := by
  let I : Type u := (Cardinal.aleph.{u} 1).ord.ToType
  let M : Matroid (I × Fin 3) := triangleSumMatroid I
  have hI_card : #I = Cardinal.aleph.{u} 1 := by
    dsimp only [I]
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hE_unc : Cardinal.aleph0 < #M.E := by
    rw [triangleSumMatroid_ground, Cardinal.mk_univ, Cardinal.mk_prod, Cardinal.lift_uzero,
      hI_card, Cardinal.mk_fin, Cardinal.lift_natCast]
    have h1 : Cardinal.aleph.{u} 1 ≤ Cardinal.aleph.{u} 1 * 3 := by
      simpa using mul_le_mul' (le_refl (Cardinal.aleph.{u} 1))
        (by norm_num : (1 : Cardinal.{u}) ≤ 3)
    exact Cardinal.aleph0_lt_aleph_one.trans_le h1
  exact ⟨I × Fin 3, M, inferInstance, loopless_triangleSumMatroid I, hE_unc,
    isFiniteMatchingExtendable_triangleSumMatroid I, isMatchable_triangleSumMatroid I⟩

/-- **Uncountable Intended-Domain Witness (`Type`)**: concrete `Type 0` specialization via
`(Cardinal.aleph 1).ord.ToType × Fin 3`. -/
theorem exists_uncountable_loopless_isFiniteMatchingExtendable_type :
    ∃ (α : Type) (M : Matroid α) (_ : M.Finitary),
      M.Loopless ∧ Cardinal.aleph0 < #M.E ∧ IsFiniteMatchingExtendable M ∧ IsMatchable M :=
  exists_uncountable_loopless_isFiniteMatchingExtendable.{0}

/-- Positive finite benchmark: the triangle uniform matroid `unif 2 3` ($U_{2,3}$) is finite
matching extendable and matchable. -/
theorem isFiniteMatchingExtendable_unif_two_three :
    IsFiniteMatchingExtendable (unif 2 3) ∧ IsMatchable (unif 2 3) := by
  have hbin : (unif 2 3).IsBinary := isBinary_unif_two_three
  have hmatch : IsMatchable (unif 2 3) := by
    refine ⟨{univ}, isMatching_singleton_iff.mpr ?_, by simp⟩
    rw [unif_isCircuit_iff, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  exact ⟨(isFiniteMatchingExtendable_iff_isMatchable_of_isBinary hbin).mpr hmatch, hmatch⟩

/-- Negative sharpness benchmark: `unif 1 3` ($U_{1,3}$, three parallel elements) is loopless and
coloop-free, yet neither finite matching extendable nor matchable. -/
theorem not_isFiniteMatchingExtendable_unif_one_three :
    ¬ IsFiniteMatchingExtendable (unif 1 3) ∧ ¬ IsMatchable (unif 1 3) := by
  have hC01 : (unif 1 3).IsCircuit ({0, 1} : Set (Fin 3)) := by
    rw [unif_isCircuit_iff]
    have hcard : ({0, 1} : Set (Fin 3)).ncard = 2 := by
      rw [ncard_pair (by decide)]
    rw [← (Set.toFinite _).cast_ncard_eq, hcard]
    rfl
  have hnot_fme : ¬ IsFiniteMatchingExtendable (unif 1 3) := by
    intro hfme
    have h2 : (2 : Fin 3) ∈ (unif 1 3).E \ ⋃₀ ({{(0 : Fin 3), 1}} : Set (Set (Fin 3))) := by
      simp
    obtain ⟨C, hC, _, hCsub⟩ :=
      hfme (finite_singleton _) (isMatching_singleton_iff.mpr hC01) h2
    have hC_card : C.encard = 2 := unif_isCircuit_iff.mp hC
    have hsub2 : C ⊆ ({2} : Set (Fin 3)) := by
      intro x hx
      have hx2 : x ∉ ({{(0 : Fin 3), 1}} : Set (Set (Fin 3))).sUnion := (hCsub hx).2
      simp only [sUnion_singleton, mem_insert_iff, mem_singleton_iff, not_or] at hx2
      fin_cases x
      · exact (hx2.1 rfl).elim
      · exact (hx2.2 rfl).elim
      · rfl
    have hle : C.encard ≤ ({2} : Set (Fin 3)).encard := encard_le_encard hsub2
    rw [hC_card, encard_singleton] at hle
    exact absurd hle (by decide)
  have hnot_match : ¬ IsMatchable (unif 1 3) := by
    intro ⟨𝒜, h𝒜, hUA⟩
    have h0E : (0 : Fin 3) ∈ ⋃₀ 𝒜 := by rw [hUA]; simp
    obtain ⟨C₁, hC₁𝒜, h0C₁⟩ := mem_sUnion.mp h0E
    have hC₁_card : C₁.encard = 2 := unif_isCircuit_iff.mp (h𝒜.1 C₁ hC₁𝒜)
    have hnot_univ : C₁ ≠ (univ : Set (Fin 3)) := by
      intro hEq
      rw [hEq, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hC₁_card
      exact absurd hC₁_card (by decide)
    obtain ⟨x, _, hxC₁⟩ := not_subset.mp (fun h ↦ hnot_univ (Subset.antisymm (subset_univ _) h))
    have hxU : x ∈ ⋃₀ 𝒜 := by rw [hUA]; simp
    obtain ⟨C₂, hC₂𝒜, hxC₂⟩ := mem_sUnion.mp hxU
    have hne12 : C₁ ≠ C₂ := fun h ↦ hxC₁ (h ▸ hxC₂)
    have hdisj : Disjoint C₁ C₂ := h𝒜.2 hC₁𝒜 hC₂𝒜 hne12
    have hC₂_card : C₂.encard = 2 := unif_isCircuit_iff.mp (h𝒜.1 C₂ hC₂𝒜)
    have hunion_card : (C₁ ∪ C₂).encard = 4 := by
      rw [encard_union_eq hdisj, hC₁_card, hC₂_card]; rfl
    have hle : (C₁ ∪ C₂).encard ≤ (univ : Set (Fin 3)).encard := encard_le_encard (subset_univ _)
    rw [hunion_card, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
    exact absurd hle (by decide)
  exact ⟨hnot_fme, hnot_match⟩

end Witnesses

end Papers.arxiv_2406_12811
