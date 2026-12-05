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

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.SetTheory.CumulativeHierarchy.ElementaryChain
public import Papers.arxiv_2406_12811.ZFCoding

import PaperLib.Combinatorics.SignedMatroid.MatroidLemmas

/-!
# A Laviolette Theorem for Finitary Matroids

This module formalizes Laviolette's decomposition theorem for finitary matroids over arbitrary
infinite cardinals `lam`:

1. **Cocircuit faithfulness and faithful partitions**: a subset `F ⊆ M.E` is `lam`-cocircuit
   faithful (`IsCocircuitFaithful`) if every cocircuit `D` of the restriction `M ↾ F` of
   cardinality `#D < lam` is a cocircuit of `M`. A set-family partition `ℱ`
   (`IsCocircuitFaithfulPartition`) or indexed partition `F : ι → Set α`
   (`IsIndexedCocircuitFaithfulPartition`) of `M.E` is `lam`-cocircuit faithful if each
   piece has cardinality at most `lam`, each piece is `lam`-cocircuit faithful in `M`, and every
   cocircuit of `M` of cardinality at most `lam` is contained in some piece.
2. **Elementary-submodel cocircuit dichotomy**: for any finitary matroid `M` encoded in an
   elementary submodel `ℰ ≺ H_ Θ` with `ℰ.card.ord.toZFSet ⊆ ℰ`, every cocircuit `D` of `M`
   meeting `c.decodeSet ℰ` either satisfies `D ⊆ c.decodeSet ℰ` (which holds whenever
   `#D ≤ ℰ.card`) or satisfies `ℰ.card < #D` and `#↥(D ∩ c.decodeSet ℰ) = ℰ.card`.
3. **Continuous-chain slice faithfulness and Laviolette's theorem**: along a continuous elementary
   chain `ℰ` of length `(#M.E).ord` seeded by `c.encodeMatroid` with step parameter `lam ≥ ℵ₀`,
   every successor slice `F ξ = c.decodeSet (ℰ (ξ + 1) \ ℰ ξ)` is `(ℰ (ξ + 1)).card`-cocircuit
   faithful in `M`, and every cocircuit `D` of `M` with `#D ≤ lam` lies inside a single slice
   `F ξ`. Transfinite induction on `#M.E` yields a `lam`-cocircuit faithful partition for every
   finitary matroid `M` and every infinite cardinal `lam`.
4. **Uncountable finitary benchmark**: the direct sum `alephOneTriangleSumMatroid` of `ℵ₁` copies
   of the triangle matroid `unif 2 3` on `(Ordinal.omega 1 : Ordinal.{0}).ToType × Fin 3` is an
   explicit uncountable finitary matroid (`#M.E = ℵ₁`) possessing `2`-element cocircuits and an
   `ℵ₀`-cocircuit faithful partition.

## Main declarations

* `IsCocircuitFaithful`, `isCocircuitFaithful_def`, `isCocircuitFaithful_iff`,
  `IsCocircuitFaithful.of_le`, `IsCocircuitFaithful.trans_restrict`, `isCocircuitFaithful_ground`,
  `isCocircuitFaithful_empty`: `lam`-cocircuit faithful subsets and closure under monotonicity and
  iterated restriction.
* `IsCocircuitFaithfulPartition`, `isCocircuitFaithfulPartition_def`,
  `isCocircuitFaithfulPartition_iff`, `IsIndexedCocircuitFaithfulPartition`,
  `isIndexedCocircuitFaithfulPartition_def`, `isIndexedCocircuitFaithfulPartition_iff`,
  `exists_isCocircuitFaithfulPartition_iff_exists_indexed`: set-family and indexed
  `lam`-cocircuit faithful partitions and their equivalence.
* `laviolette_key_of_encodeFamily_circuits_mem`, `laviolette_key_or_of_isElementarySubmodel`,
  `laviolette_key_of_isElementarySubmodel`: elementary-submodel cocircuit dichotomy for finitary
  matroids.
* `isCocircuitFaithful_decodeSet_succ_sdiff_of_chain`,
  `exists_lt_ord_subset_decodeSet_succ_sdiff_of_chain`: successor-slice cocircuit faithfulness and
  small-cocircuit containment along continuous elementary chains.
* `exists_isCocircuitFaithfulPartition`, `exists_isIndexedCocircuitFaithfulPartition`: Laviolette's
  theorem for finitary matroids.
* `alephOneTriangleSumMatroid`, `instFinitaryAlephOneTriangleSumMatroid`,
  `mk_ground_alephOneTriangleSumMatroid`, `isCocircuit_pair_alephOneTriangleSumMatroid`,
  `exists_uncountable_finitary_isCocircuitFaithfulPartition_aleph0`: explicit uncountable finitary
  matroid witness for `ℵ₀`-cocircuit faithful partitions.

## Source correspondence

* `sec: Lavio` (`IsCocircuitFaithful`, `IsCocircuitFaithfulPartition`,
  `IsIndexedCocircuitFaithfulPartition`, `exists_isCocircuitFaithfulPartition_iff_exists_indexed`)
* `lem: Laviolette key` (`laviolette_key_of_encodeFamily_circuits_mem`,
  `laviolette_key_or_of_isElementarySubmodel`, `laviolette_key_of_isElementarySubmodel`)
* `thm: finitary matroid Lavio` (`isCocircuitFaithful_decodeSet_succ_sdiff_of_chain`,
  `exists_lt_ord_subset_decodeSet_succ_sdiff_of_chain`, `exists_isCocircuitFaithfulPartition`,
  `exists_isIndexedCocircuitFaithfulPartition`,
  `exists_uncountable_finitary_isCocircuitFaithfulPartition_aleph0`)

## Formalization Notes

None.
-/

public section

universe u

open Matroid Set Function
open scoped Cardinal ZFSet

namespace Papers.arxiv_2406_12811

/-! ### 1. Cocircuit faithfulness and cocircuit-faithful partitions -/

section Definitions

variable {α : Type u}

/-- A subset `F ⊆ M.E` is `lam`-cocircuit faithful in `M` if every cocircuit `D` of the
restriction `M ↾ F` of cardinality `#D < lam` is also a cocircuit of `M`. -/
def IsCocircuitFaithful (M : Matroid α) (lam : Cardinal.{u}) (F : Set α) : Prop :=
  F ⊆ M.E ∧ ∀ ⦃D : Set α⦄, (M ↾ F).IsCocircuit D → #D < lam → M.IsCocircuit D

/-- Unfolding equation for `IsCocircuitFaithful`. -/
theorem isCocircuitFaithful_def (M : Matroid α) (lam : Cardinal.{u}) (F : Set α) :
    IsCocircuitFaithful M lam F =
      (F ⊆ M.E ∧ ∀ ⦃D : Set α⦄, (M ↾ F).IsCocircuit D → #D < lam → M.IsCocircuit D) := by
  rfl

@[simp, grind =]
theorem isCocircuitFaithful_iff {M : Matroid α} {lam : Cardinal.{u}} {F : Set α} :
    IsCocircuitFaithful M lam F ↔
      F ⊆ M.E ∧ ∀ ⦃D : Set α⦄, (M ↾ F).IsCocircuit D → #D < lam → M.IsCocircuit D := Iff.rfl

/-- Every `lam`-cocircuit faithful subset of `M` is contained in `M.E`. -/
theorem IsCocircuitFaithful.subset_ground {M : Matroid α} {lam : Cardinal.{u}} {F : Set α}
    (h : IsCocircuitFaithful M lam F) : F ⊆ M.E := h.1

/-- Every cocircuit of `M ↾ F` of size strictly below `lam` is a cocircuit of `M` when `F` is
`lam`-cocircuit faithful. -/
theorem IsCocircuitFaithful.isCocircuit {M : Matroid α} {lam : Cardinal.{u}} {F D : Set α}
    (h : IsCocircuitFaithful M lam F) (hD : (M ↾ F).IsCocircuit D) (hcard : #D < lam) :
    M.IsCocircuit D := h.2 hD hcard

/-- Monotonicity of cocircuit faithfulness in the cardinal bound: if `F` is `lam₂`-cocircuit
faithful in `M` and `lam₁ ≤ lam₂`, then `F` is `lam₁`-cocircuit faithful in `M`. -/
theorem IsCocircuitFaithful.of_le {M : Matroid α} {lam₁ lam₂ : Cardinal.{u}} {F : Set α}
    (h : IsCocircuitFaithful M lam₂ F) (hle : lam₁ ≤ lam₂) :
    IsCocircuitFaithful M lam₁ F :=
  ⟨h.1, fun _ hD hlt ↦ h.2 hD (hlt.trans_le hle)⟩

/-- Transitivity of cocircuit faithfulness across restriction: if `F` is `lam`-cocircuit faithful
in `M` and `G` is `lam`-cocircuit faithful in `M ↾ F`, then `G` is `lam`-cocircuit faithful in `M`.
-/
theorem IsCocircuitFaithful.trans_restrict {M : Matroid α} {lam : Cardinal.{u}} {F G : Set α}
    (hF : IsCocircuitFaithful M lam F) (hG : IsCocircuitFaithful (M ↾ F) lam G) :
    IsCocircuitFaithful M lam G := by
  have hGF : G ⊆ F := hG.1
  refine ⟨hGF.trans hF.1, fun D hD hlt ↦ hF.2 (hG.2 ?_ hlt) hlt⟩
  rwa [M.restrict_restrict_eq hGF]

/-- The ground set `M.E` is `lam`-cocircuit faithful in `M` for every cardinal `lam`. -/
theorem isCocircuitFaithful_ground (M : Matroid α) (lam : Cardinal.{u}) :
    IsCocircuitFaithful M lam M.E := by
  refine ⟨Subset.rfl, fun D hD _ ↦ ?_⟩
  rwa [M.restrict_ground_eq_self] at hD

/-- The empty set `∅` is `lam`-cocircuit faithful in `M` for every cardinal `lam`. -/
theorem isCocircuitFaithful_empty (M : Matroid α) (lam : Cardinal.{u}) :
    IsCocircuitFaithful M lam ∅ :=
  ⟨empty_subset _, fun _ hD _ ↦
    (notMem_empty _ (hD.subset_ground hD.nonempty.some_mem)).elim⟩

/-- A set family `ℱ : Set (Set α)` is a `lam`-cocircuit faithful partition of `M` if its members
are pairwise disjoint with union `M.E`, every `F ∈ ℱ` has `#F ≤ lam` and is `lam`-cocircuit
faithful in `M`, and every cocircuit `D` of `M` with `#D ≤ lam` is contained in some `F ∈ ℱ`. -/
def IsCocircuitFaithfulPartition (M : Matroid α) (lam : Cardinal.{u})
    (ℱ : Set (Set α)) : Prop :=
  ℱ.PairwiseDisjoint id ∧
  ⋃₀ ℱ = M.E ∧
  (∀ F ∈ ℱ, #F ≤ lam) ∧
  (∀ F ∈ ℱ, IsCocircuitFaithful M lam F) ∧
  (∀ ⦃D : Set α⦄, M.IsCocircuit D → #D ≤ lam → ∃ F ∈ ℱ, D ⊆ F)

/-- Unfolding equation for `IsCocircuitFaithfulPartition`. -/
theorem isCocircuitFaithfulPartition_def (M : Matroid α) (lam : Cardinal.{u})
    (ℱ : Set (Set α)) :
    IsCocircuitFaithfulPartition M lam ℱ =
      (ℱ.PairwiseDisjoint id ∧
      ⋃₀ ℱ = M.E ∧
      (∀ F ∈ ℱ, #F ≤ lam) ∧
      (∀ F ∈ ℱ, IsCocircuitFaithful M lam F) ∧
      (∀ ⦃D : Set α⦄, M.IsCocircuit D → #D ≤ lam → ∃ F ∈ ℱ, D ⊆ F)) := by
  rfl

@[simp, grind =]
theorem isCocircuitFaithfulPartition_iff {M : Matroid α} {lam : Cardinal.{u}}
    {ℱ : Set (Set α)} :
    IsCocircuitFaithfulPartition M lam ℱ ↔
      ℱ.PairwiseDisjoint id ∧
      ⋃₀ ℱ = M.E ∧
      (∀ F ∈ ℱ, #F ≤ lam) ∧
      (∀ F ∈ ℱ, IsCocircuitFaithful M lam F) ∧
      (∀ ⦃D : Set α⦄, M.IsCocircuit D → #D ≤ lam → ∃ F ∈ ℱ, D ⊆ F) := Iff.rfl

/-- An indexed family `F : ι → Set α` is a `lam`-cocircuit faithful partition of `M` if the pieces
`F i` are pairwise disjoint with union `M.E`, each `F i` has `#(F i) ≤ lam` and is `lam`-cocircuit
faithful in `M`, and every cocircuit `D` of `M` with `#D ≤ lam` is contained in some `F i`. -/
def IsIndexedCocircuitFaithfulPartition (M : Matroid α) (lam : Cardinal.{u})
    {ι : Type u} (F : ι → Set α) : Prop :=
  Pairwise (Disjoint on F) ∧
  (⋃ i, F i) = M.E ∧
  (∀ i, #(F i) ≤ lam) ∧
  (∀ i, IsCocircuitFaithful M lam (F i)) ∧
  (∀ ⦃D : Set α⦄, M.IsCocircuit D → #D ≤ lam → ∃ i, D ⊆ F i)

/-- Unfolding equation for `IsIndexedCocircuitFaithfulPartition`. -/
theorem isIndexedCocircuitFaithfulPartition_def (M : Matroid α) (lam : Cardinal.{u})
    {ι : Type u} (F : ι → Set α) :
    IsIndexedCocircuitFaithfulPartition M lam F =
      (Pairwise (Disjoint on F) ∧
      (⋃ i, F i) = M.E ∧
      (∀ i, #(F i) ≤ lam) ∧
      (∀ i, IsCocircuitFaithful M lam (F i)) ∧
      (∀ ⦃D : Set α⦄, M.IsCocircuit D → #D ≤ lam → ∃ i, D ⊆ F i)) := by
  rfl

@[simp, grind =]
theorem isIndexedCocircuitFaithfulPartition_iff {M : Matroid α} {lam : Cardinal.{u}}
    {ι : Type u} {F : ι → Set α} :
    IsIndexedCocircuitFaithfulPartition M lam F ↔
      Pairwise (Disjoint on F) ∧
      (⋃ i, F i) = M.E ∧
      (∀ i, #(F i) ≤ lam) ∧
      (∀ i, IsCocircuitFaithful M lam (F i)) ∧
      (∀ ⦃D : Set α⦄, M.IsCocircuit D → #D ≤ lam → ∃ i, D ⊆ F i) := Iff.rfl

/-- The range `Set.range F` of an indexed `lam`-cocircuit faithful partition `F` is a set-family
`lam`-cocircuit faithful partition. -/
theorem IsIndexedCocircuitFaithfulPartition.isCocircuitFaithfulPartition_range
    {M : Matroid α} {lam : Cardinal.{u}} {ι : Type u} {F : ι → Set α}
    (h : IsIndexedCocircuitFaithfulPartition M lam F) :
    IsCocircuitFaithfulPartition M lam (range F) := by
  obtain ⟨hdisj, hunion, hcard, hfaith, hcov⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdisj (fun hij ↦ hne (congrArg F hij))
  · rw [sUnion_range, hunion]
  · rintro _ ⟨i, rfl⟩; exact hcard i
  · rintro _ ⟨i, rfl⟩; exact hfaith i
  · intro D hD hDcard
    obtain ⟨i, hi⟩ := hcov hD hDcard
    exact ⟨F i, mem_range_self i, hi⟩

/-- Coercing a set-family `lam`-cocircuit faithful partition `ℱ` to `ℱ → Set α` yields an indexed
`lam`-cocircuit faithful partition. -/
theorem IsCocircuitFaithfulPartition.isIndexedCocircuitFaithfulPartition_coe
    {M : Matroid α} {lam : Cardinal.{u}} {ℱ : Set (Set α)}
    (h : IsCocircuitFaithfulPartition M lam ℱ) :
    IsIndexedCocircuitFaithfulPartition M lam (Subtype.val : ℱ → Set α) := by
  obtain ⟨hdisj, hunion, hcard, hfaith, hcov⟩ := h
  refine ⟨fun i j hij ↦ hdisj i.2 j.2 (Subtype.val_injective.ne hij), ?_,
    fun i ↦ hcard i.1 i.2, fun i ↦ hfaith i.1 i.2, fun D hD hDcard ↦ ?_⟩
  · rw [← sUnion_eq_iUnion, hunion]
  · obtain ⟨F, hF, hDF⟩ := hcov hD hDcard
    exact ⟨⟨F, hF⟩, hDF⟩

/-- Existence of a set-family `lam`-cocircuit faithful partition is equivalent to existence of an
indexed `lam`-cocircuit faithful partition. -/
theorem exists_isCocircuitFaithfulPartition_iff_exists_indexed
    (M : Matroid α) (lam : Cardinal.{u}) :
    (∃ ℱ : Set (Set α), IsCocircuitFaithfulPartition M lam ℱ) ↔
      ∃ (ι : Type u) (F : ι → Set α), IsIndexedCocircuitFaithfulPartition M lam F :=
  ⟨fun ⟨ℱ, hℱ⟩ ↦ ⟨ℱ, Subtype.val, hℱ.isIndexedCocircuitFaithfulPartition_coe⟩,
    fun ⟨_, _, hF⟩ ↦ ⟨range _, hF.isCocircuitFaithfulPartition_range⟩⟩

end Definitions

/-! ### 2. Elementary-submodel cocircuit dichotomy -/

section LavioletteKey

variable {α : Type u}

private lemma card_le_mk_of_pairwiseDisjoint_decodeSet {E S : Set α} (c : GroundZFCoding E)
    {𝒲 : ZFSet.{u}} (hsub : ∀ X ∈ 𝒲, X ⊆ c.groundZF)
    (hdisj : ZFSet.IsPairwiseDisjointZFSet 𝒲)
    (hmeet : ∀ X ∈ 𝒲, (c.decodeSet X ∩ S).Nonempty) :
    𝒲.card ≤ #S := by
  have hex : ∀ x : 𝒲, ∃ a : S, (a : α) ∈ c.decodeSet x.1 := fun x ↦ by
    obtain ⟨a, haX, haS⟩ := hmeet x.1 x.2
    exact ⟨⟨a, haS⟩, haX⟩
  choose g hg using hex
  have hginj : Injective (fun x : 𝒲 ↦ ULift.up.{u + 1} (g x)) := fun x₁ x₂ heq ↦ by
    by_contra hne
    have hne_val : x₁.1 ≠ x₂.1 := Subtype.val_injective.ne hne
    have hdisj_decode : Disjoint (c.decodeSet x₁.1) (c.decodeSet x₂.1) :=
      (c.disjoint_decodeSet_iff_of_subset (hsub x₁.1 x₁.2)).2
        (ZFSet.isPairwiseDisjointZFSet_iff.1 hdisj x₁.1 x₁.2 x₂.1 x₂.2 hne_val)
    have hval : (g x₁ : α) = (g x₂ : α) := congrArg Subtype.val (ULift.up.inj heq)
    exact disjoint_left.1 hdisj_decode (hg x₁) (hval ▸ hg x₂)
  have hmk := Cardinal.mk_le_of_injective hginj
  rwa [ZFSet.cardinalMk_coe_sort, Cardinal.mk_uLift, Cardinal.lift_le] at hmk

/-- **Elementary-Submodel Cocircuit Dichotomy (circuit-family form)**: if `M` is finitary with
`M.E ⊆ E`, `c : GroundZFCoding E`, `ℰ ≺ H_ Θ` (`ℵ₀ ≤ Θ`) satisfies `ℰ.card.ord.toZFSet ⊆ ℰ`, and
the encoded circuit family `c.encodeFamily {C | M.IsCircuit C}` lies in `ℰ`, then every cocircuit
`D` of `M` meeting `c.decodeSet ℰ` satisfies either `D ⊆ c.decodeSet ℰ` or
`ℰ.card < #D ∧ #↥(D ∩ c.decodeSet ℰ) = ℰ.card`. -/
theorem laviolette_key_of_encodeFamily_circuits_mem {E : Set α} {M : Matroid α} [M.Finitary]
    (hME : M.E ⊆ E) (c : GroundZFCoding E) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {ℰ : ZFSet.{u}} (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ))
    (hcard : ℰ.card.ord.toZFSet ⊆ ℰ) (h𝒞 : c.encodeFamily {C | M.IsCircuit C} ∈ ℰ)
    {D : Set α} (hD : M.IsCocircuit D) (hne : (D ∩ c.decodeSet ℰ).Nonempty) :
    D ⊆ c.decodeSet ℰ ∨ (ℰ.card < #D ∧ #↥(D ∩ c.decodeSet ℰ) = ℰ.card) := by
  by_cases hsub : D ⊆ c.decodeSet ℰ
  · exact Or.inl hsub
  · right
    obtain ⟨e, heD, heℰ⟩ := hne
    obtain ⟨f, hfD, hfℰ⟩ : ∃ f, f ∈ D ∧ f ∉ c.decodeSet ℰ := not_subset.1 hsub
    have hef : e ≠ f := fun h ↦ hfℰ (h ▸ heℰ)
    obtain ⟨C, hC, hCD⟩ := hD.exists_isCircuit_inter_eq_pair heD hfD hef
    have hCE : C ⊆ E := hC.subset_ground.trans hME
    let F : Set α := C ∩ c.decodeSet ℰ
    have hFE : F ⊆ E := inter_subset_left.trans hCE
    have hF_fin : F.Finite := hC.finite.subset inter_subset_left
    have hF_mem : c.encodeSet F ∈ ℰ :=
      hℰ.mem_of_subset_of_card_lt_aleph0 hΘ
        ((c.encodeSet_subset_iff_of_subset hFE).2 inter_subset_right)
        ((c.card_encodeSet_lt_aleph0_iff_of_subset hFE).2 hF_fin)
    let 𝒞_z : ZFSet.{u} := c.encodeFamily {C' | M.IsCircuit C'}
    let 𝒳 : ZFSet.{u} := ZFSet.sdiffExtFamily 𝒞_z (c.encodeSet F)
    have h𝒳_mem : 𝒳 ∈ ℰ := hℰ.sdiffExtFamily_mem hΘ h𝒞 hF_mem
    have h𝒳_char : ∀ X ∈ 𝒳, ∃ C', M.IsCircuit C' ∧ F ⊆ C' ∧ X = c.encodeSet (C' \ F) := by
      intro X hX
      obtain ⟨W, hW, hFW, rfl⟩ := ZFSet.mem_sdiffExtFamily_iff.1 hX
      obtain ⟨C', hC', hC'E, rfl⟩ := c.mem_encodeFamily_iff.1 hW
      exact ⟨C', hC', (c.encodeSet_subset_encodeSet_iff_of_subset hFE hC'E).1 hFW,
        (c.encodeSet_sdiff C' F).symm⟩
    have h𝒳_ground : ∀ X ∈ 𝒳, X ⊆ c.groundZF := fun X hX ↦ by
      obtain ⟨C', _, _, rfl⟩ := h𝒳_char X hX
      exact c.encodeSet_subset_groundZF (C' \ F)
    have h𝒳_ctbl : ∀ X ∈ 𝒳, X.card ≤ Cardinal.aleph0 := fun X hX ↦ by
      obtain ⟨C', hC', _, rfl⟩ := h𝒳_char X hX
      have hC'sdiff_E : C' \ F ⊆ E := sdiff_subset.trans (hC'.subset_ground.trans hME)
      exact ((c.card_encodeSet_lt_aleph0_iff_of_subset hC'sdiff_E).2 hC'.finite.sdiff).le
    have h𝒳_meet : ∀ X ∈ 𝒳, (c.decodeSet X ∩ D).Nonempty := fun X hX ↦ by
      obtain ⟨C', hC', hFC', rfl⟩ := h𝒳_char X hX
      have hC'sdiff_E : C' \ F ⊆ E := sdiff_subset.trans (hC'.subset_ground.trans hME)
      rw [c.decodeSet_encodeSet_of_subset hC'sdiff_E]
      by_contra! hemp
      refine hC'.inter_isCocircuit_ne_singleton hD (e := e) ?_
      have hFD : F ∩ D = {e} := by
        have hFD_eq : F ∩ D = (C ∩ D) ∩ c.decodeSet ℰ := by
          ext x; simp only [F, mem_inter_iff]; tauto
        rw [hFD_eq, hCD]
        ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hxef, hxℰ⟩ ↦ hxef.resolve_right (fun hxf ↦ hfℰ (hxf ▸ hxℰ)),
          fun hxe ↦ ⟨Or.inl hxe, hxe ▸ heℰ⟩⟩
      calc
        C' ∩ D = (F ∪ (C' \ F)) ∩ D := by rw [union_sdiff_cancel hFC']
        _ = (F ∩ D) ∪ ((C' \ F) ∩ D) := union_inter_distrib_right F (C' \ F) D
        _ = {e} := by rw [hFD, hemp, union_empty]
    have hfC : f ∈ C := (hCD.symm.subset (mem_insert_of_mem e (mem_singleton f))).1
    have hX₀_mem : c.encodeSet (C \ F) ∈ 𝒳 := by
      refine ZFSet.mem_sdiffExtFamily_iff.2 ⟨c.encodeSet C,
        (c.encodeSet_mem_encodeFamily_iff hCE).2 hC, c.encodeSet_mono inter_subset_left,
        c.encodeSet_sdiff C F⟩
    have hCsdiff_eq : C \ F = C \ c.decodeSet ℰ := by
      ext x; simp only [F, mem_sdiff, mem_inter_iff]; tauto
    have hX₀_ne : c.encodeSet (C \ F) ≠ ∅ := by
      intro hemp
      have hCF_emp : C \ F = ∅ :=
        (c.encodeSet_eq_empty_iff_of_subset (sdiff_subset.trans hCE)).1 hemp
      rw [hCsdiff_eq] at hCF_emp
      exact notMem_empty f (hCF_emp ▸ ⟨hfC, hfℰ⟩)
    have hX₀_disj : c.encodeSet (C \ F) ∩ ℰ = ∅ := by
      rw [hCsdiff_eq, c.encodeSet_inter_eq_empty_iff_disjoint_of_subset (sdiff_subset.trans hCE)]
      exact disjoint_sdiff_left
    obtain ⟨𝒴, h𝒴_mem, hmax⟩ := hℰ.exists_isMaximalPairwiseDisjoint_mem h𝒳_mem
    obtain ⟨hℰ_lt_𝒴, h𝒴_inter⟩ :=
      hℰ.card_lt_and_card_inter_eq_of_isMaximalPairwiseDisjoint hΘ hcard h𝒳_ctbl
        ⟨c.encodeSet (C \ F), hX₀_mem, hX₀_ne, hX₀_disj⟩ h𝒴_mem hmax
    have h𝒴_le_D : 𝒴.card ≤ #D :=
      card_le_mk_of_pairwiseDisjoint_decodeSet c
        (fun X hX ↦ h𝒳_ground X (hmax.1 hX)) hmax.2.1
        (fun X hX ↦ h𝒳_meet X (hmax.1 hX))
    refine ⟨hℰ_lt_𝒴.trans_le h𝒴_le_D, le_antisymm ?_ ?_⟩
    · calc
        #↥(D ∩ c.decodeSet ℰ) ≤ #(c.decodeSet ℰ) :=
          Cardinal.mk_subtype_mono inter_subset_right
        _ = (ℰ ∩ c.groundZF).card := c.mk_decodeSet ℰ
        _ ≤ ℰ.card := ZFSet.card_mono fun _ hz ↦ (ZFSet.mem_inter.1 hz).1
    · rw [← h𝒴_inter]
      refine card_le_mk_of_pairwiseDisjoint_decodeSet c
        (fun X hX ↦ h𝒳_ground X (hmax.1 (ZFSet.mem_inter.1 hX).1))
        (fun a ha b hb hab ↦
          hmax.2.1 a (ZFSet.mem_inter.1 ha).1 b (ZFSet.mem_inter.1 hb).1 hab)
        fun X hX ↦ ?_
      obtain ⟨hX𝒴, hXℰ⟩ := ZFSet.mem_inter.1 hX
      have hX_sub_ℰ : X ⊆ ℰ :=
        hℰ.subset_of_mem_of_card_le_aleph0 hΘ hXℰ (h𝒳_ctbl X (hmax.1 hX𝒴))
      obtain ⟨x, hxX, hxD⟩ := h𝒳_meet X (hmax.1 hX𝒴)
      exact ⟨x, hxX, hxD, c.decodeSet_mono hX_sub_ℰ hxX⟩

/-- **Disjunctive Elementary-Submodel Cocircuit Lemma**: if `M` is finitary, `ℰ ≺ H_ Θ`
(`ℵ₀ < Θ`) satisfies `ℰ.card.ord.toZFSet ⊆ ℰ`, and `c.encodeMatroid ∈ ℰ`, then every cocircuit `D`
of `M` meeting `c.decodeSet ℰ` satisfies either `D ⊆ c.decodeSet ℰ` or
`ℰ.card < #D ∧ #↥(D ∩ c.decodeSet ℰ) = ℰ.card`. -/
theorem laviolette_key_or_of_isElementarySubmodel {M : Matroid α} [M.Finitary]
    (c : GroundZFCoding M.E) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 < Θ) {ℰ : ZFSet.{u}}
    (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ)) (hcard : ℰ.card.ord.toZFSet ⊆ ℰ)
    (hM : c.encodeMatroid ∈ ℰ) {D : Set α} (hD : M.IsCocircuit D)
    (hne : (D ∩ c.decodeSet ℰ).Nonempty) :
    D ⊆ c.decodeSet ℰ ∨ (ℰ.card < #D ∧ #↥(D ∩ c.decodeSet ℰ) = ℰ.card) := by
  rw [c.encodeMatroid_def] at hM
  exact laviolette_key_of_encodeFamily_circuits_mem Subset.rfl c hΘ.le hℰ hcard
    (hℰ.snd_mem_of_kuratowskiPair_mem hΘ.le hM) hD hne

/-- **Elementary-Submodel Cocircuit Key Lemma**: if `M` is finitary, `ℰ ≺ H_ Θ` (`ℵ₀ < Θ`)
satisfies `ℰ.card.ord.toZFSet ⊆ ℰ`, and `c.encodeMatroid ∈ ℰ`, then for every cocircuit `D` of `M`
meeting `c.decodeSet ℰ`, `#D ≤ ℰ.card` implies `D ⊆ c.decodeSet ℰ` while `ℰ.card < #D` implies
`#↥(D ∩ c.decodeSet ℰ) = ℰ.card`. -/
theorem laviolette_key_of_isElementarySubmodel {M : Matroid α} [M.Finitary]
    (c : GroundZFCoding M.E) {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 < Θ) {ℰ : ZFSet.{u}}
    (hℰ : ZFSet.IsElementarySubmodel ℰ (H_ Θ)) (hcard : ℰ.card.ord.toZFSet ⊆ ℰ)
    (hM : c.encodeMatroid ∈ ℰ) {D : Set α} (hD : M.IsCocircuit D)
    (hne : (D ∩ c.decodeSet ℰ).Nonempty) :
    (#D ≤ ℰ.card → D ⊆ c.decodeSet ℰ) ∧ (ℰ.card < #D → #↥(D ∩ c.decodeSet ℰ) = ℰ.card) := by
  rcases laviolette_key_or_of_isElementarySubmodel c hΘ hℰ hcard hM hD hne with
    hsub | ⟨hlt, heq⟩
  · refine ⟨fun _ ↦ hsub, fun hgt ↦ ?_⟩
    have hle : #D ≤ ℰ.card :=
      (Cardinal.mk_subtype_mono hsub).trans
        ((c.mk_decodeSet ℰ).le.trans (ZFSet.card_mono fun _ hz ↦ (ZFSet.mem_inter.1 hz).1))
    exact (hgt.not_ge hle).elim
  · exact ⟨fun hle ↦ (hlt.not_ge hle).elim, fun _ ↦ heq⟩

end LavioletteKey

/-! ### 3. Continuous-chain slice faithfulness and Laviolette's theorem -/

section ChainAndTheorem

variable {α : Type u}

private lemma card_succ_mul_eq_of_one_le {ξ : Ordinal.{u}} {lam : Cardinal.{u}}
    (h1 : 1 ≤ ξ) (hlam : Cardinal.aleph0 ≤ lam) : (ξ + 1).card * lam = ξ.card * lam := by
  have h1c : (1 : Cardinal.{u}) ≤ ξ.card := by
    simpa [Ordinal.card_one] using Ordinal.card_le_card h1
  have hlam_le : lam ≤ ξ.card * lam := by simpa using mul_le_mul' h1c le_rfl
  rw [Ordinal.card_add, Ordinal.card_one, add_mul, one_mul,
    Cardinal.add_eq_max (hlam.trans hlam_le), max_eq_left hlam_le]

/-- **Slice Cocircuit Faithfulness**: along any continuous elementary chain `ℰ` of length
`(#M.E).ord` in `H_ Θ` (`ℵ₀ < Θ`) seeded by `c.encodeMatroid` with step cardinal `lam`
(`ℵ₀ ≤ lam < #M.E`), every successor slice `c.decodeSet (ℰ (ξ + 1) \ ℰ ξ)` (`ξ < (#M.E).ord`) is
`(ℰ (ξ + 1)).card`-cocircuit faithful in `M`. -/
theorem isCocircuitFaithful_decodeSet_succ_sdiff_of_chain {M : Matroid α} [M.Finitary]
    (c : GroundZFCoding M.E) {Θ lam : Cardinal.{u}} {ℰ : Ordinal.{u} → ZFSet.{u}}
    (hlam : Cardinal.aleph0 ≤ lam) (hlamκ : lam < #M.E) (hΘ : Cardinal.aleph0 < Θ)
    (hchain : ZFSet.IsContinuousElementaryChain Θ #M.E lam c.encodeMatroid ℰ)
    {ξ : Ordinal.{u}} (hξ : ξ < (#M.E).ord) :
    IsCocircuitFaithful M (ℰ (ξ + 1)).card (c.decodeSet (ℰ (ξ + 1) \ ℰ ξ)) := by
  obtain ⟨h0, helem, hmono, _, hseed, hstep, hcard_eq, hcard_sub⟩ := hchain
  have hκ_inf : Cardinal.aleph0 ≤ #M.E := hlam.trans hlamκ.le
  have hκ_lim : Order.IsSuccLimit (#M.E).ord := Cardinal.isSuccLimit_ord hκ_inf
  have hξ1_lt : ξ + 1 < (#M.E).ord := hκ_lim.add_one_lt hξ
  have h1_le_ξ1 : (1 : Ordinal.{u}) ≤ ξ + 1 :=
    le_add_of_nonneg_left (zero_le : (0 : Ordinal.{u}) ≤ ξ)
  have hℰ_succ : ZFSet.IsElementarySubmodel (ℰ (ξ + 1)) (H_ Θ) := helem (ξ + 1) h1_le_ξ1 hξ1_lt
  have hM_succ : c.encodeMatroid ∈ ℰ (ξ + 1) := hmono 1 (ξ + 1) h1_le_ξ1 hξ1_lt hseed
  have h𝒞_succ : c.encodeFamily {C | M.IsCircuit C} ∈ ℰ (ξ + 1) := by
    rw [c.encodeMatroid_def] at hM_succ
    exact hℰ_succ.snd_mem_of_kuratowskiPair_mem hΘ.le hM_succ
  have hℰξ_mem : ℰ ξ ∈ ℰ (ξ + 1) :=
    (hstep ξ hξ).2 (ZFSet.mem_union.2 (Or.inr (ZFSet.mem_singleton.2 rfl)))
  let Fξ : Set α := c.decodeSet (ℰ (ξ + 1) \ ℰ ξ)
  let M' : Matroid α := M ＼ c.decodeSet (ℰ ξ)
  have hFξ_sub_M' : Fξ ⊆ M'.E := by
    dsimp only [Fξ, M']
    rw [M.delete_ground, c.decodeSet_sdiff]
    exact sdiff_subset_sdiff (c.decodeSet_subset _) Subset.rfl
  have hrest_eq : M ↾ Fξ = M' ↾ Fξ := by
    dsimp only [M']
    rw [M.delete_eq_restrict]
    exact (M.restrict_restrict_eq (show Fξ ⊆ M.E \ c.decodeSet (ℰ ξ) from hFξ_sub_M')).symm
  refine ⟨c.decodeSet_subset _, fun D₀ hD₀ hD₀_lt ↦ ?_⟩
  have hD₀_M'rest : (M' ↾ Fξ).IsCocircuit D₀ := hrest_eq ▸ hD₀
  obtain ⟨D₁, hD₁, hD₀_eq_inter⟩ := hD₀_M'rest.exists_isCocircuit_inter_eq_of_restrict hFξ_sub_M'
  have hD₀_eq_D₁ : D₀ = D₁ ∩ c.decodeSet (ℰ (ξ + 1)) := by
    rw [hD₀_eq_inter]
    ext a
    simp only [Fξ, c.decodeSet_sdiff, mem_inter_iff, mem_sdiff]
    refine ⟨fun ⟨haD₁, ha1, _⟩ ↦ ⟨haD₁, ha1⟩, fun ⟨haD₁, ha1⟩ ↦ ⟨haD₁, ha1, ?_⟩⟩
    exact (hD₁.subset_ground haD₁).2
  have h𝒞_M' : c.encodeFamily {C | M'.IsCircuit C} ∈ ℰ (ξ + 1) := by
    dsimp only [M']
    rw [← c.encodeFamily_circuits_delete (ℰ ξ)]
    exact hℰ_succ.sep_disjoint_mem h𝒞_succ hℰξ_mem
  have hne₁ : (D₁ ∩ c.decodeSet (ℰ (ξ + 1))).Nonempty := hD₀_eq_D₁ ▸ hD₀.nonempty
  have hD₁_sub : D₁ ⊆ c.decodeSet (ℰ (ξ + 1)) := by
    rcases laviolette_key_of_encodeFamily_circuits_mem sdiff_subset c hΘ.le hℰ_succ
        (hcard_sub (ξ + 1) hξ1_lt) h𝒞_M' hD₁ hne₁ with hsub | ⟨_, heq⟩
    · exact hsub
    · rw [← hD₀_eq_D₁] at heq
      exact (hD₀_lt.ne heq).elim
  have hD₀_M' : M'.IsCocircuit D₀ := by
    rwa [hD₀_eq_D₁, inter_eq_self_of_subset_left hD₁_sub]
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · change (M ＼ c.decodeSet (ℰ 0)).IsCocircuit D₀ at hD₀_M'
    rwa [h0, c.decodeSet_empty, M.delete_empty] at hD₀_M'
  · have hξpos : (0 : Ordinal.{u}) < ξ := pos_iff_ne_zero.2 hξ0
    have h1ξ : (1 : Ordinal.{u}) ≤ ξ := by
      simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hξpos
    have hcard_same : (ℰ ξ).card = (ℰ (ξ + 1)).card := by
      rw [hcard_eq ξ hξ, hcard_eq (ξ + 1) hξ1_lt, card_succ_mul_eq_of_one_le h1ξ hlam]
    have hℰξ_elem : ZFSet.IsElementarySubmodel (ℰ ξ) (H_ Θ) := helem ξ h1ξ hξ
    have hM_ξ : c.encodeMatroid ∈ ℰ ξ := hmono 1 ξ h1ξ hξ hseed
    obtain ⟨D₂, hD₂, hD₀_sdiff⟩ := hD₀_M'.exists_isCocircuit_sdiff_eq_of_delete
    by_cases hne₂ : (D₂ ∩ c.decodeSet (ℰ ξ)).Nonempty
    · exfalso
      rcases laviolette_key_or_of_isElementarySubmodel c hΘ hℰξ_elem (hcard_sub ξ hξ)
          hM_ξ hD₂ hne₂ with hsub₂ | ⟨hlt₂, heq₂⟩
      · have hemp : D₀ = ∅ := by rw [hD₀_sdiff]; exact sdiff_eq_empty.2 hsub₂
        exact hD₀.nonempty.ne_empty hemp
      · have hℰξ_inf : Cardinal.aleph0 ≤ (ℰ ξ).card := hℰξ_elem.aleph0_le_card hΘ.le
        have hD₀_le : #D₀ ≤ (ℰ ξ).card := (hcard_same ▸ hD₀_lt).le
        have hD₂_union : D₂ = (D₂ ∩ c.decodeSet (ℰ ξ)) ∪ D₀ := by
          rw [hD₀_sdiff, inter_union_sdiff]
        have hD₂_le : #D₂ ≤ (ℰ ξ).card := by
          calc
            #D₂ = #↥((D₂ ∩ c.decodeSet (ℰ ξ)) ∪ D₀) :=
              congrArg (fun S : Set α ↦ #S) hD₂_union
            _ ≤ #↥(D₂ ∩ c.decodeSet (ℰ ξ)) + #D₀ :=
              Cardinal.mk_union_le (D₂ ∩ c.decodeSet (ℰ ξ)) D₀
            _ ≤ (ℰ ξ).card + (ℰ ξ).card := by rw [heq₂]; exact add_le_add le_rfl hD₀_le
            _ = (ℰ ξ).card := by rw [Cardinal.add_eq_max hℰξ_inf, max_self]
        exact hlt₂.not_ge hD₂_le
    · have hdisj₂ : Disjoint D₂ (c.decodeSet (ℰ ξ)) :=
        disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne₂)
      rwa [hD₀_sdiff, hdisj₂.sdiff_eq_left]

/-- **Small Cocircuit Containment**: along any continuous elementary chain `ℰ` of length
`(#M.E).ord` in `H_ Θ` (`ℵ₀ < Θ`) seeded by `c.encodeMatroid` with step cardinal `lam`
(`ℵ₀ ≤ lam < #M.E`), every cocircuit `D` of `M` with `#D ≤ lam` is contained in a successor slice
`c.decodeSet (ℰ (ξ + 1) \ ℰ ξ)` for some `ξ < (#M.E).ord`. -/
theorem exists_lt_ord_subset_decodeSet_succ_sdiff_of_chain {M : Matroid α} [M.Finitary]
    (c : GroundZFCoding M.E) {Θ lam : Cardinal.{u}} {ℰ : Ordinal.{u} → ZFSet.{u}}
    (hlam : Cardinal.aleph0 ≤ lam) (hlamκ : lam < #M.E) (hΘ : Cardinal.aleph0 < Θ)
    (hchain : ZFSet.IsContinuousElementaryChain Θ #M.E lam c.encodeMatroid ℰ)
    {D : Set α} (hD : M.IsCocircuit D) (hDcard : #D ≤ lam) :
    ∃ ξ < (#M.E).ord, D ⊆ c.decodeSet (ℰ (ξ + 1) \ ℰ ξ) := by
  have ⟨h0, helem, hmono, hcont, hseed, _, hcard_eq, hcard_sub⟩ := hchain
  have hκ_inf : Cardinal.aleph0 ≤ #M.E := hlam.trans hlamκ.le
  have hκ_lim : Order.IsSuccLimit (#M.E).ord := Cardinal.isSuccLimit_ord hκ_inf
  have h1_lt : (1 : Ordinal.{u}) < (#M.E).ord := by simpa using hκ_lim.add_one_lt hκ_lim.bot_lt
  have hg_mem : c.groundZF ∈ ℰ 1 := by
    have hM1 := hseed
    rw [c.encodeMatroid_def] at hM1
    exact (helem 1 le_rfl h1_lt).fst_mem_of_kuratowskiPair_mem hM1
  have hexh := ZFSet.existsUnique_lt_mem_succ_sdiff hΘ.le hκ_inf hchain hg_mem c.card_groundZF
  obtain ⟨e₀, he₀D⟩ := hD.nonempty
  have he₀E : e₀ ∈ M.E := hD.subset_ground he₀D
  obtain ⟨ξ₀, ⟨hξ₀_lt, hξ₀_mem⟩, _⟩ := hexh (c.elemZF ⟨e₀, he₀E⟩) (c.elemZF_mem_groundZF _)
  let S : Set Ordinal.{u} := {β : Ordinal.{u} | β < (#M.E).ord ∧ (D ∩ c.decodeSet (ℰ β)).Nonempty}
  have hS_ne : S.Nonempty := ⟨ξ₀ + 1, hκ_lim.add_one_lt hξ₀_lt,
    ⟨e₀, he₀D, c.mem_decodeSet_iff.2 ⟨he₀E, (ZFSet.mem_sdiff.1 hξ₀_mem).1⟩⟩⟩
  let β := sInf S
  have hβ_mem : β ∈ S := csInf_mem hS_ne
  rcases Ordinal.zero_or_succ_or_isSuccLimit β with hβ0 | ⟨ξ, hβξ⟩ | hlim
  · obtain ⟨x, _, hx0⟩ := hβ_mem.2
    rw [hβ0, h0, c.decodeSet_empty] at hx0
    exact (notMem_empty x hx0).elim
  · rw [Order.succ_eq_add_one] at hβξ
    have hξ1_lt : ξ + 1 < (#M.E).ord := hβξ ▸ hβ_mem.1
    have hξ_lt : ξ < (#M.E).ord := (Order.lt_add_one_iff.2 le_rfl).trans hξ1_lt
    have hξ_lt_β : ξ < β := hβξ ▸ Order.lt_add_one_iff.2 le_rfl
    have hdisj_ξ : Disjoint D (c.decodeSet (ℰ ξ)) := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      intro hne_ξ
      exact (csInf_le (OrderBot.bddBelow S) ⟨hξ_lt, hne_ξ⟩).not_gt hξ_lt_β
    have hne_succ : (D ∩ c.decodeSet (ℰ (ξ + 1))).Nonempty := hβξ ▸ hβ_mem.2
    have h1_le_ξ1 : (1 : Ordinal.{u}) ≤ ξ + 1 :=
      le_add_of_nonneg_left (zero_le : (0 : Ordinal.{u}) ≤ ξ)
    have hℰ_succ : ZFSet.IsElementarySubmodel (ℰ (ξ + 1)) (H_ Θ) := helem (ξ + 1) h1_le_ξ1 hξ1_lt
    have hM_succ : c.encodeMatroid ∈ ℰ (ξ + 1) := hmono 1 (ξ + 1) h1_le_ξ1 hξ1_lt hseed
    have hlam_le_card : lam ≤ (ℰ (ξ + 1)).card := by
      rw [hcard_eq (ξ + 1) hξ1_lt]
      have h1c : (1 : Cardinal.{u}) ≤ (ξ + 1).card := by simp [Ordinal.card_one]
      simpa using mul_le_mul' h1c le_rfl
    have hD_sub_succ : D ⊆ c.decodeSet (ℰ (ξ + 1)) :=
      (laviolette_key_of_isElementarySubmodel c hΘ hℰ_succ (hcard_sub (ξ + 1) hξ1_lt)
        hM_succ hD hne_succ).1 (hDcard.trans hlam_le_card)
    refine ⟨ξ, hξ_lt, ?_⟩
    rw [c.decodeSet_sdiff]
    exact subset_sdiff.2 ⟨hD_sub_succ, hdisj_ξ⟩
  · exfalso
    obtain ⟨x, hxD, hxβ⟩ := hβ_mem.2
    obtain ⟨hxE, hxelem⟩ := c.mem_decodeSet_iff.1 hxβ
    obtain ⟨γ, hγβ, hγelem⟩ := (hcont β hlim hβ_mem.1 _).1 hxelem
    have hγS : γ ∈ S :=
      ⟨hγβ.trans hβ_mem.1, ⟨x, hxD, c.mem_decodeSet_iff.2 ⟨hxE, hγelem⟩⟩⟩
    exact (csInf_le (OrderBot.bddBelow S) hγS).not_gt hγβ

/-- **Laviolette Theorem for Finitary Matroids**: for every infinite cardinal `lam` (`ℵ₀ ≤ lam`),
every finitary matroid `M` admits a `lam`-cocircuit faithful partition. -/
theorem exists_isCocircuitFaithfulPartition (M : Matroid α) [M.Finitary]
    (lam : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ lam) :
    ∃ ℱ : Set (Set α), IsCocircuitFaithfulPartition M lam ℱ := by
  suffices hmain : ∀ κ : Cardinal.{u}, ∀ (N : Matroid α), [N.Finitary] → #N.E = κ →
      ∃ ℱ : Set (Set α), IsCocircuitFaithfulPartition N lam ℱ from hmain #M.E M rfl
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro N _ hNκ
    rcases le_or_gt κ lam with hle | hlt
    · refine ⟨{N.E}, pairwiseDisjoint_singleton N.E id, sUnion_singleton N.E, ?_, ?_, ?_⟩
      · intro F hF; rw [mem_singleton_iff.1 hF, hNκ]; exact hle
      · intro F hF; rw [mem_singleton_iff.1 hF]; exact isCocircuitFaithful_ground N lam
      · intro D hD _; exact ⟨N.E, mem_singleton N.E, hD.subset_ground⟩
    · have hltN : lam < #N.E := hNκ ▸ hlt
      have hκ_inf : Cardinal.aleph0 ≤ #N.E := hlam.trans hltN.le
      have hκ_lim : Order.IsSuccLimit (#N.E).ord := Cardinal.isSuccLimit_ord hκ_inf
      let c := defaultGroundZFCoding N.E
      let Θ := regularCodingBound N.E lam
      have hreg : Θ.IsRegular := isRegular_regularCodingBound N.E lam
      have hωΘ : Cardinal.aleph0 < Θ := aleph0_lt_regularCodingBound N.E lam
      have hκΘ : #N.E < Θ := mk_lt_regularCodingBound N.E lam
      have h2E : (2 : Cardinal.{u}) ^ #N.E < Θ := two_power_mk_lt_regularCodingBound N.E lam
      have hNH : c.encodeMatroid ∈ H_ Θ := c.encodeMatroid_mem_hereditarilyLt hωΘ.le h2E
      obtain ⟨ℰ, hchain⟩ :=
        ZFSet.exists_isContinuousElementaryChain hlam hltN hκΘ hreg hNH
      let F : Ordinal.{u} → Set α := fun ξ ↦ c.decodeSet (ℰ (ξ + 1) \ ℰ ξ)
      let μ : Ordinal.{u} → Cardinal.{u} := fun ξ ↦ (ℰ (ξ + 1)).card
      have hμ_bounds : ∀ ξ < (#N.E).ord, lam ≤ μ ξ ∧ #(F ξ) ≤ μ ξ ∧ μ ξ < κ := by
        intro ξ hξ
        have hξ1_lt : ξ + 1 < (#N.E).ord := hκ_lim.add_one_lt hξ
        have hcard_ξ1 : μ ξ = (ξ + 1).card * lam := hchain.2.2.2.2.2.2.1 (ξ + 1) hξ1_lt
        have hlam_le : lam ≤ μ ξ := by
          rw [hcard_ξ1]
          have h1c : (1 : Cardinal.{u}) ≤ (ξ + 1).card := by simp [Ordinal.card_one]
          simpa using mul_le_mul' h1c le_rfl
        have hF_le : #(F ξ) ≤ μ ξ := by
          have hsub : ℰ (ξ + 1) \ ℰ ξ ⊆ ℰ (ξ + 1) := fun _ hz ↦ (ZFSet.mem_sdiff.1 hz).1
          calc
            #(F ξ) ≤ #(c.decodeSet (ℰ (ξ + 1))) :=
              Cardinal.mk_subtype_mono (c.decodeSet_mono hsub)
            _ = (ℰ (ξ + 1) ∩ c.groundZF).card := c.mk_decodeSet _
            _ ≤ μ ξ := ZFSet.card_mono fun _ hz ↦ (ZFSet.mem_inter.1 hz).1
        have hμ_lt : μ ξ < κ := by
          rw [← hNκ, hcard_ξ1]
          exact Cardinal.mul_lt_of_lt hκ_inf (Cardinal.lt_ord.1 hξ1_lt) hltN
        exact ⟨hlam_le, hF_le, hμ_lt⟩
      have hslice_part : ∀ i : Iio (#N.E).ord, ∃ 𝒬 : Set (Set α),
          𝒬.PairwiseDisjoint id ∧
          ⋃₀ 𝒬 = F i.1 ∧
          (∀ G ∈ 𝒬, #G ≤ lam) ∧
          (∀ G ∈ 𝒬, IsCocircuitFaithful N lam G) ∧
          (∀ ⦃D : Set α⦄, N.IsCocircuit D → #D ≤ lam → D ⊆ F i.1 → ∃ G ∈ 𝒬, D ⊆ G) := by
        intro ⟨ξ, hξ⟩
        obtain ⟨hlam_le_μ, hF_le_μ, hμ_lt_κ⟩ := hμ_bounds ξ hξ
        have hfaith_μ : IsCocircuitFaithful N (μ ξ) (F ξ) :=
          isCocircuitFaithful_decodeSet_succ_sdiff_of_chain c hlam hltN hωΘ hchain hξ
        have hfaith_lam : IsCocircuitFaithful N lam (F ξ) := hfaith_μ.of_le hlam_le_μ
        rcases le_or_gt #(F ξ) lam with hF_small | hF_large
        · refine ⟨{F ξ}, pairwiseDisjoint_singleton (F ξ) id, sUnion_singleton (F ξ), ?_, ?_, ?_⟩
          · intro G hG; rw [mem_singleton_iff.1 hG]; exact hF_small
          · intro G hG; rw [mem_singleton_iff.1 hG]; exact hfaith_lam
          · intro D _ _ hDF; exact ⟨F ξ, mem_singleton (F ξ), hDF⟩
        · obtain ⟨𝒬, h𝒬disj, h𝒬union, h𝒬card, h𝒬faith, h𝒬cov⟩ :=
            ih #(F ξ) (hF_le_μ.trans_lt hμ_lt_κ) (N ↾ F ξ) rfl
          refine ⟨𝒬, h𝒬disj, h𝒬union, h𝒬card,
            fun G hG ↦ hfaith_lam.trans_restrict (h𝒬faith G hG), ?_⟩
          intro D hD hDcard hDF
          have hDF_ne : (D ∩ F ξ).Nonempty := by
            rw [inter_eq_self_of_subset_left hDF]; exact hD.nonempty
          obtain ⟨D₀, hD₀_sub, hD₀⟩ :=
            hD.exists_subset_restrict_isCocircuit (c.decodeSet_subset _) hDF_ne
          have hD₀D : D₀ ⊆ D := hD₀_sub.trans inter_subset_left
          have hD₀_lt_μ : #D₀ < μ ξ :=
            ((Cardinal.mk_subtype_mono hD₀D).trans hDcard).trans_lt
              (hF_large.trans_le hF_le_μ)
          have hD₀_N : N.IsCocircuit D₀ := hfaith_μ.isCocircuit hD₀ hD₀_lt_μ
          have hD₀_eq : D₀ = D :=
            hD₀_N.isCircuit.eq_of_subset_isCircuit hD.isCircuit hD₀D
          exact h𝒬cov (hD₀_eq ▸ hD₀) hDcard
      choose 𝒬 h𝒬 using hslice_part
      have hF_disj : Pairwise (Disjoint on fun i : Iio (#N.E).ord ↦ F i.1) := by
        intro i j hij
        have hwlog : ∀ {a b : Ordinal.{u}}, a < b → b < (#N.E).ord → Disjoint (F a) (F b) := by
          intro a b hab hb
          have hsub : ℰ (a + 1) ⊆ ℰ b :=
            hchain.2.2.1 (a + 1) b (Order.succ_le_of_lt hab) hb
          rw [disjoint_left]
          intro x hxa hxb
          dsimp only [F] at hxa hxb
          rw [c.decodeSet_sdiff] at hxa hxb
          exact hxb.2 (c.decodeSet_mono hsub hxa.1)
        rcases lt_trichotomy i.1 j.1 with h1 | heq | h2
        · exact hwlog h1 j.2
        · exact (hij (Subtype.ext heq)).elim
        · exact (hwlog h2 i.2).symm
      have hF_union : (⋃ i : Iio (#N.E).ord, F i.1) = N.E := by
        refine Subset.antisymm (iUnion_subset fun i ↦ c.decodeSet_subset _) fun a haE ↦ ?_
        have h1_lt : (1 : Ordinal.{u}) < (#N.E).ord := by
          simpa using hκ_lim.add_one_lt hκ_lim.bot_lt
        have hg_mem : c.groundZF ∈ ℰ 1 := by
          have hM1 := hchain.2.2.2.2.1
          rw [c.encodeMatroid_def] at hM1
          exact (hchain.2.1 1 le_rfl h1_lt).fst_mem_of_kuratowskiPair_mem hM1
        obtain ⟨ξ, ⟨hξ_lt, hξ_mem⟩, _⟩ :=
          ZFSet.existsUnique_lt_mem_succ_sdiff hωΘ.le hκ_inf hchain hg_mem c.card_groundZF
            (c.elemZF ⟨a, haE⟩) (c.elemZF_mem_groundZF _)
        exact mem_iUnion.2 ⟨⟨ξ, hξ_lt⟩, c.mem_decodeSet_iff.2 ⟨haE, hξ_mem⟩⟩
      refine ⟨⋃ i : Iio (#N.E).ord, 𝒬 i, ?_, ?_, ?_, ?_, ?_⟩
      · intro G₁ hG₁ G₂ hG₂ hne
        obtain ⟨i, hi⟩ := mem_iUnion.1 hG₁
        obtain ⟨j, hj⟩ := mem_iUnion.1 hG₂
        rcases eq_or_ne i j with rfl | hij
        · exact (h𝒬 i).1 hi hj hne
        · exact (hF_disj hij).mono
            ((subset_sUnion_of_mem hi).trans_eq (h𝒬 i).2.1)
            ((subset_sUnion_of_mem hj).trans_eq (h𝒬 j).2.1)
      · rw [sUnion_iUnion]
        simp_rw [(h𝒬 _).2.1]
        exact hF_union
      · intro G hG
        obtain ⟨i, hi⟩ := mem_iUnion.1 hG
        exact (h𝒬 i).2.2.1 G hi
      · intro G hG
        obtain ⟨i, hi⟩ := mem_iUnion.1 hG
        exact (h𝒬 i).2.2.2.1 G hi
      · intro D hD hDcard
        obtain ⟨ξ, hξ, hDF⟩ :=
          exists_lt_ord_subset_decodeSet_succ_sdiff_of_chain c hlam hltN hωΘ hchain hD hDcard
        obtain ⟨G, hG, hDG⟩ := (h𝒬 ⟨ξ, hξ⟩).2.2.2.2 hD hDcard hDF
        exact ⟨G, mem_iUnion.2 ⟨⟨ξ, hξ⟩, hG⟩, hDG⟩

/-- **Laviolette Theorem for Finitary Matroids (indexed form)**: for every infinite cardinal `lam`
(`ℵ₀ ≤ lam`), every finitary matroid `M` admits an indexed `lam`-cocircuit faithful partition. -/
theorem exists_isIndexedCocircuitFaithfulPartition (M : Matroid α) [M.Finitary]
    (lam : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ lam) :
    ∃ (ι : Type u) (F : ι → Set α), IsIndexedCocircuitFaithfulPartition M lam F :=
  (exists_isCocircuitFaithfulPartition_iff_exists_indexed M lam).1
    (exists_isCocircuitFaithfulPartition M lam hlam)

end ChainAndTheorem

/-! ### 4. Uncountable finitary benchmark witness -/

section Benchmark

/-- Direct sum of `ℵ₁` copies of the triangle matroid `unif 2 3` on
`(Ordinal.omega 1 : Ordinal.{0}).ToType × Fin 3`, providing an explicit uncountable finitary
matroid with `2`-element cocircuits. -/
def alephOneTriangleSumMatroid : Matroid ((Ordinal.omega 1 : Ordinal.{0}).ToType × Fin 3) :=
  Matroid.sum' fun _ : (Ordinal.omega 1 : Ordinal.{0}).ToType ↦ unif 2 3

/-- Unfolding equation for `alephOneTriangleSumMatroid`. -/
theorem alephOneTriangleSumMatroid_def :
    alephOneTriangleSumMatroid =
      Matroid.sum' (fun _ : (Ordinal.omega 1 : Ordinal.{0}).ToType ↦ unif 2 3) := by
  rfl

/-- `alephOneTriangleSumMatroid` is finitary. -/
instance instFinitaryAlephOneTriangleSumMatroid : alephOneTriangleSumMatroid.Finitary :=
  Finitary.sum' fun _ ↦ inferInstance

@[simp]
theorem alephOneTriangleSumMatroid_ground : alephOneTriangleSumMatroid.E = univ := by
  rw [alephOneTriangleSumMatroid_def, sum'_ground_eq]
  ext ⟨i, k⟩
  simp only [mem_iUnion, mem_image, unif_ground, mem_univ, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i, k, rfl⟩⟩

/-- The ground set of `alephOneTriangleSumMatroid` has cardinality `ℵ₁`. -/
theorem mk_ground_alephOneTriangleSumMatroid :
    #alephOneTriangleSumMatroid.E = Cardinal.aleph 1 := by
  rw [alephOneTriangleSumMatroid_ground, Cardinal.mk_univ, Cardinal.mk_prod,
    Cardinal.mk_toType, Ordinal.card_omega]
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat, Cardinal.lift_id]
  have h1 : Cardinal.aleph0 ≤ Cardinal.aleph (1 : Ordinal.{0}) := by simp
  have h3 : (3 : Cardinal.{0}) ≤ Cardinal.aleph 1 :=
    (Cardinal.natCast_lt_aleph0.le : (3 : Cardinal.{0}) ≤ Cardinal.aleph0).trans h1
  exact Cardinal.mul_eq_left h1 h3 (by norm_num)

/-- Every fiber pair `{(i, 0), (i, 1)}` is a `2`-element cocircuit of
`alephOneTriangleSumMatroid`. -/
theorem isCocircuit_pair_alephOneTriangleSumMatroid
    (i : (Ordinal.omega 1 : Ordinal.{0}).ToType) :
    alephOneTriangleSumMatroid.IsCocircuit {(i, (0 : Fin 3)), (i, (1 : Fin 3))} := by
  let B : Set ((Ordinal.omega 1 : Ordinal.{0}).ToType × Fin 3) := {p | p.2 = 1 ∨ p.2 = 2}
  have h12_encard : ({(1 : Fin 3), (2 : Fin 3)} : Set (Fin 3)).encard = 2 := by
    rw [encard_pair (by decide)]
  have hB : alephOneTriangleSumMatroid.IsBase B := by
    rw [alephOneTriangleSumMatroid_def, sum'_isBase_iff]
    intro j
    rw [unif_isBase_iff (k := 2) (n := 3) (by omega)]
    have hpre : Prod.mk j ⁻¹' B = {(1 : Fin 3), (2 : Fin 3)} := by
      ext k; simp [B]
    rw [hpre, h12_encard]
    rfl
  have hi1B : (i, (1 : Fin 3)) ∈ B := Or.inl rfl
  have hcocirc := hB.compl_closure_sdiff_singleton_isCocircuit hi1B
  suffices heq :
      alephOneTriangleSumMatroid.E \ alephOneTriangleSumMatroid.closure (B \ {(i, 1)}) =
        {(i, 0), (i, 1)} by
    rwa [← heq]
  have hI_ind : alephOneTriangleSumMatroid.Indep (B \ {(i, 1)}) := hB.indep.sdiff {(i, 1)}
  have hI_sub : B \ {(i, 1)} ⊆ alephOneTriangleSumMatroid.E := by simp
  ext ⟨j, k⟩
  simp only [alephOneTriangleSumMatroid_ground, mem_sdiff, mem_univ, true_and,
    mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hnotcl
    by_cases hji : j = i
    · subst hji
      fin_cases k
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hnotcl (alephOneTriangleSumMatroid.subset_closure _ hI_sub
          ⟨Or.inr rfl, by simp⟩)).elim
    · fin_cases k
      · exfalso
        have hnot_ind :
            ¬ alephOneTriangleSumMatroid.Indep (insert (j, (0 : Fin 3)) (B \ {(i, 1)})) := by
          rw [alephOneTriangleSumMatroid_def, sum'_indep_iff]
          intro hall
          have hj := hall j
          rw [unif_indep_iff] at hj
          have hpre : Prod.mk j ⁻¹' insert (j, (0 : Fin 3)) (B \ {(i, 1)}) = univ := by
            ext x
            simp only [mem_preimage, mem_insert_iff, mem_sdiff, mem_singleton_iff,
              Prod.mk.injEq, hji, false_and, not_false_eq_true, and_true, mem_univ, iff_true, B]
            fin_cases x <;> simp
          rw [hpre, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hj
          exact absurd (Nat.cast_le.1 hj) (by decide)
        have hj0E : (j, (0 : Fin 3)) ∈ alephOneTriangleSumMatroid.E := by simp
        have hmem_cl : (j, (0 : Fin 3)) ∈ alephOneTriangleSumMatroid.closure (B \ {(i, 1)}) := by
          rw [hI_ind.mem_closure_iff']
          exact ⟨hj0E, fun hind ↦ (hnot_ind hind).elim⟩
        exact hnotcl hmem_cl
      · exact (hnotcl (alephOneTriangleSumMatroid.subset_closure _ hI_sub
          ⟨Or.inl rfl, fun h ↦ hji (Prod.mk.inj h).1⟩)).elim
      · exact (hnotcl (alephOneTriangleSumMatroid.subset_closure _ hI_sub
          ⟨Or.inr rfl, fun h ↦ hji (Prod.mk.inj h).1⟩)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hI_ind.mem_closure_iff']
      rintro ⟨_, hdep⟩
      have hind : alephOneTriangleSumMatroid.Indep (insert (j, (0 : Fin 3)) (B \ {(j, 1)})) := by
        rw [alephOneTriangleSumMatroid_def, sum'_indep_iff]
        intro l
        rw [unif_indep_iff]
        by_cases hlj : l = j
        · subst hlj
          have hpre : Prod.mk l ⁻¹' insert (l, (0 : Fin 3)) (B \ {(l, 1)}) = {0, 2} := by
            ext x
            simp only [mem_preimage, mem_insert_iff, mem_sdiff, mem_singleton_iff,
              Prod.mk.injEq, true_and, B]
            fin_cases x <;> simp
          rw [hpre, encard_pair (by decide)]
          exact le_rfl
        · have hpre : Prod.mk l ⁻¹' insert (j, (0 : Fin 3)) (B \ {(j, 1)}) = {1, 2} := by
            ext x
            simp only [mem_preimage, mem_insert_iff, mem_sdiff, mem_singleton_iff,
              Prod.mk.injEq, hlj, false_and, false_or, not_false_eq_true, and_true, B]
            rfl
          rw [hpre, h12_encard]
          exact le_rfl
      have hnotMem : (j, (0 : Fin 3)) ∉ B \ {(j, 1)} := by simp [B]
      exact hnotMem (hdep hind)
    · rw [hI_ind.mem_closure_iff']
      rintro ⟨_, hdep⟩
      have hins : insert (j, (1 : Fin 3)) (B \ {(j, 1)}) = B := insert_sdiff_self_of_mem hi1B
      have hind : alephOneTriangleSumMatroid.Indep (insert (j, (1 : Fin 3)) (B \ {(j, 1)})) := by
        rw [hins]; exact hB.indep
      exact (hdep hind).2 rfl

/-- Non-vacuity benchmark: there exists an uncountable finitary matroid possessing a cocircuit and
admitting an `ℵ₀`-cocircuit faithful partition. -/
theorem exists_uncountable_finitary_isCocircuitFaithfulPartition_aleph0 :
    ∃ (α : Type) (M : Matroid α) (_ : M.Finitary) (ℱ : Set (Set α)),
      Cardinal.aleph0 < #M.E ∧ (∃ D, M.IsCocircuit D) ∧
        IsCocircuitFaithfulPartition M Cardinal.aleph0 ℱ := by
  let i₀ : (Ordinal.omega 1 : Ordinal.{0}).ToType :=
    Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
  obtain ⟨ℱ, hℱ⟩ :=
    exists_isCocircuitFaithfulPartition alephOneTriangleSumMatroid Cardinal.aleph0 le_rfl
  refine ⟨(Ordinal.omega 1 : Ordinal.{0}).ToType × Fin 3, alephOneTriangleSumMatroid,
    inferInstance, ℱ, ?_,
    ⟨{(i₀, 0), (i₀, 1)}, isCocircuit_pair_alephOneTriangleSumMatroid i₀⟩, hℱ⟩
  rw [mk_ground_alephOneTriangleSumMatroid]
  exact Cardinal.aleph0_lt_aleph_one

end Benchmark

end Papers.arxiv_2406_12811
