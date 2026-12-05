module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubh N. Singh, Ranjan K. Ram, "On Isolated
   Gaps of Numerical Semigroups of embedding dimension two", arXiv:2406.09848,
   https://arxiv.org/abs/2406.09848v1, DOI: https://doi.org/10.1080/00927872.2024.2439500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set Partitions and Levit's Definitely Least Solution

This module formalizes the foundational preliminaries from Section 2 of
Shubh N. Singh and Ranjan K. Ram, *On Isolated Gaps of Numerical Semigroups of
embedding dimension two* (`arXiv:2406.09848v1`), under standard Lean axioms:

1. **Set partitions and uniform partitions (`Papers.arxiv_2406_09848`)**:
   `IsPartitionOn c X`, `IsUniformPartitionOn c X`, bridges to `Setoid.IsPartition`,
   bijection/preimage transport of partitions, and block-cardinality identities on finite sets.
2. **Levit's definitely least solution (`Papers.arxiv_2406_09848`)**:
   `IsDefinitelyLeastSolution a b p` for the linear Diophantine equation `a * x + b * y = 1`,
   uniqueness and non-existence at the degenerate pair `(1, 1)`, Levit's half-bound
   characterization over `ℝ`, `ℚ`, `ℤ`, and `ℕ`, the computable canonical witness
   `definitelyLeastSolution`, existence and uniqueness for coprime positive integers
   `(a, b) ≠ (1, 1)` (and in particular for all `1 < a`, `1 < b`), and sign/magnitude consequences.

## Main declarations

* `IsPartitionOn`, `isPartitionOn_def`, `isPartitionOn_iff`,
  `isPartitionOn_iff_existsUnique`, `isPartitionOn_empty`,
  `IsPartitionOn.setoidIsPartition`, `IsPartitionOn.of_setoidIsPartition`,
  `IsPartitionOn.preimage_bijOn`, `IsPartitionOn.bijOn_preimage`,
  `IsPartitionOn.ncard_preimage_bijOn`
* `IsUniformPartitionOn`, `isUniformPartitionOn_def`,
  `isUniformPartitionOn_iff_ncard_eq`,
  `IsPartitionOn.ncard_eq_mul_of_forall_ncard_eq`,
  `IsUniformPartitionOn.ncard_mem_eq_of_ncard_eq_mul`
* `IsDefinitelyLeastSolution`, `isDefinitelyLeastSolution_def`,
  `isDefinitelyLeastSolution_iff`, `IsDefinitelyLeastSolution.unique`,
  `not_exists_isDefinitelyLeastSolution_one_one`
* `isDefinitelyLeastSolution_iff_abs_le_half`,
  `isDefinitelyLeastSolution_iff_abs_le_half_rat`,
  `isDefinitelyLeastSolution_iff_abs_le_half_of_lt`,
  `isDefinitelyLeastSolution_iff_two_mul_abs_le`,
  `isDefinitelyLeastSolution_iff_two_mul_natAbs_le`
* `definitelyLeastSolution`, `definitelyLeastSolution_def`,
  `existsUnique_isDefinitelyLeastSolution`,
  `existsUnique_isDefinitelyLeastSolution_of_gt_one`,
  `definitelyLeastSolution_spec`,
  `isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution`
* `IsDefinitelyLeastSolution.fst_ne_zero`, `IsDefinitelyLeastSolution.snd_ne_zero`,
  `IsDefinitelyLeastSolution.fst_natAbs_pos`, `IsDefinitelyLeastSolution.snd_natAbs_pos`,
  `IsDefinitelyLeastSolution.two_mul_fst_natAbs_le`,
  `IsDefinitelyLeastSolution.two_mul_snd_natAbs_le`,
  `IsDefinitelyLeastSolution.two_mul_fst_natAbs_lt`,
  `IsDefinitelyLeastSolution.fst_natAbs_lt`, `IsDefinitelyLeastSolution.snd_natAbs_lt`,
  `IsDefinitelyLeastSolution.neg_and_pos_or_pos_and_neg`

## Source correspondence

Source file: `main.tex` (`arXiv:2406.09848v1`, Section 2).

* Section 2 (line 101): partitions and uniform partitions of a set `X` —
  `IsPartitionOn`, `IsUniformPartitionOn`, and finite cardinality lemmas.
* Section 2 (lines 106, 117, citing `[1, p. 646; Theorem 3]`): definitely least solution (d.l.s.)
  of `a * x + b * y = 1` and its uniqueness — `IsDefinitelyLeastSolution`,
  `IsDefinitelyLeastSolution.unique`, `existsUnique_isDefinitelyLeastSolution`,
  `existsUnique_isDefinitelyLeastSolution_of_gt_one`, `definitelyLeastSolution`.
* `\label{le_iff-condition-for-dls}` (lines 124–126, citing `[1, Lemma]`):
  half-bound characterization of the d.l.s. —
  `isDefinitelyLeastSolution_iff_abs_le_half`,
  `isDefinitelyLeastSolution_iff_abs_le_half_rat`,
  `isDefinitelyLeastSolution_iff_abs_le_half_of_lt`,
  `isDefinitelyLeastSolution_iff_two_mul_abs_le`,
  `isDefinitelyLeastSolution_iff_two_mul_natAbs_le`.

## Formalization Notes

None.
-/

public section

/-! ### Set partitions and uniform partitions -/

namespace Papers.arxiv_2406_09848

section Partition

variable {α β : Type*}

/-- A collection `c : Set (Set α)` is a partition of `X : Set α` if `∅ ∉ c`, the members of `c`
are pairwise disjoint, and their union is `X`. -/
def IsPartitionOn (c : Set (Set α)) (X : Set α) : Prop :=
  ∅ ∉ c ∧ c.PairwiseDisjoint id ∧ ⋃₀ c = X

/-- Definitional unfolding of `IsPartitionOn`. -/
theorem isPartitionOn_def (c : Set (Set α)) (X : Set α) :
    IsPartitionOn c X ↔ ∅ ∉ c ∧ c.PairwiseDisjoint id ∧ ⋃₀ c = X :=
  Iff.rfl

/-- The empty collection partitions the empty set. -/
theorem isPartitionOn_empty : IsPartitionOn (∅ : Set (Set α)) ∅ := by
  simp [IsPartitionOn]

@[simp, grind =]
theorem isPartitionOn_iff (c : Set (Set α)) (X : Set α) :
    IsPartitionOn c X ↔ ∅ ∉ c ∧ c.PairwiseDisjoint id ∧ ⋃₀ c = X :=
  Iff.rfl

namespace IsPartitionOn

/-- Every block of a partition is nonempty. -/
theorem nonempty_of_mem {c : Set (Set α)} {X : Set α} (hc : IsPartitionOn c X)
    {B : Set α} (hB : B ∈ c) : B.Nonempty :=
  Set.nonempty_iff_ne_empty.2 fun h ↦ hc.1 (h ▸ hB)

/-- Every block of a partition of `X` is a subset of `X`. -/
theorem subset_of_mem {c : Set (Set α)} {X : Set α} (hc : IsPartitionOn c X)
    {B : Set α} (hB : B ∈ c) : B ⊆ X :=
  hc.2.2 ▸ Set.subset_sUnion_of_mem hB

/-- Every element of `X` belongs to a unique block of a partition of `X`. -/
theorem existsUnique_mem {c : Set (Set α)} {X : Set α} (hc : IsPartitionOn c X)
    {x : α} (hx : x ∈ X) : ∃! B ∈ c, x ∈ B := by
  have hx' : x ∈ ⋃₀ c := hc.2.2.symm ▸ hx
  obtain ⟨B, hBc, hxB⟩ := Set.mem_sUnion.1 hx'
  refine ⟨B, ⟨hBc, hxB⟩, ?_⟩
  rintro B' ⟨hB'c, hxB'⟩
  exact hc.2.1.elim_set hB'c hBc x hxB' hxB

/-- Two blocks of a partition that share an element are equal. -/
theorem eq_of_mem {c : Set (Set α)} {X : Set α} (hc : IsPartitionOn c X)
    {B₁ B₂ : Set α} (h₁ : B₁ ∈ c) (h₂ : B₂ ∈ c) {x : α} (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) :
    B₁ = B₂ :=
  hc.2.1.elim_set h₁ h₂ x hx₁ hx₂

/-- A partition of a finite set `X` is a finite collection of blocks. -/
theorem finite_blocks {c : Set (Set α)} {X : Set α} (hc : IsPartitionOn c X) (hX : X.Finite) :
    c.Finite :=
  hX.powerset.subset fun _ hB ↦ hc.subset_of_mem hB

/-- Every block of a partition of a finite set `X` is finite. -/
theorem finite_of_mem {c : Set (Set α)} {X : Set α} (hc : IsPartitionOn c X) (hX : X.Finite)
    {B : Set α} (hB : B ∈ c) : B.Finite :=
  hX.subset (hc.subset_of_mem hB)

end IsPartitionOn

/-- A collection `c` is a partition of `X` iff `∅ ∉ c`, every block is contained in `X`, and
every element of `X` belongs to a unique block of `c`. -/
theorem isPartitionOn_iff_existsUnique {c : Set (Set α)} {X : Set α} :
    IsPartitionOn c X ↔ ∅ ∉ c ∧ (∀ B ∈ c, B ⊆ X) ∧ ∀ x ∈ X, ∃! B ∈ c, x ∈ B := by
  constructor
  · intro hc
    exact ⟨hc.1, fun _ hB ↦ hc.subset_of_mem hB, fun _ hx ↦ hc.existsUnique_mem hx⟩
  · rintro ⟨hempty, hsub, huniq⟩
    refine ⟨hempty, ?_, ?_⟩
    · intro B₁ h₁ B₂ h₂ hne
      change Disjoint B₁ B₂
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact hne <| (huniq x (hsub B₁ h₁ hx₁)).unique ⟨h₁, hx₁⟩ ⟨h₂, hx₂⟩
    · apply Set.Subset.antisymm
      · exact Set.sUnion_subset hsub
      · intro x hx
        obtain ⟨B, ⟨hBc, hxB⟩, _⟩ := huniq x hx
        exact Set.mem_sUnion.2 ⟨B, hBc, hxB⟩

/-- Restricting the blocks of a partition of `X` to the subtype `↥X` yields a `Setoid.IsPartition`
on `↥X`. -/
theorem IsPartitionOn.setoidIsPartition {c : Set (Set α)} {X : Set α} (hc : IsPartitionOn c X) :
    Setoid.IsPartition ((fun B : Set α ↦ ((Subtype.val : X → α) ⁻¹' B)) '' c) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hBc, hBempty⟩
    dsimp only at hBempty
    obtain ⟨x, hxB⟩ := hc.nonempty_of_mem hBc
    have hxX : x ∈ X := hc.subset_of_mem hBc hxB
    have hmem : (⟨x, hxX⟩ : X) ∈ (Subtype.val : X → α) ⁻¹' B := hxB
    rw [hBempty] at hmem
    exact hmem
  · rintro ⟨x, hxX⟩
    obtain ⟨B, ⟨hBc, hxB⟩, huniq⟩ := hc.existsUnique_mem hxX
    refine ⟨(Subtype.val : X → α) ⁻¹' B, ⟨⟨B, hBc, rfl⟩, hxB⟩, ?_⟩
    rintro S ⟨⟨B', hB'c, rfl⟩, hxB'⟩
    have hEq : B' = B := huniq B' ⟨hB'c, hxB'⟩
    rw [hEq]

/-- Lifting a `Setoid.IsPartition` on the subtype `↥X` via `Subtype.val '' ·` yields a
`IsPartitionOn` on `X`. -/
theorem IsPartitionOn.of_setoidIsPartition {X : Set α} {d : Set (Set X)}
    (hd : Setoid.IsPartition d) :
    IsPartitionOn ((fun B : Set X ↦ (Subtype.val : X → α) '' B) '' d) X := by
  rw [isPartitionOn_iff_existsUnique]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨B, hBd, hBempty⟩
    dsimp only at hBempty
    obtain ⟨x, hxB⟩ := Setoid.nonempty_of_mem_partition hd hBd
    have hmem : (x : α) ∈ (Subtype.val : X → α) '' B := ⟨x, hxB, rfl⟩
    rw [hBempty] at hmem
    exact hmem
  · rintro S ⟨B, _, rfl⟩ x ⟨y, _, rfl⟩
    exact y.2
  · intro x hxX
    obtain ⟨B, ⟨hBd, hxB⟩, huniq⟩ := hd.2 ⟨x, hxX⟩
    refine ⟨(Subtype.val : X → α) '' B, ⟨⟨B, hBd, rfl⟩, ⟨⟨x, hxX⟩, hxB, rfl⟩⟩, ?_⟩
    rintro S ⟨⟨B', hB'd, rfl⟩, ⟨⟨y, hyX⟩, hyB', hyx⟩⟩
    have hyEq : (⟨y, hyX⟩ : X) = ⟨x, hxX⟩ := Subtype.ext hyx
    rw [hyEq] at hyB'
    have hEq : B' = B := huniq B' ⟨hB'd, hyB'⟩
    rw [hEq]

/-- A collection `c` of subsets of `X` is a partition of `X` iff its restriction to `↥X` is a
`Setoid.IsPartition`. -/
theorem isPartitionOn_iff_setoidIsPartition {c : Set (Set α)} {X : Set α}
    (hsub : ∀ B ∈ c, B ⊆ X) :
    IsPartitionOn c X ↔
      Setoid.IsPartition ((fun B : Set α ↦ ((Subtype.val : X → α) ⁻¹' B)) '' c) := by
  refine ⟨IsPartitionOn.setoidIsPartition, fun hd ↦ ?_⟩
  have himg : ((fun B : Set X ↦ (Subtype.val : X → α) '' B) ''
      ((fun B : Set α ↦ ((Subtype.val : X → α) ⁻¹' B)) '' c)) = c := by
    ext S
    constructor
    · rintro ⟨T, ⟨B, hBc, rfl⟩, rfl⟩
      dsimp only
      have hEq : (Subtype.val : X → α) '' ((Subtype.val : X → α) ⁻¹' B) = B := by
        rw [Set.image_preimage_eq_iff, Subtype.range_coe_subtype]
        exact hsub B hBc
      rwa [hEq]
    · intro hSc
      refine ⟨(Subtype.val : X → α) ⁻¹' S, ⟨S, hSc, rfl⟩, ?_⟩
      dsimp only
      rw [Set.image_preimage_eq_iff, Subtype.range_coe_subtype]
      exact hsub S hSc
  rw [← himg]
  exact IsPartitionOn.of_setoidIsPartition hd

/-- Pulling back a partition of `Y` along a bijection `f : X → Y` produces a partition of `X`. -/
theorem IsPartitionOn.preimage_bijOn {f : α → β} {X : Set α} {Y : Set β}
    {c : Set (Set β)} (hf : Set.BijOn f X Y) (hc : IsPartitionOn c Y) :
    IsPartitionOn ((fun B ↦ X ∩ f ⁻¹' B) '' c) X := by
  rw [isPartitionOn_iff_existsUnique]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨B, hBc, hBempty⟩
    dsimp only at hBempty
    obtain ⟨y, hyB⟩ := hc.nonempty_of_mem hBc
    obtain ⟨x, hxX, rfl⟩ := hf.surjOn (hc.subset_of_mem hBc hyB)
    have hmem : x ∈ X ∩ f ⁻¹' B := ⟨hxX, hyB⟩
    rw [hBempty] at hmem
    exact hmem
  · rintro S ⟨B, _, rfl⟩
    exact Set.inter_subset_left
  · intro x hxX
    have hfxY : f x ∈ Y := hf.mapsTo hxX
    obtain ⟨B, ⟨hBc, hfxB⟩, huniq⟩ := hc.existsUnique_mem hfxY
    refine ⟨X ∩ f ⁻¹' B, ⟨⟨B, hBc, rfl⟩, ⟨hxX, hfxB⟩⟩, ?_⟩
    rintro S ⟨⟨B', hB'c, rfl⟩, ⟨_, hfxB'⟩⟩
    have hEq : B' = B := huniq B' ⟨hB'c, hfxB'⟩
    rw [hEq]

/-- The pullback map `B ↦ X ∩ f ⁻¹' B` is a bijection from a partition `c` of `Y` onto the
induced partition of `X` whenever `f` is a bijection from `X` onto `Y`. -/
theorem IsPartitionOn.bijOn_preimage {f : α → β} {X : Set α} {Y : Set β}
    {c : Set (Set β)} (hf : Set.BijOn f X Y) (hc : IsPartitionOn c Y) :
    Set.BijOn (fun B ↦ X ∩ f ⁻¹' B) c ((fun B ↦ X ∩ f ⁻¹' B) '' c) := by
  refine ⟨Set.mapsTo_image _ _, ?_, Set.surjOn_image _ _⟩
  intro B₁ h₁ B₂ h₂ hEq
  dsimp only at hEq
  obtain ⟨y, hy₁⟩ := hc.nonempty_of_mem h₁
  obtain ⟨x, hxX, rfl⟩ := hf.surjOn (hc.subset_of_mem h₁ hy₁)
  have hx₂ : x ∈ X ∩ f ⁻¹' B₂ := hEq ▸ ⟨hxX, hy₁⟩
  exact hc.eq_of_mem h₁ h₂ hy₁ hx₂.2

/-- Pulling back a partition along a bijection preserves the number of blocks (`ncard`). -/
theorem IsPartitionOn.ncard_preimage_bijOn {f : α → β} {X : Set α} {Y : Set β}
    {c : Set (Set β)} (hf : Set.BijOn f X Y) (hc : IsPartitionOn c Y) :
    ((fun B ↦ X ∩ f ⁻¹' B) '' c).ncard = c.ncard :=
  (hc.bijOn_preimage hf).ncard_eq.symm

/-- A partition `c` of `X` is uniform if any two of its blocks have the same cardinality
(expressed via the existence of a bijection `B₁ ≃ B₂`). -/
def IsUniformPartitionOn (c : Set (Set α)) (X : Set α) : Prop :=
  IsPartitionOn c X ∧ ∀ B₁ ∈ c, ∀ B₂ ∈ c, Nonempty (B₁ ≃ B₂)

/-- Definitional unfolding of `IsUniformPartitionOn`. -/
theorem isUniformPartitionOn_def (c : Set (Set α)) (X : Set α) :
    IsUniformPartitionOn c X ↔ IsPartitionOn c X ∧ ∀ B₁ ∈ c, ∀ B₂ ∈ c, Nonempty (B₁ ≃ B₂) :=
  Iff.rfl

/-- On a finite set `X`, a partition is uniform iff all its blocks have equal `ncard`. -/
theorem isUniformPartitionOn_iff_ncard_eq {c : Set (Set α)} {X : Set α} (hX : X.Finite) :
    IsUniformPartitionOn c X ↔
      IsPartitionOn c X ∧ ∀ B₁ ∈ c, ∀ B₂ ∈ c, B₁.ncard = B₂.ncard := by
  constructor
  · rintro ⟨hc, hunif⟩
    refine ⟨hc, fun B₁ h₁ B₂ h₂ ↦ ?_⟩
    obtain ⟨e⟩ := hunif B₁ h₁ B₂ h₂
    exact Set.ncard_congr' e
  · rintro ⟨hc, hcard⟩
    refine ⟨hc, fun B₁ h₁ B₂ h₂ ↦ ?_⟩
    have hfin₁ : B₁.Finite := hc.finite_of_mem hX h₁
    have hfin₂ : B₂.Finite := hc.finite_of_mem hX h₂
    have : Fintype B₁ := hfin₁.fintype
    have : Fintype B₂ := hfin₂.fintype
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have h₁' : Fintype.card B₁ = B₁.ncard := by
      rw [Set.ncard_eq_toFinset_card B₁ hfin₁, Set.Finite.card_toFinset]
    have h₂' : Fintype.card B₂ = B₂.ncard := by
      rw [Set.ncard_eq_toFinset_card B₂ hfin₂, Set.Finite.card_toFinset]
    rw [h₁', h₂', hcard B₁ h₁ B₂ h₂]

/-- If every block of a partition `c` of a finite set `X` has cardinality `k`, then
`X.ncard = c.ncard * k`. -/
theorem IsPartitionOn.ncard_eq_mul_of_forall_ncard_eq {c : Set (Set α)} {X : Set α}
    (hc : IsPartitionOn c X) (hX : X.Finite) {k : ℕ} (hk : ∀ B ∈ c, B.ncard = k) :
    X.ncard = c.ncard * k := by
  have hcfin : c.Finite := hc.finite_blocks hX
  have hBfin : ∀ B ∈ c, B.Finite := fun B hB ↦ hc.finite_of_mem hX hB
  rw [← hc.2.2, Set.sUnion_eq_biUnion, hcfin.ncard_biUnion hBfin hc.2.1]
  rw [finsum_mem_eq_finite_toFinset_sum _ hcfin]
  calc
    ∑ B ∈ hcfin.toFinset, B.ncard
        = ∑ _B ∈ hcfin.toFinset, k := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          exact hk B (hcfin.mem_toFinset.1 hB)
    _ = hcfin.toFinset.card * k := by rw [Finset.sum_const, smul_eq_mul]
    _ = c.ncard * k := by rw [Set.ncard_eq_toFinset_card c hcfin]

/-- In a uniform partition `c` of a finite set `X` with `0 < c.ncard` and `X.ncard = c.ncard * k`,
every block has cardinality `k`. -/
theorem IsUniformPartitionOn.ncard_mem_eq_of_ncard_eq_mul {c : Set (Set α)} {X : Set α}
    (hu : IsUniformPartitionOn c X) (hX : X.Finite) {k : ℕ} (hc_pos : 0 < c.ncard)
    (hmul : X.ncard = c.ncard * k) {B : Set α} (hB : B ∈ c) : B.ncard = k := by
  have hcards : ∀ B' ∈ c, B'.ncard = B.ncard := fun B' hB' ↦
    ((isUniformPartitionOn_iff_ncard_eq hX).1 hu).2 B' hB' B hB
  have hmul' : X.ncard = c.ncard * B.ncard :=
    hu.1.ncard_eq_mul_of_forall_ncard_eq hX hcards
  exact Nat.eq_of_mul_eq_mul_left hc_pos (hmul'.symm.trans hmul)

end Partition

/-! ### Levit's definitely least solution -/

/-- A pair `p = (u, v) : ℤ × ℤ` is a *definitely least solution* (d.l.s.) of the linear
Diophantine equation `a * x + b * y = 1` if `a * p.1 + b * p.2 = 1` and both `|p.1|` and `|p.2|`
attain their minimum values among all integer solutions. -/
def IsDefinitelyLeastSolution (a b : ℕ) (p : ℤ × ℤ) : Prop :=
  (a : ℤ) * p.1 + (b : ℤ) * p.2 = 1 ∧
    ∀ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 → |p.1| ≤ |x| ∧ |p.2| ≤ |y|

/-- Definitional unfolding of `IsDefinitelyLeastSolution`. -/
theorem isDefinitelyLeastSolution_def (a b : ℕ) (p : ℤ × ℤ) :
    IsDefinitelyLeastSolution a b p ↔
      (a : ℤ) * p.1 + (b : ℤ) * p.2 = 1 ∧
        ∀ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 → |p.1| ≤ |x| ∧ |p.2| ≤ |y| :=
  Iff.rfl

@[grind =]
theorem isDefinitelyLeastSolution_iff (a b : ℕ) (p : ℤ × ℤ) :
    IsDefinitelyLeastSolution a b p ↔
      (a : ℤ) * p.1 + (b : ℤ) * p.2 = 1 ∧
        ∀ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1 → |p.1| ≤ |x| ∧ |p.2| ≤ |y| :=
  Iff.rfl

namespace IsDefinitelyLeastSolution

/-- A definitely least solution satisfies the Bezout identity `a * p.1 + b * p.2 = 1`. -/
theorem eq_one {a b : ℕ} {p : ℤ × ℤ} (hp : IsDefinitelyLeastSolution a b p) :
    (a : ℤ) * p.1 + (b : ℤ) * p.2 = 1 :=
  hp.1

/-- Minimality of the first coordinate `|p.1|` among all solutions of `a * x + b * y = 1`. -/
theorem abs_fst_le {a b : ℕ} {p : ℤ × ℤ} (hp : IsDefinitelyLeastSolution a b p)
    {x y : ℤ} (hxy : (a : ℤ) * x + (b : ℤ) * y = 1) : |p.1| ≤ |x| :=
  (hp.2 x y hxy).1

/-- Minimality of the second coordinate `|p.2|` among all solutions of `a * x + b * y = 1`. -/
theorem abs_snd_le {a b : ℕ} {p : ℤ × ℤ} (hp : IsDefinitelyLeastSolution a b p)
    {x y : ℤ} (hxy : (a : ℤ) * x + (b : ℤ) * y = 1) : |p.2| ≤ |y| :=
  (hp.2 x y hxy).2

/-- Any two definitely least solutions of `a * x + b * y = 1` with `0 < a` and `0 < b` coincide. -/
theorem unique {a b : ℕ} {p q : ℤ × ℤ} (ha : 0 < a) (hb : 0 < b)
    (hp : IsDefinitelyLeastSolution a b p) (hq : IsDefinitelyLeastSolution a b q) : p = q := by
  have h1 : |p.1| = |q.1| := le_antisymm (hp.abs_fst_le hq.eq_one) (hq.abs_fst_le hp.eq_one)
  have h2 : |p.2| = |q.2| := le_antisymm (hp.abs_snd_le hq.eq_one) (hq.abs_snd_le hp.eq_one)
  rcases abs_eq_abs.1 h1 with hf | hf <;> rcases abs_eq_abs.1 h2 with hs | hs
  · exact Prod.ext hf hs
  · have hbp : (b : ℤ) * p.2 = 0 := by
      have hp1 := hp.eq_one
      have hq1 := hq.eq_one
      rw [← hf, ← neg_eq_iff_eq_neg.2 hs] at hq1
      linarith
    have hp2 : p.2 = 0 := (mul_eq_zero.1 hbp).resolve_left (Nat.cast_ne_zero.2 hb.ne')
    exact Prod.ext hf (by linarith)
  · have hap : (a : ℤ) * p.1 = 0 := by
      have hp1 := hp.eq_one
      have hq1 := hq.eq_one
      rw [← neg_eq_iff_eq_neg.2 hf, ← hs] at hq1
      linarith
    have hp1 : p.1 = 0 := (mul_eq_zero.1 hap).resolve_left (Nat.cast_ne_zero.2 ha.ne')
    exact Prod.ext (by linarith) hs
  · exfalso
    have hp1 := hp.eq_one
    have hq1 := hq.eq_one
    rw [hf, hs] at hp1
    linarith

end IsDefinitelyLeastSolution

/-- The equation `1 * x + 1 * y = 1` admits no definitely least solution, since both `(1, 0)` and
`(0, 1)` are solutions, forcing `|u| ≤ 0` and `|v| ≤ 0`. -/
theorem not_exists_isDefinitelyLeastSolution_one_one :
    ¬ ∃ p : ℤ × ℤ, IsDefinitelyLeastSolution 1 1 p := by
  rintro ⟨⟨u, v⟩, hp⟩
  have h10 : ((1 : ℕ) : ℤ) * 1 + ((1 : ℕ) : ℤ) * 0 = 1 := by norm_num
  have h01 : ((1 : ℕ) : ℤ) * 0 + ((1 : ℕ) : ℤ) * 1 = 1 := by norm_num
  have hu : |u| ≤ 0 := by simpa using hp.abs_fst_le h01
  have hv : |v| ≤ 0 := by simpa using hp.abs_snd_le h10
  have hu0 : u = 0 := abs_eq_zero.1 (le_antisymm hu (abs_nonneg u))
  have hv0 : v = 0 := abs_eq_zero.1 (le_antisymm hv (abs_nonneg v))
  have heq := hp.eq_one
  simp [hu0, hv0] at heq

private lemma bezout_param_of_sol {a b : ℕ} {x₀ y₀ x y : ℤ} (hb : 0 < b)
    (hsol : (a : ℤ) * x₀ + (b : ℤ) * y₀ = 1) (hxy : (a : ℤ) * x + (b : ℤ) * y = 1) :
    ∃ k : ℤ, x = x₀ + k * (b : ℤ) ∧ y = y₀ - k * (a : ℤ) := by
  have hdiff : (a : ℤ) * (x - x₀) = (b : ℤ) * (y₀ - y) := by linarith
  have hbdvd : (b : ℤ) ∣ x - x₀ := by
    refine ⟨x₀ * (y₀ - y) + y₀ * (x - x₀), ?_⟩
    have h1 : (x - x₀) * ((a : ℤ) * x₀ + (b : ℤ) * y₀) = x - x₀ := by rw [hsol, mul_one]
    calc
      x - x₀ = (a : ℤ) * (x - x₀) * x₀ + (b : ℤ) * (y₀ * (x - x₀)) := by linarith
      _ = (b : ℤ) * (y₀ - y) * x₀ + (b : ℤ) * (y₀ * (x - x₀)) := by rw [hdiff]
      _ = (b : ℤ) * (x₀ * (y₀ - y) + y₀ * (x - x₀)) := by ring
  obtain ⟨k, hk⟩ := hbdvd
  refine ⟨k, by linarith, ?_⟩
  have hbmul : (b : ℤ) * (y₀ - y) = (b : ℤ) * (k * (a : ℤ)) := by
    calc
      (b : ℤ) * (y₀ - y) = (a : ℤ) * (x - x₀) := hdiff.symm
      _ = (a : ℤ) * ((b : ℤ) * k) := by rw [hk]
      _ = (b : ℤ) * (k * (a : ℤ)) := by ring
  have hy : y₀ - y = k * (a : ℤ) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hb.ne') hbmul
  linarith

private lemma two_mul_abs_le_iff_le_abs_shift {z m : ℤ} (hm : 0 < m) :
    2 * |z| ≤ m ↔ ∀ k : ℤ, |z| ≤ |z + k * m| := by
  constructor
  · intro h2 k
    rcases le_or_gt k 0 with hk | hk
    · rcases eq_or_lt_of_le hk with rfl | hkneg
      · simp
      · have hle : k ≤ -1 := by omega
        have hkm : k * m ≤ -m := by nlinarith
        have htri : m ≤ |k * m| := by
          rw [abs_of_nonpos (by nlinarith : k * m ≤ 0)]
          linarith
        have h1 : |k * m| - |z| ≤ |z + k * m| := by
          have := abs_sub_abs_le_abs_sub (k * m) (-z)
          simpa [add_comm, sub_neg_eq_add] using this
        linarith
    · have hge : 1 ≤ k := by omega
      have hkm : m ≤ k * m := by nlinarith
      have htri : m ≤ |k * m| := by
        rw [abs_of_nonneg (by nlinarith : 0 ≤ k * m)]
        exact hkm
      have h1 : |k * m| - |z| ≤ |z + k * m| := by
        have := abs_sub_abs_le_abs_sub (k * m) (-z)
        simpa [add_comm, sub_neg_eq_add] using this
      linarith
  · intro hall
    rcases le_total 0 z with hz | hz
    · have h := hall (-1)
      rw [abs_of_nonneg hz] at h
      have h' : z ≤ |z - m| := by
        have hsub : z + -1 * m = z - m := by ring
        rwa [hsub] at h
      rcases le_or_gt (z - m) 0 with hzm | hzm
      · rw [abs_of_nonpos hzm] at h'
        rw [abs_of_nonneg hz]
        linarith
      · rw [abs_of_pos hzm] at h'
        linarith
    · have h := hall 1
      rw [abs_of_nonpos hz] at h
      have h' : -z ≤ |z + m| := by
        have hadd : z + 1 * m = z + m := by ring
        rwa [hadd] at h
      rcases le_or_gt (z + m) 0 with hzm | hzm
      · rw [abs_of_nonpos hzm] at h'
        linarith
      · rw [abs_of_pos hzm] at h'
        rw [abs_of_nonpos hz]
        linarith

private lemma isDefinitelyLeastSolution_iff_two_mul_abs_le_of_pos {a b : ℕ} {x₀ y₀ : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hsol : (a : ℤ) * x₀ + (b : ℤ) * y₀ = 1) :
    IsDefinitelyLeastSolution a b (x₀, y₀) ↔ 2 * |x₀| ≤ (b : ℤ) ∧ 2 * |y₀| ≤ (a : ℤ) := by
  have ha' : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.2 ha
  have hb' : (0 : ℤ) < (b : ℤ) := Nat.cast_pos.2 hb
  constructor
  · intro hdls
    refine ⟨(two_mul_abs_le_iff_le_abs_shift hb').2 fun k ↦ ?_,
            (two_mul_abs_le_iff_le_abs_shift ha').2 fun k ↦ ?_⟩
    · have hshift : (a : ℤ) * (x₀ + k * (b : ℤ)) + (b : ℤ) * (y₀ - k * (a : ℤ)) = 1 := by
        linarith
      exact hdls.abs_fst_le hshift
    · have hshift : (a : ℤ) * (x₀ - k * (b : ℤ)) + (b : ℤ) * (y₀ + k * (a : ℤ)) = 1 := by
        linarith
      exact hdls.abs_snd_le hshift
  · rintro ⟨hx, hy⟩
    refine ⟨hsol, fun x y hxy ↦ ?_⟩
    obtain ⟨k, rfl, rfl⟩ := bezout_param_of_sol hb hsol hxy
    refine ⟨(two_mul_abs_le_iff_le_abs_shift hb').1 hx k, ?_⟩
    have := (two_mul_abs_le_iff_le_abs_shift ha').1 hy (-k)
    simpa [sub_eq_add_neg, neg_mul] using this

/-- Integer characterization of Levit's definitely least solution: a solution `(x₀, y₀)` of
`a * x + b * y = 1` (with `1 < a` and `1 < b`) is the d.l.s. iff
`2 * |x₀| ≤ b` and `2 * |y₀| ≤ a`. -/
theorem isDefinitelyLeastSolution_iff_two_mul_abs_le {a b : ℕ} {x₀ y₀ : ℤ}
    (ha : 1 < a) (hb : 1 < b) (hsol : (a : ℤ) * x₀ + (b : ℤ) * y₀ = 1) :
    IsDefinitelyLeastSolution a b (x₀, y₀) ↔ 2 * |x₀| ≤ (b : ℤ) ∧ 2 * |y₀| ≤ (a : ℤ) :=
  isDefinitelyLeastSolution_iff_two_mul_abs_le_of_pos (Nat.zero_lt_of_lt ha)
    (Nat.zero_lt_of_lt hb) hsol

/-- Natural-number characterization of Levit's definitely least solution: for `1 < a` and `1 < b`,
`(x₀, y₀)` is the d.l.s. of `a * x + b * y = 1` iff `a * x₀ + b * y₀ = 1`, `2 * x₀.natAbs ≤ b`,
and `2 * y₀.natAbs ≤ a`. -/
theorem isDefinitelyLeastSolution_iff_two_mul_natAbs_le {a b : ℕ} {x₀ y₀ : ℤ}
    (ha : 1 < a) (hb : 1 < b) :
    IsDefinitelyLeastSolution a b (x₀, y₀) ↔
      (a : ℤ) * x₀ + (b : ℤ) * y₀ = 1 ∧ 2 * x₀.natAbs ≤ b ∧ 2 * y₀.natAbs ≤ a := by
  constructor
  · intro hdls
    have h := (isDefinitelyLeastSolution_iff_two_mul_abs_le ha hb hdls.eq_one).1 hdls
    have hx : ((2 * x₀.natAbs : ℕ) : ℤ) ≤ (b : ℤ) := by
      simpa [Nat.cast_mul, Int.natCast_natAbs] using h.1
    have hy : ((2 * y₀.natAbs : ℕ) : ℤ) ≤ (a : ℤ) := by
      simpa [Nat.cast_mul, Int.natCast_natAbs] using h.2
    exact ⟨hdls.eq_one, Int.ofNat_le.1 hx, Int.ofNat_le.1 hy⟩
  · rintro ⟨hsol, hx, hy⟩
    have hx' : 2 * |x₀| ≤ (b : ℤ) := by
      simpa [Nat.cast_mul, Int.natCast_natAbs] using Int.ofNat_le.2 hx
    have hy' : 2 * |y₀| ≤ (a : ℤ) := by
      simpa [Nat.cast_mul, Int.natCast_natAbs] using Int.ofNat_le.2 hy
    exact (isDefinitelyLeastSolution_iff_two_mul_abs_le ha hb hsol).2 ⟨hx', hy'⟩

/-- Real half-bound characterization of Levit's definitely least solution: for `1 < a` and `1 < b`,
a solution `(x₀, y₀)` of `a * x + b * y = 1` is the d.l.s. iff
`|(x₀ : ℝ)| ≤ (b : ℝ) / 2` and `|(y₀ : ℝ)| ≤ (a : ℝ) / 2`. -/
theorem isDefinitelyLeastSolution_iff_abs_le_half {a b : ℕ} {x₀ y₀ : ℤ}
    (ha : 1 < a) (hb : 1 < b) (hsol : (a : ℤ) * x₀ + (b : ℤ) * y₀ = 1) :
    IsDefinitelyLeastSolution a b (x₀, y₀) ↔
      |(x₀ : ℝ)| ≤ (b : ℝ) / 2 ∧ |(y₀ : ℝ)| ≤ (a : ℝ) / 2 := by
  rw [isDefinitelyLeastSolution_iff_two_mul_abs_le ha hb hsol]
  constructor
  · rintro ⟨hx, hy⟩
    have hxR : (2 : ℝ) * |(x₀ : ℝ)| ≤ (b : ℝ) := by exact_mod_cast hx
    have hyR : (2 : ℝ) * |(y₀ : ℝ)| ≤ (a : ℝ) := by exact_mod_cast hy
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩
    have hxR : (2 : ℝ) * |(x₀ : ℝ)| ≤ (b : ℝ) := by linarith
    have hyR : (2 : ℝ) * |(y₀ : ℝ)| ≤ (a : ℝ) := by linarith
    exact ⟨by exact_mod_cast hxR, by exact_mod_cast hyR⟩

/-- Rational half-bound characterization of Levit's definitely least solution: for `1 < a` and
`1 < b`, a solution `(x₀, y₀)` of `a * x + b * y = 1` is the d.l.s. iff
`|(x₀ : ℚ)| ≤ (b : ℚ) / 2` and `|(y₀ : ℚ)| ≤ (a : ℚ) / 2`. -/
theorem isDefinitelyLeastSolution_iff_abs_le_half_rat {a b : ℕ} {x₀ y₀ : ℤ}
    (ha : 1 < a) (hb : 1 < b) (hsol : (a : ℤ) * x₀ + (b : ℤ) * y₀ = 1) :
    IsDefinitelyLeastSolution a b (x₀, y₀) ↔
      |(x₀ : ℚ)| ≤ (b : ℚ) / 2 ∧ |(y₀ : ℚ)| ≤ (a : ℚ) / 2 := by
  rw [isDefinitelyLeastSolution_iff_two_mul_abs_le ha hb hsol]
  constructor
  · rintro ⟨hx, hy⟩
    have hxQ : (2 : ℚ) * |(x₀ : ℚ)| ≤ (b : ℚ) := by exact_mod_cast hx
    have hyQ : (2 : ℚ) * |(y₀ : ℚ)| ≤ (a : ℚ) := by exact_mod_cast hy
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hy⟩
    have hxQ : (2 : ℚ) * |(x₀ : ℚ)| ≤ (b : ℚ) := by linarith
    have hyQ : (2 : ℚ) * |(y₀ : ℚ)| ≤ (a : ℚ) := by linarith
    exact ⟨by exact_mod_cast hxQ, by exact_mod_cast hyQ⟩

/-- Real half-bound characterization under the standing assumption `1 < a < b`. -/
theorem isDefinitelyLeastSolution_iff_abs_le_half_of_lt {a b : ℕ} {x₀ y₀ : ℤ}
    (ha : 1 < a) (hab : a < b) (hsol : (a : ℤ) * x₀ + (b : ℤ) * y₀ = 1) :
    IsDefinitelyLeastSolution a b (x₀, y₀) ↔
      |(x₀ : ℝ)| ≤ (b : ℝ) / 2 ∧ |(y₀ : ℝ)| ≤ (a : ℝ) / 2 :=
  isDefinitelyLeastSolution_iff_abs_le_half ha (ha.trans hab) hsol

/-- Computable canonical candidate for the definitely least solution of `a * x + b * y = 1`.
Returns `(1, 0)` when `a = 1 < b`, `(0, 1)` when `1 < a` and `b = 1`, and reduces `Nat.gcdA a b`
modulo `b` into the balanced interval `(-b/2, b/2]` otherwise. -/
@[expose]
def definitelyLeastSolution (a b : ℕ) : ℤ × ℤ :=
  if a = 1 ∧ 1 < b then
    (1, 0)
  else if 1 < a ∧ b = 1 then
    (0, 1)
  else
    let r : ℤ := Nat.gcdA a b % (b : ℤ)
    let u : ℤ := if 2 * r ≤ (b : ℤ) then r else r - (b : ℤ)
    let v : ℤ := (1 - (a : ℤ) * u) / (b : ℤ)
    (u, v)

/-- Definitional unfolding of `definitelyLeastSolution`. -/
theorem definitelyLeastSolution_def (a b : ℕ) :
    definitelyLeastSolution a b =
      if a = 1 ∧ 1 < b then
        (1, 0)
      else if 1 < a ∧ b = 1 then
        (0, 1)
      else
        let r : ℤ := Nat.gcdA a b % (b : ℤ)
        let u : ℤ := if 2 * r ≤ (b : ℤ) then r else r - (b : ℤ)
        let v : ℤ := (1 - (a : ℤ) * u) / (b : ℤ)
        (u, v) :=
  rfl

private lemma definitelyLeastSolution_spec_of_gt_one {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b) :
    IsDefinitelyLeastSolution a b (definitelyLeastSolution a b) := by
  have h1 : ¬ (a = 1 ∧ 1 < b) := by omega
  have h2 : ¬ (1 < a ∧ b = 1) := by omega
  rw [definitelyLeastSolution_def, ite_eq_right h1, ite_eq_right h2]
  dsimp only
  set r : ℤ := Nat.gcdA a b % (b : ℤ)
  set u : ℤ := if 2 * r ≤ (b : ℤ) then r else r - (b : ℤ)
  set v : ℤ := (1 - (a : ℤ) * u) / (b : ℤ)
  have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hb_pos)
  have hr_lt : r < (b : ℤ) := Int.emod_lt_of_pos _ hb_pos
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have hrmod : (b : ℤ) ∣ Nat.gcdA a b - r := by
    refine ⟨Nat.gcdA a b / (b : ℤ), ?_⟩
    have := Int.mul_ediv_add_emod (Nat.gcdA a b) (b : ℤ)
    linarith
  have humod : (b : ℤ) ∣ Nat.gcdA a b - u := by
    by_cases hle : 2 * r ≤ (b : ℤ)
    · simpa [u, hle] using hrmod
    · obtain ⟨q, hq⟩ := hrmod
      refine ⟨q + 1, ?_⟩
      have hu_eq : u = r - (b : ℤ) := by simp [u, hle]
      rw [hu_eq]
      linarith
  have hbdvd : (b : ℤ) ∣ 1 - (a : ℤ) * u := by
    obtain ⟨q, hq⟩ := humod
    refine ⟨Nat.gcdB a b + (a : ℤ) * q, ?_⟩
    have h1' : (a : ℤ) * (Nat.gcdA a b - u) = (a : ℤ) * ((b : ℤ) * q) := by rw [hq]
    linarith
  have hsol : (a : ℤ) * u + (b : ℤ) * v = 1 := by
    have hv : (b : ℤ) * v = 1 - (a : ℤ) * u := Int.mul_ediv_cancel' hbdvd
    linarith
  have hu_le : 2 * |u| ≤ (b : ℤ) := by
    by_cases hle : 2 * r ≤ (b : ℤ)
    · have hu_eq : u = r := by simp [u, hle]
      rw [hu_eq, abs_of_nonneg hr_nonneg]
      exact hle
    · have hu_eq : u = r - (b : ℤ) := by simp [u, hle]
      rw [hu_eq, abs_of_nonpos (by omega : r - (b : ℤ) ≤ 0)]
      omega
  have hv_le : 2 * |v| ≤ (a : ℤ) := by
    have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
    have hbv : (b : ℤ) * (2 * |v|) = |2 - 2 * (a : ℤ) * u| := by
      have h1' : (b : ℤ) * (2 * v) = 2 - 2 * (a : ℤ) * u := by linarith
      calc
        (b : ℤ) * (2 * |v|) = |(b : ℤ)| * |2 * v| := by
          rw [abs_of_pos hb_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
        _ = |(b : ℤ) * (2 * v)| := (abs_mul _ _).symm
        _ = |2 - 2 * (a : ℤ) * u| := by rw [h1']
    by_cases hlt : 2 * |u| < (b : ℤ)
    · have h2u : 2 * |u| ≤ (b : ℤ) - 1 := by omega
      have habs : |2 * (a : ℤ) * u| = (a : ℤ) * (2 * |u|) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos ha_pos]
        ring
      have htri : |2 - 2 * (a : ℤ) * u| ≤ 2 + |2 * (a : ℤ) * u| := by
        have := abs_sub (2 : ℤ) (2 * (a : ℤ) * u)
        have h2a : |(2 : ℤ)| = 2 := by norm_num
        linarith
      have hstrict : (b : ℤ) * (2 * |v|) < (b : ℤ) * ((a : ℤ) + 1) := by
        have ha2 : (2 : ℤ) ≤ (a : ℤ) := by omega
        have hb2 : (2 : ℤ) ≤ (b : ℤ) := by omega
        nlinarith
      have : 2 * |v| < (a : ℤ) + 1 := by nlinarith
      omega
    · have heq : 2 * |u| = (b : ℤ) := by omega
      have hu_pos : 0 < u := by
        by_cases hle : 2 * r ≤ (b : ℤ)
        · have hur : u = r := by simp [u, hle]
          rw [hur] at heq ⊢
          rw [abs_of_nonneg hr_nonneg] at heq
          omega
        · have hur : u = r - (b : ℤ) := by simp [u, hle]
          rw [hur] at heq
          rw [abs_of_nonpos (by omega : r - (b : ℤ) ≤ 0)] at heq
          omega
      have h2u_eq : 2 * u = (b : ℤ) := by
        rw [abs_of_pos hu_pos] at heq
        exact heq
      have h2au : 2 * (a : ℤ) * u = (a : ℤ) * (b : ℤ) := by
        calc
          2 * (a : ℤ) * u = (a : ℤ) * (2 * u) := by ring
          _ = (a : ℤ) * (b : ℤ) := by rw [h2u_eq]
      have hbv_abs : (b : ℤ) * (2 * |v|) = (a : ℤ) * (b : ℤ) - 2 := by
        have hab2 : (2 : ℤ) ≤ (a : ℤ) * (b : ℤ) := by
          have ha2 : (2 : ℤ) ≤ (a : ℤ) := by omega
          have hb2 : (2 : ℤ) ≤ (b : ℤ) := by omega
          nlinarith
        rw [hbv, h2au, abs_of_nonpos (by linarith : 2 - (a : ℤ) * (b : ℤ) ≤ 0)]
        ring
      have : (b : ℤ) * (2 * |v|) ≤ (b : ℤ) * (a : ℤ) := by linarith
      nlinarith
  exact (isDefinitelyLeastSolution_iff_two_mul_abs_le ha hb hsol).2 ⟨hu_le, hv_le⟩

/-- The computable witness `definitelyLeastSolution a b` is the definitely least solution of
`a * x + b * y = 1` whenever `1 < a`, `1 < b`, and `a.Coprime b`. -/
theorem definitelyLeastSolution_spec {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b) :
    IsDefinitelyLeastSolution a b (definitelyLeastSolution a b) :=
  definitelyLeastSolution_spec_of_gt_one ha hb hcop

/-- For coprime positive integers `a` and `b` not both equal to `1`, the linear Diophantine
equation `a * x + b * y = 1` has a unique definitely least solution. -/
theorem existsUnique_isDefinitelyLeastSolution {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (hne : ¬ (a = 1 ∧ b = 1)) :
    ∃! p : ℤ × ℤ, IsDefinitelyLeastSolution a b p := by
  have hex : IsDefinitelyLeastSolution a b (definitelyLeastSolution a b) := by
    by_cases ha1 : a = 1
    · have hb1 : 1 < b := by omega
      have hdef : definitelyLeastSolution a b = (1, 0) := by
        rw [definitelyLeastSolution_def, ite_eq_left ⟨ha1, hb1⟩]
      rw [hdef]
      have hsol : (a : ℤ) * 1 + (b : ℤ) * 0 = 1 := by simp [ha1]
      refine (isDefinitelyLeastSolution_iff_two_mul_abs_le_of_pos ha hb hsol).2 ⟨?_, ?_⟩
      · have h1 : |(1 : ℤ)| = 1 := by norm_num
        rw [h1]
        omega
      · have h0 : |(0 : ℤ)| = 0 := by norm_num
        rw [h0]
        omega
    · by_cases hb1 : b = 1
      · have ha1' : 1 < a := by omega
        have hdef : definitelyLeastSolution a b = (0, 1) := by
          rw [definitelyLeastSolution_def, ite_eq_right (fun h ↦ ha1 h.1),
            ite_eq_left ⟨ha1', hb1⟩]
        rw [hdef]
        have hsol : (a : ℤ) * 0 + (b : ℤ) * 1 = 1 := by simp [hb1]
        refine (isDefinitelyLeastSolution_iff_two_mul_abs_le_of_pos ha hb hsol).2 ⟨?_, ?_⟩
        · have h0 : |(0 : ℤ)| = 0 := by norm_num
          rw [h0]
          omega
        · have h1 : |(1 : ℤ)| = 1 := by norm_num
          rw [h1]
          omega
      · exact definitelyLeastSolution_spec (by omega) (by omega) hcop
  exact ⟨definitelyLeastSolution a b, hex, fun q hq ↦ hq.unique ha hb hex⟩

/-- For coprime integers `1 < a` and `1 < b`, the linear Diophantine equation `a * x + b * y = 1`
has a unique definitely least solution. -/
theorem existsUnique_isDefinitelyLeastSolution_of_gt_one {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) :
    ∃! p : ℤ × ℤ, IsDefinitelyLeastSolution a b p :=
  existsUnique_isDefinitelyLeastSolution (Nat.zero_lt_of_lt ha) (Nat.zero_lt_of_lt hb) hcop
    (by omega)

/-- For `1 < a`, `1 < b`, and `a.Coprime b`, a pair `p` is the definitely least solution of
`a * x + b * y = 1` iff `p = definitelyLeastSolution a b`. -/
theorem isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution {a b : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b) {p : ℤ × ℤ} :
    IsDefinitelyLeastSolution a b p ↔ p = definitelyLeastSolution a b := by
  have hspec := definitelyLeastSolution_spec ha hb hcop
  exact ⟨fun hp ↦ hp.unique (Nat.zero_lt_of_lt ha) (Nat.zero_lt_of_lt hb) hspec,
    fun h ↦ h ▸ hspec⟩

namespace IsDefinitelyLeastSolution

/-- When `1 < b`, the first coordinate of the definitely least solution of `a * x + b * y = 1` is
nonzero. -/
theorem fst_ne_zero {a b : ℕ} {u v : ℤ} (hb : 1 < b)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : u ≠ 0 := by
  intro hu
  have hbv : (b : ℤ) * v = 1 := by
    have h := huv.eq_one
    rw [hu, mul_zero, zero_add] at h
    exact h
  have hdvd : (b : ℤ) ∣ 1 := ⟨v, hbv.symm⟩
  have hble : b ≤ 1 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hdvd)
  omega

/-- When `1 < a`, the second coordinate of the definitely least solution of `a * x + b * y = 1` is
nonzero. -/
theorem snd_ne_zero {a b : ℕ} {u v : ℤ} (ha : 1 < a)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : v ≠ 0 := by
  intro hv
  have hau : (a : ℤ) * u = 1 := by
    have h := huv.eq_one
    rw [hv, mul_zero, add_zero] at h
    exact h
  have hdvd : (a : ℤ) ∣ 1 := ⟨u, hau.symm⟩
  have hale : a ≤ 1 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hdvd)
  omega

/-- When `1 < b`, the first coordinate of the d.l.s. has positive `natAbs`. -/
theorem fst_natAbs_pos {a b : ℕ} {u v : ℤ} (hb : 1 < b)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : 0 < u.natAbs :=
  Int.natAbs_pos.2 (huv.fst_ne_zero hb)

/-- When `1 < a`, the second coordinate of the d.l.s. has positive `natAbs`. -/
theorem snd_natAbs_pos {a b : ℕ} {u v : ℤ} (ha : 1 < a)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : 0 < v.natAbs :=
  Int.natAbs_pos.2 (huv.snd_ne_zero ha)

/-- For `1 < a` and `1 < b`, the d.l.s. `(u, v)` satisfies `2 * u.natAbs ≤ b`. -/
theorem two_mul_fst_natAbs_le {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hb : 1 < b)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : 2 * u.natAbs ≤ b :=
  ((isDefinitelyLeastSolution_iff_two_mul_natAbs_le ha hb).1 huv).2.1

/-- For `1 < a` and `1 < b`, the d.l.s. `(u, v)` satisfies `2 * v.natAbs ≤ a`. -/
theorem two_mul_snd_natAbs_le {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hb : 1 < b)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : 2 * v.natAbs ≤ a :=
  ((isDefinitelyLeastSolution_iff_two_mul_natAbs_le ha hb).1 huv).2.2

/-- Under `1 < a < b`, the d.l.s. `(u, v)` satisfies the strict inequality `2 * u.natAbs < b`. -/
theorem two_mul_fst_natAbs_lt {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hab : a < b)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : 2 * u.natAbs < b := by
  have hb : 1 < b := ha.trans hab
  have hle : 2 * u.natAbs ≤ b := huv.two_mul_fst_natAbs_le ha hb
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hsol : (a : ℤ) * u + (b : ℤ) * v = 1 := huv.eq_one
    have h2 : (u.natAbs : ℤ) ∣ (b : ℤ) := by
      refine ⟨2, ?_⟩
      have heq' : b = u.natAbs * 2 := by omega
      exact_mod_cast heq'
    have h2u : (u.natAbs : ℤ) ∣ u := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith⟩
      · exact ⟨-1, by linarith⟩
    have hdvd1 : (u.natAbs : ℤ) ∣ 1 := by
      rw [← hsol]
      exact dvd_add (dvd_mul_of_dvd_right h2u (a : ℤ)) (dvd_mul_of_dvd_left h2 v)
    have hu1 : u.natAbs = 1 := Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.1 hdvd1)
    omega

/-- For `1 < a` and `1 < b`, the d.l.s. `(u, v)` satisfies `u.natAbs < b`. -/
theorem fst_natAbs_lt {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hb : 1 < b)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : u.natAbs < b := by
  have hpos := huv.fst_natAbs_pos hb
  have hle := huv.two_mul_fst_natAbs_le ha hb
  omega

/-- For `1 < a` and `1 < b`, the d.l.s. `(u, v)` satisfies `v.natAbs < a`. -/
theorem snd_natAbs_lt {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hb : 1 < b)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : v.natAbs < a := by
  have hpos := huv.snd_natAbs_pos ha
  have hle := huv.two_mul_snd_natAbs_le ha hb
  omega

/-- For `1 < a` and `1 < b`, the coordinates of the d.l.s. `(u, v)` have strictly opposite
signs: either `u < 0 ∧ 0 < v` or `0 < u ∧ v < 0`. -/
theorem neg_and_pos_or_pos_and_neg {a b : ℕ} {u v : ℤ} (ha : 1 < a) (hb : 1 < b)
    (huv : IsDefinitelyLeastSolution a b (u, v)) : (u < 0 ∧ 0 < v) ∨ (0 < u ∧ v < 0) := by
  have hu0 : u ≠ 0 := huv.fst_ne_zero hb
  have hv0 : v ≠ 0 := huv.snd_ne_zero ha
  have hsol : (a : ℤ) * u + (b : ℤ) * v = 1 := huv.eq_one
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by omega
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by omega
  rcases lt_or_gt_of_ne hu0 with hu | hu <;> rcases lt_or_gt_of_ne hv0 with hv | hv
  · exfalso; nlinarith
  · exact Or.inl ⟨hu, hv⟩
  · exact Or.inr ⟨hu, hv⟩
  · exfalso; nlinarith

end IsDefinitelyLeastSolution

/-! ### Concrete sanity benchmarks -/

/-- Concrete sanity check: the d.l.s. of `9 * x + 13 * y = 1` is `(3, -2)`. -/
theorem definitelyLeastSolution_9_13 : definitelyLeastSolution 9 13 = (3, -2) := by
  symm
  rw [← isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
    (by decide), isDefinitelyLeastSolution_iff_two_mul_natAbs_le (by decide) (by decide)]
  decide

/-- Concrete sanity check: the d.l.s. of `8 * x + 13 * y = 1` is `(5, -3)`. -/
theorem definitelyLeastSolution_8_13 : definitelyLeastSolution 8 13 = (5, -3) := by
  symm
  rw [← isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
    (by decide), isDefinitelyLeastSolution_iff_two_mul_natAbs_le (by decide) (by decide)]
  decide

/-- Concrete sanity check: the d.l.s. of `7 * x + 16 * y = 1` is `(7, -3)`. -/
theorem definitelyLeastSolution_7_16 : definitelyLeastSolution 7 16 = (7, -3) := by
  symm
  rw [← isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
    (by decide), isDefinitelyLeastSolution_iff_two_mul_natAbs_le (by decide) (by decide)]
  decide

/-- Concrete sanity check: the d.l.s. of `7 * x + 11 * y = 1` is `(-3, 2)`. -/
theorem definitelyLeastSolution_7_11 : definitelyLeastSolution 7 11 = (-3, 2) := by
  symm
  rw [← isDefinitelyLeastSolution_iff_eq_definitelyLeastSolution (by decide) (by decide)
    (by decide), isDefinitelyLeastSolution_iff_two_mul_natAbs_le (by decide) (by decide)]
  decide

end Papers.arxiv_2406_09848
