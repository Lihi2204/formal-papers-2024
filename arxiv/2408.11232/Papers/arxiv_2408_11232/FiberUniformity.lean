module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher and Sofia Zotova,
   "Large sum-free sets in finite vector spaces I", arXiv:2408.11232 (v2),
   https://arxiv.org/abs/2408.11232. Original paper copyright (c) 2024 Christian Reiher and
   Sofia Zotova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_11232.HierarchyDefs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2408_11232.KneserConsequences

/-!
# Sorted Coordinate Fibers, Kneser Index Bounds, and Fiber Uniformity

This module formalizes the sorted coordinate-fiber infrastructure, the shared Cauchy--Davenport and
Kneser fiber-index inequality, the sparse-support fiber bounds (`\label{clm:2}`
and `\label{clm:3}`), and the dense-support $L^1$ fiber-uniformity theorem from
Section 4 of Christian Reiher and Sofia Zotova, *Large sum-free sets in finite
vector spaces I* (`arXiv:2408.11232v2`):

1. **Coordinate slices, fiber unions, and `1`-indexed antitone fiber enumeration**:
   Using `ZMod.headTailLinearEquiv`, we define first-coordinate slices `ZMod.coordSlice`, indexed
   slice unions `ZMod.fiberUnion`, the nonempty-fiber count `ZMod.nonemptyFiberCount`, and the
   descending cardinality enumeration `ZMod.sortedFiberEquiv`, `ZMod.sortedFiberCoord` (`b_i`),
   `ZMod.sortedFiberSlice` (`B_i`), and `ZMod.sortedFiberPrefix` (`C_r`). We establish antitone
   cardinality ordering, exact `i ≤ ℓ` nonemptiness, prefix cardinality `#C_r = r`, and fiber-sum
   partition identities.
2. **Shared Kneser and Cauchy--Davenport sorted-fiber index inequality**:
   For any odd prime `p`, dimension `n ≥ 2`, sum-free set `A ⊆ Fin n → ZMod p`, and indices
   `1 ≤ r, s, t ≤ ℓ` with `Odd r` and `p + 1 ≤ r + s + t`, we prove both the cleared-denominator
   bounds `|B_r| + |B_s| + |B_t| ≤ (p + 1) p ^ (n - 2)` and `|B_r| + |B_s| ≤ p ^ (n - 1)` and the
   normalized `β_i = |B_i| / p ^ (n - 2)` real bounds.
3. **Sparse-support bounds and prefix sumset disjointness**:
   When `p = 6 * m - 1` (`2 ≤ m`) is prime, `(2 * m - 1) p ^ (n - 1) ≤ |A|`, and `ℓ ≤ p - 3`, we
   prove `ℓ ≤ 2 * m + 2`, `p ^ (n - 1) < 2 |B_{2m - 1}|`, `B_i ± B_j = univ` for
   `1 ≤ i, j ≤ 2 * m - 1`, and that `C_{2m - 1}` is a `(2 * m - 1)`-element sum-free subset of the
   coordinate projection `S` with `C_{2m - 1} ± C_{2m - 1}` disjoint from `S`.
4. **Dense-support $L^1$ fiber uniformity and concrete witness**:
   When at most two coordinate fibers are empty (`p - 2 ≤ ℓ`), summing the index inequality over
   `[1, m] × [1, 3]` and `[2m + 1, 3m]` yields `U = |B_{3m}|` satisfying
   `∑_{k ∈ ZMod p} ||A_k| - U| ≤ 2 p ^ (n - 1)`, in nonempty-fiber-count, empty-fiber-count, and
   indexed slice-family forms, accompanied by a concrete witness on `Fin 2 → ZMod 11`.

## Main declarations

* `ZMod.coordSlice`, `ZMod.fiberUnion`, `ZMod.nonemptyFiberCount`, `ZMod.sortedFiberEquiv`,
  `ZMod.sortedFiberCoord`, `ZMod.sortedFiberSlice`, `ZMod.sortedFiberPrefix`,
  `ZMod.ncard_sortedFiberSlice_antitone`, `ZMod.nonempty_sortedFiberSlice_iff`,
  `ZMod.sum_Icc_p_ncard_sortedFiberSlice`: coordinate-slice decomposition and `1`-indexed descending
  fiber enumeration.
* `ZMod.ncard_sortedFiberSlice_triple_and_pair_le`, `ZMod.ncard_sortedFiberSlice_triple_le`,
  `ZMod.ncard_sortedFiberSlice_pair_le`, `ZMod.div_pow_sortedFiberSlice_triple_and_pair_le`:
  Cauchy--Davenport and Kneser bounds on sorted fiber cardinalities.
* `ZMod.nonemptyFiberCount_le_two_mul_add_two`, `ZMod.pow_lt_two_mul_ncard_sortedFiberSlice`,
  `ZMod.pow_div_two_lt_ncard_sortedFiberSlice`, `ZMod.sortedFiberSlice_add_and_sub_eq_univ`,
  `ZMod.sortedFiberPrefix_two_mul_sub_one_disjoint_add_sub`,
  `ZMod.exists_isSumFree_subset_coord_proj_disjoint_add_sub`: sparse-support bounds and `(2m - 1)`
  prefix sumset disjointness.
* `ZMod.sum_Icc_sortedFiberSlice_head_le_tail_add`,
  `ZMod.exists_sum_abs_ncard_fiber_sub_le_of_nonemptyFiberCount`,
  `ZMod.exists_sum_abs_ncard_fiber_sub_le`, `ZMod.exists_sum_abs_ncard_slice_sub_le`,
  `ZMod.exists_dense_sumFree_fin_two_zmod_eleven`: $L^1$ fiber uniformity when at most two fibers
  are empty, and non-vacuity witness on `Fin 2 → ZMod 11`.

## Source correspondence

Formalizes Section 4 (`\label{sec:smp}`, lines 911--1192) of Christian Reiher and Sofia Zotova,
*Large sum-free sets in finite vector spaces I*, `arXiv:2408.11232v2`:
* Sorted fibers and `\label{eq:0143}`, `\label{eq:2212}`: `ZMod.coordSlice`, `ZMod.fiberUnion`,
  `ZMod.nonemptyFiberCount`, `ZMod.sortedFiberEquiv`, `ZMod.sortedFiberCoord`,
  `ZMod.sortedFiberSlice`, `ZMod.sortedFiberPrefix`, `ZMod.ncard_sortedFiberSlice_antitone`,
  `ZMod.nonempty_sortedFiberSlice_iff`, `ZMod.sum_Icc_p_ncard_sortedFiberSlice`,
  `ZMod.sum_Icc_ncard_sortedFiberSlice_of_le`.
* `\label{clm:1}` (Claim 4.1): `ZMod.ncard_sortedFiberSlice_triple_and_pair_le`,
  `ZMod.ncard_sortedFiberSlice_triple_le`, `ZMod.ncard_sortedFiberSlice_pair_le`,
  `ZMod.div_pow_sortedFiberSlice_triple_and_pair_le`.
* `\label{clm:2}` (Claim 4.2):
  `ZMod.nonemptyFiberCount_le_two_mul_add_two`.
* `\label{clm:3}` (Claim 4.3 and consequences): `ZMod.pow_lt_two_mul_ncard_sortedFiberSlice`,
  `ZMod.pow_div_two_lt_ncard_sortedFiberSlice`, `ZMod.sortedFiberSlice_add_and_sub_eq_univ`,
  `ZMod.sortedFiberPrefix_two_mul_sub_one_disjoint_add_sub`,
  `ZMod.exists_isSumFree_subset_coord_proj_disjoint_add_sub`.
* `\label{prop:23}` (Proposition 4.2):
  `ZMod.sum_Icc_sortedFiberSlice_head_le_tail_add`,
  `ZMod.exists_sum_abs_ncard_fiber_sub_le_of_nonemptyFiberCount`,
  `ZMod.exists_sum_abs_ncard_fiber_sub_le`, `ZMod.exists_sum_abs_ncard_slice_sub_le`.

## Formalization Notes

None. (In the proof of `\label{prop:23}`, when `p + j - 3i > ℓ`, `ℓ ≥ p - 2` forces `i = 1` and
`B_{p + j - 3} = ∅`, and `\label{clm:1}` at `(1, 2, p - 2)` yields `β_1 + β_2 ≤ p < p + 1`.)
-/

public section

namespace Papers.arxiv_2408_11232

open scoped BigOperators Finset Pointwise

namespace ZMod

section CoordSlices

/-- The `k`-th first-coordinate slice `{y : Fin (n - 1) → ZMod p | (k, y) ∈ A}` of a subset
`A ⊆ Fin n → ZMod p` (`1 ≤ n`) under `ZMod.headTailLinearEquiv p hn`. -/
def coordSlice {p n : ℕ} (hn : 1 ≤ n) (A : Set (Fin n → ZMod p)) (k : ZMod p) :
    Set (Fin (n - 1) → ZMod p) :=
  {y : Fin (n - 1) → ZMod p | (headTailLinearEquiv p hn).symm (k, y) ∈ A}

theorem coordSlice_def {p n : ℕ} (hn : 1 ≤ n) (A : Set (Fin n → ZMod p)) (k : ZMod p) :
    coordSlice hn A k =
      {y : Fin (n - 1) → ZMod p | (headTailLinearEquiv p hn).symm (k, y) ∈ A} := by rfl

@[simp, grind =]
theorem mem_coordSlice_iff {p n : ℕ} {hn : 1 ≤ n} {A : Set (Fin n → ZMod p)} {k : ZMod p}
    {y : Fin (n - 1) → ZMod p} :
    y ∈ coordSlice hn A k ↔ (headTailLinearEquiv p hn).symm (k, y) ∈ A := by rfl

/-- The cardinality of `ZMod.coordSlice hn A k` equals the cardinality of the coordinate fiber
`{x ∈ A | x ⟨0, hn⟩ = k}`. -/
theorem ncard_coordSlice_eq {p n : ℕ} (hn : 1 ≤ n) (A : Set (Fin n → ZMod p)) (k : ZMod p) :
    (coordSlice hn A k).ncard = {x ∈ A | x ⟨0, hn⟩ = k}.ncard := by
  let f : (Fin (n - 1) → ZMod p) → Fin n → ZMod p :=
    fun y ↦ (headTailLinearEquiv p hn).symm (k, y)
  have hinj : Function.Injective f := fun y₁ y₂ h ↦
    congrArg Prod.snd ((headTailLinearEquiv p hn).symm.injective h)
  have himg : f '' coordSlice hn A k = {x ∈ A | x ⟨0, hn⟩ = k} := by
    ext x
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ ⟨hy, headTailLinearEquiv_symm_apply_zero p hn (k, y)⟩, ?_⟩
    rintro ⟨hxA, hx0⟩
    have hpair : (k, (headTailLinearEquiv p hn x).2) = headTailLinearEquiv p hn x :=
      Prod.ext hx0.symm rfl
    have heq : f (headTailLinearEquiv p hn x).2 = x := by
      dsimp only [f]; rw [hpair, (headTailLinearEquiv p hn).symm_apply_apply]
    exact ⟨(headTailLinearEquiv p hn x).2, heq.symm ▸ hxA, heq⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- For `[NeZero p]`, every coordinate slice of `A ⊆ Fin n → ZMod p` has cardinality at most
`p ^ (n - 1)`. -/
theorem ncard_coordSlice_le_pow {p n : ℕ} [NeZero p] (hn : 1 ≤ n) (A : Set (Fin n → ZMod p))
    (k : ZMod p) :
    (coordSlice hn A k).ncard ≤ p ^ (n - 1) := by
  refine (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ZMod.card]

/-- `ZMod.coordSlice hn A k` is nonempty if and only if `k` belongs to the first-coordinate
projection `(fun x ↦ x ⟨0, hn⟩) '' A`. -/
theorem nonempty_coordSlice_iff {p n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)} {k : ZMod p} :
    (coordSlice hn A k).Nonempty ↔ k ∈ (fun x : Fin n → ZMod p ↦ x ⟨0, hn⟩) '' A := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(headTailLinearEquiv p hn).symm (k, y), hy,
      headTailLinearEquiv_symm_apply_zero p hn (k, y)⟩
  · rintro ⟨x, hxA, rfl⟩
    refine ⟨(headTailLinearEquiv p hn x).2, ?_⟩
    change (headTailLinearEquiv p hn).symm (headTailLinearEquiv p hn x) ∈ A
    rwa [(headTailLinearEquiv p hn).symm_apply_apply]

/-- `ZMod.coordSlice hn A k` is empty if and only if `{x ∈ A | x ⟨0, hn⟩ = k}` is empty. -/
theorem coordSlice_eq_empty_iff {p n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)} {k : ZMod p} :
    coordSlice hn A k = ∅ ↔ {x ∈ A | x ⟨0, hn⟩ = k} = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty, nonempty_coordSlice_iff]
  simp [Set.Nonempty]

/-- If `A ⊆ Fin n → ZMod p` is sum-free, then `(coordSlice hn A k₁ + coordSlice hn A k₂)` is
disjoint from `coordSlice hn A (k₁ + k₂)`. -/
theorem disjoint_add_coordSlice_of_isSumFree {p n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)}
    (hA : A.IsSumFree) (k₁ k₂ : ZMod p) :
    Disjoint (coordSlice hn A k₁ + coordSlice hn A k₂) (coordSlice hn A (k₁ + k₂)) := by
  refine Set.disjoint_left.mpr fun z hz12 hz3 ↦ ?_
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.mp hz12
  have hsum : (headTailLinearEquiv p hn).symm (k₁, y₁) +
      (headTailLinearEquiv p hn).symm (k₂, y₂) =
      (headTailLinearEquiv p hn).symm (k₁ + k₂, y₁ + y₂) := by
    rw [← map_add]; rfl
  exact hA hy₁ hy₂ (hsum ▸ hz3)

/-- If `A ⊆ Fin n → ZMod p` is sum-free, then `(coordSlice hn A k₁ - coordSlice hn A k₂)` is
disjoint from `coordSlice hn A (k₁ - k₂)`. -/
theorem disjoint_sub_coordSlice_of_isSumFree {p n : ℕ} (hn : 1 ≤ n) {A : Set (Fin n → ZMod p)}
    (hA : A.IsSumFree) (k₁ k₂ : ZMod p) :
    Disjoint (coordSlice hn A k₁ - coordSlice hn A k₂) (coordSlice hn A (k₁ - k₂)) := by
  refine Set.disjoint_left.mpr fun z hz12 hz3 ↦ ?_
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_sub.mp hz12
  have hsum : (headTailLinearEquiv p hn).symm (k₂, y₂) +
      (headTailLinearEquiv p hn).symm (k₁ - k₂, y₁ - y₂) =
      (headTailLinearEquiv p hn).symm (k₁, y₁) := by
    rw [← map_add]; congr 1; ext <;> simp
  exact hA hy₂ hz3 (hsum ▸ hy₁)

/-- The subset `⨆ k : ZMod p, {k} × F k` of `Fin n → ZMod p` (`1 ≤ n`) assembled from an indexed
family of coordinate slices `F : ZMod p → Set (Fin (n - 1) → ZMod p)` via
`ZMod.headTailLinearEquiv p hn`. -/
def fiberUnion {p n : ℕ} (hn : 1 ≤ n) (F : ZMod p → Set (Fin (n - 1) → ZMod p)) :
    Set (Fin n → ZMod p) :=
  {x : Fin n → ZMod p | (headTailLinearEquiv p hn x).2 ∈ F (x ⟨0, hn⟩)}

theorem fiberUnion_def {p n : ℕ} (hn : 1 ≤ n) (F : ZMod p → Set (Fin (n - 1) → ZMod p)) :
    fiberUnion hn F =
      {x : Fin n → ZMod p | (headTailLinearEquiv p hn x).2 ∈ F (x ⟨0, hn⟩)} := by rfl

@[simp, grind =]
theorem mem_fiberUnion_iff {p n : ℕ} {hn : 1 ≤ n} {F : ZMod p → Set (Fin (n - 1) → ZMod p)}
    {x : Fin n → ZMod p} :
    x ∈ fiberUnion hn F ↔ (headTailLinearEquiv p hn x).2 ∈ F (x ⟨0, hn⟩) := by rfl

@[simp, grind =]
theorem coordSlice_fiberUnion {p n : ℕ} (hn : 1 ≤ n) (F : ZMod p → Set (Fin (n - 1) → ZMod p))
    (k : ZMod p) :
    coordSlice hn (fiberUnion hn F) k = F k := by
  ext y
  rw [mem_coordSlice_iff, mem_fiberUnion_iff, (headTailLinearEquiv p hn).apply_symm_apply,
    headTailLinearEquiv_symm_apply_zero]

/-- Under `ZMod.headTailLinearEquiv p hn`, `ZMod.fiberUnion hn F` maps onto `⋃ k, {k} ×ˢ F k`. -/
theorem image_headTailLinearEquiv_fiberUnion {p n : ℕ} (hn : 1 ≤ n)
    (F : ZMod p → Set (Fin (n - 1) → ZMod p)) :
    headTailLinearEquiv p hn '' fiberUnion hn F = ⋃ k : ZMod p, {k} ×ˢ F k := by
  ext ⟨k, y⟩
  simp only [Set.mem_image, mem_fiberUnion_iff, Set.mem_iUnion, Set.mem_prod,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨i, hik, hy⟩ ↦ ⟨(headTailLinearEquiv p hn).symm (k, y), ?_,
    (headTailLinearEquiv p hn).apply_symm_apply (k, y)⟩⟩
  · have hk : x ⟨0, hn⟩ = k := congrArg Prod.fst hxy
    have hy' : (headTailLinearEquiv p hn x).2 = y := congrArg Prod.snd hxy
    exact ⟨k, rfl, hy' ▸ hk ▸ hx⟩
  · subst hik
    rwa [(headTailLinearEquiv p hn).apply_symm_apply, headTailLinearEquiv_symm_apply_zero]

/-- The `k`-th coordinate fiber `{x ∈ fiberUnion hn F | x ⟨0, hn⟩ = k}` has cardinality
`(F k).ncard`. -/
theorem ncard_fiber_fiberUnion {p n : ℕ} (hn : 1 ≤ n)
    (F : ZMod p → Set (Fin (n - 1) → ZMod p)) (k : ZMod p) :
    {x ∈ fiberUnion hn F | x ⟨0, hn⟩ = k}.ncard = (F k).ncard := by
  rw [← ncard_coordSlice_eq hn (fiberUnion hn F) k, coordSlice_fiberUnion]

/-- For `[NeZero p]`, `(fiberUnion hn F).ncard = ∑ k : ZMod p, (F k).ncard`. -/
theorem ncard_fiberUnion {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (F : ZMod p → Set (Fin (n - 1) → ZMod p)) :
    (fiberUnion hn F).ncard = ∑ k : ZMod p, (F k).ncard := by
  classical
  let A := fiberUnion hn F
  have hfib (k : ZMod p) :
      (F k).ncard = (A.toFinset.filter fun x ↦ x ⟨0, hn⟩ = k).card := by
    rw [← ncard_fiber_fiberUnion hn F k, ← Set.ncard_coe_finset]
    congr 1; ext x; simp [A]
  simp_rw [hfib]
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _), Set.ncard_eq_toFinset_card']

/-- The number `ℓ` of nonempty first-coordinate fibers of `A ⊆ Fin n → ZMod p` (`1 ≤ n`), defined as
`((fun x ↦ x ⟨0, hn⟩) '' A).ncard`. -/
noncomputable def nonemptyFiberCount {p n : ℕ} (hn : 1 ≤ n) (A : Set (Fin n → ZMod p)) : ℕ :=
  ((fun x : Fin n → ZMod p ↦ x ⟨0, hn⟩) '' A).ncard

theorem nonemptyFiberCount_def {p n : ℕ} (hn : 1 ≤ n) (A : Set (Fin n → ZMod p)) :
    nonemptyFiberCount hn A = ((fun x : Fin n → ZMod p ↦ x ⟨0, hn⟩) '' A).ncard := by rfl

/-- For `[NeZero p]`, `ZMod.nonemptyFiberCount hn A ≤ p`. -/
theorem nonemptyFiberCount_le {p n : ℕ} [NeZero p] (hn : 1 ≤ n) (A : Set (Fin n → ZMod p)) :
    nonemptyFiberCount hn A ≤ p := by
  refine (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_zmod]

/-- If the first coordinates of `A` are contained in a finite subset `I ⊆ ZMod p` (`[NeZero p]`),
then `nonemptyFiberCount hn A ≤ I.ncard`. -/
theorem nonemptyFiberCount_le_of_subset {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod p)} {I : Set (ZMod p)} (hI : ∀ x ∈ A, x ⟨0, hn⟩ ∈ I) :
    nonemptyFiberCount hn A ≤ I.ncard := by
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hI x hx

/-- For `[NeZero p]`, `nonemptyFiberCount hn A + {k : ZMod p | coordSlice hn A k = ∅}.ncard = p`. -/
theorem nonemptyFiberCount_add_ncard_empty_eq {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) :
    nonemptyFiberCount hn A + {k : ZMod p | coordSlice hn A k = ∅}.ncard = p := by
  have hcompl : {k : ZMod p | coordSlice hn A k = ∅} =
      ((fun x : Fin n → ZMod p ↦ x ⟨0, hn⟩) '' A)ᶜ := by
    ext k
    rw [Set.mem_ofPred_eq, Set.mem_compl_iff, ← nonempty_coordSlice_iff hn,
      Set.not_nonempty_iff_eq_empty]
  rw [nonemptyFiberCount_def, hcompl, Set.ncard_add_ncard_compl, Nat.card_zmod]

/-- If at most `c` coordinate slices of `A` are empty (`[NeZero p]`), then
`p - c ≤ nonemptyFiberCount hn A`. -/
theorem sub_le_nonemptyFiberCount_of_ncard_empty_le {p n c : ℕ} [NeZero p] (hn : 1 ≤ n)
    {A : Set (Fin n → ZMod p)} (hempty : {k : ZMod p | coordSlice hn A k = ∅}.ncard ≤ c) :
    p - c ≤ nonemptyFiberCount hn A := by
  have hsum := nonemptyFiberCount_add_ncard_empty_eq hn A
  omega
end CoordSlices

section SortedFibers

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.1 : ZMod p)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)
  right_inv x := ZMod.natCast_zmod_val x

/-- Antitone fiber-sorting bijection `Fin p ≃ ZMod p` ordering residue classes `k : ZMod p` by
decreasing slice cardinality `(coordSlice hn A k).ncard`. -/
noncomputable def sortedFiberEquiv {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) : Fin p ≃ ZMod p :=
  (Tuple.sortDesc fun idx : Fin p ↦ (coordSlice hn A (finEquivZMod p idx)).ncard).trans
    (finEquivZMod p)

/-- Antitone cardinality specification of `ZMod.sortedFiberEquiv`:
`idx₁ ≤ idx₂ → (coordSlice hn A (b idx₂)).ncard ≤ (coordSlice hn A (b idx₁)).ncard`. -/
theorem antitone_ncard_coordSlice_sortedFiberEquiv {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) :
    Antitone (fun idx : Fin p ↦ (coordSlice hn A (sortedFiberEquiv hn A idx)).ncard) := by
  exact Tuple.antitone_sortDesc (fun idx : Fin p ↦ (coordSlice hn A (finEquivZMod p idx)).ncard)

/-- `1`-indexed descending fiber coordinate enumeration `b_i : ZMod p` (`1 ≤ i ≤ p`, equal to `0`
outside `[1, p]`). -/
noncomputable def sortedFiberCoord {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (i : ℕ) : ZMod p :=
  if h : 1 ≤ i ∧ i ≤ p then sortedFiberEquiv hn A ⟨i - 1, by omega⟩ else 0

theorem sortedFiberCoord_def {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (i : ℕ) :
    sortedFiberCoord hn A i =
      if h : 1 ≤ i ∧ i ≤ p then sortedFiberEquiv hn A ⟨i - 1, by omega⟩ else 0 := by rfl

/-- Evaluation of `ZMod.sortedFiberCoord` for `1 ≤ i ≤ p`. -/
theorem sortedFiberCoord_eq_sortedFiberEquiv {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    sortedFiberCoord hn A i = sortedFiberEquiv hn A ⟨i - 1, by omega⟩ := by
  simp [sortedFiberCoord_def, hi1, hip]

/-- `1`-indexed descending coordinate slices `B_i ⊆ Fin (n - 1) → ZMod p` (`coordSlice hn A (b_i)`
for `1 ≤ i ≤ p`, and `∅` outside `[1, p]`). -/
noncomputable def sortedFiberSlice {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (i : ℕ) : Set (Fin (n - 1) → ZMod p) :=
  if 1 ≤ i ∧ i ≤ p then coordSlice hn A (sortedFiberCoord hn A i) else ∅

theorem sortedFiberSlice_def {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (i : ℕ) :
    sortedFiberSlice hn A i =
      if 1 ≤ i ∧ i ≤ p then coordSlice hn A (sortedFiberCoord hn A i) else ∅ := by rfl

/-- For `1 ≤ i ≤ p`, `sortedFiberSlice hn A i = coordSlice hn A (sortedFiberCoord hn A i)`. -/
theorem sortedFiberSlice_eq_coordSlice {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) :
    sortedFiberSlice hn A i = coordSlice hn A (sortedFiberCoord hn A i) := by
  simp [sortedFiberSlice_def, hi1, hip]

/-- For `p < i`, `sortedFiberSlice hn A i = ∅`. -/
theorem sortedFiberSlice_eq_empty_of_gt_p {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {i : ℕ} (hip : p < i) :
    sortedFiberSlice hn A i = ∅ := by
  have hnot : ¬ (1 ≤ i ∧ i ≤ p) := by omega
  simp [sortedFiberSlice_def, hnot]

/-- Every `1`-indexed slice `sortedFiberSlice hn A i` has cardinality at most `p ^ (n - 1)`. -/
theorem ncard_sortedFiberSlice_le_pow {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (i : ℕ) :
    (sortedFiberSlice hn A i).ncard ≤ p ^ (n - 1) := by
  by_cases h : 1 ≤ i ∧ i ≤ p
  · rw [sortedFiberSlice_eq_coordSlice hn A h.1 h.2]
    exact ncard_coordSlice_le_pow hn A _
  · simp [sortedFiberSlice_def, h]

/-- `ZMod.sortedFiberCoord hn A` is injective on `Set.Icc 1 p`. -/
theorem injOn_sortedFiberCoord {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) :
    Set.InjOn (sortedFiberCoord hn A) (Set.Icc 1 p) := fun i hi j hj hij ↦ by
  rw [Set.mem_Icc] at hi hj
  rw [sortedFiberCoord_eq_sortedFiberEquiv hn A hi.1 hi.2,
    sortedFiberCoord_eq_sortedFiberEquiv hn A hj.1 hj.2] at hij
  have hval := congrArg Fin.val ((sortedFiberEquiv hn A).injective hij)
  dsimp only at hval; omega

/-- The `1`-indexed prefix set `C_r = {b_1, ..., b_r} ⊆ ZMod p` of `sortedFiberCoord hn A`. -/
noncomputable def sortedFiberPrefix {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (r : ℕ) : Set (ZMod p) :=
  sortedFiberCoord hn A '' Set.Icc 1 r

theorem sortedFiberPrefix_def {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) (r : ℕ) :
    sortedFiberPrefix hn A r = sortedFiberCoord hn A '' Set.Icc 1 r := by rfl

@[simp, grind =]
theorem mem_sortedFiberPrefix_iff {p n : ℕ} [NeZero p] {hn : 1 ≤ n}
    {A : Set (Fin n → ZMod p)} {r : ℕ} {k : ZMod p} :
    k ∈ sortedFiberPrefix hn A r ↔ ∃ i : ℕ, (1 ≤ i ∧ i ≤ r) ∧ sortedFiberCoord hn A i = k := by
  simp [sortedFiberPrefix_def]

/-- Monotonicity of `ZMod.sortedFiberPrefix` in the prefix length `r`. -/
theorem sortedFiberPrefix_mono {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    sortedFiberPrefix hn A r₁ ⊆ sortedFiberPrefix hn A r₂ :=
  Set.image_mono (Set.Icc_subset_Icc_right hr)

/-- For `r ≤ p`, `(sortedFiberPrefix hn A r).ncard = r`. -/
theorem ncard_sortedFiberPrefix {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {r : ℕ} (hr : r ≤ p) :
    (sortedFiberPrefix hn A r).ncard = r := by
  have hinj : Set.InjOn (sortedFiberCoord hn A) (Set.Icc 1 r) :=
    (injOn_sortedFiberCoord hn A).mono (Set.Icc_subset_Icc_right hr)
  have hIcc : (Set.Icc 1 r : Set ℕ) = (Finset.Icc 1 r : Finset ℕ) := (Finset.coe_Icc 1 r).symm
  rw [sortedFiberPrefix_def, hinj.ncard_image, hIcc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- At `r = p`, `sortedFiberPrefix hn A p = Set.univ`. -/
theorem sortedFiberPrefix_eq_univ {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) :
    sortedFiberPrefix hn A p = Set.univ := by
  ext k
  simp only [mem_sortedFiberPrefix_iff, Set.mem_univ, iff_true]
  let idx := (sortedFiberEquiv hn A).symm k
  refine ⟨idx.1 + 1, ⟨by omega, by omega⟩, ?_⟩
  rw [sortedFiberCoord_eq_sortedFiberEquiv hn A (by omega) (by omega)]
  have hidx : (⟨idx.1 + 1 - 1, by omega⟩ : Fin p) = idx := Fin.ext (by dsimp only; omega)
  rw [hidx, (sortedFiberEquiv hn A).apply_symm_apply]

/-- Antitone cardinality of `ZMod.sortedFiberSlice` on `{i : ℕ | 1 ≤ i}`: whenever `1 ≤ i ≤ j`,
`(sortedFiberSlice hn A j).ncard ≤ (sortedFiberSlice hn A i).ncard`. -/
theorem ncard_sortedFiberSlice_antitone {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (sortedFiberSlice hn A j).ncard ≤ (sortedFiberSlice hn A i).ncard := by
  by_cases hjp : j ≤ p
  · have hip : i ≤ p := hij.trans hjp
    rw [sortedFiberSlice_eq_coordSlice hn A hi hip,
      sortedFiberSlice_eq_coordSlice hn A (hi.trans hij) hjp,
      sortedFiberCoord_eq_sortedFiberEquiv hn A hi hip,
      sortedFiberCoord_eq_sortedFiberEquiv hn A (hi.trans hij) hjp]
    exact antitone_ncard_coordSlice_sortedFiberEquiv hn A (Fin.mk_le_mk.mpr (by omega))
  · rw [sortedFiberSlice_eq_empty_of_gt_p hn A (by omega), Set.ncard_empty]
    exact Nat.zero_le _

/-- For `1 ≤ i`, `sortedFiberSlice hn A i` is nonempty if and only if
`i ≤ nonemptyFiberCount hn A`. -/
theorem nonempty_sortedFiberSlice_iff {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {i : ℕ} (hi : 1 ≤ i) :
    (sortedFiberSlice hn A i).Nonempty ↔ i ≤ nonemptyFiberCount hn A := by
  classical
  by_cases hip : i ≤ p
  · let g : Fin p → ℕ := fun idx ↦ (coordSlice hn A (sortedFiberEquiv hn A idx)).ncard
    have hant : Antitone g := antitone_ncard_coordSlice_sortedFiberEquiv hn A
    have hlt := Tuple.lt_card_gt_iff_apply_gt_of_antitone (j := ⟨i - 1, by omega⟩) (a := 0) hant
    have hcard_pos : #{idx : Fin p | 0 < g idx} = nonemptyFiberCount hn A := by
      rw [nonemptyFiberCount_def, ← Set.ncard_coe_finset]
      let S₁ : Set (Fin p) := ↑({idx : Fin p | 0 < g idx} : Finset (Fin p))
      have himg : (sortedFiberEquiv hn A) '' S₁ = (fun x : Fin n → ZMod p ↦ x ⟨0, hn⟩) '' A := by
        ext k; simp only [S₁, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
          Set.mem_ofPred_eq]
        refine ⟨fun ⟨idx, hpos, hidx⟩ ↦ hidx ▸ (nonempty_coordSlice_iff hn).mp
          ((Set.ncard_pos (Set.toFinite _)).mp hpos), fun hk ↦ ?_⟩
        refine ⟨(sortedFiberEquiv hn A).symm k, (Set.ncard_pos (Set.toFinite _)).mpr ?_,
          (sortedFiberEquiv hn A).apply_symm_apply k⟩
        rw [(sortedFiberEquiv hn A).apply_symm_apply]; exact (nonempty_coordSlice_iff hn).mpr hk
      rw [← himg, Set.ncard_image_of_injective _ (sortedFiberEquiv hn A).injective]
    rw [hcard_pos] at hlt
    rw [sortedFiberSlice_eq_coordSlice hn A hi hip,
      sortedFiberCoord_eq_sortedFiberEquiv hn A hi hip, ← Set.ncard_pos (Set.toFinite _)]
    change (i - 1 < nonemptyFiberCount hn A ↔ _) at hlt
    rw [← hlt]; omega
  · have := nonemptyFiberCount_le hn A
    rw [sortedFiberSlice_eq_empty_of_gt_p hn A (by omega)]
    simp only [Set.not_nonempty_empty, false_iff]; omega

/-- Whenever `nonemptyFiberCount hn A < i`, `sortedFiberSlice hn A i = ∅`. -/
theorem sortedFiberSlice_eq_empty_of_gt {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {i : ℕ} (hi : nonemptyFiberCount hn A < i) :
    sortedFiberSlice hn A i = ∅ := by
  have hi1 : 1 ≤ i := by omega
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_sortedFiberSlice_iff hn A hi1]
  omega

/-- Whenever `nonemptyFiberCount hn A < i`, `(sortedFiberSlice hn A i).ncard = 0`. -/
theorem ncard_sortedFiberSlice_eq_zero_of_gt {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {i : ℕ} (hi : nonemptyFiberCount hn A < i) :
    (sortedFiberSlice hn A i).ncard = 0 := by
  rw [sortedFiberSlice_eq_empty_of_gt hn A hi, Set.ncard_empty]

/-- The prefix `sortedFiberPrefix hn A (nonemptyFiberCount hn A)` equals the exact first-coordinate
projection `(fun x ↦ x ⟨0, hn⟩) '' A`. -/
theorem sortedFiberPrefix_nonemptyFiberCount {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) :
    sortedFiberPrefix hn A (nonemptyFiberCount hn A) =
      (fun x : Fin n → ZMod p ↦ x ⟨0, hn⟩) '' A := by
  have hℓp : nonemptyFiberCount hn A ≤ p := nonemptyFiberCount_le hn A
  ext k
  constructor
  · rintro ⟨i, ⟨hi1, hiℓ⟩, rfl⟩
    have hip : i ≤ p := hiℓ.trans hℓp
    have hne : (sortedFiberSlice hn A i).Nonempty :=
      (nonempty_sortedFiberSlice_iff hn A hi1).mpr hiℓ
    rw [sortedFiberSlice_eq_coordSlice hn A hi1 hip] at hne
    exact (nonempty_coordSlice_iff hn).mp hne
  · intro hk
    obtain ⟨i, ⟨hi1, hip⟩, hbi⟩ :=
      mem_sortedFiberPrefix_iff.mp ((sortedFiberPrefix_eq_univ hn A).symm ▸ Set.mem_univ k)
    have hne : (sortedFiberSlice hn A i).Nonempty := by
      rw [sortedFiberSlice_eq_coordSlice hn A hi1 hip, hbi]
      exact (nonempty_coordSlice_iff hn).mpr hk
    exact ⟨i, ⟨hi1, (nonempty_sortedFiberSlice_iff hn A hi1).mp hne⟩, hbi⟩
private lemma sum_zmod_fiber_eq_sum_Icc_sortedFiberSlice {M : Type*} [AddCommMonoid M]
    {p n : ℕ} [NeZero p] (hn : 1 ≤ n) (A : Set (Fin n → ZMod p)) (g : ℕ → M) :
    ∑ k : ZMod p, g {x ∈ A | x ⟨0, hn⟩ = k}.ncard =
      ∑ i ∈ Finset.Icc 1 p, g (sortedFiberSlice hn A i).ncard := by
  refine (Finset.sum_bij (fun (i : ℕ) (_ : i ∈ Finset.Icc 1 p) ↦ sortedFiberCoord hn A i)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_).symm
  · intro i₁ hi₁ i₂ hi₂ heq
    exact injOn_sortedFiberCoord hn A (Finset.mem_Icc.mp hi₁) (Finset.mem_Icc.mp hi₂) heq
  · intro k _
    obtain ⟨i, ⟨hi1, hip⟩, hbi⟩ :=
      mem_sortedFiberPrefix_iff.mp ((sortedFiberPrefix_eq_univ hn A).symm ▸ Set.mem_univ k)
    exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, hip⟩, hbi⟩
  · intro i hi
    obtain ⟨hi1, hip⟩ := Finset.mem_Icc.mp hi
    rw [sortedFiberSlice_eq_coordSlice hn A hi1 hip, ncard_coordSlice_eq]

/-- Summing `(sortedFiberSlice hn A i).ncard` over `i ∈ Finset.Icc 1 p` recovers `A.ncard`. -/
theorem sum_Icc_p_ncard_sortedFiberSlice {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) :
    ∑ i ∈ Finset.Icc 1 p, (sortedFiberSlice hn A i).ncard = A.ncard := by
  classical
  rw [← sum_zmod_fiber_eq_sum_Icc_sortedFiberSlice hn A (fun m ↦ m)]
  have hterm (k : ZMod p) :
      {x ∈ A | x ⟨0, hn⟩ = k}.ncard = (A.toFinset.filter fun x ↦ x ⟨0, hn⟩ = k).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  simp_rw [hterm]
  rw [Finset.sum_card_fiberwise_eq_card_filter,
    Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _), Set.ncard_eq_toFinset_card']

/-- For any `M` with `nonemptyFiberCount hn A ≤ M`, summing `(sortedFiberSlice hn A i).ncard` over
`Finset.Icc 1 M` equals `A.ncard`. -/
theorem sum_Icc_ncard_sortedFiberSlice_of_le {p n : ℕ} [NeZero p] (hn : 1 ≤ n)
    (A : Set (Fin n → ZMod p)) {M : ℕ} (hM : nonemptyFiberCount hn A ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, (sortedFiberSlice hn A i).ncard = A.ncard := by
  have hsub : ∀ {L K : ℕ}, nonemptyFiberCount hn A ≤ L → L ≤ K →
      ∑ i ∈ Finset.Icc 1 L, (sortedFiberSlice hn A i).ncard =
        ∑ i ∈ Finset.Icc 1 K, (sortedFiberSlice hn A i).ncard := fun hℓL hLK ↦
    Finset.sum_subset (Finset.Icc_subset_Icc_right hLK) fun i hi hnot ↦ by
      obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
      exact ncard_sortedFiberSlice_eq_zero_of_gt hn A
        (by by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hi1, by omega⟩))
  rw [← hsub le_rfl hM, hsub le_rfl (nonemptyFiberCount_le hn A),
    sum_Icc_p_ncard_sortedFiberSlice]
end SortedFibers

section Claim41
private lemma disjoint_slice_triple_and_pair_le {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    {U V W : Set (Fin (n - 1) → ZMod p)} (hU : U.Nonempty) (hV : V.Nonempty) (hW : W.Nonempty)
    (hdisj : Disjoint (U + V) W) :
    U.ncard + V.ncard + W.ncard ≤ (p + 1) * p ^ (n - 2) ∧ U.ncard + W.ncard ≤ p ^ (n - 1) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have htriple : U.ncard + V.ncard + W.ncard ≤ (p + 1) * p ^ ((n - 1) - 1) :=
    Set.ncard_add_ncard_add_ncard_le_of_disjoint_add hp (by omega) hU hV hW hdisj
  have hexp : (n - 1) - 1 = n - 2 := by omega
  rw [hexp] at htriple
  obtain ⟨v₀, hv₀⟩ := hV
  have hU_le : U.ncard ≤ (U + V).ncard := by
    have hsub : (· + v₀) '' U ⊆ U + V := by
      rintro _ ⟨u, hu, rfl⟩
      exact Set.add_mem_add hu hv₀
    calc U.ncard = ((· + v₀) '' U).ncard :=
          (Set.ncard_image_of_injective U (add_left_injective v₀)).symm
      _ ≤ (U + V).ncard := Set.ncard_le_ncard hsub
  have hunion : (U + V).ncard + W.ncard ≤ p ^ (n - 1) := by
    rw [← Set.ncard_union_eq hdisj]
    refine (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ZMod.card]
  exact ⟨htriple, by omega⟩
private lemma not_odd_card_of_neg_closed {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ k : ℕ, ∀ S : Finset (ZMod p), #S = k → (0 : ZMod p) ∉ S →
      (∀ x ∈ S, -x ∈ S) → ¬ Odd k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard h0 hneg hodd
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Finset.card_empty] at hcard; subst hcard; exact Nat.not_odd_zero hodd
    · have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
        have hge2 : 2 ≤ p := hp.two_le
        omega
      have hnx_ne : -x ≠ x := by
        intro heq
        let _ : Fact p.Prime := ⟨hp⟩
        have hsum : (2 : ZMod p) * x = 0 := by
          rw [two_mul]
          exact add_eq_zero_iff_neg_eq.mpr heq
        exact hx0 ((mul_eq_zero.mp hsum).resolve_left h2_ne)
      have hnx_mem : -x ∈ S.erase x := Finset.mem_erase.mpr ⟨hnx_ne, hneg x hx⟩
      let S' : Finset (ZMod p) := (S.erase x).erase (-x)
      have hcard1 : #(S.erase x) + 1 = #S := Finset.card_erase_add_one hx
      have hcard2 : #S' + 1 = #(S.erase x) := Finset.card_erase_add_one hnx_mem
      have hk_ge : 2 ≤ k := by omega
      have hcard' : #S' = k - 2 := by omega
      have h0' : (0 : ZMod p) ∉ S' := fun h ↦
        h0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hneg' : ∀ y ∈ S', -y ∈ S' := by
        intro y hy
        have hy_nx : y ≠ -x := (Finset.mem_erase.mp hy).1
        have hy_er : y ∈ S.erase x := (Finset.mem_erase.mp hy).2
        have hy_x : y ≠ x := (Finset.mem_erase.mp hy_er).1
        have hy_S : y ∈ S := (Finset.mem_erase.mp hy_er).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hneg y hy_S⟩⟩
        · intro h; apply hy_x; simpa using congrArg Neg.neg h
        · intro h; apply hy_nx; simpa using congrArg Neg.neg h
      have hodd' : Odd (k - 2) := by
        obtain ⟨m, rfl⟩ := hodd
        have hm1 : 1 ≤ m := by omega
        exact ⟨m - 1, by omega⟩
      exact ih (k - 2) (by omega) S' hcard' h0' hneg' hodd'
private lemma card_lt_card_union_neg_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {S : Finset (ZMod p)} (hodd : Odd #S) (h0 : (0 : ZMod p) ∉ S) :
    #S + 1 ≤ #(S ∪ -S) := by
  classical
  have hle : #S ≤ #(S ∪ -S) := Finset.card_le_card Finset.subset_union_left
  by_contra hnot
  have heq_card : #(S ∪ -S) = #S := by omega
  have hunion_eq : S ∪ -S = S :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left heq_card.le).symm
  have hneg_closed : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    have hmem : -x ∈ -S := Finset.mem_neg.mpr (by simpa using hx)
    exact hunion_eq ▸ Finset.mem_union_right S hmem
  exact not_odd_card_of_neg_closed hp hp2 #S S rfl h0 hneg_closed hodd
private lemma disjoint_add_sortedFiberSlice {p n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree) {i j k : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hj1 : 1 ≤ j) (hjp : j ≤ p) (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (heq : sortedFiberCoord hn1 A i + sortedFiberCoord hn1 A j = sortedFiberCoord hn1 A k) :
    Disjoint (sortedFiberSlice hn1 A i + sortedFiberSlice hn1 A j) (sortedFiberSlice hn1 A k) := by
  rw [sortedFiberSlice_eq_coordSlice hn1 A hi1 hip, sortedFiberSlice_eq_coordSlice hn1 A hj1 hjp,
    sortedFiberSlice_eq_coordSlice hn1 A hk1 hkp, ← heq]
  exact disjoint_add_coordSlice_of_isSumFree hn1 hA _ _
private lemma disjoint_sub_sortedFiberSlice {p n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree) {i j k : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hj1 : 1 ≤ j) (hjp : j ≤ p) (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (heq : sortedFiberCoord hn1 A i - sortedFiberCoord hn1 A j = sortedFiberCoord hn1 A k) :
    Disjoint (sortedFiberSlice hn1 A i - sortedFiberSlice hn1 A j) (sortedFiberSlice hn1 A k) := by
  rw [sortedFiberSlice_eq_coordSlice hn1 A hi1 hip, sortedFiberSlice_eq_coordSlice hn1 A hj1 hjp,
    sortedFiberSlice_eq_coordSlice hn1 A hk1 hkp, ← heq]
  exact disjoint_sub_coordSlice_of_isSumFree hn1 hA _ _

/-- **Sorted-fiber Kneser--Cauchy--Davenport index bound (cleared-denominator `ℕ` form)**:
for an odd prime `p`, dimension `2 ≤ n`, and sum-free subset `A ⊆ Fin n → ZMod p`, whenever
`1 ≤ r, s, t ≤ nonemptyFiberCount hn1 A`, `Odd r`, and `p + 1 ≤ r + s + t`, the sorted slices
`B_i = sortedFiberSlice hn1 A i` satisfy
`(B r).ncard + (B s).ncard + (B t).ncard ≤ (p + 1) * p ^ (n - 2)` and
`(B r).ncard + (B s).ncard ≤ p ^ (n - 1)`. -/
theorem ncard_sortedFiberSlice_triple_and_pair_le {p n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 2 ≤ n) {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    {r s t : ℕ} (hr1 : 1 ≤ r) (hrℓ : r ≤ nonemptyFiberCount hn1 A)
    (hs1 : 1 ≤ s) (hsℓ : s ≤ nonemptyFiberCount hn1 A)
    (ht1 : 1 ≤ t) (htℓ : t ≤ nonemptyFiberCount hn1 A)
    (hrodd : Odd r) (hsum : p + 1 ≤ r + s + t) :
    (sortedFiberSlice hn1 A r).ncard + (sortedFiberSlice hn1 A s).ncard +
        (sortedFiberSlice hn1 A t).ncard ≤ (p + 1) * p ^ (n - 2) ∧
      (sortedFiberSlice hn1 A r).ncard + (sortedFiberSlice hn1 A s).ncard ≤ p ^ (n - 1) := by
  classical
  have hℓp : nonemptyFiberCount hn1 A ≤ p := nonemptyFiberCount_le hn1 A
  have hrp : r ≤ p := hrℓ.trans hℓp
  have hsp : s ≤ p := hsℓ.trans hℓp
  have htp : t ≤ p := htℓ.trans hℓp
  set b := sortedFiberCoord hn1 A
  set B := sortedFiberSlice hn1 A
  by_cases h0 : (0 : ZMod p) ∈ sortedFiberPrefix hn1 A r
  · obtain ⟨ρ, ⟨hρ1, hρr⟩, hbρ⟩ := mem_sortedFiberPrefix_iff.mp h0
    have hρp : ρ ≤ p := (hρr.trans hrℓ).trans hℓp
    have hBρ_ne : (B ρ).Nonempty := (nonempty_sortedFiberSlice_iff hn1 A hρ1).mpr (hρr.trans hrℓ)
    have hBs_ne : (B s).Nonempty := (nonempty_sortedFiberSlice_iff hn1 A hs1).mpr hsℓ
    have hBt_ne : (B t).Nonempty := (nonempty_sortedFiberSlice_iff hn1 A ht1).mpr htℓ
    have hdisj_s : Disjoint (B ρ + B s) (B s) :=
      disjoint_add_sortedFiberSlice hA hρ1 hρp hs1 hsp hs1 hsp (by rw [hbρ, zero_add])
    have hdisj_t : Disjoint (B ρ + B t) (B t) :=
      disjoint_add_sortedFiberSlice hA hρ1 hρp ht1 htp ht1 htp (by rw [hbρ, zero_add])
    obtain ⟨htrip_s, hpair_s⟩ :=
      disjoint_slice_triple_and_pair_le hp hn hBρ_ne hBs_ne hBs_ne hdisj_s
    obtain ⟨htrip_t, -⟩ :=
      disjoint_slice_triple_and_pair_le hp hn hBρ_ne hBt_ne hBt_ne hdisj_t
    have hr_le_ρ : (B r).ncard ≤ (B ρ).ncard := ncard_sortedFiberSlice_antitone hn1 A hρ1 hρr
    exact ⟨by omega, by omega⟩
  · have hcard_img : ∀ k : ℕ, k ≤ p → #((Finset.Icc 1 k).image b) = k := fun k hkp ↦ by
      have hcoe : (((Finset.Icc 1 k).image b : Finset (ZMod p)) : Set (ZMod p)) =
          sortedFiberPrefix hn1 A k := by simp [b, sortedFiberPrefix_def]
      rw [← Set.ncard_coe_finset, hcoe, ncard_sortedFiberPrefix hn1 A hkp]
    let Cr : Finset (ZMod p) := (Finset.Icc 1 r).image b
    let Cs : Finset (ZMod p) := (Finset.Icc 1 s).image b
    let Ct : Finset (ZMod p) := (Finset.Icc 1 t).image b
    have hCr_card : #Cr = r := hcard_img r hrp
    have hCs_card : #Cs = s := hcard_img s hsp
    have hCt_card : #Ct = t := hcard_img t htp
    have h0Cr : (0 : ZMod p) ∉ Cr := fun h ↦ h0 (by simpa [Cr, b, sortedFiberPrefix_def] using h)
    let X : Finset (ZMod p) := Cr ∪ -Cr
    have hX_card : r + 1 ≤ #X := by
      rw [← hCr_card]
      exact card_lt_card_union_neg_of_odd hp hp2 (hCr_card ▸ hrodd) h0Cr
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hCt_ne : Ct.Nonempty := Finset.card_pos.mp (by omega)
    have hcd := ZMod.cauchy_davenport hp hX_ne hCt_ne
    have hp_lt : p < #(X + Ct) + #Cs := by omega
    have hnot_disj : ¬ Disjoint (X + Ct) Cs := fun hdisj ↦ by
      have hle : #((X + Ct) ∪ Cs) ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, ZMod.card] at hle
      omega
    obtain ⟨z, hzXCt, hzCs⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨u, huX, v, hvCt, rfl⟩ := Finset.mem_add.mp hzXCt
    obtain ⟨τ, hτ_mem, rfl⟩ := Finset.mem_image.mp hvCt
    obtain ⟨σ, hσ_mem, hσ_eq⟩ := Finset.mem_image.mp hzCs
    obtain ⟨hτ1, hτt⟩ := Finset.mem_Icc.mp hτ_mem
    obtain ⟨hσ1, hσs⟩ := Finset.mem_Icc.mp hσ_mem
    have hτp : τ ≤ p := (hτt.trans htℓ).trans hℓp
    have hσp : σ ≤ p := (hσs.trans hsℓ).trans hℓp
    have hBτ_ne : (B τ).Nonempty := (nonempty_sortedFiberSlice_iff hn1 A hτ1).mpr (hτt.trans htℓ)
    have hBσ_ne : (B σ).Nonempty := (nonempty_sortedFiberSlice_iff hn1 A hσ1).mpr (hσs.trans hsℓ)
    have hs_le_σ : (B s).ncard ≤ (B σ).ncard := ncard_sortedFiberSlice_antitone hn1 A hσ1 hσs
    have ht_le_τ : (B t).ncard ≤ (B τ).ncard := ncard_sortedFiberSlice_antitone hn1 A hτ1 hτt
    rcases Finset.mem_union.mp huX with huCr | huNeg
    · obtain ⟨ρ, hρ_mem, rfl⟩ := Finset.mem_image.mp huCr
      obtain ⟨hρ1, hρr⟩ := Finset.mem_Icc.mp hρ_mem
      have hρp : ρ ≤ p := (hρr.trans hrℓ).trans hℓp
      have hBρ_ne : (B ρ).Nonempty := (nonempty_sortedFiberSlice_iff hn1 A hρ1).mpr (hρr.trans hrℓ)
      have hr_le_ρ : (B r).ncard ≤ (B ρ).ncard := ncard_sortedFiberSlice_antitone hn1 A hρ1 hρr
      have hdisj : Disjoint (B ρ + B τ) (B σ) :=
        disjoint_add_sortedFiberSlice hA hρ1 hρp hτ1 hτp hσ1 hσp hσ_eq.symm
      obtain ⟨htrip, hpair⟩ := disjoint_slice_triple_and_pair_le hp hn hBρ_ne hBτ_ne hBσ_ne hdisj
      exact ⟨by omega, by omega⟩
    · obtain ⟨w, hwCr, rfl⟩ := Finset.mem_neg.mp huNeg
      obtain ⟨ρ, hρ_mem, rfl⟩ := Finset.mem_image.mp hwCr
      obtain ⟨hρ1, hρr⟩ := Finset.mem_Icc.mp hρ_mem
      have hρp : ρ ≤ p := (hρr.trans hrℓ).trans hℓp
      have hBρ_ne : (B ρ).Nonempty := (nonempty_sortedFiberSlice_iff hn1 A hρ1).mpr (hρr.trans hrℓ)
      have hr_le_ρ : (B r).ncard ≤ (B ρ).ncard := ncard_sortedFiberSlice_antitone hn1 A hρ1 hρr
      have hneg_ncard : (-B ρ).ncard = (B ρ).ncard := by
        have himg : -B ρ = Neg.neg '' B ρ := by ext y; simp
        rw [himg, Set.ncard_image_of_injective _ neg_injective]
      have hdisj : Disjoint ((-B ρ) + B τ) (B σ) := by
        have hadd_eq : (-B ρ) + B τ = B τ - B ρ := by rw [add_comm, ← sub_eq_add_neg]
        rw [hadd_eq]
        exact disjoint_sub_sortedFiberSlice hA hτ1 hτp hρ1 hρp hσ1 hσp
          (by rw [sub_eq_neg_add]; exact hσ_eq.symm)
      obtain ⟨htrip, hpair⟩ :=
        disjoint_slice_triple_and_pair_le hp hn hBρ_ne.neg hBτ_ne hBσ_ne hdisj
      rw [hneg_ncard] at htrip hpair
      exact ⟨by omega, by omega⟩

/-- Triple-sum projection of `ZMod.ncard_sortedFiberSlice_triple_and_pair_le`. -/
theorem ncard_sortedFiberSlice_triple_le {p n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 2 ≤ n) {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    {r s t : ℕ} (hr1 : 1 ≤ r) (hrℓ : r ≤ nonemptyFiberCount hn1 A)
    (hs1 : 1 ≤ s) (hsℓ : s ≤ nonemptyFiberCount hn1 A)
    (ht1 : 1 ≤ t) (htℓ : t ≤ nonemptyFiberCount hn1 A)
    (hrodd : Odd r) (hsum : p + 1 ≤ r + s + t) :
    (sortedFiberSlice hn1 A r).ncard + (sortedFiberSlice hn1 A s).ncard +
      (sortedFiberSlice hn1 A t).ncard ≤ (p + 1) * p ^ (n - 2) :=
  (ncard_sortedFiberSlice_triple_and_pair_le hp hp2 hn hA hr1 hrℓ hs1 hsℓ ht1 htℓ hrodd hsum).1

/-- Pair-sum projection of `ZMod.ncard_sortedFiberSlice_triple_and_pair_le`. -/
theorem ncard_sortedFiberSlice_pair_le {p n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 2 ≤ n) {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    {r s t : ℕ} (hr1 : 1 ≤ r) (hrℓ : r ≤ nonemptyFiberCount hn1 A)
    (hs1 : 1 ≤ s) (hsℓ : s ≤ nonemptyFiberCount hn1 A)
    (ht1 : 1 ≤ t) (htℓ : t ≤ nonemptyFiberCount hn1 A)
    (hrodd : Odd r) (hsum : p + 1 ≤ r + s + t) :
    (sortedFiberSlice hn1 A r).ncard + (sortedFiberSlice hn1 A s).ncard ≤ p ^ (n - 1) :=
  (ncard_sortedFiberSlice_triple_and_pair_le hp hp2 hn hA hr1 hrℓ hs1 hsℓ ht1 htℓ hrodd hsum).2

/-- Real-normalized `β_i = |B_i| / p ^ (n - 2)` form of
`ZMod.ncard_sortedFiberSlice_triple_and_pair_le`: `β_r + β_s + β_t ≤ p + 1` and
`β_r + β_s ≤ p`. -/
theorem div_pow_sortedFiberSlice_triple_and_pair_le {p n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 2 ≤ n) {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    {r s t : ℕ} (hr1 : 1 ≤ r) (hrℓ : r ≤ nonemptyFiberCount hn1 A)
    (hs1 : 1 ≤ s) (hsℓ : s ≤ nonemptyFiberCount hn1 A)
    (ht1 : 1 ≤ t) (htℓ : t ≤ nonemptyFiberCount hn1 A)
    (hrodd : Odd r) (hsum : p + 1 ≤ r + s + t) :
    ((sortedFiberSlice hn1 A r).ncard : ℝ) / (p : ℝ) ^ (n - 2) +
        ((sortedFiberSlice hn1 A s).ncard : ℝ) / (p : ℝ) ^ (n - 2) +
        ((sortedFiberSlice hn1 A t).ncard : ℝ) / (p : ℝ) ^ (n - 2) ≤ (p : ℝ) + 1 ∧
      ((sortedFiberSlice hn1 A r).ncard : ℝ) / (p : ℝ) ^ (n - 2) +
        ((sortedFiberSlice hn1 A s).ncard : ℝ) / (p : ℝ) ^ (n - 2) ≤ (p : ℝ) := by
  obtain ⟨htrip, hpair⟩ :=
    ncard_sortedFiberSlice_triple_and_pair_le hp hp2 hn hA hr1 hrℓ hs1 hsℓ ht1 htℓ hrodd hsum
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (n - 2) := pow_pos hp_pos _
  have hpow_n1 : p ^ (n - 1) = p * p ^ (n - 2) := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ']
  rw [hpow_n1] at hpair
  have htrip_r : (((sortedFiberSlice hn1 A r).ncard + (sortedFiberSlice hn1 A s).ncard +
      (sortedFiberSlice hn1 A t).ncard : ℕ) : ℝ) ≤ (((p + 1) * p ^ (n - 2) : ℕ) : ℝ) :=
    Nat.cast_le.mpr htrip
  have hpair_r : (((sortedFiberSlice hn1 A r).ncard +
      (sortedFiberSlice hn1 A s).ncard : ℕ) : ℝ) ≤ ((p * p ^ (n - 2) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hpair
  push_cast at htrip_r hpair_r
  exact ⟨by rw [← add_div, ← add_div, div_le_iff₀ hpow_pos]; exact htrip_r,
    by rw [← add_div, div_le_iff₀ hpow_pos]; exact hpair_r⟩
end Claim41

section Claims42And43
private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) (g : ℕ → M) :
    ∑ k ∈ Finset.Icc a c, g k =
      ∑ k ∈ Finset.Icc a b, g k + ∑ k ∈ Finset.Icc (b + 1) c, g k := by
  have hd : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by rw [Finset.mem_Icc] at hk1 hk2; omega
  have hu : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hu, Finset.sum_union hd]
private lemma sum_Icc_one_le_mul {b U : ℕ} (f : ℕ → ℕ)
    (h : ∀ k ∈ Finset.Icc 1 b, f k ≤ U) :
    ∑ k ∈ Finset.Icc 1 b, f k ≤ b * U := by
  calc ∑ k ∈ Finset.Icc 1 b, f k
      ≤ ∑ _k ∈ Finset.Icc 1 b, U := Finset.sum_le_sum h
    _ = b * U := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
private lemma sum_Icc_eq_map_range (a b len : ℕ) (f : ℕ → ℕ) (hlen : 1 ≤ len)
    (hb : b = a + len - 1) :
    ∑ i ∈ Finset.Icc a b, f i = ∑ k ∈ Finset.range len, f (a + k) := by
  subst hb
  have heq : Finset.Icc a (a + len - 1) =
      (Finset.range len).map ⟨(a + ·), add_right_injective a⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - a, by omega, by omega⟩, fun ⟨k, hk, hkx⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [heq, Finset.sum_map]
  rfl
private lemma sum_outer_pairs_eq {p m : ℕ} (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc (2 * m + 5) (p - 3), f k =
      ∑ i ∈ Finset.Icc 1 (2 * m - 4), (f (p - 2 * i - 2) + f (p - 2 * i - 1)) := by
  let I₁ := Finset.Icc 1 (2 * m - 4)
  let g₁ : ℕ → ℕ := fun i ↦ p - 2 * i - 2
  let g₂ : ℕ → ℕ := fun i ↦ p - 2 * i - 1
  have hinj₁ : Set.InjOn g₁ (I₁ : Set ℕ) := fun u hu v hv huv ↦ by
    obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
    dsimp only [g₁] at huv; omega
  have hinj₂ : Set.InjOn g₂ (I₁ : Set ℕ) := fun u hu v hv huv ↦ by
    obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
    dsimp only [g₂] at huv; omega
  have hdisj : Disjoint (I₁.image g₁) (I₁.image g₂) := by
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hk₂
    obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv1, hv2⟩ := Finset.mem_Icc.mp hv
    dsimp only [g₁, g₂] at heq; omega
  have hunion : (I₁.image g₁) ∪ (I₁.image g₂) = Finset.Icc (2 * m + 5) (p - 3) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, I₁, g₁, g₂]
    constructor
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩) <;> omega
    · rintro ⟨hk1, hk2⟩
      let i := (p - 1 - k) / 2
      by_cases hpar : (p - 1 - k) % 2 = 1
      · exact Or.inl ⟨i, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inr ⟨i, ⟨by omega, by omega⟩, by omega⟩
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_image hinj₁, Finset.sum_image hinj₂,
    ← Finset.sum_add_distrib]

/-- **Sparse-support nonempty-fiber bound**: for a prime `p = 6 * m - 1` (`2 ≤ m`), dimension
`2 ≤ n`, and sum-free subset `A ⊆ Fin n → ZMod p` of size `(2 * m - 1) * p ^ (n - 1) ≤ A.ncard`
having at least three empty coordinate fibers (`nonemptyFiberCount hn1 A ≤ p - 3`),
`nonemptyFiberCount hn1 A ≤ 2 * m + 2`. -/
theorem nonemptyFiberCount_le_two_mul_add_two {p m n : ℕ} {hn1 : 1 ≤ n}
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    (hℓ_le : nonemptyFiberCount hn1 A ≤ p - 3) :
    nonemptyFiberCount hn1 A ≤ 2 * m + 2 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  by_contra hgt
  have hℓ_ge : 2 * m + 3 ≤ nonemptyFiberCount hn1 A := by omega
  set f : ℕ → ℕ := fun i ↦ (sortedFiberSlice hn1 A i).ncard
  set q : ℕ := p ^ (n - 2)
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hpow_n1 : p ^ (n - 1) = p * q := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ']
  have hp1_q : (p + 1) * q = 6 * (m * q) := by
    have hp1 : p + 1 = 6 * m := by omega
    rw [hp1, mul_assoc]
  have hmid1 : f (2 * m - 3) + f (2 * m) + f (2 * m + 3) ≤ 6 * (m * q) := by
    rw [← hp1_q]
    exact ncard_sortedFiberSlice_triple_le hp hp2 hn hA (by omega) (by omega)
      (by omega) (by omega) (by omega) hℓ_ge ⟨m - 2, by omega⟩ (by omega)
  have hmid2_pre : f (2 * m - 1) + f (2 * m - 2) + f (2 * m + 3) ≤ 6 * (m * q) := by
    rw [← hp1_q]
    exact ncard_sortedFiberSlice_triple_le hp hp2 hn hA (by omega) (by omega)
      (by omega) (by omega) (by omega) hℓ_ge ⟨m - 1, by omega⟩ (by omega)
  have hf_2m4_le : f (2 * m + 4) ≤ f (2 * m + 3) :=
    ncard_sortedFiberSlice_antitone hn1 A (by omega) (by omega)
  have hmid2 : f (2 * m - 2) + f (2 * m - 1) + f (2 * m + 4) ≤ 6 * (m * q) := by omega
  have hmid3_pre : f (2 * m + 1) + f (2 * m + 1) + f (2 * m + 2) ≤ 6 * (m * q) := by
    rw [← hp1_q]
    exact ncard_sortedFiberSlice_triple_le hp hp2 hn hA (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ⟨m, rfl⟩ (by omega)
  have hf_2m2_le : f (2 * m + 2) ≤ f (2 * m + 1) :=
    ncard_sortedFiberSlice_antitone hn1 A (by omega) (by omega)
  have hmid3 : f (2 * m + 1) + f (2 * m + 2) ≤ 4 * (m * q) := by omega
  have hsum_mid : ∑ i ∈ Finset.Icc (2 * m - 3) (2 * m + 4), f i ≤ 16 * (m * q) := by
    rw [sum_Icc_eq_map_range (2 * m - 3) (2 * m + 4) 8 f (by omega) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [show 2 * m - 3 + 1 = 2 * m - 2 by omega, show 2 * m - 3 + 2 = 2 * m - 1 by omega,
      show 2 * m - 3 + 3 = 2 * m by omega, show 2 * m - 3 + 4 = 2 * m + 1 by omega,
      show 2 * m - 3 + 5 = 2 * m + 2 by omega, show 2 * m - 3 + 6 = 2 * m + 3 by omega,
      show 2 * m - 3 + 7 = 2 * m + 4 by omega]
    omega
  have houter_term : ∀ i ∈ Finset.Icc 1 (2 * m - 4),
      f i + (f (p - 2 * i - 2) + f (p - 2 * i - 1)) ≤ (p + 1) * q := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    by_cases hle_ℓ : p - 2 * i - 2 ≤ nonemptyFiberCount hn1 A
    · have htrip := ncard_sortedFiberSlice_triple_le hp hp2 hn hA
        (r := p - 2 * i - 2) (s := i) (t := p - 2 * i - 2) (by omega) hle_ℓ hi1 (by omega)
        (by omega) hle_ℓ ⟨3 * m - i - 2, by omega⟩ (by omega)
      have hant := ncard_sortedFiberSlice_antitone hn1 A (i := p - 2 * i - 2)
        (j := p - 2 * i - 1) (by omega) (by omega)
      change f (p - 2 * i - 2) + f i + f (p - 2 * i - 2) ≤ (p + 1) * q at htrip
      change f (p - 2 * i - 1) ≤ f (p - 2 * i - 2) at hant; omega
    · have hz1 : f (p - 2 * i - 2) = 0 := ncard_sortedFiberSlice_eq_zero_of_gt hn1 A (by omega)
      have hz2 : f (p - 2 * i - 1) = 0 := ncard_sortedFiberSlice_eq_zero_of_gt hn1 A (by omega)
      have hfi : f i ≤ p * q := hpow_n1 ▸ ncard_sortedFiberSlice_le_pow hn1 A i
      have hp_le : p * q ≤ (p + 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
  have hsum_outer :
      ∑ i ∈ Finset.Icc 1 (2 * m - 4), f i + ∑ k ∈ Finset.Icc (2 * m + 5) (p - 3), f k ≤
        (2 * m - 4) * ((p + 1) * q) := by
    rw [sum_outer_pairs_eq hm hp_eq f, ← Finset.sum_add_distrib]
    exact sum_Icc_one_le_mul _ houter_term
  have htot_eq :
      A.ncard = ∑ i ∈ Finset.Icc 1 (2 * m - 4), f i +
        ∑ i ∈ Finset.Icc (2 * m - 3) (2 * m + 4), f i +
        ∑ i ∈ Finset.Icc (2 * m + 5) (p - 3), f i := by
    rw [← sum_Icc_ncard_sortedFiberSlice_of_le hn1 A hℓ_le,
      sum_Icc_split (b := 2 * m + 4) (by omega) (by omega) f,
      sum_Icc_split (b := 2 * m - 4) (by omega) (by omega) f,
      show 2 * m - 4 + 1 = 2 * m - 3 by omega]
  have hcoeff_lt : (2 * m - 4) * (p + 1) + 16 * m < (2 * m - 1) * p := by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
    rw [show p + 1 = 6 * (d + 2) by omega, hp_eq, show 2 * (d + 2) - 4 = 2 * d by omega,
      show 2 * (d + 2) - 1 = 2 * d + 3 by omega, show 6 * (d + 2) - 1 = 6 * d + 11 by omega]
    have : 2 * d * (6 * (d + 2)) + 16 * (d + 2) + 1 = (2 * d + 3) * (6 * d + 11) := by ring
    omega
  have htot_le : A.ncard ≤ ((2 * m - 4) * (p + 1) + 16 * m) * q := by
    have h1 : A.ncard ≤ (2 * m - 4) * ((p + 1) * q) + 16 * (m * q) := by omega
    have h2 : (2 * m - 4) * ((p + 1) * q) + 16 * (m * q) =
        ((2 * m - 4) * (p + 1) + 16 * m) * q := by ring
    omega
  have htot_lt : A.ncard < (2 * m - 1) * p ^ (n - 1) := by
    rw [hpow_n1, ← mul_assoc]
    exact htot_le.trans_lt ((Nat.mul_lt_mul_right hq_pos).mpr hcoeff_lt)
  omega

/-- **Half-hyperplane threshold for the `(2 * m - 1)`-th sorted slice (`ℕ` form)**: for a prime
`p = 6 * m - 1` (`2 ≤ m`), dimension `2 ≤ n`, and sum-free subset `A ⊆ Fin n → ZMod p` with
`(2 * m - 1) * p ^ (n - 1) ≤ A.ncard` and `nonemptyFiberCount hn1 A ≤ p - 3`,
`p ^ (n - 1) < 2 * (sortedFiberSlice hn1 A (2 * m - 1)).ncard`. -/
theorem pow_lt_two_mul_ncard_sortedFiberSlice {p m n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    (hℓ_le : nonemptyFiberCount hn1 A ≤ p - 3) :
    p ^ (n - 1) < 2 * (sortedFiberSlice hn1 A (2 * m - 1)).ncard := by
  have hp2 : p ≠ 2 := by omega
  have hℓ_2m2 : nonemptyFiberCount hn1 A ≤ 2 * m + 2 :=
    nonemptyFiberCount_le_two_mul_add_two hm hp_eq hp hn hA hcard hℓ_le
  set f : ℕ → ℕ := fun i ↦ (sortedFiberSlice hn1 A i).ncard
  change p ^ (n - 1) < 2 * f (2 * m - 1)
  suffices hpair_ge : p ^ (n - 1) ≤ f (2 * m - 1) + f (2 * m) by
    have hant : f (2 * m) ≤ f (2 * m - 1) :=
      ncard_sortedFiberSlice_antitone hn1 A (by omega) (by omega)
    have hle : p ^ (n - 1) ≤ 2 * f (2 * m - 1) := by omega
    have hodd_pow : Odd (p ^ (n - 1)) := Odd.pow ⟨3 * m - 1, by omega⟩
    have hne : p ^ (n - 1) ≠ 2 * f (2 * m - 1) := fun heq ↦ by
      rw [heq] at hodd_pow
      exact (Nat.not_odd_iff_even.mpr ⟨f (2 * m - 1), two_mul _⟩) hodd_pow
    omega
  by_cases hℓ_2m : nonemptyFiberCount hn1 A ≤ 2 * m
  · have htot : A.ncard = ∑ i ∈ Finset.Icc 1 (2 * m), f i :=
      (sum_Icc_ncard_sortedFiberSlice_of_le hn1 A hℓ_2m).symm
    rw [sum_Icc_split (b := 2 * m - 2) (by omega) (by omega) f] at htot
    have e0 : 2 * m - 2 + 1 = 2 * m - 1 := by omega
    rw [e0] at htot
    have hJ₁_le : ∑ i ∈ Finset.Icc 1 (2 * m - 2), f i ≤ (2 * m - 2) * p ^ (n - 1) :=
      sum_Icc_one_le_mul f fun i _ ↦ ncard_sortedFiberSlice_le_pow hn1 A i
    have hJ₂_eq : ∑ i ∈ Finset.Icc (2 * m - 1) (2 * m), f i = f (2 * m - 1) + f (2 * m) := by
      rw [sum_Icc_eq_map_range (2 * m - 1) (2 * m) 2 f (by omega) (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      have e1 : 2 * m - 1 + 1 = 2 * m := by omega
      rw [e1]
    rw [hJ₂_eq] at htot
    have hsplit : (2 * m - 1) * p ^ (n - 1) = (2 * m - 2) * p ^ (n - 1) + p ^ (n - 1) := by
      have h1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
      rw [h1, add_mul, one_mul]
    omega
  · have hℓ_ge : 2 * m + 1 ≤ nonemptyFiberCount hn1 A := by omega
    have htot : A.ncard = ∑ i ∈ Finset.Icc 1 (2 * m + 2), f i :=
      (sum_Icc_ncard_sortedFiberSlice_of_le hn1 A hℓ_2m2).symm
    rw [sum_Icc_split (b := 2 * m - 4) (by omega) (by omega) f,
      show 2 * m - 4 + 1 = 2 * m - 3 by omega] at htot
    have hK₁_le : ∑ i ∈ Finset.Icc 1 (2 * m - 4), f i ≤ (2 * m - 4) * p ^ (n - 1) :=
      sum_Icc_one_le_mul f fun i _ ↦ ncard_sortedFiberSlice_le_pow hn1 A i
    have hK₂_eq : ∑ i ∈ Finset.Icc (2 * m - 3) (2 * m + 2), f i =
        f (2 * m - 3) + f (2 * m - 2) + f (2 * m - 1) +
          f (2 * m) + f (2 * m + 1) + f (2 * m + 2) := by
      rw [sum_Icc_eq_map_range (2 * m - 3) (2 * m + 2) 6 f (by omega) (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      rw [show 2 * m - 3 + 1 = 2 * m - 2 by omega, show 2 * m - 3 + 2 = 2 * m - 1 by omega,
        show 2 * m - 3 + 3 = 2 * m by omega, show 2 * m - 3 + 4 = 2 * m + 1 by omega,
        show 2 * m - 3 + 5 = 2 * m + 2 by omega]
    have hpair2 : f (2 * m + 1) + f (2 * m - 2) ≤ p ^ (n - 1) :=
      ncard_sortedFiberSlice_pair_le hp hp2 hn hA
        (r := 2 * m + 1) (s := 2 * m - 2) (t := 2 * m + 1)
        (by omega) hℓ_ge (by omega) (by omega) (by omega) hℓ_ge ⟨m, rfl⟩ (by omega)
    have hpair3 : f (2 * m - 3) + f (2 * m + 2) ≤ p ^ (n - 1) := by
      by_cases h2m2 : 2 * m + 2 ≤ nonemptyFiberCount hn1 A
      · exact ncard_sortedFiberSlice_pair_le hp hp2 hn hA
          (r := 2 * m - 3) (s := 2 * m + 2) (t := 2 * m + 2)
          (by omega) (by omega) (by omega) h2m2 (by omega) h2m2 ⟨m - 2, by omega⟩ (by omega)
      · have hz : f (2 * m + 2) = 0 := ncard_sortedFiberSlice_eq_zero_of_gt hn1 A (by omega)
        have hle : f (2 * m - 3) ≤ p ^ (n - 1) := ncard_sortedFiberSlice_le_pow hn1 A (2 * m - 3)
        omega
    rw [hK₂_eq] at htot
    have hsplit : (2 * m - 1) * p ^ (n - 1) =
        (2 * m - 4) * p ^ (n - 1) + p ^ (n - 1) + p ^ (n - 1) + p ^ (n - 1) := by
      rw [show 2 * m - 1 = (2 * m - 4) + 1 + 1 + 1 by omega, add_mul, add_mul, add_mul, one_mul]
    omega

/-- Real-division form of `ZMod.pow_lt_two_mul_ncard_sortedFiberSlice`:
`(p : ℝ) ^ (n - 1) / 2 < ((sortedFiberSlice hn1 A (2 * m - 1)).ncard : ℝ)`. -/
theorem pow_div_two_lt_ncard_sortedFiberSlice {p m n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    (hℓ_le : nonemptyFiberCount hn1 A ≤ p - 3) :
    (p : ℝ) ^ (n - 1) / 2 < ((sortedFiberSlice hn1 A (2 * m - 1)).ncard : ℝ) := by
  have hlt := pow_lt_two_mul_ncard_sortedFiberSlice hm hp_eq hp hn hA hcard hℓ_le
  have hlt_r :
      ((p ^ (n - 1) : ℕ) : ℝ) < ((2 * (sortedFiberSlice hn1 A (2 * m - 1)).ncard : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hlt
  push_cast at hlt_r
  linarith

/-- For a prime `p = 6 * m - 1` (`2 ≤ m`), `2 ≤ n`, and sum-free `A ⊆ Fin n → ZMod p` with
`(2 * m - 1) * p ^ (n - 1) ≤ A.ncard` and `nonemptyFiberCount hn1 A ≤ p - 3`, both
`B_i + B_j = Set.univ` and `B_i - B_j = Set.univ` hold for all `1 ≤ i, j ≤ 2 * m - 1`. -/
theorem sortedFiberSlice_add_and_sub_eq_univ {p m n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    (hℓ_le : nonemptyFiberCount hn1 A ≤ p - 3)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * m - 1) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * m - 1) :
    sortedFiberSlice hn1 A i + sortedFiberSlice hn1 A j = Set.univ ∧
      sortedFiberSlice hn1 A i - sortedFiberSlice hn1 A j = Set.univ := by
  have hgt := pow_lt_two_mul_ncard_sortedFiberSlice hm hp_eq hp hn hA hcard hℓ_le
  have hbi : (sortedFiberSlice hn1 A (2 * m - 1)).ncard ≤ (sortedFiberSlice hn1 A i).ncard :=
    ncard_sortedFiberSlice_antitone hn1 A hi1 hi2
  have hbj : (sortedFiberSlice hn1 A (2 * m - 1)).ncard ≤ (sortedFiberSlice hn1 A j).ncard :=
    ncard_sortedFiberSlice_antitone hn1 A hj1 hj2
  have hcardW : Nat.card (Fin (n - 1) → ZMod p) = p ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
  have hadd : sortedFiberSlice hn1 A i + sortedFiberSlice hn1 A j = Set.univ :=
    Set.add_eq_univ_of_ncard_add_ncard_gt (by omega)
  have hneg_ncard : (-sortedFiberSlice hn1 A j).ncard = (sortedFiberSlice hn1 A j).ncard := by
    have himg : -sortedFiberSlice hn1 A j = Neg.neg '' sortedFiberSlice hn1 A j := by ext y; simp
    rw [himg, Set.ncard_image_of_injective _ neg_injective]
  have hsub : sortedFiberSlice hn1 A i - sortedFiberSlice hn1 A j = Set.univ := by
    rw [sub_eq_add_neg]
    exact Set.add_eq_univ_of_ncard_add_ncard_gt (by omega)
  exact ⟨hadd, hsub⟩

/-- For a prime `p = 6 * m - 1` (`2 ≤ m`), `2 ≤ n`, and sum-free `A ⊆ Fin n → ZMod p` with
`(2 * m - 1) * p ^ (n - 1) ≤ A.ncard` and `nonemptyFiberCount hn1 A ≤ p - 3`, the prefix
`C = sortedFiberPrefix hn1 A (2 * m - 1)` is contained in `S = (fun x ↦ x ⟨0, hn1⟩) '' A`, has
cardinality `2 * m - 1`, is sum-free, and satisfies `Disjoint (C + C) S` and `Disjoint (C - C) S`.
-/
theorem sortedFiberPrefix_two_mul_sub_one_disjoint_add_sub {p m n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    (hℓ_le : nonemptyFiberCount hn1 A ≤ p - 3) :
    let C := sortedFiberPrefix hn1 A (2 * m - 1)
    let S := (fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A
    C ⊆ S ∧ C.ncard = 2 * m - 1 ∧ C.IsSumFree ∧
      Disjoint (C + C) S ∧ Disjoint (C - C) S := by
  have hgt := pow_lt_two_mul_ncard_sortedFiberSlice hm hp_eq hp hn hA hcard hℓ_le
  have hne_2m1 : (sortedFiberSlice hn1 A (2 * m - 1)).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have h2m1_le_ℓ : 2 * m - 1 ≤ nonemptyFiberCount hn1 A :=
    (nonempty_sortedFiberSlice_iff hn1 A (by omega)).mp hne_2m1
  set C := sortedFiberPrefix hn1 A (2 * m - 1)
  set S := (fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A
  have hS_eq : S = sortedFiberPrefix hn1 A (nonemptyFiberCount hn1 A) :=
    (sortedFiberPrefix_nonemptyFiberCount hn1 A).symm
  have hCS : C ⊆ S := hS_eq ▸ sortedFiberPrefix_mono hn1 A h2m1_le_ℓ
  have hC_card : C.ncard = 2 * m - 1 := ncard_sortedFiberPrefix hn1 A (by omega)
  have hℓp : nonemptyFiberCount hn1 A ≤ p := nonemptyFiberCount_le hn1 A
  have hdisj_add : Disjoint (C + C) S := by
    rw [hS_eq]
    refine Set.disjoint_left.mpr fun z hzCC hzS ↦ ?_
    obtain ⟨u, huC, v, hvC, rfl⟩ := Set.mem_add.mp hzCC
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := mem_sortedFiberPrefix_iff.mp huC
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := mem_sortedFiberPrefix_iff.mp hvC
    obtain ⟨k, ⟨hk1, hkℓ⟩, hbk⟩ := mem_sortedFiberPrefix_iff.mp hzS
    obtain ⟨y, hy⟩ := (nonempty_sortedFiberSlice_iff hn1 A hk1).mpr hkℓ
    have hdisj := disjoint_add_sortedFiberSlice hA hi1 (by omega) hj1 (by omega)
      hk1 (hkℓ.trans hℓp) hbk.symm
    rw [(sortedFiberSlice_add_and_sub_eq_univ hm hp_eq hp hn hA hcard hℓ_le
      hi1 hi2 hj1 hj2).1] at hdisj
    exact Set.disjoint_left.mp hdisj (Set.mem_univ y) hy
  have hdisj_sub : Disjoint (C - C) S := by
    rw [hS_eq]
    refine Set.disjoint_left.mpr fun z hzCC hzS ↦ ?_
    obtain ⟨u, huC, v, hvC, rfl⟩ := Set.mem_sub.mp hzCC
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := mem_sortedFiberPrefix_iff.mp huC
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := mem_sortedFiberPrefix_iff.mp hvC
    obtain ⟨k, ⟨hk1, hkℓ⟩, hbk⟩ := mem_sortedFiberPrefix_iff.mp hzS
    obtain ⟨y, hy⟩ := (nonempty_sortedFiberSlice_iff hn1 A hk1).mpr hkℓ
    have hdisj := disjoint_sub_sortedFiberSlice hA hi1 (by omega) hj1 (by omega)
      hk1 (hkℓ.trans hℓp) hbk.symm
    rw [(sortedFiberSlice_add_and_sub_eq_univ hm hp_eq hp hn hA hcard hℓ_le
      hi1 hi2 hj1 hj2).2] at hdisj
    exact Set.disjoint_left.mp hdisj (Set.mem_univ y) hy
  exact ⟨hCS, hC_card, Set.isSumFree_iff_disjoint_add.mpr (hdisj_add.mono_right hCS),
    hdisj_add, hdisj_sub⟩

/-- Existential coordinate-projection form of
`ZMod.sortedFiberPrefix_two_mul_sub_one_disjoint_add_sub`: if `A ⊆ Fin n → ZMod p`
(`p = 6 * m - 1`, `2 ≤ m`, `p.Prime`, `2 ≤ n`) is sum-free of size
`(2 * m - 1) * p ^ (n - 1) ≤ A.ncard` and some `I ⊆ ZMod p` with `I.ncard ≤ p - 3` contains all
first coordinates of `A`, then `S = (fun x ↦ x ⟨0, hn1⟩) '' A` contains a sum-free subset `C ⊆ S`
of cardinality `2 * m - 1` with `Disjoint (C + C) S` and `Disjoint (C - C) S`. -/
theorem exists_isSumFree_subset_coord_proj_disjoint_add_sub {p m n : ℕ} {hn1 : 1 ≤ n}
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    {I : Set (ZMod p)} (hIA : ∀ x ∈ A, x ⟨0, hn1⟩ ∈ I) (hI_card : I.ncard ≤ p - 3) :
    let S := (fun x : Fin n → ZMod p ↦ x ⟨0, hn1⟩) '' A
    ∃ C : Set (ZMod p),
      C ⊆ S ∧ C.ncard = 2 * m - 1 ∧ C.IsSumFree ∧
        Disjoint (C + C) S ∧ Disjoint (C - C) S := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hℓ_le : nonemptyFiberCount hn1 A ≤ p - 3 :=
    (nonemptyFiberCount_le_of_subset hn1 hIA).trans hI_card
  exact ⟨sortedFiberPrefix hn1 A (2 * m - 1),
    sortedFiberPrefix_two_mul_sub_one_disjoint_add_sub hm hp_eq hp hn hA hcard hℓ_le⟩
end Claims42And43

section Prop42
private lemma sum_Icc_three_way {M : Type*} [AddCommMonoid M] {a c b : ℕ}
    (hc1 : 1 ≤ c) (hac : a ≤ c) (hcb : c ≤ b) (g : ℕ → M) :
    ∑ k ∈ Finset.Icc a b, g k =
      ∑ k ∈ Finset.Icc a (c - 1), g k + g c + ∑ k ∈ Finset.Icc (c + 1) b, g k := by
  have h1 := sum_Icc_split (a := a) (b := c - 1) (c := b) (by omega) (by omega) g
  have h2 := sum_Icc_split (a := c) (b := c) (c := b) (by omega) hcb g
  rw [Nat.sub_add_cancel hc1] at h1
  rw [Finset.Icc_self, Finset.sum_singleton] at h2
  rw [h1, h2, add_assoc]
private lemma sum_pairs_two_mul_eq (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (f (2 * i - 1) + f (2 * i)) = ∑ k ∈ Finset.Icc 1 (2 * m), f k := by
  let I := Finset.Icc 1 m
  let g₁ : ℕ → ℕ := fun i ↦ 2 * i - 1
  let g₂ : ℕ → ℕ := fun i ↦ 2 * i
  have hinj₁ : Set.InjOn g₁ (I : Set ℕ) := fun u hu v hv huv ↦ by
    obtain ⟨hu1, _⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv1, _⟩ := Finset.mem_Icc.mp hv
    dsimp only [g₁] at huv; omega
  have hinj₂ : Set.InjOn g₂ (I : Set ℕ) := fun u _ v _ huv ↦ by
    dsimp only [g₂] at huv; omega
  have hdisj : Disjoint (I.image g₁) (I.image g₂) := by
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk₁
    obtain ⟨v, _, heq⟩ := Finset.mem_image.mp hk₂
    obtain ⟨hu1, _⟩ := Finset.mem_Icc.mp hu
    dsimp only [g₁, g₂] at heq; omega
  have hunion : (I.image g₁) ∪ (I.image g₂) = Finset.Icc 1 (2 * m) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, I, g₁, g₂]
    constructor
    · rintro (⟨i, ⟨hi1, hi2⟩, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩) <;> omega
    · rintro ⟨hk1, hk2⟩
      by_cases hpar : k % 2 = 1
      · exact Or.inl ⟨(k + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inr ⟨k / 2, ⟨by omega, by omega⟩, by omega⟩
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_image hinj₁, Finset.sum_image hinj₂,
    ← Finset.sum_add_distrib]
private lemma sum_grid_tail_eq {p m : ℕ} (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (f : ℕ → ℕ) :
    ∑ ij ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 3, f (p + ij.2 - 3 * ij.1) =
      ∑ k ∈ Finset.Icc (3 * m) p, f k := by
  refine Finset.sum_bij
    (fun (ij : ℕ × ℕ) (_ : ij ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 3) ↦ p + ij.2 - 3 * ij.1)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij; rw [Finset.mem_Icc] at hi hj ⊢; omega
  · rintro ⟨i₁, j₁⟩ hij₁ ⟨i₂, j₂⟩ hij₂ heq
    obtain ⟨hi₁, hj₁⟩ := Finset.mem_product.mp hij₁
    obtain ⟨hi₂, hj₂⟩ := Finset.mem_product.mp hij₂
    rw [Finset.mem_Icc] at hi₁ hj₁ hi₂ hj₂; dsimp only at heq; ext <;> omega
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    refine ⟨(m - (k - 3 * m) / 3, (k - 3 * m) % 3 + 1),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by dsimp only; omega⟩

/-- **Head-versus-tail sorted-fiber sum bound**: for a prime `p = 6 * m - 1` (`2 ≤ m`), `2 ≤ n`,
and sum-free `A ⊆ Fin n → ZMod p` with `(2 * m - 1) * p ^ (n - 1) ≤ A.ncard` and
`p - 2 ≤ nonemptyFiberCount hn1 A`,
`∑ k ∈ Finset.Icc 1 (3 * m - 1), |B_k| ≤ ∑ k ∈ Finset.Icc (3 * m + 1) p, |B_k| + 2 * p ^ (n - 1)`.
-/
theorem sum_Icc_sortedFiberSlice_head_le_tail_add {p m n : ℕ} [NeZero p]
    {hn1 : 1 ≤ n} (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    (hℓ_ge : p - 2 ≤ nonemptyFiberCount hn1 A) :
    ∑ k ∈ Finset.Icc 1 (3 * m - 1), (sortedFiberSlice hn1 A k).ncard ≤
      ∑ k ∈ Finset.Icc (3 * m + 1) p, (sortedFiberSlice hn1 A k).ncard + 2 * p ^ (n - 1) := by
  have hp2 : p ≠ 2 := by omega
  set f : ℕ → ℕ := fun k ↦ (sortedFiberSlice hn1 A k).ncard
  set q : ℕ := p ^ (n - 2)
  have hpow_n1 : p ^ (n - 1) = p * q := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ']
  have hp1_q : (p + 1) * q = 6 * (m * q) := by
    have hp1 : p + 1 = 6 * m := by omega
    rw [hp1, mul_assoc]
  have hf12 : f 1 + f 2 ≤ p * q := by
    rw [← hpow_n1]
    exact ncard_sortedFiberSlice_pair_le hp hp2 hn hA
      (r := 1) (s := 2) (t := p - 2)
      le_rfl (by omega) (by omega) (by omega) (by omega) hℓ_ge odd_one (by omega)
  let Grid := Finset.Icc 1 m ×ˢ Finset.Icc 1 3
  have hgrid_term : ∀ ij ∈ Grid,
      f (2 * ij.1 - 1) + f (2 * ij.1) + f (p + ij.2 - 3 * ij.1) ≤ 6 * (m * q) := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj1, hj3⟩ := Finset.mem_Icc.mp hj
    dsimp only
    by_cases hle_ℓ : p + j - 3 * i ≤ nonemptyFiberCount hn1 A
    · rw [← hp1_q]
      exact ncard_sortedFiberSlice_triple_le hp hp2 hn hA
        (r := 2 * i - 1) (s := 2 * i) (t := p + j - 3 * i)
        (by omega) (by omega) (by omega) (by omega) (by omega) hle_ℓ
        ⟨i - 1, by omega⟩ (by omega)
    · have hi_eq : i = 1 := by omega
      have hz : f (p + j - 3 * i) = 0 :=
        ncard_sortedFiberSlice_eq_zero_of_gt hn1 A (by omega)
      subst hi_eq
      have hp_le_6m : p * q ≤ 6 * (m * q) := by
        rw [← hp1_q]; exact Nat.mul_le_mul_right q (by omega)
      have h21 : 2 * 1 - 1 = 1 := rfl
      have h22 : 2 * 1 = 2 := rfl
      rw [h21, h22, hz]; omega
  have hgrid_sum_le :
      ∑ ij ∈ Grid, (f (2 * ij.1 - 1) + f (2 * ij.1) + f (p + ij.2 - 3 * ij.1)) ≤
        (3 * m) * (6 * (m * q)) := by
    calc ∑ ij ∈ Grid, (f (2 * ij.1 - 1) + f (2 * ij.1) + f (p + ij.2 - 3 * ij.1))
        ≤ ∑ _ij ∈ Grid, 6 * (m * q) := Finset.sum_le_sum hgrid_term
      _ = #Grid * (6 * (m * q)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (3 * m) * (6 * (m * q)) := by
          dsimp only [Grid]; rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; congr 1; omega
  have hgrid_first :
      ∑ ij ∈ Grid, (f (2 * ij.1 - 1) + f (2 * ij.1)) = 3 * ∑ k ∈ Finset.Icc 1 (2 * m), f k := by
    dsimp only [Grid]; rw [Finset.sum_product]
    have hinner : ∀ i ∈ Finset.Icc 1 m,
        ∑ _j ∈ Finset.Icc 1 3, (f (2 * i - 1) + f (2 * i)) = 3 * (f (2 * i - 1) + f (2 * i)) := by
      intro i _; rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_pairs_two_mul_eq]
  have heq_0038 :
      3 * (∑ k ∈ Finset.Icc 1 (2 * m), f k) + ∑ k ∈ Finset.Icc (3 * m) p, f k ≤
        18 * m ^ 2 * q := by
    rw [Finset.sum_add_distrib, hgrid_first, sum_grid_tail_eq hm hp_eq f] at hgrid_sum_le
    have hrhs : (3 * m) * (6 * (m * q)) = 18 * m ^ 2 * q := by ring
    rwa [hrhs] at hgrid_sum_le
  have hf_2m1 : f (2 * m + 1) ≤ 2 * (m * q) := by
    have htrip : f (2 * m + 1) + f (2 * m + 1) + f (2 * m + 1) ≤ 6 * (m * q) := by
      rw [← hp1_q]
      exact ncard_sortedFiberSlice_triple_le hp hp2 hn hA
        (r := 2 * m + 1) (s := 2 * m + 1) (t := 2 * m + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ⟨m, rfl⟩ (by omega)
    omega
  have hmid_sum :
      3 * (∑ k ∈ Finset.Icc (2 * m + 1) (3 * m - 1), f k) + f (3 * m) ≤
        (6 * m ^ 2 - 4 * m) * q := by
    have hterm_le : ∀ k ∈ Finset.Icc (2 * m + 1) (3 * m - 1), f k ≤ 2 * (m * q) := fun k hk ↦
      (ncard_sortedFiberSlice_antitone hn1 A (by omega) (Finset.mem_Icc.mp hk).1).trans hf_2m1
    have hf_3m_le : f (3 * m) ≤ 2 * (m * q) :=
      (ncard_sortedFiberSlice_antitone hn1 A (by omega) (by omega)).trans hf_2m1
    have hsum_le : ∑ k ∈ Finset.Icc (2 * m + 1) (3 * m - 1), f k ≤ (m - 1) * (2 * (m * q)) := by
      calc ∑ k ∈ Finset.Icc (2 * m + 1) (3 * m - 1), f k
          ≤ ∑ _k ∈ Finset.Icc (2 * m + 1) (3 * m - 1), 2 * (m * q) := Finset.sum_le_sum hterm_le
        _ = (m - 1) * (2 * (m * q)) := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; congr 1; omega
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
    have hs1 : d + 2 - 1 = d + 1 := by omega
    have hs2 : 6 * (d + 2) ^ 2 - 4 * (d + 2) = 6 * d ^ 2 + 20 * d + 16 := by
      have : 6 * (d + 2) ^ 2 = 6 * d ^ 2 + 24 * d + 24 := by ring
      omega
    have halg : 3 * ((d + 2 - 1) * (2 * ((d + 2) * q))) + 2 * ((d + 2) * q) =
        (6 * (d + 2) ^ 2 - 4 * (d + 2)) * q := by rw [hs1, hs2]; ring
    omega
  let P₁ := Finset.Icc 1 (3 * m - 1)
  let P₃ := Finset.Icc (3 * m + 1) p
  have hsplit_1_3m1 :
      ∑ k ∈ Finset.Icc 1 (2 * m), f k + ∑ k ∈ Finset.Icc (2 * m + 1) (3 * m - 1), f k =
        ∑ k ∈ P₁, f k :=
    (sum_Icc_split (a := 1) (b := 2 * m) (c := 3 * m - 1) (by omega) (by omega) f).symm
  have hsplit_3m_p : ∑ k ∈ Finset.Icc (3 * m) p, f k = f (3 * m) + ∑ k ∈ P₃, f k := by
    have h := sum_Icc_split (a := 3 * m) (b := 3 * m) (c := p) (by omega) (by omega) f
    rwa [Finset.Icc_self, Finset.sum_singleton] at h
  have halg_4mp : 18 * m ^ 2 * q + (6 * m ^ 2 - 4 * m) * q = 4 * m * (p * q) := by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
    have hs1 : 6 * (d + 2) ^ 2 - 4 * (d + 2) = 6 * d ^ 2 + 20 * d + 16 := by
      have : 6 * (d + 2) ^ 2 = 6 * d ^ 2 + 24 * d + 24 := by ring
      omega
    have hs2 : 6 * (d + 2) - 1 = 6 * d + 11 := by omega
    rw [hp_eq, hs1, hs2]; ring
  have h3sum : 3 * (∑ k ∈ P₁, f k) =
      3 * (∑ k ∈ Finset.Icc 1 (2 * m), f k) +
        3 * (∑ k ∈ Finset.Icc (2 * m + 1) (3 * m - 1), f k) := by rw [← mul_add, hsplit_1_3m1]
  rw [hsplit_3m_p] at heq_0038
  have htot_split : A.ncard = ∑ k ∈ P₁, f k + f (3 * m) + ∑ k ∈ P₃, f k := by
    rw [← sum_Icc_p_ncard_sortedFiberSlice hn1 A]
    exact sum_Icc_three_way (c := 3 * m) (by omega) (by omega) (by omega) f
  have h2card : (4 * m - 2) * (p * q) ≤ 2 * A.ncard := by
    have h2m : 2 * (2 * m - 1) = 4 * m - 2 := by omega
    calc (4 * m - 2) * (p * q) = 2 * ((2 * m - 1) * p ^ (n - 1)) := by
          rw [← hpow_n1, ← mul_assoc, h2m]
      _ ≤ 2 * A.ncard := Nat.mul_le_mul_left 2 hcard
  have h4m_split : 4 * m * (p * q) = (4 * m - 2) * (p * q) + 2 * (p * q) := by
    have hm_eq : 4 * m = (4 * m - 2) + 2 := by omega
    conv_lhs => rw [hm_eq, add_mul]
  rw [hpow_n1]; change ∑ k ∈ P₁, f k ≤ ∑ k ∈ P₃, f k + 2 * (p * q); omega

/-- **Dense-support $L^1$ fiber uniformity (nonempty-fiber count form)**:
if `p = 6 * m - 1` (`2 ≤ m`) is prime, `2 ≤ n`, and `A ⊆ Fin n → ZMod p` is a sum-free set of size
`(2 * m - 1) * p ^ (n - 1) ≤ A.ncard` with `p - 2 ≤ nonemptyFiberCount hn1 A`, then there exists
`U : ℝ` such that `∑ k : ZMod p, |({x ∈ A | x ⟨0, hn1⟩ = k}.ncard : ℝ) - U| ≤ 2 * p ^ (n - 1)`. -/
theorem exists_sum_abs_ncard_fiber_sub_le_of_nonemptyFiberCount {p m n : ℕ} [NeZero p]
    {hn1 : 1 ≤ n} (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    (hℓ_ge : p - 2 ≤ nonemptyFiberCount hn1 A) :
    ∃ U : ℝ,
      ∑ k : ZMod p, |({x ∈ A | x ⟨0, hn1⟩ = k}.ncard : ℝ) - U| ≤ 2 * (p : ℝ) ^ (n - 1) := by
  classical
  set f : ℕ → ℕ := fun k ↦ (sortedFiberSlice hn1 A k).ncard
  have hdiff_bound :=
    sum_Icc_sortedFiberSlice_head_le_tail_add hm hp_eq hp hn hA hcard hℓ_ge
  refine ⟨(f (3 * m) : ℝ), ?_⟩
  set U : ℝ := (f (3 * m) : ℝ)
  let P₁ := Finset.Icc 1 (3 * m - 1)
  let P₃ := Finset.Icc (3 * m + 1) p
  have hbij_abs :
      ∑ k : ZMod p, |({x ∈ A | x ⟨0, hn1⟩ = k}.ncard : ℝ) - U| =
        ∑ i ∈ Finset.Icc 1 p, |(f i : ℝ) - U| :=
    sum_zmod_fiber_eq_sum_Icc_sortedFiberSlice hn1 A (fun c ↦ |(c : ℝ) - U|)
  rw [hbij_abs,
    sum_Icc_three_way (c := 3 * m) (by omega) (by omega) (by omega) (fun i ↦ |(f i : ℝ) - U|)]
  change ∑ i ∈ P₁, |(f i : ℝ) - U| + |(f (3 * m) : ℝ) - U| + ∑ i ∈ P₃, |(f i : ℝ) - U| ≤ _
  have hP₁_abs :
      ∑ i ∈ P₁, |(f i : ℝ) - U| = (∑ i ∈ P₁, (f i : ℝ)) - ((3 * m - 1 : ℕ) : ℝ) * U := by
    have hcongr : ∀ i ∈ P₁, |(f i : ℝ) - U| = (f i : ℝ) - U := fun i hi ↦ by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      exact abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
        (ncard_sortedFiberSlice_antitone hn1 A hi1 (by omega))))
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_P₁ : #P₁ = 3 * m - 1 := by dsimp only [P₁]; rw [Nat.card_Icc]; omega
    rw [hcard_P₁]
  have hP₃_abs :
      ∑ i ∈ P₃, |(f i : ℝ) - U| = ((3 * m - 1 : ℕ) : ℝ) * U - ∑ i ∈ P₃, (f i : ℝ) := by
    have hcongr : ∀ i ∈ P₃, |(f i : ℝ) - U| = U - (f i : ℝ) := fun i hi ↦ by
      obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
      have hle := ncard_sortedFiberSlice_antitone hn1 A (i := 3 * m) (j := i) (by omega) (by omega)
      rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard_P₃ : #P₃ = 3 * m - 1 := by dsimp only [P₃]; rw [Nat.card_Icc]; omega
    rw [hcard_P₃]
  have hmid_zero : |(f (3 * m) : ℝ) - U| = 0 := by dsimp only [U]; simp
  rw [hP₁_abs, hmid_zero, hP₃_abs]
  have hdiff_r :
      ((∑ k ∈ P₁, f k : ℕ) : ℝ) ≤ ((∑ k ∈ P₃, f k + 2 * p ^ (n - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hdiff_bound
  push_cast at hdiff_r
  linarith

/-- **Dense-support $L^1$ fiber uniformity (empty-fiber count form)**:
if `p = 6 * m - 1` (`2 ≤ m`) is prime, `2 ≤ n`, and `A ⊆ Fin n → ZMod p` is a sum-free set of size
`(2 * m - 1) * p ^ (n - 1) ≤ A.ncard` with at most two empty coordinate fibers
(`{k : ZMod p | {x ∈ A | x ⟨0, hn1⟩ = k} = ∅}.ncard ≤ 2`), then there exists `U : ℝ` such that
`∑ k : ZMod p, |({x ∈ A | x ⟨0, hn1⟩ = k}.ncard : ℝ) - U| ≤ 2 * p ^ (n - 1)`. -/
theorem exists_sum_abs_ncard_fiber_sub_le {p m n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {A : Set (Fin n → ZMod p)} (hA : A.IsSumFree)
    (hcard : (2 * m - 1) * p ^ (n - 1) ≤ A.ncard)
    (hempty : {k : ZMod p | {x ∈ A | x ⟨0, hn1⟩ = k} = ∅}.ncard ≤ 2) :
    ∃ U : ℝ,
      ∑ k : ZMod p, |({x ∈ A | x ⟨0, hn1⟩ = k}.ncard : ℝ) - U| ≤ 2 * (p : ℝ) ^ (n - 1) := by
  have hempty' : {k : ZMod p | coordSlice hn1 A k = ∅}.ncard ≤ 2 := by
    have heq : {k : ZMod p | coordSlice hn1 A k = ∅} =
        {k : ZMod p | {x ∈ A | x ⟨0, hn1⟩ = k} = ∅} := Set.ext fun _ ↦ coordSlice_eq_empty_iff hn1
    rwa [heq]
  exact exists_sum_abs_ncard_fiber_sub_le_of_nonemptyFiberCount hm hp_eq hp hn hA hcard
    (sub_le_nonemptyFiberCount_of_ncard_empty_le hn1 hempty')

/-- **Dense-support $L^1$ fiber uniformity (indexed slice-family form)**:
given a prime `p = 6 * m - 1` (`2 ≤ m`), dimension `2 ≤ n`, and a family
`F : ZMod p → Set (Fin (n - 1) → ZMod p)` with `{k : ZMod p | F k = ∅}.ncard ≤ 2` such that
`A = fiberUnion hn1 F` is sum-free of size `(2 * m - 1) * p ^ (n - 1) ≤ A.ncard`, there exists
`U : ℝ` such that `∑ k : ZMod p, |((F k).ncard : ℝ) - U| ≤ 2 * p ^ (n - 1)`. -/
theorem exists_sum_abs_ncard_slice_sub_le {p m n : ℕ} [NeZero p] {hn1 : 1 ≤ n}
    (hm : 2 ≤ m) (hp_eq : p = 6 * m - 1) (hp : p.Prime) (hn : 2 ≤ n)
    {F : ZMod p → Set (Fin (n - 1) → ZMod p)}
    (hF_sf : (fiberUnion hn1 F).IsSumFree)
    (hF_card : (2 * m - 1) * p ^ (n - 1) ≤ (fiberUnion hn1 F).ncard)
    (hempty : {k : ZMod p | F k = ∅}.ncard ≤ 2) :
    ∃ U : ℝ, ∑ k : ZMod p, |((F k).ncard : ℝ) - U| ≤ 2 * (p : ℝ) ^ (n - 1) := by
  have hempty_slice : {k : ZMod p | coordSlice hn1 (fiberUnion hn1 F) k = ∅}.ncard ≤ 2 := by
    simpa only [coordSlice_fiberUnion] using hempty
  obtain ⟨U, hU⟩ := exists_sum_abs_ncard_fiber_sub_le_of_nonemptyFiberCount hm hp_eq hp hn
    hF_sf hF_card (sub_le_nonemptyFiberCount_of_ncard_empty_le hn1 hempty_slice)
  exact ⟨U, by simpa only [ncard_fiber_fiberUnion] using hU⟩
private lemma prime_eleven : Nat.Prime 11 := by decide

/-- Concrete intended-domain witness in `Fin 2 → ZMod 11` (`p = 11 = 6 * 2 - 1`, `n = 2`)
confirming joint non-vacuity of the hypotheses and conclusion of
`ZMod.exists_sum_abs_ncard_slice_sub_le`: taking every slice `F k` equal to `{y | y 0 ∈ [4, 7]}`
produces a sum-free set of size `44 ≥ 3 * 11` with zero empty fibers and `L^1` deviation `0 ≤ 22`.
-/
theorem exists_dense_sumFree_fin_two_zmod_eleven :
    ∃ F : ZMod 11 → Set (Fin 1 → ZMod 11),
      (fiberUnion (by omega : 1 ≤ 2) F).IsSumFree ∧
        3 * 11 ^ 1 ≤ (fiberUnion (by omega : 1 ≤ 2) F).ncard ∧
        {k : ZMod 11 | F k = ∅}.ncard ≤ 2 ∧
        ∃ U : ℝ, ∑ k : ZMod 11, |((F k).ncard : ℝ) - U| ≤ 2 * (11 : ℝ) ^ 1 := by
  let S₀ : Set (Fin 1 → ZMod 11) := {y | y 0 ∈ iccSet 11 4 7}
  let F : ZMod 11 → Set (Fin 1 → ZMod 11) := fun _ ↦ S₀
  have hn12 : 1 ≤ 2 := by omega
  have hS₀_card : S₀.ncard = 4 := by
    let g : ZMod 11 → Fin 1 → ZMod 11 := fun z _ ↦ z
    have hinj : Function.Injective g := fun z₁ z₂ h ↦ congrFun h 0
    have himg : g '' iccSet 11 4 7 = S₀ := by
      ext y; exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz,
        fun hy ↦ ⟨y 0, hy, funext fun i ↦ by fin_cases i; rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ hinj, ncard_iccSet (by omega) (by omega)]
  have hS₀_ne : S₀ ≠ ∅ := fun h ↦ by rw [h, Set.ncard_empty] at hS₀_card; omega
  have hF_sf : (fiberUnion hn12 F).IsSumFree := by
    let π : (Fin 2 → ZMod 11) →+ ZMod 11 := Pi.evalAddMonoidHom (fun _ ↦ ZMod 11) 1
    have hpre : fiberUnion hn12 F = π ⁻¹' iccSet 11 4 7 := by
      ext x; rw [mem_fiberUnion_iff, headTailLinearEquiv_apply]; rfl
    rw [hpre]
    exact (isSumFree_iccSet_two_mul_four_mul_sub_one (m := 2) (by omega) rfl).preimage π
  have hF_card : 3 * 11 ^ 1 ≤ (fiberUnion hn12 F).ncard := by
    rw [ncard_fiberUnion]
    simp only [F, hS₀_card, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    omega
  have hempty : {k : ZMod 11 | F k = ∅}.ncard ≤ 2 := by simp [F, hS₀_ne]
  exact ⟨F, hF_sf, hF_card, hempty,
    exists_sum_abs_ncard_slice_sub_le (m := 2) (by omega) rfl prime_eleven le_rfl
      hF_sf hF_card hempty⟩
end Prop42
end ZMod

end Papers.arxiv_2408_11232

end
