module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Shifting
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Non-uniform Cross-Intersecting Families: Core Definitions

This module defines the foundational objects and basic APIs used throughout the formalization of
Zhen Jia, Qing Xiang, Jimeng Xiao, and Huajun Zhang, *"Non-uniform Cross-intersecting Families"*
(`arXiv:2411.18426`):

1. `guardedChoose`: integer-indexed binomial coefficient guarding against negative lower indices,
   together with Pascal's identity and absorption identities.
2. `uniformFamily`, `sliceFamily`: `R`-uniform subsets of `Fin n` and uniform `r`-slices, with
   binomial enumeration lemmas.
3. `IsCrossIntersectingSeq`, `IsNonemptyCrossIntersecting`: pairwise cross-intersecting sequences
   of non-empty `R_i`-uniform families and preservation under coordinate shifts.

## Source correspondence

From `main.tex` (Section 1, Introduction; Section 2, Preliminaries):
- `uniformFamily`, `sliceFamily`: `\binom{[n]}{R}`, `(\mathcal{F})_r`.
- `IsCrossIntersectingSeq`, `IsNonemptyCrossIntersecting`: non-empty cross-intersecting sequences.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Guarded binomial coefficients -/

section GuardedChoose

/-- Integer-indexed binomial coefficient `guardedChoose N k`, returning `N.choose k.toNat` when
`0 ≤ k` and `0` when `k < 0` to guard against truncated natural-number subtraction. -/
def guardedChoose (N : ℕ) (k : ℤ) : ℕ := if 0 ≤ k then N.choose k.toNat else 0

/-- Definitional unfolding of `guardedChoose`. -/
theorem guardedChoose_def (N : ℕ) (k : ℤ) :
    guardedChoose N k = if 0 ≤ k then N.choose k.toNat else 0 := by rfl

/-- Evaluation of `guardedChoose N k` when `0 ≤ k`. -/
@[simp] theorem guardedChoose_of_nonneg (N : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    guardedChoose N k = N.choose k.toNat := by rw [guardedChoose_def, ite_eq_left hk]

/-- Evaluation of `guardedChoose N k` when `k < 0`. -/
@[simp] theorem guardedChoose_of_neg (N : ℕ) {k : ℤ} (hk : k < 0) :
    guardedChoose N k = 0 := by rw [guardedChoose_def, ite_eq_right (not_le.mpr hk)]

/-- Evaluation of `guardedChoose N (k : ℤ)` on a non-negative integer cast. -/
theorem guardedChoose_ofNat (N k : ℕ) : guardedChoose N (k : ℤ) = N.choose k := by
  rw [guardedChoose_of_nonneg N (Int.natCast_nonneg k), Int.toNat_natCast]

/-- Lower index zero gives `1`. -/
theorem guardedChoose_zero_right (N : ℕ) : guardedChoose N 0 = 1 := by simp

/-- When `(N : ℤ) < k`, `guardedChoose N k = 0`. -/
theorem guardedChoose_eq_zero_of_lt {N : ℕ} {k : ℤ} (hk : (N : ℤ) < k) :
    guardedChoose N k = 0 := by
  rw [guardedChoose_of_nonneg N (by omega)]; exact Nat.choose_eq_zero_of_lt (by omega)

/-- Conditional natural-number characterization of `guardedChoose N ((b : ℤ) - a)`. -/
theorem guardedChoose_eq_ite (N a b : ℕ) :
    guardedChoose N ((b : ℤ) - a) = if a ≤ b then N.choose (b - a) else 0 := by
  by_cases hab : a ≤ b
  · rw [guardedChoose_of_nonneg N (by omega), ite_eq_left hab,
      show ((b : ℤ) - a).toNat = b - a by omega]
  · rw [guardedChoose_of_neg N (by omega), ite_eq_right hab]

/-- Unconditional Pascal's identity for `guardedChoose`. -/
theorem guardedChoose_succ_left (N : ℕ) (k : ℤ) :
    guardedChoose (N + 1) k = guardedChoose N (k - 1) + guardedChoose N k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [guardedChoose_of_neg (N + 1) hk, guardedChoose_of_neg N (by omega),
      guardedChoose_of_neg N hk]
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
      guardedChoose_ofNat, guardedChoose_ofNat, guardedChoose_ofNat]
    exact Nat.choose_succ_succ N m

/-- Multiplicative identity `(guardedChoose N k : ℤ) * (N + 1) = (guardedChoose (N + 1) k : ℤ) *
(N + 1 - k)` valid for all `N : ℕ` and `k : ℤ`. -/
theorem guardedChoose_mul_succ (N : ℕ) (k : ℤ) :
    (guardedChoose N k : ℤ) * (N + 1) = (guardedChoose (N + 1) k : ℤ) * (N + 1 - k) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [guardedChoose_of_neg N hk, guardedChoose_of_neg (N + 1) hk]; simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    rw [guardedChoose_ofNat, guardedChoose_ofNat]
    rcases le_or_gt m (N + 1) with hm | hm
    · have hz : ((N.choose m * (N + 1) : ℕ) : ℤ) =
          (((N + 1).choose m * (N + 1 - m) : ℕ) : ℤ) :=
        congrArg Nat.cast (Nat.choose_mul_succ_eq N m)
      push_cast [hm] at hz ⊢; exact hz
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < m), Nat.choose_eq_zero_of_lt hm]; simp

/-- Absorption identity `((N : ℤ) + 1) * guardedChoose N k = (k + 1) *
guardedChoose (N + 1) (k + 1)` valid for all `N : ℕ` and `k : ℤ`. -/
theorem succ_mul_guardedChoose (N : ℕ) (k : ℤ) :
    ((N : ℤ) + 1) * guardedChoose N k = (k + 1) * guardedChoose (N + 1) (k + 1) := by
  rcases lt_trichotomy k (-1) with hk | rfl | hk
  · rw [guardedChoose_of_neg N (by omega), guardedChoose_of_neg (N + 1) (by omega)]; simp
  · rw [guardedChoose_of_neg N (by omega)]; simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, guardedChoose_ofNat, guardedChoose_ofNat]
    have hz : (((N + 1) * N.choose m : ℕ) : ℤ) =
        (((N + 1).choose (m + 1) * (m + 1) : ℕ) : ℤ) :=
      congrArg Nat.cast (Nat.add_one_mul_choose_eq N m)
    push_cast at hz ⊢; linarith

/-- Adjacent-index identity `(k + 1) * guardedChoose N (k + 1) =
((N : ℤ) - k) * guardedChoose N k` valid for all `N : ℕ` and `k : ℤ`. -/
theorem guardedChoose_succ_right (N : ℕ) (k : ℤ) :
    (k + 1) * guardedChoose N (k + 1) = ((N : ℤ) - k) * guardedChoose N k := by
  have hp : (guardedChoose (N + 1) (k + 1) : ℤ) =
      (guardedChoose N k : ℤ) + (guardedChoose N (k + 1) : ℤ) := by
    have := guardedChoose_succ_left N (k + 1)
    rw [add_sub_cancel_right] at this
    exact_mod_cast this
  have hm := succ_mul_guardedChoose N k
  rw [hp] at hm; linarith

end GuardedChoose

/-! ### 2. `R`-uniform set families and size slices -/

section UniformAndSlice

/-- The `R`-uniform family of all subsets `A ⊆ Fin n` whose cardinality belongs to `R`. -/
def uniformFamily (n : ℕ) (R : Finset ℕ) : Finset (Finset (Fin n)) := univ.filter fun A ↦ #A ∈ R

/-- Definitional unfolding of `uniformFamily`. -/
theorem uniformFamily_def (n : ℕ) (R : Finset ℕ) :
    uniformFamily n R = univ.filter fun A ↦ #A ∈ R := by rfl

/-- Membership characterization for `uniformFamily`. -/
@[simp, grind =] theorem mem_uniformFamily {n : ℕ} {R : Finset ℕ} {A : Finset (Fin n)} :
    A ∈ uniformFamily n R ↔ #A ∈ R := by simp [uniformFamily_def]

/-- `uniformFamily n ∅` is empty. -/
@[simp] theorem uniformFamily_empty (n : ℕ) : uniformFamily n ∅ = ∅ := by ext A; simp

/-- Singleton `R = {r}` recovers `univ.powersetCard r`. -/
theorem uniformFamily_singleton (n r : ℕ) :
    uniformFamily n {r} = (univ : Finset (Fin n)).powersetCard r := by ext A; simp

/-- Decomposition of `uniformFamily n R` as a disjoint union of `powersetCard r` over `r ∈ R`. -/
theorem uniformFamily_eq_biUnion (n : ℕ) (R : Finset ℕ) :
    uniformFamily n R = R.biUnion fun r ↦ (univ : Finset (Fin n)).powersetCard r := by
  ext A; simp only [mem_uniformFamily, mem_biUnion, mem_powersetCard_univ]
  exact ⟨fun h ↦ ⟨#A, h, rfl⟩, fun ⟨r, hr, hcard⟩ ↦ hcard ▸ hr⟩

/-- Exact cardinality of `uniformFamily n R`: `#(uniformFamily n R) = ∑ r ∈ R, n.choose r`. -/
theorem card_uniformFamily (n : ℕ) (R : Finset ℕ) :
    #(uniformFamily n R) = ∑ r ∈ R, n.choose r := by
  rw [uniformFamily_eq_biUnion, card_biUnion]
  · exact sum_congr rfl fun r _ ↦ by rw [card_powersetCard, card_univ, Fintype.card_fin]
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun A h₁ h₂ ↦
      hne ((mem_powersetCard_univ.mp h₁).symm.trans (mem_powersetCard_univ.mp h₂))

/-- The `r`-uniform slice `{A ∈ ℱ | #A = r}` of a set family `ℱ : Finset (Finset (Fin n))`. -/
def sliceFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) (r : ℕ) : Finset (Finset (Fin n)) :=
  ℱ.filter fun A ↦ #A = r

/-- Definitional unfolding of `sliceFamily`. -/
theorem sliceFamily_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (r : ℕ) :
    sliceFamily ℱ r = ℱ.filter fun A ↦ #A = r := by rfl

/-- Membership characterization for `sliceFamily`. -/
@[simp, grind =] theorem mem_sliceFamily {n : ℕ} {ℱ : Finset (Finset (Fin n))} {r : ℕ}
    {A : Finset (Fin n)} : A ∈ sliceFamily ℱ r ↔ A ∈ ℱ ∧ #A = r := by simp [sliceFamily_def]

/-- `sliceFamily ∅ r` is empty. -/
@[simp] theorem sliceFamily_empty (n r : ℕ) :
    sliceFamily (∅ : Finset (Finset (Fin n))) r = ∅ := by ext A; simp

/-- Every slice is a subset of the ambient family. -/
theorem sliceFamily_subset {n : ℕ} (ℱ : Finset (Finset (Fin n))) (r : ℕ) :
    sliceFamily ℱ r ⊆ ℱ := filter_subset _ _

/-- Every slice `sliceFamily ℱ r` is `r`-uniform (`Set.Sized r`). -/
theorem sized_sliceFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) (r : ℕ) :
    (sliceFamily ℱ r : Set (Finset (Fin n))).Sized r :=
  fun _ hA ↦ (mem_sliceFamily.mp (mem_coe.mp hA)).2

/-- For `r ∈ R`, the `r`-slice of `uniformFamily n R` is `univ.powersetCard r`. -/
theorem sliceFamily_uniformFamily_of_mem {n : ℕ} {R : Finset ℕ} {r : ℕ} (hr : r ∈ R) :
    sliceFamily (uniformFamily n R) r = (univ : Finset (Fin n)).powersetCard r := by
  ext A; simp only [mem_sliceFamily, mem_uniformFamily, mem_powersetCard_univ]
  exact ⟨And.right, fun h ↦ ⟨h ▸ hr, h⟩⟩

/-- Disjoint union decomposition of `ℱ ⊆ uniformFamily n R` into its slices `sliceFamily ℱ r`. -/
theorem biUnion_sliceFamily_of_subset {n : ℕ} {R : Finset ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ uniformFamily n R) : R.biUnion (sliceFamily ℱ) = ℱ := by
  ext A; simp only [mem_biUnion, mem_sliceFamily]
  exact ⟨fun ⟨_, _, hA, _⟩ ↦ hA, fun hA ↦ ⟨#A, mem_uniformFamily.mp (hℱ hA), hA, rfl⟩⟩

/-- Cardinality partition of `ℱ ⊆ uniformFamily n R` into `∑ r ∈ R, #(sliceFamily ℱ r)`. -/
theorem card_eq_sum_sliceFamily {n : ℕ} {R : Finset ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ uniformFamily n R) : #ℱ = ∑ r ∈ R, #(sliceFamily ℱ r) := by
  conv_lhs => rw [← biUnion_sliceFamily_of_subset hℱ]
  exact card_biUnion fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun A h₁ h₂ ↦
    hne ((mem_sliceFamily.mp h₁).2.symm.trans (mem_sliceFamily.mp h₂).2)

/-- Cardinality partition of any family `ℱ : Finset (Finset (Fin n))` over `range (n + 1)`. -/
theorem card_eq_sum_sliceFamily_range {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    #ℱ = ∑ r ∈ range (n + 1), #(sliceFamily ℱ r) := by
  refine card_eq_sum_sliceFamily fun A _ ↦ ?_
  rw [mem_uniformFamily, mem_range, Nat.lt_succ_iff]
  exact (card_le_univ A).trans_eq (Fintype.card_fin n)

end UniformAndSlice

/-! ### 3. Cross-intersecting sequences -/

section CrossIntersectingSeq

/-- A sequence `ℱ : Fin m → Finset (Finset (Fin n))` is *cross-intersecting* if `ℱ i` and `ℱ j`
are cross-intersecting for all `i < j`. -/
def IsCrossIntersectingSeq {m n : ℕ} (ℱ : Fin m → Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin m, i < j →
    Set.CrossIntersecting (ℱ i : Set (Finset (Fin n))) (ℱ j : Set (Finset (Fin n)))

/-- Definitional unfolding of `IsCrossIntersectingSeq`. -/
theorem isCrossIntersectingSeq_def {m n : ℕ} (ℱ : Fin m → Finset (Finset (Fin n))) :
    IsCrossIntersectingSeq ℱ = (∀ i j : Fin m, i < j →
      Set.CrossIntersecting (ℱ i : Set (Finset (Fin n))) (ℱ j : Set (Finset (Fin n)))) := by rfl

/-- Unfolding equivalence for `IsCrossIntersectingSeq`. -/
@[grind =] theorem isCrossIntersectingSeq_iff {m n : ℕ} {ℱ : Fin m → Finset (Finset (Fin n))} :
    IsCrossIntersectingSeq ℱ ↔ ∀ i j : Fin m, i < j →
      Set.CrossIntersecting (ℱ i : Set (Finset (Fin n))) (ℱ j : Set (Finset (Fin n))) := by rfl

/-- Symmetry equivalence for `IsCrossIntersectingSeq`: `i < j` is equivalent to `i ≠ j`. -/
theorem isCrossIntersectingSeq_iff_ne {m n : ℕ} {ℱ : Fin m → Finset (Finset (Fin n))} :
    IsCrossIntersectingSeq ℱ ↔ ∀ i j : Fin m, i ≠ j →
      Set.CrossIntersecting (ℱ i : Set (Finset (Fin n))) (ℱ j : Set (Finset (Fin n))) := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h i j hij.ne⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact h i j hlt
  · exact (hij rfl).elim
  · exact (h j i hgt).symm

/-- Extract `Set.CrossIntersecting (ℱ i) (ℱ j)` for any distinct indices `i ≠ j`. -/
theorem IsCrossIntersectingSeq.crossIntersecting_of_ne {m n : ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (hℱ : IsCrossIntersectingSeq ℱ) {i j : Fin m}
    (hij : i ≠ j) : Set.CrossIntersecting (ℱ i : Set (Finset (Fin n)))
      (ℱ j : Set (Finset (Fin n))) := isCrossIntersectingSeq_iff_ne.mp hℱ i j hij

/-- Any two sets from distinct members of a cross-intersecting sequence are non-disjoint. -/
theorem IsCrossIntersectingSeq.not_disjoint_of_ne {m n : ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (hℱ : IsCrossIntersectingSeq ℱ) {i j : Fin m}
    (hij : i ≠ j) {A B : Finset (Fin n)} (hA : A ∈ ℱ i) (hB : B ∈ ℱ j) : ¬ Disjoint A B :=
  hℱ.crossIntersecting_of_ne hij hA hB

/-- Simultaneous elementary left-shifting preserves `IsCrossIntersectingSeq`. -/
theorem IsCrossIntersectingSeq.coordShift {m n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    {ℱ : Fin m → Finset (Finset (Fin n))} (hℱ : IsCrossIntersectingSeq ℱ) :
    IsCrossIntersectingSeq fun i ↦ Finset.coordShift x y (ℱ i) :=
  fun i j hij ↦ (hℱ i j hij).coordShift hxy

/-- A tuple of families `ℱ : Fin m → Finset (Finset (Fin n))` is *non-empty cross-intersecting*
with size sets `R : Fin m → Finset ℕ` if each `ℱ i` is a non-empty subset of `uniformFamily n (R i)`
and `ℱ` is a cross-intersecting sequence. -/
def IsNonemptyCrossIntersecting {m n : ℕ} (R : Fin m → Finset ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) : Prop :=
  (∀ i : Fin m, ℱ i ⊆ uniformFamily n (R i)) ∧
    (∀ i : Fin m, (ℱ i).Nonempty) ∧ IsCrossIntersectingSeq ℱ

/-- Definitional unfolding of `IsNonemptyCrossIntersecting`. -/
theorem isNonemptyCrossIntersecting_def {m n : ℕ} (R : Fin m → Finset ℕ)
    (ℱ : Fin m → Finset (Finset (Fin n))) : IsNonemptyCrossIntersecting R ℱ =
      ((∀ i : Fin m, ℱ i ⊆ uniformFamily n (R i)) ∧
        (∀ i : Fin m, (ℱ i).Nonempty) ∧ IsCrossIntersectingSeq ℱ) := by rfl

/-- Unfolding equivalence for `IsNonemptyCrossIntersecting`. -/
@[grind =] theorem isNonemptyCrossIntersecting_iff {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} : IsNonemptyCrossIntersecting R ℱ ↔
      (∀ i : Fin m, ℱ i ⊆ uniformFamily n (R i)) ∧
        (∀ i : Fin m, (ℱ i).Nonempty) ∧ IsCrossIntersectingSeq ℱ := by rfl

/-- Pointwise universally quantified equivalence for `IsNonemptyCrossIntersecting`. -/
theorem isNonemptyCrossIntersecting_iff_forall {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} : IsNonemptyCrossIntersecting R ℱ ↔
      ∀ i : Fin m, ℱ i ⊆ uniformFamily n (R i) ∧ (ℱ i).Nonempty ∧ IsCrossIntersectingSeq ℱ :=
  ⟨fun ⟨h1, h2, h3⟩ i ↦ ⟨h1 i, h2 i, h3⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i j hij ↦ (h i).2.2 i j hij⟩⟩

/-- Uniformity inclusion projection for `IsNonemptyCrossIntersecting`. -/
theorem IsNonemptyCrossIntersecting.subset {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (h : IsNonemptyCrossIntersecting R ℱ) (i : Fin m) :
    ℱ i ⊆ uniformFamily n (R i) := h.1 i

/-- Nonemptiness projection for `IsNonemptyCrossIntersecting`. -/
theorem IsNonemptyCrossIntersecting.nonempty {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (h : IsNonemptyCrossIntersecting R ℱ) (i : Fin m) :
    (ℱ i).Nonempty := h.2.1 i

/-- Cross-intersecting sequence projection for `IsNonemptyCrossIntersecting`. -/
theorem IsNonemptyCrossIntersecting.crossIntersectingSeq {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (h : IsNonemptyCrossIntersecting R ℱ) :
    IsCrossIntersectingSeq ℱ := h.2.2

/-- Pairwise cross-intersection for distinct indices in `IsNonemptyCrossIntersecting`. -/
theorem IsNonemptyCrossIntersecting.crossIntersecting_of_ne {m n : ℕ} {R : Fin m → Finset ℕ}
    {ℱ : Fin m → Finset (Finset (Fin n))} (h : IsNonemptyCrossIntersecting R ℱ)
    {i j : Fin m} (hij : i ≠ j) : Set.CrossIntersecting (ℱ i : Set (Finset (Fin n)))
      (ℱ j : Set (Finset (Fin n))) := h.2.2.crossIntersecting_of_ne hij

/-- Simultaneous elementary left-shifting preserves `IsNonemptyCrossIntersecting`. -/
theorem IsNonemptyCrossIntersecting.coordShift {m n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    {R : Fin m → Finset ℕ} {ℱ : Fin m → Finset (Finset (Fin n))}
    (h : IsNonemptyCrossIntersecting R ℱ) :
    IsNonemptyCrossIntersecting R (fun i ↦ Finset.coordShift x y (ℱ i)) := by
  refine ⟨fun i A hA ↦ ?_, fun i ↦ ?_, h.2.2.coordShift hxy⟩
  · rw [mem_uniformFamily]
    rcases mem_coordShift.mp hA with ⟨hA', _⟩ | ⟨_, hiA, hjA, hA'⟩
    · exact mem_uniformFamily.mp (h.1 i hA')
    · have hmem := mem_uniformFamily.mp (h.1 i hA')
      have hcard : #(insert y (A.erase x)) = #A := by
        rw [card_insert_of_notMem (mt mem_of_mem_erase hjA), card_erase_of_mem hiA,
          Nat.sub_add_cancel (card_pos.mpr ⟨x, hiA⟩)]
      rwa [← hcard]
  · obtain ⟨A, hA⟩ := h.2.1 i
    rw [← card_pos, Finset.card_coordShift, card_pos]; exact ⟨A, hA⟩

end CrossIntersectingSeq

end Papers.arxiv_2411_18426
end
