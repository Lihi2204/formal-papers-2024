module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Baxter's Combinatorial Lemma and Bridge Half-Plane Equivalence

Formalization of Baxter's combinatorial lemma (`lem:baxters_lemma`) and the bridge half-plane
equivalence (`lem:baxter_corollary`) from Section 2.2.2 (lines 849–874 of
`occupation_time.tex`) of Aurzada–Döring–Pitters
(`arXiv:2406.09886`), under standard Lean axioms:

## Main declarations

- `crossProd2D`, `leftHalfSpace`, `leftHalfSpaceOpen`: planar cross product
  `z₁ w₂ - z₂ w₁` and the closed and open left half-spaces `H(z)` and `H^∘(z)`.
- `IsSkewVecs`: Baxter's skewness condition on a finite planar vector family `z : Fin n → ℝ × ℝ`.
- `cyclicShiftPartialSum`: partial sums `∑_{i < k} z (i + r)` under a cyclic shift `r : Fin n`.
- `baxter_lemma_cyclicShift`, `baxter_lemma_cyclicShift_closed`: repaired form of
  `lem:baxters_lemma` showing that for `n ≥ 1` and skew `z`, there is a unique cyclic shift `r`
  whose partial sums stay in `H(∑ i, z i)` (and strictly in `H^∘(∑ i, z i)` for `1 ≤ k < n`).
- `baxter_lemma_oneCycle_counterexample`: explicit skew family on `Fin 3` whose unique valid
  cyclic shift is `r = 0` (`id`), so zero full-support 1-cycles in `Cyc(3)` satisfy the claim.
- `bridgeFn`, `baxter_corollary_open`, `baxter_corollary_closed`, `baxter_corollary_closed_of_end`:
  repaired open and closed equivalences for `lem:baxter_corollary`.
- `baxter_corollary_closed_counterexample`: explicit counterexample (`f ≡ 0`, `n = 1`,
  `t = ![0, 1/2, 1]`) showing the literal strict/closed mixture in `lem:baxter_corollary` fails.

## Source correspondence

- `occupation_time.tex`: Section 2.2.2, `lem:baxters_lemma` and
  `lem:baxter_corollary` (lines 849–874).

## Formalization notes

- In `lem:baxters_lemma` (lines 855–861), the theorem is stated over `Cyc(n)` (full-support
  1-cycles) rather than the `n` cyclic shifts `i ↦ i + r`; when `r = 0` (`id`) is the unique
  good cyclic shift on `Fin 3`, no 1-cycle satisfies the condition
  (`baxter_lemma_oneCycle_counterexample`).
- In `lem:baxter_corollary` (lines 866–869), strict positivity `f̊(t_k) > 0` (`1 ≤ k ≤ n`) is
  equated with membership of `(t_k, f(t_k))` (`1 ≤ k ≤ n + 1`) in the closed half-space
  `H((1, f(1)))`, which includes the boundary line (`baxter_corollary_closed_counterexample`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2406_09886

/-! ### 1. Planar cross product and left half-spaces -/

section CrossProdAndHalfSpaces

/-- Two-dimensional cross product (signed determinant) `z.1 * w.2 - z.2 * w.1`. -/
noncomputable def crossProd2D (z w : ℝ × ℝ) : ℝ :=
  z.1 * w.2 - z.2 * w.1

theorem crossProd2D_def (z w : ℝ × ℝ) : crossProd2D z w = z.1 * w.2 - z.2 * w.1 := rfl

@[simp]
theorem crossProd2D_self (z : ℝ × ℝ) : crossProd2D z z = 0 := by simp [crossProd2D]; ring

theorem crossProd2D_antisymm (z w : ℝ × ℝ) : crossProd2D z w = -crossProd2D w z := by
  simp only [crossProd2D]; ring

@[simp]
theorem crossProd2D_zero_left (w : ℝ × ℝ) : crossProd2D 0 w = 0 := by simp [crossProd2D]

@[simp]
theorem crossProd2D_zero_right (z : ℝ × ℝ) : crossProd2D z 0 = 0 := by simp [crossProd2D]

theorem crossProd2D_add_left (z₁ z₂ w : ℝ × ℝ) :
    crossProd2D (z₁ + z₂) w = crossProd2D z₁ w + crossProd2D z₂ w := by
  simp only [crossProd2D, Prod.fst_add, Prod.snd_add]; ring

theorem crossProd2D_add_right (z w₁ w₂ : ℝ × ℝ) :
    crossProd2D z (w₁ + w₂) = crossProd2D z w₁ + crossProd2D z w₂ := by
  simp only [crossProd2D, Prod.fst_add, Prod.snd_add]; ring

theorem crossProd2D_sub_right (z w₁ w₂ : ℝ × ℝ) :
    crossProd2D z (w₁ - w₂) = crossProd2D z w₁ - crossProd2D z w₂ := by
  simp only [crossProd2D, Prod.fst_sub, Prod.snd_sub]; ring

theorem crossProd2D_smul_right (c : ℝ) (z w : ℝ × ℝ) :
    crossProd2D z (c • w) = c * crossProd2D z w := by
  simp only [crossProd2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem crossProd2D_sum_right {ι : Type*} (s : Finset ι) (z : ℝ × ℝ) (f : ι → ℝ × ℝ) :
    crossProd2D z (∑ i ∈ s, f i) = ∑ i ∈ s, crossProd2D z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, crossProd2D_add_right, ih, Finset.sum_insert ha]

/-- For nonzero `z : ℝ × ℝ`, `crossProd2D z w = 0` holds if and only if `w` is a scalar multiple
of `z`. -/
theorem crossProd2D_eq_zero_iff {z w : ℝ × ℝ} (hz : z ≠ 0) :
    crossProd2D z w = 0 ↔ ∃ c : ℝ, w = (c * z.1, c * z.2) := by
  constructor
  · intro h
    rw [crossProd2D_def] at h
    by_cases hz1 : z.1 ≠ 0
    · exact ⟨w.1 / z.1, Prod.ext (by field_simp [hz1]) (by field_simp [hz1]; linarith)⟩
    · have hz1' : z.1 = 0 := not_ne_iff.mp hz1
      have hz2 : z.2 ≠ 0 := fun h2 ↦ hz (Prod.ext hz1' h2)
      refine ⟨w.2 / z.2, Prod.ext ?_ (by field_simp [hz2])⟩
      rw [hz1', zero_mul, zero_sub, neg_eq_zero] at h
      rw [(mul_eq_zero.mp h).resolve_left hz2, hz1', mul_zero]
  · rintro ⟨c, rfl⟩
    simp only [crossProd2D]; ring

/-- Closed left half-space `H(z) = {w ∈ ℝ² | 0 ≤ crossProd2D z w}` induced by `z` (including the
line through `0` and `z`). -/
def leftHalfSpace (z : ℝ × ℝ) : Set (ℝ × ℝ) := {w | 0 ≤ crossProd2D z w}

theorem leftHalfSpace_def (z : ℝ × ℝ) : leftHalfSpace z = {w | 0 ≤ crossProd2D z w} := rfl

@[simp]
theorem mem_leftHalfSpace_iff (z w : ℝ × ℝ) : w ∈ leftHalfSpace z ↔ 0 ≤ crossProd2D z w := Iff.rfl

theorem self_mem_leftHalfSpace (z : ℝ × ℝ) : z ∈ leftHalfSpace z := by simp

theorem zero_mem_leftHalfSpace (z : ℝ × ℝ) : (0 : ℝ × ℝ) ∈ leftHalfSpace z := by simp

/-- Open left half-space `H^∘(z) = {w ∈ ℝ² | 0 < crossProd2D z w}` induced by `z`. -/
def leftHalfSpaceOpen (z : ℝ × ℝ) : Set (ℝ × ℝ) := {w | 0 < crossProd2D z w}

theorem leftHalfSpaceOpen_def (z : ℝ × ℝ) : leftHalfSpaceOpen z = {w | 0 < crossProd2D z w} := rfl

@[simp]
theorem mem_leftHalfSpaceOpen_iff (z w : ℝ × ℝ) :
    w ∈ leftHalfSpaceOpen z ↔ 0 < crossProd2D z w := Iff.rfl

theorem leftHalfSpaceOpen_subset_leftHalfSpace (z : ℝ × ℝ) :
    leftHalfSpaceOpen z ⊆ leftHalfSpace z := fun _ hw ↦ by
  simp only [mem_leftHalfSpaceOpen_iff, mem_leftHalfSpace_iff] at hw ⊢
  exact le_of_lt hw

theorem not_self_mem_leftHalfSpaceOpen (z : ℝ × ℝ) : z ∉ leftHalfSpaceOpen z := by simp

end CrossProdAndHalfSpaces

/-! ### 2. Skew vectors and cyclic-shift partial sums -/

section SkewVecsAndShifts

/-- Baxter's skewness condition: `z : Fin n → ℝ × ℝ` is skew if whenever two subset sums
`∑ k ∈ M, z k` and `∑ k ∈ M', z k` satisfy `∑ k ∈ M, z k = c • ∑ k ∈ M', z k` for some
`c ≠ 0`, we must have `M = M'`. -/
def IsSkewVecs {n : ℕ} (z : Fin n → ℝ × ℝ) : Prop :=
  ∀ M M' : Finset (Fin n), ∀ c : ℝ, c ≠ 0 →
    (∑ k ∈ M, z k) = (c * (∑ k ∈ M', z k).1, c * (∑ k ∈ M', z k).2) → M = M'

theorem isSkewVecs_def {n : ℕ} (z : Fin n → ℝ × ℝ) :
    IsSkewVecs z = (∀ M M' : Finset (Fin n), ∀ c : ℝ, c ≠ 0 →
      (∑ k ∈ M, z k) = (c * (∑ k ∈ M', z k).1, c * (∑ k ∈ M', z k).2) → M = M') := rfl

theorem isSkewVecs_iff {n : ℕ} (z : Fin n → ℝ × ℝ) :
    IsSkewVecs z ↔ ∀ M M' : Finset (Fin n), ∀ c : ℝ, c ≠ 0 →
      (∑ k ∈ M, z k) = (c * (∑ k ∈ M', z k).1, c * (∑ k ∈ M', z k).2) → M = M' := Iff.rfl

/-- Every nonempty subset sum of a skew family is nonzero. -/
theorem IsSkewVecs.sum_ne_zero {n : ℕ} {z : Fin n → ℝ × ℝ} (hz : IsSkewVecs z)
    {M : Finset (Fin n)} (hM : M.Nonempty) : (∑ k ∈ M, z k) ≠ 0 := by
  intro h0
  exact hM.ne_empty (hz M ∅ 1 one_ne_zero (by ext <;> simp [h0]))

/-- The total sum of a nonempty skew family (`1 ≤ n`) is nonzero. -/
theorem IsSkewVecs.total_ne_zero {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℝ × ℝ} (hz : IsSkewVecs z) :
    (∑ k : Fin n, z k) ≠ 0 :=
  hz.sum_ne_zero ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- No nonempty proper subset sum of a skew family is collinear with the total sum. -/
theorem IsSkewVecs.crossProd2D_total_ne_zero {n : ℕ} {z : Fin n → ℝ × ℝ} (hz : IsSkewVecs z)
    {M : Finset (Fin n)} (hM : M.Nonempty) (hM' : M ≠ Finset.univ) :
    crossProd2D (∑ i : Fin n, z i) (∑ k ∈ M, z k) ≠ 0 := by
  have hS : (∑ i : Fin n, z i) ≠ 0 := hz.sum_ne_zero ⟨hM.choose, Finset.mem_univ _⟩
  intro hcross
  obtain ⟨c, hc⟩ := (crossProd2D_eq_zero_iff hS).mp hcross
  have hc0 : c ≠ 0 := fun h0 ↦ hz.sum_ne_zero hM (by rw [hc, h0, zero_mul, zero_mul]; ext <;> rfl)
  exact hM' (hz M Finset.univ c hc0 hc)

/-- Partial sum `∑_{i < k} z (i + r)` of the first `k` vectors after a cyclic shift by `r`. -/
noncomputable def cyclicShiftPartialSum {n : ℕ} (z : Fin n → ℝ × ℝ) (r : Fin n) (k : ℕ) :
    ℝ × ℝ :=
  ∑ i : Fin n with i.1 < k, z (i + r)

theorem cyclicShiftPartialSum_def {n : ℕ} (z : Fin n → ℝ × ℝ) (r : Fin n) (k : ℕ) :
    cyclicShiftPartialSum z r k = ∑ i : Fin n with i.1 < k, z (i + r) := rfl

@[simp]
theorem cyclicShiftPartialSum_zero {n : ℕ} (z : Fin n → ℝ × ℝ) (r : Fin n) :
    cyclicShiftPartialSum z r 0 = 0 := by simp [cyclicShiftPartialSum]

private lemma fin_add_right_inj {n : ℕ} (r : Fin n) : Function.Injective (fun i : Fin n ↦ i + r) :=
  fun a b h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_add_eq_ite, Fin.val_add_eq_ite] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

theorem cyclicShiftPartialSum_of_le {n : ℕ} (z : Fin n → ℝ × ℝ) (r : Fin n) {k : ℕ}
    (hk : n ≤ k) : cyclicShiftPartialSum z r k = ∑ i : Fin n, z i := by
  have hf : (Finset.univ.filter fun i : Fin n ↦ i.1 < k) = Finset.univ := by
    ext i; simp [lt_of_lt_of_le i.isLt hk]
  rw [cyclicShiftPartialSum, hf]
  refine Finset.sum_bij (fun i _ ↦ i + r) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ fin_add_right_inj r h) (fun j _ ↦ ?_) (fun _ _ ↦ rfl)
  by_cases hrj : r.1 ≤ j.1
  · exact ⟨⟨j.1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by
      rw [Fin.val_add_eq_of_add_lt (by dsimp; omega)]; dsimp; omega)⟩
  · exact ⟨⟨j.1 + n - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by
      rw [Fin.val_add_eq_ite]; split_ifs with h <;> dsimp at * <;> omega)⟩

@[simp]
theorem cyclicShiftPartialSum_self {n : ℕ} (z : Fin n → ℝ × ℝ) (r : Fin n) :
    cyclicShiftPartialSum z r n = ∑ i : Fin n, z i :=
  cyclicShiftPartialSum_of_le z r le_rfl

/-- Cross-product telescope identity for cyclic-shift partial sums: for `k < n`, the signed area
with the total sum `S = ∑ i, z i` is the difference of the prefix-sum cross products at
`⟨k, hk⟩ + r` and `r`. -/
theorem crossProd2D_cyclicShiftPartialSum {n : ℕ} (z : Fin n → ℝ × ℝ) (r : Fin n) {k : ℕ}
    (hk : k < n) :
    crossProd2D (∑ i : Fin n, z i) (cyclicShiftPartialSum z r k) =
      crossProd2D (∑ i : Fin n, z i) (∑ i : Fin n with i.1 < (⟨k, hk⟩ + r).1, z i) -
        crossProd2D (∑ i : Fin n, z i) (∑ i : Fin n with i.1 < r.1, z i) := by
  let S : ℝ × ℝ := ∑ i : Fin n, z i
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < r.1
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < (⟨k, hk⟩ + r).1
  let e : Fin n ↪ Fin n := ⟨fun i ↦ i + r, fin_add_right_inj r⟩
  let M : Finset (Fin n) := (Finset.univ.filter fun i : Fin n ↦ i.1 < k).map e
  have hMsum : cyclicShiftPartialSum z r k = ∑ j ∈ M, z j := by
    simp [cyclicShiftPartialSum, M, e, Finset.sum_map]
  rw [hMsum]
  by_cases hrk : r.1 + k < n
  · have hval : (⟨k, hk⟩ + r).1 = r.1 + k := by
      rw [Fin.val_add_eq_of_add_lt (by dsimp; omega)]; dsimp; omega
    have hAB : A ⊆ B := fun j hj ↦ by
      simp only [A, B, hval, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    have hM_eq : M = B \ A := by
      ext j
      simp only [M, B, A, hval, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, e, Function.Embedding.coeFn_mk, not_lt]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [Fin.val_add_eq_of_add_lt (by omega)]; exact ⟨by omega, by omega⟩
      · rintro ⟨hjb, hja⟩
        refine ⟨⟨j.1 - r.1, by omega⟩, by dsimp; omega, Fin.ext ?_⟩
        rw [Fin.val_add_eq_of_add_lt (by dsimp; omega)]; dsimp; omega
    have hsdiff : (∑ j ∈ M, z j) + ∑ j ∈ A, z j = ∑ j ∈ B, z j := by
      rw [hM_eq, Finset.sum_sdiff hAB]
    have hcp := congrArg (crossProd2D S) hsdiff
    rw [crossProd2D_add_right] at hcp
    exact eq_sub_of_add_eq hcp
  · have hrk' : n ≤ r.1 + k := not_lt.mp hrk
    have hval : (⟨k, hk⟩ + r).1 = r.1 + k - n := by
      rw [Fin.val_add_eq_ite]; split_ifs with h <;> dsimp at * <;> omega
    have hBA : B ⊆ A := fun j hj ↦ by
      simp only [A, B, hval, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    have hM_eq : M = Finset.univ \ (A \ B) := by
      ext j
      simp only [M, B, A, hval, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, e, Function.Embedding.coeFn_mk, not_and, not_lt]
      constructor
      · rintro ⟨i, hi, rfl⟩ hja
        rw [Fin.val_add_eq_ite] at hja ⊢
        split_ifs at hja ⊢ <;> omega
      · intro hj
        by_cases hja : j.1 < r.1
        · refine ⟨⟨j.1 + n - r.1, by omega⟩, by dsimp; omega, Fin.ext ?_⟩
          rw [Fin.val_add_eq_ite]; have := hj hja; split_ifs with h <;> dsimp at * <;> omega
        · refine ⟨⟨j.1 - r.1, by omega⟩, by dsimp; omega, Fin.ext ?_⟩
          rw [Fin.val_add_eq_of_add_lt (by dsimp; omega)]; dsimp; omega
    have hsdiff1 : (∑ j ∈ M, z j) + ∑ j ∈ A \ B, z j = S := by
      rw [hM_eq, Finset.sum_sdiff (Finset.subset_univ _)]
    have hsdiff2 : (∑ j ∈ A \ B, z j) + ∑ j ∈ B, z j = ∑ j ∈ A, z j := Finset.sum_sdiff hBA
    have hcp1 := congrArg (crossProd2D S) hsdiff1
    have hcp2 := congrArg (crossProd2D S) hsdiff2
    rw [crossProd2D_add_right, crossProd2D_self] at hcp1
    rw [crossProd2D_add_right] at hcp2
    linarith

/-- For a skew family `z`, the map `j ↦ crossProd2D (∑ i, z i) (∑ i with i.1 < j.1, z i)` is
injective on `Fin n`. -/
theorem injective_crossProd2D_prefixSum {n : ℕ} {z : Fin n → ℝ × ℝ} (hz : IsSkewVecs z) :
    Function.Injective fun j : Fin n ↦
      crossProd2D (∑ i : Fin n, z i) (∑ i : Fin n with i.1 < j.1, z i) := by
  intro j₁ j₂ heq
  by_contra hne
  suffices hbad : ∀ a b : Fin n, a < b →
      crossProd2D (∑ i : Fin n, z i) (∑ i : Fin n with i.1 < a.1, z i) =
        crossProd2D (∑ i : Fin n, z i) (∑ i : Fin n with i.1 < b.1, z i) → False by
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact hbad j₁ j₂ h12 heq
    · exact hbad j₂ j₁ h21 heq.symm
  intro a b hab hcross
  let M : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a.1 ≤ i.1 ∧ i.1 < b.1
  have hMne : M.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl, hab⟩⟩
  have hMnu : M ≠ Finset.univ := fun huniv ↦
    (lt_irrefl b.1) (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ b)).2.2
  have hsub : (Finset.univ.filter fun i : Fin n ↦ i.1 < a.1) ⊆
      Finset.univ.filter fun i : Fin n ↦ i.1 < b.1 := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact lt_trans hi hab
  have hM_eq : M = (Finset.univ.filter fun i : Fin n ↦ i.1 < b.1) \
      (Finset.univ.filter fun i : Fin n ↦ i.1 < a.1) := by
    ext i; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega
  have hdiff :
      (∑ i : Fin n with i.1 < b.1, z i) - (∑ i : Fin n with i.1 < a.1, z i) = ∑ i ∈ M, z i := by
    rw [sub_eq_iff_eq_add, hM_eq, Finset.sum_sdiff hsub]
  have hzero : crossProd2D (∑ i : Fin n, z i) (∑ i ∈ M, z i) = 0 := by
    rw [← hdiff, crossProd2D_sub_right, hcross, sub_self]
  exact hz.crossProd2D_total_ne_zero hMne hMnu hzero

end SkewVecsAndShifts

/-! ### 3. Baxter's combinatorial lemma (`lem:baxters_lemma`) -/

section BaxtersLemma

/-- For a skew family `z`, a cyclic shift `r` keeps all partial sums `1 ≤ k ≤ n` in the closed
left half-space `H(∑ i, z i)` if and only if the proper partial sums `1 ≤ k ≤ n - 1` lie in the
open left half-space `H^∘(∑ i, z i)`. -/
theorem baxter_lemma_cyclicShift_open_iff {n : ℕ} {z : Fin n → ℝ × ℝ} (hz : IsSkewVecs z)
    (r : Fin n) :
    (∀ k ∈ Finset.Icc 1 n, cyclicShiftPartialSum z r k ∈ leftHalfSpace (∑ i, z i)) ↔
      (∀ k ∈ Finset.Icc 1 (n - 1),
        cyclicShiftPartialSum z r k ∈ leftHalfSpaceOpen (∑ i, z i)) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
  constructor
  · intro h k hk
    rw [Finset.mem_Icc] at hk
    have hkn : k < n := by omega
    have hnonneg : 0 ≤ crossProd2D (∑ i, z i) (cyclicShiftPartialSum z r k) :=
      h k (Finset.mem_Icc.mpr ⟨hk.1, hkn.le⟩)
    let M : Finset (Fin n) :=
      (Finset.univ.filter fun i : Fin n ↦ i.1 < k).map ⟨fun i ↦ i + r, fin_add_right_inj r⟩
    have hsumM : cyclicShiftPartialSum z r k = ∑ j ∈ M, z j := by
      simp [cyclicShiftPartialSum, M, Finset.sum_map]
    have hMne : M.Nonempty := ⟨⟨0, hn⟩ + r, Finset.mem_map.mpr
      ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩⟩
    have hMnu : M ≠ Finset.univ := by
      intro huniv
      have hcard : M.card = n := by rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hcardM : M.card = k := by
        rw [Finset.card_map]
        have hf : (Finset.univ.filter fun i : Fin n ↦ i.1 < k) =
            Finset.univ.map ⟨fun j : Fin k ↦ ⟨j.1, lt_trans j.isLt hkn⟩,
              fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
        rw [hf, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    have hne : crossProd2D (∑ i, z i) (cyclicShiftPartialSum z r k) ≠ 0 := by
      rw [hsumM]; exact hz.crossProd2D_total_ne_zero hMne hMnu
    exact lt_of_le_of_ne hnonneg hne.symm
  · intro h k hk
    rw [Finset.mem_Icc] at hk
    rcases Nat.lt_or_eq_of_le hk.2 with hkn | rfl
    · exact leftHalfSpaceOpen_subset_leftHalfSpace _
        (h k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩))
    · rw [cyclicShiftPartialSum_self]; exact self_mem_leftHalfSpace _

/-- **Baxter's combinatorial lemma (`lem:baxters_lemma`, repaired cyclic-shift form)**:
for `n ≥ 1` and skew `z : Fin n → ℝ × ℝ`, there is a unique cyclic shift `r : Fin n` such that
every partial sum `∑_{i < k} z (i + r)` (`1 ≤ k ≤ n`) lies in `H(∑ i, z i)`, and every proper
partial sum (`1 ≤ k ≤ n - 1`) lies strictly in `H^∘(∑ i, z i)`. -/
theorem baxter_lemma_cyclicShift {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℝ × ℝ}
    (hz : IsSkewVecs z) :
    ∃! r : Fin n,
      (∀ k ∈ Finset.Icc 1 n, cyclicShiftPartialSum z r k ∈ leftHalfSpace (∑ i, z i)) ∧
        (∀ k ∈ Finset.Icc 1 (n - 1),
          cyclicShiftPartialSum z r k ∈ leftHalfSpaceOpen (∑ i, z i)) := by
  let S : ℝ × ℝ := ∑ i : Fin n, z i
  let g : Fin n → ℝ := fun j ↦ crossProd2D S (∑ i : Fin n with i.1 < j.1, z i)
  have hginj : Function.Injective g := injective_crossProd2D_prefixSum hz
  obtain ⟨r, _, hrmin⟩ :=
    Finset.exists_min_image Finset.univ g ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hr_open : ∀ k ∈ Finset.Icc 1 (n - 1),
      cyclicShiftPartialSum z r k ∈ leftHalfSpaceOpen S := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkn : k < n := by omega
    have hne : (⟨k, hkn⟩ : Fin n) + r ≠ r := fun h ↦ by
      have hv := congrArg Fin.val h
      have := r.isLt
      rw [Fin.val_add_eq_ite] at hv
      dsimp at hv
      split_ifs at hv <;> omega
    have hlt : g r < g (⟨k, hkn⟩ + r) :=
      lt_of_le_of_ne (hrmin _ (Finset.mem_univ _)) fun heq ↦ hne (hginj heq).symm
    rw [mem_leftHalfSpaceOpen_iff, crossProd2D_cyclicShiftPartialSum z r hkn]
    exact sub_pos.mpr hlt
  have hr_closed : ∀ k ∈ Finset.Icc 1 n, cyclicShiftPartialSum z r k ∈ leftHalfSpace S :=
    (baxter_lemma_cyclicShift_open_iff hz r).mpr hr_open
  refine ⟨r, ⟨hr_closed, hr_open⟩, ?_⟩
  rintro r' ⟨hr'_closed, _⟩
  by_contra hne
  let d : Fin n := ⟨(r.1 + (n - r'.1)) % n, Nat.mod_lt _ hn⟩
  have hd_pos : 1 ≤ d.1 := by
    by_contra hd0
    dsimp [d] at hd0
    have hmod : (r.1 + (n - r'.1)) % n = 0 := by omega
    have := r.isLt
    have := r'.isLt
    apply hne
    ext
    rcases Nat.lt_or_ge (r.1 + (n - r'.1)) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  have hdr : d + r' = r := by
    ext; rw [Fin.val_add_eq_ite]
    have := r.isLt
    have := r'.isLt
    rcases Nat.lt_or_ge r.1 r'.1 with hlt | hge
    · have hdval : d.1 = r.1 + n - r'.1 := by
        dsimp [d]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hdval]; split_ifs with h <;> omega
    · have hdval : d.1 = r.1 - r'.1 := by
        dsimp [d]
        have heq : r.1 + (n - r'.1) = (r.1 - r'.1) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdval]; split_ifs with h <;> omega
  have hle : 0 ≤ crossProd2D S (cyclicShiftPartialSum z r' d.1) :=
    hr'_closed d.1 (Finset.mem_Icc.mpr ⟨hd_pos, d.isLt.le⟩)
  rw [crossProd2D_cyclicShiftPartialSum z r' d.isLt] at hle
  have hlt : g r < g r' :=
    lt_of_le_of_ne (hrmin r' (Finset.mem_univ _)) fun heq ↦ hne (hginj heq).symm
  have hgr : g (⟨d.1, d.isLt⟩ + r') = g r := by
    rw [show (⟨d.1, d.isLt⟩ : Fin n) = d from Fin.ext rfl, hdr]
  change 0 ≤ g (⟨d.1, d.isLt⟩ + r') - g r' at hle
  rw [hgr] at hle
  linarith

/-- Closed half-space formulation of Baxter's combinatorial lemma (`lem:baxters_lemma`). -/
theorem baxter_lemma_cyclicShift_closed {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℝ × ℝ}
    (hz : IsSkewVecs z) :
    ∃! r : Fin n,
      ∀ k ∈ Finset.Icc 1 n, cyclicShiftPartialSum z r k ∈ leftHalfSpace (∑ i, z i) := by
  obtain ⟨r, ⟨hr_closed, _⟩, hr_uniq⟩ := baxter_lemma_cyclicShift hn hz
  exact ⟨r, hr_closed, fun r' hr' ↦
    hr_uniq r' ⟨hr', (baxter_lemma_cyclicShift_open_iff hz r').mp hr'⟩⟩

/-- Number of full-support 1-cycles `π ∈ Cyc(n)` whose partial sums `∑_{i < k} z (π i)`
(`1 ≤ k ≤ n`) all lie in the closed left half-space `H(∑ i, z i)`. -/
noncomputable def oneCycleHalfSpaceCount {n : ℕ} (z : Fin n → ℝ × ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
    π.IsCycle ∧ π.support = Finset.univ ∧
      ∀ k ∈ Finset.Icc 1 n, (∑ i : Fin n with i.1 < k, z (π i)) ∈ leftHalfSpace (∑ i, z i)).card

theorem oneCycleHalfSpaceCount_eq_zero_iff {n : ℕ} (z : Fin n → ℝ × ℝ) :
    oneCycleHalfSpaceCount z = 0 ↔
      ∀ π : Equiv.Perm (Fin n), π.IsCycle → π.support = Finset.univ →
        ¬ ∀ k ∈ Finset.Icc 1 n,
          (∑ i : Fin n with i.1 < k, z (π i)) ∈ leftHalfSpace (∑ i, z i) := by
  classical
  simp only [oneCycleHalfSpaceCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, not_and]

private def skewExampleIntSum (b0 b1 b2 : Bool) : ℤ × ℤ :=
  (if b0 then (1, 1) else 0) + (if b1 then (2, 1) else 0) + (if b2 then (4, -2) else 0)

private theorem skewExampleInt_decide :
    ∀ a0 a1 a2 b0 b1 b2 : Bool,
      let u := skewExampleIntSum a0 a1 a2
      let w := skewExampleIntSum b0 b1 b2
      u.1 * w.2 = u.2 * w.1 → (u = (0, 0) ↔ w = (0, 0)) →
        a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  decide

private lemma sum_skewExample_eq (M : Finset (Fin 3)) :
    (∑ k ∈ M, (![(1, 1), (2, 1), (4, -2)] : Fin 3 → ℝ × ℝ) k) =
      (((skewExampleIntSum (decide (0 ∈ M)) (decide (1 ∈ M)) (decide (2 ∈ M))).1 : ℝ),
        ((skewExampleIntSum (decide (0 ∈ M)) (decide (1 ∈ M)) (decide (2 ∈ M))).2 : ℝ)) := by
  rw [show M = Finset.univ.filter (· ∈ M) by ext; simp, Finset.sum_filter, Fin.sum_univ_three]
  by_cases h0 : 0 ∈ M <;> by_cases h1 : 1 ∈ M <;> by_cases h2 : 2 ∈ M <;>
    · ext <;> simp [h0, h1, h2, skewExampleIntSum] <;> norm_num

/-- **Source erratum counterexample (`lem:baxters_lemma`, lines 855–861)**:
for `n = 3` and the skew vectors `z = ![(1, 1), (2, 1), (4, -2)]`, the unique cyclic shift
staying in `H(∑ i, z i)` is `r = 0` (the identity), so zero full-support 1-cycles `π ∈ Cyc(3)`
satisfy the condition (`oneCycleHalfSpaceCount z = 0 ≠ 1`). -/
theorem baxter_lemma_oneCycle_counterexample :
    let z : Fin 3 → ℝ × ℝ := ![(1, 1), (2, 1), (4, -2)]
    IsSkewVecs z ∧
      oneCycleHalfSpaceCount z = 0 ∧
      oneCycleHalfSpaceCount z ≠ 1 ∧
      (∀ k ∈ Finset.Icc 1 3, cyclicShiftPartialSum z 0 k ∈ leftHalfSpace (∑ i, z i)) ∧
      (∀ r : Fin 3,
        (∀ k ∈ Finset.Icc 1 3, cyclicShiftPartialSum z r k ∈ leftHalfSpace (∑ i, z i)) →
          r = 0) := by
  intro z
  have hz_skew : IsSkewVecs z := by
    intro M M' c hc hEq
    set u := skewExampleIntSum (decide (0 ∈ M)) (decide (1 ∈ M)) (decide (2 ∈ M))
    set w := skewExampleIntSum (decide (0 ∈ M')) (decide (1 ∈ M')) (decide (2 ∈ M'))
    have hM := sum_skewExample_eq M
    have hM' := sum_skewExample_eq M'
    dsimp only [z] at hEq
    rw [hM, hM'] at hEq
    have h1 : (u.1 : ℝ) = c * (w.1 : ℝ) := congrArg Prod.fst hEq
    have h2 : (u.2 : ℝ) = c * (w.2 : ℝ) := congrArg Prod.snd hEq
    have hmul : u.1 * w.2 = u.2 * w.1 := by
      exact_mod_cast show (u.1 : ℝ) * (w.2 : ℝ) = (u.2 : ℝ) * (w.1 : ℝ) by rw [h1, h2]; ring
    have hzero : u = (0, 0) ↔ w = (0, 0) := by
      constructor <;> intro h0
      · have hu1 : (u.1 : ℝ) = 0 := by simp [h0]
        have hu2 : (u.2 : ℝ) = 0 := by simp [h0]
        rw [hu1] at h1; rw [hu2] at h2
        exact Prod.ext (by exact_mod_cast (mul_eq_zero.mp h1.symm).resolve_left hc)
          (by exact_mod_cast (mul_eq_zero.mp h2.symm).resolve_left hc)
      · have hw1 : (w.1 : ℝ) = 0 := by simp [h0]
        have hw2 : (w.2 : ℝ) = 0 := by simp [h0]
        rw [hw1, mul_zero] at h1; rw [hw2, mul_zero] at h2
        exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
    obtain ⟨hb0, hb1, hb2⟩ := skewExampleInt_decide _ _ _ _ _ _ hmul hzero
    ext k; fin_cases k
    · exact decide_eq_decide.mp hb0
    · exact decide_eq_decide.mp hb1
    · exact decide_eq_decide.mp hb2
  have hS : (∑ i : Fin 3, z i) = (7, 0) := by
    rw [Fin.sum_univ_three]; ext <;> simp [z] <;> norm_num
  have hhalf (w : ℝ × ℝ) : w ∈ leftHalfSpace (∑ i, z i) ↔ 0 ≤ w.2 := by
    rw [mem_leftHalfSpace_iff, hS, crossProd2D_def]; norm_num
  have hzero_good : ∀ k ∈ Finset.Icc 1 3,
      cyclicShiftPartialSum z 0 k ∈ leftHalfSpace (∑ i, z i) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk3⟩
    rw [hhalf]
    interval_cases k <;> simp only [cyclicShiftPartialSum, add_zero]
    · have : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 1) = {0} := by decide
      rw [this, Finset.sum_singleton]; simp [z]
    · have : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2) = {0, 1} := by decide
      rw [this, Finset.sum_pair (by decide)]; simp [z]
    · have : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 3) = Finset.univ := by decide
      rw [this, Fin.sum_univ_three]; simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Prod.snd_add]; norm_num
  have hno_cycle : oneCycleHalfSpaceCount z = 0 := by
    rw [oneCycleHalfSpaceCount_eq_zero_iff]
    intro π _ hsupp hgood
    have hcases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
    have hπ0 : π 0 ≠ 0 := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ 0)
    rcases hcases (π 0) with h0 | h0 | h0
    · exact hπ0 h0
    · have hπ2 : π 2 ≠ 2 := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ 2)
      have hπ1 : π 1 = 2 := by
        rcases hcases (π 1) with h1 | h1 | h1
        · rcases hcases (π 2) with h2 | h2 | h2
          · exact ((by decide : (2 : Fin 3) ≠ 1) (π.injective (h2.trans h1.symm))).elim
          · exact ((by decide : (2 : Fin 3) ≠ 0) (π.injective (h2.trans h0.symm))).elim
          · exact (hπ2 h2).elim
        · exact ((by decide : (1 : Fin 3) ≠ 0) (π.injective (h1.trans h0.symm))).elim
        · exact h1
      have h2 := (hhalf _).mp (hgood 2 (by decide))
      have hf2 : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2) = {0, 1} := by decide
      rw [hf2, Finset.sum_pair (by decide), h0, hπ1] at h2
      simp only [z, Matrix.cons_val_one, Matrix.cons_val, Prod.snd_add] at h2
      norm_num at h2
    · have h1 := (hhalf _).mp (hgood 1 (by decide))
      have hf1 : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 1) = {0} := by decide
      rw [hf1, Finset.sum_singleton, h0] at h1
      simp only [z, Matrix.cons_val] at h1
      norm_num at h1
  refine ⟨hz_skew, hno_cycle, by rw [hno_cycle]; decide, hzero_good, ?_⟩
  intro r hr
  obtain ⟨_, _, hr₀_uniq⟩ := baxter_lemma_cyclicShift_closed (by decide : 1 ≤ 3) hz_skew
  exact (hr₀_uniq r hr).trans (hr₀_uniq 0 hzero_good).symm

/-- Non-vacuity witness with a nonzero unique shift (`r = 2`): rotating the `Fin 3` counterexample
by `+1` yields the skew family `![(2, 1), (4, -2), (1, 1)]` whose unique valid cyclic shift is
`r = 2 ≠ 0`. -/
theorem baxter_lemma_cyclicShift_nontrivial_witness :
    let z' : Fin 3 → ℝ × ℝ := ![(2, 1), (4, -2), (1, 1)]
    IsSkewVecs z' ∧ (2 : Fin 3) ≠ 0 ∧
      (∀ k ∈ Finset.Icc 1 3, cyclicShiftPartialSum z' 2 k ∈ leftHalfSpace (∑ i, z' i)) ∧
      (∀ k ∈ Finset.Icc 1 2, cyclicShiftPartialSum z' 2 k ∈ leftHalfSpaceOpen (∑ i, z' i)) ∧
      (∀ r : Fin 3,
        (∀ k ∈ Finset.Icc 1 3, cyclicShiftPartialSum z' r k ∈ leftHalfSpace (∑ i, z' i)) →
          r = 2) := by
  intro z'
  let z : Fin 3 → ℝ × ℝ := ![(1, 1), (2, 1), (4, -2)]
  let e : Fin 3 ≃ Fin 3 :=
    ⟨fun i ↦ i + 1, fun i ↦ i + 2, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  have hze : z' = z ∘ e := by ext i <;> fin_cases i <;> rfl
  obtain ⟨hz_skew, _, _, hzero_good, hzero_uniq⟩ := baxter_lemma_oneCycle_counterexample
  have hz'_skew : IsSkewVecs z' := by
    rw [hze]
    intro M M' c hc hEq
    have hmap (S : Finset (Fin 3)) :
        (∑ k ∈ S, (z ∘ e) k) = ∑ j ∈ S.map e.toEmbedding, z j := by
      rw [Finset.sum_map]; rfl
    rw [hmap M, hmap M'] at hEq
    exact Finset.map_injective e.toEmbedding (hz_skew _ _ c hc hEq)
  have hS : (∑ i : Fin 3, z' i) = ∑ i : Fin 3, z i := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    ext <;> simp [z', z] <;> ring
  have hshift (r : Fin 3) (k : ℕ) :
      cyclicShiftPartialSum z' r k = cyclicShiftPartialSum z (r + 1) k := by
    simp only [cyclicShiftPartialSum, hze, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg z ?_
    fin_cases i <;> fin_cases r <;> decide
  have hgood2 : ∀ k ∈ Finset.Icc 1 3,
      cyclicShiftPartialSum z' 2 k ∈ leftHalfSpace (∑ i, z' i) := by
    intro k hk; rw [hshift, hS]; exact hzero_good k hk
  refine ⟨hz'_skew, by decide, hgood2, (baxter_lemma_cyclicShift_open_iff hz'_skew 2).mp hgood2,
    fun r hr ↦ ?_⟩
  have h0 : r + 1 = 0 := hzero_uniq (r + 1) fun k hk ↦ by
    rw [← hshift, ← hS]; exact hr k hk
  fin_cases r
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · rfl

end BaxtersLemma

/-! ### 4. Baxter's corollary (`lem:baxter_corollary`) -/

section BaxterCorollary

/-- The bridge `f̊(t) = f(t) - t * f(1)` induced by a function `f : ℝ → ℝ`. -/
noncomputable def bridgeFn (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - t * f 1

theorem bridgeFn_def (f : ℝ → ℝ) (t : ℝ) : bridgeFn f t = f t - t * f 1 := rfl

@[simp]
theorem bridgeFn_zero (f : ℝ → ℝ) : bridgeFn f 0 = f 0 := by simp [bridgeFn]

@[simp]
theorem bridgeFn_one (f : ℝ → ℝ) : bridgeFn f 1 = 0 := by simp [bridgeFn]

@[simp]
theorem crossProd2D_one_bridge (f : ℝ → ℝ) (t : ℝ) :
    crossProd2D (1, f 1) (t, f t) = bridgeFn f t := by
  simp [crossProd2D, bridgeFn]; ring

theorem mem_leftHalfSpace_bridge_iff (f : ℝ → ℝ) (t : ℝ) :
    (t, f t) ∈ leftHalfSpace (1, f 1) ↔ 0 ≤ bridgeFn f t := by simp

theorem mem_leftHalfSpaceOpen_bridge_iff (f : ℝ → ℝ) (t : ℝ) :
    (t, f t) ∈ leftHalfSpaceOpen (1, f 1) ↔ 0 < bridgeFn f t := by simp

/-- **Baxter's corollary (`lem:baxter_corollary`, repaired open-half-space form)**:
positivity of the bridge `f̊(t_k) > 0` for `1 ≤ k ≤ n` is equivalent to `(t_k, f(t_k))` lying
in the open left half-space `H^∘((1, f(1)))` for `1 ≤ k ≤ n`. -/
theorem baxter_corollary_open (f : ℝ → ℝ) (n : ℕ) (t : ℕ → ℝ) :
    (∀ k ∈ Finset.Icc 1 n, 0 < bridgeFn f (t k)) ↔
      (∀ k ∈ Finset.Icc 1 n, (t k, f (t k)) ∈ leftHalfSpaceOpen (1, f 1)) :=
  forall₂_congr fun k _ ↦ (mem_leftHalfSpaceOpen_bridge_iff f (t k)).symm

/-- **Baxter's corollary (`lem:baxter_corollary`, repaired closed-half-space form)**:
nonnegativity `f̊(t_k) ≥ 0` for `1 ≤ k ≤ n + 1` is equivalent to `(t_k, f(t_k))` lying in the
closed left half-space `H((1, f(1)))` for `1 ≤ k ≤ n + 1`. -/
theorem baxter_corollary_closed (f : ℝ → ℝ) (n : ℕ) (t : ℕ → ℝ) :
    (∀ k ∈ Finset.Icc 1 (n + 1), 0 ≤ bridgeFn f (t k)) ↔
      (∀ k ∈ Finset.Icc 1 (n + 1), (t k, f (t k)) ∈ leftHalfSpace (1, f 1)) :=
  forall₂_congr fun k _ ↦ (mem_leftHalfSpace_bridge_iff f (t k)).symm

/-- Closed-half-space version of `lem:baxter_corollary` matching the paper's index ranges when
`t (n + 1) = 1`: nonnegativity `f̊(t_k) ≥ 0` for `1 ≤ k ≤ n` is equivalent to `(t_k, f(t_k))`
lying in `H((1, f(1)))` for `1 ≤ k ≤ n + 1`. -/
theorem baxter_corollary_closed_of_end (f : ℝ → ℝ) (n : ℕ) (t : ℕ → ℝ) (ht1 : t (n + 1) = 1) :
    (∀ k ∈ Finset.Icc 1 n, 0 ≤ bridgeFn f (t k)) ↔
      (∀ k ∈ Finset.Icc 1 (n + 1), (t k, f (t k)) ∈ leftHalfSpace (1, f 1)) := by
  constructor
  · intro h k hk
    rw [mem_leftHalfSpace_bridge_iff]
    rw [Finset.mem_Icc] at hk
    rcases Nat.lt_or_eq_of_le hk.2 with hkn | rfl
    · exact h k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    · simp [ht1]
  · intro h k hk
    rw [Finset.mem_Icc] at hk
    exact (mem_leftHalfSpace_bridge_iff f (t k)).mp (h k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩))

/-- The endpoint `(1, f(1))` never lies in the open left half-space `H^∘((1, f(1)))`. -/
theorem not_endpoint_mem_leftHalfSpaceOpen (f : ℝ → ℝ) :
    (1, f 1) ∉ leftHalfSpaceOpen (1, f 1) :=
  not_self_mem_leftHalfSpaceOpen (1, f 1)

/-- For `t 0 = 0`, `f 0 = 0`, and `1 ≤ n`, the unshifted partial sums (`r = 0`) of the increments
`z i = (t (i + 1) - t i, f (t (i + 1)) - f (t i))` equal `(t k, f (t k))` for `k ≤ n`. -/
theorem cyclicShiftPartialSum_increments_zero (f : ℝ → ℝ) (t : ℕ → ℝ) (hf0 : f 0 = 0)
    (ht0 : t 0 = 0) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    cyclicShiftPartialSum
      (fun i : Fin n ↦ (t (i.1 + 1) - t i.1, f (t (i.1 + 1)) - f (t i.1))) ⟨0, hn⟩ k =
      (t k, f (t k)) := by
  induction k with
  | zero => ext <;> simp [ht0, hf0]
  | succ m ih =>
    have hm : m < n := hk
    have hins : (Finset.univ.filter fun i : Fin n ↦ i.1 < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < m) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter fun i : Fin n ↦ i.1 < m := by simp
    simp only [cyclicShiftPartialSum, hins, Finset.sum_insert hnot]
    have ih' := ih (Nat.le_of_succ_le hk)
    simp only [cyclicShiftPartialSum] at ih'
    have hadd : ∀ i : Fin n, i + ⟨0, hn⟩ = i := fun i ↦ Fin.ext (by
      rw [Fin.val_add_eq_of_add_lt i.isLt]; exact Nat.add_zero i.1)
    simp_rw [hadd] at ih' ⊢
    rw [ih']
    ext <;> dsimp <;> ring

/-- **Source erratum counterexample (`lem:baxter_corollary`, lines 866–869)**:
for `f := fun _ ↦ (0 : ℝ)`, `n = 1`, and `t = ![0, 1 / 2, 1]`, we have `f 0 = 0`,
`0 = t 0 < t 1 < t 2 = 1`, and `(t k, f (t k)) ∈ leftHalfSpace (1, f 1)` for all `k ∈ Icc 1 2`,
yet `bridgeFn f (t 1) = 0` is not strictly positive. -/
theorem baxter_corollary_closed_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let t : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 / 2 else 1
    f 0 = 0 ∧ t 0 = 0 ∧ t 2 = 1 ∧ t 0 < t 1 ∧ t 1 < t 2 ∧
      (∀ k ∈ Finset.Icc 1 2, (t k, f (t k)) ∈ leftHalfSpace (1, f 1)) ∧
      bridgeFn f (t 1) = 0 ∧
      ¬ (∀ k ∈ Finset.Icc 1 1, 0 < bridgeFn f (t k)) := by
  intro f t
  refine ⟨rfl, rfl, rfl, by norm_num [t], by norm_num [t], ?_, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    interval_cases k <;> simp [f, t, crossProd2D]
  · simp [bridgeFn, f, t]
  · intro h
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    simp [bridgeFn, f, t] at h1

end BaxterCorollary

end Papers.arxiv_2406_09886
