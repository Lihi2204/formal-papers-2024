module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khalid Imam Rahmani, "Rahmani
   Sort: A Novel Variant of Insertion Sort Algorithm with O(nlogn) Complexity",
   arXiv:2402.19107, https://arxiv.org/abs/2402.19107. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19107.Complexity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical `INSERTION-SORT` Complexity Analysis for `arXiv:2402.19107`

This module formalizes the Section 4.2 Table 2 (`paper.md:284-328`) time-complexity analysis of
classical `INSERTION-SORT`, proves the exact best-case `Θ(n)` and worst-case `Θ(n²)` bounds
(confirming Table 1 `paper.md:110` and the author's own remark at `paper.md:308` that Eq. 1's
`O(n²)` best-case expression is incorrect), and proves the exact key-comparison separation
between classical `INSERTION-SORT` and `RAHMANI-SORT` on reverse-sorted inputs.

## Main results

* `insertionSortByTime_invariants`: universal Table 2 step-count identities and quadratic upper
  bounds for all inputs.
* `insertionSort_totalCost_costIsBigO_sq`: classical `INSERTION-SORT` runs in `O(n²)` time on
  all inputs (`Cslib.CostIsBigO`).
* `insertionSortByTime_of_pairwise_le`, `insertionSort_bestCase_isTheta_linear`, and
  `not_isTheta_sq_insertionSort_bestCase`: exact Table 2 best-case counts, `Θ(n)` complexity,
  and disproof of quadratic best-case growth (`paper.md:299-308`).
* `insertionSortByTime_of_pairwise_gt` and `insertionSort_worstCase_isTheta_sq`: exact Table 2
  worst-case counts on strictly decreasing inputs and `Θ(n²)` complexity (Section 4.2.2,
  `paper.md:310-321`).
* `comparison_separation_revInput`: `n(n-1)/2` vs `2(n-1)` key-comparison separation between
  classical `INSERTION-SORT` and `RAHMANI-SORT` on `revInput n`.
-/

public section

namespace Papers.arxiv_2402_19107

open Cslib.Algorithms.Lean Filter Asymptotics

private theorem nat_tri_step_ins (m : ℕ) : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
  cases m with
  | zero => simp
  | succ k =>
    have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-! ### Universal Table 2 Step-Count Invariants and Upper Bounds -/

private theorem insertionWhileLoop_time_invariants {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (v : α) (a : List α) :
    ∀ (i : ℕ) (hi : i < a.length),
      let t := (insertionWhileLoop key v a i hi).time
      t.forTest = 0 ∧ t.loadKey = 0 ∧ t.initIdx = 0 ∧ t.placeKey = 0 ∧
        t.shiftDec = t.shiftWrite ∧ t.whileTest = t.shiftWrite + 1 ∧
        t.shiftWrite ≤ i ∧ t.keyComparisons ≤ t.shiftWrite + 1
  | 0, h0 => by
    simp [insertionWhileLoop_zero]
  | m + 1, hm => by
    by_cases hlt : key v < key a[m]
    · rw [insertionWhileLoop_succ_of_lt key v a hm hlt]
      have ih := insertionWhileLoop_time_invariants key v (a.set (m + 1) a[m]) m
        (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)
      simp only [TimeM.time_bind, TimeM.time_tick, InsertionStepCounts.add_forTest,
        InsertionStepCounts.add_loadKey, InsertionStepCounts.add_initIdx,
        InsertionStepCounts.add_whileTest, InsertionStepCounts.add_shiftWrite,
        InsertionStepCounts.add_shiftDec, InsertionStepCounts.add_placeKey,
        InsertionStepCounts.add_keyComparisons, InsertionStepCounts.oneWhileCmp_forTest,
        InsertionStepCounts.oneWhileCmp_loadKey, InsertionStepCounts.oneWhileCmp_initIdx,
        InsertionStepCounts.oneWhileCmp_whileTest, InsertionStepCounts.oneWhileCmp_shiftWrite,
        InsertionStepCounts.oneWhileCmp_shiftDec, InsertionStepCounts.oneWhileCmp_placeKey,
        InsertionStepCounts.oneWhileCmp_keyComparisons, InsertionStepCounts.oneShiftWrite_forTest,
        InsertionStepCounts.oneShiftWrite_loadKey, InsertionStepCounts.oneShiftWrite_initIdx,
        InsertionStepCounts.oneShiftWrite_whileTest, InsertionStepCounts.oneShiftWrite_shiftWrite,
        InsertionStepCounts.oneShiftWrite_shiftDec, InsertionStepCounts.oneShiftWrite_placeKey,
        InsertionStepCounts.oneShiftWrite_keyComparisons, InsertionStepCounts.oneShiftDec_forTest,
        InsertionStepCounts.oneShiftDec_loadKey, InsertionStepCounts.oneShiftDec_initIdx,
        InsertionStepCounts.oneShiftDec_whileTest, InsertionStepCounts.oneShiftDec_shiftWrite,
        InsertionStepCounts.oneShiftDec_shiftDec, InsertionStepCounts.oneShiftDec_placeKey,
        InsertionStepCounts.oneShiftDec_keyComparisons]
      omega
    · rw [insertionWhileLoop_succ_of_ge key v a hm hlt]
      simp

private theorem insertionLoopBy_invariants {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (a : List α) :
    ∀ (j₀ : ℕ) (_h1 : 1 ≤ j₀) (_hle : j₀ ≤ a.length),
      let t := (insertionLoopBy key a j₀).time
      let d := a.length - j₀
      t.forTest = d + 1 ∧
        t.loadKey = d ∧
        t.initIdx = d ∧
        t.placeKey = d ∧
        t.shiftDec = t.shiftWrite ∧
        t.whileTest = t.shiftWrite + d ∧
        t.shiftWrite ≤ a.length * (a.length - 1) / 2 - j₀ * (j₀ - 1) / 2 ∧
        t.keyComparisons ≤ t.shiftWrite + d := by
  intro j₀ h1 hle
  suffices h : ∀ d, a.length - j₀ = d →
      let t := (insertionLoopBy key a j₀).time
      t.forTest = d + 1 ∧ t.loadKey = d ∧ t.initIdx = d ∧ t.placeKey = d ∧
        t.shiftDec = t.shiftWrite ∧ t.whileTest = t.shiftWrite + d ∧
        t.shiftWrite ≤ a.length * (a.length - 1) / 2 - j₀ * (j₀ - 1) / 2 ∧
        t.keyComparisons ≤ t.shiftWrite + d from h _ rfl
  intro d
  induction d generalizing a j₀ with
  | zero =>
    intro hd
    rw [insertionLoopBy_of_ge key a (by omega)]
    simp
  | succ d ih =>
    intro hd
    have hj : j₀ < a.length := by omega
    rw [insertionLoopBy_of_lt key a hj]
    have hlen' : (insertionStepBy key a j₀ hj).ret.length = a.length :=
      insertionStepBy_ret_length key a j₀ hj
    have hw := insertionWhileLoop_time_invariants key a[j₀] a j₀ hj
    have hrec := ih (insertionStepBy key a j₀ hj).ret (j₀ := j₀ + 1) (by omega)
      (by omega) (by omega)
    rw [hlen', Nat.add_sub_cancel] at hrec
    have hstime :
        let s := (insertionStepBy key a j₀ hj).time
        s.forTest = 1 ∧ s.loadKey = 1 ∧ s.initIdx = 1 ∧ s.placeKey = 1 ∧
          s.shiftDec = s.shiftWrite ∧ s.whileTest = s.shiftWrite + 1 ∧
          s.shiftWrite ≤ j₀ ∧ s.keyComparisons ≤ s.shiftWrite + 1 := by
      rw [insertionStepBy_eq]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      simp only [InsertionStepCounts.add_forTest, InsertionStepCounts.add_loadKey,
        InsertionStepCounts.add_initIdx, InsertionStepCounts.add_whileTest,
        InsertionStepCounts.add_shiftWrite, InsertionStepCounts.add_shiftDec,
        InsertionStepCounts.add_placeKey, InsertionStepCounts.add_keyComparisons,
        InsertionStepCounts.zero_forTest, InsertionStepCounts.zero_loadKey,
        InsertionStepCounts.zero_initIdx, InsertionStepCounts.zero_whileTest,
        InsertionStepCounts.zero_shiftWrite, InsertionStepCounts.zero_shiftDec,
        InsertionStepCounts.zero_placeKey, InsertionStepCounts.zero_keyComparisons,
        InsertionStepCounts.oneForTest_forTest, InsertionStepCounts.oneForTest_loadKey,
        InsertionStepCounts.oneForTest_initIdx, InsertionStepCounts.oneForTest_whileTest,
        InsertionStepCounts.oneForTest_shiftWrite, InsertionStepCounts.oneForTest_shiftDec,
        InsertionStepCounts.oneForTest_placeKey, InsertionStepCounts.oneForTest_keyComparisons,
        InsertionStepCounts.oneLoadKey_forTest, InsertionStepCounts.oneLoadKey_loadKey,
        InsertionStepCounts.oneLoadKey_initIdx, InsertionStepCounts.oneLoadKey_whileTest,
        InsertionStepCounts.oneLoadKey_shiftWrite, InsertionStepCounts.oneLoadKey_shiftDec,
        InsertionStepCounts.oneLoadKey_placeKey, InsertionStepCounts.oneLoadKey_keyComparisons,
        InsertionStepCounts.oneInitIdx_forTest, InsertionStepCounts.oneInitIdx_loadKey,
        InsertionStepCounts.oneInitIdx_initIdx, InsertionStepCounts.oneInitIdx_whileTest,
        InsertionStepCounts.oneInitIdx_shiftWrite, InsertionStepCounts.oneInitIdx_shiftDec,
        InsertionStepCounts.oneInitIdx_placeKey, InsertionStepCounts.oneInitIdx_keyComparisons,
        InsertionStepCounts.onePlaceKey_forTest, InsertionStepCounts.onePlaceKey_loadKey,
        InsertionStepCounts.onePlaceKey_initIdx, InsertionStepCounts.onePlaceKey_whileTest,
        InsertionStepCounts.onePlaceKey_shiftWrite, InsertionStepCounts.onePlaceKey_shiftDec,
        InsertionStepCounts.onePlaceKey_placeKey, InsertionStepCounts.onePlaceKey_keyComparisons]
      omega
    have htri1 : j₀ * (j₀ - 1) / 2 + j₀ = (j₀ + 1) * j₀ / 2 := nat_tri_step_ins j₀
    have htri2 : (j₀ + 1) * j₀ / 2 ≤ a.length * (a.length - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    simp only [TimeM.time_bind, TimeM.time_tick, InsertionStepCounts.add_forTest,
      InsertionStepCounts.add_loadKey, InsertionStepCounts.add_initIdx,
      InsertionStepCounts.add_whileTest, InsertionStepCounts.add_shiftWrite,
      InsertionStepCounts.add_shiftDec, InsertionStepCounts.add_placeKey,
      InsertionStepCounts.add_keyComparisons]
    omega

/-- Universal Table 2 step-count identities and quadratic upper bounds for classical
`INSERTION-SORT` on every list of length `n ≥ 1`. -/
theorem insertionSortByTime_invariants {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {a : List α} (hn : 1 ≤ a.length) :
    let t := (insertionSortByTime key a).time
    let n := a.length
    t.forTest = n ∧
      t.loadKey = n - 1 ∧
      t.initIdx = n - 1 ∧
      t.placeKey = n - 1 ∧
      t.shiftDec = t.shiftWrite ∧
      t.whileTest = t.shiftWrite + (n - 1) ∧
      t.shiftWrite ≤ n * (n - 1) / 2 ∧
      t.keyComparisons ≤ t.shiftWrite + (n - 1) := by
  rw [insertionSortByTime_eq_loop]
  have h := insertionLoopBy_invariants key a 1 (le_refl 1) hn
  simpa [Nat.sub_add_cancel hn] using h

/-- Pointwise quadratic upper bound on total sequential RAM cost of classical `INSERTION-SORT`. -/
theorem insertionSortByTime_totalCost_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (w : InsertionWeights) (a : List α) :
    (insertionSortByTime key a).time.totalCost w ≤
      w.c1 + (w.c1 + w.c2 + w.c3 + 2 * w.c4 + w.c5 + w.c6 + w.c7) * (a.length * a.length) := by
  by_cases h0 : a.length = 0
  · rw [insertionSortByTime_eq_loop, insertionLoopBy_of_ge key a (by omega)]
    simp [InsertionStepCounts.totalCost_eq]
  · have h := insertionSortByTime_invariants key (a := a) (by omega)
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _⟩
    set n := a.length
    rw [InsertionStepCounts.totalCost_eq]
    have hn_sq : n ≤ n * n := Nat.le_mul_self n
    have hsw : (insertionSortByTime key a).time.shiftWrite ≤ n * n :=
      le_trans h7 (le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
    have hm1 : w.c1 * (insertionSortByTime key a).time.forTest ≤ w.c1 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm2 : w.c2 * (insertionSortByTime key a).time.loadKey ≤ w.c2 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm3 : w.c3 * (insertionSortByTime key a).time.initIdx ≤ w.c3 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm4 : w.c4 * (insertionSortByTime key a).time.whileTest ≤ (2 * w.c4) * (n * n) := by
      have hle : (insertionSortByTime key a).time.whileTest ≤ 2 * (n * n) := by omega
      have := Nat.mul_le_mul_left w.c4 hle
      linarith
    have hm5 : w.c5 * (insertionSortByTime key a).time.shiftWrite ≤ w.c5 * (n * n) :=
      Nat.mul_le_mul_left _ hsw
    have hm6 : w.c6 * (insertionSortByTime key a).time.shiftDec ≤ w.c6 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm7 : w.c7 * (insertionSortByTime key a).time.placeKey ≤ w.c7 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hCmul :
        (w.c1 + w.c2 + w.c3 + 2 * w.c4 + w.c5 + w.c6 + w.c7) * (n * n) =
        w.c1 * (n * n) + w.c2 * (n * n) + w.c3 * (n * n) + 2 * w.c4 * (n * n) +
          w.c5 * (n * n) + w.c6 * (n * n) + w.c7 * (n * n) := by
      ring
    linarith [hCmul, hm1, hm2, hm3, hm4, hm5, hm6, hm7]

/-- Classical `INSERTION-SORT` runs in `O(n²)` total sequential RAM time on all inputs
(Section 4.2, Table 1 `paper.md:110`). -/
theorem insertionSort_totalCost_costIsBigO_sq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (w : InsertionWeights) :
    Cslib.CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ 2) List.length
      (fun a : List α ↦ (insertionSortByTime key a).time.totalCost w) := by
  set C := w.c1 + w.c2 + w.c3 + 2 * w.c4 + w.c5 + w.c6 + w.c7
  refine Cslib.CostIsBigO.of_le_nat (F := fun n ↦ w.c1 + C * (n * n)) ?_ ?_
    (fun a ↦ insertionSortByTime_totalCost_le key w a)
  · intro m n hmn
    exact Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.mul_le_mul hmn hmn)) w.c1
  · refine IsBigO.of_bound ((w.c1 : ℝ) + (C : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith

/-! ### Exact Best-Case Analysis (`Θ(n)`, Section 4.2.1) -/

private theorem insertionLoopBy_of_pairwise_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (a : List α) (hsort : a.Pairwise (fun u v ↦ key u ≤ key v)) :
    ∀ (j₀ : ℕ) (_h1 : 1 ≤ j₀) (_hle : j₀ ≤ a.length),
      (insertionLoopBy key a j₀).time =
        { forTest := a.length - j₀ + 1
          loadKey := a.length - j₀
          initIdx := a.length - j₀
          whileTest := a.length - j₀
          placeKey := a.length - j₀
          keyComparisons := a.length - j₀ } := by
  intro j₀ h1 hle
  suffices h : ∀ d, a.length - j₀ = d →
      (insertionLoopBy key a j₀).time =
        { forTest := d + 1, loadKey := d, initIdx := d, whileTest := d,
          placeKey := d, keyComparisons := d } from h _ rfl
  intro d
  induction d generalizing j₀ with
  | zero =>
    intro hd
    rw [insertionLoopBy_of_ge key a (by omega)]
    ext <;> simp
  | succ d ih =>
    intro hd
    have hj : j₀ < a.length := by omega
    have hge : ¬ key a[j₀] < key a[j₀ - 1] := by
      have hpw := List.pairwise_iff_getElem.mp hsort
      exact not_lt_of_ge (hpw (j₀ - 1) j₀ (by omega) hj (by omega))
    have hwhile : insertionWhileLoop key a[j₀] a j₀ hj =
        (do TimeM.tick .oneWhileCmp; pure (a, j₀)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j₀ ≠ 0 by omega)
      exact insertionWhileLoop_succ_of_ge key a[m + 1] a hj hge
    rw [insertionLoopBy_of_lt key a hj]
    have hret : (insertionStepBy key a j₀ hj).ret = a := by
      rw [insertionStepBy_eq, hwhile]
      simp [List.set_getElem_self]
    have htime : (insertionStepBy key a j₀ hj).time =
        { forTest := 1, loadKey := 1, initIdx := 1, whileTest := 1,
          placeKey := 1, keyComparisons := 1 } := by
      rw [insertionStepBy_eq, hwhile]
      ext <;> simp
    simp only [TimeM.time_bind, TimeM.time_tick, hret, htime]
    rw [ih (j₀ + 1) (by omega) (by omega) (by omega)]
    ext <;> simp <;> omega

/-- Exact Table 2 Best-Case step counts (`paper.md:284-292`) on any non-decreasing list of
length `n ≥ 1`. -/
theorem insertionSortByTime_of_pairwise_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {a : List α} (hsort : a.Pairwise (fun u v ↦ key u ≤ key v)) (hn : 1 ≤ a.length) :
    (insertionSortByTime key a).time =
      { forTest := a.length
        loadKey := a.length - 1
        initIdx := a.length - 1
        whileTest := a.length - 1
        placeKey := a.length - 1
        keyComparisons := a.length - 1 } := by
  rw [insertionSortByTime_eq_loop, insertionLoopBy_of_pairwise_le key a hsort 1 (le_refl 1) hn]
  ext <;> simp; omega

/-- Best-case running time of classical `INSERTION-SORT` is linear `Θ(n)` (confirming
Table 1 `paper.md:110` and the author's note at `paper.md:308` that Eq. 1 is incorrect). -/
theorem insertionSort_bestCase_isTheta_linear {w : InsertionWeights} (hw : w.Positive) :
    (fun n : ℕ ↦ ((insertionSortTime (sortedInput n)).time.totalCost w : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [InsertionWeights.positive_iff] at hw
  rcases hw with ⟨hc1, _, _, _, _, _, _⟩
  have hform : ∀ n : ℕ, 1 ≤ n →
      (insertionSortTime (sortedInput n)).time.totalCost w =
        w.c1 * n + (w.c2 + w.c3 + w.c4 + w.c7) * (n - 1) := by
    intro n hn
    rw [insertionSortTime_eq_by,
      insertionSortByTime_of_pairwise_le id (sortedInput_pairwise_le n) (by simpa using hn)]
    simp only [InsertionStepCounts.totalCost_eq, sortedInput_length]
    ring
  constructor
  · refine IsBigO.of_bound ((w.c1 : ℝ) + w.c2 + w.c3 + w.c4 + w.c7) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hform n hn, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    push_cast; nlinarith
  · refine IsBigO.of_bound (1 / (w.c1 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hform n hn, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hc1R : (0 : ℝ) < (w.c1 : ℝ) := by exact_mod_cast hc1
    have hle : (w.c1 : ℝ) * (n : ℝ) ≤
        ((w.c1 * n + (w.c2 + w.c3 + w.c4 + w.c7) * (n - 1) : ℕ) : ℝ) := by
      push_cast
      linarith [show (0 : ℝ) ≤ ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n - 1 : ℕ) : ℝ) by positivity]
    calc (n : ℝ) = (1 / (w.c1 : ℝ)) * ((w.c1 : ℝ) * (n : ℝ)) := by field_simp
      _ ≤ (1 / (w.c1 : ℝ)) *
            ((w.c1 * n + (w.c2 + w.c3 + w.c4 + w.c7) * (n - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)

/-- Disproof of quadratic best-case growth for classical `INSERTION-SORT`, confirming the
author's explicit remark (`paper.md:308`) that Eq. 1's `O(n²)` best-case formula is wrong. -/
theorem not_isTheta_sq_insertionSort_bestCase {w : InsertionWeights} (hw : w.Positive) :
    ¬ (fun n : ℕ ↦ ((insertionSortTime (sortedInput n)).time.totalCost w : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  intro hsq
  have hlin := insertionSort_bestCase_isTheta_linear hw
  have hquad_le_lin : (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    hsq.symm.isBigO.trans hlin.isBigO
  rw [Asymptotics.isBigO_iff] at hquad_le_lin
  obtain ⟨C, hC⟩ := hquad_le_lin
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  set n := max N (Nat.ceil (max C 0) + 2)
  have hspec := hN n (le_max_left _ _)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hspec
  have hC_lt : C < (n : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max C 0) + 2 : ℕ) ≤ n := le_max_right _ _
    have h4 : (Nat.ceil (max C 0) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h3
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := le_trans (by omega) (le_max_right N _)
    exact_mod_cast (by omega : 0 < n)
  nlinarith

/-! ### Exact Worst-Case Analysis (`Θ(n²)`, Section 4.2.2) -/

private theorem insertionWhileLoop_of_all_gt {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (v : α) (a : List α) :
    ∀ (i : ℕ) (hi : i < a.length)
      (_hgt : ∀ (m : ℕ) (hm : m < i), key v < key (a[m]'(by omega))),
      (insertionWhileLoop key v a i hi).ret = ((shiftLoop a 0 i hi).ret, 0) ∧
        (insertionWhileLoop key v a i hi).time =
          { whileTest := i + 1, shiftWrite := i, shiftDec := i, keyComparisons := i }
  | 0, h0, _ => by
    refine ⟨by simp [insertionWhileLoop_zero, shiftLoop_zero], ?_⟩
    ext <;> simp [insertionWhileLoop_zero]
  | m + 1, hm, hgt => by
    have hlt : key v < key a[m] := hgt m (Nat.lt_succ_self m)
    rw [insertionWhileLoop_succ_of_lt key v a hm hlt]
    have ih := insertionWhileLoop_of_all_gt key v (a.set (m + 1) a[m]) m
      (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)
      (fun t ht ↦ by rw [List.getElem_set_ne (by omega)]; exact hgt t (by omega))
    refine ⟨?_, ?_⟩
    · rw [shiftLoop_succ_of_lt a hm (Nat.succ_pos m)]
      simpa [TimeM.ret_bind] using ih.1
    · simp only [TimeM.time_bind, TimeM.time_tick, ih.2]
      ext <;> simp <;> omega

private theorem insertionLoopBy_of_pairwise_gt {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (a : List α) {j₀ : ℕ} (h1 : 1 ≤ j₀) (hle : j₀ ≤ a.length)
    (hpref : (a.take j₀).Pairwise (fun u v ↦ key u ≤ key v))
    (hsuff : (a.drop j₀).Pairwise (fun u v ↦ key v < key u))
    (hdom : ∀ (m : ℕ), j₀ ≤ m → (hml : m < a.length) →
      key (a[m]'hml) < key (a[0]'(by omega))) :
    let n := a.length
    (insertionLoopBy key a j₀).time =
      { forTest := n - j₀ + 1
        loadKey := n - j₀
        initIdx := n - j₀
        whileTest := n * (n - 1) / 2 - j₀ * (j₀ - 1) / 2 + (n - j₀)
        shiftWrite := n * (n - 1) / 2 - j₀ * (j₀ - 1) / 2
        shiftDec := n * (n - 1) / 2 - j₀ * (j₀ - 1) / 2
        placeKey := n - j₀
        keyComparisons := n * (n - 1) / 2 - j₀ * (j₀ - 1) / 2 } := by
  suffices h : ∀ d, a.length - j₀ = d →
      (insertionLoopBy key a j₀).time =
        { forTest := d + 1
          loadKey := d
          initIdx := d
          whileTest := a.length * (a.length - 1) / 2 - j₀ * (j₀ - 1) / 2 + d
          shiftWrite := a.length * (a.length - 1) / 2 - j₀ * (j₀ - 1) / 2
          shiftDec := a.length * (a.length - 1) / 2 - j₀ * (j₀ - 1) / 2
          placeKey := d
          keyComparisons := a.length * (a.length - 1) / 2 - j₀ * (j₀ - 1) / 2 } from h _ rfl
  intro d
  induction d generalizing a j₀ with
  | zero =>
    intro hd
    have heq : j₀ = a.length := by omega
    subst heq
    rw [insertionLoopBy_of_ge key a (by omega)]
    ext <;> simp
  | succ d ih =>
    intro hd
    have hj : j₀ < a.length := by omega
    have hlt0 : key a[j₀] < key a[0] := hdom j₀ (le_refl j₀) hj
    have hall : ∀ (m : ℕ) (hm : m < j₀), key a[j₀] < key (a[m]'(by omega)) := by
      intro m hm
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
      · exact hlt0
      · have hpw := List.pairwise_iff_getElem.mp hpref 0 m (by simp; omega) (by simp; omega) hpos
        have hle' : key (a[0]'(by omega)) ≤ key (a[m]'(by omega)) := by
          simpa only [List.getElem_take] using hpw
        exact lt_of_lt_of_le hlt0 hle'
    have hw := insertionWhileLoop_of_all_gt key a[j₀] a j₀ hj hall
    rw [insertionLoopBy_of_lt key a hj]
    set a' := (insertionStepBy key a j₀ hj).ret
    have ha'_eq : a' = ((shiftLoop a 0 j₀ hj).ret).set 0 a[j₀] := by
      simp [a', insertionStepBy_eq, hw.1]
    have hlen' : a'.length = a.length := insertionStepBy_ret_length key a j₀ hj
    have hpref' : (a'.take (j₀ + 1)).Pairwise (fun u v ↦ key u ≤ key v) := by
      rw [ha'_eq]
      exact shiftInsert_pairwise_take a (Nat.zero_le j₀) hj hpref
        (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))
        (fun m _ hmj ↦ le_of_lt (hall m hmj))
    have hdrop' : a'.drop (j₀ + 1) = a.drop (j₀ + 1) := by
      rw [ha'_eq]; exact shiftInsert_drop a (Nat.zero_le j₀) hj
    have hsuff' : (a'.drop (j₀ + 1)).Pairwise (fun u v ↦ key v < key u) := by
      rw [hdrop']
      have hdrop : a.drop j₀ = a[j₀] :: a.drop (j₀ + 1) := List.drop_eq_getElem_cons hj
      rw [hdrop, List.pairwise_cons] at hsuff
      exact hsuff.2
    have hdom' : ∀ (m : ℕ) (hm : j₀ + 1 ≤ m) (hml : m < a'.length),
        key (a'[m]'hml) < key (a'[0]'(by omega)) := by
      intro m hm hml
      have ha'0 : a'[0]'(by omega) = a[j₀] := by simp [ha'_eq]
      rw [ha'0]
      have ha'm : a'[m]'hml = a[m]'(by omega) := by
        have hdrop_eq := congrArg (fun l ↦ l[m - (j₀ + 1)]?) hdrop'
        simp only [List.getElem?_drop] at hdrop_eq
        have h1' : j₀ + 1 + (m - (j₀ + 1)) = m := by omega
        rw [h1', List.getElem?_eq_getElem hml, List.getElem?_eq_getElem (by omega)] at hdrop_eq
        exact Option.some.inj hdrop_eq
      rw [ha'm]
      have hdrop : a.drop j₀ = a[j₀] :: a.drop (j₀ + 1) := List.drop_eq_getElem_cons hj
      rw [hdrop, List.pairwise_cons] at hsuff
      have hmem : a[m]'(by omega) ∈ a.drop (j₀ + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨m - (j₀ + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop]; congr 1; omega
      exact hsuff.1 _ hmem
    have hrec := ih a' (by omega) (by omega) hpref' hsuff' hdom' (by omega)
    rw [hlen', Nat.add_sub_cancel] at hrec
    have hstime : (insertionStepBy key a j₀ hj).time =
        { forTest := 1, loadKey := 1, initIdx := 1, whileTest := j₀ + 1,
          shiftWrite := j₀, shiftDec := j₀, placeKey := 1, keyComparisons := j₀ } := by
      rw [insertionStepBy_eq]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hw.2]
      ext <;> simp
    have htri1 : j₀ * (j₀ - 1) / 2 + j₀ = (j₀ + 1) * j₀ / 2 := nat_tri_step_ins j₀
    have htri2 : (j₀ + 1) * j₀ / 2 ≤ a.length * (a.length - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    simp only [TimeM.time_bind, TimeM.time_tick, hstime]
    rw [hrec]
    ext <;> simp <;> omega

/-- Exact Table 2 Worst-Case step counts (`paper.md:284-292`) on any strictly decreasing list
of length `n ≥ 1`. -/
theorem insertionSortByTime_of_pairwise_gt {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {a : List α} (hdec : a.Pairwise (fun u v ↦ key v < key u)) (hn : 1 ≤ a.length) :
    let n := a.length
    (insertionSortByTime key a).time =
      { forTest := n
        loadKey := n - 1
        initIdx := n - 1
        whileTest := n * (n + 1) / 2 - 1
        shiftWrite := n * (n - 1) / 2
        shiftDec := n * (n - 1) / 2
        placeKey := n - 1
        keyComparisons := n * (n - 1) / 2 } := by
  rw [insertionSortByTime_eq_loop]
  have hpref : (a.take 1).Pairwise (fun u v ↦ key u ≤ key v) := by
    cases a <;> simp
  have hsuff : (a.drop 1).Pairwise (fun u v ↦ key v < key u) := by
    cases a with
    | nil => simp
    | cons x xs => exact (List.pairwise_cons.mp hdec).2
  have hdom : ∀ (m : ℕ) (hm : 1 ≤ m) (hml : m < a.length),
      key (a[m]'hml) < key (a[0]'(by omega)) := fun m hm hml ↦
    (List.pairwise_iff_getElem.mp hdec) 0 m (by omega) hml (by omega)
  rw [insertionLoopBy_of_pairwise_gt key a (le_refl 1) hn hpref hsuff hdom]
  have hwt : a.length * (a.length - 1) / 2 + (a.length - 1) =
      a.length * (a.length + 1) / 2 - 1 := by
    have htri := nat_tri_step_ins a.length
    have hge : 1 ≤ a.length * (a.length + 1) / 2 := by
      have : 2 ≤ a.length * (a.length + 1) :=
        le_trans (by decide : 2 ≤ 1 * 2) (Nat.mul_le_mul hn (by omega))
      omega
    have hcomm : a.length * (a.length + 1) = (a.length + 1) * a.length := mul_comm _ _
    omega
  ext <;> simp [hwt]; omega

/-- Worst-case running time of classical `INSERTION-SORT` on `revInput n` is `Θ(n²)` whenever
the inner shifting loop has positive weight (Section 4.2.2, `paper.md:310-321`). -/
theorem insertionSort_worstCase_isTheta_sq {w : InsertionWeights}
    (hshift : 0 < w.c4 + w.c5 + w.c6) :
    (fun n : ℕ ↦ ((insertionSortTime (revInput n)).time.totalCost w : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hform : ∀ n : ℕ, 1 ≤ n →
      (insertionSortTime (revInput n)).time.totalCost w =
        w.c1 * n + (w.c2 + w.c3 + w.c4 + w.c7) * (n - 1) +
          (w.c4 + w.c5 + w.c6) * (n * (n - 1) / 2) := by
    intro n hn
    rw [insertionSortTime_eq_by,
      insertionSortByTime_of_pairwise_gt id (revInput_pairwise_gt n) (by simpa using hn)]
    have hwt : n * (n + 1) / 2 - 1 = n * (n - 1) / 2 + (n - 1) := by
      have htri := nat_tri_step_ins n
      have hge : 1 ≤ n * (n + 1) / 2 := by
        have : 2 ≤ n * (n + 1) := le_trans (by decide : 2 ≤ 1 * 2) (Nat.mul_le_mul hn (by omega))
        omega
      have hcomm : n * (n + 1) = (n + 1) * n := mul_comm _ _
      omega
    simp only [InsertionStepCounts.totalCost_eq, revInput_length, hwt]
    ring
  constructor
  · refine IsBigO.of_bound ((w.c1 : ℝ) + w.c2 + w.c3 + 2 * w.c4 + w.c5 + w.c6 + w.c7) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hform n hn, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n ≤ n * n := Nat.le_mul_self n
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr this
    have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 :=
      le_trans (by exact_mod_cast Nat.sub_le n 1) hn1
    have htri : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : n * (n - 1) / 2 ≤ n * n :=
        le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr h1
    push_cast
    have hc1 : (w.c1 : ℝ) * (n : ℝ) ≤ (w.c1 : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hn1 (by positivity)
    have hlin : ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n - 1 : ℕ) : ℝ) ≤
        ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    have hq : ((w.c4 : ℝ) + w.c5 + w.c6) * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤
        ((w.c4 : ℝ) + w.c5 + w.c6) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    linarith
  · refine IsBigO.of_bound (4 / ((w.c4 : ℝ) + w.c5 + w.c6)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hform n (by omega), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    have hW : (0 : ℝ) < (w.c4 : ℝ) + w.c5 + w.c6 := by exact_mod_cast hshift
    have htri_lb : (n : ℝ) ^ 2 ≤ 4 * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      have hnat : n * n ≤ 4 * (n * (n - 1) / 2) := by
        have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
        have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
        have h2 : n ≤ 2 * (n - 1) := by omega
        calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n h2
          _ = 2 * (n * (n - 1)) := by ring
          _ = 4 * (n * (n - 1) / 2) := by omega
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hcost_ge : ((w.c4 : ℝ) + w.c5 + w.c6) * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤
        ((w.c1 * n + (w.c2 + w.c3 + w.c4 + w.c7) * (n - 1) +
          (w.c4 + w.c5 + w.c6) * (n * (n - 1) / 2) : ℕ) : ℝ) := by
      push_cast
      linarith [show (0 : ℝ) ≤ (w.c1 : ℝ) * (n : ℝ) +
          ((w.c2 : ℝ) + w.c3 + w.c4 + w.c7) * ((n - 1 : ℕ) : ℝ) by positivity]
    calc (n : ℝ) ^ 2 ≤ 4 * ((n * (n - 1) / 2 : ℕ) : ℝ) := htri_lb
      _ = (4 / ((w.c4 : ℝ) + w.c5 + w.c6)) *
            (((w.c4 : ℝ) + w.c5 + w.c6) * ((n * (n - 1) / 2 : ℕ) : ℝ)) := by field_simp
      _ ≤ (4 / ((w.c4 : ℝ) + w.c5 + w.c6)) *
            ((w.c1 * n + (w.c2 + w.c3 + w.c4 + w.c7) * (n - 1) +
              (w.c4 + w.c5 + w.c6) * (n * (n - 1) / 2) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hcost_ge (by positivity)

/-- Key-comparison separation on `revInput n`: classical `INSERTION-SORT` makes
`n * (n - 1) / 2` key comparisons, whereas `RAHMANI-SORT` makes only `2 * (n - 1)`. -/
theorem comparison_separation_revInput {n : ℕ} (hn : 1 ≤ n) :
    (insertionSortTime (revInput n)).time.keyComparisons = n * (n - 1) / 2 ∧
      (rahmaniSortTime (revInput n)).time.keyComparisons = 2 * (n - 1) := by
  constructor
  · rw [insertionSortTime_eq_by,
      insertionSortByTime_of_pairwise_gt id (revInput_pairwise_gt n) (by simpa using hn)]
    simp
  · rw [rahmaniSortTime_eq_by,
      rahmaniSortByTime_of_pairwise_gt id (revInput_pairwise_gt n) (by simpa using hn)]
    simp

end Papers.arxiv_2402_19107

end
