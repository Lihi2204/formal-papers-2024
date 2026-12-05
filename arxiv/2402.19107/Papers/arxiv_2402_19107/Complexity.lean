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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2402_19107.Correctness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case, Best-Case, and Comparison Complexity for `arXiv:2402.19107`

This module formalizes the exact step-count invariants and asymptotic time-complexity
analysis of `RAHMANI-SORT` (Section 4.3 Table 3, Sections 4.4.1–4.4.2), establishes the
sharp `O(n log n)` comparison bound of `RAHMANI-SORT`, and formally disproves the
`O(n log n)` running-time claim in the title and Section 3.2 (`paper.md:2, 140`).

## Main results

* `rahmaniSortByTime_invariants`: universal structural identities linking all 12 lines of
  Table 3 (`paper.md:332-348`), including `checkStart = loadKey = n - 1 - contBranch`.
* `rahmaniSort_comparisons_costIsBigO_nlogn`: `RAHMANI-SORT` performs `O(n log n)` key
  comparisons on all inputs (`Cslib.CostIsBigO`).
* `rahmaniSort_totalCost_costIsBigO_sq`: `RAHMANI-SORT` runs in `O(n²)` total sequential
  RAM time on all inputs (Table 1, Section 4.4.2, `paper.md:113, 369`).
* `rahmaniSortByTime_of_pairwise_le`, `rahmaniSort_bestCase_isTheta_linear`, and
  `rahmaniSort_bestCase_optimal`: exact Table 3 Best Case counts and `Θ(n)` complexity
  (Section 4.4.1, `paper.md:355-361`).
* `rahmaniSortByTime_of_pairwise_gt` and `rahmaniSort_revInput_isTheta_sq`: exact Table 3
  Worst Case counts on strictly decreasing inputs and `Θ(n²)` complexity (Section 4.4.2,
  `paper.md:363-369`).
* `not_costIsBigO_nlogn_rahmaniSort` and `not_isBigO_nlogn_rahmaniSort_revInput`: formal
  disproof of the `O(n log n)` total running-time claim (`paper.md:2, 140`) for any step
  weights charging positive cost to the shifting loop.
* `rahmaniSort_revInput_unitInsertCost_isTheta_linear` and
  `rahmaniSort_unitInsertCost_costIsBigO_nlogn`: analysis of the `Tᵢ' = 1` unit-insertion
  counterfactual (`paper.md:369-371, 379-381`).
* `rahmaniSort_nearlyRevInput_exceeds_revInput`: for any positive `C₇`, `nearlyRevInput n`
  strictly exceeds `revInput n` in total cost for all sufficiently large `n`, refining
  Section 4.4.2 (`paper.md:365`).
-/

public section

open Asymptotics Cslib Cslib.Algorithms.Lean Filter

namespace Papers.arxiv_2402_19107

/-! ### Asymptotic Helpers (`n log n = o(n²)` and `Nat.log 2 n ≤ log n / log 2`) -/

/-- `(n : ℝ) * Real.log n = o(n²)` along `atTop`. -/
theorem isLittleO_mul_log_sq :
    (fun n : ℕ ↦ (n : ℝ) * Real.log n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have hlog : (fun x : ℝ ↦ Real.log x) =o[atTop] (fun x : ℝ ↦ x) := by
    simpa [Real.rpow_one] using isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
  have hlogN : (fun n : ℕ ↦ Real.log n) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    hlog.comp_tendsto tendsto_natCast_atTop_atTop
  have hmul := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO hlogN
  refine hmul.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun n ↦ ?_)
  ring

/-- `n²` is NOT `O(n log n)` along `atTop`. -/
theorem not_isBigO_sq_mul_log :
    ¬ (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  intro hO
  have ho : (fun n : ℕ ↦ (n : ℝ) ^ 2) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
    hO.trans_isLittleO isLittleO_mul_log_sq
  rw [isLittleO_iff] at ho
  have hev := ho (show (0 : ℝ) < 1 / 2 by norm_num)
  rcases (eventually_atTop.mp hev) with ⟨N, hN⟩
  have h1 := hN (max N 2) (le_max_left _ _)
  have hpos : (0 : ℝ) < ((max N 2 : ℕ) : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ ((max N 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 2
    positivity
  rw [Real.norm_of_nonneg (le_of_lt hpos)] at h1
  linarith

/-- For `n ≥ 1`, `(Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2`. -/
theorem natLog_le_realLog_div {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n := by positivity
  have hlog := Real.log_le_log hpos hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ hlog2).2 hlog

/-- For `n ≥ 2`, `(Nat.log 2 n : ℝ) + 2 ≤ (1 / Real.log 2 + 2 / Real.log 2) * Real.log n`. -/
private theorem natLog_add_two_le_const_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) + 2 ≤ (3 / Real.log 2) * Real.log n := by
  have h1 := natLog_le_realLog_div (n := n) (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 : (2 : ℝ) ≤ 2 * (Real.log n / Real.log 2) := by
    rw [le_mul_iff_one_le_right (by norm_num : (0 : ℝ) < 2)]
    exact (one_le_div hlog2_pos).2 hlog2_le
  have h3 : (3 / Real.log 2) * Real.log n =
      Real.log n / Real.log 2 + 2 * (Real.log n / Real.log 2) := by
    ring
  linarith

private theorem nat_tri_step (n : ℕ) :
    n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
  have h1 : n * (n - 1) + 2 * n = (n + 1) * n := by
    cases n with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [← Nat.add_mul_div_left _ _ (by decide : 0 < 2), h1]

/-! ### Universal Structural Invariants of `RAHMANI-SORT` (Table 3) -/

private theorem rahmaniStepBy_invariants {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length) :
    let t := (rahmaniStepBy key a i₀ h1 hi).time
    t.forTest = 1 ∧ t.checkEnd = 1 ∧ t.contBranch + t.loadKey = 1 ∧
      t.checkStart = t.loadKey ∧ t.initShift = t.loadKey ∧ t.placeKey = t.loadKey ∧
      t.setFirst + t.isearchCalls = t.loadKey ∧ t.whileTest = t.shiftWrite + t.loadKey ∧
      t.shiftDec = t.shiftWrite ∧ t.shiftWrite ≤ i₀ ∧
      t.isearchIters ≤ Nat.log 2 a.length + 1 ∧
      t.keyComparisons ≤ 2 + 2 * t.isearchIters := by
  by_cases hle : key a[i₀ - 1] ≤ key a[i₀]
  · rw [rahmaniStepBy_of_le key a h1 hi hle]
    simp
  · by_cases hfirst : key a[i₀] ≤ key a[0]
    · rw [rahmaniStepBy_of_lt_le_first key a h1 hi hle hfirst]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [shiftLoop_time a 0 i₀ hi (Nat.zero_le i₀)]
      simp
    · rw [rahmaniStepBy_of_mid key a h1 hi hle hfirst]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have hsr_b := iSearchLoop_ret_bounds key a (key a[i₀]) 1 i₀ (by omega) (by omega)
      have hsr_t := iSearchLoop_time_spec key a (key a[i₀]) 1 i₀ (by omega) (by omega)
      rcases hsr_t with ⟨h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', hcmp,
        hiters, _⟩
      set j₀ := (iSearchLoop key a (key a[i₀]) 1 i₀ (by omega) (by omega)).ret - 1
      have hj₀ : j₀ ≤ i₀ := by omega
      rw [shiftLoop_time a j₀ i₀ hi hj₀]
      have hlog_mono : Nat.log 2 (i₀ + 1 - 1) ≤ Nat.log 2 a.length :=
        Nat.log_mono_right (by omega)
      have hit := hiters h1
      simp only [RahmaniStepCounts.add_forTest, RahmaniStepCounts.add_checkEnd,
        RahmaniStepCounts.add_contBranch, RahmaniStepCounts.add_loadKey,
        RahmaniStepCounts.add_checkStart, RahmaniStepCounts.add_setFirst,
        RahmaniStepCounts.add_isearchCalls, RahmaniStepCounts.add_isearchIters,
        RahmaniStepCounts.add_initShift, RahmaniStepCounts.add_whileTest,
        RahmaniStepCounts.add_shiftWrite, RahmaniStepCounts.add_shiftDec,
        RahmaniStepCounts.add_placeKey, RahmaniStepCounts.add_keyComparisons,
        RahmaniStepCounts.zero_forTest, RahmaniStepCounts.zero_checkEnd,
        RahmaniStepCounts.zero_contBranch, RahmaniStepCounts.zero_loadKey,
        RahmaniStepCounts.zero_checkStart, RahmaniStepCounts.zero_setFirst,
        RahmaniStepCounts.zero_isearchCalls, RahmaniStepCounts.zero_isearchIters,
        RahmaniStepCounts.zero_initShift, RahmaniStepCounts.zero_whileTest,
        RahmaniStepCounts.zero_shiftWrite, RahmaniStepCounts.zero_shiftDec,
        RahmaniStepCounts.zero_placeKey, RahmaniStepCounts.zero_keyComparisons,
        RahmaniStepCounts.oneForTest_forTest, RahmaniStepCounts.oneForTest_checkEnd,
        RahmaniStepCounts.oneForTest_contBranch, RahmaniStepCounts.oneForTest_loadKey,
        RahmaniStepCounts.oneForTest_checkStart, RahmaniStepCounts.oneForTest_setFirst,
        RahmaniStepCounts.oneForTest_isearchCalls, RahmaniStepCounts.oneForTest_isearchIters,
        RahmaniStepCounts.oneForTest_initShift, RahmaniStepCounts.oneForTest_whileTest,
        RahmaniStepCounts.oneForTest_shiftWrite, RahmaniStepCounts.oneForTest_shiftDec,
        RahmaniStepCounts.oneForTest_placeKey, RahmaniStepCounts.oneForTest_keyComparisons,
        RahmaniStepCounts.oneCheckEnd_forTest, RahmaniStepCounts.oneCheckEnd_checkEnd,
        RahmaniStepCounts.oneCheckEnd_contBranch, RahmaniStepCounts.oneCheckEnd_loadKey,
        RahmaniStepCounts.oneCheckEnd_checkStart, RahmaniStepCounts.oneCheckEnd_setFirst,
        RahmaniStepCounts.oneCheckEnd_isearchCalls, RahmaniStepCounts.oneCheckEnd_isearchIters,
        RahmaniStepCounts.oneCheckEnd_initShift, RahmaniStepCounts.oneCheckEnd_whileTest,
        RahmaniStepCounts.oneCheckEnd_shiftWrite, RahmaniStepCounts.oneCheckEnd_shiftDec,
        RahmaniStepCounts.oneCheckEnd_placeKey, RahmaniStepCounts.oneCheckEnd_keyComparisons,
        RahmaniStepCounts.oneLoadKey_forTest, RahmaniStepCounts.oneLoadKey_checkEnd,
        RahmaniStepCounts.oneLoadKey_contBranch, RahmaniStepCounts.oneLoadKey_loadKey,
        RahmaniStepCounts.oneLoadKey_checkStart, RahmaniStepCounts.oneLoadKey_setFirst,
        RahmaniStepCounts.oneLoadKey_isearchCalls, RahmaniStepCounts.oneLoadKey_isearchIters,
        RahmaniStepCounts.oneLoadKey_initShift, RahmaniStepCounts.oneLoadKey_whileTest,
        RahmaniStepCounts.oneLoadKey_shiftWrite, RahmaniStepCounts.oneLoadKey_shiftDec,
        RahmaniStepCounts.oneLoadKey_placeKey, RahmaniStepCounts.oneLoadKey_keyComparisons,
        RahmaniStepCounts.oneCheckStart_forTest, RahmaniStepCounts.oneCheckStart_checkEnd,
        RahmaniStepCounts.oneCheckStart_contBranch, RahmaniStepCounts.oneCheckStart_loadKey,
        RahmaniStepCounts.oneCheckStart_checkStart, RahmaniStepCounts.oneCheckStart_setFirst,
        RahmaniStepCounts.oneCheckStart_isearchCalls, RahmaniStepCounts.oneCheckStart_isearchIters,
        RahmaniStepCounts.oneCheckStart_initShift, RahmaniStepCounts.oneCheckStart_whileTest,
        RahmaniStepCounts.oneCheckStart_shiftWrite, RahmaniStepCounts.oneCheckStart_shiftDec,
        RahmaniStepCounts.oneCheckStart_placeKey, RahmaniStepCounts.oneCheckStart_keyComparisons,
        RahmaniStepCounts.oneISearchCall_forTest, RahmaniStepCounts.oneISearchCall_checkEnd,
        RahmaniStepCounts.oneISearchCall_contBranch, RahmaniStepCounts.oneISearchCall_loadKey,
        RahmaniStepCounts.oneISearchCall_checkStart, RahmaniStepCounts.oneISearchCall_setFirst,
        RahmaniStepCounts.oneISearchCall_isearchCalls,
        RahmaniStepCounts.oneISearchCall_isearchIters,
        RahmaniStepCounts.oneISearchCall_initShift, RahmaniStepCounts.oneISearchCall_whileTest,
        RahmaniStepCounts.oneISearchCall_shiftWrite, RahmaniStepCounts.oneISearchCall_shiftDec,
        RahmaniStepCounts.oneISearchCall_placeKey, RahmaniStepCounts.oneISearchCall_keyComparisons,
        RahmaniStepCounts.oneInitShift_forTest, RahmaniStepCounts.oneInitShift_checkEnd,
        RahmaniStepCounts.oneInitShift_contBranch, RahmaniStepCounts.oneInitShift_loadKey,
        RahmaniStepCounts.oneInitShift_checkStart, RahmaniStepCounts.oneInitShift_setFirst,
        RahmaniStepCounts.oneInitShift_isearchCalls, RahmaniStepCounts.oneInitShift_isearchIters,
        RahmaniStepCounts.oneInitShift_initShift, RahmaniStepCounts.oneInitShift_whileTest,
        RahmaniStepCounts.oneInitShift_shiftWrite, RahmaniStepCounts.oneInitShift_shiftDec,
        RahmaniStepCounts.oneInitShift_placeKey, RahmaniStepCounts.oneInitShift_keyComparisons,
        RahmaniStepCounts.onePlaceKey_forTest, RahmaniStepCounts.onePlaceKey_checkEnd,
        RahmaniStepCounts.onePlaceKey_contBranch, RahmaniStepCounts.onePlaceKey_loadKey,
        RahmaniStepCounts.onePlaceKey_checkStart, RahmaniStepCounts.onePlaceKey_setFirst,
        RahmaniStepCounts.onePlaceKey_isearchCalls, RahmaniStepCounts.onePlaceKey_isearchIters,
        RahmaniStepCounts.onePlaceKey_initShift, RahmaniStepCounts.onePlaceKey_whileTest,
        RahmaniStepCounts.onePlaceKey_shiftWrite, RahmaniStepCounts.onePlaceKey_shiftDec,
        RahmaniStepCounts.onePlaceKey_placeKey, RahmaniStepCounts.onePlaceKey_keyComparisons]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩

private theorem rahmaniLoopBy_invariants {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hle : i₀ ≤ a.length) :
    let t := (rahmaniLoopBy key a i₀ h1).time
    let m := a.length - i₀
    t.forTest = m + 1 ∧ t.checkEnd = m ∧ t.contBranch + t.loadKey = m ∧
      t.checkStart = t.loadKey ∧ t.initShift = t.loadKey ∧ t.placeKey = t.loadKey ∧
      t.setFirst + t.isearchCalls = t.loadKey ∧ t.whileTest = t.shiftWrite + t.loadKey ∧
      t.shiftDec = t.shiftWrite ∧
      t.shiftWrite ≤ a.length * (a.length - 1) / 2 - i₀ * (i₀ - 1) / 2 ∧
      t.isearchIters ≤ m * (Nat.log 2 a.length + 1) ∧
      t.keyComparisons ≤ 2 * m + 2 * t.isearchIters := by
  suffices h : ∀ d, a.length - i₀ = d →
      let t := (rahmaniLoopBy key a i₀ h1).time
      t.forTest = d + 1 ∧ t.checkEnd = d ∧ t.contBranch + t.loadKey = d ∧
        t.checkStart = t.loadKey ∧ t.initShift = t.loadKey ∧ t.placeKey = t.loadKey ∧
        t.setFirst + t.isearchCalls = t.loadKey ∧ t.whileTest = t.shiftWrite + t.loadKey ∧
        t.shiftDec = t.shiftWrite ∧
        t.shiftWrite ≤ a.length * (a.length - 1) / 2 - i₀ * (i₀ - 1) / 2 ∧
        t.isearchIters ≤ d * (Nat.log 2 a.length + 1) ∧
        t.keyComparisons ≤ 2 * d + 2 * t.isearchIters from h _ rfl
  intro d
  induction d generalizing a i₀ with
  | zero =>
    intro hd
    have hge : ¬ i₀ < a.length := by omega
    rw [rahmaniLoopBy_of_ge key a h1 hge]
    simp
  | succ d ih =>
    intro hd
    have hi : i₀ < a.length := by omega
    rw [rahmaniLoopBy_of_lt key a h1 hi]
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hs := rahmaniStepBy_invariants key a h1 hi
    have hlen : (rahmaniStepBy key a i₀ h1 hi).ret.length = a.length :=
      rahmaniStepBy_ret_length key a i₀ h1 hi
    have hr := ih (rahmaniStepBy key a i₀ h1 hi).ret (i₀ := i₀ + 1) (by omega) (by omega) (by omega)
    rw [hlen] at hr
    rcases hs with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩
    rcases hr with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩
    simp only [Nat.add_sub_cancel] at r10
    have htri1 : i₀ * (i₀ - 1) / 2 + i₀ = (i₀ + 1) * i₀ / 2 := nat_tri_step i₀
    have htri2 : (i₀ + 1) * i₀ / 2 ≤ a.length * (a.length - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    have hmul : (d + 1) * (Nat.log 2 a.length + 1) =
        (Nat.log 2 a.length + 1) + d * (Nat.log 2 a.length + 1) := by ring
    simp only [RahmaniStepCounts.add_forTest, RahmaniStepCounts.add_checkEnd,
      RahmaniStepCounts.add_contBranch, RahmaniStepCounts.add_loadKey,
      RahmaniStepCounts.add_checkStart, RahmaniStepCounts.add_setFirst,
      RahmaniStepCounts.add_isearchCalls, RahmaniStepCounts.add_isearchIters,
      RahmaniStepCounts.add_initShift, RahmaniStepCounts.add_whileTest,
      RahmaniStepCounts.add_shiftWrite, RahmaniStepCounts.add_shiftDec,
      RahmaniStepCounts.add_placeKey, RahmaniStepCounts.add_keyComparisons]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩

/-- Universal structural invariants of Table 3 (`paper.md:332-348`) holding for EVERY input
list `a` of length `n ≥ 1`. Notably `checkStart = loadKey = n - 1 - contBranch`, showing
that line 5 (`if a[i] ≤ a[1]`) executes strictly fewer than `n - 1` times whenever
`continue` is taken. -/
theorem rahmaniSortByTime_invariants {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (hn : 1 ≤ a.length) :
    let t := (rahmaniSortByTime key a).time
    let n := a.length
    t.forTest = n ∧ t.checkEnd = n - 1 ∧ t.contBranch + t.loadKey = n - 1 ∧
      t.checkStart = t.loadKey ∧ t.initShift = t.loadKey ∧ t.placeKey = t.loadKey ∧
      t.setFirst + t.isearchCalls = t.loadKey ∧ t.whileTest = t.shiftWrite + t.loadKey ∧
      t.shiftDec = t.shiftWrite ∧ t.shiftWrite ≤ n * (n - 1) / 2 ∧
      t.isearchIters ≤ (n - 1) * (Nat.log 2 n + 1) ∧
      t.keyComparisons ≤ 2 * (n - 1) + 2 * t.isearchIters := by
  rw [rahmaniSortByTime_eq_loop]
  have h := rahmaniLoopBy_invariants key a (le_refl 1) hn
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨by omega, h2, h3, h4, h5, h6, h7, h8, h9, by simpa using h10, h11, h12⟩

/-- Universal exact `O(n log n)` upper bound on key comparisons of `RAHMANI-SORT`. -/
theorem rahmaniSortByTime_keyComparisons_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (a : List α) :
    (rahmaniSortByTime key a).time.keyComparisons ≤ 2 * a.length * (Nat.log 2 a.length + 2) := by
  by_cases h0 : a.length = 0
  · rw [rahmaniSortByTime_eq_loop, rahmaniLoopBy_of_ge key a (le_refl 1) (by omega)]
    simp
  · have h := rahmaniSortByTime_invariants key a (by omega)
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hit, hcmp⟩
    have h1 : 2 * (a.length - 1) + 2 * ((a.length - 1) * (Nat.log 2 a.length + 1)) ≤
        2 * a.length * (Nat.log 2 a.length + 2) := by
      have : a.length - 1 ≤ a.length := Nat.sub_le _ _
      nlinarith
    omega

/-- `RAHMANI-SORT` has `O(n log n)` worst-case key-comparison complexity (`Cslib.CostIsBigO`). -/
theorem rahmaniSort_comparisons_costIsBigO_nlogn {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) List.length
      (fun a : List α ↦ (rahmaniSortByTime key a).time.keyComparisons) := by
  refine CostIsBigO.of_le_nat (F := fun n ↦ 2 * n * (Nat.log 2 n + 2)) ?_ ?_
    (fun a ↦ rahmaniSortByTime_keyComparisons_le key a)
  · intro m n hmn
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmn)
      (Nat.add_le_add_right (Nat.log_mono_right hmn) 2)
  · refine IsBigO.of_bound (6 / Real.log 2) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt := natLog_add_two_le_const_mul_log hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    have hcalc : (2 : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ≤
        (2 : ℝ) * (n : ℝ) * ((3 / Real.log 2) * Real.log n) :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    calc (2 : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2)
        ≤ (2 : ℝ) * (n : ℝ) * ((3 / Real.log 2) * Real.log n) := hcalc
      _ = 6 / Real.log 2 * ((n : ℝ) * Real.log n) := by ring

/-- Universal exact quadratic upper bound on total sequential RAM cost of `RAHMANI-SORT`. -/
theorem rahmaniSortByTime_totalCost_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (w : RahmaniWeights) (a : List α) :
    let C := w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + 2 * w.c7 + w.c8 + 2 * w.c9 +
      w.c10 + w.c11 + w.c12
    (rahmaniSortByTime key a).time.totalCost w ≤ w.c1 + C * (a.length * a.length) := by
  by_cases h0 : a.length = 0
  · rw [rahmaniSortByTime_eq_loop, rahmaniLoopBy_of_ge key a (le_refl 1) (by omega)]
    simp [RahmaniStepCounts.totalCost_eq]
  · have h := rahmaniSortByTime_invariants key a (by omega)
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩
    set n := a.length
    have hn1 : 1 ≤ n := by omega
    have hlog_le : Nat.log 2 n ≤ n := by
      have h1' : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_pow_self (by decide : 1 < 2)
      have h2' : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      omega
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have htri : n * (n - 1) / 2 ≤ n * n := by
      have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      exact (Nat.div_le_self _ 2).trans this
    have hit_le : (rahmaniSortByTime key a).time.isearchIters ≤ 2 * (n * n) := by
      have : (n - 1) * (Nat.log 2 n + 1) ≤ n * (n + n) := by
        apply Nat.mul_le_mul (Nat.sub_le n 1)
        omega
      linarith
    rw [RahmaniStepCounts.totalCost_eq]
    have hc3 : (rahmaniSortByTime key a).time.contBranch ≤ n * n := by omega
    have hc4 : (rahmaniSortByTime key a).time.loadKey ≤ n * n := by omega
    have hc6 : (rahmaniSortByTime key a).time.setFirst ≤ n * n := by omega
    have hc10 : (rahmaniSortByTime key a).time.shiftWrite ≤ n * n := h10.trans htri
    have hc9 : (rahmaniSortByTime key a).time.whileTest ≤ 2 * (n * n) := by omega
    have hm1 : w.c1 * (rahmaniSortByTime key a).time.forTest ≤ w.c1 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm2 : w.c2 * (rahmaniSortByTime key a).time.checkEnd ≤ w.c2 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm3 : w.c3 * (rahmaniSortByTime key a).time.contBranch ≤ w.c3 * (n * n) :=
      Nat.mul_le_mul_left _ hc3
    have hm4 : w.c4 * (rahmaniSortByTime key a).time.loadKey ≤ w.c4 * (n * n) :=
      Nat.mul_le_mul_left _ hc4
    have hm5 : w.c5 * (rahmaniSortByTime key a).time.checkStart ≤ w.c5 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm6 : w.c6 * (rahmaniSortByTime key a).time.setFirst ≤ w.c6 * (n * n) :=
      Nat.mul_le_mul_left _ hc6
    have hm7 : w.c7 * (rahmaniSortByTime key a).time.isearchIters ≤ (2 * w.c7) * (n * n) := by
      have := Nat.mul_le_mul_left w.c7 hit_le
      linarith
    have hm8 : w.c8 * (rahmaniSortByTime key a).time.initShift ≤ w.c8 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm9 : w.c9 * (rahmaniSortByTime key a).time.whileTest ≤ (2 * w.c9) * (n * n) := by
      have := Nat.mul_le_mul_left w.c9 hc9
      linarith
    have hm10 : w.c10 * (rahmaniSortByTime key a).time.shiftWrite ≤ w.c10 * (n * n) :=
      Nat.mul_le_mul_left _ hc10
    have hm11 : w.c11 * (rahmaniSortByTime key a).time.shiftDec ≤ w.c11 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hm12 : w.c12 * (rahmaniSortByTime key a).time.placeKey ≤ w.c12 * (n * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hCmul :
        (w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + 2 * w.c7 + w.c8 + 2 * w.c9 +
          w.c10 + w.c11 + w.c12) * (n * n) =
        w.c1 * (n * n) + w.c2 * (n * n) + w.c3 * (n * n) + w.c4 * (n * n) + w.c5 * (n * n) +
          w.c6 * (n * n) + 2 * w.c7 * (n * n) + w.c8 * (n * n) + 2 * w.c9 * (n * n) +
          w.c10 * (n * n) + w.c11 * (n * n) + w.c12 * (n * n) := by
      ring
    linarith [hCmul, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12]

/-- Universal `O(n²)` upper bound on total sequential RAM time of `RAHMANI-SORT`
(Table 1, Section 4.4.2, `paper.md:113, 369`). -/
theorem rahmaniSort_totalCost_costIsBigO_sq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (w : RahmaniWeights) :
    CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ 2) List.length
      (fun a : List α ↦ (rahmaniSortByTime key a).time.totalCost w) := by
  set C := w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + 2 * w.c7 + w.c8 + 2 * w.c9 +
    w.c10 + w.c11 + w.c12
  refine CostIsBigO.of_le_nat (F := fun n ↦ w.c1 + C * (n * n)) ?_ ?_
    (fun a ↦ rahmaniSortByTime_totalCost_le key w a)
  · intro m n hmn
    exact Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.mul_le_mul hmn hmn)) w.c1
  · refine IsBigO.of_bound ((w.c1 : ℝ) + (C : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- Under the unit-insertion counterfactual (`Tᵢ' = 1`, `paper.md:369-371, 379-381`),
`RAHMANI-SORT` achieves `O(n log n)` worst-case cost across all inputs. -/
theorem rahmaniSort_unitInsertCost_costIsBigO_nlogn {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (w : RahmaniWeights) :
    CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) List.length
      (fun a : List α ↦ (rahmaniSortByTime key a).time.unitInsertCost w) := by
  set K := w.c1 + w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c7 + w.c8 + w.c9 + w.c12
  refine CostIsBigO.of_le_nat (F := fun n ↦ w.c1 + K * n * (Nat.log 2 n + 2)) ?_ ?_ ?_
  · intro m n hmn
    exact Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left K hmn) (Nat.add_le_add_right (Nat.log_mono_right hmn) 2))
      w.c1
  · refine IsBigO.of_bound ((w.c1 : ℝ) / Real.log 2 + (K : ℝ) * (3 / Real.log 2)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hlog_pos : 0 < Real.log n := lt_of_lt_of_le hlog2_pos hlog_ge
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt := natLog_add_two_le_const_mul_log hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    have h1 : (w.c1 : ℝ) ≤ ((w.c1 : ℝ) / Real.log 2) * ((n : ℝ) * Real.log n) := by
      have hdiv : (1 : ℝ) ≤ (n : ℝ) * (Real.log n / Real.log 2) := by
        have h1' : (1 : ℝ) ≤ Real.log n / Real.log 2 := (one_le_div hlog2_pos).2 hlog_ge
        nlinarith
      calc (w.c1 : ℝ) = (w.c1 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (w.c1 : ℝ) * ((n : ℝ) * (Real.log n / Real.log 2)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((w.c1 : ℝ) / Real.log 2) * ((n : ℝ) * Real.log n) := by ring
    have h2 : (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2) ≤
        ((K : ℝ) * (3 / Real.log 2)) * ((n : ℝ) * Real.log n) := by
      calc (K : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2)
          ≤ (K : ℝ) * (n : ℝ) * ((3 / Real.log 2) * Real.log n) :=
            mul_le_mul_of_nonneg_left hlt (by positivity)
        _ = ((K : ℝ) * (3 / Real.log 2)) * ((n : ℝ) * Real.log n) := by ring
    linarith
  · intro a
    by_cases h0 : a.length = 0
    · rw [rahmaniSortByTime_eq_loop, rahmaniLoopBy_of_ge key a (le_refl 1) (by omega)]
      simp [RahmaniStepCounts.unitInsertCost_eq]
    · have h := rahmaniSortByTime_invariants key a (by omega)
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _, h11, _⟩
      set n := a.length
      rw [RahmaniStepCounts.unitInsertCost_eq]
      have hL : (rahmaniSortByTime key a).time.loadKey ≤ n := by omega
      have hC3 : (rahmaniSortByTime key a).time.contBranch ≤ n := by omega
      have hC6 : (rahmaniSortByTime key a).time.setFirst ≤ n := by omega
      set B := n * (Nat.log 2 n + 2)
      have hI : (rahmaniSortByTime key a).time.isearchIters ≤ B := by
        have : (n - 1) * (Nat.log 2 n + 1) ≤ B :=
          Nat.mul_le_mul (Nat.sub_le n 1) (by omega)
        omega
      have hn_le : n ≤ B := Nat.le_mul_of_pos_right n (by omega)
      have hm1 : w.c1 * (rahmaniSortByTime key a).time.forTest ≤ w.c1 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hm2 : w.c2 * (rahmaniSortByTime key a).time.checkEnd ≤ w.c2 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hm3 : w.c3 * (rahmaniSortByTime key a).time.contBranch ≤ w.c3 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hm4 : w.c4 * (rahmaniSortByTime key a).time.loadKey ≤ w.c4 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hm5 : w.c5 * (rahmaniSortByTime key a).time.checkStart ≤ w.c5 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hm6 : w.c6 * (rahmaniSortByTime key a).time.setFirst ≤ w.c6 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hm7 : w.c7 * (rahmaniSortByTime key a).time.isearchIters ≤ w.c7 * B :=
        Nat.mul_le_mul_left _ hI
      have hm8 : w.c8 * (rahmaniSortByTime key a).time.initShift ≤ w.c8 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hm9 : w.c9 * (rahmaniSortByTime key a).time.loadKey ≤ w.c9 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hm12 : w.c12 * (rahmaniSortByTime key a).time.placeKey ≤ w.c12 * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hK : K * n * (Nat.log 2 n + 2) =
          w.c1 * B + w.c2 * B + w.c3 * B + w.c4 * B + w.c5 * B + w.c6 * B + w.c7 * B +
            w.c8 * B + w.c9 * B + w.c12 * B := by
        dsimp only [K, B]; ring
      linarith [hK, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm12]

/-! ### Exact Best-Case Analysis (Section 4.4.1, Table 3) -/

private theorem rahmaniLoopBy_of_pairwise_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (a : List α) (hsort : a.Pairwise (fun u v ↦ key u ≤ key v)) :
    ∀ (i₀ : ℕ) (h1 : 1 ≤ i₀) (_hle : i₀ ≤ a.length),
      (rahmaniLoopBy key a i₀ h1).time =
        { forTest := a.length - i₀ + 1
          checkEnd := a.length - i₀
          contBranch := a.length - i₀
          keyComparisons := a.length - i₀ } := by
  intro i₀ h1 hle
  suffices h : ∀ d, a.length - i₀ = d →
      (rahmaniLoopBy key a i₀ h1).time =
        { forTest := d + 1, checkEnd := d, contBranch := d, keyComparisons := d } from h _ rfl
  intro d
  induction d generalizing i₀ with
  | zero =>
    intro hd
    rw [rahmaniLoopBy_of_ge key a h1 (by omega)]
    ext <;> simp
  | succ d ih =>
    intro hd
    have hi : i₀ < a.length := by omega
    have hle_adj : key a[i₀ - 1] ≤ key a[i₀] := by
      have hpw := List.pairwise_iff_getElem.mp hsort
      exact hpw (i₀ - 1) i₀ (by omega) hi (by omega)
    rw [rahmaniLoopBy_of_lt key a h1 hi]
    have hstep := rahmaniStepBy_of_le key a h1 hi hle_adj
    have hret : (rahmaniStepBy key a i₀ h1 hi).ret = a := by simp [hstep]
    have htime : (rahmaniStepBy key a i₀ h1 hi).time =
        { forTest := 1, checkEnd := 1, contBranch := 1, keyComparisons := 1 } := by
      rw [hstep]; ext <;> simp
    simp only [TimeM.time_bind, TimeM.time_tick, hret, htime]
    rw [ih (i₀ + 1) (by omega) (by omega) (by omega)]
    ext <;> simp <;> omega

/-- Exact Table 3 Best-Case step counts (`paper.md:335-346, 355-361`) on any non-decreasing
list `a` of length `n ≥ 1`. -/
theorem rahmaniSortByTime_of_pairwise_le {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {a : List α} (hsort : a.Pairwise (fun u v ↦ key u ≤ key v)) (hn : 1 ≤ a.length) :
    (rahmaniSortByTime key a).time =
      { forTest := a.length
        checkEnd := a.length - 1
        contBranch := a.length - 1
        keyComparisons := a.length - 1 } := by
  rw [rahmaniSortByTime_eq_loop, rahmaniLoopBy_of_pairwise_le key a hsort 1 (le_refl 1) hn]
  ext <;> simp; omega

/-- Exact linear best-case total cost formula (`paper.md:359-361`). -/
theorem rahmaniSortTime_sortedInput_totalCost (w : RahmaniWeights) {n : ℕ} (hn : 1 ≤ n) :
    (rahmaniSortTime (sortedInput n)).time.totalCost w = w.c1 * n + (w.c2 + w.c3) * (n - 1) := by
  rw [rahmaniSortTime_eq_by,
    rahmaniSortByTime_of_pairwise_le id (sortedInput_pairwise_le n) (by simpa using hn)]
  simp only [RahmaniStepCounts.totalCost_eq, sortedInput_length]
  ring

/-- Best-case running time of `RAHMANI-SORT` is `Θ(n)` (and hence `Ω(n)`, `paper.md:113, 361`). -/
theorem rahmaniSort_bestCase_isTheta_linear {w : RahmaniWeights} (hw : w.Positive) :
    (fun n : ℕ ↦ ((rahmaniSortTime (sortedInput n)).time.totalCost w : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [RahmaniWeights.positive_iff] at hw
  rcases hw with ⟨hc1, _, _, _, _, _, _, _, _, _, _, _⟩
  constructor
  · refine IsBigO.of_bound ((w.c1 : ℝ) + (w.c2 : ℝ) + (w.c3 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [rahmaniSortTime_sortedInput_totalCost w hn]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    push_cast
    nlinarith
  · refine IsBigO.of_bound (1 / (w.c1 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [rahmaniSortTime_sortedInput_totalCost w hn]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hc1R : (0 : ℝ) < (w.c1 : ℝ) := by exact_mod_cast hc1
    have hle : (w.c1 : ℝ) * (n : ℝ) ≤
        ((w.c1 * n + (w.c2 + w.c3) * (n - 1) : ℕ) : ℝ) := by
      push_cast; linarith [show (0 : ℝ) ≤ ((w.c2 : ℝ) + w.c3) * ((n - 1 : ℕ) : ℝ) by positivity]
    calc (n : ℝ) = (1 / (w.c1 : ℝ)) * ((w.c1 : ℝ) * (n : ℝ)) := by field_simp
      _ ≤ (1 / (w.c1 : ℝ)) * ((w.c1 * n + (w.c2 + w.c3) * (n - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)

/-- Global best-case optimality: whenever `C₃ ≤ C₄ + C₅ + C₈ + C₉ + C₁₂` (e.g. unit weights),
already-sorted inputs minimize total sequential RAM cost among all inputs of length `n ≥ 1`. -/
theorem rahmaniSort_bestCase_optimal {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {w : RahmaniWeights} (hw : w.c3 ≤ w.c4 + w.c5 + w.c8 + w.c9 + w.c12)
    (a : List α) (hn : 1 ≤ a.length) :
    (rahmaniSortTime (sortedInput a.length)).time.totalCost w ≤
      (rahmaniSortByTime key a).time.totalCost w := by
  rw [rahmaniSortTime_sortedInput_totalCost w hn]
  have h := rahmaniSortByTime_invariants key a hn
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _, h8, _, _, _, _⟩
  rw [RahmaniStepCounts.totalCost_eq]
  nlinarith

/-! ### Exact Reverse-Sorted Analysis and Disproof of `O(n log n)` Complexity (Section 4.4.2) -/

private theorem rahmaniLoopBy_of_pairwise_gt {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (a : List α) {i₀ : ℕ} (h1 : 1 ≤ i₀) (hle : i₀ ≤ a.length)
    (hpref : (a.take i₀).Pairwise (fun u v ↦ key u ≤ key v))
    (hsuff : (a.drop i₀).Pairwise (fun u v ↦ key v < key u))
    (hdom : ∀ (m : ℕ), i₀ ≤ m → (hml : m < a.length) →
      key (a[m]'hml) < key (a[0]'(by omega))) :
    let n := a.length
    (rahmaniLoopBy key a i₀ h1).time =
      { forTest := n - i₀ + 1
        checkEnd := n - i₀
        loadKey := n - i₀
        checkStart := n - i₀
        setFirst := n - i₀
        initShift := n - i₀
        whileTest := n * (n - 1) / 2 - i₀ * (i₀ - 1) / 2 + (n - i₀)
        shiftWrite := n * (n - 1) / 2 - i₀ * (i₀ - 1) / 2
        shiftDec := n * (n - 1) / 2 - i₀ * (i₀ - 1) / 2
        placeKey := n - i₀
        keyComparisons := 2 * (n - i₀) } := by
  suffices h : ∀ d, a.length - i₀ = d →
      (rahmaniLoopBy key a i₀ h1).time =
        { forTest := d + 1
          checkEnd := d
          loadKey := d
          checkStart := d
          setFirst := d
          initShift := d
          whileTest := a.length * (a.length - 1) / 2 - i₀ * (i₀ - 1) / 2 + d
          shiftWrite := a.length * (a.length - 1) / 2 - i₀ * (i₀ - 1) / 2
          shiftDec := a.length * (a.length - 1) / 2 - i₀ * (i₀ - 1) / 2
          placeKey := d
          keyComparisons := 2 * d } from h _ rfl
  intro d
  induction d generalizing a i₀ with
  | zero =>
    intro hd
    have heq : i₀ = a.length := by omega
    subst heq
    rw [rahmaniLoopBy_of_ge key a h1 (by omega)]
    ext <;> simp
  | succ d ih =>
    intro hd
    have hi : i₀ < a.length := by omega
    have hlt0 : key a[i₀] < key a[0] := hdom i₀ (le_refl i₀) hi
    have h0_le : key a[0] ≤ key a[i₀ - 1] := by
      rcases eq_or_lt_of_le (Nat.zero_le (i₀ - 1)) with heq | hlt
      · simp [← heq]
      · have hpw := List.pairwise_iff_getElem.mp hpref
        have h' := hpw 0 (i₀ - 1) (by simp; omega) (by simp; omega) hlt
        simpa only [List.getElem_take] using h'
    have hlt_end : ¬ key a[i₀ - 1] ≤ key a[i₀] := not_le_of_gt (lt_of_lt_of_le hlt0 h0_le)
    have hfirst : key a[i₀] ≤ key a[0] := le_of_lt hlt0
    rw [rahmaniLoopBy_of_lt key a h1 hi]
    have hstep_eq := rahmaniStepBy_of_lt_le_first key a h1 hi hlt_end hfirst
    have hstep_spec := rahmaniStepBy_spec key a h1 hi hpref
    set a' := (rahmaniStepBy key a i₀ h1 hi).ret
    have hlen' : a'.length = a.length := rahmaniStepBy_ret_length key a i₀ h1 hi
    have ha'_zero : a'[0]'(by omega) = a[i₀] := by
      have ha'_eq : a' = ((shiftLoop a 0 i₀ hi).ret).set 0 a[i₀] := by
        simp [a', hstep_eq]
      simp [ha'_eq]
    have hsuff' : (a'.drop (i₀ + 1)).Pairwise (fun u v ↦ key v < key u) := by
      rw [hstep_spec.2.2]
      have hdrop : a.drop i₀ = a[i₀] :: a.drop (i₀ + 1) := List.drop_eq_getElem_cons hi
      rw [hdrop, List.pairwise_cons] at hsuff
      exact hsuff.2
    have hdom' : ∀ (m : ℕ) (hm : i₀ + 1 ≤ m) (hml : m < a'.length),
        key (a'[m]'hml) < key (a'[0]'(by omega)) := by
      intro m hm hml
      rw [ha'_zero]
      have ha'm : a'[m]'hml = a[m]'(by omega) := by
        have hdrop_eq := congrArg (fun l ↦ l[m - (i₀ + 1)]?) hstep_spec.2.2
        simp only [List.getElem?_drop] at hdrop_eq
        have h1' : i₀ + 1 + (m - (i₀ + 1)) = m := by omega
        rw [h1', List.getElem?_eq_getElem hml, List.getElem?_eq_getElem (by omega)] at hdrop_eq
        exact Option.some.inj hdrop_eq
      rw [ha'm]
      have hdrop : a.drop i₀ = a[i₀] :: a.drop (i₀ + 1) := List.drop_eq_getElem_cons hi
      rw [hdrop, List.pairwise_cons] at hsuff
      have hmem : a[m]'(by omega) ∈ a.drop (i₀ + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨m - (i₀ + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop]; congr 1; omega
      exact hsuff.1 _ hmem
    have hrec := ih a' (by omega) (by omega) hstep_spec.2.1 hsuff' hdom' (by omega)
    rw [hlen'] at hrec
    have hstime : (rahmaniStepBy key a i₀ h1 hi).time =
        { forTest := 1, checkEnd := 1, loadKey := 1, checkStart := 1, setFirst := 1,
          initShift := 1, whileTest := i₀ + 1, shiftWrite := i₀, shiftDec := i₀,
          placeKey := 1, keyComparisons := 2 } := by
      rw [hstep_eq]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [shiftLoop_time a 0 i₀ hi (Nat.zero_le i₀)]
      ext <;> simp
    have htri1 : i₀ * (i₀ - 1) / 2 + i₀ = (i₀ + 1) * i₀ / 2 := nat_tri_step i₀
    have htri2 : (i₀ + 1) * i₀ / 2 ≤ a.length * (a.length - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    simp only [TimeM.time_bind, TimeM.time_tick, hstime]
    rw [hrec]
    ext <;> simp <;> omega

/-- Exact Table 3 Worst-Case step counts (`paper.md:335-346, 363-369`) on any strictly
decreasing list `a` of length `n ≥ 1`. Notice `isearchCalls = 0` and `isearchIters = 0`,
while `shiftWrite = shiftDec = n * (n - 1) / 2` and `whileTest = n * (n + 1) / 2 - 1`. -/
theorem rahmaniSortByTime_of_pairwise_gt {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {a : List α} (hdec : a.Pairwise (fun u v ↦ key v < key u)) (hn : 1 ≤ a.length) :
    let n := a.length
    (rahmaniSortByTime key a).time =
      { forTest := n
        checkEnd := n - 1
        loadKey := n - 1
        checkStart := n - 1
        setFirst := n - 1
        initShift := n - 1
        whileTest := n * (n + 1) / 2 - 1
        shiftWrite := n * (n - 1) / 2
        shiftDec := n * (n - 1) / 2
        placeKey := n - 1
        keyComparisons := 2 * (n - 1) } := by
  rw [rahmaniSortByTime_eq_loop]
  have hpref : (a.take 1).Pairwise (fun u v ↦ key u ≤ key v) := by
    cases a with
    | nil => simp
    | cons x xs => simp
  have hsuff : (a.drop 1).Pairwise (fun u v ↦ key v < key u) := by
    cases a with
    | nil => simp
    | cons x xs => exact (List.pairwise_cons.mp hdec).2
  have hdom : ∀ (m : ℕ) (hm : 1 ≤ m) (hml : m < a.length),
      key (a[m]'hml) < key (a[0]'(by omega)) := by
    intro m hm hml
    exact (List.pairwise_iff_getElem.mp hdec) 0 m (by omega) hml (by omega)
  rw [rahmaniLoopBy_of_pairwise_gt key a (le_refl 1) hn hpref hsuff hdom]
  have hwt : a.length * (a.length - 1) / 2 + (a.length - 1) =
      a.length * (a.length + 1) / 2 - 1 := by
    have htri := nat_tri_step a.length
    have hge : 1 ≤ a.length * (a.length + 1) / 2 := by
      have : 2 ≤ a.length * (a.length + 1) := by nlinarith
      omega
    have hcomm : a.length * (a.length + 1) = (a.length + 1) * a.length := mul_comm _ _
    omega
  ext <;> simp [hwt]; omega

/-- Exact closed-form quadratic total cost of `RAHMANI-SORT` on `revInput n`
(`paper.md:367-369`). -/
theorem rahmaniSortTime_revInput_totalCost (w : RahmaniWeights) {n : ℕ} (hn : 1 ≤ n) :
    (rahmaniSortTime (revInput n)).time.totalCost w =
      w.c1 * n + (w.c2 + w.c4 + w.c5 + w.c6 + w.c8 + w.c12) * (n - 1) +
        w.c9 * (n * (n + 1) / 2 - 1) + (w.c10 + w.c11) * (n * (n - 1) / 2) := by
  rw [rahmaniSortTime_eq_by,
    rahmaniSortByTime_of_pairwise_gt id (revInput_pairwise_gt n) (by simpa using hn)]
  simp only [RahmaniStepCounts.totalCost_eq, revInput_length]
  ring

/-- Lower bound on `RAHMANI-SORT` total cost on `revInput n`: at least
`(C₉ + C₁₀ + C₁₁) * (n * (n - 1) / 2)`. -/
theorem rahmaniSortTime_revInput_totalCost_ge (w : RahmaniWeights) {n : ℕ} (hn : 1 ≤ n) :
    (w.c9 + w.c10 + w.c11) * (n * (n - 1) / 2) ≤
      (rahmaniSortTime (revInput n)).time.totalCost w := by
  rw [rahmaniSortTime_revInput_totalCost w hn]
  have hle : n * (n - 1) / 2 ≤ n * (n + 1) / 2 - 1 := by
    have htri := nat_tri_step n
    have hcomm : n * (n + 1) = (n + 1) * n := mul_comm _ _
    omega
  nlinarith

/-- Reverse-sorted running time of `RAHMANI-SORT` is `Θ(n²)` whenever `C₉ + C₁₀ + C₁₁ > 0`
(Section 4.4.2, `paper.md:369`). -/
theorem rahmaniSort_revInput_isTheta_sq {w : RahmaniWeights} (hw : 0 < w.c9 + w.c10 + w.c11) :
    (fun n : ℕ ↦ ((rahmaniSortTime (revInput n)).time.totalCost w : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  constructor
  · obtain ⟨f, _, _, hO, hb⟩ := rahmaniSort_totalCost_costIsBigO_sq (α := ℕ) id w
    refine IsBigO.trans ?_ hO
    refine IsBigO.of_bound 1 ?_
    filter_upwards with n
    have h1 := hb (revInput n)
    dsimp only at h1
    rw [revInput_length, ← rahmaniSortTime_eq_by] at h1
    have hnonneg : 0 ≤ f n := le_trans (Nat.cast_nonneg _) h1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg, one_mul]
    exact h1
  · refine IsBigO.of_bound (4 / ((w.c9 + w.c10 + w.c11 : ℕ) : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hge := rahmaniSortTime_revInput_totalCost_ge w (n := n) (by omega)
    have hgeR : (((w.c9 + w.c10 + w.c11) * (n * (n - 1) / 2) : ℕ) : ℝ) ≤
        ((rahmaniSortTime (revInput n)).time.totalCost w : ℝ) := by exact_mod_cast hge
    have hwR : (0 : ℝ) < ((w.c9 + w.c10 + w.c11 : ℕ) : ℝ) := by exact_mod_cast hw
    have hquad : n * n ≤ 4 * (n * (n - 1) / 2) := by
      have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have h2 : n * n ≤ 2 * (n * (n - 1)) := by
        cases n with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          have : 1 ≤ k := by omega
          nlinarith
      omega
    have hquadR : (n : ℝ) ^ 2 ≤ 4 * ((n * (n - 1) / 2 : ℕ) : ℝ) := by
      have : ((n * n : ℕ) : ℝ) ≤ ((4 * (n * (n - 1) / 2) : ℕ) : ℝ) := by exact_mod_cast hquad
      push_cast at this
      linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hcast : ((w.c9 + w.c10 + w.c11 : ℕ) : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) ≤
        ((rahmaniSortTime (revInput n)).time.totalCost w : ℝ) := by
      simpa [Nat.cast_mul] using hgeR
    calc (n : ℝ) ^ 2 ≤ 4 * ((n * (n - 1) / 2 : ℕ) : ℝ) := hquadR
      _ = (4 / ((w.c9 + w.c10 + w.c11 : ℕ) : ℝ)) *
            (((w.c9 + w.c10 + w.c11 : ℕ) : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ)) := by field_simp
      _ ≤ (4 / ((w.c9 + w.c10 + w.c11 : ℕ) : ℝ)) *
            ((rahmaniSortTime (revInput n)).time.totalCost w : ℝ) :=
          mul_le_mul_of_nonneg_left hcast (by positivity)

/-- **Case-2 Refutation of Title & Section 3.2 (`paper.md:2, 140`)**: on `revInput n`, the
total sequential RAM running time of `RAHMANI-SORT` is NOT `O(n log n)` for any step weights
with `C₉ + C₁₀ + C₁₁ > 0` (in particular any `w.Positive`). -/
theorem not_isBigO_nlogn_rahmaniSort_revInput {w : RahmaniWeights}
    (hw : 0 < w.c9 + w.c10 + w.c11) :
    ¬ (fun n : ℕ ↦ ((rahmaniSortTime (revInput n)).time.totalCost w : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  intro hO
  exact not_isBigO_sq_mul_log ((rahmaniSort_revInput_isTheta_sq hw).2.trans hO)

/-- **Case-2 Refutation of Title & Section 3.2 (`paper.md:2, 140`) in `Cslib.CostIsBigO`**:
`RAHMANI-SORT` does NOT satisfy `Cslib.CostIsBigO atTop (n log n)` for any step weights
charging positive cost to the shifting loop (`C₉ + C₁₀ + C₁₁ > 0`). -/
theorem not_costIsBigO_nlogn_rahmaniSort {w : RahmaniWeights}
    (hw : 0 < w.c9 + w.c10 + w.c11) :
    ¬ CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) List.length
        (fun a : List ℕ ↦ (rahmaniSortTime a).time.totalCost w) := by
  rintro ⟨f, _, _, hO, hb⟩
  apply not_isBigO_nlogn_rahmaniSort_revInput hw
  refine IsBigO.trans ?_ hO
  refine IsBigO.of_bound 1 ?_
  filter_upwards with n
  have h1 := hb (revInput n)
  rw [revInput_length] at h1
  have hnonneg : 0 ≤ f n := le_trans (Nat.cast_nonneg _) h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg, one_mul]
  exact h1

/-- Even counting ONLY array shifts (`shiftWrite`), `RAHMANI-SORT` is NOT `O(n log n)`. -/
theorem not_costIsBigO_nlogn_rahmaniSort_shifts :
    ¬ CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) List.length
        (fun a : List ℕ ↦ (rahmaniSortTime a).time.shiftWrite) := by
  let w : RahmaniWeights :=
    { c1 := 0, c2 := 0, c3 := 0, c4 := 0, c5 := 0, c6 := 0,
      c7 := 0, c8 := 0, c9 := 0, c10 := 1, c11 := 0, c12 := 0 }
  have heq : (fun a : List ℕ ↦ (rahmaniSortTime a).time.totalCost w) =
      (fun a : List ℕ ↦ (rahmaniSortTime a).time.shiftWrite) := by
    funext a
    simp [RahmaniStepCounts.totalCost_eq, w]
  rw [← heq]
  exact not_costIsBigO_nlogn_rahmaniSort (w := w) (by decide)

/-- Exact counterfactual `Tᵢ' = 1` cost on reverse-sorted arrays (`paper.md:369-371`):
since `ISEARCH` is never called on `revInput n`, replacing the shift loop with a unit-cost
insertion makes the reverse-sorted cost linear `Θ(n)` (hence `O(n)`). -/
theorem rahmaniSort_revInput_unitInsertCost_isTheta_linear {w : RahmaniWeights} (hw : w.Positive) :
    (fun n : ℕ ↦ ((rahmaniSortTime (revInput n)).time.unitInsertCost w : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [RahmaniWeights.positive_iff] at hw
  rcases hw with ⟨hc1, _, _, _, _, _, _, _, _, _, _, _⟩
  have hform : ∀ n : ℕ, 1 ≤ n →
      (rahmaniSortTime (revInput n)).time.unitInsertCost w =
        w.c1 * n + (w.c2 + w.c4 + w.c5 + w.c6 + w.c8 + w.c9 + w.c12) * (n - 1) := by
    intro n hn
    rw [rahmaniSortTime_eq_by,
      rahmaniSortByTime_of_pairwise_gt id (revInput_pairwise_gt n) (by simpa using hn)]
    simp only [RahmaniStepCounts.unitInsertCost_eq, revInput_length]
    ring
  constructor
  · refine IsBigO.of_bound
      ((w.c1 : ℝ) + w.c2 + w.c4 + w.c5 + w.c6 + w.c8 + w.c9 + w.c12) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hform n hn, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    push_cast
    nlinarith
  · refine IsBigO.of_bound (1 / (w.c1 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hform n hn, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hc1R : (0 : ℝ) < (w.c1 : ℝ) := by exact_mod_cast hc1
    have hle : (w.c1 : ℝ) * (n : ℝ) ≤
        ((w.c1 * n + (w.c2 + w.c4 + w.c5 + w.c6 + w.c8 + w.c9 + w.c12) * (n - 1) : ℕ) : ℝ) := by
      push_cast
      linarith [show (0 : ℝ) ≤
        ((w.c2 : ℝ) + w.c4 + w.c5 + w.c6 + w.c8 + w.c9 + w.c12) * ((n - 1 : ℕ) : ℝ) by positivity]
    calc (n : ℝ) = (1 / (w.c1 : ℝ)) * ((w.c1 : ℝ) * (n : ℝ)) := by field_simp
      _ ≤ (1 / (w.c1 : ℝ)) *
            ((w.c1 * n + (w.c2 + w.c4 + w.c5 + w.c6 + w.c8 + w.c9 + w.c12) * (n - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)

/-! ### Refining Section 4.4.2: `nearlyRevInput n` Strictly Exceeds `revInput n` for Large `n` -/

/-- Lower bound on `iSearchLoop` iterations when `a[0] < x < a[m]` for all `1 ≤ m < upper`:
satisfies `upper + 2 ≤ 2 ^ (iters + 1)`, hence `Nat.log 2 upper - 1 ≤ iters`. -/
private theorem iSearchLoop_iters_ge_of_second_slot {a : List ℕ} {x : ℕ}
    {upper : ℕ} (hup : upper ≤ a.length) (hup1 : 1 ≤ upper)
    (h0 : a[0]'(by omega) < x)
    (hgt : ∀ (m : ℕ), 1 ≤ m → (hm : m < upper) → x < a[m]'(by omega)) :
    upper + 2 ≤ 2 ^ ((iSearchLoop id a x 1 upper (le_refl 1) hup).time.isearchIters + 1) := by
  induction upper using Nat.strong_induction_on with
  | ind u ih =>
    rw [iSearchLoop_of_le id a x (le_refl 1) hup hup1]
    dsimp only
    by_cases hu1 : u = 1
    · subst hu1
      have hne : ¬ x = a[0] := ne_of_gt h0
      have hnl : ¬ x < a[0] := not_lt_of_gt h0
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.sub_self, id_eq, hne, ↓reduceIte, hnl,
        TimeM.time_bind, TimeM.time_tick]
      rw [iSearchLoop_of_gt id a x (by omega) hup (by omega)]
      simp
    · by_cases hu2 : u = 2
      · subst hu2
        have hne : ¬ x = a[0] := ne_of_gt h0
        have hnl : ¬ x < a[0] := not_lt_of_gt h0
        simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.sub_self, id_eq, hne, ↓reduceIte, hnl,
          TimeM.time_bind, TimeM.time_tick]
        rw [iSearchLoop_of_le id a x (by decide) hup (by decide)]
        dsimp only
        have h1 : x < a[1]'(by omega) := hgt 1 (le_refl 1) (by omega)
        have hne1 : ¬ x = a[1]'(by omega) := ne_of_lt h1
        simp only [Nat.reduceAdd, Nat.reduceDiv, id_eq, hne1, ↓reduceIte, h1,
          TimeM.time_bind, TimeM.time_tick]
        rw [iSearchLoop_of_gt id a x (by decide) (by omega) (by decide)]
        simp
      · have hmid_ge2 : 2 ≤ (1 + u) / 2 := by omega
        have hmid_lt : (1 + u) / 2 - 1 < u := by omega
        have hmid_gt : x < a[(1 + u) / 2 - 1]'(by omega) := hgt _ (by omega) hmid_lt
        have hne : ¬ x = a[(1 + u) / 2 - 1]'(by omega) := ne_of_lt hmid_gt
        simp only [id_eq, hne, ↓reduceIte, hmid_gt, TimeM.time_bind, TimeM.time_tick,
          RahmaniStepCounts.add_isearchIters, RahmaniStepCounts.oneISearchIterNe_isearchIters]
        have hrec := ih ((1 + u) / 2 - 1) (by omega) (by omega) (by omega) h0
          (fun m hm1 hmu ↦ hgt m hm1 (by omega))
        have hexp : 1 + (iSearchLoop id a x 1 ((1 + u) / 2 - 1) (le_refl 1)
            (by omega)).time.isearchIters + 1 =
            ((iSearchLoop id a x 1 ((1 + u) / 2 - 1) (le_refl 1)
              (by omega)).time.isearchIters + 1) + 1 := by omega
        rw [hexp, pow_succ']
        omega

/-- Helper: `nearlyRevInput n` has exact structure `[0, n-1, n-2, …, 1]`, is `Nodup`,
and has `inversionCount = (n - 1) * (n - 2) / 2`. -/
private theorem nearlyRevInput_nodup_and_inversions (n : ℕ) :
    (nearlyRevInput n).Nodup ∧ inversionCount (nearlyRevInput n) = (n - 1) * (n - 2) / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have htail_gt : ((List.range m).reverse.map (· + 1)).Pairwise (· > ·) := by
      rw [List.pairwise_map]
      exact (List.pairwise_reverse.mpr List.pairwise_lt_range).imp
        (fun h ↦ Nat.add_lt_add_right h 1)
    have htail_nd : ((List.range m).reverse.map (· + 1)).Nodup :=
      htail_gt.imp fun h ↦ ne_of_gt h
    have h0_nmem : (0 : ℕ) ∉ (List.range m).reverse.map (· + 1) := by
      simp
    rw [nearlyRevInput_succ]
    refine ⟨List.nodup_cons.mpr ⟨h0_nmem, htail_nd⟩, ?_⟩
    simp only [inversionCount_cons, Nat.add_sub_cancel]
    have hzero : ((List.range m).reverse.map (· + 1)).countP (fun y ↦ decide (y < 0)) = 0 := by
      rw [List.countP_eq_zero]
      intro y _
      simp
    rw [hzero, zero_add, inversionCount_of_pairwise_gt htail_gt]
    simp

private theorem rahmaniLoopBy_nearlyRev_iters {a : List ℕ} {i₀ : ℕ} (h1 : 1 ≤ i₀)
    (hle : i₀ ≤ a.length) (hi2 : 2 ≤ i₀)
    (hpref : (a.take i₀).Pairwise (· ≤ ·))
    (h0 : a[0]'(by omega) = 0)
    (h1gt : ∀ (m : ℕ), 1 ≤ m → (hm : m < i₀) → 0 < a[m]'(by omega))
    (hsuff : (a.drop i₀).Pairwise (· > ·))
    (hsuff_pos : ∀ (m : ℕ), i₀ ≤ m → (hm : m < a.length) → 0 < a[m]'hm)
    (hdom : ∀ (m : ℕ), i₀ ≤ m → (hm : m < a.length) → a[m]'hm < a[1]'(by omega)) :
    ∀ (t : ℕ), i₀ ≤ t → t ≤ a.length →
      (a.length - t) * (Nat.log 2 t - 1) ≤ (rahmaniLoopBy id a i₀ h1).time.isearchIters := by
  suffices h : ∀ d, a.length - i₀ = d →
      ∀ (t : ℕ), i₀ ≤ t → t ≤ a.length →
        (a.length - t) * (Nat.log 2 t - 1) ≤ (rahmaniLoopBy id a i₀ h1).time.isearchIters from
    h _ rfl
  intro d
  induction d generalizing a i₀ with
  | zero =>
    intro hd t hit hta
    have : a.length - t = 0 := by omega
    simp [this]
  | succ d ih =>
    intro hd t hit hta
    have hi : i₀ < a.length := by omega
    have h1_le : a[1]'(by omega) ≤ a[i₀ - 1]'(by omega) := by
      rcases eq_or_lt_of_le (show 1 ≤ i₀ - 1 by omega) with heq | hlt
      · have : a[1]'(by omega) = a[i₀ - 1]'(by omega) := by congr 1
        exact le_of_eq this
      · have h' := List.pairwise_iff_getElem.mp hpref 1 (i₀ - 1)
          (by simp; omega) (by simp; omega) hlt
        rw [List.getElem_take, List.getElem_take] at h'
        exact h'
    have hlt1 : a[i₀] < a[1]'(by omega) := hdom i₀ (le_refl i₀) hi
    have hlt_end : ¬ a[i₀ - 1] ≤ a[i₀] := not_le_of_gt (lt_of_lt_of_le hlt1 h1_le)
    have hpos : 0 < a[i₀] := hsuff_pos i₀ (le_refl i₀) hi
    have hnotfirst : ¬ a[i₀] ≤ a[0] := by omega
    rw [rahmaniLoopBy_of_lt id a h1 hi]
    have hstep_eq := rahmaniStepBy_of_mid id a h1 hi hlt_end hnotfirst
    have hstep_spec := rahmaniStepBy_spec id a h1 hi hpref
    set a' := (rahmaniStepBy id a i₀ h1 hi).ret
    have hlen' : a'.length = a.length := rahmaniStepBy_ret_length id a i₀ h1 hi
    have hsr_gt : ∀ (m : ℕ), 1 ≤ m → (hm : m < i₀) → a[i₀] < a[m]'(by omega) := by
      intro m hm1 hmi
      rcases eq_or_lt_of_le hm1 with rfl | hlt
      · exact hlt1
      · have h' := List.pairwise_iff_getElem.mp hpref 1 m (by simp; omega) (by simp; omega) hlt
        rw [List.getElem_take, List.getElem_take] at h'
        exact lt_of_lt_of_le hlt1 h'
    have hpow := iSearchLoop_iters_ge_of_second_slot (a := a) (x := a[i₀]) (upper := i₀)
      (by omega) h1 (by omega) hsr_gt
    have hit_ge : Nat.log 2 i₀ - 1 ≤
        (iSearchLoop id a a[i₀] 1 i₀ (le_refl 1) (by omega)).time.isearchIters := by
      have hlog_le : Nat.log 2 i₀ ≤ Nat.log 2 (2 ^ ((iSearchLoop id a a[i₀] 1 i₀ (le_refl 1)
          (by omega)).time.isearchIters + 1)) :=
        Nat.log_mono_right (by omega)
      rw [Nat.log_pow (by decide : 1 < 2)] at hlog_le
      omega
    have hsr_spec := iSearchLoop_spec id a a[i₀] (le_of_lt hi) hpref 1 i₀ (le_refl 1) (by omega)
      (le_refl i₀) (fun _ hm ↦ absurd hm (by omega)) (fun _ hm hmi ↦ absurd hm (by omega))
    rcases hsr_spec with ⟨hj1, hji, hL, hR, _⟩
    have hj1_eq : (iSearchLoop id a a[i₀] 1 i₀ (le_refl 1) (by omega)).ret = 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have hR0 := hR 0 (by omega) (by omega)
        simp only [id_eq] at hR0
        omega
      · have hle' := hL 1 (by omega) (by omega)
        simp only [id_eq] at hle'
        omega
    have ha'_splice : a' = ((shiftLoop a 1 i₀ hi).ret).set 1 a[i₀] := by
      have h1' : a' = ((shiftLoop a
          ((iSearchLoop id a a[i₀] 1 i₀ (le_refl 1) (by omega)).ret - 1) i₀ hi).ret).set
          ((iSearchLoop id a a[i₀] 1 i₀ (le_refl 1) (by omega)).ret - 1) a[i₀] := by
        simp [a', hstep_eq]
      rw [hj1_eq] at h1'
      simpa using h1'
    have ha'_0 : a'[0]'(by omega) = 0 := by
      simp only [ha'_splice, List.getElem_set_ne (by decide : 1 ≠ 0)]
      rw [shiftLoop_ret_getElem a 1 i₀ hi h1 0 (by omega)]
      simp [h0]
    have ha'_1 : a'[1]'(by omega) = a[i₀] := by
      simp only [ha'_splice, List.getElem_set_self]
    have ha'_pos : ∀ (m : ℕ), 1 ≤ m → (hm : m < i₀ + 1) → 0 < a'[m]'(by omega) := by
      intro m hm1 hmi
      by_cases hm1eq : m = 1
      · subst hm1eq; rw [ha'_1]; exact hpos
      · simp only [ha'_splice, List.getElem_set_ne (Ne.symm hm1eq)]
        rw [shiftLoop_ret_getElem a 1 i₀ hi h1 m (by omega)]
        rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        exact h1gt (m - 1) (by omega) (by omega)
    have ha'_drop : ∀ (m : ℕ), i₀ + 1 ≤ m → (hm : m < a'.length) → a'[m]'hm = a[m]'(by omega) := by
      intro m hm hml
      have hdrop_eq := congrArg (fun l ↦ l[m - (i₀ + 1)]?) hstep_spec.2.2
      simp only [List.getElem?_drop] at hdrop_eq
      have h1' : i₀ + 1 + (m - (i₀ + 1)) = m := by omega
      rw [h1', List.getElem?_eq_getElem hml, List.getElem?_eq_getElem (by omega)] at hdrop_eq
      exact Option.some.inj hdrop_eq
    have hsuff' : (a'.drop (i₀ + 1)).Pairwise (· > ·) := by
      rw [hstep_spec.2.2]
      have hdrop : a.drop i₀ = a[i₀] :: a.drop (i₀ + 1) := List.drop_eq_getElem_cons hi
      rw [hdrop, List.pairwise_cons] at hsuff
      exact hsuff.2
    have hdom' : ∀ (m : ℕ), i₀ + 1 ≤ m → (hm : m < a'.length) → a'[m]'hm < a'[1]'(by omega) := by
      intro m hm hml
      rw [ha'_drop m hm hml, ha'_1]
      have hdrop : a.drop i₀ = a[i₀] :: a.drop (i₀ + 1) := List.drop_eq_getElem_cons hi
      rw [hdrop, List.pairwise_cons] at hsuff
      have hmem : a[m]'(by omega) ∈ a.drop (i₀ + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨m - (i₀ + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop]; congr 1; omega
      exact hsuff.1 _ hmem
    have hstep_it : (iSearchLoop id a a[i₀] 1 i₀ (le_refl 1) (by omega)).time.isearchIters ≤
        (rahmaniStepBy id a i₀ h1 hi).time.isearchIters := by
      rw [hstep_eq]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, id_eq]
      rw [shiftLoop_time a _ i₀ hi (by omega)]
      simp
    simp only [TimeM.time_bind, TimeM.time_tick, RahmaniStepCounts.add_isearchIters]
    rcases eq_or_lt_of_le hit with rfl | hlt_t
    · have hrec := ih (a := a') (i₀ := i₀ + 1) (by omega) (by omega) (by omega) hstep_spec.2.1
        ha'_0 ha'_pos hsuff'
        (fun m hm hml ↦ by rw [ha'_drop m hm hml]; exact hsuff_pos m (by omega) (by omega))
        hdom' (by omega) (i₀ + 1) (le_refl _) (by omega)
      rw [hlen'] at hrec
      dsimp only [a'] at hrec
      have hlog_mono : Nat.log 2 i₀ - 1 ≤ Nat.log 2 (i₀ + 1) - 1 :=
        Nat.sub_le_sub_right (Nat.log_mono_right (by omega)) 1
      have hmul : (a.length - (i₀ + 1)) * (Nat.log 2 i₀ - 1) ≤
          (a.length - (i₀ + 1)) * (Nat.log 2 (i₀ + 1) - 1) :=
        Nat.mul_le_mul_left _ hlog_mono
      have hsplit_d : (a.length - i₀) * (Nat.log 2 i₀ - 1) =
          (a.length - (i₀ + 1)) * (Nat.log 2 i₀ - 1) + (Nat.log 2 i₀ - 1) := by
        have hsub : a.length - i₀ = (a.length - (i₀ + 1)) + 1 := by omega
        rw [hsub]; ring
      omega
    · have hrec := ih (a := a') (i₀ := i₀ + 1) (by omega) (by omega) (by omega) hstep_spec.2.1
        ha'_0 ha'_pos hsuff'
        (fun m hm hml ↦ by rw [ha'_drop m hm hml]; exact hsuff_pos m (by omega) (by omega))
        hdom' (by omega) t (by omega) (by omega)
      rw [hlen'] at hrec
      dsimp only [a'] at hrec
      omega

/-- Refinement of Section 4.4.2 (`paper.md:365`): for any positive weights `w` (`0 < w.c7`),
the reverse-sorted array `revInput n` is NOT the global worst case of `RAHMANI-SORT` for
large `n`: `nearlyRevInput n` triggers `Ω(n log n)` `ISEARCH` iterations while losing only
`n - 1` shifts, strictly exceeding `revInput n` in total cost for all sufficiently large `n`. -/
theorem rahmaniSort_nearlyRevInput_exceeds_revInput {w : RahmaniWeights} (hw : w.Positive) :
    ∀ᶠ n : ℕ in atTop,
      (rahmaniSortTime (revInput n)).time.totalCost w <
        (rahmaniSortTime (nearlyRevInput n)).time.totalCost w := by
  rw [RahmaniWeights.positive_iff] at hw
  rcases hw with ⟨_, _, _, _, _, _, hc7, _, _, _, _, _⟩
  set K := w.c2 + w.c3 + w.c4 + w.c5 + w.c6 + w.c8 + 2 * w.c9 + w.c10 + w.c11 + w.c12
  refine eventually_atTop.mpr ⟨2 ^ (2 * K + 5), ?_⟩
  intro n hn
  have h2K : 4 ≤ 2 ^ (2 * K + 5) := by
    have : 2 ^ 2 ≤ 2 ^ (2 * K + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hn4 : 4 ≤ n := le_trans h2K hn
  have hnd_inv := nearlyRevInput_nodup_and_inversions n
  have hsw : (rahmaniSortTime (nearlyRevInput n)).time.shiftWrite = (n - 1) * (n - 2) / 2 := by
    rw [rahmaniSortTime_shiftWrite_eq_inversionCount hnd_inv.1, hnd_inv.2]
  have hinv_s := rahmaniSortByTime_invariants id (nearlyRevInput n) (by simp; omega)
  simp only [nearlyRevInput_length] at hinv_s
  rcases hinv_s with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, _, _, _⟩
  have hit_lb : (n - n / 2) * (Nat.log 2 (n / 2) - 1) ≤
      (rahmaniSortTime (nearlyRevInput n)).time.isearchIters := by
    cases hn_eq : n with
    | zero => omega
    | succ m =>
      have hm3 : 3 ≤ m := by omega
      have hlen : (nearlyRevInput (m + 1)).length = m + 1 := nearlyRevInput_length (m + 1)
      have ha0 : (nearlyRevInput (m + 1))[0]'(by omega) = 0 := by
        simp [nearlyRevInput_succ]
      have ha_get : ∀ (k : ℕ) (hk : k < m),
          (nearlyRevInput (m + 1))[k + 1]'(by omega) = m - k := by
        intro k hk
        simp only [nearlyRevInput_succ, List.getElem_cons_succ, List.getElem_map,
          List.getElem_reverse, List.length_range, List.getElem_range]
        omega
      have ha1 : (nearlyRevInput (m + 1))[1]'(by omega) = m := by simpa using ha_get 0 (by omega)
      rw [rahmaniSortTime_eq_by, rahmaniSortByTime_eq_loop]
      rw [rahmaniLoopBy_of_lt id (nearlyRevInput (m + 1)) (le_refl 1) (by omega)]
      have hle01 : (nearlyRevInput (m + 1))[0]'(by omega) ≤
          (nearlyRevInput (m + 1))[1]'(by omega) := by rw [ha0, ha1]; omega
      have hstep1 := rahmaniStepBy_of_le id (nearlyRevInput (m + 1)) (le_refl 1) (by omega) hle01
      have hret1 : (rahmaniStepBy id (nearlyRevInput (m + 1)) 1 (le_refl 1) (by omega)).ret =
          nearlyRevInput (m + 1) := by
        rw [hstep1]; simp
      simp only [TimeM.time_bind, TimeM.time_tick, hret1, RahmaniStepCounts.add_isearchIters]
      have hpref2 : ((nearlyRevInput (m + 1)).take 2).Pairwise (· ≤ ·) := by
        rw [List.pairwise_iff_getElem]
        intro p q hp hq hpq
        simp only [List.length_take, hlen] at hp hq
        have hp0 : p = 0 := by omega
        have hq1 : q = 1 := by omega
        subst hp0; subst hq1
        simp only [List.getElem_take]
        exact hle01
      have hsuff2 : ((nearlyRevInput (m + 1)).drop 2).Pairwise (· > ·) := by
        rw [List.pairwise_iff_getElem]
        intro p q hp hq hpq
        simp only [List.length_drop, hlen] at hp hq
        rw [List.getElem_drop, List.getElem_drop]
        have h1' := ha_get (p + 1) (by omega)
        have h2' := ha_get (q + 1) (by omega)
        have hp_eq : 2 + p = (p + 1) + 1 := by omega
        have hq_eq : 2 + q = (q + 1) + 1 := by omega
        simp only [hp_eq, hq_eq, h1', h2']
        omega
      have hpos2 : ∀ (k : ℕ), 2 ≤ k → (hk : k < (nearlyRevInput (m + 1)).length) →
          0 < (nearlyRevInput (m + 1))[k]'hk := by
        intro k hk2 hkl
        have hk_eq : k = (k - 1) + 1 := by omega
        have hg := ha_get (k - 1) (by omega)
        have hval : (nearlyRevInput (m + 1))[k]'hkl = m - (k - 1) := by
          simpa only [← hk_eq] using hg
        omega
      have hdom2 : ∀ (k : ℕ), 2 ≤ k → (hk : k < (nearlyRevInput (m + 1)).length) →
          (nearlyRevInput (m + 1))[k]'hk < (nearlyRevInput (m + 1))[1]'(by omega) := by
        intro k hk2 hkl
        have hk_eq : k = (k - 1) + 1 := by omega
        have hg := ha_get (k - 1) (by omega)
        have hval : (nearlyRevInput (m + 1))[k]'hkl = m - (k - 1) := by
          simpa only [← hk_eq] using hg
        rw [hval, ha1]
        omega
      have h1gt2 : ∀ (k : ℕ), 1 ≤ k → (hk : k < 2) →
          0 < (nearlyRevInput (m + 1))[k]'(by omega) := by
        intro k hk1 hk2
        have : k = 1 := by omega
        subst this; rw [ha1]; omega
      have hlb := rahmaniLoopBy_nearlyRev_iters (a := nearlyRevInput (m + 1)) (i₀ := 2)
        (by decide) (by omega) (le_refl 2) hpref2 ha0 h1gt2 hsuff2 hpos2 hdom2
        ((m + 1) / 2) (by omega) (by omega)
      rw [hlen] at hlb
      exact le_trans hlb (Nat.le_add_left _ _)
  have hlog_ge : 2 * K + 3 ≤ Nat.log 2 (n / 2) - 1 := by
    have hpow_le : 2 ^ (2 * K + 4) ≤ n / 2 := by
      have : 2 ^ (2 * K + 5) = 2 * 2 ^ (2 * K + 4) := by rw [pow_succ']
      omega
    have hlog := Nat.log_mono_right (b := 2) hpow_le
    rw [Nat.log_pow (by decide : 1 < 2)] at hlog
    omega
  have htri_diff : n * (n - 1) / 2 = (n - 1) * (n - 2) / 2 + (n - 1) := by
    have h := nat_tri_step (n - 1)
    have h1' : n - 1 + 1 = n := by omega
    have h2' : n - 1 - 1 = n - 2 := by omega
    rw [h1', h2'] at h
    have hcomm : n * (n - 1) = (n - 1) * n := mul_comm _ _
    omega
  have hwt_rev : n * (n + 1) / 2 - 1 = n * (n - 1) / 2 + (n - 1) := by
    have h := nat_tri_step n
    have hcomm : n * (n + 1) = (n + 1) * n := mul_comm _ _
    have hge : 1 ≤ n * (n + 1) / 2 := by
      have : 2 ≤ n * (n + 1) :=
        le_trans (by decide : 2 ≤ 4 * 1) (Nat.mul_le_mul hn4 (by omega))
      omega
    omega
  rw [rahmaniSortTime_revInput_totalCost w (by omega), hwt_rev, htri_diff]
  rw [rahmaniSortTime_eq_by, RahmaniStepCounts.totalCost_eq]
  rw [rahmaniSortTime_eq_by] at hsw hit_lb
  have hhalf_ge : n ≤ 2 * (n - n / 2) := by omega
  have hit_big :
      K * n + 1 ≤ w.c7 * (rahmaniSortByTime id (nearlyRevInput n)).time.isearchIters := by
    have h1 : (n - n / 2) * (2 * K + 3) ≤
        (rahmaniSortByTime id (nearlyRevInput n)).time.isearchIters :=
      le_trans (Nat.mul_le_mul_left _ hlog_ge) hit_lb
    have h2 : K * n + 1 ≤ (n - n / 2) * (2 * K + 3) := by
      have hm1 : K * n ≤ K * (2 * (n - n / 2)) := Nat.mul_le_mul_left K hhalf_ge
      have hm2 : 2 * K * (n - n / 2) = K * (2 * (n - n / 2)) := by ring
      have hm3 : (n - n / 2) * (2 * K + 3) = 2 * K * (n - n / 2) + 3 * (n - n / 2) := by ring
      omega
    have h3 : (n - n / 2) * (2 * K + 3) ≤
        w.c7 * (rahmaniSortByTime id (nearlyRevInput n)).time.isearchIters :=
      le_trans h1 (Nat.le_mul_of_pos_left _ hc7)
    omega
  have hK_le :
      (w.c2 + w.c4 + w.c5 + w.c6 + w.c8 + w.c12) * (n - 1) +
        w.c9 * (2 * (n - 1)) + (w.c10 + w.c11) * (n - 1) ≤ K * n := by
    have hKn : (w.c2 + w.c4 + w.c5 + w.c6 + w.c8 + 2 * w.c9 + w.c10 + w.c11 + w.c12) * (n - 1) ≤
        K * n := by
      apply Nat.mul_le_mul
      · dsimp only [K]; omega
      · omega
    linarith
  have hrev_le :
      w.c1 * n + (w.c2 + w.c4 + w.c5 + w.c6 + w.c8 + w.c12) * (n - 1) +
        w.c9 * ((n - 1) * (n - 2) / 2 + (n - 1) + (n - 1)) +
        (w.c10 + w.c11) * ((n - 1) * (n - 2) / 2 + (n - 1)) ≤
      w.c1 * n + (w.c9 + w.c10 + w.c11) * ((n - 1) * (n - 2) / 2) + K * n := by
    linarith
  have hnear_ge :
      w.c1 * n + (w.c9 + w.c10 + w.c11) * ((n - 1) * (n - 2) / 2) + (K * n + 1) ≤
      w.c1 * (rahmaniSortByTime id (nearlyRevInput n)).time.forTest +
        w.c2 * (rahmaniSortByTime id (nearlyRevInput n)).time.checkEnd +
        w.c3 * (rahmaniSortByTime id (nearlyRevInput n)).time.contBranch +
        w.c4 * (rahmaniSortByTime id (nearlyRevInput n)).time.loadKey +
        w.c5 * (rahmaniSortByTime id (nearlyRevInput n)).time.checkStart +
        w.c6 * (rahmaniSortByTime id (nearlyRevInput n)).time.setFirst +
        w.c7 * (rahmaniSortByTime id (nearlyRevInput n)).time.isearchIters +
        w.c8 * (rahmaniSortByTime id (nearlyRevInput n)).time.initShift +
        w.c9 * (rahmaniSortByTime id (nearlyRevInput n)).time.whileTest +
        w.c10 * (rahmaniSortByTime id (nearlyRevInput n)).time.shiftWrite +
        w.c11 * (rahmaniSortByTime id (nearlyRevInput n)).time.shiftDec +
        w.c12 * (rahmaniSortByTime id (nearlyRevInput n)).time.placeKey := by
    have hwt_ge : w.c9 * ((n - 1) * (n - 2) / 2) ≤
        w.c9 * (rahmaniSortByTime id (nearlyRevInput n)).time.whileTest :=
      Nat.mul_le_mul_left _ (by omega)
    have hdist : (w.c9 + w.c10 + w.c11) * ((n - 1) * (n - 2) / 2) =
        w.c9 * ((n - 1) * (n - 2) / 2) + w.c10 * ((n - 1) * (n - 2) / 2) +
          w.c11 * ((n - 1) * (n - 2) / 2) := by ring
    rw [s1, s9, hsw]
    omega
  omega

end Papers.arxiv_2402_19107

end
