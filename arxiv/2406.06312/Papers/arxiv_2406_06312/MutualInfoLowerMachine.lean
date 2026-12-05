module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2406_06312.MutualInfoModeStage

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# 3-Mode Joint-Entropy Reduction Machine and State-Count Bounds

Constructs the 3-mode finite-state joint-entropy estimator `threeModeJointEstimator` from a
black-box mutual-information estimator `estMI : MutualInfoEstimator S_mi n m` (Section 5.2,
`EntropyPaper.tex` lines 796–831) of Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **Thresholds & state counts**: `psiC_two_le_of_pow`, `threeModeStates`,
  `threeModeThresholdConst`, `threeModeStates_pos`, `threeModeMode1_le`, `threeModeMode2_le`,
  `threeModeMode3_le`.
- **3-mode reduction machine**: `modeStateEquiv`, `threeModeTuplePMF`,
  `threeModeJointMachine`, `threeModeEstimate`, `threeModeJointEstimator`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Finite-`n` Threshold for `ψ_2(n)` and 3-Mode State-Count Bounds -/

section ThresholdsAndCounts

private lemma logb_two_le_self_of_nonneg' {x : ℝ} (hx : 0 ≤ x) : Real.logb 2 x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · by_cases hx1 : x < 1
    · exact (Real.logb_neg one_lt_two hx_pos hx1).le.trans hx
    · have h1x : 1 ≤ x := not_lt.mp hx1
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hdiv : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hx_pos.ne' (by norm_num)] at hdiv
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      nlinarith

/-- For `2 ^ 200 ≤ n`, the finite-alphabet bias at `c = 2`, `β = 1 / 600` satisfies
`10^{-5} + ψ_2(n) + 1 / 600 ≤ 1 / 300`. -/
lemma psiC_two_le_of_pow {n : ℕ} (hn : 2 ^ 200 ≤ n) :
    (10 : ℝ) ^ (-5 : ℤ) + psiC 2 n + (1 / 600 : ℝ) ≤ 1 / 300 := by
  have h200_le : (2 : ℝ) ^ (200 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hL_ge : 200 ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity) h200_le
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat] at h
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have he1 : Real.exp 1 + 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hT1 : (Real.exp 1 + 1) * (n : ℝ) ^ (-(2 - 1 : ℝ) + morrisV n 2 1) ≤ 1 / 10000 := by
    have h4L : 4 / Real.logb 2 (n : ℝ) ≤ (1 / 7 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hL_pos]; nlinarith
    have hsqrt : Real.sqrt (2 * 2 * (1 : ℝ) ^ 3 / Real.logb 2 (n : ℝ)) ≤ 1 / 7 := by
      have hmul : 2 * 2 * (1 : ℝ) ^ 3 / Real.logb 2 (n : ℝ) = 4 / Real.logb 2 (n : ℝ) := by ring
      rw [hmul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 7)]
      exact Real.sqrt_le_sqrt h4L
    have hinv : 1 / Real.logb 2 (n : ℝ) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hL_ge
    have hexp : -(2 - 1 : ℝ) + morrisV n 2 1 ≤ -3 / 4 := by
      rw [morrisV_def]; linarith
    have hrpow1 : (n : ℝ) ^ (-(2 - 1 : ℝ) + morrisV n 2 1) ≤ (n : ℝ) ^ (-3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
    have hrpow2 : (n : ℝ) ^ (-3 / 4 : ℝ) ≤ ((2 : ℝ) ^ (200 : ℕ)) ^ (-3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h200_le (by norm_num)
    have hrpow3 : ((2 : ℝ) ^ (200 : ℕ)) ^ (-3 / 4 : ℝ) = ((2 : ℝ) ^ (150 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) 200, ← Real.rpow_mul zero_le_two]
      have hexp_eq : ((200 : ℕ) : ℝ) * (-3 / 4 : ℝ) = -((150 : ℕ) : ℝ) := by norm_num
      rw [hexp_eq, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have hmul : (Real.exp 1 + 1) * (n : ℝ) ^ (-(2 - 1 : ℝ) + morrisV n 2 1) ≤
        4 * ((2 : ℝ) ^ (150 : ℕ))⁻¹ :=
      mul_le_mul he1 (hrpow1.trans (hrpow2.trans_eq hrpow3)) (by positivity) (by norm_num)
    exact hmul.trans (by norm_num)
  have hT2 : min 1 (psiCConst * (n : ℝ) ^ (-(2 - 1 : ℝ) / 2 + morrisV n 2 (1 / 2))) ≤
      1 / 10000 := by
    refine (min_le_right _ _).trans ?_
    have h2L_ge : 400 ≤ 2 * Real.logb 2 (n : ℝ) := by linarith
    have h2L_pos : 0 < 2 * Real.logb 2 (n : ℝ) := by linarith
    have h1L : 1 / (2 * Real.logb 2 (n : ℝ)) ≤ (1 / 20 : ℝ) ^ 2 := by
      rw [div_le_iff₀ h2L_pos]; nlinarith
    have hsqrt : Real.sqrt (2 * 2 * (1 / 2 : ℝ) ^ 3 / Real.logb 2 (n : ℝ)) ≤ 1 / 20 := by
      have hmul : 2 * 2 * (1 / 2 : ℝ) ^ 3 / Real.logb 2 (n : ℝ) =
          1 / (2 * Real.logb 2 (n : ℝ)) := by ring
      rw [hmul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      exact Real.sqrt_le_sqrt h1L
    have hinv : (1 / 2 : ℝ) / Real.logb 2 (n : ℝ) ≤ 1 / 400 := by
      rw [div_le_iff₀ hL_pos]; linarith
    have hexp : -(2 - 1 : ℝ) / 2 + morrisV n 2 (1 / 2) ≤ -2 / 5 := by
      rw [morrisV_def]; linarith
    have hrpow1 : (n : ℝ) ^ (-(2 - 1 : ℝ) / 2 + morrisV n 2 (1 / 2)) ≤ (n : ℝ) ^ (-2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
    have hrpow2 : (n : ℝ) ^ (-2 / 5 : ℝ) ≤ ((2 : ℝ) ^ (200 : ℕ)) ^ (-2 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h200_le (by norm_num)
    have hrpow3 : ((2 : ℝ) ^ (200 : ℕ)) ^ (-2 / 5 : ℝ) = ((2 : ℝ) ^ (80 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) 200, ← Real.rpow_mul zero_le_two]
      have hexp_eq : ((200 : ℕ) : ℝ) * (-2 / 5 : ℝ) = -((80 : ℕ) : ℝ) := by norm_num
      rw [hexp_eq, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    have hC : psiCConst ≤ 8 * 10 ^ 8 := by
      rw [psiCConst_def]; linarith
    have hmul : psiCConst * (n : ℝ) ^ (-(2 - 1 : ℝ) / 2 + morrisV n 2 (1 / 2)) ≤
        8 * 10 ^ 8 * ((2 : ℝ) ^ (80 : ℕ))⁻¹ :=
      mul_le_mul hC (hrpow1.trans (hrpow2.trans_eq hrpow3)) (by positivity) (by norm_num)
    exact hmul.trans (by norm_num)
  have hT3 : (n : ℝ) ^ (-(2 : ℝ)) *
      (100 * (2 * Real.logb 2 n + 2) / (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) ^ 2) ≤
      1 / 10000 := by
    have hn2_eq : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ (2 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn2_le : (n : ℝ) ^ (-(2 : ℝ)) ≤ 1 := by
      rw [hn2_eq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hn_ge1)
    have hden : (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) ^ 2 := by
      have : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) := by linarith
      nlinarith
    have hlog_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := logb_two_le_self_of_nonneg' hn_pos.le
    have hnum : 100 * (2 * Real.logb 2 (n : ℝ) + 2) ≤ 300 * (n : ℝ) := by linarith
    have hdiv : 100 * (2 * Real.logb 2 (n : ℝ) + 2) /
          (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) ^ 2 ≤ 1200 * (n : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      calc 100 * (2 * Real.logb 2 (n : ℝ) + 2) ≤ 300 * (n : ℝ) := hnum
        _ = 1200 * (n : ℝ) * (1 / 4 : ℝ) := by ring
        _ ≤ 1200 * (n : ℝ) * (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    have hmul : (n : ℝ) ^ (-(2 : ℝ)) *
          (100 * (2 * Real.logb 2 (n : ℝ) + 2) /
            (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) ^ 2) ≤ 1200 * (n : ℝ)⁻¹ := by
      calc (n : ℝ) ^ (-(2 : ℝ)) *
            (100 * (2 * Real.logb 2 (n : ℝ) + 2) /
              (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-(2 : ℝ))) ^ 2)
          ≤ ((n : ℝ) ^ (2 : ℕ))⁻¹ * (1200 * (n : ℝ)) :=
              mul_le_mul (le_of_eq hn2_eq) hdiv (by positivity) (by positivity)
        _ = 1200 * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    have hinv : (n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (200 : ℕ))⁻¹ := inv_anti₀ (by positivity) h200_le
    exact hmul.trans ((mul_le_mul_of_nonneg_left hinv (by norm_num)).trans (by norm_num))
  rw [psiC_def]
  have h10 : (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 := by norm_num
  linarith

/-- Total state count of the 3-mode joint-entropy reduction machine:
`S_total = M_{r,n} S_n + S_{b,n} M_{r,m} S_m + S_{b,n} S_{b,m} S_mi`. -/
def threeModeStates (n m : ℕ) (δ_m : ℝ) (S_mi : ℕ) : ℕ :=
  modeRunClockStates n 2 (1 / 600) δ_m * entTotalStates n 2 (1 / 600) δ_m +
    (entBiasStates (clockStates n 2) (1 / 600) δ_m *
      (modeRunClockStates m 2 (1 / 600) δ_m * entTotalStates m 2 (1 / 600) δ_m) +
    entBiasStates (clockStates n 2) (1 / 600) δ_m *
      (entBiasStates (clockStates m 2) (1 / 600) δ_m * S_mi))

lemma threeModeStates_def (n m : ℕ) (δ_m : ℝ) (S_mi : ℕ) :
    threeModeStates n m δ_m S_mi =
      modeRunClockStates n 2 (1 / 600) δ_m * entTotalStates n 2 (1 / 600) δ_m +
        (entBiasStates (clockStates n 2) (1 / 600) δ_m *
          (modeRunClockStates m 2 (1 / 600) δ_m * entTotalStates m 2 (1 / 600) δ_m) +
        entBiasStates (clockStates n 2) (1 / 600) δ_m *
          (entBiasStates (clockStates m 2) (1 / 600) δ_m * S_mi)) := by
  rfl

lemma threeModeStates_pos {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (δ_m : ℝ) (S_mi : ℕ) :
    0 < threeModeStates n m δ_m S_mi := by
  rw [threeModeStates_def]
  have hMr := three_le_modeRunClockStates n 2 (1 / 600) δ_m
  have hEn := entTotalStates_pos hn (c := 2) (β := 1 / 600) (δ := δ_m) (by norm_num)
  have hpos : 0 < modeRunClockStates n 2 (1 / 600) δ_m * entTotalStates n 2 (1 / 600) δ_m :=
    Nat.mul_pos (by omega) hEn
  omega

/-- Explicit `δ`-dependent constant in the non-asymptotic threshold hypotheses of Theorem 2
(`thm_mutual_lower`). -/
def threeModeThresholdConst (δ : ℝ) : ℝ :=
  let δ_m := (1 / 2 - δ) / 8
  10 * stageBiasConst δ_m * stageClockConst δ_m * stageTotalConst δ_m

lemma threeModeThresholdConst_def (δ : ℝ) :
    threeModeThresholdConst δ =
      10 * stageBiasConst ((1 / 2 - δ) / 8) * stageClockConst ((1 / 2 - δ) / 8) *
        stageTotalConst ((1 / 2 - δ) / 8) := by
  rfl

lemma threeModeThresholdConst_pos {δ : ℝ} (hδ : δ < 1 / 2) :
    0 < threeModeThresholdConst δ := by
  have hδm : 0 < (1 / 2 - δ) / 8 := by linarith
  rw [threeModeThresholdConst_def]
  have hb := stageBiasConst_ge_two hδm
  have hc := stageClockConst_pos ((1 / 2 - δ) / 8)
  have ht := stageTotalConst_pos hδm
  positivity

lemma threeModeMode1_le {n m : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : δ < 1 / 2)
    (hm_ge : threeModeThresholdConst δ * (Real.logb 2 n) ^ 5 ≤ (m : ℝ)) :
    ((modeRunClockStates n 2 (1 / 600) ((1 / 2 - δ) / 8) *
        entTotalStates n 2 (1 / 600) ((1 / 2 - δ) / 8) : ℕ) : ℝ) ≤
      (1 / 10 : ℝ) * ((n : ℝ) * (m : ℝ)) := by
  let δ_m : ℝ := (1 / 2 - δ) / 8
  have hδm : 0 < δ_m := by dsimp only [δ_m]; linarith
  have hclk := modeRunClockStates_le hn hδm
  have htot := entTotalStates_two_le hn hδm
  have hclk_pos := stageClockConst_pos δ_m
  have htot_pos := stageTotalConst_pos hδm
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  have hb2 : 2 ≤ stageBiasConst δ_m := stageBiasConst_ge_two hδm
  have hconst : 10 * stageClockConst δ_m * stageTotalConst δ_m ≤ threeModeThresholdConst δ := by
    rw [threeModeThresholdConst_def]
    have hnn : 0 ≤ 10 * stageClockConst δ_m * stageTotalConst δ_m := by positivity
    nlinarith
  have hmul : (modeRunClockStates n 2 (1 / 600) δ_m : ℝ) *
        (entTotalStates n 2 (1 / 600) δ_m : ℝ) ≤
      (stageClockConst δ_m * stageTotalConst δ_m) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 5 := by
    calc (modeRunClockStates n 2 (1 / 600) δ_m : ℝ) * (entTotalStates n 2 (1 / 600) δ_m : ℝ)
        ≤ (stageClockConst δ_m * Real.logb 2 n) *
            (stageTotalConst δ_m * (n : ℝ) * (Real.logb 2 n) ^ 4) :=
          mul_le_mul hclk htot (Nat.cast_nonneg _) (by positivity)
      _ = (stageClockConst δ_m * stageTotalConst δ_m) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 5 := by
          ring
  push_cast
  calc (modeRunClockStates n 2 (1 / 600) δ_m : ℝ) * (entTotalStates n 2 (1 / 600) δ_m : ℝ)
      ≤ (stageClockConst δ_m * stageTotalConst δ_m) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 5 := hmul
    _ ≤ ((1 / 10 : ℝ) * threeModeThresholdConst δ) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 5 := by
        have h1 : stageClockConst δ_m * stageTotalConst δ_m ≤
            (1 / 10 : ℝ) * threeModeThresholdConst δ := by linarith
        gcongr
    _ = (1 / 10 : ℝ) * (n : ℝ) * (threeModeThresholdConst δ * (Real.logb 2 (n : ℝ)) ^ 5) := by
        ring
    _ ≤ (1 / 10 : ℝ) * (n : ℝ) * (m : ℝ) := by gcongr
    _ = (1 / 10 : ℝ) * ((n : ℝ) * (m : ℝ)) := by ring

lemma threeModeMode2_le {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ : ℝ} (hδ : δ < 1 / 2)
    (hn_ge : threeModeThresholdConst δ * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 ≤ (n : ℝ)) :
    ((entBiasStates (clockStates n 2) (1 / 600) ((1 / 2 - δ) / 8) *
        (modeRunClockStates m 2 (1 / 600) ((1 / 2 - δ) / 8) *
          entTotalStates m 2 (1 / 600) ((1 / 2 - δ) / 8)) : ℕ) : ℝ) ≤
      (1 / 10 : ℝ) * ((n : ℝ) * (m : ℝ)) := by
  let δ_m : ℝ := (1 / 2 - δ) / 8
  have hδm : 0 < δ_m := by dsimp only [δ_m]; linarith
  have hsb := entBiasStates_two_le hn hδm
  have hclk := modeRunClockStates_le hm hδm
  have htot := entTotalStates_two_le hm hδm
  have hsb_pos : 0 < stageBiasConst δ_m := by linarith [stageBiasConst_ge_two hδm]
  have hclk_pos := stageClockConst_pos δ_m
  have htot_pos := stageTotalConst_pos hδm
  have hln : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  have hlm : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ m))
  push_cast
  have h2 : (modeRunClockStates m 2 (1 / 600) δ_m : ℝ) *
        (entTotalStates m 2 (1 / 600) δ_m : ℝ) ≤
      (stageClockConst δ_m * stageTotalConst δ_m) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 5 := by
    calc (modeRunClockStates m 2 (1 / 600) δ_m : ℝ) * (entTotalStates m 2 (1 / 600) δ_m : ℝ)
        ≤ (stageClockConst δ_m * Real.logb 2 m) *
            (stageTotalConst δ_m * (m : ℝ) * (Real.logb 2 m) ^ 4) :=
          mul_le_mul hclk htot (Nat.cast_nonneg _) (by positivity)
      _ = (stageClockConst δ_m * stageTotalConst δ_m) * (m : ℝ) * (Real.logb 2 (m : ℝ)) ^ 5 := by
          ring
  have hprod : (entBiasStates (clockStates n 2) (1 / 600) δ_m : ℝ) *
        ((modeRunClockStates m 2 (1 / 600) δ_m : ℝ) *
          (entTotalStates m 2 (1 / 600) δ_m : ℝ)) ≤
      (1 / 10 : ℝ) * (threeModeThresholdConst δ *
        (Real.logb 2 (n : ℝ)) ^ 2 * (Real.logb 2 (m : ℝ)) ^ 5) * (m : ℝ) := by
    calc (entBiasStates (clockStates n 2) (1 / 600) δ_m : ℝ) *
          ((modeRunClockStates m 2 (1 / 600) δ_m : ℝ) *
            (entTotalStates m 2 (1 / 600) δ_m : ℝ))
        ≤ (stageBiasConst δ_m * (Real.logb 2 n) ^ 2) *
            ((stageClockConst δ_m * stageTotalConst δ_m) * (m : ℝ) * (Real.logb 2 m) ^ 5) :=
          mul_le_mul hsb h2 (by positivity) (by positivity)
      _ = (1 / 10 : ℝ) * (threeModeThresholdConst δ *
            (Real.logb 2 (n : ℝ)) ^ 2 * (Real.logb 2 (m : ℝ)) ^ 5) * (m : ℝ) := by
          rw [threeModeThresholdConst_def]; ring
  calc (entBiasStates (clockStates n 2) (1 / 600) δ_m : ℝ) *
        ((modeRunClockStates m 2 (1 / 600) δ_m : ℝ) *
          (entTotalStates m 2 (1 / 600) δ_m : ℝ))
      ≤ (1 / 10 : ℝ) * (threeModeThresholdConst δ *
          (Real.logb 2 (n : ℝ)) ^ 2 * (Real.logb 2 (m : ℝ)) ^ 5) * (m : ℝ) := hprod
    _ ≤ (1 / 10 : ℝ) * (n : ℝ) * (m : ℝ) := by gcongr
    _ = (1 / 10 : ℝ) * ((n : ℝ) * (m : ℝ)) := by ring

lemma threeModeMode3_le {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ : ℝ} (hδ : δ < 1 / 2) :
    ((entBiasStates (clockStates n 2) (1 / 600) ((1 / 2 - δ) / 8) *
        (entBiasStates (clockStates m 2) (1 / 600) ((1 / 2 - δ) / 8) * S_mi) : ℕ) : ℝ) ≤
      (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
        (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 * (S_mi : ℝ) := by
  let δ_m : ℝ := (1 / 2 - δ) / 8
  have hδm : 0 < δ_m := by dsimp only [δ_m]; linarith
  have hsb := stageBiasConst_ge_two hδm
  have hn_sb := entBiasStates_two_le hn hδm
  have hm_sb := entBiasStates_two_le hm hδm
  have hlm : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ m))
  push_cast
  calc (entBiasStates (clockStates n 2) (1 / 600) δ_m : ℝ) *
        ((entBiasStates (clockStates m 2) (1 / 600) δ_m : ℝ) * (S_mi : ℝ))
      ≤ (stageBiasConst δ_m * (Real.logb 2 n) ^ 2) *
          ((stageBiasConst δ_m * (Real.logb 2 m) ^ 2) * (S_mi : ℝ)) :=
        mul_le_mul hn_sb (mul_le_mul_of_nonneg_right hm_sb (Nat.cast_nonneg _))
          (by positivity) (by positivity)
    _ = (stageBiasConst δ_m) ^ 2 * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 * (S_mi : ℝ) := by
        ring

end ThresholdsAndCounts

/-! ### 2. 3-Mode Joint-Entropy Reduction Machine and Estimator -/

section ThreeModeMachine

/-- Canonical equivalence between the 3-mode disjoint sum state space and
`Fin (threeModeStates n m δ_m S_mi)`. -/
def modeStateEquiv (n m : ℕ) (δ_m : ℝ) (S_mi : ℕ) :
    (Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) ⊕
      ((Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))) ⊕
      (Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi)) ≃
      Fin (threeModeStates n m δ_m S_mi) :=
  let e1 : (Fin (modeRunClockStates n 2 (1 / 600) δ_m) ×
      Fin (entTotalStates n 2 (1 / 600) δ_m)) ≃
      Fin (modeRunClockStates n 2 (1 / 600) δ_m * entTotalStates n 2 (1 / 600) δ_m) :=
    finProdFinEquiv
  let e2 : (Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
      (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))) ≃
      Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m *
        (modeRunClockStates m 2 (1 / 600) δ_m * entTotalStates m 2 (1 / 600) δ_m)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let e3 : (Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
      Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi) ≃
      Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m *
        (entBiasStates (clockStates m 2) (1 / 600) δ_m * S_mi)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  (e1.sumCongr (e2.sumCongr e3)).trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    finSumFinEquiv)

/-- One-step Markov transition kernel on the 3-mode state space upon observing `k : Fin (n * m)`.
-/
def threeModeTuplePMF {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (estMI : MutualInfoEstimator S_mi n m)
    (st : (Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) ⊕
      ((Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))) ⊕
      (Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi)))
    (k : Fin (n * m)) :
    PMF ((Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) ⊕
      ((Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))) ⊕
      (Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi))) :=
  let z := finProdFinEquiv.symm k
  match st with
  | Sum.inl st1 =>
      (modeStageStepPMF hn hδm st1 z.1).map fun res ↦
        res.elim Sum.inl fun sb1 ↦ Sum.inr (Sum.inl (sb1, modeStageInit hm hδm))
  | Sum.inr (Sum.inl (sb1, st2)) =>
      (modeStageStepPMF hm hδm st2 z.2).map fun res ↦
        res.elim (fun st2' ↦ Sum.inr (Sum.inl (sb1, st2')))
          fun sb2 ↦ Sum.inr (Sum.inr (sb1, sb2, estMI.machine.init))
  | Sum.inr (Sum.inr (sb1, sb2, s_mi)) =>
      (estMI.machine.transition s_mi z).map fun s_mi' ↦ Sum.inr (Sum.inr (sb1, sb2, s_mi'))

lemma threeModeTuplePMF_inl {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (estMI : MutualInfoEstimator S_mi n m)
    (st1 : Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m))
    (k : Fin (n * m)) :
    threeModeTuplePMF hn hm hδm estMI (Sum.inl st1) k =
      (modeStageStepPMF hn hδm st1 (finProdFinEquiv.symm k).1).map fun res ↦
        res.elim Sum.inl fun sb1 ↦ Sum.inr (Sum.inl (sb1, modeStageInit hm hδm)) := by
  rfl

lemma threeModeTuplePMF_inr_inl {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m)
    (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (st2 : Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))
    (k : Fin (n * m)) :
    threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inl (sb1, st2))) k =
      (modeStageStepPMF hm hδm st2 (finProdFinEquiv.symm k).2).map fun res ↦
        res.elim (fun st2' ↦ Sum.inr (Sum.inl (sb1, st2')))
          fun sb2 ↦ Sum.inr (Sum.inr (sb1, sb2, estMI.machine.init)) := by
  rfl

lemma threeModeTuplePMF_inr_inr {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m)
    (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) (s_mi : Fin S_mi)
    (k : Fin (n * m)) :
    threeModeTuplePMF hn hm hδm estMI (Sum.inr (Sum.inr (sb1, sb2, s_mi))) k =
      (estMI.machine.transition s_mi (finProdFinEquiv.symm k)).map fun s_mi' ↦
        Sum.inr (Sum.inr (sb1, sb2, s_mi')) := by
  rfl

/-- Composite 3-mode finite-state machine over alphabet `Fin (n * m)` reducing joint entropy
estimation to a black-box mutual-information estimator `estMI`. -/
def threeModeJointMachine {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (estMI : MutualInfoEstimator S_mi n m) :
    FiniteStateMachine (threeModeStates n m δ_m S_mi) (Fin (n * m)) where
  init := modeStateEquiv n m δ_m S_mi (Sum.inl (modeStageInit hn hδm))
  transition s k :=
    (threeModeTuplePMF hn hm hδm estMI ((modeStateEquiv n m δ_m S_mi).symm s) k).map
      (modeStateEquiv n m δ_m S_mi)

lemma threeModeJointMachine_init {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) :
    (threeModeJointMachine hn hm hδm estMI).init =
      modeStateEquiv n m δ_m S_mi (Sum.inl (modeStageInit hn hδm)) := by
  rfl

lemma threeModeJointMachine_transition {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m)
    (s : Fin (threeModeStates n m δ_m S_mi)) (k : Fin (n * m)) :
    (threeModeJointMachine hn hm hδm estMI).transition s k =
      (threeModeTuplePMF hn hm hδm estMI ((modeStateEquiv n m δ_m S_mi).symm s) k).map
        (modeStateEquiv n m δ_m S_mi) := by
  rfl

/-- Clamped joint-entropy readout `Ĥ(X, Y) = Ĥ_1(X) + Ĥ_2(Y) - Î(X; Y)` in Mode 3 and `0` in
Modes 1 and 2. -/
def threeModeEstimate {n m S_mi : ℕ} (δ_m : ℝ) (estMI : MutualInfoEstimator S_mi n m)
    (st : (Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) ⊕
      ((Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))) ⊕
      (Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi))) : ℝ :=
  match st with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (sb1, sb2, s_mi)) =>
      let raw :=
        clampedEntEstimate n (clockStates n 2) (entBiasStates (clockStates n 2) (1 / 600) δ_m)
          sb1 +
        clampedEntEstimate m (clockStates m 2) (entBiasStates (clockStates m 2) (1 / 600) δ_m)
          sb2 -
        estMI.estimate s_mi
      max 0 (min (Real.logb 2 ((n * m : ℕ) : ℝ)) raw)

lemma threeModeEstimate_inr_inr {n m S_mi : ℕ} (δ_m : ℝ) (estMI : MutualInfoEstimator S_mi n m)
    (sb1 : Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m))
    (sb2 : Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m)) (s_mi : Fin S_mi) :
    threeModeEstimate δ_m estMI (Sum.inr (Sum.inr (sb1, sb2, s_mi))) =
      max 0 (min (Real.logb 2 ((n * m : ℕ) : ℝ))
        (clampedEntEstimate n (clockStates n 2)
            (entBiasStates (clockStates n 2) (1 / 600) δ_m) sb1 +
          clampedEntEstimate m (clockStates m 2)
            (entBiasStates (clockStates m 2) (1 / 600) δ_m) sb2 -
          estMI.estimate s_mi)) := by
  rfl

/-- Complete `EntropyEstimator` on `Fin (n * m)` obtained from the 3-mode reduction. -/
def threeModeJointEstimator {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ} (hδm : 0 < δ_m)
    (estMI : MutualInfoEstimator S_mi n m) :
    EntropyEstimator (threeModeStates n m δ_m S_mi) (n * m) where
  machine := threeModeJointMachine hn hm hδm estMI
  estimate s := threeModeEstimate δ_m estMI ((modeStateEquiv n m δ_m S_mi).symm s)
  estimate_mem s := by
    have hnm1 : 1 ≤ n * m := by nlinarith
    have hlog_nn : 0 ≤ Real.logb 2 ((n * m : ℕ) : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hnm1)
    rcases (modeStateEquiv n m δ_m S_mi).symm s with _ | (_ | ⟨sb1, sb2, s_mi⟩)
    · exact ⟨le_rfl, hlog_nn⟩
    · exact ⟨le_rfl, hlog_nn⟩
    · dsimp only [threeModeEstimate]
      exact ⟨le_max_left _ _, max_le hlog_nn (min_le_left _ _)⟩

lemma threeModeJointEstimator_machine {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m) :
    (threeModeJointEstimator hn hm hδm estMI).machine =
      threeModeJointMachine hn hm hδm estMI := by
  rfl

lemma threeModeJointEstimator_estimate_apply {n m S_mi : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {δ_m : ℝ}
    (hδm : 0 < δ_m) (estMI : MutualInfoEstimator S_mi n m)
    (st : (Fin (modeRunClockStates n 2 (1 / 600) δ_m) × Fin (entTotalStates n 2 (1 / 600) δ_m)) ⊕
      ((Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        (Fin (modeRunClockStates m 2 (1 / 600) δ_m) × Fin (entTotalStates m 2 (1 / 600) δ_m))) ⊕
      (Fin (entBiasStates (clockStates n 2) (1 / 600) δ_m) ×
        Fin (entBiasStates (clockStates m 2) (1 / 600) δ_m) × Fin S_mi))) :
    (threeModeJointEstimator hn hm hδm estMI).estimate (modeStateEquiv n m δ_m S_mi st) =
      threeModeEstimate δ_m estMI st := by
  dsimp only [threeModeJointEstimator]
  rw [Equiv.symm_apply_apply]

end ThreeModeMachine

end Papers.arxiv_2406_06312

end
