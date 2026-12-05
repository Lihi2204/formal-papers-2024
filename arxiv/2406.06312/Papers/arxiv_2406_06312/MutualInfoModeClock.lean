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

public import Papers.arxiv_2406_06312.EntropyUpperBound
public import Papers.arxiv_2406_06312.MutualInfoRenewalPrep

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Run-Clock Sizing, Tail Bounds, and Absorbing Clock Kernel for 3-Mode Reduction

Supporting primitives for the 3-mode lower bound reduction in Section 5.2 (`L796–831`) of
Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`):

- **Mode run-clock state count (`modeRunClockStates`)**: Morris clock of `O_δ(log log n)` states
  whose running time reaches `entSampleEpochs n c β δ` with probability at least `1 - δ`
  (`prob_clockTime_lt_entSampleEpochs`), together with explicit polylogarithmic bounds at `c = 2`,
  `β = 1 / 600` (`entBiasStates_two_le`, `entTotalStates_two_le`, `modeRunClockStates_le`).
- **Stage clock step (`stageClkStep`)**: absorbing Morris clock transition kernel on
  `Option (Fin M_r)` matching `clkInitVec`, `clkStayKernel`, and `clkExitVec`, with
  `perronRoot < 1` and summable stay trajectories
  (`perronRoot_clkStayKernel_lt_one`, `summable_clkInitVec_pow`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Filter Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2406_06312

/-! ### 1. Run-Clock Parameters, Tail Bound, and Polylogarithmic Size Bounds -/

section ModeClockParams

/-- Morris run-clock state count `M_r` tuned so that `Pr(T_run < entSampleEpochs n c β δ) ≤ δ`. -/
def modeRunClockStates (n : ℕ) (c β δ : ℝ) : ℕ :=
  let k := entSampleEpochs n c β δ
  let ℓ := max 1 (Nat.clog 2 k)
  let d := max 1 (Nat.ceil (Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ))))
  ℓ + 1 + d

lemma modeRunClockStates_def (n : ℕ) (c β δ : ℝ) :
    modeRunClockStates n c β δ =
      max 1 (Nat.clog 2 (entSampleEpochs n c β δ)) + 1 +
        max 1 (Nat.ceil (Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ)))) := by
  rfl

lemma three_le_modeRunClockStates (n : ℕ) (c β δ : ℝ) :
    3 ≤ modeRunClockStates n c β δ := by
  rw [modeRunClockStates_def]
  have h1 : 1 ≤ max 1 (Nat.clog 2 (entSampleEpochs n c β δ)) := le_max_left _ _
  have h2 : 1 ≤ max 1 (Nat.ceil (Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ)))) := le_max_left _ _
  omega

/-- Morris clock lower-tail bound at `M_r = modeRunClockStates n c β δ`:
`Pr(N < entSampleEpochs n c β δ) ≤ δ`. -/
theorem prob_clockTime_lt_entSampleEpochs {n : ℕ} {c β δ : ℝ} (hδ : 0 < δ) :
    ∑' m : ℕ, (if m < entSampleEpochs n c β δ then
      (clockTimeDist (modeRunClockStates n c β δ) m).toReal else 0) ≤ δ := by
  set k := entSampleEpochs n c β δ
  set ℓ := max 1 (Nat.clog 2 k)
  set d := max 1 (Nat.ceil (Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ))))
  set M_r := modeRunClockStates n c β δ
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hM_eq : M_r = ℓ + 1 + d := modeRunClockStates_def n c β δ
  have hℓM : ℓ ≤ M_r - 1 := by omega
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have hk_nat : k ≤ 2 ^ ℓ :=
      (Nat.le_pow_clog one_lt_two k).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    exact_mod_cast hk_nat
  have htail := prob_clockTime_lt (M := M_r) hℓ1 hℓM hk_le
  have hsub : M_r - ℓ - 1 = d := by omega
  rw [hsub] at htail
  have hd_sq : 2 * Real.logb 2 (Real.exp 1 / δ) ≤ (d : ℝ) ^ 2 := by
    by_cases hlog : Real.logb 2 (Real.exp 1 / δ) ≤ 0
    · linarith [sq_nonneg (d : ℝ)]
    · have hlog_pos : 0 < 2 * Real.logb 2 (Real.exp 1 / δ) := by linarith
      have hsqrt_le : Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ)) ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      calc 2 * Real.logb 2 (Real.exp 1 / δ)
          = (Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ))) ^ 2 :=
            (Real.sq_sqrt hlog_pos.le).symm
        _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hexp_le : -(1 / 2 : ℝ) * (d : ℝ) ^ 2 ≤ -Real.logb 2 (Real.exp 1 / δ) := by linarith
  have hrpow_le : (2 : ℝ) ^ (-(1 / 2 : ℝ) * (d : ℝ) ^ 2) ≤ δ / Real.exp 1 := by
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ) * (d : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (-Real.logb 2 (Real.exp 1 / δ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 : ℝ) ^ Real.logb 2 (Real.exp 1 / δ))⁻¹ := Real.rpow_neg zero_le_two _
      _ = (Real.exp 1 / δ)⁻¹ := by
          rw [Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos (Real.exp_pos 1) hδ)]
      _ = δ / Real.exp 1 := inv_div _ _
  calc ∑' m : ℕ, (if m < k then (clockTimeDist M_r m).toReal else 0)
      ≤ Real.exp 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (d : ℝ) ^ 2) := htail
    _ ≤ Real.exp 1 * (δ / Real.exp 1) := mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos 1).le
    _ = δ := mul_div_cancel₀ δ (Real.exp_pos 1).ne'

/-- Explicit quadratic-log coefficient for `entBiasStates (clockStates n 2) (1 / 600) δ`. -/
def stageBiasConst (δ : ℝ) : ℝ :=
  23040000 / δ + 2

lemma stageBiasConst_def (δ : ℝ) : stageBiasConst δ = 23040000 / δ + 2 := by rfl

lemma stageBiasConst_ge_two {δ : ℝ} (hδ : 0 < δ) : 2 ≤ stageBiasConst δ := by
  rw [stageBiasConst_def]
  linarith [div_pos (by norm_num : (0 : ℝ) < 23040000) hδ]

/-- Explicit quartic-log coefficient for `entTotalStates n 2 (1 / 600) δ`. -/
def stageTotalConst (δ : ℝ) : ℝ :=
  737280000 / δ + 64

lemma stageTotalConst_def (δ : ℝ) : stageTotalConst δ = 737280000 / δ + 64 := by rfl

lemma stageTotalConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < stageTotalConst δ := by
  rw [stageTotalConst_def]; positivity

/-- Explicit logarithmic coefficient for `modeRunClockStates n 2 (1 / 600) δ`. -/
def stageClockConst (δ : ℝ) : ℝ :=
  let Ck := max 1 ((max 0 (Real.logb 2 (1 / δ)) + 1) * (8 * (stageBiasConst δ) ^ 2))
  let dBd := 1 + Real.sqrt (2 * max 0 (Real.logb 2 (Real.exp 1 / δ))) + 1
  Ck + 6 + dBd

lemma stageClockConst_def (δ : ℝ) :
    stageClockConst δ =
      max 1 ((max 0 (Real.logb 2 (1 / δ)) + 1) * (8 * (stageBiasConst δ) ^ 2)) + 6 +
        (1 + Real.sqrt (2 * max 0 (Real.logb 2 (Real.exp 1 / δ))) + 1) := by
  rfl

lemma stageClockConst_pos (δ : ℝ) : 0 < stageClockConst δ := by
  rw [stageClockConst_def]
  have h1 : (1 : ℝ) ≤ max 1 ((max 0 (Real.logb 2 (1 / δ)) + 1) * (8 * (stageBiasConst δ) ^ 2)) :=
    le_max_left _ _
  have h2 : 0 ≤ Real.sqrt (2 * max 0 (Real.logb 2 (Real.exp 1 / δ))) := Real.sqrt_nonneg _
  linarith

private lemma one_le_logb_two_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 (n : ℝ) := by
  rw [← Real.logb_self_eq_one one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn)

private lemma logb_two_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.logb 2 x ≤ x := by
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

private lemma nat_clog_two_le_logb_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := by
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have hclog_pos : 1 ≤ Nat.clog 2 k := by
      have h0 : 0 < Nat.clog 2 k := by
        rw [Nat.lt_clog_iff_pow_lt one_lt_two, pow_zero]; omega
      omega
    have hpow : (2 : ℝ) ^ (Nat.clog 2 k - 1) < (k : ℝ) := by
      have hnat : 2 ^ (Nat.clog 2 k - 1) < k := by
        rw [← Nat.lt_clog_iff_pow_lt one_lt_two]; omega
      exact_mod_cast hnat
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub hclog_pos, Nat.cast_one] at hlog
    linarith

lemma entBiasStates_two_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (entBiasStates (clockStates n 2) (1 / 600) δ : ℝ) ≤
      stageBiasConst δ * (Real.logb 2 n) ^ 2 := by
  have hlog1 : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn
  have hlog_sq : 1 ≤ (Real.logb 2 (n : ℝ)) ^ 2 := one_le_pow₀ hlog1
  have hM_le : (clockStates n 2 : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) := by
    have h1 := clockStates_le_logb_add_two hn (by norm_num : (0 : ℝ) < 2)
    linarith
  have hSb := entBiasStates_le (clockStates n 2) (β := 1 / 600) hδ.le
  have hquad : 4 * (clockStates n 2 : ℝ) ^ 2 / ((1 / 600 : ℝ) ^ 2 * δ) ≤
      (23040000 / δ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
    have hsq : (clockStates n 2 : ℝ) ^ 2 ≤ 16 * (Real.logb 2 (n : ℝ)) ^ 2 := by
      calc (clockStates n 2 : ℝ) ^ 2
          ≤ (4 * Real.logb 2 (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 2
        _ = 16 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
    calc 4 * (clockStates n 2 : ℝ) ^ 2 / ((1 / 600 : ℝ) ^ 2 * δ)
        ≤ 4 * (16 * (Real.logb 2 (n : ℝ)) ^ 2) / ((1 / 600 : ℝ) ^ 2 * δ) := by gcongr
      _ = (23040000 / δ) * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
  rw [stageBiasConst_def]
  nlinarith

lemma entTotalStates_two_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (entTotalStates n 2 (1 / 600) δ : ℝ) ≤
      stageTotalConst δ * (n : ℝ) * (Real.logb 2 n) ^ 4 := by
  have hlog1 : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn
  have hlog4 : 1 ≤ (Real.logb 2 (n : ℝ)) ^ 4 := one_le_pow₀ hlog1
  have hlin : 2 * Real.logb 2 (n : ℝ) + 2 ≤ 4 * Real.logb 2 (n : ℝ) := by linarith
  have hpow4 : (2 * Real.logb 2 (n : ℝ) + 2) ^ 4 ≤ 256 * (Real.logb 2 (n : ℝ)) ^ 4 := by
    calc (2 * Real.logb 2 (n : ℝ) + 2) ^ 4
        ≤ (4 * Real.logb 2 (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hlin 4
      _ = 256 * (Real.logb 2 (n : ℝ)) ^ 4 := by ring
  have hpow2 : (2 * Real.logb 2 (n : ℝ) + 2) ^ 2 ≤ 16 * (Real.logb 2 (n : ℝ)) ^ 4 := by
    have hsq : (2 * Real.logb 2 (n : ℝ) + 2) ^ 2 ≤ 16 * (Real.logb 2 (n : ℝ)) ^ 2 := by
      calc (2 * Real.logb 2 (n : ℝ) + 2) ^ 2
          ≤ (4 * Real.logb 2 (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
        _ = 16 * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg (Real.logb 2 (n : ℝ))]
  have htot := entTotalStates_le hn (c := 2) (β := 1 / 600) (δ := δ)
    (by norm_num) (by norm_num) hδ
  have hinner :
      8 * (2 * Real.logb 2 (n : ℝ) + 2) ^ 4 / ((1 / 600 : ℝ) ^ 2 * δ) +
          4 * (2 * Real.logb 2 (n : ℝ) + 2) ^ 2 ≤
        stageTotalConst δ * (Real.logb 2 (n : ℝ)) ^ 4 := by
    have ht1 : 8 * (2 * Real.logb 2 (n : ℝ) + 2) ^ 4 / ((1 / 600 : ℝ) ^ 2 * δ) ≤
        (737280000 / δ) * (Real.logb 2 (n : ℝ)) ^ 4 := by
      calc 8 * (2 * Real.logb 2 (n : ℝ) + 2) ^ 4 / ((1 / 600 : ℝ) ^ 2 * δ)
          ≤ 8 * (256 * (Real.logb 2 (n : ℝ)) ^ 4) / ((1 / 600 : ℝ) ^ 2 * δ) := by gcongr
        _ = (737280000 / δ) * (Real.logb 2 (n : ℝ)) ^ 4 := by ring
    rw [stageTotalConst_def]
    linarith
  calc (entTotalStates n 2 (1 / 600) δ : ℝ)
      ≤ (n : ℝ) * (8 * (2 * Real.logb 2 (n : ℝ) + 2) ^ 4 / ((1 / 600 : ℝ) ^ 2 * δ) +
          4 * (2 * Real.logb 2 (n : ℝ) + 2) ^ 2) := htot
    _ ≤ (n : ℝ) * (stageTotalConst δ * (Real.logb 2 (n : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n)
    _ = stageTotalConst δ * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 4 := by ring

lemma modeRunClockStates_le {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (modeRunClockStates n 2 (1 / 600) δ : ℝ) ≤ stageClockConst δ * Real.logb 2 n := by
  have hlog1 : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
  set S_b := entBiasStates (clockStates n 2) (1 / 600) δ
  have hSb_le : (S_b : ℝ) ≤ stageBiasConst δ * (Real.logb 2 (n : ℝ)) ^ 2 :=
    entBiasStates_two_le hn hδ
  have hSb_nn : 0 ≤ (S_b : ℝ) := Nat.cast_nonneg S_b
  have hlogSb_le : Real.logb 2 (S_b : ℝ) ≤ stageBiasConst δ * (Real.logb 2 (n : ℝ)) ^ 2 :=
    (logb_two_le_self_of_nonneg hSb_nn).trans hSb_le
  set Lδ := max 0 (Real.logb 2 (1 / δ))
  set Ck := max 1 ((Lδ + 1) * (8 * (stageBiasConst δ) ^ 2))
  have hCk1 : 1 ≤ Ck := le_max_left _ _
  have hlog_ceil : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) ≤ Lδ + 1 := by
    by_cases h0 : Real.logb 2 (1 / δ) ≤ 0
    · have hc : Nat.ceil (Real.logb 2 (1 / δ)) = 0 := Nat.ceil_eq_zero.mpr h0
      simp only [hc, Nat.cast_zero]
      have : 0 ≤ Lδ := le_max_left _ _
      linarith
    · have hpos : 0 ≤ Real.logb 2 (1 / δ) := (not_le.mp h0).le
      exact (Nat.ceil_lt_add_one hpos).le.trans (by linarith [le_max_right 0 (Real.logb 2 (1 / δ))])
  set k := entSampleEpochs n 2 (1 / 600) δ
  have hk_pos : 1 ≤ k := entSampleEpochs_pos n 2 (1 / 600) δ
  have hk_le : (k : ℝ) ≤ Ck * (Real.logb 2 (n : ℝ)) ^ 4 := by
    have hM2 : 2 ≤ clockStates n 2 := clockStates_ge_two hn (by norm_num)
    have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega) (by norm_num) hδ
    have hlogSb_nn : 0 ≤ Real.logb 2 (S_b : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ S_b))
    have hSb_rhs_nn : 0 ≤ stageBiasConst δ * (Real.logb 2 (n : ℝ)) ^ 2 := by
      have := stageBiasConst_ge_two hδ; positivity
    have hfl : (Nat.floor (8 * (S_b : ℝ) * Real.logb 2 (S_b : ℝ)) : ℝ) ≤
        8 * (stageBiasConst δ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 4 := by
      calc (Nat.floor (8 * (S_b : ℝ) * Real.logb 2 (S_b : ℝ)) : ℝ)
          ≤ 8 * (S_b : ℝ) * Real.logb 2 (S_b : ℝ) := Nat.floor_le (by positivity)
        _ ≤ 8 * (stageBiasConst δ * (Real.logb 2 (n : ℝ)) ^ 2) *
              (stageBiasConst δ * (Real.logb 2 (n : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hSb_le (by norm_num))
              hlogSb_le hlogSb_nn (by positivity)
        _ = 8 * (stageBiasConst δ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 4 := by ring
    rw [show (k : ℝ) = max (1 : ℝ) ((Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) *
        (Nat.floor (8 * (S_b : ℝ) * Real.logb 2 (S_b : ℝ)) : ℝ)) by
      dsimp only [k]; rw [entSampleEpochs_def]; push_cast; rfl]
    refine max_le (by nlinarith [one_le_pow₀ hlog1 (n := 4)]) ?_
    calc (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) *
          (Nat.floor (8 * (S_b : ℝ) * Real.logb 2 (S_b : ℝ)) : ℝ)
        ≤ (Lδ + 1) * (8 * (stageBiasConst δ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 4) := by
          exact mul_le_mul hlog_ceil hfl (Nat.cast_nonneg _) (by positivity)
      _ = ((Lδ + 1) * (8 * (stageBiasConst δ) ^ 2)) * (Real.logb 2 (n : ℝ)) ^ 4 := by ring
      _ ≤ Ck * (Real.logb 2 (n : ℝ)) ^ 4 := by gcongr; exact le_max_right _ _
  have hclog_le : (Nat.clog 2 k : ℝ) ≤ Ck + 4 * Real.logb 2 (n : ℝ) + 1 := by
    have hlogk : Real.logb 2 (k : ℝ) ≤ Ck + 4 * Real.logb 2 (n : ℝ) := by
      have h1 : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (Ck * (Real.logb 2 (n : ℝ)) ^ 4) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hk_pos) hk_le
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h1
      push_cast at h1
      have hC : Real.logb 2 Ck ≤ Ck := logb_two_le_self_of_nonneg (by positivity)
      have hll : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
        logb_two_le_self_of_nonneg hlog_pos.le
      linarith
    linarith [nat_clog_two_le_logb_add_one hk_pos]
  have hℓ_le : ((max 1 (Nat.clog 2 k) : ℕ) : ℝ) ≤ Ck + 4 * Real.logb 2 (n : ℝ) + 1 := by
    push_cast
    exact max_le (by linarith) hclog_le
  set dBd : ℝ := 1 + Real.sqrt (2 * max 0 (Real.logb 2 (Real.exp 1 / δ))) + 1
  have hd_le :
      ((max 1 (Nat.ceil (Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ)))) : ℕ) : ℝ) ≤ dBd := by
    push_cast
    refine max_le (by
      dsimp [dBd]
      linarith [Real.sqrt_nonneg (2 * max 0 (Real.logb 2 (Real.exp 1 / δ)))]) ?_
    have hle : (Nat.ceil (Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ))) : ℝ) ≤
        Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ)) + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have hsq : Real.sqrt (2 * Real.logb 2 (Real.exp 1 / δ)) ≤
        Real.sqrt (2 * max 0 (Real.logb 2 (Real.exp 1 / δ))) :=
      Real.sqrt_le_sqrt (by linarith [le_max_right 0 (Real.logb 2 (Real.exp 1 / δ))])
    dsimp [dBd]
    linarith
  rw [modeRunClockStates_def, stageClockConst_def, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have h1 : 1 ≤ Real.logb 2 (n : ℝ) := hlog1
  have hd_nn : 0 ≤ dBd := by dsimp [dBd]; positivity
  nlinarith

end ModeClockParams

/-! ### 2. Absorbing Run-Clock Step and Resolvent Summability -/

section StageClockKernel

/-- Substochastic row-power contraction propagation: if `Q` is row-substochastic,
`0 < (Q ^ a) u v`, and `∑ w, (Q ^ b) v w < 1`, then `∑ w, (Q ^ (a + b)) u w < 1`. -/
lemma pow_add_rowSum_lt_one_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsRowSubstochastic) {a b : ℕ} {u v : ι}
    (huv : 0 < (Q ^ a) u v) (hrow : ∑ w : ι, (Q ^ b) v w < 1) :
    ∑ w : ι, (Q ^ (a + b)) u w < 1 := by
  have hmul_entry : ∀ w : ι, (Q ^ (a + b)) u w = ∑ z : ι, (Q ^ a) u z * (Q ^ b) z w := fun w ↦ by
    rw [pow_add, Matrix.mul_apply]
  simp_rw [hmul_entry]
  have hrew : ∑ w : ι, ∑ z : ι, (Q ^ a) u z * (Q ^ b) z w =
      ∑ z : ι, (Q ^ a) u z * ∑ w : ι, (Q ^ b) z w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrew]
  have hlt : ∑ z : ι, (Q ^ a) u z * ∑ w : ι, (Q ^ b) z w < ∑ z : ι, (Q ^ a) u z * 1 :=
    Finset.sum_lt_sum (fun z _ ↦ mul_le_mul_of_nonneg_left
      ((hQ.pow b).rowSum_le_one z) ((hQ.pow a).nonneg u z))
      ⟨v, Finset.mem_univ v, mul_lt_mul_of_pos_left hrow huv⟩
  simp only [mul_one] at hlt
  exact hlt.trans_le ((hQ.pow a).rowSum_le_one u)

/-- One epoch-boundary transition of the `M_r`-state Morris run-clock (`some r'` stays in the
stage; `none` terminates the stage). -/
def stageClkStep (M_r : ℕ) (hMr : 2 ≤ M_r) (r : Fin M_r) : PMF (Option (Fin M_r)) :=
  if r.val = 0 then
    (bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map fun adv ↦
      if adv then
        if h2 : 2 < M_r then some ⟨2, h2⟩ else none
      else some ⟨1, by omega⟩
  else
    let p_r : ℝ := (2 : ℝ) ^ (-(r.val : ℤ))
    have hp0 : 0 ≤ p_r := by positivity
    have hp1 : p_r ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    (bernoulliPMF p_r hp0 hp1).map fun adv ↦
      if adv then
        if hnext : r.val + 1 < M_r then some ⟨r.val + 1, hnext⟩ else none
      else some r

lemma stageClkStep_def (M_r : ℕ) (hMr : 2 ≤ M_r) (r : Fin M_r) :
    stageClkStep M_r hMr r =
      if r.val = 0 then
        (bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map fun adv ↦
          if adv then
            if h2 : 2 < M_r then some ⟨2, h2⟩ else none
          else some ⟨1, by omega⟩
      else
        let p_r : ℝ := (2 : ℝ) ^ (-(r.val : ℤ))
        (bernoulliPMF p_r (by positivity)
          (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))).map fun adv ↦
          if adv then
            if hnext : r.val + 1 < M_r then some ⟨r.val + 1, hnext⟩ else none
          else some r := by
  rfl

/-- Stay matrix of `stageClkStep` on `Fin M_r`. -/
def clkStageStay (M_r : ℕ) (r r' : Fin M_r) : ℝ :=
  if r.val = 0 then clkInitVec M_r r' else clkStayKernel M_r r r'

lemma clkStageStay_def (M_r : ℕ) (r r' : Fin M_r) :
    clkStageStay M_r r r' = if r.val = 0 then clkInitVec M_r r' else clkStayKernel M_r r r' := by
  rfl

/-- Exit probability vector of `stageClkStep` on `Fin M_r`. -/
def clkStageExit (M_r : ℕ) (r : Fin M_r) : ℝ :=
  if r.val = 0 then (if 2 < M_r then 0 else 1 / 2) else clkExitVec M_r r

lemma clkStageExit_def (M_r : ℕ) (r : Fin M_r) :
    clkStageExit M_r r =
      if r.val = 0 then (if 2 < M_r then 0 else 1 / 2) else clkExitVec M_r r := by
  rfl

private lemma bernoulli_map_toReal' {α : Type*} [DecidableEq α] (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (f : Bool → α) (y : α) :
    (((bernoulliPMF q hq0 hq1).map f) y).toReal =
      q * (if y = f true then 1 else 0) + (1 - q) * (if y = f false then 1 else 0) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  by_cases htf : f true = f false
  · by_cases h1 : y = f true
    · simp only [h1, htf, ↓reduceIte, mul_one]
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ true) (PMF.apply_ne_top _ false),
        bernoulliPMF_true_toReal, bernoulliPMF_false_toReal]
    · have h2 : y ≠ f false := fun h ↦ h1 (h.trans htf.symm)
      simp only [h1, h2, ↓reduceIte, add_zero, mul_zero, ENNReal.toReal_zero]
  · by_cases h1 : y = f true
    · simp only [h1, htf, ↓reduceIte, add_zero, mul_one, mul_zero]
      exact bernoulliPMF_true_toReal q hq0 hq1
    · by_cases h2 : y = f false
      · simp only [h2, Ne.symm htf, ↓reduceIte, zero_add, mul_one, mul_zero]
        exact bernoulliPMF_false_toReal q hq0 hq1
      · simp only [h1, h2, ↓reduceIte, add_zero, mul_zero, ENNReal.toReal_zero]

lemma stageClkStep_some_toReal {M_r : ℕ} (hMr : 2 ≤ M_r) (r r' : Fin M_r) :
    ((stageClkStep M_r hMr r) (some r')).toReal = clkStageStay M_r r r' := by
  rw [stageClkStep_def, clkStageStay_def]
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte]
    rw [bernoulli_map_toReal', clkInitVec_def]
    by_cases h2M : 2 < M_r
    · simp only [h2M, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Option.some.injEq, Fin.ext_iff]
      by_cases hr1 : r'.val = 1 <;> by_cases hr2 : r'.val = 2 <;> simp [hr1, hr2] <;> norm_num
    · simp only [h2M, ↓reduceDIte, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, mul_zero,
        zero_add, Option.some.injEq, Fin.ext_iff]
      by_cases hr1 : r'.val = 1
      · simp [hr1]; norm_num
      · simp [hr1]
  · simp only [hr0, ↓reduceIte]
    rw [bernoulli_map_toReal', clkStayKernel_apply]
    simp only [hr0, ↓reduceIte]
    by_cases hnext : r.val + 1 < M_r
    · simp only [hnext, ↓reduceDIte, Option.some.injEq]
      by_cases hrr' : r' = r <;> by_cases hstep : r' = ⟨r.val + 1, hnext⟩ <;>
        simp [hrr', hstep] <;> ring
    · simp only [hnext, ↓reduceDIte, reduceCtorEq, ↓reduceIte, mul_zero, zero_add,
        Option.some.injEq]
      by_cases hrr' : r' = r <;> simp [hrr', add_comm]

lemma stageClkStep_none_toReal {M_r : ℕ} (hMr : 2 ≤ M_r) (r : Fin M_r) :
    ((stageClkStep M_r hMr r) none).toReal = clkStageExit M_r r := by
  rw [stageClkStep_def, clkStageExit_def]
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte]
    rw [bernoulli_map_toReal']
    by_cases h2M : 2 < M_r <;> simp [h2M]
  · simp only [hr0, ↓reduceIte]
    rw [bernoulli_map_toReal', clkExitVec_def]
    by_cases hnext : r.val + 1 < M_r
    · have hne : r.val + 1 ≠ M_r := by omega
      simp [hnext, hne]
    · have heq : r.val + 1 = M_r := by have := r.isLt; omega
      simp [heq]

lemma clkStageExit_zero {M_r : ℕ} (hMr : 2 ≤ M_r) :
    clkStageExit M_r ⟨0, by omega⟩ = (clockTimeDist M_r 1).toReal := by
  rw [clkStageExit_def]
  simp only [↓reduceIte]
  by_cases h2M : 2 < M_r
  · simp only [h2M, ↓reduceIte]
    rw [clockTimeDist_eq_zero_of_lt (by omega : 1 < M_r - 1), ENNReal.toReal_zero]
  · have hMeq : M_r = 2 := by omega
    simp only [h2M, ↓reduceIte]
    subst hMeq
    rw [clockTimeDist_succ_toReal' (by omega : 1 ≤ 1) 0, inStageProb_def, Finset.sum_range_one,
      clockTimeDist_one, PMF.pure_apply]
    norm_num

lemma clkStageStay_zero_col {M_r : ℕ} (hMr : 1 ≤ M_r) (r : Fin M_r) :
    clkStageStay M_r r ⟨0, hMr⟩ = 0 := by
  rw [clkStageStay_def]
  by_cases hr0 : r.val = 0
  · simp [hr0, clkInitVec_def]
  · simp [hr0, clkStayKernel_apply_zero hMr r]

lemma clkStayKernel_nonneg (M_r : ℕ) (c c' : Fin M_r) : 0 ≤ clkStayKernel M_r c c' := by
  rw [clkStayKernel_apply]
  by_cases hc0 : c.val = 0
  · simp [hc0]
  · simp only [hc0, ↓reduceIte]
    have h2le : (2 : ℝ) ^ (-(c.val : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h1sub : 0 ≤ 1 - (2 : ℝ) ^ (-(c.val : ℤ)) := sub_nonneg.mpr h2le
    have h1 : 0 ≤ if c' = c then 1 - (2 : ℝ) ^ (-(c.val : ℤ)) else 0 := by
      split_ifs <;> [exact h1sub; exact le_rfl]
    have h2 : 0 ≤ if h : c.val + 1 < M_r then
        if c' = ⟨c.val + 1, h⟩ then (2 : ℝ) ^ (-(c.val : ℤ)) else 0 else 0 := by
      split_ifs <;> positivity
    exact add_nonneg h1 h2

lemma clkStayKernel_isRowSubstochastic (M_r : ℕ) : (clkStayKernel M_r).IsRowSubstochastic := by
  refine ⟨clkStayKernel_nonneg M_r, fun c ↦ ?_⟩
  rw [Finset.sum_congr rfl fun c' _ ↦ clkStayKernel_apply M_r c c']
  by_cases hc0 : c.val = 0
  · simp [hc0]
  · simp only [hc0, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    by_cases hnext : c.val + 1 < M_r
    · simp only [hnext, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith
    · simp only [hnext, ↓reduceDIte, Finset.sum_const_zero, add_zero]
      have hle : (2 : ℝ) ^ (-(c.val : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(c.val : ℤ)) := by positivity
      linarith

theorem perronRoot_clkStayKernel_lt_one {M_r : ℕ} (hMr : 2 ≤ M_r) :
    Matrix.perronRoot (clkStayKernel M_r) < 1 := by
  let Q := clkStayKernel M_r
  have hQ : Q.IsRowSubstochastic := clkStayKernel_isRowSubstochastic M_r
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hQ ?_
  have hpos_clk : ∀ d : ℕ, ∀ c : Fin M_r, 1 ≤ c.val → M_r - c.val ≤ d →
      ∃ t : ℕ, 0 < t ∧ ∑ c' : Fin M_r, (Q ^ t) c c' < 1 := by
    intro d
    induction d with
    | zero => intro c _ hd; exfalso; have := c.isLt; omega
    | succ d ih =>
      intro c hc1 hd
      by_cases htop : c.val + 1 = M_r
      · refine ⟨1, Nat.one_pos, ?_⟩
        rw [pow_one]
        have hrow : ∑ c' : Fin M_r, Q c c' = 1 - (2 : ℝ) ^ (-(c.val : ℤ)) := by
          dsimp [Q]
          simp_rw [clkStayKernel_apply]
          have hne0 : c.val ≠ 0 := by omega
          have hnot : ¬ (c.val + 1 < M_r) := by omega
          simp [hne0, hnot]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(c.val : ℤ)) := by positivity
        linarith
      · have hnext : c.val + 1 < M_r := by have := c.isLt; omega
        let c' : Fin M_r := ⟨c.val + 1, hnext⟩
        have hcc' : 0 < (Q ^ 1) c c' := by
          rw [pow_one]
          dsimp [Q, c']
          rw [clkStayKernel_apply]
          have hne0 : c.val ≠ 0 := by omega
          have hne : (⟨c.val + 1, hnext⟩ : Fin M_r) ≠ c := Fin.ne_of_val_ne (by simp)
          simp only [hne0, ↓reduceIte, hne, hnext, ↓reduceDIte, zero_add]
          positivity
        obtain ⟨t, ht0, ht⟩ := ih c' (by simp [c']) (by simp [c']; omega)
        exact ⟨1 + t, by omega, pow_add_rowSum_lt_one_of_pos hQ hcc' ht⟩
  intro c
  by_cases hc0 : c.val = 0
  · refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one]
    have h0 : ∑ c' : Fin M_r, Q c c' = 0 :=
      Finset.sum_eq_zero fun c' _ ↦ by dsimp [Q]; rw [clkStayKernel_apply]; simp [hc0]
    linarith
  · exact hpos_clk M_r c (Nat.one_le_iff_ne_zero.mpr hc0) (Nat.sub_le _ _)

lemma summable_clkInitVec_pow {M_r : ℕ} (hMr : 2 ≤ M_r) (r : Fin M_r) :
    Summable (fun s : ℕ ↦ (clkInitVec M_r ᵥ* (clkStayKernel M_r) ^ s) r) := by
  have hsum := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one
    (perronRoot_clkStayKernel_lt_one hMr)
  have hcol : ∀ r₀ : Fin M_r,
      Summable (fun s : ℕ ↦ clkInitVec M_r r₀ * ((clkStayKernel M_r) ^ s) r₀ r) := fun r₀ ↦
    ((Pi.hasSum.mp (Pi.hasSum.mp hsum r₀) r).summable).mul_left _
  exact (summable_sum (s := Finset.univ) fun r₀ _ ↦ hcol r₀).congr fun s ↦ by
    simp only [Matrix.vecMul, dotProduct]

end StageClockKernel

end Papers.arxiv_2406_06312

end
