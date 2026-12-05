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

public import Papers.arxiv_2406_06312.LowerBounds
public import Papers.arxiv_2406_06312.MutualInfoBias
public import Papers.arxiv_2406_06312.MutualInfoConvergence
public import Papers.arxiv_2406_06312.MutualInfoLowerPrep

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2406_06312.EmpiricalFeasibility

/-!
# Section 6: Memory Complexity of Mutual Information Estimation (`thm:mutual`)

Master module for Section 6 ("Memory Complexity of Mutual Information Estimation") of Tomer Berg,
Or Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`):

- **Upper bound (`alg:mut_est`, `thm:mutual` L117–120)**: re-exports `miEstMachine`,
  `miEstEstimator`, `miTotalStates_le`, `lem_biasMIsmall`, `lem_bias_mach_mi`, `lem_bias_mach2_mi`,
  `psiCMI_isBigO_of_le_four`, `psiCMI_tendsto_zero`, and `thm_mutual_upper`.
- **Lower bound (`thm:mutual` L121–125, Section 6.4 L796–831)**: establishes the non-asymptotic
  minimax lower bounds `thm_mutual_lower` and `thm_mutual_lower_paper_regime`, proves non-vacuity
  `mutualInfoLowerRegime_neBot` of the `(log₂⁷ m, log₂⁷ n)` threshold filter, proves the asymptotic
  `Ω(n m / (log₂³ n · log₂³ m))` lower bounds `thm_mutual_lower_isBigO_of_feasible` and
  `thm_mutual_lower_isBigO`, establishes joint upper–lower satisfiability
  `exists_mutual_upper_and_lower_diagonal`, and records exact boundary sharpness
  `not_mutual_lower_of_one_le_delta` and `not_mutual_lower_of_half_min_logb_le`.

## Formalization Notes

Theorem 3 (`thm:mutual`, `L121–125`) omits explicit range constraints on `δ`: for `δ ≥ 1`,
`S_MI*(n, m, ε, δ) = 1` (`not_mutual_lower_of_one_le_delta`), and our 3-mode reduction operates on
the full interval `0 < δ < 1 / 2` (subsuming the Section 6.4 proof simplification
`ε, δ ≥ 1 / 300` at `L797`). Unconditional minimax feasibility is proved for all `0 < ε` and
`0 < δ` via `exists_mutualInfoEstimator_worstCaseErrProb_le` in `EmpiricalFeasibility`, yielding
both `thm_mutual_lower_isBigO` across `0 < ε < 1 / (12 ln 2)` and `0 < δ < 1 / 2` and the more
general conditional form `thm_mutual_lower_isBigO_of_feasible` (which holds even for `δ ≤ 0` when
feasibility is assumed).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix NNReal Topology

open Asymptotics Filter Matrix ProbabilityTheory Set

namespace Papers.arxiv_2406_06312

/-! ### 1. Asymptotic Lower-Bound Regime and Non-Vacuity -/

section LowerRegime

/-- Asymptotic threshold regime of Theorem 2 (`L121`):
`C₁ (log₂ m)⁷ ≤ n / (log₂ n)³` and `C₂ (log₂ n)⁷ ≤ m / (log₂ m)³`. -/
def mutualInfoLowerRegime (C₁ C₂ : ℝ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ |
    C₁ * (Real.logb 2 p.2) ^ 7 ≤ (p.1 : ℝ) / (Real.logb 2 p.1) ^ 3 ∧
    C₂ * (Real.logb 2 p.1) ^ 7 ≤ (p.2 : ℝ) / (Real.logb 2 p.2) ^ 3}

lemma mutualInfoLowerRegime_def (C₁ C₂ : ℝ) :
    mutualInfoLowerRegime C₁ C₂ =
      {p : ℕ × ℕ |
        C₁ * (Real.logb 2 p.2) ^ 7 ≤ (p.1 : ℝ) / (Real.logb 2 p.1) ^ 3 ∧
        C₂ * (Real.logb 2 p.1) ^ 7 ≤ (p.2 : ℝ) / (Real.logb 2 p.2) ^ 3} := by
  rfl

private lemma eventually_logb_pow_ten_le_id (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ C * (Real.logb 2 (n : ℝ)) ^ 10 ≤ (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set r : ℝ := 1 / 20
  have hr_pos : 0 < r := by norm_num
  set A : ℝ := 1 / (r * Real.log 2)
  have hA_pos : 0 < A := by positivity
  set D : ℝ := max 0 C * A ^ 10
  have htend_half : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, htend_half.eventually_ge_atTop D] with n hn2 hDn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_le : Real.logb 2 (n : ℝ) ≤ A * (n : ℝ) ^ r := by
    have h1 : Real.log ((n : ℝ) ^ r) ≤ (n : ℝ) ^ r - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos r)
    rw [Real.log_rpow hn_pos] at h1
    have h2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ r / r := (le_div_iff₀ hr_pos).mpr (by linarith)
    rw [Real.logb]
    calc Real.log (n : ℝ) / Real.log 2
        ≤ ((n : ℝ) ^ r / r) / Real.log 2 := div_le_div_of_nonneg_right h2 hlog2_pos.le
      _ = A * (n : ℝ) ^ r := by dsimp [A]; ring
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow10 : (Real.logb 2 (n : ℝ)) ^ 10 ≤ A ^ 10 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (Real.logb 2 (n : ℝ)) ^ 10
        ≤ (A * (n : ℝ) ^ r) ^ 10 := pow_le_pow_left₀ hlog_nn hlog_le 10
      _ = A ^ 10 * ((n : ℝ) ^ r) ^ (10 : ℕ) := by ring
      _ = A ^ 10 * (n : ℝ) ^ ((10 : ℕ) * r) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ r) 10, ← Real.rpow_mul hn_pos.le, mul_comm r]
      _ = A ^ 10 * (n : ℝ) ^ (1 / 2 : ℝ) := by
          congr 2; dsimp [r]; norm_num
  have hprod : C * (Real.logb 2 (n : ℝ)) ^ 10 ≤ D * (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc C * (Real.logb 2 (n : ℝ)) ^ 10
        ≤ max 0 C * (Real.logb 2 (n : ℝ)) ^ 10 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hlog_nn 10)
      _ ≤ max 0 C * (A ^ 10 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow10 (le_max_left _ _)
      _ = D * (n : ℝ) ^ (1 / 2 : ℝ) := by dsimp [D]; ring
  have hsq : D * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    calc D * (n : ℝ) ^ (1 / 2 : ℝ)
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hDn (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hn_pos (1 / 2) (1 / 2)).symm
      _ = (n : ℝ) := by norm_num
  exact ⟨hn2, hprod.trans hsq⟩

/-- For every `C₁, C₂ > 0`, the restricted filter
`(Filter.atTop ×ˢ Filter.atTop) ⊓ Filter.principal (mutualInfoLowerRegime C₁ C₂)` is non-trivial
(`NeBot`), witnessed along the diagonal `(n, n)`. -/
lemma mutualInfoLowerRegime_neBot (C₁ C₂ : ℝ) :
    ((atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂)).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp hU
  obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.mp ht
  have hdiag : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ max C₁ C₂ * (Real.logb 2 (n : ℝ)) ^ 10 ≤ (n : ℝ) :=
    eventually_logb_pow_ten_le_id (max C₁ C₂)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hdiag
  let n : ℕ := max N₁ (max N₂ K)
  have hn_N1 : N₁ ≤ n := le_max_left _ _
  have hn_N2 : N₂ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_K : K ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hn2, hpow⟩ := hK n hn_K
  have hlog1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn2)
  have hlog3_pos : 0 < (Real.logb 2 (n : ℝ)) ^ 3 := pow_pos (by linarith) 3
  have hdiv : max C₁ C₂ * (Real.logb 2 (n : ℝ)) ^ 7 ≤ (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 3 := by
    rw [le_div_iff₀ hlog3_pos]
    calc max C₁ C₂ * (Real.logb 2 (n : ℝ)) ^ 7 * (Real.logb 2 (n : ℝ)) ^ 3
        = max C₁ C₂ * (Real.logb 2 (n : ℝ)) ^ 10 := by ring
      _ ≤ (n : ℝ) := hpow
  have hlog7_nn : 0 ≤ (Real.logb 2 (n : ℝ)) ^ 7 := pow_nonneg (by linarith) 7
  have hmem_reg : (n, n) ∈ mutualInfoLowerRegime C₁ C₂ := by
    rw [mutualInfoLowerRegime_def]
    exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hlog7_nn).trans hdiv,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog7_nn).trans hdiv⟩
  exact ⟨(n, n), hst ⟨hN₁ n hn_N1, hN₂ n hn_N2⟩, hmem_reg⟩

end LowerRegime

/-! ### 2. Theorem 2 (`thm:mutual`) Lower Bounds and Sharpness -/

section MutualInfoLowerBounds

/-- **Theorem 2 Non-Asymptotic Lower Bound (`thm:mutual`, Section 6.4)**:
for `2 ^ 200 ≤ n, m`, `0 < ε < 1 / (12 ln 2)`, `0 < δ < 1 / 2`, thresholds
`threeModeThresholdConst δ · (log₂ n)⁵ ≤ m` and
`threeModeThresholdConst δ · (log₂ n)² (log₂ m)⁵ ≤ n`,
`n m / (5 · (stageBiasConst ((1 / 2 - δ) / 8))² · (log₂ n)² (log₂ m)²) ≤ S_MI*(n, m, ε, δ)`. -/
theorem thm_mutual_lower {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hn200 : 2 ^ 200 ≤ n) (hm200 : 2 ^ 200 ≤ m) {ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / (12 * Real.log 2)) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hm_ge : threeModeThresholdConst δ * (Real.logb 2 n) ^ 5 ≤ (m : ℝ))
    (hn_ge : threeModeThresholdConst δ * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 ≤ (n : ℝ)) :
    (n : ℝ) * (m : ℝ) /
        (5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
          (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2) ≤
      (minimaxMutualInfoStates n m ε δ : ℝ) := by
  have hfeas :=
    exists_mutualInfoEstimator_worstCaseErrProb_le
      ((by decide : 1 ≤ 2).trans hn) ((by decide : 1 ≤ 2).trans hm) hε0 hδ0
  obtain ⟨-, est, hest⟩ := minimaxMutualInfoStates_spec hfeas
  exact mutualInfoEstimator_states_ge hn hm hn200 hm200 hε0 hε1 hδ1 hm_ge hn_ge est hest

/-- **Theorem 2 Lower Bound on `(log₂³ n · log₂⁷ m, log₂³ m · log₂⁷ n)` Regime (`L121–125`)**:
for `2 ^ 200 ≤ n, m`, `0 < ε < 1 / (12 ln 2)`, `0 < δ < 1 / 2`, and
`C₁, C₂ ≥ threeModeThresholdConst δ`, if `(n, m) ∈ mutualInfoLowerRegime C₁ C₂`, then
`n m / (5 · (stageBiasConst ((1 / 2 - δ) / 8))² · (log₂ n)³ (log₂ m)³) ≤ S_MI*(n, m, ε, δ)`. -/
theorem thm_mutual_lower_paper_regime {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hn200 : 2 ^ 200 ≤ n) (hm200 : 2 ^ 200 ≤ m) {ε δ C₁ C₂ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / (12 * Real.log 2)) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hC₁ : threeModeThresholdConst δ ≤ C₁) (hC₂ : threeModeThresholdConst δ ≤ C₂)
    (hnm_mem : (n, m) ∈ mutualInfoLowerRegime C₁ C₂) :
    (n : ℝ) * (m : ℝ) /
        (5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
          (Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 3) ≤
      (minimaxMutualInfoStates n m ε δ : ℝ) := by
  have hln1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn)
  have hlm1 : 1 ≤ Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hm)
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hlm_pos : 0 < Real.logb 2 (m : ℝ) := by linarith
  rw [mutualInfoLowerRegime_def] at hnm_mem
  have hn_mul : C₁ * (Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 7 ≤ (n : ℝ) := by
    have h1 := (le_div_iff₀ (pow_pos hln_pos 3)).mp hnm_mem.1
    linarith
  have hm_mul : C₂ * (Real.logb 2 n) ^ 7 * (Real.logb 2 m) ^ 3 ≤ (m : ℝ) := by
    have h2 := (le_div_iff₀ (pow_pos hlm_pos 3)).mp hnm_mem.2
    linarith
  have hT_pos := threeModeThresholdConst_pos hδ1
  have hm_ge : threeModeThresholdConst δ * (Real.logb 2 n) ^ 5 ≤ (m : ℝ) := by
    have hln2 : 1 ≤ (Real.logb 2 (n : ℝ)) ^ 2 := one_le_pow₀ hln1
    have hlm3 : 1 ≤ (Real.logb 2 (m : ℝ)) ^ 3 := one_le_pow₀ hlm1
    calc threeModeThresholdConst δ * (Real.logb 2 n) ^ 5
        ≤ C₂ * (Real.logb 2 n) ^ 5 :=
          mul_le_mul_of_nonneg_right hC₂ (pow_nonneg hln_pos.le 5)
      _ ≤ C₂ * ((Real.logb 2 n) ^ 5 * (Real.logb 2 n) ^ 2) * (Real.logb 2 m) ^ 3 := by
          have hC₂_nn : 0 ≤ C₂ := hT_pos.le.trans hC₂
          have h1 : (Real.logb 2 n) ^ 5 ≤ (Real.logb 2 n) ^ 5 * (Real.logb 2 n) ^ 2 :=
            le_mul_of_one_le_right (pow_nonneg hln_pos.le 5) hln2
          calc C₂ * (Real.logb 2 n) ^ 5
              ≤ C₂ * ((Real.logb 2 n) ^ 5 * (Real.logb 2 n) ^ 2) :=
                mul_le_mul_of_nonneg_left h1 hC₂_nn
            _ ≤ C₂ * ((Real.logb 2 n) ^ 5 * (Real.logb 2 n) ^ 2) * (Real.logb 2 m) ^ 3 :=
                le_mul_of_one_le_right (by positivity) hlm3
      _ = C₂ * (Real.logb 2 n) ^ 7 * (Real.logb 2 m) ^ 3 := by ring
      _ ≤ (m : ℝ) := hm_mul
  have hn_ge : threeModeThresholdConst δ * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 ≤ (n : ℝ) := by
    have hlm2 : 1 ≤ (Real.logb 2 (m : ℝ)) ^ 2 := one_le_pow₀ hlm1
    calc threeModeThresholdConst δ * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5
        ≤ C₁ * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 := by
          have hpow : 0 ≤ (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 := by positivity
          nlinarith
      _ ≤ C₁ * ((Real.logb 2 n) ^ 2 * Real.logb 2 n) *
            ((Real.logb 2 m) ^ 5 * (Real.logb 2 m) ^ 2) := by
          have hC₁_nn : 0 ≤ C₁ := hT_pos.le.trans hC₁
          have h1 : (Real.logb 2 n) ^ 2 ≤ (Real.logb 2 n) ^ 2 * Real.logb 2 n :=
            le_mul_of_one_le_right (sq_nonneg _) hln1
          have h2 : (Real.logb 2 m) ^ 5 ≤ (Real.logb 2 m) ^ 5 * (Real.logb 2 m) ^ 2 :=
            le_mul_of_one_le_right (pow_nonneg hlm_pos.le 5) hlm2
          have hprod : (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 ≤
              ((Real.logb 2 n) ^ 2 * Real.logb 2 n) *
                ((Real.logb 2 m) ^ 5 * (Real.logb 2 m) ^ 2) :=
            mul_le_mul h1 h2 (pow_nonneg hlm_pos.le 5) (by positivity)
          calc C₁ * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5
              = C₁ * ((Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5) := by ring
            _ ≤ C₁ * (((Real.logb 2 n) ^ 2 * Real.logb 2 n) *
                  ((Real.logb 2 m) ^ 5 * (Real.logb 2 m) ^ 2)) :=
                mul_le_mul_of_nonneg_left hprod hC₁_nn
            _ = C₁ * ((Real.logb 2 n) ^ 2 * Real.logb 2 n) *
                  ((Real.logb 2 m) ^ 5 * (Real.logb 2 m) ^ 2) := by ring
      _ = C₁ * (Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 7 := by ring
      _ ≤ (n : ℝ) := hn_mul
  have hbase := thm_mutual_lower hn hm hn200 hm200 hε0 hε1 hδ0 hδ1 hm_ge hn_ge
  have hδm : 0 < (1 / 2 - δ) / 8 := by linarith
  have hsb := stageBiasConst_ge_two hδm
  have hd2_pos : 0 < 5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
      (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 := by positivity
  have hd2_le_d3 : 5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
        (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 ≤
      5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
        (Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 3 := by
    have hpow_le : (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 ≤
        (Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 3 :=
      mul_le_mul (pow_le_pow_right₀ hln1 (by omega)) (pow_le_pow_right₀ hlm1 (by omega))
        (by positivity) (by positivity)
    have hc_nn : 0 ≤ 5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 := by positivity
    calc 5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
          (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2
        = (5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2) *
            ((Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2) := by ring
      _ ≤ (5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2) *
            ((Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 3) :=
          mul_le_mul_of_nonneg_left hpow_le hc_nn
      _ = 5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 *
            (Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 3 := by ring
  exact (div_le_div_of_nonneg_left (by positivity) hd2_pos hd2_le_d3).trans hbase

private lemma tendsto_logb_atTop'' :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.log_pos one_lt_two)

/-- **Asymptotic Theorem 2 Lower Bound under Explicit Feasibility (`thm:mutual`, `L121–125`)**:
for any `0 < ε < 1 / (12 ln 2)`, `δ < 1 / 2`, and `C₁, C₂ > 0`, if feasible `(ε, δ)` estimators
eventually exist along `(atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂)`, then
`S_MI*(n, m, ε, δ) = Ω(n m / (log₂³ n · log₂³ m))` on that non-bot filter. -/
theorem thm_mutual_lower_isBigO_of_feasible {ε δ C₁ C₂ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / (12 * Real.log 2)) (hδ : δ < 1 / 2) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hfeas : ∀ᶠ p : ℕ × ℕ in (atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂),
      {S : ℕ | 0 < S ∧ ∃ est : MutualInfoEstimator S p.1 p.2,
        est.worstCaseErrProb ε ≤ δ}.Nonempty) :
    (fun p : ℕ × ℕ ↦
        (p.1 : ℝ) * (p.2 : ℝ) / ((Real.logb 2 p.1) ^ 3 * (Real.logb 2 p.2) ^ 3))
      =O[(atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂)]
      (fun p : ℕ × ℕ ↦ (minimaxMutualInfoStates p.1 p.2 ε δ : ℝ)) := by
  let F : Filter (ℕ × ℕ) := (atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂)
  let T : ℝ := threeModeThresholdConst δ
  have hT_pos : 0 < T := threeModeThresholdConst_pos hδ
  let C_const : ℝ := 5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2
  have hδm : 0 < (1 / 2 - δ) / 8 := by linarith
  have hsb := stageBiasConst_ge_two hδm
  have hC_pos : 0 < C_const := by positivity
  let B : ℝ := max 1 (max (T / C₁) (T / C₂))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hfst : Tendsto (fun p : ℕ × ℕ ↦ p.1) F atTop := tendsto_fst.mono_left inf_le_left
  have hsnd : Tendsto (fun p : ℕ × ℕ ↦ p.2) F atTop := tendsto_snd.mono_left inf_le_left
  have hreg : ∀ᶠ p : ℕ × ℕ in F, p ∈ mutualInfoLowerRegime C₁ C₂ :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  refine Asymptotics.IsBigO.of_bound C_const ?_
  filter_upwards [hfst.eventually (eventually_ge_atTop (2 ^ 200)),
    hsnd.eventually (eventually_ge_atTop (2 ^ 200)),
    (tendsto_logb_atTop''.comp hfst).eventually_ge_atTop B,
    (tendsto_logb_atTop''.comp hsnd).eventually_ge_atTop B,
    hreg, hfeas] with p hp1_200 hp2_200 hlp1 hlp2 hp_reg hp_feas
  rcases p with ⟨n, m⟩
  dsimp only at hp1_200 hp2_200 hlp1 hlp2 hp_reg hp_feas ⊢
  have hn : 2 ≤ n := (by norm_num : 2 ≤ 2 ^ 200).trans hp1_200
  have hm : 2 ≤ m := (by norm_num : 2 ≤ 2 ^ 200).trans hp2_200
  have hln1 : 1 ≤ Real.logb 2 (n : ℝ) := hB1.trans hlp1
  have hlm1 : 1 ≤ Real.logb 2 (m : ℝ) := hB1.trans hlp2
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hlm_pos : 0 < Real.logb 2 (m : ℝ) := by linarith
  rw [mutualInfoLowerRegime_def, Set.mem_ofPred_eq] at hp_reg
  dsimp only at hp_reg
  have hTC1 : T ≤ C₁ * Real.logb 2 n := by
    calc T = C₁ * (T / C₁) := by field_simp [hC₁.ne']
      _ ≤ C₁ * B := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hC₁.le
      _ ≤ C₁ * Real.logb 2 n := mul_le_mul_of_nonneg_left hlp1 hC₁.le
  have hTC2 : T ≤ C₂ * Real.logb 2 m := by
    calc T = C₂ * (T / C₂) := by field_simp [hC₂.ne']
      _ ≤ C₂ * B := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hC₂.le
      _ ≤ C₂ * Real.logb 2 m := mul_le_mul_of_nonneg_left hlp2 hC₂.le
  have hm_ge : T * (Real.logb 2 n) ^ 5 ≤ (m : ℝ) := by
    have h2 := (le_div_iff₀ (pow_pos hlm_pos 3)).mp hp_reg.2
    have hln2 : 1 ≤ (Real.logb 2 (n : ℝ)) ^ 2 := one_le_pow₀ hln1
    have hlm2 : 1 ≤ (Real.logb 2 (m : ℝ)) ^ 2 := one_le_pow₀ hlm1
    calc T * (Real.logb 2 n) ^ 5
        ≤ (C₂ * Real.logb 2 m) * (Real.logb 2 n) ^ 5 :=
          mul_le_mul_of_nonneg_right hTC2 (pow_nonneg hln_pos.le 5)
      _ ≤ (C₂ * Real.logb 2 m * (Real.logb 2 m) ^ 2) *
            ((Real.logb 2 n) ^ 5 * (Real.logb 2 n) ^ 2) := by
          refine mul_le_mul (le_mul_of_one_le_right (by positivity) hlm2)
            (le_mul_of_one_le_right (by positivity) hln2) (pow_nonneg hln_pos.le 5) (by positivity)
      _ = C₂ * (Real.logb 2 n) ^ 7 * (Real.logb 2 m) ^ 3 := by ring
      _ ≤ (m : ℝ) := h2
  have hn_ge : T * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 ≤ (n : ℝ) := by
    have h1 := (le_div_iff₀ (pow_pos hln_pos 3)).mp hp_reg.1
    have hlm2 : 1 ≤ (Real.logb 2 (m : ℝ)) ^ 2 := one_le_pow₀ hlm1
    calc T * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5
        ≤ (C₁ * Real.logb 2 n) * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 := by
          have hpow : 0 ≤ (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 := by positivity
          calc T * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5
              = T * ((Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5) := by ring
            _ ≤ (C₁ * Real.logb 2 n) * ((Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5) :=
                mul_le_mul_of_nonneg_right hTC1 hpow
            _ = (C₁ * Real.logb 2 n) * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 := by ring
      _ ≤ C₁ * (Real.logb 2 n) ^ 3 * ((Real.logb 2 m) ^ 5 * (Real.logb 2 m) ^ 2) := by
          have hpow2 : (Real.logb 2 m) ^ 5 ≤ (Real.logb 2 m) ^ 5 * (Real.logb 2 m) ^ 2 :=
            le_mul_of_one_le_right (pow_nonneg hlm_pos.le 5) hlm2
          have hle := mul_le_mul_of_nonneg_left hpow2
            (show 0 ≤ C₁ * (Real.logb 2 n) ^ 3 by positivity)
          linarith [show (C₁ * Real.logb 2 n) * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 5 =
            C₁ * (Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 5 by ring]
      _ = C₁ * (Real.logb 2 m) ^ 7 * (Real.logb 2 n) ^ 3 := by ring
      _ ≤ (n : ℝ) := h1
  obtain ⟨-, est, hest⟩ := minimaxMutualInfoStates_spec hp_feas
  have hlow := mutualInfoEstimator_states_ge hn hm hp1_200 hp2_200 hε0 hε1 hδ hm_ge hn_ge est hest
  have hden2_pos : 0 < C_const * (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 := by
    dsimp [C_const]; positivity
  have hpow_le : (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 ≤
      (Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 3 :=
    mul_le_mul (pow_le_pow_right₀ hln1 (by omega)) (pow_le_pow_right₀ hlm1 (by omega))
      (by positivity) (by positivity)
  have hle_c2 : (n : ℝ) * (m : ℝ) / ((Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2) ≤
      C_const * (minimaxMutualInfoStates n m ε δ : ℝ) := by
    have h1 := (div_le_iff₀ hden2_pos).mp (by
      simpa [C_const, mul_assoc] using hlow)
    rw [div_le_iff₀ (show 0 < (Real.logb 2 n) ^ 2 * (Real.logb 2 m) ^ 2 by positivity)]
    nlinarith
  have hle_c3 : (n : ℝ) * (m : ℝ) / ((Real.logb 2 n) ^ 3 * (Real.logb 2 m) ^ 3) ≤
      C_const * (minimaxMutualInfoStates n m ε δ : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) hpow_le) hle_c2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle_c3

/-- **Asymptotic Theorem 2 Lower Bound (`thm:mutual`, `L121–125`)**:
for any `0 < ε < 1 / (12 ln 2)`, `0 < δ < 1 / 2`, and `C₁, C₂ > 0`, feasibility holds
unconditionally via `exists_mutualInfoEstimator_worstCaseErrProb_le`, so
`S_MI*(n, m, ε, δ) = Ω(n m / (log₂³ n · log₂³ m))` along the non-bot filter
`(Filter.atTop ×ˢ Filter.atTop) ⊓ Filter.principal (mutualInfoLowerRegime C₁ C₂)`. -/
theorem thm_mutual_lower_isBigO {ε δ C₁ C₂ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / (12 * Real.log 2))
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    (fun p : ℕ × ℕ ↦
        (p.1 : ℝ) * (p.2 : ℝ) / ((Real.logb 2 p.1) ^ 3 * (Real.logb 2 p.2) ^ 3))
      =O[(atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂)]
      (fun p : ℕ × ℕ ↦ (minimaxMutualInfoStates p.1 p.2 ε δ : ℝ)) := by
  have hfst : Tendsto (fun p : ℕ × ℕ ↦ p.1)
      ((atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂)) atTop :=
    tendsto_fst.mono_left inf_le_left
  have hsnd : Tendsto (fun p : ℕ × ℕ ↦ p.2)
      ((atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂)) atTop :=
    tendsto_snd.mono_left inf_le_left
  have hfeas : ∀ᶠ p : ℕ × ℕ in (atTop ×ˢ atTop) ⊓ 𝓟 (mutualInfoLowerRegime C₁ C₂),
      {S : ℕ | 0 < S ∧ ∃ est : MutualInfoEstimator S p.1 p.2,
        est.worstCaseErrProb ε ≤ δ}.Nonempty := by
    filter_upwards [hfst.eventually (eventually_ge_atTop 1),
      hsnd.eventually (eventually_ge_atTop 1)] with p hn hm
    exact exists_mutualInfoEstimator_worstCaseErrProb_le hn hm hε0 hδ0
  exact thm_mutual_lower_isBigO_of_feasible hε0 hε1 hδ1 hC₁ hC₂ hfeas

/-- Simultaneous satisfiability witness for Theorem 2 (`thm:mutual`): for every `1 < c`,
`0 < δ < 1 / 2`, and `3 · 10^{-5} < ε < 1 / (12 ln 2)`, there exist `2 ≤ n` where BOTH the
non-asymptotic upper bound `thm_mutual_upper` and the non-asymptotic lower bound
`thm_mutual_lower` hold on `(n, n)` (with `0 < S_MI*(n, n, ε, δ)`). -/
theorem exists_mutual_upper_and_lower_diagonal {c β δ ε : ℝ} (hc : 1 < c) (hβ : 0 < β)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε_lo : 3 * (10 : ℝ) ^ (-5 : ℤ) + β < ε) (hε_hi : ε < 1 / (12 * Real.log 2)) :
    ∃ n : ℕ, 2 ^ 200 ≤ n ∧
      (n : ℝ) * (n : ℝ) /
          (5 * (stageBiasConst ((1 / 2 - δ) / 8)) ^ 2 * (Real.logb 2 n) ^ 4) ≤
        (minimaxMutualInfoStates n n ε δ : ℝ) ∧
      (minimaxMutualInfoStates n n ε δ : ℝ) ≤
        ((n * n : ℕ) : ℝ) *
          (288 * (c * Real.logb 2 ((n * n : ℕ) : ℝ) + 2) ^ 6 / (β ^ 2 * δ) +
            16 * (c * Real.logb 2 ((n * n : ℕ) : ℝ) + 2) ^ 4) := by
  have hdiag_prod : Tendsto (fun n : ℕ ↦ (n, n)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_id
  have htend : Tendsto (fun n : ℕ ↦ psiCMI c n n) atTop (𝓝 0) :=
    (psiCMI_tendsto_zero hc).comp hdiag_prod
  have hpsi_ev : ∀ᶠ n : ℕ in atTop, psiCMI c n n ≤ ε - (3 * (10 : ℝ) ^ (-5 : ℤ) + β) :=
    htend.eventually (Iic_mem_nhds (sub_pos.mpr hε_lo))
  have hreg_ev := eventually_logb_pow_ten_le_id (threeModeThresholdConst δ)
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ^ 200 ≤ n ∧ psiCMI c n n ≤ ε - (3 * (10 : ℝ) ^ (-5 : ℤ) + β) ∧
        threeModeThresholdConst δ * (Real.logb 2 (n : ℝ)) ^ 10 ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 ^ 200), hpsi_ev, hreg_ev] with n hn200 hpsi hreg
    exact ⟨hn200, hpsi, hreg.2⟩
  obtain ⟨n, hn200, hpsi, hpow⟩ := hev.exists
  have hn : 2 ≤ n := (by norm_num : 2 ≤ 2 ^ 200).trans hn200
  have hln1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn)
  have hT_pos := threeModeThresholdConst_pos hδ1
  have hpow5 : threeModeThresholdConst δ * (Real.logb 2 n) ^ 5 ≤ (n : ℝ) := by
    have h1 : (Real.logb 2 (n : ℝ)) ^ 5 ≤ (Real.logb 2 (n : ℝ)) ^ 10 :=
      pow_le_pow_right₀ hln1 (by omega)
    exact (mul_le_mul_of_nonneg_left h1 hT_pos.le).trans hpow
  have hpow7 : threeModeThresholdConst δ * (Real.logb 2 n) ^ 2 * (Real.logb 2 n) ^ 5 ≤
      (n : ℝ) := by
    have h1 : (Real.logb 2 (n : ℝ)) ^ 7 ≤ (Real.logb 2 (n : ℝ)) ^ 10 :=
      pow_le_pow_right₀ hln1 (by omega)
    calc threeModeThresholdConst δ * (Real.logb 2 n) ^ 2 * (Real.logb 2 n) ^ 5
        = threeModeThresholdConst δ * (Real.logb 2 n) ^ 7 := by ring
      _ ≤ threeModeThresholdConst δ * (Real.logb 2 n) ^ 10 :=
          mul_le_mul_of_nonneg_left h1 hT_pos.le
      _ ≤ (n : ℝ) := hpow
  have hε_le : 3 * (10 : ℝ) ^ (-5 : ℤ) + β + psiCMI c n n ≤ ε := by linarith
  have hε_pos : 0 < ε := by
    have h10 : (0 : ℝ) < 3 * (10 : ℝ) ^ (-5 : ℤ) := by positivity
    linarith
  have hup := thm_mutual_upper hn hn hc hβ hδ0 hε_le
  have hlow := thm_mutual_lower hn hn hn200 hn200 hε_pos hε_hi hδ0 hδ1 hpow5 hpow7
  have hpow4_eq : (Real.logb 2 n) ^ 2 * (Real.logb 2 n) ^ 2 = (Real.logb 2 n) ^ 4 := by ring
  refine ⟨n, hn200, ?_, hup.2⟩
  simpa only [mul_assoc, hpow4_eq] using hlow

/-- **Sharpness of `δ < 1` in Theorem 2 (`thm:mutual`)**: whenever `1 ≤ δ`,
`minimaxMutualInfoStates n m ε δ = 1`, so any non-trivial lower bound `1 < B` fails strictly. -/
theorem not_mutual_lower_of_one_le_delta {n m : ℕ} {ε δ B : ℝ}
    (hδ : 1 ≤ δ) (hB : 1 < B) :
    ¬ (B ≤ (minimaxMutualInfoStates n m ε δ : ℝ)) := by
  rw [minimaxMutualInfoStates_eq_one_of_one_le_delta n m hδ, Nat.cast_one]
  exact not_le.mpr hB

/-- **Sharpness of `ε` in Theorem 2 (`thm:mutual`)**: whenever `1 ≤ n, m`, `0 ≤ δ`, and
`min (log₂ n) (log₂ m) / 2 ≤ ε`, `minimaxMutualInfoStates n m ε δ = 1`, so any non-trivial lower
bound `1 < B` fails strictly. -/
theorem not_mutual_lower_of_half_min_logb_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {ε δ B : ℝ} (hε : min (Real.logb 2 n) (Real.logb 2 m) / 2 ≤ ε)
    (hδ : 0 ≤ δ) (hB : 1 < B) :
    ¬ (B ≤ (minimaxMutualInfoStates n m ε δ : ℝ)) := by
  rw [minimaxMutualInfoStates_eq_one_of_half_min_logb_le hn hm hε hδ, Nat.cast_one]
  exact not_le.mpr hB

end MutualInfoLowerBounds

end Papers.arxiv_2406_06312

end
