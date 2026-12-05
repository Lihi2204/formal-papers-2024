module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v1), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_00822.BetweenHostBetaModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stirling Approximation `P^{(\tilde{C₁})}` and Median-Slope Variance Antitonicity

This module formalizes the Furumoto–Mickey / Stirling approximation `P^{(\tilde{C₁})}`,
Proposition `pro:slope_C1` on `P^{(\tilde{C₁})}`, its boundary limits at `μ_x^±`, `v_max`, and
`v_x ↘ 0`, Figure 5 comparisons, and verified counterexamples and repairs for two discrepancies
in Section 4.4 of Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability:
Insights from single-hit dose-response models* (`arXiv:2404.00822v1`), proved entirely under
standard Lean axioms. (The companion exact digamma median-slope analysis on `P^{(C₁)}` itself is
developed in `Papers.«arxiv-2404.00822».BetweenHostBetaMedianSlope`.)

## Main declarations

* `Papers.«arxiv-2404.00822».betaApproxInfectionProb`,
  `Papers.«arxiv-2404.00822».betaApproxInfectionProbMV`,
  `Papers.«arxiv-2404.00822».exists_abs_betaModel_sub_betaApprox_le`,
  `Papers.«arxiv-2404.00822».tendsto_one_sub_betaModel_div_one_sub_betaApprox_atTop`,
  `Papers.«arxiv-2404.00822».tendsto_betaModel_div_betaApprox_atTop`: `P^{(\tilde{C₁})}` and
  uniform / ratio convergence from `P^{(C₁)}` as `β → +∞`.
* `Papers.«arxiv-2404.00822».betaApproxMedianDose`,
  `Papers.«arxiv-2404.00822».betaApproxMedianSlope`,
  `Papers.«arxiv-2404.00822».betaApproxLog2MedianSlope`,
  `Papers.«arxiv-2404.00822».betaApproxMedianSlopeMV_strictAntiOn_var`: median dose `n_{50}`,
  repaired median slope and binary-log formula, and strict antitonicity in `v_x` on
  `P^{(\tilde{C₁})}`.
* `Papers.«arxiv-2404.00822».tendsto_betaApproxInfectionProbMV_meanLower`,
  `Papers.«arxiv-2404.00822».tendsto_betaApproxInfectionProbMV_meanUpper`,
  `Papers.«arxiv-2404.00822».tendsto_betaApproxInfectionProbMV_vmax`,
  `Papers.«arxiv-2404.00822».tendsto_betaApproxInfectionProbMV_zero`,
  `Papers.«arxiv-2404.00822».betaApproxInfectionProbMV_lt_betaModelInfectionProbMV_near_vmax`:
  boundary limits of `P^{(\tilde{C₁})}` and comparison with `P^{(C₁)}` near `v_max`.
* `Papers.«arxiv-2404.00822».betaApproxPrintedSlope_counterexample`,
  `Papers.«arxiv-2404.00822».line760_inequality_counterexample`,
  `Papers.«arxiv-2404.00822».exp_neg_div_one_sub_lt_one_sub`,
  `Papers.«arxiv-2404.00822».one_sub_rpow_lt_one_sub_exp_lim`,
  `Papers.«arxiv-2404.00822».fig5_and_slope_witness`: explicit counterexamples and repairs for the
  factor-of-4 median-slope discrepancy and the reversed `v_x ↘ 0` inequality, plus Figure 5
  witnesses.

## Source correspondence

* Section 4.4 (`\label{sec:C1}`), Proposition `pro:slope_C1`, Eq. `eq:Pinf_tildeC1`,
  Eq. `eq:limPC2_vx0`, and Figure 5 (`\label{fig_PC1_vs_mu_and_v_2panels_neq50}`) of
  `arXiv:2404.00822v1`.
-/

public section

noncomputable section

open MeasureTheory Filter

open scoped Topology

namespace Papers.arxiv_2404_00822

/-! ### Stirling approximation `P^{(\tilde{C₁})}` and Proposition `pro:slope_C1` -/

/-- Stirling approximation `P^{(\tilde{C₁})}(α, β, n) = 1 - (1 + n / β) ^ (-α)` valid in the
regime `μ_x ≪ 1`, `v_x ≪ μ_x` (`β ≫ α, β ≫ 1`). -/
def betaApproxInfectionProb (α β n : ℝ) : ℝ :=
  1 - (1 + n / β) ^ (-α)

/-- Unfolding lemma for `betaApproxInfectionProb`. -/
theorem betaApproxInfectionProb_def (α β n : ℝ) :
    betaApproxInfectionProb α β n = 1 - (1 + n / β) ^ (-α) := by
  rfl

/-- Mean-variance parameterization `P^{(\tilde{C₁})}(μ_x, v_x, n)`. -/
def betaApproxInfectionProbMV (μx vx n : ℝ) : ℝ :=
  betaApproxInfectionProb (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) n

/-- Unfolding lemma for `betaApproxInfectionProbMV`. -/
theorem betaApproxInfectionProbMV_def (μx vx n : ℝ) :
    betaApproxInfectionProbMV μx vx n =
      betaApproxInfectionProb (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) n := by
  rfl

/-- At zero dose `n = 0`, `betaApproxInfectionProb α β 0 = 0`. -/
@[simp, grind =]
theorem betaApproxInfectionProb_zero_right (α β : ℝ) :
    betaApproxInfectionProb α β 0 = 0 := by
  simp [betaApproxInfectionProb_def]

/-- For `0 < α, 0 < β, 0 < n`, `betaApproxInfectionProb α β n ∈ (0, 1)`. -/
theorem betaApproxInfectionProb_mem_Ioo {α β n : ℝ} (hα : 0 < α) (hβ : 0 < β) (hn : 0 < n) :
    betaApproxInfectionProb α β n ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [betaApproxInfectionProb_def, Set.mem_Ioo]
  have hbase : 1 < 1 + n / β := by linarith [div_pos hn hβ]
  have hrpos : 0 < (1 + n / β) ^ (-α) := Real.rpow_pos_of_pos (by linarith) (-α)
  have hrlt : (1 + n / β) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hbase hα)
  exact ⟨sub_pos.mpr hrlt, sub_lt_self 1 hrpos⟩

private lemma abs_exp_sub_one_le_two_mul_approx {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.exp y - 1| ≤ 2 * |y| := by
  have hb := Real.exp_bound (hy.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (by norm_num : 0 < 1)
  rw [mul_comm 2 |y|]
  simpa [Finset.sum_range_one] using hb

private lemma one_sub_betaModel_div_one_sub_betaApprox_eq {α β n : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβn : 0 < β + n) :
    (1 - betaModelInfectionProb α β n) / (1 - betaApproxInfectionProb α β n) =
      (Real.Gamma (β + α) / (Real.Gamma β * β ^ α)) /
        (Real.Gamma (β + n + α) / (Real.Gamma (β + n) * (β + n) ^ α)) := by
  rw [betaModelInfectionProb_def, betaApproxInfectionProb_def, sub_sub_cancel, sub_sub_cancel]
  have h1n : (1 + n / β) ^ (-α) = β ^ α / (β + n) ^ α := by
    rw [show 1 + n / β = (β + n) / β by field_simp [hβ.ne'],
      Real.rpow_neg (div_pos hβn hβ).le, Real.div_rpow hβn.le hβ.le, inv_div]
  rw [h1n]
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (β + α) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hβ hα)).ne'
  have hGnβ : Real.Gamma (β + n) ≠ 0 := (Real.Gamma_pos_of_pos hβn).ne'
  have hGnαβ : Real.Gamma (β + n + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hp1 : β ^ α ≠ 0 := (Real.rpow_pos_of_pos hβ α).ne'
  have hp2 : (β + n) ^ α ≠ 0 := (Real.rpow_pos_of_pos hβn α).ne'
  rw [show α + β = β + α by ring, show n + β = β + n by ring,
    show n + α + β = β + n + α by ring]
  field_simp [hGβ, hGαβ, hGnβ, hGnαβ, hp1, hp2]

/-- Uniform `O(1 / β)` approximation between `betaModelInfectionProb α β n` and
`betaApproxInfectionProb α β n` over all `n ≥ 0` as `β → +∞`. -/
theorem exists_abs_betaModel_sub_betaApprox_le {α : ℝ} (hα : 0 < α) :
    ∃ B > 0, ∃ C > 0, ∀ β : ℝ, B ≤ β → ∀ n : ℝ, 0 ≤ n →
      |betaModelInfectionProb α β n - betaApproxInfectionProb α β n| ≤ C / β := by
  obtain ⟨T, hT, C₀, hC₀, hbound⟩ := exists_abs_Gamma_add_div_Gamma_mul_rpow_sub_one_le α
  let B : ℝ := max T (2 * C₀ + 1)
  refine ⟨B, by positivity, 4 * C₀ + 1, by positivity, fun β hβ n hn ↦ ?_⟩
  have hβT : T ≤ β := le_trans (le_max_left _ _) hβ
  have hβ0 : 0 < β := lt_of_lt_of_le hT hβT
  have hβn0 : 0 < β + n := by linarith
  have hb1 := (hbound β hβT).2
  have hb2 := (hbound (β + n) (by linarith)).2
  have hCβ : C₀ / β ≤ 1 / 2 := (div_le_iff₀ hβ0).mpr (by linarith [le_trans (le_max_right T _) hβ])
  have hCβn : C₀ / (β + n) ≤ C₀ / β :=
    div_le_div_of_nonneg_left hC₀.le hβ0 (by linarith)
  set q₁ := Real.Gamma (β + α) / (Real.Gamma β * β ^ α)
  set q₂ := Real.Gamma (β + n + α) / (Real.Gamma (β + n) * (β + n) ^ α)
  have hb2' : |q₂ - 1| ≤ C₀ / β := hb2.trans hCβn
  have hq2_lb : (1 / 2 : ℝ) ≤ q₂ := by linarith [(abs_le.mp (hb2'.trans hCβ)).1]
  have hid : betaModelInfectionProb α β n - betaApproxInfectionProb α β n =
      (1 + n / β) ^ (-α) * (1 - q₁ / q₂) := by
    have hq := one_sub_betaModel_div_one_sub_betaApprox_eq hα hβ0 hβn0
    have h1n_ne : 1 - betaApproxInfectionProb α β n ≠ 0 := by
      rw [betaApproxInfectionProb_def, sub_sub_cancel]
      exact (Real.rpow_pos_of_pos (by linarith [div_nonneg hn hβ0.le]) _).ne'
    have h1n_eq : 1 - betaApproxInfectionProb α β n = (1 + n / β) ^ (-α) := by
      rw [betaApproxInfectionProb_def, sub_sub_cancel]
    calc
      betaModelInfectionProb α β n - betaApproxInfectionProb α β n
        = (1 - betaApproxInfectionProb α β n) *
            (1 - (1 - betaModelInfectionProb α β n) / (1 - betaApproxInfectionProb α β n)) := by
              field_simp [h1n_ne]; ring
      _ = (1 + n / β) ^ (-α) * (1 - q₁ / q₂) := by rw [hq, h1n_eq]
  have hq_diff : |1 - q₁ / q₂| ≤ 4 * C₀ / β := by
    have hq2_ne : q₂ ≠ 0 := by linarith
    rw [show 1 - q₁ / q₂ = ((q₂ - 1) - (q₁ - 1)) / q₂ by field_simp [hq2_ne]; ring,
      abs_div, abs_of_pos (by linarith : 0 < q₂)]
    have hnum : |(q₂ - 1) - (q₁ - 1)| ≤ 2 * C₀ / β := by
      calc
        |(q₂ - 1) - (q₁ - 1)| ≤ |q₂ - 1| + |q₁ - 1| := abs_sub _ _
        _ ≤ C₀ / β + C₀ / β := add_le_add hb2' hb1
        _ = 2 * C₀ / β := by ring
    calc
      |(q₂ - 1) - (q₁ - 1)| / q₂ ≤ (2 * C₀ / β) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hq2_lb
      _ = 4 * C₀ / β := by ring
  have h1n_le : |(1 + n / β) ^ (-α)| ≤ 1 := by
    have hbase : 1 ≤ 1 + n / β := by linarith [div_nonneg hn hβ0.le]
    rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) (-α)), Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hbase hα.le)
  rw [hid, abs_mul]
  calc
    |(1 + n / β) ^ (-α)| * |1 - q₁ / q₂|
      ≤ 1 * (4 * C₀ / β) := mul_le_mul h1n_le hq_diff (abs_nonneg _) zero_le_one
    _ ≤ (4 * C₀ + 1) / β := by
      have : 0 ≤ 1 / β := div_nonneg zero_le_one hβ0.le
      linarith [show (4 * C₀ + 1) / β = 4 * C₀ / β + 1 / β by ring]

/-- Uniform survival-ratio convergence `(1 - P^{(C₁)}) / (1 - P^{(\tilde{C₁})}) → 1` as
`β → +∞` across all `n ≥ 0`. -/
theorem tendsto_one_sub_betaModel_div_one_sub_betaApprox_atTop {α : ℝ} (hα : 0 < α) (n : ℝ) :
    Tendsto (fun β : ℝ ↦
        (1 - betaModelInfectionProb α β n) / (1 - betaApproxInfectionProb α β n))
      atTop (𝓝 1) := by
  have hr1 := tendsto_Gamma_add_div_Gamma_mul_rpow α
  have hr2 := (tendsto_Gamma_add_div_Gamma_mul_rpow α).comp
    (tendsto_id.atTop_add (tendsto_const_nhds (x := n)))
  have hraw : Tendsto (fun β : ℝ ↦
      (Real.Gamma (β + α) / (Real.Gamma β * β ^ α)) /
        (Real.Gamma (β + n + α) / (Real.Gamma (β + n) * (β + n) ^ α))) atTop (𝓝 (1 / 1)) :=
    hr1.div hr2 one_ne_zero
  have hlim : Tendsto (fun β : ℝ ↦
      (Real.Gamma (β + α) / (Real.Gamma β * β ^ α)) /
        (Real.Gamma (β + n + α) / (Real.Gamma (β + n) * (β + n) ^ α))) atTop (𝓝 1) := by
    simpa only [div_one] using hraw
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-n))] with β hβ
  have hβ0 : 0 < β := lt_of_le_of_lt (le_max_left _ _) hβ
  have hβn0 : 0 < β + n := by linarith [lt_of_le_of_lt (le_max_right _ _) hβ]
  exact (one_sub_betaModel_div_one_sub_betaApprox_eq hα hβ0 hβn0).symm

/-- Asymptotic equivalence `P^{(C₁)}(α, β, n) / P^{(\tilde{C₁})}(α, β, n) → 1` as `β → +∞` for
fixed `α > 0` and `n > 0`. -/
theorem tendsto_betaModel_div_betaApprox_atTop {α n : ℝ} (hα : 0 < α) (hn : 0 < n) :
    Tendsto (fun β : ℝ ↦
        betaModelInfectionProb α β n / betaApproxInfectionProb α β n)
      atTop (𝓝 1) := by
  obtain ⟨T, _, C₀, hC₀, hlog⟩ := exists_abs_log_Gamma_add_div_Gamma_mul_rpow_sub_le α
  have hratio_err : ∃ B > 0, ∃ C > 0, ∀ β : ℝ, B ≤ β →
      |1 - (1 - betaModelInfectionProb α β n) / (1 - betaApproxInfectionProb α β n)| ≤
        C / β ^ 2 := by
    let C₁ : ℝ := 2 * C₀ + |α * (α - 1) / 2| * n
    let B : ℝ := max T (max 1 (2 * C₁ + 1))
    refine ⟨B, by positivity, 2 * C₁ + 1, by positivity, fun β hβ ↦ ?_⟩
    have hβT : T ≤ β := le_trans (le_max_left _ _) hβ
    have hβ1 : 1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hβC₁ : 2 * C₁ ≤ β := by
      linarith [le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ]
    have hβ0 : 0 < β := by linarith
    have hβn0 : 0 < β + n := by linarith
    have hb1 := (hlog β hβT).2
    have hb2 := (hlog (β + n) (by linarith)).2
    set q₁ := Real.Gamma (β + α) / (Real.Gamma β * β ^ α)
    set q₂ := Real.Gamma (β + n + α) / (Real.Gamma (β + n) * (β + n) ^ α)
    have hq1_pos : 0 < q₁ :=
      div_pos (Real.Gamma_pos_of_pos (add_pos hβ0 hα))
        (mul_pos (Real.Gamma_pos_of_pos hβ0) (Real.rpow_pos_of_pos hβ0 α))
    have hq2_pos : 0 < q₂ :=
      div_pos (Real.Gamma_pos_of_pos (by linarith))
        (mul_pos (Real.Gamma_pos_of_pos hβn0) (Real.rpow_pos_of_pos hβn0 α))
    have hlog_diff : |Real.log (q₁ / q₂)| ≤ C₁ / β ^ 2 := by
      rw [Real.log_div hq1_pos.ne' hq2_pos.ne']
      have h1 : |α * (α - 1) / (2 * β) - α * (α - 1) / (2 * (β + n))| ≤
          |α * (α - 1) / 2| * n / β ^ 2 := by
        rw [show α * (α - 1) / (2 * β) - α * (α - 1) / (2 * (β + n)) =
            (α * (α - 1) / 2) * n / (β * (β + n)) by
              field_simp [hβ0.ne', hβn0.ne']; ring,
          abs_div, abs_mul, abs_of_pos hn, abs_of_pos (mul_pos hβ0 hβn0)]
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hβ0) (by nlinarith)
      have h2 : C₀ / (β + n) ^ 2 ≤ C₀ / β ^ 2 :=
        div_le_div_of_nonneg_left hC₀.le (sq_pos_of_pos hβ0) (by nlinarith)
      have hid_log : Real.log q₁ - Real.log q₂ =
          (Real.log q₁ - α * (α - 1) / (2 * β)) -
          (Real.log q₂ - α * (α - 1) / (2 * (β + n))) +
          (α * (α - 1) / (2 * β) - α * (α - 1) / (2 * (β + n))) := by ring
      have htri : |Real.log q₁ - Real.log q₂| ≤
          |Real.log q₁ - α * (α - 1) / (2 * β)| +
          |Real.log q₂ - α * (α - 1) / (2 * (β + n))| +
          |α * (α - 1) / (2 * β) - α * (α - 1) / (2 * (β + n))| := by
        rw [hid_log]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      calc
        |Real.log q₁ - Real.log q₂|
          ≤ C₀ / β ^ 2 + C₀ / (β + n) ^ 2 + |α * (α - 1) / 2| * n / β ^ 2 := by linarith
        _ ≤ C₀ / β ^ 2 + C₀ / β ^ 2 + |α * (α - 1) / 2| * n / β ^ 2 := by linarith
        _ = C₁ / β ^ 2 := by simp only [C₁]; ring
    have hlog_half : |Real.log (q₁ / q₂)| ≤ 1 / 2 := by
      refine hlog_diff.trans ?_
      rw [div_le_iff₀ (sq_pos_of_pos hβ0)]
      nlinarith [sq_nonneg β]
    have hexp := abs_exp_sub_one_le_two_mul_approx hlog_half
    rw [Real.exp_log (div_pos hq1_pos hq2_pos)] at hexp
    rw [one_sub_betaModel_div_one_sub_betaApprox_eq hα hβ0 hβn0, abs_sub_comm]
    calc
      |q₁ / q₂ - 1| ≤ 2 * |Real.log (q₁ / q₂)| := hexp
      _ ≤ 2 * (C₁ / β ^ 2) := by linarith
      _ ≤ (2 * C₁ + 1) / β ^ 2 := by
        have : 0 ≤ 1 / β ^ 2 := div_nonneg zero_le_one (sq_nonneg β)
        linarith [show (2 * C₁ + 1) / β ^ 2 = 2 * (C₁ / β ^ 2) + 1 / β ^ 2 by ring]
  have happrox_lim : Tendsto (fun β : ℝ ↦ β * betaApproxInfectionProb α β n) atTop (𝓝 (α * n)) := by
    have h0 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (-α)) (-α) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := -α) (Or.inl (by norm_num))
    have hslope' : Tendsto (fun u : ℝ ↦ (1 - (1 + u) ^ (-α)) / u) (𝓝[≠] 0) (𝓝 α) := by
      have hneg := h0.tendsto_slope_zero.neg
      rw [neg_neg] at hneg
      refine hneg.congr fun u ↦ ?_
      simp
      ring
    have hu : Tendsto (fun β : ℝ ↦ n / β) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with β hβ
      exact div_ne_zero hn.ne' hβ.ne'
    have hcomp := (hslope'.comp hu).const_mul n
    rw [mul_comm n α] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    dsimp only [Function.comp_def]
    rw [betaApproxInfectionProb_def]
    field_simp [hn.ne', hβ.ne']
  obtain ⟨B, _, C, _, hrb⟩ := hratio_err
  have hdiff_o : Tendsto (fun β : ℝ ↦
      (betaModelInfectionProb α β n - betaApproxInfectionProb α β n) /
        betaApproxInfectionProb α β n) atTop (𝓝 0) := by
    have h_small : ∀ᶠ β in atTop,
        |(betaModelInfectionProb α β n - betaApproxInfectionProb α β n) /
          betaApproxInfectionProb α β n| ≤
          (C / (β * betaApproxInfectionProb α β n)) / β := by
      filter_upwards [eventually_ge_atTop B, eventually_gt_atTop 0] with β hβB hβ0
      have hm := betaApproxInfectionProb_mem_Ioo hα hβ0 hn
      have hid : betaModelInfectionProb α β n - betaApproxInfectionProb α β n =
          (1 - betaApproxInfectionProb α β n) *
            (1 - (1 - betaModelInfectionProb α β n) / (1 - betaApproxInfectionProb α β n)) := by
        have h1ne : 1 - betaApproxInfectionProb α β n ≠ 0 := by linarith [hm.2]
        field_simp [h1ne]; ring
      have h1le : |1 - betaApproxInfectionProb α β n| ≤ 1 := by
        rw [abs_of_pos (sub_pos.mpr hm.2)]
        linarith [hm.1]
      rw [abs_div, abs_of_pos hm.1, hid, abs_mul]
      calc
        |1 - betaApproxInfectionProb α β n| *
            |1 - (1 - betaModelInfectionProb α β n) / (1 - betaApproxInfectionProb α β n)| /
            betaApproxInfectionProb α β n
          ≤ 1 * (C / β ^ 2) / betaApproxInfectionProb α β n :=
            div_le_div_of_nonneg_right
              (mul_le_mul h1le (hrb β hβB) (abs_nonneg _) zero_le_one) hm.1.le
        _ = (C / (β * betaApproxInfectionProb α β n)) / β := by
            field_simp [hβ0.ne', hm.1.ne']
    have h_rhs : Tendsto (fun β : ℝ ↦ (C / (β * betaApproxInfectionProb α β n)) / β)
        atTop (𝓝 0) := by
      have hnum := (tendsto_const_nhds (x := C)).div happrox_lim (mul_pos hα hn).ne'
      simpa using hnum.div_atTop tendsto_id
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_nonneg _)
        (h_small.mono fun _ h ↦ by rw [Real.norm_eq_abs]; exact h) h_rhs)
  have h1 : Tendsto (fun β : ℝ ↦ 1 +
      (betaModelInfectionProb α β n - betaApproxInfectionProb α β n) /
        betaApproxInfectionProb α β n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiff_o
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hPpos := (betaApproxInfectionProb_mem_Ioo hα hβ hn).1
  field_simp [hPpos.ne']
  ring

/-- Median infectious dose `n_{50} = β * (2 ^ (1 / α) - 1)` solving `P^{(\tilde{C₁})} = 1 / 2`. -/
def betaApproxMedianDose (α β : ℝ) : ℝ :=
  β * ((2 : ℝ) ^ (1 / α) - 1)

/-- Unfolding lemma for `betaApproxMedianDose`. -/
theorem betaApproxMedianDose_def (α β : ℝ) :
    betaApproxMedianDose α β = β * ((2 : ℝ) ^ (1 / α) - 1) := by
  rfl

/-- Mean-variance parameterization of `n_{50}`. -/
def betaApproxMedianDoseMV (μx vx : ℝ) : ℝ :=
  betaApproxMedianDose (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)

/-- Unfolding lemma for `betaApproxMedianDoseMV`. -/
theorem betaApproxMedianDoseMV_def (μx vx : ℝ) :
    betaApproxMedianDoseMV μx vx =
      betaApproxMedianDose (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) := by
  rfl

/-- For `0 < α, 0 < β`, `betaApproxMedianDose α β > 0`. -/
theorem betaApproxMedianDose_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < betaApproxMedianDose α β := by
  rw [betaApproxMedianDose_def]
  exact mul_pos hβ (sub_pos.mpr (Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα)))

/-- Exact median evaluation: `P^{(\tilde{C₁})}(α, β, n_{50}) = 1 / 2` for `0 < α, 0 < β`. -/
theorem betaApproxInfectionProb_medianDose {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaApproxInfectionProb α β (betaApproxMedianDose α β) = 1 / 2 := by
  rw [betaApproxInfectionProb_def, betaApproxMedianDose_def]
  have h1 : 1 + β * ((2 : ℝ) ^ (1 / α) - 1) / β = (2 : ℝ) ^ (1 / α) := by
    field_simp [hβ.ne']
    ring
  rw [h1, ← Real.rpow_mul zero_le_two, show (1 / α) * (-α) = -1 by field_simp [hα.ne']]
  norm_num

/-- At the median dose `n_{50}(α, β)`, `P^{(C₁)}(α, β, n_{50}) → 1 / 2` as `β → +∞`. -/
theorem tendsto_betaModel_at_medianDose_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun β : ℝ ↦ betaModelInfectionProb α β (betaApproxMedianDose α β))
      atTop (𝓝 (1 / 2)) := by
  obtain ⟨B, _, C, _, hbound⟩ := exists_abs_betaModel_sub_betaApprox_le hα
  have hdiff : Tendsto (fun β : ℝ ↦
      betaModelInfectionProb α β (betaApproxMedianDose α β) -
        betaApproxInfectionProb α β (betaApproxMedianDose α β)) atTop (𝓝 0) := by
    have hC : Tendsto (fun β : ℝ ↦ C / β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_nonneg _)
        ?_ hC)
    filter_upwards [eventually_ge_atTop B, eventually_gt_atTop 0] with β hβB hβ0
    rw [Real.norm_eq_abs]
    exact hbound β hβB (betaApproxMedianDose α β) (betaApproxMedianDose_pos hα hβ0).le
  have hmed : ∀ᶠ β : ℝ in atTop,
      betaApproxInfectionProb α β (betaApproxMedianDose α β) = 1 / 2 := by
    filter_upwards [eventually_gt_atTop 0] with β hβ0
    exact betaApproxInfectionProb_medianDose hα hβ0
  have hsum : Tendsto (fun β : ℝ ↦
      (betaModelInfectionProb α β (betaApproxMedianDose α β) -
        betaApproxInfectionProb α β (betaApproxMedianDose α β)) + 1 / 2)
      atTop (𝓝 (1 / 2)) := by
    simpa using hdiff.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  refine hsum.congr' ?_
  filter_upwards [hmed] with β hβ
  rw [hβ]
  ring

/-- Derivative of `P^{(\tilde{C₁})}(α, β, n)` with respect to dose `n`. -/
theorem hasDerivAt_betaApproxInfectionProb_dose {α β n : ℝ} (hβ : 0 < β) (hn : -β < n) :
    HasDerivAt (fun t ↦ betaApproxInfectionProb α β t)
      ((α / β) * (1 + n / β) ^ (-α - 1)) n := by
  have h1n : 0 < 1 + n / β := by
    rw [show 1 + n / β = (β + n) / β by field_simp [hβ.ne']]
    exact div_pos (by linarith) hβ
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / β) (1 / β) n := by
    simpa using ((hasDerivAt_id n).div_const β).const_add 1
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t / β) ^ (-α))
      ((1 / β) * (-α) * (1 + n / β) ^ (-α - 1)) n :=
    hlin.rpow_const (Or.inl h1n.ne')
  refine (((hasDerivAt_const n (1 : ℝ)).sub hpow).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [betaApproxInfectionProb_def])
  ring

/-- True slope `(α / β) * 2 ^ (-1 - 1 / α)` of `P^{(\tilde{C₁})}` at the median dose
`n_{50} = β * (2 ^ (1 / α) - 1)`. -/
def betaApproxMedianSlope (α β : ℝ) : ℝ :=
  (α / β) * (2 : ℝ) ^ (-1 - 1 / α)

/-- Unfolding lemma for `betaApproxMedianSlope`. -/
theorem betaApproxMedianSlope_def (α β : ℝ) :
    betaApproxMedianSlope α β = (α / β) * (2 : ℝ) ^ (-1 - 1 / α) := by
  rfl

/-- Mean-variance parameterization of `betaApproxMedianSlope`. -/
def betaApproxMedianSlopeMV (μx vx : ℝ) : ℝ :=
  betaApproxMedianSlope (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)

/-- Unfolding lemma for `betaApproxMedianSlopeMV`. -/
theorem betaApproxMedianSlopeMV_def (μx vx : ℝ) :
    betaApproxMedianSlopeMV μx vx =
      betaApproxMedianSlope (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) := by
  rfl

/-- Positivity of `betaApproxMedianSlope` for `0 < α, 0 < β`. -/
theorem betaApproxMedianSlope_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < betaApproxMedianSlope α β := by
  rw [betaApproxMedianSlope_def]
  positivity

/-- Exact derivative of `P^{(\tilde{C₁})}` at `n_{50}` equals `betaApproxMedianSlope α β`. -/
theorem hasDerivAt_betaApproxInfectionProb_at_medianDose {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt (fun t ↦ betaApproxInfectionProb α β t)
      (betaApproxMedianSlope α β) (betaApproxMedianDose α β) := by
  have hn := betaApproxMedianDose_pos hα hβ
  have hd := hasDerivAt_betaApproxInfectionProb_dose (α := α) hβ (by linarith)
  refine hd.congr_deriv ?_
  rw [betaApproxMedianDose_def, betaApproxMedianSlope_def]
  have h1 : 1 + β * ((2 : ℝ) ^ (1 / α) - 1) / β = (2 : ℝ) ^ (1 / α) := by
    field_simp [hβ.ne']
    ring
  rw [h1, ← Real.rpow_mul zero_le_two,
    show (1 / α) * (-α - 1) = -1 - 1 / α by field_simp [hα.ne']]

/-- Relationship between the expression `(α / β) * 2 ^ (1 - 1 / α)` and `betaApproxMedianSlope α β`:
`(α / β) * 2 ^ (1 - 1 / α) = 4 * betaApproxMedianSlope α β`. -/
theorem betaApproxPrintedSlope_eq_four_mul (α β : ℝ) :
    (α / β) * (2 : ℝ) ^ (1 - 1 / α) = 4 * betaApproxMedianSlope α β := by
  rw [betaApproxMedianSlope_def]
  have h2 : (2 : ℝ) ^ (1 - 1 / α) = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-1 - 1 / α) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  rw [h2]
  norm_num
  ring

/-- Explicit counterexample to `(α / β) * 2 ^ (1 - 1 / α)` and its `+1` binary logarithm: at
`(α, β) = (1, 1)` (`μ_x = 1 / 2, v_x = 1 / 12`), the median dose is `n_{50} = 1` and the exact
derivative of `P^{(\tilde{C₁})}(1, 1, n) = n / (1 + n)` at `n = 1` is `1 / 4` (`log₂ = -2`),
whereas those expressions evaluate to `1` (`log₂ = 0`). -/
theorem betaApproxPrintedSlope_counterexample :
    let α : ℝ := 1
    let β : ℝ := 1
    let μx : ℝ := 1 / 2
    let vx : ℝ := 1 / 12
    betaAlphaOfMoments μx vx = α ∧
    betaBetaOfMoments μx vx = β ∧
    betaApproxMedianDose α β = 1 ∧
    betaApproxInfectionProb α β 1 = 1 / 2 ∧
    deriv (fun t ↦ betaApproxInfectionProb α β t) 1 = 1 / 4 ∧
    (α / β) * (2 : ℝ) ^ (1 - 1 / α) = 1 ∧
    (α / β) * (2 : ℝ) ^ (1 - 1 / α) ≠ deriv (fun t ↦ betaApproxInfectionProb α β t) 1 ∧
    1 + Real.logb 2 (μx / (1 - μx)) - vx / (μx * (μx * (1 - μx) - vx)) = 0 ∧
    Real.logb 2 (deriv (fun t ↦ betaApproxInfectionProb α β t) 1) = -2 ∧
    (1 + Real.logb 2 (μx / (1 - μx)) - vx / (μx * (μx * (1 - μx) - vx))) ≠
      Real.logb 2 (deriv (fun t ↦ betaApproxInfectionProb α β t) 1) := by
  intro α β μx vx
  have hαeq : betaAlphaOfMoments μx vx = α := by rw [betaAlphaOfMoments_def]; norm_num [α, μx, vx]
  have hβeq : betaBetaOfMoments μx vx = β := by rw [betaBetaOfMoments_def]; norm_num [β, μx, vx]
  have hn50 : betaApproxMedianDose α β = 1 := by rw [betaApproxMedianDose_def]; norm_num [α, β]
  have hp50 : betaApproxInfectionProb α β 1 = 1 / 2 := by
    simpa [hn50] using betaApproxInfectionProb_medianDose (α := α) (β := β) one_pos one_pos
  have hd : deriv (fun t ↦ betaApproxInfectionProb α β t) 1 = 1 / 4 := by
    have hhas := hasDerivAt_betaApproxInfectionProb_at_medianDose (α := α) (β := β) one_pos one_pos
    rw [hn50, betaApproxMedianSlope_def] at hhas
    have hval : (α / β) * (2 : ℝ) ^ (-1 - 1 / α) = 1 / 4 := by dsimp [α, β]; norm_num
    rw [hval] at hhas
    exact hhas.deriv
  have hprint1 : (α / β) * (2 : ℝ) ^ (1 - 1 / α) = 1 := by dsimp [α, β]; norm_num
  have hprint2 : 1 + Real.logb 2 (μx / (1 - μx)) - vx / (μx * (μx * (1 - μx) - vx)) = 0 := by
    rw [show μx / (1 - μx) = 1 by norm_num [μx], Real.logb_one]
    norm_num [μx, vx]
  have hlog_true : Real.logb 2 (deriv (fun t ↦ betaApproxInfectionProb α β t) 1) = -2 := by
    rw [hd, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
  refine ⟨hαeq, hβeq, hn50, hp50, hd, hprint1, ?_, hprint2, hlog_true, ?_⟩
  · rw [hprint1, hd]; norm_num
  · rw [hprint2, hlog_true]; norm_num

/-- Repaired binary logarithm of the median slope
`f^{(\tilde{C₁})}(μ_x, v_x) = -1 + log₂ (μ_x / (1 - μ_x)) - v_x / (μ_x * (μ_x * (1 - μ_x) - v_x))`.
-/
def betaApproxLog2MedianSlope (μx vx : ℝ) : ℝ :=
  -1 + Real.logb 2 (μx / (1 - μx)) - vx / (μx * (μx * (1 - μx) - vx))

/-- Unfolding lemma for `betaApproxLog2MedianSlope`. -/
theorem betaApproxLog2MedianSlope_def (μx vx : ℝ) :
    betaApproxLog2MedianSlope μx vx =
      -1 + Real.logb 2 (μx / (1 - μx)) - vx / (μx * (μx * (1 - μx) - vx)) := by
  rfl

/-- Exact binary-log slope identity in `(μ_x, v_x)` coordinates. -/
theorem logb_two_betaApproxMedianSlopeMV {μx vx : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    Real.logb 2 (betaApproxMedianSlopeMV μx vx) = betaApproxLog2MedianSlope μx vx := by
  rw [betaApproxMedianSlopeMV_def, betaApproxMedianSlope_def, betaApproxLog2MedianSlope_def]
  have hα := betaAlphaOfMoments_pos hμ.1 hvx.1 hvx.2
  have hβ := betaBetaOfMoments_pos hμ.2 hvx.1 hvx.2
  have hrat : betaAlphaOfMoments μx vx / betaBetaOfMoments μx vx = μx / (1 - μx) :=
    betaAlphaOfMoments_div_betaBetaOfMoments hvx.1 hvx.2
  have hdiv_pos : 0 < betaAlphaOfMoments μx vx / betaBetaOfMoments μx vx := div_pos hα hβ
  have hpow_ne : (2 : ℝ) ^ (-1 - 1 / betaAlphaOfMoments μx vx) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  rw [Real.logb_mul hdiv_pos.ne' hpow_ne, Real.logb_rpow two_pos (by norm_num), hrat]
  have hinv : 1 / betaAlphaOfMoments μx vx = vx / (μx * (μx * (1 - μx) - vx)) := by
    rw [betaAlphaOfMoments_def]
    rw [betaMaxVar_def] at hvx
    have hdiff : 0 < μx * (1 - μx) - vx := sub_pos.mpr hvx.2
    field_simp [hμ.1.ne', hvx.1.ne', hdiff.ne']
  rw [hinv]
  ring

/-- Partial derivative of `betaApproxLog2MedianSlope μx` with respect to `v_x`:
`-(1 - μ_x) / (v_x - μ_x * (1 - μ_x)) ^ 2`. -/
theorem hasDerivAt_betaApproxLog2MedianSlope {μx vx : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    HasDerivAt (fun v ↦ betaApproxLog2MedianSlope μx v)
      (-(1 - μx) / (vx - μx * (1 - μx)) ^ 2) vx := by
  have hmax : vx < μx * (1 - μx) := by simpa [betaMaxVar_def] using hvx.2
  have hden0 : μx * (1 - μx) - vx ≠ 0 := (sub_pos.mpr hmax).ne'
  have hden1 : vx - μx * (1 - μx) ≠ 0 := by linarith
  have hlin : HasDerivAt (fun v : ℝ ↦ μx * (μx * (1 - μx) - v)) (-μx) vx := by
    refine ((((hasDerivAt_id vx).neg.const_add (μx * (1 - μx))).const_mul μx).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by simp [sub_eq_add_neg])
    ring
  have hdiv : HasDerivAt (fun v : ℝ ↦ v / (μx * (μx * (1 - μx) - v)))
      ((1 * (μx * (μx * (1 - μx) - vx)) - vx * (-μx)) /
        (μx * (μx * (1 - μx) - vx)) ^ 2) vx :=
    (hasDerivAt_id vx).div hlin (mul_ne_zero hμ.1.ne' hden0)
  refine (((hasDerivAt_const vx (-1 + Real.logb 2 (μx / (1 - μx)))).sub hdiv).congr_deriv
    ?_).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  · field_simp [hμ.1.ne', hden0, hden1]
    ring
  · simp only [Pi.sub_apply, betaApproxLog2MedianSlope_def]

/-- Adding constant `+2` (`+1` vs. `-1`) preserves the partial derivative with respect to `v_x`. -/
theorem hasDerivAt_betaApproxPrintedLog2MedianSlope {μx vx : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    HasDerivAt (fun v ↦ 1 + Real.logb 2 (μx / (1 - μx)) - v / (μx * (μx * (1 - μx) - v)))
      (-(1 - μx) / (vx - μx * (1 - μx)) ^ 2) vx := by
  refine (((hasDerivAt_const vx (2 : ℝ)).add
    (hasDerivAt_betaApproxLog2MedianSlope hμ hvx)).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ ?_)
  · ring
  · simp only [Pi.add_apply, betaApproxLog2MedianSlope_def]
    ring

/-- `betaApproxLog2MedianSlope μx` is strictly decreasing in `v_x` on `(0, v_max(μ_x))`. -/
theorem betaApproxLog2MedianSlope_strictAntiOn_var {μx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun v ↦ betaApproxLog2MedianSlope μx v) (Set.Ioo 0 (betaMaxVar μx)) := by
  have hcont : ContinuousOn (fun v ↦ betaApproxLog2MedianSlope μx v) (Set.Ioo 0 (betaMaxVar μx)) :=
    fun v hv ↦ (hasDerivAt_betaApproxLog2MedianSlope hμ hv).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (betaMaxVar μx)) hcont fun v hv ↦ ?_
  rw [interior_Ioo] at hv
  rw [(hasDerivAt_betaApproxLog2MedianSlope hμ hv).deriv]
  have hlt : v < μx * (1 - μx) := by simpa [betaMaxVar_def] using hv.2
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hμ.2))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne))

/-- For every `μ_x ∈ (0, 1)`, the median-dose slope `betaApproxMedianSlopeMV μx v` of
`betaApproxInfectionProb` is strictly decreasing in the infectivity variance `v` on
`(0, v_max(μ_x))`. -/
theorem betaApproxMedianSlopeMV_strictAntiOn_var {μx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun v ↦ betaApproxMedianSlopeMV μx v) (Set.Ioo 0 (betaMaxVar μx)) := by
  intro v₁ hv₁ v₂ hv₂ hv
  have hlog : betaApproxLog2MedianSlope μx v₂ < betaApproxLog2MedianSlope μx v₁ :=
    betaApproxLog2MedianSlope_strictAntiOn_var hμ hv₁ hv₂ hv
  rw [← logb_two_betaApproxMedianSlopeMV hμ hv₁, ← logb_two_betaApproxMedianSlopeMV hμ hv₂] at hlog
  have hs₁ : 0 < betaApproxMedianSlopeMV μx v₁ := by
    rw [betaApproxMedianSlopeMV_def]
    exact betaApproxMedianSlope_pos (betaAlphaOfMoments_pos hμ.1 hv₁.1 hv₁.2)
      (betaBetaOfMoments_pos hμ.2 hv₁.1 hv₁.2)
  have hs₂ : 0 < betaApproxMedianSlopeMV μx v₂ := by
    rw [betaApproxMedianSlopeMV_def]
    exact betaApproxMedianSlope_pos (betaAlphaOfMoments_pos hμ.1 hv₂.1 hv₂.2)
      (betaBetaOfMoments_pos hμ.2 hv₂.1 hv₂.2)
  rw [Real.logb, Real.logb] at hlog
  have hln := (div_lt_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp hlog
  exact (Real.log_lt_log_iff hs₂ hs₁).mp hln

/-! ### Boundary limits of `P^{(\tilde{C₁})}` and comparison with `P^{(C₁)}` -/

private lemma tendsto_mul_log_one_add_div_nhdsGT_zero {n : ℝ} (hn : 0 ≤ n) :
    Tendsto (fun b : ℝ ↦ b * Real.log (1 + n / b)) (𝓝[>] 0) (𝓝 0) := by
  rcases eq_or_lt_of_le hn with rfl | hn0
  · simp
  · have h1 : Tendsto (fun b : ℝ ↦ b * Real.log (b + n)) (𝓝[>] 0) (𝓝 0) := by
      have hadd : ContinuousAt (fun b : ℝ ↦ b + n) 0 :=
        (continuous_id.add continuous_const).continuousAt
      have hlog : ContinuousAt Real.log ((fun b : ℝ ↦ b + n) 0) := by
        simpa using Real.continuousAt_log hn0.ne'
      have hcont : ContinuousAt (fun b : ℝ ↦ b * Real.log (b + n)) 0 :=
        continuousAt_id.mul (ContinuousAt.comp (f := fun b : ℝ ↦ b + n) hlog hadd)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun b : ℝ ↦ b * Real.log b) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_comm] using _root_.tendsto_log_mul_rpow_nhdsGT_zero one_pos
    have hsub : Tendsto (fun b : ℝ ↦ b * Real.log (b + n) - b * Real.log b) (𝓝[>] 0) (𝓝 0) := by
      simpa using h1.sub h2
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    rw [show 1 + n / b = (b + n) / b by field_simp [hb.ne'],
      Real.log_div (by linarith) hb.ne']
    ring

private lemma tendsto_betaApprox_at_zero_params {ι : Type*} {l : Filter ι}
    {μ a b : ι → ℝ} {μ₀ n : ℝ} (hμ₀ : μ₀ < 1) (hn : 0 ≤ n)
    (hμ : Tendsto μ l (𝓝 μ₀))
    (ha : Tendsto a l (𝓝[>] 0))
    (hb : Tendsto b l (𝓝[>] 0))
    (h_ratio : ∀ᶠ i in l, a i / b i = μ i / (1 - μ i)) :
    Tendsto (fun i ↦ betaApproxInfectionProb (a i) (b i) n) l (𝓝 0) := by
  have hrat_lim : Tendsto (fun i ↦ μ i / (1 - μ i)) l (𝓝 (μ₀ / (1 - μ₀))) :=
    hμ.div (tendsto_const_nhds.sub hμ) (sub_pos.mpr hμ₀).ne'
  have hlog_lim : Tendsto (fun i ↦ b i * Real.log (1 + n / b i)) l (𝓝 0) :=
    (tendsto_mul_log_one_add_div_nhdsGT_zero hn).comp hb
  have hprod : Tendsto (fun i ↦ Real.exp (-((μ i / (1 - μ i)) * (b i * Real.log (1 + n / b i)))))
      l (𝓝 1) := by
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp (hrat_lim.mul hlog_lim).neg
    simpa [Function.comp_def] using hcomp
  have hexp_lim :
      Tendsto (fun i ↦ 1 - Real.exp (-((μ i / (1 - μ i)) * (b i * Real.log (1 + n / b i)))))
        l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
  refine hexp_lim.congr' ?_
  filter_upwards [ha (self_mem_nhdsWithin), hb (self_mem_nhdsWithin), h_ratio] with i hai hbi hr
  have h1n : 0 < 1 + n / b i := by linarith [div_nonneg hn hbi.le]
  rw [betaApproxInfectionProb_def, Real.rpow_def_of_pos h1n, ← hr]
  congr 2
  field_simp [hbi.ne']

/-- Boundary collapse of `P^{(\tilde{C₁})}` at `μ_x^-(v_x)`: for `0 < v_x < 1 / 4` and `0 ≤ n`,
`P^{(\tilde{C₁})}(μ_x, v_x, n) → 0` as `μ_x ↘ μ_x^-(v_x)`. -/
theorem tendsto_betaApproxInfectionProbMV_meanLower {vx n : ℝ}
    (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) (hn : 0 ≤ n) :
    Tendsto (fun μx ↦ betaApproxInfectionProbMV μx vx n)
      (𝓝[>] (betaMeanLower vx)) (𝓝 0) := by
  have hm_mem := betaMeanLower_mem_Ioo hvx0 hvx1
  have hl : Tendsto id (𝓝[>] (betaMeanLower vx)) (𝓝 (betaMeanLower vx)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨ha, hb, _, hr⟩ := tendsto_betaMoments_at_endpoint hvx0 hvx1 hm_mem
    (betaMaxVar_betaMeanLower hvx1.le) hl (meanLower_mem_Ioo_eventually hvx0 hvx1)
  exact (tendsto_betaApprox_at_zero_params hm_mem.2 hn hl ha hb hr).congr
    fun _ ↦ (betaApproxInfectionProbMV_def _ _ _).symm

/-- Boundary collapse of `P^{(\tilde{C₁})}` at `μ_x^+(v_x)`: for `0 < v_x < 1 / 4` and `0 ≤ n`,
`P^{(\tilde{C₁})}(μ_x, v_x, n) → 0` as `μ_x ↗ μ_x^+(v_x)`. -/
theorem tendsto_betaApproxInfectionProbMV_meanUpper {vx n : ℝ}
    (hvx0 : 0 < vx) (hvx1 : vx < 1 / 4) (hn : 0 ≤ n) :
    Tendsto (fun μx ↦ betaApproxInfectionProbMV μx vx n)
      (𝓝[<] (betaMeanUpper vx)) (𝓝 0) := by
  have hm_mem := betaMeanUpper_mem_Ioo hvx0 hvx1
  have hl : Tendsto id (𝓝[<] (betaMeanUpper vx)) (𝓝 (betaMeanUpper vx)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨ha, hb, _, hr⟩ := tendsto_betaMoments_at_endpoint hvx0 hvx1 hm_mem
    (betaMaxVar_betaMeanUpper hvx1.le) hl (meanUpper_mem_Ioo_eventually hvx0 hvx1)
  exact (tendsto_betaApprox_at_zero_params hm_mem.2 hn hl ha hb hr).congr
    fun _ ↦ (betaApproxInfectionProbMV_def _ _ _).symm

/-- Boundary collapse of `P^{(\tilde{C₁})}` at maximal variance `v_x ↗ v_max(μ_x)`: for
`μ_x ∈ (0, 1)` and `0 ≤ n`, `P^{(\tilde{C₁})}(μ_x, v_x, n) → 0`. -/
theorem tendsto_betaApproxInfectionProbMV_vmax {μx n : ℝ}
    (hμ0 : 0 < μx) (hμ1 : μx < 1) (hn : 0 ≤ n) :
    Tendsto (fun vx ↦ betaApproxInfectionProbMV μx vx n)
      (𝓝[<] (betaMaxVar μx)) (𝓝 0) := by
  obtain ⟨ha, hb, _, hr⟩ := tendsto_betaMoments_at_vmax hμ0 hμ1
  exact (tendsto_betaApprox_at_zero_params hμ1 hn tendsto_const_nhds ha hb hr).congr
    fun _ ↦ (betaApproxInfectionProbMV_def _ _ _).symm

/-- Small-variance limit of `P^{(\tilde{C₁})}`: for `μ_x ∈ (0, 1)` and `n : ℝ`,
`P^{(\tilde{C₁})}(μ_x, v_x, n) → 1 - exp (-n * μ_x / (1 - μ_x))` as `v_x ↘ 0`. -/
theorem tendsto_betaApproxInfectionProbMV_zero {μx : ℝ}
    (hμ0 : 0 < μx) (hμ1 : μx < 1) (n : ℝ) :
    Tendsto (fun vx ↦ betaApproxInfectionProbMV μx vx n)
      (𝓝[>] 0) (𝓝 (1 - Real.exp (-n * μx / (1 - μx)))) := by
  let l := 𝓝[>] (0 : ℝ)
  have hmax_pos : 0 < betaMaxVar μx := betaMaxVar_pos_iff.mpr ⟨hμ0, hμ1⟩
  have hvx_mem : ∀ᶠ vx in l, vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx) :=
    Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hmax_pos))
  obtain ⟨hb_atTop, _⟩ := tendsto_betaBetaOfMoments_nhdsGT_zero hμ0 hμ1
  have hblog : Tendsto (fun b : ℝ ↦ b * Real.log (1 + n / b)) atTop (𝓝 n) := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
      have hs' : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log (1 + u)) (𝓝[≠] 0) (𝓝 1) := by
        simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
      have hu : Tendsto (fun b : ℝ ↦ n / b) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with b hb
        exact div_ne_zero hn0 hb.ne'
      have hcomp := (hs'.comp hu).const_mul n
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with b hb
      dsimp only [Function.comp_def]
      field_simp [hn0, hb.ne']
  have hlim : Tendsto (fun vx ↦
      1 - Real.exp (-(μx / (1 - μx)) * (betaBetaOfMoments μx vx *
        Real.log (1 + n / betaBetaOfMoments μx vx))))
      l (𝓝 (1 - Real.exp (-n * μx / (1 - μx)))) := by
    have harg := (tendsto_const_nhds (x := -(μx / (1 - μx)))).mul (hblog.comp hb_atTop)
    have harg' : Tendsto (fun vx ↦
        -(μx / (1 - μx)) * (betaBetaOfMoments μx vx *
          Real.log (1 + n / betaBetaOfMoments μx vx))) l (𝓝 (-n * μx / (1 - μx))) := by
      simpa [show -(μx / (1 - μx)) * n = -n * μx / (1 - μx) by ring] using harg
    exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp harg')
  refine hlim.congr' ?_
  filter_upwards [hvx_mem, hb_atTop.eventually_gt_atTop (max 0 (-n))] with vx hv hβn
  have hβ : 0 < betaBetaOfMoments μx vx := lt_of_le_of_lt (le_max_left _ _) hβn
  have h1n : 0 < 1 + n / betaBetaOfMoments μx vx := by
    have hbn : 0 < betaBetaOfMoments μx vx + n := by
      linarith [lt_of_le_of_lt (le_max_right _ _) hβn]
    rw [show 1 + n / betaBetaOfMoments μx vx =
        (betaBetaOfMoments μx vx + n) / betaBetaOfMoments μx vx by field_simp [hβ.ne']]
    exact div_pos hbn hβ
  have hrat := betaAlphaOfMoments_div_betaBetaOfMoments hv.1 hv.2
  rw [betaApproxInfectionProbMV_def, betaApproxInfectionProb_def, Real.rpow_def_of_pos h1n, ← hrat]
  congr 2
  field_simp [hβ.ne']

/-- Near `v_max(μ_x)`, the exact Beta model `P^{(C₁)}` strictly exceeds its approximation
`P^{(\tilde{C₁})}`. -/
theorem betaApproxInfectionProbMV_lt_betaModelInfectionProbMV_near_vmax {μx n : ℝ}
    (hμ0 : 0 < μx) (hμ1 : μx < 1) (hn : 0 < n) :
    ∀ᶠ vx in 𝓝[<] (betaMaxVar μx),
      betaApproxInfectionProbMV μx vx n < betaModelInfectionProbMV μx vx n := by
  have h1 := tendsto_betaApproxInfectionProbMV_vmax hμ0 hμ1 hn.le
  have h2 := tendsto_betaModelInfectionProbMV_vmax hμ0 hμ1 hn
  exact (h1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < μx / 2))).mp
    ((h2.eventually (lt_mem_nhds (by linarith : μx / 2 < μx))).mono fun _ hgt hlt ↦ hlt.trans hgt)

/-! ### Repair and counterexample for the `v_x ↘ 0` survival-base inequality -/

/-- Exponential upper bound for `μ_x ∈ (0, 1)`: `exp (-μ_x / (1 - μ_x)) < 1 - μ_x`. -/
theorem exp_neg_div_one_sub_lt_one_sub {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1) :
    Real.exp (-μx / (1 - μx)) < 1 - μx := by
  have h1μ : 0 < 1 - μx := sub_pos.mpr hμ1
  have hpos : 0 < μx / (1 - μx) := div_pos hμ0 h1μ
  have hexp : 1 + μx / (1 - μx) < Real.exp (μx / (1 - μx)) := by
    linarith [Real.add_one_lt_exp hpos.ne']
  have hinv_eq : (1 - μx)⁻¹ = 1 + μx / (1 - μx) := by
    field_simp [h1μ.ne']
    ring
  rw [← hinv_eq] at hexp
  have hrec := (inv_lt_inv₀ (Real.exp_pos (μx / (1 - μx))) (inv_pos.mpr h1μ)).mpr hexp
  rwa [inv_inv, ← Real.exp_neg, ← neg_div] at hrec

/-- Explicit counterexample at `μ_x = 1 / 2` to the reversed inequality
`exp (-μ_x / (1 - μ_x)) > 1 - μ_x`: `exp (-1) < 1 / 2`. -/
theorem line760_inequality_counterexample :
    let μx : ℝ := 1 / 2
    μx ∈ Set.Ioo (0 : ℝ) 1 ∧
    Real.exp (-μx / (1 - μx)) = Real.exp (-1) ∧
    1 - μx = 1 / 2 ∧
    Real.exp (-μx / (1 - μx)) < 1 - μx ∧
    ¬ (1 - μx < Real.exp (-μx / (1 - μx))) := by
  intro μx
  have hlt := exp_neg_div_one_sub_lt_one_sub (by norm_num : (0 : ℝ) < μx) (by norm_num : μx < 1)
  have he1 : Real.exp (-μx / (1 - μx)) = Real.exp (-1) := by norm_num [μx]
  have he2 : 1 - μx = 1 / 2 := by norm_num [μx]
  exact ⟨⟨by norm_num, by norm_num⟩, he1, he2, hlt, not_lt.mpr hlt.le⟩

/-- True `v_x ↘ 0` limit comparison for all `μ_x ∈ (0, 1)` and `n > 0`:
`1 - (1 - μ_x) ^ n < 1 - exp (-n * μ_x / (1 - μ_x))`. -/
theorem one_sub_rpow_lt_one_sub_exp_lim {μx n : ℝ}
    (hμ0 : 0 < μx) (hμ1 : μx < 1) (hn : 0 < n) :
    1 - (1 - μx) ^ n < 1 - Real.exp (-n * μx / (1 - μx)) := by
  have hlt := exp_neg_div_one_sub_lt_one_sub hμ0 hμ1
  have hrpow : (Real.exp (-μx / (1 - μx))) ^ n < (1 - μx) ^ n :=
    Real.rpow_lt_rpow (Real.exp_pos _).le hlt hn
  rw [← Real.exp_mul, show (-μx / (1 - μx)) * n = -n * μx / (1 - μx) by ring] at hrpow
  exact sub_lt_sub_left hrpow 1

/-- Natural-dose corollary of the `v_x ↘ 0` limit comparison for `1 ≤ n`. -/
theorem one_sub_pow_lt_one_sub_exp_lim {μx : ℝ} (hμ0 : 0 < μx) (hμ1 : μx < 1)
    {n : ℕ} (hn : 0 < n) :
    homogeneousInfectionProb μx n < 1 - Real.exp (-(n : ℝ) * μx / (1 - μx)) := by
  have h := one_sub_rpow_lt_one_sub_exp_lim hμ0 hμ1 (Nat.cast_pos.mpr hn)
  simpa [homogeneousInfectionProb_def, Real.rpow_natCast] using h

/-! ### Concrete domain and median-slope witnesses -/

/-- Concrete domain and median-slope witness (`n = 5`, `v_x ∈ {0.08, 0.18}`, `μ_x ∈ {0.1, 0.5}`,
and small-infectivity median-slope decay at `μ_x = 0.1`). -/
theorem fig5_and_slope_witness :
    let vx₁ : ℝ := 2 / 25
    let vx₂ : ℝ := 9 / 50
    let μa : ℝ := 1 / 10
    let μb : ℝ := 1 / 2
    betaMeanLower vx₁ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    betaMeanUpper vx₁ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
    betaMeanLower vx₂ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    betaMeanUpper vx₂ ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
    betaMaxVar μa = 9 / 100 ∧
    betaMaxVar μb = 1 / 4 ∧
    homogeneousInfectionProb μa 5 < 1 - Real.exp (-(5 : ℝ) * μa / (1 - μa)) ∧
    homogeneousInfectionProb μb 5 < 1 - Real.exp (-(5 : ℝ) * μb / (1 - μb)) ∧
    betaApproxMedianSlopeMV μa (1 / 200) < betaApproxMedianSlopeMV μa (1 / 1000) := by
  intro vx₁ vx₂ μa μb
  have h1 := betaMeanLower_mem_Ioo_half (by norm_num : (0 : ℝ) < vx₁) (by norm_num : vx₁ < 1 / 4)
  have h2 := betaMeanUpper_mem_Ioo_half (by norm_num : (0 : ℝ) < vx₁) (by norm_num : vx₁ < 1 / 4)
  have h3 := betaMeanLower_mem_Ioo_half (by norm_num : (0 : ℝ) < vx₂) (by norm_num : vx₂ < 1 / 4)
  have h4 := betaMeanUpper_mem_Ioo_half (by norm_num : (0 : ℝ) < vx₂) (by norm_num : vx₂ < 1 / 4)
  have hma : betaMaxVar μa = 9 / 100 := by rw [betaMaxVar_def]; norm_num [μa]
  have hmb : betaMaxVar μb = 1 / 4 := by rw [betaMaxVar_def]; norm_num [μb]
  have hla := one_sub_pow_lt_one_sub_exp_lim (by norm_num : (0 : ℝ) < μa) (by norm_num : μa < 1)
    (by norm_num : 0 < 5)
  have hlb := one_sub_pow_lt_one_sub_exp_lim (by norm_num : (0 : ℝ) < μb) (by norm_num : μb < 1)
    (by norm_num : 0 < 5)
  have hslope : betaApproxMedianSlopeMV μa (1 / 200) < betaApproxMedianSlopeMV μa (1 / 1000) := by
    refine betaApproxMedianSlopeMV_strictAntiOn_var ⟨by norm_num, by norm_num⟩ ?_ ?_ (by norm_num)
    · rw [Set.mem_Ioo, hma]; norm_num
    · rw [Set.mem_Ioo, hma]; norm_num
  exact ⟨h1, h2, h3, h4, hma, hmb, hla, hlb, hslope⟩

end Papers.arxiv_2404_00822
