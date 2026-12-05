module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22703.Defs

import PaperLib.Analysis.Asymptotics.RegularVariation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Papers.arxiv_2410_22703.OrderAlignment
import Papers.arxiv_2410_22703.RenyiOrderStats
import Papers.arxiv_2410_22703.WeightHillCLT
import Papers.arxiv_2410_22703.WeightSpacings
import TauCeti.Probability.Quantile

/-!
# Tail Lower Bound, Variance Comparisons, and Degree-Based Hill Approximation

Formalizes the survival implication `\eqref{eq:Tlower}` of Section 2.2, the asymptotic variance
comparisons of Sections 4.1–4.2, and the Hill case of Lemma 13 (`\label{lem:hill_approx}`,
Section 6.6) from Cirkovic, Wang, and Cline (*"On tail inference in scale-free inhomogeneous
random graphs"*, `arXiv:2410.22703`).

## Main declarations

* `Papers.«arxiv-2410.22703».tail_lower_of_hasLowerQuantileSpacing`: survival lower bound
  `\eqref{eq:Tlower}` implied by `HasLowerQuantileSpacing`.
* `Papers.«arxiv-2410.22703».hillAsympVar_lt_pickandsAsympVar`,
  `Papers.«arxiv-2410.22703».hillAsympVar_lt_pwmAsympVar`: variance comparisons
  `τ^{Hill} < τ^{Pick}` and `τ^{Hill} < τ^{PWM}`.
* `Papers.«arxiv-2410.22703».lem_hill_approx_norrosReittu`,
  `Papers.«arxiv-2410.22703».lem_hill_approx_chungLu`: Lemma 13 (`\label{lem:hill_approx}`) for the
  Hill estimator.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 2.2 `\eqref{eq:Tlower}`, Sections 4.1–4.2, and Section 6.6 `\label{sec:tail_approx}`,
`\label{lem:hill_approx}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22703

/-! ### 1. Survival Bound (`\eqref{eq:Tlower}`) and Variance Comparisons -/

section SurvivalAndVariances

private lemma tendsto_tailQuantile_atTop_of_hrv {μ : Measure ℝ} {α : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) :
    Tendsto (tailQuantile μ) atTop atTop := by
  obtain ⟨hα, hrvU⟩ := hrv
  have h1 : (tailQuantile μ) =ᶠ[atTop]
      fun t : ℝ ↦ t ^ α⁻¹ * (t ^ (-α⁻¹) * tailQuantile μ t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]
  have hL : Asymptotics.IsSlowlyVarying (fun t : ℝ ↦ t ^ (-α⁻¹) * tailQuantile μ t) :=
    Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrvU
  have hmU : Measurable (tailQuantile μ) := (Measure.measurable_quantile μ).comp
    (measurable_const.sub (measurable_const.div measurable_id))
  have hmL : Measurable (fun t : ℝ ↦ t ^ (-α⁻¹) * tailQuantile μ t) :=
    (measurable_id.pow_const (-α⁻¹)).mul hmU
  have heps : 0 < (2 * α)⁻¹ := inv_pos.mpr (by linarith)
  have h_prod := hL.tendsto_rpow_mul_atTop hmL heps
  have h_split : ∀ᶠ t : ℝ in atTop,
      t ^ (2 * α)⁻¹ * (t ^ (-α⁻¹) * tailQuantile μ t) ≤ tailQuantile μ t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), hrvU.eventually_pos] with t ht1 hUt
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    rw [← mul_assoc, ← Real.rpow_add ht_pos]
    have hexp : (2 * α)⁻¹ + -α⁻¹ ≤ 0 := by
      have : (2 * α)⁻¹ + -α⁻¹ = -(2 * α)⁻¹ := by field_simp [hα.ne']; ring
      rw [this]; linarith
    have hrle : t ^ ((2 * α)⁻¹ + -α⁻¹) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 hexp
    exact (mul_le_mul_of_nonneg_right hrle hUt.le).trans_eq (one_mul _)
  exact tendsto_atTop_mono' atTop h_split h_prod

/-- **Survival implication of lower quantile spacing (`\eqref{eq:Tlower}`)**: under
`HasRegularlyVaryingTailQuantile μ α` and `HasLowerQuantileSpacing μ α η t₀`, for every
`z ≥ tailQuantile μ t₀` and `x ≥ 1`, `0 < 1 - cdf μ z` and
`(1 - cdf μ (z * x)) / (1 - cdf μ z) ≥ ((x - η) / (1 - η)) ^ (-α)`. -/
theorem tail_lower_of_hasLowerQuantileSpacing {μ : Measure ℝ}
    {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {z x : ℝ}
    (hz : tailQuantile μ t₀ ≤ z) (hx : 1 ≤ x) :
    0 < 1 - cdf μ z ∧
      ((x - η) / (1 - η)) ^ (-α) ≤ (1 - cdf μ (z * x)) / (1 - cdf μ z) := by
  obtain ⟨hα, hη0, hη1, ht₀_pos, hU_low⟩ := hlow
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp
    ((tendsto_tailQuantile_atTop_of_hrv hrv).eventually_gt_atTop z)
  let t₁ := max 2 s₀
  have h1t₁ : 1 < t₁ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have ht₁_pos : 0 < t₁ := zero_lt_one.trans h1t₁
  have hz_lt : z < tailQuantile μ t₁ := hs₀ t₁ (le_max_right _ _)
  have hq0 : 0 < 1 - 1 / t₁ := sub_pos.mpr ((div_lt_one ht₁_pos).mpr h1t₁)
  have hq1 : 1 - 1 / t₁ < 1 := sub_lt_self 1 (one_div_pos.mpr ht₁_pos)
  have hcdf_lt : cdf μ z < 1 := ((μ.lt_quantile_iff hq0 hq1).mp hz_lt).trans hq1
  have hsurv_pos : 0 < 1 - cdf μ z := sub_pos.mpr hcdf_lt
  refine ⟨hsurv_pos, ?_⟩
  let t : ℝ := (1 - cdf μ z)⁻¹
  have ht_ge1 : 1 ≤ t := (one_le_inv₀ hsurv_pos).mpr (by linarith [cdf_nonneg μ z])
  have ht_ge_t₀ : t₀ ≤ t := by
    by_cases ht01 : t₀ ≤ 1
    · exact ht01.trans ht_ge1
    · have h1t0 : 1 < t₀ := lt_of_not_ge ht01
      have h0' : 0 < 1 - 1 / t₀ := sub_pos.mpr ((div_lt_one ht₀_pos).mpr h1t0)
      have h1' : 1 - 1 / t₀ < 1 := sub_lt_self 1 (one_div_pos.mpr ht₀_pos)
      have hcdf_ge : 1 - 1 / t₀ ≤ cdf μ z := (μ.quantile_le_iff h0' h1').mp hz
      have hle : 1 - cdf μ z ≤ t₀⁻¹ := by rw [← one_div]; linarith
      exact (le_inv_comm₀ ht₀_pos hsurv_pos).mpr hle
  let y : ℝ := ((x - η) / (1 - η)) ^ α
  have hxy_base : 1 ≤ (x - η) / (1 - η) := by
    rw [one_le_div (sub_pos.mpr hη1)]; linarith
  have hy_ge1 : 1 ≤ y := Real.one_le_rpow hxy_base hα.le
  have hy_pos : 0 < y := zero_lt_one.trans_le hy_ge1
  have hy_rpow : (1 - η) * y ^ α⁻¹ + η = x := by
    have hpow : y ^ α⁻¹ = (x - η) / (1 - η) := by
      dsimp only [y]
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hα.ne', Real.rpow_one]
    rw [hpow, mul_div_cancel₀ _ (sub_pos.mpr hη1).ne']; ring
  have h_all_gt : ∀ s > t, cdf μ (z * x) < 1 - 1 / (s * y) := by
    intro s hs
    have hs_gt1 : 1 < s := lt_of_le_of_lt ht_ge1 hs
    have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
    have hs0 : 0 < 1 - 1 / s := sub_pos.mpr ((div_lt_one hs_pos).mpr hs_gt1)
    have hs1 : 1 - 1 / s < 1 := sub_lt_self 1 (one_div_pos.mpr hs_pos)
    have hlt_s : cdf μ z < 1 - 1 / s := by
      have hdiv : 1 / s < 1 - cdf μ z := (one_div_lt hs_pos hsurv_pos).mpr (by simpa [t] using hs)
      linarith
    have hz_lt_Us : z < tailQuantile μ s := by
      rw [tailQuantile_apply]; exact (μ.lt_quantile_iff hs0 hs1).mpr hlt_s
    have hUsy_gt : z * x < tailQuantile μ (s * y) := by
      have hlow_s := hU_low s (ht_ge_t₀.trans hs.le) y hy_ge1
      rw [hy_rpow] at hlow_s
      rcases le_or_gt (tailQuantile μ s) 0 with hUs0 | hUs0
      · have hUt₀_pos : 0 < tailQuantile μ t₀ := by
          obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hrv.2.eventually_pos
          have hUtx := hT₁ (t₀ * max 1 (T₁ / t₀)) ((div_le_iff₀' ht₀_pos).mp (le_max_right _ _))
          by_contra! hle0
          have hpos_lhs : 0 < (1 - η) * (max 1 (T₁ / t₀)) ^ α⁻¹ + η := by
            linarith [mul_pos (sub_pos.mpr hη1)
              (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 (T₁ / t₀))) α⁻¹)]
          exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hUtx.le hle0)
            (hpos_lhs.trans_le (hU_low t₀ le_rfl (max 1 (T₁ / t₀)) (le_max_left _ _)))
        linarith
      · have hxUs := (le_div_iff₀ hUs0).mp hlow_s
        rw [mul_comm x (tailQuantile μ s)] at hxUs
        exact (mul_lt_mul_of_pos_right hz_lt_Us (zero_lt_one.trans_le hx)).trans_le hxUs
    have hsy_gt1 : 1 < s * y := one_lt_mul_of_lt_of_le hs_gt1 hy_ge1
    have hsy_pos : 0 < s * y := zero_lt_one.trans hsy_gt1
    have hsy0 : 0 < 1 - 1 / (s * y) := sub_pos.mpr ((div_lt_one hsy_pos).mpr hsy_gt1)
    have hsy1 : 1 - 1 / (s * y) < 1 := sub_lt_self 1 (one_div_pos.mpr hsy_pos)
    exact (μ.lt_quantile_iff hsy0 hsy1).mp hUsy_gt
  have hcdf_le : cdf μ (z * x) ≤ 1 - 1 / (t * y) := by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
    have hcont_r : ContinuousWithinAt (fun s : ℝ ↦ 1 - 1 / (s * y)) (Set.Ioi t) t :=
      (continuousAt_const.sub (continuousAt_const.div (continuousAt_id.mul continuousAt_const)
        (mul_ne_zero ht_pos.ne' hy_pos.ne'))).continuousWithinAt
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hcont_r ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h_all_gt s hs).le
  have hsurv_ge : y⁻¹ * (1 - cdf μ z) ≤ 1 - cdf μ (z * x) := by
    have h1 : 1 / (t * y) = y⁻¹ * (1 - cdf μ z) := by
      dsimp only [t]; rw [one_div, mul_inv, inv_inv, mul_comm]
    linarith
  rw [le_div_iff₀ hsurv_pos]
  have hrpow : ((x - η) / (1 - η)) ^ (-α) = y⁻¹ := by
    dsimp only [y]; rw [Real.rpow_neg (by positivity)]
  rw [hrpow]; exact hsurv_ge

/-- Asymptotic variance comparison (`Section 4.1`): for all `γ > 0`,
`hillAsympVar γ < γ ^ 2 / (2 * (Real.log 2) ^ 2) < pickandsAsympVar γ`. -/
theorem hillAsympVar_lt_pickandsAsympVar {γ : ℝ} (hγ : 0 < γ) :
    hillAsympVar γ < γ ^ 2 / (2 * (Real.log 2) ^ 2) ∧
      γ ^ 2 / (2 * (Real.log 2) ^ 2) < pickandsAsympVar γ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_sq : 2 * (Real.log 2) ^ 2 < 1 := by
    have h1 := Real.log_two_lt_d9
    nlinarith
  have h2g_gt1 : (1 : ℝ) < (2 : ℝ) ^ γ := Real.one_lt_rpow one_lt_two hγ
  have hden_pos : 0 < (2 : ℝ) ^ γ - 1 := sub_pos.mpr h2g_gt1
  have h_exp : 2 * ((2 : ℝ) ^ γ - 1) ^ 2 < (2 : ℝ) ^ (2 * γ + 1) + 1 := by
    have hpow : (2 : ℝ) ^ (2 * γ + 1) = 2 * ((2 : ℝ) ^ γ) ^ 2 := by
      rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm 2 γ, Real.rpow_mul two_pos.le,
        Real.rpow_two]; ring
    rw [hpow]; nlinarith
  constructor
  · change γ ^ 2 < γ ^ 2 / (2 * (Real.log 2) ^ 2)
    rw [lt_div_iff₀ (by positivity)]
    exact mul_lt_of_lt_one_right (sq_pos_of_pos hγ) hlog2_sq
  · change γ ^ 2 / (2 * (Real.log 2) ^ 2) <
      γ ^ 2 * ((2 : ℝ) ^ (2 * γ + 1) + 1) / (4 * (Real.log 2) ^ 2 * ((2 : ℝ) ^ γ - 1) ^ 2)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hfac : 0 < γ ^ 2 * (2 * (Real.log 2) ^ 2) := by positivity
    calc γ ^ 2 * (4 * (Real.log 2) ^ 2 * ((2 : ℝ) ^ γ - 1) ^ 2)
        = (γ ^ 2 * (2 * (Real.log 2) ^ 2)) * (2 * ((2 : ℝ) ^ γ - 1) ^ 2) := by ring
      _ < (γ ^ 2 * (2 * (Real.log 2) ^ 2)) * ((2 : ℝ) ^ (2 * γ + 1) + 1) :=
          mul_lt_mul_of_pos_left h_exp hfac
      _ = γ ^ 2 * ((2 : ℝ) ^ (2 * γ + 1) + 1) * (2 * (Real.log 2) ^ 2) := by ring

/-- Asymptotic variance comparison (`Section 4.2`): for `0 < γ < 1 / 2`,
`hillAsympVar γ < pwmAsympVar γ`. -/
theorem hillAsympVar_lt_pwmAsympVar {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    hillAsympVar γ < pwmAsympVar γ := by
  change γ ^ 2 < (1 - γ) * (2 - γ) ^ 2 * (1 - γ + 2 * γ ^ 2) / ((1 - 2 * γ) * (3 - 2 * γ))
  have h1g : 0 < 1 - γ := by linarith
  have h2g : 0 < 2 - γ := by linarith
  have h12g : 0 < 1 - 2 * γ := by linarith
  have h3g : 0 < 3 - 2 * γ := by linarith
  rw [lt_div_iff₀ (mul_pos h12g h3g)]
  have hdiff : (1 - γ) * (2 - γ) ^ 2 - (1 - 2 * γ) * (3 - 2 * γ) = 1 + γ ^ 2 * (1 - γ) := by
    ring
  have hpoly1 : (1 - 2 * γ) * (3 - 2 * γ) < (1 - γ) * (2 - γ) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg γ) h1g.le]
  have hpoly2 : γ ^ 2 < 1 - γ + 2 * γ ^ 2 := by nlinarith
  exact (mul_lt_mul hpoly1 hpoly2.le (sq_pos_of_pos hγ0) (by positivity)).trans_eq' (by ring)

end SurvivalAndVariances

/-! ### 2. Shared Lower-Spacing, Growth-Rate, and Kernel-Projection Helpers -/

section SharedApproxHelpers

private lemma abs_log_div_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log (x / y)| ≤ |x - y| / min x y := by
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy), min_eq_right hxy]
    exact (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans_eq (by field_simp [hy.ne'])
  · rw [← neg_neg (Real.log (x / y)), abs_neg, ← Real.log_inv, inv_div,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr hxy)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), min_eq_left hxy]
    exact (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans_eq (by field_simp [hx.ne'])

private lemma hillEstimatorSeq_eq_ite (n k : ℕ) (x : Fin n → ℝ) :
    hillEstimatorSeq n k x =
      if hk : 1 < k ∧ k ≤ n then
        ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
          Real.log (decreasingOrderStat n x ⟨i.val, by omega⟩ /
            decreasingOrderStat n x ⟨k - 1, by omega⟩)
      else 0 := rfl

/-- Positivity of `tailQuantile μ t₀` under regular variation and lower quantile spacing. -/
theorem tailQuantile_pos_of_hasLowerQuantileSpacing {μ : Measure ℝ} {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀) :
    0 < tailQuantile μ t₀ := by
  have ⟨hα, _, hη1, ht₀_pos, hU_low⟩ := hlow
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hrv.2.eventually_pos
  have hUtx := hT₁ (t₀ * max 1 (T₁ / t₀)) ((div_le_iff₀' ht₀_pos).mp (le_max_right _ _))
  by_contra! hle0
  have hpos_lhs : 0 < (1 - η) * (max 1 (T₁ / t₀)) ^ α⁻¹ + η := by
    linarith [mul_pos (sub_pos.mpr hη1)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 (T₁ / t₀))) α⁻¹)]
  exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hUtx.le hle0)
    (hpos_lhs.trans_le (hU_low t₀ le_rfl (max 1 (T₁ / t₀)) (le_max_left _ _)))

/-- Power-law lower bound on `tailQuantile μ x` for `x ≥ t₀` under lower quantile spacing. -/
theorem coeff_rpow_le_tailQuantile_of_hasLowerQuantileSpacing {μ : Measure ℝ} {α η t₀ x : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    (hx : t₀ ≤ x) :
    (1 - η) * t₀ ^ (-α⁻¹) * tailQuantile μ t₀ * x ^ α⁻¹ ≤ tailQuantile μ x := by
  have ⟨_, _, hη1, ht₀_pos, hU_low⟩ := hlow
  have hUt₀_pos := tailQuantile_pos_of_hasLowerQuantileSpacing hrv hlow
  have h_low := hU_low t₀ le_rfl (x / t₀) ((one_le_div ht₀_pos).mpr hx)
  rw [mul_div_cancel₀ _ ht₀_pos.ne'] at h_low
  have h_rpow : (x / t₀) ^ α⁻¹ = t₀ ^ (-α⁻¹) * x ^ α⁻¹ := by
    rw [div_eq_mul_inv, Real.mul_rpow (ht₀_pos.le.trans hx) (inv_nonneg.mpr ht₀_pos.le),
      Real.inv_rpow ht₀_pos.le, ← Real.rpow_neg ht₀_pos.le, mul_comm]
  have h1 := (mul_le_mul_of_nonneg_right (by linarith :
    (1 - η) * (x / t₀) ^ α⁻¹ ≤ (1 - η) * (x / t₀) ^ α⁻¹ + η) hUt₀_pos.le).trans
    ((le_div_iff₀ hUt₀_pos).mp h_low)
  rw [h_rpow] at h1; exact (le_of_eq (by ring)).trans h1

private lemma compProd_fst_preimage_real_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α β)
    [IsMarkovKernel κ] {E : Set α} (hE : MeasurableSet E) :
    (ν ⊗ₘ κ).real (Prod.fst ⁻¹' E) = ν.real E := by
  rw [measureReal_def, ← Measure.fst_apply hE, Measure.fst_compProd, measureReal_def]

/-- Divergence `U(n / k(n)) / (k(n) log n) → ∞` under the alignment growth rate. -/
theorem tendsto_tailQuantile_div_mul_log_atTop {μ : Measure ℝ} {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ tailQuantile μ ((n : ℝ) / (k n : ℝ)) / ((k n : ℝ) * Real.log n))
      atTop atTop := by
  have hα : 0 < α := hrv.1
  have ht₀_pos : 0 < t₀ := hlow.2.2.2.1
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hα hk_rate
  have hk_pow := tendsto_k_mul_pow_log_div_n_zero_of_repel_rate hα hk_rate
  have hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hk_log
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      1] with n hlog1
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hlog1 hα.le)) (Nat.cast_nonneg _)
  have htn_top := tendsto_div_atTop_of_div_tendsto_zero hk_top hkn_zero
  have h_small : Tendsto (fun n : ℕ ↦ (k n : ℝ) ^ (α + 1) * (Real.log n) ^ α / (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hk_pow
    filter_upwards [hk_top.eventually_ge_atTop 1] with n hk1
    have hpow : (k n : ℝ) ^ (α + 1) ≤ (k n : ℝ) ^ (4 * α + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by linarith)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity))
      (Nat.cast_nonneg _)
  have hlog1_ev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have h_inv_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((k n : ℝ) ^ (α + 1) * (Real.log n) ^ α))
      atTop atTop := by
    have h_inv := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_small ?_)
    · exact h_inv.congr fun n ↦ by dsimp [Function.comp_def]; rw [inv_div]
    · filter_upwards [hk_top.eventually_ge_atTop 1, eventually_gt_atTop 0, hlog1_ev] with
        n hk1 hn0 hlog1
      have h1 : 0 < (k n : ℝ) := Nat.cast_pos.mpr hk1
      have h2 : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
      simp only [Set.mem_Ioi]; positivity
  have h_rpow_top := (tendsto_rpow_atTop (inv_pos.mpr hα)).comp h_inv_top
  let coeff : ℝ := (1 - η) * t₀ ^ (-α⁻¹) * tailQuantile μ t₀
  have hcoeff_pos : 0 < coeff := mul_pos (mul_pos (sub_pos.mpr hlow.2.2.1)
    (Real.rpow_pos_of_pos ht₀_pos (-α⁻¹))) (tailQuantile_pos_of_hasLowerQuantileSpacing hrv hlow)
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hcoeff_pos h_rpow_top)
  filter_upwards [hk_top.eventually_ge_atTop 1, eventually_k_lt_n_of_log_rate hα hk_log,
    hlog1_ev, htn_top.eventually_ge_atTop t₀] with n hk1 hkn hlog1 htn_t₀
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans (hk1.trans_lt hkn))
  have hlog_pos : 0 < Real.log n := zero_lt_one.trans_le hlog1
  have hU_ge := coeff_rpow_le_tailQuantile_of_hasLowerQuantileSpacing hrv hlow htn_t₀
  have h_alg : ((n : ℝ) / ((k n : ℝ) ^ (α + 1) * (Real.log n) ^ α)) ^ α⁻¹ =
      ((n : ℝ) / (k n : ℝ)) ^ α⁻¹ / ((k n : ℝ) * Real.log n) := by
    rw [Real.div_rpow hn_pos.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hlog_pos.le, mul_inv_cancel₀ hα.ne', Real.rpow_one,
      show (α + 1) * α⁻¹ = 1 + α⁻¹ by field_simp [hα.ne'],
      Real.rpow_add hk_pos, Real.rpow_one,
      Real.div_rpow hn_pos.le hk_pos.le]
    field_simp [(Real.rpow_pos_of_pos hk_pos α⁻¹).ne', hk_pos.ne', hlog_pos.ne']
  dsimp only [Function.comp_apply]; rw [h_alg]
  exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hU_ge (by positivity))

end SharedApproxHelpers

/-! ### 3. Lemma 13: Degree-Based Hill Approximation (`lem:hill_approx`) -/

section HillApprox

private lemma lem_hill_approx_of_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α η t₀ : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (κ : ∀ n, Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ)) [∀ n, IsMarkovKernel (κ n)]
    (hjoint : Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ∀ i : Fin n, i.val < k n →
        decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i = (adjDegree n p.2 i : ℝ) ∧
        |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
          Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) ∧
        5 * Real.log n < decreasingOrderStat n p.1 i ∧
        ∀ hi : i.val + 1 < n,
          2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
            decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩})
      atTop (𝓝 1))
    (hcont : Continuous (cdf μ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          hillEstimatorSeq n (k n) p.1|}) atTop (𝓝 0) := by
  have hα : 0 < α := hrv.1
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hα hk_rate
  let P (n : ℕ) : Measure ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
    (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n
  let Good (n : ℕ) : Set ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
    {p | ∀ i : Fin n, i.val < k n →
      decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i = (adjDegree n p.2 i : ℝ) ∧
      |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) ∧
      5 * Real.log n < decreasingOrderStat n p.1 i ∧
      ∀ hi : i.val + 1 < n,
        2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
          decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩}
  have hGood_meas (n : ℕ) : MeasurableSet (Good n) := by
    have hadj (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        (adjDegree n p.2 i : ℝ)) := by
      have hm : Measurable (fun a : UpperTriIdx n → ℕ ↦ adjDegree n a i) := by
        simp_rw [adjDegree_apply]; exact Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
      exact measurable_from_top.comp (hm.comp measurable_snd)
    have hdeg_ord (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i) :=
      (measurable_decreasingOrderStat n i).comp (measurable_pi_iff.mpr fun j ↦ hadj j)
    have hW (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        decreasingOrderStat n p.1 i) :=
      (measurable_decreasingOrderStat n i).comp measurable_fst
    rw [show Good n = ⋂ i : Fin n, ⋂ (_ : i.val < k n),
        ({p | decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i =
            (adjDegree n p.2 i : ℝ)} ∩
         {p | |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
            Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)} ∩
         {p | 5 * Real.log n < decreasingOrderStat n p.1 i} ∩
         ⋂ hi : i.val + 1 < n, {p | 2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
            decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩}) by
      ext p; simp [Good, and_assoc]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (((measurableSet_eq_fun (hdeg_ord i) (hadj i)).inter
        (measurableSet_lt (continuous_abs.measurable.comp ((hadj i).sub (hW i)))
          ((measurable_const.mul (hW i)).sqrt))).inter
        (measurableSet_lt measurable_const (hW i))).inter
        (MeasurableSet.iInter fun hi ↦ measurableSet_lt
          (((measurable_const.mul (hW i)).sqrt).const_mul 2) ((hW i).sub (hW ⟨i.val + 1, hi⟩)))
  have hGood_compl : Tendsto (fun n ↦ (P n).real (Good n)ᶜ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hjoint
    rw [sub_self] at h
    exact h.congr fun n ↦ (probReal_compl_eq_one_sub (hGood_meas n)).symm
  let RatioBad (n : ℕ) : Set (Fin n → ℝ) :=
    {w | ∀ hk : k n - 1 < n, 1 / 2 ≤ |decreasingOrderStat n w ⟨k n - 1, hk⟩ /
      tailQuantile μ ((n : ℝ) / (k n : ℝ)) - 1|}
  have hRatioBad_meas (n : ℕ) : MeasurableSet (RatioBad n) :=
    (show RatioBad n = ⋂ hk : k n - 1 < n, {w | 1 / 2 ≤
        |decreasingOrderStat n w ⟨k n - 1, hk⟩ / tailQuantile μ ((n : ℝ) / (k n : ℝ)) - 1|} by
      ext; simp [RatioBad]) ▸ MeasurableSet.iInter fun hk ↦
      measurableSet_le measurable_const (continuous_abs.measurable.comp
        (((measurable_decreasingOrderStat n ⟨k n - 1, hk⟩).div_const _).sub measurable_const))
  have hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hk_log
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      1] with n hlog1
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hlog1 hα.le)) (Nat.cast_nonneg _)
  have hRatio_zero : Tendsto (fun n ↦ (P n).real (Prod.fst ⁻¹' RatioBad n)) atTop (𝓝 0) := by
    refine (tendsto_prob_decreasingOrderStat_div_tailQuantile_one hcont hrv
      ((hk_top.eventually_ge_atTop 1).and (eventually_k_lt_n_of_log_rate hα hk_log))
      hk_top hkn_zero (by norm_num : (0 : ℝ) < 1 / 2)).congr fun n ↦ ?_
    exact (compProd_fst_preimage_real_eq _ _ (hRatioBad_meas n)).symm
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hGood_compl.add hRatio_zero)
  let C₀ : ℝ := 2 * (1 + 2 / ε) ^ 2 * 5
  have hU_div := tendsto_tailQuantile_div_mul_log_atTop hrv hlow hk_top hk_rate
  filter_upwards [eventually_ge_atTop 3, hk_top.eventually_ge_atTop 2,
    eventually_k_lt_n_of_log_rate hα hk_log,
    hU_div.eventually_gt_atTop C₀] with n hn3 hk2 hkn hU_big
  have hlog_pos : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hL_pos : 0 < 5 * Real.log n := by positivity
  have hk_lt : k n - 1 < n := by omega
  have hU_pos : 0 < tailQuantile μ ((n : ℝ) / (k n : ℝ)) := by
    have h1 : 0 < C₀ := by dsimp [C₀]; positivity
    have h2 := h1.trans hU_big
    exact (div_pos_iff.mp h2).elim (fun h ↦ h.1)
      fun h ↦ absurd h.2 (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le))
  have hsub : {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ε ≤ Real.sqrt (k n : ℝ) *
        |hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          hillEstimatorSeq n (k n) p.1|} ⊆
      (Good n)ᶜ ∪ Prod.fst ⁻¹' RatioBad n := fun p hp ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_preimage] at hnot
    obtain ⟨hp_good, hp_rat⟩ := hnot
    have hrat_lt : |decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩ /
        tailQuantile μ ((n : ℝ) / (k n : ℝ)) - 1| < 1 / 2 := by
      by_contra! hge
      exact hp_rat fun _ ↦ hge
    have hW_last_ge : (1 / 2 : ℝ) * tailQuantile μ ((n : ℝ) / (k n : ℝ)) <
        decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩ := by
      have := (abs_lt.mp hrat_lt).1
      have h1 := (lt_div_iff₀ hU_pos).mp (by linarith : (1 / 2 : ℝ) <
        decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩ / tailQuantile μ ((n : ℝ) / (k n : ℝ)))
      linarith
    have hW_last_big : (1 + 2 / ε) ^ 2 * (5 * Real.log n * (k n : ℝ)) <
        decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩ := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < (k n : ℝ) * Real.log n)).mp hU_big
      dsimp only [C₀] at h1; linarith
    have h_term (i : Fin n) (hi : i.val < k n) :
        0 < (adjDegree n p.2 i : ℝ) ∧ 0 < decreasingOrderStat n p.1 i ∧
        |Real.log ((adjDegree n p.2 i : ℝ) / decreasingOrderStat n p.1 i)| ≤
          Real.sqrt (5 * Real.log n) /
            (Real.sqrt (decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩) -
              Real.sqrt (5 * Real.log n)) := by
      obtain ⟨_, hCi, hLi, _⟩ := hp_good i hi
      set W := decreasingOrderStat n p.1 i
      set D := (adjDegree n p.2 i : ℝ)
      have hW_pos : 0 < W := hL_pos.trans hLi
      have hLW_lt : Real.sqrt (5 * Real.log n * W) < W :=
        (Real.sqrt_lt' hW_pos).mpr (by nlinarith [hLi])
      have hD_pos : 0 < D := by linarith [(abs_sub_lt_iff.mp hCi).2]
      have hmin_ge : W - Real.sqrt (5 * Real.log n * W) ≤ min D W := by
        refine le_min ?_ (sub_le_self _ (Real.sqrt_nonneg _))
        linarith [(abs_sub_lt_iff.mp hCi).2]
      have hmin_pos : 0 < min D W := lt_min hD_pos hW_pos
      have hsub_pos : 0 < Real.sqrt W - Real.sqrt (5 * Real.log n) :=
        sub_pos.mpr (Real.sqrt_lt_sqrt hL_pos.le hLi)
      have h_id : Real.sqrt (5 * Real.log n * W) / (W - Real.sqrt (5 * Real.log n * W)) =
          Real.sqrt (5 * Real.log n) / (Real.sqrt W - Real.sqrt (5 * Real.log n)) := by
        rw [Real.sqrt_mul hL_pos.le]
        nth_rw 2 [← Real.mul_self_sqrt hW_pos.le]
        field_simp [(Real.sqrt_pos.mpr hW_pos).ne', hsub_pos.ne']
      have hW_ant : decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩ ≤ W :=
        decreasingOrderStat_antitone n p.1 (Fin.mk_le_mk.mpr (by omega))
      have hlast_sub_pos :
          0 < Real.sqrt (decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩) -
            Real.sqrt (5 * Real.log n) := by
        have hLi_last := (hp_good ⟨k n - 1, hk_lt⟩ (by dsimp; omega)).2.2.1
        exact sub_pos.mpr (Real.sqrt_lt_sqrt hL_pos.le hLi_last)
      have h_ant_div : Real.sqrt (5 * Real.log n) / (Real.sqrt W - Real.sqrt (5 * Real.log n)) ≤
          Real.sqrt (5 * Real.log n) /
            (Real.sqrt (decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩) -
              Real.sqrt (5 * Real.log n)) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hlast_sub_pos
          (sub_le_sub_right (Real.sqrt_le_sqrt hW_ant) _)
      refine ⟨hD_pos, hW_pos, (abs_log_div_le hD_pos hW_pos).trans ?_⟩
      exact ((div_le_div₀ (Real.sqrt_nonneg _) hCi.le (by linarith) hmin_ge).trans_eq h_id).trans
        h_ant_div
    have hpair : 1 < k n ∧ k n ≤ n := ⟨hk2, hkn.le⟩
    let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
    let M : ℝ := Real.sqrt (5 * Real.log n) /
      (Real.sqrt (decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩) - Real.sqrt (5 * Real.log n))
    have hdiff_eq : hillEstimatorSeq n (k n) Dvec - hillEstimatorSeq n (k n) p.1 =
        ((k n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k n - 1),
          (Real.log ((adjDegree n p.2 ⟨i.val, by omega⟩ : ℝ) /
              decreasingOrderStat n p.1 ⟨i.val, by omega⟩) -
            Real.log ((adjDegree n p.2 ⟨k n - 1, hk_lt⟩ : ℝ) /
              decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩)) := by
      simp only [hillEstimatorSeq_eq_ite, dite_eq_left hpair]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_k : (⟨i.val, by omega⟩ : Fin n).val < k n := by dsimp; omega
      have hk_k : (⟨k n - 1, hk_lt⟩ : Fin n).val < k n := by dsimp; omega
      have hDi_pos := (h_term ⟨i.val, by omega⟩ hi_k).1
      have hWi_pos := (h_term ⟨i.val, by omega⟩ hi_k).2.1
      have hDk_pos := (h_term ⟨k n - 1, hk_lt⟩ hk_k).1
      have hWk_pos := (h_term ⟨k n - 1, hk_lt⟩ hk_k).2.1
      have hD_ord : decreasingOrderStat n Dvec ⟨i.val, by omega⟩ =
          (adjDegree n p.2 ⟨i.val, by omega⟩ : ℝ) := (hp_good ⟨i.val, by omega⟩ hi_k).1
      have hDk_ord : decreasingOrderStat n Dvec ⟨k n - 1, hk_lt⟩ =
          (adjDegree n p.2 ⟨k n - 1, hk_lt⟩ : ℝ) := (hp_good ⟨k n - 1, hk_lt⟩ hk_k).1
      rw [hD_ord, hDk_ord, Real.log_div hDi_pos.ne' hDk_pos.ne',
        Real.log_div hWi_pos.ne' hWk_pos.ne', Real.log_div hDi_pos.ne' hWi_pos.ne',
        Real.log_div hDk_pos.ne' hWk_pos.ne']; ring
    have hm_pos : (0 : ℝ) < ((k n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff_bd : |hillEstimatorSeq n (k n) Dvec - hillEstimatorSeq n (k n) p.1| ≤ 2 * M := by
      rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      have hsum_le : |∑ i : Fin (k n - 1),
          (Real.log ((adjDegree n p.2 ⟨i.val, by omega⟩ : ℝ) /
              decreasingOrderStat n p.1 ⟨i.val, by omega⟩) -
            Real.log ((adjDegree n p.2 ⟨k n - 1, hk_lt⟩ : ℝ) /
              decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩))| ≤
          ((k n - 1 : ℕ) : ℝ) * (2 * M) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
        refine (abs_sub _ _).trans ?_
        linarith [(h_term ⟨i.val, by omega⟩ (by dsimp; omega)).2.2,
          (h_term ⟨k n - 1, hk_lt⟩ (by dsimp; omega)).2.2]
      exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hm_pos.ne' _)
    have hsqrt_k_ge : 1 ≤ Real.sqrt (k n : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ k n))
    have hM_lt : Real.sqrt (k n : ℝ) * (2 * M) < ε := by
      have hW_sqrt : (1 + 2 / ε) * Real.sqrt (5 * Real.log n * (k n : ℝ)) <
          Real.sqrt (decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩) := by
        have h1 : (1 + 2 / ε) * Real.sqrt (5 * Real.log n * (k n : ℝ)) =
            Real.sqrt ((1 + 2 / ε) ^ 2 * (5 * Real.log n * (k n : ℝ))) := by
          symm; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        rw [h1]; exact Real.sqrt_lt_sqrt (by positivity) hW_last_big
      have hden_pos : 0 < Real.sqrt (decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩) -
          Real.sqrt (5 * Real.log n) := by
        have hLi_last := (hp_good ⟨k n - 1, hk_lt⟩ (by dsimp; omega)).2.2.1
        exact sub_pos.mpr (Real.sqrt_lt_sqrt hL_pos.le hLi_last)
      have hden_gt : (2 / ε) * Real.sqrt (5 * Real.log n * (k n : ℝ)) <
          Real.sqrt (decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩) - Real.sqrt (5 * Real.log n) := by
        have hL_le : Real.sqrt (5 * Real.log n) ≤ Real.sqrt (5 * Real.log n * (k n : ℝ)) := by
          rw [Real.sqrt_mul hL_pos.le]
          exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqrt_k_ge
        linarith
      rw [show Real.sqrt (k n : ℝ) * (2 * M) =
          (2 * Real.sqrt (5 * Real.log n * (k n : ℝ))) /
            (Real.sqrt (decreasingOrderStat n p.1 ⟨k n - 1, hk_lt⟩) -
              Real.sqrt (5 * Real.log n)) by
        dsimp only [M]; rw [Real.sqrt_mul hL_pos.le]; ring]
      rw [div_lt_iff₀ hden_pos]
      have : ε * ((2 / ε) * Real.sqrt (5 * Real.log n * (k n : ℝ))) =
          2 * Real.sqrt (5 * Real.log n * (k n : ℝ)) := by field_simp [hε.ne']
      nlinarith
    have hp' : ε ≤ Real.sqrt (k n : ℝ) * |hillEstimatorSeq n (k n) Dvec -
        hillEstimatorSeq n (k n) p.1| := hp
    linarith [mul_le_mul_of_nonneg_left hdiff_bd (Real.sqrt_nonneg (k n : ℝ))]
  exact (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans (measureReal_union_le _ _)

/-- **Lemma 13 (Hill, Norros-Reittu, `\label{lem:hill_approx}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 0`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, `√(k(n)) |γ̂^{Hill}_D(n) - γ̂^{Hill}_W(n)| →p 0`. -/
theorem lem_hill_approx_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          hillEstimatorSeq n (k n) p.1|}) atTop (𝓝 0) :=
  lem_hill_approx_of_kernel hrv hlow hk_top hk_rate norrosReittuKernel
    (tendsto_aligned_and_deg_conc_norrosReittu hpos hcont hrv hlow hk_top hk_rate) hcont hε

/-- **Lemma 13 (Hill, Chung-Lu, `\label{lem:hill_approx}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, `√(k(n)) |γ̂^{Hill}_D(n) - γ̂^{Hill}_W(n)| →p 0`. -/
theorem lem_hill_approx_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          hillEstimatorSeq n (k n) p.1|}) atTop (𝓝 0) :=
  lem_hill_approx_of_kernel hrv hlow hk_top hk_rate chungLuKernel
    (tendsto_aligned_and_deg_conc_chungLu hpos hcont hα hrv hlow hk_top hk_rate) hcont hε

end HillApprox

end Papers.arxiv_2410_22703
