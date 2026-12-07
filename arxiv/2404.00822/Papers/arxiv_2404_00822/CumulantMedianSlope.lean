module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v2), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00822.BetweenHostBetaMedianSlope
public import Papers.arxiv_2404_00822.HomogeneousAndGeneralExpected
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Median Infectious Dose and Dose-Response Slope in the Small-Infectivity Regime

This module formalizes the median effective dose `μ_50` and dose-response slope at `μ_50` from
Section 4.1 (`subsec:GeneralExpectedPinf`, Corollary `cor:n50_general`, Eq. `eq:cor_n50_general`)
of Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability: Insights from
single-hit dose-response models* (`arXiv:2404.00822v2`), proved entirely under standard Lean
axioms.

Both the paper's second-order cumulant truncation `smallInfectivityApprox` (`f₁`, differentiated at
fixed dose variance `v_n`) and the exact deterministic-dose expected infection probability
`betweenHostInfectionProbReal` (`\hat{P}`) are analyzed, documenting the exact domain conditions
(`0 < Δ`, `2 * v_x * log 2 < μ_x ^ 2`, and `μ_x < 1 / 2`) required for `f₁` and proving via an
explicit continuous counterexample that variance antitonicity of the exact median-dose slope of
`\hat{P}` can fail across general infectivity distributions in the small-infectivity limit.

## Main declarations

* `Papers.«arxiv-2404.00822».smallInfectivityApprox_hasDerivAt_meanDose`,
  `Papers.«arxiv-2404.00822».smallInfectivityApprox_deriv_at_median`,
  `Papers.«arxiv-2404.00822».smallInfectivityApprox_poisson_deriv_at_median`: mean-dose derivative
  of `smallInfectivityApprox` at fixed `v_n` (Eq. `eq:cor_n50_general`) and contrasting Poisson
  (`v_n = μ_n`) median derivative.
* `Papers.«arxiv-2404.00822».smallInfectivityMedianDiscriminant`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianDose`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianSlope`,
  `Papers.«arxiv-2404.00822».smallInfectivityApprox_medianDose_spec`,
  `Papers.«arxiv-2404.00822».smallInfectivityApprox_lt_half_of_discriminant_neg`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianDose_pos`: quadratic discriminant, explicit
  positive median dose `μ_50`, median-dose slope `(1 / 2) * √Δ`, and necessity of `0 ≤ Δ`.
* `Papers.«arxiv-2404.00822».tendsto_smallInfectivityMedianSlope_div_eps`,
  `Papers.«arxiv-2404.00822».limitingNormalizedMedianSlope_strictMonoOn_meanInfectivity`,
  `Papers.«arxiv-2404.00822».limitingNormalizedMedianSlope_strictAntiOn_varInfectivity`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianSlope_strictMonoOn_meanInfectivity`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianSlope_strictAntiOn_varInfectivity`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianSlope_not_anti_large_mean_counterexample`:
  asymptotic and non-asymptotic monotonicity in `μ_x` and antitonicity in `v_x` on `f₁`, plus
  necessity of the small-mean guard.
* `Papers.«arxiv-2404.00822».betaModelMedianSlopeMV_pos_while_smallInfectivityApprox_lt_half`,
  `Papers.«arxiv-2404.00822».betweenHostScaledMedianDose`,
  `Papers.«arxiv-2404.00822».betweenHostScaledMedianSlope`,
  `Papers.«arxiv-2404.00822».tendsto_eps_mul_betweenHostScaledMedianDose`,
  `Papers.«arxiv-2404.00822».tendsto_betweenHostScaledMedianSlope_div_eps`,
  `Papers.«arxiv-2404.00822».exactMedianSlope_varInfectivity_counterexample`: separation between
  exact Beta `P^(C₁)` and `f₁`, exact small-infectivity Laplace median-slope limit for `\hat{P}`,
  and continuous counterexample showing exact `\hat{P}` median-slope antitonicity in `v_x` fails
  in general.

## Source correspondence

* Section 4.1 (`subsec:GeneralExpectedPinf`), Corollary `cor:n50_general` and Eq.
  `eq:cor_n50_general` of `arXiv:2404.00822v2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

open scoped Topology ENNReal

namespace Papers.arxiv_2404_00822

/-! ### Slope of the small-infectivity dose-response curve at the median dose -/

/-- Exact derivative of `smallInfectivityApprox` with respect to the mean dose `μn`. -/
theorem smallInfectivityApprox_hasDerivAt_meanDose (μx vx μn vn : ℝ) :
    HasDerivAt (fun t ↦ smallInfectivityApprox μx vx t vn)
      (Real.exp (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)) *
        (μx * (1 + μx / 2) - vx * (μn - 1 / 2))) μn := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ -μx * t) (-μx) μn := by
    simpa using (hasDerivAt_id μn).const_mul (-μx)
  have hd2 : HasDerivAt (fun t : ℝ ↦ μx ^ 2 / 2 * (vn - t)) (-(μx ^ 2 / 2)) μn := by
    simpa using ((hasDerivAt_const μn vn).sub (hasDerivAt_id μn)).const_mul (μx ^ 2 / 2)
  have hd3 : HasDerivAt (fun t : ℝ ↦ vx / 2 * (t ^ 2 - t + vn))
      (vx / 2 * (2 * μn - 1)) μn := by
    have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t + vn) (2 * μn - 1) μn := by
      refine (((hasDerivAt_pow 2 μn).sub (hasDerivAt_id μn)).add
        (hasDerivAt_const μn vn)).congr_deriv ?_
      ring
    exact hpoly.const_mul (vx / 2)
  have hexp : HasDerivAt
      (fun t : ℝ ↦ Real.exp (-μx * t + μx ^ 2 / 2 * (vn - t) + vx / 2 * (t ^ 2 - t + vn)))
      (Real.exp (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)) *
        (-μx + -(μx ^ 2 / 2) + vx / 2 * (2 * μn - 1))) μn :=
    ((hd1.add hd2).add hd3).exp
  simp_rw [smallInfectivityApprox_def]
  refine ((hasDerivAt_const μn 1).sub hexp).congr_deriv ?_
  ring

/-- At a median effective dose `μ50` satisfying `smallInfectivityApprox μx vx μ50 vn = 1 / 2`,
the dose-response slope equals `(μx / 2) * (1 + μx / 2) - (vx / 2) * (μ50 - 1 / 2)`. -/
theorem smallInfectivityApprox_deriv_at_median {μx vx μ50 vn : ℝ}
    (hmed : smallInfectivityApprox μx vx μ50 vn = 1 / 2) :
    HasDerivAt (fun μn ↦ smallInfectivityApprox μx vx μn vn)
      (μx / 2 * (1 + μx / 2) - vx / 2 * (μ50 - 1 / 2)) μ50 := by
  have hexp :
      Real.exp (-μx * μ50 + μx ^ 2 / 2 * (vn - μ50) + vx / 2 * (μ50 ^ 2 - μ50 + vn)) = 1 / 2 := by
    rw [smallInfectivityApprox_def] at hmed
    linarith
  refine (smallInfectivityApprox_hasDerivAt_meanDose μx vx μ50 vn).congr_deriv ?_
  rw [hexp]
  ring

/-- Discriminant of the quadratic equation determining the median dose `μ_50` under
`smallInfectivityApprox`. -/
def smallInfectivityMedianDiscriminant (μx vx vn : ℝ) : ℝ :=
  (μx + μx ^ 2 / 2 + vx / 2) ^ 2 - 2 * vx * Real.log 2 - vx * (μx ^ 2 + vx) * vn

/-- Unfolding lemma for `smallInfectivityMedianDiscriminant`. -/
theorem smallInfectivityMedianDiscriminant_def (μx vx vn : ℝ) :
    smallInfectivityMedianDiscriminant μx vx vn =
      (μx + μx ^ 2 / 2 + vx / 2) ^ 2 - 2 * vx * Real.log 2 - vx * (μx ^ 2 + vx) * vn := by
  rfl

/-- Median effective dose `μ_50` solving `smallInfectivityApprox μx vx μ_50 vn = 1 / 2` in the
heterogeneous regime `0 < vx`. -/
def smallInfectivityMedianDose (μx vx vn : ℝ) : ℝ :=
  (μx + μx ^ 2 / 2 + vx / 2 - Real.sqrt (smallInfectivityMedianDiscriminant μx vx vn)) / vx

/-- Unfolding lemma for `smallInfectivityMedianDose`. -/
theorem smallInfectivityMedianDose_def (μx vx vn : ℝ) :
    smallInfectivityMedianDose μx vx vn =
      (μx + μx ^ 2 / 2 + vx / 2 -
        Real.sqrt (smallInfectivityMedianDiscriminant μx vx vn)) / vx := by
  rfl

/-- Slope `(1 / 2) * √Δ` of the small-infectivity dose-response curve at
`smallInfectivityMedianDose`. -/
def smallInfectivityMedianSlope (μx vx vn : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt (smallInfectivityMedianDiscriminant μx vx vn)

/-- Unfolding lemma for `smallInfectivityMedianSlope`. -/
theorem smallInfectivityMedianSlope_def (μx vx vn : ℝ) :
    smallInfectivityMedianSlope μx vx vn =
      (1 / 2) * Real.sqrt (smallInfectivityMedianDiscriminant μx vx vn) := by
  rfl

/-- When `0 < vx` and `0 < smallInfectivityMedianDiscriminant μx vx vn`, the median dose
`μ50 := smallInfectivityMedianDose μx vx vn` achieves infection probability `1 / 2` and has
dose-response derivative `smallInfectivityMedianSlope μx vx vn`. -/
theorem smallInfectivityApprox_medianDose_spec {μx vx vn : ℝ}
    (hvx : 0 < vx) (hdisc : 0 < smallInfectivityMedianDiscriminant μx vx vn) :
    let μ50 := smallInfectivityMedianDose μx vx vn
    smallInfectivityApprox μx vx μ50 vn = 1 / 2 ∧
    HasDerivAt (fun μn ↦ smallInfectivityApprox μx vx μn vn)
      (smallInfectivityMedianSlope μx vx vn) μ50 := by
  intro μ50
  set B : ℝ := μx + μx ^ 2 / 2 + vx / 2
  set Δ : ℝ := smallInfectivityMedianDiscriminant μx vx vn
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hdisc.le
  have hvx_mul : vx * μ50 = B - Real.sqrt Δ := by
    simp only [μ50, smallInfectivityMedianDose_def, B, Δ]
    field_simp [hvx.ne']
  have hexp_arg :
      -μx * μ50 + μx ^ 2 / 2 * (vn - μ50) + vx / 2 * (μ50 ^ 2 - μ50 + vn) = -Real.log 2 := by
    have hid :
        2 * vx * (-μx * μ50 + μx ^ 2 / 2 * (vn - μ50) + vx / 2 * (μ50 ^ 2 - μ50 + vn)) =
          (vx * μ50) ^ 2 - 2 * B * (vx * μ50) + vx * (μx ^ 2 + vx) * vn := by
      simp only [B]
      ring
    rw [hvx_mul] at hid
    have hid2 :
        (B - Real.sqrt Δ) ^ 2 - 2 * B * (B - Real.sqrt Δ) + vx * (μx ^ 2 + vx) * vn =
          Real.sqrt Δ ^ 2 - B ^ 2 + vx * (μx ^ 2 + vx) * vn := by
      ring
    rw [hid2, hsq] at hid
    have hΔ : Δ - B ^ 2 + vx * (μx ^ 2 + vx) * vn = -2 * vx * Real.log 2 := by
      simp only [Δ, smallInfectivityMedianDiscriminant_def, B]
      ring
    rw [hΔ] at hid
    have h2vx : 2 * vx ≠ 0 := by positivity
    linarith [mul_left_cancel₀ h2vx (by linarith :
      2 * vx * (-μx * μ50 + μx ^ 2 / 2 * (vn - μ50) + vx / 2 * (μ50 ^ 2 - μ50 + vn)) =
        2 * vx * (-Real.log 2))]
  have hmed : smallInfectivityApprox μx vx μ50 vn = 1 / 2 := by
    rw [smallInfectivityApprox_def, hexp_arg, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  refine ⟨hmed, ?_⟩
  refine (smallInfectivityApprox_deriv_at_median hmed).congr_deriv ?_
  have hderiv_eq :
      μx / 2 * (1 + μx / 2) - vx / 2 * (μ50 - 1 / 2) = (1 / 2) * (B - vx * μ50) := by
    simp only [B]
    ring
  rw [hderiv_eq, hvx_mul]
  simp [smallInfectivityMedianSlope_def, Δ]

/-- When `0 < μx`, `0 < vx`, `0 ≤ vn`, and `0 ≤ smallInfectivityMedianDiscriminant μx vx vn`,
the median dose `smallInfectivityMedianDose μx vx vn` is strictly positive. -/
theorem smallInfectivityMedianDose_pos {μx vx vn : ℝ}
    (hμx : 0 < μx) (hvx : 0 < vx) (hvn : 0 ≤ vn)
    (_hdisc : 0 ≤ smallInfectivityMedianDiscriminant μx vx vn) :
    0 < smallInfectivityMedianDose μx vx vn := by
  rw [smallInfectivityMedianDose_def]
  refine div_pos (sub_pos.mpr ?_) hvx
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 0 < μx + μx ^ 2 / 2 + vx / 2 := by positivity
  have hvn_term : 0 ≤ vx * (μx ^ 2 + vx) * vn := by positivity
  have hlt : smallInfectivityMedianDiscriminant μx vx vn < (μx + μx ^ 2 / 2 + vx / 2) ^ 2 := by
    rw [smallInfectivityMedianDiscriminant_def]
    nlinarith
  exact (Real.sqrt_lt' hB).mpr hlt

/-- Whenever `2 * vx * log 2 < μx ^ 2`, the rescaled median discriminant
`smallInfectivityMedianDiscriminant (ε * μx) (ε ^ 2 * vx) vn` is strictly positive for
sufficiently small `ε > 0`. -/
theorem eventually_smallInfectivityMedianDiscriminant_pos {μx vx vn : ℝ}
    (hdisc : 2 * vx * Real.log 2 < μx ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < smallInfectivityMedianDiscriminant (ε * μx) (ε ^ 2 * vx) vn := by
  let q : ℝ → ℝ := fun ε ↦
    (μx + ε * (μx ^ 2 + vx) / 2) ^ 2 - 2 * vx * Real.log 2 - ε ^ 2 * vx * (μx ^ 2 + vx) * vn
  have hq_cont : Continuous q := by
    simp only [q]
    fun_prop
  have hq0 : 0 < q 0 := by
    simp only [q]
    linarith
  have hq_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < q ε :=
    hq_cont.continuousWithinAt.eventually (lt_mem_nhds hq0)
  filter_upwards [self_mem_nhdsWithin, hq_pos] with ε (hε : 0 < ε) hq
  have hdisc_eq :
      smallInfectivityMedianDiscriminant (ε * μx) (ε ^ 2 * vx) vn = ε ^ 2 * q ε := by
    simp only [smallInfectivityMedianDiscriminant_def, q]
    ring
  rw [hdisc_eq]
  exact mul_pos (sq_pos_of_pos hε) hq

/-- In the small-infectivity limit `ε → 0⁺`, the normalized median slope
`smallInfectivityMedianSlope (ε * μx) (ε ^ 2 * vx) vn / ε` converges to
`(1 / 2) * √(μx ^ 2 - 2 * vx * log 2)`. -/
theorem tendsto_smallInfectivityMedianSlope_div_eps (μx vx vn : ℝ) :
    Tendsto (fun ε : ℝ ↦ smallInfectivityMedianSlope (ε * μx) (ε ^ 2 * vx) vn / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2) * Real.sqrt (μx ^ 2 - 2 * vx * Real.log 2))) := by
  let q : ℝ → ℝ := fun ε ↦
    (μx + ε * (μx ^ 2 + vx) / 2) ^ 2 - 2 * vx * Real.log 2 - ε ^ 2 * vx * (μx ^ 2 + vx) * vn
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      smallInfectivityMedianSlope (ε * μx) (ε ^ 2 * vx) vn / ε =
        (1 / 2) * Real.sqrt (q ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdisc_eq :
        smallInfectivityMedianDiscriminant (ε * μx) (ε ^ 2 * vx) vn = ε ^ 2 * q ε := by
      simp only [smallInfectivityMedianDiscriminant_def, q]
      ring
    rw [smallInfectivityMedianSlope_def, hdisc_eq, Real.sqrt_mul (sq_nonneg ε),
      Real.sqrt_sq hε.le]
    field_simp [hε.ne']
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hq_cont : Continuous q := by
    simp only [q]
    fun_prop
  have hq_lim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (μx ^ 2 - 2 * vx * Real.log 2)) := by
    have h0 : q 0 = μx ^ 2 - 2 * vx * Real.log 2 := by
      simp only [q]
      ring
    rw [← h0]
    exact hq_cont.continuousWithinAt.tendsto
  exact tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hq_lim)

/-- The limiting normalized median slope `(1 / 2) * √(μx ^ 2 - 2 * vx * log 2)` is strictly
increasing in `μx` on `{μx : ℝ | 0 < μx ∧ 2 * vx * Real.log 2 < μx ^ 2}`. -/
theorem limitingNormalizedMedianSlope_strictMonoOn_meanInfectivity (vx : ℝ) :
    StrictMonoOn (fun μx : ℝ ↦ (1 / 2) * Real.sqrt (μx ^ 2 - 2 * vx * Real.log 2))
      {μx : ℝ | 0 < μx ∧ 2 * vx * Real.log 2 < μx ^ 2} := by
  intro μx₁ h₁ μx₂ h₂ hlt
  have hsq : μx₁ ^ 2 < μx₂ ^ 2 := by nlinarith [h₁.1, h₂.1]
  have hsub_nonneg : 0 ≤ μx₁ ^ 2 - 2 * vx * Real.log 2 := sub_nonneg.mpr h₁.2.le
  have hsub_lt : μx₁ ^ 2 - 2 * vx * Real.log 2 < μx₂ ^ 2 - 2 * vx * Real.log 2 := by linarith
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hsub_nonneg hsub_lt) (by norm_num)

/-- The limiting normalized median slope `(1 / 2) * √(μx ^ 2 - 2 * vx * log 2)` is strictly
decreasing in `vx` on `{vx : ℝ | 0 ≤ vx ∧ 2 * vx * Real.log 2 < μx ^ 2}`. -/
theorem limitingNormalizedMedianSlope_strictAntiOn_varInfectivity (μx : ℝ) :
    StrictAntiOn (fun vx : ℝ ↦ (1 / 2) * Real.sqrt (μx ^ 2 - 2 * vx * Real.log 2))
      {vx : ℝ | 0 ≤ vx ∧ 2 * vx * Real.log 2 < μx ^ 2} := by
  intro vx₁ _h₁ vx₂ h₂ hlt
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsub_nonneg : 0 ≤ μx ^ 2 - 2 * vx₂ * Real.log 2 := sub_nonneg.mpr h₂.2.le
  have hsub_lt : μx ^ 2 - 2 * vx₂ * Real.log 2 < μx ^ 2 - 2 * vx₁ * Real.log 2 := by
    nlinarith
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hsub_nonneg hsub_lt) (by norm_num)

/-- Non-asymptotic strict antitonicity of `smallInfectivityMedianSlope` in the infectivity variance
`vx`: for `0 < μx < 1 / 2` and `0 ≤ vn`, `smallInfectivityMedianSlope μx vx vn` is strictly
decreasing on `{vx : ℝ | 0 ≤ vx ∧ vx ≤ μx * (1 - μx) ∧
0 < smallInfectivityMedianDiscriminant μx vx vn}`. -/
theorem smallInfectivityMedianSlope_strictAntiOn_varInfectivity
    {μx vn : ℝ} (hμx0 : 0 < μx) (hμx1 : μx < 1 / 2) (hvn : 0 ≤ vn) :
    StrictAntiOn (fun vx ↦ smallInfectivityMedianSlope μx vx vn)
      {vx : ℝ | 0 ≤ vx ∧ vx ≤ μx * (1 - μx) ∧
        0 < smallInfectivityMedianDiscriminant μx vx vn} := by
  intro vx₁ h₁ vx₂ h₂ hvx
  simp only [smallInfectivityMedianSlope_def]
  have hdisc_lt :
      smallInfectivityMedianDiscriminant μx vx₂ vn <
        smallInfectivityMedianDiscriminant μx vx₁ vn := by
    have hdiff :
        smallInfectivityMedianDiscriminant μx vx₁ vn -
          smallInfectivityMedianDiscriminant μx vx₂ vn =
          (vx₂ - vx₁) *
            (2 * Real.log 2 - (μx + μx ^ 2 / 2 + (vx₁ + vx₂) / 4) +
              (μx ^ 2 + vx₁ + vx₂) * vn) := by
      simp only [smallInfectivityMedianDiscriminant_def]
      ring
    have hvx_avg : (vx₁ + vx₂) / 4 ≤ (μx - μx ^ 2) / 2 := by
      linarith [h₁.2.1, h₂.2.1]
    have hmean_ub : μx + μx ^ 2 / 2 + (vx₁ + vx₂) / 4 < 3 / 4 := by
      linarith
    have hlog2 : (3 / 4 : ℝ) < 2 * Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hvn_term : 0 ≤ (μx ^ 2 + vx₁ + vx₂) * vn := by
      refine mul_nonneg ?_ hvn
      linarith [sq_nonneg μx, h₁.1, h₂.1]
    have hbracket :
        0 < 2 * Real.log 2 - (μx + μx ^ 2 / 2 + (vx₁ + vx₂) / 4) +
          (μx ^ 2 + vx₁ + vx₂) * vn := by
      linarith
    linarith [mul_pos (sub_pos.mpr hvx) hbracket]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt h₂.2.2.le hdisc_lt) (by norm_num)

/-- Concrete intended-domain witness verifying positive median discriminant, positive median dose,
exact median-dose value `1 / 2`, derivative matching `smallInfectivityMedianSlope`, and strict
decrease of the median slope with increasing infectivity variance `vx`. -/
theorem smallInfectivityMedianSlope_witness :
    let μx : ℝ := 1 / 4
    let vx₁ : ℝ := 1 / 200
    let vx₂ : ℝ := 1 / 100
    let vn : ℝ := 1
    0 < smallInfectivityMedianDiscriminant μx vx₂ vn ∧
    0 < smallInfectivityMedianDose μx vx₂ vn ∧
    smallInfectivityApprox μx vx₂ (smallInfectivityMedianDose μx vx₂ vn) vn = 1 / 2 ∧
    HasDerivAt (fun μn ↦ smallInfectivityApprox μx vx₂ μn vn)
      (smallInfectivityMedianSlope μx vx₂ vn) (smallInfectivityMedianDose μx vx₂ vn) ∧
    smallInfectivityMedianSlope μx vx₂ vn < smallInfectivityMedianSlope μx vx₁ vn := by
  intro μx vx₁ vx₂ vn
  have hdisc1 : 0 < smallInfectivityMedianDiscriminant μx vx₁ vn := by
    simp only [smallInfectivityMedianDiscriminant_def, μx, vx₁, vn]
    linarith [Real.log_two_lt_d9]
  have hdisc2 : 0 < smallInfectivityMedianDiscriminant μx vx₂ vn := by
    simp only [smallInfectivityMedianDiscriminant_def, μx, vx₂, vn]
    linarith [Real.log_two_lt_d9]
  have hpos2 := smallInfectivityMedianDose_pos
    (by norm_num : 0 < μx) (by norm_num : 0 < vx₂) (by norm_num : 0 ≤ vn) hdisc2.le
  have hspec := smallInfectivityApprox_medianDose_spec
    (by norm_num : 0 < vx₂) hdisc2
  have hanti := smallInfectivityMedianSlope_strictAntiOn_varInfectivity
    (by norm_num : 0 < μx) (by norm_num : μx < 1 / 2) (by norm_num : 0 ≤ vn)
  have hmem1 : vx₁ ∈ {vx : ℝ | 0 ≤ vx ∧ vx ≤ μx * (1 - μx) ∧
      0 < smallInfectivityMedianDiscriminant μx vx vn} :=
    ⟨by norm_num, by norm_num [μx, vx₁], hdisc1⟩
  have hmem2 : vx₂ ∈ {vx : ℝ | 0 ≤ vx ∧ vx ≤ μx * (1 - μx) ∧
      0 < smallInfectivityMedianDiscriminant μx vx vn} :=
    ⟨by norm_num, by norm_num [μx, vx₂], hdisc2⟩
  exact ⟨hdisc2, hpos2, hspec.1, hspec.2, hanti hmem1 hmem2 (by norm_num)⟩

/-! ### Domain necessity, Poisson median slope, `μx`-monotonicity, and Beta separation -/

/-- Whenever `0 < vx` and the quadratic discriminant `smallInfectivityMedianDiscriminant μx vx vn`
is strictly negative, `smallInfectivityApprox μx vx μn vn < 1 / 2` for every `μn : ℝ`, so no median
dose exists for `f₁` at fixed `vn`. -/
theorem smallInfectivityApprox_lt_half_of_discriminant_neg {μx vx vn : ℝ}
    (hvx : 0 < vx) (hdisc : smallInfectivityMedianDiscriminant μx vx vn < 0) (μn : ℝ) :
    smallInfectivityApprox μx vx μn vn < 1 / 2 := by
  set B : ℝ := μx + μx ^ 2 / 2 + vx / 2
  set Δ : ℝ := smallInfectivityMedianDiscriminant μx vx vn
  have hid :
      2 * vx * (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)) =
        (vx * μn - B) ^ 2 - Δ - 2 * vx * Real.log 2 := by
    simp only [B, Δ, smallInfectivityMedianDiscriminant_def]
    ring
  have hsq : 0 ≤ (vx * μn - B) ^ 2 := sq_nonneg _
  have hrhs : -2 * vx * Real.log 2 <
      2 * vx * (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)) := by
    linarith
  have h2vx : 0 < 2 * vx := by positivity
  have hexp_arg :
      -Real.log 2 < -μx * μn + μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn) := by
    nlinarith
  have hexp : (1 / 2 : ℝ) <
      Real.exp (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)) := by
    have hlog : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log two_pos]
      norm_num
    rw [← hlog]
    exact Real.exp_lt_exp.mpr hexp_arg
  rw [smallInfectivityApprox_def]
  linarith

/-- For a Poisson dose distribution (`vn = μn`, so dose variance varies with mean dose),
`smallInfectivityApprox μx vx μn μn` has derivative `μx / 2 - vx / 2 * μ50` at any median dose
`μ50` solving `smallInfectivityApprox μx vx μ50 μ50 = 1 / 2` (differing at finite `μx` from Eq.
`eq:cor_n50_general`, which differentiates at fixed `vn`). -/
theorem smallInfectivityApprox_poisson_deriv_at_median {μx vx μ50 : ℝ}
    (hmed : smallInfectivityApprox μx vx μ50 μ50 = 1 / 2) :
    HasDerivAt (fun μn ↦ smallInfectivityApprox μx vx μn μn)
      (μx / 2 - vx / 2 * μ50) μ50 := by
  have hfun : (fun μn : ℝ ↦ smallInfectivityApprox μx vx μn μn) =
      fun μn : ℝ ↦ 1 - Real.exp (-μx * μn + vx / 2 * μn ^ 2) := by
    funext μn
    rw [smallInfectivityApprox_def]
    congr 2
    ring
  rw [hfun]
  have hd : HasDerivAt (fun μn : ℝ ↦ -μx * μn + vx / 2 * μn ^ 2) (-μx + vx * μ50) μ50 := by
    have hd1 : HasDerivAt (fun μn : ℝ ↦ -μx * μn) (-μx) μ50 := by
      simpa using (hasDerivAt_id μ50).const_mul (-μx)
    have hd2 : HasDerivAt (fun μn : ℝ ↦ vx / 2 * μn ^ 2) (vx * μ50) μ50 := by
      refine ((hasDerivAt_pow 2 μ50).const_mul (vx / 2)).congr_deriv ?_
      ring
    exact hd1.add hd2
  have hexp_val : Real.exp (-μx * μ50 + vx / 2 * μ50 ^ 2) = 1 / 2 := by
    rw [smallInfectivityApprox_def] at hmed
    have harg : -μx * μ50 + μx ^ 2 / 2 * (μ50 - μ50) + vx / 2 * (μ50 ^ 2 - μ50 + μ50) =
        -μx * μ50 + vx / 2 * μ50 ^ 2 := by ring
    rw [harg] at hmed
    linarith
  refine ((hasDerivAt_const μ50 (1 : ℝ)).sub hd.exp).congr_deriv ?_
  rw [hexp_val]
  ring

/-- Non-asymptotic strict monotonicity of `smallInfectivityMedianSlope` in the mean infectivity
`μx`: for any `0 ≤ vx` and `vn : ℝ`, `smallInfectivityMedianSlope μx vx vn` is strictly increasing
on `{μx : ℝ | 0 < μx ∧ 0 < smallInfectivityMedianDiscriminant μx vx vn}`. -/
theorem smallInfectivityMedianSlope_strictMonoOn_meanInfectivity {vx vn : ℝ} (hvx : 0 ≤ vx) :
    StrictMonoOn (fun μx ↦ smallInfectivityMedianSlope μx vx vn)
      {μx : ℝ | 0 < μx ∧ 0 < smallInfectivityMedianDiscriminant μx vx vn} := by
  intro μ₁ h₁ μ₂ h₂ hlt
  let Δfun : ℝ → ℝ := fun μ ↦ smallInfectivityMedianDiscriminant μ vx vn
  let Δ' : ℝ → ℝ := fun μ ↦ 2 * (μ + μ ^ 2 / 2 + vx / 2) * (1 + μ) - 2 * vx * vn * μ
  have hderiv : ∀ μ : ℝ, HasDerivAt Δfun (Δ' μ) μ := by
    intro μ
    have hB : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2 + vx / 2) (1 + μ) μ := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) μ μ := by
        refine ((hasDerivAt_pow 2 μ).div_const 2).congr_deriv ?_
        ring
      exact (((hasDerivAt_id μ).add hp).add_const (vx / 2)).congr_deriv (by ring)
    have hB2 : HasDerivAt (fun t : ℝ ↦ (t + t ^ 2 / 2 + vx / 2) ^ 2)
        (2 * (μ + μ ^ 2 / 2 + vx / 2) * (1 + μ)) μ := by
      refine ((hB.pow 2)).congr_deriv ?_
      ring
    have hvn_d : HasDerivAt (fun t : ℝ ↦ vx * (t ^ 2 + vx) * vn) (2 * vx * vn * μ) μ := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + vx) (2 * μ) μ := by
        simpa using (hasDerivAt_pow 2 μ).add_const vx
      refine (((hp.const_mul vx).mul_const vn)).congr_deriv ?_
      ring
    refine ((hB2.sub (hasDerivAt_const μ (2 * vx * Real.log 2))).sub hvn_d).congr_deriv ?_
    simp only [Δ']
    ring
  have hderiv_pos : ∀ {μ : ℝ}, 0 < μ → 0 ≤ Δfun μ → 0 < Δ' μ := by
    intro μ hμ0 hΔ0
    set B : ℝ := μ + μ ^ 2 / 2 + vx / 2
    have hBpos : 0 < B := by positivity
    rcases eq_or_lt_of_le hvx with rfl | hvx_pos
    · have hΔ'eq : Δ' μ = 2 * (μ + μ ^ 2 / 2) * (1 + μ) := by
        simp only [Δ']
        ring
      rw [hΔ'eq]
      positivity
    · have hlog2 : 0 ≤ 2 * vx * Real.log 2 := by
        have := Real.log_pos one_lt_two
        positivity
      have hvn_le : vx * (μ ^ 2 + vx) * vn ≤ B ^ 2 := by
        have hΔeq : Δfun μ = B ^ 2 - 2 * vx * Real.log 2 - vx * (μ ^ 2 + vx) * vn := rfl
        linarith
      have hden_pos : 0 < μ ^ 2 + vx := by positivity
      have hmul_le : vx * vn * (μ ^ 2 + vx) ≤ B ^ 2 := by linarith
      have hkey : 0 < 2 * B * ((1 + μ) * (μ ^ 2 + vx) - μ * B) := by
        have hinner : (1 + μ) * (μ ^ 2 + vx) - μ * B = μ ^ 3 / 2 + vx + μ * vx / 2 := by
          simp only [B]
          ring
        rw [hinner]
        positivity
      have hscaled : 0 < (μ ^ 2 + vx) * Δ' μ := by
        have hid : (μ ^ 2 + vx) * Δ' μ =
            2 * B * ((1 + μ) * (μ ^ 2 + vx) - μ * B) +
              2 * μ * (B ^ 2 - vx * vn * (μ ^ 2 + vx)) := by
          simp only [Δ', B]
          ring
        rw [hid]
        nlinarith
      exact pos_of_mul_pos_right hscaled hden_pos.le
  have hcont : Continuous Δfun := continuous_iff_continuousAt.mpr fun μ ↦ (hderiv μ).continuousAt
  have hpos_on : ∀ μ ∈ Set.Icc μ₁ μ₂, 0 < Δfun μ := by
    by_contra hneg
    push Not at hneg
    let S : Set ℝ := {μ ∈ Set.Icc μ₁ μ₂ | Δfun μ ≤ 0}
    obtain ⟨μ₀, hμ₀_mem, hμ₀_le⟩ := hneg
    have hSne : S.Nonempty := ⟨μ₀, hμ₀_mem, hμ₀_le⟩
    have hSclosed : IsClosed S := isClosed_Icc.inter (isClosed_le hcont continuous_const)
    have hSbdd : BddBelow S := ⟨μ₁, fun _ h ↦ h.1.1⟩
    set t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
    have hμ₁_lt : μ₁ < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 ?_
      intro heq
      have hle : Δfun μ₁ ≤ 0 := heq ▸ ht₀_mem.2
      linarith [h₁.2]
    have ht₀_nonneg : 0 ≤ Δfun t₀ := by
      have hlim : Tendsto (fun k : ℕ ↦ t₀ - (t₀ - μ₁) / (k + 2 : ℝ)) atTop (𝓝 t₀) := by
        have hdiv : Tendsto (fun k : ℕ ↦ (t₀ - μ₁) / (k + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hdiv
      refine le_of_tendsto_of_tendsto tendsto_const_nhds (hcont.continuousAt.tendsto.comp hlim) ?_
      filter_upwards with k
      have hk_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hk_gt : (1 : ℝ) < (k + 2 : ℝ) := by linarith
      have hmem1 : μ₁ ≤ t₀ - (t₀ - μ₁) / (k + 2 : ℝ) := by
        have hsub : (t₀ - μ₁) / (k + 2 : ℝ) ≤ t₀ - μ₁ :=
          div_le_self (sub_nonneg.mpr hμ₁_lt.le) hk_gt.le
        linarith
      have hmem2 : t₀ - (t₀ - μ₁) / (k + 2 : ℝ) < t₀ := by
        have hpos : 0 < (t₀ - μ₁) / (k + 2 : ℝ) := div_pos (sub_pos.mpr hμ₁_lt) hk_pos
        linarith
      have hnot : t₀ - (t₀ - μ₁) / (k + 2 : ℝ) ∉ S :=
        fun hs ↦ not_lt_of_ge (csInf_le hSbdd hs) hmem2
      simp only [S, Set.mem_ofPred_eq, Set.mem_Icc, not_and, not_le] at hnot
      exact (hnot ⟨hmem1, hmem2.le.trans ht₀_mem.1.2⟩).le
    have ht₀_eq : Δfun t₀ = 0 := le_antisymm ht₀_mem.2 ht₀_nonneg
    have hd₀ : 0 < Δ' t₀ := hderiv_pos (h₁.1.trans hμ₁_lt) ht₀_nonneg
    have hslope := (hderiv t₀).tendsto_slope_zero_left
    have hev := (hslope.eventually (lt_mem_nhds hd₀)).and
      (Ioo_mem_nhdsLT (neg_lt_zero.mpr (sub_pos.mpr hμ₁_lt)))
    obtain ⟨h, hh_slope, hh_mem⟩ := hev.exists
    have hh_neg : h < 0 := hh_mem.2
    have hlt_mem : t₀ + h ∈ Set.Icc μ₁ μ₂ :=
      ⟨by linarith [hh_mem.1], by linarith [hh_mem.2, ht₀_mem.1.2]⟩
    have hnot : t₀ + h ∉ S := fun hs ↦ not_lt_of_ge (csInf_le hSbdd hs) (by linarith)
    simp only [S, Set.mem_ofPred_eq, Set.mem_Icc, not_and, not_le] at hnot
    have hpos_h : 0 < Δfun (t₀ + h) := hnot hlt_mem
    have hslope_pos : 0 < (Δfun (t₀ + h) - Δfun t₀) / h := by
      simpa [div_eq_inv_mul] using hh_slope
    have hnum_neg : Δfun (t₀ + h) - Δfun t₀ < 0 := by
      have hprod := mul_neg_of_neg_of_pos hh_neg hslope_pos
      rwa [mul_div_cancel₀ _ hh_neg.ne] at hprod
    linarith
  have hstrict : StrictMonoOn Δfun (Set.Icc μ₁ μ₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc μ₁ μ₂) (Continuous.continuousOn hcont) ?_
    intro μ hμ
    rw [interior_Icc] at hμ
    have hmem : μ ∈ Set.Icc μ₁ μ₂ := Set.Ioo_subset_Icc_self hμ
    rw [(hderiv μ).deriv]
    exact hderiv_pos (h₁.1.trans hμ.1) (hpos_on μ hmem).le
  have hΔ_lt : Δfun μ₁ < Δfun μ₂ :=
    hstrict (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
  simp only [smallInfectivityMedianSlope_def]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt h₁.2.le hΔ_lt) (by norm_num)

/-- Concrete witness showing that non-asymptotic antitonicity of `smallInfectivityMedianSlope`
in `vx` requires an upper bound on `μx` (such as `μx < 1 / 2`): at `μx = 19 / 20` and `vn = 0`,
both `vx₁ = 0` and `vx₂ = 1 / 1000` lie in `[0, μx * (1 - μx)]` with positive median
discriminant, yet `smallInfectivityMedianSlope μx vx₁ vn < smallInfectivityMedianSlope μx vx₂ vn`.
-/
theorem smallInfectivityMedianSlope_not_anti_large_mean_counterexample :
    let μx : ℝ := 19 / 20
    let vx₁ : ℝ := 0
    let vx₂ : ℝ := 1 / 1000
    let vn : ℝ := 0
    0 ≤ vx₁ ∧ vx₁ < vx₂ ∧ vx₂ ≤ μx * (1 - μx) ∧
    0 < smallInfectivityMedianDiscriminant μx vx₁ vn ∧
    0 < smallInfectivityMedianDiscriminant μx vx₂ vn ∧
    smallInfectivityMedianSlope μx vx₁ vn < smallInfectivityMedianSlope μx vx₂ vn := by
  intro μx vx₁ vx₂ vn
  have hdisc1 : 0 < smallInfectivityMedianDiscriminant μx vx₁ vn := by
    simp only [smallInfectivityMedianDiscriminant_def, μx, vx₁, vn]
    norm_num
  have hdisc2 : 0 < smallInfectivityMedianDiscriminant μx vx₂ vn := by
    simp only [smallInfectivityMedianDiscriminant_def, μx, vx₂, vn]
    linarith [Real.log_two_lt_d9]
  have hlt : smallInfectivityMedianDiscriminant μx vx₁ vn <
      smallInfectivityMedianDiscriminant μx vx₂ vn := by
    simp only [smallInfectivityMedianDiscriminant_def, μx, vx₁, vx₂, vn]
    linarith [Real.log_two_lt_d9]
  refine ⟨by norm_num, by norm_num, by norm_num [μx, vx₂], hdisc1, hdisc2, ?_⟩
  simp only [smallInfectivityMedianSlope_def]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hdisc1.le hlt) (by norm_num)

/-- Separation between the exact Beta model `P^(C₁)` and the second-order cumulant approximation
`smallInfectivityApprox` (`f₁`): at `(m, v) = (1, 1)` (`μ_x = ε`, `v_x = ε ^ 2`), for all
sufficiently small `ε > 0` and any fixed `vn : ℝ`, the exact Beta model attains `1 / 2` with
normalized median slope converging to `1 / 4 > 0`, whereas `2 * v * log 2 > m ^ 2`, so
`smallInfectivityMedianDiscriminant (ε * 1) (ε ^ 2 * 1) vn < 0` and `f₁` remains strictly below
`1 / 2` for every `μn : ℝ`. -/
theorem betaModelMedianSlopeMV_pos_while_smallInfectivityApprox_lt_half (vn : ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 / ε) * betaModelMedianSlopeMV (ε * 1) (ε ^ 2 * 1))
      (𝓝[>] 0) (𝓝 (1 / 4)) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < betaModelMedianDoseMV (ε * 1) (ε ^ 2 * 1) ∧
      0 < betaModelMedianSlopeMV (ε * 1) (ε ^ 2 * 1) ∧
      smallInfectivityMedianDiscriminant (ε * 1) (ε ^ 2 * 1) vn < 0 ∧
      ∀ μn : ℝ, smallInfectivityApprox (ε * 1) (ε ^ 2 * 1) μn vn < 1 / 2 := by
  have hlim_raw := tendsto_betaModelMedianSlopeMV_div_eps (m := 1) (v := 1) one_pos one_pos
  have hval : (1 : ℝ) * (2 : ℝ) ^ (-1 - 1 / (1 : ℝ) ^ 2) = 1 / 4 := by
    rw [show (-1 - 1 / (1 : ℝ) ^ 2 : ℝ) = (-2 : ℝ) by norm_num,
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  rw [hval] at hlim_raw
  have hlim : Tendsto (fun ε : ℝ ↦ (1 / ε) * betaModelMedianSlopeMV (ε * 1) (ε ^ 2 * 1))
      (𝓝[>] 0) (𝓝 (1 / 4)) := by
    simpa only [mul_one, one_pow] using hlim_raw
  refine ⟨hlim, ?_⟩
  let q : ℝ → ℝ := fun ε ↦
    (1 + ε * (1 ^ 2 + 1) / 2) ^ 2 - 2 * 1 * Real.log 2 - ε ^ 2 * 1 * (1 ^ 2 + 1) * vn
  have hq_cont : Continuous q := by
    simp only [q]
    fun_prop
  have hq0 : q 0 < 0 := by
    simp only [q]
    linarith [Real.log_two_gt_d9]
  have hq_neg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q ε < 0 :=
    hq_cont.continuousWithinAt.eventually (gt_mem_nhds hq0)
  have hslope_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (1 / ε) * betaModelMedianSlopeMV (ε * 1) (ε ^ 2 * 1) :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hq_neg, hslope_pos] with
    ε hε hq hs
  have hε0 : 0 < ε := hε.1
  have hεhalf : ε < 1 / 2 := hε.2
  have hvmax : ε ^ 2 * 1 < betaMaxVar (ε * 1) := by
    rw [betaMaxVar_def]
    nlinarith
  have hα : 0 < betaAlphaOfMoments (ε * 1) (ε ^ 2 * 1) :=
    betaAlphaOfMoments_pos (by positivity) (by positivity) hvmax
  have hβ : 0 < betaBetaOfMoments (ε * 1) (ε ^ 2 * 1) :=
    betaBetaOfMoments_pos (by linarith) (by positivity) hvmax
  have hspec := betaModelMedianDose_spec hα hβ
  have hdose_pos : 0 < betaModelMedianDoseMV (ε * 1) (ε ^ 2 * 1) := by
    simpa [betaModelMedianDoseMV_def] using hspec.1
  have hslope_pos' : 0 < betaModelMedianSlopeMV (ε * 1) (ε ^ 2 * 1) :=
    pos_of_mul_pos_right hs (one_div_nonneg.mpr hε0.le)
  have hdisc_eq : smallInfectivityMedianDiscriminant (ε * 1) (ε ^ 2 * 1) vn = ε ^ 2 * q ε := by
    simp only [smallInfectivityMedianDiscriminant_def, q]
    ring
  have hdisc_neg : smallInfectivityMedianDiscriminant (ε * 1) (ε ^ 2 * 1) vn < 0 := by
    rw [hdisc_eq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hε0) hq
  exact ⟨hdose_pos, hslope_pos', hdisc_neg,
    smallInfectivityApprox_lt_half_of_discriminant_neg (by positivity) hdisc_neg⟩

/-! ### Exact `\hat{P}` median dose, small-infectivity Laplace limit, and counterexample to
`cor:n50_general` -/

private lemma integrable_one_sub_mul_rpow
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    {ε n : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hn : 0 ≤ n) :
    Integrable (fun x : ℝ ↦ (1 - ε * x) ^ n) μX := by
  refine Integrable.of_mem_Icc 0 1
    ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const n).aemeasurable ?_
  filter_upwards [hX] with x hx
  have hex0 : 0 ≤ 1 - ε * x := by nlinarith [hx.1, hx.2]
  exact ⟨Real.rpow_nonneg hex0 n, Real.rpow_le_one hex0 (by nlinarith [hx.1, hx.2]) hn⟩

private lemma betweenHostInfectionProbReal_map_mul_eq
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    {ε n : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hn : 0 ≤ n) :
    betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) n =
      1 - ∫ x, (1 - ε * x) ^ n ∂μX := by
  have hmeas_mul : Measurable (fun x : ℝ ↦ ε * x) := measurable_const.mul measurable_id
  have hmeas_p : Measurable (fun y : ℝ ↦ homogeneousInfectionProbReal y n) := by
    simp_rw [homogeneousInfectionProbReal_def]
    exact measurable_const.sub ((measurable_const.sub measurable_id).pow_const n)
  rw [betweenHostInfectionProbReal_def,
    integral_map hmeas_mul.aemeasurable hmeas_p.aestronglyMeasurable]
  simp only [homogeneousInfectionProbReal_def]
  rw [integral_sub (integrable_const 1) (integrable_one_sub_mul_rpow hX hε0 hε1 hn),
    integral_const, probReal_univ, smul_eq_mul, mul_one]

private lemma hasDerivAt_betweenHostInfectionProbReal_map_mul
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    {ε n : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn : 0 < n) :
    HasDerivAt (fun t ↦ betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) t)
      (∫ x, (-Real.log (1 - ε * x)) * (1 - ε * x) ^ n ∂μX) n := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ (1 - ε * x) ^ t
  let F' : ℝ → ℝ → ℝ := fun t x ↦ Real.log (1 - ε * x) * (1 - ε * x) ^ t
  let bound : ℝ → ℝ := fun _ ↦ -Real.log (1 - ε)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hF_meas : ∀ᶠ t in 𝓝 n, AEStronglyMeasurable (F t) μX := by
    refine Eventually.of_forall fun t ↦ ?_
    exact ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const
      t).aestronglyMeasurable
  have hF_int : Integrable (F n) μX := integrable_one_sub_mul_rpow hX hε0.le hε1.le hn.le
  have hF'_meas : AEStronglyMeasurable (F' n) μX :=
    ((measurable_const.sub (measurable_const.mul measurable_id)).log.mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const
        n)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μX, ∀ t ∈ Metric.ball n (n / 2), ‖F' t x‖ ≤ bound x := by
    filter_upwards [hX] with x hx t ht
    have ht_pos : 0 ≤ t := by linarith [abs_lt.mp (Metric.mem_ball.mp ht)]
    have hlow : 1 - ε ≤ 1 - ε * x := by nlinarith [hx.1, hx.2]
    have hpos : 0 < 1 - ε * x := h1ε.trans_le hlow
    have hle1 : 1 - ε * x ≤ 1 := by nlinarith [hx.1, hx.2]
    have hrpow_le : (1 - ε * x) ^ t ≤ 1 := Real.rpow_le_one hpos.le hle1 ht_pos
    have hrpow_nn : 0 ≤ (1 - ε * x) ^ t := Real.rpow_nonneg hpos.le t
    have hlog_le : Real.log (1 - ε * x) ≤ 0 := Real.log_nonpos hpos.le hle1
    have hlog_ge : Real.log (1 - ε) ≤ Real.log (1 - ε * x) := Real.log_le_log h1ε hlow
    have habs_log : |Real.log (1 - ε * x)| ≤ -Real.log (1 - ε) := by
      rw [abs_of_nonpos hlog_le]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrpow_nn]
    exact (mul_le_mul habs_log hrpow_le hrpow_nn (by linarith)).trans_eq (mul_one _)
  have h_deriv : ∀ᵐ x ∂μX, ∀ t ∈ Metric.ball n (n / 2), HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    filter_upwards [hX] with x hx t _
    have hpos : 0 < 1 - ε * x := h1ε.trans_le (by nlinarith [hx.1, hx.2])
    simpa [F, F', mul_comm] using ((hasDerivAt_id t).const_rpow hpos)
  have hI : HasDerivAt (fun t ↦ ∫ x, F t x ∂μX) (∫ x, F' n x ∂μX) n :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds n (half_pos hn)) hF_meas hF_int hF'_meas h_bound
      (integrable_const _) h_deriv).2
  have hsub := (hasDerivAt_const n (1 : ℝ)).sub hI
  have heq : (fun t ↦ betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) t) =ᶠ[𝓝 n]
      (fun t ↦ 1 - ∫ x, F t x ∂μX) := by
    filter_upwards [Ioo_mem_nhds (half_lt_self hn) (lt_add_one n)] with t ht
    exact betweenHostInfectionProbReal_map_mul_eq hX hε0.le hε1.le ((half_pos hn).le.trans ht.1.le)
  refine (hsub.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [zero_sub, ← integral_neg]
  congr 1
  funext x
  simp [F']

private lemma measure_Ioc_pos_of_singleton_zero_lt_half
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) :
    0 < μX (Set.Ioc 0 1) := by
  have hnull : μX (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [ae_iff] at hX
    exact measure_mono_null (fun x hx ↦ hx) hX
  have hIcc : μX (Set.Icc (0 : ℝ) 1) = 1 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).mp hnull
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) ∪ Set.Ioc 0 1 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr ⟨hpos, hx.2⟩
  have hsum : (1 : ℝ≥0∞) ≤ μX {0} + μX (Set.Ioc 0 1) := by
    calc
      (1 : ℝ≥0∞) = μX (Set.Icc (0 : ℝ) 1) := hIcc.symm
      _ ≤ μX (({0} : Set ℝ) ∪ Set.Ioc 0 1) := measure_mono hsub
      _ ≤ μX {0} + μX (Set.Ioc 0 1) := measure_union_le _ _
  have h0_lt : μX {0} < 1 / 2 := by
    rw [measureReal_def] at h0
    rw [← ENNReal.toReal_lt_toReal (measure_ne_top μX {0}) (by norm_num)]
    simpa using h0
  by_contra hle
  have hzero : μX (Set.Ioc 0 1) = 0 := le_antisymm (not_lt.mp hle) bot_le
  rw [hzero, add_zero] at hsum
  exact not_le_of_gt (h0_lt.trans (by norm_num)) hsum

private lemma strictMonoOn_betweenHostInfectionProbReal_map_mul
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (fun n ↦ betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) n)
      (Set.Ici 0) := by
  intro n₁ hn₁ n₂ hn₂ hlt
  dsimp only
  rw [betweenHostInfectionProbReal_map_mul_eq hX hε0.le hε1.le hn₁,
    betweenHostInfectionProbReal_map_mul_eq hX hε0.le hε1.le hn₂]
  have hint1 := integrable_one_sub_mul_rpow hX hε0.le hε1.le hn₁
  have hint2 := integrable_one_sub_mul_rpow hX hε0.le hε1.le hn₂
  have hnn : 0 ≤ᵐ[μX] (fun x : ℝ ↦ (1 - ε * x) ^ n₁ - (1 - ε * x) ^ n₂) := by
    filter_upwards [hX] with x hx
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge (by nlinarith [hx.1, hx.2])
      (by nlinarith [hx.1, hx.2]) hlt.le)
  have hsupp : Set.Ioc (0 : ℝ) 1 ⊆
      Function.support (fun x : ℝ ↦ (1 - ε * x) ^ n₁ - (1 - ε * x) ^ n₂) := by
    intro x hx
    exact ne_of_gt (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt
      (by nlinarith [hx.1, hx.2]) (by nlinarith [hx.1, hx.2]) hlt))
  have hpos_int : 0 < ∫ x, ((1 - ε * x) ^ n₁ - (1 - ε * x) ^ n₂) ∂μX :=
    (integral_pos_iff_support_of_nonneg_ae hnn (hint1.sub hint2)).mpr
      ((measure_Ioc_pos_of_singleton_zero_lt_half hX h0).trans_le (measure_mono hsupp))
  rw [integral_sub hint1 hint2] at hpos_int
  linarith

private lemma tendsto_betweenHostInfectionProbReal_map_mul_atTop
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℝ ↦ betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) n)
      atTop (𝓝 (1 - μX.real {0})) := by
  have hdom : Tendsto (fun n : ℝ ↦ ∫ x, (1 - ε * x) ^ n ∂μX) atTop
      (𝓝 (∫ x, Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) x ∂μX)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := μX) (l := atTop) (F := fun n x ↦ (1 - ε * x) ^ n)
      (f := Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)))
      (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with n _
      exact ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const
        n).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with n hn
      filter_upwards [hX] with x hx
      have hpos : 0 ≤ 1 - ε * x := by nlinarith [hx.1, hx.2]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos n)]
      exact Real.rpow_le_one hpos (by nlinarith [hx.1, hx.2]) hn
    · filter_upwards [hX] with x hx
      by_cases hx0 : x = 0
      · subst hx0; simp [Set.indicator_of_mem]
      · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have ht := tendsto_rpow_atTop_of_base_lt_one (1 - ε * x)
          (by nlinarith [hx.1, hx.2]) (by nlinarith)
        simpa [Set.indicator_of_notMem, hx0] using ht
  have hind : ∫ x, Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) x ∂μX = μX.real {0} := by
    rw [integral_indicator (measurableSet_singleton 0)]; simp [measureReal_def]
  rw [hind] at hdom
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hdom).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with n hn
  exact (betweenHostInfectionProbReal_map_mul_eq hX hε0.le hε1.le hn).symm

/-- Existence and uniqueness of a positive exact median dose `n_{50} > 0` solving
`betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) n_{50} = 1 / 2` for any probability measure
`μX` carried on `[0, 1]` with `μX.real {0} < 1 / 2` and any `ε ∈ (0, 1)`. -/
theorem existsUnique_betweenHostInfectionProbReal_map_mul_eq_half
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃! n : ℝ, n ∈ Set.Ioi (0 : ℝ) ∧
      betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) n = 1 / 2 := by
  have hlim := tendsto_betweenHostInfectionProbReal_map_mul_atTop hX hε0 hε1
  have hgt : (1 / 2 : ℝ) < 1 - μX.real {0} := by linarith
  obtain ⟨N, hN0, hNhalf⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (lt_mem_nhds hgt))).exists
  have hcont : ContinuousOn
      (fun t ↦ betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) t) (Set.Icc 0 N) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have ht_right : Tendsto
          (fun s : ℝ ↦ betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) s) (𝓝[≥] 0) (𝓝 0) := by
        have hdom : Tendsto (fun s : ℝ ↦ ∫ x, (1 - ε * x) ^ s ∂μX) (𝓝[≥] 0)
            (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂μX)) := by
          refine tendsto_integral_filter_of_dominated_convergence
            (μ := μX) (l := 𝓝[≥] (0 : ℝ)) (F := fun s x ↦ (1 - ε * x) ^ s)
            (f := fun _ ↦ (1 : ℝ)) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
          · filter_upwards with s
            exact ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const
              s).aestronglyMeasurable
          · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
            filter_upwards [hX] with x hx
            have hpos : 0 ≤ 1 - ε * x := by nlinarith [hx.1, hx.2]
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos s)]
            exact Real.rpow_le_one hpos (by nlinarith [hx.1, hx.2]) hs
          · filter_upwards [hX] with x hx
            have hpos : 0 < 1 - ε * x := by nlinarith [hx.1, hx.2]
            have hct : ContinuousAt (fun s : ℝ ↦ (1 - ε * x) ^ s) 0 :=
              ((hasDerivAt_id (0 : ℝ)).const_rpow hpos).continuousAt
            have hlim0 :
                Tendsto (fun s : ℝ ↦ (1 - ε * x) ^ s) (𝓝[≥] 0) (𝓝 ((1 - ε * x) ^ (0 : ℝ))) :=
              hct.tendsto.mono_left nhdsWithin_le_nhds
            simpa using hlim0
        have hsub : Tendsto (fun s : ℝ ↦ 1 - ∫ x, (1 - ε * x) ^ s ∂μX) (𝓝[≥] 0) (𝓝 0) := by
          have h1 : ∫ _ : ℝ, (1 : ℝ) ∂μX = 1 := by simp
          rw [h1] at hdom
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdom
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
        exact (betweenHostInfectionProbReal_map_mul_eq hX hε0.le hε1.le hs).symm
      rw [ContinuousWithinAt, betweenHostInfectionProbReal_zero]
      exact ht_right.mono_left (nhdsWithin_mono 0 fun x hx ↦ hx.1)
    · exact (hasDerivAt_betweenHostInfectionProbReal_map_mul
        hX hε0 hε1 ht_pos).continuousAt.continuousWithinAt
  have h0_eq : betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) 0 = 0 :=
    betweenHostInfectionProbReal_zero _
  obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ :=
    intermediate_value_Icc hN0.le hcont ⟨by rw [h0_eq]; norm_num, hNhalf.le⟩
  have hn₀_pos : 0 < n₀ := by
    rcases eq_or_lt_of_le hn₀_mem.1 with rfl | hpos
    · dsimp only at hn₀_eq; rw [h0_eq] at hn₀_eq; norm_num at hn₀_eq
    · exact hpos
  refine ⟨n₀, ⟨hn₀_pos, hn₀_eq⟩, fun m ⟨hm_pos, hm_eq⟩ ↦ ?_⟩
  have hmono := strictMonoOn_betweenHostInfectionProbReal_map_mul hX h0 hε0 hε1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt'
  · have := hmono (Set.mem_Ici.mpr hm_pos.le) (Set.mem_Ici.mpr hn₀_pos.le) hlt; linarith
  · have := hmono (Set.mem_Ici.mpr hn₀_pos.le) (Set.mem_Ici.mpr hm_pos.le) hgt'; linarith

/-- Exact median dose `n_{50}(μX, ε)` of the scaled exact model
`betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x))` (totalized to `0` outside the admissible
domain). -/
def betweenHostScaledMedianDose (μX : Measure ℝ) (ε : ℝ) : ℝ := by
  classical
  exact if h : IsProbabilityMeasure μX ∧ (∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) ∧
      μX.real {0} < 1 / 2 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 then
    (@existsUnique_betweenHostInfectionProbReal_map_mul_eq_half μX h.1 h.2.1 h.2.2.1 ε
      h.2.2.2.1 h.2.2.2.2).choose
  else 0

/-- Exact median-dose slope of `betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x))` at
`betweenHostScaledMedianDose μX ε`. -/
def betweenHostScaledMedianSlope (μX : Measure ℝ) (ε : ℝ) : ℝ :=
  ∫ x, (-Real.log (1 - ε * x)) * (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε) ∂μX

/-- Unfolding lemma for `betweenHostScaledMedianSlope`. -/
theorem betweenHostScaledMedianSlope_def (μX : Measure ℝ) (ε : ℝ) :
    betweenHostScaledMedianSlope μX ε =
      ∫ x, (-Real.log (1 - ε * x)) *
        (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε) ∂μX := by
  rfl

/-- Specification of `betweenHostScaledMedianDose` and `betweenHostScaledMedianSlope`:
for `μX` supported on `[0, 1]` with `μX.real {0} < 1 / 2` and `ε ∈ (0, 1)`, `0 < n_{50}`,
`betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) n_{50} = 1 / 2`, and the derivative at
`n_{50}` equals `betweenHostScaledMedianSlope μX ε`. -/
theorem betweenHostScaledMedianDose_spec
    {μX : Measure ℝ} [hprob : IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < betweenHostScaledMedianDose μX ε ∧
    betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x))
      (betweenHostScaledMedianDose μX ε) = 1 / 2 ∧
    HasDerivAt (fun t ↦ betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) t)
      (betweenHostScaledMedianSlope μX ε) (betweenHostScaledMedianDose μX ε) := by
  have hcond : IsProbabilityMeasure μX ∧ (∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) ∧
      μX.real {0} < 1 / 2 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hprob, hX, h0, hε0, hε1⟩
  have hchoose :=
    (existsUnique_betweenHostInfectionProbReal_map_mul_eq_half hX h0 hε0 hε1).choose_spec.1
  have hdose_eq : betweenHostScaledMedianDose μX ε =
      (existsUnique_betweenHostInfectionProbReal_map_mul_eq_half hX h0 hε0 hε1).choose := by
    dsimp [betweenHostScaledMedianDose]
    split_ifs with h_if
    · rfl
    · exact absurd hcond h_if
  rw [← hdose_eq] at hchoose
  exact ⟨hchoose.1, hchoose.2,
    hasDerivAt_betweenHostInfectionProbReal_map_mul hX hε0 hε1 hchoose.1⟩

private lemma strictAntiOn_integral_exp_neg
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) :
    StrictAntiOn (fun c : ℝ ↦ ∫ x, Real.exp (-c * x) ∂μX) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hint : ∀ {c : ℝ}, 0 ≤ c → Integrable (fun x : ℝ ↦ Real.exp (-c * x)) μX := by
    intro c hc
    refine Integrable.of_mem_Icc 0 1 (by fun_prop) ?_
    filter_upwards [hX] with x hx
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [hc, hx.1])⟩
  have hnn : 0 ≤ᵐ[μX] (fun x : ℝ ↦ Real.exp (-c₁ * x) - Real.exp (-c₂ * x)) :=
    hX.mono fun x hx ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hx.1]))
  have hsupp : Set.Ioc (0 : ℝ) 1 ⊆
      Function.support (fun x : ℝ ↦ Real.exp (-c₁ * x) - Real.exp (-c₂ * x)) :=
    fun _ hx ↦ ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [hx.1])))
  have hpos_int : 0 < ∫ x, (Real.exp (-c₁ * x) - Real.exp (-c₂ * x)) ∂μX :=
    (integral_pos_iff_support_of_nonneg_ae hnn ((hint hc₁).sub (hint hc₂))).mpr
      ((measure_Ioc_pos_of_singleton_zero_lt_half hX h0).trans_le (measure_mono hsupp))
  rw [integral_sub (hint hc₁) (hint hc₂)] at hpos_int
  linarith

private lemma existsUnique_integral_exp_neg_eq_half
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) :
    ∃! c : ℝ, c ∈ Set.Ioi (0 : ℝ) ∧ ∫ x, Real.exp (-c * x) ∂μX = 1 / 2 := by
  let L : ℝ → ℝ := fun c ↦ ∫ x, Real.exp (-c * x) ∂μX
  have hL_cont : ContinuousOn L (Set.Ici 0) := by
    refine continuousOn_iff_continuous_domRestrict.mpr
      (continuous_iff_continuousAt.mpr fun ⟨c, hc⟩ ↦ ?_)
    exact tendsto_integral_filter_of_dominated_convergence
      (μ := μX) (l := 𝓝 (⟨c, hc⟩ : Set.Ici (0 : ℝ)))
      (F := fun s x ↦ Real.exp (-(s : ℝ) * x)) (f := fun x ↦ Real.exp (-c * x))
      (bound := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun _ ↦
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ hX.mono fun x hx ↦ by
        have hs0 : (0 : ℝ) ≤ s := s.2
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hs0, hx.1]))
      (integrable_const 1)
      (hX.mono fun x _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t * x)).continuousAt.tendsto.comp
          continuous_subtype_val.continuousAt)
  have hL_anti : StrictAntiOn L (Set.Ici 0) := strictAntiOn_integral_exp_neg hX h0
  have hL_lim : Tendsto L atTop (𝓝 (μX.real {0})) := by
    have hdom : Tendsto (fun c : ℝ ↦ ∫ x, Real.exp (-c * x) ∂μX) atTop
        (𝓝 (∫ x, Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) x ∂μX)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (μ := μX) (l := atTop) (F := fun c x ↦ Real.exp (-c * x))
        (f := Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)))
        (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · filter_upwards with _
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
        filter_upwards [hX] with x hx
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
      · filter_upwards [hX] with x hx
        by_cases hx0 : x = 0
        · subst hx0; simp [Set.indicator_of_mem]
        · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
          have ht : Tendsto (fun c : ℝ ↦ Real.exp (-c * x)) atTop (𝓝 0) :=
            (Real.tendsto_exp_atBot.comp
              (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hx_pos))).congr
              fun c ↦ by simp [neg_mul]
          simpa [Set.indicator_of_notMem, hx0] using ht
    have hind : ∫ x, Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) x ∂μX = μX.real {0} := by
      rw [integral_indicator (measurableSet_singleton 0)]; simp [measureReal_def]
    rwa [hind] at hdom
  obtain ⟨M, hM0, hMlt⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hL_lim.eventually (gt_mem_nhds h0))).exists
  have hL0 : L 0 = 1 := by simp [L]
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ :=
    intermediate_value_Icc' hM0.le (hL_cont.mono Set.Icc_subset_Ici_self)
      ⟨hMlt.le, by rw [hL0]; norm_num⟩
  have hc₀_pos : 0 < c₀ := by
    rcases eq_or_lt_of_le hc₀_mem.1 with rfl | hpos
    · rw [hL0] at hc₀_eq; norm_num at hc₀_eq
    · exact hpos
  refine ⟨c₀, ⟨hc₀_pos, hc₀_eq⟩, fun c ⟨hc_pos, hc_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hL_anti (Set.mem_Ici.mpr hc_pos.le) (Set.mem_Ici.mpr hc₀_pos.le) hlt; linarith
  · have := hL_anti (Set.mem_Ici.mpr hc₀_pos.le) (Set.mem_Ici.mpr hc_pos.le) hgt; linarith

/-- Limiting rescaled median dose constant `c₅₀ > 0` solving `∫ exp (-c₅₀ * x) ∂μX = 1 / 2`. -/
def laplaceMedianScale (μX : Measure ℝ) : ℝ := by
  classical
  exact if h : IsProbabilityMeasure μX ∧ (∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) ∧
      μX.real {0} < 1 / 2 then
    (@existsUnique_integral_exp_neg_eq_half μX h.1 h.2.1 h.2.2).choose
  else 0

/-- Limiting normalized median-dose slope `∫ x * exp (-c₅₀ * x) ∂μX` of the exact model
`\hat{P}` as `ε → 0⁺`. -/
def laplaceMedianSlope (μX : Measure ℝ) : ℝ :=
  ∫ x, x * Real.exp (-laplaceMedianScale μX * x) ∂μX

/-- Unfolding lemma for `laplaceMedianSlope`. -/
theorem laplaceMedianSlope_def (μX : Measure ℝ) :
    laplaceMedianSlope μX = ∫ x, x * Real.exp (-laplaceMedianScale μX * x) ∂μX := by
  rfl

/-- Specification of `laplaceMedianScale`: `0 < c₅₀` and `∫ exp (-c₅₀ * x) ∂μX = 1 / 2`. -/
theorem laplaceMedianScale_spec
    {μX : Measure ℝ} [hprob : IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) :
    0 < laplaceMedianScale μX ∧
      ∫ x, Real.exp (-laplaceMedianScale μX * x) ∂μX = 1 / 2 := by
  have hcond : IsProbabilityMeasure μX ∧ (∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) ∧
      μX.real {0} < 1 / 2 := ⟨hprob, hX, h0⟩
  have hchoose := (existsUnique_integral_exp_neg_eq_half hX h0).choose_spec.1
  have heq : laplaceMedianScale μX = (existsUnique_integral_exp_neg_eq_half hX h0).choose := by
    dsimp [laplaceMedianScale]
    split_ifs with h_if
    · rfl
    · exact absurd hcond h_if
  rwa [← heq] at hchoose

private lemma tendsto_log_one_sub_mul_div (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.log (1 - ε * x) / ε) (𝓝[>] 0) (𝓝 (-x)) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t * x) (-x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_sub 1
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t * x)) (-x) 0 := by
    simpa using hlin.log (by norm_num : (1 - (0 : ℝ) * x) ≠ 0)
  simpa [div_eq_mul_inv, mul_comm, sub_zero, zero_add] using hlog.tendsto_slope_zero_right

private lemma tendsto_integral_one_sub_mul_rpow_div
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ∫ x, (1 - ε * x) ^ (c / ε) ∂μX) (𝓝[>] 0)
      (𝓝 (∫ x, Real.exp (-c * x) ∂μX)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := μX) (l := 𝓝[>] (0 : ℝ)) (F := fun ε x ↦ (1 - ε * x) ^ (c / ε))
    (f := fun x ↦ Real.exp (-c * x)) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · filter_upwards with ε
    exact ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const
      (c / ε)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    filter_upwards [hX] with x hx
    have hpos : 0 ≤ 1 - ε * x := by nlinarith [hε.1, hε.2, hx.1, hx.2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos _)]
    exact Real.rpow_le_one hpos (by nlinarith [hε.1, hx.1]) (div_nonneg hc.le hε.1.le)
  · filter_upwards [hX] with x hx
    have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (1 - ε * x) ^ (c / ε) = Real.exp (c * (Real.log (1 - ε * x) / ε)) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      rw [Real.rpow_def_of_pos (by nlinarith [hε.1, hε.2, hx.1, hx.2])]
      congr 1
      ring
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    have hlim_arg : Tendsto (fun ε : ℝ ↦ c * (Real.log (1 - ε * x) / ε)) (𝓝[>] 0) (𝓝 (-c * x)) := by
      simpa [mul_neg, mul_comm] using (tendsto_log_one_sub_mul_div x).const_mul c
    exact Real.continuous_exp.continuousAt.tendsto.comp hlim_arg

/-- Asymptotic rescaled exact median dose: for any probability measure `μX` on `[0, 1]` with
`μX.real {0} < 1 / 2`, `ε * betweenHostScaledMedianDose μX ε → laplaceMedianScale μX` as
`ε → 0⁺`. -/
theorem tendsto_eps_mul_betweenHostScaledMedianDose
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) :
    Tendsto (fun ε : ℝ ↦ ε * betweenHostScaledMedianDose μX ε)
      (𝓝[>] 0) (𝓝 (laplaceMedianScale μX)) := by
  set c50 : ℝ := laplaceMedianScale μX
  obtain ⟨hc50_pos, hc50_eq⟩ := laplaceMedianScale_spec hX h0
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set a : ℝ := max (c50 / 2) (c50 - δ / 2)
  set b : ℝ := c50 + δ / 2
  have ha_pos : 0 < a := lt_max_of_lt_left (half_pos hc50_pos)
  have ha_lt : a < c50 := max_lt (half_lt_self hc50_pos) (by linarith)
  have hb_gt : c50 < b := by dsimp [b]; linarith
  have hanti := strictAntiOn_integral_exp_neg hX h0
  have hLa_gt : (1 / 2 : ℝ) < ∫ x, Real.exp (-a * x) ∂μX :=
    hc50_eq ▸ hanti (Set.mem_Ici.mpr ha_pos.le) (Set.mem_Ici.mpr hc50_pos.le) ha_lt
  have hLb_lt : ∫ x, Real.exp (-b * x) ∂μX < 1 / 2 :=
    hc50_eq ▸ hanti (Set.mem_Ici.mpr hc50_pos.le) (Set.mem_Ici.mpr (hc50_pos.trans hb_gt).le) hb_gt
  have ha_ev := (tendsto_integral_one_sub_mul_rpow_div hX ha_pos).eventually (lt_mem_nhds hLa_gt)
  have hb_ev :=
    (tendsto_integral_one_sub_mul_rpow_div hX (hc50_pos.trans hb_gt)).eventually
      (gt_mem_nhds hLb_lt)
  filter_upwards [Ioo_mem_nhdsGT one_pos, ha_ev, hb_ev] with ε hε hIa hIb
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have hspec := betweenHostScaledMedianDose_spec hX h0 hε0 hε1
  have hPa : betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) (a / ε) < 1 / 2 := by
    rw [betweenHostInfectionProbReal_map_mul_eq hX hε0.le hε1.le (div_nonneg ha_pos.le hε0.le)]
    linarith
  have hPb : (1 / 2 : ℝ) < betweenHostInfectionProbReal (μX.map (fun x ↦ ε * x)) (b / ε) := by
    rw [betweenHostInfectionProbReal_map_mul_eq hX hε0.le hε1.le
      (div_nonneg (hc50_pos.trans hb_gt).le hε0.le)]
    linarith
  have hmono := strictMonoOn_betweenHostInfectionProbReal_map_mul hX h0 hε0 hε1
  have ha_lt_dose : a / ε < betweenHostScaledMedianDose μX ε := by
    by_contra hle
    have hlt := hmono (Set.mem_Ici.mpr hspec.1.le) (Set.mem_Ici.mpr (div_nonneg ha_pos.le hε0.le))
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt'
    · rw [← heq, hspec.2.1] at hPa; norm_num at hPa
    · linarith [hlt hgt', hspec.2.1]
  have hdose_lt_b : betweenHostScaledMedianDose μX ε < b / ε := by
    by_contra hle
    have hlt := hmono (Set.mem_Ici.mpr (div_nonneg (hc50_pos.trans hb_gt).le hε0.le))
      (Set.mem_Ici.mpr hspec.1.le)
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt'
    · rw [heq, hspec.2.1] at hPb; norm_num at hPb
    · linarith [hlt hgt', hspec.2.1]
  have ha_mul : a < ε * betweenHostScaledMedianDose μX ε := (div_lt_iff₀' hε0).mp ha_lt_dose
  have hb_mul : ε * betweenHostScaledMedianDose μX ε < b := (lt_div_iff₀' hε0).mp hdose_lt_b
  have hc50_sub : c50 - δ / 2 ≤ a := le_max_right _ _
  dsimp [b] at hb_mul
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic normalized exact median-dose slope: for any probability measure `μX` on `[0, 1]`
with `μX.real {0} < 1 / 2`, `(1 / ε) * betweenHostScaledMedianSlope μX ε → laplaceMedianSlope μX`
as `ε → 0⁺`. -/
theorem tendsto_betweenHostScaledMedianSlope_div_eps
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : μX.real {0} < 1 / 2) :
    Tendsto (fun ε : ℝ ↦ (1 / ε) * betweenHostScaledMedianSlope μX ε)
      (𝓝[>] 0) (𝓝 (laplaceMedianSlope μX)) := by
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / ε) * betweenHostScaledMedianSlope μX ε =
        ∫ x, (-Real.log (1 - ε * x) / ε) *
          (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε) ∂μX := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [betweenHostScaledMedianSlope, ← integral_const_mul]
    congr 1; funext x; ring
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hdose := tendsto_eps_mul_betweenHostScaledMedianDose hX h0
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := μX) (l := 𝓝[>] (0 : ℝ))
    (F := fun ε x ↦ (-Real.log (1 - ε * x) / ε) * (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε))
    (f := fun x ↦ x * Real.exp (-laplaceMedianScale μX * x))
    (bound := fun _ ↦ (2 : ℝ)) ?_ ?_ (integrable_const 2) ?_
  · filter_upwards with ε
    have hm1 : Measurable (fun x : ℝ ↦ -Real.log (1 - ε * x) / ε) :=
      (measurable_const.sub (measurable_const.mul measurable_id)).log.neg.div_const ε
    have hm2 : Measurable (fun x : ℝ ↦ (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε)) :=
      (measurable_const.sub (measurable_const.mul measurable_id)).pow_const _
    exact (hm1.mul hm2).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hspec := betweenHostScaledMedianDose_spec hX h0 hε0 (hε.2.trans (by norm_num))
    filter_upwards [hX] with x hx
    have hpos : 0 < 1 - ε * x := by nlinarith [hε.1, hε.2, hx.1, hx.2]
    have hle1 : 1 - ε * x ≤ 1 := by nlinarith [hε.1, hx.1]
    have hlog_nn : 0 ≤ -Real.log (1 - ε * x) := neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
    have hlog_le : -Real.log (1 - ε * x) ≤ 2 * (ε * x) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      have hsub : (1 - ε * x)⁻¹ - 1 = ε * x / (1 - ε * x) := by field_simp [hpos.ne']; ring
      have hden : (1 / 2 : ℝ) ≤ 1 - ε * x := by nlinarith [hε.2, hx.2]
      have hdiv_le : ε * x / (1 - ε * x) ≤ 2 * (ε * x) := by
        rw [div_le_iff₀ hpos]; nlinarith [hε.1, hx.1]
      linarith
    have hq_nn : 0 ≤ -Real.log (1 - ε * x) / ε := div_nonneg hlog_nn hε0.le
    have hq_le : -Real.log (1 - ε * x) / ε ≤ 2 := by rw [div_le_iff₀ hε0]; nlinarith [hx.2]
    have hrpow_nn : 0 ≤ (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε) :=
      Real.rpow_nonneg hpos.le _
    have hrpow_le : (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε) ≤ 1 :=
      Real.rpow_le_one hpos.le hle1 hspec.1.le
    rw [Real.norm_of_nonneg (mul_nonneg hq_nn hrpow_nn)]
    exact (mul_le_mul hq_le hrpow_le hrpow_nn (by norm_num)).trans_eq (mul_one 2)
  · filter_upwards [hX] with x hx
    have h1 : Tendsto (fun ε : ℝ ↦ -Real.log (1 - ε * x) / ε) (𝓝[>] 0) (𝓝 x) := by
      simpa [neg_div] using (tendsto_log_one_sub_mul_div x).neg
    have h2 : Tendsto (fun ε : ℝ ↦ (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε))
        (𝓝[>] 0) (𝓝 (Real.exp (-laplaceMedianScale μX * x))) := by
      have heq2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (1 - ε * x) ^ (betweenHostScaledMedianDose μX ε) =
            Real.exp ((ε * betweenHostScaledMedianDose μX ε) * (Real.log (1 - ε * x) / ε)) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        rw [Real.rpow_def_of_pos (by nlinarith [hε.1, hε.2, hx.1, hx.2])]
        congr 1; field_simp [hε.1.ne']
      refine Tendsto.congr' (EventuallyEq.symm heq2) ?_
      have harg : Tendsto
          (fun ε : ℝ ↦ (ε * betweenHostScaledMedianDose μX ε) * (Real.log (1 - ε * x) / ε))
          (𝓝[>] 0) (𝓝 (-laplaceMedianScale μX * x)) := by
        simpa [mul_neg] using hdose.mul (tendsto_log_one_sub_mul_div x)
      exact Real.continuous_exp.continuousAt.tendsto.comp harg
    exact h1.mul h2

private lemma nullSingleton_uniformMeasure {a b : ℝ} :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]

private lemma integral_sq_uniformMeasure {a b : ℝ} (hab : a < b) :
    ∫ x, x ^ 2 ∂TauCeti.Probability.uniformMeasure a b = (a ^ 2 + a * b + b ^ 2) / 3 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hmem : MemLp id 2 (TauCeti.Probability.uniformMeasure a b) := by
    rw [memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable]
    refine Integrable.of_mem_Icc (0 : ℝ) ((max |a| |b|) ^ 2) (continuous_pow 2).aemeasurable ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
    have hle : |x| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hx.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
    have hsq : x ^ 2 ≤ (max |a| |b|) ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
    exact ⟨sq_nonneg x, by simpa using hsq⟩
  have hvar := TauCeti.Probability.variance_id_uniformMeasure hab
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [TauCeti.Probability.integral_id_uniformMeasure hab] at hvar
  linarith

/-- Explicit continuous counterexample refuting the literal exact-`\hat{P}` claim of Corollary
`cor:n50_general`: both `μX₁ = Unif(0, 1 / 5)` and `μX₂ = (149 / 150) * Unif(93/1000, 95/1000) +
(1 / 150) * Unif(993/1000, 995/1000)` are atomless continuous probability distributions on `(0, 1)`
with identical mean `1 / 10` and strictly ordered variances `variance id μX₁ < variance id μX₂`
(both satisfying `2 * vx * log 2 < μx ^ 2`), yet for deterministic doses and all sufficiently
small `ε > 0`, the exact median-dose slope of `\hat{P}` is strictly larger for `μX₂` than for
`μX₁`. -/
theorem exactMedianSlope_varInfectivity_counterexample :
    let μX₁ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (1 / 5)
    let μX₂ : Measure ℝ :=
      (149 / 150 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (93 / 1000) (95 / 1000) +
        (1 / 150 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (993 / 1000) (995 / 1000)
    IsProbabilityMeasure μX₁ ∧ IsProbabilityMeasure μX₂ ∧
    NullSingletonClass μX₁ ∧ NullSingletonClass μX₂ ∧
    (∀ᵐ x ∂μX₁, x ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ᵐ x ∂μX₂, x ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∫ x, x ∂μX₁ = 1 / 10 ∧
    ∫ x, x ∂μX₂ = 1 / 10 ∧
    variance id μX₁ < variance id μX₂ ∧
    2 * variance id μX₂ * Real.log 2 < (1 / 10 : ℝ) ^ 2 ∧
    laplaceMedianSlope μX₁ < laplaceMedianSlope μX₂ ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      betweenHostScaledMedianSlope μX₁ ε < betweenHostScaledMedianSlope μX₂ ε := by
  intro μX₁ μX₂
  let ν₂a : Measure ℝ := TauCeti.Probability.uniformMeasure (93 / 1000) (95 / 1000)
  let ν₂b : Measure ℝ := TauCeti.Probability.uniformMeasure (993 / 1000) (995 / 1000)
  have hprob1 : IsProbabilityMeasure μX₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprob2a : IsProbabilityMeasure ν₂a :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprob2b : IsProbabilityMeasure ν₂b :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprob2 : IsProbabilityMeasure μX₂ := by
    refine ⟨?_⟩
    rw [show μX₂ = (149 / 150 : ℝ≥0∞) • ν₂a + (1 / 150 : ℝ≥0∞) • ν₂b from rfl,
      add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.add_div,
      show (149 + 1 : ℝ≥0∞) = 150 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]
  have hno1 : NullSingletonClass μX₁ := nullSingleton_uniformMeasure
  have hno2 : NullSingletonClass μX₂ := by
    refine ⟨fun x ↦ ?_⟩
    rw [show μX₂ = (149 / 150 : ℝ≥0∞) • ν₂a + (1 / 150 : ℝ≥0∞) • ν₂b from rfl,
      add_apply, smul_apply, smul_apply, nullSingleton_uniformMeasure.measure_singleton x,
      nullSingleton_uniformMeasure.measure_singleton x, smul_zero, smul_zero, add_zero]
  have hae1 : ∀ᵐ x ∂μX₁, x ∈ Set.Ioo (0 : ℝ) 1 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hae2a : ∀ᵐ x ∂ν₂a, x ∈ Set.Ioc (93 / 1000 : ℝ) (95 / 1000) :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hae2b : ∀ᵐ x ∂ν₂b, x ∈ Set.Ioc (993 / 1000 : ℝ) (995 / 1000) :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hae2 : ∀ᵐ x ∂μX₂, x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff, show μX₂ = (149 / 150 : ℝ≥0∞) • ν₂a + (1 / 150 : ℝ≥0∞) • ν₂b from rfl,
      add_apply, smul_apply, smul_apply]
    have ha' : ν₂a {x | x ∉ Set.Ioo (0 : ℝ) 1} = 0 :=
      ae_iff.mp (hae2a.mono fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hb' : ν₂b {x | x ∉ Set.Ioo (0 : ℝ) 1} = 0 :=
      ae_iff.mp (hae2b.mono fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [ha', hb', smul_zero, smul_zero, add_zero]
  have hmean1 : ∫ x, x ∂μX₁ = 1 / 10 :=
    (TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 1 / 5)).trans
      (by norm_num)
  have h_int_comb : ∀ {f : ℝ → ℝ}, Continuous f →
      ∫ x, f x ∂μX₂ = (149 / 150 : ℝ) * ∫ x, f x ∂ν₂a + (1 / 150 : ℝ) * ∫ x, f x ∂ν₂b := by
    intro f hf
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    have hfa : Integrable f ν₂a := Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
      (hae2a.mono fun x hx ↦ hC x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hfb : Integrable f ν₂b := Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
      (hae2b.mono fun x hx ↦ hC x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [show μX₂ = (149 / 150 : ℝ≥0∞) • ν₂a + (1 / 150 : ℝ≥0∞) • ν₂b from rfl,
      integral_add_measure (hfa.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num)))
        (hfb.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))),
      integral_smul_measure, integral_smul_measure]
    have ht1 : (149 / 150 : ℝ≥0∞).toReal = 149 / 150 := by norm_num
    have ht2 : (1 / 150 : ℝ≥0∞).toReal = 1 / 150 := by norm_num
    rw [ht1, ht2, smul_eq_mul, smul_eq_mul]
  have hmean2 : ∫ x, x ∂μX₂ = 1 / 10 := by
    have hcomb_id := h_int_comb continuous_id
    simp only [id_eq] at hcomb_id
    rw [hcomb_id,
      TauCeti.Probability.integral_id_uniformMeasure
        (by norm_num : (93 / 1000 : ℝ) < 95 / 1000),
      TauCeti.Probability.integral_id_uniformMeasure
        (by norm_num : (993 / 1000 : ℝ) < 995 / 1000)]
    norm_num
  have hvar1 : variance id μX₁ = 1 / 300 :=
    (TauCeti.Probability.variance_id_uniformMeasure (by norm_num : (0 : ℝ) < 1 / 5)).trans
      (by norm_num)
  have hvar2_bounds : 1 / 200 < variance id μX₂ ∧ variance id μX₂ < 7 / 1000 := by
    have hmem : MemLp id 2 μX₂ := by
      rw [memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable]
      refine Integrable.of_mem_Icc 0 1 (continuous_pow 2).aemeasurable ?_
      filter_upwards [hae2] with x hx
      exact ⟨sq_nonneg x, by simpa using (by nlinarith [hx.1, hx.2] : x ^ 2 ≤ 1)⟩
    rw [variance_eq_sub hmem]
    simp only [Pi.pow_apply, id_eq]
    rw [hmean2, h_int_comb (continuous_pow 2),
      integral_sq_uniformMeasure (by norm_num : (93 / 1000 : ℝ) < 95 / 1000),
      integral_sq_uniformMeasure (by norm_num : (993 / 1000 : ℝ) < 995 / 1000)]
    norm_num
  have hvar_lt : variance id μX₁ < variance id μX₂ := by linarith [hvar1, hvar2_bounds.1]
  have hdisc_lt : 2 * variance id μX₂ * Real.log 2 < (1 / 10 : ℝ) ^ 2 := by
    have hlog_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    nlinarith [hvar2_bounds.1, hvar2_bounds.2, Real.log_pos one_lt_two]
  have hae1_Icc : ∀ᵐ x ∂μX₁, x ∈ Set.Icc (0 : ℝ) 1 := hae1.mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hae2_Icc : ∀ᵐ x ∂μX₂, x ∈ Set.Icc (0 : ℝ) 1 := hae2.mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  have h0_1 : μX₁.real {0} < 1 / 2 := by
    rw [measureReal_def, hno1.measure_singleton 0]; norm_num
  have h0_2 : μX₂.real {0} < 1 / 2 := by
    rw [measureReal_def, hno2.measure_singleton 0]; norm_num
  obtain ⟨hc1_pos, hc1_eq⟩ := laplaceMedianScale_spec hae1_Icc h0_1
  obtain ⟨hc2_pos, hc2_eq⟩ := laplaceMedianScale_spec hae2_Icc h0_2
  have hS1_lt : laplaceMedianSlope μX₁ < 3 / 80 := by
    set c₁ := laplaceMedianScale μX₁
    set u : ℝ := c₁ / 5
    have hu_pos : 0 < u := div_pos hc1_pos (by norm_num)
    have hL_eq : ∫ x, Real.exp (-c₁ * x) ∂μX₁ = (1 - Real.exp (-u)) / u := by
      have hmgf := TauCeti.Probability.mgf_id_uniformMeasure
        (by norm_num : (0 : ℝ) < 1 / 5) (neg_ne_zero.mpr hc1_pos.ne')
      simp only [ProbabilityTheory.mgf, id_eq, mul_zero, Real.exp_zero, sub_zero] at hmgf
      rw [show (fun x : ℝ ↦ Real.exp (-c₁ * x)) = fun x : ℝ ↦ Real.exp (-c₁ * x) from rfl, hmgf,
        show -c₁ * (1 / 5 : ℝ) = -u by simp [u]; ring,
        show (1 / 5 : ℝ) * -c₁ = -u by simp [u]; ring]
      field_simp [hu_pos.ne']; ring
    have hexp_u : Real.exp (-u) = 1 - u / 2 := by
      have hhalf : (1 - Real.exp (-u)) / u = 1 / 2 := hL_eq ▸ hc1_eq
      field_simp [hu_pos.ne'] at hhalf; linarith
    have hu_lt : u < 8 / 5 := by
      by_contra hle
      have hu_ge : (8 / 5 : ℝ) ≤ u := le_of_not_gt hle
      by_cases hu_big : (13 / 5 : ℝ) ≤ u
      · have := Real.exp_pos (-u); linarith
      · have hy_pos : 0 < 1 + (8 / 5 - u) := by linarith
        have hexp8_lt : Real.exp (8 : ℝ) < 5 ^ 5 := by
          have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
          rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact (pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
        have hexp5_lt : Real.exp (8 / 5 : ℝ) < 5 := by
          refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
          rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * (8 / 5) = 8 by norm_num]
          exact hexp8_lt
        have hexp_gt : (1 / 5 : ℝ) < Real.exp (-(8 / 5 : ℝ)) := by
          rw [Real.exp_neg, one_div]
          exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 5) (Real.exp_pos (8 / 5))).mpr hexp5_lt
        have hexp_eq : Real.exp (-(8 / 5 : ℝ)) * Real.exp (8 / 5 - u) = Real.exp (-u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hmul : (1 / 5 : ℝ) * (1 + (8 / 5 - u)) < Real.exp (-u) := by
          rw [← hexp_eq]
          exact (mul_lt_mul_of_pos_right hexp_gt hy_pos).trans_le
            (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (8 / 5 - u)])
              (Real.exp_pos _).le)
        linarith
    have hS_eq : laplaceMedianSlope μX₁ = (1 / 10 : ℝ) * (1 - 1 / u) := by
      rw [laplaceMedianSlope, show μX₁ = TauCeti.Probability.uniformMeasure 0 (1 / 5) from rfl,
        TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 5),
          HasDerivAt (fun s : ℝ ↦ ((-c₁ * s - 1) / c₁ ^ 2) * Real.exp (-c₁ * s))
            (t * Real.exp (-c₁ * t)) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ ↦ (-c₁ * s - 1) / c₁ ^ 2) (-c₁ / c₁ ^ 2) t := by
          simpa using (((hasDerivAt_id t).const_mul (-c₁)).sub_const 1).div_const (c₁ ^ 2)
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c₁ * s)) (-c₁ * Real.exp (-c₁ * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-c₁)).exp
        refine (hlin.mul hexp).congr_deriv ?_
        field_simp [hc1_pos.ne']; ring
      have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-c₁ * t)) volume 0 (1 / 5) :=
        (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (-c₁ * t)).intervalIntegrable 0 (1 / 5)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, smul_eq_mul]
      simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]
      rw [show -c₁ * (1 / 5 : ℝ) = -u by simp [u]; ring,
        hexp_u, show c₁ = 5 * u by simp [u]; ring]
      field_simp [hu_pos.ne']; ring
    have hinv_gt : (5 / 8 : ℝ) < 1 / u := (lt_div_iff₀ hu_pos).mpr (by linarith)
    rw [hS_eq]; linarith
  have hS2_gt : (4 / 100 : ℝ) < laplaceMedianSlope μX₂ := by
    set c₂ : ℝ := laplaceMedianScale μX₂
    let Ia : ℝ := ∫ x, Real.exp (-c₂ * x) ∂ν₂a
    let Ib : ℝ := ∫ x, Real.exp (-c₂ * x) ∂ν₂b
    have hcomb_L : (1 / 2 : ℝ) = (149 / 150 : ℝ) * Ia + (1 / 150 : ℝ) * Ib := by
      rw [← hc2_eq]; exact h_int_comb (by fun_prop)
    have hIb_nn : 0 ≤ Ib := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have hIa_le : Ia ≤ 75 / 149 := by linarith
    have hexp_a_int : Integrable (fun x : ℝ ↦ Real.exp (-c₂ * x)) ν₂a := by
      refine Integrable.of_mem_Icc 0 1 (by fun_prop) ?_
      filter_upwards [hae2a] with x hx
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [hc2_pos, hx.1])⟩
    have hexp95_le : Real.exp (-c₂ * (95 / 1000 : ℝ)) ≤ 75 / 149 := by
      have h1 : Real.exp (-c₂ * (95 / 1000 : ℝ)) ≤ Ia := by
        simpa only [Ia, integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_mono_ae (integrable_const (Real.exp (-c₂ * (95 / 1000 : ℝ)))) hexp_a_int
            (hae2a.mono fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [hc2_pos, hx.2]))
      exact h1.trans hIa_le
    have hexp_b_int : Integrable (fun x : ℝ ↦ Real.exp (-c₂ * x)) ν₂b := by
      refine Integrable.of_mem_Icc 0 1 (by fun_prop) ?_
      filter_upwards [hae2b] with x hx
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [hc2_pos, hx.1])⟩
    have hIb_le : Ib ≤ 1 / 500 := by
      have hconst_le : Real.exp (-c₂ * (19 / 20 : ℝ)) ≤ 1 / 500 := by
        rw [show Real.exp (-c₂ * (19 / 20 : ℝ)) = (Real.exp (-c₂ * (95 / 1000 : ℝ))) ^ 10 by
          rw [← Real.exp_nat_mul]; congr 1; ring]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp95_le 10).trans (by norm_num)
      simpa only [Ib, integral_const, probReal_univ, smul_eq_mul, one_mul] using
        integral_mono_ae hexp_b_int (integrable_const (1 / 500 : ℝ))
          (hae2b.mono fun x hx ↦
            (Real.exp_le_exp.mpr (by nlinarith [hc2_pos, hx.1])).trans hconst_le)
    have h149Ia_ge : (1 / 2 - 1 / 75000 : ℝ) ≤ (149 / 150 : ℝ) * Ia := by linarith
    have hSa_ge : (93 / 1000 : ℝ) * Ia ≤ ∫ x, x * Real.exp (-c₂ * x) ∂ν₂a := by
      have hx_int : Integrable (fun x : ℝ ↦ x * Real.exp (-c₂ * x)) ν₂a := by
        refine Integrable.of_mem_Icc 0 1 (by fun_prop) ?_
        filter_upwards [hae2a] with x hx
        have hexp_nn : 0 ≤ Real.exp (-c₂ * x) := (Real.exp_pos _).le
        have hexp_le1 : Real.exp (-c₂ * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hc2_pos, hx.1])
        exact ⟨mul_nonneg (by linarith [hx.1]) hexp_nn,
          by nlinarith [hx.1, hx.2, hexp_nn, hexp_le1]⟩
      rw [← integral_const_mul]
      exact integral_mono_ae (hexp_a_int.const_mul _) hx_int
        (hae2a.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx.1.le (Real.exp_pos _).le)
    have hSb_nn : 0 ≤ ∫ x, x * Real.exp (-c₂ * x) ∂ν₂b :=
      integral_nonneg_of_ae (hae2b.mono fun _ hx ↦
        mul_nonneg (by linarith [hx.1]) (Real.exp_pos _).le)
    have hcomb_S : laplaceMedianSlope μX₂ =
        (149 / 150 : ℝ) * ∫ x, x * Real.exp (-c₂ * x) ∂ν₂a +
          (1 / 150 : ℝ) * ∫ x, x * Real.exp (-c₂ * x) ∂ν₂b := h_int_comb (by fun_prop)
    nlinarith
  have hS_lt : laplaceMedianSlope μX₁ < laplaceMedianSlope μX₂ := by linarith [hS1_lt, hS2_gt]
  refine ⟨hprob1, hprob2, hno1, hno2, hae1, hae2, hmean1, hmean2, hvar_lt, hdisc_lt, hS_lt, ?_⟩
  have h1 := (tendsto_betweenHostScaledMedianSlope_div_eps hae1_Icc h0_1).eventually
    (gt_mem_nhds (by linarith : laplaceMedianSlope μX₁ <
      (laplaceMedianSlope μX₁ + laplaceMedianSlope μX₂) / 2))
  have h2 := (tendsto_betweenHostScaledMedianSlope_div_eps hae2_Icc h0_2).eventually
    (lt_mem_nhds (by linarith : (laplaceMedianSlope μX₁ + laplaceMedianSlope μX₂) / 2 <
      laplaceMedianSlope μX₂))
  filter_upwards [self_mem_nhdsWithin, h1, h2] with ε (hε0 : 0 < ε) hs1 hs2
  exact lt_of_mul_lt_mul_left (hs1.trans hs2) (one_div_nonneg.mpr hε0.le)

end Papers.arxiv_2404_00822
