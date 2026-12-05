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

public import Papers.arxiv_2404_00822.HomogeneousAndGeneralExpected

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Median Infectious Dose and Dose-Response Slope in the Small-Infectivity Cumulant Regime

This module formalizes the median effective dose `μ_50` and dose-response slope at `μ_50` for the
second-order cumulant approximation `smallInfectivityApprox` in Section 4.1 of Francisco J.
Perez-Reche, *Impact of heterogeneity on infection probability: Insights from single-hit
dose-response models* (`arXiv:2404.00822v1`), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.00822».smallInfectivityApprox_hasDerivAt_meanDose`,
  `Papers.«arxiv-2404.00822».smallInfectivityApprox_deriv_at_median`: exact mean-dose derivative of
  `smallInfectivityApprox` and evaluation `(μ_x / 2) * (1 + μ_x / 2) - (v_x / 2) * (μ_50 - 1 / 2)`
  at any median dose `μ_50` solving `smallInfectivityApprox μ_x v_x μ_50 v_n = 1 / 2`.
* `Papers.«arxiv-2404.00822».smallInfectivityMedianDiscriminant`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianDose`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianSlope`,
  `Papers.«arxiv-2404.00822».smallInfectivityApprox_medianDose_spec`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianDose_pos`: quadratic discriminant, explicit
  positive median dose `μ_50`, and median-dose slope `(1 / 2) * √Δ`.
* `Papers.«arxiv-2404.00822».tendsto_smallInfectivityMedianSlope_div_eps`,
  `Papers.«arxiv-2404.00822».limitingNormalizedMedianSlope_strictMonoOn_meanInfectivity`,
  `Papers.«arxiv-2404.00822».limitingNormalizedMedianSlope_strictAntiOn_varInfectivity`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianSlope_strictAntiOn_varInfectivity`,
  `Papers.«arxiv-2404.00822».smallInfectivityMedianSlope_witness`: rescaled `ε → 0⁺` limit
  `(1 / 2) * √(μ_x ^ 2 - 2 * v_x * log 2)`, strict monotonicity in `μ_x`, both asymptotic and
  non-asymptotic strict antitonicity in `v_x`, and concrete numerical witness.

## Source correspondence

* Section 4.1 (`\label{subsec:GeneralExpectedPinf}`), Corollary `cor:n50_general` and Eq.
  `eq:cor_n50_general` of `arXiv:2404.00822v1`.
-/

public section

noncomputable section

open Filter

open scoped Topology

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

/-- When `0 < μx`, `0 < vx`, and `0 ≤ vn`, the median dose
`smallInfectivityMedianDose μx vx vn` is strictly positive. -/
theorem smallInfectivityMedianDose_pos {μx vx vn : ℝ}
    (hμx : 0 < μx) (hvx : 0 < vx) (hvn : 0 ≤ vn) :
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
    (by norm_num : 0 < μx) (by norm_num : 0 < vx₂) (by norm_num : 0 ≤ vn)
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

end Papers.arxiv_2404_00822
