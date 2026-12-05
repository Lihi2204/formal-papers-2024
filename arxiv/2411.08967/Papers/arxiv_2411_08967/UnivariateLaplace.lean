module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham L. Giller, "An Analytic Solution for
   Asset Allocation with a Multivariate Laplace Distribution", arXiv:2411.08967 (v1),
   https://arxiv.org/abs/2411.08967. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08967.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Univariate Laplace Asset Allocation and the Prior Conjecture

Formalization of Sections 2 and 3 of Graham L. Giller, *An Analytic Solution for Asset Allocation
with a Multivariate Laplace Distribution* (`arXiv:2411.08967v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Section 2 (`section Section2`):
  - `univariateLaplacePDF_eq_of_pos`, `univariateLaplacePDF_integral_eq_one`,
    `univariateLaplacePDF_mean`, `univariateLaplacePDF_variance`, `laplaceMeasure_variance`:
    density, normalization, mean, and variance `2\sigma^2` (`\eqnlab{laplacepdf}`).
  - `univariateLaplaceOmega_integrable_iff`, `univariateLaplaceOmega_eq`,
    `univariateLaplaceOmega_eq_zero_of_one_le`, `hasDerivAt_univariateLaplaceOmega`: closed-form
    expected disutility `\omega(h)` and exact finiteness threshold (`\eqnlab{laplaceutility}`,
    `\eqnlab{laplaceomega}`).
  - `univariateLaplaceOmega_critical_points`, `abs_mul_negRoot_gt_one`,
    `univariateLaplaceHolding_mem_domain`, `strictMono_univariateLaplaceHolding`,
    `univariateLaplaceHolding_isStrictMin`, `univariateLaplaceHolding_isBigO`,
    `tendsto_univariateLaplaceHolding_atTop`, `tendsto_univariateLaplaceHolding_atBot`: critical
    points, global utility maximization (`\eqnlab{laplaceholding}`), Taylor expansion
    (`\eqnlab{laplacetaylor}`), and large-alpha limits (`\eqnlab{laplacelimit}`).
- Section 3 (`section Section3`):
  - `conjecturedOmega_eq_rationalized`, `conjecturedOmega_pos`, `conjecturedOmega_lt_one`,
    `tendsto_conjecturedOmega_nhdsNE_zero`, `strictAntiOn_conjecturedOmega_Ioi`,
    `strictMonoOn_conjecturedOmega_Iio`: properties of `\Omega(Z)` (`\eqnlab{conjecture}`,
    `\eqnlab{laplaceconj}`).
  - `univariateLaplaceHolding_eq_conjecturedOmega`, `conjecturedMultivariateHolding_dimOne`:
    rewriting the univariate solution in the conjectured form (`\eqnlab{laplaceconj}`,
    `\eqnlab{mvlconj}`).

## Source correspondence

- Section 2 (`\eqnlab{laplacepdf}`–`\eqnlab{laplacelimit}`): `section Section2`.
- Section 3 (`\eqnlab{conjecture}`–`\eqnlab{mvlconj}`): `section Section3`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2411_08967

section Section2

/-- Closed-form expression for the univariate Laplace density when `0 < \sigma`
(`\eqnlab{laplacepdf}`). -/
theorem univariateLaplacePDF_eq_of_pos {σ : ℝ} (hσ : 0 < σ) (α r : ℝ) :
    univariateLaplacePDF α σ r = (2 * σ)⁻¹ * Real.exp (-|r - α| / σ) := by
  rw [univariateLaplacePDF_def, TauCeti.Probability.laplacePDFReal_of_pos hσ]

/-- The univariate Laplace density integrates to `1` for `0 < \sigma` (`\eqnlab{laplacepdf}`). -/
theorem univariateLaplacePDF_integral_eq_one {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    ∫ r, univariateLaplacePDF α σ r = 1 := by
  simp_rw [univariateLaplacePDF_def]
  exact TauCeti.Probability.integral_laplacePDFReal hσ α

/-- The mean of the univariate Laplace distribution with location `\alpha` and scale `\sigma > 0`
equals `\alpha` (`\eqnlab{laplacepdf}`). -/
theorem univariateLaplacePDF_mean {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    ∫ r, r * univariateLaplacePDF α σ r = α := by
  have h := TauCeti.Probability.integral_id_laplaceMeasure hσ α
  rw [TauCeti.Probability.integral_laplaceMeasure_eq] at h
  simpa [univariateLaplacePDF_def, smul_eq_mul, mul_comm] using h

/-- The variance of the univariate Laplace distribution with location `\alpha` and scale
`\sigma > 0` equals `2\sigma^2` (`\eqnlab{laplacepdf}`). -/
theorem univariateLaplacePDF_variance {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    ∫ r, (r - α) ^ 2 * univariateLaplacePDF α σ r = 2 * σ ^ 2 := by
  have h := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hσ α 2
  rw [TauCeti.Probability.integral_laplaceMeasure_eq] at h
  simp only [sq_abs, Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul] at h
  simpa [univariateLaplacePDF_def, mul_comm] using h

/-- The variance of `TauCeti.Probability.laplaceMeasure \alpha \sigma` equals `2\sigma^2` for
`0 < \sigma`. -/
theorem laplaceMeasure_variance {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    ProbabilityTheory.variance id (TauCeti.Probability.laplaceMeasure α σ) = 2 * σ ^ 2 :=
  TauCeti.Probability.variance_id_laplaceMeasure hσ α

private lemma neg_mul_mem_Ioo_iff {σ : ℝ} (hσ : 0 < σ) (lam h : ℝ) :
    -lam * h ∈ Ioo (-σ⁻¹) σ⁻¹ ↔ |lam * h * σ| < 1 := by
  rw [mem_Ioo, neg_mul, neg_lt_neg_iff, neg_lt, and_comm, ← abs_lt, ← one_div, lt_div_iff₀ hσ]
  conv_lhs => rw [← abs_of_pos hσ, ← abs_mul]

/-- Exact integrability threshold `|\lambda h \sigma| < 1` for the expected negative exponential
disutility `\omega(h)` (`\eqnlab{laplaceomega}`). -/
theorem univariateLaplaceOmega_integrable_iff {σ : ℝ} (hσ : 0 < σ) (lam α h : ℝ) :
    Integrable (fun r ↦ Real.exp (-lam * h * r) * univariateLaplacePDF α σ r) ↔
      |lam * h * σ| < 1 := by
  have h1 := TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff hσ α (-lam * h)
  rw [TauCeti.Probability.integrable_laplaceMeasure_iff, neg_mul_mem_Ioo_iff hσ] at h1
  simpa only [univariateLaplacePDF_def, smul_eq_mul, mul_comm] using h1

/-- Closed-form expected negative exponential disutility `\omega(h)` on `|\lambda h \sigma| < 1`
(`\eqnlab{laplaceutility}`, `\eqnlab{laplaceomega}`). -/
theorem univariateLaplaceOmega_eq {σ : ℝ} (hσ : 0 < σ) (lam α h : ℝ) (hh : |lam * h * σ| < 1) :
    univariateLaplaceOmega lam α σ h =
      Real.exp (-lam * h * α) / (1 - lam ^ 2 * h ^ 2 * σ ^ 2) := by
  have hmem : -lam * h ∈ Ioo (-σ⁻¹) σ⁻¹ := (neg_mul_mem_Ioo_iff hσ lam h).mpr hh
  have hmgf := TauCeti.Probability.mgf_id_laplaceMeasure α hmem
  rw [mgf, TauCeti.Probability.integral_laplaceMeasure_eq] at hmgf
  simp only [id_eq, smul_eq_mul] at hmgf
  rw [univariateLaplaceOmega_def]
  have heq : ∫ r, Real.exp (-lam * h * r) * univariateLaplacePDF α σ r =
      ∫ y, TauCeti.Probability.laplacePDFReal α σ y * Real.exp (-lam * h * y) := by
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    simp only [univariateLaplacePDF_def, mul_comm]
  rw [heq, hmgf]
  ring_nf

/-- Outside the integrability domain (`1 \le |\lambda h \sigma|`), the Bochner integral defining
`\omega(h)` evaluates to `0` (`\eqnlab{laplaceomega}`). -/
theorem univariateLaplaceOmega_eq_zero_of_one_le {σ : ℝ} (hσ : 0 < σ) (lam α h : ℝ)
    (hh : 1 ≤ |lam * h * σ|) : univariateLaplaceOmega lam α σ h = 0 := by
  rw [univariateLaplaceOmega_def]
  exact integral_undef
    ((not_iff_not.mpr (univariateLaplaceOmega_integrable_iff hσ lam α h)).mpr (not_lt.mpr hh))

private lemma hasDerivAt_omegaExpr {σ : ℝ} (lam α h : ℝ)
    (hden_ne : 1 - lam ^ 2 * h ^ 2 * σ ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ Real.exp (-lam * x * α) / (1 - lam ^ 2 * x ^ 2 * σ ^ 2))
      (lam * Real.exp (-lam * h * α) *
          (α * lam ^ 2 * σ ^ 2 * h ^ 2 + 2 * σ ^ 2 * lam * h - α) /
        (1 - lam ^ 2 * h ^ 2 * σ ^ 2) ^ 2) h := by
  have hnum : HasDerivAt (fun x ↦ Real.exp (-lam * x * α))
      ((-lam * α) * Real.exp (-lam * h * α)) h := by
    have harg : HasDerivAt (fun x ↦ -lam * x * α) (-lam * 1 * α) h :=
      ((hasDerivAt_id h).const_mul (-lam)).mul_const α
    simpa [mul_comm, mul_assoc, mul_left_comm] using harg.exp
  have hden : HasDerivAt (fun x ↦ 1 - lam ^ 2 * x ^ 2 * σ ^ 2)
      (-(lam ^ 2 * (2 * h) * σ ^ 2)) h := by
    have harg : HasDerivAt (fun x ↦ lam ^ 2 * x ^ 2 * σ ^ 2) (lam ^ 2 * (2 * h) * σ ^ 2) h := by
      simpa using (((hasDerivAt_pow 2 h).const_mul (lam ^ 2)).mul_const (σ ^ 2))
    exact harg.const_sub 1
  refine (hnum.div hden hden_ne).congr_deriv ?_
  field_simp [hden_ne]
  ring

/-- Derivative of `\omega(h)` inside `|\lambda h \sigma| < 1` (`\eqnlab{laplaceomega}`). -/
theorem hasDerivAt_univariateLaplaceOmega {σ : ℝ} (hσ : 0 < σ) (lam α h : ℝ)
    (hh : |lam * h * σ| < 1) :
    HasDerivAt (univariateLaplaceOmega lam α σ)
      (lam * Real.exp (-lam * h * α) *
          (α * lam ^ 2 * σ ^ 2 * h ^ 2 + 2 * σ ^ 2 * lam * h - α) /
        (1 - lam ^ 2 * h ^ 2 * σ ^ 2) ^ 2) h := by
  have hsq_lt : (lam * h * σ) ^ 2 < 1 := by nlinarith [abs_lt.mp hh]
  have hden_ne : 1 - lam ^ 2 * h ^ 2 * σ ^ 2 ≠ 0 := by
    nlinarith [show (lam * h * σ) ^ 2 = lam ^ 2 * h ^ 2 * σ ^ 2 by ring]
  have hd := hasDerivAt_omegaExpr lam α h hden_ne
  have hopen : IsOpen {x : ℝ | |lam * x * σ| < 1} :=
    isOpen_lt (Continuous.abs (by fun_prop)) continuous_const
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hh] with x hx
  exact univariateLaplaceOmega_eq hσ lam α x hx

/-- Totalized value of `univariateLaplaceHolding` at `\alpha = 0`. -/
@[simp]
theorem univariateLaplaceHolding_zero (lam σ : ℝ) :
    univariateLaplaceHolding lam 0 σ = 0 := by
  rw [univariateLaplaceHolding_def]
  simp

/-- Rationalized form of `univariateLaplaceHolding` (valid for all `\alpha`, including `\alpha = 0`)
(`\eqnlab{laplaceholding}`). -/
theorem univariateLaplaceHolding_eq_rationalized (lam α σ : ℝ) (hσ : σ ≠ 0) :
    univariateLaplaceHolding lam α σ =
      α / (lam * σ ^ 2 * (Real.sqrt (1 + α ^ 2 / σ ^ 2) + 1)) := by
  rw [univariateLaplaceHolding_def]
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  have hpos : 0 < Real.sqrt (1 + α ^ 2 / σ ^ 2) + 1 := by positivity
  have hsq : Real.sqrt (1 + α ^ 2 / σ ^ 2) ^ 2 = 1 + α ^ 2 / σ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdiff : (Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) * (Real.sqrt (1 + α ^ 2 / σ ^ 2) + 1) =
      α ^ 2 / σ ^ 2 := by
    nlinarith [hsq]
  have hsub : Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1 =
      (α ^ 2 / σ ^ 2) / (Real.sqrt (1 + α ^ 2 / σ ^ 2) + 1) :=
    eq_div_of_mul_eq hpos.ne' hdiff
  rw [hsub]
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  field_simp [hα, hσ, hlam, hpos.ne']

/-- The optimal holding `univariateLaplaceHolding \lambda \alpha \sigma` always lies strictly
inside the integrability domain `|\lambda h \sigma| < 1` (`\eqnlab{laplaceomega}`,
`\eqnlab{laplaceholding}`). -/
theorem univariateLaplaceHolding_mem_domain {σ : ℝ} (hσ : 0 < σ) (lam α : ℝ) :
    |lam * univariateLaplaceHolding lam α σ * σ| < 1 := by
  rw [univariateLaplaceHolding_eq_rationalized lam α σ hσ.ne']
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  have hpos : 0 < Real.sqrt (1 + α ^ 2 / σ ^ 2) + 1 := by positivity
  have hmul : lam * (α / (lam * σ ^ 2 * (Real.sqrt (1 + α ^ 2 / σ ^ 2) + 1))) * σ =
      (α / σ) / (Real.sqrt (1 + α ^ 2 / σ ^ 2) + 1) := by
    field_simp [hlam, hσ.ne', hpos.ne']
  rw [hmul, abs_div, abs_of_pos hpos, div_lt_one hpos]
  have hle : |α / σ| ≤ Real.sqrt (1 + α ^ 2 / σ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, div_pow]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Classification of the two algebraic critical roots of `d\omega / dh = 0` for `\alpha \ne 0`
(`\eqnlab{laplaceholding}`). -/
theorem univariateLaplaceOmega_critical_points {lam α σ h : ℝ} (hlam : lam ≠ 0) (hα : α ≠ 0)
    (hσ : 0 < σ) :
    α * lam ^ 2 * σ ^ 2 * h ^ 2 + 2 * σ ^ 2 * lam * h - α = 0 ↔
      h = univariateLaplaceHolding lam α σ ∨
        h = (-Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / (lam * α) := by
  rw [univariateLaplaceHolding_def]
  let s := Real.sqrt (1 + α ^ 2 / σ ^ 2)
  have hsq_s : s ^ 2 = 1 + α ^ 2 / σ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : (α * σ * lam * h + σ) ^ 2 - (σ * s) ^ 2 =
      α * (α * lam ^ 2 * σ ^ 2 * h ^ 2 + 2 * σ ^ 2 * lam * h - α) := by
    rw [mul_pow, hsq_s]
    field_simp [hσ.ne']
    ring
  have hcoeff : α * σ * lam ≠ 0 := mul_ne_zero (mul_ne_zero hα hσ.ne') hlam
  constructor
  · intro heq
    rw [heq, mul_zero, sub_eq_zero] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      have h1 : h * (α * σ * lam) = σ * (s - 1) := by linarith
      calc
        h = (σ * (s - 1)) / (α * σ * lam) := eq_div_of_mul_eq hcoeff h1
        _ = (s - 1) / (lam * α) := by field_simp [hlam, hα, hσ.ne']
    · right
      have h1 : h * (α * σ * lam) = σ * (-s - 1) := by linarith
      calc
        h = (σ * (-s - 1)) / (α * σ * lam) := eq_div_of_mul_eq hcoeff h1
        _ = (-s - 1) / (lam * α) := by field_simp [hlam, hα, hσ.ne']
  · rintro (rfl | rfl)
    · have hpos : α * σ * lam * ((s - 1) / (lam * α)) + σ = σ * s := by
        field_simp [hlam, hα]
        ring
      have hsq_eq : (α * σ * lam * ((s - 1) / (lam * α)) + σ) ^ 2 - (σ * s) ^ 2 = 0 := by
        rw [hpos, sub_self]
      rw [hsq] at hsq_eq
      exact (mul_eq_zero.mp hsq_eq).resolve_left hα
    · have hneg : α * σ * lam * ((-s - 1) / (lam * α)) + σ = -(σ * s) := by
        field_simp [hlam, hα]
        ring
      have hsq_eq : (α * σ * lam * ((-s - 1) / (lam * α)) + σ) ^ 2 - (σ * s) ^ 2 = 0 := by
        rw [hneg, neg_sq, sub_self]
      rw [hsq] at hsq_eq
      exact (mul_eq_zero.mp hsq_eq).resolve_left hα

/-- The negative-branch critical root lies strictly outside the integrability domain
`|\lambda h \sigma| < 1` (`\eqnlab{laplaceomega}`, `\eqnlab{laplaceholding}`). -/
theorem abs_mul_negRoot_gt_one {lam α σ : ℝ} (hlam : lam ≠ 0) (hα : α ≠ 0) (hσ : 0 < σ) :
    1 < |lam * ((-Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / (lam * α)) * σ| := by
  have hmul : lam * ((-Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / (lam * α)) * σ =
      -(Real.sqrt (1 + α ^ 2 / σ ^ 2) + 1) / (α / σ) := by
    field_simp [hlam, hα, hσ.ne']
    ring
  rw [hmul, abs_div, abs_neg, abs_of_pos (by positivity)]
  have hden_pos : 0 < |α / σ| := abs_pos.mpr (div_ne_zero hα hσ.ne')
  rw [one_lt_div hden_pos]
  have hle : |α / σ| ≤ Real.sqrt (1 + α ^ 2 / σ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, div_pow]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- For `0 < \lambda`, `0 < \sigma`, and `0 < \alpha`, the optimal holding is strictly positive. -/
theorem univariateLaplaceHolding_pos_of_pos {lam α σ : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hσ : 0 < σ) : 0 < univariateLaplaceHolding lam α σ := by
  rw [univariateLaplaceHolding_eq_rationalized lam α σ hσ.ne']
  positivity

/-- For `0 < \lambda`, `0 < \sigma`, and `\alpha < 0`, the optimal holding is strictly negative. -/
theorem univariateLaplaceHolding_neg_of_neg {lam α σ : ℝ} (hlam : 0 < lam) (hα : α < 0)
    (hσ : 0 < σ) : univariateLaplaceHolding lam α σ < 0 := by
  rw [univariateLaplaceHolding_eq_rationalized lam α σ hσ.ne']
  exact div_neg_of_neg_of_pos hα (by positivity)

/-- For `0 < \lambda` and `0 < \sigma`, `univariateLaplaceHolding \lambda \cdot \sigma` is
strictly increasing in `\alpha` on all of `\mathbb{R}`. -/
theorem strictMono_univariateLaplaceHolding {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    StrictMono (fun α ↦ univariateLaplaceHolding lam α σ) := by
  let g : ℝ → ℝ := fun u ↦ u / (Real.sqrt (1 + u ^ 2) + 1)
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g ((Real.sqrt (1 + u ^ 2) * (Real.sqrt (1 + u ^ 2) + 1))⁻¹) u := by
    intro u
    have hpos_sq : 0 < 1 + u ^ 2 := by positivity
    have hsqrt_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_sq).ne'
    have hden_pos : 0 < Real.sqrt (1 + u ^ 2) + 1 := by positivity
    have hden_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2) + 1)
        ((2 * u) / (2 * Real.sqrt (1 + u ^ 2))) u := by
      have harg : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).const_add 1
      exact (HasDerivAt.sqrt harg hpos_sq.ne').add_const 1
    refine ((hasDerivAt_id u).div hden_deriv hden_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos_sq.le
    simp only [id_eq]
    field_simp [hsqrt_ne, hden_pos.ne']
    nlinarith [hsq]
  have hg_mono : StrictMono g :=
    strictMono_of_hasDerivAt_pos hg_deriv fun u ↦ by positivity
  intro α₁ α₂ hlt
  dsimp only
  rw [univariateLaplaceHolding_eq_rationalized lam α₁ σ hσ.ne',
    univariateLaplaceHolding_eq_rationalized lam α₂ σ hσ.ne']
  have h1 : α₁ / (lam * σ ^ 2 * (Real.sqrt (1 + α₁ ^ 2 / σ ^ 2) + 1)) =
      (lam * σ)⁻¹ * g (α₁ / σ) := by
    dsimp [g]
    rw [div_pow]
    field_simp [hlam.ne', hσ.ne']
  have h2 : α₂ / (lam * σ ^ 2 * (Real.sqrt (1 + α₂ ^ 2 / σ ^ 2) + 1)) =
      (lam * σ)⁻¹ * g (α₂ / σ) := by
    dsimp [g]
    rw [div_pow]
    field_simp [hlam.ne', hσ.ne']
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left (hg_mono (div_lt_div_of_pos_right hlt hσ)) (by positivity)

private lemma sqrt_one_add_sq_div_eq_pos {α σ : ℝ} (hα : 0 < α) (hσ : σ ≠ 0) :
    Real.sqrt (1 + α ^ 2 / σ ^ 2) = α * Real.sqrt ((σ⁻¹) ^ 2 + (α⁻¹) ^ 2) := by
  calc
    Real.sqrt (1 + α ^ 2 / σ ^ 2)
        = Real.sqrt (α ^ 2 * ((σ⁻¹) ^ 2 + (α⁻¹) ^ 2)) := by
          congr 1
          field_simp [hα.ne', hσ]
          ring
    _ = Real.sqrt (α ^ 2) * Real.sqrt ((σ⁻¹) ^ 2 + (α⁻¹) ^ 2) :=
        Real.sqrt_mul (sq_nonneg α) _
    _ = α * Real.sqrt ((σ⁻¹) ^ 2 + (α⁻¹) ^ 2) := by rw [Real.sqrt_sq hα.le]

/-- On `(0, \infty)`, the negative-branch critical root is also strictly increasing in `\alpha`. -/
theorem strictMonoOn_negRoot_Ioi {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    StrictMonoOn (fun α ↦ (-Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / (lam * α)) (Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  have h1_pos : 0 < α₁ := mem_Ioi.mp hα₁
  have h2_pos : 0 < α₂ := mem_Ioi.mp hα₂
  have hinv : α₂⁻¹ < α₁⁻¹ := inv_strictAnti₀ h1_pos hlt
  have hsq : (α₂⁻¹) ^ 2 < (α₁⁻¹) ^ 2 := by nlinarith [inv_pos.mpr h2_pos]
  have hsqrt : Real.sqrt ((σ⁻¹) ^ 2 + (α₂⁻¹) ^ 2) < Real.sqrt ((σ⁻¹) ^ 2 + (α₁⁻¹) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have heq1 : (-Real.sqrt (1 + α₁ ^ 2 / σ ^ 2) - 1) / (lam * α₁) =
      -(Real.sqrt ((σ⁻¹) ^ 2 + (α₁⁻¹) ^ 2) + α₁⁻¹) / lam := by
    rw [sqrt_one_add_sq_div_eq_pos h1_pos hσ.ne']
    field_simp [hlam.ne', h1_pos.ne']
    ring
  have heq2 : (-Real.sqrt (1 + α₂ ^ 2 / σ ^ 2) - 1) / (lam * α₂) =
      -(Real.sqrt ((σ⁻¹) ^ 2 + (α₂⁻¹) ^ 2) + α₂⁻¹) / lam := by
    rw [sqrt_one_add_sq_div_eq_pos h2_pos hσ.ne']
    field_simp [hlam.ne', h2_pos.ne']
    ring
  rw [heq1, heq2]
  exact div_lt_div_of_pos_right (by linarith) hlam

/-- On `(-\infty, 0)`, the negative-branch critical root is strictly increasing in `\alpha`. -/
theorem strictMonoOn_negRoot_Iio {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    StrictMonoOn (fun α ↦ (-Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / (lam * α)) (Iio 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  have h1_neg : α₁ < 0 := mem_Iio.mp hα₁
  have h2_neg : α₂ < 0 := mem_Iio.mp hα₂
  have hpos1 : 0 < -α₁ := neg_pos.mpr h1_neg
  have hpos2 : 0 < -α₂ := neg_pos.mpr h2_neg
  have hinv : (-α₁)⁻¹ < (-α₂)⁻¹ := inv_strictAnti₀ hpos2 (by linarith)
  have hsq : ((-α₁)⁻¹) ^ 2 < ((-α₂)⁻¹) ^ 2 := by nlinarith [inv_pos.mpr hpos1]
  have hsqrt : Real.sqrt ((σ⁻¹) ^ 2 + ((-α₁)⁻¹) ^ 2) <
      Real.sqrt ((σ⁻¹) ^ 2 + ((-α₂)⁻¹) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have heq1 : (-Real.sqrt (1 + α₁ ^ 2 / σ ^ 2) - 1) / (lam * α₁) =
      (Real.sqrt ((σ⁻¹) ^ 2 + ((-α₁)⁻¹) ^ 2) + (-α₁)⁻¹) / lam := by
    rw [← neg_sq α₁, sqrt_one_add_sq_div_eq_pos hpos1 hσ.ne']
    field_simp [hlam.ne', h1_neg.ne]
    ring
  have heq2 : (-Real.sqrt (1 + α₂ ^ 2 / σ ^ 2) - 1) / (lam * α₂) =
      (Real.sqrt ((σ⁻¹) ^ 2 + ((-α₂)⁻¹) ^ 2) + (-α₂)⁻¹) / lam := by
    rw [← neg_sq α₂, sqrt_one_add_sq_div_eq_pos hpos2 hσ.ne']
    field_simp [hlam.ne', h2_neg.ne]
    ring
  rw [heq1, heq2]
  exact div_lt_div_of_pos_right (by linarith) hlam

/-- Inside the integrability domain `|\lambda h \sigma| < 1`, `univariateLaplaceHolding` is the
unique critical point of `univariateLaplaceOmega` (`\eqnlab{laplaceholding}`). -/
theorem deriv_univariateLaplaceOmega_eq_zero_iff {lam α σ h : ℝ} (hlam : lam ≠ 0) (hσ : 0 < σ)
    (hh : |lam * h * σ| < 1) :
    deriv (univariateLaplaceOmega lam α σ) h = 0 ↔ h = univariateLaplaceHolding lam α σ := by
  rw [(hasDerivAt_univariateLaplaceOmega hσ lam α h hh).deriv]
  have hsq_lt : (lam * h * σ) ^ 2 < 1 := by nlinarith [abs_lt.mp hh]
  have hden_ne : (1 - lam ^ 2 * h ^ 2 * σ ^ 2) ^ 2 ≠ 0 := by
    have : 1 - lam ^ 2 * h ^ 2 * σ ^ 2 ≠ 0 := by
      nlinarith [show (lam * h * σ) ^ 2 = lam ^ 2 * h ^ 2 * σ ^ 2 by ring]
    exact pow_ne_zero 2 this
  have hexp_ne : Real.exp (-lam * h * α) ≠ 0 := (Real.exp_pos _).ne'
  rw [div_eq_zero_iff, or_iff_left hden_ne, mul_assoc, mul_eq_zero, or_iff_right hlam,
    mul_eq_zero, or_iff_right hexp_ne]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [hσ.ne', hlam]
  · constructor
    · intro hq
      rcases (univariateLaplaceOmega_critical_points hlam hα hσ).mp hq with heq | hneg
      · exact heq
      · exfalso
        have hgt := abs_mul_negRoot_gt_one hlam hα hσ
        rw [← hneg] at hgt
        linarith
    · intro heq
      exact (univariateLaplaceOmega_critical_points hlam hα hσ).mpr (Or.inl heq)

private lemma quad_factor_sign {α σ u : ℝ} (hσ : 0 < σ) (hu : u ∈ Ioo (-σ⁻¹) σ⁻¹) :
    ∃ c > 0, α * σ ^ 2 * u ^ 2 + 2 * σ ^ 2 * u - α =
      c * (u - if α = 0 then 0 else (Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / α) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨2 * σ ^ 2, by positivity, ?_⟩
    simp [mul_comm]
  let s := Real.sqrt (1 + α ^ 2 / σ ^ 2)
  let t₀ := (s - 1) / α
  let t₁ := (-s - 1) / α
  have hsq_s : s ^ 2 = 1 + α ^ 2 / σ ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : (α * u + 1 - s) * (α * u + 1 + s) =
      α * (α * u ^ 2 + 2 * u - α / σ ^ 2) := by
    have hdiff : (α * u + 1 - s) * (α * u + 1 + s) = (α * u + 1) ^ 2 - s ^ 2 := by ring
    rw [hdiff, hsq_s]
    ring
  have hfact : α * σ ^ 2 * u ^ 2 + 2 * σ ^ 2 * u - α = (α * σ ^ 2 * (u - t₁)) * (u - t₀) := by
    have ht : (α * σ ^ 2 * (u - t₁)) * (u - t₀) =
        (σ ^ 2 / α) * ((α * u + 1 - s) * (α * u + 1 + s)) := by
      dsimp [t₀, t₁]
      field_simp [hα]
      ring
    rw [ht, hprod]
    field_simp [hα, hσ.ne']
  have hc_eq : α * σ ^ 2 * (u - t₁) = σ ^ 2 * (α * u + s + 1) := by
    dsimp [t₁]
    field_simp [hα]
    ring
  have hc_pos : 0 < α * σ ^ 2 * (u - t₁) := by
    rw [hc_eq]
    have hu_abs : |u| < σ⁻¹ := abs_lt.mpr hu
    have hau_abs : |α * u| ≤ |α / σ| := by
      rw [abs_mul, abs_div, abs_of_pos hσ, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hu_abs.le (abs_nonneg α)
    have hle_s : |α / σ| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs, div_pow]
      exact Real.sqrt_le_sqrt (by linarith)
    have hneg_lt : -(s + 1) < α * u := by linarith [neg_le_abs (α * u)]
    nlinarith [sq_pos_of_pos hσ]
  refine ⟨α * σ ^ 2 * (u - t₁), hc_pos, ?_⟩
  simpa [hα, t₀] using hfact

/-- On the integrability domain `|\lambda h \sigma| < 1`, `univariateLaplaceHolding \lambda \alpha
\sigma` is the strict global minimizer of `univariateLaplaceOmega \lambda \alpha \sigma`, and hence
the unique maximizer of expected negative exponential utility (`\eqnlab{laplaceutility}`,
`\eqnlab{laplaceholding}`). -/
theorem univariateLaplaceHolding_isStrictMin {lam α σ h : ℝ} (hlam : lam ≠ 0) (hσ : 0 < σ)
    (hh : |lam * h * σ| < 1) (hne : h ≠ univariateLaplaceHolding lam α σ) :
    univariateLaplaceOmega lam α σ (univariateLaplaceHolding lam α σ) <
      univariateLaplaceOmega lam α σ h := by
  let h₀ := univariateLaplaceHolding lam α σ
  have hh₀ : |lam * h₀ * σ| < 1 := univariateLaplaceHolding_mem_domain hσ lam α
  rw [univariateLaplaceOmega_eq hσ lam α h₀ hh₀, univariateLaplaceOmega_eq hσ lam α h hh]
  let ψ : ℝ → ℝ := fun u ↦ Real.exp (-u * α) / (1 - u ^ 2 * σ ^ 2)
  let ψ' : ℝ → ℝ := fun u ↦
    Real.exp (-u * α) * (α * σ ^ 2 * u ^ 2 + 2 * σ ^ 2 * u - α) / (1 - u ^ 2 * σ ^ 2) ^ 2
  let t := lam * h
  let t₀ := lam * h₀
  have ht_mem : t ∈ Ioo (-σ⁻¹) σ⁻¹ := by
    have hm := (neg_mul_mem_Ioo_iff hσ lam h).mpr hh
    rw [mem_Ioo, neg_mul] at hm
    rw [mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have ht₀_mem : t₀ ∈ Ioo (-σ⁻¹) σ⁻¹ := by
    have hm := (neg_mul_mem_Ioo_iff hσ lam h₀).mpr hh₀
    rw [mem_Ioo, neg_mul] at hm
    rw [mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have ht₀_eq : t₀ = if α = 0 then 0 else (Real.sqrt (1 + α ^ 2 / σ ^ 2) - 1) / α := by
    dsimp [t₀, h₀]
    rw [univariateLaplaceHolding_def]
    split_ifs with hα
    · simp [hα]
    · field_simp [hlam, hα]
  have hden_pos : ∀ u ∈ Ioo (-σ⁻¹) σ⁻¹, 0 < (1 - u ^ 2 * σ ^ 2) ^ 2 ∧ 1 - u ^ 2 * σ ^ 2 ≠ 0 := by
    intro u hu
    have hu_abs : |u| < σ⁻¹ := abs_lt.mpr hu
    have hmul_abs : |u * σ| < 1 := by
      rw [abs_mul, abs_of_pos hσ]
      calc
        |u| * σ < σ⁻¹ * σ := mul_lt_mul_of_pos_right hu_abs hσ
        _ = 1 := inv_mul_cancel₀ hσ.ne'
    have hsq : (u * σ) ^ 2 < 1 := by nlinarith [abs_lt.mp hmul_abs]
    have hne0 : 1 - u ^ 2 * σ ^ 2 ≠ 0 := by
      nlinarith [show (u * σ) ^ 2 = u ^ 2 * σ ^ 2 by ring]
    exact ⟨sq_pos_of_ne_zero hne0, hne0⟩
  have hψ_deriv : ∀ u ∈ Ioo (-σ⁻¹) σ⁻¹, HasDerivAt ψ (ψ' u) u := fun u hu ↦ by
    have hne0 : 1 - 1 ^ 2 * u ^ 2 * σ ^ 2 ≠ 0 := by simpa using (hden_pos u hu).2
    simpa [ψ, ψ'] using hasDerivAt_omegaExpr 1 α u hne0
  have hψ_cont : ContinuousOn ψ (Ioo (-σ⁻¹) σ⁻¹) := fun u hu ↦
    (hψ_deriv u hu).continuousAt.continuousWithinAt
  have ht_ne : t ≠ t₀ := fun heq ↦ hne (mul_left_cancel₀ hlam heq)
  have hLHS : Real.exp (-lam * h₀ * α) / (1 - lam ^ 2 * h₀ ^ 2 * σ ^ 2) = ψ t₀ := by
    dsimp [ψ, t₀]
    ring_nf
  have hRHS : Real.exp (-lam * h * α) / (1 - lam ^ 2 * h ^ 2 * σ ^ 2) = ψ t := by
    dsimp [ψ, t]
    ring_nf
  rw [hLHS, hRHS]
  rcases lt_or_gt_of_ne ht_ne with hlt | hgt
  · have hsub : Icc t t₀ ⊆ Ioo (-σ⁻¹) σ⁻¹ := Icc_subset_Ioo ht_mem.1 ht₀_mem.2
    have hanti : StrictAntiOn ψ (Icc t t₀) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := ψ') (convex_Icc t t₀)
        (hψ_cont.mono hsub) ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact (hψ_deriv u (hsub (Ioo_subset_Icc_self hu))).hasDerivWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_mem : u ∈ Ioo (-σ⁻¹) σ⁻¹ := hsub (Ioo_subset_Icc_self hu)
        obtain ⟨c, hc, hq⟩ := quad_factor_sign (α := α) hσ hu_mem
        have hq_neg : α * σ ^ 2 * u ^ 2 + 2 * σ ^ 2 * u - α < 0 := by
          rw [hq, ← ht₀_eq]
          exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hu.2)
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) hq_neg)
          (hden_pos u hu_mem).1
    exact hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  · have hsub : Icc t₀ t ⊆ Ioo (-σ⁻¹) σ⁻¹ := Icc_subset_Ioo ht₀_mem.1 ht_mem.2
    have hmono : StrictMonoOn ψ (Icc t₀ t) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := ψ') (convex_Icc t₀ t)
        (hψ_cont.mono hsub) ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        exact (hψ_deriv u (hsub (Ioo_subset_Icc_self hu))).hasDerivWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_mem : u ∈ Ioo (-σ⁻¹) σ⁻¹ := hsub (Ioo_subset_Icc_self hu)
        obtain ⟨c, hc, hq⟩ := quad_factor_sign (α := α) hσ hu_mem
        have hq_pos : 0 < α * σ ^ 2 * u ^ 2 + 2 * σ ^ 2 * u - α := by
          rw [hq, ← ht₀_eq]
          exact mul_pos hc (sub_pos.mpr hu.1)
        exact div_pos (mul_pos (Real.exp_pos _) hq_pos) (hden_pos u hu_mem).1
    exact hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt

/-- Small-`\alpha` Taylor asymptotic of the univariate Laplace holding function:
`h(\alpha, \sigma) = \alpha / (2\lambda\sigma^2) - \alpha^3 / (8\lambda\sigma^4) + O(\alpha^5)`
(`\eqnlab{laplacetaylor}`). -/
theorem univariateLaplaceHolding_isBigO {lam σ : ℝ} (hlam : lam ≠ 0) (hσ : σ ≠ 0) :
    (fun α ↦ univariateLaplaceHolding lam α σ -
        (α / (2 * lam * σ ^ 2) - α ^ 3 / (8 * lam * σ ^ 4))) =O[𝓝 0]
      (fun α ↦ α ^ 5) := by
  refine IsBigO.of_bound (9 / (24 * |lam| * σ ^ 6)) ?_
  have hmem : {α : ℝ | |α| ≤ |σ|} ∈ 𝓝 (0 : ℝ) :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 (abs_pos.mpr hσ)) fun α hα ↦ by
      simpa [Real.dist_eq] using hα
  filter_upwards [hmem] with α hα
  rw [univariateLaplaceHolding_eq_rationalized lam α σ hσ]
  let u := α ^ 2 / σ ^ 2
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_le : u ≤ 1 := by
    dsimp [u]
    rw [div_le_one (sq_pos_of_ne_zero hσ)]
    have h1 : |α| ^ 2 ≤ |σ| ^ 2 := by nlinarith [abs_nonneg α]
    simpa [sq_abs] using h1
  let s := Real.sqrt (1 + u)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + u := Real.sq_sqrt (by positivity)
  have hden1_pos : 0 < s + 1 := by linarith
  have hden2_pos : 0 < 4 + u + (4 - u) * s := by
    have h4u : 0 ≤ 4 - u := by linarith
    nlinarith [mul_nonneg h4u hs_nonneg]
  have hid :
      α / (lam * σ ^ 2 * (s + 1)) - (α / (2 * lam * σ ^ 2) - α ^ 3 / (8 * lam * σ ^ 4)) =
        α ^ 5 * (8 - u) / (8 * lam * σ ^ 6 * (s + 1) * (4 + u + (4 - u) * s)) := by
    have hpoly : (4 + u) ^ 2 - (4 - u) ^ 2 * s ^ 2 = 8 * u ^ 2 - u ^ 3 := by
      rw [hs_sq]
      ring
    have hprod : (4 + u - (4 - u) * s) * (4 + u + (4 - u) * s) = u ^ 2 * (8 - u) := by
      nlinarith [hpoly]
    have hquot : 4 + u - (4 - u) * s = u ^ 2 * (8 - u) / (4 + u + (4 - u) * s) :=
      eq_div_of_mul_eq hden2_pos.ne' hprod
    have hdiff : (s + 1)⁻¹ - (1 / 2 - u / 8) =
        u ^ 2 * (8 - u) / (8 * (s + 1) * (4 + u + (4 - u) * s)) := by
      calc
        (s + 1)⁻¹ - (1 / 2 - u / 8) = (4 + u - (4 - u) * s) / (8 * (s + 1)) := by
          field_simp [hden1_pos.ne']
          ring
        _ = (u ^ 2 * (8 - u) / (4 + u + (4 - u) * s)) / (8 * (s + 1)) := by rw [hquot]
        _ = u ^ 2 * (8 - u) / (8 * (s + 1) * (4 + u + (4 - u) * s)) := by
          field_simp [hden1_pos.ne', hden2_pos.ne']
    calc
      α / (lam * σ ^ 2 * (s + 1)) - (α / (2 * lam * σ ^ 2) - α ^ 3 / (8 * lam * σ ^ 4))
          = (α / (lam * σ ^ 2)) * ((s + 1)⁻¹ - (1 / 2 - u / 8)) := by
            dsimp [u]
            field_simp [hlam, hσ, hden1_pos.ne']
      _ = (α / (lam * σ ^ 2)) * (u ^ 2 * (8 - u) / (8 * (s + 1) * (4 + u + (4 - u) * s))) := by
          rw [hdiff]
      _ = α ^ 5 * (8 - u) / (8 * lam * σ ^ 6 * (s + 1) * (4 + u + (4 - u) * s)) := by
          dsimp [u]
          field_simp [hlam, hσ, hden1_pos.ne', hden2_pos.ne']
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_pow]
  have h8u : |8 - u| ≤ 9 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hden_ge : 24 * |lam| * σ ^ 6 ≤ |8 * lam * σ ^ 6 * (s + 1) * (4 + u + (4 - u) * s)| := by
    have hfac : |8 * lam * σ ^ 6 * (s + 1) * (4 + u + (4 - u) * s)| =
        8 * |lam| * σ ^ 6 * (s + 1) * (4 + u + (4 - u) * s) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ ^ 6), abs_of_pos hden1_pos,
        abs_of_pos hden2_pos]
    rw [hfac]
    have hge1 : 1 ≤ s + 1 := by linarith
    have hge3 : 3 ≤ 4 + u + (4 - u) * s := by nlinarith
    have hprod_ge : 3 ≤ (s + 1) * (4 + u + (4 - u) * s) := by nlinarith
    have hpos_coeff : 0 ≤ 8 * |lam| * σ ^ 6 := by positivity
    nlinarith
  have hden_pos : 0 < 24 * |lam| * σ ^ 6 := by positivity [abs_pos.mpr hlam, sq_pos_of_ne_zero hσ]
  calc
    |α| ^ 5 * |8 - u| / |8 * lam * σ ^ 6 * (s + 1) * (4 + u + (4 - u) * s)|
        ≤ |α| ^ 5 * 9 / (24 * |lam| * σ ^ 6) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h8u (by positivity))
            hden_pos hden_ge
    _ = 9 / (24 * |lam| * σ ^ 6) * |α| ^ 5 := by ring

/-- Large-`\alpha` limit as `\alpha \to +\infty`: `h(\alpha, \sigma) \to (\lambda \sigma)^{-1}`
(`\eqnlab{laplacelimit}`). -/
theorem tendsto_univariateLaplaceHolding_atTop (lam : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun α ↦ univariateLaplaceHolding lam α σ) atTop (𝓝 ((lam * σ)⁻¹)) := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp [univariateLaplaceHolding_def]
  have hinv : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have harg : Tendsto (fun α : ℝ ↦ (σ⁻¹) ^ 2 + (α⁻¹) ^ 2) atTop (𝓝 ((σ⁻¹) ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (hinv.pow 2)
  have hsqrt : Tendsto (fun α : ℝ ↦ Real.sqrt ((σ⁻¹) ^ 2 + (α⁻¹) ^ 2)) atTop (𝓝 σ⁻¹) := by
    have h := harg.sqrt
    simpa [Real.sqrt_sq hσ.le] using h
  have hlim : Tendsto (fun α : ℝ ↦ (Real.sqrt ((σ⁻¹) ^ 2 + (α⁻¹) ^ 2) - α⁻¹) / lam) atTop
      (𝓝 ((σ⁻¹ - 0) / lam)) :=
    (hsqrt.sub hinv).div_const lam
  have hgoal : Tendsto (fun α : ℝ ↦ (Real.sqrt ((σ⁻¹) ^ 2 + (α⁻¹) ^ 2) - α⁻¹) / lam) atTop
      (𝓝 ((lam * σ)⁻¹)) := by
    simpa [sub_zero, div_eq_mul_inv, mul_comm] using hlim
  refine hgoal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [univariateLaplaceHolding_def, sqrt_one_add_sq_div_eq_pos hα hσ.ne']
  field_simp [hlam, hα.ne']

/-- Large-`\alpha` limit as `\alpha \to -\infty`: `h(\alpha, \sigma) \to -(\lambda \sigma)^{-1}`
(`\eqnlab{laplacelimit}`). -/
theorem tendsto_univariateLaplaceHolding_atBot (lam : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun α ↦ univariateLaplaceHolding lam α σ) atBot (𝓝 (-(lam * σ)⁻¹)) := by
  have htop := (tendsto_univariateLaplaceHolding_atTop lam hσ).neg
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr' ?_
  filter_upwards with α
  simp only [Function.comp_apply, univariateLaplaceHolding_def, neg_sq, mul_neg, div_neg, neg_neg]

end Section2

section Section3

/-- Totalized value of `conjecturedOmega` at `0`. -/
@[simp]
theorem conjecturedOmega_zero : conjecturedOmega 0 = 0 := by
  rw [conjecturedOmega_def]
  simp

/-- Symmetry of `conjecturedOmega`: `\Omega(-Z) = \Omega(Z)`. -/
@[simp]
theorem conjecturedOmega_neg (Z : ℝ) : conjecturedOmega (-Z) = conjecturedOmega Z := by
  rw [conjecturedOmega_def, conjecturedOmega_def, neg_sq]

/-- Rationalized form of `conjecturedOmega` away from `0`: `\Omega(Z) = 2 / (\sqrt{1 + Z^2} + 1)`
(`\eqnlab{laplaceconj}`). -/
theorem conjecturedOmega_eq_rationalized {Z : ℝ} (hZ : Z ≠ 0) :
    conjecturedOmega Z = 2 / (Real.sqrt (1 + Z ^ 2) + 1) := by
  rw [conjecturedOmega_def]
  have hpos : 0 < Real.sqrt (1 + Z ^ 2) + 1 := by positivity
  have hsq : Real.sqrt (1 + Z ^ 2) ^ 2 = 1 + Z ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff : (Real.sqrt (1 + Z ^ 2) - 1) * (Real.sqrt (1 + Z ^ 2) + 1) = Z ^ 2 := by
    nlinarith [hsq]
  have hsub : Real.sqrt (1 + Z ^ 2) - 1 = Z ^ 2 / (Real.sqrt (1 + Z ^ 2) + 1) :=
    eq_div_of_mul_eq hpos.ne' hdiff
  rw [hsub]
  field_simp [hZ, hpos.ne']

/-- `\Omega(Z) > 0` for all `Z \ne 0` (`\eqnlab{conjecture}`, `\eqnlab{laplaceconj}`). -/
theorem conjecturedOmega_pos {Z : ℝ} (hZ : Z ≠ 0) : 0 < conjecturedOmega Z := by
  rw [conjecturedOmega_eq_rationalized hZ]
  positivity

/-- `\Omega(Z) < 1` for all `Z \ne 0` (`\eqnlab{conjecture}`, `\eqnlab{laplaceconj}`). -/
theorem conjecturedOmega_lt_one {Z : ℝ} (hZ : Z ≠ 0) : conjecturedOmega Z < 1 := by
  rw [conjecturedOmega_eq_rationalized hZ]
  have hsqrt : 1 < Real.sqrt (1 + Z ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_ne_zero hZ])
  rw [div_lt_one (by linarith)]
  linarith

/-- Near the origin, `\Omega(Z) \to 1` as `Z \to 0` (`Z \ne 0`) (`\eqnlab{conjecture}`). -/
theorem tendsto_conjecturedOmega_nhdsNE_zero :
    Tendsto conjecturedOmega (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun Z : ℝ ↦ 2 / (Real.sqrt (1 + Z ^ 2) + 1)) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
    exact ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt).add continuousAt_const
  have hlim : Tendsto (fun Z : ℝ ↦ 2 / (Real.sqrt (1 + Z ^ 2) + 1)) (𝓝[≠] 0) (𝓝 1) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    simpa [Real.sqrt_one, show (2 : ℝ) / (1 + 1) = 1 by norm_num] using h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Z hZ
  exact (conjecturedOmega_eq_rationalized hZ).symm

/-- On `(0, \infty)`, `\Omega(Z)` is strictly decreasing (`\eqnlab{conjecture}`). -/
theorem strictAntiOn_conjecturedOmega_Ioi : StrictAntiOn conjecturedOmega (Ioi 0) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have h1 : 0 < z₁ := mem_Ioi.mp hz₁
  have h2 : 0 < z₂ := mem_Ioi.mp hz₂
  rw [conjecturedOmega_eq_rationalized h1.ne', conjecturedOmega_eq_rationalized h2.ne']
  have hsq : z₁ ^ 2 < z₂ ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (1 + z₁ ^ 2) + 1 < Real.sqrt (1 + z₂ ^ 2) + 1 :=
    add_lt_add_left (Real.sqrt_lt_sqrt (by positivity) (by linarith)) 1
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) hsqrt

/-- On `(-\infty, 0)`, `\Omega(Z)` is strictly increasing (`\eqnlab{conjecture}`). -/
theorem strictMonoOn_conjecturedOmega_Iio : StrictMonoOn conjecturedOmega (Iio 0) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have h1 : 0 < -z₁ := neg_pos.mpr (mem_Iio.mp hz₁)
  have h2 : 0 < -z₂ := neg_pos.mpr (mem_Iio.mp hz₂)
  rw [← conjecturedOmega_neg z₁, ← conjecturedOmega_neg z₂]
  exact strictAntiOn_conjecturedOmega_Ioi h2 h1 (by linarith)

/-- Rewriting the univariate Laplace optimal holding in the conjectured modulation form
`h(\alpha, \sigma) = (\alpha / \sigma^2) / (2\lambda) \cdot \Omega(|\alpha / \sigma|)`
(`\eqnlab{laplaceconj}`). -/
theorem univariateLaplaceHolding_eq_conjecturedOmega (lam : ℝ) {α σ : ℝ} (hα : α ≠ 0)
    (hσ : σ ≠ 0) :
    univariateLaplaceHolding lam α σ = ((α / σ ^ 2) / (2 * lam)) * conjecturedOmega |α / σ| := by
  rw [univariateLaplaceHolding_def, conjecturedOmega_def, sq_abs, div_pow]
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  field_simp [hlam, hα, hσ]

/-- In dimension `n = 1` with `V = [[\sigma^2]]` (ignoring the factor-of-`2` variance
parameterization difference), `conjecturedMultivariateHolding` reduces to
`univariateLaplaceHolding` (`\eqnlab{laplaceconj}`, `\eqnlab{mvlconj}`). -/
theorem conjecturedMultivariateHolding_dimOne (lam σ α₀ : ℝ) (hσ : σ ≠ 0) (hα : α₀ ≠ 0) :
    conjecturedMultivariateHolding lam (Matrix.of ![![σ ^ 2]]) (WithLp.toLp 2 ![α₀]) 0 =
      univariateLaplaceHolding lam α₀ σ := by
  rw [conjecturedMultivariateHolding_def]
  dsimp only
  have hVinv : (Matrix.of ![![σ ^ 2]])⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one]
    simp [Matrix.of_apply]
  have hlin0 : (Matrix.of ![![σ ^ 2]])⁻¹.toEuclideanLin (WithLp.toLp 2 ![α₀]) 0 =
      (σ ^ 2)⁻¹ * α₀ := by
    rw [hVinv]
    simp [Matrix.toEuclideanLin]
  have hmah : mahalanobisDist (Matrix.of ![![σ ^ 2]]) (WithLp.toLp 2 ![α₀]) 0 = |α₀ / σ| := by
    rw [mahalanobisDist_apply, sub_zero, ProbabilityTheory.mahalanobisForm_def,
      PiLp.inner_apply, Fin.sum_univ_one]
    simp only [hlin0, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]
    rw [show (σ ^ 2)⁻¹ * α₀ * α₀ = (α₀ / σ) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rw [PiLp.smul_apply, smul_eq_mul, hlin0, hmah,
    univariateLaplaceHolding_eq_conjecturedOmega lam hα hσ]
  ring

end Section3

end Papers.arxiv_2411_08967

end
