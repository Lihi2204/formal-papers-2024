module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.SaddlePoint
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Partially Lifted RDT Closed-Form Gaussian Moment-Generating Integrals

Formalizes the spherical Gaussian moment-generating saddle-point optimizer and the closed-form
one- and two-dimensional Gaussian moment-generating expectations (`f_{q,2}^{(lift)}` and
`f_{q,1}^{(lift)}`) for partially lifted Random Duality Theory (RDT) from Mihailo Stojnic,
*"Deep ReLU networks -- injectivity capacity upper bounds"*, `arXiv:2412.19677v1` (Section 4.1).
Everything in this module is proved under standard Lean axioms.

## Main declarations

- `integrable_exp_mul_sq_gaussianReal`, `integrable_exp_mul_sq_div_four_gaussianReal`,
  `integral_exp_mul_sq_div_four_gaussianReal`, `sphSaddleObj`, `gammaSphHat`, `gammaSphHatPaper`,
  `gammaSphHat_quad_eq_one`, `hasDerivAt_sphSaddleObj_gammaSphHat`, `sphSaddleObj_lt_gammaSphHat`,
  `sSup_sphSaddleObj_eq`, `gammaSphHatPaper_counterexample`: spherical Gaussian MGF saddle-point
  calculus and counterexample to the printed radical formula.
- `f21Plus`, `f22Plus`, `f23Plus`, `fq2Lift`, `integrable_exp_fq2Bar_gaussianReal`,
  `integral_exp_fq2Bar_gaussianReal`, `fq2Lift_pos`, `fq2Lift_zero_eq_one`: closed-form lifted
  second-layer Gaussian MGF.
- `fq1LiftI11`, `fq1HatLiftPos`, `fq1HatLiftNeg`, `fq1Lift`, `integrable_exp_fq1Bar_snd`,
  `integral_exp_fq1Bar_of_pos`, `integral_exp_fq1Bar_of_nonpos`, `integrable_exp_fq1Bar_prod`,
  `fq1Lift_eq_add_setIntegral`, `fq1Lift_pos`, `fq1Lift_self_le_sqrt_two`: closed-form conditional
  and joint Gaussian MGFs for the lifted first-layer piecewise ReLU-quadratic optimum `fq1Bar`.
- `integrable_and_integral_prod_pi_2d`, `integrable_and_integral_prod_gaussianDual2`,
  `liftedOverflowLowerBound`, `integral_exp_liftedOverflowLowerBound_eq`, `gridGamma`,
  `exists_gridGamma_secant_le`: product-Gaussian Fubini factorization, overflow partition MGF, and
  midpoint-secant square-root grid helpers.

## Source correspondence

- `sphSaddleObj`, `gammaSphHat`, `sSup_sphSaddleObj_eq`: `(eq:plhrd6)`, `(eq:plhrd15a0)`.
- `f21Plus`, `f22Plus`, `f23Plus`, `fq2Lift`, `integral_exp_fq2Bar_gaussianReal`:
  `(eq:plnegprac19a1a1)` and `(eq:plhrd10a0)`.
- `fq1LiftI11`, `fq1HatLiftPos`, `fq1HatLiftNeg`, `fq1Lift`, `fq1Lift_eq_add_setIntegral`:
  `(eq:plhrd13)`, `(eq:plhrd14)`, and `(eq:plhrd15)`.

## Formalization Notes

- In `(eq:plhrd15a0)`, `\hat{\gamma}_{sph} = (c_3 + \sqrt{c_3 + 4}) / 4` omits the square on `c_3`
  under the radical; the true unique maximizer of `-γ_sph + (1 / (2 c₃)) log(1 - c₃ / (2 γ_sph))`
  on `(c₃ / 2, ∞)` is `gammaSphHat c₃ = (c₃ + √(c₃² + 4)) / 4` (`gammaSphHatPaper_counterexample`).
- In `(eq:plhrd15)`, `\hat{f}_{q,2}^+` in the `g_i^{(1)} ≤ 0` integral denotes the negative-branch
  first-layer conditional MGF `\hat{f}_{q,1}^+` defined in `(eq:plhrd14)` (`fq1HatLiftNeg`).
-/

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_19677

public section

/-! ### Part 1: Spherical Gaussian MGF Saddle-Point Optimizer -/

/-- Integrability of `x ↦ exp(c x²)` under `N(0, 1)` for `c < 1 / 2`. -/
theorem integrable_exp_mul_sq_gaussianReal {c : ℝ} (hc : c < 1 / 2) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
  have hmem : (1 : ℝ) ∈ ProbabilityTheory.integrableExpSet
      (fun x : ℝ ↦ c * x ^ 2) (gaussianReal 0 1) := by
    rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff]
    linarith
  simpa [ProbabilityTheory.integrableExpSet] using hmem

/-- Integrability of `h ↦ exp(c₃ h² / (4 γ_sph))` under `N(0, 1)` for `c₃ > 0` and
`γ_sph > c₃ / 2`. -/
theorem integrable_exp_mul_sq_div_four_gaussianReal {c₃ γ_sph : ℝ}
    (hc₃ : 0 < c₃) (hγ : c₃ / 2 < γ_sph) :
    Integrable (fun h : ℝ ↦ Real.exp (c₃ * h ^ 2 / (4 * γ_sph))) (gaussianReal 0 1) := by
  have hγpos : 0 < γ_sph := by linarith
  have hc : c₃ / (4 * γ_sph) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  refine (integrable_exp_mul_sq_gaussianReal hc).congr (Eventually.of_forall fun h ↦ ?_)
  ring_nf

/-- One-dimensional standard Gaussian quadratic moment-generating integral
`∫ h, exp(c₃ h² / (4 γ_sph)) ∂N(0, 1) = (1 - c₃ / (2 γ_sph))^(-1/2)` for `c₃ > 0` and
`γ_sph > c₃ / 2`. -/
theorem integral_exp_mul_sq_div_four_gaussianReal {c₃ γ_sph : ℝ}
    (hc₃ : 0 < c₃) (hγ : c₃ / 2 < γ_sph) :
    ∫ h : ℝ, Real.exp (c₃ * h ^ 2 / (4 * γ_sph)) ∂(gaussianReal 0 1) =
      (1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ)) := by
  have hγpos : 0 < γ_sph := by linarith
  have hc : c₃ / (4 * γ_sph) < 2⁻¹ := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hmgf := TauCeti.Probability.mgf_sq_gaussianReal_one 0 hc
  simp only [ProbabilityTheory.mgf, sq, zero_mul, zero_div, Real.exp_zero, mul_one] at hmgf
  have heq : (fun h : ℝ ↦ Real.exp (c₃ * h ^ 2 / (4 * γ_sph))) =
      fun h : ℝ ↦ Real.exp (c₃ / (4 * γ_sph) * (h * h)) := by
    ext h; ring_nf
  rw [heq, hmgf]
  congr 1
  · field_simp [hγpos.ne']; ring
  · ring

/-- Spherical Gaussian MGF saddle-point objective
`γ_sph ↦ -γ_sph + (1 / (2 c₃)) log(1 - c₃ / (2 γ_sph))`. -/
noncomputable def sphSaddleObj (c₃ γ_sph : ℝ) : ℝ :=
  -γ_sph + (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph))

theorem sphSaddleObj_def (c₃ γ_sph : ℝ) :
    sphSaddleObj c₃ γ_sph = -γ_sph + (1 / (2 * c₃)) * Real.log (1 - c₃ / (2 * γ_sph)) := by
  unfold sphSaddleObj; rfl

/-- Reduction of `-γ_sph - (1 / c₃) log 𝔼[exp(c₃ h² / (4 γ_sph))]` to `sphSaddleObj c₃ γ_sph`
for `c₃ > 0` and `γ_sph > c₃ / 2`. -/
theorem neg_sub_inv_mul_log_integral_exp_eq_sphSaddleObj {c₃ γ_sph : ℝ}
    (hc₃ : 0 < c₃) (hγ : c₃ / 2 < γ_sph) :
    -γ_sph - (1 / c₃) *
        Real.log (∫ h : ℝ, Real.exp (c₃ * h ^ 2 / (4 * γ_sph)) ∂(gaussianReal 0 1)) =
      sphSaddleObj c₃ γ_sph := by
  have hγpos : 0 < γ_sph := by linarith
  have hdiv : c₃ / (2 * γ_sph) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hpos : 0 < 1 - c₃ / (2 * γ_sph) := sub_pos.mpr hdiv
  rw [integral_exp_mul_sq_div_four_gaussianReal hc₃ hγ, Real.log_rpow hpos, sphSaddleObj_def]
  ring

/-- True unique global maximizer `γ̂_sph(c₃) = (c₃ + √(c₃² + 4)) / 4` of `sphSaddleObj c₃` on
`(c₃ / 2, ∞)`. -/
noncomputable def gammaSphHat (c₃ : ℝ) : ℝ :=
  (c₃ + √(c₃ ^ 2 + 4)) / 4

theorem gammaSphHat_def (c₃ : ℝ) :
    gammaSphHat c₃ = (c₃ + √(c₃ ^ 2 + 4)) / 4 := by
  unfold gammaSphHat; rfl

/-- Literal formula `(c₃ + √(c₃ + 4)) / 4` printed in `(eq:plhrd15a0)` without squaring `c₃`
under the radical. -/
noncomputable def gammaSphHatPaper (c₃ : ℝ) : ℝ :=
  (c₃ + √(c₃ + 4)) / 4

theorem gammaSphHatPaper_def (c₃ : ℝ) :
    gammaSphHatPaper c₃ = (c₃ + √(c₃ + 4)) / 4 := by
  unfold gammaSphHatPaper; rfl

/-- Domain membership `c₃ / 2 < gammaSphHat c₃` for every `c₃ : ℝ`. -/
theorem half_lt_gammaSphHat (c₃ : ℝ) : c₃ / 2 < gammaSphHat c₃ := by
  rw [gammaSphHat_def]
  have hlt : c₃ < √(c₃ ^ 2 + 4) := by
    have hle : c₃ ≤ √(c₃ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self c₃
    have hstr : √(c₃ ^ 2) < √(c₃ ^ 2 + 4) :=
      Real.sqrt_lt_sqrt (sq_nonneg c₃) (by linarith)
    linarith
  linarith

/-- Stationary quadratic identity `2 γ̂_sph (2 γ̂_sph - c₃) = 1` for `gammaSphHat c₃`. -/
theorem gammaSphHat_quad_eq_one (c₃ : ℝ) :
    2 * gammaSphHat c₃ * (2 * gammaSphHat c₃ - c₃) = 1 := by
  rw [gammaSphHat_def]
  have hpos : 0 ≤ c₃ ^ 2 + 4 := by positivity
  calc 2 * ((c₃ + √(c₃ ^ 2 + 4)) / 4) * (2 * ((c₃ + √(c₃ ^ 2 + 4)) / 4) - c₃)
      = ((√(c₃ ^ 2 + 4)) ^ 2 - c₃ ^ 2) / 4 := by ring
    _ = 1 := by rw [Real.sq_sqrt hpos]; ring

/-- Derivative of `sphSaddleObj c₃` on `(c₃ / 2, ∞)` for `c₃ > 0`. -/
theorem hasDerivAt_sphSaddleObj {c₃ γ : ℝ} (hc₃ : 0 < c₃) (hγ : c₃ / 2 < γ) :
    HasDerivAt (sphSaddleObj c₃) (-1 + 1 / (2 * γ * (2 * γ - c₃))) γ := by
  have hγpos : 0 < γ := by linarith
  have hsub : 0 < 2 * γ - c₃ := by linarith
  have hdiv : 0 < 1 - c₃ / (2 * γ) := by
    have : 1 - c₃ / (2 * γ) = (2 * γ - c₃) / (2 * γ) := by field_simp [hγpos.ne']
    rw [this]; positivity
  have h_inner : HasDerivAt (fun x : ℝ ↦ 1 - c₃ / (2 * x)) (c₃ / (2 * γ ^ 2)) γ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (c₃ / 2) * x⁻¹) (-(c₃ / 2) * (γ ^ 2)⁻¹) γ := by
      simpa [mul_neg, neg_mul] using (hasDerivAt_inv hγpos.ne').const_mul (c₃ / 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - (c₃ / 2) * x⁻¹) (c₃ / (2 * γ ^ 2)) γ := by
      convert h1.const_sub 1 using 1
      field_simp [hγpos.ne']
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards with x
    ring
  have h_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 - c₃ / (2 * x)))
      ((c₃ / (2 * γ ^ 2)) / (1 - c₃ / (2 * γ))) γ :=
    h_inner.log hdiv.ne'
  have h_obj : HasDerivAt (sphSaddleObj c₃)
      (-1 + (1 / (2 * c₃)) * ((c₃ / (2 * γ ^ 2)) / (1 - c₃ / (2 * γ)))) γ := by
    unfold sphSaddleObj
    exact (hasDerivAt_id γ).neg.add (h_log.const_mul (1 / (2 * c₃)))
  convert h_obj using 1
  have hrew : 1 - c₃ / (2 * γ) = (2 * γ - c₃) / (2 * γ) := by field_simp [hγpos.ne']
  rw [hrew]
  field_simp [hc₃.ne', hγpos.ne', hsub.ne']

/-- Stationary condition `deriv (sphSaddleObj c₃) (gammaSphHat c₃) = 0` in `HasDerivAt` form. -/
theorem hasDerivAt_sphSaddleObj_gammaSphHat {c₃ : ℝ} (hc₃ : 0 < c₃) :
    HasDerivAt (sphSaddleObj c₃) 0 (gammaSphHat c₃) := by
  have hd := hasDerivAt_sphSaddleObj hc₃ (half_lt_gammaSphHat c₃)
  rw [gammaSphHat_quad_eq_one c₃] at hd
  norm_num at hd
  exact hd

/-- Strict global optimality of `gammaSphHat c₃` for `sphSaddleObj c₃` on `(c₃ / 2, ∞)`. -/
theorem sphSaddleObj_lt_gammaSphHat {c₃ γ : ℝ} (hc₃ : 0 < c₃) (hγ : c₃ / 2 < γ)
    (hne : γ ≠ gammaSphHat c₃) :
    sphSaddleObj c₃ γ < sphSaddleObj c₃ (gammaSphHat c₃) := by
  have hhat := half_lt_gammaSphHat c₃
  have hquad_mono : ∀ {u v : ℝ}, c₃ / 2 < u → u < v →
      2 * u * (2 * u - c₃) < 2 * v * (2 * v - c₃) := by
    intro u v hu huv
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn (sphSaddleObj c₃) (Icc γ (gammaSphHat c₃)) :=
      fun x hx ↦
        (hasDerivAt_sphSaddleObj hc₃ (lt_of_lt_of_le hγ hx.1)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (sphSaddleObj c₃)
      (fun x ↦ -1 + 1 / (2 * x * (2 * x - c₃))) hlt hcont
      (fun x hx ↦ hasDerivAt_sphSaddleObj hc₃ (lt_trans hγ hx.1))
    have hq_lt : 2 * ξ * (2 * ξ - c₃) < 1 := by
      rw [← gammaSphHat_quad_eq_one c₃]
      exact hquad_mono (lt_trans hγ hξ.1) hξ.2
    have hq_pos : 0 < 2 * ξ * (2 * ξ - c₃) := by
      have : 0 < ξ := by linarith [hξ.1]
      have : 0 < 2 * ξ - c₃ := by linarith [hξ.1]
      positivity
    have hpos_deriv : 0 < -1 + 1 / (2 * ξ * (2 * ξ - c₃)) := by
      have : 1 < 1 / (2 * ξ * (2 * ξ - c₃)) := (one_lt_div hq_pos).mpr hq_lt
      linarith
    have hpos_div : 0 < (sphSaddleObj c₃ (gammaSphHat c₃) - sphSaddleObj c₃ γ) /
        (gammaSphHat c₃ - γ) := by linarith
    have hnum := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos_div
    linarith
  · have hcont : ContinuousOn (sphSaddleObj c₃) (Icc (gammaSphHat c₃) γ) :=
      fun x hx ↦
        (hasDerivAt_sphSaddleObj hc₃ (lt_of_lt_of_le hhat hx.1)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (sphSaddleObj c₃)
      (fun x ↦ -1 + 1 / (2 * x * (2 * x - c₃))) hgt hcont
      (fun x hx ↦ hasDerivAt_sphSaddleObj hc₃ (lt_trans hhat hx.1))
    have hq_gt : 1 < 2 * ξ * (2 * ξ - c₃) := by
      rw [← gammaSphHat_quad_eq_one c₃]
      exact hquad_mono hhat hξ.1
    have hneg_deriv : -1 + 1 / (2 * ξ * (2 * ξ - c₃)) < 0 := by
      have : 1 / (2 * ξ * (2 * ξ - c₃)) < 1 := (div_lt_one (by linarith)).mpr hq_gt
      linarith
    have hneg_div : (sphSaddleObj c₃ γ - sphSaddleObj c₃ (gammaSphHat c₃)) /
        (γ - gammaSphHat c₃) < 0 := by linarith
    have hnum := (div_neg_iff.mp hneg_div).resolve_left (by intro h; linarith [h.2])
    linarith [hnum.1]

/-- Global maximization bound `sphSaddleObj c₃ γ ≤ sphSaddleObj c₃ (gammaSphHat c₃)` for all
`c₃ > 0` and `γ > c₃ / 2`. -/
theorem sphSaddleObj_le_gammaSphHat {c₃ γ : ℝ} (hc₃ : 0 < c₃) (hγ : c₃ / 2 < γ) :
    sphSaddleObj c₃ γ ≤ sphSaddleObj c₃ (gammaSphHat c₃) := by
  by_cases h : γ = gammaSphHat c₃
  · rw [h]
  · exact (sphSaddleObj_lt_gammaSphHat hc₃ hγ h).le

/-- Exact supremum of `sphSaddleObj c₃` over `(c₃ / 2, ∞)`. -/
theorem sSup_sphSaddleObj_eq {c₃ : ℝ} (hc₃ : 0 < c₃) :
    sSup {v : ℝ | ∃ γ : ℝ, c₃ / 2 < γ ∧ v = sphSaddleObj c₃ γ} =
      sphSaddleObj c₃ (gammaSphHat c₃) := by
  let S : Set ℝ := {v : ℝ | ∃ γ : ℝ, c₃ / 2 < γ ∧ v = sphSaddleObj c₃ γ}
  have hne : S.Nonempty := ⟨_, gammaSphHat c₃, half_lt_gammaSphHat c₃, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨sphSaddleObj c₃ (gammaSphHat c₃), ?_⟩
    rintro v ⟨γ, hγ, rfl⟩
    exact sphSaddleObj_le_gammaSphHat hc₃ hγ
  refine le_antisymm (csSup_le hne ?_)
    (le_csSup hbdd ⟨gammaSphHat c₃, half_lt_gammaSphHat c₃, rfl⟩)
  rintro v ⟨γ, hγ, rfl⟩
  exact sphSaddleObj_le_gammaSphHat hc₃ hγ

/-- Counterexample showing that `gammaSphHatPaper` (`(c₃ + √(c₃ + 4)) / 4`) does not satisfy the
stationary condition or maximize `sphSaddleObj` at `c₃ = 2`, and leaves `(c₃ / 2, ∞)` at
`c₃ = 5`. -/
theorem gammaSphHatPaper_counterexample :
    gammaSphHatPaper 2 ≠ gammaSphHat 2 ∧
      2 * gammaSphHatPaper 2 * (2 * gammaSphHatPaper 2 - 2) = 1 / 2 ∧
      sphSaddleObj 2 (gammaSphHatPaper 2) < sphSaddleObj 2 (gammaSphHat 2) ∧
      gammaSphHatPaper 5 < 5 / 2 := by
  have h6 : (2 : ℝ) + 4 = 6 := by norm_num
  have hquad : 2 * gammaSphHatPaper 2 * (2 * gammaSphHatPaper 2 - 2) = 1 / 2 := by
    rw [gammaSphHatPaper_def, h6]
    calc 2 * ((2 + √(6 : ℝ)) / 4) * (2 * ((2 + √(6 : ℝ)) / 4) - 2)
        = ((√(6 : ℝ)) ^ 2 - 4) / 4 := by ring
      _ = 1 / 2 := by rw [Real.sq_sqrt (by positivity)]; norm_num
  have hne : gammaSphHatPaper 2 ≠ gammaSphHat 2 := by
    intro heq
    have h1 := gammaSphHat_quad_eq_one 2
    rw [← heq, hquad] at h1
    norm_num at h1
  have hdom2 : (2 : ℝ) / 2 < gammaSphHatPaper 2 := by
    rw [gammaSphHatPaper_def, h6]
    have hsq4 : √((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by positivity)
    have hgt : (2 : ℝ) < √(6 : ℝ) := by
      rw [← hsq4]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  have hdom5 : gammaSphHatPaper 5 < 5 / 2 := by
    rw [gammaSphHatPaper_def]
    have hsq9 : √((5 : ℝ) + 4) = 3 := by
      have : (5 : ℝ) + 4 = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hsq9]
    norm_num
  exact ⟨hne, hquad, sphSaddleObj_lt_gammaSphHat two_pos hdom2 hne, hdom5⟩

/-! ### Part 2: Closed-Form Lifted Second-Layer MGF (`f_{q,2}^{(lift)}`) -/

private lemma integrable_gaussianPDFReal_volume (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (gaussianPDFReal μ v) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := μ) (v := v) hv).mp (integrable_const (1 : ℝ))
  simpa [smul_eq_mul] using h

private lemma integral_Ioi_gaussianPDFReal_zero_one_eq_sub_erfc (C : ℝ) :
    ∫ h in Ioi C, gaussianPDFReal 0 1 h =
      1 - (1 / 2) * TauCeti.Real.erfc (-C / √2) := by
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero C,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]
  rw [TauCeti.Real.erfc_def]
  ring

/-- Negative half-line lifted contribution `f̄₂₁⁺` from `(eq:plnegprac19a1a1)`. -/
noncomputable def f21Plus (c₃ r gbar2 ν₁ : ℝ) : ℝ :=
  Real.exp (c₃ * (r ^ 2 / (4 * gbar2)) * ν₁) / 2

theorem f21Plus_def (c₃ r gbar2 ν₁ : ℝ) :
    f21Plus c₃ r gbar2 ν₁ = Real.exp (c₃ * (r ^ 2 / (4 * gbar2)) * ν₁) / 2 := by
  unfold f21Plus; rfl

/-- Upper tail lifted contribution `f̄₂₂⁺` from `(eq:plnegprac19a1a1)`. -/
noncomputable def f22Plus (c₃ r gbar2 ν₁ : ℝ) : ℝ :=
  (Real.exp (-c₃ * (r ^ 2 / (4 * gbar2)) * ν₁) / 2) * TauCeti.Real.erfc (√(2 * ν₁) / √2)

theorem f22Plus_def (c₃ r gbar2 ν₁ : ℝ) :
    f22Plus c₃ r gbar2 ν₁ =
      (Real.exp (-c₃ * (r ^ 2 / (4 * gbar2)) * ν₁) / 2) * TauCeti.Real.erfc (√(2 * ν₁) / √2) := by
  unfold f22Plus; rfl

/-- Middle interval lifted contribution `f̄₂₃⁺` from `(eq:plnegprac19a1a1)`. -/
noncomputable def f23Plus (c₃ r gbar2 ν₁ : ℝ) : ℝ :=
  let a1 := √(2 * ν₁) * √(1 + 2 * c₃ * r ^ 2 / (4 * gbar2));
  (Real.exp (c₃ * (r ^ 2 / (4 * gbar2)) * ν₁) / √(1 + 2 * c₃ * r ^ 2 / (4 * gbar2))) *
    (1 / 2 - (1 / 2) * TauCeti.Real.erfc (a1 / √2))

theorem f23Plus_def (c₃ r gbar2 ν₁ : ℝ) :
    f23Plus c₃ r gbar2 ν₁ =
      (Real.exp (c₃ * (r ^ 2 / (4 * gbar2)) * ν₁) / √(1 + 2 * c₃ * r ^ 2 / (4 * gbar2))) *
        (1 / 2 - (1 / 2) *
          TauCeti.Real.erfc ((√(2 * ν₁) * √(1 + 2 * c₃ * r ^ 2 / (4 * gbar2))) / √2)) := by
  unfold f23Plus; rfl

/-- Closed-form lifted second-layer cumulant factor `f_{q,2}^{(lift)} = f̄₂₁⁺ + f̄₂₂⁺ + f̄₂₃⁺`
from `(eq:plhrd10a0)`. -/
noncomputable def fq2Lift (c₃ r gbar2 ν₁ : ℝ) : ℝ :=
  f21Plus c₃ r gbar2 ν₁ + f22Plus c₃ r gbar2 ν₁ + f23Plus c₃ r gbar2 ν₁

theorem fq2Lift_def (c₃ r gbar2 ν₁ : ℝ) :
    fq2Lift c₃ r gbar2 ν₁ =
      f21Plus c₃ r gbar2 ν₁ + f22Plus c₃ r gbar2 ν₁ + f23Plus c₃ r gbar2 ν₁ := by
  unfold fq2Lift; rfl

/-- Integrability of `g ↦ exp(-(c₃ r² / (4 gbar2)) (g² + fq2Bar g ν₁))` under `N(0, 1)` for
`ν₁ ≥ 0`. -/
theorem integrable_exp_fq2Bar_gaussianReal (c₃ r gbar2 : ℝ) {ν₁ : ℝ} (hν₁ : 0 ≤ ν₁) :
    Integrable
      (fun g : ℝ ↦ Real.exp (-(c₃ * (r ^ 2 / (4 * gbar2))) * (g ^ 2 + fq2Bar g ν₁)))
      (gaussianReal 0 1) := by
  let s := c₃ * (r ^ 2 / (4 * gbar2))
  let a := √(2 * ν₁)
  let fn : ℝ → ℝ := fun g ↦ Real.exp (-s * (g ^ 2 + fq2Bar g ν₁))
  have hfn_cont : Continuous fn :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.pow 2).add (continuous_fq2Bar hν₁)))
  refine Integrable.mono' (integrable_const (Real.exp (|s| * (3 * ν₁))))
    hfn_cont.aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
  change |Real.exp (-s * (g ^ 2 + fq2Bar g ν₁))| ≤ Real.exp (|s| * (3 * ν₁))
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h1 : |g ^ 2 + fq2Bar g ν₁| ≤ 3 * ν₁ := by
    rw [fq2Bar_def]
    split_ifs with hg₀ hga
    · rw [show g ^ 2 + (-g ^ 2 - ν₁) = -ν₁ by ring, abs_neg, abs_of_nonneg hν₁]; linarith
    · push Not at hg₀
      have hsq : g ^ 2 ≤ 2 * ν₁ := by
        calc g ^ 2 ≤ a ^ 2 := by nlinarith
          _ = 2 * ν₁ := Real.sq_sqrt (by positivity)
      rw [abs_le]; constructor <;> linarith [sq_nonneg g]
    · rw [show g ^ 2 + (-g ^ 2 + ν₁) = ν₁ by ring, abs_of_nonneg hν₁]; linarith
  calc -s * (g ^ 2 + fq2Bar g ν₁) ≤ |-s * (g ^ 2 + fq2Bar g ν₁)| := le_abs_self _
    _ = |s| * |g ^ 2 + fq2Bar g ν₁| := by rw [abs_mul, abs_neg]
    _ ≤ |s| * (3 * ν₁) := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)

/-- Exact lifted Gaussian integral
`∫ g, exp(-(c₃ r² / (4 gbar2)) (g² + fq2Bar g ν₁)) ∂N(0, 1) = fq2Lift c₃ r gbar2 ν₁` when `ν₁ ≥ 0`
and `1 + 2 c₃ r² / (4 gbar2) > 0`. -/
theorem integral_exp_fq2Bar_gaussianReal {c₃ r gbar2 ν₁ : ℝ} (hν₁ : 0 ≤ ν₁)
    (hs : 0 < 1 + 2 * c₃ * r ^ 2 / (4 * gbar2)) :
    ∫ g : ℝ, Real.exp (-(c₃ * (r ^ 2 / (4 * gbar2))) * (g ^ 2 + fq2Bar g ν₁)) ∂(gaussianReal 0 1) =
      fq2Lift c₃ r gbar2 ν₁ := by
  let s := c₃ * (r ^ 2 / (4 * gbar2))
  have hs' : 0 < 1 + 2 * s := by
    dsimp [s]
    rw [show 1 + 2 * (c₃ * (r ^ 2 / (4 * gbar2))) = 1 + 2 * c₃ * r ^ 2 / (4 * gbar2) by ring]
    exact hs
  let a := √(2 * ν₁)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  let fn : ℝ → ℝ := fun g ↦ Real.exp (-s * (g ^ 2 + fq2Bar g ν₁))
  have hint : Integrable fn (gaussianReal 0 1) := integrable_exp_fq2Bar_gaussianReal c₃ r gbar2 hν₁
  have hint_pdf : Integrable (fun g : ℝ ↦ gaussianPDFReal 0 1 g * fn g) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hint
    simpa [smul_eq_mul] using h
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  change ∫ g : ℝ, gaussianPDFReal 0 1 g * fn g = fq2Lift c₃ r gbar2 ν₁
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_pdf.integrableOn hint_pdf.integrableOn,
    (Ioc_union_Ioi_eq_Ioi ha).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_pdf.integrableOn hint_pdf.integrableOn]
  have hI1 : ∫ g in Iic (0 : ℝ), gaussianPDFReal 0 1 g * fn g = f21Plus c₃ r gbar2 ν₁ := by
    have hcongr : EqOn (fun g ↦ gaussianPDFReal 0 1 g * fn g)
        (fun g ↦ Real.exp (s * ν₁) * gaussianPDFReal 0 1 g) (Iic 0) := by
      intro g hg
      dsimp [fn]
      rw [fq2Bar_of_nonpos hg, show -s * (g ^ 2 + (-g ^ 2 - ν₁)) = s * ν₁ by ring]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero 0, f21Plus_def]
    simp only [sub_self, zero_div, TauCeti.Real.erf_zero, add_zero]
    dsimp [s]; ring
  have hI2 : ∫ g in Ioi a, gaussianPDFReal 0 1 g * fn g = f22Plus c₃ r gbar2 ν₁ := by
    have hcongr : EqOn (fun g ↦ gaussianPDFReal 0 1 g * fn g)
        (fun g ↦ Real.exp (-s * ν₁) * gaussianPDFReal 0 1 g) (Ioi a) := by
      intro g hg
      dsimp [fn]
      rw [fq2Bar_of_gt (lt_of_le_of_lt ha hg) hg,
        show -s * (g ^ 2 + (-g ^ 2 + ν₁)) = -s * ν₁ by ring]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero a,
      TauCeti.Probability.cdf_gaussianReal_zero_one, f22Plus_def, TauCeti.Real.erfc_def]
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one, neg_div, TauCeti.Real.erf_neg]
    dsimp [s, a]; ring_nf
  have hI3 : ∫ g in Ioc (0 : ℝ) a, gaussianPDFReal 0 1 g * fn g = f23Plus c₃ r gbar2 ν₁ := by
    let v : ℝ≥0 := ⟨(1 + 2 * s)⁻¹, inv_nonneg.mpr hs'.le⟩
    have hv_coe : (v : ℝ) = (1 + 2 * s)⁻¹ := rfl
    have hcongr : EqOn (fun g ↦ gaussianPDFReal 0 1 g * fn g)
        (fun g ↦ (Real.exp (s * ν₁) / √(1 + 2 * s)) * gaussianPDFReal 0 v g) (Ioc 0 a) := by
      intro g hg
      dsimp [fn]
      rw [fq2Bar_of_pos_of_le hg.1 hg.2,
        TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 v g,
        TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
        hv_coe, Real.sqrt_inv]
      simp only [sub_zero, div_inv_eq_mul]
      have hsq_mul : (g * √(1 + 2 * s)) ^ 2 / 2 = g ^ 2 / 2 + s * g ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs'.le]; ring
      rw [hsq_mul]
      have hne_sq : √(1 + 2 * s) ≠ 0 := (Real.sqrt_pos.mpr hs').ne'
      have hexp_split : Real.exp (-(g ^ 2 / 2)) * Real.exp (-s * (g ^ 2 + -ν₁)) =
          Real.exp (s * ν₁) * Real.exp (-(g ^ 2 / 2 + s * g ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (√(2 * Real.pi))⁻¹ * Real.exp (-(g ^ 2 / 2)) * Real.exp (-s * (g ^ 2 + -ν₁))
          = (√(2 * Real.pi))⁻¹ * (Real.exp (s * ν₁) * Real.exp (-(g ^ 2 / 2 + s * g ^ 2))) := by
            rw [mul_assoc, hexp_split]
        _ = Real.exp (s * ν₁) / √(1 + 2 * s) *
              ((√(2 * Real.pi))⁻¹ * Real.exp (-(g ^ 2 / 2 + s * g ^ 2)) * √(1 + 2 * s)) := by
            field_simp [hne_sq]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      ← intervalIntegral.integral_of_le ha,
      TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 0 a, f23Plus_def,
      TauCeti.Real.erfc_def, hv_coe]
    have harg : (a - 0) / √(2 * (1 + 2 * s)⁻¹) = (a * √(1 + 2 * s)) / √2 := by
      rw [sub_zero, show (2 : ℝ) * (1 + 2 * s)⁻¹ = 2 / (1 + 2 * s) by ring,
        Real.sqrt_div two_pos.le, div_div_eq_mul_div]
    rw [harg]
    simp only [sub_self, zero_div, TauCeti.Real.erf_zero, sub_zero]
    have h2s : 2 * c₃ * r ^ 2 / (4 * gbar2) = 2 * s := by dsimp [s]; ring
    rw [h2s]
    dsimp [s, a]; ring
  rw [hI1, hI3, hI2, fq2Lift_def]
  ring

/-- Strict positivity `0 < fq2Lift c₃ r gbar2 ν₁` when `ν₁ ≥ 0` and
`1 + 2 c₃ r² / (4 gbar2) > 0`. -/
theorem fq2Lift_pos {c₃ r gbar2 ν₁ : ℝ} (hν₁ : 0 ≤ ν₁)
    (hs : 0 < 1 + 2 * c₃ * r ^ 2 / (4 * gbar2)) :
    0 < fq2Lift c₃ r gbar2 ν₁ := by
  let s := c₃ * (r ^ 2 / (4 * gbar2))
  have hlow : ∀ g : ℝ,
      Real.exp (-|s| * (3 * ν₁)) ≤ Real.exp (-s * (g ^ 2 + fq2Bar g ν₁)) := by
    intro g
    rw [Real.exp_le_exp]
    have h1 : |g ^ 2 + fq2Bar g ν₁| ≤ 3 * ν₁ := by
      rw [fq2Bar_def]
      split_ifs with hg₀ hga
      · rw [show g ^ 2 + (-g ^ 2 - ν₁) = -ν₁ by ring, abs_neg, abs_of_nonneg hν₁]; linarith
      · push Not at hg₀
        have hsq : g ^ 2 ≤ 2 * ν₁ := by
          calc g ^ 2 ≤ √(2 * ν₁) ^ 2 := by nlinarith
            _ = 2 * ν₁ := Real.sq_sqrt (by positivity)
        rw [abs_le]; constructor <;> linarith [sq_nonneg g]
      · rw [show g ^ 2 + (-g ^ 2 + ν₁) = ν₁ by ring, abs_of_nonneg hν₁]; linarith
    have habs : |-s * (g ^ 2 + fq2Bar g ν₁)| ≤ |s| * (3 * ν₁) := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
    linarith [neg_le_of_abs_le habs]
  rw [← integral_exp_fq2Bar_gaussianReal hν₁ hs]
  have hmono := integral_mono (integrable_const (Real.exp (-|s| * (3 * ν₁))))
    (integrable_exp_fq2Bar_gaussianReal c₃ r gbar2 hν₁) hlow
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono

/-- Normalization `fq2Lift c₃ r gbar2 0 = 1` when `1 + 2 c₃ r² / (4 gbar2) > 0`. -/
theorem fq2Lift_zero_eq_one {c₃ r gbar2 : ℝ}
    (hs : 0 < 1 + 2 * c₃ * r ^ 2 / (4 * gbar2)) :
    fq2Lift c₃ r gbar2 0 = 1 := by
  rw [← integral_exp_fq2Bar_gaussianReal le_rfl hs]
  have hz : ∀ g : ℝ, g ^ 2 + fq2Bar g 0 = 0 := by
    intro g; rw [fq2Bar_def]; simp only [mul_zero, Real.sqrt_zero]; split_ifs <;> ring
  simp_rw [hz, mul_zero, Real.exp_zero]
  simp

/-- Uniform exponential lower bound `exp(c₃ r² ν₁ / (4 gbar2)) / 2 ≤ fq2Lift c₃ r gbar2 ν₁`. -/
theorem fq2Lift_ge_half_exp {c₃ r gbar2 : ℝ} (ν₁ : ℝ) (hc₃ : 0 < c₃) (hr : 0 < r)
    (hgbar2 : 0 < gbar2) :
    Real.exp (c₃ * (r ^ 2 / (4 * gbar2)) * ν₁) / 2 ≤ fq2Lift c₃ r gbar2 ν₁ := by
  let a1 : ℝ := √(2 * ν₁) * √(1 + 2 * c₃ * r ^ 2 / (4 * gbar2))
  have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
    (mul_nonneg (show 0 ≤ a1 / √2 by dsimp [a1]; positivity) (Real.sqrt_nonneg 2))
  rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr two_pos).ne'] at hq
  have hexp_le : Real.exp (-((a1 / √2) * √2) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) two_pos.le)
  have hf22_nn : 0 ≤ f22Plus c₃ r gbar2 ν₁ := by
    rw [f22Plus_def]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le two_pos.le) (TauCeti.Real.erfc_pos _).le
  have hf23_nn : 0 ≤ f23Plus c₃ r gbar2 ν₁ := by
    rw [f23Plus_def]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (by dsimp [a1] at hq; linarith)
  rw [fq2Lift_def, f21Plus_def]; linarith

/-- Uniform exponential upper bound `fq2Lift c₃ r gbar2 ν₁ ≤ exp(c₃ r² ν₁ / (4 gbar2))`. -/
theorem fq2Lift_le_exp {c₃ r gbar2 ν₁ : ℝ} (hc₃ : 0 < c₃) (hr : 0 < r)
    (hgbar2 : 0 < gbar2) (hν₁ : 0 ≤ ν₁) :
    fq2Lift c₃ r gbar2 ν₁ ≤ Real.exp (c₃ * (r ^ 2 / (4 * gbar2)) * ν₁) := by
  let s : ℝ := c₃ * (r ^ 2 / (4 * gbar2))
  have hs_nn : 0 ≤ s := by dsimp [s]; positivity
  rw [← integral_exp_fq2Bar_gaussianReal hν₁ (by positivity : 0 < 1 + 2 * c₃ * r ^ 2 / (4 * gbar2))]
  have hpt : ∀ g : ℝ, Real.exp (-s * (g ^ 2 + fq2Bar g ν₁)) ≤ Real.exp (s * ν₁) := fun g ↦ by
    rw [Real.exp_le_exp]
    have hlow : -ν₁ ≤ g ^ 2 + fq2Bar g ν₁ := by
      rw [fq2Bar_def]; split_ifs <;> linarith [sq_nonneg g]
    linarith [mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr hs_nn)]
  simpa [s] using integral_mono (integrable_exp_fq2Bar_gaussianReal c₃ r gbar2 hν₁)
    (integrable_const (Real.exp (s * ν₁))) hpt

/-! ### Part 3: Closed-Form Lifted First-Layer MGF (`f_{q,1}^{(lift)}`) -/

/-- Auxiliary truncated Gaussian quadratic exponential integral `I₁₁⁺(Ā⁺, B̄⁺, C̄⁺)` from
`(eq:plhrd13)` and `(eq:plhrd14)`. -/
noncomputable def fq1LiftI11 (aBar bBar cBar : ℝ) : ℝ :=
  (1 / (2 * √(1 - 2 * bBar))) * Real.exp (bBar / (1 - 2 * bBar) * aBar ^ 2) *
    TauCeti.Real.erfc (-(2 * bBar * aBar + (1 - 2 * bBar) * cBar) / √(2 * (1 - 2 * bBar)))

theorem fq1LiftI11_def (aBar bBar cBar : ℝ) :
    fq1LiftI11 aBar bBar cBar =
      (1 / (2 * √(1 - 2 * bBar))) * Real.exp (bBar / (1 - 2 * bBar) * aBar ^ 2) *
        TauCeti.Real.erfc (-(2 * bBar * aBar + (1 - 2 * bBar) * cBar) / √(2 * (1 - 2 * bBar))) := by
  unfold fq1LiftI11; rfl

/-- Closed-form conditional MGF `f̂_{q,1}^+(c₃, g₁, gbar1, γ)` for `g₁ > 0` from
`(eq:plhrd13)`. -/
noncomputable def fq1HatLiftPos (c₃ g₁ gbar1 γ : ℝ) : ℝ :=
  let aBar := g₁ / (2 * gbar1);
  let bBar := c₃ * gbar1 / (1 + 4 * γ * gbar1);
  Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
    ((1 - (1 / 2) * TauCeti.Real.erfc (-aBar / √2)) + fq1LiftI11 aBar bBar aBar)

theorem fq1HatLiftPos_def (c₃ g₁ gbar1 γ : ℝ) :
    fq1HatLiftPos c₃ g₁ gbar1 γ =
      Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
        ((1 - (1 / 2) * TauCeti.Real.erfc (-(g₁ / (2 * gbar1)) / √2)) +
          fq1LiftI11 (g₁ / (2 * gbar1)) (c₃ * gbar1 / (1 + 4 * γ * gbar1))
            (g₁ / (2 * gbar1))) := by
  unfold fq1HatLiftPos; rfl

/-- Closed-form conditional MGF `f̂_{q,1}^+(c₃, g₁, gbar1, γ)` for `g₁ ≤ 0` from
`(eq:plhrd14)`. -/
noncomputable def fq1HatLiftNeg (c₃ g₁ gbar1 γ : ℝ) : ℝ :=
  let aBar := g₁ / (2 * gbar1);
  let bBar := c₃ * gbar1 / (1 + 4 * γ * gbar1);
  let cBar := fq1CutoffNeg g₁ gbar1 γ;
  Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) * fq1LiftI11 aBar bBar cBar +
    (1 - (1 / 2) * TauCeti.Real.erfc (-cBar / √2))

theorem fq1HatLiftNeg_def (c₃ g₁ gbar1 γ : ℝ) :
    fq1HatLiftNeg c₃ g₁ gbar1 γ =
      Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
        fq1LiftI11 (g₁ / (2 * gbar1)) (c₃ * gbar1 / (1 + 4 * γ * gbar1))
          (fq1CutoffNeg g₁ gbar1 γ) +
        (1 - (1 / 2) * TauCeti.Real.erfc (-fq1CutoffNeg g₁ gbar1 γ / √2)) := by
  unfold fq1HatLiftNeg; rfl

private lemma gaussianPDFReal_mul_exp_sub_sq (aBar bBar : ℝ) (hb : 2 * bBar < 1) (h : ℝ) :
    gaussianPDFReal 0 1 h * Real.exp (bBar * (aBar - h) ^ 2) =
      (1 / √(1 - 2 * bBar)) * Real.exp (bBar / (1 - 2 * bBar) * aBar ^ 2) *
        gaussianPDFReal (-2 * bBar * aBar / (1 - 2 * bBar))
          ⟨(1 - 2 * bBar)⁻¹, inv_nonneg.mpr (by linarith)⟩ h := by
  let q := 1 - 2 * bBar
  have hq : 0 < q := by dsimp [q]; linarith
  let μ := -2 * bBar * aBar / q
  let v : ℝ≥0 := ⟨q⁻¹, inv_nonneg.mpr hq.le⟩
  have hv_coe : (v : ℝ) = q⁻¹ := rfl
  have hsq_ne : √q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μ v h,
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
    hv_coe, Real.sqrt_inv]
  simp only [div_inv_eq_mul]
  have hexp_arg : -((h - μ) * √q) ^ 2 / 2 + bBar / q * aBar ^ 2 =
      -(h ^ 2 / 2) + bBar * (aBar - h) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq.le]
    dsimp [μ, q]
    field_simp [hq.ne']
    ring
  have hexp_eq : Real.exp (-(h ^ 2 / 2)) * Real.exp (bBar * (aBar - h) ^ 2) =
      Real.exp (bBar / q * aBar ^ 2) * Real.exp (-(((h - μ) * √q) ^ 2 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← hexp_arg]
    congr 1; ring
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-(h ^ 2 / 2)) * Real.exp (bBar * (aBar - h) ^ 2)
      = (√(2 * Real.pi))⁻¹ *
          (Real.exp (bBar / q * aBar ^ 2) * Real.exp (-(((h - μ) * √q) ^ 2 / 2))) := by
        rw [mul_assoc, hexp_eq]
    _ = 1 / √q * Real.exp (bBar / q * aBar ^ 2) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-(((h - μ) * √q) ^ 2 / 2)) * √q) := by
        field_simp [hsq_ne]

private lemma integrable_pdf_mul_exp_sub_sq (aBar bBar : ℝ) (hb : 2 * bBar < 1) :
    Integrable (fun h : ℝ ↦ gaussianPDFReal 0 1 h * Real.exp (bBar * (aBar - h) ^ 2)) := by
  have hq : 0 < 1 - 2 * bBar := by linarith
  let v : ℝ≥0 := ⟨(1 - 2 * bBar)⁻¹, inv_nonneg.mpr hq.le⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have : (v : ℝ) = 0 := by rw [hv0]; rfl
    exact (inv_pos.mpr hq).ne' this
  have hpdf := integrable_gaussianPDFReal_volume (-2 * bBar * aBar / (1 - 2 * bBar)) hv_ne
  have heq : (fun h : ℝ ↦ gaussianPDFReal 0 1 h * Real.exp (bBar * (aBar - h) ^ 2)) =
      fun h ↦ ((1 / √(1 - 2 * bBar)) * Real.exp (bBar / (1 - 2 * bBar) * aBar ^ 2)) *
        gaussianPDFReal (-2 * bBar * aBar / (1 - 2 * bBar)) v h := by
    ext h; exact gaussianPDFReal_mul_exp_sub_sq aBar bBar hb h
  rw [heq]
  exact hpdf.const_mul _

private lemma integral_Iic_exp_sub_sq_gaussianPDFReal (aBar bBar cBar : ℝ) (hb : 2 * bBar < 1) :
    ∫ h in Iic cBar, gaussianPDFReal 0 1 h * Real.exp (bBar * (aBar - h) ^ 2) =
      fq1LiftI11 aBar bBar cBar := by
  let q := 1 - 2 * bBar
  have hq : 0 < q := by dsimp [q]; linarith
  let μ := -2 * bBar * aBar / q
  let v : ℝ≥0 := ⟨q⁻¹, inv_nonneg.mpr hq.le⟩
  have hv_coe : (v : ℝ) = q⁻¹ := rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    have : (v : ℝ) = 0 := by rw [hv0]; rfl
    exact (inv_pos.mpr hq).ne' this
  have hrew : (fun h : ℝ ↦ gaussianPDFReal 0 1 h * Real.exp (bBar * (aBar - h) ^ 2)) =
      fun h ↦ ((1 / √q) * Real.exp (bBar / q * aBar ^ 2)) * gaussianPDFReal μ v h := by
    ext h; exact gaussianPDFReal_mul_exp_sub_sq aBar bBar hb h
  rw [hrew, integral_const_mul, TauCeti.Probability.integral_Iic_gaussianPDFReal μ hv_ne cBar,
    hv_coe, fq1LiftI11_def]
  have harg : (cBar - μ) / √(2 * q⁻¹) = (2 * bBar * aBar + q * cBar) / √(2 * q) := by
    have hnum : cBar - μ = (2 * bBar * aBar + q * cBar) / q := by
      dsimp [μ]; field_simp [hq.ne']; ring
    have hden_sq : √(2 * q⁻¹) = √2 / √q := by
      rw [show (2 : ℝ) * q⁻¹ = 2 / q by ring, Real.sqrt_div two_pos.le]
    have hmul_sq : √(2 * q) = √2 * √q := Real.sqrt_mul two_pos.le q
    have hq_sq : √q ^ 2 = q := Real.sq_sqrt hq.le
    rw [hnum, hden_sq, hmul_sq]
    have hsq_ne : √q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have h2_ne : (√(2 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hq.ne', hsq_ne, h2_ne]
    rw [hq_sq]
    ring
  rw [harg]
  have herf : (1 + TauCeti.Real.erf ((2 * bBar * aBar + q * cBar) / √(2 * q))) / 2 =
      (1 / 2) * TauCeti.Real.erfc (-(2 * bBar * aBar + q * cBar) / √(2 * q)) := by
    rw [show -(2 * bBar * aBar + q * cBar) / √(2 * q) =
      -((2 * bBar * aBar + q * cBar) / √(2 * q)) by ring,
      TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]
    ring
  rw [herf]
  dsimp [q]
  ring

/-- Conditional slice integrability of `h₂ ↦ exp(-c₃ fq1Bar g₁ h₂ gbar1 γ)` under `N(0, 1)` when
`2 B̄⁺ < 1`. -/
theorem integrable_exp_fq1Bar_snd (c₃ g₁ : ℝ) {gbar1 γ : ℝ}
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1)
    (hb : 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1) :
    Integrable (fun h₂ : ℝ ↦ Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ)) (gaussianReal 0 1) := by
  let aBar := g₁ / (2 * gbar1)
  let bBar := c₃ * gbar1 / (1 + 4 * γ * gbar1)
  have hcont : Continuous (fun h₂ : ℝ ↦ Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ)) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_fq1Bar hgbar1 hden).comp (continuous_const.prodMk continuous_id)))
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero]
  simp only [smul_eq_mul]
  let dom : ℝ → ℝ := fun h₂ ↦
    gaussianPDFReal 0 1 h₂ *
      (1 + Real.exp (|-c₃ * g₁ ^ 2 / (4 * gbar1)|) *
        (1 + Real.exp (bBar * (aBar - h₂) ^ 2)))
  have hpdf := integrable_gaussianPDFReal_volume 0 one_ne_zero
  have hexp_int := integrable_pdf_mul_exp_sub_sq aBar bBar hb
  have hdom : Integrable dom := by
    have heq : dom = fun h₂ ↦
        (1 + Real.exp (|-c₃ * g₁ ^ 2 / (4 * gbar1)|)) * gaussianPDFReal 0 1 h₂ +
          Real.exp (|-c₃ * g₁ ^ 2 / (4 * gbar1)|) *
            (gaussianPDFReal 0 1 h₂ * Real.exp (bBar * (aBar - h₂) ^ 2)) := by
      ext h₂; dsimp [dom]; ring
    rw [heq]
    exact (hpdf.const_mul _).add (hexp_int.const_mul _)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ gaussianPDFReal 0 1 x * Real.exp (-c₃ * fq1Bar g₁ x gbar1 γ)) :=
    (hpdf.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
  refine Integrable.mono' hdom hmeas (Eventually.of_forall fun h₂ ↦ ?_)
  have hpdf_nn := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 h₂
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ hpdf_nn
  have hqPos : -c₃ * (g₁ ^ 2 / (4 * gbar1) -
      relu (g₁ - 2 * h₂ * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1))) =
      (-c₃ * g₁ ^ 2 / (4 * gbar1)) + bBar * relu (aBar - h₂) ^ 2 := by
    rw [fq1Bar_relu_sq_div_eq g₁ h₂ hgbar1]; dsimp [aBar, bBar]; ring
  have hrl_exp : Real.exp (bBar * relu (aBar - h₂) ^ 2) ≤
      1 + Real.exp (bBar * (aBar - h₂) ^ 2) := by
    rcases le_total (aBar - h₂) 0 with hle | hge
    · rw [relu_of_nonpos hle]; simp [le_of_lt (Real.exp_pos _)]
    · rw [relu_of_nonneg hge]; linarith
  have hbound_q : Real.exp ((-c₃ * g₁ ^ 2 / (4 * gbar1)) + bBar * relu (aBar - h₂) ^ 2) ≤
      Real.exp (|-c₃ * g₁ ^ 2 / (4 * gbar1)|) * (1 + Real.exp (bBar * (aBar - h₂) ^ 2)) := by
    rw [Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (le_abs_self _)) hrl_exp
      (Real.exp_pos _).le (Real.exp_pos _).le
  rw [fq1Bar_def]
  split_ifs with hg₁
  · rcases le_total 0 (g₁ ^ 2 / (4 * gbar1) -
      relu (g₁ - 2 * h₂ * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1))) with hmin | hmin
    · rw [min_eq_left hmin, mul_zero, Real.exp_zero]
      have : 0 ≤ Real.exp (|-c₃ * g₁ ^ 2 / (4 * gbar1)|) *
          (1 + Real.exp (bBar * (aBar - h₂) ^ 2)) := by positivity
      linarith
    · rw [min_eq_right hmin, hqPos]; linarith
  · rw [hqPos]; linarith

/-- Exact conditional MGF `∫ h₂, exp(-c₃ fq1Bar g₁ h₂ gbar1 γ) ∂N(0, 1) = fq1HatLiftPos` for
`g₁ > 0`, matching `(eq:plhrd13)`. -/
theorem integral_exp_fq1Bar_of_pos {c₃ g₁ gbar1 γ : ℝ} (hg₁ : 0 < g₁)
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1)
    (hb : 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1) :
    ∫ h₂ : ℝ, Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) ∂(gaussianReal 0 1) =
      fq1HatLiftPos c₃ g₁ gbar1 γ := by
  let aBar := g₁ / (2 * gbar1)
  let bBar := c₃ * gbar1 / (1 + 4 * γ * gbar1)
  have hint_snd := integrable_exp_fq1Bar_snd c₃ g₁ hgbar1 hden hb
  have hint_pdf : Integrable
      (fun h₂ : ℝ ↦ gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ)) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hint_snd
    simpa [smul_eq_mul] using h
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := aBar),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_pdf.integrableOn hint_pdf.integrableOn]
  have hIic : ∫ h₂ in Iic aBar, gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) =
      Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) * fq1LiftI11 aBar bBar aBar := by
    have hcongr : EqOn
        (fun h₂ ↦ gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ))
        (fun h₂ ↦ Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
          (gaussianPDFReal 0 1 h₂ * Real.exp (bBar * (aBar - h₂) ^ 2))) (Iic aBar) := by
      intro h₂ hh₂
      dsimp only
      rw [fq1Bar_def, ite_eq_right (not_le_of_gt hg₁), fq1Bar_relu_sq_div_eq g₁ h₂ hgbar1,
        relu_of_nonneg (sub_nonneg.mpr hh₂)]
      have harg : -c₃ * (g₁ ^ 2 / (4 * gbar1) -
          gbar1 / (1 + 4 * γ * gbar1) * (g₁ / (2 * gbar1) - h₂) ^ 2) =
          (-c₃ * g₁ ^ 2 / (4 * gbar1)) + bBar * (aBar - h₂) ^ 2 := by
        dsimp [aBar, bBar]; ring
      rw [harg, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      integral_Iic_exp_sub_sq_gaussianPDFReal aBar bBar aBar hb]
  have hIoi : ∫ h₂ in Ioi aBar, gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) =
      Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
        (1 - (1 / 2) * TauCeti.Real.erfc (-aBar / √2)) := by
    have hcongr : EqOn
        (fun h₂ ↦ gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ))
        (fun h₂ ↦ Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) * gaussianPDFReal 0 1 h₂) (Ioi aBar) := by
      intro h₂ hh₂
      dsimp only
      have hle : g₁ / (2 * gbar1) - h₂ ≤ 0 := by dsimp [aBar] at hh₂; linarith [mem_Ioi.mp hh₂]
      rw [fq1Bar_def, ite_eq_right (not_le_of_gt hg₁), fq1Bar_relu_sq_div_eq g₁ h₂ hgbar1,
        relu_of_nonpos hle]
      simp only [zero_pow (by positivity : 2 ≠ 0), mul_zero, sub_zero, neg_mul]
      rw [show -(c₃ * (g₁ ^ 2 / (4 * gbar1))) = -c₃ * g₁ ^ 2 / (4 * gbar1) by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_gaussianPDFReal_zero_one_eq_sub_erfc aBar]
  rw [hIic, hIoi, fq1HatLiftPos_def]
  ring

/-- Exact conditional MGF `∫ h₂, exp(-c₃ fq1Bar g₁ h₂ gbar1 γ) ∂N(0, 1) = fq1HatLiftNeg` for
`g₁ ≤ 0`, matching `(eq:plhrd14)`. -/
theorem integral_exp_fq1Bar_of_nonpos {c₃ g₁ gbar1 γ : ℝ} (hg₁ : g₁ ≤ 0)
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1)
    (hb : 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1) :
    ∫ h₂ : ℝ, Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) ∂(gaussianReal 0 1) =
      fq1HatLiftNeg c₃ g₁ gbar1 γ := by
  let aBar := g₁ / (2 * gbar1)
  let bBar := c₃ * gbar1 / (1 + 4 * γ * gbar1)
  let B₀ := gbar1 / (1 + 4 * γ * gbar1)
  let cBar := fq1CutoffNeg g₁ gbar1 γ
  have hB₀ : 0 < B₀ := div_pos hgbar1 hden
  have hcBar_eq : cBar = aBar - (-g₁) * √(1 + 4 * γ * gbar1) / (2 * gbar1) := by
    dsimp [cBar, aBar]
    rw [fq1CutoffNeg_def, abs_neg, abs_of_nonneg (sq_nonneg g₁),
      Real.sqrt_mul (sq_nonneg g₁), Real.sqrt_sq_eq_abs, abs_of_nonpos hg₁]
    ring
  have hcBar_le : cBar ≤ aBar := by
    rw [hcBar_eq]
    have : 0 ≤ (-g₁) * √(1 + 4 * γ * gbar1) / (2 * gbar1) :=
      div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
    linarith
  have hAC_sq : B₀ * (aBar - cBar) ^ 2 = g₁ ^ 2 / (4 * gbar1) := by
    let α := 1 + 4 * γ * gbar1
    have hα : α ≠ 0 := hden.ne'
    have hdiff : aBar - cBar = (-g₁) * √α / (2 * gbar1) := by dsimp [α]; linarith [hcBar_eq]
    rw [hdiff, show B₀ = gbar1 / α from rfl]
    have hsq : √α ^ 2 = α := Real.sq_sqrt hden.le
    calc gbar1 / α * ((-g₁) * √α / (2 * gbar1)) ^ 2
        = gbar1 / α * (g₁ ^ 2 * √α ^ 2 / (4 * gbar1 ^ 2)) := by ring
      _ = g₁ ^ 2 / (4 * gbar1) := by rw [hsq]; field_simp [hgbar1.ne', hα]
  have hint_snd := integrable_exp_fq1Bar_snd c₃ g₁ hgbar1 hden hb
  have hint_pdf : Integrable
      (fun h₂ : ℝ ↦ gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ)) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hint_snd
    simpa [smul_eq_mul] using h
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := cBar),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_pdf.integrableOn hint_pdf.integrableOn]
  have hIic : ∫ h₂ in Iic cBar, gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) =
      Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) * fq1LiftI11 aBar bBar cBar := by
    have hcongr : EqOn
        (fun h₂ ↦ gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ))
        (fun h₂ ↦ Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
          (gaussianPDFReal 0 1 h₂ * Real.exp (bBar * (aBar - h₂) ^ 2))) (Iic cBar) := by
      intro h₂ hh₂
      dsimp only
      have hh₂_le : h₂ ≤ cBar := mem_Iic.mp hh₂
      have hAh : aBar - cBar ≤ aBar - h₂ := by linarith
      have hAnn : 0 ≤ aBar - cBar := by linarith
      have hsq_ge : B₀ * (aBar - cBar) ^ 2 ≤ B₀ * (aBar - h₂) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hB₀.le
      rw [fq1Bar_def, ite_eq_left hg₁, fq1Bar_relu_sq_div_eq g₁ h₂ hgbar1,
        relu_of_nonneg (show 0 ≤ g₁ / (2 * gbar1) - h₂ by dsimp [aBar] at *; linarith),
        min_eq_right (by dsimp [aBar, B₀] at *; linarith [hAC_sq])]
      have harg : -c₃ * (g₁ ^ 2 / (4 * gbar1) -
          gbar1 / (1 + 4 * γ * gbar1) * (g₁ / (2 * gbar1) - h₂) ^ 2) =
          (-c₃ * g₁ ^ 2 / (4 * gbar1)) + bBar * (aBar - h₂) ^ 2 := by
        dsimp [aBar, bBar]; ring
      rw [harg, Real.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      integral_Iic_exp_sub_sq_gaussianPDFReal aBar bBar cBar hb]
  have hIoi : ∫ h₂ in Ioi cBar, gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) =
      1 - (1 / 2) * TauCeti.Real.erfc (-cBar / √2) := by
    have hcongr : EqOn
        (fun h₂ ↦ gaussianPDFReal 0 1 h₂ * Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ))
        (gaussianPDFReal 0 1) (Ioi cBar) := by
      intro h₂ hh₂
      dsimp only
      have hh₂_gt : cBar < h₂ := mem_Ioi.mp hh₂
      have hrl_le : relu (aBar - h₂) ≤ aBar - cBar := by
        rcases le_total (aBar - h₂) 0 with hle | hge
        · rw [relu_of_nonpos hle]; linarith
        · rw [relu_of_nonneg hge]; linarith
      have hsq_le : B₀ * relu (aBar - h₂) ^ 2 ≤ B₀ * (aBar - cBar) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [relu_nonneg (aBar - h₂)]) hB₀.le
      rw [fq1Bar_def, ite_eq_left hg₁, fq1Bar_relu_sq_div_eq g₁ h₂ hgbar1,
        min_eq_left (by dsimp [aBar, B₀] at *; linarith [hAC_sq]), mul_zero, Real.exp_zero,
        mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_gaussianPDFReal_zero_one_eq_sub_erfc cBar]
  rw [hIic, hIoi, fq1HatLiftNeg_def]

private lemma erfc_le_exp_neg_sq {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.Real.erfc u ≤ Real.exp (-u ^ 2) := by
  have hx : 0 ≤ u * √2 := mul_nonneg hu (Real.sqrt_nonneg 2)
  have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hx
  rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two,
    mul_div_cancel_right₀ u (Real.sqrt_pos.mpr two_pos).ne', mul_pow,
    Real.sq_sqrt two_pos.le] at hq
  have hexp : -(u ^ 2 * 2) / 2 = -u ^ 2 := by ring
  rw [hexp] at hq
  linarith

/-- Joint integrability of `(g₁, h₂) ↦ exp(-c₃ fq1Bar g₁ h₂ gbar1 γ)` on `N(0, 1) ⊗ N(0, 1)`
under positive-definiteness of the lifted 1D and 2D quadratic forms (`2 B̄⁺ < 1` and
`0 < 1 + 4 γ gbar1 - 2 c₃ gbar1 + 2 c₃ γ - c₃²`). -/
theorem integrable_exp_fq1Bar_prod {c₃ gbar1 γ : ℝ} (hc₃ : 0 < c₃)
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1)
    (hb : 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1)
    (hquad : 0 < 1 + 4 * γ * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * γ - c₃ ^ 2) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 γ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let D₁ := 1 + 4 * γ * gbar1
  have hD₁ : D₁ ≠ 0 := hden.ne'
  let bBar := c₃ * gbar1 / D₁
  have hbBar_pos : 0 < bBar := div_pos (mul_pos hc₃ hgbar1) hden
  let q := 1 - 2 * bBar
  have hq : 0 < q := by dsimp [q, bBar, D₁] at *; linarith
  let D₂ := 1 + 4 * γ * gbar1 - 2 * c₃ * gbar1
  have h1 : q = D₂ / D₁ := by
    dsimp [q, bBar]
    field_simp [hD₁]
    dsimp [D₁, D₂]
  have hD₂ : 0 < D₂ := (div_pos_iff_of_pos_right hden).mp (h1 ▸ hq)
  let E := c₃ * (c₃ - 2 * γ) / (2 * D₂)
  have hE_lt : E < 1 / 2 := by
    have hdiff : 1 / 2 - E =
        (1 + 4 * γ * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * γ - c₃ ^ 2) / (2 * D₂) := by
      dsimp [E]
      field_simp [hD₂.ne']
      dsimp [D₂]; ring
    have hpos : 0 < 1 / 2 - E := by rw [hdiff]; positivity
    linarith
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 γ)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fq1Bar hgbar1 hden))
  rw [MeasureTheory.integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun g₁ ↦ integrable_exp_fq1Bar_snd c₃ g₁ hgbar1 hden hb, ?_⟩
  let dom : ℝ → ℝ := fun g₁ ↦ 1 + (1 / √q) * (1 + Real.exp (E * g₁ ^ 2))
  have hdom : Integrable dom (gaussianReal 0 1) :=
    (integrable_const 1).add
      (((integrable_const 1).add (integrable_exp_mul_sq_gaussianReal hE_lt)).const_mul (1 / √q))
  have hinner_meas : AEStronglyMeasurable
      (fun g₁ : ℝ ↦ ∫ h₂ : ℝ, ‖Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ)‖ ∂(gaussianReal 0 1))
      (gaussianReal 0 1) :=
    hcont.norm.aestronglyMeasurable.integral_prod_right'
  refine Integrable.mono' hdom hinner_meas (Eventually.of_forall fun g₁ ↦ ?_)
  have hnorm_eq : (∫ h₂ : ℝ, ‖Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ)‖ ∂(gaussianReal 0 1)) =
      ∫ h₂ : ℝ, Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) ∂(gaussianReal 0 1) := by
    refine integral_congr_ae (Eventually.of_forall fun h₂ ↦ ?_)
    exact Real.norm_of_nonneg (Real.exp_pos _).le
  have hinner_nn : 0 ≤ ∫ h₂ : ℝ, Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) ∂(gaussianReal 0 1) :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg hinner_nn]
  rcases lt_or_ge 0 g₁ with hg₁ | hg₁
  · rw [integral_exp_fq1Bar_of_pos hg₁ hgbar1 hden hb, fq1HatLiftPos_def, fq1LiftI11_def]
    let aBar := g₁ / (2 * gbar1)
    change Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
        ((1 - (1 / 2) * TauCeti.Real.erfc (-aBar / √2)) +
          (1 / (2 * √q)) * Real.exp (bBar / q * aBar ^ 2) *
            TauCeti.Real.erfc (-(2 * bBar * aBar + q * aBar) / √(2 * q))) ≤ dom g₁
    have htail_le : 1 - (1 / 2) * TauCeti.Real.erfc (-aBar / √2) ≤ 1 := by
      linarith [TauCeti.Real.erfc_pos (-aBar / √2)]
    have htail_nn : 0 ≤ 1 - (1 / 2) * TauCeti.Real.erfc (-aBar / √2) := by
      linarith [TauCeti.Real.erfc_lt_two (-aBar / √2)]
    have hexp1_le : Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have hpart1 : Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
        (1 - (1 / 2) * TauCeti.Real.erfc (-aBar / √2)) ≤ 1 :=
      calc Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
            (1 - (1 / 2) * TauCeti.Real.erfc (-aBar / √2))
          ≤ 1 * 1 := mul_le_mul hexp1_le htail_le htail_nn zero_le_one
        _ = 1 := one_mul 1
    have hexp_E : -c₃ * g₁ ^ 2 / (4 * gbar1) + bBar / q * aBar ^ 2 = E * g₁ ^ 2 := by
      have hbq : bBar / q = c₃ * gbar1 / D₂ := by
        rw [h1]; dsimp [bBar]; field_simp [hD₁, hD₂.ne']
      rw [hbq]
      dsimp [aBar, E]
      field_simp [hgbar1.ne', hD₂.ne']
      dsimp [D₂]; ring
    have herfc_lt : TauCeti.Real.erfc
        (-(2 * bBar * aBar + q * aBar) / √(2 * q)) ≤ 2 :=
      (TauCeti.Real.erfc_lt_two _).le
    have hpart2 : Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
        (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2) *
          TauCeti.Real.erfc (-(2 * bBar * aBar + q * aBar) / √(2 * q))) ≤
        (1 / √q) * Real.exp (E * g₁ ^ 2) := by
      have hrew : Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
          (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2) *
            TauCeti.Real.erfc (-(2 * bBar * aBar + q * aBar) / √(2 * q))) =
          (1 / (2 * √q)) * Real.exp (E * g₁ ^ 2) *
            TauCeti.Real.erfc (-(2 * bBar * aBar + q * aBar) / √(2 * q)) := by
        calc Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
              (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2) *
                TauCeti.Real.erfc (-(2 * bBar * aBar + q * aBar) / √(2 * q)))
            = (1 / (2 * √q)) * (Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
                Real.exp (bBar / q * aBar ^ 2)) *
                TauCeti.Real.erfc (-(2 * bBar * aBar + q * aBar) / √(2 * q)) := by ring
          _ = (1 / (2 * √q)) * Real.exp (E * g₁ ^ 2) *
                TauCeti.Real.erfc (-(2 * bBar * aBar + q * aBar) / √(2 * q)) := by
              rw [← Real.exp_add, hexp_E]
      rw [hrew]
      have hfac_nn : 0 ≤ (1 / (2 * √q)) * Real.exp (E * g₁ ^ 2) := by positivity
      calc (1 / (2 * √q)) * Real.exp (E * g₁ ^ 2) *
            TauCeti.Real.erfc (-(2 * bBar * aBar + q * aBar) / √(2 * q))
          ≤ (1 / (2 * √q)) * Real.exp (E * g₁ ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left herfc_lt hfac_nn
        _ = (1 / √q) * Real.exp (E * g₁ ^ 2) := by ring
    dsimp [dom]
    have hpos_q : 0 ≤ 1 / √q := by positivity
    linarith [mul_add (1 / √q) 1 (Real.exp (E * g₁ ^ 2))]
  · rw [integral_exp_fq1Bar_of_nonpos hg₁ hgbar1 hden hb, fq1HatLiftNeg_def, fq1LiftI11_def]
    let aBar := g₁ / (2 * gbar1)
    let cBar := fq1CutoffNeg g₁ gbar1 γ
    let u := -(2 * bBar * aBar + q * cBar) / √(2 * q)
    change Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
        ((1 / (2 * √q)) * Real.exp (bBar / q * aBar ^ 2) * TauCeti.Real.erfc u) +
          (1 - (1 / 2) * TauCeti.Real.erfc (-cBar / √2)) ≤ dom g₁
    have haBar_np : aBar ≤ 0 := div_nonpos_of_nonpos_of_nonneg hg₁ (by positivity)
    have hcBar_eq : cBar = aBar - (-g₁) * √D₁ / (2 * gbar1) := by
      dsimp [cBar, aBar, D₁]
      rw [fq1CutoffNeg_def, abs_neg, abs_of_nonneg (sq_nonneg g₁),
        Real.sqrt_mul (sq_nonneg g₁), Real.sqrt_sq_eq_abs, abs_of_nonpos hg₁]
      ring
    have hcBar_np : cBar ≤ 0 := by
      rw [hcBar_eq]
      have : 0 ≤ (-g₁) * √D₁ / (2 * gbar1) :=
        div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
      linarith
    have hbAC : bBar * (aBar - cBar) ^ 2 = c₃ * g₁ ^ 2 / (4 * gbar1) := by
      have hdiff : aBar - cBar = (-g₁) * √D₁ / (2 * gbar1) := by linarith [hcBar_eq]
      rw [hdiff, show bBar = c₃ * gbar1 / D₁ from rfl]
      have hsq : √D₁ ^ 2 = D₁ := Real.sq_sqrt hden.le
      calc c₃ * gbar1 / D₁ * ((-g₁) * √D₁ / (2 * gbar1)) ^ 2
          = c₃ * gbar1 / D₁ * (g₁ ^ 2 * √D₁ ^ 2 / (4 * gbar1 ^ 2)) := by ring
        _ = c₃ * g₁ ^ 2 / (4 * gbar1) := by rw [hsq]; field_simp [hgbar1.ne', hD₁]
    have hu_nn : 0 ≤ u := by
      dsimp [u]
      refine div_nonneg ?_ (Real.sqrt_nonneg _)
      nlinarith [hbBar_pos, hq]
    have herfc_u : TauCeti.Real.erfc u ≤ Real.exp (-u ^ 2) := erfc_le_exp_neg_sq hu_nn
    have hexp_comb : -c₃ * g₁ ^ 2 / (4 * gbar1) + bBar / q * aBar ^ 2 - u ^ 2 =
        -cBar ^ 2 / 2 := by
      have hneg : -c₃ * g₁ ^ 2 / (4 * gbar1) = -(bBar * (aBar - cBar) ^ 2) := by
        rw [neg_mul, neg_div, ← hbAC]
      have hu2 : u ^ 2 = (2 * bBar * aBar + q * cBar) ^ 2 / (2 * q) := by
        dsimp [u]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hneg, hu2]
      have hb_eq : bBar = (1 - q) / 2 := by dsimp [q]; ring
      rw [hb_eq]
      field_simp [hq.ne']
      ring
    have hI12_le : Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
        (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2) * TauCeti.Real.erfc u) ≤
        1 / √q := by
      have hstep1 : Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
          (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2) * TauCeti.Real.erfc u) ≤
          (1 / (2 * √q)) *
            (Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) * Real.exp (bBar / q * aBar ^ 2) *
              Real.exp (-u ^ 2)) := by
        have hfac : 0 ≤ Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
            (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2)) := by positivity
        calc Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
              (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2) * TauCeti.Real.erfc u)
            = (Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
                (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2))) * TauCeti.Real.erfc u := by ring
          _ ≤ (Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
                (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2))) * Real.exp (-u ^ 2) :=
              mul_le_mul_of_nonneg_left herfc_u hfac
          _ = (1 / (2 * √q)) *
                (Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) * Real.exp (bBar / q * aBar ^ 2) *
                  Real.exp (-u ^ 2)) := by ring
      have hstep2 : Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) * Real.exp (bBar / q * aBar ^ 2) *
          Real.exp (-u ^ 2) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_add,
          show -c₃ * g₁ ^ 2 / (4 * gbar1) + bBar / q * aBar ^ 2 + -u ^ 2 =
            -c₃ * g₁ ^ 2 / (4 * gbar1) + bBar / q * aBar ^ 2 - u ^ 2 by ring,
          hexp_comb]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg cBar])
      have hq_nn : 0 ≤ 1 / √q := by positivity
      calc Real.exp (-c₃ * g₁ ^ 2 / (4 * gbar1)) *
            (1 / (2 * √q) * Real.exp (bBar / q * aBar ^ 2) * TauCeti.Real.erfc u)
          ≤ (1 / (2 * √q)) * 1 :=
            le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by positivity))
        _ = (1 / 2) * (1 / √q) := by ring
        _ ≤ 1 / √q := by linarith
    have htail_le : 1 - (1 / 2) * TauCeti.Real.erfc (-cBar / √2) ≤ 1 := by
      linarith [TauCeti.Real.erfc_pos (-cBar / √2)]
    dsimp [dom]
    have hpos_exp : 0 ≤ (1 / √q) * Real.exp (E * g₁ ^ 2) := by positivity
    linarith [mul_add (1 / √q) 1 (Real.exp (E * g₁ ^ 2))]

/-- Unconditional 2D Gaussian MGF `f_{q,1}^{(lift)}(c₃, gbar1, γ) = 𝔼[exp(-c₃ fq1Bar)]` from
`(eq:plhrd15)`. -/
noncomputable def fq1Lift (c₃ gbar1 γ : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 γ)
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

theorem fq1Lift_def (c₃ gbar1 γ : ℝ) :
    fq1Lift c₃ gbar1 γ =
      ∫ p : ℝ × ℝ, Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 γ)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  unfold fq1Lift; rfl

/-- Fubini reduction of `fq1Lift c₃ gbar1 γ` to one-dimensional Gaussian integrals over `(0, ∞)`
and `(-∞, 0]`, matching `(eq:plhrd15)`. -/
theorem fq1Lift_eq_add_setIntegral {c₃ gbar1 γ : ℝ} (hc₃ : 0 < c₃)
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1)
    (hb : 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1)
    (hquad : 0 < 1 + 4 * γ * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * γ - c₃ ^ 2) :
    fq1Lift c₃ gbar1 γ =
      (∫ g₁ in Ioi 0, gaussianPDFReal 0 1 g₁ * fq1HatLiftPos c₃ g₁ gbar1 γ) +
        (∫ g₁ in Iic 0, gaussianPDFReal 0 1 g₁ * fq1HatLiftNeg c₃ g₁ gbar1 γ) := by
  have hint_prod := integrable_exp_fq1Bar_prod hc₃ hgbar1 hden hb hquad
  rw [fq1Lift_def, integral_prod _ hint_prod]
  let inner : ℝ → ℝ := fun g₁ ↦
    ∫ h₂ : ℝ, Real.exp (-c₃ * fq1Bar g₁ h₂ gbar1 γ) ∂(gaussianReal 0 1)
  have hinner_int : Integrable inner (gaussianReal 0 1) := hint_prod.integral_prod_left
  have hpdf_int : Integrable (fun g₁ : ℝ ↦ gaussianPDFReal 0 1 g₁ * inner g₁) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hinner_int
    simpa [smul_eq_mul] using h
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  change ∫ g₁ : ℝ, gaussianPDFReal 0 1 g₁ * inner g₁ = _
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hpdf_int.integrableOn hpdf_int.integrableOn]
  have hpos : ∫ g₁ in Ioi (0 : ℝ), gaussianPDFReal 0 1 g₁ * inner g₁ =
      ∫ g₁ in Ioi (0 : ℝ), gaussianPDFReal 0 1 g₁ * fq1HatLiftPos c₃ g₁ gbar1 γ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun g₁ hg₁ ↦ ?_
    dsimp only [inner]
    rw [integral_exp_fq1Bar_of_pos hg₁ hgbar1 hden hb]
  have hneg : ∫ g₁ in Iic (0 : ℝ), gaussianPDFReal 0 1 g₁ * inner g₁ =
      ∫ g₁ in Iic (0 : ℝ), gaussianPDFReal 0 1 g₁ * fq1HatLiftNeg c₃ g₁ gbar1 γ := by
    refine setIntegral_congr_fun measurableSet_Iic fun g₁ hg₁ ↦ ?_
    dsimp only [inner]
    rw [integral_exp_fq1Bar_of_nonpos hg₁ hgbar1 hden hb]
  rw [hneg, hpos, add_comm]

/-- Uniform positive lower bound `(1 + c₃ / (2 gbar1))^(-1/2) ≤ fq1Lift c₃ gbar1 γ`. -/
theorem fq1Lift_ge_inv_sqrt {c₃ gbar1 γ : ℝ} (hc₃ : 0 < c₃)
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1)
    (hb : 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1)
    (hquad : 0 < 1 + 4 * γ * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * γ - c₃ ^ 2) :
    (1 + c₃ / (2 * gbar1)) ^ (-(1 / 2 : ℝ)) ≤ fq1Lift c₃ gbar1 γ := by
  have hint_prod := integrable_exp_fq1Bar_prod hc₃ hgbar1 hden hb hquad
  let low : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-c₃ * p.1 ^ 2 / (4 * gbar1))
  have hlow_int : Integrable low ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hc : -c₃ / (4 * gbar1) < 1 / 2 :=
      lt_trans (div_neg_of_neg_of_pos (by linarith) (by positivity)) (by norm_num)
    exact ((integrable_exp_mul_sq_gaussianReal hc).comp_fst (gaussianReal 0 1)).congr
      (Eventually.of_forall fun p ↦ by dsimp [low]; ring_nf)
  have hlow_le : ∀ p : ℝ × ℝ, low p ≤ Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 γ) := fun p ↦ by
    dsimp [low]; rw [Real.exp_le_exp]
    have hfq_le : fq1Bar p.1 p.2 gbar1 γ ≤ p.1 ^ 2 / (4 * gbar1) := by
      rw [fq1Bar_def]
      have hsub : 0 ≤ relu (p.1 - 2 * p.2 * gbar1) ^ 2 / (4 * gbar1 * (1 + 4 * γ * gbar1)) :=
        div_nonneg (sq_nonneg _) (by positivity)
      split_ifs
      · exact le_trans (min_le_left _ _) (div_nonneg (sq_nonneg _) (by positivity))
      · linarith
    have hmul : -c₃ * (p.1 ^ 2 / (4 * gbar1)) ≤ -c₃ * fq1Bar p.1 p.2 gbar1 γ := by nlinarith
    linarith [show -c₃ * p.1 ^ 2 / (4 * gbar1) = -c₃ * (p.1 ^ 2 / (4 * gbar1)) by ring]
  have hmono := integral_mono hlow_int hint_prod hlow_le
  have hlow_val : ∫ p : ℝ × ℝ, low p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (1 + c₃ / (2 * gbar1)) ^ (-(1 / 2 : ℝ)) := by
    rw [integral_prod _ hlow_int]; simp only [low, integral_const, probReal_univ, one_smul]
    have ht : 2 * (1 : ℝ) * (-c₃ / (4 * gbar1)) < 1 :=
      by linarith [div_neg_of_neg_of_pos (by linarith : -c₃ < 0) (by positivity : 0 < 4 * gbar1)]
    have hmgf := TauCeti.Probability.mgf_mul_sq_gaussianReal ht
    simp only [ProbabilityTheory.mgf, one_mul] at hmgf
    rw [show (fun x : ℝ ↦ Real.exp (-c₃ * x ^ 2 / (4 * gbar1))) =
      fun x : ℝ ↦ Real.exp (-c₃ / (4 * gbar1) * x ^ 2) by ext x; ring_nf, hmgf]
    congr 1; · field_simp [hgbar1.ne']; ring
    · ring
  rw [fq1Lift_def]; exact hlow_val ▸ hmono

/-- Strict positivity `0 < fq1Lift c₃ gbar1 γ` under the 1D and 2D integrability conditions. -/
theorem fq1Lift_pos {c₃ gbar1 γ : ℝ} (hc₃ : 0 < c₃)
    (hgbar1 : 0 < gbar1) (hden : 0 < 1 + 4 * γ * gbar1)
    (hb : 2 * (c₃ * gbar1 / (1 + 4 * γ * gbar1)) < 1)
    (hquad : 0 < 1 + 4 * γ * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * γ - c₃ ^ 2) :
    0 < fq1Lift c₃ gbar1 γ :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _)
    (fq1Lift_ge_inv_sqrt hc₃ hgbar1 hden hb hquad)

/-- Upper bound `fq1Lift c₃ gbar1 c₃ ≤ 2 ^ (1 / 2 : ℝ)` at `γ = c₃` for `c₃ > 0`, `gbar1 > 0`. -/
theorem fq1Lift_self_le_sqrt_two {c₃ gbar1 : ℝ} (hc₃ : 0 < c₃) (hgbar1 : 0 < gbar1) :
    fq1Lift c₃ gbar1 c₃ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
  have hden : 0 < 1 + 4 * c₃ * gbar1 := by positivity
  have hb : 2 * (c₃ * gbar1 / (1 + 4 * c₃ * gbar1)) < 1 := by
    rw [← mul_div_assoc, div_lt_one hden]
    linarith [mul_pos hc₃ hgbar1]
  have hquad : 0 < 1 + 4 * c₃ * gbar1 - 2 * c₃ * gbar1 + 2 * c₃ * c₃ - c₃ ^ 2 := by
    nlinarith [mul_pos hc₃ hgbar1, sq_nonneg c₃]
  have hint1 := integrable_exp_fq1Bar_prod hc₃ hgbar1 hden hb hquad
  have hdom1 := (integrable_exp_mul_sq_div_four_gaussianReal one_pos
    (by norm_num : (1 : ℝ) / 2 < 1)).comp_snd (gaussianReal 0 1)
  have hp_le : ∀ p : ℝ × ℝ,
      Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 c₃) ≤ Real.exp (1 * p.2 ^ 2 / (4 * 1)) := by
    intro p
    rw [Real.exp_le_exp]
    obtain ⟨z₀, hz₀⟩ := exists_fq1InnerObj_eq_fq1Bar (g₁ := p.1) (h₂ := p.2) hgbar1 hden
    rw [← hz₀]
    have h1 : 0 ≤ (p.1 - z₀) ^ 2 / (4 * gbar1) := div_nonneg (sq_nonneg _) (by positivity)
    have h2 : 0 ≤ c₃ * (relu z₀ + p.2 / (2 * c₃)) ^ 2 := mul_nonneg hc₃.le (sq_nonneg _)
    have h3 : c₃ * (relu z₀ + p.2 / (2 * c₃)) ^ 2 =
        c₃ * relu z₀ ^ 2 + relu z₀ * p.2 + p.2 ^ 2 / (4 * c₃) := by
      field_simp [hc₃.ne']; ring
    have hlow : -(p.2 ^ 2 / (4 * c₃)) ≤ fq1InnerObj p.1 p.2 gbar1 c₃ z₀ := by
      rw [fq1InnerObj_def]; linarith
    have hm := mul_le_mul_of_nonpos_left hlow (neg_nonpos.mpr hc₃.le)
    have hcan : -c₃ * -(p.2 ^ 2 / (4 * c₃)) = 1 * p.2 ^ 2 / (4 * 1) := by
      field_simp [hc₃.ne']
    linarith
  rw [fq1Lift_def]
  calc ∫ p : ℝ × ℝ, Real.exp (-c₃ * fq1Bar p.1 p.2 gbar1 c₃)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      ≤ ∫ p : ℝ × ℝ, Real.exp (1 * p.2 ^ 2 / (4 * 1))
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := integral_mono hint1 hdom1 hp_le
    _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [MeasureTheory.integral_prod _ hdom1]
        simp only [integral_exp_mul_sq_div_four_gaussianReal one_pos
            (by norm_num : (1 : ℝ) / 2 < 1),
          integral_const, probReal_univ, one_smul]
        rw [show (1 : ℝ) - 1 / (2 * 1) = 2⁻¹ by norm_num, Real.inv_rpow two_pos.le,
          Real.rpow_neg two_pos.le, inv_inv]

/-- Product-Gaussian Fubini factorization of `∏ i : Fin m₁, F (p.1 i, p.2 i)` on
`N(0, I_{m₁}) ⊗ N(0, I_{m₁})`. -/
theorem integrable_and_integral_prod_pi_2d (m₁ : ℕ) {F : ℝ × ℝ → ℝ}
    (hF_nn : ∀ p, 0 ≤ F p) (hF_cont : Continuous F)
    (hF : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 1)))
    (hF_snd : ∀ x : ℝ, Integrable (fun y : ℝ ↦ F (x, y)) (gaussianReal 0 1)) :
    Integrable (fun p : (Fin m₁ → ℝ) × (Fin m₁ → ℝ) ↦ ∏ i : Fin m₁, F (p.1 i, p.2 i))
        ((Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1)) ∧
      (∫ p : (Fin m₁ → ℝ) × (Fin m₁ → ℝ), (∏ i : Fin m₁, F (p.1 i, p.2 i))
          ∂((Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1)) =
        (∫ p : ℝ × ℝ, F p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) ^ m₁) := by
  let μ₁ := Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1
  let P : (Fin m₁ → ℝ) × (Fin m₁ → ℝ) → ℝ := fun p ↦ ∏ i : Fin m₁, F (p.1 i, p.2 i)
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hinner : ∀ g₁ : Fin m₁ → ℝ,
      ∫ h₂ : Fin m₁ → ℝ, P (g₁, h₂) ∂μ₁ =
        ∏ i : Fin m₁, ∫ y : ℝ, F (g₁ i, y) ∂(gaussianReal 0 1) := fun g₁ ↦
    MeasureTheory.integral_fintype_prod_eq_prod (fun i y ↦ F (g₁ i, y))
  have hint : Integrable P (μ₁.prod μ₁) := by
    rw [MeasureTheory.integrable_prod_iff hP_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun g₁ ↦
      MeasureTheory.Integrable.fintype_prod (fun i ↦ hF_snd (g₁ i)), ?_⟩
    have hnorm : (fun g₁ : Fin m₁ → ℝ ↦ ∫ h₂, ‖P (g₁, h₂)‖ ∂μ₁) =
        fun g₁ ↦ ∏ i : Fin m₁, ∫ y : ℝ, F (g₁ i, y) ∂(gaussianReal 0 1) := by
      ext g₁
      have hnn : ∀ h₂, ‖P (g₁, h₂)‖ = P (g₁, h₂) := fun h₂ ↦
        Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hF_nn _)
      simp_rw [hnn, hinner g₁]
    rw [hnorm]
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦ hF.integral_prod_left
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_prod P hint]
  simp_rw [hinner]
  have hpow := MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin m₁)
    (fun x : ℝ ↦ ∫ y : ℝ, F (x, y) ∂(gaussianReal 0 1)) (μ := gaussianReal 0 1)
  rw [Fintype.card_fin] at hpow
  rw [hpow, ← MeasureTheory.integral_prod F hF]

/-- Four-block Fubini factorization of `FA G.2.2.1 * FB (G.1, G.2.2.2) * FC G.2.1` under
`gaussianDual2Measure m₀ m₁ m₂`. -/
theorem integrable_and_integral_prod_gaussianDual2 {m₀ m₁ m₂ : ℕ}
    {FA : (Fin m₀ → ℝ) → ℝ} {FB : (Fin m₁ → ℝ) × (Fin m₁ → ℝ) → ℝ} {FC : (Fin m₂ → ℝ) → ℝ}
    (hFA_nn : ∀ x, 0 ≤ FA x) (hFB_nn : ∀ p, 0 ≤ FB p) (hFC_nn : ∀ y, 0 ≤ FC y)
    (hFA_cont : Continuous FA) (hFB_cont : Continuous FB) (hFC_cont : Continuous FC)
    (hFA : Integrable FA (Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1))
    (hFB : Integrable FB
      ((Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1)))
    (hFB_snd : ∀ g₁ : Fin m₁ → ℝ,
      Integrable (fun h₂ : Fin m₁ → ℝ ↦ FB (g₁, h₂))
        (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1))
    (hFC : Integrable FC (Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1)) :
    Integrable (fun G : GaussianDual2 m₀ m₁ m₂ ↦ FA G.2.2.1 * FB (G.1, G.2.2.2) * FC G.2.1)
        (gaussianDual2Measure m₀ m₁ m₂) ∧
      (∫ G, FA G.2.2.1 * FB (G.1, G.2.2.2) * FC G.2.1 ∂(gaussianDual2Measure m₀ m₁ m₂) =
        (∫ h₁, FA h₁ ∂(Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1)) *
          (∫ p, FB p ∂((Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1))) *
          (∫ g₂, FC g₂ ∂(Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1))) := by
  let μ₀ := Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1
  let μ₁ := Measure.pi fun _ : Fin m₁ ↦ gaussianReal 0 1
  let μ₂ := Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1
  rw [gaussianDual2Measure_def]
  let fn : GaussianDual2 m₀ m₁ m₂ → ℝ := fun G ↦ FA G.2.2.1 * FB (G.1, G.2.2.2) * FC G.2.1
  have hfn_cont : Continuous fn := by dsimp [fn]; fun_prop
  have hinner_eq : ∀ g₁ : Fin m₁ → ℝ,
      ∫ q : (Fin m₂ → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ), fn (g₁, q) ∂(μ₂.prod (μ₀.prod μ₁)) =
        ((∫ g₂, FC g₂ ∂μ₂) * (∫ h₁, FA h₁ ∂μ₀)) * (∫ h₂, FB (g₁, h₂) ∂μ₁) := by
    intro g₁
    have hrew : (fun q : (Fin m₂ → ℝ) × (Fin m₀ → ℝ) × (Fin m₁ → ℝ) ↦ fn (g₁, q)) =
        fun q ↦ FC q.1 * (FA q.2.1 * FB (g₁, q.2.2)) := by ext q; dsimp [fn]; ring
    rw [hrew, MeasureTheory.integral_prod_mul (μ := μ₂) (ν := μ₀.prod μ₁) FC
      (fun r : (Fin m₀ → ℝ) × (Fin m₁ → ℝ) ↦ FA r.1 * FB (g₁, r.2)),
      MeasureTheory.integral_prod_mul (μ := μ₀) (ν := μ₁) FA (fun h₂ ↦ FB (g₁, h₂)), mul_assoc]
  have hint : Integrable fn (μ₁.prod (μ₂.prod (μ₀.prod μ₁))) := by
    rw [MeasureTheory.integrable_prod_iff hfn_cont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun g₁ ↦ ?_, ?_⟩
    · have h1 := hFC.mul_prod (hFA.mul_prod (hFB_snd g₁))
      exact h1.congr (Eventually.of_forall fun q ↦ by dsimp [fn]; ring)
    · have hnorm : (fun g₁ : Fin m₁ → ℝ ↦
          ∫ q, ‖fn (g₁, q)‖ ∂(μ₂.prod (μ₀.prod μ₁))) =
          fun g₁ ↦ ((∫ g₂, FC g₂ ∂μ₂) * (∫ h₁, FA h₁ ∂μ₀)) * (∫ h₂, FB (g₁, h₂) ∂μ₁) := by
        ext g₁
        have hnn : ∀ q, ‖fn (g₁, q)‖ = fn (g₁, q) := fun q ↦
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hFA_nn _) (hFB_nn _)) (hFC_nn _))
        simp_rw [hnn, hinner_eq g₁]
      rw [hnorm]
      exact hFB.integral_prod_left.const_mul _
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_prod fn hint]
  simp_rw [hinner_eq]
  rw [integral_const_mul, ← MeasureTheory.integral_prod FB hFB]
  ring

/-- Overflow coordinatewise lower-bound surrogate used outside the bounded norm box in the lifted
2-layer finite-`n` partition bound. -/
noncomputable def liftedOverflowLowerBound (c₃ r γ_sph M : ℝ) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) : ℝ :=
  let s := √(m₀ : ℝ);
  (-γ_sph * s - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * s)) +
    ((M - c₃ * r ^ 2) * s - (∑ i : Fin m₁, G.2.2.2 i ^ 2) / (4 * c₃ * s))

theorem liftedOverflowLowerBound_def (c₃ r γ_sph M : ℝ) {m₀ m₁ m₂ : ℕ}
    (G : GaussianDual2 m₀ m₁ m₂) :
    liftedOverflowLowerBound c₃ r γ_sph M G =
      (-γ_sph * √(m₀ : ℝ) - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * √(m₀ : ℝ))) +
        ((M - c₃ * r ^ 2) * √(m₀ : ℝ) - (∑ i : Fin m₁, G.2.2.2 i ^ 2) / (4 * c₃ * √(m₀ : ℝ))) := by
  unfold liftedOverflowLowerBound; rfl

/-- Exact factored Gaussian MGF of `liftedOverflowLowerBound` under `gaussianDual2Measure`. -/
theorem integral_exp_liftedOverflowLowerBound_eq {c₃ r γ_sph M : ℝ} {m₀ m₁ m₂ : ℕ}
    [NeZero m₀] (hc₃ : 0 < c₃) (hγ_sph : c₃ / 2 < γ_sph) :
    Integrable
        (fun G : GaussianDual2 m₀ m₁ m₂ ↦
          Real.exp (-c₃ * √(m₀ : ℝ) * liftedOverflowLowerBound c₃ r γ_sph M G))
        (gaussianDual2Measure m₀ m₁ m₂) ∧
      (∫ G, Real.exp (-c₃ * √(m₀ : ℝ) * liftedOverflowLowerBound c₃ r γ_sph M G)
          ∂(gaussianDual2Measure m₀ m₁ m₂) =
        Real.exp (-c₃ * (m₀ : ℝ) * (-γ_sph + (M - c₃ * r ^ 2))) *
          ((1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ))) ^ m₀ *
          ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ m₁) := by
  let s := √(m₀ : ℝ)
  have hm₀_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos m₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hm₀_pos
  let cConst := -c₃ * (m₀ : ℝ) * (-γ_sph + (M - c₃ * r ^ 2))
  let fA : ℝ → ℝ := fun h ↦ Real.exp (c₃ * h ^ 2 / (4 * γ_sph))
  let fB : ℝ × ℝ → ℝ := fun p ↦ Real.exp (1 * p.2 ^ 2 / (4 * 1))
  let FA : (Fin m₀ → ℝ) → ℝ := fun h₁ ↦ Real.exp cConst * ∏ a : Fin m₀, fA (h₁ a)
  let FB : (Fin m₁ → ℝ) × (Fin m₁ → ℝ) → ℝ := fun p ↦ ∏ i : Fin m₁, fB (p.1 i, p.2 i)
  let FC : (Fin m₂ → ℝ) → ℝ := fun _ ↦ 1
  have hrew : ∀ G : GaussianDual2 m₀ m₁ m₂,
      Real.exp (-c₃ * s * liftedOverflowLowerBound c₃ r γ_sph M G) =
        FA G.2.2.1 * FB (G.1, G.2.2.2) * FC G.2.1 := by
    intro G
    unfold liftedOverflowLowerBound
    have hγs : 0 < γ_sph := by linarith
    have hlin : -c₃ * s *
        ((-γ_sph * s - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * s)) +
          ((M - c₃ * r ^ 2) * s - (∑ i : Fin m₁, G.2.2.2 i ^ 2) / (4 * c₃ * s))) =
        (cConst + ∑ a : Fin m₀, c₃ * G.2.2.1 a ^ 2 / (4 * γ_sph)) +
          ∑ i : Fin m₁, 1 * G.2.2.2 i ^ 2 / (4 * 1) := by
      have hsc : -c₃ * s *
          ((-γ_sph * s - (∑ a : Fin m₀, G.2.2.1 a ^ 2) / (4 * γ_sph * s)) +
            ((M - c₃ * r ^ 2) * s - (∑ i : Fin m₁, G.2.2.2 i ^ 2) / (4 * c₃ * s))) =
          (cConst + (c₃ / (4 * γ_sph)) * ∑ a : Fin m₀, G.2.2.1 a ^ 2) +
            (1 / 4) * ∑ i : Fin m₁, G.2.2.2 i ^ 2 := by
        dsimp [cConst, s] at *
        field_simp [hs_pos.ne', hc₃.ne', hγs.ne']
        ring_nf; rw [Real.sq_sqrt hm₀_pos.le]; ring
      rw [hsc, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change Real.exp (-c₃ * s * _) = _
    rw [hlin, Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum]
    dsimp [FA, FB, FC, fA, fB]; ring
  have hfA_int := integrable_exp_mul_sq_div_four_gaussianReal hc₃ hγ_sph
  have hfB_1d := integrable_exp_mul_sq_div_four_gaussianReal one_pos (by norm_num : (1 : ℝ) / 2 < 1)
  have hfB_int : Integrable fB ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hfB_1d.comp_snd (gaussianReal 0 1)
  have hfB_cont : Continuous fB := by fun_prop
  obtain ⟨hFB_int, hFB_val⟩ := integrable_and_integral_prod_pi_2d m₁
    (fun _ ↦ (Real.exp_pos _).le) hfB_cont hfB_int (fun _ ↦ hfB_1d)
  obtain ⟨hint_all, hval_all⟩ := integrable_and_integral_prod_gaussianDual2
    (FA := FA) (FB := FB) (FC := FC)
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ zero_le_one)
    (by fun_prop) (by fun_prop) continuous_const
    ((MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ fA) fun _ ↦ hfA_int).const_mul _) hFB_int
    (fun _ ↦ MeasureTheory.Integrable.fintype_prod (f := fun _ ↦ fun y ↦ fB (0, y)) fun _ ↦ hfB_1d)
    (integrable_const 1)
  refine ⟨hint_all.congr (Eventually.of_forall fun G ↦ (hrew G).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hrew), hval_all]
  have hIA : ∫ h₁, FA h₁ ∂(Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 1) =
      Real.exp cConst * ((1 - c₃ / (2 * γ_sph)) ^ (-(1 / 2 : ℝ))) ^ m₀ := by
    dsimp [FA]
    rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_pow fA, Fintype.card_fin]
    exact congrArg (Real.exp cConst * · ^ m₀)
      (integral_exp_mul_sq_div_four_gaussianReal hc₃ hγ_sph)
  have hIB : ∫ p : ℝ × ℝ, fB p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [MeasureTheory.integral_prod fB hfB_int]
    simp only [fB, integral_exp_mul_sq_div_four_gaussianReal one_pos
      (by norm_num : (1 : ℝ) / 2 < 1), integral_const, probReal_univ, one_smul]
    rw [show (1 : ℝ) - 1 / (2 * 1) = 2⁻¹ by norm_num, Real.inv_rpow two_pos.le,
      Real.rpow_neg two_pos.le, inv_inv]
  have hIC : ∫ g₂, FC g₂ ∂(Measure.pi fun _ : Fin m₂ ↦ gaussianReal 0 1) = 1 := by
    dsimp only [FC]; rw [integral_const, probReal_univ, one_smul]
  rw [hIA, hFB_val, hIB, hIC]
  dsimp [cConst]; ring

/-- Midpoint square-root variational parameter `((k + 1 / 2) δ) / 2` on a uniform grid of step `δ`.
-/
noncomputable def gridGamma (δ : ℝ) {N : ℕ} (k : Fin N) : ℝ :=
  ((k.val : ℝ) + 1 / 2) * δ / 2

/-- Strict positivity `0 < gridGamma δ k` for `δ > 0`. -/
theorem gridGamma_pos {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (k : Fin N) : 0 < gridGamma δ k := by
  unfold gridGamma; positivity

/-- Midpoint-secant lower approximation on `[0, N δ]`: for every `u ∈ [0, N δ]`, some grid point
`gridGamma δ k` satisfies `gridGamma δ k + u² / (4 gridGamma δ k) - δ / 4 ≤ u`. -/
theorem exists_gridGamma_secant_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ} [NeZero N]
    {u : ℝ} (hu0 : 0 ≤ u) (huN : u ≤ (N : ℝ) * δ) :
    ∃ k : Fin N, gridGamma δ k + u ^ 2 / (4 * gridGamma δ k) - δ / 4 ≤ u := by
  have hex_k : ∃ k : Fin N, |2 * gridGamma δ k - u| ≤ δ / 2 := by
    rcases huN.eq_or_lt with rfl | hlt
    · refine ⟨⟨N - 1, Nat.sub_lt (NeZero.pos N) one_pos⟩, ?_⟩
      unfold gridGamma
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (NeZero.pos N), Nat.cast_one]
      rw [hN1, show 2 * (((N : ℝ) - 1 + 1 / 2) * δ / 2) - (N : ℝ) * δ = -(δ / 2) by ring,
        abs_neg, abs_of_pos (half_pos hδ)]
    · let q := ⌊u / δ⌋₊
      have hq_lt : q < N := Nat.floor_lt (div_nonneg hu0 hδ.le) |>.mpr ((div_lt_iff₀ hδ).mpr hlt)
      refine ⟨⟨q, hq_lt⟩, ?_⟩
      have hlo : (q : ℝ) * δ ≤ u := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hu0 hδ.le))
      have hhi : u ≤ ((q : ℝ) + 1) * δ :=
        (div_le_iff₀ hδ).mp (Nat.lt_floor_add_one (u / δ)).le
      unfold gridGamma; rw [abs_le]; constructor <;> linarith
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨k, ?_⟩
  have hγ_pos : 0 < gridGamma δ k := gridGamma_pos hδ k
  have h4γ : δ ≤ 4 * gridGamma δ k := by
    unfold gridGamma; nlinarith [Nat.cast_nonneg (α := ℝ) k.val]
  have hsq : (2 * gridGamma δ k - u) ^ 2 ≤ δ ^ 2 / 4 :=
    by nlinarith [abs_nonneg (2 * gridGamma δ k - u), sq_abs (2 * gridGamma δ k - u)]
  have hident : gridGamma δ k + u ^ 2 / (4 * gridGamma δ k) - u =
      (2 * gridGamma δ k - u) ^ 2 / (4 * gridGamma δ k) := by field_simp [hγ_pos.ne']; ring
  have hdiv : (2 * gridGamma δ k - u) ^ 2 / (4 * gridGamma δ k) ≤ δ / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

end

end Papers.arxiv_2412_19677
