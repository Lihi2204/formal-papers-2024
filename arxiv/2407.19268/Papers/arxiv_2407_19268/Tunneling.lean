module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, Manabendra
   Sharma, Maxim Yu Khlopov, "Quantum Gravity Corrections to Hawking Radiation via GUP",
   arXiv:2407.19268 (v1), https://arxiv.org/abs/2407.19268. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19268.Defs
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.HalfResidue

/-!
# Parikh-Wilczek Quantum Tunneling and Contour Residue Analysis

Formalizes the Parikh-Wilczek null-geodesic tunneling derivation across the GUP-deformed
Schwarzschild outer event horizon under standard Lean axioms
(`main.tex`, Section `\ref{2}`, lines 141--196):

1. Complexification of the outgoing radial null velocity `complexRadialOutgoingVel`, analyticity
   at `outerHorizon`, simple-pole limit, and residue via
   `TauCeti.Contour.residue_eq_of_tendsto_sub_mul`.
2. Tunneling shell endpoints `shellIn` and `shellOut` (correcting the repeated `r_{in}` label
   in line 161), Laurent splitting with regular part `complexRadialVelReg`, vanishing Cauchy
   principal value via `TauCeti.Contour.hasCauchyPV_realSegment_diameter`, and semicircle limits.
3. Frequency (`ω`) integration via `hasDerivAt_entropyPrimitive`, deriving
   `Gamma = exp (Delta S_BH)` and the exact factor-of-2 discrepancy with `imActionPaper` and
   `tunnelingProbPaper`.
4. First-order expansion of `-deltaSBH` and `2 * imActionCorrected` at `ω = 0`, establishing
   `hawkingTemp` and the factor-of-2 relation to `hawkingTempPaper`.

## Main declarations

* `Papers.«arxiv-2407.19268».complexRadialOutgoingVel`,
  `Papers.«arxiv-2407.19268».radialVelResidue`,
  `Papers.«arxiv-2407.19268».hasDerivAt_complexRadialOutgoingVel_outerHorizon`,
  `Papers.«arxiv-2407.19268».tendsto_sub_mul_complexRadialOutgoingVel_inv`,
  `Papers.«arxiv-2407.19268».residue_complexRadialOutgoingVel_inv`.
* `Papers.«arxiv-2407.19268».shellIn`, `Papers.«arxiv-2407.19268».shellOut`,
  `Papers.«arxiv-2407.19268».complexRadialVelReg`,
  `Papers.«arxiv-2407.19268».integral_upperSemicircle_principal`,
  `Papers.«arxiv-2407.19268».integral_lowerSemicircle_principal`,
  `Papers.«arxiv-2407.19268».hasCauchyPV_realSegment_principal`,
  `Papers.«arxiv-2407.19268».hasCauchyPV_realSegment_complexRadialOutgoingVel_inv`,
  `Papers.«arxiv-2407.19268».tendsto_im_integral_upperSemicircle_complexRadialOutgoingVel_inv`,
  `Papers.«arxiv-2407.19268».tendsto_im_halfContour_complexRadialOutgoingVel_inv`.
* `Papers.«arxiv-2407.19268».integral_radialVelResidue_eq_imActionCorrected`,
  `Papers.«arxiv-2407.19268».exp_neg_two_mul_integral_eq_exp_deltaSBH`.
* `Papers.«arxiv-2407.19268».hasDerivAt_two_mul_imActionCorrected`,
  `Papers.«arxiv-2407.19268».hasDerivAt_neg_deltaSBH`,
  `Papers.«arxiv-2407.19268».neg_deltaSBH_sub_div_isLittleO`.

## Source correspondence

* `main.tex` (`arXiv:2407.19268v1`), Section `\ref{2}`:
  lines 142--162 (`complexRadialOutgoingVel`, `shellIn`, `shellOut`), lines 167--192
  (`\label{proba}`, `\label{Im}`, `\label{final}`), and lines 193--196 (`\label{haw}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2407_19268

/-! ### 1. Complexification and Simple-Pole Residue at the Outer Horizon -/

/-- Complexified outgoing radial null coordinate velocity in Painlevé-Gullstrand coordinates:
`1 - sqrt (2 m / z - alpha / (4 z^2))`. -/
def complexRadialOutgoingVel (m alpha : ℝ) (z : ℂ) : ℂ :=
  1 - Complex.sqrt (2 * (m : ℂ) / z - (alpha : ℂ) / (4 * z ^ 2))

/-- Definitional equation for `complexRadialOutgoingVel`. -/
theorem complexRadialOutgoingVel_def (m alpha : ℝ) (z : ℂ) :
    complexRadialOutgoingVel m alpha z =
      1 - Complex.sqrt (2 * (m : ℂ) / z - (alpha : ℂ) / (4 * z ^ 2)) := by rfl

private def complexRadialRadicand (m alpha : ℝ) (z : ℂ) : ℂ :=
  2 * (m : ℂ) / z - (alpha : ℂ) / (4 * z ^ 2)

private theorem complexRadialRadicand_ofReal (m alpha r : ℝ) :
    complexRadialRadicand m alpha (r : ℂ) = ((2 * m / r - alpha / (4 * r ^ 2) : ℝ) : ℂ) := by
  simp only [complexRadialRadicand]; push_cast; rfl

private theorem complexRadialRadicand_outerHorizon {m alpha : ℝ} (hm : 0 < m)
    (h : alpha ≤ 4 * m ^ 2) :
    complexRadialRadicand m alpha (outerHorizon m alpha : ℂ) = 1 := by
  rw [complexRadialRadicand_ofReal, ← one_sub_gupLapse_eq, gupLapse_outerHorizon hm h, sub_zero,
    Complex.ofReal_one]

/-- Along the real axis wherever `0 ≤ 2 m / r - alpha / (4 r^2)`, `complexRadialOutgoingVel`
agrees with the real outgoing radial null velocity `radialOutgoingVel`. -/
theorem complexRadialOutgoingVel_ofReal_eq {m alpha r : ℝ}
    (h : 0 ≤ 2 * m / r - alpha / (4 * r ^ 2)) :
    complexRadialOutgoingVel m alpha (r : ℂ) = (radialOutgoingVel m alpha r : ℂ) := by
  set x : ℝ := 2 * m / r - alpha / (4 * r ^ 2)
  have hsq : Complex.sqrt (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
    rw [Complex.sqrt_eq_real_add_ite,
      show ‖(x : ℂ)‖ = x by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h],
      Complex.ofReal_re, show (x + x) / 2 = x by ring, show (x - x) / 2 = 0 by ring,
      Real.sqrt_zero]; simp
  rw [complexRadialOutgoingVel_def, radialOutgoingVel_def]
  change 1 - Complex.sqrt (complexRadialRadicand m alpha (r : ℂ)) = _
  rw [complexRadialRadicand_ofReal m alpha r, hsq]; push_cast; rfl

/-- Exterior and near-horizon real agreement: for `0 < m`, `0 < r`, and `alpha / (8 m) < r`,
`complexRadialOutgoingVel m alpha r` agrees with `radialOutgoingVel m alpha r`. -/
theorem complexRadialOutgoingVel_ofReal_eq_of_gt {m alpha r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hgt : alpha / (8 * m) < r) :
    complexRadialOutgoingVel m alpha (r : ℂ) = (radialOutgoingVel m alpha r : ℂ) :=
  complexRadialOutgoingVel_ofReal_eq
    (by rw [← one_sub_gupLapse_eq]; exact (one_sub_gupLapse_pos_of_gt hm hr hgt).le)

/-- The complexified outgoing radial velocity vanishes at `(outerHorizon m alpha : ℂ)` when
`0 < m` and `alpha ≤ 4 m^2`. -/
theorem complexRadialOutgoingVel_outerHorizon {m alpha : ℝ} (hm : 0 < m)
    (h : alpha ≤ 4 * m ^ 2) :
    complexRadialOutgoingVel m alpha (outerHorizon m alpha : ℂ) = 0 := by
  rw [complexRadialOutgoingVel_def]
  change 1 - Complex.sqrt (complexRadialRadicand m alpha (outerHorizon m alpha : ℂ)) = 0
  rw [complexRadialRadicand_outerHorizon hm h, Complex.sqrt_one, sub_self]

/-- Simple-pole residue `2 * r_+^2 / sqrt (4 m^2 - alpha)` of
`(complexRadialOutgoingVel m alpha)⁻¹` at the outer horizon `r_+ = outerHorizon m alpha`. -/
def radialVelResidue (m alpha : ℝ) : ℝ :=
  2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha)

/-- Definitional equation for `radialVelResidue`. -/
theorem radialVelResidue_def (m alpha : ℝ) :
    radialVelResidue m alpha =
      2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha) := by rfl

/-- Positivity of `radialVelResidue m alpha` for `0 < m` and `alpha < 4 m^2`. -/
theorem radialVelResidue_pos {m alpha : ℝ} (hm : 0 < m) (h : alpha < 4 * m ^ 2) :
    0 < radialVelResidue m alpha :=
  div_pos (mul_pos two_pos (sq_pos_of_pos (outerHorizon_pos hm alpha)))
    (Real.sqrt_pos.mpr (sub_pos.mpr h))

/-- Explicit square-root form of `radialVelResidue m alpha`:
`(2 m + sqrt (4 m^2 - alpha))^2 / (2 sqrt (4 m^2 - alpha))`. -/
theorem radialVelResidue_eq_sum_sq_div (m alpha : ℝ) :
    radialVelResidue m alpha =
      (2 * m + Real.sqrt (4 * m ^ 2 - alpha)) ^ 2 / (2 * Real.sqrt (4 * m ^ 2 - alpha)) := by
  rw [radialVelResidue_def, outerHorizon_def]; ring

private theorem radialVelResidue_inv_eq_half_deriv_gupLapse {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    (radialVelResidue m alpha)⁻¹ =
      (2 * m / outerHorizon m alpha ^ 2 - alpha / (2 * outerHorizon m alpha ^ 3)) / 2 := by
  have hs : Real.sqrt (4 * m ^ 2 - alpha) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr h)).ne'
  have hden : 2 * m + Real.sqrt (4 * m ^ 2 - alpha) ≠ 0 := by
    linarith [Real.sqrt_pos.mpr (sub_pos.mpr h)]
  rw [deriv_gupLapse_outerHorizon hm h.le, radialVelResidue_eq_sum_sq_div]
  field_simp [hs, hden]; norm_num

private theorem analyticAt_complexRadialRadicand {m alpha : ℝ} {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (complexRadialRadicand m alpha) z := by
  unfold complexRadialRadicand
  exact (analyticAt_const.div analyticAt_id hz).sub
    (analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)))

private theorem hasDerivAt_complexRadialRadicand {m alpha : ℝ} {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (complexRadialRadicand m alpha)
      (-(2 * (m : ℂ) / z ^ 2 - (alpha : ℂ) / (2 * z ^ 3))) z := by
  have h1 := (hasDerivAt_inv hz).const_mul (2 * (m : ℂ))
  have h2 := ((by simpa using hasDerivAt_pow 2 z : HasDerivAt (fun w : ℂ ↦ w ^ 2)
    (2 * z * 1) z).inv (pow_ne_zero 2 hz)).const_mul ((alpha : ℂ) / 4)
  refine ((h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
    dsimp only [Pi.sub_apply, Pi.inv_apply, complexRadialRadicand]; ring)).congr_deriv ?_
  field_simp [hz]; ring

/-- `complexRadialOutgoingVel m alpha` is analytic at `(outerHorizon m alpha : ℂ)` when `0 < m`
and `alpha ≤ 4 m^2`. -/
theorem analyticAt_complexRadialOutgoingVel_outerHorizon {m alpha : ℝ} (hm : 0 < m)
    (h : alpha ≤ 4 * m ^ 2) :
    AnalyticAt ℂ (complexRadialOutgoingVel m alpha) (outerHorizon m alpha : ℂ) := by
  set z₀ : ℂ := (outerHorizon m alpha : ℂ)
  have hz₀ : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (outerHorizon_pos hm alpha).ne'
  have hcp := (analyticAt_complexRadialRadicand (m := m) (alpha := alpha) hz₀).cpow
    (analyticAt_const (v := (2⁻¹ : ℂ)))
    (by rw [complexRadialRadicand_outerHorizon hm h]; exact Complex.one_mem_slitPlane)
  rw [show complexRadialOutgoingVel m alpha =
      fun w : ℂ ↦ 1 - Complex.sqrt (complexRadialRadicand m alpha w) from funext fun _ ↦ rfl]
  exact analyticAt_const.sub (by simpa [Complex.sqrt] using hcp)

/-- Complex derivative of `complexRadialOutgoingVel m alpha` at `(outerHorizon m alpha : ℂ)`. -/
theorem hasDerivAt_complexRadialOutgoingVel_outerHorizon {m alpha : ℝ} (hm : 0 < m)
    (h : alpha ≤ 4 * m ^ 2) :
    HasDerivAt (complexRadialOutgoingVel m alpha)
      (((2 * m / outerHorizon m alpha ^ 2 - alpha / (2 * outerHorizon m alpha ^ 3)) / 2 : ℝ) :
        ℂ) (outerHorizon m alpha : ℂ) := by
  set z₀ : ℂ := (outerHorizon m alpha : ℂ)
  have hz₀ : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (outerHorizon_pos hm alpha).ne'
  have hsqrt : HasDerivAt Complex.sqrt ((1 : ℂ) ^ (-1 / 2 : ℂ) / 2)
      (complexRadialRadicand m alpha z₀) := by
    rw [complexRadialRadicand_outerHorizon hm h]
    exact Complex.hasDerivAt_sqrt Complex.one_mem_slitPlane
  have hcomp := (hasDerivAt_const z₀ (1 : ℂ)).sub
    (hsqrt.comp z₀ (hasDerivAt_complexRadialRadicand (m := m) (alpha := alpha) hz₀))
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [Complex.one_cpow]; push_cast; ring

/-- Simplified derivative of `complexRadialOutgoingVel m alpha` at `(outerHorizon m alpha : ℂ)`
for `0 < m` and `alpha < 4 m^2`, matching `(radialVelResidue m alpha)⁻¹`. -/
theorem hasDerivAt_complexRadialOutgoingVel_outerHorizon_eq {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    HasDerivAt (complexRadialOutgoingVel m alpha)
      ((radialVelResidue m alpha : ℂ)⁻¹) (outerHorizon m alpha : ℂ) := by
  refine (hasDerivAt_complexRadialOutgoingVel_outerHorizon hm h.le).congr_deriv ?_
  rw [← Complex.ofReal_inv, radialVelResidue_inv_eq_half_deriv_gupLapse hm h]

/-- Explicit square-root derivative of `complexRadialOutgoingVel m alpha` at
`(outerHorizon m alpha : ℂ)`:
`2 * sqrt (4 m^2 - alpha) / (2 m + sqrt (4 m^2 - alpha))^2`. -/
theorem hasDerivAt_complexRadialOutgoingVel_outerHorizon_sqrt {m alpha : ℝ} (hm : 0 < m)
    (h : alpha ≤ 4 * m ^ 2) :
    HasDerivAt (complexRadialOutgoingVel m alpha)
      ((2 * Real.sqrt (4 * m ^ 2 - alpha) /
        (2 * m + Real.sqrt (4 * m ^ 2 - alpha)) ^ 2 : ℝ) : ℂ)
      (outerHorizon m alpha : ℂ) := by
  refine (hasDerivAt_complexRadialOutgoingVel_outerHorizon hm h).congr_deriv ?_
  rw [deriv_gupLapse_outerHorizon hm h]; congr 1; ring

/-- Punctured-neighborhood simple-pole limit:
`(z - z₀) * (complexRadialOutgoingVel m alpha z)⁻¹ → 2 * r_+^2 / sqrt (4 m^2 - alpha)` as
`z → z₀`. -/
theorem tendsto_sub_mul_complexRadialOutgoingVel_inv {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    Tendsto
      (fun z : ℂ ↦
        (z - (outerHorizon m alpha : ℂ)) * (complexRadialOutgoingVel m alpha z)⁻¹)
      (𝓝[≠] (outerHorizon m alpha : ℂ))
      (𝓝 ((2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha) : ℝ) : ℂ)) := by
  set z₀ : ℂ := (outerHorizon m alpha : ℂ)
  have hslope : Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ * (complexRadialOutgoingVel m alpha z - 0))
      (𝓝[≠] z₀) (𝓝 ((radialVelResidue m alpha : ℂ)⁻¹)) := by
    refine ((hasDerivAt_iff_tendsto_slope).mp
      (hasDerivAt_complexRadialOutgoingVel_outerHorizon_eq hm h)).congr fun z ↦ ?_
    rw [slope_def_field, show z₀ = (outerHorizon m alpha : ℂ) from rfl,
      complexRadialOutgoingVel_outerHorizon hm h.le, sub_zero, div_eq_inv_mul]
  have hinv :=
    hslope.inv₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (radialVelResidue_pos hm h).ne'))
  rw [inv_inv] at hinv
  refine hinv.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [sub_zero, mul_inv, inv_inv, mul_comm]

/-- Meromorphy of `(complexRadialOutgoingVel m alpha ·)⁻¹` at `(outerHorizon m alpha : ℂ)` for
`0 < m` and `alpha < 4 m^2`. -/
theorem meromorphicAt_complexRadialOutgoingVel_inv {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    MeromorphicAt (fun z : ℂ ↦ (complexRadialOutgoingVel m alpha z)⁻¹)
      (outerHorizon m alpha : ℂ) := by
  set z₀ : ℂ := (outerHorizon m alpha : ℂ)
  have hdiff_nhds : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (complexRadialOutgoingVel m alpha) z :=
    ((analyticAt_complexRadialOutgoingVel_outerHorizon hm h.le).eventually_analyticAt).mono
      fun _ hz ↦ hz.differentiableAt
  have hlim := tendsto_sub_mul_complexRadialOutgoingVel_inv hm h
  have hres_ne :
      ((2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (radialVelResidue_pos hm h).ne'
  have hdiff_inv : ∀ᶠ z in 𝓝[≠] z₀,
      DifferentiableAt ℂ (fun w : ℂ ↦ (complexRadialOutgoingVel m alpha w)⁻¹) z := by
    filter_upwards [nhdsWithin_le_nhds hdiff_nhds, hlim.eventually_ne hres_ne] with z hzd hzp
    exact hzd.inv fun h0 ↦ hzp (by simp [h0])
  exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff_inv hlim

/-- Simple-pole residue of `(complexRadialOutgoingVel m alpha ·)⁻¹` at
`(outerHorizon m alpha : ℂ)`: `Res_{r_+} (1 / rdot_+) = 2 * r_+^2 / sqrt (4 m^2 - alpha)`. -/
theorem residue_complexRadialOutgoingVel_inv {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    TauCeti.Contour.residue (fun z : ℂ ↦ (complexRadialOutgoingVel m alpha z)⁻¹)
        (outerHorizon m alpha : ℂ) =
      ((2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha) : ℝ) : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicAt_complexRadialOutgoingVel_inv hm h)
    (tendsto_sub_mul_complexRadialOutgoingVel_inv hm h)

/-! ### 2. Half-Contour Principal-Value Deformation around the Outer Horizon -/

/-- Inner endpoint of the tunneling shell (`r_in = r_outer(M) - zeta`). -/
def shellIn (M alpha zeta : ℝ) : ℝ := outerHorizon M alpha - zeta

/-- Definitional equation for `shellIn`. -/
theorem shellIn_def (M alpha zeta : ℝ) :
    shellIn M alpha zeta = outerHorizon M alpha - zeta := by rfl

/-- Outer endpoint of the tunneling shell (`r_out = r_outer(M - omega) + zeta`, correcting the
repeated `r_in` label typo in the tunneling endpoint definitions). -/
def shellOut (M alpha omega zeta : ℝ) : ℝ := outerHorizon (M - omega) alpha + zeta

/-- Definitional equation for `shellOut`. -/
theorem shellOut_def (M alpha omega zeta : ℝ) :
    shellOut M alpha omega zeta = outerHorizon (M - omega) alpha + zeta := by rfl

/-- At `omega = 0`, `shellIn` and `shellOut` form a symmetric interval centered at
`outerHorizon M alpha`. -/
theorem shellIn_add_shellOut_zero_omega (M alpha zeta : ℝ) :
    shellIn M alpha zeta + shellOut M alpha 0 zeta = 2 * outerHorizon M alpha := by
  rw [shellIn_def, shellOut_def, sub_zero]; ring

/-- `outerHorizon m alpha` is strictly increasing in mass `m` for `0 < m₁ < m₂` and
`alpha < 4 m₁^2`. -/
theorem outerHorizon_strictMono_mass {m₁ m₂ alpha : ℝ} (hm₁ : 0 < m₁) (hm : m₁ < m₂)
    (h : alpha < 4 * m₁ ^ 2) : outerHorizon m₁ alpha < outerHorizon m₂ alpha := by
  rw [outerHorizon_def, outerHorizon_def]
  have hrt : Real.sqrt (4 * m₁ ^ 2 - alpha) < Real.sqrt (4 * m₂ ^ 2 - alpha) :=
    Real.sqrt_lt_sqrt (sub_pos.mpr h).le (by nlinarith)
  linarith

/-- For positive emission energy `0 < omega` and sufficiently small `zeta`, the shrunk outer
horizon lies below the initial one (`shellOut < shellIn`). -/
theorem shellOut_lt_shellIn {M alpha omega zeta : ℝ} (hω : 0 < omega) (hMω : 0 < M - omega)
    (h : alpha < 4 * (M - omega) ^ 2)
    (hζ : 2 * zeta < outerHorizon M alpha - outerHorizon (M - omega) alpha) :
    shellOut M alpha omega zeta < shellIn M alpha zeta := by
  have hlt : outerHorizon (M - omega) alpha < outerHorizon M alpha :=
    outerHorizon_strictMono_mass hMω (by linarith) h
  rw [shellOut_def, shellIn_def]; linarith

/-- Regular (holomorphic-at-horizon) remainder of `(complexRadialOutgoingVel m alpha z)⁻¹` after
subtracting the principal part `(radialVelResidue m alpha) * (z - r_+)⁻¹`. -/
def complexRadialVelReg (m alpha : ℝ) (z : ℂ) : ℂ :=
  let z₀ : ℂ := (outerHorizon m alpha : ℂ)
  dslope (fun w : ℂ ↦ (dslope (complexRadialOutgoingVel m alpha) z₀ w)⁻¹) z₀ z

/-- Definitional equation for `complexRadialVelReg`. -/
theorem complexRadialVelReg_def (m alpha : ℝ) (z : ℂ) :
    complexRadialVelReg m alpha z =
      let z₀ : ℂ := (outerHorizon m alpha : ℂ)
      dslope (fun w : ℂ ↦ (dslope (complexRadialOutgoingVel m alpha) z₀ w)⁻¹) z₀ z := by rfl

/-- Exact punctured decomposition: for every `z ≠ (outerHorizon m alpha : ℂ)`,
`(complexRadialOutgoingVel m alpha z)⁻¹ = res * (z - z₀)⁻¹ + complexRadialVelReg m alpha z`. -/
theorem complexRadialOutgoingVel_inv_eq_principal_add_reg {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) {z : ℂ} (hz : z ≠ (outerHorizon m alpha : ℂ)) :
    (complexRadialOutgoingVel m alpha z)⁻¹ =
      (radialVelResidue m alpha : ℂ) * (z - (outerHorizon m alpha : ℂ))⁻¹ +
        complexRadialVelReg m alpha z := by
  set z₀ : ℂ := (outerHorizon m alpha : ℂ)
  set g : ℂ → ℂ := fun w ↦ (dslope (complexRadialOutgoingVel m alpha) z₀ w)⁻¹
  have hmul_q : complexRadialOutgoingVel m alpha z =
      (z - z₀) * dslope (complexRadialOutgoingVel m alpha) z₀ z := by
    have hs := sub_smul_dslope (complexRadialOutgoingVel m alpha) z₀ z
    rw [smul_eq_mul, complexRadialOutgoingVel_outerHorizon hm h.le, sub_zero] at hs; exact hs.symm
  have hgz₀ : g z₀ = (radialVelResidue m alpha : ℂ) := by
    dsimp [g]
    rw [dslope_same, (hasDerivAt_complexRadialOutgoingVel_outerHorizon_eq hm h).deriv, inv_inv]
  have hreg : complexRadialVelReg m alpha z = (z - z₀)⁻¹ * (g z - g z₀) := by
    rw [complexRadialVelReg_def]; change dslope g z₀ z = _
    rw [dslope_of_ne g hz, slope_def_field, div_eq_inv_mul]
  rw [hmul_q, mul_inv, hreg, ← hgz₀]
  change (z - z₀)⁻¹ * g z = g z₀ * (z - z₀)⁻¹ + (z - z₀)⁻¹ * (g z - g z₀); ring

/-- Analyticity of the regular part `complexRadialVelReg m alpha` at
`(outerHorizon m alpha : ℂ)`. -/
theorem analyticAt_complexRadialVelReg {m alpha : ℝ} (hm : 0 < m) (h : alpha < 4 * m ^ 2) :
    AnalyticAt ℂ (complexRadialVelReg m alpha) (outerHorizon m alpha : ℂ) := by
  set z₀ : ℂ := (outerHorizon m alpha : ℂ)
  have hq_ne : dslope (complexRadialOutgoingVel m alpha) z₀ z₀ ≠ 0 := by
    rw [dslope_same, (hasDerivAt_complexRadialOutgoingVel_outerHorizon_eq hm h).deriv]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (radialVelResidue_pos hm h).ne')
  exact (((analyticAt_complexRadialOutgoingVel_outerHorizon hm h.le).dslope z₀).inv
    hq_ne).dslope z₀

/-- Along the real axis in `0 < t`, `alpha / (8 m) < t` away from `outerHorizon m alpha`,
`complexRadialVelReg m alpha (t : ℂ)` is real-valued. -/
theorem complexRadialVelReg_ofReal_im_eq_zero {m alpha t : ℝ} (hm : 0 < m) (h : alpha < 4 * m ^ 2)
    (ht_pos : 0 < t) (ht_gt : alpha / (8 * m) < t) (ht_ne : t ≠ outerHorizon m alpha) :
    (complexRadialVelReg m alpha (t : ℂ)).im = 0 := by
  have hz : (t : ℂ) ≠ (outerHorizon m alpha : ℂ) :=
    fun heq ↦ ht_ne (Complex.ofReal_injective heq)
  have hreg_eq : complexRadialVelReg m alpha (t : ℂ) =
      (((radialOutgoingVel m alpha t)⁻¹ -
        radialVelResidue m alpha * (t - outerHorizon m alpha)⁻¹ : ℝ) : ℂ) := by
    rw [eq_sub_of_add_eq' (complexRadialOutgoingVel_inv_eq_principal_add_reg hm h hz).symm,
      complexRadialOutgoingVel_ofReal_eq_of_gt hm ht_pos ht_gt]; push_cast; rfl
  rw [hreg_eq, Complex.ofReal_im]

/-- On a sufficiently small closed disc around `(outerHorizon m alpha : ℂ)`, `complexRadialVelReg`
is continuous and purely real along the real diameter. -/
theorem exists_pos_continuousOn_complexRadialVelReg {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    ∃ δ > 0, ContinuousOn (complexRadialVelReg m alpha)
        (closedBall (outerHorizon m alpha : ℂ) δ) ∧
      (∀ t : ℝ, |t - outerHorizon m alpha| ≤ δ →
        (complexRadialVelReg m alpha (t : ℂ)).im = 0) := by
  set r₀ : ℝ := outerHorizon m alpha; set z₀ : ℂ := (r₀ : ℂ)
  have han := analyticAt_complexRadialVelReg hm h
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp han.eventually_analyticAt
  set rlo : ℝ := max 0 (alpha / (8 * m))
  have hrlo : rlo < r₀ :=
    max_lt (outerHorizon_pos hm alpha) (alpha_div_eight_mul_lt_outerHorizon hm h.le)
  set δ : ℝ := min (δ₁ / 2) ((r₀ - rlo) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have h_in : ∀ u : ℝ, |u - r₀| ≤ δ → rlo < u := fun u hu ↦ by
    have hlt : |u - r₀| < r₀ - rlo :=
      hu.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    linarith [(abs_lt.mp hlt).1]
  have hcont : ContinuousOn (complexRadialVelReg m alpha) (closedBall z₀ δ) := fun z hz ↦
    (hball (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))))).continuousAt.continuousWithinAt
  refine ⟨δ, hδ, hcont, fun t ht ↦ ?_⟩
  rcases eq_or_ne t r₀ with htr | hne
  · rw [htr]
    have hcont_r : ContinuousAt (fun x : ℝ ↦ (complexRadialVelReg m alpha (x : ℂ)).im) r₀ :=
      Complex.continuous_im.continuousAt.comp
        (han.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have h_ne_ev : ∀ᶠ (x : ℝ) in 𝓝[≠] r₀, 0 = (complexRadialVelReg m alpha (x : ℂ)).im := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : r₀ - δ < r₀)
        (by linarith : r₀ < r₀ + δ)), self_mem_nhdsWithin] with x hx hne'
      have hx_lo := h_in x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      exact (complexRadialVelReg_ofReal_im_eq_zero hm h ((le_max_left _ _).trans_lt hx_lo)
        ((le_max_right _ _).trans_lt hx_lo) (Set.mem_compl_singleton_iff.mp hne')).symm
    exact tendsto_nhds_unique hcont_r.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' h_ne_ev)
  · have ht_lo := h_in t ht
    exact complexRadialVelReg_ofReal_im_eq_zero hm h ((le_max_left _ _).trans_lt ht_lo)
      ((le_max_right _ _).trans_lt ht_lo) hne

private theorem integral_semicircle_sub_inv (z₀ c : ℂ) {ζ : ℝ} (hζ : ζ ≠ 0) (b : ℝ) :
    ∫ θ in (0 : ℝ)..b, (c * (circleMap z₀ ζ θ - z₀)⁻¹) * deriv (circleMap z₀ ζ) θ =
      (b : ℂ) * Complex.I * c := by
  have hint : ∀ θ : ℝ,
      (c * (circleMap z₀ ζ θ - z₀)⁻¹) * deriv (circleMap z₀ ζ) θ = c * Complex.I := fun θ ↦ by
    rw [circleMap_sub_center, deriv_circleMap]; field_simp [circleMap_ne_center hζ]
  simp_rw [hint]; rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]; ring

/-- Upper semicircle integral of the principal part `radialVelResidue * (z - r_+)⁻¹` over
`[0, π]` equals `π * i * radialVelResidue m alpha`. -/
theorem integral_upperSemicircle_principal (m alpha : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi,
        ((radialVelResidue m alpha : ℂ) *
          (circleMap (outerHorizon m alpha : ℂ) ζ θ - (outerHorizon m alpha : ℂ))⁻¹) *
          deriv (circleMap (outerHorizon m alpha : ℂ) ζ) θ =
      (Real.pi : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ) :=
  integral_semicircle_sub_inv (outerHorizon m alpha : ℂ) (radialVelResidue m alpha : ℂ) hζ Real.pi

/-- Lower semicircle integral (clockwise from `0` to `-π`) of the principal part
`radialVelResidue * (z - r_+)⁻¹` equals `-π * i * radialVelResidue m alpha`. -/
theorem integral_lowerSemicircle_principal (m alpha : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    ∫ θ in (0 : ℝ)..(-Real.pi),
        ((radialVelResidue m alpha : ℂ) *
          (circleMap (outerHorizon m alpha : ℂ) ζ θ - (outerHorizon m alpha : ℂ))⁻¹) *
          deriv (circleMap (outerHorizon m alpha : ℂ) ζ) θ =
      -((Real.pi : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ)) := by
  simpa [Complex.ofReal_neg] using
    integral_semicircle_sub_inv (outerHorizon m alpha : ℂ) (radialVelResidue m alpha : ℂ)
      hζ (-Real.pi)

private theorem deriv_ofReal_eq_one (t : ℝ) : deriv (fun u : ℝ ↦ (u : ℂ)) t = 1 := by
  simpa using ((hasDerivAt_id t).ofReal_comp).deriv

private theorem hasCauchyPV_realSegment_sub_inv (z₀ : ℝ) (c : ℂ) {ζ : ℝ} (hζ : 0 < ζ) :
    TauCeti.Contour.HasCauchyPV (fun t : ℝ ↦ (t : ℂ)) (z₀ - ζ) (z₀ + ζ)
      (fun z : ℂ ↦ c * (z - (z₀ : ℂ))⁻¹) 0 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) (univ \ {0}) := fun z hz ↦
    (differentiableAt_inv (by simpa using hz.2)).differentiableWithinAt
  have hlim : Tendsto (fun z : ℂ ↦ (z - 0) * z⁻¹) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [sub_zero, mul_inv_cancel₀ (Set.mem_compl_singleton_iff.mp hz)])
  have hdiff_pt : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun w : ℂ ↦ w⁻¹) z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact differentiableAt_inv (Set.mem_compl_singleton_iff.mp hz)
  have hmero := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff_pt hlim
  have hpv0 := TauCeti.Contour.hasCauchyPV_realSegment_diameter hζ hdiff hmero
    (TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul hlim)
  have harc : ∫ θ in (0 : ℝ)..Real.pi, (circleMap 0 ζ θ)⁻¹ * deriv (circleMap 0 ζ) θ =
      (Real.pi : ℂ) * Complex.I := by
    simpa [one_mul, sub_zero] using integral_semicircle_sub_inv 0 1 hζ.ne' Real.pi
  rw [TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim, mul_one, harc, sub_self] at hpv0
  have hpvc := hpv0.const_mul c; rw [mul_zero] at hpvc
  obtain ⟨S, hint, htend⟩ := TauCeti.Contour.hasCauchyPV_iff.mp hpvc
  classical
  have hnorm_eq (t : ℝ) (s : ℂ) : ‖(t : ℂ) - (s + (z₀ : ℂ))‖ = ‖((t - z₀ : ℝ) : ℂ) - s‖ := by
    rw [Complex.ofReal_sub]; congr 1; ring
  have hbody (ε t : ℝ) :
      (if ∃ s ∈ S.image (· + (z₀ : ℂ)), ‖(t : ℂ) - s‖ ≤ ε then 0
        else c * ((t : ℂ) - (z₀ : ℂ))⁻¹ * deriv (fun u : ℝ ↦ (u : ℂ)) t) =
      (if ∃ s ∈ S, ‖((t - z₀ : ℝ) : ℂ) - s‖ ≤ ε then 0
        else c * ((t - z₀ : ℝ) : ℂ)⁻¹ * deriv (fun u : ℝ ↦ (u : ℂ)) (t - z₀)) := by
    have hex : (∃ s ∈ S.image (· + (z₀ : ℂ)), ‖(t : ℂ) - s‖ ≤ ε) ↔
        (∃ s ∈ S, ‖((t - z₀ : ℝ) : ℂ) - s‖ ≤ ε) := by
      simp only [Finset.mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨s, hs, hle⟩ ↦ ⟨s, hs, hnorm_eq t s ▸ hle⟩,
        fun ⟨s, hs, hle⟩ ↦ ⟨s, hs, (hnorm_eq t s).symm ▸ hle⟩⟩
    simp only [hex, deriv_ofReal_eq_one, Complex.ofReal_sub]
  refine TauCeti.Contour.HasCauchyPV.intro (S.image (· + (z₀ : ℂ))) ?_ ?_
  · filter_upwards [hint] with ε hε
    have hcomp := hε.comp_sub_right z₀
    rw [show -ζ + z₀ = z₀ - ζ by ring, show ζ + z₀ = z₀ + ζ by ring] at hcomp
    exact (intervalIntegrable_congr fun t _ ↦ hbody ε t).mpr hcomp
  · refine htend.congr fun ε ↦ ?_
    have hcomp := intervalIntegral.integral_comp_sub_right (a := z₀ - ζ) (b := z₀ + ζ)
      (f := fun t : ℝ ↦ if ∃ s ∈ S, ‖(t : ℂ) - s‖ ≤ ε then 0
        else c * (t : ℂ)⁻¹ * deriv (fun u : ℝ ↦ (u : ℂ)) t) z₀
    rw [show z₀ - ζ - z₀ = -ζ by ring, show z₀ + ζ - z₀ = ζ by ring] at hcomp
    rw [← hcomp]; exact (intervalIntegral.integral_congr fun t _ ↦ hbody ε t).symm

/-- The Cauchy principal value of the principal part `radialVelResidue * (z - r_+)⁻¹` along the
symmetric real segment `[shellIn m alpha ζ, shellOut m alpha 0 ζ]` vanishes. -/
theorem hasCauchyPV_realSegment_principal (m alpha : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    TauCeti.Contour.HasCauchyPV (fun t : ℝ ↦ (t : ℂ))
      (shellIn m alpha ζ) (shellOut m alpha 0 ζ)
      (fun z : ℂ ↦ (radialVelResidue m alpha : ℂ) * (z - (outerHorizon m alpha : ℂ))⁻¹) 0 := by
  rw [shellIn_def, shellOut_def, sub_zero]
  exact hasCauchyPV_realSegment_sub_inv (outerHorizon m alpha) (radialVelResidue m alpha : ℂ) hζ

/-- Along `[shellIn m alpha ζ, shellOut m alpha 0 ζ]` around `outerHorizon m alpha`,
`(complexRadialOutgoingVel m alpha)⁻¹` has Cauchy principal value equal to the real integral of
`complexRadialVelReg m alpha`, with imaginary part `0`. -/
theorem hasCauchyPV_realSegment_complexRadialOutgoingVel_inv {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    ∃ δ > 0, ∀ ζ ∈ Set.Ioo 0 δ,
      TauCeti.Contour.HasCauchyPV (fun t : ℝ ↦ (t : ℂ))
        (shellIn m alpha ζ) (shellOut m alpha 0 ζ)
        (fun z : ℂ ↦ (complexRadialOutgoingVel m alpha z)⁻¹)
        (∫ t in shellIn m alpha ζ..shellOut m alpha 0 ζ,
          complexRadialVelReg m alpha (t : ℂ)) ∧
      (TauCeti.Contour.cauchyPV (fun t : ℝ ↦ (t : ℂ))
        (shellIn m alpha ζ) (shellOut m alpha 0 ζ)
        (fun z : ℂ ↦ (complexRadialOutgoingVel m alpha z)⁻¹)).im = 0 := by
  obtain ⟨δ, hδ, hcont, hreal⟩ := exists_pos_continuousOn_complexRadialVelReg hm h
  refine ⟨δ, hδ, fun ζ ⟨hζ_pos, hζ_lt⟩ ↦ ?_⟩
  set z₀ : ℂ := (outerHorizon m alpha : ℂ)
  have hint_raw : IntervalIntegrable (fun t : ℝ ↦ complexRadialVelReg m alpha (t : ℂ))
      volume (shellIn m alpha ζ) (shellOut m alpha 0 ζ) :=
    (hcont.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [shellIn_def, shellOut_def, sub_zero, Set.uIcc_of_le (by linarith)] at ht
      rw [mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).intervalIntegrable
  have hpv_sum := (hasCauchyPV_realSegment_principal m alpha hζ_pos).add
    (TauCeti.Contour.HasCauchyPV.of_integrable
      (by simpa [deriv_ofReal_eq_one] using hint_raw))
  rw [zero_add] at hpv_sum
  have hpv_vel : TauCeti.Contour.HasCauchyPV (fun t : ℝ ↦ (t : ℂ))
      (shellIn m alpha ζ) (shellOut m alpha 0 ζ)
      (fun z : ℂ ↦ (complexRadialOutgoingVel m alpha z)⁻¹) _ :=
    hpv_sum.congr_along_curve_off {z₀} fun t _ ht_ne ↦ by
      have hz : (t : ℂ) ≠ (outerHorizon m alpha : ℂ) := by simpa [z₀] using ht_ne
      exact (complexRadialOutgoingVel_inv_eq_principal_add_reg hm h hz).symm
  have hpv_clean : TauCeti.Contour.HasCauchyPV (fun t : ℝ ↦ (t : ℂ))
      (shellIn m alpha ζ) (shellOut m alpha 0 ζ)
      (fun z : ℂ ↦ (complexRadialOutgoingVel m alpha z)⁻¹)
      (∫ t in shellIn m alpha ζ..shellOut m alpha 0 ζ,
        complexRadialVelReg m alpha (t : ℂ)) := by simpa [deriv_ofReal_eq_one] using hpv_vel
  refine ⟨hpv_clean, ?_⟩
  rw [hpv_clean.cauchyPV_eq, show (∫ t in shellIn m alpha ζ..shellOut m alpha 0 ζ,
      complexRadialVelReg m alpha (t : ℂ)).im =
      ∫ t in shellIn m alpha ζ..shellOut m alpha 0 ζ,
        (complexRadialVelReg m alpha (t : ℂ)).im from by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hint_raw).symm]
  refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
  rw [shellIn_def, shellOut_def, sub_zero, Set.uIoc_of_le (by linarith)] at ht
  exact hreal t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)

private theorem tendsto_integral_semicircle_complexRadialOutgoingVel_inv {m alpha : ℝ}
    (hm : 0 < m) (h : alpha < 4 * m ^ 2) (b : ℝ) :
    Tendsto (fun ζ : ℝ ↦ ∫ θ in (0 : ℝ)..b,
        (complexRadialOutgoingVel m alpha (circleMap (outerHorizon m alpha : ℂ) ζ θ))⁻¹ *
          deriv (circleMap (outerHorizon m alpha : ℂ) ζ) θ)
      (𝓝[>] 0) (𝓝 ((b : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ))) := by
  set z₀ : ℂ := (outerHorizon m alpha : ℂ)
  obtain ⟨δ, hδ, hcont, _⟩ := exists_pos_continuousOn_complexRadialVelReg hm h
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ δ).exists_bound_of_continuousOn hcont
  have hreg_tendsto :
      Tendsto (fun ζ : ℝ ↦ ∫ θ in (0 : ℝ)..b,
          complexRadialVelReg m alpha (circleMap z₀ ζ θ) * deriv (circleMap z₀ ζ) θ)
        (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun ζ : ℝ ↦ C * |b| * ζ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ζ : ℝ ↦ C * |b| * ζ) := continuous_const.mul continuous_id
      simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [Ioo_mem_nhdsGT hδ] with ζ ⟨hζ_pos, hζ_lt⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * ζ) fun θ _ ↦ ?_).trans_eq
      (by simp [sub_zero]; ring)
    have hmem : circleMap z₀ ζ θ ∈ closedBall z₀ δ := by
      rw [mem_closedBall, Complex.dist_eq, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos hζ_pos]; exact hζ_lt.le
    rw [norm_mul, deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
      abs_of_pos hζ_pos]
    exact mul_le_mul_of_nonneg_right (hC _ hmem) hζ_pos.le
  have hsum : Tendsto
      (fun ζ : ℝ ↦ (b : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ) +
        ∫ θ in (0 : ℝ)..b,
          complexRadialVelReg m alpha (circleMap z₀ ζ θ) * deriv (circleMap z₀ ζ) θ)
      (𝓝[>] 0) (𝓝 ((b : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ))) := by
    simpa using tendsto_const_nhds.add hreg_tendsto
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ζ ⟨hζ_pos, hζ_lt⟩
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦
      ((radialVelResidue m alpha : ℂ) * (circleMap z₀ ζ θ - z₀)⁻¹) *
        deriv (circleMap z₀ ζ) θ) volume 0 b := by
    rw [show (fun θ : ℝ ↦ ((radialVelResidue m alpha : ℂ) * (circleMap z₀ ζ θ - z₀)⁻¹) *
        deriv (circleMap z₀ ζ) θ) = fun _ : ℝ ↦ (radialVelResidue m alpha : ℂ) * Complex.I from
      funext fun θ ↦ by
        rw [circleMap_sub_center, deriv_circleMap]; field_simp [circleMap_ne_center hζ_pos.ne']]
    exact intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦
      complexRadialVelReg m alpha (circleMap z₀ ζ θ) * deriv (circleMap z₀ ζ) θ) volume 0 b :=
    ((hcont.comp_continuous (continuous_circleMap z₀ ζ) fun θ ↦ by
      rw [mem_closedBall, Complex.dist_eq, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos hζ_pos]; exact hζ_lt.le).mul
      (Complex.continuous_deriv_circleMap z₀ ζ)).intervalIntegrable _ _
  rw [← integral_semicircle_sub_inv z₀ (radialVelResidue m alpha : ℂ) hζ_pos.ne' b,
    ← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [complexRadialOutgoingVel_inv_eq_principal_add_reg hm h (circleMap_ne_center hζ_pos.ne'),
      add_mul]

/-- Semicircle contour limit as `ζ → 0⁺` around `z₀ = (outerHorizon m alpha : ℂ)`:
the upper semicircle integral converges to `π * i * radialVelResidue m alpha`. -/
theorem tendsto_integral_upperSemicircle_complexRadialOutgoingVel_inv {m alpha : ℝ}
    (hm : 0 < m) (h : alpha < 4 * m ^ 2) :
    Tendsto (fun ζ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
        (complexRadialOutgoingVel m alpha (circleMap (outerHorizon m alpha : ℂ) ζ θ))⁻¹ *
          deriv (circleMap (outerHorizon m alpha : ℂ) ζ) θ)
      (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ))) :=
  tendsto_integral_semicircle_complexRadialOutgoingVel_inv hm h Real.pi

/-- Imaginary part of the upper semicircle contour integral converges to
`π * (2 * r_+^2 / sqrt (4 m^2 - alpha))` as `ζ → 0⁺`. -/
theorem tendsto_im_integral_upperSemicircle_complexRadialOutgoingVel_inv {m alpha : ℝ}
    (hm : 0 < m) (h : alpha < 4 * m ^ 2) :
    Tendsto (fun ζ : ℝ ↦ (∫ θ in (0 : ℝ)..Real.pi,
        (complexRadialOutgoingVel m alpha (circleMap (outerHorizon m alpha : ℂ) ζ θ))⁻¹ *
          deriv (circleMap (outerHorizon m alpha : ℂ) ζ) θ).im)
      (𝓝[>] 0)
      (𝓝 (Real.pi * (2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha)))) := by
  have him : ((Real.pi : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ)).im =
      Real.pi * (2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha)) := by
    rw [show (Real.pi : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ) =
        ((Real.pi * radialVelResidue m alpha : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, radialVelResidue_def]
  rw [← him]
  exact (Complex.continuous_im.continuousAt.tendsto).comp
    (tendsto_integral_upperSemicircle_complexRadialOutgoingVel_inv hm h)

/-- Lower semicircle contour limit (clockwise from `0` to `-π`) as `ζ → 0⁺`: converges to
`-π * i * radialVelResidue m alpha`. -/
theorem tendsto_integral_lowerSemicircle_complexRadialOutgoingVel_inv {m alpha : ℝ}
    (hm : 0 < m) (h : alpha < 4 * m ^ 2) :
    Tendsto (fun ζ : ℝ ↦ ∫ θ in (0 : ℝ)..(-Real.pi),
        (complexRadialOutgoingVel m alpha (circleMap (outerHorizon m alpha : ℂ) ζ θ))⁻¹ *
          deriv (circleMap (outerHorizon m alpha : ℂ) ζ) θ)
      (𝓝[>] 0) (𝓝 (-((Real.pi : ℂ) * Complex.I * (radialVelResidue m alpha : ℂ)))) := by
  simpa [Complex.ofReal_neg] using
    tendsto_integral_semicircle_complexRadialOutgoingVel_inv hm h (-Real.pi)

/-- Combined half-contour evaluation around the outer horizon: summing the real-axis Cauchy
principal value along `[shellIn m alpha ζ, shellOut m alpha 0 ζ]` and the upper semicircle arc
yields an imaginary part converging to `π * radialVelResidue m alpha` as `ζ → 0⁺`. -/
theorem tendsto_im_halfContour_complexRadialOutgoingVel_inv {m alpha : ℝ} (hm : 0 < m)
    (h : alpha < 4 * m ^ 2) :
    Tendsto (fun ζ : ℝ ↦ (TauCeti.Contour.cauchyPV (fun t : ℝ ↦ (t : ℂ))
          (shellIn m alpha ζ) (shellOut m alpha 0 ζ)
          (fun z : ℂ ↦ (complexRadialOutgoingVel m alpha z)⁻¹) +
        ∫ θ in (0 : ℝ)..Real.pi,
          (complexRadialOutgoingVel m alpha (circleMap (outerHorizon m alpha : ℂ) ζ θ))⁻¹ *
            deriv (circleMap (outerHorizon m alpha : ℂ) ζ) θ).im)
      (𝓝[>] 0)
      (𝓝 (Real.pi * (2 * outerHorizon m alpha ^ 2 / Real.sqrt (4 * m ^ 2 - alpha)))) := by
  obtain ⟨δ, hδ, hpv⟩ := hasCauchyPV_realSegment_complexRadialOutgoingVel_inv hm h
  refine (tendsto_im_integral_upperSemicircle_complexRadialOutgoingVel_inv hm h).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ζ hζ
  rw [Complex.add_im, (hpv ζ hζ).2, zero_add]

/-! ### 3. Frequency Integration and Bekenstein-Hawking Law -/

/-- Exact evaluation of the frequency integral via `hasDerivAt_entropyPrimitive`:
`π * ∫_0^ω (2 * r_+(M - x)^2 / sqrt(4(M - x)^2 - alpha)) dx = imActionCorrected M alpha ω`. -/
theorem integral_radialVelResidue_eq_imActionCorrected {M alpha omega : ℝ} (hω : 0 ≤ omega)
    (hMω : 0 < M - omega) (hα : alpha < 4 * (M - omega) ^ 2) :
    Real.pi * ∫ x in (0 : ℝ)..omega,
        (2 * outerHorizon (M - x) alpha ^ 2 / Real.sqrt (4 * (M - x) ^ 2 - alpha)) =
      imActionCorrected M alpha omega := by
  have hsub : ∀ x ∈ Set.uIcc 0 omega, alpha < 4 * (M - x) ^ 2 := fun x hx ↦ by
    rw [Set.uIcc_of_le hω] at hx
    linarith [show (M - omega) ^ 2 ≤ (M - x) ^ 2 by nlinarith [hMω, hx.2]]
  have hderiv : ∀ x ∈ Set.uIcc 0 omega,
      HasDerivAt (fun y : ℝ ↦ -entropyPrimitive alpha (M - y))
        (2 * outerHorizon (M - x) alpha ^ 2 / Real.sqrt (4 * (M - x) ^ 2 - alpha)) x :=
    fun x hx ↦ (((hasDerivAt_entropyPrimitive (hsub x hx)).comp x
      (by simpa using (hasDerivAt_id x).const_sub M)).neg).congr_deriv (by ring)
  have hrad : ContinuousOn (fun x : ℝ ↦ 4 * (M - x) ^ 2 - alpha) (Set.uIcc 0 omega) := by
    fun_prop
  have hhor : ContinuousOn (fun x : ℝ ↦ outerHorizon (M - x) alpha) (Set.uIcc 0 omega) := by
    rw [show (fun x : ℝ ↦ outerHorizon (M - x) alpha) =
        fun x : ℝ ↦ (2 * (M - x) + Real.sqrt (4 * (M - x) ^ 2 - alpha)) / 2 from
      funext fun x ↦ outerHorizon_def (M - x) alpha]
    exact (((continuousOn_const.sub continuousOn_id).const_mul 2).add hrad.sqrt).div_const 2
  have hcont := ContinuousOn.div ((hhor.pow 2).const_mul 2) hrad.sqrt fun x hx ↦
    (Real.sqrt_pos.mpr (sub_pos.mpr (hsub x hx))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_zero,
    imActionCorrected_eq_sub_entropyPrimitive]; ring

/-- Tunneling probability from the half-residue contour integral equals `exp (Delta S_BH)`:
`exp (-2 * (π * ∫_0^ω ...)) = exp (deltaSBH M alpha ω)`. -/
theorem exp_neg_two_mul_integral_eq_exp_deltaSBH {M alpha omega : ℝ} (hω : 0 ≤ omega)
    (hMω : 0 < M - omega) (hα : alpha < 4 * (M - omega) ^ 2) :
    Real.exp (-2 * (Real.pi * ∫ x in (0 : ℝ)..omega,
        (2 * outerHorizon (M - x) alpha ^ 2 / Real.sqrt (4 * (M - x) ^ 2 - alpha)))) =
      Real.exp (deltaSBH M alpha omega) := by
  rw [integral_radialVelResidue_eq_imActionCorrected hω hMω hα, ← tunnelingProbCorrected_def,
    tunnelingProbCorrected_eq_exp_deltaSBH (by nlinarith [hMω, hω]) hα.le]

/-- The doubled tunneling action `imActionPaper` equals twice the half-contour frequency
integral. -/
theorem imActionPaper_eq_two_mul_integral {M alpha omega : ℝ} (hω : 0 ≤ omega)
    (hMω : 0 < M - omega) (hα : alpha < 4 * (M - omega) ^ 2) :
    imActionPaper M alpha omega = 2 * (Real.pi * ∫ x in (0 : ℝ)..omega,
        (2 * outerHorizon (M - x) alpha ^ 2 / Real.sqrt (4 * (M - x) ^ 2 - alpha))) := by
  rw [imActionPaper_def, integral_radialVelResidue_eq_imActionCorrected hω hMω hα]

/-- Strictly negative entropy change `deltaSBH M alpha omega < 0` for positive emission energy
`0 < omega` in the sub-extremal regime. -/
theorem deltaSBH_neg {M alpha omega : ℝ} (hω : 0 < omega) (hMω : 0 < M - omega)
    (hα : alpha < 4 * (M - omega) ^ 2) : deltaSBH M alpha omega < 0 := by
  have hlt : outerHorizon (M - omega) alpha < outerHorizon M alpha :=
    outerHorizon_strictMono_mass hMω (by linarith) hα
  have hsq : outerHorizon (M - omega) alpha ^ 2 < outerHorizon M alpha ^ 2 := by
    nlinarith [outerHorizon_pos hMω alpha]
  rw [deltaSBH_def, bekensteinHawkingEntropy_def, bekensteinHawkingEntropy_def]
  exact sub_neg.mpr (mul_lt_mul_of_pos_left hsq Real.pi_pos)

/-- Explicit factor-of-2 discrepancy in the tunneling rate for positive emission energy
`0 < omega`: `tunnelingProbPaper < tunnelingProbCorrected`. -/
theorem tunnelingProbPaper_lt_tunnelingProbCorrected {M alpha omega : ℝ} (hω : 0 < omega)
    (hMω : 0 < M - omega) (hα : alpha < 4 * (M - omega) ^ 2) :
    tunnelingProbPaper M alpha omega < tunnelingProbCorrected M alpha omega := by
  rw [tunnelingProbPaper_eq_exp_two_deltaSBH (by nlinarith [hMω, hω]) hα.le,
    tunnelingProbCorrected_eq_exp_deltaSBH (by nlinarith [hMω, hω]) hα.le]
  exact Real.exp_lt_exp.mpr (by linarith [deltaSBH_neg hω hMω hα])

/-! ### 4. First-Order Hawking Temperature -/

/-- Reciprocal of `hawkingTemp M alpha` equals `2 * π * radialVelResidue M alpha`. -/
theorem hawkingTemp_inv_eq (M alpha : ℝ) :
    (hawkingTemp M alpha)⁻¹ =
      2 * Real.pi * (2 * outerHorizon M alpha ^ 2 / Real.sqrt (4 * M ^ 2 - alpha)) := by
  rw [hawkingTemp_def, outerHorizon_def, inv_div]; ring

/-- Reciprocal of `hawkingTempPaper M alpha` equals `2 * (hawkingTemp M alpha)⁻¹`. -/
theorem hawkingTempPaper_inv_eq (M alpha : ℝ) :
    (hawkingTempPaper M alpha)⁻¹ = 2 * (hawkingTemp M alpha)⁻¹ := by
  rw [hawkingTempPaper_eq_half_hawkingTemp, inv_div]; ring

/-- First-order derivative at `ω = 0` of `2 * imActionCorrected M alpha ω` equals
`(hawkingTemp M alpha)⁻¹`. -/
theorem hasDerivAt_two_mul_imActionCorrected {M alpha : ℝ} (hα : alpha < 4 * M ^ 2) :
    HasDerivAt (fun w : ℝ ↦ 2 * imActionCorrected M alpha w) (hawkingTemp M alpha)⁻¹ 0 := by
  have hf : HasDerivAt (entropyPrimitive alpha)
      (2 * outerHorizon M alpha ^ 2 / Real.sqrt (4 * M ^ 2 - alpha)) (M - 0) := by
    rw [sub_zero]; exact hasDerivAt_entropyPrimitive hα
  have hmul := ((hasDerivAt_const (0 : ℝ) (entropyPrimitive alpha M)).sub
    (hf.comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub M))).const_mul (2 * Real.pi)
  have heq : (fun w : ℝ ↦ 2 * imActionCorrected M alpha w) =ᶠ[𝓝 0]
      fun w : ℝ ↦ (2 * Real.pi) * (entropyPrimitive alpha M - entropyPrimitive alpha (M - w)) :=
    Filter.Eventually.of_forall fun w ↦ by
      dsimp only; rw [imActionCorrected_eq_sub_entropyPrimitive]; ring
  refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_; rw [hawkingTemp_inv_eq]; ring

/-- First-order derivative at `ω = 0` of `-deltaSBH M alpha ω` equals
`(hawkingTemp M alpha)⁻¹`. -/
theorem hasDerivAt_neg_deltaSBH {M alpha : ℝ} (hα : alpha < 4 * M ^ 2) :
    HasDerivAt (fun w : ℝ ↦ -deltaSBH M alpha w) (hawkingTemp M alpha)⁻¹ 0 := by
  have h_ev : ∀ᶠ w in 𝓝 (0 : ℝ), alpha < 4 * (M - w) ^ 2 :=
    (isOpen_Ioi.preimage (by fun_prop : Continuous fun w : ℝ ↦ 4 * (M - w) ^ 2)).mem_nhds
      (by simpa using hα)
  have heq : (fun w : ℝ ↦ -deltaSBH M alpha w) =ᶠ[𝓝 0]
      fun w : ℝ ↦ 2 * imActionCorrected M alpha w := by
    filter_upwards [h_ev] with w hw
    rw [← neg_two_mul_imActionCorrected_eq_deltaSBH hα.le hw.le]; ring
  exact (hasDerivAt_two_mul_imActionCorrected hα).congr_of_eventuallyEq heq

/-- Slope limit `-deltaSBH M alpha ω / ω → (hawkingTemp M alpha)⁻¹` as `ω → 0` (`ω ≠ 0`). -/
theorem tendsto_neg_deltaSBH_div {M alpha : ℝ} (hα : alpha < 4 * M ^ 2) :
    Tendsto (fun w : ℝ ↦ -deltaSBH M alpha w / w) (𝓝[≠] 0) (𝓝 (hawkingTemp M alpha)⁻¹) := by
  have h0 : deltaSBH M alpha 0 = 0 := by rw [deltaSBH_def, sub_zero, sub_self]
  refine ((hasDerivAt_iff_tendsto_slope_zero).mp (hasDerivAt_neg_deltaSBH hα)).congr fun w ↦ ?_
  simp [h0, div_eq_inv_mul]

/-- Little-o asymptotic expansion at `ω = 0`:
`-deltaSBH M alpha ω = ω / hawkingTemp M alpha + o(ω)`. -/
theorem neg_deltaSBH_sub_div_isLittleO {M alpha : ℝ} (hα : alpha < 4 * M ^ 2) :
    (fun w : ℝ ↦ -deltaSBH M alpha w - w / hawkingTemp M alpha) =o[𝓝 0] (fun w : ℝ ↦ w) := by
  have h0 : deltaSBH M alpha 0 = 0 := by rw [deltaSBH_def, sub_zero, sub_self]
  simpa [h0, zero_add, smul_eq_mul, div_eq_mul_inv] using
    (hasDerivAt_iff_isLittleO_nhds_zero).mp (hasDerivAt_neg_deltaSBH hα)

/-- First-order derivative at `ω = 0` of `2 * imActionPaper M alpha ω` equals
`(hawkingTempPaper M alpha)⁻¹ = 2 * (hawkingTemp M alpha)⁻¹`, explaining the factor-of-2
temperature discrepancy with the surface-gravity Hawking temperature. -/
theorem hasDerivAt_two_mul_imActionPaper {M alpha : ℝ} (hα : alpha < 4 * M ^ 2) :
    HasDerivAt (fun w : ℝ ↦ 2 * imActionPaper M alpha w) (hawkingTempPaper M alpha)⁻¹ 0 := by
  have heq : (fun w : ℝ ↦ 2 * imActionPaper M alpha w) =ᶠ[𝓝 0]
      fun w : ℝ ↦ 2 * (2 * imActionCorrected M alpha w) :=
    Filter.Eventually.of_forall fun w ↦ by dsimp only; rw [imActionPaper_def]
  refine (((hasDerivAt_two_mul_imActionCorrected hα).const_mul 2).congr_of_eventuallyEq
    heq).congr_deriv ?_; rw [hawkingTempPaper_inv_eq]

end Papers.arxiv_2407_19268

end

end
