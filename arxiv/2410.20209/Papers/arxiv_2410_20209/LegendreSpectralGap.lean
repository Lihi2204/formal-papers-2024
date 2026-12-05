module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Jian-Yang Zhang,
   "On a pointwise inequality for even Legendre polynomials in high dimensional spheres",
   arXiv:2410.20209v1, https://arxiv.org/abs/2410.20209v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
public import Papers.arxiv_2410_20209.SphericalBoltzmann

import Papers.arxiv_2410_20209.TrigonometricBounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Spectral-Gap Pointwise Inequalities for Even Spherical Legendre Polynomials

Establishes the adjacent even-degree spectral-gap pointwise inequality for normalized spherical
Legendre (Gegenbauer) polynomials $P_\ell^{(d)}$ on $[-1, 1]$ across all ambient dimensions
$d \ge 2$, derives the Imbert–Silvestre–Villani pointwise inequality by telescoping summation, and
deduces the Boltzmann–Laplace eigenvalue comparison together with the spherical Poincaré quadratic
and jump inequalities on antipodally even $C^2$ functions on
$\mathbb{S}^{d-1} \subset \mathbb{R}^d$.

## Main declarations

* **Sphere-volume ratio and Gamma moment evaluations (`Polynomial`)**:
  `Polynomial.roundSphereVolume_sub_three_div_sub_two`,
  `Polynomial.integral_one_sub_sq_rpow_sub_four`,
  `Polynomial.integral_one_sub_sq_mul_rpow_sub_four`,
  `Polynomial.roundSphereVolume_ratio_mul_integral_gap`.
* **Degree-two identity, sign-slip counterexamples, and spectral-gap ratio (`Polynomial`)**:
  `Polynomial.eval_sphericalGegenbauerPoly_two_eq`,
  `Polynomial.one_sub_eval_sphericalGegenbauerPoly_two`,
  `Polynomial.eval_sphericalGegenbauerPoly_two_ne_add`,
  `Polynomial.eval_sphericalGegenbauerPoly_three_two_zero_ne_add`,
  `Polynomial.sphereEigenvalue_even_gap_mul_one_sub_two`.
* **Adjacent spectral-gap and telescoping Legendre inequalities (`Polynomial`, `MvPolynomial`)**:
  `Polynomial.sphericalGegenbauerPoly_even_sub_le`,
  `MvPolynomial.axialSphericalHarmonic_even_sub_le`,
  `Polynomial.sphericalGegenbauerPoly_even_sub_zero`,
  `Polynomial.one_sub_eval_sphericalGegenbauerPoly_even_eq_sum`,
  `Polynomial.one_sub_sphericalGegenbauerPoly_even_le`,
  `MvPolynomial.one_sub_axialSphericalHarmonic_even_le`,
  `Polynomial.not_one_sub_sphericalGegenbauerPoly_one_le`.
* **Boltzmann–Laplace eigenvalue comparison and spherical Poincaré inequalities (`MeasureTheory`)**:
  `MeasureTheory.boltzmannSphereEigenvalue_even_sub_le`,
  `MeasureTheory.boltzmannSphereEigenvalue_even_div_le`,
  `MeasureTheory.two_mul_boltzmann_poincare_le_laplaceBeltrami`,
  `MeasureTheory.boltzmann_poincare_jump_le_laplaceBeltrami`,
  `MeasureTheory.boltzmann_poincare_jump_le_mgradient_sq`,
  `MeasureTheory.boltzmann_poincare_le_laplaceBeltrami`.
* **Intended-domain joint non-vacuity and antipodal-evenness sharpness (`MeasureTheory`)**:
  `MeasureTheory.boltzmannSphereEigenvalue_const_one`,
  `MeasureTheory.boltzmann_poincare_nonvacuous_dim_three`,
  `MeasureTheory.not_boltzmann_poincare_axialSphericalHarmonic_one`.

## Source correspondence

* `main.tex` (`arXiv:2410.20209v1`):
  * Imbert–Silvestre–Villani even Legendre inequality (`\label{prop:Imb}`,
    `\label{Legendre estimate}`, lines 75–83) and telescoping derivation (Remark 3, lines 104–106):
    `Polynomial.sphericalGegenbauerPoly_even_sub_zero`,
    `Polynomial.one_sub_eval_sphericalGegenbauerPoly_even_eq_sum`,
    `Polynomial.one_sub_sphericalGegenbauerPoly_even_le`,
    `MvPolynomial.one_sub_axialSphericalHarmonic_even_le`.
  * Boltzmann–Laplace eigenvalue comparison (`\label{eigencomp}`, eq. (2), line 87) and spherical
    Poincaré inequalities on antipodally even functions (lines 90–94):
    `MeasureTheory.boltzmannSphereEigenvalue_even_sub_le`,
    `MeasureTheory.boltzmannSphereEigenvalue_even_div_le`,
    `MeasureTheory.two_mul_boltzmann_poincare_le_laplaceBeltrami`,
    `MeasureTheory.boltzmann_poincare_jump_le_laplaceBeltrami`,
    `MeasureTheory.boltzmann_poincare_jump_le_mgradient_sq`,
    `MeasureTheory.boltzmann_poincare_le_laplaceBeltrami`.
  * Adjacent even Legendre spectral-gap inequality (`\label{p:LegPolGap}`,
    `\label{improved Legendre estimate}`, lines 97–102):
    `Polynomial.sphericalGegenbauerPoly_even_sub_le`,
    `MvPolynomial.axialSphericalHarmonic_even_sub_le`.
  * Laplace integral representation (`\label{integral formula for LP}`, Lemma 5, lines 127–131,
    re-exporting `Polynomial.eval_sphericalGegenbauerPoly_eq_roundSphereVolume_laplace_integral` and
    `Polynomial.eval_sphericalGegenbauerPoly_eq_roundSphereVolume_re_laplace_integral` with
    dimensional sphere-area formula `TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma`):
    `Polynomial.roundSphereVolume_sub_three_div_sub_two`.
  * Gamma moment evaluations, degree-two evaluation, and spectral-gap ratio identity (lines
    171–181):
    `Polynomial.integral_one_sub_sq_rpow_sub_four`,
    `Polynomial.integral_one_sub_sq_mul_rpow_sub_four`,
    `Polynomial.roundSphereVolume_ratio_mul_integral_gap`,
    `Polynomial.eval_sphericalGegenbauerPoly_two_eq`,
    `Polynomial.one_sub_eval_sphericalGegenbauerPoly_two`,
    `Polynomial.sphereEigenvalue_even_gap_mul_one_sub_two`.

## Formalization notes

* Line 179 contains a sign typographical slip in an intermediate step, writing
  $P_2(x) = x^2 + \frac{1 - x^2}{d - 1}$ instead of $P_2(x) = x^2 - \frac{1 - x^2}{d - 1}
  = \frac{d x^2 - 1}{d - 1}$. The immediately following line 180 uses the corrected formula
  $1 - P_2(x) = \frac{d}{d - 1}(1 - x^2)$, so the main inequality in `\label{p:LegPolGap}` is
  unaffected. Both the corrected identity (`Polynomial.eval_sphericalGegenbauerPoly_two_eq`,
  `Polynomial.one_sub_eval_sphericalGegenbauerPoly_two`) and explicit disproofs of the `+` sign
  across all $d \ge 2$ and $x \in (-1, 1)$ (`Polynomial.eval_sphericalGegenbauerPoly_two_ne_add`,
  `Polynomial.eval_sphericalGegenbauerPoly_three_two_zero_ne_add`) are formalized below.
-/

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Module Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Polynomial RealInnerProductSpace

local notation "EuclFin " d:arg => EuclideanSpace ℝ (Fin d)
local notation "SphereFin " d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "sphereVol " d:arg =>
  MeasureTheory.Measure.toSphere
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))

namespace Papers.arxiv_2410_20209

namespace Polynomial

open _root_.Polynomial

/-! ### Section 1: Laplace Integral Representation and Gamma Moment Evaluations (`3 ≤ d`) -/

section LaplaceAndGammaMoments

/-- Ratio of unit round sphere areas `|S^{d - 3}| / |S^{d - 2}|` (`3 ≤ d`) in terms of Euler's
Gamma function: `Γ((d + 1) / 2 - 1) / (√π * Γ(d / 2 - 1))`. -/
theorem roundSphereVolume_sub_three_div_sub_two {d : ℕ} (hd : 3 ≤ d) :
    TauCeti.roundSphereVolume (d - 3) / TauCeti.roundSphereVolume (d - 2) =
      Real.Gamma (((d : ℝ) + 1) / 2 - 1) /
        (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2 - 1)) := by
  set a : ℝ := (d : ℝ) / 2 - 1
  have ha : 0 < a := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    dsimp only [a]; linarith
  have h1 : (((d - 3 : ℕ) : ℝ) + 1) / 2 = a := by
    rw [Nat.cast_sub hd]; dsimp only [a]; norm_num; ring
  have h2 : (((d - 2 : ℕ) : ℝ) + 1) / 2 = a + 1 / 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]; dsimp only [a]; norm_num; ring
  have h2' : ((d : ℝ) + 1) / 2 - 1 = a + 1 / 2 := by dsimp only [a]; ring
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, h1, h2, h2',
    Real.rpow_add Real.pi_pos, ← Real.sqrt_eq_rpow]
  have hpi_pow : Real.pi ^ a ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos a).ne'
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΓa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hΓhalf : Real.Gamma (a + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hpi_pow, hsqrt_pi, hΓa, hΓhalf]

/-- Zeroth Gegenbauer weight integral (`3 ≤ d`):
$$\int_{-1}^1 (1 - s^2)^{(d - 4)/2}\,ds
  = \sqrt{\pi}\,\frac{\Gamma(d/2 - 1)}{\Gamma((d + 1)/2 - 1)}.$$ -/
theorem integral_one_sub_sq_rpow_sub_four {d : ℕ} (hd : 3 ≤ d) :
    ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2) =
      Real.sqrt Real.pi *
        (Real.Gamma ((d : ℝ) / 2 - 1) / Real.Gamma (((d : ℝ) + 1) / 2 - 1)) := by
  have ha : 0 < (d : ℝ) / 2 - 1 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  rw [show ((d : ℝ) - 4) / 2 = ((d : ℝ) / 2 - 1) - 1 by ring,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    TauCeti.integral_Ioo_one_sub_sq_rpow ha, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + ((d : ℝ) / 2 - 1) = ((d : ℝ) + 1) / 2 - 1 by ring, mul_div_assoc]

/-- Shifted Gegenbauer weight integral (`3 ≤ d`):
$$\int_{-1}^1 (1 - s^2)(1 - s^2)^{(d - 4)/2}\,ds
  = \sqrt{\pi}\,\frac{\Gamma(d/2)}{\Gamma((d + 1)/2)}.$$ -/
theorem integral_one_sub_sq_mul_rpow_sub_four {d : ℕ} (hd : 3 ≤ d) :
    ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) * (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2) =
      Real.sqrt Real.pi * (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) := by
  have ha : 0 < (d : ℝ) / 2 :=
    div_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (Nat.ofNat_le_cast.mpr hd)) two_pos
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn (fun s : ℝ ↦ (1 - s ^ 2) * (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2))
      (fun s : ℝ ↦ (1 - s ^ 2) ^ ((d : ℝ) / 2 - 1)) (Ioo (-1 : ℝ) 1) := fun s hs ↦ by
    have hs2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    dsimp only
    conv_lhs => lhs; rw [← Real.rpow_one (1 - s ^ 2)]
    rw [← Real.rpow_add hs2]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, TauCeti.integral_Ioo_one_sub_sq_rpow ha,
    ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + (d : ℝ) / 2 = ((d : ℝ) + 1) / 2 by ring, mul_div_assoc]

/-- Exact evaluation of the weighted spectral-gap integral (`3 ≤ d`):
$$\frac{\omega_{d-3}}{\omega_{d-2}} (1 - x^2)
  \int_{-1}^1 \bigl(4\ell + 2 - (4\ell + 1)(1 - s^2)\bigr)(1 - s^2)^{(d - 4)/2}\,ds
  = \frac{4\ell + d}{d - 1}(1 - x^2).$$ -/
theorem roundSphereVolume_ratio_mul_integral_gap {d : ℕ} (hd : 3 ≤ d) (ℓ : ℕ) (x : ℝ) :
    (TauCeti.roundSphereVolume (d - 3) / TauCeti.roundSphereVolume (d - 2)) * (1 - x ^ 2) *
      (∫ s in (-1 : ℝ)..1,
        (4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2)) *
          (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2)) =
      ((4 * (ℓ : ℝ) + (d : ℝ)) / ((d : ℝ) - 1)) * (1 - x ^ 2) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have ha : 0 < (d : ℝ) / 2 - 1 := by linarith
  have hb : 0 < ((d : ℝ) + 1) / 2 - 1 := by linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hint_w : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2))
      volume (-1) 1 := by
    rw [show ((d : ℝ) - 4) / 2 = ((d : ℝ) / 2 - 1) - 1 by ring]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)
  have hint_w1 : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s ^ 2) * (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2)) volume (-1) 1 :=
    hint_w.continuousOn_mul (by fun_prop)
  have hsplit : (fun s : ℝ ↦
        (4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2)) *
          (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2)) =
      fun s ↦ (4 * (ℓ : ℝ) + 2) * (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2) -
        (4 * (ℓ : ℝ) + 1) * ((1 - s ^ 2) * (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2)) := by
    ext s; ring
  rw [hsplit,
    intervalIntegral.integral_sub (hint_w.const_mul _) (hint_w1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_sub_sq_rpow_sub_four hd, integral_one_sub_sq_mul_rpow_sub_four hd,
    roundSphereVolume_sub_three_div_sub_two hd]
  have hΓ_num : Real.Gamma ((d : ℝ) / 2) = ((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2 - 1) := by
    conv_lhs => rw [show (d : ℝ) / 2 = ((d : ℝ) / 2 - 1) + 1 by ring]
    exact Real.Gamma_add_one ha.ne'
  have hΓ_den : Real.Gamma (((d : ℝ) + 1) / 2) =
      (((d : ℝ) + 1) / 2 - 1) * Real.Gamma (((d : ℝ) + 1) / 2 - 1) := by
    conv_lhs => rw [show ((d : ℝ) + 1) / 2 = (((d : ℝ) + 1) / 2 - 1) + 1 by ring]
    exact Real.Gamma_add_one hb.ne'
  set G₁ : ℝ := Real.Gamma ((d : ℝ) / 2 - 1)
  set G₂ : ℝ := Real.Gamma (((d : ℝ) + 1) / 2 - 1)
  change Real.Gamma ((d : ℝ) / 2) = ((d : ℝ) / 2 - 1) * G₁ at hΓ_num
  change Real.Gamma (((d : ℝ) + 1) / 2) = (((d : ℝ) + 1) / 2 - 1) * G₂ at hΓ_den
  change _ / (Real.sqrt Real.pi * G₁) * (1 - x ^ 2) *
      ((4 * (ℓ : ℝ) + 2) * (Real.sqrt Real.pi * (G₁ / G₂)) -
        (4 * (ℓ : ℝ) + 1) * (Real.sqrt Real.pi *
          (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)))) = _
  rw [hΓ_num, hΓ_den]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG1_ne : G₁ ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG2_ne : G₂ ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hb_ne : ((d : ℝ) + 1) / 2 - 1 ≠ 0 := hb.ne'
  have hfrac : ((d : ℝ) / 2 - 1) / (((d : ℝ) + 1) / 2 - 1) = ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
    rw [div_eq_div_iff hb_ne hd1_ne]; ring
  calc G₂ / (Real.sqrt Real.pi * G₁) * (1 - x ^ 2) *
        ((4 * (ℓ : ℝ) + 2) * (Real.sqrt Real.pi * (G₁ / G₂)) -
          (4 * (ℓ : ℝ) + 1) * (Real.sqrt Real.pi *
            (((d : ℝ) / 2 - 1) * G₁ / ((((d : ℝ) + 1) / 2 - 1) * G₂))))
      = (4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (((d : ℝ) / 2 - 1) / (((d : ℝ) + 1) / 2 - 1))) *
          (1 - x ^ 2) := by
        field_simp [hsqrt_pi, hG1_ne, hG2_ne, hb_ne]
    _ = (4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (((d : ℝ) - 2) / ((d : ℝ) - 1))) * (1 - x ^ 2) := by
        rw [hfrac]
    _ = ((4 * (ℓ : ℝ) + (d : ℝ)) / ((d : ℝ) - 1)) * (1 - x ^ 2) := by
        field_simp [hd1_ne]; ring

end LaplaceAndGammaMoments

/-! ### Section 2: Degree-Two Identity, Sign-Slip Disproofs, and Spectral-Gap Ratio (`2 ≤ d`) -/

section DegreeTwoAndGapRatio

/-- Degree-two normalized spherical Legendre polynomial identity (`2 ≤ d`):
$$P_2^{(d)}(x) = x^2 - \frac{1 - x^2}{d - 1}.$$ -/
theorem eval_sphericalGegenbauerPoly_two_eq {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x = x ^ 2 - (1 - x ^ 2) / ((d : ℝ) - 1) := by
  have hd1_ne : (d : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.mpr hd)).ne'
  rw [sphericalGegenbauerPoly_two]
  simp only [eval_mul, eval_sub, eval_C, eval_pow, eval_X, eval_one]
  field_simp [hd1_ne]
  ring

/-- Complement of the degree-two normalized spherical Legendre polynomial (`2 ≤ d`):
$$1 - P_2^{(d)}(x) = \frac{d}{d - 1}(1 - x^2).$$ -/
theorem one_sub_eval_sphericalGegenbauerPoly_two {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x =
      ((d : ℝ) / ((d : ℝ) - 1)) * (1 - x ^ 2) := by
  have hd1_ne : (d : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.mpr hd)).ne'
  rw [eval_sphericalGegenbauerPoly_two_eq hd x]
  field_simp [hd1_ne]
  ring

/-- Disproof of the `+` sign typographical slip for all ambient dimensions `2 ≤ d` and all interior
points `x ∈ (-1, 1)`: `P_2^{(d)}(x) ≠ x^2 + (1 - x^2) / (d - 1)`. -/
theorem eval_sphericalGegenbauerPoly_two_ne_add {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x ≠
      x ^ 2 + (1 - x ^ 2) / ((d : ℝ) - 1) := by
  rw [eval_sphericalGegenbauerPoly_two_eq hd x]
  have hd1_pos : 0 < (d : ℝ) - 1 :=
    sub_pos.mpr (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.mpr hd))
  have hx2_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hquot_pos : 0 < (1 - x ^ 2) / ((d : ℝ) - 1) := div_pos hx2_pos hd1_pos
  intro heq
  linarith

/-- Concrete counterexample at `d = 3`, `x = 0 ∈ [-1, 1]`: `P_2^{(3)}(0) = -1 / 2 ≠ +1 / 2`. -/
theorem eval_sphericalGegenbauerPoly_three_two_zero_ne_add :
    (Polynomial.sphericalGegenbauerPoly ℝ 3 2).eval 0 ≠
      (0 : ℝ) ^ 2 + (1 - (0 : ℝ) ^ 2) / ((3 : ℝ) - 1) :=
  eval_sphericalGegenbauerPoly_two_ne_add (by decide : 2 ≤ 3)
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)

/-- Spectral-gap eigenvalue ratio identity (`2 ≤ d`):
$$\frac{\lambda_{2(\ell + 1)} - \lambda_{2\ell}}{\lambda_2}\bigl(1 - P_2^{(d)}(x)\bigr)
  = \frac{4\ell + d}{d - 1}(1 - x^2).$$ -/
theorem sphereEigenvalue_even_gap_mul_one_sub_two {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (x : ℝ) :
    ((TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * (ℓ + 1)) -
        TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ)) /
      TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
      (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x) =
      ((4 * (ℓ : ℝ) + (d : ℝ)) / ((d : ℝ) - 1)) * (1 - x ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    lt_of_lt_of_le zero_lt_two (Nat.ofNat_le_cast.mpr hd)
  have hd1_ne : (d : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (lt_of_lt_of_le one_lt_two (Nat.ofNat_le_cast.mpr hd)).ne'
  rw [MvPolynomial.sphereEigenvalue_sub_one_eq hd (2 * (ℓ + 1)),
    MvPolynomial.sphereEigenvalue_sub_one_eq hd (2 * ℓ),
    MvPolynomial.sphereEigenvalue_sub_one_eq hd 2,
    one_sub_eval_sphericalGegenbauerPoly_two hd x]
  push_cast
  field_simp [hd_pos.ne', hd1_ne]
  ring

end DegreeTwoAndGapRatio

/-! ### Section 3: Adjacent Even Legendre Spectral-Gap Inequality and Telescoping Bound -/

section LegendreSpectralGapInequality

/-- **Spectral-gap pointwise inequality for adjacent even spherical Legendre polynomials.** For
every ambient dimension `2 ≤ d`, index `1 ≤ ℓ`, and `x ∈ [-1, 1]`,
$$P_{2\ell}^{(d)}(x) - P_{2(\ell + 1)}^{(d)}(x)
  \le \frac{\lambda_{2(\ell + 1)} - \lambda_{2\ell}}{\lambda_2}\bigl(1 - P_2^{(d)}(x)\bigr).$$ -/
theorem sphericalGegenbauerPoly_even_sub_le {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Polynomial.sphericalGegenbauerPoly ℝ d (2 * ℓ)).eval x -
      (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (ℓ + 1))).eval x ≤
      ((TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * (ℓ + 1)) -
          TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ)) /
        TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
        (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x) := by
  by_cases hd2 : d = 2
  · subst hd2
    set Θ : ℝ := Real.arccos x
    have hcos : Real.cos Θ = x := Real.cos_arccos hx.1 hx.2
    rw [← hcos, eval_sphericalGegenbauerPoly_two_dim_cos,
      eval_sphericalGegenbauerPoly_two_dim_cos, eval_sphericalGegenbauerPoly_two_dim_cos,
      MvPolynomial.sphereEigenvalue_sub_one_eq (by decide : 2 ≤ 2) (2 * (ℓ + 1)),
      MvPolynomial.sphereEigenvalue_sub_one_eq (by decide : 2 ≤ 2) (2 * ℓ),
      MvPolynomial.sphereEigenvalue_sub_one_eq (by decide : 2 ≤ 2) 2]
    have hgap2 : (((2 * (ℓ + 1) : ℕ) : ℝ) * (((2 * (ℓ + 1) : ℕ) : ℝ) + (2 : ℕ) - 2) -
        ((2 * ℓ : ℕ) : ℝ) * (((2 * ℓ : ℕ) : ℝ) + (2 : ℕ) - 2)) /
        ((2 : ℕ) * (((2 : ℕ) : ℝ) + (2 : ℕ) - 2)) = 2 * (ℓ : ℝ) + 1 := by
      push_cast; ring
    rw [hgap2, show ((2 * ℓ : ℕ) : ℝ) * Θ = 2 * (ℓ : ℝ) * Θ by push_cast; ring,
      show ((2 * (ℓ + 1) : ℕ) : ℝ) * Θ = 2 * ((ℓ : ℝ) + 1) * Θ by push_cast; ring,
      show ((2 : ℕ) : ℝ) * Θ = 2 * Θ by push_cast; ring]
    exact Real.cos_two_mul_sub_cos_two_mul_succ_le ℓ Θ
  · have hd3 : 3 ≤ d := by omega
    have hlam : 0 < ((d : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd3
      linarith
    have hexp : ((d : ℝ) - 4) / 2 = ((d : ℝ) - 2) / 2 - 1 := by ring
    set c : ℝ := TauCeti.roundSphereVolume (d - 3) / TauCeti.roundSphereVolume (d - 2)
    have hc_pos : 0 < c :=
      div_pos (TauCeti.roundSphereVolume_pos _) (TauCeti.roundSphereVolume_pos _)
    let z : ℝ → ℂ := fun s ↦ (x : ℂ) + Complex.I * (s : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
    let w : ℝ → ℝ := fun s ↦ (1 - s ^ 2) ^ (((d : ℝ) - 4) / 2)
    have hint1 : IntervalIntegrable (fun s ↦ (z s ^ (2 * ℓ)).re * w s) volume (-1) 1 := by
      dsimp only [z, w]; rw [hexp]
      exact intervalIntegrable_re_laplaceGegenbauer hlam x (2 * ℓ)
    have hint2 : IntervalIntegrable (fun s ↦ (z s ^ (2 * (ℓ + 1))).re * w s) volume (-1) 1 := by
      dsimp only [z, w]; rw [hexp]
      exact intervalIntegrable_re_laplaceGegenbauer hlam x (2 * (ℓ + 1))
    have hw_int : IntervalIntegrable w volume (-1) 1 := by
      dsimp only [w]; rw [hexp]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
        (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hlam)
    have hint_rhs : IntervalIntegrable
        (fun s ↦ (1 - x ^ 2) *
          ((4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2)) * w s)) volume (-1) 1 :=
      (hw_int.continuousOn_mul (by fun_prop)).const_mul (1 - x ^ 2)
    rw [eval_sphericalGegenbauerPoly_eq_roundSphereVolume_re_laplace_integral hd3 (2 * ℓ) hx,
      eval_sphericalGegenbauerPoly_eq_roundSphereVolume_re_laplace_integral hd3 (2 * (ℓ + 1)) hx]
    change c * (∫ s in (-1 : ℝ)..1, (z s ^ (2 * ℓ)).re * w s) -
        c * (∫ s in (-1 : ℝ)..1, (z s ^ (2 * (ℓ + 1))).re * w s) ≤ _
    rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
    have hmono : (∫ s in (-1 : ℝ)..1, (z s ^ (2 * ℓ)).re * w s - (z s ^ (2 * (ℓ + 1))).re * w s) ≤
        ∫ s in (-1 : ℝ)..1, (1 - x ^ 2) *
          ((4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2)) * w s) := by
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (hint1.sub hint2) hint_rhs fun s hs ↦ ?_
      have hw_nonneg : 0 ≤ w s := Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
      have hre_le := Complex.re_pow_two_mul_sub_pow_two_mul_succ_le hℓ hx hs
      have halg : (4 * (ℓ : ℝ) + 2) * s ^ 2 * (1 - x ^ 2) + (1 - x ^ 2) * (1 - s ^ 2) =
          (1 - x ^ 2) * (4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2)) := by ring
      rw [← sub_mul, ← Complex.sub_re]
      calc (z s ^ (2 * ℓ) - z s ^ (2 * (ℓ + 1))).re * w s
          ≤ ((1 - x ^ 2) * (4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2))) * w s :=
            mul_le_mul_of_nonneg_right (hre_le.trans_eq halg) hw_nonneg
        _ = (1 - x ^ 2) * ((4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2)) * w s) :=
            mul_assoc _ _ _
    calc c * (∫ s in (-1 : ℝ)..1, (z s ^ (2 * ℓ)).re * w s - (z s ^ (2 * (ℓ + 1))).re * w s)
        ≤ c * ∫ s in (-1 : ℝ)..1, (1 - x ^ 2) *
            ((4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2)) * w s) :=
          mul_le_mul_of_nonneg_left hmono hc_pos.le
      _ = c * (1 - x ^ 2) * ∫ s in (-1 : ℝ)..1,
            (4 * (ℓ : ℝ) + 2 - (4 * (ℓ : ℝ) + 1) * (1 - s ^ 2)) * w s := by
          rw [intervalIntegral.integral_const_mul, mul_assoc]
      _ = ((4 * (ℓ : ℝ) + (d : ℝ)) / ((d : ℝ) - 1)) * (1 - x ^ 2) :=
          roundSphereVolume_ratio_mul_integral_gap hd3 ℓ x
      _ = ((TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * (ℓ + 1)) -
              TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ)) /
            TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
            (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x) :=
          (sphereEigenvalue_even_gap_mul_one_sub_two hd ℓ x).symm

/-- Base-case `ℓ = 0` exact equality for the adjacent even Legendre difference (`2 ≤ d`):
$$P_0^{(d)}(x) - P_2^{(d)}(x)
  = \frac{\lambda_2 - \lambda_0}{\lambda_2}\bigl(1 - P_2^{(d)}(x)\bigr).$$ -/
theorem sphericalGegenbauerPoly_even_sub_zero {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    (Polynomial.sphericalGegenbauerPoly ℝ d (2 * 0)).eval x -
      (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (0 + 1))).eval x =
      ((TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * (0 + 1)) -
          TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * 0)) /
        TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
        (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    lt_of_lt_of_le zero_lt_two (Nat.ofNat_le_cast.mpr hd)
  have hlam2 : TauCeti.Mostow.sphereEigenvalue (d - 1) 2 ≠ 0 := by
    rw [MvPolynomial.sphereEigenvalue_sub_one_eq hd 2]
    push_cast
    nlinarith [hd_pos]
  simp only [mul_zero, zero_add, mul_one, sphericalGegenbauerPoly_zero, eval_one,
    TauCeti.Mostow.sphereEigenvalue_zero, sub_zero, div_self hlam2, one_mul]

/-- Telescoping summation identity for even spherical Legendre polynomials:
$$1 - P_{2\ell}^{(d)}(x) = \sum_{k = 0}^{\ell - 1}
  \bigl(P_{2k}^{(d)}(x) - P_{2(k + 1)}^{(d)}(x)\bigr).$$ -/
theorem one_sub_eval_sphericalGegenbauerPoly_even_eq_sum (d ℓ : ℕ) (x : ℝ) :
    1 - (Polynomial.sphericalGegenbauerPoly ℝ d (2 * ℓ)).eval x =
      ∑ k ∈ Finset.range ℓ,
        ((Polynomial.sphericalGegenbauerPoly ℝ d (2 * k)).eval x -
          (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (k + 1))).eval x) := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

private lemma sphereEigenvalue_even_eq_sum_gap (m ℓ : ℕ) :
    TauCeti.Mostow.sphereEigenvalue m (2 * ℓ) =
      ∑ k ∈ Finset.range ℓ,
        (TauCeti.Mostow.sphereEigenvalue m (2 * (k + 1)) -
          TauCeti.Mostow.sphereEigenvalue m (2 * k)) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

/-- **Imbert–Silvestre–Villani pointwise inequality for even spherical Legendre polynomials.**
Obtained by telescoping `Polynomial.sphericalGegenbauerPoly_even_sub_le` from `0` to `ℓ - 1`:
for every ambient dimension `2 ≤ d`, index `1 ≤ ℓ`, and `x ∈ [-1, 1]`,
$$1 - P_{2\ell}^{(d)}(x) \le \frac{\lambda_{2\ell}}{\lambda_2}\bigl(1 - P_2^{(d)}(x)\bigr).$$ -/
theorem one_sub_sphericalGegenbauerPoly_even_le {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 - (Polynomial.sphericalGegenbauerPoly ℝ d (2 * ℓ)).eval x ≤
      (TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) /
        TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
        (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x) := by
  have hℓ_eq : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ).symm
  rw [hℓ_eq, one_sub_eval_sphericalGegenbauerPoly_even_eq_sum, Finset.sum_range_succ']
  let termR : ℕ → ℝ := fun k ↦
    ((TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * (k + 1)) -
        TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * k)) /
      TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
      (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x)
  have hsum_le :
      ∑ j ∈ Finset.range (ℓ - 1),
          ((Polynomial.sphericalGegenbauerPoly ℝ d (2 * (j + 1))).eval x -
            (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (j + 1 + 1))).eval x) ≤
        ∑ j ∈ Finset.range (ℓ - 1), termR (j + 1) :=
    Finset.sum_le_sum fun j _ ↦ sphericalGegenbauerPoly_even_sub_le hd (Nat.le_add_left 1 j) hx
  have h0 : (Polynomial.sphericalGegenbauerPoly ℝ d (2 * 0)).eval x -
      (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (0 + 1))).eval x = termR 0 :=
    sphericalGegenbauerPoly_even_sub_zero hd x
  calc (∑ j ∈ Finset.range (ℓ - 1),
          ((Polynomial.sphericalGegenbauerPoly ℝ d (2 * (j + 1))).eval x -
            (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (j + 1 + 1))).eval x)) +
        ((Polynomial.sphericalGegenbauerPoly ℝ d (2 * 0)).eval x -
          (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (0 + 1))).eval x)
      ≤ (∑ j ∈ Finset.range (ℓ - 1), termR (j + 1)) + termR 0 := by linarith
    _ = ∑ k ∈ Finset.range ((ℓ - 1) + 1), termR k :=
        (Finset.sum_range_succ' termR (ℓ - 1)).symm
    _ = (TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ((ℓ - 1) + 1)) /
          TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
          (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval x) := by
        dsimp only [termR]
        rw [← Finset.sum_mul, ← Finset.sum_div, ← sphereEigenvalue_even_eq_sum_gap]

/-- Parity sharpness of `Polynomial.one_sub_sphericalGegenbauerPoly_even_le`: for every ambient
dimension `2 ≤ d`, the odd degree-`1` polynomial violates the inequality at the antipode `x = -1 ∈
[-1, 1]` (`1 - P_1(-1) = 2 > 0 = (λ_1 / λ_2) * (1 - P_2(-1))`). -/
theorem not_one_sub_sphericalGegenbauerPoly_one_le {d : ℕ} (hd : 2 ≤ d) :
    ¬ (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 1).eval (-1) ≤
        (TauCeti.Mostow.sphereEigenvalue (d - 1) 1 /
          TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
          (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval (-1))) := by
  have hp2 : (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval (-1) = 1 := by
    rw [sphericalGegenbauerPoly_eval_neg ℝ d 2 1, eval_one_sphericalGegenbauerPoly ℝ hd 2]
    norm_num
  rw [sphericalGegenbauerPoly_one, eval_X, hp2]
  norm_num

end LegendreSpectralGapInequality

end Polynomial

/-! ### Section 4: Axial Spherical Harmonic Inequalities on $\mathbb{S}^{d-1}$ -/

namespace MvPolynomial

open _root_.MvPolynomial

section AxialHarmonicInequalities

private lemma inner_sphere_mem_Icc {d : ℕ} (u v : SphereFin d) :
    ⟪(u : EuclFin d), (v : EuclFin d)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have habs : |⟪(u : EuclFin d), (v : EuclFin d)⟫| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v] using
      abs_real_inner_le_norm (u : EuclFin d) (v : EuclFin d)
  exact abs_le.mp habs

/-- **Adjacent even-degree spectral-gap inequality for normalized axial spherical harmonics.** For
every `2 ≤ d`, `1 ≤ ℓ`, pole `e ∈ S^{d-1}`, and `σ ∈ S^{d-1}`,
$$Y_{2\ell}(\sigma) - Y_{2(\ell + 1)}(\sigma)
  \le \frac{\lambda_{2(\ell + 1)} - \lambda_{2\ell}}{\lambda_2}\bigl(1 - Y_2(\sigma)\bigr).$$ -/
theorem axialSphericalHarmonic_even_sub_le {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (e σ : SphereFin d) :
    (axialSphericalHarmonic hd (2 * ℓ) e : C(SphereFin d, ℝ)) σ -
      (axialSphericalHarmonic hd (2 * (ℓ + 1)) e : C(SphereFin d, ℝ)) σ ≤
      ((TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * (ℓ + 1)) -
          TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ)) /
        TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
        (1 - (axialSphericalHarmonic hd 2 e : C(SphereFin d, ℝ)) σ) := by
  simp only [axialSphericalHarmonic_apply]
  exact Polynomial.sphericalGegenbauerPoly_even_sub_le hd hℓ (inner_sphere_mem_Icc e σ)

/-- **Imbert–Silvestre–Villani pointwise inequality for normalized even axial spherical harmonics.**
For every `2 ≤ d`, `1 ≤ ℓ`, pole `e ∈ S^{d-1}`, and `σ ∈ S^{d-1}`,
$$1 - Y_{2\ell}(\sigma) \le \frac{\lambda_{2\ell}}{\lambda_2}\bigl(1 - Y_2(\sigma)\bigr).$$ -/
theorem one_sub_axialSphericalHarmonic_even_le {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (e σ : SphereFin d) :
    1 - (axialSphericalHarmonic hd (2 * ℓ) e : C(SphereFin d, ℝ)) σ ≤
      (TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) /
        TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
        (1 - (axialSphericalHarmonic hd 2 e : C(SphereFin d, ℝ)) σ) := by
  simp only [axialSphericalHarmonic_apply]
  exact Polynomial.one_sub_sphericalGegenbauerPoly_even_le hd hℓ (inner_sphere_mem_Icc e σ)

end AxialHarmonicInequalities

end MvPolynomial

/-! ### Section 5: Boltzmann–Laplace Eigenvalue Comparison and Spherical Poincaré Inequalities -/

namespace MeasureTheory

section EigenvalueComparisonAndPoincare

private lemma inner_mem_Icc {d : ℕ} (u v : SphereFin d) :
    ⟪(u : EuclFin d), (v : EuclFin d)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  have habs : |⟪(u : EuclFin d), (v : EuclFin d)⟫| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v] using
      abs_real_inner_le_norm (u : EuclFin d) (v : EuclFin d)
  exact abs_le.mp habs

private lemma integrable_one_sub_gegenbauer_mul_boltzmann {d : ℕ} (m : ℕ) (e : SphereFin d)
    {b : ℝ → ℝ}
    (hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d)) :
    MeasureTheory.Integrable
      (fun σ : SphereFin d ↦
        (1 - (Polynomial.sphericalGegenbauerPoly ℝ d m).eval ⟪(e : EuclFin d), (σ : EuclFin d)⟫) *
          b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d) := by
  let WC : C(SphereFin d, ℝ) :=
    ⟨fun σ ↦ 1 - (Polynomial.sphericalGegenbauerPoly ℝ d m).eval ⟪(e : EuclFin d), (σ : EuclFin d)⟫,
      continuous_const.sub
        ((Polynomial.sphericalGegenbauerPoly ℝ d m).continuous.comp (by fun_prop))⟩
  exact hb_int.bdd_mul WC.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ ↦ ContinuousMap.norm_coe_le_norm WC σ)

/-- **Adjacent even-mode spectral-gap comparison for the spherical Boltzmann operator (`2 ≤ d`).**
For any collision kernel `b ≥ 0` on `[-1, 1]` integrable against `volume.toSphere` and any `1 ≤ ℓ`,
$$\widetilde{\lambda}_{2(\ell + 1)} - \widetilde{\lambda}_{2\ell}
  \le \frac{\lambda_{2(\ell + 1)} - \lambda_{2\ell}}{\lambda_2}\,\widetilde{\lambda}_2.$$ -/
theorem boltzmannSphereEigenvalue_even_sub_le {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {b : ℝ → ℝ} (hb_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ b t) (e : SphereFin d)
    (hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d)) :
    MeasureTheory.boltzmannSphereEigenvalue d b (2 * (ℓ + 1)) -
      MeasureTheory.boltzmannSphereEigenvalue d b (2 * ℓ) ≤
      ((TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * (ℓ + 1)) -
          TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ)) /
        TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
        MeasureTheory.boltzmannSphereEigenvalue d b 2 := by
  set r : ℝ := (TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * (ℓ + 1)) -
      TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ)) /
    TauCeti.Mostow.sphereEigenvalue (d - 1) 2
  have hint_succ := integrable_one_sub_gegenbauer_mul_boltzmann (2 * (ℓ + 1)) e hb_int
  have hint_cur := integrable_one_sub_gegenbauer_mul_boltzmann (2 * ℓ) e hb_int
  have hint_two := (integrable_one_sub_gegenbauer_mul_boltzmann 2 e hb_int).const_mul r
  rw [boltzmannSphereEigenvalue_eq_integral hd b (2 * (ℓ + 1)) e,
    boltzmannSphereEigenvalue_eq_integral hd b (2 * ℓ) e,
    boltzmannSphereEigenvalue_eq_integral hd b 2 e,
    ← integral_sub hint_succ hint_cur, ← integral_const_mul]
  refine integral_mono (hint_succ.sub hint_cur) hint_two fun σ ↦ ?_
  dsimp only
  have hx := inner_mem_Icc e σ
  have hb_σ : 0 ≤ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫ := hb_nonneg _ hx
  have hgap := Polynomial.sphericalGegenbauerPoly_even_sub_le hd hℓ hx
  calc (1 - (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (ℓ + 1))).eval ⟪e.1, σ.1⟫) * b ⟪e.1, σ.1⟫ -
        (1 - (Polynomial.sphericalGegenbauerPoly ℝ d (2 * ℓ)).eval ⟪e.1, σ.1⟫) * b ⟪e.1, σ.1⟫
      = ((Polynomial.sphericalGegenbauerPoly ℝ d (2 * ℓ)).eval ⟪e.1, σ.1⟫ -
          (Polynomial.sphericalGegenbauerPoly ℝ d (2 * (ℓ + 1))).eval ⟪e.1, σ.1⟫) * b ⟪e.1, σ.1⟫ :=
        by ring
    _ ≤ (r * (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval ⟪e.1, σ.1⟫)) * b ⟪e.1, σ.1⟫ :=
        mul_le_mul_of_nonneg_right hgap hb_σ
    _ = r * ((1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval ⟪e.1, σ.1⟫) * b ⟪e.1, σ.1⟫) :=
        mul_assoc _ _ _

/-- **Boltzmann–Laplace even-eigenvalue ratio comparison (`2 ≤ d`).** For any collision kernel
`b ≥ 0` on `[-1, 1]` integrable against `volume.toSphere` and any `1 ≤ ℓ`,
$$\frac{\widetilde{\lambda}_{2\ell}}{\lambda_{2\ell}} \le \frac{\widetilde{\lambda}_2}{\lambda_2}.$$
-/
theorem boltzmannSphereEigenvalue_even_div_le {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {b : ℝ → ℝ} (hb_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ b t) (e : SphereFin d)
    (hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d)) :
    MeasureTheory.boltzmannSphereEigenvalue d b (2 * ℓ) /
      TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) ≤
      MeasureTheory.boltzmannSphereEigenvalue d b 2 /
        TauCeti.Mostow.sphereEigenvalue (d - 1) 2 := by
  have hlam_pos : 0 < TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) := by
    rw [MvPolynomial.sphereEigenvalue_sub_one_eq hd (2 * ℓ)]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    push_cast
    nlinarith
  rw [div_le_iff₀ hlam_pos, div_mul_eq_mul_div,
    mul_comm (MeasureTheory.boltzmannSphereEigenvalue d b 2) _, ← div_mul_eq_mul_div]
  set r : ℝ := TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) /
    TauCeti.Mostow.sphereEigenvalue (d - 1) 2
  have hint_cur := integrable_one_sub_gegenbauer_mul_boltzmann (2 * ℓ) e hb_int
  have hint_two := (integrable_one_sub_gegenbauer_mul_boltzmann 2 e hb_int).const_mul r
  rw [boltzmannSphereEigenvalue_eq_integral hd b (2 * ℓ) e,
    boltzmannSphereEigenvalue_eq_integral hd b 2 e, ← integral_const_mul]
  refine integral_mono hint_cur hint_two fun σ ↦ ?_
  dsimp only
  have hx := inner_mem_Icc e σ
  have hb_σ : 0 ≤ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫ := hb_nonneg _ hx
  calc (1 - (Polynomial.sphericalGegenbauerPoly ℝ d (2 * ℓ)).eval ⟪e.1, σ.1⟫) * b ⟪e.1, σ.1⟫
      ≤ (r * (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval ⟪e.1, σ.1⟫)) * b ⟪e.1, σ.1⟫ :=
        mul_le_mul_of_nonneg_right
          (Polynomial.one_sub_sphericalGegenbauerPoly_even_le hd hℓ hx) hb_σ
    _ = r * ((1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval ⟪e.1, σ.1⟫) * b ⟪e.1, σ.1⟫) :=
        mul_assoc _ _ _

/-- **Sharp spherical Boltzmann–Laplace Poincaré inequality (operator form with factor `2`).** For
any `2 ≤ d`, collision kernel `b ≥ 0` on `[-1, 1]` integrable against `volume.toSphere` with
`0 < boltzmannSphereEigenvalue d b 2`, and antipodally even `C²` function `f` on `S^{d-1}`,
$$2\,C_P(d, b)\int_{\mathbb{S}^{d-1}} \bigl(-\mathcal{B}_b(f)(\sigma)\bigr)\,f(\sigma)\,d\sigma
  \le \int_{\mathbb{S}^{d-1}} \bigl(-\Delta_{\mathbb{S}^{d-1}} f(\sigma)\bigr)\,
    f(\sigma)\,d\sigma.$$ -/
theorem two_mul_boltzmann_poincare_le_laplaceBeltrami {d : ℕ} (hd : 2 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {b : ℝ → ℝ}
    (hb_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ b t) (e : SphereFin d)
    (hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    (hb_pos : 0 < MeasureTheory.boltzmannSphereEigenvalue d b 2) {f : SphereFin d → ℝ}
    (hf_reg : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) 2 f) (hf_even : ∀ σ : SphereFin d, f (-σ) = f σ) :
    2 * MeasureTheory.boltzmannPoincareConst d b *
      (∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b f σ) * f σ ∂sphereVol d) ≤
      ∫ σ : SphereFin d,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) f σ) * f σ ∂sphereVol d := by
  have hd1 : 1 ≤ d := by omega
  have hB := (hasSum_boltzmannSphereEigenvalue_mul_sq_eq_integral_neg_boltzmannSphereOp_mul
    hd e hb_int hf_reg.continuous).mul_left (2 * MeasureTheory.boltzmannPoincareConst d b)
  have hL := MvPolynomial.hasSum_sphereEigenvalue_mul_sq_eq_integral_neg_laplaceBeltrami_mul
    hd1 hf_reg
  refine le_of_tendsto_of_tendsto hB hL
    (Filter.Eventually.of_forall fun s ↦ Finset.sum_le_sum fun idx _ ↦ ?_)
  rcases eq_or_ne idx.1 0 with h0 | hne0
  · simp [h0]
  · rcases Nat.even_or_odd idx.1 with ⟨ℓ, hℓ_add⟩ | hodd
    · have hm : idx.1 = 2 * ℓ := by omega
      have hℓ : 1 ≤ ℓ := by omega
      have hlam2_pos : 0 < TauCeti.Mostow.sphereEigenvalue (d - 1) 2 := by
        rw [MvPolynomial.sphereEigenvalue_sub_one_eq hd 2]
        have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
        push_cast; nlinarith
      have hlam_pos : 0 < TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) := by
        rw [MvPolynomial.sphereEigenvalue_sub_one_eq hd (2 * ℓ)]
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
        push_cast; nlinarith
      have hdiv := boltzmannSphereEigenvalue_even_div_le hd hℓ hb_nonneg e hb_int
      have hmul1 : MeasureTheory.boltzmannSphereEigenvalue d b (2 * ℓ) ≤
          (MeasureTheory.boltzmannSphereEigenvalue d b 2 /
            TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
            TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) :=
        (div_le_iff₀ hlam_pos).mp hdiv
      have hc_pos : 0 < TauCeti.Mostow.sphereEigenvalue (d - 1) 2 /
          MeasureTheory.boltzmannSphereEigenvalue d b 2 := div_pos hlam2_pos hb_pos
      have hmode : 2 * MeasureTheory.boltzmannPoincareConst d b *
            MeasureTheory.boltzmannSphereEigenvalue d b (2 * ℓ) ≤
          TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) := by
        rw [boltzmannPoincareConst_def,
          show 2 * ((1 / 2 : ℝ) * (TauCeti.Mostow.sphereEigenvalue (d - 1) 2 /
              MeasureTheory.boltzmannSphereEigenvalue d b 2)) =
            TauCeti.Mostow.sphereEigenvalue (d - 1) 2 /
              MeasureTheory.boltzmannSphereEigenvalue d b 2 by ring]
        calc (TauCeti.Mostow.sphereEigenvalue (d - 1) 2 /
                MeasureTheory.boltzmannSphereEigenvalue d b 2) *
              MeasureTheory.boltzmannSphereEigenvalue d b (2 * ℓ)
            ≤ (TauCeti.Mostow.sphereEigenvalue (d - 1) 2 /
                MeasureTheory.boltzmannSphereEigenvalue d b 2) *
              ((MeasureTheory.boltzmannSphereEigenvalue d b 2 /
                TauCeti.Mostow.sphereEigenvalue (d - 1) 2) *
                TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ)) :=
              mul_le_mul_of_nonneg_left hmul1 hc_pos.le
          _ = TauCeti.Mostow.sphereEigenvalue (d - 1) (2 * ℓ) := by
              field_simp [hlam2_pos.ne', hb_pos.ne']
      rw [hm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmode (sq_nonneg _)
    · rw [MvPolynomial.sphereFourierFinCoeff_eq_zero_of_even_of_odd hd1 hf_even hodd]
      simp

/-- **Spherical Boltzmann–Laplace Poincaré jump inequality on antipodally even `C²` functions.**
For any `2 ≤ d`, collision kernel `b ≥ 0` on `[-1, 1]` integrable against `volume.toSphere` with
`0 < boltzmannSphereEigenvalue d b 2`, and antipodally even `C²` function `f` on `S^{d-1}`,
$$C_P(d, b)\iint_{\mathbb{S}^{d-1} \times \mathbb{S}^{d-1}}
  (f(\sigma') - f(\sigma))^2\,b(\sigma' \cdot \sigma)\,d\sigma'\,d\sigma
  \le \int_{\mathbb{S}^{d-1}} \bigl(-\Delta_{\mathbb{S}^{d-1}} f(\sigma)\bigr)\,
    f(\sigma)\,d\sigma.$$ -/
theorem boltzmann_poincare_jump_le_laplaceBeltrami {d : ℕ} (hd : 2 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {b : ℝ → ℝ}
    (hb_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ b t) (e : SphereFin d)
    (hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    (hb_pos : 0 < MeasureTheory.boltzmannSphereEigenvalue d b 2) {f : SphereFin d → ℝ}
    (hf_reg : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) 2 f) (hf_even : ∀ σ : SphereFin d, f (-σ) = f σ) :
    MeasureTheory.boltzmannPoincareConst d b *
      (∫ σ : SphereFin d, ∫ σ' : SphereFin d,
        (f σ' - f σ) ^ 2 * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d ∂sphereVol d) ≤
      ∫ σ : SphereFin d,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) f σ) * f σ ∂sphereVol d := by
  have h2 := two_mul_boltzmann_poincare_le_laplaceBeltrami hd hb_nonneg e hb_int hb_pos
    hf_reg hf_even
  rw [integral_neg_boltzmannSphereOp_mul_self_eq hd e hb_int hf_reg.continuous] at h2
  linarith

/-- **Spherical Boltzmann–Dirichlet gradient Poincaré inequality on antipodally even `C²`
functions.** -/
theorem boltzmann_poincare_jump_le_mgradient_sq {d : ℕ} (hd : 2 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {b : ℝ → ℝ}
    (hb_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ b t) (e : SphereFin d)
    (hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    (hb_pos : 0 < MeasureTheory.boltzmannSphereEigenvalue d b 2) {f : SphereFin d → ℝ}
    (hf_reg : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) 2 f) (hf_even : ∀ σ : SphereFin d, f (-σ) = f σ) :
    MeasureTheory.boltzmannPoincareConst d b *
      (∫ σ : SphereFin d, ∫ σ' : SphereFin d,
        (f σ' - f σ) ^ 2 * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d ∂sphereVol d) ≤
      ∫ σ : SphereFin d, ‖TauCeti.Manifold.mgradient (𝓡 (d - 1)) f σ‖ ^ 2 ∂sphereVol d := by
  rw [← MvPolynomial.integral_neg_laplaceBeltrami_mul_eq_integral_norm_mgradient_sq
    (by omega : 1 ≤ d) hf_reg]
  exact boltzmann_poincare_jump_le_laplaceBeltrami hd hb_nonneg e hb_int hb_pos hf_reg hf_even

/-- **Spherical Poincaré quadratic-form inequality `(-Δ_{S^{d-1}}) ≥ C_P(d, b) (-ℬ_b)` on
antipodally even `C²` functions (`2 ≤ d`).** -/
theorem boltzmann_poincare_le_laplaceBeltrami {d : ℕ} (hd : 2 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {b : ℝ → ℝ}
    (hb_nonneg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ b t) (e : SphereFin d)
    (hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    (hb_pos : 0 < MeasureTheory.boltzmannSphereEigenvalue d b 2) {f : SphereFin d → ℝ}
    (hf_reg : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) 2 f) (hf_even : ∀ σ : SphereFin d, f (-σ) = f σ) :
    MeasureTheory.boltzmannPoincareConst d b *
      (∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b f σ) * f σ ∂sphereVol d) ≤
      ∫ σ : SphereFin d,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) f σ) * f σ ∂sphereVol d := by
  have h2 := two_mul_boltzmann_poincare_le_laplaceBeltrami hd hb_nonneg e hb_int hb_pos
    hf_reg hf_even
  have hlam2_pos : 0 < TauCeti.Mostow.sphereEigenvalue (d - 1) 2 := by
    rw [MvPolynomial.sphereEigenvalue_sub_one_eq hd 2]
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    push_cast; nlinarith
  have hCP_pos : 0 < MeasureTheory.boltzmannPoincareConst d b := by
    rw [boltzmannPoincareConst_def]
    positivity
  have hB_nonneg :
      0 ≤ ∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b f σ) * f σ ∂sphereVol d := by
    rw [integral_neg_boltzmannSphereOp_mul_self_eq hd e hb_int hf_reg.continuous]
    refine mul_nonneg (by norm_num) (integral_nonneg fun σ ↦ integral_nonneg fun σ' ↦ ?_)
    exact mul_nonneg (sq_nonneg _) (hb_nonneg _ (inner_mem_Icc σ' σ))
  nlinarith

end EigenvalueComparisonAndPoincare

/-! ### Section 6: Intended-Domain Joint Non-Vacuity and Antipodal-Evenness Sharpness -/

section NonVacuityAndSharpness

private lemma toSphere_real_univ_eq_roundSphereVolume {d : ℕ} (hd : 1 ≤ d) :
    (sphereVol d).real univ = TauCeti.roundSphereVolume (d - 1) := by
  have hfin : (Module.finrank ℝ (EuclFin d) : ℝ) / 2 = (((d - 1 : ℕ) : ℝ) + 1) / 2 := by
    rw [finrank_euclideanSpace_fin, Nat.cast_sub hd]
    norm_num
  rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, hfin,
    ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1),
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (d - 1)).le]

private lemma integral_axialSphericalHarmonic_eq_zero {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (e : SphereFin d) :
    ∫ σ : SphereFin d, (MvPolynomial.axialSphericalHarmonic hd ℓ e : C(SphereFin d, ℝ)) σ
      ∂sphereVol d = 0 := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      (MvPolynomial.axialSphericalHarmonic hd ℓ e).2 with ⟨P, hP, hPY⟩
  have h1_mem : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 0 := by
    refine MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
    · simpa using MvPolynomial.isHomogeneous_C (Fin d) (1 : ℝ)
    · exact (MvPolynomial.isHomogeneous_C (Fin d) (1 : ℝ)).laplacian_eq_zero_of_le_one
        (Nat.zero_le 1)
  have horth := MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hP h1_mem
    (Nat.ne_of_gt hℓ)
  rw [← horth]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
  dsimp only
  rw [← hPY, MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply, map_one, mul_one]

private lemma integral_axialSphericalHarmonic_sq_pos {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ)
    (e : SphereFin d) :
    0 < ∫ σ : SphereFin d,
      (MvPolynomial.axialSphericalHarmonic hd ℓ e : C(SphereFin d, ℝ)) σ ^ 2 ∂sphereVol d := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclFin d) := inferInstance
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ :=
    MvPolynomial.axialSphericalHarmonic hd ℓ e
  have hY_norm : 1 ≤ ‖(Y : C(SphereFin d, ℝ))‖ := by
    calc (1 : ℝ) = |(Y : C(SphereFin d, ℝ)) e| := by
          rw [MvPolynomial.axialSphericalHarmonic_apply_self hd ℓ e]; norm_num
      _ ≤ ‖(Y : C(SphereFin d, ℝ))‖ := ContinuousMap.norm_coe_le_norm (Y : C(SphereFin d, ℝ)) e
  have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp ℓ Y
  have hlp_pos :
      0 < ‖ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure (EuclFin d)) ℝ
        (Y : C(SphereFin d, ℝ))‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure (EuclFin d)) ℝ
        (Y : C(SphereFin d, ℝ))‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hnik
    linarith
  have hlp_sq : ‖ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure (EuclFin d)) ℝ
        (Y : C(SphereFin d, ℝ))‖ ^ 2 =
      ∫ σ : SphereFin d, (Y : C(SphereFin d, ℝ)) σ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclFin d) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Y : C(SphereFin d, ℝ)).coeFn_toAEEqFun
      (TauCeti.Probability.uniformSphereMeasure (EuclFin d))] with σ hY_ae
    have hY_eq : (ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure (EuclFin d)) ℝ
        (Y : C(SphereFin d, ℝ)) : SphereFin d → ℝ) σ = (Y : C(SphereFin d, ℝ)) σ := hY_ae
    rw [RCLike.inner_apply, conj_trivial, hY_eq, sq]
  have hunif_pos : 0 < ∫ σ : SphereFin d, (Y : C(SphereFin d, ℝ)) σ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclFin d) := by
    rw [← hlp_sq]; exact sq_pos_of_pos hlp_pos
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul] at hunif_pos
  have hint_nonneg : 0 ≤ ∫ σ : SphereFin d, (Y : C(SphereFin d, ℝ)) σ ^ 2 ∂sphereVol d :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hint_nonneg with hzero | hpos
  · rw [← hzero, mul_zero] at hunif_pos
    exact (lt_irrefl 0 hunif_pos).elim
  · exact hpos

/-- For the constant Maxwellian kernel `b = fun _ ↦ 1`, every positive-degree Boltzmann eigenvalue
`boltzmannSphereEigenvalue d (fun _ ↦ 1) ℓ` (`2 ≤ d`, `1 ≤ ℓ`) equals the round sphere area
`TauCeti.roundSphereVolume (d - 1)`. -/
theorem boltzmannSphereEigenvalue_const_one {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    MeasureTheory.boltzmannSphereEigenvalue d (fun _ ↦ 1) ℓ =
      TauCeti.roundSphereVolume (d - 1) := by
  let e := MvPolynomial.stdBasisSphere (by omega : 1 ≤ d)
  rw [boltzmannSphereEigenvalue_eq_integral hd (fun _ ↦ 1) ℓ e]
  simp only [mul_one]
  have hintY : Integrable
      (fun σ : SphereFin d ↦
        (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval ⟪(e : EuclFin d), (σ : EuclFin d)⟫)
      (sphereVol d) :=
    ((Polynomial.sphericalGegenbauerPoly ℝ d ℓ).continuous.comp
      (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub (integrable_const 1) hintY, integral_const, smul_eq_mul, mul_one,
    toSphere_real_univ_eq_roundSphereVolume (by omega : 1 ≤ d)]
  have hzero := integral_axialSphericalHarmonic_eq_zero hd hℓ e
  simp only [MvPolynomial.axialSphericalHarmonic_apply] at hzero
  rw [hzero, sub_zero]

/-- **Intended-domain joint non-vacuity and sharpness witness on
$\mathbb{S}^2 \subset \mathbb{R}^3$.** For `d = 3`, constant Maxwellian kernel `b = fun _ ↦ 1`,
and the degree-`2` normalized axial spherical harmonic
`Y₂ = axialSphericalHarmonic _ 2 (stdBasisSphere _)`, all hypotheses of the spherical
Boltzmann–Laplace Poincaré inequalities hold simultaneously on a genuinely non-constant
antipodally even smooth function with strictly positive Dirichlet energy, and both the sharp
factor-`2` operator inequality and the jump inequality hold with exact equality. -/
theorem boltzmann_poincare_nonvacuous_dim_three :
    let _ : Fact (Module.finrank ℝ (EuclFin 3) = (3 - 1) + 1) :=
      MvPolynomial.finrank_euclideanSpace_fin_sub_one_fact (by decide : 1 ≤ 3)
    let e₁ : SphereFin 3 := MvPolynomial.stdBasisSphere (by decide : 1 ≤ 3)
    let b : ℝ → ℝ := fun _ ↦ 1
    let f : SphereFin 3 → ℝ :=
      (MvPolynomial.axialSphericalHarmonic (by decide : 2 ≤ 3) 2 e₁ : C(SphereFin 3, ℝ))
    0 < MeasureTheory.boltzmannSphereEigenvalue 3 b 2 ∧
      ContMDiff (𝓡 (3 - 1)) 𝓘(ℝ) 2 f ∧
      (∀ σ : SphereFin 3, f (-σ) = f σ) ∧
      (∃ σ₁ σ₂ : SphereFin 3, f σ₁ ≠ f σ₂) ∧
      0 < ∫ σ : SphereFin 3,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (3 - 1)) f σ) * f σ ∂sphereVol 3 ∧
      2 * MeasureTheory.boltzmannPoincareConst 3 b *
        (∫ σ : SphereFin 3, (-MeasureTheory.boltzmannSphereOp b f σ) * f σ ∂sphereVol 3) =
        ∫ σ : SphereFin 3,
          (-TauCeti.Manifold.laplaceBeltrami (𝓡 (3 - 1)) f σ) * f σ ∂sphereVol 3 ∧
      MeasureTheory.boltzmannPoincareConst 3 b *
        (∫ σ : SphereFin 3, ∫ σ' : SphereFin 3,
          (f σ' - f σ) ^ 2 * b ⟪(σ' : EuclFin 3), (σ : EuclFin 3)⟫ ∂sphereVol 3 ∂sphereVol 3) =
        ∫ σ : SphereFin 3,
          (-TauCeti.Manifold.laplaceBeltrami (𝓡 (3 - 1)) f σ) * f σ ∂sphereVol 3 := by
  let _ : Fact (Module.finrank ℝ (EuclFin 3) = (3 - 1) + 1) :=
    MvPolynomial.finrank_euclideanSpace_fin_sub_one_fact (by decide : 1 ≤ 3)
  let e₁ : SphereFin 3 := MvPolynomial.stdBasisSphere (by decide : 1 ≤ 3)
  let b : ℝ → ℝ := fun _ ↦ 1
  let Y₂ := MvPolynomial.axialSphericalHarmonic (by decide : 2 ≤ 3) 2 e₁
  let f : SphereFin 3 → ℝ := (Y₂ : C(SphereFin 3, ℝ))
  have hb_eig : MeasureTheory.boltzmannSphereEigenvalue 3 b 2 = TauCeti.roundSphereVolume 2 :=
    boltzmannSphereEigenvalue_const_one (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)
  have hb_pos : 0 < MeasureTheory.boltzmannSphereEigenvalue 3 b 2 := by
    rw [hb_eig]; exact TauCeti.roundSphereVolume_pos 2
  have hf_reg : ContMDiff (𝓡 (3 - 1)) 𝓘(ℝ) 2 f :=
    (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule_fin Y₂.2).of_le (by simp)
  have hf_even : ∀ σ : SphereFin 3, f (-σ) = f σ := fun σ ↦ by
    dsimp only [f]
    rw [MvPolynomial.apply_neg_of_mem_sphericalHarmonicSubmodule Y₂.2 σ]
    norm_num
  have hf_nonconst : ∃ σ₁ σ₂ : SphereFin 3, f σ₁ ≠ f σ₂ := by
    let e₂ : SphereFin 3 := ⟨EuclideanSpace.single ⟨1, by decide⟩ 1, by simp⟩
    refine ⟨e₁, e₂, ?_⟩
    have hf1 : f e₁ = 1 := MvPolynomial.axialSphericalHarmonic_apply_self (by decide : 2 ≤ 3) 2 e₁
    have horth : ⟪(e₁ : EuclFin 3), (e₂ : EuclFin 3)⟫ = 0 := by
      simp [e₁, e₂, EuclideanSpace.inner_single_right]
    have hf2 : f e₂ = -1 / 2 := by
      dsimp only [f, Y₂]
      rw [MvPolynomial.axialSphericalHarmonic_apply, horth,
        Polynomial.sphericalGegenbauerPoly_three_two]
      norm_num
    rw [hf1, hf2]
    norm_num
  have hsq_pos : 0 < ∫ σ : SphereFin 3, f σ ^ 2 ∂sphereVol 3 :=
    integral_axialSphericalHarmonic_sq_pos (by decide : 2 ≤ 3) 2 e₁
  have hL_eval : (∫ σ : SphereFin 3,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (3 - 1)) f σ) * f σ ∂sphereVol 3) =
      TauCeti.Mostow.sphereEigenvalue (3 - 1) 2 * ∫ σ : SphereFin 3, f σ ^ 2 ∂sphereVol 3 := by
    have hpt (σ : SphereFin 3) :
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (3 - 1)) f σ) * f σ =
          TauCeti.Mostow.sphereEigenvalue (3 - 1) 2 * f σ ^ 2 := by
      dsimp only [f]
      rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule_fin
        (by decide : 1 ≤ 3) Y₂.2 σ]; ring
    simp_rw [hpt, integral_const_mul]
  have hlam2_val : TauCeti.Mostow.sphereEigenvalue (3 - 1) 2 = 6 := by
    rw [MvPolynomial.sphereEigenvalue_sub_one_eq (by decide : 2 ≤ 3) 2]; norm_num
  have hL_pos : 0 < ∫ σ : SphereFin 3,
      (-TauCeti.Manifold.laplaceBeltrami (𝓡 (3 - 1)) f σ) * f σ ∂sphereVol 3 := by
    rw [hL_eval, hlam2_val]; positivity
  have hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin 3 ↦ b ⟪(e₁ : EuclFin 3), (σ : EuclFin 3)⟫) (sphereVol 3) :=
    integrable_const 1
  have hB_eval : (∫ σ : SphereFin 3, (-MeasureTheory.boltzmannSphereOp b f σ) * f σ ∂sphereVol 3) =
      MeasureTheory.boltzmannSphereEigenvalue 3 b 2 * ∫ σ : SphereFin 3, f σ ^ 2 ∂sphereVol 3 := by
    have hpt (σ : SphereFin 3) :
        (-MeasureTheory.boltzmannSphereOp b f σ) * f σ =
          MeasureTheory.boltzmannSphereEigenvalue 3 b 2 * f σ ^ 2 := by
      dsimp only [f]
      rw [neg_boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule
        (by decide : 2 ≤ 3) Y₂.2 e₁ hb_int σ]; ring
    simp_rw [hpt, integral_const_mul]
  have heq_op : 2 * MeasureTheory.boltzmannPoincareConst 3 b *
      (∫ σ : SphereFin 3, (-MeasureTheory.boltzmannSphereOp b f σ) * f σ ∂sphereVol 3) =
      ∫ σ : SphereFin 3,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (3 - 1)) f σ) * f σ ∂sphereVol 3 := by
    rw [boltzmannPoincareConst_def, hB_eval, hL_eval]
    field_simp [hb_pos.ne']
  have heq_jump : MeasureTheory.boltzmannPoincareConst 3 b *
      (∫ σ : SphereFin 3, ∫ σ' : SphereFin 3,
        (f σ' - f σ) ^ 2 * b ⟪(σ' : EuclFin 3), (σ : EuclFin 3)⟫ ∂sphereVol 3 ∂sphereVol 3) =
      ∫ σ : SphereFin 3,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (3 - 1)) f σ) * f σ ∂sphereVol 3 := by
    have hjump := congrArg (fun u ↦ 2 * MeasureTheory.boltzmannPoincareConst 3 b * u)
      (integral_neg_boltzmannSphereOp_mul_self_eq (by decide : 2 ≤ 3) e₁ hb_int hf_reg.continuous)
    linarith [heq_op, hjump]
  exact ⟨hb_pos, hf_reg, hf_even, hf_nonconst, hL_pos, heq_op, heq_jump⟩

/-- **Sharpness of antipodal evenness `∀ σ, f (-σ) = f σ` across all dimensions `2 ≤ d`.** For the
constant collision kernel `b = fun _ ↦ 1`, the odd degree-`1` axial spherical harmonic
`Y₁ = axialSphericalHarmonic hd 1 (stdBasisSphere _)` violates **both**
`MeasureTheory.boltzmann_poincare_le_laplaceBeltrami` and
`MeasureTheory.boltzmann_poincare_jump_le_laplaceBeltrami`
(`λ₁ = d - 1 < d = C_P(d, 1) * |S^{d-1}|`). -/
theorem not_boltzmann_poincare_axialSphericalHarmonic_one {d : ℕ} (hd : 2 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] :
    let e₁ : SphereFin d := MvPolynomial.stdBasisSphere (by omega : 1 ≤ d)
    let b : ℝ → ℝ := fun _ ↦ 1
    let Y₁ : SphereFin d → ℝ := (MvPolynomial.axialSphericalHarmonic hd 1 e₁ : C(SphereFin d, ℝ))
    ¬ (MeasureTheory.boltzmannPoincareConst d b *
        (∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b Y₁ σ) * Y₁ σ ∂sphereVol d) ≤
        ∫ σ : SphereFin d,
          (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) Y₁ σ) * Y₁ σ ∂sphereVol d) ∧
      ¬ (MeasureTheory.boltzmannPoincareConst d b *
        (∫ σ : SphereFin d, ∫ σ' : SphereFin d,
          (Y₁ σ' - Y₁ σ) ^ 2 * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d ∂sphereVol d) ≤
        ∫ σ : SphereFin d,
          (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) Y₁ σ) * Y₁ σ ∂sphereVol d) := by
  let e₁ : SphereFin d := MvPolynomial.stdBasisSphere (by omega : 1 ≤ d)
  let b : ℝ → ℝ := fun _ ↦ 1
  let Y₁_sub := MvPolynomial.axialSphericalHarmonic hd 1 e₁
  let Y₁ : SphereFin d → ℝ := (Y₁_sub : C(SphereFin d, ℝ))
  have hb1 : MeasureTheory.boltzmannSphereEigenvalue d b 1 = TauCeti.roundSphereVolume (d - 1) :=
    boltzmannSphereEigenvalue_const_one hd le_rfl
  have hb2 : MeasureTheory.boltzmannSphereEigenvalue d b 2 = TauCeti.roundSphereVolume (d - 1) :=
    boltzmannSphereEigenvalue_const_one hd (by decide : 1 ≤ 2)
  have hvol_pos : 0 < TauCeti.roundSphereVolume (d - 1) := TauCeti.roundSphereVolume_pos (d - 1)
  have hsq_pos : 0 < ∫ σ : SphereFin d, Y₁ σ ^ 2 ∂sphereVol d :=
    integral_axialSphericalHarmonic_sq_pos hd 1 e₁
  have hL_eval : (∫ σ : SphereFin d,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) Y₁ σ) * Y₁ σ ∂sphereVol d) =
      ((d : ℝ) - 1) * ∫ σ : SphereFin d, Y₁ σ ^ 2 ∂sphereVol d := by
    have hpt (σ : SphereFin d) :
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) Y₁ σ) * Y₁ σ =
          ((d : ℝ) - 1) * Y₁ σ ^ 2 := by
      dsimp only [Y₁]
      rw [MvPolynomial.neg_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule_fin hd Y₁_sub.2 σ]
      push_cast; ring
    simp_rw [hpt, integral_const_mul]
  have hb_int : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e₁ : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d) :=
    integrable_const 1
  have hB_eval :
      (∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b Y₁ σ) * Y₁ σ ∂sphereVol d) =
        TauCeti.roundSphereVolume (d - 1) * ∫ σ : SphereFin d, Y₁ σ ^ 2 ∂sphereVol d := by
    have hpt (σ : SphereFin d) :
        (-MeasureTheory.boltzmannSphereOp b Y₁ σ) * Y₁ σ =
          TauCeti.roundSphereVolume (d - 1) * Y₁ σ ^ 2 := by
      dsimp only [Y₁]
      rw [neg_boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule hd Y₁_sub.2 e₁ hb_int σ, hb1]
      ring
    simp_rw [hpt, integral_const_mul]
  have hCP_mul : MeasureTheory.boltzmannPoincareConst d b *
      (∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b Y₁ σ) * Y₁ σ ∂sphereVol d) =
      (d : ℝ) * ∫ σ : SphereFin d, Y₁ σ ^ 2 ∂sphereVol d := by
    rw [boltzmannPoincareConst_def, MvPolynomial.sphereEigenvalue_sub_one_eq hd 2, hb2, hB_eval]
    push_cast
    field_simp [hvol_pos.ne']
    ring
  have hCP_jump : MeasureTheory.boltzmannPoincareConst d b *
      (∫ σ : SphereFin d, ∫ σ' : SphereFin d,
        (Y₁ σ' - Y₁ σ) ^ 2 * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d ∂sphereVol d) =
      (2 * (d : ℝ)) * ∫ σ : SphereFin d, Y₁ σ ^ 2 ∂sphereVol d := by
    have hjump := congrArg (fun u ↦ 2 * MeasureTheory.boltzmannPoincareConst d b * u)
      (integral_neg_boltzmannSphereOp_mul_self_eq hd e₁ hb_int Y₁_sub.1.continuous)
    linarith [hCP_mul, hjump]
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  refine ⟨?_, ?_⟩
  · rw [hCP_mul, hL_eval]; nlinarith
  · rw [hCP_jump, hL_eval]; nlinarith

end NonVacuityAndSharpness

end MeasureTheory

end Papers.arxiv_2410_20209
