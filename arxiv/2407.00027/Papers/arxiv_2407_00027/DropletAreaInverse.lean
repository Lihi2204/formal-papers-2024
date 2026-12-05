module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Elizabeth Teodorescu, "A mathematical
   model for droplet separation by surface tension using contact cantilevers -- applications to
   in situ diagnosis and treatment", arXiv:2407.00027 (v1),
   https://arxiv.org/abs/2407.00027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00027.MeniscusODE
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Pinch-Off Droplet Cross-Sectional Area and Exact Inverse Reconstruction (`arXiv:2407.00027v1`)

Formalizes the pinch-off droplet cross-sectional area derivation, droplet volume relation, exact
algebraic inverse problem, sharp theoretical bounds, and `\Theta(\mathcal{H}^2)` scaling from
Sections 3.3 and 3.3.1 of `Cantilever_meniscus.tex`
(lines 365--458):

1. Integration by parts for the symmetric droplet cross-sectional area
   `\mathcal{A} = 2 \int_0^{\mathcal{D}} x(z)\,dz = -2 \int_0^{\mathcal{D}} z \dot{x}(z)\,dz`
   and the explicit substitution `\nu(z) = (\rho g / (2\sigma))(\mathcal{D}^2 - z^2)` yielding
   `\mathcal{A} = (2\sigma/(\rho g))(1 - \sin\vartheta)` (`\eqref{Area}`), together with the
   incompressible droplet volume `\mathcal{V} = L \cdot \mathcal{A}` (Remark, line 431);
2. Exact closed-form inverse formulas (`\eqref{System}`, `\eqref{Angle}`, `\eqref{ExactFinal}`):
   `\vartheta = 2 \arctan(1 - \sqrt{2\mathcal{A}/\mathcal{H}^2})` and
   `\sigma/(\rho g) = (\mathcal{H}^2 / 4)[1 + (1 - \sqrt{2\mathcal{A}/\mathcal{H}^2})^2]`,
   together with global existence and uniqueness on `0 < \mathcal{H}`, `0 \le \mathcal{A}`,
   `2\mathcal{A} \le \mathcal{H}^2`;
3. Strict monotonicity (`StrictAntiOn`) of
   `\vartheta \mapsto 2(1 - \sin\vartheta)/(1 + \cos\vartheta)` on `[0, \pi/2]`, the bound
   `2\mathcal{A}/\mathcal{H}^2 \le 1`, sharp bounds
   `\mathcal{H}^2/4 \le \sigma/(\rho g) \le \mathcal{H}^2/2` with equality witnesses at `0` and
   `\pi/2`, and asymptotic scaling `\sigma/(\rho g) = \Theta(\mathcal{H}^2)`;
4. Joint end-to-end synthesis with `MeniscusODE` and a concrete physical non-vacuity witness.

## Main declarations

* `Papers.arxiv_2407_00027.dropletSectionArea`
* `Papers.arxiv_2407_00027.dropletSectionArea_eq_neg_two_integral_mul_deriv`
* `Papers.arxiv_2407_00027.dropletSectionArea_meniscusCurve`
* `Papers.arxiv_2407_00027.meniscusCurve_strictAntiOn_neck`
* `Papers.arxiv_2407_00027.pinchoff_width_pos_of_lt_pi_div_two`
* `Papers.arxiv_2407_00027.dropletVolume`
* `Papers.arxiv_2407_00027.dropletVolume_meniscusCurve`
* `Papers.arxiv_2407_00027.inverseAngle`
* `Papers.arxiv_2407_00027.inverseCapillaryRatio`
* `Papers.arxiv_2407_00027.inverse_solution_of_system`
* `Papers.arxiv_2407_00027.existsUnique_system_of_area_height`
* `Papers.arxiv_2407_00027.antitoneOn_area_height_ratio`
* `Papers.arxiv_2407_00027.two_area_div_height_sq_le_one`
* `Papers.arxiv_2407_00027.capillary_ratio_bounds`
* `Papers.arxiv_2407_00027.inverseCapillaryRatio_bounds`
* `Papers.arxiv_2407_00027.capillary_ratio_bounds_sharp`
* `Papers.arxiv_2407_00027.capillary_ratio_isTheta`
* `Papers.arxiv_2407_00027.system_capillary_ratio_isTheta`
* `Papers.arxiv_2407_00027.pinchoff_droplet_area_and_inverse_synthesis`
* `Papers.arxiv_2407_00027.droplet_area_inverse_nonvacuity_witness`

## Source correspondence

* `Cantilever_meniscus.tex:365-397` (`\eqref{Area}`):
  `dropletSectionArea`, `dropletSectionArea_eq_neg_two_integral_mul_deriv`,
  `dropletSectionArea_meniscusCurve`, `meniscusCurve_strictAntiOn_neck`.
* `Cantilever_meniscus.tex:400-432` (`\eqref{System}`, `\eqref{Angle}`, `\eqref{ExactFinal}`,
  Remark): `dropletVolume`, `dropletVolume_meniscusCurve`, `inverseAngle`,
  `inverseCapillaryRatio`, `inverse_solution_of_system`, `existsUnique_system_of_area_height`.
* `Cantilever_meniscus.tex:438-451` (bounds and `\Theta(\mathcal{H}^2)`):
  `antitoneOn_area_height_ratio`, `two_area_div_height_sq_le_one`, `capillary_ratio_bounds`,
  `inverseCapillaryRatio_bounds`, `capillary_ratio_bounds_sharp`, `capillary_ratio_isTheta`,
  `system_capillary_ratio_isTheta`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2407_00027

section Helpers

private lemma cos_nonneg_of_Icc {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2) :
    0 ≤ Real.cos ϑ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hϑ0], hϑ1⟩

private lemma one_add_cos_pos {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2) :
    0 < 1 + Real.cos ϑ := by
  linarith [cos_nonneg_of_Icc hϑ0 hϑ1]

private lemma half_angle_one_sub_sin {ϑ : ℝ} :
    1 - Real.sin ϑ = (1 - Real.tan (ϑ / 2)) ^ 2 / (1 + Real.tan (ϑ / 2) ^ 2) := by
  have hsin := Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq ϑ
  have hpos : 0 < 1 + Real.tan (ϑ / 2) ^ 2 := by positivity
  rw [hsin]
  field_simp [hpos.ne']
  ring

private lemma half_angle_one_add_cos {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2) :
    1 + Real.cos ϑ = 2 / (1 + Real.tan (ϑ / 2) ^ 2) := by
  have hne : Real.cos ϑ ≠ -1 := by linarith [cos_nonneg_of_Icc hϑ0 hϑ1]
  have hcos := Real.cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq ϑ hne
  have hpos : 0 < 1 + Real.tan (ϑ / 2) ^ 2 := by positivity
  rw [hcos]
  field_simp [hpos.ne']
  ring

private lemma half_angle_ratio_eq_sq {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2) :
    2 * (1 - Real.sin ϑ) / (1 + Real.cos ϑ) = (1 - Real.tan (ϑ / 2)) ^ 2 := by
  rw [half_angle_one_sub_sin, half_angle_one_add_cos hϑ0 hϑ1]
  have hpos : 0 < 1 + Real.tan (ϑ / 2) ^ 2 := by positivity
  field_simp [hpos.ne']

private lemma tan_half_mem_Icc_zero_one {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2) :
    Real.tan (ϑ / 2) ∈ Set.Icc 0 1 := by
  have h0 : 0 ≤ ϑ / 2 := by linarith
  have h1 : ϑ / 2 ≤ π / 4 := by linarith
  have hpi4 : π / 4 < π / 2 := by linarith [Real.pi_pos]
  refine ⟨Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (le_trans h1 hpi4.le), ?_⟩
  rw [← Real.tan_pi_div_four]
  exact Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos], lt_of_le_of_lt h1 hpi4⟩
    ⟨by linarith [Real.pi_pos], hpi4⟩ h1

private lemma system_eq_inverseAngle_and_ratio {A H κ ϑ : ℝ}
    (hκ : 0 < κ) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2)
    (hA : A = 2 * κ * (1 - Real.sin ϑ))
    (hH_sq : H ^ 2 = 2 * κ * (1 + Real.cos ϑ)) :
    ϑ = 2 * Real.arctan (1 - √(2 * A / H ^ 2)) ∧
      κ = (H ^ 2 / 4) * (1 + (1 - √(2 * A / H ^ 2)) ^ 2) := by
  have ht := tan_half_mem_Icc_zero_one hϑ0 hϑ1
  have h1cos : 1 + Real.cos ϑ ≠ 0 := (one_add_cos_pos hϑ0 hϑ1).ne'
  have hratio : 2 * A / H ^ 2 = (1 - Real.tan (ϑ / 2)) ^ 2 := by
    rw [hA, hH_sq]
    calc
      2 * (2 * κ * (1 - Real.sin ϑ)) / (2 * κ * (1 + Real.cos ϑ))
          = 2 * (1 - Real.sin ϑ) / (1 + Real.cos ϑ) := by
        field_simp [hκ.ne', h1cos]
      _ = (1 - Real.tan (ϑ / 2)) ^ 2 := half_angle_ratio_eq_sq hϑ0 hϑ1
  have hsqrt : √(2 * A / H ^ 2) = 1 - Real.tan (ϑ / 2) := by
    rw [hratio, Real.sqrt_sq (sub_nonneg.mpr ht.2)]
  have hsub : 1 - √(2 * A / H ^ 2) = Real.tan (ϑ / 2) := by linarith
  have hangle : ϑ = 2 * Real.arctan (1 - √(2 * A / H ^ 2)) := by
    rw [hsub, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    ring
  have hκ_eq : κ = (H ^ 2 / 4) * (1 + (1 - √(2 * A / H ^ 2)) ^ 2) := by
    rw [hsub, hH_sq, half_angle_one_add_cos hϑ0 hϑ1]
    have hpos : 0 < 1 + Real.tan (ϑ / 2) ^ 2 := by positivity
    field_simp [hpos.ne']
    ring
  exact ⟨hangle, hκ_eq⟩

private lemma integral_u_div_sqrt_one_sub_sq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∫ u in (0 : ℝ)..c, u / √(1 - u ^ 2) = 1 - √(1 - c ^ 2) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ u / √(1 - u ^ 2)) volume 0 c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hc0]
    refine ContinuousOn.div continuousOn_id (ContinuousOn.sqrt (by fun_prop)) ?_
    intro u hu
    have hrad : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hc1]
    exact (Real.sqrt_pos.mpr hrad).ne'
  have hderiv : ∀ u ∈ Set.uIcc 0 c,
      HasDerivAt (fun w : ℝ ↦ -√(1 - w ^ 2)) (u / √(1 - u ^ 2)) u := by
    intro u hu
    rw [Set.uIcc_of_le hc0] at hu
    have hrad : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hc1]
    have hinner : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (-(2 * u)) u := by
      have hp : HasDerivAt (fun w : ℝ ↦ w ^ 2) ((2 : ℕ) * u ^ (2 - 1)) u :=
        hasDerivAt_pow 2 u
      refine (hp.const_sub 1).congr_deriv ?_
      norm_num
    have hsq : HasDerivAt (fun w : ℝ ↦ √(1 - w ^ 2)) (-u / √(1 - u ^ 2)) u := by
      refine (hinner.sqrt hrad.ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hrad).ne']
    refine hsq.neg.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp; ring

private lemma meniscusDeriv_neg_substitution {ρ g σ ϑ D : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ)) :
    -2 * ∫ z in (0 : ℝ)..D, z * meniscusDeriv ρ g σ ϑ z =
      (2 * σ / (ρ * g)) * ∫ u in (0 : ℝ)..(Real.cos ϑ), u / √(1 - u ^ 2) := by
  have hcos_pos : 0 < Real.cos ϑ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hϑ1⟩
  have hcos_lt : Real.cos ϑ < 1 := by
    have hsin_pos : 0 < Real.sin ϑ :=
      Real.sin_pos_of_pos_of_lt_pi hϑ0 (by linarith [Real.pi_pos])
    nlinarith [Real.sin_sq_add_cos_sq ϑ, Real.cos_le_one ϑ]
  have hD_nn : 0 ≤ D := by rw [hD]; exact Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (2 * σ / (ρ * g)) * Real.cos ϑ := by
    rw [hD, Real.sq_sqrt (by positivity)]
  let ν : ℝ → ℝ := fun z ↦ (ρ * g / (2 * σ)) * (D ^ 2 - z ^ 2)
  let ν' : ℝ → ℝ := fun z ↦ -(ρ * g / σ) * z
  let gfun : ℝ → ℝ := fun u ↦ u / √(1 - u ^ 2)
  have hν_eq : ∀ z : ℝ, ν z = -(ρ * g / (2 * σ) * z ^ 2 - Real.cos ϑ) := by
    intro z
    dsimp [ν]
    rw [hD_sq]
    field_simp [hρ.ne', hg.ne', hσ.ne']
    ring
  have hν_deriv : ∀ z ∈ Set.uIcc 0 D, HasDerivAt ν (ν' z) z := by
    intro z _
    have hp : HasDerivAt (fun w : ℝ ↦ D ^ 2 - w ^ 2) (-((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_sub (D ^ 2)
    have hmul : HasDerivAt ν ((ρ * g / (2 * σ)) * (-((2 : ℕ) * z ^ (2 - 1)))) z :=
      hp.const_mul (ρ * g / (2 * σ))
    refine hmul.congr_deriv ?_
    dsimp [ν']
    norm_num
    field_simp [hσ.ne']
  have hν'_cont : ContinuousOn ν' (Set.uIcc 0 D) := by
    dsimp [ν']
    fun_prop
  have hg_cont : ContinuousOn gfun (ν '' Set.uIcc 0 D) := by
    intro u hu
    rcases hu with ⟨z, hz, rfl⟩
    rw [Set.uIcc_of_le hD_nn] at hz
    have hν0 : 0 ≤ ν z := by
      have hz2 : z ^ 2 ≤ D ^ 2 := by nlinarith [hz.1, hz.2]
      dsimp [ν]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hz2)
    have hν1 : ν z < 1 := by
      have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
      dsimp [ν]
      rw [hD_sq]
      calc
        ρ * g / (2 * σ) * ((2 * σ / (ρ * g)) * Real.cos ϑ - z ^ 2)
            ≤ ρ * g / (2 * σ) * ((2 * σ / (ρ * g)) * Real.cos ϑ) := by
          gcongr; linarith
        _ = Real.cos ϑ := by field_simp [hρ.ne', hg.ne', hσ.ne']
        _ < 1 := hcos_lt
    have hrad : 0 < 1 - ν z ^ 2 := by nlinarith
    have hca : ContinuousAt gfun (ν z) := by
      dsimp [gfun]
      refine ContinuousAt.div continuousAt_id (ContinuousAt.sqrt (by fun_prop))
        (Real.sqrt_pos.mpr hrad).ne'
    exact hca.continuousWithinAt
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hν_deriv hν'_cont hg_cont
  have hν_zero : ν 0 = Real.cos ϑ := by
    rw [hν_eq 0]; ring
  have hν_D : ν D = 0 := by
    dsimp [ν]; ring
  rw [hν_zero, hν_D, intervalIntegral.integral_symm 0 (Real.cos ϑ)] at hcomp
  have hint_eq :
      (fun z : ℝ ↦ z * meniscusDeriv ρ g σ ϑ z) =
        fun z : ℝ ↦ (σ / (ρ * g)) * ((gfun ∘ ν) z * ν' z) := by
    ext z
    dsimp [gfun, ν', Function.comp_apply]
    have hneg : ρ * g / (2 * σ) * z ^ 2 - Real.cos ϑ = -ν z := by
      rw [hν_eq z]; ring
    rw [meniscusDeriv_apply, hneg]
    have hsq_eq : (-ν z) ^ 2 = ν z ^ 2 := by ring
    rw [hsq_eq]
    field_simp [hρ.ne', hg.ne', hσ.ne']
  rw [hint_eq, intervalIntegral.integral_const_mul, hcomp]
  change -2 * (σ / (ρ * g) * -∫ u in (0 : ℝ)..Real.cos ϑ, u / √(1 - u ^ 2)) =
    2 * σ / (ρ * g) * ∫ u in (0 : ℝ)..Real.cos ϑ, u / √(1 - u ^ 2)
  ring

end Helpers

/-! ### 1. Pinch-Off Droplet Cross-Sectional Area (`\eqref{Area}`) and Volume -/

/-- Vertical cross-sectional area `\mathcal{A} = 2 \int_0^{\mathcal{D}} x(z)\,dz` of a
symmetric pinched-off droplet profile `x` on `[0, D]`. -/
def dropletSectionArea (x : ℝ → ℝ) (D : ℝ) : ℝ :=
  2 * ∫ z in (0 : ℝ)..D, x z

/-- Definitional expansion of `dropletSectionArea`. -/
theorem dropletSectionArea_def (x : ℝ → ℝ) :
    dropletSectionArea x = fun D ↦ 2 * ∫ z in (0 : ℝ)..D, x z := by
  rfl

/-- Pointwise evaluation of `dropletSectionArea`. -/
@[simp]
theorem dropletSectionArea_apply (x : ℝ → ℝ) (D : ℝ) :
    dropletSectionArea x D = 2 * ∫ z in (0 : ℝ)..D, x z := by
  rfl

/-- Integration by parts identity for the symmetric droplet cross-sectional area
(`Cantilever_meniscus.tex:368`): when `x` is continuous on `[0, D]`, differentiable on `(0, D)`
with integrable derivative on `[0, D]`, and pinches off at `x D = 0` (`0 ≤ D`),
`2 \int_0^D x(z)\,dz = -2 \int_0^D z \dot{x}(z)\,dz`. -/
theorem dropletSectionArea_eq_neg_two_integral_mul_deriv
    {x : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hx_cont : ContinuousOn x (Set.Icc 0 D))
    (hx_diff : ∀ z ∈ Set.Ioo 0 D, DifferentiableAt ℝ x z)
    (hdx_int : IntervalIntegrable (deriv x) volume 0 D)
    (hxD : x D = 0) :
    dropletSectionArea x D = -2 * ∫ z in (0 : ℝ)..D, z * deriv x z := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := id) (u' := fun _ ↦ (1 : ℝ)) (v := x) (v' := deriv x) (a := 0) (b := D)
    continuousOn_id
    (by rwa [Set.uIcc_of_le hD])
    (fun z _ ↦ hasDerivAt_id z)
    (fun z hz ↦ by
      rw [min_eq_left hD, max_eq_right hD] at hz
      exact (hx_diff z hz).hasDerivAt)
    intervalIntegrable_const
    hdx_int
  have hmul : ∫ z in (0 : ℝ)..D, z * deriv x z = -∫ z in (0 : ℝ)..D, x z := by
    simpa [hxD] using hibp
  rw [dropletSectionArea_apply, hmul]
  ring

/-- **Pinch-off droplet cross-sectional area (`\eqref{Area}`, `Cantilever_meniscus.tex:396`)**:
for any positive `ρ, g, σ`, contact angle `0 < \vartheta \le \pi / 2`, neck height
`D = \sqrt{(2\sigma/(\rho g))\cos\vartheta}`, and pinch-off condition
`meniscusCurve ρ g σ W ϑ D = 0`, the cross-sectional area equals
`(2\sigma/(\rho g))(1 - \sin\vartheta)`. -/
theorem dropletSectionArea_meniscusCurve
    {ρ g σ W ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    dropletSectionArea (meniscusCurve ρ g σ W ϑ) D = (2 * σ / (ρ * g)) * (1 - Real.sin ϑ) := by
  rcases eq_or_lt_of_le hϑ1 with rfl | hϑ_lt
  · have hD0 : D = 0 := by simp [hD]
    simp [hD0]
  · have hcos_pos : 0 < Real.cos ϑ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hϑ_lt⟩
    have hcos_lt : Real.cos ϑ < 1 := by
      have hsin_pos : 0 < Real.sin ϑ :=
        Real.sin_pos_of_pos_of_lt_pi hϑ0 (by linarith [Real.pi_pos])
      nlinarith [Real.sin_sq_add_cos_sq ϑ, Real.cos_le_one ϑ]
    let H : ℝ := √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ))
    have hH_pos : 0 < H := by dsimp [H]; positivity
    have hD_nn : 0 ≤ D := by rw [hD]; exact Real.sqrt_nonneg _
    have hD_lt_H : D < H := by
      dsimp [H]
      rw [hD]
      exact Real.sqrt_lt_sqrt (by positivity)
        (by nlinarith [show 0 < 2 * σ / (ρ * g) by positivity])
    have hsub : Set.Icc 0 D ⊆ Set.Ioo (-H) H := fun z hz ↦
      ⟨by linarith [hH_pos, hz.1], lt_of_le_of_lt hz.2 hD_lt_H⟩
    have hx_deriv : ∀ z ∈ Set.Icc 0 D,
        HasDerivAt (meniscusCurve ρ g σ W ϑ) (meniscusDeriv ρ g σ ϑ z) z := fun z hz ↦
      hasDerivAt_meniscusCurve hρ hg hσ hϑ0 hϑ1 rfl (hsub hz).1 (hsub hz).2
    have hx_cont : ContinuousOn (meniscusCurve ρ g σ W ϑ) (Set.Icc 0 D) := fun z hz ↦
      (hx_deriv z hz).continuousAt.continuousWithinAt
    have hx_diff : ∀ z ∈ Set.Ioo 0 D, DifferentiableAt ℝ (meniscusCurve ρ g σ W ϑ) z :=
      fun z hz ↦ (hx_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt
    have hderiv_eq : ∀ z ∈ Set.Icc 0 D,
        deriv (meniscusCurve ρ g σ W ϑ) z = meniscusDeriv ρ g σ ϑ z :=
      fun z hz ↦ (hx_deriv z hz).deriv
    have hmd_cont : ContinuousOn (meniscusDeriv ρ g σ ϑ) (Set.Icc 0 D) :=
      (continuousOn_meniscusDeriv_Ioo hρ hg hσ hϑ0 hϑ1 rfl).mono hsub
    have hdx_cont : ContinuousOn (deriv (meniscusCurve ρ g σ W ϑ)) (Set.Icc 0 D) :=
      hmd_cont.congr fun z hz ↦ hderiv_eq z hz
    have hdx_int : IntervalIntegrable (deriv (meniscusCurve ρ g σ W ϑ)) volume 0 D :=
      (hdx_cont.mono (by rw [Set.uIcc_of_le hD_nn])).intervalIntegrable
    have hibp := dropletSectionArea_eq_neg_two_integral_mul_deriv hD_nn hx_cont hx_diff
      hdx_int hpinch
    have hint_congr :
        ∫ z in (0 : ℝ)..D, z * deriv (meniscusCurve ρ g σ W ϑ) z =
          ∫ z in (0 : ℝ)..D, z * meniscusDeriv ρ g σ ϑ z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hD_nn] at hz
      rw [hderiv_eq z hz]
    have hsub_int := meniscusDeriv_neg_substitution hρ hg hσ hϑ0 hϑ_lt hD
    have heval := integral_u_div_sqrt_one_sub_sq hcos_pos.le hcos_lt
    have hsin_eq : √(1 - Real.cos ϑ ^ 2) = Real.sin ϑ := by
      rw [Real.sin_eq_sqrt_one_sub_cos_sq hϑ0.le (by linarith [Real.pi_pos])]
    rw [hibp, hint_congr, hsub_int, heval, hsin_eq]

/-- Strict monotonicity of the meniscus profile on `[0, D]` (`Cantilever_meniscus.tex:371`):
for `0 < \vartheta < \pi / 2`, `meniscusCurve ρ g σ W ϑ` is strictly decreasing on `[0, D]`. -/
theorem meniscusCurve_strictAntiOn_neck
    {ρ g σ W ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ)) :
    StrictAntiOn (meniscusCurve ρ g σ W ϑ) (Set.Icc 0 D) := by
  have hcos_pos : 0 < Real.cos ϑ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hϑ1⟩
  have hD_sq : D ^ 2 = (2 * σ / (ρ * g)) * Real.cos ϑ := by
    rw [hD, Real.sq_sqrt (by positivity)]
  let H : ℝ := √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ))
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hD_lt_H : D < H := by
    dsimp [H]; rw [hD]
    exact Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [show 0 < 2 * σ / (ρ * g) by positivity])
  have hsub : Set.Icc 0 D ⊆ Set.Ioo (-H) H := fun z hz ↦
    ⟨by linarith [hH_pos, hz.1], lt_of_le_of_lt hz.2 hD_lt_H⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 D) ?_ ?_
  · exact fun z hz ↦ (hasDerivAt_meniscusCurve hρ hg hσ hϑ0 hϑ1.le rfl
      (hsub hz).1 (hsub hz).2).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have hdz := (hasDerivAt_meniscusCurve (W := W) hρ hg hσ hϑ0 hϑ1.le rfl
      (by linarith [hH_pos, hz.1]) (lt_trans hz.2 hD_lt_H)).deriv
    rw [hdz, meniscusDeriv_apply]
    have hnum : ρ * g / (2 * σ) * z ^ 2 - Real.cos ϑ < 0 := by
      have hz2 : z ^ 2 < D ^ 2 := by nlinarith [hz.1, hz.2]
      have hcoeff : 0 < ρ * g / (2 * σ) := by positivity
      calc
        ρ * g / (2 * σ) * z ^ 2 - Real.cos ϑ
            < ρ * g / (2 * σ) * D ^ 2 - Real.cos ϑ := by gcongr
        _ = 0 := by rw [hD_sq]; field_simp [hρ.ne', hg.ne', hσ.ne']; ring
    have hrad : 0 < 1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos ϑ) ^ 2 := by
      have hnn : 0 ≤ ρ * g / (2 * σ) * z ^ 2 := by positivity
      have hsin_pos : 0 < Real.sin ϑ :=
        Real.sin_pos_of_pos_of_lt_pi hϑ0 (by linarith [Real.pi_pos])
      have hcos_lt : Real.cos ϑ < 1 := by
        nlinarith [Real.sin_sq_add_cos_sq ϑ, Real.cos_le_one ϑ]
      nlinarith [hnum, hnn, hcos_lt]
    exact div_neg_of_neg_of_pos hnum (Real.sqrt_pos.mpr hrad)

/-- At pinch-off (`0 < \vartheta < \pi / 2`, `meniscusCurve ρ g σ W ϑ D = 0`), the slab half-width
`W` is strictly positive. -/
theorem pinchoff_width_pos_of_lt_pi_div_two
    {ρ g σ W ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    0 < W := by
  have hcos_pos : 0 < Real.cos ϑ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hϑ1⟩
  have hD_pos : 0 < D := by rw [hD]; positivity
  have hanti := meniscusCurve_strictAntiOn_neck (W := W) hρ hg hσ hϑ0 hϑ1 hD
  have hlt := hanti ⟨le_rfl, hD_pos.le⟩ ⟨hD_pos.le, le_rfl⟩ hD_pos
  rw [hpinch, meniscusCurve_zero] at hlt
  exact hlt

/-- Pinched-off droplet volume `\mathcal{V} = L \cdot \mathcal{A}` for a rectangular slab of
length `L` and vertical cross-sectional area `A` (`Cantilever_meniscus.tex:431`). -/
def dropletVolume (L A : ℝ) : ℝ :=
  L * A

/-- Definitional expansion of `dropletVolume`. -/
theorem dropletVolume_def (L : ℝ) :
    dropletVolume L = fun A ↦ L * A := by
  rfl

/-- Pointwise evaluation of `dropletVolume`. -/
@[simp]
theorem dropletVolume_apply (L A : ℝ) :
    dropletVolume L A = L * A := by
  rfl

/-- Pinch-off droplet volume formula (`Cantilever_meniscus.tex:396,431`):
`\mathcal{V} = L \cdot (2\sigma/(\rho g))(1 - \sin\vartheta)`. -/
theorem dropletVolume_meniscusCurve
    {ρ g σ W L ϑ D : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    dropletVolume L (dropletSectionArea (meniscusCurve ρ g σ W ϑ) D) =
      L * ((2 * σ / (ρ * g)) * (1 - Real.sin ϑ)) := by
  rw [dropletVolume_apply, dropletSectionArea_meniscusCurve hρ hg hσ hϑ0 hϑ1 hD hpinch]

/-! ### 2. Exact Inverse Reconstruction (`\eqref{System}`, `\eqref{Angle}`, `\eqref{ExactFinal}`)
-/

/-- Closed-form inverse contact angle `\vartheta(\mathcal{A}, \mathcal{H}) =
2 \arctan(1 - \sqrt{2\mathcal{A}/\mathcal{H}^2})` from `\eqref{Angle}`
(`Cantilever_meniscus.tex:415`). -/
def inverseAngle (A H : ℝ) : ℝ :=
  2 * Real.arctan (1 - √(2 * A / H ^ 2))

/-- Definitional expansion of `inverseAngle`. -/
theorem inverseAngle_def (A : ℝ) :
    inverseAngle A = fun H ↦ 2 * Real.arctan (1 - √(2 * A / H ^ 2)) := by
  rfl

/-- Pointwise evaluation of `inverseAngle`. -/
@[simp]
theorem inverseAngle_apply (A H : ℝ) :
    inverseAngle A H = 2 * Real.arctan (1 - √(2 * A / H ^ 2)) := by
  rfl

/-- Closed-form inverse capillary ratio `\sigma / (\rho g)` from `\eqref{ExactFinal}`
(`Cantilever_meniscus.tex:421`):
`(\mathcal{H}^2 / 4)[1 + (1 - \sqrt{2\mathcal{A}/\mathcal{H}^2})^2]`. -/
def inverseCapillaryRatio (A H : ℝ) : ℝ :=
  (H ^ 2 / 4) * (1 + (1 - √(2 * A / H ^ 2)) ^ 2)

/-- Definitional expansion of `inverseCapillaryRatio`. -/
theorem inverseCapillaryRatio_def (A : ℝ) :
    inverseCapillaryRatio A = fun H ↦ (H ^ 2 / 4) * (1 + (1 - √(2 * A / H ^ 2)) ^ 2) := by
  rfl

/-- Pointwise evaluation of `inverseCapillaryRatio`. -/
@[simp]
theorem inverseCapillaryRatio_apply (A H : ℝ) :
    inverseCapillaryRatio A H = (H ^ 2 / 4) * (1 + (1 - √(2 * A / H ^ 2)) ^ 2) := by
  rfl

/-- **Exact inverse solution of `\eqref{System}` (`\eqref{Angle}`, `\eqref{ExactFinal}`,
`Cantilever_meniscus.tex:402-425`)**: given `0 < \rho, g, \sigma`, `\vartheta \in [0, \pi/2]`,
and `(\mathcal{A}, \mathcal{H})` solving `\mathcal{A} = (2\sigma/(\rho g))(1 - \sin\vartheta)` and
`\mathcal{H}^2 = (2\sigma/(\rho g))(1 + \cos\vartheta)`, we recover
`\vartheta = inverseAngle \mathcal{A} \mathcal{H}`,
`\sigma / (\rho g) = inverseCapillaryRatio \mathcal{A} \mathcal{H}`, and
`\sigma / \rho = g * inverseCapillaryRatio \mathcal{A} \mathcal{H}`. -/
theorem inverse_solution_of_system
    {ρ g σ A H ϑ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2)
    (hA : A = (2 * σ / (ρ * g)) * (1 - Real.sin ϑ))
    (hH_sq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos ϑ)) :
    ϑ = inverseAngle A H ∧
      σ / (ρ * g) = inverseCapillaryRatio A H ∧
      σ / ρ = g * inverseCapillaryRatio A H := by
  have hκ : 0 < σ / (ρ * g) := by positivity
  have hA' : A = 2 * (σ / (ρ * g)) * (1 - Real.sin ϑ) := by rw [hA]; ring
  have hH_sq' : H ^ 2 = 2 * (σ / (ρ * g)) * (1 + Real.cos ϑ) := by rw [hH_sq]; ring
  obtain ⟨h1, h2⟩ := system_eq_inverseAngle_and_ratio hκ hϑ0 hϑ1 hA' hH_sq'
  refine ⟨h1, h2, ?_⟩
  rw [inverseCapillaryRatio_apply, ← h2]
  field_simp [hg.ne']

/-- **Existence and uniqueness for the inverse system `\eqref{System}`**:
for any `0 < \mathcal{H}` and `0 \le \mathcal{A}` satisfying `2\mathcal{A} \le \mathcal{H}^2`,
`(inverseAngle A H, inverseCapillaryRatio A H)` lies in `[0, \pi/2] \times (0, \infty)` and is
the unique pair `(\vartheta, \kappa)` with `\vartheta \in [0, \pi/2]` solving
`\mathcal{A} = 2\kappa(1 - \sin\vartheta)` and `\mathcal{H}^2 = 2\kappa(1 + \cos\vartheta)`. -/
theorem existsUnique_system_of_area_height
    {A H : ℝ} (hH : 0 < H) (hA0 : 0 ≤ A) (hA_le : 2 * A ≤ H ^ 2) :
    (inverseAngle A H, inverseCapillaryRatio A H) ∈ Set.Icc 0 (π / 2) ×ˢ Set.Ioi 0 ∧
      A = 2 * inverseCapillaryRatio A H * (1 - Real.sin (inverseAngle A H)) ∧
      H ^ 2 = 2 * inverseCapillaryRatio A H * (1 + Real.cos (inverseAngle A H)) ∧
      ∀ ϑ κ : ℝ, ϑ ∈ Set.Icc 0 (π / 2) →
        A = 2 * κ * (1 - Real.sin ϑ) →
        H ^ 2 = 2 * κ * (1 + Real.cos ϑ) →
        (ϑ, κ) = (inverseAngle A H, inverseCapillaryRatio A H) := by
  let r : ℝ := √(2 * A / H ^ 2)
  have hH_sq_pos : 0 < H ^ 2 := sq_pos_of_pos hH
  have hr_sq : r ^ 2 = 2 * A / H ^ 2 := by
    dsimp [r]
    exact Real.sq_sqrt (div_nonneg (by linarith) hH_sq_pos.le)
  have hr1 : r ≤ 1 := by
    have hdiv : 2 * A / H ^ 2 ≤ 1 := (div_le_one hH_sq_pos).mpr hA_le
    calc
      r ≤ √1 := Real.sqrt_le_sqrt hdiv
      _ = 1 := Real.sqrt_one
  let s : ℝ := 1 - r
  have hs0 : 0 ≤ s := sub_nonneg.mpr hr1
  have hs1 : s ≤ 1 := by linarith [Real.sqrt_nonneg (2 * A / H ^ 2)]
  have hϑ0 : 0 ≤ inverseAngle A H := by
    rw [inverseAngle_apply]
    have ha0 : 0 ≤ Real.arctan s := Real.arctan_nonneg.mpr hs0
    linarith
  have hϑ1 : inverseAngle A H ≤ π / 2 := by
    rw [inverseAngle_apply]
    have ha1 : Real.arctan s ≤ π / 4 := by
      rw [← Real.arctan_one]
      exact Real.arctan_mono hs1
    linarith
  have hκ_pos : 0 < inverseCapillaryRatio A H := by
    rw [inverseCapillaryRatio_apply]
    have h1s : 0 < 1 + s ^ 2 := by positivity
    positivity
  have htan : Real.tan (inverseAngle A H / 2) = s := by
    rw [inverseAngle_apply]
    have hdiv : 2 * Real.arctan s / 2 = Real.arctan s := by ring
    rw [hdiv, Real.tan_arctan]
  have hA_eq : A = 2 * inverseCapillaryRatio A H * (1 - Real.sin (inverseAngle A H)) := by
    rw [half_angle_one_sub_sin, htan, inverseCapillaryRatio_apply]
    have h1s_pos : 0 < 1 + s ^ 2 := by positivity
    have hsq_r : (1 - s) ^ 2 = 2 * A / H ^ 2 := by
      have : 1 - s = r := by dsimp [s]; ring
      rw [this, hr_sq]
    change A = 2 * ((H ^ 2 / 4) * (1 + s ^ 2)) * ((1 - s) ^ 2 / (1 + s ^ 2))
    rw [hsq_r]
    field_simp [h1s_pos.ne', hH.ne']
    ring
  have hH_eq : H ^ 2 = 2 * inverseCapillaryRatio A H * (1 + Real.cos (inverseAngle A H)) := by
    rw [half_angle_one_add_cos hϑ0 hϑ1, htan, inverseCapillaryRatio_apply]
    have h1s_pos : 0 < 1 + s ^ 2 := by positivity
    change H ^ 2 = 2 * ((H ^ 2 / 4) * (1 + s ^ 2)) * (2 / (1 + s ^ 2))
    field_simp [h1s_pos.ne']
    ring
  refine ⟨⟨⟨hϑ0, hϑ1⟩, hκ_pos⟩, hA_eq, hH_eq, fun ϑ κ hϑ hAκ hHκ ↦ ?_⟩
  have h1cos : 0 < 1 + Real.cos ϑ := one_add_cos_pos hϑ.1 hϑ.2
  have hκ' : 0 < κ := by nlinarith
  obtain ⟨h1, h2⟩ := system_eq_inverseAngle_and_ratio hκ' hϑ.1 hϑ.2 hAκ hHκ
  exact Prod.ext h1 h2

/-! ### 3. Sharp Theoretical Bounds and Asymptotic Scaling (`\Theta(\mathcal{H}^2)`) -/

/-- **Strict monotonicity of the area-to-height ratio (`Cantilever_meniscus.tex:441-446`)**:
`\vartheta \mapsto 2(1 - \sin\vartheta)/(1 + \cos\vartheta)` is strictly decreasing on
`[0, \pi/2]`, taking `1` at `\vartheta = 0` and `0` at `\vartheta = \pi/2`. -/
theorem antitoneOn_area_height_ratio :
    StrictAntiOn (fun ϑ : ℝ ↦ 2 * (1 - Real.sin ϑ) / (1 + Real.cos ϑ)) (Set.Icc 0 (π / 2)) ∧
      2 * (1 - Real.sin 0) / (1 + Real.cos 0) = 1 ∧
      2 * (1 - Real.sin (π / 2)) / (1 + Real.cos (π / 2)) = 0 := by
  refine ⟨fun ϑ₁ hϑ₁ ϑ₂ hϑ₂ hlt ↦ ?_, by norm_num, by norm_num⟩
  dsimp only
  rw [half_angle_ratio_eq_sq hϑ₁.1 hϑ₁.2, half_angle_ratio_eq_sq hϑ₂.1 hϑ₂.2]
  have ht₂ := tan_half_mem_Icc_zero_one hϑ₂.1 hϑ₂.2
  have htan_lt : Real.tan (ϑ₁ / 2) < Real.tan (ϑ₂ / 2) :=
    Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos, hϑ₁.1], by linarith [Real.pi_pos, hϑ₁.2]⟩
      ⟨by linarith [Real.pi_pos, hϑ₂.1], by linarith [Real.pi_pos, hϑ₂.2]⟩
      (by linarith)
  have hsub_lt : 1 - Real.tan (ϑ₂ / 2) < 1 - Real.tan (ϑ₁ / 2) := by linarith
  have hsub_nn : 0 ≤ 1 - Real.tan (ϑ₂ / 2) := sub_nonneg.mpr ht₂.2
  nlinarith

/-- **Dimensionless area-height inequality (`Cantilever_meniscus.tex:441`)**:
for `\vartheta \in [0, \pi/2]` solving `\eqref{System}`,
`0 \le 2\mathcal{A}/\mathcal{H}^2 = 2(1 - \sin\vartheta)/(1 + \cos\vartheta) \le 1`. -/
theorem two_area_div_height_sq_le_one
    {ρ g σ A H ϑ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2)
    (hA : A = (2 * σ / (ρ * g)) * (1 - Real.sin ϑ))
    (hH_sq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos ϑ)) :
    0 ≤ 2 * A / H ^ 2 ∧
      2 * A / H ^ 2 = 2 * (1 - Real.sin ϑ) / (1 + Real.cos ϑ) ∧
      2 * A / H ^ 2 ≤ 1 := by
  have h1cos : 1 + Real.cos ϑ ≠ 0 := (one_add_cos_pos hϑ0 hϑ1).ne'
  have hcoeff : 2 * σ / (ρ * g) ≠ 0 := by positivity
  have hratio : 2 * A / H ^ 2 = 2 * (1 - Real.sin ϑ) / (1 + Real.cos ϑ) := by
    rw [hA, hH_sq]
    field_simp [hcoeff, h1cos]
  have hanti := antitoneOn_area_height_ratio
  have h0 : 0 ≤ 2 * A / H ^ 2 := by
    calc
      0 = 2 * (1 - Real.sin (π / 2)) / (1 + Real.cos (π / 2)) := hanti.2.2.symm
      _ ≤ 2 * (1 - Real.sin ϑ) / (1 + Real.cos ϑ) :=
        hanti.1.antitoneOn ⟨hϑ0, hϑ1⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hϑ1
      _ = 2 * A / H ^ 2 := hratio.symm
  have h1 : 2 * A / H ^ 2 ≤ 1 := by
    calc
      2 * A / H ^ 2 = 2 * (1 - Real.sin ϑ) / (1 + Real.cos ϑ) := hratio
      _ ≤ 2 * (1 - Real.sin 0) / (1 + Real.cos 0) :=
        hanti.1.antitoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hϑ0, hϑ1⟩ hϑ0
      _ = 1 := hanti.2.1
  exact ⟨h0, hratio, h1⟩

/-- **Sharp theoretical bounds on `\sigma / (\rho g)` (`Cantilever_meniscus.tex:446-449`)**:
`\mathcal{H}^2 / 4 \le \sigma / (\rho g) \le \mathcal{H}^2 / 2`, with equality at `\vartheta = 0`
(lower bound) and `\vartheta = \pi / 2` (upper bound). -/
theorem capillary_ratio_bounds
    {ρ g σ H ϑ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ π / 2)
    (hH_sq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos ϑ)) :
    H ^ 2 / 4 ≤ σ / (ρ * g) ∧ σ / (ρ * g) ≤ H ^ 2 / 2 ∧
      (ϑ = 0 → σ / (ρ * g) = H ^ 2 / 4) ∧
      (ϑ = π / 2 → σ / (ρ * g) = H ^ 2 / 2) := by
  have hcos_nn : 0 ≤ Real.cos ϑ := cos_nonneg_of_Icc hϑ0 hϑ1
  have hcos_le : Real.cos ϑ ≤ 1 := Real.cos_le_one ϑ
  have hκ_pos : 0 < σ / (ρ * g) := by positivity
  have hH_eq : H ^ 2 = 2 * (σ / (ρ * g)) * (1 + Real.cos ϑ) := by rw [hH_sq]; ring
  have hlo : H ^ 2 / 4 ≤ σ / (ρ * g) := by nlinarith
  have hhi : σ / (ρ * g) ≤ H ^ 2 / 2 := by nlinarith
  refine ⟨hlo, hhi, fun h0 ↦ ?_, fun hpi ↦ ?_⟩
  · rw [h0, Real.cos_zero] at hH_eq; linarith
  · rw [hpi, Real.cos_pi_div_two] at hH_eq; linarith

/-- Sharp bounds on `inverseCapillaryRatio A H` in the admissible regime `0 < H`, `0 \le A`,
`2 * A \le H ^ 2`: `H ^ 2 / 4 \le inverseCapillaryRatio A H \le H ^ 2 / 2`. -/
theorem inverseCapillaryRatio_bounds
    {A H : ℝ} (hH : 0 < H) (hA0 : 0 ≤ A) (hA_le : 2 * A ≤ H ^ 2) :
    H ^ 2 / 4 ≤ inverseCapillaryRatio A H ∧ inverseCapillaryRatio A H ≤ H ^ 2 / 2 := by
  obtain ⟨hmem, _, hH_eq, _⟩ := existsUnique_system_of_area_height hH hA0 hA_le
  have hcos_nn : 0 ≤ Real.cos (inverseAngle A H) := cos_nonneg_of_Icc hmem.1.1 hmem.1.2
  have hcos_le : Real.cos (inverseAngle A H) ≤ 1 := Real.cos_le_one _
  have hκ_pos : 0 < inverseCapillaryRatio A H := hmem.2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Concrete equality witnesses showing the sharpness of `capillary_ratio_bounds` at
`\vartheta = 0` (`A = H^2 / 2`, lower bound `H^2 / 4`) and `\vartheta = \pi / 2` (`A = 0`,
upper bound `H^2 / 2`). -/
theorem capillary_ratio_bounds_sharp {H : ℝ} (hH : 0 < H) :
    (inverseCapillaryRatio (H ^ 2 / 2) H = H ^ 2 / 4 ∧ inverseAngle (H ^ 2 / 2) H = 0) ∧
      (inverseCapillaryRatio 0 H = H ^ 2 / 2 ∧ inverseAngle 0 H = π / 2) := by
  have hdiv : 2 * (H ^ 2 / 2) / H ^ 2 = 1 := by
    have hne : H ^ 2 ≠ 0 := (sq_pos_of_pos hH).ne'
    field_simp [hne]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [inverseCapillaryRatio_apply, hdiv]
  · simp [inverseAngle_apply, hdiv]
  · simp [inverseCapillaryRatio_apply]; ring
  · simp [inverseAngle_apply]; ring

/-- **Asymptotic scaling `\sigma / (\rho g) = \Theta(\mathcal{H}^2)`
(`Cantilever_meniscus.tex:451`)**: for any admissible area family `A H` satisfying `0 \le A H`
and `2 * A H \le H ^ 2` eventually as `H \to \infty`,
`inverseCapillaryRatio (A H) H = \Theta(H^2)`. -/
theorem capillary_ratio_isTheta {A : ℝ → ℝ}
    (hA0 : ∀ᶠ H in atTop, 0 ≤ A H)
    (hA_le : ∀ᶠ H in atTop, 2 * A H ≤ H ^ 2) :
    (fun H ↦ inverseCapillaryRatio (A H) H) =Θ[atTop] (fun H ↦ H ^ 2) := by
  have hev : ∀ᶠ H in atTop,
      H ^ 2 / 4 ≤ inverseCapillaryRatio (A H) H ∧
        inverseCapillaryRatio (A H) H ≤ H ^ 2 / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hA0, hA_le] with H hH h0 hle
    exact inverseCapillaryRatio_bounds hH h0 hle
  have hO1 : (fun H ↦ inverseCapillaryRatio (A H) H) =O[atTop] (fun H ↦ H ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (1 / 2) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with H hH hb
    have hκ_nn : 0 ≤ inverseCapillaryRatio (A H) H := by
      have : 0 ≤ H ^ 2 / 4 := by positivity
      linarith [hb.1]
    rw [Real.norm_of_nonneg hκ_nn, Real.norm_of_nonneg (sq_nonneg H)]
    linarith [hb.2]
  have hO2 : (fun H ↦ H ^ 2) =O[atTop] (fun H ↦ inverseCapillaryRatio (A H) H) := by
    refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with H hH hb
    have hκ_nn : 0 ≤ inverseCapillaryRatio (A H) H := by
      have : 0 ≤ H ^ 2 / 4 := by positivity
      linarith [hb.1]
    rw [Real.norm_of_nonneg (sq_nonneg H), Real.norm_of_nonneg hκ_nn]
    linarith [hb.1]
  exact hO1.antisymm hO2

/-- Parametric asymptotic scaling `\sigma / (\rho g) = \Theta(\mathcal{H}^2)` along any filter
`l` on an index type `α` for any physical family satisfying `\mathcal{H}^2 =
(2\sigma/(\rho g))(1 + \cos\vartheta)` with `\vartheta \in [0, \pi/2]`. -/
theorem system_capillary_ratio_isTheta {α : Type*} {l : Filter α}
    {ρ g σ H ϑ : α → ℝ}
    (hphys : ∀ᶠ x in l, 0 < ρ x ∧ 0 < g x ∧ 0 < σ x ∧
      ϑ x ∈ Set.Icc 0 (π / 2) ∧
      H x ^ 2 = (2 * σ x / (ρ x * g x)) * (1 + Real.cos (ϑ x))) :
    (fun x ↦ σ x / (ρ x * g x)) =Θ[l] (fun x ↦ H x ^ 2) := by
  have hev : ∀ᶠ x in l, H x ^ 2 / 4 ≤ σ x / (ρ x * g x) ∧ σ x / (ρ x * g x) ≤ H x ^ 2 / 2 ∧
      0 < σ x / (ρ x * g x) := by
    filter_upwards [hphys] with x ⟨hρ, hg, hσ, hϑ, hH_sq⟩
    have hb := capillary_ratio_bounds hρ hg hσ hϑ.1 hϑ.2 hH_sq
    exact ⟨hb.1, hb.2.1, by positivity⟩
  refine ⟨Asymptotics.IsBigO.of_bound (1 / 2) ?_, Asymptotics.IsBigO.of_bound 4 ?_⟩
  · filter_upwards [hev] with x hx
    rw [Real.norm_of_nonneg hx.2.2.le, Real.norm_of_nonneg (sq_nonneg (H x))]
    linarith [hx.2.1]
  · filter_upwards [hev] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg (H x)), Real.norm_of_nonneg hx.2.2.le]
    linarith [hx.1]

/-! ### 4. Joint End-to-End Synthesis and Concrete Physical Non-Vacuity -/

/-- **End-to-end joint consistency**: wires `MeniscusODE` (`meniscusCurve_solves_ode`), the
pinch-off droplet area and volume formulas (`dropletSectionArea_meniscusCurve`,
`dropletVolume_meniscusCurve`), the exact inverse reconstruction (`inverse_solution_of_system`),
and the sharp bounds (`two_area_div_height_sq_le_one`, `capillary_ratio_bounds`). -/
theorem pinchoff_droplet_area_and_inverse_synthesis
    {ρ g σ W L ϑ D H : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hL : 0 < L)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ π / 2)
    (hD : D = √((2 * σ / (ρ * g)) * Real.cos ϑ))
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ)))
    (hpinch : meniscusCurve ρ g σ W ϑ D = 0) :
    let A := dropletSectionArea (meniscusCurve ρ g σ W ϑ) D
    let V := dropletVolume L A
    0 < H ∧
      (∀ z ∈ Set.Ioo 0 H, ρ * g * z = σ * verticalCurvature (meniscusCurve ρ g σ W ϑ) z) ∧
      meniscusCurve ρ g σ W ϑ 0 = W ∧
      A = (2 * σ / (ρ * g)) * (1 - Real.sin ϑ) ∧
      V = L * ((2 * σ / (ρ * g)) * (1 - Real.sin ϑ)) ∧
      ϑ = inverseAngle (V / L) H ∧
      σ / (ρ * g) = inverseCapillaryRatio (V / L) H ∧
      σ / ρ = g * inverseCapillaryRatio (V / L) H ∧
      2 * A / H ^ 2 ≤ 1 ∧
      H ^ 2 / 4 ≤ σ / (ρ * g) ∧ σ / (ρ * g) ≤ H ^ 2 / 2 := by
  intro A V
  have hsol := meniscusCurve_solves_ode hρ hg hσ hϑ0 hϑ1 (W := W)
  have hH_pos : 0 < H := by rw [hH]; exact hsol.1
  have hode : ∀ z ∈ Set.Ioo 0 H,
      ρ * g * z = σ * verticalCurvature (meniscusCurve ρ g σ W ϑ) z := by
    intro z hz
    refine hsol.2.2.2.2.2.1 z ?_
    rwa [← hH]
  have hA_eq : A = (2 * σ / (ρ * g)) * (1 - Real.sin ϑ) :=
    dropletSectionArea_meniscusCurve hρ hg hσ hϑ0 hϑ1 hD hpinch
  have hV_eq : V = L * ((2 * σ / (ρ * g)) * (1 - Real.sin ϑ)) :=
    dropletVolume_meniscusCurve hρ hg hσ hϑ0 hϑ1 hD hpinch
  have hVL_eq : V / L = A := by
    dsimp [V]
    rw [dropletVolume_apply]
    field_simp [hL.ne']
  have hH_sq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos ϑ) := by
    have hcos_nn : 0 ≤ Real.cos ϑ := cos_nonneg_of_Icc hϑ0.le hϑ1
    rw [hH, Real.sq_sqrt (by positivity)]
  have hinv := inverse_solution_of_system hρ hg hσ hϑ0.le hϑ1 hA_eq hH_sq
  have hratio := two_area_div_height_sq_le_one hρ hg hσ hϑ0.le hϑ1 hA_eq hH_sq
  have hbounds := capillary_ratio_bounds hρ hg hσ hϑ0.le hϑ1 hH_sq
  refine ⟨hH_pos, hode, meniscusCurve_zero ρ g σ W ϑ, hA_eq, hV_eq, ?_, ?_, ?_,
    hratio.2.2, hbounds.1, hbounds.2.1⟩
  · rw [hVL_eq]; exact hinv.1
  · rw [hVL_eq]; exact hinv.2.1
  · rw [hVL_eq]; exact hinv.2.2

/-- Concrete physical non-vacuity witness (`\rho = 1000`, `g = 10`, `\sigma = 1/10`, `L = 1`,
`\vartheta = \pi / 3`, with pinch-off width `W = -\int_0^{\mathcal{D}} \dot{x}(z)\,dz > 0`):
jointly satisfies every hypothesis and conclusion of `pinchoff_droplet_area_and_inverse_synthesis`
with strictly interior physical quantities `0 < W, D, H, A, V` and strict bounds. -/
theorem droplet_area_inverse_nonvacuity_witness :
    let ρ : ℝ := 1000
    let g : ℝ := 10
    let σ : ℝ := 1 / 10
    let L : ℝ := 1
    let ϑ : ℝ := π / 3
    let D : ℝ := √((2 * σ / (ρ * g)) * Real.cos ϑ)
    let H : ℝ := √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ))
    let W : ℝ := -∫ z in (0 : ℝ)..D, meniscusDeriv ρ g σ ϑ z
    let A : ℝ := dropletSectionArea (meniscusCurve ρ g σ W ϑ) D
    let V : ℝ := dropletVolume L A
    0 < W ∧ 0 < D ∧ 0 < H ∧ 0 < A ∧ 0 < V ∧
      meniscusCurve ρ g σ W ϑ D = 0 ∧
      ϑ = inverseAngle A H ∧
      σ / (ρ * g) = inverseCapillaryRatio A H ∧
      2 * A / H ^ 2 < 1 ∧
      H ^ 2 / 4 < σ / (ρ * g) ∧ σ / (ρ * g) < H ^ 2 / 2 := by
  intro ρ g σ L ϑ D H W A V
  have hρ : 0 < ρ := by norm_num
  have hg : 0 < g := by norm_num
  have hσ : 0 < σ := by norm_num
  have hL : 0 < L := by norm_num
  have hϑ0 : 0 < ϑ := by dsimp [ϑ]; positivity
  have hϑ1 : ϑ < π / 2 := by dsimp [ϑ]; linarith [Real.pi_pos]
  have hpinch : meniscusCurve ρ g σ W ϑ D = 0 := by
    rw [meniscusCurve_apply]
    dsimp [W]
    ring
  have hW_pos : 0 < W :=
    pinchoff_width_pos_of_lt_pi_div_two hρ hg hσ hϑ0 hϑ1 rfl hpinch
  have hD_pos : 0 < D := by
    dsimp [D, ϑ]
    rw [Real.cos_pi_div_three]
    positivity
  have hsynth := pinchoff_droplet_area_and_inverse_synthesis hρ hg hσ hL hϑ0 hϑ1.le rfl rfl
    hpinch
  rcases hsynth with ⟨hH_pos, _, _, hA_eq, _, hth, hkap, _, _, _, _⟩
  have hA_eq' : A = (2 * σ / (ρ * g)) * (1 - Real.sin ϑ) := hA_eq
  have hA_pos : 0 < A := by
    rw [hA_eq']
    have hsin : Real.sin ϑ < 1 := by
      dsimp [ϑ]; rw [Real.sin_pi_div_three]
      nlinarith [Real.sqrt_nonneg 3, show (√3 : ℝ) ^ 2 = 3 by norm_num]
    have h1 : 0 < 1 - Real.sin ϑ := sub_pos.mpr hsin
    have h2 : 0 < 2 * σ / (ρ * g) := by positivity
    exact mul_pos h2 h1
  have hV_pos : 0 < V := by
    dsimp [V]
    rw [dropletVolume_apply]
    positivity
  have hVL : V / L = A := by
    dsimp [V, L]
    rw [dropletVolume_apply, one_mul, div_one]
  rw [hVL] at hth hkap
  have hH_sq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos ϑ) := by
    dsimp [H, ϑ]; rw [Real.cos_pi_div_three, Real.sq_sqrt (by positivity)]
  have hratio_lt : 2 * A / H ^ 2 < 1 := by
    have h1cos : 1 + Real.cos ϑ ≠ 0 := (one_add_cos_pos hϑ0.le hϑ1.le).ne'
    have hanti := antitoneOn_area_height_ratio
    calc
      2 * A / H ^ 2 = 2 * (1 - Real.sin ϑ) / (1 + Real.cos ϑ) := by
        rw [hA_eq', hH_sq]
        have hcoeff : 2 * σ / (ρ * g) ≠ 0 := by positivity
        field_simp [hcoeff, h1cos]
      _ < 2 * (1 - Real.sin 0) / (1 + Real.cos 0) :=
        hanti.1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hϑ0.le, hϑ1.le⟩ hϑ0
      _ = 1 := hanti.2.1
  have hcos_lt : Real.cos ϑ < 1 := by
    dsimp [ϑ]; rw [Real.cos_pi_div_three]; norm_num
  have hcos_pos : 0 < Real.cos ϑ := by
    dsimp [ϑ]; rw [Real.cos_pi_div_three]; norm_num
  have hκ_pos : 0 < σ / (ρ * g) := by positivity
  have hb_lo : H ^ 2 / 4 < σ / (ρ * g) := by nlinarith
  have hb_hi : σ / (ρ * g) < H ^ 2 / 2 := by nlinarith
  exact ⟨hW_pos, hD_pos, hH_pos, hA_pos, hV_pos, hpinch, hth, hkap, hratio_lt, hb_lo, hb_hi⟩

end Papers.arxiv_2407_00027
