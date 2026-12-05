module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Elizabeth Teodorescu, "A mathematical
   model for droplet separation by surface tension using contact cantilevers -- applications to
   {\it{in situ}} diagnosis and treatment", arXiv:2407.00027 (v1),
   https://arxiv.org/abs/2407.00027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hydrostatic Meniscus ODE, Curvature Geometry, and First Integral (`arXiv:2407.00027v1`)

Formalizes Section 3.1 and the first-integral analysis of Section 3.2 in
`Cantilever_meniscus.tex`:

1. Parametric and graph vertical curvature formulas `\kappa_v`, the tangent-angle relation
   `\dot{x} = -\cot \varphi`, and the cylindrical horizontal curvature limit `\kappa_h \to 0` as
   `R_{\parallel} \to \infty`;
2. Refutation of the boundary blow-up condition `\lim_{z \to H^-} x(z) = \infty` under the
   model ODE `\rho g z = \sigma \kappa_v` (`\eqref{Eq}` vs `\eqref{BV}`), together with the
   repaired horizontal-tangent condition `\lim_{z \to H^-} \dot{x}(z) = \infty` (from `\S 3.2`);
3. Exact first integral `\eqref{Sol}`, neck and total height relations `\eqref{Max}`,
   `\eqref{Parameters}`, `\eqref{Extremal}`, and explicit construction, uniqueness, and
   non-vacuity of the canonical meniscus curve `meniscusCurve`.

## Main declarations

* `Papers.arxiv_2407_00027.verticalCurvature`
* `Papers.arxiv_2407_00027.parametricVerticalCurvature`
* `Papers.arxiv_2407_00027.literalParametricCurvature`
* `Papers.arxiv_2407_00027.literalParametricCurvature_counterexample`
* `Papers.arxiv_2407_00027.parametricVerticalCurvature_eq_dphi_dl`
* `Papers.arxiv_2407_00027.parametricVerticalCurvature_graph`
* `Papers.arxiv_2407_00027.verticalCurvature_eq_dphi_dl`
* `Papers.arxiv_2407_00027.cylindrical_horizontal_curvature_limit`
* `Papers.arxiv_2407_00027.no_blowup_meniscus_solution`
* `Papers.arxiv_2407_00027.first_integral_meniscus`
* `Papers.arxiv_2407_00027.neck_height_eq`
* `Papers.arxiv_2407_00027.total_height_eq`
* `Papers.arxiv_2407_00027.extremal_pinchoff_heights`
* `Papers.arxiv_2407_00027.meniscusDeriv`
* `Papers.arxiv_2407_00027.meniscusCurve`
* `Papers.arxiv_2407_00027.meniscusCurve_solves_ode`
* `Papers.arxiv_2407_00027.eq_meniscusCurve_of_ode`
* `Papers.arxiv_2407_00027.unique_angle_and_curve_of_height`

## Source correspondence

* `Cantilever_meniscus.tex:130-140` (`\eqref{Eq}` and `\kappa_v`):
  `verticalCurvature`, `parametricVerticalCurvature`, `literalParametricCurvature`,
  `literalParametricCurvature_counterexample`, `parametricVerticalCurvature_eq_dphi_dl`,
  `parametricVerticalCurvature_graph`.
* `Cantilever_meniscus.tex:146-158` (`\eqref{BV}`, `\eqref{Extrema}`, tangent angle):
  `no_blowup_meniscus_solution`, `verticalCurvature_eq_dphi_dl`.
* `Cantilever_meniscus.tex:160-182` (`\kappa_h` and `R_{\parallel} \to \infty`):
  `cylindrical_horizontal_curvature_limit`.
* `Cantilever_meniscus.tex:184-250` (`\eqref{Sol}`, Remark `\ref{rem1}`, `\eqref{Max}`,
  `\eqref{Parameters}`, `\eqref{Extremal}`): `first_integral_meniscus`, `neck_height_eq`,
  `total_height_eq`, `extremal_pinchoff_heights`, `meniscusCurve_solves_ode`,
  `eq_meniscusCurve_of_ode`, `unique_angle_and_curve_of_height`.

## Formalization Notes

* `Cantilever_meniscus.tex:138`: the parametric denominator omits the square on `\dot z`;
  proved false in `literalParametricCurvature_counterexample` and repaired in
  `parametricVerticalCurvature`.
* `Cantilever_meniscus.tex:148` (`\eqref{BV}`): `\lim_{z \to H^-} x(z) = \infty` is incompatible
  with `\eqref{Eq}` (`no_blowup_meniscus_solution`); repaired using the horizontal-tangent limit
  `\lim_{z \to H^-} \dot{x}(z) = \infty` from `Cantilever_meniscus.tex:184`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2407_00027

section Helpers

private lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := by positivity

private lemma one_add_sq_rpow_three_halves (u : ℝ) :
    (1 + u ^ 2) ^ (3 / 2 : ℝ) = (1 + u ^ 2) * √(1 + u ^ 2) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (one_add_sq_pos u),
    Real.rpow_one, Real.sqrt_eq_rpow]

private lemma sum_sq_rpow_three_halves {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    (a ^ 2 + b ^ 2) ^ (3 / 2 : ℝ) = (a ^ 2 + b ^ 2) * √(a ^ 2 + b ^ 2) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h,
    Real.rpow_one, Real.sqrt_eq_rpow]

private lemma hasDerivAt_div_sqrt_one_add_sq (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v / √(1 + v ^ 2)) (1 / (1 + u ^ 2) ^ (3 / 2 : ℝ)) u := by
  have hpos : 0 < 1 + u ^ 2 := one_add_sq_pos u
  have hsqrt_ne : √(1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinner : HasDerivAt (fun v : ℝ ↦ 1 + v ^ 2) (2 * u) u := by
    have hp : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_id u).fun_pow 2
    simpa using hp.const_add 1
  have hden : HasDerivAt (fun v : ℝ ↦ √(1 + v ^ 2)) (u / √(1 + u ^ 2)) u := by
    refine (hinner.sqrt hpos.ne').congr_deriv ?_
    field_simp [hsqrt_ne]
  have hdiv : HasDerivAt (fun v : ℝ ↦ v / √(1 + v ^ 2))
      ((1 * √(1 + u ^ 2) - u * (u / √(1 + u ^ 2))) / √(1 + u ^ 2) ^ 2) u :=
    (hasDerivAt_id u).div hden hsqrt_ne
  refine hdiv.congr_deriv ?_
  rw [one_add_sq_rpow_three_halves]
  have hsq : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hsqrt_ne]
  nlinarith [hsq]

private lemma hasDerivAt_cot {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt Real.cot (-(1 / Real.sin x ^ 2)) x := by
  have hcot_eq : Real.cot = fun t ↦ Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
  rw [hcot_eq]
  convert (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx using 1
  have hsc := Real.sin_sq_add_cos_sq x
  field_simp [hx]
  linarith [hsc]

private lemma neg_cot_div_sqrt_one_add_sq {θ : ℝ} (hsin : 0 < Real.sin θ) :
    (-Real.cot θ) / √(1 + (-Real.cot θ) ^ 2) = -Real.cos θ := by
  rw [Real.cot_eq_cos_div_sin]
  have hne : Real.sin θ ≠ 0 := hsin.ne'
  have hid : 1 + (-(Real.cos θ / Real.sin θ)) ^ 2 = (Real.sin θ)⁻¹ ^ 2 := by
    field_simp [hne]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hid, Real.sqrt_sq (inv_pos.mpr hsin).le]
  field_simp [hne]

private lemma meniscusRatio_bounds {ρ g σ θ z H : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos θ)))
    (hz0 : 0 ≤ z) (hzH : z < H) :
    |ρ * g / (2 * σ) * z ^ 2 - Real.cos θ| < 1 := by
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have hcos_lt_one : Real.cos θ < 1 := by
    have hcos_ne : Real.cos θ ≠ 1 := by
      intro hc
      have hsin0 : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ, hc]
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
      linarith
    exact lt_of_le_of_ne (Real.cos_le_one θ) hcos_ne
  have hH_sq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos θ) := by
    rw [hH, Real.sq_sqrt (by positivity)]
  have hH_nn : 0 ≤ H := by rw [hH]; exact Real.sqrt_nonneg _
  have hz_sq_lt : z ^ 2 < H ^ 2 := sq_lt_sq' (by linarith) hzH
  have hcoeff_pos : 0 < ρ * g / (2 * σ) := by positivity
  have hupper : ρ * g / (2 * σ) * z ^ 2 - Real.cos θ < 1 := by
    calc ρ * g / (2 * σ) * z ^ 2 - Real.cos θ
        < ρ * g / (2 * σ) * H ^ 2 - Real.cos θ := by gcongr
      _ = 1 := by rw [hH_sq]; field_simp [hρ.ne', hg.ne', hσ.ne']; ring
  have hlower : -1 < ρ * g / (2 * σ) * z ^ 2 - Real.cos θ := by
    have h1 : 0 ≤ ρ * g / (2 * σ) * z ^ 2 := by positivity
    linarith
  exact abs_lt.mpr ⟨hlower, hupper⟩

private lemma tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove
    {f : ℝ → ℝ} {z₁ H : ℝ} (hz₁ : z₁ < H)
    (hmono : MonotoneOn f (Set.Ico z₁ H)) (hbdd : BddAbove (f '' Set.Ico z₁ H)) :
    ∃ L : ℝ, Tendsto f (𝓝[<] H) (𝓝 L) := by
  let L : ℝ := sSup (f '' Set.Ico z₁ H)
  refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  have hne : (f '' Set.Ico z₁ H).Nonempty := ⟨f z₁, z₁, ⟨le_rfl, hz₁⟩, rfl⟩
  obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self L hε)
  refine ⟨H - w, sub_pos.mpr hw.2, fun z hzH hdist ↦ ?_⟩
  have hzw : w ≤ z := by
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.1]
  have hz_mem : z ∈ Set.Ico z₁ H := ⟨le_trans hw.1 hzw, hzH⟩
  have hle_L : f z ≤ L := le_csSup hbdd ⟨z, hz_mem, rfl⟩
  have hge_w : f w ≤ f z := hmono hw hz_mem hzw
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_nhdsWithin_Iio_of_antitoneOn_bddBelow
    {f : ℝ → ℝ} {z₁ H : ℝ} (hz₁ : z₁ < H)
    (hanti : AntitoneOn f (Set.Ico z₁ H)) (hbdd : BddBelow (f '' Set.Ico z₁ H)) :
    ∃ L : ℝ, Tendsto f (𝓝[<] H) (𝓝 L) := by
  let L : ℝ := sInf (f '' Set.Ico z₁ H)
  refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  have hne : (f '' Set.Ico z₁ H).Nonempty := ⟨f z₁, z₁, ⟨le_rfl, hz₁⟩, rfl⟩
  have hex_lt : ∃ y ∈ f '' Set.Ico z₁ H, y < L + ε := by
    by_contra h
    push Not at h
    have hle : L + ε ≤ L := le_csInf hne (fun y hy ↦ h y hy)
    linarith
  obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := hex_lt
  refine ⟨H - w, sub_pos.mpr hw.2, fun z hzH hdist ↦ ?_⟩
  have hzw : w ≤ z := by
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.1]
  have hz_mem : z ∈ Set.Ico z₁ H := ⟨le_trans hw.1 hzw, hzH⟩
  have hge_L : L ≤ f z := csInf_le hbdd ⟨z, hz_mem, rfl⟩
  have hle_w : f z ≤ f w := hanti hw hz_mem hzw
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### 1. Vertical and Horizontal Curvatures (§3.1) -/

/-- Vertical curvature `\kappa_v(z) = \ddot{x}(z) / [1 + (\dot{x}(z))^2]^{3/2}` of a meniscus
graph `z ↦ x(z)`. -/
def verticalCurvature (x : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv x) z / (1 + deriv x z ^ 2) ^ (3 / 2 : ℝ)

/-- Definitional expansion of `verticalCurvature`. -/
theorem verticalCurvature_def (x : ℝ → ℝ) :
    verticalCurvature x = fun z ↦ deriv (deriv x) z / (1 + deriv x z ^ 2) ^ (3 / 2 : ℝ) := by
  rfl

/-- Pointwise evaluation of `verticalCurvature`. -/
@[simp]
theorem verticalCurvature_apply (x : ℝ → ℝ) (z : ℝ) :
    verticalCurvature x z = deriv (deriv x) z / (1 + deriv x z ^ 2) ^ (3 / 2 : ℝ) := by
  rfl

/-- Repaired parametric vertical curvature
`(\ddot{x}\dot{z} - \ddot{z}\dot{x}) / [(\dot{z})^2 + (\dot{x})^2]^{3/2}` for a smooth
planar curve `t ↦ (x(t), z(t))`. -/
def parametricVerticalCurvature (x z : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv (deriv x) t * deriv z t - deriv (deriv z) t * deriv x t) /
    (deriv z t ^ 2 + deriv x t ^ 2) ^ (3 / 2 : ℝ)

/-- Definitional expansion of `parametricVerticalCurvature`. -/
theorem parametricVerticalCurvature_def (x z : ℝ → ℝ) :
    parametricVerticalCurvature x z = fun t ↦
      (deriv (deriv x) t * deriv z t - deriv (deriv z) t * deriv x t) /
        (deriv z t ^ 2 + deriv x t ^ 2) ^ (3 / 2 : ℝ) := by
  rfl

/-- Pointwise evaluation of `parametricVerticalCurvature`. -/
@[simp]
theorem parametricVerticalCurvature_apply (x z : ℝ → ℝ) (t : ℝ) :
    parametricVerticalCurvature x z t =
      (deriv (deriv x) t * deriv z t - deriv (deriv z) t * deriv x t) /
        (deriv z t ^ 2 + deriv x t ^ 2) ^ (3 / 2 : ℝ) := by
  rfl

/-- Literal denominator from `Cantilever_meniscus.tex:138`, where `\dot{z}` appears without
squaring in `[(\dot{z}) + (\dot{x})^2]^{3/2}`. -/
def literalParametricCurvature (x z : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv (deriv x) t * deriv z t - deriv (deriv z) t * deriv x t) /
    (deriv z t + deriv x t ^ 2) ^ (3 / 2 : ℝ)

/-- Definitional expansion of `literalParametricCurvature`. -/
theorem literalParametricCurvature_def (x z : ℝ → ℝ) :
    literalParametricCurvature x z = fun t ↦
      (deriv (deriv x) t * deriv z t - deriv (deriv z) t * deriv x t) /
        (deriv z t + deriv x t ^ 2) ^ (3 / 2 : ℝ) := by
  rfl

/-- Counterexample refuting the unsquared `\dot{z}` denominator in `Cantilever_meniscus.tex:138`:
for the smooth regular curve `x(t) = t^2, z(t) = 2t` at `t = 1`, the literal formula does not equal
the signed curvature `parametricVerticalCurvature`. -/
theorem literalParametricCurvature_counterexample :
    let x : ℝ → ℝ := fun t ↦ t ^ 2
    let z : ℝ → ℝ := fun t ↦ 2 * t
    literalParametricCurvature x z 1 ≠ parametricVerticalCurvature x z 1 ∧
      parametricVerticalCurvature x z 1 = 4 / (8 : ℝ) ^ (3 / 2 : ℝ) ∧
      literalParametricCurvature x z 1 = 4 / (6 : ℝ) ^ (3 / 2 : ℝ) := by
  intro x z
  have hdx : deriv x = fun t : ℝ ↦ 2 * t := by
    ext t
    have h : HasDerivAt x (2 * t) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_id t).fun_pow 2
      exact hp
    exact h.deriv
  have hdz : deriv z = fun _ : ℝ ↦ (2 : ℝ) := by
    ext t
    have h : HasDerivAt z 2 t := by
      have hm := (hasDerivAt_id t).const_mul 2
      simpa [z] using hm
    exact h.deriv
  have hddx : deriv (deriv x) 1 = 2 := by
    rw [hdx]
    have h : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul 2
    exact h.deriv
  have hddz : deriv (deriv z) 1 = 0 := by rw [hdz]; simp
  have hdx1 : deriv x 1 = 2 := by rw [hdx]; norm_num
  have hdz1 : deriv z 1 = 2 := by rw [hdz]
  have hpara : parametricVerticalCurvature x z 1 = 4 / (8 : ℝ) ^ (3 / 2 : ℝ) := by
    simp only [parametricVerticalCurvature_apply, hddx, hddz, hdx1, hdz1]
    norm_num
  have hlit : literalParametricCurvature x z 1 = 4 / (6 : ℝ) ^ (3 / 2 : ℝ) := by
    simp only [literalParametricCurvature, hddx, hddz, hdx1, hdz1]
    norm_num
  refine ⟨?_, hpara, hlit⟩
  rw [hpara, hlit]
  intro heq
  have h8 : (0 : ℝ) < (8 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have h6 : (0 : ℝ) < (6 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hpow : (6 : ℝ) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ (3 / 2 : ℝ) := by
    have := congrArg (fun r : ℝ ↦ (4 / r)⁻¹) heq
    field_simp [h8.ne', h6.ne'] at this
    exact this.symm
  have hlt : (6 : ℝ) ^ (3 / 2 : ℝ) < (8 : ℝ) ^ (3 / 2 : ℝ) := by gcongr; norm_num
  linarith

/-- In the graph parametrization `z(t) = t`, `parametricVerticalCurvature` reduces identically to
`verticalCurvature`. -/
theorem parametricVerticalCurvature_graph (x : ℝ → ℝ) (z₀ : ℝ) :
    parametricVerticalCurvature x id z₀ = verticalCurvature x z₀ := by
  have hid : deriv id = fun _ : ℝ ↦ (1 : ℝ) := by
    ext t; exact (hasDerivAt_id t).deriv
  rw [parametricVerticalCurvature_apply, verticalCurvature_apply, hid]
  simp

/-- When `z` has differentiable nonzero derivative `\dot{z}(t) \ne 0`, `\varphi` has derivative
`\varphi'` at `t` with `\varphi(t) \in (0, \pi)`, and `\dot{x} = -\cot(\varphi)\dot{z}` near `t`,
the repaired parametric curvature equals `\varphi' / \sqrt{\dot{z}(t)^2 + \dot{x}(t)^2}`. -/
theorem parametricVerticalCurvature_eq_dphi_dl
    {x z φ : ℝ → ℝ} {t φ' : ℝ}
    (hdz : DifferentiableAt ℝ (deriv z) t)
    (hdz_ne : deriv z t ≠ 0)
    (hφ_pos : 0 < φ t) (hφ_lt : φ t < π)
    (hφ_deriv : HasDerivAt φ φ' t)
    (hcot : ∀ᶠ s in 𝓝 t, deriv x s = -Real.cot (φ s) * deriv z s) :
    parametricVerticalCurvature x z t =
      φ' / √(deriv z t ^ 2 + deriv x t ^ 2) := by
  have hsin_pos : 0 < Real.sin (φ t) := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  have hsin_ne : Real.sin (φ t) ≠ 0 := hsin_pos.ne'
  have hdx_t : deriv x t = -Real.cot (φ t) * deriv z t := hcot.self_of_nhds
  have hcot_deriv : HasDerivAt (fun s ↦ -Real.cot (φ s)) (φ' / Real.sin (φ t) ^ 2) t := by
    have hc : HasDerivAt (fun s ↦ -Real.cot (φ s)) (-(-(1 / Real.sin (φ t) ^ 2) * φ')) t :=
      ((hasDerivAt_cot hsin_ne).comp t hφ_deriv).neg
    refine hc.congr_deriv ?_
    ring
  have hprod : HasDerivAt (fun s ↦ -Real.cot (φ s) * deriv z s)
      ((φ' / Real.sin (φ t) ^ 2) * deriv z t + (-Real.cot (φ t)) * deriv (deriv z) t) t :=
    hcot_deriv.mul hdz.hasDerivAt
  have hddx : deriv (deriv x) t =
      (φ' / Real.sin (φ t) ^ 2) * deriv z t - Real.cot (φ t) * deriv (deriv z) t := by
    have h1 : HasDerivAt (deriv x)
        ((φ' / Real.sin (φ t) ^ 2) * deriv z t + (-Real.cot (φ t)) * deriv (deriv z) t) t :=
      hprod.congr_of_eventuallyEq hcot
    linarith [h1.deriv]
  have hnum : deriv (deriv x) t * deriv z t - deriv (deriv z) t * deriv x t =
      φ' * (deriv z t ^ 2 / Real.sin (φ t) ^ 2) := by
    rw [hddx, hdx_t]; ring
  have hden_eq : deriv z t ^ 2 + deriv x t ^ 2 = deriv z t ^ 2 / Real.sin (φ t) ^ 2 := by
    rw [hdx_t, Real.cot_eq_cos_div_sin]
    have hsc := Real.sin_sq_add_cos_sq (φ t)
    field_simp [hsin_ne]
    nlinarith [hsc]
  have hpos_sum : 0 < deriv z t ^ 2 + deriv x t ^ 2 := by
    rw [hden_eq]
    exact div_pos (sq_pos_of_ne_zero hdz_ne) (sq_pos_of_ne_zero hsin_ne)
  rw [parametricVerticalCurvature_apply, hnum, ← hden_eq, sum_sq_rpow_three_halves hpos_sum]
  have hne_sum : deriv z t ^ 2 + deriv x t ^ 2 ≠ 0 := hpos_sum.ne'
  have hne_sqrt : √(deriv z t ^ 2 + deriv x t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_sum).ne'
  field_simp [hne_sum, hne_sqrt]

/-- Graph specialization of `dφ / dℓ = κ_v`: when `φ(z) ∈ (0, π)` has derivative `φ'` at `z`
and `\dot{x}(s) = -\cot(\varphi(s))` near `z`, we have
`verticalCurvature x z = φ' / √(1 + \dot{x}(z)^2)`. -/
theorem verticalCurvature_eq_dphi_dl
    {x φ : ℝ → ℝ} {z φ' : ℝ}
    (hφ_pos : 0 < φ z) (hφ_lt : φ z < π)
    (hφ_deriv : HasDerivAt φ φ' z)
    (hcot : ∀ᶠ s in 𝓝 z, deriv x s = -Real.cot (φ s)) :
    verticalCurvature x z = φ' / √(1 + deriv x z ^ 2) := by
  have hid_deriv : deriv id = fun _ : ℝ ↦ (1 : ℝ) := by
    ext s; exact (hasDerivAt_id s).deriv
  have hcot' : ∀ᶠ s in 𝓝 z, deriv x s = -Real.cot (φ s) * deriv id s := by
    filter_upwards [hcot] with s hs
    simp [hid_deriv, hs]
  have h := parametricVerticalCurvature_eq_dphi_dl
    (by rw [hid_deriv]; exact differentiableAt_const 1) (by rw [hid_deriv]; norm_num)
    hφ_pos hφ_lt hφ_deriv hcot'
  rw [parametricVerticalCurvature_graph, hid_deriv] at h
  simpa using h

/-- For a finite horizontal radius `R > 0`, the horizontal principal curvature `κ_h = -1 / R` is
strictly negative, vanishes as `R → ∞`, and the Gaussian curvature `κ_v * (-1 / R)` vanishes as
`R → ∞`. -/
theorem cylindrical_horizontal_curvature_limit (κ_v : ℝ) :
    (∀ R : ℝ, 0 < R → (-1 / R : ℝ) < 0) ∧
      Tendsto (fun R : ℝ ↦ (-1 / R : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ ↦ κ_v * (-1 / R : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun R : ℝ ↦ (-1 / R : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id |>.neg
  refine ⟨fun R hR ↦ div_neg_of_neg_of_pos (by norm_num) hR, h0, ?_⟩
  simpa using h0.const_mul κ_v

/-! ### 2. Refutation of the Boundary Blow-Up Condition (`\eqref{Eq}` vs `\eqref{BV}`) -/

/-- **Refutation of `\eqref{BV}` (`Cantilever_meniscus.tex:148`)**: under the hydrostatic ODE
`\rho g z = \sigma \kappa_v` on `(0, H)` with `\rho, g, \sigma, H > 0`, every solution `x`
remains bounded and in fact converges to a finite limit as `z → H⁻`. Consequently, no solution can
satisfy `\lim_{z \to H^-} x(z) = \infty`. -/
theorem no_blowup_meniscus_solution
    {ρ g σ H : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hH : 0 < H)
    {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ico 0 H))
    (hx_diff : ∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ x z)
    (hdx_diff : ∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ (deriv x) z)
    (hode : ∀ z ∈ Set.Ioo 0 H, ρ * g * z = σ * verticalCurvature x z) :
    (∃ L : ℝ, Tendsto x (𝓝[<] H) (𝓝 L)) ∧ ¬ Tendsto x (𝓝[<] H) atTop := by
  let F : ℝ → ℝ := fun z ↦ deriv x z / √(1 + deriv x z ^ 2)
  let G : ℝ → ℝ := fun z ↦ F z - (ρ * g / (2 * σ)) * z ^ 2
  have hG_deriv : ∀ z ∈ Set.Ioo 0 H, HasDerivAt G 0 z := by
    intro z hz
    have hF : HasDerivAt F (verticalCurvature x z) z := by
      have hc : HasDerivAt F
          (1 / (1 + deriv x z ^ 2) ^ (3 / 2 : ℝ) * deriv (deriv x) z) z :=
        (hasDerivAt_div_sqrt_one_add_sq (deriv x z)).comp z (hdx_diff z hz).hasDerivAt
      refine hc.congr_deriv ?_
      rw [verticalCurvature_apply]; ring
    have hquad : HasDerivAt (fun t : ℝ ↦ (ρ * g / (2 * σ)) * t ^ 2) ((ρ * g / σ) * z) z := by
      have hp : HasDerivAt (fun t : ℝ ↦ (ρ * g / (2 * σ)) * t ^ 2)
          ((ρ * g / (2 * σ)) * ((2 : ℕ) * z ^ (2 - 1))) z :=
        (hasDerivAt_pow 2 z).const_mul (ρ * g / (2 * σ))
      refine hp.congr_deriv ?_
      norm_num; field_simp [hσ.ne']
    have hode_z : verticalCurvature x z = (ρ * g / σ) * z := by
      have := hode z hz
      field_simp [hσ.ne']; linarith
    refine (hF.sub hquad).congr_deriv ?_
    rw [hode_z, sub_self]
  have hG_diff : DifferentiableOn ℝ G (Set.Ioo 0 H) :=
    fun z hz ↦ (hG_deriv z hz).differentiableAt.differentiableWithinAt
  have hG_const : ∀ z₁ ∈ Set.Ioo 0 H, ∀ z₂ ∈ Set.Ioo 0 H, G z₁ = G z₂ :=
    fun z₁ hz₁ z₂ hz₂ ↦ (isOpen_Ioo : IsOpen (Set.Ioo 0 H)).is_const_of_deriv_eq_zero
      isPreconnected_Ioo hG_diff (fun z hz ↦ (hG_deriv z hz).deriv) hz₁ hz₂
  let z₀ : ℝ := H / 2
  have hz₀ : z₀ ∈ Set.Ioo 0 H := by dsimp [z₀]; exact ⟨by linarith, by linarith⟩
  let C : ℝ := G z₀
  have hF_eq : ∀ z ∈ Set.Ioo 0 H, F z = C + (ρ * g / (2 * σ)) * z ^ 2 := by
    intro z hz
    have hGz := hG_const z hz z₀ hz₀
    dsimp [G, C] at hGz
    linarith
  have hF_lt_one : ∀ z, |F z| < 1 := by
    intro z
    have hpos : 0 < 1 + deriv x z ^ 2 := one_add_sq_pos _
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), div_lt_one (Real.sqrt_pos.mpr hpos)]
    have hlt : deriv x z ^ 2 < 1 + deriv x z ^ 2 := by linarith
    have hsq : |deriv x z| ^ 2 = deriv x z ^ 2 := sq_abs _
    calc |deriv x z| = √(|deriv x z| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ = √(deriv x z ^ 2) := by rw [hsq]
      _ < √(1 + deriv x z ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  let L₀ : ℝ := C + (ρ * g / (2 * σ)) * H ^ 2
  have hL₀_le : L₀ ≤ 1 := by
    have hle : ∀ z ∈ Set.Ioo 0 H, C + (ρ * g / (2 * σ)) * z ^ 2 ≤ 1 := by
      intro z hz
      rw [← hF_eq z hz]
      exact (abs_lt.mp (hF_lt_one z)).2.le
    have htend : Tendsto (fun z : ℝ ↦ C + (ρ * g / (2 * σ)) * z ^ 2) (𝓝[<] H) (𝓝 L₀) :=
      ((continuousAt_id.pow 2).const_mul _ |>.const_add _).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ z in 𝓝[<] H, C + (ρ * g / (2 * σ)) * z ^ 2 ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT hH] with z hz using hle z hz
    exact le_of_tendsto htend hev
  have h1_sub_F : ∀ z ∈ Set.Ioo 0 H, (ρ * g * H / (2 * σ)) * (H - z) ≤ 1 - F z := by
    intro z hz
    rw [hF_eq z hz]
    have h1 : 0 ≤ 1 - L₀ := by linarith
    have h2 : H * (H - z) ≤ H ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hpos : 0 ≤ ρ * g / (2 * σ) := by positivity
    calc (ρ * g * H / (2 * σ)) * (H - z)
        = (ρ * g / (2 * σ)) * (H * (H - z)) := by ring
      _ ≤ (ρ * g / (2 * σ)) * (H ^ 2 - z ^ 2) := mul_le_mul_of_nonneg_left h2 hpos
      _ ≤ (1 - L₀) + (ρ * g / (2 * σ)) * (H ^ 2 - z ^ 2) := le_add_of_nonneg_left h1
      _ = 1 - (C + (ρ * g / (2 * σ)) * z ^ 2) := by dsimp [L₀]; ring
  have hFz₀_gt : -1 < F z₀ := (abs_lt.mp (hF_lt_one z₀)).1
  have h1_add_Fz₀ : 0 < 1 + F z₀ := by linarith
  have h1_add_F : ∀ z ∈ Set.Ico z₀ H, 1 + F z₀ ≤ 1 + F z := by
    intro z hz
    have hz_Ioo : z ∈ Set.Ioo 0 H := ⟨by linarith [hz₀.1, hz.1], hz.2⟩
    rw [hF_eq z hz_Ioo, hF_eq z₀ hz₀]
    have hsq : z₀ ^ 2 ≤ z ^ 2 := by nlinarith [hz₀.1, hz.1]
    have hpos : 0 ≤ ρ * g / (2 * σ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hsq hpos]
  let c : ℝ := (ρ * g * H / (2 * σ)) * (1 + F z₀)
  have hc_pos : 0 < c := by positivity
  have hdx_bound : ∀ z ∈ Set.Ico z₀ H, |deriv x z| ≤ (1 / √c) * (H - z) ^ (-(1 / 2 : ℝ)) := by
    intro z hz
    have hz_Ioo : z ∈ Set.Ioo 0 H := ⟨by linarith [hz₀.1, hz.1], hz.2⟩
    have hFz_lt : |F z| < 1 := hF_lt_one z
    have hden_pos : 0 < 1 - F z ^ 2 := by nlinarith [abs_lt.mp hFz_lt]
    have hF_sq : F z ^ 2 = deriv x z ^ 2 / (1 + deriv x z ^ 2) := by
      dsimp [F]
      rw [div_pow, Real.sq_sqrt (one_add_sq_pos _).le]
    have hdx_sq : deriv x z ^ 2 = F z ^ 2 / (1 - F z ^ 2) := by
      rw [hF_sq]
      have hpos : 0 < 1 + deriv x z ^ 2 := one_add_sq_pos _
      field_simp [hpos.ne']; ring
    have hdx_abs : |deriv x z| = |F z| / √(1 - F z ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg (deriv x z)), sq_abs, hdx_sq,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have h1_sub_sq : c * (H - z) ≤ 1 - F z ^ 2 := by
      have hA : (ρ * g * H / (2 * σ)) * (H - z) ≤ 1 - F z := h1_sub_F z hz_Ioo
      have hB : 1 + F z₀ ≤ 1 + F z := h1_add_F z hz
      have hA0 : 0 ≤ (ρ * g * H / (2 * σ)) * (H - z) := by
        have : 0 < H - z := sub_pos.mpr hz.2
        positivity
      calc c * (H - z)
          = ((ρ * g * H / (2 * σ)) * (H - z)) * (1 + F z₀) := by dsimp [c]; ring
        _ ≤ (1 - F z) * (1 + F z) := mul_le_mul hA hB h1_add_Fz₀.le
            (by linarith [abs_lt.mp hFz_lt])
        _ = 1 - F z ^ 2 := by ring
    have hHz_pos : 0 < H - z := sub_pos.mpr hz.2
    have hsqrt_le : √c * √(H - z) ≤ √(1 - F z ^ 2) := by
      rw [← Real.sqrt_mul hc_pos.le]
      exact Real.sqrt_le_sqrt h1_sub_sq
    have hinv_le : 1 / √(1 - F z ^ 2) ≤ (1 / √c) * (H - z) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hHz_pos.le, ← Real.sqrt_eq_rpow, one_div, one_div, ← mul_inv]
      exact inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_pos.mpr hHz_pos)) hsqrt_le
    calc |deriv x z|
        = |F z| / √(1 - F z ^ 2) := hdx_abs
      _ ≤ 1 / √(1 - F z ^ 2) := div_le_div_of_nonneg_right hFz_lt.le (Real.sqrt_nonneg _)
      _ ≤ (1 / √c) * (H - z) ^ (-(1 / 2 : ℝ)) := hinv_le
  have hx_bound : ∀ z ∈ Set.Ico z₀ H, |x z - x z₀| ≤ (2 / √c) * √(H - z₀) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hlt_z
    · simp only [sub_self, abs_zero]; positivity
    have hint_deriv : IntervalIntegrable (deriv x) volume z₀ z := by
      have hcont_dx : ContinuousOn (deriv x) (Set.Icc z₀ z) := fun t ht ↦
        (hdx_diff t ⟨by linarith [hz₀.1, ht.1],
          by linarith [ht.2, hz.2]⟩).continuousAt.continuousWithinAt
      exact hcont_dx.intervalIntegrable_of_Icc hlt_z.le
    have hx_t0 : Tendsto x (𝓝[>] z₀) (𝓝 (x z₀)) :=
      (hx_cont z₀ ⟨hz₀.1.le, hz₀.2⟩).continuousAt (Ico_mem_nhds hz₀.1 hz₀.2) |>.tendsto.mono_left
        nhdsWithin_le_nhds
    have hx_tz : Tendsto x (𝓝[<] z) (𝓝 (x z)) :=
      (hx_cont z ⟨by linarith [hz₀.1, hz.1], hz.2⟩).continuousAt
        (Ico_mem_nhds (by linarith [hz₀.1, hz.1]) hz.2) |>.tendsto.mono_left nhdsWithin_le_nhds
    have hftc : ∫ t in z₀..z, deriv x t = x z - x z₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt_z
        (fun t ht ↦ (hx_diff t ⟨by linarith [hz₀.1, ht.1], by linarith [ht.2, hz.2]⟩).hasDerivAt)
        hint_deriv hx_t0 hx_tz
    have hmaj_int : IntervalIntegrable
        (fun t ↦ (1 / √c) * (H - t) ^ (-(1 / 2 : ℝ))) volume z₀ z := by
      refine ContinuousOn.intervalIntegrable_of_Icc hlt_z.le ?_
      refine ContinuousOn.const_mul ?_ (1 / √c)
      refine ContinuousOn.rpow (continuousOn_const.sub continuousOn_id) continuousOn_const ?_
      intro t ht; left; linarith [ht.2, hz.2]
    have hint_major : ∫ t in z₀..z, (1 / √c) * (H - t) ^ (-(1 / 2 : ℝ)) =
        (2 / √c) * (√(H - z₀) - √(H - z)) := by
      have hderiv_maj : ∀ t ∈ Set.uIcc z₀ z,
          HasDerivAt (fun s : ℝ ↦ -(2 / √c) * √(H - s))
            ((1 / √c) * (H - t) ^ (-(1 / 2 : ℝ))) t := by
        intro t ht
        rw [Set.uIcc_of_le hlt_z.le] at ht
        have hHt : 0 < H - t := by linarith [ht.2, hz.2]
        have hinner : HasDerivAt (fun s : ℝ ↦ H - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub H
        have hsq : HasDerivAt (fun s : ℝ ↦ √(H - s)) ((-1) / (2 * √(H - t))) t :=
          hinner.sqrt hHt.ne'
        refine (hsq.const_mul (-(2 / √c))).congr_deriv ?_
        rw [Real.rpow_neg hHt.le, ← Real.sqrt_eq_rpow]
        have hsqrt_ne : √(H - t) ≠ 0 := (Real.sqrt_pos.mpr hHt).ne'
        field_simp [hsqrt_ne, (Real.sqrt_pos.mpr hc_pos).ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_maj hmaj_int]; ring
    have hle_abs : |x z - x z₀| ≤ ∫ t in z₀..z, |deriv x t| := by
      rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs hlt_z.le
    have hle_maj : ∫ t in z₀..z, |deriv x t| ≤
        ∫ t in z₀..z, (1 / √c) * (H - t) ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hlt_z.le hint_deriv.abs hmaj_int ?_
      intro t ht; exact hdx_bound t ⟨ht.1, by linarith [ht.2, hz.2]⟩
    have hle_tail : (2 / √c) * (√(H - z₀) - √(H - z)) ≤ (2 / √c) * √(H - z₀) := by
      have : 0 ≤ (2 / √c) * √(H - z) := by positivity
      linarith
    linarith
  have hno_blow : ¬ Tendsto x (𝓝[<] H) atTop := by
    intro hblow
    have hM := (tendsto_atTop.mp hblow) (x z₀ + (2 / √c) * √(H - z₀) + 1)
    have hev : ∀ᶠ z in 𝓝[<] H, z ∈ Set.Ico z₀ H ∧ x z₀ + (2 / √c) * √(H - z₀) + 1 ≤ x z := by
      filter_upwards [Ico_mem_nhdsLT hz₀.2, hM] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    obtain ⟨z, hzI, hzM⟩ := hev.exists
    have hb := (abs_le.mp (hx_bound z hzI)).2
    linarith
  have hex_lim : ∃ L : ℝ, Tendsto x (𝓝[<] H) (𝓝 L) := by
    have hbdd_above : ∀ z₁ ∈ Set.Ico z₀ H, BddAbove (x '' Set.Ico z₁ H) := by
      intro z₁ hz₁
      refine ⟨x z₀ + (2 / √c) * √(H - z₀), ?_⟩
      rintro y ⟨z, hz, rfl⟩
      linarith [(abs_le.mp (hx_bound z ⟨le_trans hz₁.1 hz.1, hz.2⟩)).2]
    have hbdd_below : ∀ z₁ ∈ Set.Ico z₀ H, BddBelow (x '' Set.Ico z₁ H) := by
      intro z₁ hz₁
      refine ⟨x z₀ - (2 / √c) * √(H - z₀), ?_⟩
      rintro y ⟨z, hz, rfl⟩
      linarith [(abs_le.mp (hx_bound z ⟨le_trans hz₁.1 hz.1, hz.2⟩)).1]
    by_cases hpos : ∃ z₁ ∈ Set.Ico z₀ H, 0 ≤ F z₁
    · obtain ⟨z₁, hz₁, hFz₁⟩ := hpos
      have hmono : MonotoneOn x (Set.Ico z₁ H) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ico z₁ H)
        · exact hx_cont.mono (fun t ht ↦ ⟨by linarith [hz₀.1, hz₁.1, ht.1], ht.2⟩)
        · intro t ht
          rw [interior_Ico] at ht
          exact (hx_diff t ⟨by linarith [hz₀.1, hz₁.1, ht.1], ht.2⟩).differentiableWithinAt
        · intro t ht
          rw [interior_Ico] at ht
          have ht_Ioo : t ∈ Set.Ioo 0 H := ⟨by linarith [hz₀.1, hz₁.1, ht.1], ht.2⟩
          have hz₁_Ioo : z₁ ∈ Set.Ioo 0 H := ⟨by linarith [hz₀.1, hz₁.1], hz₁.2⟩
          have hFt_nonneg : 0 ≤ F t := by
            rw [hF_eq t ht_Ioo]
            rw [hF_eq z₁ hz₁_Ioo] at hFz₁
            have hsq : z₁ ^ 2 ≤ t ^ 2 := by nlinarith [hz₀.1, hz₁.1, ht.1]
            have hcoeff : 0 ≤ ρ * g / (2 * σ) := by positivity
            linarith [mul_le_mul_of_nonneg_left hsq hcoeff]
          have hden : 0 < √(1 + deriv x t ^ 2) := Real.sqrt_pos.mpr (one_add_sq_pos _)
          have hdiv_nn : 0 ≤ deriv x t / √(1 + deriv x t ^ 2) := hFt_nonneg
          exact (div_nonneg_iff.mp hdiv_nn).elim
            (fun h ↦ h.1) (fun h ↦ absurd h.2 hden.not_ge)
      exact tendsto_nhdsWithin_Iio_of_monotoneOn_bddAbove hz₁.2 hmono (hbdd_above z₁ hz₁)
    · push Not at hpos
      have hanti : AntitoneOn x (Set.Ico z₀ H) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ico z₀ H)
        · exact hx_cont.mono (fun t ht ↦ ⟨by linarith [hz₀.1, ht.1], ht.2⟩)
        · intro t ht
          rw [interior_Ico] at ht
          exact (hx_diff t ⟨by linarith [hz₀.1, ht.1], ht.2⟩).differentiableWithinAt
        · intro t ht
          rw [interior_Ico] at ht
          have hFt_nonpos : F t ≤ 0 := (hpos t ⟨ht.1.le, ht.2⟩).le
          have hden : 0 < √(1 + deriv x t ^ 2) := Real.sqrt_pos.mpr (one_add_sq_pos _)
          have hdiv_np : deriv x t / √(1 + deriv x t ^ 2) ≤ 0 := hFt_nonpos
          exact (div_nonpos_iff.mp hdiv_np).elim
            (fun h ↦ absurd h.2 hden.not_ge) (fun h ↦ h.1)
      exact tendsto_nhdsWithin_Iio_of_antitoneOn_bddBelow hz₀.2 hanti
        (hbdd_below z₀ ⟨le_rfl, hz₀.2⟩)
  exact ⟨hex_lim, hno_blow⟩

/-! ### 3. First Integral `\eqref{Sol}` and Geometric Parameter Relations (§3.2) -/

/-- Exact trigonometric antiderivative on `[-\cot \theta, v]`:
`\int_{-\cot \theta}^{v} (1 + u^2)^{-3/2} du = \cos \theta + v / \sqrt{1 + v^2}` for
`0 < \theta < \pi`. -/
theorem integral_inv_one_add_sq_three_halves {θ v : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) :
    ∫ u in (-Real.cot θ)..v, (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) =
      Real.cos θ + v / √(1 + v ^ 2) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 2 : ℝ)))
      volume (-Real.cot θ) v := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.rpow (continuous_const.add (continuous_id.pow 2)) continuous_const ?_
    intro u; left; exact (one_add_sq_pos u).ne'
  have hderiv : ∀ u ∈ Set.uIcc (-Real.cot θ) v,
      HasDerivAt (fun w : ℝ ↦ w / √(1 + w ^ 2)) ((1 + u ^ 2) ^ (-(3 / 2 : ℝ))) u := by
    intro u _
    refine (hasDerivAt_div_sqrt_one_add_sq u).congr_deriv ?_
    rw [Real.rpow_neg (one_add_sq_pos u).le, one_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    neg_cot_div_sqrt_one_add_sq (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1)]
  ring

/-- **First integral `\eqref{Sol}` (`Cantilever_meniscus.tex:195`)**: any solution `x` on `(0, H)`
to `\rho g z = \sigma \kappa_v` with `\lim_{z \to 0^+} \dot{x}(z) = -\cot \theta`
(`0 < \theta \le \pi/2`) satisfies
`z^2 = (2\sigma / (\rho g)) (\cos \theta + \dot{x}(z) / \sqrt{1 + \dot{x}(z)^2})`. -/
theorem first_integral_meniscus
    {ρ g σ H θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hH : 0 < H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    {x : ℝ → ℝ}
    (hdx_diff : ∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ (deriv x) z)
    (hode : ∀ z ∈ Set.Ioo 0 H, ρ * g * z = σ * verticalCurvature x z)
    (hlim0 : Tendsto (deriv x) (𝓝[>] 0) (𝓝 (-Real.cot θ))) :
    ∀ z ∈ Set.Ioo 0 H,
      z ^ 2 = (2 * σ / (ρ * g)) * (Real.cos θ + deriv x z / √(1 + deriv x z ^ 2)) := by
  let F : ℝ → ℝ := fun z ↦ deriv x z / √(1 + deriv x z ^ 2)
  let G : ℝ → ℝ := fun z ↦ F z - (ρ * g / (2 * σ)) * z ^ 2
  have hG_deriv : ∀ z ∈ Set.Ioo 0 H, HasDerivAt G 0 z := by
    intro z hz
    have hF : HasDerivAt F (verticalCurvature x z) z := by
      have hc : HasDerivAt F
          (1 / (1 + deriv x z ^ 2) ^ (3 / 2 : ℝ) * deriv (deriv x) z) z :=
        (hasDerivAt_div_sqrt_one_add_sq (deriv x z)).comp z (hdx_diff z hz).hasDerivAt
      refine hc.congr_deriv ?_
      rw [verticalCurvature_apply]; ring
    have hquad : HasDerivAt (fun t : ℝ ↦ (ρ * g / (2 * σ)) * t ^ 2) ((ρ * g / σ) * z) z := by
      have hp : HasDerivAt (fun t : ℝ ↦ (ρ * g / (2 * σ)) * t ^ 2)
          ((ρ * g / (2 * σ)) * ((2 : ℕ) * z ^ (2 - 1))) z :=
        (hasDerivAt_pow 2 z).const_mul (ρ * g / (2 * σ))
      refine hp.congr_deriv ?_
      norm_num; field_simp [hσ.ne']
    have hode_z : verticalCurvature x z = (ρ * g / σ) * z := by
      have := hode z hz
      field_simp [hσ.ne']; linarith
    refine (hF.sub hquad).congr_deriv ?_
    rw [hode_z, sub_self]
  have hG_diff : DifferentiableOn ℝ G (Set.Ioo 0 H) :=
    fun z hz ↦ (hG_deriv z hz).differentiableAt.differentiableWithinAt
  have hG_const : ∀ z₁ ∈ Set.Ioo 0 H, ∀ z₂ ∈ Set.Ioo 0 H, G z₁ = G z₂ :=
    fun z₁ hz₁ z₂ hz₂ ↦ (isOpen_Ioo : IsOpen (Set.Ioo 0 H)).is_const_of_deriv_eq_zero
      isPreconnected_Ioo hG_diff (fun z hz ↦ (hG_deriv z hz).deriv) hz₁ hz₂
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 (-Real.cos θ)) := by
    have hF_lim : Tendsto F (𝓝[>] 0) (𝓝 (-Real.cos θ)) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ u / √(1 + u ^ 2)) (-Real.cot θ) :=
        (hasDerivAt_div_sqrt_one_add_sq (-Real.cot θ)).continuousAt
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
      have hcomp := hcont.tendsto.comp hlim0
      rw [neg_cot_div_sqrt_one_add_sq hsin] at hcomp
      exact hcomp
    have hq_lim : Tendsto (fun z : ℝ ↦ (ρ * g / (2 * σ)) * z ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℝ ↦ (ρ * g / (2 * σ)) * z ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [G] using hF_lim.sub hq_lim
  intro z hz
  have hG_eq : G z = -Real.cos θ := by
    have hev : ∀ᶠ w in 𝓝[>] 0, G w = G z := by
      filter_upwards [Ioo_mem_nhdsGT hH] with w hw using hG_const w hw z hz
    exact (tendsto_nhds_unique (hG_lim.congr' hev) tendsto_const_nhds).symm
  have h1 : F z + Real.cos θ = (ρ * g / (2 * σ)) * z ^ 2 := by
    dsimp [G] at hG_eq; linarith
  dsimp [F] at h1
  field_simp [hρ.ne', hg.ne', hσ.ne'] at h1 ⊢
  linarith

/-- **Neck height relation (`Cantilever_meniscus.tex:211`)**: at the minimum-width height
`z_* = H - H₀` where `\dot{x}(H - H₀) = 0`, we have
`(H - H₀)^2 = (2\sigma / (\rho g)) \cos \theta`. -/
theorem neck_height_eq
    {ρ g σ H H₀ θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hH : 0 < H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    {x : ℝ → ℝ}
    (hdx_diff : ∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ (deriv x) z)
    (hode : ∀ z ∈ Set.Ioo 0 H, ρ * g * z = σ * verticalCurvature x z)
    (hlim0 : Tendsto (deriv x) (𝓝[>] 0) (𝓝 (-Real.cot θ)))
    (hneck : H - H₀ = 0 ∧ θ = π / 2 ∨ (H - H₀ ∈ Set.Ioo 0 H ∧ deriv x (H - H₀) = 0)) :
    (H - H₀) ^ 2 = (2 * σ / (ρ * g)) * Real.cos θ := by
  rcases hneck with ⟨hz0, hpi⟩ | ⟨hz_Ioo, hdx0⟩
  · rw [hz0, hpi, Real.cos_pi_div_two]; ring
  · have hsol := first_integral_meniscus hρ hg hσ hH hθ0 hθ1 hdx_diff hode hlim0 (H - H₀) hz_Ioo
    simpa [hdx0] using hsol

/-- **Total height and height ratio (`\eqref{Max}`, `\eqref{Parameters}`,
`Cantilever_meniscus.tex:224,241`)**: under `\lim_{z \to H^-} \dot{x}(z) = \infty`, we have
`H^2 = (2\sigma / (\rho g)) (1 + \cos \theta)` and
`((H - H₀) / H)^2 = \cos \theta / (1 + \cos \theta)`. -/
theorem total_height_eq
    {ρ g σ H H₀ θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hH : 0 < H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    {x : ℝ → ℝ}
    (hdx_diff : ∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ (deriv x) z)
    (hode : ∀ z ∈ Set.Ioo 0 H, ρ * g * z = σ * verticalCurvature x z)
    (hlim0 : Tendsto (deriv x) (𝓝[>] 0) (𝓝 (-Real.cot θ)))
    (hlimH : Tendsto (deriv x) (𝓝[<] H) atTop)
    (hneck_sq : (H - H₀) ^ 2 = (2 * σ / (ρ * g)) * Real.cos θ) :
    H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos θ) ∧
      ((H - H₀) / H) ^ 2 = Real.cos θ / (1 + Real.cos θ) := by
  have hsol := first_integral_meniscus hρ hg hσ hH hθ0 hθ1 hdx_diff hode hlim0
  have hF_lim : Tendsto (fun z ↦ deriv x z / √(1 + deriv x z ^ 2)) (𝓝[<] H) (𝓝 1) := by
    have hdiv : Tendsto (fun u : ℝ ↦ u / √(1 + u ^ 2)) atTop (𝓝 1) := by
      have hev : ∀ᶠ u : ℝ in atTop, u / √(1 + u ^ 2) = 1 / √(u⁻¹ ^ 2 + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        have hpos : 0 < 1 + u ^ 2 := one_add_sq_pos u
        have hid : u⁻¹ ^ 2 + 1 = (1 + u ^ 2) / u ^ 2 := by field_simp [hu.ne']
        rw [hid, Real.sqrt_div hpos.le, Real.sqrt_sq hu.le]
        field_simp [hu.ne', (Real.sqrt_pos.mpr hpos).ne']
      have h1 : Tendsto (fun u : ℝ ↦ u⁻¹ ^ 2 + 1) atTop (𝓝 1) := by
        have hinv : Tendsto (fun u : ℝ ↦ u⁻¹ ^ 2 + 1) atTop (𝓝 (0 ^ 2 + 1)) :=
          ((tendsto_inv_atTop_zero : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0)).pow 2).add_const 1
        simpa using hinv
      have hcont : Tendsto (fun u : ℝ ↦ 1 / √(u⁻¹ ^ 2 + 1)) atTop (𝓝 1) := by
        have hdiv1 : Tendsto (fun u : ℝ ↦ (1 : ℝ) / √(u⁻¹ ^ 2 + 1)) atTop (𝓝 (1 / √1)) :=
          tendsto_const_nhds.div h1.sqrt (by norm_num)
        simpa using hdiv1
      exact hcont.congr' (hev.mono fun u hu ↦ hu.symm)
    exact hdiv.comp hlimH
  have hrhs_lim : Tendsto
      (fun z ↦ (2 * σ / (ρ * g)) * (Real.cos θ + deriv x z / √(1 + deriv x z ^ 2)))
      (𝓝[<] H) (𝓝 ((2 * σ / (ρ * g)) * (Real.cos θ + 1))) :=
    (hF_lim.const_add _).const_mul _
  have hlhs_lim : Tendsto (fun z : ℝ ↦ z ^ 2) (𝓝[<] H) (𝓝 (H ^ 2)) :=
    (continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds
  have hev_eq : ∀ᶠ z in 𝓝[<] H,
      z ^ 2 = (2 * σ / (ρ * g)) * (Real.cos θ + deriv x z / √(1 + deriv x z ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsLT hH] with z hz using hsol z hz
  have hH_sq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos θ) := by
    have := tendsto_nhds_unique (hlhs_lim.congr' hev_eq) hrhs_lim
    linarith
  refine ⟨hH_sq, ?_⟩
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have h1cos_ne : 1 + Real.cos θ ≠ 0 := by linarith
  have hcoeff_ne : (2 * σ / (ρ * g)) ≠ 0 := by positivity
  rw [div_pow, hneck_sq, hH_sq]
  field_simp [h1cos_ne, hcoeff_ne]

/-- **Extremal pinch-off height equations (`\eqref{Extremal}`, `Cantilever_meniscus.tex:248`)**:
given `H₀ ≤ H`, `0 ≤ H`, and the squared relations `(H - H₀)^2 = (2\sigma/(\rho g)) \cos \vartheta`
and `H^2 = (2\sigma/(\rho g))(1 + \cos \vartheta)`, their square-root forms hold. -/
theorem extremal_pinchoff_heights
    {ρ g σ H H₀ ϑ : ℝ} (hH₀_le : H₀ ≤ H) (hH_nonneg : 0 ≤ H)
    (hneck : (H - H₀) ^ 2 = (2 * σ / (ρ * g)) * Real.cos ϑ)
    (hmax : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos ϑ)) :
    H - H₀ = √((2 * σ / (ρ * g)) * Real.cos ϑ) ∧
      H = √((2 * σ / (ρ * g)) * (1 + Real.cos ϑ)) := by
  refine ⟨?_, ?_⟩
  · rw [← hneck, Real.sqrt_sq (sub_nonneg.mpr hH₀_le)]
  · rw [← hmax, Real.sqrt_sq hH_nonneg]

/-! ### 4. Explicit Existence, Uniqueness, and Non-Vacuity of the Meniscus Curve -/

/-- Exact derivative `\dot{x}(z)` of the hydrostatic meniscus profile solving `\eqref{Sol}` on
`[0, H)`. -/
def meniscusDeriv (ρ g σ θ z : ℝ) : ℝ :=
  (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) / √(1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2)

/-- Definitional expansion of `meniscusDeriv`. -/
theorem meniscusDeriv_def (ρ g σ θ : ℝ) :
    meniscusDeriv ρ g σ θ = fun z ↦
      (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) /
        √(1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2) := by
  rfl

/-- Pointwise evaluation of `meniscusDeriv`. -/
@[simp]
theorem meniscusDeriv_apply (ρ g σ θ z : ℝ) :
    meniscusDeriv ρ g σ θ z =
      (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) /
        √(1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2) := by
  rfl

/-- Canonical hydrostatic meniscus curve `x(z) = W + \int_0^z \dot{x}(t)\,dt` on `[0, H)`. -/
def meniscusCurve (ρ g σ W θ z : ℝ) : ℝ :=
  W + ∫ t in (0 : ℝ)..z, meniscusDeriv ρ g σ θ t

/-- Definitional expansion of `meniscusCurve`. -/
theorem meniscusCurve_def (ρ g σ W θ : ℝ) :
    meniscusCurve ρ g σ W θ = fun z ↦ W + ∫ t in (0 : ℝ)..z, meniscusDeriv ρ g σ θ t := by
  rfl

/-- Pointwise evaluation of `meniscusCurve`. -/
@[simp]
theorem meniscusCurve_apply (ρ g σ W θ z : ℝ) :
    meniscusCurve ρ g σ W θ z = W + ∫ t in (0 : ℝ)..z, meniscusDeriv ρ g σ θ t := by
  rfl

/-- At `z = 0`, `meniscusCurve ρ g σ W θ 0 = W`. -/
theorem meniscusCurve_zero (ρ g σ W θ : ℝ) :
    meniscusCurve ρ g σ W θ 0 = W := by
  simp [meniscusCurve_apply]

/-- Continuity of `meniscusDeriv` on `(-H, H)`. -/
theorem continuousOn_meniscusDeriv_Ioo
    {ρ g σ θ H : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos θ))) :
    ContinuousOn (meniscusDeriv ρ g σ θ) (Set.Ioo (-H) H) := by
  intro z hz
  have hz_abs : |z| < H := abs_lt.mpr hz
  have hlt : |ρ * g / (2 * σ) * |z| ^ 2 - Real.cos θ| < 1 :=
    meniscusRatio_bounds hρ hg hσ hθ0 hθ1 hH (abs_nonneg z) hz_abs
  rw [sq_abs] at hlt
  have hrad : 1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2 ≠ 0 := by
    nlinarith [abs_lt.mp hlt]
  have hsqrt_ne : √(1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2) ≠ 0 := by
    rw [ne_eq, Real.sqrt_eq_zero']
    nlinarith [abs_lt.mp hlt]
  have hc : ContinuousAt (meniscusDeriv ρ g σ θ) z := by
    rw [meniscusDeriv_def]
    refine ContinuousAt.div ?_ (ContinuousAt.sqrt ?_) hsqrt_ne <;> fun_prop
  exact hc.continuousWithinAt

/-- Continuity of `meniscusDeriv` on `[0, H)`. -/
theorem continuousOn_meniscusDeriv
    {ρ g σ θ H : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos θ))) :
    ContinuousOn (meniscusDeriv ρ g σ θ) (Set.Ico 0 H) := by
  have hH_pos : 0 < H := by
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
    rw [hH]; positivity
  exact (continuousOn_meniscusDeriv_Ioo hρ hg hσ hθ0 hθ1 hH).mono
    (fun z hz ↦ ⟨by linarith [hH_pos, hz.1], hz.2⟩)

/-- Derivative of `meniscusCurve` at any `z ∈ (-H, H)` (in particular on `[0, H)`). -/
theorem hasDerivAt_meniscusCurve
    {ρ g σ W θ H z : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos θ)))
    (hz0 : -H < z) (hzH : z < H) :
    HasDerivAt (meniscusCurve ρ g σ W θ) (meniscusDeriv ρ g σ θ z) z := by
  have hH_pos : 0 < H := by
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
    rw [hH]; positivity
  have hcont_Ioo := continuousOn_meniscusDeriv_Ioo hρ hg hσ hθ0 hθ1 hH
  have hcont : ContinuousAt (meniscusDeriv ρ g σ θ) z :=
    (hcont_Ioo z ⟨hz0, hzH⟩).continuousAt (Ioo_mem_nhds hz0 hzH)
  have hmeas : StronglyMeasurableAtFilter (meniscusDeriv ρ g σ θ) (𝓝 z) volume :=
    ContinuousOn.stronglyMeasurableAtFilter (isOpen_Ioo : IsOpen (Set.Ioo (-H) H))
      hcont_Ioo z ⟨hz0, hzH⟩
  have hint_z : IntervalIntegrable (meniscusDeriv ρ g σ θ) volume 0 z := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hcont_Ioo.mono ?_
    intro t ht
    rcases Set.mem_uIcc.mp ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint_z hmeas hcont
  have hcur : meniscusCurve ρ g σ W θ = fun s ↦ W + ∫ t in (0 : ℝ)..s, meniscusDeriv ρ g σ θ t :=
    meniscusCurve_def ρ g σ W θ
  rw [hcur]
  exact hderiv.const_add W

/-- Explicit second derivative of `meniscusDeriv` on `[0, H)`. -/
theorem hasDerivAt_meniscusDeriv
    {ρ g σ θ H z : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hH : H = √((2 * σ / (ρ * g)) * (1 + Real.cos θ)))
    (hz0 : 0 ≤ z) (hzH : z < H) :
    HasDerivAt (meniscusDeriv ρ g σ θ)
      ((ρ * g / σ) * z / (1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2) ^ (3 / 2 : ℝ)) z := by
  let u : ℝ → ℝ := fun t ↦ ρ * g / (2 * σ) * t ^ 2 - Real.cos θ
  have hu_lt : |u z| < 1 := meniscusRatio_bounds hρ hg hσ hθ0 hθ1 hH hz0 hzH
  have hrad_pos : 0 < 1 - u z ^ 2 := by nlinarith [abs_lt.mp hu_lt]
  have hsqrt_pos : 0 < √(1 - u z ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hu_deriv : HasDerivAt u ((ρ * g / σ) * z) z := by
    have hp : HasDerivAt u ((ρ * g / (2 * σ)) * ((2 : ℕ) * z ^ (2 - 1))) z :=
      ((hasDerivAt_pow 2 z).const_mul (ρ * g / (2 * σ))).sub_const (Real.cos θ)
    refine hp.congr_deriv ?_
    norm_num; field_simp [hσ.ne']
  have hinner : HasDerivAt (fun t ↦ 1 - u t ^ 2) (-(2 * u z * ((ρ * g / σ) * z))) z := by
    have hp : HasDerivAt (fun t ↦ 1 - u t ^ 2)
        (-((2 : ℕ) * u z ^ (2 - 1) * ((ρ * g / σ) * z))) z :=
      (hu_deriv.fun_pow 2).const_sub 1
    refine hp.congr_deriv ?_
    norm_num
  have hden : HasDerivAt (fun t ↦ √(1 - u t ^ 2))
      (-(u z * ((ρ * g / σ) * z)) / √(1 - u z ^ 2)) z := by
    refine (hinner.sqrt hrad_pos.ne').congr_deriv ?_
    field_simp [hsqrt_pos.ne']
  have hdiv : HasDerivAt (meniscusDeriv ρ g σ θ)
      (((ρ * g / σ) * z * √(1 - u z ^ 2) -
          u z * (-(u z * ((ρ * g / σ) * z)) / √(1 - u z ^ 2))) /
        √(1 - u z ^ 2) ^ 2) z := by
    rw [meniscusDeriv_def]
    exact hu_deriv.div hden hsqrt_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq : √(1 - u z ^ 2) ^ 2 = 1 - u z ^ 2 := Real.sq_sqrt hrad_pos.le
  have hrpow : (1 - u z ^ 2) ^ (3 / 2 : ℝ) = (1 - u z ^ 2) * √(1 - u z ^ 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hrad_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hd_u : u z = ρ * g / (2 * σ) * z ^ 2 - Real.cos θ := rfl
  rw [← hd_u, hrpow, hsq]
  field_simp [hrad_pos.ne', hsqrt_pos.ne']
  rw [hsq]; ring

/-- **Existence of the hydrostatic meniscus curve**: for all positive `ρ, g, σ`, any `W : ℝ`,
and `θ ∈ (0, π/2]`, `meniscusCurve ρ g σ W θ` is continuous on `[0, H)`, `C^2` on `(0, H)`, solves
the ODE `\eqref{Eq}` (`ρ g z = σ κ_v`), satisfies `x(0) = W`, `\dot{x}(0^+) = -\cot θ`,
`\dot{x}(H^-) = +∞`, and reaches its minimum width at `z_* = √((2σ/(ρg)) \cos θ)`. -/
theorem meniscusCurve_solves_ode
    {ρ g σ W θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    let H := √((2 * σ / (ρ * g)) * (1 + Real.cos θ))
    let z_star := √((2 * σ / (ρ * g)) * Real.cos θ)
    0 < H ∧
      ContinuousOn (meniscusCurve ρ g σ W θ) (Set.Ico 0 H) ∧
      (∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ (meniscusCurve ρ g σ W θ) z) ∧
      (∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ (deriv (meniscusCurve ρ g σ W θ)) z) ∧
      (∀ z ∈ Set.Ioo 0 H, deriv (meniscusCurve ρ g σ W θ) z = meniscusDeriv ρ g σ θ z) ∧
      (∀ z ∈ Set.Ioo 0 H, ρ * g * z = σ * verticalCurvature (meniscusCurve ρ g σ W θ) z) ∧
      meniscusCurve ρ g σ W θ 0 = W ∧
      Tendsto (deriv (meniscusCurve ρ g σ W θ)) (𝓝[>] 0) (𝓝 (-Real.cot θ)) ∧
      Tendsto (deriv (meniscusCurve ρ g σ W θ)) (𝓝[<] H) atTop ∧
      (z_star ∈ Set.Ico 0 H ∧ deriv (meniscusCurve ρ g σ W θ) z_star = 0) := by
  intro H z_star
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hz_star_lt : z_star < H := by
    dsimp [z_star, H]
    exact Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [show 0 < 2 * σ / (ρ * g) by positivity])
  have hderiv_eq_Ioo : ∀ z ∈ Set.Ioo (-H) H,
      deriv (meniscusCurve ρ g σ W θ) z = meniscusDeriv ρ g σ θ z :=
    fun z hz ↦ (hasDerivAt_meniscusCurve hρ hg hσ hθ0 hθ1 rfl hz.1 hz.2).deriv
  have hderiv_eq : ∀ z ∈ Set.Ioo 0 H,
      deriv (meniscusCurve ρ g σ W θ) z = meniscusDeriv ρ g σ θ z :=
    fun z hz ↦ hderiv_eq_Ioo z ⟨by linarith [hH_pos, hz.1], hz.2⟩
  have hcont : ContinuousOn (meniscusCurve ρ g σ W θ) (Set.Ico 0 H) := fun z hz ↦
    (hasDerivAt_meniscusCurve hρ hg hσ hθ0 hθ1 rfl
      (by linarith [hH_pos, hz.1]) hz.2).continuousAt.continuousWithinAt
  have hdx_diff : ∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ (deriv (meniscusCurve ρ g σ W θ)) z := by
    intro z hz
    have hev : deriv (meniscusCurve ρ g σ W θ) =ᶠ[𝓝 z] meniscusDeriv ρ g σ θ := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht using hderiv_eq t ht
    exact (hasDerivAt_meniscusDeriv hρ hg hσ hθ0 hθ1 rfl
      hz.1.le hz.2).differentiableAt.congr_of_eventuallyEq hev
  have hode : ∀ z ∈ Set.Ioo 0 H,
      ρ * g * z = σ * verticalCurvature (meniscusCurve ρ g σ W θ) z := by
    intro z hz
    have hev : deriv (meniscusCurve ρ g σ W θ) =ᶠ[𝓝 z] meniscusDeriv ρ g σ θ := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht using hderiv_eq t ht
    have hdd : deriv (deriv (meniscusCurve ρ g σ W θ)) z =
        (ρ * g / σ) * z / (1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2) ^ (3 / 2 : ℝ) := by
      rw [hev.deriv_eq]
      exact (hasDerivAt_meniscusDeriv hρ hg hσ hθ0 hθ1 rfl hz.1.le hz.2).deriv
    let u : ℝ := ρ * g / (2 * σ) * z ^ 2 - Real.cos θ
    have hu_lt : |u| < 1 := meniscusRatio_bounds hρ hg hσ hθ0 hθ1 rfl hz.1.le hz.2
    have hrad : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.mp hu_lt]
    have hdx_z : deriv (meniscusCurve ρ g σ W θ) z = u / √(1 - u ^ 2) := by
      rw [hderiv_eq z hz, meniscusDeriv_apply]
    have hden_eq : 1 + deriv (meniscusCurve ρ g σ W θ) z ^ 2 = (1 - u ^ 2)⁻¹ := by
      rw [hdx_z, div_pow, Real.sq_sqrt hrad.le]
      field_simp [hrad.ne']; ring
    have hpow_eq : (1 + deriv (meniscusCurve ρ g σ W θ) z ^ 2) ^ (3 / 2 : ℝ) =
        ((1 - u ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [hden_eq, Real.inv_rpow hrad.le]
    rw [verticalCurvature_apply, hdd, hpow_eq, div_inv_eq_mul, div_mul_cancel₀ _
      (Real.rpow_pos_of_pos hrad _).ne']
    field_simp [hσ.ne']
  have hlim0 : Tendsto (deriv (meniscusCurve ρ g σ W θ)) (𝓝[>] 0) (𝓝 (-Real.cot θ)) := by
    have hcont0 : ContinuousAt (meniscusDeriv ρ g σ θ) 0 :=
      (continuousOn_meniscusDeriv_Ioo hρ hg hσ hθ0 hθ1 rfl 0
        ⟨by linarith [hH_pos], hH_pos⟩).continuousAt (Ioo_mem_nhds (by linarith [hH_pos]) hH_pos)
    have hval0 : meniscusDeriv ρ g σ θ 0 = -Real.cot θ := by
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
      simp only [meniscusDeriv_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_sub, even_two, Even.neg_pow]
      have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsq, Real.sqrt_sq hsin_pos.le, Real.cot_eq_cos_div_sin]; ring
    have hev0 : ∀ᶠ z in 𝓝[>] 0, deriv (meniscusCurve ρ g σ W θ) z = meniscusDeriv ρ g σ θ z := by
      filter_upwards [Ioo_mem_nhdsGT hH_pos] with z hz using hderiv_eq z hz
    rw [← hval0]
    exact (hcont0.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev0.mono fun z hz ↦ hz.symm)
  have hlimH : Tendsto (deriv (meniscusCurve ρ g σ W θ)) (𝓝[<] H) atTop := by
    have hevH : ∀ᶠ z in 𝓝[<] H, deriv (meniscusCurve ρ g σ W θ) z = meniscusDeriv ρ g σ θ z := by
      filter_upwards [Ioo_mem_nhdsLT hH_pos] with z hz using hderiv_eq z hz
    refine Tendsto.congr' (hevH.mono fun z hz ↦ hz.symm) ?_
    have hu_lim : Tendsto (fun z : ℝ ↦ ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) (𝓝[<] H) (𝓝 1) := by
      have hc : ContinuousAt (fun z : ℝ ↦ ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) H := by fun_prop
      have hval : ρ * g / (2 * σ) * H ^ 2 - Real.cos θ = 1 := by
        dsimp [H]
        rw [Real.sq_sqrt (by positivity)]
        field_simp [hρ.ne', hg.ne', hσ.ne']; ring
      simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hrad_lim : Tendsto (fun z : ℝ ↦ √(1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2))
        (𝓝[<] H) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun z : ℝ ↦ √(1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2))
            (𝓝[<] H) (𝓝 √(1 - (1 : ℝ) ^ 2)) :=
          ((hu_lim.pow 2).const_sub 1).sqrt
        simpa using h0
      · filter_upwards [Ioo_mem_nhdsLT hH_pos] with z hz
        have hlt := meniscusRatio_bounds hρ hg hσ hθ0 hθ1 rfl hz.1.le hz.2
        exact Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hlt])
    have heq_fun : meniscusDeriv ρ g σ θ = fun z ↦
        (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) *
          (√(1 - (ρ * g / (2 * σ) * z ^ 2 - Real.cos θ) ^ 2))⁻¹ := by
      ext z; rw [meniscusDeriv_apply, div_eq_mul_inv]
    rw [heq_fun]
    exact Tendsto.pos_mul_atTop (by norm_num) hu_lim (tendsto_inv_nhdsGT_zero.comp hrad_lim)
  have hz_star_val : deriv (meniscusCurve ρ g σ W θ) z_star = 0 := by
    have hz_nonneg : 0 ≤ z_star := by dsimp [z_star]; positivity
    rw [hderiv_eq_Ioo z_star ⟨by linarith [hH_pos], hz_star_lt⟩, meniscusDeriv_apply]
    have hz_sq : z_star ^ 2 = (2 * σ / (ρ * g)) * Real.cos θ := by
      dsimp [z_star]; exact Real.sq_sqrt (by positivity)
    rw [hz_sq]
    have hzero : ρ * g / (2 * σ) * ((2 * σ / (ρ * g)) * Real.cos θ) - Real.cos θ = 0 := by
      field_simp [hρ.ne', hg.ne', hσ.ne']; ring
    rw [hzero, zero_div]
  refine ⟨hH_pos, hcont,
    fun z hz ↦ (hasDerivAt_meniscusCurve hρ hg hσ hθ0 hθ1 rfl
      (by linarith [hH_pos, hz.1]) hz.2).differentiableAt,
    hdx_diff, hderiv_eq, hode, meniscusCurve_zero ρ g σ W θ, hlim0, hlimH, ?_⟩
  exact ⟨⟨by dsimp [z_star]; positivity, hz_star_lt⟩, hz_star_val⟩

/-- Minimum-width property of `meniscusCurve`: for any `z ∈ [0, H)`,
`meniscusCurve ρ g σ W θ z_star ≤ meniscusCurve ρ g σ W θ z` where
`z_star = √((2σ/(ρg)) cos θ)`. -/
theorem meniscusCurve_min_at_neck
    {ρ g σ W θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    let H := √((2 * σ / (ρ * g)) * (1 + Real.cos θ))
    let z_star := √((2 * σ / (ρ * g)) * Real.cos θ)
    ∀ z ∈ Set.Ico 0 H, meniscusCurve ρ g σ W θ z_star ≤ meniscusCurve ρ g σ W θ z := by
  intro H z_star z hz
  have hsol := meniscusCurve_solves_ode hρ hg hσ hθ0 hθ1 (W := W)
  rcases hsol with ⟨_, hcont, hx_diff, _, hderiv_eq, _, _, _, _, hz_mem, _⟩
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have hz_star_sq : z_star ^ 2 = (2 * σ / (ρ * g)) * Real.cos θ := by
    dsimp [z_star]; exact Real.sq_sqrt (by positivity)
  have hanti : AntitoneOn (meniscusCurve ρ g σ W θ) (Set.Icc 0 z_star) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 z_star)
    · exact hcont.mono (fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hz_mem.2⟩)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hx_diff t ⟨ht.1, lt_trans ht.2 hz_mem.2⟩).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [hderiv_eq t ⟨ht.1, lt_trans ht.2 hz_mem.2⟩, meniscusDeriv_apply]
      have hnum : ρ * g / (2 * σ) * t ^ 2 - Real.cos θ ≤ 0 := by
        have ht2 : t ^ 2 ≤ z_star ^ 2 := by nlinarith [ht.1, ht.2]
        have hcoeff : 0 ≤ ρ * g / (2 * σ) := by positivity
        calc ρ * g / (2 * σ) * t ^ 2 - Real.cos θ
            ≤ ρ * g / (2 * σ) * z_star ^ 2 - Real.cos θ := by gcongr
          _ = 0 := by rw [hz_star_sq]; field_simp [hρ.ne', hg.ne', hσ.ne']; ring
      exact div_nonpos_of_nonpos_of_nonneg hnum (Real.sqrt_nonneg _)
  have hmono : MonotoneOn (meniscusCurve ρ g σ W θ) (Set.Ico z_star H) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico z_star H)
    · exact hcont.mono (fun t ht ↦ ⟨le_trans hz_mem.1 ht.1, ht.2⟩)
    · intro t ht
      rw [interior_Ico] at ht
      exact (hx_diff t ⟨lt_of_le_of_lt hz_mem.1 ht.1, ht.2⟩).differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [hderiv_eq t ⟨lt_of_le_of_lt hz_mem.1 ht.1, ht.2⟩, meniscusDeriv_apply]
      have hnum : 0 ≤ ρ * g / (2 * σ) * t ^ 2 - Real.cos θ := by
        have ht2 : z_star ^ 2 ≤ t ^ 2 := by nlinarith [hz_mem.1, ht.1]
        have hcoeff : 0 ≤ ρ * g / (2 * σ) := by positivity
        calc 0 = ρ * g / (2 * σ) * z_star ^ 2 - Real.cos θ := by
              rw [hz_star_sq]; field_simp [hρ.ne', hg.ne', hσ.ne']; ring
          _ ≤ ρ * g / (2 * σ) * t ^ 2 - Real.cos θ := by gcongr
      exact div_nonneg hnum (Real.sqrt_nonneg _)
  rcases le_or_gt z z_star with hle | hgt
  · exact hanti ⟨hz.1, hle⟩ ⟨hz_mem.1, le_rfl⟩ hle
  · exact hmono ⟨le_rfl, hz_mem.2⟩ ⟨hgt.le, hz.2⟩ hgt.le

/-- **Uniqueness of the meniscus solution**: any solution `x` to the ODE `\eqref{Eq}` on `(0, H)`
continuous on `[0, H)` with `x(0) = W` and `\lim_{z \to 0^+} \dot{x}(z) = -\cot \theta`
(`0 < \theta \le \pi/2`) coincides identically with `meniscusCurve ρ g σ W θ` on `[0, H)`. -/
theorem eq_meniscusCurve_of_ode
    {ρ g σ W H θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ) (hH : 0 < H)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Ico 0 H))
    (hx_diff : ∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ x z)
    (hdx_diff : ∀ z ∈ Set.Ioo 0 H, DifferentiableAt ℝ (deriv x) z)
    (hode : ∀ z ∈ Set.Ioo 0 H, ρ * g * z = σ * verticalCurvature x z)
    (hx0 : x 0 = W)
    (hlim0 : Tendsto (deriv x) (𝓝[>] 0) (𝓝 (-Real.cot θ))) :
    H ≤ √((2 * σ / (ρ * g)) * (1 + Real.cos θ)) ∧
      ∀ z ∈ Set.Ico 0 H, x z = meniscusCurve ρ g σ W θ z := by
  have hsol := first_integral_meniscus hρ hg hσ hH hθ0 hθ1 hdx_diff hode hlim0
  have hH_le : H ≤ √((2 * σ / (ρ * g)) * (1 + Real.cos θ)) := by
    have hle_sq : ∀ z ∈ Set.Ioo 0 H, z ^ 2 < (2 * σ / (ρ * g)) * (1 + Real.cos θ) := by
      intro z hz
      have hFz_lt : deriv x z / √(1 + deriv x z ^ 2) < 1 := by
        have hpos : 0 < 1 + deriv x z ^ 2 := one_add_sq_pos _
        rw [div_lt_one (Real.sqrt_pos.mpr hpos)]
        have hsq : deriv x z ≤ |deriv x z| := le_abs_self _
        have hlt : |deriv x z| < √(1 + deriv x z ^ 2) := by
          rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        exact lt_of_le_of_lt hsq hlt
      rw [hsol z hz]
      have hc : 0 < 2 * σ / (ρ * g) := by positivity
      nlinarith
    have htend : Tendsto (fun z : ℝ ↦ z ^ 2) (𝓝[<] H) (𝓝 (H ^ 2)) :=
      (continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ z in 𝓝[<] H, z ^ 2 ≤ (2 * σ / (ρ * g)) * (1 + Real.cos θ) := by
      filter_upwards [Ioo_mem_nhdsLT hH] with z hz using (hle_sq z hz).le
    have hsq_le : H ^ 2 ≤ (2 * σ / (ρ * g)) * (1 + Real.cos θ) := le_of_tendsto htend hev
    rw [← Real.sqrt_sq hH.le]
    exact Real.sqrt_le_sqrt hsq_le
  have hdx_eq : ∀ z ∈ Set.Ioo 0 H, deriv x z = meniscusDeriv ρ g σ θ z := by
    intro z hz
    let u := ρ * g / (2 * σ) * z ^ 2 - Real.cos θ
    have hu_eq : deriv x z / √(1 + deriv x z ^ 2) = u := by
      have hz_sol := hsol z hz
      dsimp [u]
      field_simp [hρ.ne', hg.ne', hσ.ne'] at hz_sol ⊢
      linarith
    have hu_lt : |u| < 1 := by
      rw [← hu_eq]
      have hpos : 0 < 1 + deriv x z ^ 2 := one_add_sq_pos _
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), div_lt_one (Real.sqrt_pos.mpr hpos),
        ← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hrad_pos : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.mp hu_lt]
    have hsq_dx : deriv x z ^ 2 = u ^ 2 / (1 - u ^ 2) := by
      have hu2 : u ^ 2 = deriv x z ^ 2 / (1 + deriv x z ^ 2) := by
        rw [← hu_eq, div_pow, Real.sq_sqrt (one_add_sq_pos _).le]
      rw [hu2]
      have hpos : 0 < 1 + deriv x z ^ 2 := one_add_sq_pos _
      field_simp [hpos.ne']; ring
    have hsign : deriv x z * u ≥ 0 := by
      rw [← hu_eq, mul_div_assoc', ← sq]
      exact div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
    have heq_abs : |deriv x z| = |u| / √(1 - u ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, hsq_dx, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq_eq_abs]
    rw [meniscusDeriv_apply]
    change deriv x z = u / √(1 - u ^ 2)
    rcases le_or_gt 0 u with hu0 | hu0
    · have hdx0 : 0 ≤ deriv x z := by
        rcases eq_or_lt_of_le hu0 with heq | hpos
        · rw [← heq] at hsq_dx; simp at hsq_dx; simp [hsq_dx]
        · exact nonneg_of_mul_nonneg_left hsign hpos
      rw [← abs_of_nonneg hdx0, heq_abs, abs_of_nonneg hu0]
    · have hdx0 : deriv x z ≤ 0 := by nlinarith
      rw [← neg_neg (deriv x z), ← abs_of_nonpos hdx0, heq_abs, abs_of_neg hu0, neg_div]; ring
  refine ⟨hH_le, fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · rw [hx0, meniscusCurve_zero]
  · have hH_full := meniscusCurve_solves_ode hρ hg hσ hθ0 hθ1 (W := W)
    let g_diff : ℝ → ℝ := fun t ↦ x t - meniscusCurve ρ g σ W θ t
    have hconst_open : ∀ t₁ ∈ Set.Ioo 0 H, ∀ t₂ ∈ Set.Ioo 0 H, g_diff t₁ = g_diff t₂ := by
      have hg_diff : DifferentiableOn ℝ g_diff (Set.Ioo 0 H) := fun t ht ↦
        ((hx_diff t ht).sub
          (hH_full.2.2.1 t ⟨ht.1, lt_of_lt_of_le ht.2 hH_le⟩)).differentiableWithinAt
      have hg_deriv0 : ∀ t ∈ Set.Ioo 0 H, deriv g_diff t = 0 := by
        intro t ht
        have hx_d := (hx_diff t ht).hasDerivAt
        have hm_d := hasDerivAt_meniscusCurve (W := W) hρ hg hσ hθ0 hθ1 rfl
          (by linarith [hH, hH_le, ht.1]) (lt_of_lt_of_le ht.2 hH_le)
        have hgd : HasDerivAt g_diff (deriv x t - meniscusDeriv ρ g σ θ t) t := hx_d.sub hm_d
        rw [hgd.deriv, hdx_eq t ht, sub_self]
      intro t₁ ht₁ t₂ ht₂
      exact (isOpen_Ioo : IsOpen (Set.Ioo 0 H)).is_const_of_deriv_eq_zero isPreconnected_Ioo
        hg_diff hg_deriv0 ht₁ ht₂
    have hg_cont : ContinuousOn g_diff (Set.Ico 0 H) :=
      hx_cont.sub (hH_full.2.1.mono (fun t (ht : t ∈ Set.Ico 0 H) ↦
        ⟨ht.1, lt_of_lt_of_le ht.2 hH_le⟩))
    have hg_lim0 : Tendsto g_diff (𝓝[>] 0) (𝓝 (g_diff 0)) :=
      (hg_cont 0 ⟨le_rfl, hH⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGT hH))
    have hev_eq : ∀ᶠ t in 𝓝[>] 0, g_diff t = g_diff z := by
      filter_upwards [Ioo_mem_nhdsGT hH] with t ht using hconst_open t ht z ⟨hz_pos, hz.2⟩
    have h0_eq : g_diff z = g_diff 0 :=
      (tendsto_nhds_unique (hg_lim0.congr' hev_eq) tendsto_const_nhds).symm
    have hg0 : g_diff 0 = 0 := by simp [g_diff, hx0]
    have hz0 : g_diff z = 0 := by linarith
    dsimp [g_diff] at hz0; linarith

/-- **Unique determination of the wetting angle from height**: fixing `H` with
`\sqrt{2\sigma/(\rho g)} \le H < \sqrt{4\sigma/(\rho g)}` uniquely determines the wetting angle
`\theta \in (0, \pi/2]`. -/
theorem unique_angle_and_curve_of_height
    {ρ g σ H : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hσ : 0 < σ)
    (hH_lo : √(2 * σ / (ρ * g)) ≤ H) (hH_hi : H < √(4 * σ / (ρ * g))) :
    ∃! θ : ℝ, θ ∈ Set.Ioc 0 (π / 2) ∧ H = √((2 * σ / (ρ * g)) * (1 + Real.cos θ)) := by
  have hH_pos : 0 < H := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hH_lo
  have hH_sq_lo : 2 * σ / (ρ * g) ≤ H ^ 2 := by
    calc 2 * σ / (ρ * g) = √(2 * σ / (ρ * g)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ H ^ 2 := by gcongr
  have hH_sq_hi : H ^ 2 < 4 * σ / (ρ * g) := by
    calc H ^ 2 < √(4 * σ / (ρ * g)) ^ 2 := by gcongr
      _ = 4 * σ / (ρ * g) := Real.sq_sqrt (by positivity)
  let c : ℝ := ρ * g / (2 * σ) * H ^ 2 - 1
  have hc0 : 0 ≤ c := by
    dsimp [c]
    have h1 : 1 ≤ ρ * g / (2 * σ) * H ^ 2 := by
      have := mul_le_mul_of_nonneg_left hH_sq_lo (show 0 ≤ ρ * g / (2 * σ) by positivity)
      calc (1 : ℝ) = ρ * g / (2 * σ) * (2 * σ / (ρ * g)) := by
            field_simp [hρ.ne', hg.ne', hσ.ne']
        _ ≤ ρ * g / (2 * σ) * H ^ 2 := this
    linarith
  have hc1 : c < 1 := by
    dsimp [c]
    have h2 : ρ * g / (2 * σ) * H ^ 2 < 2 := by
      have := mul_lt_mul_of_pos_left hH_sq_hi (show 0 < ρ * g / (2 * σ) by positivity)
      calc ρ * g / (2 * σ) * H ^ 2
          < ρ * g / (2 * σ) * (4 * σ / (ρ * g)) := this
        _ = 2 := by field_simp [hρ.ne', hg.ne', hσ.ne']; ring
    linarith
  let θ₀ : ℝ := Real.arccos c
  have hθ₀_Ioc : θ₀ ∈ Set.Ioc 0 (π / 2) := by
    have hle : θ₀ ≤ π / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos hc0
    have hpos : 0 < θ₀ := by
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos (by linarith) hc1 (le_refl 1)
    exact ⟨hpos, hle⟩
  have hcos_θ₀ : Real.cos θ₀ = c := Real.cos_arccos (by linarith) (by linarith)
  refine ⟨θ₀, ⟨hθ₀_Ioc, ?_⟩, ?_⟩
  · have hH_eq : (2 * σ / (ρ * g)) * (1 + Real.cos θ₀) = H ^ 2 := by
      rw [hcos_θ₀]; dsimp [c]; field_simp [hρ.ne', hg.ne', hσ.ne']; ring
    rw [hH_eq, Real.sqrt_sq hH_pos.le]
  · intro θ ⟨hθ_mem, hH_eq⟩
    have hcos_eq : Real.cos θ = c := by
      have hsq : H ^ 2 = (2 * σ / (ρ * g)) * (1 + Real.cos θ) := by
        have hcos_nn : 0 ≤ Real.cos θ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_mem.2⟩
        rw [hH_eq, Real.sq_sqrt (by positivity)]
      dsimp [c]; rw [hsq]; field_simp [hρ.ne', hg.ne', hσ.ne']; ring
    have hθ_Icc : θ ∈ Set.Icc 0 π := ⟨hθ_mem.1.le, le_trans hθ_mem.2 (by linarith [Real.pi_pos])⟩
    have hθ₀_Icc : θ₀ ∈ Set.Icc 0 π :=
      ⟨hθ₀_Ioc.1.le, le_trans hθ₀_Ioc.2 (by linarith [Real.pi_pos])⟩
    exact Real.injOn_cos hθ_Icc hθ₀_Icc (by rw [hcos_eq, hcos_θ₀])

/-- Non-vacuity witness: concrete positive physical parameters (`ρ = 1000`, `g = 10`, `σ = 1/10`,
`W = 1`, `θ = π / 3`) jointly satisfy every hypothesis of `meniscusCurve_solves_ode` and
`meniscusCurve_min_at_neck`. -/
theorem meniscusCurve_nonvacuity_witness :
    let ρ : ℝ := 1000
    let g : ℝ := 10
    let σ : ℝ := 1 / 10
    let W : ℝ := 1
    let θ : ℝ := π / 3
    let H := √((2 * σ / (ρ * g)) * (1 + Real.cos θ))
    let z_star := √((2 * σ / (ρ * g)) * Real.cos θ)
    0 < H ∧
      (∀ z ∈ Set.Ioo 0 H, ρ * g * z = σ * verticalCurvature (meniscusCurve ρ g σ W θ) z) ∧
      meniscusCurve ρ g σ W θ 0 = W ∧
      (∀ z ∈ Set.Ico 0 H, meniscusCurve ρ g σ W θ z_star ≤ meniscusCurve ρ g σ W θ z) ∧
      ¬ Tendsto (meniscusCurve ρ g σ W θ) (𝓝[<] H) atTop := by
  intro ρ g σ W θ H z_star
  have hρ : 0 < ρ := by norm_num
  have hg : 0 < g := by norm_num
  have hσ : 0 < σ := by norm_num
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ π / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hsol := meniscusCurve_solves_ode hρ hg hσ hθ0 hθ1 (W := W)
  have hmin := meniscusCurve_min_at_neck hρ hg hσ hθ0 hθ1 (W := W)
  have hno := no_blowup_meniscus_solution hρ hg hσ hsol.1 hsol.2.1 hsol.2.2.1 hsol.2.2.2.1
    hsol.2.2.2.2.2.1
  exact ⟨hsol.1, hsol.2.2.2.2.2.1, hsol.2.2.2.2.2.2.1, hmin, hno.2⟩

end Papers.arxiv_2407_00027
