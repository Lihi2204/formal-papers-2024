module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Score Function, Tweedie Identity, Jacobian Covariance, Third Derivatives, and Score Moments

Formalizes the smoothed score `s̃⋆(x, τ)`, Tweedie's posterior expectation identity, the spatial
Jacobian `J_t` and rescaled `J̃`, symmetry and lower spectral bound `J_t + τ⁻¹ I ⪰ 0`, trace
bounds, exact centered-third-moment third-derivative identity and operator-norm bound, and `L^k`
bounds (`lemma:x-star-x0-dist-l2norm`) in `arXiv:2410.23285v3`.

## Main declarations

* `tildeScore`, `gradLogHeatConv`, `tildeScore_eq_gradLogHeatConv`, `contDiff_tildeScore`
* `tildeScore_eq_tweedie`, `gradLogHeatConv_eq_tweedie`
* `tildeJacobian`, `tildeJ`, `tildeJ_smul_eq_fderiv`, `contDiff_tildeJacobian`
* `tildeJacobian_eq_covariance`, `isSymmetric_tildeJacobian`, `tildeJacobian_add_inv_smul_psd`,
  `trace_tildeJacobian_le`, `trace_tildeJ_le`
* `inner_fderiv_tildeJacobian_eq`, `norm_fderiv_tildeJacobian_le`
* `moment_tildeX_sub_le`, `integrable_tildeScore_pow`, `moment_tildeScore_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

section Helpers

private lemma integrable_fun_add {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν : Measure α} {f g : α → G} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun a ↦ f a + g a) ν := hf.add hg

private lemma integrable_fun_sub {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {ν : Measure α} {f g : α → G} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun a ↦ f a - g a) ν := hf.sub hg

private lemma add_cube_le_four_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [sq_nonneg (a - b), mul_nonneg (sq_nonneg (a - b)) (add_nonneg ha hb)]

private lemma integral_smul_innerSL {d : ℕ} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : Integrable (fun x₀ ↦ w x₀ • v x₀) P₀)
    (hs : Integrable (fun x₀ ↦ w x₀ • innerSL ℝ (v x₀)) P₀) :
    ∫ x₀, w x₀ • innerSL ℝ (v x₀) ∂P₀ = innerSL ℝ (∫ x₀, w x₀ • v x₀ ∂P₀) := by
  ext y; rw [ContinuousLinearMap.integral_apply hs, innerSL_apply_apply, real_inner_comm y,
    ← integral_inner (𝕜 := ℝ) hv y]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm y,
      inner_smul_right])

private lemma integral_centered_inner_sq_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {d : ℕ} (V : α → EuclideanSpace ℝ (Fin d)) (hV : Integrable V ν)
    (u v : EuclideanSpace ℝ (Fin d)) (huv : Integrable (fun a ↦ ⟪u, V a⟫ * ⟪v, V a⟫) ν) :
    ∫ a, ⟪u, V a - ∫ y, V y ∂ν⟫ * ⟪v, V a - ∫ y, V y ∂ν⟫ ∂ν =
      (∫ a, ⟪u, V a⟫ * ⟪v, V a⟫ ∂ν) - (∫ a, ⟪u, V a⟫ ∂ν) * (∫ a, ⟪v, V a⟫ ∂ν) := by
  set μ := ∫ y, V y ∂ν
  have hw (w) : ⟪w, μ⟫ = ∫ a, ⟪w, V a⟫ ∂ν := (integral_inner (𝕜 := ℝ) hV w).symm
  have h1 (c : ℝ) (w) : Integrable (fun a ↦ c * ⟪w, V a⟫) ν := (hV.const_inner w).const_mul c
  rw [show (fun a ↦ ⟪u, V a - μ⟫ * ⟪v, V a - μ⟫) = fun a ↦ (⟪u, V a⟫ * ⟪v, V a⟫ -
      ⟪u, μ⟫ * ⟪v, V a⟫) - (⟪v, μ⟫ * ⟪u, V a⟫ - ⟪u, μ⟫ * ⟪v, μ⟫) from funext fun a ↦ by
      simp only [inner_sub_right]; ring, integral_sub (integrable_fun_sub huv (h1 _ v))
      (integrable_fun_sub (h1 _ u) (integrable_const _)), integral_sub huv (h1 _ v),
    integral_sub (h1 _ u) (integrable_const _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hw]; ring

private lemma integral_centered_inner_triple_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {d : ℕ} (V : α → EuclideanSpace ℝ (Fin d)) (hV : Integrable V ν)
    (u v h : EuclideanSpace ℝ (Fin d)) (huv : Integrable (fun a ↦ ⟪u, V a⟫ * ⟪v, V a⟫) ν)
    (huh : Integrable (fun a ↦ ⟪u, V a⟫ * ⟪h, V a⟫) ν)
    (hvh : Integrable (fun a ↦ ⟪v, V a⟫ * ⟪h, V a⟫) ν)
    (huvh : Integrable (fun a ↦ ⟪u, V a⟫ * ⟪v, V a⟫ * ⟪h, V a⟫) ν) :
    ∫ a, ⟪u, V a - ∫ y, V y ∂ν⟫ * ⟪v, V a - ∫ y, V y ∂ν⟫ * ⟪h, V a - ∫ y, V y ∂ν⟫ ∂ν =
      (∫ a, ⟪u, V a⟫ * ⟪v, V a⟫ * ⟪h, V a⟫ ∂ν) -
        (∫ a, ⟪u, V a⟫ ∂ν) * (∫ a, ⟪v, V a⟫ * ⟪h, V a⟫ ∂ν) -
        (∫ a, ⟪v, V a⟫ ∂ν) * (∫ a, ⟪u, V a⟫ * ⟪h, V a⟫ ∂ν) -
        (∫ a, ⟪h, V a⟫ ∂ν) * (∫ a, ⟪u, V a⟫ * ⟪v, V a⟫ ∂ν) +
        2 * (∫ a, ⟪u, V a⟫ ∂ν) * (∫ a, ⟪v, V a⟫ ∂ν) * (∫ a, ⟪h, V a⟫ ∂ν) := by
  set μ := ∫ y, V y ∂ν
  have hw (w) : ⟪w, μ⟫ = ∫ a, ⟪w, V a⟫ ∂ν := (integral_inner (𝕜 := ℝ) hV w).symm
  have h1 (c : ℝ) (w) : Integrable (fun a ↦ c * ⟪w, V a⟫) ν := (hV.const_inner w).const_mul c
  have hexp : (fun a ↦ ⟪u, V a - μ⟫ * ⟪v, V a - μ⟫ * ⟪h, V a - μ⟫) = fun a ↦
      ((⟪u, V a⟫ * ⟪v, V a⟫ * ⟪h, V a⟫ - ⟪u, μ⟫ * (⟪v, V a⟫ * ⟪h, V a⟫)) -
        (⟪v, μ⟫ * (⟪u, V a⟫ * ⟪h, V a⟫) + ⟪h, μ⟫ * (⟪u, V a⟫ * ⟪v, V a⟫))) +
      (((⟪u, μ⟫ * ⟪v, μ⟫) * ⟪h, V a⟫ + (⟪u, μ⟫ * ⟪h, μ⟫) * ⟪v, V a⟫) +
        ((⟪v, μ⟫ * ⟪h, μ⟫) * ⟪u, V a⟫ - ⟪u, μ⟫ * ⟪v, μ⟫ * ⟪h, μ⟫)) := by
    funext a; simp only [inner_sub_right]; ring
  have ha := integrable_fun_sub huvh (hvh.const_mul ⟪u, μ⟫)
  have hb := integrable_fun_add (huh.const_mul ⟪v, μ⟫) (huv.const_mul ⟪h, μ⟫)
  rw [hexp, integral_add (integrable_fun_sub ha hb) (integrable_fun_add (integrable_fun_add
      (h1 _ h) (h1 _ v)) (integrable_fun_sub (h1 _ u) (integrable_const _))),
    integral_sub ha hb, integral_sub huvh (hvh.const_mul _),
    integral_add (huh.const_mul _) (huv.const_mul _), integral_add (integrable_fun_add (h1 _ h)
      (h1 _ v)) (integrable_fun_sub (h1 _ u) (integrable_const _)),
    integral_add (h1 _ h) (h1 _ v), integral_sub (h1 _ u) (integrable_const _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hw]; ring

private lemma integral_sub_mean_cube_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {d : ℕ} (V : α → EuclideanSpace ℝ (Fin d)) (hVm : Integrable V ν)
    (hV3 : Integrable (fun a ↦ ‖V a‖ ^ 3) ν)
    (hcent : Integrable (fun a ↦ ‖V a - ∫ y, V y ∂ν‖ ^ 3) ν) :
    ∫ a, ‖V a - ∫ y, V y ∂ν‖ ^ 3 ∂ν ≤ 8 * ∫ a, ‖V a‖ ^ 3 ∂ν := by
  have hμ_le : ‖∫ y, V y ∂ν‖ ^ 3 ≤ ∫ a, ‖V a‖ ^ 3 ∂ν :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 3).trans
      ((convexOn_pow (𝕜 := ℝ) 3).map_integral_le (continuous_pow 3).continuousOn isClosed_Ici
        (ae_of_all _ fun _ ↦ norm_nonneg _) hVm.norm hV3)
  have h4 := integral_mono hcent ((integrable_fun_add hV3 (integrable_const _)).const_mul 4)
    fun a ↦ (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 3).trans
      (add_cube_le_four_mul (norm_nonneg _) (norm_nonneg _))
  rw [integral_const_mul, integral_add hV3 (integrable_const _), integral_const,
    probReal_univ, one_smul] at h4; linarith

end Helpers

/-! ### Tweedie score, Jacobian covariance, spectral bounds, and third derivative -/

section ScoreAndJacobian

/-- Score function `s̃⋆(x, τ) = ∇_x log tildeDensity P₀ τ x`. -/
def tildeScore {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ (fun u ↦ Real.log (tildeDensity P₀ τ u)) x)

/-- Unfolding formula for `tildeScore`. -/
theorem tildeScore_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : tildeScore P₀ τ x = (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (fun u ↦ Real.log (tildeDensity P₀ τ u)) x) := by
  rw [tildeScore]

/-- Spatial gradient of `log (heatConv P₀ s y)`. -/
def gradLogHeatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (fderiv ℝ (fun u ↦ Real.log (heatConv P₀ s u)) y)

/-- Unfolding formula for `gradLogHeatConv`. -/
theorem gradLogHeatConv_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : gradLogHeatConv P₀ s y = (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ (fun u ↦ Real.log (heatConv P₀ s u)) y) := by
  rw [gradLogHeatConv]

/-- Rescaled relation between `tildeScore` and `gradLogHeatConv`. -/
theorem tildeScore_eq_gradLogHeatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    tildeScore P₀ τ x = (√(1 - τ))⁻¹ • gradLogHeatConv P₀ (heatTime τ) ((√(1 - τ))⁻¹ • x) := by
  have hc_pos : 0 < (1 - τ) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _
  have hlog : (fun u ↦ Real.log (tildeDensity P₀ τ u)) = fun u ↦ Real.log ((1 - τ) ^ (-(d : ℝ) / 2))
      + Real.log (heatConv P₀ (heatTime τ) ((√(1 - τ))⁻¹ • u)) := funext fun u ↦ by
    rw [tildeDensity_def, Real.log_mul hc_pos.ne' (heatConv_pos P₀ (heatTime_pos hτ) _).ne']
  have hdiff : DifferentiableAt ℝ (fun y ↦ Real.log (heatConv P₀ (heatTime τ) y))
      ((√(1 - τ))⁻¹ • x) := ((Real.contDiffAt_log (n := 1).2 (heatConv_pos P₀
    (heatTime_pos hτ) _).ne').differentiableAt (by simp)).comp _ ((contDiff_heatConv P₀
      (heatTime_pos hτ)).differentiable (by simp) _)
  have hcomp := (hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (√(1 - τ))⁻¹)).const_add
    (Real.log ((1 - τ) ^ (-(d : ℝ) / 2)))
  dsimp only [Function.comp_def] at hcomp
  rw [tildeScore_def, gradLogHeatConv_def, hlog, hcomp.fderiv]; simp [ContinuousLinearMap.comp_id]

/-- `gradLogHeatConv P₀ s` is smooth (`C^∞`) for `s > 0`. -/
theorem contDiff_gradLogHeatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (gradLogHeatConv P₀ s) := by
  have hlog : ContDiff ℝ ∞ (fun u ↦ Real.log (heatConv P₀ s u)) := contDiff_iff_contDiffAt.2 fun y ↦
    (Real.contDiffAt_log.2 (heatConv_pos P₀ hs y).ne').comp y (contDiff_heatConv P₀ hs).contDiffAt
  rw [show gradLogHeatConv P₀ s = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘
    fderiv ℝ (fun u ↦ Real.log (heatConv P₀ s u)) from funext (gradLogHeatConv_def P₀ s)]
  exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff.comp
    (hlog.fderiv_right (by simp))

/-- `tildeScore P₀ τ` is smooth (`C^∞`) for `τ ∈ (0, 1)`. -/
theorem contDiff_tildeScore {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) : ContDiff ℝ ∞ (tildeScore P₀ τ) := by
  rw [show tildeScore P₀ τ = fun x ↦ (√(1 - τ))⁻¹ • gradLogHeatConv P₀ (heatTime τ)
    ((√(1 - τ))⁻¹ • x) from funext (tildeScore_eq_gradLogHeatConv P₀ hτ)]
  exact ((contDiff_gradLogHeatConv P₀ (heatTime_pos hτ)).comp (contDiff_const_smul _)).const_smul _

private lemma abs_inner_mul_le {d : ℕ} (u v z : EuclideanSpace ℝ (Fin d)) :
    |⟪u, z⟫ * ⟪v, z⟫| ≤ ‖u‖ * ‖v‖ * ‖z‖ ^ 2 := by
  rw [abs_mul, sq]; exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_inner_triple_le {d : ℕ} (u v h z : EuclideanSpace ℝ (Fin d)) :
    |⟪u, z⟫ * ⟪v, z⟫ * ⟪h, z⟫| ≤ ‖u‖ * ‖v‖ * ‖h‖ * ‖z‖ ^ 3 := by
  rw [abs_mul, abs_mul, pow_succ, sq]; exact (mul_le_mul (mul_le_mul (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)) (abs_real_inner_le_norm _ _)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma postWeight_mul_poly_le {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (k : ℕ) {C r : ℝ}
    (x x₀ : EuclideanSpace ℝ (Fin d)) (hbd : r ≤ C * ‖x - √(1 - τ) • x₀‖ ^ k) :
    postWeight τ x x₀ * r ≤ |C| * (1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k) := by
  refine (mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_right
    (le_abs_self C) (by positivity))) (postWeight_pos τ x x₀).le).trans ?_
  rw [show postWeight τ x x₀ * (|C| * ‖x - √(1 - τ) • x₀‖ ^ k) = |C| * (‖x - √(1 - τ) • x₀‖ ^ k *
    Real.exp (-‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ))) by rw [postWeight_def]; ring]
  exact mul_le_mul_of_nonneg_left (norm_pow_mul_exp_neg_sq_le hτ k _) (abs_nonneg C)

private lemma integrable_sub_mean_pow_posterior {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x μ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun x₀ ↦ ‖x - √(1 - τ) • x₀ - μ‖ ^ k) (posterior P₀ τ x) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  refine (((integrable_sub_smul_pow_posterior P₀ hτ.1 x k).add
    (integrable_const (‖μ‖ ^ k))).const_mul (2 ^ k)).mono'
    (by fun_prop : Continuous fun x₀ ↦ ‖x - √(1 - τ) • x₀ - μ‖ ^ k).aestronglyMeasurable
    (ae_of_all _ fun x₀ ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  rcases le_total ‖x - √(1 - τ) • x₀‖ ‖μ‖ with h | h <;>
    exact ((pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_sub_le (x - √(1 - τ) • x₀) μ])
      k).trans_eq (mul_pow _ _ _)).trans (mul_le_mul_of_nonneg_left (by
      first | exact le_add_of_nonneg_left (by positivity)
            | exact le_add_of_nonneg_right (by positivity)) (by positivity))

private lemma integrable_inner_mul_posterior {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (x u v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x₀ ↦ ⟪u, x - √(1 - τ) • x₀⟫ * ⟪v, x - √(1 - τ) • x₀⟫) (posterior P₀ τ x) :=
  integrable_posterior_of_poly P₀ hτ (k := 2) (C := ‖u‖ * ‖v‖) (by fun_prop) x
    fun x₀ ↦ by simpa [Real.norm_eq_abs] using abs_inner_mul_le u v (x - √(1 - τ) • x₀)

private lemma integrable_postWeight_mul_poly {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → G} (hf_cont : ∀ x, Continuous (f x))
    {k : ℕ} {C : ℝ} (hf_bd : ∀ x x₀, ‖f x x₀‖ ≤ C * ‖x - √(1 - τ) • x₀‖ ^ k)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun x₀ ↦ postWeight τ x x₀ • f x x₀) P₀ :=
  Integrable.of_bound ((continuous_postWeight_snd τ x).smul (hf_cont x)).aestronglyMeasurable
    (|C| * (1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k)) (ae_of_all _ fun x₀ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (postWeight_pos τ x x₀).le]
      exact postWeight_mul_poly_le hτ k x x₀ (hf_bd x x₀))

private lemma integrable_postWeight_V {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P₀] {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x₀ ↦ postWeight τ x x₀ • (x - √(1 - τ) • x₀)) P₀ :=
  integrable_postWeight_mul_poly P₀ hτ (f := fun u x₀ ↦ u - √(1 - τ) • x₀)
    (fun _ ↦ by fun_prop) (k := 1) (C := 1) (fun _ _ ↦ by simp) x

private lemma integrable_postWeight_innerSL {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P₀] {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x₀ ↦ postWeight τ x x₀ • innerSL ℝ (x - √(1 - τ) • x₀)) P₀ :=
  integrable_postWeight_mul_poly P₀ hτ (f := fun u x₀ ↦ innerSL ℝ (u - √(1 - τ) • x₀))
    (fun _ ↦ by fun_prop) (k := 1) (C := 1)
    (fun _ _ ↦ by rw [innerSL_apply_norm, one_mul, pow_one]) x

private lemma hasFDerivAt_postWeight {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x x₀ : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (fun u ↦ postWeight τ u x₀)
      ((-(τ⁻¹) * postWeight τ x x₀) • innerSL ℝ (x - √(1 - τ) • x₀)) x := by
  have h1 := ((hasFDerivAt_id x).sub_const (√(1 - τ) • x₀)).norm_sq
  rw [ContinuousLinearMap.comp_id] at h1
  have h2 : HasFDerivAt (fun u ↦ -‖u - √(1 - τ) • x₀‖ ^ 2 / (2 * τ))
      (-(τ⁻¹) • innerSL ℝ (x - √(1 - τ) • x₀)) x := by
    rw [show (fun u ↦ -‖u - √(1 - τ) • x₀‖ ^ 2 / (2 * τ)) =
      fun u ↦ -(2 * τ)⁻¹ * ‖u - √(1 - τ) • x₀‖ ^ 2 from funext fun u ↦ by ring]
    exact (h1.const_mul (-(2 * τ)⁻¹)).congr_fderiv (by
      ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, id_eq]
      field_simp [hτ.ne'])
  rw [show (fun u ↦ postWeight τ u x₀) = fun u ↦ Real.exp (-‖u - √(1 - τ) • x₀‖ ^ 2 / (2 * τ))
    from funext fun u ↦ postWeight_def τ u x₀]
  exact h2.exp.congr_fderiv (by rw [← postWeight_def, smul_smul, mul_comm (postWeight τ x x₀)])

private lemma hasFDerivAt_integral_postWeight {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u ↦ ∫ x₀, postWeight τ u x₀ ∂P₀)
      (∫ x₀, (-(τ⁻¹) * postWeight τ x x₀) • innerSL ℝ (x - √(1 - τ) • x₀) ∂P₀) x :=
  hasFDerivAt_integral_bounded (F := fun u x₀ ↦ postWeight τ u x₀)
    (F' := fun u x₀ ↦ (-(τ⁻¹) * postWeight τ u x₀) • innerSL ℝ (u - √(1 - τ) • x₀))
    (continuous_postWeight_snd τ)
    (fun u ↦ (continuous_const.mul (continuous_postWeight_snd τ u)).smul (by fun_prop))
    (hasFDerivAt_postWeight hτ) (C := τ⁻¹ * (1 + (Nat.factorial 1 : ℝ) * (2 * τ) ^ 1))
    (fun u x₀ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hτ),
        abs_of_pos (postWeight_pos τ u x₀), innerSL_apply_norm, mul_assoc, postWeight_def]
      exact mul_le_mul_of_nonneg_left
        (by simpa [mul_comm] using norm_pow_mul_exp_neg_sq_le hτ 1 (u - √(1 - τ) • x₀))
        (inv_nonneg.mpr hτ.le)) (integrable_postWeight P₀ hτ) x

/-- **Tweedie's formula** (`def-score-cont`):
`s̃⋆(x, τ) = -τ⁻¹ E[x - √(1 - τ) X₀ | X̃_τ = x]`. -/
theorem tildeScore_eq_tweedie {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    tildeScore P₀ τ x = -(τ⁻¹) • ∫ x₀, (x - √(1 - τ) • x₀) ∂(posterior P₀ τ x) := by
  have hτ0 : 0 < τ := hτ.1
  set Z : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∫ x₀, postWeight τ u x₀ ∂P₀
  have hZpos (u) : 0 < Z u := integral_postWeight_pos P₀ hτ0 u
  have hf : HasFDerivAt (fun u ↦ Real.log (tildeDensity P₀ τ u))
      ((Z x)⁻¹ • ∫ x₀, (-(τ⁻¹) * postWeight τ x x₀) • innerSL ℝ (x - √(1 - τ) • x₀) ∂P₀) x := by
    rw [show (fun u ↦ Real.log (tildeDensity P₀ τ u)) = fun u ↦
      Real.log ((2 * π * τ) ^ (-(d : ℝ) / 2)) + Real.log (Z u) from funext fun u ↦ by
        rw [tildeDensity_eq_integral_gaussian P₀ hτ u]; simp_rw [← postWeight_def]
        exact Real.log_mul (by positivity) (hZpos u).ne']
    exact ((hasFDerivAt_integral_postWeight P₀ hτ0 x).log (hZpos x).ne').const_add _
  rw [tildeScore_def, hf.fderiv]; simp_rw [← smul_smul, integral_smul]
  rw [integral_smul_innerSL (integrable_postWeight_V P₀ hτ0 x)
    (integrable_postWeight_innerSL P₀ hτ0 x), map_smul, map_smul,
    InnerProductSpace.toDual_symm_innerSL, integral_posterior_eq P₀ hτ0 x]
  dsimp only [Z]; rw [smul_smul, mul_comm (Z x)⁻¹, ← smul_smul]

/-- Tweedie formula in heat-kernel coordinates `(s, y)` for `s > 0`. -/
theorem gradLogHeatConv_eq_tweedie {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) :
    gradLogHeatConv P₀ s y = -(2 * s)⁻¹ • ∫ x₀, (y - x₀) ∂(heatPosterior P₀ s y) := by
  set τ : ℝ := 2 * s / (1 + 2 * s)
  have hτ : τ ∈ Set.Ioo 0 1 :=
    ⟨div_pos (by positivity) (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
  have h1τ : 1 - τ = (1 + 2 * s)⁻¹ := by simp only [τ]; field_simp; ring
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr (sub_pos.mpr hτ.2)
  have hheat : heatTime τ = s := by rw [heatTime_def, h1τ]; simp only [τ]; field_simp
  set x : EuclideanSpace ℝ (Fin d) := √(1 - τ) • y
  have hyx : (√(1 - τ))⁻¹ • x = y := by simp [x, smul_smul, hs1τ.ne']
  have h1 := tildeScore_eq_gradLogHeatConv P₀ hτ x; rw [hyx, hheat] at h1
  have h2 := tildeScore_eq_tweedie P₀ hτ x
  have hpost := posterior_eq_heatPosterior P₀ hτ x; rw [hyx, hheat] at hpost; rw [hpost] at h2
  rw [show gradLogHeatConv P₀ s y = √(1 - τ) • tildeScore P₀ τ x from by
      rw [h1, smul_smul, mul_inv_cancel₀ hs1τ.ne', one_smul], h2, smul_smul,
    show (fun x₀ ↦ x - √(1 - τ) • x₀) = fun x₀ ↦ √(1 - τ) • (y - x₀) from
      funext fun x₀ ↦ by simp [x, smul_sub], integral_smul, smul_smul]
  congr 1; rw [mul_assoc, mul_comm (-τ⁻¹) (√(1 - τ)), ← mul_assoc,
    Real.mul_self_sqrt (sub_pos.mpr hτ.2).le, h1τ]; simp only [τ]; field_simp [hs.ne']

/-- Spatial Jacobian `J_t(x) = ∂/∂x s̃⋆(x, τ)` of `tildeScore P₀ τ`. -/
def tildeJacobian {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (tildeScore P₀ τ) x

/-- Unfolding formula for `tildeJacobian`. -/
theorem tildeJacobian_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : tildeJacobian P₀ τ x = fderiv ℝ (tildeScore P₀ τ) x := by
  rw [tildeJacobian]

/-- Rescaled Jacobian `J̃(z, τ) = (1 - τ)⁻¹ J_t(z)` (`eq:J-defn`). -/
def tildeJ {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (1 - τ)⁻¹ • tildeJacobian P₀ τ z

/-- Unfolding formula for `tildeJ`. -/
theorem tildeJ_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : tildeJ P₀ τ z = (1 - τ)⁻¹ • tildeJacobian P₀ τ z := by
  rw [tildeJ]

/-- Derivative formula matching `eq:J-defn`:
`J̃(√(1 - τ) x, τ) = ∂/∂x ((1 - τ)^(-3/2) s̃⋆(√(1 - τ) x, τ))`. -/
theorem tildeJ_smul_eq_fderiv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    tildeJ P₀ τ (√(1 - τ) • x) =
      fderiv ℝ (fun u ↦ (1 - τ) ^ (-(3 : ℝ) / 2) • tildeScore P₀ τ (√(1 - τ) • u)) x := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hcomp := (((contDiff_tildeScore P₀ hτ).differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (√(1 - τ)))).const_smul ((1 - τ) ^ (-(3 : ℝ) / 2))
  change HasFDerivAt (fun u ↦ (1 - τ) ^ (-(3 : ℝ) / 2) • tildeScore P₀ τ (√(1 - τ) • u))
    _ x at hcomp
  rw [hcomp.fderiv, tildeJ_def, tildeJacobian_def]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, Pi.smul_apply, id_eq,
    smul_smul, Real.sqrt_eq_rpow, ← Real.rpow_add h1τ]
  rw [show -(3 : ℝ) / 2 + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- `tildeJacobian P₀ τ` is smooth (`C^∞`) for `τ ∈ (0, 1)`. -/
theorem contDiff_tildeJacobian {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ContDiff ℝ ∞ (tildeJacobian P₀ τ) := by
  rw [show tildeJacobian P₀ τ = fderiv ℝ (tildeScore P₀ τ) from funext (tildeJacobian_def P₀ τ)]
  exact (contDiff_tildeScore P₀ hτ).fderiv_right (by simp)

private lemma hasFDerivAt_posterior_expectation {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : 0 < τ)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    (hφ_cont : ∀ x, Continuous (φ x)) (hφ'_cont : ∀ x, Continuous (φ' x))
    (hφ_diff : ∀ x x₀, HasFDerivAt (fun u ↦ φ u x₀) (φ' x x₀) x)
    {k₁ k₂ : ℕ} {C₁ C₂ : ℝ} (hbd₁ : ∀ x x₀, |φ x x₀| ≤ C₁ * ‖x - √(1 - τ) • x₀‖ ^ k₁)
    (hbd₂ : ∀ x x₀, ‖φ' x x₀‖ ≤ C₂ * ‖x - √(1 - τ) • x₀‖ ^ k₂) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u ↦ ∫ x₀, φ u x₀ ∂(posterior P₀ τ u))
      ((∫ x₀, φ' x x₀ ∂(posterior P₀ τ x)) - τ⁻¹ • ((∫ x₀, φ x x₀ •
        innerSL ℝ (x - √(1 - τ) • x₀) ∂(posterior P₀ τ x)) -
        (∫ x₀, φ x x₀ ∂(posterior P₀ τ x)) •
          innerSL ℝ (∫ x₀, (x - √(1 - τ) • x₀) ∂(posterior P₀ τ x)))) x := by
  set Z : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ ∫ x₀, postWeight τ u x₀ ∂P₀
  have hZpos (u) : 0 < Z u := integral_postWeight_pos P₀ hτ u
  have hbd_wφ (u x₀) : ‖(τ⁻¹ * φ u x₀) • innerSL ℝ (u - √(1 - τ) • x₀)‖ ≤
      (τ⁻¹ * |C₁|) * ‖u - √(1 - τ) • x₀‖ ^ (k₁ + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hτ), innerSL_apply_norm,
      pow_succ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hbd₁ u x₀).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))) (inv_pos.mpr hτ).le)
      (norm_nonneg _)).trans_eq (by ring)
  have hN_diff : HasFDerivAt (fun u ↦ ∫ x₀, postWeight τ u x₀ * φ u x₀ ∂P₀)
      (∫ x₀, (postWeight τ x x₀ • φ' x x₀ -
        (τ⁻¹ * postWeight τ x x₀ * φ x x₀) • innerSL ℝ (x - √(1 - τ) • x₀)) ∂P₀) x :=
    hasFDerivAt_integral_bounded (F := fun u x₀ ↦ postWeight τ u x₀ * φ u x₀)
      (F' := fun u x₀ ↦ postWeight τ u x₀ • φ' u x₀ -
        (τ⁻¹ * postWeight τ u x₀ * φ u x₀) • innerSL ℝ (u - √(1 - τ) • x₀))
      (fun u ↦ (continuous_postWeight_snd τ u).mul (hφ_cont u))
      (fun u ↦ ((continuous_postWeight_snd τ u).smul (hφ'_cont u)).sub
        (((continuous_const.mul (continuous_postWeight_snd τ u)).mul (hφ_cont u)).smul
          (by fun_prop)))
      (fun u x₀ ↦ by
        have hp := (hasFDerivAt_postWeight hτ u x₀).smul (hφ_diff u x₀)
        simp_rw [smul_eq_mul] at hp; exact hp.congr_fderiv (by ext h; simp [sub_eq_add_neg]; ring))
      (C := |C₂| * (1 + (Nat.factorial k₂ : ℝ) * (2 * τ) ^ k₂) +
        abs (τ⁻¹ * |C₁|) * (1 + (Nat.factorial (k₁ + 1) : ℝ) * (2 * τ) ^ (k₁ + 1)))
      (fun u x₀ ↦ (norm_sub_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_of_nonneg (postWeight_pos τ u x₀).le]
            exact postWeight_mul_poly_le hτ k₂ u x₀ (hbd₂ u x₀))
        (by rw [mul_assoc, mul_left_comm τ⁻¹, ← smul_smul, norm_smul,
              Real.norm_of_nonneg (postWeight_pos τ u x₀).le]
            exact postWeight_mul_poly_le hτ (k₁ + 1) u x₀ (hbd_wφ u x₀))))
      (integrable_postWeight_mul_poly P₀ hτ hφ_cont fun y x₀ ↦ by simpa using hbd₁ y x₀) x
  have hprod := ((hasDerivAt_inv (hZpos x).ne').comp_hasFDerivAt x
    (hasFDerivAt_integral_postWeight P₀ hτ x)).smul hN_diff
  simp_rw [smul_eq_mul] at hprod
  rw [show (fun u ↦ ∫ x₀, φ u x₀ ∂(posterior P₀ τ u)) = fun u ↦
    (Z u)⁻¹ * ∫ x₀, postWeight τ u x₀ * φ u x₀ ∂P₀ from funext fun u ↦ by
    simpa [smul_eq_mul] using integral_posterior_eq P₀ hτ u (φ u)]
  refine hprod.congr_fderiv ?_
  have hint_wφ_in : Integrable (fun x₀ ↦ (τ⁻¹ * postWeight τ x x₀ * φ x x₀) •
      innerSL ℝ (x - √(1 - τ) • x₀)) P₀ := by
    simpa [smul_smul, mul_assoc, mul_left_comm (postWeight τ x _)] using
      integrable_postWeight_mul_poly P₀ hτ (fun u ↦ (continuous_const.mul (hφ_cont u)).smul
        (by fun_prop)) (k := k₁ + 1) (C := τ⁻¹ * |C₁|) hbd_wφ x
  rw [integral_sub (integrable_postWeight_mul_poly P₀ hτ hφ'_cont hbd₂ x) hint_wφ_in]
  simp_rw [← smul_smul, integral_smul, integral_posterior_eq P₀ hτ x]
  rw [map_smul, ← integral_smul_innerSL (integrable_postWeight_V P₀ hτ x)
    (integrable_postWeight_innerSL P₀ hτ x)]
  ext h; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, smul_eq_mul]; dsimp only [Z]; field_simp [(hZpos x).ne']; ring

private lemma hasFDerivAt_post_inner {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (u x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ ∫ x₀, ⟪u, y - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ y))
      (innerSL ℝ u - τ⁻¹ • ((∫ x₀, ⟪u, x - √(1 - τ) • x₀⟫ • innerSL ℝ (x - √(1 - τ) • x₀)
        ∂(posterior P₀ τ x)) - (∫ x₀, ⟪u, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x)) •
          innerSL ℝ (∫ x₀, (x - √(1 - τ) • x₀) ∂(posterior P₀ τ x)))) x := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  simpa [integral_const, probReal_univ, one_smul] using
    hasFDerivAt_posterior_expectation P₀ hτ.1 (φ := fun y x₀ ↦ ⟪u, y - √(1 - τ) • x₀⟫)
      (φ' := fun _ _ ↦ innerSL ℝ u) (fun _ ↦ by fun_prop) (fun _ ↦ continuous_const)
      (fun y _ ↦ (innerSL ℝ u).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const _))
      (k₁ := 1) (C₁ := ‖u‖) (fun _ _ ↦ by simpa using abs_real_inner_le_norm u _)
      (k₂ := 0) (C₂ := ‖u‖) (fun _ _ ↦ by simp [innerSL_apply_norm]) x

private lemma eval_smul_innerSL_integral {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : 0 < τ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) {k : ℕ} {C : ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hbd : ∀ x₀, |ψ x₀| ≤ C * ‖x - √(1 - τ) • x₀‖ ^ k) (w : EuclideanSpace ℝ (Fin d)) :
    (∫ x₀, ψ x₀ • innerSL ℝ (x - √(1 - τ) • x₀) ∂(posterior P₀ τ x)) w =
      ∫ x₀, ψ x₀ * ⟪w, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x) := by
  rw [ContinuousLinearMap.integral_apply (integrable_posterior_of_poly P₀ hτ
    (f := fun x₀ ↦ ψ x₀ • innerSL ℝ (x - √(1 - τ) • x₀)) (by fun_prop) (k := k + 1) (C := C) x
    fun x₀ ↦ by rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, pow_succ, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hbd x₀) (norm_nonneg _))]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm w])

private lemma eval_inner_smul_innerSL_integral {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (x u w : EuclideanSpace ℝ (Fin d)) :
    (∫ x₀, ⟪u, x - √(1 - τ) • x₀⟫ • innerSL ℝ (x - √(1 - τ) • x₀) ∂(posterior P₀ τ x)) w =
      ∫ x₀, ⟪u, x - √(1 - τ) • x₀⟫ * ⟪w, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x) :=
  eval_smul_innerSL_integral P₀ hτ (ψ := fun x₀ ↦ ⟪u, x - √(1 - τ) • x₀⟫)
    (by fun_prop) (k := 1) (C := ‖u‖) x (fun _ ↦ by simpa using abs_real_inner_le_norm u _) w

private lemma covariance_inner_eq {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x u v : EuclideanSpace ℝ (Fin d)) :
    ∫ x₀, ⟪u, (x - √(1 - τ) • x₀) - ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)⟫ *
        ⟪v, (x - √(1 - τ) • x₀) - ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)⟫
        ∂(posterior P₀ τ x) =
      (∫ x₀, ⟪u, x - √(1 - τ) • x₀⟫ * ⟪v, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x)) -
        (∫ x₀, ⟪u, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x)) *
          (∫ x₀, ⟪v, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x)) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  exact integral_centered_inner_sq_eq (posterior P₀ τ x) (fun x₀ ↦ x - √(1 - τ) • x₀)
    (integrable_V_posterior P₀ hτ.1 x) u v (integrable_inner_mul_posterior P₀ hτ.1 x u v)

/-- Exact covariance identity (`eq:Jacob-expression`, `eq:J-expression`):
`⟪u, J_t(x) v⟫ = -τ⁻¹ ⟪u, v⟫ + τ⁻² E[(u · (V - μ))(v · (V - μ)) | X̃_τ = x]`. -/
theorem tildeJacobian_eq_covariance {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, tildeJacobian P₀ τ x v⟫ = -τ⁻¹ * ⟪u, v⟫ + τ⁻¹ ^ 2 *
      ∫ x₀, ⟪u, (x - √(1 - τ) • x₀) - ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)⟫ *
        ⟪v, (x - √(1 - τ) • x₀) - ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)⟫
        ∂(posterior P₀ τ x) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  have hderiv_eq : fderiv ℝ (fun y ↦ ⟪u, tildeScore P₀ τ y⟫) x =
      (innerSL ℝ u).comp (tildeJacobian P₀ τ x) := ((innerSL ℝ u).hasFDerivAt.comp x
    ((contDiff_tildeScore P₀ hτ).differentiable (by simp) _).hasFDerivAt).fderiv
  rw [show (fun y ↦ ⟪u, tildeScore P₀ τ y⟫) = fun y ↦ -(τ⁻¹) * ∫ x₀, ⟪u, y - √(1 - τ) • x₀⟫
      ∂(posterior P₀ τ y) from funext fun y ↦ by rw [tildeScore_eq_tweedie P₀ hτ y,
      inner_smul_right, integral_inner (𝕜 := ℝ) (integrable_V_posterior P₀ hτ.1 y) u],
    ((hasFDerivAt_post_inner P₀ hτ u x).const_mul (-(τ⁻¹))).fderiv] at hderiv_eq
  have heval := DFunLike.congr_fun hderiv_eq v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, sub_apply,
    smul_eq_mul, eval_inner_smul_innerSL_integral P₀ hτ.1 x u v] at heval
  rw [real_inner_comm v (∫ x₀, x - √(1 - τ) • x₀ ∂(posterior P₀ τ x)),
    ← integral_inner (𝕜 := ℝ) (integrable_V_posterior P₀ hτ.1 x) v] at heval
  rw [← heval, covariance_inner_eq P₀ hτ x u v]; ring

/-- Symmetry of `tildeJacobian P₀ τ x`: `⟪u, J_t(x) v⟫ = ⟪J_t(x) u, v⟫`. -/
theorem isSymmetric_tildeJacobian {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, tildeJacobian P₀ τ x v⟫ = ⟪tildeJacobian P₀ τ x u, v⟫ := by
  rw [tildeJacobian_eq_covariance P₀ hτ x u v]
  conv_rhs => rw [real_inner_comm, tildeJacobian_eq_covariance P₀ hτ x v u, real_inner_comm u v]
  congr 2; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Lower spectral bound: `J_t(x) + τ⁻¹ I ⪰ 0`. -/
theorem tildeJacobian_add_inv_smul_psd {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, (tildeJacobian P₀ τ x +
      τ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) v⟫ := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
    inner_smul_right, tildeJacobian_eq_covariance P₀ hτ x v v]
  linarith [mul_nonneg (sq_nonneg τ⁻¹) (integral_nonneg (μ := posterior P₀ τ x) fun x₀ ↦
    mul_self_nonneg ⟪v, (x - √(1 - τ) • x₀) -
      ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)⟫)]

/-- Trace upper bound (`eq:trace-J-ub-derivation`):
`tr(J_t(x)) ≤ -d / τ + τ⁻² E[‖x - √(1 - τ) X₀‖² | X̃_τ = x]`. -/
theorem trace_tildeJacobian_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJacobian P₀ τ x) ≤
      -(d : ℝ) / τ + τ⁻¹ ^ 2 * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ x) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  set μ : EuclideanSpace ℝ (Fin d) := ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)
  have hint_V := integrable_V_posterior P₀ hτ.1 x
  have hint_bi (i : Fin d) : Integrable (fun x₀ ↦ ⟪b i, x - √(1 - τ) • x₀ - μ⟫ *
      ⟪b i, x - √(1 - τ) • x₀ - μ⟫) (posterior P₀ τ x) :=
    (integrable_sub_mean_pow_posterior P₀ hτ x μ 2).mono' (by fun_prop : Continuous fun x₀ ↦
      ⟪b i, x - √(1 - τ) • x₀ - μ⟫ * ⟪b i, x - √(1 - τ) • x₀ - μ⟫).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        simpa [Real.norm_eq_abs, b.orthonormal.1 i] using abs_inner_mul_le (b i) (b i) _)
  rw [LinearMap.trace_eq_sum_inner _ b]; simp only [ContinuousLinearMap.coe_coe]
  simp_rw [tildeJacobian_eq_covariance P₀ hτ x (b _) (b _), show ∀ i, ⟪b i, b i⟫ = 1 from fun i ↦
    by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow], mul_one, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change (d : ℝ) * -τ⁻¹ + τ⁻¹ ^ 2 * ∑ i : Fin d, ∫ x₀,
      ⟪b i, x - √(1 - τ) • x₀ - μ⟫ * ⟪b i, x - √(1 - τ) • x₀ - μ⟫ ∂(posterior P₀ τ x) ≤ _
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_bi i]
  simp_rw [show ∀ x₀, ∑ i : Fin d, ⟪b i, x - √(1 - τ) • x₀ - μ⟫ * ⟪b i, x - √(1 - τ) • x₀ - μ⟫ =
      ‖(x - √(1 - τ) • x₀) - μ‖ ^ 2 from fun x₀ ↦ by
    simpa [← sq, Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right _]
  have hvar : ∫ x₀, ‖(x - √(1 - τ) • x₀) - μ‖ ^ 2 ∂(posterior P₀ τ x) ≤
      ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ x) := by
    have hμ : ∫ x₀, ⟪x - √(1 - τ) • x₀, μ⟫ ∂(posterior P₀ τ x) = ‖μ‖ ^ 2 := by
      simp_rw [real_inner_comm μ]; rw [integral_inner (𝕜 := ℝ) hint_V, real_inner_self_eq_norm_sq]
    rw [show (fun x₀ ↦ ‖(x - √(1 - τ) • x₀) - μ‖ ^ 2) = fun x₀ ↦ ‖x - √(1 - τ) • x₀‖ ^ 2 -
        (2 * ⟪x - √(1 - τ) • x₀, μ⟫ - ‖μ‖ ^ 2) from funext fun x₀ ↦ by rw [norm_sub_sq_real]; ring,
      integral_sub (integrable_sub_smul_pow_posterior P₀ hτ.1 x 2)
        (integrable_fun_sub ((hint_V.inner_const μ).const_mul 2) (integrable_const _)),
      integral_sub ((hint_V.inner_const μ).const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, hμ]
    linarith [sq_nonneg ‖μ‖]
  rw [show (d : ℝ) * -τ⁻¹ = -(d : ℝ) / τ by ring]; gcongr

/-- Trace upper bound for the rescaled Jacobian `tildeJ P₀ τ x` (`eq:trace-J-ub-derivation`). -/
theorem trace_tildeJ_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJ P₀ τ x) ≤ -(d : ℝ) / (τ * (1 - τ)) +
      (τ ^ 2 * (1 - τ))⁻¹ * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ x) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rw [tildeJ_def, show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((1 - τ)⁻¹ • tildeJacobian P₀ τ x : _ →ₗ[ℝ] _) = (1 - τ)⁻¹ *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (tildeJacobian P₀ τ x) from map_smul _ _ _]
  exact (mul_le_mul_of_nonneg_left (trace_tildeJacobian_le P₀ hτ x)
    (inv_nonneg.mpr h1τ.le)).trans_eq (by field_simp [hτ.1.ne', h1τ.ne'])

private lemma hasFDerivAt_post_inner_mul {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (u v x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ ∫ x₀, ⟪u, y - √(1 - τ) • x₀⟫ * ⟪v, y - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ y))
      ((∫ x₀, ⟪v, x - √(1 - τ) • x₀⟫ • innerSL ℝ u + ⟪u, x - √(1 - τ) • x₀⟫ • innerSL ℝ v
          ∂(posterior P₀ τ x)) -
        τ⁻¹ • ((∫ x₀, (⟪u, x - √(1 - τ) • x₀⟫ * ⟪v, x - √(1 - τ) • x₀⟫) •
            innerSL ℝ (x - √(1 - τ) • x₀) ∂(posterior P₀ τ x)) -
          (∫ x₀, ⟪u, x - √(1 - τ) • x₀⟫ * ⟪v, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x)) •
            innerSL ℝ (∫ x₀, (x - √(1 - τ) • x₀) ∂(posterior P₀ τ x)))) x :=
  hasFDerivAt_posterior_expectation P₀ hτ.1
    (φ := fun y x₀ ↦ ⟪u, y - √(1 - τ) • x₀⟫ * ⟪v, y - √(1 - τ) • x₀⟫)
    (φ' := fun y x₀ ↦ ⟪v, y - √(1 - τ) • x₀⟫ • innerSL ℝ u +
      ⟪u, y - √(1 - τ) • x₀⟫ • innerSL ℝ v) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    (fun y _ ↦ (((innerSL ℝ u).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const _)).mul
      ((innerSL ℝ v).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const _))).congr_fderiv
      (by rw [add_comm]; rfl)) (k₁ := 2) (C₁ := ‖u‖ * ‖v‖) (fun _ _ ↦ abs_inner_mul_le u v _)
    (k₂ := 1) (C₂ := 2 * (‖u‖ * ‖v‖)) (fun y x₀ ↦ (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, innerSL_apply_norm,
        innerSL_apply_norm, pow_one]
      linarith [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v (y - √(1 - τ) • x₀))
        (norm_nonneg u), mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u (y - √(1 - τ) • x₀))
        (norm_nonneg v)])) x

/-- Third-derivative identity: `⟪u, (D J_t(x) h) v⟫` is `-τ⁻³` times the posterior centered
third moment of `⟪u, ·⟫ ⟪v, ·⟫ ⟪h, ·⟫`. -/
theorem inner_fderiv_tildeJacobian_eq {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x h u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, fderiv ℝ (tildeJacobian P₀ τ) x h v⟫ = -(τ⁻¹ ^ 3) *
      ∫ x₀, ⟪u, (x - √(1 - τ) • x₀) - ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)⟫ *
        ⟪v, (x - √(1 - τ) • x₀) - ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)⟫ *
        ⟪h, (x - √(1 - τ) • x₀) - ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)⟫
        ∂(posterior P₀ τ x) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  let L : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v)
  have hRHS := ((hasFDerivAt_post_inner_mul P₀ hτ u v x).sub
    ((hasFDerivAt_post_inner P₀ hτ u x).mul (hasFDerivAt_post_inner P₀ hτ v x))).const_mul
    (τ⁻¹ ^ 2) |>.const_add (-τ⁻¹ * ⟪u, v⟫)
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hRHS
  have hderiv : fderiv ℝ (fun y ↦ ⟪u, tildeJacobian P₀ τ y v⟫) x =
      L.comp (fderiv ℝ (tildeJacobian P₀ τ) x) := (L.hasFDerivAt.comp x
    ((contDiff_tildeJacobian P₀ hτ).differentiable (by simp) _).hasFDerivAt).fderiv
  rw [show (fun y ↦ ⟪u, tildeJacobian P₀ τ y v⟫) = fun y ↦ -τ⁻¹ * ⟪u, v⟫ + τ⁻¹ ^ 2 *
      ((∫ x₀, ⟪u, y - √(1 - τ) • x₀⟫ * ⟪v, y - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ y)) -
        (∫ x₀, ⟪u, y - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ y)) *
        (∫ x₀, ⟪v, y - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ y))) from funext fun y ↦ by
      rw [tildeJacobian_eq_covariance P₀ hτ y u v, covariance_inner_eq P₀ hτ y u v],
    hRHS.fderiv] at hderiv
  have heval := DFunLike.congr_fun hderiv h; have hint_V := integrable_V_posterior P₀ hτ.1 x
  have hlin_sum : (∫ x₀, ⟪v, x - √(1 - τ) • x₀⟫ • innerSL ℝ u +
        ⟪u, x - √(1 - τ) • x₀⟫ • innerSL ℝ v ∂(posterior P₀ τ x)) h =
      (∫ x₀, ⟪v, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x)) * ⟪u, h⟫ +
        (∫ x₀, ⟪u, x - √(1 - τ) • x₀⟫ ∂(posterior P₀ τ x)) * ⟪v, h⟫ := by
    rw [integral_add ((hint_V.const_inner v).smul_const _) ((hint_V.const_inner u).smul_const _),
      add_apply, ContinuousLinearMap.integral_apply ((hint_V.const_inner v).smul_const _),
      ContinuousLinearMap.integral_apply ((hint_V.const_inner u).smul_const _)]
    simp_rw [smul_apply, smul_eq_mul, innerSL_apply_apply, integral_mul_const]
  have happ3 := eval_smul_innerSL_integral P₀ hτ.1
    (ψ := fun x₀ ↦ ⟪u, x - √(1 - τ) • x₀⟫ * ⟪v, x - √(1 - τ) • x₀⟫)
    (by fun_prop) (k := 2) (C := ‖u‖ * ‖v‖) x (fun _ ↦ abs_inner_mul_le u v _) h
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, smul_apply, sub_apply, add_apply, smul_eq_mul, hlin_sum, happ3,
    eval_inner_smul_innerSL_integral P₀ hτ.1 x u h,
    eval_inner_smul_innerSL_integral P₀ hτ.1 x v h] at heval
  simp_rw [real_inner_comm h (∫ x₀, x - √(1 - τ) • x₀ ∂(posterior P₀ τ x)),
    ← integral_inner (𝕜 := ℝ) hint_V h] at heval
  rw [← heval, integral_centered_inner_triple_eq (posterior P₀ τ x) (fun x₀ ↦ x - √(1 - τ) • x₀)
    hint_V u v h (integrable_inner_mul_posterior P₀ hτ.1 x u v)
    (integrable_inner_mul_posterior P₀ hτ.1 x u h) (integrable_inner_mul_posterior P₀ hτ.1 x v h)
    (integrable_posterior_of_poly P₀ hτ.1 (k := 3) (C := ‖u‖ * ‖v‖ * ‖h‖) (by fun_prop) x fun _ ↦
      by simpa [Real.norm_eq_abs] using abs_inner_triple_le u v h _)]; ring

/-- Third-derivative operator norm bound:
`‖D J_t(x) h‖ ≤ 8 τ⁻³ ‖h‖ E[‖x - √(1 - τ) X₀‖³ | X̃_τ = x]`. -/
theorem norm_fderiv_tildeJacobian_le {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x h : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (tildeJacobian P₀ τ) x h‖ ≤
      8 * τ⁻¹ ^ 3 * ‖h‖ * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ 3 ∂(posterior P₀ τ x) := by
  have hτ0 : 0 < τ := hτ.1
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  set μ : EuclideanSpace ℝ (Fin d) := ∫ y₀, (x - √(1 - τ) • y₀) ∂(posterior P₀ τ x)
  have hint_cent := integrable_sub_mean_pow_posterior P₀ hτ x μ 3
  have hcent_le := integral_sub_mean_cube_le (posterior P₀ τ x) (fun x₀ ↦ x - √(1 - τ) • x₀)
    (integrable_V_posterior P₀ hτ0 x) (integrable_sub_smul_pow_posterior P₀ hτ0 x 3) hint_cent
  have hint_nn : 0 ≤ ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ 3 ∂(posterior P₀ τ x) :=
    integral_nonneg fun _ ↦ by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hint_nn) fun v ↦ ?_
  set T := fderiv ℝ (tildeJacobian P₀ τ) x h
  have hinner (u : EuclideanSpace ℝ (Fin d)) : |⟪u, T v⟫| ≤ τ⁻¹ ^ 3 * ‖u‖ * ‖v‖ * ‖h‖ *
      ∫ x₀, ‖(x - √(1 - τ) • x₀) - μ‖ ^ 3 ∂(posterior P₀ τ x) := by
    rw [inner_fderiv_tildeJacobian_eq P₀ hτ x h u v, abs_mul, abs_neg,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hτ0.le) 3)]
    refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (hint_cent.const_mul (‖u‖ * ‖v‖ * ‖h‖)) (ae_of_all _ fun _ ↦
          abs_inner_triple_le u v h _))) (by positivity)).trans_eq
      (by rw [integral_const_mul]; ring)
  by_cases hTv : ‖T v‖ = 0
  · rw [hTv]; exact mul_nonneg (mul_nonneg (by positivity) hint_nn) (norm_nonneg v)
  · have hsq : ‖T v‖ * ‖T v‖ ≤ (τ⁻¹ ^ 3 * ‖v‖ * ‖h‖ *
        ∫ x₀, ‖(x - √(1 - τ) • x₀) - μ‖ ^ 3 ∂(posterior P₀ τ x)) * ‖T v‖ := by
      rw [← abs_of_nonneg (mul_self_nonneg ‖T v‖), ← sq, ← real_inner_self_eq_norm_sq]
      linarith [hinner (T v)]
    exact (le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTv))).trans
      ((mul_le_mul_of_nonneg_left hcent_le (by positivity)).trans_eq (by ring))

end ScoreAndJacobian

/-! ### Score and residual `L^k` moment bounds (`lemma:x-star-x0-dist-l2norm`) -/

section ScoreMoments

private lemma integrable_prod_sub_smul_pow {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] (τ : ℝ) (k : ℕ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖(√(1 - τ) • p.1 + √τ • p.2) - √(1 - τ) • p.1‖ ^ k)
      (P₀.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    ‖(√(1 - τ) • p.1 + √τ • p.2) - √(1 - τ) • p.1‖ ^ k) = fun p ↦ (√τ ^ k) * ‖p.2‖ ^ k from
    funext fun p ↦ by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]]
  exact ((integrable_norm_pow_stdGaussian d k).comp_snd P₀).const_mul _

private lemma norm_tildeScore_pow_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖tildeScore P₀ τ x‖ ^ k ≤ τ⁻¹ ^ k * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) := by
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  have h1 : ‖tildeScore P₀ τ x‖ ≤ τ⁻¹ * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ∂(posterior P₀ τ x) := by
    rw [tildeScore_eq_tweedie P₀ hτ x, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hτ.1)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hτ.1.le)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 k).trans ((mul_pow _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((convexOn_pow (𝕜 := ℝ) k).map_integral_le
      (continuous_pow k).continuousOn isClosed_Ici (ae_of_all _ fun _ ↦ norm_nonneg _)
      (by simpa using integrable_sub_smul_pow_posterior P₀ hτ.1 x 1)
      (integrable_sub_smul_pow_posterior P₀ hτ.1 x k)) (pow_nonneg (inv_nonneg.mpr hτ.1.le) k)))

/-- `L^k` moment bound for `‖X̃_τ - √(1 - τ) X₀‖` (`eq:x-star-x0-dist-l2norm`). -/
theorem moment_tildeX_sub_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, (∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x)) ∂(tildeLaw P₀ τ) ≤
      (2 * k : ℝ) ^ ((k : ℝ) / 2) * (d : ℝ) ^ ((k : ℝ) / 2) * τ ^ ((k : ℝ) / 2) := by
  rw [(integral_tildeLaw_posterior P₀ hτ (g := fun q ↦ ‖q.2 - √(1 - τ) • q.1‖ ^ k)
    (by fun_prop) (integrable_prod_sub_smul_pow P₀ τ k)).2.2]
  simp_rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.1.le,
    show (1 / 2 : ℝ) * k = (k : ℝ) / 2 by ring]
  exact (mul_le_mul_of_nonneg_left (moment_norm_stdGaussian_le d hk)
    (Real.rpow_nonneg hτ.1.le ((k : ℝ) / 2))).trans_eq (by ring)

/-- Integrability of `‖tildeScore P₀ τ x‖ ^ k` under `tildeLaw P₀ τ`. -/
theorem integrable_tildeScore_pow {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (k : ℕ) :
    Integrable (fun x ↦ ‖tildeScore P₀ τ x‖ ^ k) (tildeLaw P₀ τ) :=
  (((integral_tildeLaw_posterior P₀ hτ (g := fun q ↦ ‖q.2 - √(1 - τ) • q.1‖ ^ k)
    (by fun_prop) (integrable_prod_sub_smul_pow P₀ τ k)).2.1).const_mul (τ⁻¹ ^ k)).mono'
    ((contDiff_tildeScore P₀ hτ).continuous.norm.pow k).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact norm_tildeScore_pow_le P₀ hτ k _)

/-- `L^k` moment bound for `‖s̃⋆(X̃_τ, τ)‖` (`eq:s-star-l2norm-ub`). -/
theorem moment_tildeScore_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, ‖tildeScore P₀ τ x‖ ^ k ∂(tildeLaw P₀ τ) ≤
      (2 * k : ℝ) ^ ((k : ℝ) / 2) * ((d : ℝ) / τ) ^ ((k : ℝ) / 2) := by
  have hint_post := (integral_tildeLaw_posterior P₀ hτ
    (g := fun q ↦ ‖q.2 - √(1 - τ) • q.1‖ ^ k) (by fun_prop)
    (integrable_prod_sub_smul_pow P₀ τ k)).2.1
  refine ((integral_mono (integrable_tildeScore_pow P₀ hτ k) (hint_post.const_mul _)
    (norm_tildeScore_pow_le P₀ hτ k)).trans_eq (integral_const_mul _ _)).trans
    ((mul_le_mul_of_nonneg_left (moment_tildeX_sub_le P₀ hτ hk)
      (pow_nonneg (inv_nonneg.mpr hτ.1.le) k)).trans_eq ?_)
  rw [Real.div_rpow (Nat.cast_nonneg d) hτ.1.le, div_eq_mul_inv,
    show (τ⁻¹ : ℝ) ^ k = (τ ^ ((k : ℝ) / 2))⁻¹ * (τ ^ ((k : ℝ) / 2))⁻¹ from by
      rw [← Real.rpow_natCast, Real.inv_rpow hτ.1.le, ← mul_inv, ← Real.rpow_add hτ.1,
        show (k : ℝ) / 2 + (k : ℝ) / 2 = (k : ℝ) by ring]]
  field_simp [(Real.rpow_pos_of_pos hτ.1 _).ne']

end ScoreMoments

end

end Papers.arxiv_2410_23285
