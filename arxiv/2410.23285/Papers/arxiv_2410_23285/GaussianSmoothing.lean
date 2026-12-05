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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_23285.Schedule
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Smoothing, Heat-Kernel Density, Bayes Posterior, and Gaussian Moments

Analytic foundation for the Gaussian-smoothed diffusion marginals
`X̃_τ = √(1 - τ) X₀ + √τ Z` (`Z ~ N(0, I_d)`, `τ ∈ (0, 1)`) in `arXiv:2410.23285v3`,
without moment or regularity assumptions on `P₀`.

## Main declarations

* `heatTime`, `heatConv`, `tildeDensity`, `tildeDensity_eq_integral_gaussian`, `tildeDensity_pos`,
  `contDiff_tildeDensity`, `tildeLaw_eq_withDensity`
* `postWeight`, `posterior`, `heatPosterior`, `posterior_eq_heatPosterior`,
  `isProbabilityMeasure_posterior`, `integral_posterior_eq`,
  `lintegral_tildeLaw_posterior`, `integral_tildeLaw_posterior`
* `integrable_sub_smul_pow_posterior`, `integrable_V_posterior`,
  `integrable_norm_pow_stdGaussian`, `moment_norm_stdGaussian_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology Convolution
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

section Helpers

/-- Elementary Gaussian exponential-times-polynomial bound. -/
theorem norm_pow_mul_exp_neg_sq_le {E : Type*} [NormedAddCommGroup E] {τ : ℝ} (hτ : 0 < τ)
    (k : ℕ) (z : E) :
    ‖z‖ ^ k * Real.exp (-‖z‖ ^ 2 / (2 * τ)) ≤ 1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k := by
  set u : ℝ := ‖z‖ ^ 2 / (2 * τ)
  have hexp_u : u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp u := by
    have h := Real.pow_div_factorial_le_exp u (by positivity) k
    rwa [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos), mul_comm] at h
  have hexp_mul : Real.exp (-u) * u ^ k ≤ (Nat.factorial k : ℝ) := by
    rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos u), mul_comm (Real.exp u)]
  have heven : ‖z‖ ^ (2 * k) * Real.exp (-u) ≤ (Nat.factorial k : ℝ) * (2 * τ) ^ k := by
    rw [show ‖z‖ ^ (2 * k) = u ^ k * (2 * τ) ^ k by simp only [u, div_pow, pow_mul]; field_simp,
      mul_comm _ (Real.exp (-u)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hexp_mul (by positivity)
  have hpow : ‖z‖ ^ k ≤ 1 + ‖z‖ ^ (2 * k) := by
    rcases le_total ‖z‖ 1 with hz | hz
    · exact (pow_le_one₀ (norm_nonneg z) hz).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hz (by omega)).trans (le_add_of_nonneg_left zero_le_one)
  have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [neg_div]
  linarith [mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-u)).le]

/-- Differentiation under the integral sign with a uniform derivative bound over a finite
measure. -/
theorem hasFDerivAt_integral_bounded {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P₀]
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → G}
    {F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] G}
    (hF_cont : ∀ x, Continuous (F x)) (hF'_cont : ∀ x, Continuous (F' x))
    (hF_diff : ∀ x x₀, HasFDerivAt (fun u ↦ F u x₀) (F' x x₀) x) {C : ℝ}
    (hC : ∀ x x₀, ‖F' x x₀‖ ≤ C) (hF_int : ∀ x, Integrable (F x) P₀)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ ∫ y, F x y ∂P₀) (∫ y, F' x₀ y ∂P₀) x₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun x ↦ (hF_cont x).aestronglyMeasurable) (hF_int x₀)
    (hF'_cont x₀).aestronglyMeasurable (ae_of_all _ fun y x _ ↦ hC x y) (integrable_const C)
    (ae_of_all _ fun y x _ ↦ hF_diff x y)

private lemma multivariateGaussianPDFReal_smul_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (m x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal m (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (2 * π * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / (2 * τ)) := by
  have hinv : (τ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = τ⁻¹ • 1 := Matrix.inv_eq_left_inv
    (by simp [smul_smul, mul_inv_cancel₀ hτ.ne'])
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hinv,
    show (τ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (x - m) = τ⁻¹ • (x - m) by simp,
    inner_smul_right, real_inner_self_eq_norm_sq, ← Real.rpow_natCast τ d, ← Real.rpow_mul hτ.le,
    show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring, ← Real.mul_rpow (by positivity) hτ.le]
  congr 2; ring

end Helpers

/-! ### Heat-kernel smoothing, smoothed law, and Gaussian density -/

section HeatKernelSmoothing

/-- Heat-kernel time parameter `s(τ) = τ / (2 * (1 - τ))` corresponding to noise level `τ`. -/
def heatTime (τ : ℝ) : ℝ := τ / (2 * (1 - τ))

/-- Unfolding formula for `heatTime`. -/
theorem heatTime_def (τ : ℝ) : heatTime τ = τ / (2 * (1 - τ)) := by rw [heatTime]

/-- `heatTime τ` is positive for `τ ∈ (0, 1)`. -/
theorem heatTime_pos {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) : 0 < heatTime τ := by
  rw [heatTime_def]; exact div_pos hτ.1 (by linarith [hτ.2])

/-- Time derivative of `heatTime` away from `τ = 1`. -/
theorem hasDerivAt_heatTime {τ : ℝ} (hτ : τ ≠ 1) : HasDerivAt heatTime (2 * (1 - τ) ^ 2)⁻¹ τ := by
  have h1 : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ.symm
  rw [show heatTime = fun t : ℝ ↦ t / (2 * (1 - t)) from funext heatTime_def]
  exact (((hasDerivAt_id τ).div (((hasDerivAt_id τ).const_sub 1).const_mul 2)
    (mul_ne_zero two_ne_zero h1)).congr_deriv (by simp only [id_eq]; field_simp [h1]; ring))

/-- Heat-kernel convolution `(K_s ⋆ P₀)(y) = ∫ K_s(y - x₀) dP₀(x₀)`. -/
def heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ x₀, TauCeti.heatKernel s (y - x₀) ∂P₀

/-- Unfolding formula for `heatConv`. -/
theorem heatConv_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : heatConv P₀ s y = ∫ x₀, TauCeti.heatKernel s (y - x₀) ∂P₀ := by
  rw [heatConv]

/-- Lebesgue density of `tildeLaw P₀ τ`, expressed via `heatConv`. -/
def tildeDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - τ) ^ (-(d : ℝ) / 2) * heatConv P₀ (heatTime τ) ((√(1 - τ))⁻¹ • x)

/-- Unfolding formula for `tildeDensity`. -/
theorem tildeDensity_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : tildeDensity P₀ τ x =
      (1 - τ) ^ (-(d : ℝ) / 2) * heatConv P₀ (heatTime τ) ((√(1 - τ))⁻¹ • x) := by
  rw [tildeDensity]

private lemma heatKernel_rescaled_exp {d : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    -‖(√(1 - τ))⁻¹ • x - x₀‖ ^ 2 / (4 * heatTime τ) = -‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2; have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  rw [show (√(1 - τ))⁻¹ • x - x₀ = (√(1 - τ))⁻¹ • (x - √(1 - τ) • x₀) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul],
    norm_smul, norm_inv, Real.norm_of_nonneg hs1τ.le, mul_pow, inv_pow,
    Real.sq_sqrt h1τ.le, heatTime_def]; field_simp [h1τ.ne', hτ.1.ne']; ring

/-- Direct Gaussian-integral formula for `tildeDensity` at noise level `τ ∈ (0, 1)`. -/
theorem tildeDensity_eq_integral_gaussian {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    tildeDensity P₀ τ x =
      (2 * π * τ) ^ (-(d : ℝ) / 2) * ∫ x₀, Real.exp (-‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ)) ∂P₀ := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2; have hτ0 : 0 < τ := hτ.1
  rw [tildeDensity_def, heatConv_def]
  simp_rw [TauCeti.heatKernel_apply, heatKernel_rescaled_exp hτ, integral_const_mul, ← mul_assoc]
  congr 1; rw [finrank_euclideanSpace_fin, heatTime_def,
    show 4 * π * (τ / (2 * (1 - τ))) = (2 * π * τ) / (1 - τ) by field_simp; ring,
    Real.div_rpow (by positivity) h1τ.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos h1τ _).ne']

private lemma integrable_heatKernel_sub {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P₀] {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x₀ ↦ TauCeti.heatKernel s (y - x₀)) P₀ :=
  Integrable.of_bound ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable
    ((4 * π * s) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2))
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le]; exact TauCeti.heatKernel_le hs _)

/-- `heatConv P₀ s y` is strictly positive for `s > 0` when `P₀` is a probability measure. -/
theorem heatConv_pos {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) : 0 < heatConv P₀ s y := by
  rw [heatConv_def, integral_pos_iff_support_of_nonneg
    (fun _ ↦ (TauCeti.heatKernel_pos hs _).le) (integrable_heatKernel_sub P₀ hs y)]
  simp [show Function.support (fun x₀ ↦ TauCeti.heatKernel s (y - x₀)) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun _ ↦ (TauCeti.heatKernel_pos hs _).ne']

/-- `tildeDensity P₀ τ x` is strictly positive for `τ ∈ (0, 1)`. -/
theorem tildeDensity_pos {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    0 < tildeDensity P₀ τ x :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _) (heatConv_pos P₀ (heatTime_pos hτ) _)

/-- Semigroup property for `heatConv`: `heatConv P₀ s = K_{s - s₀/2} ⋆ heatConv P₀ (s₀/2)`. -/
theorem heatConv_eq_heatKernel_conv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : s₀ / 2 < s) :
    heatConv P₀ s = TauCeti.heatKernel (s - s₀ / 2) ⋆ heatConv P₀ (s₀ / 2) := by
  have ht₁ : 0 < s - s₀ / 2 := sub_pos.mpr hs; have ht₂ : 0 < s₀ / 2 := half_pos hs₀
  funext y; rw [convolution_def]
  simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, heatConv_def]
  set C₂ : ℝ := (4 * π * (s₀ / 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2)
  have hint : Integrable (Function.uncurry fun z x₀ ↦ TauCeti.heatKernel (s - s₀ / 2) z *
      TauCeti.heatKernel (s₀ / 2) (y - z - x₀)) (volume.prod P₀) :=
    Integrable.mono' (((TauCeti.integrable_heatKernel ht₁).const_mul C₂).comp_fst P₀)
      ((((TauCeti.contDiff_heatKernel (k := 0) (s - s₀ / 2)).continuous.comp continuous_fst).mul
        ((TauCeti.contDiff_heatKernel (k := 0) (s₀ / 2)).continuous.comp
          ((continuous_const.sub continuous_fst).sub continuous_snd))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Function.uncurry_apply_pair, norm_mul,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos ht₁ _).le,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos ht₂ _).le, mul_comm C₂]
        exact mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le ht₂ _)
          (TauCeti.heatKernel_pos ht₁ _).le)
  simp_rw [← integral_const_mul]; rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  have hsemi := congrFun (TauCeti.heatKernel_convolution_heatKernel
    (E := EuclideanSpace ℝ (Fin d)) ht₁ ht₂) (y - x₀)
  rw [sub_add_cancel] at hsemi; dsimp only; rw [← hsemi, convolution_def]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub, add_comm z x₀])

private lemma heatConv_half_bdd {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : 0 < r) :
    Continuous (heatConv P₀ r) ∧ ∀ y, ‖heatConv P₀ r y‖ ≤ (4 * π * r) ^ (-(d : ℝ) / 2) := by
  have hle (y x₀ : EuclideanSpace ℝ (Fin d)) :
      TauCeti.heatKernel r (y - x₀) ≤ (4 * π * r) ^ (-(d : ℝ) / 2) := by
    simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hr (y - x₀)
  refine ⟨continuous_of_dominated (fun y ↦ (integrable_heatKernel_sub P₀ hr y).aestronglyMeasurable)
    (fun y ↦ ae_of_all _ fun x₀ ↦ by
      rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hr _).le]; exact hle y x₀)
    (integrable_const _) (ae_of_all _ fun _ ↦ (TauCeti.contDiff_heatKernel
      (k := 0) r).continuous.comp (continuous_id.sub continuous_const)), fun y ↦ ?_⟩
  rw [heatConv_def, Real.norm_of_nonneg (integral_nonneg fun _ ↦ (TauCeti.heatKernel_pos hr _).le)]
  exact (integral_mono (integrable_heatKernel_sub P₀ hr y) (integrable_const _) (hle y)).trans_eq
    (by simp)

/-- `heatConv P₀ s` is smooth (`C^∞`) for `s > 0`. -/
theorem contDiff_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (heatConv P₀ s) := by
  have hb := heatConv_half_bdd P₀ (half_pos hs)
  rw [heatConv_eq_heatKernel_conv P₀ hs (half_lt_self hs), show s - s / 2 = s / 2 by ring]
  exact TauCeti.contDiff_heatKernel_convolution (half_pos hs) (ae_of_all _ hb.2)

/-- `tildeDensity P₀ τ` is smooth (`C^∞`) for `τ ∈ (0, 1)`. -/
theorem contDiff_tildeDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ContDiff ℝ ∞ (tildeDensity P₀ τ) := by
  rw [show tildeDensity P₀ τ = fun x ↦ (1 - τ) ^ (-(d : ℝ) / 2) *
    heatConv P₀ (heatTime τ) ((√(1 - τ))⁻¹ • x) from funext (tildeDensity_def P₀ τ)]
  exact contDiff_const.mul ((contDiff_heatConv P₀ (heatTime_pos hτ)).comp (contDiff_const_smul _))

/-- Laplacian identity for `heatConv`: `Δ (heatConv P₀ s) = Δ K_{s/2} ⋆ heatConv P₀ (s/2)`. -/
theorem laplacian_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (heatConv P₀ s) y = (Laplacian.laplacian
      (TauCeti.heatKernel (s / 2) : EuclideanSpace ℝ (Fin d) → ℝ) ⋆ heatConv P₀ (s / 2)) y := by
  have hb := heatConv_half_bdd P₀ (half_pos hs)
  rw [heatConv_eq_heatKernel_conv P₀ hs (half_lt_self hs), show s - s / 2 = s / 2 by ring]
  exact TauCeti.laplacian_heatKernel_convolution (half_pos hs) hb.1.aestronglyMeasurable
    (ae_of_all _ hb.2) y

/-- `heatConv` solves the heat equation `∂_s heatConv P₀ s y = Δ (heatConv P₀ s) y` for `s > 0`. -/
theorem hasDerivAt_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ heatConv P₀ r y) (Laplacian.laplacian (heatConv P₀ s) y) s := by
  have hb := heatConv_half_bdd P₀ (half_pos hs)
  have hd : HasDerivAt (fun r ↦ (TauCeti.heatKernel r ⋆ heatConv P₀ (s / 2)) y)
      (Laplacian.laplacian (TauCeti.heatKernel (s / 2) ⋆ heatConv P₀ (s / 2)) y) (s - s / 2) := by
    rw [show s - s / 2 = s / 2 by ring]
    exact TauCeti.hasDerivAt_heatKernel_convolution (half_pos hs) (ae_of_all _ hb.2) y
  have hsplit := heatConv_eq_heatKernel_conv P₀ hs (half_lt_self hs)
  rw [show s - s / 2 = s / 2 by ring] at hsplit
  simpa [Function.comp_def, ← hsplit] using (hd.comp s ((hasDerivAt_id s).sub_const
    (s / 2))).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds (half_lt_self hs))
      fun r hr ↦ congrFun (heatConv_eq_heatKernel_conv P₀ hs hr) y)

private lemma norm_iteratedFDeriv_heatKernel_sub_le {d : ℕ} (k : ℕ) {C t : ℝ} (ht : 0 < t)
    (hC : ∀ r, 0 < r → ∀ w : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (TauCeti.heatKernel r) w‖ ≤
        C * r ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + k : ℝ) / 2) *
          Real.exp (-‖w‖ ^ 2 / (8 * r))) (w : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (TauCeti.heatKernel t) w‖ ≤
      |C| * t ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + k : ℝ) / 2) :=
  (hC t ht w).trans ((mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))) (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _))

/-- Iterated spatial Fréchet derivatives commute with integration in `heatConv`. -/
theorem iteratedFDeriv_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) (m : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (heatConv P₀ s) y =
      ∫ x₀, iteratedFDeriv ℝ m (TauCeti.heatKernel s) (y - x₀) ∂P₀ := by
  induction m generalizing y with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
    rw [show heatConv P₀ s = fun y ↦ ∫ x₀, TauCeti.heatKernel s (y - x₀) ∂P₀ from
      funext (heatConv_def P₀ s)]
    simpa [e, iteratedFDeriv_zero_eq_comp] using (e.toLinearIsometry.integral_comp_comm
      (fun x₀ ↦ TauCeti.heatKernel s (y - x₀)) (μ := P₀)).symm
  | succ m ih =>
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp
      (E := EuclideanSpace ℝ (Fin d)) (m + 1)
    obtain ⟨Cm, hCm⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp
      (E := EuclideanSpace ℝ (Fin d)) m
    have hD_cont (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
        Continuous fun x₀ ↦ iteratedFDeriv ℝ k (TauCeti.heatKernel s) (z - x₀) :=
      ((TauCeti.contDiff_heatKernel (k := ω) s).continuous_iteratedFDeriv le_top).comp
        (continuous_const.sub continuous_id)
    let cur := continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) ℝ
    have hF_int := hasFDerivAt_integral_bounded (P₀ := P₀) (hD_cont m)
      (F' := fun z x₀ ↦ cur (iteratedFDeriv ℝ (m + 1) (TauCeti.heatKernel s) (z - x₀)))
      (fun z ↦ cur.continuous.comp (hD_cont (m + 1) z))
      (fun z x₀ ↦ (((TauCeti.contDiff_heatKernel (k := ω) s).differentiable_iteratedFDeriv
        (m := m) (by simp) (z - x₀)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const x₀)).congr_fderiv
        (by simp [cur, iteratedFDeriv_succ_eq_comp_left]))
      (C := |C| * s ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + (m + 1 : ℕ) : ℝ) / 2))
      (fun _ _ ↦ by rw [cur.norm_map]; exact norm_iteratedFDeriv_heatKernel_sub_le (m + 1) hs hC _)
      (fun z ↦ Integrable.of_bound (hD_cont m z).aestronglyMeasurable
        (|Cm| * s ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + m : ℝ) / 2))
        (ae_of_all _ fun x₀ ↦ norm_iteratedFDeriv_heatKernel_sub_le m hs hCm (z - x₀))) y
    have hcomm := LinearIsometry.integral_comp_comm
      (E := EuclideanSpace ℝ (Fin d) [×m + 1]→L[ℝ] ℝ)
      (F := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) [×m]→L[ℝ] ℝ)
      (𝕜 := ℝ) (μ := P₀) cur.toLinearIsometry
      (fun x₀ ↦ iteratedFDeriv ℝ (m + 1) (TauCeti.heatKernel s) (y - x₀))
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hcomm
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext ih, hF_int.fderiv, hcomm,
      cur.symm_apply_apply]

/-- Joint continuity of `(s, y) ↦ iteratedFDeriv ℝ m (heatConv P₀ s) y` on `(0, ∞) × E`. -/
theorem continuousOn_iteratedFDeriv_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] (m : ℕ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ m (heatConv P₀ p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro ⟨s₀, y₀⟩ ⟨hs₀, _⟩; have hs₀ : 0 < s₀ := hs₀
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp
    (E := EuclideanSpace ℝ (Fin d)) m
  have ha : 0 < s₀ / 2 := half_pos hs₀
  have hmem : Prod.fst ⁻¹' Set.Ioi (0 : ℝ) ∈ 𝓝 (s₀, y₀) :=
    ((isOpen_Ioi (a := (0 : ℝ))).preimage continuous_fst).mem_nhds hs₀
  have hmem2 : Prod.fst ⁻¹' Set.Ioi (s₀ / 2) ∈ 𝓝 (s₀, y₀) :=
    ((isOpen_Ioi (a := s₀ / 2)).preimage continuous_fst).mem_nhds (half_lt_self hs₀)
  set B : ℝ := |C| * (s₀ / 2) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + m : ℝ) / 2)
  have hcont : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ x₀, iteratedFDeriv ℝ m (TauCeti.heatKernel p.1) (p.2 - x₀) ∂P₀) (s₀, y₀) := by
    refine continuousAt_of_dominated (bound := fun _ ↦ B) ?_ ?_ (integrable_const B)
      (ae_of_all _ fun x₀ ↦ ContinuousAt.congr
        ((continuousAt_fst.rpow_const (Or.inl hs₀.ne')).smul
          (((TauCeti.contDiff_heatKernel (k := ω) 1).continuous_iteratedFDeriv le_top).continuousAt
            |>.comp ((continuousAt_fst.rpow_const (Or.inl hs₀.ne')).smul
              (continuousAt_snd.sub continuousAt_const))))
        (Filter.eventually_of_mem hmem fun p hp ↦
          (TauCeti.iteratedFDeriv_heatKernel_eq_rpow_smul (Set.mem_Ioi.mp hp).le m
            (p.2 - x₀)).symm))
    · filter_upwards [hmem] with p _
      exact (((TauCeti.contDiff_heatKernel (k := ω) p.1).continuous_iteratedFDeriv le_top).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards [hmem2] with p hp
      exact ae_of_all _ fun x₀ ↦ (norm_iteratedFDeriv_heatKernel_sub_le m (ha.trans hp) hC _).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ha hp.le
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)))
          (abs_nonneg _))
  exact (hcont.congr (Filter.eventually_of_mem hmem fun p hp ↦
    (iteratedFDeriv_heatConv P₀ hp m p.2).symm)).continuousWithinAt

/-- Joint continuity of `(s, y) ↦ heatConv P₀ s y` on `(0, ∞) × E`. -/
theorem continuousOn_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      heatConv P₀ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  let e := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  simpa [e, Function.comp_def, iteratedFDeriv_zero_apply] using
    e.continuous.comp_continuousOn (continuousOn_iteratedFDeriv_heatConv P₀ 0)

/-- `heatConv P₀ s` integrates to `1` over Lebesgue measure for `s > 0`. -/
theorem integral_heatConv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) : ∫ y, heatConv P₀ s y = 1 := by
  have hm : AEStronglyMeasurable (Function.uncurry fun y x₀ ↦ TauCeti.heatKernel s (y - x₀))
      (volume.prod P₀) := ((TauCeti.contDiff_heatKernel (k := 0) s).continuous.comp
    (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hint : Integrable (Function.uncurry fun y x₀ ↦ TauCeti.heatKernel s (y - x₀))
      (volume.prod P₀) := (integrable_prod_iff' hm).mpr ⟨ae_of_all _ fun x₀ ↦ by
    simpa only [Function.uncurry_apply_pair, sub_eq_add_neg] using
      (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hs).comp_add_right (-x₀), by
    simp [Function.uncurry_apply_pair, Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le,
      integral_sub_right_eq_self (TauCeti.heatKernel s), TauCeti.integral_heatKernel hs]⟩
  simp_rw [heatConv_def]; rw [integral_integral_swap hint]
  simp [integral_sub_right_eq_self (TauCeti.heatKernel s), TauCeti.integral_heatKernel hs]

/-- `tildeDensity P₀ τ` integrates to `1` over Lebesgue measure for `τ ∈ (0, 1)`. -/
theorem integral_tildeDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) : ∫ x, tildeDensity P₀ τ x = 1 := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2; simp_rw [tildeDensity_def, integral_const_mul]
  rw [volume.integral_comp_inv_smul_of_nonneg (heatConv P₀ (heatTime τ)) (Real.sqrt_nonneg _),
    finrank_euclideanSpace_fin, integral_heatConv P₀ (heatTime_pos hτ), smul_eq_mul, mul_one,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1τ.le, ← Real.rpow_add h1τ]
  ring_nf; simp

/-- `tildeLaw P₀ τ` has Lebesgue density `tildeDensity P₀ τ` for `τ ∈ (0, 1)`. -/
theorem tildeLaw_eq_withDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    tildeLaw P₀ τ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (tildeDensity P₀ τ x)) := by
  have hτ0 : 0 < τ := hτ.1
  rw [tildeLaw_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hτ0) 0]
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    Measure.lintegral_conv (measurable_one.indicator hA), lintegral_map (by fun_prop) (by fun_prop)]
  have h_in (x₀ : EuclideanSpace ℝ (Fin d)) : ∫⁻ z, A.indicator 1 (√(1 - τ) • x₀ + z)
      ∂(volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 (τ • 1))) =
      ∫⁻ x, ENNReal.ofReal ((2 * π * τ) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ))) * A.indicator 1 x ∂volume := by
    rw [lintegral_withDensity_eq_lintegral_mul (g := fun z ↦ A.indicator 1 (√(1 - τ) • x₀ + z)) _
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      ((measurable_one.indicator hA).comp (measurable_const.add measurable_id))]
    refine (lintegral_congr fun z ↦ ?_).trans (lintegral_add_left_eq_self _ (√(1 - τ) • x₀))
    dsimp only [Pi.mul_apply]; simp only [TauCeti.Probability.multivariateGaussianPDF_def,
      multivariateGaussianPDFReal_smul_one hτ0, sub_zero, add_sub_cancel_left]
  simp_rw [h_in]
  rw [lintegral_lintegral_swap (f := fun x₀ x ↦ ENNReal.ofReal ((2 * π * τ) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ))) * A.indicator 1 x)
    (((continuous_const.mul (by fun_prop)).measurable.ennreal_ofReal.mul
      ((measurable_one.indicator hA).comp measurable_snd)).aemeasurable),
    lintegral_withDensity_eq_lintegral_mul _
      (contDiff_tildeDensity P₀ hτ).continuous.measurable.ennreal_ofReal
      (measurable_one.indicator hA)]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]; rw [lintegral_mul_const _ (by fun_prop)]; congr 1
  have hint_x₀ : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ (2 * π * τ) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ))) P₀ := Integrable.of_bound
    (Continuous.aestronglyMeasurable (by fun_prop)) ((2 * π * τ) ^ (-(d : ℝ) / 2))
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x₀ (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, ← tildeDensity_eq_integral_gaussian P₀ hτ x]

end HeatKernelSmoothing

/-! ### Bayes posterior measure and joint expectations -/

section Posterior

/-- Unnormalized Gaussian posterior weight `exp(-‖x - √(1 - τ) x₀‖² / (2τ))`. -/
def postWeight {d : ℕ} (τ : ℝ) (x x₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ))

/-- Unfolding formula for `postWeight`. -/
theorem postWeight_def {d : ℕ} (τ : ℝ) (x x₀ : EuclideanSpace ℝ (Fin d)) :
    postWeight τ x x₀ = Real.exp (-‖x - √(1 - τ) • x₀‖ ^ 2 / (2 * τ)) := by rw [postWeight]

/-- Strict positivity of `postWeight`. -/
theorem postWeight_pos {d : ℕ} (τ : ℝ) (x x₀ : EuclideanSpace ℝ (Fin d)) :
    0 < postWeight τ x x₀ := Real.exp_pos _

/-- Continuity of `postWeight τ` on the product space. -/
theorem continuous_postWeight_prod {d : ℕ} (τ : ℝ) : Continuous
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ postWeight τ p.1 p.2) := by
  simp_rw [postWeight_def]; fun_prop

/-- Continuity of `postWeight τ x` in `x₀`. -/
theorem continuous_postWeight_snd {d : ℕ} (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x₀ ↦ postWeight τ x x₀) := by simp_rw [postWeight_def]; fun_prop

/-- Pointwise bound `postWeight τ x x₀ ≤ 1` for `τ > 0`. -/
theorem postWeight_le_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (x x₀ : EuclideanSpace ℝ (Fin d)) :
    postWeight τ x x₀ ≤ 1 := Real.exp_le_one_iff.mpr
  (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

/-- Integrability of `postWeight τ x` under a finite measure. -/
theorem integrable_postWeight {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P₀] {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x₀ ↦ postWeight τ x x₀) P₀ :=
  Integrable.of_bound (continuous_postWeight_snd τ x).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦
    by rw [Real.norm_of_nonneg (postWeight_pos τ x _).le]; exact postWeight_le_one hτ x _)

/-- Strict positivity of the normalizing denominator `∫ u, postWeight τ x u ∂P₀`. -/
theorem integral_postWeight_pos {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∫ u, postWeight τ x u ∂P₀ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (postWeight_pos τ x _).le)
    (integrable_postWeight P₀ hτ x)]
  simp [show Function.support (fun u ↦ postWeight τ x u) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun _ ↦ (postWeight_pos τ x _).ne']

/-- Exact Bayes posterior `P_{X₀ | X̃_τ = x}` given `X̃_τ = x`. -/
def posterior {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  P₀.withDensity (fun x₀ ↦ ENNReal.ofReal (postWeight τ x x₀ / ∫ u, postWeight τ x u ∂P₀))

/-- Unfolding formula for `posterior`. -/
theorem posterior_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : posterior P₀ τ x = P₀.withDensity
      (fun x₀ ↦ ENNReal.ofReal (postWeight τ x x₀ / ∫ u, postWeight τ x u ∂P₀)) := by
  rw [posterior]

/-- Rescaled Bayes posterior expressed in heat-kernel coordinates `(s, y)`. -/
def heatPosterior {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  P₀.withDensity (fun x₀ ↦ ENNReal.ofReal (TauCeti.heatKernel s (y - x₀) / heatConv P₀ s y))

/-- Unfolding formula for `heatPosterior`. -/
theorem heatPosterior_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : heatPosterior P₀ s y = P₀.withDensity
      (fun x₀ ↦ ENNReal.ofReal (TauCeti.heatKernel s (y - x₀) / heatConv P₀ s y)) := by
  rw [heatPosterior]

/-- `posterior P₀ τ x` coincides with `heatPosterior P₀ (heatTime τ) ((√(1 - τ))⁻¹ • x)`. -/
theorem posterior_eq_heatPosterior {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    posterior P₀ τ x = heatPosterior P₀ (heatTime τ) ((√(1 - τ))⁻¹ • x) := by
  set c : ℝ := (4 * π * heatTime τ) ^ (-(d : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (mul_pos (by positivity) (heatTime_pos hτ)) _
  have hker (u : EuclideanSpace ℝ (Fin d)) :
      TauCeti.heatKernel (heatTime τ) ((√(1 - τ))⁻¹ • x - u) = c * postWeight τ x u := by
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, postWeight_def,
      heatKernel_rescaled_exp hτ]
  rw [posterior_def, heatPosterior_def, heatConv_def]
  congr 1; funext x₀; simp_rw [hker, integral_const_mul, mul_div_mul_left _ _ hc.ne']

/-- `posterior P₀ τ x` is a probability measure for `τ ∈ (0, 1)`. -/
theorem isProbabilityMeasure_posterior {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (posterior P₀ τ x) := by
  refine ⟨?_⟩; rw [posterior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set Z : ℝ := ∫ u, postWeight τ x u ∂P₀; have hZ : 0 < Z := integral_postWeight_pos P₀ hτ.1 x
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_postWeight P₀ hτ.1 x).div_const Z)
    (ae_of_all _ fun _ ↦ div_nonneg (postWeight_pos τ x _).le hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- `heatPosterior P₀ s y` is a probability measure for `s > 0`. -/
theorem isProbabilityMeasure_heatPosterior {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (heatPosterior P₀ s y) := by
  refine ⟨?_⟩; rw [heatPosterior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hC : 0 < heatConv P₀ s y := heatConv_pos P₀ hs y
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_heatKernel_sub P₀ hs y).div_const _)
    (ae_of_all _ fun _ ↦ div_nonneg (TauCeti.heatKernel_pos hs _).le hC.le),
    integral_div, ← heatConv_def, div_self hC.ne', ENNReal.ofReal_one]

/-- Bochner integral representation of expectations against `posterior P₀ τ x`. -/
theorem integral_posterior_eq {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → G) :
    ∫ x₀, f x₀ ∂(posterior P₀ τ x) =
      (∫ u, postWeight τ x u ∂P₀)⁻¹ • ∫ x₀, postWeight τ x x₀ • f x₀ ∂P₀ := by
  set Z : ℝ := ∫ u, postWeight τ x u ∂P₀; have hZ : 0 < Z := integral_postWeight_pos P₀ hτ x
  rw [posterior_def, TauCeti.Probability.integral_withDensity_ofReal
    ((continuous_postWeight_snd τ x).div_const Z).aemeasurable
    (ae_of_all _ fun _ ↦ div_nonneg (postWeight_pos τ x _).le hZ.le), ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [div_eq_inv_mul, mul_smul])

private lemma measurable_postDensity {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : 0 < τ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (postWeight τ p.1 p.2 / ∫ u, postWeight τ p.1 u ∂P₀)) :=
  ((continuous_postWeight_prod τ).div ((continuous_of_dominated
    (fun x ↦ (integrable_postWeight P₀ hτ x).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (postWeight_pos τ x _).le]; exact postWeight_le_one hτ x _)
    (integrable_const 1) (ae_of_all _ fun _ ↦ by simp_rw [postWeight_def]; fun_prop)).comp
    continuous_fst) fun p ↦ (integral_postWeight_pos P₀ hτ p.1).ne').measurable.ennreal_ofReal

/-- ENNReal Tonelli identity connecting the Bayes posterior on `tildeDensity` with `(X₀, Z)`. -/
theorem lintegral_tildeLaw_posterior {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∫⁻ x₀, g (x₀, x) ∂(posterior P₀ τ x))
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (tildeDensity P₀ τ x))) =
      ∫⁻ x₀, ∫⁻ z, g (x₀, √(1 - τ) • x₀ + √τ • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂P₀ := by
  have hτ0 : 0 < τ := hτ.1
  have hm_post (x) : Measurable fun x₀ ↦
      ENNReal.ofReal (postWeight τ x x₀ / ∫ u, postWeight τ x u ∂P₀) :=
    ((continuous_postWeight_snd τ x).div_const _).measurable.ennreal_ofReal
  have h_post (x) : ∫⁻ x₀, g (x₀, x) ∂(posterior P₀ τ x) =
      ∫⁻ x₀, ENNReal.ofReal (postWeight τ x x₀ / ∫ u, postWeight τ x u ∂P₀) * g (x₀, x) ∂P₀ := by
    rw [posterior_def]
    exact lintegral_withDensity_eq_lintegral_mul _ (hm_post x) (hg.comp measurable_prodMk_right)
  rw [lintegral_withDensity_eq_lintegral_mul _
    (contDiff_tildeDensity P₀ hτ).continuous.measurable.ennreal_ofReal (by
      simp_rw [h_post]; exact ((measurable_postDensity P₀ hτ0).mul
        (hg.comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right')]
  have h_lhs (x) : ENNReal.ofReal (tildeDensity P₀ τ x) * ∫⁻ x₀, g (x₀, x) ∂(posterior P₀ τ x) =
      ∫⁻ x₀, ENNReal.ofReal ((2 * π * τ) ^ (-(d : ℝ) / 2) * postWeight τ x x₀) *
        g (x₀, x) ∂P₀ := by
    rw [h_post, ← lintegral_const_mul _ (show Measurable fun x₀ ↦
      ENNReal.ofReal (postWeight τ x x₀ / ∫ u, postWeight τ x u ∂P₀) * g (x₀, x) from
      (hm_post x).mul (hg.comp measurable_prodMk_right))]
    refine lintegral_congr fun x₀ ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (tildeDensity_pos P₀ hτ x).le,
      tildeDensity_eq_integral_gaussian P₀ hτ x]; simp_rw [← postWeight_def]; congr 2
    field_simp [(integral_postWeight_pos P₀ hτ0 x).ne']
  dsimp only [Pi.mul_apply]; rw [lintegral_congr h_lhs, lintegral_lintegral_swap
    (f := fun x x₀ ↦ ENNReal.ofReal ((2 * π * τ) ^ (-(d : ℝ) / 2) * postWeight τ x x₀) * g (x₀, x))
    (((continuous_const.mul (continuous_postWeight_prod τ)).measurable.ennreal_ofReal.mul
      (hg.comp (measurable_snd.prodMk measurable_fst))).aemeasurable)]
  refine lintegral_congr fun x₀ ↦ ?_
  have hmap_eq : ∫⁻ z, g (x₀, √(1 - τ) • x₀ + √τ • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ x, g (x₀, x) ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        fun z ↦ √(1 - τ) • x₀ + √τ • z) :=
    (lintegral_map (f := fun x ↦ g (x₀, x))
      (show Measurable (fun x ↦ g (x₀, x)) from hg.comp measurable_prodMk_left)
      (by fun_prop)).symm
  rw [hmap_eq, show (stdGaussian
      (EuclideanSpace ℝ (Fin d))).map (fun z ↦ √(1 - τ) • x₀ + √τ • z) = volume.withDensity
      (TauCeti.Probability.multivariateGaussianPDF (√(1 - τ) • x₀)
        (τ • (1 : Matrix (Fin d) (Fin d) ℝ))) from by
      rw [← multivariateGaussian_zero_one, TauCeti.Probability.map_add_smul_multivariateGaussian
          0 Matrix.PosSemidef.one (√(1 - τ) • x₀) (√τ), smul_zero, add_zero,
        Real.sq_sqrt hτ0.le, TauCeti.Probability.multivariateGaussian_eq_withDensity
          (Matrix.PosDef.one.smul hτ0)],
    lintegral_withDensity_eq_lintegral_mul (g := fun x ↦ g (x₀, x)) _
      (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)
      (hg.comp measurable_prodMk_left)]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]; simp only [TauCeti.Probability.multivariateGaussianPDF_def,
    multivariateGaussianPDFReal_smul_one hτ0, ← postWeight_def]

private noncomputable def posteriorKernel {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 1) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun := posterior P₀ τ
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp_rw [show ∀ x, posterior P₀ τ x s = ∫⁻ x₀, ENNReal.ofReal
        (postWeight τ x x₀ / ∫ u, postWeight τ x u ∂P₀) * s.indicator 1 x₀ ∂P₀ from fun x ↦ by
      rw [posterior_def, withDensity_apply _ hs, ← lintegral_indicator hs]
      exact lintegral_congr fun x₀ ↦ by by_cases hx : x₀ ∈ s <;> simp [hx]]
    exact ((measurable_postDensity P₀ hτ.1).mul
      ((measurable_one.indicator hs).comp measurable_snd)).lintegral_prod_right'

private lemma compProd_posteriorKernel {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    (tildeLaw P₀ τ) ⊗ₘ (posteriorKernel P₀ τ hτ) =
      (P₀.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun p ↦ (√(1 - τ) • p.1 + √τ • p.2, p.1)) := by
  have : ProbabilityTheory.IsMarkovKernel (posteriorKernel P₀ τ hτ) :=
    ⟨fun x ↦ isProbabilityMeasure_posterior P₀ hτ x⟩
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (√(1 - τ) • p.1 + √τ • p.2, p.1)) := by fun_prop
  rw [tildeLaw_eq_withDensity P₀ hτ]; ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hm hs,
    ← lintegral_indicator_one (hs.preimage hm),
    lintegral_prod _ (measurable_one.indicator (hs.preimage hm)).aemeasurable]
  simp_rw [show ∀ x, (posteriorKernel P₀ τ hτ x) (Prod.mk x ⁻¹' s) =
      ∫⁻ x₀, s.indicator 1 (x, x₀) ∂(posterior P₀ τ x) from fun x ↦ by
    rw [← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
    exact lintegral_congr fun x₀ ↦ by by_cases h : (x, x₀) ∈ s <;> simp [h]]
  exact lintegral_tildeLaw_posterior P₀ hτ (g := fun p ↦ s.indicator 1 (p.2, p.1))
    ((measurable_one.indicator hs).comp measurable_swap)

/-- Tower property for Bochner integrals under `tildeLaw` and `posterior`. -/
theorem integral_tildeLaw_posterior {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → F} (hg_meas : StronglyMeasurable g)
    (hg_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g (p.1, √(1 - τ) • p.1 + √τ • p.2)) (P₀.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) :
    (∀ᵐ x ∂(tildeLaw P₀ τ), Integrable (fun x₀ ↦ g (x₀, x)) (posterior P₀ τ x)) ∧
    Integrable (fun x ↦ ∫ x₀, g (x₀, x) ∂(posterior P₀ τ x)) (tildeLaw P₀ τ) ∧
    ∫ x, (∫ x₀, g (x₀, x) ∂(posterior P₀ τ x)) ∂(tildeLaw P₀ τ) =
      ∫ x₀, ∫ z, g (x₀, √(1 - τ) • x₀ + √τ • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂P₀ := by
  have : ProbabilityTheory.IsMarkovKernel (posteriorKernel P₀ τ hτ) :=
    ⟨fun x ↦ isProbabilityMeasure_posterior P₀ hτ x⟩
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (√(1 - τ) • p.1 + √τ • p.2, p.1)) := by fun_prop
  have hg_comp : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g (q.2, q.1)) ((tildeLaw P₀ τ) ⊗ₘ (posteriorKernel P₀ τ hτ)) := by
    rw [compProd_posteriorKernel P₀ hτ]
    exact (integrable_map_measure (hg_meas.comp_measurable measurable_swap).aestronglyMeasurable
      hm.aemeasurable).2 hg_int
  refine ⟨hg_comp.ae_of_compProd, hg_comp.integral_compProd,
    (Measure.integral_compProd hg_comp).symm.trans ?_⟩
  rw [compProd_posteriorKernel P₀ hτ]
  exact (integral_map hm.aemeasurable
    (hg_meas.comp_measurable measurable_swap).aestronglyMeasurable).trans (integral_prod _ hg_int)

end Posterior

/-! ### Posterior polynomial integrability and standard Gaussian moments -/

section Moments

/-- Integrability of `‖x - √(1 - τ) x₀‖^k` under `posterior P₀ τ x`. -/
theorem integrable_sub_smul_pow_posterior {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Integrable (fun x₀ ↦ ‖x - √(1 - τ) • x₀‖ ^ k) (posterior P₀ τ x) := by
  set Z : ℝ := ∫ u, postWeight τ x u ∂P₀; have hZ : 0 < Z := integral_postWeight_pos P₀ hτ x
  have hm : Continuous (fun x₀ ↦ postWeight τ x x₀ / Z) :=
    (continuous_postWeight_snd τ x).div_const Z
  rw [posterior_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hm.aemeasurable
    (ae_of_all _ fun _ ↦ div_nonneg (postWeight_pos τ x _).le hZ.le)]
  refine Integrable.of_bound
    (hm.smul ((continuous_norm.comp (continuous_const.sub (continuous_const_smul _))).pow k)
      |>.aestronglyMeasurable) ((1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k) / Z)
    (ae_of_all _ fun x₀ ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (div_nonneg (postWeight_pos τ x _).le hZ.le)
    (pow_nonneg (norm_nonneg _) _)), div_mul_eq_mul_div, mul_comm (postWeight τ x x₀)]
  exact div_le_div_of_nonneg_right (by rw [postWeight_def]; exact norm_pow_mul_exp_neg_sq_le hτ k _)
    hZ.le

/-- Integrability of polynomially bounded continuous functions under `posterior P₀ τ x`. -/
theorem integrable_posterior_of_poly {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : 0 < τ) {G : Type*} [NormedAddCommGroup G]
    {f : EuclideanSpace ℝ (Fin d) → G} (hf_cont : Continuous f) {k : ℕ} {C : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (hf_bd : ∀ x₀, ‖f x₀‖ ≤ C * ‖x - √(1 - τ) • x₀‖ ^ k) :
    Integrable f (posterior P₀ τ x) :=
  ((integrable_sub_smul_pow_posterior P₀ hτ x k).const_mul C).mono' hf_cont.aestronglyMeasurable
    (ae_of_all _ hf_bd)

/-- Integrability of `x₀ ↦ x - √(1 - τ) x₀` under `posterior P₀ τ x`. -/
theorem integrable_V_posterior {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x₀ ↦ x - √(1 - τ) • x₀) (posterior P₀ τ x) :=
  integrable_posterior_of_poly P₀ hτ (by fun_prop) (k := 1) (C := 1) x (fun _ ↦ by simp)

/-- Every natural power `‖z‖ ^ k` is integrable under the standard Gaussian law. -/
theorem integrable_norm_pow_stdGaussian (d k : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hmap := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at hmap
  exact (integrable_map_measure (continuous_pow k).aestronglyMeasurable
    continuous_norm.aemeasurable).mp (hmap ▸ TauCeti.Probability.integrable_pow_chiMeasure d 1 k)

private lemma gamma_add_nat_div {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Real.Gamma (a + m) / Real.Gamma a = ∏ j ∈ Finset.range m, (a + j) := by
  induction m with
  | zero => simp [(Real.Gamma_pos_of_pos ha).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity),
      mul_div_assoc, mul_comm (a + m), ih, mul_comm]

/-- Explicit `L^k` moment bound for `‖Z‖` under `Z ~ N(0, I_d)` (`k ≥ 1`):
`E[‖Z‖^k] ≤ (2k)^{k/2} d^{k/2}`. -/
theorem moment_norm_stdGaussian_le (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k ∂(stdGaussian _) ≤
      (2 * k : ℝ) ^ ((k : ℝ) / 2) * (d : ℝ) ^ ((k : ℝ) / 2) := by
  have hm := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at hm
  rw [show ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ k ∂(stdGaussian _) =
      ∫ x, x ^ k ∂TauCeti.Probability.chiMeasure (d : ℝ) 1 from by
    rw [← hm, integral_map continuous_norm.aemeasurable (continuous_pow k).aestronglyMeasurable]]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero, TauCeti.Probability.integral_pow_chiMeasure_zero one_pos k]
    simp only [Nat.ne_of_gt hk, ↓reduceIte]; positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hprod : ∏ j ∈ Finset.range k, ((d : ℝ) / 2 + j) ≤ ((d : ℝ) * k) ^ k := by
    calc ∏ j ∈ Finset.range k, ((d : ℝ) / 2 + j)
        ≤ ∏ _ ∈ Finset.range k, ((d : ℝ) * k) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ by
            have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
            nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (Nat.cast_nonneg (α := ℝ) j)]
      _ = ((d : ℝ) * k) ^ k := by simp
  have heven : ∫ x, x ^ (2 * k) ∂TauCeti.Probability.chiMeasure (d : ℝ) 1 ≤
      (2 * k : ℝ) ^ k * (d : ℝ) ^ k := by
    rw [TauCeti.Probability.integral_pow_chiMeasure hd_pos one_pos (2 * k), one_pow, one_mul,
      show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast,
      show ((d : ℝ) + (2 * k : ℕ)) / 2 = (d : ℝ) / 2 + k by push_cast; ring, mul_div_assoc,
      gamma_add_nat_div (half_pos hd_pos) k]
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by simp only [mul_pow]; ring)
  let _ := TauCeti.Probability.isProbabilityMeasure_chiMeasure hd_pos.le one_pos
  have hvar := variance_nonneg (fun x : ℝ ↦ x ^ k) (TauCeti.Probability.chiMeasure (d : ℝ) 1)
  have h2k : Integrable (fun x : ℝ ↦ (x ^ k) ^ 2) (TauCeti.Probability.chiMeasure (d : ℝ) 1) := by
    simpa [← pow_mul, mul_comm k 2] using TauCeti.Probability.integrable_pow_chiMeasure d 1 (2 * k)
  have hsq_eq : ∫ x, ((fun x : ℝ ↦ x ^ k) ^ 2) x ∂TauCeti.Probability.chiMeasure (d : ℝ) 1 =
      ∫ x, x ^ (2 * k) ∂TauCeti.Probability.chiMeasure (d : ℝ) 1 :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Pi.pow_apply]; rw [← pow_mul, mul_comm])
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2 h2k), hsq_eq] at hvar
  refine ((le_abs_self _).trans (Real.sqrt_sq_eq_abs _).symm.le).trans ((Real.sqrt_le_sqrt
    (by linarith : (∫ x, x ^ k ∂TauCeti.Probability.chiMeasure (d : ℝ) 1) ^ 2 ≤
      (2 * k : ℝ) ^ k * (d : ℝ) ^ k)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (2 * k : ℝ), ← Real.rpow_natCast (d : ℝ),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]; simp [div_eq_mul_inv]

end Moments

end

end Papers.arxiv_2410_23285
