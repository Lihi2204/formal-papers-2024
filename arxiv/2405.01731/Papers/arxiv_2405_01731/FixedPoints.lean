/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Reifenstein, Timothee Leleu, Yoshihisa
   Yamamoto, "Dynamic Anisotropic Smoothing for Noisy Derivative-Free Optimization",
   arXiv:2405.01731 (v1), https://arxiv.org/abs/2405.01731. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmetricAdjoint
public import PaperLib.Optimization.FirstOrder.GaussianSmoothing
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2405_01731.SmoothingDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient

/-!
# DAS Fixed Points, Hessian Identity, and Small-Window Limits (`arXiv:2405.01731`)

Formalization of the general analytical fixed-point theory from Section 2.3 and Appendices A.3
and A.5 (`eq: fixed_points`, `sec: DAS_growth`, `eq: convex_dhdx`) of *Dynamic Anisotropic
Smoothing for Noisy Derivative-Free Optimization* (Reifenstein, Leleu, Yamamoto,
`arXiv:2405.01731v1`), proved under standard Lean axioms.
-/

namespace Papers.arxiv_2405_01731
open Filter MeasureTheory NonsmoothOptimization ProbabilityTheory Optimization
open scoped Matrix Gradient InnerProductSpace Topology NNReal ENNReal
public section
local notation "mCLM" => Matrix.toEuclideanCLM (𝕜 := ℝ)
variable {ι : Type*} [Fintype ι]
section HessianAndFixedPoints
private lemma integrable_mul_stdGaussianDensity_of_stdGaussian {g : EuclideanSpace ℝ ι → ℝ}
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ ι))) :
    Integrable (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ ι) v * g v) volume := by
  rw [stdGaussian_eq_withDensity_stdGaussianDensity] at hg
  rw [integrable_withDensity_iff
    (measurable_stdGaussianDensity (EuclideanSpace ℝ ι)).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg
  exact hg.congr (Filter.Eventually.of_forall fun v ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg _ v), mul_comm])
private lemma det_inv_ne_zero [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : A⁻¹.det ≠ 0 :=
  by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA
private lemma mCLM_inv_mul_self [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (v : EuclideanSpace ℝ ι) : mCLM L⁻¹ (mCLM L v) = v := by
  have ha := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (det_inv_ne_zero hL) v
  rwa [Matrix.nonsing_inv_nonsing_inv L (isUnit_iff_ne_zero.mpr hL)] at ha
private lemma mCLM_mul_inv_self [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (v : EuclideanSpace ℝ ι) : mCLM L (mCLM L⁻¹ v) = v :=
  Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hL v
private lemma mCLM_mul_apply [DecidableEq ι] (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    mCLM (A * B) v = mCLM A (mCLM B v) := by
  rw [map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)), ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
private lemma differentiableAt_fderiv_of_gradient {φ : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (h : DifferentiableAt ℝ (∇ φ) x) :
    DifferentiableAt ℝ (fderiv ℝ φ) x := by
  rw [show fderiv ℝ φ = fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (∇ φ y) from
    by ext y q; simp [gradient]]
  exact (InnerProductSpace.toDual ℝ _).toContinuousLinearMap.differentiableAt.comp x h
private lemma affine_matrix_injOn [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (b : EuclideanSpace ℝ ι) : Set.InjOn (fun v ↦ mCLM A v + b) Set.univ := fun _ _ _ _ h ↦ by
  have h1 := congrArg (mCLM A⁻¹) (add_right_cancel h)
  rwa [mCLM_inv_mul_self hA, mCLM_inv_mul_self hA] at h1
private lemma affine_matrix_surj [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (b : EuclideanSpace ℝ ι) : (fun v ↦ mCLM A v + b) '' Set.univ = Set.univ := by
  ext u; refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨mCLM A⁻¹ (u - b), trivial, ?_⟩⟩
  dsimp only; rw [mCLM_mul_inv_self hA, sub_add_cancel]
private lemma integral_affine_matrix_eq [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → E) : ∫ u, g u = |L.det| • ∫ v, g (mCLM L v + x) := by
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun v _ ↦ ((mCLM L).hasFDerivAt.add_const x).hasFDerivWithinAt) (affine_matrix_injOn hL x) g
  rw [affine_matrix_surj hL x, setIntegral_univ, setIntegral_univ] at hcov
  simpa [Matrix.det_toEuclideanCLM, integral_smul] using hcov

private lemma integrable_dom_affine [DecidableEq ι] (C s : ℝ) (hs : 0 < s) {L : Matrix ι ι ℝ}
    (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    Integrable
      (fun u ↦ C * stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM (s • L⁻¹) (u - x))) volume := by
  let A := s • L⁻¹; let b := -(mCLM A x)
  have hA : A.det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hs.ne') (det_inv_ne_zero hL)
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun u _ ↦ ((mCLM A).hasFDerivAt.add_const b).hasFDerivWithinAt) (affine_matrix_injOn hA b)
    (stdGaussianDensity (EuclideanSpace ℝ ι))
  rw [affine_matrix_surj hA b, integrableOn_univ, integrableOn_univ] at hiff
  have hint : Integrable (stdGaussianDensity (EuclideanSpace ℝ ι)) volume :=
    (integrable_mul_stdGaussianDensity_of_stdGaussian (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  refine ((hiff.mp hint).const_mul |A.det|⁻¹).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    |>.const_mul C
  dsimp only; rw [show mCLM A u + b = mCLM A (u - x) by simp [b, sub_eq_add_neg],
    Matrix.det_toEuclideanCLM, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hA),
    one_mul]
private lemma measurable_mCLM_sub [DecidableEq ι] (A : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    Measurable fun u : EuclideanSpace ℝ ι ↦ mCLM A (u - y) :=
  (mCLM A).continuous.measurable.comp (measurable_id.sub measurable_const)
private lemma exists_stdGaussianDensity_dom_bound [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf_growth : HasSubquadraticExpGrowth f) {L₀ : Matrix ι ι ℝ} (hL₀ : L₀.det ≠ 0)
    (x₀ : EuclideanSpace ℝ ι) :
    ∃ (Mbound s : ℝ), 0 ≤ Mbound ∧ 0 < s ∧
      ∀ (M : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι), M.det ≠ 0 → ‖y - x₀‖ ≤ 1 →
        ‖mCLM M‖ ≤ ‖mCLM L₀‖ + 1 → ‖mCLM M⁻¹‖ ≤ ‖mCLM L₀⁻¹‖ + 1 →
        ∀ k ≤ 2, ∀ u : EuclideanSpace ℝ ι,
          ‖mCLM M⁻¹ (u - y)‖ ^ k * stdGaussianDensity (EuclideanSpace ℝ ι)
            (mCLM M⁻¹ (u - y)) * |f u| ≤
            Mbound * stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM (s • L₀⁻¹) (u - x₀)) := by
  obtain ⟨C, hC, hfC⟩ := (hasSubquadraticExpGrowth_iff f).mp hf_growth
  let A₀ := ‖mCLM L₀‖; let B₀ := ‖mCLM L₀⁻¹‖; let K₁ := B₀ * (A₀ + 1) + 1
  let R₁ := (B₀ + 1) * A₀; let R₀ := B₀ + 1; let c₂ := (8 * K₁ ^ 2)⁻¹
  let c₁ := 2 * R₁ + C * A₀; let c₀ := B₀ ^ 2 / (2 * K₁ ^ 2) + 2 * (R₀ + 1) + C * ‖x₀‖
  have hK₁ : 1 ≤ K₁ := le_add_of_nonneg_left (by positivity)
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨C * Real.exp (c₀ + c₁ ^ 2 / (4 * c₂)), (2 * K₁)⁻¹, by positivity, by positivity, ?_⟩
  intro M y hM hy hMnorm hMinv k hk u
  let v := mCLM L₀⁻¹ (u - x₀); let w := mCLM M⁻¹ (u - y)
  have hv_bound : ‖v‖ ≤ K₁ * ‖w‖ + B₀ := by
    have h2 := (norm_add_le (mCLM M w) (y - x₀)).trans (add_le_add (((mCLM M).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hMnorm (norm_nonneg w))) hy)
    rw [← show u - x₀ = mCLM M w + (y - x₀) by rw [mCLM_mul_inv_self hM (u - y)]; abel] at h2
    exact (((mCLM L₀⁻¹).le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans
      (by dsimp [K₁, B₀]; nlinarith [norm_nonneg w])
  have hw_sq : -‖w‖ ^ 2 / 2 ≤ -2 * c₂ * ‖v‖ ^ 2 + B₀ ^ 2 / (2 * K₁ ^ 2) := by
    have hsum0 : 0 ≤ K₁ * ‖w‖ + B₀ := by positivity
    have hv2 : ‖v‖ ^ 2 ≤ 2 * K₁ ^ 2 * ‖w‖ ^ 2 + 2 * B₀ ^ 2 :=
      (sq_le_sq' (by linarith [norm_nonneg v]) hv_bound).trans
        (by nlinarith [sq_nonneg (K₁ * ‖w‖ - B₀)])
    have hdiv := mul_le_mul_of_nonneg_left hv2 (show 0 ≤ (4 * K₁ ^ 2)⁻¹ by positivity)
    have h1 : (4 * K₁ ^ 2)⁻¹ * (2 * K₁ ^ 2 * ‖w‖ ^ 2 + 2 * B₀ ^ 2) =
        ‖w‖ ^ 2 / 2 + B₀ ^ 2 / (2 * K₁ ^ 2) := by field_simp; ring
    have h2 : (4 * K₁ ^ 2)⁻¹ * ‖v‖ ^ 2 = 2 * c₂ * ‖v‖ ^ 2 := by dsimp [c₂]; field_simp; ring
    linarith
  have hw_bound : ‖w‖ ≤ R₁ * ‖v‖ + R₀ := by
    have h2 := (norm_add_le (mCLM L₀ v) (x₀ - y)).trans
      (add_le_add ((mCLM L₀).le_opNorm v) (by simpa [norm_sub_rev] using hy))
    rw [← show u - y = mCLM L₀ v + (x₀ - y) by rw [mCLM_mul_inv_self hL₀ (u - x₀)]; abel] at h2
    exact (((mCLM M⁻¹).le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_right hMinv (by positivity)).trans_eq (by dsimp [R₁, R₀]; ring))
  have hw_pow : ‖w‖ ^ k ≤ Real.exp (2 * R₁ * ‖v‖ + 2 * (R₀ + 1)) := by
    let T := R₁ * ‖v‖ + (R₀ + 1)
    have hT1 : 1 ≤ T := by
      dsimp [T]; linarith [show 0 ≤ R₁ * ‖v‖ by positivity, show 0 ≤ R₀ by positivity]
    exact ((pow_le_pow_left₀ (norm_nonneg w) (hw_bound.trans (by dsimp [T]; linarith)) k).trans
      (pow_le_pow_right₀ hT1 hk)).trans ((pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp T] : T ≤ Real.exp T) 2).trans_eq (by
          rw [sq, ← Real.exp_add, show T + T = 2 * R₁ * ‖v‖ + 2 * (R₀ + 1) by dsimp [T]; ring]))
  have hfu : |f u| ≤ C * Real.exp (C * ‖x₀‖ + C * A₀ * ‖v‖) := (hfC u).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have := ((show u = x₀ + mCLM L₀ v by rw [mCLM_mul_inv_self hL₀ (u - x₀)]; abel) ▸
        norm_add_le x₀ (mCLM L₀ v)).trans (add_le_add le_rfl ((mCLM L₀).le_opNorm v))
      nlinarith)) hC)
  have hsv : -‖mCLM (((2 * K₁)⁻¹) • L₀⁻¹) (u - x₀)‖ ^ 2 / 2 = -c₂ * ‖v‖ ^ 2 := by
    rw [show mCLM (((2 * K₁)⁻¹) • L₀⁻¹) (u - x₀) = (2 * K₁)⁻¹ • v by simp [v, map_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 * K₁)⁻¹), mul_pow]
    dsimp [c₂]; field_simp; ring
  have hcomp_sq : c₁ * ‖v‖ - c₂ * ‖v‖ ^ 2 ≤ c₁ ^ 2 / (4 * c₂) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * c₂)]; linarith [sq_nonneg (2 * c₂ * ‖v‖ - c₁)]
  have hexp_tot : (2 * R₁ * ‖v‖ + 2 * (R₀ + 1)) + (-‖w‖ ^ 2 / 2) + (C * ‖x₀‖ + C * A₀ * ‖v‖) ≤
      (c₀ + c₁ ^ 2 / (4 * c₂)) + (-c₂ * ‖v‖ ^ 2) := by
    have hc1_eq : c₁ * ‖v‖ = 2 * R₁ * ‖v‖ + C * A₀ * ‖v‖ := by dsimp [c₁]; ring
    dsimp [c₀] at *; linarith
  calc ‖w‖ ^ k * stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|
      ≤ Real.exp (2 * R₁ * ‖v‖ + 2 * (R₀ + 1)) * stdGaussianDensity (EuclideanSpace ℝ ι) w *
          (C * Real.exp (C * ‖x₀‖ + C * A₀ * ‖v‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hw_pow (stdGaussianDensity_nonneg _ w)) hfu
          (abs_nonneg _) (mul_nonneg (Real.exp_nonneg _) (stdGaussianDensity_nonneg _ w))
    _ ≤ C * Real.exp (c₀ + c₁ ^ 2 / (4 * c₂)) *
          stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM (((2 * K₁)⁻¹) • L₀⁻¹) (u - x₀)) := by
        rw [show Real.exp (2 * R₁ * ‖v‖ + 2 * (R₀ + 1)) *
              stdGaussianDensity (EuclideanSpace ℝ ι) w *
              (C * Real.exp (C * ‖x₀‖ + C * A₀ * ‖v‖)) =
            C * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (2 * R₁ * ‖v‖ +
              2 * (R₀ + 1) + -‖w‖ ^ 2 / 2 + (C * ‖x₀‖ + C * A₀ * ‖v‖)) by
            simp only [stdGaussianDensity_apply, finrank_euclideanSpace, Real.exp_add]; ring,
          show C * Real.exp (c₀ + c₁ ^ 2 / (4 * c₂)) *
              stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM (((2 * K₁)⁻¹) • L₀⁻¹) (u - x₀)) =
            C * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
              Real.exp (c₀ + c₁ ^ 2 / (4 * c₂) + -c₂ * ‖v‖ ^ 2) by
            rw [stdGaussianDensity_apply, finrank_euclideanSpace, hsv]
            simp only [Real.exp_add]; ring]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_tot) (by positivity)
private lemma integral_stdGaussianDensity_affine [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → E) :
    ∫ u, stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM L⁻¹ (u - x)) • g u =
      |L.det| • ∫ v, g (mCLM L v + x) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  refine (integral_affine_matrix_eq L hL x _).trans (congrArg (|L.det| • ·) ?_)
  rw [integral_stdGaussian_eq_volume_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    dsimp only; rw [add_sub_cancel_right, mCLM_inv_mul_self hL])
private noncomputable def kernelVec [DecidableEq ι] (L : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (y u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM L⁻¹ (u - y)) * f u) • mCLM L⁻¹ (u - y)
private lemma measurable_kernelVec [DecidableEq ι] (L : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (y : EuclideanSpace ℝ ι) : Measurable (kernelVec L f y) :=
  (((measurable_stdGaussianDensity _).comp (measurable_mCLM_sub L⁻¹ y)).mul hf_meas).smul
    (measurable_mCLM_sub L⁻¹ y)
private lemma norm_kernelVec [DecidableEq ι] (L : Matrix ι ι ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (y u : EuclideanSpace ℝ ι) : ‖kernelVec L f y u‖ =
      ‖mCLM L⁻¹ (u - y)‖ ^ 1 * stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM L⁻¹ (u - y)) *
        |f u| := by
  simp only [kernelVec, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (stdGaussianDensity_nonneg _ _), pow_one]; ring
private lemma integrable_kernelVec [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f)
    {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    Integrable (kernelVec L f x) volume := by
  obtain ⟨Mbound, s, _, hs, hdom⟩ := exists_stdGaussianDensity_dom_bound hf_growth hL x
  exact (integrable_dom_affine Mbound s hs hL x).mono'
    (measurable_kernelVec L hf_meas x).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦
      norm_kernelVec L f x u ▸ hdom L x hL (by simp) (by linarith) (by linarith) 1 (by decide) u)

private lemma gVec_integral_eq [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ) {L : Matrix ι ι ℝ}
    (hL : L.det ≠ 0) (y : EuclideanSpace ℝ ι) :
    ∫ u, kernelVec L f y u =
      |L.det| • ∫ v, f (mCLM L v + y) • v ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [show (fun u ↦ kernelVec L f y u) = fun u ↦
      stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM L⁻¹ (u - y)) • (f u • mCLM L⁻¹ (u - y)) from
      funext fun u ↦ by dsimp [kernelVec]; rw [smul_smul, mul_comm],
    integral_stdGaussianDensity_affine hL y]
  congr 2; ext v; rw [add_sub_cancel_right, mCLM_inv_mul_self hL]
private lemma hasFDerivAt_mCLM_sub [DecidableEq ι] (A : Matrix ι ι ℝ) (u y : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z ↦ mCLM A (u - z)) (-mCLM A) y :=
  ((mCLM A).hasFDerivAt.comp y ((hasFDerivAt_const u y).sub (hasFDerivAt_id y))).congr_fderiv
    (by ext w; simp)
private lemma hasFDerivAt_kernel_mul_sub [DecidableEq ι] (A : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → ℝ) (u y : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun z ↦ stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM A (u - z)) * f u)
      ((stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM A (u - y)) * f u) •
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (mCLM A (u - y))).comp (mCLM A))) y := by
  refine (((hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_stdGaussianDensity (mCLM A (u - y))))
    |>.comp y (hasFDerivAt_mCLM_sub A u y)).mul_const (f u)).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, neg_apply,
    InnerProductSpace.toDual_apply_apply, smul_apply, real_inner_smul_left, inner_neg_right,
    smul_eq_mul]; ring
private lemma gaussian_matrix_moment_integrable [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f)
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (a b : ι) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦
      (v a * v b - if a = b then 1 else 0) * f (mCLM L v + x))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hf1 := hf_growth.comp_affine (mCLM L) x
  have hm1 : AEStronglyMeasurable (fun v ↦ f (mCLM L v + x)) volume :=
    (hf_meas.comp ((mCLM L).continuous.measurable.add measurable_const)).aestronglyMeasurable
  exact ((hf1.integrable_coord_mul_coord_stdGaussian hm1 a b).sub ((hf1.integrable_stdGaussian hm1)
    |>.const_mul (if a = b then (1 : ℝ) else 0))).congr (Filter.Eventually.of_forall fun v ↦ by
      simp only [Pi.sub_apply]; ring)
/-- Second-order spatial Hessian of anisotropic Gaussian smoothing when `L.det ≠ 0`. -/
theorem hessianMatrix_anisotropicSmooth_eq_of_det_ne_zero [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (fun y ↦ anisotropicSmooth f L y) x =
      L⁻¹ᵀ * (Matrix.of fun a b ↦
        ∫ v, (v a * v b - if a = b then 1 else 0) * f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x)
          ∂stdGaussian (EuclideanSpace ℝ ι)) * L⁻¹ := by
  obtain ⟨Mbound, s, _, hs, hdom⟩ := exists_stdGaussianDensity_dom_bound hf_growth hL x
  let bound : EuclideanSpace ℝ ι → ℝ := fun u ↦
    (2 * ‖mCLM L⁻¹‖ * Mbound) * stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM (s • L⁻¹) (u - x))
  have hbound_int := integrable_dom_affine (2 * ‖mCLM L⁻¹‖ * Mbound) s hs hL x
  let H' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    fun y u ↦ let w := mCLM L⁻¹ (u - y)
      (stdGaussianDensity (EuclideanSpace ℝ ι) w * f u) •
        (((InnerProductSpace.toDual ℝ _ w).comp (mCLM L⁻¹)).smulRight w - mCLM L⁻¹)
  have hgrad_eq : ∀ y, ∇ (fun z ↦ anisotropicSmooth f L z) y =
      mCLM L⁻¹ᵀ (|L.det|⁻¹ • ∫ u, kernelVec L f y u) := fun y ↦ by
    simp_rw [anisotropicSmooth_def]
    rw [← anisotropicSmoothGradX_apply (stdGaussianDensity (EuclideanSpace ℝ ι)),
      anisotropicSmoothGradX_eq_gaussian hf_meas hf_growth hL y,
      gVec_integral_eq f hL y, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (abs_ne_zero.mpr hL),
      one_smul]
  have hH'_meas : Measurable (H' x) := by
    let E := EuclideanSpace ℝ ι
    have hcont : Continuous fun w : E ↦
        ((InnerProductSpace.toDual ℝ E w).comp (mCLM L⁻¹)).smulRight w - mCLM L⁻¹ :=
      (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
        ((InnerProductSpace.toDual ℝ E).continuous.clm_comp continuous_const)).clm_apply
        continuous_id).sub continuous_const
    exact (((measurable_stdGaussianDensity _).comp (measurable_mCLM_sub L⁻¹ x)).mul hf_meas).smul
      (hcont.measurable.comp (measurable_mCLM_sub L⁻¹ x))
  have hH_deriv : ∀ u, ∀ y ∈ Metric.ball x 1, HasFDerivAt (fun z ↦ kernelVec L f z u) (H' y u) y :=
    fun u y _ ↦ ((hasFDerivAt_kernel_mul_sub L⁻¹ f u y).smul (hasFDerivAt_mCLM_sub L⁻¹ u y))
      |>.congr_fderiv (by ext q i; simp only [H', add_apply, smul_apply, sub_apply, neg_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        PiLp.neg_apply, smul_eq_mul]; ring)
  have hdom_all : ∀ u, ∀ y ∈ Metric.ball x 1, ‖H' y u‖ ≤ bound u := fun u y hy ↦ by
    have hyx : ‖y - x‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    let w := mCLM L⁻¹ (u - y)
    have hnorm_lin : ‖(((InnerProductSpace.toDual ℝ _ w).comp (mCLM L⁻¹)).smulRight w -
        mCLM L⁻¹)‖ ≤ ‖mCLM L⁻¹‖ * (‖w‖ ^ 2 + 1) := by
      have h1 := norm_sub_le (((InnerProductSpace.toDual ℝ _ w).comp (mCLM L⁻¹)).smulRight w)
        (mCLM L⁻¹)
      have h2 := ContinuousLinearMap.opNorm_comp_le (InnerProductSpace.toDual ℝ _ w) (mCLM L⁻¹)
      rw [ContinuousLinearMap.norm_smulRight_apply] at h1; rw [LinearIsometryEquiv.norm_map] at h2
      nlinarith [norm_nonneg w, h1, mul_le_mul_of_nonneg_right h2 (norm_nonneg w)]
    have hnorm_H : ‖H' y u‖ ≤ ‖mCLM L⁻¹‖ *
        (‖w‖ ^ 2 * stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u| +
          ‖w‖ ^ 0 * stdGaussianDensity (EuclideanSpace ℝ ι) w * |f u|) := by
      change ‖(stdGaussianDensity (EuclideanSpace ℝ ι) w * f u) • _‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussianDensity_nonneg _ w)]
      exact (mul_le_mul_of_nonneg_left hnorm_lin
        (mul_nonneg (stdGaussianDensity_nonneg _ w) (abs_nonneg _))).trans_eq (by simp; ring)
    exact hnorm_H.trans ((mul_le_mul_of_nonneg_left (add_le_add (hdom L y hL hyx (by linarith)
      (by linarith) 2 (by decide) u) (hdom L y hL hyx (by linarith) (by linarith) 0 (by decide) u))
      (norm_nonneg _)).trans_eq (by dsimp [bound]; ring))
  have hIntDeriv :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y u ↦ kernelVec L f y u) (F' := H')
      (Metric.ball_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall fun y ↦ (measurable_kernelVec L hf_meas y).aestronglyMeasurable)
      (integrable_kernelVec hf_meas hf_growth hL x) hH'_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hdom_all) hbound_int (Filter.Eventually.of_forall hH_deriv)
  have hgradDeriv : HasFDerivAt (∇ fun z ↦ anisotropicSmooth f L z)
      ((mCLM L⁻¹ᵀ).comp (|L.det|⁻¹ • ∫ u, H' x u)) x := by
    rw [show (∇ fun z ↦ anisotropicSmooth f L z) =
        fun y ↦ mCLM L⁻¹ᵀ (|L.det|⁻¹ • ∫ u, kernelVec L f y u) from funext hgrad_eq]
    exact (mCLM L⁻¹ᵀ).hasFDerivAt.comp x (hIntDeriv.const_smul |L.det|⁻¹)
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient
      (differentiableAt_fderiv_of_gradient hgradDeriv.differentiableAt) j k,
    hgradDeriv.fderiv, ContinuousLinearMap.comp_apply, smul_apply]
  have hH'x_int : Integrable (H' x) volume := hbound_int.mono' hH'_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ hdom_all u x (Metric.mem_ball_self zero_lt_one))
  let φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun v ↦ f (mCLM L v + x) •
    (⟪v, mCLM L⁻¹ (EuclideanSpace.single j (1 : ℝ))⟫_ℝ • v - mCLM L⁻¹ (EuclideanSpace.single j 1))
  have hcov2 : (∫ u, H' x u) (EuclideanSpace.single j (1 : ℝ)) =
      |L.det| • ∫ v, φ v ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [show (∫ u, H' x u) (EuclideanSpace.single j (1 : ℝ)) =
        ∫ u, H' x u (EuclideanSpace.single j (1 : ℝ)) from
        ((ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single j 1)).integral_comp_comm hH'x_int).symm,
      show (fun u ↦ H' x u (EuclideanSpace.single j (1 : ℝ))) = fun u ↦
        stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM L⁻¹ (u - x)) • (f u • (⟪mCLM L⁻¹ (u - x),
          mCLM L⁻¹ (EuclideanSpace.single j 1)⟫_ℝ • mCLM L⁻¹ (u - x) -
            mCLM L⁻¹ (EuclideanSpace.single j 1))) from funext fun u ↦ by
        simp only [H', smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]; rw [smul_smul],
      integral_stdGaussianDensity_affine hL x]
    congr 2; ext v; dsimp only [φ]; rw [add_sub_cancel_right, mCLM_inv_mul_self hL]
  rw [hcov2, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (abs_ne_zero.mpr hL), one_smul]
  have hcoord_eq : ∀ a (v : EuclideanSpace ℝ ι), (φ v).ofLp a =
      ∑ b, L⁻¹ b j * ((v b * v a - if b = a then 1 else 0) * f (mCLM L v + x)) := fun a v ↦ by
    have hLcol : ∀ b, (mCLM L⁻¹ (EuclideanSpace.single j (1 : ℝ))) b = L⁻¹ b j := fun b ↦ by simp
    have hinn : ⟪v, mCLM L⁻¹ (EuclideanSpace.single j (1 : ℝ))⟫_ℝ = ∑ b, L⁻¹ b j * v b := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hLcol]
    simp only [φ, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hinn, hLcol]
    rw [show L⁻¹ a j = ∑ b, L⁻¹ b j * (if b = a then 1 else 0) by simp, Finset.sum_mul, mul_sub,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs with hba <;> [subst hba; skip] <;> ring
  have hint_vec : Integrable φ (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [show φ = fun v ↦ ∑ a, (φ v).ofLp a • EuclideanSpace.single a (1 : ℝ) from funext fun v ↦ by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    exact MeasureTheory.integrable_finsetSum _ fun a _ ↦
      ((MeasureTheory.integrable_finsetSum _ fun b _ ↦
        (gaussian_matrix_moment_integrable hf_meas hf_growth L x b a).const_mul
          (L⁻¹ b j)).congr (Filter.Eventually.of_forall fun v ↦ (hcoord_eq a v).symm)).smul_const _
  have hproj : ∀ a, (∫ v, φ v ∂stdGaussian (EuclideanSpace ℝ ι)).ofLp a =
      ∫ v, (φ v).ofLp a ∂stdGaussian (EuclideanSpace ℝ ι) :=
    fun a ↦ ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm hint_vec).symm
  change (mCLM L⁻¹ᵀ (∫ v, φ v ∂stdGaussian (EuclideanSpace ℝ ι))).ofLp k = _
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp_rw [hproj, hcoord_eq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  trans ∑ a, L⁻¹ a k * ∑ b, L⁻¹ b j *
      ∫ v, (v b * v a - if b = a then 1 else 0) * f (mCLM L v + x) ∂stdGaussian (EuclideanSpace ℝ ι)
  · refine Finset.sum_congr rfl fun a _ ↦ congrArg (L⁻¹ a k * ·) ?_
    rw [MeasureTheory.integral_finsetSum _ fun b _ ↦
      (gaussian_matrix_moment_integrable hf_meas hf_growth L x b a).const_mul _]
    exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
/-- Hessian–matrix-derivative identity (`eq: fixed_points` derivation):
`∂_L h(L, x) = ∇²_x h(L, x) * L` for measurable `f` with subquadratic exponential growth and
`L.det ≠ 0`. -/
theorem anisotropicSmoothGradL_eq_hessianMatrix_mul [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradL (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x =
      Optimization.hessianMatrix (fun y ↦ anisotropicSmooth f L y) x * L := by
  rw [anisotropicSmoothGradL_eq_gaussian hf_meas hf_growth hL x,
    hessianMatrix_anisotropicSmooth_eq_of_det_ne_zero hf_meas hf_growth hL x,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hL), Matrix.mul_one]
/-- Fixed-point characterization of noiseless DAS (`eq: fixed_points`):
`IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ ι)) f αL αx lam L x` iff
`-(lam • (L * Lᵀ)⁻¹) = ∇²_x h(L, x)` and `∂_x h(L, x) = 0`. -/
theorem isDASFixedPoint_iff_hessian_eq [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {αL αx : ℝ} (hαL : αL ≠ 0) (hαx : αx ≠ 0)
    (lam : ℝ) {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ ι)) f αL αx lam L x ↔
      -(lam • (L * Lᵀ)⁻¹) = Optimization.hessianMatrix (fun y ↦ anisotropicSmooth f L y) x ∧
      anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x = 0 := by
  have hSdet : (L * Lᵀ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hL hL
  have hSunit : IsUnit (L * Lᵀ).det := isUnit_iff_ne_zero.mpr hSdet
  rw [isDASFixedPoint_iff, dasDriftL_apply, dasDriftX_apply, smul_eq_zero, or_iff_right hαL,
    smul_eq_zero, or_iff_right hαx,
    anisotropicSmoothGradL_eq_hessianMatrix_mul hf_meas hf_growth hL x]
  refine and_congr ?_ ⟨fun h ↦ by
      have h1 := congrArg (mCLM (L * Lᵀ)⁻¹) h; rwa [map_zero, mCLM_inv_mul_self hSdet] at h1,
    fun h ↦ by rw [h, map_zero]⟩
  let H := Optimization.hessianMatrix (fun y ↦ anisotropicSmooth f L y) x
  change L * Lᵀ * (H * L) + lam • L = 0 ↔ -(lam • (L * Lᵀ)⁻¹) = H
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg (· * L⁻¹) (show (L * Lᵀ * H + lam • (1 : Matrix ι ι ℝ)) * L = 0 by
      simpa [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc] using h)
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hL),
      Matrix.mul_one, Matrix.zero_mul] at h2
    have h4 := congrArg ((L * Lᵀ)⁻¹ * ·) (eq_neg_of_add_eq_zero_left h2)
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSunit, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.mul_one, eq_comm] at h4
  · rw [← h, ← Matrix.mul_assoc (L * Lᵀ), Matrix.mul_neg, Matrix.mul_smul,
      Matrix.mul_nonsing_inv _ hSunit, Matrix.neg_mul, Matrix.smul_mul,
      Matrix.one_mul, neg_add_cancel]

end HessianAndFixedPoints
section SmallWindowLimit
private noncomputable def matCLE : EuclideanSpace ℝ (ι × ι) ≃L[ℝ] Matrix ι ι ℝ where
  toFun z := Matrix.of fun i j ↦ z (i, j)
  invFun M := WithLp.toLp 2 fun p : ι × ι ↦ M p.1 p.2
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  left_inv _ := by ext ⟨i, j⟩; rfl
  right_inv _ := by ext i j; rfl
  continuous_toFun := continuous_matrix fun i j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : ι × ι ↦ ℝ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
private lemma norm_toEuclideanCLM_matCLE_le [DecidableEq ι] (z : EuclideanSpace ℝ (ι × ι)) :
    ‖mCLM (matCLE z)‖ ≤ ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun v ↦ ?_
  have hsq : ‖mCLM (matCLE z) v‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Matrix.toEuclideanCLM_apply_apply, matCLE, ContinuousLinearEquiv.coe_mk]
    calc ∑ i : ι, (∑ j : ι, z (i, j) * v j) ^ 2
        ≤ ∑ i : ι, (∑ j : ι, z (i, j) ^ 2) * (∑ j : ι, v j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ p : ι × ι, z p ^ 2) * ∑ j : ι, v j ^ 2 := by
          rw [← Finset.sum_mul, ← Fintype.sum_prod_type']
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg ‖z‖)] using Real.sqrt_le_sqrt hsq
private lemma integrable_comp_affine_stdGaussian_of_cont [DecidableEq ι]
    {G : Type*} [NormedAddCommGroup G] {g : EuclideanSpace ℝ ι → G}
    (hg_cont : Continuous g) (hg_growth : HasSubquadraticExpGrowth (fun y ↦ ‖g y‖))
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun v ↦ g (mCLM L v + x)) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ((hg_growth.comp_affine (mCLM L) x).integrable_stdGaussian (hg_cont.norm.comp
    ((mCLM L).continuous.add continuous_const)).aestronglyMeasurable).mono'
    (hg_cont.comp ((mCLM L).continuous.add continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
private lemma hasFDerivAt_integral_comp_affine_stdGaussian [DecidableEq ι]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ ι → G} (hg_diff : ∀ y, DifferentiableAt ℝ g y)
    (hg_cont : Continuous (fderiv ℝ g))
    (hg_growth : HasSubquadraticExpGrowth (fun y ↦ ‖g y‖))
    (hg'_growth : HasSubquadraticExpGrowth (fun y ↦ ‖fderiv ℝ g y‖))
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ ∫ v, g (mCLM L v + y) ∂stdGaussian (EuclideanSpace ℝ ι))
      (∫ v, fderiv ℝ g (mCLM L v + x) ∂stdGaussian (EuclideanSpace ℝ ι)) x := by
  obtain ⟨C, hC, hgC⟩ := (hasSubquadraticExpGrowth_iff _).mp hg'_growth
  have hg_cont0 : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hg_diff y).continuousAt
  have hL_cont : ∀ y, Continuous fun v : EuclideanSpace ℝ ι ↦ mCLM L v + y :=
    fun _ ↦ (mCLM L).continuous.add continuous_const
  let bound : EuclideanSpace ℝ ι → ℝ :=
    fun v ↦ (C * Real.exp (C * (‖x‖ + 1))) * Real.exp ((C * ‖mCLM L‖) * ‖v‖)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y v ↦ g (mCLM L v + y))
    (F' := fun y v ↦ fderiv ℝ g (mCLM L v + y)) (bound := bound)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun y ↦ (hg_cont0.comp (hL_cont y)).aestronglyMeasurable)
    (integrable_comp_affine_stdGaussian_of_cont hg_cont0 hg_growth L x)
    (hg_cont.comp (hL_cont x)).aestronglyMeasurable (Filter.Eventually.of_forall fun v y hy ↦ ?_)
    ((integrable_exp_mul_norm_stdGaussian (C * ‖mCLM L‖)).const_mul _)
    (Filter.Eventually.of_forall fun v y _ ↦ ((hg_diff _).hasFDerivAt.comp y
      ((hasFDerivAt_const _ y).add (hasFDerivAt_id y))).congr_fderiv (by ext w; simp))
  have hyx : ‖y‖ ≤ ‖x‖ + 1 := by
    simpa [sub_add_cancel, add_comm] using (norm_add_le (y - x) x).trans
      (add_le_add (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)) le_rfl)
  have hle := hgC (mCLM L v + y); rw [abs_of_nonneg (norm_nonneg _)] at hle
  refine hle.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ((mCLM L).le_opNorm v) hyx)) hC)) hC).trans_eq ?_)
  dsimp only [bound]; rw [mul_add, ← mul_assoc, Real.exp_add]; ring
/-- Spatial gradient of anisotropic Gaussian smoothing for `C¹` objectives (arbitrary `L`). -/
theorem anisotropicSmoothGradX_eq_integral_gradient [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_growth : HasSubquadraticExpGrowth f)
    (hgrad_growth : HasSubquadraticExpGrowth (fun y ↦ ‖∇ f y‖))
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x =
      ∫ v, ∇ f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hf_norm : HasSubquadraticExpGrowth (fun y ↦ ‖f y‖) := by
    simpa only [Real.norm_eq_abs, hasSubquadraticExpGrowth_iff, abs_abs] using hf_growth
  have hf'_growth : HasSubquadraticExpGrowth (fun y ↦ ‖fderiv ℝ f y‖) := by
    simpa only [← TauCeti.norm_gradient_eq_norm_fderiv] using hgrad_growth
  have hderiv := hasFDerivAt_integral_comp_affine_stdGaussian
    (fun y ↦ (hf.differentiable (by norm_num)).differentiableAt)
    (hf.continuous_fderiv (by norm_num)) hf_norm hf'_growth L x
  have hgrad_int := integrable_comp_affine_stdGaussian_of_cont
    (hf.continuous_gradient (by norm_num)) hgrad_growth L x
  have hf'_int := integrable_comp_affine_stdGaussian_of_cont
    (hf.continuous_fderiv (by norm_num)) hf'_growth L x
  rw [anisotropicSmoothGradX_apply, ← anisotropicSmooth_def, show (fun y ↦ anisotropicSmooth f L y)
      = fun y ↦ ∫ v, f (mCLM L v + y) ∂stdGaussian (EuclideanSpace ℝ ι) from funext fun y ↦ by
    simp only [anisotropicSmooth_apply, integral_stdGaussian_eq_volume_integral, smul_eq_mul]]
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hderiv.congr_fderiv ?_)).gradient
  ext w; rw [show (∫ v, fderiv ℝ f (mCLM L v + x) ∂stdGaussian (EuclideanSpace ℝ ι)) w =
      ∫ v, fderiv ℝ f (mCLM L v + x) w ∂stdGaussian (EuclideanSpace ℝ ι) from
    ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hf'_int).symm,
    InnerProductSpace.toDual_apply_apply, real_inner_comm, ← integral_inner hgrad_int w]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    dsimp only; rw [show ⟪w, ∇ f (mCLM L v + x)⟫_ℝ = ⟪∇ f (mCLM L v + x), w⟫_ℝ from
      real_inner_comm _ _]; simp [gradient])
/-- Spatial Hessian of anisotropic Gaussian smoothing for `C²` objectives (arbitrary `L`). -/
theorem hessianMatrix_anisotropicSmooth_eq_integral_hessian [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_growth : HasSubquadraticExpGrowth f)
    (hgrad_growth : HasSubquadraticExpGrowth (fun y ↦ ‖∇ f y‖))
    (hhess_growth : HasSubquadraticExpGrowth (fun y ↦ ‖fderiv ℝ (∇ f) y‖))
    (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (fun y ↦ anisotropicSmooth f L y) x =
      Matrix.of fun j k ↦
        ∫ v, Optimization.hessianMatrix f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) j k
          ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hg : ContDiff ℝ 1 (∇ f) := hf.gradient_right (by norm_num)
  have hf_fderiv_diff : ∀ y, DifferentiableAt ℝ (fderiv ℝ f) y := fun y ↦
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by norm_num)).differentiableAt
  have hgradDeriv : HasFDerivAt (∇ fun y ↦ anisotropicSmooth f L y)
      (∫ v, fderiv ℝ (∇ f) (mCLM L v + x) ∂stdGaussian (EuclideanSpace ℝ ι)) x := by
    rw [show (∇ fun y ↦ anisotropicSmooth f L y) = fun y ↦ ∫ v, ∇ f (mCLM L v + y)
        ∂stdGaussian (EuclideanSpace ℝ ι) from funext fun y ↦ by
      simpa only [anisotropicSmooth_def, ← anisotropicSmoothGradX_apply] using
        anisotropicSmoothGradX_eq_integral_gradient (hf.of_le (by norm_num))
          hf_growth hgrad_growth L y]
    exact hasFDerivAt_integral_comp_affine_stdGaussian
      (fun y ↦ (hg.differentiable (by norm_num)).differentiableAt)
      (hg.continuous_fderiv (by norm_num)) hgrad_growth hhess_growth L x
  have hhess_int := integrable_comp_affine_stdGaussian_of_cont
    (hg.continuous_fderiv (by norm_num)) hhess_growth L x
  ext j k; rw [Optimization.hessianMatrix_eq_fderiv_gradient
    (differentiableAt_fderiv_of_gradient hgradDeriv.differentiableAt) j k, hgradDeriv.fderiv,
    Matrix.of_apply]
  let Φ : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single j (1 : ℝ)))
  change Φ (∫ v, fderiv ℝ (∇ f) (mCLM L v + x) ∂stdGaussian (EuclideanSpace ℝ ι)) = _
  rw [← Φ.integral_comp_comm hhess_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, PiLp.proj_apply]
    exact (Optimization.hessianMatrix_eq_fderiv_gradient (hf_fderiv_diff _) j k).symm)
private lemma tendsto_integral_comp_affine_stdGaussian [DecidableEq ι]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {g : EuclideanSpace ℝ ι → G} (hg_cont : Continuous g)
    (hg_growth : HasSubquadraticExpGrowth (fun y ↦ ‖g y‖)) (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun p : EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ ι ↦
        ∫ v, g (mCLM (matCLE p.1) v + p.2) ∂stdGaussian (EuclideanSpace ℝ ι))
      (𝓝 ((0 : EuclideanSpace ℝ (ι × ι)), x₀)) (𝓝 (g x₀)) := by
  obtain ⟨C, hC, hgC⟩ := (hasSubquadraticExpGrowth_iff _).mp hg_growth
  let bound : EuclideanSpace ℝ ι → ℝ :=
    fun v ↦ (C * Real.exp (C * (‖x₀‖ + 1))) * Real.exp (C * ‖v‖)
  have hnhds : ∀ᶠ p : EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ ι in 𝓝 (0, x₀),
      ‖p.1‖ ≤ 1 ∧ ‖p.2 - x₀‖ ≤ 1 :=
    ((((continuous_norm.comp continuous_fst).continuousAt (x := (0, x₀))).eventually_lt
        (continuousAt_const (y := (1 : ℝ))) (by simp)).mono fun _ h ↦ h.le).and
      ((((continuous_norm.comp (continuous_snd.sub continuous_const)).continuousAt
        (x := (0, x₀))).eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp)).mono
          fun _ h ↦ h.le)
  have h_lim : Tendsto (fun p : EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ ι ↦
        ∫ v, g (mCLM (matCLE p.1) v + p.2) ∂stdGaussian (EuclideanSpace ℝ ι))
      (𝓝 (0, x₀)) (𝓝 (∫ _ : EuclideanSpace ℝ ι, g x₀ ∂stdGaussian (EuclideanSpace ℝ ι))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (Filter.Eventually.of_forall fun p ↦ (hg_cont.comp
        ((mCLM (matCLE p.1)).continuous.add continuous_const)).aestronglyMeasurable)
      (hnhds.mono fun p ⟨hp1, hp2⟩ ↦ Filter.Eventually.of_forall fun v ↦ ?_)
      ((integrable_exp_mul_norm_stdGaussian C).const_mul _) (Filter.Eventually.of_forall fun v ↦ ?_)
    · have hp2' : ‖p.2‖ ≤ ‖x₀‖ + 1 := by
        simpa [sub_add_cancel, add_comm] using
          (norm_add_le (p.2 - x₀) x₀).trans (add_le_add hp2 le_rfl)
      have hnorm : ‖mCLM (matCLE p.1) v + p.2‖ ≤ ‖v‖ + (‖x₀‖ + 1) := (norm_add_le _ _).trans
        (add_le_add (((mCLM (matCLE p.1)).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v)
          ((norm_toEuclideanCLM_matCLE_le p.1).trans hp1))) hp2')
      have hle := hgC (mCLM (matCLE p.1) v + p.2); rw [abs_of_nonneg (norm_nonneg _)] at hle
      refine hle.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hnorm hC)) hC).trans_eq ?_); rw [mul_add, Real.exp_add]; ring
    · refine hg_cont.continuousAt.tendsto.comp ?_
      have hev : Tendsto (fun p : EuclideanSpace ℝ (ι × ι) × EuclideanSpace ℝ ι ↦
          mCLM (matCLE p.1) v + p.2) (𝓝 (0, x₀)) (𝓝 (mCLM (matCLE 0) v + x₀)) :=
        (((Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)).comp
          (matCLE.continuous.comp continuous_fst)).clm_apply
          continuous_const).continuousAt.tendsto.add continuous_snd.continuousAt.tendsto
      simpa using hev
  rwa [integral_const, MeasureTheory.probReal_univ, one_smul] at h_lim
omit [Fintype ι] in
private lemma tendsto_matCLE_symm_zero {α : Type*} {F : Filter α}
    {L : α → Matrix ι ι ℝ} (hL : Tendsto L F (𝓝 0)) :
    Tendsto (fun a ↦ matCLE.symm (L a)) F (𝓝 0) := by
  change Tendsto (⇑matCLE.symm ∘ L) F (𝓝 0)
  simpa only [map_zero] using (matCLE.symm.continuous.tendsto (0 : Matrix ι ι ℝ)).comp hL
/-- Small-window convergence `∂_x h(L, x) → ∇ f(x₀)` as `(L, x) → (0, x₀)`. -/
theorem tendsto_anisotropicSmoothGradX_nhds_zero [DecidableEq ι] {α : Type*} {F : Filter α}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_growth : HasSubquadraticExpGrowth f)
    (hgrad_growth : HasSubquadraticExpGrowth (fun y ↦ ‖∇ f y‖))
    {L : α → Matrix ι ι ℝ} {x : α → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι}
    (hL : Tendsto L F (𝓝 0)) (hx : Tendsto x F (𝓝 x₀)) :
    Tendsto (fun a ↦ anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f (L a)
      (x a)) F (𝓝 (∇ f x₀)) := by
  refine ((tendsto_integral_comp_affine_stdGaussian (hf.continuous_gradient (by norm_num))
    hgrad_growth x₀).comp ((tendsto_matCLE_symm_zero hL).prodMk_nhds hx)).congr fun a ↦ ?_
  dsimp only [Function.comp_apply]; rw [matCLE.apply_symm_apply]
  exact (anisotropicSmoothGradX_eq_integral_gradient hf hf_growth hgrad_growth (L a) (x a)).symm
/-- Small-window convergence `∇²_x h(L, x) → ∇² f(x₀)` as `(L, x) → (0, x₀)`. -/
theorem tendsto_hessianMatrix_anisotropicSmooth_nhds_zero [DecidableEq ι] {α : Type*}
    {F : Filter α} {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_growth : HasSubquadraticExpGrowth f)
    (hgrad_growth : HasSubquadraticExpGrowth (fun y ↦ ‖∇ f y‖))
    (hhess_growth : HasSubquadraticExpGrowth (fun y ↦ ‖fderiv ℝ (∇ f) y‖))
    {L : α → Matrix ι ι ℝ} {x : α → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι}
    (hL : Tendsto L F (𝓝 0)) (hx : Tendsto x F (𝓝 x₀)) :
    Tendsto (fun a ↦ Optimization.hessianMatrix (fun y ↦ anisotropicSmooth f (L a) y) (x a)) F
      (𝓝 (Optimization.hessianMatrix f x₀)) := by
  have hLz := tendsto_matCLE_symm_zero hL
  have hlim : ∀ j k, Tendsto (fun a ↦ ∫ v, Optimization.hessianMatrix f
      (mCLM (L a) v + x a) j k ∂stdGaussian (EuclideanSpace ℝ ι)) F
      (𝓝 (Optimization.hessianMatrix f x₀ j k)) := fun j k ↦ by
    have hg_cont : Continuous fun y ↦ Optimization.hessianMatrix f y j k := by
      have h2 : Continuous fun y ↦
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).comp
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
              (EuclideanSpace.single j (1 : ℝ)))) (fderiv ℝ (fderiv ℝ f) y) :=
        ContinuousLinearMap.continuous _ |>.comp
          ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv
            (by norm_num))
      simpa only [Optimization.hessianMatrix_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using h2
    have hg_growth : HasSubquadraticExpGrowth (fun y ↦ ‖Optimization.hessianMatrix f y j k‖) := by
      obtain ⟨C, hC, hCC⟩ := (hasSubquadraticExpGrowth_iff _).mp hhess_growth
      refine (hasSubquadraticExpGrowth_iff _).mpr ⟨C, hC, fun y ↦ ?_⟩
      have hff := ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        (by norm_num)).differentiableAt (x := y)
      rw [abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
        Optimization.hessianMatrix_eq_fderiv_gradient hff j k, ← Real.norm_eq_abs]
      have hb := (PiLp.norm_apply_le (fderiv ℝ (∇ f) y (EuclideanSpace.single j (1 : ℝ))) k).trans
        ((fderiv ℝ (∇ f) y).le_opNorm (EuclideanSpace.single j (1 : ℝ)))
      rw [show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by simp, mul_one] at hb
      have hCy := hCC y; rw [abs_of_nonneg (norm_nonneg _)] at hCy; exact hb.trans hCy
    refine ((tendsto_integral_comp_affine_stdGaussian hg_cont hg_growth x₀).comp
      (hLz.prodMk_nhds hx)).congr fun a ↦ ?_
    dsimp only [Function.comp_apply]; rw [matCLE.apply_symm_apply]
  have hcont_of : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hpi : Tendsto (fun a (j k : ι) ↦
      Optimization.hessianMatrix (fun y ↦ anisotropicSmooth f (L a) y) (x a) j k)
      F (𝓝 (fun j k ↦ Optimization.hessianMatrix f x₀ j k)) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦ (hlim j k).congr fun a ↦ by
      rw [hessianMatrix_anisotropicSmooth_eq_integral_hessian hf hf_growth hgrad_growth
        hhess_growth]; rfl
  exact (hcont_of.continuousAt.tendsto.comp hpi).congr fun _ ↦ rfl
/-- Small-window asymptotic limit of DAS fixed points (`sec: DAS_growth`, corrected from `λ²` to
`λ`): as `L → 0` and `x → x₀` along a non-trivial filter of fixed points, `∇ f(x₀) = 0` and
`-(λ (L Lᵀ)⁻¹) → ∇² f(x₀)`. -/
theorem fixedPoint_smallWindow_limit [DecidableEq ι] {α : Type*} {F : Filter α} [F.NeBot]
    {f : EuclideanSpace ℝ ι → ℝ} {αL αx : ℝ} (hαL : αL ≠ 0) (hαx : αx ≠ 0)
    (hf : ContDiff ℝ 2 f) (hf_growth : HasSubquadraticExpGrowth f)
    (hgrad_growth : HasSubquadraticExpGrowth (fun y ↦ ‖∇ f y‖))
    (hhess_growth : HasSubquadraticExpGrowth (fun y ↦ ‖fderiv ℝ (∇ f) y‖))
    {lam : α → ℝ} {L : α → Matrix ι ι ℝ} {x : α → EuclideanSpace ℝ ι} {x₀ : EuclideanSpace ℝ ι}
    (hL : Tendsto L F (𝓝 0)) (hx : Tendsto x F (𝓝 x₀)) (hfp : ∀ᶠ a in F, (L a).det ≠ 0 ∧
      IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ ι)) f αL αx (lam a) (L a) (x a)) :
    ∇ f x₀ = 0 ∧
      Tendsto (fun a ↦ -(lam a • (L a * (L a)ᵀ)⁻¹)) F (𝓝 (Optimization.hessianMatrix f x₀)) := by
  have hchar := hfp.mono fun a ⟨hdet, ha⟩ ↦ (isDASFixedPoint_iff_hessian_eq
    hf.continuous.measurable hf_growth hαL hαx (lam a) hdet (x a)).mp ha
  exact ⟨tendsto_nhds_unique (tendsto_anisotropicSmoothGradX_nhds_zero (hf.of_le (by norm_num))
      hf_growth hgrad_growth hL hx) (tendsto_const_nhds.congr' (hchar.mono fun a ha ↦ ha.2.symm)),
    (tendsto_hessianMatrix_anisotropicSmooth_nhds_zero hf hf_growth hgrad_growth hhess_growth
      hL hx).congr' (hchar.mono fun a ha ↦ ha.1.symm)⟩
end SmallWindowLimit
section CriticalPoints
/-- Coordinatewise monotonicity critical-point lemma (`eq: convex_dhdx`): if `(∇ f y) i ≥ 0`
everywhere and `∂_x h(L, x) i = 0`, then `(∇ f x) i = 0`. -/
theorem grad_coord_eq_zero_of_anisotropicSmoothGradX_eq_zero_of_nonneg [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) (hf_growth : HasSubquadraticExpGrowth f)
    (hgrad_growth : HasSubquadraticExpGrowth (fun y ↦ ‖∇ f y‖)) (L : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) (hnn : ∀ y, 0 ≤ (∇ f y) i)
    (hzero : (anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x) i = 0) :
    (∇ f x) i = 0 := by
  have hgrad_cont : Continuous (∇ f) := hf.continuous_gradient (by norm_num)
  have hgrad_int := integrable_comp_affine_stdGaussian_of_cont hgrad_cont hgrad_growth L x
  have h0 : ∫ v, stdGaussianDensity (EuclideanSpace ℝ ι) v * (∇ f (mCLM L v + x)) i = 0 := by
    rw [← show ∫ v, (∇ f (mCLM L v + x)) i ∂stdGaussian (EuclideanSpace ℝ ι) =
          ∫ v, stdGaussianDensity (EuclideanSpace ℝ ι) v * (∇ f (mCLM L v + x)) i from by
        rw [integral_stdGaussian_eq_volume_integral]; rfl,
      show (∫ v, (∇ f (mCLM L v + x)).ofLp i ∂stdGaussian (EuclideanSpace ℝ ι)) =
          (∫ v, ∇ f (mCLM L v + x) ∂stdGaussian (EuclideanSpace ℝ ι)).ofLp i from
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hgrad_int,
      ← anisotropicSmoothGradX_eq_integral_gradient hf hf_growth hgrad_growth L x]; exact hzero
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun v ↦ mul_nonneg
    (stdGaussianDensity_nonneg _ v) (hnn _)) (integrable_mul_stdGaussianDensity_of_stdGaussian
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hgrad_int))).mp h0
  have hfun0 : (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ ι) v * (∇ f (mCLM L v + x)) i) 0 =
      0 := congrFun ((Continuous.ae_eq_iff_eq volume
    ((continuous_stdGaussianDensity _).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hgrad_cont).comp
        ((mCLM L).continuous.add continuous_const))) continuous_const).mp hae) 0
  dsimp only at hfun0; rw [map_zero, zero_add] at hfun0
  exact (mul_eq_zero.mp hfun0).resolve_left (stdGaussianDensity_pos _ 0).ne'
/-- Dual nonpositive version of `grad_coord_eq_zero_of_anisotropicSmoothGradX_eq_zero_of_nonneg`. -/
theorem grad_coord_eq_zero_of_anisotropicSmoothGradX_eq_zero_of_nonpos [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f) (hf_growth : HasSubquadraticExpGrowth f)
    (hgrad_growth : HasSubquadraticExpGrowth (fun y ↦ ‖∇ f y‖)) (L : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) (hnp : ∀ y, (∇ f y) i ≤ 0)
    (hzero : (anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x) i = 0) :
    (∇ f x) i = 0 := by
  let g : EuclideanSpace ℝ ι → ℝ := fun y ↦ -f y
  have hgn : HasSubquadraticExpGrowth g := by
    simpa only [g, hasSubquadraticExpGrowth_iff, abs_neg] using hf_growth
  have hgrad_neg : ∀ y, ∇ g y = -∇ f y := fun y ↦ by
    rw [show g = -f from rfl]; exact TauCeti.gradient_neg
  have hggrad : HasSubquadraticExpGrowth (fun y ↦ ‖∇ g y‖) := by
    obtain ⟨C, hC, hCC⟩ := (hasSubquadraticExpGrowth_iff _).mp hgrad_growth
    exact (hasSubquadraticExpGrowth_iff _).mpr ⟨C, hC, fun y ↦ by simpa [hgrad_neg] using hCC y⟩
  have hsm_neg : anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) g L x =
      -anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x := by
    rw [anisotropicSmoothGradX_eq_integral_gradient hf.neg hgn hggrad,
      anisotropicSmoothGradX_eq_integral_gradient hf hf_growth hgrad_growth]
    change ∫ v, ∇ g (mCLM L v + x) ∂stdGaussian (EuclideanSpace ℝ ι) = _
    simp_rw [hgrad_neg, integral_neg]
  have hres := grad_coord_eq_zero_of_anisotropicSmoothGradX_eq_zero_of_nonneg
    hf.neg hgn hggrad L x i
    (fun y ↦ by change 0 ≤ (∇ g y) i; rw [hgrad_neg, PiLp.neg_apply]; exact neg_nonneg.mpr (hnp y))
    (by change (anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) g L x) i = 0
        rw [hsm_neg, PiLp.neg_apply, hzero, neg_zero])
  change (∇ g x) i = 0 at hres; rw [hgrad_neg, PiLp.neg_apply, neg_eq_zero] at hres; exact hres
/-- Vanishing of the smoothed spatial gradient at the center of an even function (`L.det ≠ 0`,
measurable `f` of subquadratic exponential growth). -/
theorem anisotropicSmoothGradX_eq_zero_of_even_center [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f)
    {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (xBar : EuclideanSpace ℝ ι)
    (heven : ∀ y, f (xBar + y) = f (xBar - y)) :
    anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f L xBar = 0 := by
  let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ anisotropicSmooth f L y
  have hsym : (fun y ↦ φ ((2 : ℝ) • xBar - y)) = φ := funext fun y ↦ by
    dsimp only [φ]; rw [anisotropicSmooth_apply, anisotropicSmooth_apply,
      ← MeasureTheory.integral_neg_eq_self _ volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp_rw [stdGaussianDensity_neg]; congr 1
    rw [show mCLM L (-v) + ((2 : ℝ) • xBar - y) = xBar - (mCLM L v + y - xBar) by
        rw [map_neg, two_smul]; abel,
      ← heven, show xBar + (mCLM L v + y - xBar) = mCLM L v + y by abel]
  have hdiff : DifferentiableAt ℝ φ xBar :=
    (hasGradientAt_anisotropicSmooth_x hf_meas hf_growth hL xBar).differentiableAt
  have hrefl : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (2 : ℝ) • xBar - y)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) xBar :=
    (hasFDerivAt_const _ xBar).sub (hasFDerivAt_id xBar) |>.congr_fderiv (by ext w; simp)
  have h2x : (2 : ℝ) • xBar - xBar = xBar := by rw [two_smul, add_sub_cancel_right]
  have hcomp := ((h2x ▸ hdiff.hasFDerivAt).comp xBar hrefl).fderiv
  change fderiv ℝ (fun y ↦ φ ((2 : ℝ) • xBar - y)) xBar = _ at hcomp
  rw [hsym] at hcomp
  have hfd : fderiv ℝ φ xBar = 0 := by
    ext w; have hw := DFunLike.congr_fun hcomp w
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, h2x] at hw
    rw [map_neg] at hw; rw [zero_apply]; linarith
  rw [anisotropicSmoothGradX_apply, ← anisotropicSmooth_def]
  change ∇ φ xBar = 0; simp [gradient, hfd]

end CriticalPoints

end

end Papers.arxiv_2405_01731
