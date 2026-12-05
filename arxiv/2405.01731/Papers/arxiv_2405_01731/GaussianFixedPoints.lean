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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2405_01731.FixedPoints

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian-Objective Fixed Points and Eigenvalue Alignment (`arXiv:2405.01731`)

Exact Gaussian convolution, critical-point uniqueness, Hessian calculation at `x = xBar`,
proportional inverse-Hessian alignment, eigenvalue-ratio invariance at arbitrary window size,
and existence of fixed points for the Gaussian test objective from Appendix A.5 (`sec: fGaussian`)
of *Dynamic Anisotropic Smoothing for Noisy Derivative-Free Optimization* (Reifenstein, Leleu,
Yamamoto, `arXiv:2405.01731v1`), proved under standard Lean axioms.
-/

namespace Papers.arxiv_2405_01731

open MeasureTheory NonsmoothOptimization ProbabilityTheory Optimization
open scoped Matrix Gradient InnerProductSpace

public section

local notation "mCLM" => Matrix.toEuclideanCLM (𝕜 := ℝ)

variable {ι : Type*} [Fintype ι]

section GaussianObjective

private lemma det_inv_ne_zero [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : A⁻¹.det ≠ 0 :=
  by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA

private lemma mCLM_inv_mul_self [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (v : EuclideanSpace ℝ ι) : mCLM L⁻¹ (mCLM L v) = v := by
  have ha := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (det_inv_ne_zero hL) v
  rwa [Matrix.nonsing_inv_nonsing_inv L (isUnit_iff_ne_zero.mpr hL)] at ha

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

private lemma integral_multivariateGaussianPDFReal [DecidableEq ι] (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ v, TauCeti.Probability.multivariateGaussianPDFReal m S v = 1 := by
  have : IsProbabilityMeasure (multivariateGaussian m S) :=
    ProbabilityTheory.IsGaussian.toIsProbabilityMeasure (μ := multivariateGaussian m S)
  have h_eq := MeasureTheory.integral_toReal (μ := volume)
    (TauCeti.Probability.measurable_multivariateGaussianPDF m S).aemeasurable
    (Filter.Eventually.of_forall fun v ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top m S v)
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at h_eq
  rw [h_eq, ← MeasureTheory.setLIntegral_univ,
    ← MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    measure_univ, ENNReal.toReal_one]

private lemma inner_mCLM_left [DecidableEq ι] (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪mCLM A x, y⟫_ℝ = ⟪x, mCLM Aᵀ y⟫_ℝ := by
  have hadj : (mCLM A).adjoint = mCLM Aᵀ := by rw [Matrix.adjoint_toEuclideanCLM]; rfl
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

private lemma inner_mCLM_mCLM [DecidableEq ι] (A B : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪mCLM A x, mCLM B y⟫_ℝ = ⟪x, mCLM (Aᵀ * B) y⟫_ℝ := by rw [inner_mCLM_left, ← mCLM_mul_apply]

private lemma inner_conj_mul [DecidableEq ι] (M B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, mCLM (Mᵀ * B * M) v⟫_ℝ = ⟪mCLM M v, mCLM B (mCLM M v)⟫_ℝ := by
  rw [Matrix.mul_assoc, ← inner_mCLM_mCLM M (B * M), mCLM_mul_apply]

private lemma smul_mCLM_inner [DecidableEq ι] (c : ℝ) (X : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : ⟪v, mCLM (c • X) v⟫_ℝ = c * ⟪v, mCLM X v⟫_ℝ := by
  rw [map_smul, smul_apply, inner_smul_right]

private lemma posDef_inner_pos [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) : 0 < ⟪y, mCLM A y⟫_ℝ :=
  by simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply, dotProduct_comm]
    using hA.dotProduct_mulVec_pos (fun h ↦ hy (PiLp.ext fun i ↦ congrFun h i))

private lemma posDef_one_add_mul_transpose [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    (1 + Q * Qᵀ).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose Q)

private lemma posDef_one_add_transpose_mul [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    (1 + Qᵀ * Q).PosDef :=
  Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self Q)

private lemma symm_conj_inv_mul [DecidableEq ι] (M L : Matrix ι ι ℝ) :
    (Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M)ᵀ =
      Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M := by
  have hBinvT : ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ᵀ =
      ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_one_add_mul_transpose (M * L)).inv.isHermitian.eq
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hBinvT,
    ← Matrix.mul_assoc]

private lemma conjTranspose_mul_self_inv [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) :
    (Mᵀ * M)⁻¹ = M⁻¹ * M⁻¹ᵀ := Matrix.inv_eq_right_inv (by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M M⁻¹ M⁻¹ᵀ,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), Matrix.one_mul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM), Matrix.transpose_one])

private lemma gaussianObjective_measurable [DecidableEq ι] (M : Matrix ι ι ℝ)
    (xBar : EuclideanSpace ℝ ι) : Measurable (gaussianObjective M xBar) :=
  gaussianObjective_def M xBar ▸ ((continuous_stdGaussianDensity _).comp
    ((mCLM M).continuous.comp (continuous_id.sub continuous_const))).measurable

private lemma gaussianObjective_growth [DecidableEq ι] (M : Matrix ι ι ℝ)
    (xBar : EuclideanSpace ℝ ι) : HasSubquadraticExpGrowth (gaussianObjective M xBar) :=
  HasSubquadraticExpGrowth.of_bounded (M := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) fun y ↦ by
    rw [gaussianObjective_apply, abs_of_nonneg (stdGaussianDensity_nonneg _ _),
      stdGaussianDensity_apply, finrank_euclideanSpace]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

/-- Exact closed-form Gaussian convolution for the Gaussian objective (`sec: fGaussian`). -/
theorem anisotropicSmooth_gaussianObjective [DecidableEq ι]
    (M L : Matrix ι ι ℝ) (xBar x : EuclideanSpace ℝ ι) :
    anisotropicSmooth (gaussianObjective M xBar) L x =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        ((1 : Matrix ι ι ℝ) + (M * L)ᵀ * (M * L)).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2 : ℝ) *
          ⟪x - xBar, Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M) (x - xBar)⟫_ℝ) := by
  let d := x - xBar; let Q := M * L
  let B : Matrix ι ι ℝ := 1 + Q * Qᵀ; let C : Matrix ι ι ℝ := 1 + Qᵀ * Q
  have hC_pos : C.PosDef := posDef_one_add_transpose_mul Q
  have hC_det_pos : 0 < C.det := hC_pos.det_pos
  have hCC : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC_det_pos.ne')
  have hB_inv : B⁻¹ = 1 - Q * C⁻¹ * Qᵀ := Matrix.inv_eq_right_inv (by
    calc B * (1 - Q * C⁻¹ * Qᵀ) = 1 + Q * (1 - C * C⁻¹) * Qᵀ := by simp only [B, C]; noncomm_ring
      _ = 1 := by rw [hCC, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero])
  let μ₀ : EuclideanSpace ℝ ι := -mCLM (C⁻¹ * Qᵀ * M) d
  have hquad : ∀ v : EuclideanSpace ℝ ι, ‖v‖ ^ 2 + ‖mCLM Q v + mCLM M d‖ ^ 2 =
      ⟪v - μ₀, mCLM C (v - μ₀)⟫_ℝ + ⟪d, mCLM (Mᵀ * B⁻¹ * M) d⟫_ℝ := fun v ↦ by
    have hCμ : mCLM C μ₀ = -mCLM (Qᵀ * M) d := by
      simp only [μ₀, map_neg, ← mCLM_mul_apply, ← Matrix.mul_assoc, hCC, Matrix.one_mul]
    have hμCμ : ⟪μ₀, mCLM C μ₀⟫_ℝ = ⟪d, mCLM (Mᵀ * (Q * C⁻¹ * Qᵀ) * M) d⟫_ℝ := by
      rw [hCμ]; simp only [μ₀, inner_neg_left, inner_neg_right, neg_neg, inner_mCLM_mCLM]
      simp [Matrix.transpose_mul, show C⁻¹ᵀ = C⁻¹ from by simpa using hC_pos.inv.isHermitian.eq,
        Matrix.mul_assoc]
    have hdd : ⟪d, mCLM (Mᵀ * (Q * C⁻¹ * Qᵀ) * M) d⟫_ℝ + ⟪d, mCLM (Mᵀ * B⁻¹ * M) d⟫_ℝ =
        ⟪mCLM M d, mCLM M d⟫_ℝ := by
      rw [← inner_add_right, ← add_apply, ← map_add, ← Matrix.add_mul, ← Matrix.mul_add, hB_inv,
        add_sub_cancel, Matrix.mul_one, ← inner_mCLM_mCLM]
    have hQQ : ⟪v, mCLM C v⟫_ℝ = ⟪v, v⟫_ℝ + ⟪mCLM Q v, mCLM Q v⟫_ℝ := by
      rw [inner_mCLM_mCLM Q Q v v]; dsimp only [C]
      rw [map_add, add_apply, show mCLM (1 : Matrix ι ι ℝ) v = v by simp,
        inner_add_right, real_inner_self_eq_norm_sq]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, map_sub (mCLM C) v μ₀, inner_sub_left, inner_sub_right,
      inner_sub_right, show ⟪mCLM M d, mCLM Q v⟫_ℝ = ⟪mCLM Q v, mCLM M d⟫_ℝ from
        real_inner_comm _ _, show ⟪μ₀, mCLM C v⟫_ℝ = ⟪v, mCLM C μ₀⟫_ℝ by
        rw [real_inner_comm, inner_mCLM_left,
          show Cᵀ = C from by simpa using hC_pos.isHermitian.eq],
      hμCμ, hCμ, hQQ, inner_mCLM_mCLM Q M v d, inner_neg_right]; linarith [hdd]
  let α := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2 : ℝ) * ⟪d, mCLM (Mᵀ * B⁻¹ * M) d⟫_ℝ)
  have hint_eq : ∀ v : EuclideanSpace ℝ ι,
      stdGaussianDensity (EuclideanSpace ℝ ι) v * gaussianObjective M xBar (mCLM L v + x) =
        α * TauCeti.Probability.multivariateGaussianPDFReal μ₀ C⁻¹ v := fun v ↦ by
    have hgauss : gaussianObjective M xBar (mCLM L v + x) =
        stdGaussianDensity (EuclideanSpace ℝ ι) (mCLM Q v + mCLM M d) := by
      rw [gaussianObjective_apply, show mCLM L v + x - xBar = mCLM L v + d by dsimp [d]; abel,
        map_add]; congr 1; rw [← mCLM_mul_apply]
    have hdet_mul : (C⁻¹).det ^ (-(1 : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
        ← Real.mul_rpow (inv_nonneg.mpr hC_det_pos.le) hC_det_pos.le,
        inv_mul_cancel₀ hC_det_pos.ne', Real.one_rpow]
    rw [hgauss, stdGaussianDensity_apply, stdGaussianDensity_apply, finrank_euclideanSpace,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only; rw [Matrix.nonsing_inv_nonsing_inv C (isUnit_iff_ne_zero.mpr hC_det_pos.ne'),
      ← Matrix.toEuclideanCLM_apply (ι := ι) (𝕜 := ℝ) C (v - μ₀),
      show (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖v‖ ^ 2 / 2) * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            Real.exp (-‖mCLM Q v + mCLM M d‖ ^ 2 / 2)) =
        ((C⁻¹).det ^ (-(1 : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)) * ((2 * Real.pi) ^
          (-(Fintype.card ι : ℝ) / 2) * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-((‖v‖ ^ 2 + ‖mCLM Q v + mCLM M d‖ ^ 2) / 2))) by
        rw [hdet_mul, one_mul, mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring,
      hquad v, show -((⟪v - μ₀, mCLM C (v - μ₀)⟫_ℝ + ⟪d, mCLM (Mᵀ * B⁻¹ * M) d⟫_ℝ) / 2) =
        -(1 / 2 : ℝ) * ⟪d, mCLM (Mᵀ * B⁻¹ * M) d⟫_ℝ + -⟪v - μ₀, mCLM C (v - μ₀)⟫_ℝ / 2 by ring,
      Real.exp_add]; dsimp only [α]; ring
  rw [anisotropicSmooth_apply]
  simp_rw [hint_eq, integral_const_mul, integral_multivariateGaussianPDFReal μ₀ hC_pos.inv, mul_one]
  dsimp only [α, B, C, Q, d]

private lemma hasFDerivAt_anisotropicSmooth_gaussianObjective [DecidableEq ι]
    (M L : Matrix ι ι ℝ) (xBar x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ anisotropicSmooth (gaussianObjective M xBar) L y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (-(anisotropicSmooth (gaussianObjective M xBar) L x) •
          mCLM (Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M) (x - xBar))) x := by
  let P := Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M
  let α := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    ((1 : Matrix ι ι ℝ) + (M * L)ᵀ * (M * L)).det ^ (-(1 : ℝ) / 2)
  have hfun : (fun y ↦ anisotropicSmooth (gaussianObjective M xBar) L y) =
      fun y ↦ α * Real.exp (-(1 / 2 : ℝ) * ⟪y - xBar, mCLM P (y - xBar)⟫_ℝ) :=
    funext fun y ↦ anisotropicSmooth_gaussianObjective M L xBar y
  rw [hfun]
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - xBar)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
    ((hasFDerivAt_id x).sub_const xBar).congr_fderiv (by ext w; simp)
  have hquad_deriv : HasFDerivAt (fun y ↦ ⟪y - xBar, mCLM P (y - xBar)⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (mCLM P (x - xBar))) x := by
    refine (hsub.inner ℝ ((mCLM P).hasFDerivAt.comp x hsub)).congr_fderiv ?_
    ext w; simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    rw [show ⟪x - xBar, mCLM P w⟫_ℝ = ⟪mCLM P w, x - xBar⟫_ℝ from real_inner_comm _ _,
      inner_mCLM_left, symm_conj_inv_mul M L,
      show ⟪w, mCLM P (x - xBar)⟫_ℝ = ⟪mCLM P (x - xBar), w⟫_ℝ from real_inner_comm _ _]; ring
  refine (((Real.hasDerivAt_exp _).comp_hasFDerivAt x
    (hquad_deriv.const_mul (-(1 / 2 : ℝ)))).const_mul α).congr_fderiv ?_
  ext w; simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_smul_left, RCLike.conj_to_real]
  rw [show anisotropicSmooth (gaussianObjective M xBar) L x =
      α * Real.exp (-(1 / 2 : ℝ) * ⟪x - xBar, mCLM P (x - xBar)⟫_ℝ) from congrFun hfun x]
  dsimp only [P]
  generalize Real.exp (-(1 / 2 : ℝ) * ⟪x - xBar, mCLM _ (x - xBar)⟫_ℝ) = e
  generalize ⟪mCLM _ (x - xBar), w⟫_ℝ = ip; ring

/-- Exact smoothed spatial gradient of the Gaussian objective (valid for all `M, L`). -/
theorem anisotropicSmoothGradX_gaussianObjective [DecidableEq ι]
    (M L : Matrix ι ι ℝ) (xBar x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) (gaussianObjective M xBar)
        L x =
      -(anisotropicSmooth (gaussianObjective M xBar) L x) • Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M) (x - xBar) := by
  rw [anisotropicSmoothGradX_apply, ← anisotropicSmooth_def]
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_anisotropicSmooth_gaussianObjective M L xBar x)).gradient

/-- Critical-point uniqueness for the smoothed Gaussian objective (`sec: fGaussian`): when
`M.det ≠ 0`, `∂_x h(L, x) = 0` iff `x = xBar` (for any window matrix `L`). -/
theorem gaussianObjective_anisotropicSmoothGradX_eq_zero_iff [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) (L : Matrix ι ι ℝ) (xBar x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) (gaussianObjective M xBar)
      L x = 0 ↔ x = xBar := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [anisotropicSmoothGradX_gaussianObjective]; simp⟩
  rw [anisotropicSmoothGradX_gaussianObjective] at h; by_contra hne
  have hMx : mCLM M (x - xBar) ≠ 0 := fun hm ↦ sub_ne_zero.mpr hne (by
    have h1 := congrArg (mCLM M⁻¹) hm; rwa [map_zero, mCLM_inv_mul_self hM] at h1)
  have hCdet : 0 < ((1 : Matrix ι ι ℝ) + (M * L)ᵀ * (M * L)).det :=
    (posDef_one_add_transpose_mul (M * L)).det_pos
  have hα : 0 < anisotropicSmooth (gaussianObjective M xBar) L x := by
    rw [anisotropicSmooth_gaussianObjective]; positivity
  have hinn := congrArg (⟪x - xBar, ·⟫_ℝ) h
  rw [inner_zero_right, inner_smul_right, neg_mul, neg_eq_zero, mul_eq_zero] at hinn
  have hpos : 0 < ⟪x - xBar, mCLM (Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M)
      (x - xBar)⟫_ℝ := by
    rw [inner_conj_mul]; exact posDef_inner_pos (posDef_one_add_mul_transpose (M * L)).inv hMx
  exact hpos.ne' (hinn.resolve_left hα.ne')

/-- Exact Hessian at `x = xBar` for the smoothed Gaussian objective (`sec: fGaussian`). -/
theorem hessianMatrix_anisotropicSmooth_gaussianObjective_center [DecidableEq ι]
    (M L : Matrix ι ι ℝ) (xBar : EuclideanSpace ℝ ι) :
    Optimization.hessianMatrix (fun y ↦ anisotropicSmooth (gaussianObjective M xBar) L y) xBar =
      -(((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          ((1 : Matrix ι ι ℝ) + (M * L)ᵀ * (M * L)).det ^ (-(1 : ℝ) / 2)) •
        (Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M)) := by
  let P := Mᵀ * ((1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ)⁻¹ * M
  let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ anisotropicSmooth (gaussianObjective M xBar) L y
  have hgrad_eq : ∇ φ = fun y ↦ -(φ y) • mCLM P (y - xBar) := funext fun y ↦ by
    have h := anisotropicSmoothGradX_gaussianObjective M L xBar y
    rwa [anisotropicSmoothGradX_apply, ← anisotropicSmooth_def] at h
  have hgradDeriv : HasFDerivAt (∇ φ) ((-(φ xBar)) • mCLM P) xBar := by
    rw [hgrad_eq]
    refine ((hasFDerivAt_anisotropicSmooth_gaussianObjective M L xBar xBar).neg.smul
      ((mCLM P).hasFDerivAt.comp xBar ((hasFDerivAt_id xBar).sub_const xBar))).congr_fderiv ?_
    ext w i; simp [φ, sub_self]
  have hφx : φ xBar = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      ((1 : Matrix ι ι ℝ) + (M * L)ᵀ * (M * L)).det ^ (-(1 : ℝ) / 2) := by
    dsimp only [φ]; rw [anisotropicSmooth_gaussianObjective]; simp
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient
      (differentiableAt_fderiv_of_gradient hgradDeriv.differentiableAt) j k,
    hgradDeriv.fderiv, hφx, neg_smul, neg_apply, smul_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, show (mCLM P (EuclideanSpace.single j (1 : ℝ))).ofLp k = P k j by
      rw [Matrix.toEuclideanCLM_apply_apply]; simp,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ← Matrix.transpose_apply P j k,
    symm_conj_inv_mul M L]

/-- Fixed-point alignment for the Gaussian objective (`sec: fGaussian`,
`eq: fixed_points_Gaussian`): any invertible fixed point satisfies `x = xBar`, `0 < lam < α`, and
`L * Lᵀ = s • (Mᵀ * M)⁻¹`, `(L * Lᵀ)⁻¹ = s⁻¹ • (Mᵀ * M)` for some `s > 0`. -/
theorem dasFixedPoint_gaussianObjective_proportional [DecidableEq ι] [Nonempty ι]
    {αL αx : ℝ} (hαL : αL ≠ 0) (hαx : αx ≠ 0) {lam : ℝ} {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) {xBar x : EuclideanSpace ℝ ι}
    (hfp : IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ ι)) (gaussianObjective M xBar)
      αL αx lam L x) :
    x = xBar ∧ 0 < lam ∧
      lam < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        ((1 : Matrix ι ι ℝ) + (M * L)ᵀ * (M * L)).det ^ (-(1 : ℝ) / 2) ∧
      ∃ s : ℝ, 0 < s ∧ L * Lᵀ = s • (Mᵀ * M)⁻¹ ∧ (L * Lᵀ)⁻¹ = s⁻¹ • (Mᵀ * M) := by
  obtain ⟨hH, hg0⟩ := (isDASFixedPoint_iff_hessian_eq (gaussianObjective_measurable M xBar)
    (gaussianObjective_growth M xBar) hαL hαx lam hL x).mp hfp
  have hx := (gaussianObjective_anisotropicSmoothGradX_eq_zero_iff hM L xBar x).mp hg0; subst hx
  rw [hessianMatrix_anisotropicSmooth_gaussianObjective_center] at hH
  let B := (1 : Matrix ι ι ℝ) + (M * L) * (M * L)ᵀ
  let C := (1 : Matrix ι ι ℝ) + (M * L)ᵀ * (M * L)
  let α := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)
  let S := L * Lᵀ; let A := Mᵀ * M; let P := Mᵀ * B⁻¹ * M
  have hH' : lam • S⁻¹ = α • P := neg_inj.mp hH
  have hS_pos : S.PosDef := Matrix.posDef_mul_transpose_of_isUnit_det (isUnit_iff_ne_zero.mpr hL)
  have hA_pos : A.PosDef := Matrix.posDef_transpose_mul_of_isUnit_det (isUnit_iff_ne_zero.mpr hM)
  have hB_pos : B.PosDef := posDef_one_add_mul_transpose (M * L)
  have hC_det : 0 < C.det := (posDef_one_add_transpose_mul (M * L)).det_pos
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hPA : P * (A⁻¹ + S) = 1 := by
    have hMM := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
    have hMT : Mᵀ * M⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
        Matrix.transpose_one]
    calc P * (A⁻¹ + S) = Mᵀ * B⁻¹ * (M * (M⁻¹ * M⁻¹ᵀ) + M * (L * Lᵀ)) := by
          rw [conjTranspose_mul_self_inv hM]; simp only [P, S, Matrix.mul_add, Matrix.mul_assoc]
      _ = Mᵀ * (B⁻¹ * B) * M⁻¹ᵀ := by
          rw [← Matrix.mul_assoc M M⁻¹ M⁻¹ᵀ, hMM, Matrix.one_mul]
          simp only [B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.transpose_mul,
            Matrix.mul_assoc, hMT]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_pos.det_pos.ne'), Matrix.mul_one,
            hMT]
  have h_eq : (α - lam) • S = lam • A⁻¹ := by
    have h1 := congrArg (fun X ↦ S * X * (A⁻¹ + S)) hH'
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_pos.det_pos.ne'), Matrix.one_mul,
      hPA, Matrix.mul_one] at h1
    rw [smul_add] at h1; rw [sub_smul]; exact (eq_sub_of_add_eq h1).symm
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ 1)
  have hv : v ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h) (Classical.arbitrary ι))
  have hv_m : mCLM M v ≠ 0 := fun h ↦ hv (by
    have h1 := congrArg (mCLM M⁻¹) h; rwa [map_zero, mCLM_inv_mul_self hM] at h1)
  have hP_pos : 0 < ⟪v, mCLM P v⟫_ℝ := by
    dsimp only [P]; rw [inner_conj_mul]; exact posDef_inner_pos hB_pos.inv hv_m
  have hlam_pos : 0 < lam := (mul_pos_iff_of_pos_right (posDef_inner_pos hS_pos.inv hv)).mp
    ((by simpa only [smul_mCLM_inner] using congrArg (fun X ↦ ⟪v, mCLM X v⟫_ℝ) hH' :
      lam * ⟪v, mCLM S⁻¹ v⟫_ℝ = α * ⟪v, mCLM P v⟫_ℝ).symm ▸ mul_pos hα_pos hP_pos)
  have hα_lam_pos : 0 < α - lam := (mul_pos_iff_of_pos_right (posDef_inner_pos hS_pos hv)).mp
    ((by simpa only [smul_mCLM_inner] using congrArg (fun X ↦ ⟪v, mCLM X v⟫_ℝ) h_eq :
      (α - lam) * ⟪v, mCLM S v⟫_ℝ = lam * ⟪v, mCLM A⁻¹ v⟫_ℝ).symm ▸
        mul_pos hlam_pos (posDef_inner_pos hA_pos.inv hv))
  let s := lam / (α - lam); have hs : 0 < s := div_pos hlam_pos hα_lam_pos
  have hS_smul : S = s • A⁻¹ := by
    have h1 := congrArg ((α - lam)⁻¹ • ·) h_eq
    rwa [smul_smul, inv_mul_cancel₀ hα_lam_pos.ne', one_smul, smul_smul, inv_mul_eq_div] at h1
  refine ⟨rfl, hlam_pos, sub_pos.mp hα_lam_pos, s, hs, hS_smul, ?_⟩
  change S⁻¹ = s⁻¹ • A; rw [hS_smul]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA_pos.det_pos.ne')]

/-- Exact eigenvalue-ratio invariance at every Gaussian-objective DAS fixed point (`sec: fGaussian`,
Figure `fig: convergenceLverified`). -/
theorem dasFixedPoint_gaussianObjective_eigenvalue_ratios [DecidableEq ι] [Nonempty ι]
    {αL αx : ℝ} (hαL : αL ≠ 0) (hαx : αx ≠ 0) {lam : ℝ} {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) {xBar x : EuclideanSpace ℝ ι}
    (hfp : IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ ι)) (gaussianObjective M xBar)
      αL αx lam L x) :
    let hSinv : ((L * Lᵀ)⁻¹).IsHermitian :=
      ((Matrix.posDef_mul_transpose_of_isUnit_det (isUnit_iff_ne_zero.mpr hL)).inv).isHermitian
    let hA : (Mᵀ * M).IsHermitian :=
      (Matrix.posDef_transpose_mul_of_isUnit_det (isUnit_iff_ne_zero.mpr hM)).isHermitian
    (∀ i j : Fin (Fintype.card ι),
      hSinv.eigenvalues₀ i / hSinv.eigenvalues₀ j = hA.eigenvalues₀ i / hA.eigenvalues₀ j) ∧
    hSinv.maxEigenvalue / hSinv.minEigenvalue = hA.maxEigenvalue / hA.minEigenvalue := by
  obtain ⟨_, _, _, s, hs, _, hSinv_eq⟩ :=
    dasFixedPoint_gaussianObjective_proportional hαL hαx hL hM hfp
  intro hSinv hA
  have hcongr : ∀ k {B : Matrix ι ι ℝ} (hB : B.IsHermitian), B = s⁻¹ • (Mᵀ * M) →
      hB.eigenvalues₀ k = (hA.smul (IsSelfAdjoint.all s⁻¹)).eigenvalues₀ k := by
    intro k B hB hBeq; subst hBeq; rfl
  have heig : ∀ k, hSinv.eigenvalues₀ k = s⁻¹ * hA.eigenvalues₀ k := fun k ↦
    (hcongr k hSinv hSinv_eq).trans (Matrix.eigenvalues₀_smul_of_nonneg hA (inv_nonneg.mpr hs.le) k)
  have hratio : ∀ i j,
      hSinv.eigenvalues₀ i / hSinv.eigenvalues₀ j = hA.eigenvalues₀ i / hA.eigenvalues₀ j :=
    fun i j ↦ by rw [heig i, heig j, mul_div_mul_left _ _ (inv_ne_zero hs.ne')]
  refine ⟨hratio, ?_⟩
  rw [hSinv.maxEigenvalue_def, hA.maxEigenvalue_def, hSinv.minEigenvalue_eq_eigenvalues₀_last,
    hA.minEigenvalue_eq_eigenvalues₀_last]
  exact hratio _ _

/-- Existence of aligned DAS fixed points for Gaussian objectives (`sec: fGaussian`) for every
`0 < lam ≤ (2π)^{-D/2} 2^{-(D/2 + 1)}`. -/
theorem exists_dasFixedPoint_gaussianObjective [DecidableEq ι]
    {αL αx : ℝ} (hαL : αL ≠ 0) (hαx : αx ≠ 0) {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    (xBar : EuclideanSpace ℝ ι) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (2 : ℝ) ^ (-((Fintype.card ι : ℝ) / 2 + 1))) :
    ∃ L : Matrix ι ι ℝ, L.det ≠ 0 ∧
      IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ ι)) (gaussianObjective M xBar)
        αL αx lam L xBar := by
  let D : ℝ := (Fintype.card ι : ℝ)
  let g : ℝ → ℝ := fun s ↦ (2 * Real.pi) ^ (-D / 2) * s * (1 + s) ^ (-(D / 2 + 1))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := (continuousOn_const.mul continuousOn_id).mul
    ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by dsimp; linarith [hs.1]))
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = (2 * Real.pi) ^ (-D / 2) * (2 : ℝ) ^ (-(D / 2 + 1)) := by simp [g]; norm_num
  obtain ⟨s, ⟨hs0, _⟩, hgs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont
    ⟨hg0.symm ▸ hlam_pos.le, hg1.symm ▸ hlam_le⟩
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (fun h ↦ hlam_pos.ne' (by rw [← hgs, ← h, hg0]))
  let L := Real.sqrt s • M⁻¹
  have hL_det : L.det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr hs_pos).ne')
      (det_inv_ne_zero hM)
  refine ⟨L, hL_det, (isDASFixedPoint_iff_hessian_eq (gaussianObjective_measurable M xBar)
    (gaussianObjective_growth M xBar) hαL hαx lam hL_det xBar).mpr
    ⟨?_, (gaussianObjective_anisotropicSmoothGradX_eq_zero_iff hM L xBar xBar).mpr rfl⟩⟩
  have hML : M * L = Real.sqrt s • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)]
  have hML2 : (M * L)ᵀ * (M * L) = s • (1 : Matrix ι ι ℝ) := by
    rw [hML, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, Real.mul_self_sqrt hs_pos.le]
  have hML2' : (M * L) * (M * L)ᵀ = s • (1 : Matrix ι ι ℝ) := by
    rw [hML, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, Real.mul_self_sqrt hs_pos.le]
  have h1s_inv : ((1 + s) • (1 : Matrix ι ι ℝ))⁻¹ = (1 + s)⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul])
  have hLLt_inv : (L * Lᵀ)⁻¹ = s⁻¹ • (Mᵀ * M) := by
    rw [show L * Lᵀ = s • (Mᵀ * M)⁻¹ by rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt hs_pos.le, ← conjTranspose_mul_self_inv hM]]
    refine Matrix.inv_eq_right_inv ?_
    have hMdet : (Mᵀ * M).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hM hM
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet)]
  rw [hessianMatrix_anisotropicSmooth_gaussianObjective_center, hLLt_inv, hML2, hML2',
    show (1 : Matrix ι ι ℝ) + s • (1 : Matrix ι ι ℝ) = (1 + s) • (1 : Matrix ι ι ℝ) by
      rw [add_smul, one_smul],
    h1s_inv, Matrix.det_smul, Matrix.det_one, mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, smul_smul, smul_smul, neg_inj]
  congr 1; have h1s_pos : 0 < 1 + s := by positivity
  calc lam * s⁻¹ = g s * s⁻¹ := by rw [← hgs]
    _ = (2 * Real.pi) ^ (-D / 2) * (1 + s) ^ (-(D / 2 + 1)) := by
        dsimp [g]
        rw [mul_right_comm ((2 * Real.pi) ^ (-D / 2) * s), mul_assoc _ s s⁻¹,
          mul_inv_cancel₀ hs_pos.ne', mul_one]
    _ = (2 * Real.pi) ^ (-D / 2) * ((1 + s) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) * (1 + s)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1s_pos.le,
          show (Fintype.card ι : ℝ) * (-(1 : ℝ) / 2) = -D / 2 by dsimp [D]; ring,
          mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add h1s_pos,
          show -D / 2 + -1 = -(D / 2 + 1) by ring]

end GaussianObjective

end

end Papers.arxiv_2405_01731
