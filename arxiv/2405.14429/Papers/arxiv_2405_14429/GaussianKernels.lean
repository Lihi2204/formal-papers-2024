module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Philipp, Manuel Schaller, Karl
   Worthmann, Sebastian Peitz, Feliks Nüske, "Invariance of Gaussian RKHSs under Koopman
   operators of stochastic differential equations with constant matrix coefficients",
   arXiv:2405.14429, https://arxiv.org/abs/2405.14429. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Papers.arxiv_2405_14429.RKHSInclusion
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Multi-Dimensional Gaussian Kernels, Inclusion Characterizations, and Convolutions

This module formalizes multi-dimensional Gaussian kernels and reproducing kernel Hilbert spaces on
`EuclideanSpace ℝ n`, the exact Loewner-order characterization of inclusions between Gaussian
reproducing kernel Hilbert spaces, operator-order remarks for matrix squares, square roots, and
inverses, and the closed-form `L²(ℝ^d)` convolution integral of two Gaussian kernels in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2405_14429.gaussianKernel`, `Papers.arxiv_2405_14429.GaussianRKHS`,
  `Papers.arxiv_2405_14429.IsotropicGaussianRKHS`, `Papers.arxiv_2405_14429.gaussianKerFun`:
  multi-dimensional Gaussian kernels `k^C(x, y) = exp(-‖C⁻¹ (x - y)‖²)` on `EuclideanSpace ℝ n`,
  their reproducing kernel Hilbert spaces `ℍ_C`, and canonical feature vectors.
* `Papers.arxiv_2405_14429.gaussianRKHS_contEmbedded_iff`,
  `Papers.arxiv_2405_14429.gaussianRKHS_subset_iff`,
  `Papers.arxiv_2405_14429.kernelLoewnerLe_gaussianKernel_of_sq_ge`,
  `Papers.arxiv_2405_14429.gaussianInclusionCLM`: characterization `ℍ_{C₁} ↪ ℍ_{C₂} ↔ C₂² ≤ C₁²`
  with explicit norm bound `(det C₁ / det C₂)^{1/2}`.
* `Papers.arxiv_2405_14429.exists_posDef_le_and_not_sq_le_fin_two`,
  `Papers.arxiv_2405_14429.sqrt_le_sqrt_of_posDef_le`,
  `Papers.arxiv_2405_14429.inv_le_inv_of_posDef_le`: `2 × 2` counterexample to squaring
  monotonicity and operator monotonicity/antitonicity of square roots and inverses.
* `Papers.arxiv_2405_14429.integrable_gaussianKernel_mul`,
  `Papers.arxiv_2405_14429.integral_gaussianKernel_mul`: integrability and closed-form evaluation
  of the `L²(ℝ^d)` inner product of two Gaussian kernel sections.

## Source correspondence

* Section 2 notation (`main.tex`, lines 309–314):
  `gaussianKernel`, `GaussianRKHS`, `IsotropicGaussianRKHS`, `gaussianKerFun`.
* Section 3, Proposition 3.3 (`\label{p:inc_gen}`, lines 382–426):
  `gaussianRKHS_contEmbedded_iff`, `gaussianRKHS_subset_iff`,
  `kernelLoewnerLe_gaussianKernel_of_sq_ge`, `gaussianInclusionCLM`.
* Section 3, Remark 3.4 (lines 428–430):
  `exists_posDef_le_and_not_sq_le_fin_two`, `sqrt_le_sqrt_of_posDef_le`,
  `inv_le_inv_of_posDef_le`.
* Section 3, Lemma 3.5 (`\label{l:rechnen}`, lines 434–469):
  `integrable_gaussianKernel_mul`, `integral_gaussianKernel_mul`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Matrix
open scoped MatrixOrder RealInnerProductSpace Topology ComplexOrder

namespace Papers.arxiv_2405_14429

/-! ### Multi-dimensional Gaussian kernels, reproducing kernel Hilbert spaces, and inclusions -/

section MultiDimGaussian

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Multi-dimensional Gaussian kernel `k^C(x, y) = exp(-‖C⁻¹ (x - y)‖²)` on `EuclideanSpace ℝ n`. -/
noncomputable def gaussianKernel (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) : ℝ :=
  Real.exp (-‖C⁻¹.toEuclideanLin (x - y)‖ ^ 2)

/-- Explicit formula for `gaussianKernel`. -/
theorem gaussianKernel_def (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    gaussianKernel C x y = Real.exp (-‖C⁻¹.toEuclideanLin (x - y)‖ ^ 2) := by rfl

/-- Pointwise evaluation rule for `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    gaussianKernel C x y = Real.exp (-‖C⁻¹.toEuclideanLin (x - y)‖ ^ 2) := by rfl

/-- Diagonal evaluation `k^C(x, x) = 1` for `gaussianKernel`. -/
theorem gaussianKernel_self (C : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    gaussianKernel C x x = 1 := by simp [gaussianKernel]

/-- Symmetry `k^C(x, y) = k^C(y, x)` of `gaussianKernel`. -/
theorem gaussianKernel_symm (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    gaussianKernel C x y = gaussianKernel C y x := by
  simp only [gaussianKernel_apply]; rw [← neg_sub y x, map_neg, norm_neg]

/-- Upper bound `k^C(x, y) ≤ 1` for `gaussianKernel`. -/
theorem gaussianKernel_le_one (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    gaussianKernel C x y ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff]; exact neg_nonpos.mpr (sq_nonneg _)

/-- Strict positivity `0 < k^C(x, y)` of `gaussianKernel`. -/
theorem gaussianKernel_pos (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    0 < gaussianKernel C x y := Real.exp_pos _

/-- Joint continuity of `(x, y) ↦ gaussianKernel C x y` on
`EuclideanSpace ℝ n × EuclideanSpace ℝ n`. -/
theorem continuous_uncurry_gaussianKernel (C : Matrix n n ℝ) :
    Continuous (Function.uncurry (gaussianKernel C)) := by
  rw [show Function.uncurry (gaussianKernel C) = fun p :
      EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
      Real.exp (-‖(Matrix.toEuclideanCLM (𝕜 := ℝ) C⁻¹) (p.1 - p.2)‖ ^ 2) from
    funext fun p ↦ by rw [Function.uncurry_apply_pair, gaussianKernel_apply,
      Matrix.toEuclideanCLM_apply]]
  fun_prop

/-- Quadratic-form formula `gaussianKernel C x y = exp(-⟪x - y, (C²)⁻¹ (x - y)⟫)` when `C` is
symmetric. -/
theorem gaussianKernel_eq_exp_neg_inner {C : Matrix n n ℝ} (hC : C.IsSymm)
    (x y : EuclideanSpace ℝ n) :
    gaussianKernel C x y = Real.exp (-⟪x - y, (C ^ 2)⁻¹.toEuclideanLin (x - y)⟫) := by
  rw [gaussianKernel_apply]; congr 1; rw [neg_inj, ← real_inner_self_eq_norm_sq]
  have hinv_symm : (C⁻¹)ᴴ = C⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hC.eq]
  have hsq_inv : (C⁻¹)ᴴ * 1 * C⁻¹ = (C ^ 2)⁻¹ := by
    rw [hinv_symm, Matrix.mul_one, ← Matrix.mul_inv_rev, ← sq]
  have hin := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) C⁻¹ 1 (x - y)
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hsq_inv] at hin
  exact hin

/-- Isotropic Gaussian kernel formula `gaussianKernel (σ • 1) x y = exp(-‖x - y‖² / σ²)`. -/
theorem gaussianKernel_smul_one (σ : ℝ) (x y : EuclideanSpace ℝ n) :
    gaussianKernel (σ • (1 : Matrix n n ℝ)) x y = Real.exp (-‖x - y‖ ^ 2 / σ ^ 2) := by
  rw [gaussianKernel_apply]; congr 1
  by_cases hσ : σ = 0
  · subst hσ; simp
  · have hinv : (σ • (1 : Matrix n n ℝ))⁻¹ = σ⁻¹ • (1 : Matrix n n ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ, one_mul, one_smul]
    have hid : (1 : Matrix n n ℝ).toEuclideanLin (x - y) = x - y := by simp
    rw [hinv, map_smul, LinearMap.smul_apply, hid, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp

/-- The multi-dimensional Gaussian kernel `gaussianKernel C` is positive semidefinite for every
matrix `C : Matrix n n ℝ`. -/
theorem posSemidef_gaussianKernel (C : Matrix n n ℝ) : Matrix.PosSemidef (gaussianKernel C) := by
  let u : EuclideanSpace ℝ n → EuclideanSpace ℝ n := fun x ↦ C⁻¹.toEuclideanLin x
  have hinner : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ n ↦ 2 * ⟪u x, u y⟫) := by
    refine TauCeti.posSemidef_of_inner_eq (Φ₀ := fun x ↦ Real.sqrt 2 • u x) fun x y ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    calc Real.sqrt 2 * (Real.sqrt 2 * ⟪u x, u y⟫)
        = (Real.sqrt 2 * Real.sqrt 2) * ⟪u x, u y⟫ := by ring
      _ = 2 * ⟪u x, u y⟫ := by rw [Real.mul_self_sqrt (by norm_num)]
  have hdiag : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ n ↦
      Real.exp (-‖u x‖ ^ 2) * Real.exp (-‖u y‖ ^ 2)) := by
    simpa using TauCeti.posSemidef_rankOne (fun x ↦ Real.exp (-‖u x‖ ^ 2))
  change (Matrix.of (gaussianKernel C)).PosSemidef
  rw [show Matrix.of (gaussianKernel C) =
      (Matrix.of fun x y : EuclideanSpace ℝ n ↦ Real.exp (-‖u x‖ ^ 2) * Real.exp (-‖u y‖ ^ 2)) ⊙
        (Matrix.of fun x y : EuclideanSpace ℝ n ↦ Real.exp (2 * ⟪u x, u y⟫)) from by
    ext x y
    simp only [Matrix.hadamard_apply, Matrix.of_apply, gaussianKernel_apply, ← Real.exp_add]
    congr 1
    rw [show C⁻¹.toEuclideanLin (x - y) = u x - u y from map_sub C⁻¹.toEuclideanLin x y,
      norm_sub_sq_real]
    ring]
  exact hdiag.hadamard hinner.real_exp

/-- When `C` is positive definite, `gaussianKernel C` is strictly positive definite on all finite
tuples of pairwise distinct points in `EuclideanSpace ℝ n`. -/
theorem isStrictlyPosDef_gaussianKernel {C : Matrix n n ℝ} (hC : C.PosDef) :
    Matrix.IsStrictlyPosDef (gaussianKernel C) := by
  have h1 : Matrix.IsStrictlyPosDef (gaussianKernel (1 : Matrix n n ℝ)) := by
    let F : EuclideanSpace ℝ n → ℂ := fun v ↦ Complex.exp (-(‖v‖ : ℂ) ^ 2)
    have hfun : (fun x y : EuclideanSpace ℝ n ↦ F (x - y)) =
        fun x y ↦ ((gaussianKernel (1 : Matrix n n ℝ) x y : ℝ) : ℂ) := by
      ext x y
      have hid : (1 : Matrix n n ℝ)⁻¹.toEuclideanLin (x - y) = x - y := by
        rw [Matrix.inv_eq_right_inv (Matrix.mul_one 1)]; simp
      simp [F, gaussianKernel, Complex.ofReal_exp]
    have hF_pd : TauCeti.IsPositiveDefiniteSub F :=
      TauCeti.IsPositiveDefiniteSub.of_posSemidef <|
        hfun ▸ Matrix.posSemidef_ofReal_iff.mpr (posSemidef_gaussianKernel 1)
    have hF_int : Integrable F volume := by
      simpa [F] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ n) (b := 1) (by simp) 0 0
    have hF_strict := hF_pd.isStrictlyPositiveDefiniteSub_of_integrable
      (by dsimp [F]; fun_prop) hF_int ⟨0, by simp [F]⟩
    rw [TauCeti.isStrictlyPositiveDefiniteSub_iff, hfun] at hF_strict
    exact (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp hF_strict
  have hinj : Function.Injective C⁻¹.toEuclideanLin := fun x y hxy ↦ by
    have hcancel := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hC.det_pos.ne'
    have hx := hcancel x; have hy := hcancel y
    simp only [Matrix.toEuclideanCLM_apply] at hx hy
    rw [← hx, ← hy, hxy]
  have hid : ∀ v : EuclideanSpace ℝ n, (1 : Matrix n n ℝ)⁻¹.toEuclideanLin v = v := fun v ↦ by
    rw [Matrix.inv_eq_right_inv (Matrix.mul_one 1)]; simp
  have heq : (fun x y : EuclideanSpace ℝ n ↦
      gaussianKernel (1 : Matrix n n ℝ) (C⁻¹.toEuclideanLin x) (C⁻¹.toEuclideanLin y)) =
      gaussianKernel C := by
    ext x y; simp [gaussianKernel, map_sub]
  exact heq ▸ h1.comp_injective hinj

/-- Operator-kernel positive-semidefiniteness `Fact` instance for `gaussianKernel C`. -/
instance instFactPosSemidefGaussianKernelOp (C : Matrix n n ℝ) :
    Fact (TauCeti.positiveDefiniteKernelOperator (gaussianKernel C)).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussianKernel C)⟩

/-- Reproducing kernel Hilbert space `ℍ_C` on `EuclideanSpace ℝ n` generated by `gaussianKernel C`.
-/
noncomputable abbrev GaussianRKHS (C : Matrix n n ℝ) : Type :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator (gaussianKernel C))

/-- Isotropic Gaussian reproducing kernel Hilbert space `ℍ_σ = ℍ_{σ I}` on `EuclideanSpace ℝ n`. -/
noncomputable abbrev IsotropicGaussianRKHS (σ : ℝ) : Type :=
  GaussianRKHS (σ • (1 : Matrix n n ℝ))

/-- Reproducing kernel evaluation identity
`RKHS.kernel (GaussianRKHS C) x y 1 = gaussianKernel C x y`. -/
theorem kernel_gaussianRKHS_apply_one (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    RKHS.kernel (GaussianRKHS C) x y 1 = gaussianKernel C x y := by
  rw [RKHS.OfKernel.kernel_ofKernel]; simp

/-- Canonical Gaussian kernel feature vector `k_x^C ∈ GaussianRKHS C` centered at `x`. -/
noncomputable def gaussianKerFun (C : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : GaussianRKHS C :=
  RKHS.kerFun (GaussianRKHS C) x 1

/-- Explicit formula for `gaussianKerFun`. -/
theorem gaussianKerFun_def (C : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    gaussianKerFun C x = RKHS.kerFun (GaussianRKHS C) x 1 := by rfl

/-- Evaluating `gaussianKerFun C x` at `y` yields `gaussianKernel C x y`. -/
@[simp, grind =]
theorem gaussianKerFun_apply (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    gaussianKerFun C x y = gaussianKernel C x y := by
  rw [gaussianKerFun_def, RKHS.kerFun_apply, kernel_gaussianRKHS_apply_one, gaussianKernel_symm]

/-- Reproducing property `⟪gaussianKerFun C x, f⟫ = f x` in `GaussianRKHS C`. -/
@[simp]
theorem inner_gaussianKerFun (C : Matrix n n ℝ) (x : EuclideanSpace ℝ n) (f : GaussianRKHS C) :
    ⟪gaussianKerFun C x, f⟫ = f x := by
  rw [gaussianKerFun_def, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]

/-- Symmetric reproducing property `⟪f, gaussianKerFun C x⟫ = f x` in `GaussianRKHS C`. -/
@[simp]
theorem inner_gaussianKerFun_right (C : Matrix n n ℝ) (f : GaussianRKHS C)
    (x : EuclideanSpace ℝ n) :
    ⟪f, gaussianKerFun C x⟫ = f x := by
  rw [real_inner_comm, inner_gaussianKerFun]

/-- Inner product of two canonical Gaussian feature vectors in `GaussianRKHS C`. -/
theorem inner_gaussianKerFun_gaussianKerFun (C : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪gaussianKerFun C x, gaussianKerFun C y⟫ = gaussianKernel C x y := by
  rw [inner_gaussianKerFun, gaussianKerFun_apply, gaussianKernel_symm]

/-- Every canonical Gaussian feature vector `gaussianKerFun C x` has unit norm in `GaussianRKHS C`.
-/
@[simp]
theorem norm_gaussianKerFun (C : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ‖gaussianKerFun C x‖ = 1 := by
  have hsq : ‖gaussianKerFun C x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_gaussianKerFun_gaussianKerFun, gaussianKernel_self]
  nlinarith [norm_nonneg (gaussianKerFun C x)]

/-- Every function `f : GaussianRKHS C` is continuous on `EuclideanSpace ℝ n`. -/
theorem continuous_coe_gaussianRKHS {C : Matrix n n ℝ} (f : GaussianRKHS C) : Continuous ⇑f := by
  refine RKHS.continuous_of_continuous_kernel ?_ f
  rw [show (fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ n ↦
      RKHS.kernel (GaussianRKHS C) p.1 p.2) =
      fun p ↦ ContinuousLinearMap.mul ℝ ℝ (Function.uncurry (gaussianKernel C) p) from by
    ext p; simp [RKHS.OfKernel.kernel_ofKernel, Function.uncurry]]
  exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp (continuous_uncurry_gaussianKernel C)

/-- Pointwise evaluation bound `|f x| ≤ ‖f‖` for every `f : GaussianRKHS C`. -/
theorem abs_apply_le_norm {C : Matrix n n ℝ} (f : GaussianRKHS C) (x : EuclideanSpace ℝ n) :
    |f x| ≤ ‖f‖ := by
  rw [← inner_gaussianKerFun C x f, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_gaussianKerFun, one_mul])

/-- The linear span of `Set.range (gaussianKerFun C)` is dense in `GaussianRKHS C`. -/
theorem dense_span_range_gaussianKerFun (C : Matrix n n ℝ) :
    (Submodule.span ℝ (Set.range (gaussianKerFun C))).topologicalClosure = ⊤ := by
  have hspan :
      Submodule.span ℝ
          {y | ∃ (a : EuclideanSpace ℝ n) (z : ℝ), RKHS.kerFun (GaussianRKHS C) a z = y} =
        Submodule.span ℝ (Set.range (gaussianKerFun C)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro y ⟨a, z, rfl⟩
      rw [show RKHS.kerFun (GaussianRKHS C) a z =
          z • gaussianKerFun C a by rw [gaussianKerFun_def, ← map_smul]; simp]
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨a, rfl⟩)
    · rintro y ⟨a, rfl⟩
      exact Submodule.subset_span ⟨a, 1, rfl⟩
  rw [← hspan]
  exact RKHS.kerFun_dense (H := GaussianRKHS C)

/-! ### Proposition 3.3: Three-step proof of Gaussian RKHS inclusion characterization -/

private lemma diagonal_inv_eq_of_ne_zero {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  simp_rw [mul_inv_cancel₀ (hd _)]
  exact Matrix.diagonal_one

private lemma gaussianKernel_diagonal_eq_prod {d : n → ℝ} (hd : ∀ i, d i ≠ 0)
    (x y : EuclideanSpace ℝ n) :
    gaussianKernel (Matrix.diagonal d) x y =
      ∏ i : n, gaussianKernelReal (d i) (x i) (y i) := by
  rw [gaussianKernel_apply, diagonal_inv_eq_of_ne_zero hd, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [gaussianKernelReal_apply, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happ : ((Matrix.diagonal fun j ↦ (d j)⁻¹).toEuclideanLin (x - y)) i =
      (d i)⁻¹ * (x i - y i) := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [happ, Real.norm_eq_abs, sq_abs]
  have hdi : d i ≠ 0 := hd i
  field_simp

private lemma step1_diagonal_kernelLoewnerLe {d : n → ℝ}
    (hle : (1 : Matrix n n ℝ) ≤ Matrix.diagonal d) :
    KernelLoewnerLe (gaussianKernel (Matrix.diagonal d))
      ((Matrix.diagonal d).det • gaussianKernel 1) := by
  have hdi_ge (i : n) : 1 ≤ d i := by
    have hdiag := (Matrix.le_iff.mp hle).diag_nonneg (i := i)
    simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      sub_nonneg] using hdiag
  have hd_ne (i : n) : d i ≠ 0 := by linarith [hdi_ge i]
  have hpi := kernelLoewnerLe_piKernel (ι := n)
    (k := fun i ↦ gaussianKernelReal (d i))
    (k' := fun i ↦ d i • gaussianKernelReal 1)
    (fun i ↦ posSemidef_gaussianKernelReal (d i))
    (fun i ↦ by simpa [div_one] using
      kernelLoewnerLe_gaussianKernelReal_of_ge zero_lt_one (hdi_ge i))
  have hpull := hpi.comp (fun x : EuclideanSpace ℝ n ↦ (x : n → ℝ))
  have hlhs : (fun x y : EuclideanSpace ℝ n ↦ ∏ i : n, gaussianKernelReal (d i) (x i) (y i)) =
      gaussianKernel (Matrix.diagonal d) :=
    funext fun x ↦ funext fun y ↦ (gaussianKernel_diagonal_eq_prod hd_ne x y).symm
  have hrhs : (fun x y : EuclideanSpace ℝ n ↦
      ∏ i : n, (d i • gaussianKernelReal 1) (x i) (y i)) =
      (Matrix.diagonal d).det • gaussianKernel 1 := by
    ext x y
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.det_diagonal,
      show (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ : n ↦ (1 : ℝ)) from
        Matrix.diagonal_one.symm,
      gaussianKernel_diagonal_eq_prod (fun _ ↦ one_ne_zero), ← Finset.prod_mul_distrib]
    rfl
  rwa [hlhs, hrhs] at hpull

private lemma step1_diagonal_converse {d : n → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α)
    (hle : KernelLoewnerLe (gaussianKernel (Matrix.diagonal d)) (α • gaussianKernel 1)) :
    (1 : Matrix n n ℝ) ≤ Matrix.diagonal d := by
  have hd_ne (i : n) : d i ≠ 0 := (hd i).ne'
  have hdi_ge (i : n) : 1 ≤ d i := by
    by_contra! hlt
    have hpull := hle.comp (fun t : ℝ ↦ EuclideanSpace.single i t)
    have hlhs : (fun s t : ℝ ↦
        gaussianKernel (Matrix.diagonal d) (EuclideanSpace.single i s)
          (EuclideanSpace.single i t)) = gaussianKernelReal (d i) := by
      ext s t
      rw [gaussianKernel_diagonal_eq_prod hd_ne, Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hrhs : (fun s t : ℝ ↦
        (α • gaussianKernel (1 : Matrix n n ℝ)) (EuclideanSpace.single i s)
          (EuclideanSpace.single i t)) = α • gaussianKernelReal 1 := by
      ext s t
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (1 : Matrix n n ℝ) = Matrix.diagonal (fun _ : n ↦ (1 : ℝ)) from
          Matrix.diagonal_one.symm, gaussianKernel_diagonal_eq_prod (fun _ ↦ one_ne_zero)]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hlhs, hrhs] at hpull
    exact not_exists_kernelLoewnerLe_gaussianKernelReal_of_lt (hd i) hlt hα hpull
  rw [Matrix.le_iff, show Matrix.diagonal d - 1 = Matrix.diagonal (fun i ↦ d i - 1) from by
    ext i j; by_cases hij : i = j <;> simp [hij]]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hdi_ge i)

private lemma step2_posDef_vs_one {C : Matrix n n ℝ} (hC : C.PosDef) :
    (1 ≤ C → KernelLoewnerLe (gaussianKernel C) (C.det • gaussianKernel 1)) ∧
      ((∃ α : ℝ, 0 < α ∧ KernelLoewnerLe (gaussianKernel C) (α • gaussianKernel 1)) → 1 ≤ C) := by
  let U_u : unitaryGroup n ℝ := hC.isHermitian.eigenvectorUnitary
  let U : Matrix n n ℝ := U_u
  let d : n → ℝ := hC.isHermitian.eigenvalues
  let D : Matrix n n ℝ := Matrix.diagonal d
  have hd_pos : ∀ i, 0 < d i := hC.eigenvalues_pos
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd_pos i).ne'
  have hspec : C = U * D * star U := by
    simpa [U, U_u, D, d, Unitary.conjStarAlgAut_apply] using hC.isHermitian.spectral_theorem
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self U_u
  have hstar_mul_U : star U * U = 1 := Unitary.coe_star_mul_self U_u
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul_star, hstar_mul_U⟩, rfl⟩
  have hC_inv : C⁻¹ = U * D⁻¹ * star U := by
    refine Matrix.inv_eq_right_inv ?_
    have hDD : D * D⁻¹ = 1 := by
      dsimp [D]
      rw [diagonal_inv_eq_of_ne_zero hd_ne, Matrix.diagonal_mul_diagonal]
      simp_rw [mul_inv_cancel₀ (hd_ne _)]
      exact Matrix.diagonal_one
    calc C * (U * D⁻¹ * star U)
        = U * D * (star U * U) * D⁻¹ * star U := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (D * D⁻¹) * star U := by
          rw [hstar_mul_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDD, Matrix.mul_one, hU_mul_star]
  have hkerC (x y : EuclideanSpace ℝ n) :
      gaussianKernel C x y =
        gaussianKernel D ((star U).toEuclideanLin x) ((star U).toEuclideanLin y) := by
    rw [gaussianKernel_apply, gaussianKernel_apply]; congr 1; rw [neg_inj]
    have hlin : C⁻¹.toEuclideanLin (x - y) =
        U.toEuclideanLin (D⁻¹.toEuclideanLin ((star U).toEuclideanLin (x - y))) := by
      rw [hC_inv]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hiso : ‖U.toEuclideanLin (D⁻¹.toEuclideanLin ((star U).toEuclideanLin (x - y)))‖ =
        ‖D⁻¹.toEuclideanLin ((star U).toEuclideanLin (x - y))‖ := by
      rw [show U.toEuclideanLin =
          (Matrix.UnitaryGroup.toLinearIsometryEquiv U_u).toLinearIsometry.toLinearMap from by
        ext v; simp [U]]
      exact (Matrix.UnitaryGroup.toLinearIsometryEquiv U_u).norm_map _
    rw [hlin, hiso, map_sub]
  have hker1 (x y : EuclideanSpace ℝ n) :
      gaussianKernel (1 : Matrix n n ℝ) x y =
        gaussianKernel (1 : Matrix n n ℝ) ((star U).toEuclideanLin x)
          ((star U).toEuclideanLin y) := by
    have hid (v : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ)⁻¹.toEuclideanLin v = v := by
      rw [Matrix.inv_eq_right_inv (Matrix.mul_one 1)]; simp
    rw [gaussianKernel_apply, gaussianKernel_apply, hid, hid, ← map_sub]
    congr 1; rw [neg_inj]; congr 1
    rw [show (star U).toEuclideanLin =
        (Matrix.UnitaryGroup.toLinearIsometryEquiv (star U_u)).toLinearIsometry.toLinearMap from by
      ext v; simp [U]]
    exact ((Matrix.UnitaryGroup.toLinearIsometryEquiv (star U_u)).norm_map _).symm
  have hle_iff : (1 : Matrix n n ℝ) ≤ C ↔ (1 : Matrix n n ℝ) ≤ D := by
    rw [Matrix.le_iff, Matrix.le_iff,
      show C - 1 = U * (D - 1) * star U by
        rw [hspec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul_star]]
    exact hU_unit.posSemidef_star_right_conjugate_iff
  have hdet_eq : C.det = D.det := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul_star,
      Matrix.det_one, one_mul]
  refine ⟨fun hC1 ↦ ?_, fun ⟨α, hα, hle⟩ ↦ ?_⟩
  · have hstep1 := (step1_diagonal_kernelLoewnerLe (hle_iff.mp hC1)).comp (star U).toEuclideanLin
    have hlhs : (fun x y ↦ gaussianKernel D ((star U).toEuclideanLin x)
        ((star U).toEuclideanLin y)) = gaussianKernel C := funext fun x ↦ funext fun y ↦
      (hkerC x y).symm
    have hrhs : (fun x y ↦ (D.det • gaussianKernel (1 : Matrix n n ℝ))
        ((star U).toEuclideanLin x) ((star U).toEuclideanLin y)) = C.det • gaussianKernel 1 := by
      ext x y; simp only [Pi.smul_apply, smul_eq_mul, hdet_eq, ← hker1 x y]
    rwa [hlhs, hrhs] at hstep1
  · have hpull := hle.comp U.toEuclideanLin
    have hcancel (v : EuclideanSpace ℝ n) : (star U).toEuclideanLin (U.toEuclideanLin v) = v := by
      have : ((star U) * U).toEuclideanLin v = v := by rw [hstar_mul_U]; simp
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using this
    have hlhs : (fun x y ↦ gaussianKernel C (U.toEuclideanLin x) (U.toEuclideanLin y)) =
        gaussianKernel (Matrix.diagonal d) := by ext x y; rw [hkerC, hcancel, hcancel]
    have hrhs : (fun x y ↦ (α • gaussianKernel (1 : Matrix n n ℝ)) (U.toEuclideanLin x)
        (U.toEuclideanLin y)) = α • gaussianKernel 1 := by
      ext x y; simp only [Pi.smul_apply]; rw [hker1, hcancel, hcancel]
    rw [hlhs, hrhs] at hpull
    exact hle_iff.mpr (step1_diagonal_converse hd_pos hα hpull)

private lemma posDef_one_le_iff_one_le_sq {C : Matrix n n ℝ} (hC : C.PosDef) :
    (1 : Matrix n n ℝ) ≤ C ↔ (1 : Matrix n n ℝ) ≤ C ^ 2 := by
  let U_u : unitaryGroup n ℝ := hC.isHermitian.eigenvectorUnitary
  let U : Matrix n n ℝ := U_u
  let d : n → ℝ := hC.isHermitian.eigenvalues
  let D : Matrix n n ℝ := Matrix.diagonal d
  have hd_pos : ∀ i, 0 < d i := hC.eigenvalues_pos
  have hspec : C = U * D * star U := by
    simpa [U, U_u, D, d, Unitary.conjStarAlgAut_apply] using hC.isHermitian.spectral_theorem
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self U_u
  have hstar_mul_U : star U * U = 1 := Unitary.coe_star_mul_self U_u
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul_star, hstar_mul_U⟩, rfl⟩
  have hC_sq : C ^ 2 = U * Matrix.diagonal (fun i ↦ d i ^ 2) * star U := by
    rw [sq, hspec]
    have hmid : (U * D * star U) * (U * D * star U) = U * (D * D) * star U := calc
      (U * D * star U) * (U * D * star U) = U * D * (star U * U) * D * star U := by
        simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hstar_mul_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmid, Matrix.diagonal_mul_diagonal]; simp_rw [sq]
  have h1 : (1 : Matrix n n ℝ) ≤ C ↔ ∀ i, 1 ≤ d i := by
    rw [Matrix.le_iff, show C - 1 = U * Matrix.diagonal (fun i ↦ d i - 1) * star U by
      rw [show Matrix.diagonal (fun i ↦ d i - 1) = D - 1 by
        ext i j; by_cases hij : i = j <;> simp [D, hij],
        hspec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul_star],
      hU_unit.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
    exact forall_congr' fun _ ↦ sub_nonneg
  have h2 : (1 : Matrix n n ℝ) ≤ C ^ 2 ↔ ∀ i, 1 ≤ d i ^ 2 := by
    rw [Matrix.le_iff, show C ^ 2 - 1 = U * Matrix.diagonal (fun i ↦ d i ^ 2 - 1) * star U by
      rw [show Matrix.diagonal (fun i ↦ d i ^ 2 - 1) = Matrix.diagonal (fun i ↦ d i ^ 2) - 1 by
        ext i j; by_cases hij : i = j <;> simp [hij],
        hC_sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul_star],
      hU_unit.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
    exact forall_congr' fun _ ↦ sub_nonneg
  rw [h1, h2]
  exact forall_congr' fun i ↦ ⟨fun hdi ↦ by nlinarith, fun hdi2 ↦ by nlinarith [hd_pos i]⟩

private lemma posDef_sq {A : Matrix n n ℝ} (hA : A.PosDef) : (A ^ 2).PosDef := by
  rw [sq]
  have h1 : (star A * (1 : Matrix n n ℝ) * A).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hA.isUnit).mpr
      (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef)
  have hst : star A = A := hA.isHermitian.eq
  simpa [hst] using h1

private lemma posDef_cfc_sqrt {n' : Type} [Fintype n']
    {A : Matrix n' n' ℝ} (hA : A.PosDef) :
    (let _ := Classical.decEq n'; (CFC.sqrt A).PosDef) := by
  classical
  refine (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).posDef_iff_det_ne_zero.mpr ?_
  rw [hA.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hA.det_pos.le]
  exact (Real.sqrt_pos.mpr hA.det_pos).ne'

/-- **Multi-dimensional Gaussian kernel Loewner monotonicity**: for positive-definite matrices
`C₁, C₂ : Matrix n n ℝ` with `C₂ ^ 2 ≤ C₁ ^ 2`, we have
`gaussianKernel C₁ ≼ (C₁.det / C₂.det) • gaussianKernel C₂`. -/
theorem kernelLoewnerLe_gaussianKernel_of_sq_ge {C₁ C₂ : Matrix n n ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) (hle : C₂ ^ 2 ≤ C₁ ^ 2) :
    KernelLoewnerLe (gaussianKernel C₁) ((C₁.det / C₂.det) • gaussianKernel C₂) := by
  let S : Matrix n n ℝ := C₂⁻¹ * C₁ ^ 2 * C₂⁻¹
  have hC₂_inv_symm : (C₂⁻¹)ᴴ = C₂⁻¹ := hC₂.inv.isHermitian.eq
  have hC₂_inv_star : star C₂⁻¹ = C₂⁻¹ := hC₂_inv_symm
  have hS_pd : S.PosDef := by
    dsimp [S]
    have h1 := (Matrix.IsUnit.posDef_star_left_conjugate_iff hC₂.inv.isUnit).mpr (posDef_sq hC₁)
    simpa [hC₂_inv_star] using h1
  let C : Matrix n n ℝ := CFC.sqrt S
  have hC_sq : C ^ 2 = S := CFC.sq_sqrt S hS_pd.posSemidef.nonneg
  have hC_pd : C.PosDef := posDef_cfc_sqrt hS_pd
  have h1_le_S : (1 : Matrix n n ℝ) ≤ S := by
    rw [Matrix.le_iff]
    have h1_eq : C₂⁻¹ * C₂ ^ 2 * C₂⁻¹ = 1 := by
      rw [sq, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne'), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne')]
    have hsub : S - 1 = C₂⁻¹ * (C₁ ^ 2 - C₂ ^ 2) * C₂⁻¹ := by
      dsimp [S]; rw [Matrix.mul_sub, Matrix.sub_mul, h1_eq]
    rw [hsub]
    have hconj := (hC₂.inv.isUnit.posSemidef_star_left_conjugate_iff).mpr (Matrix.le_iff.mp hle)
    simpa [hC₂_inv_star] using hconj
  have hstep2 := (step2_posDef_vs_one hC_pd).1
    ((posDef_one_le_iff_one_le_sq hC_pd).mpr (hC_sq.symm ▸ h1_le_S))
  have hpull := hstep2.comp C₂⁻¹.toEuclideanLin
  have hkerC_pull : (fun x y ↦ gaussianKernel C (C₂⁻¹.toEuclideanLin x) (C₂⁻¹.toEuclideanLin y)) =
      gaussianKernel C₁ := by
    ext x y
    rw [gaussianKernel_eq_exp_neg_inner hC_pd.isHermitian.isSymm,
      gaussianKernel_eq_exp_neg_inner hC₁.isHermitian.isSymm]
    congr 1; rw [neg_inj, ← map_sub]
    have hS_inv : (C ^ 2)⁻¹ = C₂ * (C₁ ^ 2)⁻¹ * C₂ := by
      rw [hC_sq]; dsimp [S]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        Matrix.inv_eq_right_inv
          (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne')),
        Matrix.mul_assoc]
    have hin := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) C₂⁻¹ (C ^ 2)⁻¹ (x - y)
    have hmat : (C₂⁻¹)ᴴ * (C ^ 2)⁻¹ * C₂⁻¹ = (C₁ ^ 2)⁻¹ := by
      rw [hC₂_inv_symm, hS_inv]
      calc C₂⁻¹ * (C₂ * (C₁ ^ 2)⁻¹ * C₂) * C₂⁻¹
          = (C₂⁻¹ * C₂) * (C₁ ^ 2)⁻¹ * (C₂ * C₂⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (C₁ ^ 2)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne'),
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne'),
              Matrix.one_mul, Matrix.mul_one]
    rw [hmat] at hin; exact hin
  have hker1_pull : (fun x y ↦ gaussianKernel (1 : Matrix n n ℝ)
      (C₂⁻¹.toEuclideanLin x) (C₂⁻¹.toEuclideanLin y)) = gaussianKernel C₂ := by
    ext x y
    have hid (v : EuclideanSpace ℝ n) : (1 : Matrix n n ℝ)⁻¹.toEuclideanLin v = v := by
      rw [Matrix.inv_eq_right_inv (Matrix.mul_one 1)]; simp
    simp [gaussianKernel, map_sub]
  have hdetC : C.det = C₁.det / C₂.det := by
    rw [hS_pd.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hS_pd.det_pos.le]
    have hS_det : S.det = (C₁.det / C₂.det) ^ 2 := by
      dsimp [S]
      have hdet_inv : C₂⁻¹.det = C₂.det⁻¹ := eq_inv_of_mul_eq_one_left <| by
        rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne'),
          Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_pow, hdet_inv]; field_simp [hC₂.det_pos.ne']
    rw [hS_det]; simp [Real.sqrt_sq (div_pos hC₁.det_pos hC₂.det_pos).le]
  have hrhs : (fun x y ↦ (C.det • gaussianKernel (1 : Matrix n n ℝ))
      (C₂⁻¹.toEuclideanLin x) (C₂⁻¹.toEuclideanLin y)) =
      (C₁.det / C₂.det) • gaussianKernel C₂ := by
    ext x y; simp only [Pi.smul_apply, smul_eq_mul, hdetC]
    rw [← funext_iff.mp (funext_iff.mp hker1_pull x) y]
  rwa [hkerC_pull, hrhs] at hpull

/-- **Gaussian RKHS continuous embedding characterization**: for positive-definite matrices
`C₁, C₂ : Matrix n n ℝ`, `GaussianRKHS C₁` embeds continuously into `GaussianRKHS C₂` if and only
if `C₂ ^ 2 ≤ C₁ ^ 2`. -/
theorem gaussianRKHS_contEmbedded_iff {C₁ C₂ : Matrix n n ℝ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    rkhsContEmbedded (EuclideanSpace ℝ n) (GaussianRKHS C₁) (GaussianRKHS C₂) ↔
      C₂ ^ 2 ≤ C₁ ^ 2 := by
  rw [rkhsContEmbedded_iff_exists_pos_kernelLoewnerLe
    (kernel_gaussianRKHS_apply_one C₁) (kernel_gaussianRKHS_apply_one C₂)]
  refine ⟨fun ⟨α, hα, hle⟩ ↦ ?_, fun hle ↦
    ⟨C₁.det / C₂.det, div_pos hC₁.det_pos hC₂.det_pos,
      kernelLoewnerLe_gaussianKernel_of_sq_ge hC₁ hC₂ hle⟩⟩
  let S : Matrix n n ℝ := C₂⁻¹ * C₁ ^ 2 * C₂⁻¹
  have hC₂_inv_symm : (C₂⁻¹)ᴴ = C₂⁻¹ := hC₂.inv.isHermitian.eq
  have hC₂_inv_star : star C₂⁻¹ = C₂⁻¹ := hC₂_inv_symm
  have hS_pd : S.PosDef := by
    dsimp [S]
    have h1 := (Matrix.IsUnit.posDef_star_left_conjugate_iff hC₂.inv.isUnit).mpr (posDef_sq hC₁)
    simpa [hC₂_inv_star] using h1
  let C : Matrix n n ℝ := CFC.sqrt S
  have hC_sq : C ^ 2 = S := CFC.sq_sqrt S hS_pd.posSemidef.nonneg
  have hC_pd : C.PosDef := posDef_cfc_sqrt hS_pd
  have hpull := hle.comp C₂.toEuclideanLin
  have hlhs : (fun x y ↦ gaussianKernel C₁ (C₂.toEuclideanLin x) (C₂.toEuclideanLin y)) =
      gaussianKernel C := by
    ext x y
    rw [gaussianKernel_eq_exp_neg_inner hC₁.isHermitian.isSymm,
      gaussianKernel_eq_exp_neg_inner hC_pd.isHermitian.isSymm]
    congr 1; rw [neg_inj, ← map_sub]
    have hin := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ) C₂ (C₁ ^ 2)⁻¹ (x - y)
    have hmat : C₂ᴴ * (C₁ ^ 2)⁻¹ * C₂ = (C ^ 2)⁻¹ := by
      rw [hC₂.isHermitian.eq, hC_sq]; dsimp [S]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        Matrix.inv_eq_right_inv
          (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne')),
        Matrix.mul_assoc]
    rw [hmat] at hin; exact hin
  have hrhs : (fun x y ↦ (α • gaussianKernel C₂) (C₂.toEuclideanLin x) (C₂.toEuclideanLin y)) =
      α • gaussianKernel 1 := by
    ext x y; simp only [Pi.smul_apply]
    rw [gaussianKernel_apply, gaussianKernel_apply]; congr 2; rw [neg_inj]; congr 1
    have hcancel : ∀ v, C₂⁻¹.toEuclideanLin (C₂.toEuclideanLin v) = v := fun v ↦ by
      have : (C₂⁻¹ * C₂).toEuclideanLin v = v := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne')]; simp
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using this
    have hid : ∀ v, (1 : Matrix n n ℝ)⁻¹.toEuclideanLin v = v := fun v ↦ by
      rw [Matrix.inv_eq_right_inv (Matrix.mul_one 1)]; simp
    rw [← map_sub, hcancel, hid]
  rw [hlhs, hrhs] at hpull
  have h1_le_S : (1 : Matrix n n ℝ) ≤ S :=
    hC_sq ▸ (posDef_one_le_iff_one_le_sq hC_pd).mp ((step2_posDef_vs_one hC_pd).2 ⟨α, hα, hpull⟩)
  rw [Matrix.le_iff]
  have hsub : C₁ ^ 2 - C₂ ^ 2 = star C₂ * (S - 1) * C₂ := by
    have hst : star C₂ = C₂ := hC₂.isHermitian.eq
    rw [hst, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← sq]
    congr 1; dsimp [S]
    calc C₁ ^ 2
        = (C₂ * C₂⁻¹) * C₁ ^ 2 * (C₂⁻¹ * C₂) := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne'),
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC₂.det_pos.ne'),
              Matrix.one_mul, Matrix.mul_one]
      _ = C₂ * (C₂⁻¹ * C₁ ^ 2 * C₂⁻¹) * C₂ := by simp only [Matrix.mul_assoc]
  rw [hsub]
  exact (hC₂.isUnit.posSemidef_star_left_conjugate_iff).mpr (Matrix.le_iff.mp h1_le_S)

/-- **Gaussian RKHS set-theoretic inclusion characterization**: for positive-definite matrices
`C₁, C₂ : Matrix n n ℝ`, `rkhsSubset (EuclideanSpace ℝ n) (GaussianRKHS C₁) (GaussianRKHS C₂)`
holds if and only if `C₂ ^ 2 ≤ C₁ ^ 2`. -/
theorem gaussianRKHS_subset_iff {C₁ C₂ : Matrix n n ℝ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) :
    rkhsSubset (EuclideanSpace ℝ n) (GaussianRKHS C₁) (GaussianRKHS C₂) ↔ C₂ ^ 2 ≤ C₁ ^ 2 :=
  rkhsSubset_iff_rkhsContEmbedded.trans (gaussianRKHS_contEmbedded_iff hC₁ hC₂)

private lemma exists_gaussianInclusionCLM_aux {C₁ C₂ : Matrix n n ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) (hle : C₂ ^ 2 ≤ C₁ ^ 2) :
    ∃ T : GaussianRKHS C₁ →L[ℝ] GaussianRKHS C₂,
      (∀ f₁ : GaussianRKHS C₁, ⇑(T f₁) = ⇑f₁) ∧
        ‖T‖ ≤ (C₁.det / C₂.det) ^ ((1 : ℝ) / 2) := by
  have hratio : 0 ≤ C₁.det / C₂.det := (div_pos hC₁.det_pos hC₂.det_pos).le
  rw [← rkhsContEmbeddedBound_iff,
    rkhsContEmbeddedBound_iff_kernelLoewnerLe (kernel_gaussianRKHS_apply_one C₁)
      (kernel_gaussianRKHS_apply_one C₂) (Real.rpow_nonneg hratio _),
    show ((C₁.det / C₂.det) ^ ((1 : ℝ) / 2)) ^ 2 = C₁.det / C₂.det by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hratio]; norm_num]
  exact kernelLoewnerLe_gaussianKernel_of_sq_ge hC₁ hC₂ hle

/-- Canonical continuous linear inclusion operator `GaussianRKHS C₁ →L[ℝ] GaussianRKHS C₂` when
`C₁, C₂` are positive definite with `C₂ ^ 2 ≤ C₁ ^ 2`. -/
noncomputable def gaussianInclusionCLM {C₁ C₂ : Matrix n n ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) (hle : C₂ ^ 2 ≤ C₁ ^ 2) :
    GaussianRKHS C₁ →L[ℝ] GaussianRKHS C₂ :=
  (exists_gaussianInclusionCLM_aux hC₁ hC₂ hle).choose

/-- Pointwise evaluation rule for `gaussianInclusionCLM`. -/
@[simp]
theorem gaussianInclusionCLM_apply {C₁ C₂ : Matrix n n ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) (hle : C₂ ^ 2 ≤ C₁ ^ 2)
    (f : GaussianRKHS C₁) (x : EuclideanSpace ℝ n) :
    gaussianInclusionCLM hC₁ hC₂ hle f x = f x :=
  congrFun ((exists_gaussianInclusionCLM_aux hC₁ hC₂ hle).choose_spec.1 f) x

/-- Operator-norm bound `‖gaussianInclusionCLM hC₁ hC₂ hle‖ ≤ (det C₁ / det C₂)^{1/2}`. -/
theorem opNorm_gaussianInclusionCLM_le {C₁ C₂ : Matrix n n ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) (hle : C₂ ^ 2 ≤ C₁ ^ 2) :
    ‖gaussianInclusionCLM hC₁ hC₂ hle‖ ≤ (C₁.det / C₂.det) ^ ((1 : ℝ) / 2) :=
  (exists_gaussianInclusionCLM_aux hC₁ hC₂ hle).choose_spec.2

/-- Elementwise norm bound `‖gaussianInclusionCLM hC₁ hC₂ hle f‖ ≤ (det C₁ / det C₂)^{1/2} * ‖f‖`.
-/
theorem norm_gaussianInclusionCLM_le {C₁ C₂ : Matrix n n ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) (hle : C₂ ^ 2 ≤ C₁ ^ 2) (f : GaussianRKHS C₁) :
    ‖gaussianInclusionCLM hC₁ hC₂ hle f‖ ≤ (C₁.det / C₂.det) ^ ((1 : ℝ) / 2) * ‖f‖ :=
  ((gaussianInclusionCLM hC₁ hC₂ hle).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (opNorm_gaussianInclusionCLM_le hC₁ hC₂ hle) (norm_nonneg f))

/-! ### Section 3, Remark 3.4: Operator order properties of squares, square roots, and inverses -/

/-- **Counterexample to squaring monotonicity in the Loewner order**: there exist positive-definite
matrices `C₁, C₂ : Matrix (Fin 2) (Fin 2) ℝ` such that `C₂ ≤ C₁` holds in the Loewner order while
`C₂ ^ 2 ≤ C₁ ^ 2` fails. -/
theorem exists_posDef_le_and_not_sq_le_fin_two :
    ∃ C₁ C₂ : Matrix (Fin 2) (Fin 2) ℝ, C₁.PosDef ∧ C₂.PosDef ∧ C₂ ≤ C₁ ∧ ¬ C₂ ^ 2 ≤ C₁ ^ 2 := by
  let C₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 4
  let C₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 5
  have hC₂ : C₂.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₂], fun x hx ↦ ?_⟩
    have hform : star x ⬝ᵥ C₂ *ᵥ x = x 0 ^ 2 + 4 * x 1 ^ 2 := by
      simp [C₂, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hform]
    by_contra! hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hC₁ : C₁.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₁], fun x hx ↦ ?_⟩
    have hform : star x ⬝ᵥ C₁ *ᵥ x = (x 0 + x 1) ^ 2 + (x 0 ^ 2 + 4 * x 1 ^ 2) := by
      simp [C₁, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hform]
    by_contra! hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hle : C₂ ≤ C₁ := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [C₁, C₂]) fun x ↦ ?_
    have hform : star x ⬝ᵥ (C₁ - C₂) *ᵥ x = (x 0 + x 1) ^ 2 := by
      simp [C₁, C₂, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hform]; positivity
  have hnot : ¬ C₂ ^ 2 ≤ C₁ ^ 2 := fun hsq ↦ by
    let D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 4 | 0, 1 => 7 | 1, 0 => 7 | 1, 1 => 10
    have hpow : C₁ ^ 2 - C₂ ^ 2 = D := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C₁, C₂, D, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hnn := (Matrix.le_iff.mp hsq).dotProduct_mulVec_nonneg ![-7, (4 : ℝ)]
    rw [hpow] at hnn
    have hcalc : star ![-7, (4 : ℝ)] ⬝ᵥ D *ᵥ ![-7, (4 : ℝ)] = -36 := by
      simp [D, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    linarith
  exact ⟨C₁, C₂, hC₁, hC₂, hle, hnot⟩

section SqrtOrder

open scoped Matrix.Norms.L2Operator

open scoped Matrix.Norms.L2Operator in
private lemma matrix_le_map_ofReal_iff' {m : Type} {A B : Matrix m m ℝ} :
    A ≤ B ↔ A.map Complex.ofReal ≤ B.map Complex.ofReal := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hsub : (B - A).map Complex.ofReal = B.map Complex.ofReal - A.map Complex.ofReal := by
    ext i j; simp
  rw [← hsub]
  change (B - A).PosSemidef ↔ Matrix.PosSemidef (fun i j ↦ ((B - A) i j : ℂ))
  exact (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ) (M := B - A)).symm

private lemma cfc_sqrt_map_ofReal' {m : Type} [Fintype m] (A : Matrix m m ℝ) :
    (let _ := Classical.decEq m;
      (CFC.sqrt A).map Complex.ofReal = CFC.sqrt (A.map Complex.ofReal)) := by
  intro _
  by_cases hA : 0 ≤ A
  · have hAc : 0 ≤ A.map Complex.ofReal := matrix_le_map_ofReal_iff'.mp hA
    have hmul : (CFC.sqrt A).map Complex.ofReal * (CFC.sqrt A).map Complex.ofReal =
        A.map Complex.ofReal := by
      have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
      ext i j
      calc ((CFC.sqrt A).map Complex.ofReal * (CFC.sqrt A).map Complex.ofReal) i j
          = ((CFC.sqrt A * CFC.sqrt A).map Complex.ofReal) i j := by
              simp [Matrix.mul_apply]
        _ = (A.map Complex.ofReal) i j := by rw [hsq]
    exact (CFC.sqrt_eq_iff _ _ hAc (matrix_le_map_ofReal_iff'.mp (CFC.sqrt_nonneg A))).mpr
      hmul |>.symm
  · have hAc : ¬ 0 ≤ A.map Complex.ofReal := fun h ↦ hA (matrix_le_map_ofReal_iff'.mpr h)
    have hz1 : CFC.sqrt A = 0 := cfcₙ_apply_of_not_predicate A hA
    have hz2 : CFC.sqrt (A.map Complex.ofReal) = 0 := cfcₙ_apply_of_not_predicate _ hAc
    rw [hz1, hz2]; ext i j; simp

end SqrtOrder

section SqrtOrderPublic

/-- **Operator monotonicity of the matrix square root**: if `C₁, C₂ : Matrix m m ℝ`
satisfy `C₂ ≤ C₁`, then `CFC.sqrt C₂ ≤ CFC.sqrt C₁`. -/
theorem sqrt_le_sqrt_of_posDef_le {m : Type} [Fintype m] {C₁ C₂ : Matrix m m ℝ} (hle : C₂ ≤ C₁) :
    (let _ := Classical.decEq m; CFC.sqrt C₂ ≤ CFC.sqrt C₁) := by
  intro _
  open scoped Matrix.Norms.L2Operator in
  have hle_c := matrix_le_map_ofReal_iff'.mp hle
  have hsqrt_c : CFC.sqrt (C₂.map Complex.ofReal) ≤ CFC.sqrt (C₁.map Complex.ofReal) :=
    CFC.sqrt_le_sqrt _ _ hle_c
  rw [← cfc_sqrt_map_ofReal' C₂, ← cfc_sqrt_map_ofReal' C₁] at hsqrt_c
  exact matrix_le_map_ofReal_iff'.mpr hsqrt_c

end SqrtOrderPublic

/-- **Operator antitonicity of the matrix inverse**: if `C₁, C₂ : Matrix n n ℝ` are
positive definite with `C₂ ≤ C₁`, then `C₁⁻¹ ≤ C₂⁻¹`. -/
theorem inv_le_inv_of_posDef_le {C₁ C₂ : Matrix n n ℝ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    (hle : C₂ ≤ C₁) : C₁⁻¹ ≤ C₂⁻¹ := by
  let R : Matrix n n ℝ := CFC.sqrt C₂
  have hR_pd : R.PosDef := posDef_cfc_sqrt hC₂
  have hR_sq : R * R = C₂ := CFC.sqrt_mul_sqrt_self C₂ hC₂.posSemidef.nonneg
  let S : Matrix n n ℝ := R⁻¹ * C₁ * R⁻¹
  have hRinv_star : star R⁻¹ = R⁻¹ := hR_pd.inv.isHermitian.eq
  have hS_pd : S.PosDef := by
    dsimp [S]
    have h1 := (Matrix.IsUnit.posDef_star_left_conjugate_iff hR_pd.inv.isUnit).mpr hC₁
    simpa [hRinv_star] using h1
  have h1_le_S : (1 : Matrix n n ℝ) ≤ S := by
    rw [Matrix.le_iff]
    have h1_eq : R⁻¹ * C₂ * R⁻¹ = 1 := by
      rw [← hR_sq, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR_pd.det_pos.ne'), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR_pd.det_pos.ne')]
    have hsub : S - 1 = R⁻¹ * (C₁ - C₂) * R⁻¹ := by
      dsimp [S]; rw [Matrix.mul_sub, Matrix.sub_mul, h1_eq]
    rw [hsub]
    have hconj := (hR_pd.inv.isUnit.posSemidef_star_left_conjugate_iff).mpr (Matrix.le_iff.mp hle)
    simpa [hRinv_star] using hconj
  have hSinv_le_1 : S⁻¹ ≤ (1 : Matrix n n ℝ) := by
    let U_u : unitaryGroup n ℝ := hS_pd.isHermitian.eigenvectorUnitary
    let U : Matrix n n ℝ := U_u
    let d : n → ℝ := hS_pd.isHermitian.eigenvalues
    let D : Matrix n n ℝ := Matrix.diagonal d
    have hd_pos : ∀ i, 0 < d i := hS_pd.eigenvalues_pos
    have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd_pos i).ne'
    have hspec : S = U * D * star U := by
      simpa [U, U_u, D, d, Unitary.conjStarAlgAut_apply] using hS_pd.isHermitian.spectral_theorem
    have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self U_u
    have hstar_mul_U : star U * U = 1 := Unitary.coe_star_mul_self U_u
    have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul_star, hstar_mul_U⟩, rfl⟩
    have hS_inv : S⁻¹ = U * D⁻¹ * star U := by
      refine Matrix.inv_eq_right_inv ?_
      have hDD : D * D⁻¹ = 1 := by
        dsimp [D]
        rw [diagonal_inv_eq_of_ne_zero hd_ne, Matrix.diagonal_mul_diagonal]
        simp_rw [mul_inv_cancel₀ (hd_ne _)]
        exact Matrix.diagonal_one
      calc S * (U * D⁻¹ * star U)
          = U * D * (star U * U) * D⁻¹ * star U := by rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * (D * D⁻¹) * star U := by
            rw [hstar_mul_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDD, Matrix.mul_one, hU_mul_star]
    have h1_D : (1 : Matrix n n ℝ) ≤ D := by
      rw [Matrix.le_iff]
      rw [Matrix.le_iff, show S - 1 = U * (D - 1) * star U by
        rw [hspec, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul_star]] at h1_le_S
      exact hU_unit.posSemidef_star_right_conjugate_iff.mp h1_le_S
    have hdi_ge (i : n) : 1 ≤ d i := by
      have hdiag := h1_D.diag_nonneg (i := i)
      simpa [D] using hdiag
    have hDinv_le : D⁻¹ ≤ 1 := by
      rw [Matrix.le_iff]
      have hsub_diag : 1 - D⁻¹ = Matrix.diagonal (fun i ↦ 1 - (d i)⁻¹) := by
        dsimp [D]; rw [diagonal_inv_eq_of_ne_zero hd_ne]
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hsub_diag, Matrix.posSemidef_diagonal_iff]
      intro i
      rw [sub_nonneg]
      exact inv_le_one_of_one_le₀ (hdi_ge i)
    rw [Matrix.le_iff, show 1 - S⁻¹ = U * (1 - D⁻¹) * star U by
      rw [hS_inv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul_star]]
    exact hU_unit.posSemidef_star_right_conjugate_iff.mpr (Matrix.le_iff.mp hDinv_le)
  have hsub_id : C₂⁻¹ - C₁⁻¹ = R⁻¹ * (1 - S⁻¹) * R⁻¹ := by
    have hC₂_inv : C₂⁻¹ = R⁻¹ * R⁻¹ := by rw [← Matrix.mul_inv_rev, hR_sq]
    have hS_inv : S⁻¹ = R * C₁⁻¹ * R := by
      dsimp [S]
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        Matrix.inv_eq_right_inv
          (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR_pd.det_pos.ne')),
        Matrix.mul_assoc]
    have hR1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR_pd.det_pos.ne')
    have h1R : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR_pd.det_pos.ne')
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hC₂_inv, hS_inv]
    congr 1
    calc C₁⁻¹ = (R⁻¹ * R) * C₁⁻¹ * (R * R⁻¹) := by rw [hR1, h1R, Matrix.one_mul, Matrix.mul_one]
      _ = R⁻¹ * (R * C₁⁻¹ * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
  rw [Matrix.le_iff, hsub_id]
  have hconj := (hR_pd.inv.isUnit.posSemidef_star_left_conjugate_iff).mpr
    (Matrix.le_iff.mp hSinv_le_1)
  simpa [hRinv_star] using hconj

/-! ### Section 3, Lemma 3.5: Convolution of two Gaussian kernels -/

private lemma harmonic_matrix_identities {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (A + B).PosDef) :
    (A⁻¹ + B⁻¹)⁻¹ * A⁻¹ = B * (A + B)⁻¹ ∧ (A⁻¹ + B⁻¹)⁻¹ * B⁻¹ = A * (A + B)⁻¹ := by
  have hA1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have h1A := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hB1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have h1B := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hAB1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAB.det_pos.ne')
  have hM1 : (A⁻¹ + B⁻¹)⁻¹ = A * (A + B)⁻¹ * B := by
    refine Matrix.inv_eq_right_inv ?_
    calc (A⁻¹ + B⁻¹) * (A * (A + B)⁻¹ * B)
        = (A⁻¹ * A) * (A + B)⁻¹ * B + B⁻¹ * A * (A + B)⁻¹ * B := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = (A + B)⁻¹ * B + B⁻¹ * (A * ((A + B)⁻¹ * B)) := by
          rw [hA1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (B * ((A + B)⁻¹ * B)) + B⁻¹ * (A * ((A + B)⁻¹ * B)) := by
          simp only [← Matrix.mul_assoc B⁻¹ B, hB1, Matrix.one_mul]
      _ = B⁻¹ * ((B + A) * (A + B)⁻¹) * B := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [add_comm B A, hAB1, Matrix.mul_one, hB1]
  have hM2 : (A⁻¹ + B⁻¹)⁻¹ = B * (A + B)⁻¹ * A := by
    refine Matrix.inv_eq_right_inv ?_
    calc (A⁻¹ + B⁻¹) * (B * (A + B)⁻¹ * A)
        = A⁻¹ * B * (A + B)⁻¹ * A + (B⁻¹ * B) * (A + B)⁻¹ * A := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (B * ((A + B)⁻¹ * A)) + (A + B)⁻¹ * A := by
          rw [hB1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (B * ((A + B)⁻¹ * A)) + A⁻¹ * (A * ((A + B)⁻¹ * A)) := by
          simp only [← Matrix.mul_assoc A⁻¹ A, hA1, Matrix.one_mul]
      _ = A⁻¹ * ((B + A) * (A + B)⁻¹) * A := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [add_comm B A, hAB1, Matrix.mul_one, hA1]
  exact ⟨by rw [hM2, Matrix.mul_assoc, h1A, Matrix.mul_one],
    by rw [hM1, Matrix.mul_assoc, h1B, Matrix.mul_one]⟩

private lemma gaussianKernel_mul_eq_exp_sub_norm_sq {C₁ C₂ : Matrix n n ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) (z w y : EuclideanSpace ℝ n) :
    let M : Matrix n n ℝ := CFC.sqrt ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹)
    let C : Matrix n n ℝ := CFC.sqrt (C₁ ^ 2 + C₂ ^ 2)
    let v : EuclideanSpace ℝ n := M⁻¹.toEuclideanLin
      ((C₁ ^ 2)⁻¹.toEuclideanLin z + (C₂ ^ 2)⁻¹.toEuclideanLin w)
    gaussianKernel C₁ z y * gaussianKernel C₂ w y =
      gaussianKernel C z w * Real.exp (-‖M.toEuclideanLin y - v‖ ^ 2) := by
  intro M C v
  have hA₁ : (C₁ ^ 2).PosDef := posDef_sq hC₁
  have hA₂ : (C₂ ^ 2).PosDef := posDef_sq hC₂
  have hM_sq_pd : ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).PosDef := hA₁.inv.add hA₂.inv
  have hC_sq_pd : (C₁ ^ 2 + C₂ ^ 2).PosDef := hA₁.add hA₂
  have hM_sq : M ^ 2 = (C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹ := CFC.sq_sqrt _ hM_sq_pd.posSemidef.nonneg
  have hC_sq : C ^ 2 = C₁ ^ 2 + C₂ ^ 2 := CFC.sq_sqrt _ hC_sq_pd.posSemidef.nonneg
  have hM_herm : M.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian
  have hM_pd : M.PosDef := posDef_cfc_sqrt hM_sq_pd
  have hC_pd : C.PosDef := posDef_cfc_sqrt hC_sq_pd
  rw [gaussianKernel_eq_exp_neg_inner hC₁.isHermitian.isSymm,
    gaussianKernel_eq_exp_neg_inner hC₂.isHermitian.isSymm,
    gaussianKernel_eq_exp_neg_inner hC_pd.isHermitian.isSymm, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have h1 : ⟪z - y, (C₁ ^ 2)⁻¹.toEuclideanLin (z - y)⟫ =
      ⟪y - z, (C₁ ^ 2)⁻¹.toEuclideanLin (y - z)⟫ := by
    rw [← neg_sub y z, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have h2 : ⟪w - y, (C₂ ^ 2)⁻¹.toEuclideanLin (w - y)⟫ =
      ⟪y - w, (C₂ ^ 2)⁻¹.toEuclideanLin (y - w)⟫ := by
    rw [← neg_sub y w, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [h1, h2]
  have hsymm (A : Matrix n n ℝ) (hA : A.IsHermitian) (a b : EuclideanSpace ℝ n) :
      ⟪a, A.toEuclideanLin b⟫ = ⟪A.toEuclideanLin a, b⟫ := by
    rw [← Matrix.toEuclideanCLM_apply, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq, Matrix.toEuclideanCLM_apply]
  have hM_mul (a b : EuclideanSpace ℝ n) :
      ⟪M.toEuclideanLin a, M.toEuclideanLin b⟫ =
        ⟪a, ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).toEuclideanLin b⟫ := by
    rw [← hsymm M hM_herm]
    have hcomp : M.toEuclideanLin (M.toEuclideanLin b) =
        ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).toEuclideanLin b := by
      have : (M * M).toEuclideanLin b = ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).toEuclideanLin b := by
        rw [← sq, hM_sq]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using this
    rw [hcomp]
  have hMinv_mul (a b : EuclideanSpace ℝ n) :
      ⟪M⁻¹.toEuclideanLin a, M⁻¹.toEuclideanLin b⟫ =
        ⟪a, (M ^ 2)⁻¹.toEuclideanLin b⟫ := by
    rw [← hsymm M⁻¹ hM_pd.inv.isHermitian]
    have hcomp : M⁻¹.toEuclideanLin (M⁻¹.toEuclideanLin b) = (M ^ 2)⁻¹.toEuclideanLin b := by
      have : (M⁻¹ * M⁻¹).toEuclideanLin b = (M ^ 2)⁻¹.toEuclideanLin b := by
        rw [← Matrix.mul_inv_rev, ← sq]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using this
    rw [hcomp]
  have hMinv_M (a : EuclideanSpace ℝ n) : M.toEuclideanLin (M⁻¹.toEuclideanLin a) = a := by
    simpa [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hM_pd.det_pos.ne' a
  let u : EuclideanSpace ℝ n := (C₁ ^ 2)⁻¹.toEuclideanLin z + (C₂ ^ 2)⁻¹.toEuclideanLin w
  have hv_norm : ‖v‖ ^ 2 = ⟪u, (M ^ 2)⁻¹.toEuclideanLin u⟫ := by
    rw [← real_inner_self_eq_norm_sq]; exact hMinv_mul u u
  have hv_cross : ⟪M.toEuclideanLin y, v⟫ = ⟪y, u⟫ := by
    rw [← hsymm M hM_herm]; change ⟪y, M.toEuclideanLin (M⁻¹.toEuclideanLin u)⟫ = ⟪y, u⟫
    rw [hMinv_M]
  have hnorm_My_sub_v : ‖M.toEuclideanLin y - v‖ ^ 2 =
      ⟪y, ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).toEuclideanLin y⟫ - 2 * ⟪y, u⟫ +
        ⟪u, (M ^ 2)⁻¹.toEuclideanLin u⟫ := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, hM_mul, hv_cross, hv_norm]
  have hC₁_sq_inv_z := hsymm (C₁ ^ 2)⁻¹ hA₁.inv.isHermitian
  have hC₂_sq_inv_w := hsymm (C₂ ^ 2)⁻¹ hA₂.inv.isHermitian
  have hexp_lhs : ⟪y - z, (C₁ ^ 2)⁻¹.toEuclideanLin (y - z)⟫ +
      ⟪y - w, (C₂ ^ 2)⁻¹.toEuclideanLin (y - w)⟫ =
      ⟪y, ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).toEuclideanLin y⟫ - 2 * ⟪y, u⟫ +
        ⟪z, (C₁ ^ 2)⁻¹.toEuclideanLin z⟫ + ⟪w, (C₂ ^ 2)⁻¹.toEuclideanLin w⟫ := by
    have hadd_eval : ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).toEuclideanLin y =
        (C₁ ^ 2)⁻¹.toEuclideanLin y + (C₂ ^ 2)⁻¹.toEuclideanLin y := by
      rw [map_add, LinearMap.add_apply]
    rw [hadd_eval, inner_add_right]
    simp only [map_sub, inner_sub_left, inner_sub_right, inner_add_right, u]
    rw [hC₁_sq_inv_z z y, hC₂_sq_inv_w w y,
      real_inner_comm ((C₁ ^ 2)⁻¹.toEuclideanLin z) y,
      real_inner_comm ((C₂ ^ 2)⁻¹.toEuclideanLin w) y]
    ring
  obtain ⟨hMA, hMB⟩ := harmonic_matrix_identities hA₁ hA₂ hC_sq_pd
  have hMA' : (M ^ 2)⁻¹ * (C₁ ^ 2)⁻¹ = C₂ ^ 2 * (C ^ 2)⁻¹ := by rwa [hM_sq, hC_sq]
  have hMB' : (M ^ 2)⁻¹ * (C₂ ^ 2)⁻¹ = C₁ ^ 2 * (C ^ 2)⁻¹ := by rwa [hM_sq, hC_sq]
  have hA₁_inv_cancel (a : EuclideanSpace ℝ n) :
      (C₁ ^ 2)⁻¹.toEuclideanLin ((C₁ ^ 2).toEuclideanLin a) = a := by
    have : ((C₁ ^ 2)⁻¹ * C₁ ^ 2).toEuclideanLin a = a := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA₁.det_pos.ne')]; simp
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using this
  have hA₂_inv_cancel (a : EuclideanSpace ℝ n) :
      (C₂ ^ 2)⁻¹.toEuclideanLin ((C₂ ^ 2).toEuclideanLin a) = a := by
    have : ((C₂ ^ 2)⁻¹ * C₂ ^ 2).toEuclideanLin a = a := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA₂.det_pos.ne')]; simp
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using this
  have hMinv_u : (M ^ 2)⁻¹.toEuclideanLin u =
      (C₂ ^ 2).toEuclideanLin ((C ^ 2)⁻¹.toEuclideanLin z) +
        (C₁ ^ 2).toEuclideanLin ((C ^ 2)⁻¹.toEuclideanLin w) := by
    dsimp [u]
    rw [map_add]
    have hL : (M ^ 2)⁻¹.toEuclideanLin ((C₁ ^ 2)⁻¹.toEuclideanLin z) =
        (C₂ ^ 2).toEuclideanLin ((C ^ 2)⁻¹.toEuclideanLin z) := by
      calc (M ^ 2)⁻¹.toEuclideanLin ((C₁ ^ 2)⁻¹.toEuclideanLin z)
          = ((M ^ 2)⁻¹ * (C₁ ^ 2)⁻¹).toEuclideanLin z := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = (C₂ ^ 2 * (C ^ 2)⁻¹).toEuclideanLin z := by rw [hMA']
        _ = (C₂ ^ 2).toEuclideanLin ((C ^ 2)⁻¹.toEuclideanLin z) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hR : (M ^ 2)⁻¹.toEuclideanLin ((C₂ ^ 2)⁻¹.toEuclideanLin w) =
        (C₁ ^ 2).toEuclideanLin ((C ^ 2)⁻¹.toEuclideanLin w) := by
      calc (M ^ 2)⁻¹.toEuclideanLin ((C₂ ^ 2)⁻¹.toEuclideanLin w)
          = ((M ^ 2)⁻¹ * (C₂ ^ 2)⁻¹).toEuclideanLin w := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = (C₁ ^ 2 * (C ^ 2)⁻¹).toEuclideanLin w := by rw [hMB']
        _ = (C₁ ^ 2).toEuclideanLin ((C ^ 2)⁻¹.toEuclideanLin w) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hL, hR]
  have hquad_u : ⟪u, (M ^ 2)⁻¹.toEuclideanLin u⟫ =
      ⟪z, (C₁ ^ 2)⁻¹.toEuclideanLin z⟫ + ⟪w, (C₂ ^ 2)⁻¹.toEuclideanLin w⟫ -
        ⟪z - w, (C ^ 2)⁻¹.toEuclideanLin (z - w)⟫ := by
    let p : EuclideanSpace ℝ n := (C ^ 2)⁻¹.toEuclideanLin z
    let q : EuclideanSpace ℝ n := (C ^ 2)⁻¹.toEuclideanLin w
    have hC2_cancel (a : EuclideanSpace ℝ n) :
        (C ^ 2).toEuclideanLin ((C ^ 2)⁻¹.toEuclideanLin a) = a := by
      have hC_sq_det : (C ^ 2).det ≠ 0 := (hC_sq ▸ hC_sq_pd.det_pos).ne'
      have : ((C ^ 2) * (C ^ 2)⁻¹).toEuclideanLin a = a := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC_sq_det)]; simp
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using this
    have hCp : (C₁ ^ 2).toEuclideanLin p + (C₂ ^ 2).toEuclideanLin p = z := by
      have hadd : (C₁ ^ 2).toEuclideanLin p + (C₂ ^ 2).toEuclideanLin p =
          (C ^ 2).toEuclideanLin p := by
        rw [hC_sq, map_add, LinearMap.add_apply]
      rw [hadd]; exact hC2_cancel z
    have hCq : (C₁ ^ 2).toEuclideanLin q + (C₂ ^ 2).toEuclideanLin q = w := by
      have hadd : (C₁ ^ 2).toEuclideanLin q + (C₂ ^ 2).toEuclideanLin q =
          (C ^ 2).toEuclideanLin q := by
        rw [hC_sq, map_add, LinearMap.add_apply]
      rw [hadd]; exact hC2_cancel w
    rw [hMinv_u]
    change ⟪(C₁ ^ 2)⁻¹.toEuclideanLin z + (C₂ ^ 2)⁻¹.toEuclideanLin w,
      (C₂ ^ 2).toEuclideanLin p + (C₁ ^ 2).toEuclideanLin q⟫ = _
    have hinner1 : ⟪(C₁ ^ 2)⁻¹.toEuclideanLin z, (C₁ ^ 2).toEuclideanLin q⟫ = ⟪z, q⟫ := by
      rw [← hC₁_sq_inv_z, hA₁_inv_cancel]
    have hinner2 : ⟪(C₂ ^ 2)⁻¹.toEuclideanLin w, (C₂ ^ 2).toEuclideanLin p⟫ = ⟪w, p⟫ := by
      rw [← hC₂_sq_inv_w, hA₂_inv_cancel]
    have hinner3 : ⟪(C₁ ^ 2)⁻¹.toEuclideanLin z, (C₂ ^ 2).toEuclideanLin p⟫ =
        ⟪z, (C₁ ^ 2)⁻¹.toEuclideanLin z⟫ - ⟪z, p⟫ := by
      have hp' : (C₂ ^ 2).toEuclideanLin p = z - (C₁ ^ 2).toEuclideanLin p := eq_sub_of_add_eq' hCp
      rw [hp', inner_sub_right, hC₁_sq_inv_z z z, ← hC₁_sq_inv_z z ((C₁ ^ 2).toEuclideanLin p),
        hA₁_inv_cancel]
    have hinner4 : ⟪(C₂ ^ 2)⁻¹.toEuclideanLin w, (C₁ ^ 2).toEuclideanLin q⟫ =
        ⟪w, (C₂ ^ 2)⁻¹.toEuclideanLin w⟫ - ⟪w, q⟫ := by
      have hq' : (C₁ ^ 2).toEuclideanLin q = w - (C₂ ^ 2).toEuclideanLin q := eq_sub_of_add_eq hCq
      rw [hq', inner_sub_right, hC₂_sq_inv_w w w, ← hC₂_sq_inv_w w ((C₂ ^ 2).toEuclideanLin q),
        hA₂_inv_cancel]
    rw [inner_add_left, inner_add_right, inner_add_right, hinner1, hinner2, hinner3, hinner4]
    have hzw : ⟪z - w, (C ^ 2)⁻¹.toEuclideanLin (z - w)⟫ =
        ⟪z, p⟫ - ⟪z, q⟫ - ⟪w, p⟫ + ⟪w, q⟫ := by
      simp only [map_sub, inner_sub_left, inner_sub_right, p, q]; ring
    rw [hzw]; ring
  linarith

/-- Integrability of `y ↦ gaussianKernel C₁ z y * gaussianKernel C₂ w y` over `EuclideanSpace ℝ n`
when `C₁` and `C₂` are positive definite. -/
theorem integrable_gaussianKernel_mul {C₁ C₂ : Matrix n n ℝ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    (z w : EuclideanSpace ℝ n) :
    Integrable (fun y : EuclideanSpace ℝ n ↦ gaussianKernel C₁ z y * gaussianKernel C₂ w y)
      volume := by
  let M : Matrix n n ℝ := CFC.sqrt ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹)
  let C : Matrix n n ℝ := CFC.sqrt (C₁ ^ 2 + C₂ ^ 2)
  let v : EuclideanSpace ℝ n := M⁻¹.toEuclideanLin
    ((C₁ ^ 2)⁻¹.toEuclideanLin z + (C₂ ^ 2)⁻¹.toEuclideanLin w)
  have hM_sq_pd : ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).PosDef := (posDef_sq hC₁).inv.add (posDef_sq hC₂).inv
  have hM_pd : M.PosDef := posDef_cfc_sqrt hM_sq_pd
  rw [show (fun y : EuclideanSpace ℝ n ↦ gaussianKernel C₁ z y * gaussianKernel C₂ w y) =
      fun y ↦ gaussianKernel C z w * Real.exp (-‖M.toEuclideanLin y - v‖ ^ 2) from
    funext fun y ↦ gaussianKernel_mul_eq_exp_sub_norm_sq hC₁ hC₂ z w y]
  let e : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLE M hM_pd.det_pos.ne'
  have hint_exp : Integrable (fun u : EuclideanSpace ℝ n ↦ Real.exp (-‖u‖ ^ 2)) volume := by
    refine ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ n) (b := 1) (by simp) 0 0).norm).congr
      (ae_of_all _ fun u ↦ ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint_trans : Integrable (fun u : EuclideanSpace ℝ n ↦ Real.exp (-‖u - v‖ ^ 2)) volume := by
    have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ n ↦ u + -v) volume volume :=
      measurePreserving_add_right volume (-v)
    have hint : Integrable (fun u : EuclideanSpace ℝ n ↦ Real.exp (-‖u + -v‖ ^ 2)) volume :=
      hmp.integrable_comp_of_integrable hint_exp
    simpa [sub_eq_add_neg] using hint
  have hint_smul : Integrable (fun u : EuclideanSpace ℝ n ↦ Real.exp (-‖u - v‖ ^ 2))
      (ENNReal.ofReal |(e : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).det⁻¹| • volume) :=
    hint_trans.smul_measure ENNReal.ofReal_ne_top
  have hmap : Measure.map e volume =
      ENNReal.ofReal |(e : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).det⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.toLinearEquiv.isUnit_det'.ne_zero
  rw [← hmap] at hint_smul
  have hint_e : Integrable (fun y : EuclideanSpace ℝ n ↦ Real.exp (-‖e y - v‖ ^ 2)) volume :=
    (integrable_map_measure (by fun_prop :
        AEStronglyMeasurable (fun u : EuclideanSpace ℝ n ↦ Real.exp (-‖u - v‖ ^ 2)) _)
      e.continuous.measurable.aemeasurable).mp hint_smul
  have hfun_e : (fun y : EuclideanSpace ℝ n ↦ Real.exp (-‖e y - v‖ ^ 2)) =
      fun y ↦ Real.exp (-‖M.toEuclideanLin y - v‖ ^ 2) := by
    ext y; rw [Matrix.toEuclideanCLE_apply]
  rw [hfun_e] at hint_e
  exact hint_e.const_mul (gaussianKernel C z w)

/-- **Convolution integral of two Gaussian kernels**: for positive-definite matrices
`C₁, C₂ : Matrix n n ℝ` and `z, w : EuclideanSpace ℝ n`,
`∫ y, k^{C₁}(z, y) k^{C₂}(w, y) dy = (π^{d/2} / det((C₁²)⁻¹ + (C₂²)⁻¹)^{1/2}) k^C(z, w)`,
where `C = (C₁² + C₂²)^{1/2}`. -/
theorem integral_gaussianKernel_mul {C₁ C₂ : Matrix n n ℝ} (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef)
    (z w : EuclideanSpace ℝ n) :
    (∫ y : EuclideanSpace ℝ n, gaussianKernel C₁ z y * gaussianKernel C₂ w y) =
      (Real.pi ^ ((Fintype.card n : ℝ) / 2) /
        Real.sqrt ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).det) *
        gaussianKernel (CFC.sqrt (C₁ ^ 2 + C₂ ^ 2)) z w := by
  let M : Matrix n n ℝ := CFC.sqrt ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹)
  let C : Matrix n n ℝ := CFC.sqrt (C₁ ^ 2 + C₂ ^ 2)
  let v : EuclideanSpace ℝ n := M⁻¹.toEuclideanLin
    ((C₁ ^ 2)⁻¹.toEuclideanLin z + (C₂ ^ 2)⁻¹.toEuclideanLin w)
  have hM_sq_pd : ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).PosDef := (posDef_sq hC₁).inv.add (posDef_sq hC₂).inv
  have hM_pd : M.PosDef := posDef_cfc_sqrt hM_sq_pd
  rw [show (fun y : EuclideanSpace ℝ n ↦ gaussianKernel C₁ z y * gaussianKernel C₂ w y) =
      fun y ↦ gaussianKernel C z w * Real.exp (-‖M.toEuclideanLin y - v‖ ^ 2) from
    funext fun y ↦ gaussianKernel_mul_eq_exp_sub_norm_sq hC₁ hC₂ z w y,
    integral_const_mul, mul_comm (gaussianKernel C z w)]
  congr 1
  let e : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLE M hM_pd.det_pos.ne'
  have hcov : (∫ y : EuclideanSpace ℝ n, Real.exp (-‖M.toEuclideanLin y - v‖ ^ 2)) =
      (∫ u : EuclideanSpace ℝ n, Real.exp (-‖u - v‖ ^ 2) ∂(Measure.map e volume)) := by
    rw [integral_map e.continuous.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun u : EuclideanSpace ℝ n ↦ Real.exp (-‖u - v‖ ^ 2)) _)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change Real.exp (-‖M.toEuclideanLin y - v‖ ^ 2) = Real.exp (-‖e y - v‖ ^ 2)
    rw [Matrix.toEuclideanCLE_apply]
  rw [hcov]
  have hmap : Measure.map (e : EuclideanSpace ℝ n → EuclideanSpace ℝ n) volume =
      ENNReal.ofReal |(e : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).det⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.toLinearEquiv.isUnit_det'.ne_zero
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    integral_sub_right_eq_self (fun u : EuclideanSpace ℝ n ↦ Real.exp (-‖u‖ ^ 2)) v]
  have hint_std : (∫ u : EuclideanSpace ℝ n, Real.exp (-‖u‖ ^ 2)) =
      Real.pi ^ ((Fintype.card n : ℝ) / 2) := by
    simpa [finrank_euclideanSpace] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ n) (b := 1) one_pos
  have hdet_e : (e : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).det = M.det :=
    Matrix.det_toEuclideanCLE M hM_pd.det_pos.ne'
  have hdet_M : M.det = Real.sqrt ((C₁ ^ 2)⁻¹ + (C₂ ^ 2)⁻¹).det := by
    rw [hM_sq_pd.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hM_sq_pd.det_pos.le]
    rfl
  rw [hint_std, hdet_e, abs_inv, abs_of_pos hM_pd.det_pos, hdet_M, inv_mul_eq_div]

end MultiDimGaussian

end Papers.arxiv_2405_14429
