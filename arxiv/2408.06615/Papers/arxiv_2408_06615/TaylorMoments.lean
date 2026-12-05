module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2408_06615.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Analytic Gaussian Moments, Truncation Error, and Mixture Estimators

Exact Gaussian expectation and variance formulas for linear and quadratic Taylor approximations,
pointwise and finite-dimensional third-derivative quadratic Taylor truncation bounds, and
closed-form Gaussian mixture Taylor expectation and variance estimators (with separable
Hilbert-space quadratic/mixture counterparts in `HilbertTaylorMoments`).

## Main declarations

* `Papers.«arxiv-2408.06615».integrable_linearTaylorApprox_hilbertGaussian`,
  `Papers.«arxiv-2408.06615».integral_linearTaylorApprox_hilbertGaussian`,
  `Papers.«arxiv-2408.06615».variance_linearTaylorApprox_hilbertGaussian`:
  exact Hilbert-space Gaussian expectation and variance of linear Taylor approximations.
* `Papers.«arxiv-2408.06615».toEuclideanCLM_matrixPrecondHessian`,
  `Papers.«arxiv-2408.06615».integral_linearTaylorApprox_multivariateGaussian`,
  `Papers.«arxiv-2408.06615».variance_linearTaylorApprox_multivariateGaussian`,
  `Papers.«arxiv-2408.06615».integral_quadTaylorApprox_multivariateGaussian`,
  `Papers.«arxiv-2408.06615».variance_quadTaylorApprox_multivariateGaussian`:
  exact Euclidean Gaussian expectations and variances for linear and quadratic Taylor
  approximations.
* `Papers.«arxiv-2408.06615».abs_sub_quadTaylorApprox_le`,
  `Papers.«arxiv-2408.06615».integrable_abs_sub_quadTaylorApprox_multivariateGaussian`,
  `Papers.«arxiv-2408.06615».integral_abs_sub_quadTaylorApprox_multivariateGaussian_le`,
  `Papers.«arxiv-2408.06615».integral_abs_sub_quadTaylorApprox_gradient_hessian_le`:
  pointwise Hilbert-space and Gaussian $O(\mathrm{Tr}(\mathcal{C})^{3/2})$ third-derivative
  quadratic Taylor truncation error bounds.
* `Papers.«arxiv-2408.06615».mixtureTaylorMean_linearTaylorApprox_eq`,
  `Papers.«arxiv-2408.06615».mixtureTaylorMean_quadTaylorApprox_eq`,
  `Papers.«arxiv-2408.06615».integral_sq_linearTaylorApprox_multivariateGaussian`,
  `Papers.«arxiv-2408.06615».integral_sq_quadTaylorApprox_multivariateGaussian`,
  `Papers.«arxiv-2408.06615».mixtureTaylorVar_linearTaylorApprox_eq`,
  `Papers.«arxiv-2408.06615».mixtureTaylorVar_quadTaylorApprox_eq`:
  closed-form Gaussian mixture Taylor expectation, second-moment, and variance identities.

## Source correspondence

* `taylorgm_main.tex` Sections 2.1 and 3 (lines 127–180 and 250–288) of `arXiv:2408.06615v1`
  (Hilbert-space quadratic/mixture moments live in `HilbertTaylorMoments.lean`, and Section 2.2 PDE
  adjoint gradient and Hessian Lagrangian derivations live in `PdeAdjoint.lean`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### Hilbert-space Gaussian moments of linear Taylor approximations -/

section HilbertGaussianLinear

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- Under a Hilbert-space Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$, the linear Taylor
approximation $Q_{\mathrm{lin}}(m) = Q(\bar{m}) + \langle g, m - \bar{m} \rangle$ is integrable. -/
theorem integrable_linearTaylorApprox_hilbertGaussian
    (Q : M → ℝ) (mBar g : M) (C : M →L[ℝ] M) :
    Integrable (linearTaylorApprox Q mBar g) (hilbertGaussian mBar C) := by
  have heq : linearTaylorApprox Q mBar g = fun m ↦ (Q mBar - ⟪g, mBar⟫) + (innerSL ℝ g) m := by
    ext m; simp only [linearTaylorApprox_apply, inner_sub_right, innerSL_apply_apply]; ring
  exact heq ▸ (integrable_const _).add (IsGaussian.integrable_dual _ (innerSL ℝ g))

/-- Under a Hilbert-space Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$, the expectation of
the linear Taylor approximation expanded at $\bar{m}$ equals $Q(\bar{m})$. -/
theorem integral_linearTaylorApprox_hilbertGaussian
    (Q : M → ℝ) (mBar g : M) (C : M →L[ℝ] M) :
    ∫ m, linearTaylorApprox Q mBar g m ∂hilbertGaussian mBar C = Q mBar := by
  have heq : ∀ m, linearTaylorApprox Q mBar g m = (Q mBar - ⟪g, mBar⟫) + (innerSL ℝ g) m :=
    fun m ↦ by simp only [linearTaylorApprox_apply, inner_sub_right, innerSL_apply_apply]; ring
  simp_rw [heq]
  rw [integral_add (integrable_const _) (IsGaussian.integrable_dual _ (innerSL ℝ g)),
    integral_const, probReal_univ, one_smul,
    (innerSL ℝ g).integral_comp_id_comm IsGaussian.integrable_id,
    integral_hilbertGaussian, innerSL_apply_apply]
  ring

/-- Under a Hilbert-space Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$ with positive
trace-class covariance operator $\mathcal{C}$, the variance of the linear Taylor approximation
expanded at $\bar{m}$ with gradient $g$ equals $\langle g, \mathcal{C} g \rangle$. -/
theorem variance_linearTaylorApprox_hilbertGaussian
    (Q : M → ℝ) (mBar g : M) {C : M →L[ℝ] M} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    Var[linearTaylorApprox Q mBar g; hilbertGaussian mBar C] = ⟪g, C g⟫ := by
  set ν := hilbertGaussian mBar C
  have hmem : MemLp (fun m : M ↦ ⟪g, m - mBar⟫) 2 ν := by
    have heq : (fun m : M ↦ ⟪g, m - mBar⟫) = fun m ↦ (innerSL ℝ g) m - ⟪g, mBar⟫ := by
      ext m; simp [inner_sub_right]
    exact heq ▸ (IsGaussian.memLp_dual ν (innerSL ℝ g) 2 (by norm_num)).sub (memLp_const _)
  have hmean0 : ∫ m, ⟪g, m - mBar⟫ ∂ν = 0 := by
    have h := integral_linearTaylorApprox_hilbertGaussian Q mBar g C
    simp_rw [linearTaylorApprox_apply] at h
    rw [integral_add (integrable_const _) (hmem.integrable one_le_two),
      integral_const, probReal_univ, one_smul] at h
    linarith
  rw [linearTaylorApprox_def, variance_const_add (hX := hmem.aestronglyMeasurable),
    variance_eq_integral hmem.aemeasurable, hmean0]
  have hcov := inner_centeredCovarianceOperator_eq_integral (μ := ν) IsGaussian.memLp_two_id g g
  rw [centeredCovarianceOperator_hilbertGaussian mBar hpos htc, integral_id_hilbertGaussian] at hcov
  rw [real_inner_comm, hcov]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [sub_zero, real_inner_comm]; ring

end HilbertGaussianLinear

/-! ### Finite-dimensional Gaussian moments of linear and quadratic Taylor approximations -/

private lemma memLp_linQuad1D_gaussianReal_zero_one (c lam : ℝ) :
    MemLp (fun t : ℝ ↦ c * t + (1 / 2 : ℝ) * lam * t ^ 2) 2 (gaussianReal 0 1) := by
  let q : Polynomial ℝ :=
    Polynomial.C c * Polynomial.X + Polynomial.C ((1 / 2 : ℝ) * lam) * Polynomial.X ^ 2
  exact (TauCeti.memLp_two_eval_gaussianReal 0 1 q).ae_eq (.of_forall fun t ↦ by simp [q])

private lemma integral_linQuad1D_gaussianReal_zero_one (c lam : ℝ) :
    ∫ t : ℝ, (c * t + (1 / 2 : ℝ) * lam * t ^ 2) ∂gaussianReal 0 1 = (1 / 2 : ℝ) * lam := by
  have h1 : Integrable (fun t : ℝ ↦ c * t) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 1).const_mul c |>.congr (.of_forall fun t ↦ by simp)
  have h2 : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * lam * t ^ 2) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul ((1 / 2 : ℝ) * lam)
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal]
  simp

private lemma variance_linQuad1D_gaussianReal_zero_one (c lam : ℝ) :
    Var[fun t : ℝ ↦ c * t + (1 / 2 : ℝ) * lam * t ^ 2; gaussianReal 0 1] =
      c ^ 2 + (1 / 2 : ℝ) * lam ^ 2 := by
  have hm3 : ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have hm4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hv := variance_eq_sub (memLp_linQuad1D_gaussianReal_zero_one c lam)
  rw [integral_linQuad1D_gaussianReal_zero_one] at hv
  have h2 : Integrable (fun t : ℝ ↦ c ^ 2 * t ^ 2) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul (c ^ 2)
  have h3 : Integrable (fun t : ℝ ↦ c * lam * t ^ 3) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 3).const_mul (c * lam)
  have h23 : Integrable (fun t : ℝ ↦ c ^ 2 * t ^ 2 + c * lam * t ^ 3) (gaussianReal 0 1) :=
    h2.add h3
  have h4 : Integrable (fun t : ℝ ↦ (1 / 4 : ℝ) * lam ^ 2 * t ^ 4) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul ((1 / 4 : ℝ) * lam ^ 2)
  have hsq : ∀ t : ℝ, ((fun s : ℝ ↦ c * s + (1 / 2 : ℝ) * lam * s ^ 2) ^ 2) t =
      (c ^ 2 * t ^ 2 + c * lam * t ^ 3) + (1 / 4 : ℝ) * lam ^ 2 * t ^ 4 := fun t ↦ by
    dsimp [Pi.pow_apply]; ring
  rw [hv]; simp_rw [hsq]; rw [integral_add h23 h4, integral_add h2 h3]
  simp only [integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal, hm3, hm4,
    NNReal.coe_one]; ring

private lemma eval_integral_pi_gaussianReal {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : Continuous f) (i : ι) :
    ∫ z : ι → ℝ, f (z i) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ t : ℝ, f t ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm

section EuclideanGaussianMoments
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operator bridge identifying `Matrix.toEuclideanCLM (matrixPrecondHessian C H2)` with the
Hilbert-space `covPrecondHessian` built from `CFC.sqrt C` and `H2`. -/
theorem toEuclideanCLM_matrixPrecondHessian (C H2 : Matrix ι ι ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixPrecondHessian C H2) =
      covPrecondHessian (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) := by
  rw [matrixPrecondHessian_def, covPrecondHessian_def, map_mul, map_mul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

private def gaussianBasisMap (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (z : ι → ℝ) : EuclideanSpace ℝ ι :=
  mBar + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) (∑ i, z i • b i)

private lemma continuous_gaussianBasisMap (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) : Continuous (gaussianBasisMap mBar C b) := by
  unfold gaussianBasisMap; fun_prop

private lemma multivariateGaussian_eq_map_pi_basis (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    multivariateGaussian mBar C =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (gaussianBasisMap mBar C b) := by
  dsimp only [multivariateGaussian, gaussianBasisMap]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

private lemma inner_sqrt_precond_eq {C H2 : Matrix ι ι ℝ} (ξ : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H2 (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) ξ),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) ξ⟫ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixPrecondHessian C H2) ξ, ξ⟫ := by
  have hsymm : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)) :=
    (CFC.sqrt_nonneg C).isSelfAdjoint.map _
  rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hsymm.adjoint_eq,
    real_inner_comm, toEuclideanCLM_matrixPrecondHessian, covPrecondHessian_apply]

private lemma inner_eigenvectorBasis_sum {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (z : ι → ℝ) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H (∑ i, z i • hH.eigenvectorBasis i),
        ∑ i, z i • hH.eigenvectorBasis i⟫ = ∑ i, hH.eigenvalues i * (z i) ^ 2 := by
  have heig (i : ι) : Matrix.toEuclideanCLM (𝕜 := ℝ) H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i) • hH.eigenvectorBasis i := by ext k; simp
  have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal
  rw [map_sum]
  simp_rw [map_smul, heig, smul_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, horth]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [sq]; ring
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Under a multivariate Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$ on $\mathbb{R}^n$,
the expectation of the linear Taylor approximation expanded at $\bar{m}$ equals $Q(\bar{m})$. -/
theorem integral_linearTaylorApprox_multivariateGaussian (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) :
    ∫ m, linearTaylorApprox Q mBar g m ∂multivariateGaussian mBar C = Q mBar := by
  have heq : ∀ m, linearTaylorApprox Q mBar g m = (Q mBar - ⟪g, mBar⟫) + (innerSL ℝ g) m :=
    fun m ↦ by simp only [linearTaylorApprox_apply, inner_sub_right, innerSL_apply_apply]; ring
  simp_rw [heq]
  rw [integral_add (integrable_const _) (IsGaussian.integrable_dual _ (innerSL ℝ g)),
    integral_const, probReal_univ, one_smul,
    (innerSL ℝ g).integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, innerSL_apply_apply]; ring

/-- Under a multivariate Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$ with positive
semidefinite covariance matrix $\mathcal{C}$, the variance of the linear Taylor approximation
expanded at $\bar{m}$ with gradient $g$ equals $\langle g, \mathcal{C} g \rangle$. -/
theorem variance_linearTaylorApprox_multivariateGaussian (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    Var[linearTaylorApprox Q mBar g; multivariateGaussian mBar C] =
      ⟪g, Matrix.toEuclideanLin C g⟫ := by
  have heq : linearTaylorApprox Q mBar g = fun m ↦ (Q mBar - ⟪g, mBar⟫) + ⟪g, m⟫ := by
    ext m; simp only [linearTaylorApprox_apply, inner_sub_right]; ring
  rw [heq, variance_const_add (hX := Continuous.aestronglyMeasurable (by fun_prop)),
    ← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id g g,
    covarianceBilin_multivariateGaussian hC, ← Matrix.inner_toEuclideanCLM,
    Matrix.toEuclideanCLM_apply]

private lemma quadTaylorApprox_comp_gaussianBasisMap (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : EuclideanSpace ℝ ι) (C H2 : Matrix ι ι ℝ)
    (hH : (CFC.sqrt C * H2 * CFC.sqrt C).IsHermitian) (z : ι → ℝ) :
    quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2)
        (gaussianBasisMap mBar C hH.eigenvectorBasis z) =
      Q mBar + ∑ i, (⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) g, hH.eigenvectorBasis i⟫ * z i +
        (1 / 2 : ℝ) * hH.eigenvalues i * (z i) ^ 2) := by
  have hsymm : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)) :=
    (CFC.sqrt_nonneg C).isSelfAdjoint.map _
  rw [gaussianBasisMap, quadTaylorApprox_apply, add_sub_cancel_left, inner_sqrt_precond_eq]
  simp only [matrixPrecondHessian_def]
  rw [inner_eigenvectorBasis_sum hH z, ← ContinuousLinearMap.adjoint_inner_left, hsymm.adjoint_eq,
    inner_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (Q mBar + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]; ring)

/-- Under a multivariate Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$ on $\mathbb{R}^n$,
the expectation of the quadratic Taylor approximation expanded at $\bar{m}$ with Hessian matrix
$H_2$ equals $Q(\bar{m}) + \frac{1}{2}\mathrm{Tr}(\mathcal{C}^{1/2} H_2 \mathcal{C}^{1/2})$. -/
theorem integral_quadTaylorApprox_multivariateGaussian (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : EuclideanSpace ℝ ι) (C H2 : Matrix ι ι ℝ) :
    ∫ m, quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) m
        ∂multivariateGaussian mBar C =
      Q mBar + (1 / 2 : ℝ) * (matrixPrecondHessian C H2).trace := by
  let Hsym : Matrix ι ι ℝ := (1 / 2 : ℝ) • (H2 + H2ᵀ)
  have hsym : Hsym.IsSymm := by
    ext i j; simp only [Hsym, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]; ring
  have hquad_eq (y : EuclideanSpace ℝ ι) :
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H2 y, y⟫ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Hsym y, y⟫ := by
    have ht : ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H2ᵀ y, y⟫ =
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H2 y, y⟫ := by
      rw [real_inner_comm, Matrix.inner_toEuclideanCLM, real_inner_comm,
        Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    simp only [Hsym, map_smul, map_add, smul_apply, add_apply, inner_smul_left, inner_add_left,
      RCLike.conj_to_real, ht]; ring
  have htr_eq : (matrixPrecondHessian C H2).trace = (matrixPrecondHessian C Hsym).trace := by
    have hsc : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
      simpa [Matrix.star_eq_conjTranspose] using (CFC.sqrt_nonneg C).star_eq
    have h1 : (CFC.sqrt C * H2ᵀ * CFC.sqrt C).trace = (CFC.sqrt C * H2 * CFC.sqrt C).trace := by
      rw [← Matrix.trace_transpose (CFC.sqrt C * H2ᵀ * CFC.sqrt C), Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hsc, Matrix.mul_assoc]
    simp only [matrixPrecondHessian_def, Hsym, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h1, smul_eq_mul]; ring
  have hfn_eq : quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) =
      quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) Hsym) := by
    ext m; simp only [quadTaylorApprox_apply, hquad_eq]
  rw [hfn_eq, htr_eq]
  let hH := Matrix.isHermitian_sqrt_mul_mul_sqrt C (Matrix.isHermitian_iff_isSymm.mpr hsym)
  let P := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hq_cont : Continuous (quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) Hsym)) := by
    rw [quadTaylorApprox_def]; fun_prop
  rw [multivariateGaussian_eq_map_pi_basis mBar C hH.eigenvectorBasis,
    integral_map (continuous_gaussianBasisMap mBar C hH.eigenvectorBasis).aemeasurable
      hq_cont.aestronglyMeasurable]
  simp_rw [quadTaylorApprox_comp_gaussianBasisMap Q mBar g C Hsym hH]
  let f : ι → (ι → ℝ) → ℝ := fun i z ↦
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) g, hH.eigenvectorBasis i⟫ * z i +
      (1 / 2 : ℝ) * hH.eigenvalues i * (z i) ^ 2
  have hf_int (i : ι) : Integrable (f i) P :=
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      ((memLp_linQuad1D_gaussianReal_zero_one _ _).integrable one_le_two)
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ ↦ hf_int i),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ ↦ hf_int i]
  have heval (i : ι) : ∫ z, f i z ∂P = (1 / 2 : ℝ) * hH.eigenvalues i := by
    dsimp only [f, P]
    rw [eval_integral_pi_gaussianReal (f := fun t ↦ _ * t + _ * t ^ 2) (by fun_prop) i,
      integral_linQuad1D_gaussianReal_zero_one]
  simp_rw [heval, ← Finset.mul_sum, matrixPrecondHessian_def]
  rw [show (CFC.sqrt C * Hsym * CFC.sqrt C).trace = ∑ i, hH.eigenvalues i from
    hH.trace_eq_sum_eigenvalues]

private lemma memLp_two_quadTaylorApprox_symm (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) {H2 : Matrix ι ι ℝ} (hH2 : H2.IsSymm) :
    MemLp (quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2)) 2
      (multivariateGaussian mBar C) := by
  let hH := Matrix.isHermitian_sqrt_mul_mul_sqrt C (Matrix.isHermitian_iff_isSymm.mpr hH2)
  let b := hH.eigenvectorBasis
  have hq_cont : Continuous (quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2)) := by
    rw [quadTaylorApprox_def]; fun_prop
  rw [multivariateGaussian_eq_map_pi_basis mBar C b,
    memLp_map_measure_iff hq_cont.aestronglyMeasurable
      (continuous_gaussianBasisMap mBar C b).aemeasurable]
  have hcomp : quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) ∘
      gaussianBasisMap mBar C b = fun z : ι → ℝ ↦ Q mBar + ∑ i,
        (⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) g, b i⟫ * z i +
          (1 / 2 : ℝ) * hH.eigenvalues i * (z i) ^ 2) :=
    funext (quadTaylorApprox_comp_gaussianBasisMap Q mBar g C H2 hH)
  rw [hcomp]
  exact (memLp_const _).add (memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_linQuad1D_gaussianReal_zero_one _ _).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i))

/-- Under a multivariate Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$ with positive
semidefinite covariance $\mathcal{C}$ and symmetric Hessian matrix $H_2$, the variance of the
quadratic Taylor approximation equals
$\langle g, \mathcal{C} g \rangle + \frac{1}{2}\mathrm{Tr}(\mathcal{H}^2)$, where
$\mathcal{H} = \mathcal{C}^{1/2} H_2 \mathcal{C}^{1/2}$. -/
theorem variance_quadTaylorApprox_multivariateGaussian
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : EuclideanSpace ℝ ι)
    {C H2 : Matrix ι ι ℝ} (hC : C.PosSemidef) (hH2 : H2.IsSymm) :
    Var[quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2);
        multivariateGaussian mBar C] =
      ⟪g, Matrix.toEuclideanLin C g⟫ + (1 / 2 : ℝ) * (matrixPrecondHessian C H2 ^ 2).trace := by
  let hH := Matrix.isHermitian_sqrt_mul_mul_sqrt C (Matrix.isHermitian_iff_isSymm.mpr hH2)
  let b := hH.eigenvectorBasis
  have hq_cont : Continuous (quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2)) := by
    rw [quadTaylorApprox_def]; fun_prop
  rw [multivariateGaussian_eq_map_pi_basis mBar C b,
    variance_map hq_cont.aemeasurable (continuous_gaussianBasisMap mBar C b).aemeasurable]
  let X : ι → ℝ → ℝ := fun i t ↦
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) g, b i⟫ * t +
      (1 / 2 : ℝ) * hH.eigenvalues i * t ^ 2
  have hX (i : ι) : MemLp (X i) 2 (gaussianReal 0 1) := memLp_linQuad1D_gaussianReal_zero_one _ _
  have hsum_mem : MemLp (fun z : ι → ℝ ↦ ∑ i, X i (z i)) 2
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    memLp_finsetSum Finset.univ fun i _ ↦
      (hX i).comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i)
  have hcomp : quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) ∘
      gaussianBasisMap mBar C b = fun z : ι → ℝ ↦ Q mBar + ∑ i, X i (z i) :=
    funext (quadTaylorApprox_comp_gaussianBasisMap Q mBar g C H2 hH)
  rw [hcomp, variance_const_add (hX := hsum_mem.aestronglyMeasurable),
    show (fun z : ι → ℝ ↦ ∑ i, X i (z i)) = ∑ i, fun z : ι → ℝ ↦ X i (z i) by ext; simp,
    variance_sum_pi hX]
  simp_rw [X, variance_linQuad1D_gaussianReal_zero_one, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [b.sum_sq_inner_left, ← real_inner_self_eq_norm_sq]
    have hsymm : IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)) :=
      (CFC.sqrt_nonneg C).isSelfAdjoint.map _
    rw [← ContinuousLinearMap.adjoint_inner_right, hsymm.adjoint_eq,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self _ hC.nonneg, Matrix.toEuclideanCLM_apply]
  · rw [matrixPrecondHessian_def, sq, hH.trace_mul_self_eq_sum_eigenvalues_sq]

end EuclideanGaussianMoments

/-! ### Third-derivative quadratic Taylor truncation bound -/

section ThirdOrderTruncation

/-- Pointwise quadratic Taylor remainder bound on a real Hilbert space: if $Q : M \to \mathbb{R}$
is $C^3$ with $\sup_m \|D^3 Q(m)\| \le K$, and $g \in M$ and $H_2 : M \to_L[\mathbb{R}] M$
represent the first and second Fréchet derivatives of $Q$ at $\bar{m}$, then
$|Q(m) - Q_{\mathrm{quad}}(m)| \le \frac{K}{6}\|m - \bar{m}\|^3$ for every $m \in M$. -/
theorem abs_sub_quadTaylorApprox_le {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {Q : M → ℝ} (hQ : ContDiff ℝ 3 Q) {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K)
    (mBar g : M) (H2 : M →L[ℝ] M)
    (hg : ∀ y, ⟪g, y⟫ = fderiv ℝ Q mBar y)
    (hH2 : ∀ y, ⟪H2 y, y⟫ = fderiv ℝ (fderiv ℝ Q) mBar y y) (m : M) :
    |Q m - quadTaylorApprox Q mBar g H2 m| ≤ (K / 6) * ‖m - mBar‖ ^ 3 := by
  set y := m - mBar
  have hm : m = mBar + y := (add_sub_cancel mBar m).symm
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (x := mBar) (y := y) (n := 2)
    (f := Q) (fun _ _ ↦ hQ.contDiffAt)
  have h2 : iteratedFDeriv ℝ 2 Q mBar (fun _ ↦ y) = ⟪H2 y, y⟫ := by
    have hfin2 : (fun _ : Fin 2 ↦ y) = ![y, y] := by ext i; fin_cases i <;> rfl
    rw [hfin2, ← TauCeti.continuousMultilinearCurryFin2_apply ℝ M ℝ,
      TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, hH2]
  have hsum : (∑ k ∈ Finset.range 3, (k.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ k Q mBar (fun _ ↦ y)) = quadTaylorApprox Q mBar g H2 m := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply, smul_eq_mul, h2, ← hg y, quadTaylorApprox_apply, y]
    norm_num
  rw [hm] at hsum ⊢
  rw [htaylor, hsum, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hfac : ((Nat.factorial 2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by norm_num [Nat.factorial]
  rw [hfac, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 • iteratedFDeriv ℝ 3 Q (mBar + t • y) (fun _ ↦ y)‖ ≤
        (1 - t) ^ 2 * (K * ‖y‖ ^ 3) := fun t _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
      (sq_nonneg _)
    rw [Finset.prod_const, Finset.card_fin]
    exact mul_le_mul_of_nonneg_right (hK _) (pow_nonneg (norm_nonneg _) 3)
  have hint_norm : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ 2 • iteratedFDeriv ℝ 3 Q (mBar + t • y) (fun _ ↦ y)‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (K * ‖y‖ ^ 3) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall hbound)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint_eval : (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * (K * ‖y‖ ^ 3)) = (K * ‖y‖ ^ 3) / 3 := by
    rw [intervalIntegral.integral_mul_const]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ 3 / 3)) ((1 - t) ^ 2) t := fun t _ ↦
      ((((hasDerivAt_id t).const_sub 1).pow 3).div_const 3).neg.congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    ring
  exact (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans_eq
    (by rw [hint_eval]; simp only [y]; ring)

section EuclideanTruncation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma fourth_moment_norm_sub_multivariateGaussian_le
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    ∫ m, ‖m - mBar‖ ^ 4 ∂multivariateGaussian mBar C ≤ 3 * C.trace ^ 2 := by
  let H2 : Matrix ι ι ℝ := (2 : ℝ) • 1
  have hH2 : H2.IsSymm := by ext i j; simp [H2, Matrix.one_apply, eq_comm]
  have hq : quadTaylorApprox (fun _ ↦ 0) mBar 0 (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) =
      fun m ↦ ‖m - mBar‖ ^ 2 := by
    ext m; simp [quadTaylorApprox_apply, H2, map_smul, inner_smul_left]
  have hprec : matrixPrecondHessian C H2 = (2 : ℝ) • C := by
    simp [matrixPrecondHessian_def, H2, CFC.sqrt_mul_sqrt_self C hC.nonneg]
  have hv := variance_eq_sub (memLp_two_quadTaylorApprox_symm (fun _ ↦ 0) mBar 0 C hH2)
  rw [integral_quadTaylorApprox_multivariateGaussian,
    variance_quadTaylorApprox_multivariateGaussian _ mBar 0 hC hH2] at hv
  simp only [hq, hprec, map_zero, inner_zero_left, zero_add, Matrix.trace_smul, smul_eq_mul] at hv
  have hpow4 : (multivariateGaussian mBar C)[(fun m ↦ ‖m - mBar‖ ^ 2) ^ 2] =
      ∫ m, ‖m - mBar‖ ^ 4 ∂multivariateGaussian mBar C :=
    integral_congr_ae (.of_forall fun m ↦ by dsimp [Pi.pow_apply]; ring)
  have hcs : (C ^ 2).trace ≤ C.trace ^ 2 := by rw [sq]; exact hC.trace_mul_self_le_trace_sq
  have hsq : (((2 : ℝ) • C) ^ 2).trace = 4 * (C ^ 2).trace := by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul]; norm_num
  linarith

/-- Under a multivariate Gaussian measure $\mathcal{N}(\bar{m}, \mathcal{C})$, the quadratic Taylor
truncation error $|Q - Q_{\mathrm{quad}}|$ of any $C^3$ function $Q$ with bounded third Fréchet
derivative is integrable. -/
theorem integrable_abs_sub_quadTaylorApprox_multivariateGaussian
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ : ContDiff ℝ 3 Q) {K : ℝ}
    (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K) (mBar g : EuclideanSpace ℝ ι) (C H2 : Matrix ι ι ℝ)
    (hg : ∀ y, ⟪g, y⟫ = fderiv ℝ Q mBar y)
    (hH2 : ∀ y, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H2 y, y⟫ = fderiv ℝ (fderiv ℝ Q) mBar y y) :
    Integrable (fun m ↦ |Q m - quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) m|)
      (multivariateGaussian mBar C) := by
  set ν := multivariateGaussian mBar C
  have hsub3 : MemLp (fun m : EuclideanSpace ℝ ι ↦ m - mBar) (3 : ℕ) ν :=
    (IsGaussian.memLp_id ν 3 (by norm_num)).sub (memLp_const mBar)
  have hdom : Integrable (fun m : EuclideanSpace ℝ ι ↦ (K / 6) * ‖m - mBar‖ ^ 3) ν :=
    (hsub3.integrable_norm_pow (by norm_num)).const_mul (K / 6)
  have hcont : Continuous (fun m ↦
      |Q m - quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) m|) := by
    have hQc : Continuous Q := hQ.continuous
    simp_rw [quadTaylorApprox_apply]; fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_sub_quadTaylorApprox_le hQ hK mBar g _ hg hH2 m

/-- Global third-derivative Gaussian expectation bound for the quadratic Taylor approximation on
$\mathbb{R}^n$: if $Q$ is $C^3$ with $\sup_m \|D^3 Q(m)\| \le K$ and $\mathcal{C}$ is positive
semidefinite, then
$\mathbb{E}_{\nu}[|Q - Q_{\mathrm{quad}}|] \le \sqrt{3}\, K\, \mathrm{Tr}(\mathcal{C})^{3/2}$. -/
theorem integral_abs_sub_quadTaylorApprox_multivariateGaussian_le
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ : ContDiff ℝ 3 Q) {K : ℝ}
    (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K) (mBar g : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (H2 : Matrix ι ι ℝ)
    (hg : ∀ y, ⟪g, y⟫ = fderiv ℝ Q mBar y)
    (hH2 : ∀ y, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) H2 y, y⟫ = fderiv ℝ (fderiv ℝ Q) mBar y y) :
    ∫ m, |Q m - quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) m|
        ∂multivariateGaussian mBar C ≤ √3 * K * C.trace ^ ((3 : ℝ) / 2) := by
  set ν := multivariateGaussian mBar C
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK mBar)
  have htr0 : 0 ≤ C.trace := by
    rw [show C.trace = ∑ i, hC.isHermitian.eigenvalues i from
      hC.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hC.eigenvalues_nonneg i
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun m ↦ m - mBar
  have hf3 : MemLp f 3 ν := (IsGaussian.memLp_id ν 3 (by norm_num)).sub (memLp_const mBar)
  have hf4 : MemLp f 4 ν := (IsGaussian.memLp_id ν 4 (by norm_num)).sub (memLp_const mBar)
  have hstep1 : (∫ m, |Q m - quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) m| ∂ν) ≤
      (K / 6) * ∫ m, ‖m - mBar‖ ^ 3 ∂ν :=
    (integral_mono (integrable_abs_sub_quadTaylorApprox_multivariateGaussian hQ hK mBar g C H2 hg
      hH2) ((hf3.integrable_norm_pow (by norm_num)).const_mul _) fun m ↦
      abs_sub_quadTaylorApprox_le hQ hK mBar g _ hg hH2 m).trans_eq (integral_const_mul _ _)
  have hlp := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := f) (p := 3) (q := 4) (by norm_num)
  rw [hf3.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hf4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hlp
  simp only [ENNReal.toReal_ofNat, f, show ((3 : ℝ) : ℝ) = (3 : ℕ) by norm_num,
    show ((4 : ℝ) : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hlp
  have hI3_nn : 0 ≤ ∫ m, ‖m - mBar‖ ^ 3 ∂ν :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  have hI4_nn : 0 ≤ ∫ m, ‖m - mBar‖ ^ 4 ∂ν :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  rw [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI4_nn _)] at hlp
  have hcs : (∫ m, ‖m - mBar‖ ^ 3 ∂ν) ^ 4 ≤ (∫ m, ‖m - mBar‖ ^ 4 ∂ν) ^ 3 := by
    have h12 := pow_le_pow_left₀ (Real.rpow_nonneg hI3_nn _) hlp 12
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hI3_nn, ← Real.rpow_natCast, ← Real.rpow_mul hI4_nn,
      show ((3 : ℕ) : ℝ)⁻¹ * (12 : ℕ) = (4 : ℕ) by norm_num,
      show ((4 : ℕ) : ℝ)⁻¹ * (12 : ℕ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast] at h12
  have hc3 : (∫ m, ‖m - mBar‖ ^ 3 ∂ν) ^ 4 ≤ 27 * C.trace ^ 6 :=
    hcs.trans ((pow_le_pow_left₀ hI4_nn
      (fourth_moment_norm_sub_multivariateGaussian_le mBar hC) 3).trans_eq (by ring))
  have hrhs_nn : 0 ≤ √3 * K * C.trace ^ ((3 : ℝ) / 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK0) (Real.rpow_nonneg htr0 _)
  refine hstep1.trans (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hrhs_nn ?_)
  have hrp : (C.trace ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) = C.trace ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htr0,
      show (3 : ℝ) / 2 * (4 : ℕ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq3 : (√3 : ℝ) ^ 4 = 9 := by
    rw [show (√3 : ℝ) ^ 4 = ((√3 : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, mul_pow, mul_pow, hsq3, hrp]
  have hmul := mul_le_mul_of_nonneg_left hc3
    (pow_nonneg (div_nonneg hK0 (by norm_num : (0 : ℝ) ≤ 6)) 4)
  have htr6_nn : 0 ≤ K ^ 4 * C.trace ^ 6 := by positivity
  nlinarith

/-- Parameter-free specialization of `integral_abs_sub_quadTaylorApprox_multivariateGaussian_le`
using the canonical Riesz gradient `gradient Q mBar` and Hessian operator
`TauCeti.hessianOperator Q mBar`. -/
theorem integral_abs_sub_quadTaylorApprox_gradient_hessian_le
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ : ContDiff ℝ 3 Q) {K : ℝ}
    (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K) (mBar : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    ∫ m, |Q m - quadTaylorApprox Q mBar (gradient Q mBar) (TauCeti.hessianOperator Q mBar) m|
        ∂multivariateGaussian mBar C ≤ √3 * K * C.trace ^ ((3 : ℝ) / 2) := by
  let H2 : Matrix ι ι ℝ := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
    (TauCeti.hessianOperator Q mBar)
  have hH2_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) H2 = TauCeti.hessianOperator Q mBar :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply _
  rw [← hH2_eq]
  exact integral_abs_sub_quadTaylorApprox_multivariateGaussian_le hQ hK mBar (gradient Q mBar) hC
    H2 (fun y ↦ inner_gradient_left)
    (fun y ↦ by rw [hH2_eq]; exact TauCeti.inner_hessianOperator_left Q mBar y y)

end EuclideanTruncation
end ThirdOrderTruncation

/-! ### Section 3: Mixture Taylor expectation, second-moment, and variance closed forms -/

section MixtureTaylorMoments
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Closed-form identity for the linear Gaussian mixture Taylor expectation estimator:
$\sum_i w_i \mathbb{E}_{\nu_i}[Q_{\mathrm{lin},i}] = \sum_i w_i Q(\bar{m}_i)$. -/
theorem mixtureTaylorMean_linearTaylorApprox_eq (w : StdSimplex ℝ≥0 κ)
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : κ → EuclideanSpace ℝ ι) (C : κ → Matrix ι ι ℝ) :
    mixtureTaylorMean w (fun i ↦ multivariateGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) = linearMixtureMean w Q mBar := by
  rw [mixtureTaylorMean_def, linearMixtureMean_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_linearTaylorApprox_multivariateGaussian]

/-- Closed-form identity for the quadratic Gaussian mixture Taylor expectation estimator:
$\sum_i w_i \mathbb{E}_{\nu_i}[Q_{\mathrm{quad},i}] =
\sum_i w_i (Q(\bar{m}_i) + \frac{1}{2}\mathrm{Tr}(\mathcal{H}_i))$. -/
theorem mixtureTaylorMean_quadTaylorApprox_eq (w : StdSimplex ℝ≥0 κ)
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : κ → EuclideanSpace ℝ ι) (C H2 : κ → Matrix ι ι ℝ) :
    mixtureTaylorMean w (fun i ↦ multivariateGaussian (mBar i) (C i))
        (fun i ↦ quadTaylorApprox Q (mBar i) (g i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (H2 i))) =
      quadMixtureMean w Q mBar (fun i ↦ (matrixPrecondHessian (C i) (H2 i)).trace) := by
  rw [mixtureTaylorMean_def, quadMixtureMean_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_quadTaylorApprox_multivariateGaussian]

/-- Exact Gaussian second moment of the linear Taylor approximation:
$\mathbb{E}_{\nu}[Q_{\mathrm{lin}}^2] = Q(\bar{m})^2 + \langle g, \mathcal{C} g \rangle$. -/
theorem integral_sq_linearTaylorApprox_multivariateGaussian (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    ∫ m, (linearTaylorApprox Q mBar g m) ^ 2 ∂multivariateGaussian mBar C =
      (Q mBar) ^ 2 + ⟪g, Matrix.toEuclideanLin C g⟫ := by
  have hmem : MemLp (linearTaylorApprox Q mBar g) 2 (multivariateGaussian mBar C) := by
    have heq : linearTaylorApprox Q mBar g =
        quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix ι ι ℝ)) := by
      ext m; rw [map_zero, quadTaylorApprox_zero_hessian]
    exact heq ▸ memLp_two_quadTaylorApprox_symm Q mBar g C Matrix.isSymm_zero
  have hv := variance_eq_sub hmem
  rw [integral_linearTaylorApprox_multivariateGaussian,
    variance_linearTaylorApprox_multivariateGaussian Q mBar g hC] at hv
  simpa [Pi.pow_apply] using
    (by linarith : (multivariateGaussian mBar C)[linearTaylorApprox Q mBar g ^ 2] =
      (Q mBar) ^ 2 + ⟪g, Matrix.toEuclideanLin C g⟫)

/-- Exact Gaussian second moment of the quadratic Taylor approximation for symmetric $H_2$:
$\mathbb{E}_{\nu}[Q_{\mathrm{quad}}^2] =
(Q(\bar{m}) + \frac{1}{2}\mathrm{Tr}(\mathcal{H}))^2 + \langle g, \mathcal{C} g \rangle +
\frac{1}{2}\mathrm{Tr}(\mathcal{H}^2)$. -/
theorem integral_sq_quadTaylorApprox_multivariateGaussian (Q : EuclideanSpace ℝ ι → ℝ)
    (mBar g : EuclideanSpace ℝ ι) {C H2 : Matrix ι ι ℝ} (hC : C.PosSemidef) (hH2 : H2.IsSymm) :
    ∫ m, (quadTaylorApprox Q mBar g (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) m) ^ 2
        ∂multivariateGaussian mBar C =
      (Q mBar + (1 / 2 : ℝ) * (matrixPrecondHessian C H2).trace) ^ 2 +
        ⟪g, Matrix.toEuclideanLin C g⟫ + (1 / 2 : ℝ) * (matrixPrecondHessian C H2 ^ 2).trace := by
  have hv := variance_eq_sub (memLp_two_quadTaylorApprox_symm Q mBar g C hH2)
  rw [integral_quadTaylorApprox_multivariateGaussian,
    variance_quadTaylorApprox_multivariateGaussian Q mBar g hC hH2] at hv
  simpa [Pi.pow_apply] using
    (by linarith : (multivariateGaussian mBar C)[quadTaylorApprox Q mBar g
      (Matrix.toEuclideanCLM (𝕜 := ℝ) H2) ^ 2] =
      (Q mBar + (1 / 2 : ℝ) * (matrixPrecondHessian C H2).trace) ^ 2 +
        ⟪g, Matrix.toEuclideanLin C g⟫ + (1 / 2 : ℝ) * (matrixPrecondHessian C H2 ^ 2).trace)

/-- Closed-form identity for the linear Gaussian mixture Taylor variance estimator
$\widehat{V}_{\mathrm{lin},\mathrm{GM}}$. -/
theorem mixtureTaylorVar_linearTaylorApprox_eq (w : StdSimplex ℝ≥0 κ)
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : κ → EuclideanSpace ℝ ι) {C : κ → Matrix ι ι ℝ}
    (hC : ∀ i, 0 < w.weights i → (C i).PosSemidef) :
    mixtureTaylorVar w (fun i ↦ multivariateGaussian (mBar i) (C i))
        (fun i ↦ linearTaylorApprox Q (mBar i) (g i)) =
      (∑ i, (w.weights i : ℝ) * ((Q (mBar i)) ^ 2 + ⟪g i, Matrix.toEuclideanLin (C i) (g i)⟫)) -
        (linearMixtureMean w Q mBar) ^ 2 := by
  rw [mixtureTaylorVar_def, mixtureTaylorMean_linearTaylorApprox_eq]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · rw [integral_sq_linearTaylorApprox_multivariateGaussian Q (mBar i) (g i) (hC i hw_pos)]

/-- Closed-form identity for the quadratic Gaussian mixture Taylor variance estimator
$\widehat{V}_{\mathrm{quad},\mathrm{GM}}$. -/
theorem mixtureTaylorVar_quadTaylorApprox_eq (w : StdSimplex ℝ≥0 κ)
    (Q : EuclideanSpace ℝ ι → ℝ) (mBar g : κ → EuclideanSpace ℝ ι) {C H2 : κ → Matrix ι ι ℝ}
    (hC : ∀ i, 0 < w.weights i → (C i).PosSemidef)
    (hH2 : ∀ i, 0 < w.weights i → (H2 i).IsSymm) :
    mixtureTaylorVar w (fun i ↦ multivariateGaussian (mBar i) (C i))
        (fun i ↦ quadTaylorApprox Q (mBar i) (g i) (Matrix.toEuclideanCLM (𝕜 := ℝ) (H2 i))) =
      (∑ i, (w.weights i : ℝ) *
        ((Q (mBar i) + (1 / 2 : ℝ) * (matrixPrecondHessian (C i) (H2 i)).trace) ^ 2 +
          ⟪g i, Matrix.toEuclideanLin (C i) (g i)⟫ +
          (1 / 2 : ℝ) * (matrixPrecondHessian (C i) (H2 i) ^ 2).trace)) -
        (quadMixtureMean w Q mBar (fun i ↦ (matrixPrecondHessian (C i) (H2 i)).trace)) ^ 2 := by
  rw [mixtureTaylorVar_def, mixtureTaylorMean_quadTaylorApprox_eq]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i) with hw0 | hw_pos
  · rw [← hw0]; simp
  · rw [integral_sq_quadTaylorApprox_multivariateGaussian Q (mBar i) (g i)
      (hC i hw_pos) (hH2 i hw_pos)]

end MixtureTaylorMoments

end Papers.arxiv_2408_06615
