module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Edmond Chow, Yuanzhe Xi,
   "Posterior Covariance Structures in Gaussian Processes", arXiv:2408.07379 (v1),
   https://arxiv.org/abs/2408.07379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.SchurComplement

/-!
# Posterior Covariance Structures in Gaussian Processes: Core Definitions and Foundational Lemmas

Core mathematical definitions and foundational properties for the Gaussian prior covariance kernel,
finite nodal kernel matrices, noise-free and noisy posterior covariance and variance functions,
log marginal likelihood, conditional multivariate Gaussian distributions, point-to-set Euclidean
distance, nodal vanishing (interpolation), positive-semidefinite Schur complement structure,
noise-level monotonicity, and the global Lipschitz/gradient estimate for the Gaussian kernel.

## Main declarations

- **Prior Gaussian covariance and kernel matrices**:
  `Papers.arxiv_2408_07379.gaussianCov`, `Papers.arxiv_2408_07379.scaledGaussianCov`,
  `Papers.arxiv_2408_07379.kernelMatrix`, `Papers.arxiv_2408_07379.noisyKernelMatrix`,
  `Papers.arxiv_2408_07379.isStrictlyPosDefKernel_gaussianCov`,
  `Papers.arxiv_2408_07379.posDef_kernelMatrix_gaussianCov`,
  `Papers.arxiv_2408_07379.posDef_noisyKernelMatrix`,
  `Papers.arxiv_2408_07379.posDef_noisyKernelMatrix_of_ne_zero`.
- **Posterior covariance, variance, Kriging weights, and log marginal likelihood**:
  `Papers.arxiv_2408_07379.krigingWeights`,
  `Papers.arxiv_2408_07379.krigingWeights_node`,
  `Papers.arxiv_2408_07379.continuous_krigingWeights`,
  `Papers.arxiv_2408_07379.posteriorCov`, `Papers.arxiv_2408_07379.posteriorVar`,
  `Papers.arxiv_2408_07379.noisyPosteriorCov`, `Papers.arxiv_2408_07379.noisyPosteriorVar`,
  `Papers.arxiv_2408_07379.scaledPosteriorCov`, `Papers.arxiv_2408_07379.scaledPosteriorVar`,
  `Papers.arxiv_2408_07379.logMarginalLikelihood`,
  `Papers.arxiv_2408_07379.posteriorCov_symm`, `Papers.arxiv_2408_07379.noisyPosteriorCov_symm`,
  `Papers.arxiv_2408_07379.scaledPosteriorCov_eq_sq_mul`,
  `Papers.arxiv_2408_07379.continuous_posteriorCov`.
- **Nodal vanishing, Schur complement positivity, noise monotonicity, and GP conditioning**:
  `Papers.arxiv_2408_07379.posteriorCov_eq_zero_right`,
  `Papers.arxiv_2408_07379.posteriorCov_eq_zero_left`,
  `Papers.arxiv_2408_07379.posteriorVar_eq_zero`,
  `Papers.arxiv_2408_07379.posSemidef_priorBlock`,
  `Papers.arxiv_2408_07379.posteriorCov_matrix_eq_schurComplement`,
  `Papers.arxiv_2408_07379.posSemidef_posteriorCov_matrix`,
  `Papers.arxiv_2408_07379.posteriorVar_nonneg`, `Papers.arxiv_2408_07379.posteriorVar_le_one`,
  `Papers.arxiv_2408_07379.abs_posteriorCov_sq_le_mul_posteriorVar`,
  `Papers.arxiv_2408_07379.noisyPosteriorVar_mono`,
  `Papers.arxiv_2408_07379.posteriorVar_le_noisyPosteriorVar`,
  `Papers.arxiv_2408_07379.jointPriorCovMatrix`,
  `Papers.arxiv_2408_07379.posteriorMeanVec`,
  `Papers.arxiv_2408_07379.condDistrib_gaussianProcess`.
- **Point-to-set distance and Gaussian kernel Lipschitz/gradient bound**:
  `Papers.arxiv_2408_07379.pointSetDist`, `Papers.arxiv_2408_07379.exists_mem_pointSetDist`,
  `Papers.arxiv_2408_07379.pointSetDist_eq_zero_iff`,
  `Papers.arxiv_2408_07379.hasFDerivAt_gaussianCov_left`,
  `Papers.arxiv_2408_07379.norm_fderiv_gaussianCov_eq`,
  `Papers.arxiv_2408_07379.norm_fderiv_gaussianCov_le`,
  `Papers.arxiv_2408_07379.norm_gradient_gaussianCov_le`,
  `Papers.arxiv_2408_07379.abs_gaussianCov_sub_le`,
  `Papers.arxiv_2408_07379.lipschitzWith_gaussianCov`,
  `Papers.arxiv_2408_07379.iSup_div_norm_le_iSup_norm_fderiv`,
  `Papers.arxiv_2408_07379.iSup_norm_fderiv_gaussianCov_le`,
  `Papers.arxiv_2408_07379.iSup_div_norm_le_iSup_norm_gradient`,
  `Papers.arxiv_2408_07379.iSup_norm_gradient_gaussianCov_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2408.07379v1`):
- Section 1: `\eqref{eq:GPprior}` (`posSemidef_priorBlock`,
  `jointPriorCovMatrix`), `\eqref{eq:cov}` (`gaussianCov`, `scaledGaussianCov`),
  `\eqref{eq:GPpost}` (`posteriorMeanVec`, `condDistrib_gaussianProcess`),
  `\eqref{eq:R}` and `\eqref{eq:RxyDef}` (`posteriorCov`),
  `\eqref{eq:Var}` (`posteriorVar`), `\eqref{eq:MLE}` (`logMarginalLikelihood`),
  and point-to-set distance `pointSetDist`.
- Section 3:
  - Theorem: `posteriorCov_eq_zero_left`, `posteriorCov_eq_zero_right`,
    `posteriorVar_eq_zero`.
  - Lemma and `\eqref{eq:Lip}`: `norm_fderiv_gaussianCov_le`,
    `norm_gradient_gaussianCov_le`, `abs_gaussianCov_sub_le`, `lipschitzWith_gaussianCov`,
    `iSup_div_norm_le_iSup_norm_fderiv`, `iSup_norm_fderiv_gaussianCov_le`,
    `iSup_div_norm_le_iSup_norm_gradient`, `iSup_norm_gradient_gaussianCov_le`.
- Section 3.4: noisy observation posterior covariance (`noisyPosteriorCov`, `noisyPosteriorVar`,
  `posDef_noisyKernelMatrix`, `noisyPosteriorVar_mono`, `posteriorVar_le_noisyPosteriorVar`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Matrix Filter Function ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology NNReal

namespace Papers.arxiv_2408_07379

/-! ### 1. Prior Gaussian Covariance Kernel and Nodal Kernel Matrices -/

section KernelDefs

/-- The unit-variance Gaussian covariance kernel
$\kappa_\rho(u, v) = \exp\left(-\frac{\|u - v\|^2}{2\rho^2}\right)$ on $\mathbb{R}^d$,
realized via `RadialBasis.gaussianKernel (1 / (2 * ρ ^ 2))`. -/
noncomputable def gaussianCov {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  RadialBasis.gaussianKernel (1 / (2 * ρ ^ 2)) u v

/-- Definitional unfolding of `gaussianCov`. -/
theorem gaussianCov_def {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    gaussianCov ρ u v = RadialBasis.gaussianKernel (1 / (2 * ρ ^ 2)) u v := by rfl

/-- Explicit exponential formula for `gaussianCov`. -/
theorem gaussianCov_eq_exp {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    gaussianCov ρ u v = Real.exp (-(‖u - v‖ ^ 2 / (2 * ρ ^ 2))) := by
  rw [gaussianCov_def, RadialBasis.gaussianKernel_def]
  ring_nf

/-- Symmetry of `gaussianCov`: $\kappa_\rho(u, v) = \kappa_\rho(v, u)$. -/
theorem gaussianCov_symm {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    gaussianCov ρ u v = gaussianCov ρ v u :=
  RadialBasis.gaussianKernel_symm (1 / (2 * ρ ^ 2)) u v

/-- Diagonal evaluation of `gaussianCov`: $\kappa_\rho(u, u) = 1$. -/
@[simp, grind =]
theorem gaussianCov_self {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    gaussianCov ρ u u = 1 :=
  RadialBasis.gaussianKernel_self (1 / (2 * ρ ^ 2)) u

/-- Strict positivity of `gaussianCov`: $0 < \kappa_\rho(u, v)$. -/
theorem gaussianCov_pos {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianCov ρ u v := by
  rw [gaussianCov_eq_exp]
  exact Real.exp_pos _

/-- Unit upper bound on `gaussianCov`: $\kappa_\rho(u, v) \le 1$. -/
theorem gaussianCov_le_one {d : ℕ} (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    gaussianCov ρ u v ≤ 1 := by
  rw [gaussianCov_eq_exp, Real.exp_le_one_iff]
  have hnn : 0 ≤ ‖u - v‖ ^ 2 / (2 * ρ ^ 2) := by positivity
  linarith

/-- Joint continuity of `gaussianCov ρ` on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem continuous_gaussianCov {d : ℕ} (ρ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianCov ρ p.1 p.2) := by
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianCov ρ p.1 p.2) =
      fun p ↦ Real.exp (-(‖p.1 - p.2‖ ^ 2 / (2 * ρ ^ 2))) from
    funext fun p ↦ gaussianCov_eq_exp ρ p.1 p.2]
  fun_prop

/-- The general Gaussian covariance kernel with prior variance $\sigma^2$ and bandwidth $\rho$:
$\kappa_{\sigma,\rho}(u, v) = \sigma^2 \exp\left(-\frac{\|u - v\|^2}{2\rho^2}\right)$. -/
noncomputable def scaledGaussianCov {d : ℕ} (σ ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ ^ 2 * gaussianCov ρ u v

/-- Definitional unfolding of `scaledGaussianCov`. -/
theorem scaledGaussianCov_def {d : ℕ} (σ ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    scaledGaussianCov σ ρ u v = σ ^ 2 * gaussianCov ρ u v := by rfl

/-- Symmetry of `scaledGaussianCov`. -/
theorem scaledGaussianCov_symm {d : ℕ} (σ ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    scaledGaussianCov σ ρ u v = scaledGaussianCov σ ρ v u := by
  rw [scaledGaussianCov_def, scaledGaussianCov_def, gaussianCov_symm]

/-- Diagonal evaluation of `scaledGaussianCov`: $\kappa_{\sigma,\rho}(u, u) = \sigma^2$. -/
@[simp, grind =]
theorem scaledGaussianCov_self {d : ℕ} (σ ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    scaledGaussianCov σ ρ u u = σ ^ 2 := by
  rw [scaledGaussianCov_def, gaussianCov_self, mul_one]

/-- Strict positive definiteness of `gaussianCov ρ` for every bandwidth $\rho > 0$. -/
theorem isStrictlyPosDefKernel_gaussianCov {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    Matrix.IsStrictlyPosDefKernel (gaussianCov (d := d) ρ) := by
  rw [show gaussianCov (d := d) ρ = RadialBasis.gaussianKernel (1 / (2 * ρ ^ 2)) from rfl]
  exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel (by positivity)

/-- Kernel matrix $K_{UV} = [\kappa(u_i, v_j)]_{i,j}$ induced by a scalar kernel `K` on two
indexed point families `u : ι → E` and `v : κ → E`. -/
def kernelMatrix {E ι κ : Type*} (K : E → E → ℝ) (u : ι → E) (v : κ → E) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ K (u i) (v j)

/-- Definitional unfolding of `kernelMatrix`. -/
theorem kernelMatrix_def {E ι κ : Type*} (K : E → E → ℝ) (u : ι → E) (v : κ → E) :
    kernelMatrix K u v = Matrix.of fun i j ↦ K (u i) (v j) := by rfl

/-- Entrywise evaluation of `kernelMatrix`. -/
@[simp, grind =]
theorem kernelMatrix_apply {E ι κ : Type*} (K : E → E → ℝ) (u : ι → E) (v : κ → E)
    (i : ι) (j : κ) :
    kernelMatrix K u v i j = K (u i) (v j) := by rfl

/-- Transpose of a symmetric kernel matrix swaps the row and column point families:
$K_{UV}^{\mathsf{T}} = K_{VU}$. -/
theorem kernelMatrix_transpose {E ι κ : Type*} {K : E → E → ℝ}
    (hsymm : ∀ a b, K a b = K b a) (u : ι → E) (v : κ → E) :
    (kernelMatrix K u v)ᵀ = kernelMatrix K v u := by
  ext i j
  simp [hsymm (u j) (v i)]

/-- Symmetry of the nodal Gram matrix $K_{SS}$ for any symmetric kernel `K`. -/
theorem isSymm_kernelMatrix {E ι : Type*} {K : E → E → ℝ}
    (hsymm : ∀ a b, K a b = K b a) (s : ι → E) :
    (kernelMatrix K s s).IsSymm :=
  kernelMatrix_transpose hsymm s s

/-- Positive semidefiniteness of $K_{SS}$ for `gaussianCov ρ` ($\rho > 0$) on any node family
`s : ι → EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_kernelMatrix_gaussianCov {d : ℕ} {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    (s : ι → EuclideanSpace ℝ (Fin d)) :
    (kernelMatrix (gaussianCov ρ) s s).PosSemidef := by
  rw [kernelMatrix_def]
  exact (isStrictlyPosDefKernel_gaussianCov hρ).posSemidef.submatrix s

/-- Positive definiteness of $K_{SS}$ for `gaussianCov ρ` ($\rho > 0$) on pairwise distinct nodes
`s : ι → EuclideanSpace ℝ (Fin d)`. -/
theorem posDef_kernelMatrix_gaussianCov {d : ℕ} {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) :
    (kernelMatrix (gaussianCov ρ) s s).PosDef :=
  (isStrictlyPosDefKernel_gaussianCov hρ).posDef_of_injective hs

/-- Strict positivity of $\det K_{SS}$ for `gaussianCov ρ` ($\rho > 0$) on finite pairwise
distinct nodes `s : ι → EuclideanSpace ℝ (Fin d)`. -/
theorem det_pos_kernelMatrix_gaussianCov {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) :
    0 < (kernelMatrix (gaussianCov ρ) s s).det :=
  (posDef_kernelMatrix_gaussianCov hρ hs).det_pos

/-- Invertibility of $\det K_{SS}$ for `gaussianCov ρ` ($\rho > 0$) on finite pairwise distinct
nodes `s : ι → EuclideanSpace ℝ (Fin d)`. -/
theorem isUnit_det_kernelMatrix_gaussianCov {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) :
    IsUnit (kernelMatrix (gaussianCov ρ) s s).det :=
  Ne.isUnit (det_pos_kernelMatrix_gaussianCov hρ hs).ne'

/-- Invertibility (`IsUnit`) of $K_{SS}$ for `gaussianCov ρ` ($\rho > 0$) on finite pairwise
distinct nodes `s : ι → EuclideanSpace ℝ (Fin d)`. -/
theorem isUnit_kernelMatrix_gaussianCov {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) :
    IsUnit (kernelMatrix (gaussianCov ρ) s s) :=
  (posDef_kernelMatrix_gaussianCov hρ hs).isUnit

/-- Regularized noisy observation matrix $K_{SS} + \tau^2 I$ for observation noise level $\tau$. -/
noncomputable def noisyKernelMatrix {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) : Matrix ι ι ℝ :=
  kernelMatrix (gaussianCov ρ) s s + (τ ^ 2) • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `noisyKernelMatrix`. -/
theorem noisyKernelMatrix_def {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    noisyKernelMatrix s ρ τ =
      kernelMatrix (gaussianCov ρ) s s + (τ ^ 2) • (1 : Matrix ι ι ℝ) := by rfl

/-- At noise level $\tau = 0$, `noisyKernelMatrix` reduces to `kernelMatrix (gaussianCov ρ) s s`. -/
@[simp]
theorem noisyKernelMatrix_zero {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    noisyKernelMatrix s ρ 0 = kernelMatrix (gaussianCov ρ) s s := by
  simp [noisyKernelMatrix_def]

/-- Symmetry of the noisy observation matrix $K_{SS} + \tau^2 I$. -/
theorem isSymm_noisyKernelMatrix {d : ℕ} {ι : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    (noisyKernelMatrix s ρ τ).IsSymm := by
  rw [noisyKernelMatrix_def]
  exact (isSymm_kernelMatrix (gaussianCov_symm ρ) s).add
    ((Matrix.isSymm_one).smul (τ ^ 2))

/-- Positive definiteness of $K_{SS} + \tau^2 I$ for every $\rho > 0$, injective `s`, and noise
level $\tau \in \mathbb{R}$. -/
theorem posDef_noisyKernelMatrix {d : ℕ} {ι : Type*} [DecidableEq ι] {ρ : ℝ} (hρ : 0 < ρ)
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) (τ : ℝ) :
    (noisyKernelMatrix s ρ τ).PosDef := by
  rw [noisyKernelMatrix_def]
  have hpsd : ((τ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg τ)
  exact (posDef_kernelMatrix_gaussianCov hρ hs).add_posSemidef hpsd

/-- Positive definiteness of $K_{SS} + \tau^2 I$ for every $\rho > 0$, arbitrary (possibly
non-injective) node family `s`, and nonzero noise level $\tau \ne 0$. -/
theorem posDef_noisyKernelMatrix_of_ne_zero {d : ℕ} {ι : Type*} [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : τ ≠ 0) :
    (noisyKernelMatrix s ρ τ).PosDef := by
  rw [noisyKernelMatrix_def]
  exact Matrix.posDef_add_smul_one_of_posSemidef
    (posSemidef_kernelMatrix_gaussianCov hρ s) (sq_pos_of_ne_zero hτ)

/-- Invertibility of $\det (K_{SS} + \tau^2 I)$ for every $\rho > 0$, finite injective `s`, and
noise level $\tau \in \mathbb{R}$. -/
theorem isUnit_det_noisyKernelMatrix {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) (τ : ℝ) :
    IsUnit (noisyKernelMatrix s ρ τ).det :=
  Ne.isUnit (posDef_noisyKernelMatrix hρ hs τ).det_pos.ne'

/-- Invertibility (`IsUnit`) of $K_{SS} + \tau^2 I$ for every $\rho > 0$, finite injective `s`, and
noise level $\tau \in \mathbb{R}$. -/
theorem isUnit_noisyKernelMatrix {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) (τ : ℝ) :
    IsUnit (noisyKernelMatrix s ρ τ) :=
  (posDef_noisyKernelMatrix hρ hs τ).isUnit

end KernelDefs

/-! ### 2. Posterior Covariance, Posterior Variance, and Log Marginal Likelihood -/

section PosteriorDefs

/-- Kriging weight vector $K_{SS}^{-1} K_{Sy} \in \mathbb{R}^\iota$ associated with a finite
observation family `s : ι → ℝ^d`, bandwidth $\rho$, and query point $y \in \mathbb{R}^d$. -/
noncomputable def krigingWeights {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ι → ℝ :=
  (kernelMatrix (gaussianCov ρ) s s)⁻¹ *ᵥ (fun i ↦ gaussianCov ρ (s i) y)

/-- Definitional unfolding of `krigingWeights`. -/
theorem krigingWeights_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    krigingWeights s ρ y =
      (kernelMatrix (gaussianCov ρ) s s)⁻¹ *ᵥ (fun i ↦ gaussianCov ρ (s i) y) := by rfl

/-- Linear system characterization of `krigingWeights`:
$K_{SS} (K_{SS}^{-1} K_{Sy}) = K_{Sy}$ for pairwise distinct nodes and $\rho > 0$. -/
theorem kernelMatrix_mulVec_krigingWeights {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (y : EuclideanSpace ℝ (Fin d)) :
    kernelMatrix (gaussianCov ρ) s s *ᵥ krigingWeights s ρ y =
      fun i ↦ gaussianCov ρ (s i) y := by
  rw [krigingWeights_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_kernelMatrix_gaussianCov hρ hs), Matrix.one_mulVec]

/-- Nodal cardinal property of `krigingWeights`: at an observation node $s_i \in S$,
$K_{SS}^{-1} K_{S s_i} = e_i$. -/
theorem krigingWeights_node {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (i : ι) :
    krigingWeights s ρ (s i) = Pi.single i (1 : ℝ) := by
  rw [krigingWeights_def]
  have hcol : (fun j ↦ gaussianCov ρ (s j) (s i)) =
      kernelMatrix (gaussianCov ρ) s s *ᵥ Pi.single i (1 : ℝ) := by
    ext j
    simp [Matrix.mulVec_single]
  rw [hcol, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_kernelMatrix_gaussianCov hρ hs), Matrix.one_mulVec]

/-- Continuity of $y \mapsto K_{SS}^{-1} K_{Sy}$ as a map
$\mathbb{R}^d \to (\iota \to \mathbb{R})$. -/
theorem continuous_krigingWeights {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ krigingWeights s ρ y) := by
  rw [continuous_pi_iff]
  intro i
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ krigingWeights s ρ y i) =
      fun y ↦ ∑ j : ι, (kernelMatrix (gaussianCov ρ) s s)⁻¹ i j *
        Real.exp (-(‖s j - y‖ ^ 2 / (2 * ρ ^ 2))) from
    funext fun y ↦ by
      simp [krigingWeights_def, Matrix.mulVec, dotProduct, gaussianCov_eq_exp]]
  fun_prop

/-- Noise-free Gaussian process posterior covariance function conditioned on
$S = \{s_i\}_{i \in \iota}$:
$R_{S,\rho}(u, v) = \kappa_\rho(u, v) - K_{uS} K_{SS}^{-1} K_{Sv}$. -/
noncomputable def posteriorCov {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianCov ρ u v -
    dotProduct (fun i ↦ gaussianCov ρ u (s i))
      ((kernelMatrix (gaussianCov ρ) s s)⁻¹ *ᵥ (fun i ↦ gaussianCov ρ (s i) v))

/-- Definitional unfolding of `posteriorCov`. -/
theorem posteriorCov_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    posteriorCov s ρ u v = gaussianCov ρ u v -
      dotProduct (fun i ↦ gaussianCov ρ u (s i))
        ((kernelMatrix (gaussianCov ρ) s s)⁻¹ *ᵥ (fun i ↦ gaussianCov ρ (s i) v)) := by rfl

/-- Expression of `posteriorCov` in terms of `krigingWeights`:
$R_{S,\rho}(u, v) = \kappa_\rho(u, v) - K_{uS} (K_{SS}^{-1} K_{Sv})$. -/
theorem posteriorCov_eq_sub_dotProduct_krigingWeights {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    posteriorCov s ρ u v =
      gaussianCov ρ u v - dotProduct (fun i ↦ gaussianCov ρ u (s i)) (krigingWeights s ρ v) := by
  rw [posteriorCov_def, krigingWeights_def]

/-- Noise-free Gaussian process posterior variance at $x \in \mathbb{R}^d$:
$\mathrm{Var}(x) = R_{S,\rho}(x, x) = \kappa_\rho(x, x) - K_{xS} K_{SS}^{-1} K_{Sx}$. -/
noncomputable def posteriorVar {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  posteriorCov s ρ x x

/-- Definitional unfolding of `posteriorVar`. -/
theorem posteriorVar_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    posteriorVar s ρ x = posteriorCov s ρ x x := by rfl

/-- Noisy Gaussian process posterior covariance function conditioned on $S$ with noise level $\tau$:
$R_{S,\rho,\tau}(u, v) = \kappa_\rho(u, v) - K_{uS} (K_{SS} + \tau^2 I)^{-1} K_{Sv}$. -/
noncomputable def noisyPosteriorCov {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianCov ρ u v -
    dotProduct (fun i ↦ gaussianCov ρ u (s i))
      ((noisyKernelMatrix s ρ τ)⁻¹ *ᵥ (fun i ↦ gaussianCov ρ (s i) v))

/-- Definitional unfolding of `noisyPosteriorCov`. -/
theorem noisyPosteriorCov_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    noisyPosteriorCov s ρ τ u v = gaussianCov ρ u v -
      dotProduct (fun i ↦ gaussianCov ρ u (s i))
        ((noisyKernelMatrix s ρ τ)⁻¹ *ᵥ (fun i ↦ gaussianCov ρ (s i) v)) := by rfl

/-- At $\tau = 0$, `noisyPosteriorCov` coincides with `posteriorCov`. -/
@[simp]
theorem noisyPosteriorCov_zero {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    noisyPosteriorCov s ρ 0 u v = posteriorCov s ρ u v := by
  simp [noisyPosteriorCov_def, posteriorCov_def]

/-- Noisy Gaussian process posterior variance at $x \in \mathbb{R}^d$:
$\mathrm{Var}_\tau(x) = R_{S,\rho,\tau}(x, x)$. -/
noncomputable def noisyPosteriorVar {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  noisyPosteriorCov s ρ τ x x

/-- Definitional unfolding of `noisyPosteriorVar`. -/
theorem noisyPosteriorVar_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    noisyPosteriorVar s ρ τ x = noisyPosteriorCov s ρ τ x x := by rfl

/-- At $\tau = 0$, `noisyPosteriorVar` coincides with `posteriorVar`. -/
@[simp]
theorem noisyPosteriorVar_zero {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    noisyPosteriorVar s ρ 0 x = posteriorVar s ρ x := by
  simp [noisyPosteriorVar_def, posteriorVar_def]

/-- General posterior covariance with prior variance $\sigma^2$ and bandwidth $\rho$. -/
noncomputable def scaledPosteriorCov {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scaledGaussianCov σ ρ u v -
    dotProduct (fun i ↦ scaledGaussianCov σ ρ u (s i))
      ((kernelMatrix (scaledGaussianCov σ ρ) s s)⁻¹ *ᵥ
        (fun i ↦ scaledGaussianCov σ ρ (s i) v))

/-- Definitional unfolding of `scaledPosteriorCov`. -/
theorem scaledPosteriorCov_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    scaledPosteriorCov s σ ρ u v = scaledGaussianCov σ ρ u v -
      dotProduct (fun i ↦ scaledGaussianCov σ ρ u (s i))
        ((kernelMatrix (scaledGaussianCov σ ρ) s s)⁻¹ *ᵥ
          (fun i ↦ scaledGaussianCov σ ρ (s i) v)) := by rfl

/-- General posterior variance with prior variance $\sigma^2$ and bandwidth $\rho$. -/
noncomputable def scaledPosteriorVar {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scaledPosteriorCov s σ ρ x x

/-- Definitional unfolding of `scaledPosteriorVar`. -/
theorem scaledPosteriorVar_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledPosteriorVar s σ ρ x = scaledPosteriorCov s σ ρ x x := by rfl

/-- Log marginal likelihood objective for maximum likelihood estimation of $(\rho, \sigma)$:
$-\frac{1}{2} \ln \det K_{SS} - \frac{1}{2} y^{\mathsf{T}} K_{SS}^{-1} y -
\frac{N}{2} \ln(2\pi)$. -/
noncomputable def logMarginalLikelihood {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (y : ι → ℝ) (σ ρ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (kernelMatrix (scaledGaussianCov σ ρ) s s).det -
    (1 / 2 : ℝ) * dotProduct y ((kernelMatrix (scaledGaussianCov σ ρ) s s)⁻¹ *ᵥ y) -
    ((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Definitional unfolding of `logMarginalLikelihood`. -/
theorem logMarginalLikelihood_def {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (y : ι → ℝ) (σ ρ : ℝ) :
    logMarginalLikelihood s y σ ρ =
      -(1 / 2 : ℝ) * Real.log (kernelMatrix (scaledGaussianCov σ ρ) s s).det -
        (1 / 2 : ℝ) * dotProduct y ((kernelMatrix (scaledGaussianCov σ ρ) s s)⁻¹ *ᵥ y) -
        ((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) := by rfl

/-- Symmetry of `noisyPosteriorCov`: $R_{S,\rho,\tau}(u, v) = R_{S,\rho,\tau}(v, u)$. -/
theorem noisyPosteriorCov_symm {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    noisyPosteriorCov s ρ τ u v = noisyPosteriorCov s ρ τ v u := by
  rw [noisyPosteriorCov_def, noisyPosteriorCov_def, gaussianCov_symm ρ u v]
  congr 1
  have hsymm : (noisyKernelMatrix s ρ τ)⁻¹ᵀ = (noisyKernelMatrix s ρ τ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv (noisyKernelMatrix s ρ τ),
      (isSymm_noisyKernelMatrix s ρ τ).eq]
  rw [show (fun i ↦ gaussianCov ρ u (s i)) = fun i ↦ gaussianCov ρ (s i) u from
      funext fun i ↦ gaussianCov_symm ρ u (s i),
    show (fun i ↦ gaussianCov ρ (s i) v) = fun i ↦ gaussianCov ρ v (s i) from
      funext fun i ↦ gaussianCov_symm ρ (s i) v,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

/-- Symmetry of `posteriorCov`: $R_{S,\rho}(u, v) = R_{S,\rho}(v, u)$. -/
theorem posteriorCov_symm {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    posteriorCov s ρ u v = posteriorCov s ρ v u := by
  simpa using noisyPosteriorCov_symm s ρ 0 u v

/-- Scaling of `scaledPosteriorCov` by prior variance $\sigma^2$:
$R_{S,\rho}^{(\sigma)}(u, v) = \sigma^2 R_{S,\rho}(u, v)$ for $\sigma \ne 0$. -/
theorem scaledPosteriorCov_eq_sq_mul {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (ρ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    scaledPosteriorCov s σ ρ u v = σ ^ 2 * posteriorCov s ρ u v := by
  rw [scaledPosteriorCov_def, posteriorCov_def]
  have hsq : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hmat : kernelMatrix (scaledGaussianCov σ ρ) s s =
      (σ ^ 2) • kernelMatrix (gaussianCov ρ) s s := by
    ext i j
    simp [scaledGaussianCov_def]
  have hinv : (kernelMatrix (scaledGaussianCov σ ρ) s s)⁻¹ =
      (σ ^ 2)⁻¹ • (kernelMatrix (gaussianCov ρ) s s)⁻¹ := by
    rw [hmat]
    by_cases hA : IsUnit (kernelMatrix (gaussianCov ρ) s s).det
    · let _ : Invertible (σ ^ 2) := invertibleOfNonzero hsq
      rw [Matrix.inv_smul _ (σ ^ 2) hA]
      rfl
    · have h1 : ¬ IsUnit ((σ ^ 2) • kernelMatrix (gaussianCov ρ) s s).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]
        tauto
      rw [Matrix.nonsing_inv_apply_not_isUnit _ h1,
        Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero]
  have hvec : (fun i ↦ scaledGaussianCov σ ρ (s i) v) =
      (σ ^ 2) • (fun i ↦ gaussianCov ρ (s i) v) := rfl
  rw [hinv, hvec, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  simp only [scaledGaussianCov_def, dotProduct]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  field_simp [hsq]

/-- Scaling of `scaledPosteriorVar` by prior variance $\sigma^2$:
$\mathrm{Var}^{(\sigma)}(x) = \sigma^2 \mathrm{Var}(x)$ for $\sigma \ne 0$. -/
theorem scaledPosteriorVar_eq_sq_mul {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scaledPosteriorVar s σ ρ x = σ ^ 2 * posteriorVar s ρ x :=
  scaledPosteriorCov_eq_sq_mul s hσ ρ x x

private lemma continuous_finset_sum {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset γ) (f : γ → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint continuity of $(u, v) \mapsto R_{S,\rho}(u, v)$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem continuous_posteriorCov {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      posteriorCov s ρ p.1 p.2) := by
  have hleft : ∀ i : ι,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianCov ρ p.1 (s i)) := fun i ↦ by
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianCov ρ p.1 (s i)) =
        fun p ↦ Real.exp (-(‖p.1 - s i‖ ^ 2 / (2 * ρ ^ 2))) from
      funext fun p ↦ gaussianCov_eq_exp ρ p.1 (s i)]
    fun_prop
  have hright : ∀ j : ι,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianCov ρ (s j) p.2) := fun j ↦ by
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussianCov ρ (s j) p.2) =
        fun p ↦ Real.exp (-(‖s j - p.2‖ ^ 2 / (2 * ρ ^ 2))) from
      funext fun p ↦ gaussianCov_eq_exp ρ (s j) p.2]
    fun_prop
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      posteriorCov s ρ p.1 p.2) = fun p ↦ gaussianCov ρ p.1 p.2 -
      ∑ i, gaussianCov ρ p.1 (s i) *
        ∑ j, (kernelMatrix (gaussianCov ρ) s s)⁻¹ i j * gaussianCov ρ (s j) p.2 from
    funext fun p ↦ by simp [posteriorCov_def, dotProduct, Matrix.mulVec]]
  have hinner : ∀ i : ι,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ j : ι, (kernelMatrix (gaussianCov ρ) s s)⁻¹ i j * gaussianCov ρ (s j) p.2) :=
    fun i ↦ continuous_finset_sum Finset.univ
      (fun j (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (kernelMatrix (gaussianCov ρ) s s)⁻¹ i j * gaussianCov ρ (s j) p.2)
      fun j _ ↦ continuous_const.mul (hright j)
  have houter : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ∑ i : ι, gaussianCov ρ p.1 (s i) *
        ∑ j : ι, (kernelMatrix (gaussianCov ρ) s s)⁻¹ i j * gaussianCov ρ (s j) p.2) :=
    continuous_finset_sum Finset.univ
      (fun i (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        gaussianCov ρ p.1 (s i) *
          ∑ j : ι, (kernelMatrix (gaussianCov ρ) s s)⁻¹ i j * gaussianCov ρ (s j) p.2)
      fun i _ ↦ (hleft i).mul (hinner i)
  exact (continuous_gaussianCov ρ).sub houter

end PosteriorDefs

/-! ### 3. Nodal Vanishing, Schur Complement Positivity, Noise Monotonicity & Conditioning -/

section VanishingAndSchur

/-- Nodal vanishing (interpolation property) on the right: for pairwise distinct nodes
$S = \{s_i\}_{i \in \iota}$, $\rho > 0$, and any $i \in \iota$, $R_{S,\rho}(x, s_i) = 0$. -/
theorem posteriorCov_eq_zero_right {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (x : EuclideanSpace ℝ (Fin d)) (i : ι) :
    posteriorCov s ρ x (s i) = 0 := by
  rw [posteriorCov_def]
  have hcol : (fun j ↦ gaussianCov ρ (s j) (s i)) =
      kernelMatrix (gaussianCov ρ) s s *ᵥ Pi.single i (1 : ℝ) := by
    ext j
    simp [Matrix.mulVec_single]
  have hinv : (kernelMatrix (gaussianCov ρ) s s)⁻¹ *ᵥ (fun j ↦ gaussianCov ρ (s j) (s i)) =
      Pi.single i (1 : ℝ) := by
    rw [hcol, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_kernelMatrix_gaussianCov hρ hs), Matrix.one_mulVec]
  rw [hinv, dotProduct_single, mul_one, sub_self]

/-- Nodal vanishing (interpolation property) on the left: for pairwise distinct nodes
$S = \{s_i\}_{i \in \iota}$, $\rho > 0$, and any $i \in \iota$, $R_{S,\rho}(s_i, y) = 0$. -/
theorem posteriorCov_eq_zero_left {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (i : ι) (y : EuclideanSpace ℝ (Fin d)) :
    posteriorCov s ρ (s i) y = 0 := by
  rw [posteriorCov_symm]
  exact posteriorCov_eq_zero_right hρ hs y i

/-- Nodal vanishing of the posterior variance: $\mathrm{Var}(s_i) = 0$ for every observation
location $s_i \in S$. -/
theorem posteriorVar_eq_zero {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (i : ι) :
    posteriorVar s ρ (s i) = 0 :=
  posteriorCov_eq_zero_right hρ hs (s i) i

/-- Positive semidefiniteness of the prior joint Gaussian covariance block matrix
$\begin{bmatrix} K_{SS} + \tau^2 I & K_{SX_*} \\ K_{X_* S} & K_{X_* X_*} \end{bmatrix}$
for any finite $S$, $X_*$, $\rho > 0$, and $\tau \in \mathbb{R}$. -/
theorem posSemidef_priorBlock {d : ℕ} {ι κ : Type*} [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (xstar : κ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (Matrix.fromBlocks (noisyKernelMatrix s ρ τ) (kernelMatrix (gaussianCov ρ) s xstar)
      (kernelMatrix (gaussianCov ρ) xstar s)
      (kernelMatrix (gaussianCov ρ) xstar xstar)).PosSemidef := by
  have hker : (Matrix.fromBlocks (kernelMatrix (gaussianCov ρ) s s)
      (kernelMatrix (gaussianCov ρ) s xstar) (kernelMatrix (gaussianCov ρ) xstar s)
      (kernelMatrix (gaussianCov ρ) xstar xstar)).PosSemidef := by
    have hsub : Matrix.fromBlocks (kernelMatrix (gaussianCov ρ) s s)
        (kernelMatrix (gaussianCov ρ) s xstar) (kernelMatrix (gaussianCov ρ) xstar s)
        (kernelMatrix (gaussianCov ρ) xstar xstar) =
        Matrix.of (fun a b : ι ⊕ κ ↦
          gaussianCov ρ (Sum.elim s xstar a) (Sum.elim s xstar b)) := by
      ext (i | i) (j | j) <;> rfl
    rw [hsub]
    exact (isStrictlyPosDefKernel_gaussianCov hρ).posSemidef.submatrix (Sum.elim s xstar)
  have hdiag : (Matrix.fromBlocks ((τ ^ 2) • (1 : Matrix ι ι ℝ)) (0 : Matrix ι κ ℝ)
      (0 : Matrix κ ι ℝ) (0 : Matrix κ κ ℝ)).PosSemidef := by
    refine ⟨?_, fun v ↦ ?_⟩
    · ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm]
    · refine Finsupp.sum_nonneg fun a _ ↦ Finsupp.sum_nonneg fun b _ ↦ ?_
      rcases a with i | i <;> rcases b with j | j
      · by_cases hij : i = j
        · subst hij
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one, star_trivial]
          nlinarith [sq_nonneg (v (Sum.inl i)), sq_nonneg τ]
        · simp [Matrix.one_apply_ne hij]
      · simp
      · simp
      · simp
  have hsum : Matrix.fromBlocks (noisyKernelMatrix s ρ τ) (kernelMatrix (gaussianCov ρ) s xstar)
      (kernelMatrix (gaussianCov ρ) xstar s) (kernelMatrix (gaussianCov ρ) xstar xstar) =
      Matrix.fromBlocks (kernelMatrix (gaussianCov ρ) s s) (kernelMatrix (gaussianCov ρ) s xstar)
        (kernelMatrix (gaussianCov ρ) xstar s) (kernelMatrix (gaussianCov ρ) xstar xstar) +
      Matrix.fromBlocks ((τ ^ 2) • (1 : Matrix ι ι ℝ)) (0 : Matrix ι κ ℝ)
        (0 : Matrix κ ι ℝ) (0 : Matrix κ κ ℝ) := by
    ext (i | i) (j | j) <;> simp [noisyKernelMatrix_def]
  rw [hsum]
  exact hker.add hdiag

/-- The discretized noisy posterior covariance matrix $R_{S,\rho,\tau}(X_*, X_*)$ equals the Schur
complement $K_{X_* X_*} - K_{X_* S} (K_{SS} + \tau^2 I)^{-1} K_{S X_*}$. -/
theorem noisyPosteriorCov_matrix_eq_schurComplement {d : ℕ} {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d))
    (ρ τ : ℝ) :
    kernelMatrix (noisyPosteriorCov s ρ τ) xstar xstar =
      kernelMatrix (gaussianCov ρ) xstar xstar -
        kernelMatrix (gaussianCov ρ) xstar s * (noisyKernelMatrix s ρ τ)⁻¹ *
          kernelMatrix (gaussianCov ρ) s xstar := by
  ext a b
  simp only [kernelMatrix_apply, noisyPosteriorCov_def, Matrix.sub_apply, Matrix.mul_apply,
    dotProduct, Matrix.mulVec]
  congr 1
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The discretized posterior covariance matrix $R_{S,\rho}(X_*, X_*)$ equals the Schur complement
$K_{X_* X_*} - K_{X_* S} K_{SS}^{-1} K_{S X_*}$. -/
theorem posteriorCov_matrix_eq_schurComplement {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    kernelMatrix (posteriorCov s ρ) xstar xstar =
      kernelMatrix (gaussianCov ρ) xstar xstar -
        kernelMatrix (gaussianCov ρ) xstar s * (kernelMatrix (gaussianCov ρ) s s)⁻¹ *
          kernelMatrix (gaussianCov ρ) s xstar := by
  have hfn : noisyPosteriorCov s ρ 0 = posteriorCov s ρ :=
    funext fun u ↦ funext fun v ↦ noisyPosteriorCov_zero s ρ u v
  simpa only [hfn, noisyKernelMatrix_zero] using
    noisyPosteriorCov_matrix_eq_schurComplement s xstar ρ 0

/-- Positive semidefiniteness of the posterior covariance matrix $R_{S,\rho}(X_*, X_*)$ for any
finite evaluation set $X_*$. -/
theorem posSemidef_posteriorCov_matrix {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (xstar : κ → EuclideanSpace ℝ (Fin d)) :
    (kernelMatrix (posteriorCov s ρ) xstar xstar).PosSemidef := by
  rw [posteriorCov_matrix_eq_schurComplement]
  have hblk := posSemidef_priorBlock hρ s xstar 0
  simp only [noisyKernelMatrix_zero] at hblk
  have htrans : (kernelMatrix (gaussianCov ρ) s xstar)ᴴ =
      kernelMatrix (gaussianCov ρ) xstar s := by
    ext a b
    simp [gaussianCov_symm ρ]
  have hblk' : (Matrix.fromBlocks (kernelMatrix (gaussianCov ρ) s s)
      (kernelMatrix (gaussianCov ρ) s xstar)
      (kernelMatrix (gaussianCov ρ) s xstar)ᴴ
      (kernelMatrix (gaussianCov ρ) xstar xstar)).PosSemidef := by
    simpa only [htrans] using hblk
  have hinv_symm : ((kernelMatrix (gaussianCov ρ) s s)⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv (kernelMatrix (gaussianCov ρ) s s),
      (isSymm_kernelMatrix (gaussianCov_symm ρ) s).eq]
  have hpinv : (kernelMatrix (gaussianCov ρ) s s)⁻¹ * kernelMatrix (gaussianCov ρ) s s *
      (kernelMatrix (gaussianCov ρ) s s)⁻¹ = (kernelMatrix (gaussianCov ρ) s s)⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_det_kernelMatrix_gaussianCov hρ hs), Matrix.one_mul]
  simpa only [htrans] using hblk'.schur_complement₁₁ hinv_symm hpinv

private lemma noisyPosteriorVar_add_quadForm {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) :
    gaussianCov ρ x x - 2 * dotProduct (fun i ↦ gaussianCov ρ x (s i)) w +
        dotProduct w (noisyKernelMatrix s ρ τ *ᵥ w) =
      noisyPosteriorVar s ρ τ x +
        dotProduct (w - (noisyKernelMatrix s ρ τ)⁻¹ *ᵥ (fun i ↦ gaussianCov ρ (s i) x))
          (noisyKernelMatrix s ρ τ *ᵥ
            (w - (noisyKernelMatrix s ρ τ)⁻¹ *ᵥ (fun i ↦ gaussianCov ρ (s i) x))) := by
  let A := noisyKernelMatrix s ρ τ
  let kSx : ι → ℝ := fun i ↦ gaussianCov ρ (s i) x
  let v := A⁻¹ *ᵥ kSx
  have hAv : A *ᵥ v = kSx := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_noisyKernelMatrix hρ hs τ),
      Matrix.one_mulVec]
  have hsymm : Aᵀ = A := isSymm_noisyKernelMatrix s ρ τ
  have hkxS : (fun i ↦ gaussianCov ρ x (s i)) = kSx :=
    funext fun i ↦ gaussianCov_symm ρ x (s i)
  have hcross : dotProduct kSx w = dotProduct v (A *ᵥ w) := by
    calc dotProduct kSx w = dotProduct (A *ᵥ v) w := by rw [hAv]
      _ = dotProduct w (A *ᵥ v) := dotProduct_comm _ _
      _ = dotProduct (w ᵥ* A) v := Matrix.dotProduct_mulVec w A v
      _ = dotProduct (Aᵀ *ᵥ w) v := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct (A *ᵥ w) v := by rw [hsymm]
      _ = dotProduct v (A *ᵥ w) := dotProduct_comm _ _
  have hself : dotProduct kSx v = dotProduct v (A *ᵥ v) := by
    rw [← hAv, dotProduct_comm]
  have hquad : dotProduct (w - v) (A *ᵥ (w - v)) =
      dotProduct w (A *ᵥ w) - 2 * dotProduct v (A *ᵥ w) + dotProduct v (A *ᵥ v) := by
    have hvw : dotProduct w (A *ᵥ v) = dotProduct v (A *ᵥ w) := by
      calc dotProduct w (A *ᵥ v) = dotProduct (A *ᵥ v) w := dotProduct_comm _ _
        _ = dotProduct kSx w := by rw [hAv]
        _ = dotProduct v (A *ᵥ w) := hcross
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hvw]
    ring
  change gaussianCov ρ x x - 2 * dotProduct (fun i ↦ gaussianCov ρ x (s i)) w +
      dotProduct w (A *ᵥ w) =
    noisyPosteriorVar s ρ τ x + dotProduct (w - v) (A *ᵥ (w - v))
  rw [noisyPosteriorVar_def, noisyPosteriorCov_def, hkxS, hself, hcross, hquad]
  ring

/-- Nonnegativity of noisy posterior variance: $0 \le R_{S,\rho,\tau}(x, x)$ for all $\rho > 0$,
injective $s$, and $\tau \in \mathbb{R}$. -/
theorem noisyPosteriorVar_nonneg {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ noisyPosteriorVar s ρ τ x := by
  let A := noisyKernelMatrix s ρ τ
  let kSx : ι → ℝ := fun i ↦ gaussianCov ρ (s i) x
  let v := A⁻¹ *ᵥ kSx
  have hquad : gaussianCov ρ x x - 2 * dotProduct (fun i ↦ gaussianCov ρ x (s i)) v +
      dotProduct v (A *ᵥ v) = noisyPosteriorVar s ρ τ x := by
    have h := noisyPosteriorVar_add_quadForm hρ hs τ x v
    simpa [A, kSx, v] using h
  rw [← hquad]
  have hker_psd : 0 ≤ gaussianCov ρ x x - 2 * dotProduct (fun i ↦ gaussianCov ρ x (s i)) v +
      dotProduct v (kernelMatrix (gaussianCov ρ) s s *ᵥ v) := by
    let u : Option ι → EuclideanSpace ℝ (Fin d) := fun o ↦ o.elim x s
    let c : Option ι → ℝ := fun o ↦ o.elim (1 : ℝ) (fun i ↦ -v i)
    have h0 : (kernelMatrix (gaussianCov ρ) u u).PosSemidef :=
      posSemidef_kernelMatrix_gaussianCov hρ u
    have hdot := h0.dotProduct_mulVec_nonneg c
    have hexp : star c ⬝ᵥ (kernelMatrix (gaussianCov ρ) u u *ᵥ c) =
        gaussianCov ρ x x - 2 * dotProduct (fun i ↦ gaussianCov ρ x (s i)) v +
          dotProduct v (kernelMatrix (gaussianCov ρ) s s *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, kernelMatrix_apply,
        Pi.star_apply, star_trivial, Fintype.sum_option, u, c, Option.elim_none,
        Option.elim_some, one_mul, mul_one]
      have hsym : ∑ j : ι, gaussianCov ρ x (s j) * (-v j) =
          -∑ j : ι, gaussianCov ρ x (s j) * v j := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      have hbilin : ∑ j : ι, (-v j) * (gaussianCov ρ (s j) x +
          ∑ k : ι, gaussianCov ρ (s j) (s k) * (-v k)) =
          (-∑ j : ι, gaussianCov ρ x (s j) * v j) +
            ∑ j : ι, v j * ∑ k : ι, gaussianCov ρ (s j) (s k) * v k := by
        have h1 : ∀ j : ι, (-v j) * (gaussianCov ρ (s j) x +
            ∑ k : ι, gaussianCov ρ (s j) (s k) * (-v k)) =
            -(gaussianCov ρ x (s j) * v j) +
              v j * ∑ k : ι, gaussianCov ρ (s j) (s k) * v k := fun j ↦ by
          rw [mul_add, Finset.mul_sum, gaussianCov_symm ρ (s j) x]
          have hinner : ∑ k : ι, (-v j) * (gaussianCov ρ (s j) (s k) * (-v k)) =
              ∑ k : ι, v j * (gaussianCov ρ (s j) (s k) * v k) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hinner, ← Finset.mul_sum]
          ring
        rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [hsym, hbilin]
      ring
    linarith
  have htau : dotProduct v (kernelMatrix (gaussianCov ρ) s s *ᵥ v) ≤ dotProduct v (A *ᵥ v) := by
    have hdiff : dotProduct v (A *ᵥ v) - dotProduct v (kernelMatrix (gaussianCov ρ) s s *ᵥ v) =
        τ ^ 2 * dotProduct v v := by
      simp [A, noisyKernelMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul]
    have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    linarith [mul_nonneg (sq_nonneg τ) hvv]
  linarith

/-- Nonnegativity of noise-free posterior variance: $0 \le \mathrm{Var}(x)$. -/
theorem posteriorVar_nonneg {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ posteriorVar s ρ x := by
  simpa using noisyPosteriorVar_nonneg hρ hs 0 x

/-- Prior-variance upper bound on noisy posterior variance: $R_{S,\rho,\tau}(x, x) \le 1$. -/
theorem noisyPosteriorVar_le_one {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    noisyPosteriorVar s ρ τ x ≤ 1 := by
  rw [noisyPosteriorVar_def, noisyPosteriorCov_def, gaussianCov_self]
  let kSx : ι → ℝ := fun i ↦ gaussianCov ρ (s i) x
  have hkxS : (fun i ↦ gaussianCov ρ x (s i)) = kSx :=
    funext fun i ↦ gaussianCov_symm ρ x (s i)
  have hA : (noisyKernelMatrix s ρ τ)⁻¹.PosDef :=
    (posDef_noisyKernelMatrix hρ hs τ).inv
  have hpos : 0 ≤ dotProduct kSx ((noisyKernelMatrix s ρ τ)⁻¹ *ᵥ kSx) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg kSx
  rw [hkxS]
  linarith

/-- Prior-variance upper bound on noise-free posterior variance: $\mathrm{Var}(x) \le 1$. -/
theorem posteriorVar_le_one {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (x : EuclideanSpace ℝ (Fin d)) :
    posteriorVar s ρ x ≤ 1 := by
  simpa using noisyPosteriorVar_le_one hρ hs 0 x

/-- Cauchy–Schwarz inequality for posterior covariance:
$|R_{S,\rho}(x, y)|^2 \le \mathrm{Var}(x)\,\mathrm{Var}(y)$. -/
theorem abs_posteriorCov_sq_le_mul_posteriorVar {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |posteriorCov s ρ x y| ^ 2 ≤ posteriorVar s ρ x * posteriorVar s ρ y := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin d) := ![x, y]
  have hpsd := posSemidef_posteriorCov_matrix hρ hs p
  have h00 : kernelMatrix (posteriorCov s ρ) p p 0 0 = posteriorVar s ρ x := rfl
  have h11 : kernelMatrix (posteriorCov s ρ) p p 1 1 = posteriorVar s ρ y := rfl
  have h01 : kernelMatrix (posteriorCov s ρ) p p 0 1 = posteriorCov s ρ x y := rfl
  have h10 : kernelMatrix (posteriorCov s ρ) p p 1 0 = posteriorCov s ρ x y :=
    posteriorCov_symm s ρ y x
  have hdet : 0 ≤ (kernelMatrix (posteriorCov s ρ) p p).det := hpsd.det_nonneg
  rw [Matrix.det_fin_two, h00, h11, h01, h10] at hdet
  rw [sq_abs]
  linarith

/-- Monotonicity of noisy posterior variance with respect to the noise level: if
$0 \le \tau_1 \le \tau_2$, then $R_{S,\rho,\tau_1}(x, x) \le R_{S,\rho,\tau_2}(x, x)$. -/
theorem noisyPosteriorVar_mono {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (x : EuclideanSpace ℝ (Fin d)) :
    noisyPosteriorVar s ρ τ₁ x ≤ noisyPosteriorVar s ρ τ₂ x := by
  let A₁ := noisyKernelMatrix s ρ τ₁
  let A₂ := noisyKernelMatrix s ρ τ₂
  let kSx : ι → ℝ := fun i ↦ gaussianCov ρ (s i) x
  let v₁ := A₁⁻¹ *ᵥ kSx
  let v₂ := A₂⁻¹ *ᵥ kSx
  have hA₁v₁ : A₁ *ᵥ v₁ = kSx := by
    dsimp [v₁]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_noisyKernelMatrix hρ hs τ₁),
      Matrix.one_mulVec]
  have hA₂v₂ : A₂ *ᵥ v₂ = kSx := by
    dsimp [v₂]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_noisyKernelMatrix hρ hs τ₂),
      Matrix.one_mulVec]
  have hsymm₁ : A₁ᵀ = A₁ := isSymm_noisyKernelMatrix s ρ τ₁
  have hsymm₂ : A₂ᵀ = A₂ := isSymm_noisyKernelMatrix s ρ τ₂
  have hkxS : (fun i ↦ gaussianCov ρ x (s i)) = kSx :=
    funext fun i ↦ gaussianCov_symm ρ x (s i)
  have h1 : dotProduct kSx v₁ = dotProduct v₁ (A₁ *ᵥ v₁) := by
    rw [← hA₁v₁, dotProduct_comm]
  have h2 : dotProduct kSx v₂ = dotProduct v₂ (A₂ *ᵥ v₂) := by
    rw [← hA₂v₂, dotProduct_comm]
  have h12 : dotProduct kSx v₂ = dotProduct v₁ (A₁ *ᵥ v₂) := by
    calc dotProduct kSx v₂ = dotProduct (A₁ *ᵥ v₁) v₂ := by rw [hA₁v₁]
      _ = dotProduct v₂ (A₁ *ᵥ v₁) := dotProduct_comm _ _
      _ = dotProduct (v₂ ᵥ* A₁) v₁ := Matrix.dotProduct_mulVec v₂ A₁ v₁
      _ = dotProduct (A₁ᵀ *ᵥ v₂) v₁ := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct (A₁ *ᵥ v₂) v₁ := by rw [hsymm₁]
      _ = dotProduct v₁ (A₁ *ᵥ v₂) := dotProduct_comm _ _
  have hdiff_A : dotProduct v₂ (A₂ *ᵥ v₂) - dotProduct v₂ (A₁ *ᵥ v₂) =
      (τ₂ ^ 2 - τ₁ ^ 2) * dotProduct v₂ v₂ := by
    simp only [A₁, A₂, noisyKernelMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hquad₁ : 0 ≤ dotProduct (v₁ - v₂) (A₁ *ᵥ (v₁ - v₂)) := by
    simpa only [star_trivial] using
      (posDef_noisyKernelMatrix hρ hs τ₁).posSemidef.dotProduct_mulVec_nonneg (v₁ - v₂)
  have hquad_exp : dotProduct (v₁ - v₂) (A₁ *ᵥ (v₁ - v₂)) =
      dotProduct v₁ (A₁ *ᵥ v₁) - 2 * dotProduct v₁ (A₁ *ᵥ v₂) + dotProduct v₂ (A₁ *ᵥ v₂) := by
    have hv₁₂ : dotProduct v₂ (A₁ *ᵥ v₁) = dotProduct v₁ (A₁ *ᵥ v₂) := by
      calc dotProduct v₂ (A₁ *ᵥ v₁) = dotProduct (A₁ *ᵥ v₁) v₂ := dotProduct_comm _ _
        _ = dotProduct kSx v₂ := by rw [hA₁v₁]
        _ = dotProduct v₁ (A₁ *ᵥ v₂) := h12
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hv₁₂]
    ring
  have hvv₂ : 0 ≤ dotProduct v₂ v₂ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v₂ i)
  have hτsq : 0 ≤ (τ₂ ^ 2 - τ₁ ^ 2) * dotProduct v₂ v₂ :=
    mul_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith) hτ)) hvv₂
  rw [noisyPosteriorVar_def, noisyPosteriorCov_def, noisyPosteriorVar_def, noisyPosteriorCov_def,
    hkxS, h1, h2]
  linarith

/-- Noise-free posterior variance is at most noisy posterior variance for every
$\tau \in \mathbb{R}$: $\mathrm{Var}(x) \le R_{S,\rho,\tau}(x, x)$. -/
theorem posteriorVar_le_noisyPosteriorVar {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    posteriorVar s ρ x ≤ noisyPosteriorVar s ρ τ x := by
  have habs : noisyPosteriorVar s ρ |τ| x = noisyPosteriorVar s ρ τ x := by
    simp [noisyPosteriorVar_def, noisyPosteriorCov_def, noisyKernelMatrix_def]
  rw [← noisyPosteriorVar_zero s ρ x, ← habs]
  exact noisyPosteriorVar_mono hρ hs le_rfl (abs_nonneg τ) x

/-- Joint prior Gaussian covariance matrix on prediction locations `xstar : κ → ℝ^d` and
noisy observations at `s : ι → ℝ^d`, with blocks $K_{X_* X_*}$, $K_{X_* S}$, $K_{S X_*}$,
and $K_{SS} + \tau^2 I$. -/
noncomputable def jointPriorCovMatrix {d : ℕ} {ι κ : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ :=
  Matrix.fromBlocks (kernelMatrix (gaussianCov ρ) xstar xstar)
    (kernelMatrix (gaussianCov ρ) xstar s) (kernelMatrix (gaussianCov ρ) s xstar)
    (noisyKernelMatrix s ρ τ)

/-- Definitional unfolding of `jointPriorCovMatrix`. -/
theorem jointPriorCovMatrix_def {d : ℕ} {ι κ : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    jointPriorCovMatrix s xstar ρ τ =
      Matrix.fromBlocks (kernelMatrix (gaussianCov ρ) xstar xstar)
        (kernelMatrix (gaussianCov ρ) xstar s) (kernelMatrix (gaussianCov ρ) s xstar)
        (noisyKernelMatrix s ρ τ) := by rfl

/-- Positive semidefiniteness of `jointPriorCovMatrix` for every $\rho > 0$ and
$\tau \in \mathbb{R}$. -/
theorem posSemidef_jointPriorCovMatrix {d : ℕ} {ι κ : Type*} [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (s : ι → EuclideanSpace ℝ (Fin d))
    (xstar : κ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (jointPriorCovMatrix s xstar ρ τ).PosSemidef := by
  have hsub : jointPriorCovMatrix s xstar ρ τ =
      (Matrix.fromBlocks (noisyKernelMatrix s ρ τ) (kernelMatrix (gaussianCov ρ) s xstar)
        (kernelMatrix (gaussianCov ρ) xstar s)
        (kernelMatrix (gaussianCov ρ) xstar xstar)).submatrix
        (Equiv.sumComm κ ι) (Equiv.sumComm κ ι) := by
    ext (i | i) (j | j) <;> rfl
  rw [hsub]
  exact (posSemidef_priorBlock hρ s xstar τ).submatrix (Equiv.sumComm κ ι)

/-- Gaussian process posterior mean vector $K_{X_* S} (K_{SS} + \tau^2 I)^{-1} y$ at test
locations `xstar : κ → ℝ^d` conditioned on observations `y : EuclideanSpace ℝ ι`. -/
noncomputable def posteriorMeanVec {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  (kernelMatrix (gaussianCov ρ) xstar s * (noisyKernelMatrix s ρ τ)⁻¹).toEuclideanLin y

/-- Definitional unfolding of `posteriorMeanVec`. -/
theorem posteriorMeanVec_def {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ)
    (y : EuclideanSpace ℝ ι) :
    posteriorMeanVec s xstar ρ τ y =
      (kernelMatrix (gaussianCov ρ) xstar s * (noisyKernelMatrix s ρ τ)⁻¹).toEuclideanLin y := by
  rfl

private lemma jointPriorCovMatrix_submatrix_inl_inl {d : ℕ} {ι κ : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    (jointPriorCovMatrix s xstar ρ τ).submatrix Sum.inl Sum.inl =
      kernelMatrix (gaussianCov ρ) xstar xstar := by
  ext i j
  rfl

private lemma jointPriorCovMatrix_submatrix_inl_inr {d : ℕ} {ι κ : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    (jointPriorCovMatrix s xstar ρ τ).submatrix Sum.inl Sum.inr =
      kernelMatrix (gaussianCov ρ) xstar s := by
  ext i j
  rfl

private lemma jointPriorCovMatrix_submatrix_inr_inl {d : ℕ} {ι κ : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    (jointPriorCovMatrix s xstar ρ τ).submatrix Sum.inr Sum.inl =
      kernelMatrix (gaussianCov ρ) s xstar := by
  ext i j
  rfl

private lemma jointPriorCovMatrix_submatrix_inr_inr {d : ℕ} {ι κ : Type*} [DecidableEq ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (xstar : κ → EuclideanSpace ℝ (Fin d)) (ρ τ : ℝ) :
    (jointPriorCovMatrix s xstar ρ τ).submatrix Sum.inr Sum.inr =
      noisyKernelMatrix s ρ τ := by
  ext i j
  rfl

/-- Identification of the conditional Gaussian mean of `jointPriorCovMatrix` with
`posteriorMeanVec`. -/
theorem gaussianCondMean_jointPriorCovMatrix {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (xstar : κ → EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (y : EuclideanSpace ℝ ι) :
    (0 : EuclideanSpace ℝ (κ ⊕ ι)).gaussianCondMean (jointPriorCovMatrix s xstar ρ τ) y =
      posteriorMeanVec s xstar ρ τ y := by
  have hsub22 := jointPriorCovMatrix_submatrix_inr_inr s xstar ρ τ
  have hobs : ((jointPriorCovMatrix s xstar ρ τ).submatrix Sum.inr Sum.inr).PosDef :=
    hsub22 ▸ posDef_noisyKernelMatrix hρ hs τ
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hobs,
    jointPriorCovMatrix_submatrix_inl_inr, hsub22]
  simp [posteriorMeanVec_def]

/-- Identification of the conditional Gaussian covariance of `jointPriorCovMatrix` with the
discretized posterior covariance matrix $R_{S,\rho,\tau}(X_*, X_*)$. -/
theorem gaussianCondCov_jointPriorCovMatrix {d : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s)
    (xstar : κ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (jointPriorCovMatrix s xstar ρ τ).gaussianCondCov =
      kernelMatrix (noisyPosteriorCov s ρ τ) xstar xstar := by
  have hsub22 := jointPriorCovMatrix_submatrix_inr_inr s xstar ρ τ
  have hobs : ((jointPriorCovMatrix s xstar ρ τ).submatrix Sum.inr Sum.inr).PosDef :=
    hsub22 ▸ posDef_noisyKernelMatrix hρ hs τ
  rw [Matrix.gaussianCondCov_of_posDef hobs, jointPriorCovMatrix_submatrix_inl_inl,
    jointPriorCovMatrix_submatrix_inl_inr, hsub22, jointPriorCovMatrix_submatrix_inr_inl,
    noisyPosteriorCov_matrix_eq_schurComplement]

/-- Posterior distribution theorem for Gaussian processes: if $(f_*, y)$ follows the centered
joint Gaussian prior with covariance `jointPriorCovMatrix s xstar ρ τ`, then the regular
conditional distribution of $f_*$ given $y$ equals (`P.map y`-a.e.) the multivariate Gaussian
$\mathcal{N}(K_{X_* S}(K_{SS} + \tau^2 I)^{-1} y, \, R_{S,\rho,\tau}(X_*, X_*))$. -/
theorem condDistrib_gaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {ρ : ℝ} (hρ : 0 < ρ) {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : Function.Injective s) (xstar : κ → EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (Z : Ω → EuclideanSpace ℝ (κ ⊕ ι))
    (hZ : HasLaw Z (multivariateGaussian 0 (jointPriorCovMatrix s xstar ρ τ)) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2)]
      fun y ↦ multivariateGaussian (posteriorMeanVec s xstar ρ τ y)
        (kernelMatrix (noisyPosteriorCov s ρ τ) xstar xstar) := by
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian Z 0 hZ
    (posSemidef_jointPriorCovMatrix hρ s xstar τ)
  refine hcond.trans (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [EuclideanSpace.gaussianCondKernel_apply, gaussianCondMean_jointPriorCovMatrix hρ hs,
    gaussianCondCov_jointPriorCovMatrix hρ hs]

end VanishingAndSchur

/-! ### 4. Point-to-Set Euclidean Distance and Gaussian Kernel Lipschitz Estimate -/

section DistanceAndLipschitz

/-- Point-to-set Euclidean distance $\mathrm{dist}(x, S) = \inf_{s \in S} \|x - s\|$ from a point
$x \in \mathbb{R}^d$ to a point family $S = \mathrm{range}(s)$. -/
noncomputable def pointSetDist {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist x (Set.range s)

/-- Definitional unfolding of `pointSetDist`. -/
theorem pointSetDist_def {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    pointSetDist s x = Metric.infDist x (Set.range s) := by rfl

/-- Nonnegativity of `pointSetDist`: $0 \le \mathrm{dist}(x, S)$. -/
theorem pointSetDist_nonneg {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pointSetDist s x :=
  Metric.infDist_nonneg

/-- Upper bound by distance to any node $s_i$: $\mathrm{dist}(x, S) \le \|x - s_i\|$. -/
theorem pointSetDist_le_dist {d : ℕ} {ι : Type*}
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (i : ι) :
    pointSetDist s x ≤ ‖x - s i‖ := by
  rw [pointSetDist_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨i, rfl⟩

/-- Attainment of `pointSetDist` on a finite nonempty observation set: there exists $i \in \iota$
such that $\|x - s_i\| = \mathrm{dist}(x, S)$. -/
theorem exists_mem_pointSetDist {d : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ i : ι, ‖x - s i‖ = pointSetDist s x := by
  obtain ⟨y, ⟨i, rfl⟩, hmin⟩ := (Set.finite_range s).isCompact.exists_isMinOn
    (Set.range_nonempty s) (continuous_const.dist continuous_id).continuousOn
  refine ⟨i, le_antisymm ?_ (pointSetDist_le_dist s x i)⟩
  rw [pointSetDist_def, ← dist_eq_norm]
  exact (Metric.le_infDist (Set.range_nonempty s)).mpr fun z hz ↦ hmin hz

/-- Characterization of zero point-to-set distance on a finite nonempty observation set:
$\mathrm{dist}(x, S) = 0 \iff x \in \mathrm{range}(s)$. -/
theorem pointSetDist_eq_zero_iff {d : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    pointSetDist s x = 0 ↔ x ∈ Set.range s := by
  rw [pointSetDist_def]
  exact ((Set.finite_range s).isClosed.mem_iff_infDist_zero (Set.range_nonempty s)).symm

/-- Strict positivity of `pointSetDist` outside $\mathrm{range}(s)$ for a finite nonempty
observation set. -/
theorem pointSetDist_pos_of_notMem {d : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Set.range s) :
    0 < pointSetDist s x :=
  lt_of_le_of_ne (pointSetDist_nonneg s x) fun h0 ↦
    hx ((pointSetDist_eq_zero_iff s x).mp h0.symm)

private lemma mul_exp_neg_sq_div_two_le (t : ℝ) :
    t * Real.exp (-(t ^ 2 / 2)) ≤ 1 / Real.sqrt (Real.exp 1) := by
  have hsq : (t * Real.exp (-(t ^ 2 / 2))) ^ 2 ≤ (1 / Real.sqrt (Real.exp 1)) ^ 2 := by
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp2 : Real.exp (-(t ^ 2 / 2)) ^ 2 = Real.exp (-t ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [mul_pow, hexp2, div_pow, one_pow, Real.sq_sqrt hexp_pos.le]
    have h1 : t ^ 2 ≤ Real.exp (t ^ 2 - 1) := by
      linarith [Real.add_one_le_exp (t ^ 2 - 1)]
    calc t ^ 2 * Real.exp (-t ^ 2)
        ≤ Real.exp (t ^ 2 - 1) * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Explicit Fréchet derivative of $x \mapsto \kappa_\rho(x, y)$ on $\mathbb{R}^d$ for $\rho \ne 0$:
$D_x \kappa_\rho(x, y) = -\frac{\kappa_\rho(x, y)}{\rho^2} \langle x - y, \cdot \rangle$. -/
theorem hasFDerivAt_gaussianCov_left {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun u ↦ gaussianCov ρ u y)
      ((-(gaussianCov ρ x y / ρ ^ 2)) • innerSL ℝ (x - y)) x := by
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ u - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const y
  have hnorm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u - y‖ ^ 2)
      ((2 • innerSL ℝ (x - y)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x := by
    simpa only [Function.comp_def] using
      (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x hsub
  have harg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin d) ↦ -(1 / (2 * ρ ^ 2)) * ‖u - y‖ ^ 2)
      ((-(1 / (2 * ρ ^ 2))) • ((2 • innerSL ℝ (x - y)).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) x :=
    hnorm.const_smul (-(1 / (2 * ρ ^ 2)))
  have hexp : HasFDerivAt (fun u ↦ Real.exp (-(1 / (2 * ρ ^ 2)) * ‖u - y‖ ^ 2))
      (Real.exp (-(1 / (2 * ρ ^ 2)) * ‖x - y‖ ^ 2) •
        ((-(1 / (2 * ρ ^ 2))) • ((2 • innerSL ℝ (x - y)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))))) x :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt x harg
  rw [show (fun u ↦ gaussianCov ρ u y) =
      fun u ↦ Real.exp (-(1 / (2 * ρ ^ 2)) * ‖u - y‖ ^ 2) from
    funext fun u ↦ gaussianCov_def ρ u y]
  refine hexp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, gaussianCov_def, RadialBasis.gaussianKernel_def]
  field_simp [hρ]

/-- Exact operator norm of the Fréchet derivative of $x \mapsto \kappa_\rho(x, y)$:
$\|D_x \kappa_\rho(x, y)\| = \frac{\|x - y\|}{\rho^2} \kappa_\rho(x, y)$. -/
theorem norm_fderiv_gaussianCov_eq {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun u ↦ gaussianCov ρ u y) x‖ =
      (‖x - y‖ / ρ ^ 2) * gaussianCov ρ x y := by
  rw [(hasFDerivAt_gaussianCov_left hρ x y).fderiv, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_div, abs_of_pos (gaussianCov_pos ρ x y), abs_of_pos (sq_pos_of_ne_zero hρ),
    innerSL_apply_norm ℝ (x - y)]
  ring

/-- Global Fréchet derivative norm bound for the Gaussian kernel:
$\|D_x \kappa_\rho(x, y)\| \le \frac{1}{\rho \sqrt{e}}$ for all $x, y \in \mathbb{R}^d$ and
$\rho > 0$. -/
theorem norm_fderiv_gaussianCov_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun u ↦ gaussianCov ρ u y) x‖ ≤ 1 / (ρ * Real.sqrt (Real.exp 1)) := by
  rw [norm_fderiv_gaussianCov_eq hρ.ne' x y, gaussianCov_eq_exp]
  have hrewrite : (‖x - y‖ / ρ ^ 2) * Real.exp (-(‖x - y‖ ^ 2 / (2 * ρ ^ 2))) =
      (1 / ρ) * ((‖x - y‖ / ρ) * Real.exp (-((‖x - y‖ / ρ) ^ 2 / 2))) := by
    have h1 : ‖x - y‖ ^ 2 / (2 * ρ ^ 2) = (‖x - y‖ / ρ) ^ 2 / 2 := by ring
    rw [h1]
    ring
  rw [hrewrite]
  have hle := mul_exp_neg_sq_div_two_le (‖x - y‖ / ρ)
  calc (1 / ρ) * ((‖x - y‖ / ρ) * Real.exp (-((‖x - y‖ / ρ) ^ 2 / 2)))
      ≤ (1 / ρ) * (1 / Real.sqrt (Real.exp 1)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 / (ρ * Real.sqrt (Real.exp 1)) := by ring

/-- Global gradient norm bound for the Gaussian kernel:
$\|\nabla_x \kappa_\rho(x, y)\| \le \frac{1}{\rho \sqrt{e}}$ for all $x, y \in \mathbb{R}^d$ and
$\rho > 0$. -/
theorem norm_gradient_gaussianCov_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun u ↦ gaussianCov ρ u y) x‖ ≤ 1 / (ρ * Real.sqrt (Real.exp 1)) := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_gaussianCov_le hρ x y

/-- Global Lipschitz estimate for the Gaussian kernel in its first argument:
$|\kappa_\rho(u, y) - \kappa_\rho(v, y)| \le \frac{1}{\rho \sqrt{e}} \|u - v\|$. -/
theorem abs_gaussianCov_sub_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (u v y : EuclideanSpace ℝ (Fin d)) :
    |gaussianCov ρ u y - gaussianCov ρ v y| ≤
      (1 / (ρ * Real.sqrt (Real.exp 1))) * ‖u - v‖ := by
  have hdiff : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (fun z ↦ gaussianCov ρ z y) x :=
    fun x _ ↦ (hasFDerivAt_gaussianCov_left hρ.ne' x y).differentiableAt
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff
      (fun x _ ↦ norm_fderiv_gaussianCov_le hρ x y) (Set.mem_univ v) (Set.mem_univ u)

/-- Bundled `LipschitzWith` continuity of $x \mapsto \kappa_\rho(x, y)$ with constant
$\frac{1}{\rho \sqrt{e}}$. -/
theorem lipschitzWith_gaussianCov {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) :
    LipschitzWith (Real.toNNReal (1 / (ρ * Real.sqrt (Real.exp 1))))
      (fun u ↦ gaussianCov ρ u y) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro u v
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
  exact abs_gaussianCov_sub_le hρ u v y

/-- Comparison between the difference-quotient Lipschitz supremum and the Fréchet derivative
supremum of $x \mapsto \kappa_\rho(x, y)$:
$\sup_{u \ne v} \frac{|\kappa_\rho(u, y) - \kappa_\rho(v, y)|}{\|u - v\|} \le
\sup_{x \in \mathbb{R}^d} \|D_x \kappa_\rho(x, y)\|$. -/
theorem iSup_div_norm_le_iSup_norm_fderiv {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (⨆ p : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // p.1 ≠ p.2},
        |gaussianCov ρ p.1.1 y - gaussianCov ρ p.1.2 y| / ‖p.1.1 - p.1.2‖) ≤
      ⨆ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun u ↦ gaussianCov ρ u y) x‖ := by
  by_cases hne : Nonempty {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // p.1 ≠ p.2}
  · have hbdd : BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖fderiv ℝ (fun u ↦ gaussianCov ρ u y) x‖) :=
      ⟨1 / (ρ * Real.sqrt (Real.exp 1)),
        by rintro _ ⟨x, rfl⟩; exact norm_fderiv_gaussianCov_le hρ x y⟩
    refine ciSup_le fun ⟨⟨u, v⟩, huv⟩ ↦ ?_
    have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    rw [div_le_iff₀ hpos]
    have hdiff : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        DifferentiableAt ℝ (fun z ↦ gaussianCov ρ z y) x :=
      fun x _ ↦ (hasFDerivAt_gaussianCov_left hρ.ne' x y).differentiableAt
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff
        (fun x _ ↦ le_ciSup hbdd x) (Set.mem_univ v) (Set.mem_univ u)
  · have hemp : IsEmpty {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // p.1 ≠ p.2} :=
      not_nonempty_iff.mp hne
    rw [Real.iSup_of_isEmpty]
    exact Real.iSup_nonneg fun x ↦ norm_nonneg _

/-- Supremum gradient bound for the Gaussian kernel (Fréchet derivative form):
$\sup_{x \in \mathbb{R}^d} \|D_x \kappa_\rho(x, y)\| \le \frac{1}{\rho \sqrt{e}}$. -/
theorem iSup_norm_fderiv_gaussianCov_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (⨆ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun u ↦ gaussianCov ρ u y) x‖) ≤
      1 / (ρ * Real.sqrt (Real.exp 1)) :=
  ciSup_le fun x ↦ norm_fderiv_gaussianCov_le hρ x y

/-- Comparison between the difference-quotient Lipschitz supremum and the gradient norm
supremum of $x \mapsto \kappa_\rho(x, y)$:
$\sup_{u \ne v} \frac{|\kappa_\rho(u, y) - \kappa_\rho(v, y)|}{\|u - v\|} \le
\sup_{x \in \mathbb{R}^d} \|\nabla_x \kappa_\rho(x, y)\|$. -/
theorem iSup_div_norm_le_iSup_norm_gradient {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (⨆ p : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) // p.1 ≠ p.2},
        |gaussianCov ρ p.1.1 y - gaussianCov ρ p.1.2 y| / ‖p.1.1 - p.1.2‖) ≤
      ⨆ x : EuclideanSpace ℝ (Fin d), ‖gradient (fun u ↦ gaussianCov ρ u y) x‖ := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖gradient (fun u ↦ gaussianCov ρ u y) x‖) =
      fun x ↦ ‖fderiv ℝ (fun u ↦ gaussianCov ρ u y) x‖ := by
    ext x
    rw [gradient, LinearIsometryEquiv.norm_map]
  rw [heq]
  exact iSup_div_norm_le_iSup_norm_fderiv hρ y

/-- Supremum gradient bound for the Gaussian kernel:
$\sup_{x \in \mathbb{R}^d} \|\nabla_x \kappa_\rho(x, y)\| \le \frac{1}{\rho \sqrt{e}}$. -/
theorem iSup_norm_gradient_gaussianCov_le {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (⨆ x : EuclideanSpace ℝ (Fin d), ‖gradient (fun u ↦ gaussianCov ρ u y) x‖) ≤
      1 / (ρ * Real.sqrt (Real.exp 1)) :=
  ciSup_le fun x ↦ norm_gradient_gaussianCov_le hρ x y

end DistanceAndLipschitz

end Papers.arxiv_2408_07379
