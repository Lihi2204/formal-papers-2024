module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Pragliola, Daniela Calvetti, and Erkki
   Somersalo, "An efficient hierarchical Bayesian method for the Kuopio tomography challenge 2023",
   arXiv:2405.03343 (v1), https://arxiv.org/abs/2405.03343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF

import Mathlib.Analysis.Convex.Deriv

/-!
# Hierarchical Bayesian Model and Gibbs Energy for Electrical Impedance Tomography

This module formalizes the hierarchical Bayesian inverse problem model and Gibbs energy functional
for discretized Electrical Impedance Tomography (EIT) with sparsity-promoting conditionally
Gaussian priors and generalized gamma hyperpriors:

1. **Covariance inverse square root and Gaussian likelihood**: spectral construction of the
   symmetric positive-definite inverse square root `covInvSqrt` ($\mathsf{\Sigma}^{-1/2}$) of a
   positive-definite covariance matrix $\mathsf{\Sigma}$, quadratic-form identity
   $\|\mathsf{\Sigma}^{-1/2} v\|_2^2 = v^\top \mathsf{\Sigma}^{-1} v$, white-noise specialization
   $\mathsf{\Sigma} = \omega^2 \mathsf{I} \implies \mathsf{\Sigma}^{-1/2} = \omega^{-1}\mathsf{I}$,
   and the Gaussian likelihood kernel `gaussianLikelihoodKernel`.
2. **Conditionally Gaussian prior and generalized gamma hyperprior**: `condGaussianPriorKernel`
   (and its exact normalization relation to products of `ProbabilityTheory.gaussianPDFReal`),
   together with `genGammaHyperpriorPDF` and `genGammaHyperpriorMeasure` built on
   `TauCeti.Probability.generalizedGammaPDFReal` and `TauCeti.Probability.generalizedGammaMeasure`.
3. **Joint prior, Gibbs energy, posterior proportionality, and MAP estimation**:
   `jointPriorNormConst`, `gibbsEnergy`, `posteriorKernel`, exact proportionality to
   $\exp(-G(\zeta, \theta))$, and `IsGibbsMAPEstimate`.
4. **Convexity, global MAP existence/uniqueness ($r \ge 1$), and $0 < r < 1$ local convexity**:
   perspective convexity of $(z, t) \mapsto z^2 / t$, strict convexity and unique global MAP
   existence for linear forward models when $r \ge 1$ and $r\beta - 3/2 > 0$, and the
   inflection-point split of `hyperpriorPenalty` for $0 < r < 1$ proving convexity on
   $(0, \theta_{\mathrm{infl}}]$, strict concavity on $[\theta_{\mathrm{infl}}, \infty)$, and
   non-convexity of `gibbsEnergy`.

## Main declarations

- `Papers.«arxiv-2405.03343».covInvSqrt`: symmetric positive-definite inverse square root
  $\mathsf{\Sigma}^{-1/2}$ of a real positive-definite covariance matrix.
- `Papers.«arxiv-2405.03343».gaussianLikelihoodKernel`: Gaussian data likelihood kernel.
- `Papers.«arxiv-2405.03343».condGaussianPriorKernel`: conditionally Gaussian increment prior
  kernel.
- `Papers.«arxiv-2405.03343».genGammaHyperpriorPDF`: product generalized gamma hyperprior density.
- `Papers.«arxiv-2405.03343».genGammaHyperpriorMeasure`: product generalized gamma probability
  measure.
- `Papers.«arxiv-2405.03343».jointPriorNormConst`: joint-prior normalization constant.
- `Papers.«arxiv-2405.03343».gibbsEnergy`: Gibbs energy functional $G(\zeta, \theta)$.
- `Papers.«arxiv-2405.03343».posteriorKernel`: unnormalized joint posterior kernel for
  $(\zeta, \theta)$.
- `Papers.«arxiv-2405.03343».IsGibbsMAPEstimate`: MAP estimator predicate on
  $\mathrm{range}(\mathsf{L}) \times (0, \infty)^N$.
- `Papers.«arxiv-2405.03343».strictConvexOn_gibbsEnergy_linear`: strict convexity of the
  linear-forward Gibbs energy on $\mathbb{R}^N \times (0, \infty)^N$ for $r \ge 1$ and
  $r\beta - 3/2 > 0$.
- `Papers.«arxiv-2405.03343».existsUnique_isGibbsMAPEstimate_linear`: existence and uniqueness of
  the global MAP minimizer for linear forward models when $r \ge 1$ and $r\beta - 3/2 > 0$.
- `Papers.«arxiv-2405.03343».not_convexOn_gibbsEnergy_of_lt_one`: failure of global convexity of
  `gibbsEnergy` on $\mathrm{range}(\mathsf{L}) \times (0, \infty)^N$ when $0 < r < 1$.

## Source correspondence

- Section 3 (`\label{sec:bayes}`, `arXiv:2405.03343v1` lines 300–378) and Section 4.2c (line 475):
  - `\label{eq:lik}`: `covInvSqrt`, `isSymm_covInvSqrt`, `covInvSqrt_mul_covInvSqrt`,
    `dotProduct_covInvSqrt_mulVec_self`, `covInvSqrt_whiteNoise`, `gaussianLikelihoodKernel`,
    `gaussianLikelihoodKernel_pos`, `gaussianLikelihoodKernel_whiteNoise`.
  - `\label{prior1}`: `condGaussianPriorKernel`, `condGaussianPriorKernel_pos`,
    `prod_gaussianPDFReal_eq_condGaussianPriorKernel`.
  - `\label{prior2}`: `genGammaHyperpriorPDF`, `genGammaHyperpriorMeasure`,
    `isProbabilityMeasure_genGammaHyperpriorMeasure`, `genGammaHyperpriorPDF_eq_prod`.
  - `\label{joint prior}`: `jointPriorNormConst`, `jointPriorNormConst_pos`,
    `jointPrior_eq_const_mul_exp`.
  - `\label{eq:post}`, `\label{Gibbs}`: `gibbsEnergy`, `posteriorKernel`,
    `posteriorKernel_eq_const_mul_exp_neg_gibbsEnergy`.
  - `\label{eq:map}`: `IsGibbsMAPEstimate`, `isGibbsMAPEstimate_iff_maximize_posteriorKernel`,
    `isGibbsMAPEstimate_iff_maximize_posteriorKernel_univ`.
  - Section 3 lines 373–376: `convexOn_sq_div`, `strictConvexOn_gibbsEnergy_linear`,
    `strictConvexOn_gibbsEnergy_linear_range`, `unique_isGibbsMAPEstimate_linear`,
    `existsUnique_isGibbsMAPEstimate_linear`, `hyperpriorPenalty`, `hyperpriorInflectionPoint`,
    `convexOn_hyperpriorPenalty_Ioc`, `strictConcaveOn_hyperpriorPenalty_Ici`,
    `not_convexOn_gibbsEnergy_of_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2405_03343

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-! ### 1. Covariance inverse square root and Gaussian likelihood -/

section CovarianceAndLikelihood

variable {m n : Type*} [Fintype m]

section CovInvSqrt

variable [DecidableEq m]

/-- Symmetric positive-definite inverse square root $\mathsf{\Sigma}^{-1/2}$ of a real
positive-definite covariance matrix `S`, constructed via its spectral decomposition by mapping each
positive eigenvalue $\lambda_i > 0$ to $(\sqrt{\lambda_i})^{-1}$. -/
noncomputable def covInvSqrt {S : Matrix m m ℝ} (hS : S.PosDef) : Matrix m m ℝ :=
  Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) hS.isHermitian.eigenvectorUnitary
    (Matrix.diagonal fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹)
/-- Spectral formula for `covInvSqrt`. -/
theorem covInvSqrt_def {S : Matrix m m ℝ} (hS : S.PosDef) :
    covInvSqrt hS =
      Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) hS.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹) := rfl
/-- The covariance inverse square root $\mathsf{\Sigma}^{-1/2}$ is positive definite. -/
theorem posDef_covInvSqrt {S : Matrix m m ℝ} (hS : S.PosDef) : (covInvSqrt hS).PosDef := by
  rw [covInvSqrt_def, Unitary.conjStarAlgAut_apply]
  exact Unitary.isUnit_coe.posDef_star_right_conjugate_iff.mpr <|
    Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hS.eigenvalues_pos i))
/-- The covariance inverse square root $\mathsf{\Sigma}^{-1/2}$ is Hermitian. -/
theorem isHermitian_covInvSqrt {S : Matrix m m ℝ} (hS : S.PosDef) :
    (covInvSqrt hS).IsHermitian := (posDef_covInvSqrt hS).isHermitian
/-- The covariance inverse square root $\mathsf{\Sigma}^{-1/2}$ is symmetric. -/
@[simp] theorem isSymm_covInvSqrt {S : Matrix m m ℝ} (hS : S.PosDef) : (covInvSqrt hS).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_covInvSqrt hS)
@[simp, grind =] theorem transpose_covInvSqrt {S : Matrix m m ℝ} (hS : S.PosDef) :
    (covInvSqrt hS)ᵀ = covInvSqrt hS := (isSymm_covInvSqrt hS).eq

/-- Squaring `covInvSqrt hS` recovers the inverse covariance matrix `S⁻¹`. -/
@[simp, grind =]
theorem covInvSqrt_mul_covInvSqrt {S : Matrix m m ℝ} (hS : S.PosDef) :
    covInvSqrt hS * covInvSqrt hS = S⁻¹ := by
  symm
  refine Matrix.inv_eq_left_inv ?_
  let U := hS.isHermitian.eigenvectorUnitary
  let ev := hS.isHermitian.eigenvalues
  let D := Matrix.diagonal fun i ↦ (Real.sqrt (ev i))⁻¹
  have hS_spec : S = Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U (Matrix.diagonal ev) :=
    hS.isHermitian.spectral_theorem
  have hdiag : D * D * Matrix.diagonal ev = (1 : Matrix m m ℝ) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    have hpos : 0 < ev i := hS.eigenvalues_pos i
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  calc
    covInvSqrt hS * covInvSqrt hS * S =
        Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U D *
          Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U D *
          Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U (Matrix.diagonal ev) := by
      rw [covInvSqrt_def, ← hS_spec]
    _ = Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U (D * D * Matrix.diagonal ev) := by
      rw [← map_mul, ← map_mul]
    _ = 1 := by rw [hdiag, map_one]

/-- The squared Euclidean norm of `covInvSqrt hS *ᵥ v` equals the quadratic form
`v ⬝ᵥ (S⁻¹ *ᵥ v)`. -/
theorem dotProduct_covInvSqrt_mulVec_self {S : Matrix m m ℝ} (hS : S.PosDef) (v : m → ℝ) :
    ∑ i, ((covInvSqrt hS *ᵥ v) i) ^ 2 = v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  have hmulVec_dot : ∀ (M : Matrix m m ℝ) (x y : m → ℝ), (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
    intro M x y
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  calc
    ∑ i, ((covInvSqrt hS *ᵥ v) i) ^ 2 = (covInvSqrt hS *ᵥ v) ⬝ᵥ (covInvSqrt hS *ᵥ v) := by
      simp [dotProduct, sq]
    _ = v ⬝ᵥ ((covInvSqrt hS)ᵀ *ᵥ (covInvSqrt hS *ᵥ v)) := hmulVec_dot _ _ _
    _ = v ⬝ᵥ (S⁻¹ *ᵥ v) := by
      rw [transpose_covInvSqrt, Matrix.mulVec_mulVec, covInvSqrt_mul_covInvSqrt]

/-- For scaled white Gaussian noise $\mathsf{\Sigma} = \omega^2 \mathsf{I}$ with $\omega > 0$, the
covariance inverse square root satisfies $\mathsf{\Sigma}^{-1/2} = \omega^{-1} \mathsf{I}$. -/
@[simp, grind =]
theorem covInvSqrt_whiteNoise {ω : ℝ} (hω : 0 < ω)
    (hS : ((ω ^ 2) • (1 : Matrix m m ℝ)).PosDef) :
    covInvSqrt hS = ω⁻¹ • (1 : Matrix m m ℝ) := by
  rw [covInvSqrt_def]
  have hev : ∀ i : m, hS.isHermitian.eigenvalues i = ω ^ 2 := fun i ↦ by
    rw [hS.isHermitian.eigenvalues_eq]
    let u := hS.isHermitian.eigenvectorBasis i
    have horth : ‖u‖ = 1 := hS.isHermitian.eigenvectorBasis.orthonormal.1 i
    have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have h1 : inner ℝ u u = u.ofLp ⬝ᵥ u.ofLp := by
        simpa using EuclideanSpace.inner_eq_star_dotProduct u u
      rw [← h1, real_inner_self_eq_norm_sq, horth, one_pow]
    simp [u, Matrix.smul_mulVec, dotProduct_smul, hu_dot]
  have hdiag : (Matrix.diagonal fun i : m ↦ (Real.sqrt (hS.isHermitian.eigenvalues i))⁻¹) =
      ω⁻¹ • (1 : Matrix m m ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hev i, Real.sqrt_sq hω.le]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag, map_smul, map_one]

end CovInvSqrt

/-- Unnormalized Gaussian likelihood kernel
$\xi \mapsto \exp(-\frac{1}{2} \|\mathsf{\Sigma}^{-1/2}(b - F(\xi))\|_2^2)$ for an additive
zero-mean Gaussian observation model $b = F(\xi) + \varepsilon$. -/
noncomputable def gaussianLikelihoodKernel (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (ξ : n → ℝ) : ℝ :=
  Real.exp (-(1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - F ξ)) i) ^ 2)
/-- Definitional formula for `gaussianLikelihoodKernel`. -/
theorem gaussianLikelihoodKernel_def (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (ξ : n → ℝ) :
    gaussianLikelihoodKernel S_inv_sqrt b F ξ =
      Real.exp (-(1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - F ξ)) i) ^ 2) := rfl
/-- The Gaussian likelihood kernel is strictly positive everywhere. -/
theorem gaussianLikelihoodKernel_pos (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (ξ : n → ℝ) : 0 < gaussianLikelihoodKernel S_inv_sqrt b F ξ :=
  Real.exp_pos _
/-- The Gaussian likelihood kernel is nonnegative everywhere. -/
theorem gaussianLikelihoodKernel_nonneg (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (ξ : n → ℝ) : 0 ≤ gaussianLikelihoodKernel S_inv_sqrt b F ξ :=
  (gaussianLikelihoodKernel_pos S_inv_sqrt b F ξ).le
/-- The Gaussian likelihood kernel is bounded above by $1$. -/
theorem gaussianLikelihoodKernel_le_one (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (ξ : n → ℝ) : gaussianLikelihoodKernel S_inv_sqrt b F ξ ≤ 1 := by
  rw [gaussianLikelihoodKernel_def, Real.exp_le_one_iff]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ((S_inv_sqrt *ᵥ (b - F ξ)) i)]
@[simp, grind =]
theorem gaussianLikelihoodKernel_self (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) {ξ : n → ℝ} (hξ : F ξ = b) :
    gaussianLikelihoodKernel S_inv_sqrt b F ξ = 1 := by simp [gaussianLikelihoodKernel_def, hξ]
/-- Under scaled white noise $\mathsf{\Sigma}^{-1/2} = \omega^{-1} \mathsf{I}$, the Gaussian
likelihood kernel reduces to $\exp(-\frac{1}{2\omega^2} \sum_i (b_i - F(\xi)_i)^2)$. -/
@[simp, grind =]
theorem gaussianLikelihoodKernel_whiteNoise [DecidableEq m] (ω : ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (ξ : n → ℝ) :
    gaussianLikelihoodKernel (ω⁻¹ • (1 : Matrix m m ℝ)) b F ξ =
      Real.exp (-(1 / (2 * ω ^ 2)) * ∑ i, (b i - F ξ i) ^ 2) := by
  rw [gaussianLikelihoodKernel_def]; congr 1
  have hterm : ∀ i : m,
      (((ω⁻¹ • (1 : Matrix m m ℝ)) *ᵥ (b - F ξ)) i) ^ 2 = (ω ^ 2)⁻¹ * (b i - F ξ i) ^ 2 := by
    intro i
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

end CovarianceAndLikelihood

/-! ### 2. Conditionally Gaussian prior and generalized gamma hyperprior -/

section Priors

variable {N : Type*} [Fintype N]

private lemma prod_rpow_of_pos {f : N → ℝ} (hf : ∀ j, 0 < f j) (p : ℝ) :
    (∏ j, f j) ^ p = ∏ j, (f j) ^ p := by
  rw [Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ hf j), Real.log_prod fun j _ ↦ (hf j).ne',
    Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_def_of_pos (hf j) p).symm

/-- Conditionally Gaussian prior kernel
$(\prod_j \theta_j)^{-1/2} \exp(-\frac{1}{2} \sum_j \zeta_j^2 / \theta_j)$ for the increment vector
$\zeta$ given variance parameters $\theta$. -/
noncomputable def condGaussianPriorKernel (θ ζ : N → ℝ) : ℝ :=
  (∏ j, θ j) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2) * ∑ j, (ζ j) ^ 2 / θ j)
/-- Definitional formula for `condGaussianPriorKernel`. -/
theorem condGaussianPriorKernel_def (θ ζ : N → ℝ) :
    condGaussianPriorKernel θ ζ =
      (∏ j, θ j) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2) * ∑ j, (ζ j) ^ 2 / θ j) := rfl
@[simp, grind =]
theorem condGaussianPriorKernel_zero_right (θ : N → ℝ) :
    condGaussianPriorKernel θ 0 = (∏ j, θ j) ^ (-(1 / 2 : ℝ)) := by
  simp [condGaussianPriorKernel_def]
/-- When all prior variances $\theta_j$ are strictly positive, `condGaussianPriorKernel θ ζ` is
strictly positive. -/
theorem condGaussianPriorKernel_pos {θ : N → ℝ} (hθ : ∀ j, 0 < θ j) (ζ : N → ℝ) :
    0 < condGaussianPriorKernel θ ζ :=
  mul_pos (Real.rpow_pos_of_pos (Finset.prod_pos fun j _ ↦ hθ j) _) (Real.exp_pos _)
/-- When all prior variances $\theta_j$ are nonnegative, `condGaussianPriorKernel θ ζ` is
nonnegative. -/
theorem condGaussianPriorKernel_nonneg {θ : N → ℝ} (hθ : ∀ j, 0 ≤ θ j) (ζ : N → ℝ) :
    0 ≤ condGaussianPriorKernel θ ζ :=
  mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun j _ ↦ hθ j) _) (Real.exp_nonneg _)

/-- The product of $N$ independent centered one-dimensional Gaussian densities with variances
$\theta_j > 0$ equals $(2\pi)^{-N/2}$ times `condGaussianPriorKernel θ ζ`. -/
theorem prod_gaussianPDFReal_eq_condGaussianPriorKernel {θ : N → ℝ} (hθ : ∀ j, 0 < θ j)
    (ζ : N → ℝ) :
    (∏ j, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (θ j)) (ζ j)) =
      (2 * Real.pi) ^ (-(Fintype.card N : ℝ) / 2) * condGaussianPriorKernel θ ζ := by
  have hfactor : ∀ j : N,
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (θ j)) (ζ j) =
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (θ j) ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(1 / 2) * ((ζ j) ^ 2 / θ j)) := fun j ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, Real.coe_toNNReal _ (hθ j).le]
    have h2pi : 0 ≤ 2 * Real.pi := by positivity
    rw [Real.sqrt_mul h2pi, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_neg h2pi, ← Real.rpow_neg (hθ j).le]
    congr 2; ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, ← Finset.mul_sum, ← prod_rpow_of_pos hθ, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), condGaussianPriorKernel_def, mul_assoc]
  congr 2; ring

/-- Product generalized gamma hyperprior probability density function
$\pi_\theta(\theta) = \prod_{j=1}^N \pi_{\theta_j}(\theta_j)$ with power parameter $r$, shape
parameter $\beta$, and positive scale vector $\vartheta$. -/
noncomputable def genGammaHyperpriorPDF (r β : ℝ) (ϑ θ : N → ℝ) : ℝ :=
  ∏ j, TauCeti.Probability.generalizedGammaPDFReal β r (ϑ j) (θ j)
/-- Definitional formula for `genGammaHyperpriorPDF`. -/
theorem genGammaHyperpriorPDF_def (r β : ℝ) (ϑ θ : N → ℝ) :
    genGammaHyperpriorPDF r β ϑ θ =
      ∏ j, TauCeti.Probability.generalizedGammaPDFReal β r (ϑ j) (θ j) := rfl
/-- The generalized gamma hyperprior density is nonnegative for all parameters and arguments. -/
theorem genGammaHyperpriorPDF_nonneg (r β : ℝ) (ϑ θ : N → ℝ) :
    0 ≤ genGammaHyperpriorPDF r β ϑ θ :=
  Finset.prod_nonneg fun j _ ↦ TauCeti.Probability.generalizedGammaPDFReal_nonneg β r (ϑ j) (θ j)
/-- The generalized gamma hyperprior density vanishes whenever at least one component $\theta_j$ is
nonpositive. -/
theorem genGammaHyperpriorPDF_eq_zero_of_nonpos {r β : ℝ} {ϑ θ : N → ℝ} {j : N} (hj : θ j ≤ 0) :
    genGammaHyperpriorPDF r β ϑ θ = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (TauCeti.Probability.generalizedGammaPDFReal_of_nonpos hj)
/-- Explicit product formula for `genGammaHyperpriorPDF` on the positive orthant $\theta_j > 0$ at
valid hyperparameters $\beta > 0$, $r \ne 0$, and $\vartheta_j > 0$. -/
theorem genGammaHyperpriorPDF_eq_prod {r β : ℝ} {ϑ θ : N → ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (hθ : ∀ j, 0 < θ j) :
    genGammaHyperpriorPDF r β ϑ θ =
      ∏ j, |r| / (Real.Gamma β * ϑ j) * (θ j / ϑ j) ^ (r * β - 1) *
        Real.exp (-((θ j / ϑ j) ^ r)) := by
  rw [genGammaHyperpriorPDF_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [TauCeti.Probability.generalizedGammaPDFReal_of_pos hβ hr (hϑ j) (hθ j),
    mul_comm (ϑ j) (Real.Gamma β), mul_comm β r]
/-- At valid hyperparameters $\beta > 0$, $r \ne 0$, and $\vartheta_j > 0$, the generalized gamma
hyperprior density is strictly positive on $(0, \infty)^N$. -/
theorem genGammaHyperpriorPDF_pos {r β : ℝ} {ϑ θ : N → ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (hθ : ∀ j, 0 < θ j) :
    0 < genGammaHyperpriorPDF r β ϑ θ := by
  rw [genGammaHyperpriorPDF_eq_prod hβ hr hϑ hθ]
  exact Finset.prod_pos fun j _ ↦ mul_pos
    (mul_pos (div_pos (abs_pos.mpr hr) (mul_pos (Real.Gamma_pos_of_pos hβ) (hϑ j)))
      (Real.rpow_pos_of_pos (div_pos (hθ j) (hϑ j)) _)) (Real.exp_pos _)

/-- Product probability measure on $\mathbb{R}^N$ modeling mutually independent generalized gamma
prior variances $\theta_j \sim \mathrm{GenGamma}(\beta, r, \vartheta_j)$. -/
noncomputable def genGammaHyperpriorMeasure (r β : ℝ) (ϑ : N → ℝ) : Measure (N → ℝ) :=
  Measure.pi fun j ↦ TauCeti.Probability.generalizedGammaMeasure β r (ϑ j)
/-- Definitional formula for `genGammaHyperpriorMeasure`. -/
theorem genGammaHyperpriorMeasure_def (r β : ℝ) (ϑ : N → ℝ) :
    genGammaHyperpriorMeasure r β ϑ =
      Measure.pi fun j ↦ TauCeti.Probability.generalizedGammaMeasure β r (ϑ j) := rfl
/-- For $\beta > 0$, $r \ne 0$, and $\vartheta_j > 0$, the product generalized gamma hyperprior
measure is a probability measure on $\mathbb{R}^N$. -/
theorem isProbabilityMeasure_genGammaHyperpriorMeasure {r β : ℝ} {ϑ : N → ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) :
    IsProbabilityMeasure (genGammaHyperpriorMeasure r β ϑ) := by
  rw [genGammaHyperpriorMeasure_def]; refine ⟨?_⟩; rw [Measure.pi_univ]
  exact Finset.prod_eq_one fun j _ ↦
    (TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hβ hr (hϑ j)).measure_univ

end Priors

/-! ### 3. Joint prior, Gibbs energy, and Bayes posterior proportionality -/

section JointPrior

variable {N : Type*} [Fintype N]

/-- Normalization factor $(|r| / \Gamma(\beta))^N \prod_j \vartheta_j^{-3/2}$ relating the joint
prior kernel `condGaussianPriorKernel θ ζ * genGammaHyperpriorPDF r β ϑ θ` to its exponential Gibbs
form. -/
noncomputable def jointPriorNormConst (r β : ℝ) (ϑ : N → ℝ) : ℝ :=
  (|r| / Real.Gamma β) ^ Fintype.card N * ∏ j, (ϑ j) ^ (-(3 / 2 : ℝ))
/-- Definitional formula for `jointPriorNormConst`. -/
theorem jointPriorNormConst_def (r β : ℝ) (ϑ : N → ℝ) :
    jointPriorNormConst r β ϑ =
      (|r| / Real.Gamma β) ^ Fintype.card N * ∏ j, (ϑ j) ^ (-(3 / 2 : ℝ)) := rfl
/-- For $\beta > 0$, $r \ne 0$, and $\vartheta_j > 0$, `jointPriorNormConst r β ϑ` is strictly
positive. -/
theorem jointPriorNormConst_pos {r β : ℝ} {ϑ : N → ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) : 0 < jointPriorNormConst r β ϑ :=
  mul_pos (pow_pos (div_pos (abs_pos.mpr hr) (Real.Gamma_pos_of_pos hβ)) _)
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hϑ j) _)

/-- Exact exponential factorization of the joint prior of $(\zeta, \theta)$ on $(0, \infty)^N$:
the product of the conditionally Gaussian prior kernel and the generalized gamma hyperprior density
equals `jointPriorNormConst r β ϑ` times the exponential of the negative prior Gibbs terms. -/
theorem jointPrior_eq_const_mul_exp {r β : ℝ} {ϑ ζ θ : N → ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (hθ : ∀ j, 0 < θ j) :
    condGaussianPriorKernel θ ζ * genGammaHyperpriorPDF r β ϑ θ =
      jointPriorNormConst r β ϑ *
        Real.exp (-(1 / 2) * ∑ j, (ζ j) ^ 2 / θ j -
          ∑ j, (θ j / ϑ j) ^ r + (r * β - 3 / 2) * ∑ j, Real.log (θ j / ϑ j)) := by
  rw [condGaussianPriorKernel_def, genGammaHyperpriorPDF_eq_prod hβ hr hϑ hθ,
    jointPriorNormConst_def, prod_rpow_of_pos hθ]
  have hcoord : ∀ j : N,
      (θ j) ^ (-(1 / 2 : ℝ)) * (|r| / (Real.Gamma β * ϑ j) * (θ j / ϑ j) ^ (r * β - 1) *
          Real.exp (-((θ j / ϑ j) ^ r))) =
        (|r| / Real.Gamma β * (ϑ j) ^ (-(3 / 2 : ℝ))) *
          Real.exp (-((θ j / ϑ j) ^ r) + (r * β - 3 / 2) * Real.log (θ j / ϑ j)) := fun j ↦ by
    have hdiv_pos : 0 < θ j / ϑ j := div_pos (hθ j) (hϑ j)
    have hθ_split : (θ j) ^ (-(1 / 2 : ℝ)) =
        (θ j / ϑ j) ^ (-(1 / 2 : ℝ)) * (ϑ j) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.mul_rpow hdiv_pos.le (hϑ j).le, div_mul_cancel₀ _ (hϑ j).ne']
    have hϑ_pow : (ϑ j) ^ (-(1 / 2 : ℝ)) * (ϑ j)⁻¹ = (ϑ j) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (hϑ j)]; norm_num
    have hu_pow : (θ j / ϑ j) ^ (-(1 / 2 : ℝ)) * (θ j / ϑ j) ^ (r * β - 1) =
        Real.exp ((r * β - 3 / 2) * Real.log (θ j / ϑ j)) := by
      rw [← Real.rpow_add hdiv_pos, Real.rpow_def_of_pos hdiv_pos]; congr 1; ring
    rw [hθ_split, div_mul_eq_div_div, div_eq_mul_inv]
    calc
      (θ j / ϑ j) ^ (-(1 / 2 : ℝ)) * (ϑ j) ^ (-(1 / 2 : ℝ)) *
          (|r| / Real.Gamma β * (ϑ j)⁻¹ * (θ j / ϑ j) ^ (r * β - 1) *
            Real.exp (-((θ j / ϑ j) ^ r))) =
        (|r| / Real.Gamma β * ((ϑ j) ^ (-(1 / 2 : ℝ)) * (ϑ j)⁻¹)) *
          (((θ j / ϑ j) ^ (-(1 / 2 : ℝ)) * (θ j / ϑ j) ^ (r * β - 1)) *
            Real.exp (-((θ j / ϑ j) ^ r))) := by ring
      _ = (|r| / Real.Gamma β * (ϑ j) ^ (-(3 / 2 : ℝ))) *
          Real.exp (-((θ j / ϑ j) ^ r) + (r * β - 3 / 2) * Real.log (θ j / ϑ j)) := by
        rw [hϑ_pow, hu_pow, ← Real.exp_add]; ring_nf
  rw [mul_right_comm, ← Finset.prod_mul_distrib, mul_comm]; simp_rw [hcoord]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    mul_comm (Real.exp _) _, mul_assoc, ← Real.exp_add]
  congr 2; ring

end JointPrior

section GibbsAndPosterior

variable {m n N : Type*} [Fintype m] [Fintype n] [Fintype N]

/-- Gibbs energy functional
$$G(\zeta, \theta) = \frac{1}{2}\|\mathsf{\Sigma}^{-1/2}(b - F(\mathsf{L}^\dagger \zeta))\|_2^2
  + \frac{1}{2}\sum_{j=1}^N \frac{\zeta_j^2}{\theta_j}
  + \sum_{j=1}^N \left(\frac{\theta_j}{\vartheta_j}\right)^r
  - \left(r\beta - \frac{3}{2}\right)\sum_{j=1}^N \log\frac{\theta_j}{\vartheta_j}$$
associated with the hierarchical Bayesian EIT inverse problem. -/
noncomputable def gibbsEnergy (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (r β : ℝ) (ϑ ζ θ : N → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ ζ))) i) ^ 2 +
  (1 / 2) * ∑ j, (ζ j) ^ 2 / θ j +
  ∑ j, (θ j / ϑ j) ^ r -
  (r * β - 3 / 2) * ∑ j, Real.log (θ j / ϑ j)
/-- Definitional formula for `gibbsEnergy`. -/
theorem gibbsEnergy_def (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (r β : ℝ) (ϑ ζ θ : N → ℝ) :
    gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ =
      (1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ ζ))) i) ^ 2 +
      (1 / 2) * ∑ j, (ζ j) ^ 2 / θ j + ∑ j, (θ j / ϑ j) ^ r -
      (r * β - 3 / 2) * ∑ j, Real.log (θ j / ϑ j) := rfl

/-- Unnormalized Bayes posterior kernel combining the Gaussian likelihood at
$\mathsf{L}^\dagger\zeta$, the conditionally Gaussian increment prior kernel, and the generalized
gamma hyperprior density. -/
noncomputable def posteriorKernel (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (r β : ℝ) (ϑ ζ θ : N → ℝ) : ℝ :=
  gaussianLikelihoodKernel S_inv_sqrt b F (L.pinv *ᵥ ζ) *
    condGaussianPriorKernel θ ζ * genGammaHyperpriorPDF r β ϑ θ
/-- Definitional formula for `posteriorKernel`. -/
theorem posteriorKernel_def (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (r β : ℝ) (ϑ ζ θ : N → ℝ) :
    posteriorKernel S_inv_sqrt b F L r β ϑ ζ θ =
      gaussianLikelihoodKernel S_inv_sqrt b F (L.pinv *ᵥ ζ) *
        condGaussianPriorKernel θ ζ * genGammaHyperpriorPDF r β ϑ θ := rfl

/-- Exact Bayes posterior proportionality: for $\beta > 0$, $r \ne 0$, $\vartheta_j > 0$, and
$\theta_j > 0$, the product of likelihood, conditionally Gaussian prior kernel, and generalized
gamma hyperprior density equals `jointPriorNormConst r β ϑ * exp (-gibbsEnergy ...)`. -/
theorem posteriorKernel_eq_const_mul_exp_neg_gibbsEnergy
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ ζ θ : N → ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (hθ : ∀ j, 0 < θ j) :
    gaussianLikelihoodKernel S_inv_sqrt b F (L.pinv *ᵥ ζ) *
        condGaussianPriorKernel θ ζ * genGammaHyperpriorPDF r β ϑ θ =
      jointPriorNormConst r β ϑ * Real.exp (-gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ) := by
  rw [mul_assoc, jointPrior_eq_const_mul_exp hβ hr hϑ hθ, gaussianLikelihoodKernel_def,
    gibbsEnergy_def, ← mul_assoc, mul_comm (Real.exp _) (jointPriorNormConst r β ϑ),
    mul_assoc, ← Real.exp_add]
  congr 2; ring
/-- Named-posterior-kernel form of `posteriorKernel_eq_const_mul_exp_neg_gibbsEnergy`. -/
theorem posteriorKernel_eq_jointPriorNormConst_mul_exp
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ ζ θ : N → ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (hθ : ∀ j, 0 < θ j) :
    posteriorKernel S_inv_sqrt b F L r β ϑ ζ θ =
      jointPriorNormConst r β ϑ * Real.exp (-gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ) :=
  posteriorKernel_eq_const_mul_exp_neg_gibbsEnergy S_inv_sqrt b F L hβ hr hϑ hθ

/-- A pair $(\zeta^*, \theta^*)$ is a Maximum A Posteriori (MAP) estimate for the Gibbs energy if
$\zeta^* \in \mathrm{range}(\mathsf{L})$, $\theta^*_j > 0$ for all $j$, and $(\zeta^*, \theta^*)$
minimizes `gibbsEnergy` over all $\zeta \in \mathrm{range}(\mathsf{L})$ and
$\theta \in (0, \infty)^N$. -/
def IsGibbsMAPEstimate (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (r β : ℝ) (ϑ ζ_star θ_star : N → ℝ) : Prop :=
  ζ_star ∈ Set.range L.mulVec ∧ (∀ j, 0 < θ_star j) ∧
    ∀ ζ ∈ Set.range L.mulVec, ∀ θ : N → ℝ, (∀ j, 0 < θ j) →
      gibbsEnergy S_inv_sqrt b F L r β ϑ ζ_star θ_star ≤ gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ
/-- Definitional unfolding of `IsGibbsMAPEstimate`. -/
theorem isGibbsMAPEstimate_def (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ)
    (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ) (r β : ℝ) (ϑ ζ_star θ_star : N → ℝ) :
    IsGibbsMAPEstimate S_inv_sqrt b F L r β ϑ ζ_star θ_star ↔
      ζ_star ∈ Set.range L.mulVec ∧ (∀ j, 0 < θ_star j) ∧
        ∀ ζ ∈ Set.range L.mulVec, ∀ θ : N → ℝ, (∀ j, 0 < θ j) →
          gibbsEnergy S_inv_sqrt b F L r β ϑ ζ_star θ_star ≤
            gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ := Iff.rfl
@[simp, grind =]
theorem isGibbsMAPEstimate_iff {S_inv_sqrt : Matrix m m ℝ} {b : m → ℝ}
    {F : (n → ℝ) → (m → ℝ)} {L : Matrix N n ℝ} {r β : ℝ} {ϑ ζ_star θ_star : N → ℝ} :
    IsGibbsMAPEstimate S_inv_sqrt b F L r β ϑ ζ_star θ_star ↔
      ζ_star ∈ Set.range L.mulVec ∧ (∀ j, 0 < θ_star j) ∧
        ∀ ζ ∈ Set.range L.mulVec, ∀ θ : N → ℝ, (∀ j, 0 < θ j) →
          gibbsEnergy S_inv_sqrt b F L r β ϑ ζ_star θ_star ≤
            gibbsEnergy S_inv_sqrt b F L r β ϑ ζ θ := Iff.rfl

/-- Minimizing the Gibbs energy over $\zeta \in \mathrm{range}(\mathsf{L})$ and
$\theta \in (0, \infty)^N$ is equivalent to maximizing `posteriorKernel` over the same domain. -/
theorem isGibbsMAPEstimate_iff_maximize_posteriorKernel
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ : N → ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (ζ_star θ_star : N → ℝ) :
    IsGibbsMAPEstimate S_inv_sqrt b F L r β ϑ ζ_star θ_star ↔
      ζ_star ∈ Set.range L.mulVec ∧ (∀ j, 0 < θ_star j) ∧
        ∀ ζ ∈ Set.range L.mulVec, ∀ θ : N → ℝ, (∀ j, 0 < θ j) →
          posteriorKernel S_inv_sqrt b F L r β ϑ ζ θ ≤
            posteriorKernel S_inv_sqrt b F L r β ϑ ζ_star θ_star := by
  have hC : 0 < jointPriorNormConst r β ϑ := jointPriorNormConst_pos hβ hr hϑ
  rw [isGibbsMAPEstimate_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hθ_star ↦
    forall₂_congr fun ζ _ ↦ forall₂_congr fun θ hθ ↦ ?_
  rw [posteriorKernel_eq_jointPriorNormConst_mul_exp S_inv_sqrt b F L hβ hr hϑ hθ,
    posteriorKernel_eq_jointPriorNormConst_mul_exp S_inv_sqrt b F L hβ hr hϑ hθ_star,
    mul_le_mul_iff_right₀ hC, Real.exp_le_exp, neg_le_neg_iff]

/-- Maximizing `posteriorKernel` over $\zeta \in \mathrm{range}(\mathsf{L})$ and all
$\theta \in \mathbb{R}^N$ automatically enforces $\theta^*_j > 0$ (since the hyperprior density
vanishes outside $(0, \infty)^N$) and is equivalent to `IsGibbsMAPEstimate`. -/
theorem isGibbsMAPEstimate_iff_maximize_posteriorKernel_univ
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ : N → ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (ζ_star θ_star : N → ℝ) :
    IsGibbsMAPEstimate S_inv_sqrt b F L r β ϑ ζ_star θ_star ↔
      ζ_star ∈ Set.range L.mulVec ∧
        ∀ ζ ∈ Set.range L.mulVec, ∀ θ : N → ℝ,
          posteriorKernel S_inv_sqrt b F L r β ϑ ζ θ ≤
            posteriorKernel S_inv_sqrt b F L r β ϑ ζ_star θ_star := by
  rw [isGibbsMAPEstimate_iff_maximize_posteriorKernel S_inv_sqrt b F L hβ hr hϑ]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hθ_star, hmax⟩ ζ hζ θ ↦ ?_, fun hmax ↦ ?_⟩
  · by_cases hθ : ∀ j, 0 < θ j
    · exact hmax ζ hζ θ hθ
    · push Not at hθ; obtain ⟨j, hj⟩ := hθ
      rw [posteriorKernel_def, genGammaHyperpriorPDF_eq_zero_of_nonpos hj, mul_zero,
        posteriorKernel_eq_jointPriorNormConst_mul_exp S_inv_sqrt b F L hβ hr hϑ hθ_star]
      exact mul_nonneg (jointPriorNormConst_pos hβ hr hϑ).le (Real.exp_nonneg _)
  · refine ⟨fun j ↦ ?_, fun ζ hζ θ _ ↦ hmax ζ hζ θ⟩
    by_contra! hj
    have hz : posteriorKernel S_inv_sqrt b F L r β ϑ ζ_star θ_star = 0 := by
      rw [posteriorKernel_def, genGammaHyperpriorPDF_eq_zero_of_nonpos hj, mul_zero]
    have hpos : 0 < posteriorKernel S_inv_sqrt b F L r β ϑ 0 ϑ := by
      rw [posteriorKernel_eq_jointPriorNormConst_mul_exp S_inv_sqrt b F L hβ hr hϑ hϑ]
      exact mul_pos (jointPriorNormConst_pos hβ hr hϑ) (Real.exp_pos _)
    linarith [hmax 0 ⟨0, Matrix.mulVec_zero L⟩ ϑ]

end GibbsAndPosterior

/-! ### 4. Convexity, MAP existence/uniqueness ($r \ge 1$), and $0 < r < 1$ local convexity -/

section ConvexityAndExistence

/-- Perspective convexity of the quadratic-over-linear function $(z, t) \mapsto z^2 / t$ on
$\mathbb{R} \times (0, \infty)$. -/
theorem convexOn_sq_div :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (fun p : ℝ × ℝ ↦ p.1 ^ 2 / p.2) := by
  refine ⟨convex_univ.prod (convex_Ioi 0), ?_⟩
  rintro ⟨z₁, t₁⟩ ⟨_, ht₁⟩ ⟨z₂, t₂⟩ ⟨_, ht₂⟩ a b ha hb hab
  replace ht₁ : 0 < t₁ := ht₁; replace ht₂ : 0 < t₂ := ht₂
  have hatb : 0 < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [← sub_nonneg]
  have hdiff :
      a * (z₁ ^ 2 / t₁) + b * (z₂ ^ 2 / t₂) - (a * z₁ + b * z₂) ^ 2 / (a * t₁ + b * t₂) =
        a * b * (z₁ * t₂ - z₂ * t₁) ^ 2 / (t₁ * t₂ * (a * t₁ + b * t₂)) := by
    have := ht₁.ne'; have := ht₂.ne'; have := hatb.ne'; field_simp; ring
  rw [hdiff]
  exact div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    (mul_pos (mul_pos ht₁ ht₂) hatb).le

/-- One-dimensional generalized gamma hyperprior penalty
$g(\theta) = (\theta / \vartheta)^r - (r\beta - 3/2) \log(\theta / \vartheta)$. -/
noncomputable def hyperpriorPenalty (r β s x : ℝ) : ℝ :=
  (x / s) ^ r - (r * β - 3 / 2) * Real.log (x / s)
/-- Definitional formula for `hyperpriorPenalty`. -/
theorem hyperpriorPenalty_def (r β s x : ℝ) :
    hyperpriorPenalty r β s x = (x / s) ^ r - (r * β - 3 / 2) * Real.log (x / s) := rfl
/-- Inflection point
$\theta_{\mathrm{infl}} = \vartheta \left(\frac{r\beta - 3/2}{r(1 - r)}\right)^{1/r}$
separating the locally convex and strictly concave regimes of `hyperpriorPenalty` when $0 < r < 1$
and $r\beta - 3/2 > 0$. -/
noncomputable def hyperpriorInflectionPoint (r β s : ℝ) : ℝ :=
  s * ((r * β - 3 / 2) / (r * (1 - r))) ^ (1 / r)
/-- Definitional formula for `hyperpriorInflectionPoint`. -/
theorem hyperpriorInflectionPoint_def (r β s : ℝ) :
    hyperpriorInflectionPoint r β s = s * ((r * β - 3 / 2) / (r * (1 - r))) ^ (1 / r) := rfl
/-- For $0 < r < 1$, $r\beta - 3/2 > 0$, and $\vartheta > 0$, the inflection point
`hyperpriorInflectionPoint r β s` is strictly positive. -/
theorem hyperpriorInflectionPoint_pos {r β s : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hη : 0 < r * β - 3 / 2) (hs : 0 < s) :
    0 < hyperpriorInflectionPoint r β s :=
  mul_pos hs (Real.rpow_pos_of_pos (div_pos hη (mul_pos hr₀ (sub_pos.mpr hr₁))) _)

private lemma strictConvexOn_hyperpriorPenalty_Ioi {r β s : ℝ}
    (hr : 1 ≤ r) (hη : 0 < r * β - 3 / 2) (hs : 0 < s) :
    StrictConvexOn ℝ (Set.Ioi 0) (hyperpriorPenalty r β s) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  replace hx : 0 < x := hx; replace hy : 0 < y := hy
  dsimp only [smul_eq_mul]; simp only [hyperpriorPenalty_def]
  have hdiv_comb : (a * x + b * y) / s = a * (x / s) + b * (y / s) := by ring
  rw [hdiv_comb]
  have hx_div : 0 < x / s := div_pos hx hs
  have hy_div : 0 < y / s := div_pos hy hs
  have hne_div : x / s ≠ y / s := fun h ↦ hxy ((div_left_inj₀ hs.ne').mp h)
  have hrpow := (convexOn_rpow hr).2 (show x / s ∈ Set.Ici (0 : ℝ) from hx_div.le)
    (show y / s ∈ Set.Ici (0 : ℝ) from hy_div.le) ha.le hb.le hab
  have hlog := strictConcaveOn_log_Ioi.2 (show x / s ∈ Set.Ioi (0 : ℝ) from hx_div)
    (show y / s ∈ Set.Ioi (0 : ℝ) from hy_div) hne_div ha hb hab
  dsimp only [smul_eq_mul] at hrpow hlog
  linarith [mul_lt_mul_of_pos_left hlog hη]

private lemma strictConvexOn_priorCoord {r β s : ℝ}
    (hr : 1 ≤ r) (hη : 0 < r * β - 3 / 2) (hs : 0 < s) :
    StrictConvexOn ℝ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
      (fun p : ℝ × ℝ ↦ (1 / 2) * (p.1 ^ 2 / p.2) + hyperpriorPenalty r β s p.2) := by
  refine ⟨Convex.prod (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (convex_Ioi 0), ?_⟩
  rintro ⟨z₁, t₁⟩ ⟨_, ht₁⟩ ⟨z₂, t₂⟩ ⟨_, ht₂⟩ hp_ne a b ha hb hab
  replace ht₁ : 0 < t₁ := ht₁; replace ht₂ : 0 < t₂ := ht₂
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  by_cases ht_eq : t₁ = t₂
  · subst ht_eq
    have hz_ne : z₁ ≠ z₂ := fun hz ↦ hp_ne (Prod.ext hz rfl)
    have hat : a * t₁ + b * t₁ = t₁ := by linear_combination t₁ * hab
    rw [hat]
    have hpen : a * hyperpriorPenalty r β s t₁ + b * hyperpriorPenalty r β s t₁ =
        hyperpriorPenalty r β s t₁ := by linear_combination hyperpriorPenalty r β s t₁ * hab
    have hsq_strict : (a * z₁ + b * z₂) ^ 2 / t₁ < a * (z₁ ^ 2 / t₁) + b * (z₂ ^ 2 / t₁) := by
      rw [← sub_pos]
      have hdiff : a * (z₁ ^ 2 / t₁) + b * (z₂ ^ 2 / t₁) - (a * z₁ + b * z₂) ^ 2 / t₁ =
          a * b * (z₁ - z₂) ^ 2 / t₁ := by
        have := ht₁.ne'; field_simp; linear_combination -(z₁ ^ 2 * a + z₂ ^ 2 * b) * hab
      rw [hdiff]
      exact div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz_ne))) ht₁
    linarith
  · have h := convexOn_sq_div.2
      (show ((z₁, t₁) : ℝ × ℝ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) from ⟨trivial, ht₁⟩)
      (show ((z₂, t₂) : ℝ × ℝ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) from ⟨trivial, ht₂⟩) ha.le hb.le hab
    dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
    have hpen_lt := (strictConvexOn_hyperpriorPenalty_Ioi hr hη hs).2
      (show t₁ ∈ Set.Ioi (0 : ℝ) from ht₁) (show t₂ ∈ Set.Ioi (0 : ℝ) from ht₂) ht_eq ha hb hab
    dsimp only [smul_eq_mul] at hpen_lt; linarith

private lemma convex_gibbsRangeDomain {n N : Type*} [Fintype n] (L : Matrix N n ℝ) :
    Convex ℝ (Set.range L.mulVec ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j}) := by
  have hrange : Set.range L.mulVec = (LinearMap.range L.mulVecLin : Set (N → ℝ)) := by ext; simp
  have hpos : {θ : N → ℝ | ∀ j, 0 < θ j} = Set.pi Set.univ fun _ : N ↦ Set.Ioi (0 : ℝ) := by
    ext; simp
  rw [hrange, hpos]
  exact (LinearMap.range L.mulVecLin).convex.prod (convex_pi fun _ _ ↦ convex_Ioi 0)

section LinearForwardConvexity

variable {m n N : Type*} [Fintype m] [Fintype n] [Fintype N]

private lemma convexOn_linearDataFidelity
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (A : Matrix m n ℝ) (L : Matrix N n ℝ) :
    ConvexOn ℝ (Set.univ ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j})
      (fun p : (N → ℝ) × (N → ℝ) ↦
        (1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p.1))) i) ^ 2) := by
  have hdom : Convex ℝ ((Set.univ : Set (N → ℝ)) ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j}) := by
    refine Convex.prod convex_univ ?_
    have hpi : {θ : N → ℝ | ∀ j, 0 < θ j} = Set.pi Set.univ fun _ : N ↦ Set.Ioi (0 : ℝ) := by
      ext; simp
    rw [hpi]; exact convex_pi fun _ _ ↦ convex_Ioi 0
  refine ⟨hdom, ?_⟩
  intro p₁ _ p₂ _ w₁ w₂ hw₁ hw₂ hw
  have hcoord : ∀ i : m,
      ((S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ (w₁ • p₁.1 + w₂ • p₂.1)))) i) ^ 2 ≤
        w₁ * ((S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p₁.1))) i) ^ 2 +
          w₂ * ((S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p₂.1))) i) ^ 2 := fun i ↦ by
    have haff : (S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ (w₁ • p₁.1 + w₂ • p₂.1)))) i =
        w₁ * (S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p₁.1))) i +
          w₂ * (S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p₂.1))) i := by
      have hb_split : b = w₁ • b + w₂ • b := by rw [← add_smul, hw, one_smul]
      conv_lhs => rw [hb_split]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec_sub]; ring
    rw [haff]
    set u₁ := (S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p₁.1))) i
    set u₂ := (S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p₂.1))) i
    rw [← sub_nonneg]
    have hsq : w₁ * u₁ ^ 2 + w₂ * u₂ ^ 2 - (w₁ * u₁ + w₂ * u₂) ^ 2 = w₁ * w₂ * (u₁ - u₂) ^ 2 := by
      linear_combination -(u₁ ^ 2 * w₁ + u₂ ^ 2 * w₂) * hw
    rw [hsq]; exact mul_nonneg (mul_nonneg hw₁ hw₂) (sq_nonneg _)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linarith

/-- For a linear forward operator $F(\xi) = \mathsf{A}\xi$, hyperparameters $r \ge 1$ and
$r\beta - 3/2 > 0$, and positive scales $\vartheta_j > 0$, the Gibbs energy functional is strictly
convex on $\mathbb{R}^N \times (0, \infty)^N$. -/
theorem strictConvexOn_gibbsEnergy_linear
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (A : Matrix m n ℝ) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ : N → ℝ} (hr : 1 ≤ r) (hη : 0 < r * β - 3 / 2) (hϑ : ∀ j, 0 < ϑ j) :
    StrictConvexOn ℝ (Set.univ ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j})
      (fun p : (N → ℝ) × (N → ℝ) ↦ gibbsEnergy S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ p.1 p.2) := by
  have hdata := convexOn_linearDataFidelity S_inv_sqrt b A L
  have hprior : StrictConvexOn ℝ (Set.univ ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j})
      (fun p : (N → ℝ) × (N → ℝ) ↦
        ∑ j, ((1 / 2) * ((p.1 j) ^ 2 / p.2 j) + hyperpriorPenalty r β (ϑ j) (p.2 j))) := by
    refine ⟨hdata.1, ?_⟩
    rintro ⟨ζ₁, θ₁⟩ ⟨_, hθ₁⟩ ⟨ζ₂, θ₂⟩ ⟨_, hθ₂⟩ hp_ne a b ha hb hab
    have hex : ∃ j₀ : N, (ζ₁ j₀, θ₁ j₀) ≠ (ζ₂ j₀, θ₂ j₀) := by
      by_contra! hall; apply hp_ne
      ext j <;> [exact (Prod.mk.inj (hall j)).1; exact (Prod.mk.inj (hall j)).2]
    obtain ⟨j₀, hj₀⟩ := hex
    dsimp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hle : ∀ j ∈ (Finset.univ : Finset N),
        (1 / 2) * ((a * ζ₁ j + b * ζ₂ j) ^ 2 / (a * θ₁ j + b * θ₂ j)) +
            hyperpriorPenalty r β (ϑ j) (a * θ₁ j + b * θ₂ j) ≤
          a * ((1 / 2) * ((ζ₁ j) ^ 2 / θ₁ j) + hyperpriorPenalty r β (ϑ j) (θ₁ j)) +
            b * ((1 / 2) * ((ζ₂ j) ^ 2 / θ₂ j) + hyperpriorPenalty r β (ϑ j) (θ₂ j)) :=
      fun j _ ↦ (strictConvexOn_priorCoord hr hη (hϑ j)).convexOn.2
        (show ((ζ₁ j, θ₁ j) : ℝ × ℝ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) from ⟨trivial, hθ₁ j⟩)
        (show ((ζ₂ j, θ₂ j) : ℝ × ℝ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) from ⟨trivial, hθ₂ j⟩)
        ha.le hb.le hab
    have hlt := (strictConvexOn_priorCoord hr hη (hϑ j₀)).2
      (show ((ζ₁ j₀, θ₁ j₀) : ℝ × ℝ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) from ⟨trivial, hθ₁ j₀⟩)
      (show ((ζ₂ j₀, θ₂ j₀) : ℝ × ℝ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) from ⟨trivial, hθ₂ j₀⟩)
      hj₀ ha hb hab
    calc
      ∑ j, ((1 / 2) * ((a * ζ₁ j + b * ζ₂ j) ^ 2 / (a * θ₁ j + b * θ₂ j)) +
          hyperpriorPenalty r β (ϑ j) (a * θ₁ j + b * θ₂ j)) <
        ∑ j, (a * ((1 / 2) * ((ζ₁ j) ^ 2 / θ₁ j) + hyperpriorPenalty r β (ϑ j) (θ₁ j)) +
          b * ((1 / 2) * ((ζ₂ j) ^ 2 / θ₂ j) + hyperpriorPenalty r β (ϑ j) (θ₂ j))) :=
        Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, hlt⟩
      _ = a * ∑ j, ((1 / 2) * ((ζ₁ j) ^ 2 / θ₁ j) + hyperpriorPenalty r β (ϑ j) (θ₁ j)) +
          b * ∑ j, ((1 / 2) * ((ζ₂ j) ^ 2 / θ₂ j) + hyperpriorPenalty r β (ϑ j) (θ₂ j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (hdata.add_strictConvexOn hprior).congr fun p _ ↦ ?_
  simp only [Pi.add_apply, gibbsEnergy_def, hyperpriorPenalty_def,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]; ring

/-- Strict convexity of the linear-forward Gibbs energy restricted to the constrained MAP domain
$\mathrm{range}(\mathsf{L}) \times (0, \infty)^N$ when $r \ge 1$ and $r\beta - 3/2 > 0$. -/
theorem strictConvexOn_gibbsEnergy_linear_range
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (A : Matrix m n ℝ) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ : N → ℝ} (hr : 1 ≤ r) (hη : 0 < r * β - 3 / 2) (hϑ : ∀ j, 0 < ϑ j) :
    StrictConvexOn ℝ (Set.range L.mulVec ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j})
      (fun p : (N → ℝ) × (N → ℝ) ↦ gibbsEnergy S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ p.1 p.2) :=
  (strictConvexOn_gibbsEnergy_linear S_inv_sqrt b A L hr hη hϑ).subset
    (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl) (convex_gibbsRangeDomain L)

/-- Uniqueness of the Gibbs MAP estimator for a linear forward model when $r \ge 1$,
$r\beta - 3/2 > 0$, and $\vartheta_j > 0$. -/
theorem unique_isGibbsMAPEstimate_linear
    {S_inv_sqrt : Matrix m m ℝ} {b : m → ℝ} {A : Matrix m n ℝ} {L : Matrix N n ℝ}
    {r β : ℝ} {ϑ ζ₁ θ₁ ζ₂ θ₂ : N → ℝ}
    (hr : 1 ≤ r) (hη : 0 < r * β - 3 / 2) (hϑ : ∀ j, 0 < ϑ j)
    (h₁ : IsGibbsMAPEstimate S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ ζ₁ θ₁)
    (h₂ : IsGibbsMAPEstimate S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ ζ₂ θ₂) :
    ζ₁ = ζ₂ ∧ θ₁ = θ₂ := by
  by_contra hne
  have hp_ne : (ζ₁, θ₁) ≠ (ζ₂, θ₂) := fun hp ↦ hne (Prod.mk.inj hp)
  have hsc := strictConvexOn_gibbsEnergy_linear_range S_inv_sqrt b A L hr hη hϑ
  have hp₁ : (ζ₁, θ₁) ∈ Set.range L.mulVec ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j} := ⟨h₁.1, h₁.2.1⟩
  have hp₂ : (ζ₂, θ₂) ∈ Set.range L.mulVec ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j} := ⟨h₂.1, h₂.2.1⟩
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_add : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  let mid : (N → ℝ) × (N → ℝ) := (1 / 2 : ℝ) • (ζ₁, θ₁) + (1 / 2 : ℝ) • (ζ₂, θ₂)
  have hmid := hsc.1 hp₁ hp₂ hhalf.le hhalf.le hhalf_add
  have hlt := hsc.2 hp₁ hp₂ hp_ne hhalf hhalf hhalf_add
  dsimp only [smul_eq_mul] at hlt
  linarith [h₁.2.2 mid.1 hmid.1 mid.2 hmid.2, h₂.2.2 mid.1 hmid.1 mid.2 hmid.2]

private lemma rpow_sub_eta_log_lower_bound {r η u : ℝ} (hr : 0 < r) (hη : 0 < η) (hu : 0 < u) :
    (η / r) * (1 + Real.log (r / η)) ≤ u ^ r - η * Real.log u := by
  have hur : 0 < u ^ r := Real.rpow_pos_of_pos hu r
  have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos hr hη) hur)
  rw [Real.log_mul (div_pos hr hη).ne' hur.ne', Real.log_rpow hu] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hη hr).le
  have h1 : (η / r) * (r * Real.log u) = η * Real.log u := by field_simp
  have h2 : (η / r) * ((r / η) * u ^ r - 1) = u ^ r - η / r := by field_simp
  linarith

private lemma rpow_sub_eta_log_sublevel_bounds {r η C u : ℝ}
    (hr : 1 ≤ r) (hη : 0 < η) (hu : 0 < u) (hC : u ^ r - η * Real.log u ≤ C) :
    Real.exp (-C / η) ≤ u ∧ u ≤ max 1 (2 * (C + η * (Real.log (2 * η) - 1))) := by
  refine ⟨?_, ?_⟩
  · have hur : 0 ≤ u ^ r := Real.rpow_nonneg hu.le r
    have hlog : -C / η ≤ Real.log u := by rw [div_le_iff₀ hη]; linarith
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hu)
  · rcases le_or_gt u 1 with hu1 | hu1
    · exact le_max_of_le_left hu1
    · apply le_max_of_le_right
      have hur : u ≤ u ^ r := by simpa using Real.rpow_le_rpow_of_exponent_le hu1.le hr
      have h2η : 0 < 2 * η := by linarith
      have hlog := Real.log_le_sub_one_of_pos (div_pos hu h2η)
      rw [Real.log_div hu.ne' h2η.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hη.le
      have hsimp : η * (u / (2 * η) - 1) = u / 2 - η := by field_simp
      linarith

private lemma continuousAt_sum {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_gibbsEnergy_of_pos
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (A : Matrix m n ℝ) (L : Matrix N n ℝ)
    (r β : ℝ) {ϑ : N → ℝ} (hϑ : ∀ j, 0 < ϑ j) {K : Set ((N → ℝ) × (N → ℝ))}
    (hK_pos : ∀ p ∈ K, ∀ j, 0 < p.2 j) :
    ContinuousOn (fun p : (N → ℝ) × (N → ℝ) ↦
      gibbsEnergy S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ p.1 p.2) K := by
  intro p hp
  have hp_pos : ∀ j, 0 < p.2 j := hK_pos p hp
  refine ContinuousAt.continuousWithinAt ?_
  have hfun :
      (fun q : (N → ℝ) × (N → ℝ) ↦ gibbsEnergy S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ q.1 q.2) =
        fun q ↦ (1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ q.1))) i) ^ 2 +
          (1 / 2) * ∑ j, (q.1 j) ^ 2 / q.2 j + ∑ j, (q.2 j / ϑ j) ^ r -
          (r * β - 3 / 2) * ∑ j, Real.log (q.2 j / ϑ j) := rfl
  rw [hfun]
  refine ContinuousAt.sub (ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_) ?_
  · fun_prop
  · refine continuousAt_const.mul (continuousAt_sum fun j _ ↦ ?_)
    exact (((continuous_apply j).comp continuous_fst).pow 2).continuousAt.div
      ((continuous_apply j).comp continuous_snd).continuousAt (hp_pos j).ne'
  · refine continuousAt_sum fun j _ ↦ ?_
    have hdiv : ContinuousAt (fun q : (N → ℝ) × (N → ℝ) ↦ q.2 j / ϑ j) p := by fun_prop
    exact hdiv.rpow_const (Or.inl (div_pos (hp_pos j) (hϑ j)).ne')
  · refine continuousAt_const.mul (continuousAt_sum fun j _ ↦ ?_)
    have hdiv : ContinuousAt (fun q : (N → ℝ) × (N → ℝ) ↦ q.2 j / ϑ j) p := by fun_prop
    exact hdiv.log (div_pos (hp_pos j) (hϑ j)).ne'

/-- Existence and uniqueness of a global Gibbs MAP estimator on
$\mathrm{range}(\mathsf{L}) \times (0, \infty)^N$ for a linear forward model
$F(\xi) = \mathsf{A}\xi$ whenever $r \ge 1$, $r\beta - 3/2 > 0$, and $\vartheta_j > 0$. -/
theorem existsUnique_isGibbsMAPEstimate_linear
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (A : Matrix m n ℝ) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ : N → ℝ} (hr : 1 ≤ r) (hη : 0 < r * β - 3 / 2) (hϑ : ∀ j, 0 < ϑ j) :
    ∃! p : (N → ℝ) × (N → ℝ),
      IsGibbsMAPEstimate S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ p.1 p.2 := by
  obtain ⟨G, hG_eq⟩ : ∃ G : (N → ℝ) × (N → ℝ) → ℝ,
      G = fun p ↦ gibbsEnergy S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ p.1 p.2 := ⟨_, rfl⟩
  have hG_apply : ∀ p, G p = gibbsEnergy S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ p.1 p.2 :=
    congrFun hG_eq
  let η : ℝ := r * β - 3 / 2
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let m₀ : ℝ := (η / r) * (1 + Real.log (r / η))
  let p₀ : (N → ℝ) × (N → ℝ) := (0, ϑ)
  let G₀ : ℝ := G p₀
  let C_u : ℝ := G₀ - (Fintype.card N : ℝ) * m₀ + m₀
  let δ_u : ℝ := Real.exp (-C_u / η)
  let M_u : ℝ := max 1 (2 * (C_u + η * (Real.log (2 * η) - 1)))
  let C_ζ : ℝ := max 0 (G₀ - (Fintype.card N : ℝ) * m₀)
  let R : N → ℝ := fun j ↦ Real.sqrt (2 * C_ζ * (ϑ j * M_u))
  let K_box : Set ((N → ℝ) × (N → ℝ)) :=
    (Set.pi Set.univ fun j ↦ Set.Icc (-R j) (R j)) ×ˢ
      (Set.pi Set.univ fun j ↦ Set.Icc (ϑ j * δ_u) (ϑ j * M_u))
  let K : Set ((N → ℝ) × (N → ℝ)) := K_box ∩ (Set.range L.mulVec ×ˢ Set.univ)
  have hsublevel : ∀ p : (N → ℝ) × (N → ℝ),
      p.1 ∈ Set.range L.mulVec → (∀ j, 0 < p.2 j) → G p ≤ G₀ → p ∈ K := by
    intro p hp_range hp_pos hp_le
    have hdata_nn : 0 ≤ (1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p.1))) i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsq_nn : 0 ≤ (1 / 2) * ∑ k, (p.1 k) ^ 2 / p.2 k :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (hp_pos k).le)
    have hterm_lb : ∀ k : N, m₀ ≤ (p.2 k / ϑ k) ^ r - η * Real.log (p.2 k / ϑ k) :=
      fun k ↦ rpow_sub_eta_log_lower_bound hr_pos hη (div_pos (hp_pos k) (hϑ k))
    have hsum_lb : (Fintype.card N : ℝ) * m₀ ≤
        ∑ k, ((p.2 k / ϑ k) ^ r - η * Real.log (p.2 k / ϑ k)) := by
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_lb k
    have hG_split : G p = (1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - A *ᵥ (L.pinv *ᵥ p.1))) i) ^ 2 +
        (1 / 2) * ∑ k, (p.1 k) ^ 2 / p.2 k +
        ∑ k, ((p.2 k / ϑ k) ^ r - η * Real.log (p.2 k / ϑ k)) := by
      rw [hG_apply, gibbsEnergy_def]; simp only [η, Finset.sum_sub_distrib, Finset.mul_sum]; ring
    have hu_bounds : ∀ j : N, δ_u ≤ p.2 j / ϑ j ∧ p.2 j / ϑ j ≤ M_u := fun j ↦ by
      have hdiff_le := Finset.single_le_sum (f := fun k ↦
        (p.2 k / ϑ k) ^ r - η * Real.log (p.2 k / ϑ k) - m₀)
        (fun k _ ↦ sub_nonneg.mpr (hterm_lb k)) (Finset.mem_univ j)
      have hsum_diff : ∑ k, ((p.2 k / ϑ k) ^ r - η * Real.log (p.2 k / ϑ k) - m₀) =
          (∑ k, ((p.2 k / ϑ k) ^ r - η * Real.log (p.2 k / ϑ k))) - (Fintype.card N : ℝ) * m₀ := by
        simp [Finset.sum_sub_distrib]
      exact rpow_sub_eta_log_sublevel_bounds hr hη (div_pos (hp_pos j) (hϑ j)) (by linarith)
    refine ⟨⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩, hp_range, trivial⟩
    · have hsq_sum_le : (1 / 2) * ∑ k, (p.1 k) ^ 2 / p.2 k ≤ C_ζ := le_max_of_le_right (by linarith)
      have hsingle_le : (p.1 j) ^ 2 / p.2 j ≤ ∑ k, (p.1 k) ^ 2 / p.2 k :=
        Finset.single_le_sum (fun k _ ↦ div_nonneg (sq_nonneg _) (hp_pos k).le) (Finset.mem_univ j)
      have hθ_upper : p.2 j ≤ ϑ j * M_u := by
        have := (div_le_iff₀ (hϑ j)).mp (hu_bounds j).2; linarith
      have hCζ_nn : 0 ≤ C_ζ := le_max_left 0 _
      have h1 : (p.1 j) ^ 2 ≤ 2 * C_ζ * p.2 j := by
        have := (div_le_iff₀ (hp_pos j)).mp (by linarith : (p.1 j) ^ 2 / p.2 j ≤ 2 * C_ζ); linarith
      exact abs_le.mp <| Real.abs_le_sqrt <| h1.trans <|
        mul_le_mul_of_nonneg_left hθ_upper (by positivity)
    · exact ⟨by have := (le_div_iff₀ (hϑ j)).mp (hu_bounds j).1; linarith,
        by have := (div_le_iff₀ (hϑ j)).mp (hu_bounds j).2; linarith⟩
  have hp₀_mem : p₀ ∈ K := hsublevel p₀ ⟨0, Matrix.mulVec_zero L⟩ hϑ le_rfl
  have hK_compact : IsCompact K := by
    have hbox : IsCompact K_box :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hrange_eq : Set.range L.mulVec = (LinearMap.range L.mulVecLin : Set (N → ℝ)) := by
      ext; simp
    refine hbox.inter_right ?_
    rw [hrange_eq]
    exact (LinearMap.range L.mulVecLin).isClosed_of_finiteDimensional.prod isClosed_univ
  have hK_pos : ∀ p ∈ K, ∀ j, 0 < p.2 j := fun p hp j ↦
    lt_of_lt_of_le (mul_pos (hϑ j) (Real.exp_pos _)) (hp.1.2 j trivial).1
  have hG_cont : ContinuousOn G K :=
    hG_eq ▸ continuousOn_gibbsEnergy_of_pos S_inv_sqrt b A L r β hϑ hK_pos
  obtain ⟨p_star, hp_star_K, hp_star_min⟩ := hK_compact.exists_isMinOn ⟨p₀, hp₀_mem⟩ hG_cont
  rw [isMinOn_iff] at hp_star_min
  have hp_star_map :
      IsGibbsMAPEstimate S_inv_sqrt b (fun ξ ↦ A *ᵥ ξ) L r β ϑ p_star.1 p_star.2 := by
    refine ⟨hp_star_K.2.1, hK_pos p_star hp_star_K, fun ζ hζ θ hθ ↦ ?_⟩
    rw [← hG_apply p_star, ← hG_apply (ζ, θ)]
    by_cases hle : G (ζ, θ) ≤ G₀
    · exact hp_star_min (ζ, θ) (hsublevel (ζ, θ) hζ hθ hle)
    · exact (hp_star_min p₀ hp₀_mem).trans (le_of_not_ge hle)
  refine ⟨p_star, hp_star_map, fun q hq ↦ ?_⟩
  have heq := unique_isGibbsMAPEstimate_linear hr hη hϑ hq hp_star_map
  exact Prod.ext heq.1 heq.2

end LinearForwardConvexity

/-! #### Non-global convexity when $0 < r < 1$ -/

private lemma continuousOn_hyperpriorPenalty_of_pos {r β s : ℝ} (hs : 0 < s) {D : Set ℝ}
    (hD : ∀ x ∈ D, 0 < x) : ContinuousOn (hyperpriorPenalty r β s) D := fun x hx ↦ by
  refine ContinuousAt.continuousWithinAt ?_
  rw [funext (hyperpriorPenalty_def r β s)]
  have hdiv : ContinuousAt (fun y : ℝ ↦ y / s) x := continuousAt_id.div_const s
  have hpos := div_pos (hD x hx) hs
  exact (hdiv.rpow_const (Or.inl hpos.ne')).sub (continuousAt_const.mul (hdiv.log hpos.ne'))

private lemma deriv2_hyperpriorPenalty_eq {r β s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    deriv^[2] (hyperpriorPenalty r β s) x =
      ((r * β - 3 / 2) - r * (1 - r) * (x / s) ^ r) / x ^ 2 := by
  let g₁ : ℝ → ℝ := fun y ↦ (1 / s) * (r * (y / s) ^ (r - 1) - (r * β - 3 / 2) * (y / s)⁻¹)
  have hderiv1 : ∀ y : ℝ, 0 < y → HasDerivAt (hyperpriorPenalty r β s) (g₁ y) y := fun y hy ↦ by
    have hdiv_pos : 0 < y / s := div_pos hy hs
    have hdiv : HasDerivAt (fun z : ℝ ↦ z / s) (1 / s) y := (hasDerivAt_id y).div_const s
    have hsub := (HasDerivAt.rpow_const (p := r) hdiv (Or.inl hdiv_pos.ne')).sub
      ((hdiv.log hdiv_pos.ne').const_mul (r * β - 3 / 2))
    rw [funext (hyperpriorPenalty_def r β s)]
    exact hsub.congr_deriv (by simp only [g₁, div_eq_mul_inv]; ring)
  have heq1 : deriv (hyperpriorPenalty r β s) =ᶠ[nhds x] g₁ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (hderiv1 y hy).deriv
  have hdiv_pos : 0 < x / s := div_pos hx hs
  have hdiv : HasDerivAt (fun z : ℝ ↦ z / s) (1 / s) x := (hasDerivAt_id x).div_const s
  have hrpow2 := HasDerivAt.rpow_const (p := r - 1) hdiv (Or.inl hdiv_pos.ne')
  have hg₁_deriv := ((hrpow2.const_mul r).sub
    ((hdiv.inv hdiv_pos.ne').const_mul (r * β - 3 / 2))).const_mul (1 / s)
  have hderiv2 := (hg₁_deriv.congr_of_eventuallyEq heq1).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hderiv2]
  have hrpow_mul : (x / s) ^ (r - 1 - 1) * (x / s) ^ 2 = (x / s) ^ r := by
    rw [← Real.rpow_natCast (x / s) 2, ← Real.rpow_add hdiv_pos]; congr 1; ring
  have := hs.ne'; have hx_ne := hx.ne'; have hdiv_ne := hdiv_pos.ne'
  rw [eq_div_iff (pow_ne_zero 2 hx_ne)]
  calc
    1 / s * (r * (1 / s * (r - 1) * (x / s) ^ (r - 1 - 1)) -
        (r * β - 3 / 2) * (-(1 / s) / (x / s) ^ 2)) * x ^ 2 =
      r * (r - 1) * ((x / s) ^ (r - 1 - 1) * (x / s) ^ 2) +
        (r * β - 3 / 2) * ((x / s) ^ 2 / (x / s) ^ 2) := by field_simp; ring
    _ = (r * β - 3 / 2) - r * (1 - r) * (x / s) ^ r := by
      rw [hrpow_mul, div_self (pow_ne_zero 2 hdiv_ne)]; ring

private lemma div_inflection_rpow_eq {r β s : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hη : 0 < r * β - 3 / 2) (hs : 0 < s) :
    (hyperpriorInflectionPoint r β s / s) ^ r = (r * β - 3 / 2) / (r * (1 - r)) := by
  rw [hyperpriorInflectionPoint_def, mul_div_cancel_left₀ _ hs.ne']
  have hbase : 0 < (r * β - 3 / 2) / (r * (1 - r)) := div_pos hη (mul_pos hr₀ (sub_pos.mpr hr₁))
  rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hr₀.ne', Real.rpow_one]

/-- When $0 < r < 1$, $r\beta - 3/2 > 0$, and $\vartheta > 0$, the generalized gamma hyperprior
penalty $g(\theta) = (\theta / \vartheta)^r - (r\beta - 3/2)\log(\theta / \vartheta)$ is convex on
$(0, \theta_{\mathrm{infl}}]$. -/
theorem convexOn_hyperpriorPenalty_Ioc {r β s : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hη : 0 < r * β - 3 / 2) (hs : 0 < s) :
    ConvexOn ℝ (Set.Ioc 0 (hyperpriorInflectionPoint r β s)) (hyperpriorPenalty r β s) := by
  refine (strictConvexOn_of_deriv2_pos (convex_Ioc 0 _)
    (continuousOn_hyperpriorPenalty_of_pos hs fun _ hx ↦ hx.1) ?_).convexOn
  intro x hx
  rw [interior_Ioc] at hx; rw [deriv2_hyperpriorPenalty_eq hs hx.1]
  have hden : 0 < r * (1 - r) := mul_pos hr₀ (sub_pos.mpr hr₁)
  have hrpow_lt : (x / s) ^ r < (r * β - 3 / 2) / (r * (1 - r)) := by
    rw [← div_inflection_rpow_eq hr₀ hr₁ hη hs]
    exact Real.rpow_lt_rpow (div_pos hx.1 hs).le (div_lt_div_of_pos_right hx.2 hs) hr₀
  have := (lt_div_iff₀ hden).mp hrpow_lt
  exact div_pos (by linarith) (sq_pos_of_pos hx.1)

/-- When $0 < r < 1$, $r\beta - 3/2 > 0$, and $\vartheta > 0$, the generalized gamma hyperprior
penalty $g(\theta) = (\theta / \vartheta)^r - (r\beta - 3/2)\log(\theta / \vartheta)$ is strictly
concave on $[\theta_{\mathrm{infl}}, \infty)$. -/
theorem strictConcaveOn_hyperpriorPenalty_Ici {r β s : ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hη : 0 < r * β - 3 / 2) (hs : 0 < s) :
    StrictConcaveOn ℝ (Set.Ici (hyperpriorInflectionPoint r β s)) (hyperpriorPenalty r β s) := by
  have hinfl_pos := hyperpriorInflectionPoint_pos hr₀ hr₁ hη hs
  refine strictConcaveOn_of_deriv2_neg (convex_Ici _)
    (continuousOn_hyperpriorPenalty_of_pos hs fun _ hx ↦ lt_of_lt_of_le hinfl_pos hx) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := hinfl_pos.trans hx
  rw [deriv2_hyperpriorPenalty_eq hs hx_pos]
  have hden : 0 < r * (1 - r) := mul_pos hr₀ (sub_pos.mpr hr₁)
  have hrpow_gt : (r * β - 3 / 2) / (r * (1 - r)) < (x / s) ^ r := by
    rw [← div_inflection_rpow_eq hr₀ hr₁ hη hs]
    exact Real.rpow_lt_rpow (div_pos hinfl_pos hs).le (div_lt_div_of_pos_right hx hs) hr₀
  have := (div_lt_iff₀ hden).mp hrpow_gt
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hx_pos)

/-- When $N$ is nonempty, $0 < r < 1$, $r\beta - 3/2 > 0$, and $\vartheta_j > 0$, the Gibbs energy
functional is **not** globally convex on $\mathrm{range}(\mathsf{L}) \times (0, \infty)^N$. -/
theorem not_convexOn_gibbsEnergy_of_lt_one
    {m n N : Type*} [Fintype m] [Fintype n] [Fintype N] [Nonempty N]
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ : N → ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hη : 0 < r * β - 3 / 2) (hϑ : ∀ j, 0 < ϑ j) :
    ¬ ConvexOn ℝ (Set.range L.mulVec ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j})
      (fun p : (N → ℝ) × (N → ℝ) ↦ gibbsEnergy S_inv_sqrt b F L r β ϑ p.1 p.2) := by
  classical
  intro hconv
  obtain ⟨j₀⟩ := ‹Nonempty N›
  let t₁ : ℝ := hyperpriorInflectionPoint r β (ϑ j₀)
  let t₂ : ℝ := 2 * t₁
  have ht₁_pos : 0 < t₁ := hyperpriorInflectionPoint_pos hr₀ hr₁ hη (hϑ j₀)
  let θ₁ : N → ℝ := Function.update ϑ j₀ t₁
  let θ₂ : N → ℝ := Function.update ϑ j₀ t₂
  have h0_range : (0 : N → ℝ) ∈ Set.range L.mulVec := ⟨0, Matrix.mulVec_zero L⟩
  have hθ₁_pos : ∀ j, 0 < θ₁ j := fun j ↦ by
    rcases eq_or_ne j j₀ with rfl | hj <;> [simp [θ₁, ht₁_pos]; simp [θ₁, hj, hϑ j]]
  have hθ₂_pos : ∀ j, 0 < θ₂ j := fun j ↦ by
    rcases eq_or_ne j j₀ with rfl | hj <;> [simp [θ₂, t₂, ht₁_pos]; simp [θ₂, hj, hϑ j]]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_add : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hineq := hconv.2
    (show ((0 : N → ℝ), θ₁) ∈ _ from ⟨h0_range, hθ₁_pos⟩)
    (show ((0 : N → ℝ), θ₂) ∈ _ from ⟨h0_range, hθ₂_pos⟩) hhalf.le hhalf.le hhalf_add
  dsimp only [Prod.smul_mk, Prod.mk_add_mk] at hineq
  have hzero_smul : (1 / 2 : ℝ) • (0 : N → ℝ) + (1 / 2 : ℝ) • (0 : N → ℝ) = 0 := by simp
  rw [hzero_smul] at hineq
  have hG0 : ∀ θ : N → ℝ, gibbsEnergy S_inv_sqrt b F L r β ϑ 0 θ =
      (1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ 0))) i) ^ 2 +
        ∑ j, hyperpriorPenalty r β (ϑ j) (θ j) := fun θ ↦ by
    simp only [gibbsEnergy_def, hyperpriorPenalty_def, Pi.zero_apply, zero_pow two_ne_zero,
      zero_div, Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [hG0, hG0, hG0] at hineq
  let θ_mid : N → ℝ := (1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂
  have hmid_eq : θ_mid = Function.update ϑ j₀ ((1 / 2 : ℝ) * t₁ + (1 / 2 : ℝ) * t₂) := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [θ_mid, θ₁, θ₂]
    · simp only [θ_mid, θ₁, θ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hj]
      ring
  have hsum_split : ∀ t : ℝ, (∑ j, hyperpriorPenalty r β (ϑ j) (Function.update ϑ j₀ t j)) =
      hyperpriorPenalty r β (ϑ j₀) t +
        ∑ j ∈ Finset.univ.erase j₀, hyperpriorPenalty r β (ϑ j) (ϑ j) := fun t ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  change (1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ 0))) i) ^ 2 +
        ∑ j, hyperpriorPenalty r β (ϑ j) (θ_mid j) ≤
      (1 / 2) * ((1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ 0))) i) ^ 2 +
          ∑ j, hyperpriorPenalty r β (ϑ j) (θ₁ j)) +
        (1 / 2) * ((1 / 2) * ∑ i, ((S_inv_sqrt *ᵥ (b - F (L.pinv *ᵥ 0))) i) ^ 2 +
          ∑ j, hyperpriorPenalty r β (ϑ j) (θ₂ j)) at hineq
  rw [hmid_eq, hsum_split, hsum_split t₁, hsum_split t₂] at hineq
  have hconc := (strictConcaveOn_hyperpriorPenalty_Ici hr₀ hr₁ hη (hϑ j₀)).2
    (show t₁ ∈ Set.Ici t₁ from le_rfl) (show t₂ ∈ Set.Ici t₁ by change t₁ ≤ 2 * t₁; linarith)
    (by linarith) hhalf hhalf hhalf_add
  dsimp only [smul_eq_mul] at hconc; linarith

/-- When $N$ is nonempty, $0 < r < 1$, $r\beta - 3/2 > 0$, and $\vartheta_j > 0$, the Gibbs energy
functional is not convex on the unconstrained space $\mathbb{R}^N \times (0, \infty)^N$. -/
theorem not_convexOn_gibbsEnergy_univ_of_lt_one
    {m n N : Type*} [Fintype m] [Fintype n] [Fintype N] [Nonempty N]
    (S_inv_sqrt : Matrix m m ℝ) (b : m → ℝ) (F : (n → ℝ) → (m → ℝ)) (L : Matrix N n ℝ)
    {r β : ℝ} {ϑ : N → ℝ}
    (hr₀ : 0 < r) (hr₁ : r < 1) (hη : 0 < r * β - 3 / 2) (hϑ : ∀ j, 0 < ϑ j) :
    ¬ ConvexOn ℝ (Set.univ ×ˢ {θ : N → ℝ | ∀ j, 0 < θ j})
      (fun p : (N → ℝ) × (N → ℝ) ↦ gibbsEnergy S_inv_sqrt b F L r β ϑ p.1 p.2) := fun hconv ↦
  not_convexOn_gibbsEnergy_of_lt_one S_inv_sqrt b F L hr₀ hr₁ hη hϑ
    (hconv.subset (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl) (convex_gibbsRangeDomain L))

end ConvexityAndExistence

end Papers.arxiv_2405_03343
