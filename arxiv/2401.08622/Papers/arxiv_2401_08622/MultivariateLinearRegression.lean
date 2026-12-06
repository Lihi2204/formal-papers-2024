module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v1),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08622.GaussMarkov
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.LinearModel.PartitionedOLS
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Statistics.LinearModel.GaussianProjection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Simple Multivariate Linear Model, `[FM79]` Dataset, and Normal Gauss--Markov Sampling Theory

Formalization of `statmod.tex`, lines 439--643 (Subsection "Simple
multivariate linear model"):
1. Population SMLM parameter identification from
   $\mathbb{E}[Y \mid X] = \theta_0 + \theta^{\top} X$
   and affine best-linear-predictor (MSE) optimality.
2. Sample SMLM design matrix $X = (\mathbf{1}, x_1, \dots, x_d)$, normal equations, global OLS
   minimizer uniqueness via `PaperLib.Statistics.LinearModel.MultipleOLS`, and unbiasedness.
3. Exact rational computations for the $n = 12, d = 2$ `[FM79]` dataset, covariance matrix of
   $\hat{\theta}$, and negative covariance $\mathrm{Cov}(\hat{\theta}_1, \hat{\theta}_2) < 0$.
4. Gauss--Markov BLUE optimality (matrix and scalar linear-functional forms), unbiasedness of
   $S^2 = \mathrm{SSE} / (n - d - 1)$, and normal-error sampling laws
   ($\hat{\Theta} \sim \mathcal{N}(\theta, \sigma^2 (X^{\top} X)^{-1})$,
   $(n - d - 1) S^2 / \sigma^2 \sim \chi^2(n - d - 1)$, and independence of $\hat{\Theta}$ and
   $S^2$).

Includes counterexamples and errata for source discrepancies:
- `[FM79]` Gram matrix `(1, 1)` entry typo: `296` vs printed `395`; verifies that the printed
  inverse `(X^T X)^{-1}`, `\hat{\theta}`, and `s^2 = 2.829` match the true `296` matrix rather
  than the `395` typo.
- `[FM79]` copy-paste parameter display `(10.73, 0.8726)^T` from the univariate exam example and
  omitted `\sigma^2` scale factor in `Cov(\hat{\theta}_1, \hat{\theta}_2)`.
- Residual variance denominator typo `SSE / (n - 2)` instead of `SSE / (n - d - 1)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2401_08622

/-! ### 1. Population Simple Multivariate Linear Model -/

section PopulationSMLM

variable {Ω κ : Type*} [m₀ : MeasurableSpace Ω]

/-- Population mean vector $\mathbb{E}[X] = (\mathbb{E}[X_j])_{j \in \kappa}$. -/
noncomputable def popMeanVec (X : Ω → κ → ℝ) (P : Measure Ω) : κ → ℝ :=
  fun j ↦ ∫ ω, X ω j ∂P

/-- Definitional unfolding of `popMeanVec`. -/
theorem popMeanVec_def :
    (popMeanVec : (Ω → κ → ℝ) → Measure Ω → κ → ℝ) = fun X P j ↦ ∫ ω, X ω j ∂P := by rfl

/-- Coordinatewise evaluation of `popMeanVec`. -/
@[simp, grind =]
theorem popMeanVec_apply (X : Ω → κ → ℝ) (P : Measure Ω) (j : κ) :
    popMeanVec X P j = ∫ ω, X ω j ∂P := by rfl

/-- Population covariance matrix $\Sigma_X = (\mathrm{Cov}(X_j, X_k))_{j, k \in \kappa}$. -/
noncomputable def popCovMatrix (X : Ω → κ → ℝ) (P : Measure Ω) : Matrix κ κ ℝ :=
  Matrix.of fun j k ↦ cov[fun ω ↦ X ω j, fun ω ↦ X ω k; P]

/-- Definitional unfolding of `popCovMatrix`. -/
theorem popCovMatrix_def :
    (popCovMatrix : (Ω → κ → ℝ) → Measure Ω → Matrix κ κ ℝ) =
      fun X P ↦ Matrix.of fun j k ↦ cov[fun ω ↦ X ω j, fun ω ↦ X ω k; P] := by rfl

/-- Entrywise evaluation of `popCovMatrix`. -/
@[simp, grind =]
theorem popCovMatrix_apply (X : Ω → κ → ℝ) (P : Measure Ω) (j k : κ) :
    popCovMatrix X P j k = cov[fun ω ↦ X ω j, fun ω ↦ X ω k; P] := by rfl

/-- Population cross-covariance vector
$\mathrm{Cov}(X, Y) = (\mathrm{Cov}(X_j, Y))_{j \in \kappa}$. -/
noncomputable def popCrossCov (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : κ → ℝ :=
  fun j ↦ cov[fun ω ↦ X ω j, Y; P]

/-- Definitional unfolding of `popCrossCov`. -/
theorem popCrossCov_def :
    (popCrossCov : (Ω → κ → ℝ) → (Ω → ℝ) → Measure Ω → κ → ℝ) =
      fun X Y P j ↦ cov[fun ω ↦ X ω j, Y; P] := by rfl

/-- Coordinatewise evaluation of `popCrossCov`. -/
@[simp, grind =]
theorem popCrossCov_apply (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) (j : κ) :
    popCrossCov X Y P j = cov[fun ω ↦ X ω j, Y; P] := by rfl

/-- `popMeanVec X P` coincides with `estimatorMean P X`. -/
theorem popMeanVec_eq_estimatorMean (X : Ω → κ → ℝ) (P : Measure Ω) :
    popMeanVec X P = estimatorMean P X := by rfl

/-- `popCovMatrix X P` coincides with `estimatorCov P X`. -/
theorem popCovMatrix_eq_estimatorCov (X : Ω → κ → ℝ) (P : Measure Ω) :
    popCovMatrix X P = estimatorCov P X := by rfl

/-- The population covariance matrix `popCovMatrix X P` is symmetric. -/
theorem isSymm_popCovMatrix (X : Ω → κ → ℝ) (P : Measure Ω) :
    (popCovMatrix X P).IsSymm :=
  isSymm_estimatorCov P X

/-- Under finite second moments on a probability space, `popCovMatrix X P` is positive
semidefinite. -/
theorem posSemidef_popCovMatrix [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → κ → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) : (popCovMatrix X P).PosSemidef := by
  cases nonempty_fintype κ
  have hXlp : MemLp (fun ω ↦ WithLp.toLp 2 (X ω)) 2 P := MemLp.of_eval_piLp hX
  have hmap : MemLp id 2 (P.map (fun ω ↦ WithLp.toLp 2 (X ω))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      hXlp.aestronglyMeasurable.aemeasurable).mpr hXlp
  rw [popCovMatrix_eq_estimatorCov, estimatorCov_eq_covMatrix_map hX]
  exact TauCeti.posSemidef_covMatrix _ hmap

section PopParams

variable [Fintype κ] [DecidableEq κ]

/-- When `popCovMatrix X P` has invertible determinant and $X$ has $L^2$ coordinates,
`popCovMatrix X P` is positive definite. -/
theorem posDef_popCovMatrix_of_isUnit {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hSigma : IsUnit (popCovMatrix X P).det) :
    (popCovMatrix X P).PosDef :=
  (posSemidef_popCovMatrix hX).posDef_iff_isUnit.mpr
    ((popCovMatrix X P).isUnit_iff_isUnit_det.mpr hSigma)

/-- Population SMLM slope vector $\theta = \Sigma_X^{-1} \mathrm{Cov}(X, Y)$. -/
noncomputable def popSlopes (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : κ → ℝ :=
  (popCovMatrix X P)⁻¹ *ᵥ popCrossCov X Y P

/-- Definitional unfolding of `popSlopes`. -/
theorem popSlopes_def :
    (popSlopes : (Ω → κ → ℝ) → (Ω → ℝ) → Measure Ω → κ → ℝ) =
      fun X Y P ↦ (popCovMatrix X P)⁻¹ *ᵥ popCrossCov X Y P := by rfl

/-- Coordinatewise evaluation of `popSlopes`. -/
@[simp, grind =]
theorem popSlopes_apply (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) (j : κ) :
    popSlopes X Y P j = ((popCovMatrix X P)⁻¹ *ᵥ popCrossCov X Y P) j := by rfl

/-- Population SMLM intercept $\theta_0 = \mathbb{E}[Y] - \theta^{\top} \mathbb{E}[X]$. -/
noncomputable def popInterceptVec (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, Y ω ∂P) - popSlopes X Y P ⬝ᵥ popMeanVec X P

/-- Definitional unfolding of `popInterceptVec`. -/
theorem popInterceptVec_def :
    (popInterceptVec : (Ω → κ → ℝ) → (Ω → ℝ) → Measure Ω → ℝ) =
      fun X Y P ↦ (∫ ω, Y ω ∂P) - popSlopes X Y P ⬝ᵥ popMeanVec X P := by rfl

/-- Pointwise evaluation of `popInterceptVec`. -/
@[simp, grind =]
theorem popInterceptVec_apply (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popInterceptVec X Y P = (∫ ω, Y ω ∂P) - popSlopes X Y P ⬝ᵥ popMeanVec X P := by rfl

/-- Equivalence between column-vector multiplication $\Sigma_X^{-1} \mathrm{Cov}(X, Y)$ and the
row-vector product $\mathrm{Cov}(X, Y) \Sigma_X^{-1}$ by symmetry of $\Sigma_X^{-1}$. -/
theorem popSlopes_eq_vecMul (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω) :
    popSlopes X Y P = popCrossCov X Y P ᵥ* (popCovMatrix X P)⁻¹ := by
  have hsym : ((popCovMatrix X P)⁻¹)ᵀ = (popCovMatrix X P)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_popCovMatrix X P).eq]
  calc
    popSlopes X Y P = (popCovMatrix X P)⁻¹ *ᵥ popCrossCov X Y P := by rw [popSlopes_def]
    _ = ((popCovMatrix X P)⁻¹)ᵀ *ᵥ popCrossCov X Y P := by rw [hsym]
    _ = popCrossCov X Y P ᵥ* (popCovMatrix X P)⁻¹ := Matrix.mulVec_transpose _ _

/-- Centered representation of the population linear predictor:
$\theta_0 + \theta^{\top} X = \mathbb{E}[Y] + \mathrm{Cov}(X, Y)^{\top} \Sigma_X^{-1}
(X - \mathbb{E}[X])$. -/
theorem popMultivariate_centered_predictor (X : Ω → κ → ℝ) (Y : Ω → ℝ) (P : Measure Ω)
    (x : κ → ℝ) :
    popInterceptVec X Y P + popSlopes X Y P ⬝ᵥ x =
      (∫ ω', Y ω' ∂P) +
        popCrossCov X Y P ⬝ᵥ ((popCovMatrix X P)⁻¹ *ᵥ (x - popMeanVec X P)) := by
  have hdot : popSlopes X Y P ⬝ᵥ (x - popMeanVec X P) =
      popCrossCov X Y P ⬝ᵥ ((popCovMatrix X P)⁻¹ *ᵥ (x - popMeanVec X P)) := by
    rw [popSlopes_eq_vecMul, ← Matrix.dotProduct_mulVec]
  rw [popInterceptVec_apply]
  linarith [dotProduct_sub (popSlopes X Y P) x (popMeanVec X P)]

omit [DecidableEq κ] in
private lemma memLp_dotProduct {P : Measure Ω} {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (b : κ → ℝ) :
    MemLp (fun ω ↦ b ⬝ᵥ X ω) 2 P := by
  simpa [dotProduct] using memLp_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul (b j)

/-- Zero expectation of the population multivariate linear residual
$Y - (\theta_0 + \theta^{\top} X)$. -/
theorem popMultivariate_residual_mean_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → κ → ℝ} {Y : Ω → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY : Integrable Y P) :
    ∫ ω, (Y ω - (popInterceptVec X Y P + popSlopes X Y P ⬝ᵥ X ω)) ∂P = 0 := by
  have hXint : ∀ j, Integrable (fun ω ↦ X ω j) P := fun j ↦ (hX j).integrable one_le_two
  have hdot_int : Integrable (fun ω ↦ popSlopes X Y P ⬝ᵥ X ω) P :=
    (memLp_dotProduct hX _).integrable one_le_two
  have haff : Integrable (fun ω ↦ popInterceptVec X Y P + popSlopes X Y P ⬝ᵥ X ω) P :=
    (integrable_const _).add hdot_int
  have hdot_mean : ∫ ω, (popSlopes X Y P ⬝ᵥ X ω) ∂P = popSlopes X Y P ⬝ᵥ popMeanVec X P := by
    simp_rw [dotProduct]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hXint j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [integral_sub hY haff, integral_add (integrable_const _) hdot_int, integral_const,
    probReal_univ, one_smul, hdot_mean, popInterceptVec_apply]
  ring

/-- Zero covariance between every coordinate $X_j$ and the population linear residual
$Y - (\theta_0 + \theta^{\top} X)$ when $\Sigma_X$ has invertible determinant. -/
theorem popMultivariate_residual_cov_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → κ → ℝ} {Y : Ω → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY : MemLp Y 2 P)
    (hSigma : IsUnit (popCovMatrix X P).det) (j : κ) :
    cov[fun ω ↦ X ω j,
      fun ω ↦ Y ω - (popInterceptVec X Y P + popSlopes X Y P ⬝ᵥ X ω); P] = 0 := by
  set θ := popSlopes X Y P
  set θ₀ := popInterceptVec X Y P
  have hdot : MemLp (fun ω ↦ θ ⬝ᵥ X ω) 2 P := memLp_dotProduct hX θ
  have haff : MemLp (fun ω ↦ θ₀ + θ ⬝ᵥ X ω) 2 P := (memLp_const θ₀).add hdot
  rw [covariance_fun_sub_right (hX j) hY haff,
    covariance_const_add_right (hdot.integrable one_le_two)]
  have hcov_dot : cov[fun ω ↦ X ω j, fun ω ↦ θ ⬝ᵥ X ω; P] = popCrossCov X Y P j := by
    have heq : (fun ω ↦ θ ⬝ᵥ X ω) = fun ω ↦ ∑ k : κ, θ k * X ω k :=
      funext fun ω ↦ by simp [dotProduct]
    rw [heq, covariance_fun_sum_right (fun k ↦ (hX k).const_mul (θ k)) (hX j)]
    have hmul : (∑ k : κ, cov[fun ω ↦ X ω j, fun ω ↦ θ k * X ω k; P]) =
        (popCovMatrix X P *ᵥ θ) j := by
      simp only [Matrix.mulVec, dotProduct, popCovMatrix_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [covariance_const_mul_right, mul_comm]
    rw [hmul]
    change (popCovMatrix X P *ᵥ ((popCovMatrix X P)⁻¹ *ᵥ popCrossCov X Y P)) j = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSigma, Matrix.one_mulVec]
  rw [hcov_dot]
  exact sub_self _

/-- Pythagorean MSE decomposition around the population SMLM predictor
$\theta_0 + \theta^{\top} X$. -/
theorem popMultivariate_mse_eq_add {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    {Y : Ω → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY : MemLp Y 2 P)
    (hSigma : IsUnit (popCovMatrix X P).det) (a : ℝ) (b : κ → ℝ) :
    ∫ ω, (Y ω - (a + b ⬝ᵥ X ω)) ^ 2 ∂P =
      ∫ ω, (Y ω - (popInterceptVec X Y P + popSlopes X Y P ⬝ᵥ X ω)) ^ 2 ∂P +
        ∫ ω, ((popInterceptVec X Y P + popSlopes X Y P ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω)) ^ 2 ∂P := by
  set θ₀ := popInterceptVec X Y P
  set θ := popSlopes X Y P
  have hR : MemLp (fun ω ↦ Y ω - (θ₀ + θ ⬝ᵥ X ω)) 2 P :=
    hY.sub ((memLp_const θ₀).add (memLp_dotProduct hX θ))
  have hD : MemLp (fun ω ↦ (θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω)) 2 P :=
    ((memLp_const θ₀).add (memLp_dotProduct hX θ)).sub
      ((memLp_const a).add (memLp_dotProduct hX b))
  have hRm : ∫ ω, (Y ω - (θ₀ + θ ⬝ᵥ X ω)) ∂P = 0 :=
    popMultivariate_residual_mean_zero hX (hY.integrable one_le_two)
  have hRX (j : κ) : ∫ ω, X ω j * (Y ω - (θ₀ + θ ⬝ᵥ X ω)) ∂P = 0 := by
    have hcov := covariance_eq_sub (hX j) hR
    rw [popMultivariate_residual_cov_zero hX hY hSigma j, hRm, mul_zero, sub_zero] at hcov
    exact hcov.symm
  have hcross :
      ∫ ω, 2 * ((Y ω - (θ₀ + θ ⬝ᵥ X ω)) * ((θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω))) ∂P = 0 := by
    have hsplit : (fun ω ↦ (Y ω - (θ₀ + θ ⬝ᵥ X ω)) * ((θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω))) =
        fun ω ↦ (θ₀ - a) * (Y ω - (θ₀ + θ ⬝ᵥ X ω)) +
          ∑ j : κ, (θ j - b j) * (X ω j * (Y ω - (θ₀ + θ ⬝ᵥ X ω))) := funext fun ω ↦ by
      have hdiff : (θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω) =
          (θ₀ - a) + ∑ j : κ, (θ j - b j) * X ω j := by
        simp only [dotProduct, add_sub_add_comm, ← Finset.sum_sub_distrib, ← sub_mul]
      rw [hdiff, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun j _ ↦ ?_)
      ring
    have ha1 : Integrable (fun ω ↦ (θ₀ - a) * (Y ω - (θ₀ + θ ⬝ᵥ X ω))) P :=
      (hR.integrable one_le_two).const_mul _
    have ha2 : ∀ j : κ, Integrable (fun ω ↦ (θ j - b j) * (X ω j * (Y ω - (θ₀ + θ ⬝ᵥ X ω)))) P :=
      fun j ↦ ((hX j).integrable_mul hR).const_mul _
    rw [integral_const_mul, hsplit, integral_add ha1 (integrable_finsetSum Finset.univ fun j _ ↦
      ha2 j), integral_const_mul, hRm, mul_zero, zero_add,
      integral_finsetSum Finset.univ fun j _ ↦ ha2 j]
    have hsum0 : (∑ j : κ, ∫ ω, (θ j - b j) * (X ω j * (Y ω - (θ₀ + θ ⬝ᵥ X ω))) ∂P) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hRX j, mul_zero]
    rw [hsum0, mul_zero]
  have hexp : ∀ ω, (Y ω - (a + b ⬝ᵥ X ω)) ^ 2 = ((Y ω - (θ₀ + θ ⬝ᵥ X ω)) ^ 2 +
      ((θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω)) ^ 2) +
      2 * ((Y ω - (θ₀ + θ ⬝ᵥ X ω)) * ((θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω))) := fun ω ↦ by ring
  have hRD : Integrable (fun ω ↦ (Y ω - (θ₀ + θ ⬝ᵥ X ω)) ^ 2 +
      ((θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω)) ^ 2) P := hR.integrable_sq.add hD.integrable_sq
  have hcrossInt : Integrable (fun ω ↦
      2 * ((Y ω - (θ₀ + θ ⬝ᵥ X ω)) * ((θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω)))) P := by
    simpa using (hR.integrable_mul hD).const_mul 2
  simp_rw [hexp]
  rw [integral_add hRD hcrossInt,
    integral_add hR.integrable_sq hD.integrable_sq, hcross, add_zero]

/-- Best linear predictor optimality of `(popInterceptVec X Y P, popSlopes X Y P)`. -/
theorem popMultivariate_mse_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    {Y : Ω → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY : MemLp Y 2 P)
    (hSigma : IsUnit (popCovMatrix X P).det) (a : ℝ) (b : κ → ℝ) :
    ∫ ω, (Y ω - (popInterceptVec X Y P + popSlopes X Y P ⬝ᵥ X ω)) ^ 2 ∂P ≤
      ∫ ω, (Y ω - (a + b ⬝ᵥ X ω)) ^ 2 ∂P := by
  rw [popMultivariate_mse_eq_add hX hY hSigma a b]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Strict uniqueness of the optimal affine predictor whenever $\Sigma_X$ is invertible. -/
theorem popMultivariate_mse_eq_iff {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → κ → ℝ}
    {Y : Ω → ℝ} (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (hY : MemLp Y 2 P)
    (hSigma : IsUnit (popCovMatrix X P).det) (a : ℝ) (b : κ → ℝ) :
    ∫ ω, (Y ω - (a + b ⬝ᵥ X ω)) ^ 2 ∂P =
        ∫ ω, (Y ω - (popInterceptVec X Y P + popSlopes X Y P ⬝ᵥ X ω)) ^ 2 ∂P ↔
      a = popInterceptVec X Y P ∧ b = popSlopes X Y P := by
  set θ₀ := popInterceptVec X Y P
  set θ := popSlopes X Y P
  rw [popMultivariate_mse_eq_add hX hY hSigma a b, add_eq_left]
  have hD : MemLp (fun ω ↦ (θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω)) 2 P :=
    ((memLp_const θ₀).add (memLp_dotProduct hX θ)).sub
      ((memLp_const a).add (memLp_dotProduct hX b))
  rw [integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hD.integrable_sq]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact Eventually.of_forall fun _ ↦ by simp⟩
  have hae : ∀ᵐ ω ∂P, (θ - b) ⬝ᵥ X ω = a - θ₀ := h.mono fun ω hω ↦ by
    have hs : (θ₀ + θ ⬝ᵥ X ω) - (a + b ⬝ᵥ X ω) = 0 := sq_eq_zero_iff.mp hω
    have hd : (θ - b) ⬝ᵥ X ω = θ ⬝ᵥ X ω - b ⬝ᵥ X ω := sub_dotProduct θ b (X ω)
    linarith
  have hvar0 : Var[fun ω ↦ (θ - b) ⬝ᵥ X ω; P] = 0 := by
    rw [variance_congr hae, variance_eq_sub (memLp_const _), integral_const]; simp
  have hquad : Var[fun ω ↦ (θ - b) ⬝ᵥ X ω; P] = (θ - b) ⬝ᵥ (popCovMatrix X P *ᵥ (θ - b)) := by
    rw [← covariance_self (memLp_dotProduct hX (θ - b)).aemeasurable]
    change cov[fun ω ↦ ∑ j : κ, (θ - b) j * X ω j, fun ω ↦ ∑ k : κ, (θ - b) k * X ω k; P] = _
    rw [covariance_fun_sum_fun_sum (fun j ↦ (hX j).const_mul _) (fun k ↦ (hX k).const_mul _)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, popCovMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]; ring
  have hpd := posDef_popCovMatrix_of_isUnit hX hSigma
  have hb : b = θ := by
    by_contra hne
    have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr (Ne.symm hne))
    change 0 < (θ - b) ⬝ᵥ (popCovMatrix X P *ᵥ (θ - b)) at hpos
    linarith
  obtain ⟨ω, hω⟩ := hae.exists
  rw [hb, sub_self, zero_dotProduct] at hω
  exact ⟨by linarith, hb⟩

private lemma condExp_sub_mul_eq_zero {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {Y Z : Ω → ℝ} (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (hZm : AEStronglyMeasurable[m] Z P) :
    ∫ ω, (Y ω - (P[Y | m]) ω) * Z ω ∂P = 0 := by
  have _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim (μ := P) hm
  have hYZ : Integrable (fun ω ↦ Y ω * Z ω) P := hY.integrable_mul hZ
  have hEZ : Integrable (fun ω ↦ (P[Y | m]) ω * Z ω) P :=
    (hY.condExp (m := m) one_le_two).integrable_mul hZ
  have hint : ∫ ω, Y ω * Z ω ∂P = ∫ ω, (P[Y | m]) ω * Z ω ∂P :=
    (integral_condExp hm).symm.trans (integral_congr_ae
      (condExp_mul_of_aestronglyMeasurable_right hZm hYZ (hY.integrable one_le_two)))
  simp_rw [sub_mul]; rw [integral_sub hYZ hEZ, hint, sub_self]

/-- Identification of parameters `(popInterceptVec, popSlopes)` and centered predictor form when
$\mathbb{E}[Y \mid X] = \theta_0 + \theta^{\top} X$ a.e. -/
theorem popMultivariate_params_of_condExp_affine {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → κ → ℝ} {Y : Ω → ℝ} (hX : Measurable X) (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P)
    (hY2 : MemLp Y 2 P) (hSigma : IsUnit (popCovMatrix X P).det) {θ₀ : ℝ} {θ : κ → ℝ}
    (hlin : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ θ₀ + θ ⬝ᵥ X ω) :
    θ = popSlopes X Y P ∧ θ₀ = popInterceptVec X Y P ∧
      (∀ᵐ ω ∂P, P[Y | MeasurableSpace.comap X inferInstance] ω =
        (∫ ω', Y ω' ∂P) +
          popCrossCov X Y P ⬝ᵥ ((popCovMatrix X P)⁻¹ *ᵥ (X ω - popMeanVec X P))) := by
  have hm := hX.comap_le
  have _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim (μ := P) hm
  have hdot_int : Integrable (fun ω ↦ θ ⬝ᵥ X ω) P :=
    (memLp_dotProduct hX2 θ).integrable one_le_two
  have hE : ∫ ω, Y ω ∂P = θ₀ + θ ⬝ᵥ popMeanVec X P := by
    rw [← integral_condExp hm, integral_congr_ae hlin, integral_add (integrable_const _) hdot_int,
      integral_const, probReal_univ, one_smul]
    congr 1
    simp_rw [dotProduct]
    rw [integral_finsetSum Finset.univ fun j _ ↦ ((hX2 j).integrable one_le_two).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hE2 := hY2.condExp (m := MeasurableSpace.comap X inferInstance) one_le_two
  have hErr2 := hY2.sub hE2
  have hErr_int : ∫ ω, (Y ω - (P[Y | MeasurableSpace.comap X inferInstance]) ω) ∂P = 0 := by
    rw [integral_sub (hY2.integrable one_le_two) integrable_condExp,
      integral_condExp hm, sub_self]
  have hcov_err (j : κ) :
      cov[fun ω ↦ X ω j, Y - P[Y | MeasurableSpace.comap X inferInstance]; P] = 0 := by
    have hXjm : AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ X ω j) P :=
      (stronglyMeasurable_iff_measurable.mpr
        ((measurable_pi_apply j).comp (comap_measurable X))).aestronglyMeasurable
    rw [covariance_eq_sub (hX2 j) hErr2]
    simp only [Pi.sub_apply]
    rw [hErr_int, mul_zero, sub_zero]
    change ∫ ω, X ω j * (Y ω - (P[Y | MeasurableSpace.comap X inferInstance]) ω) ∂P = 0
    simp_rw [mul_comm (X _ j)]
    exact condExp_sub_mul_eq_zero hm hY2 (hX2 j) hXjm
  have hsplit : Y = (Y - P[Y | MeasurableSpace.comap X inferInstance]) +
      P[Y | MeasurableSpace.comap X inferInstance] := funext fun ω ↦ (sub_add_cancel _ _).symm
  have hcov_eq : popCrossCov X Y P = popCovMatrix X P *ᵥ θ := by
    ext j
    have h1 := covariance_add_right (hX2 j) hErr2 hE2
    rw [← hsplit, hcov_err j, zero_add] at h1
    rw [popCrossCov_apply, h1, TauCeti.covariance_congr_ae EventuallyEq.rfl hlin,
      covariance_const_add_right hdot_int]
    have heq : (fun ω ↦ θ ⬝ᵥ X ω) = fun ω ↦ ∑ k : κ, θ k * X ω k :=
      funext fun ω ↦ by simp [dotProduct]
    rw [heq, covariance_fun_sum_right (fun k ↦ (hX2 k).const_mul (θ k)) (hX2 j)]
    simp only [Matrix.mulVec, dotProduct, popCovMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_const_mul_right, mul_comm]
  have hθ : θ = popSlopes X Y P := by
    rw [popSlopes_def]
    dsimp only
    rw [hcov_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSigma, Matrix.one_mulVec]
  have hθ₀ : θ₀ = popInterceptVec X Y P := by rw [popInterceptVec_apply, ← hθ, hE]; ring
  refine ⟨hθ, hθ₀, hlin.mono fun ω hω ↦ ?_⟩
  rw [hω]
  dsimp only
  rw [hθ, hθ₀, popMultivariate_centered_predictor]

end PopParams

end PopulationSMLM

/-! ### 2. Parameter Estimation for SMLM -/

section SMLMEstimation

/-- SMLM design matrix $X = (\mathbf{1}, x_1, \dots, x_d) \in \mathbb{R}^{\iota \times (d + 1)}$
from covariate matrix `Xcov : Matrix ι (Fin d) ℝ`. -/
def interceptDesignMatrix {ι : Type*} {d : ℕ} (Xcov : Matrix ι (Fin d) ℝ) :
    Matrix ι (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun k ↦ Xcov i k) j

/-- Definitional unfolding of `interceptDesignMatrix`. -/
theorem interceptDesignMatrix_def {ι : Type*} {d : ℕ} (Xcov : Matrix ι (Fin d) ℝ) :
    interceptDesignMatrix Xcov = Matrix.of fun i j ↦ Fin.cases (1 : ℝ) (fun k ↦ Xcov i k) j := by
  rfl

/-- Zero-th column of `interceptDesignMatrix` is the all-ones column. -/
@[simp, grind =]
theorem interceptDesignMatrix_apply_zero {ι : Type*} {d : ℕ} (Xcov : Matrix ι (Fin d) ℝ) (i : ι) :
    interceptDesignMatrix Xcov i 0 = 1 := by rfl

/-- Successor columns of `interceptDesignMatrix` are the covariate columns of `Xcov`. -/
@[simp, grind =]
theorem interceptDesignMatrix_apply_succ {ι : Type*} {d : ℕ} (Xcov : Matrix ι (Fin d) ℝ)
    (i : ι) (k : Fin d) : interceptDesignMatrix Xcov i k.succ = Xcov i k := by rfl

/-- Matrix-vector product `(interceptDesignMatrix Xcov *ᵥ θ) i = θ 0 + ∑ k, Xcov i k * θ k.succ`.
-/
@[simp, grind =]
theorem interceptDesignMatrix_mulVec {ι : Type*} {d : ℕ} (Xcov : Matrix ι (Fin d) ℝ)
    (θ : Fin (d + 1) → ℝ) (i : ι) :
    (interceptDesignMatrix Xcov *ᵥ θ) i = θ 0 + ∑ k : Fin d, Xcov i k * θ k.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, interceptDesignMatrix_apply_zero, one_mul]
  congr 1

/-- `interceptDesignMatrix Xcov` has an intercept column. -/
theorem hasIntercept_interceptDesignMatrix {ι : Type*} {d : ℕ} (Xcov : Matrix ι (Fin d) ℝ) :
    HasIntercept (interceptDesignMatrix Xcov) := by
  rw [hasIntercept_iff]
  refine ⟨Fin.cases 1 (fun _ ↦ 0), funext fun i ↦ ?_⟩
  simp

section GeneralEstimation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Normal equations, residual orthogonality, unique global OLS minimization, and Pythagorean
decomposition for full-column-rank multivariate linear models. -/
theorem smlm_ols_normalEq_and_optimality {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) :
    IsUnit (gramMatrix X).det ∧
      (gramMatrix X).PosDef ∧
      gramMatrix X *ᵥ multipleOlsEstimate X y = Xᵀ *ᵥ y ∧
      Xᵀ *ᵥ multipleOlsResidual X y = 0 ∧
      (∀ θ : κ → ℝ, olsObjective X y (multipleOlsEstimate X y) ≤ olsObjective X y θ) ∧
      (∀ θ : κ → ℝ, IsMinOn (olsObjective X y) Set.univ θ ↔ θ = multipleOlsEstimate X y) ∧
      (∑ i : ι, y i ^ 2) =
        (∑ i : ι, (X *ᵥ multipleOlsEstimate X y) i ^ 2) + multipleOlsRSS X y := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hpd : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  refine ⟨hunit, hpd, gramMatrix_mulVec_multipleOlsEstimate hunit y,
    transpose_mulVec_multipleOlsResidual hunit y, olsObjective_multipleOlsEstimate_le hunit y,
    isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit y, ?_⟩
  simpa [multipleOlsRSS_eq_olsObjective] using sum_sq_eq_sum_sq_fitted_add_olsObjective hunit y

/-- Zero-sum residuals for `interceptDesignMatrix Xcov` under full column rank. -/
theorem sum_multipleOlsResidual_interceptDesignMatrix {d : ℕ} {Xcov : Matrix ι (Fin d) ℝ}
    (hX : Function.Injective (interceptDesignMatrix Xcov).mulVec) (y : ι → ℝ) :
    ∑ i : ι, multipleOlsResidual (interceptDesignMatrix Xcov) y i = 0 :=
  sum_multipleOlsResidual_eq_zero
    ((isUnit_det_gramMatrix_iff_injective _).mpr hX) (hasIntercept_interceptDesignMatrix Xcov) y

/-- First-moment unbiasedness $E(\mathbf{y}) = X \theta$ and $E(\hat{\theta}) = \theta$ under
zero-mean integrable errors. -/
theorem smlm_ols_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (θ : κ → ℝ) {u : Ω → ι → ℝ}
    (hu_int : ∀ i, Integrable (fun ω ↦ u ω i) P) (hu_mean : ∀ i, ∫ ω, u ω i ∂P = 0) :
    let Y := fun ω ↦ X *ᵥ θ + u ω
    estimatorMean P Y = X *ᵥ θ ∧
      estimatorMean P (fun ω ↦ multipleOlsEstimate X (Y ω)) = θ := by
  intro Y
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hYmean : estimatorMean P Y = X *ᵥ θ := by
    ext i
    rw [estimatorMean_apply]
    change ∫ ω, ((X *ᵥ θ) i + u ω i) ∂P = (X *ᵥ θ) i
    rw [integral_add (integrable_const _) (hu_int i), integral_const, probReal_univ, one_smul,
      hu_mean i, add_zero]
  refine ⟨hYmean, ?_⟩
  ext j
  rw [estimatorMean_apply]
  have hdec : (fun ω ↦ multipleOlsEstimate X (Y ω) j) =
      fun ω ↦ θ j + ∑ i : ι, ((gramMatrix X)⁻¹ * Xᵀ) j i * u ω i := funext fun ω ↦ by
    change multipleOlsEstimate X (X *ᵥ θ + u ω) j = _
    rw [multipleOlsEstimate_mulVec_add hunit θ (u ω), Pi.add_apply, multipleOlsEstimate_def,
      Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [hdec, integral_add (integrable_const _)
    (integrable_finsetSum Finset.univ fun i _ ↦ (hu_int i).const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun i _ ↦ (hu_int i).const_mul _]
  have hzero : (∑ i : ι, ∫ ω, ((gramMatrix X)⁻¹ * Xᵀ) j i * u ω i ∂P) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hu_mean i, mul_zero]
  rw [hzero, add_zero]

/-- Under `IsGaussMarkovError P u σSq 1`, `multipleOlsEstimate X (X *ᵥ θ + u ω)` is unbiased with
exact covariance matrix $\sigma^2 (X^{\top} X)^{-1}$. -/
theorem smlm_ols_mean_and_cov_of_isGaussMarkovError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {u : Ω → ι → ℝ} {σSq : ℝ}
    (hGM : IsGaussMarkovError P u σSq 1) (θ : κ → ℝ) :
    estimatorMean P (fun ω ↦ multipleOlsEstimate X (X *ᵥ θ + u ω)) = θ ∧
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ θ + u ω)) =
        σSq • (gramMatrix X)⁻¹ := by
  have hmean := estimatorMean_glsEstimate hGM Matrix.PosDef.one hX θ
  have hcov := estimatorCov_glsEstimate hGM Matrix.PosDef.one hX θ
  simp only [glsEstimate_one_eq_multipleOlsEstimate, glsMatrix_one] at hmean hcov
  exact ⟨hmean, hcov⟩

end GeneralEstimation

end SMLMEstimation

/-! ### 3. The `n = 12, d = 2` `[FM79]` Dataset and Errata -/

section FM79Dataset

/-- First covariate $x_1 \in \mathbb{R}^{12}$ of the `[FM79]` bivariate dataset. -/
def fm79X1 : Fin 12 → ℝ := ![0, 2, 2, 2, 4, 4, 4, 6, 6, 6, 8, 8]

/-- Definitional unfolding of `fm79X1`. -/
theorem fm79X1_def : fm79X1 = ![0, 2, 2, 2, 4, 4, 4, 6, 6, 6, 8, 8] := by rfl

/-- Second covariate $x_2 \in \mathbb{R}^{12}$ of the `[FM79]` bivariate dataset. -/
def fm79X2 : Fin 12 → ℝ := ![2, 6, 7, 5, 9, 8, 7, 10, 11, 9, 15, 13]

/-- Definitional unfolding of `fm79X2`. -/
theorem fm79X2_def : fm79X2 = ![2, 6, 7, 5, 9, 8, 7, 10, 11, 9, 15, 13] := by rfl

/-- Response vector $y \in \mathbb{R}^{12}$ of the `[FM79]` bivariate dataset. -/
def fm79Y : Fin 12 → ℝ := ![2, 3, 2, 7, 6, 8, 10, 7, 8, 12, 11, 14]

/-- Definitional unfolding of `fm79Y`. -/
theorem fm79Y_def : fm79Y = ![2, 3, 2, 7, 6, 8, 10, 7, 8, 12, 11, 14] := by rfl

/-- Two-covariate $12 \times 2$ predictor matrix `(x_1, x_2)` for the `[FM79]` dataset. -/
def fm79Covariates : Matrix (Fin 12) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (fm79X1 i) (fun _ ↦ fm79X2 i) j

/-- Definitional unfolding of `fm79Covariates`. -/
theorem fm79Covariates_def :
    fm79Covariates = Matrix.of fun i j ↦ Fin.cases (fm79X1 i) (fun _ ↦ fm79X2 i) j := by rfl

/-- $12 \times 3$ design matrix $X = (\mathbf{1}, x_1, x_2)$ for the `[FM79]` dataset. -/
def fm79X : Matrix (Fin 12) (Fin 3) ℝ :=
  interceptDesignMatrix fm79Covariates

/-- Definitional unfolding of `fm79X`. -/
theorem fm79X_def : fm79X = interceptDesignMatrix fm79Covariates := by rfl

/-- First column of `fm79X` is the all-ones vector. -/
@[simp, grind =]
theorem fm79X_apply_zero (i : Fin 12) : fm79X i 0 = 1 := by rfl

/-- Second column of `fm79X` is `fm79X1`. -/
@[simp, grind =]
theorem fm79X_apply_one (i : Fin 12) : fm79X i 1 = fm79X1 i := by rfl

/-- Third column of `fm79X` is `fm79X2`. -/
@[simp, grind =]
theorem fm79X_apply_two (i : Fin 12) : fm79X i 2 = fm79X2 i := by rfl

private lemma fin_sum_univ_twelve (f : Fin 12 → ℝ) :
    (∑ i : Fin 12, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- Exact rational Gram matrix, determinant, inverse Gram matrix, normal-equation RHS, OLS
estimate, residual sum of squares, and unbiased residual variance `s^2` for the `n = 12` `[FM79]`
dataset. -/
theorem fm79_gram_and_ols :
    gramMatrix fm79X = ![![12, 52, 102], ![52, 296, 536], ![102, 536, 1004]] ∧
      (gramMatrix fm79X).det = 10144 ∧
      IsUnit (gramMatrix fm79X).det ∧
      Function.Injective fm79X.mulVec ∧
      (gramMatrix fm79X)⁻¹ =
        ![![309 / 317, 77 / 317, -145 / 634],
          ![77 / 317, 411 / 2536, -141 / 1268],
          ![-145 / 634, -141 / 1268, 53 / 634]] ∧
      fm79Xᵀ *ᵥ fm79Y = ![90, 482, 872] ∧
      multipleOlsEstimate fm79X fm79Y = ![1704 / 317, 3819 / 1268, -815 / 634] ∧
      multipleOlsRSS fm79X fm79Y = 16141 / 634 ∧
      multipleOlsResidualVar fm79X fm79Y = 16141 / 5706 := by
  have hgram : gramMatrix fm79X = ![![12, 52, 102], ![52, 296, 536], ![102, 536, 1004]] := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [gramMatrix_apply, fin_sum_univ_twelve, fm79X1_def, fm79X2_def] <;> norm_num
  have hdet : (gramMatrix fm79X).det = 10144 := by
    rw [Matrix.det_fin_three, hgram]
    norm_num
  have hunit : IsUnit (gramMatrix fm79X).det := by rw [hdet, isUnit_iff_ne_zero]; norm_num
  have hinj : Function.Injective fm79X.mulVec :=
    (isUnit_det_gramMatrix_iff_injective fm79X).mp hunit
  let invExact : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![309 / 317, 77 / 317, -145 / 634],
      ![77 / 317, 411 / 2536, -141 / 1268],
      ![-145 / 634, -141 / 1268, 53 / 634]]
  have hinv : (gramMatrix fm79X)⁻¹ = invExact := by
    refine Matrix.inv_eq_right_inv ?_
    ext j k
    rw [Matrix.mul_apply, Fin.sum_univ_three, hgram]
    fin_cases j <;> fin_cases k <;> simp [invExact] <;> norm_num
  have hrhs : fm79Xᵀ *ᵥ fm79Y = ![90, 482, 872] := by
    ext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, fin_sum_univ_twelve, fm79X1_def, fm79X2_def, fm79Y_def] <;>
      norm_num
  have hest : multipleOlsEstimate fm79X fm79Y = ![1704 / 317, 3819 / 1268, -815 / 634] := by
    rw [multipleOlsEstimate_def, hinv, hrhs]
    ext j
    fin_cases j <;> simp [invExact, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hrss : multipleOlsRSS fm79X fm79Y = 16141 / 634 := by
    rw [multipleOlsRSS_def]
    simp_rw [multipleOlsResidual_apply, hest, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      fm79X_apply_zero, fm79X_apply_one, fm79X_apply_two]
    rw [fin_sum_univ_twelve]
    norm_num [fm79X1_def, fm79X2_def, fm79Y_def]
  have hs2 : multipleOlsResidualVar fm79X fm79Y = 16141 / 5706 := by
    rw [multipleOlsResidualVar_def, hrss, Fintype.card_fin, Fintype.card_fin]
    norm_num
  exact ⟨hgram, hdet, hunit, hinj, hinv, hrhs, hest, hrss, hs2⟩

/-- Verification that the printed decimal entries of `(X^T X)^{-1}`, `\hat{\theta}`, and `s^2` in
the `[FM79]` example match the exact rational values from the true `296` Gram matrix. -/
theorem fm79_printed_decimals_match_true :
    |(gramMatrix fm79X)⁻¹ 0 0 - 0.97476| < 1e-5 ∧
      |(gramMatrix fm79X)⁻¹ 0 1 - 0.2429| < 1e-5 ∧
      |(gramMatrix fm79X)⁻¹ 0 2 - (-0.22871)| < 1e-5 ∧
      |(gramMatrix fm79X)⁻¹ 1 1 - 0.16207| < 1e-5 ∧
      |(gramMatrix fm79X)⁻¹ 1 2 - (-0.11120)| < 1e-5 ∧
      |(gramMatrix fm79X)⁻¹ 2 2 - 0.08360| < 1e-5 ∧
      multipleOlsEstimate fm79X fm79Y 0 ∈ Ioo (5.3753 : ℝ) 5.3755 ∧
      multipleOlsEstimate fm79X fm79Y 1 ∈ Ioo (3.0118 : ℝ) 3.0119 ∧
      multipleOlsEstimate fm79X fm79Y 2 ∈ Ioo (-1.2856 : ℝ) (-1.2854) ∧
      multipleOlsResidualVar fm79X fm79Y ∈ Ioo (2.8287 : ℝ) 2.8291 := by
  obtain ⟨_, _, _, _, hinv, _, hest, _, hs2⟩ := fm79_gram_and_ols
  rw [hinv, hest, hs2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Erratum for the `[FM79]` Gram matrix: the `(1, 1)` entry equals `296`, refuting the printed
value `395`, and the printed inverse matrix disagrees substantially with the inverse of the typo
matrix (`(0, 0)` entry `3903 / 6175 < 0.64 < 0.97476`). -/
theorem fm79_gramMatrix_entry_erratum :
    let typoGram : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![12, 52, 102], ![52, 395, 536], ![102, 536, 1004]]
    (gramMatrix fm79X) 1 1 = 296 ∧
      (gramMatrix fm79X) 1 1 ≠ 395 ∧
      typoGram.det = 172900 ∧
      typoGram⁻¹ 0 0 = 3903 / 6175 ∧
      typoGram⁻¹ 0 0 < (0.64 : ℝ) ∧
      (typoGram⁻¹ *ᵥ (fm79Xᵀ *ᵥ fm79Y)) 0 = 732 / 650 ∧
      (typoGram⁻¹ *ᵥ (fm79Xᵀ *ᵥ fm79Y)) 0 < (1.13 : ℝ) := by
  intro typoGram
  obtain ⟨hgram, _, _, _, _, hrhs, _, _, _⟩ := fm79_gram_and_ols
  have h11 : (gramMatrix fm79X) 1 1 = 296 := by rw [hgram]; norm_num
  have hdet : typoGram.det = 172900 := by
    rw [Matrix.det_fin_three]
    dsimp [typoGram]
    norm_num
  let typoInv : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![3903 / 6175, 88 / 6175, -887 / 12350],
      ![88 / 6175, 411 / 43225, -282 / 43225],
      ![-887 / 12350, -282 / 43225, 509 / 43225]]
  have hinv : typoGram⁻¹ = typoInv := by
    refine Matrix.inv_eq_right_inv ?_
    ext j k
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> simp [typoGram, typoInv] <;> norm_num
  have h00 : typoGram⁻¹ 0 0 = 3903 / 6175 := by rw [hinv]; simp [typoInv]
  have hth0 : (typoGram⁻¹ *ᵥ (fm79Xᵀ *ᵥ fm79Y)) 0 = 732 / 650 := by
    rw [hinv, hrhs]
    simp [typoInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  exact ⟨h11, by rw [h11]; norm_num, hdet, h00, by rw [h00]; norm_num, hth0,
    by rw [hth0]; norm_num⟩

/-- Erratum for the `[FM79]` copy-pasted univariate parameter summary `(10.73, 0.8726)^T`:
neither component matches the true `[FM79]` OLS estimates
`(1704 / 317, 3819 / 1268, -815 / 634)`. -/
theorem fm79_copy_paste_ols_erratum :
    multipleOlsEstimate fm79X fm79Y 0 ≠ (10.73 : ℝ) ∧
      multipleOlsEstimate fm79X fm79Y 1 ≠ (0.8726 : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hest, _, _⟩ := fm79_gram_and_ols
  rw [hest]
  exact ⟨by norm_num, by norm_num⟩

/-- Exact covariance matrix and negative off-diagonal entry
$\mathrm{Cov}(\hat{\theta}_1, \hat{\theta}_2) = (-141 / 1268) \sigma^2 < 0$ for `[FM79]` under
`IsGaussMarkovError P u σSq 1` with `0 < σSq`, together with the exact discrepancy when the
$\sigma^2$ factor is omitted. -/
theorem fm79_estimatorCov_and_negative_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → Fin 12 → ℝ} {σSq : ℝ}
    (hGM : IsGaussMarkovError P u σSq 1) (θ : Fin 3 → ℝ) :
    estimatorCov P (fun ω ↦ multipleOlsEstimate fm79X (fm79X *ᵥ θ + u ω)) =
        σSq • (gramMatrix fm79X)⁻¹ ∧
      estimatorCov P (fun ω ↦ multipleOlsEstimate fm79X (fm79X *ᵥ θ + u ω)) 1 2 =
        σSq * (-141 / 1268) ∧
      (0 < σSq → estimatorCov P (fun ω ↦ multipleOlsEstimate fm79X (fm79X *ᵥ θ + u ω)) 1 2 < 0) ∧
      (-141 / 1268 : ℝ) ∈ Ioo (-0.11120 : ℝ) (-0.11119) ∧
      (σSq = 1 →
        estimatorCov P (fun ω ↦ multipleOlsEstimate fm79X (fm79X *ᵥ θ + u ω)) 1 2 ≠ -0.111) := by
  obtain ⟨_, _, _, hinj, hinv, _, _, _, _⟩ := fm79_gram_and_ols
  have hcov := (smlm_ols_mean_and_cov_of_isGaussMarkovError hinj hGM θ).2
  have h12 : estimatorCov P (fun ω ↦ multipleOlsEstimate fm79X (fm79X *ᵥ θ + u ω)) 1 2 =
      σSq * (-141 / 1268) := by
    rw [hcov, Matrix.smul_apply, smul_eq_mul, hinv]
    norm_num
  refine ⟨hcov, h12, fun hσ ↦ ?_, ⟨by norm_num, by norm_num⟩, fun h1 ↦ ?_⟩
  · rw [h12]; nlinarith
  · rw [h12, h1]; norm_num

end FM79Dataset

/-! ### 4. Gauss--Markov Theorem and Normal-Error Sampling Theory for SMLM -/

section GaussMarkovAndSampling

section GaussMarkovBLUE

variable {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- Matrix-valued Gauss--Markov BLUE/BAUE optimality for SMLM OLS under
`IsGaussMarkovError P u σSq 1`. -/
theorem smlm_gauss_markov_blue {P : Measure Ω} [IsProbabilityMeasure P] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {u : Ω → ι → ℝ} {σSq : ℝ}
    (hGM : IsGaussMarkovError P u σSq 1) (hσ : 0 ≤ σSq)
    {L : Matrix κ ι ℝ} {l : κ → ℝ}
    (hunb : ∀ θ' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ θ' + u ω) + l) = θ')
    (θ : κ → ℝ) :
    estimatorMean P (fun ω ↦ multipleOlsEstimate X (X *ᵥ θ + u ω)) = θ ∧
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ θ + u ω)) = σSq • (gramMatrix X)⁻¹ ∧
      estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ θ + u ω)) ≤
        estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ θ + u ω) + l) := by
  have hblue := aitken_gauss_markov_blue hGM hσ Matrix.PosDef.one hX hunb θ
  have hmean := estimatorMean_glsEstimate hGM Matrix.PosDef.one hX θ
  have hcov := estimatorCov_glsEstimate hGM Matrix.PosDef.one hX θ
  simp only [glsEstimate_one_eq_multipleOlsEstimate, glsMatrix_one] at hblue hmean hcov
  exact ⟨hmean, hcov, hblue⟩

/-- Uniqueness of the matrix-valued Gauss--Markov BLUE when `0 < σSq`. -/
theorem smlm_gauss_markov_blue_eq_iff {P : Measure Ω} [IsProbabilityMeasure P] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {u : Ω → ι → ℝ} {σSq : ℝ}
    (hGM : IsGaussMarkovError P u σSq 1) (hσ : 0 < σSq)
    (L : Matrix κ ι ℝ) (l : κ → ℝ) (θ : κ → ℝ) :
    ((∀ θ' : κ → ℝ, estimatorMean P (fun ω ↦ L *ᵥ (X *ᵥ θ' + u ω) + l) = θ') ∧
      estimatorCov P (fun ω ↦ L *ᵥ (X *ᵥ θ + u ω) + l) =
        estimatorCov P (fun ω ↦ multipleOlsEstimate X (X *ᵥ θ + u ω))) ↔
      L = (gramMatrix X)⁻¹ * Xᵀ ∧ l = 0 := by
  have hiff := aitken_gauss_markov_blue_eq_iff hGM hσ Matrix.PosDef.one hX L l θ
  simpa [glsEstimate_one_eq_multipleOlsEstimate, glsMatrix_one, inv_one, Matrix.mul_one]
    using hiff

/-- Scalar Gauss--Markov BLUE theorem for arbitrary linear functionals $a^{\top} \hat{\Theta}$ of
$a^{\top} \theta$: among all affine estimators $c^{\top} y + c_0$ unbiased for $a^{\top} \theta$,
$a^{\top} \hat{\Theta}$ achieves minimum variance $\sigma^2 a^{\top} (X^{\top} X)^{-1} a$,
and uniquely so whenever `0 < σSq`. -/
theorem smlm_gauss_markov_blue_scalar {P : Measure Ω} [IsProbabilityMeasure P] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {u : Ω → ι → ℝ} {σSq : ℝ}
    (hGM : IsGaussMarkovError P u σSq 1) (hσ : 0 ≤ σSq) (a : κ → ℝ)
    {c : ι → ℝ} {c₀ : ℝ}
    (hunb : ∀ θ' : κ → ℝ, ∫ ω, (c ⬝ᵥ (X *ᵥ θ' + u ω) + c₀) ∂P = a ⬝ᵥ θ')
    (θ : κ → ℝ) :
    let Y := fun ω ↦ X *ᵥ θ + u ω
    let cOls : ι → ℝ := (X * (gramMatrix X)⁻¹) *ᵥ a
    ∫ ω, a ⬝ᵥ multipleOlsEstimate X (Y ω) ∂P = a ⬝ᵥ θ ∧
      Var[fun ω ↦ a ⬝ᵥ multipleOlsEstimate X (Y ω); P] =
        σSq * (a ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ a)) ∧
      Var[fun ω ↦ a ⬝ᵥ multipleOlsEstimate X (Y ω); P] ≤
        Var[fun ω ↦ c ⬝ᵥ Y ω + c₀; P] ∧
      (0 < σSq →
        (Var[fun ω ↦ c ⬝ᵥ Y ω + c₀; P] = Var[fun ω ↦ a ⬝ᵥ multipleOlsEstimate X (Y ω); P] ↔
          c = cOls ∧ c₀ = 0)) := by
  intro Y cOls
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hgram_symm : ((gramMatrix X)⁻¹)ᵀ = (gramMatrix X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  have hc_ols_rw : ∀ y : ι → ℝ, a ⬝ᵥ multipleOlsEstimate X y = cOls ⬝ᵥ y := fun y ↦ by
    calc
      a ⬝ᵥ multipleOlsEstimate X y
          = a ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by rw [multipleOlsEstimate_def]
      _ = (a ᵥ* (gramMatrix X)⁻¹) ⬝ᵥ (Xᵀ *ᵥ y) := Matrix.dotProduct_mulVec _ _ _
      _ = (((gramMatrix X)⁻¹)ᵀ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ y) := by rw [← Matrix.mulVec_transpose]
      _ = ((gramMatrix X)⁻¹ *ᵥ a) ⬝ᵥ (Xᵀ *ᵥ y) := by rw [hgram_symm]
      _ = (((gramMatrix X)⁻¹ *ᵥ a) ᵥ* Xᵀ) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
      _ = (X *ᵥ ((gramMatrix X)⁻¹ *ᵥ a)) ⬝ᵥ y := by rw [Matrix.vecMul_transpose X]
      _ = cOls ⬝ᵥ y := by rw [Matrix.mulVec_mulVec]
  have hXc_ols : Xᵀ *ᵥ cOls = a := by
    dsimp [cOls]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc Xᵀ X, ← gramMatrix_def,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hmem_dot : ∀ (v : ι → ℝ), MemLp (fun ω ↦ v ⬝ᵥ u ω) 2 P := fun v ↦ by
    simpa [dotProduct] using memLp_finsetSum Finset.univ fun i _ ↦ (hGM.memLp i).const_mul (v i)
  have hmean_dot : ∀ (v : ι → ℝ) (v₀ : ℝ) (θ' : κ → ℝ),
      ∫ ω, (v ⬝ᵥ (X *ᵥ θ' + u ω) + v₀) ∂P = (Xᵀ *ᵥ v) ⬝ᵥ θ' + v₀ := fun v v₀ θ' ↦ by
    have hsplit : (fun ω ↦ v ⬝ᵥ (X *ᵥ θ' + u ω) + v₀) =
        fun ω ↦ (v ⬝ᵥ (X *ᵥ θ') + v₀) + v ⬝ᵥ u ω := funext fun ω ↦ by
      rw [dotProduct_add]; ring
    have hint_u : ∫ ω, v ⬝ᵥ u ω ∂P = 0 := by
      simp_rw [dotProduct]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        ((hGM.memLp i).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hGM.mean_zero i, mul_zero]
    rw [hsplit, integral_add (integrable_const _) ((hmem_dot v).integrable one_le_two),
      integral_const, probReal_univ, one_smul, hint_u, add_zero, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hc₀ : c₀ = 0 := by
    have h0 := hunb 0
    rw [hmean_dot c c₀ 0, dotProduct_zero, dotProduct_zero, zero_add] at h0
    exact h0
  have hXc : Xᵀ *ᵥ c = a := by
    ext j
    have hj := hunb (Pi.single j 1)
    rw [hmean_dot c c₀ (Pi.single j 1), hc₀, add_zero, dotProduct_single, mul_one,
      dotProduct_single, mul_one] at hj
    exact hj
  have hvar_dot : ∀ (v : ι → ℝ) (v₀ : ℝ),
      Var[fun ω ↦ v ⬝ᵥ (X *ᵥ θ + u ω) + v₀; P] = σSq * (v ⬝ᵥ v) := fun v v₀ ↦ by
    have hsplit : (fun ω ↦ v ⬝ᵥ (X *ᵥ θ + u ω) + v₀) =
        fun ω ↦ (v ⬝ᵥ u ω) + (v ⬝ᵥ (X *ᵥ θ) + v₀) := funext fun ω ↦ by
      rw [dotProduct_add]; ring
    have hint_u : ∫ ω, v ⬝ᵥ u ω ∂P = 0 := by
      simp_rw [dotProduct]
      rw [integral_finsetSum Finset.univ fun i _ ↦
        ((hGM.memLp i).integrable one_le_two).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hGM.mean_zero i, mul_zero]
    rw [hsplit, variance_add_const ((hmem_dot v).aestronglyMeasurable) _,
      variance_of_integral_eq_zero ((hmem_dot v).aemeasurable) hint_u,
      integral_dotProduct_sq_of_isGaussMarkovError hGM v, Matrix.one_mulVec]
  have hols_mean : ∫ ω, a ⬝ᵥ multipleOlsEstimate X (Y ω) ∂P = a ⬝ᵥ θ := by
    simp_rw [hc_ols_rw (Y _)]
    have h := hmean_dot cOls 0 θ
    rw [hXc_ols, add_zero] at h
    simpa [Y] using h
  have hcols_dot : cOls ⬝ᵥ cOls = a ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ a) := by
    calc
      cOls ⬝ᵥ cOls = cOls ⬝ᵥ ((X * (gramMatrix X)⁻¹) *ᵥ a) := rfl
      _ = (cOls ᵥ* (X * (gramMatrix X)⁻¹)) ⬝ᵥ a := Matrix.dotProduct_mulVec _ _ _
      _ = ((X * (gramMatrix X)⁻¹)ᵀ *ᵥ cOls) ⬝ᵥ a := by rw [← Matrix.mulVec_transpose]
      _ = (((gramMatrix X)⁻¹ * Xᵀ) *ᵥ cOls) ⬝ᵥ a := by rw [Matrix.transpose_mul, hgram_symm]
      _ = ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ cOls)) ⬝ᵥ a := by rw [← Matrix.mulVec_mulVec]
      _ = ((gramMatrix X)⁻¹ *ᵥ a) ⬝ᵥ a := by rw [hXc_ols]
      _ = a ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ a) := dotProduct_comm _ _
  have hols_var : Var[fun ω ↦ a ⬝ᵥ multipleOlsEstimate X (Y ω); P] =
      σSq * (a ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ a)) := by
    have hfun : (fun ω ↦ a ⬝ᵥ multipleOlsEstimate X (Y ω)) =
        fun ω ↦ cOls ⬝ᵥ Y ω + 0 := funext fun ω ↦ by rw [hc_ols_rw, add_zero]
    rw [hfun, hvar_dot cOls 0, hcols_dot]
  have horth : cOls ⬝ᵥ (c - cOls) = 0 := by
    calc
      cOls ⬝ᵥ (c - cOls) = a ⬝ᵥ multipleOlsEstimate X (c - cOls) := (hc_ols_rw (c - cOls)).symm
      _ = a ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ (c - cOls))) := by rw [multipleOlsEstimate_def]
      _ = 0 := by
        rw [Matrix.mulVec_sub, hXc, hXc_ols, sub_self, Matrix.mulVec_zero, dotProduct_zero]
  have hpyth : c ⬝ᵥ c = cOls ⬝ᵥ cOls + (c - cOls) ⬝ᵥ (c - cOls) := by
    have hc_eq : c = cOls + (c - cOls) := (add_sub_cancel cOls c).symm
    conv_lhs => rw [hc_eq]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, horth, dotProduct_comm (c - cOls) cOls,
      horth]
    ring
  have hc_var : Var[fun ω ↦ c ⬝ᵥ Y ω + c₀; P] =
      Var[fun ω ↦ a ⬝ᵥ multipleOlsEstimate X (Y ω); P] + σSq * ((c - cOls) ⬝ᵥ (c - cOls)) := by
    rw [hvar_dot c c₀, hpyth, mul_add, hols_var, hcols_dot]
  have hle : Var[fun ω ↦ a ⬝ᵥ multipleOlsEstimate X (Y ω); P] ≤
      Var[fun ω ↦ c ⬝ᵥ Y ω + c₀; P] := by
    rw [hc_var]
    exact le_add_of_nonneg_right (mul_nonneg hσ (dotProduct_self_star_nonneg _))
  refine ⟨hols_mean, hols_var, hle, fun hσpos ↦ ⟨fun heq ↦ ?_, fun ⟨hc_eq, _⟩ ↦ ?_⟩⟩
  · have hzero : σSq * ((c - cOls) ⬝ᵥ (c - cOls)) = 0 := by linarith [hc_var, heq]
    have hdot0 : (c - cOls) ⬝ᵥ (c - cOls) = 0 := (mul_eq_zero.mp hzero).resolve_left hσpos.ne'
    exact ⟨sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot0), hc₀⟩
  · subst hc_eq
    rw [hc_var, sub_self, dotProduct_zero, mul_zero, add_zero]

end GaussMarkovBLUE

section ResidualVarianceAndNormalLaws

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private lemma toEuclideanLin_ofLp_eq {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  have := Fintype.ofFinite m
  ext i
  rw [Matrix.toLpLin_apply]

private lemma injective_toEuclideanLin {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    Function.Injective A.toEuclideanLin := by
  intro u v huv
  have hof : (A.toEuclideanLin u).ofLp = (A.toEuclideanLin v).ofLp := congrArg WithLp.ofLp huv
  rw [toEuclideanLin_ofLp_eq, toEuclideanLin_ofLp_eq] at hof
  exact WithLp.ofLp_injective 2 (hA hof)

private lemma inner_toEuclideanLin_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (u : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin u, w⟫ = (A *ᵥ u.ofLp) ⬝ᵥ w.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← toEuclideanLin_ofLp_eq]
  simp [mul_comm]

private lemma smlmDesignSubspace_finrank {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    Module.finrank ℝ (LinearMap.range X.toEuclideanLin) = Fintype.card κ ∧
      Module.finrank ℝ ↥(LinearMap.range X.toEuclideanLin)ᗮ =
        Fintype.card ι - Fintype.card κ := by
  have hfr : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) = Fintype.card κ := by
    rw [LinearMap.finrank_range_of_inj (injective_toEuclideanLin hX), finrank_euclideanSpace]
  have htot := (LinearMap.range X.toEuclideanLin).finrank_add_finrank_orthogonal
  rw [hfr, finrank_euclideanSpace] at htot
  exact ⟨hfr, by omega⟩

private lemma starProjection_designSubspace_eq {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (z : EuclideanSpace ℝ ι) :
    (LinearMap.range X.toEuclideanLin).starProjection z =
      X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X z.ofLp)) := by
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨_, rfl⟩ ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  rw [inner_toEuclideanLin_eq_dotProduct]
  have hsub : (z - X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X z.ofLp))).ofLp =
      multipleOlsResidual X z.ofLp := by
    ext i
    change z.ofLp i - (X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X z.ofLp))).ofLp i = _
    rw [toEuclideanLin_ofLp_eq]
    rfl
  rw [hsub, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    transpose_mulVec_multipleOlsResidual hunit z.ofLp, dotProduct_zero]

private lemma multipleOlsRSS_eq_norm_sq_starProjection {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (y : ι → ℝ) :
    multipleOlsRSS X y =
      ‖(LinearMap.range X.toEuclideanLin)ᗮ.starProjection (WithLp.toLp 2 y)‖ ^ 2 := by
  have hres : (LinearMap.range X.toEuclideanLin)ᗮ.starProjection (WithLp.toLp 2 y) =
      WithLp.toLp 2 (multipleOlsResidual X y) := by
    rw [Submodule.starProjection_orthogonal_val,
      starProjection_designSubspace_eq hX (WithLp.toLp 2 y)]
    ext i
    change y i - (X.toEuclideanLin (WithLp.toLp 2 (multipleOlsEstimate X y))).ofLp i = _
    rw [toEuclideanLin_ofLp_eq]
    rfl
  rw [hres, EuclideanSpace.real_norm_sq_eq, multipleOlsRSS_def]

private lemma multipleOlsEstimate_starProjection_eq {X : Matrix ι κ ℝ}
    (z : EuclideanSpace ℝ ι) :
    multipleOlsEstimate X ((LinearMap.range X.toEuclideanLin).starProjection z).ofLp =
      multipleOlsEstimate X z.ofLp := by
  have horth : z - (LinearMap.range X.toEuclideanLin).starProjection z ∈
      (LinearMap.range X.toEuclideanLin)ᗮ := Submodule.sub_starProjection_mem_orthogonal z
  have hXt : Xᵀ *ᵥ (z.ofLp - ((LinearMap.range X.toEuclideanLin).starProjection z).ofLp) = 0 := by
    ext j
    have hj : (Xᵀ *ᵥ (z.ofLp - ((LinearMap.range X.toEuclideanLin).starProjection z).ofLp)) j =
        ⟪X.toEuclideanLin (WithLp.toLp 2 (Pi.single j (1 : ℝ))),
          z - (LinearMap.range X.toEuclideanLin).starProjection z⟫ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      change (Xᵀ *ᵥ (z.ofLp - ((LinearMap.range X.toEuclideanLin).starProjection z).ofLp)) j =
        (X *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ
          (z - (LinearMap.range X.toEuclideanLin).starProjection z).ofLp
      rw [Matrix.mulVec_single_one]
      simp [Matrix.mulVec, dotProduct]
    rw [hj, Pi.zero_apply]
    exact (Submodule.mem_orthogonal _ _).mp horth _
      ⟨WithLp.toLp 2 (Pi.single j (1 : ℝ)), rfl⟩
  have hXeq :
      Xᵀ *ᵥ ((LinearMap.range X.toEuclideanLin).starProjection z).ofLp = Xᵀ *ᵥ z.ofLp := by
    rw [Matrix.mulVec_sub, sub_eq_zero] at hXt
    exact hXt.symm
  rw [multipleOlsEstimate_def, multipleOlsEstimate_def, hXeq]

/-- Unbiasedness of $S^2 = \mathrm{SSE} / (n - p)$ for $\sigma^2$ under
`IsGaussMarkovError P u σSq 1` when `Fintype.card κ < Fintype.card ι`. -/
theorem multipleOlsResidualVar_unbiased_of_isGaussMarkovError [DecidableEq ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hcard : Fintype.card κ < Fintype.card ι)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {u : Ω → ι → ℝ} {σSq : ℝ}
    (hGM : IsGaussMarkovError P u σSq 1) (θ : κ → ℝ) :
    ∫ ω, multipleOlsResidualVar X (X *ᵥ θ + u ω) ∂P = σSq := by
  set V : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range X.toEuclideanLin
  set W : Submodule ℝ (EuclideanSpace ℝ ι) := Vᗮ
  have hfin := (smlmDesignSubspace_finrank hX).2
  let b := stdOrthonormalBasis ℝ ↥W
  have hdesign : WithLp.toLp 2 (X *ᵥ θ) ∈ V :=
    ⟨WithLp.toLp 2 θ, WithLp.ofLp_injective 2 (toEuclideanLin_ofLp_eq _ _)⟩
  have hproj (ω : Ω) : W.starProjection (WithLp.toLp 2 (X *ᵥ θ + u ω)) =
      W.starProjection (WithLp.toLp 2 (u ω)) := by
    have hs : WithLp.toLp 2 (X *ᵥ θ + u ω) = WithLp.toLp 2 (X *ᵥ θ) + WithLp.toLp 2 (u ω) := rfl
    rw [hs, map_add, Submodule.starProjection_orthogonal_apply_eq_zero hdesign, zero_add]
  have hnorm_sum (ω : Ω) : ‖W.starProjection (WithLp.toLp 2 (u ω))‖ ^ 2 =
      ∑ k, ((WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ u ω) ^ 2 := by
    rw [Submodule.starProjection_apply, Submodule.norm_coe,
      ← b.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (WithLp.toLp 2 (u ω)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hint_dot (k : Fin (Module.finrank ℝ ↥W)) :
      Integrable (fun ω ↦ ((WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ u ω) ^ 2) P := by
    have hmem : MemLp (fun ω ↦ (WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ u ω) 2 P := by
      simpa [dotProduct] using memLp_finsetSum Finset.univ fun i _ ↦ (hGM.memLp i).const_mul _
    exact hmem.integrable_sq
  have h_rss : ∫ ω, multipleOlsRSS X (X *ᵥ θ + u ω) ∂P =
      ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) * σSq := by
    have hW : (LinearMap.range X.toEuclideanLin)ᗮ = W := rfl
    simp_rw [multipleOlsRSS_eq_norm_sq_starProjection hX, hW, hproj, hnorm_sum]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_dot k]
    have hterm : ∀ k,
        ∫ ω, ((WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ u ω) ^ 2 ∂P = σSq := fun k ↦ by
      rw [integral_dotProduct_sq_of_isGaussMarkovError hGM, Matrix.one_mulVec]
      have hunit : (WithLp.ofLp (b k : EuclideanSpace ℝ ι)) ⬝ᵥ
          (WithLp.ofLp (b k : EuclideanSpace ℝ ι)) = 1 := by
        have hn : ‖(b k : EuclideanSpace ℝ ι)‖ = 1 := b.orthonormal.1 k
        simp only [dotProduct, ← sq, ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
      rw [hunit, mul_one]
    have hfinW : Module.finrank ℝ ↥W = Fintype.card ι - Fintype.card κ := hfin
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hfinW,
      Nat.cast_sub hcard.le]
  have hdf : (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hcard.ne')
  simp_rw [multipleOlsResidualVar_def]
  rw [integral_div, h_rss, mul_div_cancel_left₀ _ hdf]

/-- Erratum for the `SSE / (n - 2)` denominator typo: when `Fintype.card κ ≠ 2`
(for example $p = d + 1$ with $d \neq 1$) and `σSq ≠ 0`, `SSE / (n - 2)` is biased for `σSq`, and
on the `[FM79]` dataset (`n = 12, d = 2`) `SSE / 10 = 16141 / 6340 ≠ 16141 / 5706`. -/
theorem smlm_sse_div_sub_two_biased_erratum [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (hcard : Fintype.card κ < Fintype.card ι) (hcard2 : 2 < Fintype.card ι)
    (hne2 : Fintype.card κ ≠ 2) {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {u : Ω → ι → ℝ} {σSq : ℝ} (hGM : IsGaussMarkovError P u σSq 1) (hσ : σSq ≠ 0)
    (θ : κ → ℝ) :
    ∫ ω, multipleOlsRSS X (X *ᵥ θ + u ω) / ((Fintype.card ι : ℝ) - 2) ∂P =
        (((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) / ((Fintype.card ι : ℝ) - 2)) * σSq ∧
      ∫ ω, multipleOlsRSS X (X *ᵥ θ + u ω) / ((Fintype.card ι : ℝ) - 2) ∂P ≠ σSq ∧
      multipleOlsRSS fm79X fm79Y / ((12 : ℝ) - 2) = 16141 / 6340 ∧
      multipleOlsRSS fm79X fm79Y / ((12 : ℝ) - 2) < multipleOlsResidualVar fm79X fm79Y := by
  have hunb := multipleOlsResidualVar_unbiased_of_isGaussMarkovError hcard hX hGM θ
  have hdf : (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hcard.ne')
  have h2 : (Fintype.card ι : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcard2.ne')
  have hrss : ∫ ω, multipleOlsRSS X (X *ᵥ θ + u ω) ∂P =
      ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) * σSq := by
    simp_rw [multipleOlsResidualVar_def, integral_div] at hunb
    exact ((div_eq_iff hdf).mp hunb).trans (mul_comm _ _)
  have hexp : ∫ ω, multipleOlsRSS X (X *ᵥ θ + u ω) / ((Fintype.card ι : ℝ) - 2) ∂P =
      (((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) / ((Fintype.card ι : ℝ) - 2)) * σSq := by
    rw [integral_div, hrss]; ring
  have hne : ∫ ω, multipleOlsRSS X (X *ᵥ θ + u ω) / ((Fintype.card ι : ℝ) - 2) ∂P ≠ σSq := by
    rw [hexp]
    intro heq
    have hfrac : ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) /
        ((Fintype.card ι : ℝ) - 2) = 1 := mul_right_cancel₀ hσ (heq.trans (one_mul σSq).symm)
    rw [div_eq_one_iff_eq h2] at hfrac
    exact hne2 (by exact_mod_cast (by linarith : (Fintype.card κ : ℝ) = 2))
  obtain ⟨_, _, _, _, _, _, _, hrss12, hs2_12⟩ := fm79_gram_and_ols
  exact ⟨hexp, hne, by rw [hrss12]; norm_num, by rw [hrss12, hs2_12]; norm_num⟩

/-- Scaled standard Gaussian errors `σ • (U ω).ofLp` satisfy
`IsGaussMarkovError P u (σ ^ 2) 1`. -/
theorem isGaussMarkovError_smul_stdGaussian [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) (σ : ℝ) :
    IsGaussMarkovError P (fun ω ↦ σ • (U ω).ofLp) (σ ^ 2) 1 := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hU2 : MemLp U 2 P := hU.memLp IsGaussian.memLp_two_id
  have hcoord2 (i : ι) : MemLp (fun ω ↦ (U ω).ofLp i) 2 P := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_memLp (map_zero _) hU2
    simpa [Function.comp_def] using h1
  have hmem (i : ι) : MemLp (fun ω ↦ σ * (U ω).ofLp i) 2 P := (hcoord2 i).const_mul σ
  have hmeanU : ∫ ω, U ω ∂P = 0 := by rw [hU.integral_eq, integral_id_stdGaussian]
  have hmean0 (i : ι) : ∫ ω, (U ω).ofLp i ∂P = 0 := by
    have hint := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hU2.integrable one_le_two)
    simpa [hmeanU] using hint
  refine ⟨hmem, fun i ↦ by simp [integral_const_mul, hmean0 i], ?_⟩
  ext i j
  rw [errMomentMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hcov : cov[fun ω ↦ (U ω).ofLp i, fun ω ↦ (U ω).ofLp j; P] = (1 : Matrix ι ι ℝ) i j := by
    have hc := hU.covariance_fun_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.aemeasurable
    have hstd := covariance_eval_multivariateGaussian (ι := ι) (μ := 0) Matrix.PosSemidef.one i j
    rw [multivariateGaussian_zero_one] at hstd
    simpa [Function.comp_def] using hc.trans hstd
  have hmul : ∫ ω, (U ω).ofLp i * (U ω).ofLp j ∂P = (1 : Matrix ι ι ℝ) i j := by
    have h := covariance_eq_sub (hcoord2 i) (hcoord2 j)
    rw [hcov, hmean0 i, hmean0 j, mul_zero, sub_zero] at h
    exact h.symm
  have heq : ∫ ω, (σ * (U ω).ofLp i) * (σ * (U ω).ofLp j) ∂P =
      σ ^ 2 * ∫ ω, (U ω).ofLp i * (U ω).ofLp j ∂P := by
    rw [← integral_const_mul]
    congr 1 with ω; ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [heq, hmul]

/-- Exact multivariate Gaussian law
$\hat{\Theta} \sim \mathcal{N}(\theta, \sigma^2 (X^{\top} X)^{-1})$
and coordinatewise marginal Gaussian laws under isotropic Gaussian errors. -/
theorem hasLaw_multipleOlsEstimate_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {σ : ℝ} (θ : κ → ℝ)
    {U : Ω → EuclideanSpace ℝ ι} (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ X *ᵥ θ + σ • (U ω).ofLp
    HasLaw (fun ω ↦ WithLp.toLp 2 (multipleOlsEstimate X (Y ω)))
        (multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹)) P ∧
      ∀ j : κ, HasLaw (fun ω ↦ multipleOlsEstimate X (Y ω) j)
        (gaussianReal (θ j) (⟨σ ^ 2 * (gramMatrix X)⁻¹ j j, mul_nonneg (sq_nonneg σ)
          ((posDef_gramMatrix_iff_injective X).mpr hX |>.inv.posSemidef.diag_nonneg)⟩)) P := by
  intro Y
  classical
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  set L : Matrix κ ι ℝ := (gramMatrix X)⁻¹ * Xᵀ
  have haff : (fun ω ↦ WithLp.toLp 2 (multipleOlsEstimate X (Y ω))) =
      (fun z : EuclideanSpace ℝ ι ↦ (σ • L).toEuclideanLin z + WithLp.toLp 2 θ) ∘ U :=
    funext fun ω ↦ by
      apply WithLp.ofLp_injective 2
      ext j
      rw [Function.comp_apply, WithLp.ofLp_toLp, PiLp.add_apply, WithLp.ofLp_toLp,
        toEuclideanLin_ofLp_eq]
      have hY : Y ω = X *ᵥ θ + σ • (U ω).ofLp := rfl
      rw [hY, multipleOlsEstimate_mulVec_add hunit θ (σ • (U ω).ofLp), Pi.add_apply,
        multipleOlsEstimate_def, Matrix.mulVec_mulVec]
      simp [L, Matrix.smul_mulVec, Matrix.mulVec_smul, add_comm]
  have hcov : (σ • L) * (1 : Matrix ι ι ℝ) * (σ • L)ᵀ = σ ^ 2 • (gramMatrix X)⁻¹ := by
    have hsym : ((gramMatrix X)⁻¹)ᵀ = (gramMatrix X)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
    rw [Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    congr 1
    dsimp [L]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc,
      ← Matrix.mul_assoc Xᵀ X, ← gramMatrix_def, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  have hmap : (stdGaussian (EuclideanSpace ℝ ι)).map
      (fun z ↦ (σ • L).toEuclideanLin z + WithLp.toLp 2 θ) =
      multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹) := by
    rw [← multivariateGaussian_zero_one,
      map_affine_multivariateGaussian 0 Matrix.PosSemidef.one (σ • L) (WithLp.toLp 2 θ),
      map_zero, zero_add, hcov]
  have hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (multipleOlsEstimate X (Y ω)))
      (multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹)) P := by
    rw [haff]
    exact (HasLaw.mk (by fun_prop) hmap).comp hU
  refine ⟨hlaw, fun j ↦ ?_⟩
  have hpsd : (σ ^ 2 • (gramMatrix X)⁻¹).PosSemidef :=
    ((posDef_gramMatrix_iff_injective X).mpr hX).inv.posSemidef.smul (sq_nonneg σ)
  have hmp := measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 θ) hpsd (i := j)
  convert hmp.fun_comp_hasLaw hlaw using 2
  congr 1
  apply Subtype.ext
  have hnn : 0 ≤ (σ ^ 2 • (gramMatrix X)⁻¹) j j := hpsd.diag_nonneg
  simpa [Matrix.smul_apply, smul_eq_mul] using (Real.coe_toNNReal _ hnn).symm

/-- Exact $\chi^2(n - p)$ law of $(n - p) S^2 / \sigma^2$ under normal errors when `p < n` and
`σ ≠ 0`. -/
theorem hasLaw_multipleOlsResidualVar_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hcard : Fintype.card κ < Fintype.card ι) {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : σ ≠ 0) (θ : κ → ℝ)
    {U : Ω → EuclideanSpace ℝ ι} (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ X *ᵥ θ + σ • (U ω).ofLp
    HasLaw (fun ω ↦ ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) *
        multipleOlsResidualVar X (Y ω) / σ ^ 2)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ))) P := by
  intro Y
  set V : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range X.toEuclideanLin
  set W : Submodule ℝ (EuclideanSpace ℝ ι) := Vᗮ
  have hdf : (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) ≠ 0 := by
    have : (Fintype.card κ : ℝ) < Fintype.card ι := by exact_mod_cast hcard
    linarith
  have hdesign : WithLp.toLp 2 (X *ᵥ θ) ∈ V := by
    refine ⟨WithLp.toLp 2 θ, WithLp.ofLp_injective 2 ?_⟩
    rw [toEuclideanLin_ofLp_eq]
  have hproj (ω : Ω) : W.starProjection (WithLp.toLp 2 (Y ω)) = σ • W.starProjection (U ω) := by
    have hs : WithLp.toLp 2 (Y ω) = WithLp.toLp 2 (X *ᵥ θ) + σ • U ω := by ext i; simp [Y]
    rw [hs, map_add, Submodule.starProjection_orthogonal_apply_eq_zero hdesign,
      zero_add, map_smul]
  have heq : (fun ω ↦ ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) *
        multipleOlsResidualVar X (Y ω) / σ ^ 2) =
      fun ω ↦ ‖W.orthogonalProjectionOnto (U ω)‖ ^ 2 := funext fun ω ↦ by
    rw [multipleOlsResidualVar_def, mul_div_cancel₀ _ hdf,
      multipleOlsRSS_eq_norm_sq_starProjection hX, hproj, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, Submodule.starProjection_apply, Submodule.norm_coe]
    field_simp [hσ]
  have hfin : (Module.finrank ℝ ↥W : ℝ) = (Fintype.card ι : ℝ) - (Fintype.card κ : ℝ) := by
    rw [(smlmDesignSubspace_finrank hX).2, Nat.cast_sub hcard.le]
  rw [heq, ← hfin]
  exact hU.norm_sq_orthogonalProjectionOnto_stdGaussian W

/-- Independence of the full OLS estimator $\hat{\Theta}$ (and hence every coordinate
$\hat{\Theta}_j$) and $S^2$ under normal errors. -/
theorem indepFun_multipleOlsEstimate_multipleOlsResidualVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {σ : ℝ} (θ : κ → ℝ)
    {U : Ω → EuclideanSpace ℝ ι} (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ X *ᵥ θ + σ • (U ω).ofLp
    IndepFun (fun ω ↦ multipleOlsEstimate X (Y ω)) (fun ω ↦ multipleOlsResidualVar X (Y ω)) P ∧
      ∀ j : κ, IndepFun (fun ω ↦ multipleOlsEstimate X (Y ω) j)
        (fun ω ↦ multipleOlsResidualVar X (Y ω)) P := by
  intro Y
  have hunit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  set V : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range X.toEuclideanLin
  set W : Submodule ℝ (EuclideanSpace ℝ ι) := Vᗮ
  let K : Bool → Submodule ℝ (EuclideanSpace ℝ ι) := fun b ↦ if b then V else W
  have hK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact V.isOrtho_orthogonal_right.symm
    · exact V.isOrtho_orthogonal_right
    · exact absurd rfl hij
  have hind : IndepFun (fun ω ↦ V.orthogonalProjectionOnto (U ω))
      (fun ω ↦ W.orthogonalProjectionOnto (U ω)) P := by
    simpa [K] using (hU.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK).indepFun
      (by decide : true ≠ false)
  have hdesign : WithLp.toLp 2 (X *ᵥ θ) ∈ V := by
    refine ⟨WithLp.toLp 2 θ, WithLp.ofLp_injective 2 ?_⟩
    rw [toEuclideanLin_ofLp_eq]
  let φ : ↥V → κ → ℝ := fun z ↦ θ + σ • multipleOlsEstimate X (z : EuclideanSpace ℝ ι).ofLp
  let ψ : ↥W → ℝ :=
    fun z ↦ σ ^ 2 * ‖z‖ ^ 2 / ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ))
  have h1 : (fun ω ↦ multipleOlsEstimate X (Y ω)) =
      φ ∘ fun ω ↦ V.orthogonalProjectionOnto (U ω) := funext fun ω ↦ by
    dsimp [φ, Y, V]
    rw [multipleOlsEstimate_mulVec_add hunit θ (σ • (U ω).ofLp), multipleOlsEstimate_smul,
      multipleOlsEstimate_starProjection_eq]
  have h2 : (fun ω ↦ multipleOlsResidualVar X (Y ω)) =
      ψ ∘ fun ω ↦ W.orthogonalProjectionOnto (U ω) := funext fun ω ↦ by
    have hs : WithLp.toLp 2 (Y ω) = WithLp.toLp 2 (X *ᵥ θ) + σ • U ω := by ext i; simp [Y]
    rw [Function.comp_apply, multipleOlsResidualVar_def,
      multipleOlsRSS_eq_norm_sq_starProjection hX]
    change ‖W.starProjection (WithLp.toLp 2 (Y ω))‖ ^ 2 /
      ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) = _
    rw [hs, map_add, Submodule.starProjection_orthogonal_apply_eq_zero hdesign, zero_add,
      map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Submodule.starProjection_apply,
      Submodule.norm_coe]
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun j ↦ continuous_const.add (continuous_const.mul ?_)
    have hmul : Continuous fun z : ↥V ↦
        ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ (z : EuclideanSpace ℝ ι).ofLp)) j := by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_)
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    simpa [multipleOlsEstimate_def] using hmul
  have hind_vec : IndepFun (fun ω ↦ multipleOlsEstimate X (Y ω))
      (fun ω ↦ multipleOlsResidualVar X (Y ω)) P := by
    rw [h1, h2]
    exact hind.comp hφ_cont.measurable (by fun_prop : Continuous ψ).measurable
  exact ⟨hind_vec, fun j ↦ hind_vec.comp (measurable_pi_apply j) measurable_id⟩

/-- Combined normal-error SMLM sampling theorem for
$Y = X \theta + \sigma U$ with $U \sim \mathcal{N}(0, I_n)$ and design matrix $X$ of full column
rank ($p < n$, $\sigma \neq 0$). -/
theorem smlm_normal_sampling_theory {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hcard : Fintype.card κ < Fintype.card ι) {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : σ ≠ 0) (θ : κ → ℝ)
    {U : Ω → EuclideanSpace ℝ ι} (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) :
    let Y := fun ω ↦ X *ᵥ θ + σ • (U ω).ofLp
    HasLaw (fun ω ↦ WithLp.toLp 2 (multipleOlsEstimate X (Y ω)))
        (multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹)) P ∧
      HasLaw (fun ω ↦ ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) *
          multipleOlsResidualVar X (Y ω) / σ ^ 2)
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ))) P ∧
      IndepFun (fun ω ↦ multipleOlsEstimate X (Y ω)) (fun ω ↦ multipleOlsResidualVar X (Y ω)) P ∧
      ∀ j : κ, IndepFun (fun ω ↦ multipleOlsEstimate X (Y ω) j)
        (fun ω ↦ multipleOlsResidualVar X (Y ω)) P := by
  intro Y
  have hind := indepFun_multipleOlsEstimate_multipleOlsResidualVar hX (σ := σ) θ hU
  exact ⟨(hasLaw_multipleOlsEstimate_gaussian hX θ hU).1,
    hasLaw_multipleOlsResidualVar_chiSquared hcard hX hσ θ hU, hind.1, hind.2⟩

/-- Equivalent normal-error SMLM sampling theorem expressed directly in terms of an error vector
$\varepsilon \sim \mathcal{N}(0, \sigma^2 I_n)$ and $Y = X \theta + \varepsilon$. -/
theorem smlm_normal_sampling_theory_of_hasLaw_error [DecidableEq ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hcard : Fintype.card κ < Fintype.card ι)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {σ : ℝ} (hσ : σ ≠ 0) (θ : κ → ℝ)
    {ε : Ω → EuclideanSpace ℝ ι}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) :
    let Y := fun ω ↦ X *ᵥ θ + (ε ω).ofLp
    HasLaw (fun ω ↦ WithLp.toLp 2 (multipleOlsEstimate X (Y ω)))
        (multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹)) P ∧
      HasLaw (fun ω ↦ ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) *
          multipleOlsResidualVar X (Y ω) / σ ^ 2)
        (chiSquaredMeasure ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ))) P ∧
      IndepFun (fun ω ↦ multipleOlsEstimate X (Y ω)) (fun ω ↦ multipleOlsResidualVar X (Y ω)) P ∧
      ∀ j : κ, IndepFun (fun ω ↦ multipleOlsEstimate X (Y ω) j)
        (fun ω ↦ multipleOlsResidualVar X (Y ω)) P := by
  intro Y
  let _ : IsProbabilityMeasure P := hε.isProbabilityMeasure
  let E := EuclideanSpace ℝ ι
  let μ : Measure E := multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))
  let P₀ : Measure E := stdGaussian E
  have hU₀ : HasLaw (id : E → E) P₀ P₀ := HasLaw.id
  have hσU : HasLaw (fun z : E ↦ σ • z) μ P₀ := by
    refine ⟨by fun_prop, ?_⟩
    have h := map_add_smul_multivariateGaussian (0 : E) Matrix.PosSemidef.one (0 : E) σ
    simp only [smul_zero, add_zero, zero_add, multivariateGaussian_zero_one] at h
    exact h
  have hbase := smlm_normal_sampling_theory hcard hX hσ θ hU₀
  let f₁ : E → EuclideanSpace ℝ κ :=
    fun e ↦ WithLp.toLp 2 (multipleOlsEstimate X (X *ᵥ θ + e.ofLp))
  let f₂ : E → ℝ := fun e ↦
    ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) *
      multipleOlsResidualVar X (X *ᵥ θ + e.ofLp) / σ ^ 2
  let g₁ : E → κ → ℝ := fun e ↦ multipleOlsEstimate X (X *ᵥ θ + e.ofLp)
  let g₂ : E → ℝ := fun e ↦ multipleOlsResidualVar X (X *ᵥ θ + e.ofLp)
  have hcont_g₁ : Continuous g₁ := by
    refine continuous_pi fun j ↦ ?_
    simp only [g₁, multipleOlsEstimate_def, Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
        (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))
  have hcont_g₂ : Continuous g₂ := by
    simp only [g₂, multipleOlsResidualVar_def, multipleOlsRSS_def, multipleOlsResidual_apply,
      multipleOlsEstimate_def, Matrix.mulVec, dotProduct]
    refine Continuous.div_const (continuous_finsetSum Finset.univ fun i _ ↦ Continuous.pow ?_ 2) _
    refine (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).sub ?_
    refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul
        (continuous_finsetSum Finset.univ fun l _ ↦ continuous_const.mul
          (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) l).continuous)))
  have hmeas_f₁ : Measurable f₁ :=
    ((PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).comp hcont_g₁).measurable
  have hmeas_f₂ : Measurable f₂ := (continuous_const.mul hcont_g₂ |>.div_const _).measurable
  have hlaw1 : HasLaw (fun ω ↦ WithLp.toLp 2 (multipleOlsEstimate X (Y ω)))
      (multivariateGaussian (WithLp.toLp 2 θ) (σ ^ 2 • (gramMatrix X)⁻¹)) P :=
    HasLaw.comp_of_hasLaw_comp (f := f₁) hmeas_f₁.aemeasurable hσU hε hbase.1
  have hlaw2 : HasLaw (fun ω ↦ ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ)) *
        multipleOlsResidualVar X (Y ω) / σ ^ 2)
      (chiSquaredMeasure ((Fintype.card ι : ℝ) - (Fintype.card κ : ℝ))) P :=
    HasLaw.comp_of_hasLaw_comp (f := f₂) hmeas_f₂.aemeasurable hσU hε hbase.2.1
  have hg₁₀ : HasLaw (fun z : E ↦ g₁ (σ • z)) (μ.map g₁) P₀ :=
    (hasLaw_map hcont_g₁.measurable.aemeasurable).comp hσU
  have hg₂₀ : HasLaw (fun z : E ↦ g₂ (σ • z)) (μ.map g₂) P₀ :=
    (hasLaw_map hcont_g₂.measurable.aemeasurable).comp hσU
  have hg₁ : HasLaw (fun ω ↦ g₁ (ε ω)) (μ.map g₁) P :=
    (hasLaw_map hcont_g₁.measurable.aemeasurable).comp hε
  have hg₂ : HasLaw (fun ω ↦ g₂ (ε ω)) (μ.map g₂) P :=
    (hasLaw_map hcont_g₂.measurable.aemeasurable).comp hε
  have hpair₀ : HasLaw (fun z : E ↦ (g₁ (σ • z), g₂ (σ • z))) ((μ.map g₁).prod (μ.map g₂)) P₀ :=
    (indepFun_iff_hasLaw_prodMk_prod hg₁₀ hg₂₀).mp hbase.2.2.1
  have hpair : HasLaw (fun ω ↦ (g₁ (ε ω), g₂ (ε ω))) ((μ.map g₁).prod (μ.map g₂)) P :=
    HasLaw.comp_of_hasLaw_comp (f := fun e : E ↦ (g₁ e, g₂ e))
      (hcont_g₁.measurable.prodMk hcont_g₂.measurable).aemeasurable hσU hε hpair₀
  have hind_vec : IndepFun (fun ω ↦ multipleOlsEstimate X (Y ω))
      (fun ω ↦ multipleOlsResidualVar X (Y ω)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hg₁ hg₂).mpr hpair
  exact ⟨hlaw1, hlaw2, hind_vec, fun j ↦ hind_vec.comp (measurable_pi_apply j) measurable_id⟩

end ResidualVarianceAndNormalLaws

end GaussMarkovAndSampling

end Papers.arxiv_2401_08622
