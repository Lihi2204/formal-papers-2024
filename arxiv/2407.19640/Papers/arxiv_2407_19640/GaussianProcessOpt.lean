module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# RBF Kernel Gaussian Processes and Expected Improvement Bayesian Optimization

Formalization of Section 4 (`\label{sec:bopt}`, lines 267–320) of Alessandro Pecile, Nicola Demo,
Marco Tezzele, Gianluigi Rozza, and Dimitri Breda, *Data-driven Discovery of Delay Differential
Equations with Discrete Delays* (`arXiv:2407.19640`), staged in
`main_with_bib.tex`.

We formalize the exponential quadratic (RBF) covariance kernel, canonical Gaussian process laws,
strict positive definiteness of non-coincident RBF Gram matrices (with sharpness counterexamples),
noise-free Gaussian process posterior mean/covariance inference and conditional distributions,
and the Expected Improvement acquisition function:

1. **Exponential quadratic (RBF) kernel & canonical GP law**: `Papers.arxiv_2407_19640.rbfKernel`,
   `Papers.arxiv_2407_19640.rbfCrossMatrix`, `Papers.arxiv_2407_19640.rbfGramMatrix`,
   `Papers.arxiv_2407_19640.posSemidef_rbfGramMatrix`,
   `Papers.arxiv_2407_19640.isCovarianceKernel_rbfKernel`, and
   `Papers.arxiv_2407_19640.rbfProcessLaw` (Gaussianity, expectation, covariance, and path-law
   uniqueness).
2. **Strict positive definiteness & sharpness witnesses**:
   `Papers.arxiv_2407_19640.posDef_rbfGramMatrix` for nonzero hyperparameters `σ ≠ 0`, `ℓ ≠ 0`
   and injective nodes `y`, together with invertibility, positive determinant, and negative
   witnesses for coincident points, `σ = 0`, and `ℓ = 0`.
3. **Noise-free GP posterior inference & kriging bridge**:
   `Papers.arxiv_2407_19640.gpPosteriorMean`, `Papers.arxiv_2407_19640.gpPosteriorCov`,
   `Papers.arxiv_2407_19640.gpPosteriorMeanPt`, `Papers.arxiv_2407_19640.gpPosteriorVar`,
   identification with `EuclideanSpace.gaussianCondMean`, `Matrix.gaussianCondCov`, and
   `TauCeti.Probability.condDistrib_multivariateGaussian`, Schur-complement nonnegativity and strict
   positivity off observed sites, MAP optimality of the posterior mean, bridge to
   `ProbabilityTheory.simpleKrigingMean` / `ProbabilityTheory.simpleKrigingVar`, and exact
   training-site interpolation.
4. **Expected Improvement acquisition function & non-vacuity witnesses**:
   `Papers.arxiv_2407_19640.gpExpectedImprovementAt`,
   `Papers.arxiv_2407_19640.gpExpectedImprovement`, closed-form Gaussian CDF/PDF expression,
   strict positivity off observed sites, vanishing at all observed sites, expectation integral
   against `ProbabilityTheory.gaussianReal`, exploration/exploitation monotonicity, and concrete
   two-node witnesses on `ℝ`.

## Main declarations (in `Papers.arxiv_2407_19640`)

* Kernel & GP law: `rbfKernel`, `rbfCrossMatrix`, `rbfGramMatrix`, `posSemidef_rbfGramMatrix`,
  `isCovarianceKernel_rbfKernel`, `rbfProcessLaw`, `isGaussianProcess_eval_rbfProcessLaw`,
  `hasLaw_eval_rbfProcessLaw`, `integral_eval_rbfProcessLaw`, `covariance_eval_rbfProcessLaw`,
  `map_eq_rbfProcessLaw_of_isGaussianProcess`.
* Strict positive definiteness & sharpness: `posDef_rbfGramMatrix`, `isUnit_rbfGramMatrix`,
  `det_pos_rbfGramMatrix`, `not_posDef_rbfGramMatrix_of_eq`,
  `not_posDef_rbfGramMatrix_of_sigma_zero`, `not_posDef_rbfGramMatrix_of_ell_zero`.
* Posterior inference & kriging: `gpPosteriorMean`, `gpPosteriorCov`, `gpPosteriorMeanPt`,
  `gpPosteriorVar`, `gpPosteriorMean_eq_gaussianCondMean`, `gpPosteriorCov_eq_gaussianCondCov`,
  `condDistrib_rbfJointGaussian`, `condDistrib_rbfProcessLaw`, `posSemidef_gpPosteriorCov`,
  `posDef_gpPosteriorCov`, `gpPosteriorVar_nonneg`, `gpPosteriorVar_le`, `gpPosteriorVar_pos`,
  `gpPosteriorDensity_le_mean`, `gpPosteriorMeanPt_eq_simpleKrigingMean`,
  `gpPosteriorVar_eq_simpleKrigingVar`, `gpPosteriorMeanPt_obs`, `gpPosteriorMean_obs`,
  `gpPosteriorVar_obs`, `gpPosteriorCov_obs_left`, `gpPosteriorCov_obs_right`.
* Expected Improvement & witnesses: `gpExpectedImprovementAt`, `gpExpectedImprovementAt_of_pos`,
  `gpExpectedImprovementAt_eq_integral`, `gpExpectedImprovementAt_eq_integral_gaussianReal`,
  `gpExpectedImprovementAt_anti_mean`, `gpExpectedImprovementAt_strictMonoOn_var`,
  `gpExpectedImprovement`, `gpExpectedImprovement_pos_of_not_mem_range`,
  `gpExpectedImprovement_obs`, `gpExpectedImprovement_eq_integral`,
  `gpExpectedImprovement_eq_integral_condKernel`, `rbfGramMatrix_finTwo_witness_posDef`,
  `rbfGramMatrix_euclideanTwo_witness_posDef`, `rbfGramMatrix_finTwo_neg_witness`,
  `gpPosterior_finTwo_witness`, `gpExpectedImprovement_finTwo_witness`.

## Source correspondence

* `main_with_bib.tex`, Section 4 (`\label{sec:bopt}`,
  lines 267–320):
  * Global minimization objective `\eqref{eq:bo}` and Gaussian process determination
    (lines 269–292): `rbfProcessLaw`, `isGaussianProcess_eval_rbfProcessLaw`,
    `map_eq_rbfProcessLaw_of_isGaussianProcess`.
  * Exponential quadratic (RBF) kernel (lines 293–298): `rbfKernel`, `rbfCrossMatrix`,
    `rbfGramMatrix`, `posSemidef_rbfGramMatrix`, `isCovarianceKernel_rbfKernel`,
    `posDef_rbfGramMatrix`, and sharpness counterexamples.
  * Noise-free GP posterior mean and covariance (lines 299–310): `gpPosteriorMean`,
    `gpPosteriorCov`, `gpPosteriorMeanPt`, `gpPosteriorVar`, `condDistrib_rbfJointGaussian`,
    `condDistrib_rbfProcessLaw`, `posSemidef_gpPosteriorCov`, `posDef_gpPosteriorCov`,
    `gpPosteriorVar_nonneg`, `gpPosteriorVar_pos`, `gpPosteriorDensity_le_mean`,
    `gpPosteriorMeanPt_eq_simpleKrigingMean`, `gpPosteriorVar_eq_simpleKrigingVar`, and
    training-site interpolation theorems.
  * Expected Improvement acquisition function (lines 311–316): `gpExpectedImprovementAt`,
    `gpExpectedImprovement`, `gpExpectedImprovementAt_of_pos`,
    `gpExpectedImprovement_pos_of_not_mem_range`, `gpExpectedImprovement_obs`,
    `gpExpectedImprovement_eq_integral`, `gpExpectedImprovementAt_anti_mean`,
    `gpExpectedImprovementAt_strictMonoOn_var`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2407_19640

/-! ### 1. Exponential Quadratic (RBF) Kernel and Canonical GP Law -/

section RBFKernel

variable {V : Type*} [NormedAddCommGroup V]

/-- Exponential quadratic (RBF) covariance kernel
$k(y, y') = \sigma^2 \exp\bigl(-\frac{\|y - y'\|^2}{2 \ell^2}\bigr)$ on a normed real vector
space `V` with variance scale `σ` and lengthscale `ℓ` (evaluating to `σ^2` when `ℓ = 0` by
Lean's totalized division). -/
noncomputable def rbfKernel (σ ℓ : ℝ) (y y' : V) : ℝ :=
  σ ^ 2 * Real.exp (-(‖y - y'‖ ^ 2 / (2 * ℓ ^ 2)))

/-- Definitional unfolding of `rbfKernel`. -/
lemma rbfKernel_def (σ ℓ : ℝ) :
    (rbfKernel σ ℓ : V → V → ℝ) = fun y y' ↦ σ ^ 2 * Real.exp (-(‖y - y'‖ ^ 2 / (2 * ℓ ^ 2))) :=
  rfl

/-- Pointwise evaluation of `rbfKernel`. -/
@[simp, grind =]
lemma rbfKernel_apply (σ ℓ : ℝ) (y y' : V) :
    rbfKernel σ ℓ y y' = σ ^ 2 * Real.exp (-(‖y - y'‖ ^ 2 / (2 * ℓ ^ 2))) :=
  rfl

/-- Diagonal evaluation of `rbfKernel`: $k(y, y) = \sigma^2$. -/
theorem rbfKernel_self (σ ℓ : ℝ) (y : V) :
    rbfKernel σ ℓ y y = σ ^ 2 := by
  simp [rbfKernel_apply]

/-- Symmetry of `rbfKernel`: $k(y, y') = k(y', y)$. -/
theorem rbfKernel_symm (σ ℓ : ℝ) (y y' : V) :
    rbfKernel σ ℓ y y' = rbfKernel σ ℓ y' y := by
  simp [rbfKernel_apply, norm_sub_rev]

/-- Nonnegativity of `rbfKernel` for all hyperparameters `σ`, `ℓ` and points `y`, `y'`. -/
theorem rbfKernel_nonneg (σ ℓ : ℝ) (y y' : V) :
    0 ≤ rbfKernel σ ℓ y y' := by
  rw [rbfKernel_apply]
  positivity

/-- Strict positivity of `rbfKernel` whenever `σ ≠ 0`. -/
theorem rbfKernel_pos {σ : ℝ} (hσ : σ ≠ 0) (ℓ : ℝ) (y y' : V) :
    0 < rbfKernel σ ℓ y y' := by
  rw [rbfKernel_apply]
  exact mul_pos (sq_pos_of_ne_zero hσ) (Real.exp_pos _)

/-- Upper bound $k(y, y') \le \sigma^2$ for all hyperparameters and points. -/
theorem rbfKernel_le_sq (σ ℓ : ℝ) (y y' : V) :
    rbfKernel σ ℓ y y' ≤ σ ^ 2 := by
  rw [rbfKernel_apply]
  have hexp : Real.exp (-(‖y - y'‖ ^ 2 / (2 * ℓ ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact mul_le_of_le_one_right (sq_nonneg σ) hexp

/-- At `σ = 0`, `rbfKernel` vanishes identically. -/
theorem rbfKernel_zero_sigma (ℓ : ℝ) (y y' : V) :
    rbfKernel 0 ℓ y y' = 0 := by
  simp [rbfKernel_apply]

/-- At the degenerate lengthscale `ℓ = 0`, Lean's totalized division makes `rbfKernel σ 0`
identically equal to the constant `σ ^ 2`. -/
theorem rbfKernel_zero_ell (σ : ℝ) (y y' : V) :
    rbfKernel σ 0 y y' = σ ^ 2 := by
  simp [rbfKernel_apply]

/-- Cross-covariance matrix $K(X, Y)$ with entries $K(X, Y)_{i, j} = k(x_i, y_j)$. -/
noncomputable def rbfCrossMatrix (σ ℓ : ℝ) {ι κ : Type*} (x : ι → V) (y : κ → V) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ rbfKernel σ ℓ (x i) (y j)

/-- Definitional unfolding of `rbfCrossMatrix`. -/
lemma rbfCrossMatrix_def (σ ℓ : ℝ) {ι κ : Type*} (x : ι → V) (y : κ → V) :
    rbfCrossMatrix σ ℓ x y = Matrix.of fun i j ↦ rbfKernel σ ℓ (x i) (y j) := rfl

/-- Entrywise evaluation of `rbfCrossMatrix`. -/
@[simp, grind =]
lemma rbfCrossMatrix_apply (σ ℓ : ℝ) {ι κ : Type*} (x : ι → V) (y : κ → V) (i : ι) (j : κ) :
    rbfCrossMatrix σ ℓ x y i j = rbfKernel σ ℓ (x i) (y j) := rfl

/-- Transpose of `rbfCrossMatrix`: $K(X, Y)^\top = K(Y, X)$. -/
theorem rbfCrossMatrix_transpose (σ ℓ : ℝ) {ι κ : Type*} (x : ι → V) (y : κ → V) :
    (rbfCrossMatrix σ ℓ x y)ᵀ = rbfCrossMatrix σ ℓ y x := by
  ext i j
  exact rbfKernel_symm σ ℓ (x j) (y i)

/-- RBF Gram matrix $K(Y, Y)$ with entries $K(Y, Y)_{i, j} = k(y_i, y_j)$. -/
noncomputable def rbfGramMatrix (σ ℓ : ℝ) {ι : Type*} (y : ι → V) : Matrix ι ι ℝ :=
  rbfCrossMatrix σ ℓ y y

/-- Definitional unfolding of `rbfGramMatrix`. -/
lemma rbfGramMatrix_def (σ ℓ : ℝ) {ι : Type*} (y : ι → V) :
    rbfGramMatrix σ ℓ y = rbfCrossMatrix σ ℓ y y := rfl

/-- Entrywise evaluation of `rbfGramMatrix`. -/
@[simp, grind =]
lemma rbfGramMatrix_apply (σ ℓ : ℝ) {ι : Type*} (y : ι → V) (i j : ι) :
    rbfGramMatrix σ ℓ y i j = rbfKernel σ ℓ (y i) (y j) := rfl

/-- Symmetry of the RBF Gram matrix: `K(Y, Y)ᵀ = K(Y, Y)`. -/
theorem rbfGramMatrix_isSymm (σ ℓ : ℝ) {ι : Type*} (y : ι → V) :
    (rbfGramMatrix σ ℓ y).IsSymm := by
  rw [Matrix.IsSymm, rbfGramMatrix_def, rbfCrossMatrix_transpose]

/-- Block partition identity assembling the joint Gram matrix on `Sum.elim yTest yObs`. -/
theorem fromBlocks_rbfCrossMatrix (σ ℓ : ℝ) {ι κ : Type*} (yTest : ι → V) (yObs : κ → V) :
    Matrix.fromBlocks (rbfGramMatrix σ ℓ yTest) (rbfCrossMatrix σ ℓ yTest yObs)
        (rbfCrossMatrix σ ℓ yObs yTest) (rbfGramMatrix σ ℓ yObs) =
      rbfGramMatrix σ ℓ (Sum.elim yTest yObs) := by
  ext (i | i) (j | j) <;> rfl

end RBFKernel

/-- **Positive semidefiniteness of the RBF Gram matrix**: for any real inner-product space `V`,
any hyperparameters `σ ℓ : ℝ`, and any node family `y : ι → V`, `rbfGramMatrix σ ℓ y` is
positive semidefinite (even at `ℓ = 0` or `σ = 0`). -/
theorem posSemidef_rbfGramMatrix (σ ℓ : ℝ) {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (y : ι → V) :
    (rbfGramMatrix σ ℓ y).PosSemidef := by
  have hbase : (Matrix.of fun i j : ι ↦
      Real.exp (-((2 * ℓ ^ 2)⁻¹ * ‖y i - y j‖ ^ 2))).PosSemidef :=
    Matrix.posSemidef_rexp_neg_mul_sq_norm_comp y (by positivity)
  have heq : rbfGramMatrix σ ℓ y =
      σ ^ 2 • Matrix.of fun i j : ι ↦ Real.exp (-((2 * ℓ ^ 2)⁻¹ * ‖y i - y j‖ ^ 2)) := by
    ext i j
    simp only [rbfGramMatrix_apply, rbfKernel_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, div_eq_mul_inv, mul_comm (‖y i - y j‖ ^ 2)]
  rw [heq]
  exact hbase.smul (sq_nonneg σ)

/-- The RBF kernel `rbfKernel σ ℓ` is a positive-semidefinite covariance kernel on any real
inner-product space `V`. -/
theorem isCovarianceKernel_rbfKernel (σ ℓ : ℝ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ProbabilityTheory.IsCovarianceKernel (rbfKernel σ ℓ : V → V → ℝ) := fun I ↦ by
  simpa only [rbfGramMatrix_def, rbfCrossMatrix_def] using
    posSemidef_rbfGramMatrix σ ℓ (fun i : I ↦ i.1)

section RBFGaussianProcess

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Canonical Gaussian process probability measure on `V → ℝ` with mean function `m` and RBF
covariance kernel `rbfKernel σ ℓ`, constructed via `ProbabilityTheory.gaussianProcessLaw`. -/
noncomputable def rbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) : Measure (V → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw m (rbfKernel σ ℓ) (isCovarianceKernel_rbfKernel σ ℓ V)

/-- Definitional unfolding of `rbfProcessLaw`. -/
lemma rbfProcessLaw_def (σ ℓ : ℝ) (m : V → ℝ) :
    rbfProcessLaw σ ℓ m =
      ProbabilityTheory.gaussianProcessLaw m (rbfKernel σ ℓ)
        (isCovarianceKernel_rbfKernel σ ℓ V) := rfl

/-- `rbfProcessLaw σ ℓ m` is a probability measure on `V → ℝ`. -/
instance instIsProbabilityMeasureRbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) :
    IsProbabilityMeasure (rbfProcessLaw σ ℓ m) := by
  rw [rbfProcessLaw_def]
  infer_instance

/-- Pushing `rbfProcessLaw σ ℓ m` forward along `I.restrict` recovers the finite-dimensional
Gaussian marginal on `I → ℝ`. -/
theorem map_restrict_rbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) (I : Finset V) :
    (rbfProcessLaw σ ℓ m).map I.restrict =
      ProbabilityTheory.gaussianProjectiveFamily m (rbfKernel σ ℓ) I := by
  rw [rbfProcessLaw_def, ProbabilityTheory.map_restrict_gaussianProcessLaw]

/-- Coordinate evaluation `(y, ω) ↦ ω y` under `rbfProcessLaw σ ℓ m` is a Gaussian process. -/
theorem isGaussianProcess_eval_rbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) :
    IsGaussianProcess (fun y (ω : V → ℝ) ↦ ω y) (rbfProcessLaw σ ℓ m) :=
  ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw m (rbfKernel σ ℓ)
    (isCovarianceKernel_rbfKernel σ ℓ V)

/-- Coordinate evaluation `ω ↦ ω y` under `rbfProcessLaw σ ℓ m` has univariate Gaussian law
`gaussianReal (m y) (σ ^ 2).toNNReal`. -/
theorem hasLaw_eval_rbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) (y : V) :
    HasLaw (fun ω : V → ℝ ↦ ω y) (gaussianReal (m y) (σ ^ 2).toNNReal)
      (rbfProcessLaw σ ℓ m) := by
  rw [rbfProcessLaw_def]
  simpa only [rbfKernel_self] using
    ProbabilityTheory.hasLaw_eval_gaussianProcessLaw m (rbfKernel σ ℓ)
      (isCovarianceKernel_rbfKernel σ ℓ V) y

/-- One-dimensional marginal pushforward of `rbfProcessLaw σ ℓ m` at `y`. -/
theorem map_eval_rbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) (y : V) :
    (rbfProcessLaw σ ℓ m).map (fun ω : V → ℝ ↦ ω y) = gaussianReal (m y) (σ ^ 2).toNNReal :=
  (hasLaw_eval_rbfProcessLaw σ ℓ m y).map_eq

/-- Expectation of `ω y` under `rbfProcessLaw σ ℓ m` equals `m y`. -/
theorem integral_eval_rbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) (y : V) :
    ∫ ω, ω y ∂rbfProcessLaw σ ℓ m = m y :=
  ProbabilityTheory.integral_eval_gaussianProcessLaw m (rbfKernel σ ℓ)
    (isCovarianceKernel_rbfKernel σ ℓ V) y

/-- Covariance between `ω y` and `ω y'` under `rbfProcessLaw σ ℓ m` equals `rbfKernel σ ℓ y y'`.
-/
theorem covariance_eval_rbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) (y y' : V) :
    cov[fun ω ↦ ω y, fun ω ↦ ω y'; rbfProcessLaw σ ℓ m] = rbfKernel σ ℓ y y' :=
  ProbabilityTheory.covariance_eval_gaussianProcessLaw m (rbfKernel σ ℓ)
    (isCovarianceKernel_rbfKernel σ ℓ V) y y'

/-- Variance of `ω y` under `rbfProcessLaw σ ℓ m` equals `σ ^ 2`. -/
theorem variance_eval_rbfProcessLaw (σ ℓ : ℝ) (m : V → ℝ) (y : V) :
    Var[fun ω ↦ ω y; rbfProcessLaw σ ℓ m] = σ ^ 2 := by
  rw [rbfProcessLaw_def]
  simpa only [rbfKernel_self] using
    ProbabilityTheory.variance_eval_gaussianProcessLaw m (rbfKernel σ ℓ)
      (isCovarianceKernel_rbfKernel σ ℓ V) y

/-- Any measurable Gaussian process with mean `m` and RBF covariance `rbfKernel σ ℓ` has path
law equal to `rbfProcessLaw σ ℓ m`. -/
theorem map_eq_rbfProcessLaw_of_isGaussianProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : V → Ω → ℝ} (hX_meas : ∀ y, Measurable (X y))
    (hX : IsGaussianProcess X P) (σ ℓ : ℝ) (m : V → ℝ)
    (hm : ∀ y, ∫ ω, X y ω ∂P = m y)
    (hcov : ∀ y y', cov[X y, X y'; P] = rbfKernel σ ℓ y y') :
    P.map (fun ω y ↦ X y ω) = rbfProcessLaw σ ℓ m := by
  obtain ⟨hK, hpath⟩ :=
    ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess hX_meas hX hm hcov
  rw [hpath, rbfProcessLaw_def]

end RBFGaussianProcess

/-! ### 2. Strict Positive Definiteness of Non-Coincident RBF Gram Matrices -/

section StrictPositiveDefiniteness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma integrable_complex_exp_inner {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (a : W) :
    Integrable (fun ξ : W ↦ Complex.exp (⟪ξ, a⟫ * Complex.I))
      (ProbabilityTheory.stdGaussian W) := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ξ ↦ ?_)
  · exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  · rw [Complex.norm_exp_ofReal_mul_I]

private lemma complex_exp_sum_sq_integral_eq {ι W : Type*} [Fintype ι]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (v : ι → ℝ) (w : ι → W) (t : ℝ) :
    ∫ ξ : W, ‖∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t • w i⟫ * Complex.I)‖ ^ 2
        ∂(ProbabilityTheory.stdGaussian W) =
      ∑ i : ι, ∑ j : ι, v i * v j * Real.exp (-t ^ 2 * ‖w i - w j‖ ^ 2 / 2) := by
  let μ := ProbabilityTheory.stdGaussian W
  let f : W → ℂ := fun ξ ↦ ∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t • w i⟫ * Complex.I)
  have hnorm_sq : ∀ ξ : W,
      ((‖f ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι,
          ((v i * v j : ℝ) : ℂ) * Complex.exp (⟪ξ, t • (w i - w j)⟫ * Complex.I) := by
    intro ξ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : starRingEnd ℂ (f ξ) =
        ∑ j : ι, (v j : ℂ) * Complex.exp (-(⟪ξ, t • w j⟫ * Complex.I)) := by
      simp only [f, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, mul_neg]
    rw [hconj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (⟪ξ, t • w i⟫ * Complex.I) *
          Complex.exp (-(⟪ξ, t • w j⟫ * Complex.I)) =
        Complex.exp (⟪ξ, t • (w i - w j)⟫ * Complex.I) := by
      rw [← Complex.exp_add, smul_sub, inner_sub_right, Complex.ofReal_sub]
      congr 1; ring
    rw [mul_mul_mul_comm, hexp, Complex.ofReal_mul]
  have hint_prod : ∀ i j : ι,
      Integrable (fun ξ : W ↦
        ((v i * v j : ℝ) : ℂ) * Complex.exp (⟪ξ, t • (w i - w j)⟫ * Complex.I)) μ :=
    fun i j ↦ (integrable_complex_exp_inner _).const_mul _
  have h_eq_c :
      ((∫ ξ : W, ‖f ξ‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∑ i : ι, ∑ j : ι,
          ((v i * v j * Real.exp (-t ^ 2 * ‖w i - w j‖ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hnorm_sq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← charFun_apply, ProbabilityTheory.charFun_stdGaussian, norm_smul,
      Real.norm_eq_abs]
    simp only [← Complex.ofReal_pow, mul_pow, sq_abs, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    congr 2; ring
  simp_rw [← Complex.ofReal_sum] at h_eq_c
  exact Complex.ofReal_injective h_eq_c

private theorem posDef_rbfGramMatrix_fintype {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι : Type*} [Finite ι] {y : ι → V} (hy : Function.Injective y) :
    (rbfGramMatrix σ ℓ y).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  have hpsd := posSemidef_rbfGramMatrix σ ℓ y
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  have hnn : 0 ≤ star v ⬝ᵥ (rbfGramMatrix σ ℓ y *ᵥ v) := hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne' hnn fun hzero ↦ hv ?_
  let c : ℝ := (2 * ℓ ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hquad_zero :
      ∑ i : ι, ∑ j : ι, v i * v j * Real.exp (-(c * ‖y i - y j‖ ^ 2)) = 0 := by
    have hfac : star v ⬝ᵥ (rbfGramMatrix σ ℓ y *ᵥ v) =
        σ ^ 2 * ∑ i : ι, ∑ j : ι, v i * v j * Real.exp (-(c * ‖y i - y j‖ ^ 2)) := by
      simp only [dotProduct, Matrix.mulVec, rbfGramMatrix_apply, rbfKernel_apply, star_trivial,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c, div_eq_mul_inv, mul_comm (‖y i - y j‖ ^ 2)]
      ring
    rw [hfac] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hσ2_pos.ne'
  let W := Submodule.span ℝ (Set.range y)
  have hW_fin : FiniteDimensional ℝ W := .span_of_finite ℝ (Set.finite_range y)
  let _mW : MeasurableSpace W := borel W
  have hW_borel : BorelSpace W := ⟨rfl⟩
  let w : ι → W := fun i ↦ ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hnorm_w : ∀ i j : ι, ‖w i - w j‖ = ‖y i - y j‖ := fun i j ↦ rfl
  let μ := ProbabilityTheory.stdGaussian W
  let t₀ : ℝ := Real.sqrt (2 * c)
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (by positivity)
  have ht₀_sq : t₀ ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
  let g : W → ℝ := fun ξ ↦ ‖∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t₀ • w i⟫ * Complex.I)‖ ^ 2
  have hg_int_val : ∫ ξ : W, g ξ ∂μ = 0 := by
    rw [complex_exp_sum_sq_integral_eq]
    convert hquad_zero using 2 with i _ j _
    simp_rw [hnorm_w, ht₀_sq]
    ring_nf
  have hg_cont : Continuous g := by fun_prop
  have hg_bound : ∀ ξ : W, ‖g ξ‖ ≤ (∑ i : ι, |v i|) ^ 2 := fun ξ ↦ by
    have hnorm_sum :
        ‖∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t₀ • w i⟫ * Complex.I)‖ ≤
          ∑ i : ι, |v i| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable ((∑ i : ι, |v i|) ^ 2)
      (ae_of_all _ hg_bound)
  have hg_ae : g =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).mp hg_int_val
  have hf_zero_t₀ : ∀ ξ : W,
      ∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t₀ • w i⟫ * Complex.I) = 0 := by
    intro ξ
    by_contra hne
    have hpos : 0 < g ξ := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hopen : IsOpen {η : W | 0 < g η} := isOpen_lt continuous_const hg_cont
    have hμ_pos : 0 < μ {η : W | 0 < g η} :=
      (Measure.mem_support_iff_forall ξ).mp
        (by rw [TauCeti.Probability.support_stdGaussian]; trivial) _ (hopen.mem_nhds hpos)
    have hμ_zero : μ {η : W | 0 < g η} = 0 :=
      measure_mono_null (fun η (hη : 0 < g η) ↦ ne_of_gt hη) (ae_iff.mp hg_ae)
    exact hμ_pos.ne' hμ_zero
  have hf_zero : ∀ (t : ℝ) (ξ : W),
      ∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t • w i⟫ * Complex.I) = 0 := by
    intro t ξ
    convert hf_zero_t₀ ((t / t₀) • ξ) using 3 with i _
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      ← mul_assoc, div_mul_cancel₀ _ ht₀_pos.ne']
  ext i₀
  have hchar : ∀ t : ℝ,
      ∑ i : ι, v i * Real.exp (-t ^ 2 * ‖y i - y i₀‖ ^ 2 / 2) = 0 := by
    intro t
    have hint_term : ∀ i : ι,
        Integrable (fun ξ : W ↦
          (v i : ℂ) * Complex.exp (⟪ξ, t • (w i - w i₀)⟫ * Complex.I)) μ :=
      fun i ↦ (integrable_complex_exp_inner _).const_mul _
    have hrewrite : ∀ ξ : W,
        Complex.exp (-(⟪ξ, t • w i₀⟫ * Complex.I)) *
            (∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t • w i⟫ * Complex.I)) =
          ∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t • (w i - w i₀)⟫ * Complex.I) := by
      intro ξ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_left_comm, ← Complex.exp_add, smul_sub, inner_sub_right, Complex.ofReal_sub]
      congr 2; ring
    have hint_zero :
        ∫ ξ : W, ∑ i : ι, (v i : ℂ) * Complex.exp (⟪ξ, t • (w i - w i₀)⟫ * Complex.I) ∂μ = 0 := by
      simp_rw [← hrewrite, hf_zero t _, mul_zero, integral_zero]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_term i] at hint_zero
    have h_eval : ∀ i : ι,
        ∫ ξ : W, (v i : ℂ) * Complex.exp (⟪ξ, t • (w i - w i₀)⟫ * Complex.I) ∂μ =
          ((v i * Real.exp (-t ^ 2 * ‖y i - y i₀‖ ^ 2 / 2) : ℝ) : ℂ) := by
      intro i
      rw [integral_const_mul, ← charFun_apply, ProbabilityTheory.charFun_stdGaussian, norm_smul,
        Real.norm_eq_abs, hnorm_w]
      simp only [← Complex.ofReal_pow, mul_pow, sq_abs, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      congr 2; ring
    simp_rw [h_eval, ← Complex.ofReal_sum] at hint_zero
    exact Complex.ofReal_injective hint_zero
  have htend :
      Tendsto (fun t : ℝ ↦ ∑ i : ι, v i * Real.exp (-t ^ 2 * ‖y i - y i₀‖ ^ 2 / 2))
        atTop (𝓝 (∑ i : ι, if i = i₀ then v i₀ else 0)) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp only [hi, ↓reduceIte]
      have hdist_pos : 0 < ‖y i - y i₀‖ ^ 2 / 2 :=
        half_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.ne hi))))
      have harg_bot : Tendsto (fun t : ℝ ↦ -t ^ 2 * ‖y i - y i₀‖ ^ 2 / 2) atTop atBot := by
        have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num)
        have hmul : Tendsto (fun t : ℝ ↦ t ^ 2 * (‖y i - y i₀‖ ^ 2 / 2)) atTop atTop :=
          hsq.atTop_mul_const hdist_pos
        convert tendsto_neg_atTop_atBot.comp hmul using 1
        funext t
        dsimp only [Function.comp_def]
        ring
      simpa using (Real.tendsto_exp_atBot.comp harg_bot).const_mul (v i)
  have htend_zero :
      Tendsto (fun t : ℝ ↦ ∑ i : ι, v i * Real.exp (-t ^ 2 * ‖y i - y i₀‖ ^ 2 / 2))
        atTop (𝓝 0) := by
    simpa only [hchar] using tendsto_const_nhds
  have hsum_eq : ∑ i : ι, (if i = i₀ then v i₀ else 0) = v i₀ := by simp
  exact hsum_eq.symm.trans (tendsto_nhds_unique htend htend_zero)

/-- **Strict positive definiteness of non-coincident RBF Gram matrices**: if `σ ≠ 0`, `ℓ ≠ 0`, and
the input points `y : ι → V` in a real inner-product space `V` are pairwise distinct
(`Function.Injective y`), then `rbfGramMatrix σ ℓ y` is strictly positive definite. -/
theorem posDef_rbfGramMatrix {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι : Type*} {y : ι → V} (hy : Function.Injective y) :
    (rbfGramMatrix σ ℓ y).PosDef := by
  refine ⟨(posSemidef_rbfGramMatrix σ ℓ y).isHermitian, fun x hx ↦ ?_⟩
  let yS : x.support → V := fun i ↦ y i.1
  have hyS : Function.Injective yS := hy.comp Subtype.val_injective
  have hpdS := posDef_rbfGramMatrix_fintype hσ hℓ hyS
  let xS : x.support → ℝ := fun i ↦ x i.1
  have hxS : xS ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
    intro h0
    exact (Finsupp.mem_support_iff.mp hi₀) (congrFun h0 ⟨i₀, hi₀⟩)
  have hpos := hpdS.dotProduct_mulVec_pos hxS
  have hsum_eq :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * rbfGramMatrix σ ℓ y i j * xj) =
        star xS ⬝ᵥ (rbfGramMatrix σ ℓ yS *ᵥ xS) := by
    simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    rw [← Finset.sum_coe_sort x.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort x.support]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [xS, yS, rbfGramMatrix_apply]
    ring
  rw [hsum_eq]
  exact hpos

/-- Invertibility of non-coincident RBF Gram matrices for `σ ≠ 0` and `ℓ ≠ 0`. -/
theorem isUnit_rbfGramMatrix {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → V} (hy : Function.Injective y) :
    IsUnit (rbfGramMatrix σ ℓ y) :=
  (posDef_rbfGramMatrix hσ hℓ hy).isUnit

/-- Determinant positivity of non-coincident RBF Gram matrices for `σ ≠ 0` and `ℓ ≠ 0`. -/
theorem det_pos_rbfGramMatrix {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → V} (hy : Function.Injective y) :
    0 < (rbfGramMatrix σ ℓ y).det :=
  (posDef_rbfGramMatrix hσ hℓ hy).det_pos

/-- **Negative witness (coincident points)**: whenever two distinct indices map to the same point
(`y i = y j` with `i ≠ j`), the RBF Gram matrix fails strict positive definiteness. -/
theorem not_posDef_rbfGramMatrix_of_eq (σ ℓ : ℝ) {ι V' : Type*} [NormedAddCommGroup V']
    (y : ι → V') {i j : ι} (hij : i ≠ j) (hy : y i = y j) :
    ¬ (rbfGramMatrix σ ℓ y).PosDef := by
  classical
  intro hpd
  by_cases hσ : σ = 0
  · subst hσ
    have hpos := hpd.2 (x := Finsupp.single i (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
    simp [rbfGramMatrix_apply] at hpos
  · have hσ2 : 0 < (σ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hσ)
    have hscaled : ((σ ^ 2)⁻¹ • rbfGramMatrix σ ℓ y).PosDef := hpd.smul hσ2
    have heq : (σ ^ 2)⁻¹ • rbfGramMatrix σ ℓ y =
        Matrix.of fun a b : ι ↦ Real.exp (-((2 * ℓ ^ 2)⁻¹ * ‖y a - y b‖ ^ 2)) := by
      ext a b
      simp [rbfGramMatrix_apply, rbfKernel_apply, div_eq_mul_inv, mul_comm (‖y a - y b‖ ^ 2),
        ← mul_assoc, inv_mul_cancel₀ (sq_pos_of_ne_zero hσ).ne']
    rw [heq] at hscaled
    exact Matrix.not_posDef_rexp_neg_mul_sq_norm_of_eq y hij hy ((2 * ℓ ^ 2)⁻¹) hscaled

/-- **Negative witness (`σ = 0`)**: on any nonempty index set, the zero-amplitude RBF Gram matrix
is not strictly positive definite. -/
theorem not_posDef_rbfGramMatrix_of_sigma_zero (ℓ : ℝ) {ι V' : Type*} [NormedAddCommGroup V']
    [Nonempty ι] (y : ι → V') :
    ¬ (rbfGramMatrix 0 ℓ y).PosDef := by
  classical
  intro hpd
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpos := hpd.2 (x := Finsupp.single i₀ (1 : ℝ)) (Finsupp.single_ne_zero.mpr one_ne_zero)
  simp [rbfGramMatrix_apply] at hpos

/-- **Negative witness (`ℓ = 0`)**: on any index set with at least two elements, the degenerate
zero-lengthscale RBF Gram matrix is not strictly positive definite. -/
theorem not_posDef_rbfGramMatrix_of_ell_zero (σ : ℝ) {ι V' : Type*} [NormedAddCommGroup V']
    [Nontrivial ι] (y : ι → V') :
    ¬ (rbfGramMatrix σ 0 y).PosDef := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have heq : rbfGramMatrix σ 0 y = rbfGramMatrix σ 1 (fun _ : ι ↦ (0 : V')) := by
    ext a b
    simp [rbfGramMatrix_apply]
  rw [heq]
  exact not_posDef_rbfGramMatrix_of_eq σ 1 (fun _ : ι ↦ (0 : V')) hij rfl

end StrictPositiveDefiniteness

/-! ### 3. Noise-Free GP Posterior Mean, Covariance, Schur Positivity, and Conditional Law -/

section GPPosteriorDefinitions

variable {V : Type*} [NormedAddCommGroup V]

/-- Noise-free Gaussian process posterior mean vector
$\mu = K(Y^*, Y) K(Y, Y)^{-1} u$ at test inputs `yTest : ι → V` given observations
`(yObs, uObs)`. -/
noncomputable def gpPosteriorMean (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) (uObs : κ → ℝ) : ι → ℝ :=
  rbfCrossMatrix σ ℓ yTest yObs *ᵥ ((rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ uObs)

/-- Definitional unfolding of `gpPosteriorMean`. -/
lemma gpPosteriorMean_def (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) (uObs : κ → ℝ) :
    gpPosteriorMean σ ℓ yTest yObs uObs =
      rbfCrossMatrix σ ℓ yTest yObs *ᵥ ((rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ uObs) := rfl

/-- Coordinatewise evaluation of `gpPosteriorMean`. -/
@[simp, grind =]
lemma gpPosteriorMean_apply (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) (uObs : κ → ℝ) (i : ι) :
    gpPosteriorMean σ ℓ yTest yObs uObs i =
      (rbfCrossMatrix σ ℓ yTest yObs *ᵥ ((rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ uObs)) i := rfl

/-- At zero observed values `uObs = 0`, the posterior mean vanishes identically. -/
@[simp, grind =]
lemma gpPosteriorMean_zero_obs (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) :
    gpPosteriorMean σ ℓ yTest yObs 0 = 0 := by
  simp [gpPosteriorMean_def]

/-- Noise-free Gaussian process posterior covariance matrix
$\Sigma = K(Y^*, Y^*) - K(Y^*, Y) K(Y, Y)^{-1} K(Y, Y^*)$ at test inputs `yTest : ι → V` given
observed inputs `yObs : κ → V`. -/
noncomputable def gpPosteriorCov (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) : Matrix ι ι ℝ :=
  rbfGramMatrix σ ℓ yTest -
    rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹ * rbfCrossMatrix σ ℓ yObs yTest

/-- Definitional unfolding of `gpPosteriorCov`. -/
lemma gpPosteriorCov_def (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) :
    gpPosteriorCov σ ℓ yTest yObs =
      rbfGramMatrix σ ℓ yTest -
        rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹ *
          rbfCrossMatrix σ ℓ yObs yTest := rfl

/-- Entrywise evaluation of `gpPosteriorCov`. -/
@[simp, grind =]
lemma gpPosteriorCov_apply (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) (i j : ι) :
    gpPosteriorCov σ ℓ yTest yObs i j =
      rbfKernel σ ℓ (yTest i) (yTest j) -
        (rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹ *
          rbfCrossMatrix σ ℓ yObs yTest) i j := rfl

/-- Symmetry of the GP posterior covariance matrix `gpPosteriorCov`. -/
theorem gpPosteriorCov_isSymm (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) :
    (gpPosteriorCov σ ℓ yTest yObs).IsSymm := by
  rw [gpPosteriorCov_def, Matrix.IsSymm, Matrix.transpose_sub,
    (rbfGramMatrix_isSymm σ ℓ yTest).eq, Matrix.transpose_mul, Matrix.transpose_mul,
    rbfCrossMatrix_transpose, rbfCrossMatrix_transpose, Matrix.transpose_nonsing_inv,
    (rbfGramMatrix_isSymm σ ℓ yObs).eq, Matrix.mul_assoc]

/-- Pointwise noise-free GP posterior mean at a single test point `yStar : V`. -/
noncomputable def gpPosteriorMeanPt (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (uObs : κ → ℝ) (yStar : V) : ℝ :=
  (fun j ↦ rbfKernel σ ℓ yStar (yObs j)) ⬝ᵥ ((rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ uObs)

/-- Definitional unfolding of `gpPosteriorMeanPt`. -/
lemma gpPosteriorMeanPt_def (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (uObs : κ → ℝ) (yStar : V) :
    gpPosteriorMeanPt σ ℓ yObs uObs yStar =
      (fun j ↦ rbfKernel σ ℓ yStar (yObs j)) ⬝ᵥ ((rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ uObs) := rfl

/-- At zero observed values `uObs = 0`, the pointwise posterior mean vanishes. -/
@[simp, grind =]
lemma gpPosteriorMeanPt_zero_obs (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (yStar : V) :
    gpPosteriorMeanPt σ ℓ yObs 0 yStar = 0 := by
  simp [gpPosteriorMeanPt_def]

/-- Coordinate `i` of `gpPosteriorMean` equals `gpPosteriorMeanPt` evaluated at `yTest i`. -/
theorem gpPosteriorMean_eq_gpPosteriorMeanPt (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) (uObs : κ → ℝ) (i : ι) :
    gpPosteriorMean σ ℓ yTest yObs uObs i = gpPosteriorMeanPt σ ℓ yObs uObs (yTest i) := by
  rfl

/-- Single-point specialization of `gpPosteriorMean` at `Fin 1`. -/
theorem gpPosteriorMean_finOne (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (uObs : κ → ℝ) (yStar : V) :
    gpPosteriorMean σ ℓ (fun _ : Fin 1 ↦ yStar) yObs uObs 0 =
      gpPosteriorMeanPt σ ℓ yObs uObs yStar :=
  rfl

/-- Pointwise noise-free GP posterior variance at a single test point `yStar : V`. -/
noncomputable def gpPosteriorVar (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (yStar : V) : ℝ :=
  σ ^ 2 -
    (fun j ↦ rbfKernel σ ℓ yStar (yObs j)) ⬝ᵥ
      ((rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ (fun j ↦ rbfKernel σ ℓ yStar (yObs j)))

/-- Definitional unfolding of `gpPosteriorVar`. -/
lemma gpPosteriorVar_def (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (yStar : V) :
    gpPosteriorVar σ ℓ yObs yStar =
      σ ^ 2 -
        (fun j ↦ rbfKernel σ ℓ yStar (yObs j)) ⬝ᵥ
          ((rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ (fun j ↦ rbfKernel σ ℓ yStar (yObs j))) := rfl

/-- At `σ = 0`, the pointwise posterior variance vanishes identically. -/
@[simp, grind =]
lemma gpPosteriorVar_zero_sigma (ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (yStar : V) :
    gpPosteriorVar 0 ℓ yObs yStar = 0 := by
  simp [gpPosteriorVar_def]

/-- Diagonal entry `(i, i)` of `gpPosteriorCov` equals `gpPosteriorVar` at `yTest i`. -/
theorem gpPosteriorCov_diag_eq_gpPosteriorVar (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] (yTest : ι → V) (yObs : κ → V) (i : ι) :
    gpPosteriorCov σ ℓ yTest yObs i i = gpPosteriorVar σ ℓ yObs (yTest i) := by
  rw [gpPosteriorCov_apply, rbfKernel_self, gpPosteriorVar_def, Matrix.mul_assoc]
  congr 1
  simp only [Matrix.mul_apply, rbfCrossMatrix_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rbfKernel_symm σ ℓ (yObs k) (yTest i)]

/-- Single-point specialization of `gpPosteriorCov` at `Fin 1`. -/
theorem gpPosteriorVar_finOne (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (yStar : V) :
    gpPosteriorCov σ ℓ (fun _ : Fin 1 ↦ yStar) yObs 0 0 = gpPosteriorVar σ ℓ yObs yStar :=
  gpPosteriorCov_diag_eq_gpPosteriorVar σ ℓ _ yObs 0

private lemma submatrix_inl_inl_rbfGramMatrix (σ ℓ : ℝ) {ι κ : Type*}
    (yTest : ι → V) (yObs : κ → V) :
    (rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).submatrix Sum.inl Sum.inl =
      rbfGramMatrix σ ℓ yTest := rfl

private lemma submatrix_inl_inr_rbfGramMatrix (σ ℓ : ℝ) {ι κ : Type*}
    (yTest : ι → V) (yObs : κ → V) :
    (rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).submatrix Sum.inl Sum.inr =
      rbfCrossMatrix σ ℓ yTest yObs := rfl

private lemma submatrix_inr_inl_rbfGramMatrix (σ ℓ : ℝ) {ι κ : Type*}
    (yTest : ι → V) (yObs : κ → V) :
    (rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).submatrix Sum.inr Sum.inl =
      rbfCrossMatrix σ ℓ yObs yTest := rfl

private lemma submatrix_inr_inr_rbfGramMatrix (σ ℓ : ℝ) {ι κ : Type*}
    (yTest : ι → V) (yObs : κ → V) :
    (rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).submatrix Sum.inr Sum.inr =
      rbfGramMatrix σ ℓ yObs := rfl

/-- Maximum a posteriori (MAP) property of the posterior mean: when `0 < gpPosteriorVar`, the
pointwise posterior Gaussian density is uniquely maximized at `gpPosteriorMeanPt`. -/
theorem gpPosteriorDensity_le_mean {σ ℓ : ℝ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {yObs : κ → V} {uObs : κ → ℝ} {yStar : V}
    (hvar : 0 < gpPosteriorVar σ ℓ yObs yStar) (u : ℝ) :
    ProbabilityTheory.gaussianPDFReal (gpPosteriorMeanPt σ ℓ yObs uObs yStar)
        (gpPosteriorVar σ ℓ yObs yStar).toNNReal u ≤
      ProbabilityTheory.gaussianPDFReal (gpPosteriorMeanPt σ ℓ yObs uObs yStar)
        (gpPosteriorVar σ ℓ yObs yStar).toNNReal (gpPosteriorMeanPt σ ℓ yObs uObs yStar) := by
  have hv_pos : (0 : ℝ) < (gpPosteriorVar σ ℓ yObs yStar).toNNReal := by simpa using hvar
  simp only [ProbabilityTheory.gaussianPDFReal_def, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private lemma rbfGramMatrix_smul_one (σ ℓ : ℝ) {κ : Type*} (yObs : κ → V) :
    rbfGramMatrix σ ℓ yObs = σ ^ 2 • rbfGramMatrix 1 ℓ yObs := by
  ext i j
  simp [rbfGramMatrix_apply, rbfKernel_apply]

private lemma inv_smul_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix κ κ ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hdet : IsUnit A.det
  · have hcA : IsUnit (c • A).det := by
      rw [Matrix.det_smul]
      exact (pow_ne_zero _ hc).isUnit.mul hdet
    have hmul : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_nonsing_inv _ hdet]
    exact Matrix.inv_eq_right_inv hmul
  · have hcA : ¬ IsUnit (c • A).det := by
      simpa [isUnit_iff_ne_zero, Matrix.det_smul, hc] using hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hcA, smul_zero]

/-- Bridge to simple kriging predictive mean: when `σ ≠ 0`, `gpPosteriorMeanPt` coincides with
`ProbabilityTheory.simpleKrigingMean` on the unit-diagonal RBF correlation matrix
`rbfGramMatrix 1 ℓ yObs` with prior mean `0`. -/
theorem gpPosteriorMeanPt_eq_simpleKrigingMean {σ : ℝ} (hσ : σ ≠ 0) (ℓ : ℝ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (yObs : κ → V) (uObs : κ → ℝ) (yStar : V) :
    gpPosteriorMeanPt σ ℓ yObs uObs yStar =
      ProbabilityTheory.simpleKrigingMean (rbfGramMatrix 1 ℓ yObs)
        (fun j ↦ rbfKernel 1 ℓ yStar (yObs j)) uObs 0 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hsymm : ((rbfGramMatrix 1 ℓ yObs)⁻¹)ᵀ = (rbfGramMatrix 1 ℓ yObs)⁻¹ :=
    (rbfGramMatrix_isSymm 1 ℓ yObs).inv.eq
  have hdot :
      (fun j ↦ rbfKernel 1 ℓ yStar (yObs j)) ⬝ᵥ ((rbfGramMatrix 1 ℓ yObs)⁻¹ *ᵥ uObs) =
        uObs ⬝ᵥ ((rbfGramMatrix 1 ℓ yObs)⁻¹ *ᵥ (fun j ↦ rbfKernel 1 ℓ yStar (yObs j))) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
  have hv : (fun j ↦ rbfKernel σ ℓ yStar (yObs j)) =
      σ ^ 2 • fun j ↦ rbfKernel 1 ℓ yStar (yObs j) := by
    ext j
    simp [rbfKernel_apply]
  rw [gpPosteriorMeanPt_def, rbfGramMatrix_smul_one, inv_smul_matrix hσ2, hv,
    Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hσ2, one_mul, hdot, ProbabilityTheory.simpleKrigingMean_def]
  simp

/-- Bridge to simple kriging predictive variance: unconditionally for all `σ`, `ℓ`,
`gpPosteriorVar` coincides with `ProbabilityTheory.simpleKrigingVar` on the unit-diagonal RBF
correlation matrix `rbfGramMatrix 1 ℓ yObs` and variance scale `σ ^ 2`. -/
theorem gpPosteriorVar_eq_simpleKrigingVar (σ ℓ : ℝ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (yObs : κ → V) (yStar : V) :
    gpPosteriorVar σ ℓ yObs yStar =
      ProbabilityTheory.simpleKrigingVar (rbfGramMatrix 1 ℓ yObs)
        (fun j ↦ rbfKernel 1 ℓ yStar (yObs j)) (σ ^ 2) := by
  by_cases hσ : σ = 0
  · subst hσ
    simp
  · have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have hv : (fun j ↦ rbfKernel σ ℓ yStar (yObs j)) =
        σ ^ 2 • fun j ↦ rbfKernel 1 ℓ yStar (yObs j) := by
      ext j
      simp [rbfKernel_apply]
    rw [gpPosteriorVar_def, rbfGramMatrix_smul_one, inv_smul_matrix hσ2, hv,
      Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hσ2, one_mul,
      ProbabilityTheory.simpleKrigingVar_def]
    ring

end GPPosteriorDefinitions

section GPPosteriorProperties

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- When `σ ≠ 0`, `ℓ ≠ 0`, and `yObs` is injective, the GP posterior mean equals the conditional
Gaussian mean `EuclideanSpace.gaussianCondMean` of the zero-mean joint RBF Gram matrix. -/
theorem gpPosteriorMean_eq_gaussianCondMean {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) {yObs : κ → V} (hyObs : Function.Injective yObs) (uObs : κ → ℝ) :
    WithLp.toLp 2 (gpPosteriorMean σ ℓ yTest yObs uObs) =
      EuclideanSpace.gaussianCondMean (0 : EuclideanSpace ℝ (ι ⊕ κ))
        (rbfGramMatrix σ ℓ (Sum.elim yTest yObs)) (WithLp.toLp 2 uObs) := by
  have hS₂₂ : ((rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).submatrix Sum.inr Sum.inr).PosDef := by
    rw [submatrix_inr_inr_rbfGramMatrix]
    exact posDef_rbfGramMatrix hσ hℓ hyObs
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂]
  have hm1 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (ι ⊕ κ))).1 = 0 := by ext i; rfl
  have hm2 : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (ι ⊕ κ))).2 = 0 := by ext j; rfl
  rw [hm1, hm2, zero_add, sub_zero, submatrix_inl_inr_rbfGramMatrix,
    submatrix_inr_inr_rbfGramMatrix]
  ext i
  have happly : (((rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹).toEuclideanLin
      (WithLp.toLp 2 uObs)).ofLp) =
      (rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹) *ᵥ uObs := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2)
        (rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹) (WithLp.toLp 2 uObs)
  change gpPosteriorMean σ ℓ yTest yObs uObs i =
    (((rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹).toEuclideanLin
      (WithLp.toLp 2 uObs)).ofLp) i
  rw [happly, gpPosteriorMean_apply, ← Matrix.mulVec_mulVec]

/-- When `σ ≠ 0`, `ℓ ≠ 0`, and `yObs` is injective, the GP posterior covariance equals the
conditional Gaussian covariance `Matrix.gaussianCondCov` of the joint RBF Gram matrix. -/
theorem gpPosteriorCov_eq_gaussianCondCov {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) {yObs : κ → V} (hyObs : Function.Injective yObs) :
    gpPosteriorCov σ ℓ yTest yObs =
      (rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).gaussianCondCov := by
  have hS₂₂ : ((rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).submatrix Sum.inr Sum.inr).PosDef := by
    rw [submatrix_inr_inr_rbfGramMatrix]
    exact posDef_rbfGramMatrix hσ hℓ hyObs
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, submatrix_inl_inl_rbfGramMatrix,
    submatrix_inl_inr_rbfGramMatrix, submatrix_inr_inl_rbfGramMatrix,
    submatrix_inr_inr_rbfGramMatrix, gpPosteriorCov_def]

/-- Under the zero-mean canonical RBF Gaussian process `rbfProcessLaw σ ℓ 0`, the joint vector
`ω ↦ WithLp.toLp 2 (Sum.elim (fun i ↦ ω (yTest i)) (fun j ↦ ω (yObs j)))` has the exact
multivariate Gaussian law `multivariateGaussian 0 (rbfGramMatrix σ ℓ (Sum.elim yTest yObs))`. -/
theorem hasLaw_rbfJointGaussian_rbfProcessLaw (σ ℓ : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (yTest : ι → V) (yObs : κ → V) :
    HasLaw
      (fun ω : V → ℝ ↦ WithLp.toLp 2 (fun s : ι ⊕ κ ↦ ω (Sum.elim yTest yObs s)))
      (multivariateGaussian 0 (rbfGramMatrix σ ℓ (Sum.elim yTest yObs)))
      (rbfProcessLaw σ ℓ 0) := by
  classical
  let I : Finset V := Finset.univ.image (Sum.elim yTest yObs)
  let f : ι ⊕ κ → I := fun s ↦
    ⟨Sum.elim yTest yObs s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
  have hmeas : Measurable
      (fun ω : V → ℝ ↦ WithLp.toLp 2 (fun s : ι ⊕ κ ↦ ω (Sum.elim yTest yObs s))) :=
    (MeasurableEquiv.toLp 2 (ι ⊕ κ → ℝ)).measurable.comp
      (Measurable.of_eval fun s ↦ measurable_pi_apply (Sum.elim yTest yObs s))
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hcomp :
      (fun ω : V → ℝ ↦ WithLp.toLp 2 (fun s : ι ⊕ κ ↦ ω (Sum.elim yTest yObs s))) =
        (fun x : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (fun s : ι ⊕ κ ↦ x (f s))) ∘
          (WithLp.toLp 2 ∘ I.restrict) := by
    ext ω s
    rfl
  have htoLp : (WithLp.toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) =
      ⇑(MeasurableEquiv.toLp 2 (I → ℝ)) := rfl
  have hlawI :
      (rbfProcessLaw σ ℓ 0).map (WithLp.toLp 2 ∘ I.restrict) =
        multivariateGaussian 0 (Matrix.of fun a b : I ↦ rbfKernel σ ℓ a.1 b.1) := by
    rw [htoLp, ← Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
        (Finset.measurable_restrict I),
      map_restrict_rbfProcessLaw, ProbabilityTheory.gaussianProjectiveFamily_def,
      Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable (by fun_prop)]
    have hid : (⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘
        ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm) = id := by
      ext x; simp
    have hm0 : WithLp.toLp 2 (I.restrict (0 : V → ℝ)) = 0 := by ext a; rfl
    rw [hid, Measure.map_id, hm0]
  have hsub : (Matrix.of fun a b : I ↦ rbfKernel σ ℓ a.1 b.1).submatrix f f =
      rbfGramMatrix σ ℓ (Sum.elim yTest yObs) := by
    ext s₁ s₂
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hlawI,
    TauCeti.Probability.map_comp_multivariateGaussian 0
      (isCovarianceKernel_rbfKernel σ ℓ V I) f, hsub]
  congr 1

/-- Conditional distribution theorem for any jointly Gaussian vector `(uTest, uObs)` with zero-mean
RBF Gram covariance `rbfGramMatrix σ ℓ (Sum.elim yTest yObs)`: when `σ ≠ 0`, `ℓ ≠ 0`, and `yObs`
is injective, the regular conditional distribution of `uTest` given `uObs` equals almost
everywhere `multivariateGaussian (WithLp.toLp 2 (gpPosteriorMean σ ℓ yTest yObs x₂.ofLp))
(gpPosteriorCov σ ℓ yTest yObs)`. -/
theorem condDistrib_rbfJointGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (yTest : ι → V) {yObs : κ → V} (hyObs : Function.Injective yObs)
    (X : Ω → EuclideanSpace ℝ (ι ⊕ κ))
    (hX : HasLaw X (multivariateGaussian 0 (rbfGramMatrix σ ℓ (Sum.elim yTest yObs))) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
      fun x₂ ↦ multivariateGaussian
        (WithLp.toLp 2 (gpPosteriorMean σ ℓ yTest yObs x₂.ofLp))
        (gpPosteriorCov σ ℓ yTest yObs) := by
  filter_upwards [TauCeti.Probability.condDistrib_multivariateGaussian X 0 hX
    (posSemidef_rbfGramMatrix σ ℓ (Sum.elim yTest yObs))] with x₂ hx₂
  rw [hx₂, EuclideanSpace.gaussianCondKernel_apply,
    ← gpPosteriorCov_eq_gaussianCondCov hσ hℓ yTest hyObs,
    ← gpPosteriorMean_eq_gaussianCondMean hσ hℓ yTest hyObs x₂.ofLp]

/-- Conditional distribution of test evaluations given observed evaluations under the canonical
zero-mean RBF Gaussian process `rbfProcessLaw σ ℓ 0`. -/
theorem condDistrib_rbfProcessLaw {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (yTest : ι → V) {yObs : κ → V} (hyObs : Function.Injective yObs) :
    condDistrib
        (fun ω : V → ℝ ↦ WithLp.toLp 2 (fun i : ι ↦ ω (yTest i)))
        (fun ω : V → ℝ ↦ WithLp.toLp 2 (fun j : κ ↦ ω (yObs j)))
        (rbfProcessLaw σ ℓ 0) =ᵐ[
      (rbfProcessLaw σ ℓ 0).map
        (fun ω : V → ℝ ↦ WithLp.toLp 2 (fun j : κ ↦ ω (yObs j)))]
      fun x₂ ↦ multivariateGaussian
        (WithLp.toLp 2 (gpPosteriorMean σ ℓ yTest yObs x₂.ofLp))
        (gpPosteriorCov σ ℓ yTest yObs) := by
  let X : (V → ℝ) → EuclideanSpace ℝ (ι ⊕ κ) :=
    fun ω ↦ WithLp.toLp 2 (fun s : ι ⊕ κ ↦ ω (Sum.elim yTest yObs s))
  have h1 : (fun ω : V → ℝ ↦ (EuclideanSpace.sumEquivProd (X ω)).1) =
      fun ω ↦ WithLp.toLp 2 (fun i : ι ↦ ω (yTest i)) := by
    ext ω i; rfl
  have h2 : (fun ω : V → ℝ ↦ (EuclideanSpace.sumEquivProd (X ω)).2) =
      fun ω ↦ WithLp.toLp 2 (fun j : κ ↦ ω (yObs j)) := by
    ext ω j; rfl
  simpa only [h1, h2] using
    condDistrib_rbfJointGaussian hσ hℓ yTest hyObs X
      (hasLaw_rbfJointGaussian_rbfProcessLaw σ ℓ yTest yObs)

/-- Unconditional positive semidefiniteness of the GP posterior covariance matrix
`gpPosteriorCov σ ℓ yTest yObs` for all `σ`, `ℓ`, `yTest`, `yObs`. -/
theorem posSemidef_gpPosteriorCov (σ ℓ : ℝ) {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (yTest : ι → V) (yObs : κ → V) :
    (gpPosteriorCov σ ℓ yTest yObs).PosSemidef := by
  have hS := posSemidef_rbfGramMatrix σ ℓ (Sum.elim yTest yObs)
  have hS₂₂_psd : (rbfGramMatrix σ ℓ yObs).PosSemidef := posSemidef_rbfGramMatrix σ ℓ yObs
  by_cases hdet : (rbfGramMatrix σ ℓ yObs).det = 0
  · have hnot : ¬ IsUnit (rbfGramMatrix σ ℓ yObs).det := by simp [hdet]
    have hinv : (rbfGramMatrix σ ℓ yObs)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hnot
    rw [gpPosteriorCov_def, hinv, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
    exact posSemidef_rbfGramMatrix σ ℓ yTest
  · have hS₂₂ : ((rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).submatrix Sum.inr Sum.inr).PosDef := by
      rw [submatrix_inr_inr_rbfGramMatrix]
      exact hS₂₂_psd.posDef_iff_det_ne_zero.mpr hdet
    have hcov_eq : gpPosteriorCov σ ℓ yTest yObs =
        (rbfGramMatrix σ ℓ (Sum.elim yTest yObs)).gaussianCondCov := by
      rw [Matrix.gaussianCondCov_of_posDef hS₂₂, submatrix_inl_inl_rbfGramMatrix,
        submatrix_inl_inr_rbfGramMatrix, submatrix_inr_inl_rbfGramMatrix,
        submatrix_inr_inr_rbfGramMatrix, gpPosteriorCov_def]
    rw [hcov_eq]
    exact Matrix.PosSemidef.gaussianCondCov hS

/-- Strict positive definiteness of `gpPosteriorCov σ ℓ yTest yObs` whenever `σ ≠ 0`, `ℓ ≠ 0`,
and the combined family `Sum.elim yTest yObs` is injective. -/
theorem posDef_gpPosteriorCov {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {yTest : ι → V} {yObs : κ → V}
    (hSum : Function.Injective (Sum.elim yTest yObs)) :
    (gpPosteriorCov σ ℓ yTest yObs).PosDef := by
  have hyObs : Function.Injective yObs := hSum.comp Sum.inr_injective
  rw [gpPosteriorCov_eq_gaussianCondCov hσ hℓ yTest hyObs]
  exact Matrix.PosDef.gaussianCondCov (posDef_rbfGramMatrix hσ hℓ hSum)

/-- Unconditional Schur-complement nonnegativity of the pointwise posterior variance
`gpPosteriorVar σ ℓ yObs yStar` (via
`ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef` in the nonsingular branch). -/
theorem gpPosteriorVar_nonneg (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (yStar : V) :
    0 ≤ gpPosteriorVar σ ℓ yObs yStar := by
  have hS₂₂_psd : (rbfGramMatrix σ ℓ yObs).PosSemidef := posSemidef_rbfGramMatrix σ ℓ yObs
  by_cases hdet : (rbfGramMatrix σ ℓ yObs).det = 0
  · have hnot : ¬ IsUnit (rbfGramMatrix σ ℓ yObs).det := by simp [hdet]
    have hinv : (rbfGramMatrix σ ℓ yObs)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hnot
    rw [gpPosteriorVar_def, hinv, Matrix.zero_mulVec, dotProduct_zero, sub_zero]
    exact sq_nonneg σ
  · have hS₂₂ : (rbfGramMatrix σ ℓ yObs).PosDef :=
      hS₂₂_psd.posDef_iff_det_ne_zero.mpr hdet
    let ψ : κ → ℝ := fun j ↦ rbfKernel σ ℓ yStar (yObs j)
    have hblock_eq :
        Matrix.fromBlocks (rbfGramMatrix σ ℓ yObs) (Matrix.of fun i (_ : Fin 1) ↦ ψ i)
          (Matrix.of fun (_ : Fin 1) j ↦ ψ j) (Matrix.of fun (_ _ : Fin 1) ↦ σ ^ 2) =
          rbfGramMatrix σ ℓ (Sum.elim yObs (fun _ : Fin 1 ↦ yStar)) := by
      ext (i | i) (j | j)
      · rfl
      · exact rbfKernel_symm σ ℓ yStar (yObs i)
      · rfl
      · exact (rbfKernel_self σ ℓ yStar).symm
    have hblock :
        (Matrix.fromBlocks (rbfGramMatrix σ ℓ yObs) (Matrix.of fun i (_ : Fin 1) ↦ ψ i)
          (Matrix.of fun (_ : Fin 1) j ↦ ψ j)
          (Matrix.of fun (_ _ : Fin 1) ↦ σ ^ 2)).PosSemidef := by
      rw [hblock_eq]
      exact posSemidef_rbfGramMatrix σ ℓ _
    exact ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef hS₂₂ hblock

/-- Conditioning never increases variance: `gpPosteriorVar σ ℓ yObs yStar ≤ σ ^ 2`. -/
theorem gpPosteriorVar_le (σ ℓ : ℝ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (yObs : κ → V) (yStar : V) :
    gpPosteriorVar σ ℓ yObs yStar ≤ σ ^ 2 := by
  have hinv_psd : (rbfGramMatrix σ ℓ yObs)⁻¹.PosSemidef :=
    (posSemidef_rbfGramMatrix σ ℓ yObs).inv
  have hquad : 0 ≤ (fun j ↦ rbfKernel σ ℓ yStar (yObs j)) ⬝ᵥ
      ((rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ (fun j ↦ rbfKernel σ ℓ yStar (yObs j))) := by
    simpa only [star_trivial] using
      hinv_psd.dotProduct_mulVec_nonneg (fun j ↦ rbfKernel σ ℓ yStar (yObs j))
  rw [gpPosteriorVar_def]
  linarith

/-- Strict positivity of the posterior variance at any unobserved point `yStar ∉ Set.range yObs`,
when `σ ≠ 0`, `ℓ ≠ 0`, and `yObs` is injective. -/
theorem gpPosteriorVar_pos {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {yObs : κ → V} (hyObs : Function.Injective yObs)
    {yStar : V} (hyStar : yStar ∉ Set.range yObs) :
    0 < gpPosteriorVar σ ℓ yObs yStar := by
  have hSum : Function.Injective (Sum.elim (fun _ : Fin 1 ↦ yStar) yObs) := by
    rintro (a | a) (b | b) hab
    · simp [Fin.eq_zero]
    · exact absurd ⟨b, hab.symm⟩ hyStar
    · exact absurd ⟨a, hab⟩ hyStar
    · exact congrArg Sum.inr (hyObs hab)
  have hpd := posDef_gpPosteriorCov hσ hℓ hSum
  rw [← gpPosteriorVar_finOne]
  exact hpd.diag_pos

private lemma inv_mulVec_rbfCol_eq_single {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {yObs : κ → V} (hyObs : Function.Injective yObs)
    (j : κ) :
    (rbfGramMatrix σ ℓ yObs)⁻¹ *ᵥ (fun k ↦ rbfKernel σ ℓ (yObs j) (yObs k)) =
      Pi.single j 1 := by
  have hcol : (fun k ↦ rbfKernel σ ℓ (yObs j) (yObs k)) =
      rbfGramMatrix σ ℓ yObs *ᵥ Pi.single j 1 := by
    ext k
    simp [Matrix.mulVec_single, norm_sub_rev]
  rw [hcol, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (det_pos_rbfGramMatrix hσ hℓ hyObs).ne'.isUnit, Matrix.one_mulVec]

/-- Exact training-site interpolation for the pointwise GP posterior mean: when `σ ≠ 0`, `ℓ ≠ 0`,
and `yObs` is injective, `gpPosteriorMeanPt σ ℓ yObs uObs (yObs j) = uObs j`. -/
theorem gpPosteriorMeanPt_obs {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {yObs : κ → V} (hyObs : Function.Injective yObs)
    (uObs : κ → ℝ) (j : κ) :
    gpPosteriorMeanPt σ ℓ yObs uObs (yObs j) = uObs j := by
  have hsymm : ((rbfGramMatrix σ ℓ yObs)⁻¹)ᵀ = (rbfGramMatrix σ ℓ yObs)⁻¹ :=
    (rbfGramMatrix_isSymm σ ℓ yObs).inv.eq
  have hvec : (fun k ↦ rbfKernel σ ℓ (yObs j) (yObs k)) ᵥ* (rbfGramMatrix σ ℓ yObs)⁻¹ =
      Pi.single j 1 := by
    rw [← Matrix.mulVec_transpose, hsymm, inv_mulVec_rbfCol_eq_single hσ hℓ hyObs j]
  rw [gpPosteriorMeanPt_def, Matrix.dotProduct_mulVec, hvec, single_dotProduct, one_mul]

/-- Exact training-site interpolation for `gpPosteriorMean`: whenever `yTest i = yObs j`,
`gpPosteriorMean σ ℓ yTest yObs uObs i = uObs j`. -/
theorem gpPosteriorMean_obs {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι κ : Type*} [Fintype κ] [DecidableEq κ] (yTest : ι → V) {yObs : κ → V}
    (hyObs : Function.Injective yObs) (uObs : κ → ℝ) {i : ι} {j : κ}
    (hxy : yTest i = yObs j) :
    gpPosteriorMean σ ℓ yTest yObs uObs i = uObs j := by
  rw [gpPosteriorMean_eq_gpPosteriorMeanPt, hxy]
  exact gpPosteriorMeanPt_obs hσ hℓ hyObs uObs j

/-- Self-interpolation on the training set: `gpPosteriorMean σ ℓ yObs yObs uObs = uObs`. -/
theorem gpPosteriorMean_self_obs {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {yObs : κ → V} (hyObs : Function.Injective yObs)
    (uObs : κ → ℝ) :
    gpPosteriorMean σ ℓ yObs yObs uObs = uObs :=
  funext fun j ↦ gpPosteriorMean_obs hσ hℓ yObs hyObs uObs (j := j) rfl

/-- Exact vanishing of the pointwise GP posterior variance at every observed site `yObs j`. -/
theorem gpPosteriorVar_obs {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {yObs : κ → V} (hyObs : Function.Injective yObs)
    (j : κ) :
    gpPosteriorVar σ ℓ yObs (yObs j) = 0 := by
  rw [gpPosteriorVar_def, inv_mulVec_rbfCol_eq_single hσ hℓ hyObs j, dotProduct_single, mul_one,
    rbfKernel_self, sub_self]

/-- Left-row vanishing of `gpPosteriorCov`: whenever `yTest i₁ = yObs j`, the `i₁`-th row of
`gpPosteriorCov σ ℓ yTest yObs` vanishes identically. -/
theorem gpPosteriorCov_obs_left {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι κ : Type*} [Fintype κ] [DecidableEq κ] (yTest : ι → V) {yObs : κ → V}
    (hyObs : Function.Injective yObs) {i₁ : ι} (i₂ : ι) {j : κ} (hxy : yTest i₁ = yObs j) :
    gpPosteriorCov σ ℓ yTest yObs i₁ i₂ = 0 := by
  have hsymm : ((rbfGramMatrix σ ℓ yObs)⁻¹)ᵀ = (rbfGramMatrix σ ℓ yObs)⁻¹ :=
    (rbfGramMatrix_isSymm σ ℓ yObs).inv.eq
  have hvec : (fun k ↦ rbfKernel σ ℓ (yObs j) (yObs k)) ᵥ* (rbfGramMatrix σ ℓ yObs)⁻¹ =
      Pi.single j 1 := by
    rw [← Matrix.mulVec_transpose, hsymm, inv_mulVec_rbfCol_eq_single hσ hℓ hyObs j]
  rw [gpPosteriorCov_apply, Matrix.mul_apply]
  have hrow : (fun k ↦ (rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹) i₁ k) =
      (Pi.single j (1 : ℝ) : κ → ℝ) := by
    ext k
    have hmul : (rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹) i₁ k =
        ((fun m ↦ rbfKernel σ ℓ (yObs j) (yObs m)) ᵥ* (rbfGramMatrix σ ℓ yObs)⁻¹) k := by
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, hxy]
    rw [hmul, hvec]
  have hsum : (∑ k : κ, (rbfCrossMatrix σ ℓ yTest yObs * (rbfGramMatrix σ ℓ yObs)⁻¹) i₁ k *
      rbfCrossMatrix σ ℓ yObs yTest k i₂) = rbfKernel σ ℓ (yObs j) (yTest i₂) := by
    simp_rw [congrFun hrow, rbfCrossMatrix_apply]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  rw [hsum, hxy, sub_self]

/-- Right-column vanishing of `gpPosteriorCov`: whenever `yTest i₂ = yObs j`, the `i₂`-th column of
`gpPosteriorCov σ ℓ yTest yObs` vanishes identically. -/
theorem gpPosteriorCov_obs_right {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {ι κ : Type*} [Fintype κ] [DecidableEq κ] (yTest : ι → V) {yObs : κ → V}
    (hyObs : Function.Injective yObs) (i₁ : ι) {i₂ : ι} {j : κ} (hxy : yTest i₂ = yObs j) :
    gpPosteriorCov σ ℓ yTest yObs i₁ i₂ = 0 := by
  have hsym := (gpPosteriorCov_isSymm σ ℓ yTest yObs).apply i₁ i₂
  rw [← hsym]
  exact gpPosteriorCov_obs_left hσ hℓ yTest hyObs i₁ hxy

end GPPosteriorProperties

/-! ### 4. Expected Improvement Acquisition Function and Bayesian Optimization Properties -/

section ExpectedImprovement

/-- Expected improvement at predictive mean `μ`, predictive variance `var`, and incumbent target
`yTarget`, defined via `ProbabilityTheory.expectedImprovement` with standard deviation
`Real.sqrt var`. -/
noncomputable def gpExpectedImprovementAt (yTarget μ var : ℝ) : ℝ :=
  ProbabilityTheory.expectedImprovement yTarget μ (Real.sqrt var)

/-- Definitional unfolding of `gpExpectedImprovementAt`. -/
lemma gpExpectedImprovementAt_def (yTarget μ var : ℝ) :
    gpExpectedImprovementAt yTarget μ var =
      ProbabilityTheory.expectedImprovement yTarget μ (Real.sqrt var) := rfl

/-- At zero predictive variance `var = 0`, `gpExpectedImprovementAt` reduces to
`max (yTarget - μ) 0`. -/
@[simp, grind =]
lemma gpExpectedImprovementAt_zero_var (yTarget μ : ℝ) :
    gpExpectedImprovementAt yTarget μ 0 = max (yTarget - μ) 0 := by
  simp [gpExpectedImprovementAt_def]

/-- Closed-form Jones–Schonlau–Welch expression for `gpExpectedImprovementAt` when `0 < var`:
`(yTarget - μ) * Φ((yTarget - μ) / √var) + √var * φ((yTarget - μ) / √var)`. -/
theorem gpExpectedImprovementAt_of_pos (yTarget μ : ℝ) {var : ℝ} (hvar : 0 < var) :
    gpExpectedImprovementAt yTarget μ var =
      (yTarget - μ) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((yTarget - μ) / Real.sqrt var) +
        Real.sqrt var * ProbabilityTheory.gaussianPDFReal 0 1
          ((yTarget - μ) / Real.sqrt var) := by
  rw [gpExpectedImprovementAt_def,
    ProbabilityTheory.expectedImprovement_of_pos (Real.sqrt_pos.mpr hvar),
    ProbabilityTheory.standardizedImprovement_def]

/-- Formula for `gpExpectedImprovementAt` when `var ≤ 0`. -/
theorem gpExpectedImprovementAt_of_nonpos (yTarget μ : ℝ) {var : ℝ} (hvar : var ≤ 0) :
    gpExpectedImprovementAt yTarget μ var = max (yTarget - μ) 0 := by
  rw [gpExpectedImprovementAt_def,
    ProbabilityTheory.expectedImprovement_of_nonpos (Real.sqrt_eq_zero'.mpr hvar).le]

/-- Nonnegativity of `gpExpectedImprovementAt` everywhere. -/
theorem gpExpectedImprovementAt_nonneg (yTarget μ var : ℝ) :
    0 ≤ gpExpectedImprovementAt yTarget μ var :=
  ProbabilityTheory.expectedImprovement_nonneg yTarget μ (Real.sqrt var)

/-- Strict positivity of `gpExpectedImprovementAt` whenever `0 < var`. -/
theorem gpExpectedImprovementAt_pos (yTarget μ : ℝ) {var : ℝ} (hvar : 0 < var) :
    0 < gpExpectedImprovementAt yTarget μ var :=
  ProbabilityTheory.expectedImprovement_pos yTarget μ (Real.sqrt_pos.mpr hvar)

/-- Standard-normal integral representation of `gpExpectedImprovementAt`. -/
theorem gpExpectedImprovementAt_eq_integral (yTarget μ var : ℝ) :
    gpExpectedImprovementAt yTarget μ var =
      ∫ z : ℝ, max (yTarget - (μ + Real.sqrt var * z)) 0 *
        ProbabilityTheory.gaussianPDFReal 0 1 z :=
  ProbabilityTheory.expectedImprovement_eq_integral_of_nonneg yTarget μ (Real.sqrt_nonneg var)

/-- Expectation integral of `gpExpectedImprovementAt` directly against the predictive Gaussian law
`ProbabilityTheory.gaussianReal μ var.toNNReal` for every `0 ≤ var`. -/
theorem gpExpectedImprovementAt_eq_integral_gaussianReal (yTarget μ : ℝ) {var : ℝ}
    (hvar : 0 ≤ var) :
    gpExpectedImprovementAt yTarget μ var =
      ∫ y : ℝ, max (yTarget - y) 0 ∂(ProbabilityTheory.gaussianReal μ var.toNNReal) := by
  let φ : ℝ → ℝ := fun z ↦ μ + Real.sqrt var * z
  have hmap : (ProbabilityTheory.gaussianReal 0 1).map φ =
      ProbabilityTheory.gaussianReal μ var.toNNReal := by
    have hcomp : φ = (fun x ↦ μ + x) ∘ (fun z ↦ Real.sqrt var * z) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ProbabilityTheory.gaussianReal_map_const_mul,
      ProbabilityTheory.gaussianReal_map_const_add]
    simp only [mul_zero, zero_add, mul_one]
    congr 1
    apply NNReal.coe_injective
    simp [Real.sq_sqrt hvar, Real.coe_toNNReal _ hvar]
  have hmeas_g : AEStronglyMeasurable (fun y : ℝ ↦ max (yTarget - y) 0)
      ((ProbabilityTheory.gaussianReal 0 1).map φ) := by
    fun_prop
  rw [← hmap, integral_map (by fun_prop) hmeas_g,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    gpExpectedImprovementAt_eq_integral yTarget μ var]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [φ]
  rw [smul_eq_mul, mul_comm]

/-- Monotonicity of `gpExpectedImprovementAt` in the incumbent threshold `yTarget`. -/
theorem gpExpectedImprovementAt_mono_yTarget (μ var : ℝ) :
    Monotone (fun yTarget ↦ gpExpectedImprovementAt yTarget μ var) :=
  ProbabilityTheory.expectedImprovement_mono_yTarget μ (Real.sqrt var)

/-- Exploitation monotonicity: `gpExpectedImprovementAt` is antitone in the predictive mean `μ`
(lower predicted objective mean yields higher expected improvement for minimization). -/
theorem gpExpectedImprovementAt_anti_mean (yTarget var : ℝ) :
    Antitone (fun μ ↦ gpExpectedImprovementAt yTarget μ var) :=
  ProbabilityTheory.expectedImprovement_anti_mean yTarget (Real.sqrt var)

/-- Exploration strict monotonicity: `gpExpectedImprovementAt` is strictly increasing in the
predictive variance `var` on `[0, ∞)`. -/
theorem gpExpectedImprovementAt_strictMonoOn_var (yTarget μ : ℝ) :
    StrictMonoOn (gpExpectedImprovementAt yTarget μ) (Ici 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hv₁_nn : 0 ≤ v₁ := mem_Ici.mp hv₁
  have hsqrt_lt : Real.sqrt v₁ < Real.sqrt v₂ := Real.sqrt_lt_sqrt hv₁_nn hlt
  exact ProbabilityTheory.strictMonoOn_expectedImprovement_stdDev yTarget μ
    (mem_Ici.mpr (Real.sqrt_nonneg v₁)) (mem_Ici.mpr (Real.sqrt_nonneg v₂)) hsqrt_lt

/-- Exploration monotonicity: `gpExpectedImprovementAt` is monotone in `var` on `[0, ∞)`. -/
theorem gpExpectedImprovementAt_monotoneOn_var (yTarget μ : ℝ) :
    MonotoneOn (gpExpectedImprovementAt yTarget μ) (Ici 0) :=
  (gpExpectedImprovementAt_strictMonoOn_var yTarget μ).monotoneOn

/-- Expected Improvement acquisition function for an RBF Gaussian process posterior conditioned on
observations `(yObs, uObs)` over a nonempty finite observation index set `κ`, with incumbent
minimum $\overline{u} = \min_{j \in \kappa} u_j$. -/
noncomputable def gpExpectedImprovement (σ ℓ : ℝ) {κ V : Type*} [NormedAddCommGroup V]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (yObs : κ → V) (uObs : κ → ℝ) (yStar : V) : ℝ :=
  gpExpectedImprovementAt (Finset.univ.inf' Finset.univ_nonempty uObs)
    (gpPosteriorMeanPt σ ℓ yObs uObs yStar) (gpPosteriorVar σ ℓ yObs yStar)

/-- Definitional unfolding of `gpExpectedImprovement`. -/
lemma gpExpectedImprovement_def (σ ℓ : ℝ) {κ V : Type*} [NormedAddCommGroup V]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (yObs : κ → V) (uObs : κ → ℝ) (yStar : V) :
    gpExpectedImprovement σ ℓ yObs uObs yStar =
      gpExpectedImprovementAt (Finset.univ.inf' Finset.univ_nonempty uObs)
        (gpPosteriorMeanPt σ ℓ yObs uObs yStar) (gpPosteriorVar σ ℓ yObs yStar) := rfl

/-- Nonnegativity of `gpExpectedImprovement` everywhere. -/
theorem gpExpectedImprovement_nonneg (σ ℓ : ℝ) {κ V : Type*} [NormedAddCommGroup V]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (yObs : κ → V) (uObs : κ → ℝ) (yStar : V) :
    0 ≤ gpExpectedImprovement σ ℓ yObs uObs yStar :=
  gpExpectedImprovementAt_nonneg _ _ _

/-- Strict positivity of `gpExpectedImprovement` at any unobserved point `yStar ∉ Set.range yObs`,
assuming `σ ≠ 0`, `ℓ ≠ 0`, and `yObs` is injective. -/
theorem gpExpectedImprovement_pos_of_not_mem_range {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {yObs : κ → V} (hyObs : Function.Injective yObs) (uObs : κ → ℝ)
    {yStar : V} (hyStar : yStar ∉ Set.range yObs) :
    0 < gpExpectedImprovement σ ℓ yObs uObs yStar :=
  gpExpectedImprovementAt_pos _ _ (gpPosteriorVar_pos hσ hℓ hyObs hyStar)

/-- Exact vanishing of `gpExpectedImprovement` at every observed training site `yObs j`, assuming
`σ ≠ 0`, `ℓ ≠ 0`, and `yObs` is injective: at `yObs j`, the posterior variance vanishes and the
posterior mean equals `uObs j ≥ uBar`. -/
theorem gpExpectedImprovement_obs {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {yObs : κ → V} (hyObs : Function.Injective yObs) (uObs : κ → ℝ) (j : κ) :
    gpExpectedImprovement σ ℓ yObs uObs (yObs j) = 0 := by
  rw [gpExpectedImprovement_def, gpPosteriorMeanPt_obs hσ hℓ hyObs uObs j,
    gpPosteriorVar_obs hσ hℓ hyObs j, gpExpectedImprovementAt_zero_var]
  have hle : Finset.univ.inf' Finset.univ_nonempty uObs ≤ uObs j :=
    Finset.inf'_le uObs (Finset.mem_univ j)
  exact max_eq_right (sub_nonpos.mpr hle)

/-- Expectation integral representation of `gpExpectedImprovement` against the 1-point posterior
predictive Gaussian law `gaussianReal μ var.toNNReal`. -/
theorem gpExpectedImprovement_eq_integral (σ ℓ : ℝ) {κ V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (yObs : κ → V) (uObs : κ → ℝ) (yStar : V) :
    gpExpectedImprovement σ ℓ yObs uObs yStar =
      ∫ y : ℝ, max (Finset.univ.inf' Finset.univ_nonempty uObs - y) 0
        ∂(ProbabilityTheory.gaussianReal (gpPosteriorMeanPt σ ℓ yObs uObs yStar)
          (gpPosteriorVar σ ℓ yObs yStar).toNNReal) :=
  gpExpectedImprovementAt_eq_integral_gaussianReal _ _ (gpPosteriorVar_nonneg σ ℓ yObs yStar)

/-- Expectation integral of `gpExpectedImprovement` directly over the 1-point conditional
Gaussian kernel `EuclideanSpace.gaussianCondKernel` of the joint RBF covariance matrix
evaluated at `WithLp.toLp 2 uObs`. -/
theorem gpExpectedImprovement_eq_integral_condKernel {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0)
    {κ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {yObs : κ → V} (hyObs : Function.Injective yObs) (uObs : κ → ℝ) (yStar : V) :
    gpExpectedImprovement σ ℓ yObs uObs yStar =
      ∫ x : EuclideanSpace ℝ (Fin 1),
        max (Finset.univ.inf' Finset.univ_nonempty uObs - x 0) 0
          ∂(EuclideanSpace.gaussianCondKernel (0 : EuclideanSpace ℝ (Fin 1 ⊕ κ))
            (rbfGramMatrix σ ℓ (Sum.elim (fun _ : Fin 1 ↦ yStar) yObs)) (WithLp.toLp 2 uObs)) := by
  let S := rbfGramMatrix σ ℓ (Sum.elim (fun _ : Fin 1 ↦ yStar) yObs)
  let μVec := WithLp.toLp 2 (gpPosteriorMean σ ℓ (fun _ : Fin 1 ↦ yStar) yObs uObs)
  let covMat := gpPosteriorCov σ ℓ (fun _ : Fin 1 ↦ yStar) yObs
  have hkernel :
      EuclideanSpace.gaussianCondKernel (0 : EuclideanSpace ℝ (Fin 1 ⊕ κ)) S (WithLp.toLp 2 uObs) =
        multivariateGaussian μVec covMat := by
    rw [EuclideanSpace.gaussianCondKernel_apply,
      ← gpPosteriorMean_eq_gaussianCondMean hσ hℓ (fun _ : Fin 1 ↦ yStar) hyObs uObs,
      ← gpPosteriorCov_eq_gaussianCondCov hσ hℓ (fun _ : Fin 1 ↦ yStar) hyObs]
  have hcov_psd : covMat.PosSemidef := posSemidef_gpPosteriorCov σ ℓ _ yObs
  have hmp := measurePreserving_eval_multivariateGaussian (μ := μVec) hcov_psd (i := (0 : Fin 1))
  have hmap : (multivariateGaussian μVec covMat).map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
      ProbabilityTheory.gaussianReal (gpPosteriorMeanPt σ ℓ yObs uObs yStar)
        (gpPosteriorVar σ ℓ yObs yStar).toNNReal := by
    rw [hmp.map_eq]
    dsimp only [μVec, covMat]
    rw [gpPosteriorVar_finOne]
    rfl
  rw [hkernel, gpExpectedImprovement_eq_integral, ← hmap,
    integral_map (by fun_prop) (by fun_prop)]

/-- Minimization-maximization sign duality linking the Bayesian optimization acquisition step
$z_{i+1} = \argmin_{y \in Y} (-a(y))$ to maximizing the acquisition function $a$ on $Y$. -/
theorem isMinOn_neg_gpExpectedImprovement_iff {σ ℓ : ℝ} {κ V : Type*} [NormedAddCommGroup V]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (yObs : κ → V) (uObs : κ → ℝ) (Y : Set V) (z : V) :
    IsMinOn (fun y ↦ -gpExpectedImprovement σ ℓ yObs uObs y) Y z ↔
      IsMaxOn (gpExpectedImprovement σ ℓ yObs uObs) Y z := by
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, eventually_principal, neg_le_neg_iff]

end ExpectedImprovement

/-! ### 5. Non-Vacuity and Benchmark Witnesses on `ℝ` -/

section Witnesses

/-- Non-vacuity positive-definiteness witness on `ℝ` for two distinct nodes `![0, 1]` with
`σ = 1`, `ℓ = 1`. -/
theorem rbfGramMatrix_finTwo_witness_posDef :
    (rbfGramMatrix 1 1 (![(0 : ℝ), 1])).PosDef := by
  refine posDef_rbfGramMatrix one_ne_zero one_ne_zero fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b <;> simp_all

/-- Non-vacuity positive-definiteness witness on `EuclideanSpace ℝ (Fin 2)` (matching the
finite-dimensional input space $\mathbb{R}^s$). -/
theorem rbfGramMatrix_euclideanTwo_witness_posDef :
    (rbfGramMatrix 1 1
      ![WithLp.toLp 2 (![(0 : ℝ), 0]), WithLp.toLp 2 (![(1 : ℝ), 0])]).PosDef := by
  refine posDef_rbfGramMatrix one_ne_zero one_ne_zero fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b <;> simp_all [WithLp.toLp.injEq, funext_iff]

/-- Negative non-definiteness witnesses on `Fin 2 → ℝ` for coincident nodes, `σ = 0`, and
`ℓ = 0`. -/
theorem rbfGramMatrix_finTwo_neg_witness :
    ¬ (rbfGramMatrix 1 1 (![(0 : ℝ), 0])).PosDef ∧
      ¬ (rbfGramMatrix 0 1 (![(0 : ℝ), 1])).PosDef ∧
      ¬ (rbfGramMatrix 1 0 (![(0 : ℝ), 1])).PosDef :=
  ⟨not_posDef_rbfGramMatrix_of_eq 1 1 (![(0 : ℝ), 0]) (by decide : (0 : Fin 2) ≠ 1) rfl,
    not_posDef_rbfGramMatrix_of_sigma_zero 1 (![(0 : ℝ), 1]),
    not_posDef_rbfGramMatrix_of_ell_zero 1 (![(0 : ℝ), 1])⟩

/-- Non-vacuity posterior witness on `ℝ` at `yObs = ![0, 1]`, `uObs = ![1, 0]`: exact interpolation
at `0`, strict variance positivity at `2`, and variance bounded above by `1`. -/
theorem gpPosterior_finTwo_witness :
    gpPosteriorMeanPt 1 1 (![(0 : ℝ), 1]) (![(1 : ℝ), 0]) 0 = 1 ∧
      gpPosteriorVar 1 1 (![(0 : ℝ), 1]) 0 = 0 ∧
      0 < gpPosteriorVar 1 1 (![(0 : ℝ), 1]) 2 ∧
      gpPosteriorVar 1 1 (![(0 : ℝ), 1]) 2 ≤ 1 := by
  have hy : Function.Injective (![(0 : ℝ), 1]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using gpPosteriorMeanPt_obs one_ne_zero one_ne_zero hy (![(1 : ℝ), 0]) 0
  · simpa using gpPosteriorVar_obs one_ne_zero one_ne_zero hy 0
  · refine gpPosteriorVar_pos one_ne_zero one_ne_zero hy ?_
    rintro ⟨j, hj⟩
    fin_cases j <;> norm_num at hj
  · simpa using gpPosteriorVar_le 1 1 (![(0 : ℝ), 1]) 2

/-- Non-vacuity Expected Improvement witness on `ℝ` at `yObs = ![0, 1]`, `uObs = ![1, 0]`:
EI vanishes at both observed sites `0` and `1` and is strictly positive at the unobserved site `2`.
-/
theorem gpExpectedImprovement_finTwo_witness :
    gpExpectedImprovement 1 1 (![(0 : ℝ), 1]) (![(1 : ℝ), 0]) 0 = 0 ∧
      gpExpectedImprovement 1 1 (![(0 : ℝ), 1]) (![(1 : ℝ), 0]) 1 = 0 ∧
      0 < gpExpectedImprovement 1 1 (![(0 : ℝ), 1]) (![(1 : ℝ), 0]) 2 := by
  have hy : Function.Injective (![(0 : ℝ), 1]) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · simpa using gpExpectedImprovement_obs one_ne_zero one_ne_zero hy (![(1 : ℝ), 0]) 0
  · simpa using gpExpectedImprovement_obs one_ne_zero one_ne_zero hy (![(1 : ℝ), 0]) 1
  · refine gpExpectedImprovement_pos_of_not_mem_range one_ne_zero one_ne_zero hy (![(1 : ℝ), 0]) ?_
    rintro ⟨j, hj⟩
    fin_cases j <;> norm_num at hj

end Witnesses

end Papers.arxiv_2407_19640
