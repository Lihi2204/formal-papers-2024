module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schuett, "Application of
   Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of
   BESSY II", arXiv:2405.08824 (v1), https://arxiv.org/abs/2405.08824v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.GaussianProcess.Calibration
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Hyperparameter Search, Bayesian Gaussian Process Regression, and Tree-Structured Parzen Estimators

This module formalizes stochastic hyperparameter loss minimization, Sequential Model-Based Global
Optimization (SMBO), density-based Expected Improvement and its Gaussian closed-form bridge,
Bayesian linear and feature-map Gaussian regression posteriors and predictive laws, polynomial
feature maps, mean-covariance characterization of Gaussian processes, and the Tree-Structured
Parzen Estimator (TPE) Expected Improvement acquisition calculus from `arXiv:2405.08824v1`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_08824.expectedHyperparamLoss`,
  `Papers.arxiv_2405_08824.IsOptimalHyperparam`, `Papers.arxiv_2405_08824.smboRun`,
  `Papers.arxiv_2405_08824.smboHistory`, `Papers.arxiv_2405_08824.smboModel`,
  `Papers.arxiv_2405_08824.smboBestLoss`, `Papers.arxiv_2405_08824.expectedImprovementIntegral`,
  `Papers.arxiv_2405_08824.expectedImprovementIntegral_gaussianPDFReal`.
* `Papers.arxiv_2405_08824.gaussianLikelihood_prod_eq_norm`,
  `Papers.arxiv_2405_08824.gaussianLikelihood_norm_eq_multivariateGaussianPDFReal`,
  `Papers.arxiv_2405_08824.featureDesignMatrix`, `Papers.arxiv_2405_08824.gpPosteriorPrecision`,
  `Papers.arxiv_2405_08824.gpPosteriorMean`, `Papers.arxiv_2405_08824.gpMarginalLikelihood`,
  `Papers.arxiv_2405_08824.gpPosterior_complete_square`,
  `Papers.arxiv_2405_08824.gpPosterior_bayes_density`,
  `Papers.arxiv_2405_08824.hasLaw_gpPredictive`, `Papers.arxiv_2405_08824.polyFeatureMap`.
* `Papers.arxiv_2405_08824.gaussianProcess_map_eq_gaussianProcessLaw`,
  `Papers.arxiv_2405_08824.gaussianProcess_pathLaw_eq_of_mean_cov_eq`,
  `Papers.arxiv_2405_08824.isMeanCovGaussianProcess_featurePosterior`.
* `Papers.arxiv_2405_08824.tpeCondDensity`, `Papers.arxiv_2405_08824.tpeMarginalX`,
  `Papers.arxiv_2405_08824.tpePosteriorDensity`,
  `Papers.arxiv_2405_08824.tpeExpectedImprovement`,
  `Papers.arxiv_2405_08824.tpe_marginal_eq`, `Papers.arxiv_2405_08824.tpe_numerator_eq`,
  `Papers.arxiv_2405_08824.tpe_expectedImprovement_eq`, `Papers.arxiv_2405_08824.tpe_scale_pos`,
  `Papers.arxiv_2405_08824.tpe_expectedImprovement_le_iff_ratio_ge`.

## Source correspondence

* Section 2.6 (`main.tex` lines 970–1029, 1117–1122) of `arXiv:2405.08824v1`.
* Section 2.6.1 (`main.tex` lines 1030–1112) of `arXiv:2405.08824v1`.
* Section 2.6.2 (`main.tex` lines 1135–1175) of `arXiv:2405.08824v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08824

open Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability WithLp
open scoped BigOperators InnerProductSpace NNReal

/-! ### 1. Hyperparameter Loss Minimization, SMBO, and Expected Improvement -/

section HyperparamLoss

variable {α Ω : Type*} [MeasurableSpace Ω]

/-- Expected loss $\mathbb{E}[f(x)] = \int_\Omega f(x, \omega)\,\mathrm{d}P(\omega)$ of a random
hyperparameter objective $f : \alpha \to \Omega \to \mathbb{R}$ under measure $P$. -/
noncomputable def expectedHyperparamLoss (f : α → Ω → ℝ) (P : Measure Ω) (x : α) : ℝ :=
  ∫ ω, f x ω ∂P

theorem expectedHyperparamLoss_def (f : α → Ω → ℝ) (P : Measure Ω) :
    expectedHyperparamLoss f P = fun x ↦ ∫ ω, f x ω ∂P := by rfl

@[simp] theorem expectedHyperparamLoss_apply (f : α → Ω → ℝ) (P : Measure Ω) (x : α) :
    expectedHyperparamLoss f P x = ∫ ω, f x ω ∂P := by rfl

/-- Optimality predicate $x^* \in \mathrm{argmin}_{x \in \mathcal{X}} \mathbb{E}[f(x)]$ over $X$. -/
def IsOptimalHyperparam (f : α → Ω → ℝ) (P : Measure Ω) (X : Set α) (xStar : α) : Prop :=
  xStar ∈ X ∧ IsMinOn (expectedHyperparamLoss f P) X xStar

theorem isOptimalHyperparam_def (f : α → Ω → ℝ) (P : Measure Ω) (X : Set α) (xStar : α) :
    IsOptimalHyperparam f P X xStar =
      (xStar ∈ X ∧ IsMinOn (expectedHyperparamLoss f P) X xStar) := by rfl

@[simp] theorem isOptimalHyperparam_iff {f : α → Ω → ℝ} {P : Measure Ω} {X : Set α} {xStar : α} :
    IsOptimalHyperparam f P X xStar ↔
      xStar ∈ X ∧ IsMinOn (expectedHyperparamLoss f P) X xStar := by rfl

/-- Every finite nonempty discretized hyperparameter grid $X \subseteq \alpha$ admits an optimal
hyperparameter minimizing `expectedHyperparamLoss f P`. -/
theorem exists_isOptimalHyperparam_of_finite (f : α → Ω → ℝ) (P : Measure Ω)
    {X : Set α} (hfin : X.Finite) (hne : X.Nonempty) :
    ∃ xStar, IsOptimalHyperparam f P X xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    hfin.toFinset.exists_min_image (expectedHyperparamLoss f P) (hfin.toFinset_nonempty.mpr hne)
  exact ⟨xStar, hfin.mem_toFinset.mp hxStar, fun x hx ↦ hmin x (hfin.mem_toFinset.mpr hx)⟩

end HyperparamLoss

section SMBOAndExpectedImprovement

variable {α μ : Type*}

/-- Coupled `(history, model)` state after `T` iterations of Sequential Model-Based Global
Optimization (`alg:SMBO`). -/
def smboRun (f : α → ℝ) (M₀ : μ) (selectNext : μ → α)
    (fitModel : List (α × ℝ) → μ) : ℕ → List (α × ℝ) × μ
  | 0 => ([], M₀)
  | t + 1 =>
    let s := smboRun f M₀ selectNext fitModel t
    let x := selectNext s.2
    let H' := s.1 ++ [(x, f x)]
    (H', fitModel H')

theorem smboRun_def (f : α → ℝ) (M₀ : μ) (selectNext : μ → α) (fitModel : List (α × ℝ) → μ) :
    smboRun f M₀ selectNext fitModel 0 = ([], M₀) ∧
      ∀ t, smboRun f M₀ selectNext fitModel (t + 1) =
        let s := smboRun f M₀ selectNext fitModel t
        let H' := s.1 ++ [(selectNext s.2, f (selectNext s.2))]
        (H', fitModel H') := ⟨by rfl, fun _ ↦ by rfl⟩

/-- Observation history $\mathcal{H}_T = ((x_i, f(x_i)))_{i=1}^T$ generated by `T` SMBO steps. -/
def smboHistory (f : α → ℝ) (M₀ : μ) (selectNext : μ → α)
    (fitModel : List (α × ℝ) → μ) (T : ℕ) : List (α × ℝ) := (smboRun f M₀ selectNext fitModel T).1

theorem smboHistory_def (f : α → ℝ) (M₀ : μ) (selectNext : μ → α) (fitModel : List (α × ℝ) → μ) :
    smboHistory f M₀ selectNext fitModel = fun T ↦ (smboRun f M₀ selectNext fitModel T).1 := by rfl

/-- Surrogate model $M_T$ after `T` iterations of Sequential Model-Based Global Optimization. -/
def smboModel (f : α → ℝ) (M₀ : μ) (selectNext : μ → α)
    (fitModel : List (α × ℝ) → μ) (T : ℕ) : μ := (smboRun f M₀ selectNext fitModel T).2

theorem smboModel_def (f : α → ℝ) (M₀ : μ) (selectNext : μ → α) (fitModel : List (α × ℝ) → μ) :
    smboModel f M₀ selectNext fitModel = fun T ↦ (smboRun f M₀ selectNext fitModel T).2 := by rfl

@[simp] theorem smboHistory_zero (f : α → ℝ) (M₀ : μ) (selectNext : μ → α)
    (fitModel : List (α × ℝ) → μ) : smboHistory f M₀ selectNext fitModel 0 = [] := by rfl

@[simp] theorem smboModel_zero (f : α → ℝ) (M₀ : μ) (selectNext : μ → α)
    (fitModel : List (α × ℝ) → μ) : smboModel f M₀ selectNext fitModel 0 = M₀ := by rfl

@[simp] theorem smboHistory_succ (f : α → ℝ) (M₀ : μ) (selectNext : μ → α)
    (fitModel : List (α × ℝ) → μ) (t : ℕ) :
    smboHistory f M₀ selectNext fitModel (t + 1) = smboHistory f M₀ selectNext fitModel t ++
      [(selectNext (smboModel f M₀ selectNext fitModel t),
        f (selectNext (smboModel f M₀ selectNext fitModel t)))] := by rfl

@[simp] theorem smboModel_succ (f : α → ℝ) (M₀ : μ) (selectNext : μ → α)
    (fitModel : List (α × ℝ) → μ) (t : ℕ) :
    smboModel f M₀ selectNext fitModel (t + 1) =
      fitModel (smboHistory f M₀ selectNext fitModel (t + 1)) := by rfl

/-- After `T` SMBO iterations, the recorded observation history has exact length `T`. -/
@[simp] theorem smboHistory_length (f : α → ℝ) (M₀ : μ) (selectNext : μ → α)
    (fitModel : List (α × ℝ) → μ) (T : ℕ) :
    (smboHistory f M₀ selectNext fitModel T).length = T := by
  induction T with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Every pair `(x, y)` recorded in `smboHistory f M₀ selectNext fitModel T` satisfies `y = f x`. -/
theorem snd_eq_apply_of_mem_smboHistory {f : α → ℝ} {M₀ : μ} {selectNext : μ → α}
    {fitModel : List (α × ℝ) → μ} {T : ℕ} {x : α} {y : ℝ}
    (h : (x, y) ∈ smboHistory f M₀ selectNext fitModel T) : y = f x := by
  induction T with
  | zero => simp at h
  | succ t ih =>
    simp only [smboHistory_succ, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | ⟨rfl, rfl⟩; · exact ih h
    · rfl

/-- If `selectNext` always selects candidates inside `X` minimizing `S · M`, then every
hyperparameter recorded in `smboHistory` belongs to `X`. -/
theorem fst_mem_of_mem_smboHistory {f : α → ℝ} {M₀ : μ} {selectNext : μ → α}
    {fitModel : List (α × ℝ) → μ} {S : α → μ → ℝ} {X : Set α}
    (hsel : ∀ M, selectNext M ∈ X ∧ IsMinOn (fun x ↦ S x M) X (selectNext M))
    {T : ℕ} {x : α} {y : ℝ} (h : (x, y) ∈ smboHistory f M₀ selectNext fitModel T) : x ∈ X := by
  induction T with
  | zero => simp at h
  | succ t ih =>
    simp only [smboHistory_succ, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | ⟨rfl, _⟩; · exact ih h
    · exact (hsel _).1

/-- Best (minimum) observed loss $y^* = \min_{1 \le i \le n} y_i$ across a nonempty SMBO history. -/
noncomputable def smboBestLoss (H : List (α × ℝ)) (hH : H ≠ []) : ℝ :=
  (H.map Prod.snd).toFinset.min'
    ⟨(H.head hH).2, List.mem_toFinset.mpr (List.mem_map_of_mem (List.head_mem hH))⟩

theorem smboBestLoss_def (H : List (α × ℝ)) (hH : H ≠ []) :
    smboBestLoss H hH = (H.map Prod.snd).toFinset.min'
      ⟨(H.head hH).2, List.mem_toFinset.mpr (List.mem_map_of_mem (List.head_mem hH))⟩ := by rfl

/-- `smboBestLoss H hH` lower-bounds the observed loss of every entry in `H`. -/
theorem smboBestLoss_le_of_mem {H : List (α × ℝ)} (hH : H ≠ []) {x : α} {y : ℝ}
    (hmem : (x, y) ∈ H) : smboBestLoss H hH ≤ y := by
  rw [smboBestLoss_def]
  exact Finset.min'_le _ y (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.snd) hmem))

/-- `smboBestLoss H hH` is attained by some recorded observation `p ∈ H`. -/
theorem exists_mem_eq_smboBestLoss {H : List (α × ℝ)} (hH : H ≠ []) :
    ∃ p ∈ H, p.2 = smboBestLoss H hH := by
  have hmem : smboBestLoss H hH ∈ (H.map Prod.snd).toFinset := by
    rw [smboBestLoss_def]; exact Finset.min'_mem _ _
  exact List.mem_map.mp (List.mem_toFinset.mp hmem)

/-- Density-based Expected Improvement
$\mathrm{EI}_{y^*} = \int_{-\infty}^\infty \max(y^* - y, 0)\,p_{\mathrm{cond}}(y)\,\mathrm{d}y$. -/
noncomputable def expectedImprovementIntegral (yStar : ℝ) (pCond : ℝ → ℝ) : ℝ :=
  ∫ y : ℝ, max (yStar - y) 0 * pCond y

theorem expectedImprovementIntegral_def (yStar : ℝ) (pCond : ℝ → ℝ) :
    expectedImprovementIntegral yStar pCond = ∫ y : ℝ, max (yStar - y) 0 * pCond y := by rfl

@[simp] theorem expectedImprovementIntegral_zero (yStar : ℝ) :
    expectedImprovementIntegral yStar 0 = 0 := by simp [expectedImprovementIntegral_def]

/-- Nonnegativity of `expectedImprovementIntegral` for any nonnegative predictive density. -/
theorem expectedImprovementIntegral_nonneg (yStar : ℝ) {pCond : ℝ → ℝ} (hp : ∀ y, 0 ≤ pCond y) :
    0 ≤ expectedImprovementIntegral yStar pCond := by
  rw [expectedImprovementIntegral_def]
  exact integral_nonneg fun y ↦ mul_nonneg (le_max_right _ _) (hp y)

/-- Closed half-line representation $\mathrm{EI}_{y^*} = \int_{(-\infty, y^*]} (y^* - y) p(y)$. -/
theorem expectedImprovementIntegral_eq_setIntegral_Iic (yStar : ℝ) (pCond : ℝ → ℝ) :
    expectedImprovementIntegral yStar pCond = ∫ y in Iic yStar, (yStar - y) * pCond y := by
  rw [expectedImprovementIntegral_def, ← integral_indicator measurableSet_Iic]
  congr 1; ext y; by_cases hy : y ≤ yStar
  · rw [indicator_of_mem (mem_Iic.mpr hy), max_eq_left (sub_nonneg.mpr hy)]
  · rw [indicator_of_notMem (by simpa [mem_Iic] using hy),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge hy)), zero_mul]

/-- Open half-line representation $\mathrm{EI}_{y^*} = \int_{(-\infty, y^*)} (y^* - y) p(y)$. -/
theorem expectedImprovementIntegral_eq_setIntegral_Iio (yStar : ℝ) (pCond : ℝ → ℝ) :
    expectedImprovementIntegral yStar pCond = ∫ y in Iio yStar, (yStar - y) * pCond y := by
  rw [expectedImprovementIntegral_def, ← integral_indicator measurableSet_Iio]
  congr 1; ext y; by_cases hy : y < yStar
  · rw [indicator_of_mem (mem_Iio.mpr hy), max_eq_left (sub_nonneg.mpr hy.le)]
  · rw [indicator_of_notMem (by simpa [mem_Iio] using hy),
      max_eq_right (sub_nonpos.mpr (not_lt.mp hy)), zero_mul]

/-- Exact bridge from density-based `expectedImprovementIntegral` under $\mathcal{N}(m, s^2)$
(`s > 0`) to `ProbabilityTheory.expectedImprovement`. -/
theorem expectedImprovementIntegral_gaussianPDFReal (yStar m : ℝ) {s : ℝ} (hs : 0 < s) :
    expectedImprovementIntegral yStar (gaussianPDFReal m (Real.toNNReal (s ^ 2))) =
      ProbabilityTheory.expectedImprovement yStar m s := by
  rw [expectedImprovementIntegral_eq_setIntegral_Iic,
    ← ProbabilityTheory.expectedImprovement_eq_setIntegral_gaussianPDFReal yStar m hs]

end SMBOAndExpectedImprovement

/-! ### 2. Bayesian Linear and Feature-Map Gaussian Regression -/

section BayesianFeatureRegression

variable {α : Type*} {M m n : ℕ} {σ_n : ℝ} {Sp : Matrix (Fin M) (Fin M) ℝ}

/-- Product of `n` independent Gaussian observation likelihoods with noise standard deviation
`σ_n > 0` equals the Euclidean squared-norm Gaussian likelihood. -/
theorem gaussianLikelihood_prod_eq_norm (X : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (hσ : 0 < σ_n) :
    (∏ i : Fin n, (1 / (Real.sqrt (2 * Real.pi) * σ_n)) *
        Real.exp (- (y.ofLp i - (Xᵀ *ᵥ w.ofLp) i) ^ 2 / (2 * σ_n ^ 2))) =
      (1 / (2 * Real.pi * σ_n ^ 2) ^ ((n : ℝ) / 2)) *
        Real.exp (- ‖y - toLp 2 (Xᵀ *ᵥ w.ofLp)‖ ^ 2 / (2 * σ_n ^ 2)) := by
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hbase : 0 ≤ 2 * Real.pi * σ_n ^ 2 := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi) * σ_n = (2 * Real.pi * σ_n ^ 2) ^ ((1 : ℝ) / 2) := by
    calc Real.sqrt (2 * Real.pi) * σ_n
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt (σ_n ^ 2) := by rw [Real.sqrt_sq hσ.le]
      _ = Real.sqrt (2 * Real.pi * σ_n ^ 2) := (Real.sqrt_mul h2pi _).symm
      _ = (2 * Real.pi * σ_n ^ 2) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hpow : (1 / (Real.sqrt (2 * Real.pi) * σ_n)) ^ n =
      1 / (2 * Real.pi * σ_n ^ 2) ^ ((n : ℝ) / 2) := by
    rw [hsqrt, one_div, inv_pow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hbase, one_div]; ring_nf
  have hnorm : ∑ i : Fin n, - (y.ofLp i - (Xᵀ *ᵥ w.ofLp) i) ^ 2 / (2 * σ_n ^ 2) =
      - ‖y - toLp 2 (Xᵀ *ᵥ w.ofLp)‖ ^ 2 / (2 * σ_n ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply]
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow,
    ← Real.exp_sum, hnorm]

/-- The Euclidean squared-norm Gaussian likelihood coincides with canonical
`TauCeti.Probability.multivariateGaussianPDFReal` at covariance `σ_n ^ 2 • 1`. -/
theorem gaussianLikelihood_norm_eq_multivariateGaussianPDFReal (X : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (hσ : 0 < σ_n) :
    (1 / (2 * Real.pi * σ_n ^ 2) ^ ((n : ℝ) / 2)) *
        Real.exp (- ‖y - toLp 2 (Xᵀ *ᵥ w.ofLp)‖ ^ 2 / (2 * σ_n ^ 2)) =
      multivariateGaussianPDFReal (toLp 2 (Xᵀ *ᵥ w.ofLp))
        ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y := by
  have hS : ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hbase_pos : 0 < 2 * Real.pi * σ_n ^ 2 := mul_pos (by positivity) (sq_pos_of_pos hσ)
  rw [multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik _ hS y,
    mvnNegLogLik_smul_one _ hσ.ne' y, Fintype.card_fin]
  have hsplit : -(((n : ℝ) * Real.log (2 * Real.pi * σ_n ^ 2) +
      ‖y - toLp 2 (Xᵀ *ᵥ w.ofLp)‖ ^ 2 / σ_n ^ 2) / 2) =
      -(((n : ℝ) / 2) * Real.log (2 * Real.pi * σ_n ^ 2)) +
        (- ‖y - toLp 2 (Xᵀ *ᵥ w.ofLp)‖ ^ 2 / (2 * σ_n ^ 2)) := by ring
  rw [hsplit, Real.exp_add, Real.exp_neg, mul_comm ((n : ℝ) / 2),
    ← Real.rpow_def_of_pos hbase_pos, one_div]

/-- Combined Gaussian likelihood product identity (`p(y | X, w)` equals the multivariate normal
density of $\mathcal{N}(X^T w, \sigma_n^2 I)$). -/
theorem gaussianLikelihood_prod_eq_multivariateGaussianPDFReal (X : Matrix (Fin m) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (hσ : 0 < σ_n) :
    (∏ i : Fin n, (1 / (Real.sqrt (2 * Real.pi) * σ_n)) *
        Real.exp (- (y.ofLp i - (Xᵀ *ᵥ w.ofLp) i) ^ 2 / (2 * σ_n ^ 2))) =
      multivariateGaussianPDFReal (toLp 2 (Xᵀ *ᵥ w.ofLp))
        ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y :=
  (gaussianLikelihood_prod_eq_norm X w y hσ).trans
    (gaussianLikelihood_norm_eq_multivariateGaussianPDFReal X w y hσ)

/-- Feature design matrix $\Phi(X) \in \mathbb{R}^{M \times n}$ whose $i$-th column is $\phi(x_i)$.
-/
def featureDesignMatrix (ϕ : α → Fin M → ℝ) (xs : Fin n → α) : Matrix (Fin M) (Fin n) ℝ :=
  Matrix.of fun k i ↦ ϕ (xs i) k

theorem featureDesignMatrix_def (ϕ : α → Fin M → ℝ) (xs : Fin n → α) :
    featureDesignMatrix ϕ xs = Matrix.of fun k i ↦ ϕ (xs i) k := by rfl

@[simp] theorem featureDesignMatrix_apply (ϕ : α → Fin M → ℝ) (xs : Fin n → α)
    (k : Fin M) (i : Fin n) : featureDesignMatrix ϕ xs k i = ϕ (xs i) k := by rfl

/-- Posterior precision matrix $A = \sigma_n^{-2} \Phi \Phi^T + \Sigma_p^{-1}$ of Bayesian
feature-map linear regression. -/
noncomputable def gpPosteriorPrecision (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) : Matrix (Fin M) (Fin M) ℝ := (1 / σ_n ^ 2) • (Φ * Φᵀ) + Sp⁻¹

theorem gpPosteriorPrecision_def (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) :
    gpPosteriorPrecision σ_n Sp Φ = (1 / σ_n ^ 2) • (Φ * Φᵀ) + Sp⁻¹ := by rfl

@[simp] theorem gpPosteriorPrecision_apply (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (i j : Fin M) :
    gpPosteriorPrecision σ_n Sp Φ i j = (1 / σ_n ^ 2) * (Φ * Φᵀ) i j + Sp⁻¹ i j := by rfl

/-- Posterior mean weight vector $\bar{w} = \sigma_n^{-2} A^{-1} \Phi y$. -/
noncomputable def gpPosteriorMean (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (y : Fin n → ℝ) : Fin M → ℝ :=
  (1 / σ_n ^ 2) • ((gpPosteriorPrecision σ_n Sp Φ)⁻¹ *ᵥ (Φ *ᵥ y))

theorem gpPosteriorMean_def (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) :
    gpPosteriorMean σ_n Sp Φ =
      fun y ↦ (1 / σ_n ^ 2) • ((gpPosteriorPrecision σ_n Sp Φ)⁻¹ *ᵥ (Φ *ᵥ y)) := by rfl

@[simp] theorem gpPosteriorMean_apply (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (y : Fin n → ℝ) (k : Fin M) :
    gpPosteriorMean σ_n Sp Φ y k =
      (1 / σ_n ^ 2) * ((gpPosteriorPrecision σ_n Sp Φ)⁻¹ *ᵥ (Φ *ᵥ y)) k := by rfl

/-- Marginal likelihood $p(y \mid \Phi) = \int_{\mathbb{R}^M} p(y \mid \Phi, w)\,p(w)\,\mathrm{d}w$.
-/
noncomputable def gpMarginalLikelihood (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin M),
    multivariateGaussianPDFReal (toLp 2 (Φᵀ *ᵥ w.ofLp))
      ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y * multivariateGaussianPDFReal 0 Sp w

theorem gpMarginalLikelihood_def (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gpMarginalLikelihood σ_n Sp Φ y =
      ∫ w : EuclideanSpace ℝ (Fin M),
        multivariateGaussianPDFReal (toLp 2 (Φᵀ *ᵥ w.ofLp))
          ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y * multivariateGaussianPDFReal 0 Sp w := by
  rfl

/-- Positive definiteness of `gpPosteriorPrecision σ_n Sp Φ` when `0 < σ_n` and `Sp.PosDef`. -/
theorem posDef_gpPosteriorPrecision (hσ : 0 < σ_n) (hSp : Sp.PosDef)
    (Φ : Matrix (Fin M) (Fin n) ℝ) : (gpPosteriorPrecision σ_n Sp Φ).PosDef := by
  rw [gpPosteriorPrecision_def]
  have hΦ : (Φ * Φᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose Φ
  exact Matrix.PosDef.posSemidef_add (hΦ.smul (by positivity)) hSp.inv

/-- Positive definiteness of `(gpPosteriorPrecision σ_n Sp Φ)⁻¹` when `0 < σ_n` and `Sp.PosDef`. -/
theorem posDef_inv_gpPosteriorPrecision (hσ : 0 < σ_n) (hSp : Sp.PosDef)
    (Φ : Matrix (Fin M) (Fin n) ℝ) : (gpPosteriorPrecision σ_n Sp Φ)⁻¹.PosDef :=
  (posDef_gpPosteriorPrecision hσ hSp Φ).inv

/-- Completing-the-square identity for the Bayesian Gaussian regression log-posterior quadratic
form: $\sigma_n^{-2} \|y - \Phi^T w\|_2^2 + w^T \Sigma_p^{-1} w =
(w - \bar{w})^T A (w - \bar{w}) + (\sigma_n^{-2} y^T y - \bar{w}^T A \bar{w})$. -/
theorem gpPosterior_complete_square (hσ : 0 < σ_n) (hSp : Sp.PosDef) (Φ : Matrix (Fin M) (Fin n) ℝ)
    (y : Fin n → ℝ) (w : Fin M → ℝ) :
    (1 / σ_n ^ 2) * ((y - Φᵀ *ᵥ w) ⬝ᵥ (y - Φᵀ *ᵥ w)) + w ⬝ᵥ (Sp⁻¹ *ᵥ w) =
      (w - gpPosteriorMean σ_n Sp Φ y) ⬝ᵥ
          (gpPosteriorPrecision σ_n Sp Φ *ᵥ (w - gpPosteriorMean σ_n Sp Φ y)) +
        ((1 / σ_n ^ 2) * (y ⬝ᵥ y) -
          gpPosteriorMean σ_n Sp Φ y ⬝ᵥ
            (gpPosteriorPrecision σ_n Sp Φ *ᵥ gpPosteriorMean σ_n Sp Φ y)) := by
  set A := gpPosteriorPrecision σ_n Sp Φ
  set wBar := gpPosteriorMean σ_n Sp Φ y
  have hA : A.PosDef := posDef_gpPosteriorPrecision hσ hSp Φ
  have hA_symm : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  have hAwBar : A *ᵥ wBar = (1 / σ_n ^ 2) • (Φ *ᵥ y) := by
    rw [show wBar = (1 / σ_n ^ 2) • (A⁻¹ *ᵥ (Φ *ᵥ y)) from
        congrFun (gpPosteriorMean_def σ_n Sp Φ) y,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hcross1 : (Φᵀ *ᵥ w) ⬝ᵥ y = w ⬝ᵥ (Φ *ᵥ y) := by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have hcross2 : y ⬝ᵥ (Φᵀ *ᵥ w) = w ⬝ᵥ (Φ *ᵥ y) := by rw [dotProduct_comm, hcross1]
  have hgram : (Φᵀ *ᵥ w) ⬝ᵥ (Φᵀ *ᵥ w) = w ⬝ᵥ ((Φ * Φᵀ) *ᵥ w) :=
    calc (Φᵀ *ᵥ w) ⬝ᵥ (Φᵀ *ᵥ w)
      _ = (w ᵥ* Φ) ⬝ᵥ (Φᵀ *ᵥ w) := by rw [Matrix.mulVec_transpose]
      _ = (w ᵥ* Φ ᵥ* Φᵀ) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
      _ = (w ᵥ* (Φ * Φᵀ)) ⬝ᵥ w := by rw [Matrix.vecMul_vecMul]
      _ = w ⬝ᵥ ((Φ * Φᵀ) *ᵥ w) := (Matrix.dotProduct_mulVec _ _ _).symm
  have hAw_def : A *ᵥ w = (1 / σ_n ^ 2) • ((Φ * Φᵀ) *ᵥ w) + Sp⁻¹ *ᵥ w := by
    rw [show A = (1 / σ_n ^ 2) • (Φ * Φᵀ) + Sp⁻¹ from gpPosteriorPrecision_def σ_n Sp Φ,
      Matrix.add_mulVec, Matrix.smul_mulVec]
  have hsymm_quad : wBar ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ wBar) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm, dotProduct_comm]
  have hlhs : (y - Φᵀ *ᵥ w) ⬝ᵥ (y - Φᵀ *ᵥ w) =
      y ⬝ᵥ y - 2 * (w ⬝ᵥ (Φ *ᵥ y)) + w ⬝ᵥ ((Φ * Φᵀ) *ᵥ w) := by
    simp only [sub_dotProduct, dotProduct_sub, hcross1, hcross2, hgram]; ring
  have hrhs : (w - wBar) ⬝ᵥ (A *ᵥ (w - wBar)) =
      w ⬝ᵥ (A *ᵥ w) - 2 * (w ⬝ᵥ (A *ᵥ wBar)) + wBar ⬝ᵥ (A *ᵥ wBar) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsymm_quad]; ring
  rw [hlhs, hrhs, hAw_def, dotProduct_add, dotProduct_smul, hAwBar, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]; ring

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, B.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

private lemma integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal m₀ S x = 1 := by
  have huniv : (multivariateGaussian m₀ S) univ = 1 := measure_univ
  rw [multivariateGaussian_eq_withDensity hS m₀, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  have hmeas : AEStronglyMeasurable (multivariateGaussianPDFReal m₀ S) volume :=
    (measurable_multivariateGaussianPDFReal m₀ S).aestronglyMeasurable
  have hnn : ∀ x, 0 ≤ multivariateGaussianPDFReal m₀ S x := multivariateGaussianPDFReal_nonneg m₀ S
  have hlint : ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal m₀ S x) = 1 := by
    simpa [multivariateGaussianPDF_def] using huniv
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas, hlint, ENNReal.toReal_one]

private noncomputable def gpJointFactor (σ_n : ℝ) (Sp : Matrix (Fin M) (Fin M) ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let A := gpPosteriorPrecision σ_n Sp Φ
  let wBar := gpPosteriorMean σ_n Sp Φ y.ofLp
  ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
      (((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) *
        Sp.det ^ (-(1 : ℝ) / 2)) / (A⁻¹.det ^ (-(1 : ℝ) / 2))) *
    Real.exp (-((1 / σ_n ^ 2) * (y.ofLp ⬝ᵥ y.ofLp) - wBar ⬝ᵥ (A *ᵥ wBar)) / 2)

private lemma gpJointFactor_pos (hσ : 0 < σ_n) (hSp : Sp.PosDef) (Φ : Matrix (Fin M) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < gpJointFactor σ_n Sp Φ y := by
  dsimp only [gpJointFactor]
  have hS1 : ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hAinv := posDef_inv_gpPosteriorPrecision hσ hSp Φ
  exact mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (mul_pos (Real.rpow_pos_of_pos hS1.det_pos _) (Real.rpow_pos_of_pos hSp.det_pos _)))
    (Real.rpow_pos_of_pos hAinv.det_pos _)) (Real.exp_pos _)

private lemma gpJoint_eq_factor_mul_posteriorPDF (hσ : 0 < σ_n) (hSp : Sp.PosDef)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin M)) :
    multivariateGaussianPDFReal (toLp 2 (Φᵀ *ᵥ w.ofLp))
        ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y * multivariateGaussianPDFReal 0 Sp w =
      gpJointFactor σ_n Sp Φ y *
        multivariateGaussianPDFReal (toLp 2 (gpPosteriorMean σ_n Sp Φ y.ofLp))
          (gpPosteriorPrecision σ_n Sp Φ)⁻¹ w := by
  set A := gpPosteriorPrecision σ_n Sp Φ
  set wBar := gpPosteriorMean σ_n Sp Φ y.ofLp
  have hA : A.PosDef := posDef_gpPosteriorPrecision hσ hSp Φ
  have hS1_inv : ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (1 / σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_right_inv
      (by rw [smul_mul_smul_comm, mul_one_div_cancel (sq_pos_of_pos hσ).ne', one_mul, one_smul])
  have hq1 : ⟪y - toLp 2 (Φᵀ *ᵥ w.ofLp),
      ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
        (y - toLp 2 (Φᵀ *ᵥ w.ofLp))⟫_ℝ =
      (1 / σ_n ^ 2) * ((y.ofLp - Φᵀ *ᵥ w.ofLp) ⬝ᵥ (y.ofLp - Φᵀ *ᵥ w.ofLp)) := by
    rw [inner_toEuclideanLin_eq_dotProduct, hS1_inv, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]; rfl
  have hq2 : ⟪w - 0, Sp⁻¹.toEuclideanLin (w - 0)⟫_ℝ = w.ofLp ⬝ᵥ (Sp⁻¹ *ᵥ w.ofLp) := by
    rw [sub_zero, inner_toEuclideanLin_eq_dotProduct]
  have hq3 : ⟪w - toLp 2 wBar, A⁻¹⁻¹.toEuclideanLin (w - toLp 2 wBar)⟫_ℝ =
      (w.ofLp - wBar) ⬝ᵥ (A *ᵥ (w.ofLp - wBar)) := by
    rw [Matrix.nonsing_inv_nonsing_inv A hA.det_pos.ne'.isUnit, inner_toEuclideanLin_eq_dotProduct]
    rfl
  have hexp_eq :
      Real.exp (-((1 / σ_n ^ 2) * ((y.ofLp - Φᵀ *ᵥ w.ofLp) ⬝ᵥ (y.ofLp - Φᵀ *ᵥ w.ofLp))) / 2) *
        Real.exp (-(w.ofLp ⬝ᵥ (Sp⁻¹ *ᵥ w.ofLp)) / 2) =
      Real.exp (-((1 / σ_n ^ 2) * (y.ofLp ⬝ᵥ y.ofLp) - wBar ⬝ᵥ (A *ᵥ wBar)) / 2) *
        Real.exp (-((w.ofLp - wBar) ⬝ᵥ (A *ᵥ (w.ofLp - wBar))) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    linarith [gpPosterior_complete_square hσ hSp Φ y.ofLp w.ofLp]
  have hdetA_ne : A⁻¹.det ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hA.inv.det_pos _).ne'
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def, Fintype.card_fin, Fintype.card_fin]
  dsimp only [gpJointFactor]
  simp only [show gpPosteriorPrecision σ_n Sp Φ = A from rfl,
    show gpPosteriorMean σ_n Sp Φ y.ofLp = wBar from rfl]
  rw [hq1, hq2, hq3]
  set e1 := Real.exp (-((1 / σ_n ^ 2) * ((y.ofLp - Φᵀ *ᵥ w.ofLp) ⬝ᵥ (y.ofLp - Φᵀ *ᵥ w.ofLp))) / 2)
  set e2 := Real.exp (-(w.ofLp ⬝ᵥ (Sp⁻¹ *ᵥ w.ofLp)) / 2)
  have hprod : ∀ a b c d : ℝ, (a * b * e1) * (c * d * e2) = a * b * c * d * (e1 * e2) := by
    intros; ring
  rw [hprod, hexp_eq, show A⁻¹.det ^ (-(1 : ℝ) / 2) = A⁻¹.det ^ (-(1 / 2 : ℝ)) by ring_nf]
  field_simp [hdetA_ne]

private lemma gpMarginalLikelihood_eq_factor (hσ : 0 < σ_n) (hSp : Sp.PosDef)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gpMarginalLikelihood σ_n Sp Φ y = gpJointFactor σ_n Sp Φ y := by
  rw [gpMarginalLikelihood_def]
  simp_rw [gpJoint_eq_factor_mul_posteriorPDF hσ hSp Φ y]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one _ (posDef_inv_gpPosteriorPrecision hσ hSp Φ),
    mul_one]

/-- Strict positivity $p(y \mid \Phi) > 0$ of the marginal likelihood for `0 < σ_n` and `Sp.PosDef`.
-/
theorem gpMarginalLikelihood_pos (hσ : 0 < σ_n) (hSp : Sp.PosDef) (Φ : Matrix (Fin M) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < gpMarginalLikelihood σ_n Sp Φ y := by
  rw [gpMarginalLikelihood_eq_factor hσ hSp Φ y]; exact gpJointFactor_pos hσ hSp Φ y

/-- **Bayes Posterior Density for Feature-Map Gaussian Regression**: for `0 < σ_n` and `Sp.PosDef`,
the normalized product `p(y | Φ, w) p(w) / p(y | Φ)` equals the multivariate Gaussian density with
mean `gpPosteriorMean σ_n Sp Φ y` and covariance `(gpPosteriorPrecision σ_n Sp Φ)⁻¹`. -/
theorem gpPosterior_bayes_density (hσ : 0 < σ_n) (hSp : Sp.PosDef) (Φ : Matrix (Fin M) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin M)) :
    (multivariateGaussianPDFReal (toLp 2 (Φᵀ *ᵥ w.ofLp))
        ((σ_n ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) y *
      multivariateGaussianPDFReal 0 Sp w) / gpMarginalLikelihood σ_n Sp Φ y =
      multivariateGaussianPDFReal (toLp 2 (gpPosteriorMean σ_n Sp Φ y.ofLp))
        (gpPosteriorPrecision σ_n Sp Φ)⁻¹ w := by
  rw [gpJoint_eq_factor_mul_posteriorPDF hσ hSp Φ y w, gpMarginalLikelihood_eq_factor hσ hSp Φ y,
    mul_div_cancel_left₀ _ (gpJointFactor_pos hσ hSp Φ y).ne']

/-- **Predictive Gaussian Law (`eq:normal_feature`)**: under the Bayesian posterior weight law
$\mathcal{N}(\bar{w}, A^{-1})$ (`0 < σ_n`, `Sp.PosDef`), for any test input `xStar`, the latent
prediction $w \mapsto \langle \phi(x_*), w \rangle_{\mathbb{R}} = \phi(x_*)^T w$ has exact law
$\mathcal{N}(\sigma_n^{-2} \phi(x_*)^T A^{-1} \Phi y,\, \phi(x_*)^T A^{-1} \phi(x_*))$. -/
theorem hasLaw_gpPredictive (hσ : 0 < σ_n) (hSp : Sp.PosDef) (ϕ : α → Fin M → ℝ)
    (Φ : Matrix (Fin M) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) (xStar : α) :
    HasLaw (fun w : EuclideanSpace ℝ (Fin M) ↦ ⟪toLp 2 (ϕ xStar), w⟫_ℝ)
      (gaussianReal
        ((1 / σ_n ^ 2) * (ϕ xStar ⬝ᵥ ((gpPosteriorPrecision σ_n Sp Φ)⁻¹ *ᵥ (Φ *ᵥ y.ofLp))))
        (ϕ xStar ⬝ᵥ ((gpPosteriorPrecision σ_n Sp Φ)⁻¹ *ᵥ ϕ xStar)).toNNReal)
      (multivariateGaussian (toLp 2 (gpPosteriorMean σ_n Sp Φ y.ofLp))
        (gpPosteriorPrecision σ_n Sp Φ)⁻¹) := by
  set P := multivariateGaussian (toLp 2 (gpPosteriorMean σ_n Sp Φ y.ofLp))
    (gpPosteriorPrecision σ_n Sp Φ)⁻¹
  let L : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := innerSL ℝ (toLp 2 (ϕ xStar))
  have hgauss : HasGaussianLaw L P := (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L
  refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
  change P.map L = _; rw [hgauss.map_eq_gaussianReal]
  have hdot : ⟪toLp 2 (ϕ xStar), toLp 2 (gpPosteriorMean σ_n Sp Φ y.ofLp)⟫_ℝ =
      ϕ xStar ⬝ᵥ gpPosteriorMean σ_n Sp Φ y.ofLp := by
    rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hmean : P[L] =
      (1 / σ_n ^ 2) * (ϕ xStar ⬝ᵥ ((gpPosteriorPrecision σ_n Sp Φ)⁻¹ *ᵥ (Φ *ᵥ y.ofLp))) := by
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian]
    change ⟪toLp 2 (ϕ xStar), toLp 2 (gpPosteriorMean σ_n Sp Φ y.ofLp)⟫_ℝ = _
    rw [hdot, congrFun (gpPosteriorMean_def σ_n Sp Φ) y.ofLp, dotProduct_smul, smul_eq_mul]
  have hvar : Var[L; P] = ϕ xStar ⬝ᵥ ((gpPosteriorPrecision σ_n Sp Φ)⁻¹ *ᵥ ϕ xStar) := by
    change Var[fun w ↦ ⟪toLp 2 (ϕ xStar), w⟫_ℝ; P] = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian (posDef_inv_gpPosteriorPrecision hσ hSp Φ).posSemidef]
  rw [hmean, hvar]

/-- Linear-features predictive Gaussian law (`ϕ = id` on `Fin m → ℝ`). -/
theorem hasLaw_gpPredictive_linear {Sp' : Matrix (Fin m) (Fin m) ℝ} (hσ : 0 < σ_n)
    (hSp' : Sp'.PosDef) (X : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (xStar : Fin m → ℝ) :
    HasLaw (fun w : EuclideanSpace ℝ (Fin m) ↦ ⟪toLp 2 xStar, w⟫_ℝ)
      (gaussianReal
        ((1 / σ_n ^ 2) * (xStar ⬝ᵥ ((gpPosteriorPrecision σ_n Sp' X)⁻¹ *ᵥ (X *ᵥ y.ofLp))))
        (xStar ⬝ᵥ ((gpPosteriorPrecision σ_n Sp' X)⁻¹ *ᵥ xStar)).toNNReal)
      (multivariateGaussian (toLp 2 (gpPosteriorMean σ_n Sp' X y.ofLp))
        (gpPosteriorPrecision σ_n Sp' X)⁻¹) :=
  hasLaw_gpPredictive hσ hSp' id X y xStar

/-- Polynomial feature map $\phi_n : \mathbb{R} \to \mathbb{R}^{n+1}$ defined by
$\phi_n(x) = (1, x, x^2, \dots, x^n)^T$. -/
def polyFeatureMap (n : ℕ) (x : ℝ) : Fin (n + 1) → ℝ := fun i ↦ x ^ (i : ℕ)

theorem polyFeatureMap_def (n : ℕ) : polyFeatureMap n = fun x (i : Fin (n + 1)) ↦ x ^ (i : ℕ) := by
  rfl

@[simp] theorem polyFeatureMap_apply (n : ℕ) (x : ℝ) (i : Fin (n + 1)) :
    polyFeatureMap n x i = x ^ (i : ℕ) := by rfl

/-- Inner product $\phi_n(x)^T w = \sum_{i=0}^n w_i x^i$ realizing degree-`n` polynomials. -/
theorem polyFeatureMap_dotProduct (n : ℕ) (x : ℝ) (w : Fin (n + 1) → ℝ) :
    polyFeatureMap n x ⬝ᵥ w = ∑ i : Fin (n + 1), w i * x ^ (i : ℕ) := by
  simp only [dotProduct, polyFeatureMap_apply, mul_comm]

end BayesianFeatureRegression

/-! ### 3. Gaussian Process Mean/Covariance Characterization and Feature Posterior GP -/

section GaussianProcessCharacterization

/-- Any measurable real-valued Gaussian process `f : T → Ω → ℝ` with mean function
$m(x) = \int_\Omega f(x, \omega)\,\mathrm{d}P(\omega)$ and covariance function
$k(x, x') = \int_\Omega (f(x, \omega) - m(x))(f(x', \omega) - m(x'))\,\mathrm{d}P(\omega)$ induces
a positive-semidefinite covariance kernel `k` and has path-space law
`ProbabilityTheory.gaussianProcessLaw m k hK`. -/
theorem gaussianProcess_map_eq_gaussianProcessLaw {T Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : T → Ω → ℝ} (hf_meas : ∀ x, Measurable (f x))
    (hf : IsGaussianProcess f P) {m : T → ℝ} {k : T → T → ℝ}
    (hm : ∀ x, ∫ ω, f x ω ∂P = m x)
    (hk : ∀ x x', ∫ ω, (f x ω - m x) * (f x' ω - m x') ∂P = k x x') :
    ∃ hK : IsCovarianceKernel k, P.map (fun ω x ↦ f x ω) = gaussianProcessLaw m k hK := by
  refine map_eq_gaussianProcessLaw_of_isGaussianProcess hf_meas hf hm fun x x' ↦ ?_
  rw [covariance, hm x, hm x', hk x x']

/-- Two measurable real-valued Gaussian processes with identical mean and covariance functions have
identical path-space laws on `T → ℝ`. -/
theorem gaussianProcess_pathLaw_eq_of_mean_cov_eq {T Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {f₁ : T → Ω₁ → ℝ} {f₂ : T → Ω₂ → ℝ}
    (hf₁_meas : ∀ x, Measurable (f₁ x)) (hf₂_meas : ∀ x, Measurable (f₂ x))
    (hf₁ : IsGaussianProcess f₁ P₁) (hf₂ : IsGaussianProcess f₂ P₂)
    (hm : ∀ x, ∫ ω, f₁ x ω ∂P₁ = ∫ ω, f₂ x ω ∂P₂)
    (hk : ∀ x x',
      ∫ ω, (f₁ x ω - ∫ ω', f₁ x ω' ∂P₁) * (f₁ x' ω - ∫ ω', f₁ x' ω' ∂P₁) ∂P₁ =
        ∫ ω, (f₂ x ω - ∫ ω', f₂ x ω' ∂P₂) * (f₂ x' ω - ∫ ω', f₂ x' ω' ∂P₂) ∂P₂) :
    P₁.map (fun ω x ↦ f₁ x ω) = P₂.map (fun ω x ↦ f₂ x ω) := by
  obtain ⟨_, heq₁⟩ := gaussianProcess_map_eq_gaussianProcessLaw hf₁_meas hf₁
    (m := fun x ↦ ∫ ω, f₁ x ω ∂P₁)
    (k := fun x x' ↦ ∫ ω, (f₁ x ω - ∫ ω', f₁ x ω' ∂P₁) * (f₁ x' ω - ∫ ω', f₁ x' ω' ∂P₁) ∂P₁)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨_, heq₂⟩ := gaussianProcess_map_eq_gaussianProcessLaw hf₂_meas hf₂
    (m := fun x ↦ ∫ ω, f₁ x ω ∂P₁)
    (k := fun x x' ↦ ∫ ω, (f₁ x ω - ∫ ω', f₁ x ω' ∂P₁) * (f₁ x' ω - ∫ ω', f₁ x' ω' ∂P₁) ∂P₁)
    (fun x ↦ (hm x).symm) (fun x x' ↦
      calc ∫ ω, (f₂ x ω - ∫ ω', f₁ x ω' ∂P₁) * (f₂ x' ω - ∫ ω', f₁ x' ω' ∂P₁) ∂P₂
        _ = ∫ ω, (f₂ x ω - ∫ ω', f₂ x ω' ∂P₂) * (f₂ x' ω - ∫ ω', f₂ x' ω' ∂P₂) ∂P₂ := by
          simp_rw [hm x, hm x']
        _ = _ := (hk x x').symm)
  exact heq₁.trans heq₂.symm

/-- For `0 < σ_n` and `Sp.PosDef`, the Bayesian feature-map posterior process
$f(x)(w) = \langle \phi(x), w \rangle_{\mathbb{R}}$ on
$(\mathbb{R}^M, \mathcal{N}(\bar{w}, A^{-1}))$ satisfies
`ProbabilityTheory.IsMeanCovGaussianProcess` with mean $x \mapsto \phi(x)^T \bar{w}$ and covariance
kernel $(x, x') \mapsto \phi(x)^T A^{-1} \phi(x')$. -/
theorem isMeanCovGaussianProcess_featurePosterior {α : Type*} {M n : ℕ} {σ_n : ℝ}
    {Sp : Matrix (Fin M) (Fin M) ℝ} (hσ : 0 < σ_n) (hSp : Sp.PosDef)
    (ϕ : α → Fin M → ℝ) (Φ : Matrix (Fin M) (Fin n) ℝ) (y : Fin n → ℝ) :
    IsMeanCovGaussianProcess
      (fun x (w : EuclideanSpace ℝ (Fin M)) ↦ ⟪toLp 2 (ϕ x), w⟫_ℝ)
      (fun x ↦ ϕ x ⬝ᵥ gpPosteriorMean σ_n Sp Φ y)
      (fun x x' ↦ ϕ x ⬝ᵥ ((gpPosteriorPrecision σ_n Sp Φ)⁻¹ *ᵥ ϕ x'))
      (multivariateGaussian (toLp 2 (gpPosteriorMean σ_n Sp Φ y))
        (gpPosteriorPrecision σ_n Sp Φ)⁻¹) := by
  set P := multivariateGaussian (toLp 2 (gpPosteriorMean σ_n Sp Φ y))
    (gpPosteriorPrecision σ_n Sp Φ)⁻¹
  refine ⟨⟨fun I ↦ ?_⟩, fun x ↦ ?_, fun x x' ↦ ?_⟩
  · let L_I : EuclideanSpace ℝ (Fin M) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i : I ↦ innerSL ℝ (toLp 2 (ϕ i.1))
    exact (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun L_I
  · let Lx : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := innerSL ℝ (toLp 2 (ϕ x))
    change P[Lx] = ϕ x ⬝ᵥ gpPosteriorMean σ_n Sp Φ y
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian]
    change ⟪toLp 2 (ϕ x), toLp 2 (gpPosteriorMean σ_n Sp Φ y)⟫_ℝ = _
    rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian (posDef_inv_gpPosteriorPrecision hσ hSp Φ).posSemidef]

end GaussianProcessCharacterization

/-! ### 4. Tree-Structured Parzen Estimator (TPE) -/

section TreeStructuredParzenEstimator

variable {α : Type*}

/-- TPE thresholded conditional hyperparameter density $p(x \mid y)$, equal to $l(x)$ when
$y < y^*$ and $g(x)$ when $y \ge y^*$. -/
noncomputable def tpeCondDensity (yStar : ℝ) (l g : α → ℝ) (x : α) (y : ℝ) : ℝ :=
  if y < yStar then l x else g x

theorem tpeCondDensity_def (yStar : ℝ) (l g : α → ℝ) (x : α) :
    tpeCondDensity yStar l g x = fun y ↦ if y < yStar then l x else g x := by rfl

theorem tpeCondDensity_apply (yStar : ℝ) (l g : α → ℝ) (x : α) (y : ℝ) :
    tpeCondDensity yStar l g x y = if y < yStar then l x else g x := by rfl

@[simp] theorem tpeCondDensity_of_lt {y yStar : ℝ} (hy : y < yStar) (l g : α → ℝ) (x : α) :
    tpeCondDensity yStar l g x y = l x := by simp [tpeCondDensity_apply, hy]

@[simp] theorem tpeCondDensity_of_ge {y yStar : ℝ} (hy : yStar ≤ y) (l g : α → ℝ) (x : α) :
    tpeCondDensity yStar l g x y = g x := by simp [tpeCondDensity_apply, not_lt.mpr hy]

/-- TPE marginal hyperparameter density $p(x) = \int_{\mathbb{R}} p(x \mid y)\,p(y)\,\mathrm{d}y$.
-/
noncomputable def tpeMarginalX (yStar : ℝ) (l g : α → ℝ) (pY : ℝ → ℝ) (x : α) : ℝ :=
  ∫ y : ℝ, tpeCondDensity yStar l g x y * pY y

theorem tpeMarginalX_def (yStar : ℝ) (l g : α → ℝ) (pY : ℝ → ℝ) :
    tpeMarginalX yStar l g pY = fun x ↦ ∫ y : ℝ, tpeCondDensity yStar l g x y * pY y := by rfl

@[simp] theorem tpeMarginalX_apply (yStar : ℝ) (l g : α → ℝ) (pY : ℝ → ℝ) (x : α) :
    tpeMarginalX yStar l g pY x = ∫ y : ℝ, tpeCondDensity yStar l g x y * pY y := by rfl

/-- Bayes-rule TPE conditional loss density $p(y \mid x) = p(x \mid y)\,p(y) / p(x)$. -/
noncomputable def tpePosteriorDensity (yStar : ℝ) (l g : α → ℝ) (pY : ℝ → ℝ)
    (x : α) (y : ℝ) : ℝ := (tpeCondDensity yStar l g x y * pY y) / tpeMarginalX yStar l g pY x

theorem tpePosteriorDensity_def (yStar : ℝ) (l g : α → ℝ) (pY : ℝ → ℝ) (x : α) :
    tpePosteriorDensity yStar l g pY x =
      fun y ↦ (tpeCondDensity yStar l g x y * pY y) / tpeMarginalX yStar l g pY x := by rfl

@[simp] theorem tpePosteriorDensity_apply (yStar : ℝ) (l g : α → ℝ) (pY : ℝ → ℝ)
    (x : α) (y : ℝ) : tpePosteriorDensity yStar l g pY x y =
      (tpeCondDensity yStar l g x y * pY y) / tpeMarginalX yStar l g pY x := by rfl

/-- TPE Expected Improvement $\mathrm{EI}_{y^*}(x)$ defined via `expectedImprovementIntegral` of
the Bayes-rule conditional loss density `tpePosteriorDensity`. -/
noncomputable def tpeExpectedImprovement (yStar : ℝ) (l g : α → ℝ) (pY : ℝ → ℝ) (x : α) : ℝ :=
  expectedImprovementIntegral yStar (tpePosteriorDensity yStar l g pY x)

theorem tpeExpectedImprovement_def (yStar : ℝ) (l g : α → ℝ) (pY : ℝ → ℝ) :
    tpeExpectedImprovement yStar l g pY =
      fun x ↦ expectedImprovementIntegral yStar (tpePosteriorDensity yStar l g pY x) := by rfl

/-- TPE marginal identity $p(x) = \gamma\,l(x) + (1 - \gamma)\,g(x)$ for quantile
$\gamma = \int_{(-\infty, y^*)} p(y)\,\mathrm{d}y$ of a normalized loss density `pY`. -/
theorem tpe_marginal_eq {yStar γ : ℝ} {pY : ℝ → ℝ} (hpY : Integrable pY)
    (hpY_int : ∫ y : ℝ, pY y = 1) (hγ : ∫ y in Iio yStar, pY y = γ) (l g : α → ℝ) (x : α) :
    ∫ y : ℝ, tpeCondDensity yStar l g x y * pY y = γ * l x + (1 - γ) * g x := by
  have hpart : ∀ y : ℝ, (Iio yStar).indicator pY y + (Ici yStar).indicator pY y = pY y := fun y ↦ by
    by_cases hy : y < yStar
    · rw [indicator_of_mem (mem_Iio.mpr hy),
        indicator_of_notMem (by simpa [mem_Ici] using hy), add_zero]
    · rw [indicator_of_notMem (by simpa [mem_Iio] using hy),
        indicator_of_mem (mem_Ici.mpr (not_lt.mp hy)), zero_add]
  have hIio_int : Integrable ((Iio yStar).indicator pY) := hpY.indicator measurableSet_Iio
  have hIci_int : Integrable ((Ici yStar).indicator pY) := hpY.indicator measurableSet_Ici
  have hIci_eq : ∫ y in Ici yStar, pY y = 1 - γ := by
    have hsum : (∫ y, (Iio yStar).indicator pY y + (Ici yStar).indicator pY y) = ∫ y, pY y :=
      integral_congr_ae (ae_of_all volume hpart)
    rw [integral_add hIio_int hIci_int, integral_indicator measurableSet_Iio,
      integral_indicator measurableSet_Ici, hγ, hpY_int] at hsum
    linarith
  have hpt : (fun y : ℝ ↦ tpeCondDensity yStar l g x y * pY y) =
      fun y ↦ l x * (Iio yStar).indicator pY y + g x * (Ici yStar).indicator pY y := by
    ext y; by_cases hy : y < yStar
    · rw [tpeCondDensity_of_lt hy, indicator_of_mem (mem_Iio.mpr hy),
        indicator_of_notMem (by simpa [mem_Ici] using hy), mul_zero, add_zero]
    · rw [tpeCondDensity_of_ge (not_lt.mp hy), indicator_of_notMem (by simpa [mem_Iio] using hy),
        indicator_of_mem (mem_Ici.mpr (not_lt.mp hy)), mul_zero, zero_add]
  rw [hpt, integral_add (hIio_int.const_mul _) (hIci_int.const_mul _), integral_const_mul,
    integral_const_mul, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ici, hγ, hIci_eq]; ring

/-- TPE Expected Improvement numerator identity:
$\int_{\mathbb{R}} \max(y^* - y, 0)\,p(x \mid y)\,p(y)\,\mathrm{d}y =
l(x)\,(y^* \gamma - \int_{(-\infty, y^*)} y\,p(y)\,\mathrm{d}y)$. -/
theorem tpe_numerator_eq {yStar γ : ℝ} {pY : ℝ → ℝ} (hpY : Integrable pY)
    (hym : IntegrableOn (fun y ↦ y * pY y) (Iio yStar))
    (hγ : ∫ y in Iio yStar, pY y = γ) (l g : α → ℝ) (x : α) :
    ∫ y : ℝ, max (yStar - y) 0 * (tpeCondDensity yStar l g x y * pY y) =
      l x * (yStar * γ - ∫ y in Iio yStar, y * pY y) := by
  have hpt : (fun y : ℝ ↦ max (yStar - y) 0 * (tpeCondDensity yStar l g x y * pY y)) =
      (Iio yStar).indicator (fun y ↦ l x * (yStar * pY y - y * pY y)) := by
    ext y; by_cases hy : y < yStar
    · rw [tpeCondDensity_of_lt hy, indicator_of_mem (mem_Iio.mpr hy),
        max_eq_left (sub_nonneg.mpr hy.le)]; ring
    · rw [indicator_of_notMem (by simpa [mem_Iio] using hy),
        max_eq_right (sub_nonpos.mpr (not_lt.mp hy)), zero_mul]
  rw [hpt, integral_indicator measurableSet_Iio, integral_const_mul,
    integral_sub (hpY.integrableOn.const_mul yStar) hym, integral_const_mul, hγ]

/-- **TPE Expected Improvement Closed Forms**: for $0 < \gamma < 1$, $l(x) > 0$, and $g(x) \ge 0$,
`tpeExpectedImprovement` equals both the rational formula and the inverse-ratio formula with
strictly positive denominators. -/
theorem tpe_expectedImprovement_eq {yStar γ : ℝ} {pY : ℝ → ℝ} (hpY : Integrable pY)
    (hpY_int : ∫ y : ℝ, pY y = 1) (hym : IntegrableOn (fun y ↦ y * pY y) (Iio yStar))
    (hγ : ∫ y in Iio yStar, pY y = γ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {l g : α → ℝ} {x : α} (hl : 0 < l x) (hg : 0 ≤ g x) :
    tpeExpectedImprovement yStar l g pY x =
        (l x * (yStar * γ - ∫ y in Iio yStar, y * pY y)) / (γ * l x + (1 - γ) * g x) ∧
      tpeExpectedImprovement yStar l g pY x =
        (yStar * γ - ∫ y in Iio yStar, y * pY y) * (γ + (g x / l x) * (1 - γ))⁻¹ := by
  have hmarg : tpeMarginalX yStar l g pY x = γ * l x + (1 - γ) * g x :=
    tpe_marginal_eq hpY hpY_int hγ l g x
  have hden_ne : γ * l x + (1 - γ) * g x ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos hγ0 hl) (mul_nonneg (sub_nonneg.mpr hγ1.le) hg)).ne'
  have hd_ne : γ + (g x / l x) * (1 - γ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hγ0 (mul_nonneg (div_nonneg hg hl.le) (sub_nonneg.mpr hγ1.le))).ne'
  have hrat : tpeExpectedImprovement yStar l g pY x =
      (l x * (yStar * γ - ∫ y in Iio yStar, y * pY y)) / (γ * l x + (1 - γ) * g x) := by
    rw [tpeExpectedImprovement, expectedImprovementIntegral_def]
    simp only [tpePosteriorDensity_apply, ← mul_div_assoc]
    rw [integral_div, hmarg, tpe_numerator_eq hpY hym hγ l g x]
  refine ⟨hrat, hrat.trans ?_⟩
  have hl_ne : l x ≠ 0 := hl.ne'
  field_simp [hden_ne, hd_ne, hl_ne]

/-- Strict positivity $0 < y^* \gamma - \int_{(-\infty, y^*)} y\,p(y)\,\mathrm{d}y$ of the TPE
Expected Improvement scale factor whenever `pY ≥ 0` and $0 < \gamma = \int_{(-\infty, y^*)} p(y)$.
-/
theorem tpe_scale_pos {yStar γ : ℝ} {pY : ℝ → ℝ} (hpY_nonneg : ∀ y, 0 ≤ pY y)
    (hpY : IntegrableOn pY (Iio yStar)) (hym : IntegrableOn (fun y ↦ y * pY y) (Iio yStar))
    (hγ : ∫ y in Iio yStar, pY y = γ) (hγ0 : 0 < γ) :
    0 < yStar * γ - ∫ y in Iio yStar, y * pY y := by
  have hlin : (fun y ↦ (yStar - y) * pY y) = fun y ↦ yStar * pY y - y * pY y := by ext y; ring
  have hdiff_int : IntegrableOn (fun y ↦ (yStar - y) * pY y) (Iio yStar) := by
    rw [hlin]; exact (hpY.const_mul yStar).sub hym
  have hdiff_eq : yStar * γ - ∫ y in Iio yStar, y * pY y =
      ∫ y in Iio yStar, (yStar - y) * pY y := by
    rw [hlin, integral_sub (hpY.const_mul yStar) hym, integral_const_mul, hγ]
  rw [hdiff_eq]
  have hnn_pY : 0 ≤ᵐ[volume.restrict (Iio yStar)] pY := ae_of_all _ hpY_nonneg
  have hnn_diff : 0 ≤ᵐ[volume.restrict (Iio yStar)] fun y ↦ (yStar - y) * pY y := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    exact mul_nonneg (sub_nonneg.mpr (mem_Iio.mp hy).le) (hpY_nonneg y)
  have hsupp_pos : 0 < volume (Function.support pY ∩ Iio yStar) := by
    rw [← setIntegral_pos_iff_support_of_nonneg_ae hnn_pY hpY, hγ]; exact hγ0
  have hsupp_eq : Function.support (fun y ↦ (yStar - y) * pY y) ∩ Iio yStar =
      Function.support pY ∩ Iio yStar := by
    ext y; simp only [mem_inter_iff, Function.mem_support, mem_Iio, mul_ne_zero_iff]
    exact ⟨fun ⟨⟨_, hp⟩, hy⟩ ↦ ⟨hp, hy⟩, fun ⟨hp, hy⟩ ↦ ⟨⟨sub_ne_zero.mpr hy.ne', hp⟩, hy⟩⟩
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn_diff hdiff_int, hsupp_eq]; exact hsupp_pos

/-- **TPE Expected Improvement Ranking Equivalence**: under valid TPE quantile hypotheses
(`0 < γ < 1`), for candidates with `0 < l xᵢ` and `0 ≤ g xᵢ`, `tpeExpectedImprovement` is larger
at `x₂` than at `x₁` if and only if `g x₂ / l x₂ ≤ g x₁ / l x₁`. -/
theorem tpe_expectedImprovement_le_iff_ratio_ge {yStar γ : ℝ} {pY : ℝ → ℝ}
    (hpY_nonneg : ∀ y, 0 ≤ pY y) (hpY : Integrable pY) (hpY_int : ∫ y : ℝ, pY y = 1)
    (hym : IntegrableOn (fun y ↦ y * pY y) (Iio yStar))
    (hγ : ∫ y in Iio yStar, pY y = γ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {l g : α → ℝ} {x₁ x₂ : α} (hl₁ : 0 < l x₁) (hl₂ : 0 < l x₂)
    (hg₁ : 0 ≤ g x₁) (hg₂ : 0 ≤ g x₂) :
    tpeExpectedImprovement yStar l g pY x₁ ≤ tpeExpectedImprovement yStar l g pY x₂ ↔
      g x₂ / l x₂ ≤ g x₁ / l x₁ := by
  have hc : 0 < yStar * γ - ∫ y in Iio yStar, y * pY y :=
    tpe_scale_pos hpY_nonneg hpY.integrableOn hym hγ hγ0
  have h1mp : 0 < 1 - γ := sub_pos.mpr hγ1
  have hd₁ : 0 < γ + (g x₁ / l x₁) * (1 - γ) :=
    add_pos_of_pos_of_nonneg hγ0 (mul_nonneg (div_nonneg hg₁ hl₁.le) h1mp.le)
  have hd₂ : 0 < γ + (g x₂ / l x₂) * (1 - γ) :=
    add_pos_of_pos_of_nonneg hγ0 (mul_nonneg (div_nonneg hg₂ hl₂.le) h1mp.le)
  rw [(tpe_expectedImprovement_eq hpY hpY_int hym hγ hγ0 hγ1 hl₁ hg₁).2,
    (tpe_expectedImprovement_eq hpY hpY_int hym hγ hγ0 hγ1 hl₂ hg₂).2,
    mul_le_mul_iff_of_pos_left hc, inv_le_inv₀ hd₁ hd₂, add_le_add_iff_left,
    mul_le_mul_iff_of_pos_right h1mp]

/-- Maximizing `tpeExpectedImprovement` over a candidate set `C` on which `0 < l x` and `0 ≤ g x`
is equivalent to minimizing the TPE score `x ↦ g x / l x` over `C`. -/
theorem isMaxOn_tpeExpectedImprovement_iff_isMinOn_ratio {yStar γ : ℝ} {pY : ℝ → ℝ}
    (hpY_nonneg : ∀ y, 0 ≤ pY y) (hpY : Integrable pY) (hpY_int : ∫ y : ℝ, pY y = 1)
    (hym : IntegrableOn (fun y ↦ y * pY y) (Iio yStar))
    (hγ : ∫ y in Iio yStar, pY y = γ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {l g : α → ℝ} {C : Set α} {x₀ : α} (hx₀ : x₀ ∈ C)
    (hl : ∀ x ∈ C, 0 < l x) (hg : ∀ x ∈ C, 0 ≤ g x) :
    IsMaxOn (tpeExpectedImprovement yStar l g pY) C x₀ ↔ IsMinOn (fun x ↦ g x / l x) C x₀ :=
  forall₂_congr fun x hx ↦
    tpe_expectedImprovement_le_iff_ratio_ge hpY_nonneg hpY hpY_int hym hγ hγ0 hγ1
      (hl x hx) (hl x₀ hx₀) (hg x hx) (hg x₀ hx₀)

/-- Intended-domain non-vacuity check: `gaussianPDFReal 0 1` at `yStar = 0` (`γ = 1 / 2`) jointly
satisfies all TPE hypotheses, and `polyFeatureMap 1` on `Fin 2` inhabits the Bayesian GP theorems.
-/
theorem exists_bayesianGP_and_tpe_nonvacuous_witness :
    ∃ (pY : ℝ → ℝ) (γ : ℝ),
      (∀ y, 0 ≤ pY y) ∧ Integrable pY ∧ (∫ y : ℝ, pY y = 1) ∧
      IntegrableOn (fun y ↦ y * pY y) (Iio (0 : ℝ)) ∧
      (∫ y in Iio (0 : ℝ), pY y = γ) ∧ 0 < γ ∧ γ < 1 ∧
      (gpPosteriorPrecision 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (featureDesignMatrix (polyFeatureMap 1) ![0, 1])).PosDef := by
  refine ⟨gaussianPDFReal 0 1, 1 / 2, fun y ↦ gaussianPDFReal_nonneg 0 1 y,
    integrable_gaussianPDFReal 0 1, integral_gaussianPDFReal_eq_one 0 one_ne_zero, ?_, ?_,
    by norm_num, by norm_num, posDef_gpPosteriorPrecision zero_lt_one Matrix.PosDef.one _⟩
  · have hmem : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul (μ := 0) (v := 1) one_ne_zero]
      at hmem
    exact (hmem.congr (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])).integrableOn
  · have hIio_eq : ∫ y in Iio (0 : ℝ), gaussianPDFReal 0 1 y =
        ∫ y in Iic (0 : ℝ), gaussianPDFReal 0 1 y := setIntegral_congr_set Iio_ae_eq_Iic
    have hcdf : ∫ y in Iic (0 : ℝ), gaussianPDFReal 0 1 y = cdf (gaussianReal 0 1) 0 := by
      rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun z _ ↦
          gaussianPDFReal_nonneg 0 1 z)]
    have h0 : cdf (gaussianReal 0 1) 0 = gaussianProbImprovement 0 0 1 := by
      rw [gaussianProbImprovement_def, standardizedImprovement_self]
    rw [hIio_eq, hcdf, h0, gaussianProbImprovement_self]

end TreeStructuredParzenEstimator

end Papers.arxiv_2405_08824
