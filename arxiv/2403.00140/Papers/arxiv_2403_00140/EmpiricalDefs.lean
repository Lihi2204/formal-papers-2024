module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.WeakConvergence.MultivariateCdf
public import PaperLib.Statistics.Resampling.Bootstrap
public import Papers.arxiv_2403_00140.Defs

/-!
# Empirical Estimators, Two-Cohort Sampling, and Stratified Bootstrap Definitions

This module defines the finite-sample empirical group and pooled moments, method-of-moments and
optimal-transport estimators, two-cohort stratified sampling laws, simple linear regression
($d = 1$) closed-form estimators and asymptotic variance, and the conditional stratified bootstrap
law and percentile confidence intervals studied in Polina Arsenteva, Mohamed Amine Benadjaoud, and
Hervé Cardot, *"Bootstrap inference for linear regression between variables that are never jointly
observed: application in in vivo experiments"*, `arXiv:2403.00140v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00140.sampleGroupMeanY`, `Papers.arxiv_2403_00140.sampleGroupMeanX`,
  `Papers.arxiv_2403_00140.sampleGroupVarY`, `Papers.arxiv_2403_00140.sampleGroupStdY`,
  `Papers.arxiv_2403_00140.sampleGroupCovX`, `Papers.arxiv_2403_00140.pooledSampleMeanY`,
  `Papers.arxiv_2403_00140.pooledSampleMeanX`, `Papers.arxiv_2403_00140.pooledSampleVarY`,
  `Papers.arxiv_2403_00140.pooledSampleCovX`: empirical within-group and pooled moments.
- `Papers.arxiv_2403_00140.momentBetaEst`, `Papers.arxiv_2403_00140.momentSigmaSqEst`,
  `Papers.arxiv_2403_00140.otEmpiricalLoss`, `Papers.arxiv_2403_00140.IsOtEstimator`:
  empirical moment and optimal transport estimators.
- `Papers.arxiv_2403_00140.IsTwoCohortSample`, `Papers.arxiv_2403_00140.prefixX`,
  `Papers.arxiv_2403_00140.prefixY`: independent two-cohort sampling sequences and finite-sample
  prefixes.
- `Papers.arxiv_2403_00140.weightedMean1D`, `Papers.arxiv_2403_00140.weightedVar1D`,
  `Papers.arxiv_2403_00140.weightedCov1D`, `Papers.arxiv_2403_00140.simpleSlopeEst`,
  `Papers.arxiv_2403_00140.simpleInterceptEst`, `Papers.arxiv_2403_00140.simpleSlopeAsympVar`:
  simple linear regression ($d = 1$) moment estimators and asymptotic slope variance.
- `Papers.arxiv_2403_00140.stratifiedBootstrapSampleLaw`,
  `Papers.arxiv_2403_00140.bootstrapPercentileLower`,
  `Papers.arxiv_2403_00140.bootstrapPercentileUpper`,
  `Papers.arxiv_2403_00140.bootstrapPercentileCI`: conditional stratified bootstrap law and
  percentile confidence intervals.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v1`).

- `\label{def:estmom_no_w}`, `\label{def:estmom0}`
  (`Vivo_LR_11-24.tex:185-221`): `sampleGroupMeanY`, `sampleGroupMeanX`, `sampleGroupVarY`,
  `sampleGroupStdY`, `sampleGroupCovX`, `totalObs`, `minSampleSize`, `pooledSampleMeanY`,
  `pooledSampleMeanX`, `pooledSampleVarY`, `pooledSampleCovX`, `momentBetaEst`,
  `momentSigmaSqEst`.
- `\label{eq:wass_gn}` (`Vivo_LR_11-24.tex:224-233`): `otEmpiricalLoss`, `IsOtEstimator`.
- `Vivo_LR_11-24.tex:284-313`: `weightedMean1D`, `weightedVar1D`, `weightedCov1D`,
  `simpleSlopeEst`, `simpleInterceptEst`, `simpleSlopeAsympVar`.
- `Vivo_LR_11-24.tex:317-330`: `IsTwoCohortSample`, `stratifiedBootstrapSampleLaw`,
  `bootstrapPercentileLower`, `bootstrapPercentileUpper`, `bootstrapPercentileCI`.

## Formalization Notes

None in definitions; statement-level repairs are proved in downstream modules and documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_00140

open MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace ENNReal NNReal

section EmpiricalMomentsAndEstimators

/-- Empirical mean $\widehat{\mu}_Y^k = (n_y^k)^{-1} \sum_{i=1}^{n_y^k} Y_i^k$ of $Y$ in group
$k$. -/
noncomputable def sampleGroupMeanY {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) : ℝ :=
  (ny k : ℝ)⁻¹ * ∑ i : Fin (ny k), ySample k i

lemma sampleGroupMeanY_def {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    sampleGroupMeanY ySample = fun k ↦ (ny k : ℝ)⁻¹ * ∑ i : Fin (ny k), ySample k i := by
  rfl

@[simp]
lemma sampleGroupMeanY_apply {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    sampleGroupMeanY ySample k = (ny k : ℝ)⁻¹ * ∑ i : Fin (ny k), ySample k i := by
  rfl

/-- Empirical mean vector $\widehat{\boldsymbol{\mu}}_X^k = (n_x^k)^{-1} \sum_{i=1}^{n_x^k}
\mathbf{X}_i^k$ of $\mathbf{X}$ in group $k$. -/
noncomputable def sampleGroupMeanX {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  (nx k : ℝ)⁻¹ • ∑ i : Fin (nx k), xSample k i

lemma sampleGroupMeanX_def {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) :
    sampleGroupMeanX xSample = fun k ↦ (nx k : ℝ)⁻¹ • ∑ i : Fin (nx k), xSample k i := by
  rfl

@[simp]
lemma sampleGroupMeanX_apply {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    sampleGroupMeanX xSample k = (nx k : ℝ)⁻¹ • ∑ i : Fin (nx k), xSample k i := by
  rfl

/-- Empirical variance $\widehat{\sigma}_{Y,k}^2 = (n_y^k)^{-1} \sum_{i=1}^{n_y^k} (Y_i^k)^2 -
(\widehat{\mu}_Y^k)^2$ in group $k$. -/
noncomputable def sampleGroupVarY {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) : ℝ :=
  (ny k : ℝ)⁻¹ * (∑ i : Fin (ny k), (ySample k i) ^ 2) - (sampleGroupMeanY ySample k) ^ 2

lemma sampleGroupVarY_def {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    sampleGroupVarY ySample =
      fun k ↦ (ny k : ℝ)⁻¹ * (∑ i : Fin (ny k), (ySample k i) ^ 2) -
        (sampleGroupMeanY ySample k) ^ 2 := by
  rfl

@[simp]
lemma sampleGroupVarY_apply {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    sampleGroupVarY ySample k =
      (ny k : ℝ)⁻¹ * (∑ i : Fin (ny k), (ySample k i) ^ 2) -
        (sampleGroupMeanY ySample k) ^ 2 := by
  rfl

/-- Empirical standard deviation $\widehat{\sigma}_{Y,k} = \sqrt{\widehat{\sigma}_{Y,k}^2}$ in
group $k$. -/
noncomputable def sampleGroupStdY {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) : ℝ :=
  √(sampleGroupVarY ySample k)

lemma sampleGroupStdY_def {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    sampleGroupStdY ySample = fun k ↦ √(sampleGroupVarY ySample k) := by
  rfl

@[simp]
lemma sampleGroupStdY_apply {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    sampleGroupStdY ySample k = √(sampleGroupVarY ySample k) := by
  rfl

/-- Empirical covariance matrix
$\widehat{\boldsymbol{\Gamma}}_X^k = (n_x^k)^{-1} \sum_{i=1}^{n_x^k} \mathbf{X}_i^k
(\mathbf{X}_i^k)^\top - \widehat{\boldsymbol{\mu}}_X^k (\widehat{\boldsymbol{\mu}}_X^k)^\top$
in group $k$. -/
noncomputable def sampleGroupCovX {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦
    (nx k : ℝ)⁻¹ * (∑ i : Fin (nx k), xSample k i r * xSample k i c) -
      sampleGroupMeanX xSample k r * sampleGroupMeanX xSample k c

lemma sampleGroupCovX_def {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) :
    sampleGroupCovX xSample = fun k ↦ Matrix.of fun r c ↦
      (nx k : ℝ)⁻¹ * (∑ i : Fin (nx k), xSample k i r * xSample k i c) -
        sampleGroupMeanX xSample k r * sampleGroupMeanX xSample k c := by
  rfl

@[simp]
lemma sampleGroupCovX_apply {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (r c : Fin d) :
    sampleGroupCovX xSample k r c =
      (nx k : ℝ)⁻¹ * (∑ i : Fin (nx k), xSample k i r * xSample k i c) -
        sampleGroupMeanX xSample k r * sampleGroupMeanX xSample k c := by
  rfl

/-- Total number of observations $N = \sum_{k=1}^K n^k$ across all $K$ groups. -/
def totalObs {K : ℕ} (n : Fin K → ℕ) : ℕ :=
  ∑ k : Fin K, n k

lemma totalObs_def {K : ℕ} (n : Fin K → ℕ) :
    totalObs n = ∑ k : Fin K, n k := by
  rfl

@[simp]
lemma totalObs_apply {K : ℕ} (n : Fin K → ℕ) :
    totalObs n = ∑ k : Fin K, n k := by
  rfl

/-- Smallest sample size $n_{\min} = \min(n_y^1, \dots, n_y^K, n_x^1, \dots, n_x^K)$ across all
groups and both cohorts when $K \ge 1$. -/
def minSampleSize {K : ℕ} [NeZero K] (nx ny : Fin K → ℕ) : ℕ :=
  min (Finset.univ.inf' Finset.univ_nonempty nx) (Finset.univ.inf' Finset.univ_nonempty ny)

lemma minSampleSize_def {K : ℕ} [NeZero K] (nx ny : Fin K → ℕ) :
    minSampleSize nx ny =
      min (Finset.univ.inf' Finset.univ_nonempty nx)
        (Finset.univ.inf' Finset.univ_nonempty ny) := by
  rfl

/-- Total pooled empirical mean
$\widehat{\mu}_Y = N_y^{-1} \sum_{k=1}^K n_y^k \widehat{\mu}_Y^k$. -/
noncomputable def pooledSampleMeanY {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) : ℝ :=
  (totalObs ny : ℝ)⁻¹ * ∑ k : Fin K, (ny k : ℝ) * sampleGroupMeanY ySample k

lemma pooledSampleMeanY_def {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    pooledSampleMeanY ySample =
      (totalObs ny : ℝ)⁻¹ * ∑ k : Fin K, (ny k : ℝ) * sampleGroupMeanY ySample k := by
  rfl

/-- Total pooled empirical mean vector $\widehat{\boldsymbol{\mu}}_X = N_x^{-1} \sum_{k=1}^K n_x^k
\widehat{\boldsymbol{\mu}}_X^k$. -/
noncomputable def pooledSampleMeanX {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (totalObs nx : ℝ)⁻¹ • ∑ k : Fin K, (nx k : ℝ) • sampleGroupMeanX xSample k

lemma pooledSampleMeanX_def {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) :
    pooledSampleMeanX xSample =
      (totalObs nx : ℝ)⁻¹ • ∑ k : Fin K, (nx k : ℝ) • sampleGroupMeanX xSample k := by
  rfl

/-- Total pooled empirical variance
$\widehat{\sigma}_Y^2 = N_y^{-1} \sum_{k=1}^K \sum_{i=1}^{n_y^k} (Y_i^k)^2 -
(\widehat{\mu}_Y)^2$. -/
noncomputable def pooledSampleVarY {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) : ℝ :=
  (totalObs ny : ℝ)⁻¹ * (∑ k : Fin K, ∑ i : Fin (ny k), (ySample k i) ^ 2) -
    (pooledSampleMeanY ySample) ^ 2

lemma pooledSampleVarY_def {K : ℕ} {ny : Fin K → ℕ}
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    pooledSampleVarY ySample =
      (totalObs ny : ℝ)⁻¹ * (∑ k : Fin K, ∑ i : Fin (ny k), (ySample k i) ^ 2) -
        (pooledSampleMeanY ySample) ^ 2 := by
  rfl

/-- Total pooled empirical covariance matrix
$\widehat{\boldsymbol{\Gamma}}_X = N_x^{-1} \sum_{k=1}^K \sum_{i=1}^{n_x^k} \mathbf{X}_i^k
(\mathbf{X}_i^k)^\top - \widehat{\boldsymbol{\mu}}_X \widehat{\boldsymbol{\mu}}_X^\top$. -/
noncomputable def pooledSampleCovX {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦
    (totalObs nx : ℝ)⁻¹ * (∑ k : Fin K, ∑ i : Fin (nx k), xSample k i r * xSample k i c) -
      pooledSampleMeanX xSample r * pooledSampleMeanX xSample c

lemma pooledSampleCovX_def {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) :
    pooledSampleCovX xSample = Matrix.of fun r c ↦
      (totalObs nx : ℝ)⁻¹ * (∑ k : Fin K, ∑ i : Fin (nx k), xSample k i r * xSample k i c) -
        pooledSampleMeanX xSample r * pooledSampleMeanX xSample c := by
  rfl

@[simp]
lemma pooledSampleCovX_apply {d K : ℕ} {nx : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) (r c : Fin d) :
    pooledSampleCovX xSample r c =
      (totalObs nx : ℝ)⁻¹ * (∑ k : Fin K, ∑ i : Fin (nx k), xSample k i r * xSample k i c) -
        pooledSampleMeanX xSample r * pooledSampleMeanX xSample c := by
  rfl

/-- Weighted method-of-moments estimator $\widehat{\boldsymbol{\beta}}^M =
(\widehat{\boldsymbol{\mu}}_{1,X}^\top \mathbf{w} \widehat{\boldsymbol{\mu}}_{1,X})^{-1}
\widehat{\boldsymbol{\mu}}_{1,X}^\top \mathbf{w} \widehat{\boldsymbol{\mu}}_Y$. -/
noncomputable def momentBetaEst {d K : ℕ} {nx ny : Fin K → ℕ} (w : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  momentMap w (sampleGroupMeanX xSample) (sampleGroupMeanY ySample)

lemma momentBetaEst_def {d K : ℕ} {nx ny : Fin K → ℕ} (w : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    momentBetaEst w xSample ySample =
      momentMap w (sampleGroupMeanX xSample) (sampleGroupMeanY ySample) := by
  rfl

/-- Method-of-moments noise-variance estimator
$\widehat{\sigma}_\epsilon^{2,M} = \widehat{\sigma}_Y^2 -
(\widehat{\boldsymbol{\beta}}_{-0}^M)^\top \widehat{\boldsymbol{\Gamma}}_X
\widehat{\boldsymbol{\beta}}_{-0}^M$. -/
noncomputable def momentSigmaSqEst {d K : ℕ} {nx ny : Fin K → ℕ} (w : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) : ℝ :=
  sigmaSqFromMoments (pooledSampleVarY ySample) (pooledSampleCovX xSample)
    (momentBetaEst w xSample ySample)

lemma momentSigmaSqEst_def {d K : ℕ} {nx ny : Fin K → ℕ} (w : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    momentSigmaSqEst w xSample ySample =
      sigmaSqFromMoments (pooledSampleVarY ySample) (pooledSampleCovX xSample)
        (momentBetaEst w xSample ySample) := by
  rfl

/-- Empirical optimal-transport loss functional $\varphi_n(\boldsymbol{\gamma}, \sigma^2)$. -/
noncomputable def otEmpiricalLoss {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  otLoss π (sampleGroupMeanX xSample) (sampleGroupMeanY ySample) (sampleGroupStdY ySample)
    (sampleGroupCovX xSample) θ

lemma otEmpiricalLoss_def {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    otEmpiricalLoss π xSample ySample =
      otLoss π (sampleGroupMeanX xSample) (sampleGroupMeanY ySample) (sampleGroupStdY ySample)
        (sampleGroupCovX xSample) := by
  rfl

@[simp]
lemma otEmpiricalLoss_apply {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otEmpiricalLoss π xSample ySample θ =
      otLoss π (sampleGroupMeanX xSample) (sampleGroupMeanY ySample) (sampleGroupStdY ySample)
        (sampleGroupCovX xSample) θ := by
  rfl

/-- Predicate stating that $\widehat{\boldsymbol{\theta}}^W = (\widehat{\boldsymbol{\beta}}^W,
\widehat{\sigma}_\epsilon^{2,W})$ minimizes $\varphi_n$ over the parameter set $\Theta$. -/
def IsOtEstimator {d K : ℕ} {nx ny : Fin K → ℕ} (Θ : Set (EuclideanSpace ℝ (Fin (d + 2))))
    (π : Fin K → ℝ) (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (θHat : EuclideanSpace ℝ (Fin (d + 2))) : Prop :=
  θHat ∈ Θ ∧
    ∀ θ ∈ Θ, otEmpiricalLoss π xSample ySample θHat ≤ otEmpiricalLoss π xSample ySample θ

lemma isOtEstimator_def {d K : ℕ} {nx ny : Fin K → ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))) (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (θHat : EuclideanSpace ℝ (Fin (d + 2))) :
    IsOtEstimator Θ π xSample ySample θHat =
      (θHat ∈ Θ ∧ ∀ θ ∈ Θ,
        otEmpiricalLoss π xSample ySample θHat ≤ otEmpiricalLoss π xSample ySample θ) := by
  rfl

@[simp]
lemma isOtEstimator_iff {d K : ℕ} {nx ny : Fin K → ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin (d + 2)))} {π : Fin K → ℝ}
    {xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)}
    {ySample : (k : Fin K) → Fin (ny k) → ℝ} {θHat : EuclideanSpace ℝ (Fin (d + 2))} :
    IsOtEstimator Θ π xSample ySample θHat ↔
      θHat ∈ Θ ∧ ∀ θ ∈ Θ,
        otEmpiricalLoss π xSample ySample θHat ≤ otEmpiricalLoss π xSample ySample θ := by
  rfl

end EmpiricalMomentsAndEstimators

section SamplingSimpleAndBootstrap

/-- Two-cohort stratified sampling model: on sampling space $(\Omega_s, P_s)$, the covariate
cohort sequences $(\mathbf{X}_i^k)_{i \in \mathbb{N}}$ and response cohort sequences
$(Y_i^k)_{i \in \mathbb{N}}$ are mutually independent across cohorts, across groups
$k \in \mathrm{Fin}\,K$, and across observations $i \in \mathbb{N}$, with marginal laws matching
the conditional laws of $\mathbf{X}$ and $Y$ given $G = k$ under $P$. -/
def IsTwoCohortSample {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) (Ps : Measure Ωs) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)) (Ys : Fin K → ℕ → Ωs → ℝ) : Prop :=
  (∀ k i, Measurable (Xs k i)) ∧ (∀ k i, Measurable (Ys k i)) ∧
    IndepFun (fun ω (k : Fin K) (i : ℕ) ↦ Xs k i ω) (fun ω (k : Fin K) (i : ℕ) ↦ Ys k i ω) Ps ∧
    iIndepFun (fun (k : Fin K) ω (i : ℕ) ↦ Xs k i ω) Ps ∧
    iIndepFun (fun (k : Fin K) ω (i : ℕ) ↦ Ys k i ω) Ps ∧
    (∀ k : Fin K, iIndepFun (Xs k) Ps) ∧
    (∀ k : Fin K, iIndepFun (Ys k) Ps) ∧
    (∀ (k : Fin K) (i : ℕ), HasLaw (Xs k i) ((P[|G ⁻¹' {k}]).map X) Ps) ∧
    (∀ (k : Fin K) (i : ℕ), HasLaw (Ys k i) ((P[|G ⁻¹' {k}]).map Y) Ps)

lemma isTwoCohortSample_def {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (P : Measure Ω) (Ps : Measure Ωs) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K)
    (Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)) (Ys : Fin K → ℕ → Ωs → ℝ) :
    IsTwoCohortSample P Ps X Y G Xs Ys =
      ((∀ k i, Measurable (Xs k i)) ∧ (∀ k i, Measurable (Ys k i)) ∧
        IndepFun (fun ω (k : Fin K) (i : ℕ) ↦ Xs k i ω)
          (fun ω (k : Fin K) (i : ℕ) ↦ Ys k i ω) Ps ∧
        iIndepFun (fun (k : Fin K) ω (i : ℕ) ↦ Xs k i ω) Ps ∧
        iIndepFun (fun (k : Fin K) ω (i : ℕ) ↦ Ys k i ω) Ps ∧
        (∀ k : Fin K, iIndepFun (Xs k) Ps) ∧
        (∀ k : Fin K, iIndepFun (Ys k) Ps) ∧
        (∀ (k : Fin K) (i : ℕ), HasLaw (Xs k i) ((P[|G ⁻¹' {k}]).map X) Ps) ∧
        (∀ (k : Fin K) (i : ℕ), HasLaw (Ys k i) ((P[|G ⁻¹' {k}]).map Y) Ps)) := by
  rfl

/-- Finite-sample prefix $(\mathbf{X}_0^k(\omega), \dots, \mathbf{X}_{n_x^k - 1}^k(\omega))_{k}$
extracted from infinite covariate sample paths. -/
def prefixX {Ωs : Type*} {d K : ℕ} (Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d))
    (nx : Fin K → ℕ) (ω : Ωs) (k : Fin K) (i : Fin (nx k)) : EuclideanSpace ℝ (Fin d) :=
  Xs k i.1 ω

lemma prefixX_def {Ωs : Type*} {d K : ℕ} (Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d))
    (nx : Fin K → ℕ) :
    prefixX Xs nx = fun ω k i ↦ Xs k i.1 ω := by
  rfl

@[simp]
lemma prefixX_apply {Ωs : Type*} {d K : ℕ} (Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d))
    (nx : Fin K → ℕ) (ω : Ωs) (k : Fin K) (i : Fin (nx k)) :
    prefixX Xs nx ω k i = Xs k i.1 ω := by
  rfl

/-- Finite-sample prefix $(Y_0^k(\omega), \dots, Y_{n_y^k - 1}^k(\omega))_{k}$ extracted from
infinite response sample paths. -/
def prefixY {Ωs : Type*} {K : ℕ} (Ys : Fin K → ℕ → Ωs → ℝ)
    (ny : Fin K → ℕ) (ω : Ωs) (k : Fin K) (i : Fin (ny k)) : ℝ :=
  Ys k i.1 ω

lemma prefixY_def {Ωs : Type*} {K : ℕ} (Ys : Fin K → ℕ → Ωs → ℝ) (ny : Fin K → ℕ) :
    prefixY Ys ny = fun ω k i ↦ Ys k i.1 ω := by
  rfl

@[simp]
lemma prefixY_apply {Ωs : Type*} {K : ℕ} (Ys : Fin K → ℕ → Ωs → ℝ)
    (ny : Fin K → ℕ) (ω : Ωs) (k : Fin K) (i : Fin (ny k)) :
    prefixY Ys ny ω k i = Ys k i.1 ω := by
  rfl

/-- Weighted group mean $\mu_{Z,w} = \sum_{k=1}^K w_k \mu_Z^k$ in the univariate setting. -/
def weightedMean1D {K : ℕ} (w μ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k * μ k

lemma weightedMean1D_def {K : ℕ} (w μ : Fin K → ℝ) :
    weightedMean1D w μ = ∑ k : Fin K, w k * μ k := by
  rfl

@[simp]
lemma weightedMean1D_apply {K : ℕ} (w μ : Fin K → ℝ) :
    weightedMean1D w μ = ∑ k : Fin K, w k * μ k := by
  rfl

/-- Weighted between-group variance $\mathrm{Var}_w(X) = \sum_{k=1}^K w_k (\mu_X^k - \mu_{X,w})^2$
in simple linear regression ($d = 1$). -/
def weightedVar1D {K : ℕ} (w μ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k * (μ k - weightedMean1D w μ) ^ 2

lemma weightedVar1D_def {K : ℕ} (w μ : Fin K → ℝ) :
    weightedVar1D w μ = ∑ k : Fin K, w k * (μ k - weightedMean1D w μ) ^ 2 := by
  rfl

@[simp]
lemma weightedVar1D_apply {K : ℕ} (w μ : Fin K → ℝ) :
    weightedVar1D w μ = ∑ k : Fin K, w k * (μ k - weightedMean1D w μ) ^ 2 := by
  rfl

/-- Weighted between-group covariance $\mathrm{Cov}_w(X, Y) =
\sum_{k=1}^K w_k \mu_X^k \mu_Y^k - \mu_{X,w} \mu_{Y,w}$ in simple linear regression ($d = 1$). -/
def weightedCov1D {K : ℕ} (w μX μY : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, w k * μX k * μY k) - weightedMean1D w μX * weightedMean1D w μY

lemma weightedCov1D_def {K : ℕ} (w μX μY : Fin K → ℝ) :
    weightedCov1D w μX μY =
      (∑ k : Fin K, w k * μX k * μY k) - weightedMean1D w μX * weightedMean1D w μY := by
  rfl

@[simp]
lemma weightedCov1D_apply {K : ℕ} (w μX μY : Fin K → ℝ) :
    weightedCov1D w μX μY =
      (∑ k : Fin K, w k * μX k * μY k) - weightedMean1D w μX * weightedMean1D w μY := by
  rfl

/-- Closed-form weighted moment slope estimator
$\widehat{\beta}_1 = \mathrm{Cov}_w(\widehat{X}, \widehat{Y}) / \mathrm{Var}_w(\widehat{X})$ in
simple linear regression ($d = 1$). -/
noncomputable def simpleSlopeEst {K : ℕ} (w μX μY : Fin K → ℝ) : ℝ :=
  weightedCov1D w μX μY / weightedVar1D w μX

lemma simpleSlopeEst_def {K : ℕ} (w μX μY : Fin K → ℝ) :
    simpleSlopeEst w μX μY = weightedCov1D w μX μY / weightedVar1D w μX := by
  rfl

@[simp]
lemma simpleSlopeEst_apply {K : ℕ} (w μX μY : Fin K → ℝ) :
    simpleSlopeEst w μX μY = weightedCov1D w μX μY / weightedVar1D w μX := by
  rfl

/-- Closed-form weighted moment intercept estimator
$\widehat{\beta}_0 = \widehat{\mu}_{Y,w} - \widehat{\beta}_1 \widehat{\mu}_{X,w}$ in simple linear
regression ($d = 1$). -/
noncomputable def simpleInterceptEst {K : ℕ} (w μX μY : Fin K → ℝ) : ℝ :=
  weightedMean1D w μY - simpleSlopeEst w μX μY * weightedMean1D w μX

lemma simpleInterceptEst_def {K : ℕ} (w μX μY : Fin K → ℝ) :
    simpleInterceptEst w μX μY =
      weightedMean1D w μY - simpleSlopeEst w μX μY * weightedMean1D w μX := by
  rfl

@[simp]
lemma simpleInterceptEst_apply {K : ℕ} (w μX μY : Fin K → ℝ) :
    simpleInterceptEst w μX μY =
      weightedMean1D w μY - simpleSlopeEst w μX μY * weightedMean1D w μX := by
  rfl

/-- Asymptotic variance
$\sigma_{\beta_1}^2 = (\mathrm{Var}_w(X))^{-2} \sum_{k=1}^K w_k^2
(\beta_1^2 \sigma_{X,k}^2 + \sigma_{Y,k}^2)(\mu_X^k - \mu_{X,w})^2$ of the simple linear
regression moment slope estimator. -/
noncomputable def simpleSlopeAsympVar {K : ℕ} (w : Fin K → ℝ) (β₁ : ℝ)
    (μX σXSq σYSq : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, w k ^ 2 * (β₁ ^ 2 * σXSq k + σYSq k) * (μX k - weightedMean1D w μX) ^ 2) /
    (weightedVar1D w μX) ^ 2

lemma simpleSlopeAsympVar_def {K : ℕ} (w : Fin K → ℝ) (β₁ : ℝ)
    (μX σXSq σYSq : Fin K → ℝ) :
    simpleSlopeAsympVar w β₁ μX σXSq σYSq =
      (∑ k : Fin K, w k ^ 2 * (β₁ ^ 2 * σXSq k + σYSq k) *
        (μX k - weightedMean1D w μX) ^ 2) / (weightedVar1D w μX) ^ 2 := by
  rfl

/-- Conditional stratified bootstrap sample law drawing $n_x^k$ covariate observations and $n_y^k$
response observations uniformly with replacement and independently across all groups $k$ and
between the two cohorts. -/
noncomputable def stratifiedBootstrapSampleLaw {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    Measure (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) :=
  (Measure.pi fun k : Fin K ↦ ProbabilityTheory.bootstrapSampleLaw (Fin (nx k)) (xSample k)).prod
    (Measure.pi fun k : Fin K ↦ ProbabilityTheory.bootstrapSampleLaw (Fin (ny k)) (ySample k))

lemma stratifiedBootstrapSampleLaw_def {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    stratifiedBootstrapSampleLaw xSample ySample =
      (Measure.pi fun k : Fin K ↦
          ProbabilityTheory.bootstrapSampleLaw (Fin (nx k)) (xSample k)).prod
        (Measure.pi fun k : Fin K ↦
          ProbabilityTheory.bootstrapSampleLaw (Fin (ny k)) (ySample k)) := by
  rfl

/-- The conditional stratified bootstrap sample law is a probability measure. -/
instance instIsProbabilityMeasureStratifiedBootstrapSampleLaw {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    IsProbabilityMeasure (stratifiedBootstrapSampleLaw xSample ySample) := by
  rw [stratifiedBootstrapSampleLaw_def]
  infer_instance

/-- Lower nominal $\alpha / 2$ bootstrap percentile bound of a real-valued bootstrap statistic
$T^*$. -/
noncomputable def bootstrapPercentileLower {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (TStar : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → ℝ)
    (α : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf
    (ProbabilityTheory.cdf ((stratifiedBootstrapSampleLaw xSample ySample).map TStar)) (α / 2)

lemma bootstrapPercentileLower_def {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (TStar : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → ℝ) (α : ℝ) :
    bootstrapPercentileLower xSample ySample TStar α =
      ProbabilityTheory.genInvCdf
        (ProbabilityTheory.cdf ((stratifiedBootstrapSampleLaw xSample ySample).map TStar))
        (α / 2) := by
  rfl

/-- Upper nominal $1 - \alpha / 2$ bootstrap percentile bound of a real-valued bootstrap statistic
$T^*$. -/
noncomputable def bootstrapPercentileUpper {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (TStar : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → ℝ)
    (α : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf
    (ProbabilityTheory.cdf ((stratifiedBootstrapSampleLaw xSample ySample).map TStar))
    (1 - α / 2)

lemma bootstrapPercentileUpper_def {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (TStar : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → ℝ) (α : ℝ) :
    bootstrapPercentileUpper xSample ySample TStar α =
      ProbabilityTheory.genInvCdf
        (ProbabilityTheory.cdf ((stratifiedBootstrapSampleLaw xSample ySample).map TStar))
        (1 - α / 2) := by
  rfl

/-- Closed $(1 - \alpha)$ bootstrap percentile confidence interval
$[G_n^{*-1}(\alpha / 2),\, G_n^{*-1}(1 - \alpha / 2)]$ for a scalar parameter component. -/
noncomputable def bootstrapPercentileCI {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (TStar : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → ℝ)
    (α : ℝ) : Set ℝ :=
  Set.Icc (bootstrapPercentileLower xSample ySample TStar α)
    (bootstrapPercentileUpper xSample ySample TStar α)

lemma bootstrapPercentileCI_def {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ)
    (TStar : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → ℝ) (α : ℝ) :
    bootstrapPercentileCI xSample ySample TStar α =
      Set.Icc (bootstrapPercentileLower xSample ySample TStar α)
        (bootstrapPercentileUpper xSample ySample TStar α) := by
  rfl

@[simp]
lemma mem_bootstrapPercentileCI_iff {d K : ℕ} {nx ny : Fin K → ℕ}
    [∀ k, NeZero (nx k)] [∀ k, NeZero (ny k)]
    {xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)}
    {ySample : (k : Fin K) → Fin (ny k) → ℝ}
    {TStar : (((k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d)) ×
      ((k : Fin K) → Fin (ny k) → ℝ)) → ℝ}
    {α t : ℝ} :
    t ∈ bootstrapPercentileCI xSample ySample TStar α ↔
      bootstrapPercentileLower xSample ySample TStar α ≤ t ∧
        t ≤ bootstrapPercentileUpper xSample ySample TStar α := by
  rfl

end SamplingSimpleAndBootstrap

end Papers.arxiv_2403_00140
