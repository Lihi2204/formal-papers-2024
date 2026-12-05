module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Information-Geometric Barycenters for Bayesian Federated
   Learning", arXiv:2412.11646 (v1), https://arxiv.org/abs/2412.11646. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Information-Geometric Barycenters in Bayesian Federated Learning

This module defines the mathematical objects for barycentric aggregation in client-side Bayesian
Federated Learning (`BA-BFL`) from Jamoussi, Serra, Stavrou, and Kountouris (`arXiv:2412.11646v1`):

* `MeanFieldGaussianParams`: $d$-dimensional mean-field Gaussian parameters $(\mu, \sigma^2)$
  with diagonal covariance $\Sigma = \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2)$ and
  $\sigma_j^2 > 0$, mapped canonically to `Measure.pi` of `ProbabilityTheory.gaussianReal` and
  to `ProbabilityTheory.multivariateGaussian` on `EuclideanSpace ℝ ι`.
* `SimplexWeights`: normalized nonnegative client weights $\{w_k\}_{k \in \kappa}$ summing to $1$.
* `negativeELBO`: variational inference negative evidence lower bound objective
  $\mathcal{L}(\psi, \mathcal{D}) = -\mathbb{E}_{q_\psi}[\log p(\mathcal{D} \mid \theta)] +
  D_{\mathrm{KL}}(q_\psi \Vert p)$.
* `IsDivergenceBarycenter`: general $D$-barycenter optimality condition on a statistical manifold.
* `rklBarycenter`, `w2Barycenter`: closed-form reverse-KL (`RKLB`) and squared 2-Wasserstein
  (`WB`) Gaussian barycenter aggregation rules.
* `eaaAggregate`, `gaaAggregate`, `aalvAggregate`: baseline statistical BFL aggregation rules
  (Empirical Arithmetic Aggregation, Gaussian Arithmetic Aggregation, and Arithmetic Aggregation
  with Log Variance).
* `babflRound`, `babflIterate`, `fedAvgRound`, `fedAvgIterate`: general iterative `BA-BFL` and
  `FedAvg` dynamics.
* `fRKL`, `fRKLInv`, `fW2`, `fW2Inv`: natural/square-root coordinate bijections for `RKLB` and
  `WB`.

## Source correspondence

* `main.tex`:
  - Eq.: `negativeELBO`.
  - Assumption 1 (`main.tex:236-238`): `MeanFieldGaussianParams.stdNormal`.
  - Assumption 2: `MeanFieldGaussianParams`.
  - Algorithm 1: `babflRound`, `babflIterate`.
  - Problem 1 (`\label{problem:barycenter}`, Eq. `\label{eq:barycenter1}`):
    `IsDivergenceBarycenter`.
  - Eq.: `rklBarycenter`.
  - Eq.: `w2Barycenter`.
  - Theorem 3.1 proof (`main.tex:339-343`): `fRKL`, `fRKLInv`, `fW2`, `fW2Inv`.
  - Section 4 baselines (`main.tex:361-373`): `eaaAggregate`, `gaaAggregate`, `aalvAggregate`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2412_11646

@[expose] public section

/-! ### Mean-Field Gaussian Parameters and Canonical Measures -/

/-- Parameters $(\mu, \sigma^2)$ of a $d$-dimensional mean-field Gaussian distribution
$\mathcal{N}(\mu, \mathrm{diag}(\sigma_1^2, \dots, \sigma_d^2))$ with strictly positive
coordinate variances $\sigma_j^2 > 0$. -/
structure MeanFieldGaussianParams (ι : Type*) where
  /-- Coordinatewise mean vector $\mu \in \mathbb{R}^\iota$. -/
  mean : ι → ℝ
  /-- Coordinatewise variance vector $\sigma^2 \in (0, \infty)^\iota$. -/
  var : ι → ℝ
  /-- Strict positivity of every coordinate variance. -/
  var_pos : ∀ j, 0 < var j

/-- Extensionality for `MeanFieldGaussianParams`. -/
@[ext]
theorem MeanFieldGaussianParams.ext {ι : Type*} {ψ₁ ψ₂ : MeanFieldGaussianParams ι}
    (hmean : ψ₁.mean = ψ₂.mean) (hvar : ψ₁.var = ψ₂.var) : ψ₁ = ψ₂ := by
  cases ψ₁
  cases ψ₂
  congr

/-- Coordinatewise variance viewed in `ℝ≥0`. -/
def MeanFieldGaussianParams.nnVar {ι : Type*} (ψ : MeanFieldGaussianParams ι) (j : ι) : ℝ≥0 :=
  ⟨ψ.var j, (ψ.var_pos j).le⟩

@[simp]
theorem MeanFieldGaussianParams.coe_nnVar {ι : Type*} (ψ : MeanFieldGaussianParams ι) (j : ι) :
    (ψ.nnVar j : ℝ) = ψ.var j :=
  rfl

theorem MeanFieldGaussianParams.nnVar_ne_zero {ι : Type*} (ψ : MeanFieldGaussianParams ι)
    (j : ι) : ψ.nnVar j ≠ 0 := by
  intro h
  have hval : (ψ.nnVar j : ℝ) = 0 := congrArg Subtype.val h
  exact (ψ.var_pos j).ne' hval

/-- Standard isotropic Gaussian prior $\mathcal{N}(\mathbf{0}_d, \mathbf{I}_d)$
(Assumption 1). -/
def MeanFieldGaussianParams.stdNormal (ι : Type*) : MeanFieldGaussianParams ι where
  mean := 0
  var := fun _ ↦ 1
  var_pos := fun _ ↦ zero_lt_one

@[simp]
theorem MeanFieldGaussianParams.stdNormal_mean (ι : Type*) (j : ι) :
    (MeanFieldGaussianParams.stdNormal ι).mean j = 0 :=
  rfl

@[simp]
theorem MeanFieldGaussianParams.stdNormal_var (ι : Type*) (j : ι) :
    (MeanFieldGaussianParams.stdNormal ι).var j = 1 :=
  rfl

/-- Isotropic Gaussian parameters $\mathcal{N}(\mu, \varepsilon \mathbf{I}_d)$ with scalar
variance $\varepsilon > 0$, used in the zero-variance deterministic limit analysis. -/
def MeanFieldGaussianParams.isotropic {ι : Type*} (μ : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    MeanFieldGaussianParams ι where
  mean := μ
  var := fun _ ↦ ε
  var_pos := fun _ ↦ hε

@[simp]
theorem MeanFieldGaussianParams.isotropic_mean {ι : Type*} (μ : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (j : ι) : (MeanFieldGaussianParams.isotropic μ hε).mean j = μ j :=
  rfl

@[simp]
theorem MeanFieldGaussianParams.isotropic_var {ι : Type*} (μ : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (j : ι) : (MeanFieldGaussianParams.isotropic μ hε).var j = ε :=
  rfl

/-- Canonical product Borel probability measure $\bigotimes_{j \in \iota} \mathcal{N}(\mu_j,
\sigma_j^2)$ on `ι → ℝ`. -/
noncomputable def MeanFieldGaussianParams.toPiMeasure {ι : Type*} [Fintype ι]
    (ψ : MeanFieldGaussianParams ι) : Measure (ι → ℝ) :=
  Measure.pi fun j ↦ ProbabilityTheory.gaussianReal (ψ.mean j) (ψ.nnVar j)

theorem MeanFieldGaussianParams.toPiMeasure_def {ι : Type*} [Fintype ι]
    (ψ : MeanFieldGaussianParams ι) :
    ψ.toPiMeasure = Measure.pi fun j ↦ ProbabilityTheory.gaussianReal (ψ.mean j) (ψ.nnVar j) :=
  rfl

/-- Canonical multivariate Gaussian Borel probability measure
$\mathcal{N}(\mu, \mathrm{diag}(\sigma^2))$ on `EuclideanSpace ℝ ι`. -/
noncomputable def MeanFieldGaussianParams.toMultivariateGaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (ψ : MeanFieldGaussianParams ι) :
    Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 ψ.mean) (Matrix.diagonal ψ.var)

theorem MeanFieldGaussianParams.toMultivariateGaussian_def {ι : Type*}
    [Fintype ι] [DecidableEq ι] (ψ : MeanFieldGaussianParams ι) :
    ψ.toMultivariateGaussian =
      ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 ψ.mean) (Matrix.diagonal ψ.var) :=
  rfl

/-- Joint Lebesgue density $\prod_{j \in \iota} \mathcal{N}(x_j \mid \mu_j, \sigma_j^2)$ of a
mean-field Gaussian distribution. -/
noncomputable def MeanFieldGaussianParams.pdfReal {ι : Type*} [Fintype ι]
    (ψ : MeanFieldGaussianParams ι) (x : ι → ℝ) : ℝ :=
  ∏ j : ι, ProbabilityTheory.gaussianPDFReal (ψ.mean j) (ψ.nnVar j) (x j)

theorem MeanFieldGaussianParams.pdfReal_def {ι : Type*} [Fintype ι]
    (ψ : MeanFieldGaussianParams ι) (x : ι → ℝ) :
    ψ.pdfReal x = ∏ j : ι, ProbabilityTheory.gaussianPDFReal (ψ.mean j) (ψ.nnVar j) (x j) :=
  rfl

theorem MeanFieldGaussianParams.pdfReal_pos {ι : Type*} [Fintype ι]
    (ψ : MeanFieldGaussianParams ι) (x : ι → ℝ) :
    0 < ψ.pdfReal x := by
  rw [pdfReal_def]
  exact Finset.prod_pos fun j _ ↦
    ProbabilityTheory.gaussianPDFReal_pos (ψ.mean j) (ψ.nnVar j) (x j) (ψ.nnVar_ne_zero j)

/-! ### Simplex Weights, Negative ELBO, and General Divergence Barycenters -/

/-- Normalized nonnegative aggregation weights $\{w_k\}_{k \in \kappa}$ on a finite client index
set $\kappa$. -/
structure SimplexWeights (κ : Type*) [Fintype κ] where
  /-- Client weight assignment $w_k \ge 0$. -/
  weights : κ → ℝ
  /-- Nonnegativity of every client weight. -/
  nonneg : ∀ k, 0 ≤ weights k
  /-- Normalization $\sum_{k \in \kappa} w_k = 1$. -/
  sum_eq_one : ∑ k, weights k = 1

/-- Extensionality for `SimplexWeights`. -/
@[ext]
theorem SimplexWeights.ext {κ : Type*} [Fintype κ] {w₁ w₂ : SimplexWeights κ}
    (h : w₁.weights = w₂.weights) : w₁ = w₂ := by
  cases w₁
  cases w₂
  congr

/-- Client weights coerced to `ℝ≥0`. -/
def SimplexWeights.nnWeights {κ : Type*} [Fintype κ] (w : SimplexWeights κ) (k : κ) : ℝ≥0 :=
  ⟨w.weights k, w.nonneg k⟩

@[simp]
theorem SimplexWeights.coe_nnWeights {κ : Type*} [Fintype κ] (w : SimplexWeights κ) (k : κ) :
    (w.nnWeights k : ℝ) = w.weights k :=
  rfl

@[simp]
theorem SimplexWeights.sum_nnWeights_eq_one {κ : Type*} [Fintype κ] (w : SimplexWeights κ) :
    ∑ k, w.nnWeights k = 1 := by
  ext
  simp [w.sum_eq_one]

/-- Variational inference **Negative Evidence Lower Bound** surrogate objective
$\mathcal{L}(\psi, \mathcal{D}) = -\mathbb{E}_{q_\psi(\theta)}[\log p(\mathcal{D} \mid \theta)]
+ D_{\mathrm{KL}}(q_\psi(\theta) \Vert p(\theta))$. -/
noncomputable def negativeELBO {ι : Type*} [Fintype ι] (logLik : (ι → ℝ) → ℝ)
    (prior q : MeanFieldGaussianParams ι) : ℝ :=
  -(∫ x, logLik x ∂q.toPiMeasure) +
    (InformationTheory.klDiv q.toPiMeasure prior.toPiMeasure).toReal

theorem negativeELBO_def {ι : Type*} [Fintype ι] (logLik : (ι → ℝ) → ℝ)
    (prior q : MeanFieldGaussianParams ι) :
    negativeELBO logLik prior q =
      -(∫ x, logLik x ∂q.toPiMeasure) +
        (InformationTheory.klDiv q.toPiMeasure prior.toPiMeasure).toReal :=
  rfl

/-- General **$D$-barycenter** optimality condition on a statistical manifold $\mathcal{M}$:
$q^* \in \mathcal{M}$ minimizes $\sum_{k \in \kappa} w_k D(p_k \Vert q)$ over
$q \in \mathcal{M}$. -/
def IsDivergenceBarycenter {α κ : Type*} [Fintype κ] (M : Set α) (D : α → α → ℝ)
    (w : SimplexWeights κ) (p : κ → α) (qStar : α) : Prop :=
  qStar ∈ M ∧
    ∀ q ∈ M, ∑ k, w.weights k * D (p k) qStar ≤ ∑ k, w.weights k * D (p k) q

theorem isDivergenceBarycenter_iff {α κ : Type*} [Fintype κ] (M : Set α) (D : α → α → ℝ)
    (w : SimplexWeights κ) (p : κ → α) (qStar : α) :
    IsDivergenceBarycenter M D w p qStar ↔
      qStar ∈ M ∧
        ∀ q ∈ M, ∑ k, w.weights k * D (p k) qStar ≤ ∑ k, w.weights k * D (p k) q :=
  Iff.rfl

/-! ### Closed-Form Barycentric and Baseline BFL Aggregation Rules -/

/-- A simplex-weighted sum of strictly positive quantities is strictly positive. -/
theorem SimplexWeights.sum_mul_pos {κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    {f : κ → ℝ} (hf : ∀ k, 0 < f k) :
    0 < ∑ k, w.weights k * f k := by
  have hnonneg : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ w.weights k * f k := fun k _ ↦
    mul_nonneg (w.nonneg k) (hf k).le
  have hsum_ne : ∑ k, w.weights k ≠ 0 := by
    rw [w.sum_eq_one]
    exact one_ne_zero
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hk₀_pos : 0 < w.weights k₀ := lt_of_le_of_ne (w.nonneg k₀) hk₀.symm
  exact Finset.sum_pos' hnonneg ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀_pos (hf k₀)⟩

/-- Closed-form **Reverse-KL Barycenter (`RKLB`)** of mean-field Gaussian posteriors:
$\sigma_{\mathrm{RKL}, j}^2 = \left(\sum_k w_k \sigma_{k,j}^{-2}\right)^{-1}$ and
$\mu_{\mathrm{RKL}, j} = \sigma_{\mathrm{RKL}, j}^2 \sum_k w_k \sigma_{k,j}^{-2} \mu_{k,j}$. -/
noncomputable def rklBarycenter {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) : MeanFieldGaussianParams ι where
  var j := (∑ k, w.weights k * ((p k).var j)⁻¹)⁻¹
  mean j := (∑ k, w.weights k * ((p k).var j)⁻¹)⁻¹ *
    ∑ k, w.weights k * ((p k).var j)⁻¹ * (p k).mean j
  var_pos j := inv_pos.2 (w.sum_mul_pos fun k ↦ inv_pos.2 ((p k).var_pos j))

@[simp]
theorem rklBarycenter_var {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (rklBarycenter w p).var j = (∑ k, w.weights k * ((p k).var j)⁻¹)⁻¹ :=
  rfl

theorem rklBarycenter_inv_var {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    ((rklBarycenter w p).var j)⁻¹ = ∑ k, w.weights k * ((p k).var j)⁻¹ :=
  inv_inv _

@[simp]
theorem rklBarycenter_mean {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (rklBarycenter w p).mean j =
      (rklBarycenter w p).var j * ∑ k, w.weights k * ((p k).var j)⁻¹ * (p k).mean j :=
  rfl

/-- Closed-form **Squared 2-Wasserstein Barycenter (`WB`)** of diagonal Gaussian posteriors:
$\sigma_{W_2^2, j}^2 = \left(\sum_k w_k \sigma_{k,j}\right)^2$ and
$\mu_{W_2^2, j} = \sum_k w_k \mu_{k,j}$. -/
noncomputable def w2Barycenter {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) : MeanFieldGaussianParams ι where
  mean j := ∑ k, w.weights k * (p k).mean j
  var j := (∑ k, w.weights k * Real.sqrt ((p k).var j)) ^ 2
  var_pos j := sq_pos_of_pos (w.sum_mul_pos fun k ↦ Real.sqrt_pos.2 ((p k).var_pos j))

@[simp]
theorem w2Barycenter_mean {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (w2Barycenter w p).mean j = ∑ k, w.weights k * (p k).mean j :=
  rfl

@[simp]
theorem w2Barycenter_var {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (w2Barycenter w p).var j = (∑ k, w.weights k * Real.sqrt ((p k).var j)) ^ 2 :=
  rfl

theorem w2Barycenter_sqrt_var {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    Real.sqrt ((w2Barycenter w p).var j) = ∑ k, w.weights k * Real.sqrt ((p k).var j) :=
  Real.sqrt_sq (w.sum_mul_pos fun k ↦ Real.sqrt_pos.2 ((p k).var_pos j)).le

/-- **Empirical Arithmetic Aggregation (`EAA`)** baseline:
$\mu_{\mathrm{EAA}} = \sum_k w_k \mu_k$, $\sigma_{\mathrm{EAA}}^2 = \sum_k w_k \sigma_k^2$. -/
def eaaAggregate {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) : MeanFieldGaussianParams ι where
  mean j := ∑ k, w.weights k * (p k).mean j
  var j := ∑ k, w.weights k * (p k).var j
  var_pos j := w.sum_mul_pos fun k ↦ (p k).var_pos j

@[simp]
theorem eaaAggregate_mean {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (eaaAggregate w p).mean j = ∑ k, w.weights k * (p k).mean j :=
  rfl

@[simp]
theorem eaaAggregate_var {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (eaaAggregate w p).var j = ∑ k, w.weights k * (p k).var j :=
  rfl

/-- Squared simplex weights have strictly positive weighted sums against positive vectors. -/
theorem SimplexWeights.sum_sq_mul_pos {κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    {f : κ → ℝ} (hf : ∀ k, 0 < f k) :
    0 < ∑ k, w.weights k ^ 2 * f k := by
  have hnonneg : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ w.weights k ^ 2 * f k := fun k _ ↦
    mul_nonneg (sq_nonneg _) (hf k).le
  have hsum_ne : ∑ k, w.weights k ≠ 0 := by
    rw [w.sum_eq_one]
    exact one_ne_zero
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  exact Finset.sum_pos' hnonneg ⟨k₀, Finset.mem_univ k₀, mul_pos (sq_pos_of_ne_zero hk₀) (hf k₀)⟩

/-- **Gaussian Arithmetic Aggregation (`GAA`)** baseline:
$\mu_{\mathrm{GAA}} = \sum_k w_k \mu_k$, $\sigma_{\mathrm{GAA}}^2 = \sum_k w_k^2 \sigma_k^2$. -/
def gaaAggregate {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) : MeanFieldGaussianParams ι where
  mean j := ∑ k, w.weights k * (p k).mean j
  var j := ∑ k, w.weights k ^ 2 * (p k).var j
  var_pos j := w.sum_sq_mul_pos fun k ↦ (p k).var_pos j

@[simp]
theorem gaaAggregate_mean {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (gaaAggregate w p).mean j = ∑ k, w.weights k * (p k).mean j :=
  rfl

@[simp]
theorem gaaAggregate_var {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (gaaAggregate w p).var j = ∑ k, w.weights k ^ 2 * (p k).var j :=
  rfl

/-- **Arithmetic Aggregation with Log Variance (`AALV`)** baseline:
$\mu_{\mathrm{AALV}} = \sum_k w_k \mu_k$,
$\sigma_{\mathrm{AALV}}^2 = \exp\!\left(\sum_k w_k \log \sigma_k^2\right)$. -/
noncomputable def aalvAggregate {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) : MeanFieldGaussianParams ι where
  mean j := ∑ k, w.weights k * (p k).mean j
  var j := Real.exp (∑ k, w.weights k * Real.log ((p k).var j))
  var_pos _ := Real.exp_pos _

@[simp]
theorem aalvAggregate_mean {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (aalvAggregate w p).mean j = ∑ k, w.weights k * (p k).mean j :=
  rfl

@[simp]
theorem aalvAggregate_var {ι κ : Type*} [Fintype κ] (w : SimplexWeights κ)
    (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    (aalvAggregate w p).var j = Real.exp (∑ k, w.weights k * Real.log ((p k).var j)) :=
  rfl

/-! ### Iterative `BA-BFL` Dynamics and Coordinate Bijections `F_RKL`, `F_{W_2^2}` -/

/-- One communication round of `BA-BFL` (Algorithm 1): each client $k$ applies its round-$r$
local solver $\mathcal{U}_k^r$ to the global parameter $\psi_g^{r-1}$, and the server combines the
resulting client parameters via `agg`. -/
def babflRound {Ψ κ : Type*} (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ)
    (r : ℕ) (ψg : Ψ) : Ψ :=
  agg fun k ↦ localUpdate r k ψg

theorem babflRound_def {Ψ κ : Type*} (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ)
    (r : ℕ) (ψg : Ψ) :
    babflRound localUpdate agg r ψg = agg fun k ↦ localUpdate r k ψg :=
  rfl

/-- Multi-round `BA-BFL` iterate sequence $\psi_g^r$ starting from $\psi_g^0$. -/
def babflIterate {Ψ κ : Type*} (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ)
    (ψ₀ : Ψ) : ℕ → Ψ
  | 0 => ψ₀
  | r + 1 => babflRound localUpdate agg r (babflIterate localUpdate agg ψ₀ r)

@[simp]
theorem babflIterate_zero {Ψ κ : Type*} (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ)
    (ψ₀ : Ψ) : babflIterate localUpdate agg ψ₀ 0 = ψ₀ :=
  rfl

@[simp]
theorem babflIterate_succ {Ψ κ : Type*} (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ)
    (ψ₀ : Ψ) (r : ℕ) :
    babflIterate localUpdate agg ψ₀ (r + 1) =
      babflRound localUpdate agg r (babflIterate localUpdate agg ψ₀ r) :=
  rfl

/-- One communication round of `BA-BFL` with partial client participation $\mathcal{S}_r \subseteq
\kappa$ (Algorithm 1, line 2): active clients $k \in \mathcal{S}_r$ run their local solver from
$\psi_g^{r-1}$ while inactive clients retain $\psi_g^{r-1}$. -/
def babflPartialRound {Ψ κ : Type*} [DecidableEq κ] (active : ℕ → Finset κ)
    (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ) (r : ℕ) (ψg : Ψ) : Ψ :=
  agg fun k ↦ if k ∈ active r then localUpdate r k ψg else ψg

theorem babflPartialRound_def {Ψ κ : Type*} [DecidableEq κ] (active : ℕ → Finset κ)
    (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ) (r : ℕ) (ψg : Ψ) :
    babflPartialRound active localUpdate agg r ψg =
      agg fun k ↦ if k ∈ active r then localUpdate r k ψg else ψg :=
  rfl

/-- Multi-round `BA-BFL` iterate sequence under partial client participation $\mathcal{S}_r$. -/
def babflPartialIterate {Ψ κ : Type*} [DecidableEq κ] (active : ℕ → Finset κ)
    (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ) (ψ₀ : Ψ) : ℕ → Ψ
  | 0 => ψ₀
  | r + 1 => babflPartialRound active localUpdate agg r
      (babflPartialIterate active localUpdate agg ψ₀ r)

@[simp]
theorem babflPartialIterate_zero {Ψ κ : Type*} [DecidableEq κ] (active : ℕ → Finset κ)
    (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ) (ψ₀ : Ψ) :
    babflPartialIterate active localUpdate agg ψ₀ 0 = ψ₀ :=
  rfl

@[simp]
theorem babflPartialIterate_succ {Ψ κ : Type*} [DecidableEq κ] (active : ℕ → Finset κ)
    (localUpdate : ℕ → κ → Ψ → Ψ) (agg : (κ → Ψ) → Ψ) (ψ₀ : Ψ) (r : ℕ) :
    babflPartialIterate active localUpdate agg ψ₀ (r + 1) =
      babflPartialRound active localUpdate agg r
        (babflPartialIterate active localUpdate agg ψ₀ r) :=
  rfl

/-- One communication round of weighted `FedAvg` on a real vector space $\hat{\Psi}$. -/
def fedAvgRound {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ]
    (w : SimplexWeights κ) (localUpdate : ℕ → κ → V → V) (r : ℕ) (x : V) : V :=
  ∑ k, w.weights k • localUpdate r k x

theorem fedAvgRound_def {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ]
    (w : SimplexWeights κ) (localUpdate : ℕ → κ → V → V) (r : ℕ) (x : V) :
    fedAvgRound w localUpdate r x = ∑ k, w.weights k • localUpdate r k x :=
  rfl

/-- Multi-round `FedAvg` iterate sequence on a real vector space $\hat{\Psi}$. -/
def fedAvgIterate {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ]
    (w : SimplexWeights κ) (localUpdate : ℕ → κ → V → V) (x₀ : V) : ℕ → V
  | 0 => x₀
  | r + 1 => fedAvgRound w localUpdate r (fedAvgIterate w localUpdate x₀ r)

@[simp]
theorem fedAvgIterate_zero {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ]
    (w : SimplexWeights κ) (localUpdate : ℕ → κ → V → V) (x₀ : V) :
    fedAvgIterate w localUpdate x₀ 0 = x₀ :=
  rfl

@[simp]
theorem fedAvgIterate_succ {V κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype κ]
    (w : SimplexWeights κ) (localUpdate : ℕ → κ → V → V) (x₀ : V) (r : ℕ) :
    fedAvgIterate w localUpdate x₀ (r + 1) =
      fedAvgRound w localUpdate r (fedAvgIterate w localUpdate x₀ r) :=
  rfl

/-- Ambient coordinate space $(\iota \to \mathbb{R}) \times (\iota \to \mathbb{R})$ for
reparameterized mean-field Gaussian statistics. -/
abbrev MeanFieldNaturalParams (ι : Type*) := (ι → ℝ) × (ι → ℝ)

/-- Open convex cone $\hat{\Psi} = \mathbb{R}^\iota \times (0, \infty)^\iota$ of valid
natural or square-root mean-field Gaussian parameters. -/
def ValidNaturalCone (ι : Type*) : Set (MeanFieldNaturalParams ι) :=
  {η | ∀ j, 0 < η.2 j}

theorem mem_validNaturalCone_iff {ι : Type*} (η : MeanFieldNaturalParams ι) :
    η ∈ ValidNaturalCone ι ↔ ∀ j, 0 < η.2 j :=
  Iff.rfl

/-- Natural exponential-family coordinate map
$F_{\mathrm{RKL}}(\mu, \sigma^2) = (\mu / \sigma^2, 1 / \sigma^2)$. -/
noncomputable def fRKL {ι : Type*} (ψ : MeanFieldGaussianParams ι) :
    MeanFieldNaturalParams ι :=
  (fun j ↦ ψ.mean j / ψ.var j, fun j ↦ (ψ.var j)⁻¹)

@[simp]
theorem fRKL_fst {ι : Type*} (ψ : MeanFieldGaussianParams ι) (j : ι) :
    (fRKL ψ).1 j = ψ.mean j / ψ.var j :=
  rfl

@[simp]
theorem fRKL_snd {ι : Type*} (ψ : MeanFieldGaussianParams ι) (j : ι) :
    (fRKL ψ).2 j = (ψ.var j)⁻¹ :=
  rfl

/-- Inverse natural coordinate map
$F_{\mathrm{RKL}}^{-1}(\eta_1, \eta_2) = (\eta_1 / \eta_2, 1 / \eta_2)$ on
`ValidNaturalCone ι`. -/
noncomputable def fRKLInv {ι : Type*} (η : MeanFieldNaturalParams ι)
    (hη : η ∈ ValidNaturalCone ι) : MeanFieldGaussianParams ι where
  mean j := η.1 j / η.2 j
  var j := (η.2 j)⁻¹
  var_pos j := inv_pos.2 (hη j)

@[simp]
theorem fRKLInv_mean {ι : Type*} (η : MeanFieldNaturalParams ι)
    (hη : η ∈ ValidNaturalCone ι) (j : ι) :
    (fRKLInv η hη).mean j = η.1 j / η.2 j :=
  rfl

@[simp]
theorem fRKLInv_var {ι : Type*} (η : MeanFieldNaturalParams ι)
    (hη : η ∈ ValidNaturalCone ι) (j : ι) :
    (fRKLInv η hη).var j = (η.2 j)⁻¹ :=
  rfl

/-- Square-root Bures/Wasserstein coordinate map
$F_{W_2^2}(\mu, \sigma^2) = (\mu, \sqrt{\sigma^2})$. -/
noncomputable def fW2 {ι : Type*} (ψ : MeanFieldGaussianParams ι) :
    MeanFieldNaturalParams ι :=
  (ψ.mean, fun j ↦ Real.sqrt (ψ.var j))

@[simp]
theorem fW2_fst {ι : Type*} (ψ : MeanFieldGaussianParams ι) (j : ι) :
    (fW2 ψ).1 j = ψ.mean j :=
  rfl

@[simp]
theorem fW2_snd {ι : Type*} (ψ : MeanFieldGaussianParams ι) (j : ι) :
    (fW2 ψ).2 j = Real.sqrt (ψ.var j) :=
  rfl

/-- Inverse square-root coordinate map
$F_{W_2^2}^{-1}(\nu, s) = (\nu, s^2)$ on `ValidNaturalCone ι`. -/
def fW2Inv {ι : Type*} (η : MeanFieldNaturalParams ι)
    (hη : η ∈ ValidNaturalCone ι) : MeanFieldGaussianParams ι where
  mean := η.1
  var j := (η.2 j) ^ 2
  var_pos j := sq_pos_of_pos (hη j)

@[simp]
theorem fW2Inv_mean {ι : Type*} (η : MeanFieldNaturalParams ι)
    (hη : η ∈ ValidNaturalCone ι) (j : ι) :
    (fW2Inv η hη).mean j = η.1 j :=
  rfl

@[simp]
theorem fW2Inv_var {ι : Type*} (η : MeanFieldNaturalParams ι)
    (hη : η ∈ ValidNaturalCone ι) (j : ι) :
    (fW2Inv η hη).var j = (η.2 j) ^ 2 :=
  rfl

end

end Papers.arxiv_2412_11646
