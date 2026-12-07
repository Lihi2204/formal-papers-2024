module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Vysogorets, Anna Dawid, Julia Kempe,
   "Deconstructing the Goldilocks Zone of Neural Network Initialization", arXiv:2402.03579 (v2),
   https://arxiv.org/abs/2402.03579. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03579.NotationAndCurvature
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Random Logit Gradient Model, Expected G-Term, Vanishing Gradients, and Loss Bounds

This module formalizes Section `\ref{Sec:Features}` of Vysogorets, Dawid, and Kempe
(`arXiv:2402.03579v2`):

1. **Random logit gradient model and expected G-term** (`\eqref{Eq:EG}`): `meanMatrix`,
   `expectedG`, expectation derivation over any probability space with zero-mean uncorrelated
   residuals of variance $\sigma_e^2$, specialization to $A = \mathrm{diag}(p) - p p^\top$,
   and concrete instantiation on the product isotropic multivariate Gaussian law
   $\bigotimes_{k=1}^K \mathcal{N}(0, \sigma_e^2 I_d)$.
2. **Orthonormal canonical block form** (`\eqref{Eq:EG}` line 2): `blockPad`, orthogonal
   conjugation of `expectedG (meanMatrix c) A σ_e` to
   $d \sigma_c^2 \mathrm{blockPad}_{d,K}(A) + \mathrm{Tr}(A)\sigma_e^2 I_d$.
3. **Closed-form positive curvature and dimension monotonicity** (`\eqref{Eq:trace-over-norm}`):
   exact formula for $\mathrm{Tr}(\mathbb{E}_e G_*)/\|\mathbb{E}_e G_*\|_F$ and non-strict and
   strict monotonicity with respect to the projection dimension $d$.
4. **Expected batch cross-entropy gradient** (Section `\ref{Sec:Features}`, vanishing gradients):
   cancellation of zero-mean noise to $\sum_{k=1}^K (\hat{Q}_k - Q_k) c_k$, exact squared-norm
   identity $d \sigma_c^2 \|\hat{Q} - Q\|_2^2$ and Euclidean norm
   $\sqrt{d}|\sigma_c|\|\hat{Q}-Q\|_2$, plus a concrete `Fin 2` counterexample disproving the
   paper's stated norm $d\sigma_c^2\|\hat{Q}-Q\|_2$.
5. **Expected cross-entropy loss lower bound** (Section `\ref{Sec:Features}`, initial loss):
   tangent-line Jensen inequality $-\log(\mathbb{E}[p]) \le \mathbb{E}[-\log p]$ and the Gibbs
   uniform lower bound $K \log K \le \sum_{k=1}^K (-\log \hat{Q}_k)$ with equality iff $\hat{Q}$
   is uniform.

## Main declarations

* `Papers.arxiv_2402_03579.meanMatrix`, `Papers.arxiv_2402_03579.expectedG`.
* `Papers.arxiv_2402_03579.integral_randomG_entry`,
  `Papers.arxiv_2402_03579.integral_randomG_simplexCenteredCov_entry`.
* `Papers.arxiv_2402_03579.gaussianResidualMeasure`,
  `Papers.arxiv_2402_03579.gaussianResidual_integral_eq_zero`,
  `Papers.arxiv_2402_03579.gaussianResidual_cov_eq`.
* `Papers.arxiv_2402_03579.blockPad`,
  `Papers.arxiv_2402_03579.exists_orth_conj_expectedG_eq_blockPad`.
* `Papers.arxiv_2402_03579.positiveCurvature_expectedG_simplexCenteredCov`,
  `Papers.arxiv_2402_03579.expectedGPositiveCurvature_mono_dim`,
  `Papers.arxiv_2402_03579.expectedGPositiveCurvature_strictMono_dim`.
* `Papers.arxiv_2402_03579.integral_batchCrossEntropyGrad`,
  `Papers.arxiv_2402_03579.norm_sq_sum_sub_smul_of_orthonormal_scaled`,
  `Papers.arxiv_2402_03579.exists_counterexample_batchGradNorm_paper_formula`.
* `Papers.arxiv_2402_03579.neg_log_integral_le_integral_neg_log`,
  `Papers.arxiv_2402_03579.card_mul_log_le_sum_neg_log`,
  `Papers.arxiv_2402_03579.card_mul_log_eq_sum_neg_log_iff`.

## Source correspondence

* `main.tex` (`arXiv:2402.03579v2`):
  Section `\ref{Sec:Features}` (`\eqref{Eq:EG}`, `\eqref{Eq:trace-over-norm}`, dimension
  monotonicity, expected batch cross-entropy gradient, and expected initial cross-entropy loss).

## Formalization Notes

* `README.md#formalization-notes`: in Section `\ref{Sec:Features}`, the paper states that
  $\|\sum_k c_k (\hat{Q}_k - Q_k)\| = d\sigma_c^2 \|\hat{Q}-Q\|$; the true norm is
  $\sqrt{d}|\sigma_c|\|\hat{Q}-Q\|_2$ (`norm_sum_sub_smul_of_orthonormal_scaled`), disproved
  on `Fin 2` by `exists_counterexample_batchGradNorm_paper_formula`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2402_03579

/-! ### 1. Mean Matrix and Expected Gauss-Newton G-Term -/

section ExpectedG

variable {K d : ℕ}

/-- The `K × d` matrix `C` whose `k`-th row is the `k`-th class logit gradient mean `c k`. -/
def meanMatrix (c : Fin K → EuclideanSpace ℝ (Fin d)) : Matrix (Fin K) (Fin d) ℝ :=
  Matrix.of fun k j ↦ c k j

theorem meanMatrix_def (c : Fin K → EuclideanSpace ℝ (Fin d)) :
    meanMatrix c = Matrix.of fun k j ↦ c k j := by
  unfold meanMatrix
  rfl

@[simp, grind =]
theorem meanMatrix_apply (c : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) (j : Fin d) :
    meanMatrix c k j = c k j := by
  rw [meanMatrix_def]
  rfl

/-- Expected Gauss-Newton G-term `\eqref{Eq:EG}`:
$\mathbb{E}_e[G_*] = C^\top A C + \mathrm{Tr}(A)\sigma_e^2 I_d$. -/
def expectedG (C : Matrix (Fin K) (Fin d) ℝ) (A : Matrix (Fin K) (Fin K) ℝ) (σ_e : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Cᵀ * A * C + (A.trace * σ_e ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem expectedG_def (C : Matrix (Fin K) (Fin d) ℝ) (A : Matrix (Fin K) (Fin K) ℝ) (σ_e : ℝ) :
    expectedG C A σ_e = Cᵀ * A * C + (A.trace * σ_e ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  unfold expectedG
  rfl

@[simp, grind =]
theorem expectedG_apply (C : Matrix (Fin K) (Fin d) ℝ) (A : Matrix (Fin K) (Fin K) ℝ) (σ_e : ℝ)
    (i j : Fin d) :
    expectedG C A σ_e i j = (Cᵀ * A * C) i j + if i = j then A.trace * σ_e ^ 2 else 0 := by
  rw [expectedG_def]
  simp [Matrix.one_apply]

theorem expectedG_isHermitian (C : Matrix (Fin K) (Fin d) ℝ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : A.IsHermitian) (σ_e : ℝ) :
    (expectedG C A σ_e).IsHermitian := by
  ext i j
  have hA' : ∀ k₁ k₂ : Fin K, A k₂ k₁ = A k₁ k₂ := fun k₁ k₂ ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA k₁) k₂
  simp only [Matrix.conjTranspose_apply, star_trivial, expectedG_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, eq_comm (a := j) (b := i)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [hA']
  ring

/-- Entrywise expectation derivation `\eqref{Eq:EG}`: for any probability space `(Ω, μ)` and
random residual matrix `E : Ω → Matrix (Fin K) (Fin d) ℝ` with integrable first and second
moments, zero mean, and uncorrelated entries of variance `σ_e ^ 2`,
$\mathbb{E}[(C + E)^\top A (C + E)]_{ij} = (C^\top A C + \mathrm{Tr}(A)\sigma_e^2 I_d)_{ij}$. -/
theorem integral_randomG_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (C : Matrix (Fin K) (Fin d) ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (σ_e : ℝ) (E : Ω → Matrix (Fin K) (Fin d) ℝ)
    (hE_int : ∀ k j, Integrable (fun ω ↦ E ω k j) μ)
    (hE_sq_int : ∀ k₁ j₁ k₂ j₂, Integrable (fun ω ↦ E ω k₁ j₁ * E ω k₂ j₂) μ)
    (hE_mean : ∀ k j, ∫ ω, E ω k j ∂μ = 0)
    (hE_cov : ∀ k₁ j₁ k₂ j₂,
      cov[fun ω ↦ E ω k₁ j₁, fun ω ↦ E ω k₂ j₂; μ] =
        if k₁ = k₂ ∧ j₁ = j₂ then σ_e ^ 2 else 0)
    (i j : Fin d) :
    ∫ ω, ((C + E ω)ᵀ * A * (C + E ω)) i j ∂μ = expectedG C A σ_e i j := by
  have hexpand : ∀ ω : Ω, ((C + E ω)ᵀ * A * (C + E ω)) i j =
      (Cᵀ * A * C) i j +
        ∑ k₂ : Fin K, ∑ k₁ : Fin K, C k₁ i * A k₁ k₂ * E ω k₂ j +
        ∑ k₂ : Fin K, ∑ k₁ : Fin K, A k₁ k₂ * C k₂ j * E ω k₁ i +
        ∑ k₂ : Fin K, ∑ k₁ : Fin K, A k₁ k₂ * (E ω k₁ i * E ω k₂ j) := by
    intro ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Finset.sum_mul]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    ring
  simp_rw [hexpand]
  have h1 : Integrable (fun _ : Ω ↦ (Cᵀ * A * C) i j) μ := integrable_const _
  have h2 : Integrable
      (fun ω ↦ ∑ k₂ : Fin K, ∑ k₁ : Fin K, C k₁ i * A k₁ k₂ * E ω k₂ j) μ :=
    integrable_finsetSum Finset.univ fun k₂ _ ↦ integrable_finsetSum Finset.univ fun k₁ _ ↦
      (hE_int k₂ j).const_mul _
  have h3 : Integrable
      (fun ω ↦ ∑ k₂ : Fin K, ∑ k₁ : Fin K, A k₁ k₂ * C k₂ j * E ω k₁ i) μ :=
    integrable_finsetSum Finset.univ fun k₂ _ ↦ integrable_finsetSum Finset.univ fun k₁ _ ↦
      (hE_int k₁ i).const_mul _
  have h4 : Integrable
      (fun ω ↦ ∑ k₂ : Fin K, ∑ k₁ : Fin K, A k₁ k₂ * (E ω k₁ i * E ω k₂ j)) μ :=
    integrable_finsetSum Finset.univ fun k₂ _ ↦ integrable_finsetSum Finset.univ fun k₁ _ ↦
      (hE_sq_int k₁ i k₂ j).const_mul _
  have h12 : Integrable
      (fun ω ↦ (Cᵀ * A * C) i j +
        ∑ k₂ : Fin K, ∑ k₁ : Fin K, C k₁ i * A k₁ k₂ * E ω k₂ j) μ := h1.add h2
  have h123 : Integrable
      (fun ω ↦ (Cᵀ * A * C) i j +
        ∑ k₂ : Fin K, ∑ k₁ : Fin K, C k₁ i * A k₁ k₂ * E ω k₂ j +
        ∑ k₂ : Fin K, ∑ k₁ : Fin K, A k₁ k₂ * C k₂ j * E ω k₁ i) μ := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2, integral_const,
    probReal_univ, one_smul]
  have hint2 :
      ∫ ω, ∑ k₂ : Fin K, ∑ k₁ : Fin K, C k₁ i * A k₁ k₂ * E ω k₂ j ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun k₂ _ ↦ integrable_finsetSum Finset.univ fun k₁ _ ↦
      (hE_int k₂ j).const_mul _]
    refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k₁ _ ↦ (hE_int k₂ j).const_mul _]
    refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
    rw [integral_const_mul, hE_mean, mul_zero]
  have hint3 :
      ∫ ω, ∑ k₂ : Fin K, ∑ k₁ : Fin K, A k₁ k₂ * C k₂ j * E ω k₁ i ∂μ = 0 := by
    rw [integral_finsetSum Finset.univ fun k₂ _ ↦ integrable_finsetSum Finset.univ fun k₁ _ ↦
      (hE_int k₁ i).const_mul _]
    refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k₁ _ ↦ (hE_int k₁ i).const_mul _]
    refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
    rw [integral_const_mul, hE_mean, mul_zero]
  have hprod_eq : ∀ k₁ k₂ : Fin K,
      ∫ ω, E ω k₁ i * E ω k₂ j ∂μ = if k₁ = k₂ ∧ i = j then σ_e ^ 2 else 0 := by
    intro k₁ k₂
    have hcov_id : cov[fun ω ↦ E ω k₁ i, fun ω ↦ E ω k₂ j; μ] =
        ∫ ω, E ω k₁ i * E ω k₂ j ∂μ := by
      rw [covariance]
      congr 1 with ω
      rw [hE_mean k₁ i, hE_mean k₂ j, sub_zero, sub_zero]
    rw [← hcov_id, hE_cov]
  have hint4 :
      ∫ ω, ∑ k₂ : Fin K, ∑ k₁ : Fin K, A k₁ k₂ * (E ω k₁ i * E ω k₂ j) ∂μ =
        if i = j then A.trace * σ_e ^ 2 else 0 := by
    rw [integral_finsetSum Finset.univ fun k₂ _ ↦ integrable_finsetSum Finset.univ fun k₁ _ ↦
      (hE_sq_int k₁ i k₂ j).const_mul _]
    have hinner_int : ∀ k₂ : Fin K,
        ∫ ω, ∑ k₁ : Fin K, A k₁ k₂ * (E ω k₁ i * E ω k₂ j) ∂μ =
          ∑ k₁ : Fin K, A k₁ k₂ * ∫ ω, E ω k₁ i * E ω k₂ j ∂μ := by
      intro k₂
      rw [integral_finsetSum Finset.univ fun k₁ _ ↦ (hE_sq_int k₁ i k₂ j).const_mul _]
      simp_rw [integral_const_mul]
    simp_rw [hinner_int, hprod_eq]
    by_cases hij : i = j
    · subst hij
      simp only [and_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        Matrix.trace, Matrix.diag, ← Finset.sum_mul]
    · simp [hij]
  rw [hint2, hint3, hint4, add_zero, add_zero, expectedG_apply]

/-- Specialization of `\eqref{Eq:EG}` to $A = \mathrm{diag}(p) - p p^\top$ when $\sum_k p_k = 1$,
giving $\mathbb{E}[(C+E)^\top (\mathrm{diag}(p)-pp^\top) (C+E)]_{ij} =
(C^\top(\mathrm{diag}(p)-pp^\top)C)_{ij} + (1 - \sum_k p_k^2)\sigma_e^2 \delta_{ij}$. -/
theorem integral_randomG_simplexCenteredCov_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (C : Matrix (Fin K) (Fin d) ℝ) {p : Fin K → ℝ}
    (hp : ∑ k : Fin K, p k = 1) (σ_e : ℝ) (E : Ω → Matrix (Fin K) (Fin d) ℝ)
    (hE_int : ∀ k j, Integrable (fun ω ↦ E ω k j) μ)
    (hE_sq_int : ∀ k₁ j₁ k₂ j₂, Integrable (fun ω ↦ E ω k₁ j₁ * E ω k₂ j₂) μ)
    (hE_mean : ∀ k j, ∫ ω, E ω k j ∂μ = 0)
    (hE_cov : ∀ k₁ j₁ k₂ j₂,
      cov[fun ω ↦ E ω k₁ j₁, fun ω ↦ E ω k₂ j₂; μ] =
        if k₁ = k₂ ∧ j₁ = j₂ then σ_e ^ 2 else 0)
    (i j : Fin d) :
    ∫ ω, ((C + E ω)ᵀ * simplexCenteredCov p * (C + E ω)) i j ∂μ =
      (Cᵀ * simplexCenteredCov p * C) i j +
        if i = j then (1 - ∑ k : Fin K, p k ^ 2) * σ_e ^ 2 else 0 := by
  rw [integral_randomG_entry C (simplexCenteredCov p) σ_e E hE_int hE_sq_int hE_mean hE_cov i j,
    expectedG_apply, trace_simplexCenteredCov_of_sum_eq_one hp]

end ExpectedG

/-! ### 2. Concrete Isotropic Gaussian Residual Instantiation -/

section GaussianInstantiation

variable {K d : ℕ}

/-- The product Gaussian law $\bigotimes_{k=1}^K \mathcal{N}(0, \sigma_e^2 I_d)$ on
`Fin K → EuclideanSpace ℝ (Fin d)`. -/
def gaussianResidualMeasure (K d : ℕ) (σ_e : ℝ) :
    Measure (Fin K → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin K ↦
    ProbabilityTheory.multivariateGaussian 0 (σ_e ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem gaussianResidualMeasure_def (K d : ℕ) (σ_e : ℝ) :
    gaussianResidualMeasure K d σ_e =
      Measure.pi fun _ : Fin K ↦
        ProbabilityTheory.multivariateGaussian 0 (σ_e ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  unfold gaussianResidualMeasure
  rfl

instance isProbabilityMeasure_gaussianResidualMeasure (K d : ℕ) (σ_e : ℝ) :
    IsProbabilityMeasure (gaussianResidualMeasure K d σ_e) := by
  rw [gaussianResidualMeasure_def]
  infer_instance

private lemma posSemidef_sq_smul_one (d : ℕ) (σ_e : ℝ) :
    (σ_e ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).smul (sq_nonneg σ_e)

private lemma memLp_two_gaussianResidual_entry (K d : ℕ) (σ_e : ℝ) (k : Fin K) (j : Fin d) :
    MemLp (fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k j) 2
      (gaussianResidualMeasure K d σ_e) := by
  let ν := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (σ_e ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hmp : MeasurePreserving (Function.eval k) (gaussianResidualMeasure K d σ_e) ν := by
    rw [gaussianResidualMeasure_def]
    exact MeasureTheory.measurePreserving_eval _ k
  have hproj : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) 2 ν := by
    have hid : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν :=
      ProbabilityTheory.IsGaussian.memLp_two_id
    exact hid.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
  have hcomp : MemLp ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ∘ Function.eval k) 2
      (gaussianResidualMeasure K d σ_e) :=
    hproj.comp_measurePreserving hmp
  simpa [Function.comp_def] using hcomp

theorem gaussianResidual_integrable (K d : ℕ) (σ_e : ℝ) (k : Fin K) (j : Fin d) :
    Integrable (fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k j)
      (gaussianResidualMeasure K d σ_e) :=
  (memLp_two_gaussianResidual_entry K d σ_e k j).integrable one_le_two

theorem gaussianResidual_sq_integrable (K d : ℕ) (σ_e : ℝ)
    (k₁ : Fin K) (j₁ : Fin d) (k₂ : Fin K) (j₂ : Fin d) :
    Integrable (fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₁ j₁ * ω k₂ j₂)
      (gaussianResidualMeasure K d σ_e) :=
  (memLp_two_gaussianResidual_entry K d σ_e k₁ j₁).integrable_mul
    (memLp_two_gaussianResidual_entry K d σ_e k₂ j₂)

theorem gaussianResidual_integral_eq_zero (K d : ℕ) (σ_e : ℝ) (k : Fin K) (j : Fin d) :
    ∫ ω : Fin K → EuclideanSpace ℝ (Fin d), ω k j ∂(gaussianResidualMeasure K d σ_e) = 0 := by
  let ν := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (σ_e ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  have heval :
      ∫ ω : Fin K → EuclideanSpace ℝ (Fin d), ω k j ∂(gaussianResidualMeasure K d σ_e) =
        ∫ x : EuclideanSpace ℝ (Fin d), x j ∂ν := by
    rw [gaussianResidualMeasure_def]
    exact MeasureTheory.integral_comp_eval
      (X := fun _ : Fin K ↦ EuclideanSpace ℝ (Fin d)) (i := k)
      (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x j)
      (Measurable.aestronglyMeasurable (by fun_prop))
  rw [heval]
  have hid : ∫ x : EuclideanSpace ℝ (Fin d), x ∂ν = 0 :=
    ProbabilityTheory.integral_id_multivariateGaussian
  have hproj :
      ∫ x : EuclideanSpace ℝ (Fin d), (EuclideanSpace.proj (𝕜 := ℝ) j) x ∂ν =
        (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ x : EuclideanSpace ℝ (Fin d), x ∂ν) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm ProbabilityTheory.IsGaussian.integrable_id
  simpa [hid, EuclideanSpace.proj] using hproj

theorem gaussianResidual_cov_eq (K d : ℕ) (σ_e : ℝ)
    (k₁ : Fin K) (j₁ : Fin d) (k₂ : Fin K) (j₂ : Fin d) :
    cov[fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₁ j₁,
        fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₂ j₂;
        gaussianResidualMeasure K d σ_e] =
      if k₁ = k₂ ∧ j₁ = j₂ then σ_e ^ 2 else 0 := by
  by_cases hk : k₁ = k₂
  · subst hk
    let ν := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ_e ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
    have hmp : MeasurePreserving (Function.eval k₁) (gaussianResidualMeasure K d σ_e) ν := by
      rw [gaussianResidualMeasure_def]
      exact MeasureTheory.measurePreserving_eval _ k₁
    have hcov_map :
        cov[fun x : EuclideanSpace ℝ (Fin d) ↦ x j₁,
            fun x : EuclideanSpace ℝ (Fin d) ↦ x j₂;
            (gaussianResidualMeasure K d σ_e).map (Function.eval k₁)] =
          cov[fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₁ j₁,
              fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₁ j₂;
              gaussianResidualMeasure K d σ_e] := by
      simpa [Function.comp_def] using
        ProbabilityTheory.covariance_map
          (Measurable.aestronglyMeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop))
          (Measurable.aemeasurable (by fun_prop))
    rw [← hcov_map, hmp.map_eq,
      ProbabilityTheory.covariance_eval_multivariateGaussian (posSemidef_sq_smul_one d σ_e) j₁ j₂]
    by_cases hj : j₁ = j₂
    · simp [hj]
    · simp [hj]
  · have hindep_coords :
        ProbabilityTheory.iIndepFun
          (fun k (ω : Fin K → EuclideanSpace ℝ (Fin d)) ↦ ω k)
          (gaussianResidualMeasure K d σ_e) := by
      rw [gaussianResidualMeasure_def]
      exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
    have hindep_pair :
        (fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₁) ⟂ᵢ[gaussianResidualMeasure K d σ_e]
          (fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₂) :=
      hindep_coords.indepFun hk
    have hindep_entry :
        (fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₁ j₁) ⟂ᵢ[gaussianResidualMeasure K d σ_e]
          (fun ω : Fin K → EuclideanSpace ℝ (Fin d) ↦ ω k₂ j₂) :=
      hindep_pair.comp
        (φ := fun x : EuclideanSpace ℝ (Fin d) ↦ x j₁)
        (ψ := fun x : EuclideanSpace ℝ (Fin d) ↦ x j₂)
        (by fun_prop) (by fun_prop)
    have hzero := hindep_entry.covariance_eq_zero
      (memLp_two_gaussianResidual_entry K d σ_e k₁ j₁)
      (memLp_two_gaussianResidual_entry K d σ_e k₂ j₂)
    simp [hk, hzero]

/-- Concrete Gaussian realization of `\eqref{Eq:EG}` on `Fin K → EuclideanSpace ℝ (Fin d)`
under $\bigotimes_{k=1}^K \mathcal{N}(0, \sigma_e^2 I_d)$. -/
theorem integral_gaussian_randomG_entry (C : Matrix (Fin K) (Fin d) ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (σ_e : ℝ) (i j : Fin d) :
    ∫ ω : Fin K → EuclideanSpace ℝ (Fin d),
        ((C + meanMatrix ω)ᵀ * A * (C + meanMatrix ω)) i j ∂(gaussianResidualMeasure K d σ_e) =
      expectedG C A σ_e i j := by
  refine integral_randomG_entry C A σ_e (fun ω ↦ meanMatrix ω)
    (fun k l ↦ by simpa [meanMatrix_apply] using gaussianResidual_integrable K d σ_e k l)
    (fun k₁ l₁ k₂ l₂ ↦ by
      simpa [meanMatrix_apply] using gaussianResidual_sq_integrable K d σ_e k₁ l₁ k₂ l₂)
    (fun k l ↦ by simpa [meanMatrix_apply] using gaussianResidual_integral_eq_zero K d σ_e k l)
    (fun k₁ l₁ k₂ l₂ ↦ by
      simpa [meanMatrix_apply] using gaussianResidual_cov_eq K d σ_e k₁ l₁ k₂ l₂)
    i j

end GaussianInstantiation

/-! ### 3. Orthonormal Canonical Block Form of Expected G-Term -/

section CanonicalBlockForm

variable {K d : ℕ}

/-- Top-left `K × K` embedding of `A` into a `d × d` matrix padded by zeros outside `Fin K`. -/
def blockPad (d K : ℕ) (A : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun (i j : Fin d) ↦
    if hi : (i : ℕ) < K then
      if hj : (j : ℕ) < K then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0

theorem blockPad_def (d K : ℕ) (A : Matrix (Fin K) (Fin K) ℝ) :
    blockPad d K A = Matrix.of fun (i j : Fin d) ↦
      if hi : (i : ℕ) < K then
        if hj : (j : ℕ) < K then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0 := by
  unfold blockPad
  rfl

@[simp, grind =]
theorem blockPad_apply (d K : ℕ) (A : Matrix (Fin K) (Fin K) ℝ) (i j : Fin d) :
    blockPad d K A i j =
      if hi : (i : ℕ) < K then
        if hj : (j : ℕ) < K then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0 := by
  rw [blockPad_def]
  rfl

theorem blockPad_isHermitian (d K : ℕ) {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsHermitian) :
    (blockPad d K A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, blockPad_apply]
  by_cases hi : (i : ℕ) < K <;> by_cases hj : (j : ℕ) < K
  · simp only [hi, hj, ↓reduceDIte]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA ⟨i, hi⟩) ⟨j, hj⟩
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

theorem trace_blockPad (hKd : K ≤ d) (A : Matrix (Fin K) (Fin K) ℝ) :
    (blockPad d K A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, blockPad_apply]
  refine Finset.sum_bij_ne_zero
    (fun (i : Fin d) _ hi ↦ (⟨i, by
      split_ifs at hi with h
      · exact h
      · exact absurd rfl hi⟩ : Fin K))
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k _ hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le k.2 hKd⟩, Finset.mem_univ _, by simp [hk], by simp⟩)
    (fun i _ hi ↦ by
      have hlt : (i : ℕ) < K := by
        by_contra hge
        simp [hge] at hi
      simp [hlt])

theorem trace_blockPad_mul_self (hKd : K ≤ d) (A : Matrix (Fin K) (Fin K) ℝ) :
    (blockPad d K A * blockPad d K A).trace = (A * A).trace := by
  have hmul : blockPad d K A * blockPad d K A = blockPad d K (A * A) := by
    ext i j
    simp only [Matrix.mul_apply, blockPad_apply]
    by_cases hi : (i : ℕ) < K <;> by_cases hj : (j : ℕ) < K
    · simp only [hi, hj, ↓reduceDIte]
      have hterm : ∀ l : Fin d,
          (if hl : (l : ℕ) < K then A ⟨i, hi⟩ ⟨l, hl⟩ else 0) *
            (if hl : (l : ℕ) < K then A ⟨l, hl⟩ ⟨j, hj⟩ else 0) =
          if hl : (l : ℕ) < K then A ⟨i, hi⟩ ⟨l, hl⟩ * A ⟨l, hl⟩ ⟨j, hj⟩ else 0 := by
        intro l; by_cases hl : (l : ℕ) < K <;> simp [hl]
      simp_rw [hterm]
      refine Finset.sum_bij_ne_zero
        (fun (l : Fin d) _ hl ↦ (⟨l, by
          split_ifs at hl with h
          · exact h
          · exact absurd rfl hl⟩ : Fin K))
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le k.2 hKd⟩, Finset.mem_univ _, by simp [hk], by simp⟩)
        (fun l _ hl ↦ by
          have hlt : (l : ℕ) < K := by
            by_contra hge
            simp [hge] at hl
          simp [hlt])
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  rw [hmul, trace_blockPad hKd]

/-- Orthonormal canonical block form (`\eqref{Eq:EG}`, line 2): when `K ≤ d`, `0 < d`, `σ_c ≠ 0`,
and the class logit gradient means `c k ∈ ℝ^d` are pairwise orthogonal with `‖c k‖^2 = d * σ_c^2`,
there exists an orthogonal matrix `Q : Matrix (Fin d) (Fin d) ℝ` (`Qᵀ * Q = 1 ∧ Q * Qᵀ = 1`)
conjugating `expectedG (meanMatrix c) A σ_e` to
`((d : ℝ) * σ_c ^ 2) • blockPad d K A + (A.trace * σ_e ^ 2) • 1`. -/
theorem exists_orth_conj_expectedG_eq_blockPad (hKd : K ≤ d) (hd : 0 < d)
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin K) (Fin K) ℝ)
    {σ_c : ℝ} (hσc : σ_c ≠ 0) (σ_e : ℝ)
    (horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0)
    (hnorm : ∀ k : Fin K, ‖c k‖ ^ 2 = (d : ℝ) * σ_c ^ 2) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
        Qᵀ * expectedG (meanMatrix c) A σ_e * Q =
          ((d : ℝ) * σ_c ^ 2) • blockPad d K A + (A.trace * σ_e ^ 2) • 1 := by
  let scale : ℝ := Real.sqrt d * |σ_c|
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hscale_pos : 0 < scale := by positivity
  have hscale_sq : scale ^ 2 = (d : ℝ) * σ_c ^ 2 := by
    dsimp [scale]; rw [mul_pow, Real.sq_sqrt hd_pos.le, sq_abs]
  let s : Set (Fin d) := {i : Fin d | (i : ℕ) < K}
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if hi : (i : ℕ) < K then scale⁻¹ • c ⟨i, hi⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
    have hi₁' : (i₁ : ℕ) < K := hi₁
    have hi₂' : (i₂ : ℕ) < K := hi₂
    simp only [Set.domRestrict_apply, v, hi₁', hi₂', ↓reduceDIte, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    by_cases hij : (⟨i₁, hi₁⟩ : s) = ⟨i₂, hi₂⟩
    · have hi_eq : i₁ = i₂ := Subtype.mk.inj hij
      subst hi_eq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq,
        hnorm, ← hscale_sq]
      field_simp [hscale_pos.ne']
    · have hk_ne : (⟨i₁, hi₁'⟩ : Fin K) ≠ ⟨i₂, hi₂'⟩ := fun h ↦
        hij (Subtype.ext (Fin.ext (Fin.mk.inj h)))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), horth hk_ne, mul_zero, mul_zero]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let Q : Matrix (Fin d) (Fin d) ℝ := e.toBasis.toMatrix b.toBasis
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      e.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hQQT : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      e.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hQ_entry (i j : Fin d) : Q i j = b j i := by
    simp [Q, e, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hCQ : meanMatrix c * Q =
      Matrix.of fun (k : Fin K) (j : Fin d) ↦ if (k : ℕ) = (j : ℕ) then scale else 0 := by
    ext k j
    simp only [Matrix.mul_apply, meanMatrix_apply, hQ_entry, Matrix.of_apply]
    have hinner : ∑ i : Fin d, c k i * b j i = ⟪c k, b j⟫ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hinner]
    let jk : Fin d := ⟨k, Nat.lt_of_lt_of_le k.2 hKd⟩
    have hc_eq : c k = scale • b jk := by
      have hbj := hb jk k.2
      simp only [v, jk, k.2, ↓reduceDIte] at hbj
      rw [hbj, smul_smul, mul_inv_cancel₀ hscale_pos.ne', one_smul]
    rw [hc_eq, inner_smul_left, RCLike.conj_to_real,
      orthonormal_iff_ite.mp b.orthonormal jk j]
    by_cases hkj : (k : ℕ) = (j : ℕ)
    · have hjk_eq : jk = j := Fin.ext hkj
      simp [hkj, hjk_eq]
    · have hjk_ne : jk ≠ j := fun h ↦ hkj (congrArg Fin.val h)
      simp [hkj, hjk_ne]
  have hquad : Qᵀ * (meanMatrix c)ᵀ * A * meanMatrix c * Q =
      ((d : ℝ) * σ_c ^ 2) • blockPad d K A := by
    have hassoc : Qᵀ * (meanMatrix c)ᵀ * A * meanMatrix c * Q =
        (meanMatrix c * Q)ᵀ * A * (meanMatrix c * Q) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc, hCQ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
      blockPad_apply, smul_eq_mul]
    by_cases hi : (i : ℕ) < K <;> by_cases hj : (j : ℕ) < K
    · simp only [hi, hj, ↓reduceDIte]
      have h1 (k₂ : Fin K) :
          (∑ k₁ : Fin K, (if (k₁ : ℕ) = (i : ℕ) then scale else 0) * A k₁ k₂) =
            scale * A ⟨i, hi⟩ k₂ := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro k₁ _ hk₁
          simp [show (k₁ : ℕ) ≠ (i : ℕ) from fun h ↦ hk₁ (Fin.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [h1]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp only [↓reduceIte, ← hscale_sq]; ring
      · intro k₂ _ hk₂
        simp [show (k₂ : ℕ) ≠ (j : ℕ) from fun h ↦ hk₂ (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hi, hj, ↓reduceDIte, mul_zero]
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      simp [show (k₂ : ℕ) ≠ (j : ℕ) from fun h ↦ hj (h ▸ k₂.2)]
    · simp only [hi, ↓reduceDIte, mul_zero]
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      have hzero₁ :
          ∑ k₁ : Fin K, (if (k₁ : ℕ) = (i : ℕ) then scale else 0) * A k₁ k₂ = 0 := by
        refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
        simp [show (k₁ : ℕ) ≠ (i : ℕ) from fun h ↦ hi (h ▸ k₁.2)]
      rw [hzero₁, zero_mul]
    · simp only [hi, ↓reduceDIte, mul_zero]
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      simp [show (k₂ : ℕ) ≠ (j : ℕ) from fun h ↦ hj (h ▸ k₂.2)]
  refine ⟨Q, hQTQ, hQQT, ?_⟩
  rw [expectedG_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hQTQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hquad]

end CanonicalBlockForm

/-! ### 4. Closed-Form Positive Curvature and Monotonicity in Dimension `d` -/

section PositiveCurvatureClosedForm

variable {K d : ℕ}

/-- Closed-form positive curvature `\eqref{Eq:trace-over-norm}` of $\mathbb{E}_e[G_*]$:
$$\frac{\mathrm{Tr}(\mathbb{E}_e G_*)}{\|\mathbb{E}_e G_*\|_F}
  = \frac{\sqrt{d}(\sigma_c^2 + \sigma_e^2)}
         {\sqrt{\sigma_e^4 + 2\sigma_e^2\sigma_c^2 + d\sigma_c^4 \Gamma_p^{-2}}},$$
valid whenever `K ≤ d`, `0 < d`, `p` is not one-hot, and the class logit gradient means
`c k ∈ ℝ^d` are pairwise orthogonal with `‖c k‖^2 = d * σ_c^2` (covering both `σ_c ≠ 0`
and `σ_c = 0, σ_e ≠ 0`). -/
theorem positiveCurvature_expectedG_simplexCenteredCov (hKd : K ≤ d) (hd : 0 < d)
    (c : Fin K → EuclideanSpace ℝ (Fin d)) {p : Fin K → ℝ}
    (hp : (Finset.univ : Finset (Fin K)).IsSimplexWeightOn p)
    (hne : ∀ k : Fin K, p ≠ Pi.single k 1)
    (σ_c σ_e : ℝ)
    (horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0)
    (hnorm : ∀ k : Fin K, ‖c k‖ ^ 2 = (d : ℝ) * σ_c ^ 2) :
    positiveCurvature (expectedG (meanMatrix c) (simplexCenteredCov p) σ_e) =
      (Real.sqrt d * (σ_c ^ 2 + σ_e ^ 2)) /
        Real.sqrt (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * (gammaP p)⁻¹ ^ 2) := by
  let A := simplexCenteredCov p
  have htrA_pos : 0 < A.trace := trace_simplexCenteredCov_pos_of_ne_oneHot hp hne
  have hA_herm : A.IsHermitian := simplexCenteredCov_isHermitian p
  have hγ_inv_sq : (gammaP p)⁻¹ ^ 2 = (A * A).trace / A.trace ^ 2 := by
    rw [inv_pow, gammaP_def, sq_positiveCurvature_eq_effectiveRank hA_herm,
      Matrix.effectiveRank_def, inv_div]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hσc : σ_c = 0
  · subst hσc
    have hc0 : meanMatrix c = 0 := by
      ext k j
      have hck0 : c k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by simp [hnorm k]))
      simp [meanMatrix_apply, hck0]
    have hG_eq : expectedG (meanMatrix c) A σ_e =
        (A.trace * σ_e ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [expectedG_def, hc0, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add]
    rw [positiveCurvature_eq_trace_div_sqrt_trace_sq (expectedG_isHermitian _ hA_herm σ_e), hG_eq]
    have htrG : ((A.trace * σ_e ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).trace =
        (d : ℝ) * (A.trace * σ_e ^ 2) := by
      simp [Matrix.trace_smul, smul_eq_mul]; ring
    have hGG : (((A.trace * σ_e ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        ((A.trace * σ_e ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).trace =
        (d : ℝ) * (A.trace * σ_e ^ 2) ^ 2 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ← sq]
      ring
    rw [htrG, hGG]
    by_cases hσe : σ_e = 0
    · subst hσe; simp
    · have hσe2_pos : 0 < σ_e ^ 2 := sq_pos_of_ne_zero hσe
      have hcoeff_pos : 0 < A.trace * σ_e ^ 2 := mul_pos htrA_pos hσe2_pos
      have hsqrt_num : Real.sqrt ((d : ℝ) * (A.trace * σ_e ^ 2) ^ 2) =
          Real.sqrt d * (A.trace * σ_e ^ 2) := by
        rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hcoeff_pos.le]
      have hsqrt_den : Real.sqrt (σ_e ^ 4) = σ_e ^ 2 := by
        rw [show σ_e ^ 4 = (σ_e ^ 2) ^ 2 by ring, Real.sqrt_sq hσe2_pos.le]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
        mul_zero, zero_mul]
      rw [hsqrt_num, hsqrt_den, mul_div_mul_right _ _ hcoeff_pos.ne',
        mul_div_cancel_right₀ _ hσe2_pos.ne']
      calc
        (d : ℝ) / Real.sqrt d = (Real.sqrt d * Real.sqrt d) / Real.sqrt d := by
          rw [Real.mul_self_sqrt hd_pos.le]
        _ = Real.sqrt d := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hd_pos).ne'
  · obtain ⟨Q, hQTQ, _, hconj⟩ :=
      exists_orth_conj_expectedG_eq_blockPad hKd hd c A hσc σ_e horth hnorm
    let M : Matrix (Fin d) (Fin d) ℝ :=
      ((d : ℝ) * σ_c ^ 2) • blockPad d K A + (A.trace * σ_e ^ 2) • 1
    have hM_herm : M.IsHermitian := by
      ext i j
      by_cases hij : i = j
      · subst hij; rfl
      · simp only [M, Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, blockPad_apply, Matrix.one_apply, hij, Ne.symm hij,
          ↓reduceIte, mul_zero, add_zero]
        by_cases hi : (i : ℕ) < K <;> by_cases hj : (j : ℕ) < K
        · simp only [hi, hj, ↓reduceDIte]
          have hA' : A ⟨j, hj⟩ ⟨i, hi⟩ = A ⟨i, hi⟩ ⟨j, hj⟩ := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA_herm ⟨i, hi⟩) ⟨j, hj⟩
          rw [hA']
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
    have hpc_conj : positiveCurvature (expectedG (meanMatrix c) A σ_e) = positiveCurvature M := by
      have h2 := positiveCurvature_orth_conj (H := expectedG (meanMatrix c) A σ_e) hQTQ
      rw [hconj] at h2
      exact h2.symm
    rw [hpc_conj, positiveCurvature_eq_trace_div_sqrt_trace_sq hM_herm]
    have htrM : M.trace = (d : ℝ) * A.trace * (σ_c ^ 2 + σ_e ^ 2) := by
      dsimp [M]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_blockPad hKd A,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      ring
    have hMM : (M * M).trace =
        (d : ℝ) * A.trace ^ 2 *
          (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * (gammaP p)⁻¹ ^ 2) := by
      dsimp [M]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        trace_blockPad_mul_self hKd A, trace_blockPad hKd A, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hγ_inv_sq]
      field_simp [htrA_pos.ne']
      ring
    rw [htrM, hMM]
    have hinner_nn :
        0 ≤ σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * (gammaP p)⁻¹ ^ 2 := by
      positivity
    rw [Real.sqrt_mul (mul_nonneg hd_pos.le (sq_nonneg _)), Real.sqrt_mul hd_pos.le,
      Real.sqrt_sq htrA_pos.le]
    have hfac_ne : Real.sqrt d * A.trace ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr hd_pos).ne' htrA_pos.ne'
    calc
      ((d : ℝ) * A.trace * (σ_c ^ 2 + σ_e ^ 2)) /
          (Real.sqrt d * A.trace *
            Real.sqrt (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * (gammaP p)⁻¹ ^ 2))
        = ((Real.sqrt d * A.trace) * (Real.sqrt d * (σ_c ^ 2 + σ_e ^ 2))) /
            ((Real.sqrt d * A.trace) *
              Real.sqrt
                (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * (gammaP p)⁻¹ ^ 2)) := by
          have hsqd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
          calc
            ((d : ℝ) * A.trace * (σ_c ^ 2 + σ_e ^ 2)) /
                (Real.sqrt d * A.trace *
                  Real.sqrt
                    (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * (gammaP p)⁻¹ ^ 2))
            _ = (Real.sqrt d * Real.sqrt d * A.trace * (σ_c ^ 2 + σ_e ^ 2)) /
                  (Real.sqrt d * A.trace *
                    Real.sqrt (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 +
                      (d : ℝ) * σ_c ^ 4 * (gammaP p)⁻¹ ^ 2)) := by
                  rw [hsqd]
            _ = _ := by ring
      _ = (Real.sqrt d * (σ_c ^ 2 + σ_e ^ 2)) /
            Real.sqrt
              (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * (gammaP p)⁻¹ ^ 2) :=
          mul_div_mul_left _ _ hfac_ne

/-- Closed-form positive curvature expression `\eqref{Eq:trace-over-norm}` as a function of
dimension `d` and scalar parameters `σ_c`, `σ_e`, and `γ = Γ_p`. -/
def expectedGCurvature (d : ℕ) (σ_c σ_e γ : ℝ) : ℝ :=
  (Real.sqrt d * (σ_c ^ 2 + σ_e ^ 2)) /
    Real.sqrt (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * γ⁻¹ ^ 2)

theorem expectedGCurvature_def (d : ℕ) (σ_c σ_e γ : ℝ) :
    expectedGCurvature d σ_c σ_e γ =
      (Real.sqrt d * (σ_c ^ 2 + σ_e ^ 2)) /
        Real.sqrt (σ_e ^ 4 + 2 * σ_e ^ 2 * σ_c ^ 2 + (d : ℝ) * σ_c ^ 4 * γ⁻¹ ^ 2) := by
  unfold expectedGCurvature
  rfl

/-- Dimension monotonicity of expected G-term positive curvature (`Sec:Features`, line 264):
for any `d₁ ≤ d₂`, `expectedGCurvature d₁ σ_c σ_e γ ≤ expectedGCurvature d₂ σ_c σ_e γ`. -/
theorem expectedGPositiveCurvature_mono_dim {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (σ_c σ_e γ : ℝ) :
    expectedGCurvature d₁ σ_c σ_e γ ≤ expectedGCurvature d₂ σ_c σ_e γ := by
  rw [expectedGCurvature_def, expectedGCurvature_def]
  simp_rw [mul_assoc]
  set a : ℝ := σ_c ^ 2 + σ_e ^ 2
  set b : ℝ := σ_e ^ 4 + 2 * (σ_e ^ 2 * σ_c ^ 2)
  set u : ℝ := σ_c ^ 4 * γ⁻¹ ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hd_cast : (d₁ : ℝ) ≤ (d₂ : ℝ) := Nat.cast_le.mpr hd
  by_cases hd₁ : d₁ = 0
  · subst hd₁
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_div]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha) (Real.sqrt_nonneg _)
  · have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd₁)
    by_cases hzero : b + (d₁ : ℝ) * u = 0
    · have hb0 : b = 0 := by nlinarith
      have hu0 : u = 0 := by nlinarith
      have hσe0 : σ_e = 0 := by
        have h4 : (σ_e ^ 2) ^ 2 = 0 := by
          dsimp [b] at hb0; nlinarith [sq_nonneg (σ_e ^ 2), sq_nonneg σ_c]
        exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp h4)
      rcases mul_eq_zero.mp hu0 with hσc4 | hγ2
      · have hσc0 : σ_c = 0 :=
          sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linear_combination hσc4))
        have ha0 : a = 0 := by dsimp [a]; simp [hσc0, hσe0]
        simp [ha0]
      · simp [hσe0, b, u, hγ2]
    · have hden₁_pos : 0 < b + (d₁ : ℝ) * u :=
        (by positivity : 0 ≤ b + (d₁ : ℝ) * u).lt_of_ne' hzero
      have hden₂_pos : 0 < b + (d₂ : ℝ) * u := by nlinarith
      have hLHS_nn : 0 ≤ (Real.sqrt d₁ * a) / Real.sqrt (b + (d₁ : ℝ) * u) :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha) (Real.sqrt_nonneg _)
      have hRHS_nn : 0 ≤ (Real.sqrt d₂ * a) / Real.sqrt (b + (d₂ : ℝ) * u) :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha) (Real.sqrt_nonneg _)
      have hsq :
          ((Real.sqrt d₁ * a) / Real.sqrt (b + (d₁ : ℝ) * u)) ^ 2 ≤
            ((Real.sqrt d₂ * a) / Real.sqrt (b + (d₂ : ℝ) * u)) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d₁),
          Real.sq_sqrt (Nat.cast_nonneg d₂), Real.sq_sqrt hden₁_pos.le, Real.sq_sqrt hden₂_pos.le,
          div_le_div_iff₀ hden₁_pos hden₂_pos]
        have h1 : (d₁ : ℝ) * (b + (d₂ : ℝ) * u) ≤ (d₂ : ℝ) * (b + (d₁ : ℝ) * u) := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg a)
        linarith [
          show (d₁ : ℝ) * a ^ 2 * (b + (d₂ : ℝ) * u) = (d₁ : ℝ) * (b + (d₂ : ℝ) * u) * a ^ 2
            by ring,
          show (d₂ : ℝ) * a ^ 2 * (b + (d₁ : ℝ) * u) = (d₂ : ℝ) * (b + (d₁ : ℝ) * u) * a ^ 2
            by ring]
      nlinarith

/-- Strict dimension monotonicity of expected G-term positive curvature (`Sec:Features`,
line 264): when `0 < d₁ < d₂` and `σ_e ≠ 0`,
`expectedGCurvature d₁ σ_c σ_e γ < expectedGCurvature d₂ σ_c σ_e γ`. -/
theorem expectedGPositiveCurvature_strictMono_dim {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (σ_c : ℝ) {σ_e : ℝ} (hσe : σ_e ≠ 0) (γ : ℝ) :
    expectedGCurvature d₁ σ_c σ_e γ < expectedGCurvature d₂ σ_c σ_e γ := by
  rw [expectedGCurvature_def, expectedGCurvature_def]
  simp_rw [mul_assoc]
  set a : ℝ := σ_c ^ 2 + σ_e ^ 2
  set b : ℝ := σ_e ^ 4 + 2 * (σ_e ^ 2 * σ_c ^ 2)
  set u : ℝ := σ_c ^ 4 * γ⁻¹ ^ 2
  have hσe2_pos : 0 < σ_e ^ 2 := sq_pos_of_ne_zero hσe
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by
    dsimp [b]
    have h4 : 0 < σ_e ^ 4 := by
      rw [show σ_e ^ 4 = (σ_e ^ 2) ^ 2 by ring]
      exact sq_pos_of_pos hσe2_pos
    nlinarith [sq_nonneg σ_c]
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hd_lt : (d₁ : ℝ) < (d₂ : ℝ) := Nat.cast_lt.mpr hd
  have hden₁_pos : 0 < b + (d₁ : ℝ) * u := by nlinarith
  have hden₂_pos : 0 < b + (d₂ : ℝ) * u := by nlinarith
  have hLHS_nn : 0 ≤ (Real.sqrt d₁ * a) / Real.sqrt (b + (d₁ : ℝ) * u) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha_pos.le) (Real.sqrt_nonneg _)
  have hRHS_nn : 0 ≤ (Real.sqrt d₂ * a) / Real.sqrt (b + (d₂ : ℝ) * u) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha_pos.le) (Real.sqrt_nonneg _)
  have hsq :
      ((Real.sqrt d₁ * a) / Real.sqrt (b + (d₁ : ℝ) * u)) ^ 2 <
        ((Real.sqrt d₂ * a) / Real.sqrt (b + (d₂ : ℝ) * u)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d₁),
      Real.sq_sqrt (Nat.cast_nonneg d₂), Real.sq_sqrt hden₁_pos.le, Real.sq_sqrt hden₂_pos.le,
      div_lt_div_iff₀ hden₁_pos hden₂_pos]
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have h1 : (d₁ : ℝ) * (b + (d₂ : ℝ) * u) < (d₂ : ℝ) * (b + (d₁ : ℝ) * u) := by nlinarith
    have h2 := mul_lt_mul_of_pos_right h1 ha2_pos
    linarith [
      show (d₁ : ℝ) * a ^ 2 * (b + (d₂ : ℝ) * u) = (d₁ : ℝ) * (b + (d₂ : ℝ) * u) * a ^ 2
        by ring,
      show (d₂ : ℝ) * a ^ 2 * (b + (d₁ : ℝ) * u) = (d₂ : ℝ) * (b + (d₁ : ℝ) * u) * a ^ 2
        by ring]
  nlinarith

end PositiveCurvatureClosedForm

/-! ### 5. Expected Batch Cross-Entropy Gradient and Norm Identity -/

section BatchGradient

variable {B K d : ℕ}

/-- Expected batch cross-entropy gradient (`Sec:Features`, lines 277-280):
when `e ω μ k` has zero mean for every batch sample `μ : Fin B` and class `k : Fin K`,
$$\mathbb{E}_E\left[\frac{1}{B}\sum_{\mu=1}^B \sum_{k=1}^K
  (p_{\mu,k} - y_{\mu,k})(c_k + e_{\mu,k})\right]
  = \sum_{k=1}^K (\hat{Q}_k - Q_k) c_k$$
where $\hat{Q}_k = \frac{1}{B}\sum_\mu p_{\mu,k}$ and $Q_k = \frac{1}{B}\sum_\mu y_{\mu,k}$. -/
theorem integral_batchCrossEntropyGrad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : Fin K → EuclideanSpace ℝ (Fin d))
    (p y : Fin B → Fin K → ℝ)
    (e : Ω → Fin B → Fin K → EuclideanSpace ℝ (Fin d))
    (he_int : ∀ b k, Integrable (fun ω ↦ e ω b k) μ)
    (he_mean : ∀ b k, ∫ ω, e ω b k ∂μ = 0) :
    ∫ ω, (B : ℝ)⁻¹ •
        ∑ b : Fin B, ∑ k : Fin K, (p b k - y b k) • (c k + e ω b k) ∂μ =
      ∑ k : Fin K,
        (((B : ℝ)⁻¹ * ∑ b : Fin B, p b k) - ((B : ℝ)⁻¹ * ∑ b : Fin B, y b k)) • c k := by
  have hexpand : ∀ ω : Ω,
      (B : ℝ)⁻¹ • ∑ b : Fin B, ∑ k : Fin K, (p b k - y b k) • (c k + e ω b k) =
        (∑ k : Fin K,
          (((B : ℝ)⁻¹ * ∑ b : Fin B, p b k) - ((B : ℝ)⁻¹ * ∑ b : Fin B, y b k)) • c k) +
        (B : ℝ)⁻¹ • ∑ b : Fin B, ∑ k : Fin K, (p b k - y b k) • e ω b k := by
    intro ω
    simp_rw [smul_add, Finset.sum_add_distrib]
    rw [smul_add]
    congr 1
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    rw [Finset.sum_sub_distrib, mul_sub]
  simp_rw [hexpand]
  have hint_err : Integrable
      (fun ω ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, ∑ k : Fin K, (p b k - y b k) • e ω b k) μ :=
    Integrable.smul (B : ℝ)⁻¹
      (integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (he_int b k).smul (p b k - y b k))
  rw [integral_add (integrable_const _) hint_err, integral_const, probReal_univ, one_smul]
  have herr_zero :
      ∫ ω, (B : ℝ)⁻¹ • ∑ b : Fin B, ∑ k : Fin K, (p b k - y b k) • e ω b k ∂μ = 0 := by
    rw [integral_smul]
    have hsum0 :
        ∫ ω, ∑ b : Fin B, ∑ k : Fin K, (p b k - y b k) • e ω b k ∂μ = 0 := by
      rw [integral_finsetSum Finset.univ (f := fun b ω ↦ ∑ k : Fin K, (p b k - y b k) • e ω b k)
        fun b _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ (he_int b k).smul (p b k - y b k)]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun k ω ↦ (p b k - y b k) • e ω b k)
        fun k _ ↦ (he_int b k).smul (p b k - y b k)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_smul, he_mean, smul_zero]
    rw [hsum0, smul_zero]
  rw [herr_zero, add_zero]

/-- Exact squared Euclidean norm identity for the expected batch gradient when `c k` are
pairwise orthogonal with `‖c k‖^2 = d * σ_c^2`:
$\|\sum_k (\hat{Q}_k - Q_k) c_k\|^2 = d \sigma_c^2 \sum_k (\hat{Q}_k - Q_k)^2$. -/
theorem norm_sq_sum_sub_smul_of_orthonormal_scaled
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (Qhat Q : Fin K → ℝ) (σ_c : ℝ)
    (horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0)
    (hnorm : ∀ k : Fin K, ‖c k‖ ^ 2 = (d : ℝ) * σ_c ^ 2) :
    ‖∑ k : Fin K, (Qhat k - Q k) • c k‖ ^ 2 =
      (d : ℝ) * σ_c ^ 2 * ∑ k : Fin K, (Qhat k - Q k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [inner_sum]
  have hinner : ∀ k₂ : Fin K,
      ⟪(Qhat k₁ - Q k₁) • c k₁, (Qhat k₂ - Q k₂) • c k₂⟫ =
        if k₂ = k₁ then (d : ℝ) * σ_c ^ 2 * (Qhat k₁ - Q k₁) ^ 2 else 0 := by
    intro k₂
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    by_cases h : k₂ = k₁
    · subst h
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hnorm]
      ring
    · simp [h, horth (Ne.symm h)]
  simp [hinner]

/-- Exact Euclidean norm identity for the expected batch gradient when `c k` are pairwise
orthogonal with `‖c k‖^2 = d * σ_c^2`:
$\|\sum_k (\hat{Q}_k - Q_k) c_k\| = \sqrt{d} |\sigma_c| \sqrt{\sum_k (\hat{Q}_k - Q_k)^2}$. -/
theorem norm_sum_sub_smul_of_orthonormal_scaled
    (c : Fin K → EuclideanSpace ℝ (Fin d)) (Qhat Q : Fin K → ℝ) (σ_c : ℝ)
    (horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0)
    (hnorm : ∀ k : Fin K, ‖c k‖ ^ 2 = (d : ℝ) * σ_c ^ 2) :
    ‖∑ k : Fin K, (Qhat k - Q k) • c k‖ =
      Real.sqrt d * |σ_c| * Real.sqrt (∑ k : Fin K, (Qhat k - Q k) ^ 2) := by
  have hsq := norm_sq_sum_sub_smul_of_orthonormal_scaled c Qhat Q σ_c horth hnorm
  have hnn : 0 ≤ (d : ℝ) * σ_c ^ 2 * ∑ k : Fin K, (Qhat k - Q k) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ k : Fin K, (Qhat k - Q k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  rw [← Real.sqrt_sq (norm_nonneg _), hsq,
    Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg σ_c)),
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs]

/-- Concrete `Fin 2` counterexample disproving the paper's stated norm formula
$\|\sum_k c_k (\hat{Q}_k - Q_k)\| = d \sigma_c^2 \|\hat{Q} - Q\|_2$ (Section `\ref{Sec:Features}`,
line 281): for $d = 2, K = 2, \sigma_c = 1$, $c_0 = (\sqrt{2}, 0)$, $c_1 = (0, \sqrt{2})$,
$\hat{Q} = (1, 0)$, and $Q = (0, 1)$, the true gradient norm is $2$, whereas
$d \sigma_c^2 \sqrt{\sum_k (\hat{Q}_k - Q_k)^2} = 2\sqrt{2} \ne 2$. -/
theorem exists_counterexample_batchGradNorm_paper_formula :
    ∃ (c : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Qhat Q : Fin 2 → ℝ),
      (Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0) ∧
      (∀ k : Fin 2, ‖c k‖ ^ 2 = (2 : ℝ) * (1 : ℝ) ^ 2) ∧
      ‖∑ k : Fin 2, (Qhat k - Q k) • c k‖ ≠
        (2 : ℝ) * (1 : ℝ) ^ 2 * Real.sqrt (∑ k : Fin 2, (Qhat k - Q k) ^ 2) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ Real.sqrt 2 • e k
  let Qhat : Fin 2 → ℝ := ![1, 0]
  let Q : Fin 2 → ℝ := ![0, 1]
  have horth : Pairwise fun k₁ k₂ ↦ ⟪c k₁, c k₂⟫ = 0 := by
    intro k₁ k₂ hne
    simp [c, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal k₁ k₂, hne]
  have hnorm : ∀ k : Fin 2, ‖c k‖ ^ 2 = (2 : ℝ) * (1 : ℝ) ^ 2 := by
    intro k
    simp [c, norm_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), e.orthonormal.1 k]
  refine ⟨c, Qhat, Q, horth, hnorm, ?_⟩
  rw [norm_sum_sub_smul_of_orthonormal_scaled c Qhat Q 1 horth hnorm]
  have hsum : ∑ k : Fin 2, (Qhat k - Q k) ^ 2 = 2 := by
    simp [Fin.sum_univ_two, Qhat, Q]; norm_num
  rw [hsum]
  norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end BatchGradient

/-! ### 6. Expected Cross-Entropy Loss Lower Bound (Jensen and Gibbs) -/

section ExpectedLossLowerBound

/-- Tangent-line Jensen inequality for `-Real.log` on a probability space
(`Sec:Features`, line 283): if `p ω > 0` `μ`-a.e. and `p` and `fun ω ↦ -Real.log (p ω)`
are integrable, then $-\log(\mathbb{E}[p]) \le \mathbb{E}[-\log p]$. -/
theorem neg_log_integral_le_integral_neg_log {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : Ω → ℝ}
    (hp_pos : ∀ᵐ ω ∂μ, 0 < p ω)
    (hp_int : Integrable p μ)
    (hlog_int : Integrable (fun ω ↦ -Real.log (p ω)) μ) :
    -Real.log (∫ ω, p ω ∂μ) ≤ ∫ ω, -Real.log (p ω) ∂μ := by
  set m : ℝ := ∫ ω, p ω ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg_of_ae (hp_pos.mono fun _ h ↦ h.le)
  have hm_pos : 0 < m := by
    refine hm_nn.lt_of_ne' fun hm0 ↦ ?_
    have hae0 : p =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hp_pos.mono fun _ h ↦ h.le) hp_int).mp hm0
    rcases (hp_pos.and hae0).exists with ⟨ω₀, hpos₀, hzero₀⟩
    exact hpos₀.ne' hzero₀
  have htangent : ∀ᵐ ω ∂μ, 1 - p ω / m ≤ -Real.log (p ω) - (-Real.log m) := by
    filter_upwards [hp_pos] with ω hω
    have hlog := Real.log_le_sub_one_of_pos (div_pos hω hm_pos)
    rw [Real.log_div hω.ne' hm_pos.ne'] at hlog
    linarith
  have hleft_int : Integrable (fun ω ↦ 1 - p ω / m) μ :=
    (integrable_const (1 : ℝ)).sub (hp_int.div_const m)
  have hright_int : Integrable (fun ω ↦ -Real.log (p ω) - (-Real.log m)) μ :=
    hlog_int.sub (integrable_const (-Real.log m))
  have hint_le := integral_mono_ae hleft_int hright_int htangent
  rw [integral_sub (integrable_const (1 : ℝ)) (hp_int.div_const m),
    integral_sub hlog_int (integrable_const (-Real.log m)),
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_div] at hint_le
  have hm_div : m / m = 1 := div_self hm_pos.ne'
  change 1 - m / m ≤ (∫ ω, -Real.log (p ω) ∂μ) - (-Real.log m) at hint_le
  linarith

/-- Gibbs / AM-GM uniform lower bound on expected class-averaged cross-entropy (`Sec:Features`,
line 283): for any strictly positive probability vector `Qhat : Fin K → ℝ` with
$\sum_{k=1}^K \hat{Q}_k = 1$,
$$K \log K \le \sum_{k=1}^K (-\log \hat{Q}_k).$$ -/
theorem card_mul_log_le_sum_neg_log {K : ℕ} {Qhat : Fin K → ℝ}
    (hpos : ∀ k : Fin K, 0 < Qhat k) (hsum : ∑ k : Fin K, Qhat k = 1) :
    (K : ℝ) * Real.log K ≤ ∑ k : Fin K, (-Real.log (Qhat k)) := by
  by_cases hK : K = 0
  · subst hK; simp
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  have hterm : ∀ k : Fin K, 1 - (K : ℝ) * Qhat k ≤ -Real.log (Qhat k) - Real.log K := by
    intro k
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hK_pos (hpos k))
    rw [Real.log_mul hK_pos.ne' (hpos k).ne'] at hlog
    linarith
  have hsum_le :
      ∑ k ∈ (Finset.univ : Finset (Fin K)), (1 - (K : ℝ) * Qhat k) ≤
        ∑ k ∈ (Finset.univ : Finset (Fin K)), (-Real.log (Qhat k) - Real.log K) :=
    Finset.sum_le_sum fun k _ ↦ hterm k
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hsum_le
  linarith

/-- Equality characterization for `card_mul_log_le_sum_neg_log`:
$K \log K = \sum_{k=1}^K (-\log \hat{Q}_k)$ if and only if $\hat{Q}_k = 1/K$ for all $k$. -/
theorem card_mul_log_eq_sum_neg_log_iff {K : ℕ} {Qhat : Fin K → ℝ}
    (hpos : ∀ k : Fin K, 0 < Qhat k) (hsum : ∑ k : Fin K, Qhat k = 1) :
    (K : ℝ) * Real.log K = ∑ k : Fin K, (-Real.log (Qhat k)) ↔
      ∀ k : Fin K, Qhat k = (K : ℝ)⁻¹ := by
  constructor
  · intro heq
    by_cases hK : K = 0
    · subst hK; intro k; exact Fin.elim0 k
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ (-Real.log (Qhat k) - Real.log K) - (1 - (K : ℝ) * Qhat k) := by
      intro k _
      have hlog := Real.log_le_sub_one_of_pos (mul_pos hK_pos (hpos k))
      rw [Real.log_mul hK_pos.ne' (hpos k).ne'] at hlog
      linarith
    have hsum_zero :
        ∑ k ∈ (Finset.univ : Finset (Fin K)),
          ((-Real.log (Qhat k) - Real.log K) - (1 - (K : ℝ) * Qhat k)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hsum, mul_one]
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nn] at hsum_zero
    intro k
    have hk0 := hsum_zero k (Finset.mem_univ k)
    have hlog_eq : Real.log ((K : ℝ) * Qhat k) = (K : ℝ) * Qhat k - 1 := by
      rw [Real.log_mul hK_pos.ne' (hpos k).ne']
      linarith
    by_contra hne
    have hprod_ne : (K : ℝ) * Qhat k ≠ 1 := by
      intro h1
      apply hne
      calc
        Qhat k = (K : ℝ)⁻¹ * ((K : ℝ) * Qhat k) := by
          rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
        _ = (K : ℝ)⁻¹ := by rw [h1, mul_one]
    have hstrict := Real.log_lt_sub_one_of_pos (mul_pos hK_pos (hpos k)) hprod_ne
    linarith
  · intro hunif
    by_cases hK : K = 0
    · subst hK; simp
    simp only [hunif, Real.log_inv, neg_neg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

end ExpectedLossLowerBound

end Papers.arxiv_2402_03579
