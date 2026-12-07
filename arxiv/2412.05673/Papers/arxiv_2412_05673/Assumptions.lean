module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v3),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.Concentration.MDependent
public import PaperLib.Statistics.TimeSeries.Mixing
public import Papers.arxiv_2412_05673.Defs

/-!
# High-Dimensional Regularity Assumptions for SPH Generalized Bayesian Regression

This module defines the linear data-generating process, block-Toeplitz predictor covariance,
curvature expectation function, finite-sample stationarity and $\sigma$-algebra filtrations, and
high-dimensional regularity assumptions for `arXiv:2412.05673v3`:

* `stackPredictors`, `blockToeplitzCov`, `linearModelResponse`, `sphCurvatureExpectation`
* `finPastSigma`, `finFutureSigma`, `IsFiniteStationary`
* `AssumptionA1`–`AssumptionA5` and `ErrorUniformNonDegenerate` (Section 3.1, Ridge consistency)
* `AssumptionB1`–`AssumptionB4`, `embedTrueCoeffs`, and `prefixProcess` (Section 3.2,
  Spike-and-slab strong selection consistency)

## Main declarations

* `Papers.arxiv_2412_05673.blockToeplitzCov`, `Papers.arxiv_2412_05673.linearModelResponse`,
  `Papers.arxiv_2412_05673.sphCurvatureExpectation`,
  `Papers.arxiv_2412_05673.IsFiniteStationary`
* `Papers.arxiv_2412_05673.AssumptionA1`, `Papers.arxiv_2412_05673.AssumptionA2`,
  `Papers.arxiv_2412_05673.AssumptionA3`,
  `Papers.arxiv_2412_05673.ErrorUniformNonDegenerate`,
  `Papers.arxiv_2412_05673.AssumptionA4`, `Papers.arxiv_2412_05673.AssumptionA5`
* `Papers.arxiv_2412_05673.AssumptionB1`, `Papers.arxiv_2412_05673.AssumptionB2`,
  `Papers.arxiv_2412_05673.AssumptionB3`, `Papers.arxiv_2412_05673.AssumptionB4`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v3`):
  Eq. (11) and Assumptions A1–A5 and B1–B4 (lines 373–557).

## Formalization notes

See `README.md#formalization-notes` for formalization notes on triangular-array uniform
curvature non-degeneracy (`ErrorUniformNonDegenerate`, automatic for single stationary error
processes or under `AssumptionA5`) and the realistic sparsity cardinality threshold under
`AssumptionB1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

/-- Stacked predictor vector $(x_{1,n}^\top, \dots, x_{n,n}^\top)^\top \in \mathbb{R}^{np}$. -/
def stackPredictors {Ω : Type*} {n p : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    EuclideanSpace ℝ (Fin n × Fin p) :=
  WithLp.toLp 2 (fun ik : Fin n × Fin p ↦ X ik.1 ω ik.2)

theorem stackPredictors_def {Ω : Type*} {n p : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (ω : Ω) :
    stackPredictors X ω = WithLp.toLp 2 (fun ik : Fin n × Fin p ↦ X ik.1 ω ik.2) := by rfl

@[simp, grind =]
theorem stackPredictors_apply {Ω : Type*} {n p : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (ω : Ω) (ik : Fin n × Fin p) :
    stackPredictors X ω ik = X ik.1 ω ik.2 := by rfl

/-- Block-Toeplitz predictor covariance matrix $\Theta_n \in \mathbb{R}^{np \times np}$ whose
$(i, j)$-th $p \times p$ block is $\Gamma_n(i - j)$. -/
def blockToeplitzCov (n p : ℕ) (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
  Matrix.of fun ik jl ↦ Γ ((ik.1 : ℤ) - (jl.1 : ℤ)) ik.2 jl.2

theorem blockToeplitzCov_def (n p : ℕ) (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ) :
    blockToeplitzCov n p Γ = Matrix.of fun ik jl ↦ Γ ((ik.1 : ℤ) - (jl.1 : ℤ)) ik.2 jl.2 := by
  rfl

@[simp, grind =]
theorem blockToeplitzCov_apply (n p : ℕ) (Γ : ℤ → Matrix (Fin p) (Fin p) ℝ)
    (ik jl : Fin n × Fin p) :
    blockToeplitzCov n p Γ ik jl = Γ ((ik.1 : ℤ) - (jl.1 : ℤ)) ik.2 jl.2 := by rfl

/-- Linear regression response $Y_i = \langle x_i, \beta_0\rangle + \varepsilon_i$. -/
def linearModelResponse {Ω : Type*} {n p : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    (β₀ : EuclideanSpace ℝ (Fin p)) (ε : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  ⟪X i ω, β₀⟫ + ε i ω

theorem linearModelResponse_def {Ω : Type*} {n p : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (β₀ : EuclideanSpace ℝ (Fin p))
    (ε : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    linearModelResponse X β₀ ε i ω = ⟪X i ω, β₀⟫ + ε i ω := by rfl

@[simp, grind =]
theorem linearModelResponse_apply {Ω : Type*} {n p : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (β₀ : EuclideanSpace ℝ (Fin p))
    (ε : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    linearModelResponse X β₀ ε i ω = ⟪X i ω, β₀⟫ + ε i ω := by rfl

theorem linearModelResponse_sub_inner_add {Ω : Type*} {n p : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (β₀ u : EuclideanSpace ℝ (Fin p))
    (ε : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    linearModelResponse X β₀ ε i ω - ⟪X i ω, β₀ + u⟫ = ε i ω - ⟪X i ω, u⟫ := by
  simp [linearModelResponse, inner_add_right]

theorem sphEmpiricalLoss_linearModelResponse_add {Ω : Type*} {n p : ℕ} (α : ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (β₀ u : EuclideanSpace ℝ (Fin p))
    (ε : Fin n → Ω → ℝ) (ω : Ω) :
    sphEmpiricalLoss α (fun i ↦ X i ω) (fun i ↦ linearModelResponse X β₀ ε i ω) (β₀ + u) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, sphLoss α (ε i ω - ⟪X i ω, u⟫) := by
  simp only [sphEmpiricalLoss_def, linearModelResponse_sub_inner_add]

/-- Bounded Gaussian curvature expectation
$g_{\kappa_1}(x) = \mathbb{E}[(1 + x^2 + \kappa_1^{-1} Z^2)^{-3/2} Z^2]$ under
$Z \sim \mathcal{N}(0, 1)$. -/
def sphCurvatureExpectation (κ₁ x : ℝ) : ℝ :=
  ∫ z : ℝ,
    (1 + x ^ 2 + κ₁⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * z ^ 2 ∂ProbabilityTheory.gaussianReal 0 1

theorem sphCurvatureExpectation_def (κ₁ x : ℝ) :
    sphCurvatureExpectation κ₁ x =
      ∫ z : ℝ, (1 + x ^ 2 + κ₁⁻¹ * z ^ 2) ^ (-(3 / 2 : ℝ)) * z ^ 2
        ∂ProbabilityTheory.gaussianReal 0 1 := by rfl

@[simp, grind =]
theorem sphCurvatureExpectation_neg (κ₁ x : ℝ) :
    sphCurvatureExpectation κ₁ (-x) = sphCurvatureExpectation κ₁ x := by
  simp [sphCurvatureExpectation]

/-- Past $\sigma$-algebra generated by $\{W_s : s \le t\}$ for a finite process
`W : Fin n → Ω → ℝ`. -/
@[instance_reducible]
def finPastSigma {Ω : Type*} {n : ℕ} (W : Fin n → Ω → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ (s : Fin n) (_ : s.1 ≤ t), MeasurableSpace.comap (W s) inferInstance

theorem finPastSigma_def {Ω : Type*} {n : ℕ} (W : Fin n → Ω → ℝ) (t : ℕ) :
    finPastSigma W t =
      ⨆ (s : Fin n) (_ : s.1 ≤ t), MeasurableSpace.comap (W s) inferInstance := by rfl

/-- Future $\sigma$-algebra generated by $\{W_s : t \le s\}$ for a finite process
`W : Fin n → Ω → ℝ`. -/
@[instance_reducible]
def finFutureSigma {Ω : Type*} {n : ℕ} (W : Fin n → Ω → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ (s : Fin n) (_ : t ≤ s.1), MeasurableSpace.comap (W s) inferInstance

theorem finFutureSigma_def {Ω : Type*} {n : ℕ} (W : Fin n → Ω → ℝ) (t : ℕ) :
    finFutureSigma W t =
      ⨆ (s : Fin n) (_ : t ≤ s.1), MeasurableSpace.comap (W s) inferInstance := by rfl

/-- Strict finite-sample shift stationarity of $(W_0, \dots, W_{n-1})$ under `P₀`: every
contiguous block of length `k` has the same joint law as the initial prefix of length `k`.
Requires no moment assumptions, accommodating heavy-tailed error distributions. -/
def IsFiniteStationary {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) {n : ℕ}
    (W : Fin n → Ω → ℝ) : Prop :=
  (∀ i : Fin n, Measurable (W i)) ∧
    ∀ (k s : ℕ) (hs : s + k ≤ n),
      ProbabilityTheory.IdentDistrib
        (fun ω (r : Fin k) ↦ W ⟨s + r.1, by omega⟩ ω)
        (fun ω (r : Fin k) ↦ W ⟨r.1, by omega⟩ ω) P₀ P₀

theorem isFiniteStationary_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) {n : ℕ}
    (W : Fin n → Ω → ℝ) :
    IsFiniteStationary P₀ W ↔
      (∀ i : Fin n, Measurable (W i)) ∧
        ∀ (k s : ℕ) (hs : s + k ≤ n),
          ProbabilityTheory.IdentDistrib
            (fun ω (r : Fin k) ↦ W ⟨s + r.1, by omega⟩ ω)
            (fun ω (r : Fin k) ↦ W ⟨r.1, by omega⟩ ω) P₀ P₀ := by rfl

/-- Moderate-dimensional scaling condition: $p_n \log p_n = o(n)$, $p_n \to \infty$,
$\alpha_n \to \infty$, and $\alpha_n \sqrt{p_n / n} \to 0$ as $n \to \infty$. -/
def AssumptionA1 (p : ℕ → ℕ) (α : ℕ → ℝ) : Prop :=
  ((fun n : ℕ ↦ (p n : ℝ) * Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    Tendsto p atTop atTop ∧
    Tendsto α atTop atTop ∧
    Tendsto (fun n : ℕ ↦ α n * Real.sqrt ((p n : ℝ) / (n : ℝ))) atTop (𝓝 0)

theorem assumptionA1_def (p : ℕ → ℕ) (α : ℕ → ℝ) :
    AssumptionA1 p α ↔
      ((fun n : ℕ ↦ (p n : ℝ) * Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
        Tendsto p atTop atTop ∧
        Tendsto α atTop atTop ∧
        Tendsto (fun n : ℕ ↦ α n * Real.sqrt ((p n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by rfl

/-- Predictor regularity condition: for every $n \ge 1$, $\{x_{i,n}\}_{i=1}^n$ is independent
of $\{\varepsilon_{i,n}\}_{i=1}^n$, forms a centered covariance-stationary Gaussian sequence
with lag covariances $\Gamma_n(h)$, satisfies
$\kappa_1 \|u\|^2 < \langle u, \Gamma_n(0) u\rangle < \kappa_1^{-1} \|u\|^2$ for nonzero $u$,
and obeys $\sum_{h=0}^{n-1} \|\Gamma_n(h)\|_2 \le \kappa_2$. -/
def AssumptionA2 {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) {p : ℕ → ℕ}
    (X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n)))
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
    (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ) (κ₁ κ₂ : ℝ) : Prop :=
  0 < κ₁ ∧ 0 ≤ κ₂ ∧
    (∀ n : ℕ, ∀ i : Fin n, Measurable (X n i)) ∧
    (∀ n : ℕ, ∀ i : Fin n, Measurable (ε n i)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ProbabilityTheory.IndepFun (fun ω i ↦ X n i ω) (fun ω i ↦ ε n i ω) P₀) ∧
    (∀ n : ℕ, 1 ≤ n → (blockToeplitzCov n (p n) (Γ n)).PosSemidef) ∧
    (∀ n : ℕ, 1 ≤ n →
      ProbabilityTheory.HasLaw (stackPredictors (X n))
        (ProbabilityTheory.multivariateGaussian 0 (blockToeplitzCov n (p n) (Γ n))) P₀) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ u : EuclideanSpace ℝ (Fin (p n)), u ≠ 0 →
      κ₁ * ‖u‖ ^ 2 < ⟪u, (Γ n 0).toEuclideanLin u⟫ ∧
        ⟪u, (Γ n 0).toEuclideanLin u⟫ < κ₁⁻¹ * ‖u‖ ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n → ∑ h ∈ Finset.range n, ‖Γ n (h : ℤ)‖ ≤ κ₂)

theorem assumptionA2_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) {p : ℕ → ℕ}
    (X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n)))
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
    (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ) (κ₁ κ₂ : ℝ) :
    AssumptionA2 P₀ X ε Γ κ₁ κ₂ ↔
      0 < κ₁ ∧ 0 ≤ κ₂ ∧
        (∀ n : ℕ, ∀ i : Fin n, Measurable (X n i)) ∧
        (∀ n : ℕ, ∀ i : Fin n, Measurable (ε n i)) ∧
        (∀ n : ℕ, 1 ≤ n →
          ProbabilityTheory.IndepFun (fun ω i ↦ X n i ω) (fun ω i ↦ ε n i ω) P₀) ∧
        (∀ n : ℕ, 1 ≤ n → (blockToeplitzCov n (p n) (Γ n)).PosSemidef) ∧
        (∀ n : ℕ, 1 ≤ n →
          ProbabilityTheory.HasLaw (stackPredictors (X n))
            (ProbabilityTheory.multivariateGaussian 0 (blockToeplitzCov n (p n) (Γ n))) P₀) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ u : EuclideanSpace ℝ (Fin (p n)), u ≠ 0 →
          κ₁ * ‖u‖ ^ 2 < ⟪u, (Γ n 0).toEuclideanLin u⟫ ∧
            ⟪u, (Γ n 0).toEuclideanLin u⟫ < κ₁⁻¹ * ‖u‖ ^ 2) ∧
        (∀ n : ℕ, 1 ≤ n → ∑ h ∈ Finset.range n, ‖Γ n (h : ℤ)‖ ≤ κ₂) := by rfl

/-- Error weak-dependence condition: for every $n \ge 1$, $\{\varepsilon_{i,n}\}_{i=1}^n$ is
stationary and its bounded transforms $g_{\kappa_1}(\varepsilon_{i,n})$ have uniformly bounded
variance plus twice absolute lag-covariance sum $\le K_\varepsilon$. -/
def AssumptionA3 {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ) (κ₁ K_ε : ℝ) : Prop :=
  0 ≤ K_ε ∧
    (∀ n : ℕ, 1 ≤ n → IsFiniteStationary P₀ (ε n)) ∧
    ∀ (n : ℕ) (hn : 1 ≤ n),
      Var[fun ω ↦ sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω); P₀] +
        2 * ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
          |cov[fun ω ↦ sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω),
            fun ω ↦ sphCurvatureExpectation κ₁ (ε n i ω); P₀]| ≤ K_ε

theorem assumptionA3_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ) (κ₁ K_ε : ℝ) :
    AssumptionA3 P₀ ε κ₁ K_ε ↔
      0 ≤ K_ε ∧
        (∀ n : ℕ, 1 ≤ n → IsFiniteStationary P₀ (ε n)) ∧
        ∀ (n : ℕ) (hn : 1 ≤ n),
          Var[fun ω ↦ sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω); P₀] +
            2 * ∑ i ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
              |cov[fun ω ↦ sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω),
                fun ω ↦ sphCurvatureExpectation κ₁ (ε n i ω); P₀]| ≤ K_ε := by rfl

/-- Uniform curvature non-degeneracy $\inf_{n \ge 1} \mathbb{E}_0[g(\varepsilon_{1,n})] > 0$
for triangular error arrays. -/
def ErrorUniformNonDegenerate {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ) (κ₁ : ℝ) : Prop :=
  ∃ M₁ > 0, ∀ (n : ℕ) (hn : 1 ≤ n),
    M₁ ≤ ∫ ω, sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω) ∂P₀

theorem errorUniformNonDegenerate_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ) (κ₁ : ℝ) :
    ErrorUniformNonDegenerate P₀ ε κ₁ ↔
      ∃ M₁ > 0, ∀ (n : ℕ) (hn : 1 ≤ n),
        M₁ ≤ ∫ ω, sphCurvatureExpectation κ₁ (ε n ⟨0, hn⟩ ω) ∂P₀ := by rfl

/-- Ridge precision growth condition: $\tau_n^2 > 0$ and
$\tau_n^2 \|\beta_{0,n}\| \le C_4 \alpha_n \sqrt{n p_n}$ for all $n \ge 1$. -/
def AssumptionA4 {p : ℕ → ℕ} (α τ_sq : ℕ → ℝ)
    (β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))) : Prop :=
  (∀ n : ℕ, 1 ≤ n → 0 < τ_sq n) ∧
    ∃ C₄ > 0, ∀ n : ℕ, 1 ≤ n →
      τ_sq n * ‖β₀ n‖ ≤ C₄ * α n * Real.sqrt ((n : ℝ) * (p n : ℝ))

theorem assumptionA4_def {p : ℕ → ℕ} (α τ_sq : ℕ → ℝ)
    (β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n))) :
    AssumptionA4 α τ_sq β₀ ↔
      (∀ n : ℕ, 1 ≤ n → 0 < τ_sq n) ∧
        ∃ C₄ > 0, ∀ n : ℕ, 1 ≤ n →
          τ_sq n * ‖β₀ n‖ ≤ C₄ * α n * Real.sqrt ((n : ℝ) * (p n : ℝ)) := by rfl

/-- Strengthened ridge posterior concentration condition combining
$\tau_n^2 \le C_5 \min(\alpha_n \sqrt{n p_n} / \|\beta_{0,n}\|, n^2 / p_n)$, uniform
first-moment boundedness $\sup_{n \ge 1} \mathbb{E}_0|\varepsilon_{1,n}| \le M_\varepsilon$,
and uniform lower eigenvalue bound $\lambda_{\min}(\Theta_n) \ge \kappa_3 > 0$. -/
def AssumptionA5 {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) {p : ℕ → ℕ}
    (α τ_sq : ℕ → ℝ) (β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
    (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ) (κ₃ : ℝ) : Prop :=
  (∃ C₅ > 0, ∀ n : ℕ, 1 ≤ n →
      τ_sq n * ‖β₀ n‖ ≤ C₅ * α n * Real.sqrt ((n : ℝ) * (p n : ℝ)) ∧
        τ_sq n ≤ C₅ * (n : ℝ) ^ 2 / (p n : ℝ)) ∧
    ((∀ (n : ℕ) (hn : 1 ≤ n), Integrable (ε n ⟨0, hn⟩) P₀) ∧
      ∃ M_ε ≥ 0, ∀ (n : ℕ) (hn : 1 ≤ n), ∫ ω, |ε n ⟨0, hn⟩ ω| ∂P₀ ≤ M_ε) ∧
    (0 < κ₃ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : EuclideanSpace ℝ (Fin n × Fin (p n)),
      κ₃ * ‖u‖ ^ 2 ≤ ⟪u, (blockToeplitzCov n (p n) (Γ n)).toEuclideanLin u⟫)

theorem assumptionA5_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) {p : ℕ → ℕ}
    (α τ_sq : ℕ → ℝ) (β₀ : ∀ n : ℕ, EuclideanSpace ℝ (Fin (p n)))
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
    (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ) (κ₃ : ℝ) :
    AssumptionA5 P₀ α τ_sq β₀ ε Γ κ₃ ↔
      (∃ C₅ > 0, ∀ n : ℕ, 1 ≤ n →
          τ_sq n * ‖β₀ n‖ ≤ C₅ * α n * Real.sqrt ((n : ℝ) * (p n : ℝ)) ∧
            τ_sq n ≤ C₅ * (n : ℝ) ^ 2 / (p n : ℝ)) ∧
        ((∀ (n : ℕ) (hn : 1 ≤ n), Integrable (ε n ⟨0, hn⟩) P₀) ∧
          ∃ M_ε ≥ 0, ∀ (n : ℕ) (hn : 1 ≤ n), ∫ ω, |ε n ⟨0, hn⟩ ω| ∂P₀ ≤ M_ε) ∧
        (0 < κ₃ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : EuclideanSpace ℝ (Fin n × Fin (p n)),
          κ₃ * ‖u‖ ^ 2 ≤ ⟪u, (blockToeplitzCov n (p n) (Γ n)).toEuclideanLin u⟫) := by rfl

/-- High-dimensional sparse scaling condition: $\delta > 0$, $p_n \to \infty$,
$\alpha_n \to \infty$, and $\alpha_n^{2 + \delta} \log p_n = o(n)$. -/
def AssumptionB1 (p : ℕ → ℕ) (α : ℕ → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧
    Tendsto p atTop atTop ∧
    Tendsto α atTop atTop ∧
    ((fun n : ℕ ↦ (α n) ^ (2 + δ) * Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)))

theorem assumptionB1_def (p : ℕ → ℕ) (α : ℕ → ℝ) (δ : ℝ) :
    AssumptionB1 p α δ ↔
      0 < δ ∧
        Tendsto p atTop atTop ∧
        Tendsto α atTop atTop ∧
        ((fun n : ℕ ↦ (α n) ^ (2 + δ) * Real.log (p n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ))) := by
  rfl

/-- High-dimensional predictor Gaussianity, error independence, and spectral regularity
condition. -/
def AssumptionB2 {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) {p : ℕ → ℕ}
    (X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n)))
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
    (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ) (κ₁ κ₂ : ℝ) : Prop :=
  AssumptionA2 P₀ X ε Γ κ₁ κ₂

@[simp]
theorem assumptionB2_iff_assumptionA2 {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    {p : ℕ → ℕ} (X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n)))
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
    (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ) (κ₁ κ₂ : ℝ) :
    AssumptionB2 P₀ X ε Γ κ₁ κ₂ ↔ AssumptionA2 P₀ X ε Γ κ₁ κ₂ := by rfl

/-- Error mixing condition for high-dimensional variable selection: for every $n \ge 1$,
$\{\varepsilon_{i,n}\}_{i=1}^n$ is stationary and is either $m$-dependent or $\alpha$-mixing
with summable mixing coefficients $\sum_{k=1}^\infty \alpha_\varepsilon(k) < \infty$. -/
def AssumptionB3 {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → IsFiniteStationary P₀ (ε n)) ∧
    ((∃ m : ℕ, ∀ n : ℕ, 1 ≤ n → ProbabilityTheory.IsMDependent P₀ m (ε n)) ∨
      ∃ α_mix : ℕ → ℝ,
        (∀ k : ℕ, 0 ≤ α_mix k) ∧
          Summable (fun k : ℕ ↦ α_mix (k + 1)) ∧
          ∀ (n t k : ℕ), 1 ≤ n → 1 ≤ k → t + k < n →
            ProbabilityTheory.alphaMixing
                (finPastSigma (ε n) t) (finFutureSigma (ε n) (t + k)) P₀ ≤
              α_mix k)

theorem assumptionB3_def {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (ε : ∀ n : ℕ, Fin n → Ω → ℝ) :
    AssumptionB3 P₀ ε ↔
      (∀ n : ℕ, 1 ≤ n → IsFiniteStationary P₀ (ε n)) ∧
        ((∃ m : ℕ, ∀ n : ℕ, 1 ≤ n → ProbabilityTheory.IsMDependent P₀ m (ε n)) ∨
          ∃ α_mix : ℕ → ℝ,
            (∀ k : ℕ, 0 ≤ α_mix k) ∧
              Summable (fun k : ℕ ↦ α_mix (k + 1)) ∧
              ∀ (n t k : ℕ), 1 ≤ n → 1 ≤ k → t + k < n →
                ProbabilityTheory.alphaMixing (finPastSigma (ε n) t)
                    (finFutureSigma (ε n) (t + k)) P₀ ≤
                  α_mix k) := by rfl

/-- Spike-and-slab prior hyperparameter scaling: $q_n = p_n^{-\alpha_n^{2 + \delta}}$ and fixed
slab precision parameter $\tau^2 > 0$ (parameterized by $\tau > 0$). -/
def AssumptionB4 (p : ℕ → ℕ) (α : ℕ → ℝ) (δ : ℝ) (q : ℕ → ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ ∀ n : ℕ, 1 ≤ n → q n = (p n : ℝ) ^ (-(α n) ^ (2 + δ))

theorem assumptionB4_def (p : ℕ → ℕ) (α : ℕ → ℝ) (δ : ℝ) (q : ℕ → ℝ) (τ : ℝ) :
    AssumptionB4 p α δ q τ ↔
      0 < τ ∧ ∀ n : ℕ, 1 ≤ n → q n = (p n : ℝ) ^ (-(α n) ^ (2 + δ)) := by rfl

/-- Embedding of an infinite regression coefficient profile $\beta_0 : \mathbb{N} \to
\mathbb{R}$ into $\mathbb{R}^p$. -/
def embedTrueCoeffs (β₀_seq : ℕ → ℝ) (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j : Fin p ↦ β₀_seq j.1)

theorem embedTrueCoeffs_def (β₀_seq : ℕ → ℝ) (p : ℕ) :
    embedTrueCoeffs β₀_seq p = WithLp.toLp 2 (fun j : Fin p ↦ β₀_seq j.1) := by rfl

@[simp, grind =]
theorem embedTrueCoeffs_apply (β₀_seq : ℕ → ℝ) (p : ℕ) (j : Fin p) :
    embedTrueCoeffs β₀_seq p j = β₀_seq j.1 := by rfl

/-- Restriction of an infinite sequence process $W : \mathbb{N} \to \Omega \to \alpha$ to its
first $n$ coordinates `Fin n → Ω → α`. -/
def prefixProcess {Ω α : Type*} (W : ℕ → Ω → α) (n : ℕ) (i : Fin n) (ω : Ω) : α :=
  W i.1 ω

theorem prefixProcess_def {Ω α : Type*} (W : ℕ → Ω → α) (n : ℕ) (i : Fin n) (ω : Ω) :
    prefixProcess W n i ω = W i.1 ω := by rfl

@[simp, grind =]
theorem prefixProcess_apply {Ω α : Type*} (W : ℕ → Ω → α) (n : ℕ) (i : Fin n) (ω : Ω) :
    prefixProcess W n i ω = W i.1 ω := by rfl

end Papers.arxiv_2412_05673
