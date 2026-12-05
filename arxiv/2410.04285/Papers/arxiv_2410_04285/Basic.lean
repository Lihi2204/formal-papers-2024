module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Omar Shaikh Omar, Peter
   Richtárik, "MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random
   Worker Compute Times", arXiv:2410.04285, https://arxiv.org/abs/2410.04285. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Problem Setup, Classical `(A, B, C)` SGD, and Tridiagonal Quadratic Benchmark

Shared definitions, standing assumptions, classical `(A, B, C)` SGD specialization, and the
tridiagonal convex quadratic test problem for the formalization of `arXiv:2410.04285v2` (*MindFlayer
SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random Worker Compute Times*).

## Main declarations

* `Papers.arxiv_2410_04285.expectedObjective`,
  `Papers.arxiv_2410_04285.heterogObjective`: homogeneous expectation objective and uniform
  finite-sum heterogeneous objective.
* `Papers.arxiv_2410_04285.workerComputeTimeReal`,
  `Papers.arxiv_2410_04285.workerComputeTimeENNReal`: deterministic-plus-random compute-time
  models `τ + η`.
* `Papers.arxiv_2410_04285.initialGap`,
  `Papers.arxiv_2410_04285.IsUnbiasedVarianceBounded`,
  `Papers.arxiv_2410_04285.isUnbiasedVarianceBounded_to_isStochasticGradABC`: standing lower-bound
  and bounded-variance stochastic gradient assumptions and conversion to
  `Optimization.IsStochasticGradABC`.
* `Papers.arxiv_2410_04285.classical_sgd_convergence_of_iIndepFun`,
  `Papers.arxiv_2410_04285.classical_sgd_convergence_infinitePi`,
  `Papers.arxiv_2410_04285.classical_sgd_bc_avg_convergence_of_iIndepFun`,
  `Papers.arxiv_2410_04285.classical_sgd_bc_avg_convergence_infinitePi`: Khaled–Richtárik
  `(A, B, C)` and `A = 0` average-iterate SGD convergence rates.
* `Papers.arxiv_2410_04285.quadMatrix`, `Papers.arxiv_2410_04285.quadLinVec`,
  `Papers.arxiv_2410_04285.quadObj`, `Papers.arxiv_2410_04285.quadGrad`,
  `Papers.arxiv_2410_04285.quadMinimizer`, `Papers.arxiv_2410_04285.quadNoiseMeasure`,
  `Papers.arxiv_2410_04285.quadStochGrad`: Appendix A tridiagonal quadratic problem with proven
  `1`-Lipschitz gradient, global minimizer, positive initial gap, and Gaussian variance bound.

## Source correspondence

From `paper.tex`:

* `\label{eq_main_task}`: `Papers.arxiv_2410_04285.expectedObjective`.
* `\label{eq:times}`: `Papers.arxiv_2410_04285.workerComputeTimeReal`,
  `Papers.arxiv_2410_04285.workerComputeTimeENNReal`.
* `\label{ass:lipschitz_constant}`: reused directly from `TauCeti.HasLipschitzGrad`.
* `\label{ass:lower_bound}`: `Papers.arxiv_2410_04285.initialGap`.
* `\label{ass:stochastic_variance_bounded}`: `Papers.arxiv_2410_04285.IsUnbiasedVarianceBounded`.
* `\label{eq:main_task_heterog}`: `Papers.arxiv_2410_04285.heterogObjective`.
* `\label{ass:ABC}`: reused directly from `Optimization.IsStochasticGradABC`.
* `\label{theorem_sgd}`: `Papers.arxiv_2410_04285.classical_sgd_convergence_of_iIndepFun`,
  `Papers.arxiv_2410_04285.classical_sgd_convergence_infinitePi`.
* `\label{eq:quad-problem}`: `Papers.arxiv_2410_04285.quadObj`,
  `Papers.arxiv_2410_04285.quadObj_hasLipschitzGrad`,
  `Papers.arxiv_2410_04285.quadStochGrad_isUnbiasedVarianceBounded`.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2410_04285

/-! ### Objectives, compute-time models, and standing assumptions -/

section ProblemSetup

/-- Homogeneous expectation objective `f(x) = E_{ξ ∼ μ}[fSample(x, ξ)]`. -/
noncomputable def expectedObjective {E Ωs : Type*} {m : MeasurableSpace Ωs}
    (fSample : E → Ωs → ℝ) (μ : Measure Ωs) (x : E) : ℝ :=
  ∫ ξ, fSample x ξ ∂μ

/-- Definitional expansion of `expectedObjective`. -/
theorem expectedObjective_def {E Ωs : Type*} {m : MeasurableSpace Ωs}
    (fSample : E → Ωs → ℝ) (μ : Measure Ωs) (x : E) :
    expectedObjective fSample μ x = ∫ ξ, fSample x ξ ∂μ := by rfl

/-- Evaluation formula for `expectedObjective`. -/
@[simp]
theorem expectedObjective_apply {E Ωs : Type*} {m : MeasurableSpace Ωs}
    (fSample : E → Ωs → ℝ) (μ : Measure Ωs) (x : E) :
    expectedObjective fSample μ x = ∫ ξ, fSample x ξ ∂μ := by rfl

/-- Heterogeneous uniform finite-sum objective `f(x) = n⁻¹ ∑ i, fNode i x`. -/
noncomputable def heterogObjective {E : Type*} {n : ℕ}
    (fNode : Fin n → E → ℝ) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, fNode i x

/-- Definitional expansion of `heterogObjective`. -/
theorem heterogObjective_def {E : Type*} {n : ℕ} (fNode : Fin n → E → ℝ) (x : E) :
    heterogObjective fNode x = (n : ℝ)⁻¹ * ∑ i : Fin n, fNode i x := by rfl

/-- Evaluation formula for `heterogObjective`. -/
@[simp]
theorem heterogObjective_apply {E : Type*} {n : ℕ} (fNode : Fin n → E → ℝ) (x : E) :
    heterogObjective fNode x = (n : ℝ)⁻¹ * ∑ i : Fin n, fNode i x := by rfl

/-- Expressing `heterogObjective` via per-worker sample expectations `f_i(x) = E[fSample i x ξ]`. -/
theorem heterogObjective_eq_avg_expected {E Ωs : Type*} {m : MeasurableSpace Ωs} {n : ℕ}
    (fSample : Fin n → E → Ωs → ℝ) (μ : Fin n → Measure Ωs) (x : E) :
    heterogObjective (fun i y ↦ expectedObjective (fSample i) (μ i) y) x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ξ, fSample i x ξ ∂(μ i) := by rfl

/-- Finite-sum average of `L`-smooth client objectives is `L`-smooth (`L ≥ 0`). -/
theorem heterogObjective_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} {L : ℝ} {fNode : Fin n → E → ℝ}
    (hL : 0 ≤ L)
    (hcomp : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (fNode i) (gradient (fNode i))) :
    TauCeti.HasLipschitzGrad L (heterogObjective fNode) (gradient (heterogObjective fNode)) :=
  PaperLib.Optimization.hasLipschitzGrad_avg hL hcomp

/-- Real worker stochastic gradient compute time `τ + η` (`τ > 0` deterministic base time plus
nonnegative delay `η`). -/
def workerComputeTimeReal (τ η : ℝ) : ℝ := τ + η

/-- Definitional expansion of `workerComputeTimeReal`. -/
theorem workerComputeTimeReal_def (τ η : ℝ) : workerComputeTimeReal τ η = τ + η := by rfl

/-- Evaluation formula for `workerComputeTimeReal`. -/
@[simp]
theorem workerComputeTimeReal_apply (τ η : ℝ) : workerComputeTimeReal τ η = τ + η := by rfl

/-- Extended-nonnegative worker compute time `ENNReal.ofReal τ + η` allowing `η = ∞`. -/
def workerComputeTimeENNReal (τ : ℝ) (η : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal τ + η

/-- Definitional expansion of `workerComputeTimeENNReal`. -/
theorem workerComputeTimeENNReal_def (τ : ℝ) (η : ℝ≥0∞) :
    workerComputeTimeENNReal τ η = ENNReal.ofReal τ + η := by rfl

/-- Evaluation formula for `workerComputeTimeENNReal`. -/
@[simp]
theorem workerComputeTimeENNReal_apply (τ : ℝ) (η : ℝ≥0∞) :
    workerComputeTimeENNReal τ η = ENNReal.ofReal τ + η := by rfl

/-- Compatibility between `workerComputeTimeReal` and `workerComputeTimeENNReal` on nonnegative
finite inputs. -/
theorem workerComputeTimeENNReal_ofReal {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η) :
    workerComputeTimeENNReal τ (ENNReal.ofReal η) = ENNReal.ofReal (workerComputeTimeReal τ η) := by
  simp [workerComputeTimeReal, workerComputeTimeENNReal, ENNReal.ofReal_add hτ hη]

/-- Initial suboptimality gap `Δ := f x₀ - fInf`. -/
def initialGap {E : Type*} (f : E → ℝ) (fInf : ℝ) (x₀ : E) : ℝ := f x₀ - fInf

/-- Definitional expansion of `initialGap`. -/
theorem initialGap_def {E : Type*} (f : E → ℝ) (fInf : ℝ) (x₀ : E) :
    initialGap f fInf x₀ = f x₀ - fInf := by rfl

/-- Evaluation formula for `initialGap`. -/
@[simp]
theorem initialGap_apply {E : Type*} (f : E → ℝ) (fInf : ℝ) (x₀ : E) :
    initialGap f fInf x₀ = f x₀ - fInf := by rfl

/-- Nonnegativity of `initialGap` when `fInf` globally lower-bounds `f`. -/
theorem initialGap_nonneg {E : Type*} {f : E → ℝ} {fInf : ℝ} (hlow : ∀ x : E, fInf ≤ f x)
    (x₀ : E) : 0 ≤ initialGap f fInf x₀ :=
  sub_nonneg.2 (hlow x₀)

/-- Standing unbiasedness and `σ²`-bounded variance assumption for stochastic gradient `g(x, ξ)`
under sample probability measure `μ`. -/
def IsUnbiasedVarianceBounded {E Ωs : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : MeasurableSpace Ωs} (gradf : E → E) (g : E → Ωs → E) (μ : Measure Ωs)
    (σSq : ℝ) : Prop :=
  0 ≤ σSq ∧
    (∀ x : E, MemLp (g x) 2 μ) ∧
    (∀ x : E, ∫ ξ, g x ξ ∂μ = gradf x) ∧
    (∀ x : E, ∫ ξ, ‖g x ξ - gradf x‖ ^ 2 ∂μ ≤ σSq)

/-- Definitional expansion of `IsUnbiasedVarianceBounded`. -/
theorem isUnbiasedVarianceBounded_def {E Ωs : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : MeasurableSpace Ωs}
    (gradf : E → E) (g : E → Ωs → E) (μ : Measure Ωs) (σSq : ℝ) :
    IsUnbiasedVarianceBounded gradf g μ σSq =
      (0 ≤ σSq ∧
        (∀ x : E, MemLp (g x) 2 μ) ∧
        (∀ x : E, ∫ ξ, g x ξ ∂μ = gradf x) ∧
        (∀ x : E, ∫ ξ, ‖g x ξ - gradf x‖ ^ 2 ∂μ ≤ σSq)) := by rfl

/-- Equational characterization of `IsUnbiasedVarianceBounded`. -/
@[simp, grind =]
theorem isUnbiasedVarianceBounded_iff {E Ωs : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : MeasurableSpace Ωs}
    {gradf : E → E} {g : E → Ωs → E} {μ : Measure Ωs} {σSq : ℝ} :
    IsUnbiasedVarianceBounded gradf g μ σSq ↔
      0 ≤ σSq ∧
        (∀ x : E, MemLp (g x) 2 μ) ∧
        (∀ x : E, ∫ ξ, g x ξ ∂μ = gradf x) ∧
        (∀ x : E, ∫ ξ, ‖g x ξ - gradf x‖ ^ 2 ∂μ ≤ σSq) := by rfl

namespace IsUnbiasedVarianceBounded

variable {E Ωs : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : MeasurableSpace Ωs} {gradf : E → E} {g : E → Ωs → E} {μ : Measure Ωs} {σSq : ℝ}

/-- Variance bound `σSq` is nonnegative. -/
theorem nonneg (h : IsUnbiasedVarianceBounded gradf g μ σSq) : 0 ≤ σSq := h.1

/-- Square-integrability of `g x` under `μ`. -/
theorem memLp (h : IsUnbiasedVarianceBounded gradf g μ σSq) (x : E) : MemLp (g x) 2 μ :=
  h.2.1 x

/-- Unbiasedness `E[g(x, ξ)] = gradf x`. -/
theorem integral_eq (h : IsUnbiasedVarianceBounded gradf g μ σSq) (x : E) :
    ∫ ξ, g x ξ ∂μ = gradf x := h.2.2.1 x

/-- Variance upper bound `E[‖g(x, ξ) - gradf x‖²] ≤ σSq`. -/
theorem variance_le (h : IsUnbiasedVarianceBounded gradf g μ σSq) (x : E) :
    ∫ ξ, ‖g x ξ - gradf x‖ ^ 2 ∂μ ≤ σSq := h.2.2.2 x

/-- Monotonicity of `IsUnbiasedVarianceBounded` in larger `σSq' ≥ σSq`. -/
theorem mono (h : IsUnbiasedVarianceBounded gradf g μ σSq) {σSq' : ℝ} (hle : σSq ≤ σSq') :
    IsUnbiasedVarianceBounded gradf g μ σSq' :=
  ⟨h.nonneg.trans hle, h.memLp, h.integral_eq, fun x ↦ (h.variance_le x).trans hle⟩

end IsUnbiasedVarianceBounded

/-- Any unbiased `σ²`-variance-bounded stochastic gradient satisfies the `(0, 1, σ²)` condition
`Optimization.IsStochasticGradABC` for any lower bound `fInf`. -/
theorem isUnbiasedVarianceBounded_to_isStochasticGradABC {E Ωs : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : MeasurableSpace Ωs}
    {f : E → ℝ} {gradf : E → E} {g : E → Ωs → E} {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {σSq : ℝ} (h : IsUnbiasedVarianceBounded gradf g μ σSq) (fInf : ℝ) :
    Optimization.IsStochasticGradABC f gradf fInf 0 1 σSq g μ := by
  rw [Optimization.isStochasticGradABC_iff]
  refine ⟨le_rfl, zero_le_one, h.nonneg, h.memLp, h.integral_eq, fun x ↦ ?_⟩
  rw [Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance (h.memLp x),
    h.integral_eq x]
  have hvar := h.variance_le x
  linarith

end ProblemSetup

/-! ### Classical `(A, B, C)` SGD convergence rates -/

section ClassicalSGD

variable {E Ω Ωs : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {mΩs : MeasurableSpace Ωs}

/-- Classical nonconvex SGD convergence rate under `Optimization.IsStochasticGradABC` for an
arbitrary i.i.d. sample sequence `ξ`. -/
theorem classical_sgd_convergence_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fInf A B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hABC : Optimization.IsStochasticGradABC f gradf fInf A B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε)
    (x₀ : E) {ξ : ℕ → Ω → Ωs}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_map : ∀ k, P.map (ξ k) = μ)
    (hξ_indep : iIndepFun ξ P) {K : ℕ}
    (hK : (12 * initialGap f fInf x₀ * L / ε) *
      max B (max (12 * initialGap f fInf x₀ * A / ε) (2 * C / ε)) ≤ K) :
    ∃ k ≤ K,
      ∫ ω, ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀) G
        (Optimization.sgdStepSize L A B C ε K) ξ k ω)‖ ^ 2 ∂P ≤ ε :=
  Optimization.sgd_abc_convergence_of_iIndepFun hf hlow hABC hG_sm hL hB hε x₀
    hξ_meas hξ_map hξ_indep hK

/-- Canonical infinite-product version of `classical_sgd_convergence_of_iIndepFun`. -/
theorem classical_sgd_convergence_infinitePi {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fInf A B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hABC : Optimization.IsStochasticGradABC f gradf fInf A B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε)
    (x₀ : E) {K : ℕ}
    (hK : (12 * initialGap f fInf x₀ * L / ε) *
      max B (max (12 * initialGap f fInf x₀ * A / ε) (2 * C / ε)) ≤ K) :
    ∃ k ≤ K,
      ∫ ω : ℕ → Ωs,
        ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀) G
          (Optimization.sgdStepSize L A B C ε K) (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi (fun _ ↦ μ)) ≤ ε :=
  Optimization.sgd_abc_convergence_infinitePi hf hlow hABC hG_sm hL hB hε x₀ hK

/-- Average-iterate nonconvex SGD convergence rate for `A = 0` with an i.i.d. sample sequence
`ξ`. -/
theorem classical_sgd_bc_avg_convergence_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fInf B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hABC : Optimization.IsStochasticGradABC f gradf fInf 0 B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε)
    (x₀ : E) {ξ : ℕ → Ω → Ωs}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_map : ∀ k, P.map (ξ k) = μ)
    (hξ_indep : iIndepFun ξ P) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : (4 * initialGap f fInf x₀ * L / ε) * max B (2 * C / ε) ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ∫ ω, ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀) G
        (Optimization.sgdStepSize L 0 B C ε K) ξ k ω)‖ ^ 2 ∂P ≤ ε :=
  Optimization.sgd_bc_avg_convergence_of_iIndepFun hf hlow hABC hG_sm hL hB hε x₀
    hξ_meas hξ_map hξ_indep hK1 hK

/-- Canonical infinite-product version of `classical_sgd_bc_avg_convergence_of_iIndepFun`. -/
theorem classical_sgd_bc_avg_convergence_infinitePi {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fInf B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hABC : Optimization.IsStochasticGradABC f gradf fInf 0 B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε)
    (x₀ : E) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : (4 * initialGap f fInf x₀ * L / ε) * max B (2 * C / ε) ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ∫ ω : ℕ → Ωs,
        ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀) G
          (Optimization.sgdStepSize L 0 B C ε K) (fun m ω ↦ ω m) k ω)‖ ^ 2
          ∂(Measure.infinitePi (fun _ ↦ μ)) ≤ ε :=
  Optimization.sgd_bc_avg_convergence_infinitePi hf hlow hABC hG_sm hL hB hε x₀ hK1 hK

/-- Ceiling-horizon Khaled–Richtárik Corollary 1 on `Measure.infinitePi`: setting
`K = Nat.ceil Bound` for the continuous iteration complexity `Bound` yields an iterate `k ≤ K`
satisfying both `(k : ℝ) ≤ Bound` (zero ceiling inflation on the stopping index `k`) and
`E[‖gradf (x_k)‖²] ≤ ε`. -/
theorem classical_sgd_convergence_ceil_infinitePi {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fInf A B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fInf ≤ f x)
    (hABC : Optimization.IsStochasticGradABC f gradf fInf A B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε) (x₀ : E) :
    let Δ := initialGap f fInf x₀
    let Bound := (12 * Δ * L / ε) * max B (max (12 * Δ * A / ε) (2 * C / ε))
    let K := Nat.ceil Bound
    ∃ k ≤ K,
      (k : ℝ) ≤ Bound ∧
        ∫ ω : ℕ → Ωs,
          ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀) G
            (Optimization.sgdStepSize L A B C ε K) (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi (fun _ ↦ μ)) ≤ ε := by
  intro Δ Bound K
  have hΔ : 0 ≤ Δ := initialGap_nonneg hlow x₀
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · have hB0 : Bound = 0 := by
      dsimp [Bound]
      rw [← hΔ0]
      ring
    refine ⟨0, Nat.zero_le K, by simp [hB0], ?_⟩
    have hgrad0 : ‖gradf x₀‖ ^ 2 ≤ 2 * L * Δ := by
      simpa [Δ, initialGap_apply] using
        PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hf hlow x₀
    have hsq0 : ‖gradf x₀‖ ^ 2 = 0 :=
      le_antisymm (by rw [← hΔ0, mul_zero] at hgrad0; exact hgrad0) (sq_nonneg _)
    simp only [Optimization.sgdIterates_zero, hsq0, integral_zero]
    exact hε.le
  · have hBound_pos : 0 < Bound := by
      have hmax_pos : 0 < max B (max (12 * Δ * A / ε) (2 * C / ε)) :=
        lt_of_lt_of_le hB (le_max_left _ _)
      dsimp [Bound]
      positivity
    have hK1 : 1 ≤ K := Nat.ceil_pos.2 hBound_pos
    have hK : Bound ≤ K := Nat.le_ceil Bound
    have hKpos : (0 : ℝ) < K := lt_of_lt_of_le hBound_pos hK
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let ξ : ℕ → (ℕ → Ωs) → Ωs := fun m ω ↦ ω m
    have hmeas : ∀ m, Measurable (ξ m) := fun m ↦ measurable_pi_apply m
    have hmap : ∀ m, P.map (ξ m) = μ := fun m ↦ Measure.infinitePi_map_eval (fun _ ↦ μ) m
    have hindep : iIndepFun ξ P := iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    let γ : ℝ := Optimization.sgdStepSize L A B C ε K
    have hγ_pos : 0 < γ := Optimization.sgdStepSize_pos hL hB hε
    have hLBγ : L * B * γ ≤ 1 := Optimization.sgdStepSize_mul_B_le_one hL hB
    have hLCγ : L * C * γ ≤ ε / 2 :=
      Optimization.sgdStepSize_mul_C_le_half_eps hL hABC.nonneg_C hε
    have hLAKγ : L * A * (K : ℝ) * γ ^ 2 ≤ 1 :=
      Optimization.sgdStepSize_sq_mul_A_K_le_one hL hABC.nonneg_A hB hε
    let δ : ℕ → ℝ := fun k ↦ ∫ ω, (f (Optimization.sgdIterates (fun _ ↦ x₀) G γ ξ k ω) - fInf) ∂P
    let r : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradf (Optimization.sgdIterates (fun _ ↦ x₀) G γ ξ k ω)‖ ^ 2 ∂P
    have hδ0 : δ 0 = Δ := by simp [δ, Δ, initialGap_apply, integral_const, probReal_univ]
    have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ integral_nonneg fun _ ↦ sub_nonneg.2 (hlow _)
    have hstep : ∀ k < K,
        δ (k + 1) ≤ (1 + L * γ ^ 2 * A) * δ k - (γ / 2) * r k + (L * γ ^ 2 * C) / 2 :=
      fun k _ ↦ (Optimization.sgdIterates_memLp_and_descent hf hABC hG_sm x₀ hmeas hmap hindep
        hγ_pos.le hLBγ k).2
    have hu0 : 0 ≤ L * γ ^ 2 * A := mul_nonneg (mul_nonneg hL.le (sq_nonneg γ)) hABC.nonneg_A
    have huK : L * γ ^ 2 * A ≤ (K : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ hKpos]
      linarith [show L * γ ^ 2 * A * (K : ℝ) = L * A * (K : ℝ) * γ ^ 2 by ring]
    obtain ⟨k, hkK, hk_le⟩ := Optimization.abc_scalar_weighted_bound hK1 hγ_pos hu0 huK hδ_nn hstep
    refine ⟨k, hkK.le, (Nat.lt_ceil.1 hkK).le, hk_le.trans ?_⟩
    rw [hδ0]
    have hfirst : 4 * Δ / (γ * K) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (mul_pos hγ_pos hKpos) two_pos]
      have hterm1 : 8 * Δ * L * B ≤ ε * K := by
        have h1 : (12 * Δ * L / ε) * B ≤ K :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hK
        have h2 := mul_le_mul_of_nonneg_right h1 hε.le
        rw [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ hε.ne'] at h2
        nlinarith [show 0 ≤ Δ * L * B by positivity]
      have hterm2 : 8 * Δ * Real.sqrt (L * A * K) ≤ ε * K := by
        rcases hABC.nonneg_A.eq_or_lt with hA0 | hApos
        · rw [← hA0, mul_zero, zero_mul, Real.sqrt_zero, mul_zero]
          exact mul_nonneg hε.le hKpos.le
        · have h1 : (12 * Δ * L / ε) * (12 * Δ * A / ε) ≤ K :=
            (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
              (by positivity)).trans hK
          have h2 : (12 * Δ * L / ε) * (12 * Δ * A / ε) * ε ^ 2 ≤ (K : ℝ) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
          have halg : (12 * Δ * L / ε) * (12 * Δ * A / ε) * ε ^ 2 = 144 * Δ ^ 2 * L * A := by
            field_simp [hε.ne']; ring
          have hsq : (8 * Δ * Real.sqrt (L * A * K)) ^ 2 ≤ (ε * K) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            nlinarith
          exact le_of_not_gt fun hgt ↦ by nlinarith [mul_nonneg hε.le hKpos.le]
      have hterm3 : 16 * Δ * L * C ≤ ε ^ 2 * K := by
        have h1 : (12 * Δ * L / ε) * (2 * C / ε) ≤ K :=
          (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
            (by positivity)).trans hK
        have h2 : (12 * Δ * L / ε) * (2 * C / ε) * ε ^ 2 ≤ (K : ℝ) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
        have halg : (12 * Δ * L / ε) * (2 * C / ε) * ε ^ 2 = 24 * Δ * L * C := by
          field_simp [hε.ne']; ring
        nlinarith [mul_nonneg (mul_nonneg hΔ hL.le) hABC.nonneg_C]
      have hmin_cases : 8 * Δ ≤ γ * K * ε := by
        have hcases : γ = (L * B)⁻¹ ∨
            (0 < L * A * K ∧ γ = (Real.sqrt (L * A * K))⁻¹) ∨
            (0 < L * C ∧ γ = ε / (2 * L * C)) := by
          dsimp [γ]; rw [Optimization.sgdStepSize_def]
          rcases min_cases (if 0 < L * A * K then (Real.sqrt (L * A * K))⁻¹ else (L * B)⁻¹)
              (min (L * B)⁻¹ (if 0 < L * C then ε / (2 * L * C) else (L * B)⁻¹)) with
            ⟨hm, _⟩ | ⟨hm, _⟩
          · rw [hm]; split_ifs with hLAK
            · exact Or.inr (Or.inl ⟨hLAK, rfl⟩)
            · exact Or.inl rfl
          · rw [hm]
            rcases min_cases (L * B)⁻¹ (if 0 < L * C then ε / (2 * L * C) else (L * B)⁻¹) with
              ⟨hm2, _⟩ | ⟨hm2, _⟩
            · exact Or.inl hm2
            · rw [hm2]; split_ifs with hLC
              · exact Or.inr (Or.inr ⟨hLC, rfl⟩)
              · exact Or.inl rfl
        rcases hcases with hγeq | ⟨hLAK, hγeq⟩ | ⟨hLC, hγeq⟩
        · rw [hγeq, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hL hB)]; nlinarith
        · rw [hγeq, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hLAK)]
          nlinarith
        · have hden : 0 < 2 * L * C := by rw [mul_assoc]; exact mul_pos two_pos hLC
          rw [hγeq, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden]; nlinarith
      linarith
    linarith

end ClassicalSGD

/-! ### Appendix A tridiagonal convex quadratic problem -/

section QuadProblem

/-- Tridiagonal discrete-Laplacian matrix `(1/4) tridiag(-1, 2, -1)` in dimension `d`. -/
def quadMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 / 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 / 4
    else 0

/-- Definitional expansion of `quadMatrix`. -/
theorem quadMatrix_def (d : ℕ) (i j : Fin d) :
    quadMatrix d i j =
      if i = j then 1 / 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 / 4
      else 0 := by rfl

/-- Entry evaluation lemma for `quadMatrix`. -/
@[simp]
theorem quadMatrix_apply (d : ℕ) (i j : Fin d) :
    quadMatrix d i j =
      if i = j then 1 / 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 / 4
      else 0 := by rfl

/-- Linear vector `b = -(1/4) e_0` of the tridiagonal quadratic objective in dimension `d`. -/
def quadLinVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ (-1 / 4 : ℝ) else 0

/-- Definitional expansion of `quadLinVec`. -/
theorem quadLinVec_def (d : ℕ) :
    quadLinVec d =
      if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ (-1 / 4 : ℝ) else 0 := by rfl

/-- Coordinate evaluation lemma for `quadLinVec`. -/
@[simp]
theorem quadLinVec_apply (d : ℕ) (i : Fin d) :
    quadLinVec d i = if i.1 = 0 then -1 / 4 else 0 := by
  rw [quadLinVec_def]
  have hd : 0 < d := i.pos
  simp only [hd, ↓reduceDIte]
  rw [show (EuclideanSpace.single ⟨0, hd⟩ (-1 / 4 : ℝ)) i =
      if i = ⟨0, hd⟩ then -1 / 4 else 0 by simp [EuclideanSpace.single, PiLp.single_apply]]
  by_cases hi0 : i.1 = 0
  · have hieq : i = ⟨0, hd⟩ := Fin.ext hi0
    simp [hieq]
  · have hne : i ≠ ⟨0, hd⟩ := fun h ↦ hi0 (congrArg Fin.val h)
    simp [hne, hi0]

/-- Tridiagonal convex quadratic objective
`f(x) = (1/2) ⟪x, quadMatrix d x⟫ - ⟪quadLinVec d, x⟫`. -/
def quadObj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (quadMatrix d).toEuclideanLin x⟫ - ⟪quadLinVec d, x⟫

/-- Definitional expansion of `quadObj`. -/
theorem quadObj_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    quadObj d x = (1 / 2 : ℝ) * ⟪x, (quadMatrix d).toEuclideanLin x⟫ - ⟪quadLinVec d, x⟫ := by
  rfl

/-- Exact gradient `∇f(x) = quadMatrix d *ᵥ x - quadLinVec d` of `quadObj`. -/
def quadGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (quadMatrix d).toEuclideanLin x - quadLinVec d

/-- Definitional expansion of `quadGrad`. -/
theorem quadGrad_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    quadGrad d x = (quadMatrix d).toEuclideanLin x - quadLinVec d := by rfl

/-- Exact global minimizer `x⋆_i = -(d - i) / (d + 1)` of `quadObj d`. -/
def quadMinimizer (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ -(((d - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ))

/-- Definitional expansion of `quadMinimizer`. -/
theorem quadMinimizer_def (d : ℕ) :
    quadMinimizer d =
      (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦
        -(((d - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) := by rfl

/-- Coordinate formula for `quadMinimizer`. -/
@[simp]
theorem quadMinimizer_apply (d : ℕ) (i : Fin d) :
    quadMinimizer d i = -(((d - i.1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) := by rfl

/-- Symmetry (`IsHermitian`) of `quadMatrix d`. -/
theorem quadMatrix_isHermitian (d : ℕ) : (quadMatrix d).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, quadMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, or_comm]

private lemma toEuclideanLin_quadMatrix_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (quadMatrix d).toEuclideanLin x i =
      (quadMatrix d) i i * x i +
        (if hlt : i.1 + 1 < d then (-1 / 4 : ℝ) * x ⟨i.1 + 1, hlt⟩ else 0) +
        (if hgt : 0 < i.1 then (-1 / 4 : ℝ) * x ⟨i.1 - 1, by omega⟩ else 0) := by
  classical
  have hmul : (quadMatrix d).toEuclideanLin x i = ∑ j : Fin d, quadMatrix d i j * x j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hmul]
  have hsplit : ∑ j : Fin d, quadMatrix d i j * x j =
      quadMatrix d i i * x i +
        ∑ j ∈ Finset.univ.erase i, quadMatrix d i j * x j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ quadMatrix d i j * x j) (Finset.mem_univ i)]
  rw [hsplit, add_assoc]
  congr 1
  let prevFin : Fin d → ℝ := fun j ↦
    if j.1 + 1 = i.1 then (-1 / 4 : ℝ) * x j else 0
  let nextFin : Fin d → ℝ := fun j ↦
    if i.1 + 1 = j.1 then (-1 / 4 : ℝ) * x j else 0
  have hterm : ∀ j ∈ Finset.univ.erase i,
      quadMatrix d i j * x j = nextFin j + prevFin j := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1
    · exfalso; omega
    · simp [quadMatrix_apply, hij, nextFin, prevFin, h1, h2]
    · simp [quadMatrix_apply, hij, nextFin, prevFin, h1, h2]
    · simp [quadMatrix_apply, hij, nextFin, prevFin, h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hnext : (∑ j ∈ Finset.univ.erase i, nextFin j) =
      if hlt : i.1 + 1 < d then (-1 / 4 : ℝ) * x ⟨i.1 + 1, hlt⟩ else 0 := by
    split_ifs with hlt
    · have hne : (⟨i.1 + 1, hlt⟩ : Fin d) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨i.1 + 1, hlt⟩]
      · simp [nextFin]
      · intro j _ hne_j
        have hval : i.1 + 1 ≠ j.1 := fun heq ↦ hne_j (Fin.ext (by dsimp; omega))
        simp [nextFin, hval]
      · intro hnot; exact absurd hne hnot
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.1 + 1 ≠ j.1 := fun heq ↦ hlt (heq ▸ j.isLt)
      simp [nextFin, hne]
  have hprev : (∑ j ∈ Finset.univ.erase i, prevFin j) =
      if hgt : 0 < i.1 then (-1 / 4 : ℝ) * x ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with hgt
    · have hne : (⟨i.1 - 1, by omega⟩ : Fin d) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
          Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [prevFin, show i.1 - 1 + 1 = i.1 by omega]
      · intro j _ hne_j
        have hval : j.1 + 1 ≠ i.1 := fun heq ↦ hne_j (Fin.ext (by dsimp; omega))
        simp [prevFin, hval]
      · intro hnot; exact absurd hne hnot
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 + 1 ≠ i.1 := fun heq ↦ hgt (by omega)
      simp [prevFin, hne]
  rw [hnext, hprev]

private lemma quadMatrix_inner_symm (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (quadMatrix d).toEuclideanLin y⟫ = ⟪(quadMatrix d).toEuclideanLin x, y⟫ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (quadMatrix_isHermitian d)) x y).symm

/-- Closed-form sum-of-squares representation of `⟪v, quadMatrix d v⟫`. -/
theorem quadMatrix_inner_eq (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (quadMatrix d).toEuclideanLin v⟫ =
      match d with
      | 0 => 0
      | m + 1 =>
        (1 / 4 : ℝ) * ((v 0) ^ 2 + (v (Fin.last m)) ^ 2 +
          ∑ j : Fin m, (v j.castSucc - v j.succ) ^ 2) := by
  rcases d with _ | m
  · simp [PiLp.inner_apply]
  · have h1 : ⟪v, (quadMatrix (m + 1)).toEuclideanLin v⟫ =
        ∑ i : Fin (m + 1), v i * ((quadMatrix (m + 1)).toEuclideanLin v i) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hdiag : ∀ i : Fin (m + 1), quadMatrix (m + 1) i i = 1 / 2 := fun i ↦ by
      simp [quadMatrix_apply]
    have hterm : ∀ i : Fin (m + 1),
        v i * ((quadMatrix (m + 1)).toEuclideanLin v i) =
          (1 / 2 : ℝ) * (v i) ^ 2 +
            (if hlt : i.1 + 1 < m + 1 then (-1 / 4 : ℝ) * (v i * v ⟨i.1 + 1, hlt⟩) else 0) +
            (if hgt : 0 < i.1 then (-1 / 4 : ℝ) * (v i * v ⟨i.1 - 1, by omega⟩) else 0) := by
      intro i
      rw [toEuclideanLin_quadMatrix_apply, hdiag i]
      split_ifs <;> ring
    rw [h1]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hnext :
        ∑ i : Fin (m + 1),
          (if hlt : i.1 + 1 < m + 1 then (-1 / 4 : ℝ) * (v i * v ⟨i.1 + 1, hlt⟩) else 0) =
            ∑ j : Fin m, (-1 / 4 : ℝ) * (v j.castSucc * v j.succ) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬((Fin.last m).1 + 1 < m + 1) := by simp
      simp only [Fin.val_castSucc, hlast, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rfl
      · exact absurd (Nat.add_lt_add_right j.isLt 1) hj
    have hprev :
        ∑ i : Fin (m + 1),
          (if hgt : 0 < i.1 then (-1 / 4 : ℝ) * (v i * v ⟨i.1 - 1, by omega⟩) else 0) =
            ∑ j : Fin m, (-1 / 4 : ℝ) * (v j.succ * v j.castSucc) := by
      rw [Fin.sum_univ_succ]
      have hzero : ¬(0 < (0 : Fin (m + 1)).1) := by simp
      simp only [hzero, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · exact congrArg (fun k ↦ (-1 / 4 : ℝ) * (v j.succ * v k)) (Fin.ext (by simp))
      · exact absurd (by simp : 0 < (j.succ).1) hj
    have hsq1 : ∑ i : Fin (m + 1), (v i) ^ 2 = (v 0) ^ 2 + ∑ j : Fin m, (v j.succ) ^ 2 :=
      Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ (v i) ^ 2)
    have hsq2 : ∑ i : Fin (m + 1), (v i) ^ 2 =
        ∑ j : Fin m, (v j.castSucc) ^ 2 + (v (Fin.last m)) ^ 2 :=
      Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ (v i) ^ 2)
    have hsq_half :
        ∑ i : Fin (m + 1), (1 / 2 : ℝ) * (v i) ^ 2 =
          (1 / 4 : ℝ) * ((v 0) ^ 2 + (v (Fin.last m)) ^ 2 +
            ∑ j : Fin m, ((v j.castSucc) ^ 2 + (v j.succ) ^ 2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith
    have hcross :
        ∑ j : Fin m, (-1 / 4 : ℝ) * (v j.castSucc * v j.succ) +
          ∑ j : Fin m, (-1 / 4 : ℝ) * (v j.succ * v j.castSucc) =
            (1 / 4 : ℝ) * ∑ j : Fin m, (-2 : ℝ) * (v j.castSucc * v j.succ) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hnext, hprev, hsq_half, add_assoc, hcross]
    have hcomb :
        ∑ j : Fin m, ((v j.castSucc) ^ 2 + (v j.succ) ^ 2) +
          ∑ j : Fin m, (-2 : ℝ) * (v j.castSucc * v j.succ) =
            ∑ j : Fin m, (v j.castSucc - v j.succ) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith

/-- Quadratic form `⟪v, quadMatrix d v⟫` is nonnegative for every `v` (positive semidefinite). -/
theorem quadMatrix_inner_nonneg (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, (quadMatrix d).toEuclideanLin v⟫ := by
  rw [quadMatrix_inner_eq]
  rcases d with _ | m
  · exact le_rfl
  · refine mul_nonneg (by positivity) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Norm bound `‖(quadMatrix d).toEuclideanLin v‖ ≤ ‖v‖` (operator norm `≤ 1`). -/
theorem norm_toEuclideanLin_quadMatrix_le (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(quadMatrix d).toEuclideanLin v‖ ≤ ‖v‖ := by
  have hsq : ‖(quadMatrix d).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rcases d with _ | m
    · simp
    · have hpt : ∀ i : Fin (m + 1),
          ((quadMatrix (m + 1)).toEuclideanLin v i) ^ 2 ≤
            (1 / 2 : ℝ) * (v i) ^ 2 +
              (if hlt : i.1 + 1 < m + 1 then (1 / 4 : ℝ) * (v ⟨i.1 + 1, hlt⟩) ^ 2 else 0) +
              (if hgt : 0 < i.1 then (1 / 4 : ℝ) * (v ⟨i.1 - 1, by omega⟩) ^ 2 else 0) := by
        intro i
        rw [toEuclideanLin_quadMatrix_apply]
        have hdiag : quadMatrix (m + 1) i i = 1 / 2 := by simp [quadMatrix_apply]
        rw [hdiag]
        let a : ℝ := v i
        let b : ℝ := if hlt : i.1 + 1 < m + 1 then v ⟨i.1 + 1, hlt⟩ else 0
        let c : ℝ := if hgt : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0
        have hlhs :
            ((1 / 2 : ℝ) * v i +
              (if hlt : i.1 + 1 < m + 1 then (-1 / 4 : ℝ) * v ⟨i.1 + 1, hlt⟩ else 0) +
              (if hgt : 0 < i.1 then (-1 / 4 : ℝ) * v ⟨i.1 - 1, by omega⟩ else 0)) ^ 2 =
              ((2 * a - b - c) / 4) ^ 2 := by
          dsimp [a, b, c]
          split_ifs <;> ring
        have hrhs :
            (1 / 2 : ℝ) * (v i) ^ 2 +
              (if hlt : i.1 + 1 < m + 1 then (1 / 4 : ℝ) * (v ⟨i.1 + 1, hlt⟩) ^ 2 else 0) +
              (if hgt : 0 < i.1 then (1 / 4 : ℝ) * (v ⟨i.1 - 1, by omega⟩) ^ 2 else 0) =
              (8 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2) / 16 := by
          dsimp [a, b, c]
          split_ifs <;> ring
        rw [hlhs, hrhs]
        nlinarith [sq_nonneg (2 * a + b + c), sq_nonneg (b - c)]
      have hsum_pt :
          ∑ i : Fin (m + 1), ((quadMatrix (m + 1)).toEuclideanLin v i) ^ 2 ≤
            ∑ i : Fin (m + 1), ((1 / 2 : ℝ) * (v i) ^ 2 +
              (if hlt : i.1 + 1 < m + 1 then (1 / 4 : ℝ) * (v ⟨i.1 + 1, hlt⟩) ^ 2 else 0) +
              (if hgt : 0 < i.1 then (1 / 4 : ℝ) * (v ⟨i.1 - 1, by omega⟩) ^ 2 else 0)) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
      simp_rw [Finset.sum_add_distrib] at hsum_pt
      have hnext_le :
          ∑ i : Fin (m + 1),
            (if hlt : i.1 + 1 < m + 1 then (1 / 4 : ℝ) * (v ⟨i.1 + 1, hlt⟩) ^ 2 else 0) ≤
              (1 / 4 : ℝ) * ∑ i : Fin (m + 1), (v i) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬((Fin.last m).1 + 1 < m + 1) := by simp
        simp only [Fin.val_castSucc, hlast, ↓reduceDIte, add_zero]
        have heq :
            ∑ j : Fin m,
              (if hlt : j.1 + 1 < m + 1 then (1 / 4 : ℝ) * (v ⟨j.1 + 1, hlt⟩) ^ 2 else 0) =
                (1 / 4 : ℝ) * ∑ j : Fin m, (v j.succ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · rfl
          · exact absurd (Nat.add_lt_add_right j.isLt 1) hj
        rw [heq, Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ (v i) ^ 2)]
        nlinarith [sq_nonneg (v 0)]
      have hprev_le :
          ∑ i : Fin (m + 1),
            (if hgt : 0 < i.1 then (1 / 4 : ℝ) * (v ⟨i.1 - 1, by omega⟩) ^ 2 else 0) ≤
              (1 / 4 : ℝ) * ∑ i : Fin (m + 1), (v i) ^ 2 := by
        rw [Fin.sum_univ_succ]
        have hzero : ¬(0 < (0 : Fin (m + 1)).1) := by simp
        simp only [hzero, ↓reduceDIte, zero_add]
        have heq :
            ∑ j : Fin m,
              (if hgt : 0 < (j.succ).1 then
                (1 / 4 : ℝ) * (v ⟨(j.succ).1 - 1, by omega⟩) ^ 2 else 0) =
                  (1 / 4 : ℝ) * ∑ j : Fin m, (v j.castSucc) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hj
          · exact congrArg (fun k ↦ (1 / 4 : ℝ) * (v k) ^ 2) (Fin.ext (by simp))
          · exact absurd (by simp : 0 < (j.succ).1) hj
        rw [heq, Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ (v i) ^ 2)]
        nlinarith [sq_nonneg (v (Fin.last m))]
      rw [← Finset.mul_sum] at hsum_pt
      linarith
  nlinarith [norm_nonneg ((quadMatrix d).toEuclideanLin v), norm_nonneg v]

/-- `quadObj d` has `1`-Lipschitz gradient `quadGrad d` on `EuclideanSpace ℝ (Fin d)`. -/
theorem quadObj_hasLipschitzGrad (d : ℕ) :
    TauCeti.HasLipschitzGrad 1 (quadObj d) (quadGrad d) := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.mkContinuous ((quadMatrix d).toEuclideanLin) 1 fun x ↦ by
      simpa using norm_toEuclideanLin_quadMatrix_le d x
  have hT : ∀ x, T x = (quadMatrix d).toEuclideanLin x := fun x ↦ rfl
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hq : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z, T z⟫)
        (innerSL ℝ ((quadMatrix d).toEuclideanLin x)) x := by
      have hidT := ((hasFDerivAt_id x).inner ℝ T.hasFDerivAt).const_mul (1 / 2 : ℝ)
      refine hidT.congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
        smul_eq_mul, id_eq, hT]
      have hsym : ⟪x, (quadMatrix d).toEuclideanLin v⟫ = ⟪(quadMatrix d).toEuclideanLin x, v⟫ :=
        quadMatrix_inner_symm d x v
      have hsym2 : ⟪v, (quadMatrix d).toEuclideanLin x⟫ = ⟪(quadMatrix d).toEuclideanLin x, v⟫ :=
        real_inner_comm _ _
      linarith
    have hl : HasFDerivAt (fun z ↦ ⟪quadLinVec d, z⟫) (innerSL ℝ (quadLinVec d)) x :=
      (innerSL ℝ (quadLinVec d)).hasFDerivAt
    have hfun : (fun z ↦ (1 / 2 : ℝ) * ⟪z, T z⟫ - ⟪quadLinVec d, z⟫) = quadObj d :=
      funext fun z ↦ by simp [quadObj_def, hT]
    have hderiv : innerSL ℝ ((quadMatrix d).toEuclideanLin x) - innerSL ℝ (quadLinVec d) =
        innerSL ℝ (quadGrad d x) := by
      ext v
      simp only [sub_apply, innerSL_apply_apply, quadGrad_def, inner_sub_left]
    rw [← hfun, ← hderiv]
    exact hq.sub hl
  · have hdiff : quadGrad d x - quadGrad d y = (quadMatrix d).toEuclideanLin (x - y) := by
      simp [quadGrad_def, map_sub]
    rw [hdiff, one_mul]
    exact norm_toEuclideanLin_quadMatrix_le d (x - y)

/-- The vector `quadMinimizer d` is a stationary point (`∇f(x⋆) = 0`) of `quadObj d`. -/
theorem quadGrad_quadMinimizer (d : ℕ) : quadGrad d (quadMinimizer d) = 0 := by
  ext i
  simp only [PiLp.zero_apply, quadGrad_def, PiLp.sub_apply]
  have hdiag : quadMatrix d i i = 1 / 2 := by simp [quadMatrix_apply]
  have hval : ∀ k : Fin d,
      quadMinimizer d k = -(((d : ℝ) - (k.1 : ℝ)) / ((d : ℝ) + 1)) := fun k ↦ by
    simp only [quadMinimizer_apply, Nat.cast_sub k.isLt.le, Nat.cast_add, Nat.cast_one]
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases hi0 : i.1 = 0 <;> by_cases hlt : i.1 + 1 < d
  · have heq : (quadMatrix d).toEuclideanLin (quadMinimizer d) i - quadLinVec d i =
        (1 / 2 : ℝ) * quadMinimizer d i + (-1 / 4 : ℝ) * quadMinimizer d ⟨i.1 + 1, hlt⟩ -
          (-1 / 4 : ℝ) := by
      have hlt1 : 1 < d := by omega
      rw [toEuclideanLin_quadMatrix_apply, quadLinVec_apply, hdiag]
      simp [hi0, hlt1]
    rw [heq]
    simp only [hval, hi0, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · have hd1 : d = 1 := by omega
    subst hd1
    have hi_zero : i = 0 := Fin.ext hi0
    subst hi_zero
    have heq : (quadMatrix 1).toEuclideanLin (quadMinimizer 1) 0 - quadLinVec 1 0 =
        (1 / 2 : ℝ) * quadMinimizer 1 0 - (-1 / 4 : ℝ) := by
      rw [toEuclideanLin_quadMatrix_apply, quadLinVec_apply]
      have hdiag1 : quadMatrix 1 0 0 = 1 / 2 := by simp [quadMatrix_apply]
      rw [hdiag1]
      simp
    rw [heq]
    simp [quadMinimizer_apply]
    ring
  · have hgt : 0 < i.1 := Nat.pos_of_ne_zero hi0
    have heq : (quadMatrix d).toEuclideanLin (quadMinimizer d) i - quadLinVec d i =
        (1 / 2 : ℝ) * quadMinimizer d i + (-1 / 4 : ℝ) * quadMinimizer d ⟨i.1 + 1, hlt⟩ +
          (-1 / 4 : ℝ) * quadMinimizer d ⟨i.1 - 1, by omega⟩ := by
      rw [toEuclideanLin_quadMatrix_apply, quadLinVec_apply, hdiag]
      simp only [hlt, ↓reduceDIte, hgt, hi0, ↓reduceIte]
      ring
    rw [heq]
    simp only [hval, Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.succ_le_of_lt hgt)]
    field_simp
    ring
  · have hgt : 0 < i.1 := Nat.pos_of_ne_zero hi0
    have hlast : i.1 + 1 = d := by omega
    have heq : (quadMatrix d).toEuclideanLin (quadMinimizer d) i - quadLinVec d i =
        (1 / 2 : ℝ) * quadMinimizer d i + (-1 / 4 : ℝ) * quadMinimizer d ⟨i.1 - 1, by omega⟩ := by
      rw [toEuclideanLin_quadMatrix_apply, quadLinVec_apply, hdiag]
      simp only [hlt, ↓reduceDIte, hgt, hi0, ↓reduceIte]
      ring
    rw [heq]
    simp only [hval, Nat.cast_sub (Nat.succ_le_of_lt hgt), Nat.cast_one]
    have hid : (d : ℝ) - (i.1 : ℝ) = 1 := by
      have := congrArg (Nat.cast (R := ℝ)) hlast
      push_cast at this
      linarith
    have hid1 : (d : ℝ) - ((i.1 : ℝ) - 1) = 2 := by linarith
    rw [hid, hid1]
    field_simp
    ring

/-- Global optimality of `quadMinimizer d` for `quadObj d`. -/
theorem quadMinimizer_isMin (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    quadObj d (quadMinimizer d) ≤ quadObj d x := by
  have hid :
      quadObj d x - quadObj d (quadMinimizer d) =
        ⟪quadGrad d (quadMinimizer d), x - quadMinimizer d⟫ +
          (1 / 2 : ℝ) *
            ⟪x - quadMinimizer d, (quadMatrix d).toEuclideanLin (x - quadMinimizer d)⟫ := by
    simp only [quadObj_def, quadGrad_def, inner_sub_left, inner_sub_right, map_sub]
    have hsym :
        ⟪quadMinimizer d, (quadMatrix d).toEuclideanLin x⟫ =
          ⟪(quadMatrix d).toEuclideanLin (quadMinimizer d), x⟫ :=
      quadMatrix_inner_symm d (quadMinimizer d) x
    have hsym2 :
        ⟪x, (quadMatrix d).toEuclideanLin (quadMinimizer d)⟫ =
          ⟪(quadMatrix d).toEuclideanLin (quadMinimizer d), x⟫ :=
      real_inner_comm _ _
    have hself :
        ⟪quadMinimizer d, (quadMatrix d).toEuclideanLin (quadMinimizer d)⟫ =
          ⟪(quadMatrix d).toEuclideanLin (quadMinimizer d), quadMinimizer d⟫ :=
      real_inner_comm _ _
    linarith
  rw [← sub_nonneg, hid, quadGrad_quadMinimizer, inner_zero_left, zero_add]
  exact mul_nonneg (by positivity) (quadMatrix_inner_nonneg d _)

/-- Exact value of `quadObj d` at `0`: `quadObj d 0 = 0`. -/
@[simp]
theorem quadObj_zero (d : ℕ) : quadObj d 0 = 0 := by
  simp [quadObj_def]

/-- Exact minimum value `quadObj d (quadMinimizer d) = -d / (8 * (d + 1))`. -/
theorem quadObj_quadMinimizer (d : ℕ) :
    quadObj d (quadMinimizer d) = -((d : ℝ) / (8 * ((d : ℝ) + 1))) := by
  have hinner :
      ⟪quadMinimizer d, (quadMatrix d).toEuclideanLin (quadMinimizer d)⟫ =
        ⟪quadLinVec d, quadMinimizer d⟫ := by
    have h0 : ⟪quadMinimizer d, quadGrad d (quadMinimizer d)⟫ = 0 := by
      rw [quadGrad_quadMinimizer, inner_zero_right]
    simp only [quadGrad_def, inner_sub_right, sub_eq_zero] at h0
    rw [h0, real_inner_comm]
  rw [quadObj_def, hinner]
  rcases d with _ | m
  · have hsub : quadLinVec 0 = 0 := Subsingleton.elim _ _
    simp [hsub]
  · have hdot : ⟪quadLinVec (m + 1), quadMinimizer (m + 1)⟫ =
        ((m + 1 : ℕ) : ℝ) / (4 * (((m + 1 : ℕ) : ℝ) + 1)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fin.sum_univ_succ]
      have htail : ∑ j : Fin m, quadMinimizer (m + 1) j.succ * quadLinVec (m + 1) j.succ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [quadLinVec_apply]
      rw [htail, add_zero, quadLinVec_apply, quadMinimizer_apply]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, tsub_zero]
      push_cast
      field_simp
    rw [hdot]
    push_cast
    field_simp
    ring

/-- Initial gap at `x₀ = 0` for `quadObj d`: `d / (8 * (d + 1))`. -/
theorem initialGap_quadObj_zero (d : ℕ) :
    initialGap (quadObj d) (quadObj d (quadMinimizer d)) 0 =
      (d : ℝ) / (8 * ((d : ℝ) + 1)) := by
  simp [initialGap_apply, quadObj_zero, quadObj_quadMinimizer]

/-- Product Gaussian noise measure `∏_{j < d} N(0, v)` for the quadratic test problem. -/
noncomputable def quadNoiseMeasure (d : ℕ) (v : NNReal) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 v

/-- Definitional expansion of `quadNoiseMeasure`. -/
theorem quadNoiseMeasure_def (d : ℕ) (v : NNReal) :
    quadNoiseMeasure d v = Measure.pi fun _ : Fin d ↦ gaussianReal 0 v := by rfl

instance instIsProbabilityMeasureQuadNoise (d : ℕ) (v : NNReal) :
    IsProbabilityMeasure (quadNoiseMeasure d v) := by
  rw [quadNoiseMeasure_def]
  infer_instance

/-- Stochastic gradient `quadGrad d x + ξ` for the tridiagonal quadratic problem. -/
noncomputable def quadStochGrad (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  quadGrad d x + (EuclideanSpace.equiv (Fin d) ℝ).symm ξ

/-- Definitional expansion of `quadStochGrad`. -/
theorem quadStochGrad_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ) :
    quadStochGrad d x ξ = quadGrad d x + (EuclideanSpace.equiv (Fin d) ℝ).symm ξ := by rfl

/-- Evaluation formula for `quadStochGrad`. -/
@[simp]
theorem quadStochGrad_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ) :
    quadStochGrad d x ξ = quadGrad d x + (EuclideanSpace.equiv (Fin d) ℝ).symm ξ := by rfl

/-- Gradient at zero: `quadGrad d 0 = -quadLinVec d`. -/
theorem quadGrad_zero (d : ℕ) : quadGrad d 0 = -quadLinVec d := by
  simp [quadGrad_def]

/-- Whenever `0 < d`, `x₀ = 0` is non-stationary (`quadGrad d 0 ≠ 0`). -/
theorem quadGrad_zero_ne_zero {d : ℕ} (hd : 0 < d) : quadGrad d 0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  simp [quadGrad_zero, quadLinVec_apply] at h0

/-- Joint strong measurability of `Function.uncurry (quadStochGrad d)`. -/
theorem quadStochGrad_stronglyMeasurable (d : ℕ) :
    StronglyMeasurable (Function.uncurry (quadStochGrad d)) := by
  have hcont_grad : Continuous (quadGrad d) := (quadObj_hasLipschitzGrad d).continuous_grad
  have hcont_lin : Continuous (fun ξ : Fin d → ℝ ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm ξ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hfun : Function.uncurry (quadStochGrad d) =
      fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        quadGrad d p.1 + (EuclideanSpace.equiv (Fin d) ℝ).symm p.2 :=
    funext fun p ↦ quadStochGrad_def d p.1 p.2
  rw [hfun]
  exact ((hcont_grad.comp continuous_fst).add (hcont_lin.comp continuous_snd)).stronglyMeasurable

/-- The quadratic stochastic gradient `quadStochGrad d` is unbiased and `(d * v)`-variance-bounded
under `quadNoiseMeasure d v`. -/
theorem quadStochGrad_isUnbiasedVarianceBounded (d : ℕ) (v : NNReal) :
    IsUnbiasedVarianceBounded (quadGrad d) (quadStochGrad d) (quadNoiseMeasure d v)
      ((d : ℝ) * (v : ℝ)) := by
  let μ : Measure (Fin d → ℝ) := quadNoiseMeasure d v
  have hmp : ∀ i : Fin d, MeasurePreserving (fun ξ : Fin d → ℝ ↦ ξ i) μ (gaussianReal 0 v) :=
    fun i ↦ measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 v) i
  have hcoord_L2 : ∀ i : Fin d, MemLp (fun ξ : Fin d → ℝ ↦ ξ i) 2 μ := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp i)
  have hcoord_int : ∀ i : Fin d, Integrable (fun ξ : Fin d → ℝ ↦ ξ i) μ := fun i ↦
    (hcoord_L2 i).integrable one_le_two
  have hcoord_mean : ∀ i : Fin d, ∫ ξ : Fin d → ℝ, ξ i ∂μ = 0 := fun i ↦ by
    have hmap : ∫ y : ℝ, y ∂(μ.map (fun ξ : Fin d → ℝ ↦ ξ i)) =
        ∫ ξ : Fin d → ℝ, ξ i ∂μ :=
      integral_map (hmp i).measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [(hmp i).map_eq, integral_id_gaussianReal] at hmap
    exact hmap.symm
  have hcoord_sq : ∀ i : Fin d, ∫ ξ : Fin d → ℝ, (ξ i) ^ 2 ∂μ = (v : ℝ) := fun i ↦ by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
    change Var[fun x : ℝ ↦ x; gaussianReal 0 v] = (v : ℝ) at hv
    rw [variance_eq_integral (X := fun x : ℝ ↦ x) measurable_id.aemeasurable,
      integral_id_gaussianReal] at hv
    have hv' : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by simpa using hv
    have hmap : ∫ y : ℝ, y ^ 2 ∂(μ.map (fun ξ : Fin d → ℝ ↦ ξ i)) =
        ∫ ξ : Fin d → ℝ, (ξ i) ^ 2 ∂μ :=
      integral_map (hmp i).measurable.aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable
    rw [(hmp i).map_eq, hv'] at hmap
    exact hmap.symm
  have hcoord_sq_int : ∀ i : Fin d, Integrable (fun ξ : Fin d → ℝ ↦ (ξ i) ^ 2) μ := fun i ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (hcoord_L2 i).integrable_norm_pow (by norm_num)
  have hnoise_norm_sq : ∀ ξ : Fin d → ℝ,
      ‖(EuclideanSpace.equiv (Fin d) ℝ).symm ξ‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := fun ξ ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hnoise_L2 : MemLp (fun ξ : Fin d → ℝ ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm ξ) 2 μ := by
    have haes : AEStronglyMeasurable
        (fun ξ : Fin d → ℝ ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm ξ) μ :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm haes).2 ?_
    simp_rw [hnoise_norm_sq]
    exact integrable_finsetSum _ fun i _ ↦ hcoord_sq_int i
  have hnoise_eq : ∀ ξ : Fin d → ℝ,
      (EuclideanSpace.equiv (Fin d) ℝ).symm ξ =
        ∑ i : Fin d, (ξ i) • EuclideanSpace.single i (1 : ℝ) := fun ξ ↦ by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hnoise_mean : ∫ ξ : Fin d → ℝ, (EuclideanSpace.equiv (Fin d) ℝ).symm ξ ∂μ = 0 := by
    simp_rw [hnoise_eq]
    rw [integral_finsetSum _ fun i _ ↦
      (hcoord_int i).smul_const (EuclideanSpace.single i (1 : ℝ))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_smul_const, hcoord_mean i, zero_smul]
  refine ⟨mul_nonneg (Nat.cast_nonneg d) v.coe_nonneg, ?_, ?_, ?_⟩
  · intro x
    have hfun : quadStochGrad d x =
        fun ξ ↦ quadGrad d x + (EuclideanSpace.equiv (Fin d) ℝ).symm ξ :=
      funext fun ξ ↦ quadStochGrad_def d x ξ
    rw [hfun]
    exact (memLp_const (quadGrad d x)).add hnoise_L2
  · intro x
    have hfun : quadStochGrad d x =
        fun ξ ↦ quadGrad d x + (EuclideanSpace.equiv (Fin d) ℝ).symm ξ :=
      funext fun ξ ↦ quadStochGrad_def d x ξ
    rw [hfun]
    change ∫ ξ : Fin d → ℝ, quadGrad d x + (EuclideanSpace.equiv (Fin d) ℝ).symm ξ ∂μ =
      quadGrad d x
    rw [integral_add (integrable_const (quadGrad d x)) (hnoise_L2.integrable one_le_two),
      integral_const, probReal_univ, one_smul, hnoise_mean, add_zero]
  · intro x
    have hdiff : ∀ ξ : Fin d → ℝ,
        ‖quadStochGrad d x ξ - quadGrad d x‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := fun ξ ↦ by
      rw [quadStochGrad_apply, add_sub_cancel_left, hnoise_norm_sq]
    simp_rw [hdiff]
    rw [integral_finsetSum _ fun i _ ↦ hcoord_sq_int i]
    simp [hcoord_sq]

/-- Sample loss `f(x; ξ) = quadObj d x + ⟪ξ, x⟫` whose expectation under `quadNoiseMeasure d v`
equals `quadObj d x` and whose samplewise gradient equals `quadStochGrad d x ξ`. -/
noncomputable def quadSampleObj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ) : ℝ :=
  quadObj d x + ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm ξ, x⟫

/-- Evaluation formula for `quadSampleObj`. -/
@[simp]
theorem quadSampleObj_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ) :
    quadSampleObj d x ξ = quadObj d x + ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm ξ, x⟫ := by rfl

/-- Samplewise Fréchet/Hilbert gradient of `quadSampleObj d · ξ` is `quadStochGrad d x ξ`. -/
theorem hasGradientAt_quadSampleObj (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ξ : Fin d → ℝ) :
    HasGradientAt (fun y ↦ quadSampleObj d y ξ) (quadStochGrad d x ξ) x := by
  have h1 : HasFDerivAt (quadObj d) (innerSL ℝ (quadGrad d x)) x :=
    (quadObj_hasLipschitzGrad d).hasFDerivAt x
  have h2 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm ξ, y⟫)
      (innerSL ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm ξ)) x :=
    (innerSL ℝ ((EuclideanSpace.equiv (Fin d) ℝ).symm ξ)).hasFDerivAt
  refine hasGradientAt_iff_hasFDerivAt.2 ((h1.add h2).congr_fderiv ?_)
  ext v
  simp [quadStochGrad_apply]

/-- The homogeneous expectation objective
`expectedObjective (quadSampleObj d) (quadNoiseMeasure d v)` recovers `quadObj d`. -/
theorem expectedObjective_quadSampleObj (d : ℕ) (v : NNReal) (x : EuclideanSpace ℝ (Fin d)) :
    expectedObjective (quadSampleObj d) (quadNoiseMeasure d v) x = quadObj d x := by
  let μ := quadNoiseMeasure d v
  have hmp : ∀ i : Fin d, MeasurePreserving (fun ξ : Fin d → ℝ ↦ ξ i) μ (gaussianReal 0 v) :=
    fun i ↦ measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 v) i
  have hcoord_int : ∀ i : Fin d, Integrable (fun ξ : Fin d → ℝ ↦ ξ i) μ := fun i ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving (hmp i)).integrable one_le_two
  have hcoord_mean : ∀ i : Fin d, ∫ ξ : Fin d → ℝ, ξ i ∂μ = 0 := fun i ↦ by
    have hmap : ∫ y : ℝ, y ∂(μ.map (fun ξ : Fin d → ℝ ↦ ξ i)) = ∫ ξ : Fin d → ℝ, ξ i ∂μ :=
      integral_map (hmp i).measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [(hmp i).map_eq, integral_id_gaussianReal] at hmap
    exact hmap.symm
  have hlin_eq : ∀ ξ : Fin d → ℝ,
      ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm ξ, x⟫ = ∑ i : Fin d, x i * ξ i := fun ξ ↦ by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  have hlin_int :
      Integrable (fun ξ : Fin d → ℝ ↦ ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm ξ, x⟫) μ := by
    simp_rw [hlin_eq]
    exact integrable_finsetSum _ fun i _ ↦ (hcoord_int i).const_mul (x i)
  rw [expectedObjective_apply]
  simp_rw [quadSampleObj_apply]
  rw [integral_add (integrable_const (quadObj d x)) hlin_int, integral_const, probReal_univ,
    one_smul]
  simp_rw [hlin_eq]
  rw [integral_finsetSum _ fun i _ ↦ (hcoord_int i).const_mul (x i)]
  have hzero : ∑ i : Fin d, ∫ ξ : Fin d → ℝ, x i * ξ i ∂μ = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, hcoord_mean i, mul_zero]
  linarith

end QuadProblem

end Papers.arxiv_2410_04285

end
