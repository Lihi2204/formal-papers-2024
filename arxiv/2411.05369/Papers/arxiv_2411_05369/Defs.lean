module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andras Balogh, Tamer Oraby, "Stochastic
   games of parental vaccination decision making and bounded rationality", arXiv:2411.05369,
   https://arxiv.org/abs/2411.05369v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Process.Filtration
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Definitions, Equilibria, and Stability Regimes for the Stochastic SIR-Replicator Model

This module defines the coupled stochastic SIR-vaccination replicator system of Balogh and Oraby
(`arXiv:2411.05369`, `main_2.tex`, Sections 2–3), its invariant simplex, its deterministic and
stochastic basic reproduction numbers, its five equilibrium states and existence regions, and the
almost sure exponential and logistic stability predicates.

## Main declarations

* `Papers.arxiv_2411_05369.ModelParams`, `ModelParams.R₀`, `ModelParams.R₀s`,
  `ModelParams.s_d`, `ModelParams.hitS`, `ModelParams.sigmaSq`: model parameters, deterministic
  and stochastic basic reproduction numbers, stochastic susceptible threshold `s_d`, and
  stochastic herd immunity threshold `HITˢ = 1 - s_d`.
* `Papers.arxiv_2411_05369.invariantSimplex`, `interiorSimplex`,
  `Papers.arxiv_2411_05369.IsCoupledSIRSolution`: positive invariant state domain `S` and coupled
  three-component stochastic SIR-replicator Itô SDE solution predicate.
* `Papers.arxiv_2411_05369.equilibriumE₁`, `equilibriumE₁_def`,
  `Papers.arxiv_2411_05369.equilibriumE₂`, `equilibriumE₂_def`,
  `equilibriumE₃`, `equilibriumE₄`, `equilibriumE₅`, `x₃`, `x₅`, `region3₁`, `region3₂`,
  `region5₁`, `region5₂`: the five equilibria of the drift field and their parameter existence
  regions.
* `Papers.arxiv_2411_05369.timeAvg`, `IsASExponentiallyStableAtZero`,
  `IsASLogisticallyStableAtZero`, `IsASLogisticallyStableAtOne`: time-averaging operator and
  almost sure exponential and logistic stability regimes.

## Source correspondence

* `main_2.tex` (`arXiv:2411.05369`):
  * Section `\ref{Sec:Model}`, equation `\eqref{SIR}`: `ModelParams`, `sirDriftS`, `sirDriftI`,
    `sirDriftX`, `sirDiffS`, `sirDiffI`, `sirDiffX`, `IsCoupledSIRSolution`, `invariantSimplex`.
  * Section 3.1: `ModelParams.R₀`, `equilibriumE₁`, `equilibriumE₂`, `equilibriumE₃`, `x₃`,
    `region3₁`, `region3₂`, `equilibriumE₄`, `equilibriumE₅`, `x₅`, `region5₁`, `region5₂`.
  * Section 3.1.1: `timeAvg`, `IsASExponentiallyStableAtZero`, `IsASLogisticallyStableAtZero`,
    `IsASLogisticallyStableAtOne`, `ModelParams.R₀s`, `ModelParams.s_d`, `ModelParams.hitS`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2411_05369

/-- Parameters of the coupled stochastic SIR and parental vaccination replicator model
(`\eqref{SIR}` in `main_2.tex`). Here `μ > 0` is birth/death rate, `β > 0` is transmission rate,
`γ ≥ 0` is recovery rate, `κ > 0` is social learning rate, `ω` is vaccination cost, `δ` is peer
pressure, and `σ₁, σ₂, σ₃ ≥ 0` are noise amplitudes for transmission, vaccinators, and
non-vaccinators. -/
@[ext]
structure ModelParams where
  /-- Per capita birth and death rate `μ > 0`. -/
  μ : ℝ
  /-- Disease transmission rate `β > 0`. -/
  β : ℝ
  /-- Disease recovery rate `γ ≥ 0`. -/
  γ : ℝ
  /-- Social learning / replication rate `κ > 0`. -/
  κ : ℝ
  /-- Cost of vaccination `ω`. -/
  ω : ℝ
  /-- Social norm / group pressure coefficient `δ`. -/
  δ : ℝ
  /-- Volatility of disease transmission `σ₁ ≥ 0`. -/
  σ₁ : ℝ
  /-- Perceived utility volatility of vaccinators `σ₂ ≥ 0`. -/
  σ₂ : ℝ
  /-- Perceived utility volatility of non-vaccinators `σ₃ ≥ 0`. -/
  σ₃ : ℝ
  hμ : 0 < μ
  hβ : 0 < β
  hγ : 0 ≤ γ
  hκ : 0 < κ
  hσ₁ : 0 ≤ σ₁
  hσ₂ : 0 ≤ σ₂
  hσ₃ : 0 ≤ σ₃

namespace ModelParams

/-- Total utility noise variance `σ² = σ₂² + σ₃²`. -/
def sigmaSq (p : ModelParams) : ℝ :=
  p.σ₂ ^ 2 + p.σ₃ ^ 2

lemma sigmaSq_def (p : ModelParams) : p.sigmaSq = p.σ₂ ^ 2 + p.σ₃ ^ 2 := rfl

@[simp]
lemma sigmaSq_nonneg (p : ModelParams) : 0 ≤ p.sigmaSq := by
  unfold sigmaSq; positivity

/-- Deterministic basic reproduction number `R₀ = β / (μ + γ)`. -/
def R₀ (p : ModelParams) : ℝ :=
  p.β / (p.μ + p.γ)

lemma R₀_def (p : ModelParams) : p.R₀ = p.β / (p.μ + p.γ) := rfl

@[simp]
lemma R₀_pos (p : ModelParams) : 0 < p.R₀ := by
  unfold R₀; exact div_pos p.hβ (add_pos_of_pos_of_nonneg p.hμ p.hγ)

/-- Stochastic basic reproduction number `R₀^s = β / (μ + γ + σ₁² / 2)` (`\eqref{R0s}`). -/
def R₀s (p : ModelParams) : ℝ :=
  p.β / (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2)

lemma R₀s_def (p : ModelParams) :
    p.R₀s = p.β / (p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2) := rfl

@[simp]
lemma R₀s_pos (p : ModelParams) : 0 < p.R₀s := by
  unfold R₀s
  have hden : 0 < p.μ + p.γ + (1 / 2 : ℝ) * p.σ₁ ^ 2 := by
    have := p.hμ; have := p.hγ; positivity
  exact div_pos p.hβ hden

/-- Always `R₀^s ≤ R₀`. -/
lemma R₀s_le_R₀ (p : ModelParams) : p.R₀s ≤ p.R₀ := by
  unfold R₀s R₀
  refine div_le_div_of_nonneg_left p.hβ.le (add_pos_of_pos_of_nonneg p.hμ p.hγ) ?_
  linarith [sq_nonneg p.σ₁]

/-- Threshold susceptible level `s_d := (1 / R₀) * (2 / (1 + √(1 - 2 σ₁² / (β R₀))))` from
Theorem `\ref{thm24}`. -/
def s_d (p : ModelParams) : ℝ :=
  (1 / p.R₀) * (2 / (1 + Real.sqrt (1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀))))

lemma s_d_def (p : ModelParams) :
    p.s_d = (1 / p.R₀) * (2 / (1 + Real.sqrt (1 - 2 * p.σ₁ ^ 2 / (p.β * p.R₀)))) := rfl

/-- Stochastic herd immunity threshold `HIT^s = 1 - s_d`. -/
def hitS (p : ModelParams) : ℝ :=
  1 - p.s_d

lemma hitS_def (p : ModelParams) : p.hitS = 1 - p.s_d := rfl

/-- Drift of `S` in `\eqref{SIR}`: `μ(1 - x) - β S I - μ S`. -/
def sirDriftS (p : ModelParams) (s i x : ℝ) : ℝ :=
  p.μ * (1 - x) - p.β * s * i - p.μ * s

lemma sirDriftS_def (p : ModelParams) (s i x : ℝ) :
    p.sirDriftS s i x = p.μ * (1 - x) - p.β * s * i - p.μ * s := rfl

/-- Drift of `I` in `\eqref{SIR}`: `β S I - (μ + γ) I`. -/
def sirDriftI (p : ModelParams) (s i _x : ℝ) : ℝ :=
  p.β * s * i - (p.μ + p.γ) * i

lemma sirDriftI_def (p : ModelParams) (s i x : ℝ) :
    p.sirDriftI s i x = p.β * s * i - (p.μ + p.γ) * i := rfl

/-- Drift of `x` in `\eqref{SIR}`:
`κ x (1 - x) (-ω + I + δ (2x - 1) + κ (σ₃² - (σ₂² + σ₃²) x))`. -/
def sirDriftX (p : ModelParams) (_s i x : ℝ) : ℝ :=
  p.κ * x * (1 - x) *
    (-p.ω + i + p.δ * (2 * x - 1) + p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x))

lemma sirDriftX_def (p : ModelParams) (s i x : ℝ) :
    p.sirDriftX s i x = p.κ * x * (1 - x) *
      (-p.ω + i + p.δ * (2 * x - 1) + p.κ * (p.σ₃ ^ 2 - (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x)) := rfl

/-- Diffusion coefficient of `S` along `dW₁` in `\eqref{SIR}`: `-σ₁ S I`. -/
def sirDiffS (p : ModelParams) (s i _x : ℝ) : ℝ :=
  -p.σ₁ * s * i

lemma sirDiffS_def (p : ModelParams) (s i x : ℝ) :
    p.sirDiffS s i x = -p.σ₁ * s * i := rfl

/-- Diffusion coefficient of `I` along `dW₁` in `\eqref{SIR}`: `σ₁ S I`. -/
def sirDiffI (p : ModelParams) (s i _x : ℝ) : ℝ :=
  p.σ₁ * s * i

lemma sirDiffI_def (p : ModelParams) (s i x : ℝ) :
    p.sirDiffI s i x = p.σ₁ * s * i := rfl

/-- Diffusion coefficient of `x` along `dW₂` in `\eqref{SIR}`:
`κ √(σ₂² + σ₃²) x (1 - x)`. -/
def sirDiffX (p : ModelParams) (_s _i x : ℝ) : ℝ :=
  p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x * (1 - x)

lemma sirDiffX_def (p : ModelParams) (s i x : ℝ) :
    p.sirDiffX s i x = p.κ * Real.sqrt (p.σ₂ ^ 2 + p.σ₃ ^ 2) * x * (1 - x) := rfl

end ModelParams

/-- Positively invariant simplex `S = {(s, i, x) ∈ ℝ≥0³ : 0 ≤ s + i ≤ 1 ∧ 0 ≤ x ≤ 1}`. -/
def invariantSimplex : Set (ℝ × ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ q.1 + q.2.1 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ 1}

@[simp]
lemma mem_invariantSimplex_iff {s i x : ℝ} :
    (s, i, x) ∈ invariantSimplex ↔ 0 ≤ s ∧ 0 ≤ i ∧ s + i ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 :=
  Iff.rfl

/-- Strict interior of the invariant simplex where logarithms of `I`, `x`, and `1 - x` are
smooth. -/
def interiorSimplex : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ invariantSimplex ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 < 1}

@[simp]
lemma mem_interiorSimplex_iff {s i x : ℝ} :
    (s, i, x) ∈ interiorSimplex ↔
      (s, i, x) ∈ invariantSimplex ∧ 0 < i ∧ 0 < x ∧ x < 1 :=
  Iff.rfl

/-- Disease-free equilibrium `E₁ = (0, 0, 1)` (full vaccine uptake). -/
def equilibriumE₁ : ℝ × ℝ × ℝ := (0, 0, 1)

lemma equilibriumE₁_def : equilibriumE₁ = (0, 0, 1) := rfl

/-- Disease-free equilibrium `E₂ = (1, 0, 0)` (no vaccine uptake). -/
def equilibriumE₂ : ℝ × ℝ × ℝ := (1, 0, 0)

lemma equilibriumE₂_def : equilibriumE₂ = (1, 0, 0) := rfl

/-- Partial vaccination disease-free equilibrium fraction `x₃` (`\eqref{x3}`). -/
def x₃ (p : ModelParams) : ℝ :=
  (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) / (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ)

lemma x₃_def (p : ModelParams) :
    x₃ p = (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) / (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) := rfl

/-- Disease-free partial vaccination equilibrium `E₃ = (1 - x₃, 0, x₃)`. -/
def equilibriumE₃ (p : ModelParams) : ℝ × ℝ × ℝ :=
  (1 - x₃ p, 0, x₃ p)

lemma equilibriumE₃_def (p : ModelParams) :
    equilibriumE₃ p = (1 - x₃ p, 0, x₃ p) := rfl

/-- Existence region `R₃,₁` for `E₃`: `δ - κ σ₂² < ω < κ σ₃² - δ` with `δ, ω ≥ 0`. -/
def region3₁ (p : ModelParams) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 - p.κ * p.σ₂ ^ 2 < q.2 ∧ q.2 < p.κ * p.σ₃ ^ 2 - q.1}

@[simp]
lemma mem_region3₁_iff (p : ModelParams) {δ ω : ℝ} :
    (δ, ω) ∈ region3₁ p ↔
      0 ≤ δ ∧ 0 ≤ ω ∧ δ - p.κ * p.σ₂ ^ 2 < ω ∧ ω < p.κ * p.σ₃ ^ 2 - δ :=
  Iff.rfl

/-- Existence region `R₃,₂` for `E₃`: `κ σ₃² - δ < ω < δ - κ σ₂²` with `δ, ω ≥ 0`. -/
def region3₂ (p : ModelParams) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ p.κ * p.σ₃ ^ 2 - q.1 < q.2 ∧ q.2 < q.1 - p.κ * p.σ₂ ^ 2}

@[simp]
lemma mem_region3₂_iff (p : ModelParams) {δ ω : ℝ} :
    (δ, ω) ∈ region3₂ p ↔
      0 ≤ δ ∧ 0 ≤ ω ∧ p.κ * p.σ₃ ^ 2 - δ < ω ∧ ω < δ - p.κ * p.σ₂ ^ 2 :=
  Iff.rfl

/-- Endemic no-vaccine equilibrium `E₄ = (1/R₀, (μ/(μ+γ))(1 - 1/R₀), 0)`. -/
def equilibriumE₄ (p : ModelParams) : ℝ × ℝ × ℝ :=
  (1 / p.R₀, (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀), 0)

lemma equilibriumE₄_def (p : ModelParams) :
    equilibriumE₄ p = (1 / p.R₀, (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀), 0) := rfl

/-- Endemic partial-vaccination equilibrium fraction `x₅`. -/
def x₅ (p : ModelParams) : ℝ :=
  (p.μ * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) * (p.μ + p.γ)) /
    (p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * (p.μ + p.γ))

lemma x₅_def (p : ModelParams) :
    x₅ p = (p.μ * (1 - 1 / p.R₀) + (p.κ * p.σ₃ ^ 2 - p.δ - p.ω) * (p.μ + p.γ)) /
      (p.μ + (p.κ * p.σ₂ ^ 2 + p.κ * p.σ₃ ^ 2 - 2 * p.δ) * (p.μ + p.γ)) := rfl

/-- Endemic partial-vaccination equilibrium `E₅ = (1/R₀, (μ/(μ+γ))(1 - 1/R₀ - x₅), x₅)`. -/
def equilibriumE₅ (p : ModelParams) : ℝ × ℝ × ℝ :=
  (1 / p.R₀, (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀ - x₅ p), x₅ p)

lemma equilibriumE₅_def (p : ModelParams) :
    equilibriumE₅ p = (1 / p.R₀, (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀ - x₅ p), x₅ p) := rfl

/-- Existence region `R₅,₁` for `E₅`. -/
def region5₁ (p : ModelParams) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
    -p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) + q.1 * (1 - 2 / p.R₀) < q.2 ∧
    q.2 < -q.1 + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) + p.κ * p.σ₃ ^ 2}

@[simp]
lemma mem_region5₁_iff (p : ModelParams) {δ ω : ℝ} :
    (δ, ω) ∈ region5₁ p ↔ 0 ≤ δ ∧ 0 ≤ ω ∧
      -p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) + δ * (1 - 2 / p.R₀) < ω ∧
      ω < -δ + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) + p.κ * p.σ₃ ^ 2 :=
  Iff.rfl

/-- Existence region `R₅,₂` for `E₅`. -/
def region5₂ (p : ModelParams) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
    -q.1 + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) + p.κ * p.σ₃ ^ 2 < q.2 ∧
    q.2 < -p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) + q.1 * (1 - 2 / p.R₀)}

@[simp]
lemma mem_region5₂_iff (p : ModelParams) {δ ω : ℝ} :
    (δ, ω) ∈ region5₂ p ↔ 0 ≤ δ ∧ 0 ≤ ω ∧
      -δ + (p.μ / (p.μ + p.γ)) * (1 - 1 / p.R₀) + p.κ * p.σ₃ ^ 2 < ω ∧
      ω < -p.κ * p.σ₂ ^ 2 + (1 / p.R₀) * p.κ * (p.σ₂ ^ 2 + p.σ₃ ^ 2) + δ * (1 - 2 / p.R₀) :=
  Iff.rfl

/-- Temporal mean `Ȳ(T) = (1/T) ∫₀^T Y(t) dt`. -/
def timeAvg (Y : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, Y t

lemma timeAvg_def (Y : ℝ → ℝ) (T : ℝ) :
    timeAvg Y T = (1 / T) * ∫ t in (0 : ℝ)..T, Y t := rfl

/-- Almost sure exponential stability at equilibrium `y = 0` for a nonnegative process `Y(t)`:
`∃ c > 0, ∀ᵐ ω ∂P, limsup_{t → ∞} log(Y(t, ω)) / t ≤ -c` (Definition in Section 3.1.1). -/
def IsASExponentiallyStableAtZero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
    Filter.limsup (fun t : ℝ≥0 ↦ ((Real.log (Y t ω) / (t : ℝ) : ℝ) : EReal)) atTop ≤ (-c : EReal)

lemma isASExponentiallyStableAtZero_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) :
    IsASExponentiallyStableAtZero P Y ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
        Filter.limsup (fun t : ℝ≥0 ↦ ((Real.log (Y t ω) / (t : ℝ) : ℝ) : EReal)) atTop ≤
          (-c : EReal) :=
  Iff.rfl

/-- Almost sure logistic stability at `y = 0` for a `[0, 1]`-valued process `Y(t)`:
`∃ c > 0, ∀ᵐ ω ∂P, lim_{t → ∞} log(Y(t, ω) / (1 - Y(t, ω))) / t = -c`
(Definition in Section 3.1.1, case `y = 0`). -/
def IsASLogisticallyStableAtZero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
    Tendsto (fun t : ℝ≥0 ↦ Real.log (Y t ω / (1 - Y t ω)) / (t : ℝ)) atTop (𝓝 (-c))

lemma isASLogisticallyStableAtZero_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) :
    IsASLogisticallyStableAtZero P Y ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
        Tendsto (fun t : ℝ≥0 ↦ Real.log (Y t ω / (1 - Y t ω)) / (t : ℝ)) atTop (𝓝 (-c)) :=
  Iff.rfl

/-- Almost sure logistic stability at `y = 1` for a `[0, 1]`-valued process `Y(t)`:
`∃ c > 0, ∀ᵐ ω ∂P, lim_{t → ∞} log(Y(t, ω) / (1 - Y(t, ω))) / t = c`
(Definition in Section 3.1.1, case `y = 1`). -/
def IsASLogisticallyStableAtOne {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
    Tendsto (fun t : ℝ≥0 ↦ Real.log (Y t ω / (1 - Y t ω)) / (t : ℝ)) atTop (𝓝 c)

lemma isASLogisticallyStableAtOne_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) :
    IsASLogisticallyStableAtOne P Y ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P,
        Tendsto (fun t : ℝ≥0 ↦ Real.log (Y t ω / (1 - Y t ω)) / (t : ℝ)) atTop (𝓝 c) :=
  Iff.rfl

/-- A strong solution `(S, I, x)` to the coupled stochastic SIR-vaccination replicator SDE
`\eqref{SIR}` on a filtered probability space `(Ω, ℱ, P)` driven by continuous filtered Brownian
motions `W₁` and `W₂`. -/
structure IsCoupledSIRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W₁ W₂ : ℝ≥0 → Ω → ℝ)
    (p : ModelParams) (S I x : ℝ≥0 → Ω → ℝ) : Prop where
  hW₁ : IsFilteredPreBrownianReal ℱ W₁ P
  hW₂ : IsFilteredPreBrownianReal ℱ W₂ P
  hW₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω)
  hW₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω)
  hS_ito : IsItoProcess ℱ W₁ P S
    (fun t ω ↦ p.sirDriftS (S t ω) (I t ω) (x t ω))
    (fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω))
  hI_ito : IsItoProcess ℱ W₁ P I
    (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω))
    (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω))
  hx_ito : IsItoProcess ℱ W₂ P x
    (fun t ω ↦ p.sirDriftX (S t ω) (I t ω) (x t ω))
    (fun t ω ↦ p.sirDiffX (S t ω) (I t ω) (x t ω))
  ae_in_simplex : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ invariantSimplex

lemma isCoupledSIRSolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ}
    {p : ModelParams} {S I x : ℝ≥0 → Ω → ℝ} :
    IsCoupledSIRSolution ℱ P W₁ W₂ p S I x ↔
      IsFilteredPreBrownianReal ℱ W₁ P ∧ IsFilteredPreBrownianReal ℱ W₂ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W₁ t ω)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W₂ t ω)) ∧
      IsItoProcess ℱ W₁ P S
        (fun t ω ↦ p.sirDriftS (S t ω) (I t ω) (x t ω))
        (fun t ω ↦ p.sirDiffS (S t ω) (I t ω) (x t ω)) ∧
      IsItoProcess ℱ W₁ P I
        (fun t ω ↦ p.sirDriftI (S t ω) (I t ω) (x t ω))
        (fun t ω ↦ p.sirDiffI (S t ω) (I t ω) (x t ω)) ∧
      IsItoProcess ℱ W₂ P x
        (fun t ω ↦ p.sirDriftX (S t ω) (I t ω) (x t ω))
        (fun t ω ↦ p.sirDiffX (S t ω) (I t ω) (x t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, x t ω) ∈ invariantSimplex) := by
  refine ⟨fun h ↦ ⟨h.hW₁, h.hW₂, h.hW₁_cont, h.hW₂_cont, h.hS_ito, h.hI_ito, h.hx_ito,
    h.ae_in_simplex⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

end Papers.arxiv_2411_05369
