module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.Integration

/-!
# The 1P-ZOFL Algorithm, Wireless Channel Model, and Standing Assumptions

This module formalizes the federated optimization problem, the one-point zero-order stochastic
federated learning algorithm (`1P-ZOFL`), the DSB-SC baseband wireless channel demodulation
identity, the five standing assumptions, and the concrete perturbation and step-size examples.

## Main definitions

* `Papers.arxiv_2401_17460.expectedLocalLoss`, `Papers.arxiv_2401_17460.globalObjective`:
  local expected loss $F_i(\theta) = \mathbb{E}_{S_i \sim D_i}[f_i(\theta, S_i)]$ and global
  sum objective $F(\theta) = \sum_{i=1}^N F_i(\theta)$.
* `Papers.arxiv_2401_17460.perturbedModel`, `Papers.arxiv_2401_17460.gradientEstimate`,
  `Papers.arxiv_2401_17460.zoflIterate`: the two-step wireless 1P-ZOFL round and iterate
  update $\theta_{k+1} = \theta_k - \alpha_k g_k$.
* `Papers.arxiv_2401_17460.NoiseAssumption`, `Papers.arxiv_2401_17460.PerturbationAssumption`,
  `Papers.arxiv_2401_17460.LocalLossAssumption`,
  `Papers.arxiv_2401_17460.ObjectiveSmoothnessAssumption`,
  `Papers.arxiv_2401_17460.StepSizeAssumption`,
  `Papers.arxiv_2401_17460.ChannelModelAssumption`,
  `Papers.arxiv_2401_17460.RoundIndependenceAssumption`: the standing assumptions of the paper.

## Main results

* `Papers.arxiv_2401_17460.dsbSc_modulation_demodulation`: trigonometric demodulation identity
  extracting the real baseband channel gain $h(t) = \sum_i a_i \cos(\varphi_i(t))$.
* `Papers.arxiv_2401_17460.rademacher_perturbation_valid`: verification that i.i.d. Rademacher
  perturbations $\pm 1/\sqrt{d}$ satisfy the perturbation assumptions with $\beta_1 = 1/d$ and
  $\beta_2 = 1$.
* `Papers.arxiv_2401_17460.powerLaw_stepSizes_valid`: verification that power-law step sizes
  $\alpha_k = \alpha_0 (1+k)^{-\upsilon_1}$ and $\gamma_k = \gamma_0 (1+k)^{-\upsilon_2}$
  satisfy the summability and divergence conditions.

## Source correspondence

Formalizes Section I, Section II-A,
Section II-B, Section III, and Appendix A
(`arXiv:2401.17460v3` — Appendix A `\label{channelmodel}`, eqs. `(5)`–`(7)`
`\label{received}`, `\label{received3}` in
`1PZOFL.tex`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2401_17460

/-! ### Objectives and Normalized Losses -/

section Objectives

variable {N d : ℕ} {S : Type*}

/-- Expected local objective function $F_i(\theta) = \mathbb{E}_{S_i \sim D_i}[f_i(\theta, S_i)]$
at device $i$. -/
noncomputable def expectedLocalLoss [MeasurableSpace S]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ)
    (D : Fin N → Measure S) (i : Fin N) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s, f i θ s ∂(D i)

/-- Unfolding lemma for `expectedLocalLoss`. -/
theorem expectedLocalLoss_def [MeasurableSpace S]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ)
    (D : Fin N → Measure S) (i : Fin N) (θ : EuclideanSpace ℝ (Fin d)) :
    expectedLocalLoss f D i θ = ∫ s, f i θ s ∂(D i) := rfl

/-- Global federated objective function $F(\theta) = \sum_{i=1}^N F_i(\theta)$. -/
noncomputable def globalObjective (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, Fᵢ i θ

/-- Evaluation lemma for `globalObjective`. -/
@[simp] theorem globalObjective_apply (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    globalObjective Fᵢ θ = ∑ i : Fin N, Fᵢ i θ := rfl

/-- Channel-normalized stochastic loss $\tilde{f}_i(\theta, s) = f_i(\theta, s) / \sigma_h^2$. -/
noncomputable def normalizedLoss (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (i : Fin N) (θ : EuclideanSpace ℝ (Fin d)) (s : S) : ℝ :=
  f i θ s / σ_h ^ 2

/-- Evaluation lemma for `normalizedLoss`. -/
@[simp] theorem normalizedLoss_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (i : Fin N) (θ : EuclideanSpace ℝ (Fin d)) (s : S) :
    normalizedLoss f σ_h i θ s = f i θ s / σ_h ^ 2 := rfl

/-- Channel-normalized expected local loss $\tilde{F}_i(\theta) = F_i(\theta) / \sigma_h^2$. -/
noncomputable def normalizedLocalLoss (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (σ_h : ℝ)
    (i : Fin N) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Fᵢ i θ / σ_h ^ 2

/-- Evaluation lemma for `normalizedLocalLoss`. -/
@[simp] theorem normalizedLocalLoss_apply (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (σ_h : ℝ)
    (i : Fin N) (θ : EuclideanSpace ℝ (Fin d)) :
    normalizedLocalLoss Fᵢ σ_h i θ = Fᵢ i θ / σ_h ^ 2 := rfl

end Objectives

/-! ### 1P-ZOFL Algorithm, Gradient Estimator, and Algorithmic Constants -/

section AlgorithmDefs

variable {N d : ℕ} {S Ω : Type*}

/-- First uplink received scalar sum $\sum_{j=1}^N \big(\frac{h_{j,2k}}{\sigma_h^2} + n_{j,2k}\big)$
at round $k$. -/
noncomputable def uplinkOneSignal (σ_h : ℝ) (h n : Fin N → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin N, (h j (2 * k) ω / σ_h ^ 2 + n j (2 * k) ω)

/-- Evaluation lemma for `uplinkOneSignal`. -/
@[simp] theorem uplinkOneSignal_apply (σ_h : ℝ) (h n : Fin N → ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    uplinkOneSignal σ_h h n k ω =
      ∑ j : Fin N, (h j (2 * k) ω / σ_h ^ 2 + n j (2 * k) ω) := rfl

/-- Server-broadcast perturbed model
$\theta_k' = \theta_k + \gamma_k \Phi_k \sum_{j=1}^N (h_{j,2k} / \sigma_h^2 + n_{j,2k})$
at round $k$. -/
noncomputable def perturbedModel (σ_h : ℝ) (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  θ k ω + (γ k * uplinkOneSignal σ_h h n k ω) • Φ k ω

/-- Evaluation lemma for `perturbedModel`. -/
@[simp] theorem perturbedModel_apply (σ_h : ℝ) (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    perturbedModel σ_h γ h n Φ θ k ω =
      θ k ω + (γ k * uplinkOneSignal σ_h h n k ω) • Φ k ω := rfl

/-- Second uplink received scalar sum
$\sum_{i=1}^N \big(h_{i,2k+1}\tilde{f}_i(\theta_k', S_{i,2k+1}) + n_{i,2k+1}\big)$ at round $k$. -/
noncomputable def uplinkTwoSignal (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin N,
    (h i (2 * k + 1) ω *
        normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ θ k ω) (sData i (2 * k + 1) ω) +
      n i (2 * k + 1) ω)

/-- Evaluation lemma for `uplinkTwoSignal`. -/
@[simp] theorem uplinkTwoSignal_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    uplinkTwoSignal f σ_h γ h n sData Φ θ k ω =
      ∑ i : Fin N,
        (h i (2 * k + 1) ω *
            normalizedLoss f σ_h i (perturbedModel σ_h γ h n Φ θ k ω) (sData i (2 * k + 1) ω) +
          n i (2 * k + 1) ω) := rfl

/-- One-point zero-order wireless gradient estimator
$g_k = \Phi_k \sum_{i=1}^N \big(h_{i,2k+1}\tilde{f}_i(\theta_k', S_{i,2k+1}) + n_{i,2k+1}\big)$. -/
noncomputable def gradientEstimate (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  uplinkTwoSignal f σ_h γ h n sData Φ θ k ω • Φ k ω

/-- Evaluation lemma for `gradientEstimate`. -/
@[simp] theorem gradientEstimate_apply (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    gradientEstimate f σ_h γ h n sData Φ θ k ω =
      uplinkTwoSignal f σ_h γ h n sData Φ θ k ω • Φ k ω := rfl

/-- Predicate stating that `θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)` evolves according to the
1P-ZOFL update rule $\theta_{k+1} = \theta_k - \alpha_k g_k$ from initial iterate `θ₀`. -/
def IsZoflIterate (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (α γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  θ 0 = θ₀ ∧
    ∀ k : ℕ, ∀ ω : Ω, θ (k + 1) ω = θ k ω - α k • gradientEstimate f σ_h γ h n sData Φ θ k ω

/-- Explicit recursive construction of the 1P-ZOFL iterate sequence
$\theta_{k+1} = \theta_k - \alpha_k g_k$. -/
noncomputable def zoflIterate (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (α γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
  Nat.rec θ₀ fun k prev ω ↦
    prev ω - α k • gradientEstimate f σ_h γ h n sData Φ (fun _ ↦ prev) k ω

/-- `zoflIterate` satisfies `IsZoflIterate`. -/
theorem zoflIterate_isZoflIterate (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ) (σ_h : ℝ)
    (α γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsZoflIterate f σ_h α γ h n sData Φ θ₀ (zoflIterate f σ_h α γ h n sData Φ θ₀) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Suboptimality gap $\delta_k(\omega) = F(\theta_k(\omega)) - F(\theta^*)$. -/
noncomputable def suboptimalityGap (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : ℝ :=
  F (θ k ω) - F θStar

/-- Evaluation lemma for `suboptimalityGap`. -/
@[simp] theorem suboptimalityGap_apply (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    suboptimalityGap F θ θStar k ω = F (θ k ω) - F θStar := rfl

/-- Effective gradient-estimator scaling constant $c_1 = \beta_1 \frac{K_{hh}}{\sigma_h^4}$. -/
noncomputable def estimatorScale (β₁ K_hh σ_h : ℝ) : ℝ :=
  β₁ * (K_hh / σ_h ^ 4)

/-- Unfolding lemma for `estimatorScale`. -/
theorem estimatorScale_def (β₁ K_hh σ_h : ℝ) :
    estimatorScale β₁ K_hh σ_h = β₁ * (K_hh / σ_h ^ 4) := rfl

/-- Second-moment upper bound constant
$c_2 = \beta_2^2 N \big(\frac{N C^2}{\sigma_h^2} + \sigma_n^2\big)$ on the gradient estimator. -/
noncomputable def gradNormSqBound (N : ℕ) (β₂ C σ_h σ_n : ℝ) : ℝ :=
  β₂ ^ 2 * (N : ℝ) * ((N : ℝ) * C ^ 2 / σ_h ^ 2 + σ_n ^ 2)

/-- Unfolding lemma for `gradNormSqBound`. -/
theorem gradNormSqBound_def (N : ℕ) (β₂ C σ_h σ_n : ℝ) :
    gradNormSqBound N β₂ C σ_h σ_n =
      β₂ ^ 2 * (N : ℝ) * ((N : ℝ) * C ^ 2 / σ_h ^ 2 + σ_n ^ 2) := rfl

/-- Bias-norm proportionality constant
$c_3 = \frac{2 N^2 \beta_3 \beta_2^3 \sigma_h^3}{\beta_1 K_{hh}} \sqrt{\frac{2}{\pi}}
\big[(2 K_{hh} + \sqrt{\sigma_h^4 - K_{hh}^2}) + (N - 1)\sigma_h^2 + N\sigma_n^2\big]$. -/
noncomputable def biasNormConst (N : ℕ) (β₁ β₂ β₃ K_hh σ_h σ_n : ℝ) : ℝ :=
  (2 * (N : ℝ) ^ 2 * β₃ * β₂ ^ 3 * σ_h ^ 3 / (β₁ * K_hh)) * Real.sqrt (2 / Real.pi) *
    ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) + ((N : ℝ) - 1) * σ_h ^ 2 + (N : ℝ) * σ_n ^ 2)

/-- Unfolding lemma for `biasNormConst`. -/
theorem biasNormConst_def (N : ℕ) (β₁ β₂ β₃ K_hh σ_h σ_n : ℝ) :
    biasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n =
      (2 * (N : ℝ) ^ 2 * β₃ * β₂ ^ 3 * σ_h ^ 3 / (β₁ * K_hh)) * Real.sqrt (2 / Real.pi) *
        ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) +
          ((N : ℝ) - 1) * σ_h ^ 2 + (N : ℝ) * σ_n ^ 2) := rfl

end AlgorithmDefs

/-! ### Stochastic Error, Bias, and Standing Assumptions -/

section Assumptions

variable {N d : ℕ} {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}

/-- Stochastic gradient noise $e_k = g_k - \mathbb{E}[g_k \mid \mathcal{F}_k]$. -/
noncomputable def stochasticError (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  g k ω - (P[g k | ℱ k]) ω

/-- Evaluation lemma for `stochasticError`. -/
@[simp] theorem stochasticError_apply (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    stochasticError P ℱ g k ω = g k ω - (P[g k | ℱ k]) ω := rfl

/-- Second-order Taylor residual
$r_{i,k}(\omega) = \tilde{F}_i(\theta_k'(\omega)) - \tilde{F}_i(\theta_k(\omega)) -
\langle \nabla \tilde{F}_i(\theta_k(\omega)), \theta_k'(\omega) - \theta_k(\omega)\rangle$. -/
noncomputable def taylorRemainder (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (σ_h : ℝ)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  let θ' := perturbedModel σ_h γ h n Φ θ k ω
  normalizedLocalLoss Fᵢ σ_h i θ' - normalizedLocalLoss Fᵢ σ_h i (θ k ω) -
    ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) (θ k ω), θ' - θ k ω⟫_ℝ

/-- Unfolding lemma for `taylorRemainder`. -/
theorem taylorRemainder_def (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (σ_h : ℝ)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin N) (k : ℕ) (ω : Ω) :
    taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω =
      normalizedLocalLoss Fᵢ σ_h i (perturbedModel σ_h γ h n Φ θ k ω) -
        normalizedLocalLoss Fᵢ σ_h i (θ k ω) -
        ⟪gradient (normalizedLocalLoss Fᵢ σ_h i) (θ k ω),
          perturbedModel σ_h γ h n Φ θ k ω - θ k ω⟫_ℝ := rfl

/-- Bias vector $b_k(\omega)$ satisfying
$\mathbb{E}[g_k \mid \mathcal{F}_k] = c_1 \gamma_k (\nabla F(\theta_k) + b_k)$. -/
noncomputable def estimatorBias (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (β₁ K_hh σ_h : ℝ)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (σ_h ^ 4 / (β₁ * K_hh * γ k)) •
    (P[fun ω' ↦
        (∑ i : Fin N, h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') • Φ k ω' |
      ℱ k]) ω

/-- Unfolding lemma for `estimatorBias`. -/
theorem estimatorBias_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (β₁ K_hh σ_h : ℝ)
    (γ : ℕ → ℝ) (h n : Fin N → ℕ → Ω → ℝ) (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω =
      (σ_h ^ 4 / (β₁ * K_hh * γ k)) •
        (P[fun ω' ↦
            (∑ i : Fin N, h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') •
              Φ k ω' |
          ℱ k]) ω := rfl

/-- **Assumption 1**: The additive uplink noises $n_{i,t}$ are measurable,
square-integrable, zero-mean, mutually independent across devices and timeslots, and have
constant variance $\sigma_n^2 \ge 0$. -/
def NoiseAssumption (P : Measure Ω) (n : Fin N → ℕ → Ω → ℝ) (σ_n : ℝ) : Prop :=
  0 ≤ σ_n ∧
    (∀ i t, Measurable (n i t)) ∧
    (∀ i t, MemLp (n i t) 2 P) ∧
    (∀ i t, ∫ ω, n i t ω ∂P = 0) ∧
    (∀ i t, ∫ ω, (n i t ω) ^ 2 ∂P = σ_n ^ 2) ∧
    iIndepFun (fun p : Fin N × ℕ ↦ n p.1 p.2) P

/-- **Assumption 2**: At each round $k$, the server perturbation vector
$\Phi_k = (\phi_k^1, \dots, \phi_k^d)^T$ has uncorrelated coordinates with second moment
$\beta_1 > 0$ and Euclidean norm $\|\Phi_k(\omega)\| \le \beta_2$ ($\beta_2 > 0$). -/
def PerturbationAssumption (P : Measure Ω) (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ : ℝ) : Prop :=
  0 < β₁ ∧ 0 < β₂ ∧
    (∀ k, Measurable (Φ k)) ∧
    (∀ k ω, ‖Φ k ω‖ ≤ β₂) ∧
    (∀ k (j₁ j₂ : Fin d), j₁ ≠ j₂ → ∫ ω, Φ k ω j₁ * Φ k ω j₂ ∂P = 0) ∧
    (∀ k (j : Fin d), ∫ ω, (Φ k ω j) ^ 2 ∂P = β₁)

/-- **Assumption 3**: Each local stochastic loss
$\theta \mapsto f_i(\theta, s)$ is measurable, Lipschitz continuous with constant $L_{S_i}(s)$, and
uniformly bounded in magnitude by $C > 0$, with
$F_i(\theta) = \mathbb{E}_{S_i \sim D_i}[f_i(\theta, S_i)]$. -/
def LocalLossAssumption (f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ)
    (D : Fin N → Measure S) (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) : Prop :=
  0 < C ∧
    (∀ i, IsProbabilityMeasure (D i)) ∧
    (∀ i, Measurable (Function.uncurry (f i))) ∧
    (∀ i θ s, |f i θ s| ≤ C) ∧
    (∀ i s, ∃ L_s : ℝ≥0, LipschitzWith L_s (fun θ ↦ f i θ s)) ∧
    (∀ i θ, Fᵢ i θ = expectedLocalLoss f D i θ)

/-- **Assumption 4** (`\label{objective_fct}`, together with Section III minimizer existence):
Each expected local objective $F_i$ is $C^2$ with Hessian operator norm bounded by $\beta_3 > 0$,
and $F = \sum_{i=1}^N F_i$ attains its global minimum at $\theta^* \in \mathbb{R}^d$. -/
def ObjectiveSmoothnessAssumption (Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (θStar : EuclideanSpace ℝ (Fin d)) (β₃ : ℝ) : Prop :=
  0 < β₃ ∧
    (∀ θ, F θ = globalObjective Fᵢ θ) ∧
    (∀ i, ContDiff ℝ 2 (Fᵢ i)) ∧
    (∀ i θ, ‖fderiv ℝ (gradient (Fᵢ i)) θ‖ ≤ β₃) ∧
    IsMinOn F univ θStar

/-- **Assumption 5**: The positive step sizes $\alpha_k, \gamma_k$ vanish
as $k \to \infty$ while $\sum_{k=0}^\infty \alpha_k \gamma_k = \infty$,
$\sum_{k=0}^\infty \alpha_k \gamma_k^3 < \infty$, and $\sum_{k=0}^\infty \alpha_k^2 < \infty$. -/
def StepSizeAssumption (α γ : ℕ → ℝ) : Prop :=
  (∀ k, 0 < α k) ∧
    (∀ k, 0 < γ k) ∧
    Tendsto α atTop (nhds 0) ∧
    Tendsto γ atTop (nhds 0) ∧
    ¬ Summable (fun k ↦ α k * γ k) ∧
    Summable (fun k ↦ α k * γ k ^ 3) ∧
    Summable (fun k ↦ α k ^ 2)

/-- Bivariate centered Gaussian law on $\mathbb{R} \times \mathbb{R}$ with marginal variance
$\sigma_h^2$ and autocovariance $K_{hh}$ (correlation $\varrho = K_{hh}/\sigma_h^2$), realized as
the pushforward of two independent $\mathcal{N}(0, \sigma_h^2)$ variables $(X, Z)$ under
$(x, z) \mapsto (x, \varrho x + \sqrt{1 - \varrho^2}\,z)$ (Appendix A & Appendix B.3). -/
noncomputable def correlatedGaussianLaw (σ_h K_hh : ℝ) : Measure (ℝ × ℝ) :=
  let ρ : ℝ := K_hh / σ_h ^ 2
  let g : Measure ℝ := gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩
  (g.prod g).map fun p ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)

/-- Unfolding lemma for `correlatedGaussianLaw`. -/
theorem correlatedGaussianLaw_def (σ_h K_hh : ℝ) :
    correlatedGaussianLaw σ_h K_hh =
      ((gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩).prod
        (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩)).map
        fun p ↦ (p.1, (K_hh / σ_h ^ 2) * p.1 + Real.sqrt (1 - (K_hh / σ_h ^ 2) ^ 2) * p.2) :=
  rfl

/-- Standing wireless Gaussian channel model (Section II-A, Appendix A `\label{channelmodel}`,
and Appendix B.3 `\label{bias-norm}`): for each device $i$ and round $k$, the consecutive real
baseband channel realizations $(h_{i,2k}, h_{i,2k+1})$ follow the bivariate centered Gaussian law
`correlatedGaussianLaw σ_h K_hh` with variance $\sigma_h^2 > 0$ and autocovariance
$K_{hh} \in (0, \sigma_h^2]$, and channels are independent across distinct devices. -/
def ChannelModelAssumption (P : Measure Ω) (h : Fin N → ℕ → Ω → ℝ)
    (σ_h K_hh : ℝ) : Prop :=
  0 < σ_h ∧ 0 < K_hh ∧ K_hh ≤ σ_h ^ 2 ∧
    (∀ i t, Measurable (h i t)) ∧
    (∀ i k, Measure.map (fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) P =
      correlatedGaussianLaw σ_h K_hh) ∧
    (∀ i j k, i ≠ j →
      IndepFun (fun ω ↦ (h i (2 * k) ω, h i (2 * k + 1) ω))
        (fun ω ↦ (h j (2 * k) ω, h j (2 * k + 1) ω)) P)

/-- Filtration and round-innovation independence structure: $\theta_0$ is
$\mathcal{F}_0$-measurable, each round-$k$ innovation tuple
$(h_{\cdot,2k}, h_{\cdot,2k+1}, n_{\cdot,2k}, n_{\cdot,2k+1}, \Phi_k, S_{\cdot,2k+1})$
is $\mathcal{F}_{k+1}$-measurable and independent of $\mathcal{F}_k$, the four within-round
families $(h_{\cdot,2k}, h_{\cdot,2k+1})$, $(n_{\cdot,2k}, n_{\cdot,2k+1})$, $\Phi_k$, and
$S_{\cdot,2k+1}$ are mutually independent, and $S_{i,2k+1}$ has distribution $D_i$. -/
def RoundIndependenceAssumption (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (D : Fin N → Measure S) (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  StronglyMeasurable[ℱ 0] θ₀ ∧
    (∀ i t, Measurable (sData i t)) ∧
    (∀ i k, Measure.map (sData i (2 * k + 1)) P = D i) ∧
    (∀ k i, Measurable[ℱ (k + 1)] (h i (2 * k))) ∧
    (∀ k i, Measurable[ℱ (k + 1)] (h i (2 * k + 1))) ∧
    (∀ k i, Measurable[ℱ (k + 1)] (n i (2 * k))) ∧
    (∀ k i, Measurable[ℱ (k + 1)] (n i (2 * k + 1))) ∧
    (∀ k i, Measurable[ℱ (k + 1)] (sData i (2 * k + 1))) ∧
    (∀ k, Measurable[ℱ (k + 1)] (Φ k)) ∧
    (∀ k, Indep
      (MeasurableSpace.comap
        (fun ω ↦ (fun i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω),
          fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
          Φ k ω, fun i ↦ sData i (2 * k + 1) ω))
        inferInstance)
      (ℱ k) P) ∧
    (∀ k, IndepFun (fun ω i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω))
      (fun ω ↦ (fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
        Φ k ω, fun i ↦ sData i (2 * k + 1) ω)) P) ∧
    (∀ k, IndepFun (fun ω i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω))
      (fun ω ↦ (Φ k ω, fun i ↦ sData i (2 * k + 1) ω)) P) ∧
    (∀ k, IndepFun (Φ k) (fun ω i ↦ sData i (2 * k + 1) ω) P) ∧
    (∀ k, iIndepFun (fun i ω ↦ sData i (2 * k + 1) ω) P)

end Assumptions

/-! ### Channel Model Identity and Concrete Perturbation / Step-Size Examples -/

section ExamplesAndChannel

/-- **Appendix A (`\label{channelmodel}`, eqs. `(5)`–`(7)`)**: DSB-SC modulation and coherent
demodulation trigonometric identity: multiplying the multipath modulated signal
$z = \sqrt{2}\sum_{i \in I} a_i x \cos(2\pi f_c t + \varphi_i) + w$ by $\sqrt{2}\cos(2\pi f_c t)$
produces the baseband in-phase component $x \sum_{i \in I} a_i \cos(\varphi_i)$ plus
double-frequency terms at $4\pi f_c t$ and demodulated noise $\sqrt{2} w \cos(2\pi f_c t)$. -/
theorem dsbSc_modulation_demodulation {ι : Type*} (I : Finset ι)
    (a φ : ι → ℝ) (x w f_c t : ℝ) :
    (Real.sqrt 2 * (∑ i ∈ I, a i * x * Real.cos (2 * Real.pi * f_c * t + φ i)) + w) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * f_c * t)) =
      x * ∑ i ∈ I, a i * Real.cos (φ i) * (1 + Real.cos (4 * Real.pi * f_c * t)) -
        x * ∑ i ∈ I, a i * Real.sin (φ i) * Real.sin (4 * Real.pi * f_c * t) +
        Real.sqrt 2 * w * Real.cos (2 * Real.pi * f_c * t) := by
  have hcos : ∀ i ∈ I,
      2 * Real.cos (2 * Real.pi * f_c * t + φ i) * Real.cos (2 * Real.pi * f_c * t) =
        Real.cos (φ i) * (1 + Real.cos (4 * Real.pi * f_c * t)) -
          Real.sin (φ i) * Real.sin (4 * Real.pi * f_c * t) := by
    intro i _
    have h1 := Real.cos_add (2 * Real.pi * f_c * t) (φ i)
    have h2 := Real.cos_two_mul (2 * Real.pi * f_c * t)
    have h3 := Real.sin_two_mul (2 * Real.pi * f_c * t)
    have h4 : 2 * (2 * Real.pi * f_c * t) = 4 * Real.pi * f_c * t := by ring
    rw [h4] at h2 h3
    rw [h1, h2, h3]
    ring
  have hsig :
      (Real.sqrt 2 * ∑ i ∈ I, a i * x * Real.cos (2 * Real.pi * f_c * t + φ i)) *
          (Real.sqrt 2 * Real.cos (2 * Real.pi * f_c * t)) =
        x * ∑ i ∈ I, a i * Real.cos (φ i) * (1 + Real.cos (4 * Real.pi * f_c * t)) -
          x * ∑ i ∈ I, a i * Real.sin (φ i) * Real.sin (4 * Real.pi * f_c * t) := by
    calc
      (Real.sqrt 2 * ∑ i ∈ I, a i * x * Real.cos (2 * Real.pi * f_c * t + φ i)) *
            (Real.sqrt 2 * Real.cos (2 * Real.pi * f_c * t))
        = (Real.sqrt 2 * Real.sqrt 2) *
            ((∑ i ∈ I, a i * x * Real.cos (2 * Real.pi * f_c * t + φ i)) *
              Real.cos (2 * Real.pi * f_c * t)) := by ring
      _ = 2 * ∑ i ∈ I, a i * x *
            (Real.cos (2 * Real.pi * f_c * t + φ i) * Real.cos (2 * Real.pi * f_c * t)) := by
          rw [Real.mul_self_sqrt (by norm_num), Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ I, a i * x *
            (2 * Real.cos (2 * Real.pi * f_c * t + φ i) * Real.cos (2 * Real.pi * f_c * t)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ I, a i * x *
            (Real.cos (φ i) * (1 + Real.cos (4 * Real.pi * f_c * t)) -
              Real.sin (φ i) * Real.sin (4 * Real.pi * f_c * t)) := by
          refine Finset.sum_congr rfl fun i hi ↦ by rw [hcos i hi]
      _ = x * ∑ i ∈ I, a i * Real.cos (φ i) * (1 + Real.cos (4 * Real.pi * f_c * t)) -
            x * ∑ i ∈ I, a i * Real.sin (φ i) * Real.sin (4 * Real.pi * f_c * t) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [add_mul, hsig]
  ring

/-- **Example 1**: If each perturbation vector $\Phi_k \in \mathbb{R}^d$
($d \ge 1$) has independent symmetric Rademacher coordinates taking values $\pm 1/\sqrt{d}$ with
equal probability $1/2$, then `PerturbationAssumption` holds with $\beta_1 = 1/d$ and
$\beta_2 = 1$. -/
theorem rademacher_perturbation_valid {d : ℕ} [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hMeas : ∀ k, Measurable (Φ k))
    (hRad : ∀ k (j : Fin d) ω, Φ k ω j = (Real.sqrt d)⁻¹ ∨ Φ k ω j = -(Real.sqrt d)⁻¹)
    (hProb : ∀ k (j : Fin d),
      P.real {ω | Φ k ω j = (Real.sqrt d)⁻¹} = 1 / 2 ∧
      P.real {ω | Φ k ω j = -(Real.sqrt d)⁻¹} = 1 / 2)
    (hIndep : ∀ k, iIndepFun (fun j : Fin d ↦ fun ω ↦ Φ k ω j) P) :
    PerturbationAssumption P Φ ((d : ℝ)⁻¹) 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hZero : ∀ k (j : Fin d), ∫ ω, Φ k ω j ∂P = 0 := by
    intro k j
    let sPos : Set Ω := {ω | Φ k ω j = (Real.sqrt d)⁻¹}
    let sNeg : Set Ω := {ω | Φ k ω j = -(Real.sqrt d)⁻¹}
    have hcoord_meas : Measurable (fun ω ↦ Φ k ω j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).continuous.measurable.comp (hMeas k)
    have hsPos : MeasurableSet sPos := hcoord_meas (measurableSet_singleton _)
    have hsNeg : MeasurableSet sNeg := hcoord_meas (measurableSet_singleton _)
    have hdecomp : (fun ω ↦ Φ k ω j) =
        fun ω ↦ sPos.indicator (fun _ ↦ (Real.sqrt d)⁻¹) ω +
          sNeg.indicator (fun _ ↦ -(Real.sqrt d)⁻¹) ω := by
      ext ω
      rcases hRad k j ω with h | h
      · have hne : (Real.sqrt d)⁻¹ ≠ -(Real.sqrt d)⁻¹ := by
          have : 0 < (Real.sqrt d)⁻¹ := inv_pos.mpr hsqrt_pos
          linarith
        simp [sPos, sNeg, h, hne]
      · have hne : -(Real.sqrt d)⁻¹ ≠ (Real.sqrt d)⁻¹ := by
          have : 0 < (Real.sqrt d)⁻¹ := inv_pos.mpr hsqrt_pos
          linarith
        simp [sPos, sNeg, h, hne]
    rw [hdecomp, integral_add ((integrable_const _).indicator hsPos)
      ((integrable_const _).indicator hsNeg),
      integral_indicator_const _ hsPos, integral_indicator_const _ hsNeg,
      smul_eq_mul, smul_eq_mul, (hProb k j).1, (hProb k j).2]
    ring
  refine ⟨inv_pos.mpr hd_pos, zero_lt_one, hMeas, ?_, ?_, ?_⟩
  · intro k ω
    rw [EuclideanSpace.norm_eq]
    have hsq : ∀ j : Fin d, ‖Φ k ω j‖ ^ 2 = (d : ℝ)⁻¹ := by
      intro j
      rcases hRad k j ω with hj | hj <;>
        simp [hj, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hd_pos.le]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hd_pos.ne', Real.sqrt_one, le_rfl]
  · intro k j₁ j₂ hj
    have hind := (hIndep k).indepFun hj
    have hm1 : AEStronglyMeasurable (fun ω ↦ Φ k ω j₁) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j₁).continuous.measurable.comp
        (hMeas k)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ Φ k ω j₂) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j₂).continuous.measurable.comp
        (hMeas k)).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2, hZero k j₁, zero_mul]
  · intro k j
    have hconst : (fun ω ↦ (Φ k ω j) ^ 2) = fun _ ↦ (d : ℝ)⁻¹ := by
      ext ω
      rcases hRad k j ω with hj | hj <;> simp [hj, Real.sq_sqrt hd_pos.le]
    rw [hconst, integral_const, probReal_univ, one_smul]

/-- **Example 2**: Power-law step sizes
$\alpha_k = \alpha_0 (1 + k)^{-\upsilon_1}$ and $\gamma_k = \gamma_0 (1 + k)^{-\upsilon_2}$
with $\alpha_0, \gamma_0 > 0$, $\upsilon_1, \upsilon_2 > 0$, $\upsilon_1 + \upsilon_2 \le 1$,
$\upsilon_1 + 3\upsilon_2 > 1$, and $\upsilon_1 > 1/2$ satisfy `StepSizeAssumption`. -/
theorem powerLaw_stepSizes_valid {α₀ γ₀ υ₁ υ₂ : ℝ}
    (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀) (hυ₁ : 0 < υ₁) (hυ₂ : 0 < υ₂)
    (hsum12 : υ₁ + υ₂ ≤ 1) (hsum132 : 1 < υ₁ + 3 * υ₂) (hυ₁_half : 1 / 2 < υ₁) :
    StepSizeAssumption
      (fun k : ℕ ↦ α₀ * (1 + (k : ℝ)) ^ (-υ₁))
      (fun k : ℕ ↦ γ₀ * (1 + (k : ℝ)) ^ (-υ₂)) := by
  have hbase_pos : ∀ k : ℕ, 0 < 1 + (k : ℝ) := fun k ↦ by positivity
  refine ⟨fun k ↦ mul_pos hα₀ (rpow_pos_of_pos (hbase_pos k) _),
    fun k ↦ mul_pos hγ₀ (rpow_pos_of_pos (hbase_pos k) _), ?_, ?_, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-υ₁)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hυ₁).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)
    simpa using hlim.const_mul α₀
  · have hlim : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-υ₂)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hυ₂).comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop)
    simpa using hlim.const_mul γ₀
  · intro hsumm
    have hshift : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(υ₁ + υ₂))) := by
      have h1 : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-(υ₁ + υ₂))) := by
        have hmul := hsumm.mul_left ((α₀ * γ₀)⁻¹)
        refine hmul.congr fun k ↦ ?_
        have hpow : (1 + (k : ℝ)) ^ (-υ₁) * (1 + (k : ℝ)) ^ (-υ₂) =
            (1 + (k : ℝ)) ^ (-(υ₁ + υ₂)) := by
          rw [← rpow_add (hbase_pos k)]; ring_nf
        calc
          (α₀ * γ₀)⁻¹ * (α₀ * (1 + (k : ℝ)) ^ (-υ₁) * (γ₀ * (1 + (k : ℝ)) ^ (-υ₂)))
            = ((α₀ * γ₀)⁻¹ * (α₀ * γ₀)) *
                ((1 + (k : ℝ)) ^ (-υ₁) * (1 + (k : ℝ)) ^ (-υ₂)) := by ring
          _ = (1 + (k : ℝ)) ^ (-(υ₁ + υ₂)) := by
                rw [inv_mul_cancel₀ (mul_pos hα₀ hγ₀).ne', one_mul, hpow]
      rw [← summable_nat_add_iff 1]
      refine h1.congr fun k ↦ ?_
      push_cast; ring_nf
    rw [Real.summable_nat_rpow] at hshift
    linarith
  · have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(υ₁ + 3 * υ₂))) := by
      rw [Real.summable_nat_rpow]; linarith
    have hshift : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-(υ₁ + 3 * υ₂))) := by
      rw [← summable_nat_add_iff 1] at hbase
      refine hbase.congr fun k ↦ ?_
      push_cast; ring_nf
    refine (hshift.mul_left (α₀ * γ₀ ^ 3)).congr fun k ↦ ?_
    have hpow3 : ((1 + (k : ℝ)) ^ (-υ₂)) ^ 3 = (1 + (k : ℝ)) ^ (-(3 * υ₂)) := by
      rw [← rpow_natCast, ← rpow_mul (hbase_pos k).le]; ring_nf
    have hpow : (1 + (k : ℝ)) ^ (-υ₁) * (1 + (k : ℝ)) ^ (-(3 * υ₂)) =
        (1 + (k : ℝ)) ^ (-(υ₁ + 3 * υ₂)) := by
      rw [← rpow_add (hbase_pos k)]; ring_nf
    calc
      α₀ * γ₀ ^ 3 * (1 + (k : ℝ)) ^ (-(υ₁ + 3 * υ₂))
        = α₀ * γ₀ ^ 3 * ((1 + (k : ℝ)) ^ (-υ₁) * ((1 + (k : ℝ)) ^ (-υ₂)) ^ 3) := by
            rw [hpow3, hpow]
      _ = (α₀ * (1 + (k : ℝ)) ^ (-υ₁)) * (γ₀ * (1 + (k : ℝ)) ^ (-υ₂)) ^ 3 := by ring
  · have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(2 * υ₁))) := by
      rw [Real.summable_nat_rpow]; linarith
    have hshift : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-(2 * υ₁))) := by
      rw [← summable_nat_add_iff 1] at hbase
      refine hbase.congr fun k ↦ ?_
      push_cast; ring_nf
    refine (hshift.mul_left (α₀ ^ 2)).congr fun k ↦ ?_
    have hpow2 : ((1 + (k : ℝ)) ^ (-υ₁)) ^ 2 = (1 + (k : ℝ)) ^ (-(2 * υ₁)) := by
      rw [← rpow_natCast, ← rpow_mul (hbase_pos k).le]; ring_nf
    calc
      α₀ ^ 2 * (1 + (k : ℝ)) ^ (-(2 * υ₁))
        = (α₀ * (1 + (k : ℝ)) ^ (-υ₁)) ^ 2 := by rw [mul_pow, hpow2]

end ExamplesAndChannel

end Papers.arxiv_2401_17460
