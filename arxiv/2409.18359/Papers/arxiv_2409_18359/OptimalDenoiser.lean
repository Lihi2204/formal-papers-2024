module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Optimal Denoisers, Diffusion Losses, and Tweedie's Formula

General theory of conditional score-based diffusion denoisers, ensemble perturbation bias-variance
decompositions, input-insensitivity diffusion loss identities, Tweedie's score-to-denoiser formula
(derived by differentiating under the integral sign), and posterior characterization of the optimal
denoiser under standard Lean axioms (continued in `EvaluationMetrics.lean` and
`BayesOptimalDenoiser.lean`).

## Main declarations

* `Papers.arxiv_2409_18359.ensembleMSE`, `Papers.arxiv_2409_18359.perturbedEnsembleMSE`,
  `Papers.arxiv_2409_18359.ensembleVariance`,
  `Papers.arxiv_2409_18359.ensembleMSE_eq_bias_sq_add_variance`,
  `Papers.arxiv_2409_18359.perturbedEnsembleMSE_eq_bias_sq_add_variance_add_perturbation`:
  ensemble perturbation mean-square error bias-variance decomposition and minimum variance
  attainment.
* `Papers.arxiv_2409_18359.inputInsensitiveDiffusionLoss_eq`,
  `Papers.arxiv_2409_18359.inputInsensitiveGeneratorLoss_eq`: local/a.e. input-insensitivity
  diffusion loss change-of-variables identities.
* `Papers.arxiv_2409_18359.gaussianWeight`, `Papers.arxiv_2409_18359.partitionFun`,
  `Papers.arxiv_2409_18359.posteriorMeasure`, `Papers.arxiv_2409_18359.optimalDenoiser`,
  `Papers.arxiv_2409_18359.gaussianSmoothedDensity`,
  `Papers.arxiv_2409_18359.gaussianScore`, `Papers.arxiv_2409_18359.condGaussianScore`,
  `Papers.arxiv_2409_18359.hasGradientAt_partitionFun`,
  `Papers.arxiv_2409_18359.hasGradientAt_log_gaussianSmoothedDensity`,
  `Papers.arxiv_2409_18359.gaussianScore_eq_optimalDenoiser_sub_div_sq`,
  `Papers.arxiv_2409_18359.optimalDenoiser_eq_add_sq_smul_gaussianScore`,
  `Papers.arxiv_2409_18359.condGaussianScore_eq_condOptimalDenoiser_sub_div_sq`,
  `Papers.arxiv_2409_18359.condOptimalDenoiser_eq_add_sq_smul_condGaussianScore`,
  `Papers.arxiv_2409_18359.reverseODEDrift_eq_optimalDenoiser`: Gaussian posterior measure,
  optimal denoiser, genuine logarithmic-gradient Tweedie identities, and reverse ODE drift identity.
* `Papers.arxiv_2409_18359.isProbabilityMeasure_posteriorMeasure`,
  `Papers.arxiv_2409_18359.integral_inner_optimalDenoiser_sub_eq_zero`,
  `Papers.arxiv_2409_18359.posteriorDenoisingLoss_sub_optimalDenoiser`,
  `Papers.arxiv_2409_18359.posteriorMeasure_dirac`,
  `Papers.arxiv_2409_18359.optimalDenoiser_dirac`,
  `Papers.arxiv_2409_18359.norm_optimalDenoiser_le_of_ae_norm_le`: posterior probability measure
  characterization, pointwise orthogonality and $L^2$-optimality of `optimalDenoiser`,
  deterministic Dirac collapse, and bounded-support range bound (continued in
  `BayesOptimalDenoiser.lean`).

## Source correspondence

Corresponds to `Arxiv2/03ProblemFormulation.tex`,
`04ExperimentsTheory.tex`, and `06SL.tex` (`arXiv:2409.18359v1`):
* Main Text Section 3 (`eq:tweedie1`, `eq:J`) and Section 4 (lines 46–84): ensemble perturbation
  bias-variance decomposition and input-insensitivity diffusion loss identity.
* SI Section 1.2 (`eq:tweddie`, `eq:si_tweedie1`): unconditional and conditional Tweedie's formula
  and reverse probability-flow ODE drift identity.
* SI Section 2.1 (`prop:whatsthepoint`, lines 1018–1042) and Section 2.4.1–2.4.2 (`lem:Dformula`,
  `cor:bounded`, lines 1415–1659).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-! ### 1. Ensemble Perturbation Bias-Variance Decomposition & Input-Insensitivity Loss -/

section BiasVarianceAndInsensitivity

variable {Ω X E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- Expected squared error $\mathbb{E}[\|c - u(\omega)\|^2]$ of a constant prediction $c \in E$
against a random variable $u : \Omega \to E$ under a measure $\mu$. -/
def ensembleMSE (μ : Measure Ω) (c : E) (u : Ω → E) : ℝ :=
  ∫ ω, ‖c - u ω‖ ^ 2 ∂μ

theorem ensembleMSE_def (μ : Measure Ω) (c : E) (u : Ω → E) :
    ensembleMSE μ c u = ∫ ω, ‖c - u ω‖ ^ 2 ∂μ :=
  rfl

/-- Expected squared error $\mathbb{E}[\|c + \hat{u}(\omega) - u(\omega)\|^2]$ of a prediction
$c \in E$ perturbed by a random perturbation $\hat{u} : \Omega \to E$ against $u : \Omega \to E$. -/
def perturbedEnsembleMSE (μ : Measure Ω) (c : E) (u_hat u : Ω → E) : ℝ :=
  ∫ ω, ‖c + u_hat ω - u ω‖ ^ 2 ∂μ

theorem perturbedEnsembleMSE_def (μ : Measure Ω) (c : E) (u_hat u : Ω → E) :
    perturbedEnsembleMSE μ c u_hat u = ∫ ω, ‖c + u_hat ω - u ω‖ ^ 2 ∂μ :=
  rfl

/-- **Input-insensitivity diffusion loss identity**: if a denoiser $D : E \times X \times \mathbb{R}
\to E$ is insensitive $\nu$-a.e. to local input perturbations $\delta\bar{u}$ around
$\bar{u}^\ast$ ($D(w, \bar{u}^\ast + \delta\bar{u}, \sigma) = D(w, \bar{u}^\ast, \sigma)$ for
$\nu$-a.e. $\delta\bar{u}$), then by the change of variables
$u = \mathcal{S}(\bar{u}^\ast + \delta\bar{u})$, the diffusion training objective over input
perturbations reduces to the unconditional diffusion loss under the pushforward law
$\nu.\mathrm{map}(\fun \delta\bar{u} \mapsto \mathcal{S}(\bar{u}^\ast + \delta\bar{u}))$. -/
theorem inputInsensitiveDiffusionLoss_eq [MeasurableSpace X] [MeasurableSpace E] [Add X]
    (ν : Measure X) (γ : Measure E) (S : X → E) (ubar_star : X) (σ : ℝ)
    (D : E → X → ℝ → E)
    (hS : AEMeasurable (fun δ ↦ S (ubar_star + δ)) ν)
    (hD_meas : AEStronglyMeasurable
      (fun u : E ↦ ∫ η, ‖D (u + η) ubar_star σ - u‖ ^ 2 ∂γ)
      (ν.map (fun δ ↦ S (ubar_star + δ))))
    (hins : ∀ᵐ δ ∂ν, ∀ w, D w (ubar_star + δ) σ = D w ubar_star σ) :
    (∫ δ, ∫ η, ‖D (S (ubar_star + δ) + η) (ubar_star + δ) σ - S (ubar_star + δ)‖ ^ 2 ∂γ ∂ν) =
      ∫ u, ∫ η, ‖D (u + η) ubar_star σ - u‖ ^ 2 ∂γ ∂(ν.map (fun δ ↦ S (ubar_star + δ))) := by
  have heq :
      (fun δ ↦ ∫ η, ‖D (S (ubar_star + δ) + η) (ubar_star + δ) σ - S (ubar_star + δ)‖ ^ 2 ∂γ)
        =ᵐ[ν]
      fun δ ↦ ∫ η, ‖D (S (ubar_star + δ) + η) ubar_star σ - S (ubar_star + δ)‖ ^ 2 ∂γ :=
    hins.mono fun δ hδ ↦ by simp_rw [hδ]
  rw [integral_congr_ae heq]
  exact (integral_map hS hD_meas).symm

/-- **Generator input-insensitivity diffusion loss identity**: if $\Phi(p.2 + \epsilon, \sigma)
= \Phi(p.2, \sigma)$ and $D(w, p.2 + \epsilon, \sigma) = D(w, p.2, \sigma)$ are insensitive
for $\mu$-a.e. $p$ and $\nu$-a.e. small input perturbation $\epsilon$, the expected squared
denoising error simplifies by dropping $\epsilon$. -/
theorem inputInsensitiveGeneratorLoss_eq [MeasurableSpace X] [MeasurableSpace E] [Add X]
    (μ : Measure (E × X)) (ν : Measure X) (γ : Measure E) [IsProbabilityMeasure ν]
    (Φ : X → ℝ → E) (D : E → X → ℝ → E) (σ : ℝ)
    (hΦ : ∀ᵐ p ∂μ, ∀ᵐ ε ∂ν, Φ (p.2 + ε) σ = Φ p.2 σ)
    (hD : ∀ᵐ p ∂μ, ∀ᵐ ε ∂ν, ∀ w, D w (p.2 + ε) σ = D w p.2 σ) :
    (∫ p, ∫ ε, ∫ η, ‖D (Φ (p.2 + ε) σ + η) (p.2 + ε) σ - p.1‖ ^ 2 ∂γ ∂ν ∂μ) =
      ∫ p, ∫ η, ‖D (Φ p.2 σ + η) p.2 σ - p.1‖ ^ 2 ∂γ ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hΦ, hD] with p hpΦ hpD
  have hinner :
      (fun ε ↦ ∫ η, ‖D (Φ (p.2 + ε) σ + η) (p.2 + ε) σ - p.1‖ ^ 2 ∂γ) =ᵐ[ν]
        fun _ ↦ ∫ η, ‖D (Φ p.2 σ + η) p.2 σ - p.1‖ ^ 2 ∂γ := by
    filter_upwards [hpΦ, hpD] with ε hεΦ hεD
    simp only [hεΦ, hεD]
  rw [integral_congr_ae hinner, integral_const, probReal_univ, one_smul]

variable [InnerProductSpace ℝ E]

/-- Variance $\mathbb{E}[\|u(\omega) - \mathbb{E}[u]\|^2]$ of an $E$-valued random variable
$u : \Omega \to E$ under $\mu$. -/
def ensembleVariance (μ : Measure Ω) (u : Ω → E) : ℝ :=
  ∫ ω, ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2 ∂μ

theorem ensembleVariance_def (μ : Measure Ω) (u : Ω → E) :
    ensembleVariance μ u = ∫ ω, ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2 ∂μ :=
  rfl

theorem ensembleVariance_nonneg (μ : Measure Ω) (u : Ω → E) :
    0 ≤ ensembleVariance μ u :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Helper: $\int \langle v, u(\omega) - \int u\, d\mu \rangle\, d\mu(\omega) = 0$ for any constant
vector $v \in E$ under a probability measure $\mu$. -/
private lemma integral_inner_const_sub_mean_eq_zero [CompleteSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → E} (hu : Integrable u μ) (v : E) :
    ∫ ω, ⟪v, u ω - ∫ ω', u ω' ∂μ⟫ ∂μ = 0 := by
  have hsub : Integrable (fun ω ↦ u ω - ∫ ω', u ω' ∂μ) μ := hu.sub (integrable_const _)
  have hcomm := (innerSL ℝ v).integral_comp_comm hsub
  change ∫ ω, (innerSL ℝ v) (u ω - ∫ ω', u ω' ∂μ) ∂μ = 0
  rw [hcomm, integral_sub hu (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self, map_zero]

/-- **Ensemble MSE bias-variance decomposition**: for any probability measure $\mu$, square-
integrable random variable $u : \Omega \to E$, and deterministic prediction $c = \Psi(\bar{u})$,
$$\mathbb{E}[\|c - u\|^2] = \|c - \mathbb{E}[u]\|^2 + \mathrm{Var}(u).$$ -/
theorem ensembleMSE_eq_bias_sq_add_variance [CompleteSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → E} (hu : Integrable u μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ) (c : E) :
    ensembleMSE μ c u = ‖c - ∫ ω, u ω ∂μ‖ ^ 2 + ensembleVariance μ u := by
  let m : E := ∫ ω, u ω ∂μ
  have hsub : Integrable (fun ω ↦ u ω - m) μ := hu.sub (integrable_const m)
  have hinner : Integrable (fun ω ↦ ⟪c - m, u ω - m⟫) μ :=
    (innerSL ℝ (c - m)).integrable_comp hsub
  have hpt : ∀ ω, ‖c - u ω‖ ^ 2 =
      ‖c - m‖ ^ 2 - 2 * ⟪c - m, u ω - m⟫ + ‖u ω - m‖ ^ 2 := fun ω ↦ by
    have : c - u ω = (c - m) - (u ω - m) := by abel
    rw [this, norm_sub_sq_real]
  rw [ensembleMSE_def, ensembleVariance_def]
  simp_rw [hpt]
  have h1 : Integrable (fun ω ↦ ‖c - m‖ ^ 2 - 2 * ⟪c - m, u ω - m⟫) μ :=
    (integrable_const _).sub (hinner.const_mul 2)
  rw [integral_add h1 hu2, integral_sub (integrable_const _) (hinner.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_const_sub_mean_eq_zero hu (c - m), mul_zero, sub_zero]

/-- The deterministic ensemble MSE is bounded below by $\mathrm{Var}(u)$. -/
theorem ensembleVariance_le_ensembleMSE [CompleteSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → E} (hu : Integrable u μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ) (c : E) :
    ensembleVariance μ u ≤ ensembleMSE μ c u := by
  rw [ensembleMSE_eq_bias_sq_add_variance hu hu2]
  linarith [sq_nonneg ‖c - ∫ ω, u ω ∂μ‖]

/-- The deterministic ensemble MSE attains $\mathrm{Var}(u)$ if and only if $c = \mathbb{E}[u]$. -/
theorem ensembleMSE_eq_ensembleVariance_iff [CompleteSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → E} (hu : Integrable u μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ) (c : E) :
    ensembleMSE μ c u = ensembleVariance μ u ↔ c = ∫ ω, u ω ∂μ := by
  rw [ensembleMSE_eq_bias_sq_add_variance hu hu2]
  constructor
  · intro h
    have h0 : ‖c - ∫ ω, u ω ∂μ‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl
    simp

/-- **Perturbed ensemble MSE bias-variance decomposition**: for any probability measure $\mu$,
random variable $u : \Omega \to E$ with mean $\mathbb{E}[u]$, and uncorrelated zero-mean random
perturbation $\hat{u}_\theta : \Omega \to E$ ($\mathbb{E}[\hat{u}_\theta] = 0$ and
$\mathbb{E}[\langle \hat{u}_\theta, u - \mathbb{E}[u] \rangle] = 0$),
$$\mathbb{E}[\|c + \hat{u}_\theta - u\|^2] =
  \|c - \mathbb{E}[u]\|^2 + \mathrm{Var}(u) + \mathbb{E}[\|\hat{u}_\theta\|^2].$$ -/
theorem perturbedEnsembleMSE_eq_bias_sq_add_variance_add_perturbation [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u u_hat : Ω → E}
    (hu : Integrable u μ) (hu_hat : Integrable u_hat μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ)
    (hu_hat2 : Integrable (fun ω ↦ ‖u_hat ω‖ ^ 2) μ)
    (hcross_int : Integrable (fun ω ↦ ⟪u_hat ω, u ω - ∫ ω', u ω' ∂μ⟫) μ)
    (hmean_hat : ∫ ω, u_hat ω ∂μ = 0)
    (huncorr : ∫ ω, ⟪u_hat ω, u ω - ∫ ω', u ω' ∂μ⟫ ∂μ = 0) (c : E) :
    perturbedEnsembleMSE μ c u_hat u =
      ‖c - ∫ ω, u ω ∂μ‖ ^ 2 + ensembleVariance μ u + ∫ ω, ‖u_hat ω‖ ^ 2 ∂μ := by
  let m : E := ∫ ω, u ω ∂μ
  have hsub : Integrable (fun ω ↦ u ω - m) μ := hu.sub (integrable_const m)
  have hinner_u : Integrable (fun ω ↦ ⟪c - m, u ω - m⟫) μ :=
    (innerSL ℝ (c - m)).integrable_comp hsub
  have hinner_hat : Integrable (fun ω ↦ ⟪c - m, u_hat ω⟫) μ :=
    (innerSL ℝ (c - m)).integrable_comp hu_hat
  have hhat_zero : ∫ ω, ⟪c - m, u_hat ω⟫ ∂μ = 0 := by
    have hcomm := (innerSL ℝ (c - m)).integral_comp_comm hu_hat
    change ∫ ω, (innerSL ℝ (c - m)) (u_hat ω) ∂μ = 0
    rw [hcomm, hmean_hat, map_zero]
  have hpt : ∀ ω, ‖c + u_hat ω - u ω‖ ^ 2 =
      (‖c - m‖ ^ 2 - 2 * ⟪c - m, u ω - m⟫ + ‖u ω - m‖ ^ 2) +
        (2 * ⟪c - m, u_hat ω⟫ - 2 * ⟪u_hat ω, u ω - m⟫ + ‖u_hat ω‖ ^ 2) := fun ω ↦ by
    have hsplit : c + u_hat ω - u ω = ((c - m) - (u ω - m)) + u_hat ω := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_sq_real,
      inner_sub_left (c - m) (u ω - m) (u_hat ω),
      real_inner_comm (u ω - m) (u_hat ω)]
    ring
  rw [perturbedEnsembleMSE_def, ensembleVariance_def]
  simp_rw [hpt]
  have hint1a : Integrable (fun ω ↦ ‖c - m‖ ^ 2 - 2 * ⟪c - m, u ω - m⟫) μ :=
    (integrable_const _).sub (hinner_u.const_mul 2)
  have hint1 : Integrable
      (fun ω ↦ ‖c - m‖ ^ 2 - 2 * ⟪c - m, u ω - m⟫ + ‖u ω - m‖ ^ 2) μ :=
    hint1a.add hu2
  have hint2a : Integrable (fun ω ↦ 2 * ⟪c - m, u_hat ω⟫ - 2 * ⟪u_hat ω, u ω - m⟫) μ :=
    (hinner_hat.const_mul 2).sub (hcross_int.const_mul 2)
  have hint2 : Integrable
      (fun ω ↦ 2 * ⟪c - m, u_hat ω⟫ - 2 * ⟪u_hat ω, u ω - m⟫ + ‖u_hat ω‖ ^ 2) μ :=
    hint2a.add hu_hat2
  rw [integral_add hint1 hint2,
    integral_add hint1a hu2,
    integral_sub (integrable_const _) (hinner_u.const_mul 2),
    integral_add hint2a hu_hat2,
    integral_sub (hinner_hat.const_mul 2) (hcross_int.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_inner_const_sub_mean_eq_zero hu (c - m), hhat_zero, huncorr]
  ring

/-- The perturbed ensemble MSE is at least $\mathrm{Var}(u)$, achieving $\mathrm{Var}(u)$ when
$c = \mathbb{E}[u]$ and $\mathbb{E}[\|\hat{u}_\theta\|^2] = 0$. -/
theorem ensembleVariance_le_perturbedEnsembleMSE [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u u_hat : Ω → E}
    (hu : Integrable u μ) (hu_hat : Integrable u_hat μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ)
    (hu_hat2 : Integrable (fun ω ↦ ‖u_hat ω‖ ^ 2) μ)
    (hcross_int : Integrable (fun ω ↦ ⟪u_hat ω, u ω - ∫ ω', u ω' ∂μ⟫) μ)
    (hmean_hat : ∫ ω, u_hat ω ∂μ = 0)
    (huncorr : ∫ ω, ⟪u_hat ω, u ω - ∫ ω', u ω' ∂μ⟫ ∂μ = 0) (c : E) :
    ensembleVariance μ u ≤ perturbedEnsembleMSE μ c u_hat u := by
  rw [perturbedEnsembleMSE_eq_bias_sq_add_variance_add_perturbation hu hu_hat hu2 hu_hat2
    hcross_int hmean_hat huncorr]
  have hvar_hat : 0 ≤ ∫ ω, ‖u_hat ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  linarith [sq_nonneg ‖c - ∫ ω, u ω ∂μ‖]

/-- Characterization of equality $\mathbb{E}[\|c + \hat{u}_\theta - u\|^2] = \mathrm{Var}(u)$:
holds if and only if $c = \mathbb{E}[u]$ and $\int \|\hat{u}_\theta\|^2\, d\mu = 0$. -/
theorem perturbedEnsembleMSE_eq_ensembleVariance_iff [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u u_hat : Ω → E}
    (hu : Integrable u μ) (hu_hat : Integrable u_hat μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω - ∫ ω', u ω' ∂μ‖ ^ 2) μ)
    (hu_hat2 : Integrable (fun ω ↦ ‖u_hat ω‖ ^ 2) μ)
    (hcross_int : Integrable (fun ω ↦ ⟪u_hat ω, u ω - ∫ ω', u ω' ∂μ⟫) μ)
    (hmean_hat : ∫ ω, u_hat ω ∂μ = 0)
    (huncorr : ∫ ω, ⟪u_hat ω, u ω - ∫ ω', u ω' ∂μ⟫ ∂μ = 0) (c : E) :
    perturbedEnsembleMSE μ c u_hat u = ensembleVariance μ u ↔
      c = ∫ ω, u ω ∂μ ∧ ∫ ω, ‖u_hat ω‖ ^ 2 ∂μ = 0 := by
  rw [perturbedEnsembleMSE_eq_bias_sq_add_variance_add_perturbation hu hu_hat hu2 hu_hat2
    hcross_int hmean_hat huncorr]
  have hvar_hat : 0 ≤ ∫ ω, ‖u_hat ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hbias : 0 ≤ ‖c - ∫ ω, u ω ∂μ‖ ^ 2 := sq_nonneg _
  constructor
  · intro h
    have hb0 : ‖c - ∫ ω, u ω ∂μ‖ ^ 2 = 0 := by linarith
    have hv0 : ∫ ω, ‖u_hat ω‖ ^ 2 ∂μ = 0 := by linarith
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)), hv0⟩
  · rintro ⟨rfl, hv0⟩
    simp [hv0]

end BiasVarianceAndInsensitivity

/-! ### 2. Posterior Measure, Optimal Denoiser, and Tweedie's Formula -/

section PosteriorAndTweedie

variable {X E : Type*} [NormedAddCommGroup E]

/-- Unnormalized Gaussian weight $w_\sigma(u, w) = \exp(-\|u - w\|^2 / (2\sigma^2))$. -/
def gaussianWeight (σ : ℝ) (u w : E) : ℝ :=
  Real.exp (-‖u - w‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianWeight_def (σ : ℝ) (u w : E) :
    gaussianWeight σ u w = Real.exp (-‖u - w‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

theorem gaussianWeight_pos (σ : ℝ) (u w : E) :
    0 < gaussianWeight σ u w :=
  Real.exp_pos _

theorem gaussianWeight_nonneg (σ : ℝ) (u w : E) :
    0 ≤ gaussianWeight σ u w :=
  (gaussianWeight_pos σ u w).le

theorem gaussianWeight_le_one (σ : ℝ) (u w : E) :
    gaussianWeight σ u w ≤ 1 := by
  rw [gaussianWeight_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

@[simp, grind =]
theorem gaussianWeight_self (σ : ℝ) (w : E) :
    gaussianWeight σ w w = 1 := by
  simp [gaussianWeight_def]

theorem gaussianWeight_comm (σ : ℝ) (u w : E) :
    gaussianWeight σ u w = gaussianWeight σ w u := by
  simp only [gaussianWeight_def, norm_sub_rev u w]

theorem continuous_gaussianWeight_left (σ : ℝ) (w : E) :
    Continuous (fun u : E ↦ gaussianWeight σ u w) := by
  unfold gaussianWeight
  fun_prop

theorem continuous_gaussianWeight_right (σ : ℝ) (u : E) :
    Continuous (fun w : E ↦ gaussianWeight σ u w) := by
  unfold gaussianWeight
  fun_prop

variable [MeasurableSpace E]

/-- Partition function $Z_\sigma(w) = \int w_\sigma(u, w)\, d\nu(u)$. -/
def partitionFun (ν : Measure E) (σ : ℝ) (w : E) : ℝ :=
  ∫ u, gaussianWeight σ u w ∂ν

theorem partitionFun_def (ν : Measure E) (σ : ℝ) (w : E) :
    partitionFun ν σ w = ∫ u, gaussianWeight σ u w ∂ν :=
  rfl

theorem partitionFun_nonneg (ν : Measure E) (σ : ℝ) (w : E) :
    0 ≤ partitionFun ν σ w :=
  integral_nonneg fun u ↦ gaussianWeight_nonneg σ u w

/-- Conditional partition function $Z_\sigma(w, \bar{u}) = \int w_\sigma(u, w)\, dP(u \mid \bar{u})$
for a conditional family of measures $P : X \to \mathrm{Measure}\ E$. -/
def condPartitionFun (P : X → Measure E) (σ : ℝ) (w : E) (ubar : X) : ℝ :=
  partitionFun (P ubar) σ w

theorem condPartitionFun_def (P : X → Measure E) (σ : ℝ) (w : E) (ubar : X) :
    condPartitionFun P σ w ubar = partitionFun (P ubar) σ w :=
  rfl

/-- Posterior measure $q_\sigma(du; w) = Z_\sigma(w)^{-1} w_\sigma(u, w)\, \nu(du)$. -/
def posteriorMeasure (ν : Measure E) (σ : ℝ) (w : E) : Measure E :=
  ENNReal.ofReal (partitionFun ν σ w)⁻¹ •
    ν.withDensity (fun u ↦ ENNReal.ofReal (gaussianWeight σ u w))

theorem posteriorMeasure_def (ν : Measure E) (σ : ℝ) (w : E) :
    posteriorMeasure ν σ w =
      ENNReal.ofReal (partitionFun ν σ w)⁻¹ •
        ν.withDensity (fun u ↦ ENNReal.ofReal (gaussianWeight σ u w)) :=
  rfl

/-- Conditional posterior measure $q_\sigma(du; w, \bar{u})$ for $P : X \to \mathrm{Measure}\ E$. -/
def condPosteriorMeasure (P : X → Measure E) (σ : ℝ) (w : E) (ubar : X) : Measure E :=
  posteriorMeasure (P ubar) σ w

theorem condPosteriorMeasure_def (P : X → Measure E) (σ : ℝ) (w : E) (ubar : X) :
    condPosteriorMeasure P σ w ubar = posteriorMeasure (P ubar) σ w :=
  rfl

/-- Optimal denoiser $D_{\mathrm{opt}}(w; \sigma) = \int u\, dq_\sigma(u; w)$. -/
def optimalDenoiser [NormedSpace ℝ E] (ν : Measure E) (σ : ℝ) (w : E) : E :=
  ∫ u, u ∂posteriorMeasure ν σ w

theorem optimalDenoiser_def [NormedSpace ℝ E] (ν : Measure E) (σ : ℝ) (w : E) :
    optimalDenoiser ν σ w = ∫ u, u ∂posteriorMeasure ν σ w :=
  rfl

/-- Conditional optimal denoiser $D_{\mathrm{opt}}(w; \bar{u}, \sigma) =
\int u\, dq_\sigma(u; w, \bar{u})$. -/
def condOptimalDenoiser [NormedSpace ℝ E] (P : X → Measure E) (σ : ℝ) (w : E) (ubar : X) : E :=
  optimalDenoiser (P ubar) σ w

theorem condOptimalDenoiser_def [NormedSpace ℝ E] (P : X → Measure E) (σ : ℝ) (w : E)
    (ubar : X) :
    condOptimalDenoiser P σ w ubar = optimalDenoiser (P ubar) σ w :=
  rfl

theorem integrable_gaussianWeight [OpensMeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν]
    (σ : ℝ) (w : E) :
    Integrable (fun u ↦ gaussianWeight σ u w) ν := by
  refine Integrable.of_bound (continuous_gaussianWeight_left σ w).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianWeight_nonneg σ u w)]
  exact gaussianWeight_le_one σ u w

/-- Whenever $\nu$ is a non-zero finite measure (in particular, a probability measure), the
partition function $Z_\sigma(w)$ is strictly positive. -/
theorem partitionFun_pos [OpensMeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] [NeZero ν]
    (σ : ℝ) (w : E) :
    0 < partitionFun ν σ w := by
  rw [partitionFun_def, integral_pos_iff_support_of_nonneg (fun u ↦ gaussianWeight_nonneg σ u w)
    (integrable_gaussianWeight ν σ w)]
  have hsupp : Function.support (fun u ↦ gaussianWeight σ u w) = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ (gaussianWeight_pos σ u w).ne'
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne ν)

/-- Whenever $Z_\sigma(w) > 0$, the posterior measure $q_\sigma(\cdot; w)$ is a probability
measure. -/
theorem isProbabilityMeasure_posteriorMeasure_of_pos {ν : Measure E} {σ : ℝ} {w : E}
    (hZ : 0 < partitionFun ν σ w) :
    IsProbabilityMeasure (posteriorMeasure ν σ w) := by
  have hint : Integrable (fun u ↦ gaussianWeight σ u w) ν := by
    by_contra h
    exact hZ.ne' (integral_undef h)
  constructor
  rw [posteriorMeasure_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦ gaussianWeight_nonneg σ u w),
    ← partitionFun_def, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

instance isProbabilityMeasure_posteriorMeasure [OpensMeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] [NeZero ν] (σ : ℝ) (w : E) :
    IsProbabilityMeasure (posteriorMeasure ν σ w) :=
  isProbabilityMeasure_posteriorMeasure_of_pos (partitionFun_pos ν σ w)

instance isProbabilityMeasure_condPosteriorMeasure [OpensMeasurableSpace E] (P : X → Measure E)
    (ubar : X) [IsFiniteMeasure (P ubar)] [NeZero (P ubar)] (σ : ℝ) (w : E) :
    IsProbabilityMeasure (condPosteriorMeasure P σ w ubar) :=
  isProbabilityMeasure_posteriorMeasure (P ubar) σ w

/-- Bochner integral with respect to the posterior measure $q_\sigma(\cdot; w)$. -/
theorem integral_posteriorMeasure [OpensMeasurableSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ν : Measure E) (σ : ℝ) (w : E) (f : E → F) :
    ∫ u, f u ∂posteriorMeasure ν σ w =
      (partitionFun ν σ w)⁻¹ • ∫ u, gaussianWeight σ u w • f u ∂ν := by
  have hmeas : Measurable (fun u ↦ ENNReal.ofReal (gaussianWeight σ u w)) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianWeight_left σ w).measurable
  have hlt : ∀ᵐ u ∂ν, ENNReal.ofReal (gaussianWeight σ u w) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [posteriorMeasure_def, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (partitionFun_nonneg ν σ w))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianWeight_nonneg σ u w)]

/-- Explicit quotient formula $D_{\mathrm{opt}}(w; \sigma) =
Z_\sigma(w)^{-1} \int w_\sigma(u, w) u\, d\nu(u)$. -/
theorem optimalDenoiser_eq_inv_partitionFun_smul [OpensMeasurableSpace E] [NormedSpace ℝ E]
    (ν : Measure E) (σ : ℝ) (w : E) :
    optimalDenoiser ν σ w = (partitionFun ν σ w)⁻¹ • ∫ u, gaussianWeight σ u w • u ∂ν :=
  integral_posteriorMeasure ν σ w (fun u ↦ u)

/-- Gaussian-smoothed density $p(x; \sigma) = (2\pi\sigma^2)^{-d/2} Z_\sigma(x)$. -/
def gaussianSmoothedDensity (d : ℕ) (ν : Measure E) (σ : ℝ) (x : E) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * partitionFun ν σ x

theorem gaussianSmoothedDensity_def (d : ℕ) (ν : Measure E) (σ : ℝ) (x : E) :
    gaussianSmoothedDensity d ν σ x =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * partitionFun ν σ x :=
  rfl

variable [InnerProductSpace ℝ E]

/-- Score vector $\nabla_x \log p(x; \sigma)$ of the Gaussian-smoothed distribution
$p(x; \sigma) = (2\pi\sigma^2)^{-d/2} \int w_\sigma(u, x)\, d\nu(u)$. -/
def gaussianScore [CompleteSpace E] (d : ℕ) (ν : Measure E) (σ : ℝ) (x : E) : E :=
  gradient (fun y ↦ Real.log (gaussianSmoothedDensity d ν σ y)) x

theorem gaussianScore_def [CompleteSpace E] (d : ℕ) (ν : Measure E) (σ : ℝ) (x : E) :
    gaussianScore d ν σ x =
      gradient (fun y ↦ Real.log (gaussianSmoothedDensity d ν σ y)) x :=
  rfl

/-- Conditional score vector $\nabla_x \log p(x; \bar{u}, \sigma)$ for a conditional measure
family $P : X \to \mathrm{Measure}\ E$. -/
def condGaussianScore [CompleteSpace E] (d : ℕ) (P : X → Measure E) (σ : ℝ) (x : E)
    (ubar : X) : E :=
  gaussianScore d (P ubar) σ x

theorem condGaussianScore_def [CompleteSpace E] (d : ℕ) (P : X → Measure E) (σ : ℝ) (x : E)
    (ubar : X) :
    condGaussianScore d P σ x ubar = gaussianScore d (P ubar) σ x :=
  rfl

omit [MeasurableSpace E] in
/-- The Fréchet derivative of $x \mapsto w_\sigma(u, x) = \exp(-\|u - x\|^2 / (2\sigma^2))$ at $x$
is $h \mapsto \langle \frac{w_\sigma(u, x)}{\sigma^2}(u - x), h \rangle$. -/
theorem hasFDerivAt_gaussianWeight (σ : ℝ) (u x : E) :
    HasFDerivAt (fun y : E ↦ gaussianWeight σ u y)
      (innerSL ℝ ((gaussianWeight σ u x / σ ^ 2) • (u - x))) x := by
  have hsub : HasFDerivAt (fun y : E ↦ y - u) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const u
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y - u‖ ^ 2) (2 • innerSL ℝ (x - u)) x := by
    have h1 := (hasStrictFDerivAt_norm_sq (x - u)).hasFDerivAt.comp x hsub
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1
  have hnorm' : HasFDerivAt (fun y : E ↦ -‖u - y‖ ^ 2 / (2 * σ ^ 2))
      (-(1 / (2 * σ ^ 2)) • (2 • innerSL ℝ (x - u))) x := by
    have heq : (fun y : E ↦ -‖u - y‖ ^ 2 / (2 * σ ^ 2)) =
        fun y : E ↦ -(1 / (2 * σ ^ 2)) * ‖y - u‖ ^ 2 := by
      ext y; rw [norm_sub_rev u y]; ring
    rw [heq]
    exact hnorm.const_mul (-(1 / (2 * σ ^ 2)))
  have hexp := (Real.hasDerivAt_exp (-‖u - x‖ ^ 2 / (2 * σ ^ 2))).comp_hasFDerivAt x hnorm'
  refine hexp.congr_fderiv ?_
  ext h
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, inner_sub_left,
    gaussianWeight_def]
  ring

omit [MeasurableSpace E] [InnerProductSpace ℝ E] in
private lemma gaussianWeight_div_sq_mul_norm_sub_le {σ : ℝ} (hσ : σ ≠ 0) (x u : E) :
    (gaussianWeight σ u x / σ ^ 2) * ‖u - x‖ ≤ |σ|⁻¹ := by
  have hσ_pos : 0 < |σ| := abs_pos.mpr hσ
  let r : ℝ := ‖u - x‖ / |σ|
  have h_exp : r * Real.exp (-r ^ 2 / 2) ≤ 1 := by
    have hpoly : r ≤ 1 + r ^ 2 / 2 := by nlinarith [sq_nonneg (r - 1)]
    have hexp : 1 + r ^ 2 / 2 ≤ Real.exp (r ^ 2 / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (r ^ 2 / 2)
    have hmul := mul_le_mul_of_nonneg_right (hpoly.trans hexp) (Real.exp_pos (-r ^ 2 / 2)).le
    rwa [← Real.exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, Real.exp_zero] at hmul
  have heq :
      (gaussianWeight σ u x / σ ^ 2) * ‖u - x‖ = |σ|⁻¹ * (r * Real.exp (-r ^ 2 / 2)) := by
    rw [gaussianWeight_def]
    have harg : -‖u - x‖ ^ 2 / (2 * σ ^ 2) = -r ^ 2 / 2 := by
      dsimp only [r]
      rw [div_pow, sq_abs]
      field_simp [hσ]
    rw [harg]
    dsimp only [r]
    rw [← sq_abs σ]
    field_simp [hσ]
  rw [heq]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hσ_pos.le) h_exp

/-- Integrability of $u \mapsto w_\sigma(u, x) u$ for any finite measure $\nu$ and $\sigma \ne 0$.
-/
theorem integrable_gaussianWeight_smul [OpensMeasurableSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasure ν] {σ : ℝ} (hσ : σ ≠ 0) (x : E) :
    Integrable (fun u : E ↦ gaussianWeight σ u x • u) ν := by
  have hcont : Continuous (fun u : E ↦ gaussianWeight σ u x • u) :=
    (continuous_gaussianWeight_left σ x).smul continuous_id
  refine Integrable.of_bound hcont.aestronglyMeasurable (|σ| + ‖x‖) (ae_of_all _ fun u ↦ ?_)
  have hw_nn : 0 ≤ gaussianWeight σ u x := gaussianWeight_nonneg σ u x
  have hsub := gaussianWeight_div_sq_mul_norm_sub_le hσ x u
  have h1 : gaussianWeight σ u x * ‖u - x‖ ≤ |σ| := by
    have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg σ)
    have h_l : σ ^ 2 * ((gaussianWeight σ u x / σ ^ 2) * ‖u - x‖) =
        gaussianWeight σ u x * ‖u - x‖ := by field_simp [hσ]
    have h_r : σ ^ 2 * |σ|⁻¹ = |σ| := by
      rw [← sq_abs σ, sq, mul_assoc, mul_inv_cancel₀ (abs_pos.mpr hσ).ne', mul_one]
    linarith
  have hu_le : ‖u‖ ≤ ‖u - x‖ + ‖x‖ := by
    have := norm_add_le (u - x) x
    rwa [sub_add_cancel] at this
  rw [norm_smul, Real.norm_of_nonneg hw_nn]
  calc gaussianWeight σ u x * ‖u‖
      ≤ gaussianWeight σ u x * (‖u - x‖ + ‖x‖) := mul_le_mul_of_nonneg_left hu_le hw_nn
    _ = gaussianWeight σ u x * ‖u - x‖ + gaussianWeight σ u x * ‖x‖ := by ring
    _ ≤ |σ| + 1 * ‖x‖ := add_le_add h1
        (mul_le_mul_of_nonneg_right (gaussianWeight_le_one σ u x) (norm_nonneg x))
    _ = |σ| + ‖x‖ := by ring

/-- Differentiation under the integral sign for $Z_\sigma(x) = \int w_\sigma(u, x)\, d\nu(u)$:
for any finite measure $\nu$ and $\sigma \ne 0$, the Fréchet derivative of $Z_\sigma$ at $x$ is
$h \mapsto \langle \int \frac{w_\sigma(u, x)}{\sigma^2} (u - x)\, d\nu(u), h \rangle$. -/
theorem hasFDerivAt_partitionFun [OpensMeasurableSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (ν : Measure E) [IsFiniteMeasure ν] {σ : ℝ} (hσ : σ ≠ 0) (x : E) :
    HasFDerivAt (partitionFun ν σ)
      (innerSL ℝ (∫ u, (gaussianWeight σ u x / σ ^ 2) • (u - x) ∂ν)) x := by
  let g : E → E → E := fun y u ↦ (gaussianWeight σ u y / σ ^ 2) • (u - y)
  let F' : E → E → StrongDual ℝ E := fun y u ↦ innerSL ℝ (g y u)
  have hg_cont : Continuous (g x) :=
    ((continuous_gaussianWeight_left σ x).div_const _).smul (continuous_id.sub continuous_const)
  have hg_bound : ∀ y u : E, ‖g y u‖ ≤ |σ|⁻¹ := fun y u ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (gaussianWeight_nonneg σ u y) (sq_nonneg σ))]
    exact gaussianWeight_div_sq_mul_norm_sub_le hσ y u
  have hg_int : Integrable (g x) ν :=
    Integrable.of_bound hg_cont.aestronglyMeasurable |σ|⁻¹ (ae_of_all _ (hg_bound x))
  have hF'_meas : AEStronglyMeasurable (F' x) ν :=
    ((InnerProductSpace.toDualMap ℝ E).continuous.comp hg_cont).aestronglyMeasurable
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (s := Set.univ)
    (F := fun y u ↦ gaussianWeight σ u y) (F' := F') (bound := fun _ ↦ |σ|⁻¹)
    Filter.univ_mem
    (Eventually.of_forall fun y ↦ (continuous_gaussianWeight_left σ y).aestronglyMeasurable)
    (integrable_gaussianWeight ν σ x)
    hF'_meas
    (ae_of_all _ fun u y _ ↦ by
      change ‖InnerProductSpace.toDualMap ℝ E (g y u)‖ ≤ |σ|⁻¹
      rw [(InnerProductSpace.toDualMap ℝ E).norm_map]
      exact hg_bound y u)
    (integrable_const _)
    (ae_of_all _ fun u y _ ↦ hasFDerivAt_gaussianWeight σ u y)
  have hcomm :=
    (InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap.integral_comp_comm hg_int
  change ∫ u, F' x u ∂ν = innerSL ℝ (∫ u, g x u ∂ν) at hcomm
  rwa [hcomm] at hderiv

/-- Gradient of the partition function $Z_\sigma(x)$ under $\nu$. -/
theorem hasGradientAt_partitionFun [OpensMeasurableSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (ν : Measure E) [IsFiniteMeasure ν] {σ : ℝ} (hσ : σ ≠ 0) (x : E) :
    HasGradientAt (partitionFun ν σ)
      (∫ u, (gaussianWeight σ u x / σ ^ 2) • (u - x) ∂ν) x :=
  (hasGradientAt_iff_hasFDerivAt).mpr (hasFDerivAt_partitionFun ν hσ x)

/-- Logarithmic gradient of the Gaussian-smoothed density $p(x; \sigma)$ obtained by differentiating
under the integral sign and applying the chain rule to $\log$. -/
theorem hasGradientAt_log_gaussianSmoothedDensity [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (d : ℕ) {ν : Measure E} [IsFiniteMeasure ν]
    {σ : ℝ} (hσ : σ ≠ 0) {x : E} (hZ : 0 < partitionFun ν σ x) :
    HasGradientAt (fun y ↦ Real.log (gaussianSmoothedDensity d ν σ y))
      ((partitionFun ν σ x)⁻¹ • ∫ u, (gaussianWeight σ u x / σ ^ 2) • (u - x) ∂ν) x := by
  let c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hdens_pos : 0 < gaussianSmoothedDensity d ν σ x := mul_pos hc_pos hZ
  have hdens_fderiv : HasFDerivAt (gaussianSmoothedDensity d ν σ)
      (c • InnerProductSpace.toDual ℝ E
        (∫ u, (gaussianWeight σ u x / σ ^ 2) • (u - x) ∂ν)) x := by
    have heq : gaussianSmoothedDensity d ν σ = fun y ↦ c * partitionFun ν σ y :=
      funext (gaussianSmoothedDensity_def d ν σ)
    rw [heq]
    exact (hasGradientAt_partitionFun ν hσ x).hasFDerivAt.const_smul c
  have hlog := (Real.hasDerivAt_log hdens_pos.ne').comp_hasFDerivAt x hdens_fderiv
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hlog.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, gaussianSmoothedDensity_def]
  have hne : (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) ≠ 0 := hc_pos.ne'
  dsimp only [c]
  field_simp [hne, hZ.ne']

/-- Explicit integral representation of `gaussianScore` derived from `Real.log` and differentiation
under the integral sign. -/
theorem gaussianScore_eq_inv_partitionFun_smul [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (d : ℕ) {ν : Measure E} [IsFiniteMeasure ν]
    {σ : ℝ} (hσ : σ ≠ 0) {x : E} (hZ : 0 < partitionFun ν σ x) :
    gaussianScore d ν σ x =
      (partitionFun ν σ x)⁻¹ • ∫ u, (gaussianWeight σ u x / σ ^ 2) • (u - x) ∂ν :=
  (hasGradientAt_log_gaussianSmoothedDensity d hσ hZ).gradient

/-- **Tweedie's formula** (score-to-denoiser form): for any finite measure $\nu$ on $E$,
$\sigma \ne 0$, and $Z_\sigma(x) > 0$,
$$\nabla_x \log p(x; \sigma) = \frac{D_{\mathrm{opt}}(x; \sigma) - x}{\sigma^2}.$$ -/
theorem gaussianScore_eq_optimalDenoiser_sub_div_sq [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (d : ℕ) {ν : Measure E} [IsFiniteMeasure ν]
    {σ : ℝ} (hσ : σ ≠ 0) {x : E} (hZ : 0 < partitionFun ν σ x) :
    gaussianScore d ν σ x = (σ ^ 2)⁻¹ • (optimalDenoiser ν σ x - x) := by
  have hw := integrable_gaussianWeight ν σ x
  have hu := integrable_gaussianWeight_smul ν hσ x
  have hwx : Integrable (fun u ↦ gaussianWeight σ u x • x) ν := hw.smul_const x
  have hpt : (fun u ↦ (gaussianWeight σ u x / σ ^ 2) • (u - x)) =
      fun u ↦ (σ ^ 2)⁻¹ • (gaussianWeight σ u x • u - gaussianWeight σ u x • x) := by
    ext u
    rw [div_eq_inv_mul, ← smul_smul, smul_sub]
  rw [gaussianScore_eq_inv_partitionFun_smul d hσ hZ, hpt, integral_smul, integral_sub hu hwx,
    integral_smul_const, ← partitionFun_def, smul_comm, smul_sub,
    ← optimalDenoiser_eq_inv_partitionFun_smul, smul_smul, inv_mul_cancel₀ hZ.ne', one_smul]

/-- **Tweedie's formula** (denoiser-from-score form): for $\sigma \ne 0$ and $Z_\sigma(x) > 0$,
$$D_{\mathrm{opt}}(x; \sigma) = x + \sigma^2 \nabla_x \log p(x; \sigma).$$ -/
theorem optimalDenoiser_eq_add_sq_smul_gaussianScore [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (d : ℕ) {ν : Measure E} [IsFiniteMeasure ν]
    {σ : ℝ} (hσ : σ ≠ 0) {x : E} (hZ : 0 < partitionFun ν σ x) :
    optimalDenoiser ν σ x = x + σ ^ 2 • gaussianScore d ν σ x := by
  rw [gaussianScore_eq_optimalDenoiser_sub_div_sq d hσ hZ, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_smul, add_sub_cancel]

/-- **Rescaled Tweedie's formula with shape parameter $s_\tau$**: for $\hat{x} = s^{-1} x$ with
$\sigma \ne 0$ and $Z_\sigma(\hat{x}) > 0$,
$$\frac{D_{\mathrm{opt}}(\hat{x}; \sigma) - \hat{x}}{s \sigma^2} =
  s^{-1} \nabla_{\hat{x}} \log p(\hat{x}; \sigma).$$ -/
theorem rescaledGaussianScore_eq [OpensMeasurableSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (d : ℕ) {ν : Measure E} [IsFiniteMeasure ν] {s σ : ℝ} (hσ : σ ≠ 0)
    {x : E} (hZ : 0 < partitionFun ν σ (s⁻¹ • x)) :
    (s * σ ^ 2)⁻¹ • (optimalDenoiser ν σ (s⁻¹ • x) - s⁻¹ • x) =
      s⁻¹ • gaussianScore d ν σ (s⁻¹ • x) := by
  rw [gaussianScore_eq_optimalDenoiser_sub_div_sq d hσ hZ, smul_smul, ← mul_inv]

/-- **Reverse ODE / probability-flow drift identity**: via Tweedie's formula, for $\sigma \ne 0$,
$$-\dot{\sigma} \sigma \nabla_x \log p(x; \sigma) =
  \frac{\dot{\sigma}}{\sigma} (x - D_{\mathrm{opt}}(x; \sigma)).$$ -/
theorem reverseODEDrift_eq_optimalDenoiser [OpensMeasurableSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (d : ℕ) {ν : Measure E} [IsFiniteMeasure ν] {σ dσ : ℝ} (hσ : σ ≠ 0)
    {x : E} (hZ : 0 < partitionFun ν σ x) :
    -(dσ * σ) • gaussianScore d ν σ x = (dσ / σ) • (x - optimalDenoiser ν σ x) := by
  rw [gaussianScore_eq_optimalDenoiser_sub_div_sq d hσ hZ, smul_smul]
  have h1 : -(dσ * σ) * (σ ^ 2)⁻¹ = -(dσ / σ) := by
    field_simp [hσ]
  rw [h1, neg_smul, ← smul_neg, neg_sub]

/-- **Conditional Tweedie's formula** (`eq:si_tweedie1`, score-to-denoiser form):
$$\nabla_x \log p(x; \bar{u}, \sigma) =
  \frac{D_{\mathrm{opt}}(x; \bar{u}, \sigma) - x}{\sigma^2}.$$ -/
theorem condGaussianScore_eq_condOptimalDenoiser_sub_div_sq [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (d : ℕ) (P : X → Measure E) (ubar : X)
    [IsFiniteMeasure (P ubar)] {σ : ℝ} (hσ : σ ≠ 0) {x : E}
    (hZ : 0 < condPartitionFun P σ x ubar) :
    condGaussianScore d P σ x ubar = (σ ^ 2)⁻¹ • (condOptimalDenoiser P σ x ubar - x) :=
  gaussianScore_eq_optimalDenoiser_sub_div_sq d hσ hZ

/-- **Conditional Tweedie's formula** (`eq:si_tweedie1`, denoiser-from-score form):
$$D_{\mathrm{opt}}(x; \bar{u}, \sigma) = x + \sigma^2 \nabla_x \log p(x; \bar{u}, \sigma).$$ -/
theorem condOptimalDenoiser_eq_add_sq_smul_condGaussianScore [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (d : ℕ) (P : X → Measure E) (ubar : X)
    [IsFiniteMeasure (P ubar)] {σ : ℝ} (hσ : σ ≠ 0) {x : E}
    (hZ : 0 < condPartitionFun P σ x ubar) :
    condOptimalDenoiser P σ x ubar = x + σ ^ 2 • condGaussianScore d P σ x ubar :=
  optimalDenoiser_eq_add_sq_smul_gaussianScore d hσ hZ

/-- **Conditional reverse ODE drift identity**:
$$-\dot{\sigma} \sigma \nabla_x \log p(x; \bar{u}, \sigma) =
  \frac{\dot{\sigma}}{\sigma} (x - D_{\mathrm{opt}}(x; \bar{u}, \sigma)).$$ -/
theorem condReverseODEDrift_eq_condOptimalDenoiser [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] (d : ℕ) (P : X → Measure E) (ubar : X)
    [IsFiniteMeasure (P ubar)] {σ dσ : ℝ} (hσ : σ ≠ 0) {x : E}
    (hZ : 0 < condPartitionFun P σ x ubar) :
    -(dσ * σ) • condGaussianScore d P σ x ubar =
      (dσ / σ) • (x - condOptimalDenoiser P σ x ubar) :=
  reverseODEDrift_eq_optimalDenoiser d hσ hZ

end PosteriorAndTweedie

/-! ### 3. Characterization of the Optimal Denoiser -/

section OptimalDenoiserCharacterization

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- **Posterior orthogonality identity**: for any vector $v \in E$,
$$\int \langle D_{\mathrm{opt}}(w; \sigma) - u, v \rangle \, dq_\sigma(u; w) = 0.$$ -/
theorem integral_inner_optimalDenoiser_sub_eq_zero [CompleteSpace E]
    {ν : Measure E} {σ : ℝ} {w : E} (hZ : 0 < partitionFun ν σ w)
    (hu : Integrable (fun u ↦ u) (posteriorMeasure ν σ w)) (v : E) :
    ∫ u, ⟪optimalDenoiser ν σ w - u, v⟫ ∂posteriorMeasure ν σ w = 0 := by
  have : IsProbabilityMeasure (posteriorMeasure ν σ w) :=
    isProbabilityMeasure_posteriorMeasure_of_pos hZ
  have hpt : (fun u ↦ ⟪optimalDenoiser ν σ w - u, v⟫) =
      fun u ↦ -⟪v, u - optimalDenoiser ν σ w⟫ := by
    ext u
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  rw [hpt, integral_neg, optimalDenoiser_def,
    integral_inner_const_sub_mean_eq_zero hu v, neg_zero]

/-- **Conditional posterior orthogonality identity**:
$$\int \langle D_{\mathrm{opt}}(w; \bar{u}, \sigma) - u, \psi(w) \rangle \,
  dq_\sigma(u; w, \bar{u}) = 0.$$ -/
theorem integral_inner_condOptimalDenoiser_sub_eq_zero [CompleteSpace E]
    (P : X → Measure E) (ubar : X) {σ : ℝ} {w : E}
    (hZ : 0 < condPartitionFun P σ w ubar)
    (hu : Integrable (fun u ↦ u) (condPosteriorMeasure P σ w ubar)) (ψ : E → E) :
    ∫ u, ⟪condOptimalDenoiser P σ w ubar - u, ψ w⟫ ∂condPosteriorMeasure P σ w ubar = 0 :=
  integral_inner_optimalDenoiser_sub_eq_zero hZ hu (ψ w)

/-- **Pointwise posterior $L^2$-optimality of the optimal denoiser**: for any
candidate value $d \in E$,
$$\int \|d - u\|^2 \, dq_\sigma(u; w) -
  \int \|D_{\mathrm{opt}}(w; \sigma) - u\|^2 \, dq_\sigma(u; w)
  = \|d - D_{\mathrm{opt}}(w; \sigma)\|^2.$$ -/
theorem posteriorDenoisingLoss_sub_optimalDenoiser [CompleteSpace E]
    {ν : Measure E} {σ : ℝ} {w : E} (hZ : 0 < partitionFun ν σ w)
    (hu : Integrable (fun u ↦ u) (posteriorMeasure ν σ w))
    (hu2 : Integrable (fun u ↦ ‖u - optimalDenoiser ν σ w‖ ^ 2) (posteriorMeasure ν σ w))
    (d : E) :
    (∫ u, ‖d - u‖ ^ 2 ∂posteriorMeasure ν σ w) -
      (∫ u, ‖optimalDenoiser ν σ w - u‖ ^ 2 ∂posteriorMeasure ν σ w) =
      ‖d - optimalDenoiser ν σ w‖ ^ 2 := by
  have : IsProbabilityMeasure (posteriorMeasure ν σ w) :=
    isProbabilityMeasure_posteriorMeasure_of_pos hZ
  have hu2' : Integrable (fun u ↦ ‖u - ∫ u', u' ∂posteriorMeasure ν σ w‖ ^ 2)
      (posteriorMeasure ν σ w) := hu2
  have h1 := ensembleMSE_eq_bias_sq_add_variance (μ := posteriorMeasure ν σ w) hu hu2' d
  rw [ensembleMSE_def, ensembleVariance_def] at h1
  change (∫ u, ‖d - u‖ ^ 2 ∂posteriorMeasure ν σ w) =
    ‖d - optimalDenoiser ν σ w‖ ^ 2 +
      ∫ u, ‖u - optimalDenoiser ν σ w‖ ^ 2 ∂posteriorMeasure ν σ w at h1
  have hrev : (∫ u, ‖optimalDenoiser ν σ w - u‖ ^ 2 ∂posteriorMeasure ν σ w) =
      ∫ u, ‖u - optimalDenoiser ν σ w‖ ^ 2 ∂posteriorMeasure ν σ w := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [norm_sub_rev]
  linarith

omit [InnerProductSpace ℝ E] in
/-- Denoising loss functional
$$\mathcal{J}(D) = \mathbb{E}_{(u, \bar{u}) \sim \mu} \mathbb{E}_{\eta \sim \gamma}
  [\|D(u + \eta, \bar{u}) - u\|^2].$$ -/
def denoisingLoss [MeasurableSpace X] (μ : Measure (E × X)) (γ : Measure E) (D : E × X → E) : ℝ :=
  ∫ p, ∫ η, ‖D (p.1 + η, p.2) - p.1‖ ^ 2 ∂γ ∂μ

omit [InnerProductSpace ℝ E] in
theorem denoisingLoss_def [MeasurableSpace X] (μ : Measure (E × X)) (γ : Measure E)
    (D : E × X → E) :
    denoisingLoss μ γ D = ∫ p, ∫ η, ‖D (p.1 + η, p.2) - p.1‖ ^ 2 ∂γ ∂μ :=
  rfl

omit [InnerProductSpace ℝ E] in
theorem denoisingLoss_nonneg [MeasurableSpace X] (μ : Measure (E × X)) (γ : Measure E)
    (D : E × X → E) :
    0 ≤ denoisingLoss μ γ D :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

omit [InnerProductSpace ℝ E] in
/-- Partition function for a Dirac measure $\delta_{u_0}$ equals $w_\sigma(u_0, w)$. -/
@[simp, grind =]
theorem partitionFun_dirac [OpensMeasurableSpace E] (u₀ : E) (σ : ℝ) (w : E) :
    partitionFun (Measure.dirac u₀) σ w = gaussianWeight σ u₀ w :=
  integral_dirac' _ u₀ (continuous_gaussianWeight_left σ w).stronglyMeasurable

omit [InnerProductSpace ℝ E] in
/-- **Posterior measure for a Dirac prior**: if the prior distribution is a Dirac mass
$\delta_{u_0}$, then $q_\sigma(\cdot; w) = \delta_{u_0}$ for all $w$ and $\sigma$. -/
@[simp, grind =]
theorem posteriorMeasure_dirac [OpensMeasurableSpace E] (u₀ : E) (σ : ℝ) (w : E) :
    posteriorMeasure (Measure.dirac u₀) σ w = Measure.dirac u₀ := by
  have hmeas : Measurable (fun u ↦ ENNReal.ofReal (gaussianWeight σ u w)) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianWeight_left σ w).measurable
  have hpos : 0 < gaussianWeight σ u₀ w := gaussianWeight_pos σ u₀ w
  ext s hs
  rw [posteriorMeasure_def, partitionFun_dirac, smul_apply, withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_dirac' _ (hmeas.indicator hs), smul_eq_mul]
  by_cases hmem : u₀ ∈ s
  · simp [Set.indicator_of_mem hmem, Measure.dirac_apply' u₀ hs,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · simp [Set.indicator_of_notMem hmem, Measure.dirac_apply' u₀ hs]

/-- **Optimal denoiser for a Dirac prior**: if the prior is $\delta_{u_0}$, then
$D_{\mathrm{opt}}(w; \sigma) = u_0$ for all $w$ and $\sigma$. -/
@[simp, grind =]
theorem optimalDenoiser_dirac [OpensMeasurableSpace E] [CompleteSpace E]
    (u₀ : E) (σ : ℝ) (w : E) :
    optimalDenoiser (Measure.dirac u₀) σ w = u₀ := by
  rw [optimalDenoiser_def, posteriorMeasure_dirac, integral_dirac]

omit [InnerProductSpace ℝ E] in
/-- **Conditional posterior and optimal denoiser for a deterministic Dirac prior**: if
$P(\cdot \mid \bar{u}) = \delta_{\mathcal{F}(\bar{u})}$ is deterministic, then
$q_\sigma(\cdot; w, \bar{u}) = \delta_{\mathcal{F}(\bar{u})}$ and
$D_{\mathrm{opt}}(w; \bar{u}, \sigma) = \mathcal{F}(\bar{u})$ for all $w, \bar{u}, \sigma$. -/
theorem condPosteriorMeasure_dirac [OpensMeasurableSpace E] (F : X → E) (σ : ℝ) (w : E)
    (ubar : X) :
    condPosteriorMeasure (fun x ↦ Measure.dirac (F x)) σ w ubar = Measure.dirac (F ubar) :=
  posteriorMeasure_dirac (F ubar) σ w

theorem condOptimalDenoiser_dirac [OpensMeasurableSpace E] [CompleteSpace E]
    (F : X → E) (σ : ℝ) (w : E) (ubar : X) :
    condOptimalDenoiser (fun x ↦ Measure.dirac (F x)) σ w ubar = F ubar :=
  optimalDenoiser_dirac (F ubar) σ w

/-- **Bounded-support range bound for the optimal denoiser**: if $\nu$ is supported in the closed
ball $\{u \in E \mid \|u\| \le M\}$ ($0 \le M$), then $\|D_{\mathrm{opt}}(w; \sigma)\| \le M$ for
all $w \in E$ and $\sigma \in \mathbb{R}$. -/
theorem norm_optimalDenoiser_le_of_ae_norm_le {ν : Measure E} {M : ℝ} (hM : 0 ≤ M)
    (hsupp : ∀ᵐ u ∂ν, ‖u‖ ≤ M) (σ : ℝ) (w : E) :
    ‖optimalDenoiser ν σ w‖ ≤ M := by
  by_cases hZ : 0 < partitionFun ν σ w
  · have : IsProbabilityMeasure (posteriorMeasure ν σ w) :=
      isProbabilityMeasure_posteriorMeasure_of_pos hZ
    have hsupp_post : ∀ᵐ u ∂posteriorMeasure ν σ w, ‖u‖ ≤ M := by
      have hac1 : ν.withDensity (fun u ↦ ENNReal.ofReal (gaussianWeight σ u w)) ≪ ν :=
        withDensity_absolutelyContinuous ν _
      have hac2 : posteriorMeasure ν σ w ≪
          ν.withDensity (fun u ↦ ENNReal.ofReal (gaussianWeight σ u w)) :=
        Measure.smul_absolutelyContinuous
      exact (hac2.trans hac1).ae_le hsupp
    have hle := norm_integral_le_of_norm_le_const (μ := posteriorMeasure ν σ w) (f := id) hsupp_post
    simpa [optimalDenoiser_def, probReal_univ] using hle
  · have hZ0 : partitionFun ν σ w = 0 :=
      le_antisymm (not_lt.mp hZ) (partitionFun_nonneg ν σ w)
    have hpost0 : posteriorMeasure ν σ w = 0 := by
      simp [posteriorMeasure_def, hZ0]
    simpa [optimalDenoiser_def, hpost0] using hM

/-- **Bounded-support range bound for the conditional optimal denoiser**: if
$P(\cdot \mid \bar{u})$ is supported in $\{u \mid \|u\| \le M\}$ ($0 \le M$), then
$\|D_{\mathrm{opt}}(w; \bar{u}, \sigma)\| \le M$ for all $w \in E$ and $\sigma \in \mathbb{R}$. -/
theorem norm_condOptimalDenoiser_le_of_ae_norm_le (P : X → Measure E) (ubar : X) {M : ℝ}
    (hM : 0 ≤ M) (hsupp : ∀ᵐ u ∂P ubar, ‖u‖ ≤ M) (σ : ℝ) (w : E) :
    ‖condOptimalDenoiser P σ w ubar‖ ≤ M :=
  norm_optimalDenoiser_le_of_ae_norm_le hM hsupp σ w

end OptimalDenoiserCharacterization

end Papers.arxiv_2409_18359
