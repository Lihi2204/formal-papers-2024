module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Rodemann, "Towards Bayesian Data
   Selection", arXiv:2406.12560 (v2), https://arxiv.org/abs/2406.12560v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.CredibleConfidence
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2406_12560.DecisionProblem

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pseudo-Label Likelihood, Pseudo Posterior Predictive, and Importance Sampling

This module formalizes the Bayesian pseudo-label selection (BPLS) results of Julian Rodemann,
"Towards Bayesian Data Selection" (`arXiv:2406.12560v2`):

1. **Pseudo-label likelihood utility** (`pseudoLabelLikelihood`, `pseudoLabelDecisionProblem`):
   defining $u((z, \mathcal{Y}), \theta) = p(\mathcal{D} \cup (z, \hat{y}(z)) \mid \theta, M)$
   on the unlabeled action space $\mathbb{A}_{\mathcal{U}}$.
2. **Prior and posterior predictive densities** (`marginalDensity`, `bayesPosteriorMeasure`):
   integrating parametric likelihoods against a belief distribution $\pi$ on $\Theta$, updating
   $\pi_0$ to the Bayesian posterior $p(\theta \mid \mathcal{D})$ via Bayes' rule, and bridging to
   `ProbabilityTheory.priorPredictive`.
3. **Pseudo posterior predictive theorem**
   (`pseudoLabelDecisionProblem_bayesCriterion_eq_marginalDensity`,
   `pseudoLabelDecisionProblem_bayesCriterion_posterior`,
   `pseudoLabelDecisionProblem_bayesCriterion_cond_eq_posteriorPredictive`,
   `pseudoLabelDecisionProblem_bayesCriterion_iid_eq_posteriorPredictive`,
   `isBayesOptimal_posteriorPredictive_iff_jointPriorPredictive`): proving that under the posterior
   $\pi(\theta) = p(\theta \mid \mathcal{D})$, the Bayes criterion $\Phi(a, \pi)$ yields the
   pseudo posterior predictive criterion and preserves Bayes-optimal selection over
   $\mathbb{A}_{\mathcal{U}}$.
4. **Laplace approximation, superset criteria, and inverse probability weighting**
   (`laplaceBayesCriterion`, `optimisticSupersetCriterion`, `pessimisticSupersetCriterion`,
   `selectionInclusionProb`, `ipwEstimator`, `integral_ipwEstimator_eq_sum`): the
   Fisher-information Laplace score
   $\ell(\hat{\theta}) - \frac{1}{2}\log |\mathcal{I}(\hat{\theta})|$, max-max vs min-max superset
   ordering, normalized inclusion probabilities, and unbiased Horvitz–Thompson inverse probability
   weighting, together with a concrete binary non-vacuity check.

## Main declarations

- `Papers.arxiv_2406_12560.pseudoLabelLikelihood`,
  `Papers.arxiv_2406_12560.pseudoLabelDecisionProblem`: Definition 2, pseudo-label likelihood
  utility and induced decision problem $(\mathbb{A}_{\mathcal{U}}, \Theta, u)$.
- `Papers.arxiv_2406_12560.marginalDensity`,
  `Papers.arxiv_2406_12560.bayesPosteriorMeasure`: marginal predictive density and Bayesian
  posterior measure update.
- `Papers.arxiv_2406_12560.pseudoLabelDecisionProblem_bayesCriterion_eq_marginalDensity`,
  `Papers.arxiv_2406_12560.pseudoLabelDecisionProblem_bayesCriterion_posterior`,
  `Papers.arxiv_2406_12560.pseudoLabelDecisionProblem_bayesCriterion_cond_eq_posteriorPredictive`,
  `Papers.arxiv_2406_12560.pseudoLabelDecisionProblem_bayesCriterion_iid_eq_posteriorPredictive`:
  Theorem 1 and Appendix proof.
- `Papers.arxiv_2406_12560.laplaceBayesCriterion`,
  `Papers.arxiv_2406_12560.optimisticSupersetCriterion`,
  `Papers.arxiv_2406_12560.pessimisticSupersetCriterion`: Section 3 approximations and superset
  decision criteria.
- `Papers.arxiv_2406_12560.selectionInclusionProb`,
  `Papers.arxiv_2406_12560.ipwEstimator`,
  `Papers.arxiv_2406_12560.integral_ipwEstimator_eq_sum`: Section 4 inclusion probabilities and
  unbiased inverse probability weighting.

## Source correspondence

- `sample.tex`: `\label{def:pseud-lik}` (Definition 2,
  Pseudo-Label Likelihood as Utility), `\label{th:ppp}` (Theorem 1, Pseudo Posterior Predictive),
  `\label{app:theorem}` (Appendix proof of Theorem 1), Section 3 (`\label{sec:BPLS}` Laplace and
  superset remarks), Section 4 (inclusion probabilities and inverse probability weighting).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_12560

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Pseudo-Label Likelihood as Utility (Definition 2) -/

section PseudoLabelLikelihood

variable {𝒳 𝒴 Θ : Type*}

/-- Pseudo-label likelihood utility
$u((z, \mathcal{Y}), \theta) = p(\mathcal{D} \cup (z, \hat{y}(z)) \mid \theta, M)$
evaluating the joint likelihood `ℓ θ` of the augmented dataset `augmentLabeled D yHat z`
at parameter state $\theta \in \Theta$. -/
@[expose]
def pseudoLabelLikelihood {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (ℓ : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) {U : Fin k → 𝒳}
    (a : UnlabeledAction 𝒴 U) (θ : Θ) : ℝ :=
  ℓ θ (augmentLabeled D yHat a.feature)

/-- Unfolding formula for `pseudoLabelLikelihood`. -/
theorem pseudoLabelLikelihood_def {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (ℓ : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) {U : Fin k → 𝒳}
    (a : UnlabeledAction 𝒴 U) (θ : Θ) :
    pseudoLabelLikelihood D yHat ℓ a θ = ℓ θ (augmentLabeled D yHat a.feature) := rfl

/-- Pointwise evaluation of `pseudoLabelLikelihood` at the $i$-th unlabeled candidate. -/
@[simp]
theorem pseudoLabelLikelihood_ofIndex {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (ℓ : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳) (i : Fin k) (θ : Θ) :
    pseudoLabelLikelihood D yHat ℓ (UnlabeledAction.ofIndex U i) θ =
      ℓ θ (augmentLabeled D yHat (U i)) := rfl

/-- The pseudo-label selection decision problem $(\mathbb{A}_{\mathcal{U}}, \Theta, u)$ induced by
the pseudo-label likelihood utility. -/
@[expose]
def pseudoLabelDecisionProblem {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (ℓ : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳) :
    DecisionProblem (UnlabeledAction 𝒴 U) Θ where
  utility := pseudoLabelLikelihood D yHat ℓ

/-- Unfolding formula for `pseudoLabelDecisionProblem`. -/
theorem pseudoLabelDecisionProblem_def {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (ℓ : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳) :
    pseudoLabelDecisionProblem D yHat ℓ U = ⟨pseudoLabelLikelihood D yHat ℓ⟩ := rfl

/-- Utility evaluation in `pseudoLabelDecisionProblem`. -/
@[simp]
theorem pseudoLabelDecisionProblem_utility {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (ℓ : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳)
    (a : UnlabeledAction 𝒴 U) (θ : Θ) :
    (pseudoLabelDecisionProblem D yHat ℓ U).utility a θ =
      ℓ θ (augmentLabeled D yHat a.feature) := rfl

end PseudoLabelLikelihood

/-! ### Marginal Predictive Densities, Bayes Updating, and Kernel Disintegration -/

section BayesianPredictive

variable {Θ Ω : Type*} [MeasurableSpace Θ]

/-- Marginal (predictive) density $p_\pi(d) = \int p(d \mid \theta)\,\mathrm{d}\pi(\theta)$
obtained by integrating a parametric likelihood `ℓ : Θ → Ω → ℝ` against belief measure `π`. -/
@[expose]
noncomputable def marginalDensity (π : Measure Θ) (ℓ : Θ → Ω → ℝ) (d : Ω) : ℝ :=
  ∫ θ, ℓ θ d ∂π

/-- Unfolding formula for `marginalDensity`. -/
theorem marginalDensity_def (π : Measure Θ) (ℓ : Θ → Ω → ℝ) (d : Ω) :
    marginalDensity π ℓ d = ∫ θ, ℓ θ d ∂π := rfl

/-- Nonnegativity of `marginalDensity` for nonnegative likelihoods. -/
theorem marginalDensity_nonneg (π : Measure Θ) {ℓ : Θ → Ω → ℝ} {d : Ω}
    (hnonneg : ∀ θ, 0 ≤ ℓ θ d) :
    0 ≤ marginalDensity π ℓ d :=
  integral_nonneg hnonneg

/-- Bayesian posterior measure $p(\cdot \mid d)$ given prior $\pi_0$, sample likelihood
`pD : Θ → Ω → ℝ`, and observed sample $d \in \Omega$, defined via Bayes' rule with density
$\theta \mapsto p(d \mid \theta) / p_{\pi_0}(d)$ relative to $\pi_0$. -/
@[expose]
noncomputable def bayesPosteriorMeasure (π₀ : Measure Θ) (pD : Θ → Ω → ℝ) (d : Ω) :
    Measure Θ :=
  π₀.withDensity (fun θ ↦ ENNReal.ofReal (pD θ d / marginalDensity π₀ pD d))

/-- Unfolding formula for `bayesPosteriorMeasure`. -/
theorem bayesPosteriorMeasure_def (π₀ : Measure Θ) (pD : Θ → Ω → ℝ) (d : Ω) :
    bayesPosteriorMeasure π₀ pD d =
      π₀.withDensity (fun θ ↦ ENNReal.ofReal (pD θ d / marginalDensity π₀ pD d)) := rfl

/-- Under nonnegative integrable likelihoods with positive marginal $p_{\pi_0}(d) > 0$,
`bayesPosteriorMeasure π₀ pD d` is a probability measure. -/
theorem isProbabilityMeasure_bayesPosteriorMeasure {π₀ : Measure Θ} {pD : Θ → Ω → ℝ} {d : Ω}
    (hint : Integrable (fun θ ↦ pD θ d) π₀) (hnonneg : ∀ θ, 0 ≤ pD θ d)
    (hpos : 0 < marginalDensity π₀ pD d) :
    IsProbabilityMeasure (bayesPosteriorMeasure π₀ pD d) := by
  refine ⟨?_⟩
  rw [bayesPosteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint_div : Integrable (fun θ ↦ pD θ d / marginalDensity π₀ pD d) π₀ :=
    hint.div_const (marginalDensity π₀ pD d)
  have hnonneg_div : 0 ≤ᶠ[ae π₀] fun θ ↦ pD θ d / marginalDensity π₀ pD d :=
    Filter.Eventually.of_forall fun θ ↦ div_nonneg (hnonneg θ) hpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div hnonneg_div, integral_div]
  change ENNReal.ofReal (marginalDensity π₀ pD d / marginalDensity π₀ pD d) = 1
  rw [div_self hpos.ne', ENNReal.ofReal_one]

/-- Integration against the Bayesian posterior $p(\cdot \mid d)$ equals the normalized
likelihood-weighted expectation under the prior $\pi_0$:
$\int g(\theta)\,\mathrm{d}p(\theta \mid d) =
p_{\pi_0}(d)^{-1} \int p(d \mid \theta) g(\theta)\,\mathrm{d}\pi_0(\theta)$. -/
theorem integral_bayesPosteriorMeasure {π₀ : Measure Θ} {pD : Θ → Ω → ℝ} {d : Ω}
    {g : Θ → ℝ} (hpD_meas : AEMeasurable (fun θ ↦ pD θ d) π₀)
    (hnonneg : ∀ θ, 0 ≤ pD θ d) (hpos : 0 < marginalDensity π₀ pD d) :
    ∫ θ, g θ ∂(bayesPosteriorMeasure π₀ pD d) =
      (marginalDensity π₀ pD d)⁻¹ * ∫ θ, pD θ d * g θ ∂π₀ := by
  have hae : AEMeasurable (fun θ ↦ ENNReal.ofReal (pD θ d / marginalDensity π₀ pD d)) π₀ :=
    (hpD_meas.div_const _).ennreal_ofReal
  have hlt_top : ∀ᵐ θ ∂π₀, ENNReal.ofReal (pD θ d / marginalDensity π₀ pD d) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [bayesPosteriorMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hae hlt_top]
  have hcongr :
      (fun θ ↦ (ENNReal.ofReal (pD θ d / marginalDensity π₀ pD d)).toReal • g θ) =
        fun θ ↦ (marginalDensity π₀ pD d)⁻¹ * (pD θ d * g θ) := by
    ext θ
    rw [ENNReal.toReal_ofReal (div_nonneg (hnonneg θ) hpos.le), smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hcongr, integral_const_mul]

/-- Bridge to `ProbabilityTheory.priorPredictive`: when an observation kernel `κ : Kernel Θ Ω`
has density `ℓ θ` relative to reference measure `ν`, the prior predictive `priorPredictive π κ`
has density `marginalDensity π ℓ` relative to `ν`. -/
theorem priorPredictive_eq_withDensity_marginalDensity [MeasurableSpace Ω] {π : Measure Θ}
    [SFinite π] {ν : Measure Ω} [SFinite ν] {κ : Kernel Θ Ω} {ℓ : Θ → Ω → ℝ}
    (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hℓ_nonneg : ∀ θ d, 0 ≤ ℓ θ d)
    (hint : ∀ d, Integrable (fun θ ↦ ℓ θ d) π)
    (hκ : ∀ θ, κ θ = ν.withDensity (fun d ↦ ENNReal.ofReal (ℓ θ d))) :
    priorPredictive π κ = ν.withDensity (fun d ↦ ENNReal.ofReal (marginalDensity π ℓ d)) := by
  ext A hA
  rw [priorPredictive_apply π κ hA, withDensity_apply _ hA]
  simp_rw [hκ, withDensity_apply _ hA]
  have hmeas_enn : Measurable (Function.uncurry fun θ d ↦ ENNReal.ofReal (ℓ θ d)) :=
    ENNReal.measurable_ofReal.comp hℓ_meas
  rw [lintegral_lintegral_swap hmeas_enn.aemeasurable]
  refine setLIntegral_congr_fun hA fun d _ ↦ ?_
  rw [marginalDensity_def,
    ← ofReal_integral_eq_lintegral_ofReal (hint d)
      (Filter.Eventually.of_forall fun θ ↦ hℓ_nonneg θ d)]

end BayesianPredictive

/-! ### Pseudo Posterior Predictive Theorem (Theorem 1 & Appendix A) -/

section PseudoPosteriorPredictive

variable {𝒳 𝒴 Θ : Type*} [MeasurableSpace Θ]

/-- **Appendix Equation (1)**: for any belief distribution $\pi$ on $\Theta$, the Bayes criterion
$\Phi(a, \pi) = \mathbb{E}_\pi[u(a, \theta)]$ of the pseudo-label likelihood decision problem
equals the predictive density $p_\pi(\mathcal{D} \cup (z, \hat{y}(z)))$. -/
theorem pseudoLabelDecisionProblem_bayesCriterion_eq_marginalDensity
    {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (ℓ : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳)
    (π : Measure Θ) (a : UnlabeledAction 𝒴 U) :
    (pseudoLabelDecisionProblem D yHat ℓ U).bayesCriterion π a =
      marginalDensity π ℓ (augmentLabeled D yHat a.feature) :=
  rfl

/-- **Theorem 1 — Posterior Predictive Evaluation**: when the prior $\pi_0$ is
updated to the Bayesian posterior $\pi_{\mathcal{D}} = p(\cdot \mid \mathcal{D})$ given
$\mathcal{D}$, the Bayes criterion $\Phi(a, \pi_{\mathcal{D}})$ equals the posterior expectation
$p_{\pi_{\mathcal{D}}}(\mathcal{D} \cup (z, \hat{y}(z)))$, expanding via Bayes' rule to
$p_{\pi_0}(\mathcal{D})^{-1} \int p(\mathcal{D} \mid \theta)
p(\mathcal{D} \cup (z, \hat{y}(z)) \mid \theta)\,\mathrm{d}\pi_0(\theta)$. -/
theorem pseudoLabelDecisionProblem_bayesCriterion_posterior
    {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (pD : Θ → (Fin n → 𝒳 × 𝒴) → ℝ)
    (ℓ : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳)
    {π₀ : Measure Θ} (hpD_meas : AEMeasurable (fun θ ↦ pD θ D) π₀)
    (hnonneg : ∀ θ, 0 ≤ pD θ D) (hpos : 0 < marginalDensity π₀ pD D)
    (a : UnlabeledAction 𝒴 U) :
    (pseudoLabelDecisionProblem D yHat ℓ U).bayesCriterion
        (bayesPosteriorMeasure π₀ pD D) a =
      (marginalDensity π₀ pD D)⁻¹ *
        ∫ θ, pD θ D * ℓ θ (augmentLabeled D yHat a.feature) ∂π₀ :=
  integral_bayesPosteriorMeasure hpD_meas hnonneg hpos

/-- **Conditional-Likelihood Posterior Predictive Ratio**: when the conditional pseudo-label
likelihood
$u_{\mathrm{cond}}(a, \theta) = p(\mathcal{D} \cup (z, \hat{y}(z)) \mid \mathcal{D}, \theta)$
satisfies the Bayes chain rule $p(\mathcal{D} \cup (z, \hat{y}(z)) \mid \theta) =
p(\mathcal{D} \cup (z, \hat{y}(z)) \mid \mathcal{D}, \theta) \, p(\mathcal{D} \mid \theta)$,
its posterior Bayes criterion $\Phi_{\mathrm{cond}}(a, p(\cdot \mid \mathcal{D}))$ equals the
exact posterior predictive density ratio
$p_{\pi_0}(\mathcal{D} \cup (z, \hat{y}(z))) / p_{\pi_0}(\mathcal{D})$. -/
theorem pseudoLabelDecisionProblem_bayesCriterion_cond_eq_posteriorPredictive
    {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (pD : Θ → (Fin n → 𝒳 × 𝒴) → ℝ)
    (ℓCond ℓJoint : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳)
    {π₀ : Measure Θ} (hpD_meas : AEMeasurable (fun θ ↦ pD θ D) π₀)
    (hnonneg : ∀ θ, 0 ≤ pD θ D) (hpos : 0 < marginalDensity π₀ pD D)
    (hchain : ∀ θ d', pD θ D * ℓCond θ d' = ℓJoint θ d')
    (a : UnlabeledAction 𝒴 U) :
    (pseudoLabelDecisionProblem D yHat ℓCond U).bayesCriterion
        (bayesPosteriorMeasure π₀ pD D) a =
      marginalDensity π₀ ℓJoint (augmentLabeled D yHat a.feature) /
        marginalDensity π₀ pD D := by
  rw [pseudoLabelDecisionProblem_bayesCriterion_posterior D yHat pD ℓCond U
    hpD_meas hnonneg hpos a]
  simp_rw [hchain]
  rw [div_eq_inv_mul, marginalDensity_def, marginalDensity_def]

/-- **Conditionally Independent Observation Factorization**: under conditional independence
$p(\mathcal{D} \cup (z, \hat{y}(z)) \mid \theta) =
p(\mathcal{D} \mid \theta) \, p_1((z, \hat{y}(z)) \mid \theta)$,
integrating the single-point likelihood $p_1((z, \hat{y}(z)) \mid \theta)$ against the posterior
$p(\theta \mid \mathcal{D})$ yields the posterior predictive ratio
$p_{\pi_0}(\mathcal{D} \cup (z, \hat{y}(z))) / p_{\pi_0}(\mathcal{D})$. -/
theorem pseudoLabelDecisionProblem_bayesCriterion_iid_eq_posteriorPredictive
    {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (pD : Θ → (Fin n → 𝒳 × 𝒴) → ℝ)
    (pOne : Θ → 𝒳 × 𝒴 → ℝ)
    (ℓJoint : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳)
    {π₀ : Measure Θ} (hpD_meas : AEMeasurable (fun θ ↦ pD θ D) π₀)
    (hnonneg : ∀ θ, 0 ≤ pD θ D) (hpos : 0 < marginalDensity π₀ pD D)
    (hiid : ∀ θ z, pD θ D * pOne θ (z, yHat z) = ℓJoint θ (augmentLabeled D yHat z))
    (a : UnlabeledAction 𝒴 U) :
    (∫ θ, pOne θ (a.feature, yHat a.feature) ∂(bayesPosteriorMeasure π₀ pD D)) =
      marginalDensity π₀ ℓJoint (augmentLabeled D yHat a.feature) /
        marginalDensity π₀ pD D := by
  rw [integral_bayesPosteriorMeasure hpD_meas hnonneg hpos]
  simp_rw [hiid]
  rw [div_eq_inv_mul, marginalDensity_def, marginalDensity_def]

/-- **Equivalence of Posterior-Predictive and Prior-Predictive Optimal Action Selection**:
because the marginal evidence $p_{\pi_0}(\mathcal{D}) > 0$ does not depend on the candidate
action $a \in \mathbb{A}_{\mathcal{U}}$, maximizing the posterior predictive ratio
$p_{\pi_0}(\mathcal{D} \cup (z, \hat{y}(z))) / p_{\pi_0}(\mathcal{D})$ over
$\mathbb{A}_{\mathcal{U}}$ is equivalent to Bayes-optimality in
`(pseudoLabelDecisionProblem D yHat ℓJoint U, π₀)`. -/
theorem isBayesOptimal_posteriorPredictive_iff_jointPriorPredictive
    {n k : ℕ} (D : Fin n → 𝒳 × 𝒴) (yHat : 𝒳 → 𝒴)
    (pD : Θ → (Fin n → 𝒳 × 𝒴) → ℝ)
    (ℓJoint : Θ → (Fin (n + 1) → 𝒳 × 𝒴) → ℝ) (U : Fin k → 𝒳)
    (π₀ : Measure Θ) (hpos : 0 < marginalDensity π₀ pD D)
    (aStar : UnlabeledAction 𝒴 U) :
    (∀ a : UnlabeledAction 𝒴 U,
      marginalDensity π₀ ℓJoint (augmentLabeled D yHat a.feature) / marginalDensity π₀ pD D ≤
        marginalDensity π₀ ℓJoint (augmentLabeled D yHat aStar.feature) /
          marginalDensity π₀ pD D) ↔
      (pseudoLabelDecisionProblem D yHat ℓJoint U).IsBayesOptimal π₀ aStar := by
  simp only [DecisionProblem.isBayesOptimal_iff,
    pseudoLabelDecisionProblem_bayesCriterion_eq_marginalDensity]
  constructor
  · intro h a
    have ha := h a
    exact (div_le_div_iff_of_pos_right hpos).mp ha
  · intro h a
    exact (div_le_div_iff_of_pos_right hpos).mpr (h a)

end PseudoPosteriorPredictive

/-! ### Laplace Approximation, Superset Criteria, and Inverse Probability Weighting -/

section LaplaceSupersetAndIPW

/-- Laplace / Gaussian integral log-criterion
$\ell(\hat{\theta}) - \frac{1}{2} \log |\det \mathcal{I}(\hat{\theta})|$
approximating the marginal log-likelihood around fitted parameter $\hat{\theta}$ with Fisher
information matrix $\mathcal{I}(\hat{\theta})$. -/
@[expose]
noncomputable def laplaceBayesCriterion {q : Type*} [Fintype q] [DecidableEq q]
    (logLik : ℝ) (fisherInfo : Matrix q q ℝ) : ℝ :=
  logLik - (1 / 2 : ℝ) * Real.log |fisherInfo.det|

/-- Unfolding formula for `laplaceBayesCriterion`. -/
theorem laplaceBayesCriterion_def {q : Type*} [Fintype q] [DecidableEq q]
    (logLik : ℝ) (fisherInfo : Matrix q q ℝ) :
    laplaceBayesCriterion logLik fisherInfo =
      logLik - (1 / 2 : ℝ) * Real.log |fisherInfo.det| := rfl

/-- When $\det \mathcal{I}(\hat{\theta}) > 0$, exponentiating `laplaceBayesCriterion` yields
$\exp(\ell(\hat{\theta})) / \sqrt{\det \mathcal{I}(\hat{\theta})}$. -/
theorem exp_laplaceBayesCriterion {q : Type*} [Fintype q] [DecidableEq q]
    (logLik : ℝ) {fisherInfo : Matrix q q ℝ} (hdet : 0 < fisherInfo.det) :
    Real.exp (laplaceBayesCriterion logLik fisherInfo) =
      Real.exp logLik / Real.sqrt fisherInfo.det := by
  rw [laplaceBayesCriterion_def, abs_of_pos hdet, Real.exp_sub, div_eq_mul_inv]
  congr 2
  rw [mul_comm, Real.exp_mul, Real.exp_log hdet, Real.sqrt_eq_rpow]

/-- Optimistic (max-max) superset learning criterion $\max_{y \in \mathcal{Y}} \Phi(a, y)$
over a nonempty finite target space $\mathcal{Y}$. -/
@[expose]
noncomputable def optimisticSupersetCriterion {𝒳 𝒴 : Type*} [Finite 𝒴] [Nonempty 𝒴]
    {k : ℕ} {U : Fin k → 𝒳} (score : UnlabeledAction 𝒴 U → 𝒴 → ℝ)
    (a : UnlabeledAction 𝒴 U) : ℝ :=
  have := Fintype.ofFinite 𝒴
  Finset.sup' Finset.univ Finset.univ_nonempty (score a)

/-- Pessimistic (min-max) superset learning criterion $\min_{y \in \mathcal{Y}} \Phi(a, y)$
over a nonempty finite target space $\mathcal{Y}$. -/
@[expose]
noncomputable def pessimisticSupersetCriterion {𝒳 𝒴 : Type*} [Finite 𝒴] [Nonempty 𝒴]
    {k : ℕ} {U : Fin k → 𝒳} (score : UnlabeledAction 𝒴 U → 𝒴 → ℝ)
    (a : UnlabeledAction 𝒴 U) : ℝ :=
  have := Fintype.ofFinite 𝒴
  Finset.inf' Finset.univ Finset.univ_nonempty (score a)

/-- For every candidate action $a \in \mathbb{A}_{\mathcal{U}}$, the pessimistic superset score
is bounded above by the optimistic superset score. -/
theorem pessimisticSupersetCriterion_le_optimisticSupersetCriterion
    {𝒳 𝒴 : Type*} [Finite 𝒴] [Nonempty 𝒴] {k : ℕ} {U : Fin k → 𝒳}
    (score : UnlabeledAction 𝒴 U → 𝒴 → ℝ) (a : UnlabeledAction 𝒴 U) :
    pessimisticSupersetCriterion score a ≤ optimisticSupersetCriterion score a := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty 𝒴›
  have h1 : pessimisticSupersetCriterion score a ≤ score a y₀ := by
    unfold pessimisticSupersetCriterion
    convert Finset.inf'_le (score a) (Finset.mem_univ y₀)
  have h2 : score a y₀ ≤ optimisticSupersetCriterion score a := by
    unfold optimisticSupersetCriterion
    convert Finset.le_sup' (score a) (Finset.mem_univ y₀)
  exact h1.trans h2

/-- Normalized inclusion probability $w_i = \Phi(a_i, \pi) / \sum_{j=1}^k \Phi(a_j, \pi)$
induced by a nonnegative selection criterion `scores : Fin k → ℝ` on a finite candidate pool. -/
@[expose]
noncomputable def selectionInclusionProb {k : ℕ} (scores : Fin k → ℝ) (i : Fin k) : ℝ :=
  scores i / ∑ j : Fin k, scores j

/-- Unfolding formula for `selectionInclusionProb`. -/
theorem selectionInclusionProb_def {k : ℕ} (scores : Fin k → ℝ) (i : Fin k) :
    selectionInclusionProb scores i = scores i / ∑ j : Fin k, scores j := rfl

/-- Nonnegativity of normalized inclusion probabilities. -/
theorem selectionInclusionProb_nonneg {k : ℕ} {scores : Fin k → ℝ}
    (hnonneg : ∀ j, 0 ≤ scores j) (i : Fin k) :
    0 ≤ selectionInclusionProb scores i :=
  div_nonneg (hnonneg i) (Finset.sum_nonneg fun j _ ↦ hnonneg j)

/-- Each normalized inclusion probability lies in $[0, 1]$. -/
theorem selectionInclusionProb_le_one {k : ℕ} {scores : Fin k → ℝ}
    (hnonneg : ∀ j, 0 ≤ scores j) (hpos : 0 < ∑ j : Fin k, scores j) (i : Fin k) :
    selectionInclusionProb scores i ≤ 1 := by
  rw [selectionInclusionProb_def, div_le_one hpos]
  exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)

/-- The normalized inclusion probabilities across the unlabeled pool sum to $1$. -/
theorem sum_selectionInclusionProb {k : ℕ} {scores : Fin k → ℝ}
    (hpos : 0 < ∑ j : Fin k, scores j) :
    ∑ i : Fin k, selectionInclusionProb scores i = 1 := by
  simp_rw [selectionInclusionProb_def, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Horvitz–Thompson inverse probability weighted (IPW) estimator
$\hat{\mu}_{\mathrm{IPW}}(\omega) = \sum_{i=1}^k \frac{I_i(\omega)}{\pi_i} g(i)$
using selection indicators `inc i` and positive inclusion probabilities `prob i`. -/
@[expose]
noncomputable def ipwEstimator {Ω : Type*} {k : ℕ} (inc : Fin k → Ω → ℝ)
    (prob : Fin k → ℝ) (val : Fin k → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin k, (inc i ω / prob i) * val i

/-- Unfolding formula for `ipwEstimator`. -/
theorem ipwEstimator_def {Ω : Type*} {k : ℕ} (inc : Fin k → Ω → ℝ)
    (prob : Fin k → ℝ) (val : Fin k → ℝ) (ω : Ω) :
    ipwEstimator inc prob val ω = ∑ i : Fin k, (inc i ω / prob i) * val i := rfl

/-- Auxiliary finite-sum Bochner integrability over a `Finset`. -/
private theorem integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Auxiliary finite-sum Bochner integral linearity over a `Finset`. -/
private theorem integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    have hb_int : Integrable (f b) μ := hf b (Finset.mem_insert_self b s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hb_int (integrable_finset_sum_aux s f hs_int), ih hs_int]

/-- **Unbiasedness of Inverse Probability Weighting (Section 4)**: whenever the selection
indicators `inc i` are integrable with positive inclusion probabilities
$\pi_i = \mathbb{E}[I_i] \ne 0$, the IPW estimator is unbiased for $\sum_{i=1}^k g(i)$. -/
theorem integral_ipwEstimator_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {inc : Fin k → Ω → ℝ} {prob : Fin k → ℝ} (val : Fin k → ℝ)
    (hint : ∀ i : Fin k, Integrable (inc i) μ)
    (hmean : ∀ i : Fin k, ∫ ω, inc i ω ∂μ = prob i)
    (hprob : ∀ i : Fin k, prob i ≠ 0) :
    ∫ ω, ipwEstimator inc prob val ω ∂μ = ∑ i : Fin k, val i := by
  simp_rw [ipwEstimator_def]
  rw [integral_finset_sum_aux Finset.univ (fun i ω ↦ (inc i ω / prob i) * val i)
    (fun i _ ↦ ((hint i).div_const (prob i)).mul_const (val i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const, integral_div, hmean i, div_self (hprob i), one_mul]

/-! ### Non-Vacuity Concrete Binary Domain Check -/

/-- Concrete intended-domain non-vacuity check: on $\Theta = \mathrm{Bool}$ with uniform prior
and non-degenerate Bernoulli likelihoods, the Bayesian posterior is a probability measure and the
induced pseudo posterior predictive scores yield valid inclusion probabilities summing to $1$. -/
theorem nonvacuous_binary_pseudoPosteriorPredictive :
    let : MeasurableSpace Bool := ⊤
    let π₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let pD : Bool → (Fin 1 → Bool × Bool) → ℝ := fun θ _ ↦ if θ then 3 / 4 else 1 / 4
    let ℓ : Bool → (Fin 2 → Bool × Bool) → ℝ := fun θ d' ↦
      if θ then (if (d' 1).1 then 3 / 4 else 1 / 4) else (if (d' 1).1 then 1 / 4 else 3 / 4)
    let D : Fin 1 → Bool × Bool := fun _ ↦ (true, true)
    let U : Fin 2 → Bool := ![true, false]
    let scores : Fin 2 → ℝ := fun i ↦
      (pseudoLabelDecisionProblem D id ℓ U).bayesCriterion
        (bayesPosteriorMeasure π₀ pD D) (UnlabeledAction.ofIndex U i)
    0 < marginalDensity π₀ pD D ∧
      IsProbabilityMeasure (bayesPosteriorMeasure π₀ pD D) ∧
      (∀ i, 0 ≤ selectionInclusionProb scores i) ∧
      ∑ i : Fin 2, selectionInclusionProb scores i = 1 := by
  let : MeasurableSpace Bool := ⊤
  let π₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let pD : Bool → (Fin 1 → Bool × Bool) → ℝ := fun θ _ ↦ if θ then 3 / 4 else 1 / 4
  let ℓ : Bool → (Fin 2 → Bool × Bool) → ℝ := fun θ d' ↦
    if θ then (if (d' 1).1 then 3 / 4 else 1 / 4) else (if (d' 1).1 then 1 / 4 else 3 / 4)
  let D : Fin 1 → Bool × Bool := fun _ ↦ (true, true)
  let U : Fin 2 → Bool := ![true, false]
  let scores : Fin 2 → ℝ := fun i ↦
    (pseudoLabelDecisionProblem D id ℓ U).bayesCriterion
      (bayesPosteriorMeasure π₀ pD D) (UnlabeledAction.ofIndex U i)
  have hfin : IsFiniteMeasure π₀ := ⟨by simp [π₀]⟩
  have hm_pos : 0 < marginalDensity π₀ pD D := by
    rw [marginalDensity_def, integral_fintype Integrable.of_finite]
    simp [Measure.real, π₀, pD]
    norm_num
  have hpost : IsProbabilityMeasure (bayesPosteriorMeasure π₀ pD D) :=
    isProbabilityMeasure_bayesPosteriorMeasure Integrable.of_finite
      (fun θ ↦ by cases θ <;> norm_num [pD]) hm_pos
  have hscores_nonneg : ∀ i : Fin 2, 0 ≤ scores i := fun i ↦ by
    refine integral_nonneg fun θ ↦ ?_
    simp only [pseudoLabelDecisionProblem_utility, ℓ]
    split_ifs <;> norm_num
  have hscores_pos : 0 < ∑ j : Fin 2, scores j := by
    have h0 : 0 < scores 0 := by
      have hpost_fin : IsFiniteMeasure (bayesPosteriorMeasure π₀ pD D) := inferInstance
      dsimp only [scores]
      rw [pseudoLabelDecisionProblem_bayesCriterion_eq_marginalDensity, marginalDensity_def,
        integral_fintype Integrable.of_finite]
      simp only [Fintype.sum_bool, smul_eq_mul, UnlabeledAction.feature_ofIndex]
      have hw_true : 0 < (bayesPosteriorMeasure π₀ pD D).real {true} := by
        rw [Measure.real, bayesPosteriorMeasure_def,
          withDensity_apply _ (measurableSet_singleton true), Measure.restrict_singleton,
          lintegral_smul_measure, lintegral_dirac]
        have hd : 0 < pD true D / marginalDensity π₀ pD D :=
          div_pos (by norm_num [pD]) hm_pos
        rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le]
        have hπt : 0 < (π₀ {true}).toReal := by simp [π₀]
        exact mul_pos hπt hd
      have hw_false : 0 ≤ (bayesPosteriorMeasure π₀ pD D).real {false} := measureReal_nonneg
      have hlast0 : (augmentLabeled D id (U 0) 1).1 = true := by
        simpa [U] using congrArg Prod.fst (augmentLabeled_last D id (U 0))
      have hl_true : (0 : ℝ) < ℓ true (augmentLabeled D id (U 0)) := by
        simp only [ℓ, hlast0, ↓reduceIte]
        norm_num
      have hl_false : (0 : ℝ) ≤ ℓ false (augmentLabeled D id (U 0)) := by
        simp only [ℓ, hlast0, ↓reduceIte]
        norm_num
      nlinarith
    have h1 : 0 ≤ scores 1 := hscores_nonneg 1
    rw [Fin.sum_univ_two]
    linarith
  exact ⟨hm_pos, hpost, fun i ↦ selectionInclusionProb_nonneg hscores_nonneg i,
    sum_selectionInclusionProb hscores_pos⟩

end LaplaceSupersetAndIPW

end Papers.arxiv_2406_12560
