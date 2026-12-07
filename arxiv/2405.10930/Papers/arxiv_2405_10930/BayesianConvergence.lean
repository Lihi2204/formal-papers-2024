module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "Submodular Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2405.10930 (v1), https://arxiv.org/abs/2405.10930. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2405_10930.ObservationModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.StrongLaw

/-!
# Bayesian Belief Updates and Finite-Sample Convergence Rates

Formalizes the centralized Bayesian belief update rule, log-likelihood ratio decomposition,
finite-sample Hoeffding concentration bounds, sample-complexity thresholds, and almost-sure
asymptotic belief limits of Bhargav, Ghasemi, and Sundaram, *"Submodular Information Selection
for Hypothesis Testing with Misclassification Penalties"* (`arXiv:2405.10930v3`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_10930.bayesUnnormWeight`, `Papers.arxiv_2405_10930.bayesBelief`,
  `Papers.arxiv_2405_10930.uniformPrior`: unnormalized likelihood weights, normalized Bayesian
  belief updates, and the uniform prior distribution.
* `Papers.arxiv_2405_10930.logLikelihoodRatio`, `Papers.arxiv_2405_10930.empiricalKL`,
  `Papers.arxiv_2405_10930.log_bayesBelief_div`,
  `Papers.arxiv_2405_10930.bayesBelief_eq_mul_exp_uniform`: log-belief ratio decomposition and
  exponential representation in terms of empirical KL divergence.
* `Papers.arxiv_2405_10930.bayesBelief_eq_of_mem_obsEquivSet`: equal beliefs on
  observationally equivalent hypotheses under a uniform prior.
* `Papers.arxiv_2405_10930.abs_logLikelihoodRatio_le`,
  `Papers.arxiv_2405_10930.integral_logLikelihoodRatio`: joint log-likelihood ratio bound
  $| \mathcal{I} | L$ and expectation $-K(\theta_p, \theta_q)$.
* `Papers.arxiv_2405_10930.hoeffdingThreshold`,
  `Papers.arxiv_2405_10930.bayesBelief_fixedTime_exp_bound`,
  `Papers.arxiv_2405_10930.simHoeffdingThreshold`,
  `Papers.arxiv_2405_10930.bayesBelief_simultaneous_exp_bound`: fixed-time and simultaneous
  finite-sample exponential belief bounds.
* `Papers.arxiv_2405_10930.klMinOffDiag`, `Papers.arxiv_2405_10930.coroThreshold`,
  `Papers.arxiv_2405_10930.simCoroThreshold`,
  `Papers.arxiv_2405_10930.bayesBelief_coroThreshold`,
  `Papers.arxiv_2405_10930.bayesBelief_fixedTime_coroThreshold`,
  `Papers.arxiv_2405_10930.beliefSampleThreshold`,
  `Papers.arxiv_2405_10930.bayesBelief_eventually_le_threshold`,
  `Papers.arxiv_2405_10930.mem_obsEquivSet_of_isMax_bayesBelief`: belief-threshold sample
  complexity bounds and threshold/MAP classification membership in $F_{\theta_p}(\mathcal{I})$.
* `Papers.arxiv_2405_10930.tendsto_empiricalKL_ae`,
  `Papers.arxiv_2405_10930.tendsto_bayesBelief_of_not_mem_obsEquivSet`,
  `Papers.arxiv_2405_10930.tendsto_bayesBelief_of_mem_obsEquivSet`,
  `Papers.arxiv_2405_10930.exists_unsigned_kl_exponent_counterexample`: strong-law convergence of
  empirical KL divergence, almost-sure asymptotic belief limits, and counterexample to the
  unsigned $|K(\theta_p, \theta_q) - \varepsilon|$ exponent.

## Source correspondence

* `main.tex`:
  - Section 2: log-ratio bound, Bayesian update
    rule, Theorem 1, Corollary 1.
  - Appendix A.1–A.2 (`main.tex:468-544`): proof of Theorem 1 (`\label{eq:alpha}`, Hoeffding
    concentration) and Corollary 1.
  - Asymptotic belief limits (`main.tex:328-333, 631-656`) used in Corollaries 2 and 3.

## Formalization Notes

Statement discrepancies in `arXiv:2405.10930v1` (repaired in the theorems below):
* In Theorem 1 and Corollary 1, the single-source log-ratio
  bound $L$ from `\label{eq:kld_ratio}` yields
  $|\eta_k^{\mathcal{I}}(\theta_q)| \le |\mathcal{I}| L$ for joint observations over $\mathcal{I}$,
  rather than $\le L$, and the parameter domain requires $\delta, \varepsilon > 0$ (rather than
  $\delta, \varepsilon \in [0, 1]$ including $0$).
* Hoeffding concentration yields the signed exponent $-t(K(\theta_p, \theta_q) - \varepsilon)$
  rather than $-t|K(\theta_p, \theta_q) - \varepsilon|$; moreover, the single-step threshold
  $N(\delta, \varepsilon, L)$ gives a fixed-time, fixed-$\theta_q$ bound, whereas a simultaneous
  bound for all $t \ge M$ and all $\theta_q \notin F_{\theta_p}(\mathcal{I})$ requires a union
  bound and geometric-series threshold `simHoeffdingThreshold`.
* In Corollary 1, minimizing $|K(\theta_p, \theta_q) - \varepsilon|$ over all
  pairs $\theta_p, \theta_q \in \Theta$ includes $\theta_q \in F_{\theta_p}(\mathcal{I})$ where
  $K = 0$; the repaired sample complexity minimizes $K(\theta_p, \theta_q)$ over non-equivalent
  pairs $\theta_q \notin F_{\theta_p}(\mathcal{I})$ (`klMinOffDiag`) with
  $0 < \varepsilon < K_{\min}$.
-/

public section

namespace Papers.arxiv_2405_10930

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

section BayesianUpdates

variable {Θ D : Type*} {O : D → Type*}

/-- Unnormalized Bayesian likelihood weight $\mu_0(\theta) \prod_{k=0}^{t-1}
\ell_{\mathcal{I}}(o_{\mathcal{I}, k} \mid \theta)$ after `t` observations along path `ω`. -/
noncomputable def bayesUnnormWeight (μ₀ : Θ → ℝ) (ℓ : (i : D) → Θ → PMF (O i))
    (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) (θ : Θ) : ℝ :=
  μ₀ θ * ∏ k ∈ Finset.range t, jointLikelihood ℓ I θ (projObs I k ω)

/-- Definitional formula for `bayesUnnormWeight`. -/
theorem bayesUnnormWeight_def (μ₀ : Θ → ℝ) (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (t : ℕ) (ω : obsSampleSpace D O) (θ : Θ) :
    bayesUnnormWeight μ₀ ℓ I t ω θ =
      μ₀ θ * ∏ k ∈ Finset.range t, jointLikelihood ℓ I θ (projObs I k ω) := by
  rfl

/-- At `t = 0`, `bayesUnnormWeight` reduces to the prior weight `μ₀ θ`. -/
@[simp]
theorem bayesUnnormWeight_zero (μ₀ : Θ → ℝ) (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (ω : obsSampleSpace D O) (θ : Θ) :
    bayesUnnormWeight μ₀ ℓ I 0 ω θ = μ₀ θ := by
  simp [bayesUnnormWeight_def]

/-- One-step recurrence for `bayesUnnormWeight`. -/
theorem bayesUnnormWeight_succ (μ₀ : Θ → ℝ) (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (t : ℕ) (ω : obsSampleSpace D O) (θ : Θ) :
    bayesUnnormWeight μ₀ ℓ I (t + 1) ω θ =
      bayesUnnormWeight μ₀ ℓ I t ω θ * jointLikelihood ℓ I θ (projObs I t ω) := by
  simp only [bayesUnnormWeight_def, Finset.prod_range_succ]
  ring

/-- `bayesUnnormWeight` is nonnegative when the prior is nonnegative. -/
theorem bayesUnnormWeight_nonneg {μ₀ : Θ → ℝ} {θ : Θ} (hμ : 0 ≤ μ₀ θ)
    (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) :
    0 ≤ bayesUnnormWeight μ₀ ℓ I t ω θ := by
  rw [bayesUnnormWeight_def]
  exact mul_nonneg hμ (Finset.prod_nonneg fun _ _ ↦ jointLikelihood_nonneg ℓ I θ _)

/-- `bayesUnnormWeight` is strictly positive when the prior and all likelihoods are positive. -/
theorem bayesUnnormWeight_pos {μ₀ : Θ → ℝ} {θ : Θ} (hμ : 0 < μ₀ θ)
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ' x, 0 < (ℓ i θ' x).toReal)
    (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) :
    0 < bayesUnnormWeight μ₀ ℓ I t ω θ := by
  rw [bayesUnnormWeight_def]
  exact mul_pos hμ (Finset.prod_pos fun _ _ ↦ jointLikelihood_pos hℓ I θ _)

/-- Uniform prior $\mu_0(\theta) = |\Theta|^{-1}$ on a finite hypothesis type `Θ`. -/
noncomputable def uniformPrior (Θ : Type*) [Fintype Θ] : Θ → ℝ :=
  fun _ ↦ (Fintype.card Θ : ℝ)⁻¹

/-- Definitional formula for `uniformPrior`. -/
theorem uniformPrior_def (Θ : Type*) [Fintype Θ] (θ : Θ) :
    uniformPrior Θ θ = (Fintype.card Θ : ℝ)⁻¹ := by
  rfl

/-- The uniform prior is nonnegative. -/
theorem uniformPrior_nonneg (Θ : Type*) [Fintype Θ] (θ : Θ) : 0 ≤ uniformPrior Θ θ := by
  rw [uniformPrior_def]
  positivity

/-- On a nonempty finite hypothesis set, the uniform prior is strictly positive. -/
theorem uniformPrior_pos {Θ : Type*} [Fintype Θ] [Nonempty Θ] (θ : Θ) :
    0 < uniformPrior Θ θ := by
  rw [uniformPrior_def]
  positivity

/-- On a nonempty finite hypothesis set, the uniform prior sums to `1`. -/
theorem sum_uniformPrior_eq_one (Θ : Type*) [Fintype Θ] [Nonempty Θ] :
    ∑ θ : Θ, uniformPrior Θ θ = 1 := by
  simp only [uniformPrior_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card Θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel₀ hne

variable [Fintype Θ]

/-- Total unnormalized weight $\sum_{\theta' \in \Theta} w_t(\theta')$ is strictly positive
under positive prior and positive source likelihoods on a nonempty hypothesis set. -/
theorem sum_bayesUnnormWeight_pos [Nonempty Θ] {μ₀ : Θ → ℝ} (hμ : ∀ θ, 0 < μ₀ θ)
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ' x, 0 < (ℓ i θ' x).toReal)
    (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) :
    0 < ∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I t ω θ' :=
  Finset.sum_pos (fun θ' _ ↦ bayesUnnormWeight_pos (hμ θ') hℓ I t ω) Finset.univ_nonempty

/-- Centralized Bayesian belief $\mu_t^{\mathcal{I}}(\theta)$ after `t` observations along path
`ω` from source subset `I`, starting from prior `μ₀`. -/
noncomputable def bayesBelief (μ₀ : Θ → ℝ) (ℓ : (i : D) → Θ → PMF (O i))
    (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) (θ : Θ) : ℝ :=
  bayesUnnormWeight μ₀ ℓ I t ω θ / ∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I t ω θ'

/-- Definitional formula for `bayesBelief`. -/
theorem bayesBelief_def (μ₀ : Θ → ℝ) (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (t : ℕ) (ω : obsSampleSpace D O) (θ : Θ) :
    bayesBelief μ₀ ℓ I t ω θ =
      bayesUnnormWeight μ₀ ℓ I t ω θ / ∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I t ω θ' := by
  rfl

/-- At `t = 0`, `bayesBelief` reduces to the prior `μ₀ θ` when `∑ θ', μ₀ θ' = 1`. -/
theorem bayesBelief_zero {μ₀ : Θ → ℝ} (hsum : ∑ θ' : Θ, μ₀ θ' = 1)
    (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (ω : obsSampleSpace D O) (θ : Θ) :
    bayesBelief μ₀ ℓ I 0 ω θ = μ₀ θ := by
  simp [bayesBelief_def, hsum]

/-- Recursive Bayes update rule for `bayesBelief` under a nonnegative prior. -/
theorem bayesBelief_succ {μ₀ : Θ → ℝ} (hμ : ∀ θ', 0 ≤ μ₀ θ')
    (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) (θ : Θ) :
    bayesBelief μ₀ ℓ I (t + 1) ω θ =
      (bayesBelief μ₀ ℓ I t ω θ * jointLikelihood ℓ I θ (projObs I t ω)) /
        ∑ θ' : Θ, bayesBelief μ₀ ℓ I t ω θ' * jointLikelihood ℓ I θ' (projObs I t ω) := by
  set Z := ∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I t ω θ'
  have hw : ∀ θ', 0 ≤ bayesUnnormWeight μ₀ ℓ I t ω θ' :=
    fun θ' ↦ bayesUnnormWeight_nonneg (hμ θ') ℓ I t ω
  have hZ_nonneg : 0 ≤ Z := Finset.sum_nonneg fun θ' _ ↦ hw θ'
  by_cases hZ : Z = 0
  · have hzero : ∀ θ', bayesUnnormWeight μ₀ ℓ I t ω θ' = 0 := fun θ' ↦
      Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ hw a) |>.mp hZ θ' (Finset.mem_univ θ')
    simp [bayesBelief_def, bayesUnnormWeight_succ, hzero]
  · have hsum_eq :
        (∑ θ' : Θ, bayesBelief μ₀ ℓ I t ω θ' * jointLikelihood ℓ I θ' (projObs I t ω)) =
          (∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I (t + 1) ω θ') / Z := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun θ' _ ↦ ?_
      rw [bayesBelief_def, bayesUnnormWeight_succ]
      change (bayesUnnormWeight μ₀ ℓ I t ω θ' / Z) * jointLikelihood ℓ I θ' (projObs I t ω) =
        (bayesUnnormWeight μ₀ ℓ I t ω θ' * jointLikelihood ℓ I θ' (projObs I t ω)) / Z
      ring
    rw [bayesBelief_def, bayesUnnormWeight_succ, hsum_eq, bayesBelief_def]
    change (bayesUnnormWeight μ₀ ℓ I t ω θ * jointLikelihood ℓ I θ (projObs I t ω)) /
        (∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I (t + 1) ω θ') =
      ((bayesUnnormWeight μ₀ ℓ I t ω θ / Z) * jointLikelihood ℓ I θ (projObs I t ω)) /
        ((∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I (t + 1) ω θ') / Z)
    rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hZ]

/-- Every Bayesian belief under a nonnegative prior is nonnegative. -/
theorem bayesBelief_nonneg {μ₀ : Θ → ℝ} (hμ : ∀ θ', 0 ≤ μ₀ θ')
    (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) (θ : Θ) :
    0 ≤ bayesBelief μ₀ ℓ I t ω θ := by
  rw [bayesBelief_def]
  exact div_nonneg (bayesUnnormWeight_nonneg (hμ θ) ℓ I t ω)
    (Finset.sum_nonneg fun θ' _ ↦ bayesUnnormWeight_nonneg (hμ θ') ℓ I t ω)

/-- Under a nonnegative prior with `0 < μ₀ θ` and positive source likelihoods, `bayesBelief`
at `θ` is strictly positive. -/
theorem bayesBelief_pos {μ₀ : Θ → ℝ} (hμ : ∀ θ', 0 ≤ μ₀ θ') {θ : Θ} (hθ : 0 < μ₀ θ)
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ' x, 0 < (ℓ i θ' x).toReal)
    (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) :
    0 < bayesBelief μ₀ ℓ I t ω θ := by
  rw [bayesBelief_def]
  have hnum : 0 < bayesUnnormWeight μ₀ ℓ I t ω θ := bayesUnnormWeight_pos hθ hℓ I t ω
  have hle : bayesUnnormWeight μ₀ ℓ I t ω θ ≤ ∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I t ω θ' :=
    Finset.single_le_sum (fun θ' _ ↦ bayesUnnormWeight_nonneg (hμ θ') ℓ I t ω) (Finset.mem_univ θ)
  exact div_pos hnum (lt_of_lt_of_le hnum hle)

/-- Every Bayesian belief under a nonnegative prior is at most `1`. -/
theorem bayesBelief_le_one {μ₀ : Θ → ℝ} (hμ : ∀ θ', 0 ≤ μ₀ θ')
    (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) (θ : Θ) :
    bayesBelief μ₀ ℓ I t ω θ ≤ 1 := by
  rw [bayesBelief_def]
  have hw : ∀ θ', 0 ≤ bayesUnnormWeight μ₀ ℓ I t ω θ' :=
    fun θ' ↦ bayesUnnormWeight_nonneg (hμ θ') ℓ I t ω
  have hle : bayesUnnormWeight μ₀ ℓ I t ω θ ≤ ∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I t ω θ' :=
    Finset.single_le_sum (fun θ' _ ↦ hw θ') (Finset.mem_univ θ)
  exact div_le_one_of_le₀ hle (Finset.sum_nonneg fun θ' _ ↦ hw θ')

/-- Under positive priors and positive source likelihoods, Bayesian beliefs sum to `1`. -/
theorem sum_bayesBelief_eq_one [Nonempty Θ] {μ₀ : Θ → ℝ} (hμ : ∀ θ', 0 < μ₀ θ')
    {ℓ : (i : D) → Θ → PMF (O i)} (hℓ : ∀ i θ' x, 0 < (ℓ i θ' x).toReal)
    (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) :
    ∑ θ : Θ, bayesBelief μ₀ ℓ I t ω θ = 1 := by
  simp_rw [bayesBelief_def]
  rw [← Finset.sum_div]
  exact div_self (sum_bayesUnnormWeight_pos hμ hℓ I t ω).ne'

end BayesianUpdates

section LogRatios

variable {Θ D : Type*} {O : D → Type*}

/-- Per-step log-likelihood ratio
$\eta_k^{\mathcal{I}}(\theta_q) = \log \frac{\ell_{\mathcal{I}}(o_{\mathcal{I}, k} \mid \theta_q)}
{\ell_{\mathcal{I}}(o_{\mathcal{I}, k} \mid \theta_p)}$ at step `k`. -/
noncomputable def logLikelihoodRatio (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (θ_p θ_q : Θ) (k : ℕ) (ω : obsSampleSpace D O) : ℝ :=
  Real.log (jointLikelihood ℓ I θ_q (projObs I k ω) / jointLikelihood ℓ I θ_p (projObs I k ω))

/-- Definitional formula for `logLikelihoodRatio`. -/
theorem logLikelihoodRatio_def (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (θ_p θ_q : Θ) (k : ℕ) (ω : obsSampleSpace D O) :
    logLikelihoodRatio ℓ I θ_p θ_q k ω =
      Real.log
        (jointLikelihood ℓ I θ_q (projObs I k ω) / jointLikelihood ℓ I θ_p (projObs I k ω)) := by
  rfl

/-- Empirical KL divergence estimate
$\hat{K}(\theta_p, \theta_q) = -\frac{1}{t} \sum_{k=0}^{t-1} \eta_k^{\mathcal{I}}(\theta_q)$. -/
noncomputable def empiricalKL (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (θ_p θ_q : Θ) (t : ℕ) (ω : obsSampleSpace D O) : ℝ :=
  -((t : ℝ)⁻¹ * ∑ k ∈ Finset.range t, logLikelihoodRatio ℓ I θ_p θ_q k ω)

/-- Definitional formula for `empiricalKL`. -/
theorem empiricalKL_def (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (θ_p θ_q : Θ) (t : ℕ) (ω : obsSampleSpace D O) :
    empiricalKL ℓ I θ_p θ_q t ω =
      -((t : ℝ)⁻¹ * ∑ k ∈ Finset.range t, logLikelihoodRatio ℓ I θ_p θ_q k ω) := by
  rfl

/-- Multiplication identity `-(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω = ∑ k < t, η_k`, valid for
all `t : ℕ` including `t = 0`. -/
theorem neg_natCast_mul_empiricalKL (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (θ_p θ_q : Θ) (t : ℕ) (ω : obsSampleSpace D O) :
    -(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω =
      ∑ k ∈ Finset.range t, logLikelihoodRatio ℓ I θ_p θ_q k ω := by
  rw [empiricalKL_def]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have htr : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
    field_simp [htr]

variable [Fintype Θ]

/-- Additive decomposition of the log-belief ratio
$\log(\mu_t^{\mathcal{I}}(\theta_q) / \mu_t^{\mathcal{I}}(\theta_p))$ into initial log-prior ratio
plus cumulative log-likelihood ratios. -/
theorem log_bayesBelief_div {μ₀ : Θ → ℝ} (hμ : ∀ θ', 0 ≤ μ₀ θ') {θ_p θ_q : Θ}
    (hp : 0 < μ₀ θ_p) (hq : 0 < μ₀ θ_q) {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ' x, 0 < (ℓ i θ' x).toReal) (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O) :
    Real.log (bayesBelief μ₀ ℓ I t ω θ_q / bayesBelief μ₀ ℓ I t ω θ_p) =
      Real.log (μ₀ θ_q / μ₀ θ_p) +
        ∑ k ∈ Finset.range t, logLikelihoodRatio ℓ I θ_p θ_q k ω := by
  have hZ : ∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I t ω θ' ≠ 0 := by
    have hw : 0 < bayesUnnormWeight μ₀ ℓ I t ω θ_p := bayesUnnormWeight_pos hp hℓ I t ω
    have hle : bayesUnnormWeight μ₀ ℓ I t ω θ_p ≤ ∑ θ' : Θ, bayesUnnormWeight μ₀ ℓ I t ω θ' :=
      Finset.single_le_sum (fun θ' _ ↦ bayesUnnormWeight_nonneg (hμ θ') ℓ I t ω)
        (Finset.mem_univ θ_p)
    exact (lt_of_lt_of_le hw hle).ne'
  have hdiv :
      bayesBelief μ₀ ℓ I t ω θ_q / bayesBelief μ₀ ℓ I t ω θ_p =
        (μ₀ θ_q / μ₀ θ_p) *
          ∏ k ∈ Finset.range t,
            (jointLikelihood ℓ I θ_q (projObs I k ω) /
              jointLikelihood ℓ I θ_p (projObs I k ω)) := by
    rw [bayesBelief_def, bayesBelief_def, div_div_div_cancel_right₀ hZ,
      bayesUnnormWeight_def, bayesUnnormWeight_def, Finset.prod_div_distrib]
    ring
  have hprod_ne :
      (∏ k ∈ Finset.range t,
        (jointLikelihood ℓ I θ_q (projObs I k ω) /
          jointLikelihood ℓ I θ_p (projObs I k ω))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    exact div_ne_zero (jointLikelihood_pos hℓ I θ_q _).ne'
      (jointLikelihood_pos hℓ I θ_p _).ne'
  have hfac_ne : ∀ k ∈ Finset.range t,
      jointLikelihood ℓ I θ_q (projObs I k ω) / jointLikelihood ℓ I θ_p (projObs I k ω) ≠ 0 :=
    fun k _ ↦ div_ne_zero (jointLikelihood_pos hℓ I θ_q _).ne'
      (jointLikelihood_pos hℓ I θ_p _).ne'
  rw [hdiv, Real.log_mul (div_pos hq hp).ne' hprod_ne, Real.log_prod hfac_ne]
  rfl

/-- Exponential identity relating Bayesian beliefs under a uniform prior to empirical KL
divergence. -/
theorem bayesBelief_eq_mul_exp_uniform {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ' x, 0 < (ℓ i θ' x).toReal) (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O)
    (θ_p θ_q : Θ) :
    bayesBelief (uniformPrior Θ) ℓ I t ω θ_q =
      bayesBelief (uniformPrior Θ) ℓ I t ω θ_p *
        Real.exp (-(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω) := by
  have : Nonempty Θ := ⟨θ_p⟩
  have hbp : 0 < bayesBelief (uniformPrior Θ) ℓ I t ω θ_p :=
    bayesBelief_pos (uniformPrior_nonneg Θ) (uniformPrior_pos θ_p) hℓ I t ω
  have hbq : 0 < bayesBelief (uniformPrior Θ) ℓ I t ω θ_q :=
    bayesBelief_pos (uniformPrior_nonneg Θ) (uniformPrior_pos θ_q) hℓ I t ω
  have hprior_eq : uniformPrior Θ θ_q = uniformPrior Θ θ_p := by
    rw [uniformPrior_def, uniformPrior_def]
  have hlog :
      Real.log (bayesBelief (uniformPrior Θ) ℓ I t ω θ_q /
          bayesBelief (uniformPrior Θ) ℓ I t ω θ_p) =
        -(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω := by
    rw [log_bayesBelief_div (uniformPrior_nonneg Θ) (uniformPrior_pos θ_p)
      (uniformPrior_pos θ_q) hℓ, hprior_eq,
      div_self (uniformPrior_pos θ_p).ne', Real.log_one, zero_add,
      neg_natCast_mul_empiricalKL]
  have hexp :
      bayesBelief (uniformPrior Θ) ℓ I t ω θ_q / bayesBelief (uniformPrior Θ) ℓ I t ω θ_p =
        Real.exp (-(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω) := by
    rw [← hlog, Real.exp_log (div_pos hbq hbp)]
  rw [mul_comm]
  exact (div_eq_iff hbp.ne').mp hexp

/-- Upper bound $\mu_t^{\mathcal{I}}(\theta_q) \le \exp(-t \hat{K}(\theta_p, \theta_q))$ under a
uniform prior. -/
theorem bayesBelief_le_exp_of_uniform {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ' x, 0 < (ℓ i θ' x).toReal) (I : Finset D) (t : ℕ) (ω : obsSampleSpace D O)
    (θ_p θ_q : Θ) :
    bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
      Real.exp (-(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω) := by
  rw [bayesBelief_eq_mul_exp_uniform hℓ I t ω θ_p θ_q]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (bayesBelief_le_one (uniformPrior_nonneg Θ) ℓ I t ω θ_p)

end LogRatios

section ObsEquivBeliefs

variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
  [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]

/-- On observationally equivalent hypotheses `θ_q ∈ obsEquivSet ℓ θ_p I`, the log-likelihood
ratio vanishes identically. -/
theorem logLikelihoodRatio_eq_zero_of_mem_obsEquivSet (ℓ : (i : D) → Θ → PMF (O i))
    {I : Finset D} {θ_p θ_q : Θ} (hmem : θ_q ∈ obsEquivSet ℓ θ_p I) (k : ℕ)
    (ω : obsSampleSpace D O) :
    logLikelihoodRatio ℓ I θ_p θ_q k ω = 0 := by
  have heq := (mem_obsEquivSet_iff_forall_likelihood_eq ℓ θ_p θ_q I).mp hmem (projObs I k ω)
  rw [logLikelihoodRatio_def, heq]
  by_cases h0 : jointLikelihood ℓ I θ_p (projObs I k ω) = 0
  · simp [h0]
  · rw [div_self h0, Real.log_one]

/-- Under a uniform prior, every observationally equivalent hypothesis `θ_q ∈ obsEquivSet ℓ θ_p I`
has the same Bayesian belief as `θ_p` at every time step `t : ℕ`. -/
theorem bayesBelief_eq_of_mem_obsEquivSet (ℓ : (i : D) → Θ → PMF (O i))
    {I : Finset D} {θ_p θ_q : Θ} (hmem : θ_q ∈ obsEquivSet ℓ θ_p I) (t : ℕ)
    (ω : obsSampleSpace D O) :
    bayesBelief (uniformPrior Θ) ℓ I t ω θ_q =
      bayesBelief (uniformPrior Θ) ℓ I t ω θ_p := by
  have heq := (mem_obsEquivSet_iff_forall_likelihood_eq ℓ θ_p θ_q I).mp hmem
  have hw :
      bayesUnnormWeight (uniformPrior Θ) ℓ I t ω θ_q =
        bayesUnnormWeight (uniformPrior Θ) ℓ I t ω θ_p := by
    rw [bayesUnnormWeight_def, bayesUnnormWeight_def, uniformPrior_def]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ heq (projObs I k ω)
  rw [bayesBelief_def, bayesBelief_def, hw]

end ObsEquivBeliefs

section RatioBoundAndExpectation

variable {Θ D : Type*} {O : D → Type*}

/-- Expansion of `logLikelihoodRatio` as a sum of per-source log-likelihood ratios over `I`. -/
theorem logLikelihoodRatio_eq_sum {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (I : Finset D) (θ_p θ_q : Θ) (k : ℕ)
    (ω : obsSampleSpace D O) :
    logLikelihoodRatio ℓ I θ_p θ_q k ω =
      ∑ i : I, Real.log
        ((ℓ i.1 θ_q (projObs I k ω i)).toReal / (ℓ i.1 θ_p (projObs I k ω i)).toReal) := by
  rw [logLikelihoodRatio_def, jointLikelihood_def, jointLikelihood_def, ← Finset.prod_div_distrib]
  refine Real.log_prod fun i _ ↦ ?_
  exact div_ne_zero (hℓ i.1 θ_q _).ne' (hℓ i.1 θ_p _).ne'

/-- Under a uniform single-source log-likelihood ratio bound `L`, the joint log-likelihood ratio
over `I` is bounded in magnitude by `(I.card : ℝ) * L`. -/
theorem abs_logLikelihoodRatio_le {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    (I : Finset D) (θ_p θ_q : Θ) (k : ℕ) (ω : obsSampleSpace D O) :
    |logLikelihoodRatio ℓ I θ_p θ_q k ω| ≤ (I.card : ℝ) * L := by
  rw [logLikelihoodRatio_eq_sum hℓ]
  calc
    |∑ i : I, Real.log
        ((ℓ i.1 θ_q (projObs I k ω i)).toReal / (ℓ i.1 θ_p (projObs I k ω i)).toReal)|
        ≤ ∑ i : I, |Real.log
            ((ℓ i.1 θ_q (projObs I k ω i)).toReal / (ℓ i.1 θ_p (projObs I k ω i)).toReal)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, L := Finset.sum_le_sum fun i _ ↦ hL i.1 θ_q θ_p (projObs I k ω i)
    _ = (I.card : ℝ) * L := by simp

/-- Whenever `θ_q ∉ obsEquivSet ℓ θ_p I`, the joint log-ratio bound `(I.card : ℝ) * L` is
strictly positive. -/
theorem pos_mul_card_of_not_mem_obsEquivSet [Fintype Θ] [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    {θ_p θ_q : Θ} {I : Finset D} (hnot : θ_q ∉ obsEquivSet ℓ θ_p I) :
    0 < (I.card : ℝ) * L := by
  have hI : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    subst h0
    exact hnot (by simp)
  have hcard : 0 < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hdiff : ∃ o : ∀ i : I, O i, jointLikelihood ℓ I θ_q o ≠ jointLikelihood ℓ I θ_p o := by
    by_contra hall
    push Not at hall
    exact hnot ((mem_obsEquivSet_iff_forall_likelihood_eq ℓ θ_p θ_q I).mpr hall)
  obtain ⟨o, ho⟩ := hdiff
  have hsrc : ∃ i : I, (ℓ i.1 θ_q (o i)).toReal ≠ (ℓ i.1 θ_p (o i)).toReal := by
    by_contra hall
    push Not at hall
    apply ho
    rw [jointLikelihood_def, jointLikelihood_def]
    exact Finset.prod_congr rfl fun i _ ↦ hall i
  obtain ⟨i, hi⟩ := hsrc
  have hpos_q := hℓ i.1 θ_q (o i)
  have hpos_p := hℓ i.1 θ_p (o i)
  have hratio_ne : (ℓ i.1 θ_q (o i)).toReal / (ℓ i.1 θ_p (o i)).toReal ≠ 1 := by
    intro h1
    exact hi ((div_eq_one_iff_eq hpos_p.ne').mp h1)
  have hlog_ne : Real.log ((ℓ i.1 θ_q (o i)).toReal / (ℓ i.1 θ_p (o i)).toReal) ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · exact (div_pos hpos_q hpos_p).ne' h
    · exact hratio_ne h
    · linarith [div_pos hpos_q hpos_p]
  have hL_pos : 0 < L := lt_of_lt_of_le (abs_pos.mpr hlog_ne) (hL i.1 θ_q θ_p (o i))
  exact mul_pos hcard hL_pos

/-- Expectation of `logLikelihoodRatio` under `obsMeasure ℓ θ_p` equals
`-klDivReal ℓ I θ_p θ_q`. -/
theorem integral_logLikelihoodRatio [Fintype D] [∀ i, MeasurableSpace (O i)]
    [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)] {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (I : Finset D) (θ_p θ_q : Θ) (k : ℕ) :
    ∫ ω, logLikelihoodRatio ℓ I θ_p θ_q k ω ∂(obsMeasure ℓ θ_p) = -klDivReal ℓ I θ_p θ_q := by
  classical
  let _ : Fintype (∀ i : I, O i) := Fintype.ofFinite (∀ i : I, O i)
  let φ : (∀ i : I, O i) → ℝ :=
    fun o ↦ Real.log (jointLikelihood ℓ I θ_q o / jointLikelihood ℓ I θ_p o)
  change ∫ ω, φ (projObs I k ω) ∂(obsMeasure ℓ θ_p) = -klDivReal ℓ I θ_p θ_q
  rw [integral_comp_projObs_eq_sum ℓ θ_p I k φ, klDivReal_eq_sum_log hℓ I θ_p θ_q,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  have hp := jointLikelihood_pos hℓ I θ_p o
  have hq := jointLikelihood_pos hℓ I θ_q o
  simp only [φ]
  rw [Real.log_div hq.ne' hp.ne', Real.log_div hp.ne' hq.ne']
  ring

end RatioBoundAndExpectation

section FiniteSampleBounds

variable {Θ D : Type*} {O : D → Type*}

/-- Fixed-time Hoeffding sample threshold
$N(\delta, \varepsilon, L) = \lceil \frac{2 L^2}{\varepsilon^2} \log \frac{2}{\delta} \rceil$. -/
noncomputable def hoeffdingThreshold (L ε δ : ℝ) : ℕ :=
  Nat.ceil (2 * L ^ 2 / ε ^ 2 * Real.log (2 / δ))

/-- Definitional formula for `hoeffdingThreshold`. -/
theorem hoeffdingThreshold_def (L ε δ : ℝ) :
    hoeffdingThreshold L ε δ = Nat.ceil (2 * L ^ 2 / ε ^ 2 * Real.log (2 / δ)) := by
  rfl

/-- Simultaneous Hoeffding union-bound sample threshold summing the geometric tail over all
`t ≥ M` and `m` hypotheses:
$M(\delta, \varepsilon, L_{\mathcal{I}}, m) =
\lceil \frac{2 L_{\mathcal{I}}^2}{\varepsilon^2}
\log \frac{m}{\delta (1 - \exp(-\varepsilon^2 / (2 L_{\mathcal{I}}^2)))} \rceil$. -/
noncomputable def simHoeffdingThreshold (L_I ε δ : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil
    ((2 * L_I ^ 2 / ε ^ 2) *
      Real.log (m / (δ * (1 - Real.exp (-ε ^ 2 / (2 * L_I ^ 2))))))

/-- Definitional formula for `simHoeffdingThreshold`. -/
theorem simHoeffdingThreshold_def (L_I ε δ : ℝ) (m : ℕ) :
    simHoeffdingThreshold L_I ε δ m =
      Nat.ceil
        ((2 * L_I ^ 2 / ε ^ 2) *
          Real.log (m / (δ * (1 - Real.exp (-ε ^ 2 / (2 * L_I ^ 2)))))) := by
  rfl

variable [Fintype Θ] [Fintype D] [∀ i, MeasurableSpace (O i)] [∀ i, Finite (O i)]
  [∀ i, MeasurableSingletonClass (O i)]

private lemma measureReal_bayesBelief_gt_exp_le {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    {θ_p θ_q : Θ} {I : Finset D} (hnot : θ_q ∉ obsEquivSet ℓ θ_p I)
    {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    (obsMeasure ℓ θ_p).real
        {ω | Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε)) <
          bayesBelief (uniformPrior Θ) ℓ I t ω θ_q} ≤
      Real.exp (-(t : ℝ) * ε ^ 2 / (2 * ((I.card : ℝ) * L) ^ 2)) := by
  have : IsProbabilityMeasure (obsMeasure ℓ θ_p) := instIsProbabilityMeasureObsMeasure ℓ θ_p
  let L_I : ℝ := (I.card : ℝ) * L
  have hL_I : 0 < L_I := pos_mul_card_of_not_mem_obsEquivSet hℓ hL hnot
  let φ : (∀ i : I, O i) → ℝ :=
    fun o ↦ Real.log (jointLikelihood ℓ I θ_q o / jointLikelihood ℓ I θ_p o)
  let X : ℕ → obsSampleSpace D O → ℝ :=
    fun k ω ↦ logLikelihoodRatio ℓ I θ_p θ_q k ω -
      ∫ ω', logLikelihoodRatio ℓ I θ_p θ_q k ω' ∂(obsMeasure ℓ θ_p)
  have hX_eq : ∀ k ω, X k ω = logLikelihoodRatio ℓ I θ_p θ_q k ω + klDivReal ℓ I θ_p θ_q := by
    intro k ω
    simp only [X, integral_logLikelihoodRatio hℓ, sub_neg_eq_add]
  have h_indep : iIndepFun X (obsMeasure ℓ θ_p) := by
    have hcomp := (iIndepFun_projObs ℓ θ_p I).comp
      (fun _ o ↦ φ o + klDivReal ℓ I θ_p θ_q) (fun _ ↦ .of_discrete)
    refine hcomp.congr fun k ↦ Eventually.of_forall fun ω ↦ ?_
    exact (hX_eq k ω).symm
  let c : ℝ≥0 := (‖L_I - -L_I‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = L_I ^ 2 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add]
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  have h_subG : ∀ k < t, HasSubgaussianMGF (X k) c (obsMeasure ℓ θ_p) := by
    intro k _
    have hm : AEMeasurable (fun ω ↦ logLikelihoodRatio ℓ I θ_p θ_q k ω) (obsMeasure ℓ θ_p) :=
      ((Measurable.of_discrete (f := φ)).comp (measurable_projObs I k)).aemeasurable
    have hb : ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
        logLikelihoodRatio ℓ I θ_p θ_q k ω ∈ Set.Icc (-L_I) L_I :=
      Eventually.of_forall fun ω ↦
        abs_le.mp (abs_logLikelihoodRatio_le hℓ hL I θ_p θ_q k ω)
    exact hasSubgaussianMGF_of_mem_Icc hm hb
  have hsub :
      {ω | Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε)) <
          bayesBelief (uniformPrior Θ) ℓ I t ω θ_q} ⊆
        {ω | (t : ℝ) * ε ≤ ∑ k ∈ Finset.range t, X k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 := lt_of_lt_of_le hω (bayesBelief_le_exp_of_uniform hℓ I t ω θ_p θ_q)
    have h2 : -(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε) <
        -(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω :=
      Real.exp_lt_exp.mp h1
    rw [neg_natCast_mul_empiricalKL] at h2
    have hsum_X : ∑ k ∈ Finset.range t, X k ω =
        (∑ k ∈ Finset.range t, logLikelihoodRatio ℓ I θ_p θ_q k ω) +
          (t : ℝ) * klDivReal ℓ I θ_p θ_q := by
      simp_rw [hX_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun h_indep h_subG
    (mul_nonneg (Nat.cast_nonneg t) hε.le)
  have hexp_eq : -((t : ℝ) * ε) ^ 2 / (2 * (t : ℝ) * (c : ℝ)) =
      -(t : ℝ) * ε ^ 2 / (2 * L_I ^ 2) := by
    rw [hc_val]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have htr : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
      field_simp [htr]
  exact (measureReal_mono hsub).trans (hhoeff.trans_eq (by rw [hexp_eq]))

/-- Fixed-time finite-sample exponential belief bound: for a fixed time step
`t ≥ hoeffdingThreshold ((I.card : ℝ) * L) ε δ` and a fixed non-equivalent hypothesis `θ_q`,
with `obsMeasure ℓ θ_p`-probability at least `1 - δ` we have
$\mu_t^{\mathcal{I}}(\theta_q) \le \exp(-t(K(\theta_p, \theta_q) - \varepsilon))$. -/
theorem bayesBelief_fixedTime_exp_bound {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    {θ_p θ_q : Θ} {I : Finset D} (hnot : θ_q ∉ obsEquivSet ℓ θ_p I)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {t : ℕ}
    (ht : hoeffdingThreshold ((I.card : ℝ) * L) ε δ ≤ t) :
    1 - δ ≤ (obsMeasure ℓ θ_p).real
      {ω | bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
        Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε))} := by
  have : IsProbabilityMeasure (obsMeasure ℓ θ_p) := instIsProbabilityMeasureObsMeasure ℓ θ_p
  let L_I : ℝ := (I.card : ℝ) * L
  have hL_I : 0 < L_I := pos_mul_card_of_not_mem_obsEquivSet hℓ hL hnot
  have ht_real : 2 * L_I ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have hlog : Real.log (2 / δ) ≤ (t : ℝ) * ε ^ 2 / (2 * L_I ^ 2) := by
    have hc : 0 < ε ^ 2 / (2 * L_I ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right ht_real hc.le
    calc
      Real.log (2 / δ) = (2 * L_I ^ 2 / ε ^ 2 * Real.log (2 / δ)) * (ε ^ 2 / (2 * L_I ^ 2)) := by
        field_simp [hε.ne', hL_I.ne']
      _ ≤ (t : ℝ) * (ε ^ 2 / (2 * L_I ^ 2)) := hmul
      _ = (t : ℝ) * ε ^ 2 / (2 * L_I ^ 2) := by ring
  have hexp_le : Real.exp (-(t : ℝ) * ε ^ 2 / (2 * L_I ^ 2)) ≤ δ := by
    have hneg : -(t : ℝ) * ε ^ 2 / (2 * L_I ^ 2) ≤ Real.log (δ / 2) := by
      have hdiv : Real.log (δ / 2) = -Real.log (2 / δ) := by
        rw [Real.log_div hδ.ne' two_ne_zero, Real.log_div two_ne_zero hδ.ne']
        ring
      rw [neg_mul, neg_div]
      linarith
    calc
      Real.exp (-(t : ℝ) * ε ^ 2 / (2 * L_I ^ 2)) ≤ Real.exp (Real.log (δ / 2)) :=
        Real.exp_le_exp.mpr hneg
      _ = δ / 2 := Real.exp_log (by positivity)
      _ ≤ δ := by linarith
  have hbad :
      (obsMeasure ℓ θ_p).real
          {ω | bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
            Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε))}ᶜ ≤ δ := by
    simpa only [Set.compl_ofPred, not_le] using
      (measureReal_bayesBelief_gt_exp_le hℓ hL hnot hε t).trans hexp_le
  have hcompl := le_measureReal_sdiff (μ := obsMeasure ℓ θ_p) (s₁ := Set.univ)
    (s₂ := {ω | bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
      Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε))}ᶜ)
  have huniv : (obsMeasure ℓ θ_p).real Set.univ = 1 := by simp [Measure.real]
  rw [huniv, Set.sdiff_compl, Set.univ_inter] at hcompl
  linarith

/-- Simultaneous finite-sample exponential belief bound: for
`M ≥ simHoeffdingThreshold ((I.card : ℝ) * L) ε δ (Fintype.card Θ)`, with
`obsMeasure ℓ θ_p`-probability at least `1 - δ`, simultaneously for all `t ≥ M` and all
`θ_q ∉ obsEquivSet ℓ θ_p I`, we have
$\mu_t^{\mathcal{I}}(\theta_q) \le \exp(-t(K(\theta_p, \theta_q) - \varepsilon))$. -/
theorem bayesBelief_simultaneous_exp_bound {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    (θ_p : Θ) (I : Finset D) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {M : ℕ}
    (hM : simHoeffdingThreshold ((I.card : ℝ) * L) ε δ (Fintype.card Θ) ≤ M) :
    1 - δ ≤ (obsMeasure ℓ θ_p).real
      {ω | ∀ t ≥ M, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
        bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
          Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε))} := by
  classical
  have : IsProbabilityMeasure (obsMeasure ℓ θ_p) := instIsProbabilityMeasureObsMeasure ℓ θ_p
  have huniv_meas : (obsMeasure ℓ θ_p).real Set.univ = 1 := by simp [Measure.real]
  by_cases hne : ∃ θ₀ : Θ, θ₀ ∉ obsEquivSet ℓ θ_p I
  · obtain ⟨θ₀, hnot₀⟩ := hne
    let L_I : ℝ := (I.card : ℝ) * L
    have hL_I : 0 < L_I := pos_mul_card_of_not_mem_obsEquivSet hℓ hL hnot₀
    have hm_pos : (0 : ℝ) < (Fintype.card Θ : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨θ₀⟩)
    let r : ℝ := Real.exp (-ε ^ 2 / (2 * L_I ^ 2))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by
      have hpos : 0 < ε ^ 2 / (2 * L_I ^ 2) := by positivity
      rw [neg_div]
      linarith)
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
    let S_bad : Finset Θ := Finset.univ.filter fun θ_q ↦ θ_q ∉ obsEquivSet ℓ θ_p I
    let badEv : Θ → ℕ → Set (obsSampleSpace D O) := fun θ_q k ↦
      {ω | Real.exp (-((M + k : ℕ) : ℝ) * (klDivReal ℓ I θ_p θ_q - ε)) <
        bayesBelief (uniformPrior Θ) ℓ I (M + k) ω θ_q}
    have hcompl_eq :
        {ω | ∀ t ≥ M, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
          bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
            Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε))}ᶜ =
          ⋃ θ_q ∈ S_bad, ⋃ k : ℕ, badEv θ_q k := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, S_bad, badEv]
      constructor
      · rintro ⟨t, ht, θ_q, hnot, hlt⟩
        refine ⟨θ_q, hnot, t - M, ?_⟩
        rwa [Nat.add_sub_of_le ht]
      · rintro ⟨θ_q, hnot, k, hlt⟩
        exact ⟨M + k, Nat.le_add_right M k, θ_q, hnot, hlt⟩
    have hθ_bound : ∀ θ_q ∈ S_bad,
        (obsMeasure ℓ θ_p).real (⋃ k : ℕ, badEv θ_q k) ≤ r ^ M * (1 - r)⁻¹ := by
      intro θ_q hmem
      have hnot : θ_q ∉ obsEquivSet ℓ θ_p I := (Finset.mem_filter.mp hmem).2
      have hterm : ∀ k : ℕ,
          (obsMeasure ℓ θ_p) (badEv θ_q k) ≤ ENNReal.ofReal (r ^ M * r ^ k) := by
        intro k
        have hle := measureReal_bayesBelief_gt_exp_le hℓ hL hnot hε (M + k)
        have hpow :
            Real.exp (-((M + k : ℕ) : ℝ) * ε ^ 2 / (2 * L_I ^ 2)) = r ^ M * r ^ k := by
          simp only [r, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add]
          congr 1
          ring
        change ((obsMeasure ℓ θ_p) (badEv θ_q k)).toReal ≤
          Real.exp (-((M + k : ℕ) : ℝ) * ε ^ 2 / (2 * L_I ^ 2)) at hle
        exact ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity) |>.mpr
          (hle.trans_eq hpow)
      have hsum_geom : Summable (fun k : ℕ ↦ r ^ M * r ^ k) :=
        (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left (r ^ M)
      have htsum_val : ∑' k : ℕ, r ^ M * r ^ k = r ^ M * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
      have hle_enn :
          (obsMeasure ℓ θ_p) (⋃ k : ℕ, badEv θ_q k) ≤
            ENNReal.ofReal (r ^ M * (1 - r)⁻¹) := by
        calc
          (obsMeasure ℓ θ_p) (⋃ k : ℕ, badEv θ_q k)
              ≤ ∑' k : ℕ, (obsMeasure ℓ θ_p) (badEv θ_q k) := measure_iUnion_le _
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (r ^ M * r ^ k) := tsum_le_tsum hterm
          _ = ENNReal.ofReal (∑' k : ℕ, r ^ M * r ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_geom).symm
          _ = ENNReal.ofReal (r ^ M * (1 - r)⁻¹) := by rw [htsum_val]
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn
    have hM_real :
        (2 * L_I ^ 2 / ε ^ 2) * Real.log ((Fintype.card Θ : ℝ) / (δ * (1 - r))) ≤ (M : ℝ) := by
      simpa only [simHoeffdingThreshold_def] using (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
    have hrM_le : r ^ M ≤ δ * (1 - r) / (Fintype.card Θ : ℝ) := by
      have hc : 0 < ε ^ 2 / (2 * L_I ^ 2) := by positivity
      have hmul : Real.log ((Fintype.card Θ : ℝ) / (δ * (1 - r))) ≤
          (M : ℝ) * (ε ^ 2 / (2 * L_I ^ 2)) := by
        have hm := mul_le_mul_of_nonneg_right hM_real hc.le
        calc
          Real.log ((Fintype.card Θ : ℝ) / (δ * (1 - r)))
              = ((2 * L_I ^ 2 / ε ^ 2) *
                  Real.log ((Fintype.card Θ : ℝ) / (δ * (1 - r)))) *
                  (ε ^ 2 / (2 * L_I ^ 2)) := by field_simp [hε.ne', hL_I.ne']
          _ ≤ (M : ℝ) * (ε ^ 2 / (2 * L_I ^ 2)) := hm
      have hneg : -(M : ℝ) * (ε ^ 2 / (2 * L_I ^ 2)) ≤
          Real.log (δ * (1 - r) / (Fintype.card Θ : ℝ)) := by
        have hlog_inv :
            Real.log (δ * (1 - r) / (Fintype.card Θ : ℝ)) =
              -Real.log ((Fintype.card Θ : ℝ) / (δ * (1 - r))) := by
          rw [Real.log_div (mul_pos hδ h1mr).ne' hm_pos.ne',
            Real.log_div hm_pos.ne' (mul_pos hδ h1mr).ne']
          ring
        linarith
      calc
        r ^ M = Real.exp (-(M : ℝ) * (ε ^ 2 / (2 * L_I ^ 2))) := by
          simp only [r, ← Real.exp_nat_mul]
          congr 1
          ring
        _ ≤ Real.exp (Real.log (δ * (1 - r) / (Fintype.card Θ : ℝ))) :=
          Real.exp_le_exp.mpr hneg
        _ = δ * (1 - r) / (Fintype.card Θ : ℝ) :=
          Real.exp_log (div_pos (mul_pos hδ h1mr) hm_pos)
    have hbad_all :
        (obsMeasure ℓ θ_p).real
            {ω | ∀ t ≥ M, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
              bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
                Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε))}ᶜ ≤ δ := by
      rw [hcompl_eq]
      calc
        (obsMeasure ℓ θ_p).real (⋃ θ_q ∈ S_bad, ⋃ k : ℕ, badEv θ_q k)
            ≤ ∑ θ_q ∈ S_bad, (obsMeasure ℓ θ_p).real (⋃ k : ℕ, badEv θ_q k) :=
          measureReal_biUnion_finset_le S_bad _
        _ ≤ ∑ _θ_q ∈ S_bad, r ^ M * (1 - r)⁻¹ :=
          Finset.sum_le_sum fun θ_q hmem ↦ hθ_bound θ_q hmem
        _ = (S_bad.card : ℝ) * (r ^ M * (1 - r)⁻¹) := by simp
        _ ≤ (Fintype.card Θ : ℝ) * (r ^ M * (1 - r)⁻¹) := by
          gcongr
          exact Nat.cast_le.mpr (Finset.card_filter_le Finset.univ _)
        _ ≤ (Fintype.card Θ : ℝ) * ((δ * (1 - r) / (Fintype.card Θ : ℝ)) * (1 - r)⁻¹) := by
          gcongr
        _ = δ := by field_simp [hm_pos.ne', h1mr.ne']
    have hcompl := le_measureReal_sdiff (μ := obsMeasure ℓ θ_p) (s₁ := Set.univ)
      (s₂ := {ω | ∀ t ≥ M, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
        bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
          Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε))}ᶜ)
    rw [huniv_meas, Set.sdiff_compl, Set.univ_inter] at hcompl
    linarith
  · have huniv :
        {ω : obsSampleSpace D O | ∀ t ≥ M, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
          bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤
            Real.exp (-(t : ℝ) * (klDivReal ℓ I θ_p θ_q - ε))} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro t _ θ_q hnot
      exact absurd ⟨θ_q, hnot⟩ hne
    rw [huniv, huniv_meas]
    linarith

end FiniteSampleBounds

section CorollaryThreshold

variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]

/-- Minimum pairwise KL divergence over all observationally non-equivalent pairs
`(θ_p, θ_q)` with `θ_q ∉ obsEquivSet ℓ θ_p I`, returning `0` when all hypotheses are
observationally equivalent on `I`. -/
noncomputable def klMinOffDiag (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) : ℝ := by
  classical
  let s : Finset (Θ × Θ) := Finset.univ.filter fun p ↦ p.2 ∉ obsEquivSet ℓ p.1 I
  exact if hs : s.Nonempty then s.inf' hs fun p ↦ klDivReal ℓ I p.1 p.2 else 0

/-- `klMinOffDiag` is always nonnegative. -/
theorem klMinOffDiag_nonneg (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D) :
    0 ≤ klMinOffDiag ℓ I := by
  classical
  dsimp only [klMinOffDiag]
  split_ifs with hs
  · exact (Finset.le_inf'_iff hs _).mpr fun p _ ↦ klDivReal_nonneg ℓ I p.1 p.2
  · exact le_rfl

/-- For every non-equivalent pair `θ_q ∉ obsEquivSet ℓ θ_p I`, `klMinOffDiag ℓ I` lower-bounds
`klDivReal ℓ I θ_p θ_q`. -/
theorem klMinOffDiag_le_klDivReal (ℓ : (i : D) → Θ → PMF (O i)) {I : Finset D}
    {θ_p θ_q : Θ} (hnot : θ_q ∉ obsEquivSet ℓ θ_p I) :
    klMinOffDiag ℓ I ≤ klDivReal ℓ I θ_p θ_q := by
  classical
  let s : Finset (Θ × Θ) := Finset.univ.filter fun p ↦ p.2 ∉ obsEquivSet ℓ p.1 I
  have hmem : (θ_p, θ_q) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
  dsimp only [klMinOffDiag]
  split_ifs with hs
  · exact Finset.inf'_le (fun p : Θ × Θ ↦ klDivReal ℓ I p.1 p.2) hmem
  · exact absurd ⟨(θ_p, θ_q), hmem⟩ hs

/-- Fixed-time belief-threshold sample complexity combining the Hoeffding and KL-decay bounds. -/
noncomputable def coroThreshold (L_I ε δ K_min μ_th : ℝ) : ℕ :=
  Nat.ceil (max (2 * L_I ^ 2 / ε ^ 2 * Real.log (2 / δ)) ((K_min - ε)⁻¹ * Real.log (1 / μ_th)))

/-- Definitional formula for `coroThreshold`. -/
theorem coroThreshold_def (L_I ε δ K_min μ_th : ℝ) :
    coroThreshold L_I ε δ K_min μ_th =
      Nat.ceil
        (max (2 * L_I ^ 2 / ε ^ 2 * Real.log (2 / δ))
          ((K_min - ε)⁻¹ * Real.log (1 / μ_th))) := by
  rfl

/-- Simultaneous belief-threshold sample complexity over all `t > N_tilde` and all
`θ_q ∉ obsEquivSet ℓ θ_p I`. -/
noncomputable def simCoroThreshold (L_I ε δ : ℝ) (m : ℕ) (K_min μ_th : ℝ) : ℕ :=
  max (simHoeffdingThreshold L_I ε δ m) (Nat.ceil ((K_min - ε)⁻¹ * Real.log (1 / μ_th)))

/-- Definitional formula for `simCoroThreshold`. -/
theorem simCoroThreshold_def (L_I ε δ : ℝ) (m : ℕ) (K_min μ_th : ℝ) :
    simCoroThreshold L_I ε δ m K_min μ_th =
      max (simHoeffdingThreshold L_I ε δ m)
        (Nat.ceil ((K_min - ε)⁻¹ * Real.log (1 / μ_th))) := by
  rfl

/-- Unconditional simultaneous belief-threshold sample complexity for source subset `I`: equals
`simCoroThreshold ((I.card : ℝ) * L) (klMinOffDiag ℓ I / 2) δ (Fintype.card Θ) (klMinOffDiag ℓ I)
μ_th` when `0 < klMinOffDiag ℓ I`, and `0` when all hypotheses are observationally equivalent on
`I`. -/
noncomputable def beliefSampleThreshold (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (L δ μ_th : ℝ) : ℕ := by
  classical
  exact if 0 < klMinOffDiag ℓ I then
    simCoroThreshold ((I.card : ℝ) * L) (klMinOffDiag ℓ I / 2) δ (Fintype.card Θ)
      (klMinOffDiag ℓ I) μ_th
  else 0

/-- Definitional formula for `beliefSampleThreshold`. -/
theorem beliefSampleThreshold_def (ℓ : (i : D) → Θ → PMF (O i)) (I : Finset D)
    (L δ μ_th : ℝ) :
    beliefSampleThreshold ℓ I L δ μ_th =
      @ite ℕ (0 < klMinOffDiag ℓ I) (Classical.propDecidable _)
        (simCoroThreshold ((I.card : ℝ) * L) (klMinOffDiag ℓ I / 2) δ (Fintype.card Θ)
          (klMinOffDiag ℓ I) μ_th)
        0 := by
  rfl

variable [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]

/-- Whenever at least one observationally non-equivalent pair exists on `I`,
`klMinOffDiag ℓ I` is strictly positive. -/
theorem klMinOffDiag_pos_of_exists {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {I : Finset D}
    (hex : ∃ θ_p θ_q : Θ, θ_q ∉ obsEquivSet ℓ θ_p I) :
    0 < klMinOffDiag ℓ I := by
  classical
  rcases hex with ⟨θ_p, θ_q, hnot⟩
  let s : Finset (Θ × Θ) := Finset.univ.filter fun p ↦ p.2 ∉ obsEquivSet ℓ p.1 I
  have hmem : (θ_p, θ_q) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
  dsimp only [klMinOffDiag]
  split_ifs with hs
  · rw [Finset.lt_inf'_iff]
    intro p hp
    exact klDivReal_pos_of_not_mem_obsEquivSet hℓ (Finset.mem_filter.mp hp).2
  · exact absurd ⟨(θ_p, θ_q), hmem⟩ hs

private lemma exp_neg_mul_kl_sub_le_mu_th {K_min K ε μ_th : ℝ} {t : ℕ}
    (hε : ε ∈ Set.Ioo 0 K_min) (hK : K_min ≤ K) (hμ : μ_th ∈ Set.Ioo 0 1)
    (ht : Nat.ceil ((K_min - ε)⁻¹ * Real.log (1 / μ_th)) ≤ t) :
    Real.exp (-(t : ℝ) * (K - ε)) ≤ μ_th := by
  have hKmε : 0 < K_min - ε := sub_pos.mpr hε.2
  have ht_real : (K_min - ε)⁻¹ * Real.log (1 / μ_th) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have h1 : Real.log (1 / μ_th) ≤ (t : ℝ) * (K_min - ε) := by
    have hm := mul_le_mul_of_nonneg_right ht_real hKmε.le
    calc
      Real.log (1 / μ_th) = ((K_min - ε)⁻¹ * Real.log (1 / μ_th)) * (K_min - ε) := by
        field_simp [hKmε.ne']
      _ ≤ (t : ℝ) * (K_min - ε) := hm
  have h2 : (t : ℝ) * (K_min - ε) ≤ (t : ℝ) * (K - ε) := by
    gcongr
  have h3 : -(t : ℝ) * (K - ε) ≤ Real.log μ_th := by
    have hinv : Real.log μ_th = -Real.log (1 / μ_th) := by
      rw [one_div, Real.log_inv]
      ring
    linarith
  calc
    Real.exp (-(t : ℝ) * (K - ε)) ≤ Real.exp (Real.log μ_th) := Real.exp_le_exp.mpr h3
    _ = μ_th := Real.exp_log hμ.1

variable [Fintype D]

/-- Simultaneous belief-threshold sample-complexity bound: given `ε ∈ Set.Ioo 0 (klMinOffDiag ℓ I)`,
`δ ∈ Set.Ioo 0 1`, and threshold `μ_th ∈ Set.Ioo 0 1`, with `obsMeasure ℓ θ_p`-probability at
least `1 - δ`, every `t > N_tilde` and every `θ_q ∉ obsEquivSet ℓ θ_p I` satisfies
`bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th`. -/
theorem bayesBelief_coroThreshold {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    (θ_p : Θ) (I : Finset D)
    {ε δ μ_th : ℝ} (hε : ε ∈ Set.Ioo 0 (klMinOffDiag ℓ I))
    (hδ : δ ∈ Set.Ioo 0 1) (hμ : μ_th ∈ Set.Ioo 0 1) :
    let N_tilde := simCoroThreshold ((I.card : ℝ) * L) ε δ (Fintype.card Θ)
      (klMinOffDiag ℓ I) μ_th
    1 - δ ≤ (obsMeasure ℓ θ_p).real
      {ω | ∀ t > N_tilde, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
        bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th} := by
  intro N_tilde
  have hsim := bayesBelief_simultaneous_exp_bound hℓ hL θ_p I hε.1 hδ.1
    (M := simHoeffdingThreshold ((I.card : ℝ) * L) ε δ (Fintype.card Θ)) le_rfl
  have hN_left : simHoeffdingThreshold ((I.card : ℝ) * L) ε δ (Fintype.card Θ) ≤ N_tilde := by
    dsimp [N_tilde]; rw [simCoroThreshold_def]; exact le_max_left _ _
  have hN_right : Nat.ceil ((klMinOffDiag ℓ I - ε)⁻¹ * Real.log (1 / μ_th)) ≤ N_tilde := by
    dsimp [N_tilde]; rw [simCoroThreshold_def]; exact le_max_right _ _
  refine hsim.trans (measureReal_mono fun ω hω t ht θ_q hnot ↦ ?_)
  exact (hω t (hN_left.trans ht.le) θ_q hnot).trans
    (exp_neg_mul_kl_sub_le_mu_th hε (klMinOffDiag_le_klDivReal ℓ hnot) hμ (hN_right.trans ht.le))

/-- Fixed-time belief-threshold sample-complexity bound: for a fixed
`t > coroThreshold ((I.card : ℝ) * L) ε δ (klMinOffDiag ℓ I) μ_th` and fixed
`θ_q ∉ obsEquivSet ℓ θ_p I`, `bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th` holds with
`obsMeasure ℓ θ_p`-probability at least `1 - δ`. -/
theorem bayesBelief_fixedTime_coroThreshold {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    {θ_p θ_q : Θ} {I : Finset D} (hnot : θ_q ∉ obsEquivSet ℓ θ_p I)
    {ε δ μ_th : ℝ} (hε : ε ∈ Set.Ioo 0 (klMinOffDiag ℓ I))
    (hδ : δ ∈ Set.Ioo 0 1) (hμ : μ_th ∈ Set.Ioo 0 1) {t : ℕ}
    (ht : coroThreshold ((I.card : ℝ) * L) ε δ (klMinOffDiag ℓ I) μ_th < t) :
    1 - δ ≤ (obsMeasure ℓ θ_p).real
      {ω | bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th} := by
  have ht' : Nat.ceil (max (2 * ((I.card : ℝ) * L) ^ 2 / ε ^ 2 * Real.log (2 / δ))
      ((klMinOffDiag ℓ I - ε)⁻¹ * Real.log (1 / μ_th))) < t := by
    rwa [← coroThreshold_def]
  have hceil :
      max (2 * ((I.card : ℝ) * L) ^ 2 / ε ^ 2 * Real.log (2 / δ))
        ((klMinOffDiag ℓ I - ε)⁻¹ * Real.log (1 / μ_th)) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht'.le)
  have ht_hoeff : hoeffdingThreshold ((I.card : ℝ) * L) ε δ ≤ t := by
    rw [hoeffdingThreshold_def, Nat.ceil_le]
    exact (le_max_left _ _).trans hceil
  have ht_tail : Nat.ceil ((klMinOffDiag ℓ I - ε)⁻¹ * Real.log (1 / μ_th)) ≤ t := by
    rw [Nat.ceil_le]
    exact (le_max_right _ _).trans hceil
  have hfixed := bayesBelief_fixedTime_exp_bound hℓ hL hnot hε.1 hδ.1 ht_hoeff
  refine hfixed.trans (measureReal_mono fun ω hω ↦ ?_)
  exact hω.trans (exp_neg_mul_kl_sub_le_mu_th hε (klMinOffDiag_le_klDivReal ℓ hnot) hμ ht_tail)

/-- Unconditional simultaneous belief-threshold guarantee: for any source subset `I`, true state
`θ_p`, confidence parameter `0 < δ`, and belief threshold `μ_th ∈ Set.Ioo 0 1`, with
`obsMeasure ℓ θ_p`-probability at least `1 - δ`, every `t > beliefSampleThreshold ℓ I L δ μ_th`
and every `θ_q ∉ obsEquivSet ℓ θ_p I` satisfies `bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th`.
-/
theorem bayesBelief_eventually_le_threshold {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {L : ℝ}
    (hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L)
    (θ_p : Θ) (I : Finset D) {δ μ_th : ℝ} (hδ : 0 < δ) (hμ : μ_th ∈ Set.Ioo 0 1) :
    let N_tilde := beliefSampleThreshold ℓ I L δ μ_th
    1 - δ ≤ (obsMeasure ℓ θ_p).real
      {ω | ∀ t > N_tilde, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
        bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th} := by
  classical
  intro N_tilde
  have : IsProbabilityMeasure (obsMeasure ℓ θ_p) := instIsProbabilityMeasureObsMeasure ℓ θ_p
  by_cases hex : ∃ θ_p' θ_q' : Θ, θ_q' ∉ obsEquivSet ℓ θ_p' I
  · have hKpos : 0 < klMinOffDiag ℓ I := klMinOffDiag_pos_of_exists hℓ hex
    have hε : klMinOffDiag ℓ I / 2 ∈ Set.Ioo 0 (klMinOffDiag ℓ I) :=
      ⟨half_pos hKpos, half_lt_self hKpos⟩
    have hN_eq : N_tilde = simCoroThreshold ((I.card : ℝ) * L) (klMinOffDiag ℓ I / 2) δ
        (Fintype.card Θ) (klMinOffDiag ℓ I) μ_th := by
      dsimp [N_tilde]; rw [beliefSampleThreshold_def]; split_ifs; rfl
    have hsim := bayesBelief_simultaneous_exp_bound hℓ hL θ_p I hε.1 hδ
      (M := simHoeffdingThreshold ((I.card : ℝ) * L) (klMinOffDiag ℓ I / 2) δ (Fintype.card Θ))
      le_rfl
    have hN_left : simHoeffdingThreshold ((I.card : ℝ) * L) (klMinOffDiag ℓ I / 2) δ
        (Fintype.card Θ) ≤ N_tilde := by
      rw [hN_eq, simCoroThreshold_def]; exact le_max_left _ _
    have hN_right : Nat.ceil ((klMinOffDiag ℓ I - klMinOffDiag ℓ I / 2)⁻¹ *
        Real.log (1 / μ_th)) ≤ N_tilde := by
      rw [hN_eq, simCoroThreshold_def]; exact le_max_right _ _
    refine hsim.trans (measureReal_mono fun ω hω t ht θ_q hnot ↦ ?_)
    exact (hω t (hN_left.trans ht.le) θ_q hnot).trans
      (exp_neg_mul_kl_sub_le_mu_th hε (klMinOffDiag_le_klDivReal ℓ hnot) hμ
        (hN_right.trans ht.le))
  · have huniv :
        {ω : obsSampleSpace D O | ∀ t > N_tilde, ∀ θ_q ∉ obsEquivSet ℓ θ_p I,
          bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro _ _ θ_q hnot
      exact absurd ⟨θ_p, θ_q, hnot⟩ hex
    rw [huniv]
    have h1 : (obsMeasure ℓ θ_p).real Set.univ = 1 := by simp [Measure.real]
    linarith

end CorollaryThreshold

section BeliefDecisionRules

variable {Θ D : Type*} [Fintype Θ] {O : D → Type*} [∀ i, MeasurableSpace (O i)]

/-- Threshold classification rule: if every hypothesis outside `obsEquivSet ℓ θ_p I` has belief at
most `μ_th`, then any hypothesis `θ_hat` whose belief strictly exceeds `μ_th` belongs to
`obsEquivSet ℓ θ_p I`. -/
theorem mem_obsEquivSet_of_gt_threshold {μ₀ : Θ → ℝ} {ℓ : (i : D) → Θ → PMF (O i)}
    {I : Finset D} {θ_p θ_hat : Θ} {t : ℕ} {ω : obsSampleSpace D O} {μ_th : ℝ}
    (hbound : ∀ θ_q ∉ obsEquivSet ℓ θ_p I, bayesBelief μ₀ ℓ I t ω θ_q ≤ μ_th)
    (hgt : μ_th < bayesBelief μ₀ ℓ I t ω θ_hat) :
    θ_hat ∈ obsEquivSet ℓ θ_p I := by
  by_contra hnot
  linarith [hbound θ_hat hnot]

/-- Maximum-a-posteriori (MAP) classification rule: under positive source likelihoods and
`μ_th < (Fintype.card Θ : ℝ)⁻¹`, if every hypothesis outside `obsEquivSet ℓ θ_p I` has belief at
most `μ_th`, then any hypothesis `θ_hat` maximizing `bayesBelief (uniformPrior Θ) ℓ I t ω` belongs
to `obsEquivSet ℓ θ_p I`. -/
theorem mem_obsEquivSet_of_isMax_bayesBelief {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {I : Finset D} {θ_p θ_hat : Θ} {t : ℕ}
    {ω : obsSampleSpace D O} {μ_th : ℝ} (hμ_lt : μ_th < (Fintype.card Θ : ℝ)⁻¹)
    (hbound : ∀ θ_q ∉ obsEquivSet ℓ θ_p I, bayesBelief (uniformPrior Θ) ℓ I t ω θ_q ≤ μ_th)
    (hmax : ∀ θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I t ω θ' ≤
      bayesBelief (uniformPrior Θ) ℓ I t ω θ_hat) :
    θ_hat ∈ obsEquivSet ℓ θ_p I := by
  have : Nonempty Θ := ⟨θ_p⟩
  have hsum := sum_bayesBelief_eq_one (uniformPrior_pos (Θ := Θ)) hℓ I t ω
  have hle : (1 : ℝ) ≤ (Fintype.card Θ : ℝ) * bayesBelief (uniformPrior Θ) ℓ I t ω θ_hat := by
    calc
      (1 : ℝ) = ∑ θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I t ω θ' := hsum.symm
      _ ≤ ∑ _θ' : Θ, bayesBelief (uniformPrior Θ) ℓ I t ω θ_hat :=
        Finset.sum_le_sum fun θ' _ ↦ hmax θ'
      _ = (Fintype.card Θ : ℝ) * bayesBelief (uniformPrior Θ) ℓ I t ω θ_hat := by simp
  have hm_pos : (0 : ℝ) < (Fintype.card Θ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_le : (Fintype.card Θ : ℝ)⁻¹ ≤ bayesBelief (uniformPrior Θ) ℓ I t ω θ_hat :=
    (inv_le_iff_one_le_mul₀' hm_pos).mpr hle
  exact mem_obsEquivSet_of_gt_threshold hbound (hμ_lt.trans_le hinv_le)

end BeliefDecisionRules

section AsymptoticLimits

variable {Θ D : Type*} [Fintype D] {O : D → Type*} [∀ i, MeasurableSpace (O i)]
  [∀ i, Finite (O i)] [∀ i, MeasurableSingletonClass (O i)]

/-- By the strong law of large numbers on the i.i.d. product measure `obsMeasure ℓ θ_p`, the
empirical KL divergence `empiricalKL ℓ I θ_p θ_q t ω` converges `obsMeasure ℓ θ_p`-almost
everywhere to `klDivReal ℓ I θ_p θ_q` as `t → ∞`. -/
theorem tendsto_empiricalKL_ae {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) (I : Finset D) (θ_p θ_q : Θ) :
    ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
      Tendsto (fun t : ℕ ↦ empiricalKL ℓ I θ_p θ_q t ω) atTop (𝓝 (klDivReal ℓ I θ_p θ_q)) := by
  classical
  have : IsProbabilityMeasure (stepMeasure ℓ θ_p) := instIsProbabilityMeasureStepMeasure ℓ θ_p
  have : IsProbabilityMeasure (obsMeasure ℓ θ_p) := instIsProbabilityMeasureObsMeasure ℓ θ_p
  let f : (∀ i : D, O i) → ℝ := fun x ↦
    Real.log (jointLikelihood ℓ I θ_q (fun i : I ↦ x i.1) /
      jointLikelihood ℓ I θ_p (fun i : I ↦ x i.1))
  have hf_meas : Measurable f :=
    (Measurable.of_discrete (f := fun o : (∀ i : I, O i) ↦
      Real.log (jointLikelihood ℓ I θ_q o / jointLikelihood ℓ I θ_p o))).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hf_int : Integrable f (stepMeasure ℓ θ_p) := Integrable.of_finite
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi (stepMeasure ℓ θ_p) hf_int
  have hmp : MeasurePreserving (fun ω : obsSampleSpace D O ↦ ω 0)
      (obsMeasure ℓ θ_p) (stepMeasure ℓ θ_p) := by
    rw [obsMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepMeasure ℓ θ_p) 0
  have hint_eq : ∫ y, f y ∂(stepMeasure ℓ θ_p) = -klDivReal ℓ I θ_p θ_q := by
    rw [← hmp.map_eq,
      integral_map (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable]
    exact integral_logLikelihoodRatio hℓ I θ_p θ_q 0
  rw [← obsMeasure_def] at hslln
  filter_upwards [hslln] with ω hω
  rw [hint_eq] at hω
  have hneg := hω.neg
  rw [neg_neg] at hneg
  refine hneg.congr fun t ↦ ?_
  rw [empiricalKL_def, smul_eq_mul]
  rfl

variable [Fintype Θ]

/-- Almost-sure asymptotic belief decay: for any hypothesis `θ_q ∉ obsEquivSet ℓ θ_p I`,
`bayesBelief (uniformPrior Θ) ℓ I t ω θ_q → 0` almost surely under `obsMeasure ℓ θ_p`. -/
theorem tendsto_bayesBelief_of_not_mem_obsEquivSet {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {I : Finset D} {θ_p θ_q : Θ}
    (hnot : θ_q ∉ obsEquivSet ℓ θ_p I) :
    ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
      Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I t ω θ_q) atTop (𝓝 0) := by
  have hK : 0 < klDivReal ℓ I θ_p θ_q := klDivReal_pos_of_not_mem_obsEquivSet hℓ hnot
  filter_upwards [tendsto_empiricalKL_ae hℓ I θ_p θ_q] with ω hω
  have hev : ∀ᶠ t : ℕ in atTop, klDivReal ℓ I θ_p θ_q / 2 ≤ empiricalKL ℓ I θ_p θ_q t ω :=
    hω.eventually (Ici_mem_nhds (half_lt_self hK))
  have hexp_tend :
      Tendsto (fun t : ℕ ↦ Real.exp (-(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine tendsto_atBot_mono' atTop ?_
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hK)))
    filter_upwards [hev] with t ht
    have hmul : (t : ℝ) * (klDivReal ℓ I θ_p θ_q / 2) ≤ (t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω :=
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg t)
    change -((t : ℝ) * (klDivReal ℓ I θ_p θ_q / 2)) ≥ -(t : ℝ) * empiricalKL ℓ I θ_p θ_q t ω
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_tend
    (fun t ↦ bayesBelief_nonneg (uniformPrior_nonneg Θ) ℓ I t ω θ_q)
    (fun t ↦ bayesBelief_le_exp_of_uniform hℓ I t ω θ_p θ_q)

/-- Almost-sure asymptotic belief equilibration: for any hypothesis `θ_q ∈ obsEquivSet ℓ θ_p I`,
`bayesBelief (uniformPrior Θ) ℓ I t ω θ_q → ((obsEquivSet ℓ θ_p I).card : ℝ)⁻¹` almost surely
under `obsMeasure ℓ θ_p`. -/
theorem tendsto_bayesBelief_of_mem_obsEquivSet {ℓ : (i : D) → Θ → PMF (O i)}
    (hℓ : ∀ i θ x, 0 < (ℓ i θ x).toReal) {I : Finset D} {θ_p θ_q : Θ}
    (hmem : θ_q ∈ obsEquivSet ℓ θ_p I) :
    ∀ᵐ ω ∂(obsMeasure ℓ θ_p),
      Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I t ω θ_q) atTop
        (𝓝 ((obsEquivSet ℓ θ_p I).card : ℝ)⁻¹) := by
  classical
  have : Nonempty Θ := ⟨θ_p⟩
  let S_bad : Finset Θ := Finset.univ.filter fun θ' ↦ θ' ∉ obsEquivSet ℓ θ_p I
  have hall_bad : ∀ᵐ ω ∂(obsMeasure ℓ θ_p), ∀ θ' ∈ S_bad,
      Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I t ω θ') atTop (𝓝 0) :=
    (ae_ball_iff S_bad.countable_toSet).mpr fun θ' hθ' ↦
      tendsto_bayesBelief_of_not_mem_obsEquivSet hℓ (Finset.mem_filter.mp hθ').2
  filter_upwards [hall_bad] with ω hbad
  have hsum_bad :
      Tendsto (fun t : ℕ ↦ ∑ θ' ∈ S_bad, bayesBelief (uniformPrior Θ) ℓ I t ω θ') atTop (𝓝 0) := by
    have hsum : ∀ s : Finset Θ,
        (∀ θ' ∈ s, Tendsto (fun t : ℕ ↦ bayesBelief (uniformPrior Θ) ℓ I t ω θ') atTop (𝓝 0)) →
        Tendsto (fun t : ℕ ↦ ∑ θ' ∈ s, bayesBelief (uniformPrior Θ) ℓ I t ω θ') atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s' ha ih =>
        intro hs
        simp_rw [Finset.sum_insert ha]
        simpa using (hs a (Finset.mem_insert_self a s')).add
          (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
    exact hsum S_bad hbad
  have hcard_pos : 0 < ((obsEquivSet ℓ θ_p I).card : ℝ) :=
    Nat.cast_pos.mpr (obsEquivSet_nonempty ℓ θ_p I).card_pos
  have hbelief_eq : ∀ t : ℕ,
      bayesBelief (uniformPrior Θ) ℓ I t ω θ_q =
        ((obsEquivSet ℓ θ_p I).card : ℝ)⁻¹ *
          (1 - ∑ θ' ∈ S_bad, bayesBelief (uniformPrior Θ) ℓ I t ω θ') := by
    intro t
    have htot := sum_bayesBelief_eq_one (uniformPrior_pos (Θ := Θ)) hℓ I t ω
    have hsplit :
        (∑ θ' ∈ obsEquivSet ℓ θ_p I, bayesBelief (uniformPrior Θ) ℓ I t ω θ') +
            ∑ θ' ∈ S_bad, bayesBelief (uniformPrior Θ) ℓ I t ω θ' = 1 := by
      have hcomp := Finset.sum_add_sum_compl (obsEquivSet ℓ θ_p I)
        (fun θ' ↦ bayesBelief (uniformPrior Θ) ℓ I t ω θ')
      have hsbad_eq : (obsEquivSet ℓ θ_p I)ᶜ = S_bad := by
        ext θ'
        simp [S_bad]
      rw [hsbad_eq] at hcomp
      exact hcomp.trans htot
    have hconst :
        ∑ θ' ∈ obsEquivSet ℓ θ_p I, bayesBelief (uniformPrior Θ) ℓ I t ω θ' =
          ((obsEquivSet ℓ θ_p I).card : ℝ) * bayesBelief (uniformPrior Θ) ℓ I t ω θ_q := by
      have hpt : ∀ θ' ∈ obsEquivSet ℓ θ_p I,
          bayesBelief (uniformPrior Θ) ℓ I t ω θ' =
            bayesBelief (uniformPrior Θ) ℓ I t ω θ_q := fun θ' hθ' ↦ by
        rw [bayesBelief_eq_of_mem_obsEquivSet ℓ hθ' t ω,
          bayesBelief_eq_of_mem_obsEquivSet ℓ hmem t ω]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsplit
    have hdiff : ((obsEquivSet ℓ θ_p I).card : ℝ) * bayesBelief (uniformPrior Θ) ℓ I t ω θ_q =
        1 - ∑ θ' ∈ S_bad, bayesBelief (uniformPrior Θ) ℓ I t ω θ' := by linarith
    exact (eq_inv_mul_iff_mul_eq₀ hcard_pos.ne').mpr hdiff
  simp_rw [hbelief_eq]
  simpa only [sub_zero, mul_one] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hsum_bad).const_mul
      ((obsEquivSet ℓ θ_p I).card : ℝ)⁻¹

end AsymptoticLimits

section Counterexample

private noncomputable def bernPMF (p q : ℝ≥0∞) (hpq : p + q = 1) : PMF (Fin 2) :=
  ⟨fun x ↦ if x = 0 then p else q, by
    have hsum : ∑ x : Fin 2, (if x = 0 then p else q) = 1 := by
      rw [Fin.sum_univ_two]
      simpa using hpq
    simpa [hsum] using hasSum_fintype (fun x : Fin 2 ↦ if x = 0 then p else q)⟩

private lemma bernPMF_apply (p q : ℝ≥0∞) (hpq : p + q = 1) (x : Fin 2) :
    bernPMF p q hpq x = if x = 0 then p else q :=
  rfl

/-- Genuine-carrier counterexample to the unsigned `|K(θ_p, θ_q) - ε|` exponent: on `Θ = Fin 2`,
`D = Fin 1`, `O 0 = Fin 2`, there exist strictly positive likelihood PMFs `ℓ`, their exact
single-source log-likelihood ratio bound `L > 0`, and parameters `δ, ε ∈ Set.Ioo 0 1` such that
`1 ∉ obsEquivSet ℓ 0 {0}` and for **every** finite threshold `N : ℕ`, the event
`{ω | ∀ t > N, ∀ θ_q ∉ obsEquivSet ℓ 0 {0}, bayesBelief (uniformPrior (Fin 2)) ℓ {0} t ω θ_q ≤
Real.exp (-(t : ℝ) * |klDivReal ℓ {0} 0 θ_q - ε|)}` has probability `0 < 1 - δ` under
`obsMeasure ℓ 0`. -/
theorem exists_unsigned_kl_exponent_counterexample :
    ∃ (ℓ : (i : Fin 1) → Fin 2 → PMF (Fin 2)) (L δ ε : ℝ),
      (∀ i θ x, 0 < (ℓ i θ x).toReal) ∧
      0 < L ∧
      (∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L) ∧
      δ ∈ Set.Ioo 0 1 ∧
      ε ∈ Set.Ioo 0 1 ∧
      (1 : Fin 2) ∉ obsEquivSet ℓ 0 ({0} : Finset (Fin 1)) ∧
      ∀ N : ℕ,
        (obsMeasure ℓ 0).real
          {ω | ∀ t > N, ∀ θ_q ∉ obsEquivSet ℓ 0 ({0} : Finset (Fin 1)),
            bayesBelief (uniformPrior (Fin 2)) ℓ ({0} : Finset (Fin 1)) t ω θ_q ≤
              Real.exp (-(t : ℝ) * |klDivReal ℓ ({0} : Finset (Fin 1)) 0 θ_q - ε|)} = 0 ∧
        (obsMeasure ℓ 0).real
          {ω | ∀ t > N, ∀ θ_q ∉ obsEquivSet ℓ 0 ({0} : Finset (Fin 1)),
            bayesBelief (uniformPrior (Fin 2)) ℓ ({0} : Finset (Fin 1)) t ω θ_q ≤
              Real.exp (-(t : ℝ) * |klDivReal ℓ ({0} : Finset (Fin 1)) 0 θ_q - ε|)} < 1 - δ := by
  have hpq : ENNReal.ofReal (5 / 9 : ℝ) + ENNReal.ofReal (4 / 9 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have hqp : ENNReal.ofReal (4 / 9 : ℝ) + ENNReal.ofReal (5 / 9 : ℝ) = 1 := by
    rw [add_comm]; exact hpq
  let ℓ : (i : Fin 1) → Fin 2 → PMF (Fin 2) :=
    fun _ θ ↦ if θ = 0 then bernPMF _ _ hpq else bernPMF _ _ hqp
  let L : ℝ := Real.log (5 / 4)
  let I : Finset (Fin 1) := {0}
  have hval : ∀ (i : Fin 1) (θ x : Fin 2),
      (ℓ i θ x).toReal = if θ = x then 5 / 9 else 4 / 9 := by
    intro i θ x
    fin_cases i; fin_cases θ <;> fin_cases x <;> simp [ℓ, bernPMF_apply] <;> norm_num
  have hℓ : ∀ (i : Fin 1) (θ x : Fin 2), 0 < (ℓ i θ x).toReal := by
    intro i θ x; rw [hval i θ x]; split_ifs <;> norm_num
  have hL_pos : 0 < L := Real.log_pos (by norm_num)
  have hL_lt : L < 1 / 4 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)])
  have hL : ∀ i θ₁ θ₂ x, |Real.log ((ℓ i θ₁ x).toReal / (ℓ i θ₂ x).toReal)| ≤ L := by
    intro i θ₁ θ₂ x
    rw [hval i θ₁ x, hval i θ₂ x]
    fin_cases θ₁ <;> fin_cases θ₂ <;> fin_cases x <;> simp only [↓reduceIte, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero]
    · norm_num [hL_pos.le]
    · norm_num [hL_pos.le]
    · have hd : (5 / 9 : ℝ) / (4 / 9) = 5 / 4 := by norm_num
      rw [hd, abs_of_pos hL_pos]
    · have hd : (4 / 9 : ℝ) / (5 / 9) = (5 / 4)⁻¹ := by norm_num
      rw [hd, Real.log_inv, abs_neg, abs_of_pos hL_pos]
    · have hd : (4 / 9 : ℝ) / (5 / 9) = (5 / 4)⁻¹ := by norm_num
      rw [hd, Real.log_inv, abs_neg, abs_of_pos hL_pos]
    · have hd : (5 / 9 : ℝ) / (4 / 9) = 5 / 4 := by norm_num
      rw [hd, abs_of_pos hL_pos]
    · norm_num [hL_pos.le]
    · norm_num [hL_pos.le]
  have hnot : (1 : Fin 2) ∉ obsEquivSet ℓ 0 I := by
    intro hmem
    have heq := (mem_obsEquivSet_iff_forall_likelihood_eq ℓ 0 1 I).mp hmem (fun _ ↦ (0 : Fin 2))
    rw [jointLikelihood_def, jointLikelihood_def,
      Finset.prod_coe_sort I (fun i : Fin 1 ↦ (ℓ i 1 0).toReal),
      Finset.prod_coe_sort I (fun i : Fin 1 ↦ (ℓ i 0 0).toReal),
      Finset.prod_singleton, Finset.prod_singleton, hval 0 1 0, hval 0 0 0] at heq
    norm_num at heq
  have h_emp_le : ∀ (t : ℕ) (ht : 1 ≤ t) (ω : obsSampleSpace (Fin 1) (fun _ ↦ Fin 2)),
      empiricalKL ℓ I 0 1 t ω ≤ L := by
    intro t ht ω
    have htr_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hsum_ge : -(t : ℝ) * L ≤ ∑ k ∈ Finset.range t, logLikelihoodRatio ℓ I 0 1 k ω := by
      calc
        -(t : ℝ) * L = ∑ _k ∈ Finset.range t, (-L) := by simp
        _ ≤ ∑ k ∈ Finset.range t, logLikelihoodRatio ℓ I 0 1 k ω := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have habs := abs_logLikelihoodRatio_le hℓ hL I 0 1 k ω
          have hcard : (I.card : ℝ) = 1 := by simp [I]
          rw [hcard, one_mul] at habs
          exact (abs_le.mp habs).1
    rw [empiricalKL_def]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr htr_pos.le)
    have hcancel : (t : ℝ)⁻¹ * (-(t : ℝ) * L) = -L := by field_simp [htr_pos.ne']
    linarith
  have : IsProbabilityMeasure (obsMeasure ℓ 0) := instIsProbabilityMeasureObsMeasure ℓ 0
  have hK_le_L : klDivReal ℓ I 0 1 ≤ L := by
    obtain ⟨ω₀, hω₀⟩ := (tendsto_empiricalKL_ae hℓ I 0 1).exists
    refine le_of_tendsto hω₀ ?_
    filter_upwards [eventually_ge_atTop 1] with t ht using h_emp_le t ht ω₀
  have hK_lt : klDivReal ℓ I 0 1 < 1 / 4 := hK_le_L.trans_lt hL_lt
  have hexp_neg_one_lt : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
    exact inv_lt_inv₀ (Real.exp_pos 1) zero_lt_two |>.mpr h2
  refine ⟨ℓ, L, 1 / 2, 3 / 4, hℓ, hL_pos, hL, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, hnot, fun N ↦ ?_⟩
  have hae_not : ∀ᵐ ω ∂(obsMeasure ℓ 0),
      ¬ (∀ t > N, ∀ θ_q ∉ obsEquivSet ℓ 0 I,
        bayesBelief (uniformPrior (Fin 2)) ℓ I t ω θ_q ≤
          Real.exp (-(t : ℝ) * |klDivReal ℓ I 0 θ_q - 3 / 4|)) := by
    filter_upwards [tendsto_empiricalKL_ae hℓ I 0 1,
      tendsto_bayesBelief_of_not_mem_obsEquivSet hℓ hnot] with ω hemp hb1
    have hev1 : ∀ᶠ t : ℕ in atTop, empiricalKL ℓ I 0 1 t ω < 1 / 4 :=
      hemp.eventually (gt_mem_nhds hK_lt)
    have hev2 : ∀ᶠ t : ℕ in atTop,
        bayesBelief (uniformPrior (Fin 2)) ℓ I t ω 1 < 1 / 2 :=
      hb1.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨T, hT⟩ := (hev1.and (hev2.and (eventually_ge_atTop (max (N + 1) 4)))).exists
    rcases hT with ⟨hempT, hb1T, hT_ge⟩
    have hNT : N < T := Nat.lt_of_succ_le ((le_max_left _ _).trans hT_ge)
    have h4T : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_right _ _).trans hT_ge
    have hsum1 := sum_bayesBelief_eq_one (uniformPrior_pos (Θ := Fin 2)) hℓ I T ω
    rw [Fin.sum_univ_two] at hsum1
    have hb0T : 1 / 2 < bayesBelief (uniformPrior (Fin 2)) ℓ I T ω 0 := by linarith
    have habs_gt : 1 / 2 < |klDivReal ℓ I 0 1 - 3 / 4| := by
      have hneg : klDivReal ℓ I 0 1 - 3 / 4 < 0 := by linarith
      rw [abs_of_neg hneg]; linarith
    have hexp_bound :
        Real.exp (-(T : ℝ) * |klDivReal ℓ I 0 1 - 3 / 4|) <
          bayesBelief (uniformPrior (Fin 2)) ℓ I T ω 1 := by
      have hexp_arg : -(T : ℝ) * |klDivReal ℓ I 0 1 - 3 / 4| < -1 + -(T : ℝ) * (1 / 4) := by
        have hm : (T : ℝ) * (1 / 2) < (T : ℝ) * |klDivReal ℓ I 0 1 - 3 / 4| :=
          mul_lt_mul_of_pos_left habs_gt (by positivity)
        linarith
      calc
        Real.exp (-(T : ℝ) * |klDivReal ℓ I 0 1 - 3 / 4|)
            < Real.exp (-1 + -(T : ℝ) * (1 / 4)) := Real.exp_lt_exp.mpr hexp_arg
        _ = Real.exp (-1) * Real.exp (-(T : ℝ) * (1 / 4)) := Real.exp_add _ _
        _ < (1 / 2) * Real.exp (-(T : ℝ) * empiricalKL ℓ I 0 1 T ω) := by
          refine mul_lt_mul hexp_neg_one_lt (Real.exp_le_exp.mpr ?_) (Real.exp_pos _) (by norm_num)
          nlinarith
        _ < bayesBelief (uniformPrior (Fin 2)) ℓ I T ω 0 *
            Real.exp (-(T : ℝ) * empiricalKL ℓ I 0 1 T ω) :=
          mul_lt_mul_of_pos_right hb0T (Real.exp_pos _)
        _ = bayesBelief (uniformPrior (Fin 2)) ℓ I T ω 1 :=
          (bayesBelief_eq_mul_exp_uniform hℓ I T ω 0 1).symm
    intro hall
    exact (hall T hNT 1 hnot).not_gt hexp_bound
  have hnull : (obsMeasure ℓ 0)
      {ω | ∀ t > N, ∀ θ_q ∉ obsEquivSet ℓ 0 I,
        bayesBelief (uniformPrior (Fin 2)) ℓ I t ω θ_q ≤
          Real.exp (-(t : ℝ) * |klDivReal ℓ I 0 θ_q - 3 / 4|)} = 0 := by
    simpa only [not_not] using ae_iff.mp hae_not
  have hreal0 : (obsMeasure ℓ 0).real
      {ω | ∀ t > N, ∀ θ_q ∉ obsEquivSet ℓ 0 I,
        bayesBelief (uniformPrior (Fin 2)) ℓ I t ω θ_q ≤
          Real.exp (-(t : ℝ) * |klDivReal ℓ I 0 θ_q - 3 / 4|)} = 0 := by
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  exact ⟨hreal0, by linarith⟩

end Counterexample

end Papers.arxiv_2405_10930
