module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08732.RelativeBelief

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Relative Belief Estimation on Discrete Parameter Spaces

Formalization of Section 3 (excluding Example 1, in `ClassificationExample.lean`, and full-parameter
marginal lifts and discrete prediction, in `MarginalInference.lean`) of `arXiv:2406.08732v1`:
relative belief estimation, Bayes optimality, countable Bayes-action existence, limiting-Bayes
convergence, admissibility, and Bayesian unbiasedness on finite and countable discrete parameter
spaces, proved under standard Lean axioms.

## Main declarations

- **Finite parameter space (`Theorem 1`, Eqs. (5)–(5c))**: `rbLoss`, `mapDiscreteLoss`,
  `posteriorRisk_rbLoss_eq_sum`, `isBayesEstimator_rbEstimator_of_finite`,
  `priorRisk_rbLoss_eq_sum_errorProb`, `isBayesEstimator_mapEstimator_of_finite`,
  `priorRisk_mapDiscreteLoss_eq_sum_weighted_errorProb`, `priorRisk_mapDiscreteLoss_le_rbLoss`.
- **Countable parameter space (`Theorem 2`, `Corollary 3`, `Corollary 4`, Eq. (6))**: `rbTruncLoss`,
  `rbTruncScore`, `posteriorRisk_rbTruncLoss_eq`, `exists_max_rbTruncScore`,
  `exists_bayesAction_rbTruncLoss`, `exists_bayesAction_rbTruncLoss_posteriorDensity`,
  `tendsto_bayesRule_rbTruncLoss_eq_rbEstimator`, `isBayesEstimator_rbTruncLoss_of_le`,
  `isAdmissibleEstimator_rbEstimator_of_finite`, `isAdmissibleEstimator_rbEstimator_of_countable`,
  `exists_countable_not_isBayesEstimator_rbEstimator`.
- **Bayesian unbiasedness (`Theorem 5`, Eq. (6c))**: `weightedZeroOneLoss`,
  `IsBayesianUnbiased`, `isBayesianUnbiased_iff_integral_sub_nonneg`,
  `isBayesianUnbiased_rbEstimator_of_countable`.

## Source correspondence

Corresponds to Section 3 and the Appendix proofs of Theorems 2, 5, and Corollaries 3–4 in
`arXiv:2406.08732v1` (lines 445–588 and lines 1092–1151):
- Lines 453–472, Eqs. (5)–(5a): Theorem 1 (`posteriorRisk_rbLoss_eq_sum`,
  `isBayesEstimator_rbEstimator_of_finite`; full-parameter marginal lifts in
  `Papers.arxiv_2406_08732.MarginalInference`).
- Lines 488–519, Eqs. (5b)–(5c): prior risk formulas and $L_{MAP}$ comparison
  (`priorRisk_rbLoss_eq_sum_errorProb`, `isBayesEstimator_mapEstimator_of_finite`,
  `priorRisk_mapDiscreteLoss_eq_sum_weighted_errorProb`, `priorRisk_mapDiscreteLoss_le_rbLoss`).
- Lines 529–562, 1092–1120, Eqs. (6)–(6b): Theorem 2, Corollary 3, and Corollary 4
  (`exists_bayesAction_rbTruncLoss`, `exists_bayesAction_rbTruncLoss_posteriorDensity`,
  `tendsto_bayesRule_rbTruncLoss_eq_rbEstimator`, `isBayesEstimator_rbTruncLoss_of_le`,
  `isAdmissibleEstimator_rbEstimator_of_finite`, `isAdmissibleEstimator_rbEstimator_of_countable`).
- Lines 563–588, 1122–1151, Eqs. (6c)–(6d): Theorem 5 (`IsBayesianUnbiased`,
  `isBayesianUnbiased_iff_integral_sub_nonneg`, `isBayesianUnbiased_rbEstimator_of_countable`;
  full-parameter marginal lift and discrete prediction in
  `Papers.arxiv_2406_08732.MarginalInference`).

## Formalization Notes

In `arXiv:2406.08732v1` (lines 542–553), Theorem 2 and Corollary 3 state that on a countable
discrete space $E$ with counting measure $\nu_\Psi$ and $\pi_\Psi > 0$, a Bayes rule $\delta_\eta$
for $L_{RB,\eta}$ equals $\psi_{RB}(x)$ for all sufficiently small $\eta > 0$ (and hence converges
to $\psi_{RB}(x)$ as $\eta \to 0$) simultaneously as a single Bayes rule $\psi_{RB}$ across
$x \in \mathcal{X}$, with the proof (Eq. (6b), lines 1118–1120) explicitly taking
$0 < \eta \le \pi_\Psi(\psi_{RB}(x))$. While the pointwise claim $\delta_\eta(x) = \psi_{RB}(x)$
for $0 < \eta \le \pi_\Psi(\psi_{RB}(x))$ holds for every fixed $x$ with positive posterior
normalization (`tendsto_bayesRule_rbTruncLoss_eq_rbEstimator`), no single fixed $\eta > 0$ can
satisfy $\eta \le \pi_\Psi(\psi_{RB}(x))$ uniformly over all $x \in \mathcal{X}$ when $\inf_x
\pi_\Psi(\psi_{RB}(x)) = 0$ (`exists_countable_not_isBayesEstimator_rbEstimator`); under a positive
uniform lower bound $\eta \le \inf_x \pi_\Psi(\psi_{RB}(x))$, the global Bayes-rule and
admissibility conclusions of Corollaries 3 and 4 hold (`isBayesEstimator_rbTruncLoss_of_le`,
`isAdmissibleEstimator_rbEstimator_of_countable`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

section DiscreteLossAndRisks

variable {Θ E : Type*}

/-- Relative belief loss $L_{RB}(\theta, \psi) = I_{\{\psi\}^c}(\Psi(\theta)) /
\pi_\Psi(\Psi(\theta))$. -/
noncomputable def rbLoss (Ψ : Θ → E) (πΨ : E → ℝ) (θ : Θ) (ψ : E) : ℝ :=
  by classical exact if Ψ θ = ψ then 0 else (πΨ (Ψ θ))⁻¹

/-- Definitional unfolding of `rbLoss`. -/
lemma rbLoss_def (Ψ : Θ → E) (πΨ : E → ℝ) :
    rbLoss Ψ πΨ = fun θ ψ ↦ by classical exact if Ψ θ = ψ then 0 else (πΨ (Ψ θ))⁻¹ := by rfl

/-- Evaluation of `rbLoss` at $(\theta, \psi)$. -/
@[simp, grind =]
lemma rbLoss_apply [DecidableEq E] (Ψ : Θ → E) (πΨ : E → ℝ) (θ : Θ) (ψ : E) :
    rbLoss Ψ πΨ θ ψ = if Ψ θ = ψ then 0 else (πΨ (Ψ θ))⁻¹ := by
  classical simp [rbLoss]

/-- Nonnegativity of `rbLoss` when $\pi_\Psi \ge 0$. -/
lemma rbLoss_nonneg {Ψ : Θ → E} {πΨ : E → ℝ} (hπ : ∀ ψ, 0 ≤ πΨ ψ) (θ : Θ) (ψ : E) :
    0 ≤ rbLoss Ψ πΨ θ ψ := by
  classical
  by_cases h : Ψ θ = ψ <;> simp [rbLoss_apply, h, inv_nonneg.mpr (hπ _)]

/-- Discrete $0$–$1$ MAP loss $L_{MAP}(\theta, \psi) = I_{\{\psi\}^c}(\Psi(\theta))$. -/
noncomputable def mapDiscreteLoss (Ψ : Θ → E) (θ : Θ) (ψ : E) : ℝ :=
  by classical exact if Ψ θ = ψ then 0 else 1

/-- Definitional unfolding of `mapDiscreteLoss`. -/
lemma mapDiscreteLoss_def (Ψ : Θ → E) :
    mapDiscreteLoss Ψ = fun θ ψ ↦ by classical exact if Ψ θ = ψ then 0 else 1 := by rfl

/-- Evaluation of `mapDiscreteLoss` at $(\theta, \psi)$. -/
@[simp, grind =]
lemma mapDiscreteLoss_apply [DecidableEq E] (Ψ : Θ → E) (θ : Θ) (ψ : E) :
    mapDiscreteLoss Ψ θ ψ = if Ψ θ = ψ then 0 else 1 := by
  classical simp [mapDiscreteLoss]

/-- Nonnegativity of `mapDiscreteLoss`. -/
lemma mapDiscreteLoss_nonneg (Ψ : Θ → E) (θ : Θ) (ψ : E) : 0 ≤ mapDiscreteLoss Ψ θ ψ := by
  classical
  by_cases h : Ψ θ = ψ <;> simp [h]

/-- Pointwise dominance $L_{MAP}(\theta, \psi) \le L_{RB}(\theta, \psi)$ when $0 < \pi_\Psi \le 1$.
-/
lemma mapDiscreteLoss_le_rbLoss {Ψ : Θ → E} {πΨ : E → ℝ}
    (hπ_pos : ∀ ψ, 0 < πΨ ψ) (hπ_le : ∀ ψ, πΨ ψ ≤ 1) (θ : Θ) (ψ : E) :
    mapDiscreteLoss Ψ θ ψ ≤ rbLoss Ψ πΨ θ ψ := by
  classical
  by_cases h : Ψ θ = ψ
  · simp [h]
  · simp only [mapDiscreteLoss_apply, rbLoss_apply, h, ↓reduceIte]
    exact (one_le_inv₀ (hπ_pos _)).mpr (hπ_le _)

/-- Truncated relative belief loss $L_{RB,\eta}(\theta, \psi) = I_{\{\psi\}^c}(\Psi(\theta)) /
\max(\eta, \pi_\Psi(\Psi(\theta)))$. -/
noncomputable def rbTruncLoss (η : ℝ) (Ψ : Θ → E) (πΨ : E → ℝ) (θ : Θ) (ψ : E) : ℝ :=
  by classical exact if Ψ θ = ψ then 0 else (max η (πΨ (Ψ θ)))⁻¹

/-- Definitional unfolding of `rbTruncLoss`. -/
lemma rbTruncLoss_def (η : ℝ) (Ψ : Θ → E) (πΨ : E → ℝ) :
    rbTruncLoss η Ψ πΨ = fun θ ψ ↦ by
      classical exact if Ψ θ = ψ then 0 else (max η (πΨ (Ψ θ)))⁻¹ := by rfl

/-- Evaluation of `rbTruncLoss` at $(\theta, \psi)$. -/
@[simp, grind =]
lemma rbTruncLoss_apply [DecidableEq E] (η : ℝ) (Ψ : Θ → E) (πΨ : E → ℝ) (θ : Θ) (ψ : E) :
    rbTruncLoss η Ψ πΨ θ ψ = if Ψ θ = ψ then 0 else (max η (πΨ (Ψ θ)))⁻¹ := by
  classical simp [rbTruncLoss]

/-- Nonnegativity and uniform bound $0 \le L_{RB,\eta} \le \eta^{-1}$ for $\eta > 0$. -/
lemma rbTruncLoss_nonneg_and_le {η : ℝ} (hη : 0 < η) (Ψ : Θ → E) (πΨ : E → ℝ)
    (θ : Θ) (ψ : E) : 0 ≤ rbTruncLoss η Ψ πΨ θ ψ ∧ rbTruncLoss η Ψ πΨ θ ψ ≤ η⁻¹ := by
  classical
  by_cases h : Ψ θ = ψ
  · simp [h, inv_nonneg.mpr hη.le]
  · simp only [rbTruncLoss_apply, h, ↓reduceIte]
    have hmax : 0 < max η (πΨ (Ψ θ)) := lt_of_lt_of_le hη (le_max_left _ _)
    exact ⟨inv_nonneg.mpr hmax.le, (inv_le_inv₀ hmax hη).mpr (le_max_left _ _)⟩

/-- Truncated relative belief score $\pi_{\mathrm{post}}(\psi) / \max(\eta, \pi_\Psi(\psi))$. -/
noncomputable def rbTruncScore (η : ℝ) (πΨ πPost : E → ℝ) (ψ : E) : ℝ :=
  πPost ψ / max η (πΨ ψ)

/-- Definitional unfolding of `rbTruncScore`. -/
lemma rbTruncScore_def (η : ℝ) (πΨ πPost : E → ℝ) :
    rbTruncScore η πΨ πPost = fun ψ ↦ πPost ψ / max η (πΨ ψ) := by rfl

/-- Evaluation of `rbTruncScore` at $\psi$. -/
@[simp, grind =]
lemma rbTruncScore_apply (η : ℝ) (πΨ πPost : E → ℝ) (ψ : E) :
    rbTruncScore η πΨ πPost ψ = πPost ψ / max η (πΨ ψ) := by rfl

/-- Nonnegativity of `rbTruncScore` when $\eta > 0$ and $\pi_{\mathrm{post}} \ge 0$. -/
lemma rbTruncScore_nonneg {η : ℝ} (hη : 0 < η) {πΨ πPost : E → ℝ}
    (hπPost : ∀ ψ, 0 ≤ πPost ψ) (ψ : E) : 0 ≤ rbTruncScore η πΨ πPost ψ :=
  div_nonneg (hπPost ψ) (le_trans hη.le (le_max_left _ _))

/-- On the regime $\eta \le \pi_\Psi(\psi)$, `rbTruncScore` equals `relativeBeliefRatio`. -/
lemma rbTruncScore_eq_relativeBeliefRatio {η : ℝ} {πΨ πPost : E → ℝ} {ψ : E}
    (h : η ≤ πΨ ψ) : rbTruncScore η πΨ πPost ψ = relativeBeliefRatio πΨ πPost ψ := by
  simp [rbTruncScore_apply, relativeBeliefRatio_apply, max_eq_right h]

/-- Upper bound `rbTruncScore ≤ relativeBeliefRatio` when $\pi_\Psi > 0$ and
$\pi_{\mathrm{post}} \ge 0$. -/
lemma rbTruncScore_le_relativeBeliefRatio {η : ℝ} {πΨ πPost : E → ℝ}
    (hπΨ : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (ψ : E) :
    rbTruncScore η πΨ πPost ψ ≤ relativeBeliefRatio πΨ πPost ψ := by
  rw [rbTruncScore_apply, relativeBeliefRatio_apply]
  exact div_le_div_of_nonneg_left (hπPost ψ) (hπΨ ψ) (le_max_right _ _)

/-- Strict inequality `rbTruncScore < relativeBeliefRatio` when $\pi_\Psi(\psi) < \eta$ and
$\pi_\Psi(\psi), \pi_{\mathrm{post}}(\psi) > 0$. -/
lemma rbTruncScore_lt_relativeBeliefRatio {η : ℝ} {πΨ πPost : E → ℝ} {ψ : E}
    (hπΨ : 0 < πΨ ψ) (hπPost : 0 < πPost ψ) (hlt : πΨ ψ < η) :
    rbTruncScore η πΨ πPost ψ < relativeBeliefRatio πΨ πPost ψ := by
  rw [rbTruncScore_apply, relativeBeliefRatio_apply]
  exact div_lt_div_of_pos_left hπPost hπΨ (lt_max_iff.mpr (Or.inl hlt))

/-- General prior-weighted $0$–$1$ loss $L_h(\theta, \psi) = I_{\{\psi\}^c}(\Psi(\theta))\,
h(\Psi(\theta))$. -/
noncomputable def weightedZeroOneLoss (Ψ : Θ → E) (h : E → ℝ) (θ : Θ) (ψ : E) : ℝ :=
  by classical exact if Ψ θ = ψ then 0 else h (Ψ θ)

/-- Definitional unfolding of `weightedZeroOneLoss`. -/
lemma weightedZeroOneLoss_def (Ψ : Θ → E) (h : E → ℝ) :
    weightedZeroOneLoss Ψ h = fun θ ψ ↦ by
      classical exact if Ψ θ = ψ then 0 else h (Ψ θ) := by rfl

/-- Evaluation of `weightedZeroOneLoss` at $(\theta, \psi)$. -/
@[simp, grind =]
lemma weightedZeroOneLoss_apply [DecidableEq E] (Ψ : Θ → E) (h : E → ℝ) (θ : Θ) (ψ : E) :
    weightedZeroOneLoss Ψ h θ ψ = if Ψ θ = ψ then 0 else h (Ψ θ) := by
  classical simp [weightedZeroOneLoss]

end DiscreteLossAndRisks

/-! ### Finite Discrete Parameter Space: Bayes Optimality and Prior Risk Formulas -/

section FiniteDiscreteTheorems

variable {E 𝓧 : Type*} [Finite E] [MeasurableSpace E] [MeasurableSingletonClass E]

private lemma integral_densityMeasure_count_finite (πPost : E → ℝ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (g : E → ℝ) :
    ∫ ψ, g ψ ∂densityMeasure Measure.count πPost = ∑' ψ : E, πPost ψ * g ψ := by
  have hae : AEMeasurable πPost Measure.count := Measurable.of_discrete.aemeasurable
  have _ : Fintype E := Fintype.ofFinite E
  rw [integral_densityMeasure_real hae (Eventually.of_forall hπPost),
    MeasureTheory.integral_fintype Integrable.of_finite, tsum_fintype]
  simp

/-- On a finite discrete parameter space $E$ with counting measure, the posterior risk under
`rbLoss id πΨ` is $\sum_{\psi \in E} RB_\Psi(\psi \mid x) - RB_\Psi(d \mid x)$. -/
theorem posteriorRisk_rbLoss_eq_sum {πΨ πPost : E → ℝ} (hπPost : ∀ ψ, 0 ≤ πPost ψ) (d : E) :
    posteriorRisk (densityMeasure Measure.count πPost) (rbLoss id πΨ) d =
      (∑' ψ : E, relativeBeliefRatio πΨ πPost ψ) - relativeBeliefRatio πΨ πPost d := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  rw [posteriorRisk_apply, integral_densityMeasure_count_finite πPost hπPost]
  simp only [tsum_fintype]
  have hterm : ∀ ψ : E, πPost ψ * rbLoss id πΨ ψ d =
      (if ψ = d then 0 else relativeBeliefRatio πΨ πPost ψ) := fun ψ ↦ by
    by_cases h : ψ = d <;> simp [rbLoss_apply, h, relativeBeliefRatio_apply, div_eq_mul_inv]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ (fun ψ ↦ relativeBeliefRatio πΨ πPost ψ)
    (Finset.mem_univ d),
    ← Finset.add_sum_erase Finset.univ
      (fun ψ ↦ if ψ = d then (0 : ℝ) else relativeBeliefRatio πΨ πPost ψ) (Finset.mem_univ d)]
  simp only [↓reduceIte, zero_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
  rw [ite_eq_right]
  exact fun h ↦ ((Finset.mem_erase.mp hψ).1 h).elim

/-- Posterior risk minimization under `rbLoss` on a finite discrete space is equivalent to
maximizing `relativeBeliefRatio`. -/
theorem posteriorRisk_rbLoss_le_iff {πΨ πPost : E → ℝ} (hπPost : ∀ ψ, 0 ≤ πPost ψ) (d₁ d₂ : E) :
    posteriorRisk (densityMeasure Measure.count πPost) (rbLoss id πΨ) d₁ ≤
      posteriorRisk (densityMeasure Measure.count πPost) (rbLoss id πΨ) d₂ ↔
      relativeBeliefRatio πΨ πPost d₂ ≤ relativeBeliefRatio πΨ πPost d₁ := by
  rw [posteriorRisk_rbLoss_eq_sum hπPost d₁, posteriorRisk_rbLoss_eq_sum hπPost d₂]
  constructor <;> intro h <;> linarith

variable [MeasurableSpace 𝓧]

/-- On a finite discrete space $E$ with counting measure and $\pi_\Psi > 0$, any relative belief
estimator $\psi_{RB} : \mathcal{X} \to E$ is a Bayes rule for `rbLoss id πΨ`. -/
theorem isBayesEstimator_rbEstimator_of_finite {μ : Measure 𝓧} [SFinite μ]
    {πΨ : E → ℝ} (hπΨ_pos : ∀ ψ, 0 < πΨ ψ)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x)
    {ψRB : 𝓧 → E} (hψRB_meas : Measurable ψRB)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count πΨ mCond x →
      IsRelativeBeliefEstimate πΨ
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) (ψRB x)) :
    IsBayesEstimator (fun ψ d ↦ ENNReal.ofReal (rbLoss id πΨ ψ d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψRB hψRB_meas)
      (densityMeasure Measure.count πΨ) := by
  refine isBayesEstimator_samplingKernel_of_posteriorDensity_integral_le
    Measurable.of_discrete (fun ψ ↦ (hπΨ_pos ψ).le) hmCond_meas hmCond_nn
    (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    Measurable.of_discrete (rbLoss_nonneg (fun ψ ↦ (hπΨ_pos ψ).le)) hψRB_meas
    (fun _ _ _ ↦ Integrable.of_finite) (fun x d hm ↦ ?_)
  have hpiPost : ∀ ψ, 0 ≤ posteriorDensity Measure.count πΨ mCond ψ x :=
    fun ψ ↦ posteriorDensity_nonneg (fun ζ ↦ (hπΨ_pos ζ).le) (hmCond_nn · x)
  have h_iff := (posteriorRisk_rbLoss_le_iff (πΨ := πΨ) hpiPost (ψRB x) d).mpr
    ((isRelativeBeliefEstimate_iff.mp (hRB x hm)) d)
  have hsw : ∀ d' : E,
      ∫ ψ, rbLoss id πΨ ψ d' * posteriorDensity Measure.count πΨ mCond ψ x ∂Measure.count =
        posteriorRisk (densityMeasure Measure.count
          (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (rbLoss id πΨ) d' :=
    fun d' ↦ by
      rw [posteriorRisk_apply, integral_densityMeasure_real Measurable.of_discrete.aemeasurable
        (Eventually.of_forall hpiPost)]
      exact integral_congr_ae (Eventually.of_forall fun ψ ↦ mul_comm _ _)
  rw [hsw (ψRB x), hsw d]
  exact h_iff

/-- The prior risk of $\delta$ under $L_{RB}$ equals the sum over $\psi \in E$ of the conditional
error probability $M(\delta(x) \ne \psi \mid \psi)$. -/
theorem priorRisk_rbLoss_eq_sum_errorProb {μ : Measure 𝓧} [SFinite μ]
    {πΨ : E → ℝ} (hπΨ_pos : ∀ ψ, 0 < πΨ ψ)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    {δ : 𝓧 → E} (hδ : Measurable δ) :
    avgRisk (fun ψ d ↦ ENNReal.ofReal (rbLoss id πΨ ψ d))
        (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic δ hδ)
        (densityMeasure Measure.count πΨ) =
      ∑' ψ : E, samplingKernel μ mCond hmCond_meas ψ {x | δ x ≠ ψ} := by
  have _ : Fintype E := Fintype.ofFinite E
  rw [avgRisk_eq_lintegral_estimatorRisk, lintegral_densityMeasure Measurable.of_discrete
    (by measurability), lintegral_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Measure.count_singleton, mul_one,
    Kernel.map_apply _ hδ, samplingKernel_apply,
    lintegral_map (Measurable.of_discrete (α := E)).ennreal_ofReal hδ]
  have hset : ({x : 𝓧 | δ x ≠ ψ} : Set 𝓧) = δ ⁻¹' ({ψ} : Set E)ᶜ := rfl
  have hfun : (fun x : 𝓧 ↦ ENNReal.ofReal (πΨ ψ) *
      ENNReal.ofReal (rbLoss id πΨ ψ (δ x))) =
      fun x : 𝓧 ↦ ({x | δ x ≠ ψ} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    ext x; classical
    by_cases hx : δ x = ψ
    · simp [hx, rbLoss_apply]
    · simp only [rbLoss_apply, id_eq, Ne.symm hx, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (hπΨ_pos ψ).le, mul_inv_cancel₀ (hπΨ_pos ψ).ne', ENNReal.ofReal_one]
      exact (Set.indicator_of_mem hx (fun _ ↦ (1 : ℝ≥0∞))).symm
  rw [← lintegral_const_mul (ENNReal.ofReal (πΨ ψ))
    (f := fun a ↦ ENNReal.ofReal (rbLoss id πΨ ψ (δ a)))
    (ENNReal.measurable_ofReal.comp ((Measurable.of_discrete (f := rbLoss id πΨ ψ)).comp hδ))]
  simp_rw [hfun]
  rw [hset, lintegral_indicator (hδ (measurableSet_singleton ψ).compl), setLIntegral_one]

/-- Posterior risk minimization under `mapDiscreteLoss` on a finite discrete space is equivalent to
maximizing $\pi_{\mathrm{post}}$. -/
theorem posteriorRisk_mapDiscreteLoss_eq_one_sub {πPost : E → ℝ}
    (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hnorm : ∑' ψ : E, πPost ψ = 1) (d : E) :
    posteriorRisk (densityMeasure Measure.count πPost) (mapDiscreteLoss id) d =
      1 - πPost d := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  rw [posteriorRisk_apply, integral_densityMeasure_count_finite πPost hπPost]
  simp only [tsum_fintype] at hnorm ⊢
  have hterm : ∀ ψ : E, πPost ψ * mapDiscreteLoss id ψ d = if ψ = d then 0 else πPost ψ :=
    fun ψ ↦ by by_cases h : ψ = d <;> simp [mapDiscreteLoss_apply, h]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ πPost (Finset.mem_univ d)] at hnorm
  rw [← Finset.add_sum_erase Finset.univ (fun ψ ↦ if ψ = d then 0 else πPost ψ)
    (Finset.mem_univ d)]
  have hrest : ∑ ψ ∈ Finset.univ.erase d, (if ψ = d then (0 : ℝ) else πPost ψ) =
      ∑ ψ ∈ Finset.univ.erase d, πPost ψ := by
    refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
    rw [ite_eq_right]
    exact fun h ↦ ((Finset.mem_erase.mp hψ).1 h).elim
  simp only [↓reduceIte, zero_add, hrest]
  linarith

/-- On a finite discrete space $E$, any MAP estimator $\psi_{MAP}$ is a Bayes rule for
`mapDiscreteLoss id`. -/
theorem isBayesEstimator_mapEstimator_of_finite {μ : Measure 𝓧} [SFinite μ]
    {πΨ : E → ℝ} (hπΨ_pos : ∀ ψ, 0 < πΨ ψ)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x)
    {ψMAP : 𝓧 → E} (hψMAP_meas : Measurable ψMAP)
    (hMAP : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count πΨ mCond x →
      IsMAPEstimate (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) (ψMAP x)) :
    IsBayesEstimator (fun ψ d ↦ ENNReal.ofReal (mapDiscreteLoss id ψ d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψMAP hψMAP_meas)
      (densityMeasure Measure.count πΨ) := by
  refine isBayesEstimator_samplingKernel_of_posteriorDensity_integral_le
    Measurable.of_discrete (fun ψ ↦ (hπΨ_pos ψ).le) hmCond_meas hmCond_nn
    (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    Measurable.of_discrete (mapDiscreteLoss_nonneg id) hψMAP_meas
    (fun _ _ _ ↦ Integrable.of_finite) (fun x d hm ↦ ?_)
  have hpiPost : ∀ ψ, 0 ≤ posteriorDensity Measure.count πΨ mCond ψ x :=
    fun ψ ↦ posteriorDensity_nonneg (fun ζ ↦ (hπΨ_pos ζ).le) (hmCond_nn · x)
  have _ : Fintype E := Fintype.ofFinite E
  have hnorm : ∑' ψ : E, posteriorDensity Measure.count πΨ mCond ψ x = 1 := by
    have hint := integral_posteriorDensity (ν := Measure.count) (π := πΨ) (f := mCond) hm
    rw [integral_fintype Integrable.of_finite] at hint
    simpa [tsum_fintype] using hint
  have hrisk : ∀ d' : E,
      ∫ ψ, mapDiscreteLoss id ψ d' * posteriorDensity Measure.count πΨ mCond ψ x ∂Measure.count =
        1 - posteriorDensity Measure.count πΨ mCond d' x := fun d' ↦ by
    have hsw :
        ∫ ψ, mapDiscreteLoss id ψ d' * posteriorDensity Measure.count πΨ mCond ψ x ∂Measure.count =
          posteriorRisk (densityMeasure Measure.count
            (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (mapDiscreteLoss id) d' := by
      rw [posteriorRisk_apply, integral_densityMeasure_real Measurable.of_discrete.aemeasurable
        (Eventually.of_forall hpiPost)]
      exact integral_congr_ae (Eventually.of_forall fun ψ ↦ mul_comm _ _)
    rw [hsw, posteriorRisk_mapDiscreteLoss_eq_one_sub hpiPost hnorm d']
  rw [hrisk (ψMAP x), hrisk d]
  exact sub_le_sub_left ((isMAPEstimate_iff.mp (hMAP x hm)) d) 1

/-- The prior risk of $\delta$ under $L_{MAP}$ equals the prior-weighted sum of conditional error
probabilities $\sum_{\psi \in E} \pi_\Psi(\psi)\,M(\delta(x) \ne \psi \mid \psi)$. -/
theorem priorRisk_mapDiscreteLoss_eq_sum_weighted_errorProb {μ : Measure 𝓧} [SFinite μ]
    (πΨ : E → ℝ) {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    {δ : 𝓧 → E} (hδ : Measurable δ) :
    avgRisk (fun ψ d ↦ ENNReal.ofReal (mapDiscreteLoss id ψ d))
        (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic δ hδ)
        (densityMeasure Measure.count πΨ) =
      ∑' ψ : E, ENNReal.ofReal (πΨ ψ) * samplingKernel μ mCond hmCond_meas ψ {x | δ x ≠ ψ} := by
  have _ : Fintype E := Fintype.ofFinite E
  rw [avgRisk_eq_lintegral_estimatorRisk, lintegral_densityMeasure Measurable.of_discrete
    (by measurability), lintegral_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Measure.count_singleton, mul_one,
    Kernel.map_apply _ hδ, samplingKernel_apply,
    lintegral_map (Measurable.of_discrete (α := E)).ennreal_ofReal hδ]
  have hset : ({x : 𝓧 | δ x ≠ ψ} : Set 𝓧) = δ ⁻¹' ({ψ} : Set E)ᶜ := rfl
  have hfun : (fun x : 𝓧 ↦ ENNReal.ofReal (mapDiscreteLoss id ψ (δ x))) =
      fun x : 𝓧 ↦ ({x | δ x ≠ ψ} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    ext x; classical
    by_cases hx : δ x = ψ
    · simp [hx, mapDiscreteLoss_apply]
    · simp only [mapDiscreteLoss_apply, id_eq, Ne.symm hx, ↓reduceIte, ENNReal.ofReal_one]
      exact (Set.indicator_of_mem hx (fun _ ↦ (1 : ℝ≥0∞))).symm
  change ENNReal.ofReal (πΨ ψ) *
      (∫⁻ x, ENNReal.ofReal (mapDiscreteLoss id ψ (δ x)) ∂densityMeasure μ (mCond ψ)) = _
  simp_rw [hfun]
  rw [hset, lintegral_indicator (hδ (measurableSet_singleton ψ).compl), setLIntegral_one]

end FiniteDiscreteTheorems

section PriorRiskComparison

/-- Prior risk domination: when $0 < \pi_\Psi \le 1$, the prior risk of any rule $\delta$ under
$L_{MAP}$ is at most its prior risk under $L_{RB}$. -/
theorem priorRisk_mapDiscreteLoss_le_rbLoss {E 𝓧 : Type*} [MeasurableSpace E] [MeasurableSpace 𝓧]
    {μ : Measure 𝓧} [SFinite μ] {πΨ : E → ℝ} (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_le : ∀ ψ, πΨ ψ ≤ 1)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    {δ : 𝓧 → E} (hδ : Measurable δ) :
    avgRisk (fun ψ d ↦ ENNReal.ofReal (mapDiscreteLoss id ψ d))
        (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic δ hδ)
        (densityMeasure Measure.count πΨ) ≤
      avgRisk (fun ψ d ↦ ENNReal.ofReal (rbLoss id πΨ ψ d))
        (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic δ hδ)
        (densityMeasure Measure.count πΨ) :=
  avgRisk_mono fun θ ψ ↦ ENNReal.ofReal_le_ofReal (mapDiscreteLoss_le_rbLoss hπΨ_pos hπΨ_le θ ψ)

end PriorRiskComparison

/-! ### Countable Discrete Parameter Space: Pointwise Convergence and Conditional Admissibility -/

section CountableParameterSpace

/-- Strict pointwise optimality of $\psi_{RB}$ for `rbTruncScore` whenever $0 < \eta \le
\pi_\Psi(\psi_{RB})$ and $\psi_{RB}$ is the unique maximizer of $RB_\Psi$. -/
theorem rbTruncScore_strict_max_of_le {E : Type*} {η : ℝ} {πΨ πPost : E → ℝ}
    (hπΨ : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    {ψRB : E} (huniq : IsUniqueRelativeBeliefEstimate πΨ πPost ψRB)
    (hη_le : η ≤ πΨ ψRB) {d : E} (hd : d ≠ ψRB) :
    rbTruncScore η πΨ πPost d < rbTruncScore η πΨ πPost ψRB := by
  have hle : rbTruncScore η πΨ πPost d ≤ relativeBeliefRatio πΨ πPost d :=
    rbTruncScore_le_relativeBeliefRatio hπΨ hπPost d
  have hlt : relativeBeliefRatio πΨ πPost d < relativeBeliefRatio πΨ πPost ψRB :=
    (isUniqueRelativeBeliefEstimate_iff.mp huniq).2 d hd
  have heq : rbTruncScore η πΨ πPost ψRB = relativeBeliefRatio πΨ πPost ψRB :=
    rbTruncScore_eq_relativeBeliefRatio hη_le
  exact lt_of_le_of_lt hle (heq ▸ hlt)

variable {E 𝓧 : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
private lemma summable_of_tsum_eq_one {f : E → ℝ} (hf : ∑' ψ : E, f ψ = 1) : Summable f := by
  by_contra hns
  have h0 : ∑' ψ : E, f ψ = 0 := tsum_eq_zero_of_not_summable hns
  linarith

private lemma isProbabilityMeasure_densityMeasure_count {πΨ : E → ℝ}
    (hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ) (hπΨ_sum : ∑' ψ : E, πΨ ψ = 1) :
    IsProbabilityMeasure (densityMeasure Measure.count πΨ) := by
  refine ⟨?_⟩
  rw [densityMeasure_apply Measure.count πΨ MeasurableSet.univ, setLIntegral_univ,
    lintegral_countable']
  have h_tsum_enn : ∑' ψ : E, ENNReal.ofReal (πΨ ψ) * Measure.count {ψ} =
      ENNReal.ofReal (∑' ψ : E, πΨ ψ) := by
    simp_rw [Measure.count_singleton, mul_one]
    exact (ENNReal.ofReal_tsum_of_nonneg hπΨ_nn (summable_of_tsum_eq_one hπΨ_sum)).symm
  rw [h_tsum_enn, hπΨ_sum, ENNReal.ofReal_one]

omit [MeasurableSingletonClass E] in
private lemma lintegral_tsum_ofReal_mul_mCond [MeasurableSpace 𝓧] {μ : Measure 𝓧}
    {c : E → ℝ} (hc_nn : ∀ ψ, 0 ≤ c ψ) (hc_sum : Summable c)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1) :
    ∫⁻ x, ∑' ψ : E, ENNReal.ofReal (c ψ * mCond ψ x) ∂μ = ENNReal.ofReal (∑' ψ : E, c ψ) := by
  have hm_int : ∀ ψ : E, Integrable (mCond ψ) μ := fun ψ ↦ by
    by_contra hnot
    have hi := hmCond_int ψ
    rw [integral_undef hnot] at hi
    exact zero_ne_one hi
  have hf_meas : ∀ ψ : E, Measurable (fun x ↦ ENNReal.ofReal (c ψ * mCond ψ x)) := fun ψ ↦
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (hmCond_meas.comp measurable_prodMk_left))
  rw [lintegral_tsum fun ψ ↦ (hf_meas ψ).aemeasurable]
  have hinner : ∀ ψ : E, ∫⁻ x, ENNReal.ofReal (c ψ * mCond ψ x) ∂μ = ENNReal.ofReal (c ψ) :=
    fun ψ ↦ by
      simp_rw [ENNReal.ofReal_mul (hc_nn ψ)]
      have hmψ : Measurable (fun x ↦ ENNReal.ofReal (mCond ψ x)) :=
        ENNReal.measurable_ofReal.comp (hmCond_meas.comp measurable_prodMk_left)
      rw [lintegral_const_mul _ hmψ, ← ofReal_integral_eq_lintegral_ofReal (hm_int ψ)
        (Eventually.of_forall (hmCond_nn ψ)), hmCond_int ψ, ENNReal.ofReal_one, mul_one]
  simp_rw [hinner]
  exact (ENNReal.ofReal_tsum_of_nonneg hc_nn hc_sum).symm

private lemma ae_integrable_mul_sampling_count [MeasurableSpace 𝓧] {μ : Measure 𝓧}
    {πΨ : E → ℝ} (hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ) (hπΨ_sum : Summable πΨ)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1) :
    ∀ᵐ x ∂μ, Integrable (fun ψ ↦ πΨ ψ * mCond ψ x) Measure.count := by
  have hf_meas : ∀ ψ : E, Measurable (fun x ↦ ENNReal.ofReal (πΨ ψ * mCond ψ x)) := fun ψ ↦
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (hmCond_meas.comp measurable_prodMk_left))
  have hsum_meas : Measurable (fun x ↦ ∑' ψ : E, ENNReal.ofReal (πΨ ψ * mCond ψ x)) := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun ψ _ ↦ hf_meas ψ
  have hswap := lintegral_tsum_ofReal_mul_mCond hπΨ_nn hπΨ_sum hmCond_meas hmCond_nn hmCond_int
  filter_upwards [ae_lt_top hsum_meas (by rw [hswap]; exact ENNReal.ofReal_ne_top)] with x hx
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  change ∫⁻ ψ : E, ‖πΨ ψ * mCond ψ x‖ₑ ∂Measure.count < ∞
  have heq : (fun ψ : E ↦ ‖πΨ ψ * mCond ψ x‖ₑ) =
      fun ψ ↦ ENNReal.ofReal (πΨ ψ * mCond ψ x) := by
    ext ψ; exact Real.eNorm_eq_ofReal (mul_nonneg (hπΨ_nn ψ) (hmCond_nn ψ x))
  rw [heq, lintegral_countable']
  simpa using hx

/-- On a countable discrete parameter space $E$ with counting measure and $\eta > 0$, when
$\pi_{\mathrm{post}}$ is summable, the posterior risk of $d$ under $L_{RB,\eta}$ splits as
$\sum_{\psi} \pi_{\mathrm{post}}(\psi) / \max(\eta, \pi_\Psi(\psi)) -
\mathrm{rbTruncScore}(\eta, \pi_\Psi, \pi_{\mathrm{post}}, d)$. -/
theorem posteriorRisk_rbTruncLoss_eq {η : ℝ} (hη : 0 < η) {πΨ πPost : E → ℝ}
    (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hsum : Summable πPost) (d : E) :
    posteriorRisk (densityMeasure Measure.count πPost) (rbTruncLoss η id πΨ) d =
      (∑' ψ : E, rbTruncScore η πΨ πPost ψ) - rbTruncScore η πΨ πPost d := by
  classical
  have hscore_sum : Summable (rbTruncScore η πΨ πPost) := by
    refine Summable.of_nonneg_of_le (rbTruncScore_nonneg hη hπPost) (fun ψ ↦ ?_)
      (hsum.mul_left η⁻¹)
    rw [rbTruncScore_apply, div_eq_mul_inv, mul_comm (η⁻¹)]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (lt_of_lt_of_le hη (le_max_left _ _)) hη).mpr (le_max_left _ _)) (hπPost ψ)
  have hprod_sum : Summable (fun ψ : E ↦ πPost ψ * rbTruncLoss η id πΨ ψ d) := by
    refine Summable.of_nonneg_of_le
      (fun ψ ↦ mul_nonneg (hπPost ψ) (rbTruncLoss_nonneg_and_le hη id πΨ ψ d).1)
      (fun ψ ↦ mul_le_mul_of_nonneg_left (rbTruncLoss_nonneg_and_le hη id πΨ ψ d).2 (hπPost ψ))
      (hsum.mul_right η⁻¹)
  have hint_prod : Integrable (fun ψ : E ↦ πPost ψ * rbTruncLoss η id πΨ ψ d) Measure.count := by
    rw [integrable_count_iff]
    exact hprod_sum.congr (fun ψ ↦
      (Real.norm_of_nonneg (mul_nonneg (hπPost ψ) (rbTruncLoss_nonneg_and_le hη id πΨ ψ d).1)).symm)
  have hae : AEMeasurable πPost Measure.count := Measurable.of_discrete.aemeasurable
  rw [posteriorRisk_apply, integral_densityMeasure_real hae (Eventually.of_forall hπPost),
    integral_countable hint_prod]
  have hterm : ∀ ψ : E, (Measure.count : Measure E).real {ψ} • (πPost ψ * rbTruncLoss η id πΨ ψ d) =
      if ψ = d then 0 else rbTruncScore η πΨ πPost ψ := fun ψ ↦ by
    rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul]
    by_cases h : ψ = d
    · simp [rbTruncLoss_apply, h]
    · simp [rbTruncLoss_apply, h, rbTruncScore_apply, div_eq_mul_inv]
  simp_rw [hterm]
  have hsplit : (∑' ψ : E, rbTruncScore η πΨ πPost ψ) =
      rbTruncScore η πΨ πPost d +
        ∑' ψ : E, if ψ = d then 0 else rbTruncScore η πΨ πPost ψ :=
    hscore_sum.tsum_eq_add_tsum_ite d
  linarith

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Existence of a global maximizer of `rbTruncScore` on any nonempty space with a nonnegative
summable posterior density and $\eta > 0$. -/
theorem exists_max_rbTruncScore [Nonempty E] {η : ℝ} (hη : 0 < η) {πΨ πPost : E → ℝ}
    (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hsum : Summable πPost) :
    ∃ d₀ : E, ∀ d : E, rbTruncScore η πΨ πPost d ≤ rbTruncScore η πΨ πPost d₀ := by
  classical
  by_cases hpos : ∃ w : E, 0 < πPost w
  · obtain ⟨w, hw_pos⟩ := hpos
    let score := rbTruncScore η πΨ πPost
    have hs₀_pos : 0 < score w :=
      div_pos hw_pos (lt_of_lt_of_le hη (le_max_left _ _))
    have hw_ge : η * score w ≤ πPost w := by
      have hle_div : score w ≤ πPost w / η :=
        div_le_div_of_nonneg_left hw_pos.le hη (le_max_left _ _)
      rwa [le_div_iff₀ hη, mul_comm] at hle_div
    have hcof : {u : E | πPost u < η * score w}ᶜ.Finite :=
      hsum.tendsto_cofinite_zero (Iio_mem_nhds (mul_pos hη hs₀_pos))
    have hS_fin : {u : E | η * score w ≤ πPost u}.Finite :=
      hcof.subset fun u hu hlt ↦ not_lt_of_ge (Set.mem_ofPred_eq.mp hu) (Set.mem_ofPred_eq.mp hlt)
    let Fs : Finset E := hS_fin.toFinset
    have hw_mem : w ∈ Fs := (Set.Finite.mem_toFinset hS_fin).mpr hw_ge
    obtain ⟨d₀, -, hd₀_max⟩ := Fs.exists_max_image score ⟨w, hw_mem⟩
    refine ⟨d₀, fun d ↦ ?_⟩
    by_cases hd : d ∈ Fs
    · exact hd₀_max d hd
    · have hlt : πPost d < η * score w :=
        not_le.mp fun hs ↦ hd ((Set.Finite.mem_toFinset hS_fin).mpr hs)
      have h1 : score d ≤ πPost d / η :=
        div_le_div_of_nonneg_left (hπPost d) hη (le_max_left _ _)
      exact (lt_of_le_of_lt h1 ((div_lt_iff₀ hη).mpr (by linarith))).le.trans (hd₀_max w hw_mem)
  · push Not at hpos
    obtain ⟨d₀⟩ := ‹Nonempty E›
    have hzero : ∀ d : E, rbTruncScore η πΨ πPost d = 0 := fun d ↦ by
      rw [rbTruncScore_apply, le_antisymm (hpos d) (hπPost d), zero_div]
    exact ⟨d₀, fun d ↦ by rw [hzero d, hzero d₀]⟩

/-- Existence of a Bayes action minimizing posterior risk under `rbTruncLoss η id πΨ` on a nonempty
countable discrete space for every $\eta > 0$ and summable nonnegative posterior. -/
theorem exists_bayesAction_rbTruncLoss [Nonempty E] {η : ℝ} (hη : 0 < η) {πΨ πPost : E → ℝ}
    (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hsum : Summable πPost) :
    ∃ d₀ : E, ∀ d : E,
      posteriorRisk (densityMeasure Measure.count πPost) (rbTruncLoss η id πΨ) d₀ ≤
        posteriorRisk (densityMeasure Measure.count πPost) (rbTruncLoss η id πΨ) d := by
  obtain ⟨d₀, hd₀⟩ := exists_max_rbTruncScore hη (πΨ := πΨ) hπPost hsum
  refine ⟨d₀, fun d ↦ ?_⟩
  rw [posteriorRisk_rbTruncLoss_eq hη hπPost hsum d₀,
    posteriorRisk_rbTruncLoss_eq hη hπPost hsum d]
  exact sub_le_sub_left (hd₀ d) _

/-- Existence of a pointwise Bayes action at any observation $x$ with $m(x) > 0$ on a nonempty
countable discrete space for every $\eta > 0$. -/
theorem exists_bayesAction_rbTruncLoss_posteriorDensity [Nonempty E]
    {πΨ : E → ℝ} (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) {mCond : E → 𝓧 → ℝ} (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x)
    {x : 𝓧} (hm : 0 < priorPredictiveDensity Measure.count πΨ mCond x)
    {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : E, ∀ d : E,
      posteriorRisk (densityMeasure Measure.count
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (rbTruncLoss η id πΨ) d₀ ≤
      posteriorRisk (densityMeasure Measure.count
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (rbTruncLoss η id πΨ) d := by
  have hpost_nn : ∀ ψ, 0 ≤ posteriorDensity Measure.count πΨ mCond ψ x :=
    fun ψ ↦ posteriorDensity_nonneg hπΨ (hmCond_nn · x)
  have hsum_post : Summable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) := by
    have hpost_int : Integrable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)
        Measure.count := by
      by_contra h
      have hi := integral_posteriorDensity (ν := Measure.count) (π := πΨ) (f := mCond) hm
      rw [integral_undef h] at hi
      exact zero_ne_one hi
    rw [integrable_count_iff] at hpost_int
    exact hpost_int.congr fun ψ ↦ Real.norm_of_nonneg (hpost_nn ψ)
  exact exists_bayesAction_rbTruncLoss hη hpost_nn hsum_post

/-- On a countable discrete space $E$, when $\pi_\Psi > 0$, $\pi_{\mathrm{post}} \ge 0$ is
summable, and $\psi_{RB}$ uniquely maximizes $RB_\Psi$, $\psi_{RB}$ is the unique strict minimizer
of the posterior risk under $L_{RB,\eta}$ for every $0 < \eta \le \pi_\Psi(\psi_{RB})$. -/
theorem posteriorRisk_rbTruncLoss_strict_min_of_le {η : ℝ} (hη : 0 < η)
    {πΨ πPost : E → ℝ} (hπΨ : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (hsum : Summable πPost) {ψRB : E} (huniq : IsUniqueRelativeBeliefEstimate πΨ πPost ψRB)
    (hη_le : η ≤ πΨ ψRB) {d : E} (hd : d ≠ ψRB) :
    posteriorRisk (densityMeasure Measure.count πPost) (rbTruncLoss η id πΨ) ψRB <
      posteriorRisk (densityMeasure Measure.count πPost) (rbTruncLoss η id πΨ) d := by
  rw [posteriorRisk_rbTruncLoss_eq hη hπPost hsum ψRB,
    posteriorRisk_rbTruncLoss_eq hη hπPost hsum d]
  exact sub_lt_sub_left (rbTruncScore_strict_max_of_le hπΨ hπPost huniq hη_le hd) _

/-- Pointwise Bayes-rule identification under truncated relative belief loss: on a countable
discrete space $E$ with $\pi_\Psi > 0$, for every $x$ with $m(x) > 0$, any action $d$ minimizing
posterior risk under $L_{RB,\eta}$ equals $\psi_{RB}(x)$ for all
$0 < \eta \le \pi_\Psi(\psi_{RB}(x))$. -/
theorem bayesRule_rbTruncLoss_eq_of_le {πΨ : E → ℝ} (hπΨ : ∀ ψ, 0 < πΨ ψ)
    {mCond : E → 𝓧 → ℝ} (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x)
    {x : 𝓧} (hm : 0 < priorPredictiveDensity Measure.count πΨ mCond x)
    {ψRB : E}
    (huniq : IsUniqueRelativeBeliefEstimate πΨ
      (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) ψRB)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ πΨ ψRB) {d : E}
    (hmin : ∀ d' : E,
      posteriorRisk (densityMeasure Measure.count
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (rbTruncLoss η id πΨ) d ≤
      posteriorRisk (densityMeasure Measure.count
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (rbTruncLoss η id πΨ) d') :
    d = ψRB := by
  have hpost_nn : ∀ ψ, 0 ≤ posteriorDensity Measure.count πΨ mCond ψ x :=
    fun ψ ↦ posteriorDensity_nonneg (fun ζ ↦ (hπΨ ζ).le) (hmCond_nn · x)
  have hsum_post : Summable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) := by
    have hpost_int : Integrable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)
        Measure.count := by
      by_contra h
      have hi := integral_posteriorDensity (ν := Measure.count) (π := πΨ) (f := mCond) hm
      rw [integral_undef h] at hi
      exact zero_ne_one hi
    rw [integrable_count_iff] at hpost_int
    exact hpost_int.congr fun ψ ↦ Real.norm_of_nonneg (hpost_nn ψ)
  by_contra hd
  exact (posteriorRisk_rbTruncLoss_strict_min_of_le hη_pos hπΨ hpost_nn hsum_post
    huniq hη_le hd).not_ge (hmin ψRB)

/-- Pointwise limiting-Bayes convergence: on a countable discrete space $E$ with $\pi_\Psi > 0$,
for every $x$ with $m(x) > 0$ and unique relative belief estimate $\psi_{RB}(x)$, any family of
pointwise Bayes rules $\delta_\eta(x)$ under $L_{RB,\eta}$ converges to $\psi_{RB}(x)$ as
$\eta \to 0^+$ in any topological space structure on $E$. -/
theorem tendsto_bayesRule_rbTruncLoss_eq_rbEstimator [TopologicalSpace E]
    {πΨ : E → ℝ} (hπΨ : ∀ ψ, 0 < πΨ ψ) {mCond : E → 𝓧 → ℝ} (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x)
    {x : 𝓧} (hm : 0 < priorPredictiveDensity Measure.count πΨ mCond x)
    {ψRB : E}
    (huniq : IsUniqueRelativeBeliefEstimate πΨ
      (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) ψRB)
    (δ : ℝ → E)
    (hδ : ∀ η : ℝ, 0 < η → ∀ d' : E,
      posteriorRisk (densityMeasure Measure.count
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (rbTruncLoss η id πΨ) (δ η) ≤
      posteriorRisk (densityMeasure Measure.count
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (rbTruncLoss η id πΨ) d') :
    Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 ψRB) := by
  refine tendsto_nhds.mpr fun s _hs hψRB ↦ ?_
  filter_upwards [Ioc_mem_nhdsGT (hπΨ ψRB)] with η ⟨hη_pos, hη_le⟩
  change δ η ∈ s
  rw [bayesRule_rbTruncLoss_eq_of_le hπΨ hmCond_nn hm huniq hη_pos hη_le (hδ η hη_pos)]
  exact hψRB

variable [MeasurableSpace 𝓧]

/-- Global Bayes optimality under truncated loss: whenever $\eta > 0$ satisfies $\eta \le
\pi_\Psi(\psi_{RB}(x))$ for all $x$ with $m(x) > 0$, $\psi_{RB}$ is a Bayes estimator for
$L_{RB,\eta}$. -/
theorem isBayesEstimator_rbTruncLoss_of_le {μ : Measure 𝓧} [SFinite μ]
    {πΨ : E → ℝ} (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_sum : ∑' ψ : E, πΨ ψ = 1)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1)
    {ψRB : 𝓧 → E} (hψRB_meas : Measurable ψRB)
    (huniq : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count πΨ mCond x →
      IsUniqueRelativeBeliefEstimate πΨ
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) (ψRB x))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count πΨ mCond x → η ≤ πΨ (ψRB x)) :
    IsBayesEstimator (fun ψ d ↦ ENNReal.ofReal (rbTruncLoss η id πΨ ψ d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψRB hψRB_meas)
      (densityMeasure Measure.count πΨ) := by
  have hpred_int : ∀ᵐ x ∂μ, Integrable (fun ψ ↦ πΨ ψ * mCond ψ x) Measure.count :=
    ae_integrable_mul_sampling_count (fun ψ ↦ (hπΨ_pos ψ).le) (summable_of_tsum_eq_one hπΨ_sum)
      hmCond_meas hmCond_nn hmCond_int
  refine isBayesEstimator_samplingKernel_of_posteriorDensity_integral_le
    Measurable.of_discrete (fun ψ ↦ (hπΨ_pos ψ).le) hmCond_meas hmCond_nn hpred_int
    Measurable.of_discrete (fun ψ d ↦ (rbTruncLoss_nonneg_and_le hη_pos id πΨ ψ d).1) hψRB_meas
    (fun x d hm ↦ ?_) (fun x d hm ↦ ?_)
  · have hpiPost_int : Integrable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)
        Measure.count := by
      by_contra h
      have hi := integral_posteriorDensity (ν := Measure.count) (π := πΨ) (f := mCond) hm
      rw [integral_undef h] at hi; exact zero_ne_one hi
    refine hpiPost_int.bdd_mul (c := η⁻¹) ?_ (ae_of_all _ fun ψ ↦ ?_)
    · exact Measurable.of_discrete.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (rbTruncLoss_nonneg_and_le hη_pos id πΨ ψ d).1]
      exact (rbTruncLoss_nonneg_and_le hη_pos id πΨ ψ d).2
  · have hpiPost_nn : ∀ ψ, 0 ≤ posteriorDensity Measure.count πΨ mCond ψ x :=
      fun ψ ↦ posteriorDensity_nonneg (fun ζ ↦ (hπΨ_pos ζ).le) (hmCond_nn · x)
    have hpiPost_sum : Summable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) := by
      have hpiPost_int : Integrable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)
          Measure.count := by
        by_contra h
        have hi := integral_posteriorDensity (ν := Measure.count) (π := πΨ) (f := mCond) hm
        rw [integral_undef h] at hi; exact zero_ne_one hi
      rw [integrable_count_iff] at hpiPost_int
      exact hpiPost_int.congr fun ψ ↦ Real.norm_of_nonneg (hpiPost_nn ψ)
    have hsw : ∀ d' : E,
        ∫ ψ, rbTruncLoss η id πΨ ψ d' * posteriorDensity Measure.count πΨ mCond ψ x
            ∂Measure.count =
          posteriorRisk (densityMeasure Measure.count
            (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)) (rbTruncLoss η id πΨ) d' :=
      fun d' ↦ by
        rw [posteriorRisk_apply, integral_densityMeasure_real Measurable.of_discrete.aemeasurable
          (Eventually.of_forall hpiPost_nn)]
        exact integral_congr_ae (Eventually.of_forall fun ψ ↦ mul_comm _ _)
    rw [hsw (ψRB x), hsw d]
    by_cases hd : d = ψRB x
    · rw [hd]
    · exact (posteriorRisk_rbTruncLoss_strict_min_of_le hη_pos hπΨ_pos hpiPost_nn hpiPost_sum
        (huniq x hm) (hη_le x hm) hd).le

/-- On a finite discrete space $E$ with $\pi_\Psi > 0$, any relative belief estimator $\psi_{RB}$
is an admissible estimator with respect to $L_{RB}$. -/
theorem isAdmissibleEstimator_rbEstimator_of_finite {E' : Type*} [Finite E'] [MeasurableSpace E']
    [MeasurableSingletonClass E'] {μ : Measure 𝓧} [SFinite μ]
    {πΨ : E' → ℝ} (hπΨ_pos : ∀ ψ, 0 < πΨ ψ)
    {mCond : E' → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1)
    {ψRB : 𝓧 → E'} (hψRB_meas : Measurable ψRB)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count πΨ mCond x →
      IsRelativeBeliefEstimate πΨ
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) (ψRB x)) :
    IsAdmissibleEstimator (fun ψ d ↦ ENNReal.ofReal (rbLoss id πΨ ψ d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψRB hψRB_meas) := by
  have _ : Fintype E' := Fintype.ofFinite E'
  have _ : IsMarkovKernel (Kernel.deterministic ψRB hψRB_meas) := inferInstance
  have hfin : avgRisk (fun ψ d ↦ ENNReal.ofReal (rbLoss id πΨ ψ d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψRB hψRB_meas)
      (densityMeasure Measure.count πΨ) < ∞ := by
    rw [priorRisk_rbLoss_eq_sum_errorProb hπΨ_pos hmCond_meas hψRB_meas, tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun ψ _ ↦ ?_
    have _ : IsMarkovKernel (samplingKernel μ mCond hmCond_meas) :=
      isMarkovKernel_samplingKernel μ hmCond_meas hmCond_nn hmCond_int
    exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top _ _)
  refine isAdmissibleEstimator_of_bayes_pos_singleton (fun ψ ↦ ?_) hfin
    (isBayesEstimator_rbEstimator_of_finite hπΨ_pos hmCond_meas hmCond_nn hψRB_meas hRB)
  rw [densityMeasure_count_singleton]
  exact ENNReal.ofReal_pos.mpr (hπΨ_pos ψ)

/-- On a countable discrete space $E$ with probability prior $\pi_\Psi > 0$ and Markov sampling
kernel, whenever $\eta > 0$ satisfies $\eta \le \pi_\Psi(\psi_{RB}(x))$ for all $x$ with
$m(x) > 0$, $\psi_{RB}$ is admissible with respect to $L_{RB,\eta}$. -/
theorem isAdmissibleEstimator_rbEstimator_of_countable {μ : Measure 𝓧} [SFinite μ]
    {πΨ : E → ℝ} (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_sum : ∑' ψ : E, πΨ ψ = 1)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1)
    {ψRB : 𝓧 → E} (hψRB_meas : Measurable ψRB)
    (huniq : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count πΨ mCond x →
      IsUniqueRelativeBeliefEstimate πΨ
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) (ψRB x))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count πΨ mCond x → η ≤ πΨ (ψRB x)) :
    IsAdmissibleEstimator (fun ψ d ↦ ENNReal.ofReal (rbTruncLoss η id πΨ ψ d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψRB hψRB_meas) := by
  have _ : IsProbabilityMeasure (densityMeasure Measure.count πΨ) :=
    isProbabilityMeasure_densityMeasure_count (fun ψ ↦ (hπΨ_pos ψ).le) hπΨ_sum
  have _ : IsMarkovKernel (samplingKernel μ mCond hmCond_meas) :=
    isMarkovKernel_samplingKernel μ hmCond_meas hmCond_nn hmCond_int
  have _ : IsMarkovKernel (Kernel.deterministic ψRB hψRB_meas) := inferInstance
  have hfin : avgRisk (fun ψ d ↦ ENNReal.ofReal (rbTruncLoss η id πΨ ψ d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψRB hψRB_meas)
      (densityMeasure Measure.count πΨ) < ∞ := by
    let κc := Kernel.deterministic ψRB hψRB_meas ∘ₖ samplingKernel μ mCond hmCond_meas
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := η⁻¹))
    rw [avgRisk_eq_lintegral_estimatorRisk]
    calc
      ∫⁻ ψ, estimatorRisk (fun ψ d ↦ ENNReal.ofReal (rbTruncLoss η id πΨ ψ d))
          (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψRB hψRB_meas) ψ
          ∂densityMeasure Measure.count πΨ
        ≤ ∫⁻ _ : E, ENNReal.ofReal η⁻¹ ∂densityMeasure Measure.count πΨ := by
          refine lintegral_mono fun ψ ↦ ?_
          rw [estimatorRisk_def]
          exact (lintegral_mono (μ := κc ψ) fun d ↦
            ENNReal.ofReal_le_ofReal (rbTruncLoss_nonneg_and_le hη_pos id πΨ ψ d).2).trans_eq
            (by simp)
      _ = ENNReal.ofReal η⁻¹ := by simp
  refine isAdmissibleEstimator_of_bayes_pos_singleton (fun ψ ↦ ?_) hfin
    (isBayesEstimator_rbTruncLoss_of_le hπΨ_pos hπΨ_sum hmCond_meas hmCond_nn hmCond_int
      hψRB_meas huniq hη_pos hη_le)
  rw [densityMeasure_count_singleton]
  exact ENNReal.ofReal_pos.mpr (hπΨ_pos ψ)

/-- Counterexample to global uniform-threshold Bayes optimality on a countable discrete parameter
space: on $\mathbb{N}$ with geometric prior $\pi_\Psi(n) = 3 \cdot 4^{-(n+1)}$ and positive
sampling model $m(x \mid n)$ on $\mathcal{X} = \mathbb{N}$ whose unique relative belief estimator
is $\psi_{RB}(x) = x$, for every fixed $\eta > 0$ there exist $x, d \in \mathbb{N}$ where $d$
achieves strictly smaller posterior risk than $\psi_{RB}(x) = x$ under $L_{RB,\eta}$. -/
theorem exists_countable_not_isBayesEstimator_rbEstimator :
    ∃ (πΨ : ℕ → ℝ) (mCond : ℕ → ℕ → ℝ),
      (∀ n, 0 < πΨ n) ∧ (∑' n : ℕ, πΨ n = 1) ∧
      (∀ n x, 0 < mCond n x) ∧ (∀ n, ∑' x : ℕ, mCond n x = 1) ∧
      (∀ x : ℕ, 0 < priorPredictiveDensity Measure.count πΨ mCond x) ∧
      (∀ x : ℕ, IsUniqueRelativeBeliefEstimate πΨ
        (fun n ↦ posteriorDensity Measure.count πΨ mCond n x) x) ∧
      ∀ η : ℝ, 0 < η → ∃ x d : ℕ,
        posteriorRisk (densityMeasure Measure.count
          (fun n ↦ posteriorDensity Measure.count πΨ mCond n x)) (rbTruncLoss η id πΨ) d <
        posteriorRisk (densityMeasure Measure.count
          (fun n ↦ posteriorDensity Measure.count πΨ mCond n x)) (rbTruncLoss η id πΨ) x := by
  let πΨ : ℕ → ℝ := fun n ↦ 3 * (1 / 4 : ℝ) ^ (n + 1)
  let mCond : ℕ → ℕ → ℝ := fun n x ↦
    if x = n then (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (x + 2) else (1 / 2 : ℝ) ^ (x + 2)
  have hπΨ_pos : ∀ n, 0 < πΨ n := fun n ↦ by dsimp [πΨ]; positivity
  have hπΨ_hasSum : HasSum πΨ 1 := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (3 / 4 : ℝ) using 1
    · ext n; dsimp [πΨ]; ring
    · norm_num
  have hπΨ_sum : Summable πΨ := hπΨ_hasSum.summable
  have hπΨ_tsum : ∑' n : ℕ, πΨ n = 1 := hπΨ_hasSum.tsum_eq
  have hmCond_pos : ∀ n x, 0 < mCond n x := fun n x ↦ by dsimp [mCond]; split_ifs <;> positivity
  have hhalf_hasSum : HasSum (fun x : ℕ ↦ (1 / 2 : ℝ) ^ (x + 2)) (1 / 2 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 4 : ℝ) using 1
    · ext x; ring
    · norm_num
  have hmCond_tsum : ∀ n, ∑' x : ℕ, mCond n x = 1 := fun n ↦ by
    have hsplit : (fun x ↦ mCond n x) =
        fun x ↦ (1 / 2 : ℝ) ^ (x + 2) + if x = n then (1 / 2 : ℝ) else 0 := by
      ext x; dsimp [mCond]; split_ifs <;> ring
    have hfin : Summable (fun x : ℕ ↦ if x = n then (1 / 2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {n}) fun x hx ↦ by
        rw [ite_eq_right]; exact fun h ↦ hx (by simpa using h)
    rw [hsplit, hhalf_hasSum.summable.tsum_add hfin, hhalf_hasSum.tsum_eq, tsum_ite_eq]; norm_num
  have hpred_sum : ∀ x, Summable (fun n ↦ πΨ n * mCond n x) := fun x ↦ by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hπΨ_pos n).le (hmCond_pos n x).le)
      (fun n ↦ mul_le_of_le_one_right (hπΨ_pos n).le ?_) hπΨ_sum
    dsimp [mCond]; split_ifs
    · have : (1 / 2 : ℝ) ^ (x + 2) ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ x + 2)).trans
          (by norm_num)
      linarith
    · exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpred_int : ∀ x, Integrable (fun n ↦ πΨ n * mCond n x) Measure.count := fun x ↦ by
    rw [integrable_count_iff]
    exact (hpred_sum x).congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (hπΨ_pos n).le (hmCond_pos n x).le)).symm
  have hm_pos : ∀ x : ℕ, 0 < priorPredictiveDensity Measure.count πΨ mCond x := fun x ↦ by
    rw [priorPredictiveDensity_apply, integral_countable (hpred_int x)]
    have hsum_count :
        Summable (fun n ↦ (Measure.count : Measure ℕ).real {n} • (πΨ n * mCond n x)) := by
      simpa [measureReal_def, Measure.count_singleton] using hpred_sum x
    refine lt_of_lt_of_le ?_ (Summable.le_tsum hsum_count x fun n _ ↦ ?_)
    · simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul]
      exact mul_pos (hπΨ_pos x) (hmCond_pos x x)
    · simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul]
      exact mul_nonneg (hπΨ_pos n).le (hmCond_pos n x).le
  have huniq : ∀ x : ℕ, IsUniqueRelativeBeliefEstimate πΨ
      (fun n ↦ posteriorDensity Measure.count πΨ mCond n x) x := fun x ↦ by
    have hrb : ∀ n : ℕ, relativeBeliefRatio πΨ
        (fun k ↦ posteriorDensity Measure.count πΨ mCond k x) n =
        mCond n x / priorPredictiveDensity Measure.count πΨ mCond x := fun n ↦ by
      rw [relativeBeliefRatio_apply, posteriorDensity_apply]
      field_simp [(hπΨ_pos n).ne', (hm_pos x).ne']
    rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
    refine ⟨fun n ↦ ?_, fun n hn ↦ ?_⟩
    · rw [hrb n, hrb x]
      refine div_le_div_of_nonneg_right ?_ (hm_pos x).le
      dsimp [mCond]; split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd rfl h₂
      · linarith
      · exact le_rfl
    · rw [hrb n, hrb x]
      refine div_lt_div_of_pos_right ?_ (hm_pos x)
      dsimp [mCond]; simp [hn.symm]
  refine ⟨πΨ, mCond, hπΨ_pos, hπΨ_tsum, hmCond_pos, hmCond_tsum, hm_pos, huniq, fun η hη ↦ ?_⟩
  have hmin_pos : 0 < min η (3 / 4 : ℝ) := lt_min hη (by norm_num)
  have hmax_pos : 0 < max η (3 / 4 : ℝ) := lt_of_lt_of_le hη (le_max_left _ _)
  have hthres : 0 < (1 / 4 : ℝ) * min η (3 / 4) / max η (3 / 4) := by positivity
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually (Iio_mem_nhds hthres)).exists_forall_of_atTop
  let x : ℕ := max N 1
  have hx_ne : (0 : ℕ) ≠ x := by have : 1 ≤ x := le_max_right N 1; omega
  have hpow_lt := hN x (le_max_left N 1)
  have hpiPost_nn : ∀ n, 0 ≤ posteriorDensity Measure.count πΨ mCond n x :=
    fun n ↦ posteriorDensity_nonneg (fun k ↦ (hπΨ_pos k).le) (fun k ↦ (hmCond_pos k x).le)
  have hpiPost_sum : Summable (fun n ↦ posteriorDensity Measure.count πΨ mCond n x) := by
    simpa [posteriorDensity_apply, div_eq_inv_mul] using (hpred_sum x).mul_left
      (priorPredictiveDensity Measure.count πΨ mCond x)⁻¹
  refine ⟨x, 0, ?_⟩
  rw [posteriorRisk_rbTruncLoss_eq hη hpiPost_nn hpiPost_sum 0,
    posteriorRisk_rbTruncLoss_eq hη hpiPost_nn hpiPost_sum x]
  refine sub_lt_sub_left ?_ _
  rw [rbTruncScore_apply, rbTruncScore_apply, posteriorDensity_apply, posteriorDensity_apply]
  have hnum_x : πΨ x * mCond x x ≤ 3 * (1 / 4 : ℝ) ^ (x + 1) := by
    refine mul_le_of_le_one_right (hπΨ_pos x).le ?_
    dsimp [mCond]; simp only [↓reduceIte]
    have : (1 / 2 : ℝ) ^ (x + 2) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ x + 2)).trans (by norm_num)
    linarith
  have h_lhs :
      πΨ x * mCond x x / priorPredictiveDensity Measure.count πΨ mCond x / max η (πΨ x) ≤
      3 * (1 / 4 : ℝ) ^ (x + 1) / priorPredictiveDensity Measure.count πΨ mCond x /
        min η (3 / 4) :=
    div_le_div₀ (div_nonneg (mul_nonneg (by positivity) (by positivity)) (hm_pos x).le)
      (div_le_div_of_nonneg_right hnum_x (hm_pos x).le) hmin_pos
      (le_trans (min_le_left _ _) (le_max_left _ _))
  have h_mid :
      3 * (1 / 4 : ℝ) ^ (x + 1) / priorPredictiveDensity Measure.count πΨ mCond x / min η (3 / 4) <
      (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (x + 2) / priorPredictiveDensity Measure.count πΨ mCond x /
        max η (3 / 4) := by
    rw [div_div, div_div, div_lt_div_iff₀ (mul_pos (hm_pos x) hmin_pos)
      (mul_pos (hm_pos x) hmax_pos)]
    have hpow : (1 / 4 : ℝ) ^ (x + 1) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ x) ^ 2 := by
      rw [pow_succ', show (1 / 4 : ℝ) ^ x = ((1 / 2 : ℝ) ^ x) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    have hstep : 3 * (1 / 4 : ℝ) ^ (x + 1) * max η (3 / 4) <
        (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (x + 2) * min η (3 / 4) := by
      rw [show 3 * (1 / 4 : ℝ) ^ (x + 1) * max η (3 / 4) =
          (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ x * ((1 / 2 : ℝ) ^ x * max η (3 / 4)) by rw [hpow]; ring,
        show (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (x + 2) * min η (3 / 4) =
          (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ x * ((1 / 4 : ℝ) * min η (3 / 4)) by ring]
      exact mul_lt_mul_of_pos_left ((lt_div_iff₀ hmax_pos).mp hpow_lt) (by positivity)
    nlinarith [hm_pos x]
  have hnum_0 : πΨ 0 * mCond 0 x = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (x + 2) := by
    dsimp [πΨ, mCond]; simp [hx_ne.symm]; ring
  have hden_0 : max η (πΨ 0) = max η (3 / 4 : ℝ) := by dsimp [πΨ]; norm_num
  exact lt_of_le_of_lt h_lhs (by simpa [hnum_0, hden_0] using h_mid)

end CountableParameterSpace

/-! ### Bayesian Unbiasedness under Weighted 0–1 Loss -/

section BayesianUnbiasedness

variable {Θ E 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- Bayesian unbiasedness of $\delta : \mathcal{X} \to E$ with respect to loss $L : \Theta \to E
\to \mathbb{R}$, prior `prior0`, and sampling kernel $F$:
$\int_\Theta \int_\Theta \int_\mathcal{X} L(\theta', \delta(x))\,F(dx \mid \theta)\,
\Pi(d\theta)\,\Pi(d\theta') \ge \int_\Theta \int_\mathcal{X} L(\theta, \delta(x))\,
F(dx \mid \theta)\,\Pi(d\theta)$. -/
def IsBayesianUnbiased (prior0 : Measure Θ) (F : Kernel Θ 𝓧) (L : Θ → E → ℝ) (δ : 𝓧 → E) :
    Prop :=
  ∫ θ', ∫ θ, ∫ x, L θ' (δ x) ∂(F θ) ∂prior0 ∂prior0 ≥
    ∫ θ, ∫ x, L θ (δ x) ∂(F θ) ∂prior0

/-- Definitional unfolding of `IsBayesianUnbiased`. -/
lemma isBayesianUnbiased_def (prior0 : Measure Θ) (F : Kernel Θ 𝓧) (L : Θ → E → ℝ)
    (δ : 𝓧 → E) :
    IsBayesianUnbiased prior0 F L δ =
      (∫ θ, ∫ x, L θ (δ x) ∂(F θ) ∂prior0 ≤
        ∫ θ', ∫ θ, ∫ x, L θ' (δ x) ∂(F θ) ∂prior0 ∂prior0) := by rfl

/-- Helper identity: for a nonnegative density `ρ` integrable with respect to `μ` and a
measurable set `s`, `(densityMeasure μ ρ).real s = ∫ x in s, ρ x ∂μ`. -/
private lemma measureReal_densityMeasure_eq_setIntegral {μ : Measure 𝓧} {ρ : 𝓧 → ℝ}
    (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ μ)
    {s : Set 𝓧} (hs : MeasurableSet s) :
    (densityMeasure μ ρ).real s = ∫ x in s, ρ x ∂μ := by
  rw [measureReal_def, densityMeasure_apply μ ρ hs]
  have h1 : Integrable (s.indicator ρ) μ := hρ_int.indicator hs
  have h_ae : 0 ≤ᵐ[μ] (s.indicator ρ) :=
    Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hρ_nn x) x
  have heq : (∫⁻ x in s, ENNReal.ofReal (ρ x) ∂μ).toReal =
      (∫⁻ x, ENNReal.ofReal (s.indicator ρ x) ∂μ).toReal := by
    congr 1
    rw [← lintegral_indicator hs]
    congr 1; ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [heq, ← integral_eq_lintegral_of_nonneg_ae h_ae h1.aestronglyMeasurable, integral_indicator hs]

private lemma integrable_priorPredictiveDensity_count [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ : Measure 𝓧}
    {πΨ : E → ℝ} (hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ) (hπΨ_sum : Summable πΨ)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1) :
    Integrable (priorPredictiveDensity Measure.count πΨ mCond) μ := by
  have hf_meas : ∀ ψ : E, Measurable (fun x ↦ ENNReal.ofReal (πΨ ψ * mCond ψ x)) := fun ψ ↦
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (hmCond_meas.comp measurable_prodMk_left))
  let g : 𝓧 → ℝ≥0∞ := fun x ↦ ∑' ψ : E, ENNReal.ofReal (πΨ ψ * mCond ψ x)
  have hg_meas : Measurable g := by
    simp_rw [g, tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun ψ _ ↦ hf_meas ψ
  have hg_lint := lintegral_tsum_ofReal_mul_mCond hπΨ_nn hπΨ_sum hmCond_meas hmCond_nn hmCond_int
  have hg_real_int : Integrable (fun x ↦ (g x).toReal) μ := by
    refine ⟨(ENNReal.measurable_toReal.comp hg_meas).aestronglyMeasurable, ?_⟩
    have hle : (∫⁻ x, ‖(g x).toReal‖ₑ ∂μ) ≤ ∫⁻ x, g x ∂μ := lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
    exact (hle.trans_eq hg_lint).trans_lt ENNReal.ofReal_lt_top
  refine hg_real_int.congr ?_
  filter_upwards [ae_integrable_mul_sampling_count hπΨ_nn hπΨ_sum hmCond_meas hmCond_nn hmCond_int]
    with x hx
  have hx_nn : 0 ≤ᵐ[Measure.count] fun ψ : E ↦ πΨ ψ * mCond ψ x :=
    Eventually.of_forall fun ψ ↦ mul_nonneg (hπΨ_nn ψ) (hmCond_nn ψ x)
  rw [priorPredictiveDensity_apply, ← ENNReal.toReal_ofReal (integral_nonneg_of_ae hx_nn),
    ofReal_integral_eq_lintegral_ofReal hx hx_nn, lintegral_countable']
  simp [g]

/-- For weighted $0$–$1$ loss `weightedZeroOneLoss id h` on a countable discrete space $E$ with
probability prior $\pi_\Psi$ (`∑' ψ, πΨ ψ = 1`), Markov sampling kernel, and nonnegative
$\pi_\Psi$-integrable weight $h$, a measurable estimator $\delta : \mathcal{X} \to E$ is Bayesian
unbiased if and only if
$\int_\mathcal{X} h(\delta(x))\,[\pi_\Psi(\delta(x) \mid x) - \pi_\Psi(\delta(x))]\,m(x)\,
\mu(dx) \ge 0$. -/
theorem isBayesianUnbiased_iff_integral_sub_nonneg [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ : Measure 𝓧} [SFinite μ]
    {πΨ : E → ℝ} (hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ) (hπΨ_sum : ∑' ψ : E, πΨ ψ = 1)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1)
    {h : E → ℝ} (hh_nn : ∀ ψ, 0 ≤ h ψ) (hh_int : Integrable (fun ψ ↦ πΨ ψ * h ψ) Measure.count)
    {δ : 𝓧 → E} (hδ : Measurable δ) :
    IsBayesianUnbiased (densityMeasure Measure.count πΨ) (samplingKernel μ mCond hmCond_meas)
      (weightedZeroOneLoss id h) δ ↔
      0 ≤ ∫ x, h (δ x) * (posteriorDensity Measure.count πΨ mCond (δ x) x - πΨ (δ x)) *
        priorPredictiveDensity Measure.count πΨ mCond x ∂μ := by
  classical
  have hpi_meas : AEMeasurable πΨ Measure.count := Measurable.of_discrete.aemeasurable
  have hpi_sum : Summable πΨ := summable_of_tsum_eq_one hπΨ_sum
  have hpred_int : ∀ᵐ x ∂μ, Integrable (fun ψ ↦ πΨ ψ * mCond ψ x) Measure.count :=
    ae_integrable_mul_sampling_count hπΨ_nn hpi_sum hmCond_meas hmCond_nn hmCond_int
  have _ : IsProbabilityMeasure (densityMeasure Measure.count πΨ) :=
    isProbabilityMeasure_densityMeasure_count hπΨ_nn hπΨ_sum
  have hm_int : ∀ ψ : E, Integrable (mCond ψ) μ := fun ψ ↦ by
    by_contra hnot
    have hi := hmCond_int ψ; rw [integral_undef hnot] at hi; exact zero_ne_one hi
  have hm_meas : ∀ θ : E, Measurable (mCond θ) := fun θ ↦
    hmCond_meas.comp (measurable_const.prodMk measurable_id)
  have h_eval : ∀ θ' θ : E, ∫ x, weightedZeroOneLoss id h θ' (δ x)
      ∂(samplingKernel μ mCond hmCond_meas θ) =
      h θ' - h θ' * (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = θ'} := fun θ' θ ↦ by
    rw [samplingKernel_apply, integral_densityMeasure_real (hm_meas θ).aemeasurable
      (Eventually.of_forall (hmCond_nn θ))]
    have hsplit : ∀ x, mCond θ x * weightedZeroOneLoss id h θ' (δ x) =
        mCond θ x * h θ' - ({x | δ x = θ'} : Set 𝓧).indicator (fun x ↦ mCond θ x * h θ') x :=
      fun x ↦ by
        by_cases hx : δ x = θ' <;> simp [hx, weightedZeroOneLoss_apply, Ne.symm]
    simp_rw [hsplit]
    have hm1 : Integrable (fun x ↦ mCond θ x * h θ') μ := (hm_int θ).mul_const (h θ')
    have hm_set : MeasurableSet ({x : 𝓧 | δ x = θ'} : Set 𝓧) :=
      (show ({x : 𝓧 | δ x = θ'} : Set 𝓧) = δ ⁻¹' {θ'} from rfl) ▸ hδ (measurableSet_singleton θ')
    rw [integral_sub hm1 (hm1.indicator hm_set), integral_mul_const, hmCond_int θ, one_mul,
      integral_indicator hm_set, integral_mul_const,
      ← measureReal_densityMeasure_eq_setIntegral (hmCond_nn θ) (hm_int θ) hm_set,
      ← samplingKernel_apply μ mCond hmCond_meas θ]
    ring
  have h_prob_le_one : ∀ θ : E, ∀ s : Set 𝓧,
      (samplingKernel μ mCond hmCond_meas θ).real s ≤ 1 := fun θ s ↦ by
    have _ : IsMarkovKernel (samplingKernel μ mCond hmCond_meas) :=
      isMarkovKernel_samplingKernel μ hmCond_meas hmCond_nn hmCond_int
    have h1 : (samplingKernel μ mCond hmCond_meas θ) s ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  have hh_sum : Summable (fun ψ : E ↦ πΨ ψ * h ψ) := by
    rw [integrable_count_iff] at hh_int
    exact hh_int.congr fun ψ ↦ Real.norm_of_nonneg (mul_nonneg (hπΨ_nn ψ) (hh_nn ψ))
  have h_lhs_int : Integrable (fun ψ ↦ πΨ ψ * (h ψ * (samplingKernel μ mCond hmCond_meas ψ).real
      {x | δ x = ψ})) Measure.count := by
    refine hh_int.mono Measurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun ψ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hπΨ_nn ψ) (mul_nonneg (hh_nn ψ) measureReal_nonneg)),
      Real.norm_of_nonneg (mul_nonneg (hπΨ_nn ψ) (hh_nn ψ))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hh_nn ψ) (h_prob_le_one ψ _)) (hπΨ_nn ψ)
  have h_rhs_int : Integrable (fun ψ' ↦ πΨ ψ' * (h ψ' *
      ∫ θ, (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = ψ'}
        ∂densityMeasure Measure.count πΨ)) Measure.count := by
    refine hh_int.mono Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun ψ' ↦ ?_)
    have h_int_nn : 0 ≤ ∫ θ, (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = ψ'}
        ∂densityMeasure Measure.count πΨ := integral_nonneg fun _ ↦ measureReal_nonneg
    have h_int_le : (∫ θ, (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = ψ'}
        ∂densityMeasure Measure.count πΨ) ≤ 1 := by
      have hint_f : Integrable (fun θ ↦ (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = ψ'})
          (densityMeasure Measure.count πΨ) :=
        (integrable_const (1 : ℝ)).mono Measurable.of_discrete.aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg, norm_one]; exact h_prob_le_one θ _)
      calc
        ∫ θ, (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = ψ'}
            ∂densityMeasure Measure.count πΨ
          ≤ ∫ _ : E, (1 : ℝ) ∂densityMeasure Measure.count πΨ :=
            integral_mono hint_f (integrable_const 1) fun θ ↦ h_prob_le_one θ _
        _ = 1 := by simp
    rw [Real.norm_of_nonneg (mul_nonneg (hπΨ_nn ψ') (mul_nonneg (hh_nn ψ') h_int_nn)),
      Real.norm_of_nonneg (mul_nonneg (hπΨ_nn ψ') (hh_nn ψ'))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hh_nn ψ') h_int_le) (hπΨ_nn ψ')
  have h_zero_term : ∀ {x : 𝓧}, Integrable (fun ψ ↦ πΨ ψ * mCond ψ x) Measure.count →
      priorPredictiveDensity Measure.count πΨ mCond x = 0 →
      ∀ θ : E, πΨ θ * mCond θ x = 0 := fun {x} hx_int hm0 θ ↦ by
    have hm_tsum : ∑' ψ : E, πΨ ψ * mCond ψ x = 0 := by
      rw [priorPredictiveDensity_apply, integral_countable hx_int] at hm0
      simpa [measureReal_def] using hm0
    have hsum_nn : Summable (fun ψ : E ↦ πΨ ψ * mCond ψ x) := by
      rw [integrable_count_iff] at hx_int
      exact hx_int.congr fun ψ ↦ Real.norm_of_nonneg (mul_nonneg (hπΨ_nn ψ) (hmCond_nn ψ x))
    exact le_antisymm (hm_tsum ▸ hsum_nn.le_tsum θ fun ψ _ ↦
      mul_nonneg (hπΨ_nn ψ) (hmCond_nn ψ x)) (mul_nonneg (hπΨ_nn θ) (hmCond_nn θ x))
  have h_post_int : Integrable (fun x ↦ h (δ x) *
      posteriorDensity Measure.count πΨ mCond (δ x) x *
      priorPredictiveDensity Measure.count πΨ mCond x) μ := by
    let k : 𝓧 → ℝ := fun x ↦ πΨ (δ x) * h (δ x) * mCond (δ x) x
    have hk_meas : Measurable k :=
      ((Measurable.of_discrete.comp hδ).mul (Measurable.of_discrete.comp hδ)).mul
        (hmCond_meas.comp (hδ.prodMk measurable_id))
    have hk_int : Integrable k μ := by
      refine ⟨hk_meas.aestronglyMeasurable, ?_⟩
      change (∫⁻ x, ‖k x‖ₑ ∂μ) < ∞
      have hle : (∫⁻ x, ‖k x‖ₑ ∂μ) ≤
          ∫⁻ x, ∑' ψ : E, ENNReal.ofReal ((πΨ ψ * h ψ) * mCond ψ x) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (hπΨ_nn _) (hh_nn _)) (hmCond_nn _ _))]
        exact le_tsum (fun ψ : E ↦ ENNReal.ofReal ((πΨ ψ * h ψ) * mCond ψ x)) (δ x)
      rw [lintegral_tsum_ofReal_mul_mCond (fun ψ ↦ mul_nonneg (hπΨ_nn ψ) (hh_nn ψ)) hh_sum
        hmCond_meas hmCond_nn hmCond_int] at hle
      exact hle.trans_lt ENNReal.ofReal_lt_top
    refine hk_int.congr ?_
    filter_upwards [hpred_int] with x hx_int
    rw [posteriorDensity_apply]
    by_cases hm0 : priorPredictiveDensity Measure.count πΨ mCond x = 0
    · have hterm0 := h_zero_term hx_int hm0 (δ x)
      simp only [hm0, mul_zero]
      calc k x = h (δ x) * (πΨ (δ x) * mCond (δ x) x) := by dsimp [k]; ring
        _ = 0 := by rw [hterm0, mul_zero]
    · dsimp [k]; field_simp [hm0]
  have h_prior_int : Integrable (fun x ↦ h (δ x) * πΨ (δ x) *
      priorPredictiveDensity Measure.count πΨ mCond x) μ := by
    have hint_pred :=
      integrable_priorPredictiveDensity_count hπΨ_nn hpi_sum hmCond_meas hmCond_nn hmCond_int
    let C : ℝ := ∑' ψ : E, πΨ ψ * h ψ
    have hC_nn : 0 ≤ C := tsum_nonneg fun ψ ↦ mul_nonneg (hπΨ_nn ψ) (hh_nn ψ)
    have h_aesm : AEStronglyMeasurable (fun x ↦ h (δ x) * πΨ (δ x) *
        priorPredictiveDensity Measure.count πΨ mCond x) μ :=
      ((Measurable.of_discrete.comp hδ).mul
        (Measurable.of_discrete.comp hδ)).aestronglyMeasurable.mul hint_pred.aestronglyMeasurable
    refine (hint_pred.const_mul C).mono h_aesm (Eventually.of_forall fun x ↦ ?_)
    have hm_nn : 0 ≤ priorPredictiveDensity Measure.count πΨ mCond x :=
      priorPredictiveDensity_nonneg hπΨ_nn (hmCond_nn · x)
    have hle_C : h (δ x) * πΨ (δ x) ≤ C := by
      rw [mul_comm]; exact hh_sum.le_tsum (δ x) fun ψ _ ↦ mul_nonneg (hπΨ_nn ψ) (hh_nn ψ)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hh_nn _) (hπΨ_nn _)) hm_nn),
      Real.norm_of_nonneg (mul_nonneg hC_nn hm_nn)]
    exact mul_le_mul_of_nonneg_right hle_C hm_nn
  have h_prob_unif : ∀ ψ' : E,
      (∫ θ, (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = ψ'}
        ∂densityMeasure Measure.count πΨ) =
      ∫ x in {x | δ x = ψ'}, priorPredictiveDensity Measure.count πΨ mCond x ∂μ := fun ψ' ↦ by
    have hm_set : MeasurableSet ({x : 𝓧 | δ x = ψ'} : Set 𝓧) :=
      (show ({x : 𝓧 | δ x = ψ'} : Set 𝓧) = δ ⁻¹' {ψ'} from rfl) ▸ hδ (measurableSet_singleton ψ')
    have h_fint_lhs : Integrable (fun θ ↦ πΨ θ * (samplingKernel μ mCond hmCond_meas θ).real
        {x | δ x = ψ'}) Measure.count := by
      rw [integrable_count_iff]
      refine (hpi_sum.of_nonneg_of_le (fun θ ↦ mul_nonneg (hπΨ_nn θ) measureReal_nonneg)
        fun θ ↦ mul_le_of_le_one_right (hπΨ_nn θ) (h_prob_le_one θ _)).congr fun θ ↦
        (Real.norm_of_nonneg (mul_nonneg (hπΨ_nn θ) measureReal_nonneg)).symm
    rw [integral_densityMeasure_real hpi_meas (Eventually.of_forall hπΨ_nn),
      integral_countable h_fint_lhs]
    simp_rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
      ← measureReal_def, samplingKernel_apply,
      measureReal_densityMeasure_eq_setIntegral (hmCond_nn _) (hm_int _) hm_set]
    have h_dom : Summable (fun θ ↦ ∫ x in {x | δ x = ψ'}, ‖πΨ θ * mCond θ x‖ ∂μ) := by
      refine hpi_sum.of_nonneg_of_le (fun θ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun θ ↦ ?_
      have heq_norm : (fun x ↦ ‖πΨ θ * mCond θ x‖) = fun x ↦ πΨ θ * mCond θ x := by
        ext x; exact Real.norm_of_nonneg (mul_nonneg (hπΨ_nn θ) (hmCond_nn θ x))
      rw [heq_norm, integral_const_mul]
      calc πΨ θ * ∫ x in {x | δ x = ψ'}, mCond θ x ∂μ
          ≤ πΨ θ * ∫ x, mCond θ x ∂μ :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral (hm_int θ)
              (Eventually.of_forall (hmCond_nn θ))) (hπΨ_nn θ)
        _ = πΨ θ := by rw [hmCond_int θ, mul_one]
    have h_tsum_int : ∑' θ : E, πΨ θ * ∫ x in {x | δ x = ψ'}, mCond θ x ∂μ =
        ∫ x in {x | δ x = ψ'}, ∑' θ : E, πΨ θ * mCond θ x ∂μ := by
      simp_rw [← integral_const_mul (μ := μ.restrict {x | δ x = ψ'})]
      exact (hasSum_integral_of_summable_integral_norm
        (fun θ ↦ ((hm_int θ).const_mul (πΨ θ)).restrict) h_dom).tsum_eq
    rw [h_tsum_int]
    refine setIntegral_congr_ae hm_set ?_
    filter_upwards [hpred_int] with x hx _
    rw [priorPredictiveDensity_apply, integral_countable hx]; simp [measureReal_def]
  have h_part_meas : ∀ θ : E, MeasurableSet {x : 𝓧 | δ x = θ} := fun θ ↦
    (show ({x : 𝓧 | δ x = θ} : Set 𝓧) = δ ⁻¹' {θ} from rfl) ▸ hδ (measurableSet_singleton θ)
  have h_part_disj : Pairwise (Function.onFun Disjoint fun θ : E ↦ {x : 𝓧 | δ x = θ}) :=
    fun θ₁ θ₂ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦
      hne (Eq.trans (Eq.symm (by simpa using h₁)) (by simpa using h₂))
  have h_part_union : (⋃ θ : E, {x : 𝓧 | δ x = θ}) = Set.univ := by ext x; simp
  have h_lhs_eq :
      (∫ θ, ∫ x, weightedZeroOneLoss id h θ (δ x) ∂(samplingKernel μ mCond hmCond_meas θ)
        ∂densityMeasure Measure.count πΨ) =
      (∫ θ, h θ ∂densityMeasure Measure.count πΨ) -
        ∫ x, h (δ x) * posteriorDensity Measure.count πΨ mCond (δ x) x *
          priorPredictiveDensity Measure.count πΨ mCond x ∂μ := by
    rw [integral_densityMeasure_real hpi_meas (Eventually.of_forall hπΨ_nn)]
    have h_sub_ae : (fun θ : E ↦ πΨ θ * ∫ x, weightedZeroOneLoss id h θ (δ x)
          ∂(samplingKernel μ mCond hmCond_meas θ)) =
        fun θ : E ↦ πΨ θ * h θ -
          πΨ θ * (h θ * (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = θ}) := by
      ext θ; rw [h_eval θ θ]; ring
    rw [h_sub_ae, integral_sub hh_int h_lhs_int,
      ← integral_densityMeasure_real hpi_meas (Eventually.of_forall hπΨ_nn)]
    refine congrArg ((∫ θ, h θ ∂densityMeasure Measure.count πΨ) - ·) ?_
    rw [integral_countable h_lhs_int]
    simp_rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
      ← measureReal_def, samplingKernel_apply,
      measureReal_densityMeasure_eq_setIntegral (hmCond_nn _) (hm_int _) (h_part_meas _)]
    have h_eq_fn : ∀ θ : E,
        πΨ θ * (h θ * ∫ x in {x | δ x = θ}, mCond θ x ∂μ) =
        ∫ x in {x | δ x = θ}, h (δ x) * posteriorDensity Measure.count πΨ mCond (δ x) x *
          priorPredictiveDensity Measure.count πΨ mCond x ∂μ := fun θ ↦ by
      rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_ae (h_part_meas θ) ?_
      filter_upwards [hpred_int] with x hx_int hx
      change δ x = θ at hx
      rw [hx, posteriorDensity_apply]
      by_cases hm0 : priorPredictiveDensity Measure.count πΨ mCond x = 0
      · have hterm0 := h_zero_term hx_int hm0 θ
        simp only [hm0, mul_zero]
        calc πΨ θ * h θ * mCond θ x = h θ * (πΨ θ * mCond θ x) := by ring
          _ = 0 := by rw [hterm0, mul_zero]
      · field_simp [hm0]
    simp_rw [h_eq_fn]
    rw [← integral_iUnion h_part_meas h_part_disj h_post_int.integrableOn, h_part_union,
      setIntegral_univ]
  have h_rhs_eq :
      (∫ θ', ∫ θ, ∫ x, weightedZeroOneLoss id h θ' (δ x)
          ∂(samplingKernel μ mCond hmCond_meas θ)
        ∂densityMeasure Measure.count πΨ ∂densityMeasure Measure.count πΨ) =
      (∫ θ', h θ' ∂densityMeasure Measure.count πΨ) -
        ∫ x, h (δ x) * πΨ (δ x) *
          priorPredictiveDensity Measure.count πΨ mCond x ∂μ := by
    have h_inner : ∀ θ' : E,
        (∫ θ, ∫ x, weightedZeroOneLoss id h θ' (δ x) ∂(samplingKernel μ mCond hmCond_meas θ)
          ∂densityMeasure Measure.count πΨ) =
        h θ' - h θ' * ∫ θ, (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = θ'}
          ∂densityMeasure Measure.count πΨ := fun θ' ↦ by
      have h_int_p : Integrable (fun θ : E ↦ h θ' *
          (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = θ'})
          (densityMeasure Measure.count πΨ) := by
        refine (integrable_const (|h θ'|)).mono'
          Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (measureReal_nonneg : 0 ≤ (samplingKernel μ mCond hmCond_meas θ).real _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (h_prob_le_one θ _)
      simp_rw [funext fun θ ↦ h_eval θ' θ]
      rw [integral_sub (integrable_const _) h_int_p, integral_const,
        show (densityMeasure Measure.count πΨ).real Set.univ = 1 by simp,
        smul_eq_mul, one_mul, integral_const_mul]
    simp_rw [h_inner]
    rw [integral_densityMeasure_real hpi_meas (Eventually.of_forall hπΨ_nn)]
    have h_sub_fn : (fun θ' : E ↦ πΨ θ' * (h θ' - h θ' * ∫ θ,
          (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = θ'}
          ∂densityMeasure Measure.count πΨ)) =
        fun θ' : E ↦ πΨ θ' * h θ' - πΨ θ' * (h θ' * ∫ θ,
          (samplingKernel μ mCond hmCond_meas θ).real {x | δ x = θ'}
          ∂densityMeasure Measure.count πΨ) := by ext θ'; ring
    rw [h_sub_fn, integral_sub hh_int h_rhs_int,
      ← integral_densityMeasure_real hpi_meas (Eventually.of_forall hπΨ_nn)]
    refine congrArg ((∫ θ', h θ' ∂densityMeasure Measure.count πΨ) - ·) ?_
    rw [integral_countable h_rhs_int]
    simp_rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
      ← measureReal_def, h_prob_unif]
    have h_eq_fn' : ∀ θ' : E,
        πΨ θ' * (h θ' * ∫ x in {x | δ x = θ'},
          priorPredictiveDensity Measure.count πΨ mCond x ∂μ) =
        ∫ x in {x | δ x = θ'}, h (δ x) * πΨ (δ x) *
          priorPredictiveDensity Measure.count πΨ mCond x ∂μ := fun θ' ↦ by
      rw [← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun (h_part_meas θ') fun x hx ↦ ?_
      change δ x = θ' at hx; rw [hx]; ring
    simp_rw [h_eq_fn']
    rw [← integral_iUnion h_part_meas h_part_disj h_prior_int.integrableOn, h_part_union,
      setIntegral_univ]
  rw [isBayesianUnbiased_def, h_lhs_eq, h_rhs_eq]
  have heq : (∫ x, h (δ x) * (posteriorDensity Measure.count πΨ mCond (δ x) x - πΨ (δ x)) *
      priorPredictiveDensity Measure.count πΨ mCond x ∂μ) =
      (∫ x, h (δ x) * posteriorDensity Measure.count πΨ mCond (δ x) x *
        priorPredictiveDensity Measure.count πΨ mCond x ∂μ) -
      (∫ x, h (δ x) * πΨ (δ x) *
        priorPredictiveDensity Measure.count πΨ mCond x ∂μ) := by
    have hfun : (fun x ↦ h (δ x) * (posteriorDensity Measure.count πΨ mCond (δ x) x - πΨ (δ x)) *
          priorPredictiveDensity Measure.count πΨ mCond x) =
        fun x ↦ h (δ x) * posteriorDensity Measure.count πΨ mCond (δ x) x *
          priorPredictiveDensity Measure.count πΨ mCond x -
          h (δ x) * πΨ (δ x) * priorPredictiveDensity Measure.count πΨ mCond x := by
      ext x; ring
    rw [hfun, integral_sub h_post_int h_prior_int]
  rw [heq]
  constructor <;> intro hle <;> linarith

/-- On a countable discrete space $E$ with probability prior $\pi_\Psi > 0$, Markov sampling
kernel, and nonnegative $\pi_\Psi$-integrable weight $h \ge 0$, any relative belief estimator
$\psi_{RB}$ is Bayesian unbiased under `weightedZeroOneLoss id h`. -/
theorem isBayesianUnbiased_rbEstimator_of_countable [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {μ : Measure 𝓧} [SFinite μ]
    {πΨ : E → ℝ} (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπΨ_sum : ∑' ψ : E, πΨ ψ = 1)
    {mCond : E → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1)
    {h : E → ℝ} (hh_nn : ∀ ψ, 0 ≤ h ψ) (hh_int : Integrable (fun ψ ↦ πΨ ψ * h ψ) Measure.count)
    {ψRB : 𝓧 → E} (hψRB : Measurable ψRB)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count πΨ mCond x →
      IsRelativeBeliefEstimate πΨ
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) (ψRB x)) :
    IsBayesianUnbiased (densityMeasure Measure.count πΨ) (samplingKernel μ mCond hmCond_meas)
      (weightedZeroOneLoss id h) ψRB := by
  have hpi_sum : Summable πΨ := summable_of_tsum_eq_one hπΨ_sum
  have hpred_int : ∀ᵐ x ∂μ, Integrable (fun ψ ↦ πΨ ψ * mCond ψ x) Measure.count :=
    ae_integrable_mul_sampling_count (fun ψ ↦ (hπΨ_pos ψ).le) hpi_sum hmCond_meas hmCond_nn
      hmCond_int
  rw [isBayesianUnbiased_iff_integral_sub_nonneg (fun ψ ↦ (hπΨ_pos ψ).le) hπΨ_sum
    hmCond_meas hmCond_nn hmCond_int hh_nn hh_int hψRB]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hpred_int] with x hx_int
  have hm_nn : 0 ≤ priorPredictiveDensity Measure.count πΨ mCond x :=
    priorPredictiveDensity_nonneg (fun ψ ↦ (hπΨ_pos ψ).le) (hmCond_nn · x)
  by_cases hm0 : priorPredictiveDensity Measure.count πΨ mCond x = 0
  · rw [hm0]; simp
  · have hm_pos : 0 < priorPredictiveDensity Measure.count πΨ mCond x :=
      lt_of_le_of_ne hm_nn (Ne.symm hm0)
    have hnorm : ∑' ψ : E, posteriorDensity Measure.count πΨ mCond ψ x = 1 := by
      have hi := integral_posteriorDensity (ν := Measure.count) (π := πΨ) (f := mCond) hm_pos
      have hint_post : Integrable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x)
          Measure.count := by
        simp_rw [posteriorDensity_apply]
        exact hx_int.div_const _
      rw [integral_countable hint_post] at hi
      simpa [measureReal_def] using hi
    have hpost_sum : Summable (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) :=
      summable_of_tsum_eq_one hnorm
    have h_rb_ge_one : 1 ≤ relativeBeliefRatio πΨ
        (fun ψ ↦ posteriorDensity Measure.count πΨ mCond ψ x) (ψRB x) := by
      by_contra hlt
      push Not at hlt
      have h_all : ∀ ψ : E, posteriorDensity Measure.count πΨ mCond ψ x < πΨ ψ := fun ψ ↦ by
        have hle := (isRelativeBeliefEstimate_iff.mp (hRB x hm_pos)) ψ
        have hlt_ψ : relativeBeliefRatio πΨ
            (fun ζ ↦ posteriorDensity Measure.count πΨ mCond ζ x) ψ < 1 := lt_of_le_of_lt hle hlt
        rwa [relativeBeliefRatio_apply, div_lt_one (hπΨ_pos ψ)] at hlt_ψ
      have hsum_lt : ∑' ψ : E, posteriorDensity Measure.count πΨ mCond ψ x < ∑' ψ : E, πΨ ψ :=
        hpost_sum.tsum_lt_tsum (fun ψ ↦ (h_all ψ).le) (h_all (ψRB x)) hpi_sum
      linarith [hnorm, hπΨ_sum]
    rw [relativeBeliefRatio_apply, one_le_div (hπΨ_pos (ψRB x))] at h_rb_ge_one
    exact mul_nonneg (mul_nonneg (hh_nn _) (sub_nonneg.mpr h_rb_ge_one)) hm_nn

end BayesianUnbiasedness

end Papers.arxiv_2406_08732
