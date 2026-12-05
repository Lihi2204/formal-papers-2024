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

public import Papers.arxiv_2406_08732.DiscreteEstimation
public import Papers.arxiv_2406_08732.Discretization

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Relative Belief Estimation on Continuous Parameter Spaces

Formalization of Section 4 (excluding Example 2, in `RegressionExample.lean`) and Appendix lines
1153–1211 of `arXiv:2406.08732v1`: discretized truncated relative belief loss, existence of
discretized Bayes rules, limiting-Bayes convergence to $\psi_{RB}(x)$ (Theorem 6), convergence,
Bayesian unbiasedness, and admissibility of $\hat{\psi}_\lambda$ (Corollary 7), and the
cube-discretization limiting-Bayes analog for $\psi_{MAP}$, under standard Lean axioms.

## Main declarations

- **Discretized losses (`Eq. (8)`, lines 802–809, 1153–1156)**: `discretizedRBTruncLoss`,
  `discretizedRBLoss`, `discretizedRBTruncLossPrinted`, `integral_discretizedRBTruncLoss_eq`,
  `integral_discretizedRBTruncLossPrinted_eq`, `exists_bayesAction_discretizedRBTruncLoss`.
- **Printed Eq. (8) counterexamples**: `exists_smooth_pos_no_bayesRule_printed_eq8`,
  `exists_printed_eq8_not_converging_to_rb`.
- **Limiting-Bayes convergence to $\psi_{RB}$ (`Theorem 6`, lines 811–822, 1153–1205)**:
  `exists_lt_rb_outerBall_iff_sSup_lt`, `forall_exists_lt_rb_outerBall_iff_sSup_lt`,
  `tendsto_bayesRule_discretizedRBTruncLoss`, `exists_uniform_schedule_tendsto_bayesRule`,
  `tendsto_bayesRule_euclideanGridDiscretization`.
- **Discretized relative belief estimator (`Corollary 7`, lines 830–838, 1206–1211)**:
  `eventually_exists_discretizedRBEstimate`, `tendsto_discretizedRBEstimator`,
  `discretizedSamplingDensity`, `posteriorDensity_discretizedSamplingDensity_eq`,
  `isBayesianUnbiased_discretizedRBEstimator`, `isAdmissibleEstimator_discretizedRBEstimator_of_le`.
- **MAP cube-discretization limit and untruncated divergence (lines 840–864)**:
  `discretizedMAPLoss`, `posteriorRisk_discretizedMAPLoss_eq_one_sub`,
  `exists_bayesAction_discretizedMAPLoss`, `volume_real_realGridCell`,
  `volume_real_euclideanGridCell`, `tendsto_bayesRule_discretizedMAPLoss_of_sInf_gt`,
  `tendsto_bayesRule_discretizedMAPLoss`, `lintegral_discretizedRBLoss_realGrid_eq_top_of_eq`.

## Source correspondence

- Section 4, lines 802–828 and Appendix lines 1153–1205: Eq. (8) and Theorem 6.
- Section 4, lines 830–838 and Appendix lines 1206–1211: Corollary 7.
- Section 4, lines 840–864: equal-volume cell MAP limit and untruncated posterior risk divergence.

## Formalization Notes

1. **Missing set-complement superscript in Eq. (8) (`arXiv:2406.08732v1`, line 804)**:
   Eq. (8) prints $I_{\{\psi_\lambda(\psi)\}}(\psi_\lambda(\Psi(\theta)))$ rather than
   $I_{\{\psi_\lambda(\psi)\}^c}(\psi_\lambda(\Psi(\theta)))$, whereas line 802 states the loss is
   "defined as in Theorem 2" and lines 1153–1156 assert that Bayes rules maximize
   $\pi_{\Psi,\lambda}(\delta(x) \mid x) / \max(\eta, \pi_{\Psi,\lambda}(\delta(x)))$. Under
   `discretizedRBTruncLossPrinted`, posterior risk equals that score itself
   (`integral_discretizedRBTruncLossPrinted_eq`), so Bayes rules *minimize* it: for smooth positive
   Gaussian densities satisfying Theorem 6's hypotheses, no Bayes rule exists at any
   $\lambda, \eta > 0$ (`exists_smooth_pos_no_bayesRule_printed_eq8`), and for a continuous tent
   posterior, exact Bayes rules exist at every $\lambda, \eta > 0$ yet never converge to $\psi_{RB}$
   (`exists_printed_eq8_not_converging_to_rb`). Repairing the numerator to
   $I_{\{\psi_\lambda(\psi)\}^c}$ (`discretizedRBTruncLoss`) yields Theorem 6.
2. **Schedule dependence and countable admissibility in Theorem 6 and Corollary 7**:
   Lines 1157–1158 choose $0 < \eta(\lambda) < \Pi_\Psi(B_\lambda(\psi_{RB}(x)))$; Theorem 6 holds
   both pointwise (`tendsto_bayesRule_discretizedRBTruncLoss`) and with a data-independent schedule
   $\eta(\lambda) \to 0^+$ across all $x$ under `IsLocallyFiniteDiscretization`
   (`exists_uniform_schedule_tendsto_bayesRule`, `tendsto_bayesRule_euclideanGridDiscretization`).
   In Corollary 7 (lines 836–838), admissibility holds when $\Psi_\lambda$ is finite
   (`isAdmissibleEstimator_discretizedRBEstimator_of_finite`) and on countable $\Psi_\lambda$ under
   $0 < \eta \le \inf_x \pi_{\Psi,\lambda}(\hat{\psi}_\lambda(x))$
   (`isAdmissibleEstimator_discretizedRBEstimator_of_le`), while unconstrained countable-space
   admissibility is subject to `exists_countable_not_isAdmissibleEstimator_rbEstimator`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_08732

private lemma finite_ge_of_summable {α : Type*} {f : α → ℝ} (hf : Summable f) {c : ℝ} (hc : 0 < c) :
    {u : α | c ≤ f u}.Finite := by
  have hcof : {u : α | f u < c}ᶜ.Finite := hf.tendsto_cofinite_zero (Iio_mem_nhds hc)
  exact hcof.subset fun u hu hlt ↦ not_lt_of_ge (Set.mem_ofPred_eq.mp hu) (Set.mem_ofPred_eq.mp hlt)

/-! ### Discretized Losses, Posterior Risk Identities, and Existence of Bayes Rules -/

section DiscretizedLossesAndExistence

variable {Θ E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {νΨ : Measure E} {πΨ : E → ℝ}

/-- Discretized truncated relative belief loss $I_{\{u\}^c}(\psi_\lambda(\Psi(\theta))) /
\max(\eta, \pi_{\Psi,\lambda}(\psi_\lambda(\Psi(\theta))))$ on `D.DiscretizedSpace lam`. -/
noncomputable def discretizedRBTruncLoss (D : RegularDiscretization νΨ πΨ) (lam η : ℝ)
    (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) : ℝ :=
  rbTruncLoss η (fun θ' ↦ D.toDiscretized lam (Ψ θ')) (D.discretizedPrior lam) θ u

/-- Definitional unfolding of `discretizedRBTruncLoss`. -/
lemma discretizedRBTruncLoss_def (D : RegularDiscretization νΨ πΨ) (lam η : ℝ) (Ψ : Θ → E) :
    discretizedRBTruncLoss D lam η Ψ = fun θ u ↦
      rbTruncLoss η (fun θ' ↦ D.toDiscretized lam (Ψ θ')) (D.discretizedPrior lam) θ u := by rfl

/-- Evaluation of `discretizedRBTruncLoss` at $(\theta, u)$. -/
@[simp, grind =]
lemma discretizedRBTruncLoss_apply (D : RegularDiscretization νΨ πΨ) (lam η : ℝ)
    [DecidableEq (D.DiscretizedSpace lam)] (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) :
    discretizedRBTruncLoss D lam η Ψ θ u = if D.toDiscretized lam (Ψ θ) = u then 0
      else (max η (D.discretizedPrior lam (D.toDiscretized lam (Ψ θ))))⁻¹ := by
  change rbTruncLoss η (fun θ' ↦ D.toDiscretized lam (Ψ θ')) (D.discretizedPrior lam) θ u = _
  rw [rbTruncLoss_apply]

/-- Nonnegativity and uniform $\eta^{-1}$ upper bound of `discretizedRBTruncLoss` for $\eta > 0$. -/
lemma discretizedRBTruncLoss_nonneg_and_le (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    {η : ℝ} (hη : 0 < η) (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) :
    0 ≤ discretizedRBTruncLoss D lam η Ψ θ u ∧ discretizedRBTruncLoss D lam η Ψ θ u ≤ η⁻¹ :=
  rbTruncLoss_nonneg_and_le hη _ _ θ u

/-- Discretized untruncated relative belief loss $I_{\{u\}^c}(\psi_\lambda(\Psi(\theta))) /
\pi_{\Psi,\lambda}(\psi_\lambda(\Psi(\theta)))$ on `D.DiscretizedSpace lam`. -/
noncomputable def discretizedRBLoss (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) : ℝ :=
  rbLoss (fun θ' ↦ D.toDiscretized lam (Ψ θ')) (D.discretizedPrior lam) θ u

/-- Definitional unfolding of `discretizedRBLoss`. -/
lemma discretizedRBLoss_def (D : RegularDiscretization νΨ πΨ) (lam : ℝ) (Ψ : Θ → E) :
    discretizedRBLoss D lam Ψ = fun θ u ↦
      rbLoss (fun θ' ↦ D.toDiscretized lam (Ψ θ')) (D.discretizedPrior lam) θ u := by rfl

/-- Evaluation of `discretizedRBLoss` at $(\theta, u)$. -/
@[simp, grind =]
lemma discretizedRBLoss_apply (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    [DecidableEq (D.DiscretizedSpace lam)] (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) :
    discretizedRBLoss D lam Ψ θ u = if D.toDiscretized lam (Ψ θ) = u then 0
      else (D.discretizedPrior lam (D.toDiscretized lam (Ψ θ)))⁻¹ := by
  change rbLoss (fun θ' ↦ D.toDiscretized lam (Ψ θ')) (D.discretizedPrior lam) θ u = _
  rw [rbLoss_apply]

/-- Nonnegativity of `discretizedRBLoss`. -/
lemma discretizedRBLoss_nonneg (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) : 0 ≤ discretizedRBLoss D lam Ψ θ u := by
  change 0 ≤ rbLoss (fun θ' ↦ D.toDiscretized lam (Ψ θ')) (D.discretizedPrior lam) θ u
  exact rbLoss_nonneg (fun v ↦ by rw [D.discretizedPrior_apply]; exact measureReal_nonneg) θ u

/-- Literal uncomplemented loss formula $I_{\{u\}}(\psi_\lambda(\Psi(\theta))) /
\max(\eta, \pi_{\Psi,\lambda}(\psi_\lambda(\Psi(\theta))))$ omitting the complement on $\{u\}$. -/
noncomputable def discretizedRBTruncLossPrinted (D : RegularDiscretization νΨ πΨ) (lam η : ℝ)
    (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) : ℝ :=
  by classical exact if D.toDiscretized lam (Ψ θ) = u then
    (max η (D.discretizedPrior lam (D.toDiscretized lam (Ψ θ))))⁻¹ else 0

/-- Definitional unfolding of `discretizedRBTruncLossPrinted`. -/
lemma discretizedRBTruncLossPrinted_def (D : RegularDiscretization νΨ πΨ) (lam η : ℝ)
    (Ψ : Θ → E) : discretizedRBTruncLossPrinted D lam η Ψ = fun θ u ↦ by
      classical exact if D.toDiscretized lam (Ψ θ) = u then
        (max η (D.discretizedPrior lam (D.toDiscretized lam (Ψ θ))))⁻¹ else 0 := by rfl

/-- Evaluation of `discretizedRBTruncLossPrinted` at $(\theta, u)$. -/
@[simp, grind =]
lemma discretizedRBTruncLossPrinted_apply (D : RegularDiscretization νΨ πΨ) (lam η : ℝ)
    [DecidableEq (D.DiscretizedSpace lam)] (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) :
    discretizedRBTruncLossPrinted D lam η Ψ θ u = if D.toDiscretized lam (Ψ θ) = u then
      (max η (D.discretizedPrior lam (D.toDiscretized lam (Ψ θ))))⁻¹ else 0 := by
  classical simp [discretizedRBTruncLossPrinted]

/-- Partition of unity between `discretizedRBTruncLoss` and `discretizedRBTruncLossPrinted`. -/
lemma discretizedRBTruncLoss_add_printed (D : RegularDiscretization νΨ πΨ) (lam η : ℝ)
    (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) :
    discretizedRBTruncLoss D lam η Ψ θ u + discretizedRBTruncLossPrinted D lam η Ψ θ u =
      (max η (D.discretizedPrior lam (D.toDiscretized lam (Ψ θ))))⁻¹ := by
  classical
  by_cases h : D.toDiscretized lam (Ψ θ) = u <;>
    simp [discretizedRBTruncLoss_apply, discretizedRBTruncLossPrinted_apply, h]

/-- Nonnegativity and $\eta^{-1}$ upper bound of `discretizedRBTruncLossPrinted` for $\eta > 0$. -/
lemma discretizedRBTruncLossPrinted_nonneg_and_le (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    {η : ℝ} (hη : 0 < η) (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) :
    0 ≤ discretizedRBTruncLossPrinted D lam η Ψ θ u ∧
      discretizedRBTruncLossPrinted D lam η Ψ θ u ≤ η⁻¹ := by
  classical
  by_cases h : D.toDiscretized lam (Ψ θ) = u
  · simp only [discretizedRBTruncLossPrinted_apply, h, ↓reduceIte]
    have hmax : 0 < max η (D.discretizedPrior lam u) := lt_of_lt_of_le hη (le_max_left _ _)
    exact ⟨inv_nonneg.mpr hmax.le, (inv_le_inv₀ hmax hη).mpr (le_max_left _ _)⟩
  · simp [discretizedRBTruncLossPrinted_apply, h, inv_nonneg.mpr hη.le]

/-- Measurability of `θ ↦ discretizedRBTruncLoss D lam η Ψ θ u` for $\lambda > 0$. -/
lemma measurable_discretizedRBTruncLoss (D : RegularDiscretization νΨ πΨ) {lam : ℝ}
    (hlam : 0 < lam) (η : ℝ) [MeasurableSpace Θ] {Ψ : Θ → E} (hΨ : Measurable Ψ)
    (u : D.DiscretizedSpace lam) : Measurable (fun θ ↦ discretizedRBTruncLoss D lam η Ψ θ u) := by
  have heq : (fun θ ↦ discretizedRBTruncLoss D lam η Ψ θ u) =
      (fun v ↦ rbTruncLoss η id (D.discretizedPrior lam) v u) ∘ D.toDiscretized lam ∘ Ψ := by
    ext θ; classical simp [discretizedRBTruncLoss_apply, rbTruncLoss_apply]
  rw [heq]; exact Measurable.of_discrete.comp ((D.measurable_toDiscretized hlam).comp hΨ)

/-- Marginal pushforward invariance of expected `discretizedRBTruncLoss` for $\lambda > 0$. -/
lemma integral_discretizedRBTruncLoss_of_map_eq (D : RegularDiscretization νΨ πΨ) {lam : ℝ}
    (hlam : 0 < lam) (η : ℝ) [MeasurableSpace Θ] {μPostΘ : Measure Θ} {Ψ : Θ → E}
    (hΨ : Measurable Ψ) {πPost : E → ℝ} (hmap : μPostΘ.map Ψ = densityMeasure νΨ πPost)
    (u : D.DiscretizedSpace lam) :
    ∫ θ, discretizedRBTruncLoss D lam η Ψ θ u ∂μPostΘ =
      ∫ ψ, discretizedRBTruncLoss D lam η id ψ u ∂densityMeasure νΨ πPost := by
  rw [← hmap, integral_map hΨ.aemeasurable
    (measurable_discretizedRBTruncLoss D hlam η measurable_id u).aestronglyMeasurable]
  exact integral_congr_ae
    (Eventually.of_forall fun θ ↦ by classical simp [discretizedRBTruncLoss_apply])

/-- Expected `discretizedRBTruncLoss D lam η id` equals discrete posterior risk. -/
theorem integral_discretizedRBTruncLoss_eq_posteriorRisk (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) (η : ℝ) {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (u : D.DiscretizedSpace lam) :
    ∫ ψ, discretizedRBTruncLoss D lam η id ψ u ∂densityMeasure νΨ πPost =
      posteriorRisk (densityMeasure Measure.count (D.discretizedPosterior πPost lam))
        (rbTruncLoss η id (D.discretizedPrior lam)) u := by
  have heq : (fun ψ ↦ discretizedRBTruncLoss D lam η id ψ u) =
      fun ψ ↦ rbTruncLoss η id (D.discretizedPrior lam) (D.toDiscretized lam ψ) u := by
    ext ψ; classical simp [discretizedRBTruncLoss_apply, rbTruncLoss_apply]
  rw [heq, posteriorRisk_apply, D.integral_comp_toDiscretized_densityMeasure (g := πPost) hlam
      (fun v ↦ rbTruncLoss η id (D.discretizedPrior lam) v u), ← D.discretizedPosterior_def]

/-- Posterior expected loss decomposition for `discretizedRBTruncLoss` for $\lambda, \eta > 0$. -/
theorem integral_discretizedRBTruncLoss_eq (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (u : D.DiscretizedSpace lam) :
    ∫ ψ, discretizedRBTruncLoss D lam η id ψ u ∂densityMeasure νΨ πPost =
      (∑' v : D.DiscretizedSpace lam,
        rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) v) -
      rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) u := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  rw [integral_discretizedRBTruncLoss_eq_posteriorRisk D hlam η u]
  exact posteriorRisk_rbTruncLoss_eq hη (D.discretizedPosterior_nonneg πPost lam)
    (D.summable_discretizedPosterior_of_isFiniteMeasure hlam) u

/-- Minimizing posterior expected loss under `discretizedRBTruncLoss` is equivalent to maximizing
the discretized truncated relative belief score. -/
theorem integral_discretizedRBTruncLoss_le_iff (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (u₁ u₂ : D.DiscretizedSpace lam) :
    (∫ ψ, discretizedRBTruncLoss D lam η id ψ u₁ ∂densityMeasure νΨ πPost ≤
      ∫ ψ, discretizedRBTruncLoss D lam η id ψ u₂ ∂densityMeasure νΨ πPost) ↔
      rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) u₂ ≤
        rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) u₁ := by
  rw [integral_discretizedRBTruncLoss_eq D hlam hη u₁,
    integral_discretizedRBTruncLoss_eq D hlam hη u₂]
  constructor <;> intro h <;> linarith

/-- Under the uncomplemented loss `discretizedRBTruncLossPrinted`, the posterior expected loss of
$u \in \Psi_\lambda$ equals the truncated relative belief score itself. -/
theorem integral_discretizedRBTruncLossPrinted_eq (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) (η : ℝ) {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (u : D.DiscretizedSpace lam) :
    ∫ ψ, discretizedRBTruncLossPrinted D lam η id ψ u ∂densityMeasure νΨ πPost =
      rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) u := by
  classical
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  let f : D.DiscretizedSpace lam → ℝ :=
    fun v ↦ if v = u then (max η (D.discretizedPrior lam v))⁻¹ else 0
  have heq : (fun ψ ↦ discretizedRBTruncLossPrinted D lam η id ψ u) =
      fun ψ ↦ f (D.toDiscretized lam ψ) := by ext ψ; simp [discretizedRBTruncLossPrinted_apply, f]
  rw [heq, D.integral_comp_toDiscretized_densityMeasure (g := πPost) hlam f,
    ← D.discretizedPosterior_def, integral_densityMeasure_real Measurable.of_discrete.aemeasurable
      (Eventually.of_forall (D.discretizedPosterior_nonneg πPost lam))]
  have hint : Integrable (fun v ↦ D.discretizedPosterior πPost lam v * f v) Measure.count := by
    rw [integrable_count_iff]; refine summable_of_ne_finset_zero (s := {u}) fun v hv ↦ ?_
    have hne : v ≠ u := by simpa using hv
    simp [f, hne]
  rw [integral_countable hint]
  have hterm : (fun v : D.DiscretizedSpace lam ↦
      (Measure.count : Measure (D.DiscretizedSpace lam)).real {v} •
        (D.discretizedPosterior πPost lam v * f v)) = fun v ↦ if v = u then
          rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) u else 0 := by
    ext v; rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul]
    by_cases hv : v = u <;> simp [f, hv, rbTruncScore_apply, div_eq_mul_inv]
  rw [hterm, tsum_ite_eq]

/-- Existence of a global maximizer of the discretized truncated relative belief score on
`D.DiscretizedSpace lam` for every $\lambda, \eta > 0$ under a probability posterior. -/
theorem exists_max_discretized_rbTruncScore (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) {πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] :
    ∃ u₀ : D.DiscretizedSpace lam, ∀ u : D.DiscretizedSpace lam,
      rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) u ≤
        rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) u₀ := by
  classical
  have htsum := D.tsum_discretizedPosterior_eq_one (πPost := πPost) hlam
  obtain ⟨w, hw_pos⟩ : ∃ w : D.DiscretizedSpace lam, 0 < D.discretizedPosterior πPost lam w := by
    by_contra! hle
    have hzero : ∀ w, D.discretizedPosterior πPost lam w = 0 := fun w ↦
      le_antisymm (hle w) (D.discretizedPosterior_nonneg πPost lam w)
    simp_rw [hzero, tsum_zero] at htsum; exact zero_ne_one htsum
  let score := rbTruncScore η (D.discretizedPrior lam) (D.discretizedPosterior πPost lam)
  have hs₀_pos : 0 < score w := by
    dsimp only [score]; rw [rbTruncScore_apply]
    exact div_pos hw_pos (lt_of_lt_of_le hη (le_max_left _ _))
  have hw_ge : η * score w ≤ D.discretizedPosterior πPost lam w := by
    have hle_div : score w ≤ D.discretizedPosterior πPost lam w / η := by
      dsimp only [score]; rw [rbTruncScore_apply]
      exact div_le_div_of_nonneg_left hw_pos.le hη (le_max_left _ _)
    rwa [le_div_iff₀ hη, mul_comm] at hle_div
  have hS_fin := finite_ge_of_summable
    (D.summable_discretizedPosterior_of_isFiniteMeasure (πPost := πPost) hlam) (mul_pos hη hs₀_pos)
  let Fs : Finset (D.DiscretizedSpace lam) := hS_fin.toFinset
  have hw_mem : w ∈ Fs := (Set.Finite.mem_toFinset hS_fin).mpr hw_ge
  obtain ⟨u₀, -, hu₀_max⟩ := Fs.exists_max_image score ⟨w, hw_mem⟩
  refine ⟨u₀, fun u ↦ ?_⟩
  by_cases hu : u ∈ Fs
  · exact hu₀_max u hu
  · have hlt : D.discretizedPosterior πPost lam u < η * score w :=
      not_le.mp fun hs ↦ hu ((Set.Finite.mem_toFinset hS_fin).mpr hs)
    have h1 : score u ≤ D.discretizedPosterior πPost lam u / η := by
      dsimp only [score]; rw [rbTruncScore_apply]
      exact div_le_div_of_nonneg_left (D.discretizedPosterior_nonneg _ _ u) hη (le_max_left _ _)
    exact (lt_of_le_of_lt h1 ((div_lt_iff₀ hη).mpr (by linarith))).le.trans (hu₀_max w hw_mem)

/-- Existence of a Bayes action minimizing posterior expected loss under `discretizedRBTruncLoss`
for every $\lambda, \eta > 0$ under a probability posterior. -/
theorem exists_bayesAction_discretizedRBTruncLoss (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η) {πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] :
    ∃ u₀ : D.DiscretizedSpace lam, ∀ u : D.DiscretizedSpace lam,
      ∫ ψ, discretizedRBTruncLoss D lam η id ψ u₀ ∂densityMeasure νΨ πPost ≤
        ∫ ψ, discretizedRBTruncLoss D lam η id ψ u ∂densityMeasure νΨ πPost := by
  obtain ⟨u₀, hu₀⟩ := exists_max_discretized_rbTruncScore D hlam hη (πPost := πPost)
  exact ⟨u₀, fun u ↦ (integral_discretizedRBTruncLoss_le_iff D hlam hη u₀ u).mpr (hu₀ u)⟩

end DiscretizedLossesAndExistence

/-! ### Uncomplemented Printed Loss Discrepancy Counterexamples -/

section PrintedLossCounterexamples

private lemma infinite_univ_discretizedSpace_real {ν : Measure ℝ} {π₀ : ℝ → ℝ}
    (D : RegularDiscretization ν π₀) {lam : ℝ} (hlam : 0 < lam) :
    (Set.univ : Set (D.DiscretizedSpace lam)).Infinite := by
  classical by_contra hnot
  let hfin := Set.not_infinite.mp hnot
  let u0 := D.toDiscretized lam 0
  let M := hfin.toFinset.sup' ⟨u0, (Set.Finite.mem_toFinset hfin).mpr (Set.mem_univ _)⟩
    fun u ↦ |(u : ℝ)| + D.diamBound lam
  let x : ℝ := max 0 M + 1
  let ux := D.toDiscretized lam x
  have hle_M : |(ux : ℝ)| + D.diamBound lam ≤ M :=
    Finset.le_sup' (fun u : D.DiscretizedSpace lam ↦ |(u : ℝ)| + D.diamBound lam)
      ((Set.Finite.mem_toFinset hfin).mpr (Set.mem_univ ux))
  have hmem_ux : x ∈ D.cell lam (ux : ℝ) := (D.mem_cellOf_iff hlam).mpr rfl
  have hdist : |x - (ux : ℝ)| ≤ D.diamBound lam := by
    rw [← Real.dist_eq]; exact D.dist_le_diamBound_of_mem_cell hlam hmem_ux
  have htri : |x| ≤ |x - (ux : ℝ)| + |(ux : ℝ)| := by
    simpa using abs_add_le (x - (ux : ℝ)) (ux : ℝ)
  linarith [le_max_right 0 M, abs_of_pos (show 0 < x by positivity)]

private lemma discretizedPosterior_pos_of_continuous_pos {πΨ πPost : ℝ → ℝ}
    (D : RegularDiscretization volume πΨ) (hcont : Continuous πPost)
    (hpos : ∀ ψ : ℝ, 0 < πPost ψ) [IsFiniteMeasure (densityMeasure volume πPost)]
    {lam : ℝ} (hlam : 0 < lam) (u : D.DiscretizedSpace lam) :
    0 < D.discretizedPosterior πPost lam u := by
  obtain ⟨ζmin, -, hmin⟩ := (D.isBounded_cell hlam (u : ℝ)).isCompact_closure.exists_isMinOn
    ⟨(u : ℝ), subset_closure (D.coe_mem_cellOf hlam u)⟩ hcont.continuousOn
  have hlow : ENNReal.ofReal (πPost ζmin) * volume (D.cellOf u) ≤
      densityMeasure volume πPost (D.cellOf u) := by
    rw [densityMeasure_apply _ _ (D.measurableSet_cellOf hlam u), ← setLIntegral_const]
    exact setLIntegral_mono' (D.measurableSet_cellOf hlam u) fun ζ hζ ↦
      ENNReal.ofReal_le_ofReal (hmin (subset_closure hζ))
  have hpos_enn := lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hpos ζmin)).ne'
    (D.nu_cell_pos hlam (u : ℝ)).ne') hlow
  rw [D.discretizedPosterior_apply, measureReal_def]
  exact ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top _ _)

private lemma gaussian_pair_rb_eq (ψ : ℝ) :
    relativeBeliefRatio (gaussianPDFReal 0 1) (gaussianPDFReal 0 (1 / 4 : ℝ≥0)) ψ =
      2 * Real.exp (-(3 / 2 : ℝ) * ψ ^ 2) := by
  rw [relativeBeliefRatio_apply, gaussianPDFReal_def, gaussianPDFReal_def]
  have hsqrt : (√(2 * Real.pi * ((1 / 4 : ℝ≥0) : ℝ)))⁻¹ / (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ =
      2 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    push_cast
    rw [mul_one, show 2 * Real.pi * (1 / 4 : ℝ) = (2 * Real.pi) * (1 / 2 : ℝ) ^ 2 by ring,
      Real.sqrt_mul hpi.le, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), inv_div_inv]
    field_simp [(Real.sqrt_pos.mpr hpi).ne']
  rw [mul_div_mul_comm, hsqrt, ← Real.exp_sub]; congr 2
  push_cast; ring

/-- Counterexample for the uncomplemented loss formula on smooth strictly positive Gaussian
densities: for $\pi_\Psi = \mathcal{N}(0, 1)$ and $\pi_{\mathrm{post}} = \mathcal{N}(0, 1/4)$ on
$\mathbb{R}$, all continuous-estimation hypotheses hold around $\psi_{RB} = 0$, yet at every
$\lambda > 0$ and $\eta > 0$ the posterior expected loss under `discretizedRBTruncLossPrinted` is
strictly positive everywhere with infimum $0$, so no Bayes action exists. -/
theorem exists_smooth_pos_no_bayesRule_printed_eq8 :
    ∃ (πΨ πPost : ℝ → ℝ) (hcont : Continuous πΨ) (hpos : ∀ ψ : ℝ, 0 < πΨ ψ) (ψRB : ℝ),
      ContDiff ℝ ⊤ πΨ ∧ ContDiff ℝ ⊤ πPost ∧ (∀ ψ : ℝ, 0 < πPost ψ) ∧
      IsProbabilityMeasure (densityMeasure volume πΨ) ∧
      IsProbabilityMeasure (densityMeasure volume πPost) ∧
      IsUniqueRelativeBeliefEstimate πΨ πPost ψRB ∧
      (∀ ε : ℝ, 0 < ε → sSup (relativeBeliefRatio πΨ πPost '' {ψ : ℝ | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB) ∧
      ∀ (lam η : ℝ), 0 < lam → 0 < η →
        (∀ u : (realGridDiscretization πΨ hcont hpos).DiscretizedSpace lam,
          0 < ∫ ψ, discretizedRBTruncLossPrinted (realGridDiscretization πΨ hcont hpos)
            lam η id ψ u ∂densityMeasure volume πPost) ∧
        ¬ ∃ u₀ : (realGridDiscretization πΨ hcont hpos).DiscretizedSpace lam,
          ∀ u : (realGridDiscretization πΨ hcont hpos).DiscretizedSpace lam,
            ∫ ψ, discretizedRBTruncLossPrinted (realGridDiscretization πΨ hcont hpos)
              lam η id ψ u₀ ∂densityMeasure volume πPost ≤
            ∫ ψ, discretizedRBTruncLossPrinted (realGridDiscretization πΨ hcont hpos)
              lam η id ψ u ∂densityMeasure volume πPost := by
  let vPost : ℝ≥0 := 1 / 4
  have hvPost : vPost ≠ 0 := by simp [vPost]
  let πΨ : ℝ → ℝ := gaussianPDFReal 0 1
  let πPost : ℝ → ℝ := gaussianPDFReal 0 vPost
  have hπΨ_smooth : ContDiff ℝ ⊤ πΨ := by rw [show πΨ = _ from gaussianPDFReal_def 0 1]; fun_prop
  have hπPost_smooth : ContDiff ℝ ⊤ πPost := by
    rw [show πPost = _ from gaussianPDFReal_def 0 vPost]; fun_prop
  have hπΨ_pos : ∀ ψ : ℝ, 0 < πΨ ψ := fun ψ ↦ gaussianPDFReal_pos 0 1 ψ one_ne_zero
  have hπPost_pos : ∀ ψ : ℝ, 0 < πPost ψ := fun ψ ↦ gaussianPDFReal_pos 0 vPost ψ hvPost
  have hprobΨ := isProbabilityMeasure_densityMeasure (gaussianPDFReal_nonneg 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  have hprobPost := isProbabilityMeasure_densityMeasure (gaussianPDFReal_nonneg 0 vPost)
    (integral_gaussianPDFReal_eq_one 0 hvPost)
  have huniq : IsUniqueRelativeBeliefEstimate πΨ πPost 0 := by
    rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
    refine ⟨fun ψ ↦ ?_, fun ψ hne ↦ ?_⟩ <;> rw [gaussian_pair_rb_eq ψ, gaussian_pair_rb_eq 0] <;>
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
        mul_one]
    · exact mul_le_of_le_one_right zero_le_two
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ψ]))
    · exact mul_lt_of_lt_one_right zero_lt_two
        (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hne]))
  have hsup : ∀ ε : ℝ, 0 < ε → sSup (relativeBeliefRatio πΨ πPost '' {ψ : ℝ | ε ≤ dist ψ 0}) <
      relativeBeliefRatio πΨ πPost 0 := fun ε hε ↦ by
    have hne_set : (relativeBeliefRatio πΨ πPost '' {ψ : ℝ | ε ≤ dist ψ 0}).Nonempty :=
      ⟨relativeBeliefRatio πΨ πPost ε, ⟨ε, by simp [abs_of_pos hε], rfl⟩⟩
    refine lt_of_le_of_lt (b := 2 * Real.exp (-(3 / 2 : ℝ) * ε ^ 2)) (csSup_le hne_set ?_) ?_
    · rintro _ ⟨ψ, hψ, rfl⟩; rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hψ
      have hsq : ε ^ 2 ≤ ψ ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hε.le hψ 2
      rw [gaussian_pair_rb_eq ψ]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
    · rw [gaussian_pair_rb_eq 0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
        mul_one]
      exact mul_lt_of_lt_one_right zero_lt_two
        (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hε]))
  refine ⟨πΨ, πPost, hπΨ_smooth.continuous, hπΨ_pos, 0, hπΨ_smooth, hπPost_smooth, hπPost_pos,
    hprobΨ, hprobPost, huniq, hsup, fun lam η hlam hη ↦ ?_⟩
  let D := realGridDiscretization πΨ hπΨ_smooth.continuous hπΨ_pos
  have hrisk_pos : ∀ u : D.DiscretizedSpace lam,
      0 < ∫ ψ, discretizedRBTruncLossPrinted D lam η id ψ u ∂densityMeasure volume πPost := fun u ↦
    by
      rw [integral_discretizedRBTruncLossPrinted_eq D hlam η u, rbTruncScore_apply]
      exact div_pos (discretizedPosterior_pos_of_continuous_pos D hπPost_smooth.continuous
        hπPost_pos hlam u) (lt_of_lt_of_le hη (le_max_left _ _))
  refine ⟨hrisk_pos, fun ⟨u₀, hu₀⟩ ↦ ?_⟩
  let r₀ := ∫ ψ, discretizedRBTruncLossPrinted D lam η id ψ u₀ ∂densityMeasure volume πPost
  have hcof := finite_ge_of_summable
    (D.summable_discretizedPosterior_of_isFiniteMeasure (πPost := πPost) hlam)
    (mul_pos hη (hrisk_pos u₀))
  obtain ⟨u₁, -, hu₁_not⟩ := ((infinite_univ_discretizedSpace_real D hlam).sdiff hcof).nonempty
  have hpost_lt : D.discretizedPosterior πPost lam u₁ < η * r₀ := not_le.mp hu₁_not
  have hrisk_lt : ∫ ψ, discretizedRBTruncLossPrinted D lam η id ψ u₁ ∂densityMeasure volume πPost <
      r₀ := by
    rw [integral_discretizedRBTruncLossPrinted_eq D hlam η u₁, rbTruncScore_apply]
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_left (D.discretizedPosterior_nonneg πPost lam u₁) hη (le_max_left _ _))
      ((div_lt_iff₀ hη).mpr (by linarith))
  exact hrisk_lt.not_ge (hu₀ u₁)

private noncomputable def tentDensity (ψ : ℝ) : ℝ := max 0 (1 - |ψ|)

private lemma integral_tentDensity_eq_one : ∫ ψ : ℝ, tentDensity ψ = 1 := by
  have heq : tentDensity = (Set.Icc (-1 : ℝ) 1).indicator (fun ψ ↦ 1 - |ψ|) := by
    ext ψ; by_cases h : ψ ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem h, tentDensity, max_eq_right (by linarith [abs_le.mpr h])]
    · rw [Set.indicator_of_notMem h, tentDensity,
        max_eq_left (by linarith [not_le.mp fun hle ↦ h (abs_le.mp hle)])]
  rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) (-1) 0)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hleft : (∫ ψ in (-1 : ℝ)..0, (1 - |ψ|)) = ∫ ψ in (-1 : ℝ)..0, (1 + ψ) :=
    intervalIntegral.integral_congr fun ψ hψ ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hψ; rw [abs_of_nonpos hψ.2]; ring
  have hright : (∫ ψ in (0 : ℝ)..1, (1 - |ψ|)) = ∫ ψ in (0 : ℝ)..1, (1 - ψ) :=
    intervalIntegral.integral_congr fun ψ hψ ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hψ; rw [abs_of_nonneg hψ.1]
  have hd_l : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun ψ : ℝ ↦ ψ + ψ ^ 2 / 2) (1 + x) x :=
    fun x _ ↦ ((hasDerivAt_id' x).add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
  have hd_r : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun ψ : ℝ ↦ ψ - ψ ^ 2 / 2) (1 - x) x :=
    fun x _ ↦ ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
  rw [hleft, hright, intervalIntegral.integral_eq_sub_of_hasDerivAt hd_l
      (Continuous.intervalIntegrable (by fun_prop) (-1) 0),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_r
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- Counterexample for the uncomplemented loss formula where exact Bayes rules exist at every
scale: with $\pi_\Psi = \mathcal{N}(0, 1)$ and $\pi_{\mathrm{post}}(\psi) = \max(0, 1 - |\psi|)$ on
$\mathbb{R}$, all continuous-estimation hypotheses hold around $\psi_{RB} = 0$ and exact Bayes
actions under `discretizedRBTruncLossPrinted` exist for every $\lambda, \eta > 0$, yet no family of
Bayes actions (for any positive schedule $\eta$) converges to $\psi_{RB}$ as $\lambda \to 0^+$. -/
theorem exists_printed_eq8_not_converging_to_rb :
    ∃ (πΨ πPost : ℝ → ℝ) (hcont : Continuous πΨ) (hpos : ∀ ψ : ℝ, 0 < πΨ ψ) (ψRB : ℝ),
      Continuous πPost ∧ (∀ ψ : ℝ, 0 ≤ πPost ψ) ∧
      IsProbabilityMeasure (densityMeasure volume πΨ) ∧
      IsProbabilityMeasure (densityMeasure volume πPost) ∧
      IsUniqueRelativeBeliefEstimate πΨ πPost ψRB ∧
      (∀ ε : ℝ, 0 < ε → sSup (relativeBeliefRatio πΨ πPost '' {ψ : ℝ | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB) ∧
      (∀ (lam η : ℝ), 0 < lam → 0 < η →
        ∃ u₀ : (realGridDiscretization πΨ hcont hpos).DiscretizedSpace lam,
          ∀ u : (realGridDiscretization πΨ hcont hpos).DiscretizedSpace lam,
            ∫ ψ, discretizedRBTruncLossPrinted (realGridDiscretization πΨ hcont hpos)
              lam η id ψ u₀ ∂densityMeasure volume πPost ≤
            ∫ ψ, discretizedRBTruncLossPrinted (realGridDiscretization πΨ hcont hpos)
              lam η id ψ u ∂densityMeasure volume πPost) ∧
      ∀ (η : ℝ → ℝ), (∀ {lam : ℝ}, 0 < lam → 0 < η lam) →
        ∀ (δ : (lam : ℝ) → (realGridDiscretization πΨ hcont hpos).DiscretizedSpace lam),
          (∀ {lam : ℝ}, 0 < lam →
            ∀ u : (realGridDiscretization πΨ hcont hpos).DiscretizedSpace lam,
              ∫ ψ, discretizedRBTruncLossPrinted (realGridDiscretization πΨ hcont hpos)
                lam (η lam) id ψ (δ lam) ∂densityMeasure volume πPost ≤
              ∫ ψ, discretizedRBTruncLossPrinted (realGridDiscretization πΨ hcont hpos)
                lam (η lam) id ψ u ∂densityMeasure volume πPost) →
          ¬ Tendsto (fun lam ↦ (δ lam : ℝ)) (𝓝[>] 0) (𝓝 ψRB) := by
  let πΨ : ℝ → ℝ := gaussianPDFReal 0 1
  let πPost : ℝ → ℝ := tentDensity
  have hπΨ_cont : Continuous πΨ := by rw [show πΨ = _ from gaussianPDFReal_def 0 1]; fun_prop
  have hπΨ_pos : ∀ ψ : ℝ, 0 < πΨ ψ := fun ψ ↦ gaussianPDFReal_pos 0 1 ψ one_ne_zero
  have hπPost_cont : Continuous πPost := by unfold πPost tentDensity; fun_prop
  have hπPost_nn : ∀ ψ : ℝ, 0 ≤ πPost ψ := fun _ ↦ le_max_left 0 _
  have hprobΨ := isProbabilityMeasure_densityMeasure (gaussianPDFReal_nonneg 0 1)
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  have hprobPost := isProbabilityMeasure_densityMeasure hπPost_nn integral_tentDensity_eq_one
  have hrb_eq : ∀ ψ : ℝ, relativeBeliefRatio πΨ πPost ψ =
      √(2 * Real.pi) * max 0 (1 - |ψ|) * Real.exp (ψ ^ 2 / 2) := fun ψ ↦ by
    rw [relativeBeliefRatio_apply, show πΨ = _ from gaussianPDFReal_def 0 1]; push_cast
    rw [mul_one, sub_zero, div_eq_mul_inv, mul_inv, inv_inv, ← Real.exp_neg, mul_one]
    have hneg : -(-ψ ^ 2 / 2) = ψ ^ 2 / 2 := by ring
    rw [hneg]; dsimp [πPost, tentDensity]; ring
  have hrb_zero : relativeBeliefRatio πΨ πPost 0 = √(2 * Real.pi) := by rw [hrb_eq 0]; simp
  have hbound_eps : ∀ {ε : ℝ}, 0 < ε → ∀ {ψ : ℝ}, ε ≤ |ψ| →
      max 0 (1 - |ψ|) * Real.exp (ψ ^ 2 / 2) ≤ 1 - min ε 1 / 2 := fun {ε} hε {ψ} hψ ↦ by
    let r : ℝ := min ε 1
    have hr_pos : 0 < r := lt_min hε zero_lt_one
    by_cases h1 : 1 ≤ |ψ|
    · rw [max_eq_left (by linarith), zero_mul]; linarith [min_le_right ε 1]
    · push Not at h1; rw [max_eq_right (by linarith)]
      have hr_le_abs : r ≤ |ψ| := (min_le_left ε 1).trans hψ
      have hsq_le : ψ ^ 2 ≤ |ψ| := by
        rw [← sq_abs, sq]
        exact (mul_le_mul_of_nonneg_left h1.le (abs_nonneg ψ)).trans_eq (mul_one _)
      have hstep : 1 - |ψ| ≤ Real.exp (-(ψ ^ 2 / 2)) - r / 2 := by
        linarith [Real.add_one_le_exp (-(ψ ^ 2 / 2))]
      calc (1 - |ψ|) * Real.exp (ψ ^ 2 / 2)
          ≤ (Real.exp (-(ψ ^ 2 / 2)) - r / 2) * Real.exp (ψ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
        _ = 1 - (r / 2) * Real.exp (ψ ^ 2 / 2) := by
            rw [sub_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ 1 - r / 2 := by nlinarith [Real.one_le_exp (show 0 ≤ ψ ^ 2 / 2 by positivity)]
  have huniq : IsUniqueRelativeBeliefEstimate πΨ πPost 0 := by
    rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
    refine ⟨fun ψ ↦ ?_, fun ψ hne ↦ ?_⟩
    · by_cases h0 : ψ = 0
      · rw [h0]
      · have habs : 0 < |ψ| := abs_pos.mpr h0
        rw [hrb_eq ψ, hrb_zero, mul_assoc]
        exact mul_le_of_le_one_right (by positivity)
          ((hbound_eps habs le_rfl).trans (by linarith [lt_min habs zero_lt_one]))
    · have habs : 0 < |ψ| := abs_pos.mpr hne
      rw [hrb_eq ψ, hrb_zero, mul_assoc]
      exact mul_lt_of_lt_one_right (by positivity)
        (lt_of_le_of_lt (hbound_eps habs le_rfl) (by linarith [lt_min habs zero_lt_one]))
  have hsup : ∀ ε : ℝ, 0 < ε → sSup (relativeBeliefRatio πΨ πPost '' {ψ : ℝ | ε ≤ dist ψ 0}) <
      relativeBeliefRatio πΨ πPost 0 := fun ε hε ↦ by
    have hne_set : (relativeBeliefRatio πΨ πPost '' {ψ : ℝ | ε ≤ dist ψ 0}).Nonempty :=
      ⟨relativeBeliefRatio πΨ πPost ε, ⟨ε, by simp [abs_of_pos hε], rfl⟩⟩
    refine lt_of_le_of_lt (b := √(2 * Real.pi) * (1 - min ε 1 / 2)) (csSup_le hne_set ?_) ?_
    · rintro _ ⟨ψ, hψ, rfl⟩
      rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hψ; rw [hrb_eq ψ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbound_eps hε hψ) (by positivity)
    · rw [hrb_zero]
      exact mul_lt_of_lt_one_right (by positivity) (by linarith [lt_min hε zero_lt_one])
  let D := realGridDiscretization πΨ hπΨ_cont hπΨ_pos
  have hzero_cell : ∀ {lam : ℝ}, 0 < lam →
      D.discretizedPosterior πPost lam (D.toDiscretized lam (2 + D.diamBound lam)) = 0 := by
    intro lam hlam; rw [D.discretizedPosterior_toDiscretized hlam]
    have hmeas0 : densityMeasure volume πPost (D.cell lam (2 + D.diamBound lam)) = 0 := by
      rw [densityMeasure_apply _ _ (D.measurableSet_cell hlam _)]
      refine setLIntegral_eq_zero (D.measurableSet_cell hlam _) fun ζ hζ ↦ ?_
      have hd : |ζ - (2 + D.diamBound lam)| ≤ D.diamBound lam := by
        simpa [Real.dist_eq] using D.dist_le_diamBound_of_mem_cell hlam hζ
      have hp0 : πPost ζ = 0 := max_eq_left (by
        linarith [(by linarith [(abs_le.mp hd).1] : 1 ≤ ζ).trans (le_abs_self ζ)])
      simp [hp0]
    simp [measureReal_def, hmeas0]
  refine ⟨πΨ, πPost, hπΨ_cont, hπΨ_pos, 0, hπPost_cont, hπPost_nn, hprobΨ, hprobPost, huniq,
    hsup, fun lam η hlam hη ↦ ⟨D.toDiscretized lam (2 + D.diamBound lam), fun u ↦ ?_⟩,
    fun η hη δ hδ htend ↦ ?_⟩
  · rw [integral_discretizedRBTruncLossPrinted_eq D hlam η, rbTruncScore_apply, hzero_cell hlam,
      zero_div]
    exact integral_nonneg fun ψ ↦ (discretizedRBTruncLossPrinted_nonneg_and_le D lam hη id ψ u).1
  · have hev_diam := D.tendsto_diamBound.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hev_ball : ∀ᶠ lam in 𝓝[>] (0 : ℝ), |(δ lam : ℝ)| < 1 / 4 := by
      simpa [Metric.mem_ball, Real.dist_eq] using
        htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num))
    obtain ⟨lam, hlam_pos, hdiam_lt, hδ_lt⟩ :=
      (eventually_mem_nhdsWithin.and (hev_diam.and hev_ball)).exists
    have hrisk_le := hδ hlam_pos (D.toDiscretized lam (2 + D.diamBound lam))
    rw [integral_discretizedRBTruncLossPrinted_eq D hlam_pos (η lam),
      integral_discretizedRBTruncLossPrinted_eq D hlam_pos (η lam),
      rbTruncScore_apply, rbTruncScore_apply, hzero_cell hlam_pos, zero_div] at hrisk_le
    have hmax_pos : 0 < max (η lam) (D.discretizedPrior lam (δ lam)) :=
      lt_of_lt_of_le (hη hlam_pos) (le_max_left _ _)
    have hpost_zero : D.discretizedPosterior πPost lam (δ lam) = 0 :=
      le_antisymm (((div_nonpos_iff.mp hrisk_le).resolve_left fun h ↦ hmax_pos.not_ge h.2).1)
        (D.discretizedPosterior_nonneg πPost lam (δ lam))
    have hlow : ENNReal.ofReal (1 / 2 : ℝ) * volume (D.cellOf (δ lam)) ≤
        densityMeasure volume πPost (D.cellOf (δ lam)) := by
      rw [densityMeasure_apply _ _ (D.measurableSet_cellOf hlam_pos _), ← setLIntegral_const]
      refine setLIntegral_mono' (D.measurableSet_cellOf hlam_pos _) fun ζ hζ ↦ ?_
      have hd : |ζ - (δ lam : ℝ)| ≤ D.diamBound lam := by
        simpa [Real.dist_eq] using D.dist_le_diamBound_of_mem_cell hlam_pos hζ
      have htri : |ζ| ≤ |ζ - (δ lam : ℝ)| + |(δ lam : ℝ)| := by
        simpa using abs_add_le (ζ - (δ lam : ℝ)) (δ lam : ℝ)
      exact ENNReal.ofReal_le_ofReal (le_max_of_le_right (by linarith))
    have hpos_enn : 0 < densityMeasure volume πPost (D.cellOf (δ lam)) :=
      lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (D.nu_cell_pos hlam_pos (δ lam : ℝ)).ne') hlow
    rw [D.discretizedPosterior_apply, measureReal_def] at hpost_zero
    exact (ENNReal.toReal_pos hpos_enn.ne' (measure_ne_top _ _)).ne' hpost_zero

end PrintedLossCounterexamples

/-! ### Limiting-Bayes Convergence to the Continuous Relative Belief Estimator -/

section ContinuousRBConvergence

/-- When `{ψ | ε ≤ dist ψ ψRB}` is nonempty and `ψRB` maximizes `relativeBeliefRatio πΨ πPost`,
the guarded strict gap condition is equivalent to the strict `sSup` inequality. -/
theorem exists_lt_rb_outerBall_iff_sSup_lt {E : Type*} [PseudoMetricSpace E]
    {πΨ πPost : E → ℝ} {ψRB : E} (hRB : IsRelativeBeliefEstimate πΨ πPost ψRB) {ε : ℝ}
    (hne : {ψ : E | ε ≤ dist ψ ψRB}.Nonempty) :
    (∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : E, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c) ↔
      sSup (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB := by
  have himg_ne : (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}).Nonempty :=
    hne.image _
  have himg_bdd : BddAbove (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}) :=
    ⟨relativeBeliefRatio πΨ πPost ψRB, by
      rintro _ ⟨ψ, _, rfl⟩; exact isRelativeBeliefEstimate_iff.mp hRB ψ⟩
  exact ⟨fun ⟨c, hc_lt, hc_le⟩ ↦
    lt_of_le_of_lt (csSup_le himg_ne (by rintro _ ⟨ψ, hψ, rfl⟩; exact hc_le ψ hψ)) hc_lt,
    fun hlt ↦ ⟨sSup (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}), hlt,
      fun ψ hψ ↦ le_csSup himg_bdd ⟨ψ, hψ, rfl⟩⟩⟩

/-- Global equivalence over all $\varepsilon > 0$ between the guarded outer-ball gap condition and
the `sSup` strict inequality when outer complements are nonempty. -/
theorem forall_exists_lt_rb_outerBall_iff_sSup_lt {E : Type*} [PseudoMetricSpace E]
    {πΨ πPost : E → ℝ} {ψRB : E} (hRB : IsRelativeBeliefEstimate πΨ πPost ψRB)
    (hne : ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ ψRB}.Nonempty) :
    (∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : E, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c) ↔
      (∀ ε : ℝ, 0 < ε → sSup (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB) :=
  forall₂_congr fun ε hε ↦ exists_lt_rb_outerBall_iff_sSup_lt hRB (hne ε hε)

private lemma outerBall_gap_of_sSup_lt {E : Type*} [PseudoMetricSpace E]
    {πΨ πPost : E → ℝ} {ψRB : E} (huniq : IsUniqueRelativeBeliefEstimate πΨ πPost ψRB)
    (hsup : ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ ψRB}.Nonempty →
      sSup (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB) :
    ∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : E, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c := fun ε hε ↦ by
  have hRB := (isUniqueRelativeBeliefEstimate_iff.mp huniq).1
  by_cases hne : {ψ : E | ε ≤ dist ψ ψRB}.Nonempty
  · exact (exists_lt_rb_outerBall_iff_sSup_lt hRB hne).mpr (hsup ε hε hne)
  · exact ⟨relativeBeliefRatio πΨ πPost ψRB - 1, sub_one_lt _, fun ψ hψ ↦ absurd ⟨ψ, hψ⟩ hne⟩

/-- In any nontrivial real normed space, `{ψ | ε ≤ dist ψ ψ₀}` is nonempty for all $\varepsilon$. -/
lemma outerBall_nonempty_of_normed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Nontrivial F] (ψ₀ : F) (ε : ℝ) : {ψ : F | ε ≤ dist ψ ψ₀}.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨ψ₀ + (max ε 0 / ‖v‖) • v, ?_⟩
  rw [Set.mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (le_max_right ε 0) hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
  exact le_max_left ε 0

/-- On a metric space, the strict outer-ball gap implies `IsUniqueRelativeBeliefEstimate`. -/
lemma isUniqueRelativeBeliefEstimate_of_outerBall_gap {F : Type*} [MetricSpace F]
    {πΨ πPost : F → ℝ} {ψRB : F} (hgap : ∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : F, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c) :
    IsUniqueRelativeBeliefEstimate πΨ πPost ψRB := by
  classical
  have hlt_ne : ∀ ψ : F, ψ ≠ ψRB →
      relativeBeliefRatio πΨ πPost ψ < relativeBeliefRatio πΨ πPost ψRB := fun ψ hne ↦ by
    obtain ⟨c, hc_lt, hc_le⟩ := hgap (dist ψ ψRB) (dist_pos.mpr hne)
    exact lt_of_le_of_lt (hc_le ψ le_rfl) hc_lt
  rw [isUniqueRelativeBeliefEstimate_iff, isRelativeBeliefEstimate_iff]
  exact ⟨fun ψ ↦ if h : ψ = ψRB then h ▸ le_rfl else (hlt_ne ψ h).le, hlt_ne⟩

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {νΨ : Measure E} {πΨ : E → ℝ}

/-- Cell-ratio outer-ball upper bound: once `D.diamBound lam < ε / 2`, every `u` with
`ε ≤ dist (u : E) ψRB` satisfies `D.discretizedRBRatio πPost lam u ≤ c`. -/
lemma discretizedRBRatio_le_of_dist_ge (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {πPost : E → ℝ} (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ)
    {ψRB : E} {ε c : ℝ} (hc : ∀ ψ : E, ε / 2 ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c)
    {lam : ℝ} (hlam : 0 < lam) (hdiam : D.diamBound lam < ε / 2)
    {u : D.DiscretizedSpace lam} (hdist : ε ≤ dist (u : E) ψRB) :
    D.discretizedRBRatio πPost lam u ≤ c := by
  rw [D.discretizedRBRatio_eq_cellRBRatio]
  refine D.cellRBRatio_le_of_relativeBeliefRatio_le hlam (fun ζ _ ↦ hπΨ_pos ζ)
    (fun ζ ↦ (hπΨ_pos ζ).le) hπPost_nn fun ζ hζ ↦ hc ζ ?_
  linarith [D.dist_le_diamBound_of_mem_cell hlam hζ, dist_triangle_left (u : E) ψRB ζ]

/-- Core convergence lemma: if eventually `D.discretizedRBRatio πPost lam (D.toDiscretized lam ψRB)
≤ D.discretizedRBRatio πPost lam (u lam)`, then `(u lam : E) → ψRB` as $\lambda \to 0^+$. -/
theorem tendsto_of_eventually_discretizedRBRatio_ge (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {πPost : E → ℝ} (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ)
    {ψRB : E} (hcont : ContinuousAt πPost ψRB)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : E, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c)
    (u : (lam : ℝ) → D.DiscretizedSpace lam)
    (hge : ∀ᶠ lam in 𝓝[>] 0, D.discretizedRBRatio πPost lam (D.toDiscretized lam ψRB) ≤
      D.discretizedRBRatio πPost lam (u lam)) :
    Tendsto (fun lam ↦ (u lam : E)) (𝓝[>] 0) (𝓝 ψRB) := by
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨c, hc_lt, hc_le⟩ := hgap (ε / 2) (half_pos hε)
  filter_upwards [eventually_mem_nhdsWithin,
    D.tendsto_diamBound.eventually (Iio_mem_nhds (half_pos hε)),
    (D.tendsto_cellRBRatio hcont hπPost_nn (hπΨ_pos ψRB)).eventually (Ioi_mem_nhds hc_lt),
    hge] with lam hlam hdiam hgt hge_lam
  by_contra! hge_dist
  have hle_c := discretizedRBRatio_le_of_dist_ge D hπΨ_pos hπPost_nn hc_le hlam hdiam hge_dist
  rw [D.cellRBRatio_eq_discretizedRBRatio hlam] at hgt; linarith

/-- Schedule-based convergence of discretized Bayes rules whenever $\eta(\lambda) > 0$ eventually
lies below $\pi_{\Psi,\lambda}(\psi_\lambda(\psi_{RB}))$. -/
theorem tendsto_bayesRule_of_eventually_le_prior (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ)
    {ψRB : E} (hcont : ContinuousAt πPost ψRB)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : E, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c)
    {η : ℝ → ℝ} (hη_pos : ∀ {lam : ℝ}, 0 < lam → 0 < η lam)
    (hη_le : ∀ᶠ lam in 𝓝[>] 0, η lam ≤ D.discretizedPrior lam (D.toDiscretized lam ψRB))
    (δ : (lam : ℝ) → D.DiscretizedSpace lam)
    (hδ : ∀ {lam : ℝ}, 0 < lam → ∀ u : D.DiscretizedSpace lam,
      ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ (δ lam) ∂densityMeasure νΨ πPost ≤
        ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ u ∂densityMeasure νΨ πPost) :
    Tendsto (fun lam ↦ (δ lam : E)) (𝓝[>] 0) (𝓝 ψRB) := by
  refine tendsto_of_eventually_discretizedRBRatio_ge D hπΨ_pos hπPost_nn hcont hgap δ ?_
  filter_upwards [eventually_mem_nhdsWithin, hη_le] with lam hlam hle
  have hscore_ge := (integral_discretizedRBTruncLoss_le_iff D hlam (hη_pos hlam) (δ lam)
    (D.toDiscretized lam ψRB)).mp (hδ hlam (D.toDiscretized lam ψRB))
  have heq_rb : rbTruncScore (η lam) (D.discretizedPrior lam) (D.discretizedPosterior πPost lam)
      (D.toDiscretized lam ψRB) = D.discretizedRBRatio πPost lam (D.toDiscretized lam ψRB) := by
    rw [D.discretizedRBRatio_def]; exact rbTruncScore_eq_relativeBeliefRatio hle
  have hle_rb : rbTruncScore (η lam) (D.discretizedPrior lam) (D.discretizedPosterior πPost lam)
      (δ lam) ≤ D.discretizedRBRatio πPost lam (δ lam) := by
    rw [D.discretizedRBRatio_def]
    exact rbTruncScore_le_relativeBeliefRatio (D.discretizedPrior_pos hlam)
      (D.discretizedPosterior_nonneg πPost lam) (δ lam)
  linarith

/-- Pointwise limiting-Bayes convergence (guarded outer-ball gap form). -/
theorem tendsto_bayesRule_discretizedRBTruncLoss_of_gap (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ)
    {ψRB : E} (hcont : ContinuousAt πPost ψRB)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : E, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c) :
    ∃ η : ℝ → ℝ, (∀ {lam : ℝ}, 0 < lam → 0 < η lam) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ : (lam : ℝ) → D.DiscretizedSpace lam,
        (∀ {lam : ℝ}, 0 < lam → ∀ u : D.DiscretizedSpace lam,
          ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ (δ lam) ∂densityMeasure νΨ πPost ≤
            ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ u ∂densityMeasure νΨ πPost) →
        Tendsto (fun lam ↦ (δ lam : E)) (𝓝[>] 0) (𝓝 ψRB) := by
  let η : ℝ → ℝ := fun lam ↦
    if 0 < lam then min lam (D.discretizedPrior lam (D.toDiscretized lam ψRB) / 2) else 0
  have hη_pos : ∀ {lam : ℝ}, 0 < lam → 0 < η lam := fun {lam} hlam ↦ by
    dsimp only [η]; split_ifs; exact lt_min hlam (half_pos (D.discretizedPrior_pos hlam _))
  have hη_tend : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with lam hlam using (hη_pos hlam).le
    · filter_upwards [eventually_mem_nhdsWithin] with lam hlam
      have hpos : 0 < lam := hlam; dsimp only [η]; split_ifs; exact min_le_left _ _
  have hη_le : ∀ᶠ lam in 𝓝[>] 0, η lam ≤ D.discretizedPrior lam (D.toDiscretized lam ψRB) := by
    filter_upwards [eventually_mem_nhdsWithin] with lam hlam
    have hpos : 0 < lam := hlam; dsimp only [η]; split_ifs
    exact (min_le_right _ _).trans (half_le_self (D.discretizedPrior_pos hpos _).le)
  exact ⟨η, hη_pos, hη_tend,
    tendsto_bayesRule_of_eventually_le_prior D hπΨ_pos hπPost_nn hcont hgap hη_pos hη_le⟩

/-- Pointwise limiting-Bayes convergence (`sSup` outer-ball form). -/
theorem tendsto_bayesRule_discretizedRBTruncLoss (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ)
    {ψRB : E} (hcont : ContinuousAt πPost ψRB) (huniq : IsUniqueRelativeBeliefEstimate πΨ πPost ψRB)
    (hsup : ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ ψRB}.Nonempty →
      sSup (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB) :
    ∃ η : ℝ → ℝ, (∀ {lam : ℝ}, 0 < lam → 0 < η lam) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ : (lam : ℝ) → D.DiscretizedSpace lam,
        (∀ {lam : ℝ}, 0 < lam → ∀ u : D.DiscretizedSpace lam,
          ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ (δ lam) ∂densityMeasure νΨ πPost ≤
            ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ u ∂densityMeasure νΨ πPost) →
        Tendsto (fun lam ↦ (δ lam : E)) (𝓝[>] 0) (𝓝 ψRB) :=
  tendsto_bayesRule_discretizedRBTruncLoss_of_gap D hπΨ_pos hπPost_nn hcont
    (outerBall_gap_of_sSup_lt huniq hsup)

/-- Uniform-$x$ limiting-Bayes convergence on a locally finite regular discretization (gap form). -/
theorem exists_uniform_schedule_tendsto_bayesRule_of_gap {𝓧 : Type*} [Nonempty E]
    {D : RegularDiscretization νΨ πΨ} (hLF : IsLocallyFiniteDiscretization D)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) :
    ∃ η : ℝ → ℝ, (∀ {lam : ℝ}, 0 < lam → 0 < η lam) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ (πPost : 𝓧 → E → ℝ) [∀ x, IsFiniteMeasure (densityMeasure νΨ (πPost x))] (ψRB : 𝓧 → E),
        (∀ x ψ, 0 ≤ πPost x ψ) → (∀ x, ContinuousAt (πPost x) (ψRB x)) →
        (∀ x, ∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ (πPost x) (ψRB x),
          ∀ ψ : E, ε ≤ dist ψ (ψRB x) → relativeBeliefRatio πΨ (πPost x) ψ ≤ c) →
        ∀ δ : 𝓧 → (lam : ℝ) → D.DiscretizedSpace lam,
          (∀ x : 𝓧, ∀ {lam : ℝ}, 0 < lam → ∀ u : D.DiscretizedSpace lam,
            ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ (δ x lam) ∂densityMeasure νΨ (πPost x) ≤
              ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ u ∂densityMeasure νΨ (πPost x)) →
          ∀ x : 𝓧, Tendsto (fun lam ↦ (δ x lam : E)) (𝓝[>] 0) (𝓝 (ψRB x)) := by
  obtain ⟨η, hη_pos, hη_tend, hη_le⟩ := exists_tendsto_pos_eventually_le_prior_cell hLF
  exact ⟨η, hη_pos, tendsto_nhds_of_tendsto_nhdsWithin hη_tend,
    fun _ _ ψRB hπPost_nn hcont hgap δ hδ x ↦ tendsto_bayesRule_of_eventually_le_prior D hπΨ_pos
      (hπPost_nn x) (hcont x) (hgap x) hη_pos (hη_le (ψRB x)) (δ x) (hδ x)⟩

/-- Uniform-$x$ limiting-Bayes convergence on a locally finite regular discretization (`sSup`
form). -/
theorem exists_uniform_schedule_tendsto_bayesRule {𝓧 : Type*} [Nonempty E]
    {D : RegularDiscretization νΨ πΨ} (hLF : IsLocallyFiniteDiscretization D)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) :
    ∃ η : ℝ → ℝ, (∀ {lam : ℝ}, 0 < lam → 0 < η lam) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ (πPost : 𝓧 → E → ℝ) [∀ x, IsFiniteMeasure (densityMeasure νΨ (πPost x))] (ψRB : 𝓧 → E),
        (∀ x ψ, 0 ≤ πPost x ψ) → (∀ x, ContinuousAt (πPost x) (ψRB x)) →
        (∀ x, IsUniqueRelativeBeliefEstimate πΨ (πPost x) (ψRB x)) →
        (∀ x, ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ (ψRB x)}.Nonempty →
          sSup (relativeBeliefRatio πΨ (πPost x) '' {ψ : E | ε ≤ dist ψ (ψRB x)}) <
            relativeBeliefRatio πΨ (πPost x) (ψRB x)) →
        ∀ δ : 𝓧 → (lam : ℝ) → D.DiscretizedSpace lam,
          (∀ x : 𝓧, ∀ {lam : ℝ}, 0 < lam → ∀ u : D.DiscretizedSpace lam,
            ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ (δ x lam) ∂densityMeasure νΨ (πPost x) ≤
              ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ u ∂densityMeasure νΨ (πPost x)) →
          ∀ x : 𝓧, Tendsto (fun lam ↦ (δ x lam : E)) (𝓝[>] 0) (𝓝 (ψRB x)) := by
  obtain ⟨η, hη_pos, hη_tend, hconv⟩ :=
    exists_uniform_schedule_tendsto_bayesRule_of_gap (𝓧 := 𝓧) hLF hπΨ_pos
  exact ⟨η, hη_pos, hη_tend, fun πPost _ ψRB hπPost_nn hcont huniq hsup δ hδ x ↦
    hconv πPost ψRB hπPost_nn hcont (fun y ↦ outerBall_gap_of_sSup_lt (huniq y) (hsup y)) δ hδ x⟩

/-- Canonical Euclidean cubic-grid limiting-Bayes convergence on $\mathbb{R}^k$. -/
theorem tendsto_bayesRule_euclideanGridDiscretization {𝓧 : Type*} (k : ℕ)
    {πΨ : EuclideanSpace ℝ (Fin k) → ℝ} (hπΨ_cont : Continuous πΨ)
    (hπΨ_pos : ∀ ψ : EuclideanSpace ℝ (Fin k), 0 < πΨ ψ)
    (πPost : 𝓧 → EuclideanSpace ℝ (Fin k) → ℝ)
    [∀ x, IsFiniteMeasure (densityMeasure volume (πPost x))]
    (hπPost_nn : ∀ x ψ, 0 ≤ πPost x ψ) (ψRB : 𝓧 → EuclideanSpace ℝ (Fin k))
    (hcont : ∀ x, ContinuousAt (πPost x) (ψRB x))
    (huniq : ∀ x, IsUniqueRelativeBeliefEstimate πΨ (πPost x) (ψRB x))
    (hsup : ∀ x, ∀ ε : ℝ, 0 < ε → sSup (relativeBeliefRatio πΨ (πPost x) ''
      {ψ : EuclideanSpace ℝ (Fin k) | ε ≤ ‖ψ - ψRB x‖}) <
        relativeBeliefRatio πΨ (πPost x) (ψRB x)) :
    let D := euclideanGridDiscretization k πΨ hπΨ_cont hπΨ_pos
    ∃ η : ℝ → ℝ, (∀ {lam : ℝ}, 0 < lam → 0 < η lam) ∧ Tendsto η (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ : 𝓧 → (lam : ℝ) → D.DiscretizedSpace lam,
        (∀ x : 𝓧, ∀ {lam : ℝ}, 0 < lam → ∀ u : D.DiscretizedSpace lam,
          ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ (δ x lam)
              ∂densityMeasure volume (πPost x) ≤
            ∫ ψ, discretizedRBTruncLoss D lam (η lam) id ψ u ∂densityMeasure volume (πPost x)) →
        ∀ x : 𝓧,
          Tendsto (fun lam ↦ (δ x lam : EuclideanSpace ℝ (Fin k))) (𝓝[>] 0) (𝓝 (ψRB x)) := by
  have hLF := isLocallyFinite_euclideanGridDiscretization k πΨ hπΨ_cont hπΨ_pos
  obtain ⟨η, hη_pos, hη_tend, hconv⟩ :=
    exists_uniform_schedule_tendsto_bayesRule (𝓧 := 𝓧) hLF hπΨ_pos
  refine ⟨η, hη_pos, hη_tend, fun δ hδ x ↦ ?_⟩
  refine hconv πPost ψRB hπPost_nn hcont huniq (fun y ε hε _ ↦ ?_) δ hδ x
  simpa [dist_eq_norm] using hsup y ε hε

end ContinuousRBConvergence

/-! ### Discretized Relative Belief Estimator: Convergence, Unbiasedness, Admissibility -/

section DiscretizedRBEstimator

variable {E 𝓧 : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {νΨ : Measure E} {πΨ : E → ℝ}

/-- On a locally finite regular discretization, a discretized relative belief estimate maximizing
`D.discretizedRBRatio πPost lam` exists for all sufficiently small $\lambda > 0$. -/
theorem eventually_exists_discretizedRBEstimate_of_gap {D : RegularDiscretization νΨ πΨ}
    (hLF : IsLocallyFiniteDiscretization D) (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ)
    {πPost : E → ℝ} (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ) {ψRB : E} (hcont : ContinuousAt πPost ψRB)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : E, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c) :
    ∀ᶠ lam in 𝓝[>] 0, ∃ ψHat : D.DiscretizedSpace lam,
      IsRelativeBeliefEstimate (D.discretizedPrior lam) (D.discretizedPosterior πPost lam)
        ψHat := by
  classical
  obtain ⟨c, hc_lt, hc_le⟩ := hgap 1 (by norm_num)
  filter_upwards [eventually_mem_nhdsWithin,
    D.tendsto_diamBound.eventually (Iio_mem_nhds zero_lt_one),
    (D.tendsto_cellRBRatio hcont hπPost_nn (hπΨ_pos ψRB)).eventually (Ioi_mem_nhds hc_lt)] with
    lam hlam hdiam hgt
  have hS_fin := (isLocallyFiniteDiscretization_iff.mp hLF) hlam ψRB 2
  let Fs : Finset (D.DiscretizedSpace lam) := hS_fin.toFinset
  let uRB : D.DiscretizedSpace lam := D.toDiscretized lam ψRB
  have huRB_mem : uRB ∈ Fs := by
    refine (Set.Finite.mem_toFinset hS_fin).mpr ⟨ψRB, ?_, Metric.mem_closedBall_self (by norm_num)⟩
    rw [D.cellOf_toDiscretized hlam]; exact D.mem_cell hlam ψRB
  obtain ⟨ψHat, -, hψHat_max⟩ :=
    Fs.exists_max_image (D.discretizedRBRatio πPost lam) ⟨uRB, huRB_mem⟩
  refine ⟨ψHat, isRelativeBeliefEstimate_iff.mpr fun u ↦ ?_⟩
  rw [← D.discretizedRBRatio_def]
  by_cases hu : u ∈ Fs
  · exact hψHat_max u hu
  · have hdist : 2 ≤ dist (u : E) ψRB := by
      by_contra! hlt
      exact hu ((Set.Finite.mem_toFinset hS_fin).mpr
        ⟨(u : E), D.coe_mem_cellOf hlam u, Metric.mem_closedBall.mpr hlt.le⟩)
    have hle_c := discretizedRBRatio_le_of_dist_ge D hπΨ_pos hπPost_nn (ε := 2)
      (by simpa using hc_le) hlam (by simpa using hdiam) hdist
    rw [D.cellRBRatio_eq_discretizedRBRatio hlam] at hgt
    exact hle_c.trans (hgt.le.trans (hψHat_max uRB huRB_mem))

/-- Existence of a discretized relative belief estimate for all sufficiently small $\lambda > 0$
under `IsLocallyFiniteDiscretization` (`sSup` outer-ball form). -/
theorem eventually_exists_discretizedRBEstimate {D : RegularDiscretization νΨ πΨ}
    (hLF : IsLocallyFiniteDiscretization D) (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ)
    {πPost : E → ℝ} (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ) {ψRB : E} (hcont : ContinuousAt πPost ψRB)
    (huniq : IsUniqueRelativeBeliefEstimate πΨ πPost ψRB)
    (hsup : ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ ψRB}.Nonempty →
      sSup (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB) :
    ∀ᶠ lam in 𝓝[>] 0, ∃ ψHat : D.DiscretizedSpace lam,
      IsRelativeBeliefEstimate (D.discretizedPrior lam) (D.discretizedPosterior πPost lam) ψHat :=
  eventually_exists_discretizedRBEstimate_of_gap hLF hπΨ_pos hπPost_nn hcont
    (outerBall_gap_of_sSup_lt huniq hsup)

/-- Convergence of $\hat{\psi}_\lambda(x) \to \psi_{RB}(x)$ as $\lambda \to 0^+$ (gap form). -/
theorem tendsto_discretizedRBEstimator_of_gap (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {πPost : E → ℝ} (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ)
    {ψRB : E} (hcont : ContinuousAt πPost ψRB)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ c < relativeBeliefRatio πΨ πPost ψRB,
      ∀ ψ : E, ε ≤ dist ψ ψRB → relativeBeliefRatio πΨ πPost ψ ≤ c)
    (ψHat : (lam : ℝ) → D.DiscretizedSpace lam)
    (hRB : ∀ᶠ lam in 𝓝[>] 0,
      IsRelativeBeliefEstimate (D.discretizedPrior lam) (D.discretizedPosterior πPost lam)
        (ψHat lam)) :
    Tendsto (fun lam ↦ (ψHat lam : E)) (𝓝[>] 0) (𝓝 ψRB) := by
  refine tendsto_of_eventually_discretizedRBRatio_ge D hπΨ_pos hπPost_nn hcont hgap ψHat ?_
  filter_upwards [hRB] with lam hlam_rb
  rw [D.discretizedRBRatio_def]; exact isRelativeBeliefEstimate_iff.mp hlam_rb _

/-- Convergence of $\hat{\psi}_\lambda(x) \to \psi_{RB}(x)$ as $\lambda \to 0^+$ (`sSup` form). -/
theorem tendsto_discretizedRBEstimator (D : RegularDiscretization νΨ πΨ)
    (hπΨ_pos : ∀ ψ : E, 0 < πΨ ψ) {πPost : E → ℝ} (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ)
    {ψRB : E} (hcont : ContinuousAt πPost ψRB)
    (huniq : IsUniqueRelativeBeliefEstimate πΨ πPost ψRB)
    (hsup : ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ ψRB}.Nonempty →
      sSup (relativeBeliefRatio πΨ πPost '' {ψ : E | ε ≤ dist ψ ψRB}) <
        relativeBeliefRatio πΨ πPost ψRB)
    (ψHat : (lam : ℝ) → D.DiscretizedSpace lam)
    (hRB : ∀ᶠ lam in 𝓝[>] 0,
      IsRelativeBeliefEstimate (D.discretizedPrior lam) (D.discretizedPosterior πPost lam)
        (ψHat lam)) :
    Tendsto (fun lam ↦ (ψHat lam : E)) (𝓝[>] 0) (𝓝 ψRB) :=
  tendsto_discretizedRBEstimator_of_gap D hπΨ_pos hπPost_nn hcont
    (outerBall_gap_of_sSup_lt huniq hsup) ψHat hRB

/-- Discretized conditional sampling density
$m_\lambda(x \mid u) = \int_{B_\lambda(u)} \pi_\Psi(\psi) m(x \mid \psi)\,\nu_\Psi(\mathrm{d}\psi)
/ \pi_{\Psi,\lambda}(u)$ on `D.DiscretizedSpace lam`. -/
noncomputable def discretizedSamplingDensity (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    (mCond : E → 𝓧 → ℝ) (u : D.DiscretizedSpace lam) (x : 𝓧) : ℝ :=
  (∫ ψ in D.cellOf u, πΨ ψ * mCond ψ x ∂νΨ) / D.discretizedPrior lam u

/-- Definitional unfolding of `discretizedSamplingDensity`. -/
lemma discretizedSamplingDensity_def (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    (mCond : E → 𝓧 → ℝ) : discretizedSamplingDensity D lam mCond = fun u x ↦
      (∫ ψ in D.cellOf u, πΨ ψ * mCond ψ x ∂νΨ) / D.discretizedPrior lam u := by rfl

/-- Evaluation of `discretizedSamplingDensity` at $(u, x)$. -/
@[simp, grind =]
lemma discretizedSamplingDensity_apply (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    (mCond : E → 𝓧 → ℝ) (u : D.DiscretizedSpace lam) (x : 𝓧) :
    discretizedSamplingDensity D lam mCond u x =
      (∫ ψ in D.cellOf u, πΨ ψ * mCond ψ x ∂νΨ) / D.discretizedPrior lam u := by rfl

/-- Nonnegativity of `discretizedSamplingDensity` for nonnegative prior and sampling densities. -/
lemma discretizedSamplingDensity_nonneg (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) {mCond : E → 𝓧 → ℝ} (hmCond : ∀ ψ x, 0 ≤ mCond ψ x)
    (u : D.DiscretizedSpace lam) (x : 𝓧) : 0 ≤ discretizedSamplingDensity D lam mCond u x := by
  rw [discretizedSamplingDensity_apply, D.discretizedPrior_apply]
  exact div_nonneg (integral_nonneg fun ψ ↦ mul_nonneg (hπΨ ψ) (hmCond ψ x)) measureReal_nonneg

/-- Posterior identity for `discretizedSamplingDensity`: the discrete posterior density induced by
`discretizedSamplingDensity` equals `D.discretizedPosterior` of the continuous posterior density. -/
theorem posteriorDensity_discretizedSamplingDensity_eq (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) {mCond : E → 𝓧 → ℝ}
    (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) {x : 𝓧} (hint : Integrable (fun ψ ↦ πΨ ψ * mCond ψ x) νΨ)
    (u : D.DiscretizedSpace lam) :
    posteriorDensity Measure.count (D.discretizedPrior lam)
        (discretizedSamplingDensity D lam mCond) u x =
      D.discretizedPosterior (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) lam u := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  have hprod : ∀ v : D.DiscretizedSpace lam,
      D.discretizedPrior lam v * discretizedSamplingDensity D lam mCond v x =
        ∫ ψ in D.cellOf v, πΨ ψ * mCond ψ x ∂νΨ := fun v ↦ by
    rw [discretizedSamplingDensity_apply, mul_div_cancel₀ _ (D.discretizedPrior_pos hlam v).ne']
  have hsum_cells : HasSum (fun v : D.DiscretizedSpace lam ↦
      ∫ ψ in D.cellOf v, πΨ ψ * mCond ψ x ∂νΨ) (∫ ψ, πΨ ψ * mCond ψ x ∂νΨ) := by
    have h := hasSum_integral_iUnion (D.measurableSet_cellOf hlam) (D.pairwise_disjoint_cellOf hlam)
      (by rw [D.iUnion_cellOf hlam]; exact hint.integrableOn)
    rwa [D.iUnion_cellOf hlam, Measure.restrict_univ] at h
  have hpred_eq : priorPredictiveDensity Measure.count (D.discretizedPrior lam)
      (discretizedSamplingDensity D lam mCond) x = priorPredictiveDensity νΨ πΨ mCond x := by
    have hint_count : Integrable (fun v : D.DiscretizedSpace lam ↦
        D.discretizedPrior lam v * discretizedSamplingDensity D lam mCond v x) Measure.count := by
      rw [integrable_count_iff]; refine hsum_cells.summable.congr fun v ↦ ?_
      rw [hprod v, Real.norm_of_nonneg (integral_nonneg fun ψ ↦ mul_nonneg (hπΨ ψ) (hmCond_nn ψ x))]
    rw [priorPredictiveDensity_apply, integral_countable hint_count]
    simp_rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
      hprod]
    rw [hsum_cells.tsum_eq, ← priorPredictiveDensity_apply]
  have hint_post : Integrable (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) νΨ := by
    simp_rw [posteriorDensity_apply]; exact hint.div_const _
  rw [posteriorDensity_apply, hprod u, hpred_eq, D.discretizedPosterior_apply,
    densityMeasure_real_apply (D.measurableSet_cellOf hlam u)
      (Eventually.of_forall fun _ ↦ posteriorDensity_nonneg hπΨ (hmCond_nn · x))
      hint_post.integrableOn]
  simp only [posteriorDensity_apply]; rw [integral_div]

section MeasurableSampleSpace

variable [MeasurableSpace 𝓧]

private lemma rbTruncLoss_eq_weightedZeroOneLoss {α : Type*} (η : ℝ) (π₀ : α → ℝ) :
    rbTruncLoss η id π₀ = weightedZeroOneLoss id (fun u ↦ (max η (π₀ u))⁻¹) := by
  classical ext u v; simp [rbTruncLoss_apply, weightedZeroOneLoss_apply]

private lemma mapDiscreteLoss_eq_weightedZeroOneLoss {α : Type*} :
    (mapDiscreteLoss (id : α → α)) = weightedZeroOneLoss id (fun _ ↦ (1 : ℝ)) := by
  classical ext u v; simp [mapDiscreteLoss_apply, weightedZeroOneLoss_apply]

/-- Bayesian unbiasedness of $\hat{\psi}_\lambda$ under any nonnegative prior-integrable weight. -/
theorem isBayesianUnbiased_discretizedRBEstimator (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    {μ : Measure 𝓧} [SFinite μ] {mCond : D.DiscretizedSpace lam → 𝓧 → ℝ}
    (hmCond_meas : Measurable (Function.uncurry mCond)) (hmCond_nn : ∀ u x, 0 ≤ mCond u x)
    (hmCond_int : ∀ u, ∫ x, mCond u x ∂μ = 1) {h : D.DiscretizedSpace lam → ℝ}
    (hh_nn : ∀ u, 0 ≤ h u) (hh_int : Integrable (fun u ↦ D.discretizedPrior lam u * h u) .count)
    {ψHat : 𝓧 → D.DiscretizedSpace lam} (hψHat : Measurable ψHat)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (D.discretizedPrior lam) mCond x →
      IsRelativeBeliefEstimate (D.discretizedPrior lam)
        (fun u ↦ posteriorDensity Measure.count (D.discretizedPrior lam) mCond u x) (ψHat x)) :
    IsBayesianUnbiased (densityMeasure Measure.count (D.discretizedPrior lam))
      (samplingKernel μ mCond hmCond_meas) (weightedZeroOneLoss id h) ψHat := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  exact isBayesianUnbiased_rbEstimator_of_countable (D.discretizedPrior_pos hlam)
    (D.tsum_discretizedPrior_eq_one hlam) hmCond_meas hmCond_nn hmCond_int hh_nn hh_int hψHat hRB

/-- Bayesian unbiasedness of $\hat{\psi}_\lambda$ with respect to
`rbTruncLoss η id (D.discretizedPrior lam)` for every $\lambda, \eta > 0$. -/
theorem isBayesianUnbiased_discretizedRBEstimator_rbTruncLoss (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {η : ℝ} (hη : 0 < η)
    [IsProbabilityMeasure (densityMeasure νΨ πΨ)] {μ : Measure 𝓧} [SFinite μ]
    {mCond : D.DiscretizedSpace lam → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ u x, 0 ≤ mCond u x) (hmCond_int : ∀ u, ∫ x, mCond u x ∂μ = 1)
    {ψHat : 𝓧 → D.DiscretizedSpace lam} (hψHat : Measurable ψHat)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (D.discretizedPrior lam) mCond x →
      IsRelativeBeliefEstimate (D.discretizedPrior lam)
        (fun u ↦ posteriorDensity Measure.count (D.discretizedPrior lam) mCond u x) (ψHat x)) :
    IsBayesianUnbiased (densityMeasure Measure.count (D.discretizedPrior lam))
      (samplingKernel μ mCond hmCond_meas) (rbTruncLoss η id (D.discretizedPrior lam)) ψHat := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  rw [rbTruncLoss_eq_weightedZeroOneLoss]
  have hh_nn : ∀ u : D.DiscretizedSpace lam, 0 ≤ (max η (D.discretizedPrior lam u))⁻¹ :=
    fun u ↦ inv_nonneg.mpr (lt_of_lt_of_le hη (le_max_left _ _)).le
  have hh_int : Integrable (fun u ↦ D.discretizedPrior lam u *
      (max η (D.discretizedPrior lam u))⁻¹) Measure.count := by
    rw [integrable_count_iff]; refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
      ((D.summable_discretizedPrior_of_isFiniteMeasure hlam).mul_right η⁻¹)
    rw [Real.norm_of_nonneg (mul_nonneg (D.discretizedPrior_pos hlam u).le (hh_nn u))]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (lt_of_lt_of_le hη (le_max_left _ _)) hη).mpr (le_max_left _ _))
      (D.discretizedPrior_pos hlam u).le
  exact isBayesianUnbiased_discretizedRBEstimator D hlam hmCond_meas hmCond_nn hmCond_int
    hh_nn hh_int hψHat hRB

/-- Bayesian unbiasedness of $\hat{\psi}_\lambda$ with respect to `mapDiscreteLoss id` for
$\lambda > 0$. -/
theorem isBayesianUnbiased_discretizedRBEstimator_mapLoss (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    {μ : Measure 𝓧} [SFinite μ] {mCond : D.DiscretizedSpace lam → 𝓧 → ℝ}
    (hmCond_meas : Measurable (Function.uncurry mCond)) (hmCond_nn : ∀ u x, 0 ≤ mCond u x)
    (hmCond_int : ∀ u, ∫ x, mCond u x ∂μ = 1) {ψHat : 𝓧 → D.DiscretizedSpace lam}
    (hψHat : Measurable ψHat)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (D.discretizedPrior lam) mCond x →
      IsRelativeBeliefEstimate (D.discretizedPrior lam)
        (fun u ↦ posteriorDensity Measure.count (D.discretizedPrior lam) mCond u x) (ψHat x)) :
    IsBayesianUnbiased (densityMeasure Measure.count (D.discretizedPrior lam))
      (samplingKernel μ mCond hmCond_meas) (mapDiscreteLoss id) ψHat := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  rw [mapDiscreteLoss_eq_weightedZeroOneLoss]
  have hh_int : Integrable (fun u ↦ D.discretizedPrior lam u * (1 : ℝ)) Measure.count := by
    rw [integrable_count_iff]
    exact (D.summable_discretizedPrior_of_isFiniteMeasure hlam).congr fun u ↦ by
      rw [mul_one, Real.norm_of_nonneg (D.discretizedPrior_pos hlam u).le]
  exact isBayesianUnbiased_discretizedRBEstimator D hlam hmCond_meas hmCond_nn hmCond_int
    (fun _ ↦ zero_le_one) hh_int hψHat hRB

/-- Admissibility of $\hat{\psi}_\lambda$ under `rbLoss id (D.discretizedPrior lam)` on finite
`D.DiscretizedSpace lam`. -/
theorem isAdmissibleEstimator_discretizedRBEstimator_of_finite (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) [Finite (D.DiscretizedSpace lam)] {μ : Measure 𝓧} [SFinite μ]
    {mCond : D.DiscretizedSpace lam → 𝓧 → ℝ} (hmCond_meas : Measurable (Function.uncurry mCond))
    (hmCond_nn : ∀ u x, 0 ≤ mCond u x) (hmCond_int : ∀ u, ∫ x, mCond u x ∂μ = 1)
    {ψHat : 𝓧 → D.DiscretizedSpace lam} (hψHat : Measurable ψHat)
    (hRB : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (D.discretizedPrior lam) mCond x →
      IsRelativeBeliefEstimate (D.discretizedPrior lam)
        (fun u ↦ posteriorDensity Measure.count (D.discretizedPrior lam) mCond u x) (ψHat x)) :
    IsAdmissibleEstimator (fun u d ↦ ENNReal.ofReal (rbLoss id (D.discretizedPrior lam) u d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψHat hψHat) :=
  isAdmissibleEstimator_rbEstimator_of_finite (D.discretizedPrior_pos hlam) hmCond_meas hmCond_nn
    hmCond_int hψHat hRB

/-- Admissibility of $\hat{\psi}_\lambda$ under `rbTruncLoss η id (D.discretizedPrior lam)` on
countable `D.DiscretizedSpace lam` when $0 < \eta \le \pi_{\Psi,\lambda}(\hat{\psi}_\lambda(x))$. -/
theorem isAdmissibleEstimator_discretizedRBEstimator_of_le (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    {μ : Measure 𝓧} [SFinite μ] {mCond : D.DiscretizedSpace lam → 𝓧 → ℝ}
    (hmCond_meas : Measurable (Function.uncurry mCond)) (hmCond_nn : ∀ u x, 0 ≤ mCond u x)
    (hmCond_int : ∀ u, ∫ x, mCond u x ∂μ = 1) {ψHat : 𝓧 → D.DiscretizedSpace lam}
    (hψHat : Measurable ψHat)
    (huniq : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (D.discretizedPrior lam) mCond x →
      IsUniqueRelativeBeliefEstimate (D.discretizedPrior lam)
        (fun u ↦ posteriorDensity Measure.count (D.discretizedPrior lam) mCond u x) (ψHat x))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : ∀ x : 𝓧, 0 < priorPredictiveDensity Measure.count (D.discretizedPrior lam) mCond x →
      η ≤ D.discretizedPrior lam (ψHat x)) :
    IsAdmissibleEstimator
      (fun u d ↦ ENNReal.ofReal (rbTruncLoss η id (D.discretizedPrior lam) u d))
      (samplingKernel μ mCond hmCond_meas) (Kernel.deterministic ψHat hψHat) := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  exact isAdmissibleEstimator_rbEstimator_of_countable (D.discretizedPrior_pos hlam)
    (D.tsum_discretizedPrior_eq_one hlam) hmCond_meas hmCond_nn hmCond_int hψHat huniq hη_pos hη_le

end MeasurableSampleSpace
end DiscretizedRBEstimator

/-! ### MAP Cube-Discretization Limit Analog and Untruncated Posterior Risk Divergence -/

section MAPDiscretizationLimit

variable {Θ E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {νΨ : Measure E} {πΨ : E → ℝ}

/-- Cell-based $0$–$1$ MAP discretization loss $I_{B_\lambda(d)^c}(\Psi(\theta))$. -/
noncomputable def discretizedMAPLoss (D : RegularDiscretization νΨ πΨ) (lam : ℝ)
    (Ψ : Θ → E) (θ : Θ) (d : E) : ℝ := by classical exact if Ψ θ ∈ D.cell lam d then 0 else 1

/-- Definitional unfolding of `discretizedMAPLoss`. -/
lemma discretizedMAPLoss_def (D : RegularDiscretization νΨ πΨ) (lam : ℝ) (Ψ : Θ → E) :
    discretizedMAPLoss D lam Ψ = fun θ d ↦
      by classical exact if Ψ θ ∈ D.cell lam d then 0 else 1 := by rfl

/-- Evaluation of `discretizedMAPLoss` at $(\theta, d)$. -/
@[simp, grind =]
lemma discretizedMAPLoss_apply (D : RegularDiscretization νΨ πΨ) (lam : ℝ) (Ψ : Θ → E)
    (θ : Θ) (d : E) [DecidablePred (· ∈ D.cell lam d)] :
    discretizedMAPLoss D lam Ψ θ d = if Ψ θ ∈ D.cell lam d then 0 else 1 := by
  classical simp [discretizedMAPLoss]

/-- Nonnegativity of `discretizedMAPLoss`. -/
lemma discretizedMAPLoss_nonneg (D : RegularDiscretization νΨ πΨ) (lam : ℝ) (Ψ : Θ → E)
    (θ : Θ) (d : E) : 0 ≤ discretizedMAPLoss D lam Ψ θ d := by
  classical rw [discretizedMAPLoss_apply]; split_ifs <;> norm_num

/-- On representatives $u \in \Psi_\lambda$ for $\lambda > 0$, `discretizedMAPLoss` coincides with
`mapDiscreteLoss` on `D.DiscretizedSpace lam`. -/
lemma discretizedMAPLoss_coe_eq_mapDiscreteLoss (D : RegularDiscretization νΨ πΨ) {lam : ℝ}
    (hlam : 0 < lam) (Ψ : Θ → E) (θ : Θ) (u : D.DiscretizedSpace lam) :
    discretizedMAPLoss D lam Ψ θ (u : E) =
      mapDiscreteLoss (fun θ' ↦ D.toDiscretized lam (Ψ θ')) θ u := by
  classical
  have hmem : (Ψ θ ∈ D.cell lam (u : E)) = (D.toDiscretized lam (Ψ θ) = u) :=
    propext (D.mem_cellOf_iff hlam)
  rw [discretizedMAPLoss_apply, mapDiscreteLoss_apply]; simp only [hmem]

/-- Posterior risk of $d \in E$ under `discretizedMAPLoss D lam id` is
$1 - \Pi_\Psi(B_\lambda(d) \mid x)$. -/
theorem posteriorRisk_discretizedMAPLoss_eq_one_sub (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (d : E) :
    posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) d =
      1 - (densityMeasure νΨ πPost).real (D.cell lam d) := by
  classical
  rw [posteriorRisk_apply]
  have hsplit : (fun ψ : E ↦ discretizedMAPLoss D lam id ψ d) =
      fun ψ : E ↦ (1 : ℝ) - (D.cell lam d).indicator (fun _ ↦ (1 : ℝ)) ψ := by
    ext ψ; rw [discretizedMAPLoss_apply]; by_cases h : ψ ∈ D.cell lam d <;> simp [h]
  have hmeas_cell : MeasurableSet (D.cell lam d) := D.measurableSet_cell hlam d
  rw [hsplit, integral_sub (integrable_const 1) ((integrable_const 1).indicator hmeas_cell),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_indicator_const _ hmeas_cell,
    smul_eq_mul, mul_one]

/-- Minimizing posterior risk under `discretizedMAPLoss` is equivalent to maximizing posterior cell
probability $\Pi_\Psi(B_\lambda(d) \mid x)$. -/
theorem posteriorRisk_discretizedMAPLoss_le_iff (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] (d₁ d₂ : E) :
    posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) d₁ ≤
      posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) d₂ ↔
      (densityMeasure νΨ πPost).real (D.cell lam d₂) ≤
        (densityMeasure νΨ πPost).real (D.cell lam d₁) := by
  rw [posteriorRisk_discretizedMAPLoss_eq_one_sub D hlam d₁,
    posteriorRisk_discretizedMAPLoss_eq_one_sub D hlam d₂]
  constructor <;> intro h <;> linarith

/-- Existence of a discretized Bayes action minimizing posterior risk under `discretizedMAPLoss`
for every $\lambda > 0$ under a probability posterior. -/
theorem exists_bayesAction_discretizedMAPLoss (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) {πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)] :
    ∃ u₀ : D.DiscretizedSpace lam, ∀ d : E,
      posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) (u₀ : E) ≤
        posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) d := by
  classical
  have htsum := D.tsum_discretizedPosterior_eq_one (πPost := πPost) hlam
  obtain ⟨w, hw_pos⟩ : ∃ w : D.DiscretizedSpace lam, 0 < D.discretizedPosterior πPost lam w := by
    by_contra! hle
    have hzero : ∀ w, D.discretizedPosterior πPost lam w = 0 := fun w ↦
      le_antisymm (hle w) (D.discretizedPosterior_nonneg πPost lam w)
    simp_rw [hzero, tsum_zero] at htsum; exact zero_ne_one htsum
  have hS_fin := finite_ge_of_summable
    (D.summable_discretizedPosterior_of_isFiniteMeasure (πPost := πPost) hlam) hw_pos
  let Fs : Finset (D.DiscretizedSpace lam) := hS_fin.toFinset
  have hw_mem : w ∈ Fs := (Set.Finite.mem_toFinset hS_fin).mpr (Set.mem_ofPred_eq.mpr le_rfl)
  obtain ⟨uMax, -, huMax_ge⟩ :=
    Fs.exists_max_image (D.discretizedPosterior πPost lam) ⟨w, hw_mem⟩
  refine ⟨uMax, fun d ↦ (posteriorRisk_discretizedMAPLoss_le_iff D hlam (uMax : E) d).mpr ?_⟩
  rw [← D.discretizedPosterior_toDiscretized hlam πPost d]
  have hmax_eq : (densityMeasure νΨ πPost).real (D.cell lam (uMax : E)) =
      D.discretizedPosterior πPost lam uMax := by rw [D.discretizedPosterior_apply]; rfl
  rw [hmax_eq]
  by_cases hd : D.toDiscretized lam d ∈ Fs
  · exact huMax_ge _ hd
  · exact (not_le.mp fun hs ↦ hd ((Set.Finite.mem_toFinset hS_fin).mpr hs)).le.trans
      (huMax_ge w hw_mem)

/-- Every cell of `realGridCell` at scale $\lambda > 0$ has real Lebesgue measure $\lambda$. -/
lemma volume_real_realGridCell {lam : ℝ} (hlam : 0 < lam) (ψ : ℝ) :
    (volume : Measure ℝ).real (realGridCell lam ψ) = lam := by
  rw [measureReal_def, realGridCell_apply, Real.volume_Ico, add_mul, one_mul,
    add_sub_cancel_left, ENNReal.toReal_ofReal hlam.le]

/-- Every cell of `euclideanGridCell k` at scale $\lambda > 0$ has real Lebesgue measure
$\lambda^k$. -/
lemma volume_real_euclideanGridCell (k : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ψ : EuclideanSpace ℝ (Fin k)) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))).real (euclideanGridCell k lam ψ) = lam ^ k := by
  have hpre : euclideanGridCell k lam ψ = WithLp.ofLp ⁻¹' (Set.pi Set.univ fun i : Fin k ↦
      Set.Ico (⌊ψ i / lam⌋ * lam) ((⌊ψ i / lam⌋ + 1) * lam)) := by
    ext ζ; simp [mem_euclideanGridCell_iff]
  rw [measureReal_def, hpre, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp only [add_mul, one_mul, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow hlam.le, ENNReal.toReal_ofReal (pow_nonneg hlam.le k)]

omit [PseudoMetricSpace E] in
private lemma mul_measureReal_le_densityMeasure_real (νΨ : Measure E) {s : Set E}
    (hs : MeasurableSet s) {πPost : E → ℝ} [IsFiniteMeasure (densityMeasure νΨ πPost)]
    {m : ℝ} (hm : 0 ≤ m) (hle : ∀ ζ ∈ s, m ≤ πPost ζ) :
    m * νΨ.real s ≤ (densityMeasure νΨ πPost).real s := by
  have henn : ENNReal.ofReal m * νΨ s ≤ densityMeasure νΨ πPost s := by
    rw [densityMeasure_apply _ _ hs, ← setLIntegral_const]
    exact setLIntegral_mono' hs fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hle ζ hζ)
  have htr := ENNReal.toReal_mono (measure_ne_top _ _) henn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm, ← measureReal_def, ← measureReal_def] at htr

/-- Equal-volume cell MAP convergence (cell-infimum separation form). -/
theorem tendsto_bayesRule_discretizedMAPLoss_of_sInf_gt (D : RegularDiscretization νΨ πΨ)
    (hvol_eq : ∀ {lam : ℝ}, 0 < lam → ∀ ψ₁ ψ₂ : E,
      νΨ.real (D.cell lam ψ₁) = νΨ.real (D.cell lam ψ₂))
    (hvol_pos : ∀ {lam : ℝ}, 0 < lam → ∀ ψ : E, 0 < νΨ.real (D.cell lam ψ))
    {πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ) {ψMAP : E}
    (hsep : ∀ ε : ℝ, 0 < ε → ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 lam₀, ∀ ψ : E,
      ε ≤ dist ψ ψMAP → πPost ψ < sInf (πPost '' D.cell lam ψMAP))
    (δ : ℝ → E)
    (hδ : ∀ {lam : ℝ}, 0 < lam → ∀ d : E,
      posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) (δ lam) ≤
        posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) d) :
    Tendsto δ (𝓝[>] 0) (𝓝 ψMAP) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨lam₀, hlam₀, hsep_lam⟩ := hsep (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hlam₀,
    D.tendsto_diamBound.eventually (Iio_mem_nhds (half_pos hε))] with lam hlam_ioo hdiam
  have hlam : 0 < lam := hlam_ioo.1
  by_contra! hge_dist
  let m : ℝ := sInf (πPost '' D.cell lam ψMAP)
  have hbdd_inf : BddBelow (πPost '' D.cell lam ψMAP) :=
    ⟨0, by rintro _ ⟨ζ, _, rfl⟩; exact hπPost_nn ζ⟩
  have hlt_cell : ∀ ζ ∈ D.cell lam (δ lam), πPost ζ < m := fun ζ hζ ↦ by
    have hd_δ : dist ζ (δ lam) ≤ D.diamBound lam := D.dist_le_diamBound_of_mem_cell hlam hζ
    have htri : dist (δ lam) ψMAP ≤ dist ζ (δ lam) + dist ζ ψMAP := dist_triangle_left _ _ _
    exact hsep_lam lam hlam_ioo ζ (by linarith)
  have hm_pos : 0 < m :=
    lt_of_le_of_lt (hπPost_nn (δ lam)) (hlt_cell (δ lam) (D.mem_cell hlam (δ lam)))
  have hlow_map := mul_measureReal_le_densityMeasure_real νΨ (D.measurableSet_cell hlam ψMAP)
    hm_pos.le fun ζ hζ ↦ csInf_le hbdd_inf ⟨ζ, hζ, rfl⟩
  let s := D.cell lam (δ lam)
  have hs_meas : MeasurableSet s := D.measurableSet_cell hlam (δ lam)
  have hvol_pair_δ := ENNReal.toReal_pos_iff.mp (hvol_pos hlam (δ lam))
  have hprod_ne_top : ENNReal.ofReal m * νΨ s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_pair_δ.2.ne
  have hlt_enn : densityMeasure νΨ πPost s < ENNReal.ofReal m * νΨ s := by
    have hle_enn : densityMeasure νΨ πPost s ≤ ENNReal.ofReal m * νΨ s := by
      rw [densityMeasure_apply _ _ hs_meas, ← setLIntegral_const]
      exact setLIntegral_mono' hs_meas fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hlt_cell ζ hζ).le
    refine lt_of_le_of_ne hle_enn fun heq_enn ↦ ?_
    let μs := νΨ.restrict s
    have hfg : (fun ζ ↦ ENNReal.ofReal (πPost ζ)) ≤ᵐ[μs] fun _ ↦ ENNReal.ofReal m :=
      (ae_restrict_iff' hs_meas).mpr
        (Eventually.of_forall fun ζ hζ ↦ ENNReal.ofReal_le_ofReal (hlt_cell ζ hζ).le)
    have hf_fin : (∫⁻ ζ, ENNReal.ofReal (πPost ζ) ∂μs) ≠ ⊤ := by
      rw [← densityMeasure_apply _ _ hs_meas]; exact measure_ne_top _ _
    have hgf : (∫⁻ _, ENNReal.ofReal m ∂μs) ≤ ∫⁻ ζ, ENNReal.ofReal (πPost ζ) ∂μs := by
      rw [setLIntegral_const, ← densityMeasure_apply _ _ hs_meas, heq_enn]
    have hae_imp : ∀ᵐ ζ ∂νΨ, ζ ∈ s → ENNReal.ofReal (πPost ζ) = ENNReal.ofReal m :=
      (ae_restrict_iff' hs_meas).mp
        (ae_eq_of_ae_le_of_lintegral_le hfg hf_fin measurable_const.aemeasurable hgf)
    have hsub : s ⊆ {ζ | ¬ (ζ ∈ s → ENNReal.ofReal (πPost ζ) = ENNReal.ofReal m)} :=
      fun ζ hζ himp ↦ ((ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr (hlt_cell ζ hζ)).ne (himp hζ)
    exact hvol_pair_δ.1.ne'
      (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq (ae_iff.mp hae_imp)))
  have hlt_real : (densityMeasure νΨ πPost).real s < m * νΨ.real s := by
    have htr := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) hprod_ne_top).mpr hlt_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm_pos.le, ← measureReal_def,
      ← measureReal_def] at htr
  have hge_post := (posteriorRisk_discretizedMAPLoss_le_iff D hlam (δ lam) ψMAP).mp (hδ hlam ψMAP)
  rw [hvol_eq hlam (δ lam) ψMAP] at hlt_real; linarith

/-- Equal-volume cell MAP convergence under continuity of $\pi_{\mathrm{post}}$ at $\psi_{MAP}$ and
the strict outer-ball MAP gap condition. -/
theorem tendsto_bayesRule_discretizedMAPLoss_of_gap (D : RegularDiscretization νΨ πΨ)
    (hvol_eq : ∀ {lam : ℝ}, 0 < lam → ∀ ψ₁ ψ₂ : E,
      νΨ.real (D.cell lam ψ₁) = νΨ.real (D.cell lam ψ₂))
    (hvol_pos : ∀ {lam : ℝ}, 0 < lam → ∀ ψ : E, 0 < νΨ.real (D.cell lam ψ))
    {πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ) {ψMAP : E} (hcont : ContinuousAt πPost ψMAP)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ c < πPost ψMAP, ∀ ψ : E, ε ≤ dist ψ ψMAP → πPost ψ ≤ c)
    (δ : ℝ → E)
    (hδ : ∀ {lam : ℝ}, 0 < lam → ∀ d : E,
      posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) (δ lam) ≤
        posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) d) :
    Tendsto δ (𝓝[>] 0) (𝓝 ψMAP) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  by_cases hne_out : {ψ : E | ε / 2 ≤ dist ψ ψMAP}.Nonempty
  · obtain ⟨ψ₁, hψ₁⟩ := hne_out
    obtain ⟨c, hc_lt, hc_le⟩ := hgap (ε / 2) (half_pos hε)
    have hc_nn : 0 ≤ c := (hπPost_nn ψ₁).trans (hc_le ψ₁ (Set.mem_ofPred_eq.mp hψ₁))
    let m : ℝ := (c + πPost ψMAP) / 2
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hev_map : ∀ᶠ lam in 𝓝[>] 0, D.cell lam ψMAP ⊆ πPost ⁻¹' Set.Ioi m :=
      D.tendsto_cell_nhds ψMAP (hcont (Ioi_mem_nhds (by dsimp [m]; linarith)))
    filter_upwards [eventually_mem_nhdsWithin,
      D.tendsto_diamBound.eventually (Iio_mem_nhds (half_pos hε)), hev_map] with
      lam hlam hdiam hcell_map
    by_contra! hge_dist
    have hlow_map := mul_measureReal_le_densityMeasure_real νΨ (D.measurableSet_cell hlam ψMAP)
      hm_pos.le fun ζ hζ ↦ (Set.mem_Ioi.mp (hcell_map hζ)).le
    have hvol_pair_δ := ENNReal.toReal_pos_iff.mp (hvol_pos hlam (δ lam))
    have hup_δ : (densityMeasure νΨ πPost).real (D.cell lam (δ lam)) ≤
        c * νΨ.real (D.cell lam (δ lam)) := by
      have henn : densityMeasure νΨ πPost (D.cell lam (δ lam)) ≤
          ENNReal.ofReal c * νΨ (D.cell lam (δ lam)) := by
        rw [densityMeasure_apply _ _ (D.measurableSet_cell hlam (δ lam)), ← setLIntegral_const]
        refine setLIntegral_mono' (D.measurableSet_cell hlam (δ lam)) fun ζ hζ ↦
          ENNReal.ofReal_le_ofReal (hc_le ζ ?_)
        have hd_δ : dist ζ (δ lam) ≤ D.diamBound lam := D.dist_le_diamBound_of_mem_cell hlam hζ
        have htri : dist (δ lam) ψMAP ≤ dist ζ (δ lam) + dist ζ ψMAP := dist_triangle_left _ _ _
        linarith
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_pair_δ.2.ne) henn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn, ← measureReal_def,
        ← measureReal_def] at htr
    have hge_post :=
      (posteriorRisk_discretizedMAPLoss_le_iff D hlam (δ lam) ψMAP).mp (hδ hlam ψMAP)
    have hcm_lt : c * νΨ.real (D.cell lam ψMAP) < m * νΨ.real (D.cell lam ψMAP) :=
      mul_lt_mul_of_pos_right (by dsimp [m]; linarith) (hvol_pos hlam ψMAP)
    rw [hvol_eq hlam (δ lam) ψMAP] at hup_δ; linarith
  · filter_upwards with lam
    linarith [not_le.mp fun hge ↦ hne_out ⟨δ lam, Set.mem_ofPred_eq.mpr hge⟩]

/-- Equal-volume cell MAP convergence (`sSup` outer-ball form). -/
theorem tendsto_bayesRule_discretizedMAPLoss (D : RegularDiscretization νΨ πΨ)
    (hvol_eq : ∀ {lam : ℝ}, 0 < lam → ∀ a b : E, νΨ.real (D.cell lam a) = νΨ.real (D.cell lam b))
    (hvol_pos : ∀ {lam : ℝ}, 0 < lam → ∀ ψ : E, 0 < νΨ.real (D.cell lam ψ))
    {πPost : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπPost_nn : ∀ ψ : E, 0 ≤ πPost ψ) {ψMAP : E} (hcont : ContinuousAt πPost ψMAP)
    (huniq : IsUniqueMAPEstimate πPost ψMAP)
    (hsup : ∀ ε : ℝ, 0 < ε → {ψ : E | ε ≤ dist ψ ψMAP}.Nonempty →
      sSup (πPost '' {ψ : E | ε ≤ dist ψ ψMAP}) < πPost ψMAP) (δ : ℝ → E)
    (hδ : ∀ {lam : ℝ}, 0 < lam → ∀ d : E,
      posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) (δ lam) ≤
        posteriorRisk (densityMeasure νΨ πPost) (discretizedMAPLoss D lam id) d) :
    Tendsto δ (𝓝[>] 0) (𝓝 ψMAP) := by
  have hMAP := (isUniqueMAPEstimate_iff.mp huniq).1
  refine tendsto_bayesRule_discretizedMAPLoss_of_gap D hvol_eq hvol_pos hπPost_nn hcont
    (fun ε hε ↦ ?_) δ hδ
  by_cases hne : {ψ : E | ε ≤ dist ψ ψMAP}.Nonempty
  · exact ⟨sSup (πPost '' {ψ : E | ε ≤ dist ψ ψMAP}), hsup ε hε hne, fun ψ hψ ↦ le_csSup
      ⟨πPost ψMAP, by rintro _ ⟨z, _, rfl⟩; exact isMAPEstimate_iff.mp hMAP z⟩ ⟨ψ, hψ, rfl⟩⟩
  · exact ⟨πPost ψMAP - 1, sub_one_lt _, fun ψ hψ ↦ absurd ⟨ψ, hψ⟩ hne⟩

/-- Extended-nonnegative expected `discretizedRBLoss` as a `tsum` over $v \ne u$. -/
theorem lintegral_discretizedRBLoss_eq_tsum (D : RegularDiscretization νΨ πΨ)
    {lam : ℝ} (hlam : 0 < lam) [DecidableEq (D.DiscretizedSpace lam)] {πPost : E → ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πPost)] (u : D.DiscretizedSpace lam) :
    ∫⁻ ψ, ENNReal.ofReal (discretizedRBLoss D lam id ψ u) ∂densityMeasure νΨ πPost =
      ∑' v : D.DiscretizedSpace lam,
        if v = u then 0 else ENNReal.ofReal (D.discretizedRBRatio πPost lam v) := by
  have _ : Countable (D.DiscretizedSpace lam) := D.countable_discretizedSpace hlam
  let g : D.DiscretizedSpace lam → ℝ≥0∞ :=
    fun v ↦ ENNReal.ofReal (rbLoss id (D.discretizedPrior lam) v u)
  have heq : (fun ψ ↦ ENNReal.ofReal (discretizedRBLoss D lam id ψ u)) =
      fun ψ ↦ g (D.toDiscretized lam ψ) := by ext ψ; simp [discretizedRBLoss_apply, rbLoss_apply, g]
  rw [heq, D.lintegral_comp_toDiscretized_densityMeasure (g := πPost) hlam g,
    ← D.discretizedPosterior_def,
    lintegral_densityMeasure Measurable.of_discrete Measurable.of_discrete, lintegral_countable']
  refine tsum_congr fun v ↦ ?_; rw [Measure.count_singleton, mul_one]
  by_cases hv : v = u
  · simp [hv, g, rbLoss_apply]
  · simp only [g, rbLoss_apply, id_eq, hv, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (D.discretizedPosterior_nonneg _ _ v), ← div_eq_mul_inv,
      ← D.discretizedRBRatio_apply]

/-- Divergence of untruncated discretized relative belief posterior risk on non-compact $\mathbb{R}$
when $\pi_{\mathrm{post}} = \pi_\Psi$. -/
theorem lintegral_discretizedRBLoss_realGrid_eq_top_of_eq {πΨ : ℝ → ℝ}
    (hcont : Continuous πΨ) (hpos : ∀ ψ : ℝ, 0 < πΨ ψ)
    [IsProbabilityMeasure (densityMeasure volume πΨ)] {lam : ℝ} (hlam : 0 < lam)
    (u : (realGridDiscretization πΨ hcont hpos).DiscretizedSpace lam) :
    ∫⁻ ψ, ENNReal.ofReal
      (discretizedRBLoss (realGridDiscretization πΨ hcont hpos) lam id ψ u)
      ∂densityMeasure volume πΨ = ⊤ := by
  classical
  let D := realGridDiscretization πΨ hcont hpos
  rw [lintegral_discretizedRBLoss_eq_tsum D hlam u]
  have hrb_one : ∀ v : D.DiscretizedSpace lam, D.discretizedRBRatio πΨ lam v = 1 := fun v ↦ by
    rw [D.discretizedRBRatio_apply, show D.discretizedPosterior πΨ lam v = D.discretizedPrior lam v
      by rw [D.discretizedPosterior_apply, D.discretizedPrior_apply],
      div_self (D.discretizedPrior_pos hlam v).ne']
  simp_rw [hrb_one, ENNReal.ofReal_one]
  have hinf_ne : ({v : D.DiscretizedSpace lam | v ≠ u}).Infinite :=
    ((infinite_univ_discretizedSpace_real D hlam).sdiff (Set.finite_singleton u)).mono
      fun v hv ↦ Set.mem_ofPred_eq.mpr (by simpa using hv.2)
  by_contra hne_top
  let S : ℝ≥0∞ := ∑' v : D.DiscretizedSpace lam, if v = u then (0 : ℝ≥0∞) else 1
  let N : ℕ := ⌊S.toReal⌋₊ + 1
  obtain ⟨F, hF_sub, hF_card⟩ := hinf_ne.exists_subset_card_eq N
  have hsum_le : (∑ v ∈ F, if v = u then (0 : ℝ≥0∞) else 1) ≤ S := sum_le_tsum F
  have hsum_eq : (∑ v ∈ F, if v = u then (0 : ℝ≥0∞) else 1) = N := by
    have h1 : ∀ v ∈ F, (if v = u then (0 : ℝ≥0∞) else 1) = 1 := fun v hv ↦ by
      split_ifs with hvu
      · exact absurd hvu (Set.mem_ofPred_eq.mp (hF_sub hv))
      · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hF_card, nsmul_one]
  rw [hsum_eq] at hsum_le
  have hle_real : (N : ℝ) ≤ S.toReal := by simpa using ENNReal.toReal_mono hne_top hsum_le
  have hlt_real : S.toReal < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one S.toReal
  linarith

end MAPDiscretizationLimit
end Papers.arxiv_2406_08732
