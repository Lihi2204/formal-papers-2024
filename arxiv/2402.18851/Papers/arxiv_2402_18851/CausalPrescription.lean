module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrishabh Patil, Kara Hoppe, Yonatan Mintz,
   "Applications of 0-1 Neural Networks in Prescription and Prediction", arXiv:2402.18851 (v1),
   https://arxiv.org/abs/2402.18851, DOI: https://doi.org/10.1007/s10729-025-09751-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.BigM.Sos1McCormick
public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Counterfactual Estimators and One-Hot Linear Prescription Objectives

This module formalizes the causal inference assumptions, counterfactual policy estimators (IPW, DM,
and DR), identification identities, continuity of the doubly robust score, and mixed-integer
linear objective equivalence (Proposition 2) from Section 3.2 and
Appendix B.3 of Vrishabh Patil, Kara Hoppe, and Yonatan Mintz, *"Applications of 0-1 Neural
Networks in Prescription and Prediction"* (`arXiv:2402.18851v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_18851.obsOutcome`,
  `Papers.arxiv_2402_18851.obsOutcome_bool_eq_realizedOutcome`,
  `Papers.arxiv_2402_18851.IsCondExchangeable`,
  `Papers.arxiv_2402_18851.IsCondExchangeable.of_isUnconfounded`,
  `Papers.arxiv_2402_18851.propensity`,
  `Papers.arxiv_2402_18851.propensity_bool_true_eq_propensityScore`,
  `Papers.arxiv_2402_18851.HasPositivity`
- `Papers.arxiv_2402_18851.ae_eq_condExp_of_isCondExchangeable`,
  `Papers.arxiv_2402_18851.integral_ipwArm_eq`,
  `Papers.arxiv_2402_18851.integral_dmArm_eq`
- `Papers.arxiv_2402_18851.drScore`, `Papers.arxiv_2402_18851.continuousOn_drScore`,
  `Papers.arxiv_2402_18851.continuous_drScore`,
  `Papers.arxiv_2402_18851.integral_drScore_eq_of_propensity`,
  `Papers.arxiv_2402_18851.integral_drScore_eq_of_outcome`
- `Papers.arxiv_2402_18851.literalEq3Score`,
  `Papers.arxiv_2402_18851.exists_literalEq3Score_integral_ne`,
  `Papers.arxiv_2402_18851.exists_misspecified_eHat_pos_drScore_not_integrable`
- `Papers.arxiv_2402_18851.ipwPolicyValue`, `Papers.arxiv_2402_18851.dmPolicyValue`,
  `Papers.arxiv_2402_18851.policyValue`, `Papers.arxiv_2402_18851.policyContrast`,
  `Papers.arxiv_2402_18851.prop_pi_obj_no_baseline`,
  `Papers.arxiv_2402_18851.prop_pi_obj_with_baseline`,
  `Papers.arxiv_2402_18851.policyContrast_bool_eq`

## Source correspondence

- Section 3.2 (`lines 317–385`): Assumption 1 (`\label{ass:conditional exchangeability}`,
  `IsCondExchangeable`), Assumption 2 (`\label{ass:positivity}`, `HasPositivity`), IPW/DM/DR
  estimators (`lines 331, 337, 343–345`), `\eqref{pi}` (`policyValue`), `\eqref{compare pi}`
  (`policyContrast`), `\eqref{strictly one treatment}` (`Optimization.IsSos1`), and Proposition 2
  (`\label{prop:pi obj}`, `\eqref{cate obj general}`, `\eqref{cate compare obj}`,
  `prop_pi_obj_no_baseline`, `prop_pi_obj_with_baseline`).
- Appendix B.3 (`lines 771–789`, `\eqref{proof-tau}`–`\eqref{proof-pi}`):
  `policyContrast_bool_eq`.

## Formalization Notes

- Section 3.2 (`line 343`, Eq. `(3)`): in the doubly robust arm score $\hat{\psi}_t(z_i)$, the
  leading regression term is printed as $\hat{\mu}_{s(X_i)}(X_i)$ instead of $\hat{\mu}_t(X_i)$
  and the residual indicator is printed as $\mathbb{1}(s_0(X_i) = t_i)$ instead of
  $\mathbb{1}(t = t_i)$ (with propensity/regression evaluated at $t_i$ rather than $t$). On the
  genuine probability space `(Bool, unifBool)` satisfying conditional exchangeability, positivity,
  exact nuisance regression, and exact propensity, `Papers.arxiv_2402_18851.literalEq3Score`
  fails to identify $\mathbb{E}[Y(\mathrm{true})]$
  (`Papers.arxiv_2402_18851.exists_literalEq3Score_integral_ne`), whereas
  `Papers.arxiv_2402_18851.drScore` matches the standard arm-indexed score
  $\hat{\mu}_t(x) + \frac{\mathbb{1}(t_i = t)}{\hat{e}_t(x)}(y_i - \hat{\mu}_t(x))$ required by
  `\eqref{pi}` and `\eqref{proof-pi}` and identifies $\mathbb{E}[Y(t)]$.
- Section 3.2 (`lines 323–345`, Assumption 2): while pointwise positivity `HasPositivity`
  ($\mathbb{P}(T = t \mid X) > 0$ a.s.) suffices for IPW (`integral_ipwArm_eq`) and the
  correctly-specified propensity arm of DR (`integral_drScore_eq_of_propensity`), a misspecified
  propensity estimator $\hat{e}_t$ that is merely strictly positive everywhere without a uniform
  lower bound $\delta \le |\hat{e}_t(X)|$ can render the DR score non-integrable even when
  $\hat{\mu}_t = \mathbb{E}[Y(t) \mid X]$ is exact and $Y(t)$ is bounded
  (`exists_misspecified_eHat_pos_drScore_not_integrable`), explaining why
  `integral_drScore_eq_of_outcome` assumes `δ ≤ |eHat t (X ω)|`.
-/

public section

namespace Papers.arxiv_2402_18851

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-! ### 1. Observational Potential Outcomes, Exchangeability, Positivity, and Identification -/

section CausalIdentification

/-- Observed outcome $Y_i = Y_i(T_i)$ under treatment assignment $T$. -/
def obsOutcome {Ω 𝒯 : Type*} (T : Ω → 𝒯) (Y : 𝒯 → Ω → ℝ) (ω : Ω) : ℝ :=
  Y (T ω) ω

/-- Definitional expansion of `obsOutcome`. -/
theorem obsOutcome_def {Ω 𝒯 : Type*} (T : Ω → 𝒯) (Y : 𝒯 → Ω → ℝ) :
    obsOutcome T Y = fun ω ↦ Y (T ω) ω := by rfl

/-- Pointwise evaluation of `obsOutcome`. -/
@[simp, grind =]
theorem obsOutcome_apply {Ω 𝒯 : Type*} (T : Ω → 𝒯) (Y : 𝒯 → Ω → ℝ) (ω : Ω) :
    obsOutcome T Y ω = Y (T ω) ω := by rfl

/-- For binary `Bool` treatments, `obsOutcome` coincides with
`ProbabilityTheory.realizedOutcome`. -/
theorem obsOutcome_bool_eq_realizedOutcome {Ω : Type*} (T : Ω → Bool) (Y : Bool → Ω → ℝ) :
    obsOutcome T Y = ProbabilityTheory.realizedOutcome T Y := by rfl

/-- Measurability of `obsOutcome T Y` for a finite treatment space `𝒯`. -/
theorem measurable_obsOutcome {Ω 𝒯 : Type*} [MeasurableSpace Ω] [Finite 𝒯]
    [MeasurableSpace 𝒯] [MeasurableSingletonClass 𝒯]
    {T : Ω → 𝒯} (hT : Measurable T) {Y : 𝒯 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) :
    Measurable (obsOutcome T Y) := by
  classical
  cases nonempty_fintype 𝒯
  have hsum : obsOutcome T Y =
      fun ω ↦ ∑ t' : 𝒯, {ω' | T ω' = t'}.indicator (Y t') ω := by
    ext ω; simp [obsOutcome_apply, Set.indicator_apply]
  rw [hsum]
  exact Finset.measurable_sum Finset.univ fun t' _ ↦
    (hY t').indicator (hT (measurableSet_singleton t'))

/-- Conditional exchangeability $Y(t) \perp\!\!\!\perp T \mid X$ for every treatment
$t \in \mathcal{T}$. -/
def IsCondExchangeable {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] (T : Ω → 𝒯) (Y : 𝒯 → Ω → ℝ) (X : Ω → 𝒳)
    (hX : Measurable X) (μ : Measure Ω) [IsFiniteMeasure μ] : Prop :=
  ∀ t : 𝒯, ProbabilityTheory.CondIndep
    (MeasurableSpace.comap X inferInstance)
    (MeasurableSpace.comap T inferInstance)
    (MeasurableSpace.comap (Y t) inferInstance)
    hX.comap_le μ

/-- Definitional equality for `IsCondExchangeable`. -/
theorem isCondExchangeable_def {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] (T : Ω → 𝒯) (Y : 𝒯 → Ω → ℝ) (X : Ω → 𝒳)
    (hX : Measurable X) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsCondExchangeable T Y X hX μ =
      (∀ t : 𝒯, ProbabilityTheory.CondIndep
        (MeasurableSpace.comap X inferInstance)
        (MeasurableSpace.comap T inferInstance)
        (MeasurableSpace.comap (Y t) inferInstance)
        hX.comap_le μ) := by rfl

/-- Characterization of `IsCondExchangeable`. -/
@[simp, grind =]
theorem isCondExchangeable_iff {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] (T : Ω → 𝒯) (Y : 𝒯 → Ω → ℝ) (X : Ω → 𝒳)
    (hX : Measurable X) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsCondExchangeable T Y X hX μ ↔
      ∀ t : 𝒯, ProbabilityTheory.CondIndep
        (MeasurableSpace.comap X inferInstance)
        (MeasurableSpace.comap T inferInstance)
        (MeasurableSpace.comap (Y t) inferInstance)
        hX.comap_le μ := Iff.rfl

/-- Joint conditional unconfoundedness `ProbabilityTheory.IsUnconfounded` of `(Y false, Y true)`
given `X` implies armwise conditional exchangeability `IsCondExchangeable` for `Bool`
treatments. -/
theorem IsCondExchangeable.of_isUnconfounded {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳]
    {T : Ω → Bool} {Y : Bool → Ω → ℝ} {X : Ω → 𝒳} {hX : Measurable X}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hUnc : ProbabilityTheory.IsUnconfounded T (Y false) (Y true)
      (MeasurableSpace.comap X inferInstance) hX.comap_le μ) :
    IsCondExchangeable T Y X hX μ := by
  intro t
  have hle : MeasurableSpace.comap (Y t) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω)) inferInstance := by
    cases t
    · change MeasurableSpace.comap (Prod.fst ∘ fun ω ↦ (Y false ω, Y true ω)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · change MeasurableSpace.comap (Prod.snd ∘ fun ω ↦ (Y false ω, Y true ω)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
  exact condIndep_of_condIndep_of_le_right (ProbabilityTheory.isUnconfounded_iff.mp hUnc) hle

/-- Conditional propensity score $\mathbb{P}(T = t \mid X)$ represented via conditional
expectation. -/
noncomputable def propensity {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (T : Ω → 𝒯) (X : Ω → 𝒳) (μ : Measure Ω) (t : 𝒯) : Ω → ℝ :=
  μ[{ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance]

/-- Definitional expansion of `propensity`. -/
theorem propensity_def {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (T : Ω → 𝒯) (X : Ω → 𝒳) (μ : Measure Ω) (t : 𝒯) :
    propensity T X μ t =
      μ[{ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X inferInstance] := by
  rfl

/-- `propensity T X μ t` is strongly measurable with respect to `MeasurableSpace.comap X`. -/
theorem stronglyMeasurable_propensity {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (T : Ω → 𝒯) (X : Ω → 𝒳) (μ : Measure Ω) (t : 𝒯) :
    StronglyMeasurable[MeasurableSpace.comap X inferInstance] (propensity T X μ t) :=
  stronglyMeasurable_condExp

/-- `propensity T X μ t` is measurable with respect to `MeasurableSpace.comap X`. -/
theorem measurable_propensity {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (T : Ω → 𝒯) (X : Ω → 𝒳) (μ : Measure Ω) (t : 𝒯) :
    Measurable[MeasurableSpace.comap X inferInstance] (propensity T X μ t) :=
  (stronglyMeasurable_propensity T X μ t).measurable

/-- For binary `Bool` treatments, `propensity T X μ true` coincides with
`ProbabilityTheory.propensityScore`. -/
theorem propensity_bool_true_eq_propensityScore {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (T : Ω → Bool) (X : Ω → 𝒳) (μ : Measure Ω) :
    propensity T X μ true =
      ProbabilityTheory.propensityScore T (MeasurableSpace.comap X inferInstance) μ := by rfl

/-- For binary `Bool` treatments, `propensity T X μ false` equals `1 - propensityScore` almost
everywhere. -/
theorem propensity_bool_false_ae_eq_one_sub_propensityScore {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Ω → Bool} (hT : Measurable T) {X : Ω → 𝒳} (hX : Measurable X) :
    propensity T X μ false =ᵐ[μ] fun ω ↦
      1 - ProbabilityTheory.propensityScore T (MeasurableSpace.comap X inferInstance) μ ω := by
  rw [propensity_def]
  exact ProbabilityTheory.condExp_indicator_false_ae_eq_one_sub_propensityScore hX.comap_le hT

/-- Strict positivity $\mathbb{P}(T = t \mid X) > 0$ almost surely for every treatment
$t \in \mathcal{T}$. -/
def HasPositivity {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (T : Ω → 𝒯) (X : Ω → 𝒳) (μ : Measure Ω) : Prop :=
  ∀ t : 𝒯, ∀ᵐ ω ∂μ, 0 < propensity T X μ t ω

/-- Definitional equality for `HasPositivity`. -/
theorem hasPositivity_def {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (T : Ω → 𝒯) (X : Ω → 𝒳) (μ : Measure Ω) :
    HasPositivity T X μ = (∀ t : 𝒯, ∀ᵐ ω ∂μ, 0 < propensity T X μ t ω) := by rfl

/-- Characterization of `HasPositivity`. -/
@[simp, grind =]
theorem hasPositivity_iff {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (T : Ω → 𝒯) (X : Ω → 𝒳) (μ : Measure Ω) :
    HasPositivity T X μ ↔ ∀ t : 𝒯, ∀ᵐ ω ∂μ, 0 < propensity T X μ t ω := Iff.rfl

private lemma condExp_indicator_mul_eq_mul {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] [MeasurableSingletonClass 𝒯]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {T : Ω → 𝒯} (hT : Measurable T)
    {Y : 𝒯 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hY_int : ∀ t, Integrable (Y t) μ)
    (hExch : IsCondExchangeable T Y X hX μ) (t : 𝒯) :
    μ[{ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ)) * Y t |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      propensity T X μ t * μ[Y t | MeasurableSpace.comap X inferInstance] := by
  let indT : Ω → ℝ := {ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ))
  have hindT_int : Integrable indT μ :=
    (integrable_const 1).indicator (hT (measurableSet_singleton t))
  have hindT_bd : ∀ᵐ ω ∂μ, ‖indT ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hprod_int : Integrable (indT * Y t) μ :=
    (hY_int t).bdd_mul hindT_int.aestronglyMeasurable hindT_bd
  have hYt_sm : StronglyMeasurable[MeasurableSpace.comap (Y t) inferInstance ⊔
      MeasurableSpace.comap X inferInstance] (Y t) :=
    ((comap_measurable (Y t)).mono
      (le_sup_left : MeasurableSpace.comap (Y t) inferInstance ≤
        MeasurableSpace.comap (Y t) inferInstance ⊔ MeasurableSpace.comap X inferInstance)
      le_rfl).stronglyMeasurable
  have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    (hY t).comap_le hX.comap_le hT.comap_le (hExch t).symm ⟨{t}, measurableSet_singleton t, rfl⟩
  have hmul_eq : indT * Y t = Y t * indT := mul_comm _ _
  have hmid : μ[indT * Y t | MeasurableSpace.comap (Y t) inferInstance ⊔
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] Y t * propensity T X μ t := by
    rw [hmul_eq]
    exact (condExp_mul_of_stronglyMeasurable_left hYt_sm (hmul_eq ▸ hprod_int) hindT_int).trans
      (EventuallyEq.mul EventuallyEq.rfl hproj)
  have heYt_int : Integrable (propensity T X μ t * Y t) μ :=
    (hY_int t).bdd_mul (stronglyMeasurable_condExp.mono hX.comap_le).aestronglyMeasurable
      (ae_bdd_norm_condExp_of_ae_bdd_norm hindT_bd)
  refine (condExp_condExp_of_le le_sup_right (sup_le (hY t).comap_le hX.comap_le)).symm.trans ?_
  refine (condExp_congr_ae (hmid.trans (EventuallyEq.of_eq (mul_comm _ _)))).trans ?_
  exact condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp heYt_int (hY_int t)

private lemma integrable_ipw_div {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] [MeasurableSingletonClass 𝒯] [DecidableEq 𝒯]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {T : Ω → 𝒯} (hT : Measurable T)
    {Y : 𝒯 → Ω → ℝ} (hY : ∀ s, Measurable (Y s)) (hY_int : ∀ s, Integrable (Y s) μ)
    (hExch : IsCondExchangeable T Y X hX μ) (hPos : HasPositivity T X μ)
    (t : 𝒯) {e : Ω → ℝ} (he_eq : e =ᵐ[μ] propensity T X μ t) :
    Integrable (fun ω ↦ (if T ω = t then (1 : ℝ) else 0) / e ω * Y t ω) μ := by
  let p : Ω → ℝ := propensity T X μ t
  have hp_meas_X : Measurable[MeasurableSpace.comap X inferInstance] p :=
    measurable_propensity T X μ t
  have hp_meas : Measurable p := hp_meas_X.mono hX.comap_le le_rfl
  let indT : Ω → ℝ := {ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ))
  have hindT_meas : Measurable indT :=
    measurable_const.indicator (hT (measurableSet_singleton t))
  have hindT_int : Integrable indT μ :=
    (integrable_const 1).indicator (hT (measurableSet_singleton t))
  have hindT_bd : ∀ᵐ ω ∂μ, ‖indT ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  let f₀ : Ω → ℝ := fun ω ↦ (p ω)⁻¹ * (indT ω * Y t ω)
  have hae : f₀ =ᵐ[μ] fun ω ↦ (if T ω = t then (1 : ℝ) else 0) / e ω * Y t ω := by
    filter_upwards [he_eq] with ω hω
    by_cases h : T ω = t <;> simp [f₀, indT, p, h, hω, div_eq_inv_mul]
  refine Integrable.congr ?_ hae
  have hf₀_meas : Measurable f₀ := hp_meas.inv.mul (hindT_meas.mul (hY t))
  refine ⟨hf₀_meas.aestronglyMeasurable, ?_⟩
  let absY : 𝒯 → Ω → ℝ := fun s ω ↦ |Y s ω|
  have habsY_meas : ∀ s, Measurable (absY s) := fun s ↦ continuous_abs.measurable.comp (hY s)
  have habsY_int : ∀ s, Integrable (absY s) μ := fun s ↦ (hY_int s).abs
  have hExch_abs : IsCondExchangeable T absY X hX μ := by
    intro s
    have hle : MeasurableSpace.comap (absY s) inferInstance ≤
        MeasurableSpace.comap (Y s) inferInstance := by
      change MeasurableSpace.comap (abs ∘ Y s) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono continuous_abs.measurable.comap_le
    exact condIndep_of_condIndep_of_le_right (hExch s) hle
  let E : ℕ → Set Ω := fun k ↦ {ω | ((k : ℝ) + 1)⁻¹ ≤ p ω}
  have hE_meas_X : ∀ k, MeasurableSet[MeasurableSpace.comap X inferInstance] (E k) := fun k ↦
    measurableSet_Ici.preimage hp_meas_X
  let w : ℕ → Ω → ℝ := fun k ↦ (E k).indicator p⁻¹
  have hw_sm_X : ∀ k, StronglyMeasurable[MeasurableSpace.comap X inferInstance] (w k) := fun k ↦
    (hp_meas_X.inv.indicator (hE_meas_X k)).stronglyMeasurable
  have hw_nonneg : ∀ k ω, 0 ≤ w k ω := fun k ω ↦ by
    by_cases h : ω ∈ E k
    · simp only [w, Set.indicator_of_mem h, Pi.inv_apply]
      exact inv_nonneg.mpr ((by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹).le.trans h)
    · simp [w, h]
  have hw_le_bd : ∀ k ω, w k ω ≤ (k : ℝ) + 1 := fun k ω ↦ by
    by_cases h : ω ∈ E k
    · simp only [w, Set.indicator_of_mem h, Pi.inv_apply]
      exact (inv_anti₀ (by positivity) h).trans_eq (inv_inv _)
    · simp only [w, Set.indicator_of_notMem h]
      positivity
  have hind_absY_int : Integrable (indT * absY t) μ :=
    (habsY_int t).bdd_mul hindT_int.aestronglyMeasurable hindT_bd
  have hw_prod_int : ∀ k, Integrable (w k * (indT * absY t)) μ := fun k ↦
    hind_absY_int.bdd_mul ((hw_sm_X k).mono hX.comap_le).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg k ω)]; exact hw_le_bd k ω)
  have hce_absY_nonneg : 0 ≤ᵐ[μ] μ[absY t | MeasurableSpace.comap X inferInstance] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ abs_nonneg _)
  have hint_le : ∀ k, ∫ ω, (w k * (indT * absY t)) ω ∂μ ≤ ∫ ω, absY t ω ∂μ := by
    intro k
    have hce_eq : μ[w k * (indT * absY t) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        w k * (p * μ[absY t | MeasurableSpace.comap X inferInstance]) :=
      (condExp_mul_of_stronglyMeasurable_left (hw_sm_X k) (hw_prod_int k) hind_absY_int).trans <|
        EventuallyEq.mul EventuallyEq.rfl
          (condExp_indicator_mul_eq_mul hX hT habsY_meas habsY_int hExch_abs t)
    have hce_le : μ[w k * (indT * absY t) | MeasurableSpace.comap X inferInstance] ≤ᵐ[μ]
        μ[absY t | MeasurableSpace.comap X inferInstance] := by
      filter_upwards [hce_eq, hce_absY_nonneg] with ω hω hnn
      simp only [Pi.mul_apply] at hω
      rw [hω, ← mul_assoc]
      have hwp_le : w k ω * p ω ≤ 1 := by
        by_cases h : ω ∈ E k
        · have hp_ne : p ω ≠ 0 := ((by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹).trans_le h).ne'
          simp [w, h, inv_mul_cancel₀ hp_ne]
        · simp [w, h]
      exact mul_le_of_le_one_left hnn hwp_le
    calc ∫ ω, (w k * (indT * absY t)) ω ∂μ
        = ∫ ω, μ[w k * (indT * absY t) | MeasurableSpace.comap X inferInstance] ω ∂μ :=
          (integral_condExp hX.comap_le).symm
      _ ≤ ∫ ω, μ[absY t | MeasurableSpace.comap X inferInstance] ω ∂μ :=
          integral_mono_ae integrable_condExp integrable_condExp hce_le
      _ = ∫ ω, absY t ω ∂μ := integral_condExp hX.comap_le
  let F : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (w k ω * (indT ω * absY t ω))
  have hF_meas : ∀ k, Measurable (F k) := fun k ↦
    (((hp_meas.inv.indicator (hX.comap_le _ (hE_meas_X k))).mul
      (hindT_meas.mul (habsY_meas t)))).ennreal_ofReal
  have hF_mono : Monotone F := by
    intro k m hkm ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ?_)
    · by_cases hk : ω ∈ E k
      · have hm : ω ∈ E m := by
          have hk' : ((m : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (add_le_add (Nat.cast_le.mpr hkm) le_rfl)
          exact hk'.trans hk
        simp [w, hk, hm]
      · simp only [w, Set.indicator_of_notMem hk]
        exact hw_nonneg m ω
    · refine mul_nonneg ?_ (abs_nonneg _)
      by_cases h : T ω = t <;> simp [indT, h]
  have hF_sup_ae : (fun ω ↦ ‖f₀ ω‖ₑ) =ᵐ[μ] fun ω ↦ ⨆ k, F k ω := by
    filter_upwards [hPos t] with ω hpos
    have hnorm : ‖f₀ ω‖ₑ = ENNReal.ofReal ((p ω)⁻¹ * (indT ω * absY t ω)) := by
      have hp_inv_nn : 0 ≤ (p ω)⁻¹ := inv_nonneg.mpr hpos.le
      have hind_nn : 0 ≤ indT ω := by by_cases h : T ω = t <;> simp [indT, h]
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg hp_inv_nn,
        abs_of_nonneg hind_nn]
    rw [hnorm]
    refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      have hkE : ω ∈ E k := show ((k : ℝ) + 1)⁻¹ ≤ p ω by simpa only [one_div] using hk.le
      refine le_iSup_of_le k ?_
      dsimp only [F]
      simp [w, hkE]
    · by_cases hk : ω ∈ E k
      · dsimp only [F]; simp [w, hk]
      · dsimp only [F]; simp [w, hk]
  have hlint_sup : ∫⁻ ω, ‖f₀ ω‖ₑ ∂μ ≤ ENNReal.ofReal (∫ ω, absY t ω ∂μ) := by
    rw [lintegral_congr_ae hF_sup_ae, lintegral_iSup hF_meas hF_mono]
    refine iSup_le fun k ↦ ?_
    have hF_nn : 0 ≤ᵐ[μ] fun ω ↦ (w k * (indT * absY t)) ω :=
      Eventually.of_forall fun ω ↦ mul_nonneg (hw_nonneg k ω) <|
        mul_nonneg (by by_cases h : T ω = t <;> simp [indT, h]) (abs_nonneg _)
    change ∫⁻ ω, ENNReal.ofReal ((w k * (indT * absY t)) ω) ∂μ ≤ ENNReal.ofReal (∫ ω, absY t ω ∂μ)
    rw [← ofReal_integral_eq_lintegral_ofReal (hw_prod_int k) hF_nn]
    exact ENNReal.ofReal_le_ofReal (hint_le k)
  exact hlint_sup.trans_lt ENNReal.ofReal_lt_top

/-- Conditional regression identification under `IsCondExchangeable` and `HasPositivity`:
for any `X`-measurable regression `μHat` satisfying
`propensity T X μ t * μHat =ᵐ[μ] μ[{ω | T ω = t}.indicator (obsOutcome T Y) | comap X]`,
we have `μHat =ᵐ[μ] μ[Y t | comap X]`. -/
theorem ae_eq_condExp_of_isCondExchangeable {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] [MeasurableSingletonClass 𝒯]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {T : Ω → 𝒯} (hT : Measurable T)
    {Y : 𝒯 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hY_int : ∀ t, Integrable (Y t) μ)
    (hExch : IsCondExchangeable T Y X hX μ) (hPos : HasPositivity T X μ)
    (t : 𝒯) {μHat : Ω → ℝ}
    (hReg : propensity T X μ t * μHat =ᵐ[μ]
      μ[{ω | T ω = t}.indicator (obsOutcome T Y) | MeasurableSpace.comap X inferInstance]) :
    μHat =ᵐ[μ] μ[Y t | MeasurableSpace.comap X inferInstance] := by
  have hind_obs : {ω | T ω = t}.indicator (obsOutcome T Y) =
      {ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ)) * Y t := by
    ext ω; by_cases h : T ω = t <;> simp [h]
  have hcond_eq := condExp_indicator_mul_eq_mul hX hT hY hY_int hExch t
  rw [← hind_obs] at hcond_eq
  filter_upwards [hPos t, hReg.trans hcond_eq] with ω hpos hω
  simp only [Pi.mul_apply] at hω
  exact mul_left_cancel₀ hpos.ne' hω

/-- Unbiasedness of the Inverse Propensity Weighting (IPW) arm estimator under conditional
exchangeability and pointwise positivity (`HasPositivity T X μ`). -/
theorem integral_ipwArm_eq {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒯] [MeasurableSingletonClass 𝒯] [DecidableEq 𝒯]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {T : Ω → 𝒯} (hT : Measurable T)
    {Y : 𝒯 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hY_int : ∀ t, Integrable (Y t) μ)
    (hExch : IsCondExchangeable T Y X hX μ) (hPos : HasPositivity T X μ) (t : 𝒯) :
    ∫ ω, (if T ω = t then (1 : ℝ) else 0) / propensity T X μ t ω * obsOutcome T Y ω ∂μ =
      ∫ ω, Y t ω ∂μ := by
  have he_inv_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (propensity T X μ t)⁻¹ :=
    (stronglyMeasurable_propensity T X μ t).measurable.inv.stronglyMeasurable
  have he_pos : ∀ᵐ ω ∂μ, 0 < propensity T X μ t ω := hPos t
  have hind_eq : (fun ω ↦ (if T ω = t then (1 : ℝ) else 0) /
      propensity T X μ t ω * obsOutcome T Y ω) =
      (propensity T X μ t)⁻¹ * ({ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ)) * Y t) := by
    ext ω
    simp only [Pi.mul_apply, Pi.inv_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      obsOutcome_apply, div_eq_inv_mul]
    split_ifs with h <;> [rw [h]; skip] <;> ring
  have hprod_int : Integrable ({ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ)) * Y t) μ :=
    ((hY_int t).indicator (hT (measurableSet_singleton t))).congr <|
      Eventually.of_forall fun ω ↦ by by_cases h : T ω = t <;> simp [h]
  have hquot_int : Integrable
      ((propensity T X μ t)⁻¹ * ({ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ)) * Y t)) μ :=
    (integrable_ipw_div hX hT hY hY_int hExch hPos t EventuallyEq.rfl).congr <|
      Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, Pi.inv_apply, Set.indicator_apply, Set.mem_ofPred_eq,
          div_eq_inv_mul]
        by_cases h : T ω = t <;> simp [h]
  have hcond : μ[(propensity T X μ t)⁻¹ *
      ({ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ)) * Y t) |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      μ[Y t | MeasurableSpace.comap X inferInstance] := by
    refine (condExp_mul_of_stronglyMeasurable_left he_inv_sm hquot_int hprod_int).trans ?_
    filter_upwards [condExp_indicator_mul_eq_mul hX hT hY hY_int hExch t, he_pos] with ω hω hpos
    simp only [Pi.mul_apply, Pi.inv_apply] at hω ⊢
    rw [hω, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [hind_eq, ← integral_condExp hX.comap_le, integral_congr_ae hcond,
    integral_condExp hX.comap_le]

/-- Unbiasedness of the Direct Method (DM) arm estimator when `μHat` matches the conditional
expectation `μ[Y t | comap X]` almost surely. -/
theorem integral_dmArm_eq {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : 𝒯 → Ω → ℝ}
    (t : 𝒯) {μHat : Ω → ℝ}
    (hReg : μHat =ᵐ[μ] μ[Y t | MeasurableSpace.comap X inferInstance]) :
    ∫ ω, μHat ω ∂μ = ∫ ω, Y t ω ∂μ := by
  rw [integral_congr_ae hReg, integral_condExp hX.comap_le]

end CausalIdentification

/-! ### 2. Empirical Estimators, Doubly Robust Score, and Linear Prescription Objectives -/

section PrescriptionObjectives

/-- Doubly robust counterfactual score $\hat{\psi}_t(z)$ for arm $t \in \mathcal{T}$ on a
canonical observation tuple $z = (x, t_{\mathrm{obs}}, y) \in \mathcal{X} \times \mathcal{T}
\times \mathbb{R}$:
$\hat{\mu}_t(x) + \frac{\mathbb{1}(t_{\mathrm{obs}} = t)}{\hat{e}_t(x)} (y - \hat{\mu}_t(x))$. -/
noncomputable def drScore {𝒳 𝒯 : Type*} [DecidableEq 𝒯]
    (μHat eHat : 𝒯 → 𝒳 → ℝ) (z : 𝒳 × 𝒯 × ℝ) (t : 𝒯) : ℝ :=
  μHat t z.1 + (if z.2.1 = t then (1 : ℝ) else 0) / eHat t z.1 * (z.2.2 - μHat t z.1)

/-- Definitional expansion of `drScore`. -/
theorem drScore_def {𝒳 𝒯 : Type*} [DecidableEq 𝒯] (μHat eHat : 𝒯 → 𝒳 → ℝ) :
    drScore μHat eHat = fun z t ↦
      μHat t z.1 + (if z.2.1 = t then (1 : ℝ) else 0) / eHat t z.1 * (z.2.2 - μHat t z.1) := by
  rfl

/-- Pointwise evaluation of `drScore`. -/
@[simp, grind =]
theorem drScore_apply {𝒳 𝒯 : Type*} [DecidableEq 𝒯]
    (μHat eHat : 𝒯 → 𝒳 → ℝ) (z : 𝒳 × 𝒯 × ℝ) (t : 𝒯) :
    drScore μHat eHat z t =
      μHat t z.1 + (if z.2.1 = t then (1 : ℝ) else 0) / eHat t z.1 * (z.2.2 - μHat t z.1) := by
  rfl

/-- Continuity of `z ↦ drScore μHat eHat z t` on a subset `Z ⊆ 𝒳 × 𝒯 × ℝ` whose covariate
projections map into `S ⊆ 𝒳`, assuming discrete topology on `𝒯`, continuity of `μHat t` and
`eHat t` on `S`, and nonvanishing propensity `eHat t x ≠ 0` on `S`. -/
theorem continuousOn_drScore {𝒳 𝒯 : Type*} [TopologicalSpace 𝒳] [TopologicalSpace 𝒯]
    [DiscreteTopology 𝒯] [DecidableEq 𝒯]
    {μHat eHat : 𝒯 → 𝒳 → ℝ} (t : 𝒯) {S : Set 𝒳} {Z : Set (𝒳 × 𝒯 × ℝ)}
    (hZ : Set.MapsTo Prod.fst Z S)
    (hμ : ContinuousOn (μHat t) S) (he : ContinuousOn (eHat t) S)
    (hne : ∀ x ∈ S, eHat t x ≠ 0) :
    ContinuousOn (fun z : 𝒳 × 𝒯 × ℝ ↦ drScore μHat eHat z t) Z := by
  have hμz : ContinuousOn (fun z : 𝒳 × 𝒯 × ℝ ↦ μHat t z.1) Z :=
    hμ.comp continuous_fst.continuousOn hZ
  have hez : ContinuousOn (fun z : 𝒳 × 𝒯 × ℝ ↦ eHat t z.1) Z :=
    he.comp continuous_fst.continuousOn hZ
  have hind_disc : Continuous (fun t' : 𝒯 ↦ if t' = t then (1 : ℝ) else 0) :=
    continuous_of_discreteTopology
  have hind : Continuous (fun z : 𝒳 × 𝒯 × ℝ ↦ if z.2.1 = t then (1 : ℝ) else 0) :=
    hind_disc.comp (continuous_fst.comp continuous_snd)
  have hres : ContinuousOn (fun z : 𝒳 × 𝒯 × ℝ ↦ z.2.2 - μHat t z.1) Z :=
    (continuous_snd.comp continuous_snd).continuousOn.sub hμz
  have hdiv : ContinuousOn
      (fun z : 𝒳 × 𝒯 × ℝ ↦ (if z.2.1 = t then (1 : ℝ) else 0) / eHat t z.1) Z :=
    hind.continuousOn.div hez fun z hz ↦ hne z.1 (hZ hz)
  exact (hμz.add (hdiv.mul hres)).congr fun z _ ↦ by simp [drScore_apply]

/-- Global continuity of `z ↦ drScore μHat eHat z t` on `𝒳 × 𝒯 × ℝ` when `𝒯` has the discrete
topology, `μHat t` and `eHat t` are continuous, and `eHat t` is nowhere zero. -/
theorem continuous_drScore {𝒳 𝒯 : Type*} [TopologicalSpace 𝒳] [TopologicalSpace 𝒯]
    [DiscreteTopology 𝒯] [DecidableEq 𝒯]
    {μHat eHat : 𝒯 → 𝒳 → ℝ} (t : 𝒯)
    (hμ : Continuous (μHat t)) (he : Continuous (eHat t)) (hne : ∀ x, eHat t x ≠ 0) :
    Continuous (fun z : 𝒳 × 𝒯 × ℝ ↦ drScore μHat eHat z t) :=
  continuousOn_univ.mp <|
    continuousOn_drScore t (Set.mapsTo_univ _ _) hμ.continuousOn he.continuousOn
      fun x _ ↦ hne x

/-- Double robustness (propensity arm): if the propensity model $\hat{e}_t(X)$ equals the
true propensity $\mathbb{P}(T = t \mid X)$ almost surely under pointwise positivity
`HasPositivity T X μ`, then $\mathbb{E}[\hat{\psi}_t(Z)] = \mathbb{E}[Y(t)]$ for any measurable
outcome model $\hat{\mu}_t(X)$ satisfying integrability. -/
theorem integral_drScore_eq_of_propensity {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    [MeasurableSingletonClass 𝒯] [DecidableEq 𝒯] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {T : Ω → 𝒯} (hT : Measurable T)
    {Y : 𝒯 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hY_int : ∀ t, Integrable (Y t) μ)
    (hExch : IsCondExchangeable T Y X hX μ) (hPos : HasPositivity T X μ) (t : 𝒯)
    {μHat eHat : 𝒯 → 𝒳 → ℝ}
    (hμ_meas : Measurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ μHat t (X ω)))
    (hμ_int : Integrable (fun ω ↦ μHat t (X ω)) μ)
    (he_eq : (fun ω ↦ eHat t (X ω)) =ᵐ[μ] propensity T X μ t) :
    ∫ ω, drScore μHat eHat (X ω, T ω, obsOutcome T Y ω) t ∂μ = ∫ ω, Y t ω ∂μ := by
  have hμ_ambient : Measurable (fun ω ↦ μHat t (X ω)) := hμ_meas.mono hX.comap_le le_rfl
  have h_ipw_y : ∫ ω, (if T ω = t then (1 : ℝ) else 0) / eHat t (X ω) * obsOutcome T Y ω ∂μ =
      ∫ ω, Y t ω ∂μ := by
    have hae : (fun ω ↦ (if T ω = t then (1 : ℝ) else 0) / eHat t (X ω) * obsOutcome T Y ω) =ᵐ[μ]
        (fun ω ↦ (if T ω = t then (1 : ℝ) else 0) / propensity T X μ t ω * obsOutcome T Y ω) :=
      he_eq.mono fun ω hω ↦ by simp only [hω]
    rw [integral_congr_ae hae]
    exact integral_ipwArm_eq hX hT hY hY_int hExch hPos t
  have h_ipw_mu : ∫ ω, (if T ω = t then (1 : ℝ) else 0) / eHat t (X ω) * μHat t (X ω) ∂μ =
      ∫ ω, μHat t (X ω) ∂μ := by
    let constY : 𝒯 → Ω → ℝ := fun _ ω ↦ μHat t (X ω)
    have hExch_const : IsCondExchangeable T constY X hX μ := fun _ ↦
      condIndepFun_of_measurable_right hT hμ_meas
    have hae : (fun ω ↦ (if T ω = t then (1 : ℝ) else 0) / eHat t (X ω) * μHat t (X ω)) =ᵐ[μ]
        (fun ω ↦ (if T ω = t then (1 : ℝ) else 0) / propensity T X μ t ω *
          obsOutcome T constY ω) :=
      he_eq.mono fun ω hω ↦ by simp only [constY, obsOutcome_apply, hω]
    rw [integral_congr_ae hae]
    exact integral_ipwArm_eq hX hT (fun _ ↦ hμ_ambient) (fun _ ↦ hμ_int) hExch_const hPos t
  have hipw_y_int : Integrable
      (fun ω ↦ (if T ω = t then (1 : ℝ) else 0) / eHat t (X ω) * obsOutcome T Y ω) μ :=
    (integrable_ipw_div hX hT hY hY_int hExch hPos t he_eq).congr <|
      Eventually.of_forall fun ω ↦ by by_cases h : T ω = t <;> simp [h]
  have hipw_mu_int : Integrable
      (fun ω ↦ (if T ω = t then (1 : ℝ) else 0) / eHat t (X ω) * μHat t (X ω)) μ :=
    integrable_ipw_div hX hT (fun _ ↦ hμ_ambient) (fun _ ↦ hμ_int)
      (fun _ ↦ condIndepFun_of_measurable_right hT hμ_meas) hPos t he_eq
  let diff : Ω → ℝ := fun ω ↦
    (if T ω = t then (1 : ℝ) else 0) / eHat t (X ω) * obsOutcome T Y ω -
      (if T ω = t then (1 : ℝ) else 0) / eHat t (X ω) * μHat t (X ω)
  have hdiff_int : Integrable diff μ := hipw_y_int.sub hipw_mu_int
  have hdiff_int_eq : ∫ ω, diff ω ∂μ = ∫ ω, Y t ω ∂μ - ∫ ω, μHat t (X ω) ∂μ := by
    rw [integral_sub hipw_y_int hipw_mu_int, h_ipw_y, h_ipw_mu]
  have hdecomp : ∀ ω, drScore μHat eHat (X ω, T ω, obsOutcome T Y ω) t =
      μHat t (X ω) + diff ω := fun ω ↦ by simp only [drScore_apply, diff]; ring
  rw [integral_congr_ae (Eventually.of_forall hdecomp), integral_add hμ_int hdiff_int, hdiff_int_eq]
  ring

/-- Double robustness (outcome arm): if the outcome regression model $\hat{\mu}_t(X)$
matches $\mathbb{E}[Y(t) \mid X]$ almost surely and the propensity model $\hat{e}_t(X)$ is
`comap X`-measurable and bounded away from $0$ (`δ ≤ |eHat t (X ω)|`), then
$\mathbb{E}[\hat{\psi}_t(Z)] = \mathbb{E}[Y(t)]$. -/
theorem integral_drScore_eq_of_outcome {Ω 𝒳 𝒯 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒯]
    [MeasurableSingletonClass 𝒯] [DecidableEq 𝒯] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {T : Ω → 𝒯} (hT : Measurable T)
    {Y : 𝒯 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) (hY_int : ∀ t, Integrable (Y t) μ)
    (hExch : IsCondExchangeable T Y X hX μ) (t : 𝒯)
    {μHat eHat : 𝒯 → 𝒳 → ℝ}
    (hμ_meas : Measurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ μHat t (X ω)))
    (hμ_int : Integrable (fun ω ↦ μHat t (X ω)) μ)
    (hμ_eq : (fun ω ↦ μHat t (X ω)) =ᵐ[μ]
      μ[Y t | MeasurableSpace.comap X inferInstance])
    (he_meas : Measurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ eHat t (X ω)))
    {δ : ℝ} (hδ : 0 < δ) (he_bd : ∀ᵐ ω ∂μ, δ ≤ |eHat t (X ω)|) :
    ∫ ω, drScore μHat eHat (X ω, T ω, obsOutcome T Y ω) t ∂μ = ∫ ω, Y t ω ∂μ := by
  let indT : Ω → ℝ := {ω | T ω = t}.indicator (fun _ ↦ (1 : ℝ))
  let w : Ω → ℝ := fun ω ↦ (eHat t (X ω))⁻¹
  have hw_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] w :=
    (measurable_inv.comp he_meas).stronglyMeasurable
  have hw_bd : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ δ⁻¹ :=
    he_bd.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hδ hω
  have hindT_int : Integrable indT μ :=
    (integrable_const 1).indicator (hT (measurableSet_singleton t))
  have hindT_bd : ∀ᵐ ω ∂μ, ‖indT ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have h_y_prod_int : Integrable (indT * Y t) μ :=
    (hY_int t).bdd_mul hindT_int.aestronglyMeasurable hindT_bd
  have h_w_y_int : Integrable (w * (indT * Y t)) μ :=
    h_y_prod_int.bdd_mul (hw_sm.mono hX.comap_le).aestronglyMeasurable hw_bd
  have h_w_mu_int : Integrable (w * (indT * fun ω ↦ μHat t (X ω))) μ :=
    (hμ_int.bdd_mul hindT_int.aestronglyMeasurable hindT_bd).bdd_mul
      (hw_sm.mono hX.comap_le).aestronglyMeasurable hw_bd
  have h_ce_y : μ[w * (indT * Y t) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      w * (propensity T X μ t * μ[Y t | MeasurableSpace.comap X inferInstance]) :=
    (condExp_mul_of_stronglyMeasurable_left hw_sm h_w_y_int h_y_prod_int).trans <|
      EventuallyEq.mul EventuallyEq.rfl (condExp_indicator_mul_eq_mul hX hT hY hY_int hExch t)
  have h_ce_mu : μ[w * (indT * fun ω ↦ μHat t (X ω)) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      w * (propensity T X μ t * fun ω ↦ μHat t (X ω)) := by
    have hmul_eq : w * (indT * fun ω ↦ μHat t (X ω)) =
        (w * fun ω ↦ μHat t (X ω)) * indT := by ext ω; simp only [Pi.mul_apply]; ring
    rw [hmul_eq]
    refine (condExp_mul_of_stronglyMeasurable_left (hw_sm.mul hμ_meas.stronglyMeasurable)
      (hmul_eq ▸ h_w_mu_int) hindT_int).trans ?_
    exact Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply, propensity, indT]; ring
  have h_int_eq : ∫ ω, (w * (indT * Y t)) ω ∂μ =
      ∫ ω, (w * (indT * fun ω ↦ μHat t (X ω))) ω ∂μ := by
    rw [← integral_condExp hX.comap_le (f := w * (indT * Y t)),
      ← integral_condExp hX.comap_le (f := w * (indT * fun ω ↦ μHat t (X ω)))]
    refine integral_congr_ae (h_ce_y.trans (EventuallyEq.trans ?_ h_ce_mu.symm))
    filter_upwards [hμ_eq] with ω hω
    simp only [Pi.mul_apply]; rw [hω]
  let diff : Ω → ℝ := fun ω ↦ (w * (indT * Y t)) ω - (w * (indT * fun ω' ↦ μHat t (X ω'))) ω
  have hdiff_zero : ∫ ω, diff ω ∂μ = 0 := by
    rw [integral_sub h_w_y_int h_w_mu_int, h_int_eq, sub_self]
  have hdecomp : ∀ ω, drScore μHat eHat (X ω, T ω, obsOutcome T Y ω) t =
      μHat t (X ω) + diff ω := fun ω ↦ by
    simp only [drScore_apply, diff, Pi.mul_apply, w, indT, Set.indicator_apply,
      Set.mem_ofPred_eq, obsOutcome_apply, div_eq_inv_mul]
    by_cases h : T ω = t <;> simp [h]; ring
  have hdiff_int : Integrable diff μ := h_w_y_int.sub h_w_mu_int
  rw [integral_congr_ae (Eventually.of_forall hdecomp),
    integral_add hμ_int hdiff_int, hdiff_zero, add_zero]
  exact integral_dmArm_eq hX t hμ_eq

/-- Policy-substituted variant of the doubly robust score using policies `s, s₀ : 𝒳 → 𝒯`:
$\hat{\mu}_{s(x)}(x) + \frac{\mathbb{1}(s_0(x) = t_{\mathrm{obs}})}{\hat{e}_{t_{\mathrm{obs}}}(x)}
(y - \hat{\mu}_{t_{\mathrm{obs}}}(x))$. -/
noncomputable def literalEq3Score {𝒳 𝒯 : Type*} [DecidableEq 𝒯]
    (μHat eHat : 𝒯 → 𝒳 → ℝ) (s s₀ : 𝒳 → 𝒯) (z : 𝒳 × 𝒯 × ℝ) : ℝ :=
  μHat (s z.1) z.1 +
    (if s₀ z.1 = z.2.1 then (1 : ℝ) else 0) / eHat z.2.1 z.1 * (z.2.2 - μHat z.2.1 z.1)

/-- Definitional expansion of `literalEq3Score`. -/
theorem literalEq3Score_def {𝒳 𝒯 : Type*} [DecidableEq 𝒯]
    (μHat eHat : 𝒯 → 𝒳 → ℝ) (s s₀ : 𝒳 → 𝒯) :
    literalEq3Score μHat eHat s s₀ = fun z ↦
      μHat (s z.1) z.1 +
        (if s₀ z.1 = z.2.1 then (1 : ℝ) else 0) / eHat z.2.1 z.1 * (z.2.2 - μHat z.2.1 z.1) := by
  rfl

/-- Pointwise evaluation of `literalEq3Score`. -/
@[simp, grind =]
theorem literalEq3Score_apply {𝒳 𝒯 : Type*} [DecidableEq 𝒯]
    (μHat eHat : 𝒯 → 𝒳 → ℝ) (s s₀ : 𝒳 → 𝒯) (z : 𝒳 × 𝒯 × ℝ) :
    literalEq3Score μHat eHat s s₀ z =
      μHat (s z.1) z.1 +
        (if s₀ z.1 = z.2.1 then (1 : ℝ) else 0) / eHat z.2.1 z.1 * (z.2.2 - μHat z.2.1 z.1) := by
  rfl

private noncomputable def unifBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private instance instIsProbabilityMeasureUnifBool : IsProbabilityMeasure unifBool := by
  constructor
  simp [unifBool, ENNReal.inv_two_add_inv_two]

private lemma unifBool_singleton (b : Bool) : unifBool {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [unifBool]

private lemma integral_unifBool (f : Bool → ℝ) :
    ∫ b, f b ∂unifBool = (f false + f true) / 2 := by
  rw [integral_fintype (f := f) Integrable.of_finite, Fintype.sum_bool]
  simp only [measureReal_def, unifBool_singleton, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Counterexample showing that `literalEq3Score` fails to identify $\mathbb{E}[Y(\mathrm{true})]$
on a genuine probability space satisfying conditional exchangeability, positivity, exact conditional
outcome regression, and exact propensity, whereas `drScore` identifies
$\mathbb{E}[Y(\mathrm{true})]$ unbiasedly. -/
theorem exists_literalEq3Score_integral_ne :
    ∃ (Ω 𝒳 : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (_ : MeasurableSpace 𝒳) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → 𝒳) (hX : Measurable X) (T : Ω → Bool) (Y : Bool → Ω → ℝ)
      (μHat eHat : Bool → 𝒳 → ℝ) (s s₀ : 𝒳 → Bool),
      Measurable T ∧ (∀ t, Measurable (Y t)) ∧ (∀ t, Integrable (Y t) μ) ∧
      IsCondExchangeable T Y X hX μ ∧ HasPositivity T X μ ∧
      (∀ t, (fun ω ↦ μHat t (X ω)) =ᵐ[μ]
        μ[Y t | MeasurableSpace.comap X inferInstance]) ∧
      (∀ t, (fun ω ↦ eHat t (X ω)) =ᵐ[μ] propensity T X μ t) ∧
      (∀ t ω, (1 / 2 : ℝ) ≤ eHat t (X ω)) ∧
      ∫ ω, literalEq3Score μHat eHat s s₀ (X ω, T ω, obsOutcome T Y ω) ∂μ ≠
        ∫ ω, Y true ω ∂μ ∧
      ∫ ω, drScore μHat eHat (X ω, T ω, obsOutcome T Y ω) true ∂μ =
        ∫ ω, Y true ω ∂μ := by
  let X : Bool → Unit := fun _ ↦ ()
  let hX : Measurable X := measurable_const
  let T : Bool → Bool := id
  let Y : Bool → Bool → ℝ := fun t _ ↦ if t then 2 else 0
  let μHat : Bool → Unit → ℝ := fun t _ ↦ if t then 2 else 0
  let eHat : Bool → Unit → ℝ := fun _ _ ↦ 1 / 2
  let s : Unit → Bool := fun _ ↦ false
  let s₀ : Unit → Bool := fun _ ↦ false
  have hcomap : MeasurableSpace.comap X inferInstance = (⊥ : MeasurableSpace Bool) := by
    rw [eq_bot_iff]
    rintro S ⟨U, _, rfl⟩
    by_cases hU : () ∈ U
    · have hEq : X ⁻¹' U = Set.univ := by ext b; simp [X, hU]
      rw [hEq]; exact @MeasurableSet.univ Bool ⊥
    · have hEq : X ⁻¹' U = ∅ := by ext b; simp [X, hU]
      rw [hEq]; exact @MeasurableSet.empty Bool ⊥
  have hT : Measurable T := measurable_id
  have hExch : IsCondExchangeable T Y X hX unifBool := fun t ↦
    condIndepFun_of_measurable_right hT
      (measurable_const : Measurable[MeasurableSpace.comap X inferInstance] (Y t))
  have he_eq : ∀ t, (fun ω ↦ eHat t (X ω)) =ᵐ[unifBool] propensity T X unifBool t := by
    intro t
    rw [propensity_def, hcomap, condExp_bot]
    refine EventuallyEq.of_eq (funext fun _ ↦ ?_)
    simp only [integral_unifBool, Set.indicator_apply, Set.mem_ofPred_eq, T, id_eq, eHat]
    cases t <;> norm_num
  have hPos : HasPositivity T X unifBool := fun t ↦ by
    filter_upwards [(he_eq t).symm] with ω hω; rw [hω]; norm_num [eHat]
  have hμ_eq : ∀ t, (fun ω ↦ μHat t (X ω)) =ᵐ[unifBool]
      unifBool[Y t | MeasurableSpace.comap X inferInstance] := by
    intro t
    rw [hcomap, condExp_bot]
    refine EventuallyEq.of_eq (funext fun _ ↦ ?_)
    simp only [integral_unifBool, μHat, Y]; cases t <;> norm_num
  have hlit : ∫ ω, literalEq3Score μHat eHat s s₀ (X ω, T ω, obsOutcome T Y ω) ∂unifBool = 0 := by
    rw [integral_unifBool]
    simp [literalEq3Score_apply, obsOutcome_apply, μHat, eHat, s, s₀, X, T, Y]
  have hYtrue : ∫ ω, Y true ω ∂unifBool = 2 := by rw [integral_unifBool]; simp [Y]
  have hdr : ∫ ω, drScore μHat eHat (X ω, T ω, obsOutcome T Y ω) true ∂unifBool =
      ∫ ω, Y true ω ∂unifBool :=
    integral_drScore_eq_of_propensity hX hT (fun _ ↦ measurable_const)
      (fun _ ↦ Integrable.of_finite) hExch hPos true measurable_const Integrable.of_finite
      (he_eq true)
  refine ⟨Bool, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    unifBool, inferInstance, X, hX, T, Y, μHat, eHat, s, s₀, hT, fun _ ↦ measurable_const,
    fun _ ↦ Integrable.of_finite, hExch, hPos, hμ_eq, he_eq, fun _ _ ↦ le_rfl, ?_, hdr⟩
  rw [hlit, hYtrue]; norm_num

/-- Counterexample showing why `integral_drScore_eq_of_outcome` assumes a uniform lower bound
`δ ≤ |eHat t (X ω)|` (`0 < δ`): on `([0, 1] × Bool × Bool)` with `X ~ Unif([0, 1])`, randomized
treatment `T ~ Bern(1/2)` (`propensity = 1/2`), bounded noise `Y ∈ {-1, 1}`, exact regression
`μHat = 0 = E[Y(t) | X]`, and strictly positive everywhere misspecified `eHat _ x = if x = 0 then 1
else |x|`, all standing assumptions hold pointwise (`0 < eHat t x` everywhere), yet `drScore` fails
to be integrable. -/
theorem exists_misspecified_eHat_pos_drScore_not_integrable :
    ∃ (Ω 𝒳 : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (_ : MeasurableSpace 𝒳) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → 𝒳) (hX : Measurable X) (T : Ω → Bool) (Y : Bool → Ω → ℝ)
      (μHat eHat : Bool → 𝒳 → ℝ),
      Measurable T ∧ (∀ t, Measurable (Y t)) ∧ (∀ t, Integrable (Y t) μ) ∧
      (∀ t ω, |Y t ω| ≤ 1) ∧
      IsCondExchangeable T Y X hX μ ∧ HasPositivity T X μ ∧
      (∀ t, (fun ω ↦ μHat t (X ω)) =ᵐ[μ]
        μ[Y t | MeasurableSpace.comap X inferInstance]) ∧
      (∀ t, Measurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ eHat t (X ω))) ∧
      (∀ t x, 0 < eHat t x) ∧
      ¬ Integrable (fun ω ↦ drScore μHat eHat (X ω, T ω, obsOutcome T Y ω) true) μ := by
  let μX : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμX : IsProbabilityMeasure μX := ⟨by simp [μX]⟩
  let ν : Measure (Bool × Bool) := unifBool.prod unifBool
  have hν : IsProbabilityMeasure ν := inferInstance
  let Ω := ℝ × Bool × Bool
  let μ : Measure Ω := μX.prod ν
  have hμ : IsProbabilityMeasure μ := inferInstance
  let X : Ω → ℝ := fun ω ↦ ω.1
  have hX : Measurable X := measurable_fst
  let T : Ω → Bool := fun ω ↦ ω.2.1
  have hT : Measurable T := measurable_fst.comp measurable_snd
  let Y : Bool → Ω → ℝ := fun _ ω ↦ if ω.2.2 then 1 else -1
  have hY_meas : ∀ t, Measurable (Y t) := fun _ ↦
    measurable_const.ite
      ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_snd))
      measurable_const
  have hY_bd : ∀ t ω, |Y t ω| ≤ 1 := fun _ ω ↦ by cases h : ω.2.2 <;> simp [Y, h]
  have hY_int : ∀ t, Integrable (Y t) μ := fun t ↦
    Integrable.mono' (integrable_const 1) (hY_meas t).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_bd t ω)
  let μHat : Bool → ℝ → ℝ := fun _ _ ↦ 0
  let eHat : Bool → ℝ → ℝ := fun _ x ↦ if x = 0 then 1 else |x|
  have hν_univ : ν.real Set.univ = 1 := by simp [measureReal_def]
  have hunif_univ : unifBool.real Set.univ = 1 := by rw [measureReal_def, measure_univ]; norm_num
  have hce_prod : ∀ (B : Set (Bool × Bool)), MeasurableSet B →
      μ[(Set.univ ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ ↦ ν.real B := by
    intro B hB
    refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le
      ((integrable_const 1).indicator (MeasurableSet.univ.prod hB))
      (fun s _ _ ↦ (integrable_const (ν.real B)).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    rintro s ⟨U, _, rfl⟩ _
    have hpre : X ⁻¹' U = U ×ˢ (Set.univ : Set (Bool × Bool)) := by
      ext ω; exact ⟨fun h ↦ ⟨h, Set.mem_univ _⟩, fun h ↦ h.1⟩
    have hinter : (U ×ˢ (Set.univ : Set (Bool × Bool))) ∩ (Set.univ ×ˢ B) = U ×ˢ B := by
      ext ⟨x, p⟩; simp
    rw [hpre, setIntegral_indicator (MeasurableSet.univ.prod hB), setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, hinter,
      measureReal_prod_prod, measureReal_prod_prod, hν_univ, mul_one]
  have hExch : IsCondExchangeable T Y X hX μ := by
    intro t
    rw [condIndep_iff _ _ _ hX.comap_le hT.comap_le (hY_meas t).comap_le]
    rintro s₁ s₂ ⟨A₁, -, rfl⟩ ⟨A₂, -, rfl⟩
    let C₁ : Set Bool := A₁
    let C₂ : Set Bool := {b : Bool | (if b then (1 : ℝ) else -1) ∈ A₂}
    have hs₁ : T ⁻¹' A₁ = Set.univ ×ˢ (C₁ ×ˢ (Set.univ : Set Bool)) := by
      ext ⟨x, b₁, b₂⟩
      exact ⟨fun h ↦ ⟨Set.mem_univ _, h, Set.mem_univ _⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hs₂ : Y t ⁻¹' A₂ = Set.univ ×ˢ ((Set.univ : Set Bool) ×ˢ C₂) := by
      ext ⟨x, b₁, b₂⟩
      exact ⟨fun h ↦ ⟨Set.mem_univ _, Set.mem_univ _, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    have hs₁₂ : (T ⁻¹' A₁) ∩ (Y t ⁻¹' A₂) = Set.univ ×ˢ (C₁ ×ˢ C₂) := by
      rw [hs₁, hs₂]; ext ⟨x, b₁, b₂⟩
      exact ⟨fun ⟨⟨_, h1, _⟩, ⟨_, _, h2⟩⟩ ↦ ⟨Set.mem_univ _, h1, h2⟩,
        fun ⟨_, h1, h2⟩ ↦ ⟨⟨Set.mem_univ _, h1, Set.mem_univ _⟩,
          ⟨Set.mem_univ _, Set.mem_univ _, h2⟩⟩⟩
    rw [hs₁₂, hs₁, hs₂]
    have h12 := hce_prod (C₁ ×ˢ C₂)
      ((Set.toFinite C₁).measurableSet.prod (Set.toFinite C₂).measurableSet)
    have h1 := hce_prod (C₁ ×ˢ Set.univ)
      ((Set.toFinite C₁).measurableSet.prod MeasurableSet.univ)
    have h2 := hce_prod (Set.univ ×ˢ C₂)
      (MeasurableSet.univ.prod (Set.toFinite C₂).measurableSet)
    refine h12.trans ((EventuallyEq.of_eq ?_).trans (h1.mul h2).symm)
    ext _
    simp only [Pi.mul_apply, ν, measureReal_prod_prod, hunif_univ, mul_one, one_mul]
  have hPos : HasPositivity T X μ := by
    intro t
    have hset : {ω : Ω | T ω = t} = Set.univ ×ˢ ({t} ×ˢ (Set.univ : Set Bool)) := by
      ext ⟨x, b₁, b₂⟩
      exact ⟨fun h ↦ ⟨Set.mem_univ _, h, Set.mem_univ _⟩, fun ⟨_, h, _⟩ ↦ h⟩
    have hce : propensity T X μ t =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) := by
      rw [propensity_def, hset]
      refine (hce_prod _ ((measurableSet_singleton t).prod MeasurableSet.univ)).trans
        (EventuallyEq.of_eq ?_)
      ext _
      simp only [ν, measureReal_def, Measure.prod_prod, unifBool_singleton, measure_univ, mul_one,
        one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    filter_upwards [hce] with ω hω
    rw [hω]; norm_num
  have hμ_eq : ∀ t, (fun ω ↦ μHat t (X ω)) =ᵐ[μ]
      μ[Y t | MeasurableSpace.comap X inferInstance] := by
    intro t
    have hY_ind : Y t =
        (Set.univ ×ˢ ((Set.univ : Set Bool) ×ˢ ({true} : Set Bool))).indicator
          (fun _ ↦ (1 : ℝ)) -
        (Set.univ ×ˢ ((Set.univ : Set Bool) ×ˢ ({false} : Set Bool))).indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext ⟨x, b₁, b₂⟩; cases b₂ <;> simp [Y]
    rw [hY_ind]
    have hi1 : Integrable
        ((Set.univ ×ˢ ((Set.univ : Set Bool) ×ˢ ({true} : Set Bool))).indicator
          (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const 1).indicator
        (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton true)))
    have hi2 : Integrable
        ((Set.univ ×ˢ ((Set.univ : Set Bool) ×ˢ ({false} : Set Bool))).indicator
          (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const 1).indicator
        (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton false)))
    have hsub := condExp_sub hi1 hi2 (MeasurableSpace.comap X inferInstance)
    have hce1 := hce_prod ((Set.univ : Set Bool) ×ˢ ({true} : Set Bool))
      (MeasurableSet.univ.prod (measurableSet_singleton true))
    have hce2 := hce_prod ((Set.univ : Set Bool) ×ˢ ({false} : Set Bool))
      (MeasurableSet.univ.prod (measurableSet_singleton false))
    refine (EventuallyEq.of_eq (funext fun _ ↦ ?_)).trans (hsub.trans (hce1.sub hce2)).symm
    simp [μHat, ν, measureReal_def, Measure.prod_prod, unifBool_singleton]
  have he_meas : ∀ t, Measurable[MeasurableSpace.comap X inferInstance]
      (fun ω ↦ eHat t (X ω)) := by
    intro t
    have he_base : Measurable (eHat t) :=
      measurable_const.ite (measurableSet_singleton 0) continuous_abs.measurable
    exact he_base.comp (comap_measurable X)
  have he_pos : ∀ t x, 0 < eHat t x := fun t x ↦ by
    by_cases hx : x = 0
    · simp [eHat, hx]
    · simp [eHat, hx, abs_pos.mpr hx]
  refine ⟨Ω, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    μ, hμ, X, hX, T, Y, μHat, eHat, hT, hY_meas, hY_int, hY_bd, hExch, hPos,
    hμ_eq, he_meas, he_pos, ?_⟩
  intro hf
  let f : Ω → ℝ := fun ω ↦ drScore μHat eHat (X ω, T ω, obsOutcome T Y ω) true
  let B : ℕ → Set Ω := fun k ↦
    Set.Ico ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) ×ˢ ({true} ×ˢ (Set.univ : Set Bool))
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    measurableSet_Ico.prod ((measurableSet_singleton true).prod MeasurableSet.univ)
  have hB_disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hpow : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
      linarith [hi.1.1, hj.1.2]
    · have hpow : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
      linarith [hj.1.1, hi.1.2]
  have hB_le : ∀ k, ∀ ω ∈ B k, ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ‖f ω‖ₑ := by
    intro k ω hω
    have hx_pos : 0 < ω.1 := lt_of_lt_of_le (by positivity) hω.1.1
    have hx_ne : ω.1 ≠ 0 := hx_pos.ne'
    have hT_true : ω.2.1 = true := hω.2.1
    have he_eq : eHat true ω.1 = ω.1 := by
      change (if ω.1 = 0 then (1 : ℝ) else |ω.1|) = ω.1
      split_ifs with h0
      · exact (hx_ne h0).elim
      · exact abs_of_pos hx_pos
    have hf_abs : |f ω| = (ω.1)⁻¹ := by
      dsimp only [f]
      rw [drScore_apply]
      dsimp only [μHat, obsOutcome_apply, X, T, Y]
      rw [hT_true, he_eq]
      have hinv_pos : 0 < (ω.1)⁻¹ := inv_pos.mpr hx_pos
      by_cases h22 : ω.2.2 = true
      · simp [h22, abs_of_pos hinv_pos]
      · simp [h22, abs_of_pos hinv_pos]
    have h2_le : (2 : ℝ) ^ k ≤ (ω.1)⁻¹ := by
      have hlt : ω.1 < ((2 : ℝ) ^ k)⁻¹ := by simpa [inv_pow] using hω.1.2
      exact (le_inv_comm₀ hx_pos (by positivity)).mp hlt.le
    rw [Real.eNorm_eq_ofReal_abs, hf_abs]
    exact ENNReal.ofReal_le_ofReal h2_le
  let g : ℕ → Ω → ℝ≥0∞ := fun k ↦ (B k).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ k))
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ measurable_const.indicator (hB_meas k)
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hμB : ∀ k, μ (B k) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1) * (1 / 2)) := by
    intro k
    have hsub : Set.Ico ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨(by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1)).trans hx.1,
        hx.2.le.trans (pow_le_one₀ (by positivity) (by norm_num))⟩
    have hdiff : (2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr hsub, Real.volume_Ico, hdiff, Measure.prod_prod,
      unifBool_singleton, measure_univ, mul_one, hhalf, ENNReal.ofReal_mul (by positivity)]
  have hgk_int : ∀ k, ∫⁻ ω, g k ω ∂μ = ENNReal.ofReal (1 / 4) := by
    intro k
    rw [lintegral_indicator (hB_meas k), setLIntegral_const, hμB k,
      ← ENNReal.ofReal_mul (by positivity)]
    have hprod : (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (k + 1) * (1 / 2)) = 1 / 4 := by
      rw [pow_succ, inv_pow, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity)]
      norm_num
    rw [hprod]
  have hsum_le : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 / 4) ≤ ∫⁻ ω, ‖f ω‖ₑ ∂μ := by
    intro N
    have hpt : ∀ ω, (∑ k ∈ Finset.range N, g k ω) ≤ ‖f ω‖ₑ := fun ω ↦ by
      by_cases hmem : ∃ k ∈ Finset.range N, ω ∈ B k
      · rcases hmem with ⟨k₀, hk₀, hωk₀⟩
        have hsingle : ∑ k ∈ Finset.range N, g k ω = g k₀ ω := by
          refine Finset.sum_eq_single k₀ ?_ (fun h ↦ (h hk₀).elim)
          intro k _ hne
          have hnot : ω ∉ B k := fun hk ↦ (Set.disjoint_left.mp (hB_disj hne) hk hωk₀)
          simp [g, hnot]
        rw [hsingle]
        simpa [g, hωk₀] using hB_le k₀ ω hωk₀
      · push Not at hmem
        have hzero : ∑ k ∈ Finset.range N, g k ω = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [g, hmem k hk]
        rw [hzero]
        exact bot_le
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 4)
        = ∑ k ∈ Finset.range N, ∫⁻ ω, g k ω ∂μ := by
          simp_rw [hgk_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∫⁻ ω, (∑ k ∈ Finset.range N, g k ω) ∂μ :=
          (lintegral_finsetSum _ fun k _ ↦ hg_meas k).symm
      _ ≤ ∫⁻ ω, ‖f ω‖ₑ ∂μ := lintegral_mono hpt
  have hfin : (∫⁻ ω, ‖f ω‖ₑ ∂μ) ≠ ⊤ := hf.hasFiniteIntegral.ne
  have htoReal_nn : 0 ≤ (∫⁻ ω, ‖f ω‖ₑ ∂μ).toReal := ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (∫⁻ ω, ‖f ω‖ₑ ∂μ).toReal)
  have hlt : ∫⁻ ω, ‖f ω‖ₑ ∂μ < (N : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by
    have h1 : (∫⁻ ω, ‖f ω‖ₑ ∂μ).toReal < (N : ℝ) * (1 / 4 : ℝ) := by linarith
    have hN_pos : 0 < (N : ℝ) * (1 / 4 : ℝ) := by linarith
    calc ∫⁻ ω, ‖f ω‖ₑ ∂μ
        = ENNReal.ofReal ((∫⁻ ω, ‖f ω‖ₑ ∂μ).toReal) := (ENNReal.ofReal_toReal hfin).symm
      _ < ENNReal.ofReal ((N : ℝ) * (1 / 4 : ℝ)) :=
          (ENNReal.ofReal_lt_ofReal_iff hN_pos).mpr h1
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (1 / 4) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  exact not_lt.mpr (hsum_le N) hlt

/-- Empirical IPW policy value estimator:
$\hat{\pi}^{\mathrm{IPW}}(s) = \frac{1}{n} \sum_{i=1}^n
\frac{\mathbb{1}(s(X_i) = t_i)}{\hat{e}_{t_i}(X_i)} Y_i$. -/
noncomputable def ipwPolicyValue {n : ℕ} {𝒳 𝒯 : Type*} [DecidableEq 𝒯]
    (eHat : 𝒯 → 𝒳 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s : 𝒳 → 𝒯) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    (if s (z i).1 = (z i).2.1 then (1 : ℝ) else 0) / eHat (z i).2.1 (z i).1 * (z i).2.2

/-- Definitional expansion of `ipwPolicyValue`. -/
theorem ipwPolicyValue_def {n : ℕ} {𝒳 𝒯 : Type*} [DecidableEq 𝒯]
    (eHat : 𝒯 → 𝒳 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s : 𝒳 → 𝒯) :
    ipwPolicyValue eHat z s =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (if s (z i).1 = (z i).2.1 then (1 : ℝ) else 0) / eHat (z i).2.1 (z i).1 * (z i).2.2 := by
  rfl

/-- Empirical Direct Method (DM) policy value estimator:
$\hat{\pi}^{\mathrm{DM}}(s) = \frac{1}{n} \sum_{i=1}^n \hat{\mu}_{s(X_i)}(X_i)$. -/
noncomputable def dmPolicyValue {n : ℕ} {𝒳 𝒯 : Type*}
    (μHat : 𝒯 → 𝒳 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s : 𝒳 → 𝒯) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, μHat (s (z i).1) (z i).1

/-- Definitional expansion of `dmPolicyValue`. -/
theorem dmPolicyValue_def {n : ℕ} {𝒳 𝒯 : Type*}
    (μHat : 𝒯 → 𝒳 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s : 𝒳 → 𝒯) :
    dmPolicyValue μHat z s = (n : ℝ)⁻¹ * ∑ i : Fin n, μHat (s (z i).1) (z i).1 := by rfl

/-- Empirical counterfactual policy value $\hat{\pi}(s)$:
$\frac{1}{n} \sum_{i=1}^n \sum_{t \in \mathcal{T}} \mathbb{1}\{s(X_i) = t\} \hat{\psi}_t(z_i)$. -/
noncomputable def policyValue {n : ℕ} {𝒳 𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s : 𝒳 → 𝒯) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t : 𝒯, (if s (z i).1 = t then (1 : ℝ) else 0) * ψ (z i) t

/-- Definitional expansion of `policyValue`. -/
theorem policyValue_def {n : ℕ} {𝒳 𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s : 𝒳 → 𝒯) :
    policyValue ψ z s =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t : 𝒯, (if s (z i).1 = t then (1 : ℝ) else 0) * ψ (z i) t := by
  rfl

/-- Empirical counterfactual policy contrast $\hat{\pi}(s', s_0)$ against baseline policy $s_0$:
$\frac{1}{n} \sum_{i=1}^n \big(\sum_{t \in \mathcal{T}} \mathbb{1}\{s'(X_i) = t\} \hat{\psi}_t(z_i)
- \sum_{t \in \mathcal{T}} \mathbb{1}\{s_0(X_i) = t\} \hat{\psi}_t(z_i)\big)$. -/
noncomputable def policyContrast {n : ℕ} {𝒳 𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s' s₀ : 𝒳 → 𝒯) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    ((∑ t : 𝒯, (if s' (z i).1 = t then (1 : ℝ) else 0) * ψ (z i) t) -
     (∑ t : 𝒯, (if s₀ (z i).1 = t then (1 : ℝ) else 0) * ψ (z i) t))

/-- Definitional expansion of `policyContrast`. -/
theorem policyContrast_def {n : ℕ} {𝒳 𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s' s₀ : 𝒳 → 𝒯) :
    policyContrast ψ z s' s₀ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((∑ t : 𝒯, (if s' (z i).1 = t then (1 : ℝ) else 0) * ψ (z i) t) -
         (∑ t : 𝒯, (if s₀ (z i).1 = t then (1 : ℝ) else 0) * ψ (z i) t)) := by rfl

/-- Simplification of `policyValue` to the sample average of $\hat{\psi}_{s(X_i)}(z_i)$. -/
@[simp, grind =]
theorem policyValue_eq_sum {n : ℕ} {𝒳 𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s : 𝒳 → 𝒯) :
    policyValue ψ z s = (n : ℝ)⁻¹ * ∑ i : Fin n, ψ (z i) (s (z i).1) := by
  simp only [policyValue_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Simplification of `policyContrast` to the sample average of
$\hat{\psi}_{s'(X_i)}(z_i) - \hat{\psi}_{s_0(X_i)}(z_i)$. -/
@[simp, grind =]
theorem policyContrast_eq_sum {n : ℕ} {𝒳 𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ) (s' s₀ : 𝒳 → 𝒯) :
    policyContrast ψ z s' s₀ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (ψ (z i) (s' (z i).1) - ψ (z i) (s₀ (z i).1)) := by
  simp only [policyContrast_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Linear objective equivalence without baseline policy: for any SOS1 one-hot output
assignments `h : Fin n → 𝒯 → ℝ` (`∀ i, Optimization.IsSos1 (h i)`) and policy `s : 𝒳 → 𝒯`
selecting the unique active treatment (`∀ i, h i (s (z i).1) = 1`), the MIP linear objective
$\frac{1}{n} \sum_{i=1}^n \sum_{t \in \mathcal{T}} h_{i,t,L} \hat{\psi}_t(z_i)$ equals
`policyValue ψ z s`. -/
theorem prop_pi_obj_no_baseline {n : ℕ} {𝒳 𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ)
    (h : Fin n → 𝒯 → ℝ) (hh : ∀ i, Optimization.IsSos1 (h i))
    (s : 𝒳 → 𝒯) (hs : ∀ i, h i (s (z i).1) = 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t : 𝒯, h i t * ψ (z i) t = policyValue ψ z s := by
  rw [policyValue_eq_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (hh i).sum_mul_eq (hs i) (ψ (z i))

/-- Linear objective equivalence with baseline policy $s_0$: for any SOS1 one-hot output
assignments `h : Fin n → 𝒯 → ℝ` (`∀ i, Optimization.IsSos1 (h i)`) and induced policy `s`, the
relative MIP linear objective
$\frac{1}{n} \sum_{i=1}^n \sum_{t \in \mathcal{T}} (h_{i,t,L} - \mathbb{1}\{s_0(X_i) = t\})
\hat{\psi}_t(z_i)$ equals `policyContrast ψ z s s₀`. -/
theorem prop_pi_obj_with_baseline {n : ℕ} {𝒳 𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    (ψ : 𝒳 × 𝒯 × ℝ → 𝒯 → ℝ) (z : Fin n → 𝒳 × 𝒯 × ℝ)
    (h : Fin n → 𝒯 → ℝ) (hh : ∀ i, Optimization.IsSos1 (h i))
    (s s₀ : 𝒳 → 𝒯) (hs : ∀ i, h i (s (z i).1) = 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      ∑ t : 𝒯, (h i t - (if s₀ (z i).1 = t then (1 : ℝ) else 0)) * ψ (z i) t =
      policyContrast ψ z s s₀ := by
  rw [policyContrast_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sub_mul, Finset.sum_sub_distrib, (hh i).sum_mul_eq (hs i) (ψ (z i))]
  simp

/-- Dichotomous treatment (`𝒯 = Bool`) CATE identity:
$\hat{\pi}(s', s_0) = \frac{1}{n} \sum_{i=1}^n (\mathbb{1}\{s'(X_i) = \mathrm{true}\} -
\mathbb{1}\{s_0(X_i) = \mathrm{true}\}) (\hat{\psi}_{\mathrm{true}}(z_i) -
\hat{\psi}_{\mathrm{false}}(z_i))$. -/
theorem policyContrast_bool_eq {n : ℕ} {𝒳 : Type*}
    (ψ : 𝒳 × Bool × ℝ → Bool → ℝ) (z : Fin n → 𝒳 × Bool × ℝ)
    (s' s₀ : 𝒳 → Bool) :
    policyContrast ψ z s' s₀ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((if s' (z i).1 = true then (1 : ℝ) else 0) -
         (if s₀ (z i).1 = true then (1 : ℝ) else 0)) *
        (ψ (z i) true - ψ (z i) false) := by
  simp only [policyContrast_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s' (z i).1 <;> cases s₀ (z i).1 <;> simp

end PrescriptionObjectives

end Papers.arxiv_2402_18851

end
