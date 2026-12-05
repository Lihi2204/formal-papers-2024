module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Drago Plecko, "Interaction Testing in
   Variation Analysis", arXiv:2411.08861 (v1), https://arxiv.org/abs/2411.08861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Statistics.Causal.DSeparation

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Measure-Theoretic Preliminaries, General SCMs, Contrasts, and Causal Diagrams

This module formalizes Section 2 (Definitions 1--7 and Proposition 1) and the higher-order
contrast taxonomy of Section 3.2 (Definition 9), together with the causal diagrams of Figs. 1(b)
and 2(b) on canonical `Digraph` and `SimpleGraph` carriers, from Drago Plečko, *Interaction Testing
in Variation Analysis* (`arXiv:2411.08861v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08861.logit`, `expit`, `boolIndicator`, `finiteUniformMeasure`.
* `Papers.arxiv_2411_08861.condExpEvent`, `condProb`, `unitPosterior`,
  `condExpEvent_eq_sum_unitPosterior`, `condExpEvent_eq_sum_mul_condProb`,
  `condExpEvent_eq_integral_of_indep`, `condExpEvent_comp_eq_condExpEvent_integral_of_indep`.
* `StructuralCausalModel`: Definitions 1--6 (`\label{def:SCM}`, `\label{def:diagram}` including
  `causalDigraph` and `bidirectedGraph`).
* `Papers.arxiv_2411_08861.FirstOrderContrast`, `SecondOrderContrast`,
  `SecondOrderCausalContrast`, `SecondOrderSpuriousContrast`, `ThirdOrderContrast`,
  `ThirdOrderCausalSpuriousContrast`: Definition 7, Proposition 1, and Definition 9.
* `Papers.arxiv_2411_08861.confoundedDigraph`, `sfmDigraph`: acyclicity and Pearl back-door
  admissibility (`Digraph.IsBackDoorSet`) for Figs. 1(b) and 2(b).
-/

@[expose] public section

namespace Papers.arxiv_2411_08861

open MeasureTheory ProbabilityTheory Relation
open scoped ENNReal

/-! ### Conditional Expectation on Events, Unit Posteriors, and Independence -/

section CondExpEvent

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional expectation $\mathbb{E}_\mu[Y \mid E]$ of `Y : Ω → ℝ` given event `E : Set Ω`,
defined as the set average of `E.indicator Y` on `E`. -/
noncomputable def condExpEvent (μ : Measure Ω) (Y : Ω → ℝ) (E : Set Ω) : ℝ :=
  ⨍ ω in E, E.indicator Y ω ∂μ

theorem condExpEvent_def (μ : Measure Ω) (Y : Ω → ℝ) (E : Set Ω) :
    condExpEvent μ Y E = ⨍ ω in E, E.indicator Y ω ∂μ := rfl

/-- On a measurable event `E`, `condExpEvent μ Y E` agrees with `⨍ ω in E, Y ω ∂μ`. -/
theorem condExpEvent_eq_setAverage (μ : Measure Ω) (Y : Ω → ℝ) {E : Set Ω}
    (hE : MeasurableSet E) : condExpEvent μ Y E = ⨍ ω in E, Y ω ∂μ :=
  setAverage_congr_fun hE (Filter.Eventually.of_forall fun _ hω ↦ Set.indicator_of_mem hω Y)

/-- Under a probability measure, conditioning on `Set.univ` recovers the Bochner integral. -/
theorem condExpEvent_univ (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) :
    condExpEvent μ Y Set.univ = ∫ ω, Y ω ∂μ := by
  rw [condExpEvent_eq_setAverage μ Y MeasurableSet.univ, setAverage_eq, probReal_univ, inv_one,
    one_smul, Measure.restrict_univ]

/-- Conditional probability $P_\mu(A \mid E) := (\mu[\cdot \mid E]).\mathrm{real}(A)$. -/
noncomputable def condProb (μ : Measure Ω) (A E : Set Ω) : ℝ :=
  (μ[|E]).real A

theorem condProb_def (μ : Measure Ω) (A E : Set Ω) : condProb μ A E = (μ[|E]).real A := rfl

/-- Unit posterior probability weight $P_\mu(u \mid E) = (\mu[\cdot \mid E]).\mathrm{real}\{u\}$. -/
noncomputable def unitPosterior (μ : Measure Ω) (E : Set Ω) (u : Ω) : ℝ :=
  (μ[|E]).real {u}

theorem unitPosterior_def (μ : Measure Ω) (E : Set Ω) (u : Ω) :
    unitPosterior μ E u = (μ[|E]).real {u} := rfl

theorem unitPosterior_eq_condProb (μ : Measure Ω) (E : Set Ω) (u : Ω) :
    unitPosterior μ E u = condProb μ {u} E := rfl

/-- Pointwise congruence on `E` for `condExpEvent`. -/
theorem condExpEvent_congr {μ : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {E : Set Ω}
    (h : ∀ ω ∈ E, Y₁ ω = Y₂ ω) : condExpEvent μ Y₁ E = condExpEvent μ Y₂ E := by
  rw [condExpEvent, condExpEvent, Set.indicator_congr h]

/-- On a finite discrete measurable space, `condExpEvent` expands against `unitPosterior`. -/
theorem condExpEvent_eq_sum_unitPosterior [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (E : Set Ω) :
    condExpEvent μ Y E = ∑ u : Ω, Y u * unitPosterior μ E u := by
  rw [condExpEvent_eq_setAverage μ Y MeasurableSet.of_discrete, setAverage_eq']
  change ∫ ω, Y ω ∂(μ[|E]) = ∑ u : Ω, Y u * unitPosterior μ E u
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_eq_mul, mul_comm, unitPosterior_def]

/-- Additivity of `condExpEvent` on a measurable event for integrable functions. -/
theorem condExpEvent_add_of_integrableOn {μ : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {E : Set Ω}
    (hE : MeasurableSet E) (h₁ : IntegrableOn Y₁ E μ) (h₂ : IntegrableOn Y₂ E μ) :
    condExpEvent μ (fun ω ↦ Y₁ ω + Y₂ ω) E = condExpEvent μ Y₁ E + condExpEvent μ Y₂ E := by
  rw [condExpEvent_eq_setAverage μ _ hE, condExpEvent_eq_setAverage μ _ hE,
    condExpEvent_eq_setAverage μ _ hE]
  exact setAverage_add h₁ h₂

/-- Subtraction linearity of `condExpEvent` on a measurable event for integrable functions. -/
theorem condExpEvent_sub_of_integrableOn {μ : Measure Ω} {Y₁ Y₂ : Ω → ℝ} {E : Set Ω}
    (hE : MeasurableSet E) (h₁ : IntegrableOn Y₁ E μ) (h₂ : IntegrableOn Y₂ E μ) :
    condExpEvent μ (fun ω ↦ Y₁ ω - Y₂ ω) E = condExpEvent μ Y₁ E - condExpEvent μ Y₂ E := by
  rw [condExpEvent_eq_setAverage μ _ hE, condExpEvent_eq_setAverage μ _ hE,
    condExpEvent_eq_setAverage μ _ hE]
  exact setAverage_fun_sub h₁ h₂

/-- Additivity of `condExpEvent` on a finite discrete measurable space. -/
theorem condExpEvent_add [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (Y₁ Y₂ : Ω → ℝ) (E : Set Ω) :
    condExpEvent μ (fun ω ↦ Y₁ ω + Y₂ ω) E = condExpEvent μ Y₁ E + condExpEvent μ Y₂ E := by
  cases nonempty_fintype Ω
  simp_rw [condExpEvent_eq_sum_unitPosterior, add_mul, Finset.sum_add_distrib]

/-- Subtraction linearity of `condExpEvent` on a finite discrete measurable space. -/
theorem condExpEvent_sub [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (Y₁ Y₂ : Ω → ℝ) (E : Set Ω) :
    condExpEvent μ (fun ω ↦ Y₁ ω - Y₂ ω) E = condExpEvent μ Y₁ E - condExpEvent μ Y₂ E := by
  cases nonempty_fintype Ω
  simp_rw [condExpEvent_eq_sum_unitPosterior, sub_mul, Finset.sum_sub_distrib]

theorem condExpEvent_neg (μ : Measure Ω) (Y : Ω → ℝ) (E : Set Ω) :
    condExpEvent μ (fun ω ↦ -Y ω) E = -condExpEvent μ Y E := by
  rw [condExpEvent, condExpEvent, Set.indicator_neg, average_fun_neg]

theorem condExpEvent_const_mul (μ : Measure Ω) (c : ℝ) (Y : Ω → ℝ) (E : Set Ω) :
    condExpEvent μ (fun ω ↦ c * Y ω) E = c * condExpEvent μ Y E := by
  unfold condExpEvent
  have h : E.indicator (fun ω ↦ c * Y ω) = fun ω ↦ c * E.indicator Y ω := by
    ext ω; simpa [smul_eq_mul] using Set.indicator_const_smul_apply E c Y ω
  rw [h, average_const_mul]

/-- Conditional expectation of a constant on a positive finite-measure event equals `c`. -/
theorem condExpEvent_const {μ : Measure Ω} {E : Set Ω} (hE : MeasurableSet E)
    (h0 : μ E ≠ 0) (htop : μ E ≠ ⊤) (c : ℝ) : condExpEvent μ (fun _ ↦ c) E = c := by
  rw [condExpEvent_eq_setAverage μ _ hE, setAverage_eq, setIntegral_const]
  have hreal : μ.real E ≠ 0 := by rw [measureReal_def]; exact (ENNReal.toReal_pos h0 htop).ne'
  rw [smul_smul, inv_mul_cancel₀ hreal, one_smul]

@[simp]
theorem condExpEvent_zero (μ : Measure Ω) (E : Set Ω) : condExpEvent μ (fun _ ↦ 0) E = 0 := by
  simp [condExpEvent]

/-- **Law of total conditional expectation** over a finite measurable partition `{Z = z}`: for any
finite discrete `ZVal` and integrable `Y` on `E`,
$\mathbb{E}_\mu[Y \mid E] = \sum_z \mathbb{E}_\mu[Y \mid E \cap \{Z = z\}]\,P_\mu(Z = z \mid E)$. -/
theorem condExpEvent_eq_sum_mul_condProb {ZVal : Type*} [Fintype ZVal] [MeasurableSpace ZVal]
    [MeasurableSingletonClass ZVal] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ZVal} (hZ : Measurable Z) {E : Set Ω} (hE : MeasurableSet E)
    {Y : Ω → ℝ} (hY : IntegrableOn Y E μ) :
    condExpEvent μ Y E =
      ∑ z : ZVal, condExpEvent μ Y (E ∩ {ω | Z ω = z}) * condProb μ {ω | Z ω = z} E := by
  have hEz : ∀ z : ZVal, MeasurableSet (E ∩ {ω | Z ω = z}) := fun z ↦
    hE.inter (hZ (measurableSet_singleton z))
  have hcond : ∀ z : ZVal,
      condProb μ {ω | Z ω = z} E = μ.real (E ∩ {ω | Z ω = z}) / μ.real E := fun z ↦ by
    rw [condProb_def, measureReal_def, cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul, measureReal_def, measureReal_def]
  by_cases hμE : μ E = 0
  · simp [condExpEvent_eq_setAverage μ Y hE, setAverage_eq, hcond, measureReal_def, hμE]
  · have hrealE : μ.real E ≠ 0 := by
      rw [measureReal_def]; exact (ENNReal.toReal_pos hμE (measure_ne_top μ E)).ne'
    rw [condExpEvent_eq_setAverage μ Y hE, setAverage_eq, smul_eq_mul, inv_mul_eq_div,
      div_eq_iff hrealE, Finset.sum_mul]
    have hunion : (⋃ z : ZVal, E ∩ {ω | Z ω = z}) = E := by ext ω; simp
    have hdisj : Pairwise fun z₁ z₂ : ZVal ↦
        Disjoint (E ∩ {ω | Z ω = z₁}) (E ∩ {ω | Z ω = z₂}) := fun z₁ z₂ hne ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
    conv_lhs => rw [← hunion]
    rw [integral_iUnion_fintype hEz hdisj
      (fun _ ↦ hY.mono_set Set.inter_subset_left)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hcond z, mul_assoc, div_mul_cancel₀ _ hrealE,
      condExpEvent_eq_setAverage μ Y (hEz z), setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    by_cases h0 : μ (E ∩ {ω | Z ω = z}) = 0
    · simp [measureReal_def, h0, Measure.restrict_eq_zero.mpr h0]
    · exact (div_mul_cancel₀ _
        (by rw [measureReal_def]; exact (ENNReal.toReal_pos h0 (measure_ne_top μ _)).ne')).symm

end CondExpEvent

/-- **Logit** link function $\mathrm{logit}(p) := \log(p / (1 - p))$
(`sections/A6RRORScale.tex`). -/
noncomputable def logit (p : ℝ) : ℝ := Real.log (p / (1 - p))

theorem logit_def (p : ℝ) : logit p = Real.log (p / (1 - p)) := rfl

/-- **Expit** (logistic sigmoid) inverse link $\mathrm{expit}(a) := e^a / (1 + e^a)$. -/
noncomputable def expit (a : ℝ) : ℝ := Real.exp a / (1 + Real.exp a)

theorem expit_def (a : ℝ) : expit a = Real.exp a / (1 + Real.exp a) := rfl

theorem expit_pos (a : ℝ) : 0 < expit a :=
  div_pos (Real.exp_pos a) (by linarith [Real.exp_pos a])

theorem expit_lt_one (a : ℝ) : expit a < 1 :=
  (div_lt_one (by linarith [Real.exp_pos a])).mpr (by linarith)

theorem one_sub_expit (a : ℝ) : 1 - expit a = 1 / (1 + Real.exp a) := by
  have hd : 1 + Real.exp a ≠ 0 := by linarith [Real.exp_pos a]
  rw [expit_def]; field_simp [hd]; ring

theorem expit_neg (a : ℝ) : expit (-a) = 1 - expit a := by
  have h1 : 1 + Real.exp a ≠ 0 := by linarith [Real.exp_pos a]
  have h2 : 1 + Real.exp (-a) ≠ 0 := by linarith [Real.exp_pos (-a)]
  rw [expit_def, one_sub_expit, Real.exp_neg]
  field_simp [h1, h2, (Real.exp_pos a).ne']
  ring

@[simp]
theorem logit_expit (a : ℝ) : logit (expit a) = a := by
  have hd : 1 + Real.exp a ≠ 0 := by linarith [Real.exp_pos a]
  have hdiv : expit a / (1 - expit a) = Real.exp a := by
    rw [one_sub_expit, expit_def]; field_simp [hd]
  rw [logit_def, hdiv, Real.log_exp]

theorem expit_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : expit (logit p) = p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hratio : 0 < p / (1 - p) := div_pos hp0 h1p
  rw [expit_def, logit_def, Real.exp_log hratio]
  field_simp [h1p.ne']
  ring

/-- **Independence marginalization**: if `m₁` and `m₂` are $\mu$-independent sub-$\sigma$-algebras,
`E` is `m₁`-measurable with `μ E ≠ 0`, and `Y : Ω → ℝ` is `m₂`-measurable, then
`condExpEvent μ Y E = ∫ ω, Y ω ∂μ`. -/
theorem condExpEvent_eq_integral_of_indep {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ μ)
    {E : Set Ω} (hE : MeasurableSet[m₁] E) (hμE : μ E ≠ 0)
    {Y : Ω → ℝ} (hY : Measurable[m₂] Y) :
    condExpEvent μ Y E = ∫ ω, Y ω ∂μ := by
  have hEY : Indep m₁ (MeasurableSpace.comap Y inferInstance) μ :=
    indep_of_indep_of_le_right hind (@Measurable.comap_le Ω ℝ m₂ _ Y hY)
  have hY_meas : Measurable Y := hY.mono hm₂ le_rfl
  have hreal : μ.real E ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hμE (measure_ne_top μ E)).ne'
  rw [condExpEvent_eq_setAverage μ Y (hm₁ E hE), setAverage_eq]
  have hmul := Indep.setIntegral_eq_mul (f := id) hm₁ hEY hY_meas.aemeasurable hE
    aestronglyMeasurable_id
  dsimp only [id_eq] at hmul
  rw [hmul, smul_eq_mul, inv_mul_cancel_left₀ hreal]

/-- **Fubini conditional expectation tower identity** under independent sub-$\sigma$-algebras:
if `A : Ω → α` and event `E` are `m₁`-measurable, `B : Ω → β` is `m₂`-measurable with
`Indep m₁ m₂ μ`, and `ω ↦ F (A ω) (B ω)` is integrable, then integrating out `B` inside
`condExpEvent` leaves the conditional expectation unchanged. -/
theorem condExpEvent_comp_eq_condExpEvent_integral_of_indep
    {Ω α β : Type*} {m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ μ)
    {A : Ω → α} (hA : Measurable[m₁] A) {B : Ω → β} (hB : Measurable[m₂] B)
    {E : Set Ω} (hE : MeasurableSet[m₁] E) {F : α → β → ℝ}
    (hF : Measurable (Function.uncurry F)) (hInt : Integrable (fun ω ↦ F (A ω) (B ω)) μ) :
    condExpEvent μ (fun ω ↦ F (A ω) (B ω)) E =
      condExpEvent μ (fun ω ↦ ∫ ω', F (A ω) (B ω') ∂μ) E := by
  let indE : Ω → ℝ := E.indicator fun _ ↦ 1
  have hindE_m1 : Measurable[m₁] indE := by
    let : MeasurableSpace Ω := m₁
    exact measurable_const.indicator hE
  let A' : Ω → α × ℝ := fun ω ↦ (A ω, indE ω)
  have hA'_m1 : Measurable[m₁] A' := by
    let : MeasurableSpace Ω := m₁
    exact hA.prodMk hindE_m1
  have hA'_meas : Measurable A' := hA'_m1.mono hm₁ le_rfl
  have hB_meas : Measurable B := hB.mono hm₂ le_rfl
  have hIndepAB : IndepFun A' B μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hind (@Measurable.comap_le Ω β m₂ _ B hB))
      (@Measurable.comap_le Ω (α × ℝ) m₁ _ A' hA'_m1)
  have hmap_prod :
      Measure.map (fun ω ↦ (A' ω, B ω)) μ = (Measure.map A' μ).prod (Measure.map B μ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA'_meas.aemeasurable hB_meas.aemeasurable).mp hIndepAB
  let G : (α × ℝ) × β → ℝ := fun p ↦ p.1.2 * F p.1.1 p.2
  have hG_meas : Measurable G :=
    measurable_fst.snd.mul (hF.comp (measurable_fst.fst.prodMk measurable_snd))
  have hEq_ind : (fun ω ↦ G (A' ω, B ω)) = E.indicator (fun ω ↦ F (A ω) (B ω)) := by
    ext ω; by_cases hω : ω ∈ E <;> simp [G, A', indE, hω]
  have hInt_comp : Integrable (G ∘ fun ω ↦ (A' ω, B ω)) μ := by
    change Integrable (fun ω ↦ G (A' ω, B ω)) μ
    rw [hEq_ind]
    exact hInt.indicator (hm₁ E hE)
  have hInt_prod : Integrable G ((Measure.map A' μ).prod (Measure.map B μ)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hG_meas.aestronglyMeasurable
      (hA'_meas.prodMk hB_meas).aemeasurable).mpr hInt_comp
  have hE_m : MeasurableSet E := hm₁ E hE
  rw [condExpEvent_eq_setAverage μ _ hE_m, condExpEvent_eq_setAverage μ _ hE_m,
    setAverage_eq, setAverage_eq]
  congr 1
  rw [← integral_indicator hE_m, ← hEq_ind,
    ← integral_map (hA'_meas.prodMk hB_meas).aemeasurable hG_meas.aestronglyMeasurable,
    hmap_prod, integral_prod G hInt_prod]
  have hinner_aesm : AEStronglyMeasurable
      (fun x : α × ℝ ↦ ∫ b, G (x, b) ∂Measure.map B μ) (Measure.map A' μ) :=
    hG_meas.aestronglyMeasurable.integral_prod_right'
  rw [integral_map hA'_meas.aemeasurable hinner_aesm, ← integral_indicator hE_m]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hGB_meas : Measurable (fun b : β ↦ G (A' ω, b)) :=
    hG_meas.comp (measurable_const.prodMk measurable_id)
  have hmapB : ∫ b, G (A' ω, b) ∂Measure.map B μ = ∫ ω', G (A' ω, B ω') ∂μ :=
    integral_map (μ := μ) hB_meas.aemeasurable hGB_meas.aestronglyMeasurable
  rw [hmapB]
  by_cases hω : ω ∈ E <;> simp [G, A', indE, hω]

/-! ### Section 2: General Structural Causal Models, Submodels, and Causal Diagrams -/

/-- Pearl's 4-tuple **Structural Causal Model** $\langle V, U, \mathcal{F}, P(U)\rangle$
(Definition 1) over endogenous index set `V`, value spaces `Val`, exogenous
variable index set `Exog`, unit space `U`, endogenous parent sets `pa`, exogenous variable scopes
`exogVars`, exogenous component $\sigma$-algebras `exogMeas`, mechanisms `mech`, unique structural
solution `sol`, and exogenous distribution `exogDist`. -/
structure StructuralCausalModel (V : Type*) (Val : V → Type*) (Exog : Type*) (U : Type*)
    [MeasurableSpace U] where
  /-- Structural parent set $\mathrm{pa}(V_i) \subseteq V \setminus \{V_i\}$. -/
  pa : V → Set V
  /-- No endogenous variable is a structural parent of itself. -/
  irrefl_pa : ∀ i, i ∉ pa i
  /-- Exogenous variable scope $U_i \subseteq U$ entering $f_i$ (Definition 1(3)). -/
  exogVars : V → Set Exog
  /-- Sub-$\sigma$-algebra generated by each elementary exogenous variable $u_k \in U$. -/
  exogMeas : Exog → MeasurableSpace U
  /-- Assignment mechanism $f_i(v, u)$ determining $V_i$. -/
  mech : (i : V) → ((j : V) → Val j) → U → Val i
  /-- Mechanism $f_i$ depends on endogenous assignments only through $\mathrm{pa}(V_i)$. -/
  mech_congr : ∀ i (v₁ v₂ : (j : V) → Val j) (u : U),
    (∀ j ∈ pa i, v₁ j = v₂ j) → mech i v₁ u = mech i v₂ u
  /-- Structural solution $V(u)$ evaluating $\mathcal{F}$ at exogenous unit $U = u$. -/
  sol : U → (i : V) → Val i
  /-- Fixed-point specification $V_i(u) = f_i(V(u), u)$ for every unit $u$ and variable $i$. -/
  sol_spec : ∀ u i, sol u i = mech i (sol u) u
  /-- Probability measure $P(U)$ over exogenous background units. -/
  exogDist : Measure U

namespace StructuralCausalModel

variable {V : Type*} {Val : V → Type*} {Exog : Type*} {U : Type*} [mU : MeasurableSpace U]

/-- **Observational distribution** $P^{\mathcal{M}}(V)$ induced by pushing `exogDist` forward along
`sol` (Definition 2). -/
noncomputable def obsDist [∀ i, MeasurableSpace (Val i)]
    (M : StructuralCausalModel V Val Exog U) : Measure ((i : V) → Val i) :=
  M.exogDist.map M.sol

theorem obsDist_def [∀ i, MeasurableSpace (Val i)] (M : StructuralCausalModel V Val Exog U) :
    M.obsDist = M.exogDist.map M.sol := rfl

/-- Finite-space formula $P^{\mathcal{M}}(Y = y) = \sum_u \mathbf{1}(Y(u) = y)\,P(u)$ for the
observational distribution of any observable projection `proj`. -/
theorem obsDist_real_preimage_singleton [Fintype U] [MeasurableSingletonClass U]
    [∀ i, MeasurableSpace (Val i)] {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (M : StructuralCausalModel V Val Exog U)
    [IsFiniteMeasure M.exogDist] (proj : ((i : V) → Val i) → α) (hproj : Measurable proj)
    (y : α) :
    (M.obsDist.map proj).real {y} =
      ∑ u : U, (if proj (M.sol u) = y then (1 : ℝ) else 0) * M.exogDist.real {u} := by
  have hsol : Measurable M.sol := measurable_of_finite M.sol
  rw [obsDist, Measure.map_map hproj hsol,
    map_measureReal_apply (hproj.comp hsol) (measurableSet_singleton y)]
  have hind := integral_indicator_one (μ := M.exogDist)
    ((hproj.comp hsol) (measurableSet_singleton y))
  rw [← hind, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : proj (M.sol u) = y <;> simp [hu, smul_eq_mul]

/-- Interventional **submodel** $\mathcal{M}_x = \langle V, U, \mathcal{F}_x, P(U)\rangle$ clamping
variables `i ∈ X` to `x i hi` while preserving all mechanisms outside `X`
(Definition 3). -/
def submodel (M : StructuralCausalModel V Val Exog U) (X : Set V) [DecidablePred (· ∈ X)]
    (x : (i : V) → i ∈ X → Val i) (solX : U → (i : V) → Val i)
    (hsolX : ∀ u i, solX u i = if hi : i ∈ X then x i hi else M.mech i (solX u) u) :
    StructuralCausalModel V Val Exog U where
  pa i := if i ∈ X then ∅ else M.pa i
  irrefl_pa i := by by_cases hi : i ∈ X <;> simp [hi, M.irrefl_pa i]
  exogVars i := if i ∈ X then ∅ else M.exogVars i
  exogMeas := M.exogMeas
  mech i v u := if hi : i ∈ X then x i hi else M.mech i v u
  mech_congr i v₁ v₂ u h := by
    by_cases hi : i ∈ X
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      exact M.mech_congr i v₁ v₂ u fun j hj ↦ h j (by simpa [hi] using hj)
  sol := solX
  sol_spec := hsolX
  exogDist := M.exogDist

@[simp]
theorem submodel_pa (M : StructuralCausalModel V Val Exog U) (X : Set V) [DecidablePred (· ∈ X)]
    (x : (i : V) → i ∈ X → Val i) (solX : U → (i : V) → Val i) (hsolX) (i : V) :
    (M.submodel X x solX hsolX).pa i = if i ∈ X then ∅ else M.pa i := rfl

@[simp]
theorem submodel_exogVars (M : StructuralCausalModel V Val Exog U) (X : Set V)
    [DecidablePred (· ∈ X)] (x : (i : V) → i ∈ X → Val i) (solX : U → (i : V) → Val i)
    (hsolX) (i : V) :
    (M.submodel X x solX hsolX).exogVars i = if i ∈ X then ∅ else M.exogVars i := rfl

@[simp]
theorem submodel_mech (M : StructuralCausalModel V Val Exog U) (X : Set V) [DecidablePred (· ∈ X)]
    (x : (i : V) → i ∈ X → Val i) (solX : U → (i : V) → Val i) (hsolX)
    (i : V) (v : (j : V) → Val j) (u : U) :
    (M.submodel X x solX hsolX).mech i v u = if hi : i ∈ X then x i hi else M.mech i v u := rfl

@[simp]
theorem submodel_sol (M : StructuralCausalModel V Val Exog U) (X : Set V) [DecidablePred (· ∈ X)]
    (x : (i : V) → i ∈ X → Val i) (solX : U → (i : V) → Val i) (hsolX) :
    (M.submodel X x solX hsolX).sol = solX := rfl

@[simp]
theorem submodel_exogDist (M : StructuralCausalModel V Val Exog U) (X : Set V)
    [DecidablePred (· ∈ X)] (x : (i : V) → i ∈ X → Val i) (solX : U → (i : V) → Val i) (hsolX) :
    (M.submodel X x solX hsolX).exogDist = M.exogDist := rfl

/-- **Potential outcome / response** $Y_x(u)$ evaluated in submodel $\mathcal{M}_x$ at unit $u$
(Definition 4). -/
def potentialResponse (MX : StructuralCausalModel V Val Exog U) (u : U) (i : V) : Val i :=
  MX.sol u i

theorem potentialResponse_def (MX : StructuralCausalModel V Val Exog U) (u : U) (i : V) :
    MX.potentialResponse u i = MX.sol u i := rfl

@[simp]
theorem potentialResponse_submodel (M : StructuralCausalModel V Val Exog U) (X : Set V)
    [DecidablePred (· ∈ X)] (x : (i : V) → i ∈ X → Val i) (solX : U → (i : V) → Val i) (hsolX)
    (u : U) (i : V) :
    (M.submodel X x solX hsolX).potentialResponse u i = solX u i := rfl

/-- Joint **counterfactual distribution** $P^{\mathcal{M}}((Y_1)_{x_1}, \dots, (Y_k)_{x_k})$ across
a family of interventional submodels sharing `(U, exogDist)`
(Definition 5). -/
noncomputable def ctfDist {ι : Type*} {α : ι → Type*} [∀ r, MeasurableSpace (α r)]
    (exogDist : Measure U) (resp : (r : ι) → U → α r) : Measure ((r : ι) → α r) :=
  exogDist.map (fun u r ↦ resp r u)

theorem ctfDist_def {ι : Type*} {α : ι → Type*} [∀ r, MeasurableSpace (α r)]
    (exogDist : Measure U) (resp : (r : ι) → U → α r) :
    ctfDist exogDist resp = exogDist.map (fun u r ↦ resp r u) := rfl

/-- Finite-space formula $P^{\mathcal{M}}((y_1)_{x_1}, \dots, (y_k)_{x_k}) =
\sum_u \mathbf{1}(\bigwedge_r (Y_r)_{x_r}(u) = y_r)\,P(u)$. -/
theorem ctfDist_real_singleton [Fintype U] [MeasurableSingletonClass U]
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ r, DecidableEq (α r)]
    [∀ r, MeasurableSpace (α r)] [∀ r, MeasurableSingletonClass (α r)]
    (exogDist : Measure U) [IsFiniteMeasure exogDist]
    (resp : (r : ι) → U → α r) (y : (r : ι) → α r) :
    (ctfDist exogDist resp).real {y} =
      ∑ u : U, (if ∀ r, resp r u = y r then (1 : ℝ) else 0) * exogDist.real {u} := by
  have hm : Measurable (fun u r ↦ resp r u) := measurable_of_finite _
  rw [ctfDist, map_measureReal_apply hm (measurableSet_singleton y)]
  have hind := integral_indicator_one (μ := exogDist) (hm (measurableSet_singleton y))
  rw [← hind, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : ∀ r, resp r u = y r <;> simp [funext_iff, hu, smul_eq_mul]

/-- Directed **causal diagram** $\mathcal{G}$ of an SCM `M`, with directed edge $V_i \to V_j$
whenever $V_i \in \mathrm{pa}(V_j)$ (Definition 6(1)--(2)). -/
def causalDigraph (M : StructuralCausalModel V Val Exog U) : Digraph V where
  Adj i j := i ∈ M.pa j

@[simp]
theorem causalDigraph_adj (M : StructuralCausalModel V Val Exog U) (i j : V) :
    M.causalDigraph.Adj i j ↔ i ∈ M.pa j := Iff.rfl

@[simp]
theorem causalDigraph_inNeighborSet (M : StructuralCausalModel V Val Exog U) (j : V) :
    M.causalDigraph.inNeighborSet j = M.pa j := rfl

/-- Interventional clamping on `X` removes all incoming directed edges into `X`
(`G_{\overline{X}}`), agreeing with `Digraph.deleteInEdges`. -/
theorem submodel_causalDigraph_eq_deleteInEdges (M : StructuralCausalModel V Val Exog U)
    (X : Set V) [DecidablePred (· ∈ X)] (x : (i : V) → i ∈ X → Val i)
    (solX : U → (i : V) → Val i) (hsolX) :
    (M.submodel X x solX hsolX).causalDigraph = M.causalDigraph.deleteInEdges X := by
  ext i j
  by_cases hj : j ∈ X <;> simp [Digraph.deleteInEdges_adj, hj]

/-- Sub-$\sigma$-algebra $\sigma(U_i)$ generated by the exogenous arguments $U_i$ of $f_i$. -/
@[instance_reducible]
def varExogMeas (M : StructuralCausalModel V Val Exog U) (i : V) : MeasurableSpace U :=
  ⨆ k ∈ M.exogVars i, M.exogMeas k

/-- **Bidirected confounding graph** of `M` (Definition 6(3)): there is a
bidirected edge $V_i \dashleftarrow\dasharrow V_j$ between distinct endogenous variables $V_i \neq
V_j$ iff either $f_i, f_j$ share an exogenous argument ($U_i \cap U_j \neq \emptyset$) or their
exogenous scopes $U_i, U_j$ are correlated (non-independent under `exogDist`). -/
def bidirectedGraph (M : StructuralCausalModel V Val Exog U) : SimpleGraph V where
  Adj i j := i ≠ j ∧
    (¬ Disjoint (M.exogVars i) (M.exogVars j) ∨
      ¬ Indep (M.varExogMeas i) (M.varExogMeas j) M.exogDist)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun hd hji ↦ hd hji.symm) (fun hi hji ↦ hi hji.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem bidirectedGraph_adj (M : StructuralCausalModel V Val Exog U) (i j : V) :
    M.bidirectedGraph.Adj i j ↔ i ≠ j ∧
      (¬ Disjoint (M.exogVars i) (M.exogVars j) ∨
        ¬ Indep (M.varExogMeas i) (M.varExogMeas j) M.exogDist) := Iff.rfl

/-- Under mutually independent exogenous components (`iIndep`) and pairwise-disjoint exogenous
scopes $U_i \cap U_j = \emptyset$, the bidirected confounding graph of `M` is empty (`⊥`). -/
theorem bidirectedGraph_eq_bot_of_iIndep (M : StructuralCausalModel V Val Exog U)
    (hdisj : ∀ ⦃i j⦄, i ≠ j → Disjoint (M.exogVars i) (M.exogVars j))
    (hle : ∀ k, M.exogMeas k ≤ mU) (hind : iIndep M.exogMeas M.exogDist) :
    M.bidirectedGraph = ⊥ := by
  ext i j
  simp only [bidirectedGraph_adj, SimpleGraph.bot_adj, iff_false, not_and, not_or]
  intro hne
  exact ⟨not_not.mpr (hdisj hne), not_not.mpr (indep_iSup_of_disjoint hle hind (hdisj hne))⟩

/-- Clamping `i ∈ X` in `submodel` removes all bidirected edges incident to `i`. -/
theorem submodel_not_bidirectedGraph_adj_of_mem (M : StructuralCausalModel V Val Exog U)
    [IsZeroOrProbabilityMeasure M.exogDist] (X : Set V) [DecidablePred (· ∈ X)]
    (x : (i : V) → i ∈ X → Val i) (solX : U → (i : V) → Val i) (hsolX) {i : V} (hi : i ∈ X)
    (j : V) :
    ¬ (M.submodel X x solX hsolX).bidirectedGraph.Adj i j := by
  rw [bidirectedGraph_adj]
  rintro ⟨_, hdisj | hind⟩
  · exact hdisj (by simp [hi])
  · apply hind
    have hbot : (M.submodel X x solX hsolX).varExogMeas i = ⊥ := by simp [varExogMeas, hi]
    rw [hbot, submodel_exogDist]
    exact indep_bot_left _

end StructuralCausalModel

/-! ### Contrasts and Structural Basis Expansion (Def. 7, Prop. 1, Def. 9) -/

/-- A first-order contrast $\mathcal{C}(C_0, C_1, E_0, E_1) = \mathbb{E}[Y_{C_1} \mid E_1] -
\mathbb{E}[Y_{C_0} \mid E_0]$ (Definition 7). -/
@[ext]
structure FirstOrderContrast (Ω : Type*) where
  /-- Baseline potential outcome $Y_{C_0}$. -/
  c0 : Ω → ℝ
  /-- Comparison potential outcome $Y_{C_1}$. -/
  c1 : Ω → ℝ
  /-- Baseline conditioning event $E_0$. -/
  e0 : Set Ω
  /-- Comparison conditioning event $E_1$. -/
  e1 : Set Ω

namespace FirstOrderContrast

variable {Ω : Type*}

/-- Unit-level outcome difference $Y_{C_1}(u) - Y_{C_0}(u)$. -/
def unitDiff (C : FirstOrderContrast Ω) (u : Ω) : ℝ := C.c1 u - C.c0 u

@[simp]
theorem unitDiff_def (C : FirstOrderContrast Ω) (u : Ω) : C.unitDiff u = C.c1 u - C.c0 u := rfl

/-- Clause (a) of Definition 7: `C` is **counterfactual** when $E_0 = E_1$. -/
def IsCounterfactual (C : FirstOrderContrast Ω) : Prop := C.e0 = C.e1

/-- Clause (b) of Definition 7: `C` is **factual** when $C_0 = C_1$. -/
def IsFactual (C : FirstOrderContrast Ω) : Prop := C.c0 = C.c1

variable [MeasurableSpace Ω]

/-- Evaluation $\mathbb{E}_\mu[Y_{C_1} \mid E_1] - \mathbb{E}_\mu[Y_{C_0} \mid E_0]$ of `C`. -/
noncomputable def eval (μ : Measure Ω) (C : FirstOrderContrast Ω) : ℝ :=
  condExpEvent μ C.c1 C.e1 - condExpEvent μ C.c0 C.e0

theorem eval_def (μ : Measure Ω) (C : FirstOrderContrast Ω) :
    C.eval μ = condExpEvent μ C.c1 C.e1 - condExpEvent μ C.c0 C.e0 := rfl

section Finite

variable [Fintype Ω]

/-- Counterfactual basis term $\sum_u (Y_{C_1}(u) - Y_{C_0}(u))\,P(u \mid E_1)$. -/
noncomputable def ctfTerm (μ : Measure Ω) (C : FirstOrderContrast Ω) : ℝ :=
  ∑ u : Ω, (C.c1 u - C.c0 u) * unitPosterior μ C.e1 u

/-- Factual basis term $\sum_u Y_{C_0}(u)\,(P(u \mid E_1) - P(u \mid E_0))$. -/
noncomputable def factualTerm (μ : Measure Ω) (C : FirstOrderContrast Ω) : ℝ :=
  ∑ u : Ω, C.c0 u * (unitPosterior μ C.e1 u - unitPosterior μ C.e0 u)

theorem ctfTerm_eq_zero_of_isFactual (μ : Measure Ω) {C : FirstOrderContrast Ω} (h : C.IsFactual) :
    C.ctfTerm μ = 0 := by rw [ctfTerm, h]; simp

theorem factualTerm_eq_zero_of_isCounterfactual (μ : Measure Ω) {C : FirstOrderContrast Ω}
    (h : C.IsCounterfactual) : C.factualTerm μ = 0 := by rw [factualTerm, h]; simp

variable [MeasurableSingletonClass Ω]

/-- General structural basis decomposition of any first-order contrast. -/
theorem eval_eq_ctfTerm_add_factualTerm (μ : Measure Ω) (C : FirstOrderContrast Ω) :
    C.eval μ = C.ctfTerm μ + C.factualTerm μ := by
  rw [eval_def, condExpEvent_eq_sum_unitPosterior, condExpEvent_eq_sum_unitPosterior,
    ctfTerm, factualTerm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Proposition 1(a)**: structural basis expansion of a
counterfactual contrast ($E_0 = E_1 = E$). -/
theorem eval_eq_sum_of_isCounterfactual (μ : Measure Ω) {C : FirstOrderContrast Ω}
    (h : C.IsCounterfactual) :
    C.eval μ = ∑ u : Ω, (C.c1 u - C.c0 u) * unitPosterior μ C.e0 u := by
  rw [eval_eq_ctfTerm_add_factualTerm, factualTerm_eq_zero_of_isCounterfactual μ h, add_zero,
    ctfTerm, h]

/-- **Proposition 1(b)**: structural basis expansion of a
factual contrast ($C_0 = C_1 = C$). -/
theorem eval_eq_sum_of_isFactual (μ : Measure Ω) {C : FirstOrderContrast Ω} (h : C.IsFactual) :
    C.eval μ = ∑ u : Ω, C.c0 u * (unitPosterior μ C.e1 u - unitPosterior μ C.e0 u) := by
  rw [eval_eq_ctfTerm_add_factualTerm, ctfTerm_eq_zero_of_isFactual μ h, zero_add, factualTerm]

end Finite

end FirstOrderContrast

/-- A general second-order contrast formed as the difference of two first-order contrasts. -/
@[ext]
structure SecondOrderContrast (Ω : Type*) where
  /-- Leading first-order contrast. -/
  ca : FirstOrderContrast Ω
  /-- Subtracted first-order contrast. -/
  cb : FirstOrderContrast Ω

namespace SecondOrderContrast

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Evaluation `C.ca.eval μ - C.cb.eval μ` of a second-order contrast `C` under `μ`. -/
noncomputable def eval (μ : Measure Ω) (C : SecondOrderContrast Ω) : ℝ :=
  C.ca.eval μ - C.cb.eval μ

theorem eval_def (μ : Measure Ω) (C : SecondOrderContrast Ω) :
    C.eval μ = C.ca.eval μ - C.cb.eval μ := rfl

end SecondOrderContrast

/-- Category (3) of Definition 9: a **second-order causal-causal
contrast** $\mathcal{C}^2(C_0, C_1, C, C', E, E)$. -/
structure SecondOrderCausalContrast (Ω : Type*) where
  /-- Potential outcome $Y_{C_0, C}$. -/
  y00 : Ω → ℝ
  /-- Potential outcome $Y_{C_1, C}$. -/
  y10 : Ω → ℝ
  /-- Potential outcome $Y_{C_0, C'}$. -/
  y01 : Ω → ℝ
  /-- Potential outcome $Y_{C_1, C'}$. -/
  y11 : Ω → ℝ
  /-- Conditioning event $E$. -/
  e : Set Ω

namespace SecondOrderCausalContrast

variable {Ω : Type*}

/-- Underlying `SecondOrderContrast`. -/
def toSecondOrderContrast (C : SecondOrderCausalContrast Ω) : SecondOrderContrast Ω :=
  ⟨⟨C.y01, C.y11, C.e, C.e⟩, ⟨C.y00, C.y10, C.e, C.e⟩⟩

/-- Structural basis expansion matching Definition 9(3). -/
theorem eval_eq_sum_unitPosterior [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (C : SecondOrderCausalContrast Ω) :
    C.toSecondOrderContrast.eval μ =
      ∑ u : Ω, ((C.y11 u - C.y01 u) - (C.y10 u - C.y00 u)) * unitPosterior μ C.e u := by
  have h1 : (FirstOrderContrast.mk C.y01 C.y11 C.e C.e).IsCounterfactual := rfl
  have h2 : (FirstOrderContrast.mk C.y00 C.y10 C.e C.e).IsCounterfactual := rfl
  simp only [toSecondOrderContrast, SecondOrderContrast.eval_def]
  rw [FirstOrderContrast.eval_eq_sum_of_isCounterfactual μ h1,
    FirstOrderContrast.eval_eq_sum_of_isCounterfactual μ h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end SecondOrderCausalContrast

/-- Category (4) of Definition 9: a **second-order causal-spurious
contrast** $\mathcal{C}^2(C_0, C_1, E_0, E_1)$. -/
structure SecondOrderSpuriousContrast (Ω : Type*) where
  /-- Baseline potential outcome $Y_{C_0}$. -/
  c0 : Ω → ℝ
  /-- Comparison potential outcome $Y_{C_1}$. -/
  c1 : Ω → ℝ
  /-- Baseline conditioning event $E_0$. -/
  e0 : Set Ω
  /-- Comparison conditioning event $E_1$. -/
  e1 : Set Ω

namespace SecondOrderSpuriousContrast

variable {Ω : Type*}

/-- Underlying `SecondOrderContrast`. -/
def toSecondOrderContrast (C : SecondOrderSpuriousContrast Ω) : SecondOrderContrast Ω :=
  ⟨⟨C.c0, C.c1, C.e1, C.e1⟩, ⟨C.c0, C.c1, C.e0, C.e0⟩⟩

/-- Structural basis expansion matching Definition 9(4). -/
theorem eval_eq_sum_unitPosterior [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (C : SecondOrderSpuriousContrast Ω) :
    C.toSecondOrderContrast.eval μ =
      ∑ u : Ω, (C.c1 u - C.c0 u) * (unitPosterior μ C.e1 u - unitPosterior μ C.e0 u) := by
  have h1 : (FirstOrderContrast.mk C.c0 C.c1 C.e1 C.e1).IsCounterfactual := rfl
  have h2 : (FirstOrderContrast.mk C.c0 C.c1 C.e0 C.e0).IsCounterfactual := rfl
  simp only [toSecondOrderContrast, SecondOrderContrast.eval_def]
  rw [FirstOrderContrast.eval_eq_sum_of_isCounterfactual μ h1,
    FirstOrderContrast.eval_eq_sum_of_isCounterfactual μ h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end SecondOrderSpuriousContrast

/-- A general third-order contrast formed as the difference of two second-order contrasts. -/
@[ext]
structure ThirdOrderContrast (Ω : Type*) where
  /-- Leading second-order contrast. -/
  ca : SecondOrderContrast Ω
  /-- Subtracted second-order contrast. -/
  cb : SecondOrderContrast Ω

namespace ThirdOrderContrast

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Evaluation `C.ca.eval μ - C.cb.eval μ` of a third-order contrast `C` under `μ`. -/
noncomputable def eval (μ : Measure Ω) (C : ThirdOrderContrast Ω) : ℝ :=
  C.ca.eval μ - C.cb.eval μ

theorem eval_def (μ : Measure Ω) (C : ThirdOrderContrast Ω) :
    C.eval μ = C.ca.eval μ - C.cb.eval μ := rfl

end ThirdOrderContrast

/-- Category (5) of Definition 9: a **third-order
causal-causal-spurious contrast** $\mathcal{C}^3(C_0, C_1, C, C', E_0, E_1)$. -/
structure ThirdOrderCausalSpuriousContrast (Ω : Type*) where
  /-- Potential outcome $Y_{C_0, C}$. -/
  y00 : Ω → ℝ
  /-- Potential outcome $Y_{C_1, C}$. -/
  y10 : Ω → ℝ
  /-- Potential outcome $Y_{C_0, C'}$. -/
  y01 : Ω → ℝ
  /-- Potential outcome $Y_{C_1, C'}$. -/
  y11 : Ω → ℝ
  /-- Baseline conditioning event $E_0$. -/
  e0 : Set Ω
  /-- Comparison conditioning event $E_1$. -/
  e1 : Set Ω

namespace ThirdOrderCausalSpuriousContrast

variable {Ω : Type*}

/-- Underlying `ThirdOrderContrast` comparing the causal-causal contrast on `e1` vs. `e0`. -/
def toThirdOrderContrast (C : ThirdOrderCausalSpuriousContrast Ω) : ThirdOrderContrast Ω :=
  ⟨(SecondOrderCausalContrast.mk C.y00 C.y10 C.y01 C.y11 C.e1).toSecondOrderContrast,
   (SecondOrderCausalContrast.mk C.y00 C.y10 C.y01 C.y11 C.e0).toSecondOrderContrast⟩

/-- Structural basis expansion matching Definition 9(5) and Eq. (50). -/
theorem eval_eq_sum_unitPosterior [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (C : ThirdOrderCausalSpuriousContrast Ω) :
    C.toThirdOrderContrast.eval μ =
      ∑ u : Ω, ((C.y11 u - C.y01 u) - (C.y10 u - C.y00 u)) *
        (unitPosterior μ C.e1 u - unitPosterior μ C.e0 u) := by
  simp only [toThirdOrderContrast, ThirdOrderContrast.eval_def]
  rw [SecondOrderCausalContrast.eval_eq_sum_unitPosterior,
    SecondOrderCausalContrast.eval_eq_sum_unitPosterior, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end ThirdOrderCausalSpuriousContrast

/-! ### Causal Diagrams for Fig. 1(b) and Fig. 2(b) (`Digraph` and Back-Door Criterion) -/

private theorem isAcyclic_of_rank {V : Type*} {D : Digraph V} (rk : V → ℕ)
    (hstep : ∀ {a b}, D.Adj a b → rk a < rk b) : D.IsAcyclic := by
  have hlt : ∀ {a b}, TransGen D.Adj a b → rk a < rk b := by
    intro a b hab
    induction hab with
    | single h => exact hstep h
    | tail _ h ih => exact ih.trans (hstep h)
  exact fun v hvv ↦ (hlt hvv).false

/-- Endogenous vertex set $\{Z, X, Y\}$ of the confounded causal diagram in Fig. 1(b). -/
inductive ConfoundedVar | Z | X | Y
  deriving DecidableEq

/-- Causal diagram $Z \to X$, $Z \to Y$, $X \to Y$ of Fig. 1(b). -/
def confoundedDigraph : Digraph ConfoundedVar where
  Adj u v := (u = .Z ∧ v = .X) ∨ (u = .Z ∧ v = .Y) ∨ (u = .X ∧ v = .Y)

@[simp]
theorem confoundedDigraph_adj (u v : ConfoundedVar) :
    confoundedDigraph.Adj u v ↔
      (u = .Z ∧ v = .X) ∨ (u = .Z ∧ v = .Y) ∨ (u = .X ∧ v = .Y) := Iff.rfl

/-- `confoundedDigraph` is a directed acyclic graph. -/
theorem isAcyclic_confoundedDigraph : confoundedDigraph.IsAcyclic := by
  let rk : ConfoundedVar → ℕ := fun | .Z => 0 | .X => 1 | .Y => 2
  refine isAcyclic_of_rank rk ?_
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `{Z}` satisfies Pearl's graphical back-door criterion relative to `({X}, {Y})` in Fig. 1(b). -/
theorem isBackDoorSet_confoundedDigraph :
    confoundedDigraph.IsBackDoorSet {.X} {.Y} {.Z} := by
  let rk : ConfoundedVar → ℕ := fun | .Z => 0 | .X => 1 | .Y => 2
  have hstep : ∀ {a b}, confoundedDigraph.Adj a b → rk a < rk b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; rintro z rfl ⟨x, rfl, hxz⟩
    have hle : ∀ {a b}, ReflTransGen confoundedDigraph.Adj a b → rk a ≤ rk b := by
      intro a b h
      induction h with | refl => exact le_rfl | tail _ h ih => exact ih.trans (hstep h).le
    exact absurd (hle hxz) (by decide)
  · rintro ⟨x, rfl, y, rfl, w, hw⟩
    cases w with
    | consFwd h₁ _ => exact h₁.1 rfl
    | consBwd h₁ _ =>
      rcases h₁.2 with ⟨rfl, _⟩ | ⟨_, hxy⟩ | ⟨_, hxy⟩
      exacts [hw.2.start_notMem rfl, ConfoundedVar.noConfusion hxy, ConfoundedVar.noConfusion hxy]

/-- Endogenous vertex set $\{Z, X, W, Y\}$ of the Standard Fairness Model causal diagram in
Fig. 2(b). -/
inductive SFMVar | Z | X | W | Y
  deriving DecidableEq

/-- Causal diagram $Z \to \{X, W, Y\}$, $X \to \{W, Y\}$, $W \to Y$ of Fig. 2(b). -/
def sfmDigraph : Digraph SFMVar where
  Adj u v :=
    (u = .Z ∧ (v = .X ∨ v = .W ∨ v = .Y)) ∨
    (u = .X ∧ (v = .W ∨ v = .Y)) ∨
    (u = .W ∧ v = .Y)

@[simp]
theorem sfmDigraph_adj (u v : SFMVar) :
    sfmDigraph.Adj u v ↔
      (u = .Z ∧ (v = .X ∨ v = .W ∨ v = .Y)) ∨
      (u = .X ∧ (v = .W ∨ v = .Y)) ∨
      (u = .W ∧ v = .Y) := Iff.rfl

/-- `sfmDigraph` is a directed acyclic graph. -/
theorem isAcyclic_sfmDigraph : sfmDigraph.IsAcyclic := by
  let rk : SFMVar → ℕ := fun | .Z => 0 | .X => 1 | .W => 2 | .Y => 3
  refine isAcyclic_of_rank rk ?_
  rintro a b (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `{Z}` satisfies Pearl's graphical back-door criterion relative to `({X}, {Y})` in Fig. 2(b). -/
theorem isBackDoorSet_sfmDigraph :
    sfmDigraph.IsBackDoorSet {.X} {.Y} {.Z} := by
  let rk : SFMVar → ℕ := fun | .Z => 0 | .X => 1 | .W => 2 | .Y => 3
  have hstep : ∀ {a b}, sfmDigraph.Adj a b → rk a < rk b := by
    rintro a b (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; rintro z rfl ⟨x, rfl, hxz⟩
    have hle : ∀ {a b}, ReflTransGen sfmDigraph.Adj a b → rk a ≤ rk b := by
      intro a b h
      induction h with | refl => exact le_rfl | tail _ h ih => exact ih.trans (hstep h).le
    exact absurd (hle hxz) (by decide)
  · rintro ⟨x, rfl, y, rfl, w, hw⟩
    cases w with
    | consFwd h₁ _ => exact h₁.1 rfl
    | consBwd h₁ _ =>
      rcases h₁.2 with ⟨rfl, _⟩ | ⟨_, hxw | hxy⟩ | ⟨_, hxy⟩
      exacts [hw.2.start_notMem rfl, SFMVar.noConfusion hxw, SFMVar.noConfusion hxy,
        SFMVar.noConfusion hxy]

end Papers.arxiv_2411_08861
