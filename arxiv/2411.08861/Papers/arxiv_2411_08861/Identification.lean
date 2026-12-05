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

public import Papers.arxiv_2411_08861.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Nonparametric Identification of `x`-Specific Potential Outcomes and Log-Risk Functionals

Formalizes Appendix E.1 (`\label{appendix:id-est}`, Eqs. (51)--(57)) and log-risk identification
Eq. (102) from Drago Plečko, *Interaction Testing in Variation
Analysis* (`arXiv:2411.08861v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08861.condProb_eq_div`, `condExpEvent_eq_div`.
* `Papers.arxiv_2411_08861.StandardFairnessModel.obsProb*`, `obsMeanYXZW`, `obsNestedMean`,
  `obsNestedLogMean`, `poRiskNested_condExpEvent_eq_poExp`,
  `poRiskNested_condExpEvent_univ_eq_poExpMarginal`.
* `Papers.arxiv_2411_08861.StandardFairnessModel.psiFunctional`, `psiLogRiskFunctional`,
  `poExp_eq_psiFunctional`, `logRiskExp_eq_psiLogRiskFunctional`, and contrast corollaries.
* `Papers.arxiv_2411_08861.witnessSFM`, `witnessMeasure`, `witnessSFM_isMarkovian`,
  `witnessSFM_poExp_eq_psiFunctional`, `witnessSFM_xDEIE_ne_zero`, `witnessSFM_tv_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2411_08861

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

/-! ### Conditional Probability and Expectation Ratio Helpers -/

/-- On a measurable conditioning event `E`, `condProb μ A E = μ.real (A ∩ E) / μ.real E`. -/
theorem condProb_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) {E : Set Ω}
    (hE : MeasurableSet E) : condProb μ A E = μ.real (A ∩ E) / μ.real E := by
  rw [condProb_def, measureReal_def, cond_apply hE, Set.inter_comm, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def]

/-- On a measurable conditioning event `E`, `condExpEvent μ Y E = (∫ ω in E, Y ω ∂μ) / μ.real E`. -/
theorem condExpEvent_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ)
    {E : Set Ω} (hE : MeasurableSet E) : condExpEvent μ Y E = (∫ ω in E, Y ω ∂μ) / μ.real E := by
  rw [condExpEvent_eq_setAverage μ Y hE, setAverage_eq, smul_eq_mul, inv_mul_eq_div]
private theorem condExpEvent_indicator_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) :
    condExpEvent μ (A.indicator 1) E = condProb μ A E := by
  rw [condExpEvent_eq_div μ _ hE, condProb_eq_div μ A hE, integral_indicator hA,
    Measure.restrict_restrict hA]; simp [measureReal_def]
private theorem condExpEvent_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (G : ι → Ω → ℝ) {E : Set Ω} (hE : MeasurableSet E)
    (hG : ∀ i ∈ s, IntegrableOn (G i) E μ) :
    condExpEvent μ (fun ω ↦ ∑ i ∈ s, G i ω) E = ∑ i ∈ s, condExpEvent μ (G i) E := by
  rw [condExpEvent_eq_div μ _ hE, integral_finsetSum s hG, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ (condExpEvent_eq_div μ (G i) hE).symm
private theorem sum_condProb_partition {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → α} (hf : Measurable f) {E : Set Ω} (hE : MeasurableSet E) (hμE : μ E ≠ 0) :
    ∑ a : α, condProb μ {ω | f ω = a} E = 1 := by
  have hreal : μ.real E ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hμE (measure_ne_top μ E)).ne'
  simp_rw [condProb_eq_div μ _ hE, ← Finset.sum_div]; rw [div_eq_one_iff_eq hreal]
  let t : Finset α := Finset.univ
  have hU : (⋃ a ∈ t, {ω | f ω = a} ∩ E) = E := by ext ω; simp [t]
  have hD : (t : Set α).PairwiseDisjoint (fun a ↦ {ω | f ω = a} ∩ E) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hM : ∀ a ∈ t, MeasurableSet ({ω | f ω = a} ∩ E) :=
    fun a _ ↦ (hf (measurableSet_singleton a)).inter hE
  simpa [t] using (measureReal_biUnion_finset hD hM).symm.trans (by rw [hU])

namespace StandardFairnessModel
variable {Ω ZVal XVal WVal UZ UX UW UY : Type*}
  (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY)

/-! ### Part 1: Observational Probability, Regression, and Functional Primitives -/

section ObservationalPrimitives

/-- **Equation (53) (pointwise)**: on `M.eventXZ x_z z`, $Y_{x_y, W_{x_w}}$ un-nests over $w$. -/
theorem poYNested_eq_sum_poYXZW_mul_ite [Fintype WVal] [DecidableEq WVal]
    (x_y x_w x_z : XVal) (z : ZVal) {ω : Ω} (hω : ω ∈ M.eventXZ x_z z) :
    M.poYNested x_y x_w ω =
      ∑ w : WVal, M.poYXZW x_y z w ω * (if M.poWXZ x_w z ω = w then 1 else 0) := by
  rw [← M.poYNestedZ_obsZ x_y x_w ω, hω.2, M.poYNestedZ_apply, ← M.poYXZW_apply]; simp

variable [MeasurableSpace Ω]

/-- Marginal observational probability $\mathbb{P}_\mu(X = x)$. -/
noncomputable def obsProbX (μ : Measure Ω) (x : XVal) : ℝ := μ.real (M.eventX x)
/-- Marginal observational probability $\mathbb{P}_\mu(Z = z)$. -/
noncomputable def obsProbZ (μ : Measure Ω) (z : ZVal) : ℝ := μ.real (M.eventZ z)
/-- Joint observational probability $\mathbb{P}_\mu(X = x, Z = z)$. -/
noncomputable def obsProbXZ (μ : Measure Ω) (x : XVal) (z : ZVal) : ℝ := μ.real (M.eventXZ x z)
/-- Joint observational probability $\mathbb{P}_\mu(Z = z, W = w)$. -/
noncomputable def obsProbZW (μ : Measure Ω) (z : ZVal) (w : WVal) : ℝ :=
  μ.real {ω | M.obsZ ω = z ∧ M.obsW ω = w}
/-- Joint observational probability $\mathbb{P}_\mu(X = x, Z = z, W = w)$. -/
noncomputable def obsProbXZW (μ : Measure Ω) (x : XVal) (z : ZVal) (w : WVal) : ℝ :=
  μ.real (M.eventXZW x z w)
/-- Conditional observational probability $\mathbb{P}_\mu(Z = z \mid X = x)$. -/
noncomputable def obsProbZCondX (μ : Measure Ω) (z : ZVal) (x : XVal) : ℝ :=
  condProb μ (M.eventZ z) (M.eventX x)
/-- Conditional propensity $\mathbb{P}_\mu(X = x \mid Z = z)$. -/
noncomputable def obsProbXCondZ (μ : Measure Ω) (x : XVal) (z : ZVal) : ℝ :=
  condProb μ (M.eventX x) (M.eventZ z)
/-- Conditional mediator probability $\mathbb{P}_\mu(W = w \mid X = x, Z = z)$. -/
noncomputable def obsProbWCondXZ (μ : Measure Ω) (w : WVal) (x : XVal) (z : ZVal) : ℝ :=
  condProb μ {ω | M.obsW ω = w} (M.eventXZ x z)
/-- Conditional propensity $\mathbb{P}_\mu(X = x \mid Z = z, W = w)$. -/
noncomputable def obsProbXCondZW (μ : Measure Ω) (x : XVal) (z : ZVal) (w : WVal) : ℝ :=
  condProb μ (M.eventX x) {ω | M.obsZ ω = z ∧ M.obsW ω = w}
/-- Observational outcome regression $\mu(x, z, w) := \mathbb{E}[Y \mid X = x, Z = z, W = w]$. -/
noncomputable def obsMeanYXZW (μ : Measure Ω) (x : XVal) (z : ZVal) (w : WVal) : ℝ :=
  condExpEvent μ M.obsY (M.eventXZW x z w)
/-- Nested conditional outcome mean $\mathbb{E}[\mu(x_y, Z, W) \mid x_w, Z]$ (Eq. (98)). -/
noncomputable def obsNestedMean (μ : Measure Ω) [Fintype WVal] (x_y x_w : XVal) (z : ZVal) : ℝ :=
  ∑ w : WVal, M.obsMeanYXZW μ x_y z w * M.obsProbWCondXZ μ w x_w z
/-- Nested conditional log-risk mean $\mathbb{E}[\log \mu(x_y, Z, W) \mid x_w, Z]$ (Eq. (114)). -/
noncomputable def obsNestedLogMean (μ : Measure Ω) [Fintype WVal]
    (x_y x_w : XVal) (z : ZVal) : ℝ :=
  ∑ w : WVal, Real.log (M.obsMeanYXZW μ x_y z w) * M.obsProbWCondXZ μ w x_w z
/-- Identification functional $\psi(x_y, x_w, x_z)$. -/
noncomputable def psiFunctional (μ : Measure Ω) [Fintype ZVal] [Fintype WVal]
    (x_y x_w x_z : XVal) : ℝ :=
  ∑ z : ZVal, ∑ w : WVal,
    M.obsMeanYXZW μ x_y z w * M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z
/-- Log-risk identification functional $\psi_{\mathrm{lr}}$. -/
noncomputable def psiLogRiskFunctional (μ : Measure Ω) [Fintype ZVal] [Fintype WVal]
    (x_y x_w x_z : XVal) : ℝ :=
  ∑ z : ZVal, ∑ w : WVal,
    Real.log (M.obsMeanYXZW μ x_y z w) * M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z

section DefLemmas
variable (μ : Measure Ω) (x x_y x_w x_z : XVal) (z : ZVal) (w : WVal)
theorem obsProbX_def : M.obsProbX μ x = μ.real (M.eventX x) := rfl
theorem obsProbZ_def : M.obsProbZ μ z = μ.real (M.eventZ z) := rfl
theorem obsProbXZ_def : M.obsProbXZ μ x z = μ.real (M.eventXZ x z) := rfl
theorem obsProbZW_def : M.obsProbZW μ z w = μ.real {ω | M.obsZ ω = z ∧ M.obsW ω = w} := rfl
theorem obsProbXZW_def : M.obsProbXZW μ x z w = μ.real (M.eventXZW x z w) := rfl
theorem obsProbZCondX_def : M.obsProbZCondX μ z x = condProb μ (M.eventZ z) (M.eventX x) := rfl
theorem obsProbXCondZ_def : M.obsProbXCondZ μ x z = condProb μ (M.eventX x) (M.eventZ z) := rfl
theorem obsProbWCondXZ_def :
    M.obsProbWCondXZ μ w x z = condProb μ {ω | M.obsW ω = w} (M.eventXZ x z) := rfl
theorem obsProbXCondZW_def :
    M.obsProbXCondZW μ x z w = condProb μ (M.eventX x) {ω | M.obsZ ω = z ∧ M.obsW ω = w} := rfl
theorem obsMeanYXZW_def : M.obsMeanYXZW μ x z w = condExpEvent μ M.obsY (M.eventXZW x z w) := rfl
theorem obsNestedMean_def [Fintype WVal] : M.obsNestedMean μ x_y x_w z =
    ∑ w : WVal, M.obsMeanYXZW μ x_y z w * M.obsProbWCondXZ μ w x_w z := rfl
theorem obsNestedLogMean_def [Fintype WVal] : M.obsNestedLogMean μ x_y x_w z =
    ∑ w : WVal, Real.log (M.obsMeanYXZW μ x_y z w) * M.obsProbWCondXZ μ w x_w z := rfl
theorem psiFunctional_def [Fintype ZVal] [Fintype WVal] : M.psiFunctional μ x_y x_w x_z =
    ∑ z : ZVal, ∑ w : WVal,
      M.obsMeanYXZW μ x_y z w * M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z := rfl
theorem psiLogRiskFunctional_def [Fintype ZVal] [Fintype WVal] :
    M.psiLogRiskFunctional μ x_y x_w x_z = ∑ z : ZVal, ∑ w : WVal,
      Real.log (M.obsMeanYXZW μ x_y z w) * M.obsProbWCondXZ μ w x_w z *
        M.obsProbZCondX μ z x_z := rfl
end DefLemmas

theorem psiFunctional_eq_sum_obsNestedMean (μ : Measure Ω) [Fintype ZVal] [Fintype WVal]
    (x_y x_w x_z : XVal) : M.psiFunctional μ x_y x_w x_z =
      ∑ z : ZVal, M.obsNestedMean μ x_y x_w z * M.obsProbZCondX μ z x_z := by
  simp_rw [psiFunctional, obsNestedMean, Finset.sum_mul]
theorem psiLogRiskFunctional_eq_sum_obsNestedLogMean (μ : Measure Ω) [Fintype ZVal] [Fintype WVal]
    (x_y x_w x_z : XVal) : M.psiLogRiskFunctional μ x_y x_w x_z =
      ∑ z : ZVal, M.obsNestedLogMean μ x_y x_w z * M.obsProbZCondX μ z x_z := by
  simp_rw [psiLogRiskFunctional, obsNestedLogMean, Finset.sum_mul]

/-- Outcome consistency on `M.eventXZW x_y z w`. -/
theorem obsMeanYXZW_eq_condExpEvent_poYXZW (μ : Measure Ω) (x_y : XVal) (z : ZVal) (w : WVal) :
    M.obsMeanYXZW μ x_y z w = condExpEvent μ (M.poYXZW x_y z w) (M.eventXZW x_y z w) :=
  condExpEvent_congr fun _ ⟨rfl, rfl, rfl⟩ ↦ rfl

theorem obsProbZCondX_eq_div (μ : Measure Ω) (z : ZVal) {x : XVal}
    (hX : MeasurableSet (M.eventX x)) :
    M.obsProbZCondX μ z x = M.obsProbXZ μ x z / M.obsProbX μ x := by
  have hI : M.eventZ z ∩ M.eventX x = M.eventXZ x z := by ext ω; simp [and_comm]
  rw [obsProbZCondX_def, condProb_eq_div μ _ hX, hI, obsProbXZ_def, obsProbX_def]
theorem obsProbXCondZ_eq_div (μ : Measure Ω) (x : XVal) {z : ZVal}
    (hZ : MeasurableSet (M.eventZ z)) :
    M.obsProbXCondZ μ x z = M.obsProbXZ μ x z / M.obsProbZ μ z := by
  rw [obsProbXCondZ_def, condProb_eq_div μ _ hZ]; rfl
theorem obsProbWCondXZ_eq_div (μ : Measure Ω) (w : WVal) {x : XVal} {z : ZVal}
    (hXZ : MeasurableSet (M.eventXZ x z)) :
    M.obsProbWCondXZ μ w x z = M.obsProbXZW μ x z w / M.obsProbXZ μ x z := by
  have hI : {ω | M.obsW ω = w} ∩ M.eventXZ x z = M.eventXZW x z w := by
    ext ω; simp [and_left_comm, and_comm]
  rw [obsProbWCondXZ_def, condProb_eq_div μ _ hXZ, hI, obsProbXZW_def, obsProbXZ_def]
theorem obsProbXCondZW_eq_div (μ : Measure Ω) (x : XVal) {z : ZVal} {w : WVal}
    (hZW : MeasurableSet {ω | M.obsZ ω = z ∧ M.obsW ω = w}) :
    M.obsProbXCondZW μ x z w = M.obsProbXZW μ x z w / M.obsProbZW μ z w := by
  rw [obsProbXCondZW_def, condProb_eq_div μ _ hZW]; rfl

/-- Joint-probability ratio expansion matching Eq. (79) of Appendix E.2. -/
theorem obsProbWCondXZ_mul_obsProbZCondX_div_eq (μ : Measure Ω) (x_y : XVal) {x_w x_z : XVal}
    {z : ZVal} (w : WVal) (hXZ : MeasurableSet (M.eventXZ x_w z))
    (hX : MeasurableSet (M.eventX x_z)) :
    M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z / M.obsProbXZW μ x_y z w =
      (M.obsProbXZW μ x_w z w * M.obsProbXZ μ x_z z) /
        (M.obsProbXZ μ x_w z * M.obsProbX μ x_z * M.obsProbXZW μ x_y z w) := by
  rw [M.obsProbWCondXZ_eq_div μ w hXZ, M.obsProbZCondX_eq_div μ z hX]; ring

/-- Propensity-ratio Bayes identity matching Eqs. (78)--(80) of Appendix E.2. -/
theorem obsProbWCondXZ_mul_obsProbZCondX_div_obsProbXZW (μ : Measure Ω) (x_y : XVal)
    {x_w x_z : XVal} {z : ZVal} {w : WVal}
    (hXZ : MeasurableSet (M.eventXZ x_w z)) (hX : MeasurableSet (M.eventX x_z))
    (hZ : MeasurableSet (M.eventZ z)) (hZW : MeasurableSet {ω | M.obsZ ω = z ∧ M.obsW ω = w})
    (hpZ : M.obsProbZ μ z ≠ 0) (hpZW : M.obsProbZW μ z w ≠ 0) :
    M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z / M.obsProbXZW μ x_y z w =
      (1 / M.obsProbX μ x_z) * (M.obsProbXCondZ μ x_z z / M.obsProbXCondZ μ x_w z) *
        (M.obsProbXCondZW μ x_w z w / M.obsProbXCondZW μ x_y z w) := by
  rw [M.obsProbWCondXZ_eq_div μ w hXZ, M.obsProbZCondX_eq_div μ z hX,
    M.obsProbXCondZ_eq_div μ x_z hZ, M.obsProbXCondZ_eq_div μ x_w hZ,
    M.obsProbXCondZW_eq_div μ x_w hZW, M.obsProbXCondZW_eq_div μ x_y hZW,
    div_div_div_cancel_right₀ hpZ, div_div_div_cancel_right₀ hpZW]; ring

/-- Mediator-term Bayes ratio identity matching Eqs. (84)--(85) of Appendix E.2. -/
theorem obsProbZCondX_div_obsProbXZ (μ : Measure Ω) (x_w : XVal) {x_z : XVal} {z : ZVal}
    (hX : MeasurableSet (M.eventX x_z)) (hZ : MeasurableSet (M.eventZ z))
    (hpZ : M.obsProbZ μ z ≠ 0) :
    M.obsProbZCondX μ z x_z / M.obsProbXZ μ x_w z =
      (1 / M.obsProbX μ x_z) * (M.obsProbXCondZ μ x_z z / M.obsProbXCondZ μ x_w z) := by
  rw [M.obsProbZCondX_eq_div μ z hX, M.obsProbXCondZ_eq_div μ x_z hZ,
    M.obsProbXCondZ_eq_div μ x_w hZ, div_div_div_cancel_right₀ hpZ]; ring

/-- Finite-partition normalization $\sum_z \mathbb{P}_\mu(Z = z \mid X = x) = 1$. -/
theorem sum_obsProbZCondX (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ZVal] [MeasurableSpace ZVal]
    [MeasurableSingletonClass ZVal] [MeasurableSpace XVal] [MeasurableSingletonClass XVal]
    (hX : Measurable M.obsX) (hZ : Measurable M.obsZ) {x : XVal} (hμX : μ (M.eventX x) ≠ 0) :
    ∑ z : ZVal, M.obsProbZCondX μ z x = 1 :=
  sum_condProb_partition μ hZ (hX (measurableSet_singleton x)) hμX

/-- Finite-partition normalization $\sum_w \mathbb{P}_\mu(W = w \mid X = x, Z = z) = 1$. -/
theorem sum_obsProbWCondXZ (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype WVal]
    [MeasurableSpace ZVal] [MeasurableSingletonClass ZVal] [MeasurableSpace XVal]
    [MeasurableSingletonClass XVal] [MeasurableSpace WVal] [MeasurableSingletonClass WVal]
    (hX : Measurable M.obsX) (hZ : Measurable M.obsZ) (hW : Measurable M.obsW)
    {x : XVal} {z : ZVal} (hμXZ : μ (M.eventXZ x z) ≠ 0) :
    ∑ w : WVal, M.obsProbWCondXZ μ w x z = 1 :=
  sum_condProb_partition μ hW
    ((hX (measurableSet_singleton x)).inter (hZ (measurableSet_singleton z))) hμXZ

end ObservationalPrimitives

/-! ### Part 2: Unconditional Proof of Identification Equations (52)--(57) and Eq. (102) -/

section MarkovianIdentification
variable {M} [mΩ : MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSpace XVal]
  [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW]
  [MeasurableSpace UY] {μ : Measure Ω}

theorem IsMarkovian.measurable_poWXZ_biSup (hM : M.IsMarkovian μ) {S : Set (Fin 4)} (h2 : 2 ∈ S)
    (x : XVal) (z : ZVal) : Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] (M.poWXZ x z) := by
  have hfW := hM.measurable_fW; have huW := hM.measurable_uW_biSup h2
  let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  exact hfW.comp (measurable_const.prodMk (measurable_const.prodMk huW))
theorem IsMarkovian.measurable_poYXZW_biSup (hM : M.IsMarkovian μ) {S : Set (Fin 4)} (h3 : 3 ∈ S)
    (x : XVal) (z : ZVal) (w : WVal) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] (M.poYXZW x z w) := by
  have hfY := hM.measurable_fY; have huY := hM.measurable_uY_biSup h3
  let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  exact hfY.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk huY)))
theorem IsMarkovian.measurable_poWXZ (hM : M.IsMarkovian μ) (x : XVal) (z : ZVal) :
    Measurable (M.poWXZ x z) :=
  (hM.measurable_poWXZ_biSup (Set.mem_univ 2) x z).mono (hM.biSup_le _) le_rfl
theorem IsMarkovian.measurable_poYXZW (hM : M.IsMarkovian μ) (x : XVal) (z : ZVal) (w : WVal) :
    Measurable (M.poYXZW x z w) :=
  (hM.measurable_poYXZW_biSup (Set.mem_univ 3) x z w).mono (hM.biSup_le _) le_rfl

private theorem indep_exog_finsets (hM : M.IsMarkovian μ) {S T : Finset (Fin 4)}
    (hST : Disjoint S T) : Indep (⨆ i ∈ (S : Set (Fin 4)), M.exogMeasurableSpace i)
      (⨆ i ∈ (T : Set (Fin 4)), M.exogMeasurableSpace i) μ :=
  hM.indep_biSup_disjoint (Finset.disjoint_coe.mpr hST)
private theorem measurableSet_eventXZ_biSup [MeasurableSingletonClass ZVal]
    [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ) {S : Set (Fin 4)}
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (x : XVal) (z : ZVal) :
    MeasurableSet[⨆ i ∈ S, M.exogMeasurableSpace i] (M.eventXZ x z) :=
  (hM.measurable_obsX_biSup h0 h1 (measurableSet_singleton x)).inter
    (hM.measurable_obsZ_biSup h0 (measurableSet_singleton z))
private theorem nonempty_of_isMarkovian (hM : M.IsMarkovian μ) : Nonempty Ω := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  by_contra h; rw [not_nonempty_iff] at h
  exact one_ne_zero (measure_univ (μ := μ).symm.trans
    (by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]))
private theorem eventXZ_ne_zero_of_overlap (hM : M.IsMarkovian μ)
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0) (x : XVal) (z : ZVal) :
    μ (M.eventXZ x z) ≠ 0 := by
  obtain ⟨ω₀⟩ := nonempty_of_isMarkovian hM
  exact fun hZero ↦ hOverlap x z (M.obsW ω₀) (measure_mono_null
    (show M.eventXZW x z (M.obsW ω₀) ⊆ M.eventXZ x z from fun _ hω ↦ ⟨hω.1, hω.2.1⟩) hZero)
private theorem eventX_ne_zero_of_overlap (hM : M.IsMarkovian μ)
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0) (x : XVal) : μ (M.eventX x) ≠ 0 := by
  obtain ⟨ω₀⟩ := nonempty_of_isMarkovian hM
  exact fun hZero ↦ eventXZ_ne_zero_of_overlap hM hOverlap x (M.obsZ ω₀)
    (measure_mono_null (show M.eventXZ x (M.obsZ ω₀) ⊆ M.eventX x from fun _ hω ↦ hω.1) hZero)

private theorem integrable_of_obsZ_poW [Finite ZVal] [MeasurableSingletonClass ZVal]
    [Finite WVal] [MeasurableSingletonClass WVal] (hM : M.IsMarkovian μ) (x_w : XVal)
    (F : ZVal → WVal → Ω → ℝ) (hF : ∀ z w, Integrable (F z w) μ) :
    Integrable (fun ω ↦ F (M.obsZ ω) (M.poW x_w ω) ω) μ := by
  classical
  cases nonempty_fintype ZVal; cases nonempty_fintype WVal
  have hEq : (fun ω ↦ F (M.obsZ ω) (M.poW x_w ω) ω) = fun ω ↦ ∑ z : ZVal, ∑ w : WVal,
      ({ω' | M.obsZ ω' = z ∧ M.poW x_w ω' = w}.indicator (F z w) ω) := by
    ext ω; simp [Set.indicator_apply, ite_and]
  rw [hEq]
  exact integrable_finsetSum _ fun z _ ↦ integrable_finsetSum _ fun w _ ↦
    (hF z w).indicator ((hM.measurable_obsZ (measurableSet_singleton z)).inter
      (hM.measurable_poW x_w (measurableSet_singleton w)))

/-- Integrability of `M.poYNested x_y x_w` from cellwise integrability of `M.poYXZW x_y z w`. -/
theorem IsMarkovian.integrable_poYNested [Finite ZVal] [MeasurableSingletonClass ZVal]
    [Finite WVal] [MeasurableSingletonClass WVal] (hM : M.IsMarkovian μ) {x_y x_w : XVal}
    (hInt : ∀ z w, Integrable (M.poYXZW x_y z w) μ) : Integrable (M.poYNested x_y x_w) μ :=
  integrable_of_obsZ_poW hM x_w (M.poYXZW x_y) hInt

private theorem measurableSet_eventXZ [MeasurableSingletonClass ZVal]
    [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ) (x : XVal) (z : ZVal) :
    MeasurableSet (M.eventXZ x z) :=
  (hM.measurable_obsX (measurableSet_singleton x)).inter
    (hM.measurable_obsZ (measurableSet_singleton z))
private theorem measurableSet_poWXZ_eq [MeasurableSingletonClass WVal] (hM : M.IsMarkovian μ)
    (x : XVal) (z : ZVal) (w : WVal) : MeasurableSet {ω | M.poWXZ x z ω = w} :=
  hM.measurable_poWXZ x z (measurableSet_singleton w)
private theorem condExpEvent_eventX_eq_sum [Fintype ZVal] [MeasurableSingletonClass ZVal]
    [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ) {x_z : XVal}
    (hX : μ (M.eventX x_z) ≠ 0) {Y : Ω → ℝ} (hInt : Integrable Y μ) :
    condExpEvent μ Y (M.eventX x_z) =
      ∑ z : ZVal, condExpEvent μ Y (M.eventXZ x_z z) * M.obsProbZCondX μ z x_z := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  have hXset : MeasurableSet (M.eventX x_z) := hM.measurable_obsX (measurableSet_singleton x_z)
  have hXreal : M.obsProbX μ x_z ≠ 0 := by
    rw [obsProbX_def, measureReal_def]; exact (ENNReal.toReal_pos hX (measure_ne_top μ _)).ne'
  rw [condExpEvent_eq_div μ Y hXset, ← obsProbX_def, div_eq_iff hXreal, Finset.sum_mul]
  have hUnion : (⋃ z : ZVal, M.eventXZ x_z z) = M.eventX x_z := by ext ω; simp
  have hDisj : Pairwise (Disjoint on M.eventXZ x_z) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [← hUnion, integral_iUnion_fintype (measurableSet_eventXZ hM x_z) hDisj
    fun _ ↦ hInt.integrableOn]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [M.obsProbZCondX_eq_div μ z hXset, mul_assoc, div_mul_cancel₀ _ hXreal, obsProbXZ_def,
    condExpEvent_eq_div μ Y (measurableSet_eventXZ hM x_z z)]
  by_cases h0 : μ (M.eventXZ x_z z) = 0
  · simp [measureReal_def, h0, Measure.restrict_eq_zero.mpr h0]
  · exact (div_mul_cancel₀ _
      (by rw [measureReal_def]; exact (ENNReal.toReal_pos h0 (measure_ne_top μ _)).ne')).symm

/-- **Equation (52)**: law of total probability expanding $\mathrm{PO}(x_y, x_w, x_z)$. -/
theorem poExp_eq_sum_condExpEvent_eventXZ [Fintype ZVal] [MeasurableSingletonClass ZVal]
    [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ) {x_y x_w x_z : XVal}
    (hX : μ (M.eventX x_z) ≠ 0) (hInt : Integrable (M.poYNested x_y x_w) μ) :
    M.poExp μ x_y x_w x_z =
      ∑ z : ZVal, condExpEvent μ (M.poYNested x_y x_w) (M.eventXZ x_z z) *
        M.obsProbZCondX μ z x_z :=
  condExpEvent_eventX_eq_sum hM hX hInt

variable [MeasurableSingletonClass ZVal] [MeasurableSingletonClass XVal]
  [MeasurableSingletonClass WVal]

/-- **Equation (53) (stratum expectation)**: un-nesting $Y_{x_y, W_{x_w}}$ on `M.eventXZ x_z z`. -/
theorem condExpEvent_poYNested_eventXZ (hM : M.IsMarkovian μ) [Fintype WVal] [DecidableEq WVal]
    (x_y x_w x_z : XVal) (z : ZVal) (hInt : ∀ w, Integrable (M.poYXZW x_y z w) μ) :
    condExpEvent μ (M.poYNested x_y x_w) (M.eventXZ x_z z) =
      ∑ w : WVal, condExpEvent μ
        (fun ω ↦ M.poYXZW x_y z w ω * (if M.poWXZ x_w z ω = w then 1 else 0))
        (M.eventXZ x_z z) := by
  rw [condExpEvent_congr (fun _ hω ↦ M.poYNested_eq_sum_poYXZW_mul_ite x_y x_w x_z z hω)]
  refine condExpEvent_finsetSum μ Finset.univ _ (measurableSet_eventXZ hM x_z z) fun w _ ↦ ?_
  have hEq : (fun ω ↦ M.poYXZW x_y z w ω * (if M.poWXZ x_w z ω = w then 1 else 0)) =
      {ω | M.poWXZ x_w z ω = w}.indicator (M.poYXZW x_y z w) := by ext ω; simp [Set.indicator_apply]
  rw [hEq]; exact ((hInt w).indicator (measurableSet_poWXZ_eq hM x_w z w)).integrableOn

/-- Exogenous independence of $(X, Z)$ and $W_{x_w, z}$. -/
theorem measure_eventXZ_inter_poWXZ (hM : M.IsMarkovian μ) (x_z x_w : XVal) (z : ZVal) (w : WVal) :
    μ (M.eventXZ x_z z ∩ {ω | M.poWXZ x_w z ω = w}) =
      μ (M.eventXZ x_z z) * μ {ω | M.poWXZ x_w z ω = w} :=
  (Indep_iff _ _ μ).mp (indep_exog_finsets hM (S := {0, 1}) (T := {2}) (by decide)) _ _
    (measurableSet_eventXZ_biSup hM (by simp) (by simp) x_z z)
    (hM.measurable_poWXZ_biSup (by simp) x_w z (measurableSet_singleton w))

/-- **Equations (54)--(55)**: $\mathbb{E}[Y_{x_y, z, w}\,\mathbf{1}(W_{x_w, z} = w) \mid x_z, z] =
\mathbb{E}[Y_{x_y, z, w}]\,\mathbb{P}(W_{x_w, z} = w \mid x_z, z)$. -/
theorem condExpEvent_poYXZW_mul_ite_eventXZ (hM : M.IsMarkovian μ) [DecidableEq WVal]
    (x_y x_w x_z : XVal) (z : ZVal) (w : WVal) :
    condExpEvent μ (fun ω ↦ M.poYXZW x_y z w ω * (if M.poWXZ x_w z ω = w then 1 else 0))
        (M.eventXZ x_z z) =
      M.outcomeRisk μ x_y z w * condProb μ {ω | M.poWXZ x_w z ω = w} (M.eventXZ x_z z) := by
  let S012 : Finset (Fin 4) := {0, 1, 2}; let S3 : Finset (Fin 4) := {3}
  have hY3 : Measurable[⨆ i ∈ (S3 : Set (Fin 4)), M.exogMeasurableSpace i] (M.poYXZW x_y z w) :=
    hM.measurable_poYXZW_biSup (by simp [S3]) x_y z w
  have hIndY := indep_of_indep_of_le_right (indep_exog_finsets hM (S := S012) (T := S3) (by decide))
    (@Measurable.comap_le Ω ℝ _ _ _ hY3)
  have hEA_sub : MeasurableSet[⨆ i ∈ (S012 : Set (Fin 4)), M.exogMeasurableSpace i]
      ({ω | M.poWXZ x_w z ω = w} ∩ M.eventXZ x_z z) :=
    (hM.measurable_poWXZ_biSup (by simp [S012]) x_w z (measurableSet_singleton w)).inter
      (measurableSet_eventXZ_biSup hM (by simp [S012]) (by simp [S012]) x_z z)
  have hXZ := measurableSet_eventXZ hM x_z z; have hW := measurableSet_poWXZ_eq hM x_w z w
  have hEqInd : (fun ω ↦ M.poYXZW x_y z w ω * (if M.poWXZ x_w z ω = w then 1 else 0)) =
      {ω | M.poWXZ x_w z ω = w}.indicator (M.poYXZW x_y z w) := by ext ω; simp [Set.indicator_apply]
  rw [hEqInd, condExpEvent_eq_div μ _ hXZ, integral_indicator hW, Measure.restrict_restrict hW,
    condProb_eq_div μ _ hXZ]
  have hmul := Indep.setIntegral_eq_mul (f := id) (hM.biSup_le _) hIndY
    (hM.measurable_poYXZW x_y z w).aemeasurable hEA_sub aestronglyMeasurable_id
  dsimp only [id_eq] at hmul; rw [hmul, ← outcomeRisk_def]; ring

omit [MeasurableSingletonClass WVal] in
/-- **Equation (55) (marginal outcome independence)**: $\mathbb{E}[Y_{x_y, z, w} \mid x_z, z] =
\mathbb{E}[Y_{x_y, z, w}]$ whenever $\mu(\{X = x_z, Z = z\}) \neq 0$. -/
theorem condExpEvent_poYXZW_eventXZ (hM : M.IsMarkovian μ) (x_y : XVal) {x_z : XVal} {z : ZVal}
    (w : WVal) (hXZ : μ (M.eventXZ x_z z) ≠ 0) :
    condExpEvent μ (M.poYXZW x_y z w) (M.eventXZ x_z z) = M.outcomeRisk μ x_y z w := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  exact condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _)
    (indep_exog_finsets hM (S := {0, 1}) (T := {3}) (by decide))
    (measurableSet_eventXZ_biSup hM (by simp) (by simp) x_z z) hXZ
    (hM.measurable_poYXZW_biSup (by simp) x_y z w)

/-- **Equation (54)**: conditional expectation factorization of
$Y_{x_y, z, w}\,\mathbf{1}(W_{x_w, z} = w)$ given $(X = x_z, Z = z)$. -/
theorem condExpEvent_poYXZW_mul_ite_eq_mul_condExpEvent (hM : M.IsMarkovian μ) [DecidableEq WVal]
    (x_y x_w x_z : XVal) (z : ZVal) (w : WVal) :
    condExpEvent μ (fun ω ↦ M.poYXZW x_y z w ω * (if M.poWXZ x_w z ω = w then 1 else 0))
        (M.eventXZ x_z z) =
      condExpEvent μ (M.poYXZW x_y z w) (M.eventXZ x_z z) *
        condExpEvent μ (fun ω ↦ if M.poWXZ x_w z ω = w then 1 else 0) (M.eventXZ x_z z) := by
  have hXZ := measurableSet_eventXZ hM x_z z
  by_cases h0 : μ (M.eventXZ x_z z) = 0
  · simp [condExpEvent_eq_div _ _ hXZ, measureReal_def, h0]
  · have hInd1 : (fun ω ↦ if M.poWXZ x_w z ω = w then (1 : ℝ) else 0) =
        {ω | M.poWXZ x_w z ω = w}.indicator 1 := by ext ω; simp [Set.indicator_apply]
    rw [condExpEvent_poYXZW_mul_ite_eventXZ hM x_y x_w x_z z w,
      condExpEvent_poYXZW_eventXZ hM x_y w h0, hInd1,
      condExpEvent_indicator_one μ (measurableSet_poWXZ_eq hM x_w z w) hXZ]

/-- **Equation (56) (outcome consistency & back-door ignorability)**: when
$\mu(\{X = x_y, Z = z, W = w\}) \neq 0$, $\mu(x_y, z, w) = p_y(x_y, z, w)$. -/
theorem obsMeanYXZW_eq_outcomeRisk (hM : M.IsMarkovian μ) {x_y : XVal} {z : ZVal} {w : WVal}
    (hXZW : μ (M.eventXZW x_y z w) ≠ 0) :
    M.obsMeanYXZW μ x_y z w = M.outcomeRisk μ x_y z w := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  rw [M.obsMeanYXZW_eq_condExpEvent_poYXZW μ x_y z w]
  exact condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _)
    (indep_exog_finsets hM (S := {0, 1, 2}) (T := {3}) (by decide))
    ((hM.measurable_obsX_biSup (by simp) (by simp) (measurableSet_singleton x_y)).inter
      ((hM.measurable_obsZ_biSup (by simp) (measurableSet_singleton z)).inter
        (hM.measurable_obsW_biSup (by simp) (by simp) (by simp) (measurableSet_singleton w))))
    hXZW (hM.measurable_poYXZW_biSup (by simp) x_y z w)

/-- Marginal mediator ignorability $\mathbb{P}_\mu(W_{x_w, z} = w \mid x_z, z) =
\mathbb{P}_\mu(W_{x_w, z} = w)$. -/
theorem condProb_poWXZ_eventXZ (hM : M.IsMarkovian μ) (x_w : XVal) {x_z : XVal} {z : ZVal}
    (w : WVal) (hXZ : μ (M.eventXZ x_z z) ≠ 0) :
    condProb μ {ω | M.poWXZ x_w z ω = w} (M.eventXZ x_z z) =
      μ.real {ω | M.poWXZ x_w z ω = w} := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  let S2 : Finset (Fin 4) := {2}
  have hW := measurableSet_poWXZ_eq hM x_w z w
  have hW2 : Measurable[⨆ i ∈ (S2 : Set (Fin 4)), M.exogMeasurableSpace i]
      ({ω | M.poWXZ x_w z ω = w}.indicator (1 : Ω → ℝ)) :=
    measurable_const.indicator
      (hM.measurable_poWXZ_biSup (by simp [S2]) x_w z (measurableSet_singleton w))
  rw [← condExpEvent_indicator_one μ hW (measurableSet_eventXZ hM x_z z),
    condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _)
      (indep_exog_finsets hM (S := {0, 1}) (T := S2) (by decide))
      (measurableSet_eventXZ_biSup hM (by simp) (by simp) x_z z) hXZ hW2,
    integral_indicator_one hW]

/-- **Equation (57) (mediator consistency & ignorability)**:
$\mathbb{P}_\mu(W_{x_w, z} = w \mid x_z, z) = \mathbb{P}_\mu(W = w \mid x_w, z)$. -/
theorem condProb_poWXZ_eq_obsProbWCondXZ (hM : M.IsMarkovian μ) {x_w x_z : XVal} {z : ZVal}
    (w : WVal) (hXZ_z : μ (M.eventXZ x_z z) ≠ 0) (hXZ_w : μ (M.eventXZ x_w z) ≠ 0) :
    condProb μ {ω | M.poWXZ x_w z ω = w} (M.eventXZ x_z z) = M.obsProbWCondXZ μ w x_w z := by
  have hXZwSet := measurableSet_eventXZ hM x_w z
  have hInter : {ω | M.obsW ω = w} ∩ M.eventXZ x_w z =
      {ω | M.poWXZ x_w z ω = w} ∩ M.eventXZ x_w z := by
    ext ω; refine ⟨fun ⟨hW, hXZ⟩ ↦ ⟨?_, hXZ⟩, fun ⟨hW, hXZ⟩ ↦ ⟨?_, hXZ⟩⟩ <;>
      · rcases hXZ with ⟨rfl, rfl⟩; exact hW
  rw [condProb_poWXZ_eventXZ hM x_w w hXZ_z, obsProbWCondXZ_def, condProb_eq_div μ _ hXZwSet,
    hInter, ← condProb_eq_div μ _ hXZwSet, condProb_poWXZ_eventXZ hM x_w w hXZ_w]

/-- **Master Identification Theorem (Eq. (57))**: under `M.IsMarkovian μ`,
strict overlap, and cellwise integrability, $\mathrm{PO}(x_y, x_w, x_z) = \psi(x_y, x_w, x_z)$. -/
theorem poExp_eq_psiFunctional (hM : M.IsMarkovian μ) [Fintype ZVal] [Fintype WVal]
    {x_y x_w x_z : XVal} (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
    (hInt : ∀ z w, Integrable (M.poYXZW x_y z w) μ) :
    M.poExp μ x_y x_w x_z = M.psiFunctional μ x_y x_w x_z := by
  classical
  have hX := eventX_ne_zero_of_overlap hM hOverlap x_z
  rw [poExp_eq_sum_condExpEvent_eventXZ hM hX (hM.integrable_poYNested hInt), psiFunctional_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [condExpEvent_poYNested_eventXZ hM x_y x_w x_z z (hInt z), Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [condExpEvent_poYXZW_mul_ite_eventXZ hM x_y x_w x_z z w,
    ← obsMeanYXZW_eq_outcomeRisk hM (hOverlap x_y z w),
    condProb_poWXZ_eq_obsProbWCondXZ hM w (eventXZ_ne_zero_of_overlap hM hOverlap x_z z)
      (eventXZ_ne_zero_of_overlap hM hOverlap x_w z)]

/-- General identification of $\mathbb{E}_\mu[\varphi(P_{x_y, W_{x_w}}) \mid X = x_z]$ for any
transform $\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem comp_poRiskNested_condExpEvent_eq (hM : M.IsMarkovian μ) [Fintype ZVal] [Fintype WVal]
    (φ : ℝ → ℝ) (x_y x_w x_z : XVal) (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0) :
    condExpEvent μ (fun ω ↦ φ (M.poRiskNested μ x_y x_w ω)) (M.eventX x_z) =
      ∑ z : ZVal, ∑ w : WVal, φ (M.obsMeanYXZW μ x_y z w) * M.obsProbWCondXZ μ w x_w z *
        M.obsProbZCondX μ z x_z := by
  classical
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  have hInt : Integrable (fun ω ↦ φ (M.poRiskNested μ x_y x_w ω)) μ :=
    integrable_of_obsZ_poW hM x_w (fun z w _ ↦ φ (M.outcomeRisk μ x_y z w))
      (fun _ _ ↦ integrable_const _)
  rw [condExpEvent_eventX_eq_sum hM (eventX_ne_zero_of_overlap hM hOverlap x_z) hInt]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hXZ := measurableSet_eventXZ hM x_z z
  let G : WVal → Ω → ℝ := fun w ω ↦
    φ (M.outcomeRisk μ x_y z w) * ({ω' | M.poWXZ x_w z ω' = w}.indicator (1 : Ω → ℝ) ω)
  have hUnnest : ∀ ω ∈ M.eventXZ x_z z, φ (M.poRiskNested μ x_y x_w ω) =
      ∑ w : WVal, G w ω := fun ω hω ↦ by
    rw [← M.poRiskNestedZ_obsZ μ x_y x_w ω, hω.2, poRiskNestedZ_def]; simp [G, Set.indicator_apply]
  rw [condExpEvent_congr hUnnest, condExpEvent_finsetSum μ Finset.univ G hXZ fun w _ ↦
    (((integrable_const (1 : ℝ)).indicator
      (measurableSet_poWXZ_eq hM x_w z w)).const_mul _).integrableOn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [condExpEvent_const_mul, condExpEvent_indicator_one μ (measurableSet_poWXZ_eq hM x_w z w) hXZ,
    ← obsMeanYXZW_eq_outcomeRisk hM (hOverlap x_y z w),
    condProb_poWXZ_eq_obsProbWCondXZ hM w (eventXZ_ne_zero_of_overlap hM hOverlap x_z z)
      (eventXZ_ne_zero_of_overlap hM hOverlap x_w z)]

/-- **Log-Risk Master Identification Theorem (Eq. (102))**:
$\mathbb{E}_\mu[\log P_{x_y, W_{x_w}} \mid X = x_z] = \psi_{\mathrm{lr}}(x_y, x_w, x_z)$. -/
theorem logRiskExp_eq_psiLogRiskFunctional (hM : M.IsMarkovian μ) [Fintype ZVal] [Fintype WVal]
    (x_y x_w x_z : XVal) (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0) :
    condExpEvent μ (fun ω ↦ Real.log (M.poRiskNested μ x_y x_w ω)) (M.eventX x_z) =
      M.psiLogRiskFunctional μ x_y x_w x_z :=
  comp_poRiskNested_condExpEvent_eq hM Real.log x_y x_w x_z hOverlap

/-! ### Part 3A: Observational Identification Corollaries for Causal Contrasts -/

section ContrastCorollaries
variable [Fintype ZVal] [Fintype WVal]

theorem tv_eq_psiFunctional_sub (hM : M.IsMarkovian μ) {x0 x1 : XVal}
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
    (hInt0 : ∀ z w, Integrable (M.poYXZW x0 z w) μ)
    (hInt1 : ∀ z w, Integrable (M.poYXZW x1 z w) μ) :
    M.tv μ x0 x1 = M.psiFunctional μ x1 x1 x1 - M.psiFunctional μ x0 x0 x0 := by
  rw [M.tv_eq_poExp_sub, poExp_eq_psiFunctional hM hOverlap hInt1,
    poExp_eq_psiFunctional hM hOverlap hInt0]
theorem xTE_eq_psiFunctional_sub (hM : M.IsMarkovian μ) {x0 x1 : XVal} (x : XVal)
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
    (hInt0 : ∀ z w, Integrable (M.poYXZW x0 z w) μ)
    (hInt1 : ∀ z w, Integrable (M.poYXZW x1 z w) μ) :
    M.xTE μ x0 x1 x = M.psiFunctional μ x1 x1 x - M.psiFunctional μ x0 x0 x := by
  rw [M.xTE_def, poExp_eq_psiFunctional hM hOverlap hInt1,
    poExp_eq_psiFunctional hM hOverlap hInt0]
theorem xDE_eq_psiFunctional_sub (hM : M.IsMarkovian μ) {x0 x1 : XVal} (x : XVal)
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
    (hInt0 : ∀ z w, Integrable (M.poYXZW x0 z w) μ)
    (hInt1 : ∀ z w, Integrable (M.poYXZW x1 z w) μ) :
    M.xDE μ x0 x1 x = M.psiFunctional μ x1 x0 x - M.psiFunctional μ x0 x0 x := by
  rw [M.xDE_def, poExp_eq_psiFunctional hM hOverlap hInt1,
    poExp_eq_psiFunctional hM hOverlap hInt0]
theorem xIE_eq_psiFunctional_sub (hM : M.IsMarkovian μ) {x0 : XVal} (x1 x : XVal)
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
    (hInt0 : ∀ z w, Integrable (M.poYXZW x0 z w) μ) :
    M.xIE μ x0 x1 x = M.psiFunctional μ x0 x1 x - M.psiFunctional μ x0 x0 x := by
  rw [M.xIE_def, poExp_eq_psiFunctional hM hOverlap hInt0,
    poExp_eq_psiFunctional hM hOverlap hInt0]
theorem xSE_eq_psiFunctional_sub (hM : M.IsMarkovian μ) {x0 : XVal} (x1 : XVal)
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
    (hInt0 : ∀ z w, Integrable (M.poYXZW x0 z w) μ) :
    M.xSE μ x0 x1 = M.psiFunctional μ x0 x0 x1 - M.psiFunctional μ x0 x0 x0 := by
  rw [M.xSE_def, poExp_eq_psiFunctional hM hOverlap hInt0,
    poExp_eq_psiFunctional hM hOverlap hInt0]
theorem xDEIE_eq_psiFunctional (hM : M.IsMarkovian μ) {x0 x1 : XVal} (x : XVal)
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
    (hInt0 : ∀ z w, Integrable (M.poYXZW x0 z w) μ)
    (hInt1 : ∀ z w, Integrable (M.poYXZW x1 z w) μ) :
    M.xDEIE μ x0 x1 x = (M.psiFunctional μ x1 x1 x - M.psiFunctional μ x0 x1 x) -
      (M.psiFunctional μ x1 x0 x - M.psiFunctional μ x0 x0 x) := by
  rw [M.xDEIE_def, poExp_eq_psiFunctional hM hOverlap hInt1,
    poExp_eq_psiFunctional hM hOverlap hInt0, poExp_eq_psiFunctional hM hOverlap hInt1,
    poExp_eq_psiFunctional hM hOverlap hInt0]
theorem xTESE_eq_psiFunctional (hM : M.IsMarkovian μ) {x0 x1 : XVal}
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
    (hInt0 : ∀ z w, Integrable (M.poYXZW x0 z w) μ)
    (hInt1 : ∀ z w, Integrable (M.poYXZW x1 z w) μ) :
    M.xTESE μ x0 x1 = (M.psiFunctional μ x1 x1 x1 - M.psiFunctional μ x0 x0 x1) -
      (M.psiFunctional μ x1 x1 x0 - M.psiFunctional μ x0 x0 x0) := by
  rw [M.xTESE_def, poExp_eq_psiFunctional hM hOverlap hInt1,
    poExp_eq_psiFunctional hM hOverlap hInt0, poExp_eq_psiFunctional hM hOverlap hInt1,
    poExp_eq_psiFunctional hM hOverlap hInt0]
end ContrastCorollaries
end MarkovianIdentification

/-! ### Part 3B: General Fubini Tower Identities for Nested Potential Risks -/

/-- Tower identity matching Appendix F:
$\mathbb{E}[P_{x_y, W_{x_w}} \mid X = x_z] = \mathbb{E}[Y_{x_y, W_{x_w}} \mid X = x_z]$. -/
theorem poRiskNested_condExpEvent_eq_poExp [MeasurableSpace Ω] [MeasurableSpace ZVal]
    [MeasurableSpace XVal] [MeasurableSingletonClass XVal] [MeasurableSpace WVal]
    [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY]
    {μ : Measure Ω} (hM : M.IsMarkovian μ) (x_y x_w x_z : XVal)
    (hInt : Integrable (M.poYNested x_y x_w) μ) :
    condExpEvent μ (M.poRiskNested μ x_y x_w) (M.eventX x_z) = M.poExp μ x_y x_w x_z := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  exact (hM.condExpEvent_poYNested_eq_condExpEvent_poRiskNested
    (hM.measurable_obsX_biSup (by simp) (by simp) (measurableSet_singleton x_z)) hInt).symm

/-- Marginal tower identity matching Appendix F:
$\mathbb{E}[P_{x_y, W_{x_w}}] = \mathbb{E}[Y_{x_y, W_{x_w}}]$. -/
theorem poRiskNested_condExpEvent_univ_eq_poExpMarginal [MeasurableSpace Ω] [MeasurableSpace ZVal]
    [MeasurableSpace XVal] [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UW] [MeasurableSpace UY] {μ : Measure Ω} (hM : M.IsMarkovian μ)
    (x_y x_w : XVal) (hInt : Integrable (M.poYNested x_y x_w) μ) :
    condExpEvent μ (M.poRiskNested μ x_y x_w) Set.univ = M.poExpMarginal μ x_y x_w := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  exact (hM.condExpEvent_poYNested_eq_condExpEvent_poRiskNested MeasurableSet.univ hInt).symm

end StandardFairnessModel

/-! ### Part 4: Explicit Non-Degenerate Markovian `Bool⁴` Witness -/

/-- Non-uniform Bernoulli`(1/3)` measure on `Bool` (`P(true) = 1/3`, `P(false) = 2/3`). -/
noncomputable def witnessBernoulli : Measure Bool :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac true + (2 / 3 : ℝ≥0∞) • Measure.dirac false
private theorem isProbabilityMeasure_witnessBernoulli : IsProbabilityMeasure witnessBernoulli := by
  refine ⟨?_⟩
  simp only [witnessBernoulli, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Product exogenous probability measure on `Bool × Bool × Bool × Bool`. -/
noncomputable def witnessMeasure : Measure (Bool × Bool × Bool × Bool) :=
  witnessBernoulli.prod (witnessBernoulli.prod (witnessBernoulli.prod witnessBernoulli))
/-- Explicit non-degenerate binary `StandardFairnessModel` over `Ω = Bool × Bool × Bool × Bool`. -/
def witnessSFM :
    StandardFairnessModel (Bool × Bool × Bool × Bool) Bool Bool Bool Bool Bool Bool Bool :=
  ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2.1, fun ω ↦ ω.2.2.2, id, bne,
    fun x z uW ↦ bne (x && z) uW, fun x z w uY ↦ (if x then 1 else 0) + (if z then 1 else 0) +
      (if w then 1 else 0) + (if x && w then 3 else 0) + (if uY then 3 else 0)⟩
/-- Probability-measure instance on `witnessMeasure`. -/
instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure := by
  have : IsProbabilityMeasure witnessBernoulli := isProbabilityMeasure_witnessBernoulli
  unfold witnessMeasure; infer_instance
private theorem witnessMeasure_prod4 (B0 B1 B2 B3 : Set Bool) :
    witnessMeasure (B0 ×ˢ (B1 ×ˢ (B2 ×ˢ B3))) =
      witnessBernoulli B0 * witnessBernoulli B1 * witnessBernoulli B2 * witnessBernoulli B3 := by
  have : IsProbabilityMeasure witnessBernoulli := isProbabilityMeasure_witnessBernoulli
  rw [witnessMeasure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]; ring

/-- `witnessSFM` satisfies exogenous Markovianity `IsMarkovian witnessMeasure`. -/
theorem witnessSFM_isMarkovian : witnessSFM.IsMarkovian witnessMeasure :=
  ⟨measurable_of_finite _, measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    measurable_of_finite _, measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    by
      have : IsProbabilityMeasure witnessBernoulli := isProbabilityMeasure_witnessBernoulli
      rw [iIndep_iff]; intro s f hf; let U : Set Bool := Set.univ
      let g : Fin 4 → Set (Bool × Bool × Bool × Bool) := fun i ↦ if i ∈ s then f i else Set.univ
      have hg : ∀ i : Fin 4, MeasurableSet[witnessSFM.exogMeasurableSpace i] (g i) :=
        fun i ↦ if hi : i ∈ s then by simpa [g, hi] using hf i hi else by simp [g, hi]
      obtain ⟨B0, -, hB0⟩ := hg 0; obtain ⟨B1, -, hB1⟩ := hg 1
      obtain ⟨B2, -, hB2⟩ := hg 2; obtain ⟨B3, -, hB3⟩ := hg 3
      have hInter : (⋂ i ∈ s, f i) = B0 ×ˢ (B1 ×ˢ (B2 ×ˢ B3)) := by
        ext ⟨b0, b1, b2, b3⟩
        have hAll : (∀ i ∈ s, (b0, b1, b2, b3) ∈ f i) ↔ ∀ i : Fin 4, (b0, b1, b2, b3) ∈ g i :=
          ⟨fun h i ↦ by by_cases hi : i ∈ s <;> simp [g, hi, h],
            fun h i hi ↦ by simpa [g, hi] using h i⟩
        have h4 : (∀ i : Fin 4, (b0, b1, b2, b3) ∈ g i) ↔ (b0, b1, b2, b3) ∈ g 0 ∧
            (b0, b1, b2, b3) ∈ g 1 ∧ (b0, b1, b2, b3) ∈ g 2 ∧ (b0, b1, b2, b3) ∈ g 3 :=
          ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun h i ↦ by fin_cases i <;> tauto⟩
        rw [Set.mem_iInter₂, hAll, h4, ← hB0, ← hB1, ← hB2, ← hB3]; rfl
      have hProd : (∏ i ∈ s, witnessMeasure (f i)) = ∏ i : Fin 4, witnessMeasure (g i) := by
        rw [← Finset.prod_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [g, hi]]
        exact Finset.prod_congr rfl fun i hi ↦ by simp [g, hi]
      rw [hInter, witnessMeasure_prod4, hProd, Fin.prod_univ_four,
        show g 0 = B0 ×ˢ (U ×ˢ (U ×ˢ U)) by ext ⟨_, _, _, _⟩; simp [U, ← hB0]; rfl,
        show g 1 = U ×ˢ (B1 ×ˢ (U ×ˢ U)) by ext ⟨_, _, _, _⟩; simp [U, ← hB1]; rfl,
        show g 2 = U ×ˢ (U ×ˢ (B2 ×ˢ U)) by ext ⟨_, _, _, _⟩; simp [U, ← hB2]; rfl,
        show g 3 = U ×ˢ (U ×ˢ (U ×ˢ B3)) by ext ⟨_, _, _, _⟩; simp [U, ← hB3]; rfl]
      simp only [witnessMeasure_prod4, U, measure_univ]; ring⟩

private theorem witnessMeasure_singleton (b0 b1 b2 b3 : Bool) :
    witnessMeasure {(b0, b1, b2, b3)} = witnessBernoulli {b0} * witnessBernoulli {b1} *
      witnessBernoulli {b2} * witnessBernoulli {b3} := by
  have hS : ({(b0, b1, b2, b3)} : Set (Bool × Bool × Bool × Bool)) =
      {b0} ×ˢ ({b1} ×ˢ ({b2} ×ˢ {b3})) := by ext ⟨_, _, _, _⟩; simp [Prod.mk.injEq]
  rw [hS, witnessMeasure_prod4]
/-- Strict overlap holds across all eight strata `(x, z, w) ∈ Bool³` in `witnessSFM`. -/
theorem witnessSFM_overlap (x z w : Bool) : witnessMeasure (witnessSFM.eventXZW x z w) ≠ 0 := by
  have hSub : ({(z, bne z x, bne (x && z) w, false)} : Set _) ⊆ witnessSFM.eventXZW x z w := by
    intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω; rw [StandardFairnessModel.mem_eventXZW]
    cases x <;> cases z <;> cases w <;> exact ⟨rfl, rfl, rfl⟩
  have hB : ∀ b : Bool, witnessBernoulli {b} ≠ 0 := fun b ↦ by cases b <;> simp [witnessBernoulli]
  have hPos : witnessMeasure {(z, bne z x, bne (x && z) w, false)} ≠ 0 := by
    rw [witnessMeasure_singleton]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hB _) (hB _)) (hB _)) (hB _)
  exact fun hZero ↦ hPos (measure_mono_null hSub hZero)
/-- Every controlled potential outcome `witnessSFM.poYXZW x_y z w` is integrable. -/
theorem witnessSFM_integrable_poYXZW (x_y z w : Bool) :
    Integrable (witnessSFM.poYXZW x_y z w) witnessMeasure := Integrable.of_finite
/-- Joint inhabitation of `StandardFairnessModel.poExp_eq_psiFunctional` on `witnessSFM`. -/
theorem witnessSFM_poExp_eq_psiFunctional (x_y x_w x_z : Bool) :
    witnessSFM.poExp witnessMeasure x_y x_w x_z =
      witnessSFM.psiFunctional witnessMeasure x_y x_w x_z :=
  witnessSFM.poExp_eq_psiFunctional witnessSFM_isMarkovian witnessSFM_overlap
    (witnessSFM_integrable_poYXZW x_y)

private theorem witnessMeasure_real_singleton (b0 b1 b2 b3 : Bool) :
    witnessMeasure.real {(b0, b1, b2, b3)} =
      (if b0 then 1 / 3 else 2 / 3) * (if b1 then 1 / 3 else 2 / 3) *
        (if b2 then 1 / 3 else 2 / 3) * (if b3 then 1 / 3 else 2 / 3) := by
  have hB : ∀ b : Bool, witnessBernoulli.real {b} = if b then 1 / 3 else 2 / 3 := fun b ↦ by
    cases b <;> simp [witnessBernoulli, measureReal_def]
  rw [measureReal_def, witnessMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul]; simp only [← measureReal_def, hB]
private theorem witnessSFM_poYNested_apply (x_y x_w b0 b1 b2 b3 : Bool) :
    witnessSFM.poYNested x_y x_w (b0, b1, b2, b3) =
      (if x_y then 1 else 0) + (if b0 then 1 else 0) + (if bne (x_w && b0) b2 then 1 else 0) +
        (if x_y && bne (x_w && b0) b2 then 3 else 0) + (if b3 then 3 else 0) := rfl
private theorem witnessSFM_poExp_eval (x_y x_w x_z : Bool) :
    witnessSFM.poExp witnessMeasure x_y x_w x_z =
      (∑ ω : Bool × Bool × Bool × Bool, if bne ω.1 ω.2.1 = x_z then
        witnessMeasure.real {ω} * witnessSFM.poYNested x_y x_w ω else 0) /
      (∑ ω : Bool × Bool × Bool × Bool,
        if bne ω.1 ω.2.1 = x_z then witnessMeasure.real {ω} else 0) := by
  rw [StandardFairnessModel.poExp_def,
    condExpEvent_eq_div witnessMeasure _ MeasurableSet.of_discrete,
    ← integral_indicator MeasurableSet.of_discrete,
    ← integral_indicator_one MeasurableSet.of_discrete,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  congr 1 <;> refine Finset.sum_congr rfl fun ⟨b0, b1, b2, b3⟩ _ ↦ ?_ <;>
    · have hmem : (b0, b1, b2, b3) ∈ witnessSFM.eventX x_z ↔ bne b0 b1 = x_z := Iff.rfl
      by_cases hx : bne b0 b1 = x_z <;> simp [hmem, hx]

/-- Non-degeneracy check: in `(witnessSFM, witnessMeasure)`, `xDEIE false true false = 1/5 ≠ 0`. -/
theorem witnessSFM_xDEIE_ne_zero :
    witnessSFM.xDEIE witnessMeasure false true false = 1 / 5 ∧
      witnessSFM.xDEIE witnessMeasure false true false ≠ 0 := by
  have hEq : witnessSFM.xDEIE witnessMeasure false true false = 1 / 5 := by
    rw [witnessSFM.xDEIE_eq_psiFunctional witnessSFM_isMarkovian false witnessSFM_overlap
      (witnessSFM_integrable_poYXZW false) (witnessSFM_integrable_poYXZW true)]
    simp only [← witnessSFM_poExp_eq_psiFunctional, witnessSFM_poExp_eval, Fintype.sum_prod_type,
      Fintype.sum_bool, witnessMeasure_real_singleton, witnessSFM_poYNested_apply]; norm_num
  exact ⟨hEq, hEq ▸ by norm_num⟩
/-- Non-degeneracy check: in `(witnessSFM, witnessMeasure)`, `tv false true = 89/30 ≠ 0`. -/
theorem witnessSFM_tv_ne_zero :
    witnessSFM.tv witnessMeasure false true = 89 / 30 ∧
      witnessSFM.tv witnessMeasure false true ≠ 0 := by
  have hEq : witnessSFM.tv witnessMeasure false true = 89 / 30 := by
    rw [witnessSFM.tv_eq_psiFunctional_sub witnessSFM_isMarkovian witnessSFM_overlap
      (witnessSFM_integrable_poYXZW false) (witnessSFM_integrable_poYXZW true)]
    simp only [← witnessSFM_poExp_eq_psiFunctional, witnessSFM_poExp_eval, Fintype.sum_prod_type,
      Fintype.sum_bool, witnessMeasure_real_singleton, witnessSFM_poYNested_apply]; norm_num
  exact ⟨hEq, hEq ▸ by norm_num⟩
end Papers.arxiv_2411_08861
