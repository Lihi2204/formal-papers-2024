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

public import Papers.arxiv_2411_08861.Identification
public import PaperLib.Statistics.Semiparametric.InfluenceFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Gateaux Influence Functions, Propensity-Ratio Closed Forms, and One-Step Estimators

Formalizes Appendix E.2 (`sections/A4InfluenceFunctions.tex`, lines 61--117, Eqs. (64)--(94),
(106), (110)--(117)) and one-step estimation (`sections/6Experiments.tex`, line 4) from Drago
Plečko, *Interaction Testing in Variation Analysis* (`arXiv:2411.08861v1`), under standard Lean
axioms. Main declarations: `perturbedMeasure`, `StandardFairnessModel.ifObsMeanYXZW`,
`ifObsProbWCondXZ`, `ifObsProbZCondX`, `ifLogObsMeanYXZW`, `ifTerm1`, `ifTerm2`, `ifTerm3`,
`ifPropensityScore`, `ifPsiExact`, `ifPsiPrinted`, `ifLogRiskExact`, `ifLogRiskPrinted`,
`psiOneStepEstimator`, `psiPrintedOneStepEstimator`, `ifTV`, `ifXDE`, `ifXIE`, `ifXSE`, `ifXDEIE`,
`ifXTESE`, `ifPsiPrinted_ne_gateaux_counterexample`, `binaryLogRiskSFM`, and
`ifLogRiskPrinted_ne_gateaux_counterexample`.
-/

@[expose] public section
namespace Papers.arxiv_2411_08861
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-! ### Part 1: Convex Point-Mass Perturbation Curve and Quotient Gateaux Calculus -/
section PerturbedMeasure
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Convex point-mass contamination curve
$\mu_t := \mathrm{ofReal}(1 - t)\,\mu + \mathrm{ofReal}(t)\,\delta_{\omega_0}$. -/
noncomputable def perturbedMeasure (μ : Measure Ω) (ω₀ : Ω) (t : ℝ) : Measure Ω :=
  ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac ω₀
theorem perturbedMeasure_def (μ : Measure Ω) (ω₀ : Ω) (t : ℝ) : perturbedMeasure μ ω₀ t =
    ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac ω₀ := rfl
@[simp] theorem perturbedMeasure_zero (μ : Measure Ω) (ω₀ : Ω) : perturbedMeasure μ ω₀ 0 = μ := by
  simp [perturbedMeasure_def]
@[simp] theorem perturbedMeasure_one (μ : Measure Ω) (ω₀ : Ω) :
    perturbedMeasure μ ω₀ 1 = Measure.dirac ω₀ := by simp [perturbedMeasure_def]
/-- Probability-measure preservation along `perturbedMeasure` for $t \in [0, 1]$. -/
theorem isProbabilityMeasure_perturbedMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] (ω₀ : Ω)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (perturbedMeasure μ ω₀ t) := by
  refine ⟨?_⟩; rw [perturbedMeasure_def, add_apply, smul_apply, smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
/-- Evaluation of `(perturbedMeasure μ ω₀ t).real A` on measurable `A` for $t \in [0, 1]$. -/
theorem perturbedMeasure_real_apply (μ : Measure Ω) [IsFiniteMeasure μ] (ω₀ : Ω) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {A : Set Ω} (hA : MeasurableSet A) :
    (perturbedMeasure μ ω₀ t).real A =
      (1 - t) * μ.real A + t * A.indicator (fun _ ↦ (1 : ℝ)) ω₀ := by
  rw [measureReal_def, perturbedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Measure.dirac ω₀) A)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
    ENNReal.toReal_ofReal ht.1, ← measureReal_def, Measure.dirac_apply' ω₀ hA]
  by_cases hω : ω₀ ∈ A <;> simp [hω]
/-- Set integral of measurable, `μ`-integrable `Y` along `perturbedMeasure` for $t \in [0, 1]$. -/
theorem setIntegral_perturbedMeasure (μ : Measure Ω) (ω₀ : Ω) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {Y : Ω → ℝ} (hYm : Measurable Y) (hYi : Integrable Y μ)
    {A : Set Ω} (hA : MeasurableSet A) : ∫ ω in A, Y ω ∂(perturbedMeasure μ ω₀ t) =
      (1 - t) * ∫ ω in A, Y ω ∂μ + t * A.indicator Y ω₀ := by
  have hgm : StronglyMeasurable (A.indicator Y) := (hYm.indicator hA).stronglyMeasurable
  rw [← integral_indicator hA, ← integral_indicator hA, perturbedMeasure_def,
    integral_add_measure ((hYi.indicator hA).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac' hgm (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
    ENNReal.toReal_ofReal ht.1, integral_dirac' _ ω₀ hgm, smul_eq_mul, smul_eq_mul]
private theorem measureReal_ne_zero_of_ne_zero (μ : Measure Ω) [IsFiniteMeasure μ] {A : Set Ω}
    (h : μ A ≠ 0) : μ.real A ≠ 0 := by
  rw [measureReal_def]; exact (ENNReal.toReal_pos h (measure_ne_top μ A)).ne'
private theorem integral_indicator_const_one (μ : Measure Ω) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real A := by
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
private theorem condExpEvent_indicator_const_one (μ : Measure Ω) {B A : Set Ω}
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    condExpEvent μ (B.indicator (fun _ ↦ (1 : ℝ))) A = condProb μ B A := by
  rw [condExpEvent_eq_div μ _ hA, condProb_eq_div μ B hA, integral_indicator hB,
    Measure.restrict_restrict hB]; simp [measureReal_def]
private theorem hasDerivWithinAt_Ici_linear_div {F : ℝ → ℝ} (u₀ u₁ : ℝ) {v₀ : ℝ} (v₁ : ℝ)
    (hv₀ : v₀ ≠ 0) (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F t = ((1 - t) * u₀ + t * u₁) / ((1 - t) * v₀ + t * v₁)) :
    HasDerivWithinAt F ((u₁ - v₁ * (u₀ / v₀)) / v₀) (Set.Ici 0) 0 := by
  have hAff (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ (1 - t) * a + t * b) (b - a) 0 := by
    rw [show (fun t : ℝ ↦ (1 - t) * a + t * b) = fun t ↦ t * (b - a) + a by ext t; ring]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b - a)).add_const a
  have hg : HasDerivAt (fun t ↦ ((1 - t) * u₀ + t * u₁) / ((1 - t) * v₀ + t * v₁))
      ((u₁ - v₁ * (u₀ / v₀)) / v₀) 0 :=
    ((hAff u₀ u₁).div (hAff v₀ v₁) (by simpa using hv₀)).congr_deriv
      (by simp only [sub_zero, one_mul, zero_mul, add_zero]; field_simp [hv₀]; ring)
  rw [← hasDerivWithinAt_inter (Iio_mem_nhds zero_lt_one)]
  exact hg.hasDerivWithinAt.congr_of_mem (fun t ht ↦ hF t ⟨ht.1, ht.2.le⟩) ⟨le_rfl, zero_lt_one⟩
private theorem hasDerivWithinAt_condExpEvent_perturbedMeasure (μ : Measure Ω) [IsFiniteMeasure μ]
    (ω₀ : Ω) {Y : Ω → ℝ} (hYm : Measurable Y) (hYi : Integrable Y μ) {A : Set Ω}
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    HasDerivWithinAt (fun t ↦ condExpEvent (perturbedMeasure μ ω₀ t) Y A)
      (A.indicator (fun _ ↦ (1 : ℝ)) ω₀ / μ.real A * (Y ω₀ - condExpEvent μ Y A))
      (Set.Ici 0) 0 := by
  refine (hasDerivWithinAt_Ici_linear_div (∫ ω in A, Y ω ∂μ) (A.indicator Y ω₀)
    (A.indicator (fun _ ↦ (1 : ℝ)) ω₀) (measureReal_ne_zero_of_ne_zero μ hμA) fun t ht ↦
      by rw [condExpEvent_eq_div _ Y hA, setIntegral_perturbedMeasure μ ω₀ ht hYm hYi hA,
          perturbedMeasure_real_apply μ ω₀ ht hA]).congr_deriv ?_
  rw [← condExpEvent_eq_div μ Y hA]; (by_cases hωA : ω₀ ∈ A <;> simp [hωA]); ring
private theorem hasDerivWithinAt_condProb_perturbedMeasure (μ : Measure Ω) [IsFiniteMeasure μ]
    (ω₀ : Ω) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hμA : μ A ≠ 0) :
    HasDerivWithinAt (fun t ↦ condProb (perturbedMeasure μ ω₀ t) B A)
      (A.indicator (fun _ ↦ (1 : ℝ)) ω₀ / μ.real A *
        (B.indicator (fun _ ↦ (1 : ℝ)) ω₀ - condProb μ B A)) (Set.Ici 0) 0 := by
  simp_rw [← condExpEvent_indicator_const_one _ hB hA]
  exact hasDerivWithinAt_condExpEvent_perturbedMeasure μ ω₀ (measurable_const.indicator hB)
    ((integrable_const 1).indicator hB) hA hμA
private theorem ifCondExpEvent_eq_linear (μ : Measure Ω) (Y : Ω → ℝ) (A : Set Ω) :
    (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω / μ.real A * (Y ω - condExpEvent μ Y A)) = fun ω ↦
      (1 / μ.real A) * (A.indicator Y ω - condExpEvent μ Y A * A.indicator (fun _ ↦ (1 : ℝ)) ω) :=
  funext fun ω ↦ by by_cases hωA : ω ∈ A <;> simp [hωA]
private theorem integrable_ifCondExpEvent (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hYi : Integrable Y μ) {A : Set Ω} (hA : MeasurableSet A) : Integrable
      (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω / μ.real A * (Y ω - condExpEvent μ Y A)) μ := by
  rw [ifCondExpEvent_eq_linear]; exact ((hYi.indicator hA).sub
    (((integrable_const (1 : ℝ)).indicator hA).const_mul _)).const_mul _
private theorem integral_ifCondExpEvent_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hYi : Integrable Y μ) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω / μ.real A * (Y ω - condExpEvent μ Y A) ∂μ = 0 := by
  rw [ifCondExpEvent_eq_linear, integral_const_mul, integral_sub (hYi.indicator hA)
    (((integrable_const _).indicator hA).const_mul _), integral_const_mul, integral_indicator hA,
    integral_indicator_const_one μ hA, condExpEvent_eq_div μ Y hA]
  by_cases h0 : μ.real A = 0
  · simp [h0]
  · simp [div_mul_cancel₀ _ h0]
private theorem integrable_ifCondProb (μ : Measure Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : Integrable (fun ω ↦
      A.indicator (fun _ ↦ (1 : ℝ)) ω / μ.real A *
        (B.indicator (fun _ ↦ (1 : ℝ)) ω - condProb μ B A)) μ := by
  simp_rw [← condExpEvent_indicator_const_one _ hB hA]
  exact integrable_ifCondExpEvent μ ((integrable_const 1).indicator hB) hA
private theorem integral_ifCondProb_eq_zero (μ : Measure Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω /
      μ.real A * (B.indicator (fun _ ↦ (1 : ℝ)) ω - condProb μ B A) ∂μ = 0 := by
  simp_rw [← condExpEvent_indicator_const_one _ hB hA]
  exact integral_ifCondExpEvent_eq_zero μ ((integrable_const 1).indicator hB) hA
end PerturbedMeasure
namespace StandardFairnessModel
variable {Ω ZVal XVal WVal UZ UX UW UY : Type*}
  (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY)
/-! ### Part 2: Component, Closed-Form, One-Step, and Contrast Influence Definitions -/
section InfluenceDefs
variable [MeasurableSpace Ω]
/-- Influence function of $\mu(x_y, z, w) = \mathbb{E}[Y \mid X = x_y, Z = z, W = w]$. -/
noncomputable def ifObsMeanYXZW (μ : Measure Ω) (x_y : XVal) (z : ZVal) (w : WVal) (ω₀ : Ω) : ℝ :=
  (M.eventXZW x_y z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbXZW μ x_y z w *
    (M.obsY ω₀ - M.obsMeanYXZW μ x_y z w)
/-- Influence function of $\mathbb{P}(W = w \mid X = x_w, Z = z)$ at observation `ω₀`. -/
noncomputable def ifObsProbWCondXZ (μ : Measure Ω) (w : WVal) (x_w : XVal) (z : ZVal) (ω₀ : Ω) :
    ℝ := (M.eventXZ x_w z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbXZ μ x_w z *
    ({ω | M.obsW ω = w}.indicator (fun _ ↦ (1 : ℝ)) ω₀ - M.obsProbWCondXZ μ w x_w z)
/-- Influence function of $\mathbb{P}(Z = z \mid X = x_z)$ at observation `ω₀`. -/
noncomputable def ifObsProbZCondX (μ : Measure Ω) (z : ZVal) (x_z : XVal) (ω₀ : Ω) : ℝ :=
  (M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z *
    ((M.eventZ z).indicator (fun _ ↦ (1 : ℝ)) ω₀ - M.obsProbZCondX μ z x_z)
/-- Influence function of $\log \mu(x_y, z, w)$ at observation `ω₀`. -/
noncomputable def ifLogObsMeanYXZW (μ : Measure Ω) (x_y : XVal) (z : ZVal) (w : WVal) (ω₀ : Ω) :
    ℝ := (M.eventXZW x_y z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ /
    (M.obsMeanYXZW μ x_y z w * M.obsProbXZW μ x_y z w) * (M.obsY ω₀ - M.obsMeanYXZW μ x_y z w)
/-- Outcome-regression product-rule summand $T_1(z, w)$ for `M.psiFunctional`. -/
noncomputable def ifTerm1 (μ : Measure Ω) (x_y x_w x_z : XVal) (z : ZVal) (w : WVal) (ω₀ : Ω) : ℝ :=
  M.ifObsMeanYXZW μ x_y z w ω₀ * M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z
/-- Mediator-law product-rule summand $T_2(z, w)$ for `M.psiFunctional`. -/
noncomputable def ifTerm2 (μ : Measure Ω) (x_y x_w x_z : XVal) (z : ZVal) (w : WVal) (ω₀ : Ω) : ℝ :=
  M.obsMeanYXZW μ x_y z w * M.ifObsProbWCondXZ μ w x_w z ω₀ * M.obsProbZCondX μ z x_z
/-- Confounder-law product-rule summand $T_3(z, w)$ for `M.psiFunctional`. -/
noncomputable def ifTerm3 (μ : Measure Ω) (x_y x_w x_z : XVal) (z : ZVal) (w : WVal) (ω₀ : Ω) : ℝ :=
  M.obsMeanYXZW μ x_y z w * M.obsProbWCondXZ μ w x_w z * M.ifObsProbZCondX μ z x_z ω₀
/-- Propensity-weighted three-term uncentered score functional at observation `ω₀`. -/
noncomputable def ifPropensityScore (μ : Measure Ω) (x_y x_w x_z : XVal) (g : ZVal → WVal → ℝ)
    (m : ZVal → ℝ) (r : ZVal → WVal → Ω → ℝ) (ω₀ : Ω) : ℝ :=
  let z := M.obsZ ω₀; let w := M.obsW ω₀
  ((M.eventX x_y).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z) *
      (M.obsProbXCondZ μ x_z z / M.obsProbXCondZ μ x_w z) *
      (M.obsProbXCondZW μ x_w z w / M.obsProbXCondZW μ x_y z w) * r z w ω₀ +
    ((M.eventX x_w).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z) *
      (M.obsProbXCondZ μ x_z z / M.obsProbXCondZ μ x_w z) * (g z w - m z) +
    ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z) * m z
section ComponentDefLemmas
variable (μ : Measure Ω) (a b c : XVal) (z : ZVal) (w : WVal) (ω₀ : Ω)
theorem ifObsMeanYXZW_def : M.ifObsMeanYXZW μ a z w ω₀ =
    (M.eventXZW a z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbXZW μ a z w *
      (M.obsY ω₀ - M.obsMeanYXZW μ a z w) := rfl
theorem ifObsProbWCondXZ_def (μ : Measure Ω) (w : WVal) (x_w : XVal) (z : ZVal) (ω₀ : Ω) :
    M.ifObsProbWCondXZ μ w x_w z ω₀ = (M.eventXZ x_w z).indicator (fun _ ↦ (1 : ℝ)) ω₀ /
      M.obsProbXZ μ x_w z * ({ω | M.obsW ω = w}.indicator (fun _ ↦ (1 : ℝ)) ω₀ -
        M.obsProbWCondXZ μ w x_w z) := rfl
theorem ifObsProbZCondX_def (μ : Measure Ω) (z : ZVal) (x_z : XVal) (ω₀ : Ω) :
    M.ifObsProbZCondX μ z x_z ω₀ = (M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω₀ /
      M.obsProbX μ x_z * ((M.eventZ z).indicator (fun _ ↦ (1 : ℝ)) ω₀ -
        M.obsProbZCondX μ z x_z) := rfl
theorem ifLogObsMeanYXZW_def : M.ifLogObsMeanYXZW μ a z w ω₀ =
    (M.eventXZW a z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ / (M.obsMeanYXZW μ a z w *
      M.obsProbXZW μ a z w) * (M.obsY ω₀ - M.obsMeanYXZW μ a z w) := rfl
theorem ifLogObsMeanYXZW_eq_div : M.ifLogObsMeanYXZW μ a z w ω₀ =
    M.ifObsMeanYXZW μ a z w ω₀ / M.obsMeanYXZW μ a z w := by
  rw [ifLogObsMeanYXZW_def, ifObsMeanYXZW_def]; ring
theorem ifTerm1_def : M.ifTerm1 μ a b c z w ω₀ =
    M.ifObsMeanYXZW μ a z w ω₀ * M.obsProbWCondXZ μ w b z * M.obsProbZCondX μ z c := rfl
theorem ifTerm2_def : M.ifTerm2 μ a b c z w ω₀ =
    M.obsMeanYXZW μ a z w * M.ifObsProbWCondXZ μ w b z ω₀ * M.obsProbZCondX μ z c := rfl
theorem ifTerm3_def : M.ifTerm3 μ a b c z w ω₀ =
    M.obsMeanYXZW μ a z w * M.obsProbWCondXZ μ w b z * M.ifObsProbZCondX μ z c ω₀ := rfl
/-- Expansion of $T_3(z, w)$ into joint-indicator and centering parts. -/
theorem ifTerm3_eq : M.ifTerm3 μ a b c z w ω₀ =
    ((M.eventXZ c z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c) *
      M.obsMeanYXZW μ a z w * M.obsProbWCondXZ μ w b z -
    ((M.eventX c).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c) *
      M.obsMeanYXZW μ a z w * M.obsProbWCondXZ μ w b z * M.obsProbZCondX μ z c := by
  rw [ifTerm3_def, ifObsProbZCondX_def]
  (by_cases hX : M.obsX ω₀ = c <;> by_cases hZ : M.obsZ ω₀ = z <;> simp [hX, hZ]) <;> ring
theorem ifPropensityScore_def (g : ZVal → WVal → ℝ) (m : ZVal → ℝ) (r : ZVal → WVal → Ω → ℝ)
    (ω₀ : Ω) : M.ifPropensityScore μ a b c g m r ω₀ =
      let z := M.obsZ ω₀; let w := M.obsW ω₀
      ((M.eventX a).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c) *
          (M.obsProbXCondZ μ c z / M.obsProbXCondZ μ b z) *
          (M.obsProbXCondZW μ b z w / M.obsProbXCondZW μ a z w) * r z w ω₀ +
        ((M.eventX b).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c) *
          (M.obsProbXCondZ μ c z / M.obsProbXCondZ μ b z) * (g z w - m z) +
        ((M.eventX c).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c) * m z := rfl
end ComponentDefLemmas
private theorem nonempty_of_prob (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h; exact one_ne_zero (measure_univ (μ := μ).symm.trans
    (by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]))
private theorem eventXZ_ne_zero_of_cell (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0) (x : XVal) (z : ZVal) : μ (M.eventXZ x z) ≠ 0 :=
  let ⟨ω⟩ := nonempty_of_prob μ; fun h0 ↦ hOverlap x z (M.obsW ω)
    (measure_mono_null (show M.eventXZW x z (M.obsW ω) ⊆ M.eventXZ x z from
      fun _ hω ↦ ⟨hω.1, hω.2.1⟩) h0)
private theorem eventX_ne_zero_of_cell (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0) (x : XVal) : μ (M.eventX x) ≠ 0 :=
  let ⟨ω⟩ := nonempty_of_prob μ; fun h0 ↦ M.eventXZ_ne_zero_of_cell μ hOverlap x (M.obsZ ω)
    (measure_mono_null (show M.eventXZ x (M.obsZ ω) ⊆ M.eventX x from fun _ hω ↦ hω.1) h0)
variable [Fintype ZVal] [Fintype WVal]
/-- Exact closed-form Gateaux derivative of `M.psiFunctional` along `perturbedMeasure`. -/
noncomputable def ifPsiExact (μ : Measure Ω) (x_y x_w x_z : XVal) (ω₀ : Ω) : ℝ :=
  M.ifPropensityScore μ x_y x_w x_z (M.obsMeanYXZW μ x_y) (M.obsNestedMean μ x_y x_w)
    (fun z w ω ↦ M.obsY ω - M.obsMeanYXZW μ x_y z w) ω₀ -
    ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z) *
      M.psiFunctional μ x_y x_w x_z
/-- Printed closed-form influence expression for `M.psiFunctional` with centering $-\psi$. -/
noncomputable def ifPsiPrinted (μ : Measure Ω) (x_y x_w x_z : XVal) (ω₀ : Ω) : ℝ :=
  M.ifPropensityScore μ x_y x_w x_z (M.obsMeanYXZW μ x_y) (M.obsNestedMean μ x_y x_w)
    (fun z w ω ↦ M.obsY ω - M.obsMeanYXZW μ x_y z w) ω₀ - M.psiFunctional μ x_y x_w x_z
/-- Exact closed-form Gateaux derivative of `M.psiLogRiskFunctional` along `perturbedMeasure`. -/
noncomputable def ifLogRiskExact (μ : Measure Ω) (x_y x_w x_z : XVal) (ω₀ : Ω) : ℝ :=
  M.ifPropensityScore μ x_y x_w x_z (fun z w ↦ Real.log (M.obsMeanYXZW μ x_y z w))
    (M.obsNestedLogMean μ x_y x_w)
    (fun z w ω ↦ (M.obsY ω - M.obsMeanYXZW μ x_y z w) / M.obsMeanYXZW μ x_y z w) ω₀ -
    ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z) *
      M.psiLogRiskFunctional μ x_y x_w x_z
/-- Printed closed-form influence expression for `M.psiLogRiskFunctional` (`-ψ_lr` centering). -/
noncomputable def ifLogRiskPrinted (μ : Measure Ω) (x_y x_w x_z : XVal) (ω₀ : Ω) : ℝ :=
  M.ifPropensityScore μ x_y x_w x_z (fun z w ↦ Real.log (M.obsMeanYXZW μ x_y z w))
    (M.obsNestedLogMean μ x_y x_w)
    (fun z w ω ↦ (M.obsY ω - M.obsMeanYXZW μ x_y z w) / M.obsMeanYXZW μ x_y z w) ω₀ -
    M.psiLogRiskFunctional μ x_y x_w x_z
/-- One-step bias-corrected estimator for `M.psiFunctional` using `M.ifPsiExact`. -/
noncomputable def psiOneStepEstimator {n : ℕ} (x_y x_w x_z : XVal) (μ_hat : Measure Ω)
    (sample : Fin n → Ω) : ℝ := MeasureTheory.oneStepEstimator
  (fun ν ↦ M.psiFunctional ν x_y x_w x_z) (fun ν ↦ M.ifPsiExact ν x_y x_w x_z) μ_hat sample
/-- One-step bias-corrected estimator for `M.psiFunctional` using `M.ifPsiPrinted`. -/
noncomputable def psiPrintedOneStepEstimator {n : ℕ} (x_y x_w x_z : XVal) (μ_hat : Measure Ω)
    (sample : Fin n → Ω) : ℝ := MeasureTheory.oneStepEstimator
  (fun ν ↦ M.psiFunctional ν x_y x_w x_z) (fun ν ↦ M.ifPsiPrinted ν x_y x_w x_z) μ_hat sample
/-- Gateaux influence function of the observational total variation contrast. -/
noncomputable def ifTV (μ : Measure Ω) (x0 x1 : XVal) (ω₀ : Ω) : ℝ :=
  M.ifPsiExact μ x1 x1 x1 ω₀ - M.ifPsiExact μ x0 x0 x0 ω₀
/-- Gateaux influence function of the observational $x$-specific direct effect. -/
noncomputable def ifXDE (μ : Measure Ω) (x0 x1 x : XVal) (ω₀ : Ω) : ℝ :=
  M.ifPsiExact μ x1 x0 x ω₀ - M.ifPsiExact μ x0 x0 x ω₀
/-- Gateaux influence function of the observational $x$-specific indirect effect. -/
noncomputable def ifXIE (μ : Measure Ω) (x0 x1 x : XVal) (ω₀ : Ω) : ℝ :=
  M.ifPsiExact μ x0 x1 x ω₀ - M.ifPsiExact μ x0 x0 x ω₀
/-- Gateaux influence function of the observational $x$-specific spurious effect. -/
noncomputable def ifXSE (μ : Measure Ω) (x0 x1 : XVal) (ω₀ : Ω) : ℝ :=
  M.ifPsiExact μ x0 x0 x1 ω₀ - M.ifPsiExact μ x0 x0 x0 ω₀
/-- Gateaux influence function of the observational direct-indirect interaction contrast. -/
noncomputable def ifXDEIE (μ : Measure Ω) (x0 x1 x : XVal) (ω₀ : Ω) : ℝ :=
  (M.ifPsiExact μ x1 x1 x ω₀ - M.ifPsiExact μ x0 x1 x ω₀) -
    (M.ifPsiExact μ x1 x0 x ω₀ - M.ifPsiExact μ x0 x0 x ω₀)
/-- Gateaux influence function of the observational total-spurious interaction contrast. -/
noncomputable def ifXTESE (μ : Measure Ω) (x0 x1 : XVal) (ω₀ : Ω) : ℝ :=
  (M.ifPsiExact μ x1 x1 x1 ω₀ - M.ifPsiExact μ x0 x0 x1 ω₀) -
    (M.ifPsiExact μ x1 x1 x0 ω₀ - M.ifPsiExact μ x0 x0 x0 ω₀)
section ClosedFormDefLemmas
variable (μ : Measure Ω) (a b c : XVal) (ω₀ : Ω)
theorem ifPsiExact_def : M.ifPsiExact μ a b c ω₀ =
    M.ifPropensityScore μ a b c (M.obsMeanYXZW μ a) (M.obsNestedMean μ a b)
      (fun z w ω ↦ M.obsY ω - M.obsMeanYXZW μ a z w) ω₀ -
      ((M.eventX c).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c) *
        M.psiFunctional μ a b c := rfl
theorem ifPsiPrinted_def : M.ifPsiPrinted μ a b c ω₀ =
    M.ifPropensityScore μ a b c (M.obsMeanYXZW μ a) (M.obsNestedMean μ a b)
      (fun z w ω ↦ M.obsY ω - M.obsMeanYXZW μ a z w) ω₀ - M.psiFunctional μ a b c := rfl
theorem ifLogRiskExact_def : M.ifLogRiskExact μ a b c ω₀ =
    M.ifPropensityScore μ a b c (fun z w ↦ Real.log (M.obsMeanYXZW μ a z w))
      (M.obsNestedLogMean μ a b)
      (fun z w ω ↦ (M.obsY ω - M.obsMeanYXZW μ a z w) / M.obsMeanYXZW μ a z w) ω₀ -
      ((M.eventX c).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c) *
        M.psiLogRiskFunctional μ a b c := rfl
theorem ifLogRiskPrinted_def : M.ifLogRiskPrinted μ a b c ω₀ =
    M.ifPropensityScore μ a b c (fun z w ↦ Real.log (M.obsMeanYXZW μ a z w))
      (M.obsNestedLogMean μ a b)
      (fun z w ω ↦ (M.obsY ω - M.obsMeanYXZW μ a z w) / M.obsMeanYXZW μ a z w) ω₀ -
      M.psiLogRiskFunctional μ a b c := rfl
theorem ifPsiPrinted_sub_ifPsiExact : M.ifPsiPrinted μ a b c ω₀ - M.ifPsiExact μ a b c ω₀ =
    ((M.eventX c).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c - 1) *
      M.psiFunctional μ a b c := by rw [ifPsiPrinted_def, ifPsiExact_def]; ring
theorem ifLogRiskPrinted_sub_ifLogRiskExact :
    M.ifLogRiskPrinted μ a b c ω₀ - M.ifLogRiskExact μ a b c ω₀ =
      ((M.eventX c).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ c - 1) *
        M.psiLogRiskFunctional μ a b c := by rw [ifLogRiskPrinted_def, ifLogRiskExact_def]; ring
theorem psiOneStepEstimator_def {n : ℕ} (a b c : XVal) (μ_hat : Measure Ω) (sample : Fin n → Ω) :
    M.psiOneStepEstimator a b c μ_hat sample = MeasureTheory.oneStepEstimator
      (fun ν ↦ M.psiFunctional ν a b c) (fun ν ↦ M.ifPsiExact ν a b c) μ_hat sample := rfl
theorem psiPrintedOneStepEstimator_def {n : ℕ} (a b c : XVal) (μ_hat : Measure Ω)
    (sample : Fin n → Ω) : M.psiPrintedOneStepEstimator a b c μ_hat sample =
      MeasureTheory.oneStepEstimator (fun ν ↦ M.psiFunctional ν a b c)
        (fun ν ↦ M.ifPsiPrinted ν a b c) μ_hat sample := rfl
theorem ifTV_def : M.ifTV μ a b ω₀ = M.ifPsiExact μ b b b ω₀ - M.ifPsiExact μ a a a ω₀ := rfl
theorem ifXDE_def : M.ifXDE μ a b c ω₀ = M.ifPsiExact μ b a c ω₀ - M.ifPsiExact μ a a c ω₀ := rfl
theorem ifXIE_def : M.ifXIE μ a b c ω₀ = M.ifPsiExact μ a b c ω₀ - M.ifPsiExact μ a a c ω₀ := rfl
theorem ifXSE_def : M.ifXSE μ a b ω₀ = M.ifPsiExact μ a a b ω₀ - M.ifPsiExact μ a a a ω₀ := rfl
theorem ifXDEIE_def : M.ifXDEIE μ a b c ω₀ = (M.ifPsiExact μ b b c ω₀ - M.ifPsiExact μ a b c ω₀) -
    (M.ifPsiExact μ b a c ω₀ - M.ifPsiExact μ a a c ω₀) := rfl
theorem ifXTESE_def : M.ifXTESE μ a b ω₀ = (M.ifPsiExact μ b b b ω₀ - M.ifPsiExact μ a a b ω₀) -
    (M.ifPsiExact μ b b a ω₀ - M.ifPsiExact μ a a a ω₀) := rfl
end ClosedFormDefLemmas
end InfluenceDefs
/-! ### Part 3: Unconditional Gateaux Derivatives, Propensity Ratios, Mean Zero, and One-Step -/
section InfluenceX
variable [MeasurableSpace Ω] [MeasurableSpace XVal] [MeasurableSingletonClass XVal]
private theorem integrable_printed_diff (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : Measurable M.obsX) (x_z : XVal) (c : ℝ) : Integrable (fun ω ↦
      ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω / M.obsProbX μ x_z - 1) * c) μ :=
  ((((integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton x_z))).div_const _).sub
    (integrable_const 1)).mul_const c
private theorem integrable_printed_of_exact (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : Measurable M.obsX) (x_z : XVal) {D_ex D_pr : Ω → ℝ} {c : ℝ} (hEx : Integrable D_ex μ)
    (hSub : ∀ ω, D_pr ω - D_ex ω = ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω /
      M.obsProbX μ x_z - 1) * c) : Integrable D_pr μ :=
  (funext fun ω ↦ (eq_add_of_sub_eq' (hSub ω)).symm) ▸
    hEx.add (M.integrable_printed_diff μ hX x_z c)
private theorem integral_printed_of_exact_eq_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable M.obsX) {x_z : XVal} (hμX : μ (M.eventX x_z) ≠ 0) {D_ex D_pr : Ω → ℝ} {c : ℝ}
    (hEx : Integrable D_ex μ) (hEx0 : ∫ ω, D_ex ω ∂μ = 0) (hSub : ∀ ω, D_pr ω - D_ex ω =
      ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω / M.obsProbX μ x_z - 1) * c) :
    ∫ ω, D_pr ω ∂μ = 0 := by
  have hXset : MeasurableSet (M.eventX x_z) := hX (measurableSet_singleton x_z)
  rw [funext fun ω ↦ eq_add_of_sub_eq' (hSub ω),
    integral_add hEx (M.integrable_printed_diff μ hX x_z c), hEx0, zero_add, integral_mul_const,
    integral_sub (((integrable_const (1 : ℝ)).indicator hXset).div_const _) (integrable_const 1),
    integral_div, integral_indicator_const_one μ hXset, M.obsProbX_def,
    div_self (measureReal_ne_zero_of_ne_zero μ hμX), integral_const, probReal_univ, one_smul,
    sub_self, zero_mul]
end InfluenceX
section InfluenceXZ
variable [MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSingletonClass ZVal]
  [MeasurableSpace XVal] [MeasurableSingletonClass XVal]
private theorem measurableSet_eventXZ_of (hX : Measurable M.obsX) (hZ : Measurable M.obsZ)
    (x : XVal) (z : ZVal) : MeasurableSet (M.eventXZ x z) :=
  (hX (measurableSet_singleton x)).inter (hZ (measurableSet_singleton z))
/-- Right-hand Gateaux derivative of `M.obsProbZCondX` along `perturbedMeasure` at $t = 0$. -/
theorem hasDerivWithinAt_obsProbZCondX (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hX : Measurable M.obsX) (hZ : Measurable M.obsZ) (z : ZVal) {x_z : XVal}
    (hμX : μ (M.eventX x_z) ≠ 0) (ω₀ : Ω) : HasDerivWithinAt
      (fun t ↦ M.obsProbZCondX (perturbedMeasure μ ω₀ t) z x_z)
      (M.ifObsProbZCondX μ z x_z ω₀) (Set.Ici 0) 0 :=
  hasDerivWithinAt_condProb_perturbedMeasure μ ω₀ (hX (measurableSet_singleton x_z))
    (hZ (measurableSet_singleton z)) hμX
/-- Propensity-ratio Bayes identity for $T_2(z, w)$. -/
theorem ifTerm2_eq_propensityRatio (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable M.obsX)
    (hZ : Measurable M.obsZ) (x_y : XVal) {x_w : XVal} (x_z : XVal) {z : ZVal} (w : WVal)
    (hXZ : μ (M.eventXZ x_w z) ≠ 0) (ω₀ : Ω) : M.ifTerm2 μ x_y x_w x_z z w ω₀ =
      (M.obsProbXCondZ μ x_z z / M.obsProbXCondZ μ x_w z) *
        ((M.eventXZ x_w z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z) *
        (M.obsMeanYXZW μ x_y z w * {ω | M.obsW ω = w}.indicator (fun _ ↦ (1 : ℝ)) ω₀ -
          M.obsMeanYXZW μ x_y z w * M.obsProbWCondXZ μ w x_w z) := by
  have hRatio := M.obsProbZCondX_div_obsProbXZ μ x_w (hX (measurableSet_singleton x_z))
    (hZ (measurableSet_singleton z)) (measureReal_ne_zero_of_ne_zero μ
      fun h0 ↦ hXZ (measure_mono_null (fun _ hω ↦ hω.2) h0))
  rw [ifTerm2, ifObsProbWCondXZ]
  linear_combination (M.eventXZ x_w z).indicator (fun _ ↦ (1 : ℝ)) ω₀ * M.obsMeanYXZW μ x_y z w *
    ({ω | M.obsW ω = w}.indicator (fun _ ↦ (1 : ℝ)) ω₀ - M.obsProbWCondXZ μ w x_w z) * hRatio
end InfluenceXZ
section InfluenceXZW
variable [MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSingletonClass ZVal]
  [MeasurableSpace XVal] [MeasurableSingletonClass XVal]
  [MeasurableSpace WVal] [MeasurableSingletonClass WVal]
private theorem measurableSet_eventXZW_of (hX : Measurable M.obsX) (hZ : Measurable M.obsZ)
    (hW : Measurable M.obsW) (x : XVal) (z : ZVal) (w : WVal) : MeasurableSet (M.eventXZW x z w) :=
  (hX (measurableSet_singleton x)).inter ((hZ (measurableSet_singleton z)).inter
    (hW (measurableSet_singleton w)))
private theorem term1_gen_eq (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable M.obsX)
    (hZ : Measurable M.obsZ) (hW : Measurable M.obsW) {x_y : XVal} (x_w x_z : XVal)
    {z : ZVal} {w : WVal} (hXZW : μ (M.eventXZW x_y z w) ≠ 0) (r : ℝ) (ω₀ : Ω) :
    ((M.eventXZW x_y z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbXZW μ x_y z w * r) *
        M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z =
      (1 / M.obsProbX μ x_z) * (M.obsProbXCondZ μ x_z z / M.obsProbXCondZ μ x_w z) *
        (M.obsProbXCondZW μ x_w z w / M.obsProbXCondZW μ x_y z w) *
        (M.eventXZW x_y z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ * r := by
  have hRatio := M.obsProbWCondXZ_mul_obsProbZCondX_div_obsProbXZW μ x_y
    (M.measurableSet_eventXZ_of hX hZ x_w z) (hX (measurableSet_singleton x_z))
    (hZ (measurableSet_singleton z))
    ((hZ (measurableSet_singleton z)).inter (hW (measurableSet_singleton w)))
    (measureReal_ne_zero_of_ne_zero μ fun h0 ↦ hXZW (measure_mono_null (fun _ hω ↦ hω.2.1) h0))
    (measureReal_ne_zero_of_ne_zero μ fun h0 ↦ hXZW (measure_mono_null (fun _ hω ↦ hω.2) h0))
  linear_combination (M.eventXZW x_y z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ * r * hRatio
/-- Propensity-ratio Bayes identity for $T_1(z, w)$. -/
theorem ifTerm1_eq_propensityRatio (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable M.obsX)
    (hZ : Measurable M.obsZ) (hW : Measurable M.obsW) {x_y : XVal} (x_w x_z : XVal) {z : ZVal}
    {w : WVal} (hXZW : μ (M.eventXZW x_y z w) ≠ 0) (ω₀ : Ω) : M.ifTerm1 μ x_y x_w x_z z w ω₀ =
      (1 / M.obsProbX μ x_z) * (M.obsProbXCondZ μ x_z z / M.obsProbXCondZ μ x_w z) *
        (M.obsProbXCondZW μ x_w z w / M.obsProbXCondZW μ x_y z w) *
        (M.eventXZW x_y z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ *
        (M.obsY ω₀ - M.obsMeanYXZW μ x_y z w) :=
  M.term1_gen_eq μ hX hZ hW x_w x_z hXZW (M.obsY ω₀ - M.obsMeanYXZW μ x_y z w) ω₀
section ComponentDerivW
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable M.obsX) (hZ : Measurable M.obsZ)
  (hW : Measurable M.obsW)
include hX hZ hW
/-- Right-hand Gateaux derivative of `M.obsMeanYXZW` along `perturbedMeasure` at $t = 0$. -/
theorem hasDerivWithinAt_obsMeanYXZW (hY : Measurable M.obsY) (hYi : Integrable M.obsY μ)
    {x_y : XVal} {z : ZVal} {w : WVal} (hXZW : μ (M.eventXZW x_y z w) ≠ 0) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.obsMeanYXZW (perturbedMeasure μ ω₀ t) x_y z w)
      (M.ifObsMeanYXZW μ x_y z w ω₀) (Set.Ici 0) 0 :=
  hasDerivWithinAt_condExpEvent_perturbedMeasure μ ω₀ hY hYi
    (M.measurableSet_eventXZW_of hX hZ hW x_y z w) hXZW
/-- Right-hand Gateaux derivative of `M.obsProbWCondXZ` along `perturbedMeasure` at $t = 0$. -/
theorem hasDerivWithinAt_obsProbWCondXZ (w : WVal) {x_w : XVal} {z : ZVal}
    (hXZ : μ (M.eventXZ x_w z) ≠ 0) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.obsProbWCondXZ (perturbedMeasure μ ω₀ t) w x_w z)
      (M.ifObsProbWCondXZ μ w x_w z ω₀) (Set.Ici 0) 0 :=
  hasDerivWithinAt_condProb_perturbedMeasure μ ω₀ (M.measurableSet_eventXZ_of hX hZ x_w z)
    (hW (measurableSet_singleton w)) hXZ
/-- Right-hand Gateaux derivative of `Real.log ∘ M.obsMeanYXZW` along `perturbedMeasure`. -/
theorem hasDerivWithinAt_log_obsMeanYXZW (hY : Measurable M.obsY) (hYi : Integrable M.obsY μ)
    {x_y : XVal} {z : ZVal} {w : WVal} (hXZW : μ (M.eventXZW x_y z w) ≠ 0)
    (hPos : 0 < M.obsMeanYXZW μ x_y z w) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ Real.log (M.obsMeanYXZW (perturbedMeasure μ ω₀ t) x_y z w))
      (M.ifLogObsMeanYXZW μ x_y z w ω₀) (Set.Ici 0) 0 :=
  ((M.hasDerivWithinAt_obsMeanYXZW μ hX hZ hW hY hYi hXZW ω₀).log
    (by simpa [perturbedMeasure_zero] using hPos.ne')).congr_deriv
    (by simp [perturbedMeasure_zero, M.ifLogObsMeanYXZW_eq_div])
end ComponentDerivW
variable [Fintype ZVal] [Fintype WVal]
section ClosedFormCollapse
variable (μ : Measure Ω) [IsFiniteMeasure μ] (hX : Measurable M.obsX) (hZ : Measurable M.obsZ)
  (hW : Measurable M.obsW)
include hX hZ hW
private theorem sum_generic_terms_eq {x_y x_w : XVal} (x_z : XVal)
    (hXZW : ∀ z w, μ (M.eventXZW x_y z w) ≠ 0) (hXZ : ∀ z, μ (M.eventXZ x_w z) ≠ 0)
    (g : ZVal → WVal → ℝ) (r : ZVal → WVal → Ω → ℝ) (ω₀ : Ω) :
    (∑ z, ∑ w, (((M.eventXZW x_y z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbXZW μ x_y z w *
        r z w ω₀) * M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z +
      g z w * M.ifObsProbWCondXZ μ w x_w z ω₀ * M.obsProbZCondX μ z x_z +
      g z w * M.obsProbWCondXZ μ w x_w z * M.ifObsProbZCondX μ z x_z ω₀)) =
      M.ifPropensityScore μ x_y x_w x_z g (fun z ↦ ∑ w', g z w' * M.obsProbWCondXZ μ w' x_w z)
        r ω₀ - ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z) *
        (∑ z', ∑ w', g z' w' * M.obsProbWCondXZ μ w' x_w z' * M.obsProbZCondX μ z' x_z) := by
  classical
  let z₀ := M.obsZ ω₀; let w₀ := M.obsW ω₀
  dsimp only [ifPropensityScore]; simp_rw [Finset.sum_add_distrib]; rw [add_sub_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [Fintype.sum_eq_single z₀ fun z hz ↦ Finset.sum_eq_zero fun w _ ↦ by
      simp [Set.indicator_of_notMem (show ω₀ ∉ M.eventXZW x_y z w from fun hω ↦ hz hω.2.1.symm)],
      Fintype.sum_eq_single w₀ fun w hw ↦ by simp [Set.indicator_of_notMem
        (show ω₀ ∉ M.eventXZW x_y z₀ w from fun hω ↦ hw hω.2.2.symm)],
      M.term1_gen_eq μ hX hZ hW x_w x_z (hXZW z₀ w₀),
      show (M.eventXZW x_y z₀ w₀).indicator (fun _ ↦ (1 : ℝ)) ω₀ =
        (M.eventX x_y).indicator (fun _ ↦ (1 : ℝ)) ω₀ by
        by_cases hx : M.obsX ω₀ = x_y <;> simp [z₀, w₀, hx]]; ring
  · rw [Fintype.sum_eq_single z₀ fun z hz ↦ Finset.sum_eq_zero fun w _ ↦ by
      simp [ifObsProbWCondXZ,
        Set.indicator_of_notMem (show ω₀ ∉ M.eventXZ x_w z from fun hω ↦ hz hω.2.symm)],
      show (∑ w, g z₀ w * M.ifObsProbWCondXZ μ w x_w z₀ ω₀ * M.obsProbZCondX μ z₀ x_z) =
        ((M.obsProbZCondX μ z₀ x_z / M.obsProbXZ μ x_w z₀) *
          (M.eventXZ x_w z₀).indicator (fun _ ↦ (1 : ℝ)) ω₀) *
          ∑ w, g z₀ w * ({ω | M.obsW ω = w}.indicator (fun _ ↦ (1 : ℝ)) ω₀ -
            M.obsProbWCondXZ μ w x_w z₀) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by rw [ifObsProbWCondXZ]; ring,
      M.obsProbZCondX_div_obsProbXZ μ x_w (hX (measurableSet_singleton x_z))
        (hZ (measurableSet_singleton z₀)) (measureReal_ne_zero_of_ne_zero μ fun h0 ↦
          hXZ z₀ (measure_mono_null (fun _ hω ↦ hω.2) h0)),
      show (M.eventXZ x_w z₀).indicator (fun _ ↦ (1 : ℝ)) ω₀ =
        (M.eventX x_w).indicator (fun _ ↦ (1 : ℝ)) ω₀ by
          by_cases hx : M.obsX ω₀ = x_w <;> simp [z₀, hx]]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_single w₀ fun w hw ↦ by simp [w₀, hw.symm]]; simp [w₀]; ring
  · simp_rw [show ∀ z w, g z w * M.obsProbWCondXZ μ w x_w z * M.ifObsProbZCondX μ z x_z ω₀ =
        ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z *
          (M.eventZ z).indicator (fun _ ↦ (1 : ℝ)) ω₀) * (g z w * M.obsProbWCondXZ μ w x_w z) -
        ((M.eventX x_z).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbX μ x_z) *
          (g z w * M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z) from
      fun z w ↦ by rw [ifObsProbZCondX]; ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; rw [Fintype.sum_eq_single z₀ fun z hz ↦ by simp [z₀, hz.symm]]; simp [z₀]
/-- Exact algebraic collapse of $\sum_{z, w}(T_1 + T_2 + T_3)$ to `M.ifPsiExact`. -/
theorem sum_ifTerms_eq_ifPsiExact {x_y x_w : XVal} (x_z : XVal)
    (hXZW : ∀ z w, μ (M.eventXZW x_y z w) ≠ 0) (hXZ : ∀ z, μ (M.eventXZ x_w z) ≠ 0) (ω₀ : Ω) :
    (∑ z, ∑ w, (M.ifTerm1 μ x_y x_w x_z z w ω₀ + M.ifTerm2 μ x_y x_w x_z z w ω₀ +
      M.ifTerm3 μ x_y x_w x_z z w ω₀)) = M.ifPsiExact μ x_y x_w x_z ω₀ := by
  simpa only [ifTerm1, ifObsMeanYXZW, ifTerm2, ifTerm3, ifPsiExact, ifPropensityScore,
    obsNestedMean_def, psiFunctional_def] using M.sum_generic_terms_eq μ hX hZ hW x_z hXZW hXZ
      (M.obsMeanYXZW μ x_y) (fun z w ω ↦ M.obsY ω - M.obsMeanYXZW μ x_y z w) ω₀
private theorem sum_logRisk_terms_eq_ifLogRiskExact {x_y x_w : XVal} (x_z : XVal)
    (hXZW : ∀ z w, μ (M.eventXZW x_y z w) ≠ 0) (hXZ : ∀ z, μ (M.eventXZ x_w z) ≠ 0) (ω₀ : Ω) :
    (∑ z, ∑ w, (M.ifLogObsMeanYXZW μ x_y z w ω₀ * M.obsProbWCondXZ μ w x_w z *
        M.obsProbZCondX μ z x_z + Real.log (M.obsMeanYXZW μ x_y z w) *
        M.ifObsProbWCondXZ μ w x_w z ω₀ * M.obsProbZCondX μ z x_z +
      Real.log (M.obsMeanYXZW μ x_y z w) * M.obsProbWCondXZ μ w x_w z *
        M.ifObsProbZCondX μ z x_z ω₀)) = M.ifLogRiskExact μ x_y x_w x_z ω₀ := by
  simp_rw [show ∀ z w, M.ifLogObsMeanYXZW μ x_y z w ω₀ =
    (M.eventXZW x_y z w).indicator (fun _ ↦ (1 : ℝ)) ω₀ / M.obsProbXZW μ x_y z w *
      ((M.obsY ω₀ - M.obsMeanYXZW μ x_y z w) / M.obsMeanYXZW μ x_y z w) from
    fun z w ↦ by rw [ifLogObsMeanYXZW]; ring]
  simpa only [ifLogRiskExact, ifPropensityScore, obsNestedLogMean_def, psiLogRiskFunctional_def]
    using M.sum_generic_terms_eq μ hX hZ hW x_z hXZW hXZ
      (fun z w ↦ Real.log (M.obsMeanYXZW μ x_y z w))
      (fun z w ω ↦ (M.obsY ω - M.obsMeanYXZW μ x_y z w) / M.obsMeanYXZW μ x_y z w) ω₀
private theorem sum_product_int_and_zero (x_w x_z : XVal) (d₁ : ZVal → WVal → Ω → ℝ)
    (hd₁ : ∀ z w, Integrable (d₁ z w) μ) (hd₁_zero : ∀ z w, ∫ ω, d₁ z w ω ∂μ = 0)
    (g : ZVal → WVal → ℝ) :
    Integrable (fun ω ↦ ∑ z, ∑ w, (d₁ z w ω * M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z +
      g z w * M.ifObsProbWCondXZ μ w x_w z ω * M.obsProbZCondX μ z x_z +
      g z w * M.obsProbWCondXZ μ w x_w z * M.ifObsProbZCondX μ z x_z ω)) μ ∧
    ∫ ω, (∑ z, ∑ w, (d₁ z w ω * M.obsProbWCondXZ μ w x_w z * M.obsProbZCondX μ z x_z +
      g z w * M.ifObsProbWCondXZ μ w x_w z ω * M.obsProbZCondX μ z x_z +
      g z w * M.obsProbWCondXZ μ w x_w z * M.ifObsProbZCondX μ z x_z ω)) ∂μ = 0 := by
  have h1 (z w) : Integrable (fun ω ↦ d₁ z w ω * M.obsProbWCondXZ μ w x_w z *
      M.obsProbZCondX μ z x_z) μ := ((hd₁ z w).mul_const _).mul_const _
  have h2 (z w) : Integrable (fun ω ↦ g z w * M.ifObsProbWCondXZ μ w x_w z ω *
      M.obsProbZCondX μ z x_z) μ := ((integrable_ifCondProb μ
      (M.measurableSet_eventXZ_of hX hZ x_w z) (hW (measurableSet_singleton w))).const_mul _
      ).mul_const _
  have h3 (z w) : Integrable (fun ω ↦ g z w * M.obsProbWCondXZ μ w x_w z *
      M.ifObsProbZCondX μ z x_z ω) μ := (integrable_ifCondProb μ
      (hX (measurableSet_singleton x_z)) (hZ (measurableSet_singleton z))).const_mul _
  have hI (z w) : Integrable (fun ω ↦ d₁ z w ω * M.obsProbWCondXZ μ w x_w z *
      M.obsProbZCondX μ z x_z + g z w * M.ifObsProbWCondXZ μ w x_w z ω * M.obsProbZCondX μ z x_z +
      g z w * M.obsProbWCondXZ μ w x_w z * M.ifObsProbZCondX μ z x_z ω) μ :=
    ((h1 z w).add (h2 z w)).add (h3 z w)
  refine ⟨integrable_finsetSum _ fun z _ ↦ integrable_finsetSum _ fun w _ ↦ hI z w, ?_⟩
  rw [integral_finsetSum _ fun z _ ↦ integrable_finsetSum _ fun w _ ↦ hI z w]
  refine Finset.sum_eq_zero fun z _ ↦ (integral_finsetSum _ fun w _ ↦ hI z w).trans
    (Finset.sum_eq_zero fun w _ ↦ ?_)
  exact ((integral_add ((h1 z w).add (h2 z w)) (h3 z w)).trans
    (congrArg (· + _) (integral_add (h1 z w) (h2 z w)))).trans (by
      simp only [integral_mul_const, integral_const_mul, hd₁_zero z w,
        show ∫ ω, M.ifObsProbWCondXZ μ w x_w z ω ∂μ = 0 from integral_ifCondProb_eq_zero μ
          (M.measurableSet_eventXZ_of hX hZ x_w z) (hW (measurableSet_singleton w)),
        show ∫ ω, M.ifObsProbZCondX μ z x_z ω ∂μ = 0 from integral_ifCondProb_eq_zero μ
          (hX (measurableSet_singleton x_z)) (hZ (measurableSet_singleton z))]; ring)
variable (hYi : Integrable M.obsY μ) {x_y x_w : XVal} (x_z : XVal)
  (hXZW : ∀ z w, μ (M.eventXZW x_y z w) ≠ 0) (hXZ : ∀ z, μ (M.eventXZ x_w z) ≠ 0)
include hYi hXZW hXZ
private theorem psiExact_int_and_zero :
    Integrable (M.ifPsiExact μ x_y x_w x_z) μ ∧ ∫ ω, M.ifPsiExact μ x_y x_w x_z ω ∂μ = 0 := by
  simp_rw [← funext (M.sum_ifTerms_eq_ifPsiExact μ hX hZ hW x_z hXZW hXZ), ifTerm1, ifTerm2,
    ifTerm3]
  exact M.sum_product_int_and_zero μ hX hZ hW x_w x_z (M.ifObsMeanYXZW μ x_y)
    (fun z w ↦ integrable_ifCondExpEvent μ hYi (M.measurableSet_eventXZW_of hX hZ hW x_y z w))
    (fun z w ↦ integral_ifCondExpEvent_eq_zero μ hYi
      (M.measurableSet_eventXZW_of hX hZ hW x_y z w)) (M.obsMeanYXZW μ x_y)
private theorem logRiskExact_int_and_zero : Integrable (M.ifLogRiskExact μ x_y x_w x_z) μ ∧
    ∫ ω, M.ifLogRiskExact μ x_y x_w x_z ω ∂μ = 0 := by
  simp_rw [← funext (M.sum_logRisk_terms_eq_ifLogRiskExact μ hX hZ hW x_z hXZW hXZ)]
  exact M.sum_product_int_and_zero μ hX hZ hW x_w x_z (M.ifLogObsMeanYXZW μ x_y)
    (fun z w ↦ (funext (M.ifLogObsMeanYXZW_eq_div μ x_y z w)) ▸ (integrable_ifCondExpEvent μ hYi
      (M.measurableSet_eventXZW_of hX hZ hW x_y z w)).div_const _)
    (fun z w ↦ by rw [funext (M.ifLogObsMeanYXZW_eq_div μ x_y z w), integral_div, show ∫ ω,
      M.ifObsMeanYXZW μ x_y z w ω ∂μ = 0 from integral_ifCondExpEvent_eq_zero μ hYi
        (M.measurableSet_eventXZW_of hX hZ hW x_y z w), zero_div])
    (fun z w ↦ Real.log (M.obsMeanYXZW μ x_y z w))
theorem integrable_ifPsiExact : Integrable (M.ifPsiExact μ x_y x_w x_z) μ :=
  (M.psiExact_int_and_zero μ hX hZ hW hYi x_z hXZW hXZ).1
theorem integral_ifPsiExact_eq_zero : ∫ ω, M.ifPsiExact μ x_y x_w x_z ω ∂μ = 0 :=
  (M.psiExact_int_and_zero μ hX hZ hW hYi x_z hXZW hXZ).2
theorem integrable_ifPsiPrinted : Integrable (M.ifPsiPrinted μ x_y x_w x_z) μ :=
  M.integrable_printed_of_exact μ hX x_z (M.integrable_ifPsiExact μ hX hZ hW hYi x_z hXZW hXZ)
    (M.ifPsiPrinted_sub_ifPsiExact μ x_y x_w x_z)
theorem integrable_ifLogRiskExact : Integrable (M.ifLogRiskExact μ x_y x_w x_z) μ :=
  (M.logRiskExact_int_and_zero μ hX hZ hW hYi x_z hXZW hXZ).1
theorem integral_ifLogRiskExact_eq_zero : ∫ ω, M.ifLogRiskExact μ x_y x_w x_z ω ∂μ = 0 :=
  (M.logRiskExact_int_and_zero μ hX hZ hW hYi x_z hXZW hXZ).2
theorem integrable_ifLogRiskPrinted : Integrable (M.ifLogRiskPrinted μ x_y x_w x_z) μ :=
  M.integrable_printed_of_exact μ hX x_z (M.integrable_ifLogRiskExact μ hX hZ hW hYi x_z hXZW hXZ)
    (M.ifLogRiskPrinted_sub_ifLogRiskExact μ x_y x_w x_z)
/-- Exact von Mises error decomposition of `M.psiOneStepEstimator` around true distribution `μ`. -/
theorem psiOneStepEstimator_sub_eq {n : ℕ} (μ_hat : Measure Ω)
    (hHat : Integrable (M.ifPsiExact μ_hat x_y x_w x_z) μ) (sample : Fin n → Ω) :
    M.psiOneStepEstimator x_y x_w x_z μ_hat sample - M.psiFunctional μ x_y x_w x_z =
      MeasureTheory.empiricalMean sample (M.ifPsiExact μ x_y x_w x_z) +
        (MeasureTheory.empiricalMean sample
          (fun ω ↦ M.ifPsiExact μ_hat x_y x_w x_z ω - M.ifPsiExact μ x_y x_w x_z ω) -
          ∫ ω, (M.ifPsiExact μ_hat x_y x_w x_z ω - M.ifPsiExact μ x_y x_w x_z ω) ∂μ) +
        MeasureTheory.vonMisesRemainder (fun ν ↦ M.psiFunctional ν x_y x_w x_z)
          (fun ν ↦ M.ifPsiExact ν x_y x_w x_z) μ_hat μ :=
  MeasureTheory.oneStepEstimator_sub_eq (M.integrable_ifPsiExact μ hX hZ hW hYi x_z hXZW hXZ)
    (M.integral_ifPsiExact_eq_zero μ hX hZ hW hYi x_z hXZW hXZ) hHat sample
end ClosedFormCollapse
section ClosedFormProbMeasure
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (hX : Measurable M.obsX) (hZ : Measurable M.obsZ)
  (hW : Measurable M.obsW)
include hX hZ hW
section CellPositivity
variable (hYi : Integrable M.obsY μ) {x_y x_w x_z : XVal}
  (hXZW : ∀ z w, μ (M.eventXZW x_y z w) ≠ 0) (hXZ : ∀ z, μ (M.eventXZ x_w z) ≠ 0)
  (hμX : μ (M.eventX x_z) ≠ 0)
include hYi hXZW hXZ hμX
/-- Three-term product-rule Gateaux derivative expansion of `M.psiFunctional`. -/
theorem hasDerivWithinAt_psiFunctional (hY : Measurable M.obsY) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.psiFunctional (perturbedMeasure μ ω₀ t) x_y x_w x_z)
      (∑ z : ZVal, ∑ w : WVal, (M.ifTerm1 μ x_y x_w x_z z w ω₀ +
        M.ifTerm2 μ x_y x_w x_z z w ω₀ + M.ifTerm3 μ x_y x_w x_z z w ω₀)) (Set.Ici 0) 0 := by
  refine HasDerivWithinAt.fun_sum fun z _ ↦ HasDerivWithinAt.fun_sum fun w _ ↦ ?_
  refine (((M.hasDerivWithinAt_obsMeanYXZW μ hX hZ hW hY hYi (hXZW z w) ω₀).mul
    (M.hasDerivWithinAt_obsProbWCondXZ μ hX hZ hW w (hXZ z) ω₀)).mul
    (M.hasDerivWithinAt_obsProbZCondX μ hX hZ z hμX ω₀)).congr_deriv ?_
  simp only [Pi.mul_apply, perturbedMeasure_zero, ifTerm1, ifTerm2, ifTerm3]; ring
/-- Closed-form Gateaux derivative of `M.psiFunctional` along `perturbedMeasure` at $t = 0$. -/
theorem hasDerivWithinAt_psiFunctional_closedForm (hY : Measurable M.obsY) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.psiFunctional (perturbedMeasure μ ω₀ t) x_y x_w x_z)
      (M.ifPsiExact μ x_y x_w x_z ω₀) (Set.Ici 0) 0 :=
  (M.hasDerivWithinAt_psiFunctional μ hX hZ hW hYi hXZW hXZ hμX hY ω₀).congr_deriv
    (M.sum_ifTerms_eq_ifPsiExact μ hX hZ hW x_z hXZW hXZ ω₀)
/-- Closed-form Gateaux derivative of `M.psiLogRiskFunctional` along `perturbedMeasure`. -/
theorem hasDerivWithinAt_psiLogRiskFunctional_closedForm (hY : Measurable M.obsY)
    (hPos : ∀ z w, 0 < M.obsMeanYXZW μ x_y z w) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.psiLogRiskFunctional (perturbedMeasure μ ω₀ t) x_y x_w x_z)
      (M.ifLogRiskExact μ x_y x_w x_z ω₀) (Set.Ici 0) 0 := by
  refine (HasDerivWithinAt.fun_sum fun z _ ↦ HasDerivWithinAt.fun_sum fun w _ ↦ ?_).congr_deriv
    (M.sum_logRisk_terms_eq_ifLogRiskExact μ hX hZ hW x_z hXZW hXZ ω₀)
  refine (((M.hasDerivWithinAt_log_obsMeanYXZW μ hX hZ hW hY hYi (hXZW z w) (hPos z w) ω₀).mul
    (M.hasDerivWithinAt_obsProbWCondXZ μ hX hZ hW w (hXZ z) ω₀)).mul
    (M.hasDerivWithinAt_obsProbZCondX μ hX hZ z hμX ω₀)).congr_deriv ?_
  simp only [Pi.mul_apply, perturbedMeasure_zero]; ring
theorem integral_ifPsiPrinted_eq_zero : ∫ ω, M.ifPsiPrinted μ x_y x_w x_z ω ∂μ = 0 :=
  M.integral_printed_of_exact_eq_zero μ hX hμX
    (M.integrable_ifPsiExact μ hX hZ hW hYi x_z hXZW hXZ)
    (M.integral_ifPsiExact_eq_zero μ hX hZ hW hYi x_z hXZW hXZ)
    (M.ifPsiPrinted_sub_ifPsiExact μ x_y x_w x_z)
theorem integral_ifLogRiskPrinted_eq_zero : ∫ ω, M.ifLogRiskPrinted μ x_y x_w x_z ω ∂μ = 0 :=
  M.integral_printed_of_exact_eq_zero μ hX hμX
    (M.integrable_ifLogRiskExact μ hX hZ hW hYi x_z hXZW hXZ)
    (M.integral_ifLogRiskExact_eq_zero μ hX hZ hW hYi x_z hXZW hXZ)
    (M.ifLogRiskPrinted_sub_ifLogRiskExact μ x_y x_w x_z)
/-- Exact von Mises error decomposition of `M.psiPrintedOneStepEstimator` around true `μ`. -/
theorem psiPrintedOneStepEstimator_sub_eq {n : ℕ} (μ_hat : Measure Ω)
    (hHat : Integrable (M.ifPsiPrinted μ_hat x_y x_w x_z) μ) (sample : Fin n → Ω) :
    M.psiPrintedOneStepEstimator x_y x_w x_z μ_hat sample - M.psiFunctional μ x_y x_w x_z =
      MeasureTheory.empiricalMean sample (M.ifPsiPrinted μ x_y x_w x_z) +
        (MeasureTheory.empiricalMean sample
          (fun ω ↦ M.ifPsiPrinted μ_hat x_y x_w x_z ω - M.ifPsiPrinted μ x_y x_w x_z ω) -
          ∫ ω, (M.ifPsiPrinted μ_hat x_y x_w x_z ω - M.ifPsiPrinted μ x_y x_w x_z ω) ∂μ) +
        MeasureTheory.vonMisesRemainder (fun ν ↦ M.psiFunctional ν x_y x_w x_z)
          (fun ν ↦ M.ifPsiPrinted ν x_y x_w x_z) μ_hat μ :=
  MeasureTheory.oneStepEstimator_sub_eq (M.integrable_ifPsiPrinted μ hX hZ hW hYi x_z hXZW hXZ)
    (M.integral_ifPsiPrinted_eq_zero μ hX hZ hW hYi hXZW hXZ hμX) hHat sample
end CellPositivity
variable (hY : Measurable M.obsY) (hYi : Integrable M.obsY μ)
  (hOverlap : ∀ x z w, μ (M.eventXZW x z w) ≠ 0)
include hY hYi hOverlap
private theorem dPsi (x_y x_w x_z : XVal) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.psiFunctional (perturbedMeasure μ ω₀ t) x_y x_w x_z)
      (M.ifPsiExact μ x_y x_w x_z ω₀) (Set.Ici 0) 0 :=
  M.hasDerivWithinAt_psiFunctional_closedForm μ hX hZ hW hYi (hOverlap x_y)
    (M.eventXZ_ne_zero_of_cell μ hOverlap x_w) (M.eventX_ne_zero_of_cell μ hOverlap x_z) hY ω₀
/-- Linearity of Gateaux derivatives for finite linear combinations of `psiFunctional`. -/
theorem hasDerivWithinAt_sum_psiFunctional {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (x_y x_w x_z : ι → XVal) (ω₀ : Ω) : HasDerivWithinAt
      (fun t ↦ ∑ i ∈ s, c i * M.psiFunctional (perturbedMeasure μ ω₀ t) (x_y i) (x_w i) (x_z i))
      (∑ i ∈ s, c i * M.ifPsiExact μ (x_y i) (x_w i) (x_z i) ω₀) (Set.Ici 0) 0 :=
  HasDerivWithinAt.fun_sum fun i _ ↦
    (M.dPsi μ hX hZ hW hY hYi hOverlap (x_y i) (x_w i) (x_z i) ω₀).const_mul (c i)
theorem hasDerivWithinAt_psiTV (x0 x1 : XVal) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.psiFunctional (perturbedMeasure μ ω₀ t) x1 x1 x1 -
      M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x0 x0) (M.ifTV μ x0 x1 ω₀) (Set.Ici 0) 0 := by
  have d := M.dPsi μ hX hZ hW hY hYi hOverlap; exact (d x1 x1 x1 ω₀).sub (d x0 x0 x0 ω₀)
theorem hasDerivWithinAt_psiXDE (x0 x1 x : XVal) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.psiFunctional (perturbedMeasure μ ω₀ t) x1 x0 x -
      M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x0 x) (M.ifXDE μ x0 x1 x ω₀) (Set.Ici 0) 0 := by
  have d := M.dPsi μ hX hZ hW hY hYi hOverlap; exact (d x1 x0 x ω₀).sub (d x0 x0 x ω₀)
theorem hasDerivWithinAt_psiXIE (x0 x1 x : XVal) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x1 x -
      M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x0 x) (M.ifXIE μ x0 x1 x ω₀) (Set.Ici 0) 0 := by
  have d := M.dPsi μ hX hZ hW hY hYi hOverlap; exact (d x0 x1 x ω₀).sub (d x0 x0 x ω₀)
theorem hasDerivWithinAt_psiXSE (x0 x1 : XVal) (ω₀ : Ω) :
    HasDerivWithinAt (fun t ↦ M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x0 x1 -
      M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x0 x0) (M.ifXSE μ x0 x1 ω₀) (Set.Ici 0) 0 := by
  have d := M.dPsi μ hX hZ hW hY hYi hOverlap; exact (d x0 x0 x1 ω₀).sub (d x0 x0 x0 ω₀)
theorem hasDerivWithinAt_psiXDEIE (x0 x1 x : XVal) (ω₀ : Ω) : HasDerivWithinAt (fun t ↦
    (M.psiFunctional (perturbedMeasure μ ω₀ t) x1 x1 x -
      M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x1 x) -
    (M.psiFunctional (perturbedMeasure μ ω₀ t) x1 x0 x -
      M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x0 x)) (M.ifXDEIE μ x0 x1 x ω₀) (Set.Ici 0) 0 :=
  let d := M.dPsi μ hX hZ hW hY hYi hOverlap
  ((d x1 x1 x ω₀).sub (d x0 x1 x ω₀)).sub ((d x1 x0 x ω₀).sub (d x0 x0 x ω₀))
theorem hasDerivWithinAt_psiXTESE (x0 x1 : XVal) (ω₀ : Ω) : HasDerivWithinAt (fun t ↦
    (M.psiFunctional (perturbedMeasure μ ω₀ t) x1 x1 x1 -
      M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x0 x1) -
    (M.psiFunctional (perturbedMeasure μ ω₀ t) x1 x1 x0 -
      M.psiFunctional (perturbedMeasure μ ω₀ t) x0 x0 x0)) (M.ifXTESE μ x0 x1 ω₀) (Set.Ici 0) 0 :=
  let d := M.dPsi μ hX hZ hW hY hYi hOverlap
  ((d x1 x1 x1 ω₀).sub (d x0 x0 x1 ω₀)).sub ((d x1 x1 x0 ω₀).sub (d x0 x0 x0 ω₀))
end ClosedFormProbMeasure
end InfluenceXZW
end StandardFairnessModel
/-! ### Part 4: Centering Counterexamples and Joint Non-Vacuity on Markovian `Bool⁴` SFMs -/
private theorem mf {α β : Type*} [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {f : α → β} : Measurable f := measurable_of_finite f
/-- Binary Markovian `StandardFairnessModel` over `Bool × Bool × Bool × Bool` with $Y \equiv 1$. -/
def constOneSFM : StandardFairnessModel (Bool × Bool × Bool × Bool) Bool Bool Bool Bool Bool Bool
    Bool := ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2.1, fun ω ↦ ω.2.2.2, id, bne,
      fun x z uW ↦ bne (x && z) uW, fun _ _ _ _ ↦ 1⟩
theorem constOneSFM_def : constOneSFM = ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2.1,
    fun ω ↦ ω.2.2.2, id, bne, fun x z uW ↦ bne (x && z) uW, fun _ _ _ _ ↦ 1⟩ := rfl
theorem constOneSFM_isMarkovian : constOneSFM.IsMarkovian witnessMeasure :=
  ⟨mf, mf, mf, mf, mf, mf, mf, mf, witnessSFM_isMarkovian.indep_exog⟩
theorem constOneSFM_overlap (x z w : Bool) : witnessMeasure (constOneSFM.eventXZW x z w) ≠ 0 :=
  witnessSFM_overlap x z w
theorem constOneSFM_psiFunctional_eq_one (ν : Measure (Bool × Bool × Bool × Bool))
    [IsProbabilityMeasure ν] (hOverlap : ∀ x z w, ν (constOneSFM.eventXZW x z w) ≠ 0)
    (x_y x_w x_z : Bool) : constOneSFM.psiFunctional ν x_y x_w x_z = 1 := by
  have hMean (z w : Bool) : constOneSFM.obsMeanYXZW ν x_y z w = 1 :=
    condExpEvent_const MeasurableSet.of_discrete (hOverlap x_y z w) (measure_ne_top ν _) 1
  rw [constOneSFM.psiFunctional_def]; simp_rw [hMean, one_mul, ← Finset.sum_mul,
    constOneSFM.sum_obsProbWCondXZ ν mf mf mf
      (constOneSFM.eventXZ_ne_zero_of_cell ν hOverlap x_w _), one_mul]
  exact constOneSFM.sum_obsProbZCondX ν mf mf (constOneSFM.eventX_ne_zero_of_cell ν hOverlap x_z)
/-- Counterexample for printed centering: on `(constOneSFM, witnessMeasure)` where `obsY = 1`
identically, `ifPsiExact` vanishes identically whereas `ifPsiPrinted` equals
$\frac{\mathbf{1}(X = x_z)}{\mathbb{P}(x_z)} - 1$, equals $-1$ at `(false, false, false, false)`,
and fails `HasDerivWithinAt` at $t = 0$. -/
theorem ifPsiPrinted_ne_gateaux_counterexample :
    (∀ ω₀, constOneSFM.ifPsiExact witnessMeasure false false true ω₀ = 0) ∧
    (∀ ω₀, constOneSFM.ifPsiPrinted witnessMeasure false false true ω₀ =
      (constOneSFM.eventX true).indicator (fun _ ↦ (1 : ℝ)) ω₀ /
        constOneSFM.obsProbX witnessMeasure true - 1) ∧
    constOneSFM.ifPsiPrinted witnessMeasure false false true (false, false, false, false) = -1 ∧
    ¬ HasDerivWithinAt (fun t ↦ constOneSFM.psiFunctional
        (perturbedMeasure witnessMeasure (false, false, false, false) t) false false true)
      (constOneSFM.ifPsiPrinted witnessMeasure false false true (false, false, false, false))
      (Set.Ici 0) 0 := by
  have hMean (z w : Bool) : constOneSFM.obsMeanYXZW witnessMeasure false z w = 1 :=
    condExpEvent_const MeasurableSet.of_discrete (constOneSFM_overlap false z w)
      (measure_ne_top witnessMeasure _) 1
  have hNested (z : Bool) : constOneSFM.obsNestedMean witnessMeasure false false z = 1 := by
    rw [constOneSFM.obsNestedMean_def]; simp_rw [hMean, one_mul]
    exact constOneSFM.sum_obsProbWCondXZ witnessMeasure mf mf mf
      (constOneSFM.eventXZ_ne_zero_of_cell witnessMeasure constOneSFM_overlap false z)
  have hPsi1 := constOneSFM_psiFunctional_eq_one witnessMeasure constOneSFM_overlap false false true
  have hEx0 (ω₀) : constOneSFM.ifPsiExact witnessMeasure false false true ω₀ = 0 := by
    dsimp only [StandardFairnessModel.ifPsiExact, StandardFairnessModel.ifPropensityScore]
    rw [show constOneSFM.obsY ω₀ = 1 from rfl, hMean, hNested, hPsi1]; ring
  have hPr (ω₀) := by
    have hSub := constOneSFM.ifPsiPrinted_sub_ifPsiExact witnessMeasure false false true ω₀
    rw [hEx0 ω₀, sub_zero, hPsi1, mul_one] at hSub; exact hSub
  let ω0 : Bool × Bool × Bool × Bool := (false, false, false, false)
  have hAt0 : constOneSFM.ifPsiPrinted witnessMeasure false false true ω0 = -1 := by
    rw [hPr ω0, Set.indicator_of_notMem (Bool.false_ne_true : ω0 ∉ constOneSFM.eventX true),
      zero_div, zero_sub]
  refine ⟨hEx0, hPr, hAt0, fun hDP ↦ ?_⟩
  have hEq := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici (0 : ℝ)) hDP
    (constOneSFM.dPsi witnessMeasure mf mf mf mf Integrable.of_finite constOneSFM_overlap
      false false true ω0)
  rw [hAt0, hEx0 ω0] at hEq; norm_num at hEq
/-- Binary-outcome Markovian `StandardFairnessModel` over `Bool × Bool × Bool × Bool` with
$Y = \mathbf{1}(U_Y = \mathrm{true}) \in \{0, 1\}$. -/
def binaryLogRiskSFM : StandardFairnessModel (Bool × Bool × Bool × Bool) Bool Bool Bool Bool Bool
    Bool Bool := { constOneSFM with fY := fun _ _ _ uY ↦ if uY then 1 else 0 }
theorem binaryLogRiskSFM_def : binaryLogRiskSFM =
    { constOneSFM with fY := fun _ _ _ uY ↦ if uY then 1 else 0 } := rfl
theorem binaryLogRiskSFM_isMarkovian : binaryLogRiskSFM.IsMarkovian witnessMeasure :=
  ⟨mf, mf, mf, mf, mf, mf, mf, mf, witnessSFM_isMarkovian.indep_exog⟩
theorem binaryLogRiskSFM_overlap (x z w : Bool) :
    witnessMeasure (binaryLogRiskSFM.eventXZW x z w) ≠ 0 := witnessSFM_overlap x z w
theorem binaryLogRiskSFM_poYXZW_binary (x z w : Bool) (ω : Bool × Bool × Bool × Bool) :
    binaryLogRiskSFM.poYXZW x z w ω = 0 ∨ binaryLogRiskSFM.poYXZW x z w ω = 1 := by
  rw [StandardFairnessModel.poYXZW_apply]; cases ω.2.2.2 <;> simp [binaryLogRiskSFM_def]
theorem binaryLogRiskSFM_obsY_binary (ω : Bool × Bool × Bool × Bool) :
    binaryLogRiskSFM.obsY ω = 0 ∨ binaryLogRiskSFM.obsY ω = 1 := by
  rw [StandardFairnessModel.obsY_apply]; cases ω.2.2.2 <;> simp [binaryLogRiskSFM_def, constOneSFM]
theorem binaryLogRiskSFM_outcomeRisk_eq (x z w : Bool) :
    binaryLogRiskSFM.outcomeRisk witnessMeasure x z w = 1 / 3 := by
  have : IsProbabilityMeasure witnessBernoulli := ⟨by
    change ((1 / 3 : ℝ≥0∞) • Measure.dirac true + (2 / 3 : ℝ≥0∞) • Measure.dirac false) Set.univ = 1
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.add_div]
    exact (congrArg (· / 3) (by norm_num : (1 : ℝ≥0∞) + 2 = 3)).trans
      (ENNReal.div_self (by norm_num) (by norm_num))⟩
  let A : Set (Bool × Bool × Bool × Bool) := Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {true}))
  have hInd : binaryLogRiskSFM.poYXZW x z w = A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ⟨_, _, _, b3⟩; rw [StandardFairnessModel.poYXZW_apply]
    cases b3 <;> simp [A, binaryLogRiskSFM_def, constOneSFM_def]
  have hA : witnessMeasure A = 1 / 3 := by
    change (witnessBernoulli.prod (witnessBernoulli.prod
      (witnessBernoulli.prod witnessBernoulli))) A = 1 / 3
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul,
      one_mul]
    change ((1 / 3 : ℝ≥0∞) • Measure.dirac true + (2 / 3 : ℝ≥0∞) • Measure.dirac false) {true} = _
    simp
  rw [binaryLogRiskSFM.outcomeRisk_def, hInd, integral_indicator_const_one witnessMeasure
    MeasurableSet.of_discrete, measureReal_def, hA]; norm_num
theorem binaryLogRiskSFM_obsMeanYXZW_eq (x z w : Bool) :
    binaryLogRiskSFM.obsMeanYXZW witnessMeasure x z w = 1 / 3 :=
  (binaryLogRiskSFM.obsMeanYXZW_eq_outcomeRisk binaryLogRiskSFM_isMarkovian
    (binaryLogRiskSFM_overlap x z w)).trans (binaryLogRiskSFM_outcomeRisk_eq x z w)
/-- Strict interior cell risk $\mu(x, z, w) \in (0, 1)$ across all strata in `binaryLogRiskSFM`. -/
theorem binaryLogRiskSFM_obsMeanYXZW_mem_Ioo (x z w : Bool) :
    0 < binaryLogRiskSFM.obsMeanYXZW witnessMeasure x z w ∧
      binaryLogRiskSFM.obsMeanYXZW witnessMeasure x z w < 1 := by
  rw [binaryLogRiskSFM_obsMeanYXZW_eq]; norm_num
theorem binaryLogRiskSFM_psiLogRiskFunctional_eq (x_y x_w x_z : Bool) :
    binaryLogRiskSFM.psiLogRiskFunctional witnessMeasure x_y x_w x_z = Real.log (1 / 3) := by
  rw [binaryLogRiskSFM.psiLogRiskFunctional_def]; simp_rw [binaryLogRiskSFM_obsMeanYXZW_eq,
    ← Finset.sum_mul, ← Finset.mul_sum, binaryLogRiskSFM.sum_obsProbWCondXZ witnessMeasure mf mf mf
      (binaryLogRiskSFM.eventXZ_ne_zero_of_cell witnessMeasure binaryLogRiskSFM_overlap x_w _),
    mul_one, ← Finset.mul_sum, binaryLogRiskSFM.sum_obsProbZCondX witnessMeasure mf mf
      (binaryLogRiskSFM.eventX_ne_zero_of_cell witnessMeasure binaryLogRiskSFM_overlap x_z),
    mul_one]
/-- Binary-outcome counterexample for printed log-risk centering: on `(binaryLogRiskSFM,
witnessMeasure)` with binary outcome $Y \in \{0, 1\}$ and strict interior risk $1/3 \in (0, 1)$,
at `(x_y, x_w, x_z) = (true, true, true)` and `ω₀ = (false, false, false, false)`, `ifLogRiskExact`
vanishes and is the right-hand Gateaux derivative of `psiLogRiskFunctional`, whereas
`ifLogRiskPrinted` is nonzero and fails `HasDerivWithinAt` at $t = 0$. -/
theorem ifLogRiskPrinted_ne_gateaux_counterexample :
    binaryLogRiskSFM.ifLogRiskExact witnessMeasure true true true (false, false, false, false) = 0 ∧
    binaryLogRiskSFM.ifLogRiskPrinted witnessMeasure true true true
      (false, false, false, false) ≠ 0 ∧
    HasDerivWithinAt (fun t ↦ binaryLogRiskSFM.psiLogRiskFunctional
        (perturbedMeasure witnessMeasure (false, false, false, false) t) true true true)
      (binaryLogRiskSFM.ifLogRiskExact witnessMeasure true true true (false, false, false, false))
      (Set.Ici 0) 0 ∧
    ¬ HasDerivWithinAt (fun t ↦ binaryLogRiskSFM.psiLogRiskFunctional
        (perturbedMeasure witnessMeasure (false, false, false, false) t) true true true)
      (binaryLogRiskSFM.ifLogRiskPrinted witnessMeasure true true true (false, false, false, false))
      (Set.Ici 0) 0 := by
  let ω0 : Bool × Bool × Bool × Bool := (false, false, false, false)
  have hNotX : ω0 ∉ binaryLogRiskSFM.eventX true := Bool.false_ne_true
  have hEx0 : binaryLogRiskSFM.ifLogRiskExact witnessMeasure true true true ω0 = 0 := by
    simp [StandardFairnessModel.ifLogRiskExact, StandardFairnessModel.ifPropensityScore,
      Set.indicator_of_notMem hNotX]
  have hPrNe : binaryLogRiskSFM.ifLogRiskPrinted witnessMeasure true true true ω0 ≠ 0 := by
    have hSub := binaryLogRiskSFM.ifLogRiskPrinted_sub_ifLogRiskExact witnessMeasure true true true
      ω0
    rw [hEx0, sub_zero, Set.indicator_of_notMem hNotX, zero_div, zero_sub, neg_one_mul,
      binaryLogRiskSFM_psiLogRiskFunctional_eq] at hSub
    exact hSub ▸ neg_ne_zero.mpr (Real.log_neg (by norm_num) (by norm_num)).ne
  have hD := binaryLogRiskSFM.hasDerivWithinAt_psiLogRiskFunctional_closedForm witnessMeasure
    mf mf mf Integrable.of_finite (binaryLogRiskSFM_overlap true)
    (binaryLogRiskSFM.eventXZ_ne_zero_of_cell witnessMeasure binaryLogRiskSFM_overlap true)
    (binaryLogRiskSFM.eventX_ne_zero_of_cell witnessMeasure binaryLogRiskSFM_overlap true) mf
    (fun z w ↦ (binaryLogRiskSFM_obsMeanYXZW_mem_Ioo true z w).1) ω0
  exact ⟨hEx0, hPrNe, hD, fun hDP ↦ hPrNe
    ((UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici (0 : ℝ)) hDP hD).trans hEx0)⟩
/-- Strictly positive stratum outcome means on `(witnessSFM, witnessMeasure)` for `x = true`. -/
theorem witnessSFM_obsMeanYXZW_true_pos (z w : Bool) :
    0 < witnessSFM.obsMeanYXZW witnessMeasure true z w := by
  refine lt_of_lt_of_le zero_lt_one ?_; rw [witnessSFM.obsMeanYXZW_eq_outcomeRisk
    witnessSFM_isMarkovian (witnessSFM_overlap true z w), witnessSFM.outcomeRisk_def,
    show (1 : ℝ) = ∫ _ : Bool × Bool × Bool × Bool, (1 : ℝ) ∂witnessMeasure by simp]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun ⟨_, _, _, b3⟩ ↦ ?_
  change (1 : ℝ) ≤ (if true then 1 else 0) + (if z then 1 else 0) + (if w then 1 else 0) +
    (if true && w then 3 else 0) + (if b3 then 3 else 0)
  cases z <;> cases w <;> cases b3 <;> norm_num
/-- Joint non-vacuity of both difference-scale and log-risk-scale closed-form Gateaux derivative
theorems on `(witnessSFM, witnessMeasure)`. -/
theorem witnessSFM_hasDerivWithinAt_both_scales (x_w x_z : Bool) (ω₀ : Bool × Bool × Bool × Bool) :
    HasDerivWithinAt (fun t ↦ witnessSFM.psiFunctional (perturbedMeasure witnessMeasure ω₀ t)
      true x_w x_z) (witnessSFM.ifPsiExact witnessMeasure true x_w x_z ω₀) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun t ↦ witnessSFM.psiLogRiskFunctional
      (perturbedMeasure witnessMeasure ω₀ t) true x_w x_z)
      (witnessSFM.ifLogRiskExact witnessMeasure true x_w x_z ω₀) (Set.Ici 0) 0 :=
  ⟨witnessSFM.dPsi witnessMeasure mf mf mf mf Integrable.of_finite witnessSFM_overlap true x_w x_z
      ω₀, witnessSFM.hasDerivWithinAt_psiLogRiskFunctional_closedForm witnessMeasure mf mf mf
      Integrable.of_finite (witnessSFM_overlap true)
      (witnessSFM.eventXZ_ne_zero_of_cell witnessMeasure witnessSFM_overlap x_w)
      (witnessSFM.eventX_ne_zero_of_cell witnessMeasure witnessSFM_overlap x_z) mf
      witnessSFM_obsMeanYXZW_true_pos ω₀⟩
end Papers.arxiv_2411_08861
