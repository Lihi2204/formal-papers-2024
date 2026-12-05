module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation
public import Papers.arxiv_2412_00587.EmbeddedRenewal

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Process.MarkovChain
import TauCeti.Probability.Process.StoppedValue

/-!
# Cycle-Renewal Integrals and Iterated Return Stopping Times

Develops the real-valued cycle-occupation integral representation of Khasminskii's invariant
measure `renewalInvariantMeasure` and the strong-Markov iterated return stopping-time machinery
for Section 4 of Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls* (`arXiv:2412.00587`).

## Main declarations

* `Papers.arxiv_2412_00587.renewalInvariantMeasure_real_apply`,
  `Papers.arxiv_2412_00587.integral_renewalInvariantMeasure_eq`: real-valued integral
  representations of Khasminskii's cycle-occupation measure `π^u`.
* `Papers.arxiv_2412_00587.addShiftStoppingTime`,
  `Papers.arxiv_2412_00587.iterReturnTime`,
  `Papers.arxiv_2412_00587.isStoppingTime_iterReturnTime`,
  `Papers.arxiv_2412_00587.ae_iterReturnTime_ne_top`,
  `Papers.arxiv_2412_00587.integral_stoppedValue_iterReturnTime`: iterated return times and
  identification of the stopped-state distribution with `(Π^u)^k(x, ·)`.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 4 (lines 375–410, 475–487).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Real-Valued Integrals Against Khasminskii's Cycle-Occupation Measure -/

section RenewalIntegrals

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

theorem measurable_cycleSum_real' {R R₁ : Set E}
    (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {g : E → ℝ} (hg : Measurable g) :
    Measurable (fun ω : ℕ → E ↦
      ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)) := by
  intro s hs
  have htoNat : Measurable (fun ω : ℕ → E ↦ (returnTimeAfterExit R R₁ ω).toNat) :=
    (measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁)
  have heq : (fun ω : ℕ → E ↦
        ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)) ⁻¹' s =
      ⋃ m : ℕ, {ω : ℕ → E | (returnTimeAfterExit R R₁ ω).toNat = m} ∩
        {ω : ℕ → E | (∑ i ∈ Finset.range m, g (ω i)) ∈ s} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    ((measurableSet_singleton m).preimage htoNat).inter
      ((Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)) hs)

theorem integrable_cycleSum_of_EC' (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (v : E → U) (hv : Measurable v) {x : E} (hx : x ∈ R)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    Integrable (fun ω : ℕ → E ↦
      ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i))
      (controlledChainLaw P v hv x) := by
  have hM0 : 0 ≤ M := (abs_nonneg (g x)).trans (hM x)
  have hsum_m := measurable_cycleSum_real' hR hR₁ hg
  refine ⟨hsum_m.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hfin : ∫⁻ ω, ENNReal.ofReal
      ‖∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)‖
      ∂(controlledChainLaw P v hv x) ≤ ENNReal.ofReal (M₂ * M) := by
    calc
      ∫⁻ ω, ENNReal.ofReal
          ‖∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)‖
          ∂(controlledChainLaw P v hv x)
        ≤ ∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) * ENNReal.ofReal M
            ∂(controlledChainLaw P v hv x) := by
          refine lintegral_mono fun ω ↦ ?_
          rw [Real.norm_eq_abs]
          have habs : |∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)| ≤
              ((returnTimeAfterExit R R₁ ω).toNat : ℝ) * M :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun i _ ↦ hM (ω i)).trans_eq
                (by simp [Finset.sum_const, nsmul_eq_mul]))
          refine (ENNReal.ofReal_le_ofReal habs).trans_eq ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞)
            ∂(controlledChainLaw P v hv x)) * ENNReal.ofReal M := by
          refine lintegral_mul_const _ ?_
          exact (measurable_of_countable _).comp
            ((measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁))
      _ ≤ ENNReal.ofReal M₂ * ENNReal.ofReal M := by
          gcongr
          exact lintegral_toNat_returnTimeAfterExit_le P hEC v hv hx
      _ = ENNReal.ofReal (M₂ * M) := (ENNReal.ofReal_mul (embeddedCycleBound_iff.mp hEC).1.le).symm
  exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top

theorem measurable_integral_controlledChainLaw (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u : E → U) (hu : Measurable u) {F : (ℕ → E) → ℝ} (hF : Measurable F) :
    Measurable (fun x : E ↦ ∫ ω, F ω ∂(controlledChainLaw P u hu x)) := by
  have heq : (fun x : E ↦ ∫ ω, F ω ∂(controlledChainLaw P u hu x)) =
      fun x : E ↦ ∫ ω, F ω ∂((controlledKernel P u hu).markovChainKernel x) := by
    ext x
    rw [Kernel.markovChainKernel_apply, controlledChainLaw_def]
  rw [heq]
  exact (hF.stronglyMeasurable.comp_snd.integral_kernel_prod_right
    (κ := (controlledKernel P u hu).markovChainKernel)).measurable

theorem integral_cycleSum_nonneg_of_nonneg (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    (u : E → U) (hu : Measurable u) (x : E)
    {g : E → ℝ} (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) :
    (∫⁻ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, ENNReal.ofReal (g (ω i))
        ∂(controlledChainLaw P u hu x)).toReal =
      ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
        ∂(controlledChainLaw P u hu x) := by
  have hsum_m := measurable_cycleSum_real' hR hR₁ hg
  have hcongr : ∀ ω : ℕ → E,
      (∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, ENNReal.ofReal (g (ω i))) =
        ENNReal.ofReal (∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)) :=
    fun ω ↦ (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hg0 (ω i)).symm
  simp_rw [hcongr]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun i _ ↦ hg0 (ω i))
    hsum_m.aestronglyMeasurable]

theorem integral_toNat_returnTimeAfterExit_bounds (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) :
    1 ≤ ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x) ∧
      ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x) ≤ M₂ := by
  have hM2 : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  have h1 := one_le_lintegral_toNat_returnTimeAfterExit P hR hR₁ hsub hEC u hu hx
  have h2 := lintegral_toNat_returnTimeAfterExit_le P hEC u hu hx
  have heq : (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞)
        ∂(controlledChainLaw P u hu x)).toReal =
      ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x) := by
    have h := integral_cycleSum_nonneg_of_nonneg P hR hR₁ u hu x measurable_const
      (fun _ ↦ zero_le_one)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h
  rw [← heq]
  refine ⟨?_, ?_⟩
  · have htr := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) h1
    simpa using htr
  · have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    simpa [ENNReal.toReal_ofReal hM2.le] using htr

theorem integral_renewalInvariantMeasure_eq (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) (μ : Measure R) [IsProbabilityMeasure μ]
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    ∫ y, g y ∂(renewalInvariantMeasure P R R₁ u hu μ) =
      (∫ x : R,
        (∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
          ∂(controlledChainLaw P u hu x.1)) ∂μ) /
      (∫ x : R,
        (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x.1)) ∂μ) := by
  have _ : IsProbabilityMeasure (renewalInvariantMeasure P R R₁ u hu μ) :=
    isProbabilityMeasure_renewalInvariantMeasure_of_prob P hR hR₁ hsub hEC u hu μ
  let denomENN : ℝ≥0∞ :=
    ∫⁻ x : R, (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞)
      ∂(controlledChainLaw P u hu x.1)) ∂μ
  obtain ⟨hden1, hden2⟩ := renewalDenom_bounds P hR hR₁ hsub hEC u hu μ
  have hL_meas : Measurable (fun ω : ℕ → E ↦ ((returnTimeAfterExit R R₁ ω).toNat : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁))
  have hL_int_meas : Measurable (fun x : R ↦
      ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x.1)) :=
    (measurable_integral_controlledChainLaw P u hu hL_meas).comp measurable_subtype_coe
  have hden_eq : denomENN.toReal =
      ∫ x : R,
        (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x.1)) ∂μ := by
    have heq_in : ∀ x : R,
        (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu x.1)) =
          ENNReal.ofReal
            (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x.1)) := by
      intro x
      have hsub_eq : (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞)
            ∂(controlledChainLaw P u hu x.1)).toReal =
          ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x.1) := by
        have h := integral_cycleSum_nonneg_of_nonneg P hR hR₁ u hu x.1 measurable_const
          (fun _ ↦ zero_le_one)
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h
      rw [← hsub_eq, ENNReal.ofReal_toReal]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (lintegral_toNat_returnTimeAfterExit_le P hEC u hu x.2)
    have htoReal : denomENN.toReal =
        (∫⁻ x : R, ENNReal.ofReal
          (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ)
            ∂(controlledChainLaw P u hu x.1)) ∂μ).toReal := by
      dsimp [denomENN]
      simp_rw [heq_in]
    rw [htoReal, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦
        (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC u hu x.2).1.trans'
          zero_le_one)
      hL_int_meas.aestronglyMeasurable]
  let occ : (ℕ → E) → Measure E := fun ω ↦
    Measure.sum fun i : Fin (returnTimeAfterExit R R₁ ω).toNat ↦ Measure.dirac (ω i.1)
  let κ_occ : R → Measure E := fun x ↦ (controlledChainLaw P u hu x.1).bind occ
  have hm_occ : Measurable occ := measurable_cycleOccupationMeasure hR hR₁
  have hm_law : Measurable (fun x : R ↦ controlledChainLaw P u hu x.1) := by
    have heq : (fun x : R ↦ controlledChainLaw P u hu x.1) =
        (fun y : E ↦ markovChainLaw (Measure.dirac y) (controlledKernel P u hu)) ∘ Subtype.val :=
      funext fun x ↦ controlledChainLaw_def P u hu x.1
    rw [heq]
    exact (controlledKernel P u hu).measurable_markovChainLaw_dirac.comp measurable_subtype_coe
  have hm_bind : Measurable κ_occ := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp_rw [κ_occ, Measure.bind_apply hA hm_occ.aemeasurable]
    exact (Measure.measurable_lintegral ((Measure.measurable_coe hA).comp hm_occ)).comp hm_law
  have hren_eq : renewalInvariantMeasure P R R₁ u hu μ = denomENN⁻¹ • (μ.bind κ_occ) := by
    rw [renewalInvariantMeasure_def]
  have hfin_bind : IsFiniteMeasure (μ.bind κ_occ) := by
    refine ⟨?_⟩
    have huniv : (μ.bind κ_occ) univ = denomENN := by
      rw [Measure.bind_apply MeasurableSet.univ hm_bind.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [κ_occ]
      rw [Measure.bind_apply MeasurableSet.univ hm_occ.aemeasurable]
      refine lintegral_congr fun ω ↦ ?_
      simp [occ]
    rw [huniv]
    exact lt_of_le_of_lt hden2 ENNReal.ofReal_lt_top
  have hg_bind_int : Integrable g (μ.bind κ_occ) :=
    Integrable.of_bound hg.aestronglyMeasurable M (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hM y)
  have hinner_eq : ∀ x : R,
      ∫ y, g y ∂(κ_occ x) =
        ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
          ∂(controlledChainLaw P u hu x.1) := by
    intro x
    have hg_occ_all : ∀ ω : ℕ → E, Integrable g (occ ω) := fun ω ↦ by
      have : IsFiniteMeasure (occ ω) := ⟨by simp [occ]⟩
      exact Integrable.of_bound hg.aestronglyMeasurable M
        (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM y)
    have hg_abs_int : Integrable (fun ω : ℕ → E ↦ ∫ y, ‖g y‖ ∂(occ ω))
        (controlledChainLaw P u hu x.1) := by
      have heq_f : (fun ω : ℕ → E ↦ ∫ y, ‖g y‖ ∂(occ ω)) =
          fun ω : ℕ → E ↦ ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, |g (ω i)| := by
        ext ω
        dsimp only [occ]
        rw [integral_sum_measure (hg_occ_all ω).norm, tsum_fintype,
          Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∫ y, ‖g y‖ ∂(Measure.dirac (ω i)))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_dirac' _ _ hg.norm.stronglyMeasurable, Real.norm_eq_abs]
      rw [heq_f]
      exact integrable_cycleSum_of_EC' P hR hR₁ hEC u hu x.2
        (continuous_abs.measurable.comp hg) (fun y ↦ by simpa using hM y)
    have hbind_int := (Measure.integrable_bind_iff hm_occ hg.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hg_occ_all, hg_abs_int⟩
    dsimp only [κ_occ]
    rw [Measure.integral_bind hm_occ.aemeasurable hbind_int]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [occ]
    rw [integral_sum_measure (hg_occ_all ω), tsum_fintype,
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∫ y, g y ∂(Measure.dirac (ω i)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_dirac' _ _ hg.stronglyMeasurable]
  have hbind_eq : ∫ y, g y ∂(μ.bind κ_occ) = ∫ x : R, (∫ y, g y ∂(κ_occ x)) ∂μ :=
    Measure.integral_bind hm_bind.aemeasurable hg_bind_int
  rw [hren_eq, integral_smul_measure, ENNReal.toReal_inv, hden_eq, hbind_eq]
  simp_rw [hinner_eq]
  rw [smul_eq_mul, inv_mul_eq_div]

theorem renewalInvariantMeasure_real_apply (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) (μ : Measure R) [IsProbabilityMeasure μ]
    {B : Set E} (hB : MeasurableSet B) :
    (renewalInvariantMeasure P R R₁ u hu μ).real B =
      (∫ x : R,
        (∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
          B.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P u hu x.1)) ∂μ) /
      (∫ x : R,
        (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x.1)) ∂μ) := by
  have h := integral_renewalInvariantMeasure_eq P hR hR₁ hsub hEC u hu μ
    ((measurable_const (a := (1 : ℝ))).indicator hB) (M := 1)
    (fun y ↦ by by_cases hy : y ∈ B <;> simp [hy])
  simpa [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] using h

end RenewalIntegrals

/-! ### Iterated Return Stopping Times and Embedded Chain Laws -/

section IterReturnTime

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- Concatenation `τ + σ ∘ θ_τ` of two stopping times on path space `ℕ → E`. -/
def addShiftStoppingTime (τ σ : (ℕ → E) → ℕ∞) (ω : ℕ → E) : ℕ∞ :=
  if τ ω = ⊤ then ⊤ else τ ω + σ ((shift E)^[(τ ω).toNat] ω)

omit [MeasurableSpace E] in
theorem addShiftStoppingTime_def (τ σ : (ℕ → E) → ℕ∞) (ω : ℕ → E) :
    addShiftStoppingTime τ σ ω =
      if τ ω = ⊤ then ⊤ else τ ω + σ ((shift E)^[(τ ω).toNat] ω) := by
  rfl

theorem isStoppingTime_add_shift {τ σ : (ℕ → E) → ℕ∞}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) τ)
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) σ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) (addShiftStoppingTime τ σ) := by
  intro n
  change MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
    {ω : ℕ → E | addShiftStoppingTime τ σ ω ≤ (n : ℕ∞)}
  have heq : {ω : ℕ → E | addShiftStoppingTime τ σ ω ≤ (n : ℕ∞)} =
      ⋃ k ∈ Finset.range (n + 1),
        {ω : ℕ → E | τ ω = (k : ℕ∞)} ∩
          ((shift E)^[k]) ⁻¹' {ω' : ℕ → E | σ ω' ≤ ((n - k : ℕ) : ℕ∞)} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_range, mem_iUnion, mem_inter_iff, mem_preimage,
      addShiftStoppingTime_def]
    constructor
    · intro hle
      have hτ_fin : τ ω ≠ ⊤ := fun htop ↦ by simp [htop] at hle
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ_fin] at hle
      lift τ ω to ℕ using hτ_fin with k hk
      have hk_le : k ≤ n := Nat.cast_le.mp (le_trans le_self_add hle)
      refine ⟨k, Nat.lt_succ_of_le hk_le, rfl, ?_⟩
      rw [ENat.toNat_natCast] at hle
      have hσ_fin : σ ((shift E)^[k] ω) ≠ ⊤ := fun htop ↦ by simp [htop] at hle
      lift σ ((shift E)^[k] ω) to ℕ using hσ_fin with m hm
      have hkm : k + m ≤ n := by
        have h1 : ((k + m : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
          simpa [Nat.cast_add] using hle
        exact Nat.cast_le.mp h1
      exact Nat.cast_le.mpr (by omega)
    · rintro ⟨k, hk_lt, hk, hm⟩
      have hτ_fin : τ ω ≠ ⊤ := by simp [hk]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ_fin, hk, ENat.toNat_natCast]
      have hσ_fin : σ ((shift E)^[k] ω) ≠ ⊤ := fun htop ↦ by simp [htop] at hm
      lift σ ((shift E)^[k] ω) to ℕ using hσ_fin with m hm'
      have hmn : m ≤ n - k := Nat.cast_le.mp hm
      have hkm : k + m ≤ n := by omega
      simpa [← Nat.cast_add] using (Nat.cast_le.mpr hkm : ((k + m : ℕ) : ℕ∞) ≤ (n : ℕ∞))
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
      {ω : ℕ → E | τ ω = (k : ℕ∞)} :=
    (Filtration.piLE (X := fun _ : ℕ ↦ E)).mono hk_le _
      (hτ.measurableSet_eq_of_countable k)
  have h2 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) (k + (n - k))]
      (((shift E)^[k]) ⁻¹' {ω' : ℕ → E | σ ω' ≤ ((n - k : ℕ) : ℕ∞)}) :=
    measurableSet_preimage_shift_iterate_piLE k (n - k) (hσ (n - k))
  have hkn : k + (n - k) = n := Nat.add_sub_of_le hk_le
  rw [hkn] at h2
  exact h1.inter h2

/-- Iterated return stopping times `T_k` to `R` after exiting `R₁`. -/
def iterReturnTime (R R₁ : Set E) : ℕ → (ℕ → E) → ℕ∞
  | 0, _ => 0
  | k + 1, ω => addShiftStoppingTime (iterReturnTime R R₁ k) (returnTimeAfterExit R R₁) ω

omit [MeasurableSpace E] in
@[simp]
theorem iterReturnTime_zero (R R₁ : Set E) (ω : ℕ → E) :
    iterReturnTime R R₁ 0 ω = 0 := by
  rfl

omit [MeasurableSpace E] in
theorem iterReturnTime_succ (R R₁ : Set E) (k : ℕ) (ω : ℕ → E) :
    iterReturnTime R R₁ (k + 1) ω =
      addShiftStoppingTime (iterReturnTime R R₁ k) (returnTimeAfterExit R R₁) ω := by
  rfl

theorem isStoppingTime_iterReturnTime {R R₁ : Set E}
    (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (k : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ E)) (iterReturnTime R R₁ k) := by
  induction k with
  | zero => exact isStoppingTime_const _ 0
  | succ k ih => exact isStoppingTime_add_shift ih (isStoppingTime_returnTimeAfterExit hR hR₁)

omit [MeasurableSpace E] in
theorem iterReturnTime_le_succ (R R₁ : Set E) (k : ℕ) (ω : ℕ → E) :
    iterReturnTime R R₁ k ω ≤ iterReturnTime R R₁ (k + 1) ω := by
  rw [iterReturnTime_succ, addShiftStoppingTime_def]
  split_ifs with htop
  · simp [htop]
  · exact le_self_add

omit [MeasurableSpace E] in
theorem iterReturnTime_mono {R R₁ : Set E} {i j : ℕ} (hij : i ≤ j) (ω : ℕ → E) :
    iterReturnTime R R₁ i ω ≤ iterReturnTime R R₁ j ω := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iterReturnTime_le_succ R R₁ _ ω)

omit [MeasurableSpace E] in
private lemma stoppedValue_eval_of_eq {τ : (ℕ → E) → ℕ∞} {ω : ℕ → E} {m : ℕ}
    (h : τ ω = (m : ℕ∞)) :
    stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) τ ω = ω m := by
  cases hτ : τ ω with
  | top => simp [hτ] at h
  | coe n =>
    have hn : n = m := by simpa [hτ] using h
    subst hn
    simp [stoppedValue, hτ]

omit [MeasurableSpace E] in
theorem iterReturnTime_mem_R {R R₁ : Set E} {k : ℕ} {ω : ℕ → E}
    (h0 : ω 0 ∈ R) (hfin : iterReturnTime R R₁ k ω ≠ ⊤) :
    stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ k) ω ∈ R := by
  cases k with
  | zero =>
    rw [stoppedValue_eval_of_eq ((iterReturnTime_zero R R₁ ω).trans Nat.cast_zero.symm)]
    exact h0
  | succ k =>
    rw [iterReturnTime_succ, addShiftStoppingTime_def] at hfin
    have hTk : iterReturnTime R R₁ k ω ≠ ⊤ := fun htop ↦ by simp [htop] at hfin
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTk] at hfin
    have hτ : returnTimeAfterExit R R₁ ((shift E)^[(iterReturnTime R R₁ k ω).toNat] ω) ≠ ⊤ :=
      fun htop ↦ by simp [htop] at hfin
    have hmem := returnTimeAfterExit_mem_R hτ
    lift iterReturnTime R R₁ k ω to ℕ using hTk with a ha
    lift returnTimeAfterExit R R₁ ((shift E)^[(a : ℕ∞).toNat] ω) to ℕ using hτ with b hb
    have hsucc : iterReturnTime R R₁ (k + 1) ω = ((a + b : ℕ) : ℕ∞) := by
      rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_right_iff.mpr (by simp [← ha]),
        ← ha, ← hb, Nat.cast_add]
    have hval : stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ (k + 1)) ω =
        ω (a + b) :=
      stoppedValue_eval_of_eq hsucc
    rw [ENat.toNat_natCast, shift_iterate_apply] at hmem
    rw [hval, Nat.add_comm]
    exact hmem

theorem ae_iterReturnTime_ne_top (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) (k : ℕ) :
    ∀ᵐ ω ∂(controlledChainLaw P u hu x),
      iterReturnTime R R₁ k ω ≠ ⊤ ∧
        stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ k) ω ∈ R := by
  have h0_mem : ∀ᵐ ω ∂(controlledChainLaw P u hu x), ω 0 ∈ R := by
    rw [ae_iff]
    have hmap : ((controlledChainLaw P u hu x).map (fun ω : ℕ → E ↦ ω 0)) Rᶜ =
        (controlledChainLaw P u hu x) {ω : ℕ → E | ω 0 ∉ R} :=
      Measure.map_apply (measurable_pi_apply 0) hR.compl
    rw [← hmap, controlledChainLaw_def, markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ hR.compl]
    simp [hx]
  suffices hfin : ∀ᵐ ω ∂(controlledChainLaw P u hu x), iterReturnTime R R₁ k ω ≠ ⊤ by
    filter_upwards [hfin, h0_mem] with ω h1 h2
    exact ⟨h1, iterReturnTime_mem_R h2 h1⟩
  induction k with
  | zero => exact Eventually.of_forall fun _ ↦ by simp
  | succ k ih =>
    have hTk := isStoppingTime_iterReturnTime hR hR₁ k
    let X := stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ k)
    let θ := stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k)
    have hX_meas : Measurable X :=
      (Filtration.adapted_piLE.measurable_stoppedValue hTk).mono hTk.measurableSpace_le le_rfl
    have hθ_meas : Measurable θ :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hTk.measurable'
    have ih' : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (controlledKernel P u hu),
        iterReturnTime R R₁ k ω ≠ ⊤ := by
      rw [← controlledChainLaw_def]
      exact ih
    have hlaw : ((controlledChainLaw P u hu x).map θ) =
        markovChainLaw ((controlledChainLaw P u hu x).map X) (controlledKernel P u hu) := by
      have h1 := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top
        (Measure.dirac x) (controlledKernel P u hu) hTk ih' (A := Set.univ) MeasurableSet.univ
      simpa [controlledChainLaw_def, θ, X] using h1
    have hS_top : MeasurableSet {ω' : ℕ → E | returnTimeAfterExit R R₁ ω' = ⊤} :=
      (measurableSet_singleton ⊤).preimage (measurable_returnTimeAfterExit hR hR₁)
    have hnull_shift : (controlledChainLaw P u hu x)
        (θ ⁻¹' {ω' : ℕ → E | returnTimeAfterExit R R₁ ω' = ⊤}) = 0 := by
      rw [← Measure.map_apply hθ_meas hS_top, hlaw, Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hS_top (Kernel.aemeasurable _), lintegral_map
          ((controlledKernel P u hu).markovChainKernel.measurable_coe hS_top) hX_meas]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ih, h0_mem] with ω hfin h0
      have hmem : X ω ∈ R := iterReturnTime_mem_R h0 hfin
      rw [Kernel.markovChainKernel_apply, ← controlledChainLaw_def]
      exact (ae_returnTimeAfterExit_ne_top_and_pos P hR hR₁ hsub hEC u hu hmem).1
    have hτ_fin : ∀ᵐ ω ∂(controlledChainLaw P u hu x), returnTimeAfterExit R R₁ (θ ω) ≠ ⊤ := by
      rw [ae_iff]
      simpa only [Set.preimage_ofPred_eq, mem_ofPred_eq, not_not] using hnull_shift
    filter_upwards [ih, hτ_fin] with ω hfin_k hfin_τ
    rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin_k]
    have hθ_eq : θ ω = (shift E)^[(iterReturnTime R R₁ k ω).toNat] ω := by
      dsimp [θ, stoppedValue]
      lift iterReturnTime R R₁ k ω to ℕ using hfin_k with a
      simp
    rw [← hθ_eq]
    intro htop
    rcases WithTop.add_eq_top.mp htop with h1 | h2
    · exact hfin_k h1
    · exact hfin_τ h2

theorem integral_stoppedValue_iterReturnTime (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) (x : R) (k : ℕ)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    ∫ ω, g (stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ k) ω)
        ∂(controlledChainLaw P u hu x.1) =
      ∫ z : R, g z.1 ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x) := by
  let _ := isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC
  induction k generalizing g with
  | zero =>
    have hleft : ∫ ω, g (stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ 0) ω)
          ∂(controlledChainLaw P u hu x.1) = g x.1 := by
      have h0 : (fun ω : ℕ → E ↦
            g (stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ 0) ω)) =
          fun ω ↦ g (ω 0) := by
        ext ω
        exact congrArg g
          (stoppedValue_eval_of_eq ((iterReturnTime_zero R R₁ ω).trans Nat.cast_zero.symm))
      rw [h0, ← integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable,
        controlledChainLaw_def, markovChainLaw_map_eval_zero,
        integral_dirac' _ _ hg.stronglyMeasurable]
    have hright : ∫ z : R, g z.1 ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ 0 : Kernel R R) x) =
        g x.1 := by
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      exact integral_dirac' (fun z : R ↦ g z.1) x
        (hg.comp measurable_subtype_coe).stronglyMeasurable
    rw [hleft, hright]
  | succ k ih =>
    have hTk := isStoppingTime_iterReturnTime hR hR₁ k
    let X := stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ k)
    let θ := stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k)
    have hX_meas : Measurable X :=
      (Filtration.adapted_piLE.measurable_stoppedValue hTk).mono hTk.measurableSpace_le le_rfl
    have hθ_meas : Measurable θ :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hTk.measurable'
    have hTk_ae := ae_iterReturnTime_ne_top P hR hR₁ hsub hEC u hu x.2 k
    have hX_succ_ae :
        (fun ω : ℕ → E ↦
          g (stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ (k + 1)) ω))
          =ᵐ[controlledChainLaw P u hu x.1]
        fun ω : ℕ → E ↦ g ((θ ω) (returnTimeAfterExit R R₁ (θ ω)).toNat) := by
      have hAe_k1 := ae_iterReturnTime_ne_top P hR hR₁ hsub hEC u hu x.2 (k + 1)
      filter_upwards [hTk_ae, hAe_k1] with ω ⟨hk, _⟩ ⟨hk1, _⟩
      rw [iterReturnTime_succ, addShiftStoppingTime_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk] at hk1
      have hτ : returnTimeAfterExit R R₁ ((shift E)^[(iterReturnTime R R₁ k ω).toNat] ω) ≠ ⊤ :=
        fun htop ↦ by simp [htop] at hk1
      lift iterReturnTime R R₁ k ω to ℕ using hk with a ha
      lift returnTimeAfterExit R R₁ ((shift E)^[(a : ℕ∞).toNat] ω) to ℕ using hτ with b hb
      have hsucc : iterReturnTime R R₁ (k + 1) ω = ((a + b : ℕ) : ℕ∞) := by
        rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_right_iff.mpr (by simp [← ha]),
          ← ha, ← hb, Nat.cast_add]
      have hθ_eq : θ ω = (shift E)^[a] ω := by dsimp [θ, stoppedValue]; rw [← ha]; simp
      have hτ_eq : (returnTimeAfterExit R R₁ (θ ω)).toNat = b := by
        rw [hθ_eq, ← (show (a : ℕ∞).toNat = a by simp), ← hb, ENat.toNat_natCast]
      rw [stoppedValue_eval_of_eq hsucc, hτ_eq, hθ_eq, shift_iterate_apply, Nat.add_comm]
    let Φ : (ℕ → E) → ℝ := fun ω' ↦ g (ω' (returnTimeAfterExit R R₁ ω').toNat)
    have hΦ_meas : Measurable Φ := hg.comp (measurable_eval_returnTimeAfterExit hR hR₁)
    have hTk_ae' : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x.1) (controlledKernel P u hu),
        iterReturnTime R R₁ k ω ≠ ⊤ := by
      rw [← controlledChainLaw_def]
      exact hTk_ae.mono fun _ h ↦ h.1
    have hlaw : ((controlledChainLaw P u hu x.1).map θ) =
        markovChainLaw ((controlledChainLaw P u hu x.1).map X) (controlledKernel P u hu) := by
      have h1 := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top
        (Measure.dirac x.1) (controlledKernel P u hu) hTk hTk_ae' (A := Set.univ) MeasurableSet.univ
      simpa [controlledChainLaw_def, θ, X] using h1
    have hbind_law : markovChainLaw ((controlledChainLaw P u hu x.1).map X)
        (controlledKernel P u hu) =
        ((controlledChainLaw P u hu x.1).map X).bind
          (controlledKernel P u hu).markovChainKernel := by
      rw [Measure.markovChainLaw_eq_comp]
    have hΦ_int_bind : Integrable Φ
        (((controlledChainLaw P u hu x.1).map X).bind
          (controlledKernel P u hu).markovChainKernel) := by
      have _ : IsFiniteMeasure (((controlledChainLaw P u hu x.1).map X).bind
          (controlledKernel P u hu).markovChainKernel) := by
        rw [← hbind_law, ← hlaw]
        infer_instance
      exact Integrable.of_bound hΦ_meas.aestronglyMeasurable M
        (Eventually.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hM _)
    let F_E : E → ℝ := fun y ↦ ∫ ω', Φ ω' ∂(controlledChainLaw P u hu y)
    have hF_meas : Measurable F_E := measurable_integral_controlledChainLaw P u hu hΦ_meas
    have hF_bdd : ∀ y, |F_E y| ≤ M := fun y ↦ by
      have hM0 : 0 ≤ M := (abs_nonneg (g y)).trans (hM y)
      calc
        |∫ ω', Φ ω' ∂(controlledChainLaw P u hu y)|
          ≤ ∫ ω', |Φ ω'| ∂(controlledChainLaw P u hu y) := abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℕ → E, M ∂(controlledChainLaw P u hu y) :=
            integral_mono (Integrable.of_bound hΦ_meas.aestronglyMeasurable M
              (Eventually.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hM _)).abs
              (integrable_const M) fun ω' ↦ hM _
        _ = M := by simp
    have hF_eq_ret : ∀ z : R,
        F_E z.1 = ∫ z' : R, g z'.1 ∂(embeddedReturnKernel P R R₁ hR hR₁ u hu z) := by
      intro z
      rw [embeddedReturnKernel_apply, embeddedReturnMeasure_def]
      have hret_m : Measurable (fun ω' : ℕ → E ↦ ω' (returnTimeAfterExit R R₁ ω').toNat) :=
        measurable_eval_returnTimeAfterExit hR hR₁
      have hfin_ae := (ae_returnTimeAfterExit_ne_top_and_pos P hR hR₁ hsub hEC u hu z.2).1
      have hrest : (controlledChainLaw P u hu z.1).restrict
          {ω' : ℕ → E | returnTimeAfterExit R R₁ ω' ≠ ⊤} = controlledChainLaw P u hu z.1 :=
        Measure.restrict_eq_self_of_ae_mem (by
          rw [ae_iff]
          simpa using hfin_ae)
      have hmap_supp : ((controlledChainLaw P u hu z.1).map
          (fun ω' : ℕ → E ↦ ω' (returnTimeAfterExit R R₁ ω').toNat)) Rᶜ = 0 := by
        rw [Measure.map_apply hret_m hR.compl]
        refine measure_mono_null (fun ω' hω' ↦ ?_) hfin_ae
        by_contra hfin
        exact hω' (returnTimeAfterExit_mem_R hfin)
      have hcomap_map : (((controlledChainLaw P u hu z.1).map
            (fun ω' : ℕ → E ↦ ω' (returnTimeAfterExit R R₁ ω').toNat)).comap
            (Subtype.val : R → E)).map (Subtype.val : R → E) =
          (controlledChainLaw P u hu z.1).map
            (fun ω' : ℕ → E ↦ ω' (returnTimeAfterExit R R₁ ω').toNat) := by
        ext B hB
        rw [Measure.map_apply measurable_subtype_coe hB,
          Measure.comap_apply Subtype.val Subtype.val_injective
            (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hs) _
            (hB.preimage measurable_subtype_coe)]
        have hsub_eq : Subtype.val '' (Subtype.val ⁻¹' B : Set R) = B ∩ R := by
          ext y; simp [Set.mem_inter_iff, and_comm]
        have hdiff0 : ((controlledChainLaw P u hu z.1).map
            (fun ω' : ℕ → E ↦ ω' (returnTimeAfterExit R R₁ ω').toNat)) (B \ R) = 0 :=
          measure_mono_null (fun _ hy ↦ hy.2) hmap_supp
        rw [hsub_eq, ← measure_inter_add_sdiff B hR, hdiff0, add_zero]
      rw [hrest]
      calc
        F_E z.1
          = ∫ y, g y ∂((controlledChainLaw P u hu z.1).map
              (fun ω' : ℕ → E ↦ ω' (returnTimeAfterExit R R₁ ω').toNat)) :=
            (integral_map hret_m.aemeasurable hg.aestronglyMeasurable).symm
        _ = ∫ y, g y ∂((((controlledChainLaw P u hu z.1).map
              (fun ω' : ℕ → E ↦ ω' (returnTimeAfterExit R R₁ ω').toNat)).comap
              (Subtype.val : R → E)).map (Subtype.val : R → E)) := by rw [hcomap_map]
        _ = ∫ z' : R, g z'.1 ∂(((controlledChainLaw P u hu z.1).map
              (fun ω' : ℕ → E ↦ ω' (returnTimeAfterExit R R₁ ω').toNat)).comap
              (Subtype.val : R → E)) :=
            integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable
    calc
      ∫ ω, g (stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ (k + 1)) ω)
          ∂(controlledChainLaw P u hu x.1)
        = ∫ ω, Φ (θ ω) ∂(controlledChainLaw P u hu x.1) := integral_congr_ae hX_succ_ae
      _ = ∫ ω', Φ ω' ∂((controlledChainLaw P u hu x.1).map θ) :=
          (integral_map hθ_meas.aemeasurable hΦ_meas.aestronglyMeasurable).symm
      _ = ∫ ω', Φ ω' ∂(((controlledChainLaw P u hu x.1).map X).bind
            (controlledKernel P u hu).markovChainKernel) := by rw [hlaw, hbind_law]
      _ = ∫ y, F_E y ∂((controlledChainLaw P u hu x.1).map X) := by
          rw [Measure.integral_bind (Kernel.aemeasurable _) hΦ_int_bind]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp only [F_E, Kernel.markovChainKernel_apply, controlledChainLaw_def]
      _ = ∫ ω, F_E (X ω) ∂(controlledChainLaw P u hu x.1) :=
          integral_map hX_meas.aemeasurable hF_meas.aestronglyMeasurable
      _ = ∫ z : R, F_E z.1 ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x) :=
          ih hF_meas hF_bdd
      _ = ∫ z : R, (∫ z' : R, g z'.1 ∂(embeddedReturnKernel P R R₁ hR hR₁ u hu z))
            ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x) :=
          integral_congr_ae (Eventually.of_forall fun z ↦ hF_eq_ret z)
      _ = ∫ z' : R, g z'.1
            ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ (k + 1) : Kernel R R) x) := by
          have hpow : (embeddedReturnKernel P R R₁ hR hR₁ u hu ^ (k + 1) : Kernel R R) x =
              ((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x).bind
                (embeddedReturnKernel P R R₁ hR hR₁ u hu) := by
            rw [show k + 1 = 1 + k by omega, Kernel.pow_add, pow_one, Kernel.comp_apply]
          rw [hpow]
          exact (Measure.integral_bind (Kernel.aemeasurable _)
            (Integrable.of_bound (hg.comp measurable_subtype_coe).aestronglyMeasurable M
              (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hM z.1))).symm

end IterReturnTime

end Papers.arxiv_2412_00587
