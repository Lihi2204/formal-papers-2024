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

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.EmbeddedRenewal
public import Papers.arxiv_2412_00587.EmbeddedStability

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2412_00587.IteratedReturnTimes
import Papers.arxiv_2412_00587.RenewalCycleLLN
import Papers.arxiv_2412_00587.TotalVariation
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Process.MarkovChain
import TauCeti.Probability.Process.StoppedValue

/-!
# Average Reward per Unit Time and Stability via Embedded Renewal Chain

Completes Section 4 of Lukasz Stettner, *Stability of long run functionals with respect to
stationary Markov controls* (`arXiv:2412.00587`), extending the cycle-renewal ergodic law from
`x ∈ R` to arbitrary initial states `x ∈ E` under `(PR)` and proving total-variation stability of
Khasminskii's invariant measure `π^{u_n} → π^u` and average-reward continuity `J_x(u_n) → J_x(u)`.

## Main declarations

* `Papers.arxiv_2412_00587.tendsto_cesaro_integral_renewalInvariantMeasure`: Cesàro ergodic
  theorem for bounded measurable observables from any initial state `x : E` under `(EC)`, `(ER)`,
  and `(PR)`.
* `Papers.arxiv_2412_00587.unique_renewalInvariantMeasure`: uniqueness of Khasminskii's invariant
  probability measure `π^u` under `(EC)`, `(ER)`, and `(PR)`.
* `Papers.arxiv_2412_00587.averageRewardFunctional_eq_integral_renewalInvariantMeasure`:
  identification `J_x(u) = ∫ c(y, u(y)) π^u(dy)` for all `x : E`.
* `Papers.arxiv_2412_00587.tendsto_renewalInvariantMeasure_tvDist`,
  `tendsto_renewalInvariantMeasure_iSup_abs`: Theorem 4, part 1, total-variation convergence
  `π^{u_n} → π^u` under `(EC)`, `(ER)`, and `(m1)`.
* `tendsto_averageRewardFunctional_of_renewal`: Theorem 4, part 2, stability `J_x(u_n) → J_x(u)`
  under `(EC)`, `(ER)`, `(PR)`, and `(m1)`.
* `Papers.arxiv_2412_00587.renewalWitnessKernel`,
  `Papers.arxiv_2412_00587.renewalStability_nonvacuous_fin5`: non-degenerate five-state joint
  non-vacuity witness on `E = Fin 5`, `U = [0, 1]`, `R = {0, 1} ⊂ R₁ = {0, 1, 2}` verifying
  `(EC)`, `(ER)` (`Δ_R = 1 / 4 > 0`), `(PR)`, `(m1)`, and concrete instances of Theorem 4.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 4 (lines 376–487):
* Lines 402–410 (`(PR)`, `π^u`): `tendsto_cesaro_integral_renewalInvariantMeasure`,
  `unique_renewalInvariantMeasure`, `averageRewardFunctional_eq_integral_renewalInvariantMeasure`.
* Theorem 4 (lines 475–487): `tendsto_renewalInvariantMeasure_tvDist`,
  `tendsto_renewalInvariantMeasure_iSup_abs`, `tendsto_averageRewardFunctional_of_renewal`.

## Formalization Notes

In `main.tex` lines 475–480, Theorem 4 lists `(PR)` alongside `(EC)`, `(ER)`, and
`(m1)`, though total-variation stability `π^{u_n} → π^u` depends only on `(EC)`, `(ER)`, and
`(m1)` (with `(PR)` entering through the ergodic identification `J_x(u) = ∫ c(y, u(y)) π^u(dy)`
for arbitrary `x ∈ E` in `\label{r2}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Prefix-Law Measurability and Global Positive-Recurrence Ergodic Limit -/

section RenewalAverageReward

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

private lemma countablyGenerated_fin_fun [MeasurableSpace.CountablyGenerated E] (k : ℕ) :
    MeasurableSpace.CountablyGenerated (Fin k → E) := by
  induction k with
  | zero => infer_instance
  | succ k ih =>
    let e : (Fin (k + 1) → E) ≃ᵐ E × (Fin k → E) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) 0
    have hprod : MeasurableSpace.CountablyGenerated (E × (Fin k → E)) := inferInstance
    convert @MeasurableSpace.CountablyGenerated.comap _ _ _ hprod e
    refine le_antisymm ?_ e.measurable.comap_le
    intro s hs
    exact ⟨e '' s, e.measurableSet_image.mpr hs, e.preimage_image s⟩

private lemma measurable_tvDist_prefixLaw [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R : Set E} (v₁ : E → U) (hv₁ : Measurable v₁) (v₂ : E → U) (hv₂ : Measurable v₂) (N : ℕ) :
    Measurable (fun x : R ↦
      tvDist ((controlledChainLaw P v₁ hv₁ x.1).map (prefixProj N))
        ((controlledChainLaw P v₂ hv₂ x.1).map (prefixProj N))) := by
  have _ : MeasurableSpace.CountablyGenerated (Fin (N + 1) → E) :=
    countablyGenerated_fin_fun (E := E) (N + 1)
  let mkPref : ∀ (v : E → U), Measurable v → Kernel (Fin (N + 1) → E) (Fin (N + 1) → E) :=
    fun v hv ↦
      (((controlledKernel P v hv).markovChainKernel).map (prefixProj N)).comap
        (fun w : Fin (N + 1) → E ↦ w 0) (measurable_pi_apply 0)
  have hmk1 : IsMarkovKernel (mkPref v₁ hv₁) := by
    have _ : IsMarkovKernel
        (((controlledKernel P v₁ hv₁).markovChainKernel).map (prefixProj N)) :=
      ⟨fun y ↦ ⟨by
        rw [Kernel.map_apply _ (measurable_prefixProj N),
          Measure.map_apply (measurable_prefixProj N) MeasurableSet.univ]
        simp⟩⟩
    infer_instance
  have hmk2 : IsMarkovKernel (mkPref v₂ hv₂) := by
    have _ : IsMarkovKernel
        (((controlledKernel P v₂ hv₂).markovChainKernel).map (prefixProj N)) :=
      ⟨fun y ↦ ⟨by
        rw [Kernel.map_apply _ (measurable_prefixProj N),
          Measure.map_apply (measurable_prefixProj N) MeasurableSet.univ]
        simp⟩⟩
    infer_instance
  have hm_tv : Measurable (fun w : Fin (N + 1) → E ↦
      tvDist (mkPref v₁ hv₁ w) (mkPref v₂ hv₂ w)) :=
    measurable_tvDist_kernel (mkPref v₁ hv₁) (mkPref v₂ hv₂)
  have hm_const : Measurable (fun x : R ↦ fun _ : Fin (N + 1) ↦ x.1) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_subtype_coe
  have heq : (fun x : R ↦
        tvDist ((controlledChainLaw P v₁ hv₁ x.1).map (prefixProj N))
          ((controlledChainLaw P v₂ hv₂ x.1).map (prefixProj N))) =
      fun x : R ↦ tvDist (mkPref v₁ hv₁ (fun _ ↦ x.1)) (mkPref v₂ hv₂ (fun _ ↦ x.1)) := by
    ext x
    simp [mkPref, Kernel.comap_apply, Kernel.map_apply _ (measurable_prefixProj N),
      Kernel.markovChainKernel_apply, controlledChainLaw_def]
  rw [heq]
  exact hm_tv.comp hm_const

omit [MeasurableSpace E] in
private lemma stopped_firstEntranceTime_mem {B : Set E} {ω : ℕ → E}
    (hfin : firstEntranceTime B ω ≠ ⊤) :
    ω (firstEntranceTime B ω).toNat ∈ B := by
  have hfin' : hittingAfter (fun (n : ℕ) (ω' : ℕ → E) ↦ ω' n) B 0 ω ≠ ⊤ := by
    rwa [← firstEntranceTime_def]
  have hmem := hittingAfter_mem_set_of_ne_top hfin'
  rcases WithTop.ne_top_iff_exists.mp hfin' with ⟨k, hk⟩
  have hk_d : firstEntranceTime B ω = (k : ℕ∞) := by
    rw [firstEntranceTime_def, ← hk]
    rfl
  rw [hk_d, ENat.toNat_natCast]
  rw [← hk] at hmem
  exact hmem

private lemma ae_firstEntranceTime_ne_top (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R : Set E} (hR : MeasurableSet R) {M₁ : ℝ} (hPR : PositiveRecurrenceBound P R M₁)
    (u : E → U) (hu : Measurable u) (x : E) :
    ∀ᵐ ω ∂(controlledChainLaw P u hu x),
      firstEntranceTime R ω ≠ ⊤ ∧
        stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (firstEntranceTime R) ω ∈ R := by
  let μ := controlledChainLaw P u hu x
  have hS : MeasurableSet {ω : ℕ → E | firstEntranceTime R ω = ⊤} :=
    (measurableSet_singleton ⊤).preimage (measurable_firstEntranceTime hR)
  have hnull : μ {ω : ℕ → E | firstEntranceTime R ω = ⊤} = 0 := by
    by_contra hne
    have hinf : ∫⁻ ω, (firstEntranceTime R ω : ℝ≥0∞) ∂μ = ∞ := by
      refine eq_top_iff.mpr ?_
      calc
        ∞ = ∞ * μ {ω : ℕ → E | firstEntranceTime R ω = ⊤} := (ENNReal.top_mul hne).symm
        _ = ∫⁻ _ in {ω : ℕ → E | firstEntranceTime R ω = ⊤}, ∞ ∂μ := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ ω in {ω : ℕ → E | firstEntranceTime R ω = ⊤},
              (firstEntranceTime R ω : ℝ≥0∞) ∂μ := by
            refine setLIntegral_mono' hS fun ω hω ↦ ?_
            rw [mem_ofPred_eq] at hω
            simp [hω]
        _ ≤ ∫⁻ ω, (firstEntranceTime R ω : ℝ≥0∞) ∂μ := setLIntegral_le_lintegral _ _
    have hle := (positiveRecurrenceBound_iff.mp hPR).2 u hu x
    rw [hinf] at hle
    exact not_le_of_gt ENNReal.coe_lt_top hle
  have hae : ∀ᵐ ω ∂μ, firstEntranceTime R ω ≠ ⊤ := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  refine hae.mono fun ω hfin ↦ ⟨hfin, ?_⟩
  have hfin' : hittingAfter (fun (n : ℕ) (ω' : ℕ → E) ↦ ω' n) R 0 ω ≠ ⊤ := by
    rwa [← firstEntranceTime_def]
  have hmem := hittingAfter_mem_set_of_ne_top hfin'
  simpa only [stoppedValue, firstEntranceTime_def] using hmem

omit [MeasurableSpace E] in
private lemma abs_sum_range_sub_shift_le {g : E → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, |g y| ≤ M) (n d : ℕ) (ω : ℕ → E) :
    |(∑ i ∈ Finset.range n, g (ω i)) - (∑ i ∈ Finset.range n, g (ω (d + i)))| ≤
      2 * M * (d : ℝ) := by
  by_cases hdn : d ≤ n
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hdn
    have h1 : ∑ i ∈ Finset.range n, g (ω i) =
        (∑ i ∈ Finset.range d, g (ω i)) + ∑ i ∈ Finset.range r, g (ω (d + i)) := by
      rw [hr, Finset.sum_range_add]
    have h2 : ∑ i ∈ Finset.range n, g (ω (d + i)) =
        (∑ i ∈ Finset.range r, g (ω (d + i))) + ∑ i ∈ Finset.range d, g (ω (d + (r + i))) := by
      rw [hr, add_comm d r, Finset.sum_range_add]
    rw [h1, h2]
    have hrew : ((∑ i ∈ Finset.range d, g (ω i)) + ∑ i ∈ Finset.range r, g (ω (d + i))) -
        ((∑ i ∈ Finset.range r, g (ω (d + i))) + ∑ i ∈ Finset.range d, g (ω (d + (r + i)))) =
        (∑ i ∈ Finset.range d, g (ω i)) - ∑ i ∈ Finset.range d, g (ω (d + (r + i))) := by
      ring
    rw [hrew]
    have hb₁ : |∑ i ∈ Finset.range d, g (ω i)| ≤ (d : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hM _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
    have hb₂ : |∑ i ∈ Finset.range d, g (ω (d + (r + i)))| ≤ (d : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hM _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
    exact (abs_sub _ _).trans (by linarith)
  · have hnd : n ≤ d := Nat.le_of_not_ge hdn
    have hb₁ : |∑ i ∈ Finset.range n, g (ω i)| ≤ (n : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hM _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
    have hb₂ : |∑ i ∈ Finset.range n, g (ω (d + i))| ≤ (n : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hM _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
    have hnr : (n : ℝ) * M ≤ (d : ℝ) * M :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnd) hM0
    exact (abs_sub _ _).trans (by linarith)

/-- Under `(EC)`, `(ER)`, and `(PR)`, for any bounded measurable function `g : E → ℝ` and any
initial state `x : E`, the Cesàro averages `(1 / n) E_x^u[∑_{i=0}^{n-1} g(X_i^u)]` converge to
`∫ g dπ^u`. -/
theorem tendsto_cesaro_integral_renewalInvariantMeasure
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R M₁ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (hPR : PositiveRecurrenceBound P R M₁)
    (u : E → U) (hu : Measurable u) (x : E)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    let π := renewalInvariantMeasure P R R₁ u hu
      (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ ω, ∑ i ∈ Finset.range n, g (ω i)
        ∂(controlledChainLaw P u hu x))
      atTop (𝓝 (∫ y, g y ∂π)) := by
  intro π
  let _ : IsProbabilityMeasure π :=
    isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  have hM0 : 0 ≤ M := (abs_nonneg (g x)).trans (hM x)
  have hM1 : 0 < M₁ := (positiveRecurrenceBound_iff.mp hPR).1
  let μ_x := controlledChainLaw P u hu x
  let D := firstEntranceTime R
  let hD := isStoppingTime_firstEntranceTime hR
  let X := stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) D
  let θ := stoppedValue (fun n ↦ (shift E)^[n]) D
  have hX_m : Measurable X :=
    (Filtration.adapted_piLE.measurable_stoppedValue hD).mono hD.measurableSpace_le le_rfl
  have hshift_m : ∀ k : ℕ, Measurable ((shift E)^[k]) := fun k ↦
    measurable_pi_iff.mpr fun i ↦ by
      simpa only [shift_iterate_apply] using measurable_pi_apply (i + k)
  have hθ_m : Measurable θ := measurable_stoppedValue_of_countable hshift_m hD.measurable'
  have hD_ae := ae_firstEntranceTime_ne_top P hR hPR u hu x
  have hD_fin : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (controlledKernel P u hu), D ω ≠ ⊤ := by
    rw [← controlledChainLaw_def]
    exact hD_ae.mono fun _ h ↦ h.1
  have hlaw : μ_x.map θ = markovChainLaw (μ_x.map X) (controlledKernel P u hu) := by
    have h1 := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top
      (Measure.dirac x) (controlledKernel P u hu) hD hD_fin (A := Set.univ) MeasurableSet.univ
    simpa [μ_x, controlledChainLaw_def, θ, X] using h1
  let S : ℕ → (ℕ → E) → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, g (ω i)
  have hS_m : ∀ n, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)
  have hS_bd : ∀ n ω, |S n ω| ≤ (n : ℝ) * M := fun n ω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hM _).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
  have hD_toNat_m : Measurable (fun ω : ℕ → E ↦ ((D ω).toNat : ℝ)) :=
    (measurable_of_countable Nat.cast).comp
      ((measurable_of_countable ENat.toNat).comp (measurable_firstEntranceTime hR))
  have hD_toNat_int : Integrable (fun ω : ℕ → E ↦ ((D ω).toNat : ℝ)) μ_x ∧
      ∫ ω, ((D ω).toNat : ℝ) ∂μ_x ≤ M₁ := by
    have hlin : ∫⁻ ω, ((D ω).toNat : ℝ≥0∞) ∂μ_x ≤ ENNReal.ofReal M₁ := by
      refine (lintegral_mono fun ω ↦ ?_).trans ((positiveRecurrenceBound_iff.mp hPR).2 u hu x)
      dsimp only [D]
      cases firstEntranceTime R ω <;> simp
    refine ⟨⟨hD_toNat_m.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_norm]
      refine (lintegral_mono fun ω ↦ ?_).trans_lt (hlin.trans_lt ENNReal.ofReal_lt_top)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · have hreal : (∫⁻ ω, ((D ω).toNat : ℝ≥0∞) ∂μ_x).toReal = ∫ ω, ((D ω).toNat : ℝ) ∂μ_x := by
        have heq : (fun ω : ℕ → E ↦ ((D ω).toNat : ℝ≥0∞)) =
            fun ω ↦ ENNReal.ofReal ((D ω).toNat : ℝ) := funext fun ω ↦ by
          rw [ENNReal.ofReal_natCast]
        rw [heq, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hD_toNat_m.aestronglyMeasurable]
      rw [← hreal, ← ENNReal.toReal_ofReal hM1.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  have hstrong : ∀ n : ℕ,
      ∫ ω, S n (θ ω) ∂μ_x = ∫ ω, (∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))) ∂μ_x := by
    intro n
    have hS_int_bind : Integrable (S n)
        ((μ_x.map X).bind (controlledKernel P u hu).markovChainKernel) := by
      have _ : IsFiniteMeasure ((μ_x.map X).bind (controlledKernel P u hu).markovChainKernel) := by
        rw [← Measure.markovChainLaw_eq_comp, ← hlaw]
        infer_instance
      exact Integrable.of_bound (hS_m n).aestronglyMeasurable ((n : ℝ) * M)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hS_bd n ω)
    have hF_m : Measurable (fun y : E ↦ ∫ ω', S n ω' ∂(controlledChainLaw P u hu y)) :=
      measurable_integral_controlledChainLaw P u hu (hS_m n)
    calc
      ∫ ω, S n (θ ω) ∂μ_x
        = ∫ ω', S n ω' ∂(μ_x.map θ) :=
          (integral_map hθ_m.aemeasurable (hS_m n).aestronglyMeasurable).symm
      _ = ∫ ω', S n ω' ∂((μ_x.map X).bind (controlledKernel P u hu).markovChainKernel) := by
          rw [hlaw, Measure.markovChainLaw_eq_comp]
      _ = ∫ y, (∫ ω', S n ω' ∂(controlledChainLaw P u hu y)) ∂(μ_x.map X) := by
          rw [Measure.integral_bind (Kernel.aemeasurable _) hS_int_bind]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp [Kernel.markovChainKernel_apply, controlledChainLaw_def]
      _ = ∫ ω, (∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))) ∂μ_x :=
          integral_map hX_m.aemeasurable hF_m.aestronglyMeasurable
  have hdiff_tendsto : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∫ ω, S n ω ∂μ_x -
      (1 / (n : ℝ)) * ∫ ω, (∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))) ∂μ_x)
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n : ℕ ↦ (2 * M * M₁) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm (fun n ↦ ?_) hmaj
    rw [Real.norm_eq_abs, ← hstrong n, ← mul_sub]
    have hS_int : Integrable (S n) μ_x :=
      Integrable.of_bound (hS_m n).aestronglyMeasurable ((n : ℝ) * M)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hS_bd n ω)
    have hSθ_int : Integrable (fun ω ↦ S n (θ ω)) μ_x :=
      Integrable.of_bound ((hS_m n).comp hθ_m).aestronglyMeasurable ((n : ℝ) * M)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hS_bd n (θ ω))
    have hpw : ∀ᵐ ω ∂μ_x, |S n ω - S n (θ ω)| ≤ 2 * M * ((D ω).toNat : ℝ) := by
      refine hD_ae.mono fun ω ⟨hfin, _⟩ ↦ ?_
      have hθ_eq : θ ω = (shift E)^[(D ω).toNat] ω := by
        cases hDw : D ω with
        | top => exact absurd hDw hfin
        | coe d => simp [θ, stoppedValue, hDw]
      have hSθ_eq : S n (θ ω) = ∑ i ∈ Finset.range n, g (ω ((D ω).toNat + i)) := by
        rw [hθ_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [shift_iterate_apply, Nat.add_comm]
      rw [hSθ_eq]
      exact abs_sum_range_sub_shift_le hM0 hM n (D ω).toNat ω
    have hint_diff : |∫ ω, S n ω ∂μ_x - ∫ ω, S n (θ ω) ∂μ_x| ≤ 2 * M * M₁ := by
      calc
        |∫ ω, S n ω ∂μ_x - ∫ ω, S n (θ ω) ∂μ_x|
          = |∫ ω, (S n ω - S n (θ ω)) ∂μ_x| := by rw [integral_sub hS_int hSθ_int]
        _ ≤ ∫ ω, |S n ω - S n (θ ω)| ∂μ_x := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (2 * M * ((D ω).toNat : ℝ)) ∂μ_x :=
            integral_mono_ae (hS_int.sub hSθ_int).abs (hD_toNat_int.1.const_mul (2 * M)) hpw
        _ = (2 * M) * ∫ ω, ((D ω).toNat : ℝ) ∂μ_x := integral_const_mul _ _
        _ ≤ (2 * M) * M₁ := mul_le_mul_of_nonneg_left hD_toNat_int.2 (by positivity)
        _ = 2 * M * M₁ := by ring
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))]
    calc
      1 / (n : ℝ) * |∫ ω, S n ω ∂μ_x - ∫ ω, S n (θ ω) ∂μ_x|
        ≤ 1 / (n : ℝ) * (2 * M * M₁) :=
          mul_le_mul_of_nonneg_left hint_diff (one_div_nonneg.mpr (Nat.cast_nonneg n))
      _ = 2 * M * M₁ / (n : ℝ) := by ring
  have hshift_tendsto : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * ∫ ω, (∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))) ∂μ_x)
      atTop (𝓝 (∫ y, g y ∂π)) := by
    have heq : (fun n : ℕ ↦
          (1 / (n : ℝ)) * ∫ ω, (∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))) ∂μ_x) =
        fun n : ℕ ↦ ∫ ω, ((1 / (n : ℝ)) *
          ∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))) ∂μ_x :=
      funext fun n ↦ (integral_const_mul _ _).symm
    rw [heq]
    have hconst : ∫ y, g y ∂π = ∫ _ : ℕ → E, (∫ y, g y ∂π) ∂μ_x := by simp
    rw [hconst]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((measurable_integral_controlledChainLaw P u hu (hS_m n)).comp
        hX_m).const_mul (1 / (n : ℝ)) |>.aestronglyMeasurable)
      (integrable_const M)
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))]
      have hbd1 : |∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))| ≤ (n : ℝ) * M := by
        have hInt' : Integrable (S n) (controlledChainLaw P u hu (X ω)) :=
          Integrable.of_bound (hS_m n).aestronglyMeasurable ((n : ℝ) * M)
            (Eventually.of_forall fun ω' ↦ by rw [Real.norm_eq_abs]; exact hS_bd n ω')
        calc
          |∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))|
            ≤ ∫ ω', |S n ω'| ∂(controlledChainLaw P u hu (X ω)) := abs_integral_le_integral_abs
          _ ≤ ∫ _ : ℕ → E, (n : ℝ) * M ∂(controlledChainLaw P u hu (X ω)) :=
              integral_mono hInt'.abs (integrable_const _) (hS_bd n)
          _ = (n : ℝ) * M := by simp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hM0
      · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        calc
          1 / (n : ℝ) * |∫ ω', S n ω' ∂(controlledChainLaw P u hu (X ω))|
            ≤ 1 / (n : ℝ) * ((n : ℝ) * M) :=
              mul_le_mul_of_nonneg_left hbd1 (one_div_nonneg.mpr hn0.le)
          _ = M := by field_simp [hn0.ne']
    · refine hD_ae.mono fun ω ⟨_, hmem⟩ ↦ ?_
      exact tendsto_cesaro_integral_renewalInvariantMeasure_of_mem_R P R R₁ hR hR₁ hsub hEC hER u hu
        hmem hg hM
  simpa using hdiff_tendsto.add hshift_tendsto

/-- Under `(EC)`, `(ER)`, and `(PR)`, Khasminskii's cycle-occupation measure `π^u` is the unique
invariant probability measure of `controlledKernel P u hu`. -/
theorem unique_renewalInvariantMeasure
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R M₁ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (hPR : PositiveRecurrenceBound P R M₁)
    (u : E → U) (hu : Measurable u)
    {π' : Measure E} [IsProbabilityMeasure π'] (hπ' : (controlledKernel P u hu).Invariant π') :
    π' = renewalInvariantMeasure P R R₁ u hu
      (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER) := by
  let π := renewalInvariantMeasure P R R₁ u hu
    (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)
  have _ : IsProbabilityMeasure π :=
    isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  ext B hB
  let g : E → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hg_m : Measurable g := (measurable_const (a := (1 : ℝ))).indicator hB
  have hg_bd : ∀ y, |g y| ≤ (1 : ℝ) := fun y ↦ by by_cases hy : y ∈ B <;> simp [g, hy]
  have hπ'_eval : π'.real B = ∫ y, g y ∂π' := by
    simp [g, integral_indicator hB, smul_eq_mul, mul_one]
  have hπ_eval : π.real B = ∫ y, g y ∂π := by
    simp [g, integral_indicator hB, smul_eq_mul, mul_one]
  have hstep : ∀ i : ℕ, π'.real B =
      ∫ x : E, (∫ ω, g (ω i) ∂(controlledChainLaw P u hu x)) ∂π' := by
    intro i
    have hg_pi : Integrable g π' :=
      Integrable.of_bound hg_m.aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact hg_bd y)
    have hpow : (controlledKernel P u hu ^ i : Kernel E E) ∘ₘ π' = π' := hπ'.pow_comp i
    have hint_bind : Integrable g ((controlledKernel P u hu ^ i : Kernel E E) ∘ₘ π') := by
      rwa [hpow]
    calc
      π'.real B = ∫ y, g y ∂π' := hπ'_eval
      _ = ∫ y, g y ∂((controlledKernel P u hu ^ i : Kernel E E) ∘ₘ π') := by rw [hpow]
      _ = ∫ x : E, (∫ y, g y ∂((controlledKernel P u hu ^ i : Kernel E E) x)) ∂π' :=
          Measure.integral_bind (Kernel.aemeasurable _) hint_bind
      _ = ∫ x : E, (∫ ω, g (ω i) ∂(controlledChainLaw P u hu x)) ∂π' := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          have hmap : (controlledChainLaw P u hu x).map (fun ω : ℕ → E ↦ ω i) =
              (controlledKernel P u hu ^ i : Kernel E E) x := by
            rw [controlledChainLaw_def,
              Measure.markovChainLaw_map_eval (ν := Measure.dirac x)
                (κ := controlledKernel P u hu) i,
              Measure.dirac_bind (controlledKernel P u hu ^ i : Kernel E E).measurable x]
          rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hg_m.aestronglyMeasurable]
  have hcesaro_eq : ∀ n : ℕ, 1 ≤ n → π'.real B =
      ∫ x : E, ((1 / (n : ℝ)) * ∫ ω, ∑ i ∈ Finset.range n, g (ω i)
        ∂(controlledChainLaw P u hu x)) ∂π' := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hf_int : ∀ i : ℕ, Integrable
        (fun x : E ↦ ∫ ω, g (ω i) ∂(controlledChainLaw P u hu x)) π' := fun i ↦
      Integrable.of_bound
        (measurable_integral_controlledChainLaw P u hu
          (hg_m.comp (measurable_pi_apply i))).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          have hmap : (controlledChainLaw P u hu x).map (fun ω : ℕ → E ↦ ω i) =
              (controlledKernel P u hu ^ i : Kernel E E) x := by
            rw [controlledChainLaw_def,
              Measure.markovChainLaw_map_eval (ν := Measure.dirac x)
                (κ := controlledKernel P u hu) i,
              Measure.dirac_bind (controlledKernel P u hu ^ i : Kernel E E).measurable x]
          have hg_law : Integrable (fun ω : ℕ → E ↦ g (ω i)) (controlledChainLaw P u hu x) :=
            Integrable.of_bound (hg_m.comp (measurable_pi_apply i)).aestronglyMeasurable 1
              (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bd (ω i))
          calc
            |∫ ω, g (ω i) ∂(controlledChainLaw P u hu x)|
              ≤ ∫ ω, |g (ω i)| ∂(controlledChainLaw P u hu x) := abs_integral_le_integral_abs
            _ ≤ ∫ _ : ℕ → E, (1 : ℝ) ∂(controlledChainLaw P u hu x) :=
                integral_mono hg_law.abs (integrable_const 1) fun ω ↦ hg_bd (ω i)
            _ = 1 := by simp)
    have hinner_eq : ∀ x : E,
        (∫ ω, ∑ i ∈ Finset.range n, g (ω i) ∂(controlledChainLaw P u hu x)) =
          ∑ i ∈ Finset.range n, ∫ ω, g (ω i) ∂(controlledChainLaw P u hu x) := fun x ↦
      integral_finsetSum _ fun i _ ↦
        Integrable.of_bound (hg_m.comp (measurable_pi_apply i)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bd (ω i))
    simp_rw [hinner_eq]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hf_int i]
    simp_rw [← hstep]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn0.ne']
  have htend_rhs : Tendsto (fun n : ℕ ↦
      ∫ x : E, ((1 / (n : ℝ)) * ∫ ω, ∑ i ∈ Finset.range n, g (ω i)
        ∂(controlledChainLaw P u hu x)) ∂π') atTop (𝓝 (π.real B)) := by
    rw [hπ_eval, show ∫ y, g y ∂π = ∫ _ : E, (∫ y, g y ∂π) ∂π' by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_integral_controlledChainLaw P u hu
        (Finset.measurable_sum _ fun i _ ↦ hg_m.comp (measurable_pi_apply i))).const_mul
        (1 / (n : ℝ)) |>.aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))]
        have hS_int : Integrable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range n, g (ω i))
            (controlledChainLaw P u hu x) :=
          Integrable.of_bound
            (Finset.measurable_sum _ fun i _ ↦
              hg_m.comp (measurable_pi_apply i)).aestronglyMeasurable
            (n : ℝ) (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs]
              exact (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun i _ ↦ hg_bd _).trans_eq (by simp [Finset.sum_const])))
        have hbd : |∫ ω, ∑ i ∈ Finset.range n, g (ω i) ∂(controlledChainLaw P u hu x)| ≤
            (n : ℝ) := by
          calc
            |∫ ω, ∑ i ∈ Finset.range n, g (ω i) ∂(controlledChainLaw P u hu x)|
              ≤ ∫ ω, |∑ i ∈ Finset.range n, g (ω i)| ∂(controlledChainLaw P u hu x) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ : ℕ → E, (n : ℝ) ∂(controlledChainLaw P u hu x) :=
                integral_mono hS_int.abs (integrable_const _) fun ω ↦
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    ((Finset.sum_le_sum fun i _ ↦ hg_bd _).trans_eq (by simp [Finset.sum_const]))
            _ = (n : ℝ) := by simp
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · norm_num
        · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          calc
            1 / (n : ℝ) * |∫ ω, ∑ i ∈ Finset.range n, g (ω i) ∂(controlledChainLaw P u hu x)|
              ≤ 1 / (n : ℝ) * (n : ℝ) :=
                mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hn0.le)
            _ = 1 := one_div_mul_cancel hn0.ne')
      (Eventually.of_forall fun x ↦
        tendsto_cesaro_integral_renewalInvariantMeasure P R R₁ hR hR₁ hsub hEC hER hPR u hu x
          hg_m hg_bd)
  have htend_lhs : Tendsto (fun n : ℕ ↦
      ∫ x : E, ((1 / (n : ℝ)) * ∫ ω, ∑ i ∈ Finset.range n, g (ω i)
        ∂(controlledChainLaw P u hu x)) ∂π') atTop (𝓝 (π'.real B)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact hcesaro_eq n hn
  have hreal_eq : π'.real B = π.real B := tendsto_nhds_unique htend_lhs htend_rhs
  have henn := congrArg ENNReal.ofReal hreal_eq
  rwa [Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at henn

/-- Under `(EC)`, `(ER)`, and `(PR)`, the long-run average reward `J_x(u)` is independent of `x`
and equals `∫ c(y, u(y)) π^u(dy)` for Khasminskii's invariant measure `π^u`. -/
theorem averageRewardFunctional_eq_integral_renewalInvariantMeasure
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    (c : E → U → ℝ) (hc_meas : Measurable (Function.uncurry c))
    (M_c : ℝ) (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    {M₂ Δ_R M₁ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (hPR : PositiveRecurrenceBound P R M₁)
    (u : E → U) (hu : Measurable u) (x : E) :
    averageRewardFunctional P c u hu x =
      ∫ y, c y (u y) ∂(renewalInvariantMeasure P R R₁ u hu
        (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)) := by
  rw [averageRewardFunctional_def]
  exact (tendsto_cesaro_integral_renewalInvariantMeasure P R R₁ hR hR₁ hsub hEC hER hPR u hu x
    (hc_meas.comp (measurable_id.prodMk hu)) (fun y ↦ hc_bdd y (u y))).liminf_eq

/-! ### Theorem 4: Total-Variation Stability of `π^u` and Average-Reward Continuity -/

private lemma abs_div_sub_div_le {a b c d : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : 1 ≤ b)
    (hd : 1 ≤ d) :
    |a / b - c / d| ≤ |a - c| + |b - d| := by
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hrew : a / b - c / d = (a - c) / d + (a / b) * ((d - b) / d) := by
    field_simp [hb0.ne', hd0.ne']
    ring
  have hab1 : |a / b| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha0 hb0.le)]
    exact (div_le_one hb0).mpr hab
  have h1 : |(a - c) / d| ≤ |a - c| := by
    rw [abs_div, abs_of_pos hd0]
    exact div_le_self (abs_nonneg _) hd
  have h2 : |(a / b) * ((d - b) / d)| ≤ |b - d| := by
    rw [abs_mul, abs_div _ d, abs_of_pos hd0, abs_sub_comm d b]
    exact (mul_le_mul hab1 (div_le_self (abs_nonneg _) hd)
      (div_nonneg (abs_nonneg _) hd0.le) zero_le_one).trans_eq (one_mul _)
  rw [hrew]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Theorem 4, part 1 (`\label{r1}`, `main.tex` lines 475–480)**: under `(EC)`, `(ER)`,
and `(m1)`, Khasminskii's invariant probability measures converge in total variation:
`tvDist π^{u_n} π^u → 0`. -/
theorem tendsto_renewalInvariantMeasure_tvDist [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto
      (fun n ↦ tvDist
        (renewalInvariantMeasure P R R₁ (u_n n) (hu_n n)
          (embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER))
        (renewalInvariantMeasure P R R₁ u hu
          (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)) / 2)
      atTop (𝓝 0) := by
  let μ_n : ℕ → Measure R := fun n ↦
    embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER
  let μ : Measure R := embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  let π_n : ℕ → Measure E := fun n ↦ renewalInvariantMeasure P R R₁ (u_n n) (hu_n n) (μ_n n)
  let π : Measure E := renewalInvariantMeasure P R R₁ u hu μ
  have _ : ∀ n, IsProbabilityMeasure (μ_n n) := fun n ↦
    isProbabilityMeasure_embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  have _ : ∀ n, IsProbabilityMeasure (π_n n) := fun n ↦
    isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER
  have _ : IsProbabilityMeasure π :=
    isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  have hM2_pos : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  let S_n : ℕ → (B : {B : Set E // MeasurableSet B}) → R → ℝ := fun n B x ↦
    ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
      B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P (u_n n) (hu_n n) x.1)
  let S_u : (B : {B : Set E // MeasurableSet B}) → R → ℝ := fun B x ↦
    ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
      B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P u hu x.1)
  let L_n : ℕ → R → ℝ := fun n x ↦
    ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P (u_n n) (hu_n n) x.1)
  let L_u : R → ℝ := fun x ↦
    ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x.1)
  have hS_meas : ∀ (v : E → U) (hv : Measurable v) (B : {B : Set E // MeasurableSet B}),
      Measurable (fun x : R ↦ ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
        B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P v hv x.1)) :=
    fun v hv B ↦ (measurable_integral_controlledChainLaw P v hv
      (measurable_cycleSum_real' hR hR₁
        ((measurable_const (a := (1 : ℝ))).indicator B.2))).comp measurable_subtype_coe
  have hS_bounds : ∀ (v : E → U) (hv : Measurable v) (B : {B : Set E // MeasurableSet B}) (x : R),
      0 ≤ (∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
          B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P v hv x.1)) ∧
      (∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
          B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P v hv x.1)) ≤
        ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P v hv x.1) := by
    intro v hv B x
    have h1 : Integrable (fun ω ↦ ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
        B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i)) (controlledChainLaw P v hv x.1) :=
      integrable_cycleSum_of_EC' P hR hR₁ hEC v hv x.2
        ((measurable_const (a := (1 : ℝ))).indicator B.2) (M := 1)
        (fun y ↦ by by_cases hy : y ∈ B.1 <;> simp [hy])
    have h2 : Integrable (fun ω ↦ ((returnTimeAfterExit R R₁ ω).toNat : ℝ))
        (controlledChainLaw P v hv x.1) := by
      have h := integrable_cycleSum_of_EC' P hR hR₁ hEC v hv x.2 (g := fun _ : E ↦ (1 : ℝ))
        measurable_const (M := 1) (fun _ ↦ by norm_num)
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h
    refine ⟨integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_⟩
    · by_cases hy : ω i ∈ B.1 <;> simp [hy]
    · refine integral_mono h1 h2 fun ω ↦ ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
      by_cases hy : ω i ∈ B.1 <;> simp [hy]
  have hS_Icc : ∀ n B x, S_n n B x ∈ Set.Icc (0 : ℝ) M₂ := fun n B x ↦
    ⟨(hS_bounds (u_n n) (hu_n n) B x).1,
      (hS_bounds (u_n n) (hu_n n) B x).2.trans
        (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC (u_n n) (hu_n n) x.2).2⟩
  have hL_Icc_n : ∀ n x, L_n n x ∈ Set.Icc (0 : ℝ) M₂ := fun n x ↦
    ⟨zero_le_one.trans
        (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC (u_n n) (hu_n n) x.2).1,
      (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC (u_n n) (hu_n n) x.2).2⟩
  have hL_Icc_u : ∀ x, L_u x ∈ Set.Icc (0 : ℝ) M₂ := fun x ↦
    ⟨zero_le_one.trans (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC u hu x.2).1,
      (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC u hu x.2).2⟩
  have hL_meas : ∀ (v : E → U) (hv : Measurable v), Measurable (fun x : R ↦
      ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P v hv x.1)) := by
    intro v hv
    simpa only [Set.indicator_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      using hS_meas v hv ⟨Set.univ, MeasurableSet.univ⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (12 * M₂ / ε)
  let N := max N0 1
  have hN : 1 ≤ N := le_max_right N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have htail_lt : 4 * (M₂ / (N : ℝ)) < ε / 3 := by
    have hlt : 12 * M₂ / ε < (N : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left N0 1))
    have h1 : 12 * M₂ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    rw [← mul_div_assoc, div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hμ_tend := tendsto_embeddedInvariantMeasure_tvDist P R R₁ hR hR₁ hsub hEC hER
    u_n hu_n u hu hconv
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (hμ_tend.const_mul (2 * M₂)))
    (ε / 3) (by positivity)
  let D_pref : ℕ → R → ℝ := fun n x ↦
    tvDist ((controlledChainLaw P (u_n n) (hu_n n) x.1).map (prefixProj N))
      ((controlledChainLaw P u hu x.1).map (prefixProj N)) / 2
  have hD_pref_m : ∀ n, Measurable (D_pref n) := fun n ↦
    (measurable_tvDist_prefixLaw P (u_n n) (hu_n n) u hu N).div_const 2
  have hD_pref_bd : ∀ n x, ‖D_pref n x‖ ≤ 1 := fun n x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
    have _ : IsProbabilityMeasure
        ((controlledChainLaw P (u_n n) (hu_n n) x.1).map (prefixProj N)) :=
      ⟨by rw [Measure.map_apply (measurable_prefixProj N) MeasurableSet.univ]; simp⟩
    have _ : IsProbabilityMeasure ((controlledChainLaw P u hu x.1).map (prefixProj N)) :=
      ⟨by rw [Measure.map_apply (measurable_prefixProj N) MeasurableSet.univ]; simp⟩
    have h2 : tvDist ((controlledChainLaw P (u_n n) (hu_n n) x.1).map (prefixProj N))
        ((controlledChainLaw P u hu x.1).map (prefixProj N)) ≤ 2 :=
      tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
    linarith
  have hD_int_tend : Tendsto (fun n ↦ ∫ x : R, D_pref n x ∂μ) atTop (𝓝 0) := by
    have h0 : (∫ _ : R, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← h0]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hD_pref_m n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall (hD_pref_bd n))
      (Eventually.of_forall fun x ↦ tendsto_prefixLaw_tvDist P u_n hu_n u hu hconv N x.1)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp (hD_int_tend.const_mul (2 * (N : ℝ))))
    (ε / 3) (by positivity)
  refine ⟨max K₁ K₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
  have hK1_n : 2 * M₂ * (tvDist (μ_n n) μ / 2) < ε / 3 := by
    have h1 := hK₁ n (le_trans (le_max_left K₁ K₂) hn)
    rwa [Real.dist_eq, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg tvDist_nonneg zero_le_two))] at h1
  have hK2_n : 2 * (N : ℝ) * ∫ x : R, D_pref n x ∂μ < ε / 3 := by
    have h1 := hK₂ n (le_trans (le_max_right K₁ K₂) hn)
    have hnonneg : 0 ≤ 2 * (N : ℝ) * ∫ x : R, D_pref n x ∂μ :=
      mul_nonneg (by positivity) (integral_nonneg fun x ↦ div_nonneg tvDist_nonneg zero_le_two)
    rwa [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg hnonneg] at h1
  have hS_sub : ∀ B : {B : Set E // MeasurableSet B},
      |(∫ x : R, S_n n B x ∂(μ_n n)) - (∫ x : R, S_u B x ∂μ)| ≤
        M₂ * (tvDist (μ_n n) μ / 2) + 2 * (M₂ / (N : ℝ)) +
          (N : ℝ) * ∫ x : R, D_pref n x ∂μ := by
    intro B
    have htri : |(∫ x : R, S_n n B x ∂(μ_n n)) - (∫ x : R, S_u B x ∂μ)| ≤
        |(∫ x : R, S_n n B x ∂(μ_n n)) - (∫ x : R, S_n n B x ∂μ)| +
          |(∫ x : R, S_n n B x ∂μ) - (∫ x : R, S_u B x ∂μ)| := by
      have hrew : (∫ x : R, S_n n B x ∂(μ_n n)) - (∫ x : R, S_u B x ∂μ) =
          ((∫ x : R, S_n n B x ∂(μ_n n)) - (∫ x : R, S_n n B x ∂μ)) +
            ((∫ x : R, S_n n B x ∂μ) - (∫ x : R, S_u B x ∂μ)) := by ring
      rw [hrew]
      exact abs_add_le _ _
    have hterm1 : |(∫ x : R, S_n n B x ∂(μ_n n)) - (∫ x : R, S_n n B x ∂μ)| ≤
        M₂ * (tvDist (μ_n n) μ / 2) := by
      have h := abs_integral_sub_integral_le_of_mem_Icc (μ_n n) μ
        (hS_meas (u_n n) (hu_n n) B) hM2_pos.le (hS_Icc n B)
      simpa only [sub_zero] using h
    have hSn_int : Integrable (S_n n B) μ :=
      Integrable.of_bound (hS_meas (u_n n) (hu_n n) B).aestronglyMeasurable M₂
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hS_Icc n B x).1]; exact (hS_Icc n B x).2)
    have hSu_int : Integrable (S_u B) μ :=
      Integrable.of_bound (hS_meas u hu B).aestronglyMeasurable M₂
        (Eventually.of_forall fun x ↦ by
          have hb1 := (hS_bounds u hu B x).1
          have hb2 := (hS_bounds u hu B x).2.trans (hL_Icc_u x).2
          rw [Real.norm_eq_abs, abs_of_nonneg hb1]; exact hb2)
    have hD_int : Integrable (D_pref n) μ :=
      Integrable.of_bound (hD_pref_m n).aestronglyMeasurable 1
        (Eventually.of_forall (hD_pref_bd n))
    have hterm2 : |(∫ x : R, S_n n B x ∂μ) - (∫ x : R, S_u B x ∂μ)| ≤
        2 * (M₂ / (N : ℝ)) + (N : ℝ) * ∫ x : R, D_pref n x ∂μ := by
      rw [← integral_sub hSn_int hSu_int]
      calc
        |∫ x : R, (S_n n B x - S_u B x) ∂μ|
          ≤ ∫ x : R, |S_n n B x - S_u B x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ x : R, (2 * (M₂ / (N : ℝ)) + (N : ℝ) * D_pref n x) ∂μ :=
            integral_mono (hSn_int.sub hSu_int).abs
              ((integrable_const _).add (hD_int.const_mul (N : ℝ)))
              fun x ↦ abs_cycleSum_indicator_sub_le P hR hR₁ hEC (u_n n) (hu_n n) u hu x.2 B.2 hN
        _ = 2 * (M₂ / (N : ℝ)) + (N : ℝ) * ∫ x : R, D_pref n x ∂μ := by
            rw [integral_add (integrable_const _) (hD_int.const_mul (N : ℝ)), integral_const,
              probReal_univ, one_smul, integral_const_mul]
    linarith
  have hL_sub : |(∫ x : R, L_n n x ∂(μ_n n)) - (∫ x : R, L_u x ∂μ)| ≤
      M₂ * (tvDist (μ_n n) μ / 2) + 2 * (M₂ / (N : ℝ)) +
        (N : ℝ) * ∫ x : R, D_pref n x ∂μ := by
    have h1 := hS_sub ⟨Set.univ, MeasurableSet.univ⟩
    simpa only [S_n, S_u, L_n, L_u, Set.indicator_univ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] using h1
  have hnum_le_den : ∀ B : {B : Set E // MeasurableSet B},
      0 ≤ (∫ x : R, S_n n B x ∂(μ_n n)) ∧
      (∫ x : R, S_n n B x ∂(μ_n n)) ≤ ∫ x : R, L_n n x ∂(μ_n n) := by
    intro B
    have hSn_int : Integrable (S_n n B) (μ_n n) :=
      Integrable.of_bound (hS_meas (u_n n) (hu_n n) B).aestronglyMeasurable M₂
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hS_Icc n B x).1]; exact (hS_Icc n B x).2)
    have hLn_int : Integrable (L_n n) (μ_n n) :=
      Integrable.of_bound (hL_meas (u_n n) (hu_n n)).aestronglyMeasurable M₂
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hL_Icc_n n x).1]; exact (hL_Icc_n n x).2)
    exact ⟨integral_nonneg fun x ↦ (hS_Icc n B x).1,
      integral_mono hSn_int hLn_int fun x ↦ (hS_bounds (u_n n) (hu_n n) B x).2⟩
  have hden_n_ge : 1 ≤ ∫ x : R, L_n n x ∂(μ_n n) := by
    have hLn_int : Integrable (L_n n) (μ_n n) :=
      Integrable.of_bound (hL_meas (u_n n) (hu_n n)).aestronglyMeasurable M₂
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hL_Icc_n n x).1]; exact (hL_Icc_n n x).2)
    calc
      (1 : ℝ) = ∫ _ : R, (1 : ℝ) ∂(μ_n n) := by simp
      _ ≤ ∫ x : R, L_n n x ∂(μ_n n) := integral_mono (integrable_const 1) hLn_int fun x ↦
          (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC (u_n n) (hu_n n) x.2).1
  have hden_u_ge : 1 ≤ ∫ x : R, L_u x ∂μ := by
    have hLu_int : Integrable L_u μ :=
      Integrable.of_bound (hL_meas u hu).aestronglyMeasurable M₂
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hL_Icc_u x).1]; exact (hL_Icc_u x).2)
    calc
      (1 : ℝ) = ∫ _ : R, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ x : R, L_u x ∂μ := integral_mono (integrable_const 1) hLu_int fun x ↦
          (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC u hu x.2).1
  rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
  have hsup_le : (⨆ B : {B : Set E // MeasurableSet B}, |(π_n n).real B.1 - π.real B.1|) ≤
      2 * M₂ * (tvDist (μ_n n) μ / 2) + 4 * (M₂ / (N : ℝ)) +
        2 * (N : ℝ) * ∫ x : R, D_pref n x ∂μ := by
    refine ciSup_le fun B ↦ ?_
    rw [renewalInvariantMeasure_real_apply P hR hR₁ hsub hEC (u_n n) (hu_n n) (μ_n n) B.2,
      renewalInvariantMeasure_real_apply P hR hR₁ hsub hEC u hu μ B.2]
    have hdiv := abs_div_sub_div_le (c := ∫ x : R, S_u B x ∂μ)
      (hnum_le_den B).1 (hnum_le_den B).2 hden_n_ge hden_u_ge
    linarith [hS_sub B, hL_sub]
  linarith

/-- Supremum-over-events form (`\label{r1}`, `main.tex` line 478) of Theorem 4, part 1:
`sup_{B ∈ ℰ} |π^{u_n}(B) - π^u(B)| → 0`. -/
theorem tendsto_renewalInvariantMeasure_iSup_abs [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto
      (fun n ↦ ⨆ (B : Set E) (_ : MeasurableSet B),
        |(renewalInvariantMeasure P R R₁ (u_n n) (hu_n n)
            (embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER)).real B -
          (renewalInvariantMeasure P R R₁ u hu
            (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)).real B|)
      atTop (𝓝 0) := by
  let π_n : ℕ → Measure E := fun n ↦ renewalInvariantMeasure P R R₁ (u_n n) (hu_n n)
    (embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER)
  let π : Measure E := renewalInvariantMeasure P R R₁ u hu
    (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)
  have _ : ∀ n, IsProbabilityMeasure (π_n n) := fun n ↦
    isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER
  have _ : IsProbabilityMeasure π :=
    isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  have heq : (fun n ↦ ⨆ (B : Set E) (_ : MeasurableSet B), |(π_n n).real B - π.real B|) =
      fun n ↦ tvDist (π_n n) π / 2 := by
    ext n
    rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
    have hpt : ∀ B : Set E, |(π_n n).real B - π.real B| ≤ 1 := fun B ↦ abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := π_n n) (s := B), measureReal_nonneg (μ := π) (s := B)],
       by linarith [measureReal_le_one (μ := π) (s := B), measureReal_nonneg (μ := π_n n) (s := B)]⟩
    have hbdd₁ : BddAbove (Set.range fun A : {A : Set E // MeasurableSet A} ↦
        |(π_n n).real A.1 - π.real A.1|) := ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ hpt A.1⟩
    have hbdd₂ : ∀ B : Set E, BddAbove (Set.range fun (_ : MeasurableSet B) ↦
        |(π_n n).real B - π.real B|) := fun B ↦ ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ hpt B⟩
    have hbdd₃ : BddAbove (Set.range fun B : Set E ↦
        ⨆ (_ : MeasurableSet B), |(π_n n).real B - π.real B|) := by
      refine ⟨1, fun _ ⟨B, hB⟩ ↦ hB ▸ ?_⟩
      dsimp only
      by_cases hBm : MeasurableSet B
      · have : Nonempty (MeasurableSet B) := ⟨hBm⟩
        exact ciSup_le fun _ ↦ hpt B
      · have : IsEmpty (MeasurableSet B) := ⟨hBm⟩
        rw [Real.iSup_of_isEmpty]
        exact zero_le_one
    exact le_antisymm
      (ciSup_le fun B ↦ by
        by_cases hB : MeasurableSet B
        · have : Nonempty (MeasurableSet B) := ⟨hB⟩
          exact ciSup_le fun _ ↦ le_ciSup (f := fun A : {A : Set E // MeasurableSet A} ↦
            |(π_n n).real A.1 - π.real A.1|) hbdd₁ ⟨B, hB⟩
        · have : IsEmpty (MeasurableSet B) := ⟨hB⟩
          rw [Real.iSup_of_isEmpty]
          exact Real.iSup_nonneg fun A ↦ abs_nonneg _)
      (ciSup_le fun A ↦ by
        have : Nonempty (MeasurableSet A.1) := ⟨A.2⟩
        exact (le_ciSup (f := fun _ : MeasurableSet A.1 ↦
          |(π_n n).real A.1 - π.real A.1|) (hbdd₂ A.1) A.2).trans
          (le_ciSup (f := fun B : Set E ↦
            ⨆ (_ : MeasurableSet B), |(π_n n).real B - π.real B|) hbdd₃ A.1))
  rw [heq]
  exact tendsto_renewalInvariantMeasure_tvDist P R R₁ hR hR₁ hsub hEC hER u_n hu_n u hu hconv

/-- **Theorem 4, part 2 (`\label{r2}`, `main.tex` lines 482–487)**: under `(EC)`, `(ER)`, `(PR)`,
`(m1)`, and pointwise convergence `u_n(x) → u(x)` for a bounded measurable cost `c` continuous in
the control argument, `J_x(u_n) → J_x(u)` for every initial state `x : E`. -/
theorem tendsto_averageRewardFunctional_of_renewal
    [MeasurableSpace.CountablyGenerated E] [TopologicalSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    (c : E → U → ℝ) (hc_meas : Measurable (Function.uncurry c))
    (hc_cont : ∀ y, Continuous (fun a ↦ c y a))
    (M_c : ℝ) (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    {M₂ Δ_R M₁ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (hPR : PositiveRecurrenceBound P R M₁)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu)
    (hu_tendsto : ∀ y, Tendsto (fun n ↦ u_n n y) atTop (𝓝 (u y)))
    (x : E) :
    Tendsto (fun n ↦ averageRewardFunctional P c (u_n n) (hu_n n) x)
      atTop (𝓝 (averageRewardFunctional P c u hu x)) := by
  let _ : ∀ n, IsProbabilityMeasure (renewalInvariantMeasure P R R₁ (u_n n) (hu_n n)
      (embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER)) :=
    fun n ↦ isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n)
      hEC hER
  let _ : IsProbabilityMeasure (renewalInvariantMeasure P R R₁ u hu
      (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER)) :=
    isProbabilityMeasure_renewalInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
  have heq_n : (fun n ↦ averageRewardFunctional P c (u_n n) (hu_n n) x) =
      fun n ↦ ∫ y, c y (u_n n y) ∂(renewalInvariantMeasure P R R₁ (u_n n) (hu_n n)
        (embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER)) :=
    funext fun n ↦ averageRewardFunctional_eq_integral_renewalInvariantMeasure P R R₁ hR hR₁ hsub
      c hc_meas M_c hc_bdd hEC hER hPR (u_n n) (hu_n n) x
  rw [heq_n, averageRewardFunctional_eq_integral_renewalInvariantMeasure P R R₁ hR hR₁ hsub
    c hc_meas M_c hc_bdd hEC hER hPR u hu x]
  exact tendsto_integral_of_tendsto_tvDist _ _
    (tendsto_renewalInvariantMeasure_tvDist P R R₁ hR hR₁ hsub hEC hER u_n hu_n u hu hconv)
    (fun n y ↦ c y (u_n n y)) (fun y ↦ c y (u y)) M_c
    (fun n ↦ hc_meas.comp (measurable_id.prodMk (hu_n n)))
    (fun n y ↦ hc_bdd y (u_n n y))
    (fun y ↦ (hc_cont y).continuousAt.tendsto.comp (hu_tendsto y))

end RenewalAverageReward

/-! ### Joint Non-Vacuity Witness on `renewalWitnessKernel` -/

section NonVacuity

/-- Non-degenerate five-state controlled Markov kernel on `E = Fin 5` and
`U = Set.Icc (0 : ℝ) 1`: `0 ↦ δ_2`, `1 ↦ δ_4`, `2 ↦ δ_3`,
`3 ↦ (1/2 - a/8) δ_0 + (1/2 + a/8) δ_1`, and `4 ↦ (1/4) δ_0 + (3/4) δ_1`. -/
def renewalWitnessKernel : Kernel (Fin 5 × Set.Icc (0 : ℝ) 1) (Fin 5) where
  toFun p :=
    if p.1 = 0 then Measure.dirac 2
    else if p.1 = 1 then Measure.dirac 4
    else if p.1 = 2 then Measure.dirac 3
    else if p.1 = 3 then
      ENNReal.ofReal (1 / 2 - p.2.1 / 8) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2 + p.2.1 / 8) • Measure.dirac 1
    else
      ENNReal.ofReal (1 / 4) • Measure.dirac 0 + ENNReal.ofReal (3 / 4) • Measure.dirac 1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hcoe : Measurable fun p : Fin 5 × Set.Icc (0 : ℝ) 1 ↦ p.2.1 :=
      measurable_subtype_coe.comp measurable_snd
    have h3 : Measurable fun p : Fin 5 × Set.Icc (0 : ℝ) 1 ↦
        ENNReal.ofReal (1 / 2 - p.2.1 / 8) * Measure.dirac (0 : Fin 5) s +
          ENNReal.ofReal (1 / 2 + p.2.1 / 8) * Measure.dirac 1 s :=
      ((ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.sub (hcoe.div_const 8))).mul measurable_const).add
        ((ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.add (hcoe.div_const 8))).mul measurable_const)
    have h4 : Measurable fun _ : Fin 5 × Set.Icc (0 : ℝ) 1 ↦
        ENNReal.ofReal (1 / 4) * Measure.dirac (0 : Fin 5) s +
          ENNReal.ofReal (3 / 4) * Measure.dirac 1 s := measurable_const
    have hite : Measurable fun p : Fin 5 × Set.Icc (0 : ℝ) 1 ↦
        if p.1 = 0 then Measure.dirac (2 : Fin 5) s
        else if p.1 = 1 then Measure.dirac (4 : Fin 5) s
        else if p.1 = 2 then Measure.dirac (3 : Fin 5) s
        else if p.1 = 3 then
          ENNReal.ofReal (1 / 2 - p.2.1 / 8) * Measure.dirac (0 : Fin 5) s +
            ENNReal.ofReal (1 / 2 + p.2.1 / 8) * Measure.dirac 1 s
        else
          ENNReal.ofReal (1 / 4) * Measure.dirac (0 : Fin 5) s +
            ENNReal.ofReal (3 / 4) * Measure.dirac 1 s :=
      Measurable.ite ((measurableSet_singleton 0).preimage measurable_fst) measurable_const
        (Measurable.ite ((measurableSet_singleton 1).preimage measurable_fst) measurable_const
          (Measurable.ite ((measurableSet_singleton 2).preimage measurable_fst) measurable_const
            (Measurable.ite ((measurableSet_singleton 3).preimage measurable_fst) h3 h4)))
    convert hite using 1
    ext p
    split_ifs <;> simp [add_apply, smul_apply, smul_eq_mul]

/-- Pointwise evaluation formula for `renewalWitnessKernel`. -/
theorem renewalWitnessKernel_apply (y : Fin 5) (a : Set.Icc (0 : ℝ) 1) :
    renewalWitnessKernel (y, a) =
      if y = 0 then Measure.dirac 2
      else if y = 1 then Measure.dirac 4
      else if y = 2 then Measure.dirac 3
      else if y = 3 then
        ENNReal.ofReal (1 / 2 - a.1 / 8) • Measure.dirac 0 +
          ENNReal.ofReal (1 / 2 + a.1 / 8) • Measure.dirac 1
      else
        ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
          ENNReal.ofReal (3 / 4) • Measure.dirac 1 := by
  rfl

/-- One-step transition of `renewalWitnessKernel` from state `0`: deterministic move to `2`. -/
@[simp]
theorem renewalWitnessKernel_zero (a : Set.Icc (0 : ℝ) 1) :
    renewalWitnessKernel (0, a) = Measure.dirac 2 := by
  rw [renewalWitnessKernel_apply]; simp

/-- One-step transition of `renewalWitnessKernel` from state `1`: deterministic move to `4`. -/
@[simp]
theorem renewalWitnessKernel_one (a : Set.Icc (0 : ℝ) 1) :
    renewalWitnessKernel (1, a) = Measure.dirac 4 := by
  rw [renewalWitnessKernel_apply]; simp

/-- One-step transition of `renewalWitnessKernel` from state `2`: deterministic move to `3`. -/
@[simp]
theorem renewalWitnessKernel_two (a : Set.Icc (0 : ℝ) 1) :
    renewalWitnessKernel (2, a) = Measure.dirac 3 := by
  rw [renewalWitnessKernel_apply]; simp

/-- One-step transition of `renewalWitnessKernel` from state `3`: action-dependent mixture on
`{0, 1}` with weights `1/2 - a/8` and `1/2 + a/8`. -/
@[simp]
theorem renewalWitnessKernel_three (a : Set.Icc (0 : ℝ) 1) :
    renewalWitnessKernel (3, a) =
      ENNReal.ofReal (1 / 2 - a.1 / 8) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2 + a.1 / 8) • Measure.dirac 1 := by
  rw [renewalWitnessKernel_apply]; simp

/-- One-step transition of `renewalWitnessKernel` from state `4`: mixture on `{0, 1}` with weights
`1/4` and `3/4`. -/
@[simp]
theorem renewalWitnessKernel_four (a : Set.Icc (0 : ℝ) 1) :
    renewalWitnessKernel (4, a) =
      ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
        ENNReal.ofReal (3 / 4) • Measure.dirac 1 := by
  rw [renewalWitnessKernel_apply]; simp

instance instIsMarkovKernelRenewalWitnessKernel : IsMarkovKernel renewalWitnessKernel where
  isProbabilityMeasure p := ⟨by
    rcases p with ⟨y, a⟩
    have ha0 : 0 ≤ a.1 := a.2.1
    have ha1 : a.1 ≤ 1 := a.2.2
    fin_cases y <;> dsimp
    · simp
    · simp
    · simp
    · rw [renewalWitnessKernel_three]
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; norm_num
    · rw [renewalWitnessKernel_four]
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

private lemma ae_controlled_renewalWitness_step (u : Fin 5 → Set.Icc (0 : ℝ) 1)
    (hu : Measurable u) (x y : Fin 5) (S : Set (Fin 5))
    (hzero : controlledKernel renewalWitnessKernel u hu y Sᶜ = 0) (k : ℕ) :
    ∀ᵐ ω ∂(controlledChainLaw renewalWitnessKernel u hu x),
      ω k = y → ω (k + 1) ∈ S := by
  let μ := controlledChainLaw renewalWitnessKernel u hu x
  let κ := controlledKernel renewalWitnessKernel u hu
  let B : Set (ℕ → Fin 5) := (fun ω : ℕ → Fin 5 ↦ ω k) ⁻¹' {y}
  have hB : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Fin 5) k] B :=
    Filtration.adapted_piLE (X := fun _ : ℕ ↦ Fin 5) k (measurableSet_singleton y)
  have heq : {ω : ℕ → Fin 5 | ω k = y ∧ ω (k + 1) ∉ S} =
      B ∩ (fun ω : ℕ → Fin 5 ↦ ω (k + 1)) ⁻¹' Sᶜ := by ext ω; simp [B]
  have hnull : μ {ω : ℕ → Fin 5 | ω k = y ∧ ω (k + 1) ∉ S} = 0 := by
    dsimp only [μ]
    rw [heq, controlledChainLaw_def,
      Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) κ k hB
        MeasurableSet.of_discrete]
    refine setLIntegral_eq_zero ((Filtration.piLE (X := fun _ : ℕ ↦ Fin 5)).le k B hB) ?_
    intro ω hω
    simpa [κ, show ω k = y by simpa [B] using hω] using hzero
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hnull
  simpa only [mem_ofPred_eq, not_imp] using hω

private lemma firstEntranceTime_eq_of {E' : Type*} {B : Set E'} {ω : ℕ → E'} {k : ℕ}
    (hlt : ∀ j < k, ω j ∉ B) (hk : ω k ∈ B) :
    firstEntranceTime B ω = (k : ℕ∞) := by
  refine le_antisymm ?_ (le_of_not_gt fun hgt ↦ ?_)
  · rw [firstEntranceTime_def]
    exact hittingAfter_le_of_mem (Nat.zero_le k) hk
  · have hfin : hittingAfter (fun (n : ℕ) (ω' : ℕ → E') ↦ ω' n) B 0 ω ≠ ⊤ := by
      rw [← firstEntranceTime_def]; exact ne_top_of_lt hgt
    have hmem := hittingAfter_mem_set_of_ne_top hfin
    lift hittingAfter (fun (n : ℕ) (ω' : ℕ → E') ↦ ω' n) B 0 ω to ℕ using hfin with j hj
    have hjk : j < k := by rw [firstEntranceTime_def, ← hj] at hgt; exact Nat.cast_lt.mp hgt
    exact hlt j hjk hmem

private lemma returnTimeAfterExit_eq_of {E' : Type*} {R R₁ : Set E'} {ω : ℕ → E'} {k m : ℕ}
    (h1 : firstEntranceTime R₁ᶜ ω = (k : ℕ∞))
    (h2 : firstEntranceTime R (fun s ↦ ω (k + s)) = (m : ℕ∞)) :
    returnTimeAfterExit R R₁ ω = ((k + m : ℕ) : ℕ∞) := by
  rw [returnTimeAfterExit_def]
  dsimp only
  have hne : firstEntranceTime R₁ᶜ ω ≠ ⊤ := by simp [h1]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, h1, ENat.toNat_natCast, h2, Nat.cast_add]

private lemma ae_returnTimeAfterExit_renewalWitness_zero (u : Fin 5 → Set.Icc (0 : ℝ) 1)
    (hu : Measurable u) :
    ∀ᵐ ω ∂(controlledChainLaw renewalWitnessKernel u hu 0),
      returnTimeAfterExit ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) ω = 3 := by
  have h0 : ∀ᵐ ω ∂(controlledChainLaw renewalWitnessKernel u hu 0), ω 0 = 0 := by
    rw [controlledChainLaw_def]; exact markovChainLaw_dirac_ae_apply_zero _ 0
  have h1 := ae_controlled_renewalWitness_step u hu 0 0 {2} (by simp [controlledKernel_apply]) 0
  have h2 := ae_controlled_renewalWitness_step u hu 0 2 {3} (by simp [controlledKernel_apply]) 1
  have h3 := ae_controlled_renewalWitness_step u hu 0 3 {0, 1}
    (by simp [controlledKernel_apply]) 2
  filter_upwards [h0, h1, h2, h3] with ω hω0 hω1 hω2 hω3
  have hω1' : ω 1 = 2 := by simpa using hω1 hω0
  have hω2' : ω 2 = 3 := by simpa using hω2 hω1'
  have hd1 : firstEntranceTime ({0, 1, 2} : Set (Fin 5))ᶜ ω = (2 : ℕ∞) := by
    refine firstEntranceTime_eq_of (fun j hj ↦ ?_) (by simp [hω2'])
    interval_cases j <;> simp [hω0, hω1']
  have hd2 : firstEntranceTime ({0, 1} : Set (Fin 5)) (fun s ↦ ω (2 + s)) = (1 : ℕ∞) := by
    refine firstEntranceTime_eq_of (fun j hj ↦ ?_) (by simpa using hω3 hω2')
    interval_cases j; simp [hω2']
  exact returnTimeAfterExit_eq_of hd1 hd2

private lemma ae_returnTimeAfterExit_renewalWitness_one (u : Fin 5 → Set.Icc (0 : ℝ) 1)
    (hu : Measurable u) :
    ∀ᵐ ω ∂(controlledChainLaw renewalWitnessKernel u hu 1),
      returnTimeAfterExit ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) ω = 2 := by
  have h0 : ∀ᵐ ω ∂(controlledChainLaw renewalWitnessKernel u hu 1), ω 0 = 1 := by
    rw [controlledChainLaw_def]; exact markovChainLaw_dirac_ae_apply_zero _ 1
  have h1 := ae_controlled_renewalWitness_step u hu 1 1 {4} (by simp [controlledKernel_apply]) 0
  have h2 := ae_controlled_renewalWitness_step u hu 1 4 {0, 1}
    (by simp [controlledKernel_apply]) 1
  filter_upwards [h0, h1, h2] with ω hω0 hω1 hω2
  have hω1' : ω 1 = 4 := by simpa using hω1 hω0
  have hd1 : firstEntranceTime ({0, 1, 2} : Set (Fin 5))ᶜ ω = (1 : ℕ∞) := by
    refine firstEntranceTime_eq_of (fun j hj ↦ ?_) (by simp [hω1'])
    interval_cases j; simp [hω0]
  have hd2 : firstEntranceTime ({0, 1} : Set (Fin 5)) (fun s ↦ ω (1 + s)) = (1 : ℕ∞) := by
    refine firstEntranceTime_eq_of (fun j hj ↦ ?_) (by simpa using hω2 hω1')
    interval_cases j; simp [hω1']
  exact returnTimeAfterExit_eq_of hd1 hd2

/-- `renewalWitnessKernel` satisfies the second-moment cycle bound `(EC)` with `R = {0, 1}`,
`R₁ = {0, 1, 2}`, and `M₂ = 9` (`τ_R = 3` a.s. from `0`, `τ_R = 2` a.s. from `1`). -/
theorem embeddedCycleBound_renewalWitnessKernel :
    EmbeddedCycleBound renewalWitnessKernel ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) 9 := by
  refine embeddedCycleBound_iff.mpr ⟨by norm_num, fun u hu x hx ↦ ?_⟩
  rcases hx with rfl | hx
  · have hae := (ae_returnTimeAfterExit_renewalWitness_zero u hu).mono fun ω hω ↦
      show ((returnTimeAfterExit ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) ω : ℝ≥0∞) ^ 2) =
        (3 : ℝ≥0∞) ^ 2 by simp [hω]
    rw [lintegral_congr_ae hae]; norm_num
  · have hx1 : x = 1 := by simpa using hx
    subst hx1
    have hae := (ae_returnTimeAfterExit_renewalWitness_one u hu).mono fun ω hω ↦
      show ((returnTimeAfterExit ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) ω : ℝ≥0∞) ^ 2) =
        (2 : ℝ≥0∞) ^ 2 by simp [hω]
    rw [lintegral_congr_ae hae]; norm_num

/-- Three-step transition of `renewalWitnessKernel` from `0`: `(κ ^ 3) 0 = κ 3`. -/
theorem controlled_renewalWitnessKernel_pow_three_zero (u : Fin 5 → Set.Icc (0 : ℝ) 1)
    (hu : Measurable u) :
    (controlledKernel renewalWitnessKernel u hu ^ 3 : Kernel (Fin 5) (Fin 5)) 0 =
      controlledKernel renewalWitnessKernel u hu 3 := by
  let κ := controlledKernel renewalWitnessKernel u hu
  calc (κ ^ 3 : Kernel (Fin 5) (Fin 5)) 0
    _ = ((κ ^ 2 : Kernel (Fin 5) (Fin 5)) ∘ₖ κ) 0 := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, Kernel.pow_add, pow_one]
    _ = (κ ^ 2 : Kernel (Fin 5) (Fin 5)) 2 := by
        rw [Kernel.comp_apply, show κ 0 = Measure.dirac 2 by simp [κ, controlledKernel_apply],
          Measure.dirac_bind (κ ^ 2).measurable]
    _ = (κ ∘ₖ κ) 2 := by rw [show (2 : ℕ) = 1 + 1 by rfl, Kernel.pow_add, pow_one]
    _ = κ 3 := by
        rw [Kernel.comp_apply, show κ 2 = Measure.dirac 3 by simp [κ, controlledKernel_apply],
          Measure.dirac_bind κ.measurable]

/-- Two-step transition of `renewalWitnessKernel` from `1`: `(κ ^ 2) 1 = κ 4`. -/
theorem controlled_renewalWitnessKernel_pow_two_one (u : Fin 5 → Set.Icc (0 : ℝ) 1)
    (hu : Measurable u) :
    (controlledKernel renewalWitnessKernel u hu ^ 2 : Kernel (Fin 5) (Fin 5)) 1 =
      controlledKernel renewalWitnessKernel u hu 4 := by
  let κ := controlledKernel renewalWitnessKernel u hu
  calc (κ ^ 2 : Kernel (Fin 5) (Fin 5)) 1
    _ = (κ ∘ₖ κ) 1 := by rw [show (2 : ℕ) = 1 + 1 by rfl, Kernel.pow_add, pow_one]
    _ = κ 4 := by
        rw [Kernel.comp_apply, show κ 1 = Measure.dirac 4 by simp [κ, controlledKernel_apply],
          Measure.dirac_bind κ.measurable]

/-- Explicit embedded return distribution from `0 ∈ {0, 1}`: `(κ 3).comap Subtype.val`. -/
theorem embeddedReturnMeasure_renewalWitnessKernel_zero (u : Fin 5 → Set.Icc (0 : ℝ) 1)
    (hu : Measurable u) :
    embeddedReturnMeasure renewalWitnessKernel ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5))
        u hu ⟨0, Or.inl rfl⟩ =
      (controlledKernel renewalWitnessKernel u hu 3).comap Subtype.val := by
  let μ := controlledChainLaw renewalWitnessKernel u hu 0
  have hae := ae_returnTimeAfterExit_renewalWitness_zero u hu
  have hres : μ.restrict
      {ω | returnTimeAfterExit ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) ω ≠ ⊤} = μ :=
    Measure.restrict_eq_self_of_ae_mem (hae.mono fun ω hω ↦ by simp [hω])
  have hcongr : (fun ω : ℕ → Fin 5 ↦
      ω (returnTimeAfterExit ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) ω).toNat) =ᵐ[μ]
      fun ω : ℕ → Fin 5 ↦ ω 3 := hae.mono fun ω hω ↦ by simp [hω]
  have hmap : μ.map (fun ω : ℕ → Fin 5 ↦ ω 3) = controlledKernel renewalWitnessKernel u hu 3 := by
    rw [← controlled_renewalWitnessKernel_pow_three_zero u hu]
    dsimp only [μ]
    rw [controlledChainLaw_def, Measure.markovChainLaw_map_eval _ _ 3,
      Measure.dirac_bind (controlledKernel renewalWitnessKernel u hu ^ 3).measurable]
  rw [embeddedReturnMeasure_def]; dsimp only
  rw [show controlledChainLaw renewalWitnessKernel u hu 0 = μ from rfl, hres,
    Measure.map_congr hcongr, hmap]

/-- Explicit embedded return distribution from `1 ∈ {0, 1}`: `(κ 4).comap Subtype.val`. -/
theorem embeddedReturnMeasure_renewalWitnessKernel_one (u : Fin 5 → Set.Icc (0 : ℝ) 1)
    (hu : Measurable u) :
    embeddedReturnMeasure renewalWitnessKernel ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5))
        u hu ⟨1, Or.inr rfl⟩ =
      (controlledKernel renewalWitnessKernel u hu 4).comap Subtype.val := by
  let μ := controlledChainLaw renewalWitnessKernel u hu 1
  have hae := ae_returnTimeAfterExit_renewalWitness_one u hu
  have hres : μ.restrict
      {ω | returnTimeAfterExit ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) ω ≠ ⊤} = μ :=
    Measure.restrict_eq_self_of_ae_mem (hae.mono fun ω hω ↦ by simp [hω])
  have hcongr : (fun ω : ℕ → Fin 5 ↦
      ω (returnTimeAfterExit ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) ω).toNat) =ᵐ[μ]
      fun ω : ℕ → Fin 5 ↦ ω 2 := hae.mono fun ω hω ↦ by simp [hω]
  have hmap : μ.map (fun ω : ℕ → Fin 5 ↦ ω 2) = controlledKernel renewalWitnessKernel u hu 4 := by
    rw [← controlled_renewalWitnessKernel_pow_two_one u hu]
    dsimp only [μ]
    rw [controlledChainLaw_def, Measure.markovChainLaw_map_eval _ _ 2,
      Measure.dirac_bind (controlledKernel renewalWitnessKernel u hu ^ 2).measurable]
  rw [embeddedReturnMeasure_def]; dsimp only
  rw [show controlledChainLaw renewalWitnessKernel u hu 1 = μ from rfl, hres,
    Measure.map_congr hcongr, hmap]

private lemma measure_real_pair_dirac {r0 r1 : ℝ} (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1)
    (s : Set (Fin 5)) :
    (ENNReal.ofReal r0 • Measure.dirac (0 : Fin 5) +
      ENNReal.ofReal r1 • Measure.dirac 1).real s =
      s.indicator (fun _ ↦ r0) 0 + s.indicator (fun _ ↦ r1) 1 := by
  classical
  rw [Measure.real_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ s))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ s)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal hr1,
    Measure.dirac_apply, Measure.dirac_apply]
  by_cases h0 : (0 : Fin 5) ∈ s <;> by_cases h1 : (1 : Fin 5) ∈ s <;> simp [h0, h1]

private lemma embeddedReturnMeasure_renewalWitnessKernel_zero_real
    (u : Fin 5 → Set.Icc (0 : ℝ) 1) (hu : Measurable u) (B : Set ({0, 1} : Set (Fin 5))) :
    (embeddedReturnMeasure renewalWitnessKernel ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5))
        u hu ⟨0, Or.inl rfl⟩).real B =
      B.indicator (fun _ ↦ 1 / 2 - (u 3).1 / 8) ⟨0, Or.inl rfl⟩ +
      B.indicator (fun _ ↦ 1 / 2 + (u 3).1 / 8) ⟨1, Or.inr rfl⟩ := by
  have ha0 : 0 ≤ (u 3).1 := (u 3).2.1
  have ha1 : (u 3).1 ≤ 1 := (u 3).2.2
  rw [embeddedReturnMeasure_renewalWitnessKernel_zero u hu, Measure.real_def,
    Measure.comap_apply Subtype.val Subtype.val_injective (fun _ _ ↦ MeasurableSet.of_discrete)
      _ MeasurableSet.of_discrete,
    ← Measure.real_def, controlledKernel_apply, renewalWitnessKernel_three,
    measure_real_pair_dirac (by linarith) (by linarith)]
  exact congrArg₂ (· + ·)
    (Set.indicator_image Subtype.val_injective (x := (⟨0, Or.inl rfl⟩ : ({0, 1} : Set (Fin 5)))))
    (Set.indicator_image Subtype.val_injective (x := (⟨1, Or.inr rfl⟩ : ({0, 1} : Set (Fin 5)))))

private lemma embeddedReturnMeasure_renewalWitnessKernel_one_real
    (u : Fin 5 → Set.Icc (0 : ℝ) 1) (hu : Measurable u) (B : Set ({0, 1} : Set (Fin 5))) :
    (embeddedReturnMeasure renewalWitnessKernel ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5))
        u hu ⟨1, Or.inr rfl⟩).real B =
      B.indicator (fun _ ↦ 1 / 4) ⟨0, Or.inl rfl⟩ +
      B.indicator (fun _ ↦ 3 / 4) ⟨1, Or.inr rfl⟩ := by
  rw [embeddedReturnMeasure_renewalWitnessKernel_one u hu, Measure.real_def,
    Measure.comap_apply Subtype.val Subtype.val_injective (fun _ _ ↦ MeasurableSet.of_discrete)
      _ MeasurableSet.of_discrete,
    ← Measure.real_def, controlledKernel_apply, renewalWitnessKernel_four,
    measure_real_pair_dirac (by norm_num) (by norm_num)]
  exact congrArg₂ (· + ·)
    (Set.indicator_image Subtype.val_injective (x := (⟨0, Or.inl rfl⟩ : ({0, 1} : Set (Fin 5)))))
    (Set.indicator_image Subtype.val_injective (x := (⟨1, Or.inr rfl⟩ : ({0, 1} : Set (Fin 5)))))

/-- `renewalWitnessKernel` satisfies embedded uniform ergodicity `(ER)` with sharp constant
`Δ_R = 1 / 4 > 0`. -/
theorem embeddedUniformErgodic_renewalWitnessKernel :
    EmbeddedUniformErgodic renewalWitnessKernel
      ({0, 1} : Set (Fin 5)) ({0, 1, 2} : Set (Fin 5)) (1 / 4) := by
  classical
  refine embeddedUniformErgodic_iff.mpr ⟨by norm_num, by norm_num, fun u hu x x' B _ ↦ ?_⟩
  have hmem : ∀ z : ({0, 1} : Set (Fin 5)), z = ⟨0, Or.inl rfl⟩ ∨ z = ⟨1, Or.inr rfl⟩ :=
    fun ⟨z, hz⟩ ↦ hz.elim (fun h ↦ Or.inl (Subtype.ext h))
      (fun h ↦ Or.inr (Subtype.ext (by simpa using h)))
  have ha0 : 0 ≤ (u 3).1 := (u 3).2.1
  have ha1 : (u 3).1 ≤ 1 := (u 3).2.2
  rcases hmem x with rfl | rfl <;> rcases hmem x' with rfl | rfl
  · simp
  · rw [embeddedReturnMeasure_renewalWitnessKernel_zero_real u hu B,
      embeddedReturnMeasure_renewalWitnessKernel_one_real u hu B]
    by_cases h0 : (⟨0, Or.inl rfl⟩ : ({0, 1} : Set (Fin 5))) ∈ B <;>
      by_cases h1 : (⟨1, Or.inr rfl⟩ : ({0, 1} : Set (Fin 5))) ∈ B <;>
      simp [h0, h1] <;> linarith
  · rw [embeddedReturnMeasure_renewalWitnessKernel_zero_real u hu B,
      embeddedReturnMeasure_renewalWitnessKernel_one_real u hu B]
    by_cases h0 : (⟨0, Or.inl rfl⟩ : ({0, 1} : Set (Fin 5))) ∈ B <;>
      by_cases h1 : (⟨1, Or.inr rfl⟩ : ({0, 1} : Set (Fin 5))) ∈ B <;>
      simp [h0, h1] <;> linarith
  · simp

private lemma ae_firstEntranceTime_renewalWitness (u : Fin 5 → Set.Icc (0 : ℝ) 1)
    (hu : Measurable u) (x : Fin 5) :
    ∀ᵐ ω ∂(controlledChainLaw renewalWitnessKernel u hu x),
      firstEntranceTime ({0, 1} : Set (Fin 5)) ω =
        if x = 0 then 0 else if x = 1 then 0 else if x = 2 then 2 else 1 := by
  have h0 : ∀ᵐ ω ∂(controlledChainLaw renewalWitnessKernel u hu x), ω 0 = x := by
    rw [controlledChainLaw_def]; exact markovChainLaw_dirac_ae_apply_zero _ x
  fin_cases x <;> dsimp
  · refine h0.mono fun ω hω0 ↦ ?_
    simpa using firstEntranceTime_eq_of (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) (by simp [hω0])
  · refine h0.mono fun ω hω0 ↦ ?_
    exact firstEntranceTime_eq_of (fun _ hj ↦ absurd hj (Nat.not_lt_zero _)) (by simp [hω0])
  · have h1 := ae_controlled_renewalWitness_step u hu 2 2 {3} (by simp [controlledKernel_apply]) 0
    have h2 := ae_controlled_renewalWitness_step u hu 2 3 {0, 1}
      (by simp [controlledKernel_apply]) 1
    filter_upwards [h0, h1, h2] with ω hω0 hω1 hω2
    have hω1' : ω 1 = 3 := by simpa using hω1 hω0
    refine firstEntranceTime_eq_of (fun j hj ↦ ?_) (hω2 hω1')
    interval_cases j <;> simp [hω0, hω1']
  · have h1 := ae_controlled_renewalWitness_step u hu 3 3 {0, 1}
      (by simp [controlledKernel_apply]) 0
    filter_upwards [h0, h1] with ω hω0 hω1
    refine firstEntranceTime_eq_of (fun j hj ↦ ?_) (hω1 hω0)
    interval_cases j; simp [hω0]
  · have h1 := ae_controlled_renewalWitness_step u hu 4 4 {0, 1}
      (by simp [controlledKernel_apply]) 0
    filter_upwards [h0, h1] with ω hω0 hω1
    refine firstEntranceTime_eq_of (fun j hj ↦ ?_) (hω1 hω0)
    interval_cases j; simp [hω0]

/-- `renewalWitnessKernel` satisfies positive recurrence `(PR)` for `R = {0, 1}` with `M₁ = 2`
(`D_R = 0` from `0, 1`; `D_R = 2` from `2`; `D_R = 1` from `3, 4`). -/
theorem positiveRecurrenceBound_renewalWitnessKernel :
    PositiveRecurrenceBound renewalWitnessKernel ({0, 1} : Set (Fin 5)) 2 := by
  refine positiveRecurrenceBound_iff.mpr ⟨by norm_num, fun u hu x ↦ ?_⟩
  have hle : ∀ᵐ ω ∂(controlledChainLaw renewalWitnessKernel u hu x),
      (firstEntranceTime ({0, 1} : Set (Fin 5)) ω : ℝ≥0∞) ≤ 2 := by
    refine (ae_firstEntranceTime_renewalWitness u hu x).mono fun ω hω ↦ ?_
    rw [hω]; fin_cases x <;> norm_num
  calc ∫⁻ ω, (firstEntranceTime ({0, 1} : Set (Fin 5)) ω : ℝ≥0∞)
        ∂(controlledChainLaw renewalWitnessKernel u hu x)
    _ ≤ ∫⁻ _ : ℕ → Fin 5, (2 : ℝ≥0∞) ∂(controlledChainLaw renewalWitnessKernel u hu x) :=
        lintegral_mono_ae hle
    _ = ENNReal.ofReal 2 := by simp

/-- Joint non-vacuity witness on `E = Fin 5`, `U = Set.Icc (0 : ℝ) 1`, `R = {0, 1}`, and
`R₁ = {0, 1, 2}`: verifies proper non-singleton inclusions `R ⊂ R₁ ⊂ univ`, nontrivial control
space and approximating controls `u_n ≠ u`, `(EC)` with `M₂ = 9`, `(ER)` with sharp `Δ_R = 1/4`
(and distinct embedded return rows `1/2 ≠ 1/4`), `(PR)` with `M₁ = 2`, `(m1)`, and concrete
instantiations of `tendsto_renewalInvariantMeasure_iSup_abs` and
`tendsto_averageRewardFunctional_of_renewal`. -/
theorem renewalStability_nonvacuous_fin5 :
    let R : Set (Fin 5) := {0, 1}
    let R₁ : Set (Fin 5) := {0, 1, 2}
    let hR : MeasurableSet R := MeasurableSet.of_discrete
    let hR₁ : MeasurableSet R₁ := MeasurableSet.of_discrete
    let hsub : R ⊆ R₁ := fun _ hx ↦ hx.elim Or.inl (Or.inr ∘ Or.inl)
    let u_n : ℕ → Fin 5 → Set.Icc (0 : ℝ) 1 := fun n _ ↦
      ⟨1 / ((n : ℝ) + 2),
        div_nonneg zero_le_one (add_nonneg n.cast_nonneg zero_le_two),
        div_le_one_of_le₀ (le_add_of_nonneg_of_le n.cast_nonneg one_le_two)
          (add_nonneg n.cast_nonneg zero_le_two)⟩
    let hu_n : ∀ n, Measurable (u_n n) := fun _ ↦ measurable_const
    let u : Fin 5 → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
    let hu : Measurable u := measurable_const
    let c : Fin 5 → Set.Icc (0 : ℝ) 1 → ℝ := fun y a ↦ (y : ℝ) + a.1
    let _ : Nonempty R := ⟨⟨0, Or.inl rfl⟩⟩
    ((0 : Fin 5) ∈ R ∧ (1 : Fin 5) ∈ R ∧ (0 : Fin 5) ≠ 1 ∧ ¬ Subsingleton R) ∧
    (R ⊂ R₁ ∧ R₁ ⊂ Set.univ ∧ (2 : Fin 5) ∈ R₁ \ R ∧ (3 : Fin 5) ∈ R₁ᶜ ∧
      (4 : Fin 5) ∈ R₁ᶜ) ∧
    (Nontrivial (Set.Icc (0 : ℝ) 1) ∧ ∀ n x, u_n n x ≠ u x) ∧
    EmbeddedCycleBound renewalWitnessKernel R R₁ 9 ∧
    EmbeddedUniformErgodic renewalWitnessKernel R R₁ (1 / 4) ∧
    ((embeddedReturnMeasure renewalWitnessKernel R R₁ u hu ⟨0, Or.inl rfl⟩).real
        {⟨0, Or.inl rfl⟩} = 1 / 2 ∧
      (embeddedReturnMeasure renewalWitnessKernel R R₁ u hu ⟨1, Or.inr rfl⟩).real
        {⟨0, Or.inl rfl⟩} = 1 / 4 ∧
      (embeddedReturnMeasure renewalWitnessKernel R R₁ u hu ⟨0, Or.inl rfl⟩).real
        {⟨0, Or.inl rfl⟩} ≠
        (embeddedReturnMeasure renewalWitnessKernel R R₁ u hu ⟨1, Or.inr rfl⟩).real
          {⟨0, Or.inl rfl⟩}) ∧
    PositiveRecurrenceBound renewalWitnessKernel R 2 ∧
    ControlKernelConverges renewalWitnessKernel u_n hu_n u hu ∧
    Tendsto
      (fun n ↦ ⨆ (B : Set (Fin 5)) (_ : MeasurableSet B),
        |(renewalInvariantMeasure renewalWitnessKernel R R₁ (u_n n) (hu_n n)
            (embeddedInvariantMeasure renewalWitnessKernel R R₁ hR hR₁ hsub (u_n n) (hu_n n)
              embeddedCycleBound_renewalWitnessKernel
              embeddedUniformErgodic_renewalWitnessKernel)).real B -
          (renewalInvariantMeasure renewalWitnessKernel R R₁ u hu
            (embeddedInvariantMeasure renewalWitnessKernel R R₁ hR hR₁ hsub u hu
              embeddedCycleBound_renewalWitnessKernel
              embeddedUniformErgodic_renewalWitnessKernel)).real B|)
      atTop (𝓝 0) ∧
    ∀ x : Fin 5,
      Tendsto (fun n ↦ averageRewardFunctional renewalWitnessKernel c (u_n n) (hu_n n) x)
        atTop (𝓝 (averageRewardFunctional renewalWitnessKernel c u hu x)) := by
  dsimp only
  set R : Set (Fin 5) := {0, 1}
  set R₁ : Set (Fin 5) := {0, 1, 2}
  have hR : MeasurableSet R := MeasurableSet.of_discrete
  have hR₁ : MeasurableSet R₁ := MeasurableSet.of_discrete
  have hsub : R ⊆ R₁ := fun _ hx ↦ hx.elim Or.inl (Or.inr ∘ Or.inl)
  set u_n : ℕ → Fin 5 → Set.Icc (0 : ℝ) 1 := fun n _ ↦
    ⟨1 / ((n : ℝ) + 2),
      div_nonneg zero_le_one (add_nonneg n.cast_nonneg zero_le_two),
      div_le_one_of_le₀ (le_add_of_nonneg_of_le n.cast_nonneg one_le_two)
        (add_nonneg n.cast_nonneg zero_le_two)⟩
  have hu_n : ∀ n, Measurable (u_n n) := fun _ ↦ measurable_const
  set u : Fin 5 → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  have hu : Measurable u := measurable_const
  set c : Fin 5 → Set.Icc (0 : ℝ) 1 → ℝ := fun y a ↦ (y : ℝ) + a.1
  let _ : Nonempty R := ⟨⟨0, Or.inl rfl⟩⟩
  have hconv : ControlKernelConverges renewalWitnessKernel u_n hu_n u hu := by
    refine controlKernelConverges_iff.mpr fun x ↦ ?_
    fin_cases x <;> dsimp
    · simp [controlledKernel_apply]
    · simp [controlledKernel_apply]
    · simp [controlledKernel_apply]
    · classical
      have hbd : ∀ n : ℕ,
          tvDist (controlledKernel renewalWitnessKernel (u_n n) (hu_n n) 3)
            (controlledKernel renewalWitnessKernel u hu 3) / 2 ≤
          (1 / ((n : ℝ) + 2)) / 8 := by
        intro n
        rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
        refine ciSup_le fun B ↦ ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hn_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := div_nonneg zero_le_one hn_pos.le
        have hn1 : (1 / ((n : ℝ) + 2)) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn_pos.le
        have ha1 : (0 : ℝ) ≤ 1 / 2 - (1 / ((n : ℝ) + 2)) / 8 := by linarith
        have ha2 : (0 : ℝ) ≤ 1 / 2 + (1 / ((n : ℝ) + 2)) / 8 := by linarith
        simp only [controlledKernel_apply, renewalWitnessKernel_three, u_n, u]
        rw [measure_real_pair_dirac ha1 ha2,
          measure_real_pair_dirac (by norm_num) (by norm_num), abs_le]
        by_cases h0 : (0 : Fin 5) ∈ B.1 <;> by_cases h1 : (1 : Fin 5) ∈ B.1 <;>
          simp only [h0, h1, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem] <;>
          constructor <;> linarith
      have htend : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) / 8) atTop (𝓝 0) := by
        simpa only [one_div, zero_div] using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)).div_const 8
      exact squeeze_zero (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) hbd htend
    · simp [controlledKernel_apply]
  have hc_meas : Measurable (Function.uncurry c) :=
    ((measurable_of_countable (fun y : Fin 5 ↦ (y : ℝ))).comp measurable_fst).add
      (measurable_subtype_coe.comp measurable_snd)
  have hc_cont : ∀ y : Fin 5, Continuous (fun a : Set.Icc (0 : ℝ) 1 ↦ c y a) := fun y ↦
    continuous_const.add continuous_subtype_val
  have hc_bdd : ∀ (y : Fin 5) (a : Set.Icc (0 : ℝ) 1), |c y a| ≤ 5 := fun y a ↦ by
    have hy4 : (y : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp y.isLt
    have : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y.1
    rw [abs_le]
    exact ⟨by dsimp only [c]; linarith [a.2.1], by dsimp only [c]; linarith [a.2.2]⟩
  have hu_tendsto : ∀ y : Fin 5, Tendsto (fun n ↦ u_n n y) atTop (𝓝 (u y)) := fun y ↦ by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  refine ⟨⟨Or.inl rfl, Or.inr rfl, by decide, fun h ↦
      absurd (congrArg Subtype.val (h.elim ⟨0, Or.inl rfl⟩ ⟨1, Or.inr rfl⟩)) (by decide)⟩,
    ⟨⟨hsub, fun h ↦ absurd (h (Or.inr (Or.inr rfl))) (by decide)⟩,
      ⟨Set.subset_univ _, fun h ↦ absurd (h (Set.mem_univ (3 : Fin 5))) (by decide)⟩,
      ⟨Or.inr (Or.inr rfl), by decide⟩, by decide, by decide⟩,
    ⟨inferInstance, fun n x h ↦
      absurd (congrArg Subtype.val h) (one_div_ne_zero (by positivity))⟩,
    embeddedCycleBound_renewalWitnessKernel,
    embeddedUniformErgodic_renewalWitnessKernel,
    ?_,
    positiveRecurrenceBound_renewalWitnessKernel,
    hconv,
    tendsto_renewalInvariantMeasure_iSup_abs renewalWitnessKernel R R₁ hR hR₁ hsub
      embeddedCycleBound_renewalWitnessKernel embeddedUniformErgodic_renewalWitnessKernel
      u_n hu_n u hu hconv,
    fun x ↦ tendsto_averageRewardFunctional_of_renewal renewalWitnessKernel R R₁ hR hR₁ hsub
      c hc_meas hc_cont 5 hc_bdd
      embeddedCycleBound_renewalWitnessKernel embeddedUniformErgodic_renewalWitnessKernel
      positiveRecurrenceBound_renewalWitnessKernel u_n hu_n u hu hconv hu_tendsto x⟩
  have hval0 :
      (embeddedReturnMeasure renewalWitnessKernel R R₁ u hu ⟨0, Or.inl rfl⟩).real
        {⟨0, Or.inl rfl⟩} = 1 / 2 := by
    rw [embeddedReturnMeasure_renewalWitnessKernel_zero_real u hu {⟨0, Or.inl rfl⟩},
      Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (by simp [Subtype.ext_iff])]
    simp [u]
  have hval1 :
      (embeddedReturnMeasure renewalWitnessKernel R R₁ u hu ⟨1, Or.inr rfl⟩).real
        {⟨0, Or.inl rfl⟩} = 1 / 4 := by
    rw [embeddedReturnMeasure_renewalWitnessKernel_one_real u hu {⟨0, Or.inl rfl⟩},
      Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (by simp [Subtype.ext_iff])]
    norm_num
  exact ⟨hval0, hval1, by rw [hval0, hval1]; norm_num⟩

end NonVacuity

end Papers.arxiv_2412_00587
