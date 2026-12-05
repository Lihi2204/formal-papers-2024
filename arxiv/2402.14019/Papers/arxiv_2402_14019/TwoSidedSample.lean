module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Collet, Servet Martínez, "Maxentropy
   completion and properties of some partially defined Stationary Markov chains",
   arXiv:2402.14019, https://arxiv.org/abs/2402.14019. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14019.TwoSidedLaw

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stationary Two-Sided Renewal-Stage Chain, Palm Measure, and Spliced Process

Constructs the stationary two-sided Markov law `twoSidedStageLaw` for the renewal stages
$(Y_n, Y_{n+1}, G_n, Z^n)_{n \in \mathbb{Z}}$, computes the geometric distribution of stage gaps,
forms the Palm size-biased probability measure `palmStageMeasure` with its measure-preserving shift
`palmShift`, and defines the two-sided renewal times `twoSidedRenewalTime` and spliced process
`twoSidedProcess` supporting the two-sided stationary reconstruction in Section 4.2 of Pierre Collet
and Servet Martínez, *"Maxentropy completion and properties of some partially defined Stationary
Markov chains"* (`arXiv:2402.14019`).

## Main declarations

* `Papers.arxiv_2402_14019.stageKernel_invariant`,
  `Papers.arxiv_2402_14019.twoSidedStageLaw`,
  `Papers.arxiv_2402_14019.twoSidedStageLaw_goodTwoSidedStageSet_compl`: invariance of
  `initStageMeasure` under `stageKernel`, stationary two-sided stage law, and almost-sure
  stage coherence.
* `Papers.arxiv_2402_14019.stageGap`,
  `Papers.arxiv_2402_14019.excursionLawFrom_firstHitI_eq`,
  `Papers.arxiv_2402_14019.initStageMeasure_stageGap_eq`,
  `Papers.arxiv_2402_14019.twoSidedStageLaw_tsum_stageGap`: geometric inter-renewal stage gaps
  and mean length identity $\pi(I) \mathbb{E}[S_0 - S_{-1}] = 1$.
* `Papers.arxiv_2402_14019.palmStageMeasure`, `Papers.arxiv_2402_14019.palmShift`,
  `Papers.arxiv_2402_14019.measurePreserving_palmShift`: size-biased Palm probability space and
  its measure-preserving time-shift map.
* `Papers.arxiv_2402_14019.twoSidedRenewalTime`, `Papers.arxiv_2402_14019.twoSidedProcess`,
  `Papers.arxiv_2402_14019.twoSidedProcess_palmShift`,
  `Papers.arxiv_2402_14019.measurable_twoSidedProcess`: two-sided renewal times, shift-covariant
  spliced process, and measurability.

## Source correspondence

* Section 4.2, two-sided renewal-excursion reconstruction in Pierre Collet and Servet Martínez,
  `obsres6.7.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section TwoSidedStageChain

variable {I E : Type*}

private theorem lintegral_stageStepMeasure_snd [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) (i : I)
    {S : Set (RenewalStage I E)} :
    ∫⁻ σ, stageStepMeasure hP pi σ.2.1 S ∂(stageStepMeasure hP pi i) =
      ∑ j : I, ENNReal.ofReal (inducedVisibleMatrix P pi i j) * stageStepMeasure hP pi j S := by
  have hf : Measurable fun σ : RenewalStage I E ↦ stageStepMeasure hP pi σ.2.1 S :=
    (measurable_of_countable fun j : I ↦ stageStepMeasure hP pi j S).comp
      (measurable_fst.comp measurable_snd)
  rw [stageStepMeasure_def, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  have := bernoulliMeasure_isProbability
    (switchingProb_nonneg hP.1 (fun a ↦ (hpi a).le) i j)
    (switchingProb_le_one hP.1 (fun a ↦ (hpi a).le) i j)
  have := excursionLawFrom_isProbability hP i
  rw [lintegral_prod _ hf.aemeasurable, lintegral_dirac' _ (by fun_prop)]
  have hf_snd : Measurable fun p : I × Bool × (ℕ → I ⊕ E) ↦ stageStepMeasure hP pi p.1 S :=
    (measurable_of_countable fun r : I ↦ stageStepMeasure hP pi r S).comp measurable_fst
  rw [lintegral_prod _ hf_snd.aemeasurable, lintegral_dirac' _ (by fun_prop)]
  dsimp only
  rw [lintegral_const, measure_univ, mul_one]

/-- Stationarity of `initStageMeasure hP pi` under the renewal-stage transition kernel
`stageKernel hP pi`. -/
theorem stageKernel_invariant [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    (stageKernel hP pi).Invariant (initStageMeasure hP pi) := by
  rw [ProbabilityTheory.Kernel.Invariant]
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.bind_apply hS (Kernel.measurable _).aemeasurable]
  have hker : ∀ σ : RenewalStage I E, stageKernel hP pi σ S = stageStepMeasure hP pi σ.2.1 S :=
    fun σ ↦ by simp [stageKernel_def, Kernel.comap_apply, Kernel.ofFunOfCountable]
  simp_rw [hker]
  rw [initStageMeasure_def, lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_stageStepMeasure_snd hP hpi.1 _]
  have hpiHat := piHatI_isPositiveDist hpi.1
  calc
    ∑ i : I, ENNReal.ofReal (piHatI pi i) *
        ∑ j : I, ENNReal.ofReal (inducedVisibleMatrix P pi i j) * stageStepMeasure hP pi j S
      = ∑ j : I,
          (∑ i : I, ENNReal.ofReal (piHatI pi i * inducedVisibleMatrix P pi i j)) *
            stageStepMeasure hP pi j S := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ENNReal.ofReal_mul (hpiHat.1 i).le, mul_assoc]
    _ = ∑ j : I, ENNReal.ofReal (piHatI pi j) * stageStepMeasure hP pi j S := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnn : ∀ i ∈ (Finset.univ : Finset I),
              0 ≤ piHatI pi i * inducedVisibleMatrix P pi i j := fun i _ ↦
            mul_nonneg (hpiHat.1 i).le
              (inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i j)
          have hQ : ∑ i : I, piHatI pi i * inducedVisibleMatrix P pi i j = piHatI pi j := by
            simpa [Matrix.vecMul, dotProduct] using congr_fun
              (piHatI_isStationaryVec_inducedVisibleMatrix hP hstat hpi.isProbDist hH1) j
          rw [← ENNReal.ofReal_sum_of_nonneg hnn, hQ]
    _ = (Measure.sum fun j : I ↦ ENNReal.ofReal (piHatI pi j) • stageStepMeasure hP pi j) S := by
          rw [Measure.sum_apply _ hS, tsum_fintype]
          simp [smul_apply, smul_eq_mul]

/-- Stationary two-sided Markov chain law on `ℤ → RenewalStage I E` for the renewal-stage
transition kernel `stageKernel hP pi`. -/
noncomputable def twoSidedStageLaw [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) : Measure (ℤ → RenewalStage I E) :=
  have := initStageMeasure_isProbability hP hpi.1
  have := stageKernel_isMarkov hP hpi.1
  twoSidedMarkovLaw (initStageMeasure hP pi) (stageKernel hP pi)
    (stageKernel_invariant hP hstat hpi hH1)

theorem twoSidedStageLaw_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    twoSidedStageLaw hP hstat hpi hH1 =
      have := initStageMeasure_isProbability hP hpi.1
      have := stageKernel_isMarkov hP hpi.1
      twoSidedMarkovLaw (initStageMeasure hP pi) (stageKernel hP pi)
        (stageKernel_invariant hP hstat hpi hH1) := by
  rw [twoSidedStageLaw]

instance twoSidedStageLaw_isProbability [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    IsProbabilityMeasure (twoSidedStageLaw hP hstat hpi hH1) := by
  have := initStageMeasure_isProbability hP hpi.1
  have := stageKernel_isMarkov hP hpi.1
  rw [twoSidedStageLaw_def]
  exact twoSidedMarkovLaw_isProbability (initStageMeasure hP pi) (stageKernel hP pi)
    (stageKernel_invariant hP hstat hpi hH1)

/-- Shift invariance of `twoSidedStageLaw` under `shiftInt`. -/
theorem twoSidedStageLaw_shift_invariant [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    MeasurePreserving shiftInt (twoSidedStageLaw hP hstat hpi hH1)
      (twoSidedStageLaw hP hstat hpi hH1) := by
  have := initStageMeasure_isProbability hP hpi.1
  have := stageKernel_isMarkov hP hpi.1
  rw [twoSidedStageLaw_def]
  exact twoSidedMarkovLaw_shift_invariant (initStageMeasure hP pi) (stageKernel hP pi)
    (stageKernel_invariant hP hstat hpi hH1)

/-- Restriction of `twoSidedStageLaw` to nonnegative indices recovers the one-sided stage Markov
chain law. -/
theorem twoSidedStageLaw_map_natProj [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    have := stageKernel_isMarkov hP hpi.1
    (twoSidedStageLaw hP hstat hpi hH1).map natProj =
      TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi) := by
  have := initStageMeasure_isProbability hP hpi.1
  have := stageKernel_isMarkov hP hpi.1
  rw [twoSidedStageLaw_def]
  exact twoSidedMarkovLaw_map_natProj (initStageMeasure hP pi) (stageKernel hP pi)
    (stageKernel_invariant hP hstat hpi hH1)

/-- Single-time marginal of `twoSidedStageLaw` at any integer index `n : ℤ`. -/
theorem twoSidedStageLaw_eval_eq [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (n : ℤ) :
    (twoSidedStageLaw hP hstat hpi hH1).map (fun τ ↦ τ n) = initStageMeasure hP pi := by
  have := stageKernel_isMarkov hP hpi.1
  have h0 : (twoSidedStageLaw hP hstat hpi hH1).map (fun τ ↦ τ 0) = initStageMeasure hP pi := by
    have hcomp : (fun τ : ℤ → RenewalStage I E ↦ τ 0) =
        (fun σ : ℕ → RenewalStage I E ↦ σ 0) ∘ natProj := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) measurable_natProj,
      twoSidedStageLaw_map_natProj hP hstat hpi hH1,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  have hshift := twoSidedStageLaw_shift_invariant hP hstat hpi hH1
  rcases le_or_gt 0 n with hn | hn
  · let k : ℕ := n.toNat
    have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn
    have hcomp : (fun τ : ℤ → RenewalStage I E ↦ τ n) =
        (fun τ : ℤ → RenewalStage I E ↦ τ 0) ∘ (shiftInt^[k]) := by
      funext τ; simp [shiftInt_iterate_apply, hk]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (measurable_shiftInt.iterate k),
      (hshift.iterate k).map_eq, h0]
  · let k : ℕ := (-n).toNat
    have hk : n + (k : ℤ) = 0 := by
      have hk' : (k : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      omega
    have hcomp : (fun τ : ℤ → RenewalStage I E ↦ τ 0) =
        (fun τ : ℤ → RenewalStage I E ↦ τ n) ∘ (shiftInt^[k]) := by
      funext τ; simp [shiftInt_iterate_apply, hk]
    rw [← h0, hcomp, ← Measure.map_map (measurable_pi_apply n) (measurable_shiftInt.iterate k),
      (hshift.iterate k).map_eq]

/-- Full-measure event on two-sided renewal stage sequences where every excursion terminates and
adjacent stages match endpoint-to-startpoint. -/
@[expose] def goodTwoSidedStageSet (I E : Type*) : Set (ℤ → RenewalStage I E) :=
  {τ | (∀ n : ℤ, τ n ∈ goodStageSet I E) ∧ ∀ n : ℤ, (τ n).2.1 = (τ (n + 1)).1}

theorem goodTwoSidedStageSet_def (I E : Type*) :
    goodTwoSidedStageSet I E =
      {τ | (∀ n : ℤ, τ n ∈ goodStageSet I E) ∧ ∀ n : ℤ, (τ n).2.1 = (τ (n + 1)).1} := rfl

@[simp]
theorem mem_goodTwoSidedStageSet_iff {I E : Type*} (τ : ℤ → RenewalStage I E) :
    τ ∈ goodTwoSidedStageSet I E ↔
      (∀ n : ℤ, τ n ∈ goodStageSet I E) ∧ ∀ n : ℤ, (τ n).2.1 = (τ (n + 1)).1 := Iff.rfl

theorem measurableSet_goodTwoSidedStageSet [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] :
    MeasurableSet (goodTwoSidedStageSet I E) := by
  have heq : goodTwoSidedStageSet I E =
      (⋂ n : ℤ, (fun τ : ℤ → RenewalStage I E ↦ τ n) ⁻¹' goodStageSet I E) ∩
        ⋂ n : ℤ, ⋃ i : I,
          ((fun τ : ℤ → RenewalStage I E ↦ (τ n).2.1) ⁻¹' {i} ∩
            (fun τ : ℤ → RenewalStage I E ↦ (τ (n + 1)).1) ⁻¹' {i}) := by
    ext τ
    simp only [goodTwoSidedStageSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun n ↦ ⟨(τ n).2.1, rfl, (h2 n).symm⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun n ↦ by obtain ⟨i, hi1, hi2⟩ := h2 n; exact hi1.trans hi2.symm⟩⟩
  rw [heq]
  have : Countable I := inferInstance
  refine (MeasurableSet.iInter fun n ↦
    measurableSet_goodStageSet.preimage (measurable_pi_apply n)).inter
    (MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦ ?_)
  exact ((measurableSet_singleton i).preimage
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply n)))).inter
    ((measurableSet_singleton i).preimage
      (measurable_fst.comp (measurable_pi_apply (n + 1))))

/-- Under `twoSidedStageLaw`, almost every stage sequence lies in `goodTwoSidedStageSet I E`. -/
theorem twoSidedStageLaw_goodTwoSidedStageSet_compl [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    twoSidedStageLaw hP hstat hpi hH1 (goodTwoSidedStageSet I E)ᶜ = 0 := by
  have := stageKernel_isMarkov hP hpi.1
  have := initStageMeasure_isProbability hP hpi.1
  let μ := twoSidedStageLaw hP hstat hpi hH1
  have hsub : (goodTwoSidedStageSet I E)ᶜ ⊆
      (⋃ n : ℤ, {τ : ℤ → RenewalStage I E | τ n ∉ goodStageSet I E}) ∪
        (⋃ n : ℤ, {τ : ℤ → RenewalStage I E | (τ n).2.1 ≠ (τ (n + 1)).1}) := by
    intro τ hτ
    simp only [goodTwoSidedStageSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or,
      not_forall, Set.mem_union, Set.mem_iUnion] at hτ ⊢
    exact hτ
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun n ↦ ?_
    have hpre : ((fun τ : ℤ → RenewalStage I E ↦ τ n) ⁻¹' (goodStageSet I E)ᶜ) =
        {τ | τ n ∉ goodStageSet I E} := rfl
    rw [← hpre, ← Measure.map_apply (measurable_pi_apply n) measurableSet_goodStageSet.compl,
      twoSidedStageLaw_eval_eq hP hstat hpi hH1 n, initStageMeasure_def,
      Measure.sum_apply _ measurableSet_goodStageSet.compl, tsum_fintype]
    simp [stageStepMeasure_goodStageSet_compl hP hpi hH1]
  · let neqSet : Set (RenewalStage I E × RenewalStage I E) := {p | p.1.2.1 ≠ p.2.1}
    have heqSet_compl : neqSetᶜ = ⋃ i : I,
        ({τ : RenewalStage I E | τ.2.1 = i} ×ˢ {τ' : RenewalStage I E | τ'.1 = i}) := by
      ext ⟨τ, τ'⟩
      simp only [neqSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_iUnion,
        Set.mem_prod]
      exact ⟨fun h ↦ ⟨τ.2.1, rfl, h.symm⟩, fun ⟨i, h1, h2⟩ ↦ h1.trans h2.symm⟩
    have hmeas_neq : MeasurableSet neqSet := by
      rw [← compl_compl neqSet, heqSet_compl]
      refine (MeasurableSet.iUnion fun i ↦ ?_).compl
      exact ((measurableSet_singleton i).preimage (measurable_fst.comp measurable_snd)).prod
        ((measurableSet_singleton i).preimage measurable_fst)
    have hzero0 : μ {τ : ℤ → RenewalStage I E | (τ 0).2.1 ≠ (τ 1).1} = 0 := by
      have hpre_nat : natProj ⁻¹' {σ : ℕ → RenewalStage I E | (σ 0).2.1 ≠ (σ 1).1} =
          {τ : ℤ → RenewalStage I E | (τ 0).2.1 ≠ (τ 1).1} := rfl
      have hpre_pair : (fun σ : ℕ → RenewalStage I E ↦ (σ 0, σ 1)) ⁻¹' neqSet =
          {σ : ℕ → RenewalStage I E | (σ 0).2.1 ≠ (σ 1).1} := rfl
      have hmeas_nat_pair : Measurable fun σ : ℕ → RenewalStage I E ↦ (σ 0, σ 1) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      have hmeas_set : MeasurableSet {σ : ℕ → RenewalStage I E | (σ 0).2.1 ≠ (σ 1).1} :=
        hpre_pair ▸ hmeas_neq.preimage hmeas_nat_pair
      rw [← hpre_nat, ← Measure.map_apply measurable_natProj hmeas_set,
        twoSidedStageLaw_map_natProj hP hstat hpi hH1, ← hpre_pair,
        ← Measure.map_apply hmeas_nat_pair hmeas_neq,
        TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hmeas_neq]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun τ ↦ ?_)
      have hslice : Prod.mk τ ⁻¹' neqSet =
          ({τ.2.1}ᶜ : Set I) ×ˢ
            ((Set.univ : Set I) ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set (ℕ → I ⊕ E)))) := by
        ext τ'
        simp only [neqSet, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_compl_iff,
          Set.mem_singleton_iff, Set.mem_univ, and_true]
        exact ne_comm
      have hslice_meas : MeasurableSet (({τ.2.1}ᶜ : Set I) ×ˢ
          ((Set.univ : Set I) ×ˢ ((Set.univ : Set Bool) ×ˢ (Set.univ : Set (ℕ → I ⊕ E))))) :=
        (measurableSet_singleton τ.2.1).compl.prod
          (MeasurableSet.univ.prod (MeasurableSet.univ.prod MeasurableSet.univ))
      dsimp only
      rw [hslice, stageKernel_def, Kernel.comap_apply, Kernel.ofFunOfCountable, Kernel.coe_mk,
        stageStepMeasure_def, Measure.sum_apply _ hslice_meas, tsum_fintype]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have := bernoulliMeasure_isProbability
        (switchingProb_nonneg hP.1 (fun a ↦ (hpi.1 a).le) τ.2.1 j)
        (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) τ.2.1 j)
      have := excursionLawFrom_isProbability hP τ.2.1
      simp only [smul_apply, Measure.prod_prod, Measure.dirac_apply' _
        (measurableSet_singleton τ.2.1).compl, Set.indicator_apply, Set.mem_compl_iff,
        Set.mem_singleton_iff, not_true_eq_false, ↓reduceIte, zero_mul, smul_zero]
    refine measure_iUnion_null fun n ↦ ?_
    have hshift := twoSidedStageLaw_shift_invariant hP hstat hpi hH1
    have hmeas_n : MeasurableSet {τ : ℤ → RenewalStage I E | (τ n).2.1 ≠ (τ (n + 1)).1} := by
      change MeasurableSet ((fun τ : ℤ → RenewalStage I E ↦ (τ n, τ (n + 1))) ⁻¹' neqSet)
      exact hmeas_neq.preimage ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
    have hmeas_0 : MeasurableSet {τ : ℤ → RenewalStage I E | (τ 0).2.1 ≠ (τ 1).1} := by
      change MeasurableSet ((fun τ : ℤ → RenewalStage I E ↦ (τ 0, τ 1)) ⁻¹' neqSet)
      exact hmeas_neq.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
    rcases le_or_gt 0 n with hn | hn
    · let k : ℕ := n.toNat
      have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn
      have hpre : (shiftInt^[k]) ⁻¹' {τ : ℤ → RenewalStage I E | (τ 0).2.1 ≠ (τ 1).1} =
          {τ : ℤ → RenewalStage I E | (τ n).2.1 ≠ (τ (n + 1)).1} := by
        ext τ; simp [shiftInt_iterate_apply, hk, add_comm]
      rw [← hpre, (hshift.iterate k).measure_preimage hmeas_0.nullMeasurableSet, hzero0]
    · let k : ℕ := (-n).toNat
      have hk : n + (k : ℤ) = 0 := by
        have hk' : (k : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        omega
      have hk1 : n + 1 + (k : ℤ) = 1 := by omega
      have hpre : (shiftInt^[k]) ⁻¹' {τ : ℤ → RenewalStage I E | (τ n).2.1 ≠ (τ (n + 1)).1} =
          {τ : ℤ → RenewalStage I E | (τ 0).2.1 ≠ (τ 1).1} := by
        ext τ; simp [shiftInt_iterate_apply, hk, hk1]
      rw [← hzero0, ← hpre, (hshift.iterate k).measure_preimage hmeas_n.nullMeasurableSet]

end TwoSidedStageChain

section StageGapsAndPalmMeasure

variable {I E : Type*}

/-- Inter-renewal time step associated with a renewal stage `(i, j, g, z)`: equals `1` on a direct
`I → I` step (`g = true`), and `firstHitI z + 1` on a labyrinth excursion (`g = false`). -/
@[expose] noncomputable def stageGap (τ : RenewalStage I E) : ℕ :=
  if τ.2.2.1 then 1 else firstHitI τ.2.2.2 + 1

theorem stageGap_def (τ : RenewalStage I E) :
    stageGap τ = if τ.2.2.1 then 1 else firstHitI τ.2.2.2 + 1 := rfl

theorem one_le_stageGap (τ : RenewalStage I E) : 1 ≤ stageGap τ := by
  rw [stageGap_def]
  split_ifs <;> omega

theorem measurable_stageGap [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] :
    Measurable (stageGap (I := I) (E := E)) := by
  have hg : MeasurableSet {τ : RenewalStage I E | τ.2.2.1 = true} :=
    (measurableSet_singleton true).preimage
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hz : Measurable fun τ : RenewalStage I E ↦ firstHitI τ.2.2.2 + 1 :=
    (measurable_firstHitI.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).add measurable_const
  exact Measurable.ite hg measurable_const hz

/-- Geometric distribution of the first hitting time `firstHitI` under `excursionLawFrom hP i`. -/
theorem excursionLawFrom_firstHitI_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    (i : I) {k : ℕ} (hk : 1 ≤ k) :
    excursionLawFrom hP i {z | firstHitI z = k} =
      ENNReal.ofReal ((piMassE pi) ^ (k - 1) * piMassI pi) := by
  rcases Nat.lt_trichotomy k 1 with hlt | rfl | hgt
  · omega
  · rw [excursionLawFrom_def]
    have h0 : (0 : I → ℝ) = fun _ : I ↦ (0 : ℝ) := rfl
    rw [h0, chainPathLaw_firstHitI_one hP hpi hH1
      (entranceOrDefaultDist_nonneg hP.1 i) (entranceOrDefaultDist_sum_eq_one P i)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    have hunion : {z : ℕ → I ⊕ E | firstHitI z = m + 2} =
        ⋃ d : Fin (m + 1) → E,
          {z | firstHitI z = m + 2 ∧ ∀ r : Fin (m + 1), z (r.1 + 1) = .inr (d r)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hm
        have hright : ∀ r : Fin (m + 1), (z (r.1 + 1)).isRight := fun r ↦
          isRight_of_lt_firstHitI (by omega) (by rw [hm]; omega)
        refine ⟨fun r ↦ (z (r.1 + 1)).getRight (hright r), hm, fun r ↦ ?_⟩
        cases hzr : z (r.1 + 1) with
        | inl j => have := hright r; simp [hzr] at this
        | inr e => simp [hzr]
      · rintro ⟨d, hm, _⟩; exact hm
    have hdisj : Pairwise (Function.onFun Disjoint fun d : Fin (m + 1) → E ↦
        {z : ℕ → I ⊕ E | firstHitI z = m + 2 ∧ ∀ r : Fin (m + 1), z (r.1 + 1) = .inr (d r)}) := by
      intro d₁ d₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂
      apply hne; funext r
      have h1 := hz₁.2 r; rw [hz₂.2 r] at h1
      exact Sum.inr.inj h1.symm
    have hmeas : ∀ d : Fin (m + 1) → E,
        MeasurableSet {z : ℕ → I ⊕ E | firstHitI z = m + 2 ∧
          ∀ r : Fin (m + 1), z (r.1 + 1) = .inr (d r)} := by
      intro d
      have heq : {z : ℕ → I ⊕ E | firstHitI z = m + 2 ∧
            ∀ r : Fin (m + 1), z (r.1 + 1) = .inr (d r)} =
          (firstHitI ⁻¹' {m + 2}) ∩
            ⋂ r : Fin (m + 1),
              (fun z : ℕ → I ⊕ E ↦ z (r.1 + 1)) ⁻¹' {(.inr (d r) : I ⊕ E)} := by
        ext z; simp
      rw [heq]
      exact ((measurableSet_singleton (m + 2)).preimage
        (measurable_firstHitI (I := I) (E := E))).inter
        (MeasurableSet.iInter fun r ↦
          (measurableSet_singleton (.inr (d r) : I ⊕ E)).preimage (measurable_pi_apply (r.1 + 1)))
    rw [hunion, measure_iUnion hdisj hmeas, tsum_fintype, excursionLawFrom_def]
    have h0 : (0 : I → ℝ) = fun _ : I ↦ (0 : ℝ) := rfl
    rw [h0]
    simp_rw [chainPathLaw_firstHitI_succ_succ hP hpi hH1
      (entranceOrDefaultDist_nonneg hP.1 i) m]
    let muE' : E → ℝ := fun e ↦ ∑ d₀ : E, entranceOrDefaultDist P i d₀ * blockEE P d₀ e
    have hnn : ∀ d ∈ (Finset.univ : Finset (Fin (m + 1) → E)),
        0 ≤ (∑ d₀ : E, entranceOrDefaultDist P i d₀ * blockEE P d₀ (d 0)) *
          (∏ r : Fin m, blockEE P (d r.castSucc) (d r.succ)) * piMassI pi :=
      fun d _ ↦ mul_nonneg (mul_nonneg
        (Finset.sum_nonneg fun d₀ _ ↦ mul_nonneg (entranceOrDefaultDist_nonneg hP.1 i d₀)
          (hP.1 _ _))
        (Finset.prod_nonneg fun r _ ↦ hP.1 _ _)) (piMassI_pos hpi.1).le
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul]
    have hsum_mu : ∑ e : E, muE' e = piMassE pi := by
      dsimp only [muE']
      rw [Finset.sum_comm]
      have hrow : ∀ d₀ : E, ∑ e : E, entranceOrDefaultDist P i d₀ * blockEE P d₀ e =
          entranceOrDefaultDist P i d₀ * piMassE pi := fun d₀ ↦ by
        rw [← Finset.mul_sum, blockEE_rowSum_eq hP hpi.isProbDist hH1 d₀]
      simp_rw [hrow, ← Finset.sum_mul, entranceOrDefaultDist_sum_eq_one P i, one_mul]
    have hpath := sum_blockEE_path hP hpi.isProbDist hH1 m muE'
    dsimp only [muE'] at hpath hsum_mu
    rw [hpath, hsum_mu, show m + 2 - 1 = m + 1 by omega, pow_succ']

private theorem stageStepMeasure_apply_dirac_snd [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) (i j : I)
    {B : Set Bool} (hB : MeasurableSet B) {Z : Set (ℕ → I ⊕ E)} (hZ : MeasurableSet Z) :
    stageStepMeasure hP pi i
      {τ : RenewalStage I E | τ.2.1 = j ∧ τ.2.2.1 ∈ B ∧ τ.2.2.2 ∈ Z} =
      ENNReal.ofReal (inducedVisibleMatrix P pi i j) *
        bernoulliMeasure (switchingProb P pi i j) B * excursionLawFrom hP i Z := by
  have hset : {τ : RenewalStage I E | τ.2.1 = j ∧ τ.2.2.1 ∈ B ∧ τ.2.2.2 ∈ Z} =
      (Set.univ : Set I) ×ˢ (({j} : Set I) ×ˢ (B ×ˢ Z)) := by
    ext τ; simp
  rw [hset, stageStepMeasure_def,
    Measure.sum_apply _ (MeasurableSet.univ.prod ((measurableSet_singleton j).prod (hB.prod hZ))),
    tsum_fintype, Finset.sum_eq_single j]
  · have := bernoulliMeasure_isProbability
      (switchingProb_nonneg hP.1 (fun a ↦ (hpi a).le) i j)
      (switchingProb_le_one hP.1 (fun a ↦ (hpi a).le) i j)
    have := excursionLawFrom_isProbability hP i
    simp only [smul_apply, Measure.prod_prod, measure_univ,
      Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, one_mul, mul_assoc]
  · intro j' _ hj'j
    have := bernoulliMeasure_isProbability
      (switchingProb_nonneg hP.1 (fun a ↦ (hpi a).le) i j')
      (switchingProb_le_one hP.1 (fun a ↦ (hpi a).le) i j')
    have := excursionLawFrom_isProbability hP i
    simp [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton j), hj'j]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Joint probability of `(stageGap τ = m, τ.2.1 = j)` under `initStageMeasure hP pi`. -/
theorem initStageMeasure_stageGap_inter_snd [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {m : ℕ} (hm : 1 ≤ m) (j : I) :
    initStageMeasure hP pi {τ | stageGap τ = m ∧ τ.2.1 = j} =
      ENNReal.ofReal (piHatI pi j * (piMassI pi * (piMassE pi) ^ (m - 1))) := by
  have hmeas_set : MeasurableSet {τ : RenewalStage I E | stageGap τ = m ∧ τ.2.1 = j} :=
    ((measurableSet_singleton m).preimage measurable_stageGap).inter
      ((measurableSet_singleton j).preimage (measurable_fst.comp measurable_snd))
  rw [initStageMeasure_def, Measure.sum_apply _ hmeas_set, tsum_fintype]
  have hpiHat := piHatI_isPositiveDist hpi.1
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  rcases Nat.lt_trichotomy m 1 with hlt | rfl | hgt
  · omega
  · have hset1 : {τ : RenewalStage I E | stageGap τ = 1 ∧ τ.2.1 = j} =
        {τ : RenewalStage I E | τ.2.1 = j ∧ τ.2.2.1 ∈ ({true} : Set Bool) ∧
          τ.2.2.2 ∈ (Set.univ : Set (ℕ → I ⊕ E))} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_univ, and_true, stageGap_def]
      cases hτ : τ.2.2.1 with
      | true => simp [and_comm]
      | false =>
        have := one_le_firstHitI τ.2.2.2
        simp only [Bool.false_eq_true, ↓reduceIte, and_false, iff_false, not_and]
        intro h; omega
    rw [hset1]
    have hterm : ∀ i : I,
        (ENNReal.ofReal (piHatI pi i) • stageStepMeasure hP pi i)
          {τ : RenewalStage I E | τ.2.1 = j ∧ τ.2.2.1 ∈ ({true} : Set Bool) ∧
            τ.2.2.2 ∈ (Set.univ : Set (ℕ → I ⊕ E))} =
          ENNReal.ofReal (piHatI pi i * blockII P i j) := by
      intro i
      rw [smul_apply, smul_eq_mul,
        stageStepMeasure_apply_dirac_snd hP hpi.1 i j (measurableSet_singleton true)
          MeasurableSet.univ,
        bernoulliMeasure_singleton_true]
      have := excursionLawFrom_isProbability hP i
      rw [measure_univ, mul_one,
        ← ENNReal.ofReal_mul (inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i j),
        inducedVisibleMatrix_mul_switchingProb hP.1 (fun a ↦ (hpi.1 a).le) i j,
        ← ENNReal.ofReal_mul (hpiHat.1 i).le]
    simp_rw [hterm]
    have hnn1 : ∀ i ∈ (Finset.univ : Finset I), 0 ≤ piHatI pi i * blockII P i j :=
      fun i _ ↦ mul_nonneg (hpiHat.1 i).le (hP.1 _ _)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn1]
    congr 1
    have hcol : ∑ i : I, piHatI pi i * blockII P i j =
        (piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * blockII P i j := by
      simp only [piHatI_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcol, piI_vecMul_blockII_eq hstat hpi.isProbDist hH1 j, inv_mul_cancel_left₀ hI_pos.ne']
    simp only [Nat.sub_self, pow_zero, mul_one, piHatI_apply]
    rw [mul_right_comm, inv_mul_cancel₀ hI_pos.ne', one_mul]
  · have hm1 : 1 ≤ m - 1 := by omega
    have hm_split : m - 1 = (m - 2) + 1 := by omega
    have hsetm : {τ : RenewalStage I E | stageGap τ = m ∧ τ.2.1 = j} =
        {τ : RenewalStage I E | τ.2.1 = j ∧ τ.2.2.1 ∈ ({false} : Set Bool) ∧
          τ.2.2.2 ∈ {z : ℕ → I ⊕ E | firstHitI z = m - 1}} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, stageGap_def]
      cases hτ : τ.2.2.1 with
      | true =>
        simp only [↓reduceIte, Bool.true_eq_false, false_and, and_false]
        exact ⟨fun ⟨h1, _⟩ ↦ by omega, False.elim⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩⟩
    rw [hsetm]
    have hmeas_hit : MeasurableSet {z : ℕ → I ⊕ E | firstHitI z = m - 1} :=
      (measurableSet_singleton (m - 1)).preimage measurable_firstHitI
    have hterm : ∀ i : I,
        (ENNReal.ofReal (piHatI pi i) • stageStepMeasure hP pi i)
          {τ : RenewalStage I E | τ.2.1 = j ∧ τ.2.2.1 ∈ ({false} : Set Bool) ∧
            τ.2.2.2 ∈ {z : ℕ → I ⊕ E | firstHitI z = m - 1}} =
          ENNReal.ofReal
            (piHatI pi i * inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) *
              ((piMassE pi) ^ (m - 2) * piMassI pi)) := by
      intro i
      rw [smul_apply, smul_eq_mul,
        stageStepMeasure_apply_dirac_snd hP hpi.1 i j (measurableSet_singleton false) hmeas_hit,
        bernoulliMeasure_singleton_false, excursionLawFrom_firstHitI_eq hP hpi hH1 i hm1,
        show m - 1 - 1 = m - 2 by omega,
        ← ENNReal.ofReal_mul (inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i j),
        ← ENNReal.ofReal_mul (mul_nonneg
          (inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i j)
          (sub_nonneg.mpr (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) i j))),
        ← ENNReal.ofReal_mul (hpiHat.1 i).le]
      congr 1; ring
    simp_rw [hterm]
    have hnn : ∀ i ∈ (Finset.univ : Finset I),
        0 ≤ piHatI pi i * inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) *
          ((piMassE pi) ^ (m - 2) * piMassI pi) := fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hpiHat.1 i).le
        (inducedVisibleMatrix_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i j))
        (sub_nonneg.mpr (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) i j)))
        (mul_nonneg (pow_nonneg (piMassE_pos hpi.1).le _) hI_pos.le)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul]
    have hdiff : ∀ i : I,
        piHatI pi i * inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j) =
          piHatI pi i * inducedVisibleMatrix P pi i j - piHatI pi i * blockII P i j := by
      intro i
      calc
        piHatI pi i * inducedVisibleMatrix P pi i j * (1 - switchingProb P pi i j)
          = piHatI pi i * inducedVisibleMatrix P pi i j -
              piHatI pi i * (inducedVisibleMatrix P pi i j * switchingProb P pi i j) := by ring
        _ = piHatI pi i * inducedVisibleMatrix P pi i j - piHatI pi i * blockII P i j := by
              rw [inducedVisibleMatrix_mul_switchingProb hP.1 (fun a ↦ (hpi.1 a).le) i j]
    have hQ : ∑ i : I, piHatI pi i * inducedVisibleMatrix P pi i j = piHatI pi j := by
      simpa [Matrix.vecMul, dotProduct] using congr_fun
        (piHatI_isStationaryVec_inducedVisibleMatrix hP hstat hpi.isProbDist hH1) j
    simp_rw [hdiff, Finset.sum_sub_distrib, hQ]
    have hcol : ∑ i : I, piHatI pi i * blockII P i j = pi (.inl j) := by
      have h1 : ∑ i : I, piHatI pi i * blockII P i j =
          (piMassI pi)⁻¹ * ∑ i : I, pi (.inl i) * blockII P i j := by
        simp only [piHatI_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, piI_vecMul_blockII_eq hstat hpi.isProbDist hH1 j, inv_mul_cancel_left₀ hI_pos.ne']
    rw [hcol]
    have hpi_j : pi (.inl j) = piMassI pi * piHatI pi j := by
      simp only [piHatI_apply]
      exact (mul_inv_cancel_left₀ hI_pos.ne' _).symm
    have hmass : 1 - piMassI pi = piMassE pi := by
      linarith [piMassI_add_piMassE_eq_one hpi.isProbDist]
    rw [hpi_j]
    congr 1
    calc
      (piHatI pi j - piMassI pi * piHatI pi j) * ((piMassE pi) ^ (m - 2) * piMassI pi)
        = (1 - piMassI pi) * piHatI pi j * ((piMassE pi) ^ (m - 2) * piMassI pi) := by ring
      _ = piMassE pi * piHatI pi j * ((piMassE pi) ^ (m - 2) * piMassI pi) := by rw [hmass]
      _ = piHatI pi j * (piMassI pi * ((piMassE pi) ^ (m - 2) * piMassE pi)) := by ring
      _ = piHatI pi j * (piMassI pi * (piMassE pi) ^ (m - 1)) := by rw [hm_split, pow_succ]

/-- Geometric law of `stageGap` under `initStageMeasure hP pi` for `1 ≤ m`. -/
theorem initStageMeasure_stageGap_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {m : ℕ} (hm : 1 ≤ m) :
    initStageMeasure hP pi {τ | stageGap τ = m} =
      ENNReal.ofReal (piMassI pi * (piMassE pi) ^ (m - 1)) := by
  have hunion : {τ : RenewalStage I E | stageGap τ = m} =
      ⋃ j ∈ (Finset.univ : Finset I), {τ | stageGap τ = m ∧ τ.2.1 = j} := by
    ext τ; simp
  have hdisj : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint
      fun j ↦ {τ : RenewalStage I E | stageGap τ = m ∧ τ.2.1 = j} := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro τ h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hmeas : ∀ j : I, MeasurableSet {τ : RenewalStage I E | stageGap τ = m ∧ τ.2.1 = j} :=
    fun j ↦ ((measurableSet_singleton m).preimage measurable_stageGap).inter
      ((measurableSet_singleton j).preimage (measurable_fst.comp measurable_snd))
  rw [hunion, measure_biUnion_finset hdisj fun j _ ↦ hmeas j]
  simp_rw [initStageMeasure_stageGap_inter_snd hP hstat hpi hH1 hm]
  have hpiHat := piHatI_isPositiveDist hpi.1
  have hnn : ∀ j ∈ (Finset.univ : Finset I),
      0 ≤ piHatI pi j * (piMassI pi * (piMassE pi) ^ (m - 1)) := fun j _ ↦
    mul_nonneg (hpiHat.1 j).le (mul_nonneg (piMassI_pos hpi.1).le
      (pow_nonneg (piMassE_pos hpi.1).le _))
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.sum_mul, hpiHat.2, one_mul]

/-- The event `stageGap τ = 0` has zero measure under `initStageMeasure hP pi`. -/
theorem initStageMeasure_stageGap_zero [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P) (pi : I ⊕ E → ℝ) :
    initStageMeasure hP pi {τ | stageGap τ = 0} = 0 := by
  have hemp : {τ : RenewalStage I E | stageGap τ = 0} = ∅ := by
    ext τ; have := one_le_stageGap τ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
  rw [hemp, measure_empty]

/-- Mean gap identity $\pi(I) \mathbb{E}[\mathrm{stageGap}(\tau(-1))] = 1$ under
`twoSidedStageLaw`. -/
theorem twoSidedStageLaw_tsum_stageGap [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    ENNReal.ofReal (piMassI pi) *
      ∑' m : ℕ, (m : ℝ≥0∞) *
        twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = m} = 1 := by
  have heval : ∀ m : ℕ,
      twoSidedStageLaw hP hstat hpi hH1 {τ | stageGap (τ (-1)) = m} =
        initStageMeasure hP pi {τ | stageGap τ = m} := by
    intro m
    have hpre : ((fun τ : ℤ → RenewalStage I E ↦ τ (-1)) ⁻¹' {σ | stageGap σ = m}) =
        {τ | stageGap (τ (-1)) = m} := rfl
    have hmeas : MeasurableSet {σ : RenewalStage I E | stageGap σ = m} :=
      (measurableSet_singleton m).preimage measurable_stageGap
    rw [← hpre, ← Measure.map_apply (measurable_pi_apply (-1)) hmeas,
      twoSidedStageLaw_eval_eq hP hstat hpi hH1 (-1)]
  simp_rw [heval]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hterm : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ≥0∞) * initStageMeasure hP pi {τ | stageGap τ = n + 1} =
        ENNReal.ofReal ((n + 1 : ℝ) * (piMassI pi * (piMassE pi) ^ n)) := by
    intro n
    rw [initStageMeasure_stageGap_eq hP hstat hpi hH1 (Nat.succ_pos n)]
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hn1 : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
    rw [hsub, ← ENNReal.ofReal_natCast (n + 1), Nat.cast_add, Nat.cast_one,
      ← ENNReal.ofReal_mul hn1]
  simp_rw [hterm]
  have hr0 : 0 ≤ piMassE pi := (piMassE_pos hpi.1).le
  have hr1 : piMassE pi < 1 := piMassE_lt_one hpi
  have hnorm : ‖piMassE pi‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h1r : 1 - piMassE pi = piMassI pi := by
    linarith [piMassI_add_piMassE_eq_one hpi.isProbDist]
  have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
  have hsum_add : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * (piMassE pi) ^ n)
      (piMassE pi / (1 - piMassE pi) ^ 2 + (1 - piMassE pi)⁻¹) := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
      (hasSum_geometric_of_norm_lt_one hnorm) using 1
    ext n; ring
  have hsum_pi : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * (piMassI pi * (piMassE pi) ^ n))
      ((piMassI pi)⁻¹) := by
    have hmul := hsum_add.mul_left (piMassI pi)
    have hrhs : piMassI pi * (piMassE pi / (1 - piMassE pi) ^ 2 + (1 - piMassE pi)⁻¹) =
        (piMassI pi)⁻¹ := by
      rw [h1r]; field_simp [hI_pos.ne']; linarith
    rw [hrhs] at hmul
    convert hmul using 1
    ext n; ring
  have hnn : ∀ n : ℕ, 0 ≤ (n + 1 : ℝ) * (piMassI pi * (piMassE pi) ^ n) := fun n ↦
    mul_nonneg (by positivity) (mul_nonneg hI_pos.le (pow_nonneg hr0 n))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_pi.summable, hsum_pi.tsum_eq,
    ← ENNReal.ofReal_mul hI_pos.le, mul_inv_cancel₀ hI_pos.ne', ENNReal.ofReal_one]

/-- Size-biased Palm probability measure on `ℕ × (ℤ → RenewalStage I E)` selecting an offset
`1 ≤ k ≤ stageGap (τ (-1))` inside stage `-1`. -/
noncomputable def palmStageMeasure [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) : Measure (ℕ × (ℤ → RenewalStage I E)) :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (piMassI pi) •
      ((Measure.dirac k).prod
        ((twoSidedStageLaw hP hstat hpi hH1).restrict
          {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}))

theorem palmStageMeasure_def [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    palmStageMeasure hP hstat hpi hH1 =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (piMassI pi) •
          ((Measure.dirac k).prod
            ((twoSidedStageLaw hP hstat hpi hH1).restrict
              {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ stageGap (τ (-1))})) := by
  rw [palmStageMeasure]

/-- Evaluation of `palmStageMeasure` on any measurable set. -/
theorem palmStageMeasure_apply [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) {S : Set (ℕ × (ℤ → RenewalStage I E))} (hS : MeasurableSet S) :
    palmStageMeasure hP hstat hpi hH1 S =
      ∑' k : ℕ, ENNReal.ofReal (piMassI pi) *
        twoSidedStageLaw hP hstat hpi hH1
          ((Prod.mk k ⁻¹' S) ∩ {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) := by
  rw [palmStageMeasure_def, Measure.sum_apply _ hS]
  refine tsum_congr fun k ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.prod_apply hS, lintegral_dirac,
    Measure.restrict_apply (hS.preimage measurable_prodMk_left)]

instance palmStageMeasure_isProbability [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    IsProbabilityMeasure (palmStageMeasure hP hstat hpi hH1) := by
  refine ⟨?_⟩
  let μ := twoSidedStageLaw hP hstat hpi hH1
  rw [palmStageMeasure_apply hP hstat hpi hH1 MeasurableSet.univ, ENNReal.tsum_mul_left]
  have hfib : ∀ k : ℕ,
      μ (Prod.mk k ⁻¹' Set.univ ∩ {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) =
        ∑' m : ℕ, if 1 ≤ k ∧ k ≤ m then μ {τ | stageGap (τ (-1)) = m} else 0 := by
    intro k
    rw [Set.preimage_univ, Set.univ_inter]
    have hunion : {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ stageGap (τ (-1))} =
        ⋃ m : ℕ, {τ | 1 ≤ k ∧ k ≤ m ∧ stageGap (τ (-1)) = m} := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨stageGap (τ (-1)), h1, h2, rfl⟩,
        fun ⟨m, h1, h2, hm⟩ ↦ ⟨h1, hm ▸ h2⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦
        {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ m ∧ stageGap (τ (-1)) = m}) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro τ h1 h2; exact hne (h1.2.2.symm.trans h2.2.2)
    have hmeas : ∀ m : ℕ,
        MeasurableSet {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ m ∧ stageGap (τ (-1)) = m} := by
      intro m
      by_cases hkm : 1 ≤ k ∧ k ≤ m
      · have heq : {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ m ∧ stageGap (τ (-1)) = m} =
            {τ | stageGap (τ (-1)) = m} := by
          ext τ; simp only [Set.mem_ofPred_eq]; tauto
        rw [heq]
        exact (measurableSet_singleton m).preimage
          (measurable_stageGap.comp (measurable_pi_apply (-1)))
      · have heq : {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ m ∧ stageGap (τ (-1)) = m} = ∅ := by
          ext τ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]; tauto
        rw [heq]; exact MeasurableSet.empty
    rw [hunion, measure_iUnion hdisj hmeas]
    refine tsum_congr fun m ↦ ?_
    by_cases hkm : 1 ≤ k ∧ k ≤ m
    · have heq : {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ m ∧ stageGap (τ (-1)) = m} =
          {τ | stageGap (τ (-1)) = m} := by
        ext τ; simp only [Set.mem_ofPred_eq]; tauto
      rw [heq]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hkm h).symm
    · have heq : {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ m ∧ stageGap (τ (-1)) = m} = ∅ := by
        ext τ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]; tauto
      rw [heq, measure_empty]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hkm).symm
  dsimp only [μ] at hfib
  simp_rw [hfib]
  rw [tsum_comm]
  have hinner : ∀ m : ℕ,
      (∑' k : ℕ, if 1 ≤ k ∧ k ≤ m then μ {τ | stageGap (τ (-1)) = m} else 0) =
        (m : ℝ≥0∞) * μ {τ | stageGap (τ (-1)) = m} := by
    intro m
    have hfin : (fun k : ℕ ↦ if 1 ≤ k ∧ k ≤ m then μ {τ | stageGap (τ (-1)) = m} else 0) =
        fun k ↦ if k ∈ Finset.Icc 1 m then μ {τ | stageGap (τ (-1)) = m} else 0 := by
      ext k; simp [Finset.mem_Icc]
    rw [hfin, tsum_eq_sum (s := Finset.Icc 1 m) (fun k hk ↦ ite_eq_right_iff.mpr (absurd · hk)),
      Finset.sum_congr rfl (fun k hk ↦ ite_eq_left_iff.mpr (absurd hk)),
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  dsimp only [μ] at hinner
  simp_rw [hinner]
  exact twoSidedStageLaw_tsum_stageGap hP hstat hpi hH1

/-- Full-measure Palm sample set where `1 ≤ ω.1 ≤ stageGap (ω.2 (-1))` and `ω.2` lies in
`goodTwoSidedStageSet I E`. -/
@[expose] def goodPalmSet (I E : Type*) : Set (ℕ × (ℤ → RenewalStage I E)) :=
  {ω | 1 ≤ ω.1 ∧ ω.1 ≤ stageGap (ω.2 (-1)) ∧ ω.2 ∈ goodTwoSidedStageSet I E}

theorem goodPalmSet_def (I E : Type*) :
    goodPalmSet I E =
      {ω | 1 ≤ ω.1 ∧ ω.1 ≤ stageGap (ω.2 (-1)) ∧ ω.2 ∈ goodTwoSidedStageSet I E} := rfl

@[simp]
theorem mem_goodPalmSet_iff {I E : Type*} (ω : ℕ × (ℤ → RenewalStage I E)) :
    ω ∈ goodPalmSet I E ↔
      1 ≤ ω.1 ∧ ω.1 ≤ stageGap (ω.2 (-1)) ∧ ω.2 ∈ goodTwoSidedStageSet I E := Iff.rfl

theorem measurableSet_goodPalmSet [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] :
    MeasurableSet (goodPalmSet I E) := by
  have heq : goodPalmSet I E =
      (⋃ k : ℕ, ⋃ m : ℕ, if 1 ≤ k ∧ k ≤ m then
        ({k} ×ˢ {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = m}) else ∅) ∩
        ((Set.univ : Set ℕ) ×ˢ goodTwoSidedStageSet I E) := by
    ext ⟨k, τ⟩
    simp only [goodPalmSet, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_univ,
      true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hk1, hk2, hg⟩
      exact ⟨⟨k, stageGap (τ (-1)), by simp [hk1, hk2]⟩, hg⟩
    · rintro ⟨⟨k', m, hmem⟩, hg⟩
      split_ifs at hmem with hkm
      · simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨hkm.1, hkm.2, hg⟩
      · simp at hmem
  rw [heq]
  refine (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun m ↦ ?_).inter
    (MeasurableSet.univ.prod measurableSet_goodTwoSidedStageSet)
  split_ifs
  · exact (measurableSet_singleton k).prod
      ((measurableSet_singleton m).preimage (measurable_stageGap.comp (measurable_pi_apply (-1))))
  · exact MeasurableSet.empty

/-- Almost every sample under `palmStageMeasure` belongs to `goodPalmSet I E`. -/
theorem palmStageMeasure_good_compl [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    palmStageMeasure hP hstat hpi hH1 (goodPalmSet I E)ᶜ = 0 := by
  rw [palmStageMeasure_apply hP hstat hpi hH1 measurableSet_goodPalmSet.compl]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (piMassI pi) *
      twoSidedStageLaw hP hstat hpi hH1
        (Prod.mk k ⁻¹' (goodPalmSet I E)ᶜ ∩ {τ | 1 ≤ k ∧ k ≤ stageGap (τ (-1))}) = 0 := by
    intro k
    have hsub : Prod.mk k ⁻¹' (goodPalmSet I E)ᶜ ∩
        {τ : ℤ → RenewalStage I E | 1 ≤ k ∧ k ≤ stageGap (τ (-1))} ⊆
        (goodTwoSidedStageSet I E)ᶜ := fun τ ⟨hnot, hk1, hk2⟩ hgood ↦ hnot ⟨hk1, hk2, hgood⟩
    rw [measure_mono_null hsub (twoSidedStageLaw_goodTwoSidedStageSet_compl hP hstat hpi hH1),
      mul_zero]
  simp_rw [hterm, tsum_zero]

/-- Palm shift transformation advancing `(k, τ)` to `(k + 1, τ)` while `k < stageGap (τ (-1))`,
and wrapping to `(1, shiftInt τ)` at the end of stage `-1`. -/
@[expose] noncomputable def palmShift (ω : ℕ × (ℤ → RenewalStage I E)) :
    ℕ × (ℤ → RenewalStage I E) :=
  if ω.1 < stageGap (ω.2 (-1)) then (ω.1 + 1, ω.2) else (1, shiftInt ω.2)

theorem palmShift_def (ω : ℕ × (ℤ → RenewalStage I E)) :
    palmShift ω = if ω.1 < stageGap (ω.2 (-1)) then (ω.1 + 1, ω.2) else (1, shiftInt ω.2) := rfl

theorem measurable_palmShift [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] :
    Measurable (palmShift (I := I) (E := E)) := by
  have hset : MeasurableSet {ω : ℕ × (ℤ → RenewalStage I E) | ω.1 < stageGap (ω.2 (-1))} := by
    have heq : {ω : ℕ × (ℤ → RenewalStage I E) | ω.1 < stageGap (ω.2 (-1))} =
        ⋃ m : ℕ, ({k : ℕ | k < m} ×ˢ {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = m}) := by
      ext ⟨k, τ⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      exact ⟨fun h ↦ ⟨stageGap (τ (-1)), h, rfl⟩, fun ⟨m, hkm, hm⟩ ↦ hm ▸ hkm⟩
    rw [heq]
    refine MeasurableSet.iUnion fun m ↦ (MeasurableSet.of_discrete).prod ?_
    exact (measurableSet_singleton m).preimage (measurable_stageGap.comp (measurable_pi_apply (-1)))
  have hf1 : Measurable fun ω : ℕ × (ℤ → RenewalStage I E) ↦ (ω.1 + 1, ω.2) :=
    (measurable_fst.add_const 1).prodMk measurable_snd
  have hf2 : Measurable fun ω : ℕ × (ℤ → RenewalStage I E) ↦ (1, shiftInt ω.2) :=
    measurable_const.prodMk (measurable_shiftInt.comp measurable_snd)
  exact Measurable.ite hset hf1 hf2

/-- `palmShift` preserves `palmStageMeasure`. -/
theorem measurePreserving_palmShift [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hstat : IsStationaryMeasure P pi) (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) :
    MeasurePreserving palmShift
      (palmStageMeasure hP hstat hpi hH1) (palmStageMeasure hP hstat hpi hH1) := by
  refine ⟨measurable_palmShift, Measure.ext fun S hS ↦ ?_⟩
  let μ := twoSidedStageLaw hP hstat hpi hH1
  let c : ℝ≥0∞ := ENNReal.ofReal (piMassI pi)
  rw [Measure.map_apply measurable_palmShift hS,
    palmStageMeasure_apply hP hstat hpi hH1 (hS.preimage measurable_palmShift),
    palmStageMeasure_apply hP hstat hpi hH1 hS]
  have hmeas_gap : ∀ m : ℕ,
      MeasurableSet {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = m} := fun m ↦
    (measurableSet_singleton m).preimage (measurable_stageGap.comp (measurable_pi_apply (-1)))
  have hsplit_term : ∀ m : ℕ,
      c * μ (Prod.mk (m + 1) ⁻¹' (palmShift ⁻¹' S) ∩
          {τ | 1 ≤ m + 1 ∧ m + 1 ≤ stageGap (τ (-1))}) =
        c * μ (Prod.mk (m + 2) ⁻¹' S ∩ {τ | 1 ≤ m + 2 ∧ m + 2 ≤ stageGap (τ (-1))}) +
          c * μ (shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) ∩ {τ | stageGap (τ (-1)) = m + 1}) := by
    intro m
    have hunion :
        (Prod.mk (m + 1) ⁻¹' (palmShift ⁻¹' S) ∩
          {τ | 1 ≤ m + 1 ∧ m + 1 ≤ stageGap (τ (-1))}) =
          (Prod.mk (m + 2) ⁻¹' S ∩ {τ | 1 ≤ m + 2 ∧ m + 2 ≤ stageGap (τ (-1))}) ∪
            (shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) ∩ {τ | stageGap (τ (-1)) = m + 1}) := by
      ext τ
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union,
        palmShift_def]
      by_cases hlt : m + 1 < stageGap (τ (-1))
      · have hle : m + 2 ≤ stageGap (τ (-1)) := by omega
        have hne : stageGap (τ (-1)) ≠ m + 1 := by omega
        simp only [hlt, ↓reduceIte, Nat.le_add_left, true_and, hne, and_false, or_false]
        rw [show m + 1 + 1 = m + 2 by omega]
        exact ⟨fun ⟨h, _⟩ ↦ ⟨h, hle⟩, fun ⟨h, _⟩ ↦ ⟨h, by omega⟩⟩
      · have hnot : ¬ m + 2 ≤ stageGap (τ (-1)) := by omega
        simp only [hlt, ↓reduceIte, Nat.le_add_left, true_and, hnot, and_false, false_or]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    have hdisj : Disjoint
        (Prod.mk (m + 2) ⁻¹' S ∩ {τ | 1 ≤ m + 2 ∧ m + 2 ≤ stageGap (τ (-1))})
        (shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) ∩ {τ | stageGap (τ (-1)) = m + 1}) := by
      rw [Set.disjoint_left]
      intro τ h1 h2
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      omega
    have hmeas_b : MeasurableSet
        (shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) ∩ {τ | stageGap (τ (-1)) = m + 1}) :=
      ((hS.preimage measurable_prodMk_left).preimage measurable_shiftInt).inter (hmeas_gap (m + 1))
    rw [hunion, measure_union hdisj hmeas_b, mul_add]
  have hzero0 :
      c * μ (Prod.mk 0 ⁻¹' (palmShift ⁻¹' S) ∩ {τ | 1 ≤ 0 ∧ 0 ≤ stageGap (τ (-1))}) = 0 := by
    have hemp : (Prod.mk 0 ⁻¹' (palmShift ⁻¹' S) ∩
        {τ : ℤ → RenewalStage I E | 1 ≤ 0 ∧ 0 ≤ stageGap (τ (-1))}) = ∅ := by ext τ; simp
    rw [hemp, measure_empty, mul_zero]
  have hzero_rhs :
      c * μ (Prod.mk 0 ⁻¹' S ∩ {τ | 1 ≤ 0 ∧ 0 ≤ stageGap (τ (-1))}) = 0 := by
    have hemp : (Prod.mk 0 ⁻¹' S ∩
        {τ : ℤ → RenewalStage I E | 1 ≤ 0 ∧ 0 ≤ stageGap (τ (-1))}) = ∅ := by ext τ; simp
    rw [hemp, measure_empty, mul_zero]
  have hwrap :
      (∑' m : ℕ, c * μ (shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) ∩ {τ | stageGap (τ (-1)) = m + 1})) =
        c * μ (Prod.mk 1 ⁻¹' S ∩ {τ | 1 ≤ 1 ∧ 1 ≤ stageGap (τ (-1))}) := by
    rw [ENNReal.tsum_mul_left]
    congr 1
    have hunion : (⋃ m : ℕ,
        (shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) ∩ {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = m + 1})) =
        shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) := by
      ext τ
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h, _⟩ ↦ h,
        fun h ↦ ⟨stageGap (τ (-1)) - 1, h, by have := one_le_stageGap (τ (-1)); omega⟩⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦
        (shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) ∩
          {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = m + 1})) := by
      intro m₁ m₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro τ h1 h2
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      omega
    have hmeas_m : ∀ m : ℕ, MeasurableSet
        (shiftInt ⁻¹' (Prod.mk 1 ⁻¹' S) ∩
          {τ : ℤ → RenewalStage I E | stageGap (τ (-1)) = m + 1}) := fun m ↦
      ((hS.preimage measurable_prodMk_left).preimage measurable_shiftInt).inter
        (hmeas_gap (m + 1))
    rw [← measure_iUnion hdisj hmeas_m, hunion,
      (twoSidedStageLaw_shift_invariant hP hstat hpi hH1).measure_preimage
        (hS.preimage measurable_prodMk_left).nullMeasurableSet]
    congr 1
    ext τ
    have := one_le_stageGap (τ (-1))
    simp [this]
  dsimp only [c, μ] at hsplit_term hzero0 hzero_rhs hwrap
  rw [tsum_eq_zero_add' CompleteLattice.summable, hzero0, zero_add]
  simp_rw [hsplit_term]
  rw [tsum_add, hwrap, add_comm]
  conv_rhs =>
    rw [tsum_eq_zero_add' CompleteLattice.summable, hzero_rhs, zero_add,
      tsum_eq_zero_add' CompleteLattice.summable]

end StageGapsAndPalmMeasure

section TwoSidedRenewalAndSplicedProcess

variable {I E : Type*}

/-- Two-sided renewal times $(S_n : n \in \mathbb{Z})$ with $S_{-1} = -k$,
$S_0 = \mathrm{stageGap}(\tau(-1)) - k$, and $S_{n+1} = S_n + \mathrm{stageGap}(\tau(n))$. -/
@[expose] noncomputable def twoSidedRenewalTime (n : ℤ) (τ : ℤ → RenewalStage I E)
    (k : ℕ) : ℤ :=
  if -1 ≤ n then
    -(k : ℤ) + ∑ j ∈ Finset.Ico (-1) n, (stageGap (τ j) : ℤ)
  else
    -(k : ℤ) - ∑ j ∈ Finset.Ico n (-1), (stageGap (τ j) : ℤ)

theorem twoSidedRenewalTime_neg_one (τ : ℤ → RenewalStage I E) (k : ℕ) :
    twoSidedRenewalTime (-1) τ k = -(k : ℤ) := by
  simp [twoSidedRenewalTime]

theorem twoSidedRenewalTime_zero (τ : ℤ → RenewalStage I E) (k : ℕ) :
    twoSidedRenewalTime 0 τ k = (stageGap (τ (-1)) : ℤ) - k := by
  have hico : Finset.Ico (-1 : ℤ) 0 = {-1} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  simp only [twoSidedRenewalTime, show (-1 : ℤ) ≤ 0 by omega, ↓reduceIte, hico,
    Finset.sum_singleton]
  ring

theorem twoSidedRenewalTime_add_one (τ : ℤ → RenewalStage I E) (k : ℕ) (n : ℤ) :
    twoSidedRenewalTime (n + 1) τ k =
      twoSidedRenewalTime n τ k + (stageGap (τ n) : ℤ) := by
  by_cases hn : -1 ≤ n
  · have hn1 : -1 ≤ n + 1 := by omega
    simp only [twoSidedRenewalTime, hn, hn1, ↓reduceIte,
      ← Finset.insert_Ico_right_eq_Ico_add_one hn,
      Finset.sum_insert (Finset.right_notMem_Ico)]
    ring
  · by_cases hne : n = -2
    · subst hne
      have hico : Finset.Ico (-2 : ℤ) (-1) = {-2} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp only [twoSidedRenewalTime, show ¬ (-1 : ℤ) ≤ -2 by omega, ↓reduceIte,
        show (-2 : ℤ) + 1 = -1 by omega, le_refl, Finset.Ico_self, Finset.sum_empty, add_zero,
        hico, Finset.sum_singleton]
      ring
    · have hn1 : ¬ (-1 ≤ n + 1) := by omega
      have hlt : n < -1 := by omega
      have hnot : n ∉ Finset.Ico (n + 1) (-1) := by simp
      simp only [twoSidedRenewalTime, hn, hn1, ↓reduceIte]
      rw [← Finset.insert_Ico_add_one_left_eq_Ico hlt, Finset.sum_insert hnot]
      ring

theorem twoSidedRenewalTime_strictMono (τ : ℤ → RenewalStage I E) (k : ℕ) :
    StrictMono fun n : ℤ ↦ twoSidedRenewalTime n τ k := by
  refine strictMono_int_of_lt_succ fun n ↦ ?_
  rw [twoSidedRenewalTime_add_one]
  have := one_le_stageGap (τ n)
  omega

private theorem twoSidedRenewalTime_pos_bound (τ : ℤ → RenewalStage I E) (k : ℕ) (m : ℕ) :
    -(k : ℤ) + m ≤ twoSidedRenewalTime ((m : ℤ) - 1) τ k := by
  induction m with
  | zero => simp [twoSidedRenewalTime_neg_one]
  | succ m ih =>
    have heq : ((m + 1 : ℕ) : ℤ) - 1 = ((m : ℤ) - 1) + 1 := by push_cast; ring
    rw [heq, twoSidedRenewalTime_add_one]
    have := one_le_stageGap (τ ((m : ℤ) - 1))
    push_cast; omega

private theorem twoSidedRenewalTime_neg_bound (τ : ℤ → RenewalStage I E) (k : ℕ) (m : ℕ) :
    twoSidedRenewalTime (-1 - (m : ℤ)) τ k ≤ -(k : ℤ) - m := by
  induction m with
  | zero => simp [twoSidedRenewalTime_neg_one]
  | succ m ih =>
    have heq : -1 - (m : ℤ) = (-1 - ((m + 1 : ℕ) : ℤ)) + 1 := by push_cast; ring
    have ih' := ih
    rw [heq, twoSidedRenewalTime_add_one] at ih'
    have hgap := one_le_stageGap (τ (-1 - ((m + 1 : ℕ) : ℤ)))
    push_cast at ih' hgap ⊢
    omega

/-- Existence and uniqueness of the renewal interval `[S_n, S_{n+1})` containing any `t : ℤ`. -/
theorem existsUnique_twoSidedRenewalTime_interval (τ : ℤ → RenewalStage I E) (k : ℕ) (t : ℤ) :
    ∃! n : ℤ, twoSidedRenewalTime n τ k ≤ t ∧ t < twoSidedRenewalTime (n + 1) τ k := by
  have hunique : ∀ n m : ℤ,
      twoSidedRenewalTime n τ k ≤ t → t < twoSidedRenewalTime (n + 1) τ k →
      twoSidedRenewalTime m τ k ≤ t → t < twoSidedRenewalTime (m + 1) τ k → n = m := by
    intro n m hn1 hn2 hm1 hm2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (twoSidedRenewalTime_strictMono τ k).monotone (show n + 1 ≤ m by omega)
      omega
    · have := (twoSidedRenewalTime_strictMono τ k).monotone (show m + 1 ≤ n by omega)
      omega
  let a : ℤ := -1 - (t + k).natAbs
  let b : ℤ := ((t + k).natAbs + 1 : ℕ)
  have ha_le : twoSidedRenewalTime a τ k ≤ t := by
    have hb := twoSidedRenewalTime_neg_bound τ k (t + k).natAbs
    dsimp only [a]; omega
  have hb_gt : t < twoSidedRenewalTime b τ k := by
    have hb := twoSidedRenewalTime_pos_bound τ k ((t + k).natAbs + 2)
    have hidx : (((t + k).natAbs + 2 : ℕ) : ℤ) - 1 = b := by dsimp only [b]; push_cast; ring
    rw [hidx] at hb; omega
  have hab : a ≤ b := by
    by_contra hgt
    have := (twoSidedRenewalTime_strictMono τ k).monotone (show b ≤ a by omega)
    omega
  let S : Finset ℤ := (Finset.Icc a b).filter fun n ↦ twoSidedRenewalTime n τ k ≤ t
  have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, ha_le⟩
  let n : ℤ := S.max' ⟨a, ha_mem⟩
  have hn_mem : n ∈ S := Finset.max'_mem S ⟨a, ha_mem⟩
  have hn_icc : n ∈ Finset.Icc a b := (Finset.mem_filter.mp hn_mem).1
  have hn_le : twoSidedRenewalTime n τ k ≤ t := (Finset.mem_filter.mp hn_mem).2
  have hn_lt_b : n < b := by
    have hle := (Finset.mem_Icc.mp hn_icc).2
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · rw [heq] at hn_le; omega
  have hn1_not_mem : n + 1 ∉ S := fun h ↦ by
    have := Finset.le_max' S (n + 1) h; omega
  have hn1_gt : t < twoSidedRenewalTime (n + 1) τ k := by
    by_contra hle
    push Not at hle
    apply hn1_not_mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hle⟩
    · have := (Finset.mem_Icc.mp hn_icc).1; omega
    · omega
  exact ⟨n, ⟨hn_le, hn1_gt⟩, fun m ⟨hm1, hm2⟩ ↦ hunique m n hm1 hm2 hn_le hn1_gt⟩

theorem twoSidedRenewalTime_palmShift_lt {τ : ℤ → RenewalStage I E} {k : ℕ}
    (hk : k < stageGap (τ (-1))) (n : ℤ) :
    twoSidedRenewalTime n (palmShift (k, τ)).2 (palmShift (k, τ)).1 =
      twoSidedRenewalTime n τ k - 1 := by
  have hps : palmShift (k, τ) = (k + 1, τ) := by simp [palmShift_def, hk]
  rw [hps]
  dsimp only [twoSidedRenewalTime]
  split_ifs <;> push_cast <;> ring

theorem twoSidedRenewalTime_palmShift_eq {τ : ℤ → RenewalStage I E} {k : ℕ}
    (hk : k = stageGap (τ (-1))) (n : ℤ) :
    twoSidedRenewalTime n (palmShift (k, τ)).2 (palmShift (k, τ)).1 =
      twoSidedRenewalTime (n + 1) τ k - 1 := by
  have hps : palmShift (k, τ) = (1, shiftInt τ) := by simp [palmShift_def, hk]
  rw [hps]
  dsimp only [twoSidedRenewalTime]
  have hshift_sum : ∀ a b : ℤ,
      ∑ j ∈ Finset.Ico a b, (stageGap (shiftInt τ j) : ℤ) =
        ∑ j ∈ Finset.Ico (a + 1) (b + 1), (stageGap (τ j) : ℤ) := by
    intro a b
    calc
      ∑ j ∈ Finset.Ico a b, (stageGap (shiftInt τ j) : ℤ)
        = ∑ j ∈ Finset.Ico a b, (stageGap (τ (1 + j)) : ℤ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [shiftInt_apply, add_comm]
      _ = ∑ j ∈ Finset.Ico (a + 1) (b + 1), (stageGap (τ j) : ℤ) :=
          Finset.sum_Ico_add (fun j ↦ (stageGap (τ j) : ℤ)) a b 1
  by_cases hn : -1 ≤ n
  · have hn1 : -1 ≤ n + 1 := by omega
    simp only [hn, hn1, ↓reduceIte, hshift_sum (-1) n, show (-1 : ℤ) + 1 = 0 by omega]
    have hnot : (-1 : ℤ) ∉ Finset.Ico 0 (n + 1) := by simp
    have hsplit : ∑ j ∈ Finset.Ico (-1 : ℤ) (n + 1), (stageGap (τ j) : ℤ) =
        (stageGap (τ (-1)) : ℤ) + ∑ j ∈ Finset.Ico 0 (n + 1), (stageGap (τ j) : ℤ) := by
      rw [← Finset.insert_Ico_add_one_left_eq_Ico (show (-1 : ℤ) < n + 1 by omega),
        show (-1 : ℤ) + 1 = 0 by omega, Finset.sum_insert hnot]
    rw [hsplit, ← hk]; push_cast; ring
  · by_cases hne : n = -2
    · subst hne
      have hico : Finset.Ico (-2 : ℤ) (-1) = {-2} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp only [show ¬ (-1 : ℤ) ≤ -2 by omega, ↓reduceIte, show (-2 : ℤ) + 1 = -1 by omega,
        le_refl, Finset.Ico_self, Finset.sum_empty, add_zero, hico, Finset.sum_singleton,
        shiftInt_apply, ← hk]
      push_cast; ring
    · have hn1 : ¬ (-1 ≤ n + 1) := by omega
      simp only [hn, hn1, ↓reduceIte, hshift_sum n (-1), show (-1 : ℤ) + 1 = 0 by omega]
      have hsplit : ∑ j ∈ Finset.Ico (n + 1) 0, (stageGap (τ j) : ℤ) =
          ∑ j ∈ Finset.Ico (n + 1) (-1), (stageGap (τ j) : ℤ) + (stageGap (τ (-1)) : ℤ) := by
        rw [show (0 : ℤ) = -1 + 1 by omega,
          ← Finset.insert_Ico_right_eq_Ico_add_one (show n + 1 ≤ -1 by omega),
          Finset.sum_insert Finset.right_notMem_Ico]
        ring
      rw [hsplit, ← hk]; push_cast; ring

theorem measurable_twoSidedRenewalTime [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] (n : ℤ) :
    Measurable fun ω : ℕ × (ℤ → RenewalStage I E) ↦ twoSidedRenewalTime n ω.2 ω.1 := by
  have hk_meas : Measurable fun ω : ℕ × (ℤ → RenewalStage I E) ↦ -(ω.1 : ℤ) :=
    (measurable_from_top.comp measurable_fst).neg
  have hterm : ∀ j : ℤ,
      Measurable fun ω : ℕ × (ℤ → RenewalStage I E) ↦ (stageGap (ω.2 j) : ℤ) := fun j ↦
    measurable_from_top.comp
      (measurable_stageGap.comp ((measurable_pi_apply j).comp measurable_snd))
  simp only [twoSidedRenewalTime]
  split_ifs
  · exact hk_meas.add (Finset.measurable_sum _ fun j _ ↦ hterm j)
  · exact hk_meas.sub (Finset.measurable_sum _ fun j _ ↦ hterm j)

/-- Two-sided spliced renewal-excursion process $W = (W_t : t \in \mathbb{Z})$ on `I ⊕ E`
constructed from a Palm stage sample `ω = (k, τ)`. -/
@[expose] noncomputable def twoSidedProcess (t : ℤ)
    (ω : ℕ × (ℤ → RenewalStage I E)) : I ⊕ E := by
  classical
  let n : ℤ := Classical.choose (existsUnique_twoSidedRenewalTime_interval ω.2 ω.1 t).exists
  exact if t = twoSidedRenewalTime n ω.2 ω.1 then
    .inl (ω.2 n).1
  else
    (ω.2 n).2.2.2 (t - twoSidedRenewalTime n ω.2 ω.1 - 1).toNat

theorem twoSidedProcess_renewalTime (n : ℤ) (ω : ℕ × (ℤ → RenewalStage I E)) :
    twoSidedProcess (twoSidedRenewalTime n ω.2 ω.1) ω = .inl (ω.2 n).1 := by
  classical
  have huniq := existsUnique_twoSidedRenewalTime_interval ω.2 ω.1 (twoSidedRenewalTime n ω.2 ω.1)
  have hspec := Classical.choose_spec huniq.exists
  have heq : Classical.choose huniq.exists = n :=
    huniq.unique hspec ⟨le_rfl, twoSidedRenewalTime_strictMono ω.2 ω.1 (by omega)⟩
  change (if twoSidedRenewalTime n ω.2 ω.1 =
      twoSidedRenewalTime (Classical.choose huniq.exists) ω.2 ω.1 then
    (Sum.inl (ω.2 (Classical.choose huniq.exists)).1 : I ⊕ E)
  else _) = (Sum.inl (ω.2 n).1 : I ⊕ E)
  simp [heq]

theorem twoSidedProcess_between_renewalTime {n t : ℤ} {ω : ℕ × (ℤ → RenewalStage I E)}
    (ht1 : twoSidedRenewalTime n ω.2 ω.1 < t)
    (ht2 : t < twoSidedRenewalTime (n + 1) ω.2 ω.1) :
    twoSidedProcess t ω = (ω.2 n).2.2.2 (t - twoSidedRenewalTime n ω.2 ω.1 - 1).toNat := by
  classical
  have huniq := existsUnique_twoSidedRenewalTime_interval ω.2 ω.1 t
  have hspec := Classical.choose_spec huniq.exists
  have heq : Classical.choose huniq.exists = n := huniq.unique hspec ⟨ht1.le, ht2⟩
  change (if t = twoSidedRenewalTime (Classical.choose huniq.exists) ω.2 ω.1 then _ else
    (ω.2 (Classical.choose huniq.exists)).2.2.2
      (t - twoSidedRenewalTime (Classical.choose huniq.exists) ω.2 ω.1 - 1).toNat) = _
  simp [heq, ht1.ne']

/-- On `goodPalmSet I E`, `twoSidedProcess t ω` visits `I` if and only if `t` is a renewal time. -/
theorem twoSidedProcess_isLeft_iff {ω : ℕ × (ℤ → RenewalStage I E)}
    (hω : ω ∈ goodPalmSet I E) (t : ℤ) :
    (twoSidedProcess t ω).isLeft ↔ ∃ n : ℤ, t = twoSidedRenewalTime n ω.2 ω.1 := by
  constructor
  · intro hl
    obtain ⟨n, hn1, hn2⟩ := (existsUnique_twoSidedRenewalTime_interval ω.2 ω.1 t).exists
    rcases eq_or_lt_of_le hn1 with rfl | hlt
    · exact ⟨n, rfl⟩
    · exfalso
      rw [twoSidedProcess_between_renewalTime hlt hn2] at hl
      have hstage := hω.2.2.1 n
      rw [mem_goodStageSet_iff, mem_goodExcursionSet_iff] at hstage
      cases hgn : (ω.2 n).2.2.1 with
      | true =>
        have hgap : stageGap (ω.2 n) = 1 := by simp [stageGap_def, hgn]
        rw [twoSidedRenewalTime_add_one, hgap] at hn2
        omega
      | false =>
        have hgap : stageGap (ω.2 n) = firstHitI (ω.2 n).2.2.2 + 1 := by
          simp [stageGap_def, hgn]
        rw [twoSidedRenewalTime_add_one, hgap] at hn2
        let j : ℕ := (t - twoSidedRenewalTime n ω.2 ω.1 - 1).toNat
        have hj_lt : j < firstHitI (ω.2 n).2.2.2 := by dsimp only [j]; omega
        rcases Nat.eq_zero_or_pos j with hz | hpos
        · have hr0 := hstage.2
          change ((ω.2 n).2.2.2 j).isLeft at hl
          rw [hz] at hl
          cases h0 : (ω.2 n).2.2.2 0 <;> simp [h0] at hl hr0
        · have hr := isRight_of_lt_firstHitI hpos hj_lt
          change ((ω.2 n).2.2.2 j).isLeft at hl
          cases hk : (ω.2 n).2.2.2 j <;> simp [hk] at hl hr
  · rintro ⟨n, rfl⟩
    rw [twoSidedProcess_renewalTime]; simp

/-- Shift covariance of `twoSidedProcess` under `palmShift`. -/
theorem twoSidedProcess_palmShift {ω : ℕ × (ℤ → RenewalStage I E)}
    (hω : ω.1 ≤ stageGap (ω.2 (-1))) (t : ℤ) :
    twoSidedProcess t (palmShift ω) = twoSidedProcess (t + 1) ω := by
  obtain ⟨n, hn1, hn2⟩ :=
    (existsUnique_twoSidedRenewalTime_interval (palmShift ω).2 (palmShift ω).1 t).exists
  rcases lt_or_eq_of_le hω with hlt | heq
  · have hps : palmShift ω = (ω.1 + 1, ω.2) := by simp [palmShift_def, hlt]
    have hn_shift := twoSidedRenewalTime_palmShift_lt hlt n
    have hn1_shift := twoSidedRenewalTime_palmShift_lt hlt (n + 1)
    change twoSidedRenewalTime n (palmShift ω).2 (palmShift ω).1 = _ at hn_shift
    change twoSidedRenewalTime (n + 1) (palmShift ω).2 (palmShift ω).1 = _ at hn1_shift
    rw [hn_shift] at hn1
    rw [hn1_shift] at hn2
    rcases eq_or_lt_of_le hn1 with hteq | htlt
    · have ht0 : t = twoSidedRenewalTime n (palmShift ω).2 (palmShift ω).1 := by
        rw [hn_shift, hteq]
      have ht1 : t + 1 = twoSidedRenewalTime n ω.2 ω.1 := by omega
      have hl : twoSidedProcess t (palmShift ω) = .inl ((palmShift ω).2 n).1 := by
        rw [ht0, twoSidedProcess_renewalTime]
      have hr : twoSidedProcess (t + 1) ω = .inl (ω.2 n).1 := by
        rw [ht1, twoSidedProcess_renewalTime]
      rw [hl, hr, hps]
    · have ht1 : twoSidedRenewalTime n ω.2 ω.1 < t + 1 := by omega
      have ht2 : t + 1 < twoSidedRenewalTime (n + 1) ω.2 ω.1 := by omega
      have ht0 : twoSidedRenewalTime n (palmShift ω).2 (palmShift ω).1 < t := by
        rw [hn_shift]; exact htlt
      have ht0' : t < twoSidedRenewalTime (n + 1) (palmShift ω).2 (palmShift ω).1 := by
        rw [hn1_shift]; omega
      rw [twoSidedProcess_between_renewalTime ht0 ht0',
        twoSidedProcess_between_renewalTime ht1 ht2, hps]
      dsimp only
      have hid : (t - twoSidedRenewalTime n ω.2 (ω.1 + 1) - 1).toNat =
          (t + 1 - twoSidedRenewalTime n ω.2 ω.1 - 1).toNat := by
        have hdiff : twoSidedRenewalTime n ω.2 (ω.1 + 1) = twoSidedRenewalTime n ω.2 ω.1 - 1 := by
          have := twoSidedRenewalTime_palmShift_lt hlt n
          rwa [hps] at this
        omega
      rw [hid]
  · have hps : palmShift ω = (1, shiftInt ω.2) := by simp [palmShift_def, heq]
    have hn_shift := twoSidedRenewalTime_palmShift_eq heq n
    have hn1_shift := twoSidedRenewalTime_palmShift_eq heq (n + 1)
    change twoSidedRenewalTime n (palmShift ω).2 (palmShift ω).1 = _ at hn_shift
    change twoSidedRenewalTime (n + 1) (palmShift ω).2 (palmShift ω).1 = _ at hn1_shift
    rw [hn_shift] at hn1
    rw [hn1_shift] at hn2
    rcases eq_or_lt_of_le hn1 with hteq | htlt
    · have ht0 : t = twoSidedRenewalTime n (palmShift ω).2 (palmShift ω).1 := by
        rw [hn_shift, hteq]
      have ht1 : t + 1 = twoSidedRenewalTime (n + 1) ω.2 ω.1 := by omega
      have hl : twoSidedProcess t (palmShift ω) = .inl ((palmShift ω).2 n).1 := by
        rw [ht0, twoSidedProcess_renewalTime]
      have hr : twoSidedProcess (t + 1) ω = .inl (ω.2 (n + 1)).1 := by
        rw [ht1, twoSidedProcess_renewalTime]
      rw [hl, hr, hps]
      simp [shiftInt_apply]
    · have ht1 : twoSidedRenewalTime (n + 1) ω.2 ω.1 < t + 1 := by omega
      have ht2 : t + 1 < twoSidedRenewalTime ((n + 1) + 1) ω.2 ω.1 := by omega
      have ht0 : twoSidedRenewalTime n (palmShift ω).2 (palmShift ω).1 < t := by
        rw [hn_shift]; exact htlt
      have ht0' : t < twoSidedRenewalTime (n + 1) (palmShift ω).2 (palmShift ω).1 := by
        rw [hn1_shift]; omega
      rw [twoSidedProcess_between_renewalTime ht0 ht0',
        twoSidedProcess_between_renewalTime ht1 ht2, hps]
      dsimp only [shiftInt_apply]
      have hid : (t - twoSidedRenewalTime n (shiftInt ω.2) 1 - 1).toNat =
          (t + 1 - twoSidedRenewalTime (n + 1) ω.2 ω.1 - 1).toNat := by
        have hdiff : twoSidedRenewalTime n (shiftInt ω.2) 1 =
            twoSidedRenewalTime (n + 1) ω.2 ω.1 - 1 := by
          have := twoSidedRenewalTime_palmShift_eq heq n
          rwa [hps] at this
        omega
      rw [hid]

/-- Measurability of the two-sided spliced process `twoSidedProcess t`. -/
theorem measurable_twoSidedProcess [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSingletonClass I] [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)]
    (t : ℤ) :
    Measurable (twoSidedProcess (I := I) (E := E) t) := by
  have : Countable I := inferInstance
  have : Countable E := inferInstance
  refine measurable_to_countable fun ω₀ ↦ ?_
  let a : I ⊕ E := twoSidedProcess t ω₀
  have hfib : twoSidedProcess t ⁻¹' {a} =
      (⋃ (k : ℕ) (n : ℤ),
        ({k} : Set ℕ) ×ˢ
          ({τ : ℤ → RenewalStage I E | twoSidedRenewalTime n τ k = t} ∩
            {τ | (.inl (τ n).1 : I ⊕ E) = a})) ∪
      (⋃ (k : ℕ) (n : ℤ) (s : ℤ) (_ : s < t),
        ({k} : Set ℕ) ×ˢ
          ({τ : ℤ → RenewalStage I E | twoSidedRenewalTime n τ k = s} ∩
            {τ | t < twoSidedRenewalTime (n + 1) τ k} ∩
            {τ | (τ n).2.2.2 (t - s - 1).toNat = a})) := by
    ext ⟨k, τ⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_prod, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨n, hn1, hn2⟩ := (existsUnique_twoSidedRenewalTime_interval τ k t).exists
      rcases eq_or_lt_of_le hn1 with heq | hlt
      · left
        refine ⟨k, n, rfl, heq, ?_⟩
        have hrt := twoSidedProcess_renewalTime n (k, τ)
        dsimp only at hrt
        rw [← hrt, heq]; exact h
      · right
        refine ⟨k, n, twoSidedRenewalTime n τ k, hlt, rfl, ⟨rfl, hn2⟩, ?_⟩
        have hbt := twoSidedProcess_between_renewalTime (ω := (k, τ)) hlt hn2
        dsimp only at hbt
        rw [← hbt]; exact h
    · rintro (⟨k', n, rfl, heq, ha⟩ | ⟨k', n, s, hst, rfl, ⟨rfl, hlt⟩, ha⟩)
      · have hrt := twoSidedProcess_renewalTime n (k, τ)
        dsimp only at hrt
        rw [← heq, hrt]; exact ha
      · have hbt := twoSidedProcess_between_renewalTime (ω := (k, τ)) hst hlt
        dsimp only at hbt
        rw [hbt]; exact ha
  change MeasurableSet (twoSidedProcess t ⁻¹' {a})
  rw [hfib]
  refine (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun n ↦ ?_).union
    (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦ ?_)
  · have hrt_k : Measurable fun τ : ℤ → RenewalStage I E ↦ twoSidedRenewalTime n τ k :=
      (measurable_twoSidedRenewalTime n).comp (measurable_const.prodMk measurable_id)
    refine (measurableSet_singleton k).prod
      (((measurableSet_singleton t).preimage hrt_k).inter ?_)
    exact (measurableSet_singleton a).preimage
      ((measurable_of_countable (Sum.inl : I → I ⊕ E)).comp
        (measurable_fst.comp (measurable_pi_apply n)))
  · have hrt_k : Measurable fun τ : ℤ → RenewalStage I E ↦ twoSidedRenewalTime n τ k :=
      (measurable_twoSidedRenewalTime n).comp (measurable_const.prodMk measurable_id)
    have hrt_k1 : Measurable fun τ : ℤ → RenewalStage I E ↦ twoSidedRenewalTime (n + 1) τ k :=
      (measurable_twoSidedRenewalTime (n + 1)).comp (measurable_const.prodMk measurable_id)
    have h1 : MeasurableSet {τ : ℤ → RenewalStage I E | twoSidedRenewalTime n τ k = s} :=
      (measurableSet_singleton s).preimage hrt_k
    have h2 : MeasurableSet {τ : ℤ → RenewalStage I E | t < twoSidedRenewalTime (n + 1) τ k} :=
      (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi t)).preimage hrt_k1
    have h3 : MeasurableSet
        {τ : ℤ → RenewalStage I E | (τ n).2.2.2 (t - s - 1).toNat = a} := by
      have hcomp : Measurable fun τ : ℤ → RenewalStage I E ↦ (τ n).2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply n)))
      exact (measurableSet_singleton a).preimage
        ((measurable_pi_apply (t - s - 1).toNat).comp hcomp)
    exact (measurableSet_singleton k).prod ((h1.inter h2).inter h3)

end TwoSidedRenewalAndSplicedProcess

end Papers.arxiv_2402_14019
