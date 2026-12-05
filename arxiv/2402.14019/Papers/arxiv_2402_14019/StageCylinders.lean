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

public import Papers.arxiv_2402_14019.PathCylinders

/-!
# Renewal-Stage Cylinders and Sample-Space Regularity

Cylinder probability identities for the renewal-stage Markov chain
$(Y_n, Y_{n+1}, G_n, Z^n)_{n \ge 0}$, almost-sure finiteness of all excursion hitting times
on `ReconstructionSample I E`, and path product factorization lemmas supporting Theorem 4.1 of
Pierre Collet and Servet Martínez, *"Maxentropy completion and properties of
some partially defined Stationary Markov chains"* (`arXiv:2402.14019`).

## Main declarations

* `Papers.arxiv_2402_14019.stageStepMeasure_apply_dirac`,
  `Papers.arxiv_2402_14019.stageMarkov_cylinder_prod`: cylinder factorization for the renewal
  stage Markov chain.
* `Papers.arxiv_2402_14019.goodExcursionSet`, `Papers.arxiv_2402_14019.goodStageSet`,
  `Papers.arxiv_2402_14019.goodSampleSet`,
  `Papers.arxiv_2402_14019.reconstructedSampleLaw_goodSampleSet_compl`: almost-sure excursion
  termination across all renewal stages.
* `Papers.arxiv_2402_14019.reconstructedProcess_isLeft_iff_exists_renewalTime`: characterization
  of visible visit times of the spliced process $W$ on `goodSampleSet I E`.

## Source correspondence

* Section 4.2, proof of Theorem 4.1 (`\label{thmreg}`, lines 1523–1632).
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section StageCylinderLemmas

variable {I E : Type*}

/-- Rectangle cylinder probability under `stageStepMeasure hP pi i`. -/
theorem stageStepMeasure_apply_dirac [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a) (i j : I)
    {B : Set Bool} (hB : MeasurableSet B) {Z : Set (ℕ → I ⊕ E)} (hZ : MeasurableSet Z) :
    stageStepMeasure hP pi i
      {τ : RenewalStage I E | τ.1 = i ∧ τ.2.1 = j ∧ τ.2.2.1 ∈ B ∧ τ.2.2.2 ∈ Z} =
      ENNReal.ofReal (inducedVisibleMatrix P pi i j) *
        bernoulliMeasure (switchingProb P pi i j) B * excursionLawFrom hP i Z := by
  have hset : {τ : RenewalStage I E | τ.1 = i ∧ τ.2.1 = j ∧ τ.2.2.1 ∈ B ∧ τ.2.2.2 ∈ Z} =
      ({i} : Set I) ×ˢ (({j} : Set I) ×ˢ (B ×ˢ Z)) := by
    ext τ; simp
  rw [hset, stageStepMeasure_def,
    Measure.sum_apply _ ((measurableSet_singleton i).prod
      ((measurableSet_singleton j).prod (hB.prod hZ))),
    tsum_fintype, Finset.sum_eq_single j]
  · have := bernoulliMeasure_isProbability
      (switchingProb_nonneg hP.1 (fun a ↦ (hpi a).le) i j)
      (switchingProb_le_one hP.1 (fun a ↦ (hpi a).le) i j)
    have := excursionLawFrom_isProbability hP i
    simp only [smul_apply, Measure.prod_prod, Measure.dirac_apply_of_mem (Set.mem_singleton _),
      smul_eq_mul, one_mul, mul_assoc]
  · intro j' _ hj'j
    have := bernoulliMeasure_isProbability
      (switchingProb_nonneg hP.1 (fun a ↦ (hpi a).le) i j')
      (switchingProb_le_one hP.1 (fun a ↦ (hpi a).le) i j')
    have := excursionLawFrom_isProbability hP i
    simp [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton j), hj'j]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem stageStepMeasure_ae_hitsI [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (i : I) :
    stageStepMeasure hP pi i
      {τ : RenewalStage I E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (τ.2.2.2 k).isLeft} = 0 := by
  have hleft : ∀ k : ℕ, MeasurableSet {z : ℕ → I ⊕ E | (z k).isLeft} := by
    intro k
    have hp : ((fun z : ℕ → I ⊕ E ↦ (z k).isLeft) ⁻¹' {true}) = {z | (z k).isLeft} := by
      ext z; simp
    rw [← hp]
    exact (measurableSet_singleton true).preimage
      ((measurable_of_countable Sum.isLeft).comp (measurable_pi_apply k))
  have hbad_meas : MeasurableSet {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} := by
    have heq : {z : ℕ → I ⊕ E | ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} =
        ⋃ (k : ℕ) (_ : 1 ≤ k), {z | (z k).isLeft} := by
      ext z; simp
    exact (heq ▸ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hleft k).compl
  have hprod_set : {τ : RenewalStage I E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (τ.2.2.2 k).isLeft} =
      (Set.univ : Set I) ×ˢ ((Set.univ : Set I) ×ˢ ((Set.univ : Set Bool) ×ˢ
        {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft})) := by
    ext τ; simp
  rw [hprod_set, stageStepMeasure_def,
    Measure.sum_apply _ (MeasurableSet.univ.prod
      (MeasurableSet.univ.prod (MeasurableSet.univ.prod hbad_meas))),
    tsum_fintype]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have := bernoulliMeasure_isProbability
    (switchingProb_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i j)
    (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) i j)
  have := excursionLawFrom_isProbability hP i
  have hnull : excursionLawFrom hP i {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} = 0 := by
    rw [excursionLawFrom_def]
    exact chainPathLaw_ae_hitsI hP hpi hH1
      (entranceOrDefaultDist_nonneg hP.1 i) (entranceOrDefaultDist_sum_eq_one P i)
  simp only [smul_apply, Measure.prod_prod, hnull, mul_zero, smul_zero]

private theorem stageStepMeasure_ae_inr_zero [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (i : I) :
    stageStepMeasure hP pi i {τ : RenewalStage I E | (τ.2.2.2 0).isLeft} = 0 := by
  have hmu_nonneg : ∀ a : I ⊕ E, 0 ≤ Sum.elim (fun _ : I ↦ (0 : ℝ)) (entranceOrDefaultDist P i) a :=
    fun a ↦ by
      cases a with
      | inl _ => exact le_rfl
      | inr d => exact entranceOrDefaultDist_nonneg hP.1 i d
  have hbad_meas : MeasurableSet {z : ℕ → I ⊕ E | (z 0).isLeft} := by
    have hp : ((fun z : ℕ → I ⊕ E ↦ (z 0).isLeft) ⁻¹' {true}) = {z | (z 0).isLeft} := by
      ext z; simp
    rw [← hp]
    exact (measurableSet_singleton true).preimage
      ((measurable_of_countable Sum.isLeft).comp (measurable_pi_apply 0))
  have hprod_set : {τ : RenewalStage I E | (τ.2.2.2 0).isLeft} =
      (Set.univ : Set I) ×ˢ ((Set.univ : Set I) ×ˢ ((Set.univ : Set Bool) ×ˢ
        {z : ℕ → I ⊕ E | (z 0).isLeft})) := by
    ext τ; simp
  rw [hprod_set, stageStepMeasure_def,
    Measure.sum_apply _ (MeasurableSet.univ.prod
      (MeasurableSet.univ.prod (MeasurableSet.univ.prod hbad_meas))),
    tsum_fintype]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have := bernoulliMeasure_isProbability
    (switchingProb_nonneg hP.1 (fun a ↦ (hpi.1 a).le) i j)
    (switchingProb_le_one hP.1 (fun a ↦ (hpi.1 a).le) i j)
  have := excursionLawFrom_isProbability hP i
  have hnull : excursionLawFrom hP i {z : ℕ → I ⊕ E | (z 0).isLeft} = 0 := by
    have hunion : {z : ℕ → I ⊕ E | (z 0).isLeft} = ⋃ k : I, {z : ℕ → I ⊕ E | z 0 = .inl k} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      cases hz0 : z 0 <;> simp
    rw [hunion]
    refine measure_iUnion_null fun k ↦ ?_
    have h0 : chainPathLaw hP (Sum.elim 0 (entranceOrDefaultDist P i))
        {z | ∀ k_1 : Fin (0 + 1), z k_1.1 = .inl k} =
        ENNReal.ofReal (Sum.elim (fun _ : I ↦ (0 : ℝ)) (entranceOrDefaultDist P i) (.inl k) *
          ∏ k_1 : Fin 0, P (.inl k) (.inl k)) :=
      chainPathLaw_prefix_singleton hP hmu_nonneg 0 (fun _ ↦ .inl k)
    have hset : {z : ℕ → I ⊕ E | z 0 = .inl k} =
        {z : ℕ → I ⊕ E | ∀ k_1 : Fin (0 + 1), z k_1.1 = .inl k} := by
      ext z; simp
    rw [excursionLawFrom_def, hset]
    simpa [Sum.elim_inl] using h0
  simp only [smul_apply, Measure.prod_prod, hnull, mul_zero, smul_zero]

/-- Almost-sure invariance of a null stage event under the stage Markov chain. -/
theorem stageMarkov_ae_event [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a)
    [IsMarkovKernel (stageKernel hP pi)]
    {S : Set (RenewalStage I E)} (hS : MeasurableSet S)
    (hS0 : ∀ i : I, stageStepMeasure hP pi i S = 0) :
    TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
      {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, σ n ∉ S} = 0 := by
  have hinit_p := initStageMeasure_isProbability hP hpi
  have hunion : {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, σ n ∉ S} =
      ⋃ n : ℕ, {σ : ℕ → RenewalStage I E | σ n ∈ S} := by
    ext σ; simp
  rw [hunion]
  refine measure_iUnion_null fun n ↦ ?_
  have hpre : ((fun σ : ℕ → RenewalStage I E ↦ σ n) ⁻¹' S) = {σ | σ n ∈ S} := rfl
  rw [← hpre, ← Measure.map_apply (measurable_pi_apply n) hS]
  induction n with
  | zero =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_zero, initStageMeasure_def,
      Measure.sum_apply _ hS, tsum_fintype]
    simp [hS0]
  | succ n _ =>
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ,
      Measure.bind_apply hS (Kernel.measurable _).aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun τ ↦ ?_)
    simp [stageKernel_def, Kernel.comap_apply, Kernel.ofFunOfCountable, hS0]

/-- Finite-cylinder product factorization for the renewal-stage Markov chain. -/
theorem stageMarkov_cylinder_prod [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : ∀ a, 0 < pi a)
    [IsMarkovKernel (stageKernel hP pi)]
    (m : ℕ) (i : Fin (m + 1) → I) (E_set : Fin (m + 1) → Set (RenewalStage I E))
    (hE_meas : ∀ r : Fin (m + 1), MeasurableSet (E_set r))
    (hE_fst : ∀ (r : Fin (m + 1)) (τ : RenewalStage I E), τ ∈ E_set r → τ.1 = i r)
    (hE_snd : ∀ (r : Fin m) (τ : RenewalStage I E), τ ∈ E_set r.castSucc → τ.2.1 = i r.succ) :
    TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
      {σ : ℕ → RenewalStage I E | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r} =
      ENNReal.ofReal (piHatI pi (i 0)) *
        ∏ r : Fin (m + 1), stageStepMeasure hP pi (i r) (E_set r) := by
  have hinit_p := initStageMeasure_isProbability hP hpi
  induction m with
  | zero =>
    have hpre : ((fun σ : ℕ → RenewalStage I E ↦ σ 0) ⁻¹' E_set 0) =
        {σ : ℕ → RenewalStage I E | ∀ r : Fin 1, σ r.1 ∈ E_set r} := by
      ext σ; simp [Fin.forall_fin_one]
    rw [← hpre, ← Measure.map_apply (measurable_pi_apply 0) (hE_meas 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero, initStageMeasure_def,
      Measure.sum_apply _ (hE_meas 0), tsum_fintype, Finset.sum_eq_single (i 0)]
    · simp
    · intro i' _ hi'
      have hzero : stageStepMeasure hP pi i' (E_set 0) = 0 := by
        rw [stageStepMeasure_def, Measure.sum_apply _ (hE_meas 0), tsum_fintype]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hsub2 : E_set 0 ⊆
            (({i'} : Set I)ᶜ ×ˢ ((Set.univ : Set I) ×ˢ
              ((Set.univ : Set Bool) ×ˢ (Set.univ : Set (ℕ → I ⊕ E))))) := by
          intro τ hτ
          simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
            and_true]
          exact fun hmem ↦ hi' (hmem.symm.trans (hE_fst 0 τ hτ))
        have hzero_p : ((Measure.dirac i').prod ((Measure.dirac j).prod
            ((bernoulliMeasure (switchingProb P pi i' j)).prod (excursionLawFrom hP i'))))
            (E_set 0) = 0 := by
          refine measure_mono_null hsub2 ?_
          have := bernoulliMeasure_isProbability
            (switchingProb_nonneg hP.1 (fun a ↦ (hpi a).le) i' j)
            (switchingProb_le_one hP.1 (fun a ↦ (hpi a).le) i' j)
          have := excursionLawFrom_isProbability hP i'
          have hdir : Measure.dirac i' ({i'} : Set I)ᶜ = 0 := by simp
          rw [Measure.prod_prod, hdir, zero_mul]
        simp only [smul_apply, hzero_p, smul_zero]
      simp only [smul_apply, hzero, smul_zero]
    · intro hi0
      exact absurd (Finset.mem_univ (i 0)) hi0
  | succ m ih =>
    let B_prev : Set (Fin (m + 1) → RenewalStage I E) :=
      {u | ∀ r : Fin (m + 1), u r ∈ E_set r.castSucc}
    have hB_meas : MeasurableSet B_prev := by
      have heq : B_prev = ⋂ r : Fin (m + 1), (fun u : Fin (m + 1) → RenewalStage I E ↦ u r) ⁻¹'
          E_set r.castSucc := by
        ext u; simp [B_prev]
      rw [heq]
      exact MeasurableSet.iInter fun r ↦ (hE_meas r.castSucc).preimage (measurable_pi_apply r)
    have hpre : ((fun σ : ℕ → RenewalStage I E ↦
        ((fun r : Fin (m + 1) ↦ σ r.1), σ (m + 1))) ⁻¹' (B_prev ×ˢ E_set (Fin.last (m + 1)))) =
        {σ : ℕ → RenewalStage I E | ∀ r : Fin (m + 2), σ r.1 ∈ E_set r} := by
      ext σ
      simp only [Set.mem_preimage, Set.mem_prod, B_prev, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ r
        refine Fin.lastCases ?_ (fun q ↦ h1 q) r
        exact h2
      · intro h
        exact ⟨fun q ↦ h q.castSucc, h (Fin.last (m + 1))⟩
    have hmeas_pair : Measurable fun σ : ℕ → RenewalStage I E ↦
        ((fun r : Fin (m + 1) ↦ σ r.1), σ (m + 1)) :=
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1).prodMk (measurable_pi_apply (m + 1))
    rw [← hpre, ← Measure.map_apply hmeas_pair (hB_meas.prod (hE_meas (Fin.last (m + 1)))),
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
      Measure.compProd_apply_prod hB_meas (hE_meas (Fin.last (m + 1)))]
    have hconst : ∀ u ∈ B_prev,
        ((stageKernel hP pi).comap (fun u : Fin (m + 1) → RenewalStage I E ↦ u (Fin.last m))
          (measurable_pi_apply (Fin.last m))) u (E_set (Fin.last (m + 1))) =
          stageStepMeasure hP pi (i (Fin.last (m + 1))) (E_set (Fin.last (m + 1))) := by
      intro u hu
      have hlast_mem : u (Fin.last m) ∈ E_set (Fin.last m).castSucc := hu (Fin.last m)
      have hsnd := hE_snd (Fin.last m) (u (Fin.last m)) hlast_mem
      have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      simp only [Kernel.comap_apply, stageKernel_def, Kernel.ofFunOfCountable, Kernel.coe_mk,
        hsnd, hlast_eq]
    rw [setLIntegral_congr_fun hB_meas (fun u hu ↦ hconst u hu),
      MeasureTheory.setLIntegral_const]
    have hmap_prev : ((TauCeti.Probability.markovChainLaw (initStageMeasure hP pi)
        (stageKernel hP pi)).map fun σ (r : Fin (m + 1)) ↦ σ r.1) B_prev =
        TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
          {σ | ∀ r : Fin (m + 1), σ r.1 ∈ E_set r.castSucc} := by
      rw [Measure.map_apply (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1) hB_meas]
      rfl
    rw [hmap_prev, ih (fun r ↦ i r.castSucc) (fun r ↦ E_set r.castSucc)
      (fun r ↦ hE_meas r.castSucc) (fun r τ hτ ↦ hE_fst r.castSucc τ hτ)
      (fun r τ hτ ↦ hE_snd r.castSucc τ hτ)]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_zero]
    ring

end StageCylinderLemmas

section ExcursionPrefixAndSampleLemmas

variable {I E : Type*}

/-- Trajectories starting in `E` that visit `I` at some time `k ≥ 1`. -/
@[expose] def goodExcursionSet (I E : Type*) : Set (ℕ → I ⊕ E) :=
  {z | (∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft) ∧ (z 0).isRight}

theorem goodExcursionSet_def (I E : Type*) :
    goodExcursionSet I E = {z | (∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft) ∧ (z 0).isRight} := rfl

@[simp]
theorem mem_goodExcursionSet_iff {I E : Type*} (z : ℕ → I ⊕ E) :
    z ∈ goodExcursionSet I E ↔ (∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft) ∧ (z 0).isRight := Iff.rfl

/-- Stages whose labyrinth excursion starts in `E` and eventually returns to `I`. -/
@[expose] def goodStageSet (I E : Type*) : Set (RenewalStage I E) :=
  {τ | τ.2.2.2 ∈ goodExcursionSet I E}

theorem goodStageSet_def (I E : Type*) :
    goodStageSet I E = {τ | τ.2.2.2 ∈ goodExcursionSet I E} := rfl

@[simp]
theorem mem_goodStageSet_iff {I E : Type*} (τ : RenewalStage I E) :
    τ ∈ goodStageSet I E ↔ τ.2.2.2 ∈ goodExcursionSet I E := Iff.rfl

/-- Full-measure sample paths in `ReconstructionSample I E` on which all excursions terminate. -/
@[expose] def goodSampleSet (I E : Type*) : Set (ReconstructionSample I E) :=
  {ω | ω.1 ∈ goodExcursionSet I E ∧ ∀ n : ℕ, ω.2 n ∈ goodStageSet I E}

theorem goodSampleSet_def (I E : Type*) :
    goodSampleSet I E = {ω | ω.1 ∈ goodExcursionSet I E ∧ ∀ n : ℕ, ω.2 n ∈ goodStageSet I E} :=
  rfl

@[simp]
theorem mem_goodSampleSet_iff {I E : Type*} (ω : ReconstructionSample I E) :
    ω ∈ goodSampleSet I E ↔ ω.1 ∈ goodExcursionSet I E ∧ ∀ n : ℕ, ω.2 n ∈ goodStageSet I E :=
  Iff.rfl

theorem measurableSet_goodExcursionSet [Finite I] [Finite E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] :
    MeasurableSet (goodExcursionSet I E) := by
  have hleft : ∀ k : ℕ, MeasurableSet {z : ℕ → I ⊕ E | (z k).isLeft} := by
    intro k
    have hp : ((fun z : ℕ → I ⊕ E ↦ (z k).isLeft) ⁻¹' {true}) = {z | (z k).isLeft} := by
      ext z; simp
    rw [← hp]
    exact (measurableSet_singleton true).preimage
      ((measurable_of_countable Sum.isLeft).comp (measurable_pi_apply k))
  have hright0 : MeasurableSet {z : ℕ → I ⊕ E | (z 0).isRight} := by
    have hp : ((fun z : ℕ → I ⊕ E ↦ (z 0).isRight) ⁻¹' {true}) = {z | (z 0).isRight} := by
      ext z; simp
    rw [← hp]
    exact (measurableSet_singleton true).preimage
      ((measurable_of_countable Sum.isRight).comp (measurable_pi_apply 0))
  have hex : MeasurableSet {z : ℕ → I ⊕ E | ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} := by
    have heq : {z : ℕ → I ⊕ E | ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} =
        ⋃ (k : ℕ) (_ : 1 ≤ k), {z | (z k).isLeft} := by
      ext z; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hleft k
  exact hex.inter hright0

theorem measurableSet_goodStageSet [Finite I] [Finite E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] :
    MeasurableSet (goodStageSet I E) :=
  measurableSet_goodExcursionSet.preimage
    (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem chainPathLaw_goodExcursionSet_compl [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    {muE : E → ℝ} (hmu0 : ∀ d, 0 ≤ muE d) (hmu1 : ∑ d : E, muE d = 1) :
    chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE) (goodExcursionSet I E)ᶜ = 0 := by
  have hmu_nonneg : ∀ a : I ⊕ E, 0 ≤ Sum.elim (fun _ : I ↦ (0 : ℝ)) muE a := fun a ↦ by
    cases a with
    | inl _ => exact le_rfl
    | inr d => exact hmu0 d
  have hsub : (goodExcursionSet I E)ᶜ ⊆
      {z : ℕ → I ⊕ E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (z k).isLeft} ∪
        ⋃ k : I, {z : ℕ → I ⊕ E | z 0 = .inl k} := by
    intro z hz
    simp only [goodExcursionSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or,
      Set.mem_union, Set.mem_iUnion] at hz ⊢
    rcases hz with hno | hnotr
    · exact Or.inl hno
    · refine Or.inr ?_
      cases hz0 : z 0 with
      | inl k => exact ⟨k, rfl⟩
      | inr d => simp [hz0] at hnotr
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact chainPathLaw_ae_hitsI hP hpi hH1 hmu0 hmu1
  · refine measure_iUnion_null fun k ↦ ?_
    have h0 := chainPathLaw_prefix_singleton hP hmu_nonneg 0 (fun _ ↦ .inl k)
    have hset : {z : ℕ → I ⊕ E | z 0 = .inl k} =
        {z : ℕ → I ⊕ E | ∀ r : Fin (0 + 1), z r.1 = .inl k} := by
      ext z; simp
    rw [hset]
    simpa [Sum.elim_inl] using h0

theorem chainPathLaw_firstHitI_from_inr [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    {muE : E → ℝ} (hmu0 : ∀ d, 0 ≤ muE d)
    (M : ℕ) (d : Fin (M + 1) → E) :
    chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
      (goodExcursionSet I E ∩
        {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) =
      ENNReal.ofReal (muE (d 0) * (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) *
        piMassI pi) := by
  let extPath : I → Fin (M + 2) → I ⊕ E := fun i ↦
    Fin.snoc (fun k : Fin (M + 1) ↦ (Sum.inr (d k) : I ⊕ E)) (.inl i)
  have hunion : (goodExcursionSet I E ∩
        {z | firstHitI z = M + 1 ∧ ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) =
      ⋃ i : I, {z : ℕ → I ⊕ E | ∀ r : Fin (M + 2), z r.1 = extPath i r} := by
    ext z
    simp only [goodExcursionSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨hex, _⟩, hm, hr⟩
      have hf : firstHitI z = Nat.find hex := by
        classical
        rw [firstHitI_def]
        exact dite_eq_left_of_eq_true (eq_true hex)
      have hl : (z (M + 1)).isLeft := by
        rw [← hm, hf]
        exact (Nat.find_spec hex).2
      cases hzm : z (M + 1) with
      | inl i =>
        refine ⟨i, fun r ↦ ?_⟩
        refine Fin.lastCases ?_ (fun q ↦ ?_) r
        · simp only [Fin.val_last, extPath, Fin.snoc_last]
          exact hzm
        · simp only [Fin.val_castSucc, extPath, Fin.snoc_castSucc]
          exact hr q
      | inr e => simp [hzm] at hl
    · rintro ⟨i, hp⟩
      have hz0 : z 0 = .inr (d 0) := by
        have h := hp 0
        simpa [extPath] using h
      have hzm : z (M + 1) = .inl i := by
        have h := hp (Fin.last (M + 1))
        simpa [extPath, Fin.snoc_last] using h
      have hr : ∀ k : Fin (M + 1), z k.1 = .inr (d k) := fun k ↦ by
        have h := hp k.castSucc
        simpa [extPath, Fin.snoc_castSucc] using h
      refine ⟨⟨⟨M + 1, by omega, by simp [hzm]⟩, by simp [hz0]⟩, ?_, hr⟩
      refine firstHitI_eq_of_isLeft (by omega) (fun j hj1 hjm ↦ ?_) (by simp [hzm])
      have hzk := hr ⟨j, hjm⟩
      rw [hzk]; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun i : I ↦
      {z : ℕ → I ⊕ E | ∀ r : Fin (M + 2), z r.1 = extPath i r}) := by
    intro i₁ i₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    have h1 := hz₁ (Fin.last (M + 1)); rw [hz₂ (Fin.last (M + 1))] at h1
    simp only [extPath, Fin.snoc_last] at h1
    exact Sum.inl.inj h1.symm
  have hmeas : ∀ i : I, MeasurableSet
      {z : ℕ → I ⊕ E | ∀ r : Fin (M + 2), z r.1 = extPath i r} := by
    intro i
    have hpre : ((fun (z : ℕ → I ⊕ E) (r : Fin (M + 2)) ↦ z r.1) ⁻¹' {extPath i}) =
        {z : ℕ → I ⊕ E | ∀ r : Fin (M + 2), z r.1 = extPath i r} := by
      ext z; simp [funext_iff]
    rw [← hpre]
    exact (measurableSet_singleton _).preimage (by fun_prop)
  rw [hunion, measure_iUnion hdisj hmeas, tsum_fintype]
  have hterm : ∀ i : I,
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z | ∀ r : Fin (M + 2), z r.1 = extPath i r} =
        ENNReal.ofReal (muE (d 0) * (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) *
          pi (.inl i)) := by
    intro i
    rw [chainPathLaw_prefix_singleton hP
      (fun a ↦ Sum.casesOn a (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) hmu0)]
    congr 1
    have hp0 : extPath i 0 = .inr (d 0) := by
      change extPath i (0 : Fin (M + 1)).castSucc = .inr (d 0)
      simp [extPath]
    rw [hp0, Sum.elim_inr, Fin.prod_univ_castSucc]
    have hlast : P (extPath i (Fin.last M).castSucc) (extPath i (Fin.last M).succ) =
        pi (.inl i) := by
      have ha : extPath i (Fin.last M).castSucc = .inr (d (Fin.last M)) := by
        simp [extPath, Fin.snoc_castSucc]
      have hb : extPath i (Fin.last M).succ = .inl i := by
        have hs : (Fin.last M).succ = Fin.last (M + 1) := Fin.succ_last M
        rw [hs]; simp [extPath, Fin.snoc_last]
      rw [ha, hb, hH1]
    have hinit : ∀ k : Fin M,
        P (extPath i k.castSucc.castSucc) (extPath i k.castSucc.succ) =
          blockEE P (d k.castSucc) (d k.succ) := fun k ↦ by
      have ha : extPath i k.castSucc.castSucc = .inr (d k.castSucc) := by
        simp [extPath, Fin.snoc_castSucc]
      have hb : extPath i k.castSucc.succ = .inr (d k.succ) :=
        Fin.snoc_castSucc (α := fun _ ↦ I ⊕ E) (.inl i) (fun q ↦ Sum.inr (d q)) k.succ
      rw [ha, hb, blockEE_apply]
    rw [hlast]
    simp_rw [hinit]
    ring
  simp_rw [hterm]
  have hnn : ∀ i ∈ (Finset.univ : Finset I),
      0 ≤ muE (d 0) * (∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) * pi (.inl i) :=
    fun i _ ↦ mul_nonneg (mul_nonneg (hmu0 (d 0))
      (Finset.prod_nonneg fun k _ ↦ hP.1 _ _)) (hpi.1 _).le
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum, ← piMassI_def]

theorem chainPathLaw_inr_prefix_eq [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace (I ⊕ E)]
    [MeasurableSingletonClass (I ⊕ E)] [Nonempty I]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi)
    {muE : E → ℝ} (hmu0 : ∀ d, 0 ≤ muE d) (hmu1 : ∑ d : E, muE d = 1)
    (M : ℕ) (d : Fin (M + 1) → E) :
    chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
      (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) =
      ENNReal.ofReal (muE (d 0) * ∏ k : Fin M, blockEE P (d k.castSucc) (d k.succ)) := by
  have hnull := chainPathLaw_goodExcursionSet_compl hP hpi hH1 hmu0 hmu1
  have hcongr : chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
      (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) =
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
        {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    have hsub : {z : ℕ → I ⊕ E | ∀ k : Fin (M + 1), z k.1 = .inr (d k)} ⊆
        (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) ∪
          (goodExcursionSet I E)ᶜ := by
      intro z hz
      by_cases hg : z ∈ goodExcursionSet I E
      · exact Or.inl ⟨hg, hz⟩
      · exact Or.inr hg
    calc
      chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
          {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}
        ≤ chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
            ((goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) ∪
              (goodExcursionSet I E)ᶜ) := measure_mono hsub
      _ ≤ chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
            (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) +
            chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE) (goodExcursionSet I E)ᶜ :=
          measure_union_le _ _
      _ = chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) muE)
            (goodExcursionSet I E ∩ {z | ∀ k : Fin (M + 1), z k.1 = .inr (d k)}) := by
          rw [hnull, add_zero]
  rw [hcongr, chainPathLaw_prefix_singleton hP
    (fun a ↦ Sum.casesOn a (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) hmu0)]
  rfl

theorem sum_blockIE_mul_entranceOrDefaultDist [Fintype E] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : ∀ a b, 0 ≤ P a b) (i : I) (d : E) :
    (∑ e : E, blockIE P i e) * entranceOrDefaultDist P i d = blockIE P i d := by
  classical
  rw [entranceOrDefaultDist_def]
  split_ifs with hpos
  · rw [labyrinthEntranceDist_apply]
    exact mul_div_cancel₀ _ hpos.ne'
  all_goals
    have h0 : ∑ e : E, blockIE P i e = 0 :=
      le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun e _ ↦ hP (.inl i) (.inr e))
    have hd0 : blockIE P i d = 0 :=
      le_antisymm (h0 ▸ Finset.single_le_sum (fun e _ ↦ hP (.inl i) (.inr e))
        (Finset.mem_univ d)) (hP (.inl i) (.inr d))
    rw [h0, hd0]
    norm_num

theorem sum_piHatE_mul_blockEE [Fintype E] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} {pi : I ⊕ E → ℝ}
    (hpi : ∀ a, 0 < pi a) (hH2 : SatisfiesH2 P pi) (d : E) :
    ∑ d₀ : E, piHatE pi d₀ * blockEE P d₀ d = pi (.inr d) := by
  have hE_pos : 0 < piMassE pi := piMassE_pos hpi
  simp only [piHatE_apply, blockEE_apply]
  have hfactor : ∑ d₀ : E, (piMassE pi)⁻¹ * pi (.inr d₀) * P (.inr d₀) (.inr d) =
      (piMassE pi)⁻¹ * ∑ d₀ : E, pi (.inr d₀) * P (.inr d₀) (.inr d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₀ _ ↦ by ring
  rw [hfactor, hH2 d]
  exact inv_mul_cancel_left₀ hE_pos.ne' _

theorem stageStepMeasure_goodStageSet_compl [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) (i : I) :
    stageStepMeasure hP pi i (goodStageSet I E)ᶜ = 0 := by
  have hsub : (goodStageSet I E)ᶜ ⊆
      {τ : RenewalStage I E | ¬ ∃ k : ℕ, 1 ≤ k ∧ (τ.2.2.2 k).isLeft} ∪
        {τ : RenewalStage I E | (τ.2.2.2 0).isLeft} := by
    intro τ hτ
    simp only [goodStageSet, goodExcursionSet, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_and_or, Set.mem_union] at hτ ⊢
    rcases hτ with hno | hnotr
    · exact Or.inl hno
    · refine Or.inr ?_
      cases hz0 : τ.2.2.2 0 <;> simp [hz0] at hnotr ⊢
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · exact stageStepMeasure_ae_hitsI hP hpi hH1 i
  · exact stageStepMeasure_ae_inr_zero hP hpi i

theorem reconstructedSampleLaw_goodSampleSet_compl [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi) (hH1 : SatisfiesH1 P pi) :
    reconstructedSampleLaw hP hpi.1 (goodSampleSet I E)ᶜ = 0 := by
  have := stageKernel_isMarkov hP hpi.1
  have := initialExcursionLaw_isProbability hP hpi.1
  have := initStageMeasure_isProbability hP hpi.1
  have hsub : (goodSampleSet I E)ᶜ ⊆
      ((goodExcursionSet I E)ᶜ ×ˢ (Set.univ : Set (ℕ → RenewalStage I E))) ∪
        ((Set.univ : Set (ℕ → I ⊕ E)) ×ˢ
          {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, σ n ∉ (goodStageSet I E)ᶜ}) := by
    intro ω hω
    simp only [goodSampleSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or,
      Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_not] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [reconstructedSampleLaw_def, Measure.prod_prod]
    have h1 : initialExcursionLaw hP pi (goodExcursionSet I E)ᶜ = 0 := by
      rw [initialExcursionLaw_def]
      have hpos := piHatE_isPositiveDist hpi.1
      exact chainPathLaw_goodExcursionSet_compl hP hpi hH1
        (fun d ↦ (hpos.1 d).le) hpos.2
    simp [h1]
  · rw [reconstructedSampleLaw_def, Measure.prod_prod, measure_univ, one_mul]
    exact stageMarkov_ae_event hP hpi.1 measurableSet_goodStageSet.compl
      (stageStepMeasure_goodStageSet_compl hP hpi hH1)

theorem reconstructedProcess_isLeft_iff_exists_renewalTime
    {ω : ReconstructionSample I E} (hω : ω ∈ goodSampleSet I E) (t : ℕ) :
    (reconstructedProcess t ω).isLeft ↔ ∃ n : ℕ, t = renewalTime n ω.1 ω.2 := by
  constructor
  · intro hl
    by_cases hlt0 : t < renewalTime 0 ω.1 ω.2
    · rw [reconstructedProcess_lt_renewalTime_zero hlt0] at hl
      have h1 : 1 ≤ t + 1 := by omega
      have hlt1 : t + 1 < firstHitI ω.1 := by
        rw [renewalTime_zero] at hlt0
        have := one_le_firstHitI ω.1
        omega
      have hr := isRight_of_lt_firstHitI h1 hlt1
      cases hzt : ω.1 (t + 1) <;> simp [hzt] at hl hr
    · obtain ⟨n, hn1, hn2⟩ := exists_renewalTime_interval (not_lt.mp hlt0)
      by_cases heq : t = renewalTime n ω.1 ω.2
      · exact ⟨n, heq⟩
      · exfalso
        rw [reconstructedProcess_between_renewalTime (lt_of_le_of_ne hn1 (Ne.symm heq)) hn2] at hl
        have hstage := hω.2 n
        simp only [goodStageSet, goodExcursionSet, Set.mem_ofPred_eq] at hstage
        cases hgn : (ω.2 n).2.2.1 with
        | true =>
          rw [renewalTime_succ, hgn] at hn2
          simp only [↓reduceIte] at hn2
          omega
        | false =>
          rw [renewalTime_succ, hgn] at hn2
          simp only [Bool.false_eq_true, ↓reduceIte] at hn2
          have hidx_lt : t - renewalTime n ω.1 ω.2 - 1 < firstHitI (ω.2 n).2.2.2 := by omega
          rcases Nat.eq_zero_or_pos (t - renewalTime n ω.1 ω.2 - 1) with hz | hpos
          · rw [hz] at hl
            have hr0 := hstage.2
            cases h0 : (ω.2 n).2.2.2 0 <;> simp [h0] at hl hr0
          · have hr := isRight_of_lt_firstHitI hpos hidx_lt
            cases hk : (ω.2 n).2.2.2 (t - renewalTime n ω.1 ω.2 - 1) <;> simp [hk] at hl hr
  · rintro ⟨n, rfl⟩
    rw [reconstructedProcess_renewalTime]
    simp

end ExcursionPrefixAndSampleLemmas

end Papers.arxiv_2402_14019
