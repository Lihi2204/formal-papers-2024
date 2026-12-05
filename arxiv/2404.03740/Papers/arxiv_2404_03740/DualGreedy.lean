module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03740.DeterministicSetCover
public import Papers.arxiv_2404_03740.PredictableEfficiency

/-!
# High-Probability Guarantees for Dual Randomized Greedy

Proves high-probability feasibility and cost approximation guarantees for Dual Randomized Greedy
(`DRG`) under predictable/uniform step costs, deterministic step-cost profiles, and general adaptive
nonuniform positive costs.

## Main declarations

* `Papers.arxiv_2404_03740.measureReal_drgRun_predictable_cost_ge`,
  `Papers.arxiv_2404_03740.measureReal_drgRun_const_cost_ge`,
  `Papers.arxiv_2404_03740.measureReal_drgRun_truncSetFn_const_cost_ge`,
  `Papers.arxiv_2404_03740.measureReal_drgRun_truncSetFn_const_cost_wsc_ge`
* `Papers.arxiv_2404_03740.measureReal_drgRun_det_step_cost_ge`,
  `Papers.arxiv_2404_03740.measureReal_drgRun_cost_ge`,
  `Papers.arxiv_2404_03740.measureReal_drgRun_truncSetFn_cost_ge`,
  `Papers.arxiv_2404_03740.measureReal_drgRun_truncSetFn_cost_wsc_ge`

## Source correspondence

Formalizes `\label{thm:dual}` and `\label{eq:thm:app-factor-dual}` (`main.tex:562–579, 894`) of
`main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

* See `Papers.arxiv_2404_03740.DualGreedyCounterexamples` and `README.md#formalization-notes` for
  the counterexamples
  motivating `truncSetFn f A`, all-step `drgMinPosGain`, and conditional step-efficiency drift with
  predictable/adaptive variance caps.
-/

public section

namespace Papers.arxiv_2404_03740

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

private lemma drg_adapted_measurability {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] [Nonempty E] {ℱ : Filtration ℕ mΩ}
    (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) {R : ℕ → Ω → Finset E}
    (hR : IsAdaptedPoolSeq ℱ R) :
    (∀ t, MeasurableSet[ℱ t] {ω | t < drgSteps f c A (fun s ↦ R s ω)}) ∧
    (∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ c (drgChoice f c A (fun s ↦ R s ω) t))) ∧
    (∀ t, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ drgStepEff f c A (fun s ↦ R s ω) t)) ∧
    ∀ (φ : (ℕ → Finset E) → Prop),
      (∀ R₁ R₂, (∀ t < Fintype.card E, R₁ t = R₂ t) → φ R₁ = φ R₂) →
      MeasurableSet {ω | φ (fun s ↦ R s ω)} := by
  classical
  let mF : MeasurableSpace (Finset E) := ⊤
  have hR_meas : ∀ t, @Measurable Ω (Finset E) (ℱ (t + 1)) mF (R t) := fun t u _ ↦ by
    have heq : R t ⁻¹' u = ⋃ s ∈ u.toFinset, {ω | R t ω = s} := by ext ω; simp
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun s _ ↦ hR t s
  have hS_meas : ∀ t, @Measurable Ω (Finset E) (ℱ t) mF
      (fun ω ↦ drgSeq f c A (fun s ↦ R s ω) t) := by
    intro t
    induction t with
    | zero => simp [drgSeq_zero]
    | succ t iht =>
      have hpair : @Measurable Ω (Finset E × Finset E) (ℱ (t + 1)) (mF.prod mF)
          (fun ω ↦ (R t ω, drgSeq f c A (fun s ↦ R s ω) t)) :=
        (hR_meas t).prodMk (iht.mono (ℱ.mono (Nat.le_succ t)) le_rfl)
      let stepFn : Finset E × Finset E → Finset E := fun p ↦ drgNext f c A p.1 p.2
      have hstep : @Measurable (Finset E × Finset E) (Finset E) (mF.prod mF) mF stepFn :=
        fun u _ ↦ by
          have hu : stepFn ⁻¹' u = ⋃ p ∈ (Finset.univ : Finset (Finset E × Finset E)).filter
              (fun p ↦ stepFn p ∈ u), {p.1} ×ˢ {p.2} := by
            ext ⟨a, b⟩; simp
          rw [hu]
          exact Finset.measurableSet_biUnion _ fun p _ ↦
            (@MeasurableSet.singleton (Finset E) mF _ p.1).prod
              (@MeasurableSet.singleton (Finset E) mF _ p.2)
      have hcomp : (fun ω ↦ drgSeq f c A (fun s ↦ R s ω) (t + 1)) =
          stepFn ∘ (fun ω ↦ (R t ω, drgSeq f c A (fun s ↦ R s ω) t)) := by
        ext ω; simp [drgSeq_succ, stepFn]
      rw [hcomp]
      exact hstep.comp hpair
  have hlt_meas : ∀ t, MeasurableSet[ℱ t] {ω | t < drgSteps f c A (fun s ↦ R s ω)} := fun t ↦ by
    have heq : {ω | t < drgSteps f c A (fun s ↦ R s ω)} =
        (fun ω ↦ drgSeq f c A (fun s ↦ R s ω) t) ⁻¹'
          {S : Finset E | f S < A ∧ (Finset.univ \ S).Nonempty} := by
      ext ω; simp [lt_drgSteps_iff]
    rw [heq]
    exact hS_meas t trivial
  have hpair_meas : ∀ t, @Measurable Ω (Finset E × Finset E) (ℱ (t + 1)) (mF.prod mF)
      (fun ω ↦ (R t ω, drgSeq f c A (fun s ↦ R s ω) t)) := fun t ↦
    (hR_meas t).prodMk ((hS_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl)
  have hprod_real : ∀ (g : Finset E × Finset E → ℝ),
      @Measurable (Finset E × Finset E) ℝ (mF.prod mF) inferInstance g := fun g u _ ↦ by
    have hu : g ⁻¹' u = ⋃ p ∈ (Finset.univ : Finset (Finset E × Finset E)).filter
        (fun p ↦ g p ∈ u), {p.1} ×ˢ {p.2} := by
      ext ⟨a, b⟩; simp
    rw [hu]
    exact Finset.measurableSet_biUnion _ fun p _ ↦
      (@MeasurableSet.singleton (Finset E) mF _ p.1).prod
        (@MeasurableSet.singleton (Finset E) mF _ p.2)
  have hC_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ c (drgChoice f c A (fun s ↦ R s ω) t)) := fun t ↦ by
    let gCost : Finset E × Finset E → ℝ := fun p ↦
      c (if hrem : (Finset.univ \ p.2).Nonempty then drgPick f c p.1 p.2 hrem
        else Classical.arbitrary E)
    have hcomp : (fun ω ↦ c (drgChoice f c A (fun s ↦ R s ω) t)) =
        gCost ∘ (fun ω ↦ (R t ω, drgSeq f c A (fun s ↦ R s ω) t)) := by
      ext ω; simp [drgChoice_def, gCost]
    rw [hcomp]
    exact ((hprod_real gCost).comp (hpair_meas t)).stronglyMeasurable
  have hη_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ drgStepEff f c A (fun s ↦ R s ω) t) := fun t ↦ by
    let gEff : Finset E × Finset E → ℝ := fun p ↦
      if hrem : (Finset.univ \ p.2).Nonempty then
        let j_t := drgPick f c p.1 p.2 hrem
        let gotR := marginalReturn f j_t p.2 / c j_t
        let maxR := (Finset.univ \ p.2).sup' hrem (fun j ↦ marginalReturn f j p.2 / c j)
        @dite ℝ (0 < maxR) (Classical.dec _) (fun _ ↦ gotR / maxR) (fun _ ↦ 1)
      else 1
    have hcomp : (fun ω ↦ drgStepEff f c A (fun s ↦ R s ω) t) =
        gEff ∘ (fun ω ↦ (R t ω, drgSeq f c A (fun s ↦ R s ω) t)) := by
      ext ω; simp [drgStepEff_def, gEff]
    rw [hcomp]
    exact ((hprod_real gEff).comp (hpair_meas t)).stronglyMeasurable
  refine ⟨hlt_meas, hC_sm, hη_sm, fun φ hφ ↦ ?_⟩
  let N := Fintype.card E
  let prefixOf : Ω → (Fin N → Finset E) := fun ω i ↦ R i.val ω
  let mPi : MeasurableSpace (Fin N → Finset E) := @MeasurableSpace.pi (Fin N) (fun _ ↦ Finset E)
    (fun _ ↦ mF)
  have hpref_meas : @Measurable Ω (Fin N → Finset E) mΩ mPi prefixOf :=
    @Measurable.of_eval Ω (Fin N) (fun _ ↦ Finset E) mΩ (fun _ ↦ mF) prefixOf fun i ↦
      (hR_meas i.val).mono (ℱ.le (i.val + 1)) le_rfl
  let extPrefix : (Fin N → Finset E) → ℕ → Finset E :=
    fun p t ↦ if ht : t < N then p ⟨t, ht⟩ else ∅
  have heq : {ω | φ (fun s ↦ R s ω)} =
      prefixOf ⁻¹' {p : Fin N → Finset E | φ (extPrefix p)} := by
    ext ω
    have hφ_eq : φ (fun s ↦ R s ω) = φ (extPrefix (prefixOf ω)) :=
      hφ _ _ fun t ht ↦ by
        dsimp only [extPrefix, prefixOf]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    simp [hφ_eq]
  rw [heq]
  refine hpref_meas ?_
  have hset_eq : {p : Fin N → Finset E | φ (extPrefix p)} =
      ⋃ p ∈ (Finset.univ : Finset (Fin N → Finset E)).filter (fun p ↦ φ (extPrefix p)),
        {p} := by ext p; simp
  rw [hset_eq]
  refine Finset.measurableSet_biUnion _ fun p _ ↦ ?_
  have hsing : ({p} : Set (Fin N → Finset E)) =
      Set.pi Set.univ (fun i ↦ ({p i} : Set (Finset E))) := by
    ext q; simp [funext_iff]
  rw [hsing]
  exact @MeasurableSet.univ_pi (Fin N) (fun _ ↦ Finset E) (fun _ ↦ mF) _ (fun i ↦ {p i})
    fun i ↦ @MeasurableSet.singleton (Finset E) mF _ (p i)

private lemma drgSeq_congr_pool {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) {R₁ R₂ : ℕ → Finset E} {k : ℕ}
    (hR : ∀ t < k, R₁ t = R₂ t) :
    drgSeq f c A R₁ k = drgSeq f c A R₂ k := by
  induction k with
  | zero => simp [drgSeq_zero]
  | succ k ih =>
    have heq := ih fun t ht ↦ hR t (Nat.lt_succ_of_lt ht)
    rw [drgSeq_succ, drgSeq_succ, hR k (Nat.lt_succ_self k), heq]

private lemma drgSteps_congr_pool {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) {R₁ R₂ : ℕ → Finset E}
    (hR : ∀ t < Fintype.card E, R₁ t = R₂ t) :
    drgSteps f c A R₁ = drgSteps f c A R₂ := by
  refine le_antisymm ?_ ?_ <;> (
    by_contra! hlt
    have hle : _ < Fintype.card E := hlt.trans_le (drgSteps_le_card _ _ _ _)
    have hcongr := drgSeq_congr_pool f c A (fun t ht ↦ hR t (ht.trans hle)))
  · obtain ⟨hact1, hact2⟩ := lt_drgSteps_iff.mp hlt
    rw [hcongr] at hact1 hact2
    exact (lt_drgSteps_iff.mpr ⟨hact1, hact2⟩).not_ge le_rfl
  · obtain ⟨hact1, hact2⟩ := lt_drgSteps_iff.mp hlt
    rw [← hcongr] at hact1 hact2
    exact (lt_drgSteps_iff.mpr ⟨hact1, hact2⟩).not_ge le_rfl

private lemma drgRun_congr_pool {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) {R₁ R₂ : ℕ → Finset E}
    (hR : ∀ t < Fintype.card E, R₁ t = R₂ t) :
    drgRun f c A R₁ = drgRun f c A R₂ := by
  rw [drgRun_def, drgRun_def]
  exact drgSeq_congr_pool f c A hR

private lemma drgMinPosGain_congr_pool {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) {R₁ R₂ : ℕ → Finset E}
    (hR : ∀ t < Fintype.card E, R₁ t = R₂ t) :
    drgMinPosGain f c A R₁ = drgMinPosGain f c A R₂ := by
  have hsteps := drgSteps_congr_pool f c A hR
  have hpairs : drgPosGainPairs f c A R₁ = drgPosGainPairs f c A R₂ := by
    ext ⟨t, j⟩
    simp only [mem_drgPosGainPairs_iff]
    constructor <;> rintro ⟨ht, hpos⟩
    · have hle : t < Fintype.card E := ht.trans_le (drgSteps_le_card _ _ _ _)
      rw [hsteps] at ht
      rw [drgSeq_congr_pool f c A fun s hs ↦ hR s (hs.trans hle)] at hpos
      exact ⟨ht, hpos⟩
    · have hle : t < Fintype.card E := ht.trans_le (drgSteps_le_card _ _ _ _)
      rw [← hsteps] at ht
      rw [← drgSeq_congr_pool f c A fun s hs ↦ hR s (hs.trans hle)] at hpos
      exact ⟨ht, hpos⟩
  rw [drgMinPosGain_def, drgMinPosGain_def]
  by_cases hne : (drgPosGainPairs f c A R₁).Nonempty
  · have hne2 : (drgPosGainPairs f c A R₂).Nonempty := hpairs ▸ hne
    rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hne2)]
    refine Finset.inf'_congr hne hpairs fun ⟨t, j⟩ hp ↦ ?_
    have hle : t < Fintype.card E :=
      (mem_drgPosGainPairs_iff.mp hp).1.trans_le (drgSteps_le_card _ _ _ _)
    rw [drgSeq_congr_pool f c A fun s hs ↦ hR s (hs.trans hle)]
  · have hne2 : ¬ (drgPosGainPairs f c A R₂).Nonempty := hpairs ▸ hne
    rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hne2)]

private lemma drg_cost_ratio_of_good_event {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {f : Finset E → ℝ} {c : E → ℝ} {A w μ ε : ℝ} {S_opt : Finset E}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0) (hf_le : ∀ S, f S ≤ A)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (R : ℕ → Finset E)
    (hconc : μ * (∑ t ∈ Finset.range (drgSteps f c A R), c (drgChoice f c A R t)) - ε ≤
      ∑ t ∈ Finset.range (drgSteps f c A R), c (drgChoice f c A R t) * drgStepEff f c A R t) :
    A ≤ f (drgRun f c A R) ∧
      setCost c (drgRun f c A R) / setCost c S_opt ≤
        (w / μ) * (1 + ((drgSteps f c A R : ℝ) - 1) * Real.log w +
          Real.log (maxSingletonVal f / drgMinPosGain f c A R)) +
          1 / (μ * setCost c S_opt) * ε := by
  have hA_univ : A ≤ f Finset.univ := hopt.trans (hf.monotone (Finset.subset_univ S_opt))
  have hfeas : A ≤ f (drgRun f c A R) := le_map_drgRun hA_univ R
  have hSne : S_opt.Nonempty := by
    rcases S_opt.eq_empty_or_nonempty with rfl | hne; · linarith
    exact hne
  have hc_opt_pos : 0 < setCost c S_opt := by
    rw [setCost_def]; exact Finset.sum_pos (fun j _ ↦ hc j) hSne
  have hdual := sum_cost_mul_drgStepEff_le hf hf0 hf_le hA_pos hw1 hw hc hopt R
  have hsum_c : ∑ t ∈ Finset.range (drgSteps f c A R), c (drgChoice f c A R t) =
      setCost c (drgRun f c A R) := (setCost_drgRun f c A R).symm
  rw [hsum_c] at hconc
  have hmul : μ * setCost c (drgRun f c A R) ≤
      w * setCost c S_opt * (1 + ((drgSteps f c A R : ℝ) - 1) * Real.log w +
        Real.log (maxSingletonVal f / drgMinPosGain f c A R)) + ε := by linarith
  refine ⟨hfeas, (div_le_iff₀ hc_opt_pos).mpr ?_⟩
  have hdiv : setCost c (drgRun f c A R) ≤
      (w * setCost c S_opt * (1 + ((drgSteps f c A R : ℝ) - 1) * Real.log w +
        Real.log (maxSingletonVal f / drgMinPosGain f c A R)) + ε) / μ := by
    rw [le_div_iff₀ hμ0, mul_comm]; exact hmul
  calc setCost c (drgRun f c A R) ≤ _ := hdiv
    _ = ((w / μ) * (1 + ((drgSteps f c A R : ℝ) - 1) * Real.log w +
          Real.log (maxSingletonVal f / drgMinPosGain f c A R)) +
          1 / (μ * setCost c S_opt) * ε) * setCost c S_opt := by
        field_simp [hμ0.ne', hc_opt_pos.ne']

private lemma drg_prob_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Good Bad : Set Ω} {δ : ℝ}
    (hGood : MeasurableSet Good) (hsub : Goodᶜ ⊆ Bad) (hBad : P.real Bad ≤ δ) :
    1 - δ ≤ P.real Good := by
  have hcompl : P.real Goodᶜ ≤ δ := (measureReal_mono hsub).trans hBad
  have hsum := measureReal_add_measureReal_compl (μ := P) hGood
  rw [show P.real Set.univ = 1 by rw [measureReal_def, measure_univ, ENNReal.toReal_one]] at hsum
  linarith

private lemma measurableSet_drgGood {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] [Nonempty E] {ℱ : Filtration ℕ mΩ}
    (f : Finset E → ℝ) (c : E → ℝ) (A w μ : ℝ) (S_opt : Finset E) (err : Finset E → ℝ)
    {R : ℕ → Ω → Finset E} (hR : IsAdaptedPoolSeq ℱ R) :
    MeasurableSet {ω |
      let S_drg := drgRun f c A (fun s ↦ R s ω)
      let L := drgSteps f c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain f c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            err S_drg} := by
  let φ : (ℕ → Finset E) → Prop := fun R' ↦
    let S_drg := drgRun f c A R'
    let L := drgSteps f c A R'
    let m_pos := drgMinPosGain f c A R'
    A ≤ f S_drg ∧
      setCost c S_drg / setCost c S_opt ≤
        (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
          err S_drg
  exact (drg_adapted_measurability f c A hR).2.2.2 φ fun R₁ R₂ hR' ↦ by
    dsimp only [φ]
    rw [drgRun_congr_pool f c A hR', drgSteps_congr_pool f c A hR',
      drgMinPosGain_congr_pool f c A hR']

/-- **High-probability Dual Randomized Greedy bound under predictable step-cost variance**:
for a normalized
weak-submodular objective `f` (`∀ S, f S ≤ A`), positive costs `c`, adapted pool sequence `R`,
predictable step costs `C t ω = c (drgChoice f c A (fun s ↦ R s ω) t)`, conditional expected step
efficiency `μ ≤ P[drgStepEff ... t | ℱ t]` (`0 < μ ≤ 1`), and pathwise squared-cost bound
`setCostSq c S_drg ≤ V_max`, with probability at least `1 - δ` (`0 < δ < 1`), DRG returns a feasible
set `A ≤ f S_drg` with cost ratio bounded using `√(1 / 2 * log (1 / δ) * V_max)`. -/
theorem measureReal_drgRun_predictable_cost_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : Finset E → ℝ} {c : E → ℝ} {A w μ V_max δ : ℝ}
    {S_opt : Finset E} {R : ℕ → Ω → Finset E}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0) (hf_le : ∀ S, f S ≤ A)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hV_nonneg : 0 ≤ V_max) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hR : IsAdaptedPoolSeq ℱ R)
    (hC_pred : ∀ t < Fintype.card E, ∀ hE : Nonempty E,
      StronglyMeasurable[ℱ t] (fun ω ↦ c (@drgChoice E _ _ hE f c A (fun s ↦ R s ω) t)))
    (hdrift : ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
      t < drgSteps f c A (fun s ↦ R s ω) →
      μ ≤ P[fun ω' ↦ drgStepEff f c A (fun s ↦ R s ω') t | ℱ t] ω)
    (hV : ∀ᵐ ω ∂P, setCostSq c (drgRun f c A (fun s ↦ R s ω)) ≤ V_max) :
    1 - δ ≤ P.real {ω |
      let S_drg := drgRun f c A (fun s ↦ R s ω)
      let L := drgSteps f c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain f c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            1 / (μ * setCost c S_opt) * Real.sqrt (1 / 2 * Real.log (1 / δ) * V_max)} := by
  have hE : Nonempty E := by
    rcases S_opt.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · linarith
    · exact ⟨x⟩
  obtain ⟨hτ_meas, _, hη_sm, hprefix_meas⟩ := drg_adapted_measurability f c A hR
  let τ : Ω → ℕ := fun ω ↦ drgSteps f c A (fun s ↦ R s ω)
  let C : ℕ → Ω → ℝ := fun t ω ↦ c (@drgChoice E _ _ hE f c A (fun s ↦ R s ω) t)
  let η : ℕ → Ω → ℝ := fun t ω ↦ drgStepEff f c A (fun s ↦ R s ω) t
  have hconc := measureReal_stopped_predictable_cost_eff_lt_le (P := P) (ℱ := ℱ)
    (N := Fintype.card E) (τ := τ) (C := C) (η := η) (c_max := maxCost c) (μ := μ)
    (V_max := V_max) (fun ω ↦ drgSteps_le_card f c A (fun s ↦ R s ω)) (fun t _ ↦ hτ_meas t)
    (maxCost_nonneg fun j ↦ (hc j).le) ⟨hμ0.le, hμ1⟩ hV_nonneg
    (fun t ht ↦ hC_pred t ht hE) (fun t _ ↦ hη_sm t)
    (fun _ _ ↦ ae_of_all _ fun ω _ ↦ ⟨(hc _).le, le_maxCost c _⟩)
    (fun t _ ↦ ae_of_all _ fun ω _ ↦ drgStepEff_mem_Icc hf.monotone hc A _ t)
    hdrift
    (hV.mono fun ω hω ↦ by
      rwa [← @setCostSq_drgRun E _ _ hE f c A (fun s ↦ R s ω)])
    hδ0 hδ1
  let ε := Real.sqrt (1 / 2 * Real.log (1 / δ) * V_max)
  have hGood_meas := @measurableSet_drgGood Ω E mΩ _ _ hE ℱ f c A w μ S_opt
    (fun _ ↦ 1 / (μ * setCost c S_opt) * ε) R hR
  exact drg_prob_ge_of_compl_le hGood_meas (fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_lt] at hnot
    exact hω (@drg_cost_ratio_of_good_event E _ _ hE f c A w μ ε S_opt hf hf0 hf_le hA_pos hw1
      hw hc hopt hμ0 (fun s ↦ R s ω) hnot)) hconc

/-- **High-probability Dual Randomized Greedy bound for uniform costs**: under uniform positive
element costs `0 < c₀`, step costs are constant and predictable, yielding the ground-set
squared-cost variance cap `setCostSq c Finset.univ` inside `Real.sqrt`. -/
theorem measureReal_drgRun_const_cost_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : Finset E → ℝ} {c₀ A w μ δ : ℝ}
    {S_opt : Finset E} {R : ℕ → Ω → Finset E}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0) (hf_le : ∀ S, f S ≤ A)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc₀ : 0 < c₀) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
      t < drgSteps f (fun _ ↦ c₀) A (fun s ↦ R s ω) →
      μ ≤ P[fun ω' ↦ drgStepEff f (fun _ ↦ c₀) A (fun s ↦ R s ω') t | ℱ t] ω) :
    let c : E → ℝ := fun _ ↦ c₀
    1 - δ ≤ P.real {ω |
      let S_drg := drgRun f c A (fun s ↦ R s ω)
      let L := drgSteps f c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain f c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            1 / (μ * setCost c S_opt) *
              Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq c Finset.univ)} := by
  let c : E → ℝ := fun _ ↦ c₀
  exact measureReal_drgRun_predictable_cost_ge hf hf0 hf_le hA_pos hw1 hw (fun _ ↦ hc₀) hopt
    hμ0 hμ1 (setCostSq_nonneg c Finset.univ) hδ0 hδ1 hR
    (fun _ _ _ ↦ stronglyMeasurable_const) hdrift
    (ae_of_all _ fun ω ↦ setCostSq_mono c (Finset.subset_univ _))

/-- **High-probability Dual Randomized Greedy bound on `truncSetFn f A` for uniform costs**:
removes the
upper bound `∀ S, f S ≤ A` by executing DRG on `truncSetFn f A`. -/
theorem measureReal_drgRun_truncSetFn_const_cost_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : Finset E → ℝ} {c₀ A w μ δ : ℝ}
    {S_opt : Finset E} {R : ℕ → Ω → Finset E}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc₀ : 0 < c₀) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
      t < drgSteps (truncSetFn f A) (fun _ ↦ c₀) A (fun s ↦ R s ω) →
      μ ≤ P[fun ω' ↦ drgStepEff (truncSetFn f A) (fun _ ↦ c₀) A (fun s ↦ R s ω') t | ℱ t] ω) :
    let g := truncSetFn f A
    let c : E → ℝ := fun _ ↦ c₀
    1 - δ ≤ P.real {ω |
      let S_drg := drgRun g c A (fun s ↦ R s ω)
      let L := drgSteps g c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain g c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            1 / (μ * setCost c S_opt) *
              Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq c Finset.univ)} := by
  let g := truncSetFn f A
  let c : E → ℝ := fun _ ↦ c₀
  have hg : IsWeakSubmodular g := hf.truncSetFn A
  have hg0 : g ∅ = 0 := by simp [g, hf0, min_eq_left hA_pos.le]
  have hg_opt : A ≤ g S_opt := le_min hopt le_rfl
  have hbase := measureReal_drgRun_const_cost_ge (P := P) (ℱ := ℱ) hg hg0 (fun _ ↦ min_le_right _ _)
    hA_pos hw1 ((hf.weakSubmodularityConst_truncSetFn_le A).trans (max_le hw hw1)) hc₀ hg_opt
    hμ0 hμ1 hδ0 hδ1 hR hdrift
  have hMg_pos : 0 < maxSingletonVal g := by
    have hex_j : ∃ j ∈ S_opt, 0 < g {j} := by
      by_contra! hall0
      have hsum0 : ∑ j ∈ S_opt, g {j} ≤ 0 := Finset.sum_nonpos hall0
      linarith [hg_opt, (hg.le_weakSubmodularityConst_mul_sum_singleton hg0 S_opt).trans
        (mul_nonpos_of_nonneg_of_nonpos (weakSubmodularityConst_nonneg g) hsum0)]
    obtain ⟨j₁, _, hj₁_pos⟩ := hex_j
    exact hj₁_pos.trans_le (singleton_le_maxSingletonVal g j₁)
  have hmono_ev : {ω |
      let S_drg := drgRun g c A (fun s ↦ R s ω)
      let L := drgSteps g c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain g c A (fun s ↦ R s ω)
      A ≤ g S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal g / m_pos)) +
            1 / (μ * setCost c S_opt) *
              Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq c Finset.univ)} ⊆
      {ω |
      let S_drg := drgRun g c A (fun s ↦ R s ω)
      let L := drgSteps g c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain g c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            1 / (μ * setCost c S_opt) *
              Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq c Finset.univ)} := by
    rintro ω ⟨hfeas, hratio⟩
    refine ⟨hfeas.trans (min_le_left _ _), hratio.trans ?_⟩
    have hm_pos : 0 < drgMinPosGain g c A (fun s ↦ R s ω) := drgMinPosGain_pos g c A _
    have hlog := Real.log_le_log (div_pos hMg_pos hm_pos)
      (div_le_div_of_nonneg_right (maxSingletonVal_truncSetFn_le f A) hm_pos.le)
    have hwμ : 0 ≤ w / μ := div_nonneg (zero_le_one.trans hw1) hμ0.le
    linarith [mul_le_mul_of_nonneg_left hlog hwμ]
  exact hbase.trans (measureReal_mono hmono_ev)

/-- **High-probability Dual Randomized Greedy bound under deterministic step-cost profile**:
when DRG takes a deterministic step-cost sequence `c_det : ℕ → ℝ` and step count `L₀`, the random
stopped variance `setCostSq c S_drg` inside `Real.sqrt` holds verbatim. -/
theorem measureReal_drgRun_det_step_cost_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : Finset E → ℝ} {c : E → ℝ} {A w μ δ : ℝ}
    {S_opt : Finset E} {R : ℕ → Ω → Finset E} {L₀ : ℕ} {c_det : ℕ → ℝ}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0) (hf_le : ∀ S, f S ≤ A)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hL_eq : ∀ᵐ ω ∂P, drgSteps f c A (fun s ↦ R s ω) = L₀)
    (hC_det : ∀ t < Fintype.card E, ∀ hE : Nonempty E,
      ∀ᵐ ω ∂P, t < drgSteps f c A (fun s ↦ R s ω) →
        c (@drgChoice E _ _ hE f c A (fun s ↦ R s ω) t) = c_det t)
    (hc_det_bdd : ∀ t < L₀, c_det t ∈ Set.Icc 0 (maxCost c))
    (hdrift : ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
      t < drgSteps f c A (fun s ↦ R s ω) →
      μ ≤ P[fun ω' ↦ drgStepEff f c A (fun s ↦ R s ω') t | ℱ t] ω) :
    1 - δ ≤ P.real {ω |
      let S_drg := drgRun f c A (fun s ↦ R s ω)
      let L := drgSteps f c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain f c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            1 / (μ * setCost c S_opt) *
              Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq c S_drg)} := by
  have hE : Nonempty E := by
    rcases S_opt.eq_empty_or_nonempty with rfl | ⟨x, _⟩; · linarith
    exact ⟨x⟩
  let V_det : ℝ := ∑ t ∈ Finset.range L₀, c_det t ^ 2
  have hV_nonneg : 0 ≤ V_det := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨hτ_meas, _, hη_sm, hprefix_meas⟩ := drg_adapted_measurability f c A hR
  let τ : Ω → ℕ := fun ω ↦ drgSteps f c A (fun s ↦ R s ω)
  let C : ℕ → Ω → ℝ := fun t ω ↦ c (@drgChoice E _ _ hE f c A (fun s ↦ R s ω) t)
  let η : ℕ → Ω → ℝ := fun t ω ↦ drgStepEff f c A (fun s ↦ R s ω) t
  have hae_C : ∀ᵐ ω ∂P, ∀ t ∈ Finset.range (Fintype.card E), t < τ ω → C t ω = c_det t :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun t ht ↦
      hC_det t (Finset.mem_range.mp ht) hE
  have hconc := measureReal_stopped_predictable_cost_eff_lt_le (P := P) (ℱ := ℱ)
    (N := Fintype.card E) (τ := τ) (C := fun t _ ↦ c_det t) (η := η) (c_max := maxCost c)
    (μ := μ) (V_max := V_det) (fun ω ↦ drgSteps_le_card f c A (fun s ↦ R s ω))
    (fun t _ ↦ hτ_meas t) (maxCost_nonneg fun j ↦ (hc j).le) ⟨hμ0.le, hμ1⟩ hV_nonneg
    (fun _ _ ↦ stronglyMeasurable_const) (fun t _ ↦ hη_sm t)
    (fun t _ ↦ hL_eq.mono fun ω hω hlt ↦ hc_det_bdd t (hω ▸ hlt))
    (fun t _ ↦ ae_of_all _ fun ω _ ↦ drgStepEff_mem_Icc hf.monotone hc A _ t)
    hdrift (hL_eq.mono fun ω hω ↦ by rw [show τ ω = L₀ from hω]) hδ0 hδ1
  let ε := Real.sqrt (1 / 2 * Real.log (1 / δ) * V_det)
  let Bad : Set Ω := {ω | ∑ t ∈ Finset.range (τ ω), c_det t * η t ω <
      μ * (∑ t ∈ Finset.range (τ ω), c_det t) - ε}
  let EqSet : Set Ω :=
    {ω | τ ω = L₀ ∧ ∀ t ∈ Finset.range (Fintype.card E), t < τ ω → C t ω = c_det t}
  have hEq_ae : ∀ᵐ ω ∂P, ω ∈ EqSet := by
    filter_upwards [hL_eq, hae_C] with ω hL hC; exact ⟨hL, hC⟩
  have hBad_or : P.real (Bad ∪ EqSetᶜ) ≤ δ := by
    have hnull : P.real EqSetᶜ = 0 := by
      have hae0 : P EqSetᶜ = 0 := ae_iff.mp hEq_ae
      rw [measureReal_def, hae0, ENNReal.toReal_zero]
    exact (measureReal_union_le Bad EqSetᶜ).trans (by linarith)
  have hGood_meas := @measurableSet_drgGood Ω E mΩ _ _ hE ℱ f c A w μ S_opt
    (fun S_drg ↦
      1 / (μ * setCost c S_opt) * Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq c S_drg))
    R hR
  refine drg_prob_ge_of_compl_le hGood_meas (fun ω hω ↦ ?_) hBad_or
  by_cases hEq : ω ∈ EqSet
  · refine Or.inl ?_
    by_contra hnot
    simp only [Bad, Set.mem_ofPred_eq, not_lt] at hnot
    obtain ⟨hτ_eq, hC_eq⟩ := hEq
    have hC_step : ∀ t ∈ Finset.range (τ ω), C t ω = c_det t := fun t ht ↦
      hC_eq t (Finset.mem_range.mpr ((Finset.mem_range.mp ht).trans_le
        (drgSteps_le_card _ _ _ _))) (Finset.mem_range.mp ht)
    have hV_eq : setCostSq c (drgRun f c A (fun s ↦ R s ω)) = V_det := by
      rw [@setCostSq_drgRun E _ _ hE, show drgSteps f c A (fun s ↦ R s ω) = L₀ from hτ_eq]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have heq := hC_step t (by simpa [τ, hτ_eq] using ht)
      dsimp only [C] at heq; rw [heq]
    have hs1 : ∑ t ∈ Finset.range (τ ω), C t ω = ∑ t ∈ Finset.range (τ ω), c_det t :=
      Finset.sum_congr rfl hC_step
    have hs2 : ∑ t ∈ Finset.range (τ ω), C t ω * η t ω =
        ∑ t ∈ Finset.range (τ ω), c_det t * η t ω :=
      Finset.sum_congr rfl fun t ht ↦ by rw [hC_step t ht]
    have hconc_ω : μ * (∑ t ∈ Finset.range (τ ω), C t ω) - ε ≤
        ∑ t ∈ Finset.range (τ ω), C t ω * η t ω := by
      rw [hs1, hs2]; exact hnot
    have hgood := @drg_cost_ratio_of_good_event E _ _ hE f c A w μ ε S_opt hf hf0 hf_le hA_pos hw1
      hw hc hopt hμ0 (fun s ↦ R s ω) hconc_ω
    dsimp only [ε] at hgood
    rw [← hV_eq] at hgood
    exact hω hgood
  · exact Or.inr hEq

/-- **High-probability Dual Randomized Greedy bound for adaptive non-uniform costs**: for arbitrary
positive costs `c : E → ℝ`, under the conditional cost-weighted step-efficiency drift assumption
`0 ≤ P[fun ω' ↦ c (drgChoice ... t ω') * (drgStepEff ... t ω' - μ) | ℱ t]` on `{t < drgSteps}`,
with probability at least `1 - δ`, DRG returns a feasible set `A ≤ f S_drg` satisfying the
linear-in-`w` Wolsey dual ratio plus
`1 / (μ * setCost c S_opt) * maxCost c * √(|E| / 2 * log (1 / δ))`. -/
theorem measureReal_drgRun_cost_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : Finset E → ℝ} {c : E → ℝ} {A w μ δ : ℝ}
    {S_opt : Finset E} {R : ℕ → Ω → Finset E}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0) (hf_le : ∀ S, f S ≤ A)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ t < Fintype.card E, ∀ hE : Nonempty E, ∀ᵐ ω ∂P,
      t < drgSteps f c A (fun s ↦ R s ω) →
      0 ≤ P[fun ω' ↦ c (@drgChoice E _ _ hE f c A (fun s ↦ R s ω') t) *
        (drgStepEff f c A (fun s ↦ R s ω') t - μ) | ℱ t] ω) :
    1 - δ ≤ P.real {ω |
      let S_drg := drgRun f c A (fun s ↦ R s ω)
      let L := drgSteps f c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain f c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            1 / (μ * setCost c S_opt) * maxCost c *
              Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))} := by
  have hE : Nonempty E := by
    rcases S_opt.eq_empty_or_nonempty with rfl | ⟨x, _⟩; · linarith
    exact ⟨x⟩
  obtain ⟨hτ_meas, hC_sm, hη_sm, hprefix_meas⟩ := drg_adapted_measurability f c A hR
  let τ : Ω → ℕ := fun ω ↦ drgSteps f c A (fun s ↦ R s ω)
  let C : ℕ → Ω → ℝ := fun t ω ↦ c (@drgChoice E _ _ hE f c A (fun s ↦ R s ω) t)
  let η : ℕ → Ω → ℝ := fun t ω ↦ drgStepEff f c A (fun s ↦ R s ω) t
  have hconc := measureReal_stopped_cost_eff_lt_le_of_mem_Icc (P := P) (ℱ := ℱ)
    (N := Fintype.card E) (U := Fintype.card E) (τ := τ) (C := C) (η := η)
    (c_max := maxCost c) (μ := μ)
    (fun ω ↦ drgSteps_le_card f c A (fun s ↦ R s ω))
    (fun ω ↦ drgSteps_le_card f c A (fun s ↦ R s ω))
    (fun t _ ↦ hτ_meas t) (maxCost_nonneg fun j ↦ (hc j).le) ⟨hμ0.le, hμ1⟩
    (fun t _ ↦ hC_sm t) (fun t _ ↦ hη_sm t)
    (fun _ _ ↦ ae_of_all _ fun ω ↦ ⟨(hc _).le, le_maxCost c _⟩)
    (fun t _ ↦ ae_of_all _ fun ω ↦ drgStepEff_mem_Icc hf.monotone hc A _ t)
    (fun t ht ↦ hdrift t ht hE) hδ0 hδ1
  let ε := maxCost c * Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))
  have hGood_meas := @measurableSet_drgGood Ω E mΩ _ _ hE ℱ f c A w μ S_opt
    (fun _ ↦ 1 / (μ * setCost c S_opt) * maxCost c *
      Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))) R hR
  refine drg_prob_ge_of_compl_le hGood_meas (fun ω hω ↦ ?_) hconc
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_lt] at hnot
  have hgood := @drg_cost_ratio_of_good_event E _ _ hE f c A w μ ε S_opt hf hf0 hf_le hA_pos hw1
    hw hc hopt hμ0 (fun s ↦ R s ω) hnot
  dsimp only [ε] at hgood
  have hmul_assoc : 1 / (μ * setCost c S_opt) *
        (maxCost c * Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))) =
      1 / (μ * setCost c S_opt) * maxCost c *
        Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ)) := by ring
  rw [hmul_assoc] at hgood
  exact hω hgood

/-- **High-probability Dual Randomized Greedy bound on `truncSetFn f A` for adaptive non-uniform
costs**: works for arbitrary normalized weak-submodular `f` and positive costs `c` without
requiring `∀ S, f S ≤ A`. -/
theorem measureReal_drgRun_truncSetFn_cost_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : Finset E → ℝ} {c : E → ℝ} {A w μ δ : ℝ}
    {S_opt : Finset E} {R : ℕ → Ω → Finset E}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst f ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ t < Fintype.card E, ∀ hE : Nonempty E, ∀ᵐ ω ∂P,
      t < drgSteps (truncSetFn f A) c A (fun s ↦ R s ω) →
      0 ≤ P[fun ω' ↦ c (@drgChoice E _ _ hE (truncSetFn f A) c A (fun s ↦ R s ω') t) *
        (drgStepEff (truncSetFn f A) c A (fun s ↦ R s ω') t - μ) | ℱ t] ω) :
    let g := truncSetFn f A
    1 - δ ≤ P.real {ω |
      let S_drg := drgRun g c A (fun s ↦ R s ω)
      let L := drgSteps g c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain g c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            1 / (μ * setCost c S_opt) * maxCost c *
              Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))} := by
  let g := truncSetFn f A
  have hg : IsWeakSubmodular g := hf.truncSetFn A
  have hg0 : g ∅ = 0 := by simp [g, hf0, min_eq_left hA_pos.le]
  have hg_opt : A ≤ g S_opt := le_min hopt le_rfl
  have hbase := measureReal_drgRun_cost_ge (P := P) (ℱ := ℱ) hg hg0 (fun _ ↦ min_le_right _ _)
    hA_pos hw1 ((hf.weakSubmodularityConst_truncSetFn_le A).trans (max_le hw hw1)) hc hg_opt
    hμ0 hμ1 hδ0 hδ1 hR hdrift
  have hMg_pos : 0 < maxSingletonVal g := by
    have hex_j : ∃ j ∈ S_opt, 0 < g {j} := by
      by_contra! hall0
      have hsum0 : ∑ j ∈ S_opt, g {j} ≤ 0 := Finset.sum_nonpos hall0
      linarith [hg_opt, (hg.le_weakSubmodularityConst_mul_sum_singleton hg0 S_opt).trans
        (mul_nonpos_of_nonneg_of_nonpos (weakSubmodularityConst_nonneg g) hsum0)]
    obtain ⟨j₁, _, hj₁_pos⟩ := hex_j
    exact hj₁_pos.trans_le (singleton_le_maxSingletonVal g j₁)
  have hmono_ev : {ω |
      let S_drg := drgRun g c A (fun s ↦ R s ω)
      let L := drgSteps g c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain g c A (fun s ↦ R s ω)
      A ≤ g S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal g / m_pos)) +
            1 / (μ * setCost c S_opt) * maxCost c *
              Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))} ⊆
      {ω |
      let S_drg := drgRun g c A (fun s ↦ R s ω)
      let L := drgSteps g c A (fun s ↦ R s ω)
      let m_pos := drgMinPosGain g c A (fun s ↦ R s ω)
      A ≤ f S_drg ∧
        setCost c S_drg / setCost c S_opt ≤
          (w / μ) * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (maxSingletonVal f / m_pos)) +
            1 / (μ * setCost c S_opt) * maxCost c *
              Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))} := by
    rintro ω ⟨hfeas, hratio⟩
    refine ⟨hfeas.trans (min_le_left _ _), hratio.trans ?_⟩
    have hm_pos : 0 < drgMinPosGain g c A (fun s ↦ R s ω) := drgMinPosGain_pos g c A _
    have hlog := Real.log_le_log (div_pos hMg_pos hm_pos)
      (div_le_div_of_nonneg_right (maxSingletonVal_truncSetFn_le f A) hm_pos.le)
    have hwμ : 0 ≤ w / μ := div_nonneg (zero_le_one.trans hw1) hμ0.le
    linarith [mul_le_mul_of_nonneg_left hlog hwμ]
  exact hbase.trans (measureReal_mono hmono_ev)

/-- **Direct `weakSubmodularityConst` high-probability DRG bound on `truncSetFn f A` (uniform
costs)**: specialization of `measureReal_drgRun_truncSetFn_const_cost_ge` at
`w = weakSubmodularityConst f` whenever `1 ≤ weakSubmodularityConst f`. -/
theorem measureReal_drgRun_truncSetFn_const_cost_wsc_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : Finset E → ℝ} {c₀ A μ δ : ℝ}
    {S_opt : Finset E} {R : ℕ → Ω → Finset E}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hA_pos : 0 < A) (hw1 : 1 ≤ weakSubmodularityConst f)
    (hc₀ : 0 < c₀) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
      t < drgSteps (truncSetFn f A) (fun _ ↦ c₀) A (fun s ↦ R s ω) →
      μ ≤ P[fun ω' ↦ drgStepEff (truncSetFn f A) (fun _ ↦ c₀) A (fun s ↦ R s ω') t | ℱ t] ω) :
    1 - δ ≤ P.real {ω |
      A ≤ f (drgRun (truncSetFn f A) (fun _ ↦ c₀) A (fun s ↦ R s ω)) ∧
      setCost (fun _ ↦ c₀) (drgRun (truncSetFn f A) (fun _ ↦ c₀) A (fun s ↦ R s ω)) /
          setCost (fun _ ↦ c₀) S_opt ≤
        (weakSubmodularityConst f / μ) *
          (1 + ((drgSteps (truncSetFn f A) (fun _ ↦ c₀) A (fun s ↦ R s ω) : ℝ) - 1) *
            Real.log (weakSubmodularityConst f) +
            Real.log (maxSingletonVal f /
              drgMinPosGain (truncSetFn f A) (fun _ ↦ c₀) A (fun s ↦ R s ω))) +
        1 / (μ * setCost (fun _ ↦ c₀) S_opt) *
          Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq (fun _ : E ↦ c₀) Finset.univ)} :=
  measureReal_drgRun_truncSetFn_const_cost_ge hf hf0 hA_pos hw1 le_rfl hc₀ hopt hμ0 hμ1 hδ0 hδ1
    hR hdrift

/-- **Direct `weakSubmodularityConst` high-probability DRG bound on `truncSetFn f A` (general
positive costs)**: specialization of `measureReal_drgRun_truncSetFn_cost_ge` at
`w = weakSubmodularityConst f` whenever `1 ≤ weakSubmodularityConst f`. -/
theorem measureReal_drgRun_truncSetFn_cost_wsc_ge {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {f : Finset E → ℝ} {c : E → ℝ} {A μ δ : ℝ}
    {S_opt : Finset E} {R : ℕ → Ω → Finset E}
    (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hA_pos : 0 < A) (hw1 : 1 ≤ weakSubmodularityConst f)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ f S_opt) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hR : IsAdaptedPoolSeq ℱ R)
    (hdrift : ∀ t < Fintype.card E, ∀ hE : Nonempty E, ∀ᵐ ω ∂P,
      t < drgSteps (truncSetFn f A) c A (fun s ↦ R s ω) →
      0 ≤ P[fun ω' ↦ c (@drgChoice E _ _ hE (truncSetFn f A) c A (fun s ↦ R s ω') t) *
        (drgStepEff (truncSetFn f A) c A (fun s ↦ R s ω') t - μ) | ℱ t] ω) :
    1 - δ ≤ P.real {ω |
      A ≤ f (drgRun (truncSetFn f A) c A (fun s ↦ R s ω)) ∧
      setCost c (drgRun (truncSetFn f A) c A (fun s ↦ R s ω)) / setCost c S_opt ≤
        (weakSubmodularityConst f / μ) *
          (1 + ((drgSteps (truncSetFn f A) c A (fun s ↦ R s ω) : ℝ) - 1) *
            Real.log (weakSubmodularityConst f) +
            Real.log (maxSingletonVal f /
              drgMinPosGain (truncSetFn f A) c A (fun s ↦ R s ω))) +
        1 / (μ * setCost c S_opt) * maxCost c *
          Real.sqrt ((Fintype.card E : ℝ) / 2 * Real.log (1 / δ))} :=
  measureReal_drgRun_truncSetFn_cost_ge hf hf0 hA_pos hw1 le_rfl hc hopt hμ0 hμ1 hδ0 hδ1 hR hdrift


end Papers.arxiv_2404_03740

end
