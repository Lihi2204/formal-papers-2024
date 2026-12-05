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

public import Papers.arxiv_2402_14019.StageEval

/-!
# Regeneration Theorem for the Renewal-Excursion Process

Proof of Theorem 4.1 of Pierre Collet and Servet Martínez, *"Maxentropy
completion and properties of some partially defined Stationary Markov chains"* (`arXiv:2402.14019`),
showing that the finite-dimensional cylinder distributions and full path law of the spliced
renewal-excursion process $W = (W_t : t \ge 0)$ agree with `chainPathLaw hP pi`.

## Main declarations

* `Papers.arxiv_2402_14019.reconstructedProcess_prefixLaw_singleton`: exact finite-prefix
  cylinder probability formula $\mathbb{P}(W_0 = w_0, \dots, W_N = w_N) = \pi(w_0)\prod_{k=0}^{N-1}
  P(w_k, w_{k+1})$ for the spliced renewal-excursion process $W$.
* `Papers.arxiv_2402_14019.reconstructedProcess_hasLaw_chainPathLaw`,
  `Papers.arxiv_2402_14019.reconstructedChainLaw_eq_chainPathLaw`: Theorem 4.1,
  proving `HasLaw (fun ω n ↦ reconstructedProcess n ω) (chainPathLaw hP pi)` and
  `reconstructedPathLaw hP hpi = chainPathLaw hP pi`.

## Source correspondence

* Section 4.2, Theorem 4.1, Equations–.
-/

public section

namespace Papers.arxiv_2402_14019

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section Theorem4_1

variable {I E : Type*}

private theorem renewalTime_eq_add_z0 (n : ℕ) (z' : ℕ → I ⊕ E)
    (stages : ℕ → RenewalStage I E) (i0 : I) :
    renewalTime n z' stages =
      renewalTime 0 z' stages + renewalTime n (fun _ ↦ .inl i0) stages := by
  let z0 : ℕ → I ⊕ E := fun _ ↦ .inl i0
  have hz0_hit : firstHitI z0 = 1 :=
    firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp [z0])
  change renewalTime n z' stages = renewalTime 0 z' stages + renewalTime n z0 stages
  induction n with
  | zero =>
    rw [renewalTime_zero (z' := z0), hz0_hit]
    omega
  | succ n ih =>
    rw [renewalTime_succ, renewalTime_succ (z' := z0)]
    split_ifs <;> omega

/-- Exact finite-prefix cylinder probability formula for the spliced renewal-excursion process $W$
(Theorem 4.1). -/
theorem reconstructedProcess_prefixLaw_singleton [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi)
    (N : ℕ) (w : Fin (N + 1) → I ⊕ E) :
    reconstructedSampleLaw hP hpi.1
        {ω : ReconstructionSample I E | ∀ k : Fin (N + 1), reconstructedProcess k.1 ω = w k} =
      ENNReal.ofReal (pi (w 0) * ∏ k : Fin N, P (w k.castSucc) (w k.succ)) := by
  have := stageKernel_isMarkov hP hpi.1
  have := initialExcursionLaw_isProbability hP hpi.1
  have := initStageMeasure_isProbability hP hpi.1
  have := reconstructedSampleLaw_isProbability hP hpi.1
  have hnull := reconstructedSampleLaw_goodSampleSet_compl hP hpi hH1
  let cylSet := {ω : ReconstructionSample I E |
    ∀ k : Fin (N + 1), reconstructedProcess k.1 ω = w k}
  have hcongr : reconstructedSampleLaw hP hpi.1 cylSet =
      reconstructedSampleLaw hP hpi.1 (goodSampleSet I E ∩ cylSet) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_right)
    have hsub : cylSet ⊆ (goodSampleSet I E ∩ cylSet) ∪ (goodSampleSet I E)ᶜ := by
      intro ω hω
      by_cases hg : ω ∈ goodSampleSet I E
      · exact Or.inl ⟨hg, hω⟩
      · exact Or.inr hg
    calc
      reconstructedSampleLaw hP hpi.1 cylSet
        ≤ reconstructedSampleLaw hP hpi.1
            ((goodSampleSet I E ∩ cylSet) ∪ (goodSampleSet I E)ᶜ) := measure_mono hsub
      _ ≤ reconstructedSampleLaw hP hpi.1 (goodSampleSet I E ∩ cylSet) +
            reconstructedSampleLaw hP hpi.1 (goodSampleSet I E)ᶜ := measure_union_le _ _
      _ = reconstructedSampleLaw hP hpi.1 (goodSampleSet I E ∩ cylSet) := by
          rw [hnull, add_zero]
  rw [hcongr]
  by_cases hex_vis : ∃ k : Fin (N + 1), (w k).isLeft
  · classical
    have hex_nat : ∃ t : ℕ, ∃ ht : t < N + 1, (w ⟨t, ht⟩).isLeft := by
      obtain ⟨k, hk⟩ := hex_vis
      exact ⟨k.1, k.2, hk⟩
    let s0 : ℕ := Nat.find hex_nat
    have hs0_spec := Nat.find_spec hex_nat
    have hs0_lt : s0 < N + 1 := hs0_spec.1
    have hs0_left : (w ⟨s0, hs0_lt⟩).isLeft := hs0_spec.2
    have hs0_min : ∀ t : ℕ, (ht : t < s0) → (w ⟨t, by omega⟩).isRight := by
      intro t ht
      have hnot := Nat.find_min hex_nat ht
      cases hwt : w ⟨t, by omega⟩ with
      | inr d => simp
      | inl i => exfalso; exact hnot ⟨by omega, by simp [hwt]⟩
    let i0 : I := (w ⟨s0, hs0_lt⟩).getLeft hs0_left
    have hw_s0 : w ⟨s0, hs0_lt⟩ = .inl i0 := by
      cases hw : w ⟨s0, hs0_lt⟩ with
      | inl i => simp [i0, hw]
      | inr d => simp [hw] at hs0_left
    let R : ℕ := N - s0
    let w' : Fin (R + 1) → I ⊕ E := fun q ↦ w ⟨s0 + q.1, by omega⟩
    have hw'0 : w' 0 = .inl i0 := by
      have hidx : (⟨s0 + (0 : Fin (R + 1)).1, by omega⟩ : Fin (N + 1)) = ⟨s0, hs0_lt⟩ :=
        Fin.ext (Nat.add_zero s0)
      simp only [w', hidx, hw_s0]
    let z0 : ℕ → I ⊕ E := fun _ ↦ .inl i0
    have hz0_hit : firstHitI z0 = 1 :=
      firstHitI_eq_of_isLeft le_rfl (fun _ _ hlt ↦ by omega) (by simp [z0])
    have hstageEval_eq : ∀ (q : ℕ) (σ : ℕ → RenewalStage I E),
        stageEval i0 q σ =
          let n := Nat.find (exists_renewalTime_interval (t := q) (z' := z0) (stages := σ)
            (by simp [renewalTime_zero, hz0_hit]))
          if q = renewalTime n z0 σ then .inl (σ n).1
          else (σ n).2.2.2 (q - renewalTime n z0 σ - 1) := fun _ _ ↦ rfl
    let Z_init : Set (ℕ → I ⊕ E) :=
      goodExcursionSet I E ∩
        {z' | firstHitI z' = s0 + 1 ∧ ∀ t : Fin s0, z' (t.1 + 1) = w ⟨t.1, by omega⟩}
    let S_tail : Set (ℕ → RenewalStage I E) :=
      {σ | (∀ n : ℕ, σ n ∈ goodStageSet I E) ∧ (σ 0).1 = i0 ∧
        ∀ q : Fin (R + 1), stageEval i0 q.1 σ = w' q}
    have hprod_eq : goodSampleSet I E ∩ cylSet = Z_init ×ˢ S_tail := by
      ext ω
      simp only [mem_goodSampleSet_iff, cylSet, Z_init, S_tail, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hg1, hg2⟩, hw_all⟩
        have hrt0 : renewalTime 0 ω.1 ω.2 = s0 := by
          have hs0_is_rt := (reconstructedProcess_isLeft_iff_exists_renewalTime
            ⟨hg1, hg2⟩ s0).mp (by rw [hw_all ⟨s0, hs0_lt⟩]; exact hs0_left)
          obtain ⟨n₀, hn₀⟩ := hs0_is_rt
          have hn₀_zero : n₀ = 0 := by
            by_contra hne
            have hlt : renewalTime 0 ω.1 ω.2 < renewalTime n₀ ω.1 ω.2 :=
              renewalTime_strictMono ω.1 ω.2 (Nat.pos_of_ne_zero hne)
            have ht_lt : renewalTime 0 ω.1 ω.2 < s0 := by omega
            have hr_right := hs0_min (renewalTime 0 ω.1 ω.2) ht_lt
            have hr_left := (reconstructedProcess_isLeft_iff_exists_renewalTime
              ⟨hg1, hg2⟩ (renewalTime 0 ω.1 ω.2)).mpr ⟨0, rfl⟩
            have hweq := hw_all ⟨renewalTime 0 ω.1 ω.2, by omega⟩
            dsimp only at hweq
            rw [hweq] at hr_left
            cases hwv : w ⟨renewalTime 0 ω.1 ω.2, by omega⟩ <;> simp [hwv] at hr_left hr_right
          rw [← hn₀_zero]; exact hn₀.symm
        have hhit_eq : firstHitI ω.1 = s0 + 1 := by
          have := one_le_firstHitI ω.1
          rw [renewalTime_zero] at hrt0
          omega
        refine ⟨⟨hg1, hhit_eq, fun t ↦ ?_⟩, hg2, ?_, fun q ↦ ?_⟩
        · have h := hw_all ⟨t.1, by omega⟩
          rw [reconstructedProcess_lt_renewalTime_zero (by rw [hrt0]; exact t.2)] at h
          exact h
        · have h : reconstructedProcess (renewalTime 0 ω.1 ω.2) ω = w ⟨s0, hs0_lt⟩ := by
            rw [hrt0]; exact hw_all ⟨s0, hs0_lt⟩
          rw [reconstructedProcess_renewalTime, hw_s0] at h
          exact Sum.inl.inj h
        · have h := hw_all ⟨s0 + q.1, by omega⟩
          rw [hstageEval_eq]
          dsimp only
          have hge : renewalTime 0 ω.1 ω.2 ≤ s0 + q.1 := by rw [hrt0]; omega
          rw [reconstructedProcess_of_ge_renewalTime_zero hge] at h
          dsimp only at h
          have hidx_eq : Nat.find (exists_renewalTime_interval hge) =
              Nat.find (exists_renewalTime_interval (t := q.1) (z' := z0) (stages := ω.2)
                (by simp [renewalTime_zero, hz0_hit])) := by
            have hs1 := Nat.find_spec (exists_renewalTime_interval hge)
            have hs2 := Nat.find_spec
              (exists_renewalTime_interval (t := q.1) (z' := z0) (stages := ω.2)
                (by simp [renewalTime_zero, hz0_hit]))
            have hrw1 : renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) ω.1 ω.2 =
                s0 + renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                  (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) z0 ω.2 := by
              change renewalTime _ ω.1 ω.2 = s0 + renewalTime _ (fun _ ↦ .inl i0) ω.2
              rw [renewalTime_eq_add_z0 _ ω.1 ω.2 i0, hrt0]
            have hrw2 : renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit])) + 1)
                ω.1 ω.2 =
                s0 + renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                  (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit])) + 1)
                  z0 ω.2 := by
              change renewalTime _ ω.1 ω.2 = s0 + renewalTime _ (fun _ ↦ .inl i0) ω.2
              rw [renewalTime_eq_add_z0 _ ω.1 ω.2 i0, hrt0]
            refine renewalTime_interval_unique hs1.1 hs1.2 ?_ ?_
            · rw [hrw1]; omega
            · rw [hrw2]; omega
          rw [← hidx_eq]
          have hrt_shift : renewalTime (Nat.find (exists_renewalTime_interval hge)) ω.1 ω.2 =
              s0 + renewalTime (Nat.find (exists_renewalTime_interval hge)) z0 ω.2 := by
            change renewalTime _ ω.1 ω.2 = s0 + renewalTime _ (fun _ ↦ .inl i0) ω.2
            rw [renewalTime_eq_add_z0 _ ω.1 ω.2 i0, hrt0]
          have heq_iff : (q.1 = renewalTime (Nat.find (exists_renewalTime_interval hge)) z0 ω.2) ↔
              (s0 + q.1 = renewalTime (Nat.find (exists_renewalTime_interval hge)) ω.1 ω.2) := by
            omega
          split_ifs at h ⊢ with h1 h2 h2'
          · exact h
          · exact absurd (heq_iff.mp h1) h2
          · exact absurd (heq_iff.mpr h2') h1
          · have hsub : s0 + q.1 -
                renewalTime (Nat.find (exists_renewalTime_interval hge)) ω.1 ω.2 - 1 =
                q.1 - renewalTime (Nat.find (exists_renewalTime_interval hge)) z0 ω.2 - 1 := by
              omega
            rw [← hsub]; exact h
      · rintro ⟨⟨hg1, hhit_eq, hinit_t⟩, hg2, _, htail_q⟩
        have hrt0 : renewalTime 0 ω.1 ω.2 = s0 := by
          rw [renewalTime_zero, hhit_eq]; omega
        refine ⟨⟨hg1, hg2⟩, fun k ↦ ?_⟩
        by_cases hk_lt : k.1 < s0
        · rw [reconstructedProcess_lt_renewalTime_zero (by rw [hrt0]; exact hk_lt)]
          exact hinit_t ⟨k.1, hk_lt⟩
        · have hge : renewalTime 0 ω.1 ω.2 ≤ k.1 := by rw [hrt0]; omega
          rw [reconstructedProcess_of_ge_renewalTime_zero hge]
          dsimp only
          let q : Fin (R + 1) := ⟨k.1 - s0, by omega⟩
          have hq_val : s0 + q.1 = k.1 := by dsimp [q]; omega
          have hq := htail_q q
          rw [hstageEval_eq] at hq
          dsimp only at hq
          have hidx_eq : Nat.find (exists_renewalTime_interval hge) =
              Nat.find (exists_renewalTime_interval (t := q.1) (z' := z0) (stages := ω.2)
                (by simp [renewalTime_zero, hz0_hit])) := by
            have hs1 := Nat.find_spec (exists_renewalTime_interval hge)
            have hs2 := Nat.find_spec
              (exists_renewalTime_interval (t := q.1) (z' := z0) (stages := ω.2)
                (by simp [renewalTime_zero, hz0_hit]))
            have hrw1 : renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) ω.1 ω.2 =
                s0 + renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                  (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) z0 ω.2 := by
              change renewalTime _ ω.1 ω.2 = s0 + renewalTime _ (fun _ ↦ .inl i0) ω.2
              rw [renewalTime_eq_add_z0 _ ω.1 ω.2 i0, hrt0]
            have hrw2 : renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit])) + 1)
                ω.1 ω.2 =
                s0 + renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                  (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit])) + 1)
                  z0 ω.2 := by
              change renewalTime _ ω.1 ω.2 = s0 + renewalTime _ (fun _ ↦ .inl i0) ω.2
              rw [renewalTime_eq_add_z0 _ ω.1 ω.2 i0, hrt0]
            refine renewalTime_interval_unique hs1.1 hs1.2 ?_ ?_
            · rw [hrw1]; omega
            · rw [hrw2]; omega
          rw [hidx_eq]
          have hrt_shift : renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
              (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) ω.1 ω.2 =
              s0 + renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) z0 ω.2 := by
            change renewalTime _ ω.1 ω.2 = s0 + renewalTime _ (fun _ ↦ .inl i0) ω.2
            rw [renewalTime_eq_add_z0 _ ω.1 ω.2 i0, hrt0]
          have hk_eq_w' : w' q = w k := by
            dsimp [w']; congr 1; exact Fin.ext hq_val
          rw [← hk_eq_w', ← hq]
          have heq_iff : (k.1 = renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
              (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) ω.1 ω.2) ↔
              (q.1 = renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) z0 ω.2) := by
            omega
          split_ifs with h1 h2 h2'
          · rfl
          · exact absurd (heq_iff.mp h1) h2
          · exact absurd (heq_iff.mpr h2') h1
          · have hsub : k.1 - renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                (z' := z0) (stages := ω.2) (by simp [renewalTime_zero, hz0_hit]))) ω.1 ω.2 - 1 =
                q.1 - renewalTime (Nat.find (exists_renewalTime_interval (t := q.1)
                  (z' := z0) (stages := ω.2)
                  (by simp [renewalTime_zero, hz0_hit]))) z0 ω.2 - 1 := by
              omega
            rw [hsub]
    rw [hprod_eq, reconstructedSampleLaw_def, Measure.prod_prod]
    have htail_meas :
        TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi) S_tail =
          ENNReal.ofReal (piHatI pi i0 * ∏ q : Fin R, P (w' q.castSucc) (w' q.succ)) :=
      stage_product_from_vis hP hpi hH1 w' i0 hw'0
    rw [htail_meas]
    rcases Nat.eq_zero_or_pos s0 with hs0_zero | hs0_pos
    · have hZ_eq : Z_init =
          goodExcursionSet I E ∩ {z' : ℕ → I ⊕ E | firstHitI z' = 1} := by
        ext z'
        simp [Z_init, hs0_zero]
      have hinit_null : initialExcursionLaw hP pi (goodExcursionSet I E)ᶜ = 0 := by
        rw [initialExcursionLaw_def]
        have hpos := piHatE_isPositiveDist hpi.1
        exact chainPathLaw_goodExcursionSet_compl hP hpi hH1
          (fun d ↦ (hpos.1 d).le) hpos.2
      have hZ_congr : initialExcursionLaw hP pi Z_init =
          initialExcursionLaw hP pi {z' : ℕ → I ⊕ E | firstHitI z' = 1} := by
        rw [hZ_eq]
        refine le_antisymm (measure_mono Set.inter_subset_right) ?_
        have hsub : {z' : ℕ → I ⊕ E | firstHitI z' = 1} ⊆
            (goodExcursionSet I E ∩ {z' | firstHitI z' = 1}) ∪ (goodExcursionSet I E)ᶜ := by
          intro z' hz'
          by_cases hg : z' ∈ goodExcursionSet I E
          · exact Or.inl ⟨hg, hz'⟩
          · exact Or.inr hg
        calc
          initialExcursionLaw hP pi {z' | firstHitI z' = 1}
            ≤ initialExcursionLaw hP pi
                ((goodExcursionSet I E ∩ {z' | firstHitI z' = 1}) ∪ (goodExcursionSet I E)ᶜ) :=
              measure_mono hsub
          _ ≤ initialExcursionLaw hP pi (goodExcursionSet I E ∩ {z' | firstHitI z' = 1}) +
                initialExcursionLaw hP pi (goodExcursionSet I E)ᶜ := measure_union_le _ _
          _ = initialExcursionLaw hP pi (goodExcursionSet I E ∩ {z' | firstHitI z' = 1}) := by
              rw [hinit_null, add_zero]
      rw [hZ_congr, initialExcursionLaw_def]
      have hpos := piHatE_isPositiveDist hpi.1
      change chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
        {z' : ℕ → I ⊕ E | firstHitI z' = 1} * _ = _
      rw [chainPathLaw_firstHitI_one hP hpi hH1 (fun d ↦ (hpos.1 d).le) hpos.2]
      have hnn1 : 0 ≤ piMassI pi := (piMassI_pos hpi.1).le
      rw [← ENNReal.ofReal_mul hnn1]
      congr 1
      have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
      have hpi_i0 : piMassI pi * piHatI pi i0 = pi (.inl i0) := by
        simp only [piHatI_apply]
        exact mul_inv_cancel_left₀ hI_pos.ne' _
      have hw0_eq : w 0 = .inl i0 := by
        have hidx : (0 : Fin (N + 1)) = ⟨s0, hs0_lt⟩ := Fin.ext hs0_zero.symm
        rw [hidx, hw_s0]
      have hR_eq : R = N := by dsimp [R]; omega
      have hprod_w : (∏ q : Fin R, P (w' q.castSucc) (w' q.succ)) =
          ∏ k : Fin N, P (w k.castSucc) (w k.succ) := by
        rw [← Equiv.prod_comp (finCongr hR_eq.symm)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have h1 : w' ((finCongr hR_eq.symm) k).castSucc = w k.castSucc := by
          dsimp [w']; congr 1; ext; dsimp; omega
        have h2 : w' ((finCongr hR_eq.symm) k).succ = w k.succ := by
          dsimp [w']; congr 1; ext; dsimp; omega
        rw [h1, h2]
      rw [hw0_eq, hprod_w, ← mul_assoc, hpi_i0]
    · set M0 := s0 - 1
      set d0 : Fin (M0 + 1) → E := fun t ↦
        (w ⟨t.1, by have ht := t.2; omega⟩).getRight (hs0_min t.1 (by have ht := t.2; omega))
      have hd0_eq : ∀ t : Fin (M0 + 1),
          w ⟨t.1, by have ht := t.2; omega⟩ = .inr (d0 t) := fun t ↦ by
        have hr := hs0_min t.1 (by have ht := t.2; omega)
        cases hwt : w ⟨t.1, by have ht := t.2; omega⟩ with
        | inl i => simp [hwt] at hr
        | inr e => simp [d0, hwt]
      have hZ_eq : Z_init =
          goodExcursionSet I E ∩
            {z' : ℕ → I ⊕ E | firstHitI z' = M0 + 2 ∧
              ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)} := by
        ext z'
        simp only [Z_init, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hg, hh, ht⟩
          refine ⟨hg, by omega, fun r ↦ ?_⟩
          rw [ht ⟨r.1, by have hr := r.2; omega⟩, hd0_eq r]
        · rintro ⟨hg, hh, hr⟩
          refine ⟨hg, by omega, fun t ↦ ?_⟩
          rw [hr ⟨t.1, by omega⟩, hd0_eq ⟨t.1, by omega⟩]
      rw [hZ_eq, initialExcursionLaw_def]
      have hpos := piHatE_isPositiveDist hpi.1
      have hZ_null : chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
          (goodExcursionSet I E)ᶜ = 0 :=
        chainPathLaw_goodExcursionSet_compl hP hpi hH1 (fun d ↦ (hpos.1 d).le) hpos.2
      have hZ_congr : chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
          (goodExcursionSet I E ∩
            {z' | firstHitI z' = M0 + 2 ∧ ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)}) =
          chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
            {z' | firstHitI z' = M0 + 2 ∧ ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)} := by
        refine le_antisymm (measure_mono Set.inter_subset_right) ?_
        have hsub : {z' : ℕ → I ⊕ E | firstHitI z' = M0 + 2 ∧
            ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)} ⊆
            (goodExcursionSet I E ∩
              {z' | firstHitI z' = M0 + 2 ∧ ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)}) ∪
              (goodExcursionSet I E)ᶜ := by
          intro z' hz'
          by_cases hg : z' ∈ goodExcursionSet I E
          · exact Or.inl ⟨hg, hz'⟩
          · exact Or.inr hg
        calc
          chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
              {z' | firstHitI z' = M0 + 2 ∧ ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)}
            ≤ chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
                ((goodExcursionSet I E ∩
                  {z' | firstHitI z' = M0 + 2 ∧ ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)}) ∪
                  (goodExcursionSet I E)ᶜ) := measure_mono hsub
          _ ≤ chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
                (goodExcursionSet I E ∩
                  {z' | firstHitI z' = M0 + 2 ∧ ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)}) +
                chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
                  (goodExcursionSet I E)ᶜ := measure_union_le _ _
          _ = chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
                (goodExcursionSet I E ∩
                  {z' | firstHitI z' = M0 + 2 ∧
                    ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)}) := by
              rw [hZ_null, add_zero]
      change chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
          (goodExcursionSet I E ∩
            {z' | firstHitI z' = M0 + 2 ∧ ∀ r : Fin (M0 + 1), z' (r.1 + 1) = .inr (d0 r)}) * _ = _
      rw [hZ_congr, chainPathLaw_firstHitI_succ_succ hP hpi hH1 (fun d ↦ (hpos.1 d).le) M0 d0]
      have hnn1 : 0 ≤ (∑ d₀ : E, piHatE pi d₀ * blockEE P d₀ (d0 0)) *
          (∏ r : Fin M0, blockEE P (d0 r.castSucc) (d0 r.succ)) * piMassI pi :=
        mul_nonneg (mul_nonneg (Finset.sum_nonneg fun d₀ _ ↦ mul_nonneg (hpos.1 d₀).le (hP.1 _ _))
          (Finset.prod_nonneg fun r _ ↦ hP.1 _ _)) (piMassI_pos hpi.1).le
      rw [← ENNReal.ofReal_mul hnn1]
      congr 1
      have hI_pos : 0 < piMassI pi := piMassI_pos hpi.1
      have hpi_i0 : piMassI pi * piHatI pi i0 = pi (.inl i0) := by
        simp only [piHatI_apply]
        exact mul_inv_cancel_left₀ hI_pos.ne' _
      have hw0_eq : w 0 = .inr (d0 0) := hd0_eq 0
      have hseg_init := pathProd_segment_init P w d0 (by omega) hs0_lt hd0_eq
      rw [hw_s0, hH1 (d0 (Fin.last M0)) i0] at hseg_init
      have hseg_tail : (∏ q : Fin R, P (w' q.castSucc) (w' q.succ)) = pathProd P w s0 N := by
        rw [pathProd_def]
        have hshift : Finset.Ico s0 N =
            Finset.image (fun j : ℕ ↦ j + s0) (Finset.range R) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hx
            exact ⟨x - s0, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            omega
        rw [hshift, Finset.prod_image (fun x _ y _ hxy ↦ by omega), ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hk : q.1 + s0 + 1 < N + 1 := by omega
        rw [dite_eq_left_of_eq_true (eq_true hk)]
        have hw1 : w' q.castSucc = w ⟨q.1 + s0, by omega⟩ := by
          dsimp [w']; congr 1; ext; dsimp; omega
        have hw2 : w' q.succ = w ⟨q.1 + s0 + 1, hk⟩ := by
          dsimp [w']; congr 1; ext; dsimp; omega
        rw [hw1, hw2]
      rw [sum_piHatE_mul_blockEE hpi.1 hH2 (d0 0), ← hw0_eq, hseg_tail]
      calc
        pi (w 0) * (∏ r : Fin M0, blockEE P (d0 r.castSucc) (d0 r.succ)) * piMassI pi *
            (piHatI pi i0 * pathProd P w s0 N)
          = pi (w 0) * ((∏ r : Fin M0, blockEE P (d0 r.castSucc) (d0 r.succ)) *
              pi (.inl i0)) * pathProd P w s0 N := by
            rw [← hpi_i0]; ring
        _ = pi (w 0) * (pathProd P w 0 s0 * pathProd P w s0 N) := by
            rw [← hseg_init, mul_assoc]
        _ = pi (w 0) * ∏ k : Fin N, P (w k.castSucc) (w k.succ) := by
            rw [pathProd_mul_consecutive P w (Nat.zero_le s0) (Nat.le_of_lt_succ hs0_lt),
              pathProd_zero_eq_finProd]
  · push Not at hex_vis
    have hall_right : ∀ k : Fin (N + 1), (w k).isRight := fun k ↦ by
      cases hwk : w k with
      | inl i => exact absurd (by simp [hwk]) (hex_vis k)
      | inr d => simp
    let d : Fin (N + 1) → E := fun k ↦ (w k).getRight (hall_right k)
    have hd_eq : ∀ k : Fin (N + 1), w k = .inr (d k) := fun k ↦ by
      have hr := hall_right k
      cases hwk : w k with
      | inl i => simp [hwk] at hr
      | inr e => simp [d, hwk]
    have hprod_eq : goodSampleSet I E ∩ cylSet =
        (goodExcursionSet I E ∩ {z' : ℕ → I ⊕ E | ∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)}) ×ˢ
          {σ : ℕ → RenewalStage I E | ∀ n : ℕ, σ n ∈ goodStageSet I E} := by
      ext ω
      simp only [mem_goodSampleSet_iff, cylSet, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hg1, hg2⟩, hw_all⟩
        have hlt0 : N < renewalTime 0 ω.1 ω.2 := by
          by_contra hle
          push Not at hle
          have hrt_left := (reconstructedProcess_isLeft_iff_exists_renewalTime
            ⟨hg1, hg2⟩ (renewalTime 0 ω.1 ω.2)).mpr ⟨0, rfl⟩
          have hw_r := hall_right ⟨renewalTime 0 ω.1 ω.2, by omega⟩
          have hweq := hw_all ⟨renewalTime 0 ω.1 ω.2, by omega⟩
          dsimp only at hweq
          rw [← hweq] at hw_r
          cases hrp : reconstructedProcess (renewalTime 0 ω.1 ω.2) ω <;>
            simp [hrp] at hrt_left hw_r
        refine ⟨⟨hg1, fun k ↦ ?_⟩, hg2⟩
        have h := hw_all k
        rw [reconstructedProcess_lt_renewalTime_zero (by omega), hd_eq k] at h
        exact h
      · rintro ⟨⟨hg1, hz'⟩, hg2⟩
        have hhit_gt : N + 1 < firstHitI ω.1 :=
          lt_firstHitI_of_isRight_of_exists hg1.1 fun j hj1 hjb ↦ by
            have hzj := hz' ⟨j - 1, by omega⟩
            have hidx : j - 1 + 1 = j := by omega
            rw [hidx] at hzj
            rw [hzj]; simp
        have hrt0 : N < renewalTime 0 ω.1 ω.2 := by
          rw [renewalTime_zero]; omega
        refine ⟨⟨hg1, hg2⟩, fun k ↦ ?_⟩
        rw [reconstructedProcess_lt_renewalTime_zero (by omega), hz' k, hd_eq k]
    rw [hprod_eq, reconstructedSampleLaw_def, Measure.prod_prod]
    have hstage_meas :
        MeasurableSet {σ : ℕ → RenewalStage I E | ∀ n : ℕ, σ n ∈ goodStageSet I E} := by
      have heq : {σ : ℕ → RenewalStage I E | ∀ n : ℕ, σ n ∈ goodStageSet I E} =
          ⋂ n : ℕ, (fun σ : ℕ → RenewalStage I E ↦ σ n) ⁻¹' goodStageSet I E := by
        ext σ; simp
      rw [heq]
      exact MeasurableSet.iInter fun n ↦ measurableSet_goodStageSet.preimage (measurable_pi_apply n)
    have hstage_compl_null :
        TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
            {σ : ℕ → RenewalStage I E | ∀ n : ℕ, σ n ∈ goodStageSet I E}ᶜ = 0 := by
      have hceq : ({σ : ℕ → RenewalStage I E | ∀ n : ℕ, σ n ∈ goodStageSet I E}ᶜ :
          Set (ℕ → RenewalStage I E)) =
          {σ : ℕ → RenewalStage I E | ¬ ∀ n : ℕ, σ n ∉ (goodStageSet I E)ᶜ} := by
        ext σ; simp
      rw [hceq]
      exact stageMarkov_ae_event hP hpi.1 measurableSet_goodStageSet.compl
        (stageStepMeasure_goodStageSet_compl hP hpi hH1)
    have hstage_one :
        TauCeti.Probability.markovChainLaw (initStageMeasure hP pi) (stageKernel hP pi)
            {σ : ℕ → RenewalStage I E | ∀ n : ℕ, σ n ∈ goodStageSet I E} = 1 := by
      exact (prob_compl_eq_zero_iff hstage_meas).mp hstage_compl_null
    rw [hstage_one, mul_one, initialExcursionLaw_def]
    have hpos := piHatE_isPositiveDist hpi.1
    have hZ_null : chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
        (goodExcursionSet I E)ᶜ = 0 :=
      chainPathLaw_goodExcursionSet_compl hP hpi hH1 (fun e ↦ (hpos.1 e).le) hpos.2
    have hZ_congr : chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
        (goodExcursionSet I E ∩
          {z' : ℕ → I ⊕ E | ∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)}) =
        chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
          {z' : ℕ → I ⊕ E | (∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)) ∧
            ∃ m : ℕ, 1 ≤ m ∧ (z' m).isLeft} := by
      refine le_antisymm ?_ ?_
      · refine measure_mono fun z' hz' ↦ ⟨hz'.2, hz'.1.1⟩
      · have hsub : {z' : ℕ → I ⊕ E | (∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)) ∧
            ∃ m : ℕ, 1 ≤ m ∧ (z' m).isLeft} ⊆
            (goodExcursionSet I E ∩
              {z' | ∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)}) ∪
              (goodExcursionSet I E)ᶜ := by
          intro z' ⟨hk, hex⟩
          by_cases hg : z' ∈ goodExcursionSet I E
          · exact Or.inl ⟨hg, hk⟩
          · exact Or.inr hg
        calc
          chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
              {z' | (∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)) ∧
                ∃ m : ℕ, 1 ≤ m ∧ (z' m).isLeft}
            ≤ chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
                ((goodExcursionSet I E ∩
                  {z' | ∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)}) ∪
                  (goodExcursionSet I E)ᶜ) := measure_mono hsub
          _ ≤ chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
                (goodExcursionSet I E ∩
                  {z' | ∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)}) +
                chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
                  (goodExcursionSet I E)ᶜ := measure_union_le _ _
          _ = chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
                (goodExcursionSet I E ∩
                  {z' | ∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)}) := by
              rw [hZ_null, add_zero]
    change chainPathLaw hP (Sum.elim (fun _ : I ↦ (0 : ℝ)) (piHatE pi))
        (goodExcursionSet I E ∩ {z' | ∀ k : Fin (N + 1), z' (k.1 + 1) = .inr (d k)}) = _
    rw [hZ_congr, chainPathLaw_inr_tail_eq hP hpi hH1 (fun e ↦ (hpos.1 e).le) hpos.2 N d,
      sum_piHatE_mul_blockEE hpi.1 hH2 (d 0), ← hd_eq 0]
    congr 1
    refine congrArg (pi (w 0) * ·) ?_
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hd_eq k.castSucc, hd_eq k.succ, blockEE_apply]

/-- **Theorem 4.1**: the spliced renewal-excursion process $W$ has law
`chainPathLaw hP pi` on `ℕ → I ⊕ E`. -/
theorem reconstructedProcess_hasLaw_chainPathLaw [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) :
    HasLaw (fun ω (n : ℕ) ↦ reconstructedProcess n ω)
      (chainPathLaw hP pi) (reconstructedSampleLaw hP hpi.1) where
  aemeasurable := (measurable_pi_iff.mpr fun n ↦ measurable_reconstructedProcess n).aemeasurable
  map_eq := by
    classical
    have := stageKernel_isMarkov hP hpi.1
    have := initialExcursionLaw_isProbability hP hpi.1
    have := initStageMeasure_isProbability hP hpi.1
    have := reconstructedSampleLaw_isProbability hP hpi.1
    have hmeas_proc : Measurable fun ω (n : ℕ) ↦ reconstructedProcess (I := I) (E := E) n ω :=
      measurable_pi_iff.mpr fun n ↦ measurable_reconstructedProcess n
    refine TauCeti.Probability.measure_eq_of_fin_marginals_eq fun n S _ ↦ ?_
    rcases n with _ | N
    · have h_sub : Subsingleton (Fin 0 → I ⊕ E) :=
        ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
      rcases Set.eq_empty_or_nonempty S with rfl | ⟨w₀, hw₀⟩
      · simp
      · have hS_univ : S = Set.univ :=
          Set.eq_univ_of_forall fun w ↦ Subsingleton.elim w w₀ ▸ hw₀
        rw [hS_univ]
        have := chainPathLaw_isProbability_of_sum_eq_one hP
          (fun a ↦ (hpi.1 a).le) hpi.2
        rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj 0) hmeas_proc,
          Measure.map_apply ((TauCeti.Probability.measurable_prefixProj 0).comp hmeas_proc)
            MeasurableSet.univ,
          Measure.map_apply (TauCeti.Probability.measurable_prefixProj 0) MeasurableSet.univ]
        simp
    · have hS_eq : S = ⋃ w ∈ S.toFinset, ({w} : Set (Fin (N + 1) → I ⊕ E)) := by
        ext w; simp
      rw [hS_eq]
      have hdisj : (S.toFinset : Set (Fin (N + 1) → I ⊕ E)).PairwiseDisjoint
          fun w ↦ ({w} : Set (Fin (N + 1) → I ⊕ E)) := by
        intro w₁ _ w₂ _ hne
        exact Set.disjoint_singleton.mpr hne
      rw [measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_singleton w),
        measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_singleton w)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hpre1 : ((TauCeti.Probability.prefixProj (I ⊕ E) (N + 1) ∘
          fun ω (k : ℕ) ↦ reconstructedProcess k ω) ⁻¹' {w}) =
          {ω : ReconstructionSample I E | ∀ k : Fin (N + 1), reconstructedProcess k.1 ω = w k} := by
        ext ω; simp [TauCeti.Probability.prefixProj_apply, funext_iff]
      have hpre2 : (TauCeti.Probability.prefixProj (I ⊕ E) (N + 1) ⁻¹' {w}) =
          {z : ℕ → I ⊕ E | ∀ k : Fin (N + 1), z k.1 = w k} := by
        ext z; simp [TauCeti.Probability.prefixProj_apply, funext_iff]
      rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj (N + 1)) hmeas_proc,
        Measure.map_apply ((TauCeti.Probability.measurable_prefixProj (N + 1)).comp hmeas_proc)
          (measurableSet_singleton w), hpre1,
        Measure.map_apply (TauCeti.Probability.measurable_prefixProj (N + 1))
          (measurableSet_singleton w), hpre2,
        reconstructedProcess_prefixLaw_singleton hP hpi hH1 hH2 N w,
        chainPathLaw_prefix_singleton hP (fun a ↦ (hpi.1 a).le) N w]

/-- **Theorem 4.1**: the induced path law of the spliced renewal-excursion
process $W$ equals `chainPathLaw hP pi`. -/
theorem reconstructedChainLaw_eq_chainPathLaw [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace (I ⊕ E)] [MeasurableSingletonClass (I ⊕ E)] [Nonempty I] [Nonempty E]
    {P : Matrix (I ⊕ E) (I ⊕ E) ℝ} (hP : IsStochasticMatrix P)
    {pi : I ⊕ E → ℝ} (hpi : IsPositiveDist pi)
    (hH1 : SatisfiesH1 P pi) (hH2 : SatisfiesH2 P pi) :
    reconstructedPathLaw hP hpi.1 = chainPathLaw hP pi := by
  rw [reconstructedPathLaw_def, TauCeti.Probability.pathLaw_def]
  exact (reconstructedProcess_hasLaw_chainPathLaw hP hpi hH1 hH2).map_eq

end Theorem4_1

end Papers.arxiv_2402_14019
