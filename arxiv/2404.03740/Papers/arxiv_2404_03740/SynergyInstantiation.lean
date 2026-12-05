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

public import Papers.arxiv_2404_03740.MartingaleConcentration
public import Papers.arxiv_2404_03740.RobustSaturation

/-!
# Multi-Objective Strictly Weak-Submodular Instantiation for `Random-WSSA`

Constructs a joint non-degenerate `Fin 4` two-objective strictly weak-submodular (`w = 3 / 2 > 1`,
non-submodular) randomized subsampling witness (`|R_t| = 3 < 4`) on
`(Bool, azumaCounterexampleMeasure)` satisfying all hypotheses of `Random-WSSA` simultaneously.

## Main declarations

* `Papers.arxiv_2404_03740.exists_nontrivial_randomWssa_high_prob_witness`

## Source correspondence

Verifies joint satisfiability of `\label{thm:random-wssa}` (`main.tex:876–895`) in the strictly
weak-submodular (`1 < w_f`) randomized multi-objective regime of `arXiv:2404.03740v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03740

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

private noncomputable def wssaWitnessWeights : Fin 2 → Fin 4 → ℝ
  | 0 => ![2, 1, 1, 2]
  | 1 => ![2, 1, 2, 1]

private noncomputable def wssaWitnessObj (i : Fin 2) : Finset (Fin 4) → ℝ :=
  synergySetFn (3 / 2) (wssaWitnessWeights i)

private def wssaWitnessPool (t : ℕ) (b : Bool) : Finset (Fin 4) :=
  match t with
  | 0 => if b then {0} else {1}
  | _ + 1 => if b then {1, 2, 3} else {0, 2, 3}

private lemma wssaWitness_obj_properties :
    let hn : 0 < 2 := by decide
    wssaWitnessObj 0 ≠ wssaWitnessObj 1 ∧
    (∀ i, IsWeakSubmodular (wssaWitnessObj i)) ∧
    (∀ i, wssaWitnessObj i ∅ = 0) ∧
    (∀ i, weakSubmodularityConst (wssaWitnessObj i) = 3 / 2) ∧
    (∀ i, ¬ TauCeti.IsSubmodular (wssaWitnessObj i)) ∧
    worstCaseObj hn wssaWitnessObj Finset.univ = 8 ∧
    0 < bisectRounds 2 (worstCaseObj hn wssaWitnessObj Finset.univ) := by
  have hn : 0 < 2 := by decide
  have hw1 : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have ha_nonneg : ∀ (i : Fin 2) (j : Fin 4), 0 ≤ wssaWitnessWeights i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [wssaWitnessWeights]
  have hf_ws : ∀ i, IsWeakSubmodular (wssaWitnessObj i) := fun i ↦
    isWeakSubmodular_synergySetFn hw1 (ha_nonneg i)
  have hf_empty : ∀ i, wssaWitnessObj i ∅ = 0 := fun i ↦ synergySetFn_empty _ _
  have hf_ne : wssaWitnessObj 0 ≠ wssaWitnessObj 1 := fun heq ↦ by
    have h2 := congrFun heq {2}
    simp [wssaWitnessObj, wssaWitnessWeights] at h2
  have hf_wsc : ∀ i, weakSubmodularityConst (wssaWitnessObj i) = 3 / 2 := fun i ↦ by
    refine le_antisymm (weakSubmodularityConst_synergySetFn_le hw1 (ha_nonneg i)) ?_
    let partner : Fin 4 := if i = 0 then 3 else 2
    have hp_not0 : (0 : Fin 4) ≠ partner := by fin_cases i <;> decide
    have hp_mem : ((∅ : Finset (Fin 4)), ({partner} : Finset (Fin 4)), (0 : Fin 4)) ∈
        weakSubmodularTriples (Fin 4) := by
      rw [mem_weakSubmodularTriples_iff]
      exact ⟨Finset.empty_subset _, by simp [hp_not0]⟩
    rw [(hf_ws i).weakSubmodularityConst_eq_sup_div ⟨_, hp_mem⟩]
    have hm0 : marginalReturn (wssaWitnessObj i) 0 ∅ = 2 := by
      rw [marginalReturn_def, Finset.insert_empty, wssaWitnessObj, synergySetFn_singleton,
        synergySetFn_empty, sub_zero]
      fin_cases i <;> rfl
    have hmT : marginalReturn (wssaWitnessObj i) 0 {partner} = 3 := by
      have hins_ne : (insert (0 : Fin 4) ({partner} : Finset (Fin 4))).Nonempty :=
        Finset.insert_nonempty _ _
      have h0_not : (0 : Fin 4) ∉ ({partner} : Finset (Fin 4)) := by simp [hp_not0]
      have hsum4 : ∑ j ∈ insert (0 : Fin 4) ({partner} : Finset (Fin 4)),
          wssaWitnessWeights i j = 4 := by
        rw [Finset.sum_insert h0_not, Finset.sum_singleton]
        fin_cases i <;> norm_num [partner, wssaWitnessWeights]
      have hsup2 : (insert (0 : Fin 4) ({partner} : Finset (Fin 4))).sup' hins_ne
          (wssaWitnessWeights i) = 2 := by
        refine le_antisymm (Finset.sup'_le hins_ne _ fun j _ ↦ ?_)
          (by have h0w : wssaWitnessWeights i 0 = 2 := by fin_cases i <;> rfl
              exact h0w.symm.trans_le (Finset.le_sup' (wssaWitnessWeights i)
                (Finset.mem_insert_self 0 {partner})))
        fin_cases i <;> fin_cases j <;> norm_num [wssaWitnessWeights]
      have hpart2 : wssaWitnessObj i {partner} = 2 := by
        rw [wssaWitnessObj, synergySetFn_singleton]
        fin_cases i <;> norm_num [partner, wssaWitnessWeights]
      rw [marginalReturn_def, hpart2, wssaWitnessObj, synergySetFn_def,
        dite_eq_left_of_eq_true (eq_true hins_ne), hsum4, hsup2]
      norm_num
    have hrat : marginalReturn (wssaWitnessObj i) 0 {partner} /
        marginalReturn (wssaWitnessObj i) 0 ∅ = 3 / 2 := by rw [hmT, hm0]
    exact hrat.symm.trans_le (Finset.le_sup' (fun p : Finset (Fin 4) × Finset (Fin 4) × Fin 4 ↦
      marginalReturn (wssaWitnessObj i) p.2.2 p.2.1 /
        marginalReturn (wssaWitnessObj i) p.2.2 p.1) hp_mem)
  have hf_notsub : ∀ i, ¬ TauCeti.IsSubmodular (wssaWitnessObj i) := fun i hsub ↦ by
    have hle := weakSubmodularityConst_le_one_of_isSubmodular hsub
    rw [hf_wsc i] at hle; norm_num at hle
  have hfuniv : ∀ i, wssaWitnessObj i Finset.univ = 8 := fun i ↦ by
    rw [wssaWitnessObj, synergySetFn_def, dite_eq_left_of_eq_true (eq_true Finset.univ_nonempty)]
    have hsum6 : ∑ j : Fin 4, wssaWitnessWeights i j = 6 := by
      rw [Fin.sum_univ_four]; fin_cases i <;> norm_num [wssaWitnessWeights]
    have hsup2 : (Finset.univ : Finset (Fin 4)).sup' Finset.univ_nonempty
        (wssaWitnessWeights i) = 2 := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
        (by have h0w : wssaWitnessWeights i 0 = 2 := by fin_cases i <;> rfl
            exact h0w.symm.trans_le (Finset.le_sup' (wssaWitnessWeights i) (Finset.mem_univ 0)))
      fin_cases i <;> fin_cases j <;> norm_num [wssaWitnessWeights]
    rw [hsum6, hsup2]; norm_num
  have hM₀_eq : worstCaseObj hn wssaWitnessObj Finset.univ = 8 :=
    le_antisymm ((worstCaseObj_le hn wssaWitnessObj Finset.univ 0).trans_eq (hfuniv 0))
      (le_worstCaseObj_iff.mpr fun i ↦ (hfuniv i).symm.le)
  have hP_pos : 0 < bisectRounds 2 (worstCaseObj hn wssaWitnessObj Finset.univ) := by
    rw [hM₀_eq, bisectRounds_pos_iff hn]; norm_num
  exact ⟨hf_ne, hf_ws, hf_empty, hf_wsc, hf_notsub, hM₀_eq, hP_pos⟩

private lemma wssaWitness_stepEff_properties :
    (∀ t b, (wssaWitnessPool t b).card < 4) ∧
    drgStepEff (avgTruncSetFn wssaWitnessObj 4) (fun _ ↦ 1) 4
        (fun s ↦ wssaWitnessPool s true) 0 = 1 ∧
    drgStepEff (avgTruncSetFn wssaWitnessObj 4) (fun _ ↦ 1) 4
        (fun s ↦ wssaWitnessPool s false) 0 = 1 / 2 ∧
    (∀ (k : ℝ) (b : Bool),
      1 / 2 * (drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s true) 0 +
        drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s false) 0) ≥ 3 / 4 ∧
      ∀ t, 1 ≤ t → t < 4 →
        t < drgSteps (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s b) →
        drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s b) t = 1) := by
  have hn : 0 < 2 := by decide
  have hf_empty : ∀ i, wssaWitnessObj i ∅ = 0 := fun i ↦ synergySetFn_empty _ _
  have hpool_card : ∀ t b, (wssaWitnessPool t b).card < 4 := fun t b ↦ by
    cases t <;> dsimp only [wssaWitnessPool] <;> cases b <;> decide
  have heff0_formula : ∀ (k : ℝ) (b : Bool),
      drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
        (fun s ↦ wssaWitnessPool s b) 0 =
        if 0 < k then (if b then 1 else min 1 k / min 2 k) else 1 := fun k b ↦ by
    let g := avgTruncSetFn wssaWitnessObj k
    have hrem : (Finset.univ \ drgSeq g (fun _ ↦ 1) k
        (fun s ↦ wssaWitnessPool s b) 0).Nonempty := by simp [Finset.univ_nonempty]
    let x0 : Fin 4 := if b then 0 else 1
    have hpick : drgPick g (fun _ ↦ 1) (wssaWitnessPool 0 b)
        (drgSeq g (fun _ ↦ 1) k (fun s ↦ wssaWitnessPool s b) 0) hrem = x0 := by
      have hch := drgChoice_of_singleton (f := g) (c := fun _ ↦ 1) (A := k)
        (R := fun s ↦ wssaWitnessPool s b) (t := 0) (x := x0)
        (by cases b <;> rfl) (by simp)
      rwa [drgChoice_eq_drgPick] at hch
    have hg_sing : ∀ j : Fin 4, g {j} =
        (2 : ℝ)⁻¹ * (min (wssaWitnessWeights 0 j) k + min (wssaWitnessWeights 1 j) k) := fun j ↦ by
      dsimp only [g]; rw [avgTruncSetFn_apply, Fin.sum_univ_two]; simp [wssaWitnessObj]
    have hg0 : g {0} = min 2 k := by rw [hg_sing 0]; simp [wssaWitnessWeights]; ring
    have hg1 : g {1} = min 1 k := by rw [hg_sing 1]; simp [wssaWitnessWeights]; ring
    have hg_le0 : ∀ j : Fin 4, g {j} ≤ min 2 k := fun j ↦ by
      rw [hg_sing j]
      have h0j : min (wssaWitnessWeights 0 j) k ≤ min 2 k :=
        min_le_min_right k (by fin_cases j <;> norm_num [wssaWitnessWeights])
      have h1j : min (wssaWitnessWeights 1 j) k ≤ min 2 k :=
        min_le_min_right k (by fin_cases j <;> norm_num [wssaWitnessWeights])
      linarith
    rcases lt_or_ge 0 k with hk_pos | hk_nonpos
    · have hg_emp : g ∅ = 0 := avgTruncSetFn_empty hf_empty hk_pos.le
      have hmin2_pos : 0 < min (2 : ℝ) k := lt_min (by norm_num) hk_pos
      have hmax : (Finset.univ \ drgSeq g (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s b) 0).sup' hrem
          (fun j ↦ marginalReturn g j (drgSeq g (fun _ ↦ 1) k
            (fun s ↦ wssaWitnessPool s b) 0) / 1) = min 2 k := by
        simp only [drgSeq_zero, Finset.sdiff_empty, div_one,
          marginalReturn_empty_of_map_empty hg_emp]
        exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hg_le0 j)
          (hg0.symm.trans_le (Finset.le_sup' (fun j ↦ g {j}) (Finset.mem_univ 0)))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk_pos h, drgStepEff_def]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hrem), hmax,
        dite_eq_left_of_eq_true (eq_true hmin2_pos), hpick, drgSeq_zero,
        marginalReturn_empty_of_map_empty hg_emp, div_one]
      cases b <;> [simp [x0, hg1]; simp [x0, hg0, div_self hmin2_pos.ne']]
    · have hg_emp_k : g ∅ = k := by
        dsimp only [g]; rw [avgTruncSetFn_apply, Fin.sum_univ_two]
        simp [hf_empty, min_eq_right hk_nonpos]; ring
      have hmax_nonpos : ¬ (0 < (Finset.univ \ drgSeq g (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s b) 0).sup' hrem
          (fun j ↦ marginalReturn g j (drgSeq g (fun _ ↦ 1) k
            (fun s ↦ wssaWitnessPool s b) 0) / 1)) := by
        rw [not_lt]
        refine Finset.sup'_le hrem _ fun j _ ↦ ?_
        rw [drgSeq_zero, div_one, marginalReturn_def, Finset.insert_empty, hg_emp_k]
        exact sub_nonpos.mpr (avgTruncSetFn_le hn wssaWitnessObj k {j})
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk_nonpos), drgStepEff_def]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hrem), dite_eq_right_of_eq_false (eq_false hmax_nonpos)]
  refine ⟨hpool_card, by rw [heff0_formula 4 true]; norm_num,
    by rw [heff0_formula 4 false]; norm_num, fun k b ↦ ⟨?_, fun t ht1 _ ht_steps ↦ ?_⟩⟩
  · rw [heff0_formula k true, heff0_formula k false]
    rcases lt_or_ge 0 k with hk_pos | hk_nonpos
    · simp only [hk_pos, Bool.false_eq_true, ↓reduceIte]
      have hhalf : (1 / 2 : ℝ) ≤ min 1 k / min 2 k := by
        have hm2_pos : 0 < min (2 : ℝ) k := lt_min (by norm_num) hk_pos
        rw [le_div_iff₀ hm2_pos]
        rcases le_or_gt k 1 with hk1 | hk1
        · rw [min_eq_right hk1, min_eq_right (hk1.trans (by norm_num))]; linarith
        · rw [min_eq_left hk1.le]; linarith [min_le_left 2 k]
      linarith
    · simp only [not_lt.mpr hk_nonpos, ↓reduceIte]; norm_num
  · let g := avgTruncSetFn wssaWitnessObj k
    have h0_steps : 0 < drgSteps g (fun _ ↦ 1) k (fun s ↦ wssaWitnessPool s b) :=
      Nat.zero_lt_of_lt (lt_of_le_of_lt ht1 ht_steps)
    let x0 : Fin 4 := if b then 0 else 1
    have hS1 : drgSeq g (fun _ ↦ 1) k (fun s ↦ wssaWitnessPool s b) 1 = {x0} := by
      rw [drgSeq_succ_of_lt_drgSteps h0_steps, drgSeq_zero,
        drgChoice_of_singleton (x := x0) (by cases b <;> rfl) (by simp), Finset.insert_empty]
    have hx0_mem : x0 ∈ drgSeq g (fun _ ↦ 1) k (fun s ↦ wssaWitnessPool s b) t :=
      drgSeq_mono g (fun _ ↦ 1) k (fun s ↦ wssaWitnessPool s b) ht1
        (hS1 ▸ Finset.mem_singleton_self x0)
    obtain ⟨_, hrem⟩ := lt_drgSteps_iff.mp ht_steps
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht1
    have hpool_eq : wssaWitnessPool (1 + s) b = Finset.univ \ {x0} := by
      rw [Nat.add_comm 1 s]; dsimp only [wssaWitnessPool, x0]; cases b <;> decide
    have hsub : Finset.univ \ drgSeq g (fun _ ↦ 1) k (fun s ↦ wssaWitnessPool s b) (1 + s) ⊆
        wssaWitnessPool (1 + s) b := by
      rw [hpool_eq]
      exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
        (Finset.singleton_subset_iff.mpr hx0_mem)
    have hdp : drgPool (wssaWitnessPool (1 + s) b)
        (Finset.univ \ drgSeq g (fun _ ↦ 1) k (fun s ↦ wssaWitnessPool s b) (1 + s)) =
        Finset.univ \ drgSeq g (fun _ ↦ 1) k (fun s ↦ wssaWitnessPool s b) (1 + s) := by
      rw [drgPool_def, Finset.inter_eq_right.mpr hsub, ite_eq_left_iff.mpr fun h ↦ absurd hrem h]
    have hpick_max : marginalReturn g (drgPick g (fun _ ↦ 1) (wssaWitnessPool (1 + s) b) _ hrem)
        _ / 1 = (Finset.univ \ drgSeq g (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s b) (1 + s)).sup' hrem
          (fun j ↦ marginalReturn g j _ / 1) :=
      le_antisymm
        (Finset.le_sup' (fun j ↦ marginalReturn g j _ / 1)
          (drgPick_mem_sdiff g (fun _ ↦ 1) (wssaWitnessPool (1 + s) b) _ hrem))
        (Finset.sup'_le hrem _ fun j hj ↦
          le_drgPick_ratio g (fun _ ↦ 1) (wssaWitnessPool (1 + s) b) _ hrem
            (by rw [hdp]; exact hj))
    rw [drgStepEff_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hrem)]
    split_ifs with hmax
    · exact (congrArg (· / _) hpick_max).trans (div_self hmax.ne')
    · rfl

/-- **Joint non-degenerate multi-objective weak-submodular randomized witness**: on `E = Fin 4`
with `n = 2` distinct strictly weak-submodular synergy objectives (`weakSubmodularityConst = 3 / 2`,
neither objective submodular), positive budget `B = 1` (`0 < bisectRounds`), and genuine random
subsampling `(R t b).card < 4` over `(Bool, azumaCounterexampleMeasure)` with fluctuating initial
step efficiency (`1` vs `1 / 2`) around mean `μ = 3 / 4`, all hypotheses of both
`measureReal_randomWssaRun_const_cost_ge` and `measureReal_randomWssaRun_cost_ge` hold
simultaneously. -/
theorem exists_nontrivial_randomWssa_high_prob_witness :
    ∃ (hn : 0 < 2) (P : Measure Bool)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : Fin 2 → Finset (Fin 4) → ℝ) (c₀ B W μ : ℝ)
      (R : ℕ → Bool → Finset (Fin 4)),
      IsProbabilityMeasure P ∧
      f 0 ≠ f 1 ∧
      (∀ i, IsWeakSubmodular (f i)) ∧
      (∀ i, f i ∅ = 0) ∧
      1 < W ∧
      (∀ i, weakSubmodularityConst (f i) = W) ∧
      (∀ i, ¬ TauCeti.IsSubmodular (f i)) ∧
      0 < c₀ ∧ 0 < B ∧ 0 < μ ∧ μ ≤ 1 ∧
      0 < bisectRounds 2 (worstCaseObj hn f Finset.univ) ∧
      IsAdaptedPoolSeq ℱ R ∧
      (∀ t ω, (R t ω).card < 4) ∧
      drgStepEff (avgTruncSetFn f 4) (fun _ ↦ c₀) 4 (fun s ↦ R s true) 0 ≠
        drgStepEff (avgTruncSetFn f 4) (fun _ ↦ c₀) 4 (fun s ↦ R s false) 0 ∧
      (∀ k ∈ bisectQuerySet 2 (worstCaseObj hn f Finset.univ),
        ∀ t < Fintype.card (Fin 4), ∀ᵐ ω ∂P,
          t < drgSteps (avgTruncSetFn f k) (fun _ ↦ c₀) k (fun s ↦ R s ω) →
          μ ≤ P[fun ω' ↦ drgStepEff (avgTruncSetFn f k) (fun _ ↦ c₀) k
            (fun s ↦ R s ω') t | ℱ t] ω) ∧
      (∀ (δ α : ℝ) (hB0 : 0 ≤ B), 0 < δ → δ < 1 → 1 ≤ α →
        ((W / μ) * (1 + ((Fintype.card (Fin 4) : ℝ) - 1) * Real.log W +
          Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f)) +
          1 / (μ * B) *
            Real.sqrt (1 / 2 * Real.log (1 / δ) *
              setCostSq (fun _ : Fin 4 ↦ c₀) Finset.univ) ≤ α) →
        let P_rounds := bisectRounds 2 (worstCaseObj hn f Finset.univ)
        let P_pi := Measure.pi (fun _ : Fin P_rounds ↦ P)
        let c : Fin 4 → ℝ := fun _ ↦ c₀
        (1 - δ) ^ P_rounds ≤ P_pi.real {ω : Fin P_rounds → Bool |
          let S_hat := randomWssaRun hn f c B α (fun p t ↦ R t (ω p))
          setCost c S_hat ≤ α * B ∧
            robustBudgetOpt hn f c hB0 - 1 / (2 : ℝ) < worstCaseObj hn f S_hat}) ∧
      (∀ (δ α : ℝ) (hB0 : 0 ≤ B), 0 < δ → δ < 1 → 1 ≤ α →
        ((W / μ) * (1 + ((Fintype.card (Fin 4) : ℝ) - 1) * Real.log W +
          Real.log (maxObjSingletonVal hn f / bisectMinPosGain hn f)) +
          1 / (μ * B) * maxCost (fun _ : Fin 4 ↦ c₀) *
            Real.sqrt ((Fintype.card (Fin 4) : ℝ) / 2 * Real.log (1 / δ)) ≤ α) →
        let P_rounds := bisectRounds 2 (worstCaseObj hn f Finset.univ)
        let P_pi := Measure.pi (fun _ : Fin P_rounds ↦ P)
        let c : Fin 4 → ℝ := fun _ ↦ c₀
        (1 - δ) ^ P_rounds ≤ P_pi.real {ω : Fin P_rounds → Bool |
          let S_hat := randomWssaRun hn f c B α (fun p t ↦ R t (ω p))
          setCost c S_hat ≤ α * B ∧
            robustBudgetOpt hn f c hB0 - 1 / (2 : ℝ) < worstCaseObj hn f S_hat}) := by
  have hn : 0 < 2 := by decide
  obtain ⟨hf_ne, hf_ws, hf_empty, hf_wsc, hf_notsub, _, hP_pos⟩ := wssaWitness_obj_properties
  obtain ⟨hpool_card, heff_true, heff_false, heff_all⟩ := wssaWitness_stepEff_properties
  let ℱ := processFiltration azumaCounterexampleObs measurable_azumaCounterexampleObs
  have hR_adp : IsAdaptedPoolSeq ℱ wssaWitnessPool := fun t s ↦ by
    have hsm : StronglyMeasurable[ℱ (t + 1)]
        (fun b : Bool ↦ if wssaWitnessPool t b = s then (1 : ℝ) else 0) :=
      stronglyMeasurable_azumaCounterexampleObs_succ _ t
    have hpre : {ω | wssaWitnessPool t ω = s} =
        (fun b : Bool ↦ if wssaWitnessPool t b = s then (1 : ℝ) else 0) ⁻¹' {1} := by ext b; simp
    rw [hpre]
    exact hsm.measurable (measurableSet_singleton 1)
  have hdrift : ∀ k ∈ bisectQuerySet 2 (worstCaseObj hn wssaWitnessObj Finset.univ),
      ∀ t < Fintype.card (Fin 4), ∀ᵐ ω ∂azumaCounterexampleMeasure,
        t < drgSteps (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s ω) →
        3 / 4 ≤ azumaCounterexampleMeasure[fun ω' ↦
          drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
            (fun s ↦ wssaWitnessPool s ω') t | ℱ t] ω := by
    intro k _ t ht
    cases t with
    | zero =>
      rw [show ℱ 0 = ⊥ from processFiltration_azumaCounterexampleObs_zero, condExp_bot]
      refine ae_of_all _ fun _ _ ↦ ?_
      rw [azumaCounterexampleMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
      dsimp only; norm_num [smul_eq_mul]; linarith [(heff_all k true).1]
    | succ t' =>
      have hsm : StronglyMeasurable[ℱ (t' + 1)] (fun ω' ↦
          drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
            (fun s ↦ wssaWitnessPool s ω') (t' + 1)) :=
        stronglyMeasurable_azumaCounterexampleObs_succ _ t'
      have hint : Integrable (fun ω' ↦
          drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
            (fun s ↦ wssaWitnessPool s ω') (t' + 1)) azumaCounterexampleMeasure := by
        rw [azumaCounterexampleMeasure_def]
        exact ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
      rw [condExp_of_stronglyMeasurable (ℱ.le (t' + 1)) hsm hint]
      refine ae_of_all _ fun ω hlt ↦ ?_
      linarith [(heff_all k ω).2 (t' + 1) (Nat.succ_le_succ (Nat.zero_le t')) ht hlt]
  have hdrift_cost : ∀ k ∈ bisectQuerySet 2 (worstCaseObj hn wssaWitnessObj Finset.univ),
      ∀ t < Fintype.card (Fin 4), ∀ _hE : Nonempty (Fin 4), ∀ᵐ ω ∂azumaCounterexampleMeasure,
        t < drgSteps (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s ω) →
        0 ≤ azumaCounterexampleMeasure[fun ω' ↦
          (1 : ℝ) * (drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
            (fun s ↦ wssaWitnessPool s ω') t - 3 / 4) | ℱ t] ω := by
    intro k hk t ht _
    have hint_η : Integrable (fun ω' ↦
        drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
          (fun s ↦ wssaWitnessPool s ω') t) azumaCounterexampleMeasure := by
      rw [azumaCounterexampleMeasure_def]
      exact ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
    have hsub := condExp_sub (μ := azumaCounterexampleMeasure) hint_η
      (integrable_const (3 / 4 : ℝ)) (ℱ t)
    filter_upwards [hdrift k hk t ht, hsub] with ω hω hce hlt
    simp only [one_mul]
    change 0 ≤ azumaCounterexampleMeasure[(fun ω' ↦
      drgStepEff (avgTruncSetFn wssaWitnessObj k) (fun _ ↦ 1) k
        (fun s ↦ wssaWitnessPool s ω') t) - fun _ ↦ (3 / 4 : ℝ) | ℱ t] ω
    rw [hce, Pi.sub_apply, condExp_const (ℱ.le t)]
    linarith [hω hlt]
  refine ⟨hn, azumaCounterexampleMeasure, ℱ, wssaWitnessObj, 1, 1, 3 / 2, 3 / 4, wssaWitnessPool,
    inferInstance, hf_ne, hf_ws, hf_empty, by norm_num, hf_wsc, hf_notsub, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, hP_pos, hR_adp, hpool_card,
    by rw [heff_true, heff_false]; norm_num, hdrift,
    fun δ α hB0 hδ0 hδ1 hα1 hα ↦
      measureReal_randomWssaRun_const_cost_ge (P := azumaCounterexampleMeasure) (ℱ := ℱ)
        hn hf_ws hf_empty (by norm_num) (fun i ↦ (hf_wsc i).le) zero_lt_one hB0
        (by norm_num) (by norm_num) hδ0 hδ1 hR_adp hdrift hα1 fun _ _ ↦ hα,
    fun δ α hB0 hδ0 hδ1 hα1 hα ↦
      measureReal_randomWssaRun_cost_ge (P := azumaCounterexampleMeasure) (ℱ := ℱ)
        hn hf_ws hf_empty (by norm_num) (fun i ↦ (hf_wsc i).le) (fun _ ↦ zero_lt_one) hB0
        (by norm_num) (by norm_num) hδ0 hδ1 hR_adp hdrift_cost hα1 fun _ _ ↦ hα⟩


end Papers.arxiv_2404_03740

end
