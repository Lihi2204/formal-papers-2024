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

public import Papers.arxiv_2404_03740.DualGreedy
public import Papers.arxiv_2404_03740.DualGreedyCounterexamples

/-!
# Intended-Domain Coverage Instantiation for Dual Randomized Greedy

Constructs a non-degenerate `Fin 4` weighted set-coverage instance with genuinely randomized
subsampled candidate pools (`|R_0| = 2 < 4`) on `(Bool, azumaCounterexampleMeasure)` satisfying all
hypotheses of the high-probability `DRG` guarantee simultaneously.

## Main declarations

* `Papers.arxiv_2404_03740.exists_nontrivial_drg_high_prob_witness`

## Source correspondence

Verifies joint satisfiability on a finite coverage sensor-selection model (cf. `\label{thm:dual}`
and Section 6.2 of `main.tex`, `arXiv:2404.03740v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03740

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

private noncomputable def witnessCov : Fin 4 → Finset (Fin 4) := ![{0, 1}, {0}, {2, 3}, {2}]

private noncomputable def witnessObj (S : Finset (Fin 4)) : ℝ := ∑ _p ∈ S.biUnion witnessCov, 1

private def witnessPool (t : ℕ) (b : Bool) : Finset (Fin 4) :=
  match t with
  | 0 => if b then {0} else {1}
  | 1 => {2}
  | 2 => {0, 3}
  | _ + 3 => {1}

private lemma witnessObj_stepEff_bounds :
    IsPolymatroidFn witnessObj ∧ (∀ S, witnessObj S ≤ 4) ∧ witnessObj {0, 2} = 4 ∧
    witnessObj {0} = 2 ∧
    drgStepEff witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s true) 0 = 1 ∧
    drgStepEff witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 0 = 1 / 2 ∧
    (∀ t, 1 ≤ t → t < 4 → ∀ ω,
      3 / 4 ≤ drgStepEff witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω) t) := by
  have hf_poly : IsPolymatroidFn witnessObj :=
    isPolymatroidFn_weightedCoverage witnessCov fun _ ↦ zero_le_one
  have hf_card : ∀ S : Finset (Fin 4), witnessObj S = ((S.biUnion witnessCov).card : ℝ) :=
    fun S ↦ by simp [witnessObj]
  have hf_le : ∀ S : Finset (Fin 4), witnessObj S ≤ 4 := fun S ↦ by
    rw [hf_card]; exact_mod_cast Finset.card_le_univ (S.biUnion witnessCov)
  have hf02 : witnessObj {0, 2} = 4 := by
    rw [hf_card, show (({0, 2} : Finset (Fin 4)).biUnion witnessCov).card = 4 by decide]; norm_num
  have hf_sing : witnessObj {0} = 2 ∧ witnessObj {1} = 1 ∧ witnessObj {2} = 2 ∧
      witnessObj {3} = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hf_card]
    · rw [show (({0} : Finset (Fin 4)).biUnion witnessCov).card = 2 by decide]; norm_num
    · rw [show (({1} : Finset (Fin 4)).biUnion witnessCov).card = 1 by decide]; norm_num
    · rw [show (({2} : Finset (Fin 4)).biUnion witnessCov).card = 2 by decide]; norm_num
    · rw [show (({3} : Finset (Fin 4)).biUnion witnessCov).card = 1 by decide]; norm_num
  have hS1_true : drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s true) 1 = {0} := by
    have hact : 0 < drgSteps witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s true) := by
      rw [lt_drgSteps_iff, drgSeq_zero, hf_poly.map_empty]
      exact ⟨by norm_num, Finset.univ_nonempty⟩
    have h0 : drgChoice witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s true) 0 = 0 :=
      drgChoice_of_singleton (by simp [witnessPool]) (by simp)
    rw [drgSeq_succ_of_lt_drgSteps hact, drgSeq_zero, h0, Finset.insert_empty]
  have hS1_false : drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 1 = {1} := by
    have hact : 0 < drgSteps witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) := by
      rw [lt_drgSteps_iff, drgSeq_zero, hf_poly.map_empty]
      exact ⟨by norm_num, Finset.univ_nonempty⟩
    have h1 : drgChoice witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 0 = 1 :=
      drgChoice_of_singleton (by simp [witnessPool]) (by simp)
    rw [drgSeq_succ_of_lt_drgSteps hact, drgSeq_zero, h1, Finset.insert_empty]
  have hmrg_ub : ∀ j S, marginalReturn witnessObj j S ≤ 2 := fun j S ↦ by
    rw [marginalReturn_def, hf_card, hf_card, Finset.biUnion_insert]
    have hle := Finset.card_union_le (witnessCov j) (S.biUnion witnessCov)
    have hcovj : (witnessCov j).card ≤ 2 := by fin_cases j <;> decide
    have hcast : (((witnessCov j ∪ S.biUnion witnessCov).card : ℕ) : ℝ) ≤
        ((2 + (S.biUnion witnessCov).card : ℕ) : ℝ) := by
      exact_mod_cast hle.trans (Nat.add_le_add_right hcovj _)
    push_cast at hcast; linarith
  have heff0 : ∀ b : Bool,
      drgStepEff witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s b) 0 =
        if b then 1 else 1 / 2 := fun b ↦ by
    have hrem : (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4
        (fun s ↦ witnessPool s b) 0).Nonempty := by simp [Finset.univ_nonempty]
    let x0 : Fin 4 := if b then 0 else 1
    have hpick : drgPick witnessObj (fun _ ↦ 1) (witnessPool 0 b)
        (drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s b) 0) hrem = x0 := by
      have hch := drgChoice_of_singleton (f := witnessObj) (c := fun _ ↦ 1) (A := 4)
        (R := fun s ↦ witnessPool s b) (t := 0) (x := x0)
        (by cases b <;> simp [witnessPool, x0]) (by simp)
      rwa [drgChoice_eq_drgPick] at hch
    have hmax : (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4
        (fun s ↦ witnessPool s b) 0).sup' hrem
        (fun j ↦ marginalReturn witnessObj j (drgSeq witnessObj (fun _ ↦ 1) 4
          (fun s ↦ witnessPool s b) 0) / 1) = 2 := by
      simp only [drgSeq_zero, Finset.sdiff_empty]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_) ?_
      · rw [div_one]; exact hmrg_ub j ∅
      · exact (by simp [marginalReturn_def, hf_poly.map_empty, hf_sing.1] : (2 : ℝ) = _).trans_le
          (Finset.le_sup' (fun j ↦ marginalReturn witnessObj j ∅ / 1) (Finset.mem_univ 0))
    rw [drgStepEff_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hrem), hmax,
      dite_eq_left_of_eq_true (eq_true (by norm_num : (0 : ℝ) < 2)), hpick, drgSeq_zero,
      marginalReturn_def, Finset.insert_empty, hf_poly.map_empty, sub_zero, div_one]
    cases b
    · simp [x0, hf_sing.2.1]
    · simp [x0, hf_sing.1]
  refine ⟨hf_poly, hf_le, hf02, hf_sing.1, by simpa using heff0 true, by simpa using heff0 false,
    fun t ht1 ht4 ω ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le ht1 with rfl | ht2
  · have hsub : drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω) 1 ⊆ {0, 1} := by
      cases ω <;> [rw [hS1_false]; rw [hS1_true]] <;> decide
    have h2_not : (2 : Fin 4) ∉ drgSeq witnessObj (fun _ ↦ 1) 4
        (fun s ↦ witnessPool s ω) 1 := fun hm ↦ absurd (hsub hm) (by decide)
    have hrem : (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4
        (fun s ↦ witnessPool s ω) 1).Nonempty :=
      ⟨2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2_not⟩⟩
    have hpick2 : drgPick witnessObj (fun _ ↦ 1) (witnessPool 1 ω)
        (drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω) 1) hrem = 2 := by
      have hch := drgChoice_of_singleton (f := witnessObj) (c := fun _ ↦ 1) (A := 4)
        (R := fun s ↦ witnessPool s ω) (t := 1) (x := 2) rfl h2_not
      rwa [drgChoice_eq_drgPick] at hch
    have hmrg2 : marginalReturn witnessObj 2
        (drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω) 1) = 2 := by
      cases ω
      · rw [hS1_false, marginalReturn_def, hf_card, hf_card,
          show ((insert (2 : Fin 4) ({1} : Finset (Fin 4))).biUnion witnessCov).card = 3 by decide,
          show (({1} : Finset (Fin 4)).biUnion witnessCov).card = 1 by decide]
        norm_num
      · rw [hS1_true, marginalReturn_def, hf_card, hf_card,
          show ((insert (2 : Fin 4) ({0} : Finset (Fin 4))).biUnion witnessCov).card = 4 by decide,
          show (({0} : Finset (Fin 4)).biUnion witnessCov).card = 2 by decide]
        norm_num
    have hmax_le : (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4
        (fun s ↦ witnessPool s ω) 1).sup' hrem
        (fun j ↦ marginalReturn witnessObj j
          (drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω) 1) / 1) ≤ 2 :=
      Finset.sup'_le hrem _ fun j _ ↦ by rw [div_one]; exact hmrg_ub j _
    rw [drgStepEff_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hrem)]
    split_ifs with hmax
    · rw [hpick2, hmrg2, div_one]
      exact le_trans (by norm_num) (div_le_div_of_nonneg_left (by norm_num) hmax hmax_le)
    · norm_num
  · have hS2_true : drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s true) 2 = {0, 2} := by
      have hact : 1 < drgSteps witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s true) := by
        rw [lt_drgSteps_iff, hS1_true, hf_sing.1]; exact ⟨by norm_num, ⟨2, by decide⟩⟩
      rw [drgSeq_succ_of_lt_drgSteps hact, hS1_true,
        drgChoice_of_singleton (f := witnessObj) (c := fun _ ↦ 1) (A := 4)
          (R := fun s ↦ witnessPool s true) (t := 1) (x := 2) rfl (by rw [hS1_true]; decide),
        Finset.pair_comm]
    have hS2_false : drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 2 = {1, 2} := by
      have hact : 1 < drgSteps witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) := by
        rw [lt_drgSteps_iff, hS1_false, hf_sing.2.1]; exact ⟨by norm_num, ⟨2, by decide⟩⟩
      rw [drgSeq_succ_of_lt_drgSteps hact, hS1_false,
        drgChoice_of_singleton (f := witnessObj) (c := fun _ ↦ 1) (A := 4)
          (R := fun s ↦ witnessPool s false) (t := 1) (x := 2) rfl (by rw [hS1_false]; decide),
        Finset.pair_comm]
    cases ω
    · rcases Nat.eq_or_lt_of_le ht2 with rfl | ht3
      · have hrem : (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4
            (fun s ↦ witnessPool s false) 2).Nonempty := by rw [hS2_false]; exact ⟨0, by decide⟩
        have hpool : drgPool (witnessPool 2 false)
            (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 2) =
            Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 2 := by
          rw [hS2_false, show witnessPool 2 false = {0, 3} from rfl,
            show Finset.univ \ ({1, 2} : Finset (Fin 4)) = {0, 3} by decide]
          exact drgPool_eq_left le_rfl (by decide)
        have hpick_eq : marginalReturn witnessObj (drgPick witnessObj (fun _ ↦ 1)
            (witnessPool 2 false) _ hrem) _ / 1 =
            (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4
              (fun s ↦ witnessPool s false) 2).sup' hrem
              (fun j ↦ marginalReturn witnessObj j _ / 1) :=
          le_antisymm
            (Finset.le_sup' (fun j ↦ marginalReturn witnessObj j _ / 1)
              (drgPick_mem_sdiff witnessObj (fun _ ↦ 1) (witnessPool 2 false) _ hrem))
            (Finset.sup'_le hrem _ fun j hj ↦
              le_drgPick_ratio witnessObj (fun _ ↦ 1) (witnessPool 2 false) _ hrem
                (by rw [hpool]; exact hj))
        rw [drgStepEff_def]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hrem)]
        split_ifs with hmax
        · rw [hpick_eq, div_self hmax.ne']; norm_num
        · norm_num
      · have hfS3 : witnessObj (drgSeq witnessObj (fun _ ↦ 1) 4
            (fun s ↦ witnessPool s false) 3) = 4 := by
          have hact : 2 < drgSteps witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) := by
            rw [lt_drgSteps_iff, hS2_false, hf_card,
              show (({1, 2} : Finset (Fin 4)).biUnion witnessCov).card = 3 by decide]
            exact ⟨by norm_num, ⟨0, by decide⟩⟩
          have hrem2 : (Finset.univ \ ({1, 2} : Finset (Fin 4))).Nonempty := ⟨0, by decide⟩
          have hc2_eq0 :
              drgChoice witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 2 = 0 := by
            have hremS : (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4
                (fun s ↦ witnessPool s false) 2).Nonempty := by rw [hS2_false]; exact hrem2
            rw [drgChoice_eq_drgPick _ _ _ _ _ hremS]
            have hpool2 : drgPool (witnessPool 2 false) (Finset.univ \ ({1, 2} : Finset (Fin 4))) =
                {0, 3} := by
              rw [show witnessPool 2 false = {0, 3} from rfl,
                show Finset.univ \ ({1, 2} : Finset (Fin 4)) = {0, 3} by decide]
              exact drgPool_eq_left le_rfl (by decide)
            have hmem := drgPick_mem_drgPool witnessObj (fun _ ↦ 1) (witnessPool 2 false)
              (drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 2) hremS
            have hmem' : drgPick witnessObj (fun _ ↦ 1) (witnessPool 2 false)
                (drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 2) hremS ∈
                drgPool (witnessPool 2 false) (Finset.univ \ ({1, 2} : Finset (Fin 4))) := by
              simpa only [hS2_false] using hmem
            rw [hpool2, Finset.mem_insert, Finset.mem_singleton] at hmem'
            rcases hmem' with h0 | h3
            · exact h0
            · exfalso
              have h0_mem : (0 : Fin 4) ∈ drgPool (witnessPool 2 false)
                  (Finset.univ \
                    drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 2) := by
                rw [hS2_false, hpool2]; exact Finset.mem_insert_self 0 {3}
              have hrat := le_drgPick_ratio witnessObj (fun _ ↦ 1) (witnessPool 2 false)
                (drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s false) 2) hremS h0_mem
              rw [h3] at hrat
              rw [hS2_false] at hrat
              have hm0 : marginalReturn witnessObj 0 ({1, 2} : Finset (Fin 4)) = 1 := by
                rw [marginalReturn_def, hf_card, hf_card,
                  show ((insert (0 : Fin 4) ({1, 2} : Finset (Fin 4))).biUnion witnessCov).card = 4
                    by decide,
                  show (({1, 2} : Finset (Fin 4)).biUnion witnessCov).card = 3 by decide]
                norm_num
              have hm3 : marginalReturn witnessObj 3 ({1, 2} : Finset (Fin 4)) = 0 := by
                rw [marginalReturn_def, hf_card, hf_card,
                  show ((insert (3 : Fin 4) ({1, 2} : Finset (Fin 4))).biUnion witnessCov).card = 3
                    by decide,
                  show (({1, 2} : Finset (Fin 4)).biUnion witnessCov).card = 3 by decide]
                norm_num
              rw [hm0, hm3, div_one, div_one] at hrat
              norm_num at hrat
          rw [drgSeq_succ_of_lt_drgSteps hact, hc2_eq0, hS2_false, hf_card,
            show ((insert (0 : Fin 4) ({1, 2} : Finset (Fin 4))).biUnion witnessCov).card = 4
              by decide]
          norm_num
        obtain rfl : t = 3 := by omega
        rw [drgStepEff_def]; dsimp only
        split_ifs with hrem hmax
        · exfalso
          have h0 : (Finset.univ \ drgSeq witnessObj (fun _ ↦ 1) 4
              (fun s ↦ witnessPool s false) 3).sup' hrem
              (fun j ↦ marginalReturn witnessObj j _ / 1) ≤ 0 :=
            Finset.sup'_le hrem _ fun j _ ↦ by
              rw [div_one, marginalReturn_def, hfS3]
              exact sub_nonpos.mpr (hf_le _)
          linarith
        · norm_num
        · norm_num
    · have hhalt : drgSteps witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s true) ≤ 2 := by
        by_contra! hgt
        obtain ⟨hlt, _⟩ := lt_drgSteps_iff.mp hgt
        rw [hS2_true, hf02] at hlt; norm_num at hlt
      have hseq_t : drgSeq witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s true) t = {0, 2} := by
        rw [drgSeq_eq_of_drgSteps_le (hhalt.trans ht2), ← drgSeq_eq_of_drgSteps_le hhalt, hS2_true]
      rw [drgStepEff_def]; dsimp only; rw [hseq_t]
      split_ifs with hrem hmax
      · exfalso
        have h0 : (Finset.univ \ ({0, 2} : Finset (Fin 4))).sup' hrem
            (fun j ↦ marginalReturn witnessObj j ({0, 2} : Finset (Fin 4)) / 1) ≤ 0 :=
          Finset.sup'_le hrem _ fun j _ ↦ by
            rw [div_one, marginalReturn_def, hf02]; linarith [hf_le (insert j {0, 2})]
        linarith
      · norm_num
      · norm_num

/-- **Joint non-degenerate intended-domain witness**: on `Fin 4` over
`(Bool, azumaCounterexampleMeasure)` with coverage objective `f` (`f Finset.univ = 4`), unit costs
`c = 1`, and genuine random subsampling `R t ω` of cardinality `< 4` producing fluctuating step
efficiency `drgStepEff ... 0 true = 1 ≠ 1 / 2 = drgStepEff ... 0 false` with mean `μ = 3 / 4`, all
hypotheses of `measureReal_drgRun_const_cost_ge` hold simultaneously. -/
theorem exists_nontrivial_drg_high_prob_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : Finset (Fin 4) → ℝ) (c₀ A μ : ℝ) (S_opt : Finset (Fin 4))
      (R : ℕ → Bool → Finset (Fin 4)),
      IsProbabilityMeasure P ∧ IsWeakSubmodular f ∧ f ∅ = 0 ∧ (∀ S, f S ≤ A) ∧
      0 < A ∧ A ≤ f S_opt ∧ 0 < c₀ ∧ 0 < μ ∧ μ ≤ 1 ∧ IsAdaptedPoolSeq ℱ R ∧
      (∀ t ω, (R t ω).card < 4) ∧
      drgStepEff f (fun _ ↦ c₀) A (fun s ↦ R s true) 0 ≠
        drgStepEff f (fun _ ↦ c₀) A (fun s ↦ R s false) 0 ∧
      (∀ t < Fintype.card (Fin 4), ∀ᵐ ω ∂P,
        t < drgSteps f (fun _ ↦ c₀) A (fun s ↦ R s ω) →
        μ ≤ P[fun ω' ↦ drgStepEff f (fun _ ↦ c₀) A (fun s ↦ R s ω') t | ℱ t] ω) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 →
        1 - δ ≤ P.real {ω |
          let c : Fin 4 → ℝ := fun _ ↦ c₀
          let S_drg := drgRun f c A (fun s ↦ R s ω)
          let L := drgSteps f c A (fun s ↦ R s ω)
          let m_pos := drgMinPosGain f c A (fun s ↦ R s ω)
          A ≤ f S_drg ∧
            setCost c S_drg / setCost c S_opt ≤
              (weakSubmodularityConst f / μ) *
                (1 + ((L : ℝ) - 1) * Real.log (weakSubmodularityConst f) +
                  Real.log (maxSingletonVal f / m_pos)) +
                1 / (μ * setCost c S_opt) *
                  Real.sqrt (1 / 2 * Real.log (1 / δ) * setCostSq c Finset.univ)}) := by
  obtain ⟨hf_poly, hf_le, hf02, hf0, heff0_true, heff0_false, heff_ge⟩ := witnessObj_stepEff_bounds
  let ℱ := processFiltration azumaCounterexampleObs measurable_azumaCounterexampleObs
  have hR_adp : IsAdaptedPoolSeq ℱ witnessPool := fun t s ↦ by
    have hsm : StronglyMeasurable[ℱ (t + 1)]
        (fun b : Bool ↦ if witnessPool t b = s then (1 : ℝ) else 0) :=
      stronglyMeasurable_azumaCounterexampleObs_succ _ t
    have hpre : {ω | witnessPool t ω = s} =
        (fun b : Bool ↦ if witnessPool t b = s then (1 : ℝ) else 0) ⁻¹' {1} := by ext b; simp
    rw [hpre]
    exact hsm.measurable (measurableSet_singleton 1)
  have hR_card : ∀ t ω, (witnessPool t ω).card < 4 := fun t ω ↦ by
    match t with
    | 0 => cases ω <;> decide
    | 1 => dsimp [witnessPool]; decide
    | 2 => dsimp [witnessPool]; decide
    | _ + 3 => dsimp [witnessPool]; decide
  have hdrift : ∀ t < Fintype.card (Fin 4), ∀ᵐ ω ∂azumaCounterexampleMeasure,
      t < drgSteps witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω) →
      3 / 4 ≤ azumaCounterexampleMeasure[
        fun ω' ↦ drgStepEff witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω') t | ℱ t] ω := by
    intro t ht
    cases t with
    | zero =>
      rw [show ℱ 0 = ⊥ from processFiltration_azumaCounterexampleObs_zero, condExp_bot]
      refine ae_of_all _ fun _ _ ↦ ?_
      rw [azumaCounterexampleMeasure_def, ProbabilityTheory.integral_bernoulliMeasure,
        heff0_true, heff0_false]
      norm_num
    | succ t' =>
      have hsm : StronglyMeasurable[ℱ (t' + 1)]
          (fun ω' ↦ drgStepEff witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω') (t' + 1)) :=
        stronglyMeasurable_azumaCounterexampleObs_succ _ t'
      have hint : Integrable
          (fun ω' ↦ drgStepEff witnessObj (fun _ ↦ 1) 4 (fun s ↦ witnessPool s ω') (t' + 1))
          azumaCounterexampleMeasure := by
        rw [azumaCounterexampleMeasure_def]
        exact ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
      rw [condExp_of_stronglyMeasurable (ℱ.le (t' + 1)) hsm hint]
      exact ae_of_all _ fun ω _ ↦ heff_ge (t' + 1) (Nat.succ_le_succ (Nat.zero_le t')) ht ω
  have hw1 : 1 ≤ weakSubmodularityConst witnessObj :=
    (IsWeakSubmodular.of_isPolymatroidFn hf_poly).one_le_weakSubmodularityConst
      ⟨∅, 0, by simp, by simp [marginalReturn_def, hf_poly.map_empty, hf0]⟩
  refine ⟨azumaCounterexampleMeasure, ℱ, witnessObj, 1, 4, 3 / 4, {0, 2}, witnessPool,
    inferInstance, IsWeakSubmodular.of_isPolymatroidFn hf_poly, hf_poly.map_empty, hf_le,
    by norm_num, hf02.symm.le,
    zero_lt_one, by norm_num, by norm_num, hR_adp, hR_card,
    by rw [heff0_true, heff0_false]; norm_num, hdrift,
    fun δ hδ0 hδ1 ↦ measureReal_drgRun_const_cost_ge (P := azumaCounterexampleMeasure) (ℱ := ℱ)
      (IsWeakSubmodular.of_isPolymatroidFn hf_poly) hf_poly.map_empty hf_le (by norm_num)
      hw1 le_rfl zero_lt_one
      hf02.symm.le (by norm_num) (by norm_num) hδ0 hδ1 hR_adp hdrift⟩


end Papers.arxiv_2404_03740

end
