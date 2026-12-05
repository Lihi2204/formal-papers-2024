module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A Pavan, "Improved
   Evolutionary Algorithms for Submodular Maximization with Cost Constraints", arXiv:2405.05942,
   https://arxiv.org/abs/2405.05942, DOI: https://doi.org/10.24963/ijcai.2024/783. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05942.EvoSMC
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 3 Counterexamples (`evo-SMC`)

This module provides compiling, standard-Lean-axioms counterexamples witnessing the Section 3
statement discrepancies documented in `Papers/arxiv_2405_05942/README.md`
(`## Formalization Notes`):

* `Papers.arxiv_2405_05942.claim1_literal_counterexample`: refutes Claim 1
  (`claim:lem-assumption`, `main.tex:927-935`) under Algorithm 1's literal update line order
  (`Q` computed from old `G_i` before `G_i ← S'`).
* `Papers.arxiv_2405_05942.lemma3_bare_counterexample`: refutes the bare inequality of Lemma 3
  (`lem:Xt`, `main.tex:853-857`) without the WLOG disjunction, under both update line orders.
-/

public section

namespace Papers.arxiv_2405_05942

open Cslib.Algorithms.Lean.Submodular

/-! ## Shared 4-Element Decoy Coverage Instance -/

/-- Coverage relation on `Fin 4 → Finset (Fin 5)` for the 4-element decoy instance:
* `0` (decoy `x`): covers `{1, 3}` (weight `440`, cost `42`, density `440/42 ≈ 10.48`).
* `1` (`o*`): covers `{0}` (weight `490`, cost `50`, density `9.8`).
* `2` (`a₁`): covers `{1, 2}` (weight `256`, cost `25`, density `10.24`).
* `3` (`a₂`): covers `{3, 4}` (weight `254`, cost `25`, density `10.16`). -/
private def decoyCover : Fin 4 → Finset (Fin 5)
  | 0 => {1, 3}
  | 1 => {0}
  | 2 => {1, 2}
  | 3 => {3, 4}

/-- Weights on the 5 ground items of the decoy coverage instance. -/
private def decoyWeight : Fin 5 → ℝ
  | 0 => 490
  | 1 => 220
  | 2 => 36
  | 3 => 220
  | 4 => 34

/-- Element costs of the 4-element decoy instance (`β = 100`). -/
private def decoyCost : Fin 4 → ℝ
  | 0 => 42
  | 1 => 50
  | 2 => 25
  | 3 => 25

/-- The 4-element weighted-coverage `SMCInstance (Fin 4)` witnessing both Claim 1's literal
line-order failure and bare Lemma 3's failure without the WLOG disjunction. -/
private def decoyInstance : SMCInstance (Fin 4) where
  f := weightedCoverage decoyCover decoyWeight
  c := decoyCost
  β := 100
  monotone :=
    monotone_weightedCoverage decoyCover (fun u ↦ by fin_cases u <;> norm_num [decoyWeight])
  submodular :=
    isSubmodular_weightedCoverage decoyCover (fun u ↦ by fin_cases u <;> norm_num [decoyWeight])
  empty_eq_zero := weightedCoverage_empty decoyCover decoyWeight
  cost_pos := fun x ↦ by fin_cases x <;> norm_num [decoyCost]
  budget_pos := by norm_num

private theorem decoy_f_eq_sum (S : Finset (Fin 4)) :
    decoyInstance.f S = ∑ u ∈ S.biUnion decoyCover, decoyWeight u := rfl

private theorem decoy_f_0 : decoyInstance.f {0} = 440 := by
  have h : ({0} : Finset (Fin 4)).biUnion decoyCover = {1, 3} := by decide
  rw [decoy_f_eq_sum, h]; norm_num [decoyWeight]

private theorem decoy_f_1 : decoyInstance.f {1} = 490 := by
  have h : ({1} : Finset (Fin 4)).biUnion decoyCover = {0} := by decide
  rw [decoy_f_eq_sum, h]; norm_num [decoyWeight]

private theorem decoy_f_2 : decoyInstance.f {2} = 256 := by
  have h : ({2} : Finset (Fin 4)).biUnion decoyCover = {1, 2} := by decide
  rw [decoy_f_eq_sum, h]; norm_num [decoyWeight]

private theorem decoy_f_3 : decoyInstance.f {3} = 254 := by
  have h : ({3} : Finset (Fin 4)).biUnion decoyCover = {3, 4} := by decide
  rw [decoy_f_eq_sum, h]; norm_num [decoyWeight]

private theorem decoy_f_01 : decoyInstance.f {0, 1} = 930 := by
  have h : ({0, 1} : Finset (Fin 4)).biUnion decoyCover = {0, 1, 3} := by decide
  rw [decoy_f_eq_sum, h]; norm_num [decoyWeight]

private theorem decoy_f_02 : decoyInstance.f {0, 2} = 476 := by
  have h : ({0, 2} : Finset (Fin 4)).biUnion decoyCover = {1, 2, 3} := by decide
  rw [decoy_f_eq_sum, h]; norm_num [decoyWeight]

private theorem decoy_f_03 : decoyInstance.f {0, 3} = 474 := by
  have h : ({0, 3} : Finset (Fin 4)).biUnion decoyCover = {1, 3, 4} := by decide
  rw [decoy_f_eq_sum, h]; norm_num [decoyWeight]

private theorem decoy_f_opt : decoyInstance.f {1, 2, 3} = 1000 := by
  have h : ({1, 2, 3} : Finset (Fin 4)).biUnion decoyCover = Finset.univ := by decide
  rw [decoy_f_eq_sum, h, Fin.sum_univ_five]
  norm_num [decoyWeight]

private theorem decoy_opt_isOptimal : decoyInstance.IsOptimal {1, 2, 3} := by
  rw [decoyInstance.isOptimal_iff]
  refine ⟨?_, ?_⟩
  · rw [decoyInstance.isFeasible_iff, decoyInstance.cost_eq_sum]
    norm_num [decoyInstance, decoyCost]
  · intro X _
    calc
      decoyInstance.f X ≤ decoyInstance.f Finset.univ :=
        decoyInstance.monotone (Finset.subset_univ X)
      _ ≤ 1000 := by
            rw [decoy_f_eq_sum]
            calc
              ∑ u ∈ (Finset.univ : Finset (Fin 4)).biUnion decoyCover, decoyWeight u
                  ≤ ∑ u : Fin 5, decoyWeight u :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ by
                      fin_cases u <;> norm_num [decoyWeight]
              _ = 1000 := by rw [Fin.sum_univ_five]; norm_num [decoyWeight]
      _ = decoyInstance.f {1, 2, 3} := decoy_f_opt.symm

private theorem decoy_bestAugment_empty : bestAugment decoyInstance ∅ = {1} := by
  have h1c : decoyInstance.c 1 ≤ decoyInstance.β - decoyInstance.cost ∅ := by
    rw [decoyInstance.cost_empty]
    norm_num [decoyInstance, decoyCost]
  have hne : ((Finset.univ \ (∅ : Finset (Fin 4))).filter
      fun e ↦ decoyInstance.c e ≤ decoyInstance.β - decoyInstance.cost ∅).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨by decide, h1c⟩⟩
  obtain ⟨v, _, _, hvEq, hvmax⟩ := bestAugment_exists_max decoyInstance hne
  have hle := hvmax 1 (Finset.notMem_empty _) h1c
  have hv1 : v = 1 := by
    fin_cases v
    · change decoyInstance.f {1} ≤ decoyInstance.f {0} at hle
      rw [decoy_f_1, decoy_f_0] at hle; linarith
    · rfl
    · change decoyInstance.f {1} ≤ decoyInstance.f {2} at hle
      rw [decoy_f_1, decoy_f_2] at hle; linarith
    · change decoyInstance.f {1} ≤ decoyInstance.f {3} at hle
      rw [decoy_f_1, decoy_f_3] at hle; linarith
  rw [hvEq, hv1]
  rfl

private theorem decoy_bestDensity_empty
    (hne : (({1, 2, 3} : Finset (Fin 4)) \ insert 1 ∅).Nonempty) :
    bestDensityElem decoyInstance {1, 2, 3} ∅ 1 hne = 2 := by
  obtain ⟨hvmem, hvmax⟩ := bestDensityElem_spec decoyInstance {1, 2, 3} ∅ 1 hne
  have h2mem : (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) \ insert 1 ∅ := by decide
  have hle := hvmax 2 h2mem
  have hd2 : decoyInstance.density ∅ 2 = 256 / 25 := by
    rw [decoyInstance.density_eq_sub_div]
    change (decoyInstance.f {2} - decoyInstance.f ∅) / decoyCost 2 = 256 / 25
    rw [decoy_f_2, decoyInstance.empty_eq_zero]; norm_num [decoyCost]
  have hd3 : decoyInstance.density ∅ 3 = 254 / 25 := by
    rw [decoyInstance.density_eq_sub_div]
    change (decoyInstance.f {3} - decoyInstance.f ∅) / decoyCost 3 = 254 / 25
    rw [decoy_f_3, decoyInstance.empty_eq_zero]; norm_num [decoyCost]
  rw [hd2] at hle
  generalize bestDensityElem decoyInstance {1, 2, 3} ∅ 1 hne = v at hvmem hle ⊢
  fin_cases v
  · exact absurd hvmem (by decide)
  · exact absurd hvmem (by decide)
  · rfl
  · change (256 / 25 : ℝ) ≤ decoyInstance.density ∅ 3 at hle
    rw [hd3] at hle; linarith

private theorem decoy_bestDensity_0
    (hne : (({1, 2, 3} : Finset (Fin 4)) \ insert 1 {0}).Nonempty) :
    bestDensityElem decoyInstance {1, 2, 3} {0} 1 hne = 2 := by
  obtain ⟨hvmem, hvmax⟩ := bestDensityElem_spec decoyInstance {1, 2, 3} {0} 1 hne
  have h2mem : (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) \ insert 1 {0} := by decide
  have hle := hvmax 2 h2mem
  have hd2 : decoyInstance.density {0} 2 = 36 / 25 := by
    rw [decoyInstance.density_eq_sub_div]
    have hins : insert (2 : Fin 4) ({0} : Finset (Fin 4)) = {0, 2} := by decide
    rw [hins, decoy_f_02, decoy_f_0]; norm_num [decoyInstance, decoyCost]
  have hd3 : decoyInstance.density {0} 3 = 34 / 25 := by
    rw [decoyInstance.density_eq_sub_div]
    have hins : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = {0, 3} := by decide
    rw [hins, decoy_f_03, decoy_f_0]; norm_num [decoyInstance, decoyCost]
  rw [hd2] at hle
  generalize bestDensityElem decoyInstance {1, 2, 3} {0} 1 hne = v at hvmem hle ⊢
  fin_cases v
  · exact absurd hvmem (by decide)
  · exact absurd hvmem (by decide)
  · rfl
  · change (36 / 25 : ℝ) ≤ decoyInstance.density {0} 3 at hle
    rw [hd3] at hle; linarith

private def decoyTape3 : Fin 3 → EvoStepRand (Fin 4)
  | 0 => ((false, 0), singleFlip 0)
  | 1 => ((true, 0), singleFlip 2)
  | 2 => ((true, 1), singleFlip 2)

private def decoyTape2 : Fin 2 → EvoStepRand (Fin 4) := fun i ↦ decoyTape3 i.castSucc

private theorem decoy_0_feas : decoyInstance.IsFeasible {0} := by
  rw [decoyInstance.isFeasible_iff, decoyInstance.cost_singleton]
  norm_num [decoyInstance, decoyCost]

private theorem decoy_0_surrogate_pos :
    decoyInstance.surrogate ∅ < decoyInstance.surrogate {0} := by
  rw [decoyInstance.surrogate_empty,
    decoyInstance.surrogate_of_nonempty (Finset.singleton_nonempty _),
    decoy_f_0, decoyInstance.cost_singleton]
  norm_num [decoyInstance, decoyCost]

private theorem decoy_2_feas : decoyInstance.IsFeasible {2} := by
  rw [decoyInstance.isFeasible_iff, decoyInstance.cost_singleton]
  norm_num [decoyInstance, decoyCost]

private theorem decoy_2_not_better_surrogate :
    ¬ decoyInstance.surrogate {0} < decoyInstance.surrogate {2} := by
  rw [decoyInstance.surrogate_of_nonempty (Finset.singleton_nonempty _),
    decoyInstance.surrogate_of_nonempty (Finset.singleton_nonempty _),
    decoy_f_0, decoy_f_2, decoyInstance.cost_singleton, decoyInstance.cost_singleton]
  norm_num [decoyInstance, decoyCost]

private theorem decoy_step1_false :
    evoRunPrefix decoyInstance false 1 (fun i : Fin 1 ↦ decoyTape2 i.castSucc) =
      ⟨Function.update (fun _ ↦ ∅) 1 {0},
       Function.update (fun _ ↦ ∅) 1 {0},
       Function.update (fun _ ↦ ∅) 1 {1}⟩ := by
  rw [evoRunPrefix_succ, evoRunPrefix_zero]
  have hsel : (EvoPool.empty : EvoPool (Fin 4)).select
      ((fun i : Fin 1 ↦ decoyTape2 i.castSucc) (Fin.last 0)).1 = ∅ := by
    simp [decoyTape2, decoyTape3, EvoPool.select_false]
  have hflip : applyFlip (∅ : Finset (Fin 4))
      ((fun i : Fin 1 ↦ decoyTape2 i.castSucc) (Fin.last 0)).2 = {0} := by
    simpa [decoyTape2, decoyTape3] using
      applyFlip_singleFlip_of_notMem (Finset.notMem_empty (0 : Fin 4))
  rw [hsel, hflip]
  have hcard0 : (⟨({0} : Finset (Fin 4)).card,
      Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ : Fin (Fintype.card (Fin 4) + 1)) = 1 := by
    ext; simp
  have hg : decoyInstance.surrogate
      (EvoPool.empty.G ⟨({0} : Finset (Fin 4)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩) <
      decoyInstance.surrogate {0} := by
    rw [EvoPool.empty_G]; exact decoy_0_surrogate_pos
  rw [evoUpdate_of_feasible_lt_surrogate decoyInstance false EvoPool.empty decoy_0_feas hg]
  have h0_f : decoyInstance.f ∅ < decoyInstance.f {0} := by
    rw [decoyInstance.empty_eq_zero, decoy_f_0]; norm_num
  have h1_f : decoyInstance.f ∅ < decoyInstance.f {1} := by
    rw [decoyInstance.empty_eq_zero, decoy_f_1]; norm_num
  simp only [hcard0, EvoPool.empty_F, EvoPool.empty_G, EvoPool.empty_G', h0_f,
    decoy_bestAugment_empty, h1_f, Bool.false_eq_true, ↓reduceIte]
  ext j <;> simp [Function.update_apply]

private theorem decoy_step2_false :
    evoRunPrefix decoyInstance false 2 decoyTape2 =
      ⟨Function.update (fun _ ↦ ∅) 1 {0},
       Function.update (fun _ ↦ ∅) 1 {0},
       Function.update (fun _ ↦ ∅) 1 {1}⟩ := by
  rw [evoRunPrefix_succ, decoy_step1_false]
  have hsel : (EvoPool.mk (Function.update (fun _ ↦ ∅) 1 {0})
      (Function.update (fun _ ↦ ∅) 1 {0})
      (Function.update (fun _ ↦ ∅) 1 {1})).select (decoyTape2 (Fin.last 1)).1 = ∅ := by
    simp [decoyTape2, decoyTape3, EvoPool.select_true]
  have hflip2 : applyFlip (∅ : Finset (Fin 4)) (decoyTape2 (Fin.last 1)).2 = {2} := by
    simpa [decoyTape2, decoyTape3] using
      applyFlip_singleFlip_of_notMem (Finset.notMem_empty (2 : Fin 4))
  rw [hsel, hflip2]
  have hcard2 : (⟨({2} : Finset (Fin 4)).card,
      Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ : Fin (Fintype.card (Fin 4) + 1)) = 1 := by
    ext; simp
  have h2_f : ¬ decoyInstance.f {0} < decoyInstance.f {2} := by
    rw [decoy_f_0, decoy_f_2]; norm_num
  have hnotg : ¬ decoyInstance.surrogate
      ((EvoPool.mk (Function.update (fun _ ↦ ∅) 1 {0})
        (Function.update (fun _ ↦ ∅) 1 {0})
        (Function.update (fun _ ↦ ∅) 1 {1})).G
          ⟨({2} : Finset (Fin 4)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩) <
      decoyInstance.surrogate {2} := by
    simp only [hcard2, Function.update_self]
    exact decoy_2_not_better_surrogate
  rw [evoUpdate_of_feasible_not_lt_surrogate decoyInstance false _ decoy_2_feas hnotg]
  simp only [hcard2, Function.update_self, h2_f, ↓reduceIte]

private theorem decoy_step1_G (augAfterUpdate : Bool) :
    (evoRunPrefix decoyInstance augAfterUpdate 1 (fun i : Fin 1 ↦ decoyTape2 i.castSucc)).G =
      Function.update (fun _ ↦ ∅) 1 {0} := by
  rw [evoRunPrefix_succ, evoRunPrefix_zero]
  have hsel : (EvoPool.empty : EvoPool (Fin 4)).select
      ((fun i : Fin 1 ↦ decoyTape2 i.castSucc) (Fin.last 0)).1 = ∅ := by
    simp [decoyTape2, decoyTape3, EvoPool.select_false]
  have hflip : applyFlip (∅ : Finset (Fin 4))
      ((fun i : Fin 1 ↦ decoyTape2 i.castSucc) (Fin.last 0)).2 = {0} := by
    simpa [decoyTape2, decoyTape3] using
      applyFlip_singleFlip_of_notMem (Finset.notMem_empty (0 : Fin 4))
  rw [hsel, hflip]
  have hcard0 : (⟨({0} : Finset (Fin 4)).card,
      Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ : Fin (Fintype.card (Fin 4) + 1)) = 1 := by
    ext; simp
  have hg : decoyInstance.surrogate
      (EvoPool.empty.G ⟨({0} : Finset (Fin 4)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩) <
      decoyInstance.surrogate {0} := by
    rw [EvoPool.empty_G]; exact decoy_0_surrogate_pos
  rw [evoUpdate_of_feasible_lt_surrogate decoyInstance augAfterUpdate EvoPool.empty decoy_0_feas hg]
  simp only [hcard0]
  funext j
  simp [Function.update_apply]

private theorem decoy_step2_G (augAfterUpdate : Bool) :
    (evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2).G =
      Function.update (fun _ ↦ ∅) 1 {0} := by
  rw [evoRunPrefix_succ]
  have hsel : (evoRunPrefix decoyInstance augAfterUpdate 1
      (fun i : Fin 1 ↦ decoyTape2 i.castSucc)).select (decoyTape2 (Fin.last 1)).1 = ∅ := by
    change (evoRunPrefix decoyInstance augAfterUpdate 1
      (fun i : Fin 1 ↦ decoyTape2 i.castSucc)).select (true, 0) = ∅
    rw [EvoPool.select_true, decoy_step1_G]
    decide
  have hflip2 : applyFlip (∅ : Finset (Fin 4)) (decoyTape2 (Fin.last 1)).2 = {2} := by
    simpa [decoyTape2, decoyTape3] using
      applyFlip_singleFlip_of_notMem (Finset.notMem_empty (2 : Fin 4))
  rw [hsel, hflip2]
  have hcard2 : (⟨({2} : Finset (Fin 4)).card,
      Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ : Fin (Fintype.card (Fin 4) + 1)) = 1 := by
    ext; simp
  have hnotg : ¬ decoyInstance.surrogate
      ((evoRunPrefix decoyInstance augAfterUpdate 1 (fun i : Fin 1 ↦ decoyTape2 i.castSucc)).G
        ⟨({2} : Finset (Fin 4)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩) <
      decoyInstance.surrogate {2} := by
    rw [hcard2, decoy_step1_G, Function.update_self]
    exact decoy_2_not_better_surrogate
  rw [evoUpdate_of_feasible_not_lt_surrogate decoyInstance augAfterUpdate _ decoy_2_feas hnotg]
  exact decoy_step1_G augAfterUpdate

private theorem decoy_ω1 (augAfterUpdate : Bool) :
    omegaSeq decoyInstance augAfterUpdate {1, 2, 3} 1 1
      (fun i : Fin 1 ↦ decoyTape2 i.castSucc) = 0 := by
  have hnot : ¬ isGoodMutation decoyInstance {1, 2, 3} 1
      (evoRunPrefix decoyInstance augAfterUpdate 0 fun i ↦ decoyTape2 i.castSucc.castSucc)
      (omegaSeq decoyInstance augAfterUpdate {1, 2, 3} 1 0
        fun i ↦ decoyTape2 i.castSucc.castSucc)
      ((fun i : Fin 1 ↦ decoyTape2 i.castSucc) (Fin.last 0)) := by
    rw [isGoodMutation_iff]
    rintro ⟨_, _, hEq⟩
    have h1 := congrArg (fun x ↦ x.1.1) hEq
    simp [decoyTape2, decoyTape3] at h1
  rw [omegaSeq_succ_of_not_good decoyInstance augAfterUpdate {1, 2, 3} 1 hnot, omegaSeq_zero]

private theorem decoy_ω2 (augAfterUpdate : Bool) :
    omegaSeq decoyInstance augAfterUpdate {1, 2, 3} 1 2 decoyTape2 = 1 := by
  have hgood1 : isGoodMutation decoyInstance {1, 2, 3} 1
      (evoRunPrefix decoyInstance augAfterUpdate 1 (fun i : Fin 1 ↦ decoyTape2 i.castSucc))
      (omegaSeq decoyInstance augAfterUpdate {1, 2, 3} 1 1
        (fun i : Fin 1 ↦ decoyTape2 i.castSucc))
      (decoyTape2 (Fin.last 1)) := by
    rw [decoy_ω1, isGoodMutation_iff]
    have h0lt : 0 < Fintype.card (Fin 4) := by decide
    have hidx0 : (⟨0, Nat.lt_succ_of_lt h0lt⟩ : Fin (Fintype.card (Fin 4) + 1)) = 0 := rfl
    have hG0 : (evoRunPrefix decoyInstance augAfterUpdate 1
        (fun i : Fin 1 ↦ decoyTape2 i.castSucc)).G ⟨0, Nat.lt_succ_of_lt h0lt⟩ = ∅ := by
      rw [hidx0, decoy_step1_G]; decide
    refine ⟨h0lt, by rw [hG0]; decide, ?_⟩
    have hEq := decoy_bestDensity_empty (by decide)
    have hbd : bestDensityElem decoyInstance {1, 2, 3}
        ((evoRunPrefix decoyInstance augAfterUpdate 1
          (fun i : Fin 1 ↦ decoyTape2 i.castSucc)).G ⟨0, Nat.lt_succ_of_lt h0lt⟩) 1
        (by rw [hG0]; decide) = 2 := by
      convert hEq using 2
    rw [hbd]
    rfl
  rw [omegaSeq_succ_of_good decoyInstance augAfterUpdate {1, 2, 3} 1 hgood1, decoy_ω1]

/-! ## Counterexample to Literal Claim 1 (`claim:lem-assumption`) -/

/-- **Counterexample to Claim 1 (`claim:lem-assumption`, `main.tex:927-935`) under Algorithm 1's
literal line order (`augAfterUpdate = false`)**: on the 4-element coverage instance
`decoyInstance` with optimal set `O = {1, 2, 3}` and `o* = 1`, after `2` iterations along
`decoyTape2` we have `ω(2) = 1`, `X_2 = G_1 = {0}`, `c(X_2) = 42 < 50 = c(O) - c(o*)`, and
`f(X_2 ∪ {o*}) = 930 ≥ 500 = (1/2) f(O)`, yet every set in the candidate pool has objective
value at most `490 < 500 = (1/2) f(O)`. -/
theorem claim1_literal_counterexample :
    ∃ (inst : SMCInstance (Fin 4)) (O : Finset (Fin 4)) (o : Fin 4)
      (r : Fin 2 → EvoStepRand (Fin 4)),
      inst.IsOptimal O ∧ o ∈ O ∧ (∀ e ∈ O, inst.c e ≤ inst.c o) ∧
      omegaSeq inst false O o 2 r = 1 ∧
      inst.cost (stateXt inst false O o 2 r) < inst.cost O - inst.c o ∧
      (1 / 2 : ℝ) * inst.f O ≤ inst.f (insert o (stateXt inst false O o 2 r)) ∧
      (evoRunPrefix inst false 2 r).bestVal inst < (1 / 2 : ℝ) * inst.f O := by
  have hXt : stateXt decoyInstance false {1, 2, 3} 1 2 decoyTape2 = {0} := by
    rw [stateXt_eq_G, decoy_ω2, decoy_step2_false]
    have hidx1 : (⟨min 1 (Fintype.card (Fin 4)),
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (Fintype.card (Fin 4) + 1)) = 1 := by
      ext; simp
    rw [hidx1]
    simp
  refine ⟨decoyInstance, {1, 2, 3}, 1, decoyTape2, decoy_opt_isOptimal, by decide,
    fun e he ↦ by fin_cases e <;> simp_all [decoyInstance, decoyCost] <;> norm_num,
    decoy_ω2 false, ?_, ?_, ?_⟩
  · rw [hXt, decoyInstance.cost_singleton, decoyInstance.cost_eq_sum]
    norm_num [decoyInstance, decoyCost]
  · have hins : insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} := by decide
    rw [hXt, hins, decoy_f_opt, decoy_f_01]
    norm_num
  · rw [EvoPool.bestVal_eq_f_output, decoy_f_opt]
    have hmem := (evoRunPrefix decoyInstance false 2 decoyTape2).output_mem_allSets decoyInstance
    rw [decoy_step2_false] at hmem ⊢
    rcases (EvoPool.mem_allSets_iff _ _).mp hmem with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj]
      by_cases hj1 : j = 1
      · subst hj1; simp only [Function.update_self, decoy_f_0]; norm_num
      · simp only [Function.update_of_ne hj1, decoyInstance.empty_eq_zero]; norm_num
    · rw [← hj]
      by_cases hj1 : j = 1
      · subst hj1; simp only [Function.update_self, decoy_f_0]; norm_num
      · simp only [Function.update_of_ne hj1, decoyInstance.empty_eq_zero]; norm_num
    · rw [← hj]
      by_cases hj1 : j = 1
      · subst hj1; simp only [Function.update_self, decoy_f_1]; norm_num
      · simp only [Function.update_of_ne hj1, decoyInstance.empty_eq_zero]; norm_num

/-! ## Counterexample to Bare Lemma 3 (`lem:Xt`) Without WLOG Disjunction -/

/-- **Counterexample to bare Lemma 3 (`lem:Xt`, `main.tex:853-857`) without the WLOG disjunction**:
for BOTH update line orders (`augAfterUpdate : Bool`), along `decoyTape3` at `t = 3`, we have
`ω(3) = 2` and `X_3 = G_2 = {0, 2}`, which has
`f(X_3) = 476 < 670 = (c(X_3) / (2 (c(O) - c(o*)))) * f(O)`. -/
theorem lemma3_bare_counterexample (augAfterUpdate : Bool) :
    ∃ (inst : SMCInstance (Fin 4)) (O : Finset (Fin 4)) (o : Fin 4)
      (r : Fin 3 → EvoStepRand (Fin 4)),
      inst.IsOptimal O ∧ o ∈ O ∧ (∀ e ∈ O, inst.c e ≤ inst.c o) ∧
      omegaSeq inst augAfterUpdate O o 3 r = 2 ∧
      inst.f (stateXt inst augAfterUpdate O o 3 r) <
        inst.cost (stateXt inst augAfterUpdate O o 3 r) /
          (2 * (inst.cost O - inst.c o)) * inst.f O := by
  have hstep2_G2 : (evoRunPrefix decoyInstance augAfterUpdate 3 decoyTape3).G 2 = {0, 2} := by
    rw [evoRunPrefix_succ]
    have hsel : (evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2).select
        (decoyTape3 (Fin.last 2)).1 = {0} := by
      change (evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2).select (true, 1) = {0}
      rw [EvoPool.select_true, decoy_step2_G]
      have h1 : (1 : Fin (Fintype.card (Fin 4))).castSucc = 1 := by ext; simp
      rw [h1, Function.update_self]
    have hflip02 : applyFlip ({0} : Finset (Fin 4)) (decoyTape3 (Fin.last 2)).2 = {0, 2} := by
      have hins : insert (2 : Fin 4) ({0} : Finset (Fin 4)) = {0, 2} := by decide
      simpa [decoyTape3, hins] using
        applyFlip_singleFlip_of_notMem (S := ({0} : Finset (Fin 4))) (e := 2) (by decide)
    have h02_feas : decoyInstance.IsFeasible {0, 2} := by
      rw [decoyInstance.isFeasible_iff, decoyInstance.cost_eq_sum]
      norm_num [decoyInstance, decoyCost]
    have h02_g : decoyInstance.surrogate ∅ < decoyInstance.surrogate {0, 2} := by
      rw [decoyInstance.surrogate_empty, decoyInstance.surrogate_of_nonempty (by decide),
        decoy_f_02, decoyInstance.cost_eq_sum]
      norm_num [decoyInstance, decoyCost]
    have hcard02 : (⟨({0, 2} : Finset (Fin 4)).card,
        Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ : Fin (Fintype.card (Fin 4) + 1)) = 2 := by
      ext; simp
    change (evoUpdate decoyInstance augAfterUpdate
      (evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2)
      (applyFlip ((evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2).select
        (decoyTape3 (Fin.last 2)).1) (decoyTape3 (Fin.last 2)).2)).G 2 = {0, 2}
    rw [hsel, hflip02]
    have hG2prev : (evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2).G 2 = ∅ := by
      rw [decoy_step2_G]; decide
    have hg : decoyInstance.surrogate
        ((evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2).G
          ⟨({0, 2} : Finset (Fin 4)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩) <
        decoyInstance.surrogate {0, 2} := by
      rw [hcard02, hG2prev]; exact h02_g
    rw [evoUpdate_of_feasible_lt_surrogate decoyInstance augAfterUpdate _ h02_feas hg]
    simp only [hcard02, Function.update_self]
  have hω3 : omegaSeq decoyInstance augAfterUpdate {1, 2, 3} 1 3 decoyTape3 = 2 := by
    have hgood2 : isGoodMutation decoyInstance {1, 2, 3} 1
        (evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2)
        (omegaSeq decoyInstance augAfterUpdate {1, 2, 3} 1 2 decoyTape2)
        (decoyTape3 (Fin.last 2)) := by
      rw [decoy_ω2, isGoodMutation_iff]
      have h1lt : 1 < Fintype.card (Fin 4) := by decide
      have hidx1 : (⟨1, Nat.lt_succ_of_lt h1lt⟩ : Fin (Fintype.card (Fin 4) + 1)) = 1 := by
        ext; simp
      have hG1 : (evoRunPrefix decoyInstance augAfterUpdate 2 decoyTape2).G
          ⟨1, Nat.lt_succ_of_lt h1lt⟩ = {0} := by
        rw [hidx1, decoy_step2_G, Function.update_self]
      refine ⟨h1lt, by rw [hG1]; decide, ?_⟩
      simp only [decoyTape3, Fin.last, Fin.isValue]
      congr 2
      have hEq := decoy_bestDensity_0 (by decide)
      convert hEq.symm using 2
    have hstep := omegaSeq_succ_of_good decoyInstance augAfterUpdate {1, 2, 3} 1
      (t := 2) (r := decoyTape3) hgood2
    rw [hstep]
    exact congrArg (· + 1) (decoy_ω2 augAfterUpdate)
  have hXt : stateXt decoyInstance augAfterUpdate {1, 2, 3} 1 3 decoyTape3 = {0, 2} := by
    rw [stateXt_eq_G, hω3]
    have hidx2 : (⟨min 2 (Fintype.card (Fin 4)),
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (Fintype.card (Fin 4) + 1)) = 2 := by
      ext; simp
    rw [hidx2]
    exact hstep2_G2
  refine ⟨decoyInstance, {1, 2, 3}, 1, decoyTape3, decoy_opt_isOptimal, by decide,
    fun e he ↦ by fin_cases e <;> simp_all [decoyInstance, decoyCost] <;> norm_num, hω3, ?_⟩
  rw [hXt, decoy_f_02, decoy_f_opt, decoyInstance.cost_eq_sum, decoyInstance.cost_eq_sum]
  norm_num [decoyInstance, decoyCost]

end Papers.arxiv_2405_05942
