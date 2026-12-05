module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Jingze Li, Mathieu Dahan,
   Benoit Montreuil, "Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
   Transportation", arXiv:2406.16010 (v1), https://arxiv.org/abs/2406.16010. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16010.Complexity

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Reverse Completeness, Polynomial-Time Reduction, and $\mathrm{NP}$-Hardness

Completes the Karp reduction from `Computability.SetCoverDecisionInstance` to
`MSHCRPDecisionInstance` (`Papers.«arxiv-2406.16010».Complexity`):

1. Reverse completeness `mem_proper_setCoverRelay_of_isCover` and exact decision-language
   equivalences `setCoverToMSHCRP_mem_literalMSHCRPDecisionLanguage_iff` and
   `setCoverToMSHCRP_mem_mshcrpDecisionLanguage_iff`.
2. Polynomial-time array-machine synthesis `computableInPolyTime_setCoverToMSHCRP` and
   many-one reductions `polyTimeManyOneReducible_setCover_mshcrp` and
   `polyTimeManyOneReducible_setCover_literalMSHCRP`.
3. Unconditional $\mathrm{NP}$-hardness theorems `mshcrpDecisionLanguage_isNPHard` and
   `literalMSHCRPDecisionLanguage_isNPHard` under standard Lean axioms.

## Source correspondence

Corresponds to `final_version.tex` (`arXiv:2406.16010v1`):
Abstract ($\mathrm{NP}$-hardness of MSHCRP) and `\label{Sec:model}`
(`\label{eq:1}`--`\label{eq:9}`).
-/

@[expose] public section

namespace Papers.arxiv_2406_16010

open Computability

section SetCoverReductionCompleteness

private lemma sum2_fin_two_real (f : Fin (1 + 1) → Fin (1 + 1) → ℝ) :
    ∑ l₁, ∑ l₂, f l₁ l₂ = (f 0 0 + f 0 1) + (f 1 0 + f 1 1) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

/-- Reverse completeness on `setCoverRelayInstance`: any valid set cover `C` of cardinality at most
`k` induces a proper-flow feasible two-stage solution of total objective at most `k`. -/
private lemma mem_proper_setCoverRelay_of_isCover (SC : SetCoverInstance) (k : ℕ)
    {C : Finset (Fin SC.numSets)} (hC : SC.IsCover C) (hcard : C.card ≤ k) :
    setCoverRelayInstance SC k ∈ mshcrpDecisionLanguage := by
  classical
  rw [mem_mshcrpDecisionLanguage_iff]
  let chosenHub : Fin SC.numElems → Fin SC.numSets := fun v ↦ (hC v).choose
  have hchosen_memC : ∀ v, chosenHub v ∈ C := fun v ↦ (hC v).choose_spec.1
  have hchosen_cov : ∀ v, v ∈ SC.sets (chosenHub v) := fun v ↦ (hC v).choose_spec.2
  let X : Fin (setCoverRelayInstance SC k).numNodes →
      Fin ((setCoverRelayInstance SC k).numCapLevels + 1) →
      Fin ((setCoverRelayInstance SC k).numCapLevels + 1) →
      Fin ((setCoverRelayInstance SC k).numSeasonSteps + 1) → ℝ := fun h l₁ l₂ _ ↦
    if ∃ j ∈ C, h = scHubEmb SC k j then
      if l₁ = 0 ∧ l₂ = 1 then 1 else 0
    else
      if l₁ = 0 ∧ l₂ = 0 then 1 else 0
  let F : Fin (setCoverRelayInstance SC k).numNodes →
      Fin (setCoverRelayInstance SC k).numNodes →
      (Fin (setCoverRelayInstance SC k).numNodes ×
        Fin (setCoverRelayInstance SC k).numNodes) → ℝ := fun o d a ↦
    if o = scOrig SC k then
      if hv : ∃ v : Fin SC.numElems, d = scDestEmb SC k v then
        let v := hv.choose
        if a = (scOrig SC k, scHubEmb SC k (chosenHub v)) ∨
            a = (scHubEmb SC k (chosenHub v), scDestEmb SC k v) then 1 else 0
      else 0
    else 0
  let recPlan : RecoursePlan (Fin (setCoverRelayInstance SC k).numNodes)
      (setCoverRelayInstance SC k).numSeasonSteps
      (fun _ ↦ Fin ((setCoverRelayInstance SC k).numPeriods + 1))
      (fun _ ↦ Fin ((setCoverRelayInstance SC k).numScenarios + 1)) :=
    ⟨fun _ _ _ ↦ F, fun _ _ _ _ ↦ 0⟩
  have hF_dest : ∀ (v : Fin SC.numElems)
      (a : Fin (setCoverRelayInstance SC k).numNodes ×
        Fin (setCoverRelayInstance SC k).numNodes),
      F (scOrig SC k) (scDestEmb SC k v) a =
        if a = (scOrig SC k, scHubEmb SC k (chosenHub v)) ∨
            a = (scHubEmb SC k (chosenHub v), scDestEmb SC k v) then 1 else 0 := by
    intro v a
    have hv : ∃ w : Fin SC.numElems, scDestEmb SC k v = scDestEmb SC k w := ⟨v, rfl⟩
    have hw_eq : hv.choose = v := (scDestEmb SC k).injective hv.choose_spec.symm
    dsimp only [F]
    simp
  refine ⟨X, recPlan, ?_, ?_⟩
  · rw [isMSHCRPFeasible_iff, isFirstStageFeasible_iff, isInitialCapEmpty_iff,
      isSingleStrategyPerSeason_iff, isConsecutiveCapTransition_iff]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun t φ ω ↦ ?_⟩
    · intro h _ l₁ l₂ _
      dsimp only [X]
      split_ifs <;> [exact IsBinaryVal.one; exact IsBinaryVal.zero;
        exact IsBinaryVal.one; exact IsBinaryVal.zero]
    · intro h _
      have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      change ∑ l : Fin 2, X h 0 l 0 = 1
      rw [Fin.sum_univ_two]
      dsimp only [X]
      change (if ∃ j ∈ C, h = scHubEmb SC k j then
          if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then 1 else 0
        else if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then 1 else 0) +
        (if ∃ j ∈ C, h = scHubEmb SC k j then
          if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then 1 else 0
        else if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then 1 else 0) = 1
      by_cases hex : ∃ j ∈ C, h = scHubEmb SC k j <;> simp [hex, h01, h10]
    · intro h _ t
      have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.2)
      subst ht
      have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
      have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
      change ∑ l₁ : Fin 2, ∑ l₂ : Fin 2, X h l₁ l₂ 0 = 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [X]
      change ((if ∃ j ∈ C, h = scHubEmb SC k j then
            if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then 1 else 0
          else if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then 1 else 0) +
          (if ∃ j ∈ C, h = scHubEmb SC k j then
            if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then 1 else 0
          else if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then 1 else 0)) +
        ((if ∃ j ∈ C, h = scHubEmb SC k j then
            if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then 1 else 0
          else if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then 1 else 0) +
          (if ∃ j ∈ C, h = scHubEmb SC k j then
            if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then 1 else 0
          else if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then 1 else 0)) = 1
      by_cases hex : ∃ j ∈ C, h = scHubEmb SC k j <;> simp [hex, h01, h10]
    · intro _ _ _ s
      exact Fin.elim0 s
    · have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.2)
      have hφ : φ = 0 := Fin.ext (Nat.lt_one_iff.mp φ.2)
      have hω : ω = 0 := Fin.ext (Nat.lt_one_iff.mp ω.2)
      subst ht; subst hφ; subst hω
      rw [isPeriodProperFeasible_iff, isProperFlowConserved_iff, isHubCapSatisfied_iff,
        isPeriodRecourseNonneg_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp u
        have hp' : p ∈ (setCoverRelayInstance SC k).toProgram.net.odPairs := hp
        rw [odPairs_setCoverRelayInstance] at hp'
        rcases Finset.mem_map.mp hp' with ⟨v, _, rfl⟩
        change netNodeFlow (setCoverRelayInstance SC k).toProgram.net
            (F (scOrig SC k) (scDestEmb SC k v)) u =
          nodeSupply ((setCoverRelayInstance SC k).toProgram.demand 0 0 0 (scOrig SC k)
              (scDestEmb SC k v))
            (scOrig SC k) (scDestEmb SC k v) u
        have hdem1 : (setCoverRelayInstance SC k).toProgram.demand 0 0 0 (scOrig SC k)
            (scDestEmb SC k v) = 1 := by
          rw [MSHCRPDecisionInstance.toProgram_demand]
          have hd1_val : ((setCoverRelayInstance SC k).demand 0 0 0 (scOrig SC k) (scDestEmb SC
              k v) : ℕ) = 1 := by
            have hd_ineq : 1 + SC.numSets ≤ (scDestEmb SC k v).1 := by
              change 1 + SC.numSets ≤ 1 + SC.numSets + v.1; omega
            have hcond : (scOrig SC k).1 = 0 ∧ 1 + SC.numSets ≤ (scDestEmb SC k v).1
                := ⟨rfl, hd_ineq⟩
            have hite : (setCoverRelayInstance SC k).demand 0 0 0 (scOrig SC k) (scDestEmb SC k v) =
                (1 : Fin ((setCoverRelayInstance SC k).entryBound + 1)) :=
              ite_eq_left_iff.mpr fun h ↦ absurd hcond h
            rw [hite]
            exact Nat.mod_eq_of_lt (by change 1 < SC.numElems + k + 2 + 1; omega)
          rw [hd1_val]; norm_num
        have hod_ne : scOrig SC k ≠ scDestEmb SC k v := fun heq ↦ by
          have hv : (0 : ℕ) = 1 + SC.numSets + v.1 := congrArg Fin.val heq; omega
        rw [hdem1]
        rcases vertex_tripartition_setCoverRelay SC k u with rfl | ⟨j, rfl⟩ | ⟨w, rfl⟩
        · rw [netNodeFlow_apply, inArcs_orig_setCoverRelayInstance, Finset.sum_empty, sub_zero,
            nodeSupply_origin_of_ne hod_ne, outArcs_orig_setCoverRelayInstance]
          have hterm : ∀ j : Fin SC.numSets,
              F (scOrig SC k) (scDestEmb SC k v) (scOrig SC k, scHubEmb SC k j) =
                if j = chosenHub v then 1 else 0 := fun j ↦ by
            rw [hF_dest]
            have hne2 : (scOrig SC k, scHubEmb SC k j) ≠
                (scHubEmb SC k (chosenHub v), scDestEmb SC k v) := fun heq ↦ by
              have hv1 : 0 = 1 + (chosenHub v).1 := congrArg Fin.val (Prod.mk.inj heq).1; omega
            have heq1 : ((scOrig SC k, scHubEmb SC k j) = (scOrig SC k, scHubEmb SC k (chosenHub
                v))) ↔
                j = chosenHub v :=
              ⟨fun h ↦ (scHubEmb SC k).injective (Prod.mk.inj h).2, fun h ↦ by rw [h]⟩
            simp [hne2, heq1]
          have hsum_orig : (∑ a ∈ Finset.univ.map ⟨fun j : Fin SC.numSets ↦
              (scOrig SC k, scHubEmb SC k j),
              fun _ _ h ↦ (scHubEmb SC k).injective (Prod.mk.inj h).2⟩,
              F (scOrig SC k) (scDestEmb SC k v) a) =
            ∑ j : Fin SC.numSets, if j = chosenHub v then 1 else 0 :=
            (Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ hterm j)
          rw [hsum_orig]
          simp
        · have hj_orig : scHubEmb SC k j ≠ scOrig SC k := fun heq ↦ by
            have hv1 : 1 + j.1 = 0 := congrArg Fin.val heq; omega
          have hj_dest : scHubEmb SC k j ≠ scDestEmb SC k v := fun heq ↦ by
            have hv1 : 1 + j.1 = 1 + SC.numSets + v.1 := congrArg Fin.val heq; omega
          rw [netNodeFlow_apply, nodeSupply_of_ne hj_orig hj_dest,
            inArcs_hub_setCoverRelayInstance, Finset.sum_singleton,
            outArcs_hub_setCoverRelayInstance, hF_dest]
          have hne_in : (scOrig SC k, scHubEmb SC k j) ≠
              (scHubEmb SC k (chosenHub v), scDestEmb SC k v) := fun heq ↦ by
            have hv1 : 0 = 1 + (chosenHub v).1 := congrArg Fin.val (Prod.mk.inj heq).1; omega
          have heq_in : ((scOrig SC k, scHubEmb SC k j) = (scOrig SC k, scHubEmb SC k (chosenHub
              v))) ↔
              j = chosenHub v :=
            ⟨fun h ↦ (scHubEmb SC k).injective (Prod.mk.inj h).2, fun h ↦ by rw [h]⟩
          have hterm_out : ∀ w ∈ SC.sets j,
              F (scOrig SC k) (scDestEmb SC k v) (scHubEmb SC k j, scDestEmb SC k w) =
                if j = chosenHub v ∧ w = v then 1 else 0 := fun w _ ↦ by
            rw [hF_dest]
            have hne1 : (scHubEmb SC k j, scDestEmb SC k w) ≠
                (scOrig SC k, scHubEmb SC k (chosenHub v)) := fun heq ↦ by
              have hv1 : 1 + j.1 = 0 := congrArg Fin.val (Prod.mk.inj heq).1; omega
            have heq2 : ((scHubEmb SC k j, scDestEmb SC k w) =
                (scHubEmb SC k (chosenHub v), scDestEmb SC k v)) ↔
                (j = chosenHub v ∧ w = v) :=
              ⟨fun h ↦ ⟨(scHubEmb SC k).injective (Prod.mk.inj h).1,
                (scDestEmb SC k).injective (Prod.mk.inj h).2⟩,
               fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
            simp [hne1, heq2]
          have hsum_out : (∑ a ∈ (SC.sets j).map ⟨fun w : Fin SC.numElems ↦
              (scHubEmb SC k j, scDestEmb SC k w),
              fun _ _ h ↦ (scDestEmb SC k).injective (Prod.mk.inj h).2⟩,
              F (scOrig SC k) (scDestEmb SC k v) a) =
            ∑ w ∈ SC.sets j, if j = chosenHub v ∧ w = v then 1 else 0 :=
            (Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun w hw ↦ hterm_out w hw)
          rw [hsum_out]
          by_cases hjc : j = chosenHub v
          · subst hjc; simp [hchosen_cov v]
          · simp [hjc, hne_in, heq_in]
        · rw [netNodeFlow_apply, outArcs_dest_setCoverRelayInstance, Finset.sum_empty, zero_sub,
            inArcs_dest_setCoverRelayInstance]
          have hterm_in : ∀ j ∈ Finset.univ.filter (fun j : Fin SC.numSets ↦ w ∈ SC.sets j),
              F (scOrig SC k) (scDestEmb SC k v) (scHubEmb SC k j, scDestEmb SC k w) =
                if j = chosenHub v ∧ w = v then 1 else 0 := fun j _ ↦ by
            rw [hF_dest]
            have hne1 : (scHubEmb SC k j, scDestEmb SC k w) ≠
                (scOrig SC k, scHubEmb SC k (chosenHub v)) := fun heq ↦ by
              have hv1 : 1 + j.1 = 0 := congrArg Fin.val (Prod.mk.inj heq).1; omega
            have heq2 : ((scHubEmb SC k j, scDestEmb SC k w) =
                (scHubEmb SC k (chosenHub v), scDestEmb SC k v)) ↔
                (j = chosenHub v ∧ w = v) :=
              ⟨fun h ↦ ⟨(scHubEmb SC k).injective (Prod.mk.inj h).1,
                (scDestEmb SC k).injective (Prod.mk.inj h).2⟩,
               fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
            simp [hne1, heq2]
          have hsum_in : (∑ a ∈ (Finset.univ.filter fun j : Fin SC.numSets ↦ w ∈ SC.sets j).map
              ⟨fun j : Fin SC.numSets ↦ (scHubEmb SC k j, scDestEmb SC k w),
              fun _ _ h ↦ (scHubEmb SC k).injective (Prod.mk.inj h).1⟩,
              F (scOrig SC k) (scDestEmb SC k v) a) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin SC.numSets ↦ w ∈ SC.sets j),
              if j = chosenHub v ∧ w = v then 1 else 0 :=
            (Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun j hj ↦ hterm_in j hj)
          rw [hsum_in]
          by_cases hwv : w = v
          · subst hwv
            rw [nodeSupply_dest_of_ne hod_ne]
            have hmem_flt : chosenHub w ∈
                Finset.univ.filter (fun j : Fin SC.numSets ↦ w ∈ SC.sets j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hchosen_cov w⟩
            simp [hmem_flt]
          · have hw_orig : scDestEmb SC k w ≠ scOrig SC k := fun heq ↦ by
              have hv1 : 1 + SC.numSets + w.1 = 0 := congrArg Fin.val heq; omega
            have hw_dest : scDestEmb SC k w ≠ scDestEmb SC k v := fun heq ↦
              hwv ((scDestEmb SC k).injective heq)
            rw [nodeSupply_of_ne hw_orig hw_dest]
            simp [hwv]
      · intro h hh
        have hh' : h ∈ (setCoverRelayInstance SC k).toProgram.net.hubs := hh
        rw [hubs_setCoverRelayInstance] at hh'
        rcases Finset.mem_map.mp hh' with ⟨j, _, rfl⟩
        have hpd : (setCoverRelayInstance SC k).toProgram.periodDays = 1 :=
          setCoverRelayInstance_toProgram_periodDays SC k
        change hubInflowVolume (setCoverRelayInstance SC k).toProgram.net F (scHubEmb SC k j) ≤
          (setCoverRelayInstance SC k).toProgram.periodDays
              * (contractedHubCap (setCoverRelayInstance SC k).toProgram X (scHubEmb SC k j) 0 + 0)
        rw [hpd, add_zero, one_mul, hubInflowVolume_def, odPairs_setCoverRelayInstance,
          inArcs_hub_setCoverRelayInstance]
        have hin_term : ∀ v : Fin SC.numElems,
            (∑ a ∈ {(scOrig SC k, scHubEmb SC k j)}, F (scOrig SC k) (scDestEmb SC k v) a) =
            if chosenHub v = j then 1 else 0 := fun v ↦ by
          rw [Finset.sum_singleton, hF_dest]
          have hne2 : (scOrig SC k, scHubEmb SC k j) ≠
              (scHubEmb SC k (chosenHub v), scDestEmb SC k v) := fun heq ↦ by
            have hv1 : 0 = 1 + (chosenHub v).1 := congrArg Fin.val (Prod.mk.inj heq).1; omega
          have heq1 : ((scOrig SC k, scHubEmb SC k j) = (scOrig SC k, scHubEmb SC k (chosenHub
              v))) ↔
              chosenHub v = j :=
            ⟨fun h ↦ ((scHubEmb SC k).injective (Prod.mk.inj h).2).symm, fun h ↦ by rw [h]⟩
          simp [hne2, heq1]
        have hsum_hub : (∑ p ∈ Finset.univ.map ⟨fun v : Fin SC.numElems ↦
            (scOrig SC k, scDestEmb SC k v),
            fun _ _ h ↦ (scDestEmb SC k).injective (Prod.mk.inj h).2⟩,
            ∑ a ∈ {(scOrig SC k, scHubEmb SC k j)}, F p.1 p.2 a) =
          ∑ v : Fin SC.numElems, if chosenHub v = j then 1 else 0 :=
          (Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun v _ ↦ hin_term v)
        rw [hsum_hub]
        by_cases hjC : j ∈ C
        · have hex_j : ∃ j' ∈ C, scHubEmb SC k j = scHubEmb SC k j' := ⟨j, hjC, rfl⟩
          have hcc : contractedHubCap
              (setCoverRelayInstance SC k).toProgram X (scHubEmb SC k j) 0 = (SC.numElems : ℝ) := by
            rw [contractedHubCap_def,
              show (∑ l₁, ∑ l₂, (setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) l₂ *
                  X (scHubEmb SC k j) l₁ l₂ 0) =
                ((setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 0 *
                    X (scHubEmb SC k j) 0 0 0 +
                  (setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 1 *
                    X (scHubEmb SC k j) 0 1 0) +
                ((setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 0 *
                    X (scHubEmb SC k j) 1 0 0 +
                  (setCoverRelayInstance SC k).toProgram.hubCap (scHubEmb SC k j) 1 *
                    X (scHubEmb SC k j) 1 1 0) from sum2_fin_two_real _]
            have h01 : ((0 : Fin ((setCoverRelayInstance SC k).numCapLevels + 1)) = 1) ↔ False := by
              constructor
              · intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
              · exact False.elim
            have h10 : ((1 : Fin ((setCoverRelayInstance SC k).numCapLevels + 1)) = 0) ↔ False := by
              constructor
              · intro h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
              · exact False.elim
            dsimp only [X]
            simp only [hex_j, ↓reduceIte, h01, h10, and_self, and_true, and_false, mul_zero,
              zero_add, add_zero, mul_one]
            rw [MSHCRPDecisionInstance.toProgram_hubCap]
            have hc1 : ((setCoverRelayInstance SC k).hubCap (scHubEmb SC k j) 1
                : ℕ) = SC.numElems := by
              have hpos : (1 ≤ (scHubEmb SC k j).1 ∧ (scHubEmb SC k j).1 < 1 + SC.numSets) ∧
                  ((1 : Fin ((setCoverRelayInstance SC k).numCapLevels + 1)) : ℕ) = 1 :=
                ⟨⟨by change 1 ≤ 1 + j.1; omega, by change 1 + j.1 < 1 + SC.numSets; omega⟩, rfl⟩
              have hite : (setCoverRelayInstance SC k).hubCap (scHubEmb SC k j) 1 =
                  ⟨SC.numElems, by change SC.numElems < SC.numElems + k + 2 + 1; omega⟩ :=
                ite_eq_left_iff.mpr fun h ↦ absurd hpos h
              exact congrArg Fin.val hite
            rw [hc1]
          rw [hcc]
          have hle_N : (∑ v : Fin SC.numElems, if chosenHub v = j then (1 : ℝ) else 0) ≤
              ∑ _v : Fin SC.numElems, (1 : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ by split_ifs <;> norm_num
          simpa using hle_N
        · have hsum0 : (∑ v : Fin SC.numElems, if chosenHub v = j then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun v _ ↦
              ite_eq_right_iff.mpr fun hvj : chosenHub v = j ↦ absurd (hvj ▸ hchosen_memC v) hjC
          rw [hsum0, contractedHubCap_def]
          exact Finset.sum_nonneg fun l₁ _ ↦ Finset.sum_nonneg fun l₂ _ ↦
            mul_nonneg (by simp only [MSHCRPDecisionInstance.toProgram_hubCap, Nat.cast_nonneg])
              (by dsimp only [X]; split_ifs <;> norm_num)
      · intro p _ a _
        change 0 ≤ F p.1 p.2 a
        dsimp only [F]
        split_ifs <;> norm_num
      · intro _ _; norm_num
  · have hfsc : firstStageHubCost (setCoverRelayInstance SC k).toProgram X = (C.card : ℝ) := by
      rw [firstStageHubCost_def]
      have hsum_t : (∑ t : Fin ((setCoverRelayInstance SC k).numSeasonSteps + 1),
          ∑ h ∈ (setCoverRelayInstance SC k).toProgram.net.hubs,
            ∑ l₁ : Fin ((setCoverRelayInstance SC k).numCapLevels + 1),
              ∑ l₂ : Fin ((setCoverRelayInstance SC k).numCapLevels + 1),
                (setCoverRelayInstance SC k).toProgram.hubCost h l₁ l₂ * X h l₁ l₂ t) =
        ∑ h ∈ (setCoverRelayInstance SC k).toProgram.net.hubs,
          ∑ l₁ : Fin ((setCoverRelayInstance SC k).numCapLevels + 1),
            ∑ l₂ : Fin ((setCoverRelayInstance SC k).numCapLevels + 1),
              (setCoverRelayInstance SC k).toProgram.hubCost h l₁ l₂ * X h l₁ l₂ 0 :=
        Fin.sum_univ_one _
      rw [hsum_t, hubs_setCoverRelayInstance, Finset.sum_map]
      change ∑ j : Fin SC.numSets, ∑ l₁ : Fin 2, ∑ l₂ : Fin 2,
        (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) l₁ l₂ *
          X (scHubEmb SC k j) l₁ l₂ 0 = (C.card : ℝ)
      have hterm : ∀ j : Fin SC.numSets,
          (∑ l₁ : Fin 2, ∑ l₂ : Fin 2,
            (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) l₁ l₂
                * X (scHubEmb SC k j) l₁ l₂ 0) =
          if j ∈ C then 1 else 0 := fun j ↦ by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        have hex_iff : (∃ j' ∈ C, scHubEmb SC k j = scHubEmb SC k j') ↔ j ∈ C :=
          ⟨fun ⟨j', hj', heq⟩ ↦ (scHubEmb SC k).injective heq ▸ hj', fun hj ↦ ⟨j, hj, rfl⟩⟩
        have heb : 0 < (setCoverRelayInstance SC k).entryBound := by
          change 0 < SC.numElems + k + 2; omega
        have hc00 : (setCoverRelayInstance SC k).hubCost (scHubEmb SC k j) 0 0 = 0 :=
          setCoverRelayInstance_hubCost_hub_zero SC k j 0 0 (by decide)
        have hc01 : (setCoverRelayInstance SC k).hubCost (scHubEmb SC k j) 0 1 = 1 := by
          have hj1 : 1 ≤ (scHubEmb SC k j).1 := by change 1 ≤ 1 + j.1; omega
          have hj2 : (scHubEmb SC k j).1 < 1 + SC.numSets
              := by change 1 + j.1 < 1 + SC.numSets; omega
          change (if (1 ≤ (scHubEmb SC k j).1 ∧ (scHubEmb SC k j).1 < 1 + SC.numSets) ∧
            (0 : Fin 2).1 = 0 ∧ (1 : Fin 2).1 = 1 then (1 : Fin (SC.numElems + k + 2 + 1)) else
                0) = 1
          simp [hj1, hj2]
        have hc10 : (setCoverRelayInstance SC k).hubCost (scHubEmb SC k j) 1 0 = 0 :=
          setCoverRelayInstance_hubCost_hub_zero SC k j 1 0 (by decide)
        have hc11 : (setCoverRelayInstance SC k).hubCost (scHubEmb SC k j) 1 1 = 0 :=
          setCoverRelayInstance_hubCost_hub_zero SC k j 1 1 (by decide)
        have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
        have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
        dsimp only [X]
        simp only [hex_iff]
        change ((setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) 0 0 *
            (if j ∈ C then if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then 1 else 0
             else if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then 1 else 0) +
          (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) 0 1 *
            (if j ∈ C then if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then 1 else 0
             else if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then 1 else 0)) +
          ((setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) 1 0 *
            (if j ∈ C then if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then 1 else 0
             else if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then 1 else 0) +
          (setCoverRelayInstance SC k).toProgram.hubCost (scHubEmb SC k j) 1 1 *
            (if j ∈ C then if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then 1 else 0
             else if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then 1 else 0)) =
          if j ∈ C then 1 else 0
        by_cases hjC : j ∈ C <;> simp [hjC, h01, h10, hc00, hc01, hc10, hc11, heb]
      simp_rw [hterm]
      simp
    have hesc : expectedSecondStageCost (setCoverRelayInstance SC k).toProgram recPlan = 0 := by
      rw [expectedSecondStageCost_def]
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun ω _ ↦
        Finset.sum_eq_zero fun φ _ ↦ ?_
      rw [periodRecourseCost_def, periodTransportCost_def, periodExtraCapCost_def]
      have hfu : (setCoverRelayInstance SC k).toProgram.flowUnitCost = 0 :=
        setCoverRelayInstance_toProgram_flowUnitCost SC k
      have htr0 : (∑ a ∈ (setCoverRelayInstance SC k).toProgram.net.arcs,
          ∑ p ∈ (setCoverRelayInstance SC k).toProgram.net.odPairs,
          (setCoverRelayInstance SC k).toProgram.flowUnitCost
              * (setCoverRelayInstance SC k).toProgram.travelTime t φ ω a *
            (recPlan.atPeriod t φ ω).flow p.1 p.2 a) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun p _ ↦ by rw [hfu, zero_mul, zero_mul]
      have hex0 : (∑ h ∈ (setCoverRelayInstance SC k).toProgram.net.hubs,
          (setCoverRelayInstance SC k).toProgram.extraCapPenalty h
              * (recPlan.atPeriod t φ ω).extraCap h) = 0 :=
        Finset.sum_eq_zero fun h _ ↦ by simp [recPlan]
      rw [htr0, hex0, add_zero, mul_zero]
    rw [totalObjective_def, hfsc, hesc, add_zero]
    exact_mod_cast hcard

/-- Exact soundness and completeness of `setCoverToMSHCRP` for `literalMSHCRPDecisionLanguage`. -/
theorem setCoverToMSHCRP_mem_literalMSHCRPDecisionLanguage_iff (I : SetCoverDecisionInstance) :
    setCoverToMSHCRP I ∈ literalMSHCRPDecisionLanguage ↔ I ∈ setCoverLanguage := by
  rw [setCoverToMSHCRP_def]
  constructor
  · intro hmem
    exact mem_setCoverLanguage_iff.mpr (isCover_of_mem_literal_setCoverRelay I.1 I.2 hmem)
  · intro hsc
    rcases mem_setCoverLanguage_iff.mp hsc with ⟨C, hC, hcard⟩
    have hprop := mem_proper_setCoverRelay_of_isCover I.1 I.2 hC hcard
    rw [mem_mshcrpDecisionLanguage_iff] at hprop
    rcases hprop with ⟨X, rec, hfeas, hobj⟩
    exact mem_literalMSHCRPDecisionLanguage_iff.mpr
      ⟨X, rec, proper_implies_literal_setCoverRelay I.1 I.2 hfeas, hobj⟩

/-- Exact soundness and completeness of `setCoverToMSHCRP` for `mshcrpDecisionLanguage`. -/
theorem setCoverToMSHCRP_mem_mshcrpDecisionLanguage_iff (I : SetCoverDecisionInstance) :
    setCoverToMSHCRP I ∈ mshcrpDecisionLanguage ↔ I ∈ setCoverLanguage := by
  rw [setCoverToMSHCRP_def]
  constructor
  · intro hmem
    rw [mem_mshcrpDecisionLanguage_iff] at hmem
    rcases hmem with ⟨X, rec, hfeas, hobj⟩
    have hlit : setCoverRelayInstance I.1 I.2 ∈ literalMSHCRPDecisionLanguage :=
      mem_literalMSHCRPDecisionLanguage_iff.mpr
        ⟨X, rec, proper_implies_literal_setCoverRelay I.1 I.2 hfeas, hobj⟩
    exact mem_setCoverLanguage_iff.mpr (isCover_of_mem_literal_setCoverRelay I.1 I.2 hlit)
  · intro hsc
    rcases mem_setCoverLanguage_iff.mp hsc with ⟨C, hC, hcard⟩
    exact mem_proper_setCoverRelay_of_isCover I.1 I.2 hC hcard

end SetCoverReductionCompleteness

section PolyTimeAndNPHardness

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private def scOrigBool (V i : ℕ) : Bool := decide (0 < V ∧ i = 0)
private def scDestBool (M i : ℕ) : Bool := decide (1 + M ≤ i)
private def scHubBool (M i : ℕ) : Bool := decide (1 ≤ i) && decide (i < 1 + M)
private def scODBool (M i j : ℕ) : Bool := decide (i = 0) && decide (1 + M ≤ j)
private def scArcBool (SC : SetCoverInstance) (i j : ℕ) : Bool :=
  (decide (i = 0) && (decide (1 ≤ j) && decide (j < 1 + SC.numSets))) ||
    (decide (1 ≤ i) && decide (i < 1 + SC.numSets) &&
      (decide (1 + SC.numSets ≤ j) &&
        (decide (i - 1 < SC.numSets) &&
          (decide (j - (1 + SC.numSets) < SC.numElems) &&
            (setCoverBits SC).getD ((i - 1) * SC.numElems + (j - (1 + SC.numSets))) false))))

private def scEntryBits (B val : ℕ) : List Bool :=
  List.replicate val true ++ List.replicate (B - val) false

private lemma scEntryBits_eq_encodeFinEntry (B : ℕ) (x : Fin (B + 1)) :
    scEntryBits B x.1 = encodeFinEntry B x := rfl

private lemma poly_entry {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fB fval : α → ℕ}
    (hB : ComputableInPolyTime ea unaryUnit fB)
    (hval : ComputableInPolyTime ea unaryUnit fval) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ scEntryBits (fB x) (fval x)) :=
  (((hval.prodMk (computableInPolyTime_const ea encodeBool true)).comp
      computableInPolyTime_list_replicate).prodMk
    ((((hB.prodMk hval).comp computableInPolyTime_sub_unary).prodMk
        (computableInPolyTime_const ea encodeBool false)).comp
      computableInPolyTime_list_replicate)).comp computableInPolyTime_list_append

private lemma poly_list_append {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma mshcrpPayloadBits_setCoverRelay (SC : SetCoverInstance) (k : ℕ) :
    let M := SC.numSets
    let N := SC.numElems
    let V := 1 + M + N
    let B := N + k + 2
    mshcrpPayloadBits (setCoverRelayInstance SC k) =
      (List.range V).map (scOrigBool V) ++
        (List.range V).map (scDestBool M) ++
        (List.range V).map (scHubBool M) ++
        (List.range V).flatMap (fun i ↦ (List.range V).map fun j ↦ scODBool M i j) ++
        (List.range V).flatMap (fun i ↦ (List.range V).map fun j ↦ scArcBool SC i j) ++
        (List.range V).flatMap (fun o ↦ (List.range V).flatMap fun d ↦
          scEntryBits B (if decide (o = 0) && decide (1 + M ≤ d) then 1 else 0)) ++
        (List.range V).flatMap (fun _ ↦ (List.range V).flatMap fun _ ↦ scEntryBits B 0) ++
        (List.range V).flatMap (fun h ↦ (List.range 2).flatMap fun l₁ ↦
          (List.range 2).flatMap fun l₂ ↦
            scEntryBits B
              (if decide (1 ≤ h) && decide (h < 1 + M) &&
                  (decide (l₁ = 0) && decide (l₂ = 1)) then 1 else 0)) ++
        scEntryBits B 0 ++
        (List.range V).flatMap (fun h ↦
          scEntryBits B (if decide (1 ≤ h) && decide (h < 1 + M) then k + 1 else 0)) ++
        (List.range V).flatMap (fun h ↦ (List.range 2).flatMap fun l ↦
          scEntryBits B
            (if decide (1 ≤ h) && decide (h < 1 + M) && decide (l = 1) then N else 0)) ++
        scEntryBits B 0 := by
  dsimp only
  rw [mshcrpPayloadBits_def]
  have hfinRange1 : List.finRange 1 = [0] := rfl
  have h1 : encodeVertexSet (setCoverRelayInstance SC k).origins =
      (List.range (1 + SC.numSets + SC.numElems)).map
        (scOrigBool (1 + SC.numSets + SC.numElems)) := by
    rw [encodeVertexSet_def]
    refine map_finRange_eq_range (setCoverRelayInstance SC k).numNodes _ _ fun i ↦ ?_
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    let i' : Fin (1 + SC.numSets + SC.numElems) := ⟨i.1, i.2⟩
    have hi_eq : i ∈ (setCoverRelayInstance SC k).origins ↔
        i' ∈ ({⟨0, by omega⟩} : Finset (Fin (1 + SC.numSets + SC.numElems))) := Iff.rfl
    rw [hi_eq, Finset.mem_singleton, Fin.ext_iff]
    simp only [i', scOrigBool, decide_eq_true_eq]
    exact ⟨fun hi ↦ ⟨by omega, hi⟩, fun ⟨_, hi⟩ ↦ hi⟩
  have h2 : encodeVertexSet (setCoverRelayInstance SC k).destinations =
      (List.range (1 + SC.numSets + SC.numElems)).map (scDestBool SC.numSets) := by
    rw [encodeVertexSet_def]
    refine map_finRange_eq_range (setCoverRelayInstance SC k).numNodes _ _ fun i ↦ ?_
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    let i' : Fin (1 + SC.numSets + SC.numElems) := ⟨i.1, i.2⟩
    have hi_eq : i ∈ (setCoverRelayInstance SC k).destinations ↔
        i' ∈ (Finset.univ.filter fun u : Fin (1 + SC.numSets + SC.numElems) ↦
          1 + SC.numSets ≤ u.1) := Iff.rfl
    rw [hi_eq, Finset.mem_filter]
    simp [i', scDestBool]
  have h3 : encodeVertexSet (setCoverRelayInstance SC k).hubs =
      (List.range (1 + SC.numSets + SC.numElems)).map (scHubBool SC.numSets) := by
    rw [encodeVertexSet_def]
    refine map_finRange_eq_range (setCoverRelayInstance SC k).numNodes _ _ fun i ↦ ?_
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    let i' : Fin (1 + SC.numSets + SC.numElems) := ⟨i.1, i.2⟩
    have hi_eq : i ∈ (setCoverRelayInstance SC k).hubs ↔
        i' ∈ (Finset.univ.filter fun u : Fin (1 + SC.numSets + SC.numElems) ↦
          1 ≤ u.1 ∧ u.1 < 1 + SC.numSets) := Iff.rfl
    rw [hi_eq, Finset.mem_filter]
    simp [i', scHubBool]
  have h4 : encodePairSet (setCoverRelayInstance SC k).odPairs =
      (List.range (1 + SC.numSets + SC.numElems)).flatMap (fun i ↦
        (List.range (1 + SC.numSets + SC.numElems)).map fun j ↦ scODBool SC.numSets i j) := by
    rw [encodePairSet_def]
    refine flatMap_finRange_eq_range (setCoverRelayInstance SC k).numNodes _ _ fun i ↦ ?_
    refine map_finRange_eq_range (setCoverRelayInstance SC k).numNodes _ _ fun j ↦ ?_
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    let i' : Fin (1 + SC.numSets + SC.numElems) := ⟨i.1, i.2⟩
    let j' : Fin (1 + SC.numSets + SC.numElems) := ⟨j.1, j.2⟩
    have hij_eq : (i, j) ∈ (setCoverRelayInstance SC k).odPairs ↔
        (i', j') ∈ (Finset.univ.filter fun p :
          Fin (1 + SC.numSets + SC.numElems) × Fin (1 + SC.numSets + SC.numElems) ↦
            p.1.1 = 0 ∧ 1 + SC.numSets ≤ p.2.1) := Iff.rfl
    rw [hij_eq, Finset.mem_filter]
    simp [i', j', scODBool]
  have h5 : encodePairSet (setCoverRelayInstance SC k).arcs =
      (List.range (1 + SC.numSets + SC.numElems)).flatMap (fun i ↦
        (List.range (1 + SC.numSets + SC.numElems)).map fun j ↦ scArcBool SC i j) := by
    rw [encodePairSet_def]
    refine flatMap_finRange_eq_range (setCoverRelayInstance SC k).numNodes _ _ fun i ↦ ?_
    refine map_finRange_eq_range (setCoverRelayInstance SC k).numNodes _ _ fun j ↦ ?_
    have hj2 : j.1 < 1 + SC.numSets + SC.numElems := j.2
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    let i' : Fin (1 + SC.numSets + SC.numElems) := ⟨i.1, i.2⟩
    let j' : Fin (1 + SC.numSets + SC.numElems) := ⟨j.1, j.2⟩
    have hij_eq : (i, j) ∈ (setCoverRelayInstance SC k).arcs ↔
        (i', j') ∈ (Finset.univ.filter fun a :
          Fin (1 + SC.numSets + SC.numElems) × Fin (1 + SC.numSets + SC.numElems) ↦
            (a.1.1 = 0 ∧ 1 ≤ a.2.1 ∧ a.2.1 < 1 + SC.numSets) ∨
              ∃ hj : 1 ≤ a.1.1 ∧ a.1.1 < 1 + SC.numSets,
                ∃ hv : 1 + SC.numSets ≤ a.2.1,
                  (⟨a.2.1 - (1 + SC.numSets), by omega⟩ : Fin SC.numElems) ∈
                    SC.sets ⟨a.1.1 - 1, by omega⟩) := Iff.rfl
    rw [hij_eq, Finset.mem_filter]
    simp only [i', j', Finset.mem_univ, true_and, scArcBool, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (h_a | ⟨⟨hi1, hiM⟩, hjM, hmem⟩)
      · exact Or.inl h_a
      · have hi_sub : i.1 - 1 < SC.numSets := by omega
        have hj_sub : j.1 - (1 + SC.numSets) < SC.numElems := by omega
        have hbit := setCoverBits_getD_entry SC ⟨i.1 - 1, hi_sub⟩ ⟨j.1 - (1 + SC.numSets), hj_sub⟩
        rw [decide_eq_true hmem] at hbit
        exact Or.inr ⟨⟨hi1, hiM⟩, hjM, hi_sub, hj_sub, hbit⟩
    · rintro (h_a | ⟨⟨hi1, hiM⟩, hjM, hi_sub, hj_sub, hbit⟩)
      · exact Or.inl h_a
      · rw [setCoverBits_getD_entry SC ⟨i.1 - 1, hi_sub⟩ ⟨j.1 - (1 + SC.numSets), hj_sub⟩] at hbit
        exact Or.inr ⟨⟨hi1, hiM⟩, hjM, of_decide_eq_true hbit⟩
  have h6 : encodeDemandBits (setCoverRelayInstance SC k) =
      (List.range (1 + SC.numSets + SC.numElems)).flatMap (fun o ↦
        (List.range (1 + SC.numSets + SC.numElems)).flatMap fun d ↦
          scEntryBits (SC.numElems + k + 2)
            (if decide (o = 0) && decide (1 + SC.numSets ≤ d) then 1 else 0)) := by
    rw [encodeDemandBits_def]
    simp only [setCoverRelayInstance_numSeasonSteps, setCoverRelayInstance_numPeriods,
      setCoverRelayInstance_numScenarios, hfinRange1, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine flatMap_finRange_eq_range (1 + SC.numSets + SC.numElems) _ _ fun o ↦ ?_
    refine flatMap_finRange_eq_range (1 + SC.numSets + SC.numElems) _ _ fun d ↦ ?_
    rw [← scEntryBits_eq_encodeFinEntry, setCoverRelayInstance_demand_apply]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> rfl
  have h7 : encodeTravelTimeBits (setCoverRelayInstance SC k) =
      (List.range (1 + SC.numSets + SC.numElems)).flatMap (fun _ ↦
        (List.range (1 + SC.numSets + SC.numElems)).flatMap fun _ ↦
          scEntryBits (SC.numElems + k + 2) 0) := by
    rw [encodeTravelTimeBits_def]
    simp only [setCoverRelayInstance_numSeasonSteps, setCoverRelayInstance_numPeriods,
      setCoverRelayInstance_numScenarios, hfinRange1, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    refine flatMap_finRange_eq_range (1 + SC.numSets + SC.numElems) _ _ fun _ ↦ ?_
    refine flatMap_finRange_eq_range (1 + SC.numSets + SC.numElems) _ _ fun _ ↦ rfl
  have h8 : encodeHubCostBits (setCoverRelayInstance SC k) =
      (List.range (1 + SC.numSets + SC.numElems)).flatMap (fun h ↦
        (List.range 2).flatMap fun l₁ ↦ (List.range 2).flatMap fun l₂ ↦
          scEntryBits (SC.numElems + k + 2)
            (if decide (1 ≤ h) && decide (h < 1 + SC.numSets) &&
                (decide (l₁ = 0) && decide (l₂ = 1)) then 1 else 0)) := by
    rw [encodeHubCostBits_def]
    refine flatMap_finRange_eq_range (1 + SC.numSets + SC.numElems) _ _ fun h ↦ ?_
    refine flatMap_finRange_eq_range 2 _ _ fun l₁ ↦ ?_
    refine flatMap_finRange_eq_range 2 _ _ fun l₂ ↦ ?_
    rw [← scEntryBits_eq_encodeFinEntry, setCoverRelayInstance_hubCost_apply]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    split_ifs <;> rfl
  have h9 : encodeFinEntry (setCoverRelayInstance SC k).entryBound
      (setCoverRelayInstance SC k).flowUnitCost =
      scEntryBits (SC.numElems + k + 2) 0 := rfl
  have h10 : encodeExtraCapPenaltyBits (setCoverRelayInstance SC k) =
      (List.range (1 + SC.numSets + SC.numElems)).flatMap (fun h ↦
        scEntryBits (SC.numElems + k + 2)
          (if decide (1 ≤ h) && decide (h < 1 + SC.numSets) then k + 1 else 0)) := by
    rw [encodeExtraCapPenaltyBits_def]
    refine flatMap_finRange_eq_range (1 + SC.numSets + SC.numElems) _ _ fun h ↦ ?_
    rw [← scEntryBits_eq_encodeFinEntry, setCoverRelayInstance_extraCapPenalty_apply]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> rfl
  have h11 : encodeHubCapBits (setCoverRelayInstance SC k) =
      (List.range (1 + SC.numSets + SC.numElems)).flatMap (fun h ↦
        (List.range 2).flatMap fun l ↦
          scEntryBits (SC.numElems + k + 2)
            (if decide (1 ≤ h) && decide (h < 1 + SC.numSets) && decide (l = 1) then
              SC.numElems else 0)) := by
    rw [encodeHubCapBits_def]
    refine flatMap_finRange_eq_range (1 + SC.numSets + SC.numElems) _ _ fun h ↦ ?_
    refine flatMap_finRange_eq_range 2 _ _ fun l ↦ ?_
    rw [← scEntryBits_eq_encodeFinEntry, setCoverRelayInstance_hubCap_apply]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    split_ifs <;> rfl
  have h12 : encodeProbExtraBits (setCoverRelayInstance SC k) =
      scEntryBits (SC.numElems + k + 2) 0 := by
    rw [encodeProbExtraBits_def]
    simp only [setCoverRelayInstance_numSeasonSteps, setCoverRelayInstance_numScenarios,
      hfinRange1, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- `setCoverToMSHCRP` is computable in polynomial time from `encodeSetCoverDecision` to
`encodeMSHCRPDecision`. -/
theorem computableInPolyTime_setCoverToMSHCRP :
    ComputableInPolyTime encodeSetCoverDecision encodeMSHCRPDecision setCoverToMSHCRP := by
  have hSC : ComputableInPolyTime encodeSetCoverDecision encodeSetCover Prod.fst :=
    computableInPolyTime_fst encodeSetCover unaryUnit
  have hk : ComputableInPolyTime encodeSetCoverDecision unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeSetCover unaryUnit
  have hM : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numSets) :=
    hSC.comp computableInPolyTime_numSets_setCover
  have hN : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun I ↦ I.1.numElems) :=
    hSC.comp computableInPolyTime_numElems_setCover
  have hbits : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ setCoverBits I.1) := hSC.comp computableInPolyTime_bits_setCover
  have hV : ComputableInPolyTime encodeSetCoverDecision unaryUnit
      (fun I ↦ 1 + I.1.numSets + I.1.numElems) :=
    ((((computableInPolyTime_const _ unaryUnit 1).prodMk hM).comp
        computableInPolyTime_add_unary).prodMk hN).comp computableInPolyTime_add_unary
  have hB : ComputableInPolyTime encodeSetCoverDecision unaryUnit
      (fun I ↦ I.1.numElems + I.2 + 2) :=
    (((hN.prodMk hk).comp computableInPolyTime_add_unary).prodMk
        (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_add_unary
  have h0 : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun _ ↦ 0) :=
    computableInPolyTime_const _ unaryUnit 0
  have h1 : ComputableInPolyTime encodeSetCoverDecision unaryUnit (fun _ ↦ 1) :=
    computableInPolyTime_const _ unaryUnit 1
  have hhdr : ComputableInPolyTime encodeSetCoverDecision
      (id : List mshcrpHeaderAlphabet → List mshcrpHeaderAlphabet)
      (fun I ↦ encodeMSHCRPHeader (setCoverRelayInstance I.1 I.2)) := by
    have hraw :=
      (((hV.prodMk h0).prodMk (h1.prodMk h0)).prodMk ((h0.prodMk hB).prodMk (h0.prodMk hk)))
    rcases computableInPolyTime_iff.mp hraw with ⟨Mh⟩
    refine computableInPolyTime_iff.mpr
      ⟨{ tm := Mh.tm, inputAlphabet := Mh.inputAlphabet, outputAlphabet := Mh.outputAlphabet,
         time := Mh.time, outputsFun := fun I ↦ ?_ }⟩
    rw [encodeMSHCRPHeader_def, setCoverRelayInstance_numNodes,
      setCoverRelayInstance_numSeasonSteps, setCoverRelayInstance_numCapLevels,
      setCoverRelayInstance_numPeriods, setCoverRelayInstance_numScenarios,
      setCoverRelayInstance_entryBound, setCoverRelayInstance_periodDaysMinusOne,
      setCoverRelayInstance_budget]
    exact Mh.outputsFun I
  let enc1 := encodeProdList encodeSetCoverDecision unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hf1 : ComputableInPolyTime enc1 encodeSetCoverDecision Prod.fst :=
    computableInPolyTime_fst encodeSetCoverDecision unaryUnit
  have hs1 : ComputableInPolyTime enc1 unaryUnit Prod.snd :=
    computableInPolyTime_snd encodeSetCoverDecision unaryUnit
  have hf2 : ComputableInPolyTime enc2 enc1 Prod.fst := computableInPolyTime_fst enc1 unaryUnit
  have hs2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := computableInPolyTime_snd enc1 unaryUnit
  have hf3 : ComputableInPolyTime enc3 enc2 Prod.fst := computableInPolyTime_fst enc2 unaryUnit
  have hs3 : ComputableInPolyTime enc3 unaryUnit Prod.snd := computableInPolyTime_snd enc2 unaryUnit
  have h_p1 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).map
        (scOrigBool (1 + I.1.numSets + I.1.numElems))) :=
    hV.build_bool_list
      ((((computableInPolyTime_const enc1 unaryUnit 0).prodMk (hf1.comp hV)).comp
          computableInPolyTime_lt_unary).and
        ((hs1.prodMk (computableInPolyTime_const enc1 unaryUnit 0)).comp
          computableInPolyTime_eq_unary))
  have h_p2 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).map (scDestBool I.1.numSets)) :=
    hV.build_bool_list
      (((((computableInPolyTime_const enc1 unaryUnit 1).prodMk (hf1.comp hM)).comp
            computableInPolyTime_add_unary).prodMk hs1).comp computableInPolyTime_le_unary)
  have h_p3 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).map (scHubBool I.1.numSets)) :=
    hV.build_bool_list
      ((((computableInPolyTime_const enc1 unaryUnit 1).prodMk hs1).comp
          computableInPolyTime_le_unary).and
        ((hs1.prodMk
          (((computableInPolyTime_const enc1 unaryUnit 1).prodMk (hf1.comp hM)).comp
            computableInPolyTime_add_unary)).comp computableInPolyTime_lt_unary))
  have h_od_ij : ComputableInPolyTime enc2 encodeBool
      (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦ scODBool q.1.1.1.numSets q.1.2 q.2) :=
    (((hf2.comp hs1).prodMk (computableInPolyTime_const enc2 unaryUnit 0)).comp
        computableInPolyTime_eq_unary).and
      (((((computableInPolyTime_const enc2 unaryUnit 1).prodMk
            ((hf2.comp hf1).comp hM)).comp computableInPolyTime_add_unary).prodMk hs2).comp
        computableInPolyTime_le_unary)
  have h_p4 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun i ↦
        (List.range (1 + I.1.numSets + I.1.numElems)).map fun j ↦ scODBool I.1.numSets i j) :=
    hV.build_flatMap_bool ((hf1.comp hV).build_bool_list h_od_ij)
  have h_arc_ij : ComputableInPolyTime enc2 encodeBool
      (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦ scArcBool q.1.1.1 q.1.2 q.2) := by
    have hqI : ComputableInPolyTime enc2 encodeSetCoverDecision (fun q ↦ q.1.1) := hf2.comp hf1
    have hqM := hqI.comp hM
    have hqN := hqI.comp hN
    have hqbits := hqI.comp hbits
    have hi : ComputableInPolyTime enc2 unaryUnit
        (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦ q.1.2) := hf2.comp hs1
    have hj : ComputableInPolyTime enc2 unaryUnit
        (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦ q.2) := hs2
    have h1M := ((computableInPolyTime_const enc2 unaryUnit 1).prodMk hqM).comp
      computableInPolyTime_add_unary
    have h_case1 :=
      ((hi.prodMk (computableInPolyTime_const enc2 unaryUnit 0)).comp
          computableInPolyTime_eq_unary).and
        ((((computableInPolyTime_const enc2 unaryUnit 1).prodMk hj).comp
            computableInPolyTime_le_unary).and
          ((hj.prodMk h1M).comp computableInPolyTime_lt_unary))
    have hi_sub1 := (hi.prodMk (computableInPolyTime_const enc2 unaryUnit 1)).comp
      computableInPolyTime_sub_unary
    have hj_sub1M := (hj.prodMk h1M).comp computableInPolyTime_sub_unary
    have hidx := (((hi_sub1.prodMk hqN).comp computableInPolyTime_mul_unary).prodMk hj_sub1M).comp
      computableInPolyTime_add_unary
    have hbit := (hqbits.prodMk hidx).comp computableInPolyTime_list_getD
    have h_case2 :=
      ((((computableInPolyTime_const enc2 unaryUnit 1).prodMk hi).comp
            computableInPolyTime_le_unary).and
          ((hi.prodMk h1M).comp computableInPolyTime_lt_unary)).and
        (((h1M.prodMk hj).comp computableInPolyTime_le_unary).and
          (((hi_sub1.prodMk hqM).comp computableInPolyTime_lt_unary).and
            (((hj_sub1M.prodMk hqN).comp computableInPolyTime_lt_unary).and hbit)))
    exact h_case1.or h_case2
  have h_p5 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun i ↦
        (List.range (1 + I.1.numSets + I.1.numElems)).map fun j ↦ scArcBool I.1 i j) :=
    hV.build_flatMap_bool ((hf1.comp hV).build_bool_list h_arc_ij)
  have h_dem_od : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦
        scEntryBits (q.1.1.1.numElems + q.1.1.2 + 2)
          (if decide (q.1.2 = 0) && decide (1 + q.1.1.1.numSets ≤ q.2) then 1 else 0)) :=
    poly_entry ((hf2.comp hf1).comp hB)
      (ComputableInPolyTime.ite h_od_ij (computableInPolyTime_const enc2 unaryUnit 1)
        (computableInPolyTime_const enc2 unaryUnit 0))
  have h_p6 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun o ↦
        (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun d ↦
          scEntryBits (I.1.numElems + I.2 + 2)
            (if decide (o = 0) && decide (1 + I.1.numSets ≤ d) then 1 else 0)) :=
    hV.build_flatMap_bool ((hf1.comp hV).build_flatMap_bool h_dem_od)
  have h_tt_ij : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦
        scEntryBits (q.1.1.1.numElems + q.1.1.2 + 2) 0) :=
    poly_entry ((hf2.comp hf1).comp hB) (computableInPolyTime_const enc2 unaryUnit 0)
  have h_p7 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun _ ↦
        (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun _ ↦
          scEntryBits (I.1.numElems + I.2 + 2) 0) :=
    hV.build_flatMap_bool ((hf1.comp hV).build_flatMap_bool h_tt_ij)
  have h_hc_entry : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun r : ((SetCoverDecisionInstance × ℕ) × ℕ) × ℕ ↦
        scEntryBits (r.1.1.1.1.numElems + r.1.1.1.2 + 2)
          (if decide (1 ≤ r.1.1.2) && decide (r.1.1.2 < 1 + r.1.1.1.1.numSets) &&
              (decide (r.1.2 = 0) && decide (r.2 = 1)) then 1 else 0)) := by
    have hrI : ComputableInPolyTime enc3 encodeSetCoverDecision (fun r ↦ r.1.1.1) :=
      hf3.comp (hf2.comp hf1)
    have hrM := hrI.comp hM
    have hrh : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.1.2) := hf3.comp (hf2.comp hs1)
    have hrl1 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.2) := hf3.comp hs2
    have hrl2 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.2) := hs3
    have hr1M := ((computableInPolyTime_const enc3 unaryUnit 1).prodMk hrM).comp
      computableInPolyTime_add_unary
    have hcond :=
      ((((computableInPolyTime_const enc3 unaryUnit 1).prodMk hrh).comp
            computableInPolyTime_le_unary).and
          ((hrh.prodMk hr1M).comp computableInPolyTime_lt_unary)).and
        (((hrl1.prodMk (computableInPolyTime_const enc3 unaryUnit 0)).comp
            computableInPolyTime_eq_unary).and
          ((hrl2.prodMk (computableInPolyTime_const enc3 unaryUnit 1)).comp
            computableInPolyTime_eq_unary))
    exact poly_entry (hrI.comp hB)
      (ComputableInPolyTime.ite hcond (computableInPolyTime_const enc3 unaryUnit 1)
        (computableInPolyTime_const enc3 unaryUnit 0))
  have h_p8 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun h ↦
        (List.range 2).flatMap fun l₁ ↦ (List.range 2).flatMap fun l₂ ↦
          scEntryBits (I.1.numElems + I.2 + 2)
            (if decide (1 ≤ h) && decide (h < 1 + I.1.numSets) &&
                (decide (l₁ = 0) && decide (l₂ = 1)) then 1 else 0)) :=
    hV.build_flatMap_bool
      ((computableInPolyTime_const enc1 unaryUnit 2).build_flatMap_bool
        ((computableInPolyTime_const enc2 unaryUnit 2).build_flatMap_bool h_hc_entry))
  have h_p9 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ scEntryBits (I.1.numElems + I.2 + 2) 0) := poly_entry hB h0
  have h_p10 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun h ↦
        scEntryBits (I.1.numElems + I.2 + 2)
          (if decide (1 ≤ h) && decide (h < 1 + I.1.numSets) then I.2 + 1 else 0)) := by
    have h1M := ((computableInPolyTime_const enc1 unaryUnit 1).prodMk (hf1.comp hM)).comp
      computableInPolyTime_add_unary
    have hcond :=
      (((computableInPolyTime_const enc1 unaryUnit 1).prodMk hs1).comp
          computableInPolyTime_le_unary).and
        ((hs1.prodMk h1M).comp computableInPolyTime_lt_unary)
    exact hV.build_flatMap_bool
      (poly_entry (hf1.comp hB)
        (ComputableInPolyTime.ite hcond ((hf1.comp hk).comp computableInPolyTime_succ_unary)
          (computableInPolyTime_const enc1 unaryUnit 0)))
  have h_p11 : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ (List.range (1 + I.1.numSets + I.1.numElems)).flatMap fun h ↦
        (List.range 2).flatMap fun l ↦
          scEntryBits (I.1.numElems + I.2 + 2)
            (if decide (1 ≤ h) && decide (h < 1 + I.1.numSets) && decide (l = 1) then
              I.1.numElems else 0)) := by
    have h1M := ((computableInPolyTime_const enc2 unaryUnit 1).prodMk
      ((hf2.comp hf1).comp hM)).comp computableInPolyTime_add_unary
    have hh : ComputableInPolyTime enc2 unaryUnit
        (fun q : (SetCoverDecisionInstance × ℕ) × ℕ ↦ q.1.2) := hf2.comp hs1
    have hcond :=
      ((((computableInPolyTime_const enc2 unaryUnit 1).prodMk hh).comp
            computableInPolyTime_le_unary).and
          ((hh.prodMk h1M).comp computableInPolyTime_lt_unary)).and
        ((hs2.prodMk (computableInPolyTime_const enc2 unaryUnit 1)).comp
          computableInPolyTime_eq_unary)
    exact hV.build_flatMap_bool
      ((computableInPolyTime_const enc1 unaryUnit 2).build_flatMap_bool
        (poly_entry ((hf2.comp hf1).comp hB)
          (ComputableInPolyTime.ite hcond ((hf2.comp hf1).comp hN)
            (computableInPolyTime_const enc2 unaryUnit 0))))
  have hpayload : ComputableInPolyTime encodeSetCoverDecision (id : List Bool → List Bool)
      (fun I ↦ mshcrpPayloadBits (setCoverRelayInstance I.1 I.2)) := by
    have hcat := poly_list_append (poly_list_append (poly_list_append (poly_list_append
      (poly_list_append (poly_list_append (poly_list_append (poly_list_append (poly_list_append
        (poly_list_append (poly_list_append h_p1 h_p2) h_p3) h_p4) h_p5) h_p6) h_p7) h_p8)
        h_p9) h_p10) h_p11) h_p9
    exact hcat.of_eq fun I ↦ (mshcrpPayloadBits_setCoverRelay I.1 I.2).symm
  rcases computableInPolyTime_iff.mp (hhdr.prodMk hpayload) with ⟨Mtot⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := Mtot.tm, inputAlphabet := Mtot.inputAlphabet, outputAlphabet := Mtot.outputAlphabet,
       time := Mtot.time, outputsFun := fun I ↦ ?_ }⟩
  have heq : encodeMSHCRPDecision (setCoverToMSHCRP I) =
      encodeProdList (id : List mshcrpHeaderAlphabet → List mshcrpHeaderAlphabet)
        (id : List Bool → List Bool)
        (encodeMSHCRPHeader (setCoverRelayInstance I.1 I.2),
         mshcrpPayloadBits (setCoverRelayInstance I.1 I.2)) := rfl
  rw [heq]; exact Mtot.outputsFun I

/-- Polynomial-time many-one reduction from `setCoverLanguage` to `mshcrpDecisionLanguage`. -/
theorem polyTimeManyOneReducible_setCover_mshcrp :
    PolyTimeManyOneReducible encodeSetCoverDecision encodeMSHCRPDecision
      setCoverLanguage mshcrpDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToMSHCRP, computableInPolyTime_setCoverToMSHCRP,
      fun I ↦ (setCoverToMSHCRP_mem_mshcrpDecisionLanguage_iff I).symm⟩

/-- Polynomial-time many-one reduction from `setCoverLanguage` to
`literalMSHCRPDecisionLanguage`. -/
theorem polyTimeManyOneReducible_setCover_literalMSHCRP :
    PolyTimeManyOneReducible encodeSetCoverDecision encodeMSHCRPDecision
      setCoverLanguage literalMSHCRPDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToMSHCRP, computableInPolyTime_setCoverToMSHCRP,
      fun I ↦ (setCoverToMSHCRP_mem_literalMSHCRPDecisionLanguage_iff I).symm⟩

/-- `mshcrpDecisionLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeMSHCRPDecision`. -/
theorem mshcrpDecisionLanguage_isNPHard :
    IsNPHard encodeMSHCRPDecision mshcrpDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_setCover.trans polyTimeManyOneReducible_setCover_mshcrp)

/-- `literalMSHCRPDecisionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeMSHCRPDecision`. -/
theorem literalMSHCRPDecisionLanguage_isNPHard :
    IsNPHard encodeMSHCRPDecision literalMSHCRPDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_setCover.trans
      polyTimeManyOneReducible_setCover_literalMSHCRP)

end PolyTimeAndNPHardness


end Papers.arxiv_2406_16010
