module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.RawBFS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Count

/-!
# Polynomial-Time Phase 1, Phase 2a, and Subset Light Recombination

This module implements and certifies in native multitape Turing machine polynomial time
(`ComputableInPolyTime`) three core algorithmic components of Kurt Mehlhorn, *"Maximizing Nash
Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"*
(`arXiv:2411.06924`):

* **Phase 1 (`computeLexMinHeavy`)**: `m^2` rounds of BFS alternating-path augmentation producing
  a lexicographically minimal heavy allocation `H`.
* **Phase 2a (`computeGreedyLight`)**: greedy light-good extension producing a complete allocation
  `B` satisfying `IsGreedyLightExt H B hn`.
* **Subset light recombination (`recombineLightsOnSubset`)**: reassigns light goods inside a subset
  `S` to achieve any feasible target doubled values on `S` while keeping bundles outside `S`
  unchanged.

## Main definitions

* `Papers.arxiv_2411_06924.computeLexMinHeavy`: executable Phase 1.
* `Papers.arxiv_2411_06924.computeGreedyLight`: executable Phase 2a.
* `Papers.arxiv_2411_06924.recombineLightsOnSubset`: executable subset light recombination.

## Main results

* `Papers.arxiv_2411_06924.computeLexMinHeavy_spec` and
  `computableInPolyTime_computeLexMinHeavy`.
* `Papers.arxiv_2411_06924.computeGreedyLight_spec` and
  `computableInPolyTime_computeGreedyLight`.
* `Papers.arxiv_2411_06924.recombineLightsOnSubset_spec` and
  `computableInPolyTime_recombineLightsOnSubset`.
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

/-! ### 1. Phase 1: Polynomial-time LexMin heavy allocation (`computeLexMinHeavy`) -/

/-- Initial valid heavy-respecting assignment: each heavy good goes to its first agent valuing it
heavily, and each light good goes to agent `0`. -/
def initHeavyAssign (raw : RawHalfIntInstance) : List ℕ :=
  (List.range raw.heavyTable.length).map fun g =>
    ((List.range raw.numAgents).find? fun a => raw.isHeavyAt a g).getD 0

/-- One augmentation round of Phase 1: search for a pair `(s, t)` with `hdeg t + 2 ≤ hdeg s`
connected by a BFS alternating path, and augment if found. -/
def phase1Step (raw : RawHalfIntInstance) (assign : List ℕ) : List ℕ :=
  let n := raw.numAgents
  let inS := List.replicate n true
  let cand := (List.range n).flatMap fun s =>
    let sources := (List.range n).map (· == s)
    let parent := bfsParent raw assign inS sources
    let ds := raw.hdegAt assign s
    (List.range n).flatMap fun t =>
      if (parent.getD t none).isSome && decide (raw.hdegAt assign t + 2 ≤ ds) then
        [(s, t)]
      else []
  match cand.head? with
  | none => assign
  | some (s, t) =>
    let sources := (List.range n).map (· == s)
    let parent := bfsParent raw assign inS sources
    bfsAugment raw assign parent t

/-- **Executable Phase 1**: compute a lexicographically minimal heavy allocation in `m^2`
augmentation rounds. -/
def computeLexMinHeavy (raw : RawHalfIntInstance) : List ℕ :=
  (phase1Step raw)^[raw.heavyTable.length * raw.heavyTable.length] (initHeavyAssign raw)

theorem initHeavyAssign_valid {raw : RawHalfIntInstance} (hn : 0 < raw.numAgents) :
    raw.IsValidAssign (initHeavyAssign raw) := by
  refine ⟨by simp [initHeavyAssign], fun g hg => ?_, fun g hg hhg => ?_⟩
  · rw [initHeavyAssign, List.getD_eq_getElem _ _ (by simp [hg]), List.getElem_map,
      List.getElem_range]
    cases hf : (List.range raw.numAgents).find? fun a => raw.isHeavyAt a g with
    | none => simpa using hn
    | some a => simpa using List.mem_range.1 (List.mem_of_find?_eq_some hf)
  · rw [initHeavyAssign, List.getD_eq_getElem _ _ (by simp [hg]), List.getElem_map,
      List.getElem_range]
    cases hf : (List.range raw.numAgents).find? fun a => raw.isHeavyAt a g with
    | none =>
      simp only [RawHalfIntInstance.isHeavyGoodAt_eq, List.any_eq_true, List.mem_range] at hhg
      obtain ⟨a, ha, haH⟩ := hhg
      exact absurd (List.find?_eq_none.1 hf a (List.mem_range.2 ha)) (by simp [haH])
    | some a => simpa using List.find?_some hf

private def hdegSqSum (raw : RawHalfIntInstance) (assign : List ℕ) : ℕ :=
  ∑ a : Fin raw.numAgents, raw.hdegAt assign a.1 * raw.hdegAt assign a.1

private theorem hdegSqSum_le (raw : RawHalfIntInstance) (hn : 0 < raw.numAgents)
    {assign : List ℕ} (hv : raw.IsValidAssign assign) :
    hdegSqSum raw assign ≤ raw.heavyTable.length * raw.heavyTable.length := by
  have hsum := raw.sum_hdegAt_le hn hv
  have h1 : hdegSqSum raw assign ≤
      (∑ a : Fin raw.numAgents, raw.hdegAt assign a.1) * raw.heavyTable.length := by
    dsimp only [hdegSqSum]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ =>
      Nat.mul_le_mul_left _ (raw.hdegAt_le_length assign a.1)
  exact le_trans h1 (Nat.mul_le_mul_right _ hsum)

private theorem phase1Step_spec {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) (hn : 0 < raw.numAgents)
    {assign : List ℕ} (hv : raw.IsValidAssign assign) :
    let assign' := phase1Step raw assign
    raw.IsValidAssign assign' ∧
    (((raw.toHeavyAlloc hq hv).HasNoAugmentingPath ∧ assign' = assign) ∨
      (¬ (raw.toHeavyAlloc hq hv).HasNoAugmentingPath ∧
        hdegSqSum raw assign' + 2 ≤ hdegSqSum raw assign)) := by
  dsimp only [phase1Step]
  set n := raw.numAgents
  set inS := List.replicate n true
  set cand := (List.range n).flatMap fun s =>
    let sources := (List.range n).map (· == s)
    let parent := bfsParent raw assign inS sources
    let ds := raw.hdegAt assign s
    (List.range n).flatMap fun t =>
      if (parent.getD t none).isSome && decide (raw.hdegAt assign t + 2 ≤ ds) then [(s, t)] else []
  have hS : ∀ v : Fin n, v ∈ (Finset.univ : Finset (Fin n)) ↔ inS.getD v.1 false = true := by
    intro v
    have hlt : v.1 < inS.length := by simp only [inS, List.length_replicate]; exact v.2
    rw [List.getD_eq_getElem _ _ hlt]; simp [inS]
  cases hhd : cand.head? with
  | none =>
    refine ⟨hv, Or.inl ⟨?_, rfl⟩⟩
    intro i j hdeg_le hreach
    have hreachIn : (raw.toHeavyAlloc hq hv).ReachableIn Finset.univ i j := by
      clear hdeg_le
      induction hreach with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        exact Relation.ReflTransGen.tail ih ⟨Finset.mem_univ b, Finset.mem_univ c, hstep⟩
    have hsrc : ((List.range n).map (· == i.1)).getD i.1 false = true := by
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact i.2),
        List.getElem_map, List.getElem_range]
      simp
    have hsome := bfsParent_isSome_of_reachableIn hq hv inS ((List.range n).map (· == i.1))
      Finset.univ hS hsrc hreachIn
    have hmem : (i.1, j.1) ∈ cand := by
      dsimp only [cand]
      rw [List.mem_flatMap]
      refine ⟨i.1, List.mem_range.2 i.2, List.mem_flatMap.2 ⟨j.1, List.mem_range.2 j.2, ?_⟩⟩
      have hi_hd := raw.toHeavyAlloc_hdeg hq (hn := hn) hv i
      have hj_hd := raw.toHeavyAlloc_hdeg hq (hn := hn) hv j
      have hle : raw.hdegAt assign j.1 + 2 ≤ raw.hdegAt assign i.1 := by omega
      rw [hsome, decide_eq_true hle]; simp
    have hnil : cand = [] := List.head?_eq_none_iff.1 hhd
    rw [hnil] at hmem; exact List.not_mem_nil hmem
  | some p =>
    rcases p with ⟨s, t⟩
    have hmem : (s, t) ∈ cand := by
      cases hc : cand with
      | nil => rw [hc] at hhd; simp at hhd
      | cons hd tl =>
        rw [hc] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd; exact List.mem_cons_self
    dsimp only [cand] at hmem
    rcases List.mem_flatMap.1 hmem with ⟨s', hs'r, hmem2⟩
    rcases List.mem_flatMap.1 hmem2 with ⟨t', ht'r, hmem3⟩
    have hs_lt : s' < n := List.mem_range.1 hs'r
    have ht_lt : t' < n := List.mem_range.1 ht'r
    split_ifs at hmem3 with hcond
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem3
      obtain ⟨rfl, rfl⟩ := hmem3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hst_ne : s ≠ t := by intro h; subst h; omega
      have ht_not_src : ((List.range n).map (· == s)).getD t false = false := by
        rw [List.getD_eq_getElem _ _
            (by simp only [List.length_map, List.length_range]; exact ht_lt),
          List.getElem_map, List.getElem_range]
        simp [hst_ne.symm]
      -- Also `¬ HasNoAugmentingPath` by `bfsParent_reachable_of_isSome`!
      have hnot_noaug : ¬ (raw.toHeavyAlloc hq hv).HasNoAugmentingPath := by
        intro hno
        obtain ⟨s1, hs1_src, hreachIn⟩ := bfsParent_reachable_of_isSome hq hv inS
          ((List.range n).map (· == s)) Finset.univ hS (t := ⟨t, ht_lt⟩) hcond.1
        have hs1_eq : s1.1 = s := by
          rw [List.getD_eq_getElem _ _
            (by simp only [List.length_map, List.length_range]; exact s1.2),
            List.getElem_map, List.getElem_range] at hs1_src
          simpa using hs1_src
        have hsub : ∀ {a b : Fin n},
            (raw.toHeavyAlloc hq hv).ReachableIn Finset.univ a b →
            (raw.toHeavyAlloc hq hv).Reachable a b := fun h => by
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | @tail b c _ hstep ih => exact Relation.ReflTransGen.tail ih hstep.2.2
        have hreach : (raw.toHeavyAlloc hq hv).Reachable s1 ⟨t, ht_lt⟩ := hsub hreachIn
        have hdeg_le :
            (raw.toHeavyAlloc hq hv).hdeg ⟨t, ht_lt⟩ + 2 ≤ (raw.toHeavyAlloc hq hv).hdeg s1 := by
          rw [raw.toHeavyAlloc_hdeg hq (hn := hn) hv, raw.toHeavyAlloc_hdeg hq (hn := hn) hv,
            hs1_eq]
          exact hcond.2
        exact hno s1 ⟨t, ht_lt⟩ hdeg_le hreach
      obtain ⟨hval', _, _, s0, hs0_lt, hs0_ne, hs0_src, _, hs0_deg, ht_deg, hoth_deg⟩ :=
        bfsAugment_spec hv inS ((List.range n).map (· == s)) ht_lt ht_not_src hcond.1
      have hs0_eq : s0 = s := by
        rw [List.getD_eq_getElem _ _
          (by simp only [List.length_map, List.length_range]; exact hs0_lt),
          List.getElem_map, List.getElem_range] at hs0_src
        simpa using hs0_src
      subst hs0_eq
      refine ⟨hval', Or.inr ⟨hnot_noaug, ?_⟩⟩
      let sf : Fin n := ⟨s0, hs_lt⟩
      let tf : Fin n := ⟨t, ht_lt⟩
      have hstf : sf ≠ tf := fun h => hs0_ne (congrArg Fin.val h)
      have hexp (f : Fin n → ℕ) : ∑ v : Fin n, f v =
          f sf + f tf + ∑ v ∈ (Finset.univ.erase sf).erase tf, f v := by
        have ht_in : tf ∈ (Finset.univ : Finset (Fin n)).erase sf :=
          Finset.mem_erase.2 ⟨hstf.symm, Finset.mem_univ tf⟩
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ sf),
          ← Finset.add_sum_erase _ f ht_in]; omega
      dsimp only [hdegSqSum]
      rw [hexp (fun a => raw.hdegAt (bfsAugment raw assign _ t) a.1 *
          raw.hdegAt (bfsAugment raw assign _ t) a.1),
        hexp (fun a => raw.hdegAt assign a.1 * raw.hdegAt assign a.1)]
      have hrest : ∑ v ∈ (Finset.univ.erase sf).erase tf,
          raw.hdegAt (bfsAugment raw assign _ t) v.1 *
            raw.hdegAt (bfsAugment raw assign _ t) v.1 =
          ∑ v ∈ (Finset.univ.erase sf).erase tf, raw.hdegAt assign v.1 * raw.hdegAt assign v.1 :=
        Finset.sum_congr rfl fun v hv' => by
          have hvt : v.1 ≠ t := fun h => (Finset.mem_erase.1 hv').1 (Fin.ext h)
          have hvs : v.1 ≠ s0 := fun h =>
            (Finset.mem_erase.1 (Finset.mem_erase.1 hv').2).1 (Fin.ext h)
          rw [hoth_deg v.1 v.2 hvs hvt]
      rw [hrest]
      set ds' := raw.hdegAt (bfsAugment raw assign _ t) s0
      set dt := raw.hdegAt assign t
      have hds_eq : raw.hdegAt assign s0 = ds' + 1 := hs0_deg.symm
      have hdt'_eq : raw.hdegAt (bfsAugment raw assign _ t) t = dt + 1 := ht_deg
      dsimp only [sf, tf]
      rw [hds_eq, hdt'_eq]
      have hgap : dt + 1 ≤ ds' := by omega
      nlinarith
    · simp at hmem3

/-- **Correctness of Phase 1 (`computeLexMinHeavy`)**: for any `raw` with `0 < raw.numAgents` and
`1 ≤ raw.q`, `computeLexMinHeavy raw` is valid and induces a lexicographically minimal heavy
allocation. -/
theorem computeLexMinHeavy_spec {raw : RawHalfIntInstance} (hq : 1 ≤
    raw.q) (hn : 0 < raw.numAgents) :
    ∃ hv : raw.IsValidAssign (computeLexMinHeavy raw),
      (raw.toHeavyAlloc hq hv).IsLexMin := by
  set m := raw.heavyTable.length
  have hiter : ∀ k, ∃ hv : raw.IsValidAssign ((phase1Step raw)^[k] (initHeavyAssign raw)),
      (raw.toHeavyAlloc hq hv).HasNoAugmentingPath ∨
      hdegSqSum raw ((phase1Step raw)^[k] (initHeavyAssign raw)) + 2 * k ≤
        hdegSqSum raw (initHeavyAssign raw) := by
    intro k
    induction k with
    | zero => exact ⟨initHeavyAssign_valid hn, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨hv, hcase⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hv', hstep⟩ := phase1Step_spec hq hn hv
      refine ⟨hv', ?_⟩
      rcases hcase with hno | hdec
      · rcases hstep with ⟨hno', heq⟩ | ⟨hnot, _⟩
        · left
          have : raw.toHeavyAlloc hq hv' = raw.toHeavyAlloc hq hv := by
            ext g; simp [RawHalfIntInstance.toHeavyAlloc_owner_val, heq]
          rwa [this]
        · exact absurd hno hnot
      · rcases hstep with ⟨hno', heq⟩ | ⟨_, hdec'⟩
        · left
          have : raw.toHeavyAlloc hq hv' = raw.toHeavyAlloc hq hv := by
            ext g; simp [RawHalfIntInstance.toHeavyAlloc_owner_val, heq]
          rwa [this]
        · right; omega
  obtain ⟨hv, hres⟩ := hiter (m * m)
  dsimp only [computeLexMinHeavy]
  refine ⟨hv, (HeavyAlloc.isLexMin_iff_hasNoAugmentingPath _).2 ?_⟩
  rcases hres with hno | hdec
  · exact hno
  · have hbound : hdegSqSum raw (initHeavyAssign raw) ≤ m * m :=
      hdegSqSum_le raw hn (initHeavyAssign_valid hn)
    by_cases hm0 : m = 0
    · intro i j hdeg_le _
      have h1 := raw.toHeavyAlloc_hdeg hq (hn := hn) hv i
      have h2 := raw.toHeavyAlloc_hdeg hq (hn := hn) hv j
      have hle1 : raw.hdegAt ((phase1Step raw)^[m * m] (initHeavyAssign raw)) i.1 ≤ 0 :=
        hm0 ▸ raw.hdegAt_le_length _ i.1
      have hle2 : raw.hdegAt ((phase1Step raw)^[m * m] (initHeavyAssign raw)) j.1 ≤ 0 :=
        hm0 ▸ raw.hdegAt_le_length _ j.1
      rw [h1, h2] at hdeg_le
      omega
    · have : 0 < m * m := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hm0)
      omega

/-- Size-invariant helper for `phase1Step` even when `raw.numAgents = 0`. -/
private theorem phase1Step_entries_le (raw : RawHalfIntInstance) (assign : List ℕ)
    (hlen : assign.length = raw.heavyTable.length)
    (hmem : ∀ x ∈ assign, x ≤ raw.numAgents) :
    (phase1Step raw assign).length = raw.heavyTable.length ∧
    ∀ x ∈ phase1Step raw assign, x ≤ raw.numAgents := by
  by_cases hn : 0 < raw.numAgents
  · dsimp only [phase1Step]
    set cand := (List.range raw.numAgents).flatMap fun s =>
      let sources := (List.range raw.numAgents).map (· == s)
      let parent := bfsParent raw assign (List.replicate raw.numAgents true) sources
      let ds := raw.hdegAt assign s
      (List.range raw.numAgents).flatMap fun t =>
        if (parent.getD t none).isSome && decide (raw.hdegAt assign t + 2 ≤ ds) then
          [(s, t)]
        else []
    cases hhd : cand.head? with
    | none => exact ⟨hlen, hmem⟩
    | some p =>
      rcases p with ⟨s, t⟩
      have hm : (s, t) ∈ cand := by
        cases hc : cand with
        | nil => rw [hc] at hhd; simp at hhd
        | cons hd tl =>
          rw [hc] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd; exact List.mem_cons_self
      dsimp only [cand] at hm
      rcases List.mem_flatMap.1 hm with ⟨s', hs'r, hm2⟩
      rcases List.mem_flatMap.1 hm2 with ⟨t', ht'r, hm3⟩
      split_ifs at hm3
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm3
        obtain ⟨rfl, rfl⟩ := hm3
        exact bfsAugment_entries_le raw assign _ t raw.numAgents hlen
          (Nat.le_of_lt (List.mem_range.1 ht'r)) hmem
      · simp at hm3
  · have hn0 : raw.numAgents = 0 := by omega
    simp only [phase1Step, hn0, List.range_zero, List.flatMap_nil, List.head?_nil]
    rw [hn0] at hmem
    exact ⟨hlen, hmem⟩

/-- `initHeavyAssign` is computable in polynomial time. -/
theorem computableInPolyTime_initHeavyAssign :
    ComputableInPolyTime initHeavyAssign encRawHalfIntInstance (encList encUnary) := by
  unfold initHeavyAssign
  apply ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_rawNumGoods)
  let encP := encPair encRawHalfIntInstance encUnary
  have hraw : ComputableInPolyTime (fun p : RawHalfIntInstance × ℕ => p.1) encP
      encRawHalfIntInstance := ComputableInPolyTime.fst _ _
  have hg : ComputableInPolyTime (fun p : RawHalfIntInstance × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hfind : ComputableInPolyTime
      (fun p : RawHalfIntInstance × ℕ =>
        (List.range p.1.numAgents).find? fun a => p.1.isHeavyAt a p.2)
      encP (encOption encUnary) := by
    apply ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.range.comp (computableInPolyTime_rawNumAgents.comp hraw))
    let encQ := encPair encP encUnary
    have hraw' := hraw.comp (ComputableInPolyTime.fst encP encUnary)
    have hg' := hg.comp (ComputableInPolyTime.fst encP encUnary)
    have ha : ComputableInPolyTime (fun q : (RawHalfIntInstance × ℕ) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encP encUnary
    exact computableInPolyTime_rawIsHeavyAt.comp ((hraw'.prod ha).prod hg')
  exact ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)

/-- `phase1Step` is computable in polynomial time. -/
theorem computableInPolyTime_phase1Step :
    ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => phase1Step p.1 p.2)
      (encPair encRawHalfIntInstance (encList encUnary)) (encList encUnary) := by
  let encP := encPair encRawHalfIntInstance (encList encUnary)
  have hraw : ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => p.1) encP
      encRawHalfIntInstance := ComputableInPolyTime.fst _ _
  have hass : ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => p.2) encP
      (encList encUnary) := ComputableInPolyTime.snd _ _
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hinS : ComputableInPolyTime
      (fun p : RawHalfIntInstance × List ℕ => List.replicate p.1.numAgents true) encP
      (encList encBool) :=
    ComputableInPolyTime.replicate hn (ComputableInPolyTime.const true)
  -- Helper: given `(p, s)` compute `bfsParent p.1 p.2 (replicate n true) ((range n).map (· == s))`.
  let mkParent (p : RawHalfIntInstance × List ℕ) (s : ℕ) : List (Option ℕ) :=
    bfsParent p.1 p.2 (List.replicate p.1.numAgents true)
      ((List.range p.1.numAgents).map (· == s))
  have hmkParent : ComputableInPolyTime
      (fun q : (RawHalfIntInstance × List ℕ) × ℕ => mkParent q.1 q.2)
      (encPair encP encUnary) (encList (encOption encUnary)) := by
    let encQ := encPair encP encUnary
    have hp : ComputableInPolyTime (fun q : (RawHalfIntInstance × List ℕ) × ℕ => q.1) encQ encP :=
      ComputableInPolyTime.fst _ _
    have hs : ComputableInPolyTime (fun q : (RawHalfIntInstance × List ℕ) × ℕ => q.2) encQ
        encUnary := ComputableInPolyTime.snd _ _
    have hsrc : ComputableInPolyTime
        (fun q : (RawHalfIntInstance × List ℕ) × ℕ => (List.range q.1.1.numAgents).map (· == q.2))
        encQ (encList encBool) := by
      apply ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (hn.comp hp))
      exact (ComputableInPolyTime.snd encQ encUnary).beq
        (hs.comp (ComputableInPolyTime.fst encQ encUnary))
    exact computableInPolyTime_bfsParent.comp ((hp.prod (hinS.comp hp)).prod hsrc)
  have hcand : ComputableInPolyTime
      (fun p : RawHalfIntInstance × List ℕ =>
        (List.range p.1.numAgents).flatMap fun s =>
          let parent := mkParent p s
          let ds := p.1.hdegAt p.2 s
          (List.range p.1.numAgents).flatMap fun t =>
            if (parent.getD t none).isSome && decide (p.1.hdegAt p.2 t + 2 ≤ ds) then
              [(s, t)]
            else [])
      encP (encList (encPair encUnary encUnary)) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
    let encQ := encPair encP encUnary
    apply ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst encP encUnary)))
    let encR := encPair encQ encUnary
    have hq : ComputableInPolyTime
        (fun r : ((RawHalfIntInstance × List ℕ) × ℕ) × ℕ => r.1) encR encQ :=
      ComputableInPolyTime.fst _ _
    have hp := (ComputableInPolyTime.fst encP encUnary).comp hq
    have hs := (ComputableInPolyTime.snd encP encUnary).comp hq
    have ht : ComputableInPolyTime
        (fun r : ((RawHalfIntInstance × List ℕ) × ℕ) × ℕ => r.2) encR encUnary :=
      ComputableInPolyTime.snd _ _
    have hpar := hmkParent.comp hq
    have hb1 := ComputableInPolyTime.optionIsSome
      ((ComputableInPolyTime.listGetD (encA := encOption encUnary) none).comp (hpar.prod ht))
    have hds := computableInPolyTime_rawHdegAt.comp (hp.prod hs)
    have hdt := computableInPolyTime_rawHdegAt.comp (hp.prod ht)
    have hdt2 := ComputableInPolyTime.unary_add.comp (hdt.prod (ComputableInPolyTime.const 2))
    have hb2 := ComputableInPolyTime.unary_le' hdt2 hds
    have hcond := (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
      (encOut := encBool) fun b : Bool × Bool => b.1 && b.2).comp (hb1.prod hb2)
    have hsing := ComputableInPolyTime.cons' (hs.prod ht) (ComputableInPolyTime.const [])
    exact hcond.ite hsing (ComputableInPolyTime.const [])
  have hhead := (ComputableInPolyTime.head? (encPair encUnary encUnary)).comp hcand
  have hbody : ComputableInPolyTime
      (fun q : (RawHalfIntInstance × List ℕ) × (ℕ × ℕ) =>
        bfsAugment q.1.1 q.1.2 (mkParent q.1 q.2.1) q.2.2)
      (encPair encP (encPair encUnary encUnary)) (encList encUnary) := by
    let encB := encPair encP (encPair encUnary encUnary)
    have hp : ComputableInPolyTime
        (fun q : (RawHalfIntInstance × List ℕ) × (ℕ × ℕ) => q.1) encB encP :=
      ComputableInPolyTime.fst _ _
    have hs : ComputableInPolyTime
        (fun q : (RawHalfIntInstance × List ℕ) × (ℕ × ℕ) => q.2.1) encB encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
    have ht : ComputableInPolyTime
        (fun q : (RawHalfIntInstance × List ℕ) × (ℕ × ℕ) => q.2.2) encB encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
    have hpar := hmkParent.comp (hp.prod hs)
    exact computableInPolyTime_bfsAugment.comp ((hp.prod hpar).prod ht)
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : RawHalfIntInstance × List ℕ) (st : ℕ × ℕ) =>
      bfsAugment p.1 p.2 (mkParent p st.1) st.2)
    hhead hass hbody
  convert helim using 1
  funext p; unfold phase1Step
  dsimp only [mkParent, Function.comp_def]
  cases List.head? _ <;> rfl

/-- **Native multitape Turing machine polynomial-time certificate** for Phase 1
(`computeLexMinHeavy`). -/
theorem computableInPolyTime_computeLexMinHeavy :
    ComputableInPolyTime computeLexMinHeavy encRawHalfIntInstance (encList encUnary) := by
  unfold computeLexMinHeavy
  have hm := computableInPolyTime_rawNumGoods
  have hn := computableInPolyTime_rawNumAgents
  have hcount : ComputableInPolyTime
      (fun raw : RawHalfIntInstance => raw.heavyTable.length * raw.heavyTable.length)
      encRawHalfIntInstance encUnary :=
    ComputableInPolyTime.unary_mul.comp (hm.prod hm)
  have hB : PolyBounded (fun raw => (encRawHalfIntInstance raw).length)
      (fun raw => raw.heavyTable.length * (2 * raw.numAgents + 1)) :=
    hm.polyBounded.mul (((PolyBounded.const 2).mul hn.polyBounded).add (.const 1))
  refine ComputableInPolyTime.iterateWith ComputableInPolyTime.id' hcount
    computableInPolyTime_initHeavyAssign computableInPolyTime_phase1Step hB ?_
  intro raw i _
  have hinv : ∀ k, ((phase1Step raw)^[k] (initHeavyAssign raw)).length = raw.heavyTable.length ∧
      ∀ x ∈ (phase1Step raw)^[k] (initHeavyAssign raw), x ≤ raw.numAgents := by
    intro k; induction k with
    | zero =>
      refine ⟨by simp [initHeavyAssign], fun x hx => ?_⟩
      rcases List.mem_map.1 hx with ⟨g, _, rfl⟩
      cases hf : (List.range raw.numAgents).find? fun a => raw.isHeavyAt a g with
      | none => exact Nat.zero_le _
      | some a => exact Nat.le_of_lt (List.mem_range.1 (List.mem_of_find?_eq_some hf))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact phase1Step_entries_le raw _ ih.1 ih.2
  obtain ⟨hlen, hmem⟩ := hinv i
  refine (length_encList_le encUnary _ (b := raw.numAgents) ?_).trans (by rw [hlen])
  intro x hx; simp only [encUnary_apply, List.length_replicate]; exact hmem x hx

/-! ### 2. Phase 2a: Polynomial-time greedy light extension (`computeGreedyLight`) -/

/-- Agent `a < n` minimizing current binary doubled value `raw.doubledValAt assign a`. -/
def minValAgentRaw (raw : RawHalfIntInstance) (assign : List ℕ) : ℕ :=
  (List.range raw.numAgents).foldl
    (fun best a => if raw.doubledValAt assign a < raw.doubledValAt assign best then a else best)
    0

/-- Initial assignment for Phase 2a: heavy goods keep `assignH`, light goods are marked unassigned
via sentinel `raw.numAgents`. -/
def initPhase2aAssign (raw : RawHalfIntInstance) (assignH : List ℕ) : List ℕ :=
  (List.range raw.heavyTable.length).map fun g =>
    if raw.isHeavyGoodAt g then assignH.getD g 0 else raw.numAgents

/-- One greedy step of Phase 2a for good `g`: leave heavy goods untouched; assign light good `g`
to `minValAgentRaw raw assign`. -/
def phase2aStep (raw : RawHalfIntInstance) (assign : List ℕ) (g : ℕ) : List ℕ :=
  if raw.isHeavyGoodAt g then assign
  else listSetD 0 assign g (minValAgentRaw raw assign)

/-- **Executable Phase 2a**: extend a heavy allocation `assignH` greedily with all light goods. -/
def computeGreedyLight (raw : RawHalfIntInstance) (assignH : List ℕ) : List ℕ :=
  (List.range raw.heavyTable.length).foldl (phase2aStep raw) (initPhase2aAssign raw assignH)

theorem minValAgentRaw_spec (raw : RawHalfIntInstance) (assign : List ℕ) (hn : 0 < raw.numAgents) :
    minValAgentRaw raw assign < raw.numAgents ∧
    ∀ a < raw.numAgents,
      raw.doubledValAt assign (minValAgentRaw raw assign) ≤ raw.doubledValAt assign a := by
  have hind : ∀ k ≤ raw.numAgents,
      let b := (List.range k).foldl
        (fun best a => if raw.doubledValAt assign a < raw.doubledValAt assign best then a else best)
        0
      b < raw.numAgents ∧ ∀ a < k, raw.doubledValAt assign b ≤ raw.doubledValAt assign a := by
    intro k hk
    induction k with
    | zero => exact ⟨hn, fun a ha => by omega⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hb_lt, hb_min⟩ := ih (by omega)
      dsimp only
      split_ifs with hlt
      · refine ⟨by omega, fun a ha => ?_⟩
        by_cases hak : a < k
        · exact le_trans (Nat.le_of_lt hlt) (hb_min a hak)
        · have : a = k := by omega
          subst this; exact le_rfl
      · refine ⟨hb_lt, fun a ha => ?_⟩
        by_cases hak : a < k
        · exact hb_min a hak
        · have : a = k := by omega
          subst this; omega
  exact hind raw.numAgents le_rfl

/-- **Correctness of Phase 2a (`computeGreedyLight`)**: given a valid `assignH`,
`computeGreedyLight` returns a valid allocation `B` satisfying
`IsGreedyLightExt (raw.toHeavyAlloc hq hvH) B hn`. -/
theorem computeGreedyLight_spec {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) (hn : 0 < raw.numAgents)
    {assignH : List ℕ} (hvH : raw.IsValidAssign assignH) :
    raw.IsValidAssign (computeGreedyLight raw assignH) ∧
      (raw.toHalfIntInstance hq).IsGreedyLightExt (raw.toHeavyAlloc hq hvH)
        (raw.toBundleAllocation hn (computeGreedyLight raw assignH)) hn := by
  set n := raw.numAgents
  set m := raw.heavyTable.length
  -- Helper: `hdegAt` and `ldegAt` after setting unassigned light good `g` to `a0 < n`.
  have hstep_vals (cur : List ℕ) (hlen : cur.length = m) {g a0 : ℕ} (hg : g < m)
      (hlight : raw.isHeavyGoodAt g = false) (hun : cur.getD g n = n) (ha0 : a0 < n) :
      (∀ v < n, raw.hdegAt (listSetD 0 cur g a0) v = raw.hdegAt cur v) ∧
      (∀ v < n, raw.ldegAt (listSetD 0 cur g a0) v =
        if v = a0 then raw.ldegAt cur a0 + 1 else raw.ldegAt cur v) := by
    have hget (j : ℕ) (hj : j < m) :
        (listSetD 0 cur g a0).getD j n = if j = g then a0 else cur.getD j n := by
      have hj' : j < cur.length := hlen.symm ▸ hj
      have h1 := listSetD_getD 0 cur g a0 hj'
      rw [List.getD_eq_getElem _ _ (by rw [listSetD_length]; exact hj'),
        List.getD_eq_getElem _ _ hj'] at h1 ⊢
      exact h1
    constructor
    · intro v _
      simp only [RawHalfIntInstance.hdegAt_eq_countP]
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      congr 1
      refine List.filter_congr fun j hj => ?_
      have hj_lt : j < m := List.mem_range.1 hj
      rw [hget j hj_lt]
      by_cases hjg : j = g
      · subst hjg; simp [hlight]
      · simp only [hjg, ↓reduceIte]; rfl
    · intro v hv_lt
      have hcnt (l : List ℕ) (a : ℕ) : raw.ldegAt l a =
          ((Finset.range m).filter fun j => raw.isHeavyGoodAt j = false ∧ l.getD j n = a).card := by
        simp only [RawHalfIntInstance.ldegAt_eq_countP]
        rw [List.countP_eq_length_filter]
        have hnd : ((List.range m).filter fun j =>
            !raw.isHeavyGoodAt j && (l.getD j n == a)).Nodup := List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
          Finset.mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
      by_cases hva : v = a0
      · subst hva; simp only [↓reduceIte]
        rw [hcnt, hcnt]
        have hset : (Finset.range m).filter (fun j =>
            raw.isHeavyGoodAt j = false ∧ (listSetD 0 cur g v).getD j n = v) =
            insert g ((Finset.range m).filter fun j =>
              raw.isHeavyGoodAt j = false ∧ cur.getD j n = v) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          by_cases hjg : j = g
          · subst hjg; rw [hget j hg]; simp [hg, hlight]
          · constructor
            · rintro ⟨hjm, hjl, hjv⟩; rw [hget j hjm] at hjv
              simp only [hjg, ↓reduceIte] at hjv; exact Or.inr ⟨hjm, hjl, hjv⟩
            · rintro (rfl | ⟨hjm, hjl, hjv⟩)
              · exact absurd rfl hjg
              · exact ⟨hjm, hjl, by rw [hget j hjm]; simp only [hjg, ↓reduceIte]; exact hjv⟩
        have hnot : g ∉ (Finset.range m).filter fun j =>
            raw.isHeavyGoodAt j = false ∧ cur.getD j n = v := by
          simp only [Finset.mem_filter, Finset.mem_range, hun]
          rintro ⟨_, _, heq⟩; omega
        rw [hset, Finset.card_insert_of_notMem hnot]
      · simp only [hva, ↓reduceIte]
        rw [hcnt, hcnt]
        apply congrArg Finset.card; ext j; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hjm, hjl, hjv⟩; rw [hget j hjm] at hjv
          by_cases hjg : j = g
          · subst hjg; simp only [↓reduceIte] at hjv; exact absurd hjv.symm hva
          · simp only [hjg, ↓reduceIte] at hjv; exact ⟨hjm, hjl, hjv⟩
        · rintro ⟨hjm, hjl, hjv⟩
          refine ⟨hjm, hjl, ?_⟩; rw [hget j hjm]
          by_cases hjg : j = g
          · subst hjg; rw [hun] at hjv; omega
          · simp only [hjg, ↓reduceIte]; exact hjv
  -- Prefix induction over `k ≤ m`!
  have hind : ∀ k ≤ m,
      let cur := (List.range k).foldl (phase2aStep raw) (initPhase2aAssign raw assignH)
      cur.length = m ∧
      (∀ g < m, raw.isHeavyGoodAt g = true → cur.getD g n = assignH.getD g n) ∧
      (∀ g < k, raw.isHeavyGoodAt g = false → cur.getD g n < n) ∧
      (∀ g, k ≤ g → g < m → raw.isHeavyGoodAt g = false → cur.getD g n = n) ∧
      (∀ v < n, 0 < raw.ldegAt cur v → ∀ w < n,
        raw.doubledValAt cur v ≤ raw.doubledValAt cur w + 2) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      have hlen0 : (initPhase2aAssign raw assignH).length = m := by simp [initPhase2aAssign, m]
      refine ⟨hlen0, fun g hg hhg => ?_, fun g hg _ => by omega,
        fun g _ hgm hnh => ?_, fun v hv_lt hpos => ?_⟩
      · dsimp only [initPhase2aAssign]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hg),
          List.getElem_map, List.getElem_range]
        simp only [hhg, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (hvH.1.symm ▸ hg), List.getD_eq_getElem _ _ (hvH.1.symm ▸ hg)]
      · dsimp only [initPhase2aAssign]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hgm),
          List.getElem_map, List.getElem_range]
        simp only [hnh, Bool.false_eq_true, ↓reduceIte]; rfl
      · exfalso
        simp only [RawHalfIntInstance.ldegAt_eq_countP] at hpos
        rw [List.countP_pos_iff] at hpos
        obtain ⟨g, hgm, hcond⟩ := hpos
        simp only [List.mem_range] at hgm
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        dsimp only [initPhase2aAssign] at hcond
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hgm),
          List.getElem_map, List.getElem_range] at hcond
        simp only [hcond.1, Bool.false_eq_true, ↓reduceIte] at hcond
        omega
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hlen, hheavy, hlt_k, hge_k, hgreedy⟩ := ih (by omega)
      set cur := (List.range k).foldl (phase2aStep raw) (initPhase2aAssign raw assignH)
      dsimp only [phase2aStep]
      by_cases hhk : raw.isHeavyGoodAt k = true
      · simp only [hhk, ↓reduceIte]
        refine ⟨hlen, hheavy, fun g hg hnh => ?_, fun g hgk hgm hnh => hge_k g (by omega) hgm hnh,
          hgreedy⟩
        have hlt : g < k := by
          by_cases hgk : g = k
          · subst hgk; rw [hhk] at hnh; exact absurd hnh (by simp)
          · omega
        exact hlt_k g hlt hnh
      · have hnhk : raw.isHeavyGoodAt k = false := Bool.eq_false_iff.2 hhk
        simp only [hnhk, Bool.false_eq_true, ↓reduceIte]
        set a0 := minValAgentRaw raw cur
        obtain ⟨ha0_lt, ha0_min⟩ := minValAgentRaw_spec raw cur hn
        change a0 < n at ha0_lt
        change ∀ w < n, raw.doubledValAt cur a0 ≤ raw.doubledValAt cur w at ha0_min
        have hk_un : cur.getD k n = n := hge_k k le_rfl (by omega) hnhk
        obtain ⟨hhd_eq, hld_eq⟩ := hstep_vals cur hlen (by omega) hnhk hk_un ha0_lt
        have hdv_eq (v : ℕ) (hv : v < n) :
            raw.doubledValAt (listSetD 0 cur k a0) v =
              if v = a0 then raw.doubledValAt cur a0 + 2 else raw.doubledValAt cur v := by
          simp only [RawHalfIntInstance.doubledValAt_eq_mul_add]
          rw [hhd_eq v hv, hld_eq v hv]
          split_ifs with hva
          · subst hva; omega
          · rfl
        have hget (j : ℕ) (hj : j < m) :
            (listSetD 0 cur k a0).getD j n = if j = k then a0 else cur.getD j n := by
          have hj' : j < cur.length := hlen.symm ▸ hj
          have h1 := listSetD_getD 0 cur k a0 hj'
          rw [List.getD_eq_getElem _ _ (by rw [listSetD_length]; exact hj'),
            List.getD_eq_getElem _ _ hj'] at h1 ⊢
          exact h1
        refine ⟨by rw [listSetD_length, hlen], fun g hg hhg => ?_, fun g hg hnh => ?_,
          fun g hgk hgm hnh => ?_, fun v hv_lt hld_pos w hw_lt => ?_⟩
        · rw [hget g hg]
          have hgk : g ≠ k := fun h => by subst h; rw [hnhk] at hhg; exact Bool.false_ne_true hhg
          simp only [hgk, ↓reduceIte]; exact hheavy g hg hhg
        · rw [hget g (by omega)]
          split_ifs with hgk
          · exact ha0_lt
          · exact hlt_k g (by omega) hnh
        · rw [hget g hgm]; simp only [show g ≠ k by omega, ↓reduceIte]
          exact hge_k g (by omega) hgm hnh
        · rw [hdv_eq v hv_lt, hdv_eq w hw_lt]
          have hw_le : raw.doubledValAt cur w ≤
              if w = a0 then raw.doubledValAt cur a0 + 2 else raw.doubledValAt cur w := by
            split_ifs with hwa
            · subst hwa; omega
            · exact le_rfl
          by_cases hva : v = a0
          · subst hva; simp only [↓reduceIte]
            have hmin := ha0_min w hw_lt; omega
          · simp only [hva, ↓reduceIte]
            rw [hld_eq v hv_lt] at hld_pos
            have hld_cur : 0 < raw.ldegAt cur v := by
              split_ifs at hld_pos
              exact hld_pos
            have hgr := hgreedy v hv_lt hld_cur w hw_lt; omega
  obtain ⟨hlen, hheavy, hlight_lt, _, hgreedy⟩ := hind m le_rfl
  have hvB : raw.IsValidAssign (computeGreedyLight raw assignH) := by
    refine ⟨hlen, fun g hg => ?_, fun g hg hhg => ?_⟩
    · cases h : raw.isHeavyGoodAt g
      · exact hlight_lt g hg h
      · change ((List.range m).foldl (phase2aStep raw) (initPhase2aAssign raw assignH)).getD g n < n
        rw [hheavy g hg h]; exact hvH.2.1 g hg
    · change raw.isHeavyAt
        (((List.range m).foldl (phase2aStep raw) (initPhase2aAssign raw assignH)).getD g n) g = true
      rw [hheavy g hg hhg]; exact hvH.2.2 g hg hhg
  refine ⟨hvB, raw.toBundleAllocation_isHeavyRespecting hq hvB, fun g => ?_, fun i hi_ld => ?_⟩
  · have howner : (raw.toHeavyAlloc hq hvB).owner g = (raw.toHeavyAlloc hq hvH).owner g := by
      apply Fin.ext
      exact hheavy g.1.1 g.1.2 ((raw.toHalfIntInstance_isHeavyGood_iff hq g.1).1 g.2)
    rw [← howner, raw.toHeavyAlloc_eq_ofBundle hq hvB]
    exact HeavyAlloc.ofBundle_owner_mem (raw.toBundleAllocation_isHeavyRespecting hq hvB) g
  · rw [raw.toBundleAllocation_doubledVal hq hvB i]
    rw [raw.toBundleAllocation_ldeg hq hvB i] at hi_ld
    obtain ⟨w, hw⟩ := (raw.toHalfIntInstance hq).exists_eq_minDoubledVal
      (raw.toBundleAllocation hn (computeGreedyLight raw assignH)) hn
    rw [← hw, raw.toBundleAllocation_doubledVal hq hvB w]
    exact hgreedy i.1 i.2 hi_ld w.1 w.2

/-- `minValAgentRaw` is computable in polynomial time. -/
theorem computableInPolyTime_minValAgentRaw :
    ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => minValAgentRaw p.1 p.2)
      (encPair encRawHalfIntInstance (encList encUnary)) encUnary := by
  unfold minValAgentRaw
  let encP := encPair encRawHalfIntInstance (encList encUnary)
  have hn : ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => p.1.numAgents) encP
      encUnary :=
    computableInPolyTime_rawNumAgents.comp (ComputableInPolyTime.fst _ _)
  have hstep : ComputableInPolyTime
      (fun q : ((RawHalfIntInstance × List ℕ) × ℕ) × ℕ =>
        if q.1.1.1.doubledValAt q.1.1.2 q.2 < q.1.1.1.doubledValAt q.1.1.2 q.1.2 then q.2
        else q.1.2)
      (encPair (encPair encP encUnary) encUnary) encUnary := by
    let encQ := encPair (encPair encP encUnary) encUnary
    have hp : ComputableInPolyTime
        (fun q : ((RawHalfIntInstance × List ℕ) × ℕ) × ℕ => q.1.1) encQ encP :=
      (ComputableInPolyTime.fst encP encUnary).comp (ComputableInPolyTime.fst _ _)
    have hbest : ComputableInPolyTime
        (fun q : ((RawHalfIntInstance × List ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst _ _)
    have ha : ComputableInPolyTime
        (fun q : ((RawHalfIntInstance × List ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hva := computableInPolyTime_rawDoubledValAt.comp (hp.prod ha)
    have hvb := computableInPolyTime_rawDoubledValAt.comp (hp.prod hbest)
    convert (ComputableInPolyTime.binary_lt' hva hvb).ite ha hbest using 1
    funext q; simp only [Function.comp_def, decide_eq_true_eq]
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn)
    (ComputableInPolyTime.const 0) hstep hn.polyBounded ?_
  intro p i hi
  simp only [List.length_range] at hi
  have hle : ((List.range p.1.numAgents).take i).foldl
      (fun best a => if p.1.doubledValAt p.2 a < p.1.doubledValAt p.2 best then a else best) 0 ≤
      p.1.numAgents := by
    have htake : (List.range p.1.numAgents).take i = List.range i := by
      apply List.ext_getElem (by simp [hi])
      intro j hj _; simp
    have hinv : ∀ k ≤ p.1.numAgents,
        (List.range k).foldl
          (fun best a => if p.1.doubledValAt p.2 a < p.1.doubledValAt p.2 best then a else best)
          0 ≤ p.1.numAgents := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ j ihj =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        split_ifs
        · omega
        · exact ihj (by omega)
    rw [htake]; exact hinv i hi
  simpa only [encUnary_apply, List.length_replicate] using hle

/-- **Native multitape Turing machine polynomial-time certificate** for Phase 2a
(`computeGreedyLight`). -/
theorem computableInPolyTime_computeGreedyLight :
    ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => computeGreedyLight p.1 p.2)
      (encPair encRawHalfIntInstance (encList encUnary)) (encList encUnary) := by
  unfold computeGreedyLight
  let encP := encPair encRawHalfIntInstance (encList encUnary)
  have hraw : ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => p.1) encP
      encRawHalfIntInstance := ComputableInPolyTime.fst _ _
  have hassH : ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => p.2) encP
      (encList encUnary) := ComputableInPolyTime.snd _ _
  have hm := computableInPolyTime_rawNumGoods.comp hraw
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hinit : ComputableInPolyTime
      (fun p : RawHalfIntInstance × List ℕ => initPhase2aAssign p.1 p.2) encP (encList encUnary)
        := by
    unfold initPhase2aAssign
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm)
    let encQ := encPair encP encUnary
    have hraw' := hraw.comp (ComputableInPolyTime.fst encP encUnary)
    have hassH' := hassH.comp (ComputableInPolyTime.fst encP encUnary)
    have hg : ComputableInPolyTime (fun q : (RawHalfIntInstance × List ℕ) × ℕ => q.2) encQ
        encUnary := ComputableInPolyTime.snd encP encUnary
    have hcond := computableInPolyTime_rawIsHeavyGoodAt.comp (hraw'.prod hg)
    have hget := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hassH'.prod hg)
    exact hcond.ite hget (computableInPolyTime_rawNumAgents.comp hraw')
  have hstep : ComputableInPolyTime
      (fun q : (RawHalfIntInstance × List ℕ) × ℕ => phase2aStep q.1.1 q.1.2 q.2)
      (encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary) (encList encUnary) := by
    unfold phase2aStep
    let encQ := encPair (encPair encRawHalfIntInstance (encList encUnary)) encUnary
    have hp : ComputableInPolyTime
        (fun q : (RawHalfIntInstance × List ℕ) × ℕ => q.1) encQ encP :=
      ComputableInPolyTime.fst _ _
    have hraw' := hraw.comp hp
    have hass' := hassH.comp hp
    have hg : ComputableInPolyTime (fun q : (RawHalfIntInstance × List ℕ) × ℕ => q.2) encQ
        encUnary := ComputableInPolyTime.snd _ _
    have hcond := computableInPolyTime_rawIsHeavyGoodAt.comp (hraw'.prod hg)
    have hmin := computableInPolyTime_minValAgentRaw.comp hp
    have hset := (computableInPolyTime_listSetD (encA :=
      encUnary) 0).comp ((hass'.prod hg).prod hmin)
    exact hcond.ite hass' hset
  have hn : ComputableInPolyTime (fun p : RawHalfIntInstance × List ℕ => p.1.numAgents) encP
      encUnary :=
    computableInPolyTime_rawNumAgents.comp (ComputableInPolyTime.fst _ _)
  have hB : PolyBounded (fun p => (encP p).length)
      (fun p => p.1.heavyTable.length * (2 * (p.1.numAgents + (encP p).length) + 1)) :=
    hm.polyBounded.mul (((PolyBounded.const 2).mul (hn.polyBounded.add .self)).add (.const 1))
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encB := encList encUnary) hraw (ComputableInPolyTime.range.comp hm) hinit hstep hB ?_
  intro p i hi
  simp only [List.length_range] at hi
  have hH_le : ∀ x ∈ p.2, x ≤ (encP p).length := by
    intro x hx
    have h1 := SizedListEncoding.length_elem_le (encA := encUnary) (encL :=
      encList encUnary) p.2 x hx
    have h2 : (encList encUnary p.2).length ≤ (encP p).length := by
      simp only [encP, length_encPair]; omega
    simp only [encUnary_apply, List.length_replicate] at h1; omega
  have htake : (List.range p.1.heavyTable.length).take i = List.range i := by
    apply List.ext_getElem (by simp [hi])
    intro r hr _; simp
  have hinv : ∀ j ≤ p.1.heavyTable.length,
      let cur := (List.range j).foldl (phase2aStep p.1) (initPhase2aAssign p.1 p.2)
      cur.length = p.1.heavyTable.length ∧ ∀ x ∈ cur, x ≤ p.1.numAgents + (encP p).length := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by simp [initPhase2aAssign], fun x hx => ?_⟩
      rcases List.mem_map.1 hx with ⟨g, _, rfl⟩
      split_ifs
      · by_cases hlt : g < p.2.length
        · rw [List.getD_eq_getElem _ _ hlt]
          have := hH_le _ (List.getElem_mem hlt); omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
      · omega
    | succ j ihj =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hl, hm'⟩ := ihj (by omega)
      dsimp only [phase2aStep]
      split_ifs
      · exact ⟨hl, hm'⟩
      · refine ⟨by rw [listSetD_length, hl], fun x hx => ?_⟩
        rcases mem_listSetD hx with rfl | hx'
        · by_cases hn0 : 0 < p.1.numAgents
          · have hlt_a := (minValAgentRaw_spec p.1
              ((List.range j).foldl (phase2aStep p.1) (initPhase2aAssign p.1 p.2)) hn0).1
            omega
          · have h0 : p.1.numAgents = 0 := by omega
            simp [minValAgentRaw, h0]
        · exact hm' x hx'
  rw [htake]
  obtain ⟨hl, hm'⟩ := hinv i hi
  refine (length_encList_le encUnary _ (b := p.1.numAgents + (encP p).length) ?_).trans (by rw [hl])
  intro x hx; simp only [encUnary_apply, List.length_replicate]; exact hm' x hx

/-! ### 3. Executable subset light recombination (`recombineLightsOnSubset`) -/

/-- Unary-capped half-difference `min (m + 1) (diff / 2)` computed directly from binary `diff` via
a unary `countP` over `0..m`. -/
def needLightRaw (m diff : ℕ) : ℕ :=
  (List.range (m + 1)).countP fun i => decide (2 * i + 2 ≤ diff)

theorem needLightRaw_eq (m diff : ℕ) : needLightRaw m diff = min (m + 1) (diff / 2) := by
  have aux : ∀ k : ℕ, ((List.range k).countP fun i => decide (2 * i + 2 ≤ diff)) =
      min k (diff / 2) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
      by_cases h : 2 * k + 2 ≤ diff
      · simp [h]; omega
      · simp [h]; omega
  exact aux (m + 1)

theorem computableInPolyTime_needLightRaw :
    ComputableInPolyTime (fun p : ℕ × ℕ => needLightRaw p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  unfold needLightRaw
  let encP := encPair encUnary encNat
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary :=
    ComputableInPolyTime.fst _ _
  have hdiff : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd _ _
  have hm1 := ComputableInPolyTime.unary_add.comp (hm.prod (ComputableInPolyTime.const 1))
  apply ComputableInPolyTime.countPWithInput (ComputableInPolyTime.range.comp hm1)
  have hi := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary)
  have hdiff' := hdiff.comp (ComputableInPolyTime.fst encP encUnary)
  have h2i2 := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hi)
    (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.binary_le' h2i2 hdiff'

/-- Reassign light goods owned inside `inS` under `assign` so that, combined with the heavy
assignment `assignH`, every agent `a ∈ S` achieves `targets.getD a 0` (leaving all heavy goods
assigned by `assignH` and all light goods outside `inS` unchanged). -/
def recombineLightsOnSubset (raw : RawHalfIntInstance) (assign assignH : List ℕ)
    (inS : List Bool) (targets : List ℕ) : List ℕ :=
  let n := raw.numAgents
  let m := raw.heavyTable.length
  let lightOwners : List ℕ := (List.range n).flatMap fun a =>
    if inS.getD a false then
      let need := needLightRaw m (targets.getD a 0 - raw.heavyDoubled * raw.hdegAt assignH a)
      List.replicate need a
    else []
  let lightGoodsInS : List ℕ := (List.range m).filter fun g =>
    !raw.isHeavyGoodAt g && inS.getD (assign.getD g n) false
  let pairs := lightGoodsInS.zip lightOwners
  (List.range m).map fun g =>
    if raw.isHeavyGoodAt g then assignH.getD g 0
    else if inS.getD (assign.getD g n) false then
      match pairs.find? fun p => p.1 == g with
      | some (_, a) => a
      | none => assign.getD g 0
    else assign.getD g 0

/-- **Correctness of `recombineLightsOnSubset`**: when `assign` and `assignH` agree outside `inS`
and `targets` has the same sum on `inS` and is feasible (`heavyDoubled * hdeg ≤ t` and matching
parity) for every `a ∈ inS`, `recombineLightsOnSubset` produces a valid assignment preserving
bundles outside `inS`, matching `assignH` on all heavy goods, and hitting `targets[a]` for every
`a ∈ inS`. -/
theorem recombineLightsOnSubset_spec {raw : RawHalfIntInstance}
    {assign assignH : List ℕ} (hv : raw.IsValidAssign assign) (hvH : raw.IsValidAssign assignH)
    (inS : List Bool) (targets : List ℕ)
    (hH_inS : ∀ g < raw.heavyTable.length, raw.isHeavyGoodAt g = true →
      inS.getD (assign.getD g raw.numAgents) false =
        inS.getD (assignH.getD g raw.numAgents) false)
    (hH_out : ∀ g < raw.heavyTable.length, raw.isHeavyGoodAt g = true →
      inS.getD (assign.getD g raw.numAgents) false = false →
      assignH.getD g raw.numAgents = assign.getD g raw.numAgents)
    (ht_sum : ∑ a ∈ (Finset.range raw.numAgents).filter (fun a => inS.getD a false = true),
        targets.getD a 0 =
      ∑ a ∈ (Finset.range raw.numAgents).filter (fun a => inS.getD a false = true),
        raw.doubledValAt assign a)
    (ht_feas : ∀ a < raw.numAgents, inS.getD a false = true →
      raw.heavyDoubled * raw.hdegAt assignH a ≤ targets.getD a 0 ∧
      (targets.getD a 0 - raw.heavyDoubled * raw.hdegAt assignH a) % 2 = 0) :
    let res := recombineLightsOnSubset raw assign assignH inS targets
    raw.IsValidAssign res ∧
    (∀ g < raw.heavyTable.length, raw.isHeavyGoodAt g = true →
      res.getD g raw.numAgents = assignH.getD g raw.numAgents) ∧
    (∀ g < raw.heavyTable.length, inS.getD (assign.getD g raw.numAgents) false = false →
      res.getD g raw.numAgents = assign.getD g raw.numAgents) ∧
    (∀ g < raw.heavyTable.length, inS.getD (assign.getD g raw.numAgents) false = true →
      inS.getD (res.getD g raw.numAgents) false = true) ∧
    (∀ a < raw.numAgents, inS.getD a false = true →
      raw.doubledValAt res a = targets.getD a 0) := by
  set n := raw.numAgents
  set m := raw.heavyTable.length
  set S := (Finset.range n).filter fun a => inS.getD a false = true
  -- Total heavy goods in `S` is identical in `assign` and `assignH`.
  have hsum_hdeg (l : List ℕ) (hl : raw.IsValidAssign l) :
      ∑ a ∈ S, raw.hdegAt l a =
        ((Finset.range m).filter fun g =>
          raw.isHeavyGoodAt g = true ∧ inS.getD (l.getD g n) false = true).card := by
    have h1 (a : ℕ) : raw.hdegAt l a =
        ((Finset.range m).filter fun g => raw.isHeavyGoodAt g = true ∧ l.getD g n = a).card := by
      simp only [RawHalfIntInstance.hdegAt_eq_countP]
      rw [List.countP_eq_length_filter]
      have hnd : ((List.range m).filter fun g =>
          raw.isHeavyGoodAt g && (l.getD g n == a)).Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext g
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
        Finset.mem_range, Bool.and_eq_true, beq_iff_eq]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · congr 1; ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, S]
      constructor
      · rintro ⟨a, ⟨_, haS⟩, hgm, hhg, rfl⟩; exact ⟨hgm, hhg, haS⟩
      · rintro ⟨hgm, hhg, hS⟩; exact ⟨l.getD g n, ⟨hl.2.1 g hgm, hS⟩, hgm, hhg, rfl⟩
    · intro a _ b _ hab
      exact Finset.disjoint_left.2 fun g h1 h2 =>
        hab ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
  have hsum_ldeg (l : List ℕ) (hl : raw.IsValidAssign l) :
      ∑ a ∈ S, raw.ldegAt l a =
        ((Finset.range m).filter fun g =>
          raw.isHeavyGoodAt g = false ∧ inS.getD (l.getD g n) false = true).card := by
    have h1 (a : ℕ) : raw.ldegAt l a =
        ((Finset.range m).filter fun g => raw.isHeavyGoodAt g = false ∧ l.getD g n = a).card := by
      simp only [RawHalfIntInstance.ldegAt_eq_countP]
      rw [List.countP_eq_length_filter]
      have hnd : ((List.range m).filter fun g =>
          !raw.isHeavyGoodAt g && (l.getD g n == a)).Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext g
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
        Finset.mem_range, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · congr 1; ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, S]
      constructor
      · rintro ⟨a, ⟨_, haS⟩, hgm, hhg, rfl⟩; exact ⟨hgm, hhg, haS⟩
      · rintro ⟨hgm, hhg, hS⟩; exact ⟨l.getD g n, ⟨hl.2.1 g hgm, hS⟩, hgm, hhg, rfl⟩
    · intro a _ b _ hab
      exact Finset.disjoint_left.2 fun g h1 h2 =>
        hab ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
  have hsum_hd_eq : ∑ a ∈ S, raw.hdegAt assignH a = ∑ a ∈ S, raw.hdegAt assign a := by
    rw [hsum_hdeg assignH hvH, hsum_hdeg assign hv]
    congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hgm, hhg, hS⟩ => ⟨hgm, hhg, by rwa [hH_inS g hgm hhg]⟩,
      fun ⟨hgm, hhg, hS⟩ => ⟨hgm, hhg, by rwa [← hH_inS g hgm hhg]⟩⟩
  set needRaw : ℕ → ℕ := fun a => (targets.getD a 0 - raw.heavyDoubled * raw.hdegAt assignH a) / 2
  have hsum_needRaw : ∑ a ∈ S, needRaw a = ∑ a ∈ S, raw.ldegAt assign a := by
    have h2 : 2 * ∑ a ∈ S, needRaw a = 2 * ∑ a ∈ S, raw.ldegAt assign a := by
      have hL : ∑ a ∈ S, (raw.heavyDoubled * raw.hdegAt assignH a + 2 * needRaw a) =
          ∑ a ∈ S, targets.getD a 0 := Finset.sum_congr rfl fun a ha => by
        have ⟨ha_lt, haS⟩ := Finset.mem_filter.1 ha
        have ⟨hle, hpar⟩ := ht_feas a (Finset.mem_range.1 ha_lt) haS
        dsimp only [needRaw]; omega
      have hR : ∑ a ∈ S, (raw.heavyDoubled * raw.hdegAt assign a + 2 * raw.ldegAt assign a) =
          ∑ a ∈ S, raw.doubledValAt assign a := rfl
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hL hR
      rw [hsum_hd_eq] at hL
      omega
    omega
  have hneed_le (a : ℕ) (ha : a ∈ S) : needRaw a ≤ m := by
    have hle1 : needRaw a ≤ ∑ b ∈ S, needRaw b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
    rw [hsum_needRaw, hsum_ldeg assign hv] at hle1
    exact le_trans hle1 (le_trans (Finset.card_filter_le _ _) (by simp))
  -- Now compare `lightOwners` and `lightGoodsInS`!
  set lightOwners : List ℕ := (List.range n).flatMap fun a =>
    if inS.getD a false then
      List.replicate (needLightRaw m (targets.getD a 0 - raw.heavyDoubled * raw.hdegAt assignH a)) a
    else []
  set lightGoodsInS : List ℕ := (List.range m).filter fun g =>
    !raw.isHeavyGoodAt g && inS.getD (assign.getD g n) false
  have hlg_nodup : lightGoodsInS.Nodup := List.nodup_range.filter _
  have hlg_len : lightGoodsInS.length = ∑ a ∈ S, raw.ldegAt assign a := by
    rw [hsum_ldeg assign hv, ← List.toFinset_card_of_nodup hlg_nodup]
    congr 1; ext g
    simp only [lightGoodsInS, List.mem_toFinset, List.mem_filter, List.mem_range,
      Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, Bool.not_eq_true']
  have hlo_len : lightOwners.length = ∑ a ∈ S, needRaw a := by
    dsimp only [lightOwners]
    rw [List.length_flatMap]
    have h1 : ((List.range n).map (fun a => (if inS.getD a false = true then
        List.replicate (needLightRaw m (targets.getD a 0 - raw.heavyDoubled * raw.hdegAt assignH a))
          a
        else []).length)).sum =
        ∑ a ∈ Finset.range n, if inS.getD a false = true then needRaw a else 0 := by
      have hrange (k : ℕ) (hk : k ≤ n) :
          ((List.range k).map fun a => (if inS.getD a false = true then
            List.replicate
              (needLightRaw m (targets.getD a 0 - raw.heavyDoubled * raw.hdegAt assignH a)) a
            else []).length).sum =
            ∑ a ∈ Finset.range k, if inS.getD a false = true then needRaw a else 0 := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
            ihk (by omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          split_ifs with hkS
          · have hle := hneed_le k (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hkS⟩)
            rw [List.length_replicate, needLightRaw_eq,
              Nat.min_eq_right (by dsimp only [needRaw] at hle ⊢; omega)]
          · simp
      exact hrange n le_rfl
    simpa only [Function.comp_def, Finset.sum_filter, S] using h1
  have hlen_eq : lightGoodsInS.length = lightOwners.length := by rw [hlg_len, hlo_len, hsum_needRaw]
  have hlo_mem : ∀ a ∈ lightOwners, a < n ∧ inS.getD a false = true := by
    intro a ha
    rcases List.mem_flatMap.1 ha with ⟨b, hbr, hmb⟩
    split_ifs at hmb with hbS
    · have hab : a = b := (List.mem_replicate.1 hmb).2
      subst hab; exact ⟨List.mem_range.1 hbr, hbS⟩
    · simp at hmb
  have hlo_count (a : ℕ) (ha_lt : a < n) (haS : inS.getD a false = true) :
      lightOwners.count a = needRaw a := by
    dsimp only [lightOwners]
    rw [List.count_flatMap]
    have hrange (k : ℕ) (hk : k ≤ n) :
        ((List.range k).map fun b => (if inS.getD b false = true then
          List.replicate
            (needLightRaw m (targets.getD b 0 - raw.heavyDoubled * raw.hdegAt assignH b)) b
          else []).count a).sum =
          if a < k then needRaw a else 0 := by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, ihk (by omega)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        by_cases hak : a = k
        · subst hak
          have hle := hneed_le a (Finset.mem_filter.2 ⟨Finset.mem_range.2 ha_lt, haS⟩)
          simp only [haS, ↓reduceIte, List.count_replicate, beq_self_eq_true, needLightRaw_eq,
            Nat.lt_succ_self, show ¬ a < a by omega, zero_add]
          exact Nat.min_eq_right (by dsimp only [needRaw] at hle ⊢; omega)
        · have hlt_iff : a < k + 1 ↔ a < k := by omega
          have h0 : (if inS.getD k false = true then
              List.replicate
                (needLightRaw m (targets.getD k 0 - raw.heavyDoubled * raw.hdegAt assignH k)) k
              else []).count a = 0 := by
            split_ifs
            · rw [List.count_replicate]; simp [Ne.symm hak]
            · rfl
          rw [h0, add_zero]; simp only [hlt_iff]
    have hn_res := hrange n le_rfl
    simp only [ha_lt, ↓reduceIte] at hn_res
    exact hn_res
  set pairs := lightGoodsInS.zip lightOwners
  have hpairs_find (idx : ℕ) (hidx : idx < lightGoodsInS.length) :
      pairs.find? (fun p => p.1 == lightGoodsInS[idx]'hidx) =
        some (lightGoodsInS[idx]'hidx, lightOwners[idx]'(hlen_eq ▸ hidx)) := by
    have hmem_p : (lightGoodsInS[idx]'hidx, lightOwners[idx]'(hlen_eq ▸ hidx)) ∈ pairs := by
      have h1 : idx < pairs.length := by
        simp only [pairs, List.length_zip, ← hlen_eq, min_self]; exact hidx
      have hget : pairs[idx]'h1 = (lightGoodsInS[idx]'hidx, lightOwners[idx]'(hlen_eq ▸ hidx)) := by
        simp [pairs]
      exact hget ▸ List.getElem_mem h1
    cases hf : pairs.find? (fun p => p.1 == lightGoodsInS[idx]'hidx) with
    | none =>
      exact absurd (List.find?_eq_none.1 hf _ hmem_p) (by simp)
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_eq : p.1 = lightGoodsInS[idx]'hidx := by simpa using List.find?_some hf
      rcases List.getElem_of_mem hp_mem with ⟨k, hk, hpk⟩
      have hk1 : k < lightGoodsInS.length := by
        simp only [pairs, List.length_zip, ← hlen_eq, min_self] at hk; exact hk
      have hk2 : k < lightOwners.length := hlen_eq ▸ hk1
      have hp_pair : p = (lightGoodsInS[k]'hk1, lightOwners[k]'hk2) := by
        rw [← hpk]; simp [pairs]
      have hfst : lightGoodsInS[k]'hk1 = lightGoodsInS[idx]'hidx := by
        rw [hp_pair] at hp_eq; exact hp_eq
      have hki : k = idx :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hlg_nodup)
          (a₁ := ⟨k, hk1⟩) (a₂ := ⟨idx, hidx⟩) hfst)
      subst hki
      rw [hp_pair]
  set res := recombineLightsOnSubset raw assign assignH inS targets
  have hres_len : res.length = m := by
    dsimp only [res, recombineLightsOnSubset]
    rw [List.length_map, List.length_range]
  have hres_get (g : ℕ) (hg : g < m) :
      res.getD g n =
        if raw.isHeavyGoodAt g then assignH.getD g 0
        else if inS.getD (assign.getD g n) false then
          match pairs.find? fun p => p.1 == g with
          | some (_, a) => a
          | none => assign.getD g 0
        else assign.getD g 0 := by
    dsimp only [res, recombineLightsOnSubset]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hg),
      List.getElem_map, List.getElem_range]
  have hassignH_0 (g : ℕ) (hg : g < m) : assignH.getD g 0 = assignH.getD g n := by
    rw [List.getD_eq_getElem _ _ (hvH.1.symm ▸ hg), List.getD_eq_getElem _ _ (hvH.1.symm ▸ hg)]
  have hassign_0 (g : ℕ) (hg : g < m) : assign.getD g 0 = assign.getD g n := by
    rw [List.getD_eq_getElem _ _ (hv.1.symm ▸ hg), List.getD_eq_getElem _ _ (hv.1.symm ▸ hg)]
  have hres_lg (idx : ℕ) (hidx : idx < lightGoodsInS.length) :
      res.getD (lightGoodsInS[idx]'hidx) n = lightOwners[idx]'(hlen_eq ▸ hidx) := by
    have hmem := List.getElem_mem hidx
    simp only [lightGoodsInS, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true'] at hmem
    rw [hres_get _ hmem.1, hpairs_find idx hidx]
    simp only [hmem.2.1, Bool.false_eq_true, ↓reduceIte, hmem.2.2]
  have hvRes : raw.IsValidAssign res := by
    refine ⟨hres_len, fun g hg => ?_, fun g hg hhg => ?_⟩
    · rw [hres_get g hg]
      split_ifs with h1 h2
      · rw [hassignH_0 g hg]; exact hvH.2.1 g hg
      · have hg_mem : g ∈ lightGoodsInS := by
          simp only [lightGoodsInS, List.mem_filter, List.mem_range, Bool.and_eq_true,
            Bool.not_eq_true']
          exact ⟨hg, Bool.eq_false_iff.2 h1, h2⟩
        rcases List.getElem_of_mem hg_mem with ⟨idx, hidx, rfl⟩
        rw [hpairs_find idx hidx]
        exact (hlo_mem _ (List.getElem_mem _)).1
      · rw [hassign_0 g hg]; exact hv.2.1 g hg
    · change raw.isHeavyAt (res.getD g n) g = true
      simp only [hres_get g hg, hhg, ↓reduceIte, hassignH_0 g hg]
      exact hvH.2.2 g hg hhg
  refine ⟨hvRes, fun g hg hhg => ?_, fun g hg hout => ?_, fun g hg hin => ?_, fun a ha haS => ?_⟩
  · simp only [hres_get g hg, hhg, ↓reduceIte, hassignH_0 g hg]
  · rw [hres_get g hg]
    cases h : raw.isHeavyGoodAt g
    · simp only [Bool.false_eq_true, ↓reduceIte, hout, hassign_0 g hg]
    · simp only [↓reduceIte, hassignH_0 g hg]; exact hH_out g hg h hout
  · rw [hres_get g hg]
    cases h : raw.isHeavyGoodAt g
    · simp only [Bool.false_eq_true, ↓reduceIte, hin]
      have hg_mem : g ∈ lightGoodsInS := by
        simp only [lightGoodsInS, List.mem_filter, List.mem_range, Bool.and_eq_true,
          Bool.not_eq_true']
        exact ⟨hg, h, hin⟩
      rcases List.getElem_of_mem hg_mem with ⟨idx, hidx, rfl⟩
      rw [hpairs_find idx hidx]
      exact (hlo_mem _ (List.getElem_mem _)).2
    · simp only [↓reduceIte, hassignH_0 g hg]; rw [← hH_inS g hg h]; exact hin
  · -- Compute `hdegAt res a = hdegAt assignH a` and `ldegAt res a = needRaw a`!
    have hhd_eq : raw.hdegAt res a = raw.hdegAt assignH a := by
      simp only [RawHalfIntInstance.hdegAt_eq_countP]
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      congr 1; refine List.filter_congr fun g hg => ?_
      have hgm : g < m := List.mem_range.1 hg
      cases h : raw.isHeavyGoodAt g
      · simp
      · simp only [Bool.true_and]
        change (res.getD g n == a) = (assignH.getD g n == a)
        simp only [hres_get g hgm, h, ↓reduceIte, hassignH_0 g hgm]
    have hld_eq : raw.ldegAt res a = needRaw a := by
      rw [← hlo_count a ha haS]
      have h1 : raw.ldegAt res a =
          (lightGoodsInS.filter fun g => res.getD g n == a).length := by
        simp only [RawHalfIntInstance.ldegAt_eq_countP]
        rw [List.countP_eq_length_filter]
        have hnd1 : ((List.range m).filter fun g =>
            !raw.isHeavyGoodAt g && (res.getD g n == a)).Nodup := List.nodup_range.filter _
        have hnd2 : (lightGoodsInS.filter fun g => res.getD g n == a).Nodup := hlg_nodup.filter _
        rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
        congr 1; ext g
        simp only [lightGoodsInS, List.mem_toFinset, List.mem_filter, List.mem_range,
          Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
        constructor
        · rintro ⟨hgm, hnh, hga⟩
          refine ⟨⟨hgm, hnh, ?_⟩, hga⟩
          by_contra hnot
          have hout : inS.getD (assign.getD g n) false = false := Bool.eq_false_iff.2 hnot
          rw [hres_get g hgm, hnh, hout, hassign_0 g hgm] at hga
          simp only [Bool.false_eq_true, ↓reduceIte] at hga
          rw [hga, haS] at hout; exact Bool.false_ne_true hout.symm
        · rintro ⟨⟨hgm, hnh, _⟩, hga⟩; exact ⟨hgm, hnh, hga⟩
      rw [h1, List.count_eq_countP, List.countP_eq_length_filter]
      have hmap : lightGoodsInS.map (fun g => res.getD g n) = lightOwners := by
        apply List.ext_getElem (by simp [hlen_eq])
        intro idx hidx _
        simp only [List.length_map] at hidx
        rw [List.getElem_map]; exact hres_lg idx hidx
      rw [← hmap, List.filter_map, List.length_map]; rfl
    simp only [RawHalfIntInstance.doubledValAt_eq_mul_add]
    rw [hhd_eq, hld_eq]
    have ⟨hle, hpar⟩ := ht_feas a ha haS
    dsimp only [needRaw]; omega

/-- Size invariant for `recombineLightsOnSubset`: output has length `raw.heavyTable.length` and
all entries are bounded by `B` whenever `raw.numAgents ≤ B` and `assign`/`assignH` entries are
`≤ B`. -/
theorem recombineLightsOnSubset_entries_le (raw : RawHalfIntInstance)
    (assign assignH : List ℕ) (inS : List Bool) (targets : List ℕ) (B : ℕ)
    (hnB : raw.numAgents ≤ B) (hA : ∀ x ∈ assign, x ≤ B) (hH : ∀ x ∈ assignH, x ≤ B) :
    (recombineLightsOnSubset raw assign assignH inS targets).length = raw.heavyTable.length ∧
    ∀ x ∈ recombineLightsOnSubset raw assign assignH inS targets, x ≤ B := by
  dsimp only [recombineLightsOnSubset]
  refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_map.1 hx with ⟨g, _, rfl⟩
  have hgetD (l : List ℕ) (hl : ∀ y ∈ l, y ≤ B) : l.getD g 0 ≤ B := by
    by_cases hlt : g < l.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hl _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
  split_ifs
  · exact hgetD assignH hH
  · cases hf : List.find? _ _ with
    | none => exact hgetD assign hA
    | some pr =>
      have hp := List.mem_of_find?_eq_some hf
      have hpr2 := List.of_mem_zip hp |>.2
      rcases List.mem_flatMap.1 hpr2 with ⟨a, ha_r, ha_m⟩
      split_ifs at ha_m
      · have h1 := (List.mem_replicate.1 ha_m).2; subst h1
        have := List.mem_range.1 ha_r; dsimp only; omega
      · simp at ha_m
  · exact hgetD assign hA

/-- **Native multitape Turing machine polytime certificate** for `recombineLightsOnSubset`. -/
theorem computableInPolyTime_recombineLightsOnSubset :
    ComputableInPolyTime
      (fun p : (((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ =>
        recombineLightsOnSubset p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encRawHalfIntInstance (encList encUnary))
        (encList encUnary)) (encList encBool)) (encList encNat))
      (encList encUnary) := by
  unfold recombineLightsOnSubset
  let encA := encPair encRawHalfIntInstance (encList encUnary)
  let encB := encPair encA (encList encUnary)
  let encC := encPair encB (encList encBool)
  let encP := encPair encC (encList encNat)
  have hC := ComputableInPolyTime.fst encC (encList encNat)
  have htarg := ComputableInPolyTime.snd encC (encList encNat)
  have hB := (ComputableInPolyTime.fst encB (encList encBool)).comp hC
  have hinS := (ComputableInPolyTime.snd encB (encList encBool)).comp hC
  have hA := (ComputableInPolyTime.fst encA (encList encUnary)).comp hB
  have hassH := (ComputableInPolyTime.snd encA (encList encUnary)).comp hB
  have hraw := (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp hA
  have hass := (ComputableInPolyTime.snd encRawHalfIntInstance (encList encUnary)).comp hA
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hm := computableInPolyTime_rawNumGoods.comp hraw
  have hlo : ComputableInPolyTime
      (fun p : (((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ =>
        (List.range p.1.1.1.1.numAgents).flatMap fun a =>
          if p.1.2.getD a false then
            List.replicate
              (needLightRaw p.1.1.1.1.heavyTable.length
                (p.2.getD a 0 - p.1.1.1.1.heavyDoubled * p.1.1.1.1.hdegAt p.1.1.2 a)) a
          else [])
      encP (encList encUnary) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
    have hp := ComputableInPolyTime.fst encP encUnary
    have ha := ComputableInPolyTime.snd encP encUnary
    have hcond := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hinS.comp hp).prod ha)
    have hta := (ComputableInPolyTime.listGetD (encA := encNat) 0).comp ((htarg.comp hp).prod ha)
    have hhd := computableInPolyTime_rawHeavyDoubled.comp (hraw.comp hp)
    have hhdeg := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_rawHdegAt.comp (((hraw.comp hp).prod (hassH.comp hp)).prod ha))
    have hsub := ComputableInPolyTime.binary_sub' hta (ComputableInPolyTime.binary_mul' hhd hhdeg)
    have hneed := computableInPolyTime_needLightRaw.comp ((hm.comp hp).prod hsub)
    exact hcond.ite (ComputableInPolyTime.replicate hneed ha) (ComputableInPolyTime.const [])
  have hlg : ComputableInPolyTime
      (fun p : (((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ =>
        (List.range p.1.1.1.1.heavyTable.length).filter fun g =>
          !p.1.1.1.1.isHeavyGoodAt g && p.1.2.getD (p.1.1.1.2.getD g p.1.1.1.1.numAgents) false)
      encP (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hm)
    let encQ := encPair encP encUnary
    have hp : ComputableInPolyTime
        (fun q : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ => q.1)
        encQ encP := ComputableInPolyTime.fst _ _
    have hg : ComputableInPolyTime
        (fun q : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ => q.2)
        encQ encUnary := ComputableInPolyTime.snd _ _
    have hnh := ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_rawIsHeavyGoodAt.comp ((hraw.comp hp).prod hg))
    have hass' := hass.comp hp
    have hgetN : ComputableInPolyTime
        (fun q : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ =>
          q.1.1.1.1.2.getD q.2 q.1.1.1.1.1.numAgents) encQ encUnary := by
      have hlt := ComputableInPolyTime.unary_lt' hg
        ((ComputableInPolyTime.length encUnary).comp hass')
      have hget0 := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hass'.prod hg)
      have hite := hlt.ite hget0 (hn.comp hp)
      convert hite using 1
      funext q
      dsimp only [Function.comp_def]
      by_cases h : q.2 < q.1.1.1.1.2.length
      · simp only [decide_eq_true h, ↓reduceIte, List.getD_eq_getElem _ _ h]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    have hin := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hinS.comp hp).prod hgetN)
    exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      fun b : Bool × Bool => b.1 && b.2).comp (hnh.prod hin)
  have hpairs := (ComputableInPolyTime.zip encUnary encUnary).comp (hlg.prod hlo)
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm)
  let encQ := encPair encP encUnary
  have hp : ComputableInPolyTime
      (fun q : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ => q.1)
      encQ encP := ComputableInPolyTime.fst _ _
  have hg : ComputableInPolyTime
      (fun q : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ => q.2)
      encQ encUnary := ComputableInPolyTime.snd _ _
  have hhg := computableInPolyTime_rawIsHeavyGoodAt.comp ((hraw.comp hp).prod hg)
  have hHget := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp ((hassH.comp hp).prod hg)
  have hAget := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp ((hass.comp hp).prod hg)
  have hass' := hass.comp hp
  have hgetN : ComputableInPolyTime
      (fun q : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ =>
        q.1.1.1.1.2.getD q.2 q.1.1.1.1.1.numAgents) encQ encUnary := by
    have hlt := ComputableInPolyTime.unary_lt' hg
      ((ComputableInPolyTime.length encUnary).comp hass')
    have hite := hlt.ite hAget (hn.comp hp)
    convert hite using 1
    funext q
    dsimp only [Function.comp_def]
    by_cases h : q.2 < q.1.1.1.1.2.length
    · simp only [decide_eq_true h, ↓reduceIte, List.getD_eq_getElem _ _ h]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
  have hin := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
    ((hinS.comp hp).prod hgetN)
  have hfind : ComputableInPolyTime
      (fun q : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ =>
        (((List.range q.1.1.1.1.1.heavyTable.length).filter fun g =>
          !q.1.1.1.1.1.isHeavyGoodAt g &&
            q.1.1.2.getD (q.1.1.1.1.2.getD g q.1.1.1.1.1.numAgents) false).zip
          ((List.range q.1.1.1.1.1.numAgents).flatMap fun a =>
            if q.1.1.2.getD a false then
              List.replicate
                (needLightRaw q.1.1.1.1.1.heavyTable.length
                  (q.1.2.getD a 0 -
                    q.1.1.1.1.1.heavyDoubled * q.1.1.1.1.1.hdegAt q.1.1.1.2 a)) a
            else [])).find? fun pr => pr.1 == q.2)
      encQ (encOption (encPair encUnary encUnary)) := by
    apply ComputableInPolyTime.findWithInput (hpairs.comp hp)
    let encR := encPair encQ (encPair encUnary encUnary)
    have h1 : ComputableInPolyTime
        (fun r : (((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ) ×
          (ℕ × ℕ) => r.2.1) encR encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
    have h2 : ComputableInPolyTime
        (fun r : (((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ) ×
          (ℕ × ℕ) => r.1.2) encR encUnary :=
      hg.comp (ComputableInPolyTime.fst _ _)
    exact h1.beq h2
  have hmatch : ComputableInPolyTime
      (fun q : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ =>
        match (((List.range q.1.1.1.1.1.heavyTable.length).filter fun g =>
          !q.1.1.1.1.1.isHeavyGoodAt g &&
            q.1.1.2.getD (q.1.1.1.1.2.getD g q.1.1.1.1.1.numAgents) false).zip
          ((List.range q.1.1.1.1.1.numAgents).flatMap fun a =>
            if q.1.1.2.getD a false then
              List.replicate
                (needLightRaw q.1.1.1.1.1.heavyTable.length
                  (q.1.2.getD a 0 -
                    q.1.1.1.1.1.heavyDoubled * q.1.1.1.1.1.hdegAt q.1.1.1.2 a)) a
            else [])).find? fun pr => pr.1 == q.2 with
        | some (_, a) => a
        | none => q.1.1.1.1.2.getD q.2 0)
      encQ encUnary := by
    have hbody : ComputableInPolyTime
        (fun r : (((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ) ×
          (ℕ × ℕ) => r.2.2)
        (encPair encQ (encPair encUnary encUnary)) encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.snd _ _)
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : ((((RawHalfIntInstance × List ℕ) × List ℕ) × List Bool) × List ℕ) × ℕ)
        (pr : ℕ × ℕ) => pr.2)
      hfind hAget hbody
    convert helim using 1
    funext q; cases List.find? _ _ <;> rfl
  exact hhg.ite hHget (hin.ite hmatch hAget)

end

end Papers.arxiv_2411_06924
