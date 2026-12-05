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

public import Papers.arxiv_2411_06924.Phase2bLight
public import Papers.arxiv_2411_06924.ParityReduction
public import Papers.arxiv_2411_06924.ParityMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Count

/-!
# Executable Phase 2b Fixed-`k` Parity-Matching Step

This module implements and certifies the fixed-`k` parity-matching search and recombination step
of Phase 2b (`main.tex:1004–1009`) of Kurt Mehlhorn, *"Maximizing Nash Social Welfare in 2-Value
Instances: A Simpler Proof for the Half-Integer Case"* (`arXiv:2411.06924`).

## Main definitions

* `Papers.arxiv_2411_06924.parityTarget`, `parityMatchingInst`, `applyParityMatching`, and
  `phase2bParityStep`.

## Main results

* `Papers.arxiv_2411_06924.phase2bParityStep_spec`, `phase2bParityStep_entries_le`, and
  `computableInPolyTime_phase2bParityStep`.
-/

namespace Papers.arxiv_2411_06924

public section

open Turing.MultiTapeTM Cslib.GameTheory.FairDivision.Indivisible

/-! ### 3. Phase 2b fixed-`k` parity-matching step (`phase2bParityStep`) -/

/-- Target doubled value for agent `v` in the fixed-`(k0, k1)` parity matching subproblem for
pair `(i, j)`. -/
def parityTarget (raw : RawHalfIntInstance) (assign : List ℕ) (twoX k0 k1 i j v : ℕ) : ℕ :=
  let dvi := raw.doubledValAt assign i
  let dvj := raw.doubledValAt assign j
  if v == i || v == j then twoX + 1
  else if dvi == dvj && v == (if dvi == twoX then k1 else k0) then
    if dvi == twoX then twoX else twoX + 2
  else raw.doubledValAt assign v

/-- Build the `ParityMatchingInstance` for pair `(i, j)` on the heavy goods currently owned inside
`smallMask`. -/
def parityMatchingInst (raw : RawHalfIntInstance) (assign : List ℕ) (smallMask : List Bool)
    (twoX k0 k1 i j : ℕ) : ParityMatchingInstance :=
  let n := raw.numAgents
  let m := raw.heavyTable.length
  let smallHeavyGoods := (List.range m).filter fun g =>
    raw.isHeavyGoodAt g && smallMask.getD (assign.getD g n) false
  let bounds := (List.range n).map fun v =>
    if smallMask.getD v false then
      maxHeavyRaw raw (parityTarget raw assign twoX k0 k1 i j v)
    else 0
  let adj := smallHeavyGoods.map fun g =>
    (List.range n).map fun v => smallMask.getD v false && raw.isHeavyAt v g
  ⟨bounds, adj⟩

/-- Apply a parity matching assignment `pm` (for `smallHeavyGoods`) to obtain a complete heavy
assignment `assignH` agreeing with `assign` outside `smallMask` and on all light goods. -/
def applyParityMatching (raw : RawHalfIntInstance) (assign : List ℕ) (smallMask : List Bool)
    (pm : List ℕ) : List ℕ :=
  let n := raw.numAgents
  let m := raw.heavyTable.length
  let smallHeavyGoods := (List.range m).filter fun g =>
    raw.isHeavyGoodAt g && smallMask.getD (assign.getD g n) false
  let pmPairs := smallHeavyGoods.zip (pm.map fun a => min n a)
  (List.range m).map fun g =>
    if raw.isHeavyGoodAt g && smallMask.getD (assign.getD g n) false then
      match pmPairs.find? fun pr => pr.1 == g with
      | some (_, a) => a
      | none => assign.getD g 0
    else assign.getD g 0

/-- Executable Phase 2b parity-matching step (`main.tex:1004–1009`): given `k0 ∈ A_0` and
light-containing `k1 ∈ A_1`, searches all `i < j` in `(A_0 ∪ A_1) ∩ N_s` for a solvable
`ParityMatchingInstance`, applies it, and recombines light goods on `smallMask`. -/
def phase2bParityStep (raw : RawHalfIntInstance) (assign : List ℕ) (smallMask : List Bool)
    (twoX k0 k1 : ℕ) : List ℕ :=
  if !isAchievableRaw raw (twoX + 1) then assign
  else
    let n := raw.numAgents
    let candPairs := (List.range n).flatMap fun i =>
      (List.range n).flatMap fun j =>
        if decide (i < j) && smallMask.getD i false && smallMask.getD j false &&
            !(raw.doubledValAt assign i == twoX + 1) &&
            !(raw.doubledValAt assign j == twoX + 1) then
          [(i, j)]
        else []
    match candPairs.find? fun ij =>
        (solveParityMatching (parityMatchingInst raw assign smallMask twoX k0 k1 ij.1 ij.2)).isSome
    with
    | none => assign
    | some (i, j) =>
      match solveParityMatching (parityMatchingInst raw assign smallMask twoX k0 k1 i j) with
      | none => assign
      | some pm =>
        let assignH := applyParityMatching raw assign smallMask pm
        let targets := (List.range n).map (parityTarget raw assign twoX k0 k1 i j)
        recombineLightsOnSubset raw assign assignH smallMask targets

/-- Size invariant for `applyParityMatching`. -/
private theorem applyParityMatching_entries_le (raw : RawHalfIntInstance) (assign : List ℕ)
    (smallMask : List Bool) (pm : List ℕ) (B : ℕ)
    (hnB : raw.numAgents ≤ B) (hmem : ∀ x ∈ assign, x ≤ B) :
    (applyParityMatching raw assign smallMask pm).length = raw.heavyTable.length ∧
    ∀ x ∈ applyParityMatching raw assign smallMask pm, x ≤ B := by
  dsimp only [applyParityMatching]
  refine ⟨by simp, fun x hx => ?_⟩
  rcases List.mem_map.1 hx with ⟨g, _, rfl⟩
  have hgetD : assign.getD g 0 ≤ B := by
    by_cases hlt : g < assign.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hmem _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
  split_ifs
  · cases hf : List.find? _ _ with
    | none => exact hgetD
    | some pr =>
      rcases pr with ⟨_, snd⟩
      have hp := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2
      rcases List.mem_map.1 hp with ⟨a, _, ha⟩
      dsimp only at ha ⊢
      omega
  · exact hgetD

/-- Size invariant for `phase2bParityStep`. -/
theorem phase2bParityStep_entries_le (raw : RawHalfIntInstance) (assign : List ℕ)
    (smallMask : List Bool) (twoX k0 k1 B : ℕ)
    (hnB : raw.numAgents ≤ B) (hlen : assign.length = raw.heavyTable.length)
    (hmem : ∀ x ∈ assign, x ≤ B) :
    (phase2bParityStep raw assign smallMask twoX k0 k1).length = raw.heavyTable.length ∧
    ∀ x ∈ phase2bParityStep raw assign smallMask twoX k0 k1, x ≤ B := by
  dsimp only [phase2bParityStep]
  split_ifs
  · exact ⟨hlen, hmem⟩
  · cases List.find? _ _ with
    | none => exact ⟨hlen, hmem⟩
    | some ij =>
      rcases ij with ⟨i, j⟩
      dsimp only
      cases solveParityMatching _ with
      | none => exact ⟨hlen, hmem⟩
      | some pm =>
        have hH := applyParityMatching_entries_le raw assign smallMask pm B hnB hmem
        exact recombineLightsOnSubset_entries_le raw assign _ smallMask _ B hnB hmem hH.2

/-- **Correctness of `phase2bParityStep`**: given a small-bundle candidate `A` with `0 < twoX`,
`k0 ∈ A_0 ∩ N_s`, and light-containing `k1 ∈ A_1 ∩ N_s`, `phase2bParityStep` produces a valid
assignment `assign'` encoding a small-bundle candidate `A'` such that either `I.IsNSWOptimal A`
(with `assign' = assign`) or `I.halfCount B hn A' = I.halfCount B hn A + 2`. -/
theorem phase2bParityStep_spec {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) (hn : 0 < raw.numAgents)
    {H : HeavyAlloc (raw.toHalfIntInstance hq)}
    {B : BundleAllocation raw.numAgents raw.heavyTable.length}
    (hH : H.IsLexMin) (hB : (raw.toHalfIntInstance hq).IsGreedyLightExt H B hn)
    {assign : List ℕ} (hv : raw.IsValidAssign assign)
    (hA : (raw.toHalfIntInstance hq).IsSmallBundleCandidate B hn (raw.toBundleAllocation hn assign))
    (htwoX : 0 < (raw.toHalfIntInstance hq).minDoubledVal B hn)
    {smallMask : List Bool}
    (hmask : ∀ v : Fin raw.numAgents,
      v ∈ (raw.toHalfIntInstance hq).smallAgents B hn ↔ smallMask.getD v.1 false = true)
    {k0 k1 : ℕ} (hk0_lt : k0 < raw.numAgents) (hk1_lt : k1 < raw.numAgents)
    (hk0_mask : smallMask.getD k0 false = true) (hk1_mask : smallMask.getD k1 false = true)
    (hk0_dv : raw.doubledValAt assign k0 = (raw.toHalfIntInstance hq).minDoubledVal B hn)
    (hk1_dv : raw.doubledValAt assign k1 = (raw.toHalfIntInstance hq).minDoubledVal B hn + 2)
    (hk1_ld : 0 < raw.ldegAt assign k1) :
    let I := raw.toHalfIntInstance hq
    let A := raw.toBundleAllocation hn assign
    let twoX := I.minDoubledVal B hn
    let assign' := phase2bParityStep raw assign smallMask twoX k0 k1
    let A' := raw.toBundleAllocation hn assign'
    raw.IsValidAssign assign' ∧
    I.IsSmallBundleCandidate B hn A' ∧
    ((I.IsNSWOptimal A ∧ assign' = assign) ∨
      I.halfCount B hn A' = I.halfCount B hn A + 2) := by
  let I := raw.toHalfIntInstance hq
  let A := raw.toBundleAllocation hn assign
  let twoX := I.minDoubledVal B hn
  let S := I.smallAgents B hn
  let n := raw.numAgents
  let m := raw.heavyTable.length
  have hdv_eq (v : Fin n) : I.doubledVal A v = raw.doubledValAt assign v.1 :=
    raw.toBundleAllocation_doubledVal hq (hn := hn) hv v
  have hld_eq (v : Fin n) : I.ldeg A v = raw.ldegAt assign v.1 :=
    raw.toBundleAllocation_ldeg hq (hn := hn) hv v
  have hhd_eq (v : Fin n) : I.hdeg A v = raw.hdegAt assign v.1 :=
    raw.toBundleAllocation_hdeg hq (hn := hn) hv v
  have hhd_val : I.heavyDoubled = raw.heavyDoubled := raw.toHalfIntInstance_heavyDoubled hq
  set k0f : Fin n := ⟨k0, hk0_lt⟩
  set k1f : Fin n := ⟨k1, hk1_lt⟩
  have hk0S : k0f ∈ S := (hmask k0f).2 hk0_mask
  have hk1S : k1f ∈ S := (hmask k1f).2 hk1_mask
  have hk0_dv' : I.doubledVal A k0f = twoX := (hdv_eq k0f).trans hk0_dv
  have hk1_dv' : I.doubledVal A k1f = twoX + 2 := (hdv_eq k1f).trans hk1_dv
  have hk0_dv2 : raw.doubledValAt assign k0 = twoX := hk0_dv
  have hk1_dv2 : raw.doubledValAt assign k1 = twoX + 2 := hk1_dv
  have hk1_ld' : 0 < I.ldeg A k1f := (hld_eq k1f).symm ▸ hk1_ld
  have hach_twoX : I.IsAchievableDoubled twoX :=
    hk0_dv' ▸ I.isAchievableDoubled_of_doubledVal A k0f
  have hach_twoX2 : I.IsAchievableDoubled (twoX + 2) :=
    hk1_dv' ▸ I.isAchievableDoubled_of_doubledVal A k1f
  dsimp only [phase2bParityStep]
  by_cases hach1 : isAchievableRaw raw (twoX + 1) = true
  · have hach1' : isAchievableRaw raw ((raw.toHalfIntInstance hq).minDoubledVal B hn + 1) = true :=
      hach1
    simp only [hach1', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hach_twoX1 : I.IsAchievableDoubled (twoX + 1) :=
      (isAchievableRaw_iff hq (twoX + 1)).1 hach1
    set candPairs := (List.range n).flatMap fun i =>
      (List.range n).flatMap fun j =>
        if decide (i < j) && smallMask.getD i false && smallMask.getD j false &&
            !(raw.doubledValAt assign i == twoX + 1) &&
            !(raw.doubledValAt assign j == twoX + 1) then
          [(i, j)]
        else []
    set smallHeavyGoods := (List.range m).filter fun g =>
      raw.isHeavyGoodAt g && smallMask.getD (assign.getD g n) false
    have hshg_nodup : smallHeavyGoods.Nodup := List.nodup_range.filter _
    cases hfind : candPairs.find? fun ij =>
        (solveParityMatching (parityMatchingInst raw assign smallMask twoX k0 k1 ij.1 ij.2)).isSome
    with
    | none =>
      refine ⟨hv, hA, Or.inl ⟨?_, rfl⟩⟩
      by_contra hsub
      obtain ⟨C, i0, j0, hij0, hi0S, hj0S, hi0_nh, hj0_nh, hC_out, hC_half, hCk1, hCk0, hCoth⟩ :=
        (lemma_parity_matching_fixed_k hH hB hA htwoX hk0S hk1S hk0_dv' hk1_dv' hk1_ld').1 hsub
      -- Order `(i, j)` with `i.1 < j.1`.
      have hord : ∃ (i j : Fin n), i.1 < j.1 ∧ i ∈ S ∧ j ∈ S ∧
          I.doubledVal A i ≠ twoX + 1 ∧ I.doubledVal A j ≠ twoX + 1 ∧
          (∀ v ∈ S, (I.doubledVal A v = twoX + 1 ∨ v = i ∨ v = j) →
            I.PermissibleHeavy (twoX + 1) (C.hdeg v)) ∧
          ((I.doubledVal A i = twoX ∧ I.doubledVal A j = twoX) →
            I.PermissibleHeavy twoX (C.hdeg k1f)) ∧
          ((I.doubledVal A i = twoX + 2 ∧ I.doubledVal A j = twoX + 2) →
            I.PermissibleHeavy twoX (C.hdeg k0f)) ∧
          (∀ v ∈ S, v ≠ i → v ≠ j → I.doubledVal A v ≠ twoX + 1 →
            I.PermissibleHeavy (I.doubledVal A v) (C.hdeg v)) := by
        by_cases hlt : i0.1 < j0.1
        · exact ⟨i0, j0, hlt, hi0S, hj0S, hi0_nh, hj0_nh, hC_half, hCk1, hCk0, hCoth⟩
        · have hgt : j0.1 < i0.1 := lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun h => hij0 (Fin.ext h.symm))
          refine ⟨j0, i0, hgt, hj0S, hi0S, hj0_nh, hi0_nh, fun v hv h => hC_half v hv ?_,
            fun ⟨h1, h2⟩ => hCk1 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => hCk0 ⟨h2, h1⟩,
            fun v hv h1 h2 h3 => hCoth v hv h2 h1 h3⟩
          rcases h with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
      obtain ⟨i, j, hij_lt, hiS, hjS, hi_nh, hj_nh, hCh, hCk1', hCk0', hCo⟩ := hord
      have hij_mem : (i.1, j.1) ∈ candPairs := by
        dsimp only [candPairs]
        rw [List.mem_flatMap]
        refine ⟨i.1, List.mem_range.2 i.2, List.mem_flatMap.2 ⟨j.1, List.mem_range.2 j.2, ?_⟩⟩
        have hcond : (decide (i.1 < j.1) && smallMask.getD i.1 false && smallMask.getD j.1 false &&
            !(raw.doubledValAt assign i.1 == twoX + 1) &&
            !(raw.doubledValAt assign j.1 == twoX + 1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
          exact ⟨⟨⟨⟨hij_lt, (hmask i).1 hiS⟩, (hmask j).1 hjS⟩,
            fun h => hi_nh ((hdv_eq i).trans h)⟩, fun h => hj_nh ((hdv_eq j).trans h)⟩
        simp only [hcond, ↓reduceIte, List.mem_singleton]
      have hnone : solveParityMatching
          (parityMatchingInst raw assign smallMask twoX k0 k1 i.1 j.1) = none := by
        have h1 := List.find?_eq_none.1 hfind (i.1, j.1) hij_mem
        cases hs : solveParityMatching
            (parityMatchingInst raw assign smallMask twoX k0 k1 i.1 j.1) with
        | none => rfl
        | some pm => rw [hs] at h1; simp at h1
      -- Construct a valid parity matching witness `pm` from `C`, contradicting `hnone`!
      set inst := parityMatchingInst raw assign smallMask twoX k0 k1 i.1 j.1
      let pm : List ℕ := smallHeavyGoods.map fun g =>
        if hg : g < m then
          if hhg : I.IsHeavyGood ⟨g, hg⟩ then (C.owner ⟨⟨g, hg⟩, hhg⟩).1 else 0
        else 0
      have hpm_valid : inst.IsValidAssignment pm := by
        have hHA_own (g : { g : Fin m // I.IsHeavyGood g }) :
            ((HeavyAlloc.ofBundle A hA.1).owner g).1 = assign.getD g.1.1 n := by
          have h1 := raw.toHeavyAlloc_eq_ofBundle hq (hn := hn) hv
          exact congrArg (fun K : HeavyAlloc I => (K.owner g).1) h1.symm
        refine ⟨by dsimp only [pm, inst, parityMatchingInst, smallHeavyGoods, m, n]; simp,
          fun idx hidx => ?_, fun v hv_lt => ?_⟩
        · have hidx' : idx < smallHeavyGoods.length := by
            simpa [inst, parityMatchingInst, smallHeavyGoods] using hidx
          set g := smallHeavyGoods[idx]'hidx'
          have hg_mem := List.getElem_mem hidx'
          simp only [smallHeavyGoods, List.mem_filter, List.mem_range, Bool.and_eq_true] at hg_mem
          have hgm : g < m := hg_mem.1
          have hhg : I.IsHeavyGood ⟨g, hgm⟩ :=
            (raw.toHalfIntInstance_isHeavyGood_iff hq ⟨g, hgm⟩).2 hg_mem.2.1
          have hpm_get : pm.getD idx 0 = (C.owner ⟨⟨g, hgm⟩, hhg⟩).1 := by
            rw [List.getD_eq_getElem _ _ (by simp [pm, hidx'])]
            dsimp only [pm]
            rw [List.getElem_map]
            change (if hg : g < m then
              if hhg : I.IsHeavyGood ⟨g, hg⟩ then (C.owner ⟨⟨g, hg⟩, hhg⟩).1 else 0 else 0) = _
            simp only [hgm, hhg, ↓reduceDIte]
          have hownA_inS : (HeavyAlloc.ofBundle A hA.1).owner ⟨⟨g, hgm⟩, hhg⟩ ∈ S := by
            rw [hmask, hHA_own]; exact hg_mem.2.2
          have hownC_inS : C.owner ⟨⟨g, hgm⟩, hhg⟩ ∈ S := (hC_out ⟨⟨g, hgm⟩, hhg⟩).1.1 hownA_inS
          have hownC_lt : (C.owner ⟨⟨g, hgm⟩, hhg⟩).1 < n := (C.owner ⟨⟨g, hgm⟩, hhg⟩).2
          have hblen : inst.bounds.length = n := by
            dsimp only [inst, parityMatchingInst, n]; simp
          rw [hpm_get, hblen]
          refine ⟨hownC_lt, ?_⟩
          dsimp only [inst, parityMatchingInst]
          rw [List.getD_eq_getElem _ ([] : List Bool) (by rw [List.length_map]; exact hidx'),
            List.getElem_map,
            List.getD_eq_getElem _ false
              (by rw [List.length_map, List.length_range]; exact hownC_lt),
            List.getElem_map, List.getElem_range]
          simp only [Bool.and_eq_true]
          exact ⟨(hmask _).1 hownC_inS, C.heavy_mem ⟨⟨g, hgm⟩, hhg⟩⟩
        · have hv_lt' : v < n := by simpa [inst, parityMatchingInst] using hv_lt
          set vf : Fin n := ⟨v, hv_lt'⟩
          have hbd_get : inst.bounds.getD v 0 =
              if smallMask.getD v false then
                maxHeavyRaw raw (parityTarget raw assign twoX k0 k1 i.1 j.1 v)
              else 0 := by
            dsimp only [inst, parityMatchingInst]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hv_lt'),
              List.getElem_map, List.getElem_range]
          rw [hbd_get]
          by_cases hvS : smallMask.getD v false = true
          · simp only [hvS, ↓reduceIte]
            have hvfS : vf ∈ S := (hmask vf).2 hvS
            -- Show `pm.count v = C.hdeg vf`!
            have hcnt : pm.count v = C.hdeg vf := by
              rw [List.count_eq_countP, List.countP_eq_length_filter]
              dsimp only [pm]
              rw [List.filter_map, List.length_map,
                ← List.toFinset_card_of_nodup (hshg_nodup.filter _)]
              simp only [HeavyAlloc.hdeg_eq_card]
              refine Finset.card_bij (fun g _ => ⟨⟨g, by
                  have h1 := (List.mem_filter.1 (List.mem_toFinset.1 ‹_›)).1
                  exact (List.mem_range.1 (List.mem_filter.1 h1).1)⟩, by
                  have h1 := (List.mem_filter.1 (List.mem_toFinset.1 ‹_›)).1
                  exact (raw.toHalfIntInstance_isHeavyGood_iff hq _).2
                    (Bool.and_eq_true_iff.1 (List.mem_filter.1 h1).2).1⟩) ?_ ?_ ?_
              · intro g hg
                simp only [List.mem_toFinset, List.mem_filter, smallHeavyGoods, List.mem_range,
                  Bool.and_eq_true, Function.comp_def, beq_iff_eq] at hg
                obtain ⟨⟨hgm, hhg, _⟩, heq⟩ := hg
                have hhg' : I.IsHeavyGood ⟨g, hgm⟩ :=
                  (raw.toHalfIntInstance_isHeavyGood_iff hq ⟨g, hgm⟩).2 hhg
                simp only [hgm, hhg', ↓reduceDIte] at heq
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext heq⟩
              · intro g₁ _ g₂ _ heq
                exact congrArg (fun x : { g : Fin m // I.IsHeavyGood g } => x.1.1) heq
              · intro g hg
                have hCg : C.owner g = vf := (Finset.mem_filter.1 hg).2
                have hAgS : (HeavyAlloc.ofBundle A hA.1).owner g ∈ S :=
                  (hC_out g).1.2 (hCg.symm ▸ hvfS)
                refine ⟨g.1.1, ?_, by ext; rfl⟩
                simp only [List.mem_toFinset, List.mem_filter, smallHeavyGoods, List.mem_range,
                  Bool.and_eq_true, Function.comp_def, beq_iff_eq]
                refine ⟨⟨g.1.2, (raw.toHalfIntInstance_isHeavyGood_iff hq g.1).1 g.2, ?_⟩, ?_⟩
                · rw [← hHA_own g]; exact (hmask _).1 hAgS
                · have hg1 : g.1.1 < m := g.1.2
                  have hg2 : I.IsHeavyGood ⟨g.1.1, hg1⟩ := g.2
                  change (if hg : g.1.1 < m then
                    if hhg : I.IsHeavyGood ⟨g.1.1, hg⟩ then (C.owner ⟨⟨g.1.1, hg⟩, hhg⟩).1
                    else 0 else 0) = v
                  simp only [hg1, hg2, ↓reduceDIte]
                  exact congrArg Fin.val hCg
            -- Show `C.hdeg vf` is permissible for `parityTarget ... v` and target is achievable.
            have hperm_targ :
                I.IsAchievableDoubled (parityTarget raw assign twoX k0 k1 i.1 j.1 v) ∧
                I.PermissibleHeavy (parityTarget raw assign twoX k0 k1 i.1 j.1 v) (C.hdeg vf) := by
              dsimp only [parityTarget]
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
              by_cases hvij : v = i.1 ∨ v = j.1
              · simp only [hvij, ↓reduceIte]
                refine ⟨hach_twoX1, hCh vf hvfS (Or.inr ?_)⟩
                rcases hvij with h1 | h2
                · exact Or.inl (Fin.ext h1)
                · exact Or.inr (Fin.ext h2)
              · simp only [hvij, ↓reduceIte]
                push Not at hvij
                have hvi : vf ≠ i := fun h => hvij.1 (congrArg Fin.val h)
                have hvj : vf ≠ j := fun h => hvij.2 (congrArg Fin.val h)
                have hoth_goal :
                    I.IsAchievableDoubled (raw.doubledValAt assign v) ∧
                    I.PermissibleHeavy (raw.doubledValAt assign v) (C.hdeg vf) := by
                  rw [← hdv_eq vf]
                  by_cases hvh : I.doubledVal A vf = twoX + 1
                  · rw [hvh]; exact ⟨hach_twoX1, hCh vf hvfS (Or.inl hvh)⟩
                  · exact ⟨I.isAchievableDoubled_of_doubledVal A vf, hCo vf hvfS hvi hvj hvh⟩
                by_cases hsame : raw.doubledValAt assign i.1 = raw.doubledValAt assign j.1
                · have hsame' : I.doubledVal A i = I.doubledVal A j := by
                    rw [hdv_eq i, hdv_eq j, hsame]
                  by_cases hi0 : raw.doubledValAt assign i.1 = twoX
                  · have hi0' : I.doubledVal A i = twoX := (hdv_eq i).trans hi0
                    have hj0' : I.doubledVal A j = twoX := hsame'.symm.trans hi0'
                    by_cases hvk : v = k1
                    · have hvkf : vf = k1f := Fin.ext hvk
                      simp only [hi0, ↓reduceIte, hvk, and_true]
                      have hj0 : raw.doubledValAt assign j.1 = twoX := hsame.symm.trans hi0
                      simp only [hj0, ↓reduceIte]
                      exact ⟨hach_twoX, hvkf ▸ hCk1' ⟨hi0', hj0'⟩⟩
                    · simp only [hi0, ↓reduceIte, hvk, and_false]
                      exact hoth_goal
                  · have hiR : twoX ≤ I.doubledVal A i ∧ I.doubledVal A i ≤ twoX + 2 :=
                      hA.2.2 i hiS
                    have hi2' : I.doubledVal A i = twoX + 2 := by
                      have := hdv_eq i; omega
                    have hj2' : I.doubledVal A j = twoX + 2 := hsame'.symm.trans hi2'
                    by_cases hvk : v = k0
                    · have hvkf : vf = k0f := Fin.ext hvk
                      simp only [hi0, ↓reduceIte, hvk, and_true]
                      have hsame2 : raw.doubledValAt assign i.1 = raw.doubledValAt assign j.1 :=
                        hsame
                      simp only [hsame2, ↓reduceIte]
                      exact ⟨hach_twoX2,
                        I.permissibleHeavy_mono_two (hvkf ▸ hCk0' ⟨hi2', hj2'⟩)⟩
                    · simp only [hi0, ↓reduceIte, hvk, and_false]
                      exact hoth_goal
                · simp only [hsame, false_and, ↓reduceIte]
                  exact hoth_goal
            rw [hcnt, maxHeavyRaw_eq hq hperm_targ.1]
            exact (I.permissibleHeavy_iff_maxHeavy hperm_targ.1).1 hperm_targ.2
          · have hv_out : smallMask.getD v false = false := Bool.eq_false_iff.2 hvS
            simp only [hv_out, Bool.false_eq_true, ↓reduceIte]
            have hcnt0 : pm.count v = 0 := by
              rw [List.count_eq_zero]
              intro hv_in
              rcases List.mem_map.1 hv_in with ⟨g, hg_in, hgv⟩
              simp only [smallHeavyGoods, List.mem_filter, List.mem_range,
                Bool.and_eq_true] at hg_in
              have hhg : I.IsHeavyGood ⟨g, hg_in.1⟩ :=
                (raw.toHalfIntInstance_isHeavyGood_iff hq ⟨g, hg_in.1⟩).2 hg_in.2.1
              simp only [hg_in.1, hhg, ↓reduceDIte] at hgv
              have hownA : (HeavyAlloc.ofBundle A hA.1).owner ⟨⟨g, hg_in.1⟩, hhg⟩ ∈ S := by
                rw [hmask, hHA_own]; exact hg_in.2.2
              have hownC := (hC_out ⟨⟨g, hg_in.1⟩, hhg⟩).1.1 hownA
              have hvm := (hmask _).1 hownC
              rw [hgv, hv_out] at hvm; exact Bool.false_ne_true hvm
            rw [hcnt0]; exact ⟨le_rfl, rfl⟩
      exact absurd hnone ((solveParityMatching_eq_none_iff inst).not.2 (not_not.2 ⟨pm, hpm_valid⟩))
    | some ij =>
      rcases ij with ⟨i, j⟩
      dsimp only
      have hij_mem := List.mem_of_find?_eq_some hfind
      have hij_some : (solveParityMatching
          (parityMatchingInst raw assign smallMask twoX k0 k1 i j)).isSome = true := by
        simpa using List.find?_some hfind
      dsimp only [candPairs] at hij_mem
      rcases List.mem_flatMap.1 hij_mem with ⟨i', hi'r, hm2⟩
      rcases List.mem_flatMap.1 hm2 with ⟨j', hj'r, hm3⟩
      split_ifs at hm3 with hcond
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm3
        obtain ⟨rfl, rfl⟩ := hm3
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hcond
        obtain ⟨⟨⟨⟨hij_lt, hi_mask⟩, hj_mask⟩, hi_nh⟩, hj_nh⟩ := hcond
        have hi_lt : i < n := List.mem_range.1 hi'r
        have hj_lt : j < n := List.mem_range.1 hj'r
        have hij_ne : i ≠ j := Nat.ne_of_lt hij_lt
        cases hpm : solveParityMatching
            (parityMatchingInst raw assign smallMask twoX k0 k1 i j) with
        | none => rw [hpm] at hij_some; simp at hij_some
        | some pm =>
          dsimp only
          have hpm_val := solveParityMatching_spec hpm
          obtain ⟨hpm_len, hpm_good, hpm_cnt⟩ := hpm_val
          set inst := parityMatchingInst raw assign smallMask twoX k0 k1 i j
          have hshg_len : pm.length = smallHeavyGoods.length := by
            simpa [inst, parityMatchingInst, smallHeavyGoods] using hpm_len
          set pmPairs := smallHeavyGoods.zip (pm.map fun a => min n a)
          have hpm_find (idx : ℕ) (hidx : idx < smallHeavyGoods.length) :
              pmPairs.find? (fun pr => pr.1 == smallHeavyGoods[idx]'hidx) =
                some (smallHeavyGoods[idx]'hidx, pm[idx]'(hshg_len.symm ▸ hidx)) := by
            have hidx_pm : idx < pm.length := hshg_len.symm ▸ hidx
            have hlt_n : pm[idx]'hidx_pm < n := by
              have h1 := (hpm_good idx
                (by simpa [inst, parityMatchingInst, smallHeavyGoods] using hidx)).1
              rw [List.getD_eq_getElem _ _ hidx_pm] at h1
              simpa [inst, parityMatchingInst] using h1
            have hmem_p : (smallHeavyGoods[idx]'hidx, pm[idx]'hidx_pm) ∈ pmPairs := by
              have h1 : idx < pmPairs.length := by
                simp only [pmPairs, List.length_zip, List.length_map, hshg_len, min_self]
                exact hidx
              have hget : pmPairs[idx]'h1 = (smallHeavyGoods[idx]'hidx, pm[idx]'hidx_pm) := by
                simp [pmPairs, Nat.min_eq_right (Nat.le_of_lt hlt_n)]
              exact hget ▸ List.getElem_mem h1
            cases hf : pmPairs.find? (fun pr => pr.1 == smallHeavyGoods[idx]'hidx) with
            | none => exact absurd (List.find?_eq_none.1 hf _ hmem_p) (by simp)
            | some pr =>
              have hpr_mem := List.mem_of_find?_eq_some hf
              have hpr_eq : pr.1 = smallHeavyGoods[idx]'hidx := by simpa using List.find?_some hf
              rcases List.getElem_of_mem hpr_mem with ⟨k, hk, hpk⟩
              have hk1 : k < smallHeavyGoods.length := by
                simp only [pmPairs, List.length_zip, List.length_map, hshg_len, min_self] at hk
                exact hk
              have hfst : smallHeavyGoods[k]'hk1 = smallHeavyGoods[idx]'hidx := by
                have : pr.1 = smallHeavyGoods[k]'hk1 := by rw [← hpk]; simp [pmPairs]
                exact this.symm.trans hpr_eq
              have hki : k = idx := congrArg Fin.val
                ((List.nodup_iff_injective_getElem.1 hshg_nodup)
                  (a₁ := ⟨k, hk1⟩) (a₂ := ⟨idx, hidx⟩) hfst)
              subst hki
              rw [← hpk]; simp [pmPairs, Nat.min_eq_right (Nat.le_of_lt hlt_n)]
          set assignH := applyParityMatching raw assign smallMask pm
          have hH_len : assignH.length = m := by
            dsimp only [assignH, applyParityMatching, m]; simp
          have hH_get (g : ℕ) (hg : g < m) :
              assignH.getD g n =
                if raw.isHeavyGoodAt g && smallMask.getD (assign.getD g n) false then
                  match pmPairs.find? fun pr => pr.1 == g with
                  | some (_, a) => a
                  | none => assign.getD g 0
                else assign.getD g 0 := by
            dsimp only [assignH, applyParityMatching]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hg),
              List.getElem_map, List.getElem_range]
          have hassign_0 (g : ℕ) (hg : g < m) : assign.getD g 0 = assign.getD g n := by
            rw [List.getD_eq_getElem _ _ (hv.1.symm ▸ hg),
              List.getD_eq_getElem _ _ (hv.1.symm ▸ hg)]
          have hH_shg (idx : ℕ) (hidx : idx < smallHeavyGoods.length) :
              assignH.getD (smallHeavyGoods[idx]'hidx) n = pm[idx]'(hshg_len.symm ▸ hidx) := by
            have hmem := List.getElem_mem hidx
            simp only [smallHeavyGoods, List.mem_filter, List.mem_range, Bool.and_eq_true] at hmem
            rw [hH_get _ hmem.1, hpm_find idx hidx]
            simp only [hmem.2.1, hmem.2.2, Bool.and_self, ↓reduceIte]
          have hgood_props (idx : ℕ) (hidx : idx < smallHeavyGoods.length) :
              let a := pm[idx]'(hshg_len.symm ▸ hidx)
              a < n ∧ smallMask.getD a false = true ∧
                raw.isHeavyAt a (smallHeavyGoods[idx]'hidx) = true := by
            have hidx_pm : idx < pm.length := hshg_len.symm ▸ hidx
            have h1 := hpm_good idx
              (by simpa [inst, parityMatchingInst, smallHeavyGoods] using hidx)
            rw [List.getD_eq_getElem _ _ hidx_pm] at h1
            have hlt_n : pm[idx]'hidx_pm < n := by simpa [inst, parityMatchingInst] using h1.1
            have hadj := h1.2
            dsimp only [inst, parityMatchingInst] at hadj
            rw [List.getD_eq_getElem _ ([] : List Bool) (by rw [List.length_map]; exact hidx),
              List.getElem_map,
              List.getD_eq_getElem _ false
                (by rw [List.length_map, List.length_range]; exact hlt_n),
              List.getElem_map, List.getElem_range] at hadj
            simp only [Bool.and_eq_true] at hadj
            exact ⟨hlt_n, hadj.1, hadj.2⟩
          have hvH : raw.IsValidAssign assignH := by
            refine ⟨hH_len, fun g hg => ?_, fun g hg hhg => ?_⟩
            · by_cases hin : smallMask.getD (assign.getD g n) false = true ∧
                  raw.isHeavyGoodAt g = true
              · have hg_mem : g ∈ smallHeavyGoods := by
                  simp only [smallHeavyGoods, List.mem_filter, List.mem_range, Bool.and_eq_true]
                  exact ⟨hg, hin.2, hin.1⟩
                rcases List.getElem_of_mem hg_mem with ⟨idx, hidx, rfl⟩
                rw [hH_shg idx hidx]; exact (hgood_props idx hidx).1
              · rw [hH_get g hg]
                have hcond : (raw.isHeavyGoodAt g && smallMask.getD (assign.getD g n) false) =
                    false := by
                  cases h1 : raw.isHeavyGoodAt g <;>
                    cases h2 : smallMask.getD (assign.getD g n) false
                  · rfl
                  · rfl
                  · rfl
                  · exact absurd ⟨h2, h1⟩ hin
                simp only [hcond, Bool.false_eq_true, ↓reduceIte, hassign_0 g hg]
                exact hv.2.1 g hg
            · by_cases hin : smallMask.getD (assign.getD g n) false = true
              · have hg_mem : g ∈ smallHeavyGoods := by
                  simp only [smallHeavyGoods, List.mem_filter, List.mem_range, Bool.and_eq_true]
                  exact ⟨hg, hhg, hin⟩
                rcases List.getElem_of_mem hg_mem with ⟨idx, hidx, rfl⟩
                change raw.isHeavyAt (assignH.getD (smallHeavyGoods[idx]'hidx) n) _ = true
                rw [hH_shg idx hidx]; exact (hgood_props idx hidx).2.2
              · have hout := Bool.eq_false_iff.2 hin
                change raw.isHeavyAt (assignH.getD g n) g = true
                rw [hH_get g hg]; simp only [hhg, hout, Bool.and_false, Bool.false_eq_true,
                  ↓reduceIte, hassign_0 g hg]
                exact hv.2.2 g hg hhg
          have hH_inS : ∀ g < m, raw.isHeavyGoodAt g = true →
              smallMask.getD (assign.getD g n) false = smallMask.getD (assignH.getD g n) false := by
            intro g hg hhg
            cases h1 : smallMask.getD (assign.getD g n) false
            · rw [hH_get g hg]; simp only [hhg, h1, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, hassign_0 g hg]
            · have hg_mem : g ∈ smallHeavyGoods := by
                simp only [smallHeavyGoods, List.mem_filter, List.mem_range, Bool.and_eq_true]
                exact ⟨hg, hhg, h1⟩
              rcases List.getElem_of_mem hg_mem with ⟨idx, hidx, rfl⟩
              rw [hH_shg idx hidx, (hgood_props idx hidx).2.1]
          have hH_out : ∀ g < m, raw.isHeavyGoodAt g = true →
              smallMask.getD (assign.getD g n) false = false →
              assignH.getD g n = assign.getD g n := by
            intro g hg hhg hout
            rw [hH_get g hg]; simp only [hhg, hout, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, hassign_0 g hg]
          have hH_hdeg (v : ℕ) (hvS : smallMask.getD v false = true) :
              raw.hdegAt assignH v = pm.count v := by
            have h1 : raw.hdegAt assignH v =
                (smallHeavyGoods.filter fun g => assignH.getD g n == v).length := by
              simp only [RawHalfIntInstance.hdegAt_eq_countP]
              rw [List.countP_eq_length_filter]
              have hnd1 : ((List.range m).filter fun g =>
                  raw.isHeavyGoodAt g && (assignH.getD g n == v)).Nodup :=
                List.nodup_range.filter _
              have hnd2 : (smallHeavyGoods.filter fun g => assignH.getD g n == v).Nodup :=
                hshg_nodup.filter _
              rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
              congr 1; ext g
              simp only [List.mem_toFinset, List.mem_filter, smallHeavyGoods, List.mem_range,
                Bool.and_eq_true, beq_iff_eq]
              constructor
              · rintro ⟨hgm, hhg, hgv⟩
                have hin : smallMask.getD (assign.getD g n) false = true := by
                  rw [hH_inS g hgm hhg, hgv, hvS]
                exact ⟨⟨hgm, hhg, hin⟩, hgv⟩
              · rintro ⟨⟨hgm, hhg, _⟩, hgv⟩; exact ⟨hgm, hhg, hgv⟩
            rw [h1, List.count_eq_countP, List.countP_eq_length_filter]
            have hmap : smallHeavyGoods.map (fun g => assignH.getD g n) = pm := by
              apply List.ext_getElem (by simp [hshg_len])
              intro idx hidx _
              simp only [List.length_map] at hidx
              rw [List.getElem_map]; exact hH_shg idx hidx
            rw [← hmap, List.filter_map, List.length_map]; rfl
          set targets := (List.range n).map (parityTarget raw assign twoX k0 k1 i j)
          have htarg_get (v : ℕ) (hv_lt : v < n) :
              targets.getD v 0 = parityTarget raw assign twoX k0 k1 i j v := by
            dsimp only [targets]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hv_lt),
              List.getElem_map, List.getElem_range]
          have hiR : twoX ≤ raw.doubledValAt assign i ∧ raw.doubledValAt assign i ≤ twoX + 2 := by
            have := hA.2.2 ⟨i, hi_lt⟩ ((hmask ⟨i, hi_lt⟩).2 hi_mask)
            rwa [hdv_eq ⟨i, hi_lt⟩] at this
          have hjR : twoX ≤ raw.doubledValAt assign j ∧ raw.doubledValAt assign j ≤ twoX + 2 := by
            have := hA.2.2 ⟨j, hj_lt⟩ ((hmask ⟨j, hj_lt⟩).2 hj_mask)
            rwa [hdv_eq ⟨j, hj_lt⟩] at this
          set Sraw := (Finset.range n).filter fun a => smallMask.getD a false = true
          have hi_in : i ∈ Sraw := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi_lt, hi_mask⟩
          have hj_in : j ∈ Sraw := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj_lt, hj_mask⟩
          have hk0_in : k0 ∈ Sraw := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk0_lt, hk0_mask⟩
          have hk1_in : k1 ∈ Sraw := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk1_lt, hk1_mask⟩
          have ht_sum : ∑ a ∈ Sraw, targets.getD a 0 = ∑ a ∈ Sraw, raw.doubledValAt assign a := by
            by_cases hsame : raw.doubledValAt assign i = raw.doubledValAt assign j
            · set k := if raw.doubledValAt assign i = twoX then k1 else k0
              have hk_lt : k < n := by dsimp only [k]; split_ifs <;> assumption
              have hk_in : k ∈ Sraw := by dsimp only [k]; split_ifs <;> assumption
              have hki : k ≠ i := by
                dsimp only [k]; split_ifs with hi0
                · intro h; subst h; omega
                · intro h; subst h; omega
              have hkj : k ≠ j := by
                dsimp only [k]; split_ifs with hi0
                · intro h; subst h; omega
                · intro h; subst h; omega
              have hj_er : j ∈ Sraw.erase i := Finset.mem_erase.2 ⟨hij_ne.symm, hj_in⟩
              have hk_er : k ∈ (Sraw.erase i).erase j :=
                Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, hk_in⟩⟩
              have hexp (f : ℕ → ℕ) : ∑ a ∈ Sraw, f a =
                  f i + f j + f k + ∑ a ∈ ((Sraw.erase i).erase j).erase k, f a := by
                rw [← Finset.add_sum_erase Sraw f hi_in,
                  ← Finset.add_sum_erase (Sraw.erase i) f hj_er,
                  ← Finset.add_sum_erase ((Sraw.erase i).erase j) f hk_er]; omega
              rw [hexp (fun a => targets.getD a 0), hexp (fun a => raw.doubledValAt assign a)]
              have hrest : ∑ a ∈ ((Sraw.erase i).erase j).erase k, targets.getD a 0 =
                  ∑ a ∈ ((Sraw.erase i).erase j).erase k, raw.doubledValAt assign a :=
                Finset.sum_congr rfl fun a ha => by
                  have hak : a ≠ k := (Finset.mem_erase.1 ha).1
                  have haj : a ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
                  have hai : a ≠ i :=
                    (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).2).1
                  have ha_lt : a < n := Finset.mem_range.1 (Finset.mem_filter.1
                    (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).2).2).1
                  rw [htarg_get a ha_lt]; dsimp only [parityTarget]
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hai, haj, or_self,
                    ↓reduceIte]
                  have hne_k : a ≠ if raw.doubledValAt assign i = twoX then k1 else k0 := hak
                  simp only [hne_k, and_false, ↓reduceIte]
              rw [hrest, htarg_get i hi_lt, htarg_get j hj_lt, htarg_get k hk_lt]
              dsimp only [parityTarget]
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, true_or, or_true, hki, hkj,
                or_self, ↓reduceIte]
              by_cases hi0 : raw.doubledValAt assign i = twoX
              · have hk_val : k = k1 := by simp [k, hi0]
                have hj0 : raw.doubledValAt assign j = twoX := hsame.symm.trans hi0
                simp only [hi0, hj0, ↓reduceIte, hk_val, and_self]
                omega
              · have hk_val : k = k0 := by simp [k, hi0]
                simp only [hi0, ↓reduceIte, hk_val]
                simp only [hsame, and_self, ↓reduceIte]
                omega
            · have hj_er : j ∈ Sraw.erase i := Finset.mem_erase.2 ⟨hij_ne.symm, hj_in⟩
              have hexp (f : ℕ → ℕ) : ∑ a ∈ Sraw, f a =
                  f i + f j + ∑ a ∈ (Sraw.erase i).erase j, f a := by
                rw [← Finset.add_sum_erase Sraw f hi_in,
                  ← Finset.add_sum_erase (Sraw.erase i) f hj_er]; omega
              rw [hexp (fun a => targets.getD a 0), hexp (fun a => raw.doubledValAt assign a)]
              have hrest : ∑ a ∈ (Sraw.erase i).erase j, targets.getD a 0 =
                  ∑ a ∈ (Sraw.erase i).erase j, raw.doubledValAt assign a :=
                Finset.sum_congr rfl fun a ha => by
                  have haj : a ≠ j := (Finset.mem_erase.1 ha).1
                  have hai : a ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
                  have ha_lt : a < n := Finset.mem_range.1 (Finset.mem_filter.1
                    (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).2).1
                  rw [htarg_get a ha_lt]; dsimp only [parityTarget]
                  simp [hai, haj, hsame]
              rw [hrest, htarg_get i hi_lt, htarg_get j hj_lt]
              dsimp only [parityTarget]; simp only [Bool.or_eq_true, beq_iff_eq, true_or, or_true,
                ↓reduceIte]
              omega
          have ht_feas : ∀ a < n, smallMask.getD a false = true →
              raw.heavyDoubled * raw.hdegAt assignH a ≤ targets.getD a 0 ∧
              (targets.getD a 0 - raw.heavyDoubled * raw.hdegAt assignH a) % 2 = 0 := by
            intro a ha haS
            rw [htarg_get a ha, hH_hdeg a haS]
            have hcnt_a := hpm_cnt a (by simpa [inst, parityMatchingInst] using ha)
            have hbd_a : inst.bounds.getD a 0 =
                maxHeavyRaw raw (parityTarget raw assign twoX k0 k1 i j a) := by
              dsimp only [inst, parityMatchingInst]
              rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact ha),
                List.getElem_map, List.getElem_range]
              simp only [haS, ↓reduceIte]
            rw [hbd_a] at hcnt_a
            have hach_t : I.IsAchievableDoubled (parityTarget raw assign twoX k0 k1 i j a) := by
              dsimp only [parityTarget]
              cases h1 : (a == i || a == j)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases h2 : (raw.doubledValAt assign i == raw.doubledValAt assign j &&
                    (a == if raw.doubledValAt assign i == twoX then k1 else k0))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [← hdv_eq ⟨a, ha⟩]
                  exact I.isAchievableDoubled_of_doubledVal A ⟨a, ha⟩
                · simp only [↓reduceIte]
                  cases h3 : (raw.doubledValAt assign i == twoX)
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hach_twoX2
                  · simp only [↓reduceIte]; exact hach_twoX
              · simp only [↓reduceIte]; exact hach_twoX1
            rw [maxHeavyRaw_eq hq hach_t] at hcnt_a
            have hperm := (I.permissibleHeavy_iff_maxHeavy hach_t).2 hcnt_a
            obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1 hperm
            rw [hhd_val, mul_comm] at hl
            exact ⟨by omega, by omega⟩
          obtain ⟨hvRes, _, hRes_out, hRes_in, hRes_dv⟩ :=
            recombineLightsOnSubset_spec hv hvH smallMask targets hH_inS hH_out ht_sum ht_feas
          set res := recombineLightsOnSubset raw assign assignH smallMask targets
          set A' := raw.toBundleAllocation hn res
          have hA'_dv (v : Fin n) (hvS : v ∈ S) : I.doubledVal A' v = targets.getD v.1 0 := by
            rw [raw.toBundleAllocation_doubledVal hq hvRes v]
            exact hRes_dv v.1 v.2 ((hmask v).1 hvS)
          have hA'_cand : I.IsSmallBundleCandidate B hn A' := by
            refine ⟨raw.toBundleAllocation_isHeavyRespecting hq hvRes, fun v hvL => ?_,
              fun v hvS => ?_⟩
            · have hv_out : smallMask.getD v.1 false = false := by
                have hnot : v ∉ S := by
                  have hgt := I.mem_largeAgents.1 hvL
                  rw [I.mem_smallAgents]; omega
                exact Bool.eq_false_iff.2 fun h => hnot ((hmask v).2 h)
              rw [← hA.2.1 v hvL]
              ext g
              rw [raw.toBundleAllocation_mem_iff hn hvRes v g,
                raw.toBundleAllocation_mem_iff hn hv v g]
              constructor
              · intro hrg
                by_cases hin : smallMask.getD (assign.getD g.1 n) false = true
                · have hrin := hRes_in g.1 g.2 hin
                  rw [hrg, hv_out] at hrin; exact absurd hrin (by simp)
                · have hout := Bool.eq_false_iff.2 hin
                  rwa [hRes_out g.1 g.2 hout] at hrg
              · intro hag
                have hout : smallMask.getD (assign.getD g.1 n) false = false := by rw [hag, hv_out]
                rw [hRes_out g.1 g.2 hout, hag]
            · rw [hA'_dv v hvS, htarg_get v.1 v.2]
              dsimp only [parityTarget]
              cases h1 : (v.1 == i || v.1 == j)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases h2 : (raw.doubledValAt assign i == raw.doubledValAt assign j &&
                    (v.1 == if raw.doubledValAt assign i == twoX then k1 else k0))
                · simp only [Bool.false_eq_true, ↓reduceIte, ← hdv_eq v]; exact hA.2.2 v hvS
                · simp only [↓reduceIte]
                  cases h3 : (raw.doubledValAt assign i == twoX)
                  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                  · simp only [↓reduceIte]; omega
              · simp only [↓reduceIte]; omega
          refine ⟨hvRes, hA'_cand, Or.inr ?_⟩
          set ifn : Fin n := ⟨i, hi_lt⟩
          set jfn : Fin n := ⟨j, hj_lt⟩
          have hiS : ifn ∈ S := (hmask ifn).2 hi_mask
          have hjS : jfn ∈ S := (hmask jfn).2 hj_mask
          have hset : S.filter (fun v => I.doubledVal A' v = twoX + 1) =
              insert ifn (insert jfn (S.filter fun v => I.doubledVal A v = twoX + 1)) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hvS, hvd⟩
              rw [hA'_dv v hvS, htarg_get v.1 v.2] at hvd
              dsimp only [parityTarget] at hvd
              by_cases hvi : v.1 = i
              · exact Or.inl (Fin.ext hvi)
              · by_cases hvj : v.1 = j
                · exact Or.inr (Or.inl (Fin.ext hvj))
                · have h1 : (v.1 == i || v.1 == j) = false := by simp [hvi, hvj]
                  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hvd
                  cases h2 : (raw.doubledValAt assign i == raw.doubledValAt assign j &&
                      (v.1 == if raw.doubledValAt assign i == twoX then k1 else k0))
                  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hvd
                    exact Or.inr (Or.inr ⟨hvS, (hdv_eq v).trans hvd⟩)
                  · simp only [h2, ↓reduceIte] at hvd
                    cases h3 : (raw.doubledValAt assign i == twoX)
                    · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hvd; omega
                    · simp only [h3, ↓reduceIte] at hvd; omega
            · rintro (rfl | rfl | ⟨hvS, hvd⟩)
              · exact ⟨hiS, by rw [hA'_dv ifn hiS, htarg_get i hi_lt]; simp [parityTarget]⟩
              · exact ⟨hjS, by rw [hA'_dv jfn hjS, htarg_get j hj_lt]; simp [parityTarget]⟩
              · have hvi : v.1 ≠ i := fun h => hi_nh (h ▸ (hdv_eq v).symm.trans hvd)
                have hvj : v.1 ≠ j := fun h => hj_nh (h ▸ (hdv_eq v).symm.trans hvd)
                have hvk0 : v.1 ≠ k0 := fun h => by
                  have := (hdv_eq v).symm.trans hvd; rw [h, hk0_dv2] at this; omega
                have hvk1 : v.1 ≠ k1 := fun h => by
                  have := (hdv_eq v).symm.trans hvd; rw [h, hk1_dv2] at this; omega
                refine ⟨hvS, ?_⟩
                rw [hA'_dv v hvS, htarg_get v.1 v.2]
                dsimp only [parityTarget]
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hvi, hvj, or_self,
                  ↓reduceIte]
                have hnk : v.1 ≠ if raw.doubledValAt assign i = twoX then k1 else k0 := by
                  split_ifs <;> assumption
                simp only [hnk, and_false, ↓reduceIte, ← hdv_eq v, hvd]
          have hi_not : ifn ∉ insert jfn (S.filter fun v => I.doubledVal A v = twoX + 1) := by
            simp only [Finset.mem_insert, Finset.mem_filter]
            rintro (h | ⟨_, hvd⟩)
            · exact hij_ne (congrArg Fin.val h)
            · exact hi_nh ((hdv_eq ifn).symm.trans hvd)
          have hj_not : jfn ∉ S.filter fun v => I.doubledVal A v = twoX + 1 := by
            simp only [Finset.mem_filter]
            rintro ⟨_, hvd⟩; exact hj_nh ((hdv_eq jfn).symm.trans hvd)
          change (S.filter fun v => I.doubledVal A' v = twoX + 1).card =
            (S.filter fun v => I.doubledVal A v = twoX + 1).card + 2
          rw [hset, Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not]
      · simp at hm3
  · have hach1f :
        isAchievableRaw raw ((raw.toHalfIntInstance hq).minDoubledVal B hn + 1) = false :=
      Bool.eq_false_iff.2 hach1
    simp only [hach1f, Bool.not_false, ↓reduceIte]
    refine ⟨hv, hA, Or.inl ⟨?_, trivial⟩⟩
    by_contra hsub
    obtain ⟨C, i, _, _, _, _, _, _, _, hC_half, _, _, _⟩ :=
      (lemma_parity_matching_fixed_k hH hB hA htwoX hk0S hk1S hk0_dv' hk1_dv' hk1_ld').1 hsub
    obtain ⟨l, hl⟩ := I.permissibleHeavy_iff_exists_light.1
      (hC_half i (by assumption) (Or.inr (Or.inl rfl)))
    change C.hdeg i * I.heavyDoubled + 2 * l = twoX + 1 at hl
    have hach_pos : I.IsAchievableDoubled (twoX + 1) := by
      rw [I.isAchievableDoubled_iff]
      by_cases hr0 : C.hdeg i = 0
      · rw [hr0, zero_mul, zero_add] at hl; left; omega
      · right
        have h1 : 1 * I.heavyDoubled ≤ C.hdeg i * I.heavyDoubled :=
          Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hr0)
        omega
    exact hach1 ((isAchievableRaw_iff hq (twoX + 1)).2 hach_pos)

/-- Helper polytime certificate for `parityTarget`. -/
private theorem computableInPolyTime_parityTarget :
    ComputableInPolyTime
      (fun p : (((((RawHalfIntInstance × List ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ =>
        parityTarget p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair (encPair (encPair
        (encPair encRawHalfIntInstance (encList encUnary))
        encNat) encUnary) encUnary) (encPair encUnary encUnary)) encUnary)
      encNat := by
  unfold parityTarget
  let encA := encPair encRawHalfIntInstance (encList encUnary)
  let encB := encPair encA encNat
  let encC := encPair encB encUnary
  let encD := encPair encC encUnary
  let encE := encPair encD (encPair encUnary encUnary)
  let encP := encPair encE encUnary
  have hE := ComputableInPolyTime.fst encE encUnary
  have hv := ComputableInPolyTime.snd encE encUnary
  have hD := (ComputableInPolyTime.fst encD (encPair encUnary encUnary)).comp hE
  have hij := (ComputableInPolyTime.snd encD (encPair encUnary encUnary)).comp hE
  have hi := (ComputableInPolyTime.fst encUnary encUnary).comp hij
  have hj := (ComputableInPolyTime.snd encUnary encUnary).comp hij
  have hC := (ComputableInPolyTime.fst encC encUnary).comp hD
  have hk1 := (ComputableInPolyTime.snd encC encUnary).comp hD
  have hB := (ComputableInPolyTime.fst encB encUnary).comp hC
  have hk0 := (ComputableInPolyTime.snd encB encUnary).comp hC
  have hA := (ComputableInPolyTime.fst encA encNat).comp hB
  have htwoX := (ComputableInPolyTime.snd encA encNat).comp hB
  have hdvi := computableInPolyTime_rawDoubledValAt.comp (hA.prod hi)
  have hdvj := computableInPolyTime_rawDoubledValAt.comp (hA.prod hj)
  have hdvv := computableInPolyTime_rawDoubledValAt.comp (hA.prod hv)
  have hx1 := ComputableInPolyTime.binary_add' htwoX (ComputableInPolyTime.const 1)
  have hx2 := ComputableInPolyTime.binary_add' htwoX (ComputableInPolyTime.const 2)
  have hand := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) fun b : Bool × Bool => b.1 && b.2
  have hor := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) fun b : Bool × Bool => b.1 || b.2
  have hc1 := hor.comp ((ComputableInPolyTime.unary_beq hv hi).prod
    (ComputableInPolyTime.unary_beq hv hj))
  have hsame := hdvi.beq hdvj
  have hi0 := hdvi.beq htwoX
  have hk := hi0.ite hk1 hk0
  have hc2 := hand.comp (hsame.prod (ComputableInPolyTime.unary_beq hv hk))
  exact hc1.ite hx1 (hc2.ite (hi0.ite htwoX hx2) hdvv)

private theorem computableInPolyTime_boolAnd :
    ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2) (encPair encBool encBool) encBool :=
  ComputableInPolyTime.of_finite fun b : Bool × Bool => b.1 && b.2

private theorem computableInPolyTime_projB_raw :
    ComputableInPolyTime (fun p : (RawHalfIntInstance × List ℕ) × List Bool => p.1.1)
      (encPair (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool))
      encRawHalfIntInstance :=
  (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp
    (ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool))

private theorem computableInPolyTime_projB_assign :
    ComputableInPolyTime (fun p : (RawHalfIntInstance × List ℕ) × List Bool => p.1.2)
      (encPair (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool))
      (encList encUnary) :=
  (ComputableInPolyTime.snd encRawHalfIntInstance (encList encUnary)).comp
    (ComputableInPolyTime.fst (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool))

/-- Helper polytime certificate for `parityMatchingInst`. -/
private theorem computableInPolyTime_parityMatchingInst :
    ComputableInPolyTime
      (fun p : (((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        parityMatchingInst p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2
          p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encPair
        (encPair encRawHalfIntInstance (encList encUnary))
        (encList encBool)) encNat) encUnary) encUnary) (encPair encUnary encUnary))
      encParityMatchingInstance := by
  let encA := encPair encRawHalfIntInstance (encList encUnary)
  let encB := encPair encA (encList encBool)
  let encC := encPair encB encNat
  let encD := encPair encC encUnary
  let encE := encPair encD encUnary
  let encP := encPair encE (encPair encUnary encUnary)
  have hE := ComputableInPolyTime.fst encE (encPair encUnary encUnary)
  have hij := ComputableInPolyTime.snd encE (encPair encUnary encUnary)
  have hD := (ComputableInPolyTime.fst encD encUnary).comp hE
  have hk1 := (ComputableInPolyTime.snd encD encUnary).comp hE
  have hC := (ComputableInPolyTime.fst encC encUnary).comp hD
  have hk0 := (ComputableInPolyTime.snd encC encUnary).comp hD
  have hB := (ComputableInPolyTime.fst encB encNat).comp hC
  have htwoX := (ComputableInPolyTime.snd encB encNat).comp hC
  have hA := (ComputableInPolyTime.fst encA (encList encBool)).comp hB
  have hmask := (ComputableInPolyTime.snd encA (encList encBool)).comp hB
  have hraw := computableInPolyTime_projB_raw.comp hB
  have hass := computableInPolyTime_projB_assign.comp hB
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hm := computableInPolyTime_rawNumGoods.comp hraw
  have hand := computableInPolyTime_boolAnd
  have hbounds : ComputableInPolyTime
      (fun p : (((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        (List.range p.1.1.1.1.1.1.numAgents).map fun v =>
          if p.1.1.1.1.2.getD v false then
            maxHeavyRaw p.1.1.1.1.1.1
              (parityTarget p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2 v)
          else 0)
      encP (encList encNat) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
    have hp := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have hin := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hv)
    have hpt := computableInPolyTime_parityTarget.comp
      (((((((hA.comp hp).prod (htwoX.comp hp)).prod (hk0.comp hp)).prod (hk1.comp hp)).prod
        (hij.comp hp))).prod hv)
    have hmh := computableInPolyTime_maxHeavyRaw.comp ((hraw.comp hp).prod hpt)
    exact hin.ite hmh (ComputableInPolyTime.const 0)
  have hshg : ComputableInPolyTime
      (fun p : (((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        (List.range p.1.1.1.1.1.1.heavyTable.length).filter fun g =>
          p.1.1.1.1.1.1.isHeavyGoodAt g &&
            p.1.1.1.1.2.getD (p.1.1.1.1.1.2.getD g p.1.1.1.1.1.1.numAgents) false)
      encP (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hm)
    have hp := ComputableInPolyTime.fst encP encUnary
    have hg := ComputableInPolyTime.snd encP encUnary
    have hhg := computableInPolyTime_rawIsHeavyGoodAt.comp ((hraw.comp hp).prod hg)
    have hass' := hass.comp hp
    have hgetN : ComputableInPolyTime
        (fun q : ((((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ =>
          q.1.1.1.1.1.1.2.getD q.2 q.1.1.1.1.1.1.1.numAgents) (encPair encP encUnary) encUnary := by
      have hlt := ComputableInPolyTime.unary_lt' hg
        ((ComputableInPolyTime.length encUnary).comp hass')
      have hget0 := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hass'.prod hg)
      have hite := hlt.ite hget0 (hn.comp hp)
      convert hite using 1
      funext q; dsimp only [Function.comp_def]
      by_cases h : q.2 < q.1.1.1.1.1.1.2.length
      · simp only [decide_eq_true h, ↓reduceIte, List.getD_eq_getElem _ _ h]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    have hin := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hgetN)
    exact hand.comp (hhg.prod hin)
  have hadj : ComputableInPolyTime
      (fun p : (((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        ((List.range p.1.1.1.1.1.1.heavyTable.length).filter fun g =>
          p.1.1.1.1.1.1.isHeavyGoodAt g &&
            p.1.1.1.1.2.getD (p.1.1.1.1.1.2.getD g p.1.1.1.1.1.1.numAgents) false).map fun g =>
          (List.range p.1.1.1.1.1.1.numAgents).map fun v =>
            p.1.1.1.1.2.getD v false && p.1.1.1.1.1.1.isHeavyAt v g)
      encP (encList (encList encBool)) := by
    apply ComputableInPolyTime.mapWithInput hshg
    let encQ := encPair encP encUnary
    have hp := ComputableInPolyTime.fst encP encUnary
    have hg := ComputableInPolyTime.snd encP encUnary
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hn.comp hp))
    have hq := ComputableInPolyTime.fst encQ encUnary
    have hv := ComputableInPolyTime.snd encQ encUnary
    have hb1 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      (((hmask.comp hp).comp hq).prod hv)
    have hb2 := computableInPolyTime_rawIsHeavyAt.comp
      ((((hraw.comp hp).comp hq).prod hv).prod (hg.comp hq))
    exact hand.comp (hb1.prod hb2)
  have hmk : ComputableInPolyTime
      (fun pr : List ℕ × List (List Bool) => ParityMatchingInstance.mk pr.1 pr.2)
      (encPair (encList encNat) (encList (encList encBool))) encParityMatchingInstance :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact hmk.comp (hbounds.prod hadj)

/-- Helper polytime certificate for `applyParityMatching`. -/
private theorem computableInPolyTime_applyParityMatching :
    ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List ℕ =>
        applyParityMatching p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRawHalfIntInstance (encList encUnary)) (encList encBool))
        (encList encNat))
      (encList encUnary) := by
  unfold applyParityMatching
  let encA := encPair encRawHalfIntInstance (encList encUnary)
  let encB := encPair encA (encList encBool)
  let encP := encPair encB (encList encNat)
  have hB := ComputableInPolyTime.fst encB (encList encNat)
  have hpm := ComputableInPolyTime.snd encB (encList encNat)
  have hmask := (ComputableInPolyTime.snd encA (encList encBool)).comp hB
  have hraw := computableInPolyTime_projB_raw.comp hB
  have hass := computableInPolyTime_projB_assign.comp hB
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hm := computableInPolyTime_rawNumGoods.comp hraw
  have hand := computableInPolyTime_boolAnd
  have hshg : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List ℕ =>
        (List.range p.1.1.1.heavyTable.length).filter fun g =>
          p.1.1.1.isHeavyGoodAt g && p.1.2.getD (p.1.1.2.getD g p.1.1.1.numAgents) false)
      encP (encList encUnary) := by
    apply ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hm)
    have hp := ComputableInPolyTime.fst encP encUnary
    have hg := ComputableInPolyTime.snd encP encUnary
    have hhg := computableInPolyTime_rawIsHeavyGoodAt.comp ((hraw.comp hp).prod hg)
    have hass' := hass.comp hp
    have hgetN : ComputableInPolyTime
        (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × List ℕ) × ℕ =>
          q.1.1.1.2.getD q.2 q.1.1.1.1.numAgents) (encPair encP encUnary) encUnary := by
      have hlt := ComputableInPolyTime.unary_lt' hg
        ((ComputableInPolyTime.length encUnary).comp hass')
      have hget0 := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hass'.prod hg)
      have hite := hlt.ite hget0 (hn.comp hp)
      convert hite using 1
      funext q; dsimp only [Function.comp_def]
      by_cases h : q.2 < q.1.1.1.2.length
      · simp only [decide_eq_true h, ↓reduceIte, List.getD_eq_getElem _ _ h]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    have hin := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hgetN)
    exact hand.comp (hhg.prod hin)
  have hpmU : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × List ℕ =>
        p.2.map fun a => min p.1.1.1.numAgents a)
      encP (encList encUnary) := by
    apply ComputableInPolyTime.mapWithInput hpm
    have hp := ComputableInPolyTime.fst encP encNat
    have ha := ComputableInPolyTime.snd encP encNat
    exact ComputableInPolyTime.binary_min_unary' (hn.comp hp) ha
  have hpairs := (ComputableInPolyTime.zip encUnary encUnary).comp (hshg.prod hpmU)
  apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm)
  let encQ := encPair encP encUnary
  have hp := ComputableInPolyTime.fst encP encUnary
  have hg := ComputableInPolyTime.snd encP encUnary
  have hhg := computableInPolyTime_rawIsHeavyGoodAt.comp ((hraw.comp hp).prod hg)
  have hass' := hass.comp hp
  have hAget := (ComputableInPolyTime.listGetD (encA := encUnary) 0).comp (hass'.prod hg)
  have hgetN : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × List ℕ) × ℕ =>
        q.1.1.1.2.getD q.2 q.1.1.1.1.numAgents) encQ encUnary := by
    have hlt := ComputableInPolyTime.unary_lt' hg
      ((ComputableInPolyTime.length encUnary).comp hass')
    have hite := hlt.ite hAget (hn.comp hp)
    convert hite using 1
    funext q; dsimp only [Function.comp_def]
    by_cases h : q.2 < q.1.1.1.2.length
    · simp only [decide_eq_true h, ↓reduceIte, List.getD_eq_getElem _ _ h]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
  have hin := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
    ((hmask.comp hp).prod hgetN)
  have hcond := hand.comp (hhg.prod hin)
  have hfind : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × List ℕ) × ℕ =>
        (((List.range q.1.1.1.1.heavyTable.length).filter fun g =>
          q.1.1.1.1.isHeavyGoodAt g &&
            q.1.1.2.getD (q.1.1.1.2.getD g q.1.1.1.1.numAgents) false).zip
          (q.1.2.map fun a => min q.1.1.1.1.numAgents a)).find? fun pr => pr.1 == q.2)
      encQ (encOption (encPair encUnary encUnary)) := by
    apply ComputableInPolyTime.findWithInput (hpairs.comp hp)
    have h1 := (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encQ (encPair encUnary encUnary))
    have h2 := hg.comp (ComputableInPolyTime.fst encQ (encPair encUnary encUnary))
    exact ComputableInPolyTime.unary_beq h1 h2
  have hmatch : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × List ℕ) × ℕ =>
        match (((List.range q.1.1.1.1.heavyTable.length).filter fun g =>
          q.1.1.1.1.isHeavyGoodAt g &&
            q.1.1.2.getD (q.1.1.1.2.getD g q.1.1.1.1.numAgents) false).zip
          (q.1.2.map fun a => min q.1.1.1.1.numAgents a)).find? fun pr => pr.1 == q.2 with
        | some (_, a) => a
        | none => q.1.1.1.2.getD q.2 0)
      encQ encUnary := by
    have hbody := (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encQ (encPair encUnary encUnary))
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (_ : (((RawHalfIntInstance × List ℕ) × List Bool) × List ℕ) × ℕ)
        (pr : ℕ × ℕ) => pr.2)
      hfind hAget hbody
    convert helim using 1
    funext q; cases List.find? _ _ <;> rfl
  exact hcond.ite hmatch hAget

/-- **Native multitape Turing machine polynomial-time certificate** for `phase2bParityStep`. -/
theorem computableInPolyTime_phase2bParityStep :
    ComputableInPolyTime
      (fun p : ((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ =>
        phase2bParityStep p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair (encPair encRawHalfIntInstance (encList encUnary))
        (encList encBool)) encNat) encUnary) encUnary)
      (encList encUnary) := by
  let encA := encPair encRawHalfIntInstance (encList encUnary)
  let encB := encPair encA (encList encBool)
  let encC := encPair encB encNat
  let encD := encPair encC encUnary
  let encP := encPair encD encUnary
  have hD := ComputableInPolyTime.fst encD encUnary
  have hk1 := ComputableInPolyTime.snd encD encUnary
  have hC := (ComputableInPolyTime.fst encC encUnary).comp hD
  have hk0 := (ComputableInPolyTime.snd encC encUnary).comp hD
  have hB := (ComputableInPolyTime.fst encB encNat).comp hC
  have htwoX := (ComputableInPolyTime.snd encB encNat).comp hC
  have hA := (ComputableInPolyTime.fst encA (encList encBool)).comp hB
  have hmask := (ComputableInPolyTime.snd encA (encList encBool)).comp hB
  have hraw := (ComputableInPolyTime.fst encRawHalfIntInstance (encList encUnary)).comp hA
  have hass := (ComputableInPolyTime.snd encRawHalfIntInstance (encList encUnary)).comp hA
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have hx1 := ComputableInPolyTime.binary_add' htwoX (ComputableInPolyTime.const 1)
  have hand := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) fun b : Bool × Bool => b.1 && b.2
  have hguard := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_isAchievableRaw.comp (hraw.prod hx1))
  have hcand : ComputableInPolyTime
      (fun p : ((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.1.1.numAgents).flatMap fun i =>
          (List.range p.1.1.1.1.1.numAgents).flatMap fun j =>
            if decide (i < j) && p.1.1.1.2.getD i false && p.1.1.1.2.getD j false &&
                !(p.1.1.1.1.1.doubledValAt p.1.1.1.1.2 i == p.1.1.2 + 1) &&
                !(p.1.1.1.1.1.doubledValAt p.1.1.1.1.2 j == p.1.1.2 + 1) then
              [(i, j)]
            else [])
      encP (encList (encPair encUnary encUnary)) := by
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
    let encQ := encPair encP encUnary
    apply ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst encP encUnary)))
    let encR := encPair encQ encUnary
    have hq := ComputableInPolyTime.fst encQ encUnary
    have hp := (ComputableInPolyTime.fst encP encUnary).comp hq
    have hi := (ComputableInPolyTime.snd encP encUnary).comp hq
    have hj := ComputableInPolyTime.snd encQ encUnary
    have hb1 := ComputableInPolyTime.unary_lt' hi hj
    have hb2 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hi)
    have hb3 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hj)
    have hb4 := ComputableInPolyTime.bool_not.comp
      ((computableInPolyTime_rawDoubledValAt.comp ((hA.comp hp).prod hi)).beq (hx1.comp hp))
    have hb5 := ComputableInPolyTime.bool_not.comp
      ((computableInPolyTime_rawDoubledValAt.comp ((hA.comp hp).prod hj)).beq (hx1.comp hp))
    have hcond := hand.comp ((hand.comp ((hand.comp ((hand.comp (hb1.prod hb2)).prod hb3)).prod
      hb4)).prod hb5)
    exact hcond.ite (ComputableInPolyTime.cons' (hi.prod hj) (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  have hfind : ComputableInPolyTime
      (fun p : ((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ =>
        ((List.range p.1.1.1.1.1.numAgents).flatMap fun i =>
          (List.range p.1.1.1.1.1.numAgents).flatMap fun j =>
            if decide (i < j) && p.1.1.1.2.getD i false && p.1.1.1.2.getD j false &&
                !(p.1.1.1.1.1.doubledValAt p.1.1.1.1.2 i == p.1.1.2 + 1) &&
                !(p.1.1.1.1.1.doubledValAt p.1.1.1.1.2 j == p.1.1.2 + 1) then
              [(i, j)]
            else []).find? fun ij =>
          (solveParityMatching (parityMatchingInst p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
            p.1.2 p.2 ij.1 ij.2)).isSome)
      encP (encOption (encPair encUnary encUnary)) := by
    apply ComputableInPolyTime.findWithInput hcand
    exact ComputableInPolyTime.optionIsSome
      (computableInPolyTime_solveParityMatching.comp computableInPolyTime_parityMatchingInst)
  have hbody : ComputableInPolyTime
      (fun q : (((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        match solveParityMatching (parityMatchingInst q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2
            q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2) with
        | none => q.1.1.1.1.1.2
        | some pm =>
          recombineLightsOnSubset q.1.1.1.1.1.1 q.1.1.1.1.1.2
            (applyParityMatching q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 pm) q.1.1.1.1.2
            ((List.range q.1.1.1.1.1.1.numAgents).map
              (parityTarget q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2)))
      (encPair encP (encPair encUnary encUnary)) (encList encUnary) := by
    let encQ := encPair encP (encPair encUnary encUnary)
    have hp := ComputableInPolyTime.fst encP (encPair encUnary encUnary)
    have hij := ComputableInPolyTime.snd encP (encPair encUnary encUnary)
    have hsolve := computableInPolyTime_solveParityMatching.comp
      computableInPolyTime_parityMatchingInst
    have hsomeBody : ComputableInPolyTime
        (fun r : ((((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ×
            List ℕ =>
          recombineLightsOnSubset r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2
            (applyParityMatching r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2 r.1.1.1.1.1.2 r.2)
            r.1.1.1.1.1.2
            ((List.range r.1.1.1.1.1.1.1.numAgents).map
              (parityTarget r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2
                r.1.2.1 r.1.2.2)))
        (encPair encQ (encList encNat)) (encList encUnary) := by
      let encR := encPair encQ (encList encNat)
      have hq := ComputableInPolyTime.fst encQ (encList encNat)
      have hpm := ComputableInPolyTime.snd encQ (encList encNat)
      have hp' := hp.comp hq
      have hassignH := computableInPolyTime_applyParityMatching.comp ((hB.comp hp').prod hpm)
      have htargs : ComputableInPolyTime
          (fun r : ((((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) ×
              List ℕ =>
            (List.range r.1.1.1.1.1.1.1.numAgents).map
              (parityTarget r.1.1.1.1.1.1.1 r.1.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2
                r.1.2.1 r.1.2.2))
          encR (encList encNat) := by
        apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hn.comp hp'))
        have hr := ComputableInPolyTime.fst encR encUnary
        have hv := ComputableInPolyTime.snd encR encUnary
        have hp'' := hp'.comp hr
        exact computableInPolyTime_parityTarget.comp
          (((((((hA.comp hp'').prod (htwoX.comp hp'')).prod (hk0.comp hp'')).prod
            (hk1.comp hp'')).prod ((hij.comp hq).comp hr))).prod hv)
      exact computableInPolyTime_recombineLightsOnSubset.comp
        ((((hA.comp hp').prod hassignH).prod (hmask.comp hp')).prod htargs)
    have helim := ComputableInPolyTime.optionElimWithInput
      (body := fun (q : (((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ))
        (pm : List ℕ) =>
        recombineLightsOnSubset q.1.1.1.1.1.1 q.1.1.1.1.1.2
          (applyParityMatching q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 pm) q.1.1.1.1.2
          ((List.range q.1.1.1.1.1.1.numAgents).map
            (parityTarget q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2)))
      hsolve (hass.comp hp) hsomeBody
    convert helim using 1
    funext q; dsimp only [Function.comp_def]
    cases solveParityMatching _ <;> rfl
  have hmain := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : ((((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ)
      (ij : ℕ × ℕ) =>
      match solveParityMatching (parityMatchingInst p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2
          p.1.2 p.2 ij.1 ij.2) with
      | none => p.1.1.1.1.2
      | some pm =>
        recombineLightsOnSubset p.1.1.1.1.1 p.1.1.1.1.2
          (applyParityMatching p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 pm) p.1.1.1.2
          ((List.range p.1.1.1.1.1.numAgents).map
            (parityTarget p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.2 p.1.2 p.2 ij.1 ij.2)))
    hfind hass hbody
  have hite := hguard.ite hass hmain
  convert hite using 1
  funext p; unfold phase2bParityStep
  dsimp only [Function.comp_def]
  split_ifs
  · rfl
  · cases List.find? _ _ <;> rfl

end

end Papers.arxiv_2411_06924
