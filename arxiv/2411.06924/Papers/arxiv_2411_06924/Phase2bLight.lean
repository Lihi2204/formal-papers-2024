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

public import Papers.arxiv_2411_06924.Phase12aPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Count

/-!
# Executable Phase 2b Light-Creation Step and `maxHeavyRaw`

This module implements and certifies the achievability / `maxHeavy` helpers and the Phase 2b
light-creation BFS augmentation step (`main.tex:969, 1000`) of Kurt Mehlhorn, *"Maximizing Nash
Social Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"*
(`arXiv:2411.06924`).

## Main definitions

* `Papers.arxiv_2411_06924.isAchievableRaw` and `maxHeavyRaw`: executable achievability check
  and closed-form `I.maxHeavy twoW`.
* `Papers.arxiv_2411_06924.phase2bLightStep`: executable light-creation / BFS augmentation step.

## Main results

* `Papers.arxiv_2411_06924.maxHeavyRaw_eq` and `computableInPolyTime_maxHeavyRaw`.
* `Papers.arxiv_2411_06924.phase2bLightStep_spec`, `phase2bLightStep_entries_le`, and
  `computableInPolyTime_phase2bLightStep`.
-/

namespace Papers.arxiv_2411_06924

public section

open Turing.MultiTapeTM Cslib.GameTheory.FairDivision.Indivisible

/-! ### 1. Achievability check and closed-form `maxHeavyRaw` -/

/-- Executable check for whether `twoW` is achievable (`I.IsAchievableDoubled twoW`) under
`raw.heavyDoubled = 2 * raw.q + 1`: even values are always achievable, while odd values require
`raw.heavyDoubled ≤ twoW`. -/
def isAchievableRaw (raw : RawHalfIntInstance) (twoW : ℕ) : Bool :=
  !twoW.testBit 0 || decide (raw.heavyDoubled ≤ twoW)

/-- Closed-form maximum permissible heavy count for doubled value `twoW`: `⌊twoW / (2q + 1)⌋`
rounded down by at most `1` to match the parity of `twoW`. -/
def maxHeavyRaw (raw : RawHalfIntInstance) (twoW : ℕ) : ℕ :=
  let q0 := twoW / raw.heavyDoubled
  if q0.testBit 0 == twoW.testBit 0 then q0 else q0 - 1

theorem isAchievableRaw_iff {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) (twoW : ℕ) :
    isAchievableRaw raw twoW = true ↔ (raw.toHalfIntInstance hq).IsAchievableDoubled twoW := by
  rw [(raw.toHalfIntInstance hq).isAchievableDoubled_iff, raw.toHalfIntInstance_heavyDoubled hq]
  dsimp only [isAchievableRaw]
  have htb : twoW.testBit 0 = decide (twoW % 2 = 1) := by simp [Nat.testBit_zero]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, htb, decide_eq_false_iff_not]
  omega

theorem maxHeavyRaw_eq {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) {twoW : ℕ}
    (hach : (raw.toHalfIntInstance hq).IsAchievableDoubled twoW) :
    maxHeavyRaw raw twoW = (raw.toHalfIntInstance hq).maxHeavy twoW := by
  set I := raw.toHalfIntInstance hq
  have hhd_eq : I.heavyDoubled = raw.heavyDoubled := raw.toHalfIntInstance_heavyDoubled hq
  have hhd_pos : 0 < raw.heavyDoubled := by
    simp only [RawHalfIntInstance.heavyDoubled_eq_two_mul_add_one]; omega
  have hodd : raw.heavyDoubled % 2 = 1 := by
    simp only [RawHalfIntInstance.heavyDoubled_eq_two_mul_add_one]; omega
  have hspec := I.maxHeavy_spec hach
  set rStar := I.maxHeavy twoW
  have hr_le : raw.heavyDoubled * rStar ≤ twoW := hhd_eq ▸ hspec.1
  have hr_par : rStar % 2 = twoW % 2 := hspec.2.2.1
  have hr_max : ∀ r, raw.heavyDoubled * r ≤ twoW → r % 2 = twoW % 2 → r ≤ rStar := by
    intro r hle hpar
    refine hspec.2.2.2 r (hhd_eq.symm ▸ hle) ?_
    rw [hhd_eq]
    have hmul : (raw.heavyDoubled * r) % 2 = r % 2 := by
      rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    omega
  set q0 := twoW / raw.heavyDoubled
  have hq0_le : raw.heavyDoubled * q0 ≤ twoW := Nat.mul_div_le twoW raw.heavyDoubled
  have hr_le_q0 : rStar ≤ q0 := (Nat.le_div_iff_mul_le hhd_pos).2 (by rw [mul_comm]; exact hr_le)
  have htb (x : ℕ) : x.testBit 0 = decide (x % 2 = 1) := by simp [Nat.testBit_zero]
  dsimp only [maxHeavyRaw]
  change (if q0.testBit 0 == twoW.testBit 0 then q0 else q0 - 1) = rStar
  by_cases hpar : q0 % 2 = twoW % 2
  · have hcond : (q0.testBit 0 == twoW.testBit 0) = true := by
      rw [htb q0, htb twoW]; simp [hpar]
    simp only [hcond, ↓reduceIte]
    exact le_antisymm (hr_max q0 hq0_le hpar) hr_le_q0
  · have hcond : (q0.testBit 0 == twoW.testBit 0) = false := by
      rw [htb q0, htb twoW]
      by_cases h1 : q0 % 2 = 1 <;> by_cases h2 : twoW % 2 = 1 <;> simp [h1, h2] <;> omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hlt : rStar < q0 := lt_of_le_of_ne hr_le_q0 (fun h => hpar (h ▸ hr_par))
    have hq0_sub_le : raw.heavyDoubled * (q0 - 1) ≤ twoW :=
      le_trans (Nat.mul_le_mul_left _ (Nat.sub_le q0 1)) hq0_le
    have hq0_sub_par : (q0 - 1) % 2 = twoW % 2 := by omega
    exact le_antisymm (hr_max (q0 - 1) hq0_sub_le hq0_sub_par) (by omega)

theorem computableInPolyTime_isAchievableRaw :
    ComputableInPolyTime (fun p : RawHalfIntInstance × ℕ => isAchievableRaw p.1 p.2)
      (encPair encRawHalfIntInstance encNat) encBool := by
  unfold isAchievableRaw
  let encP := encPair encRawHalfIntInstance encNat
  have hraw : ComputableInPolyTime (fun p : RawHalfIntInstance × ℕ => p.1) encP
      encRawHalfIntInstance := ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (fun p : RawHalfIntInstance × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd _ _
  have hbit := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.binary_testBit hw (ComputableInPolyTime.const 0))
  have hle := ComputableInPolyTime.binary_le' (computableInPolyTime_rawHeavyDoubled.comp hraw) hw
  exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    fun b : Bool × Bool => b.1 || b.2).comp (hbit.prod hle)

theorem computableInPolyTime_maxHeavyRaw :
    ComputableInPolyTime (fun p : RawHalfIntInstance × ℕ => maxHeavyRaw p.1 p.2)
      (encPair encRawHalfIntInstance encNat) encNat := by
  unfold maxHeavyRaw
  let encP := encPair encRawHalfIntInstance encNat
  have hraw : ComputableInPolyTime (fun p : RawHalfIntInstance × ℕ => p.1) encP
      encRawHalfIntInstance := ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (fun p : RawHalfIntInstance × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd _ _
  have hhd := computableInPolyTime_rawHeavyDoubled.comp hraw
  have hq0 : ComputableInPolyTime
      (fun p : RawHalfIntInstance × ℕ => p.2 / p.1.heavyDoubled) encP encNat :=
    ComputableInPolyTime.binary_div.comp (hw.prod hhd)
  have hb1 := ComputableInPolyTime.binary_testBit hq0 (ComputableInPolyTime.const 0)
  have hb2 := ComputableInPolyTime.binary_testBit hw (ComputableInPolyTime.const 0)
  have hcond := (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) fun b : Bool × Bool => b.1 == b.2).comp (hb1.prod hb2)
  have hsub := ComputableInPolyTime.binary_sub' hq0 (ComputableInPolyTime.const 1)
  exact hcond.ite hq0 hsub

/-! ### 2. Phase 2b light-creation BFS augmentation step (`phase2bLightStep`) -/

/-- Executable Phase 2b light-creation step (`main.tex:969, 1000`): searches for an alternating
path inside `smallMask` from `A_1` to `A_0` or `{t ∈ A_{1/2} | q < ldeg t}`, augments along it,
and recombines light goods on `smallMask`. -/
def phase2bLightStep (raw : RawHalfIntInstance) (assign : List ℕ) (smallMask : List Bool)
    (twoX : ℕ) : List ℕ :=
  let n := raw.numAgents
  let sources := (List.range n).map fun v =>
    smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2)
  let parent := bfsParent raw assign smallMask sources
  let tOpt := (List.range n).find? fun v =>
    smallMask.getD v false && (parent.getD v none).isSome &&
      ((raw.doubledValAt assign v == twoX) ||
        ((raw.doubledValAt assign v == twoX + 1) && decide (raw.q < raw.ldegAt assign v)))
  match tOpt with
  | none => assign
  | some t =>
    let assignH := bfsAugment raw assign parent t
    let s := ((List.range n).find? fun v =>
      raw.hdegAt assignH v + 1 == raw.hdegAt assign v).getD 0
    let targets := (List.range n).map fun v =>
      if v == s then twoX + 1
      else if v == t then
        if raw.doubledValAt assign t == twoX then twoX + 1 else twoX + 2
      else raw.doubledValAt assign v
    recombineLightsOnSubset raw assign assignH smallMask targets

/-- Size invariant for `phase2bLightStep`: preserves length `raw.heavyTable.length` and upper
bound `B` on all entries whenever `raw.numAgents ≤ B`. -/
theorem phase2bLightStep_entries_le (raw : RawHalfIntInstance) (assign : List ℕ)
    (smallMask : List Bool) (twoX B : ℕ)
    (hnB : raw.numAgents ≤ B) (hlen : assign.length = raw.heavyTable.length)
    (hmem : ∀ x ∈ assign, x ≤ B) :
    (phase2bLightStep raw assign smallMask twoX).length = raw.heavyTable.length ∧
    ∀ x ∈ phase2bLightStep raw assign smallMask twoX, x ≤ B := by
  dsimp only [phase2bLightStep]
  set sources := (List.range raw.numAgents).map fun v =>
    smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2)
  set parent := bfsParent raw assign smallMask sources
  cases hf : List.find? _ _ with
  | none => exact ⟨hlen, hmem⟩
  | some t =>
    have ht_lt : t < raw.numAgents := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    have haug := bfsAugment_entries_le raw assign parent t B hlen (by omega) hmem
    exact recombineLightsOnSubset_entries_le raw assign _ smallMask _ B hnB hmem haug.2

/-- **Correctness of `phase2bLightStep`**: when `assign` encodes a small-bundle candidate `A`
whose `A_1` bundles are all heavy-only (`0 < twoX`), `phase2bLightStep` produces a valid
assignment `assign'` encoding a small-bundle candidate `A'` such that either `I.IsNSWOptimal A`
(with `assign' = assign`), or `halfCount A' = halfCount A + 2`, or `halfCount A' = halfCount A`
and `A'` contains a light-containing `k₁ ∈ A_1 ∩ N_s`. -/
theorem phase2bLightStep_spec {raw : RawHalfIntInstance} (hq : 1 ≤ raw.q) (hn : 0 < raw.numAgents)
    {H : HeavyAlloc (raw.toHalfIntInstance hq)}
    {B : BundleAllocation raw.numAgents raw.heavyTable.length}
    (hH : H.IsLexMin) (hB : (raw.toHalfIntInstance hq).IsGreedyLightExt H B hn)
    {assign : List ℕ} (hv : raw.IsValidAssign assign)
    (hA : (raw.toHalfIntInstance hq).IsSmallBundleCandidate B hn (raw.toBundleAllocation hn assign))
    (htwoX : 0 < (raw.toHalfIntInstance hq).minDoubledVal B hn)
    {smallMask : List Bool}
    (hmask : ∀ v : Fin raw.numAgents,
      v ∈ (raw.toHalfIntInstance hq).smallAgents B hn ↔ smallMask.getD v.1 false = true)
    (hho : ∀ v ∈ (raw.toHalfIntInstance hq).smallAgents B hn,
      (raw.toHalfIntInstance hq).doubledVal (raw.toBundleAllocation hn assign) v =
        (raw.toHalfIntInstance hq).minDoubledVal B hn + 2 →
      (raw.toHalfIntInstance hq).ldeg (raw.toBundleAllocation hn assign) v = 0) :
    let I := raw.toHalfIntInstance hq
    let A := raw.toBundleAllocation hn assign
    let twoX := I.minDoubledVal B hn
    let assign' := phase2bLightStep raw assign smallMask twoX
    let A' := raw.toBundleAllocation hn assign'
    raw.IsValidAssign assign' ∧
    I.IsSmallBundleCandidate B hn A' ∧
    ((I.IsNSWOptimal A ∧ assign' = assign) ∨
      I.halfCount B hn A' = I.halfCount B hn A + 2 ∨
      (I.halfCount B hn A' = I.halfCount B hn A ∧
        ∃ k₁ ∈ I.smallAgents B hn, I.doubledVal A' k₁ = twoX + 2 ∧ 0 < I.ldeg A' k₁)) := by
  let I := raw.toHalfIntInstance hq
  let A := raw.toBundleAllocation hn assign
  let twoX := I.minDoubledVal B hn
  let S := I.smallAgents B hn
  let n := raw.numAgents
  let m := raw.heavyTable.length
  let sources := (List.range n).map fun v =>
    smallMask.getD v false && (raw.doubledValAt assign v == twoX + 2)
  let parent := bfsParent raw assign smallMask sources
  let pred : ℕ → Bool := fun v =>
    smallMask.getD v false && (parent.getD v none).isSome &&
      ((raw.doubledValAt assign v == twoX) ||
        ((raw.doubledValAt assign v == twoX + 1) && decide (raw.q < raw.ldegAt assign v)))
  have hdv_eq (v : Fin n) : I.doubledVal A v = raw.doubledValAt assign v.1 :=
    raw.toBundleAllocation_doubledVal hq (hn := hn) hv v
  have hld_eq (v : Fin n) : I.ldeg A v = raw.ldegAt assign v.1 :=
    raw.toBundleAllocation_ldeg hq (hn := hn) hv v
  have hhd_eq (v : Fin n) : I.hdeg A v = raw.hdegAt assign v.1 :=
    raw.toBundleAllocation_hdeg hq (hn := hn) hv v
  have hhd_val : I.heavyDoubled = raw.heavyDoubled := raw.toHalfIntInstance_heavyDoubled hq
  have hq_eq : I.q = raw.q := by
    have h1 := hhd_val
    simp only [HalfIntInstance.heavyDoubled_eq_two_mul_add_one,
      RawHalfIntInstance.heavyDoubled_eq_two_mul_add_one] at h1
    omega
  dsimp only [phase2bLightStep]
  change let assign' := match (List.range n).find? pred with
    | none => assign
    | some t =>
      let assignH := bfsAugment raw assign parent t
      let s := ((List.range n).find? fun v =>
        raw.hdegAt assignH v + 1 == raw.hdegAt assign v).getD 0
      let targets := (List.range n).map fun v =>
        if v == s then twoX + 1
        else if v == t then
          if raw.doubledValAt assign t == twoX then twoX + 1 else twoX + 2
        else raw.doubledValAt assign v
      recombineLightsOnSubset raw assign assignH smallMask targets
    raw.IsValidAssign assign' ∧
      I.IsSmallBundleCandidate B hn (raw.toBundleAllocation hn assign') ∧ _
  cases hfind : (List.range n).find? pred with
  | none =>
    refine ⟨hv, hA, Or.inl ⟨?_, rfl⟩⟩
    by_contra hsub
    obtain ⟨i, hiS, j, hjS, hi2, hreach, hj_case⟩ :=
      lemma_create_x_plus_one_light_candidate hH hB hA htwoX hho hsub
    have hreach' : (raw.toHeavyAlloc hq hv).ReachableIn S i j := by
      rwa [raw.toHeavyAlloc_eq_ofBundle hq hv]
    have hi_src : sources.getD i.1 false = true := by
      dsimp only [sources]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.2),
        List.getElem_map, List.getElem_range]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨(hmask i).1 hiS, (hdv_eq i).symm.trans hi2⟩
    have hj_some := bfsParent_isSome_of_reachableIn hq hv smallMask sources S hmask hi_src hreach'
    have hj_pred : pred j.1 = true := by
      dsimp only [pred]
      rw [(hmask j).1 hjS, hj_some]
      simp only [Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases hj_case with hj0 | ⟨hj1, hjld⟩
      · exact Or.inl ((hdv_eq j).symm.trans hj0)
      · exact Or.inr ⟨(hdv_eq j).symm.trans hj1, (hq_eq ▸ (hld_eq j).symm ▸ hjld)⟩
    have hno := List.find?_eq_none.1 hfind j.1 (List.mem_range.2 j.2)
    rw [hj_pred] at hno; exact hno rfl
  | some t =>
    have ht_lt : t < n := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    have ht_pred : pred t = true := List.find?_some hfind
    dsimp only [pred] at ht_pred
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht_pred
    obtain ⟨⟨ht_mask, ht_some⟩, ht_case⟩ := ht_pred
    have ht_not_src : sources.getD t false = false := by
      dsimp only [sources]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact ht_lt),
        List.getElem_map, List.getElem_range]
      have hne : raw.doubledValAt assign t ≠ twoX + 2 := by
        rcases ht_case with h0 | ⟨h1, _⟩ <;> omega
      simp [hne]
    obtain ⟨hvH, hH_light, hH_out, s0, hs0_lt, hs0_ne, hs0_src, hs0_mask, hs0_deg, ht_deg,
      hoth_deg⟩ := bfsAugment_spec hv smallMask sources ht_lt ht_not_src ht_some
    set assignH := bfsAugment raw assign parent t
    have hs0_dv : raw.doubledValAt assign s0 = twoX + 2 := by
      dsimp only [sources] at hs0_src
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hs0_lt),
        List.getElem_map, List.getElem_range] at hs0_src
      simp only [Bool.and_eq_true, beq_iff_eq] at hs0_src
      exact hs0_src.2
    -- Identify `s = s0`!
    have hs_eq : ((List.range n).find? fun v =>
        raw.hdegAt assignH v + 1 == raw.hdegAt assign v).getD 0 = s0 := by
      cases hsf : (List.range n).find? fun v =>
          raw.hdegAt assignH v + 1 == raw.hdegAt assign v with
      | none =>
        have hno := List.find?_eq_none.1 hsf s0 (List.mem_range.2 hs0_lt)
        simp only [beq_iff_eq] at hno; exact absurd hs0_deg hno
      | some s' =>
        have hs'_lt : s' < n := List.mem_range.1 (List.mem_of_find?_eq_some hsf)
        have hs'_deg : raw.hdegAt assignH s' + 1 = raw.hdegAt assign s' := by
          simpa using List.find?_some hsf
        change s' = s0
        by_contra hne
        by_cases hst : s' = t
        · subst hst; omega
        · have := hoth_deg s' hs'_lt hne hst; omega
    -- Rewrite `s` to `s0`, define `targets`, and check `recombineLightsOnSubset_spec`!
    set targets := (List.range n).map fun v =>
      if v == s0 then twoX + 1
      else if v == t then
        if raw.doubledValAt assign t == twoX then twoX + 1 else twoX + 2
      else raw.doubledValAt assign v
    have htarg_get (v : ℕ) (hv_lt : v < n) :
        targets.getD v 0 =
          if v = s0 then twoX + 1
          else if v = t then
            if raw.doubledValAt assign t = twoX then twoX + 1 else twoX + 2
          else raw.doubledValAt assign v := by
      dsimp only [targets]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hv_lt),
        List.getElem_map, List.getElem_range]
      simp only [beq_iff_eq]
    have hs0_ld0 : raw.ldegAt assign s0 = 0 := by
      have h1 := hho ⟨s0, hs0_lt⟩ ((hmask ⟨s0, hs0_lt⟩).2 hs0_mask)
        ((hdv_eq ⟨s0, hs0_lt⟩).trans hs0_dv)
      exact (hld_eq ⟨s0, hs0_lt⟩).symm.trans h1
    have ht_ld_ge : raw.q ≤ raw.ldegAt assign t := by
      rcases ht_case with ht0 | ⟨_, hld⟩
      · have hs_dv : raw.doubledValAt assign s0 =
            raw.heavyDoubled * raw.hdegAt assign s0 + 2 * raw.ldegAt assign s0 := rfl
        have ht_dv : raw.doubledValAt assign t =
            raw.heavyDoubled * raw.hdegAt assign t + 2 * raw.ldegAt assign t := rfl
        have hlt : raw.hdegAt assign t < raw.hdegAt assign s0 := by
          by_contra hge
          have hmul := Nat.mul_le_mul_left raw.heavyDoubled
            (show raw.hdegAt assign s0 ≤ raw.hdegAt assign t by omega)
          omega
        have hmul := Nat.mul_le_mul_left raw.heavyDoubled
          (show raw.hdegAt assign t + 1 ≤ raw.hdegAt assign s0 by omega)
        rw [mul_add, mul_one] at hmul
        have hhd_def : raw.heavyDoubled = 2 * raw.q + 1 := rfl
        omega
      · omega
    -- `hH_inS` from `hH_out` and `hvH` (same counting bijection as in `EasyAndLight.lean`).
    have hH_inS : ∀ g < m, raw.isHeavyGoodAt g = true →
        smallMask.getD (assign.getD g n) false = smallMask.getD (assignH.getD g n) false := by
      -- Every good outside `S` stays unchanged, and total heavy goods in `S` is preserved since
      -- `s0, t ∈ S` and `hdegAt` sums to the same total on `S`!
      have hsum_out : ∀ g < m, smallMask.getD (assign.getD g n) false = false →
          assignH.getD g n = assign.getD g n := hH_out
      have hcard_eq : ((Finset.range m).filter fun g =>
          raw.isHeavyGoodAt g = true ∧ smallMask.getD (assignH.getD g n) false = false).card =
          ((Finset.range m).filter fun g =>
          raw.isHeavyGoodAt g = true ∧ smallMask.getD (assign.getD g n) false = false).card := by
        have hsum_h (l : List ℕ) (hl : raw.IsValidAssign l) :
            ∑ v ∈ (Finset.range n).filter (fun v => smallMask.getD v false = false),
              raw.hdegAt l v =
            ((Finset.range m).filter fun g =>
              raw.isHeavyGoodAt g = true ∧ smallMask.getD (l.getD g n) false = false).card := by
          have h1 (a : ℕ) : raw.hdegAt l a =
              ((Finset.range m).filter fun g =>
                raw.isHeavyGoodAt g = true ∧ l.getD g n = a).card := by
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
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
            exact ⟨fun ⟨a, ⟨_, ha⟩, hgm, hhg, heq⟩ => ⟨hgm, hhg, heq.symm ▸ ha⟩,
              fun ⟨hgm, hhg, hS⟩ => ⟨l.getD g n, ⟨hl.2.1 g hgm, hS⟩, hgm, hhg, rfl⟩⟩
          · intro a _ b _ hab
            exact Finset.disjoint_left.2 fun g h1 h2 =>
              hab ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2)
        rw [← hsum_h assignH hvH, ← hsum_h assign hv]
        refine Finset.sum_congr rfl fun v hv' => ?_
        obtain ⟨hv_lt, hv_out⟩ := Finset.mem_filter.1 hv'
        have hvs : v ≠ s0 := by
          intro h; subst h; rw [hs0_mask] at hv_out; exact Bool.false_ne_true hv_out.symm
        have hvt : v ≠ t := by
          intro h; subst h; rw [ht_mask] at hv_out; exact Bool.false_ne_true hv_out.symm
        exact hoth_deg v (Finset.mem_range.1 hv_lt) hvs hvt
      have hsub : (Finset.range m).filter (fun g =>
            raw.isHeavyGoodAt g = true ∧ smallMask.getD (assign.getD g n) false = false) ⊆
          (Finset.range m).filter (fun g =>
            raw.isHeavyGoodAt g = true ∧ smallMask.getD (assignH.getD g n) false = false) := by
        intro g hg
        obtain ⟨hgm, hhg, hout⟩ := Finset.mem_filter.1 hg
        exact Finset.mem_filter.2 ⟨hgm, hhg, by
          rw [hsum_out g (Finset.mem_range.1 hgm) hout]; exact hout⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)
      intro g hgm hhg
      cases h1 : smallMask.getD (assign.getD g n) false
      · rw [hsum_out g hgm h1, h1]
      · cases h2 : smallMask.getD (assignH.getD g n) false
        · exfalso
          have hmem : g ∈ (Finset.range m).filter fun g =>
              raw.isHeavyGoodAt g = true ∧ smallMask.getD (assignH.getD g n) false = false :=
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hgm, hhg, h2⟩
          rw [← heq] at hmem
          have h3 := (Finset.mem_filter.1 hmem).2.2
          rw [h1] at h3; exact Bool.false_ne_true h3.symm
        · rfl
    set Sraw := (Finset.range n).filter fun a => smallMask.getD a false = true
    have hs0_in : s0 ∈ Sraw := Finset.mem_filter.2 ⟨Finset.mem_range.2 hs0_lt, hs0_mask⟩
    have ht_in : t ∈ Sraw := Finset.mem_filter.2 ⟨Finset.mem_range.2 ht_lt, ht_mask⟩
    have ht_sum : ∑ a ∈ Sraw, targets.getD a 0 = ∑ a ∈ Sraw, raw.doubledValAt assign a := by
      have ht_er : t ∈ Sraw.erase s0 := Finset.mem_erase.2 ⟨hs0_ne.symm, ht_in⟩
      have hexp (f : ℕ → ℕ) :
          ∑ a ∈ Sraw, f a = f s0 + f t + ∑ a ∈ (Sraw.erase s0).erase t, f a := by
        rw [← Finset.add_sum_erase Sraw f hs0_in, ← Finset.add_sum_erase (Sraw.erase s0) f ht_er]
        omega
      rw [hexp (fun a => targets.getD a 0), hexp (fun a => raw.doubledValAt assign a)]
      have hrest : ∑ a ∈ (Sraw.erase s0).erase t, targets.getD a 0 =
          ∑ a ∈ (Sraw.erase s0).erase t, raw.doubledValAt assign a :=
        Finset.sum_congr rfl fun a ha => by
          have hat : a ≠ t := (Finset.mem_erase.1 ha).1
          have has : a ≠ s0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
          have ha_lt : a < n :=
            Finset.mem_range.1 (Finset.mem_filter.1
              (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).2).1
          rw [htarg_get a ha_lt]; simp only [has, hat, ↓reduceIte]
      rw [hrest, htarg_get s0 hs0_lt, htarg_get t ht_lt]
      simp only [↓reduceIte, hs0_ne.symm]
      rcases ht_case with ht0 | ⟨ht1, _⟩
      · simp only [ht0, ↓reduceIte]; omega
      · have hne : raw.doubledValAt assign t ≠ twoX := by omega
        simp only [hne, ↓reduceIte]; omega
    have ht_feas : ∀ a < n, smallMask.getD a false = true →
        raw.heavyDoubled * raw.hdegAt assignH a ≤ targets.getD a 0 ∧
        (targets.getD a 0 - raw.heavyDoubled * raw.hdegAt assignH a) % 2 = 0 := by
      intro a ha _
      rw [htarg_get a ha]
      have hhd_def : raw.heavyDoubled = 2 * raw.q + 1 := rfl
      by_cases has : a = s0
      · subst has; simp only [↓reduceIte]
        have h1 : raw.doubledValAt assign a =
            raw.heavyDoubled * raw.hdegAt assign a + 2 * raw.ldegAt assign a := rfl
        have h2 : raw.heavyDoubled * raw.hdegAt assignH a + raw.heavyDoubled =
            raw.heavyDoubled * raw.hdegAt assign a := by
          rw [← hs0_deg, mul_add, mul_one]
        omega
      · by_cases hat : a = t
        · subst hat; simp only [has, ↓reduceIte]
          have h1 : raw.doubledValAt assign a =
              raw.heavyDoubled * raw.hdegAt assign a + 2 * raw.ldegAt assign a := rfl
          have h2 : raw.heavyDoubled * raw.hdegAt assignH a =
              raw.heavyDoubled * raw.hdegAt assign a + raw.heavyDoubled := by
            rw [ht_deg, mul_add, mul_one]
          rcases ht_case with ht0 | ⟨ht1, hld⟩
          · simp only [ht0, ↓reduceIte]; omega
          · have hne : raw.doubledValAt assign a ≠ twoX := by omega
            simp only [hne, ↓reduceIte]; omega
        · simp only [has, hat, ↓reduceIte, hoth_deg a ha has hat]
          have h1 : raw.doubledValAt assign a =
              raw.heavyDoubled * raw.hdegAt assign a + 2 * raw.ldegAt assign a := rfl
          omega
    obtain ⟨hvRes, hRes_H, hRes_out, hRes_in, hRes_dv⟩ :=
      recombineLightsOnSubset_spec hv hvH smallMask targets hH_inS
        (fun g hg _ hout => hH_out g hg hout) ht_sum ht_feas
    -- Bridge `assign'` (after rewriting `hs_eq`) to `recombineLightsOnSubset ... targets`!
    dsimp only
    have hassign'_eq : recombineLightsOnSubset raw assign
        (bfsAugment raw assign
          (bfsParent raw assign smallMask
            ((List.range raw.numAgents).map fun v =>
              smallMask.getD v false &&
                (raw.doubledValAt assign v == (raw.toHalfIntInstance hq).minDoubledVal B hn + 2)))
          t)
        smallMask
        ((List.range raw.numAgents).map fun v =>
          if v == ((List.range raw.numAgents).find? fun v =>
              raw.hdegAt (bfsAugment raw assign
                (bfsParent raw assign smallMask
                  ((List.range raw.numAgents).map fun v =>
                    smallMask.getD v false &&
                      (raw.doubledValAt assign v ==
                        (raw.toHalfIntInstance hq).minDoubledVal B hn + 2)))
                t) v + 1 == raw.hdegAt assign v).getD 0 then
            (raw.toHalfIntInstance hq).minDoubledVal B hn + 1
          else if v == t then
            if raw.doubledValAt assign t == (raw.toHalfIntInstance hq).minDoubledVal B hn then
              (raw.toHalfIntInstance hq).minDoubledVal B hn + 1
            else (raw.toHalfIntInstance hq).minDoubledVal B hn + 2
          else raw.doubledValAt assign v) =
        recombineLightsOnSubset raw assign assignH smallMask targets := by
      change recombineLightsOnSubset raw assign assignH smallMask
        ((List.range n).map fun v =>
          if v == ((List.range n).find? fun v =>
              raw.hdegAt assignH v + 1 == raw.hdegAt assign v).getD 0 then twoX + 1
          else if v == t then
            if raw.doubledValAt assign t == twoX then twoX + 1 else twoX + 2
          else raw.doubledValAt assign v) =
        recombineLightsOnSubset raw assign assignH smallMask targets
      rw [hs_eq]
    rw [hassign'_eq]
    set res := recombineLightsOnSubset raw assign assignH smallMask targets
    set A' := raw.toBundleAllocation hn res
    have hA'_dv (v : Fin n) (hvS : v ∈ S) : I.doubledVal A' v = targets.getD v.1 0 := by
      rw [raw.toBundleAllocation_doubledVal hq hvRes v]
      exact hRes_dv v.1 v.2 ((hmask v).1 hvS)
    have hA'_cand : I.IsSmallBundleCandidate B hn A' := by
      refine ⟨raw.toBundleAllocation_isHeavyRespecting hq hvRes, fun v hvL => ?_, fun v hvS => ?_⟩
      · have hv_out : smallMask.getD v.1 false = false := by
          have hnot : v ∉ S := by
            have hgt := I.mem_largeAgents.1 hvL
            rw [I.mem_smallAgents]; omega
          exact Bool.eq_false_iff.2 fun h => hnot ((hmask v).2 h)
        rw [← hA.2.1 v hvL]
        ext g
        have hown_iff (l : List ℕ) (hl : raw.IsValidAssign l) :
            g ∈ (raw.toBundleAllocation hn l).bundle v ↔ l.getD g.1 n = v.1 := by
          have h1 := raw.toBundleAllocation_mem_iff hn hl v g
          exact h1
        rw [hown_iff res hvRes, hown_iff assign hv]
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
        by_cases hvs : v.1 = s0
        · simp only [hvs, ↓reduceIte]; omega
        · by_cases hvt : v.1 = t
          · simp only [hvs, ↓reduceIte]; simp only [hvt, ↓reduceIte]; split_ifs <;> omega
          · simp only [hvs, hvt, ↓reduceIte, ← hdv_eq v]; exact hA.2.2 v hvS
    refine ⟨hvRes, hA'_cand, Or.inr ?_⟩
    set s0f : Fin n := ⟨s0, hs0_lt⟩
    set tf : Fin n := ⟨t, ht_lt⟩
    have hs0fS : s0f ∈ S := (hmask s0f).2 hs0_mask
    have htfS : tf ∈ S := (hmask tf).2 ht_mask
    rcases ht_case with ht0 | ⟨ht1, hld⟩
    · left
      have hset : S.filter (fun v => I.doubledVal A' v = twoX + 1) =
          insert s0f (insert tf (S.filter fun v => I.doubledVal A v = twoX + 1)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hvS, hvd⟩
          rw [hA'_dv v hvS, htarg_get v.1 v.2] at hvd
          by_cases hvs : v.1 = s0
          · exact Or.inl (Fin.ext hvs)
          · by_cases hvt : v.1 = t
            · exact Or.inr (Or.inl (Fin.ext hvt))
            · simp only [hvs, hvt, ↓reduceIte] at hvd
              exact Or.inr (Or.inr ⟨hvS, (hdv_eq v).trans hvd⟩)
        · rintro (rfl | rfl | ⟨hvS, hvd⟩)
          · exact ⟨hs0fS, by rw [hA'_dv s0f hs0fS, htarg_get s0 hs0_lt]; simp⟩
          · exact ⟨htfS, by rw [hA'_dv tf htfS, htarg_get t ht_lt]; simp [hs0_ne.symm, ht0]⟩
          · have hvs : v.1 ≠ s0 := fun h => by
              have := (hdv_eq v).symm.trans hvd; rw [h, hs0_dv] at this; omega
            have hvt : v.1 ≠ t := fun h => by
              have := (hdv_eq v).symm.trans hvd; rw [h, ht0] at this; omega
            exact ⟨hvS, by rw [hA'_dv v hvS, htarg_get v.1 v.2]; simp [hvs, hvt, ← hdv_eq v, hvd]⟩
      have hs_not : s0f ∉ insert tf (S.filter fun v => I.doubledVal A v = twoX + 1) := by
        simp only [Finset.mem_insert, Finset.mem_filter]
        rintro (h | ⟨_, hvd⟩)
        · exact hs0_ne (congrArg Fin.val h)
        · have := (hdv_eq s0f).symm.trans hvd; change raw.doubledValAt assign s0 = _ at this; omega
      have ht_not : tf ∉ S.filter fun v => I.doubledVal A v = twoX + 1 := by
        simp only [Finset.mem_filter]
        rintro ⟨_, hvd⟩
        have := (hdv_eq tf).symm.trans hvd; change raw.doubledValAt assign t = _ at this; omega
      change (S.filter fun v => I.doubledVal A' v = twoX + 1).card =
        (S.filter fun v => I.doubledVal A v = twoX + 1).card + 2
      rw [hset, Finset.card_insert_of_notMem hs_not, Finset.card_insert_of_notMem ht_not]
    · right
      have htne : raw.doubledValAt assign t ≠ twoX := by omega
      have hset : S.filter (fun v => I.doubledVal A' v = twoX + 1) =
          insert s0f ((S.filter fun v => I.doubledVal A v = twoX + 1).erase tf) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hvS, hvd⟩
          rw [hA'_dv v hvS, htarg_get v.1 v.2] at hvd
          by_cases hvs : v.1 = s0
          · exact Or.inl (Fin.ext hvs)
          · by_cases hvt : v.1 = t
            · simp only [hvs, ↓reduceIte] at hvd
              simp only [hvt, htne, ↓reduceIte] at hvd
              omega
            · simp only [hvs, hvt, ↓reduceIte] at hvd
              exact Or.inr ⟨fun h => hvt (congrArg Fin.val h), hvS, (hdv_eq v).trans hvd⟩
        · rintro (rfl | ⟨hvt, hvS, hvd⟩)
          · exact ⟨hs0fS, by rw [hA'_dv s0f hs0fS, htarg_get s0 hs0_lt]; simp⟩
          · have hvs : v.1 ≠ s0 := fun h => by
              have := (hdv_eq v).symm.trans hvd; rw [h, hs0_dv] at this; omega
            have hvt' : v.1 ≠ t := fun h => hvt (Fin.ext h)
            exact ⟨hvS, by rw [hA'_dv v hvS, htarg_get v.1 v.2]; simp [hvs, hvt', ← hdv_eq v, hvd]⟩
      have hs_not : s0f ∉ (S.filter fun v => I.doubledVal A v = twoX + 1).erase tf := by
        simp only [Finset.mem_erase, Finset.mem_filter]
        rintro ⟨_, _, hvd⟩
        have := (hdv_eq s0f).symm.trans hvd; change raw.doubledValAt assign s0 = _ at this; omega
      have ht_mem : tf ∈ S.filter fun v => I.doubledVal A v = twoX + 1 :=
        Finset.mem_filter.2 ⟨htfS, (hdv_eq tf).trans ht1⟩
      refine ⟨?_, tf, htfS, ?_, ?_⟩
      · change (S.filter fun v => I.doubledVal A' v = twoX + 1).card =
          (S.filter fun v => I.doubledVal A v = twoX + 1).card
        rw [hset, Finset.card_insert_of_notMem hs_not, Finset.card_erase_of_mem ht_mem]
        have : 0 < (S.filter fun v => I.doubledVal A v = twoX + 1).card :=
          Finset.card_pos.2 ⟨tf, ht_mem⟩
        omega
      · change I.doubledVal A' tf = twoX + 2
        rw [hA'_dv tf htfS, htarg_get t ht_lt]
        simp [hs0_ne.symm, htne]
      · have hdv_t : I.doubledVal A' tf = twoX + 2 := by
          rw [hA'_dv tf htfS, htarg_get t ht_lt]; simp [hs0_ne.symm, htne]
        have hhd_res : raw.hdegAt res t = raw.hdegAt assignH t := by
          simp only [RawHalfIntInstance.hdegAt_eq_countP]
          rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
          congr 1; refine List.filter_congr fun g hg => ?_
          have hgm : g < m := List.mem_range.1 hg
          cases h : raw.isHeavyGoodAt g
          · simp
          · simp only [Bool.true_and, hRes_H g hgm h]
        have h1 : I.doubledVal A' tf = I.heavyDoubled * I.hdeg A' tf + 2 * I.ldeg A' tf := rfl
        have h2 : I.doubledVal A tf = I.heavyDoubled * I.hdeg A tf + 2 * I.ldeg A tf := rfl
        have hhdA' : I.hdeg A' tf = I.hdeg A tf + 1 := by
          rw [raw.toBundleAllocation_hdeg hq hvRes tf, hhd_eq tf]
          exact hhd_res.trans ht_deg
        have hldA : I.ldeg A tf = raw.ldegAt assign t := hld_eq tf
        have hdvA : I.doubledVal A tf = twoX + 1 := (hdv_eq tf).trans ht1
        have hhd_def : I.heavyDoubled = 2 * raw.q + 1 := by rw [hhd_val]; rfl
        rw [hhdA', mul_add, mul_one, hdv_t] at h1
        rw [hdvA] at h2
        change 0 < I.ldeg A' tf
        omega

/-- **Native multitape Turing machine polynomial-time certificate** for `phase2bLightStep`. -/
theorem computableInPolyTime_phase2bLightStep :
    ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ =>
        phase2bLightStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRawHalfIntInstance (encList encUnary))
        (encList encBool)) encNat)
      (encList encUnary) := by
  let encA := encPair encRawHalfIntInstance (encList encUnary)
  let encB := encPair encA (encList encBool)
  let encP := encPair encB encNat
  have hB : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ => p.1) encP encB :=
    ComputableInPolyTime.fst _ _
  have hA : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ => p.1.1) encP encA :=
    (ComputableInPolyTime.fst _ _).comp hB
  have hraw : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ => p.1.1.1) encP
      encRawHalfIntInstance := (ComputableInPolyTime.fst _ _).comp hA
  have hass : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ => p.1.1.2) encP
      (encList encUnary) := (ComputableInPolyTime.snd _ _).comp hA
  have hmask : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ => p.1.2) encP
      (encList encBool) := (ComputableInPolyTime.snd _ _).comp hB
  have htwoX : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ => p.2) encP encNat :=
    ComputableInPolyTime.snd _ _
  have hn := computableInPolyTime_rawNumAgents.comp hraw
  have htwoX1 := ComputableInPolyTime.binary_add' htwoX (ComputableInPolyTime.const 1)
  have htwoX2 := ComputableInPolyTime.binary_add' htwoX (ComputableInPolyTime.const 2)
  have hsources : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ =>
        (List.range p.1.1.1.numAgents).map fun v =>
          p.1.2.getD v false && (p.1.1.1.doubledValAt p.1.1.2 v == p.2 + 2))
      encP (encList encBool) := by
    apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn)
    let encQ := encPair encP encUnary
    have hp := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have hb1 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hv)
    have hdv := computableInPolyTime_rawDoubledValAt.comp ((hA.comp hp).prod hv)
    have hb2 := hdv.beq (htwoX2.comp hp)
    exact (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
      fun b : Bool × Bool => b.1 && b.2).comp (hb1.prod hb2)
  have hparent : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ =>
        bfsParent p.1.1.1 p.1.1.2 p.1.2
          ((List.range p.1.1.1.numAgents).map fun v =>
            p.1.2.getD v false && (p.1.1.1.doubledValAt p.1.1.2 v == p.2 + 2)))
      encP (encList (encOption encUnary)) :=
    computableInPolyTime_bfsParent.comp ((hA.prod hmask).prod hsources)
  have htOpt : ComputableInPolyTime
      (fun p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ =>
        (List.range p.1.1.1.numAgents).find? fun v =>
          p.1.2.getD v false &&
            ((bfsParent p.1.1.1 p.1.1.2 p.1.2
              ((List.range p.1.1.1.numAgents).map fun v =>
                p.1.2.getD v false && (p.1.1.1.doubledValAt p.1.1.2 v == p.2 + 2))).getD v
              none).isSome &&
            ((p.1.1.1.doubledValAt p.1.1.2 v == p.2) ||
              ((p.1.1.1.doubledValAt p.1.1.2 v == p.2 + 1) &&
                decide (p.1.1.1.q < p.1.1.1.ldegAt p.1.1.2 v))))
      encP (encOption encUnary) := by
    apply ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp hn)
    let encQ := encPair encP encUnary
    have hp := ComputableInPolyTime.fst encP encUnary
    have hv := ComputableInPolyTime.snd encP encUnary
    have hb1 := (ComputableInPolyTime.listGetD (encA := encBool) false).comp
      ((hmask.comp hp).prod hv)
    have hb2 := ComputableInPolyTime.optionIsSome
      ((ComputableInPolyTime.listGetD (encA := encOption encUnary) none).comp
        ((hparent.comp hp).prod hv))
    have hdv := computableInPolyTime_rawDoubledValAt.comp ((hA.comp hp).prod hv)
    have hc0 := hdv.beq (htwoX.comp hp)
    have hc1 := hdv.beq (htwoX1.comp hp)
    have hld := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_rawLdegAt.comp ((hA.comp hp).prod hv))
    have hq := computableInPolyTime_rawQ.comp (hraw.comp hp)
    have hc2 := ComputableInPolyTime.binary_lt' hq hld
    have hand := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
      (encOut := encBool) fun b : Bool × Bool => b.1 && b.2
    have hor := ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
      (encOut := encBool) fun b : Bool × Bool => b.1 || b.2
    exact hand.comp ((hand.comp (hb1.prod hb2)).prod
      (hor.comp (hc0.prod (hand.comp (hc1.prod hc2)))))
  have hbody : ComputableInPolyTime
      (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ =>
        let p := q.1
        let t := q.2
        let parent := bfsParent p.1.1.1 p.1.1.2 p.1.2
          ((List.range p.1.1.1.numAgents).map fun v =>
            p.1.2.getD v false && (p.1.1.1.doubledValAt p.1.1.2 v == p.2 + 2))
        let assignH := bfsAugment p.1.1.1 p.1.1.2 parent t
        let s := ((List.range p.1.1.1.numAgents).find? fun v =>
          p.1.1.1.hdegAt assignH v + 1 == p.1.1.1.hdegAt p.1.1.2 v).getD 0
        let targets := (List.range p.1.1.1.numAgents).map fun v =>
          if v == s then p.2 + 1
          else if v == t then
            if p.1.1.1.doubledValAt p.1.1.2 t == p.2 then p.2 + 1 else p.2 + 2
          else p.1.1.1.doubledValAt p.1.1.2 v
        recombineLightsOnSubset p.1.1.1 p.1.1.2 assignH p.1.2 targets)
      (encPair encP encUnary) (encList encUnary) := by
    let encQ := encPair encP encUnary
    have hp := ComputableInPolyTime.fst encP encUnary
    have ht := ComputableInPolyTime.snd encP encUnary
    have hassH := computableInPolyTime_bfsAugment.comp
      (((hA.comp hp).prod (hparent.comp hp)).prod ht)
    have hsOpt : ComputableInPolyTime
        (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ =>
          (List.range q.1.1.1.1.numAgents).find? fun v =>
            q.1.1.1.1.hdegAt
              (bfsAugment q.1.1.1.1 q.1.1.1.2
                (bfsParent q.1.1.1.1 q.1.1.1.2 q.1.1.2
                  ((List.range q.1.1.1.1.numAgents).map fun v =>
                    q.1.1.2.getD v false && (q.1.1.1.1.doubledValAt q.1.1.1.2 v == q.1.2 + 2)))
                q.2) v + 1 == q.1.1.1.1.hdegAt q.1.1.1.2 v)
        encQ (encOption encUnary) := by
      apply ComputableInPolyTime.findWithInput (ComputableInPolyTime.range.comp (hn.comp hp))
      have hq := ComputableInPolyTime.fst encQ encUnary
      have hv := ComputableInPolyTime.snd encQ encUnary
      have hdH := computableInPolyTime_rawHdegAt.comp
        ((((hraw.comp hp).comp hq).prod (hassH.comp hq)).prod hv)
      have hdH1 := ComputableInPolyTime.unary_add.comp (hdH.prod (ComputableInPolyTime.const 1))
      have hdA := computableInPolyTime_rawHdegAt.comp (((hA.comp hp).comp hq).prod hv)
      exact ComputableInPolyTime.unary_beq hdH1 hdA
    have hs := (ComputableInPolyTime.optionGetD encUnary).comp
      (hsOpt.prod (ComputableInPolyTime.const 0))
    have htargs : ComputableInPolyTime
        (fun q : (((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) × ℕ =>
          let p := q.1
          let t := q.2
          let parent := bfsParent p.1.1.1 p.1.1.2 p.1.2
            ((List.range p.1.1.1.numAgents).map fun v =>
              p.1.2.getD v false && (p.1.1.1.doubledValAt p.1.1.2 v == p.2 + 2))
          let assignH := bfsAugment p.1.1.1 p.1.1.2 parent t
          let s := ((List.range p.1.1.1.numAgents).find? fun v =>
            p.1.1.1.hdegAt assignH v + 1 == p.1.1.1.hdegAt p.1.1.2 v).getD 0
          (List.range p.1.1.1.numAgents).map fun v =>
            if v == s then p.2 + 1
            else if v == t then
              if p.1.1.1.doubledValAt p.1.1.2 t == p.2 then p.2 + 1 else p.2 + 2
            else p.1.1.1.doubledValAt p.1.1.2 v)
        encQ (encList encNat) := by
      apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hn.comp hp))
      have hq := ComputableInPolyTime.fst encQ encUnary
      have hv := ComputableInPolyTime.snd encQ encUnary
      have hvs := ComputableInPolyTime.unary_beq hv (hs.comp hq)
      have hvt := ComputableInPolyTime.unary_beq hv (ht.comp hq)
      have hdvt := computableInPolyTime_rawDoubledValAt.comp
        (((hA.comp hp).comp hq).prod (ht.comp hq))
      have hdvv := computableInPolyTime_rawDoubledValAt.comp (((hA.comp hp).comp hq).prod hv)
      have ht0 := hdvt.beq ((htwoX.comp hp).comp hq)
      have hx1 := (htwoX1.comp hp).comp hq
      have hx2 := (htwoX2.comp hp).comp hq
      exact hvs.ite hx1 (hvt.ite (ht0.ite hx1 hx2) hdvv)
    exact computableInPolyTime_recombineLightsOnSubset.comp
      ((((hA.comp hp).prod hassH).prod (hmask.comp hp)).prod htargs)
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : ((RawHalfIntInstance × List ℕ) × List Bool) × ℕ) (t : ℕ) =>
      let parent := bfsParent p.1.1.1 p.1.1.2 p.1.2
        ((List.range p.1.1.1.numAgents).map fun v =>
          p.1.2.getD v false && (p.1.1.1.doubledValAt p.1.1.2 v == p.2 + 2))
      let assignH := bfsAugment p.1.1.1 p.1.1.2 parent t
      let s := ((List.range p.1.1.1.numAgents).find? fun v =>
        p.1.1.1.hdegAt assignH v + 1 == p.1.1.1.hdegAt p.1.1.2 v).getD 0
      let targets := (List.range p.1.1.1.numAgents).map fun v =>
        if v == s then p.2 + 1
        else if v == t then
          if p.1.1.1.doubledValAt p.1.1.2 t == p.2 then p.2 + 1 else p.2 + 2
        else p.1.1.1.doubledValAt p.1.1.2 v
      recombineLightsOnSubset p.1.1.1 p.1.1.2 assignH p.1.2 targets)
    htOpt hass hbody
  convert helim using 1
  funext p; unfold phase2bLightStep
  dsimp only [Function.comp_def]
  cases List.find? _ _ <;> rfl

end

end Papers.arxiv_2411_06924
