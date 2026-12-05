module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.UnitMongeStepAssignSpec

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Color-Slice Rank Attachment and Prefix-Sum Subgrid Bin-Packing

This module implements the load-balancing assignment stage of Section 3.3 (`main.tex:627-638`) of
Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications
to LIS* (`arXiv:2404.13486`):
- `wvec11`, `wvec13`: fixed-width 11-word and 13-word records carrying active-triple rank slices
  and assigned destination machines.
- `attach8ColorRanksProto`: attaches all 8 `rankLt` slice boundaries
  `(r0Lo, r0Hi, r1Lo, r1Hi, c0Lo, c0Hi, c1Lo, c1Hi)` in `sortedColorVec` tables `rowArr`/`colArr`
  via an 8-iteration `MPCProtocol.seqIter` loop of `fwSearchWVec`.
- `binPackAssignedProto`: marks the first triple of each contiguous `(I, J)` subgrid run via a
  1-round neighbor shift, computes per-triple weights via `fwPrefixScanExclNat`, and broadcasts
  one destination machine `dst(I, J) : Fin m` per subgrid via `fwSegmentedFillWVec`.
- `assignedSubgrid_load_lt`: proves via `subgrid_point_weight_le`, `sum_all_subgrid_points_le`,
  and `prefixBinPack_load_lt` (`C = 24 * b`) that every machine receives total weight `< 48 * b`.

## Main definitions

- `wvec11`, `wvec13`
- `attachRanksRounds`, `binPackRounds`, `assignSubgridsRounds`
- `attachRanksSpace`, `binPackSpace`, `assignSubgridsSpace`
- `attach8ColorRanksProto`, `binPackAssignedProto`, `unitMongeAssignSubgridsProto`

## Main results

- `attach8ColorRanks_correct_and_space`
- `binPackAssigned_correct_and_space`
- `unitMongeAssignSubgrids_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486


section AssignSubgridsProtocols

/-- Round count of `attach8ColorRanksProto`. -/
abbrev attachRanksRounds (csLen L : ℕ) : ℕ :=
  8 * colSortRounds csLen + 16 * L + 114

/-- Round count of `binPackAssignedProto`. -/
abbrev binPackRounds (L : ℕ) : ℕ :=
  4 * L + 19

/-- Total round count of `unitMongeAssignSubgridsProto`. -/
abbrev assignSubgridsRounds (csLen L : ℕ) : ℕ :=
  8 * colSortRounds csLen + 20 * L + 133

/-- Equational formula for `assignSubgridsRounds`. -/
theorem assignSubgridsRounds_eq (csLen L : ℕ) :
    assignSubgridsRounds csLen L = 8 * colSortRounds csLen + 20 * L + 133 := by rfl

/-- Space bound of `attach8ColorRanksProto`. -/
abbrev attachRanksSpace (B L b : ℕ) : ℕ :=
  16 * ((L + 1) * B + 2) + 120 * b + 16

/-- Space bound of `binPackAssignedProto`. -/
abbrev binPackSpace (B L b : ℕ) : ℕ :=
  16 * ((L + 1) * B + 2) + 80 * b + 16

/-- Total space bound of `unitMongeAssignSubgridsProto`. -/
abbrev assignSubgridsSpace (B L b : ℕ) : ℕ :=
  16 * ((L + 1) * B + 2) + 120 * b + 16

/-- Equational formula for `assignSubgridsSpace`. -/
theorem assignSubgridsSpace_eq (B L b : ℕ) :
    assignSubgridsSpace B L b = 16 * ((L + 1) * B + 2) + 120 * b + 16 := by rfl

/-- Single `rankLt` attachment step (`stepIdx ∈ 0..7`) for `attach8ColorRanksProto`. -/
def attachOneColorRankStep (b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c)
    (stepIdx : ℕ) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let Rsearch := colSortRounds cs.length + 2 * L + 10
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (_, rest) := unpackPair mem
    let (actW, colsW) := unpackPair rest
    let (rowArrW, colArrW) := unpackPair colsW
    let arrW := if stepIdx < 4 then rowArrW else colArrW
    let acts := decodeStream 7 (by omega) (WVec.ofList? 7) actW
    let qs := padToB b (WVec.zero w 3) (acts.map fun v ↦
      match v.toList with
      | [_, _, wq, wrLo, wrHi, wcLo, wcHi] =>
        let colW := if (stepIdx / 2) % 2 = 0 then wq else encodeNatWord w (wq.val + 1)
        let coordW :=
          if stepIdx < 4 then (if stepIdx % 2 = 0 then wrLo else wrHi)
          else (if stepIdx % 2 = 0 then wcLo else wcHi)
        wvec3 colW coordW (encodeNatWord w 0)
      | _ => WVec.zero w 3)
    packPair w (packPair w arrW (qs.flatMap WVec.toList)) mem
  let srch := (fwSearchWVec 3 (by omega) cs hcs1 B L b (2 * b) w).withSaved Rsearch
  let upd : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (ranksW, saved) := unpackPair mem
    let (accW, rest) := unpackPair saved
    let (actW, _) := unpackPair rest
    let len := (decodeStream 7 (by omega) (WVec.ofList? 7) actW).length
    packPair w (accW ++ ranksW.take len) rest
  prep.seq 1 (srch.seq (Rsearch + 2) upd)

/-- Attach all 8 `rankLt` slice bounds to `activeTripleList` (`WVec w 7` → `WVec w 11`) using
an 8-iteration `MPCProtocol.seqIter` of `attachOneColorRankStep`. -/
def attach8ColorRanksProto (b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let Rstep := colSortRounds cs.length + 2 * L + 14
  let initP : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    packPair w [] mem
  let loop := MPCProtocol.seqIter (attachOneColorRankStep b B L w cs hcs1) Rstep 8
  let finishP : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (accW, rest) := unpackPair mem
    let (actW, _) := unpackPair rest
    let acts := decodeStream 7 (by omega) (WVec.ofList? 7) actW
    let len := acts.length
    let z := encodeNatWord w 0
    (acts.zipIdx.flatMap fun p ↦
      match p.1.toList with
      | [wI, wJ, wq, _, _, _, _] =>
        let j := p.2
        (wvec11 wI wJ wq
          (accW.getD (0 * len + j) z) (accW.getD (1 * len + j) z)
          (accW.getD (2 * len + j) z) (accW.getD (3 * len + j) z)
          (accW.getD (4 * len + j) z) (accW.getD (5 * len + j) z)
          (accW.getD (6 * len + j) z) (accW.getD (7 * len + j) z)).toList
      | _ => [])
  initP.seq 1 (loop.seq (8 * Rstep) finishP)

/-- Prefix-sum subgrid bin-packing protocol: given `distArray b active11` (`WVec w 11`), marks
`isFirst` via a 1-round neighbor shift, scans triple weights via `fwPrefixScanExclNat`, broadcasts
`dst(I, J) = min (off / (24 * b)) (m - 1)` via `fwSegmentedFillWVec`, and emits `distArray b` of
`WVec w 13` records `(I, J, q, isFirst, dst, r0Lo..c1Hi)`. -/
def binPackAssignedProto (h b B L w : ℕ) (cs : List ℕ) (_hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let emitLast : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    let acts := decodeStream 11 (by omega) (WVec.ofList? 11) mem
    if hnext : u.val + 1 < m then
      match acts.getLast? with
      | some v => match v.toList with
        | wI :: wJ :: _ => [(⟨u.val + 1, hnext⟩, wvec2 wI wJ)]
        | _ => []
      | none => []
    else []
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let p2 := (routeWVecMap emitLast).withSaved 1
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (prevW, actW) := unpackPair mem
    let prevOpt : Option (Fin (2 ^ w) × Fin (2 ^ w)) :=
      match decodeStream 2 (by omega) (WVec.ofList? 2) prevW with
      | v :: _ => match v.toList with | [wI, wJ] => some (wI, wJ) | _ => none
      | [] => none
    let acts := decodeStream 11 (by omega) (WVec.ofList? 11) actW
    let keyOf : WVec w 11 → Fin (2 ^ w) × Fin (2 ^ w) := fun v ↦
      match v.toList with | wI :: wJ :: _ => (wI, wJ) | _ => (encodeNatWord w 0, encodeNatWord w 0)
    let tagged := markFirstRuns keyOf acts prevOpt
    let isFW := tagged.map fun p ↦ encodeNatWord w (if p.2 then 1 else 0)
    let ws := tagged.map fun p ↦
      match p.1.toList with
      | [_, _, _, r0L, r0H, r1L, r1H, c0L, c0H, c1L, c1H] =>
        let wv := (r0H.val - r0L.val) + (r1H.val - r1L.val) +
          (c0H.val - c0L.val) + (c1H.val - c1L.val) + (if p.2 then 2 * h else 0)
        encodeNatWord w wv
      | _ => encodeNatWord w 0
    packPair w ws (packPair w isFW actW)
  let p4 := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, rest) := unpackPair mem
    let (isFW, _) := unpackPair rest
    let scs := decodeStream 2 (by omega) (WVec.ofList? 2) scanW
    let offs := scs.map fun v ↦ match v.toList with | [_, off] => off.val | _ => 0
    let opts : List (Option (WVec w 1)) := (isFW.zip offs).map fun p ↦
      if p.1.val = 1 then
        some ⟨[encodeNatWord w (min (p.2 / (24 * b)) (m - 1))], rfl⟩
      else none
    packPair w (opts.flatMap (optWVecEnc w 1)) rest
  let p6 := (fwSegmentedFillWVec 1 m B L w).withSaved (2 * L + 4)
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (fillW, rest) := unpackPair mem
    let (isFW, actW) := unpackPair rest
    let filled := decodeStream 2 (by omega) (optWVecDec w 1) fillW
    let acts := decodeStream 11 (by omega) (WVec.ofList? 11) actW
    let dsts := filled.map fun o ↦
      match o with
      | some v => match v.toList with | [d] => d | _ => encodeNatWord w 0
      | none => encodeNatWord w 0
    ((acts.zip isFW).zip dsts).flatMap fun p ↦
      match p.1.1.toList with
      | [wI, wJ, wq, r0L, r0H, r1L, r1H, c0L, c0H, c1L, c1H] =>
        (wvec13 wI wJ wq p.1.2 p.2 r0L r0H r1L r1H c0L c0H c1L c1H).toList
      | _ => []
  p1.seq 1 <| p2.seq 3 <| p3.seq 1 <| p4.seq (2 * L + 6) <|
    p5.seq 1 <| p6.seq (2 * L + 6) p7

/-- Full subgrid rank-attachment and bin-packing assignment protocol. -/
def unitMongeAssignSubgridsProto (h b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  (attach8ColorRanksProto b B L w cs hcs1).seq (attachRanksRounds cs.length L)
    (binPackAssignedProto h b B L w cs hcs1)

/-- Block-size index equivalence `Fin ((h :: cs_rest).prod * b) ≃ Fin (h * (cs_rest.prod * b))`. -/
@[expose] def assignBlkEquiv (h : ℕ) (cs_rest : List ℕ) (b : ℕ) :
    Fin ((h :: cs_rest).prod * b) ≃ Fin (h * (cs_rest.prod * b)) :=
  finCongr (by rw [List.prod_cons]; ring)

/-- Conjugated permutation on `Fin (h * (cs_rest.prod * b))` via `assignBlkEquiv`. -/
@[expose] def assignConjPerm (h : ℕ) (cs_rest : List ℕ) (b : ℕ)
    (σ : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    Equiv.Perm (Fin (h * (cs_rest.prod * b))) :=
  let eN := assignBlkEquiv h cs_rest b
  eN.symm.trans (σ.trans eN)

/-- Row-color sorted vector for the conjugated permutations of a recursive level. -/
@[expose] def assignRowColorVec (h : ℕ) (cs_rest : List ℕ) (b w : ℕ)
    (hB_blk : 0 < cs_rest.prod * b)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    Fin ((h :: cs_rest).prod * b) → WVec w 3 :=
  let eN := assignBlkEquiv h cs_rest b
  let σA' := assignConjPerm h cs_rest b σA
  let σB' := assignConjPerm h cs_rest b σB
  sortedColorVec w (eN.trans ((unionPerm hB_blk σA' σB').trans eN.symm))
    (fun r ↦ rowColor σA' (eN r))

/-- Column-color sorted vector for the conjugated permutations of a recursive level. -/
@[expose] def assignColColorVec (h : ℕ) (cs_rest : List ℕ) (b w : ℕ)
    (hB_blk : 0 < cs_rest.prod * b)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    Fin ((h :: cs_rest).prod * b) → WVec w 3 :=
  let eN := assignBlkEquiv h cs_rest b
  let σA' := assignConjPerm h cs_rest b σA
  let σB' := assignConjPerm h cs_rest b σB
  sortedColorVec w (eN.trans ((unionPerm hB_blk σA' σB').trans eN.symm)).symm
    (fun c ↦ colColor σB' (eN c))

/-- Column-cut table for the conjugated permutations of a recursive level. -/
@[expose] def assignCutCol (h B_blk G M : ℕ) (hB_blk : 0 < B_blk)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk))) : Fin (M + 1) → Fin h → ℕ :=
  fun J k ↦
    optCutFromCmp h (h * B_blk) (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k

/-- Row-cut table for the conjugated permutations of a recursive level. -/
@[expose] def assignCutRow (h B_blk G M : ℕ) (hB_blk : 0 < B_blk)
    (σA' σB' : Equiv.Perm (Fin (h * B_blk))) : Fin (M + 1) → Fin h → ℕ :=
  fun I k ↦
    optCutFromCmp h (h * B_blk) (cmpRow hB_blk σA' σB' (subgridBound (h * B_blk) G I.val)) k

/-- Correctness and space bound for `attach8ColorRanksProto`. -/
theorem attach8ColorRanks_correct_and_space {h G qG b B L w : ℕ}
    (hh : 2 ≤ h) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h ≤ b)
    (cs_rest : List ℕ) (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h4n_w : 4 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : attachRanksSpace B L b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
    have hH : 0 < h := by omega
    have hB_blk : 0 < B_blk :=
      Nat.mul_pos (prod_pos_of_ge_one cs_rest fun c hc ↦ hcs1 c (List.mem_cons_of_mem h hc)) hb
    let σA' : Equiv.Perm (Fin (h * B_blk)) := assignConjPerm h cs_rest b σA
    let σB' : Equiv.Perm (Fin (h * B_blk)) := assignConjPerm h cs_rest b σB
    let rowArr : Fin n → WVec w 3 := assignRowColorVec h cs_rest b w hB_blk σA σB
    let colArr : Fin n → WVec w 3 := assignColColorVec h cs_rest b w hB_blk σA σB
    let cutCol : Fin (M + 1) → Fin h → ℕ := assignCutCol h B_blk G M hB_blk σA' σB'
    let cutRow : Fin (M + 1) → Fin h → ℕ := assignCutRow h B_blk G M hB_blk σA' σB'
    let allT := activeTripleList hH hB_blk σA' σB' G M
    let active7 : List (WVec w 7) := allT.map (activeTripleEntry G w M h cutCol cutRow)
    let active11 : List (WVec w 11) :=
      allT.map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr)
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b (fun i : Fin active7.length ↦ active7[i.val]) u).flatMap WVec.toList)
        (packPair w ((distArray b rowArr u).flatMap WVec.toList)
          ((distArray b colArr u).flatMap WVec.toList))
    let P := attach8ColorRanksProto b B L w cs hcs1
    let R := attachRanksRounds cs.length L
    let S := attachRanksSpace B L b
    (∀ u : Fin m, P.run init R u =
      (distArray b (fun i : Fin active11.length ↦ active11[i.val]) u).flatMap WVec.toList) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1 m n M B_blk hH hB_blk σA' σB' rowArr colArr cutCol cutRow
    allT active7 active11 init P R S
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have h1 : 1 < 2 ^ w := by omega
  have h4n_w' : 4 * n + 2 < 2 ^ w := h4n_w
  have hS_eq : S = 16 * ((L + 1) * B + 2) + 120 * b + 16 := rfl
  have hS_w' : 16 * ((L + 1) * B + 2) + 120 * b + 16 < 2 ^ w := hS_w
  have h2bT : 2 * ((qG + 1) * h) ≤ b := by
    have : 2 * ((qG + 1) * h) = 2 * (qG + 1) * h := by ring
    omega
  have hh_w : h < 2 ^ w := by
    have h1' : h ≤ (qG + 1) * h := Nat.le_mul_of_pos_left h (Nat.succ_pos qG)
    have h2' : b ≤ n := Nat.le_mul_of_pos_left b hm; omega
  have hact_len_le : allT.length ≤ m * b := by
    have h1' : allT.length ≤ (h - 1) * (2 * M - 1) :=
      activeTripleList_length_le hH hB_blk σA' σB' G M
    have h2' : (h - 1) * (2 * M - 1) ≤ h * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
    have h3' : h * (2 * M) = m * (2 * qG * h) := by dsimp only [M]; ring
    have h4' : 2 * qG * h ≤ b := by
      have : 2 * qG * h ≤ 2 * (qG + 1) * h := Nat.mul_le_mul_right h (by omega)
      omega
    have h5' : m * (2 * qG * h) ≤ m * b := Nat.mul_le_mul_left m h4'
    omega
  let actU : Fin m → List (Fin M × Fin M × Fin h) :=
    distArray b (fun i : Fin allT.length ↦ allT[i.val])
  have hactU_len : ∀ u, (actU u).length ≤ b := fun u ↦ distArray_length_le hb _ u
  have hact7_eq : ∀ u, distArray b (fun i : Fin active7.length ↦ active7[i.val]) u =
      (actU u).map (activeTripleEntry G w M h cutCol cutRow) := fun u ↦ by
    dsimp only [actU, active7]
    rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_getElem, List.ofFn_getElem]
    rw [List.map_take, List.map_drop]
  have hact11_eq : ∀ u, distArray b (fun i : Fin active11.length ↦ active11[i.val]) u =
      (actU u).map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr) := fun u ↦ by
    dsimp only [actU, active11]
    rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_getElem, List.ofFn_getElem]
    rw [List.map_take, List.map_drop]
  have hinit_len : ∀ u, (init u).length ≤ 13 * b + 2 := fun u ↦ by
    dsimp only [init]; rw [packPair_length, packPair_length, length_flatMap_wvec,
      length_flatMap_wvec, length_flatMap_wvec, distArray_length_eq hb, distArray_length_eq hb,
      hact7_eq u, List.length_map]
    have := hactU_len u; omega
  let rankList : ℕ → Fin m → List (Fin (2 ^ w)) := fun s u ↦
    (List.finRange s).flatMap fun k ↦
      (actU u).map fun t ↦
        encodeNatWord w (tripleRank8 G w M h n cutCol cutRow rowArr colArr t
          ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩)
  let st : ℕ → Fin m → List (Fin (2 ^ w)) := fun s u ↦ packPair w (rankList s u) (init u)
  have hrankList_len : ∀ s u, (rankList s u).length = s * (actU u).length := fun s u ↦ by
    dsimp only [rankList]
    rw [flatMap_const_len_length _ _ (actU u).length (fun _ _ ↦ List.length_map ..),
      List.length_finRange]
  have hst_len : ∀ s ≤ 8, ∀ u, (st s u).length ≤ 21 * b + 3 := fun s hs u ↦ by
    dsimp only [st]; rw [packPair_length, hrankList_len s u]
    have h1' := hinit_len u; have h2' := hactU_len u
    have h3' : s * (actU u).length ≤ 8 * b := Nat.mul_le_mul hs h2'
    omega
  let Rstep := colSortRounds cs.length + 2 * L + 14
  let initP : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w [] mem
  let loop := MPCProtocol.seqIter (attachOneColorRankStep b B L w cs hcs1) Rstep 8
  let finishP : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (accW, rest) := unpackPair mem
    let (actW, _) := unpackPair rest
    let acts := decodeStream 7 (by omega) (WVec.ofList? 7) actW
    let len := acts.length
    let z := encodeNatWord w 0
    (acts.zipIdx.flatMap fun p ↦
      match p.1.toList with
      | [wI, wJ, wq, _, _, _, _] =>
        let j := p.2
        (wvec11 wI wJ wq
          (accW.getD (0 * len + j) z) (accW.getD (1 * len + j) z)
          (accW.getD (2 * len + j) z) (accW.getD (3 * len + j) z)
          (accW.getD (4 * len + j) z) (accW.getD (5 * len + j) z)
          (accW.getD (6 * len + j) z) (accW.getD (7 * len + j) z)).toList
      | _ => [])
  have hinit_run : initP.run init 1 = st 0 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st, rankList]; simp
  have hinit_sp : initP.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hinit_len u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hinit_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        exact le_trans (hst_len 0 (by omega) u) (by rw [hS_eq]; omega))
  -- Single step `s < 8`
  have hstep : ∀ s < 8,
      (attachOneColorRankStep b B L w cs hcs1 s).run (st s) Rstep = st (s + 1) ∧
      (attachOneColorRankStep b B L w cs hcs1 s).RespectsSpace (st s) Rstep S := by
    intro s hs
    let A : Fin n → WVec w 3 := if s < 4 then rowArr else colArr
    let qryOf : Fin M × Fin M × Fin h → WVec w 3 := fun t ↦
      let I := t.1; let J := t.2.1; let q := t.2.2
      let rLo := max (I.val * G) (cutCol J.succ q - 1)
      let rHi := max rLo (min ((I.val + 1) * G) (cutCol J.castSucc q))
      let cLo := max (J.val * G) (cutRow I.succ q - 1)
      let cHi := max cLo (min ((J.val + 1) * G) (cutRow I.castSucc q))
      let colW := if (s / 2) % 2 = 0 then encodeNatWord w q.val else encodeNatWord w (q.val + 1)
      let coordW :=
        if s < 4 then (if s % 2 = 0 then encodeNatWord w rLo else encodeNatWord w rHi)
        else (if s % 2 = 0 then encodeNatWord w cLo else encodeNatWord w cHi)
      wvec3 colW coordW (encodeNatWord w 0)
    have hrank_eq : ∀ t : Fin M × Fin M × Fin h,
        rankLt A (qryOf t) = tripleRank8 G w M h n cutCol cutRow rowArr colArr t ⟨s, hs⟩ := by
      intro t
      have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rfl
    let qs : Fin m → List (WVec w 3) := fun u ↦ (actU u).map qryOf
    let qPad : Fin m → List (WVec w 3) := fun u ↦ padToB b (WVec.zero w 3) (qs u)
    have hqs_le : ∀ u, (qs u).length ≤ b := fun u ↦ by
      dsimp only [qs]; rw [List.length_map]; exact hactU_len u
    have hqPad_len : ∀ u, (qPad u).length = b := fun u ↦ padToB_length _ (hqs_le u)
    let Rsearch := colSortRounds cs.length + 2 * L + 10
    let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
      let (_, rest) := unpackPair mem
      let (actW, colsW) := unpackPair rest
      let (rowArrW, colArrW) := unpackPair colsW
      let arrW := if s < 4 then rowArrW else colArrW
      let acts := decodeStream 7 (by omega) (WVec.ofList? 7) actW
      let qs' := padToB b (WVec.zero w 3) (acts.map fun v ↦
        match v.toList with
        | [_, _, wq, wrLo, wrHi, wcLo, wcHi] =>
          let colW := if (s / 2) % 2 = 0 then wq else encodeNatWord w (wq.val + 1)
          let coordW :=
            if s < 4 then (if s % 2 = 0 then wrLo else wrHi)
            else (if s % 2 = 0 then wcLo else wcHi)
          wvec3 colW coordW (encodeNatWord w 0)
        | _ => WVec.zero w 3)
      packPair w (packPair w arrW (qs'.flatMap WVec.toList)) mem
    let srch := (fwSearchWVec 3 (by omega) cs hcs1 B L b (2 * b) w).withSaved Rsearch
    let upd : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
      let (ranksW, saved) := unpackPair mem
      let (actAccW, rest) := unpackPair saved
      let (actW, _) := unpackPair rest
      let len := (decodeStream 7 (by omega) (WVec.ofList? 7) actW).length
      packPair w (actAccW ++ ranksW.take len) rest
    let stA : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w (packPair w ((distArray b A u).flatMap WVec.toList) ((qPad u).flatMap WVec.toList))
        (st s u)
    let stB : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((qPad u).map fun q ↦ encodeNatWord w (rankLt A q)) (st s u)
    have hprep_run : prep.run (st s) 1 = stA := by
      funext u; rw [MPCProtocol.run_localStep]; dsimp only [st, init, stA]
      have h1' : (rankList s u).length < 2 ^ w := by
        rw [hrankList_len]; have := hactU_len u
        have : s * (actU u).length ≤ 8 * b := Nat.mul_le_mul (by omega) this; omega
      have h2' : ((distArray b (fun i : Fin active7.length ↦ active7[i.val]) u).flatMap
          WVec.toList).length < 2 ^ w := by
        rw [length_flatMap_wvec, hact7_eq u, List.length_map]; have := hactU_len u; omega
      have h3' : ((distArray b rowArr u).flatMap WVec.toList).length < 2 ^ w := by
        rw [length_flatMap_wvec, distArray_length_eq hb]; omega
      rw [unpackPair_packPair h1']; dsimp only []
      rw [unpackPair_packPair h2']; dsimp only []
      rw [unpackPair_packPair h3']; dsimp only []
      rw [decodeStream_wvec (by omega), hact7_eq u, List.map_map]
      congr 2
      · by_cases hs4 : s < 4 <;> simp [A, hs4]
      · dsimp only [qPad, qs]; congr 2
        refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply, activeTripleEntry_eq, wvec7_toList, qryOf,
          encodeNatWord_val (lt_trans t.2.2.isLt hh_w)]
    have hprep_sp : prep.RespectsSpace (st s) 1 S :=
      MPCProtocol.respectsSpace_localStep _ _ _
        (fun u ↦ le_trans (hst_len s (by omega) u) (by rw [hS_eq]; omega))
        (fun u ↦ by
          have h' := congrFun hprep_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
          dsimp only [stA]; rw [packPair_length, packPair_length, length_flatMap_wvec,
            length_flatMap_wvec, distArray_length_eq hb, hqPad_len u]
          have := hst_len s (by omega) u; rw [hS_eq]; omega)
    have h2n_eq : cs.prod * (2 * b) = 2 * n := by dsimp only [n, m]; ring
    have hsrch := fwLocalBatchSearch_correct_and_space (k := 3) (sS := 21 * b + 3) (by omega)
      hB hL hb cs hcs hmL h10 hL_w hB_w (by omega) (by omega)
      A qs (fun u ↦ by dsimp only [qs]; rw [List.length_map]; exact hactU_len u)
      (st s) (hst_len s (by omega))
    have hsrch_run : srch.run stA (Rsearch + 2) = stB := funext hsrch.1
    have hsrch_sp : srch.RespectsSpace stA (Rsearch + 2) S :=
      MPCProtocol.respectsSpace_mono hsrch.2 (by rw [hS_eq]; omega)
    have hupd_run : upd.run stB 1 = st (s + 1) := by
      funext u; rw [MPCProtocol.run_localStep]; dsimp only [stB, st, init]
      have h1' : ((qPad u).map fun q ↦ encodeNatWord w (rankLt A q)).length < 2 ^ w := by
        rw [List.length_map, hqPad_len u]; omega
      have h2' : (rankList s u).length < 2 ^ w := by
        rw [hrankList_len]; have := hactU_len u
        have : s * (actU u).length ≤ 8 * b := Nat.mul_le_mul (by omega) this; omega
      have h3' : ((distArray b (fun i : Fin active7.length ↦ active7[i.val]) u).flatMap
          WVec.toList).length < 2 ^ w := by
        rw [length_flatMap_wvec, hact7_eq u, List.length_map]; have := hactU_len u; omega
      rw [unpackPair_packPair h1']; dsimp only []
      rw [unpackPair_packPair h2']; dsimp only []
      rw [unpackPair_packPair h3']; dsimp only []
      rw [decodeStream_wvec (by omega), hact7_eq u, List.length_map]
      congr 1
      dsimp only [qPad, qs]
      rw [← List.map_take, show (actU u).length =
        ((actU u).map qryOf).length from (List.length_map ..).symm,
        take_padToB, List.map_map]
      dsimp only [rankList]
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
      congr 1
      · rw [List.flatMap_map]; refine List.flatMap_congr fun k _ ↦ rfl
      · refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply, Fin.val_last, Nat.mod_eq_of_lt hs, hrank_eq t]
    have hupd_sp : upd.RespectsSpace stB 1 S :=
      MPCProtocol.respectsSpace_localStep _ _ _
        (fun u ↦ by dsimp only [stB]; rw [packPair_length, List.length_map, hqPad_len u]
                    have := hst_len s (by omega) u; rw [hS_eq]; omega)
        (fun u ↦ by
          have h' := congrFun hupd_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
          exact le_trans (hst_len (s + 1) (by omega) u) (by rw [hS_eq]; omega))
    have hR : Rstep = 1 + ((Rsearch + 2) + 1) := by dsimp only [Rstep, Rsearch]; omega
    rw [hR]; unfold attachOneColorRankStep
    refine ⟨?_, ?_⟩
    · change (prep.seq 1 (srch.seq (Rsearch + 2) upd)).run (st s) _ = _
      rw [MPCProtocol.run_seq, hprep_run, MPCProtocol.run_seq, hsrch_run, hupd_run]
    · change (prep.seq 1 (srch.seq (Rsearch + 2) upd)).RespectsSpace (st s) _ S
      refine MPCProtocol.respectsSpace_seq hprep_sp ?_; rw [hprep_run]
      refine MPCProtocol.respectsSpace_seq hsrch_sp ?_; rw [hsrch_run]
      exact hupd_sp
  have hloop := MPCProtocol.seqIter_run_and_space (rStep := Rstep) (S := S)
    (attachOneColorRankStep b B L w cs hcs1) st 8
    (fun u ↦ le_trans (hst_len 0 (by omega) u) (by rw [hS_eq]; omega)) hstep
  have hfin_run : finishP.run (st 8) 1 = fun u ↦
      (distArray b (fun i : Fin active11.length ↦ active11[i.val]) u).flatMap WVec.toList := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st, init]
    have h1' : (rankList 8 u).length < 2 ^ w := by
      rw [hrankList_len]; have := hactU_len u; omega
    have h2' : ((distArray b (fun i : Fin active7.length ↦ active7[i.val]) u).flatMap
        WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec, hact7_eq u, List.length_map]; have := hactU_len u; omega
    rw [unpackPair_packPair h1']; dsimp only []
    rw [unpackPair_packPair h2']; dsimp only []
    rw [decodeStream_wvec (by omega), hact7_eq u, hact11_eq u, List.length_map,
      List.zipIdx_map, List.flatMap_map, List.flatMap_map]
    have hfst : ((actU u).zipIdx).map Prod.fst = actU u := by
      have haux : ∀ (l : List (Fin M × Fin M × Fin h)) (i : ℕ),
          (l.zipIdx i).map Prod.fst = l := fun l ↦ by
        induction l with | nil => intro _; rfl | cons a t ih => intro i; simp [ih]
      exact haux (actU u) 0
    conv_rhs => rw [← hfst, List.flatMap_map]
    refine List.flatMap_congr fun p hp ↦ ?_
    rcases p with ⟨t, j⟩
    have hj_lt : j < (actU u).length := by
      have hmem := List.mem_iff_getElem.mp hp
      rcases hmem with ⟨i, hi, hget⟩
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, Nat.zero_add] at hget
      have := congrArg Prod.snd hget; dsimp only at this; omega
    have hget_t : (actU u)[j]'hj_lt = t := by
      rcases List.mem_iff_getElem.mp hp with ⟨i, hi, hget⟩
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, Nat.zero_add] at hget
      have hi_eq : i = j := congrArg Prod.snd hget
      subst hi_eq; exact congrArg Prod.fst hget
    have hgetD_rk : ∀ (k : ℕ) (hk : k < 8),
        (rankList 8 u).getD (k * (actU u).length + j) (encodeNatWord w 0) =
        encodeNatWord w (tripleRank8 G w M h n cutCol cutRow rowArr colArr t ⟨k, hk⟩) := by
      intro k hk
      dsimp only [rankList]
      have hlen_c : ∀ x ∈ List.finRange 8,
          ((actU u).map fun t' ↦ encodeNatWord w
            (tripleRank8 G w M h n cutCol cutRow rowArr colArr t'
              ⟨x.val % 8, Nat.mod_lt _ (by omega)⟩)).length = (actU u).length :=
        fun _ _ ↦ List.length_map ..
      have hge := flatMap_const_len_getElem? (List.finRange 8) _ (actU u).length hlen_c
        k (by simp [hk]) j hj_lt
      rw [List.getD_eq_getElem?_getD, hge,
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hj_lt)]
      simp only [List.getElem_finRange, List.getElem_map, Option.getD_some, hget_t,
        Fin.val_cast, Nat.mod_eq_of_lt hk]
    simp only [Prod.map_apply, id_eq, activeTripleEntry_eq, wvec7_toList, activeTripleEntry11_eq]
    rw [hgetD_rk 0 (by omega), hgetD_rk 1 (by omega), hgetD_rk 2 (by omega),
      hgetD_rk 3 (by omega), hgetD_rk 4 (by omega), hgetD_rk 5 (by omega),
      hgetD_rk 6 (by omega), hgetD_rk 7 (by omega)]
    rfl
  have hfin_sp : finishP.RespectsSpace (st 8) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hst_len 8 le_rfl u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hfin_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec, hact11_eq u, List.length_map]; have := hactU_len u
        rw [hS_eq]; omega)
  have hRsplit : R = 1 + (8 * Rstep + 1) := by dsimp only [R, attachRanksRounds, Rstep]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold attach8ColorRanksProto
    change (initP.seq 1 (loop.seq (8 * Rstep) finishP)).run init _ u = _
    rw [MPCProtocol.run_seq, hinit_run, MPCProtocol.run_seq, hloop.1, hfin_run]
  · rw [hRsplit]; dsimp only [P]; unfold attach8ColorRanksProto
    change (initP.seq 1 (loop.seq (8 * Rstep) finishP)).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hinit_sp ?_; rw [hinit_run]
    refine MPCProtocol.respectsSpace_seq hloop.2 ?_; rw [hloop.1]
    exact hfin_sp

/-- Correctness and space bound for `binPackAssignedProto`. -/
theorem binPackAssigned_correct_and_space {h H G qG b B L w : ℕ}
    (hh : 2 ≤ h) (hH4 : 4 ≤ H) (hb : 0 < b) (hG : 0 < G) (hqG : 1 ≤ qG) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs_rest : List ℕ) (hcs1_rest : ∀ c ∈ cs_rest, 1 ≤ c)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h25n_w : 25 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : binPackSpace B L b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_cons.mp hc with rfl | hr
      · omega
      · exact hcs1_rest c hr
    let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
    have hH : 0 < h := by omega
    have hB_blk : 0 < B_blk := Nat.mul_pos (prod_pos_of_ge_one cs_rest hcs1_rest) hb
    let σA' : Equiv.Perm (Fin (h * B_blk)) := assignConjPerm h cs_rest b σA
    let σB' : Equiv.Perm (Fin (h * B_blk)) := assignConjPerm h cs_rest b σB
    let rowArr : Fin n → WVec w 3 := assignRowColorVec h cs_rest b w hB_blk σA σB
    let colArr : Fin n → WVec w 3 := assignColColorVec h cs_rest b w hB_blk σA σB
    let cutCol : Fin (M + 1) → Fin h → ℕ := assignCutCol h B_blk G M hB_blk σA' σB'
    let cutRow : Fin (M + 1) → Fin h → ℕ := assignCutRow h B_blk G M hB_blk σA' σB'
    let allT := activeTripleList hH hB_blk σA' σB' G M
    let active11 : List (WVec w 11) :=
      allT.map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr)
    let assigned := assignedTripleList hH hB_blk σA' σB' G M m b w n cutCol cutRow rowArr colArr
    let assigned13 : List (WVec w 13) :=
      assigned.map (assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr)
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      (distArray b (fun i : Fin active11.length ↦ active11[i.val]) u).flatMap WVec.toList
    let P := binPackAssignedProto h b B L w cs hcs1
    let R := binPackRounds L
    let S := binPackSpace B L b
    (∀ u : Fin m, P.run init R u =
      (distArray b (fun i : Fin assigned13.length ↦ assigned13[i.val]) u).flatMap WVec.toList) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1 m n M B_blk hH hB_blk σA' σB' rowArr colArr cutCol cutRow
    allT active11 assigned assigned13 init P R S
  have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have h25n_w' : 25 * n + 2 < 2 ^ w := h25n_w
  have hS_eq : S = 16 * ((L + 1) * B + 2) + 80 * b + 16 := rfl
  have hS_w' : 16 * ((L + 1) * B + 2) + 80 * b + 16 < 2 ^ w := hS_w
  have hMG : M * G = h * B_blk := by rw [← hEqN]; dsimp only [n, M]; rw [hbEq]; ring
  have hM_le_n : M ≤ n := by have := Nat.le_mul_of_pos_right M hG; omega
  have hact_len_le : allT.length ≤ m * b := by
    have h1' : allT.length ≤ (h - 1) * (2 * M - 1) :=
      activeTripleList_length_le hH hB_blk σA' σB' G M
    have h2' : (h - 1) * (2 * M - 1) ≤ h * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
    have h3' : h * (2 * M) = m * (2 * qG * h) := by dsimp only [M]; ring
    have h4' : 2 * qG * h ≤ b := by
      have : 2 * qG * h ≤ 2 * (qG + 1) * h * h * H := by
        have ha : 2 * qG ≤ 2 * (qG + 1) := by omega
        have hb' : 2 * qG * h ≤ 2 * (qG + 1) * h := Nat.mul_le_mul_right h ha
        have hc : 2 * (qG + 1) * h ≤ 2 * (qG + 1) * h * h := Nat.le_mul_of_pos_right _ hH
        have hd : 2 * (qG + 1) * h * h ≤ 2 * (qG + 1) * h * h * H :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      omega
    have h5' : m * (2 * qG * h) ≤ m * b := Nat.mul_le_mul_left m h4'
    omega
  have hass_spec := assignedTripleList_spec (w := w) hh hH4 hb hG hqG hbEq hq_fit cs_rest hcs1_rest
    (by omega) σA σB
  let actU : Fin m → List (Fin M × Fin M × Fin h) :=
    distArray b (fun i : Fin allT.length ↦ allT[i.val])
  have hactU_len : ∀ u, (actU u).length ≤ b := fun u ↦ distArray_length_le hb _ u
  have hact11_eq : ∀ u, distArray b (fun i : Fin active11.length ↦ active11[i.val]) u =
      (actU u).map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr) := fun u ↦ by
    dsimp only [actU, active11]
    rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_getElem, List.ofFn_getElem,
      List.map_take, List.map_drop]
  have hinit_len : ∀ u, (init u).length ≤ 11 * b := fun u ↦ by
    dsimp only [init]; rw [length_flatMap_wvec, hact11_eq u, List.length_map]
    have := hactU_len u; omega
  -- Prefix-based `markFirstRuns` splits cleanly across `distArray b` chunks!
  let keyT : Fin M × Fin M × Fin h → Fin M × Fin M := fun t ↦ (t.1, t.2.1)
  let keyW : WVec w 11 → Fin (2 ^ w) × Fin (2 ^ w) := fun v ↦
    match v.toList with | wI :: wJ :: _ => (wI, wJ) | _ => (encodeNatWord w 0, encodeNatWord w 0)
  let encPair : Fin M × Fin M → Fin (2 ^ w) × Fin (2 ^ w) := fun p ↦
    (encodeNatWord w p.1.val, encodeNatWord w p.2.val)
  have henc_inj : Function.Injective encPair := fun p₁ p₂ h' ↦ by
    have h1' := congrArg Fin.val (Prod.mk.inj h').1
    have h2' := congrArg Fin.val (Prod.mk.inj h').2
    rw [encodeNatWord_val (lt_of_lt_of_le p₁.1.isLt (by omega)),
      encodeNatWord_val (lt_of_lt_of_le p₂.1.isLt (by omega))] at h1'
    rw [encodeNatWord_val (lt_of_lt_of_le p₁.2.isLt (by omega)),
      encodeNatWord_val (lt_of_lt_of_le p₂.2.isLt (by omega))] at h2'
    exact Prod.ext (Fin.ext h1') (Fin.ext h2')
  let prevOf : Fin m → Option (Fin M × Fin M) := fun u ↦
    if h0 : u.val = 0 then none
    else ((actU ⟨u.val - 1, by omega⟩).getLast?).map keyT
  have hprev_eq_take : ∀ u : Fin m, (actU u ≠ []) →
      prevOf u = (((List.finRange m).take u.val).flatMap actU).getLast?.map keyT := by
    intro u hne
    by_cases h0 : u.val = 0
    · simp [prevOf, h0]
    · have hprev_pos : (u.val - 1) * b + b ≤ allT.length := by
        have hlen_u : 0 < (actU u).length := List.length_pos_of_ne_nil hne
        have hdrop : actU u = (allT.drop (u.val * b)).take b := by
          dsimp only [actU]; rw [distArray_eq_drop_take hb, List.ofFn_getElem]
        rw [hdrop, List.length_take, List.length_drop] at hlen_u
        have hmul : (u.val - 1) * b + b = u.val * b := by
          have : (u.val - 1 + 1) * b = (u.val - 1) * b + b := by ring
          rw [← this, Nat.sub_add_cancel (by omega)]
        omega
      have hprev_ne : actU ⟨u.val - 1, by omega⟩ ≠ [] := by
        intro hemp
        have hdrop : actU ⟨u.val - 1, by omega⟩ = (allT.drop ((u.val - 1) * b)).take b := by
          dsimp only [actU]; rw [distArray_eq_drop_take hb, List.ofFn_getElem]
        have hlen := congrArg List.length (hdrop.symm.trans hemp)
        simp only [List.length_take, List.length_drop, List.length_nil] at hlen; omega
      have htk : (List.finRange m).take u.val =
          (List.finRange m).take (u.val - 1) ++ [⟨u.val - 1, by omega⟩] := by
        have hu' : u.val = (u.val - 1) + 1 := by omega
        conv_lhs => rw [hu']
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
          List.getElem_finRange]
        simp only [Fin.cast_mk]
      rw [htk, List.flatMap_append, List.flatMap_singleton,
        List.getLast?_append_of_ne_nil _ hprev_ne]
      simp [prevOf, h0]
  let taggedU : Fin m → List ((Fin M × Fin M × Fin h) × Bool) := fun u ↦
    markFirstRuns keyT (actU u) (prevOf u)
  have htagged_flat : (List.finRange m).flatMap taggedU =
      markFirstRuns keyT allT none := by
    have haux : ∀ k ≤ m,
        ((List.finRange m).take k).flatMap taggedU =
        markFirstRuns keyT (((List.finRange m).take k).flatMap actU) none := by
      intro k hk; induction k with
      | zero => simp [markFirstRuns_nil]
      | succ k ih =>
        have htk : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
            List.getElem_finRange]; simp only [Fin.cast_mk]
        rw [htk, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
          List.flatMap_singleton, markFirstRuns_append, ih (by omega)]
        congr 1
        by_cases hne : actU ⟨k, hk⟩ = []
        · simp [taggedU, hne, markFirstRuns_nil]
        · dsimp only [taggedU]
          rw [hprev_eq_take ⟨k, hk⟩ hne]
          cases (((List.finRange m).take k).flatMap actU).getLast? <;> rfl
    have hfull := haux m le_rfl
    rw [List.take_of_length_le (by simp)] at hfull
    have hact_flat : (List.finRange m).flatMap actU = allT :=
      distArray_flatMap_getElem hb hact_len_le
    rw [hact_flat] at hfull; exact hfull
  let emitLast : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    let acts := decodeStream 11 (by omega) (WVec.ofList? 11) mem
    if hnext : u.val + 1 < m then
      match acts.getLast? with
      | some v => match v.toList with
        | wI :: wJ :: _ => [(⟨u.val + 1, hnext⟩, wvec2 wI wJ)]
        | _ => []
      | none => []
    else []
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let p2 := (routeWVecMap emitLast).withSaved 1
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (prevW, actW) := unpackPair mem
    let prevOpt : Option (Fin (2 ^ w) × Fin (2 ^ w)) :=
      match decodeStream 2 (by omega) (WVec.ofList? 2) prevW with
      | v :: _ => match v.toList with | [wI, wJ] => some (wI, wJ) | _ => none
      | [] => none
    let acts := decodeStream 11 (by omega) (WVec.ofList? 11) actW
    let tagged := markFirstRuns keyW acts prevOpt
    let isFW := tagged.map fun p ↦ encodeNatWord w (if p.2 then 1 else 0)
    let ws := tagged.map fun p ↦
      match p.1.toList with
      | [_, _, _, r0L, r0H, r1L, r1H, c0L, c0H, c1L, c1H] =>
        let wv := (r0H.val - r0L.val) + (r1H.val - r1L.val) +
          (c0H.val - c0L.val) + (c1H.val - c1L.val) + (if p.2 then 2 * h else 0)
        encodeNatWord w wv
      | _ => encodeNatWord w 0
    packPair w ws (packPair w isFW actW)
  let p4 := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, rest) := unpackPair mem
    let (isFW, _) := unpackPair rest
    let scs := decodeStream 2 (by omega) (WVec.ofList? 2) scanW
    let offs := scs.map fun v ↦ match v.toList with | [_, off] => off.val | _ => 0
    let opts : List (Option (WVec w 1)) := (isFW.zip offs).map fun p ↦
      if p.1.val = 1 then
        some ⟨[encodeNatWord w (min (p.2 / (24 * b)) (m - 1))], rfl⟩
      else none
    packPair w (opts.flatMap (optWVecEnc w 1)) rest
  let p6 := (fwSegmentedFillWVec 1 m B L w).withSaved (2 * L + 4)
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (fillW, rest) := unpackPair mem
    let (isFW, actW) := unpackPair rest
    let filled := decodeStream 2 (by omega) (optWVecDec w 1) fillW
    let acts := decodeStream 11 (by omega) (WVec.ofList? 11) actW
    let dsts := filled.map fun o ↦
      match o with
      | some v => match v.toList with | [d] => d | _ => encodeNatWord w 0
      | none => encodeNatWord w 0
    ((acts.zip isFW).zip dsts).flatMap fun p ↦
      match p.1.1.toList with
      | [wI, wJ, wq, r0L, r0H, r1L, r1H, c0L, c0H, c1L, c1H] =>
        (wvec13 wI wJ wq p.1.2 p.2 r0L r0H r1L r1H c0L c0H c1L c1H).toList
      | _ => []
  -- Phase 1 & 2: neighbor shift
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (init u) (init u)
  let prevWOf : Fin m → List (Fin (2 ^ w)) := fun u ↦
    match prevOf u with
    | none => []
    | some p => (wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)).toList
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (prevWOf u) (init u)
  have hp1_run : p1.run init 1 = st1 := funext fun u ↦ by rw [MPCProtocol.run_localStep]
  have hp1_sp : p1.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hinit_len u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hp1_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1]; rw [packPair_length]; have := hinit_len u
        rw [hS_eq]; omega)
  have hemit_eq : ∀ u : Fin m,
      emitLast u (init u) = if hnext : u.val + 1 < m then
        match (actU u).getLast? with
        | some t => [(⟨u.val +
          1, hnext⟩, wvec2 (encodeNatWord w t.1.val) (encodeNatWord w t.2.1.val))]
        | none => []
      else [] := fun u ↦ by
    dsimp only [emitLast, init]; rw [decodeStream_wvec (by omega), hact11_eq u, List.getLast?_map]
    by_cases hnext : u.val + 1 < m
    · simp only [hnext, ↓reduceDIte]
      cases (actU u).getLast? with
      | none => rfl
      | some t => simp [activeTripleEntry11_eq, wvec11_toList]
    · simp [hnext]
  have hroute_run : (routeWVecMap emitLast).run init 1 = prevWOf := by
    funext v; rw [routeWVecMap_run]
    by_cases hv0 : v.val = 0
    · have hnil : ((List.finRange m).flatMap fun u ↦
          (emitLast u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro u _
        rw [hemit_eq u]; split_ifs with hnext
        · cases (actU u).getLast? with
          | none => rfl
          | some t =>
            have hne : (⟨u.val + 1, hnext⟩ : Fin m) ≠ v := fun h' ↦ by
              have hval : u.val + 1 = v.val := congrArg Fin.val h'
              omega
            simp [hne]
        · rfl
      rw [hnil]; simp [prevWOf, prevOf, hv0]
    · let u₀ : Fin m := ⟨v.val - 1, by omega⟩
      have hfr : List.finRange m =
          (List.finRange m).take u₀.val ++ [u₀] ++ (List.finRange m).drop (u₀.val + 1) := by
        conv_lhs => rw [← List.take_append_drop (u₀.val + 1) (List.finRange m)]
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some,
          List.getElem_finRange]; simp only [Fin.cast_mk, Fin.eta]
      have hother : ∀ u : Fin m, u ≠ u₀ →
          ((emitLast u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) = [] := by
        intro u hne; rw [hemit_eq u]; split_ifs with hnext
        · cases (actU u).getLast? with
          | none => rfl
          | some t =>
            have hne' : (⟨u.val + 1, hnext⟩ : Fin m) ≠ v := fun h' ↦ by
              have hval : u.val + 1 = v.val := congrArg Fin.val h'
              exact hne (Fin.ext (by dsimp only [u₀]; omega))
            simp [hne']
        · rfl
      have hnil1 : (((List.finRange m).take u₀.val).flatMap fun u ↦
          (emitLast u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro u hu
        rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
        simp only [List.length_take, List.length_finRange] at hi
        simp only [List.getElem_take, List.getElem_finRange]
        exact hother _ (fun h' ↦ by
          have hval : i = u₀.val := congrArg Fin.val h'
          omega)
      have hnil2 : (((List.finRange m).drop (u₀.val + 1)).flatMap fun u ↦
          (emitLast u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro u hu
        rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
        simp only [List.getElem_drop, List.getElem_finRange]
        exact hother _ (fun h' ↦ by
          have hval : u₀.val + 1 + i = u₀.val := congrArg Fin.val h'
          omega)
      conv_lhs => rw [hfr]
      simp only [List.flatMap_append, hnil1, hnil2, List.nil_append, List.append_nil,
        List.flatMap_singleton]
      rw [hemit_eq u₀]
      have hnext : u₀.val + 1 < m := by dsimp only [u₀]; omega
      have heqv : (⟨u₀.val + 1, hnext⟩ : Fin m) = v := Fin.ext (by dsimp only [u₀]; omega)
      simp only [hnext, ↓reduceDIte]
      dsimp only [prevWOf, prevOf]
      simp only [hv0, ↓reduceDIte]
      cases (actU u₀).getLast? with
      | none => rfl
      | some t => simp [heqv, keyT]
  have hroute_sp : (routeWVecMap emitLast).RespectsSpace init 1 (11 * b + 2) :=
    routeWVecMap_respectsSpace emitLast init (11 * b + 2)
      (fun u ↦ le_trans (hinit_len u) (by omega))
      (fun u ↦ by
        rw [hemit_eq u]; split_ifs
        · cases (actU u).getLast? <;> simp
        · simp)
      (fun v ↦ by
        have hlen := congrArg List.length (congrFun hroute_run v)
        rw [routeWVecMap_run, length_flatMap_wvec] at hlen; rw [hlen]
        dsimp only [prevWOf]; cases prevOf v with | none => simp | some _ => simp [wvec2_toList])
  have hrouteW := MPCProtocol.withSaved_run_and_space h1 (by omega : 11 * b + 2 < 2 ^ w)
    hroute_sp (saved := init) (sS := 11 * b) hinit_len
  have hp2_run : p2.run st1 3 = st2 := funext fun u ↦ by rw [hrouteW.1 u, hroute_run]
  have hp2_sp : p2.RespectsSpace st1 3 S :=
    MPCProtocol.respectsSpace_mono hrouteW.2 (by rw [hS_eq]; omega)
  -- Phase 3 & 4: weights + `fwPrefixScanExclNat`
  let wsU : Fin m → List ℕ := fun u ↦
    (taggedU u).map fun p ↦ tripleWeightVal G w M h n cutCol cutRow rowArr colArr p.1 p.2
  let isFWU : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (taggedU u).map fun p ↦ encodeNatWord w (if p.2 then 1 else 0)
  let restU : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (isFWU u) (init u)
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((wsU u).map (encodeNatWord w)) (restU u)
  have hmark_map : ∀ (l : List (Fin M × Fin M × Fin h)) (prev : Option (Fin M × Fin M)),
      markFirstRuns keyW (l.map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr))
        (prev.map encPair) =
      (markFirstRuns keyT l prev).map fun p ↦
        (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr p.1, p.2) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro prev
      simp only [List.map_cons, markFirstRuns_cons]
      have hk : keyW (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr a) =
          encPair (keyT a) := by
        simp [keyW, activeTripleEntry11_eq, wvec11_toList, encPair, keyT]
      rw [hk]
      cases prev with
      | none =>
        simp only [Option.map_none]
        exact congrArg (List.cons _) (ih (some (keyT a)))
      | some pk =>
        simp only [Option.map_some]
        have hdec : decide (encPair (keyT a) ≠ encPair pk) = decide (keyT a ≠ pk) := by
          simp only [ne_eq, decide_eq_decide]
          exact ⟨fun h hEq ↦ h (congrArg encPair hEq), fun h hEq ↦ h (henc_inj hEq)⟩
        rw [hdec]
        exact congrArg (List.cons _) (ih (some (keyT a)))
  have hp3_run : p3.run st2 1 = st3 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st2, st3, restU]
    have hprev_len : (prevWOf u).length < 2 ^ w := by
      dsimp only [prevWOf]; cases prevOf u <;> simp [wvec2_toList]; omega
    rw [unpackPair_packPair hprev_len]; dsimp only []
    have hdec_prev : (match decodeStream 2 (by omega) (WVec.ofList? 2) (prevWOf u) with
        | v :: _ => match v.toList with | [wI, wJ] => some (wI, wJ) | _ => none
        | [] => none) = (prevOf u).map encPair := by
      dsimp only [prevWOf]; cases prevOf u with
      | none =>
        dsimp only []
        have hnil : decodeStream 2 (by omega) (WVec.ofList? 2) ([] : List (Fin (2 ^ w))) = [] :=
          decodeStream_wvec (w := w) (k := 2) (by omega) []
        rw [hnil]; rfl
      | some p =>
        dsimp only []
        have h1' : (wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)).toList =
            ([wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)]).flatMap WVec.toList := by
          simp
        rw [h1', decodeStream_wvec (by omega)]
        simp [wvec2_toList, encPair]
    dsimp only [init]; rw [decodeStream_wvec (by omega), hact11_eq u, hdec_prev, hmark_map]
    congr 1
    · dsimp only [wsU, taggedU]; rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p _ ↦ ?_
      have hrk_lt : ∀ k : Fin 8,
          tripleRank8 G w M h n cutCol cutRow rowArr colArr p.1 k < 2 ^ w := fun k ↦ by
        have hle : tripleRank8 G w M h n cutCol cutRow rowArr colArr p.1 k ≤ n := by
          fin_cases k <;> exact rankLt_le_card ..
        omega
      simp only [Function.comp_apply, activeTripleEntry11_eq, wvec11_toList, tripleWeightVal_eq,
        encodeNatWord_val (hrk_lt 0), encodeNatWord_val (hrk_lt 1),
        encodeNatWord_val (hrk_lt 2), encodeNatWord_val (hrk_lt 3),
        encodeNatWord_val (hrk_lt 4), encodeNatWord_val (hrk_lt 5),
        encodeNatWord_val (hrk_lt 6), encodeNatWord_val (hrk_lt 7)]
    · congr 1; dsimp only [isFWU, taggedU]; rw [List.map_map]; rfl
  have hrest_len : ∀ u, (restU u).length ≤ 12 * b + 1 := fun u ↦ by
    dsimp only [restU, isFWU, taggedU]
    rw [packPair_length, List.length_map, markFirstRuns_length]
    have := hactU_len u; have := hinit_len u; omega
  have hp3_sp : p3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st2]; rw [packPair_length]; have := hinit_len u
                  have : (prevWOf u).length ≤ 2 := by
                    dsimp only [prevWOf]; cases prevOf u <;> simp [wvec2_toList]
                  rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3, wsU, taggedU]; rw [packPair_length, List.length_map, List.length_map,
          markFirstRuns_length]; have := hactU_len u; have := hrest_len u; rw [hS_eq]; omega)
  have hws_flat : (List.finRange m).flatMap wsU =
      (markFirstRuns keyT allT none).map fun p ↦
        tripleWeightVal G w M h n cutCol cutRow rowArr colArr p.1 p.2 := by
    dsimp only [wsU]; rw [← List.map_flatMap, htagged_flat]
  have hws_sum_le : ((List.finRange m).flatMap wsU).sum ≤ 24 * n := by
    have h1' : (assigned.map fun item ↦
        tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2) =
        (markFirstRuns keyT allT none).map fun p ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr p.1 p.2 := by
      dsimp only [assigned]; rw [assignedTripleList_eq]
      have hzip_fst : ∀ {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → ℕ),
          l₁.length = l₂.length → (l₁.zip l₂).map (fun q ↦ f q.1) = l₁.map f :=
        fun l₁ l₂ f hlen ↦ by
          have : (l₁.zip l₂).map (fun q ↦ f q.1) = ((l₁.zip l₂).map Prod.fst).map f := by
            rw [List.map_map]; rfl
          rw [this, List.map_fst_zip (le_of_eq hlen)]
      exact hzip_fst _ _
        (fun p : (Fin M × Fin M × Fin h) × Bool ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr p.1 p.2)
        (by simp [scanListIncl_length, scanListExcl_length])
    rw [hws_flat, ← h1']; exact hass_spec.2.2.2.2.1
  have hsc := fwPrefixScanExclNat_correct_and_space (b := b) hB hL hmL h2 hL_w hB_w wsU
    (fun u ↦ by dsimp only [wsU, taggedU]; rw [List.length_map,
      markFirstRuns_length]; exact hactU_len u)
    (lt_of_le_of_lt hws_sum_le (by omega))
  let sSc := 4 * ((L + 1) * B + 1 + b)
  have hscW := MPCProtocol.withSaved_run_and_space h1 (by dsimp only [sSc]; omega : sSc < 2 ^ w)
    hsc.2 (saved := restU) (sS := 12 * b + 1) hrest_len
  let scU : Fin m → List (ℕ × ℕ) := fun u ↦
    scanListExcl (· + ·) (rangeProd (· + ·) 0 (fun v ↦ (wsU v).sum) 0 u.val) (wsU u)
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((scU u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) (restU u)
  have hp4_run : p4.run st3 (2 * L + 6) = st4 := funext fun u ↦ by rw [hscW.1 u, hsc.1 u]
  have hp4_sp : p4.RespectsSpace st3 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hscW.2 (by rw [hS_eq]; dsimp only [sSc]; omega)
  -- Phase 5 & 6: `fwSegmentedFillWVec 1`
  have hscU_flat : (List.finRange m).flatMap scU =
      scanListExcl (· + ·) 0 ((List.finRange m).flatMap wsU) := by
    have hfl : (fun v ↦ (wsU v).sum) = fun v ↦ (wsU v).foldl (· + ·) 0 :=
      funext fun v ↦ by rw [foldl_add_eq_add_sum, Nat.zero_add]
    dsimp only [scU]; rw [hfl]
    exact flatMap_scanListExcl (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero wsU
  have hscU_lt : ∀ u : Fin m, ∀ p ∈ scU u, p.2 < 2 ^ w := by
    intro u p hp
    have hmem : p ∈ scanListExcl (· + ·) 0 ((List.finRange m).flatMap wsU) := by
      rw [← hscU_flat]; exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hp⟩
    have hbnd : ∀ (l : List ℕ) (acc : ℕ), acc + l.sum ≤ 24 * n →
        ∀ q ∈ scanListExcl (· + ·) acc l, q.2 ≤ 24 * n := by
      intro l; induction l with
      | nil => intro _ _ _ hq; simp [scanListExcl_nil] at hq
      | cons a t ih =>
        intro acc hacc q hq; rw [scanListExcl_cons, List.mem_cons] at hq
        simp only [List.sum_cons] at hacc
        rcases hq with rfl | ht
        · omega
        · exact ih (acc + a) (by omega) q ht
    have := hbnd _ 0 (by simpa using hws_sum_le) p hmem; omega
  let optDstU : Fin m → List (Option (WVec w 1)) := fun u ↦
    ((taggedU u).zip (scU u)).map fun q ↦
      if q.1.2 then some ⟨[encodeNatWord w (min (q.2.2 / (24 * b)) (m - 1))], rfl⟩ else none
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((optDstU u).flatMap (optWVecEnc w 1)) (restU u)
  have hp5_run : p5.run st4 1 = st5 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st4, st5]
    have hsc_len : ((scU u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]).length =
        2 * (actU u).length := by
      rw [flatMap_const_len_length (scU u) _ 2 (fun _ _ ↦ rfl)]
      dsimp only [scU, wsU, taggedU]; rw [scanListExcl_length, List.length_map,
        markFirstRuns_length]; ring
    rw [unpackPair_packPair (by rw [hsc_len]; have := hactU_len u; omega)]; dsimp only []
    have hrest_lt : (isFWU u).length < 2 ^ w := by
      dsimp only [isFWU, taggedU]; rw [List.length_map, markFirstRuns_length]
      have := hactU_len u; omega
    dsimp only [restU]; rw [unpackPair_packPair hrest_lt]; dsimp only []
    have hsc_wvec : ((scU u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) =
        ((scU u).map fun p ↦ wvec2 (encodeNatWord w p.1) (encodeNatWord w p.2)).flatMap
          WVec.toList := by
      rw [List.flatMap_map]; refine List.flatMap_congr fun p _ ↦ (wvec2_toList _ _).symm
    have hdec_offs : (decodeStream 2 (by omega) (WVec.ofList? 2)
        ((scU u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2])).map
        (fun v ↦ match v.toList with | [_, off] => off.val | _ => 0) = (scU u).map Prod.snd := by
      rw [hsc_wvec, decodeStream_wvec (by omega), List.map_map]
      refine List.map_congr_left fun p hp ↦ ?_
      simp only [Function.comp_apply, wvec2_toList, encodeNatWord_val (hscU_lt u p hp)]
    rw [hdec_offs]; congr 2
    dsimp only [optDstU, isFWU]
    rw [List.zip_map, List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    rcases q with ⟨q1, q2⟩
    simp only [Function.comp_apply, Prod.map_apply]
    cases q1.2
    · simp only [Bool.false_eq_true, ↓reduceIte, encodeNatWord_val (by omega : 0 < 2 ^ w),
        show (0 : ℕ) ≠ 1 by decide]
    · simp only [↓reduceIte, encodeNatWord_val h1]
  have hopt_len : ∀ u, (optDstU u).length ≤ b := fun u ↦ by
    dsimp only [optDstU, scU, wsU, taggedU]
    rw [List.length_map, List.length_zip, scanListExcl_length, List.length_map, min_self,
      markFirstRuns_length]
    exact hactU_len u
  have hp5_sp : p5.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st4]; rw [packPair_length, flatMap_const_len_length (scU u) _ 2 (fun _ _ ↦ rfl)]
        dsimp only [scU, wsU, taggedU]; rw [scanListExcl_length, List.length_map,
          markFirstRuns_length]
        have := hactU_len u; have := hrest_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st5]; rw [packPair_length,
          flatMap_const_len_length (optDstU u) _ 2 (fun o _ ↦ optWVecEnc_length w 1 o)]
        have := hopt_len u; have := hrest_len u; rw [hS_eq]; omega)
  have hfill := fwSegmentedFillWVec_correct_and_space (k :=
    1) hB hL hmL h2 hL_w hB_w optDstU hopt_len
  let sFl := (2 * 1 + 5) * ((L + 1) * B + 1 + b)
  have hfillW := MPCProtocol.withSaved_run_and_space h1 (by dsimp only [sFl]; omega : sFl < 2 ^ w)
    hfill.2 (saved := restU) (sS := 12 * b + 1) hrest_len
  let filledU : Fin m → List (Option (WVec w 1)) := fun u ↦
    (scanListIncl lastSomeOp
      (rangeProd lastSomeOp none (fun v ↦ (optDstU v).foldl lastSomeOp none) 0 u.val)
      (optDstU u)).map Prod.snd
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((filledU u).flatMap (optWVecEnc w 1)) (restU u)
  have hp6_run : p6.run st5 (2 * L + 6) = st6 := funext fun u ↦ by
    rw [hfillW.1 u, hfill.1 u]; dsimp only [st6, filledU]; rw [List.flatMap_map]
  have hp6_sp : p6.RespectsSpace st5 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hfillW.2 (by rw [hS_eq]; dsimp only [sFl]; omega)
  -- Phase 7: pack `WVec w 13` and verify exact `distArray b assigned13`
  have hfilled_flat : (List.finRange m).flatMap filledU =
      (scanListIncl lastSomeOp none ((List.finRange m).flatMap optDstU)).map Prod.snd := by
    dsimp only [filledU]
    rw [← List.map_flatMap, flatMap_scanListIncl lastSomeOp none lastSomeOp_assoc
      lastSomeOp_none_left lastSomeOp_none_right optDstU]
  have hopt_flat : (List.finRange m).flatMap optDstU =
      (((markFirstRuns keyT allT none).zip
        (scanListExcl (· + ·) 0 ((markFirstRuns keyT allT none).map fun p ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr p.1 p.2))).map fun q ↦
        if q.1.2 then some (min (q.2.2 / (24 * b)) (m - 1)) else none).map
        (Option.map fun d ↦ (⟨[encodeNatWord w d], rfl⟩ : WVec w 1)) := by
    have hzip_f : (List.finRange m).flatMap (fun u ↦ (taggedU u).zip (scU u)) =
        ((List.finRange m).flatMap taggedU).zip ((List.finRange m).flatMap scU) := by
      have haux : ∀ l : List (Fin m), l.flatMap (fun u ↦ (taggedU u).zip (scU u)) =
          (l.flatMap taggedU).zip (l.flatMap scU) := fun l ↦ by
        induction l with
        | nil => rfl
        | cons u t ih =>
          have hl : (taggedU u).length = (scU u).length := by
            dsimp only [scU, wsU]; rw [scanListExcl_length, List.length_map]
          simp only [List.flatMap_cons, List.zip_append hl, ih]
      exact haux (List.finRange m)
    dsimp only [optDstU]
    rw [← List.map_flatMap, hzip_f, htagged_flat, hscU_flat, hws_flat, List.map_map]
    refine List.map_congr_left fun q _ ↦ ?_
    simp only [Function.comp_apply]
    cases q.1.2 <;> rfl
  have hscan_map_opt : ∀ {α β : Type} (f : α → β) (l : List (Option α)) (initO : Option α),
      (scanListIncl lastSomeOp (initO.map f) (l.map (Option.map f))).map Prod.snd =
      ((scanListIncl lastSomeOp initO l).map Prod.snd).map (Option.map f) := by
    intro α β f l; induction l with
    | nil => intro _; simp [scanListIncl_nil]
    | cons o t ih =>
      intro initO
      have hlast : lastSomeOp (initO.map f) (o.map f) = (lastSomeOp initO o).map f := by
        cases o with
        | none => simp [lastSomeOp_none_right]
        | some y => simp [lastSomeOp_some_right]
      simp only [List.map_cons, scanListIncl_cons, hlast, ih]
  let decDst : Option (WVec w 1) → Fin (2 ^ w) := fun o ↦
    match o with
    | some v => match v.toList with | [d] => d | _ => encodeNatWord w 0
    | none => encodeNatWord w 0
  have hp7_run : p7.run st6 1 = fun u ↦
      (distArray b (fun i : Fin assigned13.length ↦ assigned13[i.val]) u).flatMap WVec.toList := by
    have hchunk_len : ∀ u, (filledU u).length = (actU u).length := fun u ↦ by
      dsimp only [filledU, optDstU, scU, wsU, taggedU]
      rw [List.length_map, scanListIncl_length, List.length_map, List.length_zip,
        scanListExcl_length, List.length_map, min_self, markFirstRuns_length]
    let outVecsU : Fin m → List (WVec w 13) := fun u ↦
      ((((actU u).map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr)).zip
        (isFWU u)).zip ((filledU u).map decDst)).map fun p ↦
          match p.1.1.toList with
          | [wI, wJ, wq, r0L, r0H, r1L, r1H, c0L, c0H, c1L, c1H] =>
            wvec13 wI wJ wq p.1.2 p.2 r0L r0H r1L r1H c0L c0H c1L c1H
          | _ => WVec.zero w 13
    have hout_flat : (List.finRange m).flatMap outVecsU = assigned13 := by
      have hzip_u : ∀ l : List (Fin m),
          l.flatMap outVecsU =
            ((((l.flatMap actU).map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr)).zip
              ((l.flatMap taggedU).map fun p ↦ encodeNatWord w (if p.2 then 1 else 0))).zip
              ((l.flatMap filledU).map decDst)).map fun p ↦
                match p.1.1.toList with
                | [wI, wJ, wq, r0L, r0H, r1L, r1H, c0L, c0H, c1L, c1H] =>
                  wvec13 wI wJ wq p.1.2 p.2 r0L r0H r1L r1H c0L c0H c1L c1H
                | _ => WVec.zero w 13 := by
        intro l; induction l with
        | nil => simp
        | cons u t ih =>
          have h1' :
              ((actU u).map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr)).length =
              ((taggedU u).map fun p ↦ encodeNatWord w (if p.2 then 1 else 0)).length := by
            dsimp only [taggedU]; rw [List.length_map, List.length_map, markFirstRuns_length]
          have h2' : (((actU u).map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr)).zip
              ((taggedU u).map fun p ↦ encodeNatWord w (if p.2 then 1 else 0))).length =
              ((filledU u).map decDst).length := by
            rw [List.length_zip, h1', min_self, List.length_map, List.length_map,
              markFirstRuns_length, hchunk_len u]
          simp only [List.flatMap_cons, List.map_append, List.zip_append h1', List.zip_append h2']
          rw [ih]
      rw [hzip_u, distArray_flatMap_getElem hb hact_len_le, htagged_flat, hfilled_flat, hopt_flat]
      let opts0 : List (Option ℕ) :=
        ((markFirstRuns keyT allT none).zip
          (scanListExcl (· + ·) 0 ((markFirstRuns keyT allT none).map fun p ↦
            tripleWeightVal G w M h n cutCol cutRow rowArr colArr p.1 p.2))).map fun q ↦
          if q.1.2 then some (min (q.2.2 / (24 * b)) (m - 1)) else none
      have hmap_f := hscan_map_opt (fun d ↦ (⟨[encodeNatWord w d], rfl⟩ : WVec w 1)) opts0 none
      simp only [Option.map_none] at hmap_f
      rw [hmap_f, List.map_map]
      have hdec_eq : (List.map (decDst ∘ Option.map fun d ↦ (⟨[encodeNatWord w d], rfl⟩ : WVec w 1))
          ((scanListIncl lastSomeOp none opts0).map Prod.snd)) =
          ((scanListIncl lastSomeOp none opts0).map fun p ↦ p.2.getD 0).map (encodeNatWord w) := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun p _ ↦ ?_
        rcases p with ⟨p1, p2⟩; cases p2 <;> rfl
      rw [hdec_eq]
      dsimp only [assigned13, assigned]; rw [assignedTripleList_eq]
      refine List.ext_getElem (by simp [allT, opts0, markFirstRuns_length, scanListIncl_length,
        scanListExcl_length])
        fun i h1' h2' ↦ ?_
      have hi_all : i < allT.length := by
        simp only [List.length_map, List.length_zip, markFirstRuns_length, scanListIncl_length,
          scanListExcl_length, min_self] at h2'
        exact h2'
      simp only [List.getElem_map, List.getElem_zip]
      have hfst :
          ((markFirstRuns keyT allT none)[i]'(by rw [markFirstRuns_length]; exact hi_all)).1 =
          allT[i]'hi_all := by
        have hmap_fst : (markFirstRuns keyT allT none).map Prod.fst = allT := by
          have haux : ∀ (l : List (Fin M × Fin M × Fin h)) (pr : Option (Fin M × Fin M)),
              (markFirstRuns keyT l pr).map Prod.fst = l := fun l ↦ by
            induction l with
            | nil => intro _; rfl
            | cons a t ih => intro _; simp [markFirstRuns_cons, ih]
          exact haux allT none
        have := congrArg (fun l ↦ l[i]?) hmap_fst
        rw [List.getElem?_map,
          List.getElem?_eq_getElem (by rw [markFirstRuns_length]; exact hi_all),
          List.getElem?_eq_getElem hi_all] at this
        exact Option.some.inj this
      dsimp only [keyT, allT, opts0] at hfst ⊢
      simp only [activeTripleEntry11_eq, wvec11_toList, assignedTripleEntry13_eq, hfst]
    have hout_eq_dist : ∀ u, outVecsU u =
        distArray b (fun i : Fin assigned13.length ↦ assigned13[i.val]) u := fun u ↦ by
      rw [distArray_eq_drop_take hb, List.ofFn_getElem, ← hout_flat]
      have hlen_u : ∀ v : Fin m, (outVecsU v).length = (actU v).length := fun v ↦ by
        dsimp only [outVecsU, isFWU, taggedU]
        rw [List.length_map, List.length_zip, List.length_zip, List.length_map, List.length_map,
          List.length_map, markFirstRuns_length, hchunk_len v, min_self, min_self]
      have hlen_prefix : (((List.finRange m).take u.val).flatMap outVecsU).length =
          min (u.val * b) allT.length := by
        have h1' : (((List.finRange m).take u.val).flatMap outVecsU).length =
            (((List.finRange m).take u.val).flatMap actU).length := by
          generalize (List.finRange m).take u.val = ls
          induction ls with | nil => rfl | cons v t ih => simp [hlen_u v, ih]
        rw [h1']
        have haux : ∀ k ≤ m, (((List.finRange m).take k).flatMap actU).length =
            min (k * b) allT.length := by
          intro k hk; induction k with
          | zero => simp
          | succ k ih =>
            have htk : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
              rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
                List.getElem_finRange]; simp only [Fin.cast_mk]
            rw [htk, List.flatMap_append, List.flatMap_singleton, List.length_append, ih (by omega)]
            have hd : (actU ⟨k, hk⟩).length = min b (allT.length - k * b) := by
              dsimp only [actU]; rw [distArray_eq_drop_take hb, List.ofFn_getElem]; simp
            rw [hd]
            have : (k + 1) * b = k * b + b := by ring
            omega
        exact haux u.val (le_of_lt u.isLt)
      have hfr : List.finRange m =
          (List.finRange m).take u.val ++ [u] ++ (List.finRange m).drop (u.val + 1) := by
        conv_lhs => rw [← List.take_append_drop (u.val + 1) (List.finRange m)]
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some,
          List.getElem_finRange]; simp only [Fin.cast_mk, Fin.eta]
      conv_rhs => rw [hfr]
      simp only [List.flatMap_append, List.flatMap_singleton]
      by_cases hub : u.val * b ≤ allT.length
      · have hp_eq : (((List.finRange m).take u.val).flatMap outVecsU).length = u.val * b := by
          rw [hlen_prefix]; exact Nat.min_eq_left hub
        rw [List.append_assoc, List.drop_left' hp_eq]
        by_cases hfull : u.val * b + b ≤ allT.length
        · have hlu : (outVecsU u).length = b := by
            rw [hlen_u u]; dsimp only [actU]; rw [distArray_eq_drop_take hb, List.ofFn_getElem]
            simp; omega
          rw [List.take_left' hlu]
        · have hnil_drop : (((List.finRange m).drop (u.val + 1)).flatMap outVecsU) = [] := by
            rw [List.flatMap_eq_nil_iff]; intro v hv
            rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
            simp only [List.getElem_drop, List.getElem_finRange]
            rw [← List.length_eq_zero_iff, hlen_u]
            dsimp only [actU]; rw [distArray_eq_drop_take hb, List.ofFn_getElem]
            have hge : allT.length ≤ (u.val + 1 + i) * b := by
              have : (u.val + 1) * b = u.val * b + b := by ring
              have : (u.val + 1) * b ≤ (u.val + 1 + i) * b := Nat.mul_le_mul_right b (by omega)
              omega
            simp; omega
          rw [hnil_drop, List.append_nil,
            List.take_of_length_le (by rw [hlen_u u]; exact hactU_len u)]
      · have hlu0 : outVecsU u = [] := by
          rw [← List.length_eq_zero_iff, hlen_u u]
          dsimp only [actU]; rw [distArray_eq_drop_take hb, List.ofFn_getElem]; simp; omega
        have htot_le : (((List.finRange m).take u.val).flatMap outVecsU ++ outVecsU u ++
            ((List.finRange m).drop (u.val + 1)).flatMap outVecsU).length ≤ u.val * b := by
          have : (((List.finRange m).take u.val).flatMap outVecsU ++ outVecsU u ++
              ((List.finRange m).drop (u.val + 1)).flatMap outVecsU) = assigned13 := by
            rw [← hout_flat]; conv_rhs => rw [hfr]
            simp only [List.flatMap_append, List.flatMap_singleton]
          rw [this]; dsimp only [assigned13, assigned]; rw [assignedTripleList_eq]
          dsimp only [allT] at hub
          simp [markFirstRuns_length, scanListIncl_length, scanListExcl_length]; omega
        rw [List.drop_eq_nil_of_le htot_le, List.take_nil, hlu0]
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st6]
    have hfl_lt : ((filledU u).flatMap (optWVecEnc w 1)).length < 2 ^ w := by
      rw [flatMap_const_len_length (filledU u) _ 2 (fun o _ ↦ optWVecEnc_length w 1 o),
        hchunk_len u]
      have := hactU_len u; omega
    have hisf_lt : (isFWU u).length < 2 ^ w := by
      dsimp only [isFWU, taggedU]; rw [List.length_map, markFirstRuns_length]
      have := hactU_len u; omega
    rw [unpackPair_packPair hfl_lt]; dsimp only []
    dsimp only [restU]; rw [unpackPair_packPair hisf_lt]; dsimp only []
    have hdec_f : decodeStream 2 (by omega) (optWVecDec w 1)
      ((filledU u).flatMap (optWVecEnc w 1)) =
        filledU u :=
      decodeStream_flatMap_enc_of_good 2 (by omega) (fun _ ↦ True) (optWVecEnc w 1)
        (optWVecDec w 1) (optWVecEnc_length w 1) (fun o _ ↦ optWVecDec_optWVecEnc h1 o) _
        (fun _ _ ↦ trivial)
    dsimp only [init]; rw [hdec_f, decodeStream_wvec (by omega), hact11_eq u, ← hout_eq_dist u]
    dsimp only [outVecsU]; rw [List.flatMap_map]
    refine List.flatMap_congr fun p _ ↦ ?_
    rcases p with ⟨⟨⟨l, hl⟩, bW⟩, dW⟩
    match l, hl with
    | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], _ => rfl
  have hp7_sp : p7.RespectsSpace st6 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st6]; rw [packPair_length,
          flatMap_const_len_length (filledU u) _ 2 (fun o _ ↦ optWVecEnc_length w 1 o)]
        have hlen : (filledU u).length ≤ b := by
          dsimp only [filledU]; rw [List.length_map, scanListIncl_length]; exact hopt_len u
        have := hrest_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp7_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb
          (fun i : Fin assigned13.length ↦ assigned13[i.val]) u
        rw [hS_eq]; omega)
  have hRsplit : R = 1 + (3 + (1 + ((2 * L + 6) + (1 + ((2 * L + 6) + 1))))) := by
    dsimp only [R, binPackRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold binPackAssignedProto
    change (p1.seq 1 (p2.seq 3 (p3.seq 1 (p4.seq (2 * L + 6)
      (p5.seq 1 (p6.seq (2 * L + 6) p7)))))).run init _ u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, MPCProtocol.run_seq, hp3_run,
      MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run, MPCProtocol.run_seq, hp6_run,
      hp7_run]
  · rw [hRsplit]; dsimp only [P]; unfold binPackAssignedProto
    change (p1.seq 1 (p2.seq 3 (p3.seq 1 (p4.seq (2 * L + 6)
      (p5.seq 1 (p6.seq (2 * L + 6) p7)))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    refine MPCProtocol.respectsSpace_seq hp3_sp ?_; rw [hp3_run]
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    refine MPCProtocol.respectsSpace_seq hp5_sp ?_; rw [hp5_run]
    refine MPCProtocol.respectsSpace_seq hp6_sp ?_; rw [hp6_run]
    exact hp7_sp

/-- End-to-end correctness and space bound for `unitMongeAssignSubgridsProto`. -/
theorem unitMongeAssignSubgrids_correct_and_space {h H G qG b B L w : ℕ}
    (hh : 2 ≤ h) (hH4 : 4 ≤ H) (hb : 0 < b) (hG : 0 < G) (hqG : 1 ≤ qG) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs_rest : List ℕ) (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h25n_w : 25 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : assignSubgridsSpace B L b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
    have hH : 0 < h := by omega
    have hB_blk : 0 < B_blk :=
      Nat.mul_pos (prod_pos_of_ge_one cs_rest fun c hc ↦ hcs1 c (List.mem_cons_of_mem h hc)) hb
    have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
    let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let uP : Equiv.Perm (Fin n) := eN.trans ((unionPerm hB_blk σA' σB').trans eN.symm)
    let rC : Fin n → Fin h := fun r ↦ rowColor σA' (eN r)
    let cC : Fin n → Fin h := fun c ↦ colColor σB' (eN c)
    let rowArr := sortedColorVec w uP rC
    let colArr := sortedColorVec w uP.symm cC
    let cutCol : Fin (M + 1) → Fin h → ℕ := fun J k ↦
      optCutFromCmp h (h * B_blk) (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k
    let cutRow : Fin (M + 1) → Fin h → ℕ := fun I k ↦
      optCutFromCmp h (h * B_blk) (cmpRow hB_blk σA' σB' (subgridBound (h * B_blk) G I.val)) k
    let allT := activeTripleList hH hB_blk σA' σB' G M
    let active7 : List (WVec w 7) := allT.map (activeTripleEntry G w M h cutCol cutRow)
    let assigned := assignedTripleList hH hB_blk σA' σB' G M m b w n cutCol cutRow rowArr colArr
    let assigned13 : List (WVec w 13) :=
      assigned.map (assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr)
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b (fun i : Fin active7.length ↦ active7[i.val]) u).flatMap WVec.toList)
        (packPair w ((distArray b rowArr u).flatMap WVec.toList)
          ((distArray b colArr u).flatMap WVec.toList))
    let P := unitMongeAssignSubgridsProto h b B L w cs hcs1
    let R := assignSubgridsRounds cs.length L
    let S := assignSubgridsSpace B L b
    (∀ u : Fin m, P.run init R u =
      (distArray b (fun i : Fin assigned13.length ↦ assigned13[i.val]) u).flatMap WVec.toList) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1 m n M B_blk hH hB_blk hEqN eN σA' σB' uP rC cC rowArr colArr cutCol cutRow
    allT active7 assigned assigned13 init P R S
  have hq2 : 2 * (qG + 1) * h ≤ b := by
    have h1 : 2 * (qG + 1) * h ≤ 2 * (qG + 1) * h * h := Nat.le_mul_of_pos_right _ hH
    have h2 : 2 * (qG + 1) * h * h ≤ 2 * (qG + 1) * h * h * H :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hatt := attach8ColorRanks_correct_and_space hh hb hB hL hbEq hq2 cs_rest hcs hmL
    h10 hL_w hB_w (by omega) hS_w σA σB
  have hbp := binPackAssigned_correct_and_space hh hH4 hb hG hqG hB hL hbEq hq_fit cs_rest
    (fun c hc ↦ le_trans (by omega) (hcs c (List.mem_cons_of_mem h hc)).1) hmL h10 hL_w hB_w
    h25n_w (by dsimp only [assignSubgridsSpace] at hS_w; dsimp only [binPackSpace]; omega) σA σB
  let active11 : List (WVec w 11) :=
    allT.map (activeTripleEntry11 G w M h n cutCol cutRow rowArr colArr)
  let mid : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (distArray b (fun i : Fin active11.length ↦ active11[i.val]) u).flatMap WVec.toList
  have hatt1 : (attach8ColorRanksProto b B L w cs hcs1).run init
      (attachRanksRounds cs.length L) = mid := funext hatt.1
  have hatt2 : (attach8ColorRanksProto b B L w cs hcs1).RespectsSpace init
      (attachRanksRounds cs.length L) S := hatt.2
  have hbp1 : ∀ u, (binPackAssignedProto h b B L w cs hcs1).run mid (binPackRounds L) u =
      (distArray b (fun i : Fin assigned13.length ↦ assigned13[i.val]) u).flatMap WVec.toList :=
    hbp.1
  have hbp2 : (binPackAssignedProto h b B L w cs hcs1).RespectsSpace mid
      (binPackRounds L) (binPackSpace B L b) := hbp.2
  have hRsplit : R = attachRanksRounds cs.length L + binPackRounds L := by
    dsimp only [R, assignSubgridsRounds, attachRanksRounds, binPackRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeAssignSubgridsProto
    rw [MPCProtocol.run_seq, hatt1]; exact hbp1 u
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeAssignSubgridsProto
    refine MPCProtocol.respectsSpace_seq hatt2 ?_; rw [hatt1]
    exact MPCProtocol.respectsSpace_mono hbp2 (by
      dsimp only [S, assignSubgridsSpace, binPackSpace]; omega)

end AssignSubgridsProtocols

end Papers.arxiv_2404_13486
