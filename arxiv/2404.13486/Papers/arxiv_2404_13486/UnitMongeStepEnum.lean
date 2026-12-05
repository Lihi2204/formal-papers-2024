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

public import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Active Subgrid Enumeration — Row Phase and Sorting

This module completes the active `(I, J, q)` subgrid enumeration stage of Section 3.3
(`main.tex:623-636`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix
Multiplication, with Applications to LIS* (`arXiv:2404.13486`), attaching pierced-column intervals
from `rowTable`, sorting by `(I, J, q)`, and compacting to `distArray b`.

## Main definitions

- `enumRowsRounds`, `enumActiveRounds`, `enumRowsSpace`, `enumActiveSpace`
- `enumActiveAttachRowsProto`, `unitMongeEnumActiveProto`

## Main results

- `enumActiveAttachRows_correct_and_space`
- `unitMongeEnumActive_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section EnumActiveRows

/-- Round count of `enumActiveAttachRowsProto`. -/
abbrev enumRowsRounds (csLen L : ℕ) : ℕ :=
  3 * colSortRounds csLen + 6 * L + 44

/-- Round count of `unitMongeEnumActiveProto`. -/
abbrev enumActiveRounds (csLen L : ℕ) : ℕ :=
  5 * colSortRounds csLen + 16 * L + 96

/-- Equational formula for `enumActiveRounds`. -/
theorem enumActiveRounds_eq (csLen L : ℕ) :
    enumActiveRounds csLen L = 5 * colSortRounds csLen + 16 * L + 96 := by rfl

/-- Space bound of `enumActiveAttachRowsProto`. -/
abbrev enumRowsSpace (B L b : ℕ) : ℕ :=
  36 * ((L + 1) * B + 2) + 450 * b + 8

/-- Overall space bound of `unitMongeEnumActiveProto`. -/
abbrev enumActiveSpace (B L b : ℕ) : ℕ :=
  72 * ((L + 1) * B + 2) + 460 * b + 18

/-- Equational formula for `enumActiveSpace`. -/
theorem enumActiveSpace_eq (B L b : ℕ) :
    enumActiveSpace B L b = 72 * ((L + 1) * B + 2) + 460 * b + 18 := by rfl


/-- Phase 2 of active-subgrid enumeration: given `packPair w rowTableW colResW`, looks up
`cutT = cutRow I q` and `cutB = cutRow (I + 1) q`, attaches `[cLo, cHi)`, sorts `WVec w 7` by
`(I, J, q)`, and compacts to exact `distArray b` layout. -/
def enumActiveAttachRowsProto (h G qG b B L w : ℕ)
    (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let bT := (qG + 1) * h
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (rowW, colResW) := unpackPair mem
    let items := decodeStream 5 (by omega) (WVec.ofList? 5) colResW
    let reqs3 := items.flatMap fun v ↦
      match v.toList with
      | [wI, _, wq, _, _] => encodeNatWord w (wI.val * h + wq.val) :: v.toList
      | _ => []
    packPair w (packPair w rowW reqs3) rowW
  let p2 := (fwMultiLookupWVec 2 5 (by omega) (by omega) cs hcs1 B L bT (6 * b) w).withSaved Rlk
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (ans3W, rowW) := unpackPair mem
    let ans3 := decodeStream 7 (by omega) (WVec.ofList? 7) ans3W
    let reqs4 := ans3.flatMap fun v ↦
      match v.toList with
      | [wI, wJ, wq, wrLo, wrHi, wCutT, _] =>
        encodeNatWord w ((wI.val + 1) * h + wq.val) ::
          (wvec6 wI wJ wq wrLo wrHi wCutT).toList
      | _ => []
    packPair w rowW reqs4
  let p4 := fwMultiLookupWVec 2 6 (by omega) (by omega) cs hcs1 B L bT (8 * b) w
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ ans4W ↦
    let ans4 := decodeStream 8 (by omega) (WVec.ofList? 8) ans4W
    ans4.flatMap fun v ↦
      match v.toList with
      | [wI, wJ, wq, wrLo, wrHi, wCutT, wCutB, _] =>
        let cLo := max (wJ.val * G) (wCutB.val - 1)
        let cHi := max cLo (min ((wJ.val + 1) * G) wCutT.val)
        (wvec7 wI wJ wq wrLo wrHi (encodeNatWord w cLo) (encodeNatWord w cHi)).toList
      | _ => []
  let p6 := fwSortWVec 7 (8 * b) w (by omega) cs hcs1
  let p7 := mpcCompactWVec 7 m B L b w (by omega)
  p1.seq 1 <| p2.seq (Rlk + 2) <| p3.seq 1 <| p4.seq Rlk <|
    p5.seq 1 <| p6.seq (colSortRounds cs.length + 4) p7

/-- Full active-subgrid enumeration protocol: given `packPair w colTableW rowTableW`, outputs
exact `(distArray b activeArr u).flatMap WVec.toList` sorted canonically by `(I, J, q)`. -/
def unitMongeEnumActiveProto (h G qG b B L w : ℕ)
    (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let phase1 := (enumActiveFromColsProto h G qG b B L w cs hcs1).withSaved
    (enumColsRounds cs.length L)
  let swap : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colResW, rowW) := unpackPair mem
    packPair w rowW colResW
  let phase2 := enumActiveAttachRowsProto h G qG b B L w cs hcs1
  phase1.seq (enumColsRounds cs.length L + 2) (swap.seq 1 phase2)


/-- Correctness and space bound for `enumActiveAttachRowsProto`. -/
theorem enumActiveAttachRows_correct_and_space {h G qG b B L w : ℕ}
    (hh : 2 ≤ h) (hb : 0 < b) (hG : 0 < G) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h ≤ b)
    (cs_rest : List ℕ) (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h8n_w : 8 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : enumRowsSpace B L b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b)))
    (colRes : Fin (h :: cs_rest).prod → List (WVec w 5))
    (hcolRes_len : ∀ u, (colRes u).length ≤ 4 * b)
    (hcolRes_perm :
      let cs := h :: cs_rest
      let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
      let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
      have hB_blk : 0 < B_blk :=
        Nat.mul_pos (prod_pos_of_ge_one cs_rest fun c hc ↦ hcs1 c (List.mem_cons_of_mem h hc)) hb
      have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
      let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
      let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
      let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
      let cutCol : Fin (M + 1) → Fin h → ℕ := fun J k ↦
        optCutFromCmp h (h * B_blk) (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k
      ((List.finRange m).flatMap colRes).Perm
        ((activeTripleList (by omega) hB_blk σA' σB' G M).map fun t ↦
          let I := t.1; let J := t.2.1; let q := t.2.2
          let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
          let rLo := max (I.val * G) (cutR - 1)
          let rHi := max rLo (min ((I.val + 1) * G) cutL)
          wvec5 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
            (encodeNatWord w rLo) (encodeNatWord w rHi))) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
    have hB_blk : 0 < B_blk :=
      Nat.mul_pos (prod_pos_of_ge_one cs_rest fun c hc ↦ hcs1 c (List.mem_cons_of_mem h hc)) hb
    have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
    let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let cutCol : Fin (M + 1) → Fin h → ℕ := fun J k ↦
      optCutFromCmp h (h * B_blk) (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k
    let cutRow : Fin (M + 1) → Fin h → ℕ := fun I k ↦
      optCutFromCmp h (h * B_blk) (cmpRow hB_blk σA' σB' (subgridBound (h * B_blk) G I.val)) k
    let deltaRow : Fin (M + 1) → Fin h → ℤ := fun I k ↦
      if hk : k.val + 1 < h then
        blockDelta hB_blk σA' σB' k ⟨k.val + 1, hk⟩
          (subgridBound (h * B_blk) G I.val) (clampFin (h * B_blk) (cutRow I k - 1))
      else 0
    let rowTable : Fin ((M + 1) * h) → WVec w 2 := fun idx ↦
      let I : Fin (M + 1) :=
        ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (M + 1) h ▸ idx.isLt)⟩
      let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
      wvec2 (encodeNatWord w (cutRow I k)) (encodeBiasInt w n (deltaRow I k))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray ((qG + 1) * h) rowTable u).flatMap WVec.toList)
        ((colRes u).flatMap WVec.toList)
    let activeEntries : List (WVec w 7) :=
      (activeTripleList (by omega) hB_blk σA' σB' G M).map
        (activeTripleEntry G w M h cutCol cutRow)
    let R := enumRowsRounds cs.length L
    let S := enumRowsSpace B L b
    let P := enumActiveAttachRowsProto h G qG b B L w cs hcs1
    (∀ u : Fin m, P.run init R u =
      (distArray b (fun i : Fin activeEntries.length ↦ activeEntries[i.val]) u).flatMap
        WVec.toList) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1 m n M B_blk hB_blk hEqN eN σA' σB' cutCol cutRow deltaRow rowTable init
    activeEntries R S P
  have hH : 0 < h := by omega
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hMG : M * G = h * B_blk := by rw [← hEqN]; dsimp only [n, M]; rw [hbEq]; ring
  have h8n_w' : 8 * n + 2 < 2 ^ w := h8n_w
  have hS_eq : S = 36 * ((L + 1) * B + 2) + 450 * b + 8 := rfl
  have hS_w' : 36 * ((L + 1) * B + 2) + 450 * b + 8 < 2 ^ w := hS_w
  let bT := (qG + 1) * h
  have hbT : 0 < bT := Nat.mul_pos (Nat.succ_pos qG) hH
  have h2bT : 2 * bT ≤ b := by
    have : 2 * ((qG + 1) * h) = 2 * (qG + 1) * h := by ring
    dsimp only [bT]; omega
  have hbT_le : bT ≤ b := by omega
  have hnT_le : (M + 1) * h ≤ m * bT := by
    have h1' : M + 1 ≤ m * (qG + 1) := by
      have : m * (qG + 1) = m * qG + m := by ring
      dsimp only [M]; omega
    calc (M + 1) * h ≤ (m * (qG + 1)) * h := Nat.mul_le_mul_right h h1'
      _ = m * bT := by dsimp only [bT]; ring
  have hnT_w : (M + 1) * h < 2 ^ w := by
    have : m * bT ≤ m * b := Nat.mul_le_mul_left m hbT_le
    omega
  have hM_le_n : M ≤ n := by have := Nat.le_mul_of_pos_right M hG; omega
  have hh_w : h < 2 ^ w := by
    have h1' : h ≤ bT := Nat.le_mul_of_pos_left h (Nat.succ_pos qG)
    have h2' : b ≤ n := Nat.le_mul_of_pos_left b hm; omega
  have hcutR_le : ∀ I k, cutRow I k ≤ n + 1 := fun I k ↦ by
    have h1' := optCutFromCmp_le h (h * B_blk)
      (cmpRow hB_blk σA' σB' (subgridBound (h * B_blk) G I.val)) k
    dsimp only [cutRow]; omega
  have hM_w : M ≤ 2 ^ w := by omega
  have hcutR_w : ∀ I k, cutRow I k < 2 ^ w := fun I k ↦ lt_of_le_of_lt (hcutR_le I k) (by omega)
  let rowW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray bT rowTable u).flatMap WVec.toList
  have hrowW_len : ∀ u, (rowW u).length ≤ 2 * b := fun u ↦ by
    dsimp only [rowW]; rw [length_flatMap_wvec]
    have h1' := distArray_length_le hbT rowTable u
    change 2 * (distArray bT rowTable u).length ≤ 2 * b; omega
  have hrowIdx_val : ∀ (I : Fin (M + 1)) (q : Fin h),
      rowTable ⟨I.val * h + q.val, by
        have h1' : (I.val + 1) * h ≤ (M + 1) * h := Nat.mul_le_mul_right h I.isLt
        have h2' : (I.val + 1) * h = I.val * h + h := by ring
        have h3' := q.isLt; omega⟩ =
      wvec2 (encodeNatWord w (cutRow I q)) (encodeBiasInt w n (deltaRow I q)) := by
    intro I q
    dsimp only [rowTable]
    have hdiv : (I.val * h + q.val) / h = I.val := by
      rw [mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt q.isLt, add_zero]
    have hmod : (I.val * h + q.val) % h = q.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    have hI : ∀ hlt : (I.val * h + q.val) / h < M + 1,
        (⟨(I.val * h + q.val) / h, hlt⟩ : Fin (M + 1)) = I := fun _ ↦ Fin.ext hdiv
    have hq : ∀ hlt : (I.val * h + q.val) % h < h,
        (⟨(I.val * h + q.val) % h, hlt⟩ : Fin h) = q := fun _ ↦ Fin.ext hmod
    simp only [hI, hq]
  have hcs6b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 6 * b :=
    fun c hc ↦ ⟨(hcs c hc).1, le_trans (hcs c hc).2 (by omega)⟩
  have hcs8b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 8 * b :=
    fun c hc ↦ ⟨(hcs c hc).1, le_trans (hcs c hc).2 (by omega)⟩
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (rW, colResW) := unpackPair mem
    let items := decodeStream 5 (by omega) (WVec.ofList? 5) colResW
    let reqs3 := items.flatMap fun v ↦
      match v.toList with
      | [wI, _, wq, _, _] => encodeNatWord w (wI.val * h + wq.val) :: v.toList
      | _ => []
    packPair w (packPair w rW reqs3) rW
  let p2 := (fwMultiLookupWVec 2 5 (by omega) (by omega) cs hcs1 B L bT (6 * b) w).withSaved Rlk
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (ans3W, rW) := unpackPair mem
    let ans3 := decodeStream 7 (by omega) (WVec.ofList? 7) ans3W
    let reqs4 := ans3.flatMap fun v ↦
      match v.toList with
      | [wI, wJ, wq, wrLo, wrHi, wCutT, _] =>
        encodeNatWord w ((wI.val + 1) * h + wq.val) ::
          (wvec6 wI wJ wq wrLo wrHi wCutT).toList
      | _ => []
    packPair w rW reqs4
  let p4 := fwMultiLookupWVec 2 6 (by omega) (by omega) cs hcs1 B L bT (8 * b) w
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ ans4W ↦
    let ans4 := decodeStream 8 (by omega) (WVec.ofList? 8) ans4W
    ans4.flatMap fun v ↦
      match v.toList with
      | [wI, wJ, wq, wrLo, wrHi, wCutT, wCutB, _] =>
        let cLo := max (wJ.val * G) (wCutB.val - 1)
        let cHi := max cLo (min ((wJ.val + 1) * G) wCutT.val)
        (wvec7 wI wJ wq wrLo wrHi (encodeNatWord w cLo) (encodeNatWord w cHi)).toList
      | _ => []
  let p6 := fwSortWVec 7 (8 * b) w (by omega) cs hcs1
  let p7 := mpcCompactWVec 7 m B L b w (by omega)
  have hcolRes_valid : ∀ u : Fin m, ∀ v ∈ colRes u,
      ∃ t : Fin M × Fin M × Fin h,
        let I := t.1; let J := t.2.1; let q := t.2.2
        let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
        let rLo := max (I.val * G) (cutR - 1)
        let rHi := max rLo (min ((I.val + 1) * G) cutL)
        v = wvec5 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
          (encodeNatWord w rLo) (encodeNatWord w rHi) := by
    intro u v hv
    have hmem : v ∈ (List.finRange m).flatMap colRes :=
      List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hv⟩
    rw [hcolRes_perm.mem_iff] at hmem
    rcases List.mem_map.mp hmem with ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  -- Step 1 & 2: lookup `rowTable (I * h + q)`
  let toReq3 : WVec w 5 → Fin ((M + 1) * h) × WVec w 5 := fun v ↦
    match v.toList with
    | [wI, _, wq, _, _] =>
      let idxVal := wI.val * h + wq.val
      let idx : Fin ((M + 1) * h) :=
        if hlt : idxVal < (M + 1) * h then ⟨idxVal, hlt⟩ else ⟨0, Nat.mul_pos (Nat.succ_pos M) hH⟩
      (idx, v)
    | _ => (⟨0, Nat.mul_pos (Nat.succ_pos M) hH⟩, WVec.zero w 5)
  let reqs3 : Fin m → List (Fin ((M + 1) * h) × WVec w 5) := fun u ↦ (colRes u).map toReq3
  have hreqs3_len : ∀ u, (reqs3 u).length ≤ 4 * b := fun u ↦ by
    dsimp only [reqs3]; rw [List.length_map]; exact hcolRes_len u
  have htoReq3_valid : ∀ (I J : Fin M) (q : Fin h) (d1 d2 : Fin (2 ^ w)),
      let v := wvec5 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val) d1 d2
      toReq3 v = (⟨I.val * h + q.val, by
          have h1' : (I.val + 1) * h ≤ (M + 1) * h :=
            Nat.mul_le_mul_right h (Nat.lt_succ_of_lt I.isLt)
          have h2' : (I.val + 1) * h = I.val * h + h := by ring
          have h3' := q.isLt; omega⟩, v) := by
    intro I J q d1 d2
    have hlt : I.val * h + q.val < (M + 1) * h := by
      have h1' : (I.val + 1) * h ≤ (M + 1) * h := Nat.mul_le_mul_right h (Nat.lt_succ_of_lt I.isLt)
      have h2' : (I.val + 1) * h = I.val * h + h := by ring
      have h3' := q.isLt; omega
    dsimp only [toReq3]
    rw [wvec5_toList]; dsimp only []
    rw [encodeNatWord_val (lt_of_lt_of_le I.isLt hM_w),
      encodeNatWord_val (lt_trans q.isLt hh_w)]
    simp only [hlt, ↓reduceDIte]
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (rowW u)
      ((reqs3 u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList))
      (rowW u)
  have hp1_run : p1.run init 1 = st1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, st1]
    rw [unpackPair_packPair (lt_of_le_of_lt (hrowW_len u) (by omega))]
    dsimp only []; rw [decodeStream_wvec (by omega)]; congr 2
    dsimp only [reqs3]; rw [List.flatMap_map]
    refine List.flatMap_congr fun v hv ↦ ?_
    rcases hcolRes_valid u v hv with ⟨⟨I, J, q⟩, rfl⟩
    rw [htoReq3_valid]
    simp only [wvec5_toList, encodeNatWord_val (lt_of_lt_of_le I.isLt hM_w),
      encodeNatWord_val (lt_trans q.isLt hh_w)]
  have hp1_sp : p1.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [init]; rw [packPair_length, length_flatMap_wvec, length_flatMap_wvec]
                  have h1' := distArray_length_le hbT rowTable u; dsimp only [bT] at h1'
                  have := hcolRes_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp1_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1]; rw [packPair_length, packPair_length,
          flatMap_const_len_length (reqs3 u) _ 6 (fun p _ ↦ by simp [p.2.hlen])]
        have := hrowW_len u; have := hreqs3_len u; rw [hS_eq]; omega)
  have hlk3 := fwMultiLookupWVec_correct_and_space (kVal := 2) (kPay := 5) (by omega) (by omega)
    hB hL hbT (by omega : 0 < 6 * b) ⟨3 * b, by ring⟩ (by omega : bT + 4 * b ≤ 6 * b) cs hcs6b hmL
    hnT_le h2 hL_w hB_w hnT_w (by omega) (by omega)
    (by omega) rowTable reqs3 hreqs3_len
  let sLk3 := 2 * ((2 * 2 + 5) * ((L + 1) * B + 1 + 6 * b) + (2 + 2 + 5) * (6 * b)) + 1
  have hlk3W := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sLk3]; omega : sLk3 < 2 ^ w)
    hlk3.2.2 (saved := rowW) (sS := 2 * b) hrowW_len
  let ans3Vecs : Fin m → List (WVec w 7) := fun u ↦
    decodeStream 7 (by omega) (WVec.ofList? 7)
      ((fwMultiLookupWVec 2 5 (by omega) (by omega) cs hcs1 B L bT (6 * b) w).run
        (fun v ↦ packPair w (rowW v)
          ((reqs3 v).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList))
        Rlk u)
  have hans3_len : ∀ u, (ans3Vecs u).length ≤ 6 * b := fun u ↦ (hlk3.1 u).2
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((ans3Vecs u).flatMap WVec.toList) (rowW u)
  have hp2_run : p2.run st1 (Rlk + 2) = st2 := funext fun u ↦ by rw [hlk3W.1 u, (hlk3.1 u).1]
  have hp2_sp : p2.RespectsSpace st1 (Rlk + 2) S :=
    MPCProtocol.respectsSpace_mono hlk3W.2 (by rw [hS_eq]; dsimp only [sLk3]; omega)
  have hans3_perm : ((List.finRange m).flatMap ans3Vecs).Perm
      ((activeTripleList hH hB_blk σA' σB' G M).map fun t ↦
        let I := t.1; let J := t.2.1; let q := t.2.2
        let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
        let rLo := max (I.val * G) (cutR - 1)
        let rHi := max rLo (min ((I.val + 1) * G) cutL)
        wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
          (encodeNatWord w rLo) (encodeNatWord w rHi)
          (encodeNatWord w (cutRow I.castSucc q)) (encodeBiasInt w n (deltaRow I.castSucc q))) := by
    have h1' := hlk3.2.1
    have h2' : ((List.finRange m).flatMap reqs3).map (fun p ↦ WVec.append p.2 (rowTable p.1)) =
        (((List.finRange m).flatMap colRes).map toReq3).map
          (fun p ↦ WVec.append p.2 (rowTable p.1)) := by
      dsimp only [reqs3]; rw [← List.map_flatMap]
    rw [h2'] at h1'
    refine h1'.trans ((hcolRes_perm.map _).map _ |>.trans (List.Perm.of_eq ?_))
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply, htoReq3_valid]
    have hrow := hrowIdx_val t.1.castSucc t.2.2
    simp only [Fin.val_castSucc] at hrow
    apply WVec.ext
    rw [WVec.append_toList, wvec5_toList, wvec7_toList, hrow, wvec2_toList]; rfl
  have hans3_valid : ∀ u : Fin m, ∀ v ∈ ans3Vecs u,
      ∃ t : Fin M × Fin M × Fin h,
        let I := t.1; let J := t.2.1; let q := t.2.2
        let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
        let rLo := max (I.val * G) (cutR - 1)
        let rHi := max rLo (min ((I.val + 1) * G) cutL)
        v = wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
          (encodeNatWord w rLo) (encodeNatWord w rHi)
          (encodeNatWord w (cutRow I.castSucc q)) (encodeBiasInt w n (deltaRow I.castSucc q)) := by
    intro u v hv
    have hmem : v ∈ (List.finRange m).flatMap ans3Vecs :=
      List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hv⟩
    rw [hans3_perm.mem_iff] at hmem
    rcases List.mem_map.mp hmem with ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  -- Step 3 & 4: lookup `rowTable ((I + 1) * h + q)`
  let toReq4 : WVec w 7 → Fin ((M + 1) * h) × WVec w 6 := fun v ↦
    match v.toList with
    | [wI, wJ, wq, wrLo, wrHi, wCutT, _] =>
      let idxVal := (wI.val + 1) * h + wq.val
      let idx : Fin ((M + 1) * h) :=
        if hlt : idxVal < (M + 1) * h then ⟨idxVal, hlt⟩ else ⟨0, Nat.mul_pos (Nat.succ_pos M) hH⟩
      (idx, wvec6 wI wJ wq wrLo wrHi wCutT)
    | _ => (⟨0, Nat.mul_pos (Nat.succ_pos M) hH⟩, WVec.zero w 6)
  let reqs4 : Fin m → List (Fin ((M + 1) * h) × WVec w 6) := fun u ↦ (ans3Vecs u).map toReq4
  have hreqs4_len : ∀ u, (reqs4 u).length ≤ 6 * b := fun u ↦ by
    dsimp only [reqs4]; rw [List.length_map]; exact (hlk3.1 u).2
  have htoReq4_valid : ∀ (I J : Fin M) (q : Fin h) (d1 d2 d3 d4 : Fin (2 ^ w)),
      let v := wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val)
        (encodeNatWord w q.val) d1 d2 d3 d4
      toReq4 v = (⟨(I.val + 1) * h + q.val, by
          have h1' : (I.val + 1 + 1) * h ≤ (M + 1) * h :=
            Nat.mul_le_mul_right h (Nat.succ_le_succ I.isLt)
          have h2' : (I.val + 1 + 1) * h = (I.val + 1) * h + h := by ring
          have h3' := q.isLt; omega⟩,
        wvec6 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val) d1 d2 d3)
          := by
    intro I J q d1 d2 d3 d4
    have hlt : (I.val + 1) * h + q.val < (M + 1) * h := by
      have h1' : (I.val + 1 + 1) * h ≤ (M + 1) * h :=
        Nat.mul_le_mul_right h (Nat.succ_le_succ I.isLt)
      have h2' : (I.val + 1 + 1) * h = (I.val + 1) * h + h := by ring
      have h3' := q.isLt; omega
    dsimp only [toReq4]
    rw [wvec7_toList]; dsimp only []
    rw [encodeNatWord_val (lt_of_lt_of_le I.isLt hM_w),
      encodeNatWord_val (lt_trans q.isLt hh_w)]
    simp only [hlt, ↓reduceDIte]
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (rowW u) ((reqs4 u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList)
  have hp3_run : p3.run st2 1 = st3 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st2, st3]
    have hl3 := hans3_len u
    rw [unpackPair_packPair (by rw [length_flatMap_wvec]; omega)]
    dsimp only []; rw [decodeStream_wvec (by omega)]; congr 1
    dsimp only [reqs4]; rw [List.flatMap_map]
    refine List.flatMap_congr fun v hv ↦ ?_
    rcases hans3_valid u v hv with ⟨⟨I, J, q⟩, rfl⟩
    rw [htoReq4_valid]
    simp only [wvec7_toList, wvec6_toList, encodeNatWord_val (lt_of_lt_of_le I.isLt hM_w),
      encodeNatWord_val (lt_trans q.isLt hh_w)]
  have hp3_sp : p3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st2]; rw [packPair_length, length_flatMap_wvec]
                  have := hans3_len u; have := hrowW_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3]; rw [packPair_length,
          flatMap_const_len_length (reqs4 u) _ 7 (fun p _ ↦ by simp [p.2.hlen])]
        have := hrowW_len u; have := hreqs4_len u; rw [hS_eq]; omega)
  have hlk4 := fwMultiLookupWVec_correct_and_space (kVal := 2) (kPay := 6) (by omega) (by omega)
    hB hL hbT (by omega : 0 < 8 * b) ⟨4 * b, by ring⟩ (by omega : bT + 6 * b ≤ 8 * b) cs hcs8b hmL
    hnT_le h2 hL_w hB_w hnT_w (by omega) (by omega)
    (by omega) rowTable reqs4 hreqs4_len
  let ans4Vecs : Fin m → List (WVec w 8) := fun u ↦
    decodeStream 8 (by omega) (WVec.ofList? 8) (p4.run st3 Rlk u)
  have hans4_len : ∀ u, (ans4Vecs u).length ≤ 8 * b := fun u ↦ (hlk4.1 u).2
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (ans4Vecs u).flatMap WVec.toList
  have hp4_run : p4.run st3 Rlk = st4 := funext fun u ↦ (hlk4.1 u).1
  have hp4_sp : p4.RespectsSpace st3 Rlk S :=
    MPCProtocol.respectsSpace_mono hlk4.2.2 (by rw [hS_eq]; omega)
  have hans4_perm : ((List.finRange m).flatMap ans4Vecs).Perm
      ((activeTripleList hH hB_blk σA' σB' G M).map fun t ↦
        let I := t.1; let J := t.2.1; let q := t.2.2
        let cutL := cutCol J.castSucc q; let cutR := cutCol J.succ q
        let rLo := max (I.val * G) (cutR - 1)
        let rHi := max rLo (min ((I.val + 1) * G) cutL)
        WVec.append
          (wvec6 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w q.val)
            (encodeNatWord w rLo) (encodeNatWord w rHi) (encodeNatWord w (cutRow I.castSucc q)))
          (wvec2 (encodeNatWord w (cutRow I.succ q)) (encodeBiasInt w n (deltaRow I.succ q)))) := by
    have h1' := hlk4.2.1
    have h2' : ((List.finRange m).flatMap reqs4).map (fun p ↦ WVec.append p.2 (rowTable p.1)) =
        (((List.finRange m).flatMap ans3Vecs).map toReq4).map
          (fun p ↦ WVec.append p.2 (rowTable p.1)) := by
      dsimp only [reqs4]; rw [← List.map_flatMap]
    rw [h2'] at h1'
    refine h1'.trans ((hans3_perm.map _).map _ |>.trans (List.Perm.of_eq ?_))
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply, htoReq4_valid]
    have hrow := hrowIdx_val t.1.succ t.2.2
    simp only [Fin.val_succ] at hrow
    rw [hrow]
  -- Step 5: convert `WVec w 8` to `WVec w 7`
  let to7 : WVec w 8 → WVec w 7 := fun v ↦
    match v.toList with
    | [wI, wJ, wq, wrLo, wrHi, wCutT, wCutB, _] =>
      let cLo := max (wJ.val * G) (wCutB.val - 1)
      let cHi := max cLo (min ((wJ.val + 1) * G) wCutT.val)
      wvec7 wI wJ wq wrLo wrHi (encodeNatWord w cLo) (encodeNatWord w cHi)
    | _ => WVec.zero w 7
  let vecs7 : Fin m → List (WVec w 7) := fun u ↦ (ans4Vecs u).map to7
  have hvecs7_len : ∀ u, (vecs7 u).length ≤ 8 * b := fun u ↦ by
    dsimp only [vecs7]; rw [List.length_map]; exact hans4_len u
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (vecs7 u).flatMap WVec.toList
  have hp5_run : p5.run st4 1 = st5 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st4, st5, vecs7]
    rw [decodeStream_wvec (by omega), List.flatMap_map]
    refine List.flatMap_congr fun v _ ↦ ?_
    rcases v with ⟨l, hl⟩
    match l, hl with
    | [a1, a2, a3, a4, a5, a6, a7, a8], _ => rfl
  have hp5_sp : p5.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st4]; rw [length_flatMap_wvec]
                  have := hans4_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st5]; rw [length_flatMap_wvec]; have := hvecs7_len u; rw [hS_eq]; omega)
  have hvecs7_perm : ((List.finRange m).flatMap vecs7).Perm activeEntries := by
    have h1' : (List.finRange m).flatMap vecs7 = ((List.finRange m).flatMap ans4Vecs).map to7 := by
      dsimp only [vecs7]; rw [← List.map_flatMap]
    rw [h1']
    refine (hans4_perm.map to7).trans (List.Perm.of_eq ?_)
    dsimp only [activeEntries]; rw [List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply, to7, WVec.append_toList, wvec6_toList, wvec2_toList,
      List.cons_append, List.nil_append, activeTripleEntry_eq,
      encodeNatWord_val (lt_of_lt_of_le t.2.1.isLt hM_w),
      encodeNatWord_val (hcutR_w _ _)]
  -- Step 6: `fwSortWVec 7 (8 * b)` produces `activeEntries` identically!
  have hsort := fwSortWVec_correct_and_space (k := 7) (b_sort := 8 * b) (by omega) (by omega)
    ⟨4 * b, by ring⟩ h1 (by omega) cs hcs8b vecs7 hvecs7_len
  let sorted7 := ((List.finRange m).flatMap vecs7).mergeSort (fun x y ↦ decide (x ≤ y))
  have hsorted7_eq : sorted7 = activeEntries := by
    have hperm_s : sorted7.Perm activeEntries := (List.mergeSort_perm _ _).trans hvecs7_perm
    have hpw_s : sorted7.Pairwise (· ≤ ·) :=
      List.Pairwise.imp (fun h' ↦ of_decide_eq_true h')
        (List.pairwise_mergeSort (fun _ _ _ hab hbc ↦ by
          simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
          (fun a c ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a c) _)
    have hpw_a : activeEntries.Pairwise (· ≤ ·) :=
      (pairwise_lt_map_activeTripleEntry hH hB_blk (by omega) hh_w σA' σB' cutCol cutRow).imp
        fun h' ↦ le_of_lt h'
    exact hperm_s.eq_of_pairwise (fun _ _ _ _ h1' h2' ↦ le_antisymm h1' h2') hpw_s hpw_a
  let st6Vecs : Fin m → List (WVec w 7) :=
    distArray (8 * b) (fun i : Fin activeEntries.length ↦ activeEntries[i.val])
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (st6Vecs u).flatMap WVec.toList
  have hp6_run : p6.run st5 (colSortRounds cs.length + 4) = st6 := funext fun u ↦ by
    rw [hsort.1 u]; dsimp only [st6, st6Vecs]; congr 1
    have hdist_eq : ∀ {l₁ l₂ : List (WVec w 7)}, l₁ = l₂ →
        distArray (8 * b) (fun i : Fin l₁.length ↦ l₁[i.val]) u =
          distArray (8 * b) (fun i : Fin l₂.length ↦ l₂[i.val]) u := by
      rintro _ _ rfl; rfl
    exact hdist_eq hsorted7_eq
  have hp6_sp : p6.RespectsSpace st5 (colSortRounds cs.length + 4) S :=
    MPCProtocol.respectsSpace_mono hsort.2 (by rw [hS_eq]; omega)
  -- Step 7: `mpcCompactWVec 7 b`
  have hact_len_le : activeEntries.length ≤ m * b := by
    dsimp only [activeEntries]; rw [List.length_map]
    have h1' := activeTripleList_length_le hH hB_blk σA' σB' G M
    have h2' : (h - 1) * (2 * M - 1) ≤ h * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
    have h3' : h * (2 * M) = m * (2 * qG * h) := by dsimp only [M]; ring
    have h4' : 2 * qG * h ≤ b := by
      have : 2 * qG * h ≤ 2 * (qG + 1) * h := Nat.mul_le_mul_right h (by omega)
      omega
    have h5' : m * (2 * qG * h) ≤ m * b := Nat.mul_le_mul_left m h4'
    omega
  have hst6_flat : (List.finRange m).flatMap st6Vecs = activeEntries :=
    distArray_flatMap_getElem (by omega : 0 < 8 * b)
      (le_trans hact_len_le (Nat.mul_le_mul_left m (by omega)))
  have hcmp := mpcCompactWVec_correct_and_space (k := 7) (b_in := 8 * b) (by omega) hm hB hL hb hmL
    h2 hL_w hB_w (by omega : m * b < 2 ^ w)
    (by omega) st6Vecs
    (fun u ↦ distArray_length_le (by omega) _ u) (by rw [hst6_flat]; exact hact_len_le)
  have hp7_run : p7.run st6 (2 * L + 9) = fun u ↦
      (distArray b (fun i : Fin activeEntries.length ↦ activeEntries[i.val]) u).flatMap
        WVec.toList :=
    funext fun u ↦ by
      rw [hcmp.1 u]; congr 1
      rw [distArray_eq_finRange_b hb, distArray_eq_finRange_b hb]
      refine List.filterMap_congr fun off _ ↦ ?_
      simp [hst6_flat]
  have hp7_sp : p7.RespectsSpace st6 (2 * L + 9) S :=
    MPCProtocol.respectsSpace_mono hcmp.2 (by rw [hS_eq]; omega)
  have hRsplit : R =
    1 + ((Rlk + 2) + (1 + (Rlk + (1 + ((colSortRounds cs.length + 4) + (2 * L + 9)))))) := by
    dsimp only [R, enumRowsRounds, Rlk]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold enumActiveAttachRowsProto
    change (p1.seq 1 (p2.seq (Rlk + 2) (p3.seq 1 (p4.seq Rlk (p5.seq 1
      (p6.seq (colSortRounds cs.length + 4) p7)))))).run init _ u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, MPCProtocol.run_seq, hp3_run,
      MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run, MPCProtocol.run_seq, hp6_run,
      hp7_run]
  · rw [hRsplit]; dsimp only [P]; unfold enumActiveAttachRowsProto
    change (p1.seq 1 (p2.seq (Rlk + 2) (p3.seq 1 (p4.seq Rlk (p5.seq 1
      (p6.seq (colSortRounds cs.length + 4) p7)))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    refine MPCProtocol.respectsSpace_seq hp3_sp ?_; rw [hp3_run]
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    refine MPCProtocol.respectsSpace_seq hp5_sp ?_; rw [hp5_run]
    refine MPCProtocol.respectsSpace_seq hp6_sp ?_; rw [hp6_run]
    exact hp7_sp

/-- End-to-end correctness and space bound for `unitMongeEnumActiveProto`:
from `packPair w colTableW rowTableW`, computes exact `distArray b` of `activeTripleList` mapped
through `activeTripleEntry`. -/
theorem unitMongeEnumActive_correct_and_space {h G qG b B L w : ℕ}
    (hh : 2 ≤ h) (hb : 0 < b) (hG : 0 < G) (hqG : 1 ≤ qG) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h ≤ b)
    (cs_rest : List ℕ) (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h8n_w : 8 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : enumActiveSpace B L b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
    have hB_blk : 0 < B_blk :=
      Nat.mul_pos (prod_pos_of_ge_one cs_rest fun c hc ↦ hcs1 c (List.mem_cons_of_mem h hc)) hb
    have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
    let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let cutCol : Fin (M + 1) → Fin h → ℕ := fun J k ↦
      optCutFromCmp h (h * B_blk) (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k
    let deltaCol : Fin (M + 1) → Fin h → ℤ := fun J k ↦
      if hk : k.val + 1 < h then
        blockDelta hB_blk σA' σB' k ⟨k.val + 1, hk⟩
          (clampFin (h * B_blk) (cutCol J k - 1)) (subgridBound (h * B_blk) G J.val)
      else 0
    let cutRow : Fin (M + 1) → Fin h → ℕ := fun I k ↦
      optCutFromCmp h (h * B_blk) (cmpRow hB_blk σA' σB' (subgridBound (h * B_blk) G I.val)) k
    let deltaRow : Fin (M + 1) → Fin h → ℤ := fun I k ↦
      if hk : k.val + 1 < h then
        blockDelta hB_blk σA' σB' k ⟨k.val + 1, hk⟩
          (subgridBound (h * B_blk) G I.val) (clampFin (h * B_blk) (cutRow I k - 1))
      else 0
    let colTable : Fin ((M + 1) * h) → WVec w 2 := fun idx ↦
      let J : Fin (M + 1) :=
        ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (M + 1) h ▸ idx.isLt)⟩
      let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
      wvec2 (encodeNatWord w (cutCol J k)) (encodeBiasInt w n (deltaCol J k))
    let rowTable : Fin ((M + 1) * h) → WVec w 2 := fun idx ↦
      let I : Fin (M + 1) :=
        ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (M + 1) h ▸ idx.isLt)⟩
      let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
      wvec2 (encodeNatWord w (cutRow I k)) (encodeBiasInt w n (deltaRow I k))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray ((qG + 1) * h) colTable u).flatMap WVec.toList)
        ((distArray ((qG + 1) * h) rowTable u).flatMap WVec.toList)
    let activeEntries : List (WVec w 7) :=
      (activeTripleList (by omega) hB_blk σA' σB' G M).map
        (activeTripleEntry G w M h cutCol cutRow)
    let R := enumActiveRounds cs.length L
    let S := enumActiveSpace B L b
    let P := unitMongeEnumActiveProto h G qG b B L w cs hcs1
    (∀ u : Fin m, P.run init R u =
      (distArray b (fun i : Fin activeEntries.length ↦ activeEntries[i.val]) u).flatMap
        WVec.toList) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1 m n M B_blk hB_blk hEqN eN σA' σB' cutCol deltaCol cutRow deltaRow colTable
    rowTable init activeEntries R S P
  have h1 : 1 < 2 ^ w := by omega
  have hS_eq : S = 72 * ((L + 1) * B + 2) + 460 * b + 18 := rfl
  have hS_w' : 72 * ((L + 1) * B + 2) + 460 * b + 18 < 2 ^ w := hS_w
  let bT := (qG + 1) * h
  have hbT : 0 < bT := Nat.mul_pos (Nat.succ_pos qG) (by omega)
  have h2bT : 2 * bT ≤ b := by
    have : 2 * ((qG + 1) * h) = 2 * (qG + 1) * h := by ring
    dsimp only [bT]; omega
  let rowW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray bT rowTable u).flatMap WVec.toList
  have hrowW_len : ∀ u, (rowW u).length ≤ 2 * b := fun u ↦ by
    dsimp only [rowW]; rw [length_flatMap_wvec]; have := distArray_length_le hbT rowTable u; omega
  have hph1 := enumActiveFromCols_correct_and_space hh hb hG hqG hB hL hbEq hq_fit cs_rest hcs hmL
    h10 hL_w hB_w h8n_w (by rw [enumColsSpace_eq]; omega) σA σB
  have hph1W := MPCProtocol.withSaved_run_and_space h1 (by rw [enumColsSpace_eq]; omega)
    hph1.2.2 (saved := rowW) (sS := 2 * b) hrowW_len
  let colRes : Fin m → List (WVec w 5) := fun u ↦
    decodeStream 5 (by omega) (WVec.ofList? 5)
      ((enumActiveFromColsProto h G qG b B L w cs hcs1).run
        (fun v ↦ (distArray bT colTable v).flatMap WVec.toList) (enumColsRounds cs.length L) u)
  have hcolRes_len' : ∀ u, (colRes u).length ≤ 4 * b := fun u ↦ (hph1.1 u).2
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((colRes u).flatMap WVec.toList) (rowW u)
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (rowW u) ((colRes u).flatMap WVec.toList)
  let phase1 := (enumActiveFromColsProto h G qG b B L w cs hcs1).withSaved
    (enumColsRounds cs.length L)
  let swap : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colResW, rW) := unpackPair mem
    packPair w rW colResW
  let phase2 := enumActiveAttachRowsProto h G qG b B L w cs hcs1
  have h1_run : phase1.run init (enumColsRounds cs.length L + 2) = st1 := funext fun u ↦ by
    rw [hph1W.1 u, (hph1.1 u).1]
  have h1_sp : phase1.RespectsSpace init (enumColsRounds cs.length L + 2) S :=
    MPCProtocol.respectsSpace_mono hph1W.2 (by rw [hS_eq, enumColsSpace_eq]; omega)
  have hsw_run : swap.run st1 1 = st2 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st1, st2]
    have hl1 := hcolRes_len' u
    rw [unpackPair_packPair (by rw [length_flatMap_wvec]; omega)]
  have hsw_sp : swap.RespectsSpace st1 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st1]; rw [packPair_length, length_flatMap_wvec]
                  have := hcolRes_len' u; have := hrowW_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hsw_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2]; rw [packPair_length, length_flatMap_wvec, length_flatMap_wvec]
        have := distArray_length_le hbT rowTable u; have := hcolRes_len' u; rw [hS_eq]; omega)
  have hph2 := enumActiveAttachRows_correct_and_space hh hb hG hB hL hbEq hq_fit cs_rest hcs hmL
    h10 hL_w hB_w h8n_w (by dsimp only [enumRowsSpace]; omega) σA σB colRes
    hcolRes_len' hph1.2.1
  have hRsplit : R = (enumColsRounds cs.length L + 2) + (1 + enumRowsRounds cs.length L) := by
    simp only [R, enumActiveRounds, enumColsRounds_eq, enumRowsRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeEnumActiveProto
    change (phase1.seq (enumColsRounds cs.length L + 2) (swap.seq 1 phase2)).run init _ u = _
    rw [MPCProtocol.run_seq, h1_run, MPCProtocol.run_seq, hsw_run]
    exact hph2.1 u
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeEnumActiveProto
    change (phase1.seq (enumColsRounds cs.length L + 2) (swap.seq 1 phase2)).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq h1_sp ?_; rw [h1_run]
    refine MPCProtocol.respectsSpace_seq hsw_sp ?_; rw [hsw_run]
    exact MPCProtocol.respectsSpace_mono hph2.2 (by rw [hS_eq]; dsimp only [enumRowsSpace]; omega)


end EnumActiveRows

end Papers.arxiv_2404_13486
