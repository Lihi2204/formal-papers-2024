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

public import Papers.arxiv_2404_13486.UnitMongeTree
public import Papers.arxiv_2404_13486.MPCRoute

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.MPCReplicate

/-!
# Section 3.1 Fixed-Width MPC Subproblem Compaction, Recursion, and Union Lifting

This module implements Section 3.1 of Koo (arXiv:2404.13486) on `MPCProtocol m (Fin (2 ^ w))`:
given two permutations `σA, σB : Equiv.Perm (Fin (cs.prod * b))` (with `cs = h :: cs_rest`)
distributed in `distArray b`, it:
1. Compacts `σA` and `σB` by row/column color via `sliceCompactSort` and `mpcPermuteWVec`;
2. Executes `h` parallel recursive subproblems of size `B_blk = cs_rest.prod * b` via
   `MPCProtocol.batchParallel`;
3. Lifts the `h` recursive outputs into `(unionPerm, rowColor, unionPerm⁻¹, colColor)` distributed
   in `distArray b` across all `m = h * cs_rest.prod` machines (`4 * b` words per machine).

## Main definitions

- `stage1Rounds`: exact round count of `unitMongeStage1Proto`.
- `unitMongeStage1Proto`: fixed-width Section 3.1 MPC protocol.

## Main results

- `unitMongeStage1_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section UnitMongeStage1

/-- Round count of `unitMongeStage1Proto` for schedule length `csLen` and recursive rounds `R_sub`.
-/
def stage1Rounds (csLen R_sub : ℕ) : ℕ :=
  2 * colSortRounds csLen + R_sub + 47

/-- Explicit formula for `stage1Rounds`. -/
theorem stage1Rounds_eq (csLen R_sub : ℕ) :
    stage1Rounds csLen R_sub = 2 * colSortRounds csLen + R_sub + 47 := by rfl

/-- Helper: build a block-diagonal permutation on `Fin (m * b)` from `h` block permutations on
`Fin B_blk` when `m * b = h * B_blk` and `0 < B_blk`. -/
private def blockDiagPerm {h m b B_blk : ℕ} (hB : 0 < B_blk) (hEqN : m * b = h * B_blk)
    (e : Fin h → Equiv.Perm (Fin B_blk)) : Equiv.Perm (Fin (m * b)) where
  toFun idx :=
    let q : Fin h := ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
    let t : Fin B_blk := ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩
    ⟨q.val * B_blk + (e q t).val, by
      have h1 : (q.val + 1) * B_blk ≤ h * B_blk := Nat.mul_le_mul_right B_blk q.isLt
      have h2 := (e q t).isLt
      have h3 : (q.val + 1) * B_blk = q.val * B_blk + B_blk := by ring
      omega⟩
  invFun idx :=
    let q : Fin h := ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
    let t : Fin B_blk := ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩
    ⟨q.val * B_blk + ((e q).symm t).val, by
      have h1 : (q.val + 1) * B_blk ≤ h * B_blk := Nat.mul_le_mul_right B_blk q.isLt
      have h2 := ((e q).symm t).isLt
      have h3 : (q.val + 1) * B_blk = q.val * B_blk + B_blk := by ring
      omega⟩
  left_inv idx := by
    apply Fin.ext
    set q : Fin h := ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
    set t : Fin B_blk := ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩
    have hlt := (e q t).isLt
    have hdiv : (q.val * B_blk + (e q t).val) / B_blk = q.val := by
      rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hlt, add_zero]
    have hmod : (q.val * B_blk + (e q t).val) % B_blk = (e q t).val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hbound : q.val * B_blk + (e q t).val < h * B_blk := by
      have h1 : (q.val + 1) * B_blk ≤ h * B_blk := Nat.mul_le_mul_right B_blk q.isLt
      have h3 : (q.val + 1) * B_blk = q.val * B_blk + B_blk := by ring
      omega
    have hq_eq : (⟨(q.val * B_blk + (e q t).val) / B_blk,
        Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hbound)⟩ : Fin h) = q := Fin.ext hdiv
    have ht_eq : (⟨(q.val * B_blk + (e q t).val) % B_blk, Nat.mod_lt _ hB⟩ : Fin B_blk) = e q t :=
      Fin.ext hmod
    change ((q.val * B_blk + (e q t).val) / B_blk) * B_blk +
      ((e ⟨(q.val * B_blk + (e q t).val) / B_blk,
        Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hbound)⟩).symm
        ⟨(q.val * B_blk + (e q t).val) % B_blk, Nat.mod_lt _ hB⟩).val = idx.val
    rw [hq_eq, ht_eq, hdiv, (e q).symm_apply_apply t]
    exact Nat.div_add_mod' idx.val B_blk
  right_inv idx := by
    apply Fin.ext
    set q : Fin h := ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
    set t : Fin B_blk := ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩
    have hlt := ((e q).symm t).isLt
    have hdiv : (q.val * B_blk + ((e q).symm t).val) / B_blk = q.val := by
      rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hlt, add_zero]
    have hmod : (q.val * B_blk + ((e q).symm t).val) % B_blk = ((e q).symm t).val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hbound : q.val * B_blk + ((e q).symm t).val < h * B_blk := by
      have h1 : (q.val + 1) * B_blk ≤ h * B_blk := Nat.mul_le_mul_right B_blk q.isLt
      have h3 : (q.val + 1) * B_blk = q.val * B_blk + B_blk := by ring
      omega
    have hq_eq : (⟨(q.val * B_blk + ((e q).symm t).val) / B_blk,
        Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hbound)⟩ : Fin h) = q := Fin.ext hdiv
    have ht_eq : (⟨(q.val * B_blk + ((e q).symm t).val) % B_blk, Nat.mod_lt _ hB⟩ : Fin B_blk) =
        (e q).symm t := Fin.ext hmod
    change ((q.val * B_blk + ((e q).symm t).val) / B_blk) * B_blk +
      (e ⟨(q.val * B_blk + ((e q).symm t).val) / B_blk,
        Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hbound)⟩
        ⟨(q.val * B_blk + ((e q).symm t).val) % B_blk, Nat.mod_lt _ hB⟩).val = idx.val
    rw [hq_eq, ht_eq, hdiv, (e q).apply_symm_apply t]
    exact Nat.div_add_mod' idx.val B_blk

private lemma blockDiagPerm_symm_div_mod {h m b B_blk : ℕ} (hB : 0 < B_blk)
    (hEqN : m * b = h * B_blk) (e : Fin h → Equiv.Perm (Fin B_blk)) (idx : Fin (m * b)) :
    (blockDiagPerm hB hEqN e |>.symm idx).val / B_blk = idx.val / B_blk ∧
    (blockDiagPerm hB hEqN e |>.symm idx).val % B_blk =
      ((e ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩).symm
        ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩).val := by
  set q : Fin h := ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
  set t : Fin B_blk := ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩
  have hlt := ((e q).symm t).isLt
  constructor
  · change (q.val * B_blk + ((e q).symm t).val) / B_blk = q.val
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hlt, add_zero]
  · change (q.val * B_blk + ((e q).symm t).val) % B_blk = ((e q).symm t).val
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma flatMap_wvec1 {w : ℕ} (l : List (Fin (2 ^ w))) :
    (l.map fun x ↦ (⟨[x], rfl⟩ : WVec w 1)).flatMap WVec.toList = l := by
  induction l with | nil => rfl | cons a t ih => simp [ih]

private lemma flatMap_distArray_wvec1 {m b w : ℕ} (hb : 0 < b) (f : Fin (m * b) → Fin (2 ^ w))
    (u : Fin m) :
    (distArray b (fun i ↦ (⟨[f i], rfl⟩ : WVec w 1)) u).flatMap WVec.toList = distArray b f u := by
  rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
  have h : (List.finRange b).map (fun off : Fin b ↦ (⟨[f (mulAddFin u off)], rfl⟩ : WVec w 1)) =
      ((List.finRange b).map fun off : Fin b ↦ f (mulAddFin u off)).map
        fun x ↦ (⟨[x], rfl⟩ : WVec w 1) := by rw [List.map_map]; rfl
  rw [h, flatMap_wvec1]

/-- Fixed-width Section 3.1 MPC protocol (`main.tex:486-512`) composed from `sliceCompactSort`,
`mpcPermuteWVec`, and `MPCProtocol.batchParallel`. -/
def unitMongeStage1Proto (h : ℕ) (hh : 1 ≤ h) (cs_rest : List ℕ) (hcs1_rest : ∀ c ∈ cs_rest, 1 ≤ c)
    (b w : ℕ) (recProto : MPCProtocol cs_rest.prod (Fin (2 ^ w))) (R_sub : ℕ) :
    MPCProtocol (h :: cs_rest).prod (Fin (2 ^ w)) :=
  let cs := h :: cs_rest
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | ht
    · exact hh
    · exact hcs1_rest c ht
  let m_sub := cs_rest.prod
  have hm_sub : 0 < m_sub := prod_pos_of_ge_one cs_rest hcs1_rest
  let m := cs.prod
  let B_blk := m_sub * b
  let Rsort := colSortRounds cs.length + 6
  let p1_prepA : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let aSlice := mem.take b
    let bSlice := mem.drop b
    let xsA := aSlice.zipIdx.map fun p ↦
      wvec3 (encodeNatWord w (p.1.val / B_blk))
        (encodeNatWord w (u.val * b + p.2)) (encodeNatWord w (p.1.val % B_blk))
    packPair w (xsA.flatMap WVec.toList) bSlice
  let p2_sortA := (sliceCompactSort b w cs hcs1).withSaved Rsort
  let p3_prepInvB : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (aWords, bSlice) := unpackPair mem
    let aVecs := decodeStream 3 (by omega) (WVec.ofList? 3) aWords
    let rEmbA := aVecs.map fun v ↦ match v.toList with | [_, rW, _] => rW | _ => encodeNatWord w 0
    let subA := aVecs.map fun v ↦ match v.toList with | [_, _, sW] => sW | _ => encodeNatWord w 0
    let idxW := (List.finRange b).map fun off : Fin b ↦ encodeNatWord w (u.val * b + off.val)
    packPair w (bSlice ++ idxW) (rEmbA ++ subA)
  let p4_invB := (mpcPermuteWVec 1 m b w (by omega)).withSaved 2
  let p5_prepB : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (bInv, savedA) := unpackPair mem
    let xsB := bInv.zipIdx.map fun p ↦
      wvec3 (encodeNatWord w (p.1.val / B_blk))
        (encodeNatWord w (u.val * b + p.2)) (encodeNatWord w (p.1.val % B_blk))
    packPair w (xsB.flatMap WVec.toList) savedA
  let p6_sortB := (sliceCompactSort b w cs hcs1).withSaved Rsort
  let p7_prepInvSubB : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (bWords, savedA) := unpackPair mem
    let bVecs := decodeStream 3 (by omega) (WVec.ofList? 3) bWords
    let cEmbB := bVecs.map fun v ↦ match v.toList with | [_, cW, _] => cW | _ => encodeNatWord w 0
    let eSubB := bVecs.map fun v ↦ match v.toList with
      | [qW, _, sW] => encodeNatWord w (qW.val * B_blk + sW.val)
      | _ => encodeNatWord w 0
    let tW := (List.finRange b).map fun off : Fin b ↦
      encodeNatWord w ((u.val * b + off.val) % B_blk)
    packPair w (eSubB ++ tW) (savedA ++ cEmbB)
  let p8_invSubB := (mpcPermuteWVec 1 m b w (by omega)).withSaved 2
  let p9_prepRec : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (subB, savedAC) := unpackPair mem
    let rEmbA := savedAC.take b
    let subA := (savedAC.drop b).take b
    let cEmbB := savedAC.drop (2 * b)
    packPair w (subA ++ subB) (rEmbA ++ cEmbB)
  let p10_rec := (MPCProtocol.batchParallel (m := m) h m_sub (by simp [m, cs, m_sub]) hm_sub
    (fun _ ↦ recProto)).withSaved R_sub
  let p11_prepLift1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (subC, savedRC) := unpackPair mem
    let rEmbA := savedRC.take b
    let cEmbB := savedRC.drop b
    let q := u.val / m_sub
    let eSubC := subC.map fun sW ↦ encodeNatWord w (q * B_blk + sW.val)
    packPair w (eSubC ++ rEmbA) cEmbB
  let p12_lift1 := (mpcPermuteWVec 1 m b w (by omega)).withSaved 2
  let p13_prepLift2a : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (rAtC, cEmbB) := unpackPair mem
    let qW := encodeNatWord w (u.val / m_sub)
    let pay2a := cEmbB.flatMap fun cW ↦ [cW, qW]
    packPair w (rAtC ++ pay2a) (rAtC ++ cEmbB)
  let p14_lift2a := (mpcPermuteWVec 2 m b w (by omega)).withSaved 2
  let p15_prepLift2b : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (fwdWords, savedRC) := unpackPair mem
    let rAtC := savedRC.take b
    let cEmbB := savedRC.drop b
    let qW := encodeNatWord w (u.val / m_sub)
    let pay2b := rAtC.flatMap fun rW ↦ [rW, qW]
    packPair w (cEmbB ++ pay2b) fwdWords
  let p16_lift2b := (mpcPermuteWVec 2 m b w (by omega)).withSaved 2
  let p17_finish : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (invWords, fwdWords) := unpackPair mem
    let fwdVecs := decodeStream 2 (by omega) (WVec.ofList? 2) fwdWords
    let invVecs := decodeStream 2 (by omega) (WVec.ofList? 2) invWords
    let uPerm := fwdVecs.map fun v ↦ match v.toList with | [cW, _] => cW | _ => encodeNatWord w 0
    let rCol := fwdVecs.map fun v ↦ match v.toList with | [_, qW] => qW | _ => encodeNatWord w 0
    let uPermInv := invVecs.map fun v ↦ match v.toList with | [rW, _] => rW | _ => encodeNatWord w 0
    let cCol := invVecs.map fun v ↦ match v.toList with | [_, qW] => qW | _ => encodeNatWord w 0
    uPerm ++ rCol ++ uPermInv ++ cCol
  p1_prepA.seq 1 <| p2_sortA.seq (Rsort + 2) <| p3_prepInvB.seq 1 <| p4_invB.seq 4 <|
    p5_prepB.seq 1 <| p6_sortB.seq (Rsort + 2) <| p7_prepInvSubB.seq 1 <| p8_invSubB.seq 4 <|
      p9_prepRec.seq 1 <| p10_rec.seq (R_sub + 2) <| p11_prepLift1.seq 1 <| p12_lift1.seq 4 <|
        p13_prepLift2a.seq 1 <| p14_lift2a.seq 4 <| p15_prepLift2b.seq 1 <|
          p16_lift2b.seq 4 p17_finish

/-- Helper bridging `sliceCompactSort` on `(σA, rowColor)` to `(rowEmbA, subPermA)`. -/
private lemma sortRowsA_wvec_eq {h m b B_blk w : ℕ} (hb : 0 < b) (hB : 0 < B_blk)
    (hEqN : m * b = h * B_blk) (hn_w : m * b < 2 ^ w) (hh_w : h < 2 ^ w) (hB_w : B_blk < 2 ^ w)
    (σA : Equiv.Perm (Fin (m * b))) :
    let eN : Fin (m * b) ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let xsA : Fin m → List (WVec w 3) := distArray b fun r : Fin (m * b) ↦
      wvec3 (encodeNatWord w ((σA r).val / B_blk))
        (encodeNatWord w r.val) (encodeNatWord w ((σA r).val % B_blk))
    ((List.finRange m).flatMap xsA).mergeSort (fun x y ↦ decide (x ≤ y)) =
      List.ofFn fun idx : Fin (m * b) ↦
        let q : Fin h :=
          ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
        let t : Fin B_blk := ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩
        wvec3 (encodeNatWord w q.val) (encodeNatWord w (rowEmbA hB σA' q t).val)
          (encodeNatWord w (subPermA hB σA' q t).val) := by
  intro eN σA' xsA
  let enc : Lex (ℕ × Lex (ℕ × ℕ)) → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (ofLex x).1) (encodeNatWord w (ofLex (ofLex x).2).1)
      (encodeNatWord w (ofLex (ofLex x).2).2)
  let rawA : List (Lex (ℕ × Lex (ℕ × ℕ))) :=
    List.ofFn fun r : Fin (h * B_blk) ↦
      toLex ((rowColor σA' r).val, toLex (r.val, (σA' r).val % B_blk))
  have hσA'_val : ∀ r : Fin (m * b), (σA' (eN r)).val = (σA r).val := fun r ↦ by
    dsimp only [σA', Equiv.trans_apply]; rw [eN.symm_apply_apply]; rfl
  have hflat : (List.finRange m).flatMap xsA = rawA.map enc := by
    dsimp only [xsA]; rw [distArray_flatMap_eq hb le_rfl]
    dsimp only [rawA]; rw [List.map_ofFn]
    refine List.ext_getElem (by simp [hEqN]) fun i h1' h2' ↦ ?_
    have hlt : i < m * b := by rwa [List.length_ofFn] at h1'
    have hrc : (rowColor σA' ⟨i, hEqN ▸ hlt⟩).val = (σA ⟨i, hlt⟩).val / B_blk := by
      rw [rowColor_val]; exact congrArg (· / B_blk) (hσA'_val ⟨i, hlt⟩)
    have hmod : (σA' ⟨i, hEqN ▸ hlt⟩).val % B_blk = (σA ⟨i, hlt⟩).val % B_blk :=
      congrArg (· % B_blk) (hσA'_val ⟨i, hlt⟩)
    simp only [List.getElem_ofFn, enc, Function.comp_apply, ofLex_toLex, hrc, hmod]
  have hmono : ∀ x ∈ rawA, ∀ y ∈ rawA, enc x ≤ enc y ↔ x ≤ y := by
    intro x hx y hy
    dsimp only [rawA] at hx hy; rw [List.mem_ofFn] at hx hy
    rcases hx with ⟨rx, rfl⟩; rcases hy with ⟨ry, rfl⟩
    change wvec3 (encodeNatWord w (rowColor σA' rx).val) (encodeNatWord w rx.val)
        (encodeNatWord w ((σA' rx).val % B_blk)) ≤
      wvec3 (encodeNatWord w (rowColor σA' ry).val) (encodeNatWord w ry.val)
        (encodeNatWord w ((σA' ry).val % B_blk)) ↔ _
    have hrx_w : rx.val < 2 ^ w := by have := rx.isLt; omega
    have hry_w : ry.val < 2 ^ w := by have := ry.isLt; omega
    rw [wvec3_le_iff, encodeNatWord_val (lt_trans (rowColor σA' rx).isLt hh_w),
      encodeNatWord_val hrx_w, encodeNatWord_val (lt_trans (Nat.mod_lt _ hB) hB_w),
      encodeNatWord_val (lt_trans (rowColor σA' ry).isLt hh_w),
      encodeNatWord_val hry_w, encodeNatWord_val (lt_trans (Nat.mod_lt _ hB) hB_w)]
  rw [hflat, mergeSort_map_of_mono enc rawA hmono, sortRowsByColor_eq hB σA', List.map_ofFn]
  refine List.ext_getElem (by simp [hEqN]) fun i _ _ ↦ ?_
  simp only [List.getElem_ofFn, enc, Function.comp_apply, ofLex_toLex]

/-- Helper bridging `sliceCompactSort` on `(σB⁻¹, colColor)` to `(colEmbB, subPermB⁻¹)`. -/
private lemma sortColsB_wvec_eq {h m b B_blk w : ℕ} (hb : 0 < b) (hB : 0 < B_blk)
    (hEqN : m * b = h * B_blk) (hn_w : m * b < 2 ^ w) (hh_w : h < 2 ^ w) (hB_w : B_blk < 2 ^ w)
    (σB : Equiv.Perm (Fin (m * b))) :
    let eN : Fin (m * b) ≃ Fin (h * B_blk) := finCongr hEqN
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let xsB : Fin m → List (WVec w 3) := distArray b fun c : Fin (m * b) ↦
      wvec3 (encodeNatWord w ((σB.symm c).val / B_blk))
        (encodeNatWord w c.val) (encodeNatWord w ((σB.symm c).val % B_blk))
    ((List.finRange m).flatMap xsB).mergeSort (fun x y ↦ decide (x ≤ y)) =
      List.ofFn fun idx : Fin (m * b) ↦
        let q : Fin h :=
          ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
        let t : Fin B_blk := ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩
        wvec3 (encodeNatWord w q.val) (encodeNatWord w (colEmbB hB σB' q t).val)
          (encodeNatWord w ((subPermB hB σB' q).symm t).val) := by
  intro eN σB' xsB
  let enc : Lex (ℕ × Lex (ℕ × ℕ)) → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (ofLex x).1) (encodeNatWord w (ofLex (ofLex x).2).1)
      (encodeNatWord w (ofLex (ofLex x).2).2)
  let rawB : List (Lex (ℕ × Lex (ℕ × ℕ))) :=
    List.ofFn fun c : Fin (h * B_blk) ↦
      toLex ((colColor σB' c).val, toLex (c.val, (σB'.symm c).val % B_blk))
  have hσB'_val : ∀ c : Fin (m * b), (σB'.symm (eN c)).val = (σB.symm c).val := fun c ↦ by
    dsimp only [σB', Equiv.symm_trans_apply, Equiv.symm_symm]; rw [eN.symm_apply_apply]; rfl
  have hflat : (List.finRange m).flatMap xsB = rawB.map enc := by
    dsimp only [xsB]; rw [distArray_flatMap_eq hb le_rfl]
    dsimp only [rawB]; rw [List.map_ofFn]
    refine List.ext_getElem (by simp [hEqN]) fun i h1' h2' ↦ ?_
    have hlt : i < m * b := by rwa [List.length_ofFn] at h1'
    have hcc : (colColor σB' ⟨i, hEqN ▸ hlt⟩).val = (σB.symm ⟨i, hlt⟩).val / B_blk := by
      rw [colColor_val]; exact congrArg (· / B_blk) (hσB'_val ⟨i, hlt⟩)
    have hmod : (σB'.symm ⟨i, hEqN ▸ hlt⟩).val % B_blk = (σB.symm ⟨i, hlt⟩).val % B_blk :=
      congrArg (· % B_blk) (hσB'_val ⟨i, hlt⟩)
    simp only [List.getElem_ofFn, enc, Function.comp_apply, ofLex_toLex, hcc, hmod]
  have hmono : ∀ x ∈ rawB, ∀ y ∈ rawB, enc x ≤ enc y ↔ x ≤ y := by
    intro x hx y hy
    dsimp only [rawB] at hx hy; rw [List.mem_ofFn] at hx hy
    rcases hx with ⟨cx, rfl⟩; rcases hy with ⟨cy, rfl⟩
    change wvec3 (encodeNatWord w (colColor σB' cx).val) (encodeNatWord w cx.val)
        (encodeNatWord w ((σB'.symm cx).val % B_blk)) ≤
      wvec3 (encodeNatWord w (colColor σB' cy).val) (encodeNatWord w cy.val)
        (encodeNatWord w ((σB'.symm cy).val % B_blk)) ↔ _
    have hcx_w : cx.val < 2 ^ w := by have := cx.isLt; omega
    have hcy_w : cy.val < 2 ^ w := by have := cy.isLt; omega
    rw [wvec3_le_iff, encodeNatWord_val (lt_trans (colColor σB' cx).isLt hh_w),
      encodeNatWord_val hcx_w, encodeNatWord_val (lt_trans (Nat.mod_lt _ hB) hB_w),
      encodeNatWord_val (lt_trans (colColor σB' cy).isLt hh_w),
      encodeNatWord_val hcy_w, encodeNatWord_val (lt_trans (Nat.mod_lt _ hB) hB_w)]
  rw [hflat, mergeSort_map_of_mono enc rawB hmono, sortColsByColor_eq hB σB', List.map_ofFn]
  refine List.ext_getElem (by simp [hEqN]) fun i _ _ ↦ ?_
  simp only [List.getElem_ofFn, enc, Function.comp_apply, ofLex_toLex]

/-- Bijection `idx ↦ eN.symm (rowEmbA q t)` on `Fin (m * b)`. -/
private lemma exists_rowEmb_perm {h m b B_blk : ℕ} (hB : 0 < B_blk) (hEqN : m * b = h * B_blk)
    (σA' : Equiv.Perm (Fin (h * B_blk))) :
    let eN : Fin (m * b) ≃ Fin (h * B_blk) := finCongr hEqN
    ∃ eRow : Equiv.Perm (Fin (m * b)), ∀ idx : Fin (m * b),
      eRow idx = eN.symm (rowEmbA hB σA'
        ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
        ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩) := by
  intro eN
  let fn : Fin (m * b) → Fin (m * b) := fun idx ↦
    eN.symm (rowEmbA hB σA'
      ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
      ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩)
  have hinj : Function.Injective fn := by
    intro i₁ i₂ hEq
    have h1 := eN.symm.injective hEq
    set q₁ : Fin h := ⟨i₁.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ i₁.isLt)⟩
    set q₂ : Fin h := ⟨i₂.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ i₂.isLt)⟩
    set t₁ : Fin B_blk := ⟨i₁.val % B_blk, Nat.mod_lt _ hB⟩
    set t₂ : Fin B_blk := ⟨i₂.val % B_blk, Nat.mod_lt _ hB⟩
    have hq : q₁ = q₂ := by
      have hc1 := rowColor_rowEmbA hB σA' q₁ t₁
      have hc2 := rowColor_rowEmbA hB σA' q₂ t₂
      rw [← hc1, ← hc2]; exact congrArg (rowColor σA') h1
    have ht : t₁ = t₂ := by
      have h1' : rowEmbA hB σA' q₁ t₁ = rowEmbA hB σA' q₂ t₂ := h1
      rw [hq] at h1'; exact (rowEmbA hB σA' q₂).injective h1'
    have hqv : i₁.val / B_blk = i₂.val / B_blk := congrArg Fin.val hq
    have htv : i₁.val % B_blk = i₂.val % B_blk := congrArg Fin.val ht
    apply Fin.ext
    rw [← Nat.div_add_mod' i₁.val B_blk, ← Nat.div_add_mod' i₂.val B_blk, hqv, htv]
  exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj), fun _ ↦ rfl⟩

/-- Correctness and space bound for Section 3.1 (`unitMongeStage1Proto`). -/
theorem unitMongeStage1_correct_and_space {h b w R_sub s_sub : ℕ}
    (hh : 2 ≤ h) (hb : 0 < b) (cs_rest : List ℕ)
    (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (h2 : 2 < 2 ^ w) (hn_w : (h :: cs_rest).prod * b < 2 ^ w)
    (h10b_w : 10 * b < 2 ^ w) (hs_sub_w : s_sub < 2 ^ w)
    (recProto : MPCProtocol cs_rest.prod (Fin (2 ^ w)))
    (hrec : ∀ (σa σb : Equiv.Perm (Fin (cs_rest.prod * b))),
      let initRec : Fin cs_rest.prod → List (Fin (2 ^ w)) := fun i ↦
        distArray b (fun r ↦ encodeNatWord w (σa r).val) i ++
          distArray b (fun r ↦ encodeNatWord w (σb r).val) i
      (∀ i : Fin cs_rest.prod,
        recProto.run initRec R_sub i =
          distArray b (fun r ↦ encodeNatWord w (permBoxdot σa σb r).val) i) ∧
      recProto.RespectsSpace initRec R_sub s_sub)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let hcs1_rest : ∀ c ∈ cs_rest, 1 ≤ c :=
      fun c hc ↦ le_trans (by omega) (hcs c (List.mem_cons_of_mem h hc)).1
    let m_sub := cs_rest.prod
    let B_blk := m_sub * b
    have hB : 0 < B_blk := Nat.mul_pos (prod_pos_of_ge_one cs_rest hcs1_rest) hb
    have hEqN : cs.prod * b = h * B_blk := by
      dsimp only [cs, B_blk, m_sub]; rw [List.prod_cons]; ring
    let eN : Fin (cs.prod * b) ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let uP : Equiv.Perm (Fin (cs.prod * b)) := eN.trans ((unionPerm hB σA' σB').trans eN.symm)
    let rC : Fin (cs.prod * b) → Fin h := fun r ↦ rowColor σA' (eN r)
    let cC : Fin (cs.prod * b) → Fin h := fun c ↦ colColor σB' (eN c)
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (σA r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (σB r).val) u
    let P := unitMongeStage1Proto h (by omega) cs_rest hcs1_rest b w recProto R_sub
    let R := stage1Rounds cs.length R_sub
    let S := max (2 * (s_sub + 2 * b) + 1) (25 * b + 1)
    (∀ u : Fin cs.prod, P.run init R u =
      distArray b (fun r ↦ encodeNatWord w (uP r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (rC r).val) u ++
        distArray b (fun c ↦ encodeNatWord w (uP.symm c).val) u ++
        distArray b (fun c ↦ encodeNatWord w (cC c).val) u) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1_rest m_sub B_blk hB hEqN eN σA' σB' uP rC cC init P R S
  have hm_sub : 0 < m_sub := prod_pos_of_ge_one cs_rest hcs1_rest
  have hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
  have h1 : 1 < 2 ^ w := by omega
  have h2b_w : 2 * b < 2 ^ w := by omega
  have hB_w : B_blk < 2 ^ w :=
    lt_of_le_of_lt (by rw [hEqN]; exact Nat.le_mul_of_pos_left B_blk (by omega)) hn_w
  have hh_w : h < 2 ^ w :=
    lt_of_le_of_lt (by rw [hEqN]; exact Nat.le_mul_of_pos_right h hB) hn_w
  have hS_ge25 : 25 * b + 1 ≤ S := le_max_right _ _
  have hS_geRec : 2 * (s_sub + 2 * b) + 1 ≤ S := le_max_left _ _
  let m := cs.prod
  let Rsort := colSortRounds cs.length + 6
  -- Distributed slices
  let aDist : Fin m → List (Fin (2 ^ w)) := distArray b fun r ↦ encodeNatWord w (σA r).val
  let bDist : Fin m → List (Fin (2 ^ w)) := distArray b fun r ↦ encodeNatWord w (σB r).val
  let bInvDist : Fin m → List (Fin (2 ^ w)) := distArray b fun c ↦ encodeNatWord w (σB.symm c).val
  let qOf : Fin (m * b) → Fin h := fun idx ↦
    ⟨idx.val / B_blk, Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ idx.isLt)⟩
  let tOf : Fin (m * b) → Fin B_blk := fun idx ↦ ⟨idx.val % B_blk, Nat.mod_lt _ hB⟩
  let fSortedA : Fin (m * b) → WVec w 3 := fun idx ↦
    wvec3 (encodeNatWord w (qOf idx).val) (encodeNatWord w (rowEmbA hB σA' (qOf idx) (tOf idx)).val)
      (encodeNatWord w (subPermA hB σA' (qOf idx) (tOf idx)).val)
  let fSortedB : Fin (m * b) → WVec w 3 := fun idx ↦
    wvec3 (encodeNatWord w (qOf idx).val) (encodeNatWord w (colEmbB hB σB' (qOf idx) (tOf idx)).val)
      (encodeNatWord w ((subPermB hB σB' (qOf idx)).symm (tOf idx)).val)
  let rEmbADist : Fin m → List (Fin (2 ^ w)) :=
    distArray b fun idx ↦ encodeNatWord w (rowEmbA hB σA' (qOf idx) (tOf idx)).val
  let subADist : Fin m → List (Fin (2 ^ w)) :=
    distArray b fun idx ↦ encodeNatWord w (subPermA hB σA' (qOf idx) (tOf idx)).val
  let cEmbBDist : Fin m → List (Fin (2 ^ w)) :=
    distArray b fun idx ↦ encodeNatWord w (colEmbB hB σB' (qOf idx) (tOf idx)).val
  let subBDist : Fin m → List (Fin (2 ^ w)) :=
    distArray b fun idx ↦ encodeNatWord w (subPermB hB σB' (qOf idx) (tOf idx)).val
  let subCDist : Fin m → List (Fin (2 ^ w)) :=
    distArray b fun idx ↦ encodeNatWord w
      (permBoxdot (subPermA hB σA' (qOf idx)) (subPermB hB σB' (qOf idx)) (tOf idx)).val
  let eSubBInv : Equiv.Perm (Fin (m * b)) :=
    blockDiagPerm hB hEqN fun q ↦ (subPermB hB σB' q).symm
  let eSubC : Equiv.Perm (Fin (m * b)) :=
    blockDiagPerm hB hEqN fun q ↦ permBoxdot (subPermA hB σA' q) (subPermB hB σB' q)
  rcases exists_rowEmb_perm hB hEqN σA' with ⟨eRow, heRow⟩
  let eRowAtC : Equiv.Perm (Fin (m * b)) := eSubC.symm.trans eRow
  let eColAtC : Equiv.Perm (Fin (m * b)) := eRowAtC.trans uP
  -- Key identity: `colEmbB` at `idx` equals `eColAtC idx`
  have hcEmb_eq_eColAtC : ∀ idx : Fin (m * b),
      (colEmbB hB σB' (qOf idx) (tOf idx)).val = (eColAtC idx).val := by
    intro idx
    have hdm := blockDiagPerm_symm_div_mod hB hEqN
      (fun q ↦ permBoxdot (subPermA hB σA' q) (subPermB hB σB' q)) idx
    set q := qOf idx
    set t := tOf idx
    set sc := permBoxdot (subPermA hB σA' q) (subPermB hB σB' q)
    have hq_eq : (⟨(eSubC.symm idx).val / B_blk,
        Nat.div_lt_of_lt_mul (mul_comm h B_blk ▸ hEqN ▸ (eSubC.symm idx).isLt)⟩ : Fin h) = q :=
      Fin.ext hdm.1
    have ht_eq : (⟨(eSubC.symm idx).val % B_blk, Nat.mod_lt _ hB⟩ : Fin B_blk) = sc.symm t :=
      Fin.ext hdm.2
    dsimp only [eColAtC, eRowAtC, Equiv.trans_apply, uP]
    rw [heRow (eSubC.symm idx), hq_eq, ht_eq, eN.apply_symm_apply]
    have hU := unionPerm_rowEmbA hB σA' σB' q (sc.symm t)
    simpa [sc, eN] using (congrArg Fin.val hU).symm
  let rAtCDist : Fin m → List (Fin (2 ^ w)) :=
    distArray b fun idx ↦ encodeNatWord w (eRowAtC idx).val
  have hcEmb_eq_eColDist : cEmbBDist = distArray b fun idx ↦ encodeNatWord w (eColAtC idx).val := by
    funext u; dsimp only [cEmbBDist]
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
    exact List.map_congr_left fun off _ ↦ congrArg (encodeNatWord w) (hcEmb_eq_eColAtC _)
  -- Intermediate states `st1..st16`
  let xsA : Fin m → List (WVec w 3) := distArray b fun r : Fin (m * b) ↦
    wvec3 (encodeNatWord w ((σA r).val / B_blk))
      (encodeNatWord w r.val) (encodeNatWord w ((σA r).val % B_blk))
  let xsB : Fin m → List (WVec w 3) := distArray b fun c : Fin (m * b) ↦
    wvec3 (encodeNatWord w ((σB.symm c).val / B_blk))
      (encodeNatWord w c.val) (encodeNatWord w ((σB.symm c).val % B_blk))
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w ((xsA u).flatMap WVec.toList) (bDist u)
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b fSortedA u).flatMap WVec.toList) (bDist u)
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (bDist u ++ distArray b (fun i : Fin (m * b) ↦ encodeNatWord w i.val) u)
      (rEmbADist u ++ subADist u)
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (bInvDist u) (rEmbADist u ++ subADist u)
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((xsB u).flatMap WVec.toList) (rEmbADist u ++ subADist u)
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b fSortedB u).flatMap WVec.toList) (rEmbADist u ++ subADist u)
  let st7 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (distArray b (fun idx : Fin (m * b) ↦ encodeNatWord w (eSubBInv idx).val) u ++
        distArray b (fun idx : Fin (m * b) ↦ encodeNatWord w (idx.val % B_blk)) u)
      ((rEmbADist u ++ subADist u) ++ cEmbBDist u)
  let st8 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (subBDist u) ((rEmbADist u ++ subADist u) ++ cEmbBDist u)
  let st9 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (subADist u ++ subBDist u) (rEmbADist u ++ cEmbBDist u)
  let st10 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (subCDist u) (rEmbADist u ++ cEmbBDist u)
  let st11 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (distArray b (fun idx ↦ encodeNatWord w (eSubC idx).val) u ++ rEmbADist u)
      (cEmbBDist u)
  let st12 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (rAtCDist u) (cEmbBDist u)
  let pay2a : Fin (m * b) → WVec w 2 := fun idx ↦
    wvec2 (encodeNatWord w (eColAtC idx).val) (encodeNatWord w (qOf idx).val)
  let pay2b : Fin (m * b) → WVec w 2 := fun idx ↦
    wvec2 (encodeNatWord w (eRowAtC idx).val) (encodeNatWord w (qOf idx).val)
  let fwdWVec : Fin (m * b) → WVec w 2 := fun r ↦
    wvec2 (encodeNatWord w (uP r).val) (encodeNatWord w (rC r).val)
  let invWVec : Fin (m * b) → WVec w 2 := fun c ↦
    wvec2 (encodeNatWord w (uP.symm c).val) (encodeNatWord w (cC c).val)
  let st13 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (rAtCDist u ++ (distArray b pay2a u).flatMap WVec.toList)
      (rAtCDist u ++ cEmbBDist u)
  let st14 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b fwdWVec u).flatMap WVec.toList) (rAtCDist u ++ cEmbBDist u)
  let st15 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (cEmbBDist u ++ (distArray b pay2b u).flatMap WVec.toList)
      ((distArray b fwdWVec u).flatMap WVec.toList)
  let st16 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b invWVec u).flatMap WVec.toList)
      ((distArray b fwdWVec u).flatMap WVec.toList)
  -- Local aliases matching `unitMongeStage1Proto`
  let p1_prepA : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let aSlice := mem.take b; let bSlice := mem.drop b
    let xsA' := aSlice.zipIdx.map fun p ↦
      wvec3 (encodeNatWord w (p.1.val / B_blk))
        (encodeNatWord w (u.val * b + p.2)) (encodeNatWord w (p.1.val % B_blk))
    packPair w (xsA'.flatMap WVec.toList) bSlice
  let p2_sortA := (sliceCompactSort b w cs hcs1).withSaved Rsort
  let p3_prepInvB : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (aWords, bSlice) := unpackPair mem
    let aVecs := decodeStream 3 (by omega) (WVec.ofList? 3) aWords
    let rEmbA := aVecs.map fun v ↦ match v.toList with | [_, rW, _] => rW | _ => encodeNatWord w 0
    let subA := aVecs.map fun v ↦ match v.toList with | [_, _, sW] => sW | _ => encodeNatWord w 0
    let idxW := (List.finRange b).map fun off : Fin b ↦ encodeNatWord w (u.val * b + off.val)
    packPair w (bSlice ++ idxW) (rEmbA ++ subA)
  let p4_invB := (mpcPermuteWVec 1 m b w (by omega)).withSaved 2
  let p5_prepB : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (bInv, savedA) := unpackPair mem
    let xsB' := bInv.zipIdx.map fun p ↦
      wvec3 (encodeNatWord w (p.1.val / B_blk))
        (encodeNatWord w (u.val * b + p.2)) (encodeNatWord w (p.1.val % B_blk))
    packPair w (xsB'.flatMap WVec.toList) savedA
  let p6_sortB := (sliceCompactSort b w cs hcs1).withSaved Rsort
  let p7_prepInvSubB : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (bWords, savedA) := unpackPair mem
    let bVecs := decodeStream 3 (by omega) (WVec.ofList? 3) bWords
    let cEmbB := bVecs.map fun v ↦ match v.toList with | [_, cW, _] => cW | _ => encodeNatWord w 0
    let eSubB := bVecs.map fun v ↦ match v.toList with
      | [qW, _, sW] => encodeNatWord w (qW.val * B_blk + sW.val)
      | _ => encodeNatWord w 0
    let tW := (List.finRange b).map fun off : Fin b ↦
      encodeNatWord w ((u.val * b + off.val) % B_blk)
    packPair w (eSubB ++ tW) (savedA ++ cEmbB)
  let p8_invSubB := (mpcPermuteWVec 1 m b w (by omega)).withSaved 2
  let p9_prepRec : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (subB, savedAC) := unpackPair mem
    let rEmbA := savedAC.take b
    let subA := (savedAC.drop b).take b
    let cEmbB := savedAC.drop (2 * b)
    packPair w (subA ++ subB) (rEmbA ++ cEmbB)
  let p10_rec := (MPCProtocol.batchParallel (m := m) h m_sub (by simp [m, cs, m_sub]) hm_sub
    (fun _ ↦ recProto)).withSaved R_sub
  let p11_prepLift1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (subC, savedRC) := unpackPair mem
    let rEmbA := savedRC.take b; let cEmbB := savedRC.drop b
    let q := u.val / m_sub
    let eSubC' := subC.map fun sW ↦ encodeNatWord w (q * B_blk + sW.val)
    packPair w (eSubC' ++ rEmbA) cEmbB
  let p12_lift1 := (mpcPermuteWVec 1 m b w (by omega)).withSaved 2
  let p13_prepLift2a : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (rAtC, cEmbB) := unpackPair mem
    let qW := encodeNatWord w (u.val / m_sub)
    let pay2a' := cEmbB.flatMap fun cW ↦ [cW, qW]
    packPair w (rAtC ++ pay2a') (rAtC ++ cEmbB)
  let p14_lift2a := (mpcPermuteWVec 2 m b w (by omega)).withSaved 2
  let p15_prepLift2b : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (fwdWords, savedRC) := unpackPair mem
    let rAtC := savedRC.take b; let cEmbB := savedRC.drop b
    let qW := encodeNatWord w (u.val / m_sub)
    let pay2b' := rAtC.flatMap fun rW ↦ [rW, qW]
    packPair w (cEmbB ++ pay2b') fwdWords
  let p16_lift2b := (mpcPermuteWVec 2 m b w (by omega)).withSaved 2
  let p17_finish : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (invWords, fwdWords) := unpackPair mem
    let fwdVecs := decodeStream 2 (by omega) (WVec.ofList? 2) fwdWords
    let invVecs := decodeStream 2 (by omega) (WVec.ofList? 2) invWords
    let uPerm := fwdVecs.map fun v ↦ match v.toList with | [cW, _] => cW | _ => encodeNatWord w 0
    let rCol := fwdVecs.map fun v ↦ match v.toList with | [_, qW] => qW | _ => encodeNatWord w 0
    let uPermInv := invVecs.map fun v ↦ match v.toList with | [rW, _] => rW | _ => encodeNatWord w 0
    let cCol := invVecs.map fun v ↦ match v.toList with | [_, qW] => qW | _ => encodeNatWord w 0
    uPerm ++ rCol ++ uPermInv ++ cCol
  -- Helper: `mulAddFin u off / B_blk = u / m_sub`
  have hmulAdd_div_B : ∀ (u : Fin m) (off : Fin b),
      (mulAddFin u off).val / B_blk = u.val / m_sub := fun u off ↦ by
    dsimp only [B_blk]
    rw [mul_comm m_sub b, ← Nat.div_div_eq_div_mul, mulAddFin_val, mul_comm,
      Nat.mul_add_div hb, Nat.div_eq_of_lt off.isLt, add_zero]
  -- Phase 1 & 2: prepA + sortA
  have hp1_run : p1_prepA.run init 1 = st1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, st1, xsA]
    rw [List.take_left' (distArray_length_eq hb _ u), List.drop_left' (distArray_length_eq hb _ u)]
    congr 2
    rw [distArray_zipIdx hb _ u, distArray_eq_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun r _ ↦ ?_
    by_cases hdiv : r.val / b = u.val
    · have hidx : u.val * b + r.val % b = r.val := by rw [← hdiv]; exact Nat.div_add_mod' r.val b
      have hval : (encodeNatWord w (σA r).val).val = (σA r).val :=
        encodeNatWord_val (lt_trans (σA r).isLt hn_w)
      simp only [hdiv, ↓reduceIte, Option.map_some, hidx, hval]
    · simp [hdiv]
  have hp1_sp : p1_prepA.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]
        rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp1_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        dsimp only [st1]; rw [packPair_length, length_flatMap_wvec, distArray_length_eq hb,
          distArray_length_eq hb]; omega)
  have hsA := sliceCompactSort_correct_and_space hb h1 h2b_w cs hcs xsA
    (fun u ↦ distArray_length_eq hb _ u)
  have hsA_w := MPCProtocol.withSaved_run_and_space h1 h10b_w hsA.2 (saved := bDist) (sS := b)
    (fun u ↦ le_of_eq (distArray_length_eq hb _ u))
  have hsortA := sortRowsA_wvec_eq hb hB hEqN hn_w hh_w hB_w σA
  have hp2_run : p2_sortA.run st1 (Rsort + 2) = st2 := by
    funext u; rw [hsA_w.1 u, hsA.1 u]; dsimp only [st2]; congr 2
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
    refine List.map_congr_left fun off _ ↦ ?_
    have hopt := congrArg (fun l ↦ l[(mulAddFin u off).val]?) hsortA
    rw [List.getElem?_eq_getElem (by rw [hsortA, List.length_ofFn]; exact (mulAddFin u off).isLt),
      List.getElem?_ofFn] at hopt
    simp only [(mulAddFin u off).isLt, ↓reduceDIte, Option.some.injEq] at hopt
    exact hopt
  have hp2_sp : p2_sortA.RespectsSpace st1 (Rsort + 2) S :=
    MPCProtocol.respectsSpace_mono hsA_w.2 (by omega)
  -- Phase 3 & 4: prepInvB + invB
  have hp3_run : p3_prepInvB.run st2 1 = st3 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st2, st3, rEmbADist, subADist]
    have hlt : ((distArray b fSortedA u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec, distArray_length_eq hb]; omega
    rw [unpackPair_packPair hlt]; dsimp only []
    rw [decodeStream_wvec (by omega)]
    congr 1
    · congr 1; rw [distArray_eq_map_finRange hb]
      exact List.map_congr_left fun off _ ↦ by simp [mulAddFin_val]
    · congr 1
      · rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
        exact List.map_congr_left fun off _ ↦ by simp [fSortedA, wvec3_toList]
      · rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
        exact List.map_congr_left fun off _ ↦ by simp [fSortedA, wvec3_toList]
  have hp3_sp : p3_prepInvB.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st2]
        rw [packPair_length, length_flatMap_wvec, distArray_length_eq hb,
          distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        dsimp only [st3]; rw [packPair_length, List.length_append, List.length_append,
          distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb,
          distArray_length_eq hb]; omega)
  have hinvB := mpcPermuteWVec_correct_and_space (k := 1) (m := m) (b := b) (w := w)
    (by omega) hb hn_w σB (fun i ↦ ⟨[encodeNatWord w i.val], rfl⟩)
  have hinvB_in : ∀ u : Fin m,
      (distArray b (fun i ↦ encodeNatWord w (σB i).val) u ++
        (distArray b (fun i : Fin (m * b) ↦ (⟨[encodeNatWord w i.val], rfl⟩ : WVec w 1)) u).flatMap
          WVec.toList) = bDist u ++ distArray b (fun i : Fin (m * b) ↦ encodeNatWord w i.val) u :=
    fun u ↦ by congr 1; exact flatMap_distArray_wvec1 hb _ u
  have hinvB_w := MPCProtocol.withSaved_run_and_space h1 (by omega : (1 + 1) * b < 2 ^ w) hinvB.2
    (saved := fun u ↦ rEmbADist u ++ subADist u) (sS := 2 * b)
    (fun u ↦ by rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hst3 : st3 = fun v ↦ packPair w (distArray b (fun i ↦ encodeNatWord w (σB i).val) v ++
      (distArray b (fun i : Fin (m * b) ↦ (⟨[encodeNatWord w i.val], rfl⟩ : WVec w 1)) v).flatMap
        WVec.toList) (rEmbADist v ++ subADist v) :=
    funext fun v ↦ by dsimp only [st3]; rw [hinvB_in v]
  have hp4_run : p4_invB.run st3 4 = st4 := by
    funext u; rw [hst3, hinvB_w.1 u, hinvB.1 u]; dsimp only [st4, bInvDist]
    congr 1; exact flatMap_distArray_wvec1 hb _ u
  have hp4_sp : p4_invB.RespectsSpace st3 4 S := by
    rw [hst3]; exact MPCProtocol.respectsSpace_mono hinvB_w.2 (by omega)
  -- Phase 5 & 6: prepB + sortB
  have hp5_run : p5_prepB.run st4 1 = st5 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st4, st5, bInvDist, xsB]
    rw [unpackPair_packPair (by rw [distArray_length_eq hb]; omega)]; dsimp only []
    congr 2
    rw [distArray_zipIdx hb _ u, distArray_eq_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun c _ ↦ ?_
    by_cases hdiv : c.val / b = u.val
    · have hidx : u.val * b + c.val % b = c.val := by rw [← hdiv]; exact Nat.div_add_mod' c.val b
      have hval : (encodeNatWord w (σB.symm c).val).val = (σB.symm c).val :=
        encodeNatWord_val (lt_trans (σB.symm c).isLt hn_w)
      simp only [hdiv, ↓reduceIte, Option.map_some, hidx, hval]
    · simp [hdiv]
  have hp5_sp : p5_prepB.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st4]; rw [packPair_length, List.length_append, distArray_length_eq hb,
        distArray_length_eq hb, distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp5_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        dsimp only [st5]; rw [packPair_length, length_flatMap_wvec, List.length_append,
          distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hsB := sliceCompactSort_correct_and_space hb h1 h2b_w cs hcs xsB
    (fun u ↦ distArray_length_eq hb _ u)
  have hsB_w := MPCProtocol.withSaved_run_and_space h1 h10b_w hsB.2
    (saved := fun u ↦ rEmbADist u ++ subADist u) (sS := 2 * b)
    (fun u ↦ by rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hsortB := sortColsB_wvec_eq hb hB hEqN hn_w hh_w hB_w σB
  have hp6_run : p6_sortB.run st5 (Rsort + 2) = st6 := by
    funext u; rw [hsB_w.1 u, hsB.1 u]; dsimp only [st6]; congr 2
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
    refine List.map_congr_left fun off _ ↦ ?_
    have hopt := congrArg (fun l ↦ l[(mulAddFin u off).val]?) hsortB
    rw [List.getElem?_eq_getElem (by rw [hsortB, List.length_ofFn]; exact (mulAddFin u off).isLt),
      List.getElem?_ofFn] at hopt
    simp only [(mulAddFin u off).isLt, ↓reduceDIte, Option.some.injEq] at hopt
    exact hopt
  have hp6_sp : p6_sortB.RespectsSpace st5 (Rsort + 2) S :=
    MPCProtocol.respectsSpace_mono hsB_w.2 (by omega)
  -- Phase 7 & 8: prepInvSubB + invSubB
  have hp7_run : p7_prepInvSubB.run st6 1 = st7 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st6, st7, cEmbBDist]
    have hlt : ((distArray b fSortedB u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec, distArray_length_eq hb]; omega
    rw [unpackPair_packPair hlt]; dsimp only []
    rw [decodeStream_wvec (by omega)]
    congr 1
    · congr 1
      · rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
        refine List.map_congr_left fun off _ ↦ ?_
        simp only [Function.comp_apply, fSortedB, wvec3_toList,
          encodeNatWord_val (lt_trans (qOf _).isLt hh_w),
          encodeNatWord_val (lt_trans ((subPermB hB σB' _).symm _).isLt hB_w)]
        rfl
      · rw [distArray_eq_map_finRange hb]
        exact List.map_congr_left fun off _ ↦ by simp [mulAddFin_val]
    · congr 1
      rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
      exact List.map_congr_left fun off _ ↦ by simp [fSortedB, wvec3_toList]
  have hp7_sp : p7_prepInvSubB.RespectsSpace st6 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st6]; rw [packPair_length, length_flatMap_wvec, List.length_append,
        distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp7_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        dsimp only [st7]; rw [packPair_length, List.length_append, List.length_append,
          List.length_append, distArray_length_eq hb, distArray_length_eq hb,
          distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hinvSubB := mpcPermuteWVec_correct_and_space (k := 1) (m := m) (b := b) (w := w)
    (by omega) hb hn_w eSubBInv (fun idx ↦ ⟨[encodeNatWord w (idx.val % B_blk)], rfl⟩)
  have hinvSubB_in : ∀ u : Fin m,
      (distArray b (fun idx ↦ encodeNatWord w (eSubBInv idx).val) u ++
        (distArray b (fun idx : Fin (m * b) ↦
          (⟨[encodeNatWord w (idx.val % B_blk)], rfl⟩ : WVec w 1)) u).flatMap WVec.toList) =
      distArray b (fun idx ↦ encodeNatWord w (eSubBInv idx).val) u ++
        distArray b (fun idx : Fin (m * b) ↦ encodeNatWord w (idx.val % B_blk)) u :=
    fun u ↦ by congr 1; exact flatMap_distArray_wvec1 hb _ u
  have hinvSubB_w := MPCProtocol.withSaved_run_and_space h1 (by omega : (1 + 1) * b < 2 ^ w)
    hinvSubB.2 (saved := fun u ↦ (rEmbADist u ++ subADist u) ++ cEmbBDist u) (sS := 3 * b)
    (fun u ↦ by rw [List.length_append, List.length_append, distArray_length_eq hb,
      distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hst7 : st7 = fun v ↦ packPair w
      (distArray b (fun idx ↦ encodeNatWord w (eSubBInv idx).val) v ++
        (distArray b (fun idx : Fin (m * b) ↦
          (⟨[encodeNatWord w (idx.val % B_blk)], rfl⟩ : WVec w 1)) v).flatMap WVec.toList)
      ((rEmbADist v ++ subADist v) ++ cEmbBDist v) :=
    funext fun v ↦ by dsimp only [st7]; rw [hinvSubB_in v]
  have hp8_run : p8_invSubB.run st7 4 = st8 := by
    funext u; rw [hst7, hinvSubB_w.1 u, hinvSubB.1 u]; dsimp only [st8, subBDist]
    congr 1; rw [flatMap_distArray_wvec1 hb]
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
    refine List.map_congr_left fun off _ ↦ ?_
    have hdm := blockDiagPerm_symm_div_mod hB hEqN
      (fun q ↦ (subPermB hB σB' q).symm) (mulAddFin u off)
    simpa [eSubBInv, qOf, tOf] using congrArg (encodeNatWord w) hdm.2
  have hp8_sp : p8_invSubB.RespectsSpace st7 4 S := by
    rw [hst7]; exact MPCProtocol.respectsSpace_mono hinvSubB_w.2 (by omega)
  -- Phase 9 & 10: prepRec + batchParallel recProto
  have hp9_run : p9_prepRec.run st8 1 = st9 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st8, st9]
    rw [unpackPair_packPair (by rw [distArray_length_eq hb]; omega)]; dsimp only []
    have h2b_len : (rEmbADist u ++ subADist u).length = 2 * b := by
      rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; omega
    rw [List.append_assoc, List.take_left' (distArray_length_eq hb _ u),
      List.drop_left' (distArray_length_eq hb _ u), List.take_left' (distArray_length_eq hb _ u),
      ← List.append_assoc, List.drop_left' h2b_len]
  have hp9_sp : p9_prepRec.RespectsSpace st8 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st8]; rw [packPair_length, List.length_append, List.length_append,
        distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb,
        distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp9_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        dsimp only [st9]; rw [packPair_length, List.length_append, List.length_append,
          distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb,
          distArray_length_eq hb]; omega)
  have hm_le : h * m_sub ≤ m := by dsimp only [m, cs, m_sub]; rw [List.prod_cons]
  have hslice_eq : ∀ (q : Fin h) (i : Fin m_sub),
      (subADist (sliceMachine (m := m) h m_sub hm_le q i) ++
        subBDist (sliceMachine (m := m) h m_sub hm_le q i)) =
      (distArray b (fun r ↦ encodeNatWord w (subPermA hB σA' q r).val) i ++
        distArray b (fun r ↦ encodeNatWord w (subPermB hB σB' q r).val) i) := by
    intro q i
    have hidx : ∀ off : Fin b,
        (mulAddFin (sliceMachine (m := m) h m_sub hm_le q i) off).val =
          q.val * B_blk + (mulAddFin i off).val := fun off ↦ by
      rw [mulAddFin_val, sliceMachine_val, mulAddFin_val]; dsimp only [B_blk]; ring
    have hq_i : ∀ off : Fin b,
        qOf (mulAddFin (sliceMachine (m := m) h m_sub hm_le q i) off) = q :=
      fun off ↦ Fin.ext (by
        dsimp only [qOf]; rw [hidx off, mul_comm, Nat.mul_add_div hB,
          Nat.div_eq_of_lt (mulAddFin i off).isLt, add_zero])
    have ht_i : ∀ off : Fin b,
        tOf (mulAddFin (sliceMachine (m := m) h m_sub hm_le q i) off) = mulAddFin i off :=
      fun off ↦ Fin.ext (by
        dsimp only [tOf]; rw [hidx off, mul_comm, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (mulAddFin i off).isLt])
    congr 1
    · dsimp only [subADist]; rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
      exact List.map_congr_left fun off _ ↦ by rw [hq_i off, ht_i off]
    · dsimp only [subBDist]; rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
      exact List.map_congr_left fun off _ ↦ by rw [hq_i off, ht_i off]
  have hbp_sp : (MPCProtocol.batchParallel (m := m) h m_sub hm_le hm_sub
      (fun _ ↦ recProto)).RespectsSpace (fun u ↦ subADist u ++ subBDist u) R_sub s_sub :=
    MPCProtocol.respectsSpace_batchParallel h m_sub hm_le hm_sub
      (fun _ ↦ recProto) (fun u ↦ subADist u ++ subBDist u) R_sub s_sub
      (fun q ↦ by
        have hfn := funext (hslice_eq q)
        rw [hfn]; exact (hrec (subPermA hB σA' q) (subPermB hB σB' q)).2)
      (fun u hu ↦ by
        have hmEq : m = h * m_sub := by dsimp only [m, cs, m_sub]; rw [List.prod_cons]
        have := u.isLt; omega)
  have hbp_run : ∀ u : Fin m,
      (MPCProtocol.batchParallel (m := m) h m_sub hm_le hm_sub
        (fun _ ↦ recProto)).run (fun v ↦ subADist v ++ subBDist v) R_sub u = subCDist u := by
    intro u
    have hmEq : m = h * m_sub := by dsimp only [m, cs, m_sub]; rw [List.prod_cons]
    let q : Fin h := ⟨u.val / m_sub, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hmEq]; exact u.isLt)⟩
    let i : Fin m_sub := ⟨u.val % m_sub, Nat.mod_lt _ hm_sub⟩
    have huEq : sliceMachine (m := m) h m_sub hm_le q i = u :=
      Fin.ext (by rw [sliceMachine_val]; exact Nat.div_add_mod' u.val m_sub)
    rw [← huEq, (MPCProtocol.run_batchParallel h m_sub hm_le hm_sub
      (fun _ ↦ recProto) _ R_sub).1 q i, funext (hslice_eq q),
      (hrec (subPermA hB σA' q) (subPermB hB σB' q)).1 i]
    dsimp only [subCDist]
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
    refine List.map_congr_left fun off _ ↦ ?_
    have hidx : (mulAddFin (sliceMachine (m := m) h m_sub hm_le q i) off).val =
        q.val * B_blk + (mulAddFin i off).val := by
      rw [mulAddFin_val, sliceMachine_val, mulAddFin_val]; dsimp only [B_blk]; ring
    have hq_i : qOf (mulAddFin (sliceMachine (m := m) h m_sub hm_le q i) off) = q :=
      Fin.ext (by dsimp only [qOf]; rw [hidx, mul_comm, Nat.mul_add_div hB,
        Nat.div_eq_of_lt (mulAddFin i off).isLt, add_zero])
    have ht_i : tOf (mulAddFin (sliceMachine (m := m) h m_sub hm_le q i) off) = mulAddFin i off :=
      Fin.ext (by dsimp only [tOf]; rw [hidx, mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (mulAddFin i off).isLt])
    rw [hq_i, ht_i]
  have hp10_w := MPCProtocol.withSaved_run_and_space h1 hs_sub_w hbp_sp
    (saved := fun u ↦ rEmbADist u ++ cEmbBDist u) (sS := 2 * b)
    (fun u ↦ by rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hp10_run : p10_rec.run st9 (R_sub + 2) = st10 :=
    funext fun u ↦ by rw [hp10_w.1 u, hbp_run u]
  have hp10_sp : p10_rec.RespectsSpace st9 (R_sub + 2) S :=
    MPCProtocol.respectsSpace_mono hp10_w.2 hS_geRec
  -- Phase 11 & 12: prepLift1 + lift1
  have hp11_run : p11_prepLift1.run st10 1 = st11 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st10, st11, subCDist]
    rw [unpackPair_packPair (by rw [distArray_length_eq hb]; omega)]; dsimp only []
    rw [List.take_left' (distArray_length_eq hb _ u), List.drop_left' (distArray_length_eq hb _ u)]
    congr 2
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
    refine List.map_congr_left fun off _ ↦ ?_
    simp only [Function.comp_apply,
      encodeNatWord_val (lt_trans (permBoxdot _ _ _).isLt hB_w), ← hmulAdd_div_B u off]
    rfl
  have hp11_sp : p11_prepLift1.RespectsSpace st10 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st10]
        rw [packPair_length, List.length_append, distArray_length_eq hb,
          distArray_length_eq hb, distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp11_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        dsimp only [st11]; rw [packPair_length, List.length_append, distArray_length_eq hb,
          distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hlift1 := mpcPermuteWVec_correct_and_space (k := 1) (m := m) (b := b) (w := w)
    (by omega) hb hn_w eSubC (fun idx ↦ ⟨[encodeNatWord w (eRow idx).val], rfl⟩)
  have hlift1_in : ∀ u : Fin m,
      (distArray b (fun idx ↦ encodeNatWord w (eSubC idx).val) u ++
        (distArray b (fun idx ↦ (⟨[encodeNatWord w (eRow idx).val], rfl⟩ : WVec w 1)) u).flatMap
          WVec.toList) =
      distArray b (fun idx ↦ encodeNatWord w (eSubC idx).val) u ++ rEmbADist u := fun u ↦ by
    congr 1; rw [flatMap_distArray_wvec1 hb]; dsimp only [rEmbADist]
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
    exact List.map_congr_left fun off _ ↦ by rw [heRow]; rfl
  have hlift1_w := MPCProtocol.withSaved_run_and_space h1 (by omega : (1 + 1) * b < 2 ^ w)
    hlift1.2 (saved := cEmbBDist) (sS := b) (fun u ↦ le_of_eq (distArray_length_eq hb _ u))
  have hst11 : st11 = fun v ↦ packPair w
      (distArray b (fun idx ↦ encodeNatWord w (eSubC idx).val) v ++
        (distArray b (fun idx ↦ (⟨[encodeNatWord w (eRow idx).val], rfl⟩ : WVec w 1)) v).flatMap
          WVec.toList) (cEmbBDist v) :=
    funext fun v ↦ by dsimp only [st11]; rw [hlift1_in v]
  have hp12_run : p12_lift1.run st11 4 = st12 := by
    funext u; rw [hst11, hlift1_w.1 u, hlift1.1 u]; dsimp only [st12, rAtCDist]
    congr 1; rw [flatMap_distArray_wvec1 hb]; rfl
  have hp12_sp : p12_lift1.RespectsSpace st11 4 S := by
    rw [hst11]; exact MPCProtocol.respectsSpace_mono hlift1_w.2 (by omega)
  -- Phase 13 & 14: prepLift2a + lift2a (`uP, rC`)
  have hp13_run : p13_prepLift2a.run st12 1 = st13 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st12, st13]
    rw [unpackPair_packPair (by rw [distArray_length_eq hb]; omega)]; dsimp only []
    congr 2
    rw [hcEmb_eq_eColDist, distArray_eq_map_finRange hb, distArray_eq_map_finRange hb,
      List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun off _ ↦ ?_
    simp only [pay2a, wvec2_toList, qOf, hmulAdd_div_B u off]
  have hp13_sp : p13_prepLift2a.RespectsSpace st12 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st12]; rw [packPair_length, distArray_length_eq hb,
        distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp13_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        dsimp only [st13]; rw [packPair_length, List.length_append, List.length_append,
          length_flatMap_wvec, distArray_length_eq hb, distArray_length_eq hb,
          distArray_length_eq hb]; omega)
  have hlift2a := mpcPermuteWVec_correct_and_space (k := 2) (m := m) (b := b) (w := w)
    (by omega) hb hn_w eRowAtC pay2a
  have hlift2a_w := MPCProtocol.withSaved_run_and_space h1 (by omega : (2 + 1) * b < 2 ^ w)
    hlift2a.2 (saved := fun u ↦ rAtCDist u ++ cEmbBDist u) (sS := 2 * b)
    (fun u ↦ by rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hpay2a_symm : ∀ r : Fin (m * b), pay2a (eRowAtC.symm r) = fwdWVec r := fun r ↦ by
    dsimp only [pay2a, fwdWVec]
    have hcol : eColAtC (eRowAtC.symm r) = uP r := by
      dsimp only [eColAtC, Equiv.trans_apply]; rw [eRowAtC.apply_symm_apply]
    have hq_eq : (qOf (eRowAtC.symm r)).val = (rC r).val := by
      have hdm := blockDiagPerm_symm_div_mod hB hEqN
        (fun q ↦ permBoxdot (subPermA hB σA' q) (subPermB hB σB' q)) (eRowAtC.symm r)
      have hr : eRow (eSubC.symm (eRowAtC.symm r)) = r := eRowAtC.apply_symm_apply r
      have hhe := heRow (eSubC.symm (eRowAtC.symm r))
      rw [hr] at hhe
      dsimp only [rC, qOf]
      conv_rhs => rw [hhe, eN.apply_symm_apply, rowColor_rowEmbA]
      exact hdm.1.symm
    rw [hcol, hq_eq]
  have hp14_run : p14_lift2a.run st13 4 = st14 := by
    funext u; rw [hlift2a_w.1 u, hlift2a.1 u]; dsimp only [st14]; congr 2
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
    exact List.map_congr_left fun off _ ↦ hpay2a_symm _
  have hp14_sp : p14_lift2a.RespectsSpace st13 4 S :=
    MPCProtocol.respectsSpace_mono hlift2a_w.2 (by omega)
  -- Phase 15 & 16: prepLift2b + lift2b (`uP⁻¹, cC`)
  have hp15_run : p15_prepLift2b.run st14 1 = st15 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st14, st15, rAtCDist]
    rw [unpackPair_packPair (by rw [length_flatMap_wvec, distArray_length_eq hb]; omega)]
    dsimp only []
    rw [List.take_left' (distArray_length_eq hb _ u), List.drop_left' (distArray_length_eq hb _ u)]
    congr 2
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb,
      List.flatMap_map, List.flatMap_map]
    refine List.flatMap_congr fun off _ ↦ ?_
    simp only [pay2b, wvec2_toList, qOf, hmulAdd_div_B u off]
  have hp15_sp : p15_prepLift2b.RespectsSpace st14 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st14]; rw [packPair_length, length_flatMap_wvec, List.length_append,
        distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp15_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        dsimp only [st15]; rw [packPair_length, List.length_append, length_flatMap_wvec,
          length_flatMap_wvec, distArray_length_eq hb, distArray_length_eq hb,
          distArray_length_eq hb]; omega)
  have hlift2b := mpcPermuteWVec_correct_and_space (k := 2) (m := m) (b := b) (w := w)
    (by omega) hb hn_w eColAtC pay2b
  have hlift2b_w := MPCProtocol.withSaved_run_and_space h1 (by omega : (2 + 1) * b < 2 ^ w)
    hlift2b.2 (saved := fun u ↦ (distArray b fwdWVec u).flatMap WVec.toList) (sS := 2 * b)
    (fun u ↦ by rw [length_flatMap_wvec, distArray_length_eq hb])
  have hpay2b_symm : ∀ c : Fin (m * b), pay2b (eColAtC.symm c) = invWVec c := fun c ↦ by
    dsimp only [pay2b, invWVec]
    have hrow : eRowAtC (eColAtC.symm c) = uP.symm c := by
      have h := eColAtC.apply_symm_apply c
      dsimp only [eColAtC, Equiv.trans_apply] at h
      exact uP.injective (by rw [uP.apply_symm_apply]; exact h)
    have hq_eq : (qOf (eColAtC.symm c)).val = (cC c).val := by
      have hdm := blockDiagPerm_symm_div_mod hB hEqN
        (fun q ↦ permBoxdot (subPermA hB σA' q) (subPermB hB σB' q)) (eColAtC.symm c)
      have hr : eRow (eSubC.symm (eColAtC.symm c)) = uP.symm c := hrow
      have hhe := heRow (eSubC.symm (eColAtC.symm c))
      rw [hr] at hhe
      have hc' : eN c = unionPerm hB σA' σB' (eN (uP.symm c)) := by
        have h := congrArg eN (uP.apply_symm_apply c)
        dsimp only [uP, Equiv.trans_apply] at h
        rw [eN.apply_symm_apply] at h
        exact h.symm
      dsimp only [cC, qOf]
      conv_rhs => rw [hc', colColor_unionPerm, hhe, eN.apply_symm_apply, rowColor_rowEmbA]
      exact hdm.1.symm
    rw [hrow, hq_eq]
  have hp16_run : p16_lift2b.run st15 4 = st16 := by
    funext u
    have hst15 : st15 = fun v ↦ packPair w
        (distArray b (fun idx ↦ encodeNatWord w (eColAtC idx).val) v ++
          (distArray b pay2b v).flatMap WVec.toList)
        ((distArray b fwdWVec v).flatMap WVec.toList) := by
      funext v; dsimp only [st15]; rw [hcEmb_eq_eColDist]
    rw [hst15, hlift2b_w.1 u, hlift2b.1 u]; dsimp only [st16]; congr 2
    rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
    exact List.map_congr_left fun off _ ↦ hpay2b_symm _
  have hp16_sp : p16_lift2b.RespectsSpace st15 4 S := by
    have hst15 : st15 = fun v ↦ packPair w
        (distArray b (fun idx ↦ encodeNatWord w (eColAtC idx).val) v ++
          (distArray b pay2b v).flatMap WVec.toList)
        ((distArray b fwdWVec v).flatMap WVec.toList) := by
      funext v; dsimp only [st15]; rw [hcEmb_eq_eColDist]
    rw [hst15]; exact MPCProtocol.respectsSpace_mono hlift2b_w.2 (by omega)
  -- Phase 17: finish
  have hp17_run : p17_finish.run st16 1 = fun u ↦
      distArray b (fun r ↦ encodeNatWord w (uP r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (rC r).val) u ++
        distArray b (fun c ↦ encodeNatWord w (uP.symm c).val) u ++
        distArray b (fun c ↦ encodeNatWord w (cC c).val) u := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st16]
    rw [unpackPair_packPair (by rw [length_flatMap_wvec, distArray_length_eq hb]; omega)]
    dsimp only []
    rw [decodeStream_wvec (by omega), decodeStream_wvec (by omega)]
    congr 1
    · congr 1
      · congr 1
        · rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
          exact List.map_congr_left fun _ _ ↦ by simp [fwdWVec, wvec2_toList]
        · rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
          exact List.map_congr_left fun _ _ ↦ by simp [fwdWVec, wvec2_toList]
      · rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
        exact List.map_congr_left fun _ _ ↦ by simp [invWVec, wvec2_toList]
    · rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb, List.map_map]
      exact List.map_congr_left fun _ _ ↦ by simp [invWVec, wvec2_toList]
  have hp17_sp : p17_finish.RespectsSpace st16 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st16]; rw [packPair_length, length_flatMap_wvec, length_flatMap_wvec,
        distArray_length_eq hb, distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h := congrFun hp17_run u; rw [MPCProtocol.run_localStep] at h; rw [h]
        rw [List.length_append, List.length_append, List.length_append, distArray_length_eq hb,
          distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb]; omega)
  -- Stitch all 17 phases
  have hRsplit : R = 1 + ((Rsort + 2) + (1 + (4 + (1 + ((Rsort + 2) + (1 + (4 + (1 +
      ((R_sub + 2) + (1 + (4 + (1 + (4 + (1 + (4 + 1))))))))))))))) := by
    dsimp only [R, stage1Rounds, Rsort]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeStage1Proto
    change (p1_prepA.seq 1 (p2_sortA.seq (Rsort + 2) (p3_prepInvB.seq 1 (p4_invB.seq 4
      (p5_prepB.seq 1 (p6_sortB.seq (Rsort + 2) (p7_prepInvSubB.seq 1 (p8_invSubB.seq 4
        (p9_prepRec.seq 1 (p10_rec.seq (R_sub + 2) (p11_prepLift1.seq 1 (p12_lift1.seq 4
          (p13_prepLift2a.seq 1 (p14_lift2a.seq 4 (p15_prepLift2b.seq 1
            (p16_lift2b.seq 4 p17_finish)))))))))))))))).run init _ u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, MPCProtocol.run_seq, hp3_run,
      MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run, MPCProtocol.run_seq, hp6_run,
      MPCProtocol.run_seq, hp7_run, MPCProtocol.run_seq, hp8_run, MPCProtocol.run_seq, hp9_run,
      MPCProtocol.run_seq, hp10_run, MPCProtocol.run_seq, hp11_run, MPCProtocol.run_seq, hp12_run,
      MPCProtocol.run_seq, hp13_run, MPCProtocol.run_seq, hp14_run, MPCProtocol.run_seq, hp15_run,
      MPCProtocol.run_seq, hp16_run, hp17_run]
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeStage1Proto
    change (p1_prepA.seq 1 (p2_sortA.seq (Rsort + 2) (p3_prepInvB.seq 1 (p4_invB.seq 4
      (p5_prepB.seq 1 (p6_sortB.seq (Rsort + 2) (p7_prepInvSubB.seq 1 (p8_invSubB.seq 4
        (p9_prepRec.seq 1 (p10_rec.seq (R_sub + 2) (p11_prepLift1.seq 1 (p12_lift1.seq 4
          (p13_prepLift2a.seq 1 (p14_lift2a.seq 4 (p15_prepLift2b.seq 1
            (p16_lift2b.seq 4 p17_finish)))))))))))))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    refine MPCProtocol.respectsSpace_seq hp3_sp ?_; rw [hp3_run]
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    refine MPCProtocol.respectsSpace_seq hp5_sp ?_; rw [hp5_run]
    refine MPCProtocol.respectsSpace_seq hp6_sp ?_; rw [hp6_run]
    refine MPCProtocol.respectsSpace_seq hp7_sp ?_; rw [hp7_run]
    refine MPCProtocol.respectsSpace_seq hp8_sp ?_; rw [hp8_run]
    refine MPCProtocol.respectsSpace_seq hp9_sp ?_; rw [hp9_run]
    refine MPCProtocol.respectsSpace_seq hp10_sp ?_; rw [hp10_run]
    refine MPCProtocol.respectsSpace_seq hp11_sp ?_; rw [hp11_run]
    refine MPCProtocol.respectsSpace_seq hp12_sp ?_; rw [hp12_run]
    refine MPCProtocol.respectsSpace_seq hp13_sp ?_; rw [hp13_run]
    refine MPCProtocol.respectsSpace_seq hp14_sp ?_; rw [hp14_run]
    refine MPCProtocol.respectsSpace_seq hp15_sp ?_; rw [hp15_run]
    refine MPCProtocol.respectsSpace_seq hp16_sp ?_; rw [hp16_run]
    exact hp17_sp

end UnitMongeStage1

end Papers.arxiv_2404_13486
