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

public import Papers.arxiv_2404_13486.UnitMongeStage1
public import Papers.arxiv_2404_13486.UnitMongeStepAssign
public import Papers.arxiv_2404_13486.UnitMongeStepSolve

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Full Single Recursion Level for Unit-Monge Matrix Multiplication

This module composes Stages 3.1, 3.2, and 3.3 of Jaehyun Koo, *An Optimal MPC Algorithm for
Subunit-Monge Matrix Multiplication, with Applications to LIS* (`arXiv:2404.13486`), into a single
fixed-width recursion-step protocol `unitMongeLevelProto` on `Fin (2 ^ w)`:
1. Stage 3.1 (`unitMongeStage1Proto`): subproblem compaction, `h`-way parallel recursion, and
   union lifting to `(unionPerm, rowColor, unionPerm⁻¹, colColor)`;
2. Stage 3.2 (`unitMongeGridLineProto`, run twice): vertical and horizontal grid-line cuts and
   adjacent boundary differences;
3. Stage 3.3 (`unitMongeBuildColorsProto`, `unitMongeEnumActiveProto`,
   `unitMongeAssignSubgridsProto`, `unitMongeFetchBoundariesProto`, four calls to
   `unitMongeFetchSliceProto`, and `unitMongeSolveAndMergeProto`): active-subgrid enumeration,
   load-balanced machine assignment, boundary and point delivery, local DP solving, and final merge
   to `permBoxdot σA σB`.

## Main definitions

- `levelRounds`: exact round count of one Section 3 recursion level.
- `levelLocalSpace`, `levelSpace`: per-machine word-space bounds of one Section 3 recursion level.
- `unitMongeLevelProto`: complete fixed-width single-level Section 3 MPC protocol.

## Main results

- `unitMongeLevel_correct_and_space`: exact correctness and `O_δ(b)` space bound for
  `unitMongeLevelProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section UnitMongeLevel

/-- Exact round count of `unitMongeLevelProto` given schedule length `csLen`, tree depth `L`,
base-`H` height `T`, and recursive subproblem round count `R_sub`. -/
abbrev levelRounds (csLen L T R_sub : ℕ) : ℕ :=
  stage1Rounds csLen R_sub + 2 * gridLineRounds csLen L T +
    (2 * colSortRounds csLen + 19) + enumActiveRounds csLen L +
    assignSubgridsRounds csLen L + fetchBoundariesRounds csLen L +
    4 * fetchSliceRounds csLen L + solveMergeRounds + 31

/-- Equational formula for `levelRounds`. -/
theorem levelRounds_eq (csLen L T R_sub : ℕ) :
    levelRounds csLen L T R_sub =
      stage1Rounds csLen R_sub + 2 * gridLineRounds csLen L T +
        (2 * colSortRounds csLen + 19) + enumActiveRounds csLen L +
        assignSubgridsRounds csLen L + fetchBoundariesRounds csLen L +
        4 * fetchSliceRounds csLen L + solveMergeRounds + 31 := by rfl

/-- Per-level local-work space bound (excluding recursive overhead). -/
abbrev levelLocalSpace (B L b : ℕ) : ℕ :=
  160 * ((L + 1) * B + 2) + 5000 * b + 64

/-- Equational formula for `levelLocalSpace`. -/
theorem levelLocalSpace_eq (B L b : ℕ) :
    levelLocalSpace B L b = 160 * ((L + 1) * B + 2) + 5000 * b + 64 := by rfl

/-- Total per-machine word-space bound of `unitMongeLevelProto` given recursive space `s_sub`. -/
abbrev levelSpace (B L b s_sub : ℕ) : ℕ :=
  max (2 * (s_sub + 2 * b) + 1) (levelLocalSpace B L b)

/-- Equational formula for `levelSpace`. -/
theorem levelSpace_eq (B L b s_sub : ℕ) :
    levelSpace B L b s_sub = max (2 * (s_sub + 2 * b) + 1) (levelLocalSpace B L b) := by rfl

/-- Complete fixed-width single-level Section 3 MPC protocol combining Stages 3.1, 3.2, and 3.3. -/
def unitMongeLevelProto (h H G qG b T B L w : ℕ) (hh : 2 ≤ h) (cs_rest : List ℕ)
    (hcs1_rest : ∀ c ∈ cs_rest, 1 ≤ c)
    (recProto : MPCProtocol cs_rest.prod (Fin (2 ^ w))) (R_sub : ℕ) :
    MPCProtocol (h :: cs_rest).prod (Fin (2 ^ w)) :=
  let cs := h :: cs_rest
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hr
    · omega
    · exact hcs1_rest c hr
  let m := cs.prod
  let R1 := stage1Rounds cs.length R_sub
  let Rgrid := gridLineRounds cs.length L T
  let Rcol := 2 * colSortRounds cs.length + 19
  let Renum := enumActiveRounds cs.length L
  let Rassign := assignSubgridsRounds cs.length L
  let Rbnds := fetchBoundariesRounds cs.length L
  let Rsl := fetchSliceRounds cs.length L
  let p1 := unitMongeStage1Proto h (by omega) cs_rest hcs1_rest b w recProto R_sub
  let p2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    packPair w (mem.take (2 * b)) mem
  let p3 := (unitMongeGridLineProto h H G qG b T B L w cs hcs1).withSaved Rgrid
  let p4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colTW, s1W) := unpackPair mem
    packPair w (s1W.drop (2 * b)) (packPair w colTW s1W)
  let p5 := (unitMongeGridLineProto h H G qG b T B L w cs hcs1).withSaved Rgrid
  let p6 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (rowTW, rest) := unpackPair mem
    let (colTW, s1W) := unpackPair rest
    packPair w s1W (packPair w (packPair w colTW rowTW) (s1W.take b))
  let p7 := (unitMongeBuildColorsProto b w cs hcs1).withSaved Rcol
  let p8 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colorsW, rest) := unpackPair mem
    let (tabsW, uPW) := unpackPair rest
    packPair w tabsW (packPair w colorsW (packPair w tabsW uPW))
  let p9 := (unitMongeEnumActiveProto h G qG b B L w cs hcs1).withSaved Renum
  let p10 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (active7W, rest1) := unpackPair mem
    let (colorsW, rest2) := unpackPair rest1
    packPair w (packPair w active7W colorsW) (packPair w colorsW rest2)
  let p11 := (unitMongeAssignSubgridsProto h b B L w cs hcs1).withSaved Rassign
  let p12 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (ass13W, rest1) := unpackPair mem
    let (colorsW, rest2) := unpackPair rest1
    let (tabsW, uPW) := unpackPair rest2
    packPair w (packPair w tabsW ass13W) (packPair w ass13W (packPair w colorsW uPW))
  let p13 := (unitMongeFetchBoundariesProto h qG b B L w cs hcs1).withSaved Rbnds
  let p14 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (bndsW, r1) := unpackPair mem
    let (ass13W, r2) := unpackPair r1
    let (colorsW, uPW) := unpackPair r2
    let (rowArrW, _) := unpackPair colorsW
    packPair w (packPair w rowArrW ass13W)
      (packPair w ass13W (packPair w colorsW (packPair w uPW bndsW)))
  let p15 := (unitMongeFetchSliceProto 5 6 b B L w cs hcs1).withSaved Rsl
  let p16 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (r0W, s14) := unpackPair mem
    let (ass13W, r1) := unpackPair s14
    let (colorsW, uBnds) := unpackPair r1
    let (rowArrW, colArrW) := unpackPair colorsW
    packPair w (packPair w rowArrW ass13W)
      (packPair w ass13W (packPair w colArrW (packPair w r0W uBnds)))
  let p17 := (unitMongeFetchSliceProto 7 8 b B L w cs hcs1).withSaved Rsl
  let p18 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (r1W, s16) := unpackPair mem
    let (ass13W, r1) := unpackPair s16
    let (colArrW, r2) := unpackPair r1
    let (r0W, uBnds) := unpackPair r2
    packPair w (packPair w colArrW ass13W)
      (packPair w ass13W (packPair w colArrW (packPair w (r0W ++ r1W) uBnds)))
  let p19 := (unitMongeFetchSliceProto 9 10 b B L w cs hcs1).withSaved Rsl
  let p20 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (c0W, s18) := unpackPair mem
    let (ass13W, r1) := unpackPair s18
    let (colArrW, r2) := unpackPair r1
    packPair w (packPair w colArrW ass13W) (packPair w c0W r2)
  let p21 := (unitMongeFetchSliceProto 11 12 b B L w cs hcs1).withSaved Rsl
  let p22 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (c1W, r1) := unpackPair mem
    let (c0W, r2) := unpackPair r1
    let (rowPtsW, r3) := unpackPair r2
    let (uPW, bndsW) := unpackPair r3
    packPair w uPW (packPair w bndsW (packPair w rowPtsW (c0W ++ c1W)))
  let p23 := unitMongeSolveAndMergeProto h G b w (by omega) cs hcs1
  p1.seq R1 <| p2.seq 1 <| p3.seq (Rgrid + 2) <| p4.seq 1 <| p5.seq (Rgrid + 2) <| p6.seq 1 <|
    p7.seq (Rcol + 2) <| p8.seq 1 <| p9.seq (Renum + 2) <| p10.seq 1 <| p11.seq (Rassign + 2) <|
      p12.seq 1 <| p13.seq (Rbnds + 2) <| p14.seq 1 <| p15.seq (Rsl + 2) <| p16.seq 1 <|
        p17.seq (Rsl + 2) <| p18.seq 1 <| p19.seq (Rsl + 2) <| p20.seq 1 <|
          p21.seq (Rsl + 2) <| p22.seq 1 p23

/-- Helper: `getD` at index `0..12` of `(assignedTripleEntry13 ... item).toList`. -/
private lemma assignedTripleEntry13_getD (G : ℕ) {w M h n : ℕ}
    (cutCol cutRow : Fin (M + 1) → Fin h → ℕ)
    (rowArr colArr : Fin n → WVec w 3)
    (item : ((Fin M × Fin M × Fin h) × Bool) × ℕ) (z : Fin (2 ^ w)) :
    let v := assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr item
    let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1
    v.toList.getD 0 z = encodeNatWord w item.1.1.1.val ∧
    v.toList.getD 1 z = encodeNatWord w item.1.1.2.1.val ∧
    v.toList.getD 3 z = encodeNatWord w (if item.1.2 then 1 else 0) ∧
    v.toList.getD 4 z = encodeNatWord w item.2 ∧
    v.toList.getD 5 z = encodeNatWord w (rk 0) ∧
    v.toList.getD 6 z = encodeNatWord w (rk 1) ∧
    v.toList.getD 7 z = encodeNatWord w (rk 2) ∧
    v.toList.getD 8 z = encodeNatWord w (rk 3) ∧
    v.toList.getD 9 z = encodeNatWord w (rk 4) ∧
    v.toList.getD 10 z = encodeNatWord w (rk 5) ∧
    v.toList.getD 11 z = encodeNatWord w (rk 6) ∧
    v.toList.getD 12 z = encodeNatWord w (rk 7) := by
  simp [assignedTripleEntry13_eq, wvec13_toList]

/-- Helper: `List.filter` commutes with `List.map` when the predicate factors through the map. -/
private lemma filter_map_eq {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (l : List α) (h : ∀ a ∈ l, p (f a) = q a) :
    (l.map f).filter p = (l.filter q).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons, h a List.mem_cons_self]
    cases q a <;> simp [ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

/-- End-to-end correctness and `O_δ(b)` space bound for one full Section 3 recursion level
`unitMongeLevelProto`. -/
theorem unitMongeLevel_correct_and_space {h H G qG b T B L w R_sub s_sub : ℕ}
    (hh : 2 ≤ h) (hH4 : 4 ≤ H) (hb : 0 < b) (hG : 0 < G) (hqG : 1 ≤ qG) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs_rest : List ℕ) (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (hnT : (h :: cs_rest).prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hHT_w : H ^ T < 2 ^ w)
    (h25n_w : 25 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : levelSpace B L b s_sub < 2 ^ w)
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
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (σA r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (σB r).val) u
    let P := unitMongeLevelProto h H G qG b T B L w hh cs_rest hcs1_rest recProto R_sub
    let R := levelRounds cs.length L T R_sub
    let S := levelSpace B L b s_sub
    (∀ u : Fin cs.prod, P.run init R u =
      distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1_rest init P R S
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
  let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
  let bT := (qG + 1) * h
  have hH : 0 < h := by omega
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have hn : 0 < n := Nat.mul_pos hm hb
  have hB_blk : 0 < B_blk := Nat.mul_pos (prod_pos_of_ge_one cs_rest hcs1_rest) hb
  have hbT : 0 < bT := Nat.mul_pos (Nat.succ_pos qG) hH
  have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
  have h1 : 1 < 2 ^ w := by omega
  have hS_loc : levelLocalSpace B L b ≤ S := le_max_right _ _
  have hS_rec : 2 * (s_sub + 2 * b) + 1 ≤ S := le_max_left _ _
  have hS_loc_w : levelLocalSpace B L b < 2 ^ w := lt_of_le_of_lt hS_loc hS_w
  have h2qGh : 2 * (qG + 1) * h ≤ b := by
    have h1' : 2 * (qG + 1) * h ≤ 2 * (qG + 1) * h * h := Nat.le_mul_of_pos_right _ hH
    have h2' : 2 * (qG + 1) * h * h ≤ 2 * (qG + 1) * h * h * H :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2bT : 2 * bT ≤ b := by
    have : 2 * bT = 2 * (qG + 1) * h := by dsimp only [bT]; ring
    omega
  have hM_le_n : M ≤ n := by
    have : n = M * G := by dsimp only [n, M]; rw [hbEq]; ring
    have := Nat.le_mul_of_pos_right M hG; omega
  have hm_le_n : m ≤ n := Nat.le_mul_of_pos_right m hb
  have h25n_w' : 25 * n + 2 < 2 ^ w := h25n_w
  have hloc_eq : levelLocalSpace B L b = 160 * ((L + 1) * B + 2) + 5000 * b + 64 := rfl
  have hM_w : M < 2 ^ w := by omega
  have hm_w : m < 2 ^ w := by omega
  have hn_w : n < 2 ^ w := by omega
  have hn1_w : n + 1 < 2 ^ w := by omega
  -- Canonical mathematical objects of this recursion level
  let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
  let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
  let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
  let uP : Equiv.Perm (Fin n) := eN.trans ((unionPerm hB_blk σA' σB').trans eN.symm)
  let rC : Fin n → Fin h := fun r ↦ rowColor σA' (eN r)
  let cC : Fin n → Fin h := fun c ↦ colColor σB' (eN c)
  let rowArr : Fin n → WVec w 3 := sortedColorVec w uP rC
  let colArr : Fin n → WVec w 3 := sortedColorVec w uP.symm cC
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
    let J : Fin (M + 1) := ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (M + 1) h ▸ idx.isLt)⟩
    let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ hH⟩
    wvec2 (encodeNatWord w (cutCol J k)) (encodeBiasInt w n (deltaCol J k))
  let rowTable : Fin ((M + 1) * h) → WVec w 2 := fun idx ↦
    let I : Fin (M + 1) := ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (M + 1) h ▸ idx.isLt)⟩
    let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ hH⟩
    wvec2 (encodeNatWord w (cutRow I k)) (encodeBiasInt w n (deltaRow I k))
  let allT := activeTripleList hH hB_blk σA' σB' G M
  let active7 : List (WVec w 7) := allT.map (activeTripleEntry G w M h cutCol cutRow)
  let assigned := assignedTripleList hH hB_blk σA' σB' G M m b w n cutCol cutRow rowArr colArr
  let assigned13 : List (WVec w 13) :=
    assigned.map (assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr)
  -- Per-machine word streams
  let uPW : Fin m → List (Fin (2 ^ w)) := distArray b fun r ↦ encodeNatWord w (uP r).val
  let rCW : Fin m → List (Fin (2 ^ w)) := distArray b fun r ↦ encodeNatWord w (rC r).val
  let uPInvW : Fin m → List (Fin (2 ^ w)) := distArray b fun c ↦ encodeNatWord w (uP.symm c).val
  let cCW : Fin m → List (Fin (2 ^ w)) := distArray b fun c ↦ encodeNatWord w (cC c).val
  let s1W : Fin m → List (Fin (2 ^ w)) := fun u ↦ uPW u ++ rCW u ++ uPInvW u ++ cCW u
  let colTW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray bT colTable u).flatMap WVec.toList
  let rowTW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray bT rowTable u).flatMap WVec.toList
  let tabsW : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (colTW u) (rowTW u)
  let rowArrW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b rowArr u).flatMap WVec.toList
  let colArrW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b colArr u).flatMap WVec.toList
  let colorsW : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (rowArrW u) (colArrW u)
  let act7W : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (distArray b (fun i : Fin active7.length ↦ active7[i.val]) u).flatMap WVec.toList
  let ass13W : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (distArray b (fun i : Fin assigned13.length ↦ assigned13[i.val]) u).flatMap WVec.toList
  -- Stream length bounds
  have huPW_len : ∀ u, (uPW u).length = b := fun u ↦ distArray_length_eq hb _ u
  have hrCW_len : ∀ u, (rCW u).length = b := fun u ↦ distArray_length_eq hb _ u
  have huPI_len : ∀ u, (uPInvW u).length = b := fun u ↦ distArray_length_eq hb _ u
  have hcCW_len : ∀ u, (cCW u).length = b := fun u ↦ distArray_length_eq hb _ u
  have hs1W_len : ∀ u, (s1W u).length = 4 * b := fun u ↦ by
    dsimp only [s1W]; simp only [List.length_append, huPW_len, hrCW_len, huPI_len, hcCW_len]; ring
  have hcolTW_len : ∀ u, (colTW u).length ≤ b := fun u ↦ by
    dsimp only [colTW]; rw [length_flatMap_wvec]; have := distArray_length_le hbT colTable u; omega
  have hrowTW_len : ∀ u, (rowTW u).length ≤ b := fun u ↦ by
    dsimp only [rowTW]; rw [length_flatMap_wvec]; have := distArray_length_le hbT rowTable u; omega
  have htabsW_len : ∀ u, (tabsW u).length ≤ 2 * b + 1 := fun u ↦ by
    dsimp only [tabsW]; rw [packPair_length]; have := hcolTW_len u; have := hrowTW_len u; omega
  have hrowArrW_len : ∀ u, (rowArrW u).length = 3 * b := fun u ↦ by
    dsimp only [rowArrW]; rw [length_flatMap_wvec, distArray_length_eq hb]
  have hcolArrW_len : ∀ u, (colArrW u).length = 3 * b := fun u ↦ by
    dsimp only [colArrW]; rw [length_flatMap_wvec, distArray_length_eq hb]
  have hcolorsW_len : ∀ u, (colorsW u).length = 6 * b + 1 := fun u ↦ by
    dsimp only [colorsW]; rw [packPair_length, hrowArrW_len, hcolArrW_len]; omega
  have hact7W_len : ∀ u, (act7W u).length ≤ 7 * b := fun u ↦ by
    dsimp only [act7W]; rw [length_flatMap_wvec]; have := distArray_length_le hb
      (fun i : Fin active7.length ↦ active7[i.val]) u; omega
  have hass13W_len : ∀ u, (ass13W u).length ≤ 13 * b := fun u ↦ by
    dsimp only [ass13W]; rw [length_flatMap_wvec]; have := distArray_length_le hb
      (fun i : Fin assigned13.length ↦ assigned13[i.val]) u; omega
  -- Load and structural invariants of `assigned` and `assigned13`
  have hass_spec := assignedTripleList_spec (w := w) hh hH4 hb hG hqG hbEq hq_fit cs_rest hcs1_rest
    (by omega) σA σB
  dsimp only at hass_spec
  rcases hass_spec with ⟨hmap_allT, hdst_lt, _, _, htot_w, hload_w⟩
  have hallT_len : allT.length ≤ m * b := by
    have h1' : allT.length ≤ (h - 1) * (2 * M - 1) :=
      activeTripleList_length_le hH hB_blk σA' σB' G M
    have h2' : (h - 1) * (2 * M - 1) ≤ h * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
    have h3' : h * (2 * M) = m * (2 * qG * h) := by dsimp only [M]; ring
    have h4' : 2 * qG * h ≤ b := by
      have : 2 * qG * h ≤ 2 * (qG + 1) * h := Nat.mul_le_mul_right h (by omega)
      omega
    have h5' : m * (2 * qG * h) ≤ m * b := Nat.mul_le_mul_left m h4'
    omega
  have hass_len_eq : assigned.length = allT.length :=
    (List.length_map _).symm.trans (congrArg List.length hmap_allT)
  have hass13_len : assigned13.length ≤ m * b := by
    dsimp only [assigned13]; rw [List.length_map, hass_len_eq]; exact hallT_len
  have hrk_le_n : ∀ (t : Fin M × Fin M × Fin h) (k : Fin 8),
      tripleRank8 G w M h n cutCol cutRow rowArr colArr t k ≤ n := fun t k ↦ by
    fin_cases k <;> exact rankLt_le_card ..
  have hrk_pair_le : ∀ (t : Fin M × Fin M × Fin h),
      tripleRank8 G w M h n cutCol cutRow rowArr colArr t 0 ≤
        tripleRank8 G w M h n cutCol cutRow rowArr colArr t 1 ∧
      tripleRank8 G w M h n cutCol cutRow rowArr colArr t 2 ≤
        tripleRank8 G w M h n cutCol cutRow rowArr colArr t 3 ∧
      tripleRank8 G w M h n cutCol cutRow rowArr colArr t 4 ≤
        tripleRank8 G w M h n cutCol cutRow rowArr colArr t 5 ∧
      tripleRank8 G w M h n cutCol cutRow rowArr colArr t 6 ≤
        tripleRank8 G w M h n cutCol cutRow rowArr colArr t 7 := fun t ↦ by
    have hIG : (t.1.val + 1) * G ≤ h * B_blk := by
      have h1' : (t.1.val + 1) * G ≤ M * G := Nat.mul_le_mul_right G t.1.isLt
      have h2' : M * G = n := by dsimp only [n, M]; rw [hbEq]; ring
      omega
    have hJG : (t.2.1.val + 1) * G ≤ h * B_blk := by
      have h1' : (t.2.1.val + 1) * G ≤ M * G := Nat.mul_le_mul_right G t.2.1.isLt
      have h2' : M * G = n := by dsimp only [n, M]; rw [hbEq]; ring
      omega
    have hmono : ∀ (A : Fin n → WVec w 3) (c lo hi : ℕ), lo ≤ hi → hi ≤ n →
        rankLt A (wvec3 (encodeNatWord w c) (encodeNatWord w lo) (encodeNatWord w 0)) ≤
          rankLt A (wvec3 (encodeNatWord w c) (encodeNatWord w hi) (encodeNatWord w 0)) := by
      intro A c lo hi hlo hhi
      have hle : wvec3 (encodeNatWord w c) (encodeNatWord w lo) (encodeNatWord w 0) ≤
          wvec3 (encodeNatWord w c) (encodeNatWord w hi) (encodeNatWord w 0) := by
        rw [wvec3_le_iff, Prod.Lex.le_iff]
        right; refine ⟨rfl, ?_⟩
        rw [Prod.Lex.le_iff]
        by_cases heq : lo = hi
        · right; exact ⟨by rw [heq], le_rfl⟩
        · left
          change (encodeNatWord w lo).val < (encodeNatWord w hi).val
          rw [encodeNatWord_val (lt_of_le_of_lt (le_trans hlo hhi) hn_w),
            encodeNatWord_val (lt_of_le_of_lt hhi hn_w)]; omega
      rw [rankLt_eq_card_filter, rankLt_eq_card_filter]
      refine Finset.card_le_card fun i hi' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      exact lt_of_lt_of_le hi' hle
    refine ⟨hmono rowArr t.2.2.val _ _ (le_max_left _ _) ?_,
      hmono rowArr (t.2.2.val + 1) _ _ (le_max_left _ _) ?_,
      hmono colArr t.2.2.val _ _ (le_max_left _ _) ?_,
      hmono colArr (t.2.2.val + 1) _ _ (le_max_left _ _) ?_⟩
    · have : cutCol t.2.1.succ t.2.2 ≤ h * B_blk + 1 := optCutFromCmp_le ..
      have : t.1.val * G ≤ (t.1.val + 1) * G := Nat.mul_le_mul_right G (Nat.le_succ _)
      omega
    · have : cutCol t.2.1.succ t.2.2 ≤ h * B_blk + 1 := optCutFromCmp_le ..
      have : t.1.val * G ≤ (t.1.val + 1) * G := Nat.mul_le_mul_right G (Nat.le_succ _)
      omega
    · have : cutRow t.1.succ t.2.2 ≤ h * B_blk + 1 := optCutFromCmp_le ..
      have : t.2.1.val * G ≤ (t.2.1.val + 1) * G := Nat.mul_le_mul_right G (Nat.le_succ _)
      omega
    · have : cutRow t.1.succ t.2.2 ≤ h * B_blk + 1 := optCutFromCmp_le ..
      have : t.2.1.val * G ≤ (t.2.1.val + 1) * G := Nat.mul_le_mul_right G (Nat.le_succ _)
      omega
  have hfilter_ass : ∀ u : Fin m,
      assigned13.filter (fun v ↦ decide ((v.toList.getD 4 (encodeNatWord w 0)).val = u.val)) =
      (assigned.filter fun item ↦ decide (item.2 = u.val)).map
        (assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr) := fun u ↦
    filter_map_eq _ _ _ assigned (fun item hitem ↦ by
      have hg := (assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
        (encodeNatWord w 0)).2.2.2.1
      rw [hg, encodeNatWord_val (lt_trans (hdst_lt item hitem) hm_w)])
  -- Local round aliases and sub-protocol aliases matching `unitMongeLevelProto`
  let R1 := stage1Rounds cs.length R_sub
  let Rgrid := gridLineRounds cs.length L T
  let Rcol := 2 * colSortRounds cs.length + 19
  let Renum := enumActiveRounds cs.length L
  let Rassign := assignSubgridsRounds cs.length L
  let Rbnds := fetchBoundariesRounds cs.length L
  let Rsl := fetchSliceRounds cs.length L
  let p1 := unitMongeStage1Proto h (by omega) cs_rest hcs1_rest b w recProto R_sub
  let p2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    packPair w (mem.take (2 * b)) mem
  let p3 := (unitMongeGridLineProto h H G qG b T B L w cs hcs1).withSaved Rgrid
  let p4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colTW', s1W') := unpackPair mem
    packPair w (s1W'.drop (2 * b)) (packPair w colTW' s1W')
  let p5 := (unitMongeGridLineProto h H G qG b T B L w cs hcs1).withSaved Rgrid
  let p6 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (rowTW', rest) := unpackPair mem
    let (colTW', s1W') := unpackPair rest
    packPair w s1W' (packPair w (packPair w colTW' rowTW') (s1W'.take b))
  let p7 := (unitMongeBuildColorsProto b w cs hcs1).withSaved Rcol
  let p8 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colorsW', rest) := unpackPair mem
    let (tabsW', uPW') := unpackPair rest
    packPair w tabsW' (packPair w colorsW' (packPair w tabsW' uPW'))
  let p9 := (unitMongeEnumActiveProto h G qG b B L w cs hcs1).withSaved Renum
  let p10 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (active7W', rest1) := unpackPair mem
    let (colorsW', rest2) := unpackPair rest1
    packPair w (packPair w active7W' colorsW') (packPair w colorsW' rest2)
  let p11 := (unitMongeAssignSubgridsProto h b B L w cs hcs1).withSaved Rassign
  let p12 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (ass13W', rest1) := unpackPair mem
    let (colorsW', rest2) := unpackPair rest1
    let (tabsW', uPW') := unpackPair rest2
    packPair w (packPair w tabsW' ass13W') (packPair w ass13W' (packPair w colorsW' uPW'))
  let p13 := (unitMongeFetchBoundariesProto h qG b B L w cs hcs1).withSaved Rbnds
  let p14 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (bndsW', r1) := unpackPair mem
    let (ass13W', r2) := unpackPair r1
    let (colorsW', uPW') := unpackPair r2
    let (rowArrW', _) := unpackPair colorsW'
    packPair w (packPair w rowArrW' ass13W')
      (packPair w ass13W' (packPair w colorsW' (packPair w uPW' bndsW')))
  let p15 := (unitMongeFetchSliceProto 5 6 b B L w cs hcs1).withSaved Rsl
  let p16 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (r0W', s14) := unpackPair mem
    let (ass13W', r1) := unpackPair s14
    let (colorsW', uBnds) := unpackPair r1
    let (rowArrW', colArrW') := unpackPair colorsW'
    packPair w (packPair w rowArrW' ass13W')
      (packPair w ass13W' (packPair w colArrW' (packPair w r0W' uBnds)))
  let p17 := (unitMongeFetchSliceProto 7 8 b B L w cs hcs1).withSaved Rsl
  let p18 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (r1W', s16) := unpackPair mem
    let (ass13W', r1) := unpackPair s16
    let (colArrW', r2) := unpackPair r1
    let (r0W', uBnds) := unpackPair r2
    packPair w (packPair w colArrW' ass13W')
      (packPair w ass13W' (packPair w colArrW' (packPair w (r0W' ++ r1W') uBnds)))
  let p19 := (unitMongeFetchSliceProto 9 10 b B L w cs hcs1).withSaved Rsl
  let p20 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (c0W', s18) := unpackPair mem
    let (ass13W', r1) := unpackPair s18
    let (colArrW', r2) := unpackPair r1
    packPair w (packPair w colArrW' ass13W') (packPair w c0W' r2)
  let p21 := (unitMongeFetchSliceProto 11 12 b B L w cs hcs1).withSaved Rsl
  let p22 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (c1W', r1) := unpackPair mem
    let (c0W', r2) := unpackPair r1
    let (rowPtsW', r3) := unpackPair r2
    let (uPW', bndsW') := unpackPair r3
    packPair w uPW' (packPair w bndsW' (packPair w rowPtsW' (c0W' ++ c1W')))
  let p23 := unitMongeSolveAndMergeProto h G b w (by omega) cs hcs1
  -- Phase 1: Stage 3.1
  have hs1 := unitMongeStage1_correct_and_space hh hb cs_rest hcs (by omega) hn_w (by omega)
    (by omega) recProto hrec σA σB
  have hp1_run : p1.run init R1 = s1W := funext hs1.1
  have hp1_sp : p1.RespectsSpace init R1 S :=
    MPCProtocol.respectsSpace_mono hs1.2 (max_le hS_rec (le_trans (by omega) hS_loc))
  -- Phase 2 & 3: Grid-line columns
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (uPW u ++ rCW u) (s1W u)
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (colTW u) (s1W u)
  have hp2_run : p2.run s1W 1 = st2 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [s1W, st2]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (uPW u),
      List.take_left' (by rw [List.length_append, huPW_len, hrCW_len]; omega)]
  have hp2_sp : p2.RespectsSpace s1W 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (by rw [hs1W_len u]; omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp2_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2]; rw [packPair_length, List.length_append, huPW_len, hrCW_len, hs1W_len]
        exact le_trans (by omega) hS_loc)
  have hgc := unitMongeGridLine_col_spec hh (by omega) hb hB hL hbEq hq_fit cs_rest hcs hmL hnT
    h10 hL_w hB_w hHT_w (by omega) (by simp only [gridLineSpace_eq, levelLocalSpace] at *; omega)
    σA σB
  have hgcW := MPCProtocol.withSaved_run_and_space h1
    (by simp only [gridLineSpace_eq, levelLocalSpace] at *; omega) hgc.2
    (saved := s1W) (sS := 4 * b) (fun u ↦ le_of_eq (hs1W_len u))
  have hp3_run : p3.run st2 (Rgrid + 2) = st3 := funext fun u ↦ by rw [hgcW.1 u, hgc.1 u]
  have hp3_sp : p3.RespectsSpace st2 (Rgrid + 2) S :=
    MPCProtocol.respectsSpace_mono hgcW.2 (le_trans (by
      simp only [gridLineSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Phase 4 & 5: Grid-line rows
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (uPInvW u ++ cCW u) (packPair w (colTW u) (s1W u))
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (rowTW u) (packPair w (colTW u) (s1W u))
  have hp4_run : p4.run st3 1 = st4 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st3, st4]
    rw [unpackPair_packPair (lt_of_le_of_lt (hcolTW_len u) (by omega))]
    dsimp only [s1W]
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (uPW u),
      List.drop_left' (by rw [List.length_append, huPW_len, hrCW_len]; omega)]
  have hp4_sp : p4.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st3]; rw [packPair_length, hs1W_len]; have := hcolTW_len u
        exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp4_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st4]; rw [packPair_length, packPair_length, List.length_append, huPI_len,
          hcCW_len, hs1W_len]; have := hcolTW_len u; exact le_trans (by omega) hS_loc)
  have hgr := unitMongeGridLine_row_spec hh (by omega) hb hB hL hbEq hq_fit cs_rest hcs hmL hnT
    h10 hL_w hB_w hHT_w (by omega) (by simp only [gridLineSpace_eq, levelLocalSpace] at *; omega)
    σA σB
  have hgrW := MPCProtocol.withSaved_run_and_space h1
    (by simp only [gridLineSpace_eq, levelLocalSpace] at *; omega) hgr.2
    (saved := fun u ↦ packPair w (colTW u) (s1W u)) (sS := 5 * b + 1)
    (fun u ↦ by rw [packPair_length, hs1W_len]; have := hcolTW_len u; omega)
  have hp5_run : p5.run st4 (Rgrid + 2) = st5 := funext fun u ↦ by rw [hgrW.1 u, hgr.1 u]
  have hp5_sp : p5.RespectsSpace st4 (Rgrid + 2) S :=
    MPCProtocol.respectsSpace_mono hgrW.2 (le_trans (by
      simp only [gridLineSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Phase 6 & 7: Build sorted color tables
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (s1W u) (packPair w (tabsW u) (uPW u))
  let st7 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (colorsW u) (packPair w (tabsW u) (uPW u))
  have hp6_run : p6.run st5 1 = st6 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st5, st6, tabsW]
    rw [unpackPair_packPair (lt_of_le_of_lt (hrowTW_len u) (by omega))]
    dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hcolTW_len u) (by omega))]
    dsimp only [s1W]
    rw [List.append_assoc, List.append_assoc, List.take_left' (huPW_len u)]
  have hp6_sp : p6.RespectsSpace st5 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st5]; rw [packPair_length, packPair_length, hs1W_len]
        have := hrowTW_len u; have := hcolTW_len u; exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp6_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st6]; rw [packPair_length, packPair_length, hs1W_len, huPW_len]
        have := htabsW_len u; exact le_trans (by omega) hS_loc)
  have hbc := unitMongeBuildColors_correct_and_space hb cs hcs h1 (by omega) (by omega) uP rC cC
  have hbcW := MPCProtocol.withSaved_run_and_space h1 (by omega : 28 * b + 1 < 2 ^ w) hbc.2
    (saved := fun u ↦ packPair w (tabsW u) (uPW u)) (sS := 3 * b + 2)
    (fun u ↦ by rw [packPair_length, huPW_len]; have := htabsW_len u; omega)
  have hp7_run : p7.run st6 (Rcol + 2) = st7 := funext fun u ↦ by rw [hbcW.1 u, hbc.1 u]
  have hp7_sp : p7.RespectsSpace st6 (Rcol + 2) S :=
    MPCProtocol.respectsSpace_mono hbcW.2 (le_trans (by dsimp only [levelLocalSpace]; omega) hS_loc)
  -- Phase 8 & 9: Enumerate active triples
  let sv8 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (colorsW u) (packPair w (tabsW u) (uPW u))
  have hsv8_len : ∀ u, (sv8 u).length ≤ 9 * b + 4 := fun u ↦ by
    dsimp only [sv8]; rw [packPair_length, hcolorsW_len, packPair_length, huPW_len]
    have := htabsW_len u; omega
  let st8 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (tabsW u) (sv8 u)
  let st9 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (act7W u) (sv8 u)
  have hp8_run : p8.run st7 1 = st8 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st7, st8, sv8]
    rw [unpackPair_packPair (by rw [hcolorsW_len]; omega)]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (htabsW_len u) (by omega))]
  have hp8_sp : p8.RespectsSpace st7 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st7]; rw [packPair_length, hcolorsW_len, packPair_length, huPW_len]
        have := htabsW_len u; exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp8_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st8]; rw [packPair_length]; have := htabsW_len u; have := hsv8_len u
        exact le_trans (by omega) hS_loc)
  have hea := unitMongeEnumActive_correct_and_space hh hb hG hqG hB hL hbEq h2qGh cs_rest hcs hmL
    h10 hL_w hB_w (by omega) (by simp only [enumActiveSpace_eq, levelLocalSpace] at *; omega) σA σB
  have heaW := MPCProtocol.withSaved_run_and_space h1
    (by simp only [enumActiveSpace_eq, levelLocalSpace] at *; omega) hea.2
    (saved := sv8) (sS := 9 * b + 4) hsv8_len
  have hp9_run : p9.run st8 (Renum + 2) = st9 := funext fun u ↦ by rw [heaW.1 u, hea.1 u]
  have hp9_sp : p9.RespectsSpace st8 (Renum + 2) S :=
    MPCProtocol.respectsSpace_mono heaW.2 (le_trans (by
      simp only [enumActiveSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Phase 10 & 11: Assign subgrids
  let st10 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (act7W u) (colorsW u)) (sv8 u)
  let st11 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (ass13W u) (sv8 u)
  have hp10_run : p10.run st9 1 = st10 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st9, st10, sv8]
    rw [unpackPair_packPair (lt_of_le_of_lt (hact7W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (by rw [hcolorsW_len]; omega)]
  have hp10_sp : p10.RespectsSpace st9 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st9]; rw [packPair_length]; have := hact7W_len u; have := hsv8_len u
        exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp10_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st10]; rw [packPair_length, packPair_length, hcolorsW_len]
        have := hact7W_len u; have := hsv8_len u; exact le_trans (by omega) hS_loc)
  have has := unitMongeAssignSubgrids_correct_and_space hh hH4 hb hG hqG hB hL hbEq hq_fit cs_rest
    hcs hmL h10 hL_w hB_w h25n_w
    (by simp only [assignSubgridsSpace_eq, levelLocalSpace] at *; omega) σA σB
  have hasW := MPCProtocol.withSaved_run_and_space h1
    (by simp only [assignSubgridsSpace_eq, levelLocalSpace] at *; omega) has.2
    (saved := sv8) (sS := 9 * b + 4) hsv8_len
  have hp11_run : p11.run st10 (Rassign + 2) = st11 := funext fun u ↦ by rw [hasW.1 u, has.1 u]
  have hp11_sp : p11.RespectsSpace st10 (Rassign + 2) S :=
    MPCProtocol.respectsSpace_mono hasW.2 (le_trans (by
      simp only [assignSubgridsSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Phase 12 & 13: Fetch boundaries
  let sv12 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (ass13W u) (packPair w (colorsW u) (uPW u))
  have hsv12_len : ∀ u, (sv12 u).length ≤ 20 * b + 3 := fun u ↦ by
    dsimp only [sv12]; rw [packPair_length, packPair_length, hcolorsW_len, huPW_len]
    have := hass13W_len u; omega
  let st12 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (tabsW u) (ass13W u)) (sv12 u)
  have hp12_run : p12.run st11 1 = st12 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st11, st12, sv8, sv12]
    rw [unpackPair_packPair (lt_of_le_of_lt (hass13W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (by rw [hcolorsW_len]; omega)]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (htabsW_len u) (by omega))]
  have hp12_sp : p12.RespectsSpace st11 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st11]; rw [packPair_length]; have := hass13W_len u; have := hsv8_len u
        exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp12_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st12]; rw [packPair_length, packPair_length]
        have := htabsW_len u; have := hass13W_len u; have := hsv12_len u
        exact le_trans (by omega) hS_loc)
  have hfb := unitMongeFetchBoundaries_correct_and_space hh hb hB hL h2qGh cs hcs hmL h10 hL_w
    hB_w (by dsimp only [cs]; omega)
    (by simp only [fetchBoundariesSpace_eq, levelLocalSpace] at *; omega)
    colTable rowTable assigned13 hass13_len
    (fun v hv ↦ by
      rcases List.mem_map.mp hv with ⟨item, hitem, rfl⟩
      have hg := assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item (encodeNatWord w 0)
      rw [hg.1, hg.2.1, hg.2.2.2.1, encodeNatWord_val (lt_trans item.1.1.1.isLt hM_w),
        encodeNatWord_val (lt_trans item.1.1.2.1.isLt hM_w),
        encodeNatWord_val (lt_trans (hdst_lt item hitem) hm_w)]
      exact ⟨item.1.1.1.isLt, item.1.1.2.1.isLt, hdst_lt item hitem⟩)
    (by
      dsimp only [assigned13]; rw [List.map_map]
      have hle_const : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
          (l.map ((fun v : WVec w 13 ↦
            if (v.toList.getD 3 (encodeNatWord w 0)).val = 1 then h else 0) ∘
              assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr)).sum ≤
          l.length * h := fun l ↦ by
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons]
          have : (t.length + 1) * h = h + t.length * h := by ring
          dsimp only [Function.comp_apply]; split_ifs <;> omega
      have h1' := hle_const assigned
      rw [hass_len_eq] at h1'
      have h2' : allT.length ≤ (h - 1) * (2 * M - 1) :=
        activeTripleList_length_le hH hB_blk σA' σB' G M
      have h3' : (h - 1) * (2 * M - 1) ≤ h * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
      have h4' : allT.length * h ≤ m * (2 * qG * h * h) := by
        calc allT.length * h ≤ (h * (2 * M)) * h := Nat.mul_le_mul_right h (le_trans h2' h3')
          _ = m * (2 * qG * h * h) := by dsimp only [M]; ring
      have h5' : 2 * qG * h * h ≤ b := by
        have ha : 2 * qG * h * h ≤ 2 * (qG + 1) * h * h :=
          Nat.mul_le_mul_right h (Nat.mul_le_mul_right h (by omega))
        have hb' : 2 * (qG + 1) * h * h ≤ 2 * (qG + 1) * h * h * H :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact le_trans h1' (le_trans h4' (Nat.mul_le_mul_left m h5')))
    (fun u ↦ by
      rw [hfilter_ass u, List.map_map]
      have hle_w : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
          2 * (l.map ((fun v : WVec w 13 ↦
            if (v.toList.getD 3 (encodeNatWord w 0)).val = 1 then h else 0) ∘
              assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr)).sum ≤
          (l.map fun item ↦
            tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum := by
        intro l
        induction l with
        | nil => simp
        | cons item tl ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          have hhd : 2 * (if ((assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr
              item).toList.getD 3 (encodeNatWord w 0)).val = 1 then h else 0) ≤
              tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2 := by
            rw [(assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
              (encodeNatWord w 0)).2.2.1]
            rw [tripleWeightVal_eq]
            cases item.1.2
            · simp only [Bool.false_eq_true, ↓reduceIte, encodeNatWord_val (by omega : 0 < 2 ^ w),
                show (0 : ℕ) ≠ 1 by decide]; omega
            · simp only [↓reduceIte, encodeNatWord_val h1]; omega
          dsimp only [Function.comp_apply] at *; omega
      have h1' := hle_w (assigned.filter fun item ↦ decide (item.2 = u.val))
      have h2' : ((assigned.filter fun item ↦ decide (item.2 = u.val)).map fun item ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum <
          48 * b := hload_w u
      omega)
  have hfbW := MPCProtocol.withSaved_run_and_space h1
    (by simp only [fetchBoundariesSpace_eq, levelLocalSpace] at *; omega) hfb.2
    (saved := sv12) (sS := 20 * b + 3) hsv12_len
  let bnds : Fin m → List (WVec w 7) := fun u ↦
    decodeStream 7 (by omega) (WVec.ofList? 7)
      ((unitMongeFetchBoundariesProto h qG b B L w cs hcs1).run
        (fun v ↦ packPair w (tabsW v) (ass13W v)) Rbnds u)
  let bndsW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (bnds u).flatMap WVec.toList
  let bndTarget : Fin m → List (WVec w 7) := fun u ↦
    (assigned.filter fun item ↦ decide (item.2 = u.val)).flatMap fun item ↦
      if item.1.2 then
        let I := item.1.1.1; let J := item.1.1.2.1
        (List.finRange h).map fun k : Fin h ↦
          wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w k.val)
            (encodeNatWord w (cutRow I.castSucc k)) (encodeBiasInt w n (deltaRow I.castSucc k))
            (encodeNatWord w (cutCol J.succ k)) (encodeBiasInt w n (deltaCol J.succ k))
      else []
  have hbnds_p : ∀ u, (bnds u).Perm (bndTarget u) := fun u ↦ by
    have hp := (hfb.1 u).2
    dsimp only [bnds]
    refine hp.trans (List.Perm.of_eq ?_)
    dsimp only []
    rw [hfilter_ass u, List.flatMap_map]
    refine List.flatMap_congr fun item _ ↦ ?_
    have hg := assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item (encodeNatWord w 0)
    simp only [hg.1, hg.2.1, hg.2.2.1]
    cases item.1.2
    · simp only [Bool.false_eq_true, ↓reduceIte, encodeNatWord_val (by omega : 0 < 2 ^ w),
        show (0 : ℕ) ≠ 1 by decide]
    · simp only [↓reduceIte, encodeNatWord_val h1]
      refine List.map_congr_left fun k _ ↦ ?_
      have hI := encodeNatWord_val (lt_trans item.1.1.1.isLt hM_w)
      have hJ := encodeNatWord_val (lt_trans item.1.1.2.1.isLt hM_w)
      have hr_lt : item.1.1.1.val * h + k.val < (M + 1) * h := by
        have h1' : (item.1.1.1.val + 1) * h ≤ (M + 1) * h :=
          Nat.mul_le_mul_right h (Nat.lt_succ_of_lt item.1.1.1.isLt)
        have h2' : (item.1.1.1.val + 1) * h = item.1.1.1.val * h + h := by ring
        have := k.isLt; omega
      have hc_lt : (item.1.1.2.1.val + 1) * h + k.val < (M + 1) * h := by
        have h1' : (item.1.1.2.1.val + 2) * h ≤ (M + 1) * h :=
          Nat.mul_le_mul_right h (Nat.succ_le_of_lt (Nat.succ_lt_succ item.1.1.2.1.isLt))
        have h2' : (item.1.1.2.1.val + 2) * h = (item.1.1.2.1.val + 1) * h + h := by ring
        have := k.isLt; omega
      have hdivR : (item.1.1.1.val * h + k.val) / h = item.1.1.1.val := by
        rw [mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt k.isLt, add_zero]
      have hmodR : (item.1.1.1.val * h + k.val) % h = k.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hdivC : ((item.1.1.2.1.val + 1) * h + k.val) / h = item.1.1.2.1.val + 1 := by
        rw [mul_comm, Nat.mul_add_div hH, Nat.div_eq_of_lt k.isLt, add_zero]
      have hmodC : ((item.1.1.2.1.val + 1) * h + k.val) % h = k.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hidxR : boundTableIdx M h ((encodeNatWord w item.1.1.1.val).val * h + k.val) hh =
          ⟨item.1.1.1.val * h + k.val, hr_lt⟩ := by
        simp only [boundTableIdx_eq, hI, hr_lt, ↓reduceDIte]
      have hidxC : boundTableIdx M h (((encodeNatWord w item.1.1.2.1.val).val + 1) * h + k.val) hh =
          ⟨(item.1.1.2.1.val + 1) * h + k.val, hc_lt⟩ := by
        simp only [boundTableIdx_eq, hJ, hc_lt, ↓reduceDIte]
      rw [hidxR, hidxC]
      apply WVec.ext
      rw [WVec.append_toList, WVec.append_toList, wvec3_toList, wvec7_toList]
      dsimp only [rowTable, colTable]
      have hRI : (⟨(item.1.1.1.val * h + k.val) / h,
          Nat.div_lt_of_lt_mul (mul_comm (M + 1) h ▸ hr_lt)⟩ : Fin (M + 1)) =
          item.1.1.1.castSucc := Fin.ext hdivR
      have hRk : (⟨(item.1.1.1.val * h + k.val) % h, Nat.mod_lt _ hH⟩ : Fin h) = k :=
        Fin.ext hmodR
      have hCJ : (⟨((item.1.1.2.1.val + 1) * h + k.val) / h,
          Nat.div_lt_of_lt_mul (mul_comm (M + 1) h ▸ hc_lt)⟩ : Fin (M + 1)) =
          item.1.1.2.1.succ := Fin.ext hdivC
      have hCk : (⟨((item.1.1.2.1.val + 1) * h + k.val) % h, Nat.mod_lt _ hH⟩ : Fin h) = k :=
        Fin.ext hmodC
      rw [hRI, hRk, hCJ, hCk, wvec2_toList, wvec2_toList]; rfl
  have hbnds_len : ∀ u, (bnds u).length ≤ 24 * b := fun u ↦ by
    rw [(hbnds_p u).length_eq]; dsimp only [bndTarget]; rw [List.length_flatMap]
    have h1' : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        2 * (l.map fun item ↦ (if item.1.2 then (List.finRange h).map fun k : Fin h ↦
          wvec7 (encodeNatWord w item.1.1.1.val) (encodeNatWord w item.1.1.2.1.val)
            (encodeNatWord w k.val) (encodeNatWord w (cutRow item.1.1.1.castSucc k))
            (encodeBiasInt w n (deltaRow item.1.1.1.castSucc k))
            (encodeNatWord w (cutCol item.1.1.2.1.succ k))
            (encodeBiasInt w n (deltaCol item.1.1.2.1.succ k)) else []).length).sum ≤
        (l.map fun item ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have hhd : 2 * (if a.1.2 then (List.finRange h).map fun k : Fin h ↦
            wvec7 (encodeNatWord w a.1.1.1.val) (encodeNatWord w a.1.1.2.1.val)
              (encodeNatWord w k.val) (encodeNatWord w (cutRow a.1.1.1.castSucc k))
              (encodeBiasInt w n (deltaRow a.1.1.1.castSucc k))
              (encodeNatWord w (cutCol a.1.1.2.1.succ k))
              (encodeBiasInt w n (deltaCol a.1.1.2.1.succ k)) else []).length ≤
            tripleWeightVal G w M h n cutCol cutRow rowArr colArr a.1.1 a.1.2 := by
          rw [tripleWeightVal_eq]; cases a.1.2 <;> simp
        omega
    have h1'' := h1' (assigned.filter fun item ↦ decide (item.2 = u.val))
    have h2'' : ((assigned.filter fun item ↦ decide (item.2 = u.val)).map fun item ↦
        tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum <
        48 * b := hload_w u
    omega
  have hbndsW_len : ∀ u, (bndsW u).length ≤ 168 * b := fun u ↦ by
    dsimp only [bndsW]; rw [length_flatMap_wvec]; have := hbnds_len u; omega
  let st13 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (bndsW u) (sv12 u)
  have hp13_run : p13.run st12 (Rbnds + 2) = st13 := funext fun u ↦ by
    rw [hfbW.1 u, (hfb.1 u).1]
  have hp13_sp : p13.RespectsSpace st12 (Rbnds + 2) S :=
    MPCProtocol.respectsSpace_mono hfbW.2 (le_trans (by
      simp only [fetchBoundariesSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Helper for all 4 `unitMongeFetchSliceProto` calls
  let sliceTarget : Fin m → (Fin n → WVec w 3) → Fin 8 → Fin 8 → List (WVec w 5) :=
    fun u arr iLo iHi ↦
      (assigned.filter fun item ↦ decide (item.2 = u.val)).flatMap fun item ↦
        let I := item.1.1.1; let J := item.1.1.2.1
        let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1
        (List.finRange (rk iHi - rk iLo)).map fun d ↦
          let idx : Fin n :=
            if hlt : rk iLo + d.val < n then ⟨rk iLo + d.val, hlt⟩ else ⟨0, hn⟩
          WVec.append (wvec2 (encodeNatWord w I.val) (encodeNatWord w J.val)) (arr idx)
  have hslice_call : ∀ (loIdx hiIdx : ℕ) (iLo iHi : Fin 8) (arr : Fin n → WVec w 3)
      (hget : ∀ item : ((Fin M × Fin M × Fin h) × Bool) × ℕ,
        (assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr item).toList.getD loIdx
            (encodeNatWord w 0) =
          encodeNatWord w (tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iLo) ∧
        (assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr item).toList.getD hiIdx
            (encodeNatWord w 0) =
          encodeNatWord w (tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iHi))
      (hle_rk : ∀ t, tripleRank8 G w M h n cutCol cutRow rowArr colArr t iLo ≤
        tripleRank8 G w M h n cutCol cutRow rowArr colArr t iHi)
      (hle_w : ∀ item : ((Fin M × Fin M × Fin h) × Bool) × ℕ,
        tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iHi -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iLo ≤
        tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2),
      let arrW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b arr u).flatMap WVec.toList
      let Psl := unitMongeFetchSliceProto loIdx hiIdx b B L w cs hcs1
      let outV : Fin m → List (WVec w 5) := fun u ↦
        decodeStream 5 (by omega) (WVec.ofList? 5)
          (Psl.run (fun v ↦ packPair w (arrW v) (ass13W v)) Rsl u)
      (∀ u, Psl.run (fun v ↦ packPair w (arrW v) (ass13W v)) Rsl u =
          (outV u).flatMap WVec.toList ∧
        (outV u).Perm (sliceTarget u arr iLo iHi)) ∧
      Psl.RespectsSpace (fun v ↦ packPair w (arrW v) (ass13W v)) Rsl (fetchSliceSpace B L b) := by
    intro loIdx hiIdx iLo iHi arr hget hle_rk hle_w arrW Psl outV
    have hsum_step : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        (l.map fun item ↦
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iHi -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iLo).sum ≤
        (l.map fun item ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; have := hle_w a; omega
    have hfs := unitMongeFetchSlice_correct_and_space (loIdx := loIdx) (hiIdx := hiIdx) hb hB hL
      cs hcs hmL h10 hL_w hB_w h25n_w
      (by simp only [fetchSliceSpace_eq, levelLocalSpace] at *; omega) arr assigned13 hass13_len
      (fun v hv ↦ by
        rcases List.mem_map.mp hv with ⟨item, hitem, rfl⟩
        rw [(assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
            (encodeNatWord w 0)).2.2.2.1,
          encodeNatWord_val (lt_trans (hdst_lt item hitem) hm_w)]
        exact hdst_lt item hitem)
      (fun v hv ↦ by
        rcases List.mem_map.mp hv with ⟨item, _, rfl⟩
        rw [(hget item).1, (hget item).2,
          encodeNatWord_val (lt_of_le_of_lt (hrk_le_n item.1.1 iLo) hn_w),
          encodeNatWord_val (lt_of_le_of_lt (hrk_le_n item.1.1 iHi) hn_w)]
        exact ⟨hle_rk item.1.1, hrk_le_n item.1.1 iHi⟩)
      (by
        dsimp only [assigned13]; rw [List.map_map]
        have hcongr : (assigned.map ((fun v : WVec w 13 ↦
            (v.toList.getD hiIdx (encodeNatWord w 0)).val -
            (v.toList.getD loIdx (encodeNatWord w 0)).val) ∘
            assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr)) =
            assigned.map fun item ↦
              tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iHi -
                tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iLo :=
          List.map_congr_left fun item _ ↦ by
            simp only [Function.comp_apply, (hget item).1, (hget item).2,
              encodeNatWord_val (lt_of_le_of_lt (hrk_le_n item.1.1 iLo) hn_w),
              encodeNatWord_val (lt_of_le_of_lt (hrk_le_n item.1.1 iHi) hn_w)]
        rw [hcongr]; exact le_trans (hsum_step assigned) htot_w)
      (fun u ↦ by
        rw [hfilter_ass u, List.map_map]
        have hcongr : ((assigned.filter fun item ↦ decide (item.2 = u.val)).map
            ((fun v : WVec w 13 ↦ (v.toList.getD hiIdx (encodeNatWord w 0)).val -
                (v.toList.getD loIdx (encodeNatWord w 0)).val) ∘
              assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr)) =
            (assigned.filter fun item ↦ decide (item.2 = u.val)).map fun item ↦
              tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iHi -
                tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iLo :=
          List.map_congr_left fun item _ ↦ by
            simp only [Function.comp_apply, (hget item).1, (hget item).2,
              encodeNatWord_val (lt_of_le_of_lt (hrk_le_n item.1.1 iLo) hn_w),
              encodeNatWord_val (lt_of_le_of_lt (hrk_le_n item.1.1 iHi) hn_w)]
        rw [hcongr]
        exact le_trans (hsum_step _) (le_of_lt (hload_w u)))
    refine ⟨fun u ↦ ⟨(hfs.1 u).1, (hfs.1 u).2.trans (List.Perm.of_eq ?_)⟩, hfs.2⟩
    dsimp only []
    rw [hfilter_ass u, List.flatMap_map]
    refine List.flatMap_congr fun item _ ↦ ?_
    have hg := assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item (encodeNatWord w 0)
    have hlo_v : ((assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr item).toList.getD
        loIdx (encodeNatWord w 0)).val =
        tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iLo := by
      rw [(hget item).1, encodeNatWord_val (lt_of_le_of_lt (hrk_le_n item.1.1 iLo) hn_w)]
    have hhi_v : ((assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr item).toList.getD
        hiIdx (encodeNatWord w 0)).val =
        tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iHi := by
      rw [(hget item).2, encodeNatWord_val (lt_of_le_of_lt (hrk_le_n item.1.1 iHi) hn_w)]
    dsimp only []
    rw [hg.1, hg.2.1]
    generalize hlo_eq : ((assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr
      item).toList.getD loIdx (encodeNatWord w 0)).val = a
    generalize hhi_eq : ((assignedTripleEntry13 G w M h n cutCol cutRow rowArr colArr
      item).toList.getD hiIdx (encodeNatWord w 0)).val = c
    rw [hlo_v] at hlo_eq; rw [hhi_v] at hhi_eq
    subst hlo_eq; subst hhi_eq; rfl
  -- Helper: length bound of `sliceTarget` via `hload_w`
  have hsliceTarget_len : ∀ (u : Fin m) (arr : Fin n → WVec w 3) (iLo iHi : Fin 8),
      (sliceTarget u arr iLo iHi).length =
        ((assigned.filter fun item ↦ decide (item.2 = u.val)).map fun item ↦
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iHi -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iLo).sum := by
    intro u arr iLo iHi; dsimp only [sliceTarget]; rw [List.length_flatMap]
    congr 1; exact List.map_congr_left fun _ _ ↦ by rw [List.length_map, List.length_finRange]
  -- Phase 14 & 15: Fetch row slice 0 (`5, 6`)
  let uBnds : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (uPW u) (bndsW u)
  have huBnds_len : ∀ u, (uBnds u).length ≤ 169 * b + 1 := fun u ↦ by
    dsimp only [uBnds]; rw [packPair_length, huPW_len]; have := hbndsW_len u; omega
  let sv14 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (ass13W u) (packPair w (colorsW u) (uBnds u))
  have hsv14_len : ∀ u, (sv14 u).length ≤ 188 * b + 4 := fun u ↦ by
    dsimp only [sv14]; rw [packPair_length, packPair_length, hcolorsW_len]
    have := hass13W_len u; have := huBnds_len u; omega
  let st14 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (rowArrW u) (ass13W u)) (sv14 u)
  have hp14_run : p14.run st13 1 = st14 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st13, st14, sv12, sv14, uBnds]
    rw [unpackPair_packPair (lt_of_le_of_lt (hbndsW_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hass13W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (by rw [hcolorsW_len]; omega)]; dsimp only [colorsW]
    rw [unpackPair_packPair (by rw [hrowArrW_len]; omega)]
  have hp14_sp : p14.RespectsSpace st13 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st13]; rw [packPair_length]; have := hbndsW_len u; have := hsv12_len u
        exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp14_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st14]; rw [packPair_length, packPair_length, hrowArrW_len]
        have := hass13W_len u; have := hsv14_len u; exact le_trans (by omega) hS_loc)
  have hr0 := hslice_call 5 6 0 1 rowArr
    (fun item ↦
      ⟨(assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
          (encodeNatWord w 0)).2.2.2.2.1,
       (assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
          (encodeNatWord w 0)).2.2.2.2.2.1⟩)
    (fun t ↦ (hrk_pair_le t).1) (fun item ↦ by rw [tripleWeightVal_eq]; omega)
  have hr0W := MPCProtocol.withSaved_run_and_space h1
    (by simp only [fetchSliceSpace_eq, levelLocalSpace] at *; omega) hr0.2
    (saved := sv14) (sS := 188 * b + 4) hsv14_len
  let r0Vec : Fin m → List (WVec w 5) := fun u ↦
    decodeStream 5 (by omega) (WVec.ofList? 5)
      ((unitMongeFetchSliceProto 5 6 b B L w cs hcs1).run
        (fun v ↦ packPair w (rowArrW v) (ass13W v)) Rsl u)
  let r0W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (r0Vec u).flatMap WVec.toList
  have hr0_len : ∀ u, (r0Vec u).length ≤ 48 * b := fun u ↦ by
    rw [(hr0.1 u).2.length_eq, hsliceTarget_len]
    have hsum : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 1 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 0).sum ≤
        (l.map fun item ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have hhd : tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 1 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 0 ≤
            tripleWeightVal G w M h n cutCol cutRow rowArr colArr a.1.1 a.1.2 := by
          rw [tripleWeightVal_eq]; omega
        omega
    exact le_trans (hsum _) (le_of_lt (hload_w u))
  have hr0W_len : ∀ u, (r0W u).length ≤ 240 * b := fun u ↦ by
    dsimp only [r0W]; rw [length_flatMap_wvec]; have := hr0_len u; omega
  let st15 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (r0W u) (sv14 u)
  have hp15_run : p15.run st14 (Rsl + 2) = st15 := funext fun u ↦ by
    rw [hr0W.1 u, (hr0.1 u).1]
  have hp15_sp : p15.RespectsSpace st14 (Rsl + 2) S :=
    MPCProtocol.respectsSpace_mono hr0W.2 (le_trans (by
      simp only [fetchSliceSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Phase 16 & 17: Fetch row slice 1 (`7, 8`)
  let sv16 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (ass13W u) (packPair w (colArrW u) (packPair w (r0W u) (uBnds u)))
  have hsv16_len : ∀ u, (sv16 u).length ≤ 425 * b + 4 := fun u ↦ by
    dsimp only [sv16]; rw [packPair_length, packPair_length, packPair_length, hcolArrW_len]
    have := hass13W_len u; have := hr0W_len u; have := huBnds_len u; omega
  let st16 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (rowArrW u) (ass13W u)) (sv16 u)
  have hp16_run : p16.run st15 1 = st16 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st15, st16, sv14, sv16]
    rw [unpackPair_packPair (lt_of_le_of_lt (hr0W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hass13W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (by rw [hcolorsW_len]; omega)]; dsimp only [colorsW]
    rw [unpackPair_packPair (by rw [hrowArrW_len]; omega)]
  have hp16_sp : p16.RespectsSpace st15 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st15]; rw [packPair_length]; have := hr0W_len u; have := hsv14_len u
        exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp16_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st16]; rw [packPair_length, packPair_length, hrowArrW_len]
        have := hass13W_len u; have := hsv16_len u; exact le_trans (by omega) hS_loc)
  have hr1 := hslice_call 7 8 2 3 rowArr
    (fun item ↦
      ⟨(assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
          (encodeNatWord w 0)).2.2.2.2.2.2.1,
       (assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
          (encodeNatWord w 0)).2.2.2.2.2.2.2.1⟩)
    (fun t ↦ (hrk_pair_le t).2.1) (fun item ↦ by rw [tripleWeightVal_eq]; omega)
  have hr1W := MPCProtocol.withSaved_run_and_space h1
    (by simp only [fetchSliceSpace_eq, levelLocalSpace] at *; omega) hr1.2
    (saved := sv16) (sS := 425 * b + 4) hsv16_len
  let r1Vec : Fin m → List (WVec w 5) := fun u ↦
    decodeStream 5 (by omega) (WVec.ofList? 5)
      ((unitMongeFetchSliceProto 7 8 b B L w cs hcs1).run
        (fun v ↦ packPair w (rowArrW v) (ass13W v)) Rsl u)
  let r1W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (r1Vec u).flatMap WVec.toList
  let rowPts : Fin m → List (WVec w 5) := fun u ↦ r0Vec u ++ r1Vec u
  let rowPtsW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (rowPts u).flatMap WVec.toList
  have hrowPts_p : ∀ u, (rowPts u).Perm (sliceTarget u rowArr 0 1 ++ sliceTarget u rowArr 2 3) :=
    fun u ↦ (hr0.1 u).2.append (hr1.1 u).2
  have hrowPts_len : ∀ u, (rowPts u).length ≤ 48 * b := fun u ↦ by
    rw [(hrowPts_p u).length_eq, List.length_append, hsliceTarget_len, hsliceTarget_len]
    have hsum : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 1 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 0).sum +
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 3 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 2).sum ≤
        (l.map fun item ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons]
        have hhd : (tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 1 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 0) +
          (tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 3 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 2) ≤
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr a.1.1 a.1.2 := by
          rw [tripleWeightVal_eq]; omega
        omega
    exact le_trans (hsum _) (le_of_lt (hload_w u))
  have hr1W_len : ∀ u, (r1W u).length ≤ 240 * b := fun u ↦ by
    dsimp only [r1W]; rw [length_flatMap_wvec]
    have := hrowPts_len u; dsimp only [rowPts] at this; rw [List.length_append] at this; omega
  have hrowPtsW_len : ∀ u, (rowPtsW u).length ≤ 240 * b := fun u ↦ by
    dsimp only [rowPtsW]; rw [length_flatMap_wvec]; have := hrowPts_len u; omega
  let st17 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (r1W u) (sv16 u)
  have hp17_run : p17.run st16 (Rsl + 2) = st17 := funext fun u ↦ by
    rw [hr1W.1 u, (hr1.1 u).1]
  have hp17_sp : p17.RespectsSpace st16 (Rsl + 2) S :=
    MPCProtocol.respectsSpace_mono hr1W.2 (le_trans (by
      simp only [fetchSliceSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Phase 18 & 19: Fetch col slice 0 (`9, 10`)
  let sv18 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (ass13W u) (packPair w (colArrW u) (packPair w (rowPtsW u) (uBnds u)))
  have hsv18_len : ∀ u, (sv18 u).length ≤ 425 * b + 4 := fun u ↦ by
    dsimp only [sv18]; rw [packPair_length, packPair_length, packPair_length, hcolArrW_len]
    have := hass13W_len u; have := hrowPtsW_len u; have := huBnds_len u; omega
  let st18 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (colArrW u) (ass13W u)) (sv18 u)
  have hp18_run : p18.run st17 1 = st18 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st17, st18, sv16, sv18, rowPtsW, rowPts]
    rw [unpackPair_packPair (lt_of_le_of_lt (hr1W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hass13W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (by rw [hcolArrW_len]; omega)]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hr0W_len u) (by omega))]; dsimp only []
    rw [List.flatMap_append]
  have hp18_sp : p18.RespectsSpace st17 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st17]; rw [packPair_length]; have := hr1W_len u; have := hsv16_len u
        exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp18_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st18]; rw [packPair_length, packPair_length, hcolArrW_len]
        have := hass13W_len u; have := hsv18_len u; exact le_trans (by omega) hS_loc)
  have hc0 := hslice_call 9 10 4 5 colArr
    (fun item ↦
      ⟨(assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
          (encodeNatWord w 0)).2.2.2.2.2.2.2.2.1,
       (assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
          (encodeNatWord w 0)).2.2.2.2.2.2.2.2.2.1⟩)
    (fun t ↦ (hrk_pair_le t).2.2.1) (fun item ↦ by rw [tripleWeightVal_eq]; omega)
  have hc0W := MPCProtocol.withSaved_run_and_space h1
    (by simp only [fetchSliceSpace_eq, levelLocalSpace] at *; omega) hc0.2
    (saved := sv18) (sS := 425 * b + 4) hsv18_len
  let c0Vec : Fin m → List (WVec w 5) := fun u ↦
    decodeStream 5 (by omega) (WVec.ofList? 5)
      ((unitMongeFetchSliceProto 9 10 b B L w cs hcs1).run
        (fun v ↦ packPair w (colArrW v) (ass13W v)) Rsl u)
  let c0W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (c0Vec u).flatMap WVec.toList
  have hc0_len : ∀ u, (c0Vec u).length ≤ 48 * b := fun u ↦ by
    rw [(hc0.1 u).2.length_eq, hsliceTarget_len]
    have hsum : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 5 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 4).sum ≤
        (l.map fun item ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have hhd : tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 5 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 4 ≤
            tripleWeightVal G w M h n cutCol cutRow rowArr colArr a.1.1 a.1.2 := by
          rw [tripleWeightVal_eq]; omega
        omega
    exact le_trans (hsum _) (le_of_lt (hload_w u))
  have hc0W_len : ∀ u, (c0W u).length ≤ 240 * b := fun u ↦ by
    dsimp only [c0W]; rw [length_flatMap_wvec]; have := hc0_len u; omega
  let st19 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (c0W u) (sv18 u)
  have hp19_run : p19.run st18 (Rsl + 2) = st19 := funext fun u ↦ by
    rw [hc0W.1 u, (hc0.1 u).1]
  have hp19_sp : p19.RespectsSpace st18 (Rsl + 2) S :=
    MPCProtocol.respectsSpace_mono hc0W.2 (le_trans (by
      simp only [fetchSliceSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Phase 20 & 21: Fetch col slice 1 (`11, 12`)
  let sv20 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (c0W u) (packPair w (rowPtsW u) (uBnds u))
  have hsv20_len : ∀ u, (sv20 u).length ≤ 649 * b + 3 := fun u ↦ by
    dsimp only [sv20]; rw [packPair_length, packPair_length]
    have := hc0W_len u; have := hrowPtsW_len u; have := huBnds_len u; omega
  let st20 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (colArrW u) (ass13W u)) (sv20 u)
  have hp20_run : p20.run st19 1 = st20 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st19, st20, sv18, sv20]
    rw [unpackPair_packPair (lt_of_le_of_lt (hc0W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hass13W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (by rw [hcolArrW_len]; omega)]
  have hp20_sp : p20.RespectsSpace st19 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st19]; rw [packPair_length]; have := hc0W_len u; have := hsv18_len u
        exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp20_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st20]; rw [packPair_length, packPair_length, hcolArrW_len]
        have := hass13W_len u; have := hsv20_len u; exact le_trans (by omega) hS_loc)
  have hc1 := hslice_call 11 12 6 7 colArr
    (fun item ↦
      ⟨(assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
          (encodeNatWord w 0)).2.2.2.2.2.2.2.2.2.2.1,
       (assignedTripleEntry13_getD G cutCol cutRow rowArr colArr item
          (encodeNatWord w 0)).2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun t ↦ (hrk_pair_le t).2.2.2) (fun item ↦ by rw [tripleWeightVal_eq]; omega)
  have hc1W := MPCProtocol.withSaved_run_and_space h1
    (by simp only [fetchSliceSpace_eq, levelLocalSpace] at *; omega) hc1.2
    (saved := sv20) (sS := 649 * b + 3) hsv20_len
  let c1Vec : Fin m → List (WVec w 5) := fun u ↦
    decodeStream 5 (by omega) (WVec.ofList? 5)
      ((unitMongeFetchSliceProto 11 12 b B L w cs hcs1).run
        (fun v ↦ packPair w (colArrW v) (ass13W v)) Rsl u)
  let c1W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (c1Vec u).flatMap WVec.toList
  let colPts : Fin m → List (WVec w 5) := fun u ↦ c0Vec u ++ c1Vec u
  let colPtsW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (colPts u).flatMap WVec.toList
  have hcolPts_p : ∀ u, (colPts u).Perm (sliceTarget u colArr 4 5 ++ sliceTarget u colArr 6 7) :=
    fun u ↦ (hc0.1 u).2.append (hc1.1 u).2
  have hcolPts_len : ∀ u, (colPts u).length ≤ 48 * b := fun u ↦ by
    rw [(hcolPts_p u).length_eq, List.length_append, hsliceTarget_len, hsliceTarget_len]
    have hsum : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 5 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 4).sum +
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 7 -
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 6).sum ≤
        (l.map fun item ↦
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons]
        have hhd : (tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 5 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 4) +
          (tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 7 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr a.1.1 6) ≤
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr a.1.1 a.1.2 := by
          rw [tripleWeightVal_eq]; omega
        omega
    exact le_trans (hsum _) (le_of_lt (hload_w u))
  have hc1W_len : ∀ u, (c1W u).length ≤ 240 * b := fun u ↦ by
    dsimp only [c1W]; rw [length_flatMap_wvec]
    have := hcolPts_len u; dsimp only [colPts] at this; rw [List.length_append] at this; omega
  have hcolPtsW_len : ∀ u, (colPtsW u).length ≤ 240 * b := fun u ↦ by
    dsimp only [colPtsW]; rw [length_flatMap_wvec]; have := hcolPts_len u; omega
  let st21 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (c1W u) (sv20 u)
  have hp21_run : p21.run st20 (Rsl + 2) = st21 := funext fun u ↦ by
    rw [hc1W.1 u, (hc1.1 u).1]
  have hp21_sp : p21.RespectsSpace st20 (Rsl + 2) S :=
    MPCProtocol.respectsSpace_mono hc1W.2 (le_trans (by
      simp only [fetchSliceSpace_eq, levelLocalSpace]; omega) hS_loc)
  -- Phase 22 & 23: Local subgrid solve & final merge
  let st22 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (uPW u) (packPair w (bndsW u) (packPair w (rowPtsW u) (colPtsW u)))
  have hp22_run : p22.run st21 1 = st22 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st21, st22, sv20, uBnds, colPtsW, colPts]
    rw [unpackPair_packPair (lt_of_le_of_lt (hc1W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hc0W_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hrowPtsW_len u) (by omega))]; dsimp only []
    rw [unpackPair_packPair (by rw [huPW_len]; omega)]; dsimp only []
    rw [List.flatMap_append]
  have hp22_sp : p22.RespectsSpace st21 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st21]; rw [packPair_length]; have := hc1W_len u; have := hsv20_len u
        exact le_trans (by omega) hS_loc)
      (fun u ↦ by
        have h' := congrFun hp22_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st22]; rw [packPair_length, packPair_length, packPair_length, huPW_len]
        have := hbndsW_len u; have := hrowPtsW_len u; have := hcolPtsW_len u
        exact le_trans (by omega) hS_loc)
  have hsm := unitMongeSolveAndMerge_correct_and_space hh hH4 hb hG hqG hbEq hq_fit cs_rest
    hcs1_rest (by omega) (by simp only [solveMergeSpace_eq, levelLocalSpace] at *; omega)
    σA σB bnds rowPts colPts hbnds_p hrowPts_p hcolPts_p
  -- Stitch all 23 phases
  have hRsplit : R = R1 + (1 + ((Rgrid + 2) + (1 + ((Rgrid + 2) + (1 + ((Rcol + 2) + (1 +
      ((Renum + 2) + (1 + ((Rassign + 2) + (1 + ((Rbnds + 2) + (1 + ((Rsl + 2) + (1 +
        ((Rsl + 2) + (1 + ((Rsl + 2) + (1 + ((Rsl + 2) + (1 +
          solveMergeRounds))))))))))))))))))))) := by
    dsimp only [R, levelRounds, R1, Rgrid, Rcol, Renum, Rassign, Rbnds, Rsl]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeLevelProto
    change (p1.seq R1 (p2.seq 1 (p3.seq (Rgrid + 2) (p4.seq 1 (p5.seq (Rgrid + 2) (p6.seq 1
      (p7.seq (Rcol + 2) (p8.seq 1 (p9.seq (Renum + 2) (p10.seq 1 (p11.seq (Rassign + 2)
        (p12.seq 1 (p13.seq (Rbnds + 2) (p14.seq 1 (p15.seq (Rsl + 2) (p16.seq 1
          (p17.seq (Rsl + 2) (p18.seq 1 (p19.seq (Rsl + 2) (p20.seq 1
            (p21.seq (Rsl + 2) (p22.seq 1 p23)))))))))))))))))))))).run init _ u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, MPCProtocol.run_seq, hp3_run,
      MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run, MPCProtocol.run_seq, hp6_run,
      MPCProtocol.run_seq, hp7_run, MPCProtocol.run_seq, hp8_run, MPCProtocol.run_seq, hp9_run,
      MPCProtocol.run_seq, hp10_run, MPCProtocol.run_seq, hp11_run, MPCProtocol.run_seq, hp12_run,
      MPCProtocol.run_seq, hp13_run, MPCProtocol.run_seq, hp14_run, MPCProtocol.run_seq, hp15_run,
      MPCProtocol.run_seq, hp16_run, MPCProtocol.run_seq, hp17_run, MPCProtocol.run_seq, hp18_run,
      MPCProtocol.run_seq, hp19_run, MPCProtocol.run_seq, hp20_run, MPCProtocol.run_seq, hp21_run,
      MPCProtocol.run_seq, hp22_run]
    exact hsm.1 u
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeLevelProto
    change (p1.seq R1 (p2.seq 1 (p3.seq (Rgrid + 2) (p4.seq 1 (p5.seq (Rgrid + 2) (p6.seq 1
      (p7.seq (Rcol + 2) (p8.seq 1 (p9.seq (Renum + 2) (p10.seq 1 (p11.seq (Rassign + 2)
        (p12.seq 1 (p13.seq (Rbnds + 2) (p14.seq 1 (p15.seq (Rsl + 2) (p16.seq 1
          (p17.seq (Rsl + 2) (p18.seq 1 (p19.seq (Rsl + 2) (p20.seq 1
            (p21.seq (Rsl + 2) (p22.seq 1 p23)))))))))))))))))))))).RespectsSpace init _ S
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
    refine MPCProtocol.respectsSpace_seq hp17_sp ?_; rw [hp17_run]
    refine MPCProtocol.respectsSpace_seq hp18_sp ?_; rw [hp18_run]
    refine MPCProtocol.respectsSpace_seq hp19_sp ?_; rw [hp19_run]
    refine MPCProtocol.respectsSpace_seq hp20_sp ?_; rw [hp20_run]
    refine MPCProtocol.respectsSpace_seq hp21_sp ?_; rw [hp21_run]
    refine MPCProtocol.respectsSpace_seq hp22_sp ?_; rw [hp22_run]
    exact MPCProtocol.respectsSpace_mono hsm.2
      (le_trans (by simp only [solveMergeSpace_eq, levelLocalSpace]; omega) hS_loc)

end UnitMongeLevel

end Papers.arxiv_2404_13486
