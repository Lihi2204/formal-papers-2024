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

public import Papers.arxiv_2404_13486.UnitMongeStepSolveLocal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Final Step: Local Subgrid Solve, Routing, and Merge (`unitMongeSolveAndMergeProto`)

This module proves correctness and space bounds for the 5-round solve-and-merge protocol
`unitMongeSolveAndMergeProto` completing one recursion level of the unit-Monge MPC algorithm.

## Main definitions

- `solveMergeRounds`, `solveMergeSpace`, `unitMongeSolveAndMergeProto`

## Main results

- `unitMongeSolveAndMerge_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section SolveAndMergeProtocol

/-- Round count of `unitMongeSolveAndMergeProto`. -/
abbrev solveMergeRounds : ℕ := 5

/-- Equational formula for `solveMergeRounds`. -/
theorem solveMergeRounds_eq : solveMergeRounds = 5 := by rfl

/-- Space bound of `unitMongeSolveAndMergeProto`. -/
abbrev solveMergeSpace (b : ℕ) : ℕ := 1600 * b + 32

/-- Equational formula for `solveMergeSpace`. -/
theorem solveMergeSpace_eq (b : ℕ) : solveMergeSpace b = 1600 * b + 32 := by rfl

/-- Five-round local subgrid solving and permutation-merge protocol (`main.tex:636-638`):
given `packPair w uPW (packPair w bndsW (packPair w rowPtsW colPtsW))` on each machine, solves
all assigned subgrids via `solveAssignedSubgrids`, routes each interesting point `(r, c)` to row
owner `r / b`, and overwrites `uP` at interesting rows to output `permBoxdot σA σB`. -/
def unitMongeSolveAndMergeProto (h G b w : ℕ) (hH : 0 < h) (cs : List ℕ)
    (hcs1 : ∀ c ∈ cs, 1 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod; let n := m * b
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  let z := encodeNatWord w 0
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (uPW, restW) := unpackPair mem
    packPair w restW uPW
  let pRoute : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 2) fun _ restW ↦
    let (bndsW, ptsW) := unpackPair restW
    let (rowPtsW, colPtsW) := unpackPair ptsW
    let bnds := decodeStream 7 (by omega) (WVec.ofList? 7) bndsW
    let rowPts := decodeStream 5 (by omega) (WVec.ofList? 5) rowPtsW
    let colPts := decodeStream 5 (by omega) (WVec.ofList? 5) colPtsW
    let pts := solveAssignedSubgrids h n G w hH bnds rowPts colPts
    pts.map fun p ↦ (⟨(p.1.val / b) % m, Nat.mod_lt _ hm⟩,
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val))
  let p2 := pRoute.withSaved 1
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let (recvW, uPW) := unpackPair mem
    let recv := decodeStream 2 (by omega) (WVec.ofList? 2) recvW
    (List.finRange b).map fun off : Fin b ↦
      let r := v.val * b + off.val
      match recv.find? (fun p ↦ decide ((p.toList.getD 0 z).val = r)) with
      | some p => p.toList.getD 1 z
      | none => uPW.getD off.val z
  p1.seq 1 (p2.seq 3 p3)

/-- Correctness and space bound for `unitMongeSolveAndMergeProto`. -/
theorem unitMongeSolveAndMerge_correct_and_space {h H G qG b w : ℕ}
    (hh : 2 ≤ h) (hH4 : 4 ≤ H) (hb : 0 < b) (hG : 0 < G) (hqG : 1 ≤ qG)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs_rest : List ℕ) (hcs1_rest : ∀ c ∈ cs_rest, 1 ≤ c)
    (h4n_w : 4 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : solveMergeSpace b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b)))
    (bnds : Fin (h :: cs_rest).prod → List (WVec w 7))
    (rowPts colPts : Fin (h :: cs_rest).prod → List (WVec w 5)) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦
      (List.mem_cons.mp hc).elim (fun hEq ↦ hEq ▸ Nat.le_of_succ_le hh) (hcs1_rest c)
    let m := cs.prod; let n := m * b; let M := m * qG; let B_blk := cs_rest.prod * b
    have hH : 0 < h := by omega
    have hB_blk : 0 < B_blk := Nat.mul_pos (prod_pos_of_ge_one cs_rest hcs1_rest) hb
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
    let assigned := assignedTripleList hH hB_blk σA' σB' G M m b w n cutCol cutRow rowArr colArr
    let bndTarget : Fin m → List (WVec w 7) := fun u ↦
      (assigned.filter fun item ↦ decide (item.2 = u.val)).flatMap fun item ↦
        if item.1.2 then
          let I := item.1.1.1; let J := item.1.1.2.1
          (List.finRange h).map fun k : Fin h ↦
            wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w k.val)
              (encodeNatWord w (cutRow I.castSucc k)) (encodeBiasInt w n (deltaRow I.castSucc k))
              (encodeNatWord w (cutCol J.succ k)) (encodeBiasInt w n (deltaCol J.succ k))
        else []
    let sliceTarget : Fin m → (Fin n → WVec w 3) → (Fin 8) → (Fin 8) → List (WVec w 5) :=
      fun u arr iLo iHi ↦
        (assigned.filter fun item ↦ decide (item.2 = u.val)).flatMap fun item ↦
          let I := item.1.1.1; let J := item.1.1.2.1
          let rk := tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1
          (List.finRange (rk iHi - rk iLo)).map fun d ↦
            let idx : Fin n :=
              if hlt : rk iLo + d.val < n then ⟨rk iLo + d.val, hlt⟩
              else ⟨0, Nat.mul_pos (prod_pos_of_ge_one cs hcs1) hb⟩
            WVec.append (wvec2 (encodeNatWord w I.val) (encodeNatWord w J.val)) (arr idx)
    (∀ u : Fin m, (bnds u).Perm (bndTarget u)) →
    (∀ u : Fin m, (rowPts u).Perm (sliceTarget u rowArr 0 1 ++ sliceTarget u rowArr 2 3)) →
    (∀ u : Fin m, (colPts u).Perm (sliceTarget u colArr 4 5 ++ sliceTarget u colArr 6 7)) →
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w (distArray b (fun r ↦ encodeNatWord w (uP r).val) u)
        (packPair w ((bnds u).flatMap WVec.toList)
          (packPair w ((rowPts u).flatMap WVec.toList) ((colPts u).flatMap WVec.toList)))
    let P := unitMongeSolveAndMergeProto h G b w hH cs hcs1
    (∀ u : Fin m, P.run init solveMergeRounds u =
      distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) u) ∧
    P.RespectsSpace init solveMergeRounds (solveMergeSpace b) := by
  intro cs hcs1 m n M B_blk hH hB_blk hEqN eN σA' σB' uP rC cC rowArr colArr cutCol deltaCol
    cutRow deltaRow assigned bndTarget sliceTarget hbnds_p hrowPts_p hcolPts_p init P
  classical
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have hn : 0 < n := Nat.mul_pos hm hb
  have h4n_w' : 4 * n + 2 < 2 ^ w := h4n_w
  have h1 : 1 < 2 ^ w := by omega
  have hMG : M * G = h * B_blk := by rw [← hEqN]; dsimp only [n, M]; rw [hbEq]; ring
  have hM_le_n : M ≤ n := by have := Nat.le_mul_of_pos_right M hG; omega
  have hM_w : M < 2 ^ w := by omega
  have hh_w : h < 2 ^ w := by
    have h1' : h ≤ n := by rw [hEqN]; exact Nat.le_mul_of_pos_right h hB_blk
    omega
  have hn_w : n < 2 ^ w := by omega
  have hspec := assignedTripleList_spec hh hH4 hb hG hqG hbEq hq_fit cs_rest hcs1_rest
    (lt_of_le_of_lt (by omega : (h :: cs_rest).prod * b + 1 ≤ 4 * ((h :: cs_rest).prod * b) + 2)
      h4n_w) σA σB
  dsimp only at hspec
  rcases hspec with ⟨hmap_allT, hdst_lt, hsame_dst, huniq_first, htot_w, hload_w⟩
  -- Length bounds on delivered streams via `hload_w`
  have hbnds_len : ∀ u : Fin m, (bnds u).length ≤ 24 * b := fun u ↦ by
    rw [(hbnds_p u).length_eq]; dsimp only [bndTarget]; rw [List.length_flatMap]
    have hmul : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        2 * (l.map fun item ↦ (if item.1.2 then h else 0)).sum ≤
          (l.map fun item ↦ tripleWeightVal G w M h n cutCol cutRow rowArr colArr
            item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons it tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        have hhd : 2 * (if it.1.2 then h else 0) ≤
            tripleWeightVal G w M h n cutCol cutRow rowArr colArr it.1.1 it.1.2 := by
          rw [tripleWeightVal_eq]; split_ifs <;> omega
        omega
    have hcongr : ((assigned.filter fun item ↦ decide (item.2 = u.val)).map fun item ↦
        (if item.1.2 then (List.finRange h).map fun k : Fin h ↦
          wvec7 (encodeNatWord w item.1.1.1.val) (encodeNatWord w item.1.1.2.1.val)
            (encodeNatWord w k.val) (encodeNatWord w (cutRow item.1.1.1.castSucc k))
            (encodeBiasInt w n (deltaRow item.1.1.1.castSucc k))
            (encodeNatWord w (cutCol item.1.1.2.1.succ k))
            (encodeBiasInt w n (deltaCol item.1.1.2.1.succ k))
         else []).length) =
        (assigned.filter fun item ↦ decide (item.2 = u.val)).map fun item ↦
          if item.1.2 then h else 0 :=
      List.map_congr_left fun item _ ↦ by split_ifs <;> simp
    have h1' : 2 * _ ≤ _ := hcongr.symm ▸ hmul _
    have hlt : ((assigned.filter fun item ↦ decide (item.2 = u.val)).map fun item ↦
        tripleWeightVal G w M h n cutCol cutRow rowArr colArr item.1.1 item.1.2).sum < 48 * b :=
      hload_w u
    omega
  have hslice_len_le : ∀ (u : Fin m) (arr : Fin n → WVec w 3) (iLo iHi : Fin 8),
      (sliceTarget u arr iLo iHi).length =
        ((assigned.filter fun item ↦ decide (item.2 = u.val)).map fun item ↦
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iHi -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 iLo).sum := by
    intro u arr iLo iHi; dsimp only [sliceTarget]; rw [List.length_flatMap]
    congr 1; exact List.map_congr_left fun item _ ↦ by rw [List.length_map, List.length_finRange]
  have hrowPts_len : ∀ u : Fin m, (rowPts u).length ≤ 48 * b := fun u ↦ by
    rw [(hrowPts_p u).length_eq, List.length_append, hslice_len_le, hslice_len_le]
    have hsum : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 1 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 0).sum +
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 3 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 2).sum ≤
        (l.map fun item ↦ tripleWeightVal G w M h n cutCol cutRow rowArr colArr
          item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons it tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons]
        have hhd : (tripleRank8 G w M h n cutCol cutRow rowArr colArr it.1.1 1 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr it.1.1 0) +
          (tripleRank8 G w M h n cutCol cutRow rowArr colArr it.1.1 3 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr it.1.1 2) ≤
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr it.1.1 it.1.2 := by
          rw [tripleWeightVal_eq]; omega
        omega
    exact le_trans (hsum _) (le_of_lt (hload_w u))
  have hcolPts_len : ∀ u : Fin m, (colPts u).length ≤ 48 * b := fun u ↦ by
    rw [(hcolPts_p u).length_eq, List.length_append, hslice_len_le, hslice_len_le]
    have hsum : ∀ l : List (((Fin M × Fin M × Fin h) × Bool) × ℕ),
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 5 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 4).sum +
        (l.map fun item ↦ tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 7 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 6).sum ≤
        (l.map fun item ↦ tripleWeightVal G w M h n cutCol cutRow rowArr colArr
          item.1.1 item.1.2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons it tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons]
        have hhd : (tripleRank8 G w M h n cutCol cutRow rowArr colArr it.1.1 5 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr it.1.1 4) +
          (tripleRank8 G w M h n cutCol cutRow rowArr colArr it.1.1 7 -
            tripleRank8 G w M h n cutCol cutRow rowArr colArr it.1.1 6) ≤
          tripleWeightVal G w M h n cutCol cutRow rowArr colArr it.1.1 it.1.2 := by
          rw [tripleWeightVal_eq]; omega
        omega
    exact le_trans (hsum _) (le_of_lt (hload_w u))
  -- Exact characterization of `solveAssignedSubgrids` on each machine `u`
  have huP_val : ∀ r : Fin n, (uP r).val = (unionPerm hB_blk σA' σB' (eN r)).val := fun _ ↦ rfl
  have huP_symm_val : ∀ c : Fin n, (uP.symm c).val = ((unionPerm hB_blk σA' σB').symm (eN c)).val :=
    fun _ ↦ by dsimp only [uP, Equiv.symm_trans_apply, Equiv.symm_symm]; rfl
  have hcut_bnd : ∀ (I J : Fin M) (q : Fin h),
      let rLo := max (I.val * G) (cutCol J.succ q - 1)
      let rHi := max rLo (min ((I.val + 1) * G) (cutCol J.castSucc q))
      let cLo := max (J.val * G) (cutRow I.succ q - 1)
      let cHi := max cLo (min ((J.val + 1) * G) (cutRow I.castSucc q))
      rLo ≤ rHi ∧ rHi ≤ n ∧ cLo ≤ cHi ∧ cHi ≤ n := fun I J q ↦ by
    have hIG0 : I.val * G ≤ (I.val + 1) * G := Nat.mul_le_mul_right G (Nat.le_succ _)
    have hIG : (I.val + 1) * G ≤ M * G := Nat.mul_le_mul_right G I.isLt
    have hJG0 : J.val * G ≤ (J.val + 1) * G := Nat.mul_le_mul_right G (Nat.le_succ _)
    have hJG : (J.val + 1) * G ≤ M * G := Nat.mul_le_mul_right G J.isLt
    have hc1 : cutCol J.succ q ≤ h * B_blk + 1 := optCutFromCmp_le ..
    have hc2 : cutRow I.succ q ≤ h * B_blk + 1 := optCutFromCmp_le ..
    refine ⟨le_max_left _ _, ?_, le_max_left _ _, ?_⟩ <;> omega
  have hbnd_valid : ∀ u : Fin m, ∀ v ∈ bnds u,
      ∃ (I' J' : Fin M) (k : Fin h),
        v = wvec7 (encodeNatWord w I'.val) (encodeNatWord w J'.val) (encodeNatWord w k.val)
          (encodeNatWord w (cutRow I'.castSucc k)) (encodeBiasInt w n (deltaRow I'.castSucc k))
          (encodeNatWord w (cutCol J'.succ k)) (encodeBiasInt w n (deltaCol J'.succ k)) := by
    intro u v hv; rw [(hbnds_p u).mem_iff] at hv
    rcases List.mem_flatMap.mp hv with ⟨item, _, hitem⟩
    split_ifs at hitem
    · rcases List.mem_map.mp hitem with ⟨k, _, rfl⟩
      exact ⟨item.1.1.1, item.1.1.2.1, k, rfl⟩
    · simp at hitem
  have hrow_valid : ∀ u : Fin m, ∀ v ∈ rowPts u,
      ∃ (I' J' : Fin M) (r : Fin (h * B_blk)),
        v = wvec5 (encodeNatWord w I'.val) (encodeNatWord w J'.val)
          (encodeNatWord w (rowColor σA' r).val) (encodeNatWord w r.val)
          (encodeNatWord w (unionPerm hB_blk σA' σB' r).val) := by
    intro u v hv; rw [(hrowPts_p u).mem_iff, List.mem_append] at hv
    rcases hv with hv0 | hv1
    · rcases List.mem_flatMap.mp hv0 with ⟨item, hitem, hmem⟩
      have hitem_ass := (List.mem_filter.mp hitem).1
      have hact : item.1.1 ∈ activeTripleList hH hB_blk σA' σB' G M := by
        rw [← hmap_allT]; exact List.mem_map.mpr ⟨item, hitem_ass, rfl⟩
      rcases List.mem_map.mp hmem with ⟨d, _, rfl⟩
      set I' := item.1.1.1; set J' := item.1.1.2.1; set q := item.1.1.2.2
      have hcb := hcut_bnd I' J' q
      have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP rC q hcb.1 hcb.2.1
      have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 0 + d.val < n := by
        have h1' : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 1 ≤ n := hsp.2.1
        have := d.isLt; omega
      have hlt_hi : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 0 + d.val <
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 1 := by have := d.isLt; omega
      simp only [hlt_n, ↓reduceDIte]
      rcases (hsp.2.2.1 ⟨_, hlt_n⟩).mp ⟨Nat.le_add_right _ _, hlt_hi⟩ with ⟨r, hrEq, _, _, _⟩
      refine ⟨I', J', eN r, ?_⟩
      apply WVec.ext; dsimp only [rowArr]
      rw [WVec.append_toList, wvec2_toList, hrEq, wvec3_toList, wvec5_toList]
      simp only [List.cons_append, List.nil_append, rC, huP_val]; rfl
    · rcases List.mem_flatMap.mp hv1 with ⟨item, hitem, hmem⟩
      have hitem_ass := (List.mem_filter.mp hitem).1
      have hact : item.1.1 ∈ activeTripleList hH hB_blk σA' σB' G M := by
        rw [← hmap_allT]; exact List.mem_map.mpr ⟨item, hitem_ass, rfl⟩
      have hq : item.1.1.2.2.val + 1 < h := ((mem_activeTripleList_iff ..).mp hact).1
      rcases List.mem_map.mp hmem with ⟨d, _, rfl⟩
      set I' := item.1.1.1; set J' := item.1.1.2.1; set q := item.1.1.2.2
      have hcb := hcut_bnd I' J' q
      have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP rC ⟨q.val + 1, hq⟩
        hcb.1 hcb.2.1
      have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 2 + d.val < n := by
        have h1' : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 3 ≤ n := hsp.2.1
        have := d.isLt; omega
      have hlt_hi : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 2 + d.val <
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 3 := by have := d.isLt; omega
      simp only [hlt_n, ↓reduceDIte]
      rcases (hsp.2.2.1 ⟨_, hlt_n⟩).mp ⟨Nat.le_add_right _ _, hlt_hi⟩ with ⟨r, hrEq, _, _, _⟩
      refine ⟨I', J', eN r, ?_⟩
      apply WVec.ext; dsimp only [rowArr]
      rw [WVec.append_toList, wvec2_toList, hrEq, wvec3_toList, wvec5_toList]
      simp only [List.cons_append, List.nil_append, rC, huP_val]; rfl
  have hcol_valid : ∀ u : Fin m, ∀ v ∈ colPts u,
      ∃ (I' J' : Fin M) (c : Fin (h * B_blk)),
        v = wvec5 (encodeNatWord w I'.val) (encodeNatWord w J'.val)
          (encodeNatWord w (colColor σB' c).val) (encodeNatWord w c.val)
          (encodeNatWord w ((unionPerm hB_blk σA' σB').symm c).val) := by
    intro u v hv; rw [(hcolPts_p u).mem_iff, List.mem_append] at hv
    rcases hv with hv0 | hv1
    · rcases List.mem_flatMap.mp hv0 with ⟨item, hitem, hmem⟩
      rcases List.mem_map.mp hmem with ⟨d, _, rfl⟩
      set I' := item.1.1.1; set J' := item.1.1.2.1; set q := item.1.1.2.2
      have hcb := hcut_bnd I' J' q
      have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP.symm cC q
        hcb.2.2.1 hcb.2.2.2
      have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 4 + d.val < n := by
        have h1' : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 5 ≤ n := hsp.2.1
        have := d.isLt; omega
      have hlt_hi : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 4 + d.val <
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 5 := by have := d.isLt; omega
      simp only [hlt_n, ↓reduceDIte]
      rcases (hsp.2.2.1 ⟨_, hlt_n⟩).mp ⟨Nat.le_add_right _ _, hlt_hi⟩ with ⟨c, hcEq, _, _, _⟩
      refine ⟨I', J', eN c, ?_⟩
      apply WVec.ext; dsimp only [colArr]
      rw [WVec.append_toList, wvec2_toList, hcEq, wvec3_toList, wvec5_toList]
      simp only [List.cons_append, List.nil_append, cC, huP_symm_val]; rfl
    · rcases List.mem_flatMap.mp hv1 with ⟨item, hitem, hmem⟩
      have hitem_ass := (List.mem_filter.mp hitem).1
      have hact : item.1.1 ∈ activeTripleList hH hB_blk σA' σB' G M := by
        rw [← hmap_allT]; exact List.mem_map.mpr ⟨item, hitem_ass, rfl⟩
      have hq : item.1.1.2.2.val + 1 < h := ((mem_activeTripleList_iff ..).mp hact).1
      rcases List.mem_map.mp hmem with ⟨d, _, rfl⟩
      set I' := item.1.1.1; set J' := item.1.1.2.1; set q := item.1.1.2.2
      have hcb := hcut_bnd I' J' q
      have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP.symm cC
        ⟨q.val + 1, hq⟩ hcb.2.2.1 hcb.2.2.2
      have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 6 + d.val < n := by
        have h1' : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 7 ≤ n := hsp.2.1
        have := d.isLt; omega
      have hlt_hi : tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 6 + d.val <
          tripleRank8 G w M h n cutCol cutRow rowArr colArr item.1.1 7 := by have := d.isLt; omega
      simp only [hlt_n, ↓reduceDIte]
      rcases (hsp.2.2.1 ⟨_, hlt_n⟩).mp ⟨Nat.le_add_right _ _, hlt_hi⟩ with ⟨c, hcEq, _, _, _⟩
      refine ⟨I', J', eN c, ?_⟩
      apply WVec.ext; dsimp only [colArr]
      rw [WVec.append_toList, wvec2_toList, hcEq, wvec3_toList, wvec5_toList]
      simp only [List.cons_append, List.nil_append, cC, huP_symm_val]; rfl
  -- Membership characterization of `solveAssignedSubgrids` on each machine `u`
  let pts : Fin m → List (Fin n × Fin n) := fun u ↦
    solveAssignedSubgrids h n G w hH (bnds u) (rowPts u) (colPts u)
  have hpts_nodup : ∀ u : Fin m, (pts u).Nodup := fun u ↦
    solveAssignedSubgrids_nodup hH (bnds u) (rowPts u) (colPts u)
  have hpts_iff : ∀ (u : Fin m) (p : Fin n × Fin n),
      p ∈ pts u ↔
        ∃ (I J : Fin M),
          (∃ item ∈ assigned, item.1.1.1 = I ∧ item.1.1.2.1 = J ∧ item.2 = u.val) ∧
          InSubgrid G I.val J.val (eN p.1) (eN p.2) ∧
          IsInteresting hH hB_blk σA' σB' (eN p.1) (eN p.2) := by
    intro u p
    rw [show p ∈ pts u ↔ (eN p.1, eN p.2) ∈ solveAssignedSubgrids h (h * B_blk) G w hH
      (bnds u) (rowPts u) (colPts u) from solveAssignedSubgrids_congr hH hEqN _ _ _ p]
    rw [mem_solveAssignedSubgrids]
    have hsub_iff : ∀ (a c : ℕ),
        (a, c) ∈ (bnds u).filterMap (fun v ↦
          match v.toList with
          | [wI, wJ, wk, _, _, _, _] => if wk.val = 0 then some (wI.val, wJ.val) else none
          | _ => none) ↔
        ∃ (I J : Fin M), I.val = a ∧ J.val = c ∧
          ∃ item ∈ assigned, item.1.1.1 = I ∧ item.1.1.2.1 = J ∧ item.2 = u.val := by
      intro a c; rw [List.mem_filterMap]
      constructor
      · rintro ⟨v, hv, hvm⟩
        rw [(hbnds_p u).mem_iff] at hv
        rcases List.mem_flatMap.mp hv with ⟨item, hitem, hvk⟩
        have hitem' := List.mem_filter.mp hitem
        split_ifs at hvk
        · rcases List.mem_map.mp hvk with ⟨k, _, rfl⟩
          rw [wvec7_toList] at hvm; dsimp only [] at hvm
          rw [encodeNatWord_val (lt_trans item.1.1.1.isLt hM_w),
            encodeNatWord_val (lt_trans item.1.1.2.1.isLt hM_w),
            encodeNatWord_val (lt_trans k.isLt hh_w)] at hvm
          split_ifs at hvm
          simp only [Option.some.injEq, Prod.mk.injEq] at hvm
          exact ⟨item.1.1.1, item.1.1.2.1, hvm.1, hvm.2, item, hitem'.1, rfl, rfl,
            of_decide_eq_true hitem'.2⟩
        · simp at hvk
      · rintro ⟨I, J, rfl, rfl, item, hitem, hI, hJ, hdst⟩
        have hact : (I, J, item.1.1.2.2) ∈ activeTripleList hH hB_blk σA' σB' G M := by
          rw [← hI, ← hJ, ← hmap_allT]; exact List.mem_map.mpr ⟨item, hitem, rfl⟩
        rcases (huniq_first I J ⟨item.1.1.2.2, hact⟩).exists with ⟨it0, hit0, hI0, hJ0, hf0⟩
        have hdst0 : it0.2 = u.val := (hsame_dst it0 hit0 item hitem (hI0.trans hI.symm)
          (hJ0.trans hJ.symm)).trans hdst
        let v0 := wvec7 (encodeNatWord w I.val) (encodeNatWord w J.val) (encodeNatWord w 0)
          (encodeNatWord w (cutRow I.castSucc ⟨0, hH⟩))
          (encodeBiasInt w n (deltaRow I.castSucc ⟨0, hH⟩))
          (encodeNatWord w (cutCol J.succ ⟨0, hH⟩))
          (encodeBiasInt w n (deltaCol J.succ ⟨0, hH⟩))
        refine ⟨v0, ?_, ?_⟩
        · rw [(hbnds_p u).mem_iff]
          refine List.mem_flatMap.mpr ⟨it0, List.mem_filter.mpr ⟨hit0, decide_eq_true hdst0⟩, ?_⟩
          simp only [hf0, ↓reduceIte, hI0, hJ0]
          exact List.mem_map.mpr ⟨⟨0, hH⟩, List.mem_finRange _, rfl⟩
        · simp only [v0, wvec7_toList, encodeNatWord_val (lt_trans I.isLt hM_w),
            encodeNatWord_val (lt_trans J.isLt hM_w),
            encodeNatWord_val (by omega : 0 < 2 ^ w), ↓reduceIte]
    have hsub_correct : ∀ (I J : Fin M),
        (∃ item ∈ assigned, item.1.1.1 = I ∧ item.1.1.2.1 = J ∧ item.2 = u.val) →
        ((eN p.1, eN p.2) ∈ solveReconstructedSubgrid h (h * B_blk) G w hH
            (bnds u) (rowPts u) (colPts u) I.val J.val ↔
          InSubgrid G I.val J.val (eN p.1) (eN p.2) ∧
          IsInteresting hH hB_blk σA' σB' (eN p.1) (eN p.2)) := by
      intro I J ⟨item, hitem, hI, hJ, hdst⟩
      have hact : (I, J, item.1.1.2.2) ∈ activeTripleList hH hB_blk σA' σB' G M := by
        rw [← hI, ← hJ, ← hmap_allT]; exact List.mem_map.mpr ⟨item, hitem, rfl⟩
      rcases (huniq_first I J ⟨item.1.1.2.2, hact⟩).exists with ⟨it0, hit0, hI0, hJ0, hf0⟩
      have hdst0 : it0.2 = u.val := (hsame_dst it0 hit0 item hitem (hI0.trans hI.symm)
        (hJ0.trans hJ.symm)).trans hdst
      refine buildSubgridInstance_correct hH hB_blk (by omega) hM_w hh_w σA' σB'
        (bnds u) (rowPts u) (colPts u) I J
        (fun v hv ↦ by
          rcases hbnd_valid u v hv with ⟨I', J', k, rfl⟩
          exact ⟨I', J', k, by
            simp only [cutRow, deltaRow, cutCol, deltaCol, Fin.val_castSucc, Fin.val_succ, hEqN]⟩)
        (fun k ↦ by
          rw [(hbnds_p u).mem_iff]
          refine List.mem_flatMap.mpr ⟨it0, List.mem_filter.mpr ⟨hit0, decide_eq_true hdst0⟩, ?_⟩
          simp only [hf0, ↓reduceIte, hI0, hJ0]
          refine List.mem_map.mpr ⟨k, List.mem_finRange k, ?_⟩
          simp only [cutRow, deltaRow, cutCol, deltaCol, Fin.val_castSucc, Fin.val_succ, hEqN])
        (hrow_valid u) (hcol_valid u)
        (fun r _ ⟨q, hq, hcol, hrp⟩ ↦ by
          rcases (rowPiercedInSubgrid_def ..).mp hrp with ⟨c, hin, hp⟩
          have hint : SubgridIntersected hH hB_blk σA' σB' G q I.val J.val :=
            subgridIntersected_of_inSubgrid_pierced hH hB_blk σA' σB' hin hp
          have hmem_act : (I, J, q) ∈ activeTripleList hH hB_blk σA' σB' G M :=
            (mem_activeTripleList_iff ..).mpr ⟨hq, hint⟩
          rw [← hmap_allT] at hmem_act
          rcases List.mem_map.mp hmem_act with ⟨itq, hitq, hitq_eq⟩
          have hdstq : itq.2 = u.val := (hsame_dst itq hitq item hitem
            (by rw [hitq_eq, hI]) (by rw [hitq_eq, hJ])).trans hdst
          have hiff := rowPiercedInSubgrid_iff_cut hH hB_blk σA' σB' hG hMG q (I := I.val) J.isLt r
          dsimp only at hiff; have hr_rng := hiff.mp hrp
          have hcb := hcut_bnd I J q
          have hr_rng' : max (I.val * G) (cutCol J.succ q - 1) ≤ (eN.symm r).val ∧
              (eN.symm r).val < max (max (I.val * G) (cutCol J.succ q - 1))
                (min ((I.val + 1) * G) (cutCol J.castSucc q)) := by
            have hev : (eN.symm r).val = r.val := rfl
            simp only [cutCol, Fin.val_castSucc, Fin.val_succ, hev]; omega
          rw [(hrowPts_p u).mem_iff, List.mem_append]
          rcases hcol with hc0 | hc1
          · refine Or.inl (List.mem_flatMap.mpr ⟨itq,
              List.mem_filter.mpr ⟨hitq, decide_eq_true hdstq⟩, ?_⟩)
            have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP rC q
              hcb.1 hcb.2.1
            have hrC_eq : rC (eN.symm r) = q :=
              Fin.ext (by dsimp only [rC]; rw [eN.apply_symm_apply]; exact hc0)
            rcases hsp.2.2.2.1 (eN.symm r) hrC_eq hr_rng'.1 hr_rng'.2 with ⟨idx, h1', h2', hidxEq⟩
            have h1'' : tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 0 ≤ idx.val :=
              h1'
            have h2'' : idx.val < tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 1 :=
              h2'
            refine List.mem_map.mpr ⟨⟨idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr
              itq.1.1 0, by rw [hitq_eq]; omega⟩, List.mem_finRange _, ?_⟩
            have hadd : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 0 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 0) =
                  idx.val := by rw [hitq_eq]; omega
            have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 0 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 0) < n := by
              rw [hadd]; exact idx.isLt
            rw [dite_eq_left hlt_n]; simp only [hitq_eq]
            have hfin : (⟨tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 0 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 0),
                by rw [← hitq_eq]; exact hlt_n⟩ : Fin n) = idx :=
                  Fin.ext (by dsimp only []; rw [← hitq_eq]; exact hadd)
            dsimp only [rowArr]; rw [hfin, hidxEq]
            apply WVec.ext
            rw [WVec.append_toList, wvec2_toList, wvec3_toList, wvec5_toList]
            simp only [List.cons_append, List.nil_append, rC, eN.apply_symm_apply, huP_val]
            rfl
          · refine Or.inr (List.mem_flatMap.mpr ⟨itq,
              List.mem_filter.mpr ⟨hitq, decide_eq_true hdstq⟩, ?_⟩)
            have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP rC
              ⟨q.val + 1, hq⟩ hcb.1 hcb.2.1
            have hrC_eq : rC (eN.symm r) = ⟨q.val + 1, hq⟩ :=
              Fin.ext (by dsimp only [rC]; rw [eN.apply_symm_apply]; exact hc1)
            rcases hsp.2.2.2.1 (eN.symm r) hrC_eq hr_rng'.1 hr_rng'.2 with ⟨idx, h1', h2', hidxEq⟩
            have h1'' : tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 2 ≤ idx.val :=
              h1'
            have h2'' : idx.val < tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 3 :=
              h2'
            refine List.mem_map.mpr ⟨⟨idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr
              itq.1.1 2, by rw [hitq_eq]; omega⟩, List.mem_finRange _, ?_⟩
            have hadd : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 2 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 2) =
                  idx.val := by rw [hitq_eq]; omega
            have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 2 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 2) < n := by
              rw [hadd]; exact idx.isLt
            rw [dite_eq_left hlt_n]; simp only [hitq_eq]
            have hfin : (⟨tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 2 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 2),
                by rw [← hitq_eq]; exact hlt_n⟩ : Fin n) = idx :=
                  Fin.ext (by dsimp only []; rw [← hitq_eq]; exact hadd)
            dsimp only [rowArr]; rw [hfin, hidxEq]
            apply WVec.ext
            rw [WVec.append_toList, wvec2_toList, wvec3_toList, wvec5_toList]
            simp only [List.cons_append, List.nil_append, rC, eN.apply_symm_apply, huP_val]
            rfl)
        (fun c ⟨q, hq, hcol, hcp⟩ ↦ by
          rcases (colPiercedInSubgrid_def ..).mp hcp with ⟨r, hin, hp⟩
          have hint : SubgridIntersected hH hB_blk σA' σB' G q I.val J.val :=
            subgridIntersected_of_inSubgrid_pierced hH hB_blk σA' σB' hin hp
          have hmem_act : (I, J, q) ∈ activeTripleList hH hB_blk σA' σB' G M :=
            (mem_activeTripleList_iff ..).mpr ⟨hq, hint⟩
          rw [← hmap_allT] at hmem_act
          rcases List.mem_map.mp hmem_act with ⟨itq, hitq, hitq_eq⟩
          have hdstq : itq.2 = u.val := (hsame_dst itq hitq item hitem
            (by rw [hitq_eq, hI]) (by rw [hitq_eq, hJ])).trans hdst
          have hiff := colPiercedInSubgrid_iff_rowCut hH hB_blk σA' σB' hG hMG q (J :=
            J.val) I.isLt c
          dsimp only at hiff; have hc_rng := hiff.mp hcp
          have hcb := hcut_bnd I J q
          have hc_rng' : max (J.val * G) (cutRow I.succ q - 1) ≤ (eN.symm c).val ∧
              (eN.symm c).val < max (max (J.val * G) (cutRow I.succ q - 1))
                (min ((J.val + 1) * G) (cutRow I.castSucc q)) := by
            have hev : (eN.symm c).val = c.val := rfl
            simp only [cutRow, Fin.val_castSucc, Fin.val_succ, hev]; omega
          rw [(hcolPts_p u).mem_iff, List.mem_append]
          rcases hcol with hc0 | hc1
          · refine Or.inl (List.mem_flatMap.mpr ⟨itq,
              List.mem_filter.mpr ⟨hitq, decide_eq_true hdstq⟩, ?_⟩)
            have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP.symm cC q
              hcb.2.2.1 hcb.2.2.2
            have hcC_eq : cC (eN.symm c) = q :=
              Fin.ext (by dsimp only [cC]; rw [eN.apply_symm_apply]; exact hc0)
            rcases hsp.2.2.2.1 (eN.symm c) hcC_eq hc_rng'.1 hc_rng'.2 with ⟨idx, h1', h2', hidxEq⟩
            have h1'' : tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 4 ≤ idx.val :=
              h1'
            have h2'' : idx.val < tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 5 :=
              h2'
            refine List.mem_map.mpr ⟨⟨idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr
              itq.1.1 4, by rw [hitq_eq]; omega⟩, List.mem_finRange _, ?_⟩
            have hadd : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 4 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 4) =
                  idx.val := by rw [hitq_eq]; omega
            have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 4 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 4) < n := by
              rw [hadd]; exact idx.isLt
            rw [dite_eq_left hlt_n]; simp only [hitq_eq]
            have hfin : (⟨tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 4 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 4),
                by rw [← hitq_eq]; exact hlt_n⟩ : Fin n) = idx :=
                  Fin.ext (by dsimp only []; rw [← hitq_eq]; exact hadd)
            dsimp only [colArr]; rw [hfin, hidxEq]
            apply WVec.ext
            rw [WVec.append_toList, wvec2_toList, wvec3_toList, wvec5_toList]
            simp only [List.cons_append, List.nil_append, cC, eN.apply_symm_apply, huP_symm_val]
            rfl
          · refine Or.inr (List.mem_flatMap.mpr ⟨itq,
              List.mem_filter.mpr ⟨hitq, decide_eq_true hdstq⟩, ?_⟩)
            have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP.symm cC
              ⟨q.val + 1, hq⟩ hcb.2.2.1 hcb.2.2.2
            have hcC_eq : cC (eN.symm c) = ⟨q.val + 1, hq⟩ :=
              Fin.ext (by dsimp only [cC]; rw [eN.apply_symm_apply]; exact hc1)
            rcases hsp.2.2.2.1 (eN.symm c) hcC_eq hc_rng'.1 hc_rng'.2 with ⟨idx, h1', h2', hidxEq⟩
            have h1'' : tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 6 ≤ idx.val :=
              h1'
            have h2'' : idx.val < tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 7 :=
              h2'
            refine List.mem_map.mpr ⟨⟨idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr
              itq.1.1 6, by rw [hitq_eq]; omega⟩, List.mem_finRange _, ?_⟩
            have hadd : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 6 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 6) =
                  idx.val := by rw [hitq_eq]; omega
            have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 6 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 6) < n := by
              rw [hadd]; exact idx.isLt
            rw [dite_eq_left hlt_n]; simp only [hitq_eq]
            have hfin : (⟨tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 6 +
                (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 6),
                by rw [← hitq_eq]; exact hlt_n⟩ : Fin n) = idx :=
                  Fin.ext (by dsimp only []; rw [← hitq_eq]; exact hadd)
            dsimp only [colArr]; rw [hfin, hidxEq]
            apply WVec.ext
            rw [WVec.append_toList, wvec2_toList, wvec3_toList, wvec5_toList]
            simp only [List.cons_append, List.nil_append, cC, eN.apply_symm_apply, huP_symm_val]
            rfl)
        (eN p.1, eN p.2)
    constructor
    · rintro ⟨⟨a, c⟩, hac, hmem⟩
      rcases (hsub_iff a c).mp hac with ⟨I, J, rfl, rfl, hitem⟩
      exact ⟨I, J, hitem, (hsub_correct I J hitem).mp hmem⟩
    · rintro ⟨I, J, hitem, hin, hint⟩
      exact ⟨(I.val, J.val), (hsub_iff I.val J.val).mpr ⟨I, J, rfl, rfl, hitem⟩,
        (hsub_correct I J hitem).mpr ⟨hin, hint⟩⟩
  -- Length bound `(pts u).length ≤ 48 * b` via injection into `(rowPts u).map row`
  have hpts_len : ∀ u : Fin m, (pts u).length ≤ 48 * b := fun u ↦ by
    let z := encodeNatWord w 0
    have hcard : (pts u).length = (pts u).toFinset.card :=
      (List.toFinset_card_of_nodup (hpts_nodup u)).symm
    rw [hcard]
    have hle_row : (pts u).toFinset.card ≤
        ((rowPts u).map fun v ↦ (v.toList.getD 3 z).val).toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p.1.val) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, List.mem_toFinset] at hp ⊢
        rcases (hpts_iff u p).mp hp with ⟨I, J, ⟨item, hitem, hI, hJ, hdst⟩, hin, hint⟩
        rcases isInteresting_implies_rowPierced_color hH hB_blk σA' σB' hin hint with
          ⟨q, hq, hcol, hrp⟩
        rcases (rowPiercedInSubgrid_def ..).mp hrp with ⟨c', hin', hp'⟩
        have hmem_act : (I, J, q) ∈ activeTripleList hH hB_blk σA' σB' G M :=
          (mem_activeTripleList_iff ..).mpr ⟨hq,
            subgridIntersected_of_inSubgrid_pierced hH hB_blk σA' σB' hin' hp'⟩
        rw [← hmap_allT] at hmem_act
        rcases List.mem_map.mp hmem_act with ⟨itq, hitq, hitq_eq⟩
        have hdstq : itq.2 = u.val := (hsame_dst itq hitq item hitem
          (by rw [hitq_eq, hI]) (by rw [hitq_eq, hJ])).trans hdst
        have hiff := rowPiercedInSubgrid_iff_cut hH hB_blk σA' σB' hG hMG q (I := I.val) J.isLt
          (eN p.1)
        dsimp only at hiff; have hr_rng := hiff.mp hrp
        have hcb := hcut_bnd I J q
        have hr_rng' : max (I.val * G) (cutCol J.succ q - 1) ≤ p.1.val ∧
            p.1.val < max (max (I.val * G) (cutCol J.succ q - 1))
              (min ((I.val + 1) * G) (cutCol J.castSucc q)) := by
          have hev : (eN p.1).val = p.1.val := rfl
          simp only [cutCol, Fin.val_castSucc, Fin.val_succ, hev] at hr_rng ⊢; omega
        have hmem_rp : ∃ v ∈ rowPts u, (v.toList.getD 3 z).val = p.1.val := by
          rcases hcol with hc0 | hc1
          · have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP rC q
              hcb.1 hcb.2.1
            rcases hsp.2.2.2.1 p.1 (Fin.ext hc0) hr_rng'.1 hr_rng'.2 with ⟨idx, h1', h2', hidxEq⟩
            have h1'' : tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 0 ≤ idx.val :=
              h1'
            have h2'' : idx.val < tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 1 :=
              h2'
            refine ⟨WVec.append (wvec2 (encodeNatWord w I.val) (encodeNatWord w J.val))
              (rowArr idx), ?_, ?_⟩
            · rw [(hrowPts_p u).mem_iff, List.mem_append]
              refine Or.inl (List.mem_flatMap.mpr ⟨itq,
                List.mem_filter.mpr ⟨hitq, decide_eq_true hdstq⟩, ?_⟩)
              refine List.mem_map.mpr ⟨⟨idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr
                itq.1.1 0, by rw [hitq_eq]; omega⟩, List.mem_finRange _, ?_⟩
              have hadd : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 0 +
                  (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 0) =
                  idx.val := by rw [hitq_eq]; omega
              have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 0 +
                  (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 0) < n := by
                rw [hadd]; exact idx.isLt
              rw [dite_eq_left hlt_n]; simp only [hitq_eq]
              congr 1
              exact congrArg rowArr (Fin.ext (by dsimp only []; rw [← hitq_eq]; exact hadd))
            · dsimp only [rowArr]; rw [WVec.append_toList, wvec2_toList, hidxEq, wvec3_toList]
              simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD]
              exact encodeNatWord_val (lt_trans p.1.isLt hn_w)
          · have hsp := sortedColorVec_slice_spec hh_w (by omega : n + 1 < 2 ^ w) uP rC
              ⟨q.val + 1, hq⟩ hcb.1 hcb.2.1
            rcases hsp.2.2.2.1 p.1 (Fin.ext hc1) hr_rng'.1 hr_rng'.2 with ⟨idx, h1', h2', hidxEq⟩
            have h1'' : tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 2 ≤ idx.val :=
              h1'
            have h2'' : idx.val < tripleRank8 G w M h n cutCol cutRow rowArr colArr (I, J, q) 3 :=
              h2'
            refine ⟨WVec.append (wvec2 (encodeNatWord w I.val) (encodeNatWord w J.val))
              (rowArr idx), ?_, ?_⟩
            · rw [(hrowPts_p u).mem_iff, List.mem_append]
              refine Or.inr (List.mem_flatMap.mpr ⟨itq,
                List.mem_filter.mpr ⟨hitq, decide_eq_true hdstq⟩, ?_⟩)
              refine List.mem_map.mpr ⟨⟨idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr
                itq.1.1 2, by rw [hitq_eq]; omega⟩, List.mem_finRange _, ?_⟩
              have hadd : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 2 +
                  (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 2) =
                  idx.val := by rw [hitq_eq]; omega
              have hlt_n : tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 2 +
                  (idx.val - tripleRank8 G w M h n cutCol cutRow rowArr colArr itq.1.1 2) < n := by
                rw [hadd]; exact idx.isLt
              rw [dite_eq_left hlt_n]; simp only [hitq_eq]
              congr 1
              exact congrArg rowArr (Fin.ext (by dsimp only []; rw [← hitq_eq]; exact hadd))
            · dsimp only [rowArr]; rw [WVec.append_toList, wvec2_toList, hidxEq, wvec3_toList]
              simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD]
              exact encodeNatWord_val (lt_trans p.1.isLt hn_w)
        rcases hmem_rp with ⟨v, hv, hv3⟩
        exact List.mem_map.mpr ⟨v, hv, hv3⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        rw [Finset.mem_coe, List.mem_toFinset] at hp₁ hp₂
        rcases (hpts_iff u p₁).mp hp₁ with ⟨_, _, _, _, hint₁⟩
        rcases (hpts_iff u p₂).mp hp₂ with ⟨_, _, _, _, hint₂⟩
        have hr : p₁.1 = p₂.1 := Fin.ext hEq
        have hc1 := (permBoxdot_eq_of_interesting_and_union hH hB_blk σA' σB' (eN p₁.1)).1
          (eN p₁.2) hint₁
        have hc2 := (permBoxdot_eq_of_interesting_and_union hH hB_blk σA' σB' (eN p₂.1)).1
          (eN p₂.2) hint₂
        have hc : p₁.2 = p₂.2 := eN.injective (by rw [← hc1, ← hc2, hr])
        exact Prod.ext hr hc
    exact le_trans hle_row (le_trans (List.toFinset_card_le _) (by
      rw [List.length_map]; exact hrowPts_len u))
  -- Execute the 5-round protocol `p1 ; p2 ; p3`
  let z := encodeNatWord w 0
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (uPW, restW) := unpackPair mem
    packPair w restW uPW
  let pRoute : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 2) fun _ restW ↦
    let (bndsW, ptsW) := unpackPair restW
    let (rowPtsW, colPtsW) := unpackPair ptsW
    let bnds' := decodeStream 7 (by omega) (WVec.ofList? 7) bndsW
    let rowPts' := decodeStream 5 (by omega) (WVec.ofList? 5) rowPtsW
    let colPts' := decodeStream 5 (by omega) (WVec.ofList? 5) colPtsW
    let pts' := solveAssignedSubgrids h n G w hH bnds' rowPts' colPts'
    pts'.map fun p ↦ (⟨(p.1.val / b) % m, Nat.mod_lt _ hm⟩,
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val))
  let p2 := pRoute.withSaved 1
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let (recvW, uPW) := unpackPair mem
    let recv := decodeStream 2 (by omega) (WVec.ofList? 2) recvW
    (List.finRange b).map fun off : Fin b ↦
      let r := v.val * b + off.val
      match recv.find? (fun p ↦ decide ((p.toList.getD 0 z).val = r)) with
      | some p => p.toList.getD 1 z
      | none => uPW.getD off.val z
  let uPW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun r ↦ encodeNatWord w (uP r).val) u
  let restW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((bnds u).flatMap WVec.toList)
      (packPair w ((rowPts u).flatMap WVec.toList) ((colPts u).flatMap WVec.toList))
  have huPW_len : ∀ u, (uPW u).length = b := fun u ↦ distArray_length_eq hb _ u
  have hrestW_len : ∀ u, (restW u).length ≤ 648 * b + 2 := fun u ↦ by
    dsimp only [restW]; rw [packPair_length, packPair_length, length_flatMap_wvec,
      length_flatMap_wvec, length_flatMap_wvec]
    have := hbnds_len u; have := hrowPts_len u; have := hcolPts_len u; omega
  have hS_eq : solveMergeSpace b = 1600 * b + 32 := rfl
  have hS_w' : 1600 * b + 32 < 2 ^ w := hS_w
  -- Step 1: swap `(uPW, restW)`
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (restW u) (uPW u)
  have hp1_run : p1.run init 1 = st1 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st1]
    rw [unpackPair_packPair (by rw [huPW_len u]; omega)]
  have hp1_sp : p1.RespectsSpace init 1 (solveMergeSpace b) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        change (packPair w (uPW u) (restW u)).length ≤ solveMergeSpace b
        rw [packPair_length, huPW_len u]; have := hrestW_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp1_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1]; rw [packPair_length, huPW_len u]; have := hrestW_len u; rw [hS_eq]; omega)
  -- Step 2: route interesting points `(r, c)` to row owner `r / b`
  let emit2 : Fin m → List (Fin m × WVec w 2) := fun u ↦
    (pts u).map fun p ↦ (⟨(p.1.val / b) % m, Nat.mod_lt _ hm⟩,
      wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val))
  let recv2 : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit2 u).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hemit_dec : ∀ u : Fin m,
      (let (bndsW, ptsW) := unpackPair (restW u)
       let (rowPtsW, colPtsW) := unpackPair ptsW
       let bnds' := decodeStream 7 (by omega) (WVec.ofList? 7) bndsW
       let rowPts' := decodeStream 5 (by omega) (WVec.ofList? 5) rowPtsW
       let colPts' := decodeStream 5 (by omega) (WVec.ofList? 5) colPtsW
       let pts' := solveAssignedSubgrids h n G w hH bnds' rowPts' colPts'
       pts'.map fun p ↦ (⟨(p.1.val / b) % m, Nat.mod_lt _ hm⟩,
         wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val))) = emit2 u := fun u ↦ by
    dsimp only [restW]
    rw [unpackPair_packPair (by rw [length_flatMap_wvec]; have := hbnds_len u; omega)]
    dsimp only []
    rw [unpackPair_packPair (by rw [length_flatMap_wvec]; have := hrowPts_len u; omega)]
    dsimp only []
    rw [decodeStream_wvec (by omega), decodeStream_wvec (by omega), decodeStream_wvec (by omega)]
  have hrecv2_spec : ∀ (v : Fin m) (x : WVec w 2),
      x ∈ recv2 v ↔
        ∃ p : Fin n × Fin n, p.1.val / b = v.val ∧
          IsInteresting hH hB_blk σA' σB' (eN p.1) (eN p.2) ∧
          x = wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val) := by
    intro v x
    simp only [recv2, emit2, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
      List.mem_map]
    constructor
    · rintro ⟨u, ⟨_, ⟨p, hp, rfl⟩, hfm⟩⟩
      split_ifs at hfm with hdst; simp only [Option.some.injEq] at hfm; subst hfm
      rcases (hpts_iff u p).mp hp with ⟨_, _, _, _, hint⟩
      have hdiv_lt : p.1.val / b < m := Nat.div_lt_of_lt_mul (mul_comm m b ▸ p.1.isLt)
      have hdiv_eq : p.1.val / b = v.val := by
        have := congrArg Fin.val hdst; dsimp only at this
        rwa [Nat.mod_eq_of_lt hdiv_lt] at this
      exact ⟨p, hdiv_eq, hint, rfl⟩
    · rintro ⟨p, hdiv, hint, rfl⟩
      have hIlt : p.1.val / G < M := by
        have hlt : p.1.val < M * G := by rw [hMG, ← hEqN]; exact p.1.isLt
        exact Nat.div_lt_of_lt_mul (mul_comm M G ▸ hlt)
      have hJlt : p.2.val / G < M := by
        have hlt : p.2.val < M * G := by rw [hMG, ← hEqN]; exact p.2.isLt
        exact Nat.div_lt_of_lt_mul (mul_comm M G ▸ hlt)
      let I : Fin M := ⟨p.1.val / G, hIlt⟩
      let J : Fin M := ⟨p.2.val / G, hJlt⟩
      have hin : InSubgrid G I.val J.val (eN p.1) (eN p.2) := by
        rw [inSubgrid_iff]
        have h1' := Nat.div_mul_le_self p.1.val G
        have h2' : p.1.val < (p.1.val / G + 1) * G := by
          have := Nat.div_add_mod' p.1.val G; have := Nat.mod_lt p.1.val hG
          rw [Nat.succ_mul]; omega
        have h3' := Nat.div_mul_le_self p.2.val G
        have h4' : p.2.val < (p.2.val / G + 1) * G := by
          have := Nat.div_add_mod' p.2.val G; have := Nat.mod_lt p.2.val hG
          rw [Nat.succ_mul]; omega
        exact ⟨h1', h2', h3', h4'⟩
      rcases isInteresting_implies_rowPierced_color hH hB_blk σA' σB' hin hint with
        ⟨q, hq, _, hrp⟩
      rcases (rowPiercedInSubgrid_def ..).mp hrp with ⟨c', hin', hp'⟩
      have hact : (I, J, q) ∈ activeTripleList hH hB_blk σA' σB' G M :=
        (mem_activeTripleList_iff ..).mpr ⟨hq,
          subgridIntersected_of_inSubgrid_pierced hH hB_blk σA' σB' hin' hp'⟩
      rw [← hmap_allT] at hact
      rcases List.mem_map.mp hact with ⟨item, hitem, hitem_eq⟩
      let u : Fin m := ⟨item.2, hdst_lt item hitem⟩
      have hp_mem : p ∈ pts u := (hpts_iff u p).mpr
        ⟨I, J, ⟨item, hitem, by rw [hitem_eq], by rw [hitem_eq], rfl⟩, hin, hint⟩
      refine ⟨u, (⟨(p.1.val / b) % m, Nat.mod_lt _ hm⟩,
        wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)), ⟨p, hp_mem, rfl⟩, ?_⟩
      have hv_eq : (⟨(p.1.val / b) % m, Nat.mod_lt _ hm⟩ : Fin m) = v :=
        Fin.ext (by dsimp only []; rw [hdiv, Nat.mod_eq_of_lt v.isLt])
      simp [hv_eq]
  have hrecv2_nodup : ∀ v : Fin m, (recv2 v).Nodup := fun v ↦ by
    dsimp only [recv2]
    refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩
    · refine List.Nodup.filterMap (fun a₁ a₂ x h1' h2' ↦ ?_) ((hpts_nodup u).map fun p₁ p₂ hEq ↦ by
        have h2 := congrArg WVec.toList (Prod.mk.inj hEq).2
        simp only [wvec2_toList, List.cons.injEq] at h2
        have hr := congrArg Fin.val h2.1; have hc := congrArg Fin.val h2.2.1
        rw [encodeNatWord_val (lt_trans p₁.1.isLt hn_w),
          encodeNatWord_val (lt_trans p₂.1.isLt hn_w)] at hr
        rw [encodeNatWord_val (lt_trans p₁.2.isLt hn_w),
          encodeNatWord_val (lt_trans p₂.2.isLt hn_w)] at hc
        exact Prod.ext (Fin.ext hr) (Fin.ext hc))
      simp only [Option.mem_def] at h1' h2'
      split_ifs at h1' h2' with hc1 hc2
      simp only [Option.some.injEq] at h1' h2'
      exact Prod.ext (hc1.trans hc2.symm) (h1'.trans h2'.symm)
    · refine (List.nodup_finRange m).imp_of_mem fun {u₁ u₂} _ _ hne x hx1 hx2 ↦ ?_
      rcases List.mem_filterMap.mp hx1 with ⟨_, hm1, hf1⟩
      rcases List.mem_filterMap.mp hx2 with ⟨_, hm2, hf2⟩
      split_ifs at hf1 hf2; simp only [Option.some.injEq] at hf1 hf2
      rcases List.mem_map.mp hm1 with ⟨p₁, hp₁, hEq1⟩
      rcases List.mem_map.mp hm2 with ⟨p₂, hp₂, hEq2⟩
      have hwx : wvec2 (encodeNatWord w p₁.1.val) (encodeNatWord w p₁.2.val) =
          wvec2 (encodeNatWord w p₂.1.val) (encodeNatWord w p₂.2.val) :=
        ((congrArg Prod.snd hEq1).trans hf1).trans (hf2.symm.trans (congrArg Prod.snd hEq2).symm)
      have hl := congrArg WVec.toList hwx
      simp only [wvec2_toList, List.cons.injEq] at hl
      have hr : p₁.1 = p₂.1 := Fin.ext (by
        have := congrArg Fin.val hl.1
        rwa [encodeNatWord_val (lt_trans p₁.1.isLt hn_w),
          encodeNatWord_val (lt_trans p₂.1.isLt hn_w)] at this)
      have hc : p₁.2 = p₂.2 := Fin.ext (by
        have := congrArg Fin.val hl.2.1
        rwa [encodeNatWord_val (lt_trans p₁.2.isLt hn_w),
          encodeNatWord_val (lt_trans p₂.2.isLt hn_w)] at this)
      rcases (hpts_iff u₁ p₁).mp hp₁ with ⟨I₁, J₁, ⟨it₁, hit₁, hI₁, hJ₁, hd₁⟩, hin₁, _⟩
      rcases (hpts_iff u₂ p₂).mp hp₂ with ⟨I₂, J₂, ⟨it₂, hit₂, hI₂, hJ₂, hd₂⟩, hin₂, _⟩
      rw [inSubgrid_iff] at hin₁ hin₂
      have hIeq : I₁ = I₂ := Fin.ext (by
        have hev : (eN p₁.1).val = (eN p₂.1).val := by rw [hr]
        have h1' : (eN p₁.1).val / G = I₁.val := Nat.div_eq_of_lt_le hin₁.1 hin₁.2.1
        have h2' : (eN p₂.1).val / G = I₂.val := Nat.div_eq_of_lt_le hin₂.1 hin₂.2.1
        rw [← h1', ← h2', hev])
      have hJeq : J₁ = J₂ := Fin.ext (by
        have hev : (eN p₁.2).val = (eN p₂.2).val := by rw [hc]
        have h1' : (eN p₁.2).val / G = J₁.val := Nat.div_eq_of_lt_le hin₁.2.2.1 hin₁.2.2.2
        have h2' : (eN p₂.2).val / G = J₂.val := Nat.div_eq_of_lt_le hin₂.2.2.1 hin₂.2.2.2
        rw [← h1', ← h2', hev])
      have hdeq := hsame_dst it₁ hit₁ it₂ hit₂ (hI₁.trans (hIeq.trans hI₂.symm))
        (hJ₁.trans (hJeq.trans hJ₂.symm))
      exact hne (Fin.ext (hd₁.symm.trans (hdeq.trans hd₂)))
  have hrecv2_len : ∀ v : Fin m, (recv2 v).length ≤ b := fun v ↦ by
    rw [← List.toFinset_card_of_nodup (hrecv2_nodup v)]
    have hcard : (recv2 v).toFinset.card ≤ (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ ⟨(x.toList.getD 0 z).val % b, Nat.mod_lt _ hb⟩)
        (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      intro x₁ hx₁ x₂ hx₂ hmod
      rw [Finset.mem_coe, List.mem_toFinset] at hx₁ hx₂
      rcases (hrecv2_spec v x₁).mp hx₁ with ⟨p₁, hdiv₁, hint₁, rfl⟩
      rcases (hrecv2_spec v x₂).mp hx₂ with ⟨p₂, hdiv₂, hint₂, rfl⟩
      have hm1 :
          ((wvec2 (encodeNatWord w p₁.1.val) (encodeNatWord w p₁.2.val)).toList.getD 0 z).val =
          p₁.1.val := by rw [wvec2_toList]; exact encodeNatWord_val (lt_trans p₁.1.isLt hn_w)
      have hm2 :
          ((wvec2 (encodeNatWord w p₂.1.val) (encodeNatWord w p₂.2.val)).toList.getD 0 z).val =
          p₂.1.val := by rw [wvec2_toList]; exact encodeNatWord_val (lt_trans p₂.1.isLt hn_w)
      have hmod' : p₁.1.val % b = p₂.1.val % b := by
        have := congrArg Fin.val hmod; dsimp only at this; rwa [hm1, hm2] at this
      have hr : p₁.1 = p₂.1 := Fin.ext (by
        have d1 := Nat.div_add_mod p₁.1.val b; have d2 := Nat.div_add_mod p₂.1.val b
        rw [hdiv₁] at d1; rw [hdiv₂] at d2; omega)
      have hc1 := (permBoxdot_eq_of_interesting_and_union hH hB_blk σA' σB' (eN p₁.1)).1
        (eN p₁.2) hint₁
      have hc2 := (permBoxdot_eq_of_interesting_and_union hH hB_blk σA' σB' (eN p₂.1)).1
        (eN p₂.2) hint₂
      have hc : p₁.2 = p₂.2 := eN.injective (by rw [← hc1, ← hc2, hr])
      rw [hr, hc]
    simpa using hcard
  have hpRoute_run : pRoute.run restW 1 = fun v ↦ (recv2 v).flatMap WVec.toList := by
    funext v; rw [routeWVecMap_run]; congr 1
    exact List.flatMap_congr fun u _ ↦ by rw [hemit_dec u]
  have hpRoute_sp : pRoute.RespectsSpace restW 1 (648 * b + 2) := by
    let emitFn : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ restW' ↦
      let (bndsW, ptsW) := unpackPair restW'
      let (rowPtsW, colPtsW) := unpackPair ptsW
      let bnds' := decodeStream 7 (by omega) (WVec.ofList? 7) bndsW
      let rowPts' := decodeStream 5 (by omega) (WVec.ofList? 5) rowPtsW
      let colPts' := decodeStream 5 (by omega) (WVec.ofList? 5) colPtsW
      let pts' := solveAssignedSubgrids h n G w hH bnds' rowPts' colPts'
      pts'.map fun p ↦ (⟨(p.1.val / b) % m, Nat.mod_lt _ hm⟩,
        wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val))
    exact routeWVecMap_respectsSpace emitFn restW (648 * b + 2) hrestW_len
      (fun u ↦ by
        have hEq : emitFn u (restW u) = emit2 u := hemit_dec u
        rw [hEq]; dsimp only [emit2]; rw [List.length_map]; have := hpts_len u; omega)
      (fun v ↦ by
        have hrew : ((List.finRange m).flatMap fun u ↦
            (emitFn u (restW u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
            recv2 v :=
          List.flatMap_congr fun u _ ↦ by
            have hEq : emitFn u (restW u) = emit2 u := hemit_dec u
            rw [hEq]
        rw [hrew]; have := hrecv2_len v; omega)
  have hp2W := MPCProtocol.withSaved_run_and_space h1 (by omega : 648 * b + 2 < 2 ^ w) hpRoute_sp
    (saved := uPW) (sS := b) (fun u ↦ le_of_eq (huPW_len u))
  let st2 : Fin m → List (Fin (2 ^ w)) := fun v ↦ packPair w ((recv2 v).flatMap WVec.toList) (uPW v)
  have hp2_run : p2.run st1 3 = st2 := funext fun v ↦ by
    rw [hp2W.1 v, congrFun hpRoute_run v]
  have hp2_sp : p2.RespectsSpace st1 3 (solveMergeSpace b) :=
    MPCProtocol.respectsSpace_mono hp2W.2 (by rw [hS_eq]; omega)
  -- Step 3: local merge recovers exact `permBoxdot σA σB`
  have hp3_run : p3.run st2 1 = fun v ↦
      distArray b (fun r ↦ encodeNatWord w (permBoxdot σA σB r).val) v := by
    funext v; rw [MPCProtocol.run_localStep, distArray_eq_map_finRange hb]
    dsimp only [st2]
    rw [unpackPair_packPair (by rw [length_flatMap_wvec]; have := hrecv2_len v; omega)]
    dsimp only []; rw [decodeStream_wvec (by omega)]
    refine List.map_congr_left fun off _ ↦ ?_
    let r : Fin n := mulAddFin v off
    have hr_val : r.val = v.val * b + off.val := mulAddFin_val v off
    have hr_div : r.val / b = v.val := by
      rw [hr_val, mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt off.isLt, add_zero]
    have hpb_val : (permBoxdot σA σB r).val = (permBoxdot σA' σB' (eN r)).val :=
      permBoxdot_finCongr_val hEqN σA σB r
    cases hf : (recv2 v).find? (fun p ↦ decide ((p.toList.getD 0 z).val = v.val * b + off.val)) with
    | some x =>
      have hx_mem := List.mem_of_find?_eq_some hf
      have hx_p := List.find?_some hf
      simp only [decide_eq_true_eq] at hx_p
      rcases (hrecv2_spec v x).mp hx_mem with ⟨p, _, hint, rfl⟩
      dsimp only []; rw [wvec2_toList] at hx_p ⊢
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_cons_succ] at hx_p ⊢
      rw [encodeNatWord_val (lt_trans p.1.isLt hn_w)] at hx_p
      have hp1 : p.1 = r := Fin.ext (hx_p.trans hr_val.symm)
      have hc_eq := (permBoxdot_eq_of_interesting_and_union hH hB_blk σA' σB' (eN r)).1
        (eN p.2) (hp1 ▸ hint)
      have hc_val : p.2.val = (permBoxdot σA σB r).val := by rw [hpb_val, hc_eq]; rfl
      rw [hc_val]
    | none =>
      have hnone := List.find?_eq_none.mp hf
      have hnot_int : ∀ c : Fin (h * B_blk), ¬ IsInteresting hH hB_blk σA' σB' (eN r) c := by
        intro c hc
        let x := wvec2 (encodeNatWord w r.val) (encodeNatWord w (eN.symm c).val)
        have hx_mem : x ∈ recv2 v := (hrecv2_spec v x).mpr
          ⟨(r, eN.symm c), hr_div, by simpa [eN.apply_symm_apply] using hc, rfl⟩
        have hfalse := hnone x hx_mem
        rw [wvec2_toList] at hfalse
        have hdec : decide ((encodeNatWord w r.val).val = v.val * b + off.val) = true := by
          rw [encodeNatWord_val (lt_trans r.isLt hn_w), hr_val]; exact decide_eq_true rfl
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hfalse
        rw [hdec] at hfalse; exact hfalse rfl
      have hu_eq := (permBoxdot_eq_of_interesting_and_union hH hB_blk σA' σB' (eN r)).2 hnot_int
      have hu_val : (uP r).val = (permBoxdot σA σB r).val := by
        rw [hpb_val, hu_eq]; rfl
      dsimp only [uPW]; rw [distArray_eq_map_finRange hb, getD_map_finRange, hu_val]
  have hp3_sp : p3.RespectsSpace st2 1 (solveMergeSpace b) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by dsimp only [st2]; rw [packPair_length, length_flatMap_wvec, huPW_len v]
                  have := hrecv2_len v; rw [hS_eq]; omega)
      (fun v ↦ by
        have h' := congrFun hp3_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [distArray_length_eq hb]; rw [hS_eq]; omega)
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [P]; unfold unitMongeSolveAndMergeProto
    change (p1.seq 1 (p2.seq 3 p3)).run init (1 + (3 + 1)) u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, hp3_run]
  · dsimp only [P]; unfold unitMongeSolveAndMergeProto
    change (p1.seq 1 (p2.seq 3 p3)).RespectsSpace init (1 + (3 + 1)) (solveMergeSpace b)
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    exact hp3_sp

end SolveAndMergeProtocol

end Papers.arxiv_2404_13486
