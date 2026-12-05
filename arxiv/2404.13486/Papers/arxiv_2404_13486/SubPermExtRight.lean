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

public import Papers.arxiv_2404_13486.SubPermExtBuild

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Right Sub-Permutation Extension Protocol

This module implements the `(2 * L + 9)`-round deterministic MPC protocol `buildRightExtProto`
(transpose of `main.tex:671`) extending a column-compacted sub-permutation `B' : Fin n₂ ≃. Fin kB`
into the full `n₂ × n₂` permutation `extendRightSubPerm B' _` using one scatter round and one
parallel prefix sum of unoccupied rows (`freePrefixRank`), reusing the shared free-bit scan lemmas
from `SubPermExtBuild.lean`.

## Main definitions

- `buildRightExtProto`: `(2 * L + 9)`-round protocol building `extendRightSubPerm B' _`.

## Main results

- `buildRightExt_correct_and_space`: exact correctness and local space bound (`subPermExtSpace`)
  for `buildRightExtProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section BuildRightExt

/-- `(2 * L + 9)`-round deterministic MPC protocol extending a column-compacted sub-permutation
`B' : Fin n₂ ≃. Fin kB` (given as `packPair w [kB] (distArray (2 * b) sortedB)`) to the full
permutation `extendRightSubPerm B' _` (transpose of `main.tex:671`). -/
def buildRightExtProto (n₂ m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let b1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap fun u mem ↦
    let (kBW, sBW) := unpackPair mem
    let kB := (kBW.getD 0 z).val
    let sBVecs := decodeStream 2 (by decide) (WVec.ofList? 2) sBW
    let sent := (u, wvec2 (encodeNatWord w n₂) (encodeNatWord w kB))
    let occMsgs := sBVecs.zipIdx.filterMap fun p ↦
      let j := u.val * (2 * b) + p.2
      let r := (p.1.toList.getD 1 z).val
      if h : r / b < m then
        some (⟨r / b, h⟩, wvec2 (encodeNatWord w r) (encodeNatWord w j))
      else none
    sent :: occMsgs
  let b2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let recV := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    let kBW := match recV.find? fun x ↦ decide ((x.toList.getD 0 z).val = n₂) with
      | some x => x.toList.getD 1 z
      | none => z
    let occV := recV.filter fun x ↦ decide ((x.toList.getD 0 z).val < n₂)
    let freeBits := (List.finRange (min b (n₂ - v.val * b))).map fun off ↦
      let r := v.val * b + off.val
      if occV.any (fun x ↦ decide ((x.toList.getD 0 z).val = r)) then
        encodeNatWord w 0
      else
        encodeNatWord w 1
    packPair w freeBits (kBW :: occV.flatMap WVec.toList)
  let b3 : MPCProtocol m (Fin (2 ^ w)) := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let b4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let (scanW, savedW) := unpackPair mem
    let kB := (savedW.getD 0 z).val
    let occV := decodeStream 2 (by decide) (WVec.ofList? 2) (savedW.drop 1)
    let pairs := decodeStream 2 (by decide) (WVec.ofList? 2) scanW
    (List.finRange (min b (n₂ - v.val * b))).map fun off ↦
      let r := v.val * b + off.val
      match occV.find? fun x ↦ decide ((x.toList.getD 0 z).val = r) with
      | some x => x.toList.getD 1 z
      | none =>
          let rk := ((pairs.getD off.val (WVec.zero w 2)).toList.getD 1 z).val
          encodeNatWord w (kB + rk)
  b1.seq 1 (b2.seq 1 (b3.seq (2 * L + 6) b4))

/-- Exact correctness and space bound for `buildRightExtProto` (transpose of `main.tex:671`). -/
theorem buildRightExt_correct_and_space {n₂ n₃ m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn₂ : n₂ ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : subPermExtSpace B L b < 2 ^ w) (hn₂_w : n₂ < 2 ^ w)
    (P_B : Fin n₂ ≃. Fin n₃) :
    let nzB := subPermNonzerosCol P_B
    let kB := nzB.length
    let B' := compactRightSubPerm P_B
    let hB_tot : ∀ j : Fin kB, ∃ r : Fin n₂, B' r = some j := fun j ↦
      ⟨(nzB[j.val]).2, (compactRight_spec P_B).2.2 j⟩
    let σB := extendRightSubPerm B' hB_tot
    let sortedB : Fin kB → WVec w 2 := fun j ↦
      wvec2 (encodeNatWord w (nzB[j.val]).1.val) (encodeNatWord w (nzB[j.val]).2.val)
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w [encodeNatWord w kB] ((distArray (2 * b) sortedB u).flatMap WVec.toList)
    (∀ u : Fin m,
      (buildRightExtProto n₂ m b B L w).run init (2 * L + 9) u =
        distArray b (fun r : Fin n₂ ↦ encodeNatWord w (σB r).val) u) ∧
    (buildRightExtProto n₂ m b B L w).RespectsSpace init (2 * L + 9) (subPermExtSpace B L b) := by
  classical
  intro nzB kB B' hB_tot σB sortedB init
  let z := encodeNatWord w 0
  let S := subPermExtSpace B L b
  have h1 : 1 < 2 ^ w := by omega
  have hLB : 1 ≤ (L + 1) * B := Nat.mul_pos (by omega) hB
  have h2b_pos : 0 < 2 * b := by omega
  have hkB_le : kB ≤ n₂ := le_trans (subPermNonzerosCol_spec P_B).2.2.2 (min_le_right ..)
  have hkB_le_m2b : kB ≤ m * (2 * b) := by
    have : m * b ≤ m * (2 * b) := Nat.mul_le_mul_left m (by omega)
    omega
  have hkB_w : kB < 2 ^ w := lt_of_le_of_lt hkB_le hn₂_w
  let occ : Finset (Fin n₂) := Finset.univ.filter fun r : Fin n₂ ↦ (B' r).isSome
  have hσ_spec := extendRightSubPerm_spec B' hB_tot
  have hsB_len : ∀ u : Fin m, ((distArray (2 * b) sortedB u).flatMap WVec.toList).length ≤ 4 * b :=
    fun u ↦ by
      rw [length_flatMap_wvec2_list]
      have := distArray_length_le h2b_pos sortedB u; omega
  have hinit_len : ∀ u : Fin m, (init u).length ≤ 4 * b + 2 := fun u ↦ by
    dsimp only [init]; rw [packPair_length]
    have := hsB_len u; simp only [List.length_singleton]; omega
  have hunpack_init : ∀ u : Fin m,
      unpackPair (init u) =
        ([encodeNatWord w kB], (distArray (2 * b) sortedB u).flatMap WVec.toList) :=
    fun u ↦ unpackPair_packPair (by rw [List.length_singleton]; omega)
  have hdiv_m : ∀ r : Fin n₂, r.val / b < m := fun r ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le r.isLt hn₂)
  let emitB1 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    let (kBW, sBW) := unpackPair mem
    let kB' := (kBW.getD 0 z).val
    let sBVecs := decodeStream 2 (by decide) (WVec.ofList? 2) sBW
    let sent := (u, wvec2 (encodeNatWord w n₂) (encodeNatWord w kB'))
    let occMsgs := sBVecs.zipIdx.filterMap fun p ↦
      let j := u.val * (2 * b) + p.2
      let r := (p.1.toList.getD 1 z).val
      if h : r / b < m then
        some (⟨r / b, h⟩, wvec2 (encodeNatWord w r) (encodeNatWord w j))
      else none
    sent :: occMsgs
  let b1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitB1
  let b2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let recV := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    let kBW := match recV.find? fun x ↦ decide ((x.toList.getD 0 z).val = n₂) with
      | some x => x.toList.getD 1 z
      | none => z
    let occV := recV.filter fun x ↦ decide ((x.toList.getD 0 z).val < n₂)
    let freeBits := (List.finRange (min b (n₂ - v.val * b))).map fun off ↦
      let r := v.val * b + off.val
      if occV.any (fun x ↦ decide ((x.toList.getD 0 z).val = r)) then
        encodeNatWord w 0
      else
        encodeNatWord w 1
    packPair w freeBits (kBW :: occV.flatMap WVec.toList)
  let b3 : MPCProtocol m (Fin (2 ^ w)) := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let b4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let (scanW, savedW) := unpackPair mem
    let kB' := (savedW.getD 0 z).val
    let occV := decodeStream 2 (by decide) (WVec.ofList? 2) (savedW.drop 1)
    let pairs := decodeStream 2 (by decide) (WVec.ofList? 2) scanW
    (List.finRange (min b (n₂ - v.val * b))).map fun off ↦
      let r := v.val * b + off.val
      match occV.find? fun x ↦ decide ((x.toList.getD 0 z).val = r) with
      | some x => x.toList.getD 1 z
      | none =>
          let rk := ((pairs.getD off.val (WVec.zero w 2)).toList.getD 1 z).val
          encodeNatWord w (kB' + rk)
  let sentVec : WVec w 2 := wvec2 (encodeNatWord w n₂) (encodeNatWord w kB)
  let occEmit : Fin m → List (Fin m × WVec w 2) := fun u ↦
    distArray (2 * b) (fun j : Fin kB ↦
      let r := (nzB[j.val]).2
      (⟨r.val / b, hdiv_m r⟩, wvec2 (encodeNatWord w r.val) (encodeNatWord w j.val))) u
  have hemit1 : ∀ u : Fin m, emitB1 u (init u) = (u, sentVec) :: occEmit u := fun u ↦ by
    dsimp only [emitB1]
    rw [hunpack_init u, decodeStream_wvec (by decide)]
    simp only [List.getD_cons_zero, encodeNatWord_val hkB_w, sentVec]
    congr 1
    dsimp only [occEmit]
    rw [distArray_zipIdx h2b_pos sortedB u, distArray_eq_filterMap]
    generalize List.finRange kB = l
    induction l with
    | nil => rfl
    | cons j t ih =>
      by_cases hd : j.val / (2 * b) = u.val
      · have hj_eq : u.val * (2 * b) + j.val % (2 * b) = j.val := by
          rw [← hd, mul_comm]; exact Nat.div_add_mod j.val (2 * b)
        simp only [List.filterMap_cons, hd, ↓reduceIte, hj_eq, sortedB, wvec2_getD_1,
          encodeNatWord_val (lt_trans (nzB[j.val]).2.isLt hn₂_w), hdiv_m, ↓reduceDIte]
        exact congrArg _ ih
      · simp only [List.filterMap_cons, hd, ↓reduceIte]; exact ih
  let recv1 : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      ((u, sentVec) :: occEmit u).filterMap fun p ↦ if p.1 = v then some p.2 else none
  let occAtV : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange kB).filterMap fun j : Fin kB ↦
      let r := (nzB[j.val]).2
      if r.val / b = v.val then
        some (wvec2 (encodeNatWord w r.val) (encodeNatWord w j.val))
      else none
  have hrecv1_perm : ∀ v : Fin m, (recv1 v).Perm (sentVec :: occAtV v) := fun v ↦ by
    have hsplit : ∀ l : List (Fin m),
        (l.flatMap fun u ↦ ((u, sentVec) :: occEmit u).filterMap
          fun p ↦ if p.1 = v then some p.2 else none).Perm
        ((l.filterMap fun u ↦ if u = v then some sentVec else none) ++
         ((l.flatMap occEmit).filterMap fun p ↦ if p.1 = v then some p.2 else none)) := fun l ↦ by
      induction l with
      | nil => simp
      | cons u t ih =>
        simp only [List.flatMap_cons, List.filterMap_cons, List.filterMap_append]
        by_cases huv : u = v
        · simp only [huv, ↓reduceIte, List.cons_append]
          refine List.Perm.cons sentVec ?_
          refine (List.Perm.append_left _ ih).trans ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        · simp only [huv, ↓reduceIte]
          refine (List.Perm.append_left _ ih).trans ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
    have h1' := hsplit (List.finRange m)
    have hsingle : ∀ l : List (Fin m), l.Nodup → v ∈ l →
        (l.filterMap fun u ↦ if u = v then some sentVec else none) = [sentVec] := by
      intro l hnd hv
      induction l with
      | nil => simp at hv
      | cons u t ih =>
        rw [List.nodup_cons] at hnd
        rw [List.filterMap_cons]
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte]
          have hnil : (t.filterMap fun x ↦ if x = u then some sentVec else none) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro x hx; simp [show x ≠ u from fun h ↦ hnd.1 (h ▸ hx)]
          rw [hnil]
        · simp only [huv, ↓reduceIte]
          exact ih hnd.2 ((List.mem_cons.mp hv).resolve_left (Ne.symm huv))
    have hocc_flat : (((List.finRange m).flatMap occEmit).filterMap fun p ↦
        if p.1 = v then some p.2 else none) = occAtV v := by
      dsimp only [occEmit, occAtV]
      rw [distArray_flatMap_eq h2b_pos hkB_le_m2b, List.ofFn_eq_map, List.filterMap_map]
      refine List.filterMap_congr fun j _ ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hd : (nzB[j.val]).2.val / b = v.val <;> simp [Fin.ext_iff, hd]
    rw [hsingle (List.finRange m) (List.nodup_finRange m) (List.mem_finRange v),
      hocc_flat, List.singleton_append] at h1'
    exact h1'
  have hoccAtV_len : ∀ v : Fin m, (occAtV v).length ≤ b := fun v ↦ by
    dsimp only [occAtV]
    have hkey_eq : ((List.finRange kB).filterMap fun j : Fin kB ↦
        let r := (nzB[j.val]).2
        if r.val / b = v.val then
          some (wvec2 (encodeNatWord w r.val) (encodeNatWord w j.val))
        else none).length =
      ((List.finRange kB).filterMap fun j : Fin kB ↦
        let r := (nzB[j.val]).2
        if r.val / b = v.val then
          some (⟨r.val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange kB = l
      induction l with
      | nil => rfl
      | cons j t ih =>
        simp only [List.filterMap_cons]
        by_cases hd : (nzB[j.val]).2.val / b = v.val <;> simp [hd, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange kB)
      (fun j : Fin kB ↦
        let r := (nzB[j.val]).2
        if r.val / b = v.val then some (⟨r.val % b, Nat.mod_lt _ hb⟩ : Fin b) else none)
      (fun j₁ _ j₂ _ hEq hsome ↦ by
        dsimp only [] at hEq hsome
        by_cases hd1 : (nzB[j₁.val]).2.val / b = v.val
        · by_cases hd2 : (nzB[j₂.val]).2.val / b = v.val
          · simp only [hd1, hd2, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have hrEq : (nzB[j₁.val]).2 = (nzB[j₂.val]).2 := Fin.ext (by
              rw [← Nat.div_add_mod (nzB[j₁.val]).2.val b, ← Nat.div_add_mod (nzB[j₂.val]).2.val b,
                hd1, hd2, hEq])
            have hB1 := (compactRight_spec P_B).2.2 j₁
            have hB2 := (compactRight_spec P_B).2.2 j₂
            rw [hrEq] at hB1
            exact Option.some.inj (hB1.symm.trans hB2)
          · simp [hd1, hd2] at hEq
        · simp [hd1] at hsome)
      (List.nodup_finRange kB)
    simpa using hle
  have hrecv1_len : ∀ v : Fin m, (recv1 v).length ≤ b + 1 := fun v ↦ by
    rw [(hrecv1_perm v).length_eq, List.length_cons]
    have := hoccAtV_len v; omega
  have hb1_run : b1.run init 1 = fun v ↦ (recv1 v).flatMap WVec.toList := funext fun v ↦ by
    rw [routeWVecMap_run]; congr 1; dsimp only [recv1]
    refine List.flatMap_congr fun u _ ↦ ?_; rw [hemit1 u]
  have hb1_sp : b1.RespectsSpace init 1 S :=
    routeWVecMap_respectsSpace _ _ _
      (fun u ↦ by have := hinit_len u; simp only [S, subPermExtSpace_eq]; omega)
      (fun u ↦ by
        rw [hemit1 u, List.length_cons]
        have hle : (occEmit u).length ≤ 2 * b := distArray_length_le h2b_pos _ u
        simp only [S, subPermExtSpace_eq]; omega)
      (fun v ↦ by
        have hEq : ((List.finRange m).flatMap fun u ↦
            (emitB1 u (init u)).filterMap fun p ↦
              if p.1 = v then some p.2 else none) = recv1 v := by
          dsimp only [recv1]
          refine List.flatMap_congr fun u _ ↦ ?_; rw [hemit1 u]
        rw [hEq]; have := hrecv1_len v; simp only [S, subPermExtSpace_eq]; omega)
  let occV : Fin m → List (WVec w 2) := fun v ↦
    (recv1 v).filter fun x ↦ decide ((x.toList.getD 0 z).val < n₂)
  have hoccV_perm : ∀ v : Fin m, (occV v).Perm (occAtV v) := fun v ↦ by
    have h1' := (hrecv1_perm v).filter (fun x : WVec w 2 ↦ decide ((x.toList.getD 0 z).val < n₂))
    have hsent : decide ((sentVec.toList.getD 0 z).val < n₂) = false := by
      dsimp only [sentVec]; rw [wvec2_getD_0, encodeNatWord_val hn₂_w]; simp
    have hall : (occAtV v).filter (fun x : WVec w 2 ↦ decide ((x.toList.getD 0 z).val < n₂)) =
        occAtV v := by
      rw [List.filter_eq_self]
      intro x hx
      dsimp only [occAtV] at hx; rw [List.mem_filterMap] at hx
      rcases hx with ⟨j, _, hj⟩
      split_ifs at hj with hd
      cases hj
      rw [wvec2_getD_0, encodeNatWord_val (lt_trans (nzB[j.val]).2.isLt hn₂_w)]
      exact decide_eq_true (nzB[j.val]).2.isLt
    rw [List.filter_cons, hsent, hall] at h1'
    exact h1'
  have hoccV_len : ∀ v : Fin m, (occV v).length ≤ b := fun v ↦ by
    rw [(hoccV_perm v).length_eq]; exact hoccAtV_len v
  have hfind_kB : ∀ v : Fin m,
      (recv1 v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = n₂)) = some sentVec := fun v ↦ by
    cases hf : (recv1 v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = n₂)) with
    | none =>
      have hmem : sentVec ∈ recv1 v := (hrecv1_perm v).mem_iff.mpr List.mem_cons_self
      have hfalse := List.find?_eq_none.mp hf sentVec hmem
      dsimp only [sentVec] at hfalse
      rw [wvec2_getD_0, encodeNatWord_val hn₂_w] at hfalse
      simp at hfalse
    | some x =>
      have hx_mem : x ∈ sentVec :: occAtV v :=
        (hrecv1_perm v).mem_iff.mp (List.mem_of_find?_eq_some hf)
      have hx_eq : (x.toList.getD 0 z).val = n₂ := by
        have := List.find?_some hf; simpa using this
      rcases List.mem_cons.mp hx_mem with rfl | hx_occ
      · rfl
      · dsimp only [occAtV] at hx_occ; rw [List.mem_filterMap] at hx_occ
        rcases hx_occ with ⟨j, _, hj⟩
        split_ifs at hj with hd
        cases hj
        rw [wvec2_getD_0, encodeNatWord_val (lt_trans (nzB[j.val]).2.isLt hn₂_w)] at hx_eq
        have := (nzB[j.val]).2.isLt; omega
  have hoccV_mem_iff : ∀ (v : Fin m) (r : Fin n₂), r.val / b = v.val →
      ((occV v).any (fun x ↦ decide ((x.toList.getD 0 z).val = r.val)) = true ↔ r ∈ occ) := by
    intro v r hdiv
    simp only [List.any_eq_true, decide_eq_true_eq, (hoccV_perm v).mem_iff, occAtV,
      List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨x, ⟨j, hj⟩, hx⟩
      split_ifs at hj with hd
      cases hj
      rw [wvec2_getD_0, encodeNatWord_val (lt_trans (nzB[j.val]).2.isLt hn₂_w)] at hx
      have hEq : (nzB[j.val]).2 = r := Fin.ext hx
      have hBr : B' r = some j := hEq ▸ (compactRight_spec P_B).2.2 j
      simp [occ, hBr]
    · intro hr_occ
      simp only [occ, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.isSome_iff_exists] at hr_occ
      rcases hr_occ with ⟨j, hj⟩
      have hrEq : (nzB[j.val]).2 = r := B'.inj ((compactRight_spec P_B).2.2 j) hj
      refine ⟨wvec2 (encodeNatWord w r.val) (encodeNatWord w j.val), ⟨j, ?_⟩, ?_⟩
      · simp [hrEq, hdiv]
      · rw [wvec2_getD_0, encodeNatWord_val (lt_trans r.isLt hn₂_w)]
  let freeBits : Fin m → List ℕ := fun v ↦
    distArray b (fun r : Fin n₂ ↦ if r ∈ occ then 0 else 1) v
  let saved2 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    encodeNatWord w kB :: (occV v).flatMap WVec.toList
  have hsaved2_len : ∀ v : Fin m, (saved2 v).length ≤ 2 * b + 1 := fun v ↦ by
    dsimp only [saved2]; rw [List.length_cons, length_flatMap_wvec2_list]
    have := hoccV_len v; omega
  let st2 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    packPair w ((freeBits v).map (encodeNatWord w)) (saved2 v)
  have hb2_run : b2.run (fun v ↦ (recv1 v).flatMap WVec.toList) 1 = st2 := funext fun v ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    dsimp only [st2, saved2, sentVec]
    rw [hfind_kB v]
    dsimp only [sentVec]
    rw [wvec2_getD_1]
    congr 1
    dsimp only [freeBits]
    have hlen_fb : (distArray b (fun r : Fin n₂ ↦ if r ∈ occ then 0 else 1) v).length =
        min b (n₂ - v.val * b) := distArray_length_min hb _ v
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, List.length_map,
        hlen_fb]) fun i h1' h2' ↦ ?_
    have hi_min : i < min b (n₂ - v.val * b) := by simpa using h1'
    have hlt_n₂ : v.val * b + i < n₂ := by omega
    have hdiv_i : (v.val * b + i) / b = v.val := by
      have : i < b := by omega
      rw [mul_comm v.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt this]; omega
    rw [List.getElem_map, List.getElem_finRange, List.getElem_map]
    have hdt : (distArray b (fun r : Fin n₂ ↦ if r ∈ occ then 0 else 1) v)[i]'(hlen_fb ▸ hi_min) =
        if (⟨v.val * b + i, hlt_n₂⟩ : Fin n₂) ∈ occ then 0 else 1 := by
      simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [hdt]
    have hiff := hoccV_mem_iff v ⟨v.val * b + i, hlt_n₂⟩ hdiv_i
    dsimp only [Fin.val_cast, Fin.val_mk]
    by_cases hmem : (⟨v.val * b + i, hlt_n₂⟩ : Fin n₂) ∈ occ
    · have htrue := hiff.mpr hmem
      dsimp only [occV] at htrue
      simp only [htrue, hmem, ↓reduceIte]
    · have hfalse : (occV v).any (fun x ↦ decide ((x.toList.getD 0 z).val = v.val * b + i)) =
          false := Bool.eq_false_iff.mpr fun ht ↦ hmem (hiff.mp ht)
      dsimp only [occV] at hfalse
      simp only [hfalse, hmem, Bool.false_eq_true, ↓reduceIte]
  have hb2_sp : b2.RespectsSpace (fun v ↦ (recv1 v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        rw [length_flatMap_wvec2_list]
        have := hrecv1_len v; simp only [S, subPermExtSpace_eq]; omega)
      (fun v ↦ by
        have h' := congrFun hb2_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2, freeBits, S]; rw [subPermExtSpace_eq, packPair_length, List.length_map]
        have := distArray_length_le hb (fun r : Fin n₂ ↦ if r ∈ occ then 0 else 1) v
        have := hsaved2_len v; omega)
  have hscan := fwPrefixScanExclNat_correct_and_space hB hL hmL h2 hL_w hB_w freeBits
    (fun v ↦ distArray_length_le hb _ v)
    (lt_of_le_of_lt (list_sum_freeBit_le hb hn₂ occ) hn₂_w)
  let sScan : ℕ := 4 * ((L + 1) * B + 1 + b)
  have hb3_res := MPCProtocol.withSaved_run_and_space h1
    (by rw [subPermExtSpace_eq] at hS_w; omega) hscan.2 hsaved2_len
  let scanOut : Fin m → List (Fin (2 ^ w)) := fun v ↦
    (scanListExcl (· + ·) (rangeProd (· + ·) 0 (fun u ↦ (freeBits u).sum) 0 v.val)
      (freeBits v)).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]
  let st3 : Fin m → List (Fin (2 ^ w)) := fun v ↦ packPair w (scanOut v) (saved2 v)
  have hb3_run : b3.run st2 (2 * L + 6) = st3 := funext fun v ↦ by
    have h := hb3_res.1 v
    rw [hscan.1 v] at h; exact h
  have hb3_sp : b3.RespectsSpace st2 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hb3_res.2
      (by simp only [S, subPermExtSpace_eq]; omega)
  have hb4_run : b4.run st3 1 = fun v ↦
      distArray b (fun r : Fin n₂ ↦ encodeNatWord w (σB r).val) v := funext fun v ↦ by
    rw [MPCProtocol.run_localStep]
    have hscan_wvec : scanOut v =
        ((scanListExcl (· + ·) (rangeProd (· + ·) 0 (fun u ↦ (freeBits u).sum) 0 v.val)
          (freeBits v)).map fun p ↦ wvec2 (encodeNatWord w p.1) (encodeNatWord w p.2)).flatMap
            WVec.toList := by
      dsimp only [scanOut]; rw [List.flatMap_map]
      refine List.flatMap_congr fun p _ ↦ ?_
      rw [wvec2_toList]
    have hscan_len : (scanOut v).length < 2 ^ w := by
      rw [hscan_wvec, length_flatMap_wvec2_list, List.length_map, scanListExcl_length]
      dsimp only [freeBits]
      have := distArray_length_le hb (fun r : Fin n₂ ↦ if r ∈ occ then 0 else 1) v
      rw [subPermExtSpace_eq] at hS_w; omega
    dsimp only [st3]
    rw [unpackPair_packPair hscan_len]
    dsimp only [saved2]
    rw [List.getD_cons_zero, encodeNatWord_val hkB_w, List.drop_succ_cons, List.drop_zero,
      decodeStream_wvec (by decide), hscan_wvec, decodeStream_wvec (by decide),
      freeBitSlice_scan_eq hb hn₂ occ v, List.map_map]
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, distArray_length_min hb])
      fun i h1' h2' ↦ ?_
    have hi_min : i < min b (n₂ - v.val * b) := by simpa using h1'
    have hlt_n₂ : v.val * b + i < n₂ := by omega
    let r : Fin n₂ := ⟨v.val * b + i, hlt_n₂⟩
    have hdiv_r : r.val / b = v.val := by
      have : i < b := by omega
      dsimp only [r]; rw [mul_comm v.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt this]; omega
    rw [List.getElem_map, List.getElem_finRange]
    have hdt : (distArray b (fun x : Fin n₂ ↦ encodeNatWord w (σB x).val) v)[i]'h2' =
        encodeNatWord w (σB r).val := by
      simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn, r]
    rw [hdt]
    cases hBr : B' r with
    | some j =>
      have hfind : (occV v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = r.val)) =
          some (wvec2 (encodeNatWord w r.val) (encodeNatWord w j.val)) := by
        cases hf : (occV v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = r.val)) with
        | none =>
          have hrEq : (nzB[j.val]).2 = r := B'.inj ((compactRight_spec P_B).2.2 j) hBr
          have hmem : wvec2 (encodeNatWord w r.val) (encodeNatWord w j.val) ∈ occV v := by
            rw [(hoccV_perm v).mem_iff]; dsimp only [occAtV]; rw [List.mem_filterMap]
            exact ⟨j, List.mem_finRange j, by simp [hrEq, hdiv_r]⟩
          have hfalse := List.find?_eq_none.mp hf _ hmem
          rw [wvec2_getD_0, encodeNatWord_val (lt_trans r.isLt hn₂_w)] at hfalse
          simp at hfalse
        | some x =>
          have hx_mem : x ∈ occAtV v := (hoccV_perm v).mem_iff.mp (List.mem_of_find?_eq_some hf)
          have hx_eq : (x.toList.getD 0 z).val = r.val := by
            have := List.find?_some hf; simpa using this
          dsimp only [occAtV] at hx_mem; rw [List.mem_filterMap] at hx_mem
          rcases hx_mem with ⟨j', _, hj'⟩
          split_ifs at hj' with hd; cases hj'
          rw [wvec2_getD_0, encodeNatWord_val (lt_trans (nzB[j'.val]).2.isLt hn₂_w)] at hx_eq
          have hrEq : (nzB[j'.val]).2 = r := Fin.ext hx_eq
          have hBj' : B' r = some j' := hrEq ▸ (compactRight_spec P_B).2.2 j'
          have hjEq : j' = j := Option.some.inj (hBj'.symm.trans hBr)
          subst hjEq; rw [hrEq]
      dsimp only [Fin.val_cast, Fin.val_mk]
      rw [hfind]; dsimp only []
      rw [wvec2_getD_1, hσ_spec.2.1 r, hBr]
    | none =>
      have hfind : (occV v).find? (fun x ↦ decide ((x.toList.getD 0 z).val = r.val)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        rw [(hoccV_perm v).mem_iff] at hx
        dsimp only [occAtV] at hx; rw [List.mem_filterMap] at hx
        rcases hx with ⟨j, _, hj⟩
        split_ifs at hj with hd; cases hj
        rw [wvec2_getD_0, encodeNatWord_val (lt_trans (nzB[j.val]).2.isLt hn₂_w)]
        intro hEq
        have hrEq : (nzB[j.val]).2 = r := Fin.ext (of_decide_eq_true hEq)
        have hBj : B' r = some j := hrEq ▸ (compactRight_spec P_B).2.2 j
        rw [hBr] at hBj; cases hBj
      dsimp only [Fin.val_cast, Fin.val_mk]
      rw [hfind]
      have hget : (((List.finRange (min b (n₂ - v.val * b))).map
          ((fun p : ℕ × ℕ ↦ wvec2 (encodeNatWord w p.1) (encodeNatWord w p.2)) ∘
            fun off ↦
              let x : Fin n₂ := ⟨v.val * b + off.val, by omega⟩
              (if x ∈ occ then 0 else 1, freePrefixRank occ x))).getD i (WVec.zero w 2)) =
          wvec2 (encodeNatWord w (if r ∈ occ then 0 else 1))
            (encodeNatWord w (freePrefixRank occ r)) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem
            (by simp only [List.length_map, List.length_finRange]; exact hi_min),
          Option.getD_some, List.getElem_map, List.getElem_finRange]
        rfl
      have hr_not : r ∉ occ := by simp [occ, hBr]
      have hrk_lt : freePrefixRank occ r < 2 ^ w := by
        have := (freePrefixRank_spec occ).1 r hr_not; omega
      dsimp only [Fin.val_mk]
      rw [hget, wvec2_getD_1, encodeNatWord_val hrk_lt, hσ_spec.2.1 r, hBr]
  have hb4_sp : b4.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        have hsp' := (MPCProtocol.respectsSpace_iff ..).mp hb3_sp
        have hle := hsp'.2.2 (2 * L + 6) le_rfl v
        rw [hb3_run] at hle; exact hle)
      (fun v ↦ by
        have h' := congrFun hb4_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        have := distArray_length_le hb (fun r : Fin n₂ ↦ encodeNatWord w (σB r).val) v
        simp only [S, subPermExtSpace_eq]; omega)
  have hR : 2 * L + 9 = 1 + (1 + ((2 * L + 6) + 1)) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold buildRightExtProto
    change (b1.seq 1 (b2.seq 1 (b3.seq (2 * L + 6) b4))).run init _ u = _
    rw [MPCProtocol.run_seq, hb1_run, MPCProtocol.run_seq, hb2_run, MPCProtocol.run_seq,
      hb3_run, hb4_run]
  · rw [hR]; unfold buildRightExtProto
    change (b1.seq 1 (b2.seq 1 (b3.seq (2 * L + 6) b4))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hb1_sp ?_; rw [hb1_run]
    refine MPCProtocol.respectsSpace_seq hb2_sp ?_; rw [hb2_run]
    refine MPCProtocol.respectsSpace_seq hb3_sp ?_; rw [hb3_run]
    exact hb4_sp

end BuildRightExt

end Papers.arxiv_2404_13486
