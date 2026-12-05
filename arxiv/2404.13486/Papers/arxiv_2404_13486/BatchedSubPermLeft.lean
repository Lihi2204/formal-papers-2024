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

public import Papers.arxiv_2404_13486.BatchedSubPermRank

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Batched Block-Diagonal Left Permutation Extension Protocol

This module implements the sorting-free `(8 * L + 50)`-round deterministic MPC protocol
`buildBatchedLeftExtProto` computing `(extendLeftBlockDiag P A, blockRowEmb P A)` in parallel
across all blocks of a `BlockPartition n` using two calls to `segBitScanProto`.

## Main definitions

- `batchedExtRounds`, `batchedExtSpace`: uniform round count and local space bound for batched
  left/right block-diagonal permutation extension.
- `buildBatchedLeftExtProto`: `(8 * L + 50)`-round deterministic MPC protocol building
  `(extendLeftBlockDiag P A, blockRowEmb P A)` in `distArray b`.

## Main results

- `buildBatchedLeftExt_correct_and_space`: exact correctness and local space bound for
  `buildBatchedLeftExtProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section BuildBatchedLeftExt

/-- Round count of `buildBatchedLeftExtProto` (and `buildBatchedRightExtProto`) for tree depth `L`.
-/
@[expose] def batchedExtRounds (L : ℕ) : ℕ :=
  2 * segBitScanRounds L + 12

/-- Local per-machine space bound of `buildBatchedLeftExtProto` (and `buildBatchedRightExtProto`).
-/
@[expose] def batchedExtSpace (B L b : ℕ) : ℕ :=
  2 * (segBitScanSpace B L b + 6 * b) + 16

/-- Equational formula for `batchedExtSpace`. -/
theorem batchedExtSpace_eq (B L b : ℕ) :
    batchedExtSpace B L b = 2 * (segBitScanSpace B L b + 6 * b) + 16 := by rfl

private def batchedLeftExtPhase1 (n m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let emitColA : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 1) := fun _ mem ↦
    (decodeStream 3 (by decide) (WVec.ofList? 3) mem).filterMap fun v ↦
      let c := (v.toList.getD 2 z).val
      if h : c < n ∧ c / b < m then some (⟨c / b, h.2⟩, wvec1 (encodeNatWord w c)) else none
  let p1 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitColA).withSaved 1
  let p2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (recvW, origW) := unpackPair mem
    let occCols := decodeStream 1 (by decide) (WVec.ofList? 1) recvW
    let orig := decodeStream 3 (by decide) (WVec.ofList? 3) origW
    let scanIn := orig.map fun v ↦
      let c := (v.toList.getD 2 z).val
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (encodeNatWord w (if c < n then 1 else 0))
    let saved1 := orig.zipIdx.map fun p ↦
      let idx := u.val * b + p.2
      let cf := if occCols.any fun q ↦ decide ((q.toList.getD 0 z).val = idx) then 0 else 1
      wvec4 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) (p.1.toList.getD 2 z) (encodeNatWord w cf)
    packPair w (scanIn.flatMap WVec.toList) (saved1.flatMap WVec.toList)
  let p3 : MPCProtocol m (Fin (2 ^ w)) :=
    (segBitScanProto m b B L w).withSaved (segBitScanRounds L)
  let p4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, sav1W) := unpackPair mem
    let sc := decodeStream 2 (by decide) (WVec.ofList? 2) scanW
    let s1 := decodeStream 4 (by decide) (WVec.ofList? 4) sav1W
    let scanIn := s1.map fun v ↦
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (v.toList.getD 3 z)
    let saved2 := (s1.zip sc).map fun q ↦
      wvec6 (q.1.toList.getD 0 z) (q.1.toList.getD 1 z) (q.1.toList.getD 2 z)
        (q.1.toList.getD 3 z) (q.2.toList.getD 0 z) (q.2.toList.getD 1 z)
    packPair w (scanIn.flatMap WVec.toList) (saved2.flatMap WVec.toList)
  let p5 : MPCProtocol m (Fin (2 ^ w)) :=
    (segBitScanProto m b B L w).withSaved (segBitScanRounds L)
  let rScan := segBitScanRounds L + 2
  p0.seq 1 (p1.seq 3 (p2.seq 1 (p3.seq rScan (p4.seq 1 p5))))

private def batchedLeftExtPhase2 (n m b w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let emitFinal : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 3) := fun u mem ↦
    let (scanFW, sav2W) := unpackPair mem
    let scF := decodeStream 2 (by decide) (WVec.ofList? 2) scanFW
    let s2 := decodeStream 6 (by decide) (WVec.ofList? 6) sav2W
    let occMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.1.toList.getD 0 z).val
      let sz := (p.1.1.toList.getD 1 z).val
      let aCol := (p.1.1.toList.getD 2 z).val
      let rRk := (p.1.1.toList.getD 4 z).val
      let kA := (p.1.1.toList.getD 5 z).val
      let dst := off + (sz - kA) + rRk
      if h : aCol < n ∧ dst / b < m then
        some (⟨dst / b, h.2⟩,
          wvec3 (encodeNatWord w dst) (encodeNatWord w aCol) (encodeNatWord w idx))
      else none
    let freeMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.1.toList.getD 0 z).val
      let cf := (p.1.1.toList.getD 3 z).val
      let fRk := (p.1.2.toList.getD 0 z).val
      let dst := off + fRk
      if h : cf = 1 ∧ dst / b < m then
        some (⟨dst / b, h.2⟩,
          wvec3 (encodeNatWord w dst) (encodeNatWord w idx) (encodeNatWord w n))
      else none
    occMsgs ++ freeMsgs
  let p6 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitFinal
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let triples := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    ((List.finRange (min b (n - v.val * b))).map fun off ↦
      let x' := v.val * b + off.val
      match triples.find? fun t ↦ decide ((t.toList.getD 0 z).val = x') with
      | some t => wvec2 (t.toList.getD 1 z) (t.toList.getD 2 z)
      | none => WVec.zero w 2).flatMap WVec.toList
  p6.seq 1 p7

/-- Sorting-free `(8 * L + 50)`-round deterministic MPC protocol computing
`(extendLeftBlockDiag P A, blockRowEmb P A)` in `distArray b` across all blocks of `P` in
parallel. -/
def buildBatchedLeftExtProto (n m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  (batchedLeftExtPhase1 n m b B L w).seq (2 * segBitScanRounds L + 10)
    (batchedLeftExtPhase2 n m b w)

private lemma perm_flatMap_append {α β : Type*} (f g : α → List β) (L : List α) :
    (L.flatMap fun u ↦ f u ++ g u).Perm (L.flatMap f ++ L.flatMap g) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [List.append_assoc]
    refine (List.Perm.append_left _ (List.Perm.append_left _ ih)).trans ?_
    rw [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

private theorem batchedLeftExtPhase1_spec {n m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : batchedExtSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let rowOccA : Fin n → ℕ := fun x ↦ if blockSubPermCol P A x < n then 1 else 0
    let colFreeA : Fin n → ℕ := fun x ↦
      if ((A (P.blockOf x)).symm (P.localIdx x)).isSome then 0 else 1
    let inVec : Fin n → WVec w 3 := fun x ↦
      wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P A x))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b inVec u).flatMap WVec.toList
    let sav2Vec : Fin n → WVec w 6 := fun x ↦
      wvec6 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P A x))
        (encodeNatWord w (colFreeA x))
        (encodeNatWord w (segExclRank P rowOccA x))
        (encodeNatWord w (segTotal P rowOccA (P.blockOf x)))
    let scanFOut : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (segExclRank P colFreeA x))
        (encodeNatWord w (segTotal P colFreeA (P.blockOf x)))
    let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b scanFOut u).flatMap WVec.toList)
        ((distArray b sav2Vec u).flatMap WVec.toList)
    (batchedLeftExtPhase1 n m b B L w).run init (2 * segBitScanRounds L + 10) = st5 ∧
    (batchedLeftExtPhase1 n m b B L w).RespectsSpace init (2 * segBitScanRounds L + 10)
      (batchedExtSpace B L b) := by
  intro rowOccA colFreeA inVec init sav2Vec scanFOut st5
  let z := encodeNatWord w 0
  let S := batchedExtSpace B L b
  have h1 : 1 < 2 ^ w := by omega
  have hn_lt : n < 2 ^ w := by omega
  have hScan_w : segBitScanSpace B L b < 2 ^ w := by
    simp only [batchedExtSpace, segBitScanSpace_eq] at hS_w ⊢; omega
  have hdiv_b : ∀ x : ℕ, x < n → x / b < m := fun x hx ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le hx hn)
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let emitColA : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 1) := fun _ mem ↦
    (decodeStream 3 (by decide) (WVec.ofList? 3) mem).filterMap fun v ↦
      let c := (v.toList.getD 2 z).val
      if h : c < n ∧ c / b < m then some (⟨c / b, h.2⟩, wvec1 (encodeNatWord w c)) else none
  let p1 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitColA).withSaved 1
  let p2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (recvW, origW) := unpackPair mem
    let occCols := decodeStream 1 (by decide) (WVec.ofList? 1) recvW
    let orig := decodeStream 3 (by decide) (WVec.ofList? 3) origW
    let scanIn := orig.map fun v ↦
      let c := (v.toList.getD 2 z).val
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (encodeNatWord w (if c < n then 1 else 0))
    let saved1 := orig.zipIdx.map fun p ↦
      let idx := u.val * b + p.2
      let cf := if occCols.any fun q ↦ decide ((q.toList.getD 0 z).val = idx) then 0 else 1
      wvec4 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) (p.1.toList.getD 2 z) (encodeNatWord w cf)
    packPair w (scanIn.flatMap WVec.toList) (saved1.flatMap WVec.toList)
  let p3 : MPCProtocol m (Fin (2 ^ w)) :=
    (segBitScanProto m b B L w).withSaved (segBitScanRounds L)
  let p4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, sav1W) := unpackPair mem
    let sc := decodeStream 2 (by decide) (WVec.ofList? 2) scanW
    let s1 := decodeStream 4 (by decide) (WVec.ofList? 4) sav1W
    let scanIn := s1.map fun v ↦
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (v.toList.getD 3 z)
    let saved2 := (s1.zip sc).map fun q ↦
      wvec6 (q.1.toList.getD 0 z) (q.1.toList.getD 1 z) (q.1.toList.getD 2 z)
        (q.1.toList.getD 3 z) (q.2.toList.getD 0 z) (q.2.toList.getD 1 z)
    packPair w (scanIn.flatMap WVec.toList) (saved2.flatMap WVec.toList)
  let p5 : MPCProtocol m (Fin (2 ^ w)) :=
    (segBitScanProto m b B L w).withSaved (segBitScanRounds L)
  have hinit_len : ∀ u, (init u).length ≤ 3 * b := fun u ↦ by
    dsimp only [init]; rw [length_flatMap_wvec]; have := distArray_length_le hb inVec u; omega
  let st0 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (init u) (init u)
  have hp0_run : p0.run init 1 = st0 := funext fun u ↦ by rw [MPCProtocol.run_localStep]
  have hp0_sp : p0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hinit_len u; simp only [S, batchedExtSpace, segBitScanSpace_eq]; omega)
      (fun u ↦ by
        simp only [S, batchedExtSpace, segBitScanSpace_eq]; rw [packPair_length]
        have := hinit_len u; omega)
  have hemitColA : ∀ u, emitColA u (init u) = (distArray b (fun x : Fin n ↦
      let c := blockSubPermCol P A x
      if hc : c < n then
        some ((⟨c / b, hdiv_b c hc⟩ : Fin m), wvec1 (encodeNatWord w c))
      else none) u).filterMap id := fun u ↦ by
    dsimp only [emitColA, init]
    rw [decodeStream_wvec (by decide), distArray_eq_filterMap, distArray_eq_filterMap,
      List.filterMap_filterMap, List.filterMap_filterMap]
    refine List.filterMap_congr fun x _ ↦ ?_
    by_cases hd : x.val / b = u.val
    · simp only [hd, ↓reduceIte, Option.bind_some, inVec, wvec3_getD_2,
        encodeNatWord_val (lt_of_le_of_lt (blockSubPermCol_le P A x) hn_lt), id_eq]
      by_cases hc : blockSubPermCol P A x < n
      · have hdiv := hdiv_b _ hc
        simp only [hc, hdiv, and_self, ↓reduceDIte]
      · simp only [hc, false_and, ↓reduceDIte]
    · simp [hd]
  let recvColA : Fin m → List (WVec w 1) := fun v ↦
    (List.finRange n).filterMap fun x : Fin n ↦
      let c := blockSubPermCol P A x
      if c < n ∧ c / b = v.val then some (wvec1 (encodeNatWord w c)) else none
  have hrecvColA_eq : ∀ v,
      ((List.finRange m).flatMap fun u ↦
        (emitColA u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      recvColA v := fun v ↦ by
    simp_rw [hemitColA]
    rw [← List.filterMap_flatMap]
    have hflat : ((List.finRange m).flatMap fun u ↦
        (distArray b (fun x : Fin n ↦
          let c := blockSubPermCol P A x
          if hc : c < n then
            some ((⟨c / b, hdiv_b c hc⟩ : Fin m), wvec1 (encodeNatWord w c))
          else none) u).filterMap id) =
        (List.finRange n).filterMap fun x : Fin n ↦
          let c := blockSubPermCol P A x
          if hc : c < n then
            some ((⟨c / b, hdiv_b c hc⟩ : Fin m), wvec1 (encodeNatWord w c))
          else none := by
      rw [← List.filterMap_flatMap, distArray_flatMap_eq hb hn, List.ofFn_eq_map,
        List.filterMap_map]
      rfl
    rw [hflat, List.filterMap_filterMap]
    refine List.filterMap_congr fun x _ ↦ ?_
    by_cases hc : blockSubPermCol P A x < n
    · by_cases hd : blockSubPermCol P A x / b = v.val <;> simp [hc, hd, Fin.ext_iff]
    · simp [hc]
  have hrecvColA_len : ∀ v, (recvColA v).length ≤ b := fun v ↦ by
    dsimp only [recvColA]
    have hkey_eq : ((List.finRange n).filterMap fun x : Fin n ↦
        if blockSubPermCol P A x < n ∧ blockSubPermCol P A x / b = v.val then
          some (wvec1 (encodeNatWord w (blockSubPermCol P A x)))
        else none).length =
      ((List.finRange n).filterMap fun x : Fin n ↦
        if blockSubPermCol P A x < n ∧ blockSubPermCol P A x / b = v.val then
          some (⟨blockSubPermCol P A x % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x tl ih =>
        by_cases hc : blockSubPermCol P A x < n ∧ blockSubPermCol P A x / b = v.val
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceIte, List.length_cons, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun x : Fin n ↦
        if blockSubPermCol P A x < n ∧ blockSubPermCol P A x / b = v.val then
          some (⟨blockSubPermCol P A x % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun x₁ _ x₂ _ hEq hsome ↦ by
        by_cases hc1 : blockSubPermCol P A x₁ < n ∧ blockSubPermCol P A x₁ / b = v.val
        · by_cases hc2 : blockSubPermCol P A x₂ < n ∧ blockSubPermCol P A x₂ / b = v.val
          · simp only [hc1, hc2, and_self, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have heq : blockSubPermCol P A x₁ = blockSubPermCol P A x₂ := by
              rw [← Nat.div_add_mod (blockSubPermCol P A x₁) b,
                ← Nat.div_add_mod (blockSubPermCol P A x₂) b, hc1.2, hc2.2, hEq]
            exact blockSubPermCol_inj P A hc1.1 heq
          · simp [hc1, hc2] at hEq
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hp1_in_sp : (routeWVecMap emitColA).RespectsSpace init 1 (3 * b) :=
    routeWVecMap_respectsSpace _ _ _ hinit_len
      (fun u ↦ by
        rw [hemitColA u]
        exact le_trans (Nat.mul_le_mul_left 1
          (le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u))) (by omega))
      (fun v ↦ by rw [hrecvColA_eq v]; have := hrecvColA_len v; omega)
  have hp1_res := MPCProtocol.withSaved_run_and_space h1
    (by simp only [batchedExtSpace, segBitScanSpace_eq] at hS_w; omega) hp1_in_sp hinit_len
  let st1 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    packPair w ((recvColA v).flatMap WVec.toList) (init v)
  have hp1_run : p1.run st0 3 = st1 := funext fun v ↦ by
    have h := hp1_res.1 v; rw [routeWVecMap_run, hrecvColA_eq v] at h; exact h
  have hp1_sp : p1.RespectsSpace st0 3 S :=
    MPCProtocol.respectsSpace_mono hp1_res.2
      (by simp only [S, batchedExtSpace, segBitScanSpace_eq]; omega)
  have hcolA_any_iff : ∀ (u : Fin m) (y : Fin n), y.val / b = u.val →
      ((recvColA u).any (fun q ↦ decide ((q.toList.getD 0 z).val = y.val)) = true ↔
        ((A (P.blockOf y)).symm (P.localIdx y)).isSome) := fun u y hdiv ↦ by
    simp only [List.any_eq_true, decide_eq_true_eq, recvColA, List.mem_filterMap,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨q, ⟨x, hx⟩, hqy⟩
      split_ifs at hx with hc
      cases hx
      rw [wvec1_getD_0, encodeNatWord_val (lt_trans hc.1 hn_lt)] at hqy
      have hx_eq := (P.blockOf_spec x).2.2
      have hcol : blockSubPermCol P A (P.globalIdx (P.blockOf x) (P.localIdx x)) = y.val :=
        hx_eq.symm ▸ hqy
      rw [blockSubPermCol_globalIdx] at hcol
      cases hAx : A (P.blockOf x) (P.localIdx x) with
      | none => rw [hAx, Option.elim_none] at hcol; have := y.isLt; omega
      | some c =>
        rw [hAx, Option.elim_some] at hcol
        have hy_eq : P.globalIdx (P.blockOf x) c = y := Fin.ext hcol
        have hblk : P.blockOf y = P.blockOf x := by rw [← hy_eq, P.blockOf_globalIdx]
        have hinj := P.globalIdx_inj ((P.blockOf_spec y).2.2.trans hy_eq.symm)
        have hcast : ∀ (t₁ t₂ : Fin P.sizes.length) (ht : t₁ = t₂) (u₁ : Fin P.sizes[t₁.val])
            (u₂ : Fin P.sizes[t₂.val]), u₁.val = u₂.val →
            ((A t₂).symm u₂).isSome → ((A t₁).symm u₁).isSome := by
          intro t₁ t₂ ht u₁ u₂ hu h; subst ht; rwa [Fin.ext hu]
        refine hcast _ _ hblk _ c hinj.2 ?_
        have hsym := (A (P.blockOf x)).eq_some_iff.mpr hAx
        simp [hsym]
    · intro hsome
      rcases Option.isSome_iff_exists.mp hsome with ⟨r, hr⟩
      have hAr : A (P.blockOf y) r = some (P.localIdx y) := (A (P.blockOf y)).eq_some_iff.mp hr
      let x := P.globalIdx (P.blockOf y) r
      have hx_col : blockSubPermCol P A x = y.val := by
        dsimp only [x]; rw [blockSubPermCol_globalIdx, hAr, Option.elim_some]
        exact congrArg Fin.val (P.blockOf_spec y).2.2
      refine ⟨wvec1 (encodeNatWord w y.val), ⟨x, ?_⟩, ?_⟩
      · simp only [hx_col, y.isLt, hdiv, and_self, ↓reduceIte]
      · rw [wvec1_getD_0, encodeNatWord_val (lt_trans y.isLt hn_lt)]
  let scanAIn : Fin n → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (rowOccA x))
  let sav1Vec : Fin n → WVec w 4 := fun x ↦
    wvec4 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (blockSubPermCol P A x))
      (encodeNatWord w (colFreeA x))
  let sav1W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b sav1Vec u).flatMap WVec.toList
  have hsav1_len : ∀ u, (sav1W u).length ≤ 4 * b := fun u ↦ by
    dsimp only [sav1W]; rw [length_flatMap_wvec]; have := distArray_length_le hb sav1Vec u; omega
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b scanAIn u).flatMap WVec.toList) (sav1W u)
  have hp2_run : p2.run st1 1 = st2 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st1, st2, init, sav1W]
    have hlen_r : ((recvColA u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := hrecvColA_len u
      simp only [batchedExtSpace, segBitScanSpace_eq] at hS_w; omega
    rw [unpackPair_packPair hlen_r, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    congr 1
    · congr 1
      rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_eq_map, List.ofFn_eq_map,
        ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take, List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp_apply, inVec, scanAIn, rowOccA, wvec3_getD_0, wvec3_getD_1,
        wvec3_getD_2, encodeNatWord_val (lt_of_le_of_lt (blockSubPermCol_le P A x) hn_lt)]
    · congr 1
      rw [distArray_zipIdx hb inVec u, distArray_eq_filterMap, List.map_filterMap]
      refine List.filterMap_congr fun x _ ↦ ?_
      by_cases hd : x.val / b = u.val
      · have hx_eq : u.val * b + x.val % b = x.val := by
          rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
        simp only [hd, ↓reduceIte, Option.map_some, hx_eq, inVec, sav1Vec, colFreeA, wvec3_getD_0,
          wvec3_getD_1, wvec3_getD_2]
        by_cases hs : ((A (P.blockOf x)).symm (P.localIdx x)).isSome
        · have ht := (hcolA_any_iff u x hd).mpr hs
          simp only [ht, hs, ↓reduceIte]
        · have hf : (recvColA u).any (fun q ↦ decide ((q.toList.getD 0 z).val = x.val)) = false :=
            Bool.eq_false_iff.mpr fun ht ↦ hs ((hcolA_any_iff u x hd).mp ht)
          simp only [hf, hs, Bool.false_eq_true, ↓reduceIte]
      · simp [hd]
  have hp2_sp : p2.RespectsSpace st1 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        simp only [st1, S, batchedExtSpace, segBitScanSpace_eq]; rw [packPair_length,
          length_flatMap_wvec]; have := hrecvColA_len u; have := hinit_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp2_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        simp only [st2, S, batchedExtSpace, segBitScanSpace_eq]; rw [packPair_length,
          length_flatMap_wvec]; have := distArray_length_le hb scanAIn u
        have := hsav1_len u; omega)
  have hscanA := segBitScan_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hScan_w hn_w P rowOccA
    (fun x ↦ by dsimp only [rowOccA]; split_ifs <;> omega)
  have hp3_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, batchedExtSpace] at hS_w ⊢; omega) hscanA.2 hsav1_len
  let scanAOut : Fin n → WVec w 2 := fun x ↦
    wvec2 (encodeNatWord w (segExclRank P rowOccA x))
      (encodeNatWord w (segTotal P rowOccA (P.blockOf x)))
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b scanAOut u).flatMap WVec.toList) (sav1W u)
  have hp3_run : p3.run st2 (segBitScanRounds L + 2) = st3 := funext fun u ↦ by
    have h := hp3_res.1 u; rw [hscanA.1 u] at h; exact h
  have hp3_sp : p3.RespectsSpace st2 (segBitScanRounds L + 2) S :=
    MPCProtocol.respectsSpace_mono hp3_res.2 (by dsimp only [S, batchedExtSpace]; omega)
  let scanFIn : Fin n → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (colFreeA x))
  let sav2W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b sav2Vec u).flatMap WVec.toList
  have hsav2_len : ∀ u, (sav2W u).length ≤ 6 * b := fun u ↦ by
    dsimp only [sav2W]; rw [length_flatMap_wvec]; have := distArray_length_le hb sav2Vec u; omega
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b scanFIn u).flatMap WVec.toList) (sav2W u)
  have hp4_run : p4.run st3 1 = st4 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st3, st4, sav1W, sav2W]
    have hlen_sa : ((distArray b scanAOut u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := distArray_length_le hb scanAOut u
      simp only [batchedExtSpace, segBitScanSpace_eq] at hS_w; omega
    rw [unpackPair_packPair hlen_sa, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    congr 1
    · congr 1
      rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_eq_map, List.ofFn_eq_map,
        ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take, List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp_apply, sav1Vec, scanFIn, wvec4_getD_0, wvec4_getD_1, wvec4_getD_3]
    · congr 1
      refine List.ext_getElem (by
          rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
            distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
      simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
        List.getElem_drop, List.getElem_ofFn, sav1Vec, scanAOut, sav2Vec, wvec4_getD_0,
        wvec4_getD_1, wvec4_getD_2, wvec4_getD_3, wvec2_getD_0, wvec2_getD_1]
  have hp4_sp : p4.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        simp only [st3, S, batchedExtSpace, segBitScanSpace_eq]; rw [packPair_length,
          length_flatMap_wvec]; have := distArray_length_le hb scanAOut u
        have := hsav1_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp4_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        simp only [st4, S, batchedExtSpace, segBitScanSpace_eq]; rw [packPair_length,
          length_flatMap_wvec]; have := distArray_length_le hb scanFIn u
        have := hsav2_len u; omega)
  have hscanF := segBitScan_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hScan_w hn_w P colFreeA
    (fun x ↦ by dsimp only [colFreeA]; split_ifs <;> omega)
  have hp5_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, batchedExtSpace] at hS_w ⊢; omega) hscanF.2 hsav2_len
  have hp5_run : p5.run st4 (segBitScanRounds L + 2) = st5 := funext fun u ↦ by
    have h := hp5_res.1 u; rw [hscanF.1 u] at h; exact h
  have hp5_sp : p5.RespectsSpace st4 (segBitScanRounds L + 2) S :=
    MPCProtocol.respectsSpace_mono hp5_res.2 (by dsimp only [S, batchedExtSpace]; omega)
  have hR : 2 * segBitScanRounds L + 10 =
      1 + (3 + (1 + ((segBitScanRounds L + 2) + (1 + (segBitScanRounds L + 2))))) := by omega
  refine ⟨?_, ?_⟩
  · rw [hR]; unfold batchedLeftExtPhase1
    change (p0.seq 1 (p1.seq 3 (p2.seq 1 (p3.seq (segBitScanRounds L + 2)
      (p4.seq 1 p5))))).run init _ = st5
    rw [MPCProtocol.run_seq, hp0_run, MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run,
      MPCProtocol.run_seq, hp3_run, MPCProtocol.run_seq, hp4_run, hp5_run]
  · rw [hR]; unfold batchedLeftExtPhase1
    change (p0.seq 1 (p1.seq 3 (p2.seq 1 (p3.seq (segBitScanRounds L + 2)
      (p4.seq 1 p5))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp0_sp ?_
    rw [hp0_run]; refine MPCProtocol.respectsSpace_seq hp1_sp ?_
    rw [hp1_run]; refine MPCProtocol.respectsSpace_seq hp2_sp ?_
    rw [hp2_run]; refine MPCProtocol.respectsSpace_seq hp3_sp ?_
    rw [hp3_run]; refine MPCProtocol.respectsSpace_seq hp4_sp ?_
    rw [hp4_run]; exact hp5_sp

private theorem batchedLeftExtPhase2_spec {n m b B L w : ℕ}
    (hb : 0 < b) (hn : n ≤ m * b)
    (hS_w : batchedExtSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let rowOccA : Fin n → ℕ := fun x ↦ if blockSubPermCol P A x < n then 1 else 0
    let colFreeA : Fin n → ℕ := fun x ↦
      if ((A (P.blockOf x)).symm (P.localIdx x)).isSome then 0 else 1
    let sav2Vec : Fin n → WVec w 6 := fun x ↦
      wvec6 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P A x))
        (encodeNatWord w (colFreeA x))
        (encodeNatWord w (segExclRank P rowOccA x))
        (encodeNatWord w (segTotal P rowOccA (P.blockOf x)))
    let scanFOut : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (segExclRank P colFreeA x))
        (encodeNatWord w (segTotal P colFreeA (P.blockOf x)))
    let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b scanFOut u).flatMap WVec.toList)
        ((distArray b sav2Vec u).flatMap WVec.toList)
    let outVec : Fin n → WVec w 2 := fun x' ↦
      wvec2 (encodeNatWord w (extendLeftBlockDiag P A x').val)
        (encodeNatWord w (blockRowEmb P A x'))
    (∀ u : Fin m, (batchedLeftExtPhase2 n m b w).run st5 2 u =
      (distArray b outVec u).flatMap WVec.toList) ∧
    (batchedLeftExtPhase2 n m b w).RespectsSpace st5 2 (batchedExtSpace B L b) := by
  intro rowOccA colFreeA sav2Vec scanFOut st5 outVec
  let z := encodeNatWord w 0
  let S := batchedExtSpace B L b
  have hn_lt : n < 2 ^ w := by omega
  have hdiv_b : ∀ x : ℕ, x < n → x / b < m := fun x hx ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le hx hn)
  have hocc_spec := segRank_leftExt_occ P A
  have hfree_spec := segRank_leftExt_free P A
  let sav2W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b sav2Vec u).flatMap WVec.toList
  have hsav2_len : ∀ u, (sav2W u).length ≤ 6 * b := fun u ↦ by
    dsimp only [sav2W]; rw [length_flatMap_wvec]; have := distArray_length_le hb sav2Vec u; omega
  let emitFinal : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 3) := fun u mem ↦
    let (scanFW, sav2W') := unpackPair mem
    let scF := decodeStream 2 (by decide) (WVec.ofList? 2) scanFW
    let s2 := decodeStream 6 (by decide) (WVec.ofList? 6) sav2W'
    let occMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.1.toList.getD 0 z).val
      let sz := (p.1.1.toList.getD 1 z).val
      let aCol := (p.1.1.toList.getD 2 z).val
      let rRk := (p.1.1.toList.getD 4 z).val
      let kA := (p.1.1.toList.getD 5 z).val
      let dst := off + (sz - kA) + rRk
      if h : aCol < n ∧ dst / b < m then
        some (⟨dst / b, h.2⟩,
          wvec3 (encodeNatWord w dst) (encodeNatWord w aCol) (encodeNatWord w idx))
      else none
    let freeMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.1.toList.getD 0 z).val
      let cf := (p.1.1.toList.getD 3 z).val
      let fRk := (p.1.2.toList.getD 0 z).val
      let dst := off + fRk
      if h : cf = 1 ∧ dst / b < m then
        some (⟨dst / b, h.2⟩,
          wvec3 (encodeNatWord w dst) (encodeNatWord w idx) (encodeNatWord w n))
      else none
    occMsgs ++ freeMsgs
  let p6 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitFinal
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let triples := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    ((List.finRange (min b (n - v.val * b))).map fun off ↦
      let x' := v.val * b + off.val
      match triples.find? fun t ↦ decide ((t.toList.getD 0 z).val = x') with
      | some t => wvec2 (t.toList.getD 1 z) (t.toList.getD 2 z)
      | none => WVec.zero w 2).flatMap WVec.toList
  let occDst : Fin n → ℕ := fun x ↦
    P.blockStart (P.blockOf x) +
      (P.sizes[(P.blockOf x).val] - segTotal P rowOccA (P.blockOf x)) +
      segExclRank P rowOccA x
  let freeDst : Fin n → ℕ := fun x ↦
    P.blockStart (P.blockOf x) + segExclRank P colFreeA x
  have hoccDst_spec : ∀ (x : Fin n) (hlt_c : blockSubPermCol P A x < n),
      ∃ hlt : occDst x < n,
        extendLeftBlockDiag P A ⟨occDst x, hlt⟩ = ⟨blockSubPermCol P A x, hlt_c⟩ ∧
        blockRowEmb P A ⟨occDst x, hlt⟩ = x.val := by
    intro x hlt_c
    let t := P.blockOf x
    let r := P.localIdx x
    have hx_eq : P.globalIdx t r = x := (P.blockOf_spec x).2.2
    have hcol : blockSubPermCol P A (P.globalIdx t r) < n := hx_eq.symm ▸ hlt_c
    rw [blockSubPermCol_globalIdx] at hcol
    cases hAr : A t r with
    | none => rw [hAr, Option.elim_none] at hcol; omega
    | some c =>
      have hsp := hocc_spec.2 t r c hAr
      have htot := hocc_spec.1 t
      have hd_eq : occDst x =
          (P.globalIdx t ⟨(P.sizes[t.val]'t.isLt - (subPermNonzeros (A t)).length) +
            segExclRank P rowOccA (P.globalIdx t r), hsp.2.1⟩).val := by
        rw [BlockPartition.globalIdx_val]; dsimp only [occDst, Fin.val_mk]
        rw [hx_eq, htot]; dsimp only [t]; omega
      have hlt : occDst x < n := hd_eq ▸ (P.globalIdx t _).isLt
      have hfin : (⟨occDst x, hlt⟩ : Fin n) =
          P.globalIdx t ⟨(P.sizes[t.val]'t.isLt - (subPermNonzeros (A t)).length) +
            segExclRank P rowOccA (P.globalIdx t r), hsp.2.1⟩ := Fin.ext hd_eq
      refine ⟨hlt, ?_, ?_⟩
      · rw [hfin, (hsp.2.2 hsp.2.1).1]
        apply Fin.ext
        have hcol_x : blockSubPermCol P A x = (P.globalIdx t c).val := by
          have := congrArg (blockSubPermCol P A) hx_eq.symm
          rw [this, blockSubPermCol_globalIdx, hAr, Option.elim_some]
        exact hcol_x.symm
      · rw [hfin, (hsp.2.2 hsp.2.1).2, hx_eq]
  have hfreeDst_spec : ∀ x : Fin n, colFreeA x = 1 →
      ∃ hlt : freeDst x < n,
        extendLeftBlockDiag P A ⟨freeDst x, hlt⟩ = x ∧
        blockRowEmb P A ⟨freeDst x, hlt⟩ = n := by
    intro x hcf
    let t := P.blockOf x
    let c := P.localIdx x
    have hx_eq : P.globalIdx t c = x := (P.blockOf_spec x).2.2
    have hAc : (A t).symm c = none := by
      dsimp only [colFreeA] at hcf
      cases h : (A t).symm c with
      | none => rfl
      | some r => simp [t, c, h] at hcf
    have hsp := hfree_spec t c hAc
    have hlt_s : segExclRank P colFreeA (P.globalIdx t c) < P.sizes[t.val]'t.isLt :=
      lt_of_lt_of_le hsp.1 (Nat.sub_le ..)
    have hd_eq : freeDst x =
        (P.globalIdx t ⟨segExclRank P colFreeA (P.globalIdx t c), hlt_s⟩).val := by
      rw [BlockPartition.globalIdx_val]; dsimp only [freeDst, Fin.val_mk]; rw [hx_eq]
    have hlt : freeDst x < n := hd_eq ▸ (P.globalIdx t _).isLt
    have hfin : (⟨freeDst x, hlt⟩ : Fin n) =
        P.globalIdx t ⟨segExclRank P colFreeA (P.globalIdx t c), hlt_s⟩ := Fin.ext hd_eq
    refine ⟨hlt, ?_, ?_⟩
    · rw [hfin, (hsp.2 hlt_s).1, hx_eq]
    · rw [hfin, (hsp.2 hlt_s).2]
  have hemitFinal : ∀ u : Fin m, emitFinal u (st5 u) =
      (distArray b (fun x : Fin n ↦
        if h : blockSubPermCol P A x < n then
          have hlt := (hoccDst_spec x h).1
          some ((⟨occDst x / b, hdiv_b (occDst x) hlt⟩ : Fin m),
            wvec3 (encodeNatWord w (occDst x)) (encodeNatWord w (blockSubPermCol P A x))
              (encodeNatWord w x.val))
        else none) u).filterMap id ++
      (distArray b (fun x : Fin n ↦
        if h : colFreeA x = 1 then
          have hlt := (hfreeDst_spec x h).1
          some ((⟨freeDst x / b, hdiv_b (freeDst x) hlt⟩ : Fin m),
            wvec3 (encodeNatWord w (freeDst x)) (encodeNatWord w x.val) (encodeNatWord w n))
        else none) u).filterMap id := fun u ↦ by
    dsimp only [emitFinal, st5]
    have hlen_sf : ((distArray b scanFOut u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := distArray_length_le hb scanFOut u
      simp only [batchedExtSpace, segBitScanSpace_eq] at hS_w; omega
    rw [unpackPair_packPair hlen_sf, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    have hzip_dist : (distArray b sav2Vec u).zip (distArray b scanFOut u) =
        distArray b (fun x ↦ (sav2Vec x, scanFOut x)) u := by
      refine List.ext_getElem (by
          rw [List.length_zip, distArray_length_min hb, distArray_length_min hb,
            distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
      simp only [List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn]
    rw [hzip_dist, distArray_zipIdx hb]
    congr 1
    · rw [distArray_eq_filterMap, List.filterMap_filterMap, List.filterMap_filterMap]
      refine List.filterMap_congr fun x _ ↦ ?_
      by_cases hd : x.val / b = u.val
      · have hx_eq : u.val * b + x.val % b = x.val := by
          rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
        have hoff_lt : P.blockStart (P.blockOf x) < 2 ^ w :=
          lt_trans (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt) hn_lt
        have hsz_lt : P.sizes[(P.blockOf x).val] < 2 ^ w := by
          have := P.blockStart_add_size_le (P.blockOf x); omega
        have hkA_lt : segTotal P rowOccA (P.blockOf x) < 2 ^ w := by
          have := segTotal_le_size P rowOccA (fun y ↦ by dsimp only [rowOccA]; split_ifs <;> omega)
            (P.blockOf x)
          have := P.blockStart_add_size_le (P.blockOf x); omega
        have hrk_lt : segExclRank P rowOccA x < 2 ^ w := by
          have := segExclRank_add_le_segTotal P rowOccA x; omega
        simp only [hd, ↓reduceIte, Option.bind_some, hx_eq, sav2Vec, wvec6_getD_0, wvec6_getD_1,
          wvec6_getD_2, wvec6_getD_4, wvec6_getD_5, encodeNatWord_val hoff_lt,
          encodeNatWord_val hsz_lt, encodeNatWord_val hkA_lt, encodeNatWord_val hrk_lt,
          encodeNatWord_val (lt_of_le_of_lt (blockSubPermCol_le P A x) hn_lt), id_eq]
        by_cases hc : blockSubPermCol P A x < n
        · have hdv := hdiv_b (occDst x) (hoccDst_spec x hc).1
          simp only [hc, occDst, hdv, and_self, ↓reduceDIte]
        · simp only [hc, false_and, ↓reduceDIte]
      · simp [hd]
    · rw [distArray_eq_filterMap, List.filterMap_filterMap, List.filterMap_filterMap]
      refine List.filterMap_congr fun x _ ↦ ?_
      by_cases hd : x.val / b = u.val
      · have hx_eq : u.val * b + x.val % b = x.val := by
          rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
        have hoff_lt : P.blockStart (P.blockOf x) < 2 ^ w :=
          lt_trans (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt) hn_lt
        have hcf_lt : colFreeA x < 2 ^ w := by
          have : colFreeA x ≤ 1 := by dsimp only [colFreeA]; split_ifs <;> omega
          omega
        have hfrk_lt : segExclRank P colFreeA x < 2 ^ w := by
          have h1' := segExclRank_add_le_segTotal P colFreeA x
          have h2' := segTotal_le_size P colFreeA
            (fun y ↦ by dsimp only [colFreeA]; split_ifs <;> omega) (P.blockOf x)
          have h3' := P.blockStart_add_size_le (P.blockOf x); omega
        simp only [hd, ↓reduceIte, Option.bind_some, hx_eq, sav2Vec, scanFOut, wvec6_getD_0,
          wvec6_getD_3, wvec2_getD_0, encodeNatWord_val hoff_lt, encodeNatWord_val hcf_lt,
          encodeNatWord_val hfrk_lt, id_eq]
        by_cases hcf : colFreeA x = 1
        · have hdv := hdiv_b (freeDst x) (hfreeDst_spec x hcf).1
          simp only [hcf, freeDst, hdv, and_self, ↓reduceDIte]
        · simp only [hcf, false_and, ↓reduceDIte]
      · simp [hd]
  let recv6 : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emitFinal u (st5 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  let occAtV : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange n).filterMap fun x : Fin n ↦
      if h : blockSubPermCol P A x < n then
        if occDst x / b = v.val then
          some (wvec3 (encodeNatWord w (occDst x)) (encodeNatWord w (blockSubPermCol P A x))
            (encodeNatWord w x.val))
        else none
      else none
  let freeAtV : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange n).filterMap fun x : Fin n ↦
      if h : colFreeA x = 1 then
        if freeDst x / b = v.val then
          some (wvec3 (encodeNatWord w (freeDst x)) (encodeNatWord w x.val) (encodeNatWord w n))
        else none
      else none
  have hrecv6_perm : ∀ v, (recv6 v).Perm (occAtV v ++ freeAtV v) := fun v ↦ by
    dsimp only [recv6]
    simp_rw [hemitFinal, List.filterMap_append]
    refine (perm_flatMap_append _ _ (List.finRange m)).trans ?_
    have hocc_eq : ((List.finRange m).flatMap fun u ↦
        ((distArray b (fun x : Fin n ↦
          if h : blockSubPermCol P A x < n then
            have hlt := (hoccDst_spec x h).1
            some ((⟨occDst x / b, hdiv_b (occDst x) hlt⟩ : Fin m),
              wvec3 (encodeNatWord w (occDst x)) (encodeNatWord w (blockSubPermCol P A x))
                (encodeNatWord w x.val))
          else none) u).filterMap id).filterMap fun p ↦
            if p.1 = v then some p.2 else none) = occAtV v := by
      rw [← List.filterMap_flatMap, ← List.filterMap_flatMap, distArray_flatMap_eq hb hn,
        List.ofFn_eq_map, List.filterMap_map, List.filterMap_filterMap]
      refine List.filterMap_congr fun x _ ↦ ?_
      by_cases h : blockSubPermCol P A x < n
      · by_cases hd : occDst x / b = v.val <;> simp [h, hd, Fin.ext_iff]
      · simp [h]
    have hfree_eq : ((List.finRange m).flatMap fun u ↦
        ((distArray b (fun x : Fin n ↦
          if h : colFreeA x = 1 then
            have hlt := (hfreeDst_spec x h).1
            some ((⟨freeDst x / b, hdiv_b (freeDst x) hlt⟩ : Fin m),
              wvec3 (encodeNatWord w (freeDst x)) (encodeNatWord w x.val) (encodeNatWord w n))
          else none) u).filterMap id).filterMap fun p ↦
            if p.1 = v then some p.2 else none) = freeAtV v := by
      rw [← List.filterMap_flatMap, ← List.filterMap_flatMap, distArray_flatMap_eq hb hn,
        List.ofFn_eq_map, List.filterMap_map, List.filterMap_filterMap]
      refine List.filterMap_congr fun x _ ↦ ?_
      by_cases h : colFreeA x = 1
      · by_cases hd : freeDst x / b = v.val <;> simp [h, hd, Fin.ext_iff]
      · simp [h]
    rw [hocc_eq, hfree_eq]
  have htriple_spec : ∀ (v : Fin m) (tr : WVec w 3), tr ∈ recv6 v →
      ∃ x' : Fin n, x'.val / b = v.val ∧
        tr = wvec3 (encodeNatWord w x'.val)
          (encodeNatWord w (extendLeftBlockDiag P A x').val)
          (encodeNatWord w (blockRowEmb P A x')) := fun v tr hmem ↦ by
    rw [(hrecv6_perm v).mem_iff, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · dsimp only [occAtV] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨x, _, hx⟩
      by_cases h : blockSubPermCol P A x < n
      · by_cases hd : occDst x / b = v.val
        · simp only [h, hd, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hx
          rcases hoccDst_spec x h with ⟨hlt, hσ, hre⟩
          refine ⟨⟨occDst x, hlt⟩, hd, ?_⟩
          rw [← hx, hσ, hre]
        · simp [h, hd] at hx
      · simp [h] at hx
    · dsimp only [freeAtV] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨x, _, hx⟩
      by_cases h : colFreeA x = 1
      · by_cases hd : freeDst x / b = v.val
        · simp only [h, hd, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hx
          rcases hfreeDst_spec x h with ⟨hlt, hσ, hre⟩
          refine ⟨⟨freeDst x, hlt⟩, hd, ?_⟩
          rw [← hx, hσ, hre]
        · simp [h, hd] at hx
      · simp [h] at hx
  have hoccAtV_len : ∀ v, (occAtV v).length ≤ b := fun v ↦ by
    dsimp only [occAtV]
    have hkey_eq : ((List.finRange n).filterMap fun x : Fin n ↦
        if h : blockSubPermCol P A x < n then
          if occDst x / b = v.val then
            some (wvec3 (encodeNatWord w (occDst x)) (encodeNatWord w (blockSubPermCol P A x))
              (encodeNatWord w x.val))
          else none
        else none).length =
      ((List.finRange n).filterMap fun x : Fin n ↦
        if h : blockSubPermCol P A x < n then
          if occDst x / b = v.val then some (⟨occDst x % b, Nat.mod_lt _ hb⟩ : Fin b) else none
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x tl ih =>
        by_cases h : blockSubPermCol P A x < n
        · by_cases hd : occDst x / b = v.val
          · simp only [List.filterMap_cons, h, hd, ↓reduceDIte, ↓reduceIte, List.length_cons, ih]
          · simp only [List.filterMap_cons, h, hd, ↓reduceDIte, ↓reduceIte, ih]
        · simp only [List.filterMap_cons, h, ↓reduceDIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun x : Fin n ↦
        if h : blockSubPermCol P A x < n then
          if occDst x / b = v.val then some (⟨occDst x % b, Nat.mod_lt _ hb⟩ : Fin b) else none
        else none)
      (fun x₁ _ x₂ _ hEq hsome ↦ by
        by_cases hc1 : blockSubPermCol P A x₁ < n
        · by_cases hd1 : occDst x₁ / b = v.val
          · by_cases hc2 : blockSubPermCol P A x₂ < n
            · by_cases hd2 : occDst x₂ / b = v.val
              · simp only [hc1, hd1, hc2, hd2, ↓reduceDIte, ↓reduceIte, Option.some.injEq,
                  Fin.ext_iff] at hEq
                have heq : occDst x₁ = occDst x₂ := by
                  rw [← Nat.div_add_mod (occDst x₁) b, ← Nat.div_add_mod (occDst x₂) b, hd1, hd2,
                    hEq]
                have hre1 := (hoccDst_spec x₁ hc1).2.2
                have hre2 := (hoccDst_spec x₂ hc2).2.2
                have hfin : (⟨occDst x₁, (hoccDst_spec x₁ hc1).1⟩ : Fin n) =
                    ⟨occDst x₂, (hoccDst_spec x₂ hc2).1⟩ := Fin.ext heq
                rw [hfin] at hre1
                exact Fin.ext (hre1.symm.trans hre2)
              · simp [hc1, hd1, hc2, hd2] at hEq
            · simp [hc1, hd1, hc2] at hEq
          · simp [hc1, hd1] at hsome
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hfreeAtV_len : ∀ v, (freeAtV v).length ≤ b := fun v ↦ by
    dsimp only [freeAtV]
    have hkey_eq : ((List.finRange n).filterMap fun x : Fin n ↦
        if h : colFreeA x = 1 then
          if freeDst x / b = v.val then
            some (wvec3 (encodeNatWord w (freeDst x)) (encodeNatWord w x.val) (encodeNatWord w n))
          else none
        else none).length =
      ((List.finRange n).filterMap fun x : Fin n ↦
        if h : colFreeA x = 1 then
          if freeDst x / b = v.val then some (⟨freeDst x % b, Nat.mod_lt _ hb⟩ : Fin b) else none
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x tl ih =>
        by_cases h : colFreeA x = 1
        · by_cases hd : freeDst x / b = v.val
          · simp only [List.filterMap_cons, h, hd, ↓reduceDIte, ↓reduceIte, List.length_cons, ih]
          · simp only [List.filterMap_cons, h, hd, ↓reduceDIte, ↓reduceIte, ih]
        · simp only [List.filterMap_cons, h, ↓reduceDIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun x : Fin n ↦
        if h : colFreeA x = 1 then
          if freeDst x / b = v.val then some (⟨freeDst x % b, Nat.mod_lt _ hb⟩ : Fin b) else none
        else none)
      (fun x₁ _ x₂ _ hEq hsome ↦ by
        by_cases hc1 : colFreeA x₁ = 1
        · by_cases hd1 : freeDst x₁ / b = v.val
          · by_cases hc2 : colFreeA x₂ = 1
            · by_cases hd2 : freeDst x₂ / b = v.val
              · simp only [hc1, hd1, hc2, hd2, ↓reduceDIte, ↓reduceIte, Option.some.injEq,
                  Fin.ext_iff] at hEq
                have heq : freeDst x₁ = freeDst x₂ := by
                  rw [← Nat.div_add_mod (freeDst x₁) b, ← Nat.div_add_mod (freeDst x₂) b, hd1, hd2,
                    hEq]
                have hσ1 := (hfreeDst_spec x₁ hc1).2.1
                have hσ2 := (hfreeDst_spec x₂ hc2).2.1
                have hfin : (⟨freeDst x₁, (hfreeDst_spec x₁ hc1).1⟩ : Fin n) =
                    ⟨freeDst x₂, (hfreeDst_spec x₂ hc2).1⟩ := Fin.ext heq
                rw [hfin] at hσ1
                exact hσ1.symm.trans hσ2
              · simp [hc1, hd1, hc2, hd2] at hEq
            · simp [hc1, hd1, hc2] at hEq
          · simp [hc1, hd1] at hsome
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hrecv6_len : ∀ v, (recv6 v).length ≤ 2 * b := fun v ↦ by
    rw [(hrecv6_perm v).length_eq, List.length_append]
    have := hoccAtV_len v; have := hfreeAtV_len v; omega
  have hrecv6_mem : ∀ (v : Fin m) (x' : Fin n), x'.val / b = v.val →
      wvec3 (encodeNatWord w x'.val) (encodeNatWord w (extendLeftBlockDiag P A x').val)
        (encodeNatWord w (blockRowEmb P A x')) ∈ recv6 v := fun v x' hdiv ↦ by
    rw [(hrecv6_perm v).mem_iff, List.mem_append]
    let t := P.blockOf x'
    let r' := P.localIdx x'
    have hx'_eq : P.globalIdx t r' = x' := (P.blockOf_spec x').2.2
    let kA := (subPermNonzeros (A t)).length
    have hr'_lt : r'.val < P.sizes[t.val] := r'.isLt
    by_cases hge : P.sizes[t.val] - kA ≤ r'.val
    · left
      have hkA_le : kA ≤ P.sizes[t.val] :=
        le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..)
      let i : Fin kA := ⟨r'.val - (P.sizes[t.val] - kA), by omega⟩
      let r := compactLeftEmb (A t) i
      have hAr : A t r = some ((subPermNonzeros (A t))[i.val]).2 :=
        ((compactLeft_spec (A t)).2.1 i _).mpr ((compactLeft_spec (A t)).2.2 i)
      let x := P.globalIdx t r
      have hx_col : blockSubPermCol P A x < n := by
        dsimp only [x]; rw [blockSubPermCol_globalIdx, hAr, Option.elim_some]
        exact (P.globalIdx t _).isLt
      have hocc := hoccDst_spec x hx_col
      have hdst_eq : occDst x = x'.val := by
        have hcol_val : blockSubPermCol P A x =
            (P.globalIdx t ((subPermNonzeros (A t))[i.val]).2).val := by
          dsimp only [x]; rw [blockSubPermCol_globalIdx, hAr, Option.elim_some]
        have hσ_x' : extendLeftBlockDiag P A x' =
            P.globalIdx t ((subPermNonzeros (A t))[i.val]).2 := by
          have hstep := congrArg (extendLeftBlockDiag P A) hx'_eq.symm
          rw [hstep, extendLeftBlockDiag_globalIdx]
          congr 1
          have hr'_mk : r' = ⟨i.val + (P.sizes[t.val] - kA), by dsimp only [i]; omega⟩ :=
            Fin.ext (by dsimp only [i]; omega)
          rw [hr'_mk]
          exact ((extendLeftSubPerm_spec (compactLeftSubPerm (A t))
            (fun j ↦ ⟨((subPermNonzeros (A t))[j.val]).2,
              (compactLeft_spec (A t)).2.2 j⟩)).2.1 i _).mpr ((compactLeft_spec (A t)).2.2 i)
        have hσ_eq : extendLeftBlockDiag P A ⟨occDst x, hocc.1⟩ = extendLeftBlockDiag P A x' :=
          Fin.ext ((congrArg Fin.val hocc.2.1).trans
            (hcol_val.trans (congrArg Fin.val hσ_x').symm))
        exact congrArg Fin.val ((extendLeftBlockDiag P A).injective hσ_eq)
      dsimp only [occAtV]; rw [List.mem_filterMap]
      refine ⟨x, List.mem_finRange x, ?_⟩
      simp only [hx_col, hdst_eq, hdiv, ↓reduceDIte, ↓reduceIte]
      have hfin : (⟨occDst x, hocc.1⟩ : Fin n) = x' := Fin.ext hdst_eq
      rw [← hfin, hocc.2.1, hocc.2.2]
    · right
      have hlt : r'.val < P.sizes[t.val] - kA := by omega
      let c := extendLeftBlockDiag P A x'
      let cLoc := extendLeftSubPerm (compactLeftSubPerm (A t))
        (fun i ↦ ⟨((subPermNonzeros (A t))[i.val]).2, (compactLeft_spec (A t)).2.2 i⟩) r'
      have hc_eq : c = P.globalIdx t cLoc := by
        have hstep := congrArg (extendLeftBlockDiag P A) hx'_eq.symm
        exact hstep.trans (extendLeftBlockDiag_globalIdx P A t r')
      have hc_free : (A t).symm cLoc = none := by
        by_contra hne
        cases hsym : (A t).symm cLoc with
        | none => exact hne hsym
        | some r₀ =>
          have hAr₀ : A t r₀ = some cLoc := (A t).eq_some_iff.mp hsym
          have hr₀_rng : r₀ ∈ Set.range (compactLeftEmb (A t)) := by
            by_contra hnot; rw [(compactLeft_spec (A t)).1 r₀ hnot] at hAr₀; cases hAr₀
          rcases hr₀_rng with ⟨i, rfl⟩
          have hA'i : compactLeftSubPerm (A t) i = some cLoc :=
            ((compactLeft_spec (A t)).2.1 i cLoc).mp hAr₀
          have hσ_i := ((extendLeftSubPerm_spec (compactLeftSubPerm (A t))
            (fun j ↦ ⟨((subPermNonzeros (A t))[j.val]).2, (compactLeft_spec (A t)).2.2 j⟩)).2.1 i
              cLoc).mpr hA'i
          have hinj := (extendLeftSubPerm (compactLeftSubPerm (A t)) _).injective (hσ_i.trans rfl)
          have hv := congrArg Fin.val hinj; dsimp only [Fin.val_mk] at hv; omega
      have hcf : colFreeA c = 1 := by
        dsimp only [colFreeA]
        rw [hc_eq]
        have hblk : P.blockOf (P.globalIdx t cLoc) = t := P.blockOf_globalIdx t cLoc
        have hinj := P.globalIdx_inj (P.blockOf_spec (P.globalIdx t cLoc)).2.2
        have hcast : ∀ (t' : Fin P.sizes.length) (ht : t' = t) (u : Fin P.sizes[t'.val]),
            u.val = cLoc.val →
            (if ((A t').symm u).isSome then 0 else 1) = 1 := by
          intro t' ht u hu; subst ht; rw [Fin.ext hu]; simp [hc_free]
        exact hcast _ hblk _ hinj.2
      have hfr := hfreeDst_spec c hcf
      have hdst_eq : freeDst c = x'.val := by
        have h1' : extendLeftBlockDiag P A ⟨freeDst c, hfr.1⟩ = extendLeftBlockDiag P A x' :=
          hfr.2.1
        exact congrArg Fin.val ((extendLeftBlockDiag P A).injective h1')
      dsimp only [freeAtV]; rw [List.mem_filterMap]
      refine ⟨c, List.mem_finRange c, ?_⟩
      have hre_n : blockRowEmb P A x' = n := by
        have hstep := congrArg (blockRowEmb P A) hx'_eq.symm
        rw [hstep, blockRowEmb_globalIdx]; simp only [kA, hge, ↓reduceDIte]
      simp only [hcf, hdst_eq, hdiv, ↓reduceDIte, ↓reduceIte, hre_n, c]
  have hp6_run : p6.run st5 1 = fun v ↦ (recv6 v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emitFinal st5 v
  have hp6_sp : p6.RespectsSpace st5 1 S :=
    routeWVecMap_respectsSpace _ _ _
      (fun u ↦ by
        simp only [st5, S, batchedExtSpace, segBitScanSpace_eq]; rw [packPair_length,
          length_flatMap_wvec]; have := distArray_length_le hb scanFOut u
        have h2' := hsav2_len u; dsimp only [sav2W] at h2'; omega)
      (fun u ↦ by
        rw [hemitFinal u, List.length_append]
        exact le_trans (Nat.mul_le_mul_left 3
          (Nat.add_le_add
            (le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u))
            (le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u))))
          (by simp only [S, batchedExtSpace, segBitScanSpace_eq]; omega))
      (fun v ↦ by
        change 3 * (recv6 v).length ≤ S
        have := hrecv6_len v; simp only [S, batchedExtSpace, segBitScanSpace_eq]; omega)
  have hp7_run : p7.run (fun v ↦ (recv6 v).flatMap WVec.toList) 1 =
      fun v ↦ (distArray b outVec v).flatMap WVec.toList := funext fun v ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    dsimp only []
    congr 1
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, distArray_length_min hb])
      fun i h1' h2' ↦ ?_
    have hi_min : i < min b (n - v.val * b) := by simpa using h1'
    let x' : Fin n := ⟨v.val * b + i, by omega⟩
    have hdiv_x' : x'.val / b = v.val := by
      have : i < b := by omega
      dsimp only [x']; rw [mul_comm v.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt this]; omega
    rw [List.getElem_map, List.getElem_finRange]
    have hdt : (distArray b outVec v)[i]'h2' = outVec x' := by
      simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn, x']
    rw [hdt]
    have hfind : (recv6 v).find? (fun t ↦ decide ((t.toList.getD 0 z).val = x'.val)) =
        some (wvec3 (encodeNatWord w x'.val)
          (encodeNatWord w (extendLeftBlockDiag P A x').val)
          (encodeNatWord w (blockRowEmb P A x'))) := by
      cases hf : (recv6 v).find? (fun t ↦ decide ((t.toList.getD 0 z).val = x'.val)) with
      | none =>
        have hmem := hrecv6_mem v x' hdiv_x'
        have hfalse := List.find?_eq_none.mp hf _ hmem
        rw [wvec3_getD_0, encodeNatWord_val (lt_trans x'.isLt hn_lt)] at hfalse
        simp at hfalse
      | some tr =>
        have hmem := List.mem_of_find?_eq_some hf
        have hkey : (tr.toList.getD 0 z).val = x'.val := by
          have := List.find?_some hf; simpa using this
        rcases htriple_spec v tr hmem with ⟨y', _, rfl⟩
        rw [wvec3_getD_0, encodeNatWord_val (lt_trans y'.isLt hn_lt)] at hkey
        have hy_eq : y' = x' := Fin.ext hkey
        rw [hy_eq]
    dsimp only [Fin.val_cast, Fin.val_mk]
    rw [hfind]; dsimp only []
    rw [wvec3_getD_1, wvec3_getD_2]
  have hp7_sp : p7.RespectsSpace (fun v ↦ (recv6 v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        rw [length_flatMap_wvec]; have := hrecv6_len v
        simp only [S, batchedExtSpace, segBitScanSpace_eq]; omega)
      (fun v ↦ by
        have h' := congrFun hp7_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb outVec v
        simp only [S, batchedExtSpace, segBitScanSpace_eq]; omega)
  refine ⟨fun u ↦ ?_, ?_⟩
  · unfold batchedLeftExtPhase2
    change (p6.seq 1 p7).run st5 (1 + 1) u = _
    rw [MPCProtocol.run_seq, hp6_run, hp7_run]
  · unfold batchedLeftExtPhase2
    change (p6.seq 1 p7).RespectsSpace st5 (1 + 1) S
    refine MPCProtocol.respectsSpace_seq hp6_sp ?_
    rw [hp6_run]; exact hp7_sp

/-- Exact correctness and space bound for `buildBatchedLeftExtProto`. -/
theorem buildBatchedLeftExt_correct_and_space {n m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : batchedExtSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let inVec : Fin n → WVec w 3 := fun x ↦
      wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P A x))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b inVec u).flatMap WVec.toList
    let outVec : Fin n → WVec w 2 := fun x' ↦
      wvec2 (encodeNatWord w (extendLeftBlockDiag P A x').val)
        (encodeNatWord w (blockRowEmb P A x'))
    (∀ u : Fin m, (buildBatchedLeftExtProto n m b B L w).run init (batchedExtRounds L) u =
      (distArray b outVec u).flatMap WVec.toList) ∧
    (buildBatchedLeftExtProto n m b B L w).RespectsSpace init (batchedExtRounds L)
      (batchedExtSpace B L b) := by
  intro inVec init outVec
  have h1 := batchedLeftExtPhase1_spec hb hB hL hmL hn h2 hL_w hB_w hS_w hn_w P A
  have h2' := batchedLeftExtPhase2_spec hb hn hS_w hn_w P A
  have hR : batchedExtRounds L = (2 * segBitScanRounds L + 10) + 2 := rfl
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold buildBatchedLeftExtProto
    rw [MPCProtocol.run_seq, h1.1]; exact h2'.1 u
  · rw [hR]; unfold buildBatchedLeftExtProto
    refine MPCProtocol.respectsSpace_seq h1.2 ?_
    rw [h1.1]; exact h2'.2

end BuildBatchedLeftExt

end Papers.arxiv_2404_13486
