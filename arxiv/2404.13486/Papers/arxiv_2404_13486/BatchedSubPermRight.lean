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

public import Papers.arxiv_2404_13486.BatchedSubPermLeft

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Batched Block-Diagonal Right Permutation Extension Protocol

This module implements the sorting-free `(8 * L + 50)`-round deterministic MPC protocol
`buildBatchedRightExtProto` computing `(extendRightBlockDiag P B, blockColEmb P B)` in parallel
across all blocks of a `BlockPartition n` using two calls to `segBitScanProto`.

## Main definitions

- `buildBatchedRightExtProto`: `(8 * L + 50)`-round deterministic MPC protocol building
  `(extendRightBlockDiag P B, blockColEmb P B)` in `distArray b`.

## Main results

- `buildBatchedRightExt_correct_and_space`: exact correctness and local space bound for
  `buildBatchedRightExtProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section BuildBatchedRightExt

private def batchedRightExtPhase1 (n m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let emitColB : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    ((decodeStream 3 (by decide) (WVec.ofList? 3) mem).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let c := (p.1.toList.getD 2 z).val
      if h : c < n ∧ c / b < m then
        some (⟨c / b, h.2⟩, wvec2 (encodeNatWord w c) (encodeNatWord w idx))
      else none
  let p1 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitColB).withSaved 1
  let p2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (recvW, origW) := unpackPair mem
    let occPairs := decodeStream 2 (by decide) (WVec.ofList? 2) recvW
    let orig := decodeStream 3 (by decide) (WVec.ofList? 3) origW
    let scanIn := orig.zipIdx.map fun p ↦
      let idx := u.val * b + p.2
      let co := if occPairs.any fun q ↦ decide ((q.toList.getD 0 z).val = idx) then 1 else 0
      wvec3 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) (encodeNatWord w co)
    let saved1 := orig.zipIdx.map fun p ↦
      let idx := u.val * b + p.2
      let src := match occPairs.find? fun q ↦ decide ((q.toList.getD 0 z).val = idx) with
        | some q => q.toList.getD 1 z
        | none => encodeNatWord w n
      wvec4 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) (p.1.toList.getD 2 z) src
    packPair w (scanIn.flatMap WVec.toList) (saved1.flatMap WVec.toList)
  let p3 : MPCProtocol m (Fin (2 ^ w)) :=
    (segBitScanProto m b B L w).withSaved (segBitScanRounds L)
  let p4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, sav1W) := unpackPair mem
    let sc := decodeStream 2 (by decide) (WVec.ofList? 2) scanW
    let s1 := decodeStream 4 (by decide) (WVec.ofList? 4) sav1W
    let scanIn := s1.map fun v ↦
      let c := (v.toList.getD 2 z).val
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (encodeNatWord w (if c < n then 0 else 1))
    let saved2 := (s1.zip sc).map fun q ↦
      wvec6 (q.1.toList.getD 0 z) (q.1.toList.getD 1 z) (q.1.toList.getD 2 z)
        (q.1.toList.getD 3 z) (q.2.toList.getD 0 z) (q.2.toList.getD 1 z)
    packPair w (scanIn.flatMap WVec.toList) (saved2.flatMap WVec.toList)
  let p5 : MPCProtocol m (Fin (2 ^ w)) :=
    (segBitScanProto m b B L w).withSaved (segBitScanRounds L)
  let rScan := segBitScanRounds L + 2
  p0.seq 1 (p1.seq 3 (p2.seq 1 (p3.seq rScan (p4.seq 1 p5))))

private def batchedRightExtPhase2 (n m b w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let emitFinal : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 3) := fun u mem ↦
    let (scanFW, sav2W) := unpackPair mem
    let scF := decodeStream 2 (by decide) (WVec.ofList? 2) scanFW
    let s2 := decodeStream 6 (by decide) (WVec.ofList? 6) sav2W
    let occPermMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let off := (p.1.1.toList.getD 0 z).val
      let src := (p.1.1.toList.getD 3 z).val
      let cRk := (p.1.1.toList.getD 4 z).val
      let dstCol := off + cRk
      if h : src < n ∧ src / b < m then
        some (⟨src / b, h.2⟩,
          wvec3 (encodeNatWord w 0) (encodeNatWord w src) (encodeNatWord w dstCol))
      else none
    let freePermMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.1.toList.getD 0 z).val
      let bCol := (p.1.1.toList.getD 2 z).val
      let kB := (p.1.1.toList.getD 5 z).val
      let fRk := (p.1.2.toList.getD 0 z).val
      let dstCol := off + kB + fRk
      if h : n ≤ bCol ∧ idx / b < m then
        some (⟨idx / b, h.2⟩,
          wvec3 (encodeNatWord w 0) (encodeNatWord w idx) (encodeNatWord w dstCol))
      else none
    let colEmbMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.1.toList.getD 0 z).val
      let src := (p.1.1.toList.getD 3 z).val
      let cRk := (p.1.1.toList.getD 4 z).val
      let y' := off + cRk
      if h : src < n ∧ y' / b < m then
        some (⟨y' / b, h.2⟩,
          wvec3 (encodeNatWord w 1) (encodeNatWord w y') (encodeNatWord w idx))
      else none
    occPermMsgs ++ (freePermMsgs ++ colEmbMsgs)
  let p6 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitFinal
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let triples := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    ((List.finRange (min b (n - v.val * b))).map fun off ↦
      let x := v.val * b + off.val
      let sigW := match triples.find? fun t ↦
          decide ((t.toList.getD 0 z).val = 0 ∧ (t.toList.getD 1 z).val = x) with
        | some t => t.toList.getD 2 z
        | none => z
      let embW := match triples.find? fun t ↦
          decide ((t.toList.getD 0 z).val = 1 ∧ (t.toList.getD 1 z).val = x) with
        | some t => t.toList.getD 2 z
        | none => encodeNatWord w n
      wvec2 sigW embW).flatMap WVec.toList
  p6.seq 1 p7

/-- Sorting-free `(8 * L + 50)`-round deterministic MPC protocol computing
`(extendRightBlockDiag P B, blockColEmb P B)` in `distArray b` across all blocks of `P` in
parallel. -/
def buildBatchedRightExtProto (n m b B L w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  (batchedRightExtPhase1 n m b B L w).seq (2 * segBitScanRounds L + 10)
    (batchedRightExtPhase2 n m b w)

private lemma perm_flatMap_append3 {α β : Type*} (f g h : α → List β) (L : List α) :
    (L.flatMap fun u ↦ f u ++ (g u ++ h u)).Perm (L.flatMap f ++ (L.flatMap g ++ L.flatMap h)) := by
  have h2 : ∀ (p q : α → List β) (l : List α),
      (l.flatMap fun u ↦ p u ++ q u).Perm (l.flatMap p ++ l.flatMap q) := by
    intro p q l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons]
      rw [List.append_assoc]
      refine (List.Perm.append_left _ (List.Perm.append_left _ ih)).trans ?_
      rw [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  exact (h2 f (fun u ↦ g u ++ h u) L).trans (List.Perm.append_left _ (h2 g h L))

private noncomputable def blockSrcRow {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (y : Fin n) : ℕ :=
  Option.elim ((B (P.blockOf y)).symm (P.localIdx y)) n fun r ↦ (P.globalIdx (P.blockOf y) r).val

private lemma blockSrcRow_le {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (y : Fin n) :
    blockSrcRow P B y ≤ n := by
  unfold blockSrcRow
  cases (B (P.blockOf y)).symm (P.localIdx y) with
  | none => exact le_rfl
  | some r => exact le_of_lt (P.globalIdx (P.blockOf y) r).isLt

private lemma blockSrcRow_lt_iff {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (y : Fin n) :
    blockSrcRow P B y < n ↔ ((B (P.blockOf y)).symm (P.localIdx y)).isSome := by
  unfold blockSrcRow
  cases h : (B (P.blockOf y)).symm (P.localIdx y) with
  | none => simp
  | some r => simp [(P.globalIdx (P.blockOf y) r).isLt]

private lemma blockSrcRow_eq_iff {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) (x y : Fin n) :
    blockSubPermCol P B x = y.val ↔ blockSrcRow P B y = x.val := by
  have hx := (P.blockOf_spec x).2.2
  have hy := (P.blockOf_spec y).2.2
  constructor
  · intro hcol
    have hcol' : blockSubPermCol P B (P.globalIdx (P.blockOf x) (P.localIdx x)) = y.val :=
      hx.symm ▸ hcol
    rw [blockSubPermCol_globalIdx] at hcol'
    cases hBx : B (P.blockOf x) (P.localIdx x) with
    | none => rw [hBx, Option.elim_none] at hcol'; have := y.isLt; omega
    | some c =>
      rw [hBx, Option.elim_some] at hcol'
      have hy_eq : P.globalIdx (P.blockOf x) c = y := Fin.ext hcol'
      have hblk : P.blockOf y = P.blockOf x := by rw [← hy_eq, P.blockOf_globalIdx]
      have hinj := P.globalIdx_inj (hy.trans hy_eq.symm)
      unfold blockSrcRow
      have hcast : ∀ (t₁ t₂ : Fin P.sizes.length) (ht : t₁ = t₂) (u₁ : Fin P.sizes[t₁.val])
          (u₂ : Fin P.sizes[t₂.val]), u₁.val = u₂.val →
          Option.elim ((B t₁).symm u₁) n (fun r ↦ (P.globalIdx t₁ r).val) =
            Option.elim ((B t₂).symm u₂) n (fun r ↦ (P.globalIdx t₂ r).val) := by
        intro t₁ t₂ ht u₁ u₂ hu; subst ht; rw [Fin.ext hu]
      rw [hcast _ _ hblk _ c hinj.2, (B (P.blockOf x)).eq_some_iff.mpr hBx, Option.elim_some]
      exact congrArg Fin.val hx
  · intro hsrc
    unfold blockSrcRow at hsrc
    cases hBy : (B (P.blockOf y)).symm (P.localIdx y) with
    | none => rw [hBy, Option.elim_none] at hsrc; have := x.isLt; omega
    | some r =>
      rw [hBy, Option.elim_some] at hsrc
      have hx_eq : P.globalIdx (P.blockOf y) r = x := Fin.ext hsrc
      have hBw : B (P.blockOf y) r = some (P.localIdx y) := (B (P.blockOf y)).eq_some_iff.mp hBy
      rw [← hx_eq, blockSubPermCol_globalIdx, hBw, Option.elim_some]
      exact congrArg Fin.val hy

private theorem batchedRightExtPhase1_spec {n m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : batchedExtSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n)
    (Bm : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let colOccB : Fin n → ℕ := fun x ↦
      if ((Bm (P.blockOf x)).symm (P.localIdx x)).isSome then 1 else 0
    let rowFreeB : Fin n → ℕ := fun x ↦ if blockSubPermCol P Bm x < n then 0 else 1
    let inVec : Fin n → WVec w 3 := fun x ↦
      wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P Bm x))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b inVec u).flatMap WVec.toList
    let sav2Vec : Fin n → WVec w 6 := fun x ↦
      wvec6 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P Bm x))
        (encodeNatWord w (blockSrcRow P Bm x))
        (encodeNatWord w (segExclRank P colOccB x))
        (encodeNatWord w (segTotal P colOccB (P.blockOf x)))
    let scanFOut : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (segExclRank P rowFreeB x))
        (encodeNatWord w (segTotal P rowFreeB (P.blockOf x)))
    let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b scanFOut u).flatMap WVec.toList)
        ((distArray b sav2Vec u).flatMap WVec.toList)
    (batchedRightExtPhase1 n m b B L w).run init (2 * segBitScanRounds L + 10) = st5 ∧
    (batchedRightExtPhase1 n m b B L w).RespectsSpace init (2 * segBitScanRounds L + 10)
      (batchedExtSpace B L b) := by
  intro colOccB rowFreeB inVec init sav2Vec scanFOut st5
  let z := encodeNatWord w 0
  let S := batchedExtSpace B L b
  have h1 : 1 < 2 ^ w := by omega
  have hn_lt : n < 2 ^ w := by omega
  have hScan_w : segBitScanSpace B L b < 2 ^ w := by
    simp only [batchedExtSpace_eq, segBitScanSpace_eq] at hS_w ⊢; omega
  have hdiv_b : ∀ x : ℕ, x < n → x / b < m := fun x hx ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le hx hn)
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦ packPair w mem mem
  let emitColB : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun u mem ↦
    ((decodeStream 3 (by decide) (WVec.ofList? 3) mem).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let c := (p.1.toList.getD 2 z).val
      if h : c < n ∧ c / b < m then
        some (⟨c / b, h.2⟩, wvec2 (encodeNatWord w c) (encodeNatWord w idx))
      else none
  let p1 : MPCProtocol m (Fin (2 ^ w)) := (routeWVecMap emitColB).withSaved 1
  let p2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (recvW, origW) := unpackPair mem
    let occPairs := decodeStream 2 (by decide) (WVec.ofList? 2) recvW
    let orig := decodeStream 3 (by decide) (WVec.ofList? 3) origW
    let scanIn := orig.zipIdx.map fun p ↦
      let idx := u.val * b + p.2
      let co := if occPairs.any fun q ↦ decide ((q.toList.getD 0 z).val = idx) then 1 else 0
      wvec3 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) (encodeNatWord w co)
    let saved1 := orig.zipIdx.map fun p ↦
      let idx := u.val * b + p.2
      let src := match occPairs.find? fun q ↦ decide ((q.toList.getD 0 z).val = idx) with
        | some q => q.toList.getD 1 z
        | none => encodeNatWord w n
      wvec4 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) (p.1.toList.getD 2 z) src
    packPair w (scanIn.flatMap WVec.toList) (saved1.flatMap WVec.toList)
  let p3 : MPCProtocol m (Fin (2 ^ w)) :=
    (segBitScanProto m b B L w).withSaved (segBitScanRounds L)
  let p4 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, sav1W) := unpackPair mem
    let sc := decodeStream 2 (by decide) (WVec.ofList? 2) scanW
    let s1 := decodeStream 4 (by decide) (WVec.ofList? 4) sav1W
    let scanIn := s1.map fun v ↦
      let c := (v.toList.getD 2 z).val
      wvec3 (v.toList.getD 0 z) (v.toList.getD 1 z) (encodeNatWord w (if c < n then 0 else 1))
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
      (fun u ↦ by have := hinit_len u; simp only [S, batchedExtSpace_eq, segBitScanSpace_eq]; omega)
      (fun u ↦ by
        simp only [S, batchedExtSpace_eq, segBitScanSpace_eq]; rw [packPair_length]
        have := hinit_len u; omega)
  have hemitColB : ∀ u, emitColB u (init u) = (distArray b (fun x : Fin n ↦
      let c := blockSubPermCol P Bm x
      if hc : c < n then
        some ((⟨c / b, hdiv_b c hc⟩ : Fin m), wvec2 (encodeNatWord w c) (encodeNatWord w x.val))
      else none) u).filterMap id := fun u ↦ by
    dsimp only [emitColB, init]
    rw [decodeStream_wvec (by decide), distArray_zipIdx hb inVec u, distArray_eq_filterMap,
      List.filterMap_filterMap, List.filterMap_filterMap]
    refine List.filterMap_congr fun x _ ↦ ?_
    by_cases hd : x.val / b = u.val
    · have hx_eq : u.val * b + x.val % b = x.val := by
        rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
      simp only [hd, ↓reduceIte, Option.bind_some, hx_eq, inVec, wvec3_getD_2,
        encodeNatWord_val (lt_of_le_of_lt (blockSubPermCol_le P Bm x) hn_lt), id_eq]
      by_cases hc : blockSubPermCol P Bm x < n
      · have hdiv := hdiv_b _ hc
        simp only [hc, hdiv, and_self, ↓reduceDIte]
      · simp only [hc, false_and, ↓reduceDIte]
    · simp [hd]
  let recvColB : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange n).filterMap fun x : Fin n ↦
      let c := blockSubPermCol P Bm x
      if c < n ∧ c / b = v.val then
        some (wvec2 (encodeNatWord w c) (encodeNatWord w x.val))
      else none
  have hrecvColB_eq : ∀ v,
      ((List.finRange m).flatMap fun u ↦
        (emitColB u (init u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      recvColB v := fun v ↦ by
    simp_rw [hemitColB]
    rw [← List.filterMap_flatMap]
    have hflat : ((List.finRange m).flatMap fun u ↦
        (distArray b (fun x : Fin n ↦
          let c := blockSubPermCol P Bm x
          if hc : c < n then
            some ((⟨c / b, hdiv_b c hc⟩ : Fin m),
              wvec2 (encodeNatWord w c) (encodeNatWord w x.val))
          else none) u).filterMap id) =
        (List.finRange n).filterMap fun x : Fin n ↦
          let c := blockSubPermCol P Bm x
          if hc : c < n then
            some ((⟨c / b, hdiv_b c hc⟩ : Fin m),
              wvec2 (encodeNatWord w c) (encodeNatWord w x.val))
          else none := by
      rw [← List.filterMap_flatMap, distArray_flatMap_eq hb hn, List.ofFn_eq_map,
        List.filterMap_map]
      rfl
    rw [hflat, List.filterMap_filterMap]
    refine List.filterMap_congr fun x _ ↦ ?_
    by_cases hc : blockSubPermCol P Bm x < n
    · by_cases hd : blockSubPermCol P Bm x / b = v.val <;> simp [hc, hd, Fin.ext_iff]
    · simp [hc]
  have hrecvColB_len : ∀ v, (recvColB v).length ≤ b := fun v ↦ by
    dsimp only [recvColB]
    have hkey_eq : ((List.finRange n).filterMap fun x : Fin n ↦
        if blockSubPermCol P Bm x < n ∧ blockSubPermCol P Bm x / b = v.val then
          some (wvec2 (encodeNatWord w (blockSubPermCol P Bm x)) (encodeNatWord w x.val))
        else none).length =
      ((List.finRange n).filterMap fun x : Fin n ↦
        if blockSubPermCol P Bm x < n ∧ blockSubPermCol P Bm x / b = v.val then
          some (⟨blockSubPermCol P Bm x % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x tl ih =>
        by_cases hc : blockSubPermCol P Bm x < n ∧ blockSubPermCol P Bm x / b = v.val
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceIte, List.length_cons, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun x : Fin n ↦
        if blockSubPermCol P Bm x < n ∧ blockSubPermCol P Bm x / b = v.val then
          some (⟨blockSubPermCol P Bm x % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun x₁ _ x₂ _ hEq hsome ↦ by
        by_cases hc1 : blockSubPermCol P Bm x₁ < n ∧ blockSubPermCol P Bm x₁ / b = v.val
        · by_cases hc2 : blockSubPermCol P Bm x₂ < n ∧ blockSubPermCol P Bm x₂ / b = v.val
          · simp only [hc1, hc2, and_self, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have heq : blockSubPermCol P Bm x₁ = blockSubPermCol P Bm x₂ := by
              rw [← Nat.div_add_mod (blockSubPermCol P Bm x₁) b,
                ← Nat.div_add_mod (blockSubPermCol P Bm x₂) b, hc1.2, hc2.2, hEq]
            exact blockSubPermCol_inj P Bm hc1.1 heq
          · simp [hc1, hc2] at hEq
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hp1_in_sp : (routeWVecMap emitColB).RespectsSpace init 1 (3 * b) :=
    routeWVecMap_respectsSpace _ _ _ hinit_len
      (fun u ↦ by
        rw [hemitColB u]
        exact le_trans (Nat.mul_le_mul_left 2
          (le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u))) (by omega))
      (fun v ↦ by rw [hrecvColB_eq v]; have := hrecvColB_len v; omega)
  have hp1_res := MPCProtocol.withSaved_run_and_space h1
    (by simp only [batchedExtSpace_eq, segBitScanSpace_eq] at hS_w; omega) hp1_in_sp hinit_len
  let st1 : Fin m → List (Fin (2 ^ w)) := fun v ↦
    packPair w ((recvColB v).flatMap WVec.toList) (init v)
  have hp1_run : p1.run st0 3 = st1 := funext fun v ↦ by
    have h := hp1_res.1 v; rw [routeWVecMap_run, hrecvColB_eq v] at h; exact h
  have hp1_sp : p1.RespectsSpace st0 3 S :=
    MPCProtocol.respectsSpace_mono hp1_res.2
      (by simp only [S, batchedExtSpace_eq, segBitScanSpace_eq]; omega)
  have hcolB_mem_iff : ∀ (u : Fin m) (y : Fin n) (q : WVec w 2), y.val / b = u.val →
      ((q ∈ recvColB u ∧ (q.toList.getD 0 z).val = y.val) ↔
        (blockSrcRow P Bm y < n ∧
          q = wvec2 (encodeNatWord w y.val) (encodeNatWord w (blockSrcRow P Bm y)))) := by
    intro u y q hdiv
    simp only [recvColB, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨⟨x, hx⟩, hqy⟩
      split_ifs at hx with hc
      cases hx
      rw [wvec2_getD_0, encodeNatWord_val (lt_trans hc.1 hn_lt)] at hqy
      have hsrc := (blockSrcRow_eq_iff P Bm x y).mp hqy
      exact ⟨hsrc ▸ x.isLt, by rw [hqy, hsrc]⟩
    · rintro ⟨hlt, rfl⟩
      let x : Fin n := ⟨blockSrcRow P Bm y, hlt⟩
      have hcol : blockSubPermCol P Bm x = y.val := (blockSrcRow_eq_iff P Bm x y).mpr rfl
      refine ⟨⟨x, ?_⟩, ?_⟩
      · simp only [hcol, y.isLt, hdiv, and_self, ↓reduceIte]; rfl
      · rw [wvec2_getD_0, encodeNatWord_val (lt_trans y.isLt hn_lt)]
  have hcolB_any_iff : ∀ (u : Fin m) (y : Fin n), y.val / b = u.val →
      ((recvColB u).any (fun q ↦ decide ((q.toList.getD 0 z).val = y.val)) = true ↔
        ((Bm (P.blockOf y)).symm (P.localIdx y)).isSome) := fun u y hdiv ↦ by
    rw [List.any_eq_true, ← blockSrcRow_lt_iff P Bm y]
    constructor
    · rintro ⟨q, hmem, hdec⟩
      exact ((hcolB_mem_iff u y q hdiv).mp ⟨hmem, of_decide_eq_true hdec⟩).1
    · intro hlt
      let q := wvec2 (encodeNatWord w y.val) (encodeNatWord w (blockSrcRow P Bm y))
      have hq := (hcolB_mem_iff u y q hdiv).mpr ⟨hlt, rfl⟩
      exact ⟨q, hq.1, decide_eq_true hq.2⟩
  have hcolB_find : ∀ (u : Fin m) (y : Fin n), y.val / b = u.val →
      (match (recvColB u).find? fun q ↦ decide ((q.toList.getD 0 z).val = y.val) with
        | some q => q.toList.getD 1 z
        | none => encodeNatWord w n) = encodeNatWord w (blockSrcRow P Bm y) := fun u y hdiv ↦ by
    cases hf : (recvColB u).find? fun q ↦ decide ((q.toList.getD 0 z).val = y.val) with
    | some q =>
      have hq := (hcolB_mem_iff u y q hdiv).mp
        ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
      dsimp only []
      rw [hq.2, wvec2_getD_1]
    | none =>
      have hge : ¬ blockSrcRow P Bm y < n := by
        intro hlt
        let q := wvec2 (encodeNatWord w y.val) (encodeNatWord w (blockSrcRow P Bm y))
        have hq := (hcolB_mem_iff u y q hdiv).mpr ⟨hlt, rfl⟩
        have hfalse := List.find?_eq_none.mp hf q hq.1
        rw [hq.2] at hfalse; simp at hfalse
      have heq : blockSrcRow P Bm y = n :=
        le_antisymm (blockSrcRow_le P Bm y) (Nat.le_of_not_lt hge)
      rw [heq]
  let scanBIn : Fin n → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (colOccB x))
  let sav1Vec : Fin n → WVec w 4 := fun x ↦
    wvec4 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (blockSubPermCol P Bm x))
      (encodeNatWord w (blockSrcRow P Bm x))
  let sav1W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b sav1Vec u).flatMap WVec.toList
  have hsav1_len : ∀ u, (sav1W u).length ≤ 4 * b := fun u ↦ by
    dsimp only [sav1W]; rw [length_flatMap_wvec]; have := distArray_length_le hb sav1Vec u; omega
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b scanBIn u).flatMap WVec.toList) (sav1W u)
  have hp2_run : p2.run st1 1 = st2 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st1, st2, init, sav1W]
    have hlen_r : ((recvColB u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := hrecvColB_len u
      simp only [batchedExtSpace_eq, segBitScanSpace_eq] at hS_w; omega
    rw [unpackPair_packPair hlen_r, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    congr 1
    · congr 1
      rw [distArray_zipIdx hb inVec u, distArray_eq_filterMap, List.map_filterMap]
      refine List.filterMap_congr fun x _ ↦ ?_
      by_cases hd : x.val / b = u.val
      · have hx_eq : u.val * b + x.val % b = x.val := by
          rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
        simp only [hd, ↓reduceIte, Option.map_some, hx_eq, inVec, scanBIn, colOccB, wvec3_getD_0,
          wvec3_getD_1]
        by_cases hs : ((Bm (P.blockOf x)).symm (P.localIdx x)).isSome
        · have ht := (hcolB_any_iff u x hd).mpr hs
          simp only [ht, hs, ↓reduceIte]
        · have hf : (recvColB u).any (fun q ↦ decide ((q.toList.getD 0 z).val = x.val)) = false :=
            Bool.eq_false_iff.mpr fun ht ↦ hs ((hcolB_any_iff u x hd).mp ht)
          simp only [hf, hs, Bool.false_eq_true, ↓reduceIte]
      · simp [hd]
    · congr 1
      rw [distArray_zipIdx hb inVec u, distArray_eq_filterMap, List.map_filterMap]
      refine List.filterMap_congr fun x _ ↦ ?_
      by_cases hd : x.val / b = u.val
      · have hx_eq : u.val * b + x.val % b = x.val := by
          rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
        simp only [hd, ↓reduceIte, Option.map_some, hx_eq, inVec, sav1Vec, wvec3_getD_0,
          wvec3_getD_1, wvec3_getD_2, hcolB_find u x hd]
      · simp [hd]
  have hp2_sp : p2.RespectsSpace st1 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st1, S]; simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length,
          length_flatMap_wvec]; have := hrecvColB_len u; have := hinit_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp2_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2, S]; simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length,
          length_flatMap_wvec]; have := distArray_length_le hb scanBIn u
        have := hsav1_len u; omega)
  have hscanB := segBitScan_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hScan_w hn_w P colOccB
    (fun x ↦ by dsimp only [colOccB]; split_ifs <;> omega)
  have hp3_res := MPCProtocol.withSaved_run_and_space h1
    (by simp only [batchedExtSpace_eq] at hS_w ⊢; omega) hscanB.2 hsav1_len
  let scanBOut : Fin n → WVec w 2 := fun x ↦
    wvec2 (encodeNatWord w (segExclRank P colOccB x))
      (encodeNatWord w (segTotal P colOccB (P.blockOf x)))
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b scanBOut u).flatMap WVec.toList) (sav1W u)
  have hp3_run : p3.run st2 (segBitScanRounds L + 2) = st3 := funext fun u ↦ by
    have h := hp3_res.1 u; rw [hscanB.1 u] at h; exact h
  have hp3_sp : p3.RespectsSpace st2 (segBitScanRounds L + 2) S :=
    MPCProtocol.respectsSpace_mono hp3_res.2 (by simp only [S, batchedExtSpace_eq]; omega)
  let scanFIn : Fin n → WVec w 3 := fun x ↦
    wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
      (encodeNatWord w P.sizes[(P.blockOf x).val])
      (encodeNatWord w (rowFreeB x))
  let sav2W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b sav2Vec u).flatMap WVec.toList
  have hsav2_len : ∀ u, (sav2W u).length ≤ 6 * b := fun u ↦ by
    dsimp only [sav2W]; rw [length_flatMap_wvec]; have := distArray_length_le hb sav2Vec u; omega
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b scanFIn u).flatMap WVec.toList) (sav2W u)
  have hp4_run : p4.run st3 1 = st4 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st3, st4, sav1W, sav2W]
    have hlen_sb : ((distArray b scanBOut u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := distArray_length_le hb scanBOut u
      simp only [batchedExtSpace_eq, segBitScanSpace_eq] at hS_w; omega
    rw [unpackPair_packPair hlen_sb, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    congr 1
    · congr 1
      rw [distArray_eq_drop_take hb, distArray_eq_drop_take hb, List.ofFn_eq_map, List.ofFn_eq_map,
        ← List.map_drop, ← List.map_drop, ← List.map_take, ← List.map_take, List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp_apply, sav1Vec, scanFIn, rowFreeB, wvec4_getD_0, wvec4_getD_1,
        wvec4_getD_2, encodeNatWord_val (lt_of_le_of_lt (blockSubPermCol_le P Bm x) hn_lt)]
    · congr 1
      refine List.ext_getElem (by
          rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
            distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
      simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
        List.getElem_drop, List.getElem_ofFn, sav1Vec, scanBOut, sav2Vec, wvec4_getD_0,
        wvec4_getD_1, wvec4_getD_2, wvec4_getD_3, wvec2_getD_0, wvec2_getD_1]
  have hp4_sp : p4.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st3, S]; simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length,
          length_flatMap_wvec]; have := distArray_length_le hb scanBOut u
        have := hsav1_len u; omega)
      (fun u ↦ by
        have h' := congrFun hp4_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st4, S]; simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length,
          length_flatMap_wvec]; have := distArray_length_le hb scanFIn u
        have := hsav2_len u; omega)
  have hscanF := segBitScan_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hScan_w hn_w P rowFreeB
    (fun x ↦ by dsimp only [rowFreeB]; split_ifs <;> omega)
  have hp5_res := MPCProtocol.withSaved_run_and_space h1
    (by simp only [batchedExtSpace_eq] at hS_w ⊢; omega) hscanF.2 hsav2_len
  have hp5_run : p5.run st4 (segBitScanRounds L + 2) = st5 := funext fun u ↦ by
    have h := hp5_res.1 u; rw [hscanF.1 u] at h; exact h
  have hp5_sp : p5.RespectsSpace st4 (segBitScanRounds L + 2) S :=
    MPCProtocol.respectsSpace_mono hp5_res.2 (by simp only [S, batchedExtSpace_eq]; omega)
  have hR : 2 * segBitScanRounds L + 10 =
      1 + (3 + (1 + ((segBitScanRounds L + 2) + (1 + (segBitScanRounds L + 2))))) := by omega
  refine ⟨?_, ?_⟩
  · rw [hR]; unfold batchedRightExtPhase1
    change (p0.seq 1 (p1.seq 3 (p2.seq 1 (p3.seq (segBitScanRounds L + 2)
      (p4.seq 1 p5))))).run init _ = st5
    rw [MPCProtocol.run_seq, hp0_run, MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run,
      MPCProtocol.run_seq, hp3_run, MPCProtocol.run_seq, hp4_run, hp5_run]
  · rw [hR]; unfold batchedRightExtPhase1
    change (p0.seq 1 (p1.seq 3 (p2.seq 1 (p3.seq (segBitScanRounds L + 2)
      (p4.seq 1 p5))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp0_sp ?_
    rw [hp0_run]; refine MPCProtocol.respectsSpace_seq hp1_sp ?_
    rw [hp1_run]; refine MPCProtocol.respectsSpace_seq hp2_sp ?_
    rw [hp2_run]; refine MPCProtocol.respectsSpace_seq hp3_sp ?_
    rw [hp3_run]; refine MPCProtocol.respectsSpace_seq hp4_sp ?_
    rw [hp4_run]; exact hp5_sp

private theorem batchedRightExtPhase2_spec {n m b B L w : ℕ}
    (hb : 0 < b) (hn : n ≤ m * b) (h2 : 2 < 2 ^ w)
    (hS_w : batchedExtSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n)
    (Bm : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let colOccB : Fin n → ℕ := fun x ↦
      if ((Bm (P.blockOf x)).symm (P.localIdx x)).isSome then 1 else 0
    let rowFreeB : Fin n → ℕ := fun x ↦ if blockSubPermCol P Bm x < n then 0 else 1
    let sav2Vec : Fin n → WVec w 6 := fun x ↦
      wvec6 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P Bm x))
        (encodeNatWord w (blockSrcRow P Bm x))
        (encodeNatWord w (segExclRank P colOccB x))
        (encodeNatWord w (segTotal P colOccB (P.blockOf x)))
    let scanFOut : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (segExclRank P rowFreeB x))
        (encodeNatWord w (segTotal P rowFreeB (P.blockOf x)))
    let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b scanFOut u).flatMap WVec.toList)
        ((distArray b sav2Vec u).flatMap WVec.toList)
    let outVec : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (extendRightBlockDiag P Bm x).val)
        (encodeNatWord w (blockColEmb P Bm x))
    (∀ u : Fin m, (batchedRightExtPhase2 n m b w).run st5 2 u =
      (distArray b outVec u).flatMap WVec.toList) ∧
    (batchedRightExtPhase2 n m b w).RespectsSpace st5 2 (batchedExtSpace B L b) := by
  intro colOccB rowFreeB sav2Vec scanFOut st5 outVec
  let z := encodeNatWord w 0
  let S := batchedExtSpace B L b
  have hn_lt : n < 2 ^ w := by omega
  have hdiv_b : ∀ x : ℕ, x < n → x / b < m := fun x hx ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le hx hn)
  have hocc_spec := segRank_rightExt_occ P Bm
  have hfree_spec := segRank_rightExt_free P Bm
  let sav2W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b sav2Vec u).flatMap WVec.toList
  have hsav2_len : ∀ u, (sav2W u).length ≤ 6 * b := fun u ↦ by
    dsimp only [sav2W]; rw [length_flatMap_wvec]; have := distArray_length_le hb sav2Vec u; omega
  let emitFinal : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 3) := fun u mem ↦
    let (scanFW, sav2W') := unpackPair mem
    let scF := decodeStream 2 (by decide) (WVec.ofList? 2) scanFW
    let s2 := decodeStream 6 (by decide) (WVec.ofList? 6) sav2W'
    let occPermMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let off := (p.1.1.toList.getD 0 z).val
      let src := (p.1.1.toList.getD 3 z).val
      let cRk := (p.1.1.toList.getD 4 z).val
      let dstCol := off + cRk
      if h : src < n ∧ src / b < m then
        some (⟨src / b, h.2⟩,
          wvec3 (encodeNatWord w 0) (encodeNatWord w src) (encodeNatWord w dstCol))
      else none
    let freePermMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.1.toList.getD 0 z).val
      let bCol := (p.1.1.toList.getD 2 z).val
      let kB := (p.1.1.toList.getD 5 z).val
      let fRk := (p.1.2.toList.getD 0 z).val
      let dstCol := off + kB + fRk
      if h : n ≤ bCol ∧ idx / b < m then
        some (⟨idx / b, h.2⟩,
          wvec3 (encodeNatWord w 0) (encodeNatWord w idx) (encodeNatWord w dstCol))
      else none
    let colEmbMsgs := ((s2.zip scF).zipIdx).filterMap fun p ↦
      let idx := u.val * b + p.2
      let off := (p.1.1.toList.getD 0 z).val
      let src := (p.1.1.toList.getD 3 z).val
      let cRk := (p.1.1.toList.getD 4 z).val
      let y' := off + cRk
      if h : src < n ∧ y' / b < m then
        some (⟨y' / b, h.2⟩,
          wvec3 (encodeNatWord w 1) (encodeNatWord w y') (encodeNatWord w idx))
      else none
    occPermMsgs ++ (freePermMsgs ++ colEmbMsgs)
  let p6 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emitFinal
  let p7 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun v mem ↦
    let triples := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    ((List.finRange (min b (n - v.val * b))).map fun off ↦
      let x := v.val * b + off.val
      let sigW := match triples.find? fun t ↦
          decide ((t.toList.getD 0 z).val = 0 ∧ (t.toList.getD 1 z).val = x) with
        | some t => t.toList.getD 2 z
        | none => z
      let embW := match triples.find? fun t ↦
          decide ((t.toList.getD 0 z).val = 1 ∧ (t.toList.getD 1 z).val = x) with
        | some t => t.toList.getD 2 z
        | none => encodeNatWord w n
      wvec2 sigW embW).flatMap WVec.toList
  let occColDst : Fin n → ℕ := fun y ↦ P.blockStart (P.blockOf y) + segExclRank P colOccB y
  let freeColDst : Fin n → ℕ := fun x ↦
    P.blockStart (P.blockOf x) + segTotal P colOccB (P.blockOf x) + segExclRank P rowFreeB x
  have hoccDst_spec : ∀ (y : Fin n) (hlt_s : blockSrcRow P Bm y < n),
      ∃ hlt : occColDst y < n,
        extendRightBlockDiag P Bm ⟨blockSrcRow P Bm y, hlt_s⟩ = ⟨occColDst y, hlt⟩ ∧
        blockColEmb P Bm ⟨occColDst y, hlt⟩ = y.val := by
    intro y hlt_s
    let t := P.blockOf y
    let c := P.localIdx y
    have hy_eq : P.globalIdx t c = y := (P.blockOf_spec y).2.2
    have hsome := (blockSrcRow_lt_iff P Bm y).mp hlt_s
    rcases Option.isSome_iff_exists.mp hsome with ⟨r, hr⟩
    have hBr : Bm t r = some c := (Bm t).eq_some_iff.mp hr
    have hsrc_eq : blockSrcRow P Bm y = (P.globalIdx t r).val := by
      unfold blockSrcRow; rw [hr, Option.elim_some]
    have hsp := hocc_spec.2 t r c hBr
    have hkB_le : (subPermNonzerosCol (Bm t)).length ≤ P.sizes[t.val]'t.isLt :=
      le_trans (subPermNonzerosCol_spec (Bm t)).2.2.2 (min_le_left ..)
    have hlt_rk : segExclRank P colOccB (P.globalIdx t c) < P.sizes[t.val]'t.isLt :=
      lt_of_lt_of_le hsp.1 hkB_le
    have hd_eq : occColDst y =
        (P.globalIdx t ⟨segExclRank P colOccB (P.globalIdx t c), hlt_rk⟩).val := by
      rw [BlockPartition.globalIdx_val]; dsimp only [occColDst, Fin.val_mk]; rw [hy_eq]
    have hlt : occColDst y < n := hd_eq ▸ (P.globalIdx t _).isLt
    have hfin : (⟨occColDst y, hlt⟩ : Fin n) =
        P.globalIdx t ⟨segExclRank P colOccB (P.globalIdx t c), hlt_rk⟩ := Fin.ext hd_eq
    have hr_fin : (⟨blockSrcRow P Bm y, hlt_s⟩ : Fin n) = P.globalIdx t r := Fin.ext hsrc_eq
    refine ⟨hlt, ?_, ?_⟩
    · rw [hr_fin, hfin, (hsp.2 hlt_rk).1]
    · rw [hfin, (hsp.2 hlt_rk).2, hy_eq]
  have hfreeDst_spec : ∀ x : Fin n, n ≤ blockSubPermCol P Bm x →
      freeColDst x = (extendRightBlockDiag P Bm x).val := by
    intro x hge
    let t := P.blockOf x
    let r := P.localIdx x
    have hx_eq : P.globalIdx t r = x := (P.blockOf_spec x).2.2
    have hBr : Bm t r = none := by
      have hcol := congrArg (blockSubPermCol P Bm) hx_eq.symm
      rw [blockSubPermCol_globalIdx] at hcol
      cases h : Bm t r with
      | none => rfl
      | some c =>
        rw [h, Option.elim_some] at hcol
        have := (P.globalIdx t c).isLt; omega
    have hsp := hfree_spec t r hBr
    have htot := hocc_spec.1 t
    have hstep := congrArg (fun z : Fin n ↦ (extendRightBlockDiag P Bm z).val) hx_eq.symm
    rw [hstep, hsp.2]
    dsimp only [freeColDst]; rw [hx_eq, htot]
  have hemitFinal : ∀ u : Fin m, emitFinal u (st5 u) =
      (distArray b (fun y : Fin n ↦
        if h : blockSrcRow P Bm y < n then
          some ((⟨blockSrcRow P Bm y / b, hdiv_b _ h⟩ : Fin m),
            wvec3 (encodeNatWord w 0) (encodeNatWord w (blockSrcRow P Bm y))
              (encodeNatWord w (occColDst y)))
        else none) u).filterMap id ++
      ((distArray b (fun x : Fin n ↦
        if h : n ≤ blockSubPermCol P Bm x then
          some ((⟨x.val / b, hdiv_b x.val x.isLt⟩ : Fin m),
            wvec3 (encodeNatWord w 0) (encodeNatWord w x.val) (encodeNatWord w (freeColDst x)))
        else none) u).filterMap id ++
      (distArray b (fun y : Fin n ↦
        if h : blockSrcRow P Bm y < n then
          have hlt := (hoccDst_spec y h).1
          some ((⟨occColDst y / b, hdiv_b _ hlt⟩ : Fin m),
            wvec3 (encodeNatWord w 1) (encodeNatWord w (occColDst y)) (encodeNatWord w y.val))
        else none) u).filterMap id) := fun u ↦ by
    dsimp only [emitFinal, st5]
    have hlen_sf : ((distArray b scanFOut u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := distArray_length_le hb scanFOut u
      simp only [batchedExtSpace_eq, segBitScanSpace_eq] at hS_w; omega
    rw [unpackPair_packPair hlen_sf, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    have hzip_dist : (distArray b sav2Vec u).zip (distArray b scanFOut u) =
        distArray b (fun x ↦ (sav2Vec x, scanFOut x)) u := by
      refine List.ext_getElem (by
          rw [List.length_zip, distArray_length_min hb, distArray_length_min hb,
            distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
      simp only [List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn]
    rw [hzip_dist, distArray_zipIdx hb]
    have hoff_lt : ∀ x : Fin n, P.blockStart (P.blockOf x) < 2 ^ w := fun x ↦
      lt_trans (lt_of_le_of_lt (P.blockOf_spec x).1 x.isLt) hn_lt
    have hkB_lt : ∀ x : Fin n, segTotal P colOccB (P.blockOf x) < 2 ^ w := fun x ↦ by
      have := segTotal_le_size P colOccB (fun y ↦ by dsimp only [colOccB]; split_ifs <;> omega)
        (P.blockOf x)
      have := P.blockStart_add_size_le (P.blockOf x); omega
    have hcrk_lt : ∀ x : Fin n, segExclRank P colOccB x < 2 ^ w := fun x ↦ by
      have := segExclRank_add_le_segTotal P colOccB x; have := hkB_lt x; omega
    have hfrk_lt : ∀ x : Fin n, segExclRank P rowFreeB x < 2 ^ w := fun x ↦ by
      have h1' := segExclRank_add_le_segTotal P rowFreeB x
      have h2' := segTotal_le_size P rowFreeB
        (fun y ↦ by dsimp only [rowFreeB]; split_ifs <;> omega) (P.blockOf x)
      have h3' := P.blockStart_add_size_le (P.blockOf x); omega
    congr 1
    · rw [distArray_eq_filterMap, List.filterMap_filterMap, List.filterMap_filterMap]
      refine List.filterMap_congr fun y _ ↦ ?_
      by_cases hd : y.val / b = u.val
      · simp only [hd, ↓reduceIte, Option.bind_some, sav2Vec, wvec6_getD_0, wvec6_getD_3,
          wvec6_getD_4, encodeNatWord_val (hoff_lt y), encodeNatWord_val (hcrk_lt y),
          encodeNatWord_val (lt_of_le_of_lt (blockSrcRow_le P Bm y) hn_lt), id_eq]
        by_cases hs : blockSrcRow P Bm y < n
        · have hdv := hdiv_b _ hs
          simp only [hs, occColDst, hdv, and_self, ↓reduceDIte]
        · simp only [hs, false_and, ↓reduceDIte]
      · simp [hd]
    · congr 1
      · rw [distArray_eq_filterMap, List.filterMap_filterMap, List.filterMap_filterMap]
        refine List.filterMap_congr fun x _ ↦ ?_
        by_cases hd : x.val / b = u.val
        · have hx_eq : u.val * b + x.val % b = x.val := by
            rw [← hd, mul_comm]; exact Nat.div_add_mod x.val b
          simp only [hd, ↓reduceIte, Option.bind_some, hx_eq, sav2Vec, scanFOut, wvec6_getD_0,
            wvec6_getD_2, wvec6_getD_5, wvec2_getD_0, encodeNatWord_val (hoff_lt x),
            encodeNatWord_val (hkB_lt x), encodeNatWord_val (hfrk_lt x),
            encodeNatWord_val (lt_of_le_of_lt (blockSubPermCol_le P Bm x) hn_lt), id_eq]
          by_cases hge : n ≤ blockSubPermCol P Bm x
          · simp only [hge, freeColDst, u.isLt, and_self, ↓reduceDIte]
          · simp only [hge, false_and, ↓reduceDIte]
        · simp [hd]
      · rw [distArray_eq_filterMap, List.filterMap_filterMap, List.filterMap_filterMap]
        refine List.filterMap_congr fun y _ ↦ ?_
        by_cases hd : y.val / b = u.val
        · have hy_eq : u.val * b + y.val % b = y.val := by
            rw [← hd, mul_comm]; exact Nat.div_add_mod y.val b
          simp only [hd, ↓reduceIte, Option.bind_some, hy_eq, sav2Vec, wvec6_getD_0, wvec6_getD_3,
            wvec6_getD_4, encodeNatWord_val (hoff_lt y), encodeNatWord_val (hcrk_lt y),
            encodeNatWord_val (lt_of_le_of_lt (blockSrcRow_le P Bm y) hn_lt), id_eq]
          by_cases hs : blockSrcRow P Bm y < n
          · have hdv := hdiv_b _ (hoccDst_spec y hs).1
            simp only [hs, occColDst, hdv, and_self, ↓reduceDIte]
          · simp only [hs, false_and, ↓reduceDIte]
        · simp [hd]
  let recv6 : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emitFinal u (st5 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  let occPAtV : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange n).filterMap fun y : Fin n ↦
      if blockSrcRow P Bm y < n ∧ blockSrcRow P Bm y / b = v.val then
        some (wvec3 (encodeNatWord w 0) (encodeNatWord w (blockSrcRow P Bm y))
          (encodeNatWord w (occColDst y)))
      else none
  let freePAtV : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange n).filterMap fun x : Fin n ↦
      if n ≤ blockSubPermCol P Bm x ∧ x.val / b = v.val then
        some (wvec3 (encodeNatWord w 0) (encodeNatWord w x.val) (encodeNatWord w (freeColDst x)))
      else none
  let embAtV : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange n).filterMap fun y : Fin n ↦
      if blockSrcRow P Bm y < n ∧ occColDst y / b = v.val then
        some (wvec3 (encodeNatWord w 1) (encodeNatWord w (occColDst y)) (encodeNatWord w y.val))
      else none
  have hrecv6_perm : ∀ v, (recv6 v).Perm (occPAtV v ++ (freePAtV v ++ embAtV v)) := fun v ↦ by
    dsimp only [recv6]
    simp_rw [hemitFinal, List.filterMap_append]
    refine (perm_flatMap_append3 _ _ _ (List.finRange m)).trans ?_
    have h1_eq : ((List.finRange m).flatMap fun u ↦
        ((distArray b (fun y : Fin n ↦
          if h : blockSrcRow P Bm y < n then
            some ((⟨blockSrcRow P Bm y / b, hdiv_b _ h⟩ : Fin m),
              wvec3 (encodeNatWord w 0) (encodeNatWord w (blockSrcRow P Bm y))
                (encodeNatWord w (occColDst y)))
          else none) u).filterMap id).filterMap fun p ↦
            if p.1 = v then some p.2 else none) = occPAtV v := by
      rw [← List.filterMap_flatMap, ← List.filterMap_flatMap, distArray_flatMap_eq hb hn,
        List.ofFn_eq_map, List.filterMap_map, List.filterMap_filterMap]
      refine List.filterMap_congr fun y _ ↦ ?_
      by_cases h : blockSrcRow P Bm y < n
      · by_cases hd : blockSrcRow P Bm y / b = v.val <;> simp [h, hd, Fin.ext_iff]
      · simp [h]
    have h2_eq : ((List.finRange m).flatMap fun u ↦
        ((distArray b (fun x : Fin n ↦
          if h : n ≤ blockSubPermCol P Bm x then
            some ((⟨x.val / b, hdiv_b x.val x.isLt⟩ : Fin m),
              wvec3 (encodeNatWord w 0) (encodeNatWord w x.val) (encodeNatWord w (freeColDst x)))
          else none) u).filterMap id).filterMap fun p ↦
            if p.1 = v then some p.2 else none) = freePAtV v := by
      rw [← List.filterMap_flatMap, ← List.filterMap_flatMap, distArray_flatMap_eq hb hn,
        List.ofFn_eq_map, List.filterMap_map, List.filterMap_filterMap]
      refine List.filterMap_congr fun x _ ↦ ?_
      by_cases h : n ≤ blockSubPermCol P Bm x
      · by_cases hd : x.val / b = v.val <;> simp [h, hd, Fin.ext_iff]
      · simp [h]
    have h3_eq : ((List.finRange m).flatMap fun u ↦
        ((distArray b (fun y : Fin n ↦
          if h : blockSrcRow P Bm y < n then
            have hlt := (hoccDst_spec y h).1
            some ((⟨occColDst y / b, hdiv_b _ hlt⟩ : Fin m),
              wvec3 (encodeNatWord w 1) (encodeNatWord w (occColDst y)) (encodeNatWord w y.val))
          else none) u).filterMap id).filterMap fun p ↦
            if p.1 = v then some p.2 else none) = embAtV v := by
      rw [← List.filterMap_flatMap, ← List.filterMap_flatMap, distArray_flatMap_eq hb hn,
        List.ofFn_eq_map, List.filterMap_map, List.filterMap_filterMap]
      refine List.filterMap_congr fun y _ ↦ ?_
      by_cases h : blockSrcRow P Bm y < n
      · by_cases hd : occColDst y / b = v.val <;> simp [h, hd, Fin.ext_iff]
      · simp [h]
    rw [h1_eq, h2_eq, h3_eq]
  have hoccP_len : ∀ v, (occPAtV v).length ≤ b := fun v ↦ by
    dsimp only [occPAtV]
    have hkey_eq : ((List.finRange n).filterMap fun y : Fin n ↦
        if blockSrcRow P Bm y < n ∧ blockSrcRow P Bm y / b = v.val then
          some (wvec3 (encodeNatWord w 0) (encodeNatWord w (blockSrcRow P Bm y))
            (encodeNatWord w (occColDst y)))
        else none).length =
      ((List.finRange n).filterMap fun y : Fin n ↦
        if blockSrcRow P Bm y < n ∧ blockSrcRow P Bm y / b = v.val then
          some (⟨blockSrcRow P Bm y % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons y tl ih =>
        by_cases hc : blockSrcRow P Bm y < n ∧ blockSrcRow P Bm y / b = v.val
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceIte, List.length_cons, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun y : Fin n ↦
        if blockSrcRow P Bm y < n ∧ blockSrcRow P Bm y / b = v.val then
          some (⟨blockSrcRow P Bm y % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun y₁ _ y₂ _ hEq hsome ↦ by
        by_cases hc1 : blockSrcRow P Bm y₁ < n ∧ blockSrcRow P Bm y₁ / b = v.val
        · by_cases hc2 : blockSrcRow P Bm y₂ < n ∧ blockSrcRow P Bm y₂ / b = v.val
          · simp only [hc1, hc2, and_self, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have heq : blockSrcRow P Bm y₁ = blockSrcRow P Bm y₂ := by
              rw [← Nat.div_add_mod (blockSrcRow P Bm y₁) b,
                ← Nat.div_add_mod (blockSrcRow P Bm y₂) b, hc1.2, hc2.2, hEq]
            let x : Fin n := ⟨blockSrcRow P Bm y₁, hc1.1⟩
            have h1' := (blockSrcRow_eq_iff P Bm x y₁).mpr rfl
            have h2' := (blockSrcRow_eq_iff P Bm x y₂).mpr heq.symm
            exact Fin.ext (h1'.symm.trans h2')
          · simp [hc1, hc2] at hEq
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hfreeP_len : ∀ v, (freePAtV v).length ≤ b := fun v ↦ by
    dsimp only [freePAtV]
    have hkey_eq : ((List.finRange n).filterMap fun x : Fin n ↦
        if n ≤ blockSubPermCol P Bm x ∧ x.val / b = v.val then
          some (wvec3 (encodeNatWord w 0) (encodeNatWord w x.val) (encodeNatWord w (freeColDst x)))
        else none).length =
      ((List.finRange n).filterMap fun x : Fin n ↦
        if n ≤ blockSubPermCol P Bm x ∧ x.val / b = v.val then
          some (⟨x.val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons x tl ih =>
        by_cases hc : n ≤ blockSubPermCol P Bm x ∧ x.val / b = v.val
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceIte, List.length_cons, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun x : Fin n ↦
        if n ≤ blockSubPermCol P Bm x ∧ x.val / b = v.val then
          some (⟨x.val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun x₁ _ x₂ _ hEq hsome ↦ by
        by_cases hc1 : n ≤ blockSubPermCol P Bm x₁ ∧ x₁.val / b = v.val
        · by_cases hc2 : n ≤ blockSubPermCol P Bm x₂ ∧ x₂.val / b = v.val
          · simp only [hc1, hc2, and_self, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            exact Fin.ext (by
              rw [← Nat.div_add_mod x₁.val b, ← Nat.div_add_mod x₂.val b, hc1.2, hc2.2, hEq])
          · simp [hc1, hc2] at hEq
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hemb_len : ∀ v, (embAtV v).length ≤ b := fun v ↦ by
    dsimp only [embAtV]
    have hkey_eq : ((List.finRange n).filterMap fun y : Fin n ↦
        if blockSrcRow P Bm y < n ∧ occColDst y / b = v.val then
          some (wvec3 (encodeNatWord w 1) (encodeNatWord w (occColDst y)) (encodeNatWord w y.val))
        else none).length =
      ((List.finRange n).filterMap fun y : Fin n ↦
        if blockSrcRow P Bm y < n ∧ occColDst y / b = v.val then
          some (⟨occColDst y % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange n = l
      induction l with
      | nil => rfl
      | cons y tl ih =>
        by_cases hc : blockSrcRow P Bm y < n ∧ occColDst y / b = v.val
        · simp only [List.filterMap_cons, hc, and_self, ↓reduceIte, List.length_cons, ih]
        · simp only [List.filterMap_cons, hc, ↓reduceIte, ih]
    rw [hkey_eq]
    have hle := filterMap_flatMap_length_le_card (List.finRange n)
      (fun y : Fin n ↦
        if blockSrcRow P Bm y < n ∧ occColDst y / b = v.val then
          some (⟨occColDst y % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none)
      (fun y₁ _ y₂ _ hEq hsome ↦ by
        by_cases hc1 : blockSrcRow P Bm y₁ < n ∧ occColDst y₁ / b = v.val
        · by_cases hc2 : blockSrcRow P Bm y₂ < n ∧ occColDst y₂ / b = v.val
          · simp only [hc1, hc2, and_self, ↓reduceIte, Option.some.injEq, Fin.ext_iff] at hEq
            have heq : occColDst y₁ = occColDst y₂ := by
              rw [← Nat.div_add_mod (occColDst y₁) b, ← Nat.div_add_mod (occColDst y₂) b,
                hc1.2, hc2.2, hEq]
            have hce1 := (hoccDst_spec y₁ hc1.1).2.2
            have hce2 := (hoccDst_spec y₂ hc2.1).2.2
            have hfin : (⟨occColDst y₁, (hoccDst_spec y₁ hc1.1).1⟩ : Fin n) =
                ⟨occColDst y₂, (hoccDst_spec y₂ hc2.1).1⟩ := Fin.ext heq
            rw [hfin] at hce1
            exact Fin.ext (hce1.symm.trans hce2)
          · simp [hc1, hc2] at hEq
        · simp [hc1] at hsome)
      (List.nodup_finRange n)
    simpa [Fintype.card_fin] using hle
  have hrecv6_len : ∀ v, (recv6 v).length ≤ 3 * b := fun v ↦ by
    rw [(hrecv6_perm v).length_eq, List.length_append, List.length_append]
    have := hoccP_len v; have := hfreeP_len v; have := hemb_len v; omega
  have htag0_spec : ∀ (v : Fin m) (tr : WVec w 3), tr ∈ recv6 v →
      (tr.toList.getD 0 z).val = 0 →
      ∃ x : Fin n, x.val / b = v.val ∧
        tr = wvec3 (encodeNatWord w 0) (encodeNatWord w x.val)
          (encodeNatWord w (extendRightBlockDiag P Bm x).val) := fun v tr hmem htag ↦ by
    rw [(hrecv6_perm v).mem_iff, List.mem_append, List.mem_append] at hmem
    rcases hmem with hmem | hmem | hmem
    · dsimp only [occPAtV] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨y, _, hy⟩
      split_ifs at hy with hc
      cases hy
      rcases hoccDst_spec y hc.1 with ⟨hlt, hσ, _⟩
      refine ⟨⟨blockSrcRow P Bm y, hc.1⟩, hc.2, ?_⟩
      rw [hσ]
    · dsimp only [freePAtV] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨x, _, hx⟩
      split_ifs at hx with hc
      cases hx
      exact ⟨x, hc.2, by rw [hfreeDst_spec x hc.1]⟩
    · dsimp only [embAtV] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨y, _, hy⟩
      split_ifs at hy with hc
      cases hy
      rw [wvec3_getD_0, encodeNatWord_val (by omega)] at htag; omega
  have htag0_mem : ∀ (v : Fin m) (x : Fin n), x.val / b = v.val →
      wvec3 (encodeNatWord w 0) (encodeNatWord w x.val)
        (encodeNatWord w (extendRightBlockDiag P Bm x).val) ∈ recv6 v := fun v x hdiv ↦ by
    rw [(hrecv6_perm v).mem_iff, List.mem_append, List.mem_append]
    by_cases hc : blockSubPermCol P Bm x < n
    · left
      let y : Fin n := ⟨blockSubPermCol P Bm x, hc⟩
      have hsrc : blockSrcRow P Bm y = x.val := (blockSrcRow_eq_iff P Bm x y).mp rfl
      have hsrclt : blockSrcRow P Bm y < n := hsrc ▸ x.isLt
      rcases hoccDst_spec y hsrclt with ⟨hlt, hσ, _⟩
      have hx_fin : (⟨blockSrcRow P Bm y, hsrclt⟩ : Fin n) = x := Fin.ext hsrc
      rw [hx_fin] at hσ
      dsimp only [occPAtV]; rw [List.mem_filterMap]
      refine ⟨y, List.mem_finRange y, ?_⟩
      simp only [hsrc, x.isLt, hdiv, and_self, ↓reduceIte]
      rw [congrArg Fin.val hσ]
    · right; left
      have hge : n ≤ blockSubPermCol P Bm x := Nat.le_of_not_lt hc
      dsimp only [freePAtV]; rw [List.mem_filterMap]
      refine ⟨x, List.mem_finRange x, ?_⟩
      simp only [hge, hdiv, and_self, ↓reduceIte, hfreeDst_spec x hge]
  have htag1_spec : ∀ (v : Fin m) (tr : WVec w 3), tr ∈ recv6 v →
      (tr.toList.getD 0 z).val = 1 →
      ∃ y' : Fin n, y'.val / b = v.val ∧
        tr = wvec3 (encodeNatWord w 1) (encodeNatWord w y'.val)
          (encodeNatWord w (blockColEmb P Bm y')) := fun v tr hmem htag ↦ by
    rw [(hrecv6_perm v).mem_iff, List.mem_append, List.mem_append] at hmem
    rcases hmem with hmem | hmem | hmem
    · dsimp only [occPAtV] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨y, _, hy⟩; split_ifs at hy; cases hy
      rw [wvec3_getD_0, encodeNatWord_val (by omega)] at htag; omega
    · dsimp only [freePAtV] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨x, _, hx⟩; split_ifs at hx; cases hx
      rw [wvec3_getD_0, encodeNatWord_val (by omega)] at htag; omega
    · dsimp only [embAtV] at hmem; rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨y, _, hy⟩
      split_ifs at hy with hc
      cases hy
      rcases hoccDst_spec y hc.1 with ⟨hlt, _, hce⟩
      refine ⟨⟨occColDst y, hlt⟩, hc.2, ?_⟩
      rw [hce]
  have htag1_mem : ∀ (v : Fin m) (y' : Fin n), y'.val / b = v.val → blockColEmb P Bm y' < n →
      wvec3 (encodeNatWord w 1) (encodeNatWord w y'.val)
        (encodeNatWord w (blockColEmb P Bm y')) ∈ recv6 v := fun v y' hdiv hlt_emb ↦ by
    rw [(hrecv6_perm v).mem_iff, List.mem_append, List.mem_append]
    right; right
    let t := P.blockOf y'
    let c' := P.localIdx y'
    have hy'_eq : P.globalIdx t c' = y' := (P.blockOf_spec y').2.2
    have hce_y' : blockColEmb P Bm (P.globalIdx t c') < n := hy'_eq.symm ▸ hlt_emb
    rw [blockColEmb_globalIdx] at hce_y'
    by_cases hlt_kB : c'.val < (subPermNonzerosCol (Bm t)).length
    · let j : Fin (subPermNonzerosCol (Bm t)).length := ⟨c'.val, hlt_kB⟩
      let c := compactRightEmb (Bm t) j
      have hBr : Bm t ((subPermNonzerosCol (Bm t))[j.val]).2 = some c :=
        ((compactRight_spec (Bm t)).2.1 _ j).mpr ((compactRight_spec (Bm t)).2.2 j)
      let y := P.globalIdx t c
      have hsrc_lt : blockSrcRow P Bm y < n := by
        have hcol : blockSubPermCol P Bm (P.globalIdx t ((subPermNonzerosCol (Bm t))[j.val]).2) =
            y.val := by
          dsimp only [y]; rw [blockSubPermCol_globalIdx, hBr, Option.elim_some]
        have hsrc := (blockSrcRow_eq_iff P Bm _ y).mp hcol
        rw [hsrc]; exact (P.globalIdx t _).isLt
      rcases hoccDst_spec y hsrc_lt with ⟨hlt_d, _, hce_d⟩
      have hce_val : blockColEmb P Bm y' = y.val := by
        have hstep := congrArg (blockColEmb P Bm) hy'_eq.symm
        rw [hstep, blockColEmb_globalIdx]; simp only [hlt_kB, ↓reduceDIte]; rfl
      have hdst_eq : occColDst y = y'.val := by
        have hsp := hocc_spec.2 t _ c hBr
        have hkB_le : (subPermNonzerosCol (Bm t)).length ≤ P.sizes[t.val]'t.isLt :=
          le_trans (subPermNonzerosCol_spec (Bm t)).2.2.2 (min_le_left ..)
        have hlt_rk : segExclRank P colOccB y < P.sizes[t.val]'t.isLt :=
          lt_of_lt_of_le hsp.1 hkB_le
        have hce_rk := (hsp.2 hlt_rk).2
        rw [blockColEmb_globalIdx] at hce_rk
        dsimp only [] at hce_rk
        rw [dite_eq_left hsp.1] at hce_rk
        have hloc_eq := (P.globalIdx_inj (Fin.ext hce_rk)).2
        have hj_eq := (compactRightEmb (Bm t)).injective (Fin.ext hloc_eq)
        have hrk_val : segExclRank P colOccB (P.globalIdx t c) = c'.val := congrArg Fin.val hj_eq
        have hy'_val := congrArg Fin.val hy'_eq
        rw [BlockPartition.globalIdx_val] at hy'_val
        dsimp only [occColDst, y]; rw [P.blockOf_globalIdx, ← hy'_val, hrk_val]
      dsimp only [embAtV]; rw [List.mem_filterMap]
      refine ⟨y, List.mem_finRange y, ?_⟩
      simp only [hsrc_lt, hdst_eq, hdiv, and_self, ↓reduceIte, hce_val]
    · simp only [hlt_kB, ↓reduceDIte] at hce_y'; omega
  have hp6_run : p6.run st5 1 = fun v ↦ (recv6 v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emitFinal st5 v
  have hp6_sp : p6.RespectsSpace st5 1 S :=
    routeWVecMap_respectsSpace _ _ _
      (fun u ↦ by
        dsimp only [st5, S]; simp only [batchedExtSpace_eq, segBitScanSpace_eq]
        rw [packPair_length,
          length_flatMap_wvec]; have := distArray_length_le hb scanFOut u
        have h2' := hsav2_len u; dsimp only [sav2W] at h2'; omega)
      (fun u ↦ by
        rw [hemitFinal u, List.length_append, List.length_append]
        exact le_trans (Nat.mul_le_mul_left 3
          (Nat.add_le_add
            (le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u))
            (Nat.add_le_add
              (le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u))
              (le_trans (List.length_filterMap_le ..) (distArray_length_le hb _ u)))))
          (by simp only [S, batchedExtSpace_eq, segBitScanSpace_eq]; omega))
      (fun v ↦ by
        change 3 * (recv6 v).length ≤ S
        have := hrecv6_len v; simp only [S, batchedExtSpace_eq, segBitScanSpace_eq]; omega)
  have hp7_run : p7.run (fun v ↦ (recv6 v).flatMap WVec.toList) 1 =
      fun v ↦ (distArray b outVec v).flatMap WVec.toList := funext fun v ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    dsimp only []
    congr 1
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange, distArray_length_min hb])
      fun i h1' h2' ↦ ?_
    have hi_min : i < min b (n - v.val * b) := by simpa using h1'
    let x : Fin n := ⟨v.val * b + i, by omega⟩
    have hdiv_x : x.val / b = v.val := by
      have : i < b := by omega
      dsimp only [x]; rw [mul_comm v.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt this]; omega
    rw [List.getElem_map, List.getElem_finRange]
    have hdt : (distArray b outVec v)[i]'h2' = outVec x := by
      simp only [distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
        List.getElem_ofFn, x]
    rw [hdt]
    have hfind0 : (recv6 v).find? (fun t ↦
        decide ((t.toList.getD 0 z).val = 0 ∧ (t.toList.getD 1 z).val = x.val)) =
        some (wvec3 (encodeNatWord w 0) (encodeNatWord w x.val)
          (encodeNatWord w (extendRightBlockDiag P Bm x).val)) := by
      cases hf : (recv6 v).find? (fun t ↦
          decide ((t.toList.getD 0 z).val = 0 ∧ (t.toList.getD 1 z).val = x.val)) with
      | none =>
        have hmem := htag0_mem v x hdiv_x
        have hfalse := List.find?_eq_none.mp hf _ hmem
        rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val (by omega),
          encodeNatWord_val (lt_trans x.isLt hn_lt)] at hfalse
        simp at hfalse
      | some tr =>
        have hmem := List.mem_of_find?_eq_some hf
        have hdec : (tr.toList.getD 0 z).val = 0 ∧ (tr.toList.getD 1 z).val = x.val := by
          simpa using List.find?_some hf
        rcases htag0_spec v tr hmem hdec.1 with ⟨x', _, rfl⟩
        rw [wvec3_getD_1, encodeNatWord_val (lt_trans x'.isLt hn_lt)] at hdec
        rw [Fin.ext hdec.2]
    have hfind1 : (match (recv6 v).find? fun t ↦
        decide ((t.toList.getD 0 z).val = 1 ∧ (t.toList.getD 1 z).val = x.val) with
        | some t => t.toList.getD 2 z
        | none => encodeNatWord w n) = encodeNatWord w (blockColEmb P Bm x) := by
      cases hf : (recv6 v).find? (fun t ↦
          decide ((t.toList.getD 0 z).val = 1 ∧ (t.toList.getD 1 z).val = x.val)) with
      | some tr =>
        have hmem := List.mem_of_find?_eq_some hf
        have hdec : (tr.toList.getD 0 z).val = 1 ∧ (tr.toList.getD 1 z).val = x.val := by
          simpa using List.find?_some hf
        rcases htag1_spec v tr hmem hdec.1 with ⟨y', _, rfl⟩
        rw [wvec3_getD_1, encodeNatWord_val (lt_trans y'.isLt hn_lt)] at hdec
        dsimp only []
        rw [Fin.ext hdec.2, wvec3_getD_2]
      | none =>
        have hnot : ¬ blockColEmb P Bm x < n := by
          intro hlt_e
          have hmem := htag1_mem v x hdiv_x hlt_e
          have hfalse := List.find?_eq_none.mp hf _ hmem
          rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val (by omega),
            encodeNatWord_val (lt_trans x.isLt hn_lt)] at hfalse
          simp at hfalse
        have heq_n : blockColEmb P Bm x = n := by
          have hx_eq := (P.blockOf_spec x).2.2
          have hstep := congrArg (blockColEmb P Bm) hx_eq.symm
          rw [hstep, blockColEmb_globalIdx] at hnot ⊢
          dsimp only [] at hnot ⊢
          split_ifs at hnot ⊢ with hk
          · exact absurd (P.globalIdx _ _).isLt hnot
          · rfl
        rw [heq_n]
    dsimp only [Fin.val_cast, Fin.val_mk]
    change wvec2
      (match (recv6 v).find? (fun t ↦
          decide ((t.toList.getD 0 z).val = 0 ∧ (t.toList.getD 1 z).val = x.val)) with
        | some t => t.toList.getD 2 z
        | none => z)
      (match (recv6 v).find? (fun t ↦
          decide ((t.toList.getD 0 z).val = 1 ∧ (t.toList.getD 1 z).val = x.val)) with
        | some t => t.toList.getD 2 z
        | none => encodeNatWord w n) = outVec x
    rw [hfind0, hfind1]; dsimp only [outVec]; rw [wvec3_getD_2]
  have hp7_sp : p7.RespectsSpace (fun v ↦ (recv6 v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        rw [length_flatMap_wvec]; have := hrecv6_len v
        simp only [S, batchedExtSpace_eq, segBitScanSpace_eq]; omega)
      (fun v ↦ by
        have h' := congrFun hp7_run v; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb outVec v
        simp only [S, batchedExtSpace_eq, segBitScanSpace_eq]; omega)
  refine ⟨fun u ↦ ?_, ?_⟩
  · unfold batchedRightExtPhase2
    change (p6.seq 1 p7).run st5 (1 + 1) u = _
    rw [MPCProtocol.run_seq, hp6_run, hp7_run]
  · unfold batchedRightExtPhase2
    change (p6.seq 1 p7).RespectsSpace st5 (1 + 1) S
    refine MPCProtocol.respectsSpace_seq hp6_sp ?_
    rw [hp6_run]; exact hp7_sp

/-- Exact correctness and space bound for `buildBatchedRightExtProto`. -/
theorem buildBatchedRightExt_correct_and_space {n m b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : batchedExtSpace B L b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (P : BlockPartition n)
    (Bm : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    let inVec : Fin n → WVec w 3 := fun x ↦
      wvec3 (encodeNatWord w (P.blockStart (P.blockOf x)))
        (encodeNatWord w P.sizes[(P.blockOf x).val])
        (encodeNatWord w (blockSubPermCol P Bm x))
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b inVec u).flatMap WVec.toList
    let outVec : Fin n → WVec w 2 := fun x ↦
      wvec2 (encodeNatWord w (extendRightBlockDiag P Bm x).val)
        (encodeNatWord w (blockColEmb P Bm x))
    (∀ u : Fin m, (buildBatchedRightExtProto n m b B L w).run init (batchedExtRounds L) u =
      (distArray b outVec u).flatMap WVec.toList) ∧
    (buildBatchedRightExtProto n m b B L w).RespectsSpace init (batchedExtRounds L)
      (batchedExtSpace B L b) := by
  intro inVec init outVec
  have h1 := batchedRightExtPhase1_spec hb hB hL hmL hn h2 hL_w hB_w hS_w hn_w P Bm
  have h2' := batchedRightExtPhase2_spec hb hn h2 hS_w hn_w P Bm
  have hR : batchedExtRounds L = (2 * segBitScanRounds L + 10) + 2 := rfl
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR]; unfold buildBatchedRightExtProto
    rw [MPCProtocol.run_seq, h1.1]; exact h2'.1 u
  · rw [hR]; unfold buildBatchedRightExtProto
    refine MPCProtocol.respectsSpace_seq h1.2 ?_
    rw [h1.1]; exact h2'.2

end BuildBatchedRightExt

end Papers.arxiv_2404_13486
