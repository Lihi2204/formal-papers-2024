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

public import Papers.arxiv_2404_13486.LISTreePrep
public import Papers.arxiv_2404_13486.LISTreeBlockBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Complete `O_δ(1)`-Round LIS Binary Merge-Tree Step Protocol (`d → d + 1`)

This module composes Phase A (`lisTreeRelabelProto`), Phase B (`blockBoundsProto`), and Phase C
(`batchedBlockBoxdotProto`) into a single `O_δ(1)`-round deterministic MPC protocol
`lisTreeStepProto` that advances the distributed binary-tree state from `lisLevelState π d` to
`lisLevelState π (d + 1)` (`\label{thm:main_lis}`, `\label{cor:main_semilocal_lis}`,
`main.tex:231-234, 247-250, 676-681`).

## Main definitions

- `lisTreeStepRounds`, `lisTreeStepSpace`: exact round and local space bounds of one merge level.
- `lisTreeStepProto`: deterministic fixed-width MPC protocol implementing one level merge
  `d → d + 1`.

## Main results

- `lisTreeStep_correct_and_space`: exact correctness (`lisLevelState π d → lisLevelState π (d + 1)`)
  and local space bound for `lisTreeStepProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section LISTreeStepProtocol

/-- Exact round count of one level merge `lisTreeStepProto`. -/
@[expose] def lisTreeStepRounds (L T d : ℕ) : ℕ :=
  lisTreeRelabelRounds d + blockBoundsRounds L + batchedBlockBoxdotRounds L T d + 7

/-- Equational formula for `lisTreeStepRounds`. -/
theorem lisTreeStepRounds_eq (L T d : ℕ) :
    lisTreeStepRounds L T d =
      lisTreeRelabelRounds d + blockBoundsRounds L + batchedBlockBoxdotRounds L T d + 7 := by rfl

/-- Exact local per-machine space bound of one level merge `lisTreeStepProto`. -/
@[expose] def lisTreeStepSpace (B L b d : ℕ) : ℕ :=
  2 * (batchedBlockBoxdotSpace B L b d + blockBoundsSpace B L b +
    lisTreeRelabelSpace b + 8 * b) + 32

/-- Equational formula for `lisTreeStepSpace`. -/
theorem lisTreeStepSpace_eq (B L b d : ℕ) :
    lisTreeStepSpace B L b d =
      2 * (batchedBlockBoxdotSpace B L b d + blockBoundsSpace B L b +
        lisTreeRelabelSpace b + 8 * b) + 32 := by rfl

/-- `O_δ(1)`-round deterministic MPC protocol advancing `distArray b (lisLevelState π d w)` to
`distArray b (lisLevelState π (d + 1) w)`. -/
noncomputable def lisTreeStepProto (n H G qG b T B L w : ℕ) (cs : List ℕ)
    (hcs2 : ∀ c ∈ cs, 2 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let z := encodeNatWord w 0
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  let rRel := lisTreeRelabelRounds cs.length
  let rBB := blockBoundsRounds L
  let rBox := batchedBlockBoxdotRounds L T cs.length
  let s0 := lisTreeRelabelProto n b w cs hcs1
  let s1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vs := decodeStream 4 (by decide) (WVec.ofList? 4) mem
    let blks := vs.map fun v ↦ v.toList.getD 0 z
    packPair w blks mem
  let s2 := (blockBoundsProto n m b B L w).withSaved rBB
  let s3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (osW, relW) := unpackPair mem
    let os := decodeStream 2 (by decide) (WVec.ofList? 2) osW
    let rels := decodeStream 4 (by decide) (WVec.ofList? 4) relW
    let paired := ((os.zip rels).zipIdx).map fun q ↦
      let newX := u.val * b + q.2
      let offW := q.1.1.toList.getD 0 z
      let szW := q.1.1.toList.getD 1 z
      let newBlkW := q.1.2.toList.getD 0 z
      let origPosW := q.1.2.toList.getD 1 z
      let par := (q.1.2.toList.getD 2 z).val
      let relColW := q.1.2.toList.getD 3 z
      let aColW := if par = 0 then relColW else encodeNatWord w newX
      let bColW := if par = 1 then relColW else encodeNatWord w newX
      (wvec4 offW szW aColW bColW, wvec2 origPosW newBlkW)
    packPair w ((paired.map Prod.fst).flatMap WVec.toList)
      ((paired.map Prod.snd).flatMap WVec.toList)
  let s4 := (batchedBlockBoxdotProto n H G qG b T B L w cs hcs2).withSaved rBox
  let s5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colsW, saved2W) := unpackPair mem
    let s2s := decodeStream 2 (by decide) (WVec.ofList? 2) saved2W
    ((s2s.zip colsW).map fun p ↦
      wvec3 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) p.2).flatMap WVec.toList
  s0.seq rRel (s1.seq 1 (s2.seq (rBB + 2) (s3.seq 1 (s4.seq (rBox + 2) s5))))

/-- Exact correctness and local space bound for `lisTreeStepProto`. -/
theorem lisTreeStep_correct_and_space {n H G qG b T B L w : ℕ}
    (hH4 : 4 ≤ H) (hG_eq : G = H ^ 10) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ c ≤ H)
    (hgrid : cs ≠ [] → b = qG * G ∧ 1 ≤ qG ∧ qG ≤ 1024 ∧ 1024 ≤ H ^ 5)
    (hn : n ≤ cs.prod * b) (hmL : cs.prod ≤ B ^ L)
    (hnT : cs ≠ [] → cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hHT_w : H ^ T < 2 ^ w)
    (h25n_w : 25 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : lisTreeStepSpace B L b cs.length < 2 ^ w)
    (π : Equiv.Perm (Fin n)) (d : ℕ) :
    let hcs2 : ∀ c ∈ cs, 2 ≤ c := fun c hc ↦ (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      (distArray b (lisLevelState π d w) u).flatMap WVec.toList
    let Q := lisTreeStepProto n H G qG b T B L w cs hcs2
    let R := lisTreeStepRounds L T cs.length
    let S := lisTreeStepSpace B L b cs.length
    (∀ u : Fin cs.prod, Q.run init R u =
      (distArray b (lisLevelState π (d + 1) w) u).flatMap WVec.toList) ∧
    Q.RespectsSpace init R S := by
  intro hcs2 init Q R S
  let m := cs.prod
  let z := encodeNatWord w 0
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  let rRel := lisTreeRelabelRounds cs.length
  let rBB := blockBoundsRounds L
  let rBox := batchedBlockBoxdotRounds L T cs.length
  let P1 := lisLevelPart π (d + 1)
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hm_pos : 0 < m := prod_pos_of_ge_one cs hcs1
  have h2b_w : 2 * b < 2 ^ w := by
    have : 2 * b ≤ 2 * (m * b) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left b hm_pos)
    dsimp only [m] at this ⊢; omega
  have hn_w : n + 1 < 2 ^ w := by omega
  have hRel_w : lisTreeRelabelSpace b < 2 ^ w := by
    dsimp only [S, lisTreeStepSpace] at hS_w; omega
  have hBB_w : blockBoundsSpace B L b < 2 ^ w := by
    dsimp only [S, lisTreeStepSpace] at hS_w; omega
  have hBox_w : batchedBlockBoxdotSpace B L b cs.length < 2 ^ w := by
    dsimp only [S, lisTreeStepSpace] at hS_w; omega
  have hcs2b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b := fun c hc ↦ by
    have hne : cs ≠ [] := fun hnil ↦ by subst hnil; cases hc
    rcases hgrid hne with ⟨hbEq, hqG, _, _⟩
    rcases hcs c hc with ⟨hc2, hcH⟩
    refine ⟨hc2, ?_⟩
    have hc2_le : c ^ 2 ≤ G := by
      rw [hG_eq]
      calc c ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hcH 2
        _ ≤ H ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    have hG_le : G ≤ b := by rw [hbEq]; exact Nat.le_mul_of_pos_left G hqG
    omega
  let s0 := lisTreeRelabelProto n b w cs hcs1
  let s1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vs := decodeStream 4 (by decide) (WVec.ofList? 4) mem
    let blks := vs.map fun v ↦ v.toList.getD 0 z
    packPair w blks mem
  let s2 := (blockBoundsProto n m b B L w).withSaved rBB
  let s3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (osW, relW) := unpackPair mem
    let os := decodeStream 2 (by decide) (WVec.ofList? 2) osW
    let rels := decodeStream 4 (by decide) (WVec.ofList? 4) relW
    let paired := ((os.zip rels).zipIdx).map fun q ↦
      let newX := u.val * b + q.2
      let offW := q.1.1.toList.getD 0 z
      let szW := q.1.1.toList.getD 1 z
      let newBlkW := q.1.2.toList.getD 0 z
      let origPosW := q.1.2.toList.getD 1 z
      let par := (q.1.2.toList.getD 2 z).val
      let relColW := q.1.2.toList.getD 3 z
      let aColW := if par = 0 then relColW else encodeNatWord w newX
      let bColW := if par = 1 then relColW else encodeNatWord w newX
      (wvec4 offW szW aColW bColW, wvec2 origPosW newBlkW)
    packPair w ((paired.map Prod.fst).flatMap WVec.toList)
      ((paired.map Prod.snd).flatMap WVec.toList)
  let s4 := (batchedBlockBoxdotProto n H G qG b T B L w cs hcs2).withSaved rBox
  let s5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colsW, saved2W) := unpackPair mem
    let s2s := decodeStream 2 (by decide) (WVec.ofList? 2) saved2W
    ((s2s.zip colsW).map fun p ↦
      wvec3 (p.1.toList.getD 0 z) (p.1.toList.getD 1 z) p.2).flatMap WVec.toList
  let relW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (distArray b (lisRelabeledState π d w) u).flatMap WVec.toList
  let blksW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun newX : Fin n ↦ encodeNatWord w (P1.blockOf newX).val) u
  let osVec : Fin n → WVec w 2 := fun newX ↦
    wvec2 (encodeNatWord w (P1.blockStart (P1.blockOf newX)))
      (encodeNatWord w (P1.sizes[(P1.blockOf newX).val]'(P1.blockOf newX).isLt))
  let osW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b osVec u).flatMap WVec.toList
  let boxInVec : Fin n → WVec w 4 := fun newX ↦
    wvec4 (encodeNatWord w (P1.blockStart (P1.blockOf newX)))
      (encodeNatWord w (P1.sizes[(P1.blockOf newX).val]'(P1.blockOf newX).isLt))
      (encodeNatWord w (blockSubPermCol P1 (lisChildLiftL π d) newX))
      (encodeNatWord w (blockSubPermCol P1 (lisChildLiftR π d) newX))
  let saved2Vec : Fin n → WVec w 2 := fun newX ↦
    wvec2 (encodeNatWord w (lisLevelPos π (d + 1) newX).val)
      (encodeNatWord w ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ (d + 1)))
  let boxInW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b boxInVec u).flatMap WVec.toList
  let saved2W : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b saved2Vec u).flatMap WVec.toList
  let colsW : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b
      (fun newX ↦ encodeNatWord w (blockSubPermCol P1 (lisLevelBlockMat π (d + 1)) newX)) u
  have hrel_len : ∀ u, (relW u).length ≤ 4 * b := fun u ↦ by
    dsimp only [relW]; rw [length_flatMap_wvec]
    have := distArray_length_le hb (lisRelabeledState π d w) u; omega
  have hsaved2_len : ∀ u, (saved2W u).length ≤ 2 * b := fun u ↦ by
    dsimp only [saved2W]; rw [length_flatMap_wvec]
    have := distArray_length_le hb saved2Vec u; omega
  -- Stage 0: `lisTreeRelabelProto`
  have hs0 := lisTreeRelabel_correct_and_space hb cs hcs2b hn h2 h2b_w hn_w hRel_w π d
  have hs0_run : s0.run init rRel = relW := funext hs0.1
  have hs0_sp : s0.RespectsSpace init rRel S :=
    MPCProtocol.respectsSpace_mono hs0.2 (by dsimp only [S, lisTreeStepSpace]; omega)
  -- Stage 1: extract `blksW` and save `relW`
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (blksW u) (relW u)
  have hs1_run : s1.run relW 1 = st1 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [relW, st1, blksW]
    rw [decodeStream_wvec (by decide)]; congr 1
    refine List.ext_getElem (by
        rw [List.length_map, distArray_length_min hb, distArray_length_min hb])
      fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop,
      List.getElem_ofFn, lisRelabeledState_eq, wvec4_getD_0, lisLevelPos_bucket_eq]
    rfl
  have hs1_sp : s1.RespectsSpace relW 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by have := hrel_len u; dsimp only [S, lisTreeStepSpace]; omega)
      (fun u ↦ by
        have h' := congrFun hs1_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1, blksW, S, lisTreeStepSpace]; rw [packPair_length]
        have := distArray_length_le hb
          (fun newX : Fin n ↦ encodeNatWord w (P1.blockOf newX).val) u
        have := hrel_len u; omega)
  -- Stage 2: `blockBoundsProto` with saved `relW`
  have hbb := blockBounds_correct_and_space hb hB hL hmL hn h2 hL_w hB_w hBB_w hn_w
    P1 (lisLevelPart_sizes_pos π (d + 1))
  have hs2_res := MPCProtocol.withSaved_run_and_space h1 hBB_w hbb.2 hrel_len
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (osW u) (relW u)
  have hs2_run : s2.run st1 (rBB + 2) = st2 := funext fun u ↦ by
    have h := hs2_res.1 u; rw [hbb.1 u] at h; exact h
  have hs2_sp : s2.RespectsSpace st1 (rBB + 2) S :=
    MPCProtocol.respectsSpace_mono hs2_res.2 (by dsimp only [S, lisTreeStepSpace]; omega)
  -- Stage 3: build `boxInW` and `saved2W`
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (boxInW u) (saved2W u)
  have hs3_run : s3.run st2 1 = st3 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st2, osW, relW, st3, boxInW, saved2W]
    have hlt : ((distArray b osVec u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := distArray_length_le hb osVec u; omega
    rw [unpackPair_packPair hlt, decodeStream_wvec (by decide), decodeStream_wvec (by decide)]
    have hpaired :
        ((((distArray b osVec u).zip (distArray b (lisRelabeledState π d w) u)).zipIdx).map
          fun q ↦
          let newX := u.val * b + q.2
          let offW := q.1.1.toList.getD 0 z
          let szW := q.1.1.toList.getD 1 z
          let newBlkW := q.1.2.toList.getD 0 z
          let origPosW := q.1.2.toList.getD 1 z
          let par := (q.1.2.toList.getD 2 z).val
          let relColW := q.1.2.toList.getD 3 z
          let aColW := if par = 0 then relColW else encodeNatWord w newX
          let bColW := if par = 1 then relColW else encodeNatWord w newX
          (wvec4 offW szW aColW bColW, wvec2 origPosW newBlkW)) =
        distArray b (fun newX ↦ (boxInVec newX, saved2Vec newX)) u := by
      refine List.ext_getElem (by
          rw [List.length_map, List.length_zipIdx, List.length_zip, distArray_length_min hb,
            distArray_length_min hb, distArray_length_min hb, min_self])
        fun i h1' h2' ↦ ?_
      have hi_min : i < min b (n - u.val * b) := by
        simpa [distArray_length_min hb] using h2'
      let newX : Fin n := ⟨u.val * b + i, by omega⟩
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, zero_add,
        distArray_eq_drop_take hb, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        osVec, lisRelabeledState_eq, boxInVec, saved2Vec, wvec2_getD_0, wvec2_getD_1,
        wvec4_getD_0, wvec4_getD_1, wvec4_getD_2, wvec4_getD_3]
      have hpar_w : ((π (lisLevelPos π (d + 1) newX)).val / 2 ^ d) % 2 < 2 ^ w :=
        lt_trans (Nat.mod_lt _ (by decide)) h2
      rw [encodeNatWord_val hpar_w]
      have hcols := lisRelabeledCol_eq_child_cols π d newX
      dsimp only [P1]
      rw [hcols.1, hcols.2]
      exact Prod.ext (by split_ifs <;> rfl) rfl
    rw [hpaired]
    have hda_map : ∀ {α β : Type} (f : Fin n → α) (g : α → β),
        (distArray b f u).map g = distArray b (g ∘ f) u := fun f g ↦ by
      refine List.ext_getElem (by rw [List.length_map, distArray_length_min hb,
        distArray_length_min hb]) fun i h1' h2' ↦ ?_
      simp [distArray_eq_drop_take hb]
    congr 1
    · congr 1; exact hda_map (fun newX ↦ (boxInVec newX, saved2Vec newX)) Prod.fst
    · congr 1; exact hda_map (fun newX ↦ (boxInVec newX, saved2Vec newX)) Prod.snd
  have hs3_sp : s3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st2, osW, S, lisTreeStepSpace]; rw [packPair_length, length_flatMap_wvec]
        have := distArray_length_le hb osVec u; have := hrel_len u; omega)
      (fun u ↦ by
        have h' := congrFun hs3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3, boxInW, S, lisTreeStepSpace]; rw [packPair_length, length_flatMap_wvec]
        have := distArray_length_le hb boxInVec u; have := hsaved2_len u; omega)
  -- Stage 4: `batchedBlockBoxdotProto` with saved `saved2W`
  have hbox := batchedBlockBoxdot_correct_and_space hH4 hG_eq hb hB hL cs hcs hgrid hn hmL hnT
    h10 hL_w hB_w hHT_w h25n_w hBox_w P1 (lisChildLiftL π d) (lisChildLiftR π d)
  have hs4_res := MPCProtocol.withSaved_run_and_space h1 hBox_w hbox.2 hsaved2_len
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (colsW u) (saved2W u)
  have hs4_run : s4.run st3 (rBox + 2) = st4 := funext fun u ↦ by
    have h := hs4_res.1 u
    rw [hbox.1 u] at h
    have hmat_eq : (fun t ↦ boxdot (lisChildLiftL π d t) (lisChildLiftR π d t)) =
        lisLevelBlockMat π (d + 1) := funext fun t ↦ lisLevelBlockMat_succ_eq_boxdot π d t
    dsimp only [st4, colsW]
    rwa [hmat_eq] at h
  have hs4_sp : s4.RespectsSpace st3 (rBox + 2) S :=
    MPCProtocol.respectsSpace_mono hs4_res.2 (by dsimp only [S, lisTreeStepSpace]; omega)
  -- Stage 5: assemble `lisLevelState π (d + 1) w`
  have hs5_run : s5.run st4 1 = fun u ↦
      (distArray b (lisLevelState π (d + 1) w) u).flatMap WVec.toList := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st4, colsW, saved2W]
    have hlt : (distArray b (fun newX ↦
        encodeNatWord w (blockSubPermCol P1 (lisLevelBlockMat π (d + 1)) newX)) u).length <
        2 ^ w := by
      have := distArray_length_le hb (fun newX ↦
        encodeNatWord w (blockSubPermCol P1 (lisLevelBlockMat π (d + 1)) newX)) u
      omega
    rw [unpackPair_packPair hlt, decodeStream_wvec (by decide)]; congr 1
    refine List.ext_getElem (by
        rw [List.length_map, List.length_zip, distArray_length_min hb, distArray_length_min hb,
          distArray_length_min hb, min_self]) fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, List.getElem_zip, distArray_eq_drop_take hb, List.getElem_take,
      List.getElem_drop, List.getElem_ofFn, saved2Vec, lisLevelState_eq,
      wvec2_getD_0, wvec2_getD_1, P1]
  have hs5_sp : s5.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st4, colsW, S, lisTreeStepSpace]; rw [packPair_length]
        have := distArray_length_le hb (fun newX ↦
          encodeNatWord w (blockSubPermCol P1 (lisLevelBlockMat π (d + 1)) newX)) u
        have := hsaved2_len u; omega)
      (fun u ↦ by
        have h' := congrFun hs5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [length_flatMap_wvec]; have := distArray_length_le hb (lisLevelState π (d + 1) w) u
        dsimp only [S, lisTreeStepSpace]; omega)
  have hR_eq : R = rRel + (1 + ((rBB + 2) + (1 + ((rBox + 2) + 1)))) := by
    dsimp only [R, lisTreeStepRounds, rRel, rBB, rBox]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; dsimp only [Q]; unfold lisTreeStepProto
    change (s0.seq rRel (s1.seq 1 (s2.seq (rBB + 2) (s3.seq 1 (s4.seq (rBox + 2) s5))))).run
      init _ u = _
    rw [MPCProtocol.run_seq, hs0_run, MPCProtocol.run_seq, hs1_run, MPCProtocol.run_seq, hs2_run,
      MPCProtocol.run_seq, hs3_run, MPCProtocol.run_seq, hs4_run, hs5_run]
  · rw [hR_eq]; dsimp only [Q]; unfold lisTreeStepProto
    change (s0.seq rRel (s1.seq 1 (s2.seq (rBB + 2)
      (s3.seq 1 (s4.seq (rBox + 2) s5))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hs0_sp ?_; rw [hs0_run]
    refine MPCProtocol.respectsSpace_seq hs1_sp ?_; rw [hs1_run]
    refine MPCProtocol.respectsSpace_seq hs2_sp ?_; rw [hs2_run]
    refine MPCProtocol.respectsSpace_seq hs3_sp ?_; rw [hs3_run]
    refine MPCProtocol.respectsSpace_seq hs4_sp ?_; rw [hs4_run]
    exact hs5_sp

end LISTreeStepProtocol

end Papers.arxiv_2404_13486
