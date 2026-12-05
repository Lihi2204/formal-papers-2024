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

public import Papers.arxiv_2404_13486.UnitMongeGridBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Fixed-Width MPC Grid-Line Cut and Boundary-Difference Protocol

This module completes Section 3.2 (`main.tex:541-583`) of Jaehyun Koo, *An Optimal MPC Algorithm
for Subunit-Monge Matrix Multiplication, with Applications to LIS* (`arXiv:2404.13486`), assembling
Phases A–C from `UnitMongeGridBase` into the unified fixed-width protocol `unitMongeGridLineProto`
and specializing it to both vertical (`unitMongeGridLine_col_spec`) and horizontal
(`unitMongeGridLine_row_spec`) grid lines.

## Main definitions

- `unitMongeGridLineProto`: unified fixed-width Section 3.2 protocol over `Fin (2 ^ w)`.

## Main results

- `gridPrepDelta_correct_and_space`, `gridDeltaOneLevel_correct_and_space`,
  `gridFinish_correct_and_space`: Phase C sub-stage specifications.
- `unitMongeGridLine_correct_and_space`: generic Section 3.2 correctness and `O_δ(b)` space bound.
- `unitMongeGridLine_col_spec`, `unitMongeGridLine_row_spec`: vertical and horizontal grid-line
  specializations producing flat `WVec w 2` tables distributed via `distArray ((qG + 1) * h)`.
-/

public section

namespace Papers.arxiv_2404_13486

section UnitMongeGridLine

/-- Local transition between Phase B and Phase C: reconstruct cuts `optCutFromCmp` from tree
descent outputs and initialize base-`H` prefix-sum accumulators. -/
def gridPrepDelta (h qG b w m : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let n := m * b
  MPCProtocol.localStep fun u mem ↦
    let (descState, saved) := unpackPair mem
    let savedPC := saved.take (2 * b)
    let adjVal0 := saved.drop (2 * b)
    let lines := ownedLines m qG u
    let cuts := (List.finRange lines.length).flatMap fun idxL ↦
      let cmpL : Fin h → Fin h → ℕ := fun q r ↦
        let baseS := idxL.val * (2 * h * h) + (q.val * h + r.val) * 2
        let v := (descState.getD baseS (encodeNatWord w 0)).val
        min (v + 1) (n + 1)
      (List.finRange h).map fun k ↦ encodeNatWord w (optCutFromCmp h n cmpL k)
    let acc0 := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).map fun k ↦
        let val0 := decodeBiasInt n (adjVal0.getD (idxL.val * h + k.val) (encodeNatWord w 0))
        encodeBiasInt w (3 * n) val0
    packPair w acc0 (savedPC ++ cuts)

/-- Phase C single level `t` of Section 3.2: accumulate base-`H` digit-`t` tree increments into
the adjacent boundary difference `δ_{k, k+1}` at `clampFin n (cut - 1)`. -/
def gridDeltaOneLevel (h H G qG b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c)
    (t : ℕ) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let n := m * b
  let stepSz := H ^ t
  let Rsearch := colSortRounds cs.length + 2 * L + 10
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (_, saved) := unpackPair mem
    let permS := saved.take b
    let colS := (saved.drop b).take b
    let cuts := saved.drop (2 * b)
    let arr := ((colS.zip permS).zipIdx).map fun p ↦
      wvec3 (encodeNatWord w ((u.val * b + p.2) / stepSz)) p.1.1 p.1.2
    let lines := ownedLines m qG u
    let qs := (List.finRange lines.length).flatMap fun idxL ↦
      let line := lines[idxL.val]
      (List.finRange h).flatMap fun k ↦
        let cutVal := (cuts.getD (idxL.val * h + k.val) (encodeNatWord w 0)).val
        let pos := min (cutVal - 1) n
        let qNode := pos / H ^ (t + 1)
        let kNext := min (k.val + 1) (h - 1)
        (List.finRange H).flatMap fun d ↦
          [wvec3 (encodeNatWord w (qNode * H + d.val)) (encodeNatWord w kNext)
              (encodeNatWord w (line.val * G)),
           wvec3 (encodeNatWord w (qNode * H + d.val)) (encodeNatWord w k.val)
              (encodeNatWord w (line.val * G))]
    packPair w
      (packPair w (arr.flatMap WVec.toList) ((padToB b (WVec.zero w 3) qs).flatMap WVec.toList))
      mem
  let srch := (fwSearchWVec 3 (by omega) cs hcs1 B L b (2 * b) w).withSaved Rsearch
  let upd : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (ans, prevMem) := unpackPair mem
    let (accW, saved) := unpackPair prevMem
    let cuts := saved.drop (2 * b)
    let lines := ownedLines m qG u
    let nextAcc := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).map fun k ↦
        if k.val + 1 < h then
          let cutVal := (cuts.getD (idxL.val * h + k.val) (encodeNatWord w 0)).val
          let pos := min (cutVal - 1) n
          let digit := (pos / H ^ t) % H
          let oldAcc :=
            decodeBiasInt (3 * n) (accW.getD (idxL.val * h + k.val) (encodeNatWord w 0))
          let baseQ := idxL.val * (2 * h * H) + k.val * (2 * H)
          let deltaSum : ℤ := ∑ d : Fin H,
            if d.val < digit then
              ((ans.getD (baseQ + d.val * 2) (encodeNatWord w 0)).val : ℤ) -
                ((ans.getD (baseQ + d.val * 2 + 1) (encodeNatWord w 0)).val : ℤ)
            else 0
          encodeBiasInt w (3 * n) (oldAcc + deltaSum)
        else
          encodeBiasInt w (3 * n) 0
    packPair w nextAcc saved
  prep.seq 1 (srch.seq (Rsearch + 2) upd)

/-- Final local formatting stage emitting flat 2-word records `(cut, biasedDelta)` per owned
`(line, k)`. -/
def gridFinish (h qG b w m : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let n := m * b
  MPCProtocol.localStep fun u mem ↦
    let (accW, saved) := unpackPair mem
    let cuts := saved.drop (2 * b)
    let lines := ownedLines m qG u
    (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).flatMap fun k ↦
        let cutW := cuts.getD (idxL.val * h + k.val) (encodeNatWord w 0)
        let dVal := decodeBiasInt (3 * n) (accW.getD (idxL.val * h + k.val) (encodeNatWord w 0))
        [cutW, encodeBiasInt w n dVal]

/-- Unified fixed-width Section 3.2 grid-line MPC protocol (`main.tex:541-583`). -/
def unitMongeGridLineProto (h H G qG b T B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let Rstep := colSortRounds cs.length + 2 * L + 14
  let pRoot := gridRootStage h G qG b B L w cs hcs1
  let pDesc := MPCProtocol.seqIter (gridDescendOneLevel h H G qG b T B L w cs hcs1) Rstep T
  let pPrepD := gridPrepDelta h qG b w cs.prod
  let pDelta := MPCProtocol.seqIter (gridDeltaOneLevel h H G qG b B L w cs hcs1) Rstep T
  let pFin := gridFinish h qG b w cs.prod
  pRoot.seq Rstep <| pDesc.seq (T * Rstep) <| pPrepD.seq 1 <| pDelta.seq (T * Rstep) pFin

/-- Helper: Phase C single-level (`gridDeltaOneLevel`) correctness and space theorem. -/
private theorem gridDeltaOneLevel_correct_and_space {h H G qG b T B L w : ℕ}
    (hh : 2 ≤ h) (hH : 1 ≤ H) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b) (hmL : cs.prod ≤ B ^ L)
    (hnT : cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hHT_w : H ^ T < 2 ^ w) (h6n_w : 6 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : gridLineSpace B L b < 2 ^ w)
    (perm : Fin (cs.prod * b) → Fin (cs.prod * b)) (col : Fin (cs.prod * b) → Fin h)
    (f : Fin (cs.prod * qG + 1) → Fin h → Fin h → Fin (cs.prod * b + 1) → ℤ)
    (hf_bound : ∀ line q r, q < r → ∀ i : Fin (cs.prod * b + 1),
      -((cs.prod * b : ℕ) : ℤ) ≤ f line q r i ∧ f line q r i ≤ (cs.prod * b : ℕ))
    (hf_step : ∀ line q r, q < r → ∀ {stepSz : ℕ}, 0 < stepSz → ∀ wNode : ℕ,
      f line q r (clampFin (cs.prod * b) ((wNode + 1) * stepSz)) -
        f line q r (clampFin (cs.prod * b) (wNode * stepSz)) =
      (rankLt (treeKey perm col stepSz) (toLex (wNode, toLex (r.val, line.val * G))) : ℤ) -
        (rankLt (treeKey perm col stepSz) (toLex (wNode, toLex (q.val, line.val * G))) : ℤ))
    {t : ℕ} (ht : t < T) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod
    let n := m * b
    let Rstep := colSortRounds cs.length + 2 * L + 14
    let S := gridLineSpace B L b
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (perm r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (col r).val) u
    let cutOf : Fin (m * qG + 1) → Fin h → ℕ := fun line k ↦
      optCutFromCmp h n (fun q r ↦ firstPos (f line q r)) k
    let diffBase : Fin (m * qG + 1) → Fin h → Fin h → ℕ → ℕ → ℤ := fun line q r t' wNode ↦
      (rankLt (treeKey perm col (H ^ t'))
        (toLex (wNode, toLex (r.val, line.val * G))) : ℤ) -
      (rankLt (treeKey perm col (H ^ t'))
        (toLex (wNode, toLex (q.val, line.val * G))) : ℤ)
    let cutWords : Fin m → List (Fin (2 ^ w)) := fun u ↦
      let lines := ownedLines m qG u
      (List.finRange lines.length).flatMap fun idxL ↦
        (List.finRange h).map fun k ↦ encodeNatWord w (cutOf lines[idxL.val] k)
    let accAt : ℕ → Fin (m * qG + 1) → Fin h → ℤ := fun t' line k ↦
      if hk : k.val + 1 < h then
        let pos := min (cutOf line k - 1) n
        f line k ⟨k.val + 1, hk⟩ 0 +
          ∑ j : Fin t', ∑ d : Fin H,
            if d.val < (pos / H ^ j.val) % H then
              diffBase line k ⟨k.val + 1, hk⟩ j.val ((pos / H ^ (j.val + 1)) * H + d.val)
            else 0
      else 0
    let accWords : ℕ → Fin m → List (Fin (2 ^ w)) := fun t' u ↦
      let lines := ownedLines m qG u
      (List.finRange lines.length).flatMap fun idxL ↦
        (List.finRange h).map fun k ↦ encodeBiasInt w (3 * n) (accAt t' lines[idxL.val] k)
    let stDelta : ℕ → Fin m → List (Fin (2 ^ w)) := fun t' u ↦
      packPair w (accWords t' u) (init u ++ cutWords u)
    (gridDeltaOneLevel h H G qG b B L w cs hcs1 t).run (stDelta t) Rstep = stDelta (t + 1) ∧
    (gridDeltaOneLevel h H G qG b B L w cs hcs1 t).RespectsSpace (stDelta t) Rstep S := by
  intro hcs1 m n Rstep S init cutOf diffBase cutWords accAt accWords stDelta
  have hm_pos : 0 < m := prod_pos_of_ge_one cs hcs1
  have hbnds := gridLine_arith_bounds hh hH hb hm_pos hbEq hq_fit h6n_w hS_w
  rcases hbnds with ⟨hh_w, hM_w, hqG_h, _, h2qG_hH, hline_le_n, _, hS_srch3_w⟩
  have hn_w : n + 1 < 2 ^ w := by change cs.prod * b + 1 < 2 ^ w; omega
  have hb_w : b < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left b hm_pos) (by change cs.prod * b < 2 ^ w; omega)
  have h6n_w' : 2 * (3 * n) + 1 < 2 ^ w := by change 2 * (3 * (cs.prod * b)) + 1 < 2 ^ w; omega
  let Rsearch := colSortRounds cs.length + 2 * L + 10
  let S_srch3 := (3 + 4) * ((L + 1) * B + 1 + 4 * b) + 1
  have hS_eq : S = 14 * ((L + 1) * B + 1) + 64 * b + 5 := rfl
  have hS_ws3 : 2 * (S_srch3 + (4 * b + 1)) + 1 ≤ S := by dsimp only [S_srch3]; rw [hS_eq]; omega
  have hinit_len : ∀ u, (init u).length = 2 * b := fun u ↦ by
    dsimp only [init]; rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; ring
  have hcutWords_le : ∀ u, (cutWords u).length ≤ b := fun u ↦ by
    dsimp only [cutWords]
    rw [flatMap_const_len_length _ _ h (fun _ _ ↦ by simp), List.length_finRange]
    exact le_trans (Nat.mul_le_mul_right h (ownedLines_length_le m qG u)) hqG_h
  have haccWords_le : ∀ t' u, (accWords t' u).length ≤ b := fun t' u ↦ by
    dsimp only [accWords]
    rw [flatMap_const_len_length _ _ h (fun _ _ ↦ by simp), List.length_finRange]
    exact le_trans (Nat.mul_le_mul_right h (ownedLines_length_le m qG u)) hqG_h
  have hstDelta_le : ∀ t' u, (stDelta t' u).length ≤ 4 * b + 1 := fun t' u ↦ by
    dsimp only [stDelta]; rw [packPair_length, List.length_append, hinit_len u]
    have := haccWords_le t' u; have := hcutWords_le u; omega
  have hacc_bound : ∀ t' ≤ T, ∀ line k,
      -(3 * (n : ℤ)) ≤ accAt t' line k ∧ accAt t' line k ≤ 3 * (n : ℤ) := by
    intro t' ht' line k
    dsimp only [accAt]
    by_cases hk : k.val + 1 < h
    · simp only [hk, ↓reduceDIte]
      have hlt : k < ⟨k.val + 1, hk⟩ := by change k.val < k.val + 1; omega
      have hpart := baseHPrefixDiffSum_partial hH (f line k ⟨k.val + 1, hk⟩)
        (diffBase line k ⟨k.val + 1, hk⟩)
        (fun j _ wN ↦ (hf_step line k ⟨k.val + 1, hk⟩ hlt (Nat.pow_pos hH) wN).symm)
        ⟨min (cutOf line k - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ t' ht'
      rw [hpart]
      have b0 := hf_bound line k ⟨k.val + 1, hk⟩ hlt 0
      have b1 := hf_bound line k ⟨k.val + 1, hk⟩ hlt
        (clampFin (cs.prod * b) (min (cutOf line k - 1) n))
      have b2 := hf_bound line k ⟨k.val + 1, hk⟩ hlt
        (clampFin (cs.prod * b) (min (cutOf line k - 1) n / H ^ t' * H ^ t'))
      change -(3 * ((cs.prod * b : ℕ) : ℤ)) ≤ _ ∧ _ ≤ 3 * ((cs.prod * b : ℕ) : ℤ)
      dsimp only [n] at b1 b2 ⊢
      omega
    · simp only [hk, ↓reduceDIte]; omega
  let stepSz := H ^ t
  let At : Fin n → WVec w 3 := fun r ↦
    wvec3 (encodeNatWord w (r.val / stepSz))
      (encodeNatWord w (col r).val) (encodeNatWord w (perm r).val)
  let qsT : Fin m → List (WVec w 3) := fun u ↦
    let lines := ownedLines m qG u
    (List.finRange lines.length).flatMap fun idxL ↦
      let line := lines[idxL.val]
      (List.finRange h).flatMap fun k ↦
        let pos := min (cutOf line k - 1) n
        let qNode := pos / H ^ (t + 1)
        let kNext := min (k.val + 1) (h - 1)
        (List.finRange H).flatMap fun d ↦
          [wvec3 (encodeNatWord w (qNode * H + d.val)) (encodeNatWord w kNext)
              (encodeNatWord w (line.val * G)),
           wvec3 (encodeNatWord w (qNode * H + d.val)) (encodeNatWord w k.val)
              (encodeNatWord w (line.val * G))]
  have hqsT_len : ∀ u, (qsT u).length = (ownedLines m qG u).length * (2 * h * H) := fun u ↦ by
    dsimp only [qsT]
    rw [flatMap_const_len_length _ _ (2 * h * H) fun idxL _ ↦ by
      rw [flatMap_const_len_length _ _ (2 * H) fun k _ ↦ by
        rw [flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl), List.length_finRange]; ring,
        List.length_finRange]; ring, List.length_finRange]
  have hqsT_le : ∀ u, (qsT u).length ≤ b := fun u ↦ by
    rw [hqsT_len u]
    calc (ownedLines m qG u).length * (2 * h * H) ≤ (qG + 1) * (2 * h * H) :=
          Nat.mul_le_mul_right _ (ownedLines_length_le m qG u)
      _ = 2 * (qG + 1) * h * H := by ring
      _ ≤ b := h2qG_hH
  have hcut_read : ∀ (u : Fin m) (idxL : Fin (ownedLines m qG u).length) (k : Fin h),
      ((cutWords u).getD (idxL.val * h + k.val) (encodeNatWord w 0)).val =
        cutOf (ownedLines m qG u)[idxL.val] k := fun u idxL k ↦ by
    dsimp only [cutWords]; rw [getD_flatMap2]
    exact encodeNatWord_val (lt_of_le_of_lt (optCutFromCmp_le h n _ k) hn_w)
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (_, saved) := unpackPair mem
    let permS := saved.take b; let colS := (saved.drop b).take b
    let cuts := saved.drop (2 * b)
    let arr := ((colS.zip permS).zipIdx).map fun p ↦
      wvec3 (encodeNatWord w ((u.val * b + p.2) / stepSz)) p.1.1 p.1.2
    let lines := ownedLines m qG u
    let qs := (List.finRange lines.length).flatMap fun idxL ↦
      let line := lines[idxL.val]
      (List.finRange h).flatMap fun k ↦
        let cutVal := (cuts.getD (idxL.val * h + k.val) (encodeNatWord w 0)).val
        let pos := min (cutVal - 1) n
        let qNode := pos / H ^ (t + 1)
        let kNext := min (k.val + 1) (h - 1)
        (List.finRange H).flatMap fun d ↦
          [wvec3 (encodeNatWord w (qNode * H + d.val)) (encodeNatWord w kNext)
              (encodeNatWord w (line.val * G)),
           wvec3 (encodeNatWord w (qNode * H + d.val)) (encodeNatWord w k.val)
              (encodeNatWord w (line.val * G))]
    packPair w
      (packPair w (arr.flatMap WVec.toList) ((padToB b (WVec.zero w 3) qs).flatMap WVec.toList))
      mem
  let srch := (fwSearchWVec 3 (by omega) cs hcs1 B L b (2 * b) w).withSaved Rsearch
  let upd : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (ans, prevMem) := unpackPair mem
    let (accW, saved) := unpackPair prevMem
    let cuts := saved.drop (2 * b)
    let lines := ownedLines m qG u
    let nextAcc := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).map fun k ↦
        if k.val + 1 < h then
          let cutVal := (cuts.getD (idxL.val * h + k.val) (encodeNatWord w 0)).val
          let pos := min (cutVal - 1) n
          let digit := (pos / H ^ t) % H
          let oldAcc :=
            decodeBiasInt (3 * n) (accW.getD (idxL.val * h + k.val) (encodeNatWord w 0))
          let baseQ := idxL.val * (2 * h * H) + k.val * (2 * H)
          let deltaSum : ℤ := ∑ d : Fin H,
            if d.val < digit then
              ((ans.getD (baseQ + d.val * 2) (encodeNatWord w 0)).val : ℤ) -
                ((ans.getD (baseQ + d.val * 2 + 1) (encodeNatWord w 0)).val : ℤ)
            else 0
          encodeBiasInt w (3 * n) (oldAcc + deltaSum)
        else
          encodeBiasInt w (3 * n) 0
    packPair w nextAcc saved
  let stC1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w ((distArray b At u).flatMap WVec.toList)
      ((padToB b (WVec.zero w 3) (qsT u)).flatMap WVec.toList)) (stDelta t u)
  let stC2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((padToB b (WVec.zero w 3) (qsT u)).map
      fun q ↦ encodeNatWord w (rankLt At q)) (stDelta t u)
  have hprep_run : prep.run (stDelta t) 1 = stC1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [stDelta, stC1]
    rw [unpackPair_packPair (lt_of_le_of_lt (haccWords_le t u) hb_w)]
    dsimp only []
    have hdrop2b : (init u ++ cutWords u).drop (2 * b) = cutWords u :=
      List.drop_left' (hinit_len u)
    rw [hdrop2b]; dsimp only [init]
    rw [List.append_assoc, List.take_left' (distArray_length_eq hb _ u),
      List.drop_left' (distArray_length_eq hb _ u), List.take_left' (distArray_length_eq hb _ u)]
    congr 1
    congr 1
    · congr 1
      rw [zip_distArray_eq hb perm col u, distArray_eq_map_finRange hb,
        zipIdx_map_finRange, List.map_map]
      exact List.map_congr_left fun off _ ↦ by simp only [Function.comp_apply, At, mulAddFin_val]
    · congr 2
      dsimp only [qsT]
      refine List.flatMap_congr fun idxL _ ↦ List.flatMap_congr fun k _ ↦ ?_
      rw [hcut_read u idxL k]
  have hprep_sp : prep.RespectsSpace (stDelta t) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hstDelta_le t u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hprep_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [stC1]
        rw [packPair_length, packPair_length, length_flatMap_wvec, length_flatMap_wvec,
          distArray_length_eq hb, padToB_length _ (hqsT_le u), hS_eq]
        have := hstDelta_le t u; omega)
  have hsrch_spec := fwLocalBatchSearch_correct_and_space (k := 3) (B := B) (L := L) (b := b)
    (w := w) (sS := 4 * b + 1) (by omega) hB hL hb cs hcs hmL h10 hL_w hB_w hM_w hS_srch3_w
    At qsT hqsT_le (stDelta t) (hstDelta_le t)
  have hqsT_idx_lt : ∀ (u : Fin m) (idxL : Fin (ownedLines m qG u).length) (k : Fin h)
      (d : Fin H) (p : ℕ), p < 2 →
      idxL.val * (2 * h * H) + k.val * (2 * H) + d.val * 2 + p < (qsT u).length := by
    intro u idxL k d p hp
    rw [hqsT_len u]
    have h1' : k.val * (2 * H) + d.val * 2 + p < 2 * h * H := by
      have hm1 : (k.val + 1) * (2 * H) ≤ h * (2 * H) := Nat.mul_le_mul_right _ k.isLt
      have hexp1 : (k.val + 1) * (2 * H) = k.val * (2 * H) + 2 * H := by ring
      have hexp2 : h * (2 * H) = 2 * h * H := by ring
      have hd' := d.isLt; omega
    have h2' : (idxL.val + 1) * (2 * h * H) ≤ (ownedLines m qG u).length * (2 * h * H) :=
      Nat.mul_le_mul_right _ idxL.isLt
    have hexp3 : (idxL.val + 1) * (2 * h * H) = idxL.val * (2 * h * H) + 2 * h * H := by ring
    omega
  have hupd_run : upd.run stC2 1 = stDelta (t + 1) := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [stC2, stDelta]
    have hlen_act : ((padToB b (WVec.zero w 3) (qsT u)).map
        fun q ↦ encodeNatWord w (rankLt At q)).length < 2 ^ w := by
      rw [List.length_map, padToB_length _ (hqsT_le u)]; exact hb_w
    rw [unpackPair_packPair hlen_act]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (haccWords_le t u) hb_w)]
    dsimp only []
    rw [List.drop_left' (hinit_len u)]
    congr 1
    dsimp only [accWords]
    refine List.flatMap_congr fun idxL _ ↦ List.map_congr_left fun k _ ↦ ?_
    by_cases hk : k.val + 1 < h
    · simp only [hk, ↓reduceIte]
      rw [hcut_read u idxL k, getD_flatMap2]
      have hbnd := hacc_bound t (le_of_lt ht) (ownedLines m qG u)[idxL.val] k
      rw [decodeBiasInt_encodeBiasInt (by omega) (by omega)]
      congr 1
      dsimp only [accAt]; simp only [hk, ↓reduceDIte, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last, add_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs
      · set line := (ownedLines m qG u)[idxL.val]
        set pos := min (cutOf line k - 1) n
        set qNode := pos / H ^ (t + 1)
        have hwNode_lt : qNode * H + d.val < 2 ^ w := by
          have hpos_lt : pos < H ^ T := lt_of_le_of_lt (min_le_right _ _) hnT
          have h1' : qNode * H + d.val < H ^ T := by
            have hdiv_lt : (qNode * H + d.val) * H ^ t < H ^ T := by
              have h2' : qNode * H ^ (t + 1) + H ^ (t + 1) ≤ H ^ T := by
                have hd1 : qNode < H ^ (T - (t + 1)) := by
                  dsimp only [qNode]
                  refine Nat.div_lt_of_lt_mul ?_
                  rw [← pow_add, show t + 1 + (T - (t + 1)) = T by omega]; exact hpos_lt
                have hm1 : (qNode + 1) * H ^ (t + 1) ≤ H ^ (T - (t + 1)) * H ^ (t + 1) :=
                  Nat.mul_le_mul_right _ hd1
                rw [← pow_add, show T - (t + 1) + (t + 1) = T by omega] at hm1
                have hexp : (qNode + 1) * H ^ (t + 1) = qNode * H ^ (t + 1) + H ^ (t + 1) := by ring
                omega
              have h3' : d.val * H ^ t < H ^ (t + 1) := by
                rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right d.isLt (Nat.pow_pos hH)
              have h4' : (qNode * H + d.val) * H ^ t =
                  qNode * H ^ (t + 1) + d.val * H ^ t := by rw [pow_succ]; ring
              omega
            exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos hH)) hdiv_lt
          exact lt_trans h1' hHT_w
        have hkNext_eq : min (k.val + 1) (h - 1) = k.val + 1 := Nat.min_eq_left (by omega)
        have hget_t : ∀ (p : ℕ) (hp : p < 2),
            (((padToB b (WVec.zero w 3) (qsT u)).map
              fun x ↦ encodeNatWord w (rankLt At x)).getD
              (idxL.val * (2 * h * H) + k.val * (2 * H) + d.val * 2 + p)
              (encodeNatWord w 0)).val =
            rankLt (treeKey perm col stepSz) (toLex (qNode * H + d.val,
              toLex ((if p = 0 then (⟨k.val + 1, hk⟩ : Fin h) else k).val, line.val * G))) := by
          intro p hp
          have hidx_lt := hqsT_idx_lt u idxL k d p hp
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            ← List.getElem?_take_of_lt hidx_lt (l := padToB b (WVec.zero w 3) (qsT u)),
            take_padToB, List.getElem?_eq_getElem hidx_lt,
            Option.map_some, Option.getD_some]
          have hqval := getD_flatMap3_pair (ownedLines m qG u).length h H
            (fun a b c ↦
              let ln := (ownedLines m qG u)[a.val]
              let ps := min (cutOf ln b - 1) n
              let qN := ps / H ^ (t + 1)
              let kN := min (b.val + 1) (h - 1)
              [wvec3 (encodeNatWord w (qN * H + c.val)) (encodeNatWord w kN)
                  (encodeNatWord w (ln.val * G)),
               wvec3 (encodeNatWord w (qN * H + c.val)) (encodeNatWord w b.val)
                  (encodeNatWord w (ln.val * G))])
            2 (fun _ _ _ ↦ rfl) (WVec.zero w 3) idxL k d p hp
          have hidx_eq : idxL.val * (2 * h * H) + (k.val * H + d.val) * 2 + p =
              idxL.val * (2 * h * H) + k.val * (2 * H) + d.val * 2 + p := by ring
          rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
            Option.getD_some] at hqval
          change (encodeNatWord w (rankLt At ((qsT u)[_]'(hidx_lt)))).val = _
          rw [hqval]
          have hrk : rankLt At (([wvec3 (encodeNatWord w (qNode * H + d.val))
              (encodeNatWord w (min (k.val + 1) (h - 1))) (encodeNatWord w (line.val * G)),
            wvec3 (encodeNatWord w (qNode * H + d.val)) (encodeNatWord w k.val)
              (encodeNatWord w (line.val * G))])[p]'hp) =
            rankLt (treeKey perm col stepSz) (toLex (qNode * H + d.val,
              toLex ((if p = 0 then (⟨k.val + 1, hk⟩ : Fin h) else k).val, line.val * G))) := by
            have hline_lt : line.val * G < n + 1 := Nat.lt_succ_of_le (hline_le_n line)
            rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
            · simp only [hkNext_eq]
              exact rankLt_wvec3_treeKey hn_w hh_w perm col hwNode_lt
                ⟨k.val + 1, hk⟩ ⟨line.val * G, hline_lt⟩
            · exact rankLt_wvec3_treeKey hn_w hh_w perm col hwNode_lt k ⟨line.val * G, hline_lt⟩
          rw [hrk, encodeNatWord_val (lt_of_le_of_lt (rankLt_le_card ..) (by omega))]
        have h0 := hget_t 0 (by omega)
        have h1' := hget_t 1 (by omega)
        simp only [Nat.add_zero, ↓reduceIte] at h0
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h1'
        simp only [← add_assoc]
        rw [h0, h1']
      · rfl
    · simp only [hk, ↓reduceIte, accAt, ↓reduceDIte]
  have hupd_sp : upd.RespectsSpace stC2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [stC2]; rw [packPair_length, List.length_map, padToB_length _ (hqsT_le u), hS_eq]
        have := hstDelta_le t u; omega)
      (fun u ↦ by
        have h' := congrFun hupd_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        exact le_trans (hstDelta_le (t + 1) u) (by rw [hS_eq]; omega))
  have hR : Rstep = 1 + ((Rsearch + 2) + 1) := by dsimp only [Rstep, Rsearch]; omega
  rw [hR]; unfold gridDeltaOneLevel
  refine ⟨?_, ?_⟩
  · change (prep.seq 1 (srch.seq (Rsearch + 2) upd)).run (stDelta t) _ = _
    funext u
    rw [MPCProtocol.run_seq, hprep_run, MPCProtocol.run_seq, funext hsrch_spec.1, hupd_run]
  · change (prep.seq 1 (srch.seq (Rsearch + 2) upd)).RespectsSpace (stDelta t) _ S
    refine MPCProtocol.respectsSpace_seq hprep_sp ?_; rw [hprep_run]
    refine MPCProtocol.respectsSpace_seq (MPCProtocol.respectsSpace_mono hsrch_spec.2 hS_ws3) ?_
    rw [funext hsrch_spec.1]; exact hupd_sp

/-- Generic correctness and space theorem for `unitMongeGridLineProto` on any `(perm, col)`
whose target monotone function `f L q r : Fin (n + 1) → ℤ` satisfies the root `rankLt` formula
and 2-query `treeKey` increment formula. -/
theorem unitMongeGridLine_correct_and_space {h H G qG b T B L w : ℕ}
    (hh : 2 ≤ h) (hH : 1 ≤ H) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b) (hmL : cs.prod ≤ B ^ L)
    (hnT : cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hHT_w : H ^ T < 2 ^ w) (h6n_w : 6 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : gridLineSpace B L b < 2 ^ w)
    (perm : Fin (cs.prod * b) → Fin (cs.prod * b)) (col : Fin (cs.prod * b) → Fin h)
    (f : Fin (cs.prod * qG + 1) → Fin h → Fin h → Fin (cs.prod * b + 1) → ℤ)
    (hf_mono : ∀ line q r, q < r → Monotone (f line q r))
    (hf_zero_le : ∀ line q r, q < r → f line q r 0 ≤ 0)
    (hf_bound : ∀ line q r, q < r → ∀ i : Fin (cs.prod * b + 1),
      -((cs.prod * b : ℕ) : ℤ) ≤ f line q r i ∧ f line q r i ≤ (cs.prod * b : ℕ))
    (hf_root : ∀ line q r, q < r →
      f line q r 0 = ∑ x : Fin h, if q ≤ x ∧ x < r then
        (rankLt (rootKey perm col) (toLex (x.val, line.val * G)) : ℤ) -
          (((x.val + 1) * ((cs.prod * b) / h) : ℕ) : ℤ)
      else 0)
    (hf_step : ∀ line q r, q < r → ∀ {stepSz : ℕ}, 0 < stepSz → ∀ wNode : ℕ,
      f line q r (clampFin (cs.prod * b) ((wNode + 1) * stepSz)) -
        f line q r (clampFin (cs.prod * b) (wNode * stepSz)) =
      (rankLt (treeKey perm col stepSz) (toLex (wNode, toLex (r.val, line.val * G))) : ℤ) -
        (rankLt (treeKey perm col stepSz) (toLex (wNode, toLex (q.val, line.val * G))) : ℤ)) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod
    let n := m * b
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (perm r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (col r).val) u
    let cutOf : Fin (m * qG + 1) → Fin h → ℕ := fun line k ↦
      optCutFromCmp h n (fun q r ↦ firstPos (f line q r)) k
    let deltaOf : Fin (m * qG + 1) → Fin h → ℤ := fun line k ↦
      if hk : k.val + 1 < h then f line k ⟨k.val + 1, hk⟩ (clampFin n (cutOf line k - 1)) else 0
    let lineTable : Fin ((m * qG + 1) * h) → WVec w 2 := fun idx ↦
      let line : Fin (m * qG + 1) :=
        ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (m * qG + 1) h ▸ idx.isLt)⟩
      let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
      wvec2 (encodeNatWord w (cutOf line k)) (encodeBiasInt w n (deltaOf line k))
    let P := unitMongeGridLineProto h H G qG b T B L w cs hcs1
    let R := gridLineRounds cs.length L T
    let S := gridLineSpace B L b
    (∀ u : Fin m, P.run init R u = (distArray ((qG + 1) * h) lineTable u).flatMap WVec.toList) ∧
    P.RespectsSpace init R S := by
  intro hcs1 m n init cutOf deltaOf lineTable P R S
  have hm_pos : 0 < m := prod_pos_of_ge_one cs hcs1
  have hbnds := gridLine_arith_bounds hh hH hb hm_pos hbEq hq_fit h6n_w hS_w
  rcases hbnds with ⟨_, _, hqG_h, h2qG_hh, _, _, _, _⟩
  have hS_eq : S = 14 * ((L + 1) * B + 1) + 64 * b + 5 := rfl
  have hb_w : b < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left b hm_pos) (by change cs.prod * b < 2 ^ w; omega)
  have h2n_w : 2 * n + 1 < 2 ^ w := by change 2 * (cs.prod * b) + 1 < 2 ^ w; omega
  have h6n_w' : 2 * (3 * n) + 1 < 2 ^ w := by change 2 * (3 * (cs.prod * b)) + 1 < 2 ^ w; omega
  let Rstep := colSortRounds cs.length + 2 * L + 14
  let diffDesc : Fin (m * qG + 1) → Fin h → Fin h → ℕ → ℕ → ℤ := fun line q r s wNode ↦
    (rankLt (treeKey perm col (H ^ (T - 1 - s)))
      (toLex (wNode, toLex (r.val, line.val * G))) : ℤ) -
    (rankLt (treeKey perm col (H ^ (T - 1 - s)))
      (toLex (wNode, toLex (q.val, line.val * G))) : ℤ)
  let diffBase : Fin (m * qG + 1) → Fin h → Fin h → ℕ → ℕ → ℤ := fun line q r t wNode ↦
    (rankLt (treeKey perm col (H ^ t)) (toLex (wNode, toLex (r.val, line.val * G))) : ℤ) -
    (rankLt (treeKey perm col (H ^ t)) (toLex (wNode, toLex (q.val, line.val * G))) : ℤ)
  let descAt : ℕ → Fin (m * qG + 1) → Fin h → Fin h → ℕ × ℤ := fun s line q r ↦
    if q < r then treeDescend H (diffDesc line q r) (f line q r 0) s else (0, 0)
  let descWords : ℕ → Fin m → List (Fin (2 ^ w)) := fun s u ↦
    let lines := ownedLines m qG u
    (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).flatMap fun q ↦
        (List.finRange h).flatMap fun r ↦
          let res := descAt s lines[idxL.val] q r
          [encodeNatWord w res.1, encodeBiasInt w n res.2]
  let adjVal0Words : Fin m → List (Fin (2 ^ w)) := fun u ↦
    let lines := ownedLines m qG u
    (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).map fun k ↦
        encodeBiasInt w n (if hk : k.val + 1 < h then f lines[idxL.val] k ⟨k.val + 1, hk⟩ 0 else 0)
  let stDesc : ℕ → Fin m → List (Fin (2 ^ w)) := fun s u ↦
    packPair w (descWords s u) (init u ++ adjVal0Words u)
  let cutWords : Fin m → List (Fin (2 ^ w)) := fun u ↦
    let lines := ownedLines m qG u
    (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).map fun k ↦ encodeNatWord w (cutOf lines[idxL.val] k)
  let accAt : ℕ → Fin (m * qG + 1) → Fin h → ℤ := fun t line k ↦
    if hk : k.val + 1 < h then
      let pos := min (cutOf line k - 1) n
      f line k ⟨k.val + 1, hk⟩ 0 +
        ∑ j : Fin t, ∑ d : Fin H,
          if d.val < (pos / H ^ j.val) % H then
            diffBase line k ⟨k.val + 1, hk⟩ j.val ((pos / H ^ (j.val + 1)) * H + d.val)
          else 0
    else 0
  let accWords : ℕ → Fin m → List (Fin (2 ^ w)) := fun t u ↦
    let lines := ownedLines m qG u
    (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).map fun k ↦ encodeBiasInt w (3 * n) (accAt t lines[idxL.val] k)
  let stDelta : ℕ → Fin m → List (Fin (2 ^ w)) := fun t u ↦
    packPair w (accWords t u) (init u ++ cutWords u)
  have hinit_len : ∀ u, (init u).length = 2 * b := fun u ↦ by
    dsimp only [init]; rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; ring
  have hdescWords_le : ∀ s u, (descWords s u).length ≤ b := fun s u ↦ by
    dsimp only [descWords]
    rw [flatMap_const_len_length _ _ (2 * h * h) fun idxL _ ↦ by
      rw [flatMap_const_len_length _ _ (2 * h) fun q _ ↦ by
        rw [flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl), List.length_finRange]; ring,
        List.length_finRange]; ring, List.length_finRange]
    calc (ownedLines m qG u).length * (2 * h * h) ≤ (qG + 1) * (2 * h * h) :=
          Nat.mul_le_mul_right _ (ownedLines_length_le m qG u)
      _ = 2 * (qG + 1) * h * h := by ring
      _ ≤ b := h2qG_hh
  have hadj_le : ∀ u, (adjVal0Words u).length ≤ b := fun u ↦ by
    dsimp only [adjVal0Words]
    rw [flatMap_const_len_length _ _ h (fun _ _ ↦ by simp), List.length_finRange]
    exact le_trans (Nat.mul_le_mul_right h (ownedLines_length_le m qG u)) hqG_h
  have hcutWords_le : ∀ u, (cutWords u).length ≤ b := fun u ↦ by
    dsimp only [cutWords]
    rw [flatMap_const_len_length _ _ h (fun _ _ ↦ by simp), List.length_finRange]
    exact le_trans (Nat.mul_le_mul_right h (ownedLines_length_le m qG u)) hqG_h
  have haccWords_le : ∀ t u, (accWords t u).length ≤ b := fun t u ↦ by
    dsimp only [accWords]
    rw [flatMap_const_len_length _ _ h (fun _ _ ↦ by simp), List.length_finRange]
    exact le_trans (Nat.mul_le_mul_right h (ownedLines_length_le m qG u)) hqG_h
  have hstDesc_le : ∀ s u, (stDesc s u).length ≤ 4 * b + 1 := fun s u ↦ by
    dsimp only [stDesc]; rw [packPair_length, List.length_append, hinit_len u]
    have := hdescWords_le s u; have := hadj_le u; omega
  have hstDelta_le : ∀ t u, (stDelta t u).length ≤ 4 * b + 1 := fun t u ↦ by
    dsimp only [stDelta]; rw [packPair_length, List.length_append, hinit_len u]
    have := haccWords_le t u; have := hcutWords_le u; omega
  -- Phase A
  have hroot := gridRootStage_correct_and_space hh hH hb hB hL hbEq hq_fit cs hcs hmL
    h10 hL_w hB_w h6n_w hS_w perm col f hf_root
  have hroot_eq : (fun u ↦ packPair w
      (let lines := ownedLines m qG u
       (List.finRange lines.length).flatMap fun idxL ↦
         (List.finRange h).flatMap fun q ↦
           (List.finRange h).flatMap fun r ↦
             [encodeNatWord w 0, encodeBiasInt w n (if q < r then f lines[idxL.val] q r 0 else 0)])
      (init u ++ adjVal0Words u)) = stDesc 0 := by
    funext u; dsimp only [stDesc, descWords]
    congr 1; refine List.flatMap_congr fun idxL _ ↦ List.flatMap_congr fun q _ ↦
      List.flatMap_congr fun r _ ↦ ?_
    by_cases hqr : q < r <;> simp only [descAt, hqr, ↓reduceIte, treeDescend_zero]
  dsimp only at hroot
  rw [hroot_eq] at hroot
  -- Phase B
  have hdesc_full := MPCProtocol.seqIter_run_and_space (rStep := Rstep) (S := S)
    (gridDescendOneLevel h H G qG b T B L w cs hcs1) stDesc T
    (fun u ↦ le_trans (hstDesc_le 0 u) (by rw [hS_eq]; omega))
    (fun s hs ↦ gridDescendOneLevel_correct_and_space hh hH hb hB hL hbEq hq_fit cs hcs hmL hnT
      h10 hL_w hB_w hHT_w h6n_w hS_w perm col f hf_mono hf_zero_le hf_bound hf_step
      adjVal0Words hadj_le hs)
  -- Phase B -> C (`gridPrepDelta`)
  have hprepD_run : (gridPrepDelta h qG b w m).run (stDesc T) 1 = stDelta 0 := by
    funext u; rw [gridPrepDelta, MPCProtocol.run_localStep]; dsimp only [stDesc, stDelta]
    rw [unpackPair_packPair (lt_of_le_of_lt (hdescWords_le T u) hb_w)]
    dsimp only []
    rw [List.take_left' (hinit_len u), List.drop_left' (hinit_len u)]
    congr 1
    · dsimp only [accWords, adjVal0Words]
      refine List.flatMap_congr fun idxL _ ↦ List.map_congr_left fun k _ ↦ ?_
      rw [getD_flatMap2]
      by_cases hk : k.val + 1 < h
      · have hlt : k < ⟨k.val + 1, hk⟩ := by change k.val < k.val + 1; omega
        have hb0 := hf_bound (ownedLines m qG u)[idxL.val] k ⟨k.val + 1, hk⟩ hlt 0
        simp only [hk, ↓reduceDIte, accAt, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        dsimp only [n, m] at hb0 ⊢
        rw [decodeBiasInt_encodeBiasInt (by omega) (by omega)]
      · simp only [hk, ↓reduceDIte, accAt]
        rw [decodeBiasInt_encodeBiasInt (by omega) (by omega)]
    · congr 1
      dsimp only [cutWords]
      refine List.flatMap_congr fun idxL _ ↦ List.map_congr_left fun k _ ↦ ?_
      congr 1
      refine optCutFromCmp_congr rfl _ _ (fun q r hqr ↦ ?_) k
      have hget0 := getD_flatMap3_pair (ownedLines m qG u).length h h
        (fun a b c ↦ let res := descAt T (ownedLines m qG u)[a.val] b c
          [encodeNatWord w res.1, encodeBiasInt w n res.2])
        2 (fun _ _ _ ↦ rfl) (encodeNatWord w 0) idxL q r 0 (by omega)
      dsimp only [descWords]
      simp only [Nat.add_zero] at hget0; rw [hget0]
      set line := (ownedLines m qG u)[idxL.val]
      have hbnd := treeDescend_bounds hH hnT (hf_mono line q r hqr) (hf_zero_le line q r hqr)
        (hf_bound line q r hqr) (diffDesc line q r)
        (fun s' _ wN ↦ (hf_step line q r hqr (Nat.pow_pos hH) wN).symm) T le_rfl
      have hv_w : (treeDescend H (diffDesc line q r) (f line q r 0) T).1 < 2 ^ w :=
        lt_trans hbnd.1 hHT_w
      simp only [descAt, hqr, ↓reduceIte, List.getElem_cons_zero, encodeNatWord_val hv_w]
      exact treeDescend_correct hH hnT (hf_mono line q r hqr) (hf_zero_le line q r hqr)
        (diffDesc line q r) (fun s' _ wN ↦ (hf_step line q r hqr (Nat.pow_pos hH) wN).symm)
  have hprepD_sp : (gridPrepDelta h qG b w m).RespectsSpace (stDesc T) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hstDesc_le T u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hprepD_run u; rw [gridPrepDelta, MPCProtocol.run_localStep] at h'
        rw [h']; exact le_trans (hstDelta_le 0 u) (by rw [hS_eq]; omega))
  -- Phase C
  have hdelta_full := MPCProtocol.seqIter_run_and_space (rStep := Rstep) (S := S)
    (gridDeltaOneLevel h H G qG b B L w cs hcs1) stDelta T
    (fun u ↦ le_trans (hstDelta_le 0 u) (by rw [hS_eq]; omega))
    (fun t ht ↦ gridDeltaOneLevel_correct_and_space hh hH hb hB hL hbEq hq_fit cs hcs hmL hnT
      h10 hL_w hB_w hHT_w h6n_w hS_w perm col f hf_bound hf_step ht)
  -- Final formatting (`gridFinish`)
  have hfin_run : (gridFinish h qG b w m).run (stDelta T) 1 =
      fun u ↦ (distArray ((qG + 1) * h) lineTable u).flatMap WVec.toList := by
    funext u; rw [gridFinish, MPCProtocol.run_localStep]; dsimp only [stDelta]
    rw [unpackPair_packPair (lt_of_le_of_lt (haccWords_le T u) hb_w)]
    dsimp only []
    rw [List.drop_left' (hinit_len u), distArray_lineTable_eq (by omega) lineTable u,
      List.flatMap_assoc]
    have hlines_eq : ∀ l : List (Fin (m * qG + 1)),
        (List.finRange l.length).flatMap (fun idxL ↦
          (List.finRange h).flatMap fun k ↦
            [encodeNatWord w (cutOf l[idxL.val] k), encodeBiasInt w n (deltaOf l[idxL.val] k)]) =
        l.flatMap fun line ↦
          ((List.finRange h).map fun k : Fin h ↦ lineTable ⟨line.val * h + k.val, by
            have h1' : (line.val + 1) * h ≤ (m * qG + 1) * h := Nat.mul_le_mul_right h line.isLt
            have h2' : (line.val + 1) * h = line.val * h + h := by ring
            have hk' := k.isLt; omega⟩).flatMap WVec.toList := fun l ↦ by
      have hl_eq : l = (List.finRange l.length).map fun i ↦ l[i.val] := by
        rw [← List.ofFn_eq_map]; exact List.ofFn_getElem.symm
      conv_rhs => rw [hl_eq]
      rw [List.flatMap_map]
      refine List.flatMap_congr fun idxL _ ↦ ?_
      rw [List.flatMap_map]
      refine List.flatMap_congr fun k _ ↦ ?_
      dsimp only [lineTable]
      have hdiv : (l[idxL.val].val * h + k.val) / h = l[idxL.val].val := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.isLt, add_zero]
      have hmod : (l[idxL.val].val * h + k.val) % h = k.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      have hL_eq : ∀ hlt : (l[idxL.val].val * h + k.val) / h < m * qG + 1,
          (⟨(l[idxL.val].val * h + k.val) / h, hlt⟩ : Fin (m * qG + 1)) = l[idxL.val] :=
        fun _ ↦ Fin.ext hdiv
      have hk_eq : ∀ hlt : (l[idxL.val].val * h + k.val) % h < h,
          (⟨(l[idxL.val].val * h + k.val) % h, hlt⟩ : Fin h) = k :=
        fun _ ↦ Fin.ext hmod
      simp only [wvec2_toList, hL_eq, hk_eq]
    rw [← hlines_eq (ownedLines m qG u)]
    refine List.flatMap_congr fun idxL _ ↦ List.flatMap_congr fun k _ ↦ ?_
    dsimp only [cutWords, accWords]
    rw [getD_flatMap2, getD_flatMap2]
    have haccT_eq : accAt T (ownedLines m qG u)[idxL.val] k =
        deltaOf (ownedLines m qG u)[idxL.val] k := by
      dsimp only [accAt, deltaOf]
      by_cases hk : k.val + 1 < h
      · simp only [hk, ↓reduceDIte]
        have hlt : k < ⟨k.val + 1, hk⟩ := by change k.val < k.val + 1; omega
        set line := (ownedLines m qG u)[idxL.val]
        set pos : Fin (n + 1) := clampFin n (cutOf line k - 1)
        have hpart := baseHPrefixDiffSum_partial hH (f line k ⟨k.val + 1, hk⟩)
          (diffBase line k ⟨k.val + 1, hk⟩)
          (fun j _ wN ↦ (hf_step line k ⟨k.val + 1, hk⟩ hlt (Nat.pow_pos hH) wN).symm) pos T le_rfl
        have hpos_val : pos.val = min (cutOf line k - 1) n := clampFin_val n _
        have hq0 : pos.val / H ^ T = 0 :=
          Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ pos.isLt) hnT)
        have hcl_pos : clampFin n pos.val = pos :=
          Fin.ext (by rw [clampFin_val]; exact Nat.min_eq_left (Nat.le_of_lt_succ pos.isLt))
        have hcl_0 : clampFin n (pos.val / H ^ T * H ^ T) = 0 :=
          Fin.ext (by rw [clampFin_val, hq0, zero_mul]; exact Nat.min_eq_left (Nat.zero_le _))
        rw [hcl_pos, hcl_0] at hpart
        simp only [← hpos_val, hpart]; ring
      · simp only [hk, ↓reduceDIte]
    have hdelta_bnd : -(3 * (n : ℤ)) ≤ accAt T (ownedLines m qG u)[idxL.val] k ∧
        accAt T (ownedLines m qG u)[idxL.val] k ≤ 3 * (n : ℤ) := by
      rw [haccT_eq]; dsimp only [deltaOf]
      by_cases hk : k.val + 1 < h
      · simp only [hk, ↓reduceDIte]
        have hb0 := hf_bound (ownedLines m qG u)[idxL.val] k ⟨k.val + 1, hk⟩
          (by change k.val < k.val + 1; omega)
          (clampFin n (cutOf (ownedLines m qG u)[idxL.val] k - 1))
        dsimp only [n, m] at hb0 ⊢
        omega
      · simp only [hk, ↓reduceDIte]; omega
    rw [decodeBiasInt_encodeBiasInt (by omega) (by omega), haccT_eq]
  have hfin_sp : (gridFinish h qG b w m).RespectsSpace (stDelta T) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hstDelta_le T u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hfin_run u; rw [gridFinish, MPCProtocol.run_localStep] at h'
        rw [h', length_flatMap_wvec]
        have hle := distArray_length_le (Nat.mul_pos (Nat.succ_pos qG) (by omega : 0 < h))
          lineTable u
        calc 2 * (distArray ((qG + 1) * h) lineTable u).length ≤ 2 * ((qG + 1) * h) :=
              Nat.mul_le_mul_left 2 hle
          _ ≤ 2 * b := Nat.mul_le_mul_left 2 hqG_h
          _ ≤ S := by rw [hS_eq]; omega)
  have hRsplit : R = Rstep + (T * Rstep + (1 + (T * Rstep + 1))) := by
    dsimp only [R, Rstep]; rw [gridLineRounds_eq]; ring
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeGridLineProto
    rw [MPCProtocol.run_seq, hroot.1, MPCProtocol.run_seq, hdesc_full.1,
      MPCProtocol.run_seq, hprepD_run, MPCProtocol.run_seq, hdelta_full.1]
    exact congrFun hfin_run u
  · rw [hRsplit]; dsimp only [P]; unfold unitMongeGridLineProto
    refine MPCProtocol.respectsSpace_seq hroot.2 ?_; rw [hroot.1]
    refine MPCProtocol.respectsSpace_seq hdesc_full.2 ?_; rw [hdesc_full.1]
    refine MPCProtocol.respectsSpace_seq hprepD_sp ?_; rw [hprepD_run]
    refine MPCProtocol.respectsSpace_seq hdelta_full.2 ?_; rw [hdelta_full.1]
    exact hfin_sp

/-- Helper bound `-(n : ℤ) ≤ blockDelta hB σA σB q r i j ≤ n` for `q < r`. -/
private lemma blockDelta_abs_le {H B : ℕ} (hB : 0 < B) (σA σB : Equiv.Perm (Fin (H * B)))
    (q r : Fin H) (i j : Fin (H * B + 1)) :
    -((H * B : ℕ) : ℤ) ≤ blockDelta hB σA σB q r i j ∧
    blockDelta hB σA σB q r i j ≤ (H * B : ℕ) := by
  have hF_le : ∀ x : Fin H, blockF hB σA σB x i j ≤ H * B := by
    intro x
    have hsum : ∀ (p : Fin H) (a b : Fin (H * B + 1)), blockDist hB σA σB p a b ≤ B :=
      fun p a b ↦ by
        rw [blockDist_eq_card_unionPerm]
        calc (Finset.univ.filter fun r₀ : Fin (H * B) ↦
                a.val ≤ r₀.val ∧ rowColor σA r₀ = p ∧ (unionPerm hB σA σB r₀).val < b.val).card
            ≤ (Finset.univ.filter fun r₀ : Fin (H * B) ↦ rowColor σA r₀ = p).card :=
              Finset.card_le_card fun r₀ hr₀ ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₀ ⊢; exact hr₀.2.1
          _ = B := card_rowColor_eq hB σA p
    rw [blockF_eq]
    have hcomb :
        (∑ p : Fin H, if p < x then blockDist hB σA σB p i (Fin.last (H * B)) else 0) +
          blockDist hB σA σB x i j +
          (∑ p : Fin H, if x < p then blockDist hB σA σB p 0 j else 0) =
        ∑ p : Fin H, (if p < x then blockDist hB σA σB p i (Fin.last (H * B))
          else if p = x then blockDist hB σA σB x i j
          else blockDist hB σA σB p 0 j) := by
      have hmid : blockDist hB σA σB x i j =
          ∑ p : Fin H, if p = x then blockDist hB σA σB x i j else 0 := by
        simp [Finset.sum_ite_eq']
      rw [hmid, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_trichotomy p x with hlt | rfl | hgt
      · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp
      · simp [not_lt_of_gt hgt, ne_of_gt hgt, hgt]
    rw [hcomb]
    calc _ ≤ ∑ _p : Fin H, B := Finset.sum_le_sum fun p _ ↦ by split_ifs <;> exact hsum ..
      _ = H * B := by simp
  have hq := hF_le q
  have hr := hF_le r
  rw [blockDelta_eq_sub]
  omega

/-- Helper: `firstPos` invariance under `finCongr`. -/
private lemma firstPos_finCongr {n₁ n₂ : ℕ} (hEq : n₁ = n₂)
    (g : Fin (n₂ + 1) → ℤ) (hg : Monotone g) :
    firstPos (fun i : Fin (n₁ + 1) ↦ g (finCongr (by omega) i)) = firstPos g := by
  let e : Fin (n₁ + 1) ≃ Fin (n₂ + 1) := finCongr (by omega)
  have hmono' : Monotone (fun i : Fin (n₁ + 1) ↦ g (e i)) :=
    fun _ _ h ↦ hg (show (e _).val ≤ (e _).val from h)
  have hle1 : firstPos (fun i ↦ g (e i)) ≤ firstPos g := by
    by_contra hgt; push Not at hgt
    have hlt_n : firstPos g < n₁ + 1 := lt_of_lt_of_le hgt (firstPos_le _)
    set p : Fin (n₁ + 1) := ⟨firstPos g, hlt_n⟩
    have hp1 : g (e p) ≤ 0 := (lt_firstPos_iff hmono' p).mp hgt
    have hp2 : ¬ (e p).val < firstPos g := Nat.lt_irrefl _
    rw [lt_firstPos_iff hg (e p)] at hp2
    exact hp2 hp1
  have hle2 : firstPos g ≤ firstPos (fun i ↦ g (e i)) := by
    by_contra hgt; push Not at hgt
    have hlt_n : firstPos (fun i ↦ g (e i)) < n₂ + 1 := lt_of_lt_of_le hgt (firstPos_le _)
    set p : Fin (n₂ + 1) := ⟨firstPos (fun i ↦ g (e i)), hlt_n⟩
    have hp1 : g p ≤ 0 := (lt_firstPos_iff hg p).mp hgt
    have hp2 : ¬ (e.symm p).val < firstPos (fun i ↦ g (e i)) := Nat.lt_irrefl _
    rw [lt_firstPos_iff hmono' (e.symm p)] at hp2
    exact hp2 (by simpa [e] using hp1)
  change firstPos (fun i ↦ g (e i)) = firstPos g
  omega

/-- **Vertical grid-line specialization** of `unitMongeGridLineProto` running on
`(unionPerm, rowColor)`. -/
theorem unitMongeGridLine_col_spec {h H G qG b T B L w : ℕ}
    (hh : 2 ≤ h) (hH : 1 ≤ H) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs_rest : List ℕ)
    (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (hnT : (h :: cs_rest).prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hHT_w : H ^ T < 2 ^ w) (h6n_w : 6 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : gridLineSpace B L b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod
    let n := m * b
    let B_blk := cs_rest.prod * b
    have hB_blk : 0 < B_blk :=
      Nat.mul_pos (prod_pos_of_ge_one cs_rest fun c hc ↦ hcs1 c (List.mem_cons_of_mem h hc)) hb
    have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
    let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let uP : Equiv.Perm (Fin n) := eN.trans ((unionPerm hB_blk σA' σB').trans eN.symm)
    let rC : Fin n → Fin h := fun r ↦ rowColor σA' (eN r)
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (uP r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (rC r).val) u
    let cutCol : Fin (m * qG + 1) → Fin h → ℕ := fun J k ↦
      optCutFromCmp h (h * B_blk) (cmpCol hB_blk σA' σB' (subgridBound (h * B_blk) G J.val)) k
    let deltaCol : Fin (m * qG + 1) → Fin h → ℤ := fun J k ↦
      if hk : k.val + 1 < h then
        blockDelta hB_blk σA' σB' k ⟨k.val + 1, hk⟩
          (clampFin (h * B_blk) (cutCol J k - 1)) (subgridBound (h * B_blk) G J.val)
      else 0
    let colTable : Fin ((m * qG + 1) * h) → WVec w 2 := fun idx ↦
      let J : Fin (m * qG + 1) :=
        ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (m * qG + 1) h ▸ idx.isLt)⟩
      let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
      wvec2 (encodeNatWord w (cutCol J k)) (encodeBiasInt w n (deltaCol J k))
    let P := unitMongeGridLineProto h H G qG b T B L w cs hcs1
    let R := gridLineRounds cs.length L T
    let S := gridLineSpace B L b
    (∀ u : Fin m, P.run init R u = (distArray ((qG + 1) * h) colTable u).flatMap WVec.toList) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1 m n B_blk hB_blk hEqN eN σA' σB' uP rC init cutCol deltaCol colTable P R S
  have hn_div : n / h = B_blk := by rw [hEqN, Nat.mul_div_cancel_left B_blk (by omega)]
  let eN1 : Fin (n + 1) ≃ Fin (h * B_blk + 1) := finCongr (by omega)
  have hsubG : ∀ J : Fin (m * qG + 1),
      (subgridBound (h * B_blk) G J.val).val = J.val * G := fun J ↦ by
    rw [subgridBound_val]
    have hle : J.val * G ≤ h * B_blk := by
      rw [← hEqN]; have h1' := Nat.le_of_lt_succ J.isLt
      calc J.val * G ≤ (m * qG) * G := Nat.mul_le_mul_right G h1'
        _ = m * (qG * G) := by ring
        _ = n := by rw [← hbEq]
    exact Nat.min_eq_left hle
  let fCol : Fin (m * qG + 1) → Fin h → Fin h → Fin (n + 1) → ℤ := fun J q r i ↦
    blockDelta hB_blk σA' σB' q r (eN1 i) (subgridBound (h * B_blk) G J.val)
  have hrank_root : ∀ (x : Fin h) (j : ℕ),
      rankLt (rootKey uP rC) (toLex (x.val, j)) =
        rankLt (rootKey (unionPerm hB_blk σA' σB') (rowColor σA')) (toLex (x.val, j)) :=
    fun x j ↦ by
    rw [rankLt_eq_card_filter, rankLt_eq_card_filter]
    refine Finset.card_bij (fun r _ ↦ eN r) ?_ (fun _ _ _ _ h' ↦ eN.injective h') ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rootKey_lt_iff] at hr ⊢
      have huP : (uP r).val = (unionPerm hB_blk σA' σB' (eN r)).val := rfl
      simpa [rC, huP] using hr
    · intro r' hr'
      refine ⟨eN.symm r', ?_, eN.apply_symm_apply r'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rootKey_lt_iff] at hr' ⊢
      have huP : (uP (eN.symm r')).val = (unionPerm hB_blk σA' σB' r').val := by
        dsimp only [uP, Equiv.trans_apply]; rw [eN.apply_symm_apply]; rfl
      simpa [rC, huP, eN.apply_symm_apply] using hr'
  have hrank_tree : ∀ (stepSz wNode : ℕ) (x : Fin h) (j : ℕ),
      rankLt (treeKey uP rC stepSz) (toLex (wNode, toLex (x.val, j))) =
        rankLt (treeKey (unionPerm hB_blk σA' σB') (rowColor σA') stepSz)
          (toLex (wNode, toLex (x.val, j))) := fun stepSz wNode x j ↦ by
    rw [rankLt_eq_card_filter, rankLt_eq_card_filter]
    exact Finset.card_bij (fun r _ ↦ eN r)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, treeKey_lt_iff] at hr ⊢
        have huP : (uP r).val = (unionPerm hB_blk σA' σB' (eN r)).val := rfl
        have hrV : (eN r).val = r.val := rfl
        simpa [rC, huP, hrV] using hr)
      (fun _ _ _ _ h' ↦ eN.injective h')
      (fun r' hr' ↦ ⟨eN.symm r', by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, treeKey_lt_iff] at hr' ⊢
        have huP : (uP (eN.symm r')).val = (unionPerm hB_blk σA' σB' r').val := by
          dsimp only [uP, Equiv.trans_apply]; rw [eN.apply_symm_apply]; rfl
        have hrV : (eN.symm r').val = r'.val := rfl
        simpa [rC, huP, hrV, eN.apply_symm_apply] using hr', eN.apply_symm_apply r'⟩)
  have hgen := unitMongeGridLine_correct_and_space hh hH hb hB hL hbEq hq_fit cs hcs hmL hnT
    h10 hL_w hB_w hHT_w h6n_w hS_w uP rC fCol
    (fun J q r hqr i₁ i₂ hi ↦
      blockDelta_mono_row hB_blk σA' σB' hqr (show (eN1 i₁).val ≤ (eN1 i₂).val from hi) _)
    (fun J q r hqr ↦ by
      dsimp only [fCol]
      have h0 : eN1 0 = 0 := Fin.ext rfl
      rw [h0, blockDelta_col_zero_eq hB_blk σA' σB' hqr]
      refine Finset.sum_nonpos fun x _ ↦ ?_
      split_ifs
      · rw [rankLt_rootKey_col]
        have hle : blockDist hB_blk σA' σB' x 0 (subgridBound (h * B_blk) G J.val) ≤ B_blk := by
          rw [blockDist_eq_card_unionPerm]
          calc _ ≤ (Finset.univ.filter fun r₀ : Fin (h * B_blk) ↦ rowColor σA' r₀ = x).card :=
                Finset.card_le_card fun _ hr₀ ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₀ ⊢; exact hr₀.2.1
            _ = B_blk := card_rowColor_eq hB_blk σA' x
        have hmul : (x.val + 1) * B_blk = x.val * B_blk + B_blk := by ring
        omega
      · exact le_rfl)
    (fun J q r _ i ↦ by
      have hbnd := blockDelta_abs_le hB_blk σA' σB' q r (eN1 i) (subgridBound (h * B_blk) G J.val)
      have hcast : ((h * B_blk : ℕ) : ℤ) = ((cs.prod * b : ℕ) : ℤ) := by exact_mod_cast hEqN.symm
      dsimp only [fCol]; exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩)
    (fun J q r hqr ↦ by
      dsimp only [fCol]
      have h0 : eN1 0 = 0 := Fin.ext rfl
      rw [h0, blockDelta_col_zero_eq hB_blk σA' σB' hqr, hn_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hqx : q ≤ x ∧ x < r
      · simp only [hqx.1, hqx.2, and_self, ↓reduceIte, hrank_root, hsubG J]
      · simp only [hqx, ↓reduceIte])
    (fun J q r hqr stepSz hst wNode ↦ by
      dsimp only [fCol]
      have h1' : eN1 (clampFin n ((wNode + 1) * stepSz)) =
          ⟨min ((wNode + 1) * stepSz) (h * B_blk), Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
        Fin.ext (by change (clampFin n _).val = _; rw [clampFin_val, hEqN])
      have h2' : eN1 (clampFin n (wNode * stepSz)) =
          ⟨min (wNode * stepSz) (h * B_blk), Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
        Fin.ext (by change (clampFin n _).val = _; rw [clampFin_val, hEqN])
      rw [h1', h2', blockDelta_col_step_rankLt hB_blk σA' σB' hqr hst wNode,
        hrank_tree, hrank_tree, hsubG J])
  have hcut_eq : ∀ J k, optCutFromCmp h n (fun q r ↦ firstPos (fCol J q r)) k = cutCol J k :=
    fun J k ↦ optCutFromCmp_congr hEqN _ _ (fun q r hqr ↦ by
      rw [cmpCol_eq_firstPos hB_blk σA' σB' _ hqr]
      exact firstPos_finCongr hEqN _ (fun _ _ hi ↦ blockDelta_mono_row hB_blk σA' σB' hqr hi _)) k
  refine ⟨fun u ↦ ?_, hgen.2⟩
  rw [hgen.1 u]; congr 2; funext idx
  dsimp only [colTable]
  set J : Fin (m * qG + 1) :=
    ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (m * qG + 1) h ▸ idx.isLt)⟩
  set k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
  rw [hcut_eq J k]
  refine congrArg (wvec2 _) (congrArg (encodeBiasInt w n) ?_)
  dsimp only [deltaCol, k]
  by_cases hk : idx.val % h + 1 < h
  · simp only [hk, ↓reduceDIte, fCol]
    congr 1; apply Fin.ext
    change (clampFin n (cutCol J ⟨idx.val % h, _⟩ - 1)).val =
      (clampFin (h * B_blk) (cutCol J ⟨idx.val % h, _⟩ - 1)).val
    rw [clampFin_val, clampFin_val, hEqN]
  · simp only [hk, ↓reduceDIte]

/-- **Horizontal grid-line specialization** of `unitMongeGridLineProto` running on
`(unionPerm⁻¹, colColor)`. -/
theorem unitMongeGridLine_row_spec {h H G qG b T B L w : ℕ}
    (hh : 2 ≤ h) (hH : 1 ≤ H) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs_rest : List ℕ)
    (hcs : ∀ c ∈ (h :: cs_rest), 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : (h :: cs_rest).prod ≤ B ^ L)
    (hnT : (h :: cs_rest).prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hHT_w : H ^ T < 2 ^ w) (h6n_w : 6 * ((h :: cs_rest).prod * b) + 2 < 2 ^ w)
    (hS_w : gridLineSpace B L b < 2 ^ w)
    (σA σB : Equiv.Perm (Fin ((h :: cs_rest).prod * b))) :
    let cs := h :: cs_rest
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod
    let n := m * b
    let B_blk := cs_rest.prod * b
    have hB_blk : 0 < B_blk :=
      Nat.mul_pos (prod_pos_of_ge_one cs_rest fun c hc ↦ hcs1 c (List.mem_cons_of_mem h hc)) hb
    have hEqN : n = h * B_blk := by dsimp only [n, m, cs, B_blk]; rw [List.prod_cons]; ring
    let eN : Fin n ≃ Fin (h * B_blk) := finCongr hEqN
    let σA' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σA.trans eN)
    let σB' : Equiv.Perm (Fin (h * B_blk)) := eN.symm.trans (σB.trans eN)
    let uP : Equiv.Perm (Fin n) := eN.trans ((unionPerm hB_blk σA' σB').trans eN.symm)
    let cC : Fin n → Fin h := fun c ↦ colColor σB' (eN c)
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun c ↦ encodeNatWord w (uP.symm c).val) u ++
        distArray b (fun c ↦ encodeNatWord w (cC c).val) u
    let cutRow : Fin (m * qG + 1) → Fin h → ℕ := fun I k ↦
      optCutFromCmp h (h * B_blk) (cmpRow hB_blk σA' σB' (subgridBound (h * B_blk) G I.val)) k
    let deltaRow : Fin (m * qG + 1) → Fin h → ℤ := fun I k ↦
      if hk : k.val + 1 < h then
        blockDelta hB_blk σA' σB' k ⟨k.val + 1, hk⟩
          (subgridBound (h * B_blk) G I.val) (clampFin (h * B_blk) (cutRow I k - 1))
      else 0
    let rowTable : Fin ((m * qG + 1) * h) → WVec w 2 := fun idx ↦
      let I : Fin (m * qG + 1) :=
        ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (m * qG + 1) h ▸ idx.isLt)⟩
      let k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
      wvec2 (encodeNatWord w (cutRow I k)) (encodeBiasInt w n (deltaRow I k))
    let P := unitMongeGridLineProto h H G qG b T B L w cs hcs1
    let R := gridLineRounds cs.length L T
    let S := gridLineSpace B L b
    (∀ u : Fin m, P.run init R u = (distArray ((qG + 1) * h) rowTable u).flatMap WVec.toList) ∧
    P.RespectsSpace init R S := by
  intro cs hcs1 m n B_blk hB_blk hEqN eN σA' σB' uP cC init cutRow deltaRow rowTable P R S
  have hn_div : n / h = B_blk := by rw [hEqN, Nat.mul_div_cancel_left B_blk (by omega)]
  let eN1 : Fin (n + 1) ≃ Fin (h * B_blk + 1) := finCongr (by omega)
  have hsubG : ∀ I : Fin (m * qG + 1),
      (subgridBound (h * B_blk) G I.val).val = I.val * G := fun I ↦ by
    rw [subgridBound_val]
    have hle : I.val * G ≤ h * B_blk := by
      rw [← hEqN]; have h1' := Nat.le_of_lt_succ I.isLt
      calc I.val * G ≤ (m * qG) * G := Nat.mul_le_mul_right G h1'
        _ = m * (qG * G) := by ring
        _ = n := by rw [← hbEq]
    exact Nat.min_eq_left hle
  let fRow : Fin (m * qG + 1) → Fin h → Fin h → Fin (n + 1) → ℤ := fun I q r j ↦
    blockDelta hB_blk σA' σB' q r (subgridBound (h * B_blk) G I.val) (eN1 j)
  have hrank_root : ∀ (x : Fin h) (i : ℕ),
      rankLt (rootKey uP.symm cC) (toLex (x.val, i)) =
        rankLt (rootKey (unionPerm hB_blk σA' σB').symm (colColor σB')) (toLex (x.val, i)) :=
    fun x i ↦ by
      rw [rankLt_eq_card_filter, rankLt_eq_card_filter]
      exact Finset.card_bij (fun c _ ↦ eN c)
        (fun c hc ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rootKey_lt_iff] at hc ⊢
          have huP : (uP.symm c).val = ((unionPerm hB_blk σA' σB').symm (eN c)).val := by
            dsimp only [uP, Equiv.symm_trans_apply, Equiv.symm_symm]; rfl
          simpa [cC, huP] using hc)
        (fun _ _ _ _ h' ↦ eN.injective h')
        (fun c' hc' ↦ ⟨eN.symm c', by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rootKey_lt_iff] at hc' ⊢
          have huP : (uP.symm (eN.symm c')).val = ((unionPerm hB_blk σA' σB').symm c').val := by
            dsimp only [uP, Equiv.symm_trans_apply, Equiv.symm_symm]; rw [eN.apply_symm_apply]; rfl
          simpa [cC, huP, eN.apply_symm_apply] using hc', eN.apply_symm_apply c'⟩)
  have hrank_tree : ∀ (stepSz wNode : ℕ) (x : Fin h) (i : ℕ),
      rankLt (treeKey uP.symm cC stepSz) (toLex (wNode, toLex (x.val, i))) =
        rankLt (treeKey (unionPerm hB_blk σA' σB').symm (colColor σB') stepSz)
          (toLex (wNode, toLex (x.val, i))) := fun stepSz wNode x i ↦ by
    rw [rankLt_eq_card_filter, rankLt_eq_card_filter]
    exact Finset.card_bij (fun c _ ↦ eN c)
      (fun c hc ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, treeKey_lt_iff] at hc ⊢
        have huP : (uP.symm c).val = ((unionPerm hB_blk σA' σB').symm (eN c)).val := by
          dsimp only [uP, Equiv.symm_trans_apply, Equiv.symm_symm]; rfl
        have hcV : (eN c).val = c.val := rfl
        simpa [cC, huP, hcV] using hc)
      (fun _ _ _ _ h' ↦ eN.injective h')
      (fun c' hc' ↦ ⟨eN.symm c', by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, treeKey_lt_iff] at hc' ⊢
        have huP : (uP.symm (eN.symm c')).val = ((unionPerm hB_blk σA' σB').symm c').val := by
          dsimp only [uP, Equiv.symm_trans_apply, Equiv.symm_symm]; rw [eN.apply_symm_apply]; rfl
        have hcV : (eN.symm c').val = c'.val := rfl
        simpa [cC, huP, hcV, eN.apply_symm_apply] using hc', eN.apply_symm_apply c'⟩)
  have hgen := unitMongeGridLine_correct_and_space hh hH hb hB hL hbEq hq_fit cs hcs hmL hnT
    h10 hL_w hB_w hHT_w h6n_w hS_w uP.symm cC fRow
    (fun I q r hqr j₁ j₂ hj ↦
      blockDelta_mono_col hB_blk σA' σB' hqr _ (show (eN1 j₁).val ≤ (eN1 j₂).val from hj))
    (fun I q r hqr ↦ by
      dsimp only [fRow]
      have h0 : eN1 0 = 0 := Fin.ext rfl
      rw [h0, blockDelta_row_zero_eq hB_blk σA' σB' hqr]
      refine Finset.sum_nonpos fun x _ ↦ ?_
      split_ifs
      · have hrk := rankLt_rootKey_row hB_blk σA' σB' x (subgridBound (h * B_blk) G I.val)
        omega
      · exact le_rfl)
    (fun I q r _ j ↦ by
      have hbnd := blockDelta_abs_le hB_blk σA' σB' q r (subgridBound (h * B_blk) G I.val) (eN1 j)
      have hcast : ((h * B_blk : ℕ) : ℤ) = ((cs.prod * b : ℕ) : ℤ) := by exact_mod_cast hEqN.symm
      dsimp only [fRow]; exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩)
    (fun I q r hqr ↦ by
      dsimp only [fRow]
      have h0 : eN1 0 = 0 := Fin.ext rfl
      rw [h0, blockDelta_row_zero_eq hB_blk σA' σB' hqr, hn_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hqx : q ≤ x ∧ x < r
      · simp only [hqx.1, hqx.2, and_self, ↓reduceIte, hrank_root, hsubG I]
      · simp only [hqx, ↓reduceIte])
    (fun I q r hqr stepSz hst wNode ↦ by
      dsimp only [fRow]
      have h1' : eN1 (clampFin n ((wNode + 1) * stepSz)) =
          ⟨min ((wNode + 1) * stepSz) (h * B_blk), Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
        Fin.ext (by change (clampFin n _).val = _; rw [clampFin_val, hEqN])
      have h2' : eN1 (clampFin n (wNode * stepSz)) =
          ⟨min (wNode * stepSz) (h * B_blk), Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
        Fin.ext (by change (clampFin n _).val = _; rw [clampFin_val, hEqN])
      rw [h1', h2', blockDelta_row_step_rankLt hB_blk σA' σB' hqr hst wNode,
        hrank_tree, hrank_tree, hsubG I])
  have hcut_eq : ∀ I k, optCutFromCmp h n (fun q r ↦ firstPos (fRow I q r)) k = cutRow I k :=
    fun I k ↦ optCutFromCmp_congr hEqN _ _ (fun q r hqr ↦ by
      rw [cmpRow_eq_firstPos hB_blk σA' σB' _ hqr]
      exact firstPos_finCongr hEqN _ (fun _ _ hj ↦ blockDelta_mono_col hB_blk σA' σB' hqr _ hj)) k
  refine ⟨fun u ↦ ?_, hgen.2⟩
  rw [hgen.1 u]; congr 2; funext idx
  dsimp only [rowTable]
  set I : Fin (m * qG + 1) :=
    ⟨idx.val / h, Nat.div_lt_of_lt_mul (mul_comm (m * qG + 1) h ▸ idx.isLt)⟩
  set k : Fin h := ⟨idx.val % h, Nat.mod_lt _ (by omega)⟩
  rw [hcut_eq I k]
  refine congrArg (wvec2 _) (congrArg (encodeBiasInt w n) ?_)
  dsimp only [deltaRow, k]
  by_cases hk : idx.val % h + 1 < h
  · simp only [hk, ↓reduceDIte, fRow]
    congr 1; apply Fin.ext
    change (clampFin n (cutRow I ⟨idx.val % h, _⟩ - 1)).val =
      (clampFin (h * B_blk) (cutRow I ⟨idx.val % h, _⟩ - 1)).val
    rw [clampFin_val, clampFin_val, hEqN]
  · simp only [hk, ↓reduceDIte]

end UnitMongeGridLine

end Papers.arxiv_2404_13486
