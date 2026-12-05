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

public import Papers.arxiv_2404_13486.UnitMongeStepDeliverPts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Hotspot-Free Subgrid Boundary-Invariant Delivery Protocol

This module implements the two hotspot-free MPC delivery protocols of Section 3.3
(`main.tex:627-638`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix
Multiplication, with Applications to LIS* (`arXiv:2404.13486`):
- `unitMongeFetchSliceProto`: given a sorted color table `colorArr : Fin (m * b) → WVec w 3` and
  bin-packed 13-word active-triple records `entries`, expands every slice `[lo, hi)` via
  `fwPrefixScanExclNat` + `fwReplicateWVec 5` (`b_rep = 24 * b`), performs a single collision-free
  `fwMultiLookupWVec 3 3` into `colorArr`, and routes `(I, J, color, coord, partner)` to each
  triple's assigned destination machine `dst`. Instantiating this protocol four times for slice
  offsets `(5, 6)`, `(7, 8)`, `(9, 10)`, and `(11, 12)` delivers all non-invariant row and column
  points to the assigned subgrid solvers.
- `unitMongeFetchBoundariesProto`: expands every first-triple subgrid representative (`isFirst = 1`)
  by `h` via `fwPrefixScanExclNat` + `fwReplicateWVec 4` (`b_rep = b`), looks up both the top row
  boundary (`rowTable[I * h + k]`) and the right column boundary (`colTable[(J + 1) * h + k]`) via
  two `fwMultiLookupWVec` passes, and routes `(I, J, k, topCut, topDelta, rightCut, rightDelta)` to
  the subgrid's assigned destination machine `dst`.

## Main definitions

- `fetchBoundariesRounds`, `fetchBoundariesSpace`, `unitMongeFetchBoundariesProto`

## Main results

- `unitMongeFetchBoundaries_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486


section FetchBoundariesProtocol

/-- Round count of `unitMongeFetchBoundariesProto`. -/
abbrev fetchBoundariesRounds (csLen L : ℕ) : ℕ :=
  2 * colSortRounds csLen + 10 * L + 51

/-- Equational formula for `fetchBoundariesRounds`. -/
theorem fetchBoundariesRounds_eq (csLen L : ℕ) :
    fetchBoundariesRounds csLen L = 2 * colSortRounds csLen + 10 * L + 51 := by rfl

/-- Space bound of `unitMongeFetchBoundariesProto`. -/
abbrev fetchBoundariesSpace (B L b : ℕ) : ℕ :=
  36 * ((L + 1) * B + 2) + 200 * b + 16

/-- Equational formula for `fetchBoundariesSpace`. -/
theorem fetchBoundariesSpace_eq (B L b : ℕ) :
    fetchBoundariesSpace B L b = 36 * ((L + 1) * B + 2) + 200 * b + 16 := by rfl

private def fetchBoundP1 (m h w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z : Fin (2 ^ w) := encodeNatWord w 0
  MPCProtocol.localStep fun _ mem ↦
    let (_, assW) := unpackPair mem
    let ass := decodeStream 13 (by omega) (WVec.ofList? 13) assW
    let cnts := ass.map fun v ↦
      encodeNatWord w (if (v.toList.getD 3 z).val = 1 then h else 0)
    packPair w cnts mem

private def fetchBoundP3 (m w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  let z : Fin (2 ^ w) := encodeNatWord w 0
  MPCProtocol.localStep fun _ mem ↦
    let (scanW, savedW) := unpackPair mem
    let (tabsW, assW) := unpackPair savedW
    let scs := decodeStream 2 (by omega) (pairWordsDec w) scanW
    let ass := decodeStream 13 (by omega) (WVec.ofList? 13) assW
    let repIn := (ass.zip scs).flatMap fun p ↦
      let l := p.1.toList
      p.2.1 :: (wvec4 (l.getD 0 z) (l.getD 1 z) (l.getD 4 z) p.2.2).toList
    packPair w repIn tabsW

private def fetchBoundP5 (m h b w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  MPCProtocol.localStep fun u mem ↦
    let (repW, tabsW) := unpackPair mem
    let (colTW, rowTW) := unpackPair tabsW
    let vecs := decodeStream 4 (by omega) (WVec.ofList? 4) repW
    let reqs1 := vecs.zipIdx.flatMap fun p ↦
      match p.1.toList with
      | [wI, wJ, wDst, wOff] =>
        let k := u.val * b + p.2 - wOff.val
        [encodeNatWord w (wI.val * h + k), wI, wJ, wDst, encodeNatWord w k]
      | _ => []
    packPair w (packPair w rowTW reqs1) colTW

private def fetchBoundP7 (m h w : ℕ) : MPCProtocol m (Fin (2 ^ w)) :=
  MPCProtocol.localStep fun _ mem ↦
    let (ans1W, colTW) := unpackPair mem
    let ans1 := decodeStream 6 (by omega) (WVec.ofList? 6) ans1W
    let reqs2 := ans1.flatMap fun v ↦
      match v.toList with
      | [wI, wJ, wDst, wk, wTC, wTD] =>
        [encodeNatWord w ((wJ.val + 1) * h + wk.val), wI, wJ, wDst, wk, wTC, wTD]
      | _ => []
    packPair w colTW reqs2

private def fetchBoundToPair (m w : ℕ) (hm : 0 < m) (v : WVec w 8) : Option (Fin m × WVec w 7) :=
  match v.toList with
  | [wI, wJ, wDst, wk, wTC, wTD, wRC, wRD] =>
    some (⟨wDst.val % m, Nat.mod_lt _ hm⟩, wvec7 wI wJ wk wTC wTD wRC wRD)
  | _ => none

private def fetchBoundP9 (m w : ℕ) (hm : 0 < m) : MPCProtocol m (Fin (2 ^ w)) :=
  routeWVecMap (k := 7) fun _ ans2W ↦
    (decodeStream 8 (by omega) (WVec.ofList? 8) ans2W).filterMap (fetchBoundToPair m w hm)

private def fetchBoundPhase16Proto (h qG b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  let bT := (qG + 1) * h
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p1 := fetchBoundP1 m h w
  let p2 := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p3 := fetchBoundP3 m w
  let p4 := (fwReplicateWVec 4 m B L b w hm).withSaved (4 * L + 10)
  let p5 := fetchBoundP5 m h b w
  let p6 := (fwMultiLookupWVec 2 4 (by omega) (by omega) cs hcs1 B L bT (2 * b) w).withSaved Rlk
  p1.seq 1 (p2.seq (2 * L + 6) (p3.seq 1 (p4.seq (4 * L + 12) (p5.seq 1 p6))))

private def fetchBoundPhase79Proto (h qG b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  let bT := (qG + 1) * h
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p7 := fetchBoundP7 m h w
  let p8 := fwMultiLookupWVec 2 6 (by omega) (by omega) cs hcs1 B L bT (4 * b) w
  let p9 := fetchBoundP9 m w hm
  p7.seq 1 (p8.seq Rlk p9)

/-- Hotspot-free boundary-invariant delivery protocol (`main.tex:638`): given
`packPair w (packPair w colTableW rowTableW) assigned13W` on each machine, expands every first
subgrid representative (`isFirst = 1`) by `h` via `fwPrefixScanExclNat` + `fwReplicateWVec 4`
(`b_rep = b`), performs two `fwMultiLookupWVec` passes into `rowTable` (`I * h + k`) and `colTable`
(`(J + 1) * h + k`), and routes `(I, J, k, topCut, topDelta, rightCut, rightDelta)` as `WVec w 7`
to each subgrid's assigned destination machine `dst`. -/
def unitMongeFetchBoundariesProto (h qG b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let R16 := colSortRounds cs.length + 8 * L + 36
  (fetchBoundPhase16Proto h qG b B L w cs hcs1).seq R16
    (fetchBoundPhase79Proto h qG b B L w cs hcs1)

/-- Helper indexing into a size-`(M + 1) * h` boundary table with safe fallback at `0`. -/
abbrev boundTableIdx (M h idx : ℕ) (hh : 2 ≤ h) : Fin ((M + 1) * h) :=
  if hlt : idx < (M + 1) * h then ⟨idx, hlt⟩
  else ⟨0, Nat.mul_pos (Nat.succ_pos M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hh)⟩

/-- Equational formula for `boundTableIdx`. -/
theorem boundTableIdx_eq (M h idx : ℕ) (hh : 2 ≤ h) :
    boundTableIdx M h idx hh =
      if hlt : idx < (M + 1) * h then ⟨idx, hlt⟩
      else ⟨0, Nat.mul_pos (Nat.succ_pos M) (Nat.lt_of_lt_of_le Nat.zero_lt_two hh)⟩ := by rfl

private lemma map_finRange_ite {α : Type*} (p : Prop) [Decidable p] (h : ℕ) (f : ℕ → α) :
    ((List.finRange (if p then h else 0)).map fun j ↦ f j.val) =
      if p then (List.finRange h).map fun k : Fin h ↦ f k.val else [] := by
  by_cases hp : p
  · have haux : ∀ n, n = h →
        ((List.finRange n).map fun j : Fin n ↦ f j.val) =
          (List.finRange h).map fun k : Fin h ↦ f k.val := by rintro _ rfl; rfl
    exact (haux (if p then h else 0) (by simp [hp])).trans (by simp [hp])
  · have haux : ∀ n, n = 0 →
        ((List.finRange n).map fun j : Fin n ↦ f j.val) = [] := by rintro _ rfl; rfl
    exact (haux (if p then h else 0) (by simp [hp])).trans (by simp [hp])

private lemma fetchBoundaries_phase16 {h qG b B L w : ℕ}
    (hh : 2 ≤ h) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hq_fit : 2 * (qG + 1) * h ≤ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : cs.prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h4n_w : 4 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : fetchBoundariesSpace B L b < 2 ^ w)
    (colTable rowTable : Fin ((cs.prod * qG + 1) * h) → WVec w 2)
    (entries : List (WVec w 13))
    (hent_len : entries.length ≤ cs.prod * b)
    (hIJ_lt : ∀ v ∈ entries,
      (v.toList.getD 0 (encodeNatWord w 0)).val < cs.prod * qG ∧
      (v.toList.getD 1 (encodeNatWord w 0)).val < cs.prod * qG ∧
      (v.toList.getD 4 (encodeNatWord w 0)).val < cs.prod)
    (hsum_le : (entries.map fun v ↦
      if (v.toList.getD 3 (encodeNatWord w 0)).val = 1 then h else 0).sum ≤ cs.prod * b) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ Nat.le_of_succ_le (hcs c hc).1
    let m := cs.prod; let M := m * qG; let bT := (qG + 1) * h
    let z := encodeNatWord w 0
    let colTW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray bT colTable u).flatMap WVec.toList
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w (packPair w (colTW u) ((distArray bT rowTable u).flatMap WVec.toList))
        ((distArray b (fun i : Fin entries.length ↦ entries[i.val]) u).flatMap WVec.toList)
    let P16 := fetchBoundPhase16Proto h qG b B L w cs hcs1
    let R16 := colSortRounds cs.length + 8 * L + 36
    let S := fetchBoundariesSpace B L b
    ∃ ans1Vecs : Fin m → List (WVec w 6),
      (∀ u, (ans1Vecs u).length ≤ 2 * b) ∧
      P16.run init R16 = (fun u ↦ packPair w ((ans1Vecs u).flatMap WVec.toList) (colTW u)) ∧
      ((List.finRange m).flatMap ans1Vecs).Perm
        (entries.flatMap fun e ↦
          if (e.toList.getD 3 z).val = 1 then
            (List.finRange h).map fun k : Fin h ↦
              let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z
              let wDst := e.toList.getD 4 z
              WVec.append (wvec4 wI wJ wDst (encodeNatWord w k.val))
                (rowTable (boundTableIdx M h (wI.val * h + k.val) hh))
          else []) ∧
      P16.RespectsSpace init R16 S := by
  intro hcs1 m M bT z colTW init P16 R16 S
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have hH : 0 < h := by omega
  have hbT : 0 < bT := Nat.mul_pos (Nat.succ_pos qG) hH
  have h2bT : 2 * bT ≤ b := by
    have : 2 * ((qG + 1) * h) = 2 * (qG + 1) * h := by ring
    dsimp only [bT]; omega
  have hbT_le : bT ≤ b := by omega
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hS_eq : S = 36 * ((L + 1) * B + 2) + 200 * b + 16 := rfl
  have hS_w' : 36 * ((L + 1) * B + 2) + 200 * b + 16 < 2 ^ w := hS_w
  have h4mb_w : 4 * (m * b) + 2 < 2 ^ w := h4n_w
  have hnT_le : (M + 1) * h ≤ m * bT := by
    have h1' : M + 1 ≤ m * (qG + 1) := by
      have : m * (qG + 1) = m * qG + m := by ring
      dsimp only [M]; omega
    calc (M + 1) * h ≤ (m * (qG + 1)) * h := Nat.mul_le_mul_right h h1'
      _ = m * bT := by dsimp only [bT]; ring
  have hnT_w : (M + 1) * h < 2 ^ w := by
    have : m * bT ≤ m * b := Nat.mul_le_mul_left m hbT_le
    omega
  have hcs2b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b := hcs
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p1 := fetchBoundP1 m h w
  let p2 := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p3 := fetchBoundP3 m w
  let p4 := (fwReplicateWVec 4 m B L b w hm).withSaved (4 * L + 10)
  let p5 := fetchBoundP5 m h b w
  let p6 := (fwMultiLookupWVec 2 4 (by omega) (by omega) cs hcs1 B L bT (2 * b) w).withSaved Rlk
  have hProto16 : P16 = p1.seq 1 (p2.seq (2 * L + 6) (p3.seq 1 (p4.seq (4 * L + 12)
      (p5.seq 1 p6)))) := rfl
  -- Local slices & bounds
  let rowTW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray bT rowTable u).flatMap WVec.toList
  let tabsW : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (colTW u) (rowTW u)
  let entU : Fin m → List (WVec w 13) := fun u ↦
    distArray b (fun i : Fin entries.length ↦ entries[i.val]) u
  have hcolTW_len : ∀ u, (colTW u).length ≤ b := fun u ↦ by
    dsimp only [colTW]; rw [length_flatMap_wvec]; have := distArray_length_le hbT colTable u; omega
  have hrowTW_len : ∀ u, (rowTW u).length ≤ b := fun u ↦ by
    dsimp only [rowTW]; rw [length_flatMap_wvec]; have := distArray_length_le hbT rowTable u; omega
  have htabsW_len : ∀ u, (tabsW u).length ≤ 2 * b + 1 := fun u ↦ by
    dsimp only [tabsW]; rw [packPair_length]; have := hcolTW_len u; have := hrowTW_len u; omega
  have hentU_len : ∀ u, (entU u).length ≤ b := fun u ↦ distArray_length_le hb _ u
  have hinit_len : ∀ u, (init u).length ≤ 15 * b + 2 := fun u ↦ by
    change (packPair w (tabsW u) ((entU u).flatMap WVec.toList)).length ≤ 15 * b + 2
    rw [packPair_length, length_flatMap_wvec]
    have := htabsW_len u; have := hentU_len u; omega
  have hent_flat : (List.finRange m).flatMap entU = entries :=
    distArray_flatMap_getElem hb hent_len
  let cntOf : WVec w 13 → ℕ := fun v ↦ if (v.toList.getD 3 z).val = 1 then h else 0
  let cnts : Fin m → List ℕ := fun u ↦ (entU u).map cntOf
  have hcnts_flat : (List.finRange m).flatMap cnts = entries.map cntOf := by
    dsimp only [cnts]; rw [← List.map_flatMap, hent_flat]
  have hcnts_sum_le : ((List.finRange m).flatMap cnts).sum ≤ m * b := by
    rw [hcnts_flat]; exact hsum_le
  -- Step 1 & 2: prefix scan of `cnts`
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((cnts u).map (encodeNatWord w)) (init u)
  have hp1_run : p1.run init 1 = st1 := by
    funext u; dsimp only [p1, fetchBoundP1]; rw [MPCProtocol.run_localStep]
    dsimp only [init, st1, cnts]
    rw [unpackPair_packPair (lt_of_le_of_lt (htabsW_len u) (by omega))]
    dsimp only []; rw [decodeStream_wvec (by omega), List.map_map]; rfl
  have hp1_sp : p1.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hinit_len u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hp1_run u; dsimp only [p1, fetchBoundP1] at h'
        rw [MPCProtocol.run_localStep] at h'; dsimp only []; rw [h']
        dsimp only [st1, cnts]; rw [packPair_length, List.length_map, List.length_map]
        have := hentU_len u; have := hinit_len u; rw [hS_eq]; omega)
  have hsc := fwPrefixScanExclNat_correct_and_space hB hL hmL h2 hL_w hB_w cnts
    (fun u ↦ by dsimp only [cnts]; rw [List.length_map]; exact hentU_len u)
    (lt_of_le_of_lt hcnts_sum_le (by omega))
  let sSc := 4 * ((L + 1) * B + 1 + b)
  have hscW := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sSc]; omega : sSc < 2 ^ w) hsc.2 (saved := init) (sS := 15 * b + 2) hinit_len
  let scPairs : Fin m → List (ℕ × ℕ) := fun u ↦
    scanListExcl (· + ·) (rangeProd (· + ·) 0 (fun v ↦ (cnts v).sum) 0 u.val) (cnts u)
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((scPairs u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) (init u)
  have hp2_run : p2.run st1 (2 * L + 6) = st2 := funext fun u ↦ by rw [hscW.1 u, hsc.1 u]
  have hp2_sp : p2.RespectsSpace st1 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hscW.2 (by rw [hS_eq]; dsimp only [sSc]; omega)
  have hsc_flat : (List.finRange m).flatMap scPairs =
      scanListExcl (· + ·) 0 (entries.map cntOf) := by
    have hfl : (fun v ↦ (cnts v).sum) = fun v ↦ (cnts v).foldl (· + ·) 0 :=
      funext fun v ↦ by rw [foldl_add_eq_add_sum, Nat.zero_add]
    dsimp only [scPairs]; rw [hfl, ← hcnts_flat]
    exact flatMap_scanListExcl (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero cnts
  -- Step 3 & 4: `fwReplicateWVec 4` with `b_rep = b`
  let toRep : WVec w 13 × (ℕ × ℕ) → WVec w 4 × ℕ := fun p ↦
    let l := p.1.toList
    (wvec4 (l.getD 0 z) (l.getD 1 z) (l.getD 4 z) (encodeNatWord w p.2.2), p.2.1)
  let repIn : Fin m → List (WVec w 4 × ℕ) := fun u ↦ ((entU u).zip (scPairs u)).map toRep
  have hrepIn_len : ∀ u, (repIn u).length ≤ b := fun u ↦ by
    dsimp only [repIn]; rw [List.length_map, List.length_zip, scanListExcl_length]
    dsimp only [cnts]; rw [List.length_map, min_self]; exact hentU_len u
  have hrepIn_sum : (((List.finRange m).flatMap repIn).map Prod.snd).sum ≤ m * b := by
    have h1' : ∀ u, ((repIn u).map Prod.snd) = cnts u := fun u ↦ by
      dsimp only [repIn]; rw [List.map_map]
      have hlen : (scPairs u).length = (entU u).length := by
        dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]
      rw [← scanListExcl_add_map_fst (rangeProd (· + ·) 0 (fun v ↦ (cnts v).sum) 0 u.val) (cnts u)]
      dsimp only [scPairs] at hlen ⊢
      refine List.ext_getElem (by simp [hlen]) fun i _ _ ↦ ?_
      simp only [List.getElem_map, List.getElem_zip, Function.comp_apply, toRep]
    rw [List.map_flatMap, List.flatMap_congr fun u _ ↦ h1' u]
    exact hcnts_sum_le
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((repIn u).flatMap fun p ↦ encodeNatWord w p.2 :: p.1.toList) (tabsW u)
  have hp3_run : p3.run st2 1 = st3 := by
    funext u; dsimp only [p3, fetchBoundP3]; rw [MPCProtocol.run_localStep]; dsimp only [st2, st3]
    have hsc_len : ((scPairs u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]).length =
        2 * (entU u).length := by
      rw [flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl)]
      dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]; ring
    rw [unpackPair_packPair (by rw [hsc_len]; have := hentU_len u; omega)]
    dsimp only [init]; rw [unpackPair_packPair (lt_of_le_of_lt (htabsW_len u) (by omega))]
    dsimp only []; rw [decodeStream_pair_words, decodeStream_wvec (by omega)]
    congr 1; dsimp only [repIn]; rw [List.flatMap_map, List.zip_map_right, List.flatMap_map]; rfl
  have hp3_sp : p3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st2]; rw [packPair_length, flatMap_const_len_length (scPairs u) _ 2
          (fun _ _ ↦ rfl)]
        dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]
        have := hentU_len u; have := hinit_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; dsimp only [p3, fetchBoundP3] at h'
        rw [MPCProtocol.run_localStep] at h'; dsimp only []; rw [h']
        dsimp only [st3]; rw [packPair_length,
          flatMap_const_len_length (repIn u) _ 5 (fun p _ ↦ by simp [p.1.hlen])]
        have := hrepIn_len u; have := htabsW_len u; rw [hS_eq]; omega)
  have hrep := fwReplicateWVec_correct_and_space (k := 4) hm hB hL hb hmL
    h10 hL_w hB_w (by omega : m * b + 1 < 2 ^ w) repIn hrepIn_len hrepIn_sum
  let sRep := (2 * 4 + 6) * ((L + 1) * B + 2 * b + 2)
  have hrepW := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sRep]; omega : sRep < 2 ^ w) hrep.2 (saved := tabsW) (sS := 2 * b + 1)
    htabsW_len
  let expanded : List (WVec w 4) :=
    ((List.finRange m).flatMap repIn).flatMap fun p ↦ List.replicate p.2 p.1
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w
      ((distArray b (fun i : Fin expanded.length ↦ expanded[i.val]) u).flatMap WVec.toList)
      (tabsW u)
  have hp4_run : p4.run st3 (4 * L + 12) = st4 := funext fun u ↦ by rw [hrepW.1 u, hrep.1 u]
  have hp4_sp : p4.RespectsSpace st3 (4 * L + 12) S :=
    MPCProtocol.respectsSpace_mono hrepW.2 (by rw [hS_eq]; dsimp only [sRep]; omega)
  have hexp_len : expanded.length ≤ m * b := by
    dsimp only [expanded]; rw [List.length_flatMap]
    simpa only [List.length_replicate] using hrepIn_sum
  let lPair : List (WVec w 13 × ℕ) := entries.map fun v ↦ (v, cntOf v)
  let scFlat : List (ℕ × ℕ) := scanListExcl (· + ·) 0 (lPair.map Prod.snd)
  have hscFlat_eq : scFlat = (List.finRange m).flatMap scPairs := by
    rw [hsc_flat]; dsimp only [scFlat, lPair]; rw [List.map_map]; rfl
  have hzip_flat : (List.finRange m).flatMap (fun u ↦ (entU u).zip (scPairs u)) =
      entries.zip scFlat := by
    have haux : ∀ l : List (Fin m),
        l.flatMap (fun u ↦ (entU u).zip (scPairs u)) =
          (l.flatMap entU).zip (l.flatMap scPairs) := by
      intro l; induction l with
      | nil => rfl
      | cons u t ih =>
        have hlen : (entU u).length = (scPairs u).length := by
          dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]
        simp only [List.flatMap_cons, List.zip_append hlen, ih]
    rw [haux, hent_flat, hscFlat_eq]
  let rawExp : List (WVec w 13 × ℕ) :=
    (lPair.zip scFlat).flatMap fun p ↦ List.replicate p.2.1 (p.1.1, p.2.2)
  let enc4 : WVec w 13 × ℕ → WVec w 4 := fun q ↦
    let l := q.1.toList
    wvec4 (l.getD 0 z) (l.getD 1 z) (l.getD 4 z) (encodeNatWord w q.2)
  have hexp_eq : expanded = rawExp.map enc4 := by
    dsimp only [expanded, repIn, rawExp]
    rw [← List.map_flatMap, hzip_flat, List.flatMap_map, List.map_flatMap]
    have hzip_l : lPair.zip scFlat = (entries.zip scFlat).map fun p ↦ ((p.1, cntOf p.1), p.2) := by
      dsimp only [lPair]; exact List.zip_map_left
    rw [hzip_l, List.flatMap_map]
    refine List.flatMap_congr fun p _ ↦ by simp [toRep, enc4, List.map_replicate]
  -- Step 5 & 6: lookup `rowTable[I * h + k]`
  let mkReq1 : WVec w 4 → ℕ → Fin ((M + 1) * h) × WVec w 4 := fun v gpos ↦
    match v.toList with
    | [wI, wJ, wDst, wOff] =>
      let k := gpos - wOff.val
      (boundTableIdx M h (wI.val * h + k) hh, wvec4 wI wJ wDst (encodeNatWord w k))
    | _ => (boundTableIdx M h 0 hh, WVec.zero w 4)
  let reqs1 : Fin m → List (Fin ((M + 1) * h) × WVec w 4) := fun u ↦
    (distArray b (fun i : Fin expanded.length ↦ expanded[i.val]) u).zipIdx.map fun p ↦
      mkReq1 p.1 (u.val * b + p.2)
  have hreqs1_len : ∀ u, (reqs1 u).length ≤ b := fun u ↦ by
    dsimp only [reqs1]; rw [List.length_map, List.length_zipIdx]; exact distArray_length_le hb _ u
  have hreqs1_flat : (List.finRange m).flatMap reqs1 =
      entries.flatMap fun e ↦
        if (e.toList.getD 3 z).val = 1 then
          (List.finRange h).map fun k : Fin h ↦
            let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z; let wDst := e.toList.getD 4 z
            (boundTableIdx M h (wI.val * h + k.val) hh, wvec4 wI wJ wDst (encodeNatWord w k.val))
        else [] := by
    have h1' : (List.finRange m).flatMap reqs1 = expanded.zipIdx.map fun p ↦ mkReq1 p.1 p.2 := by
      dsimp only [reqs1]
      have h := distArray_zipIdx_flatMap_eq hb hexp_len
        (fun i : Fin expanded.length ↦ expanded[i.val]) mkReq1
      rw [List.ofFn_getElem] at h; exact h
    rw [h1', hexp_eq, List.zipIdx_map, List.map_map]
    let packReq1 : WVec w 13 → ℕ → Fin ((M + 1) * h) × WVec w 4 := fun e k ↦
      let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z; let wDst := e.toList.getD 4 z
      (boundTableIdx M h (wI.val * h + k) hh, wvec4 wI wJ wDst (encodeNatWord w k))
    have h2' := congrArg (List.map fun q : WVec w 13 × ℕ ↦ packReq1 q.1 q.2)
      (flatMap_replicate_zipIdx_eq lPair 0)
    rw [List.map_map, List.map_flatMap] at h2'
    have h3' : rawExp.zipIdx.map ((fun p ↦ mkReq1 p.1 p.2) ∘ Prod.map enc4 id) =
        rawExp.zipIdx.map fun q ↦ packReq1 q.1.1 (q.2 - q.1.2) := by
      refine List.map_congr_left fun q hq ↦ ?_
      rcases q with ⟨q1, q2⟩
      have hbnd := mem_replicate_zipIdx_bounds lPair (q1, q2) hq
      have hsum_lp : (lPair.map Prod.snd).sum ≤ m * b := by
        dsimp only [lPair]; rw [List.map_map]; exact hsum_le
      have hq_le : q1.2 ≤ (lPair.map Prod.snd).sum := hbnd.2
      have hsc_lt : q1.2 < 2 ^ w := by omega
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      simp only [enc4, mkReq1, wvec4_toList, packReq1, encodeNatWord_val hsc_lt]
    rw [h3']
    have h4' : (rawExp.zipIdx.map fun q ↦ packReq1 q.1.1 (q.2 - q.1.2)) =
        rawExp.zipIdx.map ((fun q : WVec w 13 × ℕ ↦ packReq1 q.1 q.2) ∘
          fun p ↦ (p.1.1, p.2 - p.1.2)) := rfl
    rw [h4']
    dsimp only [rawExp, scFlat]
    rw [h2']
    dsimp only [lPair]; rw [List.flatMap_map]
    refine List.flatMap_congr fun e _ ↦ ?_
    dsimp only [Function.comp_apply, cntOf]
    rw [List.map_map]
    exact map_finRange_ite ((e.toList.getD 3 z).val = 1) h (packReq1 e)
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w (rowTW u)
      ((reqs1 u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList)) (colTW u)
  have hp5_run : p5.run st4 1 = st5 := by
    funext u; dsimp only [p5, fetchBoundP5]; rw [MPCProtocol.run_localStep]; dsimp only [st4, st5]
    have hlen_rep : ((distArray b (fun i : Fin expanded.length ↦ expanded[i.val]) u).flatMap
        WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := distArray_length_le hb
        (fun i : Fin expanded.length ↦ expanded[i.val]) u
      omega
    rw [unpackPair_packPair hlen_rep]; dsimp only [tabsW]
    rw [unpackPair_packPair (lt_of_le_of_lt (hcolTW_len u) (by omega))]
    dsimp only []; rw [decodeStream_wvec (by omega)]
    congr 2; dsimp only [reqs1]; rw [List.flatMap_map]
    refine List.flatMap_congr fun p hp ↦ ?_
    have hzip_all : (List.finRange m).flatMap (fun v ↦
        (distArray b (fun i : Fin expanded.length ↦ expanded[i.val]) v).zipIdx.map
          fun q ↦ (q.1, v.val * b + q.2)) = expanded.zipIdx := by
      have h := distArray_zipIdx_flatMap_eq hb hexp_len
        (fun i : Fin expanded.length ↦ expanded[i.val]) (fun x i ↦ (x, i))
      rw [List.ofFn_getElem, List.map_id' _] at h; exact h
    have hmem_exp : (p.1, u.val * b + p.2) ∈ expanded.zipIdx := by
      rw [← hzip_all]
      exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    rw [hexp_eq, List.zipIdx_map] at hmem_exp
    rcases List.mem_map.mp hmem_exp with ⟨⟨q1, q2⟩, hq_mem, hq_eq⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hq_eq
    rcases hq_eq with ⟨hp1, hp2⟩
    have hbnd := mem_replicate_zipIdx_bounds lPair (q1, q2) hq_mem
    have hsum_lp : (lPair.map Prod.snd).sum ≤ m * b := by
      dsimp only [lPair]; rw [List.map_map]; exact hsum_le
    have hq_le : q1.2 ≤ (lPair.map Prod.snd).sum := hbnd.2
    have hsc_lt : q1.2 < 2 ^ w := by omega
    rcases hbnd.1 with ⟨⟨e, ec⟩, he_mem, hq11, hdiff_lt⟩
    rcases List.mem_map.mp he_mem with ⟨e', he'_mem, he'_eq⟩
    rcases Prod.mk.inj he'_eq with ⟨rfl, rfl⟩
    have hij := hIJ_lt e' he'_mem
    have hk_lt : q2 - q1.2 < h := by
      have hdiff' : q2 - q1.2 < if (e'.toList.getD 3 z).val = 1 then h else 0 := hdiff_lt
      split_ifs at hdiff' <;> omega
    have hlt_Mh : (q1.1.toList.getD 0 z).val * h + (q2 - q1.2) < (M + 1) * h := by
      have hq11' : q1.1 = e' := hq11
      rw [hq11']
      have h1' : ((e'.toList.getD 0 z).val + 1) * h ≤ (M + 1) * h :=
        Nat.mul_le_mul_right h (Nat.lt_succ_of_lt hij.1)
      have h2' : ((e'.toList.getD 0 z).val + 1) * h = (e'.toList.getD 0 z).val * h + h := by ring
      omega
    rw [← hp1, ← hp2]
    simp only [enc4, mkReq1, boundTableIdx, wvec4_toList, encodeNatWord_val hsc_lt, hlt_Mh,
      ↓reduceDIte]
  have hp5_sp : p5.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st4]; rw [packPair_length, length_flatMap_wvec]
        have := distArray_length_le hb (fun i : Fin expanded.length ↦ expanded[i.val]) u
        have := htabsW_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp5_run u; dsimp only [p5, fetchBoundP5] at h'
        rw [MPCProtocol.run_localStep] at h'; dsimp only []; rw [h']
        dsimp only [st5]; rw [packPair_length, packPair_length,
          flatMap_const_len_length (reqs1 u) _ 5 (fun p _ ↦ by simp [p.2.hlen])]
        have := hrowTW_len u; have := hcolTW_len u; have := hreqs1_len u; rw [hS_eq]; omega)
  have hlk1 := fwMultiLookupWVec_correct_and_space (kVal := 2) (kPay := 4) (by omega) (by omega)
    hB hL hbT (by omega : 0 < 2 * b) ⟨b, by ring⟩ (by omega : bT + b ≤ 2 * b) cs hcs2b hmL
    hnT_le h2 hL_w hB_w hnT_w (by omega) (by omega) (by omega) rowTable reqs1 hreqs1_len
  let sLk1 := 2 * ((2 * 2 + 5) * ((L + 1) * B + 1 + 2 * b) + (2 + 2 + 4) * (2 * b)) + 1
  have hlk1W := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sLk1]; omega : sLk1 < 2 ^ w) hlk1.2.2 (saved := colTW) (sS := b) hcolTW_len
  have hp6_sp : p6.RespectsSpace st5 (Rlk + 2) S :=
    MPCProtocol.respectsSpace_mono hlk1W.2 (by rw [hS_eq]; dsimp only [sLk1]; omega)
  let ans1Vecs : Fin m → List (WVec w 6) := fun u ↦
    decodeStream 6 (by omega) (WVec.ofList? 6)
      ((fwMultiLookupWVec 2 4 (by omega) (by omega) cs hcs1 B L bT (2 * b) w).run
        (fun v ↦ packPair w (rowTW v)
          ((reqs1 v).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList))
        Rlk u)
  have hp6_run : p6.run st5 (Rlk + 2) =
      (fun u ↦ packPair w ((ans1Vecs u).flatMap WVec.toList) (colTW u)) :=
    funext fun u ↦ by rw [hlk1W.1 u, (hlk1.1 u).1]
  have hR16 : R16 = 1 + ((2 * L + 6) + (1 + ((4 * L + 12) + (1 + (Rlk + 2))))) := by
    dsimp only [R16, Rlk]; omega
  refine ⟨ans1Vecs, fun u ↦ (hlk1.1 u).2, ?_, ?_, ?_⟩
  · rw [hR16, hProto16, MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run,
      MPCProtocol.run_seq, hp3_run, MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run,
      hp6_run]
  · have h1' := hlk1.2.1; rw [hreqs1_flat, List.map_flatMap] at h1'
    refine h1'.trans (List.Perm.of_eq (List.flatMap_congr fun e _ ↦ ?_))
    split_ifs
    · rw [List.map_map]; rfl
    · rfl
  · rw [hR16, hProto16]
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    refine MPCProtocol.respectsSpace_seq hp3_sp ?_; rw [hp3_run]
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    refine MPCProtocol.respectsSpace_seq hp5_sp ?_; rw [hp5_run]
    exact hp6_sp

private lemma fetchBoundaries_phase79 {h qG b B L w : ℕ}
    (hh : 2 ≤ h) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hq_fit : 2 * (qG + 1) * h ≤ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : cs.prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h4n_w : 4 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : fetchBoundariesSpace B L b < 2 ^ w)
    (colTable rowTable : Fin ((cs.prod * qG + 1) * h) → WVec w 2)
    (entries : List (WVec w 13))
    (hIJ_lt : ∀ v ∈ entries,
      (v.toList.getD 0 (encodeNatWord w 0)).val < cs.prod * qG ∧
      (v.toList.getD 1 (encodeNatWord w 0)).val < cs.prod * qG ∧
      (v.toList.getD 4 (encodeNatWord w 0)).val < cs.prod)
    (hload_le : ∀ u : Fin cs.prod,
      ((entries.filter fun v ↦
        decide ((v.toList.getD 4 (encodeNatWord w 0)).val = u.val)).map fun v ↦
          if (v.toList.getD 3 (encodeNatWord w 0)).val = 1 then h else 0).sum ≤ 24 * b)
    (ans1Vecs : Fin cs.prod → List (WVec w 6))
    (hans1_len : ∀ u, (ans1Vecs u).length ≤ 2 * b)
    (hans1_perm : ((List.finRange cs.prod).flatMap ans1Vecs).Perm
      (entries.flatMap fun e ↦
        if (e.toList.getD 3 (encodeNatWord w 0)).val = 1 then
          (List.finRange h).map fun k : Fin h ↦
            let z := encodeNatWord w 0
            let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z; let wDst := e.toList.getD 4 z
            WVec.append (wvec4 wI wJ wDst (encodeNatWord w k.val))
              (rowTable (boundTableIdx (cs.prod * qG) h (wI.val * h + k.val) hh))
        else [])) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ Nat.le_of_succ_le (hcs c hc).1
    let m := cs.prod; let M := m * qG; let bT := (qG + 1) * h
    let z := encodeNatWord w 0
    let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((ans1Vecs u).flatMap WVec.toList) ((distArray bT colTable u).flatMap WVec.toList)
    let P79 := fetchBoundPhase79Proto h qG b B L w cs hcs1
    let R79 := colSortRounds cs.length + 2 * L + 15
    let S := fetchBoundariesSpace B L b
    let outVecs : Fin m → List (WVec w 7) := fun u ↦
      decodeStream 7 (Nat.zero_lt_succ 6) (WVec.ofList? 7) (P79.run st6 R79 u)
    let targetFor : Fin m → List (WVec w 7) := fun v ↦
      (entries.filter fun e ↦ decide ((e.toList.getD 4 z).val = v.val)).flatMap fun e ↦
        if (e.toList.getD 3 z).val = 1 then
          (List.finRange h).map fun k : Fin h ↦
            let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z
            WVec.append
              (WVec.append (wvec3 wI wJ (encodeNatWord w k.val))
                (rowTable (boundTableIdx M h (wI.val * h + k.val) hh)))
              (colTable (boundTableIdx M h ((wJ.val + 1) * h + k.val) hh))
        else []
    (∀ u : Fin m, P79.run st6 R79 u = (outVecs u).flatMap WVec.toList ∧
      (outVecs u).Perm (targetFor u)) ∧
    P79.RespectsSpace st6 R79 S := by
  intro hcs1 m M bT z st6 P79 R79 S outVecs targetFor
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have hH : 0 < h := by omega
  have hbT : 0 < bT := Nat.mul_pos (Nat.succ_pos qG) hH
  have h2bT : 2 * bT ≤ b := by
    have : 2 * ((qG + 1) * h) = 2 * (qG + 1) * h := by ring
    dsimp only [bT]; omega
  have hbT_le : bT ≤ b := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hS_eq : S = 36 * ((L + 1) * B + 2) + 200 * b + 16 := rfl
  have hS_w' : 36 * ((L + 1) * B + 2) + 200 * b + 16 < 2 ^ w := hS_w
  have h4mb_w : 4 * (m * b) + 2 < 2 ^ w := h4n_w
  have hnT_le : (M + 1) * h ≤ m * bT := by
    have h1' : M + 1 ≤ m * (qG + 1) := by
      have : m * (qG + 1) = m * qG + m := by ring
      dsimp only [M]; omega
    calc (M + 1) * h ≤ (m * (qG + 1)) * h := Nat.mul_le_mul_right h h1'
      _ = m * bT := by dsimp only [bT]; ring
  have hnT_w : (M + 1) * h < 2 ^ w := by
    have : m * bT ≤ m * b := Nat.mul_le_mul_left m hbT_le
    omega
  have hh_w : h < 2 ^ w := by
    have h1' : h ≤ bT := Nat.le_mul_of_pos_left h (Nat.succ_pos qG)
    have h2' : b ≤ m * b := Nat.le_mul_of_pos_left b hm
    omega
  have hcs4b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 4 * b :=
    fun c hc ↦ ⟨(hcs c hc).1, le_trans (hcs c hc).2 (by omega)⟩
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p7 := fetchBoundP7 m h w
  let p8 := fwMultiLookupWVec 2 6 (by omega) (by omega) cs hcs1 B L bT (4 * b) w
  let p9 := fetchBoundP9 m w hm
  have hProto79 : P79 = p7.seq 1 (p8.seq Rlk p9) := rfl
  let colTW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray bT colTable u).flatMap WVec.toList
  have hcolTW_len : ∀ u, (colTW u).length ≤ b := fun u ↦ by
    dsimp only [colTW]; rw [length_flatMap_wvec]; have := distArray_length_le hbT colTable u; omega
  -- Step 7 & 8: lookup `colTable[(J + 1) * h + k]`
  let toReq2 : WVec w 6 → Fin ((M + 1) * h) × WVec w 6 := fun v ↦
    match v.toList with
    | [wI, wJ, wDst, wk, wTC, wTD] =>
      (boundTableIdx M h ((wJ.val + 1) * h + wk.val) hh, wvec6 wI wJ wDst wk wTC wTD)
    | _ => (boundTableIdx M h 0 hh, WVec.zero w 6)
  let reqs2 : Fin m → List (Fin ((M + 1) * h) × WVec w 6) := fun u ↦ (ans1Vecs u).map toReq2
  have hreqs2_len : ∀ u, (reqs2 u).length ≤ 2 * b := fun u ↦ by
    dsimp only [reqs2]; rw [List.length_map]; exact hans1_len u
  have hans1_valid : ∀ u : Fin m, ∀ v ∈ ans1Vecs u,
      ∃ e ∈ entries, ∃ k : Fin h,
        let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z; let wDst := e.toList.getD 4 z
        v = WVec.append (wvec4 wI wJ wDst (encodeNatWord w k.val))
          (rowTable (boundTableIdx M h (wI.val * h + k.val) hh)) := fun u v hv ↦ by
    have hmem : v ∈ (List.finRange m).flatMap ans1Vecs :=
      List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hv⟩
    rw [hans1_perm.mem_iff] at hmem
    rcases List.mem_flatMap.mp hmem with ⟨e, he, hv_e⟩
    split_ifs at hv_e
    · rcases List.mem_map.mp hv_e with ⟨k, _, rfl⟩; exact ⟨e, he, k, rfl⟩
    · simp at hv_e
  let st7 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (colTW u) ((reqs2 u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList)
  have hp7_run : p7.run st6 1 = st7 := by
    funext u; dsimp only [p7, fetchBoundP7]; rw [MPCProtocol.run_localStep]; dsimp only [st6, st7]
    have hl1 := hans1_len u
    rw [unpackPair_packPair (by rw [length_flatMap_wvec]; omega)]
    dsimp only []; rw [decodeStream_wvec (by omega)]; congr 1
    dsimp only [reqs2]; rw [List.flatMap_map]
    refine List.flatMap_congr fun v hv ↦ ?_
    rcases hans1_valid u v hv with ⟨e, he, k, rfl⟩
    have hij := hIJ_lt e he
    set rt := rowTable (boundTableIdx M h ((e.toList.getD 0 z).val * h + k.val) hh)
    rcases rt with ⟨rl, hrl⟩
    match rl, hrl with
    | [r0, r1], _ =>
      have hlt_c : ((e.toList.getD 1 z).val + 1) * h + k.val < (M + 1) * h := by
        have h1' : ((e.toList.getD 1 z).val + 1 + 1) * h ≤ (M + 1) * h :=
          Nat.mul_le_mul_right h (Nat.succ_le_succ hij.2.1)
        have h2' : ((e.toList.getD 1 z).val + 1 + 1) * h =
            ((e.toList.getD 1 z).val + 1) * h + h := by ring
        have h3' := k.isLt; omega
      simp only [toReq2, boundTableIdx, WVec.append_toList, wvec4_toList, List.cons_append,
        List.nil_append, encodeNatWord_val (lt_trans k.isLt hh_w), hlt_c, ↓reduceDIte,
        wvec6_toList]
  have hp7_sp : p7.RespectsSpace st6 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st6]; rw [packPair_length, length_flatMap_wvec, length_flatMap_wvec]
        have := hans1_len u; have := distArray_length_le hbT colTable u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp7_run u; dsimp only [p7, fetchBoundP7] at h'
        rw [MPCProtocol.run_localStep] at h'; dsimp only []; rw [h']
        dsimp only [st7]; rw [packPair_length,
          flatMap_const_len_length (reqs2 u) _ 7 (fun p _ ↦ by simp [p.2.hlen])]
        have := hcolTW_len u; have := hreqs2_len u; rw [hS_eq]; omega)
  have hlk2 := fwMultiLookupWVec_correct_and_space (kVal := 2) (kPay := 6) (by omega) (by omega)
    hB hL hbT (by omega : 0 < 4 * b) ⟨2 * b, by ring⟩ (by omega : bT + 2 * b ≤ 4 * b) cs hcs4b hmL
    hnT_le h2 hL_w hB_w hnT_w (by omega) (by omega) (by omega) colTable reqs2 hreqs2_len
  have hp8_sp : p8.RespectsSpace st7 Rlk S :=
    MPCProtocol.respectsSpace_mono hlk2.2.2 (by rw [hS_eq]; omega)
  obtain ⟨ans2Vecs, hans2_len, hp8_run, hans2_perm⟩ :
      ∃ ans2Vecs : Fin m → List (WVec w 8),
        (∀ u, (ans2Vecs u).length ≤ 4 * b) ∧
        p8.run st7 Rlk = (fun u ↦ (ans2Vecs u).flatMap WVec.toList) ∧
        ((List.finRange m).flatMap ans2Vecs).Perm
          (((List.finRange m).flatMap reqs2).map fun p ↦ WVec.append p.2 (colTable p.1)) :=
    ⟨fun u ↦ decodeStream 8 (by omega) (WVec.ofList? 8) (p8.run st7 Rlk u),
      fun u ↦ (hlk2.1 u).2, funext fun u ↦ (hlk2.1 u).1, hlk2.2.1⟩
  let st8 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (ans2Vecs u).flatMap WVec.toList
  -- Step 9: route 7-word boundary entries to `dst`
  let emit9 : Fin m → List (Fin m × WVec w 7) := fun u ↦
    (ans2Vecs u).filterMap (fetchBoundToPair m w hm)
  let targetAll : List (Fin m × WVec w 7) :=
    entries.flatMap fun e ↦
      let dst : Fin m := ⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩
      (if (e.toList.getD 3 z).val = 1 then
        (List.finRange h).map fun k : Fin h ↦
          let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z
          WVec.append
            (WVec.append (wvec3 wI wJ (encodeNatWord w k.val))
              (rowTable (boundTableIdx M h (wI.val * h + k.val) hh)))
            (colTable (boundTableIdx M h ((wJ.val + 1) * h + k.val) hh))
      else []).map fun x ↦ (dst, x)
  have hemit9_perm : ((List.finRange m).flatMap emit9).Perm targetAll := by
    let toRoute := fetchBoundToPair m w hm
    have hfm : (List.finRange m).flatMap emit9 =
        ((List.finRange m).flatMap ans2Vecs).filterMap toRoute := by
      have haux : ∀ l : List (Fin m),
          l.flatMap emit9 = (l.flatMap ans2Vecs).filterMap toRoute := by
        intro l; induction l with
        | nil => rfl
        | cons u t ih => simp [emit9, List.flatMap_cons, List.filterMap_append, ih, toRoute]
      exact haux (List.finRange m)
    rw [hfm]
    have hreqs2_flat : (List.finRange m).flatMap reqs2 =
        ((List.finRange m).flatMap ans1Vecs).map toReq2 := by
      dsimp only [reqs2]; rw [← List.map_flatMap]
    have hlk2_p := hans2_perm; rw [hreqs2_flat] at hlk2_p
    refine ((hlk2_p.trans ((hans1_perm.map toReq2).map _)).filterMap toRoute).trans
      (List.Perm.of_eq ?_)
    rw [List.map_map, List.map_flatMap, List.filterMap_flatMap]
    refine List.flatMap_congr fun e _ ↦ ?_
    split_ifs
    · rw [List.map_map, List.filterMap_map, List.map_map]
      have hmap_some : ∀ l : List (Fin h),
          (l.filterMap fun k ↦ toRoute (WVec.append (toReq2 (WVec.append
            (wvec4 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z)
              (encodeNatWord w k.val))
            (rowTable (boundTableIdx M h ((e.toList.getD 0 z).val * h + k.val) hh)))).2
            (colTable (toReq2 (WVec.append
              (wvec4 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z)
                (encodeNatWord w k.val))
              (rowTable (boundTableIdx M h ((e.toList.getD 0 z).val * h + k.val) hh)))).1))) =
          l.map fun k ↦
            (⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩,
              WVec.append (WVec.append (wvec3 (e.toList.getD 0 z) (e.toList.getD 1 z)
                (encodeNatWord w k.val))
                (rowTable (boundTableIdx M h ((e.toList.getD 0 z).val * h + k.val) hh)))
                (colTable (boundTableIdx M h (((e.toList.getD 1 z).val + 1) * h + k.val) hh))) := by
        intro l; induction l with
        | nil => rfl
        | cons k tl iht =>
          simp only [List.filterMap_cons, List.map_cons, iht]
          set rt := rowTable (boundTableIdx M h ((e.toList.getD 0 z).val * h + k.val) hh) with hrt
          set ct := colTable (boundTableIdx M h (((e.toList.getD 1 z).val + 1) * h + k.val) hh)
            with hct
          rcases rt with ⟨rl, hrl⟩; rcases ct with ⟨cl, hcl⟩
          match rl, hrl, cl, hcl with
          | [r0, r1], _, [c0, c1], _ =>
            have hstep : toRoute (WVec.append (toReq2 (WVec.append
                (wvec4 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z)
                  (encodeNatWord w k.val))
                ⟨[r0, r1], rfl⟩)).2
                (colTable (toReq2 (WVec.append
                  (wvec4 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z)
                    (encodeNatWord w k.val))
                  ⟨[r0, r1], rfl⟩)).1)) =
                some (⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩,
                  WVec.append (WVec.append (wvec3 (e.toList.getD 0 z) (e.toList.getD 1 z)
                    (encodeNatWord w k.val)) ⟨[r0, r1], rfl⟩) ⟨[c0, c1], rfl⟩) := by
              have hreq2 : toReq2 (WVec.append
                  (wvec4 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z)
                    (encodeNatWord w k.val))
                  ⟨[r0, r1], rfl⟩) =
                  (boundTableIdx M h (((e.toList.getD 1 z).val + 1) * h + k.val) hh,
                   wvec6 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z)
                     (encodeNatWord w k.val) r0 r1) := by
                simp only [toReq2, boundTableIdx, WVec.append_toList, wvec4_toList,
                  List.cons_append, List.nil_append, encodeNatWord_val (lt_trans k.isLt hh_w)]
              rw [hreq2]; dsimp only []; rw [← hct]
              simp only [toRoute, fetchBoundToPair, WVec.append_toList, wvec6_toList,
                List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, true_and]
              apply WVec.ext
              rw [wvec7_toList, WVec.append_toList, WVec.append_toList, wvec3_toList]; rfl
            rw [hstep]
      exact hmap_some _
    · rfl
  have htarget_v : ∀ v : Fin m,
      (targetAll.filterMap fun p ↦ if p.1 = v then some p.2 else none) = targetFor v := fun v ↦ by
    have h1' := filterMap_dst_flatMap entries
      (fun e ↦ (⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩ : Fin m))
      (fun e ↦
        if (e.toList.getD 3 z).val = 1 then
          (List.finRange h).map fun k : Fin h ↦
            let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z
            WVec.append
              (WVec.append (wvec3 wI wJ (encodeNatWord w k.val))
                (rowTable (boundTableIdx M h (wI.val * h + k.val) hh)))
              (colTable (boundTableIdx M h ((wJ.val + 1) * h + k.val) hh))
        else []) v
    rw [show targetAll = _ from rfl, h1']
    dsimp only [targetFor]; congr 1
    refine List.filter_congr fun e he ↦ ?_
    have hlt := (hIJ_lt e he).2.2
    change decide ((⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩ : Fin m) = v) =
      decide ((e.toList.getD 4 z).val = v.val)
    simp only [decide_eq_decide, Fin.ext_iff]
    rw [Nat.mod_eq_of_lt hlt]
  let recv9 : Fin m → List (WVec w 7) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit9 u).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv9_perm : ∀ v : Fin m, (recv9 v).Perm (targetFor v) := fun v ↦ by
    have h1' := filterMap_route_perm emit9 targetAll hemit9_perm v
    rw [htarget_v v] at h1'; exact h1'
  have hrecv9_len : ∀ v : Fin m, (recv9 v).length ≤ 24 * b := fun v ↦ by
    rw [(hrecv9_perm v).length_eq]; dsimp only [targetFor]; rw [List.length_flatMap]
    have hlen_m : ((entries.filter fun e ↦ decide ((e.toList.getD 4 z).val = v.val)).map fun e ↦
        (if (e.toList.getD 3 z).val = 1 then
          (List.finRange h).map fun k : Fin h ↦
            let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z
            WVec.append
              (WVec.append (wvec3 wI wJ (encodeNatWord w k.val))
                (rowTable (boundTableIdx M h (wI.val * h + k.val) hh)))
              (colTable (boundTableIdx M h ((wJ.val + 1) * h + k.val) hh))
        else []).length) =
        (entries.filter fun e ↦ decide ((e.toList.getD 4 z).val = v.val)).map fun e ↦
          if (e.toList.getD 3 z).val = 1 then h else 0 :=
      List.map_congr_left fun e _ ↦ by split_ifs <;> simp
    rw [hlen_m]; exact hload_le v
  have hp9_run : p9.run st8 1 = fun v ↦ (recv9 v).flatMap WVec.toList := by
    funext v; dsimp only [p9, fetchBoundP9]; rw [routeWVecMap_run]; congr 1
    refine List.flatMap_congr fun u _ ↦ ?_
    dsimp only [st8, emit9]; rw [decodeStream_wvec (by omega)]
  have hp9_sp : p9.RespectsSpace st8 1 S := by
    dsimp only [p9, fetchBoundP9]
    let emitFn : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 7) := fun _ ans2W ↦
      (decodeStream 8 (by omega) (WVec.ofList? 8) ans2W).filterMap (fetchBoundToPair m w hm)
    exact routeWVecMap_respectsSpace emitFn st8 S
      (fun u ↦ by
        dsimp only [st8]; rw [length_flatMap_wvec]; have := hans2_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        dsimp only [emitFn, st8]; rw [decodeStream_wvec (by omega)]
        have hle := List.length_filterMap_le (fetchBoundToPair m w hm) (ans2Vecs u)
        have := hans2_len u; rw [hS_eq]; omega)
      (fun v ↦ by
        have hEq : ((List.finRange m).flatMap fun u ↦
            (emitFn u (st8 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
            recv9 v :=
          List.flatMap_congr fun u _ ↦ by
            dsimp only [emitFn, st8, emit9]; rw [decodeStream_wvec (by omega)]
        rw [hEq]; have := hrecv9_len v; rw [hS_eq]; omega)
  have hR79 : R79 = 1 + (Rlk + 1) := by dsimp only [R79, Rlk]; omega
  have hP79_run : ∀ u, P79.run st6 R79 u = (recv9 u).flatMap WVec.toList := fun u ↦ by
    rw [hR79, hProto79, MPCProtocol.run_seq, hp7_run, MPCProtocol.run_seq, hp8_run, hp9_run]
  have hP79_sp : P79.RespectsSpace st6 R79 S := by
    rw [hR79, hProto79]
    refine MPCProtocol.respectsSpace_seq hp7_sp ?_; rw [hp7_run]
    refine MPCProtocol.respectsSpace_seq hp8_sp ?_; rw [hp8_run]
    exact hp9_sp
  refine ⟨fun u ↦ ?_, hP79_sp⟩
  have hout : outVecs u = recv9 u := by
    dsimp only [outVecs]; rw [hP79_run u, decodeStream_wvec (by omega)]
  rw [hout]; exact ⟨hP79_run u, hrecv9_perm u⟩

/-- Correctness and space bound for `unitMongeFetchBoundariesProto`. -/
theorem unitMongeFetchBoundaries_correct_and_space {h qG b B L w : ℕ}
    (hh : 2 ≤ h) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hq_fit : 2 * (qG + 1) * h ≤ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : cs.prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h4n_w : 4 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : fetchBoundariesSpace B L b < 2 ^ w)
    (colTable rowTable : Fin ((cs.prod * qG + 1) * h) → WVec w 2)
    (entries : List (WVec w 13))
    (hent_len : entries.length ≤ cs.prod * b)
    (hIJ_lt : ∀ v ∈ entries,
      (v.toList.getD 0 (encodeNatWord w 0)).val < cs.prod * qG ∧
      (v.toList.getD 1 (encodeNatWord w 0)).val < cs.prod * qG ∧
      (v.toList.getD 4 (encodeNatWord w 0)).val < cs.prod)
    (hsum_le : (entries.map fun v ↦
      if (v.toList.getD 3 (encodeNatWord w 0)).val = 1 then h else 0).sum ≤ cs.prod * b)
    (hload_le : ∀ u : Fin cs.prod,
      ((entries.filter fun v ↦
        decide ((v.toList.getD 4 (encodeNatWord w 0)).val = u.val)).map fun v ↦
          if (v.toList.getD 3 (encodeNatWord w 0)).val = 1 then h else 0).sum ≤ 24 * b) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ Nat.le_of_succ_le (hcs c hc).1
    let m := cs.prod; let M := m * qG; let bT := (qG + 1) * h
    let z := encodeNatWord w 0
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w
        (packPair w ((distArray bT colTable u).flatMap WVec.toList)
          ((distArray bT rowTable u).flatMap WVec.toList))
        ((distArray b (fun i : Fin entries.length ↦ entries[i.val]) u).flatMap WVec.toList)
    let P := unitMongeFetchBoundariesProto h qG b B L w cs hcs1
    let R := fetchBoundariesRounds cs.length L
    let S := fetchBoundariesSpace B L b
    let outVecs : Fin m → List (WVec w 7) := fun u ↦
      decodeStream 7 (Nat.zero_lt_succ 6) (WVec.ofList? 7) (P.run init R u)
    let targetFor : Fin m → List (WVec w 7) := fun v ↦
      (entries.filter fun e ↦ decide ((e.toList.getD 4 z).val = v.val)).flatMap fun e ↦
        if (e.toList.getD 3 z).val = 1 then
          (List.finRange h).map fun k : Fin h ↦
            let wI := e.toList.getD 0 z; let wJ := e.toList.getD 1 z
            WVec.append
              (WVec.append (wvec3 wI wJ (encodeNatWord w k.val))
                (rowTable (boundTableIdx M h (wI.val * h + k.val) hh)))
              (colTable (boundTableIdx M h ((wJ.val + 1) * h + k.val) hh))
        else []
    (∀ u : Fin m, P.run init R u = (outVecs u).flatMap WVec.toList ∧
      (outVecs u).Perm (targetFor u)) ∧
    P.RespectsSpace init R S := by
  intro hcs1 m M bT z init P R S outVecs targetFor
  obtain ⟨ans1Vecs, hans1_len, h16_run, hans1_perm, h16_sp⟩ :=
    fetchBoundaries_phase16 hh hb hB hL hq_fit cs hcs hmL h10 hL_w hB_w h4n_w hS_w
      colTable rowTable entries hent_len hIJ_lt hsum_le
  have h79 := fetchBoundaries_phase79 hh hb hB hL hq_fit cs hcs hmL h10 hL_w hB_w h4n_w hS_w
    colTable rowTable entries hIJ_lt hload_le ans1Vecs hans1_len hans1_perm
  have hR : R =
      (colSortRounds cs.length + 8 * L + 36) + (colSortRounds cs.length + 2 * L + 15) := by
    dsimp only [R, fetchBoundariesRounds]; omega
  have hP : P = (fetchBoundPhase16Proto h qG b B L w cs hcs1).seq
      (colSortRounds cs.length + 8 * L + 36) (fetchBoundPhase79Proto h qG b B L w cs hcs1) := rfl
  have hRun : P.run init R = (fetchBoundPhase79Proto h qG b B L w cs hcs1).run
      (fun u ↦ packPair w ((ans1Vecs u).flatMap WVec.toList)
        ((distArray bT colTable u).flatMap WVec.toList))
      (colSortRounds cs.length + 2 * L + 15) := by
    rw [hR, hP, MPCProtocol.run_seq, h16_run]
  refine ⟨fun u ↦ ?_, ?_⟩
  · have hu := h79.1 u
    dsimp only [outVecs]; rw [hRun]; exact hu
  · rw [hR, hP]
    refine MPCProtocol.respectsSpace_seq h16_sp ?_
    rw [h16_run]; exact h79.2

end FetchBoundariesProtocol

end Papers.arxiv_2404_13486
