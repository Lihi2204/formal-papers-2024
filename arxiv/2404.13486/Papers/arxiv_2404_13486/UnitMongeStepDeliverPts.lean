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

public import Papers.arxiv_2404_13486.UnitMongeStepAssign

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Hotspot-Free Subgrid Point-Slice Delivery Protocol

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

- `fetchSliceRounds`, `fetchSliceSpace`, `unitMongeFetchSliceProto`

## Main results

- `unitMongeFetchSlice_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section DeliveryHelpers

/-- Membership of the first component of an element of `l.zipIdx k`. -/
theorem mem_fst_of_mem_zipIdx {α : Type} (l : List α) (k : ℕ) (x : α × ℕ)
    (hx : x ∈ l.zipIdx k) : x.1 ∈ l := by
  induction l generalizing k with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.zipIdx_cons, List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih (k + 1) ht)

/-- First projection of `scanListExcl (· + ·) acc l` recovers `l`. -/
theorem scanListExcl_add_map_fst (acc : ℕ) (l : List ℕ) :
    (scanListExcl (· + ·) acc l).map Prod.fst = l := by
  induction l generalizing acc with
  | nil => simp [scanListExcl_nil]
  | cons a t ih => simp [scanListExcl_cons, ih]

/-- Both components of every entry in `scanListExcl (· + ·) acc l` are bounded by `acc + l.sum`. -/
theorem scanListExcl_add_le (l : List ℕ) (acc Bnd : ℕ) (hacc : acc + l.sum ≤ Bnd) :
    ∀ p ∈ scanListExcl (· + ·) acc l, p.1 ≤ Bnd ∧ p.2 ≤ Bnd := by
  induction l generalizing acc with
  | nil => intro _ hp; simp [scanListExcl_nil] at hp
  | cons a t ih =>
    intro p hp; rw [scanListExcl_cons, List.mem_cons] at hp
    simp only [List.sum_cons] at hacc
    rcases hp with rfl | ht
    · exact ⟨by omega, by omega⟩
    · exact ih (acc + a) (by omega) p ht

/-- Named 2-word pair decoder shared across `decodeStream` calls so Lean rewrites match cleanly. -/
@[expose] def pairWordsDec (w : ℕ) (xs : List (Fin (2 ^ w))) : Option (Fin (2 ^ w) × Fin (2 ^ w)) :=
  match xs with
  | [c, off] => some (c, off)
  | _ => none

/-- Decoding a list of pairs of words `[a, b]` encoded via `flatMap`. -/
theorem decodeStream_pair_words {w : ℕ} (l : List (ℕ × ℕ)) :
    decodeStream 2 (by omega) (pairWordsDec w)
      (l.flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) =
    l.map fun p ↦ (encodeNatWord w p.1, encodeNatWord w p.2) := by
  have hmap : (l.flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]) =
      (l.map fun p ↦ (encodeNatWord w p.1, encodeNatWord w p.2)).flatMap fun q ↦ [q.1, q.2] := by
    rw [List.flatMap_map]
  rw [hmap]
  exact decodeStream_flatMap_enc_of_good 2 (by omega) (fun _ ↦ True)
    (fun q : Fin (2 ^ w) × Fin (2 ^ w) ↦ [q.1, q.2]) (pairWordsDec w)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) _ (fun _ _ ↦ trivial)

/-- Bounds on every indexed entry of a `flatMap (List.replicate ...)` expansion paired with its
exclusive prefix offsets. -/
theorem mem_replicate_zipIdx_bounds {α : Type} (lPair : List (α × ℕ))
    (q : (α × ℕ) × ℕ)
    (hq : q ∈ ((lPair.zip (scanListExcl (· + ·) 0 (lPair.map Prod.snd))).flatMap
      fun p ↦ List.replicate p.2.1 (p.1.1, p.2.2)).zipIdx) :
    (∃ e ∈ lPair, q.1.1 = e.1 ∧ q.2 - q.1.2 < e.2) ∧
    q.1.2 ≤ (lPair.map Prod.snd).sum := by
  constructor
  · have hmem_map : (q.1.1, q.2 - q.1.2) ∈
        (((lPair.zip (scanListExcl (· + ·) 0 (lPair.map Prod.snd))).flatMap
          fun p ↦ List.replicate p.2.1 (p.1.1, p.2.2)).zipIdx).map
            fun r ↦ (r.1.1, r.2 - r.1.2) :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    rw [flatMap_replicate_zipIdx_eq lPair 0] at hmem_map
    rcases List.mem_flatMap.mp hmem_map with ⟨e, he, hmem_j⟩
    rcases List.mem_map.mp hmem_j with ⟨j, _, hj⟩
    rcases Prod.mk.inj hj with ⟨h1, h2⟩
    exact ⟨e, he, h1.symm, h2 ▸ j.isLt⟩
  · have h1 := mem_fst_of_mem_zipIdx _ 0 q hq
    rcases List.mem_flatMap.mp h1 with ⟨r, hr, hrep⟩
    have hreq := List.eq_of_mem_replicate hrep
    have hmem_sc := (List.of_mem_zip hr).2
    have hle := scanListExcl_add_le (lPair.map Prod.snd) 0 (lPair.map Prod.snd).sum
      (by simp) r.2 hmem_sc
    rw [hreq]; exact hle.2

/-- Filtering a `flatMap` over machine outputs by destination `v` equals filtering the global
flattened list when the routed stream is a permutation of a target list of `(dst, val)` pairs. -/
theorem filterMap_route_perm {m : ℕ} {X : Type}
    (emit : Fin m → List (Fin m × X)) (target : List (Fin m × X))
    (hperm : ((List.finRange m).flatMap emit).Perm target) (v : Fin m) :
    ((List.finRange m).flatMap fun u ↦
      (emit u).filterMap fun p ↦ if p.1 = v then some p.2 else none).Perm
    (target.filterMap fun p ↦ if p.1 = v then some p.2 else none) := by
  have hfm : ∀ l : List (Fin m),
      (l.flatMap fun u ↦ (emit u).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
      (l.flatMap emit).filterMap fun p ↦ if p.1 = v then some p.2 else none := by
    intro l; induction l with
    | nil => rfl
    | cons u t ih => simp [List.flatMap_cons, List.filterMap_append, ih]
  rw [hfm]
  exact hperm.filterMap _

/-- `filterMap` selecting `p.1 = v` over a `flatMap` of `(dst, val)` lists. -/
theorem filterMap_dst_flatMap {m : ℕ} {α X : Type} (l : List α)
    (dstOf : α → Fin m) (itemsOf : α → List X) (v : Fin m) :
    ((l.flatMap fun a ↦ (itemsOf a).map fun x ↦ (dstOf a, x)).filterMap fun p ↦
      if p.1 = v then some p.2 else none) =
    (l.filter fun a ↦ decide (dstOf a = v)).flatMap itemsOf := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filterMap_append, List.filter_cons, ih]
    by_cases h : dstOf a = v
    · simp only [h, decide_true, ↓reduceIte, List.flatMap_cons]
      have hmap : ∀ xs : List X,
          ((xs.map fun x ↦ (v, x)).filterMap fun p ↦ if p.1 = v then some p.2 else none) = xs := by
        intro xs; induction xs with | nil => rfl | cons x tx ihx => simp [ihx]
      rw [hmap]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnil : ∀ xs : List X,
          ((xs.map fun x ↦ (dstOf a, x)).filterMap fun p ↦
            if p.1 = v then some p.2 else none) = [] := by
        intro xs; induction xs with | nil => rfl | cons x tx ihx => simp [h, ihx]
      rw [hnil, List.nil_append]

end DeliveryHelpers

section FetchSliceProtocol

/-- Round count of `unitMongeFetchSliceProto`. -/
abbrev fetchSliceRounds (csLen L : ℕ) : ℕ :=
  colSortRounds csLen + 8 * L + 35

/-- Equational formula for `fetchSliceRounds`. -/
theorem fetchSliceRounds_eq (csLen L : ℕ) :
    fetchSliceRounds csLen L = colSortRounds csLen + 8 * L + 35 := by rfl

/-- Space bound of `unitMongeFetchSliceProto`. -/
abbrev fetchSliceSpace (B L b : ℕ) : ℕ :=
  32 * ((L + 1) * B + 2) + 1600 * b + 16

/-- Equational formula for `fetchSliceSpace`. -/
theorem fetchSliceSpace_eq (B L b : ℕ) :
    fetchSliceSpace B L b = 32 * ((L + 1) * B + 2) + 1600 * b + 16 := by rfl

/-- Hotspot-free point-slice delivery protocol (`main.tex:627-638`): given `packPair w colorArrW
assigned13W` on each machine, expands every slice `[lo, hi)` (at word positions `loIdx, hiIdx` of
each `WVec w 13` record) via `fwPrefixScanExclNat` + `fwReplicateWVec 5` (`b_rep = 24 * b`),
performs a single `fwMultiLookupWVec 3 3` into `colorArr`, and routes `(I, J, color, coord,
partner)` as `WVec w 5` to each record's destination machine `dst`. -/
def unitMongeFetchSliceProto (loIdx hiIdx b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  let z : Fin (2 ^ w) := encodeNatWord w 0
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (_, assW) := unpackPair mem
    let ass := decodeStream 13 (by omega) (WVec.ofList? 13) assW
    let cnts := ass.map fun v ↦
      encodeNatWord w ((v.toList.getD hiIdx z).val - (v.toList.getD loIdx z).val)
    packPair w cnts mem
  let p2 := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, savedW) := unpackPair mem
    let (colW, assW) := unpackPair savedW
    let scs := decodeStream 2 (by omega) (pairWordsDec w) scanW
    let ass := decodeStream 13 (by omega) (WVec.ofList? 13) assW
    let repIn := (ass.zip scs).flatMap fun p ↦
      let l := p.1.toList
      p.2.1 :: (wvec5 (l.getD 0 z) (l.getD 1 z) (l.getD 4 z) (l.getD loIdx z) p.2.2).toList
    packPair w repIn colW
  let p4 := (fwReplicateWVec 5 m B L (24 * b) w hm).withSaved (4 * L + 10)
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (repW, colW) := unpackPair mem
    let vecs := decodeStream 5 (by omega) (WVec.ofList? 5) repW
    let reqs := vecs.zipIdx.flatMap fun p ↦
      match p.1.toList with
      | [wI, wJ, wDst, wLo, wOff] =>
        let idx := wLo.val + (u.val * (24 * b) + p.2 - wOff.val)
        [encodeNatWord w idx, wI, wJ, wDst]
      | _ => []
    packPair w colW reqs
  let p6 := fwMultiLookupWVec 3 3 (by omega) (by omega) cs hcs1 B L b (26 * b) w
  let p7 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 5) fun _ ansW ↦
    let ans := decodeStream 6 (by omega) (WVec.ofList? 6) ansW
    ans.filterMap fun v ↦
      match v.toList with
      | [wI, wJ, wDst, wCol, wCoord, wPart] =>
        some (⟨wDst.val % m, Nat.mod_lt _ hm⟩, wvec5 wI wJ wCol wCoord wPart)
      | _ => none
  p1.seq 1 (p2.seq (2 * L + 6) (p3.seq 1 (p4.seq (4 * L + 12) (p5.seq 1 (p6.seq Rlk p7)))))

/-- Correctness and space bound for `unitMongeFetchSliceProto`. -/
theorem unitMongeFetchSlice_correct_and_space {loIdx hiIdx b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hmL : cs.prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h25n_w : 25 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : fetchSliceSpace B L b < 2 ^ w)
    (colorArr : Fin (cs.prod * b) → WVec w 3)
    (entries : List (WVec w 13))
    (hent_len : entries.length ≤ cs.prod * b)
    (hdst_lt : ∀ v ∈ entries, (v.toList.getD 4 (encodeNatWord w 0)).val < cs.prod)
    (hslice_bnd : ∀ v ∈ entries,
      (v.toList.getD loIdx (encodeNatWord w 0)).val ≤
        (v.toList.getD hiIdx (encodeNatWord w 0)).val ∧
      (v.toList.getD hiIdx (encodeNatWord w 0)).val ≤ cs.prod * b)
    (hsum_le : (entries.map fun v ↦
      (v.toList.getD hiIdx (encodeNatWord w 0)).val -
        (v.toList.getD loIdx (encodeNatWord w 0)).val).sum ≤ 24 * (cs.prod * b))
    (hload_le : ∀ u : Fin cs.prod,
      ((entries.filter fun v ↦
        decide ((v.toList.getD 4 (encodeNatWord w 0)).val = u.val)).map fun v ↦
          (v.toList.getD hiIdx (encodeNatWord w 0)).val -
            (v.toList.getD loIdx (encodeNatWord w 0)).val).sum ≤ 48 * b) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod; let n := m * b
    let z := encodeNatWord w 0
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b colorArr u).flatMap WVec.toList)
        ((distArray b (fun i : Fin entries.length ↦ entries[i.val]) u).flatMap WVec.toList)
    let P := unitMongeFetchSliceProto loIdx hiIdx b B L w cs hcs1
    let R := fetchSliceRounds cs.length L
    let S := fetchSliceSpace B L b
    let outVecs : Fin m → List (WVec w 5) := fun u ↦
      decodeStream 5 (by omega) (WVec.ofList? 5) (P.run init R u)
    let targetFor : Fin m → List (WVec w 5) := fun v ↦
      (entries.filter fun e ↦ decide ((e.toList.getD 4 z).val = v.val)).flatMap fun e ↦
        let lo := (e.toList.getD loIdx z).val
        let hi := (e.toList.getD hiIdx z).val
        (List.finRange (hi - lo)).map fun d ↦
          let idx : Fin n :=
            if hlt : lo + d.val < n then ⟨lo + d.val, hlt⟩
            else ⟨0, Nat.mul_pos (prod_pos_of_ge_one cs hcs1) hb⟩
          WVec.append (wvec2 (e.toList.getD 0 z) (e.toList.getD 1 z)) (colorArr idx)
    (∀ u : Fin m, P.run init R u = (outVecs u).flatMap WVec.toList ∧
      (outVecs u).Perm (targetFor u)) ∧
    P.RespectsSpace init R S := by
  intro hcs1 m n z init P R S outVecs targetFor
  have hm : 0 < m := prod_pos_of_ge_one cs hcs1
  have hn : 0 < n := Nat.mul_pos hm hb
  have h1 : 1 < 2 ^ w := by omega
  have h2 : 2 < 2 ^ w := by omega
  have hS_eq : S = 32 * ((L + 1) * B + 2) + 1600 * b + 16 := rfl
  have hS_w' : 32 * ((L + 1) * B + 2) + 1600 * b + 16 < 2 ^ w := hS_w
  have h25n_w' : 25 * n + 2 < 2 ^ w := h25n_w
  have h24mb_eq : m * (24 * b) = 24 * n := by dsimp only [n]; ring
  have h24mb_w : m * (24 * b) + 1 < 2 ^ w := by omega
  have h26b_w : 26 * b < 2 ^ w := by omega
  have hn_w : n < 2 ^ w := by omega
  have hcs26b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 26 * b :=
    fun c hc ↦ ⟨(hcs c hc).1, le_trans (hcs c hc).2 (by omega)⟩
  let Rlk := colSortRounds cs.length + 2 * L + 13
  let p1 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (_, assW) := unpackPair mem
    let ass := decodeStream 13 (by omega) (WVec.ofList? 13) assW
    let cnts := ass.map fun v ↦
      encodeNatWord w ((v.toList.getD hiIdx z).val - (v.toList.getD loIdx z).val)
    packPair w cnts mem
  let p2 := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (scanW, savedW) := unpackPair mem
    let (colW, assW) := unpackPair savedW
    let scs := decodeStream 2 (by omega) (pairWordsDec w) scanW
    let ass := decodeStream 13 (by omega) (WVec.ofList? 13) assW
    let repIn := (ass.zip scs).flatMap fun p ↦
      let l := p.1.toList
      p.2.1 :: (wvec5 (l.getD 0 z) (l.getD 1 z) (l.getD 4 z) (l.getD loIdx z) p.2.2).toList
    packPair w repIn colW
  let p4 := (fwReplicateWVec 5 m B L (24 * b) w hm).withSaved (4 * L + 10)
  let p5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (repW, colW) := unpackPair mem
    let vecs := decodeStream 5 (by omega) (WVec.ofList? 5) repW
    let reqs := vecs.zipIdx.flatMap fun p ↦
      match p.1.toList with
      | [wI, wJ, wDst, wLo, wOff] =>
        let idx := wLo.val + (u.val * (24 * b) + p.2 - wOff.val)
        [encodeNatWord w idx, wI, wJ, wDst]
      | _ => []
    packPair w colW reqs
  let p6 := fwMultiLookupWVec 3 3 (by omega) (by omega) cs hcs1 B L b (26 * b) w
  let p7 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 5) fun _ ansW ↦
    let ans := decodeStream 6 (by omega) (WVec.ofList? 6) ansW
    ans.filterMap fun v ↦
      match v.toList with
      | [wI, wJ, wDst, wCol, wCoord, wPart] =>
        some (⟨wDst.val % m, Nat.mod_lt _ hm⟩, wvec5 wI wJ wCol wCoord wPart)
      | _ => none
  -- Local slices
  let colW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b colorArr u).flatMap WVec.toList
  let entU : Fin m → List (WVec w 13) := fun u ↦
    distArray b (fun i : Fin entries.length ↦ entries[i.val]) u
  let assW : Fin m → List (Fin (2 ^ w)) := fun u ↦ (entU u).flatMap WVec.toList
  have hcolW_len : ∀ u, (colW u).length ≤ 3 * b := fun u ↦ by
    dsimp only [colW]; rw [length_flatMap_wvec]; have := distArray_length_le hb colorArr u; omega
  have hentU_len : ∀ u, (entU u).length ≤ b := fun u ↦ distArray_length_le hb _ u
  have hassW_len : ∀ u, (assW u).length ≤ 13 * b := fun u ↦ by
    dsimp only [assW]; rw [length_flatMap_wvec]; have := hentU_len u; omega
  have hinit_len : ∀ u, (init u).length ≤ 16 * b + 1 := fun u ↦ by
    change (packPair w (colW u) (assW u)).length ≤ 16 * b + 1
    rw [packPair_length]; have := hcolW_len u; have := hassW_len u; omega
  have hent_flat : (List.finRange m).flatMap entU = entries :=
    distArray_flatMap_getElem hb hent_len
  let cntOf : WVec w 13 → ℕ := fun v ↦
    (v.toList.getD hiIdx z).val - (v.toList.getD loIdx z).val
  let cnts : Fin m → List ℕ := fun u ↦ (entU u).map cntOf
  have hcnts_flat : (List.finRange m).flatMap cnts = entries.map cntOf := by
    dsimp only [cnts]; rw [← List.map_flatMap, hent_flat]
  have hcnts_sum_le : ((List.finRange m).flatMap cnts).sum ≤ 24 * n := by
    rw [hcnts_flat]; exact hsum_le
  -- Step 1: extract `cnts`
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((cnts u).map (encodeNatWord w)) (init u)
  have hp1_run : p1.run init 1 = st1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, st1, cnts]
    rw [unpackPair_packPair (lt_of_le_of_lt (hcolW_len u) (by omega))]
    dsimp only []; rw [decodeStream_wvec (by omega), List.map_map]; rfl
  have hp1_sp : p1.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hinit_len u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hp1_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1, cnts]; rw [packPair_length, List.length_map, List.length_map]
        have := hentU_len u; have := hinit_len u; rw [hS_eq]; omega)
  -- Step 2: exclusive prefix scan
  have hsc := fwPrefixScanExclNat_correct_and_space hB hL hmL h2 hL_w hB_w cnts
    (fun u ↦ by dsimp only [cnts]; rw [List.length_map]; exact hentU_len u)
    (lt_of_le_of_lt hcnts_sum_le (by omega))
  let sSc := 4 * ((L + 1) * B + 1 + b)
  have hscW := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sSc]; omega : sSc < 2 ^ w) hsc.2 (saved := init) (sS := 16 * b + 1) hinit_len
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
  have hsc_bnd : ∀ u : Fin m, ∀ p ∈ scPairs u, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := fun u p hp ↦ by
    have hmem : p ∈ scanListExcl (· + ·) 0 (entries.map cntOf) := by
      rw [← hsc_flat]; exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hp⟩
    have h := scanListExcl_add_le (entries.map cntOf) 0 (24 * n)
      (by rw [Nat.zero_add]; exact hsum_le) p hmem
    exact ⟨by omega, by omega⟩
  -- Step 3 & 4: `fwReplicateWVec 5` with `b_rep = 24 * b`
  let toRep : WVec w 13 × (ℕ × ℕ) → WVec w 5 × ℕ := fun p ↦
    let l := p.1.toList
    (wvec5 (l.getD 0 z) (l.getD 1 z) (l.getD 4 z) (l.getD loIdx z) (encodeNatWord w p.2.2), p.2.1)
  let repIn : Fin m → List (WVec w 5 × ℕ) := fun u ↦ ((entU u).zip (scPairs u)).map toRep
  have hrepIn_len : ∀ u, (repIn u).length ≤ 24 * b := fun u ↦ by
    dsimp only [repIn]; rw [List.length_map, List.length_zip, scanListExcl_length]
    dsimp only [cnts]; rw [List.length_map, min_self]; have := hentU_len u; omega
  have hrepIn_sum : (((List.finRange m).flatMap repIn).map Prod.snd).sum ≤ m * (24 * b) := by
    have h1' : ∀ u, ((repIn u).map Prod.snd) = cnts u := fun u ↦ by
      dsimp only [repIn]; rw [List.map_map]
      have hlen : (scPairs u).length = (entU u).length := by
        dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]
      rw [← scanListExcl_add_map_fst (rangeProd (· + ·) 0 (fun v ↦ (cnts v).sum) 0 u.val) (cnts u)]
      dsimp only [scPairs] at hlen ⊢
      refine List.ext_getElem (by simp [hlen]) fun i h1' h2' ↦ ?_
      simp only [List.getElem_map, List.getElem_zip, Function.comp_apply, toRep]
    rw [List.map_flatMap, List.flatMap_congr fun u _ ↦ h1' u, h24mb_eq]
    exact hcnts_sum_le
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((repIn u).flatMap fun p ↦ encodeNatWord w p.2 :: p.1.toList) (colW u)
  have hp3_run : p3.run st2 1 = st3 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st2, st3]
    have hsc_len : ((scPairs u).flatMap fun p ↦ [encodeNatWord w p.1, encodeNatWord w p.2]).length =
        2 * (entU u).length := by
      rw [flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl)]
      dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]; ring
    rw [unpackPair_packPair (by rw [hsc_len]; have := hentU_len u; omega)]
    dsimp only [init]; rw [unpackPair_packPair (lt_of_le_of_lt (hcolW_len u) (by omega))]
    dsimp only []; rw [decodeStream_pair_words, decodeStream_wvec (by omega)]
    congr 1; dsimp only [repIn]; rw [List.flatMap_map, List.zip_map_right, List.flatMap_map]
    rfl
  have hp3_sp : p3.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st2]; rw [packPair_length, flatMap_const_len_length (scPairs u) _ 2
          (fun _ _ ↦ rfl)]
        dsimp only [scPairs, cnts]; rw [scanListExcl_length, List.length_map]
        have := hentU_len u; have := hinit_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3]; rw [packPair_length,
          flatMap_const_len_length (repIn u) _ 6 (fun p _ ↦ by simp [p.1.hlen])]
        have := hrepIn_len u; have := hcolW_len u; rw [hS_eq]; omega)
  have hrep := fwReplicateWVec_correct_and_space (k := 5) hm hB hL (by omega : 0 < 24 * b) hmL
    h10 hL_w hB_w h24mb_w repIn hrepIn_len hrepIn_sum
  let sRep := (2 * 5 + 6) * ((L + 1) * B + 2 * (24 * b) + 2)
  have hrepW := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [sRep]; omega : sRep < 2 ^ w) hrep.2 (saved := colW) (sS := 3 * b) hcolW_len
  let expanded : List (WVec w 5) :=
    ((List.finRange m).flatMap repIn).flatMap fun p ↦ List.replicate p.2 p.1
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w
      ((distArray (24 * b) (fun i : Fin expanded.length ↦ expanded[i.val]) u).flatMap WVec.toList)
      (colW u)
  have hp4_run : p4.run st3 (4 * L + 12) = st4 := funext fun u ↦ by rw [hrepW.1 u, hrep.1 u]
  have hp4_sp : p4.RespectsSpace st3 (4 * L + 12) S :=
    MPCProtocol.respectsSpace_mono hrepW.2 (by rw [hS_eq]; dsimp only [sRep]; omega)
  -- Characterize `expanded` and its `zipIdx` via `flatMap_replicate_zipIdx_eq`
  have hexp_len : expanded.length ≤ m * (24 * b) := by
    dsimp only [expanded]
    rw [List.length_flatMap]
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
  let enc5 : WVec w 13 × ℕ → WVec w 5 := fun q ↦
    let l := q.1.toList
    wvec5 (l.getD 0 z) (l.getD 1 z) (l.getD 4 z) (l.getD loIdx z) (encodeNatWord w q.2)
  have hexp_eq : expanded = rawExp.map enc5 := by
    dsimp only [expanded, repIn, rawExp]
    rw [← List.map_flatMap, hzip_flat, List.flatMap_map, List.map_flatMap]
    have hzip_l : lPair.zip scFlat = (entries.zip scFlat).map fun p ↦ ((p.1, cntOf p.1), p.2) := by
      dsimp only [lPair]; exact List.zip_map_left
    rw [hzip_l, List.flatMap_map]
    refine List.flatMap_congr fun p _ ↦ ?_
    simp [toRep, enc5, List.map_replicate]
  -- Step 5 & 6: `fwMultiLookupWVec 3 3` into `colorArr`
  let mkReq : WVec w 5 → ℕ → Fin n × WVec w 3 := fun v gpos ↦
    match v.toList with
    | [wI, wJ, wDst, wLo, wOff] =>
      let idxVal := wLo.val + (gpos - wOff.val)
      let idx : Fin n := if hlt : idxVal < n then ⟨idxVal, hlt⟩ else ⟨0, hn⟩
      (idx, wvec3 wI wJ wDst)
    | _ => (⟨0, hn⟩, WVec.zero w 3)
  let reqs : Fin m → List (Fin n × WVec w 3) := fun u ↦
    (distArray (24 * b) (fun i : Fin expanded.length ↦ expanded[i.val]) u).zipIdx.map fun p ↦
      mkReq p.1 (u.val * (24 * b) + p.2)
  have hreqs_len : ∀ u, (reqs u).length ≤ 24 * b := fun u ↦ by
    dsimp only [reqs]; rw [List.length_map, List.length_zipIdx]
    exact distArray_length_le (by omega) _ u
  have hreqs_flat : (List.finRange m).flatMap reqs =
      entries.flatMap fun e ↦
        let lo := (e.toList.getD loIdx z).val
        let hi := (e.toList.getD hiIdx z).val
        (List.finRange (hi - lo)).map fun d ↦
          let idx : Fin n := if hlt : lo + d.val < n then ⟨lo + d.val, hlt⟩ else ⟨0, hn⟩
          (idx, wvec3 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z)) := by
    have h1' : (List.finRange m).flatMap reqs = expanded.zipIdx.map fun p ↦ mkReq p.1 p.2 := by
      dsimp only [reqs]
      have h := distArray_zipIdx_flatMap_eq (by omega : 0 < 24 * b) hexp_len
        (fun i : Fin expanded.length ↦ expanded[i.val]) mkReq
      rw [List.ofFn_getElem] at h; exact h
    rw [h1', hexp_eq, List.zipIdx_map, List.map_map]
    let packReq : WVec w 13 → ℕ → Fin n × WVec w 3 := fun e d ↦
      let lo := (e.toList.getD loIdx z).val
      let idx : Fin n := if hlt : lo + d < n then ⟨lo + d, hlt⟩ else ⟨0, hn⟩
      (idx, wvec3 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z))
    have h2' := congrArg (List.map fun q : WVec w 13 × ℕ ↦ packReq q.1 q.2)
      (flatMap_replicate_zipIdx_eq lPair 0)
    rw [List.map_map, List.map_flatMap] at h2'
    have h3' : rawExp.zipIdx.map ((fun p ↦ mkReq p.1 p.2) ∘ Prod.map enc5 id) =
        rawExp.zipIdx.map fun q ↦ packReq q.1.1 (q.2 - q.1.2) := by
      refine List.map_congr_left fun q hq ↦ ?_
      rcases q with ⟨q1, q2⟩
      have hbnd := mem_replicate_zipIdx_bounds lPair (q1, q2) hq
      have hsum_lp : (lPair.map Prod.snd).sum ≤ 24 * n := by
        dsimp only [lPair]; rw [List.map_map]; exact hsum_le
      have hq_le : q1.2 ≤ (lPair.map Prod.snd).sum := hbnd.2
      have hsc_lt : q1.2 < 2 ^ w := by omega
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      simp only [enc5, mkReq, wvec5_toList, packReq, encodeNatWord_val hsc_lt]
    rw [h3']
    have h4' : (rawExp.zipIdx.map fun q ↦ packReq q.1.1 (q.2 - q.1.2)) =
        rawExp.zipIdx.map ((fun q : WVec w 13 × ℕ ↦ packReq q.1 q.2) ∘
          fun p ↦ (p.1.1, p.2 - p.1.2)) := rfl
    rw [h4']
    dsimp only [rawExp, scFlat]
    rw [h2']
    dsimp only [lPair]; rw [List.flatMap_map]
    refine List.flatMap_congr fun e _ ↦ by rw [List.map_map]; rfl
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (colW u) ((reqs u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList)
  have hp5_run : p5.run st4 1 = st5 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st4, st5]
    have hlen_rep : ((distArray (24 * b) (fun i : Fin expanded.length ↦ expanded[i.val]) u).flatMap
        WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := distArray_length_le (by omega : 0 < 24 * b)
        (fun i : Fin expanded.length ↦ expanded[i.val]) u
      omega
    rw [unpackPair_packPair hlen_rep]; dsimp only []; rw [decodeStream_wvec (by omega)]
    congr 1; dsimp only [reqs]; rw [List.flatMap_map]
    refine List.flatMap_congr fun p hp ↦ ?_
    have hzip_all : (List.finRange m).flatMap (fun v ↦
        (distArray (24 * b) (fun i : Fin expanded.length ↦ expanded[i.val]) v).zipIdx.map
          fun q ↦ (q.1, v.val * (24 * b) + q.2)) = expanded.zipIdx := by
      have h := distArray_zipIdx_flatMap_eq (by omega : 0 < 24 * b) hexp_len
        (fun i : Fin expanded.length ↦ expanded[i.val]) (fun x i ↦ (x, i))
      rw [List.ofFn_getElem, List.map_id' _] at h; exact h
    have hmem_exp : (p.1, u.val * (24 * b) + p.2) ∈ expanded.zipIdx := by
      rw [← hzip_all]
      exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    rw [hexp_eq, List.zipIdx_map] at hmem_exp
    rcases List.mem_map.mp hmem_exp with ⟨⟨q1, q2⟩, hq_mem, hq_eq⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hq_eq
    rcases hq_eq with ⟨hp1, hp2⟩
    have hbnd := mem_replicate_zipIdx_bounds lPair (q1, q2) hq_mem
    have hsum_lp : (lPair.map Prod.snd).sum ≤ 24 * n := by
      dsimp only [lPair]; rw [List.map_map]; exact hsum_le
    have hq_le : q1.2 ≤ (lPair.map Prod.snd).sum := hbnd.2
    have hsc_lt : q1.2 < 2 ^ w := by omega
    rcases hbnd.1 with ⟨⟨e, ec⟩, he_mem, hq11, hdiff_lt⟩
    rcases List.mem_map.mp he_mem with ⟨e', he'_mem, he'_eq⟩
    rcases Prod.mk.inj he'_eq with ⟨rfl, rfl⟩
    have hsl := hslice_bnd e' he'_mem
    have hlt_n : (q1.1.toList.getD loIdx z).val + (q2 - q1.2) < n := by
      have hq11' : q1.1 = e' := hq11
      have hdiff' : q2 - q1.2 <
          (e'.toList.getD hiIdx z).val - (e'.toList.getD loIdx z).val := hdiff_lt
      have hsl2 : (e'.toList.getD hiIdx z).val ≤ n := hsl.2
      rw [hq11']; omega
    rw [← hp1, ← hp2]
    simp only [enc5, mkReq, wvec5_toList, encodeNatWord_val hsc_lt, hlt_n, ↓reduceDIte,
      wvec3_toList]
  have hp5_sp : p5.RespectsSpace st4 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st4]; rw [packPair_length, length_flatMap_wvec]
        have := distArray_length_le (by omega : 0 < 24 * b)
          (fun i : Fin expanded.length ↦ expanded[i.val]) u
        have := hcolW_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hp5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st5]; rw [packPair_length,
          flatMap_const_len_length (reqs u) _ 4 (fun p _ ↦ by simp [p.2.hlen])]
        have := hcolW_len u; have := hreqs_len u; rw [hS_eq]; omega)
  have hlk := fwMultiLookupWVec_correct_and_space (kVal := 3) (kPay := 3) (by omega) (by omega)
    hB hL hb (by omega : 0 < 26 * b) ⟨13 * b, by ring⟩ (by omega : b + 24 * b ≤ 26 * b)
    cs hcs26b hmL le_rfl h2 hL_w hB_w hn_w (by omega) (by omega) (by omega)
    colorArr reqs hreqs_len
  let ansVecs : Fin m → List (WVec w 6) := fun u ↦
    decodeStream 6 (by omega) (WVec.ofList? 6) (p6.run st5 Rlk u)
  have hans_len : ∀ u, (ansVecs u).length ≤ 26 * b := fun u ↦ (hlk.1 u).2
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (ansVecs u).flatMap WVec.toList
  have hp6_run : p6.run st5 Rlk = st6 := funext fun u ↦ (hlk.1 u).1
  have hp6_sp : p6.RespectsSpace st5 Rlk S :=
    MPCProtocol.respectsSpace_mono hlk.2.2 (by rw [hS_eq]; omega)
  -- Step 7: route `(I, J, color, coord, partner)` to `dst`
  let emit7 : Fin m → List (Fin m × WVec w 5) := fun u ↦
    (ansVecs u).filterMap fun v ↦
      match v.toList with
      | [wI, wJ, wDst, wCol, wCoord, wPart] =>
        some (⟨wDst.val % m, Nat.mod_lt _ hm⟩, wvec5 wI wJ wCol wCoord wPart)
      | _ => none
  let targetAll : List (Fin m × WVec w 5) :=
    entries.flatMap fun e ↦
      let lo := (e.toList.getD loIdx z).val
      let hi := (e.toList.getD hiIdx z).val
      let dst : Fin m := ⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩
      (List.finRange (hi - lo)).map fun d ↦
        let idx : Fin n := if hlt : lo + d.val < n then ⟨lo + d.val, hlt⟩ else ⟨0, hn⟩
        (dst, WVec.append (wvec2 (e.toList.getD 0 z) (e.toList.getD 1 z)) (colorArr idx))
  have hemit7_perm : ((List.finRange m).flatMap emit7).Perm targetAll := by
    let toRoute : WVec w 6 → Option (Fin m × WVec w 5) := fun v ↦
      match v.toList with
      | [wI, wJ, wDst, wCol, wCoord, wPart] =>
        some (⟨wDst.val % m, Nat.mod_lt _ hm⟩, wvec5 wI wJ wCol wCoord wPart)
      | _ => none
    have hfm : (List.finRange m).flatMap emit7 =
        ((List.finRange m).flatMap ansVecs).filterMap toRoute := by
      have haux : ∀ l : List (Fin m),
          l.flatMap emit7 = (l.flatMap ansVecs).filterMap toRoute := by
        intro l; induction l with
        | nil => rfl
        | cons u t ih => simp [emit7, List.flatMap_cons, List.filterMap_append, ih, toRoute]
      exact haux (List.finRange m)
    rw [hfm]
    refine (hlk.2.1.filterMap toRoute).trans (List.Perm.of_eq ?_)
    rw [hreqs_flat, List.map_flatMap, List.filterMap_flatMap]
    refine List.flatMap_congr fun e _ ↦ ?_
    rw [List.map_map, List.filterMap_map]
    have hmap_some : ∀ (l : List (Fin ((e.toList.getD hiIdx z).val - (e.toList.getD loIdx z).val))),
        (l.filterMap fun d ↦ toRoute (WVec.append
          (wvec3 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z))
          (colorArr (if hlt : (e.toList.getD loIdx z).val + d.val < n then
            ⟨(e.toList.getD loIdx z).val + d.val, hlt⟩ else ⟨0, hn⟩)))) =
        l.map fun d ↦
          (⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩,
            WVec.append (wvec2 (e.toList.getD 0 z) (e.toList.getD 1 z))
              (colorArr (if hlt : (e.toList.getD loIdx z).val + d.val < n then
                ⟨(e.toList.getD loIdx z).val + d.val, hlt⟩ else ⟨0, hn⟩))) := by
      intro l; induction l with
      | nil => rfl
      | cons d tl iht =>
        simp only [List.filterMap_cons, List.map_cons, iht]
        set cV := colorArr (if hlt : (e.toList.getD loIdx z).val + d.val < n then
          ⟨(e.toList.getD loIdx z).val + d.val, hlt⟩ else ⟨0, hn⟩)
        rcases cV with ⟨cl, hcl⟩
        match cl, hcl with
        | [c0, c1, c2], _ =>
          have h1' : toRoute (WVec.append
              (wvec3 (e.toList.getD 0 z) (e.toList.getD 1 z) (e.toList.getD 4 z))
              ⟨[c0, c1, c2], rfl⟩) =
              some (⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩,
                WVec.append (wvec2 (e.toList.getD 0 z) (e.toList.getD 1 z))
                  ⟨[c0, c1, c2], rfl⟩) := by
            simp only [toRoute, WVec.append_toList, wvec3_toList, List.cons_append, List.nil_append,
              Option.some.injEq, Prod.mk.injEq, true_and]
            apply WVec.ext
            rw [wvec5_toList, WVec.append_toList, wvec2_toList]; rfl
          rw [h1']
    exact hmap_some _
  have htarget_v : ∀ v : Fin m,
      (targetAll.filterMap fun p ↦ if p.1 = v then some p.2 else none) = targetFor v := fun v ↦ by
    have h1' := filterMap_dst_flatMap entries
      (fun e ↦ (⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩ : Fin m))
      (fun e ↦
        let lo := (e.toList.getD loIdx z).val
        let hi := (e.toList.getD hiIdx z).val
        (List.finRange (hi - lo)).map fun d ↦
          let idx : Fin n := if hlt : lo + d.val < n then ⟨lo + d.val, hlt⟩ else ⟨0, hn⟩
          WVec.append (wvec2 (e.toList.getD 0 z) (e.toList.getD 1 z)) (colorArr idx)) v
    have hEq_t : targetAll = entries.flatMap fun e ↦
        ((List.finRange ((e.toList.getD hiIdx z).val - (e.toList.getD loIdx z).val)).map fun d ↦
          let idx : Fin n :=
            if hlt : (e.toList.getD loIdx z).val + d.val < n then
              ⟨(e.toList.getD loIdx z).val + d.val, hlt⟩ else ⟨0, hn⟩
          WVec.append (wvec2 (e.toList.getD 0 z) (e.toList.getD 1 z)) (colorArr idx)).map
          fun x ↦ ((⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩ : Fin m), x) := by
      dsimp only [targetAll]; refine List.flatMap_congr fun e _ ↦ by rw [List.map_map]; rfl
    rw [hEq_t, h1']
    dsimp only [targetFor]; congr 1
    refine List.filter_congr fun e he ↦ ?_
    have hlt := hdst_lt e he
    change decide ((⟨(e.toList.getD 4 z).val % m, Nat.mod_lt _ hm⟩ : Fin m) = v) =
      decide ((e.toList.getD 4 z).val = v.val)
    simp only [decide_eq_decide, Fin.ext_iff]
    rw [Nat.mod_eq_of_lt hlt]
  let recv7 : Fin m → List (WVec w 5) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit7 u).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv7_perm : ∀ v : Fin m, (recv7 v).Perm (targetFor v) := fun v ↦ by
    have h1' := filterMap_route_perm emit7 targetAll hemit7_perm v
    rw [htarget_v v] at h1'; exact h1'
  have hrecv7_len : ∀ v : Fin m, (recv7 v).length ≤ 48 * b := fun v ↦ by
    rw [(hrecv7_perm v).length_eq]
    dsimp only [targetFor]
    rw [List.length_flatMap]
    have hlen_m : ((entries.filter fun e ↦ decide ((e.toList.getD 4 z).val = v.val)).map fun e ↦
        ((List.finRange ((e.toList.getD hiIdx z).val - (e.toList.getD loIdx z).val)).map
          fun d ↦
            let idx : Fin n :=
              if hlt : (e.toList.getD loIdx z).val + d.val < n then
                ⟨(e.toList.getD loIdx z).val + d.val, hlt⟩ else ⟨0, hn⟩
            WVec.append (wvec2 (e.toList.getD 0 z) (e.toList.getD 1 z)) (colorArr idx)).length) =
        (entries.filter fun e ↦ decide ((e.toList.getD 4 z).val = v.val)).map fun e ↦
          (e.toList.getD hiIdx z).val - (e.toList.getD loIdx z).val :=
      List.map_congr_left fun e _ ↦ by rw [List.length_map, List.length_finRange]
    rw [hlen_m]; exact hload_le v
  have hp7_run : p7.run st6 1 = fun v ↦ (recv7 v).flatMap WVec.toList := by
    funext v; rw [routeWVecMap_run]; congr 1
    refine List.flatMap_congr fun u _ ↦ ?_
    dsimp only [st6, emit7]; rw [decodeStream_wvec (by omega)]
  have hp7_sp : p7.RespectsSpace st6 1 S := by
    let toPair : WVec w 6 → Option (Fin m × WVec w 5) := fun v ↦
      match v.toList with
      | [wI, wJ, wDst, wCol, wCoord, wPart] =>
        some (⟨wDst.val % m, Nat.mod_lt _ hm⟩, wvec5 wI wJ wCol wCoord wPart)
      | _ => none
    let emitFn : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 5) := fun _ ansW ↦
      (decodeStream 6 (by omega) (WVec.ofList? 6) ansW).filterMap toPair
    exact routeWVecMap_respectsSpace emitFn st6 S
      (fun u ↦ by dsimp only [st6]; rw [length_flatMap_wvec]; have := hans_len u; rw [hS_eq]; omega)
      (fun u ↦ by
        dsimp only [emitFn, st6]; rw [decodeStream_wvec (by omega)]
        have hle := List.length_filterMap_le toPair (ansVecs u)
        have := hans_len u; rw [hS_eq]; omega)
      (fun v ↦ by
        have hEq : ((List.finRange m).flatMap fun u ↦
            (emitFn u (st6 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none) =
            recv7 v :=
          List.flatMap_congr fun u _ ↦ by
            dsimp only [emitFn, st6, emit7, toPair]; rw [decodeStream_wvec (by omega)]
        rw [hEq]; have := hrecv7_len v; rw [hS_eq]; omega)
  -- Stitch all 7 phases
  have hRsplit : R = 1 + ((2 * L + 6) + (1 + ((4 * L + 12) + (1 + (Rlk + 1))))) := by
    dsimp only [R, fetchSliceRounds, Rlk]; omega
  have hP_run : ∀ u, P.run init R u = (recv7 u).flatMap WVec.toList := fun u ↦ by
    rw [hRsplit]; dsimp only [P]; unfold unitMongeFetchSliceProto
    change (p1.seq 1 (p2.seq (2 * L + 6) (p3.seq 1 (p4.seq (4 * L + 12)
      (p5.seq 1 (p6.seq Rlk p7)))))).run init _ u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, MPCProtocol.run_seq, hp3_run,
      MPCProtocol.run_seq, hp4_run, MPCProtocol.run_seq, hp5_run, MPCProtocol.run_seq, hp6_run,
      hp7_run]
  have hP_sp : P.RespectsSpace init R S := by
    rw [hRsplit]; dsimp only [P]; unfold unitMongeFetchSliceProto
    change (p1.seq 1 (p2.seq (2 * L + 6) (p3.seq 1 (p4.seq (4 * L + 12)
      (p5.seq 1 (p6.seq Rlk p7)))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    refine MPCProtocol.respectsSpace_seq hp3_sp ?_; rw [hp3_run]
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    refine MPCProtocol.respectsSpace_seq hp5_sp ?_; rw [hp5_run]
    refine MPCProtocol.respectsSpace_seq hp6_sp ?_; rw [hp6_run]
    exact hp7_sp
  refine ⟨fun u ↦ ?_, hP_sp⟩
  have hout : outVecs u = recv7 u := by
    dsimp only [outVecs]; rw [hP_run u, decodeStream_wvec (by omega)]
  rw [hout]; exact ⟨hP_run u, hrecv7_perm u⟩

end FetchSliceProtocol

end Papers.arxiv_2404_13486
