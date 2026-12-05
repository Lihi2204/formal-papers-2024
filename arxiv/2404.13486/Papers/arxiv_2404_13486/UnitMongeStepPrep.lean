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

public import Papers.arxiv_2404_13486.MPCFixedScan
public import Papers.arxiv_2404_13486.SubgridSolver
public import Papers.arxiv_2404_13486.UnitMongeGridMPC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.3 Preliminaries: Compaction, Sorted Color Tables, and Load Bounds

This module provides the fixed-width building blocks and combinatorial bounds for Section 3.3
(`main.tex:597-639`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix
Multiplication, with Applications to LIS* (`arXiv:2404.13486`):
- `mpcCompactWVec`: compacts arbitrary distributed `WVec w k` lists of total length `≤ m * b` into
  exact `distArray b` layout in `2 * L + 9` rounds.
- `sortedColorTable`: sorted `WVec w 3` index of `(color, coord, partner)` pairs together with
  `rankLt` slice-membership and cardinality theorems.
- `unitMongeBuildColorsProto`: builds `rowByColor` and `colByColor` via two `sliceCompactSort`
  passes.
- `isInteresting_implies_rowPierced_color`, `card_interesting_inSubgrid_le`: proves every
  interesting point in subgrid `(I, J)` has its row added to `(I, J)`, bounding per-subgrid
  interesting output by its row-point load.
- `card_active_triples_le`, `subgrid_weight_le`, `sum_subgrid_weights_le`: exact global and
  per-subgrid weight bounds feeding `prefixBinPack_load_lt`.

## Main definitions

- `mpcCompactWVec`, `unitMongeBuildColorsProto`, `sortedColorVec`

## Main results

- `mpcCompactWVec_correct_and_space`
- `sortedColorVec_slice_iff`, `sortedColorVec_slice_count`
- `unitMongeBuildColors_correct_and_space`
- `isInteresting_implies_rowPierced_color`, `card_interesting_inSubgrid_le`
- `card_active_triples_le`, `subgrid_weight_le`, `sum_subgrid_weights_le`
-/

public section

namespace Papers.arxiv_2404_13486

section CompactWVec

/-- Fixed-width compaction of `WVec w k` lists across `m` machines into exact `distArray b`
layout in `2 * L + 9` rounds (`fwPrefixScanExclNat` + 1 routing round + local `placeByKey`). -/
def mpcCompactWVec (k m B L b w : ℕ) (hk : 0 < k) : MPCProtocol m (Fin (2 ^ w)) :=
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream k hk (WVec.ofList? k) mem
    packPair w (vecs.map fun _ ↦ encodeNatWord w 1) mem
  let scanSaved := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let r1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := k + 1) fun _ mem ↦
    let (scanW, origW) := unpackPair mem
    let offs := decodeStream 2 (by omega)
      (fun l ↦ match l with | [_, off] => some off.val | _ => none) scanW
    let vecs := decodeStream k hk (WVec.ofList? k) origW
    (offs.zip vecs).filterMap fun p ↦
      if hdst : p.1 / b < m then
        some (⟨p.1 / b, hdst⟩, WVec.cons (encodeNatWord w (p.1 % b)) p.2)
      else none
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream (k + 1) (Nat.succ_pos k) (WVec.ofList? (k + 1)) mem
    let placed := placeByKey vecs.length
      (fun v ↦ match v.toList with | x :: _ => x.val | [] => 0)
      (fun v ↦ match v.toList with
        | _ :: rest => (WVec.ofList? k rest).getD (WVec.zero w k)
        | [] => WVec.zero w k)
      (WVec.zero w k) vecs
    placed.flatMap WVec.toList
  prep.seq 1 <| scanSaved.seq (2 * L + 6) <| r1.seq 1 r2

/-- Helper: `scanListExcl (· + ·) acc (List.replicate len 1)` emits `(1, acc + idx)`. -/
private lemma scanListExcl_ones (acc : ℕ) :
    ∀ len : ℕ, scanListExcl (· + ·) acc (List.replicate len 1) =
      (List.finRange len).map fun i ↦ (1, acc + i.val) := by
  intro len
  induction len generalizing acc with
  | zero => simp [scanListExcl_nil]
  | succ n ih =>
    rw [List.replicate_succ, scanListExcl_cons, ih (acc + 1), List.finRange_succ, List.map_cons,
      List.map_map]
    simp only [Fin.val_zero, Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Fin.val_succ, Prod.mk.injEq, true_and]; omega

/-- Helper: `foldl (· + ·) acc l = acc + l.sum`. -/
private lemma list_foldl_add_eq (l : List ℕ) :
    ∀ acc : ℕ, l.foldl (· + ·) acc = acc + l.sum := by
  induction l with
  | nil => intro acc; simp
  | cons a t ih => intro acc; simp only [List.foldl_cons, List.sum_cons, ih]; omega

private lemma list_sum_map_ones {α : Type*} (l : List α) :
    (l.map fun _ ↦ (1 : ℕ)).sum = l.length := by
  induction l with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- Helper: `rangeProd (· + ·) 0 (fun v ↦ (xs v).length) 0 u` equals the length of the prefix
`((List.finRange m).take u).flatMap xs`. -/
private lemma rangeProd_length_eq {m : ℕ} {X : Type*} (xs : Fin m → List X) :
    ∀ u ≤ m, rangeProd (· + ·) 0 (fun v ↦ (xs v).length) 0 u =
      (((List.finRange m).take u).flatMap xs).length := by
  intro u hu
  have hfun : (fun v ↦ (xs v).length) = fun v ↦ ((xs v).map fun _ ↦ 1).foldl (· + ·) 0 := by
    funext v; rw [list_foldl_add_eq, Nat.zero_add, list_sum_map_ones]
  rw [hfun, rangeProd_eq_foldl_take (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero
    (fun v ↦ (xs v).map fun _ ↦ 1) u hu, list_foldl_add_eq, Nat.zero_add]
  have hmap : ((List.finRange m).take u).flatMap (fun v ↦ (xs v).map fun _ ↦ 1) =
      (((List.finRange m).take u).flatMap xs).map fun _ ↦ 1 := by
    rw [List.map_flatMap]
  rw [hmap, list_sum_map_ones]

/-- Helper: global index `rangeProd ... u + j` recovers `flat[rangeProd ... u + j] = (xs u)[j]`. -/
private lemma flatMap_finRange_getElem {m : ℕ} {X : Type*} (xs : Fin m → List X) (u : Fin m)
    {j : ℕ} (hj : j < (xs u).length) :
    let off := (((List.finRange m).take u.val).flatMap xs).length
    have hlt : off + j < ((List.finRange m).flatMap xs).length := by
      have hsplit : (List.finRange m).flatMap xs =
          ((List.finRange m).take u.val).flatMap xs ++ xs u ++
            ((List.finRange m).drop (u.val + 1)).flatMap xs := by
        have hfr : List.finRange m =
            (List.finRange m).take u.val ++ [u] ++ (List.finRange m).drop (u.val + 1) := by
          conv_lhs => rw [← List.take_append_drop (u.val + 1) (List.finRange m)]
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some,
            List.getElem_finRange]
          simp only [Fin.cast_mk, Fin.eta]
        conv_lhs => rw [hfr]
        simp [List.flatMap_append]
      rw [hsplit, List.length_append, List.length_append]; omega
    ((List.finRange m).flatMap xs)[off + j]'hlt = (xs u)[j]'hj := by
  intro off hlt
  have hsplit : (List.finRange m).flatMap xs =
      ((List.finRange m).take u.val).flatMap xs ++ xs u ++
        ((List.finRange m).drop (u.val + 1)).flatMap xs := by
    have hfr : List.finRange m =
        (List.finRange m).take u.val ++ [u] ++ (List.finRange m).drop (u.val + 1) := by
      conv_lhs => rw [← List.take_append_drop (u.val + 1) (List.finRange m)]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some,
        List.getElem_finRange]
      simp only [Fin.cast_mk, Fin.eta]
    conv_lhs => rw [hfr]
    simp [List.flatMap_append]
  have h1 : (((List.finRange m).flatMap xs)[off + j]?) = some ((xs u)[j]'hj) := by
    rw [hsplit, List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hj]
  rw [List.getElem?_eq_getElem hlt] at h1
  exact Option.some.inj h1

/-- Helper: every index `idx < flat.length` uniquely decomposes as `off(u) + j` for some
`u : Fin m` and `j < (xs u).length`. -/
private lemma exists_unique_chunk_of_lt_flatMap {m : ℕ} {X : Type*} (xs : Fin m → List X)
    {idx : ℕ} (hidx : idx < ((List.finRange m).flatMap xs).length) :
    ∃ (u : Fin m) (j : ℕ), j < (xs u).length ∧
      (((List.finRange m).take u.val).flatMap xs).length + j = idx := by
  have haux : ∀ k ≤ m, idx < (((List.finRange m).take k).flatMap xs).length →
      ∃ (u : Fin m) (j : ℕ), u.val < k ∧ j < (xs u).length ∧
        (((List.finRange m).take u.val).flatMap xs).length + j = idx := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      intro hlt
      have htk : (List.finRange m).take (k + 1) =
          (List.finRange m).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
          List.getElem_finRange]
        simp only [Fin.cast_mk]
      rw [htk, List.flatMap_append, List.flatMap_singleton, List.length_append] at hlt
      by_cases hlt' : idx < (((List.finRange m).take k).flatMap xs).length
      · rcases ih (by omega) hlt' with ⟨u, j, hu, hj, heq⟩
        exact ⟨u, j, by omega, hj, heq⟩
      · exact ⟨⟨k, hk⟩, idx - (((List.finRange m).take k).flatMap xs).length,
          Nat.lt_succ_self k, by omega, by dsimp only; omega⟩
  have hfull := haux m le_rfl (by rw [List.take_of_length_le (by simp)]; exact hidx)
  rcases hfull with ⟨u, j, _, hj, heq⟩
  exact ⟨u, j, hj, heq⟩

/-- Correctness and space bound for `mpcCompactWVec`. -/
theorem mpcCompactWVec_correct_and_space {k m B L b b_in w : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hB : 0 < B) (hL : 1 ≤ L) (hb : 0 < b) (hmL : m ≤ B ^ L)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hn_w : m * b < 2 ^ w)
    (hsp_w : 4 * ((L + 1) * B + 1 + b_in) < 2 ^ w)
    (xs : Fin m → List (WVec w k)) (hxs : ∀ u, (xs u).length ≤ b_in)
    (hTot : ((List.finRange m).flatMap xs).length ≤ m * b) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦ (xs u).flatMap WVec.toList
    let flat : List (WVec w k) := (List.finRange m).flatMap xs
    let R := 2 * L + 9
    let S := max (2 * (4 * ((L + 1) * B + 1 + b_in) + k * b_in) + 1) ((k + 1) * (b_in + b))
    (∀ u : Fin m, (mpcCompactWVec k m B L b w hk).run init R u =
      (distArray b (fun i : Fin flat.length ↦ flat[i.val]) u).flatMap WVec.toList) ∧
    (mpcCompactWVec k m B L b w hk).RespectsSpace init R S := by
  intro init flat R S
  have h1 : 1 < 2 ^ w := by omega
  have hb_w : b < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_of_pos_left b hm) hn_w
  let ones : Fin m → List ℕ := fun u ↦ List.replicate (xs u).length 1
  have hones_len : ∀ u, (ones u).length ≤ b_in := fun u ↦ by
    dsimp only [ones]; rw [List.length_replicate]; exact hxs u
  have hones_sum : ((List.finRange m).flatMap ones).sum = flat.length := by
    have haux : ∀ l : List (Fin m), (l.flatMap ones).sum = (l.flatMap xs).length := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.sum_append, List.length_append, ih, ones,
          List.sum_replicate, smul_eq_mul, mul_one]
    exact haux (List.finRange m)
  have hones_map : ∀ u, (xs u).map (fun _ ↦ encodeNatWord w 1) =
      (ones u).map (encodeNatWord w) := fun u ↦ by
    dsimp only [ones]; rw [List.map_replicate, List.map_const']
  let offOf : Fin m → ℕ := fun u ↦ (((List.finRange m).take u.val).flatMap xs).length
  have hrange_eq : ∀ u : Fin m,
      rangeProd (· + ·) 0 (fun v ↦ (ones v).sum) 0 u.val = offOf u := fun u ↦ by
    have hsum : (fun v ↦ (ones v).sum) = fun v ↦ (xs v).length := by
      funext v; simp [ones]
    rw [hsum]; exact rangeProd_length_eq xs u.val (le_of_lt u.isLt)
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream k hk (WVec.ofList? k) mem
    packPair w (vecs.map fun _ ↦ encodeNatWord w 1) mem
  let scanSaved := (fwPrefixScanExclNat m B L w).withSaved (2 * L + 4)
  let emit : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w (k + 1)) := fun _ mem ↦
    let (scanW, origW) := unpackPair mem
    let offs := decodeStream 2 (by omega)
      (fun l ↦ match l with | [_, off] => some off.val | _ => none) scanW
    let vecs := decodeStream k hk (WVec.ofList? k) origW
    (offs.zip vecs).filterMap fun p ↦
      if hdst : p.1 / b < m then
        some (⟨p.1 / b, hdst⟩, WVec.cons (encodeNatWord w (p.1 % b)) p.2)
      else none
  let r1 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap emit
  let r2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vecs := decodeStream (k + 1) (Nat.succ_pos k) (WVec.ofList? (k + 1)) mem
    let placed := placeByKey vecs.length
      (fun v ↦ match v.toList with | x :: _ => x.val | [] => 0)
      (fun v ↦ match v.toList with
        | _ :: rest => (WVec.ofList? k rest).getD (WVec.zero w k)
        | [] => WVec.zero w k)
      (WVec.zero w k) vecs
    placed.flatMap WVec.toList
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((ones u).map (encodeNatWord w)) (init u)
  let scanOut : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (scanListExcl (· + ·) (offOf u) (ones u)).flatMap fun p ↦
      [encodeNatWord w p.1, encodeNatWord w p.2]
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (scanOut u) (init u)
  have hprep_run : prep.run init 1 = st1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, st1]
    rw [decodeStream_wvec hk, hones_map u]
  have hprep_sp : prep.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, S]; rw [length_flatMap_wvec]
        have := Nat.mul_le_mul_left k (hxs u); omega)
      (fun u ↦ by
        have h' := congrFun hprep_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1, init, S]
        rw [packPair_length, List.length_map, length_flatMap_wvec]
        have h1' := hones_len u; have h2' := Nat.mul_le_mul_left k (hxs u); omega)
  have hscan := fwPrefixScanExclNat_correct_and_space hB hL hmL h2 hL_w hB_w ones hones_len
    (by rw [hones_sum]; exact lt_of_le_of_lt hTot hn_w)
  have hscanW := MPCProtocol.withSaved_run_and_space h1 hsp_w hscan.2
    (saved := init) (sS := k * b_in)
    (fun u ↦ by dsimp only [init]; rw [length_flatMap_wvec]; exact Nat.mul_le_mul_left k (hxs u))
  have hscan_run : scanSaved.run st1 (2 * L + 6) = st2 := by
    funext u; rw [hscanW.1 u, hscan.1 u, hrange_eq u]
  have hscan_sp : scanSaved.RespectsSpace st1 (2 * L + 6) S :=
    MPCProtocol.respectsSpace_mono hscanW.2 (le_max_left _ _)
  have hoff_add_le : ∀ u : Fin m, offOf u + (xs u).length ≤ flat.length := fun u ↦ by
    have hfr : List.finRange m =
        (List.finRange m).take u.val ++ [u] ++ (List.finRange m).drop (u.val + 1) := by
      conv_lhs => rw [← List.take_append_drop (u.val + 1) (List.finRange m)]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some,
        List.getElem_finRange]
      simp only [Fin.cast_mk, Fin.eta]
    have hsplit : flat = ((List.finRange m).take u.val).flatMap xs ++ xs u ++
        ((List.finRange m).drop (u.val + 1)).flatMap xs := by
      dsimp only [flat]; conv_lhs => rw [hfr]
      simp [List.flatMap_append]
    dsimp only [offOf]; rw [hsplit, List.length_append, List.length_append]; omega
  have hfl_le : flat.length ≤ m * b := hTot
  -- Exact emission of `r1`
  have hemit_eq : ∀ u : Fin m,
      emit u (st2 u) = (List.finRange (xs u).length).map fun j ↦
        let idx := offOf u + j.val
        have hidx_lt : idx < m * b := by
          have := hoff_add_le u; have := j.isLt; omega
        (⟨idx / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ hidx_lt)⟩,
         WVec.cons (encodeNatWord w (idx % b)) ((xs u)[j.val])) := by
    intro u
    dsimp only [emit, st2]
    have hscan_len : (scanOut u).length = 2 * (xs u).length := by
      dsimp only [scanOut, ones]
      rw [scanListExcl_ones, List.flatMap_map, flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl),
        List.length_finRange]; ring
    have hscan_lt : (scanOut u).length < 2 ^ w := by
      rw [hscan_len]; have := hxs u; omega
    rw [unpackPair_packPair hscan_lt]; dsimp only []
    have hdec_offs : decodeStream 2 (by omega)
        (fun l ↦ match l with | [_, off] => some off.val | _ => none) (scanOut u) =
        (List.finRange (xs u).length).map fun j ↦ offOf u + j.val := by
      dsimp only [scanOut, ones]
      rw [scanListExcl_ones, List.flatMap_map]
      have hidx_w : ∀ j : Fin (xs u).length, offOf u + j.val < 2 ^ w := fun j ↦ by
        have := hoff_add_le u; have := j.isLt; omega
      have hdec' := decodeStream_flatMap_enc_of_good 2 (by omega) (fun x : ℕ ↦ x < 2 ^ w)
        (fun x ↦ [encodeNatWord w 1, encodeNatWord w x])
        (fun l ↦ match l with | [_, off] => some off.val | _ => none)
        (fun _ ↦ rfl) (fun x hx ↦ by simp [encodeNatWord_val hx])
        ((List.finRange (xs u).length).map fun j ↦ offOf u + j.val)
        (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact hidx_w j)
      simpa only [List.flatMap_map] using hdec'
    rw [hdec_offs, decodeStream_wvec hk]
    have hzip : ((List.finRange (xs u).length).map fun j ↦ offOf u + j.val).zip (xs u) =
        (List.finRange (xs u).length).map fun j ↦ (offOf u + j.val, (xs u)[j.val]) := by
      refine List.ext_getElem (by simp) fun i h1' _ ↦ ?_
      have hi : i < (xs u).length := by simpa using h1'
      simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    rw [hzip, List.filterMap_map]
    have hfm_eq : ∀ l : List (Fin (xs u).length),
        (l.filterMap fun j ↦
          if hdst : (offOf u + j.val) / b < m then
            some ((⟨(offOf u + j.val) / b, hdst⟩ : Fin m),
              WVec.cons (encodeNatWord w ((offOf u + j.val) % b)) (xs u)[j.val])
          else none) =
        l.map fun j ↦
          ((⟨(offOf u + j.val) / b, Nat.div_lt_of_lt_mul
            (mul_comm m b ▸ (by have := hoff_add_le u; have := j.isLt; omega))⟩ :
            Fin m), WVec.cons (encodeNatWord w ((offOf u + j.val) % b)) (xs u)[j.val]) := fun l ↦ by
      induction l with
      | nil => rfl
      | cons j rest ih =>
        have hdst : (offOf u + j.val) / b < m :=
          Nat.div_lt_of_lt_mul (mul_comm m b ▸ (by have := hoff_add_le u; have := j.isLt; omega))
        simp only [List.filterMap_cons, List.map_cons, hdst, ↓reduceDIte, ih]
    exact hfm_eq (List.finRange (xs u).length)
  -- Received messages at machine `v`: exact `distArray b flat v` tagged with local offset
  let recv : Fin m → List (WVec w (k + 1)) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit u (st2 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv_eq : ∀ v : Fin m,
      recv v = (distArray b (fun i : Fin flat.length ↦
        WVec.cons (encodeNatWord w (i.val % b)) flat[i.val]) v) := by
    intro v
    -- Every `(u, j)` emits at global index `idx = offOf u + j.val` in increasing order
    have hflat_em : (List.finRange m).flatMap (fun u ↦ emit u (st2 u)) =
        (List.finRange flat.length).map fun i : Fin flat.length ↦
          (⟨i.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le i.isLt hTot)⟩,
           WVec.cons (encodeNatWord w (i.val % b)) flat[i.val]) := by
      have hlen_em : ((List.finRange m).flatMap (fun u ↦ emit u (st2 u))).length = flat.length := by
        have haux : ∀ l : List (Fin m),
            (l.flatMap fun u ↦ emit u (st2 u)).length = (l.flatMap xs).length := fun l ↦ by
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.flatMap_cons, List.length_append, ih, hemit_eq a, List.length_map,
              List.length_finRange]
        exact haux (List.finRange m)
      refine List.ext_getElem (by rw [hlen_em, List.length_map, List.length_finRange])
        fun idx h1' h2' ↦ ?_
      have hidx : idx < flat.length := by rwa [List.length_map, List.length_finRange] at h2'
      rcases exists_unique_chunk_of_lt_flatMap xs hidx with ⟨u, j, hj, heq⟩
      have heq' : offOf u + j = idx := heq
      have hlen_prefix : (((List.finRange m).take u.val).flatMap fun a ↦ emit a (st2 a)).length =
          offOf u := by
        have haux : ∀ l : List (Fin m),
            (l.flatMap fun a ↦ emit a (st2 a)).length = (l.flatMap xs).length := fun l ↦ by
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.flatMap_cons, List.length_append, ih, hemit_eq a, List.length_map,
              List.length_finRange]
        exact haux ((List.finRange m).take u.val)
      have hget_em : ((List.finRange m).flatMap fun a ↦ emit a (st2 a))[idx]? =
          (emit u (st2 u))[j]? := by
        have hfr : List.finRange m =
            (List.finRange m).take u.val ++ [u] ++ (List.finRange m).drop (u.val + 1) := by
          conv_lhs => rw [← List.take_append_drop (u.val + 1) (List.finRange m)]
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp), Option.toList_some,
            List.getElem_finRange]
          simp only [Fin.cast_mk, Fin.eta]
        conv_lhs => rw [hfr]
        simp only [List.flatMap_append, List.flatMap_singleton]
        have hlen_u : (emit u (st2 u)).length = (xs u).length := by rw [hemit_eq u]; simp
        rw [List.getElem?_append_left (by rw [List.length_append, hlen_prefix, hlen_u]; omega),
          List.getElem?_append_right (by rw [hlen_prefix]; omega), hlen_prefix]
        have hsub : idx - offOf u = j := by omega
        rw [hsub]
      rw [List.getElem?_eq_getElem h1'] at hget_em
      rw [hemit_eq u,
        List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact hj)]
        at hget_em
      have hval := Option.some.inj hget_em
      rw [hval]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      have hflat_eq := flatMap_finRange_getElem xs u hj
      have hfl : flat[idx]'hidx = (xs u)[j]'hj := by
        have : flat[offOf u + j]'(by omega) = (xs u)[j]'hj := hflat_eq
        simpa only [heq'] using this
      simp only [heq', hfl]
    dsimp only [recv]
    rw [← List.filterMap_flatMap, hflat_em, List.filterMap_map, distArray_eq_filterMap]
    refine List.filterMap_congr fun i _ ↦ ?_
    by_cases hdiv : i.val / b = v.val
    · have heq : (⟨i.val / b, Nat.div_lt_of_lt_mul
          (mul_comm m b ▸ lt_of_lt_of_le i.isLt hTot)⟩ : Fin m) = v := Fin.ext hdiv
      simp [hdiv]
    · have hne : (⟨i.val / b, Nat.div_lt_of_lt_mul
          (mul_comm m b ▸ lt_of_lt_of_le i.isLt hTot)⟩ : Fin m) ≠ v :=
        fun h ↦ hdiv (congrArg Fin.val h)
      simp [hdiv, hne]
  have hrecv_len : ∀ v : Fin m, (recv v).length ≤ b := fun v ↦ by
    rw [hrecv_eq v]; exact distArray_length_le hb _ v
  have hr1_run : r1.run st2 1 = fun v ↦ (recv v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit st2 v
  have hr1_sp : r1.RespectsSpace st2 1 S :=
    routeWVecMap_respectsSpace emit st2 S
      (fun u ↦ by
        dsimp only [st2, init, S]; rw [packPair_length, length_flatMap_wvec]
        have hlen_sc : (scanOut u).length = 2 * (xs u).length := by
          dsimp only [scanOut, ones]
          rw [scanListExcl_ones, List.flatMap_map, flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl),
            List.length_finRange]; ring
        rw [hlen_sc]; have h1' := hxs u; have h2' := Nat.mul_le_mul_left k h1'; omega)
      (fun u ↦ by
        rw [hemit_eq u, List.length_map, List.length_finRange]
        have h1' : (k + 1) * (xs u).length ≤ (k + 1) * b_in := Nat.mul_le_mul_left _ (hxs u)
        have h2' : (k + 1) * b_in ≤ (k + 1) * (b_in + b) := Nat.mul_le_mul_left _ (by omega)
        exact le_trans h1' (le_trans h2' (le_max_right _ _)))
      (fun v ↦ by
        change (k + 1) * (recv v).length ≤ S
        have h1' : (k + 1) * (recv v).length ≤ (k + 1) * b := Nat.mul_le_mul_left _ (hrecv_len v)
        have h2' : (k + 1) * b ≤ (k + 1) * (b_in + b) := Nat.mul_le_mul_left _ (by omega)
        exact le_trans h1' (le_trans h2' (le_max_right _ _)))
  have hr2_run : r2.run (fun v ↦ (recv v).flatMap WVec.toList) 1 =
      fun v ↦ (distArray b (fun i : Fin flat.length ↦ flat[i.val]) v).flatMap WVec.toList := by
    funext v
    rw [MPCProtocol.run_localStep, decodeStream_wvec (Nat.succ_pos k)]
    dsimp only []
    congr 1
    rw [hrecv_eq v]
    set dArr := distArray b (fun i : Fin flat.length ↦ flat[i.val]) v
    have hrec_map : distArray b (fun i : Fin flat.length ↦
        WVec.cons (encodeNatWord w (i.val % b)) flat[i.val]) v =
        (List.finRange dArr.length).map fun j ↦
          WVec.cons (encodeNatWord w j.val) dArr[j.val] := by
      have hd_len : dArr.length =
          min b (flat.length - v.val * b) := by
        dsimp only [dArr]; rw [distArray_eq_finRange_b hb]
        have haux : ∀ n : ℕ, ((List.finRange b).filterMap fun off : Fin b ↦
            if v.val * b + off.val < n then some () else none).length =
            min b (n - v.val * b) := fun n ↦ by
          have h1' : ∀ l : List (Fin b),
              (l.filterMap fun off : Fin b ↦
                if v.val * b + off.val < n then some () else none).length =
              (l.filter fun off : Fin b ↦ decide (v.val * b + off.val < n)).length := fun l ↦ by
            induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.filterMap_cons, List.filter_cons]
              by_cases hlt : v.val * b + a.val < n <;> simp [hlt, ih]
          rw [h1', ← List.toFinset_card_of_nodup ((List.nodup_finRange b).filter _)]
          have hset : (List.filter (fun off : Fin b ↦ decide (v.val * b + off.val < n))
              (List.finRange b)).toFinset =
              Finset.univ.filter fun off : Fin b ↦ off.val < min b (n - v.val * b) := by
            ext off; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
            have := off.isLt; omega
          rw [hset]
          refine Finset.card_bij (fun off _ ↦ off.val) ?_ ?_ ?_ |>.trans (Finset.card_range _)
          · intro off ho; exact Finset.mem_range.mpr (Finset.mem_filter.mp ho).2
          · intro a _ c _ h; exact Fin.ext h
          · intro x hx
            have hx' := Finset.mem_range.mp hx
            exact ⟨⟨x, lt_of_lt_of_le hx' (min_le_left _ _)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
        have hsame : ((List.finRange b).filterMap fun off : Fin b ↦
            if hlt : v.val * b + off.val < flat.length then
              some flat[v.val * b + off.val]
            else none).length =
            ((List.finRange b).filterMap fun off : Fin b ↦
              if v.val * b + off.val < flat.length then some () else none).length := by
          generalize List.finRange b = l
          induction l with
          | nil => rfl
          | cons a t ih =>
            simp only [List.filterMap_cons]
            by_cases hlt : v.val * b + a.val < flat.length <;> simp [hlt, ih]
        rw [hsame, haux flat.length]
      have hd_get : ∀ j : Fin dArr.length,
          dArr[j.val] = flat[v.val * b + j.val]'(by have := j.isLt; omega) := by
        intro j
        have hlt_j : v.val * b + j.val < flat.length := by have := j.isLt; omega
        have hlt_b : j.val < b := by have := j.isLt; omega
        have hget := distArray_eq_finRange_b hb (fun i : Fin flat.length ↦ flat[i.val]) v
        have hpref : (List.finRange b).filterMap (fun off : Fin b ↦
            if hlt : v.val * b + off.val < flat.length then some flat[v.val * b + off.val]
            else none) =
            (List.finRange dArr.length).map fun t ↦
              flat[v.val * b + t.val]'(by have := t.isLt; omega) := by
          have htk : List.finRange b =
              (List.finRange b).take dArr.length ++ (List.finRange b).drop dArr.length :=
            (List.take_append_drop dArr.length (List.finRange b)).symm
          conv_lhs => rw [htk]
          rw [List.filterMap_append]
          have hdrop_nil : ((List.finRange b).drop dArr.length).filterMap (fun off : Fin b ↦
              if hlt : v.val * b + off.val < flat.length then some flat[v.val * b + off.val]
              else none) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro off hoff
            rw [List.mem_iff_getElem] at hoff
            rcases hoff with ⟨t, ht, rfl⟩
            simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
            have ht' : dArr.length + t < b := by
              simp only [List.length_drop, List.length_finRange] at ht; omega
            have hge : flat.length ≤ v.val * b + (dArr.length + t) := by omega
            simp [not_lt.mpr hge]
          rw [hdrop_nil, List.append_nil]
          have htake_eq : (List.finRange b).take dArr.length =
              (List.finRange dArr.length).map fun t ↦ ⟨t.val, by have := t.isLt; omega⟩ := by
            refine List.ext_getElem (by simp; omega) fun t h1' h2' ↦ ?_
            have ht : t < dArr.length := by simpa using h2'
            simp [List.getElem_take, List.getElem_finRange]
          rw [htake_eq, List.filterMap_map]
          have haux : ∀ l : List (Fin dArr.length),
              (l.filterMap fun t ↦
                if hlt : v.val * b + t.val < flat.length then some flat[v.val * b + t.val]
                else none) =
              l.map fun t ↦ flat[v.val * b + t.val]'(by have := t.isLt; omega) := fun l ↦ by
            induction l with
            | nil => rfl
            | cons t rest ih =>
              have hlt : v.val * b + t.val < flat.length := by have := t.isLt; omega
              simp only [List.filterMap_cons, List.map_cons, hlt, ↓reduceDIte, ih]
          exact haux (List.finRange dArr.length)
        have h1' : dArr = (List.finRange dArr.length).map fun t ↦
            flat[v.val * b + t.val]'(by have := t.isLt; omega) := hget.trans hpref
        have h2' : dArr[j.val] = ((List.finRange dArr.length).map fun t ↦
            flat[v.val * b + t.val]'(by have := t.isLt; omega))[j.val]'(by simp) := by
          congr 1
        rw [h2', List.getElem_map, List.getElem_finRange]; simp only [Fin.cast_mk]
      have hrec_eq : distArray b (fun i : Fin flat.length ↦
          WVec.cons (encodeNatWord w (i.val % b)) flat[i.val]) v =
          (List.finRange dArr.length).map fun t ↦
            WVec.cons (encodeNatWord w ((v.val * b + t.val) % b))
              (flat[v.val * b + t.val]'(by have := t.isLt; omega)) := by
        rw [distArray_eq_finRange_b hb]
        have htk : List.finRange b =
            (List.finRange b).take dArr.length ++ (List.finRange b).drop dArr.length :=
          (List.take_append_drop dArr.length (List.finRange b)).symm
        conv_lhs => rw [htk]
        rw [List.filterMap_append]
        have hdrop_nil : ((List.finRange b).drop dArr.length).filterMap (fun off : Fin b ↦
            if hlt : v.val * b + off.val < flat.length then
              some (WVec.cons (encodeNatWord w ((v.val * b + off.val) % b))
                flat[v.val * b + off.val])
            else none) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro off hoff
          rw [List.mem_iff_getElem] at hoff
          rcases hoff with ⟨t, ht, rfl⟩
          simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
          have ht' : dArr.length + t < b := by
            simp only [List.length_drop, List.length_finRange] at ht; omega
          have hge : flat.length ≤ v.val * b + (dArr.length + t) := by omega
          simp [not_lt.mpr hge]
        rw [hdrop_nil, List.append_nil]
        have htake_eq : (List.finRange b).take dArr.length =
            (List.finRange dArr.length).map fun t ↦ ⟨t.val, by have := t.isLt; omega⟩ := by
          refine List.ext_getElem (by simp; omega) fun t h1' h2' ↦ ?_
          have ht : t < dArr.length := by simpa using h2'
          simp [List.getElem_take, List.getElem_finRange]
        rw [htake_eq, List.filterMap_map]
        have haux : ∀ l : List (Fin dArr.length),
            (l.filterMap fun t ↦
              if hlt : v.val * b + t.val < flat.length then
                some (WVec.cons (encodeNatWord w ((v.val * b + t.val) % b))
                  flat[v.val * b + t.val])
              else none) =
            l.map fun t ↦
              WVec.cons (encodeNatWord w ((v.val * b + t.val) % b))
                (flat[v.val * b + t.val]'(by have := t.isLt; omega)) := fun l ↦ by
          induction l with
          | nil => rfl
          | cons t rest ih =>
            have hlt : v.val * b + t.val < flat.length := by have := t.isLt; omega
            simp only [List.filterMap_cons, List.map_cons, hlt, ↓reduceDIte, ih]
        exact haux (List.finRange dArr.length)
      rw [hrec_eq]
      refine List.map_congr_left fun t _ ↦ ?_
      have ht_b : t.val < b := by have := t.isLt; omega
      have hmod : (v.val * b + t.val) % b = t.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_b]
      rw [hmod, hd_get t]
    rw [hrec_map]
    have hlen_rec : ((List.finRange dArr.length).map fun j ↦
        WVec.cons (encodeNatWord w j.val) dArr[j.val]).length = dArr.length := by simp
    rw [hlen_rec]
    have hd_of : dArr = (List.finRange dArr.length).map fun j ↦ dArr[j.val] := by
      rw [← List.ofFn_eq_map, List.ofFn_getElem]
    conv_rhs => rw [hd_of]
    refine placeByKey_eq (fun off ↦ ?_) (fun vec hvec _ ↦ ?_)
    · refine ⟨WVec.cons (encodeNatWord w off.val) dArr[off.val],
        List.mem_map.mpr ⟨off, List.mem_finRange off, rfl⟩, ?_⟩
      have hoff_w : off.val < 2 ^ w :=
        lt_of_lt_of_le (lt_of_lt_of_le off.isLt (distArray_length_le hb _ v)) (le_of_lt hb_w)
      simp [WVec.cons_toList, encodeNatWord_val hoff_w]
    · rcases List.mem_map.mp hvec with ⟨j, _, rfl⟩
      have hj_w : j.val < 2 ^ w :=
        lt_of_lt_of_le (lt_of_lt_of_le j.isLt (distArray_length_le hb _ v)) (le_of_lt hb_w)
      simp only [WVec.cons_toList, WVec.ofList?_toList, Option.getD_some, encodeNatWord_val hj_w]
  have hr2_sp : r2.RespectsSpace (fun v ↦ (recv v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun v ↦ by
        rw [length_flatMap_wvec]
        have h1' : (k + 1) * (recv v).length ≤ (k + 1) * b := Nat.mul_le_mul_left _ (hrecv_len v)
        have h2' : (k + 1) * b ≤ (k + 1) * (b_in + b) := Nat.mul_le_mul_left _ (by omega)
        exact le_trans h1' (le_trans h2' (le_max_right _ _)))
      (fun v ↦ by
        rw [decodeStream_wvec (Nat.succ_pos k), length_flatMap_wvec, placeByKey_length]
        have h1' : k * (recv v).length ≤ (k + 1) * b :=
          le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (hrecv_len v))
        have h2' : (k + 1) * b ≤ (k + 1) * (b_in + b) := Nat.mul_le_mul_left _ (by omega)
        exact le_trans h1' (le_trans h2' (le_max_right _ _)))
  have hRsplit : R = 1 + ((2 * L + 6) + (1 + 1)) := by dsimp only [R]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold mpcCompactWVec
    change (prep.seq 1 (scanSaved.seq (2 * L + 6) (r1.seq 1 r2))).run init _ u = _
    rw [MPCProtocol.run_seq, hprep_run, MPCProtocol.run_seq, hscan_run,
      MPCProtocol.run_seq, hr1_run, hr2_run]
  · rw [hRsplit]; unfold mpcCompactWVec
    change (prep.seq 1 (scanSaved.seq (2 * L + 6) (r1.seq 1 r2))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hprep_sp ?_; rw [hprep_run]
    refine MPCProtocol.respectsSpace_seq hscan_sp ?_; rw [hscan_run]
    refine MPCProtocol.respectsSpace_seq hr1_sp ?_; rw [hr1_run]
    exact hr2_sp

end CompactWVec

section SortedColorTables

/-- Build `rowByColor` and `colByColor` (`distArray b` of sorted `WVec w 3` entries
`(color, coord, partner)`) from `uP ++ rC ++ uP⁻¹ ++ cC` in `2 * colSortRounds csLen + 14` rounds.
-/
def unitMongeBuildColorsProto (b w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let Rsort := colSortRounds cs.length + 6
  let prepRow : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let uPS := mem.take b
    let rCS := (mem.drop b).take b
    let rowVecs := ((rCS.zip uPS).zipIdx).map fun p ↦
      wvec3 p.1.1 (encodeNatWord w (u.val * b + p.2)) p.1.2
    packPair w (rowVecs.flatMap WVec.toList) mem
  let sortRow := (sliceCompactSort b w cs hcs1).withSaved Rsort
  let prepCol : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (rowSortedW, orig) := unpackPair mem
    let uPinvS := (orig.drop (2 * b)).take b
    let cCS := orig.drop (3 * b)
    let colVecs := ((cCS.zip uPinvS).zipIdx).map fun p ↦
      wvec3 p.1.1 (encodeNatWord w (u.val * b + p.2)) p.1.2
    packPair w (colVecs.flatMap WVec.toList) rowSortedW
  let sortCol := (sliceCompactSort b w cs hcs1).withSaved Rsort
  let swapOut : MPCProtocol cs.prod (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colSortedW, rowSortedW) := unpackPair mem
    packPair w rowSortedW colSortedW
  prepRow.seq 1 <| sortRow.seq (Rsort + 2) <| prepCol.seq 1 <| sortCol.seq (Rsort + 2) swapOut

/-- Sorted `WVec w 3` color-coordinate table `(color, coord, partner)` for a permutation `perm`
and color map `col`. -/
def sortedColorVec {h n : ℕ} (w : ℕ) (perm : Fin n → Fin n) (col : Fin n → Fin h) :
    Fin n → WVec w 3 :=
  let raw : List (WVec w 3) := (List.finRange n).map fun i ↦
    wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val) (encodeNatWord w (perm i).val)
  let sorted := raw.mergeSort (fun x y ↦ decide (x ≤ y))
  fun idx ↦ sorted[idx.val]'(by rw [List.length_mergeSort]; simp [raw])

/-- Exact `rankLt` slice-membership theorem for `sortedColorVec`: indices in
`[rankLt A (c₀, lo, 0), rankLt A (c₀, hi, 0))` correspond bijectively to coordinates
`i ∈ [lo, hi)` of color `c₀`. -/
theorem sortedColorVec_slice_spec {h n w : ℕ} (hh_w : h < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (perm : Fin n → Fin n) (col : Fin n → Fin h)
    (c₀ : Fin h) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    let A := sortedColorVec w perm col
    let qLo := wvec3 (encodeNatWord w c₀.val) (encodeNatWord w lo) (encodeNatWord w 0)
    let qHi := wvec3 (encodeNatWord w c₀.val) (encodeNatWord w hi) (encodeNatWord w 0)
    rankLt A qLo ≤ rankLt A qHi ∧
    rankLt A qHi ≤ n ∧
    (∀ idx : Fin n, rankLt A qLo ≤ idx.val ∧ idx.val < rankLt A qHi ↔
      ∃ i : Fin n, A idx =
        wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val) (encodeNatWord w (perm i).val) ∧
        col i = c₀ ∧ lo ≤ i.val ∧ i.val < hi) ∧
    (∀ i : Fin n, col i = c₀ → lo ≤ i.val → i.val < hi →
      ∃ idx : Fin n, rankLt A qLo ≤ idx.val ∧ idx.val < rankLt A qHi ∧
        A idx = wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val)
          (encodeNatWord w (perm i).val)) ∧
    rankLt A qHi - rankLt A qLo =
      (Finset.univ.filter fun i : Fin n ↦ col i = c₀ ∧ lo ≤ i.val ∧ i.val < hi).card := by
  intro A qLo qHi
  let raw : List (WVec w 3) := (List.finRange n).map fun i ↦
    wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val) (encodeNatWord w (perm i).val)
  let sorted := raw.mergeSort (fun x y ↦ decide (x ≤ y))
  have hlen_s : sorted.length = n := by rw [List.length_mergeSort]; simp [raw]
  have hperm_s : sorted.Perm raw := List.mergeSort_perm _ _
  have hpw_s : sorted.Pairwise (· ≤ ·) :=
    List.Pairwise.imp (fun h ↦ of_decide_eq_true h)
      (List.pairwise_mergeSort (fun _ _ _ hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
        (fun a c ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a c) _)
  have hmono_A : Monotone A := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpw_s) i.val j.val (by omega) (by omega) hlt
  -- Key property of `Monotone A`: `A idx < q ↔ idx.val < rankLt A q`
  have hlt_iff_rank : ∀ (q : WVec w 3) (idx : Fin n), A idx < q ↔ idx.val < rankLt A q := by
    intro q idx
    rw [rankLt_eq_card_filter]
    have hfilt : ∀ k : ℕ, k ≤ n → (∀ i : Fin n, i.val < k ↔ A i < q) →
        (Finset.univ.filter fun i : Fin n ↦ A i < q).card = k := by
      intro k hk hiff
      have hset : (Finset.univ.filter fun i : Fin n ↦ A i < q) =
          Finset.univ.filter fun i : Fin n ↦ i.val < k := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hiff i).symm
      rw [hset]
      refine (Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)).trans
        (Finset.card_range k)
    let k := match Fin.find? fun i : Fin n ↦ decide (¬ A i < q) with
      | some j => j.val
      | none => n
    have hk_le : k ≤ n := by
      dsimp only [k]; cases Fin.find? (fun i : Fin n ↦ decide (¬ A i < q)) with
      | none => exact le_rfl | some j => exact le_of_lt j.isLt
    have hk_iff : ∀ i : Fin n, i.val < k ↔ A i < q := by
      intro i; dsimp only [k]
      cases hf : Fin.find? (fun j : Fin n ↦ decide (¬ A j < q)) with
      | none =>
        have hnot := Fin.find?_eq_none_iff.mp hf i
        simp only [decide_eq_false_iff_not, not_not] at hnot
        exact ⟨fun _ ↦ hnot, fun _ ↦ i.isLt⟩
      | some j =>
        have hmem := Fin.mem_find?_iff.mp hf
        have hj_ge : q ≤ A j := not_lt.mp (of_decide_eq_true hmem.1)
        constructor
        · intro hlt
          have := hmem.2 i hlt
          simp only [decide_eq_true_eq, not_not] at this; exact this
        · intro hlt
          by_contra hge; push Not at hge
          have := hmono_A (show j ≤ i from hge)
          exact not_lt_of_ge (le_trans hj_ge this) hlt
    convert (hk_iff idx).symm using 2
    exact (Finset.card_bij (fun i _ ↦ i) (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ h) (fun i hi ↦ ⟨i, by simpa using hi, rfl⟩)).trans (hfilt k hk_le hk_iff)
  -- Item comparison against `(c₀, bound, 0)`
  have hcmp : ∀ (i : Fin n) (bd : ℕ), bd ≤ n →
      ((wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val)
        (encodeNatWord w (perm i).val) <
       wvec3 (encodeNatWord w c₀.val) (encodeNatWord w bd) (encodeNatWord w 0)) ↔
      ((col i).val < c₀.val ∨ (col i = c₀ ∧ i.val < bd))) := by
    intro i bd hbd
    rw [wvec3_lt_iff, Prod.Lex.lt_iff]
    simp only [ofLex_toLex, Prod.Lex.lt_iff,
      encodeNatWord_val (w := w) (lt_trans (col i).isLt hh_w),
      encodeNatWord_val (w := w) (lt_trans i.isLt (by omega)),
      encodeNatWord_val (w := w) (lt_trans (perm i).isLt (by omega)),
      encodeNatWord_val (w := w) (lt_trans c₀.isLt hh_w),
      encodeNatWord_val (w := w) (by omega : bd < 2 ^ w),
      encodeNatWord_val (w := w) (by omega : 0 < 2 ^ w),
      Nat.not_lt_zero, and_false, or_false, Fin.ext_iff]
  have hmem_raw : ∀ idx : Fin n, ∃ i : Fin n,
      A idx = wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val)
        (encodeNatWord w (perm i).val) := fun idx ↦ by
    have hmem : A idx ∈ sorted := List.getElem_mem (by omega)
    rw [hperm_s.mem_iff] at hmem
    rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    exact ⟨i, hi.symm⟩
  have hq_le : qLo ≤ qHi := by
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact le_rfl
    · refine le_of_lt ?_
      rw [wvec3_lt_iff, Prod.Lex.lt_iff]
      simp only [ofLex_toLex, Prod.Lex.lt_iff,
        encodeNatWord_val (w := w) (lt_trans c₀.isLt hh_w),
        encodeNatWord_val (w := w) (by omega : lo < 2 ^ w),
        encodeNatWord_val (w := w) (by omega : hi < 2 ^ w),
        encodeNatWord_val (w := w) (by omega : 0 < 2 ^ w)]
      exact Or.inr ⟨trivial, Or.inl hlt⟩
  have hrank_le : rankLt A qLo ≤ rankLt A qHi := by
    rw [rankLt_eq_card_filter, rankLt_eq_card_filter]
    exact Finset.card_le_card fun idx hi' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      exact lt_of_lt_of_le hi' hq_le
  have hslice : ∀ idx : Fin n, rankLt A qLo ≤ idx.val ∧ idx.val < rankLt A qHi ↔
      ∃ i : Fin n, A idx =
        wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val) (encodeNatWord w (perm i).val) ∧
        col i = c₀ ∧ lo ≤ i.val ∧ i.val < hi := by
    intro idx
    rw [← not_lt (a := idx.val), ← hlt_iff_rank qLo idx, ← hlt_iff_rank qHi idx]
    constructor
    · rintro ⟨hnlt, hlt⟩
      rcases hmem_raw idx with ⟨i, hiEq⟩
      refine ⟨i, hiEq, ?_⟩
      rw [hiEq, hcmp i lo (le_trans hlo hhi)] at hnlt
      rw [hiEq, hcmp i hi hhi] at hlt
      rcases hlt with hclt | ⟨hcEq, hilt⟩
      · exact False.elim (hnlt (Or.inl hclt))
      · refine ⟨hcEq, ?_, hilt⟩
        by_contra hlt_lo; push Not at hlt_lo
        exact hnlt (Or.inr ⟨hcEq, hlt_lo⟩)
    · rintro ⟨i, hiEq, hcEq, hlo_i, hhi_i⟩
      rw [hiEq, hcmp i lo (le_trans hlo hhi), hcmp i hi hhi]
      refine ⟨?_, Or.inr ⟨hcEq, hhi_i⟩⟩
      rintro (hclt | ⟨_, hlt_lo⟩)
      · rw [hcEq] at hclt; exact lt_irrefl _ hclt
      · omega
  have hA_inj : Function.Injective A := by
    have hnodup_raw : raw.Nodup := by
      refine (List.nodup_finRange n).map ?_
      intro i j heq
      have hlist := congrArg WVec.toList heq
      simp only [wvec3_toList, List.cons.injEq] at hlist
      have hval := congrArg Fin.val hlist.2.1
      rw [encodeNatWord_val (lt_trans i.isLt (by omega)),
        encodeNatWord_val (lt_trans j.isLt (by omega))] at hval
      exact Fin.ext hval
    have hnodup_s : sorted.Nodup := hperm_s.nodup_iff.mpr hnodup_raw
    intro i j heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup_s
    have hfin : (⟨i.val, by omega⟩ : Fin sorted.length) = ⟨j.val, by omega⟩ := hinj heq
    exact Fin.ext (congrArg (fun x : Fin sorted.length ↦ x.val) hfin)
  have hcov : ∀ i : Fin n, col i = c₀ → lo ≤ i.val → i.val < hi →
      ∃ idx : Fin n, rankLt A qLo ≤ idx.val ∧ idx.val < rankLt A qHi ∧
        A idx = wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val)
          (encodeNatWord w (perm i).val) := by
    intro i hc h1 h2
    have hmem : wvec3 (encodeNatWord w (col i).val) (encodeNatWord w i.val)
        (encodeNatWord w (perm i).val) ∈ sorted := by
      rw [hperm_s.mem_iff]; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨pos, hpos, heq⟩
    have hpos_n : pos < n := by omega
    refine ⟨⟨pos, hpos_n⟩, ?_, ?_, heq⟩
    · exact ((hslice ⟨pos, hpos_n⟩).mpr ⟨i, heq, hc, h1, h2⟩).1
    · exact ((hslice ⟨pos, hpos_n⟩).mpr ⟨i, heq, hc, h1, h2⟩).2
  have hcnt : rankLt A qHi - rankLt A qLo =
      (Finset.univ.filter fun i : Fin n ↦ col i = c₀ ∧ lo ≤ i.val ∧ i.val < hi).card := by
    have hcard_idx : (Finset.univ.filter fun idx : Fin n ↦
        rankLt A qLo ≤ idx.val ∧ idx.val < rankLt A qHi).card = rankLt A qHi - rankLt A qLo := by
      have hhi_le : rankLt A qHi ≤ n := rankLt_le_card A qHi
      refine (Finset.card_bij (fun idx _ ↦ idx.val)
        (fun idx hidx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hidx).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hhi_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩)).trans
        (Nat.card_Ico _ _)
    rw [← hcard_idx]
    refine Finset.card_bij
      (fun idx hidx ↦ ((hslice idx).mp (Finset.mem_filter.mp hidx).2).choose) ?_ ?_ ?_
    · intro idx hidx
      have hsp := ((hslice idx).mp (Finset.mem_filter.mp hidx).2).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.2⟩
    · intro idx₁ h₁ idx₂ h₂ heq
      have hsp₁ := ((hslice idx₁).mp (Finset.mem_filter.mp h₁).2).choose_spec
      have hsp₂ := ((hslice idx₂).mp (Finset.mem_filter.mp h₂).2).choose_spec
      exact hA_inj (hsp₁.1.trans (by rw [heq]; exact hsp₂.1.symm))
    · intro i hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      rcases hcov i hi'.1 hi'.2.1 hi'.2.2 with ⟨idx, h1, h2, hEq⟩
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, ?_⟩
      have hsp := ((hslice idx).mp ⟨h1, h2⟩).choose_spec
      have hlist := congrArg WVec.toList (hsp.1.symm.trans hEq)
      simp only [wvec3_toList, List.cons.injEq] at hlist
      have hv := congrArg Fin.val hlist.2.1
      rw [encodeNatWord_val (lt_trans (((hslice idx).mp ⟨h1, h2⟩).choose.isLt) (by omega)),
        encodeNatWord_val (lt_trans i.isLt (by omega))] at hv
      exact Fin.ext hv
  exact ⟨hrank_le, rankLt_le_card A qHi, hslice, hcov, hcnt⟩

/-- Correctness and space bound for `unitMongeBuildColorsProto`. -/
theorem unitMongeBuildColors_correct_and_space {h b w : ℕ}
    (hb : 0 < b) (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (h1 : 1 < 2 ^ w) (h2b_w : 2 * b < 2 ^ w) (h10b_w : 10 * b < 2 ^ w)
    (uP : Equiv.Perm (Fin (cs.prod * b)))
    (rC cC : Fin (cs.prod * b) → Fin h) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (uP r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (rC r).val) u ++
        distArray b (fun c ↦ encodeNatWord w (uP.symm c).val) u ++
        distArray b (fun c ↦ encodeNatWord w (cC c).val) u
    let rowArr := sortedColorVec w uP rC
    let colArr := sortedColorVec w uP.symm cC
    let R := 2 * colSortRounds cs.length + 19
    (∀ u : Fin m, (unitMongeBuildColorsProto b w cs hcs1).run init R u =
      packPair w ((distArray b rowArr u).flatMap WVec.toList)
        ((distArray b colArr u).flatMap WVec.toList)) ∧
    (unitMongeBuildColorsProto b w cs hcs1).RespectsSpace init R (28 * b + 1) := by
  intro hcs1 m init rowArr colArr R
  let Rsort := colSortRounds cs.length + 6
  let rowRaw : Fin (m * b) → WVec w 3 := fun r ↦
    wvec3 (encodeNatWord w (rC r).val) (encodeNatWord w r.val) (encodeNatWord w (uP r).val)
  let colRaw : Fin (m * b) → WVec w 3 := fun c ↦
    wvec3 (encodeNatWord w (cC c).val) (encodeNatWord w c.val) (encodeNatWord w (uP.symm c).val)
  have hrowArr_eq : rowArr = fun idx : Fin (m * b) ↦
      (((List.finRange m).flatMap (distArray b rowRaw)).mergeSort
        (fun x y ↦ decide (x ≤ y)))[idx.val]'(by
          rw [List.length_mergeSort, distArray_flatMap_eq hb le_rfl]; simp) := by
    have hflat : (List.finRange m).flatMap (distArray b rowRaw) =
        (List.finRange (m * b)).map rowRaw := by
      rw [distArray_flatMap_eq hb le_rfl, List.ofFn_eq_map]
    funext idx; simp only [rowArr, sortedColorVec, hflat]; rfl
  have hcolArr_eq : colArr = fun idx : Fin (m * b) ↦
      (((List.finRange m).flatMap (distArray b colRaw)).mergeSort
        (fun x y ↦ decide (x ≤ y)))[idx.val]'(by
          rw [List.length_mergeSort, distArray_flatMap_eq hb le_rfl]; simp) := by
    have hflat : (List.finRange m).flatMap (distArray b colRaw) =
        (List.finRange (m * b)).map colRaw := by
      rw [distArray_flatMap_eq hb le_rfl, List.ofFn_eq_map]
    funext idx; simp only [colArr, sortedColorVec, hflat]; rfl
  let prepRow : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let uPS := mem.take b; let rCS := (mem.drop b).take b
    let rowVecs := ((rCS.zip uPS).zipIdx).map fun p ↦
      wvec3 p.1.1 (encodeNatWord w (u.val * b + p.2)) p.1.2
    packPair w (rowVecs.flatMap WVec.toList) mem
  let sortRow := (sliceCompactSort b w cs hcs1).withSaved Rsort
  let prepCol : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (rowSortedW, orig) := unpackPair mem
    let uPinvS := (orig.drop (2 * b)).take b; let cCS := orig.drop (3 * b)
    let colVecs := ((cCS.zip uPinvS).zipIdx).map fun p ↦
      wvec3 p.1.1 (encodeNatWord w (u.val * b + p.2)) p.1.2
    packPair w (colVecs.flatMap WVec.toList) rowSortedW
  let sortCol := (sliceCompactSort b w cs hcs1).withSaved Rsort
  let swapOut : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (colSortedW, rowSortedW) := unpackPair mem
    packPair w rowSortedW colSortedW
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b rowRaw u).flatMap WVec.toList) (init u)
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b rowArr u).flatMap WVec.toList) (init u)
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b colRaw u).flatMap WVec.toList)
      ((distArray b rowArr u).flatMap WVec.toList)
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b colArr u).flatMap WVec.toList)
      ((distArray b rowArr u).flatMap WVec.toList)
  have hinit_len : ∀ u, (init u).length = 4 * b := fun u ↦ by
    dsimp only [init]
    rw [List.length_append, List.length_append, List.length_append, distArray_length_eq hb,
      distArray_length_eq hb, distArray_length_eq hb, distArray_length_eq hb]; ring
  have hp1_run : prepRow.run init 1 = st1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, st1]
    rw [List.append_assoc, List.append_assoc, List.take_left' (distArray_length_eq hb _ u),
      List.drop_left' (distArray_length_eq hb _ u), List.take_left' (distArray_length_eq hb _ u)]
    congr 2
    rw [zip_distArray_eq hb uP rC u, distArray_eq_map_finRange hb, zipIdx_map_finRange,
      List.map_map]
    exact List.map_congr_left fun off _ ↦ by simp only [Function.comp_apply, rowRaw, mulAddFin_val]
  have hp1_sp : prepRow.RespectsSpace init 1 (28 * b + 1) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by rw [hinit_len u]; omega)
      (fun u ↦ by
        have h' := congrFun hp1_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1]; rw [packPair_length, length_flatMap_wvec, distArray_length_eq hb,
          hinit_len u]; omega)
  have hsRow := sliceCompactSort_correct_and_space hb h1 h2b_w cs hcs (distArray b rowRaw)
    (fun u ↦ distArray_length_eq hb rowRaw u)
  have hsRowW := MPCProtocol.withSaved_run_and_space h1 h10b_w hsRow.2 (saved := init) (sS := 4 * b)
    (fun u ↦ le_of_eq (hinit_len u))
  have hp2_run : sortRow.run st1 (Rsort + 2) = st2 := by
    funext u; rw [hsRowW.1 u, hsRow.1 u]; dsimp only [st2]; rw [hrowArr_eq]
  have hp2_sp : sortRow.RespectsSpace st1 (Rsort + 2) (28 * b + 1) :=
    MPCProtocol.respectsSpace_mono hsRowW.2 (by omega)
  have hp3_run : prepCol.run st2 1 = st3 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st2, st3]
    rw [unpackPair_packPair (by rw [length_flatMap_wvec, distArray_length_eq hb]; omega)]
    dsimp only [init]
    have hdrop2 : (distArray b (fun r ↦ encodeNatWord w (uP r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (rC r).val) u ++
        distArray b (fun c ↦ encodeNatWord w (uP.symm c).val) u ++
        distArray b (fun c ↦ encodeNatWord w (cC c).val) u).drop (2 * b) =
        distArray b (fun c ↦ encodeNatWord w (uP.symm c).val) u ++
          distArray b (fun c ↦ encodeNatWord w (cC c).val) u := by
      rw [List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, distArray_length_eq hb,
        distArray_length_eq hb]; ring)
    have hdrop3 : (distArray b (fun r ↦ encodeNatWord w (uP r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (rC r).val) u ++
        distArray b (fun c ↦ encodeNatWord w (uP.symm c).val) u ++
        distArray b (fun c ↦ encodeNatWord w (cC c).val) u).drop (3 * b) =
        distArray b (fun c ↦ encodeNatWord w (cC c).val) u :=
      List.drop_left' (by rw [List.length_append, List.length_append, distArray_length_eq hb,
        distArray_length_eq hb, distArray_length_eq hb]; ring)
    rw [hdrop2, hdrop3, List.take_left' (distArray_length_eq hb _ u)]
    congr 2
    rw [zip_distArray_eq hb uP.symm cC u, distArray_eq_map_finRange hb, zipIdx_map_finRange,
      List.map_map]
    exact List.map_congr_left fun off _ ↦ by simp only [Function.comp_apply, colRaw, mulAddFin_val]
  have hp3_sp : prepCol.RespectsSpace st2 1 (28 * b + 1) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st2]; rw [packPair_length, length_flatMap_wvec,
        distArray_length_eq hb, hinit_len u]; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st3]; rw [packPair_length, length_flatMap_wvec, length_flatMap_wvec,
          distArray_length_eq hb, distArray_length_eq hb]; omega)
  have hsCol := sliceCompactSort_correct_and_space hb h1 h2b_w cs hcs (distArray b colRaw)
    (fun u ↦ distArray_length_eq hb colRaw u)
  have hsColW := MPCProtocol.withSaved_run_and_space h1 h10b_w hsCol.2
    (saved := fun u ↦ (distArray b rowArr u).flatMap WVec.toList) (sS := 3 * b)
    (fun u ↦ by rw [length_flatMap_wvec, distArray_length_eq hb])
  have hp4_run : sortCol.run st3 (Rsort + 2) = st4 := by
    funext u; rw [hsColW.1 u, hsCol.1 u]; dsimp only [st4]; rw [hcolArr_eq]
  have hp4_sp : sortCol.RespectsSpace st3 (Rsort + 2) (28 * b + 1) :=
    MPCProtocol.respectsSpace_mono hsColW.2 (by omega)
  have hp5_run : swapOut.run st4 1 = fun u ↦
      packPair w ((distArray b rowArr u).flatMap WVec.toList)
        ((distArray b colArr u).flatMap WVec.toList) := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [st4]
    rw [unpackPair_packPair (by rw [length_flatMap_wvec, distArray_length_eq hb]; omega)]
  have hp5_sp : swapOut.RespectsSpace st4 1 (28 * b + 1) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st4]; rw [packPair_length, length_flatMap_wvec, length_flatMap_wvec,
        distArray_length_eq hb, distArray_length_eq hb]; omega)
      (fun u ↦ by
        have h' := congrFun hp5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        rw [packPair_length, length_flatMap_wvec, length_flatMap_wvec, distArray_length_eq hb,
          distArray_length_eq hb]; omega)
  have hRsplit : R = 1 + ((Rsort + 2) + (1 + ((Rsort + 2) + 1))) := by dsimp only [R, Rsort]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; unfold unitMongeBuildColorsProto
    change (prepRow.seq 1 (sortRow.seq (Rsort + 2)
      (prepCol.seq 1 (sortCol.seq (Rsort + 2) swapOut)))).run init _ u = _
    rw [MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run, MPCProtocol.run_seq, hp3_run,
      MPCProtocol.run_seq, hp4_run, hp5_run]
  · rw [hRsplit]; unfold unitMongeBuildColorsProto
    change (prepRow.seq 1 (sortRow.seq (Rsort + 2)
      (prepCol.seq 1 (sortCol.seq (Rsort + 2) swapOut)))).RespectsSpace init _ _
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    refine MPCProtocol.respectsSpace_seq hp3_sp ?_; rw [hp3_run]
    refine MPCProtocol.respectsSpace_seq hp4_sp ?_; rw [hp4_run]
    exact hp5_sp

end SortedColorTables

section SubgridLoadBounds

/-- Every interesting point `(r, c)` inside subgrid `(I, J)` has its row `r` pierced by some
demarcation line `q` (`q + 1 < H`) with `rowColor σA r ∈ {q, q + 1}`. -/
theorem isInteresting_implies_rowPierced_color {H B : ℕ} (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) {G I J : ℕ} {r c : Fin (H * B)}
    (hin : InSubgrid G I J r c) (hint : IsInteresting hH hB σA σB r c) :
    ∃ q : Fin H, q.val + 1 < H ∧
      ((rowColor σA r).val = q.val ∨ (rowColor σA r).val = q.val + 1) ∧
      RowPiercedInSubgrid hH hB σA σB G q I J r := by
  rcases (isInteresting_iff hH hB σA σB r c).mp hint with ⟨hrow, hcol, hdiag⟩
  set a := blockOpt hH hB σA σB r.castSucc c.castSucc
  set d := blockOpt hH hB σA σB r.succ c.succ
  have had : a < d :=
    lt_of_le_of_ne (le_trans (le_of_eq hrow) (lemma_opt2 hH hB σA σB r.succ c)) hdiag
  have hle0 : blockDelta hB σA σB a d r.castSucc c.succ ≤ 0 := by
    rw [blockDelta_eq_sub, hcol]
    have := blockF_blockOpt_le hH hB σA σB r.castSucc c.succ d
    omega
  have hgt0 : 0 < blockDelta hB σA σB a d r.succ c.succ := by
    rw [blockDelta_eq_sub]
    have := blockF_blockOpt_lt_of_lt hH hB σA σB r.succ c.succ had
    dsimp only [d]; omega
  have hstep := blockDelta_row_step_eq hB σA σB had r c.succ
  have hcol_rng : a ≤ rowColor σA r ∧ rowColor σA r ≤ d := by
    by_contra hnot; push Not at hnot
    by_cases hlt : rowColor σA r < a
    · simp only [hlt, ↓reduceIte] at hstep; omega
    · have hge : a ≤ rowColor σA r := not_lt.mp hlt
      have hgt : d < rowColor σA r := hnot hge
      have hne1 : rowColor σA r ≠ a := ne_of_gt (lt_of_lt_of_le had (le_of_lt hgt))
      have hnotd : ¬ rowColor σA r < d := not_lt_of_gt hgt
      have hne2 : rowColor σA r ≠ d := ne_of_gt hgt
      simp only [hlt, hne1, hnotd, hne2, ↓reduceIte] at hstep; omega
  by_cases hlt_d : rowColor σA r < d
  · refine ⟨rowColor σA r, ?_, Or.inl rfl, ?_⟩
    · have h1 : (rowColor σA r).val < d.val := hlt_d
      have h2 := d.isLt; omega
    · exact (rowPiercedInSubgrid_def hH hB σA σB G _ I J r).mpr
        ⟨c, hin, (isPierced_iff hH hB σA σB _ r c).mpr ⟨hcol_rng.1, hlt_d⟩⟩
  · have heq_d : rowColor σA r = d := le_antisymm hcol_rng.2 (not_lt.mp hlt_d)
    have hd_pos : 0 < d.val := by have : a.val < d.val := had; omega
    let q : Fin H := ⟨d.val - 1, by have := d.isLt; omega⟩
    have hq_succ : q.val + 1 = d.val := by dsimp only [q]; omega
    refine ⟨q, by rw [hq_succ]; exact d.isLt, Or.inr (by rw [hq_succ, heq_d]), ?_⟩
    refine (rowPiercedInSubgrid_def hH hB σA σB G q I J r).mpr
      ⟨c, hin, (isPierced_iff hH hB σA σB q r c).mpr ⟨?_, ?_⟩⟩
    · change a.val ≤ q.val; have : a.val < d.val := had; dsimp only [q]; omega
    · change q.val < d.val; dsimp only [q]; omega

/-- The number of interesting points in subgrid `(I, J)` is bounded by the sum over active
demarcation lines `q` of pierced rows of color `q` or `q + 1` in `(I, J)`. -/
theorem card_interesting_inSubgrid_le {H B : ℕ} (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G I J : ℕ) :
    (Finset.univ.filter fun p : Fin (H * B) × Fin (H * B) ↦
      InSubgrid G I J p.1 p.2 ∧ IsInteresting hH hB σA σB p.1 p.2).card ≤
    ∑ q : Fin H, if q.val + 1 < H then
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card +
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val + 1 ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card
    else 0 := by
  let S_int := Finset.univ.filter fun p : Fin (H * B) × Fin (H * B) ↦
    InSubgrid G I J p.1 p.2 ∧ IsInteresting hH hB σA σB p.1 p.2
  let S_row := Finset.univ.filter fun r : Fin (H * B) ↦
    ∃ q : Fin H, q.val + 1 < H ∧
      ((rowColor σA r).val = q.val ∨ (rowColor σA r).val = q.val + 1) ∧
      RowPiercedInSubgrid hH hB σA σB G q I J r
  have h1 : S_int.card ≤ S_row.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [S_int, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, isInteresting_implies_rowPierced_color hH hB σA σB hp.1 hp.2⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S_int, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hc1 := (permBoxdot_eq_of_interesting_and_union hH hB σA σB p₁.1).1 p₁.2 hp₁.2
      have hc2 := (permBoxdot_eq_of_interesting_and_union hH hB σA σB p₂.1).1 p₂.2 hp₂.2
      exact Prod.ext heq (by rw [← hc1, ← hc2, heq])
  have h2 : S_row.card ≤ ∑ q ∈ (Finset.univ.filter fun q : Fin H ↦ q.val + 1 < H),
      ((Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q I J r) ∪
       (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val + 1 ∧ RowPiercedInSubgrid hH hB σA σB G q I J r)).card := by
    refine le_trans
      (Finset.card_le_card
        (t := (Finset.univ.filter fun q : Fin H ↦ q.val + 1 < H).biUnion
          fun q ↦ (Finset.univ.filter fun r : Fin (H * B) ↦
              (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q I J r) ∪
            (Finset.univ.filter fun r : Fin (H * B) ↦
              (rowColor σA r).val = q.val + 1 ∧ RowPiercedInSubgrid hH hB σA σB G q I J r)) ?_)
      Finset.card_biUnion_le
    intro r hr
    simp only [S_row, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨q, hq, hcol | hcol, hp⟩
    · exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol, hp⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol, hp⟩)⟩
  have h3 : ∑ q ∈ (Finset.univ.filter fun q : Fin H ↦ q.val + 1 < H),
      ((Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q I J r) ∪
       (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val + 1 ∧ RowPiercedInSubgrid hH hB σA σB G q I J r)).card ≤
      ∑ q : Fin H, if q.val + 1 < H then
        (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card +
        (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val + 1 ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card
      else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum fun q _ ↦ Finset.card_union_le _ _
  exact le_trans h1 (le_trans h2 h3)

/-- Total count of intersected `(q, I, J)` triples (`q + 1 < H`, `I, J < M`) is at most
`(H - 1) * (2 * M - 1)`. -/
theorem card_active_triples_le {H B : ℕ} (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G M : ℕ) :
    (Finset.univ.filter fun t : Fin H × Fin M × Fin M ↦
      t.1.val + 1 < H ∧ SubgridIntersected hH hB σA σB G t.1 t.2.1.val t.2.2.val).card ≤
    (H - 1) * (2 * M - 1) := by
  let Q := Finset.univ.filter fun q : Fin H ↦ q.val + 1 < H
  have hQcard : Q.card = H - 1 := by
    refine (Finset.card_bij (fun q _ ↦ q.val)
      (fun q hq ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hx; omega⟩,
        rfl⟩)).trans (Finset.card_range _)
  have hsub : (Finset.univ.filter fun t : Fin H × Fin M × Fin M ↦
      t.1.val + 1 < H ∧ SubgridIntersected hH hB σA σB G t.1 t.2.1.val t.2.2.val) ⊆
      Q.biUnion fun q ↦ (Finset.univ.filter fun p : Fin M × Fin M ↦
        SubgridIntersected hH hB σA σB G q p.1.val p.2.val).image fun p ↦ (q, p) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩,
      Finset.mem_image.mpr ⟨t.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩, rfl⟩⟩
  calc _ ≤ ∑ q ∈ Q, ((Finset.univ.filter fun p : Fin M × Fin M ↦
            SubgridIntersected hH hB σA σB G q p.1.val p.2.val).image fun p ↦ (q, p)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ q ∈ Q, (Finset.univ.filter fun p : Fin M × Fin M ↦
          SubgridIntersected hH hB σA σB G q p.1.val p.2.val).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ ≤ ∑ _q ∈ Q, (2 * M - 1) :=
        Finset.sum_le_sum fun q _ ↦ card_subgridIntersected_le hH hB σA σB G M q
    _ = (H - 1) * (2 * M - 1) := by simp [hQcard]

/-- Per-subgrid total non-invariant row+column count summed across all `q` (`q + 1 < H`) is at most
`4 * G` (each of the `G` rows and `G` columns in `(I, J)` has one color, matching at most two `q`s).
-/
theorem subgrid_point_weight_le {H B : ℕ} (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G I J : ℕ) :
    (∑ q : Fin H, if q.val + 1 < H then
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card +
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val + 1 ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card +
      (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val ∧ ColPiercedInSubgrid hH hB σA σB G q I J c).card +
      (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val + 1 ∧ ColPiercedInSubgrid hH hB σA σB G q I J c).card
    else 0) ≤ 4 * G := by
  have hrows_box : (Finset.univ.filter fun r : Fin (H * B) ↦
      I * G ≤ r.val ∧ r.val < (I + 1) * G).card ≤ G := by
    have hle : (Finset.univ.filter fun r : Fin (H * B) ↦
        I * G ≤ r.val ∧ r.val < (I + 1) * G).card ≤ (Finset.Ico (I * G) ((I + 1) * G)).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun r hr ↦ Finset.mem_coe.mpr (Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
    have hico : (Finset.Ico (I * G) ((I + 1) * G)).card = G := by
      rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
    omega
  have hcols_box : (Finset.univ.filter fun c : Fin (H * B) ↦
      J * G ≤ c.val ∧ c.val < (J + 1) * G).card ≤ G := by
    have hle : (Finset.univ.filter fun c : Fin (H * B) ↦
        J * G ≤ c.val ∧ c.val < (J + 1) * G).card ≤ (Finset.Ico (J * G) ((J + 1) * G)).card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun c hc ↦ Finset.mem_coe.mpr (Finset.mem_Ico.mpr (Finset.mem_filter.mp hc).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
    have hico : (Finset.Ico (J * G) ((J + 1) * G)).card = G := by
      rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
    omega
  -- Sum each of the 4 disjoint-by-color families separately
  have hsum_row : ∀ off : ℕ,
      (∑ q : Fin H, (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val + off ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card) ≤
      G := fun off ↦ by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin H))) fun q ↦
        Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val + off ∧ RowPiercedInSubgrid hH hB σA σB G q I J r := by
      intro q₁ _ q₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro r hr1 hr2
      have h1 := (Finset.mem_filter.mp hr1).2.1
      have h2 := (Finset.mem_filter.mp hr2).2.1
      exact hne (Fin.ext (by omega))
    rw [← Finset.card_biUnion hdisj]
    refine le_trans (Finset.card_le_card fun r hr ↦ ?_) hrows_box
    rcases Finset.mem_biUnion.mp hr with ⟨q, _, hq⟩
    have hp := (rowPiercedInSubgrid_iff hH hB σA σB G q I J r).mp (Finset.mem_filter.mp hq).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.1⟩
  have hsum_col : ∀ off : ℕ,
      (∑ q : Fin H, (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val + off ∧ ColPiercedInSubgrid hH hB σA σB G q I J c).card) ≤
      G := fun off ↦ by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin H))) fun q ↦
        Finset.univ.filter fun c : Fin (H * B) ↦
          (colColor σB c).val = q.val + off ∧ ColPiercedInSubgrid hH hB σA σB G q I J c := by
      intro q₁ _ q₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro c hc1 hc2
      have h1 := (Finset.mem_filter.mp hc1).2.1
      have h2 := (Finset.mem_filter.mp hc2).2.1
      exact hne (Fin.ext (by omega))
    rw [← Finset.card_biUnion hdisj]
    refine le_trans (Finset.card_le_card fun c hc ↦ ?_) hcols_box
    rcases Finset.mem_biUnion.mp hc with ⟨q, _, hq⟩
    have hp := (colPiercedInSubgrid_iff hH hB σA σB G q I J c).mp (Finset.mem_filter.mp hq).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, hp.2.1⟩
  have hr0 := hsum_row 0; simp only [Nat.add_zero] at hr0
  have hr1 := hsum_row 1
  have hc0 := hsum_col 0; simp only [Nat.add_zero] at hc0
  have hc1 := hsum_col 1
  have hle_all : (∑ q : Fin H, if q.val + 1 < H then
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card +
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val + 1 ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card +
      (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val ∧ ColPiercedInSubgrid hH hB σA σB G q I J c).card +
      (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val + 1 ∧ ColPiercedInSubgrid hH hB σA σB G q I J c).card
    else 0) ≤
    ∑ q : Fin H,
      ((Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card +
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val + 1 ∧ RowPiercedInSubgrid hH hB σA σB G q I J r).card +
      (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val ∧ ColPiercedInSubgrid hH hB σA σB G q I J c).card +
      (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val + 1 ∧ ColPiercedInSubgrid hH hB σA σB G q I J c).card) :=
    Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
  simp only [Finset.sum_add_distrib] at hle_all
  omega

/-- Global sum of all 4 non-invariant point counts across all active `(q, I, J)` triples is at most
`4 * (4 * (H * B) + 2 * (H - 1) * (2 * M - 1))` by `total_added_points_le`. -/
theorem sum_all_subgrid_points_le {H B : ℕ} (hH : 0 < H) (hB : 0 < B)
    (σA σB : Equiv.Perm (Fin (H * B))) (G M : ℕ) :
    (∑ p : Fin M × Fin M, ∑ q : Fin H, if q.val + 1 < H then
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r).card +
      (Finset.univ.filter fun r : Fin (H * B) ↦
        (rowColor σA r).val = q.val + 1 ∧
          RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r).card +
      (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val ∧ ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c).card +
      (Finset.univ.filter fun c : Fin (H * B) ↦
        (colColor σB c).val = q.val + 1 ∧
          ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c).card
    else 0) ≤ 4 * (4 * (H * B) + 2 * (H - 1) * (2 * M - 1)) := by
  let S_add := Finset.univ.filter fun x : Fin (H * B) × (Fin M × Fin M) ↦
    PointAddedToSubgrid hH hB σA σB G x.1 x.2.1.val x.2.2.val
  have htot := total_added_points_le hH hB σA σB G M
  have hrow_one : ∀ (off : ℕ), (off = 0 ∨ off = 1) →
      (∑ p : Fin M × Fin M, ∑ q : Fin H, if q.val + 1 < H then
        (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val + off ∧
            RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r).card
      else 0) ≤ S_add.card := by
    intro off hoff
    have hperP : ∀ p : Fin M × Fin M,
        (∑ q : Fin H, if q.val + 1 < H then
          (Finset.univ.filter fun r : Fin (H * B) ↦
            (rowColor σA r).val = q.val + off ∧
              RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r).card
        else 0) ≤
        (Finset.univ.filter fun r : Fin (H * B) ↦
          PointAddedToSubgrid hH hB σA σB G r p.1.val p.2.val).card := by
      intro p
      rw [← Finset.sum_filter]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter fun q : Fin H ↦ q.val + 1 < H))
          fun q ↦ Finset.univ.filter fun r : Fin (H * B) ↦
            (rowColor σA r).val = q.val + off ∧
              RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r := by
        intro q₁ _ q₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro r hr1 hr2
        have h1 := (Finset.mem_filter.mp hr1).2.1
        have h2 := (Finset.mem_filter.mp hr2).2.1
        exact hne (Fin.ext (by omega))
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun r hr ↦ ?_
      rcases Finset.mem_biUnion.mp hr with ⟨q, hq, hqr⟩
      have hq' := (Finset.mem_filter.mp hq).2
      have hqr' := (Finset.mem_filter.mp hqr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (pointAddedToSubgrid_iff hH hB σA σB G r p.1.val p.2.val).mpr ⟨q, hq', ?_, Or.inl hqr'.2⟩⟩
      rcases hoff with rfl | rfl
      · exact Or.inl (by omega)
      · exact Or.inr hqr'.1
    have hsum_add : (∑ p : Fin M × Fin M, (Finset.univ.filter fun r : Fin (H * B) ↦
        PointAddedToSubgrid hH hB σA σB G r p.1.val p.2.val).card) = S_add.card := by
      have hbi : S_add = Finset.univ.biUnion fun p : Fin M × Fin M ↦
          (Finset.univ.filter fun r : Fin (H * B) ↦
            PointAddedToSubgrid hH hB σA σB G r p.1.val p.2.val).image fun r ↦ (r, p) := by
        ext ⟨r, p⟩
        simp only [S_add, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h ↦ ⟨p, r, h, rfl, rfl⟩, fun ⟨p', r', h, hr', hp'⟩ ↦ by subst hr' hp'; exact h⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        exact (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).symm
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).2.symm
    exact le_trans (Finset.sum_le_sum fun p _ ↦ hperP p) (le_of_eq hsum_add)
  have hcol_one : ∀ (off : ℕ), (off = 0 ∨ off = 1) →
      (∑ p : Fin M × Fin M, ∑ q : Fin H, if q.val + 1 < H then
        (Finset.univ.filter fun c : Fin (H * B) ↦
          (colColor σB c).val = q.val + off ∧
            ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c).card
      else 0) ≤ S_add.card := by
    intro off hoff
    have hperP : ∀ p : Fin M × Fin M,
        (∑ q : Fin H, if q.val + 1 < H then
          (Finset.univ.filter fun c : Fin (H * B) ↦
            (colColor σB c).val = q.val + off ∧
              ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c).card
        else 0) ≤
        (Finset.univ.filter fun r : Fin (H * B) ↦
          PointAddedToSubgrid hH hB σA σB G r p.1.val p.2.val).card := by
      intro p
      rw [← Finset.sum_filter]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter fun q : Fin H ↦ q.val + 1 < H))
          fun q ↦ Finset.univ.filter fun c : Fin (H * B) ↦
            (colColor σB c).val = q.val + off ∧
              ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c := by
        intro q₁ _ q₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro c hc1 hc2
        have h1 := (Finset.mem_filter.mp hc1).2.1
        have h2 := (Finset.mem_filter.mp hc2).2.1
        exact hne (Fin.ext (by omega))
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card_of_injOn (unionPerm hB σA σB).symm ?_
        (fun _ _ _ _ h ↦ (unionPerm hB σA σB).symm.injective h)
      intro c hc
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hc) with ⟨q, hq, hqc⟩
      have hq' := (Finset.mem_filter.mp hq).2
      have hqc' := (Finset.mem_filter.mp hqc).2
      have hcol_eq : rowColor σA ((unionPerm hB σA σB).symm c) = colColor σB c := by
        have := colColor_unionPerm hB σA σB ((unionPerm hB σA σB).symm c)
        rw [Equiv.apply_symm_apply] at this; exact this.symm
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (pointAddedToSubgrid_iff hH hB σA σB G _ p.1.val p.2.val).mpr ⟨q, hq', ?_, Or.inr ?_⟩⟩)
      · rw [hcol_eq]
        rcases hoff with rfl | rfl
        · exact Or.inl (by omega)
        · exact Or.inr hqc'.1
      · rw [Equiv.apply_symm_apply]; exact hqc'.2
    have hsum_add : (∑ p : Fin M × Fin M, (Finset.univ.filter fun r : Fin (H * B) ↦
        PointAddedToSubgrid hH hB σA σB G r p.1.val p.2.val).card) = S_add.card := by
      have hbi : S_add = Finset.univ.biUnion fun p : Fin M × Fin M ↦
          (Finset.univ.filter fun r : Fin (H * B) ↦
            PointAddedToSubgrid hH hB σA σB G r p.1.val p.2.val).image fun r ↦ (r, p) := by
        ext ⟨r, p⟩
        simp only [S_add, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h ↦ ⟨p, r, h, rfl, rfl⟩, fun ⟨p', r', h, hr', hp'⟩ ↦ by subst hr' hp'; exact h⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        exact (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).symm
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).2.symm
    exact le_trans (Finset.sum_le_sum fun p _ ↦ hperP p) (le_of_eq hsum_add)
  have hr0 := hrow_one 0 (Or.inl rfl); simp only [Nat.add_zero] at hr0
  have hr1 := hrow_one 1 (Or.inr rfl)
  have hc0 := hcol_one 0 (Or.inl rfl); simp only [Nat.add_zero] at hc0
  have hc1 := hcol_one 1 (Or.inr rfl)
  have hsplit : ∀ p : Fin M × Fin M,
      (∑ q : Fin H, if q.val + 1 < H then
        (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val ∧
            RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r).card +
        (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val + 1 ∧
            RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r).card +
        (Finset.univ.filter fun c : Fin (H * B) ↦
          (colColor σB c).val = q.val ∧
            ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c).card +
        (Finset.univ.filter fun c : Fin (H * B) ↦
          (colColor σB c).val = q.val + 1 ∧
            ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c).card
      else 0) =
      (∑ q : Fin H, if q.val + 1 < H then
        (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val ∧ RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r).card
      else 0) +
      (∑ q : Fin H, if q.val + 1 < H then
        (Finset.univ.filter fun r : Fin (H * B) ↦
          (rowColor σA r).val = q.val + 1 ∧
            RowPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val r).card
      else 0) +
      (∑ q : Fin H, if q.val + 1 < H then
        (Finset.univ.filter fun c : Fin (H * B) ↦
          (colColor σB c).val = q.val ∧ ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c).card
      else 0) +
      (∑ q : Fin H, if q.val + 1 < H then
        (Finset.univ.filter fun c : Fin (H * B) ↦
          (colColor σB c).val = q.val + 1 ∧
            ColPiercedInSubgrid hH hB σA σB G q p.1.val p.2.val c).card
      else 0) := fun p ↦ by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  dsimp only [S_add] at htot hr0 hr1 hc0 hc1
  omega

end SubgridLoadBounds

end Papers.arxiv_2404_13486
