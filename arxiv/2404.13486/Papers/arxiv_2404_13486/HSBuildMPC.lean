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

public import Papers.arxiv_2404_13486.HSGridMPC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Hunt–Szymanski Prefix Compaction and Complete Distributed Reduction Protocol

This module implements `hsCompactProto` (exclusive prefix scan via `fwPrefixScanExclNat`,
compaction scatter to `hsPad w A B` and `matchPrefixCount A B`, and broadcast of
`matchPrefixCount A B n` via `fwBroadcastTotalProto`) and composes it with `hsGridBitProto`
into the complete `O_δ(1)`-round distributed Hunt–Szymanski reduction `hsBuildProto`
(`\label{cor:main_lcs}`, `\label{cor:main_semilocal_lcs}`, `main.tex:238-241, 252-255`).

## Main definitions

- `hsCompactRounds`, `hsCompactSpace`, `hsCompactProto`: compaction and prefix-table protocol.
- `hsBuildRounds`, `hsBuildSpace`, `hsBuildProto`: complete `O_δ(1)`-round reduction protocol.

## Main results

- `hsCompact_correct_and_space`: exact correctness and local space bound for `hsCompactProto`.
- `hsBuild_correct_and_space`: exact correctness and local space bound for `hsBuildProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section HSCompactAndBuild

/-- Exact round count of `hsCompactProto` at tree depth `L`. -/
@[expose] def hsCompactRounds (L : ℕ) : ℕ :=
  6 * L + 20

/-- Equational formula for `hsCompactRounds`. -/
theorem hsCompactRounds_eq (L : ℕ) : hsCompactRounds L = 6 * L + 20 := by rfl

/-- Exact local per-machine space bound of `hsCompactProto`. -/
@[expose] def hsCompactSpace (B L b : ℕ) : ℕ :=
  32 * ((L + 1) * B + 1) + 128 * b + 64

/-- `(6 * L + 20)`-round deterministic MPC protocol compacting `distArray b (hsMatchBit A B)` into
`packPair w (distArray b (hsPad w A B)) (packPair w [matchPrefixCount A B n]
(distArray b (matchPrefixCount A B)))`. -/
def hsCompactProto (n m b B L w : ℕ) (hm_pos : 0 < m) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let h6 : MPCProtocol m (Fin (2 ^ w)) := fwPrefixScanExclNat m B L w
  let h7 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 3) fun u mem ↦
    let pairs := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    pairs.zipIdx.flatMap fun p ↦
      let idx := u.val * b + p.2
      let bit := (p.1.toList.getD 0 z).val
      let rk := (p.1.toList.getD 1 z).val
      let m0 : List (Fin m × WVec w 3) :=
        if h : bit = 1 ∧ rk / b < m then
          [(⟨rk / b, h.2⟩, wvec3 (encodeNatWord w 0) (encodeNatWord w (rk % b))
            (encodeNatWord w (n - 1 - idx % n + 1)))]
        else []
      let m1 : List (Fin m × WVec w 3) :=
        if h : 0 < n ∧ idx % n = 0 ∧ (idx / n) / b < m then
          [(⟨(idx / n) / b, h.2.2⟩, wvec3 (encodeNatWord w 1) (encodeNatWord w ((idx / n) % b))
            (encodeNatWord w rk))]
        else []
      let m2 : List (Fin m × WVec w 3) :=
        if h : 0 < n ∧ idx + 1 = n ^ 2 ∧ n / b < m then
          [(⟨n / b, h.2.2⟩, wvec3 (encodeNatWord w 1) (encodeNatWord w (n % b))
            (encodeNatWord w (rk + bit)))]
        else []
      let m3 : List (Fin m × WVec w 3) :=
        if 0 < n ∧ idx + 1 = n ^ 2 then
          [(⟨0, hm_pos⟩, wvec3 (encodeNatWord w 2) (encodeNatWord w 0)
            (encodeNatWord w (rk + bit)))]
        else []
      m0 ++ m1 ++ m2 ++ m3
  let h8 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let msgs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let hsW := (List.finRange (min b (n ^ 2 - u.val * b))).map fun off ↦
      match msgs.find? fun v ↦
          decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = off.val) with
      | some v => v.toList.getD 2 z
      | none => z
    let prefW := (List.finRange (min b ((n + 1) - u.val * b))).map fun off ↦
      if n = 0 then z
      else match msgs.find? fun v ↦
          decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = off.val) with
      | some v => v.toList.getD 2 z
      | none => z
    let mW :=
      if u.val = 0 then
        [match msgs.find? fun v ↦ decide ((v.toList.getD 0 z).val = 2) with
          | some v => v.toList.getD 2 z
          | none => z]
      else [z]
    packPair w mW (packPair w hsW prefW)
  let h9 : MPCProtocol m (Fin (2 ^ w)) :=
    (fwBroadcastTotalProto m B L w hm_pos).withSaved (4 * L + 11)
  let h10 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (mBcast, rest) := unpackPair mem
    let (hsW, prefW) := unpackPair rest
    packPair w hsW (packPair w mBcast prefW)
  h6.seq (2 * L + 4) (h7.seq 1 (h8.seq 1 (h9.seq (4 * L + 13) h10)))

private lemma list_sum_map_le_const_hs {α : Type} (l : List α) (f : α → ℕ) (c : ℕ)
    (hf : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    nlinarith

/-- Exact correctness and local space bound for `hsCompactProto`. -/
theorem hsCompact_correct_and_space {n m b B L w : ℕ}
    (hm_pos : 0 < m) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L)
    (hn2 : n ^ 2 ≤ m * b) (hn1 : n + 1 ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : hsCompactSpace B L b < 2 ^ w) (hn2_w : n ^ 2 + 2 < 2 ^ w)
    (A Bseq : Fin n → Fin (2 ^ w)) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun idx : Fin (n ^ 2) ↦ encodeNatWord w (hsMatchBit A Bseq idx)) u
    let Q := hsCompactProto n m b B L w hm_pos
    let R := hsCompactRounds L
    let S := hsCompactSpace B L b
    (∀ u : Fin m, Q.run init R u =
      packPair w (distArray b (hsPad w A Bseq) u)
        (packPair w [encodeNatWord w (matchPrefixCount A Bseq n)]
          (distArray b
            (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A Bseq k.val)) u))) ∧
    Q.RespectsSpace init R S := by
  intro init Q R S
  let z := encodeNatWord w 0
  have h1 : 1 < 2 ^ w := by omega
  have h0_w : 0 < 2 ^ w := by omega
  have hb_w : b < 2 ^ w := by dsimp only [hsCompactSpace] at hS_w; omega
  have hdiv_sq : ∀ idx : Fin (n ^ 2), idx.val / b < m := fun idx ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le idx.isLt hn2)
  have hdiv_n1 : ∀ k : Fin (n + 1), k.val / b < m := fun k ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le k.isLt hn1)
  let h6p : MPCProtocol m (Fin (2 ^ w)) := fwPrefixScanExclNat m B L w
  let emit7 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 3) := fun u mem ↦
    let pairs := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    pairs.zipIdx.flatMap fun p ↦
      let idx := u.val * b + p.2
      let bit := (p.1.toList.getD 0 z).val
      let rk := (p.1.toList.getD 1 z).val
      let m0 : List (Fin m × WVec w 3) :=
        if h : bit = 1 ∧ rk / b < m then
          [(⟨rk / b, h.2⟩, wvec3 (encodeNatWord w 0) (encodeNatWord w (rk % b))
            (encodeNatWord w (n - 1 - idx % n + 1)))]
        else []
      let m1 : List (Fin m × WVec w 3) :=
        if h : 0 < n ∧ idx % n = 0 ∧ (idx / n) / b < m then
          [(⟨(idx / n) / b, h.2.2⟩, wvec3 (encodeNatWord w 1) (encodeNatWord w ((idx / n) % b))
            (encodeNatWord w rk))]
        else []
      let m2 : List (Fin m × WVec w 3) :=
        if h : 0 < n ∧ idx + 1 = n ^ 2 ∧ n / b < m then
          [(⟨n / b, h.2.2⟩, wvec3 (encodeNatWord w 1) (encodeNatWord w (n % b))
            (encodeNatWord w (rk + bit)))]
        else []
      let m3 : List (Fin m × WVec w 3) :=
        if 0 < n ∧ idx + 1 = n ^ 2 then
          [(⟨0, hm_pos⟩, wvec3 (encodeNatWord w 2) (encodeNatWord w 0)
            (encodeNatWord w (rk + bit)))]
        else []
      m0 ++ m1 ++ m2 ++ m3
  let h7p := routeWVecMap emit7
  let h8p : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let msgs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let hsW := (List.finRange (min b (n ^ 2 - u.val * b))).map fun off ↦
      match msgs.find? fun v ↦
          decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = off.val) with
      | some v => v.toList.getD 2 z
      | none => z
    let prefW := (List.finRange (min b ((n + 1) - u.val * b))).map fun off ↦
      if n = 0 then z
      else match msgs.find? fun v ↦
          decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = off.val) with
      | some v => v.toList.getD 2 z
      | none => z
    let mW :=
      if u.val = 0 then
        [match msgs.find? fun v ↦ decide ((v.toList.getD 0 z).val = 2) with
          | some v => v.toList.getD 2 z
          | none => z]
      else [z]
    packPair w mW (packPair w hsW prefW)
  let h9p : MPCProtocol m (Fin (2 ^ w)) :=
    (fwBroadcastTotalProto m B L w hm_pos).withSaved (4 * L + 11)
  let h10p : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (mBcast, rest) := unpackPair mem
    let (hsW, prefW) := unpackPair rest
    packPair w hsW (packPair w mBcast prefW)
  -- Stage 6 (`h6p`): exclusive prefix scan of `hsMatchBit A Bseq`.
  have hbit_sum : ((List.finRange m).flatMap (distArray b (hsMatchBit A Bseq))).sum < 2 ^ w := by
    rw [distArray_flatMap_eq hb hn2]
    have hle : (List.ofFn (hsMatchBit A Bseq)).sum ≤ n ^ 2 := by
      have h1' : (List.ofFn (hsMatchBit A Bseq)).sum ≤
          ((List.finRange (n ^ 2)).map fun _ ↦ 1).sum := by
        rw [List.ofFn_eq_map]
        have haux : ∀ l : List (Fin (n ^ 2)),
            (l.map (hsMatchBit A Bseq)).sum ≤ (l.map fun _ ↦ 1).sum := fun l ↦ by
          induction l with | nil => simp | cons a t ih =>
            simp only [List.map_cons, List.sum_cons]
            rcases hsMatchBit_zero_or_one A Bseq a with h0' | h1' <;> omega
        exact haux (List.finRange (n ^ 2))
      simpa using h1'
    omega
  have hscan := fwPrefixScanExclNat_correct_and_space hB hL hmL h2 hL_w hB_w
    (distArray b (hsMatchBit A Bseq)) (distArray_length_le hb _) hbit_sum
  let scanPairF : Fin (n ^ 2) → WVec w 2 := fun idx ↦
    wvec2 (encodeNatWord w (hsMatchBit A Bseq idx))
      (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val))
  let st6 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b scanPairF u).flatMap WVec.toList
  have hinit_eq : init = fun u ↦ (distArray b (hsMatchBit A Bseq) u).map (encodeNatWord w) :=
    funext fun u ↦ by
      dsimp only [init]
      refine List.ext_getElem (by rw [List.length_map, distArray_length_min hb,
        distArray_length_min hb]) fun i h1' h2' ↦ ?_
      simp [distArray_eq_drop_take hb]
  have hh6_run : h6p.run init (2 * L + 4) = st6 := funext fun u ↦ by
    rw [hinit_eq, hscan.1 u, distArray_scanExclNat_eq hb hn2 (hsMatchBit A Bseq) u]
    dsimp only [st6]; rw [List.flatMap_map]
    have hda : distArray b scanPairF u =
        (List.finRange (min b (n ^ 2 - u.val * b))).map fun off ↦
          scanPairF ⟨u.val * b + off.val, by have := off.isLt; omega⟩ := by
      refine List.ext_getElem (by rw [List.length_map, List.length_finRange,
        distArray_length_min hb]) fun i h1' h2' ↦ ?_
      simp [distArray_eq_drop_take hb]
    rw [hda, List.flatMap_map]
    refine List.flatMap_congr fun off _ ↦ ?_
    simp [scanPairF, wvec2_toList]
  have hh6_sp : h6p.RespectsSpace init (2 * L + 4) S := by
    rw [hinit_eq]
    exact MPCProtocol.respectsSpace_mono hscan.2 (by dsimp only [S, hsCompactSpace]; omega)
  -- Stage 7 (`h7p`) & Stage 8 (`h8p`)
  have hgp_le : ∀ k ≤ n ^ 2, globPref (hsMatchBit A Bseq) k ≤ n ^ 2 := fun k hk ↦ by
    have h1' := list_filterMap_bit_length (hsMatchBit A Bseq) (hsMatchBit_zero_or_one A Bseq)
      (fun _ : Fin (n ^ 2) ↦ (0 : ℕ)) k hk
    rw [← h1']
    exact le_trans (List.length_filterMap_le _ _)
      (by rw [List.length_take, List.length_finRange]; omega)
  have hgp_lt_w : ∀ k ≤ n ^ 2, globPref (hsMatchBit A Bseq) k < 2 ^ w := fun k hk ↦
    lt_of_le_of_lt (hgp_le k hk) (by omega)
  let msg7Of : Fin (n ^ 2) → List (Fin m × WVec w 3) := fun idx ↦
    let bit := hsMatchBit A Bseq idx
    let rk := globPref (hsMatchBit A Bseq) idx.val
    (if h : bit = 1 then
      [(⟨rk / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le
          (by
            have hlt := (list_filterMap_bit_getElem (hsMatchBit A Bseq)
              (hsMatchBit_zero_or_one A Bseq) (fun y : Fin (n ^ 2) ↦ n - 1 - y.val % n)
              idx h).1
            rw [hsGrid_all_filterMap_eq] at hlt
            exact lt_of_lt_of_le hlt (huntSzymanskiSeq_length_le_sq A Bseq)) hn2)⟩,
        wvec3 (encodeNatWord w 0) (encodeNatWord w (rk % b))
          (encodeNatWord w (n - 1 - idx.val % n + 1)))]
    else []) ++
    (if h : 0 < n ∧ idx.val % n = 0 then
      [(⟨(idx.val / n) / b, hdiv_n1 ⟨idx.val / n,
          lt_trans (Nat.div_lt_of_lt_mul (by rw [← sq]; exact idx.isLt)) (Nat.lt_succ_self n)⟩⟩,
        wvec3 (encodeNatWord w 1) (encodeNatWord w ((idx.val / n) % b)) (encodeNatWord w rk))]
    else []) ++
    (if h : 0 < n ∧ idx.val + 1 = n ^ 2 then
      [(⟨n / b, hdiv_n1 ⟨n, Nat.lt_succ_self n⟩⟩,
        wvec3 (encodeNatWord w 1) (encodeNatWord w (n % b)) (encodeNatWord w (rk + bit)))]
    else []) ++
    (if 0 < n ∧ idx.val + 1 = n ^ 2 then
      [(⟨0, hm_pos⟩, wvec3 (encodeNatWord w 2) (encodeNatWord w 0) (encodeNatWord w (rk + bit)))]
    else [])
  have hemit7 : ∀ u : Fin m, emit7 u (st6 u) = (distArray b msg7Of u).flatMap id := fun u ↦ by
    have hfl_fm : ∀ {α β γ : Type} (l : List α) (p : α → Option β) (g : β → List γ),
        (l.filterMap p).flatMap g = l.flatMap fun x ↦ match p x with | some a => g a | none => [] :=
      fun l p g ↦ by
        induction l with | nil => simp | cons x t ih =>
          rw [List.filterMap_cons, List.flatMap_cons]; cases p x <;> simp [ih]
    dsimp only [emit7, st6]
    rw [decodeStream_wvec (by decide), distArray_zipIdx hb, distArray_eq_filterMap, hfl_fm, hfl_fm]
    refine List.flatMap_congr fun idx _ ↦ ?_
    by_cases hdiv : idx.val / b = u.val
    · have hidx : u.val * b + idx.val % b = idx.val := by
        rw [← hdiv]; exact Nat.div_add_mod' idx.val b
      have hbit_w : hsMatchBit A Bseq idx < 2 ^ w := by
        rcases hsMatchBit_zero_or_one A Bseq idx with h0' | h1' <;> omega
      have hrk_w : globPref (hsMatchBit A Bseq) idx.val < 2 ^ w := hgp_lt_w _ (le_of_lt idx.isLt)
      simp only [hdiv, ↓reduceIte, hidx, scanPairF, wvec2_getD_0, wvec2_getD_1,
        encodeNatWord_val hbit_w, encodeNatWord_val hrk_w, id_eq, msg7Of]
      congr 1
      · congr 1
        · congr 1
          · by_cases hb1 : hsMatchBit A Bseq idx = 1
            · have hrk_lt_sq : globPref (hsMatchBit A Bseq) idx.val < n ^ 2 := by
                have hlt := (list_filterMap_bit_getElem (hsMatchBit A Bseq)
                  (hsMatchBit_zero_or_one A Bseq) (fun y : Fin (n ^ 2) ↦ n - 1 - y.val % n)
                  idx hb1).1
                rw [hsGrid_all_filterMap_eq] at hlt
                exact lt_of_lt_of_le hlt (huntSzymanskiSeq_length_le_sq A Bseq)
              have hrk_div : globPref (hsMatchBit A Bseq) idx.val / b < m := hdiv_sq ⟨_, hrk_lt_sq⟩
              simp only [hb1, hrk_div, and_self, ↓reduceDIte]
            · simp only [hb1, false_and, ↓reduceDIte]
          · by_cases hm0 : 0 < n ∧ idx.val % n = 0
            · have hd : (idx.val / n) / b < m := hdiv_n1 ⟨idx.val / n,
                lt_trans (Nat.div_lt_of_lt_mul (by rw [← sq]; exact idx.isLt)) (Nat.lt_succ_self n)⟩
              have hc : 0 < n ∧ idx.val % n = 0 ∧ (idx.val / n) / b < m := ⟨hm0.1, hm0.2, hd⟩
              simp only [hm0, and_self, hc, ↓reduceDIte]
            · have hnot : ¬ (0 < n ∧ idx.val % n = 0 ∧ (idx.val / n) / b < m) :=
                fun h ↦ hm0 ⟨h.1, h.2.1⟩
              simp only [hm0, hnot, ↓reduceDIte]
        · by_cases hlast : 0 < n ∧ idx.val + 1 = n ^ 2
          · have hd : n / b < m := hdiv_n1 ⟨n, Nat.lt_succ_self n⟩
            have hc : 0 < n ∧ idx.val + 1 = n ^ 2 ∧ n / b < m := ⟨hlast.1, hlast.2, hd⟩
            simp only [hlast, and_self, hc, ↓reduceDIte]
          · have hnot : ¬ (0 < n ∧ idx.val + 1 = n ^ 2 ∧ n / b < m) :=
              fun h ↦ hlast ⟨h.1, h.2.1⟩
            simp only [hlast, hnot, ↓reduceDIte]
    · simp [hdiv]
  have hemit7_len : ∀ u : Fin m, (emit7 u (st6 u)).length ≤ 4 * b := fun u ↦ by
    rw [hemit7 u, List.length_flatMap]
    have hle := list_sum_map_le_const_hs (distArray b msg7Of u) (fun x ↦ (id x).length) 4
      fun x hx ↦ by
        rw [distArray_eq_filterMap, List.mem_filterMap] at hx
        rcases hx with ⟨idx, _, hEq⟩
        split_ifs at hEq
        rw [← Option.some.inj hEq]
        dsimp only [id, msg7Of]
        simp only [List.length_append]
        refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (show _ ≤ 1 by split_ifs <;> simp) (show _ ≤ 1 by split_ifs <;> simp))
          (show _ ≤ 1 by split_ifs <;> simp)) (show _ ≤ 1 by split_ifs <;> simp)) (by decide)
    have := distArray_length_le hb msg7Of u; nlinarith
  let recv7 : Fin m → List (WVec w 3) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit7 u (st6 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  have hrecv7_eq : ∀ v : Fin m,
      recv7 v = (List.finRange (n ^ 2)).flatMap fun idx ↦
        (msg7Of idx).filterMap fun p ↦ if p.1 = v then some p.2 else none := fun v ↦ by
    dsimp only [recv7]; simp_rw [hemit7]
    rw [← List.filterMap_flatMap, ← List.flatMap_assoc, distArray_flatMap_eq hb hn2,
      List.ofFn_eq_map, List.flatMap_map, List.filterMap_flatMap]
    rfl
  have hrecv7_mem : ∀ (v : Fin m) (q : WVec w 3), q ∈ recv7 v ↔
      (∃ idx : Fin (n ^ 2), hsMatchBit A Bseq idx = 1 ∧
        globPref (hsMatchBit A Bseq) idx.val / b = v.val ∧
        q = wvec3 (encodeNatWord w 0) (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val % b))
          (encodeNatWord w (n - 1 - idx.val % n + 1))) ∨
      (∃ idx : Fin (n ^ 2), 0 < n ∧ idx.val % n = 0 ∧ (idx.val / n) / b = v.val ∧
        q = wvec3 (encodeNatWord w 1) (encodeNatWord w ((idx.val / n) % b))
          (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val))) ∨
      (∃ idx : Fin (n ^ 2), 0 < n ∧ idx.val + 1 = n ^ 2 ∧ n / b = v.val ∧
        q = wvec3 (encodeNatWord w 1) (encodeNatWord w (n % b))
          (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val + hsMatchBit A Bseq idx))) ∨
      (∃ idx : Fin (n ^ 2), 0 < n ∧ idx.val + 1 = n ^ 2 ∧ v.val = 0 ∧
        q = wvec3 (encodeNatWord w 2) (encodeNatWord w 0)
          (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val + hsMatchBit A Bseq idx))) := by
    intro v q
    rw [hrecv7_eq v, List.mem_flatMap]
    constructor
    · rintro ⟨idx, _, hq⟩
      rw [List.mem_filterMap] at hq
      rcases hq with ⟨p, hp, hpv⟩
      split_ifs at hpv with hEq
      have hqv := Option.some.inj hpv; subst hqv
      dsimp only [msg7Of] at hp
      simp only [List.mem_append] at hp
      rcases hp with ((hm0 | hm1) | hm2) | hm3
      · split_ifs at hm0 with hb1 <;> [skip; cases hm0]
        rw [List.mem_singleton] at hm0; subst hm0
        exact Or.inl ⟨idx, hb1, congrArg Fin.val hEq, rfl⟩
      · split_ifs at hm1 with hmod0 <;> [skip; cases hm1]
        rw [List.mem_singleton] at hm1; subst hm1
        exact Or.inr (Or.inl ⟨idx, hmod0.1, hmod0.2, congrArg Fin.val hEq, rfl⟩)
      · split_ifs at hm2 with hlast <;> [skip; cases hm2]
        rw [List.mem_singleton] at hm2; subst hm2
        exact Or.inr (Or.inr (Or.inl ⟨idx, hlast.1, hlast.2, congrArg Fin.val hEq, rfl⟩))
      · split_ifs at hm3 with hlast <;> [skip; cases hm3]
        rw [List.mem_singleton] at hm3; subst hm3
        exact Or.inr (Or.inr (Or.inr ⟨idx, hlast.1, hlast.2, (congrArg Fin.val hEq).symm, rfl⟩))
    · rintro (⟨idx, hb1, hdiv, rfl⟩ | ⟨idx, hn0, hmod0, hdiv, rfl⟩ |
        ⟨idx, hn0, hlast, hdiv, rfl⟩ | ⟨idx, hn0, hlast, hv0, rfl⟩)
      · refine ⟨idx, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        have hrk_lt_sq : globPref (hsMatchBit A Bseq) idx.val < n ^ 2 := by
          have hlt := (list_filterMap_bit_getElem (hsMatchBit A Bseq)
            (hsMatchBit_zero_or_one A Bseq) (fun y : Fin (n ^ 2) ↦ n - 1 - y.val % n) idx hb1).1
          rw [hsGrid_all_filterMap_eq] at hlt
          exact lt_of_lt_of_le hlt (huntSzymanskiSeq_length_le_sq A Bseq)
        refine ⟨(⟨globPref (hsMatchBit A Bseq) idx.val / b, hdiv_sq ⟨_, hrk_lt_sq⟩⟩,
            wvec3 (encodeNatWord w 0) (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val % b))
              (encodeNatWord w (n - 1 - idx.val % n + 1))), ?_, ?_⟩
        · dsimp only [msg7Of]; simp [hb1]
        · have hv : (⟨globPref (hsMatchBit A Bseq) idx.val / b, hdiv_sq ⟨_, hrk_lt_sq⟩⟩ : Fin m) =
            v := Fin.ext hdiv
          simp [hv]
      · refine ⟨idx, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        have hlt_n1 : idx.val / n < n + 1 :=
          lt_trans (Nat.div_lt_of_lt_mul (by rw [← sq]; exact idx.isLt)) (Nat.lt_succ_self n)
        refine ⟨(⟨(idx.val / n) / b, hdiv_n1 ⟨idx.val / n, hlt_n1⟩⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w ((idx.val / n) % b))
              (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val))), ?_, ?_⟩
        · dsimp only [msg7Of]; simp [hn0, hmod0]
        · have hv : (⟨(idx.val / n) / b, hdiv_n1 ⟨idx.val / n, hlt_n1⟩⟩ : Fin m) = v :=
            Fin.ext hdiv
          simp [hv]
      · refine ⟨idx, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        refine ⟨(⟨n / b, hdiv_n1 ⟨n, Nat.lt_succ_self n⟩⟩,
            wvec3 (encodeNatWord w 1) (encodeNatWord w (n % b))
              (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val + hsMatchBit A Bseq idx))),
          ?_, ?_⟩
        · dsimp only [msg7Of]; simp [hn0, hlast]
        · have hv : (⟨n / b, hdiv_n1 ⟨n, Nat.lt_succ_self n⟩⟩ : Fin m) = v := Fin.ext hdiv
          simp [hv]
      · refine ⟨idx, List.mem_finRange _, List.mem_filterMap.mpr ?_⟩
        refine ⟨(⟨0, hm_pos⟩,
            wvec3 (encodeNatWord w 2) (encodeNatWord w 0)
              (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val + hsMatchBit A Bseq idx))),
          ?_, ?_⟩
        · dsimp only [msg7Of]; simp [hn0, hlast]
        · have hv : (⟨0, hm_pos⟩ : Fin m) = v := Fin.ext hv0.symm
          simp [hv]
  have hrecv7_len : ∀ v : Fin m, (recv7 v).length ≤ 2 * b + 1 := fun v ↦ by
    rw [hrecv7_eq v]
    let c0 : Fin (n ^ 2) → Option (Fin b) := fun idx ↦
      if hsMatchBit A Bseq idx = 1 ∧ globPref (hsMatchBit A Bseq) idx.val / b = v.val then
        some ⟨globPref (hsMatchBit A Bseq) idx.val % b, Nat.mod_lt _ hb⟩
      else none
    let c1a : Fin (n ^ 2) → Option (Fin b) := fun idx ↦
      if 0 < n ∧ idx.val % n = 0 ∧ (idx.val / n) / b = v.val then
        some ⟨(idx.val / n) % b, Nat.mod_lt _ hb⟩
      else none
    let c1b : Fin (n ^ 2) → Option (Fin 1) := fun idx ↦
      if 0 < n ∧ idx.val + 1 = n ^ 2 ∧ n / b = v.val then some ⟨0, by decide⟩ else none
    let c2 : Fin (n ^ 2) → Option (Fin 1) := fun idx ↦
      if 0 < n ∧ idx.val + 1 = n ^ 2 ∧ v.val = 0 then some ⟨0, by decide⟩ else none
    have hsplit : ((List.finRange (n ^ 2)).flatMap fun idx ↦
          (msg7Of idx).filterMap fun p ↦ if p.1 = v then some p.2 else none).length ≤
        ((List.finRange (n ^ 2)).filterMap c0).length +
        ((List.finRange (n ^ 2)).filterMap c1a).length +
        ((List.finRange (n ^ 2)).filterMap c1b).length +
        ((List.finRange (n ^ 2)).filterMap c2).length := by
      generalize List.finRange (n ^ 2) = l
      induction l with
      | nil => simp
      | cons idx t ih =>
        have hlen_fm : ∀ {α β : Type} (f : α → Option β) (a : α) (tl : List α),
            (List.filterMap f (a :: tl)).length =
              (f a).toList.length + (List.filterMap f tl).length :=
          fun f a tl ↦ by rw [List.filterMap_cons]; cases f a <;> simp [add_comm]
        rw [List.flatMap_cons, List.length_append, hlen_fm, hlen_fm, hlen_fm, hlen_fm]
        have hstep : ((msg7Of idx).filterMap fun p ↦ if p.1 = v then some p.2 else none).length ≤
            (c0 idx).toList.length + (c1a idx).toList.length +
              (c1b idx).toList.length + (c2 idx).toList.length := by
          dsimp only [msg7Of, c0, c1a, c1b, c2]
          simp only [List.filterMap_append, List.length_append]
          refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
          · by_cases hb1 : hsMatchBit A Bseq idx = 1
            · by_cases hd : globPref (hsMatchBit A Bseq) idx.val / b = v.val <;>
                simp [hb1, hd, Fin.ext_iff]
            · simp [hb1]
          · by_cases h1' : 0 < n ∧ idx.val % n = 0
            · by_cases hd : (idx.val / n) / b = v.val <;>
                simp [h1'.1, h1'.2, hd, Fin.ext_iff]
            · have hnot : ¬ (0 < n ∧ idx.val % n = 0 ∧ (idx.val / n) / b = v.val) :=
                fun h ↦ h1' ⟨h.1, h.2.1⟩
              simp [h1', hnot]
          · by_cases h1' : 0 < n ∧ idx.val + 1 = n ^ 2
            · by_cases hd : n / b = v.val <;>
                simp [h1'.1, h1'.2, hd, Fin.ext_iff]
            · have hnot : ¬ (0 < n ∧ idx.val + 1 = n ^ 2 ∧ n / b = v.val) :=
                fun h ↦ h1' ⟨h.1, h.2.1⟩
              simp [h1', hnot]
          · by_cases h1' : 0 < n ∧ idx.val + 1 = n ^ 2
            · by_cases hd : v.val = 0
              · have hv : (⟨0, hm_pos⟩ : Fin m) = v := Fin.ext hd.symm
                simp [h1'.1, h1'.2, hd, hv]
              · have hv : (⟨0, hm_pos⟩ : Fin m) ≠ v := fun h ↦ hd (congrArg Fin.val h).symm
                simp [h1'.1, h1'.2, hd, hv]
            · have hnot : ¬ (0 < n ∧ idx.val + 1 = n ^ 2 ∧ v.val = 0) :=
                fun h ↦ h1' ⟨h.1, h.2.1⟩
              simp [h1', hnot]
        omega
    have hnd0 : ((List.finRange (n ^ 2)).filterMap c0).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
      intro x y a hx hy
      rw [Option.mem_def] at hx hy; dsimp only [c0] at hx hy
      split_ifs at hx with h1'
      split_ifs at hy with h2'
      have hmod : globPref (hsMatchBit A Bseq) x.val % b =
          globPref (hsMatchBit A Bseq) y.val % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      have hgpEq : globPref (hsMatchBit A Bseq) x.val = globPref (hsMatchBit A Bseq) y.val := by
        rw [← Nat.div_add_mod' (globPref (hsMatchBit A Bseq) x.val) b,
          ← Nat.div_add_mod' (globPref (hsMatchBit A Bseq) y.val) b, h1'.2, h2'.2, hmod]
      rcases lt_trichotomy x y with hlt | hEq | hgt
      · exact absurd hgpEq (ne_of_lt (globPref_bit_strictMono_of_one _ x y h1'.1 hlt))
      · exact hEq
      · exact absurd hgpEq.symm (ne_of_lt (globPref_bit_strictMono_of_one _ y x h2'.1 hgt))
    have hnd1a : ((List.finRange (n ^ 2)).filterMap c1a).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
      intro x y a hx hy
      rw [Option.mem_def] at hx hy; dsimp only [c1a] at hx hy
      split_ifs at hx with h1'
      split_ifs at hy with h2'
      have hmod : (x.val / n) % b = (y.val / n) % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      have hdivEq : x.val / n = y.val / n := by
        rw [← Nat.div_add_mod' (x.val / n) b, ← Nat.div_add_mod' (y.val / n) b,
          h1'.2.2, h2'.2.2, hmod]
      exact Fin.ext (by
        rw [← Nat.div_add_mod' x.val n, ← Nat.div_add_mod' y.val n, hdivEq, h1'.2.1, h2'.2.1])
    have hnd1b : ((List.finRange (n ^ 2)).filterMap c1b).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
      intro x y a hx hy
      rw [Option.mem_def] at hx hy; dsimp only [c1b] at hx hy
      split_ifs at hx with h1'
      split_ifs at hy with h2'
      exact Fin.ext (by omega)
    have hnd2 : ((List.finRange (n ^ 2)).filterMap c2).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
      intro x y a hx hy
      rw [Option.mem_def] at hx hy; dsimp only [c2] at hx hy
      split_ifs at hx with h1'
      split_ifs at hy with h2'
      exact Fin.ext (by omega)
    have h1ab_le : ((List.finRange (n ^ 2)).filterMap c1a).length +
        ((List.finRange (n ^ 2)).filterMap c1b).length ≤ b := by
      by_cases hn_div : n / b = v.val
      · have hdisj : ∀ a ∈ (List.finRange (n ^ 2)).filterMap c1a,
            a ≠ (⟨n % b, Nat.mod_lt _ hb⟩ : Fin b) := by
          intro a ha hEq
          rw [List.mem_filterMap] at ha
          rcases ha with ⟨idx, _, hidx⟩
          dsimp only [c1a] at hidx
          split_ifs at hidx with h1'
          have hmod : (idx.val / n) % b = n % b :=
            congrArg Fin.val ((Option.some.inj hidx).trans hEq)
          have hlt_n : idx.val / n < n := Nat.div_lt_of_lt_mul (by rw [← sq]; exact idx.isLt)
          have heq_n : idx.val / n = n := by
            have h1'' := Nat.div_add_mod' (idx.val / n) b
            have h2'' := Nat.div_add_mod' n b
            rw [h1'.2.2] at h1''
            rw [hn_div] at h2''
            omega
          omega
        have h1a_lt : ((List.finRange (n ^ 2)).filterMap c1a).length ≤ b - 1 := by
          have hss : ((List.finRange (n ^ 2)).filterMap c1a).toFinset ⊆
              Finset.univ.erase (⟨n % b, Nat.mod_lt _ hb⟩ : Fin b) := by
            intro a ha
            exact Finset.mem_erase.mpr ⟨hdisj a (List.mem_toFinset.mp ha), Finset.mem_univ a⟩
          have hcard := Finset.card_le_card hss
          rw [List.toFinset_card_of_nodup hnd1a, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard
        have h1b_le : ((List.finRange (n ^ 2)).filterMap c1b).length ≤ 1 := by
          simpa using hnd1b.length_le_card
        omega
      · have h1b_0 : (List.finRange (n ^ 2)).filterMap c1b = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro idx _; dsimp only [c1b]; simp [hn_div]
        rw [h1b_0, List.length_nil, add_zero]
        simpa using hnd1a.length_le_card
    have h0_le : ((List.finRange (n ^ 2)).filterMap c0).length ≤ b := by
      simpa using hnd0.length_le_card
    have h2_le : ((List.finRange (n ^ 2)).filterMap c2).length ≤ 1 := by
      simpa using hnd2.length_le_card
    omega
  have hh7_run : h7p.run st6 1 = fun v ↦ (recv7 v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit7 st6 v
  have hh7_sp : h7p.RespectsSpace st6 1 S :=
    routeWVecMap_respectsSpace emit7 st6 S
      (fun u ↦ by
        dsimp only [st6, S, hsCompactSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb scanPairF u; omega)
      (fun u ↦ by dsimp only [S, hsCompactSpace]; have := hemit7_len u; omega)
      (fun v ↦ by
        change 3 * (recv7 v).length ≤ S; dsimp only [S, hsCompactSpace]
        have := hrecv7_len v; omega)
  -- Stage 8 (`h8p`)
  let mF : Fin m → ℕ := fun u ↦ if u.val = 0 then matchPrefixCount A Bseq n else 0
  let hsW_f : Fin m → List (Fin (2 ^ w)) := fun u ↦ distArray b (hsPad w A Bseq) u
  let prefW_f : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A Bseq k.val)) u
  let st8 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w [encodeNatWord w (mF u)] (packPair w (hsW_f u) (prefW_f u))
  have hlast_tot : ∀ y : Fin (n ^ 2), y.val + 1 = n ^ 2 →
      globPref (hsMatchBit A Bseq) y.val + hsMatchBit A Bseq y = matchPrefixCount A Bseq n := by
    intro y hyl
    have hgp := globPref_hsMatchBit_mul A Bseq n le_rfl
    rw [← sq] at hgp
    rw [← globPref_succ (hsMatchBit A Bseq) y, hyl, hgp]
  have hh8_run : h8p.run (fun v ↦ (recv7 v).flatMap WVec.toList) 1 = st8 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    dsimp only [st8, hsW_f, prefW_f, mF]
    congr 1
    · by_cases hu0 : u.val = 0
      · simp only [hu0, ↓reduceIte]
        congr 1
        by_cases hn0 : n = 0
        · subst hn0
          have hnone : (recv7 u).find? (fun v ↦ decide ((v.toList.getD 0 z).val = 2)) = none := by
            rw [List.find?_eq_none]; intro v hv
            rcases (hrecv7_mem u v).mp hv with ⟨idx, _⟩ | ⟨idx, _⟩ | ⟨idx, _⟩ | ⟨idx, _⟩ <;>
              exact Fin.elim0 (Fin.cast (by decide : 0 ^ 2 = 0) idx)
          rw [hnone, matchPrefixCount_zero]
        · have hn_pos : 0 < n := by omega
          have hsq_pos : 0 < n ^ 2 := pow_pos hn_pos 2
          let lastIdx : Fin (n ^ 2) := ⟨n ^ 2 - 1, by omega⟩
          have hlast_eq : lastIdx.val + 1 = n ^ 2 := by dsimp only [lastIdx]; omega
          cases hf : (recv7 u).find? (fun v ↦ decide ((v.toList.getD 0 z).val = 2)) with
          | none =>
            have hnone := List.find?_eq_none.mp hf
            have hmem : wvec3 (encodeNatWord w 2) (encodeNatWord w 0)
                (encodeNatWord w (globPref (hsMatchBit A Bseq) lastIdx.val +
                  hsMatchBit A Bseq lastIdx)) ∈ recv7 u :=
              (hrecv7_mem u _).mpr (Or.inr (Or.inr (Or.inr ⟨lastIdx, hn_pos, hlast_eq, hu0, rfl⟩)))
            have hfalse := hnone _ hmem
            rw [wvec3_getD_0, encodeNatWord_val h2] at hfalse; simp at hfalse
          | some v =>
            have hv_mem := List.mem_of_find?_eq_some hf
            have hv_p : (v.toList.getD 0 z).val = 2 := by simpa using List.find?_some hf
            rcases (hrecv7_mem u v).mp hv_mem with
                ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨y, _, hyl, _, rfl⟩
            · rw [wvec3_getD_0, encodeNatWord_val h0_w] at hv_p; omega
            · rw [wvec3_getD_0, encodeNatWord_val h1] at hv_p; omega
            · rw [wvec3_getD_0, encodeNatWord_val h1] at hv_p; omega
            · dsimp only []; rw [wvec3_getD_2, hlast_tot y hyl]
      · simp [hu0, z]
    · congr 1
      · refine List.ext_getElem (by rw [List.length_map, List.length_finRange,
          distArray_length_min hb]) fun i h1' h2' ↦ ?_
        have hi_min : i < min b (n ^ 2 - u.val * b) := by simpa using h1'
        have hi_b : i < b := lt_of_lt_of_le hi_min (min_le_left ..)
        let k : Fin (n ^ 2) := ⟨u.val * b + i, by omega⟩
        have hmul : u.val * b + i = b * u.val + i := by ring
        have hdiv_k : k.val / b = u.val := by
          change (u.val * b + i) / b = u.val
          rw [hmul, Nat.mul_add_div hb, Nat.div_eq_of_lt hi_b, add_zero]
        have hmod_k : k.val % b = i := by
          change (u.val * b + i) % b = i
          rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_b]
        simp only [List.getElem_map, List.getElem_finRange, distArray_eq_drop_take hb,
          List.getElem_take, List.getElem_drop, List.getElem_ofFn, hsPad_eq, Fin.val_cast]
        by_cases hk : u.val * b + i < (huntSzymanskiSeq A Bseq).length
        · simp only [hk, ↓reduceDIte]
          have hgp_all :
              globPref (hsMatchBit A Bseq) (n ^ 2) = (huntSzymanskiSeq A Bseq).length := by
            have hgp := globPref_hsMatchBit_mul A Bseq n le_rfl
            rw [← sq] at hgp
            rw [hgp, matchPrefixCount_self]
          rcases exists_bit_one_with_globPref (hsMatchBit A Bseq) (hsMatchBit_zero_or_one A Bseq)
              k.val (by rw [hgp_all]; exact hk) with ⟨idx, hb1, hgp_idx⟩
          have hget := (list_filterMap_bit_getElem (hsMatchBit A Bseq)
            (hsMatchBit_zero_or_one A Bseq) (fun y : Fin (n ^ 2) ↦ n - 1 - y.val % n) idx hb1).2
          have hval_eq : n - 1 - idx.val % n = (huntSzymanskiSeq A Bseq)[k.val]'hk := by
            have h1'' : ((List.finRange (n ^ 2)).filterMap fun y ↦
                if hsMatchBit A Bseq y = 1 then some (n - 1 - y.val % n) else none)[
                  globPref (hsMatchBit A Bseq) idx.val]'(by
                rw [hsGrid_all_filterMap_eq, hgp_idx]; exact hk) =
              (huntSzymanskiSeq A Bseq)[k.val]'hk := by
              have := hsGrid_all_filterMap_eq A Bseq
              congr 1
            exact hget.symm.trans h1''
          cases hf : (recv7 u).find? (fun v ↦
              decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = i)) with
          | none =>
            have hnone := List.find?_eq_none.mp hf
            have hmem : wvec3 (encodeNatWord w 0) (encodeNatWord w i)
                (encodeNatWord w (n - 1 - idx.val % n + 1)) ∈ recv7 u := by
              rw [hrecv7_mem]; left
              exact ⟨idx, hb1, by rw [hgp_idx, hdiv_k], by rw [hgp_idx, hmod_k]⟩
            have hfalse := hnone _ hmem
            rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val h0_w,
              encodeNatWord_val (lt_trans hi_b hb_w)] at hfalse
            simp at hfalse
          | some v =>
            have hv_mem := List.mem_of_find?_eq_some hf
            have hv_p : (v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = i := by
              simpa using List.find?_some hf
            rcases (hrecv7_mem u v).mp hv_mem with
                ⟨y, hby, hdy, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
            · have hy_mod_w : globPref (hsMatchBit A Bseq) y.val % b < 2 ^ w :=
                lt_trans (Nat.mod_lt _ hb) hb_w
              rw [wvec3_getD_1, encodeNatWord_val hy_mod_w] at hv_p
              have hgp_y : globPref (hsMatchBit A Bseq) y.val = k.val := by
                dsimp only [k]
                rw [← Nat.div_add_mod' (globPref (hsMatchBit A Bseq) y.val) b, hdy, hv_p.2]
              have hy_eq : y = idx := by
                rcases lt_trichotomy y idx with hlt | hEq | hgt
                · exact absurd (hgp_y.trans hgp_idx.symm)
                    (ne_of_lt (globPref_bit_strictMono_of_one _ y idx hby hlt))
                · exact hEq
                · exact absurd (hgp_idx.trans hgp_y.symm)
                    (ne_of_lt (globPref_bit_strictMono_of_one _ idx y hb1 hgt))
              subst hy_eq; dsimp only []; rw [wvec3_getD_2, hval_eq]
            · rw [wvec3_getD_0, encodeNatWord_val h1] at hv_p; omega
            · rw [wvec3_getD_0, encodeNatWord_val h1] at hv_p; omega
            · rw [wvec3_getD_0, encodeNatWord_val h2] at hv_p; omega
        · simp only [hk, ↓reduceDIte]
          have hnone : (recv7 u).find? (fun v ↦
              decide ((v.toList.getD 0 z).val = 0 ∧ (v.toList.getD 1 z).val = i)) = none := by
            rw [List.find?_eq_none]; intro v hv
            rcases (hrecv7_mem u v).mp hv with
                ⟨y, hby, hdy, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
            · have hy_mod_w : globPref (hsMatchBit A Bseq) y.val % b < 2 ^ w :=
                lt_trans (Nat.mod_lt _ hb) hb_w
              simp only [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val h0_w,
                encodeNatWord_val hy_mod_w, true_and, decide_eq_true_eq]
              intro hm
              have hgp_y : globPref (hsMatchBit A Bseq) y.val = u.val * b + i := by
                rw [← Nat.div_add_mod' (globPref (hsMatchBit A Bseq) y.val) b, hdy, hm]
              have hlt := (list_filterMap_bit_getElem (hsMatchBit A Bseq)
                (hsMatchBit_zero_or_one A Bseq) (fun x : Fin (n ^ 2) ↦ n - 1 - x.val % n) y hby).1
              rw [hsGrid_all_filterMap_eq, hgp_y] at hlt
              exact hk hlt
            · rw [wvec3_getD_0, encodeNatWord_val h1]; simp
            · rw [wvec3_getD_0, encodeNatWord_val h1]; simp
            · rw [wvec3_getD_0, encodeNatWord_val h2]; simp
          rw [hnone]
      · refine List.ext_getElem (by rw [List.length_map, List.length_finRange,
          distArray_length_min hb]) fun i h1' h2' ↦ ?_
        have hi_min : i < min b ((n + 1) - u.val * b) := by simpa using h1'
        have hi_b : i < b := lt_of_lt_of_le hi_min (min_le_left ..)
        let k : Fin (n + 1) := ⟨u.val * b + i, by omega⟩
        have hmul : u.val * b + i = b * u.val + i := by ring
        have hdiv_k : k.val / b = u.val := by
          change (u.val * b + i) / b = u.val
          rw [hmul, Nat.mul_add_div hb, Nat.div_eq_of_lt hi_b, add_zero]
        have hmod_k : k.val % b = i := by
          change (u.val * b + i) % b = i
          rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_b]
        simp only [List.getElem_map, List.getElem_finRange, distArray_eq_drop_take hb,
          List.getElem_take, List.getElem_drop, List.getElem_ofFn, Fin.val_cast]
        by_cases hn0 : n = 0
        · subst hn0
          have hk0 : u.val * b + i = 0 := by omega
          simp [hk0, matchPrefixCount_zero, z]
        · have hn_pos : 0 < n := by omega
          simp only [hn0, ↓reduceIte]
          have hfind1 : ∃ v, (recv7 u).find? (fun v ↦
                decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = i)) = some v ∧
              v.toList.getD 2 z = encodeNatWord w (matchPrefixCount A Bseq k.val) := by
            cases hf : (recv7 u).find? (fun v ↦
                decide ((v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = i)) with
            | none =>
              have hnone := List.find?_eq_none.mp hf
              by_cases hkn : k.val < n
              · let idx : Fin (n ^ 2) := ⟨k.val * n, by
                  rw [sq]; exact Nat.mul_lt_mul_of_pos_right hkn hn_pos⟩
                have hdiv_idx : idx.val / n = k.val := Nat.mul_div_cancel k.val hn_pos
                have hmod_idx : idx.val % n = 0 := Nat.mul_mod_left k.val n
                have hmem : wvec3 (encodeNatWord w 1) (encodeNatWord w i)
                    (encodeNatWord w (globPref (hsMatchBit A Bseq) idx.val)) ∈ recv7 u := by
                  rw [hrecv7_mem]; right; left
                  exact ⟨idx, hn_pos, hmod_idx, by rw [hdiv_idx, hdiv_k], by rw [hdiv_idx, hmod_k]⟩
                have hfalse := hnone _ hmem
                rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val h1,
                  encodeNatWord_val (lt_trans hi_b hb_w)] at hfalse
                simp at hfalse
              · have hk_eq : k.val = n := by have := k.isLt; omega
                have hsq_pos : 0 < n ^ 2 := pow_pos hn_pos 2
                let lastIdx : Fin (n ^ 2) := ⟨n ^ 2 - 1, by omega⟩
                have hlast_eq : lastIdx.val + 1 = n ^ 2 := by dsimp only [lastIdx]; omega
                have hmem : wvec3 (encodeNatWord w 1) (encodeNatWord w i)
                    (encodeNatWord w (globPref (hsMatchBit A Bseq) lastIdx.val +
                      hsMatchBit A Bseq lastIdx)) ∈ recv7 u := by
                  rw [hrecv7_mem]; right; right; left
                  exact ⟨lastIdx, hn_pos, hlast_eq, by rw [← hk_eq, hdiv_k],
                    by congr 2; rw [← hmod_k, hk_eq]⟩
                have hfalse := hnone _ hmem
                rw [wvec3_getD_0, wvec3_getD_1, encodeNatWord_val h1,
                  encodeNatWord_val (lt_trans hi_b hb_w)] at hfalse
                simp at hfalse
            | some v =>
              have hv_mem := List.mem_of_find?_eq_some hf
              have hv_p : (v.toList.getD 0 z).val = 1 ∧ (v.toList.getD 1 z).val = i := by
                simpa using List.find?_some hf
              rcases (hrecv7_mem u v).mp hv_mem with
                  ⟨_, _, _, rfl⟩ | ⟨y, _, hymod, hydiv, rfl⟩ | ⟨y, _, hylast, hydiv, rfl⟩ |
                  ⟨_, _, _, _, rfl⟩
              · rw [wvec3_getD_0, encodeNatWord_val h0_w] at hv_p; omega
              · have hy_mod_w : (y.val / n) % b < 2 ^ w := lt_trans (Nat.mod_lt _ hb) hb_w
                rw [wvec3_getD_1, encodeNatWord_val hy_mod_w] at hv_p
                have hk_eq : y.val / n = k.val := by
                  dsimp only [k]; rw [← Nat.div_add_mod' (y.val / n) b, hydiv, hv_p.2]
                have hy_eq : y.val = k.val * n := by
                  rw [← Nat.div_add_mod' y.val n, hk_eq, hymod, add_zero]
                refine ⟨_, rfl, ?_⟩
                rw [wvec3_getD_2, hy_eq,
                  globPref_hsMatchBit_mul A Bseq k.val (by have := k.isLt; omega)]
              · have hn_mod_w : n % b < 2 ^ w := lt_trans (Nat.mod_lt _ hb) hb_w
                rw [wvec3_getD_1, encodeNatWord_val hn_mod_w] at hv_p
                have hk_eq : n = k.val := by
                  dsimp only [k]; rw [← Nat.div_add_mod' n b, hydiv, hv_p.2]
                refine ⟨_, rfl, ?_⟩
                rw [wvec3_getD_2, hlast_tot y hylast]
                exact congrArg (fun t ↦ encodeNatWord w (matchPrefixCount A Bseq t)) hk_eq
              · rw [wvec3_getD_0, encodeNatWord_val h2] at hv_p; omega
          rcases hfind1 with ⟨v, hfv, hv2⟩
          rw [hfv]; exact hv2
  have hh8_sp : h8p.RespectsSpace (fun v ↦ (recv7 v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [length_flatMap_wvec]; dsimp only [S, hsCompactSpace]; have := hrecv7_len u; omega)
      (fun u ↦ by
        have h' := congrFun hh8_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st8, hsW_f, prefW_f, S, hsCompactSpace]
        rw [packPair_length, packPair_length, List.length_singleton]
        have := distArray_length_le hb (hsPad w A Bseq) u
        have := distArray_length_le hb (fun k : Fin (n + 1) ↦
          encodeNatWord w (matchPrefixCount A Bseq k.val)) u
        omega)
  -- Stage 9 (`h9p`) & Stage 10 (`h10p`)
  have hmF_sum : ((List.finRange m).map mF).sum = matchPrefixCount A Bseq n := by
    have hfr : List.finRange m = ⟨0, hm_pos⟩ :: (List.finRange m).drop 1 := by
      have := List.drop_eq_getElem_cons (l := List.finRange m) (i := 0) (by simp [hm_pos])
      simpa using this
    rw [hfr, List.map_cons, List.sum_cons]
    have hzero : (((List.finRange m).drop 1).map mF).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop, List.getElem_finRange, mF]
      simp
    rw [hzero, add_zero]; simp [mF]
  have hbcast := fwBroadcastTotal_correct_and_space hm_pos hB hL hmL h2 hL_w hB_w mF
    (by rw [hmF_sum]; exact lt_of_le_of_lt (matchPrefixCount_le_sq A Bseq n) (by omega))
  have hsaved9_len : ∀ u, (packPair w (hsW_f u) (prefW_f u)).length ≤ 2 * b + 1 := fun u ↦ by
    rw [packPair_length]; dsimp only [hsW_f, prefW_f]
    have := distArray_length_le hb (hsPad w A Bseq) u
    have := distArray_length_le hb (fun k : Fin (n + 1) ↦
      encodeNatWord w (matchPrefixCount A Bseq k.val)) u
    omega
  have hh9_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, hsCompactSpace] at hS_w; omega) hbcast.2 hsaved9_len
  let st9 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w [encodeNatWord w (matchPrefixCount A Bseq n)] (packPair w (hsW_f u) (prefW_f u))
  have hh9_run : h9p.run st8 (4 * L + 13) = st9 := funext fun u ↦ by
    have h := hh9_res.1 u; rw [hbcast.1 u, hmF_sum] at h; exact h
  have hh9_sp : h9p.RespectsSpace st8 (4 * L + 13) S :=
    MPCProtocol.respectsSpace_mono hh9_res.2 (by dsimp only [S, hsCompactSpace]; omega)
  let st10 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (hsW_f u) (packPair w [encodeNatWord w (matchPrefixCount A Bseq n)] (prefW_f u))
  have hh10_run : h10p.run st9 1 = st10 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st9, st10]
    rw [unpackPair_packPair (by simp [h1]),
      unpackPair_packPair (lt_of_le_of_lt (distArray_length_le hb _ u) hb_w)]
  have hh10_sp : h10p.RespectsSpace st9 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st9, S, hsCompactSpace]; rw [packPair_length, List.length_singleton]
        have := hsaved9_len u; omega)
      (fun u ↦ by
        have h' := congrFun hh10_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st10, hsW_f, prefW_f, S, hsCompactSpace]
        rw [packPair_length, packPair_length, List.length_singleton]
        have := distArray_length_le hb (hsPad w A Bseq) u
        have := distArray_length_le hb (fun k : Fin (n + 1) ↦
          encodeNatWord w (matchPrefixCount A Bseq k.val)) u
        omega)
  have hR_eq : R = (2 * L + 4) + (1 + (1 + ((4 * L + 13) + 1))) := by
    dsimp only [R, hsCompactRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; dsimp only [Q]; unfold hsCompactProto
    change (h6p.seq (2 * L + 4) (h7p.seq 1 (h8p.seq 1 (h9p.seq (4 * L + 13) h10p)))).run
      init _ u = _
    rw [MPCProtocol.run_seq, hh6_run, MPCProtocol.run_seq, hh7_run, MPCProtocol.run_seq, hh8_run,
      MPCProtocol.run_seq, hh9_run, hh10_run]
  · rw [hR_eq]; dsimp only [Q]; unfold hsCompactProto
    change (h6p.seq (2 * L + 4) (h7p.seq 1 (h8p.seq 1
      (h9p.seq (4 * L + 13) h10p)))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hh6_sp ?_; rw [hh6_run]
    refine MPCProtocol.respectsSpace_seq hh7_sp ?_; rw [hh7_run]
    refine MPCProtocol.respectsSpace_seq hh8_sp ?_; rw [hh8_run]
    refine MPCProtocol.respectsSpace_seq hh9_sp ?_; rw [hh9_run]
    exact hh10_sp

/-- Exact round count of `hsBuildProto` at tree depth `L` and fanout schedule length `d`. -/
@[expose] def hsBuildRounds (L d : ℕ) : ℕ :=
  hsGridBitRounds L d + hsCompactRounds L

/-- Equational formula for `hsBuildRounds`. -/
theorem hsBuildRounds_eq (L d : ℕ) :
    hsBuildRounds L d = hsGridBitRounds L d + hsCompactRounds L := by rfl

/-- Exact local per-machine space bound of `hsBuildProto`. -/
@[expose] def hsBuildSpace (B L b : ℕ) : ℕ :=
  32 * ((L + 1) * B + 1) + 128 * b + 64

/-- Equational formula for `hsBuildSpace`. -/
theorem hsBuildSpace_eq (B L b : ℕ) :
    hsBuildSpace B L b = 32 * ((L + 1) * B + 1) + 128 * b + 64 := by rfl

/-- Complete `O_δ(1)`-round deterministic hotspot-free Hunt–Szymanski reduction protocol. -/
def hsBuildProto (n b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  (hsGridBitProto n b B L w cs hcs1).seq (hsGridBitRounds L cs.length)
    (hsCompactProto n cs.prod b B L w (prod_pos_of_ge_one cs hcs1))

/-- Exact correctness and local space bound for `hsBuildProto`. -/
theorem hsBuild_correct_and_space {n b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b) (hmL : cs.prod ≤ B ^ L)
    (hn2 : n ^ 2 ≤ cs.prod * b) (hn1 : n + 1 ≤ cs.prod * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : hsBuildSpace B L b < 2 ^ w) (hn2_w : n ^ 2 + 2 < 2 ^ w)
    (A Bseq : Fin n → Fin (2 ^ w)) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      packPair w (distArray b A u) (distArray b Bseq u)
    let Q := hsBuildProto n b B L w cs hcs1
    let R := hsBuildRounds L cs.length
    let S := hsBuildSpace B L b
    (∀ u : Fin cs.prod, Q.run init R u =
      packPair w (distArray b (hsPad w A Bseq) u)
        (packPair w [encodeNatWord w (matchPrefixCount A Bseq n)]
          (distArray b
            (fun k : Fin (n + 1) ↦ encodeNatWord w (matchPrefixCount A Bseq k.val)) u))) ∧
    Q.RespectsSpace init R S := by
  intro hcs1 init Q R S
  have hm_pos : 0 < cs.prod := prod_pos_of_ge_one cs hcs1
  have h1 := hsGridBit_correct_and_space hb hB hL cs hcs hmL hn2 hn1 h2 hL_w hB_w hS_w hn2_w A Bseq
  have h2' := hsCompact_correct_and_space hm_pos hb hB hL hmL hn2 hn1 h2 hL_w hB_w hS_w hn2_w A Bseq
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [Q, R, hsBuildRounds]; unfold hsBuildProto
    rw [MPCProtocol.run_seq, funext h1.1]; exact h2'.1 u
  · dsimp only [Q, R, hsBuildRounds]; unfold hsBuildProto
    refine MPCProtocol.respectsSpace_seq h1.2 ?_
    rw [funext h1.1]; exact h2'.2

end HSCompactAndBuild

end Papers.arxiv_2404_13486
