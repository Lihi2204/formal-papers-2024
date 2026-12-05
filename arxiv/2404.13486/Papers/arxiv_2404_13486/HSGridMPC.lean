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

public import Papers.arxiv_2404_13486.ApplicationsLIS

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Hunt–Szymanski Match-Grid Combinatorics and Distributed Lookup Protocol

This module establishes the combinatorial bridge between the length-`n ^ 2` zero-padded
Hunt–Szymanski array `hsPad w A B` and `Cslib.Algorithms.Lean.EditDistance.lcsLength`, and
implements the `O_δ(1)`-round deterministic hotspot-free MPC protocol `hsGridBitProto` that
computes the distributed match-grid indicator `distArray b (hsMatchBit A B)` from
`packPair w (distArray b A) (distArray b B)` (`\label{cor:main_lcs}`,
`\label{cor:main_semilocal_lcs}`, `main.tex:238-241, 252-255`).

## Main definitions

- `hsMatchBit`, `hsPad`: match grid indicator and zero-padded Hunt–Szymanski array.
- `hsGridBitRounds`, `hsGridBitSpace`, `hsGridBitProto`: `O_δ(1)`-round match-grid protocol.

## Main results

- `semilocal_lcs_distMatrix_hsPad`, `global_lcs_eq_sub_count_hsPad`: exact LCS identities on
  `intervalLISMat (tieBreakRank (hsPad w A B)) 0 (n ^ 2) _`.
- `globPref_hsMatchBit_mul`, `hsGrid_all_filterMap_eq`: prefix-sum alignment with
  `matchPrefixCount` and `huntSzymanskiSeq`.
- `hsGridBit_correct_and_space`: exact correctness and local space bound for `hsGridBitProto`.
-/

public section

namespace Papers.arxiv_2404_13486

section HuntSzymanskiGridMath

/-- Match indicator bit (`0` or `1`) at grid index `idx = j * n + (n - 1 - i) < n ^ 2`. -/
def hsMatchBit {n w : ℕ} (A B : Fin n → Fin (2 ^ w)) (idx : Fin (n ^ 2)) : ℕ :=
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; exact Fin.elim0 (Fin.cast (by decide : 0 ^ 2 = 0) idx)
  let j : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul (show idx.val < n * n by
    rw [← sq]; exact idx.isLt)⟩
  let i : Fin n := ⟨n - 1 - idx.val % n, by omega⟩
  if A i = B j then 1 else 0

/-- Evaluation formula for `hsMatchBit`. -/
theorem hsMatchBit_eq {n w : ℕ} (A B : Fin n → Fin (2 ^ w)) (idx : Fin (n ^ 2))
    (hj : idx.val / n < n) (hi : n - 1 - idx.val % n < n) :
    hsMatchBit A B idx = if A ⟨n - 1 - idx.val % n, hi⟩ = B ⟨idx.val / n, hj⟩ then 1 else 0 := by
  unfold hsMatchBit; rfl

/-- `hsMatchBit` takes values in `{0, 1}`. -/
theorem hsMatchBit_zero_or_one {n w : ℕ} (A B : Fin n → Fin (2 ^ w)) (idx : Fin (n ^ 2)) :
    hsMatchBit A B idx = 0 ∨ hsMatchBit A B idx = 1 := by
  unfold hsMatchBit
  dsimp only []
  split_ifs <;> simp

/-- Zero-padded length-`n ^ 2` Hunt–Szymanski word array: entry `k < (huntSzymanskiSeq A B).length`
stores `(huntSzymanskiSeq A B)[k] + 1`, and entries `k ≥ (huntSzymanskiSeq A B).length` store `0`.
-/
def hsPad {n : ℕ} (w : ℕ) (A B : Fin n → Fin (2 ^ w)) (idx : Fin (n ^ 2)) : Fin (2 ^ w) :=
  if h : idx.val < (huntSzymanskiSeq A B).length then
    encodeNatWord w ((huntSzymanskiSeq A B)[idx.val]'h + 1)
  else encodeNatWord w 0

/-- Evaluation formula for `hsPad`. -/
theorem hsPad_eq {n : ℕ} (w : ℕ) (A B : Fin n → Fin (2 ^ w)) (idx : Fin (n ^ 2)) :
    hsPad w A B idx =
      if h : idx.val < (huntSzymanskiSeq A B).length then
        encodeNatWord w ((huntSzymanskiSeq A B)[idx.val]'h + 1)
      else encodeNatWord w 0 := by
  unfold hsPad; rfl

/-- Length bound `(huntSzymanskiSeq A B).length ≤ n ^ 2`. -/
theorem huntSzymanskiSeq_length_le_sq {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → α) : (huntSzymanskiSeq A B).length ≤ n ^ 2 := by
  simpa [sq] using huntSzymanskiSeq_length_le A B

/-- `matchPrefixCount A B q` is bounded by `(huntSzymanskiSeq A B).length`. -/
theorem matchPrefixCount_le_length {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → α) (q : ℕ) : matchPrefixCount A B q ≤ (huntSzymanskiSeq A B).length := by
  rw [matchPrefixCount_eq, huntSzymanskiSeq_eq]
  have hsp : List.finRange n = (List.finRange n).take q ++ (List.finRange n).drop q :=
    (List.take_append_drop q _).symm
  conv_rhs => rw [hsp, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- `matchPrefixCount A B q ≤ n ^ 2` for every `q`. -/
theorem matchPrefixCount_le_sq {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → α) (q : ℕ) : matchPrefixCount A B q ≤ n ^ 2 :=
  le_trans (matchPrefixCount_le_length A B q) (huntSzymanskiSeq_length_le_sq A B)

/-- `matchPrefixCount A B 0 = 0`. -/
theorem matchPrefixCount_zero {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → α) : matchPrefixCount A B 0 = 0 := by
  rw [matchPrefixCount_eq]; simp

/-- `matchPrefixCount A B n = (huntSzymanskiSeq A B).length`. -/
theorem matchPrefixCount_self {α : Type*} [DecidableEq α] {n : ℕ}
    (A B : Fin n → α) : matchPrefixCount A B n = (huntSzymanskiSeq A B).length := by
  rw [matchPrefixCount_eq, huntSzymanskiSeq_eq,
    List.take_of_length_le (by simp : (List.finRange n).length ≤ n)]

/-- Slicing `hsPad w A B` on `[matchPrefixCount A B l, matchPrefixCount A B r)` preserves
`lisLength` and equals `Cslib.Algorithms.Lean.EditDistance.lcsLength A (B[l..r))`. -/
theorem semilocal_lcs_distMatrix_hsPad {n w : ℕ} (hn_w : n + 1 < 2 ^ w)
    (A B : Fin n → Fin (2 ^ w)) (l r : Fin (n + 1)) (hlr : l ≤ r) :
    let M := intervalLISMat (tieBreakRank (hsPad w A B)) 0 (n ^ 2) (by omega)
    let l' : Fin (n ^ 2 + 1) := ⟨matchPrefixCount A B l.val,
      Nat.lt_succ_of_le (matchPrefixCount_le_sq A B l.val)⟩
    let r' : Fin (n ^ 2 + 1) := ⟨matchPrefixCount A B r.val,
      Nat.lt_succ_of_le (matchPrefixCount_le_sq A B r.val)⟩
    distMatrix (M.toMatrix : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℕ) l' r' +
      Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn A)
        (((List.ofFn B).drop l.val).take (r.val - l.val)) = r'.val - l'.val := by
  intro M l' r'
  have hl'r' : l' ≤ r' := matchPrefixCount_mono A B (show l.val ≤ r.val from hlr)
  have hsem := semilocal_lis_identity (tieBreakRank (hsPad w A B)) l' r' hl'r'
  have htb := lisLength_subseg_tieBreakRank (hsPad w A B) l'.val r'.val
  rw [← htb] at hsem
  have hlcs := semilocal_lcs_eq_lis A B (show l.val ≤ r.val from hlr) (Nat.le_of_lt_succ r.isLt)
  have hlen_pad : (((List.ofFn (hsPad w A B)).drop l'.val).take (r'.val - l'.val)).length =
      r'.val - l'.val := by
    have hr'le : r'.val ≤ n ^ 2 := matchPrefixCount_le_sq A B r.val
    simp; omega
  have hlen_hs : (((huntSzymanskiSeq A B).drop l'.val).take (r'.val - l'.val)).length =
      r'.val - l'.val := by
    have hr'le : r'.val ≤ (huntSzymanskiSeq A B).length := matchPrefixCount_le_length A B r.val
    simp; omega
  have hlis_eq : lisLength (((List.ofFn (hsPad w A B)).drop l'.val).take (r'.val - l'.val)) =
      lisLength (((huntSzymanskiSeq A B).drop l'.val).take (r'.val - l'.val)) := by
    refine lisLength_congr_order (hlen_pad.trans hlen_hs.symm) fun i j hi hj _ ↦ ?_
    have hi' : i < r'.val - l'.val := by omega
    have hj' : j < r'.val - l'.val := by omega
    have hr'le : r'.val ≤ (huntSzymanskiSeq A B).length := matchPrefixCount_le_length A B r.val
    have hli : l'.val + i < (huntSzymanskiSeq A B).length := by omega
    have hlj : l'.val + j < (huntSzymanskiSeq A B).length := by omega
    have hlt_elem : ∀ (k : ℕ) (hk : k < (huntSzymanskiSeq A B).length),
        (huntSzymanskiSeq A B)[k]'hk < n := fun k hk ↦ by
      have hmem : (huntSzymanskiSeq A B)[k]'hk ∈
          (List.finRange n).flatMap fun j ↦ matchRow A (B j) :=
        huntSzymanskiSeq_eq A B ▸ List.getElem_mem hk
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨bIdx, _, hb⟩
      exact ((matchRow_spec A (B bIdx)).1 _ hb).1
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, hsPad_eq, hli, hlj,
      ↓reduceDIte, Fin.lt_def]
    rw [encodeNatWord_val (by have := hlt_elem _ hli; omega),
      encodeNatWord_val (by have := hlt_elem _ hlj; omega)]
    omega
  rw [hlcs, ← hlis_eq]; exact hsem

/-- Global LCS count formula on `hsPad`: `lcsLength A B` equals
`tot - #{x | M x = some c ∧ c < tot}` where `tot = matchPrefixCount A B n` (valid even if `0`). -/
theorem global_lcs_eq_sub_count_hsPad {n w : ℕ} (hn_w : n + 1 < 2 ^ w)
    (A B : Fin n → Fin (2 ^ w)) :
    let M := intervalLISMat (tieBreakRank (hsPad w A B)) 0 (n ^ 2) (by omega)
    let tot := matchPrefixCount A B n
    Cslib.Algorithms.Lean.EditDistance.lcsLength (List.ofFn A) (List.ofFn B) =
      tot - (Finset.univ.filter fun x : Fin (n ^ 2) ↦
        (match M x with | some c => decide (c.val < tot) | none => false) = true).card := by
  intro M tot
  have h := semilocal_lcs_distMatrix_hsPad hn_w A B 0 (Fin.last n) (Fin.zero_le _)
  simp only [Fin.val_zero, Fin.val_last, Nat.sub_zero, List.drop_zero,
    List.take_of_length_le (by simp : (List.ofFn B).length ≤ n), matchPrefixCount_zero] at h
  let r' : Fin (n ^ 2 + 1) := ⟨tot, Nat.lt_succ_of_le (matchPrefixCount_le_sq A B n)⟩
  have hdist : distMatrix (M.toMatrix : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℕ) 0 r' =
      (Finset.univ.filter fun x : Fin (n ^ 2) ↦
        (match M x with | some c => decide (c.val < tot) | none => false) = true).card := by
    simp only [distMatrix_eq_sum, Fin.val_zero, Nat.zero_le, true_and, PEquiv.toMatrix_apply,
      Option.mem_def, r']
    have hrow : ∀ x : Fin (n ^ 2),
        (∑ c : Fin (n ^ 2),
          if c.val < tot then (if M x = some c then 1 else 0) else 0) =
        if (match M x with | some c => decide (c.val < tot) | none => false) = true then
          1 else 0 := fun x ↦ by
      cases hMx : M x with
      | none => simp
      | some c₀ =>
        simp only [Option.some.injEq, decide_eq_true_eq]
        have h1 : ∀ c : Fin (n ^ 2),
            (if c.val < tot then (if c₀ = c then 1 else 0) else 0) =
            if c = c₀ then (if c₀.val < tot then 1 else 0) else 0 := fun c ↦ by
          by_cases hc : c = c₀
          · subst hc; simp
          · simp [hc, Ne.symm hc]
        simp_rw [h1]; rw [Finset.sum_ite_eq' Finset.univ c₀]; simp
    simp_rw [hrow]
    rw [Finset.sum_boole, Nat.cast_id]
  change distMatrix (M.toMatrix : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℕ) 0 r' + _ = tot at h
  rw [hdist] at h; omega

/-- `globPref f 0 = 0` for any `f : Fin N → ℕ`. -/
theorem globPref_zero {N : ℕ} (f : Fin N → ℕ) : globPref f 0 = 0 := by
  have h1 := globPref_add_of_le f (Nat.zero_le N)
  simp only [List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (by simp : (List.finRange N).length ≤ N)] at h1
  have h2 := globPref_le_sum f N
  omega

/-- `globPref f N = ((List.finRange N).map f).sum`. -/
theorem globPref_self {N : ℕ} (f : Fin N → ℕ) : globPref f N = ((List.finRange N).map f).sum := by
  have h1 := globPref_add_of_le f (Nat.zero_le N)
  simp only [List.drop_zero, Nat.sub_zero,
    List.take_of_length_le (by simp : (List.finRange N).length ≤ N), globPref_zero, zero_add] at h1
  exact h1

private lemma matchRow_eq_filterMap_rev {n w : ℕ} (A : Fin n → Fin (2 ^ w)) (x : Fin (2 ^ w)) :
    matchRow A x =
      (List.finRange n).filterMap fun r : Fin n ↦
        if A ⟨n - 1 - r.val, by omega⟩ = x then some (n - 1 - r.val) else none := by
  let lhs := matchRow A x
  let rhs := (List.finRange n).filterMap fun r : Fin n ↦
    if A ⟨n - 1 - r.val, by omega⟩ = x then some (n - 1 - r.val) else none
  have hpw_l : lhs.Pairwise (· > ·) := (matchRow_spec A x).2.2.1
  have hpw_r : rhs.Pairwise (· > ·) := by
    have hfr : (List.finRange n).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa using hij
    refine List.Pairwise.filterMap (f := fun r : Fin n ↦
        if A ⟨n - 1 - r.val, by omega⟩ = x then some (n - 1 - r.val) else none) ?_ hfr
    intro r₁ r₂ hr v₁ hv₁ v₂ hv₂
    split_ifs at hv₁ with h1
    split_ifs at hv₂ with h2
    have hv1 := Option.some.inj hv₁; have hv2 := Option.some.inj hv₂
    have hlt : r₁.val < r₂.val := hr
    have := r₂.isLt; omega
  have hnd_l : lhs.Nodup := hpw_l.imp fun h ↦ ne_of_gt h
  have hnd_r : rhs.Nodup := hpw_r.imp fun h ↦ ne_of_gt h
  have hperm : lhs.Perm rhs := by
    refine (List.perm_ext_iff_of_nodup hnd_l hnd_r).mpr fun v ↦ ?_
    dsimp only [rhs]; rw [List.mem_filterMap]
    constructor
    · intro hv
      rcases (matchRow_spec A x).1 v hv with ⟨hv_lt, hAv⟩
      refine ⟨⟨n - 1 - v, by omega⟩, List.mem_finRange _, ?_⟩
      have hsub : n - 1 - (n - 1 - v) = v := by omega
      simp only [hAv, ↓reduceIte, hsub]
    · rintro ⟨r, _, hr⟩
      split_ifs at hr with hA
      have hvEq := Option.some.inj hr
      rw [← hvEq]
      exact (matchRow_spec A x).2.1 ⟨n - 1 - r.val, by omega⟩ hA
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) hpw_l hpw_r

private lemma hsGrid_take_filterMap_eq {n w : ℕ} (A B : Fin n → Fin (2 ^ w))
    (q : ℕ) (hq : q ≤ n) :
    (((List.finRange (n ^ 2)).take (q * n)).filterMap fun idx ↦
        if hsMatchBit A B idx = 1 then some (n - 1 - idx.val % n) else none) =
      ((List.finRange n).take q).flatMap fun j ↦ matchRow A (B j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq_lt : q < n := by omega
    have htake_n : (List.finRange n).take (q + 1) =
        (List.finRange n).take q ++ [⟨q, hq_lt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]; simp
    have hidx_bound : ∀ r : Fin n, q * n + r.val < n ^ 2 := fun r ↦ by
      have hr := r.isLt; rw [sq]
      calc q * n + r.val < q * n + n := by omega
        _ = (q + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hq
    have htake_sq : (List.finRange (n ^ 2)).take ((q + 1) * n) =
        (List.finRange (n ^ 2)).take (q * n) ++
          (List.finRange n).map fun r : Fin n ↦ (⟨q * n + r.val, hidx_bound r⟩ : Fin (n ^ 2)) := by
      have hlen1 : ((List.finRange (n ^ 2)).take ((q + 1) * n)).length = (q + 1) * n := by
        rw [List.length_take, List.length_finRange, min_eq_left]
        rw [sq]; exact Nat.mul_le_mul_right n hq
      have hlen2 : ((List.finRange (n ^ 2)).take (q * n)).length = q * n := by
        rw [List.length_take, List.length_finRange, min_eq_left]
        rw [sq]; exact Nat.mul_le_mul_right n (by omega)
      have hlen_eq : ((List.finRange (n ^ 2)).take ((q + 1) * n)).length =
          ((List.finRange (n ^ 2)).take (q * n) ++
            (List.finRange n).map fun r : Fin n ↦
              (⟨q * n + r.val, hidx_bound r⟩ : Fin (n ^ 2))).length := by
        rw [hlen1, List.length_append, hlen2, List.length_map, List.length_finRange]; ring
      refine List.ext_getElem hlen_eq fun i h1 h2 ↦ ?_
      rw [List.getElem_take, List.getElem_finRange]
      by_cases hi : i < q * n
      · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_finRange]
      · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_finRange]
        exact Fin.ext (by simp only [Fin.val_cast]; rw [hlen2]; omega)
    rw [htake_sq, List.filterMap_append, ih (by omega), htake_n, List.flatMap_append,
      List.flatMap_singleton]
    congr 1
    rw [List.filterMap_map, matchRow_eq_filterMap_rev A (B ⟨q, hq_lt⟩)]
    refine List.filterMap_congr fun r _ ↦ ?_
    have hn_pos : 0 < n := by omega
    have hdiv : (q * n + r.val) / n = q := by
      rw [mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (q * n + r.val) % n = r.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    dsimp only [Function.comp_apply]
    rw [hsMatchBit_eq A B _ (by rw [hdiv]; exact hq_lt) (by omega)]
    simp only [hdiv, hmod]
    by_cases hA : A ⟨n - 1 - r.val, by omega⟩ = B ⟨q, hq_lt⟩ <;> simp [hA]

/-- Length of a 0/1-filtered prefix of `List.finRange N` equals `globPref bit k`. -/
theorem list_filterMap_bit_length {N : ℕ} {α : Type}
    (bit : Fin N → ℕ) (hbit : ∀ x, bit x = 0 ∨ bit x = 1) (val : Fin N → α)
    (k : ℕ) (hk : k ≤ N) :
    (((List.finRange N).take k).filterMap fun x ↦
        if bit x = 1 then some (val x) else none).length = globPref bit k := by
  induction k with
  | zero => simp [globPref_zero]
  | succ k ih =>
    have htk : (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]; simp
    have hgp : globPref bit (k + 1) = globPref bit k + bit ⟨k, hk⟩ := globPref_succ bit ⟨k, hk⟩
    rw [htk, List.filterMap_append, List.length_append, ih (by omega), hgp]
    rcases hbit ⟨k, hk⟩ with h0 | h1
    · simp [h0]
    · simp [h1]

/-- At any `x : Fin N` with `bit x = 1`, entry `globPref bit x.val` of the filtered list is `val x`.
-/
theorem list_filterMap_bit_getElem {N : ℕ} {α : Type}
    (bit : Fin N → ℕ) (hbit : ∀ x, bit x = 0 ∨ bit x = 1) (val : Fin N → α)
    (x : Fin N) (hx : bit x = 1) :
    ∃ hlt : globPref bit x.val <
        ((List.finRange N).filterMap fun y ↦ if bit y = 1 then some (val y) else none).length,
      ((List.finRange N).filterMap fun y ↦ if bit y = 1 then some (val y) else none)[
        globPref bit x.val]'hlt = val x := by
  have hsp : List.finRange N =
      (List.finRange N).take x.val ++ x :: (List.finRange N).drop (x.val + 1) := by
    have h1 := List.take_append_drop x.val (List.finRange N)
    have h2 : (List.finRange N).drop x.val =
        (List.finRange N)[x.val]'(by simp) :: (List.finRange N).drop (x.val + 1) :=
      List.drop_eq_getElem_cons (by simp)
    have h3 : (List.finRange N)[x.val]'(by simp) = x := Fin.ext (by simp)
    rw [h3] at h2; rw [← h2, h1]
  have hlen := list_filterMap_bit_length bit hbit val x.val (le_of_lt x.isLt)
  have hfm : ((List.finRange N).filterMap fun y ↦ if bit y = 1 then some (val y) else none) =
      (((List.finRange N).take x.val).filterMap fun y ↦
          if bit y = 1 then some (val y) else none) ++
        val x :: (((List.finRange N).drop (x.val + 1)).filterMap fun y ↦
          if bit y = 1 then some (val y) else none) := by
    conv_lhs => rw [hsp]
    rw [List.filterMap_append, List.filterMap_cons, hx]; simp
  refine ⟨by rw [hfm, List.length_append, List.length_cons, hlen]; omega, ?_⟩
  have hget : (((List.finRange N).filterMap fun y ↦ if bit y = 1 then some (val y) else none)[
      globPref bit x.val]'(by rw [hfm, List.length_append, List.length_cons, hlen]; omega)) =
    ((((List.finRange N).take x.val).filterMap fun y ↦ if bit y = 1 then some (val y) else none) ++
      val x :: (((List.finRange N).drop (x.val + 1)).filterMap fun y ↦
        if bit y = 1 then some (val y) else none))[globPref bit x.val]'(by
      rw [List.length_append, List.length_cons, hlen]; omega) := by congr 1
  rw [hget, List.getElem_append_right (by omega)]
  simp [hlen]

/-- Strict monotonicity of `globPref bit` after any position with `bit x = 1`. -/
theorem globPref_bit_strictMono_of_one {N : ℕ}
    (bit : Fin N → ℕ) (x y : Fin N) (hx : bit x = 1) (hxy : x < y) :
    globPref bit x.val < globPref bit y.val := by
  have h1 : globPref bit (x.val + 1) = globPref bit x.val + 1 := by
    rw [globPref_succ bit x, hx]
  have h2 : globPref bit (x.val + 1) ≤ globPref bit y.val := by
    rw [globPref_add_of_le bit (show x.val + 1 ≤ y.val from hxy)]; omega
  omega

/-- Every rank `r < globPref bit N` is achieved by some `x : Fin N` with `bit x = 1`. -/
theorem exists_bit_one_with_globPref {N : ℕ}
    (bit : Fin N → ℕ) (hbit : ∀ x, bit x = 0 ∨ bit x = 1)
    (r : ℕ) (hr : r < globPref bit N) :
    ∃ x : Fin N, bit x = 1 ∧ globPref bit x.val = r := by
  have haux : ∀ k ≤ N, r < globPref bit k → ∃ x : Fin N, x.val < k ∧ bit x = 1 ∧
      globPref bit x.val = r := by
    intro k
    induction k with
    | zero => intro _ h; rw [globPref_zero] at h; omega
    | succ k ih =>
      intro hk hlt
      have hgp : globPref bit (k + 1) = globPref bit k + bit ⟨k, hk⟩ := globPref_succ bit ⟨k, hk⟩
      by_cases hprev : r < globPref bit k
      · rcases ih (by omega) hprev with ⟨x, hxk, hbx, hgx⟩
        exact ⟨x, by omega, hbx, hgx⟩
      · rcases hbit ⟨k, hk⟩ with h0 | h1
        · omega
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, h1, by dsimp only; omega⟩
  rcases haux N le_rfl hr with ⟨x, _, hbx, hgx⟩
  exact ⟨x, hbx, hgx⟩

/-- `globPref (hsMatchBit A B) (q * n) = matchPrefixCount A B q` for all `q ≤ n`. -/
theorem globPref_hsMatchBit_mul {n w : ℕ} (A B : Fin n → Fin (2 ^ w))
    (q : ℕ) (hq : q ≤ n) :
    globPref (hsMatchBit A B) (q * n) = matchPrefixCount A B q := by
  have hlen := list_filterMap_bit_length (hsMatchBit A B) (hsMatchBit_zero_or_one A B)
    (fun idx : Fin (n ^ 2) ↦ n - 1 - idx.val % n) (q * n)
    (by rw [sq]; exact Nat.mul_le_mul_right n hq)
  rw [← hlen, hsGrid_take_filterMap_eq A B q hq, matchPrefixCount_eq]

/-- Filtering `List.finRange (n ^ 2)` by `hsMatchBit A B = 1` recovers `huntSzymanskiSeq A B`. -/
theorem hsGrid_all_filterMap_eq {n w : ℕ} (A B : Fin n → Fin (2 ^ w)) :
    ((List.finRange (n ^ 2)).filterMap fun idx ↦
        if hsMatchBit A B idx = 1 then some (n - 1 - idx.val % n) else none) =
      huntSzymanskiSeq A B := by
  have h := hsGrid_take_filterMap_eq A B n le_rfl
  rw [← sq, List.take_of_length_le (by simp),
    List.take_of_length_le (by simp), ← huntSzymanskiSeq_eq] at h
  exact h

end HuntSzymanskiGridMath

section HSGridBitProtocol

/-- Exact round count of `hsGridBitProto` at tree depth `L` and fanout schedule length `d`. -/
@[expose] def hsGridBitRounds (L d : ℕ) : ℕ :=
  2 * colSortRounds d + 4 * L + 32

/-- Equational formula for `hsGridBitRounds`. -/
theorem hsGridBitRounds_eq (L d : ℕ) :
    hsGridBitRounds L d = 2 * colSortRounds d + 4 * L + 32 := by rfl

/-- Exact local per-machine space bound of `hsGridBitProto`. -/
@[expose] def hsGridBitSpace (B L b : ℕ) : ℕ :=
  32 * ((L + 1) * B + 1) + 128 * b + 64

/-- `O_δ(1)`-round deterministic hotspot-free MPC protocol mapping
`packPair w (distArray b A) (distArray b B)` to `distArray b (hsMatchBit A B)`. -/
def hsGridBitProto (n b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let z := encodeNatWord w 0
  let rLook := colSortRounds cs.length + 2 * L + 13
  let h0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (aW, bW) := unpackPair mem
    let reqsA := (List.finRange (min b (n ^ 2 - u.val * b))).flatMap fun off ↦
      let idx := u.val * b + off.val
      [encodeNatWord w (n - 1 - idx % n), encodeNatWord w idx]
    packPair w (packPair w aW reqsA) bW
  let h1 : MPCProtocol m (Fin (2 ^ w)) :=
    (fwMultiLookupWVec 1 1 (by decide) (by decide) cs hcs1 B L b (2 * b) w).withSaved rLook
  let h2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (outAW, bW) := unpackPair mem
    let outA := decodeStream 2 (by decide) (WVec.ofList? 2) outAW
    let reqsB := outA.flatMap fun v ↦
      [encodeNatWord w ((v.toList.getD 0 z).val / n), v.toList.getD 0 z, v.toList.getD 1 z]
    packPair w bW reqsB
  let h3 : MPCProtocol m (Fin (2 ^ w)) :=
    fwMultiLookupWVec 1 2 (by decide) (by decide) cs hcs1 B L b (4 * b) w
  let h4 : MPCProtocol m (Fin (2 ^ w)) := routeWVecMap (k := 2) fun _ mem ↦
    let outB := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    outB.filterMap fun v ↦
      let idx := (v.toList.getD 0 z).val
      let bit := if v.toList.getD 1 z = v.toList.getD 2 z then 1 else 0
      if hdst : idx / b < m then
        some (⟨idx / b, hdst⟩, wvec2 (encodeNatWord w (idx % b)) (encodeNatWord w bit))
      else none
  let h5 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let msgs := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    (List.finRange (min b (n ^ 2 - u.val * b))).map fun off ↦
      match msgs.find? fun v ↦ decide ((v.toList.getD 0 z).val = off.val) with
      | some v => v.toList.getD 1 z
      | none => z
  h0.seq 1 (h1.seq (rLook + 2) (h2.seq 1 (h3.seq rLook (h4.seq 1 h5))))

private lemma wvec1_append_wvec1 {w : ℕ} (a b : Fin (2 ^ w)) :
    WVec.append (wvec1 a) (wvec1 b) = wvec2 a b :=
  WVec.ext (by simp [WVec.append_toList, wvec1_toList, wvec2_toList])

private lemma wvec2_append_wvec1 {w : ℕ} (a b c : Fin (2 ^ w)) :
    WVec.append (wvec2 a b) (wvec1 c) = wvec3 a b c :=
  WVec.ext (by simp [WVec.append_toList, wvec1_toList, wvec2_toList, wvec3_toList])

/-- Exact correctness and local space bound for `hsGridBitProto`. -/
theorem hsGridBit_correct_and_space {n b B L w : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b) (hmL : cs.prod ≤ B ^ L)
    (hn2 : n ^ 2 ≤ cs.prod * b) (hn1 : n + 1 ≤ cs.prod * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hS_w : hsGridBitSpace B L b < 2 ^ w) (hn2_w : n ^ 2 + 2 < 2 ^ w)
    (A Bseq : Fin n → Fin (2 ^ w)) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      packPair w (distArray b A u) (distArray b Bseq u)
    let Q := hsGridBitProto n b B L w cs hcs1
    let R := hsGridBitRounds L cs.length
    let S := hsGridBitSpace B L b
    (∀ u : Fin cs.prod, Q.run init R u =
      distArray b (fun idx : Fin (n ^ 2) ↦ encodeNatWord w (hsMatchBit A Bseq idx)) u) ∧
    Q.RespectsSpace init R S := by
  intro hcs1 init Q R S
  let m := cs.prod
  let z := encodeNatWord w 0
  let rLook := colSortRounds cs.length + 2 * L + 13
  have h1 : 1 < 2 ^ w := by omega
  have hn_le_mb : n ≤ m * b := by dsimp only [m]; omega
  have hn_lt_w : n < 2 ^ w := by
    have : n ≤ n ^ 2 ∨ n = 0 := by cases n with | zero => right; rfl | succ k => left; nlinarith
    omega
  have h2b_w : 2 * b < 2 ^ w := by dsimp only [S, hsGridBitSpace] at hS_w; omega
  have h4b_w : 4 * b < 2 ^ w := by dsimp only [S, hsGridBitSpace] at hS_w; omega
  have hdiv_sq : ∀ idx : Fin (n ^ 2), idx.val / b < m := fun idx ↦
    Nat.div_lt_of_lt_mul (mul_comm m b ▸ lt_of_lt_of_le idx.isLt hn2)
  have hmod_sq_w : ∀ idx : Fin (n ^ 2), idx.val % b < 2 ^ w := fun idx ↦
    lt_trans (Nat.mod_lt idx.val hb) (by omega)
  let h0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (aW, bW) := unpackPair mem
    let reqsA := (List.finRange (min b (n ^ 2 - u.val * b))).flatMap fun off ↦
      let idx := u.val * b + off.val
      [encodeNatWord w (n - 1 - idx % n), encodeNatWord w idx]
    packPair w (packPair w aW reqsA) bW
  let h1p : MPCProtocol m (Fin (2 ^ w)) :=
    (fwMultiLookupWVec 1 1 (by decide) (by decide) cs hcs1 B L b (2 * b) w).withSaved rLook
  let h2p : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (outAW, bW) := unpackPair mem
    let outA := decodeStream 2 (by decide) (WVec.ofList? 2) outAW
    let reqsB := outA.flatMap fun v ↦
      [encodeNatWord w ((v.toList.getD 0 z).val / n), v.toList.getD 0 z, v.toList.getD 1 z]
    packPair w bW reqsB
  let h3p : MPCProtocol m (Fin (2 ^ w)) :=
    fwMultiLookupWVec 1 2 (by decide) (by decide) cs hcs1 B L b (4 * b) w
  let emit4 : Fin m → List (Fin (2 ^ w)) → List (Fin m × WVec w 2) := fun _ mem ↦
    let outB := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    outB.filterMap fun v ↦
      let idx := (v.toList.getD 0 z).val
      let bit := if v.toList.getD 1 z = v.toList.getD 2 z then 1 else 0
      if hdst : idx / b < m then
        some (⟨idx / b, hdst⟩, wvec2 (encodeNatWord w (idx % b)) (encodeNatWord w bit))
      else none
  let h4p := routeWVecMap emit4
  let h5p : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let msgs := decodeStream 2 (by decide) (WVec.ofList? 2) mem
    (List.finRange (min b (n ^ 2 - u.val * b))).map fun off ↦
      match msgs.find? fun v ↦ decide ((v.toList.getD 0 z).val = off.val) with
      | some v => v.toList.getD 1 z
      | none => z
  have hda_wvec1 : ∀ (f : Fin n → Fin (2 ^ w)) (u : Fin m),
      (distArray b (fun i ↦ wvec1 (f i)) u).flatMap WVec.toList = distArray b f u := fun f u ↦ by
    have hmap : distArray b (fun i ↦ wvec1 (f i)) u = (distArray b f u).map wvec1 := by
      refine List.ext_getElem (by rw [List.length_map, distArray_length_min hb,
        distArray_length_min hb]) fun i h1' h2' ↦ ?_
      simp [distArray_eq_drop_take hb]
    rw [hmap, List.flatMap_map]
    induction distArray b f u with
    | nil => rfl
    | cons x tl ih => simp [wvec1_toList]
  -- Stage 0 (`h0`)
  let reqsA_f : Fin m → List (Fin n × WVec w 1) := fun u ↦
    (List.finRange (min b (n ^ 2 - u.val * b))).map fun off : Fin (min b (n ^ 2 - u.val * b)) ↦
      have hidx_lt : u.val * b + off.val < n ^ 2 := by have := off.isLt; omega
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0' ↦ by subst h0'; simp at hidx_lt
      (⟨n - 1 - (u.val * b + off.val) % n, by omega⟩,
        wvec1 (encodeNatWord w (u.val * b + off.val)))
  have hreqsA_len : ∀ u, (reqsA_f u).length ≤ b := fun u ↦ by
    dsimp only [reqsA_f]; rw [List.length_map, List.length_finRange]; exact min_le_left ..
  let lookA_in : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b (fun i ↦ wvec1 (A i)) u).flatMap WVec.toList)
      ((reqsA_f u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList)
  let st0 : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (lookA_in u) (distArray b Bseq u)
  have hh0_run : h0.run init 1 = st0 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st0, lookA_in]
    have ha_lt : (distArray b A u).length < 2 ^ w :=
      lt_of_le_of_lt (distArray_length_le hb A u) (by omega)
    rw [unpackPair_packPair ha_lt, hda_wvec1 A u]
    congr 2; dsimp only [reqsA_f]; rw [List.flatMap_map]
    refine List.flatMap_congr fun off _ ↦ ?_
    simp [wvec1_toList]
  have hh0_sp : h0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, S, hsGridBitSpace]; rw [packPair_length]
        have := distArray_length_le hb A u; have := distArray_length_le hb Bseq u; omega)
      (fun u ↦ by
        have h' := congrFun hh0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st0, lookA_in, S, hsGridBitSpace]
        rw [packPair_length, packPair_length, hda_wvec1 A u]
        have hfl_len : ((reqsA_f u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList).length =
            2 * (reqsA_f u).length := by
          rw [List.length_flatMap]
          have h2eq : ((reqsA_f u).map fun p ↦ (encodeNatWord w p.1.val :: p.2.toList).length) =
              (reqsA_f u).map fun _ ↦ 2 := List.map_congr_left fun p _ ↦ by
            simp only [List.length_cons, p.2.hlen]
          rw [h2eq, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
        have := distArray_length_le hb A u; have := distArray_length_le hb Bseq u
        have := hreqsA_len u; omega)
  -- Stage 1 (`h1p`)
  have hlookA := fwMultiLookupWVec_correct_and_space (kVal := 1) (kPay := 1)
    (B := B) (L := L) (b := b) (b_sort := 2 * b) (b_req := b) (w := w) (nT := n)
    (by decide) (by decide) hB hL hb (by omega) ⟨b, rfl⟩ (by omega) cs hcs hmL hn_le_mb
    h2 hL_w hB_w hn_lt_w h2b_w (by omega)
    (by dsimp only [S, hsGridBitSpace] at hS_w; omega)
    (fun i ↦ wvec1 (A i)) reqsA_f hreqsA_len
  let outA : Fin m → List (WVec w 2) := fun u ↦
    decodeStream 2 (by decide) (WVec.ofList? 2)
      ((fwMultiLookupWVec 1 1 (by decide) (by decide) cs hcs1 B L b (2 * b) w).run lookA_in rLook u)
  have houtA_len : ∀ u, (outA u).length ≤ 2 * b := fun u ↦ (hlookA.1 u).2
  have houtA_perm : ((List.finRange m).flatMap outA).Perm
      ((List.finRange (n ^ 2)).map fun idx : Fin (n ^ 2) ↦
        have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0' ↦ by
          subst h0'; exact Fin.elim0 (Fin.cast (by decide : 0 ^ 2 = 0) idx)
        wvec2 (encodeNatWord w idx.val) (A ⟨n - 1 - idx.val % n, by omega⟩)) := by
    refine hlookA.2.1.trans ?_
    have hreqs_flat : (List.finRange m).flatMap reqsA_f =
        List.ofFn fun idx : Fin (n ^ 2) ↦
          have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0' ↦ by
            subst h0'; exact Fin.elim0 (Fin.cast (by decide : 0 ^ 2 = 0) idx)
          (⟨n - 1 - idx.val % n, by omega⟩, wvec1 (encodeNatWord w idx.val)) := by
      have hda_eq : ∀ u : Fin m, reqsA_f u = distArray b (fun idx : Fin (n ^ 2) ↦
          have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0' ↦ by
            subst h0'; exact Fin.elim0 (Fin.cast (by decide : 0 ^ 2 = 0) idx)
          (⟨n - 1 - idx.val % n, by omega⟩, wvec1 (encodeNatWord w idx.val))) u := fun u ↦ by
        refine List.ext_getElem (by rw [List.length_map, List.length_finRange,
          distArray_length_min hb]) fun i h1' h2' ↦ ?_
        simp [reqsA_f, distArray_eq_drop_take hb]
      rw [List.flatMap_congr fun u _ ↦ hda_eq u]
      exact distArray_flatMap_eq hb hn2 _
    rw [hreqs_flat, List.ofFn_eq_map, List.map_map]
    refine List.Perm.of_eq (List.map_congr_left fun idx _ ↦ ?_)
    dsimp only [Function.comp_apply]
    exact wvec1_append_wvec1 ..
  have hh1_res := MPCProtocol.withSaved_run_and_space h1
    (by dsimp only [S, hsGridBitSpace] at hS_w; omega) hlookA.2.2 (distArray_length_le hb Bseq)
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((outA u).flatMap WVec.toList) (distArray b Bseq u)
  have hh1_run : h1p.run st0 (rLook + 2) = st1 := funext fun u ↦ by
    have h := hh1_res.1 u; rw [(hlookA.1 u).1] at h; exact h
  have hh1_sp : h1p.RespectsSpace st0 (rLook + 2) S :=
    MPCProtocol.respectsSpace_mono hh1_res.2 (by dsimp only [S, hsGridBitSpace]; omega)
  -- Stage 2 (`h2p`)
  have houtA_lt_sq : ∀ (u : Fin m) (v : WVec w 2), v ∈ outA u →
      (v.toList.getD 0 z).val < n ^ 2 := fun u v hv ↦ by
    have hmem : v ∈ (List.finRange m).flatMap outA :=
      List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hv⟩
    have hmem2 := houtA_perm.subset hmem
    rcases List.mem_map.mp hmem2 with ⟨idx, _, rfl⟩
    rw [wvec2_getD_0, encodeNatWord_val (lt_trans idx.isLt (by omega))]
    exact idx.isLt
  let reqsB_f : Fin m → List (Fin n × WVec w 2) := fun u ↦
    (outA u).attach.map fun ⟨v, hv⟩ ↦
      have hidx_lt : (v.toList.getD 0 z).val < n ^ 2 := houtA_lt_sq u v hv
      have hj_lt : (v.toList.getD 0 z).val / n < n :=
        Nat.div_lt_of_lt_mul (by rw [← sq]; exact hidx_lt)
      (⟨(v.toList.getD 0 z).val / n, hj_lt⟩, v)
  have hreqsB_len : ∀ u, (reqsB_f u).length ≤ 2 * b := fun u ↦ by
    dsimp only [reqsB_f]; rw [List.length_map, List.length_attach]; exact houtA_len u
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((distArray b (fun i ↦ wvec1 (Bseq i)) u).flatMap WVec.toList)
      ((reqsB_f u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList)
  have hh2_run : h2p.run st1 1 = st2 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st1, st2]
    have hlt : ((outA u).flatMap WVec.toList).length < 2 ^ w := by
      rw [length_flatMap_wvec]; have := houtA_len u; omega
    rw [unpackPair_packPair hlt, decodeStream_wvec (by decide), hda_wvec1 Bseq u]
    congr 1; dsimp only [reqsB_f]
    rw [List.flatMap_map]
    have hattach : ∀ (l : List (WVec w 2)) (f : WVec w 2 → List (Fin (2 ^ w))),
        (l.attach.flatMap fun x ↦ f x.1) = l.flatMap f := fun l f ↦ by
      rw [← List.flatMap_map]; simp
    have hcongr : (outA u).attach.flatMap (fun p : {x // x ∈ outA u} ↦
          encodeNatWord w ((p.1.toList.getD 0 z).val / n) :: p.1.toList) =
        (outA u).attach.flatMap fun p : {x // x ∈ outA u} ↦
          [encodeNatWord w ((p.1.toList.getD 0 z).val / n),
            p.1.toList.getD 0 z, p.1.toList.getD 1 z] := by
      refine List.flatMap_congr fun ⟨v, _⟩ _ ↦ ?_
      rcases v with ⟨vl, hvl⟩
      match vl, hvl with
      | [a0, a1], _ => rfl
    exact (hattach (outA u) (fun v ↦
      [encodeNatWord w ((v.toList.getD 0 z).val / n),
        v.toList.getD 0 z, v.toList.getD 1 z])).symm.trans hcongr.symm
  have hh2_sp : h2p.RespectsSpace st1 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st1, S, hsGridBitSpace]; rw [packPair_length, length_flatMap_wvec]
        have := houtA_len u; have := distArray_length_le hb Bseq u; omega)
      (fun u ↦ by
        have h' := congrFun hh2_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st2, S, hsGridBitSpace]; rw [packPair_length, hda_wvec1 Bseq u]
        have hfl_len : ((reqsB_f u).flatMap fun p ↦ encodeNatWord w p.1.val :: p.2.toList).length =
            3 * (reqsB_f u).length := by
          rw [List.length_flatMap]
          have h3eq : ((reqsB_f u).map fun p ↦ (encodeNatWord w p.1.val :: p.2.toList).length) =
              (reqsB_f u).map fun _ ↦ 3 := List.map_congr_left fun p _ ↦ by
            simp only [List.length_cons, p.2.hlen]
          rw [h3eq, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
        have := distArray_length_le hb Bseq u; have := hreqsB_len u; omega)
  -- Stage 3 (`h3p`)
  have hcs4b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 4 * b := fun c hc ↦
    ⟨(hcs c hc).1, by have := (hcs c hc).2; omega⟩
  have hlookB := fwMultiLookupWVec_correct_and_space (kVal := 1) (kPay := 2)
    (B := B) (L := L) (b := b) (b_sort := 4 * b) (b_req := 2 * b) (w := w) (nT := n)
    (by decide) (by decide) hB hL hb (by omega) ⟨2 * b, by omega⟩ (by omega) cs hcs4b hmL hn_le_mb
    h2 hL_w hB_w hn_lt_w h4b_w (by omega)
    (by dsimp only [S, hsGridBitSpace] at hS_w; omega)
    (fun i ↦ wvec1 (Bseq i)) reqsB_f hreqsB_len
  let outB : Fin m → List (WVec w 3) := fun u ↦
    decodeStream 3 (by decide) (WVec.ofList? 3)
      ((fwMultiLookupWVec 1 2 (by decide) (by decide) cs hcs1 B L b (4 * b) w).run st2 rLook u)
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (outB u).flatMap WVec.toList
  have houtB_len : ∀ u, (outB u).length ≤ 4 * b := fun u ↦ (hlookB.1 u).2
  have hh3_run : h3p.run st2 rLook = st3 := funext fun u ↦ (hlookB.1 u).1
  have hh3_sp : h3p.RespectsSpace st2 rLook S :=
    MPCProtocol.respectsSpace_mono hlookB.2.2 (by dsimp only [S, hsGridBitSpace]; omega)
  let fullGrid3 : Fin (n ^ 2) → WVec w 3 := fun idx ↦
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0' ↦ by
      subst h0'; exact Fin.elim0 (Fin.cast (by decide : 0 ^ 2 = 0) idx)
    have hj_lt : idx.val / n < n := Nat.div_lt_of_lt_mul (by rw [← sq]; exact idx.isLt)
    wvec3 (encodeNatWord w idx.val) (A ⟨n - 1 - idx.val % n, by omega⟩) (Bseq ⟨idx.val / n, hj_lt⟩)
  have houtB_perm : ((List.finRange m).flatMap outB).Perm
      ((List.finRange (n ^ 2)).map fullGrid3) := by
    refine hlookB.2.1.trans ?_
    have hmap_u : ∀ u : Fin m,
        ((reqsB_f u).map fun p ↦ WVec.append p.2 (wvec1 (Bseq p.1))) =
        (outA u).attach.map fun ⟨v, hv⟩ ↦
          have hj_lt : (v.toList.getD 0 z).val / n < n :=
            Nat.div_lt_of_lt_mul (by rw [← sq]; exact houtA_lt_sq u v hv)
          WVec.append v (wvec1 (Bseq ⟨(v.toList.getD 0 z).val / n, hj_lt⟩)) := fun u ↦ by
      dsimp only [reqsB_f]; rw [List.map_map]; rfl
    have hflat_B : ((List.finRange m).flatMap reqsB_f).map
        (fun p ↦ WVec.append p.2 (wvec1 (Bseq p.1))) =
        ((List.finRange m).flatMap outA).map fun v ↦
          if h : (v.toList.getD 0 z).val / n < n then
            WVec.append v (wvec1 (Bseq ⟨(v.toList.getD 0 z).val / n, h⟩))
          else WVec.append v (wvec1 z) := by
      rw [List.map_flatMap, List.map_flatMap]
      refine List.flatMap_congr fun u _ ↦ ?_
      rw [hmap_u u]
      have haux : ∀ (l : List (WVec w 2)) (hl : ∀ v ∈ l, (v.toList.getD 0 z).val / n < n),
          (l.attach.map fun ⟨v, hv⟩ ↦ WVec.append v (wvec1 (Bseq ⟨(v.toList.getD 0 z).val / n,
            hl v hv⟩))) =
          l.map fun v ↦
            if h : (v.toList.getD 0 z).val / n < n then
              WVec.append v (wvec1 (Bseq ⟨(v.toList.getD 0 z).val / n, h⟩))
            else WVec.append v (wvec1 z) := fun l hl ↦ by
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map]
          have ha := hl a (List.mem_cons_self ..)
          simp only [ha, ↓reduceDIte]
          congr 1
          exact ih fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)
      exact haux (outA u) fun v hv ↦ Nat.div_lt_of_lt_mul (by rw [← sq]; exact houtA_lt_sq u v hv)
    rw [hflat_B]
    refine (houtA_perm.map _).trans ?_
    rw [List.map_map]
    refine List.Perm.of_eq (List.map_congr_left fun idx _ ↦ ?_)
    dsimp only [Function.comp_apply, fullGrid3]
    have h0val : (wvec2 (encodeNatWord w idx.val) (A ⟨n - 1 - idx.val % n, by
        have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0' ↦ by
          subst h0'; exact Fin.elim0 (Fin.cast (by decide : 0 ^ 2 = 0) idx)
        omega⟩)).toList.getD 0 z = encodeNatWord w idx.val := wvec2_getD_0 ..
    have hj_lt : idx.val / n < n := Nat.div_lt_of_lt_mul (by rw [← sq]; exact idx.isLt)
    have hidx_w : idx.val < 2 ^ w := lt_trans idx.isLt (by omega)
    rw [h0val, encodeNatWord_val hidx_w]
    simp only [hj_lt, ↓reduceDIte]
    exact wvec2_append_wvec1 ..
  -- Stage 4 (`h4p`) & Stage 5 (`h5p`)
  let recv4 : Fin m → List (WVec w 2) := fun v ↦
    (List.finRange m).flatMap fun u ↦
      (emit4 u (st3 u)).filterMap fun p ↦ if p.1 = v then some p.2 else none
  let f4 : WVec w 3 → Option (Fin m × WVec w 2) := fun v ↦
    let idx := (v.toList.getD 0 z).val
    let bit := if v.toList.getD 1 z = v.toList.getD 2 z then 1 else 0
    if hdst : idx / b < m then
      some (⟨idx / b, hdst⟩, wvec2 (encodeNatWord w (idx % b)) (encodeNatWord w bit))
    else none
  have hemit4_eq : ∀ u, emit4 u (st3 u) = (outB u).filterMap f4 := fun u ↦ by
    dsimp only [emit4, st3, f4]; rw [decodeStream_wvec (by decide)]
  have hrecv4_perm : ∀ v : Fin m,
      (recv4 v).Perm
        ((List.finRange (n ^ 2)).filterMap fun idx : Fin (n ^ 2) ↦
          if idx.val / b = v.val then
            some (wvec2 (encodeNatWord w (idx.val % b)) (encodeNatWord w (hsMatchBit A Bseq idx)))
          else none) := fun v ↦ by
    have h1' : recv4 v =
        ((List.finRange m).flatMap outB).filterMap fun q ↦
          (f4 q).bind fun p ↦ if p.1 = v then some p.2 else none := by
      dsimp only [recv4]; simp_rw [hemit4_eq]
      rw [List.filterMap_flatMap]
      refine List.flatMap_congr fun u _ ↦ ?_
      induction outB u with
      | nil => rfl
      | cons a t ih =>
        rw [List.filterMap_cons, List.filterMap_cons]
        cases hfa : f4 a with
        | none => exact ih
        | some p => simp only [Option.bind_some, List.filterMap_cons, ih]
    rw [h1']
    refine (houtB_perm.filterMap _).trans ?_
    rw [List.filterMap_map]
    refine List.Perm.of_eq (List.filterMap_congr fun idx _ ↦ ?_)
    dsimp only [Function.comp_apply, f4, fullGrid3]
    rw [wvec3_getD_0, wvec3_getD_1, wvec3_getD_2, encodeNatWord_val (lt_trans idx.isLt (by omega))]
    have hj_lt : idx.val / n < n := Nat.div_lt_of_lt_mul (by rw [← sq]; exact idx.isLt)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0' ↦ by
      subst h0'; exact Fin.elim0 (Fin.cast (by decide : 0 ^ 2 = 0) idx)
    rw [hsMatchBit_eq A Bseq idx hj_lt (by omega)]
    simp only [hdiv_sq idx, ↓reduceDIte, Option.bind_some, Fin.ext_iff]
  have hrecv4_len : ∀ v : Fin m, (recv4 v).length ≤ b := fun v ↦ by
    rw [(hrecv4_perm v).length_eq]
    have hkey : ((List.finRange (n ^ 2)).filterMap fun idx : Fin (n ^ 2) ↦
        if idx.val / b = v.val then
          some (wvec2 (encodeNatWord w (idx.val % b)) (encodeNatWord w (hsMatchBit A Bseq idx)))
        else none).length =
      ((List.finRange (n ^ 2)).filterMap fun idx : Fin (n ^ 2) ↦
        if idx.val / b = v.val then
          some (⟨idx.val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).length := by
      generalize List.finRange (n ^ 2) = l
      induction l with | nil => rfl | cons a t ih =>
        simp only [List.filterMap_cons]; split_ifs <;> simp [ih]
    rw [hkey]
    have hnd : ((List.finRange (n ^ 2)).filterMap fun idx : Fin (n ^ 2) ↦
        if idx.val / b = v.val then
          some (⟨idx.val % b, Nat.mod_lt _ hb⟩ : Fin b)
        else none).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
      intro x y a hx hy
      split_ifs at hx with h1' <;> [skip; cases hx]
      split_ifs at hy with h2' <;> [skip; cases hy]
      have hmod : x.val % b = y.val % b :=
        congrArg Fin.val ((Option.some.inj hx).trans (Option.some.inj hy).symm)
      exact Fin.ext (by rw [← Nat.div_add_mod' x.val b, ← Nat.div_add_mod' y.val b, h1', h2', hmod])
    have hle := hnd.length_le_card
    simpa using hle
  have hh4_run : h4p.run st3 1 = fun v ↦ (recv4 v).flatMap WVec.toList :=
    funext fun v ↦ routeWVecMap_run emit4 st3 v
  have hh4_sp : h4p.RespectsSpace st3 1 S :=
    routeWVecMap_respectsSpace emit4 st3 S
      (fun u ↦ by
        dsimp only [st3, S, hsGridBitSpace]; rw [length_flatMap_wvec]; have := houtB_len u; omega)
      (fun u ↦ by
        rw [hemit4_eq u]; dsimp only [S, hsGridBitSpace]
        have := le_trans (List.length_filterMap_le f4 _) (houtB_len u); omega)
      (fun v ↦ by
        change 2 * (recv4 v).length ≤ S; dsimp only [S, hsGridBitSpace]
        have := hrecv4_len v; omega)
  let st5 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    distArray b (fun idx : Fin (n ^ 2) ↦ encodeNatWord w (hsMatchBit A Bseq idx)) u
  have hh5_run : h5p.run (fun v ↦ (recv4 v).flatMap WVec.toList) 1 = st5 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep, decodeStream_wvec (by decide)]
    dsimp only [st5]
    refine List.ext_getElem (by rw [List.length_map, List.length_finRange,
      distArray_length_min hb]) fun i h1' h2' ↦ ?_
    have hi_min : i < min b (n ^ 2 - u.val * b) := by simpa using h1'
    have hi_b : i < b := lt_of_lt_of_le hi_min (min_le_left ..)
    let idx : Fin (n ^ 2) := ⟨u.val * b + i, by omega⟩
    have hmul : u.val * b + i = b * u.val + i := by ring
    have hdiv_idx : idx.val / b = u.val := by
      change (u.val * b + i) / b = u.val
      rw [hmul, Nat.mul_add_div hb, Nat.div_eq_of_lt hi_b, add_zero]
    have hmod_idx : idx.val % b = i := by
      change (u.val * b + i) % b = i
      rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_b]
    simp only [List.getElem_map, List.getElem_finRange, distArray_eq_drop_take hb,
      List.getElem_take, List.getElem_drop, List.getElem_ofFn, Fin.val_cast]
    cases hf : (recv4 u).find? (fun v ↦ decide ((v.toList.getD 0 z).val = i)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf
      have hmem :
          wvec2 (encodeNatWord w i) (encodeNatWord w (hsMatchBit A Bseq idx)) ∈ recv4 u := by
        rw [(hrecv4_perm u).mem_iff, List.mem_filterMap]
        exact ⟨idx, List.mem_finRange _, by simp [hdiv_idx, hmod_idx]⟩
      have hfalse := hnone _ hmem
      rw [wvec2_getD_0, encodeNatWord_val (lt_trans hi_b (by omega))] at hfalse
      simp at hfalse
    | some v =>
      have hv_mem := List.mem_of_find?_eq_some hf
      have hv_p : (v.toList.getD 0 z).val = i := by simpa using List.find?_some hf
      rw [(hrecv4_perm u).mem_iff, List.mem_filterMap] at hv_mem
      rcases hv_mem with ⟨y, _, hy⟩
      split_ifs at hy with hdy
      have hv_eq := Option.some.inj hy
      rw [← hv_eq, wvec2_getD_0, encodeNatWord_val (hmod_sq_w y)] at hv_p
      have hy_eq : y = idx := Fin.ext (by
        dsimp only [idx]; rw [← Nat.div_add_mod' y.val b, hdy, hv_p])
      subst hy_eq; dsimp only []; rw [← hv_eq, wvec2_getD_1]
  have hh5_sp : h5p.RespectsSpace (fun v ↦ (recv4 v).flatMap WVec.toList) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [length_flatMap_wvec]; dsimp only [S, hsGridBitSpace]; have := hrecv4_len u; omega)
      (fun u ↦ by
        have h' := congrFun hh5_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st5, S, hsGridBitSpace]
        have := distArray_length_le hb (fun idx ↦
          encodeNatWord w (hsMatchBit A Bseq idx)) u; omega)
  have hR_eq : R = 1 + ((rLook + 2) + (1 + (rLook + (1 + 1)))) := by
    dsimp only [R, hsGridBitRounds, rLook]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; dsimp only [Q]; unfold hsGridBitProto
    change (h0.seq 1 (h1p.seq (rLook + 2) (h2p.seq 1 (h3p.seq rLook (h4p.seq 1 h5p))))).run
      init _ u = _
    rw [MPCProtocol.run_seq, hh0_run, MPCProtocol.run_seq, hh1_run, MPCProtocol.run_seq, hh2_run,
      MPCProtocol.run_seq, hh3_run, MPCProtocol.run_seq, hh4_run, hh5_run]
  · rw [hR_eq]; dsimp only [Q]; unfold hsGridBitProto
    change (h0.seq 1 (h1p.seq (rLook + 2) (h2p.seq 1 (h3p.seq rLook
      (h4p.seq 1 h5p))))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hh0_sp ?_; rw [hh0_run]
    refine MPCProtocol.respectsSpace_seq hh1_sp ?_; rw [hh1_run]
    refine MPCProtocol.respectsSpace_seq hh2_sp ?_; rw [hh2_run]
    refine MPCProtocol.respectsSpace_seq hh3_sp ?_; rw [hh3_run]
    refine MPCProtocol.respectsSpace_seq hh4_sp ?_; rw [hh4_run]
    exact hh5_sp

end HSGridBitProtocol

end Papers.arxiv_2404_13486
