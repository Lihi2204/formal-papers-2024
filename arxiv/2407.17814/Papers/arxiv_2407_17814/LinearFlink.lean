module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.LinearComTrie
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Integer-Alphabet Aho–Corasick Automaton & Static APSP (Theorems 1, 4 & Corollary 1)

This module completes the linear-time integer-alphabet (`σ ≤ (n + 1)^c`) construction of
`AC(𝒮)`, `ComTrie(𝒮)`, and `des`, and proves the integer-alphabet branches of Theorem 1,
Theorem 4, and Corollary 1 (`main.tex:448–456, 663–723`):

* `lcpLen_min_between`: range-minimum property of `lcpLen` along suffix-sorted order.
* `computeLinearFlinks`: computes exact Aho–Corasick failure links in `O(n)` time via DC3 +
  Kasai LCP on the reversed sentinel-concatenated text followed by a single left-to-right monotone
  stack scan (`≤ 3 * (n + k)` stack operations).
* `buildLinearStaticIndex`: assembles a valid `O(n)`-space `StaticAPSPIndex (Fin σ) S` in
  `O((c + 1) * n)` elementary RAM operations.
* `theo_AC_const_integer` (Theorem 1, integer alphabet), `theo_static_integer` (Theorem 4,
  integer alphabet), and `coro_static_length_integer` (Corollary 1, integer alphabet).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Section 1: LCP Range-Minimum Lemma and Reversed Sentinel Concatenation -/

section ReversedLCP

private theorem totalLen_map_reverse (L : List (List ℕ)) :
    totalLen (L.map List.reverse) = totalLen L := by
  induction L with
  | nil => simp
  | cons s rest ih => simp [ih]

/-- Range-minimum property of `lcpLen`: if `a < b < c` in suffix lexicographic order on a positive
array `T`, then `lcpLen T a c = min (lcpLen T a b) (lcpLen T b c)`. -/
theorem lcpLen_min_between {T : Array ℕ} (hpos : AllPos T) {a b c : ℕ}
    (_ha : a < T.size) (_hb : b < T.size) (_hc : c < T.size)
    (hab : suffixLt T a b) (hbc : suffixLt T b c) :
    lcpLen T a c = min (lcpLen T a b) (lcpLen T b c) := by
  have hle_both := lcpLen_le_of_suffixLt hpos hab hbc
  have hle_min : lcpLen T a c ≤ min (lcpLen T a b) (lcpLen T b c) :=
    le_min hle_both.1 hle_both.2
  have hge_min : min (lcpLen T a b) (lcpLen T b c) ≤ lcpLen T a c := by
    by_contra hlt
    have hlt' : lcpLen T a c < min (lcpLen T a b) (lcpLen T b c) := by omega
    have hmab := (lcpLen_spec T a b).1 (lcpLen T a c) (lt_of_lt_of_le hlt' (Nat.min_le_left _ _))
    have hmbc := (lcpLen_spec T b c).1 (lcpLen T a c) (lt_of_lt_of_le hlt' (Nat.min_le_right _ _))
    rcases (lcpLen_spec T a c).2 with h1 | h2 | h3
    · omega
    · omega
    · exact h3 (hmab.2.2.trans hmbc.2.2)
  omega

/-- Remaining-length table for `concatWithSentinels (L.map List.reverse)`: for each string `s`,
emits `[s.length, s.length - 1, ..., 1, 0]`. -/
def remLenList : List (List ℕ) → List ℕ
  | [] => []
  | s :: rest => (List.range (s.length + 1)).reverse ++ remLenList rest

theorem remLenList_length (L : List (List ℕ)) :
    (remLenList L).length = totalLen L + L.length := by
  induction L with
  | nil => simp [remLenList]
  | cons s rest ih => simp [remLenList, ih]; omega

/-- Array version of `remLenList`. -/
def remLenArr (L : List (List ℕ)) : Array ℕ :=
  (remLenList L).toArray

theorem remLenArr_size (L : List (List ℕ)) :
    (remLenArr L).size = totalLen L + L.length := by
  rw [remLenArr, List.size_toArray, remLenList_length]

theorem remLenList_getElem (L : List (List ℕ)) (i : ℕ) (hi : i < L.length)
    (m : ℕ) (hm : m ≤ L[i].length) :
    (remLenList L)[(blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) +
        (L[i].length - m)]'(by
        rw [remLenList_length]
        have := blockStarts_getElem_add_le 0 L i hi
        omega) = m := by
  induction L generalizing i with
  | nil => simp at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [remLenList, blockStarts_cons, List.getElem_cons_zero, Nat.zero_add] at hm ⊢
      have hlt : s.length - m < ((List.range (s.length + 1)).reverse).length := by simp; omega
      rw [List.getElem_append_left hlt, List.getElem_reverse]
      simp only [List.length_range, List.getElem_range]
      omega
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hsh : blockStarts (0 + s.length + 1) rest =
          (blockStarts 0 rest).map (· + (s.length + 1)) := by
        simpa [Nat.add_assoc] using blockStarts_shift 0 (s.length + 1) rest
      simp only [remLenList, blockStarts_cons, List.getElem_cons_succ, hsh,
        List.getElem_map] at hm ⊢
      have hge : ((List.range (s.length + 1)).reverse).length ≤
          (blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') + (s.length + 1) +
            ((rest[i']'hi').length - m) := by
        simp; omega
      rw [List.getElem_append_right hge]
      have hsub : (blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') +
          (s.length + 1) + ((rest[i']'hi').length - m) -
          ((List.range (s.length + 1)).reverse).length =
          (blockStarts 0 rest)[i']'(by rw [blockStarts_length]; exact hi') +
            ((rest[i']'hi').length - m) := by
        simp; omega
      simp only [hsub]
      exact ih i' hi' hm

/-- Every position `p < totalLen L + L.length` uniquely decomposes as
`p = (blockStarts 0 L)[i] + (L[i].length - m)` for some `i < L.length` and `m ≤ L[i].length`. -/
theorem revPos_exists_decomp (L : List (List ℕ)) (p : ℕ) (hp : p < totalLen L + L.length) :
    ∃ (i : ℕ) (hi : i < L.length) (m : ℕ) (_hm : m ≤ L[i].length),
      p = (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m) := by
  induction L generalizing p with
  | nil => simp at hp
  | cons s rest ih =>
    by_cases hlt : p ≤ s.length
    · refine ⟨0, Nat.succ_pos _, s.length - p, by simp, ?_⟩
      simp only [blockStarts_cons, List.getElem_cons_zero]
      omega
    · have hp' : p - (s.length + 1) < totalLen rest + rest.length := by
        simp only [totalLen_cons, List.length_cons] at hp; omega
      obtain ⟨i', hi', m, hm, heq⟩ := ih (p - (s.length + 1)) hp'
      refine ⟨i' + 1, Nat.succ_lt_succ hi', m, by simpa using hm, ?_⟩
      have hsh : blockStarts (0 + s.length + 1) rest =
          (blockStarts 0 rest).map (· + (s.length + 1)) := by
        simpa [Nat.add_assoc] using blockStarts_shift 0 (s.length + 1) rest
      simp only [blockStarts_cons, List.getElem_cons_succ, hsh, List.getElem_map]
      omega

/-- Uniqueness of the `(i, m)` block decomposition for any position `p`. -/
theorem revPos_decomp_unique (L : List (List ℕ)) {i j m₁ m₂ : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hm₁ : m₁ ≤ L[i].length) (hm₂ : m₂ ≤ L[j].length)
    (heq : (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m₁) =
      (blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj) + (L[j].length - m₂)) :
    i = j ∧ m₁ = m₂ := by
  have hij : i = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := blockStarts_mono 0 L i j hi hj hlt; omega
    · have := blockStarts_mono 0 L j i hj hi hgt; omega
  subst hij
  exact ⟨rfl, by omega⟩

/-- Character access in `T_rev = concatWithSentinels (L.map List.reverse)` at a position
`p = starts[i] + (|L[i]| - m)` for offset `t < m` yields `((L[i].take m).reverse)[t] + L.length`. -/
theorem charAt_rev_take (L : List (List ℕ)) (i : ℕ) (hi : i < L.length)
    (m : ℕ) (hm : m ≤ L[i].length) (t : ℕ) (ht : t < m) :
    let T_rev := concatWithSentinels (L.map List.reverse)
    let p := (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m)
    charAt T_rev (p + t) =
      ((L[i].take m).reverse)[t]'(by simp; omega) + L.length := by
  dsimp only
  set Lr := L.map List.reverse
  set T_rev := concatWithSentinels Lr
  have hi_r : i < Lr.length := by simp [Lr, hi]
  have hlen_r : Lr[i].length = L[i].length := by simp [Lr]
  have hst_r : (blockStarts 0 Lr)[i]'(by rw [blockStarts_length]; exact hi_r) =
      (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) := by
    simp only [Lr, blockStarts_map_reverse]
  have hp_lt : (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m) +
      t < T_rev.size := by
    rw [concatWithSentinels_size, ← hst_r]
    have := blockStarts_getElem_add_le 0 Lr i hi_r
    omega
  rw [charAt_of_lt hp_lt]
  have hch := concatListAux_getElem_char Lr.length 0 Lr i hi_r (L[i].length - m + t) (by omega)
  have hidx_eq : (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) +
      (L[i].length - m) + t =
      (blockStarts 0 Lr)[i]'(by rw [blockStarts_length]; exact hi_r) + (L[i].length - m + t) := by
    rw [hst_r]; omega
  have hget : T_rev[(blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) +
      (L[i].length - m) + t]'hp_lt = Lr[i][L[i].length - m + t]'(by omega) + Lr.length := by
    rw [concatWithSentinels_getElem Lr _ hp_lt]
    rw [show (concatListAux Lr.length 0 Lr)[(blockStarts 0 L)[i]'(
        by rw [blockStarts_length]; exact hi) + (L[i].length - m) + t]'(by
          rwa [concatListAux_length, ← concatWithSentinels_size]) =
        (concatListAux Lr.length 0 Lr)[(blockStarts 0 Lr)[i]'(
          by rw [blockStarts_length]; exact hi_r) + (L[i].length - m + t)]'(by
          rw [concatListAux_length]; have := blockStarts_getElem_add_le 0 Lr i hi_r; omega) by
        congr 1]
    exact hch
  rw [hget]
  simp only [Lr, List.length_map, List.getElem_map, List.getElem_reverse, List.length_take,
    Nat.min_eq_left hm, List.getElem_take]
  congr 1
  congr 1
  omega

/-- Sentinel access in `T_rev = concatWithSentinels (L.map List.reverse)` at offset `m` from
`p = starts[i] + (|L[i]| - m)` equals `i + 1`. -/
theorem charAt_rev_sentinel (L : List (List ℕ)) (i : ℕ) (hi : i < L.length)
    (m : ℕ) (hm : m ≤ L[i].length) :
    let T_rev := concatWithSentinels (L.map List.reverse)
    let p := (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m)
    charAt T_rev (p + m) = i + 1 := by
  dsimp only
  set Lr := L.map List.reverse
  set T_rev := concatWithSentinels Lr
  have hi_r : i < Lr.length := by simp [Lr, hi]
  have hlen_r : Lr[i].length = L[i].length := by simp [Lr]
  have hst_r : (blockStarts 0 Lr)[i]'(by rw [blockStarts_length]; exact hi_r) =
      (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) := by
    simp only [Lr, blockStarts_map_reverse]
  have hp_lt : (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m) +
      m < T_rev.size := by
    rw [concatWithSentinels_size, ← hst_r]
    have := blockStarts_getElem_add_le 0 Lr i hi_r
    omega
  rw [charAt_of_lt hp_lt]
  have hsent := concatListAux_getElem_sentinel Lr.length 0 Lr i hi_r
  have hidx_eq : (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) +
      (L[i].length - m) + m =
      (blockStarts 0 Lr)[i]'(by rw [blockStarts_length]; exact hi_r) + Lr[i].length := by
    rw [hst_r, hlen_r]; omega
  rw [concatWithSentinels_getElem Lr _ hp_lt]
  rw [show (concatListAux Lr.length 0 Lr)[(blockStarts 0 L)[i]'(
      by rw [blockStarts_length]; exact hi) + (L[i].length - m) + m]'(by
        rwa [concatListAux_length, ← concatWithSentinels_size]) =
      (concatListAux Lr.length 0 Lr)[(blockStarts 0 Lr)[i]'(
        by rw [blockStarts_length]; exact hi_r) + Lr[i].length]'(by
        rw [concatListAux_length]; have := blockStarts_getElem_add_le 0 Lr i hi_r; omega) by
      congr 1]
  simpa using hsent

/-- Distinct positions `q ≠ p` in `T_rev` cannot match past either sentinel, so
`lcpLen T_rev q p ≤ min m' m`. -/
theorem lcpLen_rev_le_remLen (L : List (List ℕ)) (hpos : ∀ s ∈ L, ∀ a ∈ s, 1 ≤ a)
    {i j m m' : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hm : m ≤ L[i].length) (hm' : m' ≤ L[j].length)
    (hne : (blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj) + (L[j].length - m') ≠
      (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m)) :
    let T_rev := concatWithSentinels (L.map List.reverse)
    let p := (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m)
    let q := (blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj) + (L[j].length - m')
    lcpLen T_rev q p ≤ min m' m := by
  dsimp only
  set Lr := L.map List.reverse
  set T_rev := concatWithSentinels Lr
  set p := (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m)
  set q := (blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj) + (L[j].length - m')
  obtain ⟨heq, _⟩ := lcpLen_spec T_rev q p
  by_contra hgt
  have hlt_min : min m' m < lcpLen T_rev q p := by omega
  have hch_eq := (heq (min m' m) hlt_min).2.2
  rcases lt_trichotomy m' m with hlt | heqm | hgt'
  · rw [Nat.min_eq_left (le_of_lt hlt)] at hch_eq
    rw [charAt_rev_sentinel L j hj m' hm', charAt_rev_take L i hi m hm m' hlt] at hch_eq
    have ha_pos : 1 ≤ ((L[i].take m).reverse)[m']'(by simp; omega) :=
      hpos L[i] (List.getElem_mem hi) _
        (List.mem_of_mem_take (List.mem_reverse.mp (List.getElem_mem _)))
    omega
  · rw [Nat.min_eq_left (le_of_eq heqm)] at hch_eq
    rw [charAt_rev_sentinel L j hj m' hm', heqm, charAt_rev_sentinel L i hi m hm] at hch_eq
    have hij : j = i := by omega
    subst hij
    apply hne
    dsimp only [p, q]
    rw [heqm]
  · rw [Nat.min_eq_right (le_of_lt hgt')] at hch_eq
    rw [charAt_rev_take L j hj m' hm' m hgt', charAt_rev_sentinel L i hi m hm] at hch_eq
    have ha_pos : 1 ≤ ((L[j].take m').reverse)[m]'(by simp; omega) :=
      hpos L[j] (List.getElem_mem hj) _
        (List.mem_of_mem_take (List.mem_reverse.mp (List.getElem_mem _)))
    omega

/-- **Fundamental Suffix-Array / LCP Characterization for Reversed Prefixes**:
For `1 ≤ m' < m`, `L[j].take m'` is a proper suffix of `L[i].take m` if and only if
the corresponding reversed position `q` precedes `p` in `T_rev`'s suffix order AND
`m' ≤ lcpLen T_rev q p`. -/
theorem rev_take_suffix_iff (L : List (List ℕ)) (hpos : ∀ s ∈ L, ∀ a ∈ s, 1 ≤ a)
    {i j m m' : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hm : m ≤ L[i].length) (hm' : m' ≤ L[j].length) (hlt : m' < m) :
    let T_rev := concatWithSentinels (L.map List.reverse)
    let p := (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m)
    let q := (blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj) + (L[j].length - m')
    L[j].take m' <:+ L[i].take m ↔ suffixLt T_rev q p ∧ m' ≤ lcpLen T_rev q p := by
  dsimp only
  set Lr := L.map List.reverse
  set T_rev := concatWithSentinels Lr
  set p := (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m)
  set q := (blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj) + (L[j].length - m')
  have hTsz : T_rev.size = totalLen L + L.length := by
    rw [concatWithSentinels_size, totalLen_map_reverse, List.length_map]
  have hp_lt : p + m < T_rev.size := by
    have := blockStarts_getElem_add_le 0 L i hi; omega
  have hq_lt : q + m' < T_rev.size := by
    have := blockStarts_getElem_add_le 0 L j hj; omega
  obtain ⟨hlcp_eq, hlcp_stop⟩ := lcpLen_spec T_rev q p
  have hsuff_rev : L[j].take m' <:+ L[i].take m ↔
      ∀ t (ht : t < m'),
        ((L[j].take m').reverse)[t]'(by simp; omega) =
          ((L[i].take m).reverse)[t]'(by simp; omega) := by
    rw [← List.reverse_prefix]
    constructor
    · rintro ⟨tail, htail⟩ t ht
      have h1 : ((L[j].take m').reverse ++ tail)[t]'(by simp; omega) =
          ((L[j].take m').reverse)[t]'(by simp; omega) :=
        List.getElem_append_left (by simp; omega)
      simpa [htail] using h1.symm
    · intro hall
      refine ⟨((L[i].take m).reverse).drop m', ?_⟩
      refine List.ext_getElem (by simp; omega) fun t ht1 ht2 => ?_
      by_cases htm : t < m'
      · rw [List.getElem_append_left (by simp; omega)]
        exact hall t htm
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_reverse, List.length_take, Nat.min_eq_left hm', List.getElem_drop]
        congr 1; omega
  rw [hsuff_rev]
  constructor
  · intro hall
    have hchar_eq : ∀ t < m', charAt T_rev (q + t) = charAt T_rev (p + t) := by
      intro t ht
      rw [charAt_rev_take L j hj m' hm' t ht, charAt_rev_take L i hi m hm t (by omega), hall t ht]
    have hchar_lt : charAt T_rev (q + m') < charAt T_rev (p + m') := by
      rw [charAt_rev_sentinel L j hj m' hm', charAt_rev_take L i hi m hm m' hlt]
      have ha_pos : 1 ≤ ((L[i].take m).reverse)[m']'(by simp; omega) :=
        hpos L[i] (List.getElem_mem hi) _
          (List.mem_of_mem_take (List.mem_reverse.mp (List.getElem_mem _)))
      omega
    refine ⟨(suffixLt_iff_exists T_rev q p).mpr ⟨m', hchar_eq, hchar_lt⟩, ?_⟩
    by_contra hlt_l
    rcases hlcp_stop with h1 | h2 | h3
    · omega
    · omega
    · exact h3 (hchar_eq (lcpLen T_rev q p) (by omega))
  · rintro ⟨_, hle⟩ t ht
    have hch := (hlcp_eq t (by omega)).2.2
    rw [charAt_rev_take L j hj m' hm' t ht, charAt_rev_take L i hi m hm t (by omega)] at hch
    omega

/-- Equal-length reversed-prefix equality from `lcpLen ≥ m`: if `m' = m` and `m ≤ lcpLen T_rev q p`,
then `L[j].take m' = L[i].take m`. -/
theorem rev_take_eq_of_le_lcpLen (L : List (List ℕ))
    {i j m : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hm_i : m ≤ L[i].length) (hm_j : m ≤ L[j].length)
    (hle : m ≤ lcpLen (concatWithSentinels (L.map List.reverse))
      ((blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj) + (L[j].length - m))
      ((blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m))) :
    L[j].take m = L[i].take m := by
  set Lr := L.map List.reverse
  set T_rev := concatWithSentinels Lr
  set p := (blockStarts 0 L)[i]'(by rw [blockStarts_length]; exact hi) + (L[i].length - m)
  set q := (blockStarts 0 L)[j]'(by rw [blockStarts_length]; exact hj) + (L[j].length - m)
  obtain ⟨hlcp_eq, _⟩ := lcpLen_spec T_rev q p
  apply List.reverse_injective
  refine List.ext_getElem (by simp; omega) fun t ht1 ht2 => ?_
  have htm : t < m := by simp only [List.length_reverse, List.length_take] at ht1; omega
  have hch := (hlcp_eq t (by omega)).2.2
  rw [charAt_rev_take L j hj m hm_j t htm, charAt_rev_take L i hi m hm_i t htm] at hch
  omega

end ReversedLCP

/-! ## Section 2: Linear-Time Monotone Stack for Aho–Corasick Failure Links -/

section MonotoneStack

/-- Pop stack entries `(v, d)` with `L < d`, returning `(remainingStack, ops)`. -/
def popGt (L : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ
  | [] => ([], 1)
  | (v, d) :: rest =>
    if L < d then
      let (stk', c) := popGt L rest
      (stk', c + 1)
    else ((v, d) :: rest, 1)

private theorem popGt_spec (L : ℕ) (stk : List (ℕ × ℕ))
    (hdec : stk.Pairwise (fun a b => b.2 < a.2)) :
    let (stk', c) := popGt L stk
    stk'.Pairwise (fun a b => b.2 < a.2) ∧
    (∀ x, x ∈ stk' ↔ x ∈ stk ∧ x.2 ≤ L) ∧
    c + stk'.length = stk.length + 1 := by
  induction stk with
  | nil => simp [popGt]
  | cons hd rest ih =>
    rcases hd with ⟨v, d⟩
    have hpw := List.pairwise_cons.mp hdec
    unfold popGt
    split_ifs with hlt
    · have hrec := ih hpw.2
      rcases hp : popGt L rest with ⟨stk', c⟩
      rw [hp] at hrec
      dsimp only at hrec ⊢
      refine ⟨hrec.1, fun x => ?_, by simp only [List.length_cons]; omega⟩
      rw [hrec.2.1 x, List.mem_cons]
      constructor
      · rintro ⟨hm, hle⟩; exact ⟨Or.inr hm, hle⟩
      · rintro ⟨rfl | hm, hle⟩
        · dsimp only at hle; omega
        · exact ⟨hm, hle⟩
    · dsimp only
      refine ⟨hdec, fun x => ?_, by simp only [List.length_cons]; omega⟩
      constructor
      · intro hx
        refine ⟨hx, ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · dsimp only; omega
        · have := hpw.1 x hx'; omega
      · exact And.left

/-- Single left-to-right monotone-stack pass over `(sa_rev, lcp_rev)` computing exact failure
links for all trie nodes in `≤ 3 * N` elementary operations. -/
def monotoneFlinkAux (saArr lcpArr remArr revMap : Array ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → Array ℕ → ℕ → Array ℕ × ℕ
  | 0, _, _, fl, cost => (fl, cost)
  | rem + 1, idx, stk, fl, cost =>
    let (stk1, cPop) :=
      if idx = 0 then (stk, 0) else popGt (lcpArr.getD idx 0) stk
    let p := saArr.getD idx 0
    let m := remArr.getD p 0
    if m = 0 then
      monotoneFlinkAux saArr lcpArr remArr revMap rem (idx + 1) stk1 fl (cost + cPop + 1)
    else
      let v := revMap.getD p 0
      match stk1 with
      | [] =>
        monotoneFlinkAux saArr lcpArr remArr revMap rem (idx + 1) [(v, m)]
          (fl.set! v 0) (cost + cPop + 1)
      | (v', d') :: rest =>
        if d' < m then
          monotoneFlinkAux saArr lcpArr remArr revMap rem (idx + 1) ((v, m) :: (v', d') :: rest)
            (fl.set! v v') (cost + cPop + 1)
        else
          let target := match rest with | [] => 0 | (v'', _) :: _ => v''
          monotoneFlinkAux saArr lcpArr remArr revMap rem (idx + 1) ((v', d') :: rest)
            (fl.set! v target) (cost + cPop + 1)

/-- Compute exact Aho–Corasick failure links for all nodes of `st = buildLinearTrie S' ord` in
linear time using DC3 + Kasai LCP on `S'.map List.reverse` and `monotoneFlinkAux`. -/
def computeLinearFlinks (S' : List (List ℕ)) (maxChar : ℕ) (st : LinTrieState) :
    Array ℕ × ℕ :=
  let T_rev := concatWithSentinels (S'.map List.reverse)
  let K := S'.length + maxChar + 1
  let (sa_rev, cDC3) := dc3 T_rev K
  let (lcp_rev, cKasai) := kasaiLCP T_rev sa_rev.toArray
  let remArr := remLenArr S'
  let (fl, cStack) := monotoneFlinkAux sa_rev.toArray lcp_rev remArr st.revPosToNode
    sa_rev.length 0 [] (Array.replicate st.numNodes 0) 0
  (fl, cDC3 + cKasai + cStack + 2 * T_rev.size)

/-- Correctness and linear complexity of `computeLinearFlinks`. -/
theorem computeLinearFlinks_spec (S' : List (List ℕ)) (maxChar : ℕ) (ord : List ℕ)
    (hnonempty : ∀ s ∈ S', 0 < s.length)
    (hpos : ∀ s ∈ S', ∀ a ∈ s, 1 ≤ a) (hbd : ∀ s ∈ S', ∀ a ∈ s, a ≤ maxChar)
    (hperm : ord.Perm (List.range S'.length))
    (hlex : ord.Pairwise (fun i j =>
      ∃ (hi : i < S'.length) (hj : j < S'.length), List.Lex (· < ·) S'[i] S'[j])) :
    let st := buildLinearTrie S' ord
    let (fl, cost) := computeLinearFlinks S' maxChar st
    fl.size = st.numNodes ∧
    (∀ v < st.numNodes, fl.getD v 0 < st.numNodes ∧
      st.nodeStr S' (fl.getD v 0) = failure S' (st.nodeStr S' v)) ∧
    cost ≤ 8 * (S'.length + maxChar + 1) + 160 * (totalLen S' + S'.length) := by
  have hst := buildLinearTrie_spec S' ord hnonempty hperm hlex
  set st := buildLinearTrie S' ord
  obtain ⟨hnum_pos, _, _, _, _, _, _, hrev_sz, hroot0, hrep_v, _, hmem, hsurj, hinj, _, _, _,
    _, hrev_spec, _⟩ := hst
  have hmem_isNode : ∀ v < st.numNodes, IsNode S' (st.nodeStr S' v) := fun v hv =>
    (hmem v hv).elim (fun h0 => h0 ▸ isNode_nil S') id
  unfold computeLinearFlinks
  dsimp only
  set Lr := S'.map List.reverse
  set T_rev := concatWithSentinels Lr
  set K := S'.length + maxChar + 1
  have hLr_len : Lr.length = S'.length := List.length_map _
  have htl_r : totalLen Lr = totalLen S' := totalLen_map_reverse S'
  have hTsz : T_rev.size = totalLen S' + S'.length := by
    rw [concatWithSentinels_size, htl_r, hLr_len]
  have hposT := concatWithSentinels_allPos Lr
  have hbd_r : ∀ s ∈ Lr, ∀ a ∈ s, a ≤ maxChar := by
    intro s hs a ha
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    exact hbd t ht a (List.mem_reverse.mp ha)
  have hdc3 := dc3_spec T_rev.size T_rev K rfl hposT (by omega) (by
    intro p hp
    have hlt := concatWithSentinels_lt Lr maxChar hbd_r p hp
    rw [hLr_len] at hlt
    exact hlt)
  rcases hdc3_eq : dc3 T_rev K with ⟨sa_rev, cDC3⟩
  rw [hdc3_eq] at hdc3
  obtain ⟨hsa_perm, hsa_pw, hcDC3⟩ := hdc3
  have hsa_len : sa_rev.length = T_rev.size := by rw [hsa_perm.length_eq, List.length_range]
  set saArr := sa_rev.toArray
  have hkas := kasaiLCP_spec (T := T_rev) (sa := saArr) hposT
    (by simpa [saArr] using hsa_perm) (by simpa [saArr] using hsa_pw)
  rcases hkas_eq : kasaiLCP T_rev saArr with ⟨lcp_rev, cKasai⟩
  rw [hkas_eq] at hkas
  obtain ⟨⟨hlcp_sz, _, hlcp_get⟩, hcKasai⟩ := hkas
  have hsaArr_sz : saArr.size = T_rev.size := by rw [List.size_toArray, hsa_len]
  have hsaArr_get : ∀ idx (hidx : idx < T_rev.size), saArr.getD idx 0 = sa_rev[idx]'(by omega) := by
    intro idx hidx
    rw [array_getD_eq saArr idx 0 (by omega)]
    simp [saArr]
  have hsa_lt : ∀ idx < T_rev.size, saArr.getD idx 0 < T_rev.size := by
    intro idx hidx
    rw [hsaArr_get idx hidx]
    exact List.mem_range.mp (hsa_perm.subset (List.getElem_mem (by omega)))
  have hsa_pw_get : ∀ i j, i < j → j < T_rev.size →
      suffixLt T_rev (saArr.getD i 0) (saArr.getD j 0) := by
    intro i j hij hj
    rw [hsaArr_get i (by omega), hsaArr_get j hj]
    exact List.pairwise_iff_getElem.mp hsa_pw i j (by omega) (by omega) hij
  have hlcp_adj : ∀ idx, 0 < idx → idx < T_rev.size →
      lcp_rev.getD idx 0 = lcpLen T_rev (saArr.getD (idx - 1) 0) (saArr.getD idx 0) := by
    intro idx hpos_i hidx
    rw [array_getD_eq lcp_rev idx 0 (by omega), array_getD_eq saArr (idx - 1) 0 (by omega),
      array_getD_eq saArr idx 0 (by omega)]
    exact hlcp_get idx hidx hpos_i
  set remArr := remLenArr S'
  have hrem_sz : remArr.size = T_rev.size := by rw [remLenArr_size, hTsz]
  -- Map each position `p < T_rev.size` to its `(i, m)` block decomposition and node string.
  have hrem_at : ∀ i (hi : i < S'.length) m (hm : m ≤ S'[i].length),
      remArr.getD ((blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi) +
        (S'[i].length - m)) 0 = m := by
    intro i hi m hm
    have hp_lt : (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi) +
        (S'[i].length - m) < remArr.size := by
      have := blockStarts_getElem_add_le 0 S' i hi; omega
    rw [array_getD_eq remArr _ 0 hp_lt]
    simp only [remArr, remLenArr, List.getElem_toArray]
    exact remLenList_getElem S' i hi m hm
  have hrev_node : ∀ p < T_rev.size, 0 < remArr.getD p 0 →
      st.revPosToNode.getD p 0 < st.numNodes ∧
      (st.nodeStr S' (st.revPosToNode.getD p 0)).length = remArr.getD p 0 ∧
      ∃ (i : ℕ) (hi : i < S'.length) (hm : remArr.getD p 0 ≤ S'[i].length),
        p = (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi) +
          (S'[i].length - remArr.getD p 0) ∧
        st.nodeStr S' (st.revPosToNode.getD p 0) = S'[i].take (remArr.getD p 0) := by
    intro p hp hm_pos
    obtain ⟨i, hi, m, hm, hpeq⟩ := revPos_exists_decomp S' p (by omega)
    have hrm : remArr.getD p 0 = m := hpeq ▸ hrem_at i hi m hm
    rw [hrm] at hm_pos ⊢
    obtain ⟨hn_lt, hn_str⟩ := hrev_spec i hi m (by omega) hm
    rw [← hpeq] at hn_lt hn_str
    refine ⟨hn_lt, ?_, i, hi, hm, hpeq, hn_str⟩
    rw [hn_str, List.length_take, Nat.min_eq_left hm]
  -- Loop invariant for `monotoneFlinkAux`.
  have hloop : ∀ (rem idx : ℕ) (hlim : idx + rem = T_rev.size)
      (stk : List (ℕ × ℕ)) (fl : Array ℕ) (cost : ℕ),
      fl.size = st.numNodes →
      fl.getD 0 0 = 0 →
      stk.Pairwise (fun a b => b.2 < a.2) →
      (∀ x ∈ stk, 0 < x.2 ∧ x.1 < st.numNodes ∧ (st.nodeStr S' x.1).length = x.2 ∧
        ∃ idx' < idx, remArr.getD (saArr.getD idx' 0) 0 = x.2 ∧
          st.revPosToNode.getD (saArr.getD idx' 0) 0 = x.1 ∧
          (idx' = idx - 1 ∨
            x.2 ≤ lcpLen T_rev (saArr.getD idx' 0) (saArr.getD (idx - 1) 0))) →
      (idx > 0 → ∀ idx' < idx, 0 < remArr.getD (saArr.getD idx' 0) 0 →
        (idx' = idx - 1 ∨ remArr.getD (saArr.getD idx' 0) 0 ≤
          lcpLen T_rev (saArr.getD idx' 0) (saArr.getD (idx - 1) 0)) →
        (st.revPosToNode.getD (saArr.getD idx' 0) 0, remArr.getD (saArr.getD idx' 0) 0) ∈ stk) →
      (∀ v < st.numNodes, fl.getD v 0 < st.numNodes) →
      (∀ idx' < idx, 0 < remArr.getD (saArr.getD idx' 0) 0 →
        let v := st.revPosToNode.getD (saArr.getD idx' 0) 0
        st.nodeStr S' (fl.getD v 0) = failure S' (st.nodeStr S' v)) →
      cost + stk.length ≤ 3 * idx →
      let (fl', cost') := monotoneFlinkAux saArr lcp_rev remArr st.revPosToNode rem idx stk fl cost
      fl'.size = st.numNodes ∧
      fl'.getD 0 0 = 0 ∧
      (∀ v < st.numNodes, fl'.getD v 0 < st.numNodes) ∧
      (∀ idx' < T_rev.size, 0 < remArr.getD (saArr.getD idx' 0) 0 →
        let v := st.revPosToNode.getD (saArr.getD idx' 0) 0
        st.nodeStr S' (fl'.getD v 0) = failure S' (st.nodeStr S' v)) ∧
      cost' ≤ 3 * T_rev.size := by
    intro rem
    induction rem with
    | zero =>
      intro idx hlim stk fl cost hfl_sz hfl0 _ _ _ hfl_lt hfl_ok hcost
      have hidx_eq : idx = T_rev.size := by omega
      subst hidx_eq
      exact ⟨hfl_sz, hfl0, hfl_lt, hfl_ok, by omega⟩
    | succ rem' ih =>
      intro idx hlim stk fl cost hfl_sz hfl0 hdec hstk_in hstk_comp hfl_lt hfl_ok hcost
      have hidx_lt : idx < T_rev.size := by omega
      set p := saArr.getD idx 0
      have hp_lt : p < T_rev.size := hsa_lt idx hidx_lt
      set m := remArr.getD p 0
      -- Step 1: pop entries `> lcp[idx]` when `idx > 0`.
      have hpop_all : ∃ stk1 cPop,
          (if idx = 0 then (stk, 0) else popGt (lcp_rev.getD idx 0) stk) = (stk1, cPop) ∧
          stk1.Pairwise (fun a b => b.2 < a.2) ∧
          cPop + stk1.length ≤ stk.length + 1 ∧
          (∀ x ∈ stk1, 0 < x.2 ∧ x.1 < st.numNodes ∧ (st.nodeStr S' x.1).length = x.2 ∧
            ∃ idx' < idx, remArr.getD (saArr.getD idx' 0) 0 = x.2 ∧
              st.revPosToNode.getD (saArr.getD idx' 0) 0 = x.1 ∧
              x.2 ≤ lcpLen T_rev (saArr.getD idx' 0) p) ∧
          (∀ idx' < idx, 0 < remArr.getD (saArr.getD idx' 0) 0 →
            remArr.getD (saArr.getD idx' 0) 0 ≤ lcpLen T_rev (saArr.getD idx' 0) p →
            (st.revPosToNode.getD (saArr.getD idx' 0) 0,
              remArr.getD (saArr.getD idx' 0) 0) ∈ stk1) := by
        by_cases hidx0 : idx = 0
        · refine ⟨stk, 0, by simp [hidx0], hdec, by omega,
            fun x hx => by
              obtain ⟨_, _, _, idx', hlt, _⟩ := hstk_in x hx; omega,
            fun idx' hlt => by omega⟩
        · have hpop := popGt_spec (lcp_rev.getD idx 0) stk hdec
          rcases hp_eq : popGt (lcp_rev.getD idx 0) stk with ⟨stk1, cPop⟩
          rw [hp_eq] at hpop
          have hL_eq : lcp_rev.getD idx 0 = lcpLen T_rev (saArr.getD (idx - 1) 0) p :=
            hlcp_adj idx (by omega) hidx_lt
          refine ⟨stk1, cPop, by simp [hidx0], hpop.1, by omega, ?_, ?_⟩
          · intro x hx
            obtain ⟨hx_stk, hx_leL⟩ := (hpop.2.1 x).mp hx
            obtain ⟨h1, h2, h3, idx', hidx'_lt, hm', hv', hprev⟩ := hstk_in x hx_stk
            refine ⟨h1, h2, h3, idx', hidx'_lt, hm', hv', ?_⟩
            rw [hL_eq] at hx_leL
            rcases hprev with hlast | hle_prev
            · rwa [hlast]
            · by_cases hlast : idx' = idx - 1
              · rwa [hlast]
              · have hmin := lcpLen_min_between hposT (hsa_lt idx' (by omega))
                  (hsa_lt (idx - 1) (by omega)) hp_lt
                  (hsa_pw_get idx' (idx - 1) (by omega) (by omega))
                  (hsa_pw_get (idx - 1) idx (by omega) hidx_lt)
                rw [hmin]; exact le_min hle_prev hx_leL
          · intro idx' hidx'_lt hm'_pos hle_p
            rw [hpop.2.1, hL_eq]
            by_cases hlast : idx' = idx - 1
            · subst hlast
              exact ⟨hstk_comp (by omega) (idx - 1) hidx'_lt hm'_pos (Or.inl rfl), hle_p⟩
            · have hmin := lcpLen_min_between hposT (hsa_lt idx' (by omega))
                (hsa_lt (idx - 1) (by omega)) hp_lt
                (hsa_pw_get idx' (idx - 1) (by omega) (by omega))
                (hsa_pw_get (idx - 1) idx (by omega) hidx_lt)
              rw [hmin] at hle_p
              exact ⟨hstk_comp (by omega) idx' hidx'_lt hm'_pos
                (Or.inr (le_trans hle_p (Nat.min_le_left _ _))),
                le_trans hle_p (Nat.min_le_right _ _)⟩
      obtain ⟨stk1, cPop, hpop_eq, hdec1, hcPop, hstk1_in, hstk1_comp⟩ := hpop_all
      -- Every element in `stk1` has depth `≤ m` (by sentinel cap).
      have hstk1_le_m : ∀ x ∈ stk1, x.2 ≤ m := by
        intro x hx
        obtain ⟨hx_pos, _, _, idx', hidx'_lt, hm', _, hle_p⟩ := hstk1_in x hx
        obtain ⟨i, hi, mi, hmi, hpeq⟩ := revPos_exists_decomp S' p (by omega)
        obtain ⟨j, hj, mj, hmj, hqeq⟩ :=
          revPos_exists_decomp S' (saArr.getD idx' 0) (by have := hsa_lt idx' (by omega); omega)
        have hrmi : m = mi := by simp only [m, hpeq]; exact hrem_at i hi mi hmi
        have hrmj : remArr.getD (saArr.getD idx' 0) 0 = mj := by
          rw [hqeq]; exact hrem_at j hj mj hmj
        have hne_qp : saArr.getD idx' 0 ≠ p := fun heq => by
          have hlt := hsa_pw_get idx' idx hidx'_lt hidx_lt
          change suffixLt T_rev (saArr.getD idx' 0) p at hlt
          rw [heq] at hlt
          exact suffixLt_irrefl T_rev p hlt
        have hcap := lcpLen_rev_le_remLen S' hpos hi hj hmi hmj
          (by rw [← hpeq, ← hqeq]; exact hne_qp)
        dsimp only at hcap
        rw [← hpeq, ← hqeq] at hcap
        change lcpLen T_rev (saArr.getD idx' 0) p ≤ min mj mi at hcap
        omega
      -- Any `(v', d') ∈ stk1` with `d' < m` represents a proper nonempty suffix of `nodeStr v`.
      unfold monotoneFlinkAux
      dsimp only
      rw [hpop_eq]
      dsimp only
      split_ifs with hm0
      · -- `m = 0`: sentinel position, no trie node update, keep `stk1`.
        change m = 0 at hm0
        have hstk1_nil : stk1 = [] := by
          cases h : stk1 with
          | nil => rfl
          | cons x _ =>
            have h1 := hstk1_in x (h ▸ List.mem_cons_self)
            have h2 := hstk1_le_m x (h ▸ List.mem_cons_self)
            omega
        subst hstk1_nil
        refine ih (idx + 1) (by omega) [] fl (cost + cPop + 1) hfl_sz hfl0 List.Pairwise.nil
          (fun _ h => by simp at h)
          (fun _ idx' hlt hm'_pos hle' => by
            simp only [Nat.add_sub_cancel] at hle'
            by_cases hcur : idx' = idx
            · subst hcur; change 0 < m at hm'_pos; omega
            · have hle_p := hle'.resolve_left hcur
              have := hstk1_comp idx' (by omega) hm'_pos (by simpa [p] using hle_p)
              simp at this)
          hfl_lt
          (fun idx' hlt hm'_pos => by
            by_cases hcur : idx' = idx
            · subst hcur; change 0 < m at hm'_pos; omega
            · exact hfl_ok idx' (by omega) hm'_pos)
          (by simp; omega)
      · -- `m > 0`: nonempty trie node `v = revPosToNode[p]`.
        change m ≠ 0 at hm0
        have hm_pos : 0 < m := by omega
        obtain ⟨hv_lt, hv_len, i, hi, hm_le, hpeq, hv_str⟩ := hrev_node p hp_lt hm_pos
        set v := st.revPosToNode.getD p 0
        have hv_ne0 : v ≠ 0 := fun h0 => by
          change (st.nodeStr S' v).length = m at hv_len
          rw [h0, hroot0, List.length_nil] at hv_len; omega
        have hv_str_ne : st.nodeStr S' v ≠ [] := fun h0 => by
          change (st.nodeStr S' v).length = m at hv_len
          rw [h0, List.length_nil] at hv_len; omega
        -- Prove that any `x ∈ stk1` with `x.2 < m` has `nodeStr x.1 <:+ nodeStr v`.
        have hstk1_suff : ∀ x ∈ stk1, x.2 < m → st.nodeStr S' x.1 <:+ st.nodeStr S' v := by
          intro x hx hxd
          obtain ⟨hx_pos, _, _, idx', hidx'_lt, hm', hv', hle_p⟩ := hstk1_in x hx
          obtain ⟨_, _, j, hj, hmj, hqeq, hstr_j⟩ :=
            hrev_node (saArr.getD idx' 0) (hsa_lt idx' (by omega)) (by omega)
          rw [hv', hm'] at hstr_j
          rw [hm'] at hmj hqeq
          rw [hstr_j, hv_str]
          refine (rev_take_suffix_iff S' hpos hi hj hm_le hmj hxd).mpr ?_
          rw [← hpeq, ← hqeq]
          exact ⟨hsa_pw_get idx' idx hidx'_lt hidx_lt, hle_p⟩
        -- Conversely, if `w = failure S' (nodeStr v)` is nonempty, `(v_w, w.length) ∈ stk1`!
        have hfail_in_stk1 : ∀ (w : List ℕ), w = failure S' (st.nodeStr S' v) → w ≠ [] →
            ∃ vw < st.numNodes, st.nodeStr S' vw = w ∧ (vw, w.length) ∈ stk1 := by
          intro w hw hw_ne
          have hfail_spec := (eq_failure_iff (P := S') (u := st.nodeStr S' v) hv_str_ne).mp hw
          obtain ⟨hw_suff, hw_lt, hw_node, _⟩ := hfail_spec
          obtain ⟨vw, hvw_lt, hvw_str⟩ := hsurj w hw_node
          have hvw_pos : 0 < vw := by
            by_contra h0
            have : vw = 0 := by omega
            subst this; exact hw_ne (hvw_str.symm.trans hroot0)
          obtain ⟨hj, hrep1, hrep2⟩ := hrep_v vw hvw_pos hvw_lt
          set j := (st.rep.getD vw (0, 0)).1
          set mj := (st.rep.getD vw (0, 0)).2
          have hmj_le : mj ≤ S'[j].length := by rwa [list_getD_eq S' j [] hj] at hrep2
          have hvw_take : st.nodeStr S' vw = S'[j].take mj := by
            rw [st.nodeStr_of_ne_zero S' (by omega), list_getD_eq S' j [] hj]
          have hw_len_eq : w.length = mj := by
            rw [← hvw_str, hvw_take, List.length_take, Nat.min_eq_left hmj_le]
          set q := (blockStarts 0 S')[j]'(by rw [blockStarts_length]; exact hj) +
            (S'[j].length - mj)
          have hq_lt : q < T_rev.size := by
            have := blockStarts_getElem_add_le 0 S' j hj; omega
          have hq_mem : q ∈ sa_rev := by rw [hsa_perm.mem_iff, List.mem_range]; exact hq_lt
          rcases List.mem_iff_getElem.mp hq_mem with ⟨idx', hidx'_lt, hq_sa⟩
          have hq_saArr : saArr.getD idx' 0 = q := by
            rw [hsaArr_get idx' (by omega)]; exact hq_sa
          have hq_rem : remArr.getD q 0 = mj := hrem_at j hj mj hmj_le
          have hq_rev : st.revPosToNode.getD q 0 = vw := by
            obtain ⟨hn_lt, hn_str⟩ := hrev_spec j hj mj hrep1 hmj_le
            exact hinj _ hn_lt vw hvw_lt (hn_str.trans hvw_take.symm)
          have hsuff_mj : S'[j].take mj <:+ S'[i].take m := by
            rw [← hvw_take, hvw_str, ← hv_str]; exact hw_suff
          have hlt_mj : mj < m := by omega
          obtain ⟨hqp_lt, hqp_lcp⟩ :=
            (rev_take_suffix_iff S' hpos hi hj hm_le hmj_le hlt_mj).mp hsuff_mj
          rw [← hpeq] at hqp_lt hqp_lcp
          change suffixLt T_rev q p at hqp_lt
          change mj ≤ lcpLen T_rev q p at hqp_lcp
          have hidx'_lt_idx : idx' < idx := by
            by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
            · rw [← heq] at hq_saArr
              have hqp_eq : p = q := hq_saArr
              rw [← hqp_eq] at hqp_lt
              exact suffixLt_irrefl T_rev p hqp_lt
            · have hpq := hsa_pw_get idx idx' hgt (by omega)
              change suffixLt T_rev p (saArr.getD idx' 0) at hpq
              rw [hq_saArr] at hpq
              exact suffixLt_asymm hqp_lt hpq
          have hmem_stk1 := hstk1_comp idx' hidx'_lt_idx (by rw [hq_saArr, hq_rem]; omega)
            (by rw [hq_saArr, hq_rem]; exact hqp_lcp)
          rw [hq_saArr, hq_rem, hq_rev, ← hw_len_eq] at hmem_stk1
          exact ⟨vw, hvw_lt, hvw_str, hmem_stk1⟩
        -- Helper: characterize the chosen `target` for `fl[v]` in all 3 match branches!
        have htarget_ok : ∀ (target : ℕ) (stk2 : List (ℕ × ℕ)),
            target < st.numNodes →
            (∀ x ∈ stk1, x.2 < m → x.2 ≤ (st.nodeStr S' target).length) →
            (target = 0 ∨ (target, (st.nodeStr S' target).length) ∈ stk1 ∧
              (st.nodeStr S' target).length < m) →
            stk2.Pairwise (fun a b => b.2 < a.2) →
            stk2.length ≤ stk1.length + 1 →
            (∀ x ∈ stk2, x ∈ stk1 ∨ x = (v, m)) →
            (∀ x ∈ stk1, x ∈ stk2) →
            (v, m) ∈ stk2 →
            let (fl', cost') := monotoneFlinkAux saArr lcp_rev remArr st.revPosToNode
              rem' (idx + 1) stk2 (fl.set! v target) (cost + cPop + 1)
            fl'.size = st.numNodes ∧ fl'.getD 0 0 = 0 ∧
            (∀ u < st.numNodes, fl'.getD u 0 < st.numNodes) ∧
            (∀ idx' < T_rev.size, 0 < remArr.getD (saArr.getD idx' 0) 0 →
              let u := st.revPosToNode.getD (saArr.getD idx' 0) 0
              st.nodeStr S' (fl'.getD u 0) = failure S' (st.nodeStr S' u)) ∧
            cost' ≤ 3 * T_rev.size := by
          intro target stk2 ht_lt ht_max ht_src hdec2 hlen2 hsub2 hsup2 hv_in2
          -- Prove `st.nodeStr S' target = failure S' (st.nodeStr S' v)`.
          have hfail_v : st.nodeStr S' target = failure S' (st.nodeStr S' v) := by
            rw [eq_failure_iff (P := S') (u := st.nodeStr S' v) hv_str_ne]
            have h12 : st.nodeStr S' target <:+ st.nodeStr S' v ∧
                (st.nodeStr S' target).length < (st.nodeStr S' v).length := by
              rcases ht_src with rfl | ⟨ht_in, ht_d⟩
              · rw [hroot0]
                exact ⟨List.nil_suffix, by
                  change (st.nodeStr S' v).length = m at hv_len; simp; omega⟩
              · exact ⟨hstk1_suff _ ht_in ht_d, by rw [hv_len]; exact ht_d⟩
            refine ⟨h12.1, h12.2, hmem_isNode target ht_lt, fun x hx_s hx_lt hx_n => ?_⟩
            by_cases hx0 : x = []
            · subst hx0; simp
            · have hf := (eq_failure_iff (P := S') (u := st.nodeStr S' v) hv_str_ne).mp rfl
              have hfx_le : x.length ≤ (failure S' (st.nodeStr S' v)).length :=
                hf.2.2.2 x hx_s hx_lt hx_n
              have hf_ne : failure S' (st.nodeStr S' v) ≠ [] := fun h0 => by
                rw [h0, List.length_nil] at hfx_le
                have := List.length_pos_of_ne_nil hx0; omega
              obtain ⟨vw, _, hvw_str, hvw_mem⟩ := hfail_in_stk1 _ rfl hf_ne
              have hf_lt : (failure S' (st.nodeStr S' v)).length < m := by
                change (st.nodeStr S' v).length = m at hv_len
                have := hf.2.1; omega
              exact le_trans hfx_le
                (ht_max (vw, (failure S' (st.nodeStr S' v)).length) hvw_mem hf_lt)
          set fl1 := fl.set! v target
          refine ih (idx + 1) (by omega) stk2 fl1 (cost + cPop + 1)
            (by simp [fl1, Array.size_setIfInBounds, hfl_sz])
            (by rw [array_getD_setIfInBounds_ne fl v 0 target 0 hv_ne0]; exact hfl0)
            hdec2
            (fun x hx => by
              rcases hsub2 x hx with hx1 | rfl
              · obtain ⟨h1, h2, h3, idx', hidx'_lt, hm', hv', hle_p⟩ := hstk1_in x hx1
                exact ⟨h1, h2, h3, idx', by omega, hm', hv',
                  Or.inr (by simp only [Nat.add_sub_cancel]; exact hle_p)⟩
              · refine ⟨hm_pos, hv_lt, hv_len, idx, by omega, rfl, rfl, Or.inl (by omega)⟩)
            (fun _ idx' hlt hm'_pos hle' => by
              simp only [Nat.add_sub_cancel] at hle'
              by_cases hcur : idx' = idx
              · subst hcur; exact hv_in2
              · exact hsup2 _ (hstk1_comp idx' (by omega) hm'_pos (hle'.resolve_left hcur)))
            (fun u hu => by
              by_cases huv : v = u
              · subst huv; rw [array_getD_setIfInBounds_self fl v target 0 (by omega)]; exact ht_lt
              · rw [array_getD_setIfInBounds_ne fl v u target 0 huv]; exact hfl_lt u hu)
            (fun idx' hlt hm'_pos => by
              set u := st.revPosToNode.getD (saArr.getD idx' 0) 0
              by_cases huv : v = u
              · change st.nodeStr S' ((fl.set! v target).getD u 0) = _
                rw [← huv, array_getD_setIfInBounds_self fl v target 0 (by omega)]
                exact hfail_v
              · change st.nodeStr S' ((fl.set! v target).getD u 0) = _
                rw [array_getD_setIfInBounds_ne fl v u target 0 huv]
                have hne_idx : idx' ≠ idx := fun heq => huv (by simp [u, v, p, heq])
                exact hfl_ok idx' (by omega) hm'_pos)
            (by omega)
        -- Now discharge all 3 match cases on `stk1`!
        cases hstk1_eq : stk1 with
        | nil =>
          dsimp only
          exact htarget_ok 0 [(v, m)] hnum_pos (fun _ h => by rw [hstk1_eq] at h; simp at h)
            (Or.inl rfl) (List.pairwise_singleton _ _) (by simp)
            (fun _ h => Or.inr (List.mem_singleton.mp h))
            (fun _ h => by rw [hstk1_eq] at h; simp at h) List.mem_cons_self
        | cons hd rest =>
          rcases hd with ⟨v', d'⟩
          dsimp only
          have hhd_in : (v', d') ∈ stk1 := hstk1_eq ▸ List.mem_cons_self
          have hhd_info := hstk1_in (v', d') hhd_in
          have hhd_lem : d' ≤ m := hstk1_le_m (v', d') hhd_in
          have hpw1 := List.pairwise_cons.mp (hstk1_eq ▸ hdec1)
          split_ifs with hlt_dm
          · change d' < m at hlt_dm
            exact htarget_ok v' ((v, m) :: (v', d') :: rest) hhd_info.2.1
              (fun x hx _ => by
                rw [hstk1_eq, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · rw [hhd_info.2.2.1]
                · rw [hhd_info.2.2.1]; exact le_of_lt (hpw1.1 x hx'))
              (Or.inr ⟨by rw [hhd_info.2.2.1]; exact hhd_in, by rw [hhd_info.2.2.1]; exact hlt_dm⟩)
              (List.pairwise_cons.mpr ⟨fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hlt_dm
                · exact lt_trans (hpw1.1 x hx') hlt_dm, hstk1_eq ▸ hdec1⟩)
              (by rw [hstk1_eq]; simp)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact Or.inr rfl
                · exact Or.inl (hstk1_eq ▸ hx'))
              (fun x hx => List.mem_cons_of_mem _ (hstk1_eq ▸ hx))
              List.mem_cons_self
          · -- `d' = m`! Prove `v' = v` using `rev_take_eq_of_le_lcpLen`!
            change ¬ d' < m at hlt_dm
            have hdm_eq : d' = m := by omega
            have hv'_eq_v : v' = v := by
              obtain ⟨_, hv'_lt, _, idx', hidx'_lt, hm', hv', hle_p⟩ := hhd_info
              obtain ⟨_, _, j, hj, hmj, hqeq, hstr_j⟩ :=
                hrev_node (saArr.getD idx' 0) (hsa_lt idx' (by omega)) (by omega)
              rw [hv', hm', hdm_eq] at hstr_j
              rw [hm', hdm_eq] at hmj hqeq
              have hle_m : m ≤ lcpLen T_rev (saArr.getD idx' 0) p := by
                dsimp only at hle_p; rwa [← hdm_eq]
              have htake_eq := rev_take_eq_of_le_lcpLen S' hi hj hm_le hmj
                (by rw [← hpeq, ← hqeq]; exact hle_m)
              exact hinj v' hv'_lt v hv_lt (hstr_j.trans (htake_eq.trans hv_str.symm))
            cases hrest : rest with
            | nil =>
              dsimp only
              exact htarget_ok 0 [(v', d')] hnum_pos
                (fun x hx hxm => by
                  rw [hstk1_eq, hrest, List.mem_singleton] at hx
                  subst hx; dsimp only at hxm; omega)
                (Or.inl rfl) (List.pairwise_singleton _ _) (by rw [hstk1_eq, hrest]; simp)
                (fun x hx => Or.inl (hstk1_eq ▸ hrest ▸ hx))
                (fun x hx => hrest ▸ hstk1_eq ▸ hx)
                (by rw [hv'_eq_v, hdm_eq]; exact List.mem_cons_self)
            | cons hd2 rest2 =>
              rcases hd2 with ⟨v'', d''⟩
              dsimp only
              have hhd2_in : (v'', d'') ∈ stk1 :=
                hstk1_eq ▸ List.mem_cons_of_mem _ (hrest ▸ List.mem_cons_self)
              have hhd2_info := hstk1_in (v'', d'') hhd2_in
              have hpw2 := List.pairwise_cons.mp (hrest ▸ hpw1.2)
              have hd''_lt : d'' < m := by
                have := hpw1.1 (v'', d'') (hrest ▸ List.mem_cons_self); omega
              exact htarget_ok v'' ((v', d') :: (v'', d'') :: rest2) hhd2_info.2.1
                (fun x hx hxm => by
                  rw [hstk1_eq, hrest, List.mem_cons, List.mem_cons] at hx
                  rcases hx with rfl | rfl | hx2
                  · dsimp only at hxm; omega
                  · rw [hhd2_info.2.2.1]
                  · rw [hhd2_info.2.2.1]; exact le_of_lt (hpw2.1 x hx2))
                (Or.inr ⟨by rw [hhd2_info.2.2.1]; exact hhd2_in,
                  by rw [hhd2_info.2.2.1]; exact hd''_lt⟩)
                (hrest ▸ hstk1_eq ▸ hdec1) (by rw [hstk1_eq, hrest]; simp)
                (fun x hx => Or.inl (hstk1_eq ▸ hrest ▸ hx))
                (fun x hx => hrest ▸ hstk1_eq ▸ hx)
                (by rw [hv'_eq_v, hdm_eq]; exact List.mem_cons_self)
  have hrun := hloop sa_rev.length 0 (by omega) [] (Array.replicate st.numNodes 0) 0
    (by simp) (by simp [Array.getD, hnum_pos]) List.Pairwise.nil
    (fun _ h => by simp at h) (fun h => by omega)
    (fun v hv => by simp [Array.getD, hv, hnum_pos])
    (fun _ h => by omega) (by simp)
  rcases hmf : monotoneFlinkAux saArr lcp_rev remArr st.revPosToNode
      sa_rev.length 0 [] (Array.replicate st.numNodes 0) 0 with ⟨fl, cStack⟩
  rw [hmf] at hrun
  obtain ⟨hfl_sz, hfl0, hfl_lt, hfl_ok, hcStack⟩ := hrun
  dsimp only
  refine ⟨hfl_sz, fun v hv => ⟨hfl_lt v hv, ?_⟩, ?_⟩
  · by_cases hv0 : v = 0
    · subst hv0; rw [hfl0, hroot0, failure_nil]
    · obtain ⟨hi, hr1, hr2⟩ := hrep_v v (by omega) hv
      set i := (st.rep.getD v (0, 0)).1
      set m := (st.rep.getD v (0, 0)).2
      have hm_le : m ≤ S'[i].length := by rwa [list_getD_eq S' i [] hi] at hr2
      have hv_take : st.nodeStr S' v = S'[i].take m := by
        rw [st.nodeStr_of_ne_zero S' hv0, list_getD_eq S' i [] hi]
      set p := (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi) + (S'[i].length - m)
      have hp_lt : p < T_rev.size := by have := blockStarts_getElem_add_le 0 S' i hi; omega
      have hp_mem : p ∈ sa_rev := by rw [hsa_perm.mem_iff, List.mem_range]; exact hp_lt
      rcases List.mem_iff_getElem.mp hp_mem with ⟨idx, hidx_lt, hp_sa⟩
      have hp_saArr : saArr.getD idx 0 = p := by rw [hsaArr_get idx (by omega)]; exact hp_sa
      have hp_rem : remArr.getD p 0 = m := hrem_at i hi m hm_le
      have hp_rev : st.revPosToNode.getD p 0 = v := by
        obtain ⟨hn_lt, hn_str⟩ := hrev_spec i hi m hr1 hm_le
        exact hinj _ hn_lt v hv (hn_str.trans hv_take.symm)
      have hres := hfl_ok idx (by omega) (by rw [hp_saArr, hp_rem]; omega)
      simpa only [hp_saArr, hp_rev] using hres
  · omega

end MonotoneStack

end Papers.arxiv_2407_17814
