module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakashima, Dominik Köppl, Mitsuru
   Funakoshi, Shunsuke Inenaga, Hideo Bannai, "Edit and Alphabet-Ordering Sensitivity of
   Lex-parse", arXiv:2402.19223, https://arxiv.org/abs/2402.19223. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19223.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Infix
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Primitive Words and Combinatorial Properties of Fibonacci Words

This module proves the foundational word-combinatorics lemmas from Section 2 and Section 4 of
*Edit and Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`):

- **Lemma 1 (`lem:primitive-square`, `main.tex:155`)**: `isPrimitive_iff_occPositions_square`
  — a nonempty word `w` is primitive iff it occurs exactly twice in `w^2`.
- **Lemma 2 (`lem:fib-properties`, `main.tex:202`)**: all six Fibonacci word properties:
  1. Longest border of `F_k` has length `f_{k-2}` for `k ≥ 4` (`longestBorderLen_fibWord`),
     paired with the boundary counterexample `longestBorderLen_fibWord_three_ne` at `k = 3`.
  2. Exact three occurrences of `F_{k-2}` in `F_k` at `0`, `f_{k-2}`, `f_{k-1}` for `k ≥ 6`
     (`occPositions_fibWord_sub_two`).
  3–4. Swapped last-two-character identities between `F_k` and `G_k` for `k ≥ 3`
     (`fibWord_eq_fibG_swap`, `fibG_eq_fibWord_swap`).
  5. Absence of `aaa` and `bb` in `F_k` (`fibWord_no_aaa`, `fibWord_no_bb`).
  6. Primitivity of `F_k` for all `k ≥ 1` (`isPrimitive_fibWord`).
- **Lemma 3 (`lem:FibFourOcc`, `main.tex:215`)**: exact eight occurrences of `F_{k-4}` in `F_k`
  for `k ≥ 8` (`occPositions_fibWord_sub_four`, `length_occPositions_fibWord_sub_four`).
- **Corollary 2 (`coro:three-occ`, `main.tex:550`)**: `T_i` has exactly two occurrences of
  `F_{i-2}` and starts with `F_{i-2}^2` for `i ≥ 6` (`occPositions_fibWord_in_editedFibSub`).
- Synchronization and block-alignment theorems for the Fibonacci morphism `σ`.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

/-! ## Lemma 1: Primitivity and Occurrences in `w^2` -/

/-- Commuting words are powers of a common word (Lyndon–Schützenberger). -/
theorem commute_exists_common_root {α : Type*} :
    ∀ n (u v : List α), u.length + v.length ≤ n → u ++ v = v ++ u →
      ∃ (x : List α) (a b : ℕ), u = wordPow x a ∧ v = wordPow x b
  | 0, u, v, hn, _ => by
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], 0, 0, by simp [hu], by simp [hv]⟩
  | n + 1, u, v, hn, hcomm => by
    by_cases hu0 : u = []
    · subst hu0; exact ⟨v, 0, 1, by simp, by simp⟩
    by_cases hv0 : v = []
    · subst hv0; exact ⟨u, 1, 0, by simp, by simp⟩
    have hupos : 0 < u.length := List.length_pos_of_ne_nil hu0
    have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv0
    rcases le_total u.length v.length with huv | hvu
    · have hpref : u <+: v := by
        have htake := congrArg (List.take u.length) hcomm
        rw [List.take_left, List.take_append_of_le_length huv] at htake
        rw [htake]
        exact List.take_prefix u.length v
      obtain ⟨v', rfl⟩ := hpref
      have hcomm' : u ++ v' = v' ++ u := by
        have h1 : u ++ (u ++ v') = u ++ (v' ++ u) := by
          simpa [List.append_assoc] using hcomm
        exact List.append_cancel_left h1
      obtain ⟨x, a, b, hu, hv'⟩ := commute_exists_common_root n u v'
        (by simp only [List.length_append] at hn; omega) hcomm'
      exact ⟨x, a, a + b, hu, by rw [hu, hv', wordPow_add]⟩
    · have hpref : v <+: u := by
        have htake := congrArg (List.take v.length) hcomm.symm
        rw [List.take_left, List.take_append_of_le_length hvu] at htake
        rw [htake]
        exact List.take_prefix v.length u
      obtain ⟨u', rfl⟩ := hpref
      have hcomm' : u' ++ v = v ++ u' := by
        have h1 : v ++ (u' ++ v) = v ++ (v ++ u') := by
          simpa [List.append_assoc] using hcomm
        exact List.append_cancel_left h1
      obtain ⟨x, a, b, hu', hv⟩ := commute_exists_common_root n u' v
        (by simp only [List.length_append] at hn; omega) hcomm'
      exact ⟨x, b + a, b, by rw [hv, hu', wordPow_add], hv⟩

/-- **Lemma 1 (`lem:primitive-square`, `main.tex:155`)**: A nonempty word `w` is primitive iff it
occurs at exactly the two positions `0` and `|w|` in `w^2`. -/
theorem isPrimitive_iff_occPositions_square {α : Type*} [DecidableEq α] {w : List α}
    (hw : w ≠ []) :
    IsPrimitive w ↔ occPositions w (wordPow w 2) = [0, w.length] := by
  have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [wordPow_two]
  have h0 : IsOccAt w (w ++ w) 0 := ⟨by simp, by simp⟩
  have hl : IsOccAt w (w ++ w) w.length := ⟨by simp, by simp⟩
  constructor
  · intro hprim
    apply occPositions_eq_iff (by simp [hlen_pos])
    intro i
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact h0
      · exact hl
    · intro hocc
      have hi_le : i ≤ w.length := by have := hocc.le_length; simp at this; omega
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact Or.inl rfl
      rcases eq_or_lt_of_le hi_le with rfl | hilt
      · exact Or.inr rfl
      exfalso
      let u := w.take i
      let v := w.drop i
      have huv : u ++ v = w := List.take_append_drop i w
      have hu_len : u.length = i := List.length_take_of_le (le_of_lt hilt)
      have hv_len : v.length = w.length - i := List.length_drop
      have hdrop : (w ++ w).drop i = v ++ w := by
        rw [List.drop_append_of_le_length (le_of_lt hilt)]
      have hcomm : u ++ v = v ++ u := by
        have htake := (isOccAt_iff_extract.mp hocc).2
        rw [hdrop] at htake
        have hv_eq : (v ++ w).take w.length = v ++ u := by
          have h1 : v.length ≤ w.length := by omega
          rw [List.take_append, List.take_of_length_le h1, hv_len]
          congr 1
          have h2 : w.length - (w.length - i) = i := by omega
          rw [h2]
        rw [hv_eq] at htake
        exact huv.trans htake.symm
      obtain ⟨x, a, b, hu, hv⟩ := commute_exists_common_root (u.length + v.length) u v le_rfl hcomm
      have hxne : x ≠ [] := by
        intro hx
        rw [hx] at hu
        have h0' : u.length = 0 := by rw [hu, length_wordPow]; simp
        omega
      have ha : 1 ≤ a := by
        by_contra h0'; push Not at h0'
        have ha0 : a = 0 := by omega
        rw [ha0, wordPow_zero] at hu
        have := congrArg List.length hu; simp [hu_len] at this; omega
      have hb : 1 ≤ b := by
        by_contra h0'; push Not at h0'
        have hb0 : b = 0 := by omega
        rw [hb0, wordPow_zero] at hv
        have := congrArg List.length hv; simp [hv_len] at this; omega
      have hwpow : w = wordPow x (a + b) := by
        rw [← huv, hu, hv, wordPow_add]
      exact hprim.not_pow x (a + b) hxne (by omega) hwpow
  · intro hoccs
    refine ⟨hw, fun x k hx hk hpow ↦ ?_⟩
    have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
    have hwlen : w.length = k * x.length := by rw [hpow, length_wordPow]
    have hlt : x.length < w.length := by
      have : 1 * x.length < k * x.length := Nat.mul_lt_mul_of_pos_right (by omega) hxpos
      omega
    have hocc : IsOccAt w (w ++ w) x.length := by
      refine ⟨by simp; omega, ?_⟩
      have h1 : wordPow x k = x ++ wordPow x (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1, wordPow_succ]
      have h2 : (w ++ w).drop x.length = wordPow x (k - 1) ++ w := by
        have hw1 : w ++ w = x ++ (wordPow x (k - 1) ++ w) := by
          conv_lhs => arg 1; rw [hpow, h1]
          rw [List.append_assoc]
        rw [hw1, List.drop_left]
      rw [h2, hpow]
      have h3 : wordPow x (k - 1) ++ wordPow x k = wordPow x k ++ wordPow x (k - 1) := by
        rw [← wordPow_add, ← wordPow_add, Nat.add_comm]
      rw [h3]
      exact List.prefix_append _ _
    have hmem : x.length ∈ occPositions w (w ++ w) := mem_occPositions.mpr hocc
    rw [hoccs] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega

/-- Cardinality version of **Lemma 1 (`lem:primitive-square`, `main.tex:155`)**: a nonempty word
`w` is primitive iff it has exactly two occurrences in `w^2`. -/
theorem isPrimitive_iff_occPositions_square_card {α : Type*} [DecidableEq α] {w : List α}
    (hw : w ≠ []) :
    IsPrimitive w ↔ (occPositions w (wordPow w 2)).length = 2 := by
  have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  constructor
  · intro h
    rw [(isPrimitive_iff_occPositions_square hw).mp h]
    rfl
  · intro hcard
    rw [isPrimitive_iff_occPositions_square hw]
    rw [wordPow_two] at hcard ⊢
    have hpw := pairwise_lt_occPositions w (w ++ w)
    have h0 : 0 ∈ occPositions w (w ++ w) := mem_occPositions.mpr ⟨by simp, by simp⟩
    have hl : w.length ∈ occPositions w (w ++ w) := mem_occPositions.mpr ⟨by simp, by simp⟩
    match h : occPositions w (w ++ w) with
    | [x, y] =>
      rw [h] at hpw h0 hl
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true] at hpw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 hl
      have hx : x = 0 := by omega
      have hy : y = w.length := by omega
      rw [hx, hy]
    | [] | [_] | _ :: _ :: _ :: _ =>
      rw [h] at hcard; simp at hcard

/-! ## Basic Structural Properties of Fibonacci Words -/

theorem fibWord_ne_nil {α : Type*} (a b : α) {k : ℕ} (hk : 1 ≤ k) :
    fibWord a b k ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [length_fibWord, List.length_nil] at hlen
  have hpos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
  omega

theorem fibWord_prefix_succ {α : Type*} (a b : α) {k : ℕ} (hk : 2 ≤ k) :
    fibWord a b k <+: fibWord a b (k + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [show n + 2 + 1 = n + 3 by omega, fibWord_add_three]
  exact List.prefix_append _ _

theorem fibWord_prefix_le {α : Type*} (a b : α) {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    fibWord a b j <+: fibWord a b k := by
  induction hjk with
  | refl => exact List.prefix_refl _
  | @step m hjm ih => exact ih.trans (fibWord_prefix_succ a b (le_trans hj hjm))

theorem fibWord_suffix_add_two {α : Type*} (a b : α) {k : ℕ} (hk : 1 ≤ k) :
    fibWord a b k <:+ fibWord a b (k + 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [show n + 1 + 2 = n + 3 by omega, fibWord_add_three]
  exact List.suffix_append _ _

theorem fibWord_suffix_of_even_diff {α : Type*} (a b : α) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (heven : Even (k - j)) :
    fibWord a b j <:+ fibWord a b k := by
  obtain ⟨d, hd⟩ := heven
  have hkd : k = j + 2 * d := by omega
  subst hkd
  clear hjk hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : j + 2 * (d + 1) = (j + 2 * d) + 2 := by omega
    rw [hstep]
    exact ih.trans (fibWord_suffix_add_two a b (by omega))

theorem fibWord_getElem_zero {α : Type*} (a b : α) {k : ℕ} (hk : 2 ≤ k) :
    (fibWord a b k)[0]'(by rw [length_fibWord]; exact Nat.fib_pos.mpr (by omega)) = a := by
  have hpref : [a] <+: fibWord a b k := by
    rw [← fibWord_two a b]
    exact fibWord_prefix_le a b le_rfl hk
  obtain ⟨t, ht⟩ := hpref
  simp [← ht]

theorem infFibWord_eq_fibWord_getElem {α : Type*} (a b : α) {k n : ℕ} (hk : 2 ≤ k)
    (hn : n < Nat.fib k) :
    infFibWord a b n = (fibWord a b k)[n]'(by rw [length_fibWord]; exact hn) := by
  rw [infFibWord_eq_getElem]
  rcases le_total (n + 3) k with hle | hle
  · obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega : 2 ≤ n + 3) hle
    have hlt : n < (fibWord a b (n + 3)).length := by rw [length_fibWord]; exact fib_gt_sub_three n
    conv_rhs => simp only [← ht]
    rw [List.getElem_append_left hlt]
  · obtain ⟨t, ht⟩ := fibWord_prefix_le a b hk hle
    have hlt : n < (fibWord a b k).length := by rw [length_fibWord]; exact hn
    conv_lhs => simp only [← ht]
    rw [List.getElem_append_left hlt]

theorem fibWord_eq_fibWord_append_fibG {α : Type*} (a b : α) {k : ℕ} (hk : 4 ≤ k) :
    fibWord a b k = fibWord a b (k - 2) ++ fibG a b (k - 1) := by
  rw [fibWord_succ_succ a b (by omega), fibWord_succ_succ a b (by omega),
    fibG_of_ge_three a b (by omega), List.append_assoc]
  rw [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega]

theorem fibWord_two_le_length {k : ℕ} (hk : 3 ≤ k) : 2 ≤ Nat.fib k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
      Nat.fib_add_two (n := n + 2)
    omega

/-- **Lemma 2 (Properties 3 and 4, `main.tex:207-208`)**: `F_k` and `G_k` share the same prefix of
length `f_k - 2`, while their last two symbols are swapped (`ba`/`ab` for even `k`, `ab`/`ba` for
odd `k`). -/
theorem fibWord_fibG_split {α : Type*} (a b : α) :
    ∀ k, 3 ≤ k →
      dropLast2 (fibWord a b k) = dropLast2 (fibG a b k) ∧
        (fibWord a b k).drop (Nat.fib k - 2) = (if Even k then [b, a] else [a, b]) ∧
        (fibG a b k).drop (Nat.fib k - 2) = (if Even k then [a, b] else [b, a]) := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  induction n with
  | zero =>
    have hF3 : fibWord a b 3 = [a, b] := by
      rw [fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl
    have hG3 : fibG a b 3 = [b, a] := by
      rw [fibG_of_ge_three a b (by omega), fibWord_one, fibWord_two]; rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [dropLast2_eq_take, hF3, hG3]
    · simp [hF3, show Nat.fib 3 = 2 by decide, show ¬Even 3 by decide]
    · simp [hG3, show Nat.fib 3 = 2 by decide, show ¬Even 3 by decide]
  | succ n ih =>
    have hih := ih (by omega)
    have hF : fibWord a b (n + 4) = fibWord a b (n + 2) ++ fibG a b (n + 3) := by
      have := fibWord_eq_fibWord_append_fibG a b (k := n + 4) (by omega)
      simpa using this
    have hG : fibG a b (n + 4) = fibWord a b (n + 2) ++ fibWord a b (n + 3) := by
      simpa using fibG_of_ge_three a b (k := n + 4) (by omega)
    have hlen3 : 2 ≤ Nat.fib (n + 3) := fibWord_two_le_length (by omega)
    have hfib4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
      Nat.fib_add_two (n := n + 2)
    have hpar : Even (n + 4) ↔ ¬Even (n + 3) := by
      rw [show n + 4 = (n + 3) + 1 by omega, Nat.even_add_one]
    refine ⟨?_, ?_, ?_⟩
    · simp only [dropLast2_eq_take, length_fibWord, length_fibG a b (by omega : 3 ≤ n + 4)]
      rw [hF, hG, hfib4]
      have hsub : Nat.fib (n + 2) + Nat.fib (n + 3) - 2 =
          Nat.fib (n + 2) + (Nat.fib (n + 3) - 2) := by omega
      rw [hsub, List.take_append, List.take_append, length_fibWord]
      simp only [Nat.add_sub_cancel_left]
      have h1 : (fibG a b (n + 3)).take (Nat.fib (n + 3) - 2) =
          (fibWord a b (n + 3)).take (Nat.fib (n + 3) - 2) := by
        simpa [dropLast2_eq_take, length_fibWord,
          length_fibG a b (by omega : 3 ≤ n + 3)] using hih.1.symm
      rw [h1]
    · rw [hF, hfib4]
      have hsub : Nat.fib (n + 2) + Nat.fib (n + 3) - 2 =
          Nat.fib (n + 2) + (Nat.fib (n + 3) - 2) := by omega
      rw [hsub, List.drop_append, length_fibWord,
        List.drop_eq_nil_of_le (by rw [length_fibWord]; omega), List.nil_append,
        Nat.add_sub_cancel_left, hih.2.2]
      by_cases hev : Even (n + 3)
      · have hnot : ¬Even (n + 4) := by rw [hpar]; exact not_not.mpr hev
        simp [hev, hnot]
      · have hev4 : Even (n + 4) := hpar.mpr hev
        simp [hev, hev4]
    · rw [hG, hfib4]
      have hsub : Nat.fib (n + 2) + Nat.fib (n + 3) - 2 =
          Nat.fib (n + 2) + (Nat.fib (n + 3) - 2) := by omega
      rw [hsub, List.drop_append, length_fibWord,
        List.drop_eq_nil_of_le (by rw [length_fibWord]; omega), List.nil_append,
        Nat.add_sub_cancel_left, hih.2.1]
      by_cases hev : Even (n + 3)
      · have hnot : ¬Even (n + 4) := by rw [hpar]; exact not_not.mpr hev
        simp [hev, hnot]
      · have hev4 : Even (n + 4) := hpar.mpr hev
        simp [hev, hev4]

/-- **Lemma 2(3) (`main.tex:207`)**: `F_k = G_k[1..f_k - 2] · (G_k[f_k - 1..f_k])^R`. -/
theorem fibWord_eq_fibG_swap {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    fibWord a b k = dropLast2 (fibG a b k) ++ ((fibG a b k).drop (Nat.fib k - 2)).reverse := by
  have ⟨h1, h2, h3⟩ := fibWord_fibG_split a b k hk
  have htake : dropLast2 (fibWord a b k) ++ (fibWord a b k).drop (Nat.fib k - 2) =
      fibWord a b k := by
    simp [dropLast2_eq_take]
  rw [← htake, h1, h2, h3]
  split_ifs <;> rfl

/-- **Lemma 2(4) (`main.tex:208`)**: `G_k = F_k[1..f_k - 2] · (F_k[f_k - 1..f_k])^R`. -/
theorem fibG_eq_fibWord_swap {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    fibG a b k = dropLast2 (fibWord a b k) ++ ((fibWord a b k).drop (Nat.fib k - 2)).reverse := by
  have ⟨h1, h2, h3⟩ := fibWord_fibG_split a b k hk
  have htake : dropLast2 (fibG a b k) ++ (fibG a b k).drop (Nat.fib k - 2) = fibG a b k := by
    simp [dropLast2_eq_take, length_fibG a b hk]
  rw [← htake, ← h1, h2, h3]
  split_ifs <;> rfl

theorem fibWord_eq_dropLast2_append_even {α : Type*} (a b : α) {k : ℕ} (hk : 4 ≤ k)
    (heven : Even k) :
    fibWord a b k = dropLast2 (fibWord a b k) ++ [b, a] := by
  have ⟨_, h2, _⟩ := fibWord_fibG_split a b k (by omega)
  have htake : dropLast2 (fibWord a b k) ++ (fibWord a b k).drop (Nat.fib k - 2) =
      fibWord a b k := by
    simp [dropLast2_eq_take]
  rw [h2] at htake
  simp only [heven, ↓reduceIte] at htake
  exact htake.symm

theorem fibWord_eq_dropLast2_append_odd {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k)
    (hodd : ¬Even k) :
    fibWord a b k = dropLast2 (fibWord a b k) ++ [a, b] := by
  have ⟨_, h2, _⟩ := fibWord_fibG_split a b k hk
  have htake : dropLast2 (fibWord a b k) ++ (fibWord a b k).drop (Nat.fib k - 2) =
      fibWord a b k := by
    simp [dropLast2_eq_take]
  rw [h2] at htake
  simp only [hodd, ↓reduceIte] at htake
  exact htake.symm

/-! ## Fibonacci Morphism `σ`, Avoidance of `aaa` and `bb`, and Synchronization -/

private theorem fibWord_three {α : Type*} (a b : α) : fibWord a b 3 = [a, b] := by
  rw [fibWord_add_three a b 0, fibWord_two, fibWord_one]; rfl

private theorem fibWord_four {α : Type*} (a b : α) : fibWord a b 4 = [a, b, a] := by
  rw [fibWord_add_three a b 1, fibWord_three, fibWord_two]; rfl

private theorem fibWord_five {α : Type*} (a b : α) : fibWord a b 5 = [a, b, a, a, b] := by
  rw [fibWord_add_three a b 2, fibWord_four, fibWord_three]; rfl

private theorem fibWord_six {α : Type*} (a b : α) :
    fibWord a b 6 = [a, b, a, a, b, a, b, a] := by
  rw [fibWord_add_three a b 3, fibWord_five, fibWord_four]; rfl

private theorem fibWord_seven {α : Type*} (a b : α) :
    fibWord a b 7 = [a, b, a, a, b, a, b, a, a, b, a, a, b] := by
  rw [fibWord_add_three a b 4, fibWord_six, fibWord_five]; rfl

private theorem fibWord_eight {α : Type*} (a b : α) :
    fibWord a b 8 = [a, b, a, a, b, a, b, a, a, b, a, a, b, a, b, a, a, b, a, b, a] := by
  rw [fibWord_add_three a b 5, fibWord_seven, fibWord_six]; rfl

theorem fibMorphism_fibWord {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {k : ℕ}, 1 ≤ k → fibMorphism a b (fibWord a b k) = fibWord a b (k + 1)
  | 1, _ => by
    simp [fibWord_one, fibWord_two, fibMorphism_cons, fibMorphism_nil, hab.symm]
  | 2, _ => by
    simp [fibWord_two, fibWord_three, fibMorphism_cons, fibMorphism_nil]
  | n + 3, _ => by
    rw [fibWord_add_three a b n, fibMorphism_append,
      fibMorphism_fibWord hab (by omega : 1 ≤ n + 2),
      fibMorphism_fibWord hab (by omega : 1 ≤ n + 1)]
    rw [show n + 3 + 1 = (n + 1) + 3 by omega, fibWord_add_three a b (n + 1)]

theorem fibMorphism_iterate_fibWord {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ r {k : ℕ}, 1 ≤ k → (fibMorphism a b)^[r] (fibWord a b k) = fibWord a b (k + r)
  | 0, k, _ => by simp
  | r + 1, k, hk => by
    rw [Function.iterate_succ_apply', fibMorphism_iterate_fibWord hab r hk,
      fibMorphism_fibWord hab (by omega), Nat.add_assoc]

theorem fibMorphism_head_a {α : Type*} [DecidableEq α] {a b : α} {w : List α} (hw : w ≠ []) :
    ∃ t, fibMorphism a b w = a :: t := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [fibMorphism_cons]
  split_ifs
  · exact ⟨b :: fibMorphism a b cs, rfl⟩
  · exact ⟨fibMorphism a b cs, rfl⟩

/-- `σ(w)` never contains `bb` for any word `w` (assuming `a ≠ b`). -/
theorem fibMorphism_no_bb {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) (w : List α) :
    ¬([b, b] <:+: fibMorphism a b w) := by
  induction w with
  | nil =>
    rw [fibMorphism_nil]
    rintro ⟨l, r, h⟩
    have := congrArg List.length h
    simp at this
  | cons c cs ih =>
    rw [fibMorphism_cons]
    split_ifs with hc
    · rintro ⟨l, r, h⟩
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact hab h.1.symm
      | cons x l' =>
        cases l' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          cases cs with
          | nil =>
            rw [fibMorphism_nil] at h
            cases h.2.2
          | cons d ds =>
            obtain ⟨t, ht⟩ := fibMorphism_head_a (a := a) (b := b) (w := d :: ds) (by simp)
            rw [ht] at h
            simp only [List.cons.injEq] at h
            exact hab h.2.2.1.symm
        | cons y l'' =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ih ⟨l'', r, h.2.2⟩
    · rintro ⟨l, r, h⟩
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact hab h.1.symm
      | cons x l' =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih ⟨l', r, h.2⟩

/-- `σ(w)` contains no `aaa` whenever `w` is binary with `a ≠ b` and contains no `bb`. -/
theorem fibMorphism_no_aaa {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {w : List α}
    (hbin : IsBinary a b w) (hnobb : ¬([b, b] <:+: w)) :
    ¬([a, a, a] <:+: fibMorphism a b w) := by
  induction w with
  | nil =>
    rw [fibMorphism_nil]
    rintro ⟨l, r, h⟩
    have := congrArg List.length h
    simp at this
  | cons c cs ih =>
    have hbin_cs : IsBinary a b cs := ⟨fun x hx ↦ hbin.mem x (List.mem_cons_of_mem c hx)⟩
    have hnobb_cs : ¬([b, b] <:+: cs) := fun ⟨l, r, h⟩ ↦
      hnobb ⟨c :: l, r, by simpa using congrArg (List.cons c) h⟩
    rw [fibMorphism_cons]
    split_ifs with hc
    · rintro ⟨l, r, h⟩
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact hab h.2.1
      | cons x l' =>
        cases l' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
          exact hab h.2.1
        | cons y l'' =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ih hbin_cs hnobb_cs ⟨l'', r, h.2.2⟩
    · have hcb : c = b := (hbin.mem c (List.mem_cons_self ..)).resolve_left hc
      rintro ⟨l, r, h⟩
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        cases cs with
        | nil =>
          rw [fibMorphism_nil] at h
          cases h.2
        | cons d ds =>
          have hd_ne_b : d ≠ b := fun hdb ↦
            hnobb ⟨[], ds, by simp [hcb, hdb]⟩
          have hda : d = a :=
            (hbin.mem d (List.mem_cons_of_mem c (List.mem_cons_self ..))).resolve_right hd_ne_b
          rw [fibMorphism_cons] at h
          simp only [hda, ↓reduceIte, List.cons_append, List.cons.injEq] at h
          exact hab h.2.2.1
      | cons x l' =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih hbin_cs hnobb_cs ⟨l', r, h.2⟩

/-- **Lemma 2(5) (`itFibAAA`, `main.tex:209`)**: `bb` does not occur in `F_k` for any `k`. -/
theorem fibWord_no_bb {α : Type*} {a b : α} (hab : a ≠ b) (k : ℕ) :
    ¬([b, b] <:+: fibWord a b k) := by
  classical
  cases k with
  | zero =>
    rintro ⟨l, r, h⟩; have := congrArg List.length h; simp at this
  | succ m =>
    cases m with
    | zero =>
      rintro ⟨l, r, h⟩
      have := congrArg List.length h
      simp at this
      omega
    | succ m' =>
      rw [← fibMorphism_fibWord hab (by omega : 1 ≤ m' + 1)]
      exact fibMorphism_no_bb hab _

/-- **Lemma 2(5) (`itFibAAA`, `main.tex:209`)**: `aaa` does not occur in `F_k` for any `k`. -/
theorem fibWord_no_aaa {α : Type*} {a b : α} (hab : a ≠ b) (k : ℕ) :
    ¬([a, a, a] <:+: fibWord a b k) := by
  classical
  cases k with
  | zero =>
    rintro ⟨l, r, h⟩; have := congrArg List.length h; simp at this
  | succ m =>
    cases m with
    | zero =>
      rintro ⟨l, r, h⟩
      have := congrArg List.length h
      simp at this
      omega
    | succ m' =>
      rw [← fibMorphism_fibWord hab (by omega : 1 ≤ m' + 1)]
      exact fibMorphism_no_aaa hab (isBinary_fibWord a b (m' + 1)) (fibWord_no_bb hab (m' + 1))

/-- Every occurrence in `σ(w)` of a word starting with `a` starts at a `σ`-block boundary. -/
theorem fibMorphism_occ_aligned_of_head_a {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {u w : List α} {p : ℕ} (hu : ∃ u', u = a :: u') (hocc : IsOccAt u (fibMorphism a b w) p) :
    ∃ j ≤ w.length, p = (fibMorphism a b (w.take j)).length ∧ u <+: fibMorphism a b (w.drop j) := by
  obtain ⟨u', rfl⟩ := hu
  induction w generalizing p with
  | nil =>
    rw [fibMorphism_nil] at hocc
    have := hocc.le_length; simp at this
  | cons c cs ih =>
    rw [fibMorphism_cons] at hocc
    split_ifs at hocc with hc
    · rcases p with _ | p'
      · refine ⟨0, Nat.zero_le _, by simp, ?_⟩
        simpa [fibMorphism_cons, hc] using hocc.prefix_drop
      · rcases p' with _ | p''
        · exfalso
          have hpref := hocc.prefix_drop
          simp only [List.cons_append, List.drop_succ_cons, List.drop_zero] at hpref
          obtain ⟨t, ht⟩ := hpref
          simp only [List.cons_append, List.cons.injEq] at ht
          exact hab ht.1
        · have hocc' : IsOccAt (a :: u') (fibMorphism a b cs) p'' := by
            refine ⟨by have := hocc.le_length; simp at this ⊢; omega, ?_⟩
            simpa [List.cons_append] using hocc.prefix_drop
          obtain ⟨j, hj, hp, hpref⟩ := ih hocc'
          refine ⟨j + 1, by simp; omega, ?_, hpref⟩
          simp [fibMorphism_cons, hc, hp]
    · rcases p with _ | p'
      · refine ⟨0, Nat.zero_le _, by simp, ?_⟩
        simpa [fibMorphism_cons, hc] using hocc.prefix_drop
      · have hocc' : IsOccAt (a :: u') (fibMorphism a b cs) p' := by
          refine ⟨by have := hocc.le_length; simp at this ⊢; omega, ?_⟩
          simpa [List.cons_append] using hocc.prefix_drop
        obtain ⟨j, hj, hp, hpref⟩ := ih hocc'
        refine ⟨j + 1, by simp; omega, ?_, hpref⟩
        simp [fibMorphism_cons, hc, hp]

/-- Prefix pullback for `σ` on binary words with no `bb`: if `σ(u) <+: σ(w)` and `u` has no `bb`,
then either `u <+: w` or `u = u₀ ++ [b]` and `u₀ ++ [a] <+: w`. -/
theorem fibMorphism_prefix_cases {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {u w : List α}, IsBinary a b u → IsBinary a b w → ¬([b, b] <:+: u) → ¬([b, b] <:+: w) →
      fibMorphism a b u <+: fibMorphism a b w →
        u <+: w ∨ ∃ u₀, u = u₀ ++ [b] ∧ u₀ ++ [a] <+: w
  | [], _, _, _, _, _, _ => Or.inl (List.nil_prefix)
  | c :: us, w, hbin_u, hbin_w, hnobb_u, hnobb_w, hpref => by
    cases w with
    | nil =>
      rw [fibMorphism_nil, fibMorphism_cons] at hpref
      have := hpref.length_le
      split_ifs at this <;> simp at this
    | cons d ws =>
      have hbin_us : IsBinary a b us := ⟨fun x hx ↦ hbin_u.mem x (List.mem_cons_of_mem c hx)⟩
      have hbin_ws : IsBinary a b ws := ⟨fun x hx ↦ hbin_w.mem x (List.mem_cons_of_mem d hx)⟩
      have hnobb_us : ¬([b, b] <:+: us) := fun ⟨l, r, h⟩ ↦
        hnobb_u ⟨c :: l, r, by simpa using congrArg (List.cons c) h⟩
      have hnobb_ws : ¬([b, b] <:+: ws) := fun ⟨l, r, h⟩ ↦
        hnobb_w ⟨d :: l, r, by simpa using congrArg (List.cons d) h⟩
      rw [fibMorphism_cons, fibMorphism_cons] at hpref
      rcases hbin_u.mem c (List.mem_cons_self ..) with hc | hc <;>
        rcases hbin_w.mem d (List.mem_cons_self ..) with hd | hd
      · simp only [hc, hd, ↓reduceIte, List.cons_append, List.nil_append, List.cons_prefix_cons,
          true_and] at hpref
        rcases fibMorphism_prefix_cases hab hbin_us hbin_ws hnobb_us hnobb_ws hpref with
          h1 | ⟨u₀, hu₀, h2⟩
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨hc.trans hd.symm, h1⟩)
        · exact Or.inr ⟨a :: u₀, by simp [hc, hu₀], by simp [hd, h2]⟩
      · simp only [hc, hd, ↓reduceIte, hab.symm, List.cons_append, List.nil_append,
          List.cons_prefix_cons, true_and] at hpref
        exfalso
        cases ws with
        | nil =>
          rw [fibMorphism_nil] at hpref
          have := hpref.length_le; simp at this
        | cons w₁ ws' =>
          obtain ⟨t, ht⟩ := fibMorphism_head_a (a := a) (b := b) (w := w₁ :: ws') (by simp)
          rw [ht] at hpref
          obtain ⟨t', ht'⟩ := hpref
          simp only [List.cons_append, List.cons.injEq] at ht'
          exact hab ht'.1.symm
      · simp only [hc, hd, hab.symm, ↓reduceIte, List.cons_append, List.nil_append,
          List.cons_prefix_cons, true_and] at hpref
        cases us with
        | nil =>
          refine Or.inr ⟨[], by simp [hc], ?_⟩
          simp [hd]
        | cons u₁ us' =>
          exfalso
          obtain ⟨t, ht⟩ := fibMorphism_head_a (a := a) (b := b) (w := u₁ :: us') (by simp)
          rw [ht] at hpref
          obtain ⟨t', ht'⟩ := hpref
          simp only [List.cons_append, List.cons.injEq] at ht'
          exact hab ht'.1
      · simp only [hc, hd, hab.symm, ↓reduceIte, List.cons_append, List.nil_append,
          List.cons_prefix_cons, true_and] at hpref
        rcases fibMorphism_prefix_cases hab hbin_us hbin_ws hnobb_us hnobb_ws hpref with
          h1 | ⟨u₀, hu₀, h2⟩
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨hc.trans hd.symm, h1⟩)
        · exact Or.inr ⟨b :: u₀, by simp [hc, hu₀], by simp [hd, h2]⟩

/-- For `m ≥ 4`, `F_m` ends with `a` (if `m` is even) or `aab` (if `m` is odd). -/
theorem fibWord_odd_ends_with_aab {α : Type*} (a b : α) {m : ℕ} (hm : 5 ≤ m) (hodd : ¬Even m) :
    ∃ u, fibWord a b m = u ++ [a, a, b] := by
  have hsuf : fibWord a b 5 <:+ fibWord a b m :=
    fibWord_suffix_of_even_diff a b (by omega) hm (by
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hodd
      exact ⟨k - 2, by omega⟩)
  obtain ⟨p, hp⟩ := hsuf
  have h5 : fibWord a b 5 = [a, b, a, a, b] := fibWord_five a b
  rw [h5] at hp
  exact ⟨p ++ [a, b], by rw [← hp]; simp [List.append_assoc]⟩

/-- For `m ≥ 4` and binary `w` with no `aaa` and no `bb`, `F_{m+1} <+: σ(w) ↔ F_m <+: w`. -/
theorem fibMorphism_prefix_fibWord_iff {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {m : ℕ} (hm : 4 ≤ m) {w : List α} (hbin : IsBinary a b w)
    (hnoaaa : ¬([a, a, a] <:+: w)) (hnobb : ¬([b, b] <:+: w)) :
    fibWord a b (m + 1) <+: fibMorphism a b w ↔ fibWord a b m <+: w := by
  constructor
  · intro hpref
    rw [← fibMorphism_fibWord hab (by omega : 1 ≤ m)] at hpref
    rcases fibMorphism_prefix_cases hab (isBinary_fibWord a b m) hbin
        (fibWord_no_bb hab m) hnobb hpref with h1 | ⟨u₀, hu₀, h2⟩
    · exact h1
    · exfalso
      by_cases hev : Even m
      · have hend := fibWord_eq_dropLast2_append_even a b hm hev
        rw [hu₀] at hend
        have hlast := congrArg List.getLast? hend
        simp at hlast
        exact hab hlast.symm
      · have hm5 : 5 ≤ m := by
          have hne4 : m ≠ 4 := fun h ↦ hev (h ▸ ⟨2, rfl⟩)
          omega
        obtain ⟨u, hu⟩ := fibWord_odd_ends_with_aab a b hm5 hev
        rw [hu] at hu₀
        have hu' : u₀ = u ++ [a, a] := by
          have : (u ++ [a, a]) ++ [b] = u₀ ++ [b] := by simpa [List.append_assoc] using hu₀
          exact (List.append_cancel_right this).symm
        rw [hu'] at h2
        obtain ⟨t, ht⟩ := h2
        exact hnoaaa ⟨u, t, by rw [← ht]; simp [List.append_assoc]⟩
  · rintro ⟨t, rfl⟩
    rw [← fibMorphism_fibWord hab (by omega : 1 ≤ m), fibMorphism_append]
    exact List.prefix_append _ _

theorem fibMorphism_take_length_strictMono {α : Type*} [DecidableEq α] (a b : α) (w : List α)
    {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    (fibMorphism a b (w.take i)).length < (fibMorphism a b (w.take j)).length := by
  have hsplit : w.take j = w.take i ++ (w.drop i).take (j - i) := by
    have h1 : w.take j = (w.take j).take i ++ (w.take j).drop i := (List.take_append_drop i _).symm
    rw [h1, List.take_take, Nat.min_eq_left (le_of_lt hij), List.drop_take]
  rw [hsplit, fibMorphism_append, List.length_append]
  have hne : (w.drop i).take (j - i) ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen
    omega
  obtain ⟨t, ht⟩ := fibMorphism_head_a (a := a) (b := b) hne
  have hpos : 0 < (fibMorphism a b ((w.drop i).take (j - i))).length := by rw [ht]; simp
  omega

/-- Occurrence bijection under `σ`: for `4 ≤ m ≤ k`, the occurrences of `F_{m+1}` in `F_{k+1}`
are precisely the images of the occurrences of `F_m` in `F_k` under `j ↦ |σ(F_k.take j)|`. -/
theorem occPositions_fibWord_succ_eq_map {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {m k : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k) :
    occPositions (fibWord a b (m + 1)) (fibWord a b (k + 1)) =
      (occPositions (fibWord a b m) (fibWord a b k)).map
        (fun j ↦ (fibMorphism a b ((fibWord a b k).take j)).length) := by
  let Fk := fibWord a b k
  let f : ℕ → ℕ := fun j ↦ (fibMorphism a b (Fk.take j)).length
  have hFk1 : fibWord a b (k + 1) = fibMorphism a b Fk :=
    (fibMorphism_fibWord hab (by omega : 1 ≤ k)).symm
  have hsort : ((occPositions (fibWord a b m) Fk).map f).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (pairwise_lt_occPositions (fibWord a b m) Fk).imp_of_mem ?_
    intro i j hi hj hij
    have hjle : j ≤ Fk.length := by
      have := (mem_occPositions.mp hj).le_length; omega
    exact fibMorphism_take_length_strictMono a b Fk hij hjle
  apply occPositions_eq_iff hsort
  intro p
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hocc_j := mem_occPositions.mp hj
    have hj_le : j ≤ Fk.length := by have := hocc_j.le_length; omega
    have hdrop_bin : IsBinary a b (Fk.drop j) :=
      ⟨fun c hc ↦ (isBinary_fibWord a b k).mem c (List.mem_of_mem_drop hc)⟩
    have hdrop_noaaa : ¬([a, a, a] <:+: Fk.drop j) := fun ⟨l, r, h⟩ ↦
      fibWord_no_aaa hab k ⟨Fk.take j ++ l, r, by
        calc (Fk.take j ++ l) ++ [a, a, a] ++ r
            = Fk.take j ++ (l ++ [a, a, a] ++ r) := by simp [List.append_assoc]
          _ = Fk.take j ++ Fk.drop j := by rw [h]
          _ = Fk := List.take_append_drop j Fk⟩
    have hdrop_nobb : ¬([b, b] <:+: Fk.drop j) := fun ⟨l, r, h⟩ ↦
      fibWord_no_bb hab k ⟨Fk.take j ++ l, r, by
        calc (Fk.take j ++ l) ++ [b, b] ++ r
            = Fk.take j ++ (l ++ [b, b] ++ r) := by simp [List.append_assoc]
          _ = Fk.take j ++ Fk.drop j := by rw [h]
          _ = Fk := List.take_append_drop j Fk⟩
    have hpref : fibWord a b (m + 1) <+: fibMorphism a b (Fk.drop j) :=
      (fibMorphism_prefix_fibWord_iff hab hm hdrop_bin hdrop_noaaa hdrop_nobb).mpr
        hocc_j.prefix_drop
    have hsplit : fibWord a b (k + 1) =
        fibMorphism a b (Fk.take j) ++ fibMorphism a b (Fk.drop j) := by
      rw [hFk1, ← fibMorphism_append, List.take_append_drop]
    refine ⟨?_, ?_⟩
    · have hle := hpref.length_le
      rw [hsplit, List.length_append]
      exact Nat.add_le_add_left hle _
    · rw [hsplit, List.drop_left]
      exact hpref
  · intro hocc
    have hhead : ∃ u', fibWord a b (m + 1) = a :: u' := by
      have hne := fibWord_ne_nil a b (k := m + 1) (by omega)
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
      have h0 : c = a := by
        have := fibWord_getElem_zero a b (k := m + 1) (by omega)
        simpa [hc] using this
      exact ⟨cs, h0 ▸ hc⟩
    rw [hFk1] at hocc
    obtain ⟨j, hj_le, rfl, hpref⟩ := fibMorphism_occ_aligned_of_head_a hab hhead hocc
    have hdrop_bin : IsBinary a b (Fk.drop j) :=
      ⟨fun c hc ↦ (isBinary_fibWord a b k).mem c (List.mem_of_mem_drop hc)⟩
    have hdrop_noaaa : ¬([a, a, a] <:+: Fk.drop j) := fun ⟨l, r, h⟩ ↦
      fibWord_no_aaa hab k ⟨Fk.take j ++ l, r, by
        calc (Fk.take j ++ l) ++ [a, a, a] ++ r
            = Fk.take j ++ (l ++ [a, a, a] ++ r) := by simp [List.append_assoc]
          _ = Fk.take j ++ Fk.drop j := by rw [h]
          _ = Fk := List.take_append_drop j Fk⟩
    have hdrop_nobb : ¬([b, b] <:+: Fk.drop j) := fun ⟨l, r, h⟩ ↦
      fibWord_no_bb hab k ⟨Fk.take j ++ l, r, by
        calc (Fk.take j ++ l) ++ [b, b] ++ r
            = Fk.take j ++ (l ++ [b, b] ++ r) := by simp [List.append_assoc]
          _ = Fk.take j ++ Fk.drop j := by rw [h]
          _ = Fk := List.take_append_drop j Fk⟩
    have hpref_j : fibWord a b m <+: Fk.drop j :=
      (fibMorphism_prefix_fibWord_iff hab hm hdrop_bin hdrop_noaaa hdrop_nobb).mp hpref
    refine ⟨j, mem_occPositions.mpr ⟨?_, hpref_j⟩, rfl⟩
    have := hpref_j.length_le
    rw [List.length_drop] at this
    omega

/-- Multi-step `σ`-alignment: for `3 ≤ i` and `i + 1 ≤ k`, every occurrence of `F_{i+1}` in
`F_k = σ^{i-1}(F_{k-i+1})` starts at a `σ^{i-1}`-block boundary. -/
theorem fibWord_occ_sigma_aligned {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {i k p : ℕ} (hi : 3 ≤ i) (hik : i + 1 ≤ k)
    (hocc : IsOccAt (fibWord a b (i + 1)) (fibWord a b k) p) :
    ∃ j ≤ Nat.fib (k - i + 1),
      p = ((fibMorphism a b)^[i - 1] ((fibWord a b (k - i + 1)).take j)).length ∧
      fibWord a b (i + 1) <+:
        (fibMorphism a b)^[i - 1] ((fibWord a b (k - i + 1)).drop j) := by
  -- Prove by induction on `i ≥ 3`!
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 3 := ⟨i - 3, by omega⟩
  induction r generalizing k p with
  | zero =>
    -- Base case `i = 3`: `F_4 = aba` in `F_k = σ²(F_{k-2})`.
    have hFk : fibWord a b k = fibMorphism a b (fibWord a b (k - 1)) := by
      have := fibMorphism_fibWord hab (k := k - 1) (by omega)
      simpa [show k - 1 + 1 = k by omega] using this.symm
    have hFk1 : fibWord a b (k - 1) = fibMorphism a b (fibWord a b (k - 2)) := by
      have := fibMorphism_fibWord hab (k := k - 2) (by omega)
      simpa [show k - 2 + 1 = k - 1 by omega] using this.symm
    have hF4 : fibWord a b 4 = [a, b, a] := fibWord_four a b
    rw [hFk] at hocc
    obtain ⟨j₁, hj₁_le, hp₁, hpref₁⟩ :=
      fibMorphism_occ_aligned_of_head_a hab (u := fibWord a b 4) ⟨[b, a], hF4⟩ hocc
    -- `F_4 = aba <+: σ((F_{k-1}).drop j₁)` implies `(F_{k-1}).drop j₁` starts with `a`!
    have hj₁_head : ∃ t, (fibWord a b (k - 1)).drop j₁ = a :: t := by
      cases hdrop : (fibWord a b (k - 1)).drop j₁ with
      | nil =>
        rw [hdrop, fibMorphism_nil, hF4] at hpref₁
        have := hpref₁.length_le; simp at this
      | cons c cs =>
        rw [hdrop, fibMorphism_cons, hF4] at hpref₁
        rcases (isBinary_fibWord a b (k - 1)).mem c (by
          have : c ∈ (fibWord a b (k - 1)).drop j₁ := by rw [hdrop]; simp
          exact List.mem_of_mem_drop this) with hc | hc
        · exact ⟨cs, hc ▸ rfl⟩
        · exfalso
          simp only [hc, hab.symm, ↓reduceIte, List.singleton_append, List.cons_prefix_cons,
            true_and] at hpref₁
          cases cs with
          | nil =>
            rw [fibMorphism_nil] at hpref₁
            have := hpref₁.length_le; simp at this
          | cons c₁ cs' =>
            obtain ⟨t, ht⟩ := fibMorphism_head_a (a := a) (b := b) (w := c₁ :: cs') (by simp)
            rw [ht] at hpref₁
            obtain ⟨t', ht'⟩ := hpref₁
            simp only [List.cons_append, List.cons.injEq] at ht'
            exact hab ht'.1.symm
    obtain ⟨t, ht⟩ := hj₁_head
    have hocc₁ : IsOccAt [a] (fibMorphism a b (fibWord a b (k - 2))) j₁ := by
      rw [← hFk1]
      refine ⟨?_, ?_⟩
      · have hlen := congrArg List.length ht
        rw [List.length_drop, List.length_cons] at hlen
        simp only [List.length_cons, List.length_nil]
        omega
      · rw [ht]; exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
    obtain ⟨j₂, hj₂_le, hj₁_eq, hpref₂⟩ :=
      fibMorphism_occ_aligned_of_head_a hab (u := [a]) ⟨[], rfl⟩ hocc₁
    have htake_eq : (fibWord a b (k - 1)).take j₁ =
        fibMorphism a b ((fibWord a b (k - 2)).take j₂) := by
      have hsplit : fibWord a b (k - 1) =
          fibMorphism a b ((fibWord a b (k - 2)).take j₂) ++
            fibMorphism a b ((fibWord a b (k - 2)).drop j₂) := by
        rw [hFk1, ← fibMorphism_append, List.take_append_drop]
      rw [hsplit, hj₁_eq, List.take_left]
    have hdrop_eq : (fibWord a b (k - 1)).drop j₁ =
        fibMorphism a b ((fibWord a b (k - 2)).drop j₂) := by
      have hsplit : fibWord a b (k - 1) =
          fibMorphism a b ((fibWord a b (k - 2)).take j₂) ++
            fibMorphism a b ((fibWord a b (k - 2)).drop j₂) := by
        rw [hFk1, ← fibMorphism_append, List.take_append_drop]
      rw [hsplit, hj₁_eq, List.drop_left]
    have hsub : k - (0 + 3) + 1 = k - 2 := by omega
    rw [hsub]
    refine ⟨j₂, by rw [length_fibWord] at hj₂_le; exact hj₂_le, ?_, ?_⟩
    · simp only [Nat.zero_add, show 3 - 1 = 2 by omega, Function.iterate_succ_apply',
        Function.iterate_zero, id_eq]
      rw [← htake_eq, hp₁]
    · simp only [Nat.zero_add, show 3 - 1 = 2 by omega, Function.iterate_succ_apply',
        Function.iterate_zero, id_eq]
      rw [← hdrop_eq]
      exact hpref₁
  | succ r ih =>
    -- Step `r + 4`: pull back `F_{r+5}` in `F_k = σ(F_{k-1})` to `F_{r+4}` in `F_{k-1}`!
    have hmem : p ∈ occPositions (fibWord a b (r + 4 + 1)) (fibWord a b k) :=
      mem_occPositions.mpr hocc
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, occPositions_fibWord_succ_eq_map hab (by omega : 4 ≤ r + 4) (by omega),
      List.mem_map] at hmem
    obtain ⟨p', hp', hp_eq⟩ := hmem
    obtain ⟨j, hj_le, hp'_eq, hpref'⟩ := ih (by omega) (by omega) (mem_occPositions.mp hp')
    have hsub : k - (r + 1 + 3) + 1 = k - 1 - (r + 3) + 1 := by omega
    rw [hsub]
    refine ⟨j, hj_le, ?_, ?_⟩
    · have htake : (fibWord a b (k - 1)).take p' =
          (fibMorphism a b)^[r + 3 - 1] ((fibWord a b (k - 1 - (r + 3) + 1)).take j) := by
        have hF : fibWord a b (k - 1) =
            (fibMorphism a b)^[r + 3 - 1] (fibWord a b (k - 1 - (r + 3) + 1)) := by
          rw [fibMorphism_iterate_fibWord hab (r + 3 - 1) (by omega)]
          congr 1; omega
        have hsplit : (fibMorphism a b)^[r + 3 - 1] (fibWord a b (k - 1 - (r + 3) + 1)) =
            (fibMorphism a b)^[r + 3 - 1] ((fibWord a b (k - 1 - (r + 3) + 1)).take j) ++
              (fibMorphism a b)^[r + 3 - 1] ((fibWord a b (k - 1 - (r + 3) + 1)).drop j) := by
          have hiter_app : ∀ t (u v : List α),
              (fibMorphism a b)^[t] (u ++ v) =
                (fibMorphism a b)^[t] u ++ (fibMorphism a b)^[t] v := by
            intro t; induction t with
            | zero => simp
            | succ t iht => intro u v; simp [Function.iterate_succ_apply', iht, fibMorphism_append]
          rw [← hiter_app, List.take_append_drop]
        rw [hF, hsplit, hp'_eq, List.take_left]
      have hexp : r + 1 + 3 - 1 = (r + 3 - 1) + 1 := by omega
      rw [hexp, Function.iterate_succ_apply', ← htake, hp_eq]
    · have hexp : r + 1 + 3 - 1 = (r + 3 - 1) + 1 := by omega
      rw [hexp, Function.iterate_succ_apply', show r + 1 + 3 + 1 = (r + 3 + 1) + 1 by omega,
        ← fibMorphism_fibWord hab (by omega : 1 ≤ r + 3 + 1)]
      obtain ⟨t, ht⟩ := hpref'
      rw [← ht, fibMorphism_append]
      exact List.prefix_append _ _

/-! ## Lemma 2(2), Lemma 2(1), Lemma 2(6), Lemma 3, and Corollary 2 -/

private theorem fib_sub_two_add {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 2 + 1 = k - 1 := by omega
  conv_lhs => rw [h1]
  rw [Nat.fib_add_two, h2]

private theorem fibMorphism_iterate_append {α : Type*} [DecidableEq α] (a b : α) :
    ∀ t (u v : List α),
      (fibMorphism a b)^[t] (u ++ v) =
        (fibMorphism a b)^[t] u ++ (fibMorphism a b)^[t] v
  | 0, _, _ => rfl
  | t + 1, u, v => by
    simp [Function.iterate_succ_apply', fibMorphism_iterate_append a b t, fibMorphism_append]

/-- Compute `(fibMorphism a b ((fibWord a b k).take (Nat.fib j))).length = Nat.fib (j + 1)`
whenever `2 ≤ j ≤ k`. -/
theorem fibMorphism_take_fib_length {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    (fibMorphism a b ((fibWord a b k).take (Nat.fib j))).length = Nat.fib (j + 1) := by
  obtain ⟨t, ht⟩ := fibWord_prefix_le a b hj hjk
  have htake : (fibWord a b k).take (Nat.fib j) = fibWord a b j := by
    rw [← ht, ← length_fibWord a b j, List.take_left]
  rw [htake, fibMorphism_fibWord hab (by omega), length_fibWord]

/-- **Lemma 2(2) (`itFibThreeOccs`, `main.tex:206`)**: For every `k ≥ 6`, `F_{k-2}` has exactly
three occurrences in `F_k`, at `0`-based positions `0`, `f_{k-2}`, and `f_{k-1}`
(1-based: `1`, `f_{k-2}+1`, `f_{k-1}+1`). -/
theorem occPositions_fibWord_sub_two {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {k : ℕ}, 6 ≤ k →
      occPositions (fibWord a b (k - 2)) (fibWord a b k) =
        [0, Nat.fib (k - 2), Nat.fib (k - 1)] := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 6 := ⟨k - 6, by omega⟩
  induction n with
  | zero =>
    apply occPositions_eq_iff (by decide)
    intro i
    simp only [Nat.zero_add, show 6 - 2 = 4 by decide, show 6 - 1 = 5 by decide,
      show Nat.fib 4 = 3 by decide, show Nat.fib 5 = 5 by decide,
      List.mem_cons, List.not_mem_nil, or_false]
    have hF4 : fibWord a b 4 = [a, b, a] := fibWord_four a b
    have hF6 : fibWord a b 6 = [a, b, a, a, b, a, b, a] := fibWord_six a b
    rw [hF4, hF6, isOccAt_iff_extract]
    constructor
    · rintro (rfl | rfl | rfl) <;> simp
    · rintro ⟨hlen, htake⟩
      simp only [List.length_cons, List.length_nil] at hlen
      have hi : i ≤ 5 := by omega
      interval_cases i <;> simp [hab, hab.symm] at htake ⊢
  | succ n ih =>
    have hstep := occPositions_fibWord_succ_eq_map hab
      (m := n + 4) (k := n + 6) (by omega) (by omega)
    have h1 : n + 1 + 6 - 2 = n + 4 + 1 := by omega
    have h2 : n + 1 + 6 = n + 6 + 1 := by omega
    rw [h1, h2, hstep, show n + 4 = n + 6 - 2 by omega, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.take_zero, fibMorphism_nil, List.length_nil]
    rw [fibMorphism_take_fib_length hab (by omega) (by omega),
      fibMorphism_take_fib_length hab (by omega) (by omega)]
    congr 2

/-- **Lemma 2(1) (`itFibPropBorder`, `main.tex:205`)**: For every `k ≥ 4`, the length of the
longest border of `F_k` is `f_{k-2}`. -/
theorem longestBorderLen_fibWord {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {k : ℕ}
    (hk : 4 ≤ k) :
    longestBorderLen (fibWord a b k) = Nat.fib (k - 2) := by
  rw [longestBorderLen_eq_iff (fibWord_ne_nil a b (by omega))]
  have hlt : Nat.fib (k - 2) < (fibWord a b k).length := by
    rw [length_fibWord]
    have hfib := fib_sub_two_add (k := k) (by omega)
    have hpos : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
    omega
  have hborder : (fibWord a b k).take (Nat.fib (k - 2)) =
      (fibWord a b k).drop ((fibWord a b k).length - Nat.fib (k - 2)) := by
    have hF :
        fibWord a b k = fibWord a b (k - 2) ++ fibWord a b (k - 3) ++ fibWord a b (k - 2) := by
      rw [fibWord_succ_succ a b (by omega), fibWord_succ_succ a b (by omega)]
      congr 2
    have h1 : (fibWord a b k).take (Nat.fib (k - 2)) = fibWord a b (k - 2) := by
      rw [hF, List.append_assoc, ← length_fibWord a b (k - 2), List.take_left]
    have h2 : (fibWord a b k).drop ((fibWord a b k).length - Nat.fib (k - 2)) =
        fibWord a b (k - 2) := by
      rw [hF]
      simp only [List.length_append, length_fibWord]
      have hsub : Nat.fib (k - 2) + Nat.fib (k - 3) + Nat.fib (k - 2) - Nat.fib (k - 2) =
          (fibWord a b (k - 2) ++ fibWord a b (k - 3)).length := by
        simp
      rw [hsub, List.drop_left]
    rw [h1, h2]
  refine ⟨⟨hlt, hborder⟩, fun L hL hLborder ↦ ?_⟩
  rcases le_or_gt k 5 with hk5 | hk6
  · interval_cases k
    · have hF4 : fibWord a b 4 = [a, b, a] := fibWord_four a b
      rw [hF4] at hL hLborder
      simp only [List.length_cons, List.length_nil] at hL hLborder
      have : Nat.fib (4 - 2) = 1 := by decide
      rw [this]
      interval_cases L
      · omega
      · omega
      · simp [hab] at hLborder
    · have hF5 : fibWord a b 5 = [a, b, a, a, b] := fibWord_five a b
      rw [hF5] at hL hLborder
      simp only [List.length_cons, List.length_nil] at hL hLborder
      have : Nat.fib (5 - 2) = 2 := by decide
      rw [this]
      interval_cases L
      · omega
      · omega
      · omega
      · simp [hab, hab.symm] at hLborder
      · simp [hab, hab.symm] at hLborder
  · by_contra hgt
    push Not at hgt
    -- Since `f_{k-2} < L < f_k`, `F_{k-2}` is a prefix of `F_k.take L = F_k.drop (f_k - L)`.
    have hlen_k : (fibWord a b k).length = Nat.fib k := length_fibWord a b k
    have hocc : IsOccAt (fibWord a b (k - 2)) (fibWord a b k) (Nat.fib k - L) := by
      refine ⟨by rw [hlen_k, length_fibWord]; omega, ?_⟩
      rw [hlen_k] at hLborder
      rw [← hLborder]
      obtain ⟨t, ht⟩ := fibWord_prefix_le a b (by omega : 2 ≤ k - 2) (by omega : k - 2 ≤ k)
      have htake : (fibWord a b k).take (Nat.fib (k - 2)) = fibWord a b (k - 2) := by
        rw [← ht, ← length_fibWord a b (k - 2), List.take_left]
      rw [← htake, ← Nat.min_eq_left (le_of_lt hgt), ← List.take_take]
      exact List.take_prefix _ _
    have hmem : Nat.fib k - L ∈ occPositions (fibWord a b (k - 2)) (fibWord a b k) :=
      mem_occPositions.mpr hocc
    rw [occPositions_fibWord_sub_two hab hk6] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hfib := fib_sub_two_add (k := k) (by omega)
    rcases hmem with h0 | hmid | hend
    · omega
    · have hLeq : L = Nat.fib (k - 1) := by omega
      rw [hlen_k, hmid, hLeq] at hLborder
      -- `F_k.take f_{k-1} = F_{k-1}`, while `F_k.drop f_{k-2} = F_{k-3} ++ F_{k-2} = G_{k-1}`!
      have hLHS : (fibWord a b k).take (Nat.fib (k - 1)) = fibWord a b (k - 1) := by
        rw [fibWord_succ_succ a b (by omega), ← length_fibWord a b (k - 1), List.take_left]
      have hRHS : (fibWord a b k).drop (Nat.fib (k - 2)) = fibG a b (k - 1) := by
        rw [fibWord_eq_fibWord_append_fibG a b (by omega), ← length_fibWord a b (k - 2),
          List.drop_left]
      rw [hLHS, hRHS] at hLborder
      have ⟨_, hFend, hGend⟩ := fibWord_fibG_split a b (k - 1) (by omega)
      have hdrop := congrArg (List.drop (Nat.fib (k - 1) - 2)) hLborder
      rw [hFend, hGend] at hdrop
      split_ifs at hdrop <;> simp [hab, hab.symm] at hdrop
    · omega

/-- Boundary counterexample to Lemma 2(1) (`main.tex:205`) at `k = 3`: `F_3 = ab` has longest
border length `0 ≠ 1 = f_1` whenever `a ≠ b`. -/
theorem longestBorderLen_fibWord_three_ne {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    longestBorderLen (fibWord a b 3) ≠ Nat.fib (3 - 2) := by
  have h0 : longestBorderLen (fibWord a b 3) = 0 := by
    rw [longestBorderLen_eq_iff (fibWord_ne_nil a b (by omega))]
    have hF3 : fibWord a b 3 = [a, b] := fibWord_three a b
    rw [hF3]
    refine ⟨⟨by simp, by simp⟩, fun L hL htake ↦ ?_⟩
    simp only [List.length_cons, List.length_nil] at hL htake
    interval_cases L
    · exact le_rfl
    · simp [hab] at htake
  rw [h0]
  decide

/-- **Lemma 2(6) (`itFibPrimitivity`, `main.tex:210`)**: `F_k` is primitive for every `k ≥ 1`. -/
theorem isPrimitive_fibWord {α : Type*} {a b : α} (hab : a ≠ b) {k : ℕ}
    (hk : 1 ≤ k) :
    IsPrimitive (fibWord a b k) := by
  classical
  refine ⟨fibWord_ne_nil a b hk, fun x m hx hm hpow ↦ ?_⟩
  rcases le_or_gt k 3 with hk3 | hk4
  · interval_cases k
    · have hlen := congrArg List.length hpow
      rw [length_fibWord, length_wordPow] at hlen
      have hxpos : 1 ≤ x.length := List.length_pos_of_ne_nil hx
      have : Nat.fib 1 = 1 := by decide
      nlinarith
    · have hlen := congrArg List.length hpow
      rw [length_fibWord, length_wordPow] at hlen
      have hxpos : 1 ≤ x.length := List.length_pos_of_ne_nil hx
      have : Nat.fib 2 = 1 := by decide
      nlinarith
    · have hlen := congrArg List.length hpow
      rw [length_fibWord, length_wordPow] at hlen
      have hxpos : 1 ≤ x.length := List.length_pos_of_ne_nil hx
      have : Nat.fib 3 = 2 := by decide
      have hm2 : m = 2 := by nlinarith
      have hx1 : x.length = 1 := by nlinarith
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hx1
      rw [hm2, wordPow_two] at hpow
      have hF3 : fibWord a b 3 = [a, b] := fibWord_three a b
      rw [hF3] at hpow
      simp only [List.singleton_append, List.cons.injEq] at hpow
      exact hab (hpow.1.trans hpow.2.1.symm)
  · -- For `k ≥ 4`, `x^(m-1)` is a border of `F_k` of length `(m-1)*|x| ≥ f_k / 2 > f_{k-2}`!
    have hlen := congrArg List.length hpow
    rw [length_fibWord, length_wordPow] at hlen
    have hxpos : 1 ≤ x.length := List.length_pos_of_ne_nil hx
    let L := (m - 1) * x.length
    have hL_lt : L < (fibWord a b k).length := by
      rw [length_fibWord, hlen]
      have : (m - 1) * x.length + x.length = m * x.length := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hborder : (fibWord a b k).take L =
        (fibWord a b k).drop ((fibWord a b k).length - L) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h1 : fibWord a b k = wordPow x (m - 1) ++ x := by
        rw [hpow]; conv_lhs => rw [hm1, wordPow_add, wordPow_one]
      have h2 : fibWord a b k = x ++ wordPow x (m - 1) := by
        rw [hpow]; conv_lhs => rw [hm1, wordPow_succ]
      have hLHS : (fibWord a b k).take L = wordPow x (m - 1) := by
        conv_lhs => rw [h1]
        rw [show L = (wordPow x (m - 1)).length by simp [L], List.take_left]
      have hRHS : (fibWord a b k).drop ((fibWord a b k).length - L) = wordPow x (m - 1) := by
        have hsub : (fibWord a b k).length - L = x.length := by
          rw [length_fibWord, hlen]
          have : (m - 1) * x.length + x.length = m * x.length := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
        rw [hsub]
        conv_lhs => rw [h2]
        rw [List.drop_left]
      rw [hLHS, hRHS]
    have hle := ((longestBorderLen_eq_iff (fibWord_ne_nil a b (by omega))).mp
      (longestBorderLen_fibWord hab hk4)).2 L hL_lt hborder
    have h2L : Nat.fib k ≤ 2 * L := by
      rw [hlen]
      have : m ≤ 2 * (m - 1) := by omega
      calc m * x.length ≤ 2 * (m - 1) * x.length := Nat.mul_le_mul_right x.length this
        _ = 2 * L := Nat.mul_assoc 2 (m - 1) x.length
    have hfib_strict : Nat.fib (k - 2) < Nat.fib (k - 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
      have hstep : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
        Nat.fib_add_two (n := n + 1)
      have hpos : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
      have h1 : n + 4 - 2 = n + 2 := by omega
      have h2 : n + 4 - 1 = n + 3 := by omega
      rw [h1, h2]; omega
    have hfib_sum := fib_sub_two_add (k := k) (by omega)
    omega

/-- **Lemma 3 (`lem:FibFourOcc`, `main.tex:215`, exact positions)**: For every `k ≥ 8`, `F_{k-4}`
occurs at exactly eight positions in `F_k`: `[0, f_{k-4}, f_{k-3}, f_{k-2}, f_{k-2} + f_{k-4},
f_{k-1}, f_{k-1} + f_{k-4}, f_{k-1} + f_{k-3}]`. -/
theorem occPositions_fibWord_sub_four {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ {k : ℕ}, 8 ≤ k →
      occPositions (fibWord a b (k - 4)) (fibWord a b k) =
        [0, Nat.fib (k - 4), Nat.fib (k - 3), Nat.fib (k - 2),
          Nat.fib (k - 2) + Nat.fib (k - 4), Nat.fib (k - 1),
          Nat.fib (k - 1) + Nat.fib (k - 4), Nat.fib (k - 1) + Nat.fib (k - 3)] := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 8 := ⟨k - 8, by omega⟩
  induction n with
  | zero =>
    apply occPositions_eq_iff (by decide)
    intro i
    simp only [Nat.zero_add, show 8 - 4 = 4 by decide, show 8 - 3 = 5 by decide,
      show 8 - 2 = 6 by decide, show 8 - 1 = 7 by decide,
      show Nat.fib 4 = 3 by decide, show Nat.fib 5 = 5 by decide,
      show Nat.fib 6 = 8 by decide, show Nat.fib 7 = 13 by decide,
      List.mem_cons, List.not_mem_nil, or_false]
    have hF4 : fibWord a b 4 = [a, b, a] := fibWord_four a b
    have hF8 : fibWord a b 8 =
        [a, b, a, a, b, a, b, a, a, b, a, a, b, a, b, a, a, b, a, b, a] := fibWord_eight a b
    rw [hF4, hF8, isOccAt_iff_extract]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · rintro ⟨hlen, htake⟩
      simp only [List.length_cons, List.length_nil] at hlen
      have hi : i ≤ 18 := by omega
      interval_cases i <;> simp [hab, hab.symm] at htake ⊢
  | succ n ih =>
    have hstep := occPositions_fibWord_succ_eq_map hab
      (m := n + 4) (k := n + 8) (by omega) (by omega)
    have h1 : n + 1 + 8 - 4 = n + 4 + 1 := by omega
    have h2 : n + 1 + 8 = n + 8 + 1 := by omega
    rw [h1, h2, hstep, show n + 4 = n + 8 - 4 by omega, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.take_zero, fibMorphism_nil, List.length_nil]
    have htake_sum : ∀ {p q r : ℕ}, 2 ≤ p → 2 ≤ q → p ≤ r →
        fibWord a b r = fibWord a b p ++ fibWord a b q ++
          (fibWord a b r).drop (Nat.fib p + Nat.fib q) →
        (fibMorphism a b ((fibWord a b r).take (Nat.fib p + Nat.fib q))).length =
          Nat.fib (p + 1) + Nat.fib (q + 1) := by
      intro p q r hp hq _ hsp
      have ht : (fibWord a b r).take (Nat.fib p + Nat.fib q) = fibWord a b p ++ fibWord a b q := by
        conv_lhs => rw [hsp]
        rw [show Nat.fib p + Nat.fib q = (fibWord a b p ++ fibWord a b q).length by simp,
          List.take_left]
      rw [ht, fibMorphism_append, List.length_append,
        fibMorphism_fibWord hab (by omega), fibMorphism_fibWord hab (by omega),
        length_fibWord, length_fibWord]
    have hsp1 : fibWord a b (n + 8) =
        fibWord a b (n + 6) ++ fibWord a b (n + 4) ++
          (fibWord a b (n + 8)).drop (Nat.fib (n + 6) + Nat.fib (n + 4)) := by
      have hA : fibWord a b (n + 8) =
          fibWord a b (n + 6) ++ fibWord a b (n + 4) ++
            (fibWord a b (n + 3) ++ fibWord a b (n + 6)) := by
        rw [fibWord_add_three a b (n + 5), fibWord_add_three a b (n + 4),
          fibWord_add_three a b (n + 2)]
        simp [List.append_assoc]
      conv_lhs => rw [hA]
      conv_rhs => rw [hA]
      congr 1
      rw [show Nat.fib (n + 6) + Nat.fib (n + 4) =
        (fibWord a b (n + 6) ++ fibWord a b (n + 4)).length by simp, List.drop_left]
    have hsp2 : fibWord a b (n + 8) =
        fibWord a b (n + 7) ++ fibWord a b (n + 4) ++
          (fibWord a b (n + 8)).drop (Nat.fib (n + 7) + Nat.fib (n + 4)) := by
      have hA : fibWord a b (n + 8) =
          fibWord a b (n + 7) ++ fibWord a b (n + 4) ++
            (fibWord a b (n + 3) ++ fibWord a b (n + 4)) := by
        rw [fibWord_add_three a b (n + 5), fibWord_add_three a b (n + 3),
          fibWord_add_three a b (n + 2)]
        simp [List.append_assoc]
      conv_lhs => rw [hA]
      conv_rhs => rw [hA]
      congr 1
      rw [show Nat.fib (n + 7) + Nat.fib (n + 4) =
        (fibWord a b (n + 7) ++ fibWord a b (n + 4)).length by simp, List.drop_left]
    have hsp3 : fibWord a b (n + 8) =
        fibWord a b (n + 7) ++ fibWord a b (n + 5) ++
          (fibWord a b (n + 8)).drop (Nat.fib (n + 7) + Nat.fib (n + 5)) := by
      have hA : fibWord a b (n + 8) =
          fibWord a b (n + 7) ++ fibWord a b (n + 5) ++ fibWord a b (n + 4) := by
        rw [fibWord_add_three a b (n + 5), fibWord_add_three a b (n + 3), List.append_assoc]
      conv_lhs => rw [hA]
      conv_rhs => rw [hA]
      congr 1
      rw [show Nat.fib (n + 7) + Nat.fib (n + 5) =
        (fibWord a b (n + 7) ++ fibWord a b (n + 5)).length by simp, List.drop_left]
    rw [fibMorphism_take_fib_length hab (by omega) (by omega),
      fibMorphism_take_fib_length hab (by omega) (by omega),
      fibMorphism_take_fib_length hab (by omega) (by omega),
      fibMorphism_take_fib_length hab (by omega) (by omega),
      show n + 8 - 2 = n + 6 by omega, show n + 8 - 4 = n + 4 by omega,
      show n + 8 - 1 = n + 7 by omega, show n + 8 - 3 = n + 5 by omega,
      htake_sum (by omega) (by omega) (by omega) hsp1,
      htake_sum (by omega) (by omega) (by omega) hsp2,
      htake_sum (by omega) (by omega) (by omega) hsp3]
    congr 2

/-- **Lemma 3 (`lem:FibFourOcc`, `main.tex:215`)**: For any `k ≥ 8`, `F_{k-4}` occurs exactly
eight times in `F_k`. -/
theorem length_occPositions_fibWord_sub_four {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 8 ≤ k) :
    (occPositions (fibWord a b (k - 4)) (fibWord a b k)).length = 8 := by
  rw [occPositions_fibWord_sub_four hab hk]
  rfl

/-- **Corollary 2 (`coro:three-occ`, `main.tex:550`)**: For every `i ≥ 6`, `T_i = F''_i · aa` has
exactly two occurrences of `F_{i-2}` (at `0`-based positions `0` and `f_{i-2}`), and can be
written as `T_i = F_{i-2} · F_{i-2} · w` for some string `w`. -/
theorem occPositions_fibWord_in_editedFibSub {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {i : ℕ} (hi : 6 ≤ i) :
    occPositions (fibWord a b (i - 2)) (editedFibSub a b i) = [0, Nat.fib (i - 2)] ∧
      ∃ w : List α, editedFibSub a b i = fibWord a b (i - 2) ++ fibWord a b (i - 2) ++ w := by
  have hfib_i := fib_sub_two_add (k := i) (by omega)
  have hfib_i1 := fib_sub_two_add (k := i - 1) (by omega)
  rw [show i - 1 - 2 = i - 3 by omega, show i - 1 - 1 = i - 2 by omega] at hfib_i1
  have hlen_i3 : 2 ≤ Nat.fib (i - 3) := fibWord_two_le_length (by omega)
  have hlen_i2 : 3 ≤ Nat.fib (i - 2) := by
    have h4 : Nat.fib 4 = 3 := by decide
    exact h4 ▸ Nat.fib_mono (by omega : 4 ≤ i - 2)
  have hlen_T : (editedFibSub a b i).length = Nat.fib i := by
    simp [editedFibSub_eq]; omega
  -- `T_i` agrees with `F_i` on the first `f_i - 2` positions!
  have htake_T : (editedFibSub a b i).take (Nat.fib i - 2) = dropLast2 (fibWord a b i) := by
    rw [editedFibSub_eq]
    rw [show Nat.fib i - 2 = (dropLast2 (fibWord a b i)).length by simp, List.take_left]
  have hG_pref : fibWord a b (i - 2) <+: fibG a b (i - 1) := by
    have hswap := fibG_eq_fibWord_swap a b (k := i - 1) (by omega)
    have hle : Nat.fib (i - 2) ≤ Nat.fib (i - 1) - 2 := by omega
    have h1 : (fibWord a b (i - 1)).take (Nat.fib (i - 2)) = fibWord a b (i - 2) := by
      rw [fibWord_succ_succ a b (by omega), show i - 1 - 1 = i - 2 by omega,
        ← length_fibWord a b (i - 2), List.take_left]
    have h2 : (fibG a b (i - 1)).take (Nat.fib (i - 2)) = fibWord a b (i - 2) := by
      rw [hswap, List.take_append_of_le_length (by simp; omega)]
      rw [dropLast2_eq_take, length_fibWord, List.take_take, Nat.min_eq_left hle, h1]
    rw [← h2]
    exact List.take_prefix _ _
  obtain ⟨u₀, hu₀⟩ := hG_pref
  have hF_sq : fibWord a b i = fibWord a b (i - 2) ++ fibWord a b (i - 2) ++ u₀ := by
    rw [fibWord_eq_fibWord_append_fibG a b (by omega), ← hu₀, List.append_assoc]
  have hu₀_len : 2 ≤ u₀.length := by
    have := congrArg List.length hF_sq
    simp only [length_fibWord, List.length_append] at this
    omega
  have hT_sq : editedFibSub a b i =
      fibWord a b (i - 2) ++ fibWord a b (i - 2) ++ (dropLast2 u₀ ++ [a, a]) := by
    rw [editedFibSub_eq, dropLast2_eq_take, dropLast2_eq_take, length_fibWord]
    have hsub : Nat.fib i - 2 = (fibWord a b (i - 2) ++ fibWord a b (i - 2)).length +
        (u₀.length - 2) := by
      have := congrArg List.length hF_sq
      simp only [length_fibWord, List.length_append] at this ⊢
      omega
    conv_lhs => rw [hF_sq, hsub]
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.append_assoc]
  refine ⟨?_, dropLast2 u₀ ++ [a, a], hT_sq⟩
  apply occPositions_eq_iff (by simp; omega)
  intro p
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨by rw [hlen_T, length_fibWord]; omega, ?_⟩
      rw [hT_sq, List.drop_zero, List.append_assoc]
      exact List.prefix_append _ _
    · refine ⟨by rw [hlen_T, length_fibWord]; omega, ?_⟩
      rw [hT_sq, List.append_assoc, ← length_fibWord a b (i - 2), List.drop_left]
      exact List.prefix_append _ _
  · intro hocc
    by_cases hinside : p + Nat.fib (i - 2) ≤ Nat.fib i - 2
    · have hocc_F : IsOccAt (fibWord a b (i - 2)) (fibWord a b i) p := by
        rw [isOccAt_iff_extract] at hocc ⊢
        refine ⟨by rw [length_fibWord, length_fibWord]; omega, ?_⟩
        have heq_take : ((editedFibSub a b i).drop p).take (Nat.fib (i - 2)) =
            ((fibWord a b i).drop p).take (Nat.fib (i - 2)) := by
          have h1 : ∀ l : List α, (l.drop p).take (Nat.fib (i - 2)) =
              ((l.take (Nat.fib i - 2)).drop p).take (Nat.fib (i - 2)) := by
            intro l
            rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
          rw [h1 (editedFibSub a b i), h1 (fibWord a b i), htake_T, dropLast2_eq_take,
            length_fibWord]
        simpa [length_fibWord] using heq_take.symm.trans (by simpa [length_fibWord] using hocc.2)
      have hmem := mem_occPositions.mpr hocc_F
      rw [occPositions_fibWord_sub_two hab hi] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · exfalso
      have hp_ub : p + Nat.fib (i - 2) ≤ Nat.fib i := by
        have := hocc.le_length; rw [hlen_T, length_fibWord] at this; exact this
      rcases Nat.eq_or_lt_of_le (show Nat.fib i - 1 ≤ p + Nat.fib (i - 2) by omega) with h1 | h2
      · by_cases hev : Even i
        · have hsuf6 : fibWord a b 6 <:+ fibWord a b i :=
            fibWord_suffix_of_even_diff a b (by omega) hi (by
              obtain ⟨k, rfl⟩ := hev; exact ⟨k - 3, by omega⟩)
          obtain ⟨q, hq⟩ := hsuf6
          have hF6 : fibWord a b 6 = [a, b, a, a, b, a, b, a] := fibWord_six a b
          rw [hF6] at hq
          have hT_end : editedFibSub a b i = q ++ [a, b, a, a, b, a, a, a] := by
            rw [editedFibSub_eq, dropLast2_eq_take]
            have hqlen : q.length + 8 = Nat.fib i := by
              have := congrArg List.length hq
              simp only [List.length_append, List.length_cons, List.length_nil,
                length_fibWord] at this
              omega
            rw [length_fibWord, ← hq, show Nat.fib i - 2 = q.length + 6 by omega,
              List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            simp [List.append_assoc]
          have hF2_end := fibWord_eq_dropLast2_append_even a b (by omega : 4 ≤ i - 2)
            (by obtain ⟨k, rfl⟩ := hev; exact ⟨k - 1, by omega⟩)
          have hlast2 :
              (fibWord a b (i - 2))[Nat.fib (i - 2) - 2]'(by rw [length_fibWord]; omega) = b := by
            have hw2_len : (dropLast2 (fibWord a b (i - 2))).length = Nat.fib (i - 2) - 2 := by
              simp
            generalize hw2 : dropLast2 (fibWord a b (i - 2)) = w2 at hF2_end hw2_len
            simp only [hF2_end, ← hw2_len, List.getElem_append_right le_rfl, Nat.sub_self]
            rfl
          have hocc_get : (editedFibSub a b i)[p + (Nat.fib (i - 2) - 2)]'(by rw [hlen_T]; omega) =
              (fibWord a b (i - 2))[Nat.fib (i - 2) - 2]'(by rw [length_fibWord]; omega) := by
            obtain ⟨t, ht⟩ := hocc.prefix_drop
            have hidx :
                (fibWord a b (i - 2))[Nat.fib (i - 2) - 2]'(by rw [length_fibWord]; omega) =
                ((editedFibSub a b i).drop p)[Nat.fib (i - 2) - 2]'(by
                  rw [List.length_drop, hlen_T]; omega) := by
              conv_rhs => simp only [← ht]
              rw [List.getElem_append_left (by rw [length_fibWord]; omega)]
            rw [List.getElem_drop] at hidx
            exact hidx.symm
          have hidx_eq : p + (Nat.fib (i - 2) - 2) = q.length + 5 := by
            have hqlen : q.length + 8 = Nat.fib i := by
              have := congrArg List.length hq
              simp only [List.length_append, List.length_cons, List.length_nil,
                length_fibWord] at this
              omega
            omega
          have hT_get :
              (editedFibSub a b i)[p + (Nat.fib (i - 2) - 2)]'(by rw [hlen_T]; omega) = a := by
            simp only [hT_end, hidx_eq, List.getElem_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            rfl
          exact hab (hT_get.symm.trans (hocc_get.trans hlast2))
        · have htake1 : (editedFibSub a b i).take (Nat.fib i - 1) = dropLast1 (fibWord a b i) := by
            have hFodd := fibWord_eq_dropLast2_append_odd a b (by omega) hev
            rw [editedFibSub_eq, dropLast1_eq_take, length_fibWord]
            have h1 : Nat.fib i - 1 = (dropLast2 (fibWord a b i)).length + 1 := by simp; omega
            conv_lhs => rw [h1, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            conv_rhs => rw [hFodd, h1, List.take_append,
              List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            rfl
          have hocc_F : IsOccAt (fibWord a b (i - 2)) (fibWord a b i) p := by
            rw [isOccAt_iff_extract] at hocc ⊢
            refine ⟨by rw [length_fibWord, length_fibWord]; omega, ?_⟩
            have htrans : ∀ l : List α, (l.drop p).take (Nat.fib (i - 2)) =
                ((l.take (Nat.fib i - 1)).drop p).take (Nat.fib (i - 2)) := by
              intro l
              rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            have heq_t : ((editedFibSub a b i).drop p).take (Nat.fib (i - 2)) =
                ((fibWord a b i).drop p).take (Nat.fib (i - 2)) := by
              rw [htrans (editedFibSub a b i), htrans (fibWord a b i), htake1, dropLast1_eq_take,
                length_fibWord]
            simpa [length_fibWord] using heq_t.symm.trans (by simpa [length_fibWord] using hocc.2)
          have hmem := mem_occPositions.mpr hocc_F
          rw [occPositions_fibWord_sub_two hab hi] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          omega
      · have hp_eq : p = Nat.fib i - Nat.fib (i - 2) := by omega
        have hF2_eq : (editedFibSub a b i).drop p = fibWord a b (i - 2) := by
          obtain ⟨t, ht⟩ := hocc.prefix_drop
          have hlen_t : t.length = 0 := by
            have := congrArg List.length ht
            rw [List.length_append, List.length_drop, hlen_T, length_fibWord] at this
            omega
          rw [List.eq_nil_of_length_eq_zero hlen_t, List.append_nil] at ht
          exact ht.symm
        have hdrop2 : ((editedFibSub a b i).drop p).drop (Nat.fib (i - 2) - 2) = [a, a] := by
          rw [List.drop_drop]
          have hidx : p + (Nat.fib (i - 2) - 2) = (dropLast2 (fibWord a b i)).length := by
            simp; omega
          rw [hidx, editedFibSub_eq, List.drop_left]
        rw [hF2_eq] at hdrop2
        have ⟨_, hFend, _⟩ := fibWord_fibG_split a b (i - 2) (by omega)
        rw [hFend] at hdrop2
        split_ifs at hdrop2 <;> simp [hab.symm] at hdrop2

end Papers.arxiv_2402_19223
