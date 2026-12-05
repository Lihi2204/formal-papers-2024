module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.Data.Nat.Popcount
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Words, Block-Counting Functions, and Carry-Free Addition Recurrences

This module develops the binary word and block-counting foundations for Bartosz Sobolewski,
*On the behavior of binary block-counting functions under addition* (`arXiv:2412.15851v1`),
under standard Lean axioms:

- MSB-first binary evaluation `binWordVal` (`[w]_2`), fixed-length binary expansions `wordOfNat`
  with the bijection `equivWordsOfLen : {w : List Bool // w.length = k} ≃ Fin (2 ^ k)`, canonical
  leading-zero-free binary expansions `canonicalBin` (`(n)_2`), and binary length `binLen`.
- Contiguous subword occurrence splitting across length-`(|w| - 1)` buffers on `Nat.listWordCount`,
  bitwise-complement invariance on `List.bitCompl`, and leading-zero block counting.
- The binary block-counting function `blockCount w n` (`N^w(n)`), its specialization at `[true]` to
  `Nat.popcount` and Kummer's `2`-adic binomial identity, its specialization at `[false, true]` to
  `1`-run counts, and its one-step recurrence.
- The addition-difference function `blockDiff w t n` (`d^w_t(n)`), including the length correction
  for all-zero blocks `0^ℓ`, the buffer localization theorem (`listWordCount_no_carry` and
  `blockDiff_no_carry`), the modular step term `stepPhi`, the universal one-step recurrence
  `blockDiff_recurrence`, and the residue-conditioned level-set decompositions for `blockDiffSet`
  and `condBlockDiffSet`.

## Main declarations

- `Papers.«arxiv-2412.15851».binWordVal`, `Papers.«arxiv-2412.15851».wordOfNat`,
  `Papers.«arxiv-2412.15851».equivWordsOfLen`, `Papers.«arxiv-2412.15851».canonicalBin`,
  `Papers.«arxiv-2412.15851».binLen`
- `Papers.«arxiv-2412.15851».listWordCount_bitCompl`,
  `Papers.«arxiv-2412.15851».listWordCount_append_buffer`,
  `Papers.«arxiv-2412.15851».listWordCount_replicate_false_cons`,
  `Papers.«arxiv-2412.15851».listWordCount_replicate_false_prefix`
- `Papers.«arxiv-2412.15851».blockCount`, `Papers.«arxiv-2412.15851».blockCount_singleton_true`,
  `Papers.«arxiv-2412.15851».blockCount_recurrence`, `Papers.«arxiv-2412.15851».blockDiff`
- `Papers.«arxiv-2412.15851».listWordCount_no_carry`,
  `Papers.«arxiv-2412.15851».blockDiff_no_carry`, `Papers.«arxiv-2412.15851».stepPhi`,
  `Papers.«arxiv-2412.15851».blockDiff_recurrence`
- `Papers.«arxiv-2412.15851».blockDiffSet`, `Papers.«arxiv-2412.15851».condBlockDiffSet`,
  `Papers.«arxiv-2412.15851».blockDiffSet_eq_biUnion_condBlockDiffSet`,
  `Papers.«arxiv-2412.15851».condBlockDiffSet_recurrence`

## Source correspondence

`Block_counting.tex` (`arXiv:2412.15851v1`):
- Section 1 (`\eqref{eq:d_def}`, `\eqref{eq:s_asymptotic}`, line 88, line 154, line 169):
  `blockCount_singleton_true`, `blockCount_singleton_true_sub_eq_popcount_sub_factorization`,
  `blockDiff`, `blockDiffSet`.
- Section 2 (`\label{sec:notation}`, `\eqref{eq:convention}`, lines 247–258): `binWordVal`,
  `wordOfNat`, `equivWordsOfLen`, `canonicalBin`, `blockCount`, `blockCount_example_001_9`.
- Section 4.1 (`\eqref{eq:d_modification}`, `\label{lem:no_carry}`, lines 450–500): `binLen`,
  `listWordCount_append_buffer`, `listWordCount_replicate_false_cons`,
  `listWordCount_replicate_false_prefix`, `listWordCount_no_carry`, `blockDiff_no_carry`.
- Section 4.2 (`\label{subsec:recurrence}`, `\eqref{eq:d_recurrence}`, `\label{prop:set_rec}`,
  lines 703–808): `condBlockDiffSet`, `blockDiffSet_eq_biUnion_condBlockDiffSet`,
  `blockCount_recurrence`, `stepPhi`, `blockDiff_recurrence`, `condBlockDiffSet_recurrence`.
-/

@[expose] public section

namespace Nat

/-- Number of contiguous occurrences of `w` in `v`. -/
def listWordCount {α : Type*} [DecidableEq α] (w v : List α) : ℕ :=
  ((Finset.range (v.length + 1 - w.length)).filter (fun i ↦ (v.drop i).take w.length = w)).card

theorem listWordCount_eq_card_filter_take_drop {α : Type*} [DecidableEq α] (w v : List α) :
    Nat.listWordCount w v =
      ((Finset.range (v.length + 1 - w.length)).filter
        (fun i ↦ (v.drop i).take w.length = w)).card := rfl

theorem listWordCount_eq_zero_of_lt {α : Type*} [DecidableEq α] {w v : List α}
    (h : v.length < w.length) : Nat.listWordCount w v = 0 := by
  rw [Nat.listWordCount, show v.length + 1 - w.length = 0 by omega]
  simp

theorem listWordCount_nil_left {α : Type*} [DecidableEq α] (v : List α) :
    Nat.listWordCount [] v = v.length + 1 := by
  simp [Nat.listWordCount]

theorem listWordCount_le {α : Type*} [DecidableEq α] (w v : List α) :
    Nat.listWordCount w v ≤ v.length + 1 - w.length := by
  rw [Nat.listWordCount]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem listWordCount_singleton {α : Type*} [DecidableEq α] (a : α) (v : List α) :
    Nat.listWordCount [a] v = v.count a := by
  induction v with
  | nil => simp [Nat.listWordCount]
  | cons b u ih =>
    simp only [Nat.listWordCount, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.add_sub_cancel, Finset.card_filter, Finset.sum_range_succ', List.drop_succ_cons,
      List.drop_zero, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true,
      List.count_cons, beq_iff_eq]
    rw [← Finset.card_filter]
    have hih : ((Finset.range u.length).filter (fun i ↦ (u.drop i).take 1 = [a])).card =
        u.count a := by
      simpa [Nat.listWordCount] using ih
    rw [hih]

end Nat

namespace Papers.arxiv_2412_15851

/-! ### 1. Binary words, positional values, fixed-length words, and canonical expansions -/

/-- Most-significant-bit-first base-`2` integer value `[w]_2` of a binary word `w : List Bool`,
where `false` encodes `0` and `true` encodes `1`. -/
def binWordVal (w : List Bool) : ℕ :=
  w.foldl (fun acc b ↦ 2 * acc + b.toNat) 0

theorem binWordVal_def (w : List Bool) :
    binWordVal w = w.foldl (fun acc b ↦ 2 * acc + b.toNat) 0 := rfl

@[simp, grind =]
theorem binWordVal_nil : binWordVal [] = 0 := rfl

@[simp, grind =]
theorem binWordVal_singleton (b : Bool) : binWordVal [b] = b.toNat := by
  simp [binWordVal_def]

private lemma foldl_binStep (w : List Bool) (a : ℕ) :
    w.foldl (fun acc b ↦ 2 * acc + b.toNat) a =
      2 ^ w.length * a + w.foldl (fun acc b ↦ 2 * acc + b.toNat) 0 := by
  induction w generalizing a with
  | nil => simp
  | cons b w ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (2 * a + b.toNat), ih (2 * 0 + b.toNat)]
    ring

/-- Prepending a leading bit `b` contributes `2 ^ w.length * b.toNat` to `binWordVal`. -/
theorem binWordVal_cons (b : Bool) (w : List Bool) :
    binWordVal (b :: w) = 2 ^ w.length * b.toNat + binWordVal w := by
  simpa [binWordVal_def] using foldl_binStep w b.toNat

/-- Positional value of a concatenation `u ++ v` in base `2`. -/
@[simp, grind =]
theorem binWordVal_append (u v : List Bool) :
    binWordVal (u ++ v) = 2 ^ v.length * binWordVal u + binWordVal v := by
  rw [binWordVal_def, List.foldl_append, ← binWordVal_def, foldl_binStep, ← binWordVal_def]

/-- Every binary word `w` has positional value strictly less than `2 ^ w.length`. -/
theorem binWordVal_lt_two_pow (w : List Bool) : binWordVal w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [binWordVal_cons, List.length_cons, pow_succ]
    cases b <;> simp at * <;> omega

@[simp, grind =]
theorem binWordVal_replicate_false (k : ℕ) : binWordVal (List.replicate k false) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, binWordVal_cons, ih]; simp

@[simp, grind =]
theorem binWordVal_replicate_true (k : ℕ) : binWordVal (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, binWordVal_cons, List.length_replicate, ih]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [Bool.toNat_true, mul_one, pow_succ]
    omega

/-- Bitwise complementation sends `[w]_2` to `2 ^ |w| - 1 - [w]_2`. -/
theorem binWordVal_bitCompl (w : List Bool) :
    binWordVal (List.bitCompl w) = 2 ^ w.length - 1 - binWordVal w := by
  suffices hsum : binWordVal (List.bitCompl w) + binWordVal w = 2 ^ w.length - 1 by omega
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.bitCompl_cons, binWordVal_cons, binWordVal_cons, List.length_bitCompl,
      List.length_cons, pow_succ]
    have hpow : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false,
      mul_one, mul_zero, zero_add] <;> omega

/-- Binary words of equal length are uniquely determined by their base-`2` value. -/
theorem binWordVal_inj_of_length_eq {u v : List Bool} (h : u.length = v.length) :
    binWordVal u = binWordVal v ↔ u = v := by
  refine ⟨?_, fun huv ↦ huv ▸ rfl⟩
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => intro _; rfl
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      intro hval
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [binWordVal_cons, binWordVal_cons, ← h] at hval
      have hu : binWordVal u < 2 ^ u.length := binWordVal_lt_two_pow u
      have hv : binWordVal v < 2 ^ u.length := h ▸ binWordVal_lt_two_pow v
      have hab : a = b := by
        cases a <;> cases b <;>
          simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add] at hval <;>
          first | rfl | omega
      subst hab
      exact congrArg (a :: ·) (ih h (by omega))

/-- Fixed-length `k`-bit MSB-first binary word representing `n mod 2 ^ k`. -/
def wordOfNat (k n : ℕ) : List Bool :=
  (List.range k).reverse.map (fun i ↦ n.testBit i)

theorem wordOfNat_def (k n : ℕ) :
    wordOfNat k n = (List.range k).reverse.map (fun i ↦ n.testBit i) := rfl

@[simp, grind =]
theorem length_wordOfNat (k n : ℕ) : (wordOfNat k n).length = k := by
  simp [wordOfNat_def]

@[simp, grind =]
theorem wordOfNat_zero_left (n : ℕ) : wordOfNat 0 n = [] := by
  simp [wordOfNat_def]

/-- Decomposing the `(k + 1)`-bit word of `n` into its leading `k` bits `wordOfNat k (n / 2)`
followed by the least significant bit `(n % 2 == 1)`. -/
theorem wordOfNat_succ_right (k n : ℕ) :
    wordOfNat (k + 1) n = wordOfNat k (n / 2) ++ [n % 2 == 1] := by
  rw [wordOfNat_def, List.range_succ_eq_map, List.reverse_cons, List.map_append,
    ← List.map_reverse, List.map_map, wordOfNat_def]
  congr 2
  · funext i
    exact Nat.testBit_succ n i
  · simp only [List.map_cons, List.map_nil, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Evaluating `wordOfNat k n` recovers `n % 2 ^ k`. -/
@[simp, grind =]
theorem binWordVal_wordOfNat (k n : ℕ) : binWordVal (wordOfNat k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [wordOfNat_succ_right, binWordVal_append, List.length_singleton, pow_one, ih (n / 2),
      binWordVal_singleton]
    have hbit : (n % 2 == 1).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [hbit]
    have h1 := Nat.div_add_mod (n / 2) (2 ^ k)
    have hr : n / 2 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have h2 := Nat.div_add_mod n 2
    have hlt : 2 * (n / 2 % 2 ^ k) + n % 2 < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hn_eq : n = 2 ^ (k + 1) * (n / 2 / 2 ^ k) + (2 * (n / 2 % 2 ^ k) + n % 2) := by
      calc n = 2 * (n / 2) + n % 2 := h2.symm
        _ = 2 * (2 ^ k * (n / 2 / 2 ^ k) + n / 2 % 2 ^ k) + n % 2 := by rw [h1]
        _ = 2 ^ (k + 1) * (n / 2 / 2 ^ k) + (2 * (n / 2 % 2 ^ k) + n % 2) := by
            rw [pow_succ]; ring
    conv_rhs => rw [hn_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- When `n < 2 ^ k`, `wordOfNat k n` has exact base-`2` value `n`. -/
theorem binWordVal_wordOfNat_of_lt {k n : ℕ} (hn : n < 2 ^ k) :
    binWordVal (wordOfNat k n) = n := by
  rw [binWordVal_wordOfNat, Nat.mod_eq_of_lt hn]

/-- Re-encoding `binWordVal w` at length `w.length` recovers `w` identically. -/
@[simp, grind =]
theorem wordOfNat_binWordVal (w : List Bool) : wordOfNat w.length (binWordVal w) = w := by
  rw [← binWordVal_inj_of_length_eq (length_wordOfNat w.length (binWordVal w)),
    binWordVal_wordOfNat, Nat.mod_eq_of_lt (binWordVal_lt_two_pow w)]

/-- `wordOfNat k` depends on `n` only modulo `2 ^ k`. -/
theorem wordOfNat_mod (k n : ℕ) : wordOfNat k (n % 2 ^ k) = wordOfNat k n := by
  rw [← binWordVal_inj_of_length_eq (by simp)]
  simp

/-- Bitwise complementation on `k`-bit words corresponds to `n ↦ 2 ^ k - 1 - n` for `n < 2 ^ k`. -/
theorem bitCompl_wordOfNat {k n : ℕ} (hn : n < 2 ^ k) :
    List.bitCompl (wordOfNat k n) = wordOfNat k (2 ^ k - 1 - n) := by
  rw [← binWordVal_inj_of_length_eq (by simp), binWordVal_bitCompl, length_wordOfNat,
    binWordVal_wordOfNat_of_lt hn, binWordVal_wordOfNat_of_lt (by omega)]

/-- Canonical equivalence between binary words of length `k` and `Fin (2 ^ k)`. -/
def equivWordsOfLen (k : ℕ) : {w : List Bool // w.length = k} ≃ Fin (2 ^ k) where
  toFun := fun ⟨w, hw⟩ ↦ ⟨binWordVal w, by rw [← hw]; exact binWordVal_lt_two_pow w⟩
  invFun i := ⟨wordOfNat k i.1, length_wordOfNat k i.1⟩
  left_inv := fun ⟨w, hw⟩ ↦ by
    ext1
    simpa [hw] using wordOfNat_binWordVal w
  right_inv i := by
    ext1
    exact binWordVal_wordOfNat_of_lt i.2

@[simp, grind =]
theorem equivWordsOfLen_apply_val (k : ℕ) (w : {w : List Bool // w.length = k}) :
    (equivWordsOfLen k w).1 = binWordVal w.1 := rfl

@[simp, grind =]
theorem equivWordsOfLen_symm_apply_coe (k : ℕ) (i : Fin (2 ^ k)) :
    ((equivWordsOfLen k).symm i).1 = wordOfNat k i.1 := rfl

/-- Canonical MSB-first binary expansion `(n)_2` without leading zeros (`canonicalBin 0 = []`). -/
def canonicalBin (n : ℕ) : List Bool :=
  ((Nat.digits 2 n).map (· == 1)).reverse

theorem canonicalBin_def (n : ℕ) :
    canonicalBin n = ((Nat.digits 2 n).map (· == 1)).reverse := rfl

@[simp, grind =]
theorem canonicalBin_zero : canonicalBin 0 = [] := by
  simp [canonicalBin_def]

@[simp, grind =]
theorem canonicalBin_one : canonicalBin 1 = [true] := by
  simp [canonicalBin_def]

/-- Canonical binary expansion of `2 * n` for nonzero `n` appends `false`. -/
theorem canonicalBin_two_mul {n : ℕ} (hn : n ≠ 0) :
    canonicalBin (2 * n) = canonicalBin n ++ [false] := by
  rw [canonicalBin_def, Nat.digits_of_two_le_of_pos (by omega) (by omega : 0 < 2 * n)]
  simp [canonicalBin_def]

/-- Canonical binary expansion of `2 * n + 1` appends `true`. -/
theorem canonicalBin_two_mul_add_one (n : ℕ) :
    canonicalBin (2 * n + 1) = canonicalBin n ++ [true] := by
  rw [canonicalBin_def, Nat.digits_of_two_le_of_pos (by omega) (by omega : 0 < 2 * n + 1)]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  simp [hdiv, hmod, canonicalBin_def]

private lemma canonicalBin_eq_append_mod_two {n : ℕ} (hn : n ≠ 0) :
    canonicalBin n = canonicalBin (n / 2) ++ [n % 2 == 1] := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hdiv : n / 2 ≠ 0 := by omega
    conv_lhs => rw [show n = 2 * (n / 2) by omega]
    simp [canonicalBin_two_mul hdiv, h0]
  · conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
    simp [canonicalBin_two_mul_add_one, h1]

/-- The base-`2` value of `canonicalBin n` equals `n`. -/
@[simp, grind =]
theorem binWordVal_canonicalBin (n : ℕ) : binWordVal (canonicalBin n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [canonicalBin_eq_append_mod_two hn, binWordVal_append, List.length_singleton, pow_one,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)), binWordVal_singleton]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

/-- `canonicalBin n` is empty if and only if `n = 0`. -/
theorem canonicalBin_eq_nil_iff {n : ℕ} : canonicalBin n = [] ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ canonicalBin_zero⟩
  simpa using congrArg binWordVal h

/-- For `n ≠ 0`, the leading digit of `canonicalBin n` is `true`. -/
theorem head?_canonicalBin {n : ℕ} (hn : n ≠ 0) : (canonicalBin n).head? = some true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [canonicalBin_eq_append_mod_two hn]
    rcases eq_or_ne (n / 2) 0 with h0 | hpos
    · have hn1 : n = 1 := by omega
      subst hn1; simp
    · have hne : canonicalBin (n / 2) ≠ [] := canonicalBin_eq_nil_iff.not.mpr hpos
      rw [List.head?_append_of_ne_nil _ hne]
      exact ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)) hpos

/-- Lower dyadic bound `2 ^ (|(n)_2| - 1) ≤ n` for `n ≠ 0`. -/
theorem two_pow_pred_le_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    2 ^ ((canonicalBin n).length - 1) ≤ n := by
  have hhead := head?_canonicalBin hn
  cases hcb : canonicalBin n with
  | nil => simp [hcb] at hhead
  | cons b u =>
    simp only [hcb, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hval := binWordVal_canonicalBin n
    rw [hcb, binWordVal_cons] at hval
    simp only [List.length_cons, Nat.add_sub_cancel]
    simp only [Bool.toNat_true, mul_one] at hval
    omega

/-- Upper dyadic bound `n < 2 ^ |(n)_2|` for all `n`. -/
theorem lt_two_pow_length_canonicalBin (n : ℕ) : n < 2 ^ (canonicalBin n).length := by
  simpa using binWordVal_lt_two_pow (canonicalBin n)

/-- Uniqueness of `canonicalBin`: any leading-zero-free word `w` equals `canonicalBin [w]_2`. -/
theorem canonicalBin_unique {w : List Bool} (hlead : ∀ h : w ≠ [], w.head h = true) :
    canonicalBin (binWordVal w) = w := by
  cases w with
  | nil => simp
  | cons b u =>
    have hb : b = true := hlead (List.cons_ne_nil b u)
    subst hb
    set n := binWordVal (true :: u)
    have hn_ge : 2 ^ u.length ≤ n := by
      simp only [n, binWordVal_cons, Bool.toNat_true, mul_one]; omega
    have hn_lt : n < 2 ^ (u.length + 1) := binWordVal_lt_two_pow (true :: u)
    have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := u.length); omega
    have hc_ne : canonicalBin n ≠ [] := canonicalBin_eq_nil_iff.not.mpr hn0
    have hc_pos : 1 ≤ (canonicalBin n).length := List.length_pos_iff_ne_nil.mpr hc_ne
    have h1 : (canonicalBin n).length - 1 < u.length + 1 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
        (lt_of_le_of_lt (two_pow_pred_le_of_ne_zero hn0) hn_lt)
    have h2 : u.length < (canonicalBin n).length :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
        (lt_of_le_of_lt hn_ge (lt_two_pow_length_canonicalBin n))
    have hlen : (canonicalBin n).length = (true :: u).length := by simp; omega
    exact (binWordVal_inj_of_length_eq hlen).mp (binWordVal_canonicalBin n)

private lemma length_canonicalBin_le_of_binWordVal (w : List Bool) :
    (canonicalBin (binWordVal w)).length ≤ w.length := by
  rcases eq_or_ne (binWordVal w) 0 with h0 | hn0
  · simp [h0]
  · have hlt : (canonicalBin (binWordVal w)).length - 1 < w.length :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
        (lt_of_le_of_lt (two_pow_pred_le_of_ne_zero hn0) (binWordVal_lt_two_pow w))
    omega

/-- Every binary word `w` decomposes uniquely into leading `false` digits followed by
`canonicalBin (binWordVal w)`. -/
theorem eq_replicate_false_append_canonicalBin (w : List Bool) :
    w = List.replicate (w.length - (canonicalBin (binWordVal w)).length) false ++
      canonicalBin (binWordVal w) := by
  have hle := length_canonicalBin_le_of_binWordVal w
  rw [← binWordVal_inj_of_length_eq]
  · simp
  · simp [Nat.sub_add_cancel hle]

/-- Length `h(n) = |(n)_2|` of the canonical binary expansion of `n` (`binLen 0 = 0`). -/
def binLen (n : ℕ) : ℕ :=
  (canonicalBin n).length

theorem binLen_def (n : ℕ) : binLen n = (canonicalBin n).length := rfl

@[simp, grind =]
theorem binLen_zero : binLen 0 = 0 := by
  simp [binLen_def]

@[simp, grind =]
theorem binLen_one : binLen 1 = 1 := by
  simp [binLen_def]

/-- `binLen n` is positive if and only if `n` is positive. -/
theorem binLen_pos_iff {n : ℕ} : 0 < binLen n ↔ 0 < n := by
  rw [binLen_def, List.length_pos_iff_ne_nil, ne_eq, canonicalBin_eq_nil_iff, Nat.pos_iff_ne_zero]

/-- Doubling a nonzero natural number increases `binLen` by `1`. -/
theorem binLen_two_mul {n : ℕ} (hn : n ≠ 0) : binLen (2 * n) = binLen n + 1 := by
  rw [binLen_def, canonicalBin_two_mul hn, List.length_append, List.length_singleton, ← binLen_def]

/-- Sending `n` to `2 * n + 1` increases `binLen` by `1`. -/
theorem binLen_two_mul_add_one (n : ℕ) : binLen (2 * n + 1) = binLen n + 1 := by
  rw [binLen_def, canonicalBin_two_mul_add_one, List.length_append, List.length_singleton,
    ← binLen_def]

/-- Integer division by `2` decreases `binLen` by `1` (with `0 - 1 = 0` at `n = 0`). -/
theorem binLen_div_two (n : ℕ) : binLen (n / 2) = binLen n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · conv_rhs => rw [binLen_def, canonicalBin_eq_append_mod_two hn]
    simp [binLen_def]

/-- Dyadic interval characterization: if `2 ^ a ≤ n < 2 ^ (a + 1)`, then `binLen n = a + 1`. -/
theorem binLen_eq_of_Ico {a n : ℕ} (h1 : 2 ^ a ≤ n) (h2 : n < 2 ^ (a + 1)) :
    binLen n = a + 1 := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := a); omega
  have hpos : 0 < binLen n := binLen_pos_iff.mpr (Nat.pos_of_ne_zero hn0)
  have hupper : binLen n - 1 < a + 1 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (lt_of_le_of_lt (two_pow_pred_le_of_ne_zero hn0) h2)
  have hlower : a < binLen n :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (lt_of_le_of_lt h1 (lt_two_pow_length_canonicalBin n))
  omega

/-! ### 2. Subword occurrence splitting, `blockCount`, `blockDiff`, and recurrences -/

private lemma bitCompl_drop : ∀ (i : ℕ) (v : List Bool),
    (List.bitCompl v).drop i = List.bitCompl (v.drop i)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | i + 1, _ :: v => bitCompl_drop i v

private lemma bitCompl_take : ∀ (i : ℕ) (v : List Bool),
    (List.bitCompl v).take i = List.bitCompl (v.take i)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | i + 1, b :: v => congrArg ((!b) :: ·) (bitCompl_take i v)

/-- Bitwise complementation preserves contiguous pattern counts. -/
theorem listWordCount_bitCompl (w v : List Bool) :
    Nat.listWordCount (List.bitCompl w) (List.bitCompl v) = Nat.listWordCount w v := by
  rw [Nat.listWordCount_eq_card_filter_take_drop, Nat.listWordCount_eq_card_filter_take_drop,
    List.length_bitCompl, List.length_bitCompl]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, bitCompl_drop, bitCompl_take,
    List.bitCompl_bijective.injective.eq_iff]

/-- Buffer split identity: if `u` has length `|w| - 1` (`1 ≤ |w|`), every occurrence of `w` in
`v ++ u ++ x` lies wholly in `v ++ u` or wholly in `u ++ x`. -/
theorem listWordCount_append_buffer {w v u x : List Bool} (hw : 1 ≤ w.length)
    (hu : u.length = w.length - 1) :
    Nat.listWordCount w (v ++ u ++ x) =
      Nat.listWordCount w (v ++ u) + Nat.listWordCount w (u ++ x) := by
  rw [Nat.listWordCount_eq_card_filter_take_drop, Nat.listWordCount_eq_card_filter_take_drop,
    Nat.listWordCount_eq_card_filter_take_drop, Finset.card_filter, Finset.card_filter,
    Finset.card_filter]
  have hlen1 : (v ++ u ++ x).length + 1 - w.length = v.length + x.length := by
    simp [List.length_append, hu]; omega
  have hlen2 : (v ++ u).length + 1 - w.length = v.length := by
    simp [List.length_append, hu]; omega
  have hlen3 : (u ++ x).length + 1 - w.length = x.length := by
    simp [List.length_append, hu]; omega
  rw [hlen1, hlen2, hlen3, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ (v ++ u).length := by simp [List.length_append]; omega
    have hdrop_len : w.length ≤ ((v ++ u).drop i).length := by
      simp [List.length_drop, List.length_append, hu]; omega
    rw [List.drop_append_of_le_length hi_le, List.take_append_of_le_length hdrop_len]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [List.append_assoc, ← List.drop_drop, List.drop_left]

/-- Prepending `k` extra `false` bits before a length-`(ℓ - 1)` `false` buffer adds `k` occurrences
of `0^ℓ`. -/
theorem listWordCount_replicate_false_cons (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) (v : List Bool) :
    Nat.listWordCount (List.replicate ℓ false) (List.replicate (ℓ - 1 + k) false ++ v) =
      k + Nat.listWordCount (List.replicate ℓ false) (List.replicate (ℓ - 1) false ++ v) := by
  have hrep : List.replicate (ℓ - 1 + k) false =
      List.replicate k false ++ List.replicate (ℓ - 1) false := by
    rw [Nat.add_comm, List.replicate_add]
  rw [hrep, listWordCount_append_buffer (by simp [hℓ]) (by simp)]
  congr 1
  rw [← List.replicate_add, Nat.listWordCount_eq_card_filter_take_drop]
  have hlen : (List.replicate (k + (ℓ - 1)) false).length + 1 -
      (List.replicate ℓ false).length = k := by simp; omega
  rw [hlen]
  suffices hfilt :
      (Finset.range k).filter
        (fun i ↦ ((List.replicate (k + (ℓ - 1)) false).drop i).take
          (List.replicate ℓ false).length = List.replicate ℓ false) = Finset.range k by
    rw [hfilt, Finset.card_range]
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, List.length_replicate, List.drop_replicate,
    List.take_replicate, and_iff_left_iff_imp]
  intro hi
  rw [Nat.min_eq_left (by omega)]

private lemma listWordCount_cons_of_take_ne {w : List Bool} (a : Bool)
    (b : List Bool) (htake : (a :: b).take w.length ≠ w) :
    Nat.listWordCount w (a :: b) = Nat.listWordCount w b := by
  by_cases hlt : (a :: b).length < w.length
  · rw [Nat.listWordCount_eq_zero_of_lt hlt,
      Nat.listWordCount_eq_zero_of_lt (by simp at hlt; omega)]
  · rw [Nat.listWordCount_eq_card_filter_take_drop, Nat.listWordCount_eq_card_filter_take_drop,
      Finset.card_filter, Finset.card_filter,
      show (a :: b).length + 1 - w.length = (b.length + 1 - w.length) + 1 by simp at hlt ⊢; omega,
      Finset.sum_range_succ']
    simp [htake]

private lemma listWordCount_replicate_false_prefix_aux (ℓ : ℕ) (v : List Bool)
    (hv : v.head? ≠ some false) :
    ∀ k < ℓ,
      Nat.listWordCount (List.replicate ℓ false) (List.replicate k false ++ v) =
        Nat.listWordCount (List.replicate ℓ false) v
  | 0, _ => rfl
  | k + 1, hk => by
    rw [List.replicate_succ, List.cons_append, listWordCount_cons_of_take_ne,
      listWordCount_replicate_false_prefix_aux ℓ v hv k (by omega)]
    intro heq
    have hget := congrArg (fun l : List Bool ↦ l[k + 1]?) heq
    simp only [List.length_replicate] at hget
    rw [List.getElem?_take_of_lt hk, List.getElem?_replicate,
      ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] at hget
    cases v with
    | nil =>
      rw [List.getElem?_cons_succ, List.append_nil, List.getElem?_replicate,
        ite_eq_right_iff.mpr (fun h ↦ by omega)] at hget
      simp at hget
    | cons b u =>
      cases b with
      | false => simp at hv
      | true =>
        rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.sub_self, List.getElem?_cons_zero] at hget
        simp at hget

/-- When `v` does not start with `false`, prepending `ℓ - 1` leading `false` digits creates no new
occurrences of `0^ℓ`. -/
theorem listWordCount_replicate_false_prefix (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (v : List Bool)
    (hv : v.head? ≠ some false) :
    Nat.listWordCount (List.replicate ℓ false) (List.replicate (ℓ - 1) false ++ v) =
      Nat.listWordCount (List.replicate ℓ false) v :=
  listWordCount_replicate_false_prefix_aux ℓ v hv (ℓ - 1) (by omega)

private lemma listWordCount_replicate_false_of_ne {w : List Bool}
    (hw : w ≠ List.replicate w.length false) (k : ℕ) :
    Nat.listWordCount w (List.replicate k false) = 0 := by
  rw [Nat.listWordCount_eq_card_filter_take_drop, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  rw [Finset.mem_range, List.length_replicate] at hi
  rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  exact Ne.symm hw

private lemma listWordCount_eq_ite_of_length_eq {w b : List Bool} (hlen : b.length = w.length) :
    Nat.listWordCount w b = if b = w then 1 else 0 := by
  rw [Nat.listWordCount_eq_card_filter_take_drop, show b.length + 1 - w.length = 1 by omega]
  have hr : Finset.range 1 = {0} := rfl
  rw [hr, Finset.card_filter, Finset.sum_singleton, List.drop_zero,
    List.take_of_length_le hlen.le]

/-- Number of occurrences `N^w(n) = |0^{|w|-1} (n)_2|_w` of `w` in the canonical binary expansion
of `n` preceded by `|w| - 1` leading zeros. -/
def blockCount (w : List Bool) (n : ℕ) : ℕ :=
  Nat.listWordCount w (List.replicate (w.length - 1) false ++ canonicalBin n)

theorem blockCount_def (w : List Bool) (n : ℕ) :
    blockCount w n =
      Nat.listWordCount w (List.replicate (w.length - 1) false ++ canonicalBin n) := rfl

@[simp, grind =]
theorem blockCount_zero_of_two_le {w : List Bool} (hw : 2 ≤ w.length) : blockCount w 0 = 0 := by
  rw [blockCount_def, canonicalBin_zero, List.append_nil]
  exact Nat.listWordCount_eq_zero_of_lt (by simp; omega)

/-- For all-zero blocks `0^ℓ` (`1 ≤ ℓ`), the leading-zero convention adds no extra occurrences. -/
theorem blockCount_replicate_false {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    blockCount (List.replicate ℓ false) n =
      Nat.listWordCount (List.replicate ℓ false) (canonicalBin n) := by
  rw [blockCount_def, List.length_replicate]
  refine listWordCount_replicate_false_prefix ℓ hℓ (canonicalBin n) ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [head?_canonicalBin hn]

private lemma count_true_map_beq_one :
    ∀ {L : List ℕ}, (∀ d ∈ L, d < 2) → (L.map (· == 1)).count true = L.sum
  | [], _ => rfl
  | d :: L, hL => by
    have hd : d < 2 := hL d List.mem_cons_self
    have htail : ∀ x ∈ L, x < 2 := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    rw [List.map_cons, List.count_cons, List.sum_cons, count_true_map_beq_one htail]
    interval_cases d <;> simp [Nat.add_comm]

/-- Counting occurrences of `[true]` coincides with the binary Hamming weight `Nat.popcount`. -/
theorem blockCount_singleton_true (n : ℕ) : blockCount [true] n = n.popcount := by
  rw [blockCount_def, List.length_singleton, Nat.sub_self, List.replicate_zero, List.nil_append,
    Nat.listWordCount_singleton, canonicalBin_def, List.count_reverse,
    Nat.popcount_eq_sum_digits_two]
  exact count_true_map_beq_one fun d hd ↦ Nat.digits_lt_base (by omega) hd

/-- Kummer's `2`-adic binomial valuation identity expressed via `blockCount [true]`. -/
theorem blockCount_singleton_true_sub_eq_popcount_sub_factorization (n t : ℕ) :
    (blockCount [true] (n + t) : ℤ) - blockCount [true] n =
      blockCount [true] t - ((n + t).choose t).factorization 2 := by
  simp only [blockCount_singleton_true]
  have hkum := Nat.popcount_add_add_factorization_choose_two t n
  rw [Nat.add_comm t n] at hkum
  omega

/-- Concrete sanity check: `N^{001}(9) = |001001|_{001} = 2`. -/
theorem blockCount_example_001_9 : blockCount [false, false, true] 9 = 2 := by
  decide

/-- One-step recurrence for `blockCount w n` whenever `(w, n) ≠ (0^{|w|}, 0)`. -/
theorem blockCount_recurrence {w : List Bool} {n : ℕ} (hw : 1 ≤ w.length)
    (hnot : ¬ (w = List.replicate w.length false ∧ n = 0)) :
    blockCount w n =
      blockCount w (n / 2) + if n % 2 ^ w.length = binWordVal w then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hw_ne : w ≠ List.replicate w.length false := fun h ↦ hnot ⟨h, rfl⟩
    have hval_ne : 0 ≠ binWordVal w := by
      intro h0
      apply hw_ne
      rw [← binWordVal_inj_of_length_eq (by simp)]
      simpa using h0.symm
    have hzero : Nat.listWordCount w (List.replicate (w.length - 1) false) = 0 :=
      Nat.listWordCount_eq_zero_of_lt (by simp; omega)
    simp [blockCount_def, hzero, hval_ne]
  · set B := List.replicate (w.length - 1) false ++ canonicalBin (n / 2)
    have hB_len : w.length - 1 ≤ B.length := by simp [B]
    set v := B.take (B.length - (w.length - 1))
    set u := B.drop (B.length - (w.length - 1))
    have hv_u : v ++ u = B := List.take_append_drop _ B
    have hu_len : u.length = w.length - 1 := by simp [u]; omega
    have hexp :
        List.replicate (w.length - 1) false ++ canonicalBin n = v ++ u ++ [n % 2 == 1] := by
      rw [hv_u, canonicalBin_eq_append_mod_two hn, List.append_assoc]
    rw [blockCount_def, hexp, listWordCount_append_buffer hw hu_len, hv_u, ← blockCount_def]
    congr 1
    have hux_len : (u ++ [n % 2 == 1]).length = w.length := by simp [hu_len]; omega
    rw [listWordCount_eq_ite_of_length_eq hux_len]
    have hn_val : n = 2 ^ w.length * binWordVal v + binWordVal (u ++ [n % 2 == 1]) := by
      have h1 : binWordVal (List.replicate (w.length - 1) false ++ canonicalBin n) = n := by simp
      rw [hexp, List.append_assoc, binWordVal_append, hux_len] at h1
      exact h1.symm
    have hmod : n % 2 ^ w.length = binWordVal (u ++ [n % 2 == 1]) := by
      have hlt : binWordVal (u ++ [n % 2 == 1]) < 2 ^ w.length :=
        hux_len ▸ binWordVal_lt_two_pow (u ++ [n % 2 == 1])
      conv_lhs => rw [hn_val]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact if_congr ((binWordVal_inj_of_length_eq hux_len).symm.trans (by rw [hmod])) rfl rfl

theorem blockCount_zero_one_zero : blockCount [false, true] 0 = 0 :=
  blockCount_zero_of_two_le (by decide)

/-- Doubling `t` preserves the count of `01` blocks (maximal `1`-runs). -/
theorem blockCount_zero_one_two_mul (t : ℕ) :
    blockCount [false, true] (2 * t) = blockCount [false, true] t := by
  rw [blockCount_recurrence (by decide) (fun h ↦ by nomatch h.1)]
  have hdiv : 2 * t / 2 = t := by omega
  have hmod : (2 * t) % 2 ^ ([false, true] : List Bool).length ≠ binWordVal [false, true] := by
    change (2 * t) % 4 ≠ 1; omega
  rw [hdiv, ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), add_zero]

/-- Appending binary digits `01` (`t ↦ 4 * t + 1`) increments `N^{01}` by `1`. -/
theorem blockCount_zero_one_four_mul_add_one (t : ℕ) :
    blockCount [false, true] (4 * t + 1) = blockCount [false, true] t + 1 := by
  rw [blockCount_recurrence (by decide) (fun h ↦ by nomatch h.1)]
  have hdiv : (4 * t + 1) / 2 = 2 * t := by omega
  have hmod : (4 * t + 1) % 2 ^ ([false, true] : List Bool).length = binWordVal [false, true] := by
    change (4 * t + 1) % 4 = 1; omega
  rw [hdiv, blockCount_zero_one_two_mul, ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]

/-- Addition difference `d^w_t(n)` of `blockCount w`, incorporating the canonical-length correction
`- |(n + t)_2| + |(n)_2|` when `w = 0^{|w|}`. -/
def blockDiff (w : List Bool) (t n : ℕ) : ℤ :=
  if w = List.replicate w.length false then
    (blockCount w (n + t) : ℤ) - blockCount w n - (binLen (n + t) : ℤ) + binLen n
  else
    (blockCount w (n + t) : ℤ) - blockCount w n

theorem blockDiff_def (w : List Bool) (t n : ℕ) :
    blockDiff w t n =
      if w = List.replicate w.length false then
        (blockCount w (n + t) : ℤ) - blockCount w n - (binLen (n + t) : ℤ) + binLen n
      else
        (blockCount w (n + t) : ℤ) - blockCount w n := rfl

@[simp, grind =]
theorem blockDiff_zero_left (w : List Bool) (n : ℕ) : blockDiff w 0 n = 0 := by
  simp [blockDiff_def]

/-- For `w ≠ 0^{|w|}`, `blockDiff w t n` is the plain difference `N^w(n + t) - N^w(n)`. -/
theorem blockDiff_of_ne_replicate_false {w : List Bool} (hw : w ≠ List.replicate w.length false)
    (t n : ℕ) :
    blockDiff w t n = (blockCount w (n + t) : ℤ) - blockCount w n := by
  rw [blockDiff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]

/-- Whenever `(n + t)_2` and `(n)_2` have equal length, `blockDiff w t n = N^w(n + t) - N^w(n)`
for every word `w` (including `0^{|w|}`). -/
theorem blockDiff_of_binLen_eq {w : List Bool} {t n : ℕ} (hlen : binLen (n + t) = binLen n) :
    blockDiff w t n = (blockCount w (n + t) : ℤ) - blockCount w n := by
  rw [blockDiff_def]
  split_ifs <;> omega

/-- Word-level carry-free localization: across a buffer `u` of length `|w| - 1`, any prefix `v`
cancels from the subword count difference between `v ++ u ++ z` and `v ++ u ++ x`. -/
theorem listWordCount_no_carry {w x z u : List Bool} (v : List Bool)
    (hxz : x.length = z.length) (hu : u.length = w.length - 1) :
    (Nat.listWordCount w (v ++ u ++ z) : ℤ) - Nat.listWordCount w (v ++ u ++ x) =
      (Nat.listWordCount w (u ++ z) : ℤ) - Nat.listWordCount w (u ++ x) := by
  cases w with
  | nil =>
    simp [Nat.listWordCount_nil_left, List.length_append, hxz]
  | cons a w' =>
    rw [listWordCount_append_buffer (by simp) hu, listWordCount_append_buffer (by simp) hu]
    omega

private lemma listWordCount_replicate_false_add_of_ne {w : List Bool} (hw1 : 1 ≤ w.length)
    (hw_ne : w ≠ List.replicate w.length false) (k : ℕ) (c : List Bool) :
    Nat.listWordCount w (List.replicate (w.length - 1 + k) false ++ c) =
      Nat.listWordCount w (List.replicate (w.length - 1) false ++ c) := by
  rw [Nat.add_comm, List.replicate_add, listWordCount_append_buffer hw1 (by simp),
    ← List.replicate_add, listWordCount_replicate_false_of_ne hw_ne, zero_add]

/-- Carry-free localization for `blockDiff`: if `|x| = |z|`, `|u| = |w| - 1`, `2 ≤ |w|`, and
`[z]_2 = [x]_2 + t`, then `d^w_t([v ++ u ++ x]_2) = |u ++ z|_w - |u ++ x|_w` for every prefix `v`
and every word `w` (including `0^{|w|}`). -/
theorem blockDiff_no_carry {w x z u : List Bool} (v : List Bool) {t : ℕ}
    (hw : 2 ≤ w.length) (hxz : x.length = z.length) (hu : u.length = w.length - 1)
    (hadd : binWordVal z = binWordVal x + t) :
    blockDiff w t (binWordVal (v ++ u ++ x)) =
      (Nat.listWordCount w (u ++ z) : ℤ) - Nat.listWordCount w (u ++ x) := by
  have hw1 : 1 ≤ w.length := by omega
  set n := binWordVal (v ++ u ++ x)
  have hnt : binWordVal (v ++ u ++ z) = n + t := by
    simp only [n, binWordVal_append, ← hxz, hadd]; ring
  have hlen_wx : binLen n ≤ (v ++ u ++ x).length :=
    length_canonicalBin_le_of_binWordVal (v ++ u ++ x)
  have hlen_wz : binLen (n + t) ≤ (v ++ u ++ z).length := by
    rw [← hnt]; exact length_canonicalBin_le_of_binWordVal (v ++ u ++ z)
  have hwx_eq :
      List.replicate (w.length - 1) false ++ (v ++ u ++ x) =
        List.replicate (w.length - 1 + ((v ++ u ++ x).length - binLen n)) false ++
          canonicalBin n := by
    conv_lhs => rw [eq_replicate_false_append_canonicalBin (v ++ u ++ x)]
    rw [← List.append_assoc, ← List.replicate_add]
    rfl
  have hwz_eq :
      List.replicate (w.length - 1) false ++ (v ++ u ++ z) =
        List.replicate (w.length - 1 + ((v ++ u ++ z).length - binLen (n + t))) false ++
          canonicalBin (n + t) := by
    conv_lhs => rw [eq_replicate_false_append_canonicalBin (v ++ u ++ z)]
    rw [hnt, ← List.append_assoc, ← List.replicate_add]
    rfl
  have hcancel := listWordCount_no_carry (w := w) (List.replicate (w.length - 1) false ++ v) hxz hu
  simp only [List.append_assoc] at hcancel hwx_eq hwz_eq
  rw [blockDiff_def]
  split_ifs with hw_zero
  · have hlen_w : (List.replicate w.length false).length = w.length := List.length_replicate
    have hcx :
        Nat.listWordCount w (List.replicate (w.length - 1) false ++ (v ++ (u ++ x))) =
          ((v ++ u ++ x).length - binLen n) + blockCount w n := by
      rw [hwx_eq, blockCount_def]
      conv_lhs => rw [hw_zero]
      conv_rhs => rw [hw_zero]
      simpa [hlen_w] using listWordCount_replicate_false_cons w.length
        ((v ++ u ++ x).length - binLen n) hw1 (canonicalBin n)
    have hcz :
        Nat.listWordCount w (List.replicate (w.length - 1) false ++ (v ++ (u ++ z))) =
          ((v ++ u ++ z).length - binLen (n + t)) + blockCount w (n + t) := by
      rw [hwz_eq, blockCount_def]
      conv_lhs => rw [hw_zero]
      conv_rhs => rw [hw_zero]
      simpa [hlen_w] using listWordCount_replicate_false_cons w.length
        ((v ++ u ++ z).length - binLen (n + t)) hw1 (canonicalBin (n + t))
    have hvux_len : (v ++ u ++ x).length = (v ++ u ++ z).length := by
      simp [List.length_append, hxz]
    rw [hcz, hcx] at hcancel
    omega
  · have hcx :
        Nat.listWordCount w (List.replicate (w.length - 1) false ++ (v ++ (u ++ x))) =
          blockCount w n := by
      rw [hwx_eq, listWordCount_replicate_false_add_of_ne hw1 hw_zero, blockCount_def]
    have hcz :
        Nat.listWordCount w (List.replicate (w.length - 1) false ++ (v ++ (u ++ z))) =
          blockCount w (n + t) := by
      rw [hwz_eq, listWordCount_replicate_false_add_of_ne hw1 hw_zero, blockCount_def]
    rw [hcz, hcx] at hcancel
    exact hcancel

/-! ### 3. Step function `stepPhi`, universal `blockDiff` recurrence, and level sets -/

/-- Modular step function `φ(t, n) ∈ {-1, 0, 1}` in the one-step recurrence for `blockDiff`. -/
def stepPhi (w : List Bool) (t n : ℕ) : ℤ :=
  if (t : ZMod (2 ^ w.length)) =
        (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) ∧
      (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) ≠ 0 then 1
  else if (t : ZMod (2 ^ w.length)) ≠
        (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) ∧
      (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) = 0 then -1
  else 0

theorem stepPhi_def (w : List Bool) (t n : ℕ) :
    stepPhi w t n =
      if (t : ZMod (2 ^ w.length)) =
            (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) ∧
          (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) ≠ 0 then 1
      else if (t : ZMod (2 ^ w.length)) ≠
            (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) ∧
          (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) = 0 then -1
      else 0 := rfl

private lemma zmod_natCast_eq_binWordVal_iff (w : List Bool) (a : ℕ) :
    (a : ZMod (2 ^ w.length)) = (binWordVal w : ZMod (2 ^ w.length)) ↔
      a % 2 ^ w.length = binWordVal w := by
  let _ : NeZero (2 ^ w.length) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos w.length)⟩
  rw [← ZMod.val_injective (2 ^ w.length) |>.eq_iff, ZMod.val_natCast,
    ZMod.val_natCast_of_lt (binWordVal_lt_two_pow w)]

/-- Representation of `stepPhi w t n` as the difference of congruence indicators modulo
`2 ^ |w|`. -/
theorem stepPhi_eq_indicator_sub (w : List Bool) (t n : ℕ) :
    stepPhi w t n =
      (if (n + t) % 2 ^ w.length = binWordVal w then (1 : ℤ) else 0) -
        (if n % 2 ^ w.length = binWordVal w then 1 else 0) := by
  have hp :
      ((t : ZMod (2 ^ w.length)) =
        (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length))) ↔
        (n + t) % 2 ^ w.length = binWordVal w := by
    rw [eq_sub_iff_add_eq', ← Nat.cast_add, zmod_natCast_eq_binWordVal_iff]
  have hq :
      ((binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) = 0) ↔
        n % 2 ^ w.length = binWordVal w := by
    rw [sub_eq_zero, eq_comm, zmod_natCast_eq_binWordVal_iff]
  rw [stepPhi_def]
  by_cases h1 : (n + t) % 2 ^ w.length = binWordVal w <;>
    by_cases h2 : n % 2 ^ w.length = binWordVal w
  · have hz1 : (t : ZMod (2 ^ w.length)) =
        (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) := hp.mpr h1
    have hz2 : (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) = 0 := hq.mpr h2
    simp [h1, h2, hz1, hz2]
  · have hz1 : (t : ZMod (2 ^ w.length)) =
        (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) := hp.mpr h1
    have hz2 : (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) ≠ 0 :=
      hq.not.mpr h2
    simp [h1, h2, hz1, hz2]
  · have hz1 : (t : ZMod (2 ^ w.length)) ≠
        (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) := hp.not.mpr h1
    have hz2 : (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) = 0 := hq.mpr h2
    rw [hz2] at hz1
    simp [h1, h2, hz1, hz2]
  · have hz1 : (t : ZMod (2 ^ w.length)) ≠
        (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) := hp.not.mpr h1
    have hz2 : (binWordVal w : ZMod (2 ^ w.length)) - (n : ZMod (2 ^ w.length)) ≠ 0 :=
      hq.not.mpr h2
    simp [h1, h2, hz1, hz2]

/-- Periodicity of `stepPhi` in `t` modulo `2 ^ |w|`. -/
theorem stepPhi_periodic_t (w : List Bool) (t n : ℕ) :
    stepPhi w (t + 2 ^ w.length) n = stepPhi w t n := by
  simp only [stepPhi_def, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have h0 : ((2 : ZMod (2 ^ w.length)) ^ w.length) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ w.length)
  simp [h0]

/-- Periodicity of `stepPhi` in `n` modulo `2 ^ |w|`. -/
theorem stepPhi_periodic_n (w : List Bool) (t n : ℕ) :
    stepPhi w t (n + 2 ^ w.length) = stepPhi w t n := by
  simp only [stepPhi_def, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have h0 : ((2 : ZMod (2 ^ w.length)) ^ w.length) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ w.length)
  simp [h0]

private lemma stepPhi_add_mul_two_pow_n (w : List Bool) (t m j : ℕ) :
    stepPhi w t (2 ^ w.length * m + j) = stepPhi w t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 ^ w.length * (m + 1) + j = (2 ^ w.length * m + j) + 2 ^ w.length by ring,
      stepPhi_periodic_n, ih]

/-- If `2 ^ |w|` divides `t`, then `stepPhi w t n = 0` for all `n`. -/
theorem stepPhi_zero_of_dvd {w : List Bool} {t : ℕ} (ht : 2 ^ w.length ∣ t) (n : ℕ) :
    stepPhi w t n = 0 := by
  have ht0 : (t : ZMod (2 ^ w.length)) = 0 := (ZMod.natCast_eq_zero_iff t (2 ^ w.length)).mpr ht
  rw [stepPhi_def, ht0]
  split_ifs with h1 h2
  · exact absurd h1.1.symm h1.2
  · exact absurd h2.2.symm h2.1
  · rfl

/-- Boundedness `|φ(t, n)| ≤ 1`. -/
theorem abs_stepPhi_le_one (w : List Bool) (t n : ℕ) : |stepPhi w t n| ≤ 1 := by
  rw [stepPhi_def]
  split_ifs <;> norm_num

private lemma blockDiff_of_eq_replicate_false {w : List Bool}
    (hw : w = List.replicate w.length false) (t n : ℕ) :
    blockDiff w t n =
      (blockCount w (n + t) : ℤ) - blockCount w n - (binLen (n + t) : ℤ) + binLen n := by
  rw [blockDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hw h)]

/-- Universal one-step recurrence for `blockDiff`: for every binary word `w` of length `≥ 2`
(including `0^{|w|}`) and all `t, n ∈ ℕ`,
`d^w_t(n) = d^w_{⌊t/2⌋ + (tn mod 2)}(⌊n/2⌋) + φ(t, n)`. -/
theorem blockDiff_recurrence {w : List Bool} (hw : 2 ≤ w.length) (t n : ℕ) :
    blockDiff w t n = blockDiff w (t / 2 + (t * n) % 2) (n / 2) + stepPhi w t n := by
  have hw1 : 1 ≤ w.length := by omega
  have hdiv_add : n / 2 + (t / 2 + (t * n) % 2) = (n + t) / 2 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;>
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      simp only [ht, hn] <;> omega
  by_cases hw_zero : w = List.replicate w.length false
  · rcases eq_or_ne t 0 with rfl | ht
    · simp [stepPhi_zero_of_dvd (dvd_zero _)]
    · rw [blockDiff_of_eq_replicate_false hw_zero, blockDiff_of_eq_replicate_false hw_zero,
        hdiv_add, stepPhi_eq_indicator_sub]
      have hbw : binWordVal w = 0 := by rw [hw_zero, binWordVal_replicate_false]
      rcases eq_or_ne n 0 with rfl | hn
      · have ht_pos : 0 < binLen t := binLen_pos_iff.mpr (Nat.pos_of_ne_zero ht)
        have hbl : binLen t = binLen (t / 2) + 1 := by have := binLen_div_two t; omega
        have hrec_t := blockCount_recurrence (w := w) (n := t) hw1 (fun h ↦ ht h.2)
        have h0mod : 0 % 2 ^ w.length = binWordVal w := by simp [hbw]
        simp only [zero_add, Nat.zero_div, blockCount_zero_of_two_le hw, Nat.cast_zero,
          binLen_zero, h0mod, ↓reduceIte]
        rw [hrec_t, hbl]
        push_cast
        ring
      · have hnt : n + t ≠ 0 := by omega
        have hn_pos : 0 < binLen n := binLen_pos_iff.mpr (Nat.pos_of_ne_zero hn)
        have hnt_pos : 0 < binLen (n + t) := binLen_pos_iff.mpr (Nat.pos_of_ne_zero hnt)
        have hbl_n : binLen n = binLen (n / 2) + 1 := by have := binLen_div_two n; omega
        have hbl_nt : binLen (n + t) = binLen ((n + t) / 2) + 1 := by
          have := binLen_div_two (n + t); omega
        have hrec_n := blockCount_recurrence (w := w) (n := n) hw1 (fun h ↦ hn h.2)
        have hrec_nt := blockCount_recurrence (w := w) (n := n + t) hw1 (fun h ↦ hnt h.2)
        rw [hrec_nt, hrec_n, hbl_nt, hbl_n]
        push_cast
        ring
  · rw [blockDiff_of_ne_replicate_false hw_zero, blockDiff_of_ne_replicate_false hw_zero,
      hdiv_add, stepPhi_eq_indicator_sub,
      blockCount_recurrence (w := w) (n := n + t) hw1 (fun h ↦ hw_zero h.1),
      blockCount_recurrence (w := w) (n := n) hw1 (fun h ↦ hw_zero h.1)]
    push_cast
    ring

/-- Level set `𝒟^w_t(k) = {n ∈ ℕ | d^w_t(n) = k}`. -/
def blockDiffSet (w : List Bool) (t : ℕ) (k : ℤ) : Set ℕ :=
  {n : ℕ | blockDiff w t n = k}

theorem blockDiffSet_def (w : List Bool) (t : ℕ) (k : ℤ) :
    blockDiffSet w t k = {n : ℕ | blockDiff w t n = k} := rfl

@[simp, grind =]
theorem mem_blockDiffSet {w : List Bool} {t : ℕ} {k : ℤ} {n : ℕ} :
    n ∈ blockDiffSet w t k ↔ blockDiff w t n = k := Iff.rfl

/-- Residue-conditioned level set `𝒟^w_{t, j}(k) = {n ∈ ℕ | d^w_t(2^{|w|-1} n + j) = k}`. -/
def condBlockDiffSet (w : List Bool) (t j : ℕ) (k : ℤ) : Set ℕ :=
  {n : ℕ | blockDiff w t (2 ^ (w.length - 1) * n + j) = k}

theorem condBlockDiffSet_def (w : List Bool) (t j : ℕ) (k : ℤ) :
    condBlockDiffSet w t j k = {n : ℕ | blockDiff w t (2 ^ (w.length - 1) * n + j) = k} := rfl

@[simp, grind =]
theorem mem_condBlockDiffSet {w : List Bool} {t j : ℕ} {k : ℤ} {n : ℕ} :
    n ∈ condBlockDiffSet w t j k ↔ blockDiff w t (2 ^ (w.length - 1) * n + j) = k := Iff.rfl

/-- Initial condition for `blockDiffSet` at `t = 0`. -/
theorem blockDiffSet_zero (w : List Bool) (k : ℤ) :
    blockDiffSet w 0 k = if k = 0 then Set.univ else ∅ := by
  ext n
  split_ifs with hk <;> simp [hk, eq_comm]

/-- Initial condition for `condBlockDiffSet` at `t = 0`. -/
theorem condBlockDiffSet_zero (w : List Bool) (j : ℕ) (k : ℤ) :
    condBlockDiffSet w 0 j k = if k = 0 then Set.univ else ∅ := by
  ext n
  split_ifs with hk <;> simp [hk, eq_comm]

/-- Partition of `𝒟^w_t(k)` by residue classes modulo `2 ^ (|w| - 1)`. -/
theorem blockDiffSet_eq_biUnion_condBlockDiffSet (w : List Bool) (t : ℕ) (k : ℤ) :
    blockDiffSet w t k =
      ⋃ j ∈ Finset.range (2 ^ (w.length - 1)),
        (fun n ↦ 2 ^ (w.length - 1) * n + j) '' condBlockDiffSet w t j k := by
  ext m
  simp only [mem_blockDiffSet, Set.mem_iUnion, Finset.mem_range, Set.mem_image,
    mem_condBlockDiffSet]
  constructor
  · intro hm
    refine ⟨m % 2 ^ (w.length - 1), Nat.mod_lt m (Nat.two_pow_pos _), m / 2 ^ (w.length - 1), ?_,
      Nat.div_add_mod m (2 ^ (w.length - 1))⟩
    rwa [Nat.div_add_mod]
  · rintro ⟨j, _, n, hn, rfl⟩
    exact hn

private lemma blockDiff_two_pow_mul_add {w : List Bool} (hw : 2 ≤ w.length) (t n r : ℕ) :
    blockDiff w t (2 ^ w.length * n + r) =
      blockDiff w (t / 2 + (t * r) % 2) (2 ^ (w.length - 1) * n + r / 2) + stepPhi w t r := by
  have hpow1 : 2 ^ (w.length - 1) * 2 = 2 ^ w.length := by
    rw [← pow_succ, show w.length - 1 + 1 = w.length by omega]
  have ht_mod : (t * (2 ^ w.length * n + r)) % 2 = (t * r) % 2 := by
    rw [Nat.mul_mod, ← hpow1,
      show 2 ^ (w.length - 1) * 2 * n + r = 2 * (2 ^ (w.length - 1) * n) + r by ring,
      Nat.mul_add_mod, ← Nat.mul_mod]
  have hdiv : (2 ^ w.length * n + r) / 2 = 2 ^ (w.length - 1) * n + r / 2 := by
    rw [← hpow1, show 2 ^ (w.length - 1) * 2 * n + r =
      2 * (2 ^ (w.length - 1) * n) + r by ring, Nat.mul_add_div (by omega)]
  rw [blockDiff_recurrence hw, stepPhi_add_mul_two_pow_n, ht_mod, hdiv]

/-- Parity decomposition recurrence for the residue-conditioned level sets `𝒟^w_{t, j}(k)` when
`2 ≤ |w|`. -/
theorem condBlockDiffSet_recurrence {w : List Bool} (hw : 2 ≤ w.length) (t j : ℕ) (k : ℤ) :
    condBlockDiffSet w t j k =
      ((fun n ↦ 2 * n) ''
        condBlockDiffSet w (t / 2 + (t * j) % 2) (j / 2) (k - stepPhi w t j)) ∪
      ((fun n ↦ 2 * n + 1) ''
        condBlockDiffSet w (t / 2 + (t * j) % 2) (j / 2 + 2 ^ (w.length - 2))
          (k - stepPhi w t (2 ^ (w.length - 1) + j))) := by
  have hpow1 : 2 ^ (w.length - 1) * 2 = 2 ^ w.length := by
    rw [← pow_succ, show w.length - 1 + 1 = w.length by omega]
  have hpow2 : 2 * 2 ^ (w.length - 2) = 2 ^ (w.length - 1) := by
    rw [mul_comm, ← pow_succ, show w.length - 2 + 1 = w.length - 1 by omega]
  have hodd_mod : (t * (2 ^ (w.length - 1) + j)) % 2 = (t * j) % 2 := by
    rw [Nat.mul_mod, ← hpow2, Nat.mul_add_mod, ← Nat.mul_mod]
  have hodd_div : (2 ^ (w.length - 1) + j) / 2 = j / 2 + 2 ^ (w.length - 2) := by
    rw [← hpow2, Nat.mul_add_div (by omega), Nat.add_comm]
  ext m
  simp only [mem_condBlockDiffSet, Set.mem_union, Set.mem_image]
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · constructor
    · intro hm
      left
      refine ⟨m / 2, ?_, by omega⟩
      have hm_eq : 2 ^ (w.length - 1) * m + j = 2 ^ w.length * (m / 2) + j := by
        rw [← hpow1, show 2 ^ (w.length - 1) * 2 * (m / 2) =
          2 ^ (w.length - 1) * (2 * (m / 2)) by ring, show 2 * (m / 2) = m by omega]
      rw [hm_eq, blockDiff_two_pow_mul_add hw] at hm
      linarith
    · rintro (⟨n, hn, rfl⟩ | ⟨n, _, hodd⟩)
      · have hm_eq : 2 ^ (w.length - 1) * (2 * n) + j = 2 ^ w.length * n + j := by
          rw [← hpow1]; ring
        rw [hm_eq, blockDiff_two_pow_mul_add hw]
        linarith
      · omega
  · constructor
    · intro hm
      right
      refine ⟨m / 2, ?_, by omega⟩
      have hm_eq :
          2 ^ (w.length - 1) * m + j = 2 ^ w.length * (m / 2) + (2 ^ (w.length - 1) + j) := by
        calc 2 ^ (w.length - 1) * m + j
            = 2 ^ (w.length - 1) * (2 * (m / 2) + 1) + j := by
                rw [show 2 * (m / 2) + 1 = m by omega]
          _ = (2 ^ (w.length - 1) * 2) * (m / 2) + (2 ^ (w.length - 1) + j) := by ring
          _ = 2 ^ w.length * (m / 2) + (2 ^ (w.length - 1) + j) := by rw [hpow1]
      rw [hm_eq, blockDiff_two_pow_mul_add hw, hodd_mod, hodd_div] at hm
      linarith
    · rintro (⟨n, _, heven⟩ | ⟨n, hn, rfl⟩)
      · omega
      · have hm_eq :
            2 ^ (w.length - 1) * (2 * n + 1) + j =
              2 ^ w.length * n + (2 ^ (w.length - 1) + j) := by
          rw [← hpow1]; ring
        rw [hm_eq, blockDiff_two_pow_mul_add hw, hodd_mod, hodd_div]
        linarith

end Papers.arxiv_2412_15851
