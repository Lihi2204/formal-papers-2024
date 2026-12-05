module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.Defs
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
import all Papers.arxiv_2405_02727.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pell Representations and the Universal 6-State Automaton for $\sqrt{2}$ in Base 2

This module formalizes Section 4.1, Table 2, and
Figure 4 of Aaron Barnoff, Curtis Bright, and Jeffrey Shallit, *"Using
finite automata to compute the base-`b` representation of the golden ratio and other quadratic
irrationals"* (`arXiv:2405.02727v1`), under standard Lean axioms. All Pell-number definitions
reuse the canonical `Nat.pell` from `PaperLib.NumberTheory.FibonacciPolynomial.Lucas`.

## Main declarations

* `Papers.arxiv_2405_02727.pellPairStep`, `Papers.arxiv_2405_02727.pellWordPair`,
  `Papers.arxiv_2405_02727.pellWordEval`, `Papers.arxiv_2405_02727.pellWordShiftEval`,
  `Papers.arxiv_2405_02727.pellWordEval_eq_sum`,
  `Papers.arxiv_2405_02727.pellWordShiftEval_eq_sum`
* `Papers.arxiv_2405_02727.IsValidPellWord`, `Papers.arxiv_2405_02727.IsCanonicalPellWord`,
  `Papers.arxiv_2405_02727.pellWord`, `Papers.arxiv_2405_02727.pellWordEquiv`
* `Papers.arxiv_2405_02727.table2_pow_two`, `Papers.arxiv_2405_02727.table2_pow_three`,
  `Papers.arxiv_2405_02727.pell_remark_12_vs_120`
* `Papers.arxiv_2405_02727.pellSuccShift`, `Papers.arxiv_2405_02727.pellBinetError`,
  `Papers.arxiv_2405_02727.pellBinetError_append_singleton`,
  `Papers.arxiv_2405_02727.pellBinetError_bounds_of_isValidPellWord`,
  `Papers.arxiv_2405_02727.natFloor_mul_one_add_sqrt_two`,
  `Papers.arxiv_2405_02727.natFloor_mul_sqrt_two`
* `Papers.arxiv_2405_02727.sd2Step`, `Papers.arxiv_2405_02727.sd2Output`,
  `Papers.arxiv_2405_02727.sd2DFAO`, `Papers.arxiv_2405_02727.sd2DFAO_state2_remark`,
  `Papers.arxiv_2405_02727.sd2DFAO_table2_pow_two`,
  `Papers.arxiv_2405_02727.sd2DFAO_hasLeadingZeroLoop`
* `Papers.arxiv_2405_02727.sd2DFAO_compute_of_isValidPellWord`,
  `Papers.arxiv_2405_02727.sd2DFAO_computes_sqrt_two_base2`,
  `Papers.arxiv_2405_02727.sd2DFAO_compute_pellWord_two_pow_map_val`,
  `Papers.arxiv_2405_02727.sd2DFAO_isMinimal`, `Papers.arxiv_2405_02727.sd2DFAO_card_le`

## Source correspondence

* Section 4.1, lines 371–421: `pellPairStep`, `pellWordPair`, `pellWordEval`,
  `pellWordShiftEval`, `pellWordEval_eq_sum`, `pellWordShiftEval_eq_sum`, `IsValidPellWord`,
  `IsCanonicalPellWord`, `pellWord`, `pellWordEquiv`, `pell_remark_12_vs_120`, `pellSuccShift`,
  `pellBinetError`, `natFloor_mul_one_add_sqrt_two`, `natFloor_mul_sqrt_two`.
* Table 2, lines 382–396: `table2_pow_two`, `table2_pow_three`.
* Figure 4, lines 411–421: `sd2Step`, `sd2Output`, `sd2DFAO`,
  `sd2DFAO_state2_remark`, `sd2DFAO_table2_pow_two`, `sd2DFAO_hasLeadingZeroLoop`,
  `sd2DFAO_compute_of_isValidPellWord`, `sd2DFAO_computes_sqrt_two_base2`, `sd2DFAO_isMinimal`,
  `sd2DFAO_card_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_02727

/-! ### Part 1: Monotonicity Helpers on Canonical `Nat.pell` -/

/-- Every Pell number `Nat.pell n` with `n ≥ 1` is strictly positive. -/
theorem pell_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Nat.pell n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m => rw [Nat.pell_add_two]; have := ih (by omega); omega

/-- Consecutive Pell numbers satisfy `Nat.pell n < Nat.pell (n + 1)` for all `n ≥ 1`. -/
theorem pell_lt_pell_succ {n : ℕ} (hn : 1 ≤ n) : Nat.pell n < Nat.pell (n + 1) := by
  cases n with
  | zero => omega
  | succ k => rw [Nat.pell_add_two]; have := pell_pos (n := k + 1) (by omega); omega

/-- The canonical Pell sequence `Nat.pell` is monotone on `ℕ`. -/
theorem pell_mono : Monotone Nat.pell :=
  monotone_nat_of_le_succ fun
    | 0 => by simp
    | k + 1 => le_of_lt (pell_lt_pell_succ (by omega))

/-- The canonical Pell sequence `Nat.pell` is strictly increasing on `{n : ℕ | 1 ≤ n}`. -/
theorem pell_strictMonoOn : StrictMonoOn Nat.pell (Set.Ici 1) := by
  intro a ha b _ hab
  induction b, hab using Nat.le_induction with
  | base => exact pell_lt_pell_succ ha
  | succ k hle ih =>
    have hk : k ∈ Set.Ici 1 := by change 1 ≤ a at ha; change 1 ≤ k; omega
    exact lt_trans (ih hk) (pell_lt_pell_succ hk)

/-! ### Part 2: MSB-First Pell Word Evaluation -/

/-- Single-digit transition step for simultaneous MSB-first evaluation of
`(∑ a_i P_{t+1-i}, ∑ a_i P_{t+2-i})` over `Fin 3`. -/
@[expose] def pellPairStep (p : ℕ × ℕ) (a : Fin 3) : ℕ × ℕ :=
  (p.2 + a.val, p.1 + 2 * p.2 + 2 * a.val)

/-- Explicit formula for `pellPairStep`. -/
theorem pellPairStep_def (p : ℕ × ℕ) (a : Fin 3) :
    pellPairStep p a = (p.2 + a.val, p.1 + 2 * p.2 + 2 * a.val) := rfl

/-- Left-fold pair accumulating `(pellWordEval w, pellWordShiftEval w)`. -/
@[expose] def pellWordPair (w : List (Fin 3)) : ℕ × ℕ := w.foldl pellPairStep (0, 0)

/-- Explicit formula for `pellWordPair`. -/
theorem pellWordPair_def (w : List (Fin 3)) : pellWordPair w = w.foldl pellPairStep (0, 0) := rfl

/-- Most-significant-digit-first Pell value `∑_{i} a_i P_{|w| - i}` of a ternary word. -/
@[expose] def pellWordEval (w : List (Fin 3)) : ℕ := (pellWordPair w).1

/-- Explicit formula for `pellWordEval`. -/
theorem pellWordEval_def (w : List (Fin 3)) : pellWordEval w = (pellWordPair w).1 := rfl

/-- Shifted most-significant-digit-first Pell value `∑_{i} a_i P_{|w| + 1 - i}` of a ternary
word. -/
@[expose] def pellWordShiftEval (w : List (Fin 3)) : ℕ := (pellWordPair w).2

/-- Explicit formula for `pellWordShiftEval`. -/
theorem pellWordShiftEval_def (w : List (Fin 3)) :
    pellWordShiftEval w = (pellWordPair w).2 := rfl

@[simp, grind =] theorem pellWordEval_nil : pellWordEval [] = 0 := rfl
@[simp, grind =] theorem pellWordShiftEval_nil : pellWordShiftEval [] = 0 := rfl

@[simp, grind =]
theorem pellWordEval_append_singleton (w : List (Fin 3)) (a : Fin 3) :
    pellWordEval (w ++ [a]) = pellWordShiftEval w + a.val := by
  simp [pellWordEval, pellWordShiftEval, pellWordPair, pellPairStep]

@[simp, grind =]
theorem pellWordShiftEval_append_singleton (w : List (Fin 3)) (a : Fin 3) :
    pellWordShiftEval (w ++ [a]) = pellWordEval w + 2 * pellWordShiftEval w + 2 * a.val := by
  simp [pellWordEval, pellWordShiftEval, pellWordPair, pellPairStep]

@[simp, grind =]
theorem pellWordEval_cons_zero (w : List (Fin 3)) : pellWordEval (0 :: w) = pellWordEval w := by
  simp [pellWordEval, pellWordPair, pellPairStep]

@[simp, grind =]
theorem pellWordShiftEval_cons_zero (w : List (Fin 3)) :
    pellWordShiftEval (0 :: w) = pellWordShiftEval w := by
  simp [pellWordShiftEval, pellWordPair, pellPairStep]

@[grind =]
theorem pellWordEval_append_zero (w : List (Fin 3)) :
    pellWordEval (w ++ [0]) = pellWordShiftEval w := by simp

private theorem pellWordEval_and_shift_cons (a : Fin 3) (w : List (Fin 3)) :
    pellWordEval (a :: w) = a.val * Nat.pell (w.length + 1) + pellWordEval w ∧
      pellWordShiftEval (a :: w) = a.val * Nat.pell (w.length + 2) + pellWordShiftEval w := by
  induction w using List.reverseRecOn with
  | nil => simp [pellWordEval, pellWordShiftEval, pellWordPair, pellPairStep]; omega
  | append_singleton u b ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hcons : a :: (u ++ [b]) = (a :: u) ++ [b] := rfl
    rw [hcons, pellWordEval_append_singleton, pellWordShiftEval_append_singleton,
      pellWordEval_append_singleton, pellWordShiftEval_append_singleton, List.length_append,
      List.length_singleton, ih1, ih2, Nat.pell_add_two (u.length + 1)]
    constructor <;> ring

/-- Prepending a most-significant digit `a` adds `a.val * Nat.pell (w.length + 1)` to
`pellWordEval w`. -/
theorem pellWordEval_cons (a : Fin 3) (w : List (Fin 3)) :
    pellWordEval (a :: w) = a.val * Nat.pell (w.length + 1) + pellWordEval w :=
  (pellWordEval_and_shift_cons a w).1

/-- Prepending a most-significant digit `a` adds `a.val * Nat.pell (w.length + 2)` to
`pellWordShiftEval w`. -/
theorem pellWordShiftEval_cons (a : Fin 3) (w : List (Fin 3)) :
    pellWordShiftEval (a :: w) = a.val * Nat.pell (w.length + 2) + pellWordShiftEval w :=
  (pellWordEval_and_shift_cons a w).2

/-- Explicit summation formula for `pellWordEval` in terms of `Nat.pell`. -/
theorem pellWordEval_eq_sum (w : List (Fin 3)) :
    pellWordEval w = ∑ i : Fin w.length, (w[i]).val * Nat.pell (w.length - i.val) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [pellWordEval_cons, ih]
    change a.val * Nat.pell (u.length + 1) +
        ∑ i : Fin u.length, (u[i]).val * Nat.pell (u.length - i.val) =
      ∑ i : Fin (u.length + 1), ((a :: u)[i.val]).val * Nat.pell (u.length + 1 - i.val)
    rw [Fin.sum_univ_succ]; simp

/-- Explicit summation formula for `pellWordShiftEval` in terms of `Nat.pell`. -/
theorem pellWordShiftEval_eq_sum (w : List (Fin 3)) :
    pellWordShiftEval w = ∑ i : Fin w.length, (w[i]).val * Nat.pell (w.length + 1 - i.val) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [pellWordShiftEval_cons, ih]
    change a.val * Nat.pell (u.length + 2) +
        ∑ i : Fin u.length, (u[i]).val * Nat.pell (u.length + 1 - i.val) =
      ∑ i : Fin (u.length + 1), ((a :: u)[i.val]).val * Nat.pell (u.length + 2 - i.val)
    rw [Fin.sum_univ_succ]; simp

/-! ### Part 3: Valid and Canonical Pell Words and Bijection with `ℕ` -/

/-- Syntactic validity of a Pell word over `{0, 1, 2}`: the least-significant digit is not `2`,
and every `2` is immediately followed by `0`. -/
@[expose] def IsValidPellWord (w : List (Fin 3)) : Prop :=
  (∀ a ∈ w.getLast?, a ≠ 2) ∧ w.IsChain (fun a b ↦ a = 2 → b = 0)

/-- Explicit characterization of `IsValidPellWord`. -/
theorem isValidPellWord_def (w : List (Fin 3)) :
    IsValidPellWord w ↔ (∀ a ∈ w.getLast?, a ≠ 2) ∧ w.IsChain (fun a b ↦ a = 2 → b = 0) :=
  Iff.rfl

/-- Canonical Pell words are valid Pell words without leading zeros. -/
@[expose] def IsCanonicalPellWord (w : List (Fin 3)) : Prop :=
  IsValidPellWord w ∧ ∀ h : w ≠ [], w.head h ≠ 0

/-- Explicit characterization of `IsCanonicalPellWord`. -/
theorem isCanonicalPellWord_def (w : List (Fin 3)) :
    IsCanonicalPellWord w ↔ IsValidPellWord w ∧ ∀ h : w ≠ [], w.head h ≠ 0 := Iff.rfl

@[simp] theorem isValidPellWord_nil : IsValidPellWord [] := by simp [IsValidPellWord]
@[simp] theorem isCanonicalPellWord_nil : IsCanonicalPellWord [] := by simp [IsCanonicalPellWord]

/-- Removing the leading digit of a valid Pell word preserves validity. -/
theorem IsValidPellWord.tail {a : Fin 3} {w : List (Fin 3)} (h : IsValidPellWord (a :: w)) :
    IsValidPellWord w := by
  rcases h with ⟨hlast, hchain⟩
  refine ⟨fun x hx ↦ hlast x ?_, hchain.tail⟩
  cases w with | nil => simp at hx | cons b u => simpa using hx

private theorem pellWordEval_lt_pell_aux :
    ∀ w : List (Fin 3),
      (IsValidPellWord w → pellWordEval w < Nat.pell (w.length + 1)) ∧
        (IsValidPellWord w.tail → pellWordEval w.tail < Nat.pell (w.tail.length + 1))
  | [] => by simp
  | [a] => by
    refine ⟨fun hw ↦ ?_, by simp⟩
    have ha : a ≠ 2 := hw.1 a (by simp)
    rw [pellWordEval_cons, List.length_nil, List.length_singleton, pellWordEval_nil, Nat.pell_one,
      Nat.pell_two]
    omega
  | a :: b :: u => by
    have ⟨ih_bu, ih_u⟩ := pellWordEval_lt_pell_aux (b :: u)
    refine ⟨fun hw ↦ ?_, fun hbu ↦ ih_bu hbu⟩
    have hbu : IsValidPellWord (b :: u) := hw.tail
    have hlt_bu : pellWordEval (b :: u) < Nat.pell (u.length + 2) := ih_bu hbu
    have hlt_u : pellWordEval u < Nat.pell (u.length + 1) := ih_u hbu.tail
    rw [pellWordEval_cons]
    change a.val * Nat.pell (u.length + 2) + pellWordEval (b :: u) < Nat.pell (u.length + 3)
    rw [Nat.pell_add_two (u.length + 1)]
    change a.val * Nat.pell (u.length + 2) + pellWordEval (b :: u) <
      2 * Nat.pell (u.length + 2) + Nat.pell (u.length + 1)
    by_cases ha : a = 2
    · have hb : b = 0 := by cases hch : hw.2; rename_i hrel _; exact hrel ha
      subst ha hb; rw [pellWordEval_cons_zero]
      omega
    · have hval : a.val ≤ 1 := by omega
      have hmul : a.val * Nat.pell (u.length + 2) ≤ Nat.pell (u.length + 2) := by nlinarith
      omega

/-- Every valid Pell word `w` of length `t` evaluates to strictly less than `Nat.pell (t + 1)`. -/
theorem pellWordEval_lt_pell_of_isValidPellWord {w : List (Fin 3)} (hw : IsValidPellWord w) :
    pellWordEval w < Nat.pell (w.length + 1) :=
  (pellWordEval_lt_pell_aux w).1 hw

/-- Fixed-length greedy Pell representation of `n < Nat.pell (k + 1)` using `k` digits. -/
@[expose] def pellWordAux : ℕ → ℕ → List (Fin 3)
  | 0, _ => []
  | k + 1, n =>
    let p := Nat.pell (k + 1)
    let d := min 2 (n / p)
    ⟨d, by omega⟩ :: pellWordAux k (n - d * p)

@[simp]
theorem length_pellWordAux (k n : ℕ) : (pellWordAux k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [pellWordAux, ih]

private theorem pellWordAux_spec (k : ℕ) :
    ∀ n < Nat.pell (k + 1),
      pellWordEval (pellWordAux k n) = n ∧ IsValidPellWord (pellWordAux k n) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n hn
    rcases k with _ | k
    · rw [Nat.pell_one] at hn; simp [pellWordAux]; omega
    · have hp : 0 < Nat.pell (k + 1) := pell_pos (by omega)
      have hdiv_le : n / Nat.pell (k + 1) ≤ 2 := by
        rw [Nat.div_le_iff_le_mul_add_pred hp]; rw [Nat.pell_add_two] at hn
        have := pell_mono (a := k) (b := k + 1) (by omega); omega
      have hd_eq : min 2 (n / Nat.pell (k + 1)) = n / Nat.pell (k + 1) := Nat.min_eq_right hdiv_le
      have hdm := Nat.div_add_mod n (Nat.pell (k + 1))
      have hcomm :
          n / Nat.pell (k + 1) * Nat.pell (k + 1) = Nat.pell (k + 1) * (n / Nat.pell (k + 1)) :=
        mul_comm _ _
      have hrem_eq :
          n - min 2 (n / Nat.pell (k + 1)) * Nat.pell (k + 1) = n % Nat.pell (k + 1) := by
        rw [hd_eq]; omega
      have hrec := ih k (by omega) (n % Nat.pell (k + 1)) (Nat.mod_lt n hp)
      have heval : pellWordEval (pellWordAux (k + 1) n) = n := by
        rw [pellWordAux, pellWordEval_cons, length_pellWordAux, hrem_eq, hrec.1]
        change min 2 (n / Nat.pell (k + 1)) * Nat.pell (k + 1) + n % Nat.pell (k + 1) = n
        rw [hd_eq]; omega
      refine ⟨heval, ?_⟩
      rcases k with _ | m
      · rw [Nat.pell_two] at hn; rw [pellWordAux, pellWordAux]
        refine ⟨fun a ha h2 ↦ ?_, List.IsChain.singleton _⟩
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha; subst ha
        have hval : min 2 (n / Nat.pell 1) = 2 := congrArg Fin.val h2
        rw [Nat.pell_one] at hval; omega
      · rw [pellWordAux, hrem_eq]; rcases hrec.2 with ⟨hlast, hchain⟩
        obtain ⟨b, u, hbu⟩ : ∃ b u, pellWordAux (m + 1) (n % Nat.pell (m + 2)) = b :: u := by
          cases h : pellWordAux (m + 1) (n % Nat.pell (m + 2)) with
          | nil => have := congrArg List.length h; simp at this
          | cons b u => exact ⟨b, u, rfl⟩
        change pellWordAux (m + 1) (n % Nat.pell (m + 2)) = b :: u at hbu
        rw [hbu] at hlast hchain ⊢
        refine ⟨fun a ha ↦ hlast a ha, List.IsChain.cons_cons (fun h2 ↦ ?_) hchain⟩
        have hq2 : n / Nat.pell (m + 1 + 1) = 2 := by
          have hv : min 2 (n / Nat.pell (m + 1 + 1)) = 2 := congrArg Fin.val h2
          rwa [hd_eq] at hv
        rw [Nat.pell_add_two] at hn
        have hmod_lt : n % Nat.pell (m + 1 + 1) < Nat.pell (m + 1) := by
          have : Nat.pell (m + 1 + 1) * (n / Nat.pell (m + 1 + 1)) =
              2 * Nat.pell (m + 1 + 1) := by rw [hq2, mul_comm]
          omega
        have hb_eq : b = ⟨min 2 ((n % Nat.pell (m + 1 + 1)) / Nat.pell (m + 1)), by omega⟩ := by
          rw [pellWordAux] at hbu; exact (List.cons.inj hbu).1.symm
        ext; rw [hb_eq]; simp only [Nat.div_eq_of_lt hmod_lt, Fin.val_zero]; decide

/-- Every valid Pell word `w` of length `k` is recovered by `pellWordAux k (pellWordEval w)`. -/
theorem eq_pellWordAux_of_isValidPellWord {w : List (Fin 3)} (hw : IsValidPellWord w) :
    w = pellWordAux w.length (pellWordEval w) := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    have hu : IsValidPellWord u := hw.tail
    have hlt : pellWordEval u < Nat.pell (u.length + 1) :=
      pellWordEval_lt_pell_of_isValidPellWord hu
    have hp : 0 < Nat.pell (u.length + 1) := pell_pos (by omega)
    have hdiv :
        (a.val * Nat.pell (u.length + 1) + pellWordEval u) / Nat.pell (u.length + 1) = a.val := by
      rw [mul_comm a.val, add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, zero_add]
    have hmin :
        min 2 ((a.val * Nat.pell (u.length + 1) + pellWordEval u) / Nat.pell (u.length + 1)) =
          a.val := by rw [hdiv]; exact Nat.min_eq_right (by omega)
    have hsub : (a.val * Nat.pell (u.length + 1) + pellWordEval u) -
        min 2 ((a.val * Nat.pell (u.length + 1) + pellWordEval u) / Nat.pell (u.length + 1)) *
          Nat.pell (u.length + 1) = pellWordEval u := by rw [hmin]; omega
    simp only [List.length_cons, pellWordAux, pellWordEval_cons, hsub]
    congr 1
    · ext; exact hmin.symm
    · exact ih hu

/-- Helper recursion searching for the smallest index `k` with `n < Nat.pell (k + 1)`. -/
@[expose] def pellLengthGo (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if n < Nat.pell (k + 1) then k else pellLengthGo n fuel (k + 1)

/-- Smallest length `k` such that `n < Nat.pell (k + 1)`. -/
@[expose] def pellLength (n : ℕ) : ℕ := pellLengthGo n n 0

/-- Explicit formula for `pellLength`. -/
theorem pellLength_def (n : ℕ) : pellLength n = pellLengthGo n n 0 := rfl

private theorem lt_pell_pellLengthGo (n : ℕ) :
    ∀ fuel k, n < fuel + Nat.pell (k + 1) → n < Nat.pell (pellLengthGo n fuel k + 1) := by
  intro fuel
  induction fuel with
  | zero => intro k h; simpa [pellLengthGo] using h
  | succ fuel ih =>
    intro k h; simp only [pellLengthGo]; split_ifs with hlt
    · exact hlt
    · apply ih (k + 1); have := pell_lt_pell_succ (n := k + 1) (by omega); omega

/-- Every natural number `n` satisfies `n < Nat.pell (pellLength n + 1)`. -/
theorem lt_pell_pellLength (n : ℕ) : n < Nat.pell (pellLength n + 1) :=
  lt_pell_pellLengthGo n n 0 (by simp)

/-- The canonical Pell representation `(n)_P` over `{0, 1, 2}`. -/
@[expose] def pellWord (n : ℕ) : List (Fin 3) :=
  (pellWordAux (pellLength n) n).dropWhile (· == 0)

/-- Explicit formula for `pellWord`. -/
theorem pellWord_def (n : ℕ) :
    pellWord n = (pellWordAux (pellLength n) n).dropWhile (· == 0) := rfl

private theorem isValidPellWord_dropWhile_zero {w : List (Fin 3)} (hw : IsValidPellWord w) :
    IsValidPellWord (w.dropWhile (· == 0)) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [List.dropWhile_cons]; split_ifs with h0
    · exact ih hw.tail
    · exact hw

private theorem pellWordEval_dropWhile_zero (w : List (Fin 3)) :
    pellWordEval (w.dropWhile (· == 0)) = pellWordEval w := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    simp only [List.dropWhile_cons]; split_ifs with h0
    · have ha : a = 0 := beq_iff_eq.mp h0; subst ha; rw [ih, pellWordEval_cons_zero]
    · rfl

private theorem head_dropWhile_zero_ne_zero (w : List (Fin 3)) :
    ∀ h : w.dropWhile (· == 0) ≠ [], (w.dropWhile (· == 0)).head h ≠ 0 := by
  induction w with
  | nil => intro h; exact (h rfl).elim
  | cons a u ih =>
    simp only [List.dropWhile_cons]; split_ifs with h0
    · exact ih
    · intro _; simpa using h0

/-- The greedy Pell word `pellWord n` is always syntactically valid. -/
theorem isValidPellWord_pellWord (n : ℕ) : IsValidPellWord (pellWord n) :=
  isValidPellWord_dropWhile_zero (pellWordAux_spec (pellLength n) n (lt_pell_pellLength n)).2

/-- The greedy Pell word `pellWord n` is always canonical (valid and without leading zeros). -/
theorem isCanonicalPellWord_pellWord (n : ℕ) : IsCanonicalPellWord (pellWord n) :=
  ⟨isValidPellWord_pellWord n, head_dropWhile_zero_ne_zero _⟩

/-- Evaluating `pellWord n` recovers `n`. -/
@[simp, grind =]
theorem pellWordEval_pellWord (n : ℕ) : pellWordEval (pellWord n) = n := by
  rw [pellWord, pellWordEval_dropWhile_zero]
  exact (pellWordAux_spec (pellLength n) n (lt_pell_pellLength n)).1

/-- A canonical Pell word of length `t` evaluates into `[Nat.pell t, Nat.pell (t + 1))`. -/
theorem pell_le_pellWordEval_of_isCanonicalPellWord {w : List (Fin 3)}
    (hw : IsCanonicalPellWord w) : Nat.pell w.length ≤ pellWordEval w := by
  cases w with
  | nil => simp
  | cons a u =>
    have ha : a ≠ 0 := hw.2 (by simp)
    rw [pellWordEval_cons, List.length_cons]
    have := Nat.le_mul_of_pos_left (Nat.pell (u.length + 1)) (by omega : 0 < a.val)
    omega

/-- Uniqueness of canonical Pell representations: every canonical Pell word `w` equals
`pellWord (pellWordEval w)`. -/
theorem eq_pellWord_of_isCanonicalPellWord {w : List (Fin 3)} (hw : IsCanonicalPellWord w) :
    w = pellWord (pellWordEval w) := by
  set n := pellWordEval w
  have hw' : IsCanonicalPellWord (pellWord n) := isCanonicalPellWord_pellWord n
  have heval : pellWordEval (pellWord n) = n := pellWordEval_pellWord n
  have hlen : w.length = (pellWord n).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pell_mono (a := w.length + 1) (b := (pellWord n).length) (by omega)
      have := pellWordEval_lt_pell_of_isValidPellWord hw.1
      have := pell_le_pellWordEval_of_isCanonicalPellWord hw'; omega
    · have := pell_mono (a := (pellWord n).length + 1) (b := w.length) (by omega)
      have := pellWordEval_lt_pell_of_isValidPellWord hw'.1
      have := pell_le_pellWordEval_of_isCanonicalPellWord hw; omega
  calc
    w = pellWordAux w.length n := eq_pellWordAux_of_isValidPellWord hw.1
    _ = pellWordAux (pellWord n).length (pellWordEval (pellWord n)) := by rw [hlen, heval]
    _ = pellWord n := (eq_pellWordAux_of_isValidPellWord hw'.1).symm

/-- Bijection between natural numbers and canonical Pell representations. -/
def pellWordEquiv : ℕ ≃ {w : List (Fin 3) // IsCanonicalPellWord w} where
  toFun n := ⟨pellWord n, isCanonicalPellWord_pellWord n⟩
  invFun w := pellWordEval w.1
  left_inv n := pellWordEval_pellWord n
  right_inv w := Subtype.ext (eq_pellWord_of_isCanonicalPellWord w.2).symm

@[simp]
theorem pellWordEquiv_apply (n : ℕ) :
    pellWordEquiv n = ⟨pellWord n, isCanonicalPellWord_pellWord n⟩ := by rfl

@[simp]
theorem pellWordEquiv_symm_apply (w : {w : List (Fin 3) // IsCanonicalPellWord w}) :
    pellWordEquiv.symm w = pellWordEval w.1 := by rfl

/-! ### Part 4: Concrete Pell Representations of Powers of `2` and `3` and Prefix Remark -/

/-- Canonical Pell representations of `2 ^ i` for `0 ≤ i ≤ 5`. -/
theorem table2_pow_two :
    pellWord (2 ^ 0) = [1] ∧ pellWord (2 ^ 1) = [1, 0] ∧ pellWord (2 ^ 2) = [2, 0] ∧
    pellWord (2 ^ 3) = [1, 1, 1] ∧ pellWord (2 ^ 4) = [1, 0, 2, 0] ∧
    pellWord (2 ^ 5) = [1, 0, 0, 1, 1] := by decide

/-- Canonical Pell representations of `3 ^ i` for `0 ≤ i ≤ 5`. -/
theorem table2_pow_three :
    pellWord (3 ^ 0) = [1] ∧ pellWord (3 ^ 1) = [1, 1] ∧ pellWord (3 ^ 2) = [1, 2, 0] ∧
    pellWord (3 ^ 3) = [2, 0, 1, 1] ∧ pellWord (3 ^ 4) = [1, 0, 0, 2, 0, 1] ∧
    pellWord (3 ^ 5) = [1, 1, 0, 0, 0, 2, 0] := by decide

/-- The prefix `[1, 2]` is not a valid Pell word because it ends in `2`, whereas `[1, 2, 0]` is
the canonical Pell representation of `9`. -/
theorem pell_remark_12_vs_120 :
    ¬ IsValidPellWord [1, 2] ∧ IsCanonicalPellWord [1, 2, 0] ∧ pellWordEval [1, 2, 0] = 9 := by
  refine ⟨fun h ↦ h.1 2 (by simp) rfl, ?_, by decide⟩
  have h9 : pellWord 9 = [1, 2, 0] := by decide
  rw [← h9]; exact isCanonicalPellWord_pellWord 9

/-! ### Part 5: Pell Binet Residual and Silver-Ratio / `√2` Beatty-Shift Identities -/

/-- The Pell shift operation evaluated on the canonical Pell word of `n`. -/
@[expose] def pellSuccShift (n : ℕ) : ℕ := pellWordShiftEval (pellWord n)

/-- Explicit formula for `pellSuccShift`. -/
theorem pellSuccShift_def (n : ℕ) : pellSuccShift n = pellWordShiftEval (pellWord n) := rfl

/-- The Pell Binet conjugate residual
`(pellWordEval w : ℝ) * (1 + Real.sqrt 2) - (pellWordShiftEval w : ℝ)` of a ternary word `w`. -/
noncomputable def pellBinetError (w : List (Fin 3)) : ℝ :=
  (pellWordEval w : ℝ) * (1 + Real.sqrt 2) - (pellWordShiftEval w : ℝ)

/-- Explicit formula for `pellBinetError`. -/
theorem pellBinetError_def (w : List (Fin 3)) :
    pellBinetError w =
      (pellWordEval w : ℝ) * (1 + Real.sqrt 2) - (pellWordShiftEval w : ℝ) := by rfl

@[simp]
theorem pellBinetError_nil : pellBinetError [] = 0 := by simp [pellBinetError]

/-- Appending a digit `a` transforms `pellBinetError w` by the affine contraction
`x ↦ (1 - √2) * x + a * (√2 - 1)`. -/
theorem pellBinetError_append_singleton (w : List (Fin 3)) (a : Fin 3) :
    pellBinetError (w ++ [a]) =
      (1 - Real.sqrt 2) * pellBinetError w + (a.val : ℝ) * (Real.sqrt 2 - 1) := by
  simp only [pellBinetError, pellWordEval_append_singleton, pellWordShiftEval_append_singleton,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc
    ((pellWordShiftEval w : ℝ) + (a.val : ℝ)) * (1 + Real.sqrt 2) -
        ((pellWordEval w : ℝ) + 2 * (pellWordShiftEval w : ℝ) + 2 * (a.val : ℝ))
      = (1 - Real.sqrt 2) *
          ((pellWordEval w : ℝ) * (1 + Real.sqrt 2) - (pellWordShiftEval w : ℝ)) +
        (a.val : ℝ) * (Real.sqrt 2 - 1) +
        (pellWordEval w : ℝ) * (Real.sqrt 2 * Real.sqrt 2 - 2) := by ring
    _ = (1 - Real.sqrt 2) *
          ((pellWordEval w : ℝ) * (1 + Real.sqrt 2) - (pellWordShiftEval w : ℝ)) +
        (a.val : ℝ) * (Real.sqrt 2 - 1) := by rw [hsq, sub_self, mul_zero, add_zero]

private theorem sqrt_two_bounds : (141 : ℝ) / 100 < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 142 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem pellBinetError_chain_bounds {w : List (Fin 3)}
    (hchain : w.IsChain (fun a b ↦ a = 2 → b = 0)) :
    ((∀ a ∈ w.getLast?, a ≠ 2) →
        1 - Real.sqrt 2 < pellBinetError w ∧ pellBinetError w < 2 - Real.sqrt 2) ∧
      ((2 ∈ w.getLast?) →
        2 - Real.sqrt 2 < pellBinetError w ∧ pellBinetError w < 1) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hs := sqrt_two_bounds
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
    rw [pellBinetError_nil]; constructor <;> linarith
  | append_singleton u a ih =>
    have hu_chain : u.IsChain (fun x y ↦ x = 2 → y = 0) := (List.isChain_append.mp hchain).1
    have hlink : ∀ x ∈ u.getLast?, x = 2 → a = 0 :=
      fun x hx ↦ (List.isChain_append.mp hchain).2.2 x hx a (by simp)
    rcases ih hu_chain with ⟨ih_not2, ih_2⟩
    have hs := sqrt_two_bounds
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hnot2 (ha0 : a ≠ 0) : ∀ x ∈ u.getLast?, x ≠ 2 := fun x hx hx2 ↦ ha0 (hlink x hx hx2)
    fin_cases a
    · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
      have hu_bounds : 1 - Real.sqrt 2 < pellBinetError u ∧ pellBinetError u < 1 := by
        cases hlast : u.getLast? with
        | none => have := ih_not2 (by simp [hlast]); constructor <;> linarith
        | some x =>
          by_cases hx2 : x = 2
          · subst hx2; have := ih_2 (by simp [hlast]); constructor <;> linarith
          · have := ih_not2 (by simp [hlast, hx2]); constructor <;> linarith
      rw [pellBinetError_append_singleton]; simp only [Nat.cast_zero, zero_mul, add_zero]
      constructor <;> nlinarith [hu_bounds.1, hu_bounds.2, hs.1, hs.2, hsq]
    · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
      have hu_bounds := ih_not2 (hnot2 (by decide))
      rw [pellBinetError_append_singleton]; simp only [Nat.cast_one, one_mul]
      constructor <;> nlinarith [hu_bounds.1, hu_bounds.2, hs.1, hs.2, hsq]
    · refine ⟨fun h ↦ (h 2 (by simp) rfl).elim, fun _ ↦ ?_⟩
      have hu_bounds := ih_not2 (hnot2 (by decide))
      rw [pellBinetError_append_singleton]
      change 2 - Real.sqrt 2 <
          (1 - Real.sqrt 2) * pellBinetError u + 2 * (Real.sqrt 2 - 1) ∧
        (1 - Real.sqrt 2) * pellBinetError u + 2 * (Real.sqrt 2 - 1) < 1
      constructor <;> nlinarith [hu_bounds.1, hu_bounds.2, hs.1, hs.2, hsq]

/-- For every valid Pell word `w`, its Binet residual lies strictly in `(1 - √2, 2 - √2)`. -/
theorem pellBinetError_bounds_of_isValidPellWord {w : List (Fin 3)} (hw : IsValidPellWord w) :
    1 - Real.sqrt 2 < pellBinetError w ∧ pellBinetError w < 2 - Real.sqrt 2 :=
  (pellBinetError_chain_bounds hw.2).1 hw.1

/-- For every `n ≥ 1`, the silver-ratio Beatty value `⌊n * (1 + √2)⌋₊` equals
`pellSuccShift (n - 1) + 2`. -/
theorem natFloor_mul_one_add_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) * (1 + Real.sqrt 2)⌋₊ = pellSuccShift (n - 1) + 2 := by
  have hb := pellBinetError_bounds_of_isValidPellWord (isValidPellWord_pellWord (n - 1))
  rw [pellBinetError_def, pellWordEval_pellWord] at hb
  change 1 - Real.sqrt 2 <
      ((n - 1 : ℕ) : ℝ) * (1 + Real.sqrt 2) - (pellSuccShift (n - 1) : ℝ) ∧
    ((n - 1 : ℕ) : ℝ) * (1 + Real.sqrt 2) - (pellSuccShift (n - 1) : ℝ) < 2 - Real.sqrt 2 at hb
  rw [Nat.cast_sub hn, Nat.cast_one] at hb
  rw [Nat.floor_eq_iff (by positivity)]
  push_cast
  constructor <;> linarith

/-- The Beatty synchronization identity for `√2`: for all `n ≥ 1`,
`⌊n * √2⌋₊ + n = pellSuccShift (n - 1) + 2`. -/
theorem natFloor_mul_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) * Real.sqrt 2⌋₊ + n = pellSuccShift (n - 1) + 2 := by
  have h1 := natFloor_mul_one_add_sqrt_two hn
  have hmul : (n : ℝ) * (1 + Real.sqrt 2) = (n : ℝ) * Real.sqrt 2 + (n : ℝ) := by ring
  rw [hmul, Nat.floor_add_natCast (by positivity)] at h1
  exact h1

/-! ### Part 6: The 6-State Pell Automaton `SD2` for `√2` in Base 2 -/

/-- Transition function for the 6-state Pell DFAO `sd2DFAO` computing the `n`-th binary digit
after the binary point of `√2` on input `pellWord (2 ^ n)`. -/
@[expose] def sd2Step (q : Fin 6) (a : Fin 3) : Option (Fin 6) :=
  match q.val, a.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 0, 2 => some 2
  | 1, 0 => some 3 | 1, 1 => some 1 | 1, 2 => some 2
  | 2, 0 => some 4
  | 3, 0 => some 1 | 3, 1 => some 1 | 3, 2 => some 2
  | 4, 0 => some 1 | 4, 1 => some 5 | 4, 2 => some 2
  | 5, 0 => some 4 | 5, 1 => some 1 | 5, 2 => some 2
  | _, _ => none

/-- Partial output function for `sd2DFAO`; state `2` has no output (`none`) because words ending
at state `2` end in the digit `2` and are not valid Pell representations. -/
@[expose] def sd2Output (q : Fin 6) : Option (Fin 2) :=
  match q.val with
  | 0 | 1 => some 0
  | 3 | 4 | 5 => some 1
  | _ => none

/-- The 6-state partial DFAO `SD2` computing the `n`-th bit after the binary point of `√2` on
input `pellWord (2 ^ n)`. -/
@[expose] def sd2DFAO : PartialDFAO (Fin 3) (Fin 6) (Fin 2) where
  step := sd2Step
  start := 0
  output := sd2Output

/-- The invalid Pell prefix `[1, 2]` reaches the outputless state `2`, whereas its valid Pell
extension `[1, 2, 0]` reaches state `4` and outputs `1`. -/
theorem sd2DFAO_state2_remark :
    sd2DFAO.eval [1, 2] = some 2 ∧ sd2DFAO.compute [1, 2] = none ∧
      sd2DFAO.eval [1, 2, 0] = some 4 ∧ sd2DFAO.compute [1, 2, 0] = some 1 := by decide

/-- Concrete check of `sd2DFAO` on `pellWord (2 ^ i)` for `0 ≤ i ≤ 5`, yielding the first six
fractional binary digits `[0, 1, 1, 0, 1, 0]` of `√2`. -/
theorem sd2DFAO_table2_pow_two :
    (List.range 6).map (fun i ↦ sd2DFAO.compute (pellWord (2 ^ i))) =
      [some 0, some 1, some 1, some 0, some 1, some 0] := by decide

/-- The start state of `sd2DFAO` has a self-loop on `0`. -/
theorem sd2DFAO_hasLeadingZeroLoop : sd2DFAO.HasLeadingZeroLoop 0 := by decide

/-! ### Part 7: Universal Correctness of `sd2DFAO` via Exact `ℚ(√2)` Interval Invariants -/

private def sd2Lower : Fin 6 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (0, 0) | 2 => (1, 0) | 3 => (1, -1) | 4 => (-1, 0) | 5 => (1, 0)

private def sd2Upper : Fin 6 → ℤ × ℤ
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 0) | 4 => (1, -1) | 5 => (3, -1)

private noncomputable def quadVal2 (p : ℤ × ℤ) : ℝ :=
  ((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2) / 2

private def sd2Aff (p : ℤ × ℤ) (a : Fin 3) : ℤ × ℤ :=
  (p.1 - 2 * p.2 - 2 * (a.val : ℤ), p.2 - p.1 + 2 * (a.val : ℤ))

private theorem quadVal2_sd2Aff (p : ℤ × ℤ) (a : Fin 3) :
    quadVal2 (sd2Aff p a) =
      (1 - Real.sqrt 2) * quadVal2 p + (a.val : ℝ) * (Real.sqrt 2 - 1) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [quadVal2, sd2Aff, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  calc
    ((p.1 : ℝ) - 2 * (p.2 : ℝ) - 2 * (a.val : ℝ) +
        ((p.2 : ℝ) - (p.1 : ℝ) + 2 * (a.val : ℝ)) * Real.sqrt 2) / 2
      = (1 - Real.sqrt 2) * (((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2) / 2) +
          (a.val : ℝ) * (Real.sqrt 2 - 1) +
          (p.2 : ℝ) * (Real.sqrt 2 * Real.sqrt 2 - 2) / 2 := by ring
    _ = (1 - Real.sqrt 2) * (((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2) / 2) +
          (a.val : ℝ) * (Real.sqrt 2 - 1) := by rw [hsq]; ring

private theorem quadVal2_le_of_quadLeZ {p₁ p₂ : ℤ × ℤ}
    (h : quadLeZ 2 p₁.1 p₁.2 p₂.1 p₂.2 = true) : quadVal2 p₁ ≤ quadVal2 p₂ := by
  have hle := quadLeZ_sound h
  simp only [quadVal2, Nat.cast_ofNat] at hle ⊢; linarith

private def sd2TransCheck : Bool :=
  (List.finRange 6).all fun q ↦
    (List.finRange 3).all fun a ↦
      if q == 2 && a != 0 then true
      else match sd2Step q a with
        | none => false
        | some q' =>
          (q' == 2) == (a == 2) &&
          quadLeZ 2 (sd2Lower q').1 (sd2Lower q').2
            (sd2Aff (sd2Upper q) a).1 (sd2Aff (sd2Upper q) a).2 &&
          quadLeZ 2 (sd2Aff (sd2Lower q) a).1 (sd2Aff (sd2Lower q) a).2
            (sd2Upper q').1 (sd2Upper q').2

private theorem sd2TransCheck_eq_true : sd2TransCheck = true := by decide

private theorem sd2_step_invariant {q : Fin 6} {a : Fin 3} (hvalid : q = 2 → a = 0) :
    ∃ q' : Fin 6, sd2Step q a = some q' ∧ (q' = 2 ↔ a = 2) ∧
      quadVal2 (sd2Lower q') ≤ quadVal2 (sd2Aff (sd2Upper q) a) ∧
      quadVal2 (sd2Aff (sd2Lower q) a) ≤ quadVal2 (sd2Upper q') := by
  have hall := List.all_eq_true.mp sd2TransCheck_eq_true q (List.mem_finRange q)
  have hstep := List.all_eq_true.mp hall a (List.mem_finRange a)
  have hcond : (q == 2 && a != 0) = false := by
    cases hq : (q == 2)
    · rfl
    · have ha0 : a = 0 := hvalid (beq_iff_eq.mp hq); simp [ha0]
  rw [hcond] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
  cases hs : sd2Step q a with
  | none => rw [hs] at hstep; simp at hstep
  | some q' =>
    rw [hs] at hstep; simp only [Bool.and_eq_true, beq_iff_eq] at hstep
    rcases hstep with ⟨⟨hq2, hlo⟩, hhi⟩
    refine ⟨q', rfl, ?_, quadVal2_le_of_quadLeZ hlo, quadVal2_le_of_quadLeZ hhi⟩
    exact ⟨fun h ↦ by simpa [h] using hq2.symm, fun h ↦ by simpa [h] using hq2⟩

private theorem sd2DFAO_eval_invariant {w : List (Fin 3)}
    (hchain : w.IsChain (fun a b ↦ a = 2 → b = 0)) :
    ∃ q : Fin 6, sd2DFAO.eval w = some q ∧ (q = 2 ↔ w.getLast? = some 2) ∧
      quadVal2 (sd2Lower q) ≤ pellBinetError w ∧ pellBinetError w ≤ quadVal2 (sd2Upper q) := by
  induction w using List.reverseRecOn with
  | nil => refine ⟨0, rfl, by simp, ?_, ?_⟩ <;> simp [quadVal2, sd2Lower, sd2Upper]
  | append_singleton u a ih =>
    have hu_chain : u.IsChain (fun x y ↦ x = 2 → y = 0) := (List.isChain_append.mp hchain).1
    have hlink : ∀ x ∈ u.getLast?, x = 2 → a = 0 :=
      fun x hx ↦ (List.isChain_append.mp hchain).2.2 x hx a (by simp)
    rcases ih hu_chain with ⟨q, hq_eval, hq2_iff, hlo, hhi⟩
    have hvalid : q = 2 → a = 0 := fun hq2 ↦ hlink 2 (by simp [hq2_iff.mp hq2]) rfl
    rcases sd2_step_invariant hvalid with ⟨q', hstep, hq'2, hlo', hhi'⟩
    have hneg : 1 - Real.sqrt 2 ≤ 0 := by have := sqrt_two_bounds; linarith
    have heval' : sd2DFAO.eval (u ++ [a]) = some q' := by
      rw [PartialDFAO.eval_append_singleton, hq_eval]; exact hstep
    refine ⟨q', heval', by simp [hq'2], ?_, ?_⟩
    · rw [pellBinetError_append_singleton]
      have h1 := mul_le_mul_of_nonpos_left hhi hneg
      have h2 := quadVal2_sd2Aff (sd2Upper q) a; linarith
    · rw [pellBinetError_append_singleton]
      have h1 := mul_le_mul_of_nonpos_left hlo hneg
      have h2 := quadVal2_sd2Aff (sd2Lower q) a; linarith

private def sd2OutCheck : Bool :=
  (List.finRange 6).all fun q ↦
    if q == 2 then true
    else match sd2Output q with
      | none => false
      | some d =>
        let lo := sd2Lower q; let hi := sd2Upper q; let dZ : ℤ := (d.val : ℤ)
        (quadLeZ 2 dZ 0 lo.1 lo.2 && quadLeZ 2 hi.1 hi.2 (dZ + 1) 0) ||
        (quadLeZ 2 (dZ - 2) 0 lo.1 lo.2 && quadLeZ 2 hi.1 hi.2 (dZ - 1) 0)

private theorem sd2OutCheck_eq_true : sd2OutCheck = true := by decide

private theorem sd2_output_bounds {q : Fin 6} (hq2 : q ≠ 2) :
    ∃ d : Fin 2, sd2Output q = some d ∧
      (((d.val : ℝ) / 2 ≤ quadVal2 (sd2Lower q) ∧
          quadVal2 (sd2Upper q) ≤ ((d.val + 1 : ℕ) : ℝ) / 2) ∨
        ((d.val : ℝ) / 2 - 1 ≤ quadVal2 (sd2Lower q) ∧
          quadVal2 (sd2Upper q) ≤ ((d.val + 1 : ℕ) : ℝ) / 2 - 1)) := by
  have hchk := List.all_eq_true.mp sd2OutCheck_eq_true q (List.mem_finRange q)
  rw [beq_false_of_ne hq2] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  cases ho : sd2Output q with
  | none => rw [ho] at hchk; simp at hchk
  | some d =>
    rw [ho] at hchk; refine ⟨d, rfl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; have h1' := quadLeZ_sound h1; have h2' := quadLeZ_sound h2
      simp only [quadVal2, Nat.cast_ofNat, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero,
        Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one] at h1' h2' ⊢
      exact ⟨by linarith, by linarith⟩
    · right; have h1' := quadLeZ_sound h1; have h2' := quadLeZ_sound h2
      simp only [quadVal2, Nat.cast_ofNat, Int.cast_sub, Int.cast_natCast, Int.cast_zero,
        zero_mul, add_zero, Int.cast_ofNat, Int.cast_one, Nat.cast_add, Nat.cast_one] at h1' h2' ⊢
      exact ⟨by linarith, by linarith⟩

private theorem all_zero_of_pellWordEval_eq_zero {w : List (Fin 3)} (h : pellWordEval w = 0) :
    w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    rw [pellWordEval_cons] at h
    have hp : 0 < Nat.pell (u.length + 1) := pell_pos (by omega)
    have ha0 : a.val = 0 := by nlinarith
    have ha : a = 0 := Fin.ext ha0
    rw [ha, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) (ih (by omega))

private theorem irrational_natCast_mul_one_add_sqrt_two {m : ℕ} (hm : 0 < m) :
    Irrational ((m : ℝ) * (1 + Real.sqrt 2)) := by
  have h1 : Irrational ((1 : ℚ) + Real.sqrt 2) := irrational_sqrt_two.ratCast_add 1
  have h2 : Irrational ((m : ℚ) * ((1 : ℚ) + Real.sqrt 2)) :=
    h1.ratCast_mul (show (m : ℚ) ≠ 0 by positivity)
  simpa [Rat.cast_natCast, Rat.cast_one] using h2

private theorem sd2DFAO_compute_of_isValidPellWord_aux {w : List (Fin 3)}
    (hw : IsValidPellWord w) :
    ∃ d : Fin 2, sd2DFAO.compute w = some d ∧
      ⌊2 * (pellWordEval w : ℝ) * (1 + Real.sqrt 2)⌋ -
          2 * ⌊(pellWordEval w : ℝ) * (1 + Real.sqrt 2)⌋ = (d.val : ℤ) := by
  by_cases hm0 : pellWordEval w = 0
  · have hrep := all_zero_of_pellWordEval_eq_zero hm0
    have heval : sd2DFAO.eval w = some 0 := by
      rw [hrep]
      simpa [sd2DFAO] using
        sd2DFAO.eval_replicate_zero_append sd2DFAO_hasLeadingZeroLoop w.length []
    refine ⟨0, ?_, by simp [hm0]⟩
    change (sd2DFAO.eval w).bind sd2DFAO.output = some 0; rw [heval]; rfl
  · rcases sd2DFAO_eval_invariant hw.2 with ⟨q, hq_eval, hq2_iff, hlo, hhi⟩
    have hq2 : q ≠ 2 := fun h ↦ hw.1 2 (by simp [hq2_iff.mp h]) rfl
    rcases sd2_output_bounds hq2 with ⟨d, hd_out, hbranch⟩
    have hcomp : sd2DFAO.compute w = some d := by
      change (sd2DFAO.eval w).bind sd2DFAO.output = some d; rw [hq_eval]; exact hd_out
    refine ⟨d, hcomp, ?_⟩
    have hirr := irrational_natCast_mul_one_add_sqrt_two (Nat.pos_of_ne_zero hm0)
    rw [pellBinetError_def] at hlo hhi
    have hcase :
        (((d.val : ℝ) / (2 : ℕ) ≤
            (pellWordEval w : ℝ) * (1 + Real.sqrt 2) - ((pellWordShiftEval w : ℤ) : ℝ) ∧
          (pellWordEval w : ℝ) * (1 + Real.sqrt 2) - ((pellWordShiftEval w : ℤ) : ℝ) ≤
            ((d.val + 1 : ℕ) : ℝ) / (2 : ℕ)) ∨
        ((d.val : ℝ) / (2 : ℕ) - 1 ≤
            (pellWordEval w : ℝ) * (1 + Real.sqrt 2) - ((pellWordShiftEval w : ℤ) : ℝ) ∧
          (pellWordEval w : ℝ) * (1 + Real.sqrt 2) - ((pellWordShiftEval w : ℤ) : ℝ) ≤
            ((d.val + 1 : ℕ) : ℝ) / (2 : ℕ) - 1)) := by
      simp only [Nat.cast_ofNat, Int.cast_natCast]
      rcases hbranch with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · exact Or.inl ⟨le_trans hb1 hlo, le_trans hhi hb2⟩
      · exact Or.inr ⟨le_trans hb1 hlo, le_trans hhi hb2⟩
    have hZ := intFloor_mul_sub_mul_floor_eq_of_irrational hirr (n := (pellWordShiftEval w : ℤ))
      (b := 2) (d := d.val) (by omega) d.isLt hcase
    simpa [mul_assoc] using hZ

/-- Universal correctness of `sd2DFAO` on every valid Pell word `w`: `sd2DFAO.compute w` outputs
the exact binary digit `⌊2 * [w]_P * √2⌋₊ - 2 * ⌊[w]_P * √2⌋₊`. -/
theorem sd2DFAO_compute_of_isValidPellWord {w : List (Fin 3)} (hw : IsValidPellWord w) :
    ∃ d : Fin 2, sd2DFAO.compute w = some d ∧
      (d.val : ℕ) =
        ⌊2 * (pellWordEval w : ℝ) * Real.sqrt 2⌋₊ - 2 * ⌊(pellWordEval w : ℝ) * Real.sqrt 2⌋₊ := by
  rcases sd2DFAO_compute_of_isValidPellWord_aux hw with ⟨d, hcomp, hZ⟩
  refine ⟨d, hcomp, ?_⟩
  have h1 : 2 * (pellWordEval w : ℝ) * (1 + Real.sqrt 2) =
      2 * (pellWordEval w : ℝ) * Real.sqrt 2 + ((2 * pellWordEval w : ℕ) : ℝ) := by
    push_cast; ring
  have h2 : (pellWordEval w : ℝ) * (1 + Real.sqrt 2) =
      (pellWordEval w : ℝ) * Real.sqrt 2 + ((pellWordEval w : ℕ) : ℝ) := by ring
  rw [h1, h2, Int.floor_add_natCast, Int.floor_add_natCast] at hZ
  have hf1 : ⌊2 * (pellWordEval w : ℝ) * Real.sqrt 2⌋ =
      (⌊2 * (pellWordEval w : ℝ) * Real.sqrt 2⌋₊ : ℤ) :=
    (Int.natCast_floor_eq_floor (by positivity)).symm
  have hf2 : ⌊(pellWordEval w : ℝ) * Real.sqrt 2⌋ =
      (⌊(pellWordEval w : ℝ) * Real.sqrt 2⌋₊ : ℤ) :=
    (Int.natCast_floor_eq_floor (by positivity)).symm
  rw [hf1, hf2] at hZ; push_cast at hZ; omega

private theorem sd2DFAO_compute_pellWord_two_pow_aux (n : ℕ) :
    ∃ d : Fin 2, sd2DFAO.compute (pellWord (2 ^ n)) = some d ∧
      baseBDigit 2 (Real.sqrt 2) n = d.val := by
  rcases sd2DFAO_compute_of_isValidPellWord_aux (isValidPellWord_pellWord (2 ^ n)) with
    ⟨d, hcomp, hZ⟩
  rw [pellWordEval_pellWord] at hZ
  have h1 : 2 * ((2 ^ n : ℕ) : ℝ) * (1 + Real.sqrt 2) =
      (2 : ℝ) ^ (n + 1) * Real.sqrt 2 + ((2 * 2 ^ n : ℕ) : ℝ) := by push_cast; ring
  have h2 : ((2 ^ n : ℕ) : ℝ) * (1 + Real.sqrt 2) =
      (2 : ℝ) ^ n * Real.sqrt 2 + ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2, Int.floor_add_natCast, Int.floor_add_natCast] at hZ
  have hbd : baseBDigitInt 2 (Real.sqrt 2) n = (d.val : ℤ) := by
    rw [baseBDigitInt_def]; push_cast at hZ ⊢; omega
  exact ⟨d, hcomp, by rw [baseBDigit_def, hbd, Int.toNat_natCast]⟩

/-- Every base-`2` fractional digit of `√2` is strictly less than `2`. -/
theorem baseBDigit_sqrt_two_lt_two (n : ℕ) : baseBDigit 2 (Real.sqrt 2) n < 2 := by
  rcases sd2DFAO_compute_pellWord_two_pow_aux n with ⟨d, _, hd⟩
  rw [hd]; exact d.isLt

/-- Universal correctness of `sd2DFAO` on all powers of `2`: for every `n : ℕ`, running `sd2DFAO`
on `pellWord (2 ^ n)` outputs the `n`-th binary digit to the right of the binary point of `√2`. -/
theorem sd2DFAO_computes_sqrt_two_base2 (n : ℕ) :
    sd2DFAO.compute (pellWord (2 ^ n)) =
      some ⟨baseBDigit 2 (Real.sqrt 2) n, baseBDigit_sqrt_two_lt_two n⟩ := by
  rcases sd2DFAO_compute_pellWord_two_pow_aux n with ⟨d, hcomp, hd⟩
  rw [hcomp]; congr 1; exact Fin.ext hd.symm

/-- `Option.map Fin.val` form of `sd2DFAO_computes_sqrt_two_base2`. -/
theorem sd2DFAO_compute_pellWord_two_pow_map_val (n : ℕ) :
    Option.map Fin.val (sd2DFAO.compute (pellWord (2 ^ n))) =
      some (baseBDigit 2 (Real.sqrt 2) n) := by
  rw [sd2DFAO_computes_sqrt_two_base2 n]; rfl

/-! ### Part 8: Myhill–Nerode State Minimality of `sd2DFAO` -/

private def sd2ReachWord : Fin 6 → List (Fin 3)
  | 0 => [] | 1 => [1] | 2 => [2] | 3 => [1, 0] | 4 => [2, 0] | 5 => [2, 0, 1]

private def sd2LiveSuffix : Fin 6 → List (Fin 3)
  | 2 => [0] | _ => []

private def sd2DistSuffixes : List (List (Fin 3)) := [[], [0], [1]]

/-- `sd2DFAO` is Myhill–Nerode minimal: every state is reachable, every state is live, and every
pair of distinct states is distinguished by a suffix in `{[], [0], [1]}`. -/
theorem sd2DFAO_isMinimal : sd2DFAO.IsMinimal := by
  refine ⟨?_, ?_, ?_⟩
  · intro q; refine ⟨sd2ReachWord q, ?_⟩; fin_cases q <;> decide
  · intro q; refine ⟨sd2LiveSuffix q, ?_⟩; fin_cases q <;> decide
  · intro q₁ q₂ hne
    have hex : ∃ u ∈ sd2DistSuffixes,
        (sd2DFAO.evalFrom (some q₁) u).bind sd2DFAO.output ≠
          (sd2DFAO.evalFrom (some q₂) u).bind sd2DFAO.output := by
      revert q₁ q₂ hne; decide
    rcases hex with ⟨u, _, hu⟩; exact ⟨u, hu⟩

/-- Any partial DFAO computing the exact same partial function `List (Fin 3) → Option (Fin 2)` as
`sd2DFAO` has at least `6` states. -/
theorem sd2DFAO_card_le {τ : Type*} [Fintype τ] (N : PartialDFAO (Fin 3) τ (Fin 2))
    (heq : ∀ w, N.compute w = sd2DFAO.compute w) :
    6 ≤ Fintype.card τ := by
  simpa using PartialDFAO.card_le_of_isMinimal sd2DFAO sd2DFAO_isMinimal N heq

end Papers.arxiv_2405_02727
