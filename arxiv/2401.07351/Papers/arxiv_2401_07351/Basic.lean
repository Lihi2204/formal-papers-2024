module

/- Source paper attribution (adapted work):
   Adapted from: Donald L. Kreher and Douglas R. Stinson,
   "On min-base palindromic representations of powers of 2", arXiv:2401.07351 (2024-01-14),
   https://arxiv.org/abs/2401.07351. Copyright (c) 2024 Donald L. Kreher and Douglas R. Stinson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import PaperLib.NumberTheory.Diophantine.PalindromicDigits.BinomialForm

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Introduction: Palindromic Bases, Table 1, K. Brown's Theorem, and Binomial Form

Formalization of Section 1 (Introduction) of Donald L. Kreher and Douglas R. Stinson,
*On min-base palindromic representations of powers of 2* (`arXiv:2401.07351`, 2024-01-14),
under standard Lean axioms.

This module introduces a fast tail-recursive base-`b` palindrome check (`isPalBoolFast`) and
consecutive-base search loop (`noPalLoop`) reusable by subsequent sections, proves their soundness
for ruling out palindromic representations and certifying `PaperLib.Nat.minPalindromicBase`, and
formalizes the Section 1 base-representation examples, the full 99-entry Table 1 evaluation for
`1 ≤ N ≤ 99` alongside `PaperLib.Nat.minPalindromicBase 100 = 3`, Theorem 1.1 (K. Brown's theorem)
and the prime witness `N = 13`, Lemma 1.2 (`\label{binom}`), and Corollary 1.3 with its
missing-hypothesis counterexample.

## Main declarations

- `Papers.arxiv_2401_07351.topDigit`, `Papers.arxiv_2401_07351.topDigit_def`,
  `Papers.arxiv_2401_07351.digitsAcc`, `Papers.arxiv_2401_07351.digitsAcc_def`,
  `Papers.arxiv_2401_07351.isPalBoolFast`, `Papers.arxiv_2401_07351.isPalBoolFast_def`,
  `Papers.arxiv_2401_07351.noPalLoop`, `Papers.arxiv_2401_07351.noPalLoop_def`,
  `Papers.arxiv_2401_07351.noPalLoop_zero`, `Papers.arxiv_2401_07351.noPalLoop_succ`,
  `Papers.arxiv_2401_07351.noPalLoop_add`,
  `Papers.arxiv_2401_07351.isPalindromicInBase_iff_isPalBoolFast`,
  `Papers.arxiv_2401_07351.isPalindromicInBase_of_isPalBoolFast_true`,
  `Papers.arxiv_2401_07351.not_isPalindromicInBase_of_isPalBoolFast_false`,
  `Papers.arxiv_2401_07351.not_isPalindromicInBase_of_noPalLoop`,
  `Papers.arxiv_2401_07351.minPalindromicBase_eq_of_noPalLoop`: fast bounded palindrome checker and
  `PaperLib.Nat.minPalindromicBase` certification API.
- `Papers.arxiv_2401_07351.example_2023_digits`,
  `Papers.arxiv_2401_07351.example_2023_pal_multiple`,
  `Papers.arxiv_2401_07351.remark_exists_palindromic`,
  `Papers.arxiv_2401_07351.remark_sub_one_digits`:
  Section 1 digit, multiple-representation, and existence examples.
- `Papers.arxiv_2401_07351.table1Expected`, `Papers.arxiv_2401_07351.table1Expected_def`,
  `Papers.arxiv_2401_07351.table1_exact`,
  `Papers.arxiv_2401_07351.minPalindromicBase_hundred`: exact verification of Table 1
  (`1 ≤ N ≤ 99`) and the omitted endpoint `N = 100`.
- `Papers.arxiv_2401_07351.kBrown_theorem`, `Papers.arxiv_2401_07351.remark_prime_13`,
  `Papers.arxiv_2401_07351.proof_step_nine_erratum_witness`: Theorem 1.1 (K. Brown), prime witness
  `13`, and witness to the `a = 3, N = 9` proof-step discrepancy.
- `Papers.arxiv_2401_07351.lemma_binom`, `Papers.arxiv_2401_07351.corollary_binom_two_pow`,
  `Papers.arxiv_2401_07351.corollary_binom_counterexample`: Lemma 1.2 binomial-form criterion,
  Corollary 1.3 binary-power specialization with `b = 2 ^ x - 1`, and counterexample showing
  `b = 2 ^ x - 1` cannot be omitted from the corollary hypotheses.

## Source correspondence

- `main.tex`, Section 1 (lines 71–275):
  - Base representations of `2023` (lines 85–86, 106, equation `(1)` at lines 225–230):
    `example_2023_digits`, `example_2023_pal_multiple`.
  - Universal palindromic representation `(1, 1)_{N-1}` (lines 141–142):
    `remark_exists_palindromic`, `remark_sub_one_digits`.
  - Table 1 (`\label{b(N)}`, lines 145 and 149–177, entries for `1 ≤ N ≤ 99`): `table1Expected`,
    `table1Expected_def`, `table1_exact`, `minPalindromicBase_hundred`.
  - Theorem 1.1 (`Theorem [K. Brown]`, lines 181–198) and Remark (`N = 13`, lines 200–203):
    `kBrown_theorem`, `remark_prime_13`, `proof_step_nine_erratum_witness`.
  - Lemma 1.2 (`\label{binom}`, lines 241–253): `lemma_binom`.
  - Corollary 1.3 (lines 254–265): `corollary_binom_two_pow`, `corollary_binom_counterexample`.

## Formalization notes

1. In the proof of Theorem 1.1 (`main.tex`, lines 194–196), it is stated that every square
   `N = a ^ 2 > 4` has the palindromic representation `(1, 2, 1)_{a - 1}`. For the smallest such
   square `N = 9` (`a = 3`), the base is `a - 1 = 2`, so the middle digit `2` is not `< 2`
   (`proof_step_nine_erratum_witness`); nonetheless `PaperLib.Nat.minPalindromicBase 9 = 2` holds
   via `9 = (1, 0, 0, 1)_2`, and the claim `(1, 2, 1)_{a - 1}` is valid for all `a ≥ 4`.
2. In the statement of Corollary 1.3 (`main.tex`, lines 254–256), the base condition
   `b = 2 ^ x - 1` used in the proof (`lines 259–263`) is omitted. Without `b = 2 ^ x - 1`
   (even assuming `1 < b`), the stated hypotheses hold for `n = 2, x = 2, k = 1, r = 0, b = 4`, yet
   `2 ^ 2 = 4` does not have binomial form in base `4` (`corollary_binom_counterexample`). Adding
   `b = 2 ^ x - 1` repairs the statement (`corollary_binom_two_pow`).
3. In Section 1 (`main.tex`, line 145), the text states that Table 1 (`\label{b(N)}`) enumerates
   `b(N)` for all `N ≤ 100`, whereas Table 1 (`lines 149–177`) covers `1 ≤ N ≤ 99`
   (`table1_exact`), omitting `N = 100` (where `PaperLib.Nat.minPalindromicBase 100 = 3`,
   `minPalindromicBase_hundred`).
-/

@[expose] public section

namespace Papers.arxiv_2401_07351

/-! ### Fast Bounded Palindrome-Search Verifier -/

/-- Fuel-bounded computation of the leading (most significant) base-`b` digit of `n`.
When `1 < b`, `0 < n`, and `n < 2 ^ fuel`, returns the last element of `Nat.digits b n`. -/
def topDigit (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < b then n else topDigit b fuel (n / b)

/-- Definitional equality for `topDigit`. -/
theorem topDigit_def (b fuel n : ℕ) :
    topDigit b fuel n =
      match fuel with
      | 0 => 0
      | fuel' + 1 => if n < b then n else topDigit b fuel' (n / b) := by
  cases fuel <;> rfl

/-- Fuel-bounded tail-recursive accumulator computing the reversed base-`b` digits of `n`
prepended to `acc`. When `1 < b` and `n < 2 ^ fuel`, equals `(Nat.digits b n).reverse ++ acc`. -/
def digitsAcc (b : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n == 0 then acc else digitsAcc b fuel (n / b) ((n % b) :: acc)

/-- Definitional equality for `digitsAcc`. -/
theorem digitsAcc_def (b fuel n : ℕ) (acc : List ℕ) :
    digitsAcc b fuel n acc =
      match fuel with
      | 0 => acc
      | fuel' + 1 =>
        if n == 0 then acc else digitsAcc b fuel' (n / b) ((n % b) :: acc) := by
  cases fuel <;> rfl

/-- Fast boolean check for `PaperLib.Nat.IsPalindromicInBase b n` valid for all `n < 2 ^ fuel`. -/
def isPalBoolFast (fuel b n : ℕ) : Bool :=
  !(b ≤ 1 || n == 0 || n % b == 0) &&
    (n % b == topDigit b fuel n) &&
    let d := digitsAcc b fuel n []
    d == d.reverse

/-- Definitional equality for `isPalBoolFast`. -/
theorem isPalBoolFast_def (fuel b n : ℕ) :
    isPalBoolFast fuel b n =
      (!(b ≤ 1 || n == 0 || n % b == 0) &&
        (n % b == topDigit b fuel n) &&
        let d := digitsAcc b fuel n []
        d == d.reverse) :=
  rfl

/-- Checks `!isPalBoolFast fuel c n` for `k` consecutive bases `c = b, b + 1, ..., b + k - 1`. -/
def noPalLoop (fuel n b : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => !isPalBoolFast fuel b n && noPalLoop fuel n (b + 1) k

/-- Definitional equality for `noPalLoop`. -/
theorem noPalLoop_def (fuel n b k : ℕ) :
    noPalLoop fuel n b k =
      match k with
      | 0 => true
      | k' + 1 => !isPalBoolFast fuel b n && noPalLoop fuel n (b + 1) k' := by
  cases k <;> rfl

/-- Base case for `noPalLoop`: an empty range of bases trivially succeeds. -/
@[simp]
theorem noPalLoop_zero (fuel n b : ℕ) : noPalLoop fuel n b 0 = true :=
  rfl

/-- Step recurrence for `noPalLoop` over `k + 1` consecutive bases starting at `b`. -/
theorem noPalLoop_succ (fuel n b k : ℕ) :
    noPalLoop fuel n b (k + 1) = (!isPalBoolFast fuel b n && noPalLoop fuel n (b + 1) k) :=
  rfl

/-- Splitting lemma allowing `noPalLoop` over a large range to be decomposed into smaller chunks. -/
theorem noPalLoop_add (fuel n b k₁ k₂ : ℕ) :
    noPalLoop fuel n b (k₁ + k₂) =
      (noPalLoop fuel n b k₁ && noPalLoop fuel n (b + k₁) k₂) := by
  induction k₁ generalizing b with
  | zero => simp
  | succ k₁ ih =>
    rw [Nat.add_right_comm, noPalLoop_succ, noPalLoop_succ, ih (b + 1), Bool.and_assoc,
      Nat.add_assoc, Nat.add_comm 1 k₁]

private lemma topDigit_eq_getLast {fuel b n : ℕ} (hb : 1 < b) (hn : 0 < n) (hlt : n < 2 ^ fuel) :
    topDigit b fuel n = (Nat.digits b n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne') := by
  induction fuel generalizing n with
  | zero =>
    rw [pow_zero] at hlt
    omega
  | succ fuel ih =>
    rw [topDigit]
    split_ifs with hnb
    · have hdig : Nat.digits b n = [n] := Nat.digits_of_lt b n hn.ne' hnb
      simp [hdig]
    · have hbn : b ≤ n := Nat.le_of_not_lt hnb
      have hdiv_pos : 0 < n / b := Nat.div_pos hbn (by omega)
      have hdiv_le : n / b ≤ n / 2 := Nat.div_le_div_left (by omega) (by omega)
      have hdiv_lt : n / b < 2 ^ fuel := by
        have h2 : n / 2 < 2 ^ fuel := by
          rw [pow_succ'] at hlt
          exact Nat.div_lt_of_lt_mul hlt
        exact lt_of_le_of_lt hdiv_le h2
      have ih' := ih hdiv_pos hdiv_lt
      have hdef : Nat.digits b n = n % b :: Nat.digits b (n / b) := Nat.digits_def' hb hn
      have hne_div : Nat.digits b (n / b) ≠ [] :=
        Nat.digits_ne_nil_iff_ne_zero.mpr hdiv_pos.ne'
      rw [ih']
      simp only [hdef, List.getLast_cons hne_div]

private lemma digitsAcc_eq {fuel b n : ℕ} (hb : 1 < b) (hlt : n < 2 ^ fuel) (acc : List ℕ) :
    digitsAcc b fuel n acc = (Nat.digits b n).reverse ++ acc := by
  induction fuel generalizing n acc with
  | zero =>
    have hn0 : n = 0 := by
      rw [pow_zero] at hlt
      omega
    subst hn0
    simp [digitsAcc]
  | succ fuel ih =>
    rw [digitsAcc]
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hne : (n == 0) = false := beq_false_of_ne hn0
      have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hdiv_le : n / b ≤ n / 2 := Nat.div_le_div_left (by omega) (by omega)
      have hdiv_lt : n / b < 2 ^ fuel := by
        have h2 : n / 2 < 2 ^ fuel := by
          rw [pow_succ'] at hlt
          exact Nat.div_lt_of_lt_mul hlt
        exact lt_of_le_of_lt hdiv_le h2
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih hdiv_lt ((n % b) :: acc)]
      have hdef : Nat.digits b n = n % b :: Nat.digits b (n / b) := Nat.digits_def' hb hpos
      rw [hdef, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Equivalence between `PaperLib.Nat.IsPalindromicInBase b n` and `isPalBoolFast fuel b n = true`
when `n < 2 ^ fuel`. -/
theorem isPalindromicInBase_iff_isPalBoolFast {fuel b n : ℕ} (hn : n < 2 ^ fuel) :
    PaperLib.Nat.IsPalindromicInBase b n ↔ isPalBoolFast fuel b n = true := by
  constructor
  · intro hpal
    have hb : 1 < b := hpal.one_lt_base
    have hpos : 0 < n := hpal.pos
    have hndvd : ¬ b ∣ n := hpal.not_dvd
    have hmod : n % b ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
    have hguard : (!(decide (b ≤ 1) || n == 0 || n % b == 0)) = true := by
      rw [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.or_eq_false_iff]
      exact ⟨⟨decide_eq_false (by omega), beq_false_of_ne hpos.ne'⟩, beq_false_of_ne hmod⟩
    have hne : Nat.digits b n ≠ [] := hpal.digits_ne_nil
    have hhead : (Nat.digits b n).head hne = n % b := by
      have hdef := Nat.digits_def' hb hpos
      simp [hdef]
    have hrev_head : (Nat.digits b n).reverse.head (List.reverse_ne_nil_iff.mpr hne) =
        (Nat.digits b n).getLast hne :=
      List.head_reverse (List.reverse_ne_nil_iff.mpr hne)
    have hrev_eq : (Nat.digits b n).reverse = Nat.digits b n := hpal.palindrome.reverse_eq
    have hhead_eq_last : n % b = (Nat.digits b n).getLast hne := by
      rw [← hhead, ← hrev_head]
      simp [hrev_eq]
    have htop : n % b = topDigit b fuel n := by
      rw [topDigit_eq_getLast hb hpos hn]
      exact hhead_eq_last
    have hacc : digitsAcc b fuel n [] = (Nat.digits b n).reverse := by
      rw [digitsAcc_eq hb hn [], List.append_nil]
    have hpal_acc : (digitsAcc b fuel n [] == (digitsAcc b fuel n []).reverse) = true := by
      rw [hacc, beq_iff_eq, List.reverse_reverse, hrev_eq]
    simp only [isPalBoolFast, hguard, Bool.true_and, beq_iff_eq.mpr htop, hpal_acc]
  · intro hfast
    simp only [isPalBoolFast, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not, beq_iff_eq] at hfast
    have hb : 1 < b := Nat.lt_of_not_ge hfast.1.1.1.1
    have hpos : 0 < n := by
      have hn0 : (n == 0) = false := hfast.1.1.1.2
      exact Nat.pos_of_ne_zero (bne_iff_ne.mp (by simpa using hn0))
    have hrev_acc : digitsAcc b fuel n [] = (digitsAcc b fuel n []).reverse := hfast.2
    have hacc : digitsAcc b fuel n [] = (Nat.digits b n).reverse := by
      rw [digitsAcc_eq hb hn [], List.append_nil]
    rw [hacc, List.reverse_reverse] at hrev_acc
    exact ⟨hb, hpos, List.Palindrome.of_reverse_eq hrev_acc⟩

/-- Soundness of `isPalBoolFast` for certifying palindromic representations when `n < 2 ^ fuel`. -/
theorem isPalindromicInBase_of_isPalBoolFast_true {fuel b n : ℕ} (hn : n < 2 ^ fuel)
    (hfast : isPalBoolFast fuel b n = true) : PaperLib.Nat.IsPalindromicInBase b n :=
  (isPalindromicInBase_iff_isPalBoolFast hn).mpr hfast

/-- Soundness of `isPalBoolFast` for refuting palindromic representations when `n < 2 ^ fuel`. -/
theorem not_isPalindromicInBase_of_isPalBoolFast_false {fuel b n : ℕ} (hn : n < 2 ^ fuel)
    (hfast : isPalBoolFast fuel b n = false) : ¬ PaperLib.Nat.IsPalindromicInBase b n := by
  intro hpal
  have htrue : isPalBoolFast fuel b n = true := (isPalindromicInBase_iff_isPalBoolFast hn).mp hpal
  exact Bool.noConfusion (htrue.symm.trans hfast)

/-- Refutes `PaperLib.Nat.IsPalindromicInBase c N` for every base `c` in `b ≤ c < b + k` certified
by `noPalLoop fuel N b k = true` when `N < 2 ^ fuel`. -/
theorem not_isPalindromicInBase_of_noPalLoop {fuel N b k c : ℕ} (hN : N < 2 ^ fuel)
    (hloop : noPalLoop fuel N b k = true) (hbc : b ≤ c) (hck : c < b + k) :
    ¬ PaperLib.Nat.IsPalindromicInBase c N := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
    rw [noPalLoop_succ, Bool.and_eq_true, Bool.not_eq_true'] at hloop
    rcases eq_or_lt_of_le hbc with rfl | hlt
    · exact not_isPalindromicInBase_of_isPalBoolFast_false hN hloop.1
    · exact ih hloop.2 (by omega) (by omega)

/-- Certifies `PaperLib.Nat.minPalindromicBase N = b` given `PaperLib.Nat.IsPalindromicInBase b N`,
`N < 2 ^ fuel`, and `noPalLoop fuel N 2 (b - 2) = true`. -/
theorem minPalindromicBase_eq_of_noPalLoop {fuel b N : ℕ}
    (hpal : PaperLib.Nat.IsPalindromicInBase b N) (hN : N < 2 ^ fuel)
    (hloop : noPalLoop fuel N 2 (b - 2) = true) :
    PaperLib.Nat.minPalindromicBase N = b := by
  refine (PaperLib.Nat.minPalindromicBase_eq_iff hpal.pos).mpr ⟨hpal, fun c hc ↦ ?_⟩
  by_cases hc2 : c < 2
  · exact fun hcpal ↦ absurd hcpal.one_lt_base (by omega)
  · have hb1 : 1 < b := hpal.one_lt_base
    exact not_isPalindromicInBase_of_noPalLoop hN hloop (by omega) (by omega)

/-! ### Digit, Multiple-Representation, and Existence Examples -/

private lemma digits_eq_of_ofDigits {b N : ℕ} {L : List ℕ} (hb : 1 < b)
    (hdig : ∀ d ∈ L, d < b) (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (hof : Nat.ofDigits b L = N) : Nat.digits b N = L :=
  hof ▸ Nat.digits_ofDigits b hb L hdig hlast

/-- Explicit digit expansions of `2023` in bases `10`, `7`, `16`, and `23`. -/
theorem example_2023_digits :
    Nat.digits 10 2023 = [3, 2, 0, 2] ∧
      Nat.digits 7 2023 = [0, 2, 6, 5] ∧
      Nat.digits 16 2023 = [7, 14, 7] ∧
      Nat.digits 23 2023 = [22, 18, 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact digits_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)
  · exact digits_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)
  · exact digits_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)
  · exact digits_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)

/-- In base `16`, `2023` is a 3-digit palindrome and a 7-multiple representation of `289`. -/
theorem example_2023_pal_multiple :
    PaperLib.Nat.IsPalindromicOfDigitsLen 16 3 2023 ∧
      PaperLib.Nat.IsMultipleRepr 16 7 289 2023 := by
  have hpal : PaperLib.Nat.IsPalindromicOfDigitsLen 16 3 2023 :=
    PaperLib.Nat.three_digit_palindrome_iff.mpr
      ⟨by decide, 7, 14, by decide, by decide, by decide, by decide⟩
  have h289 : Nat.digits 16 289 = [1, 2, 1] :=
    digits_eq_of_ofDigits (by decide) (by decide) (by decide) (by decide)
  have h2023 : Nat.digits 16 2023 = [7, 14, 7] := example_2023_digits.2.2.1
  refine ⟨hpal, PaperLib.Nat.isMultipleRepr_iff_digits.mpr ⟨by decide, by decide, by decide, ?_⟩⟩
  rw [h2023, h289]
  decide

/-- Every positive integer `N` is palindromic in some base `b > 1`. -/
theorem remark_exists_palindromic {N : ℕ} (hN : 0 < N) :
    ∃ b, PaperLib.Nat.IsPalindromicInBase b N :=
  PaperLib.Nat.exists_isPalindromicInBase hN

/-- For every `N ≥ 3`, the base-`(N - 1)` digit representation of `N` is `[1, 1]`. -/
theorem remark_sub_one_digits {N : ℕ} (hN : 3 ≤ N) : Nat.digits (N - 1) N = [1, 1] :=
  PaperLib.Nat.digits_sub_one_self hN

/-! ### Minimum Palindromic Bases for `1 ≤ N ≤ 99` and `N = 100` -/

/-- Expected values of `PaperLib.Nat.minPalindromicBase N` for `1 ≤ N ≤ 99` (and `0` otherwise). -/
def table1Expected (N : ℕ) : ℕ :=
  ([ 0,  2,  3,  2,  3,  2,  5,  2,  3,  2,
     3, 10,  5,  3,  6,  2,  3,  2,  5, 18,
     3,  2, 10,  3,  5,  4,  3,  2,  3,  4,
     9,  2,  7,  2,  4,  6,  5,  6,  4, 12,
     3,  5,  4,  6, 10,  2,  4, 46,  7,  6,
     7,  2,  3, 52,  8,  4,  3,  5, 28,  4,
     9,  6,  5,  2,  7,  2, 10,  5,  3, 22,
     9,  7,  5,  2,  6, 14, 18, 10,  5, 78,
     3,  8,  3,  5, 11,  2,  6, 28,  5,  8,
    14,  3,  6,  2, 46, 18, 11,  8,  5,  2] : List ℕ)[N]?.getD 0

/-- Definitional equality for `table1Expected`. -/
theorem table1Expected_def (N : ℕ) :
    table1Expected N =
      ([ 0,  2,  3,  2,  3,  2,  5,  2,  3,  2,
         3, 10,  5,  3,  6,  2,  3,  2,  5, 18,
         3,  2, 10,  3,  5,  4,  3,  2,  3,  4,
         9,  2,  7,  2,  4,  6,  5,  6,  4, 12,
         3,  5,  4,  6, 10,  2,  4, 46,  7,  6,
         7,  2,  3, 52,  8,  4,  3,  5, 28,  4,
         9,  6,  5,  2,  7,  2, 10,  5,  3, 22,
         9,  7,  5,  2,  6, 14, 18, 10,  5, 78,
         3,  8,  3,  5, 11,  2,  6, 28,  5,  8,
        14,  3,  6,  2, 46, 18, 11,  8,  5,  2] : List ℕ)[N]?.getD 0 :=
  rfl

private def checkTable1Decade (k : ℕ) : Bool :=
  (List.range 10).all fun j ↦
    let N := 10 * k + j
    if N == 0 then true
    else
      let b := table1Expected N
      isPalBoolFast 10 b N && noPalLoop 10 N 2 (b - 2)

private lemma table1_of_checkTable1Decade {k N : ℕ} (hk : k < 10)
    (hcheck : checkTable1Decade k = true)
    (hN0 : 0 < N) (hlo : 10 * k ≤ N) (hhi : N ≤ 10 * k + 9) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N := by
  have hj_lt : N - 10 * k < 10 := by omega
  have hmem : N - 10 * k ∈ List.range 10 := List.mem_range.mpr hj_lt
  have hall := List.all_eq_true.mp hcheck (N - 10 * k) hmem
  have hN_eq : 10 * k + (N - 10 * k) = N := by omega
  have hN_ne : (N == 0) = false := beq_false_of_ne hN0.ne'
  simp only [hN_eq, hN_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hall
  have hlt10 : N < 2 ^ 10 := by omega
  exact minPalindromicBase_eq_of_noPalLoop
    (isPalindromicInBase_of_isPalBoolFast_true hlt10 hall.1) hlt10 hall.2

private lemma table1_decade_0 {N : ℕ} (h1 : 1 ≤ N) (h9 : N ≤ 9) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 0 = true) h1 (by omega) h9

private lemma table1_decade_1 {N : ℕ} (h10 : 10 ≤ N) (h19 : N ≤ 19) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 1 = true)
    (by omega) h10 h19

private lemma table1_decade_2 {N : ℕ} (h20 : 20 ≤ N) (h29 : N ≤ 29) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 2 = true)
    (by omega) h20 h29

private lemma table1_decade_3 {N : ℕ} (h30 : 30 ≤ N) (h39 : N ≤ 39) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 3 = true)
    (by omega) h30 h39

private lemma table1_decade_4 {N : ℕ} (h40 : 40 ≤ N) (h49 : N ≤ 49) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 4 = true)
    (by omega) h40 h49

private lemma table1_decade_5 {N : ℕ} (h50 : 50 ≤ N) (h59 : N ≤ 59) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 5 = true)
    (by omega) h50 h59

private lemma table1_decade_6 {N : ℕ} (h60 : 60 ≤ N) (h69 : N ≤ 69) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 6 = true)
    (by omega) h60 h69

private lemma table1_decade_7 {N : ℕ} (h70 : 70 ≤ N) (h79 : N ≤ 79) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 7 = true)
    (by omega) h70 h79

private lemma table1_decade_8 {N : ℕ} (h80 : 80 ≤ N) (h89 : N ≤ 89) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 8 = true)
    (by omega) h80 h89

private lemma table1_decade_9 {N : ℕ} (h90 : 90 ≤ N) (h99 : N ≤ 99) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N :=
  table1_of_checkTable1Decade (by omega) (by decide : checkTable1Decade 9 = true)
    (by omega) h90 h99

/-- Exact evaluation of `PaperLib.Nat.minPalindromicBase N` for all `1 ≤ N ≤ 99`. -/
theorem table1_exact (N : ℕ) (h1 : 1 ≤ N) (h99 : N ≤ 99) :
    PaperLib.Nat.minPalindromicBase N = table1Expected N := by
  have hlt : N / 10 < 10 := by omega
  interval_cases hdiv : N / 10
  · exact table1_decade_0 h1 (by omega)
  · exact table1_decade_1 (by omega) (by omega)
  · exact table1_decade_2 (by omega) (by omega)
  · exact table1_decade_3 (by omega) (by omega)
  · exact table1_decade_4 (by omega) (by omega)
  · exact table1_decade_5 (by omega) (by omega)
  · exact table1_decade_6 (by omega) (by omega)
  · exact table1_decade_7 (by omega) (by omega)
  · exact table1_decade_8 (by omega) (by omega)
  · exact table1_decade_9 (by omega) h99

/-- `PaperLib.Nat.minPalindromicBase 100 = 3`, since `100 = (1, 0, 2, 0, 1)_3` is palindromic in
base `3` and base `2` fails (`2 ∣ 100`). -/
theorem minPalindromicBase_hundred : PaperLib.Nat.minPalindromicBase 100 = 3 :=
  minPalindromicBase_eq_of_noPalLoop
    (isPalindromicInBase_of_isPalBoolFast_true (fuel := 7) (by decide : 100 < 2 ^ 7)
      (by decide : isPalBoolFast 7 3 100 = true))
    (by decide : 100 < 2 ^ 7) (by decide : noPalLoop 7 100 2 (3 - 2) = true)

/-! ### K. Brown's Theorem and Prime Witness `13` -/

/-- K. Brown's theorem: any positive integer `N` with `PaperLib.Nat.minPalindromicBase N = N - 1`
satisfies `N = 3`, `N = 4`, `N = 6`, or `N > 6` is prime. -/
theorem kBrown_theorem {N : ℕ} (hN : 0 < N) (hb : PaperLib.Nat.minPalindromicBase N = N - 1) :
    N = 3 ∨ N = 4 ∨ N = 6 ∨ (6 < N ∧ N.Prime) :=
  PaperLib.Nat.eq_three_four_six_or_prime_of_minPalindromicBase_eq_sub_one hN hb

/-- Witness showing that not every prime `p` satisfies `PaperLib.Nat.minPalindromicBase p = p - 1`:
`13` is prime and has `PaperLib.Nat.minPalindromicBase 13 = 3 ≠ 12`. -/
theorem remark_prime_13 :
    Nat.Prime 13 ∧ PaperLib.Nat.minPalindromicBase 13 = 3 ∧
      PaperLib.Nat.minPalindromicBase 13 ≠ 12 :=
  ⟨by decide, PaperLib.Nat.minPalindromicBase_thirteen,
    by rw [PaperLib.Nat.minPalindromicBase_thirteen]; decide⟩

/-- Witness showing that `[1, 2, 1]` is not a valid base-`2` digit representation of `9` (the
digit `2` is not `< 2`), even though `PaperLib.Nat.minPalindromicBase 9 = 2`. -/
theorem proof_step_nine_erratum_witness :
    ¬ (Nat.ofDigits 2 [1, 2, 1] = 9 ∧ ∀ d ∈ ([1, 2, 1] : List ℕ), d < 2) := by
  decide

/-! ### Binomial-Form Criterion and Binary-Power Specialization -/

/-- Sufficient numerical criterion for binomial form: if `0 < α`,
`α * k.choose ((k + 1) / 2) < b`, and `N = α * (1 + b) ^ k`, then `N` has binomial form in
base `b` with digit list `(PaperLib.Nat.binomialDigits k).map (α * ·)`. -/
theorem lemma_binom {b α k N : ℕ} (hα : 0 < α) (hlt : α * k.choose ((k + 1) / 2) < b)
    (hN : N = α * (1 + b) ^ k) :
    PaperLib.Nat.IsBinomialFormInBase b N ∧
      Nat.digits b N = (PaperLib.Nat.binomialDigits k).map (α * ·) :=
  PaperLib.Nat.isBinomialFormInBase_of_mul_choose_lt hα hlt hN

/-- Binary-power specialization of the binomial-form criterion: if `n = x * k + r`, `b = 2 ^ x - 1`,
and `2 ^ r * k.choose ((k + 1) / 2) < b`, then `2 ^ n` has binomial form in base `b` with digit
list `(PaperLib.Nat.binomialDigits k).map (2 ^ r * ·)`. -/
theorem corollary_binom_two_pow {n x k r b : ℕ} (hn : n = x * k + r) (hb : b = 2 ^ x - 1)
    (hlt : 2 ^ r * k.choose ((k + 1) / 2) < b) :
    PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) ∧
      Nat.digits b (2 ^ n) = (PaperLib.Nat.binomialDigits k).map (2 ^ r * ·) :=
  PaperLib.Nat.isBinomialFormInBase_two_pow_of_le hn hb hlt

/-- Counterexample showing that without the hypothesis `b = 2 ^ x - 1`, the conditions `1 < b`,
`n = x * k + r`, and `2 ^ r * k.choose ((k + 1) / 2) < b` do not imply
`PaperLib.Nat.IsBinomialFormInBase b (2 ^ n)`. -/
theorem corollary_binom_counterexample :
    ∃ n x k r b : ℕ, 1 < b ∧ n = x * k + r ∧ 2 ^ r * k.choose ((k + 1) / 2) < b ∧
      ¬ PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) :=
  ⟨2, 2, 1, 0, 4, by decide, by decide, by decide,
    by simpa using PaperLib.Nat.not_isBinomialFormInBase_four_four⟩

end Papers.arxiv_2401_07351
