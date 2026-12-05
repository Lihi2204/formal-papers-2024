module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Bispels, Muhammet Boran, Steven J.
   Miller, Eliel Sosis, Daniel Tsai, "$v$-Palindromes: An Analogy to the Palindromes",
   arXiv:2405.05267 (v1), https://arxiv.org/abs/2405.05267v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Palindrome
public import PaperLib.Data.Nat.Repdigit
public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum.Prime

/-!
# Core Definitions for $v$-Palindromes in Arbitrary Bases

This module defines the fundamental objects from Section 1.1 and Section 3.1 of
Bispels, Boran, Miller, Sosis, and Tsai, *$v$-Palindromes: An Analogy to the Palindromes*
(`arXiv:2405.05267v1`):

- Base-$b$ digit reversal $r_b(n)$ (`digitReverse`), together with its basic radix properties,
  behavior on multiples of $b$, involution law when $b \nmid n$, and equivalence with
  `Nat.IsBasePalindrome` for positive integers.
- The additive prime-factorization sum $v(n)$ (`factorizationSum : ArithmeticFunction ℕ`,
  OEIS A338038), together with prime and prime-power evaluations, coprime additivity
  (`ArithmeticFunction.IsAdditive`), and a computable evaluator (`factorizationSumEval`) enabling
  fast kernel-checked `Decidable` instances.
- Base-$b$ $v$-palindromes (`IsVPalindrome` and `vPalindromes b`, $\mathbb{V}_b$), together with
  basic structural properties and the illustrative examples $198 \in \mathbb{V}_{10}$,
  $109 \in \mathbb{V}_{16}$, and $467 \in \mathbb{V}_{276}$ from Section 1.
- Repeated base-$b$ digit concatenation $n(k)_b$ (`repeatConcat`), its repunit and geometric
  formulas, digit-reversal commutation, non-divisibility by $b$, and strict monotonicity in $k$.

## Main declarations

- `Papers.arxiv_2405_05267.digitReverse`, `digitReverse_def`, `digitReverse_zero`,
  `digitReverse_of_lt`, `digitReverse_lt_base_pow_length`, `digits_digitReverse_of_not_dvd`,
  `length_digits_digitReverse_of_not_dvd`, `not_dvd_digitReverse_of_not_dvd`,
  `digitReverse_digitReverse_of_not_dvd`, `digitReverse_mul_base`,
  `digitReverse_eq_self_iff_isBasePalindrome`, `digitReverse_ofDigits`, `lt_of_mul_eq_digitReverse`.
- `Papers.arxiv_2405_05267.primeFactorTerm`, `primeFactorTerm_def`,
  `Papers.arxiv_2405_05267.factorizationSum`, `factorizationSum_def`,
  `factorizationSum_one`, `factorizationSum_prime`,
  `factorizationSum_prime_pow`, `factorizationSum_mul_of_coprime`,
  `factorizationSum_isAdditive`, `factorizationSumEval`, `factorizationSumEval_eq`.
- `Papers.arxiv_2405_05267.IsVPalindrome`, `isVPalindrome_def`, `isVPalindrome_iff`,
  `Papers.arxiv_2405_05267.vPalindromes`, `mem_vPalindromes_iff`,
  `instDecidableIsVPalindrome`, `isVPalindrome_section_one_examples`.
- `Papers.arxiv_2405_05267.repeatConcat`, `repeatConcat_def`, `repeatConcat_zero_count`,
  `repeatConcat_one_count`, `repeatConcat_eq_mul_repunit`, `repeatConcat_eq_mul_pow_sub_one_div`,
  `digits_repeatConcat`, `not_dvd_repeatConcat`, `digitReverse_repeatConcat`,
  `repeatConcat_ne_digitReverse`, `repeatConcat_lt_repeatConcat`, `strictMono_repeatConcat`.

## Source correspondence

- `main.tex` (`arXiv:2405.05267v1`):
  - Section 1: `isVPalindrome_section_one_examples`.
  - Section 1.1 (`\label{sub:defn}`, Definition 1, Definition 2, Definition 3):
    `digitReverse`, `factorizationSum`, `IsVPalindrome`, `vPalindromes`,
    `digitReverse_eq_self_iff_isBasePalindrome`, `isVPalindrome_section_one_examples`.
  - Section 3.1: `repeatConcat`, `repeatConcat_eq_mul_repunit`,
    `repeatConcat_eq_mul_pow_sub_one_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05267

open Finset Nat

/-! ### Base-`b` Digit Reversal -/

/-- Base-`b` digit reversal $r_b(n)$, formed by reversing the canonical little-endian base-`b`
digit expansion `Nat.digits b n` and evaluating via `Nat.ofDigits b`. -/
def digitReverse (b n : ℕ) : ℕ :=
  Nat.ofDigits b (Nat.digits b n).reverse

/-- Definitional expansion of `digitReverse`. -/
theorem digitReverse_def (b n : ℕ) :
    digitReverse b n = Nat.ofDigits b (Nat.digits b n).reverse :=
  rfl

/-- Digit reversal of `0` in any base `b` is `0`. -/
@[simp, grind =]
theorem digitReverse_zero (b : ℕ) : digitReverse b 0 = 0 := by
  simp [digitReverse_def]

/-- Any positive single-digit integer `0 < n < b` is fixed by base-`b` digit reversal. -/
theorem digitReverse_of_lt {b n : ℕ} (hn : n ≠ 0) (hnb : n < b) : digitReverse b n = n := by
  simp [digitReverse_def, Nat.digits_of_lt b n hn hnb]

/-- Base-`b` digit reversal of `n` is strictly less than `b ^ (Nat.digits b n).length` whenever
`2 ≤ b`. -/
theorem digitReverse_lt_base_pow_length {b n : ℕ} (hb : 2 ≤ b) :
    digitReverse b n < b ^ (Nat.digits b n).length := by
  rw [digitReverse_def, ← List.length_reverse]
  refine Nat.ofDigits_lt_base_pow_length (by omega) fun d hd ↦ ?_
  exact Nat.digits_lt_base (by omega) (List.mem_reverse.mp hd)

/-- Evaluating `digitReverse b` on `Nat.ofDigits b L` reverses the digit list `L` whenever `L`
consists of canonical base-`b` digits with a nonzero most significant digit. -/
theorem digitReverse_ofDigits {b : ℕ} (hb : 2 ≤ b) (L : List ℕ) (hL : ∀ d ∈ L, d < b)
    (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0) :
    digitReverse b (Nat.ofDigits b L) = Nat.ofDigits b L.reverse := by
  rw [digitReverse_def, Nat.digits_ofDigits b (by omega) L hL hlast]

/-- When `2 ≤ b` and `¬ b ∣ n`, the canonical base-`b` digit list of `digitReverse b n` is
`(Nat.digits b n).reverse`. -/
theorem digits_digitReverse_of_not_dvd {b n : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) :
    Nat.digits b (digitReverse b n) = (Nat.digits b n).reverse := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hdvd (dvd_zero b)
  have hdig : Nat.digits b n = n % b :: Nat.digits b (n / b) :=
    Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero hn0)
  rw [digitReverse_def]
  refine Nat.digits_ofDigits b (by omega) (Nat.digits b n).reverse ?_ ?_
  · intro d hd
    exact Nat.digits_lt_base (by omega) (List.mem_reverse.mp hd)
  · intro hne
    have hgl : Option.some ((Nat.digits b n).reverse.getLast hne) = Option.some (n % b) := by
      rw [← List.getLast?_eq_some_getLast hne]
      simp [hdig]
    rw [Option.some.injEq] at hgl
    rw [hgl]
    exact mt Nat.dvd_iff_mod_eq_zero.mpr hdvd

/-- When `2 ≤ b` and `¬ b ∣ n`, `digitReverse b n` has the same base-`b` digit length as `n`. -/
theorem length_digits_digitReverse_of_not_dvd {b n : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) :
    (Nat.digits b (digitReverse b n)).length = (Nat.digits b n).length := by
  rw [digits_digitReverse_of_not_dvd hb hdvd, List.length_reverse]

/-- When `2 ≤ b` and `¬ b ∣ n`, `digitReverse b n` is also not divisible by `b`. -/
theorem not_dvd_digitReverse_of_not_dvd {b n : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) :
    ¬ b ∣ digitReverse b n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hdvd (dvd_zero b)
  have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
  have hrev_ne : (Nat.digits b n).reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  have hdig := digits_digitReverse_of_not_dvd hb hdvd
  intro hdvd_rev
  have hrev0 : digitReverse b n ≠ 0 := by
    intro h0
    rw [h0, Nat.digits_zero] at hdig
    exact hrev_ne hdig.symm
  have hdig2 : Nat.digits b (digitReverse b n) =
      (digitReverse b n % b) :: Nat.digits b (digitReverse b n / b) :=
    Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero hrev0)
  have hmod : digitReverse b n % b = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd_rev
  rw [hmod] at hdig2
  have hhead : (Nat.digits b n).reverse.head hrev_ne = (Nat.digits b n).getLast hne :=
    List.head_reverse hrev_ne
  have hcongr := congrArg (List.head? ·) (hdig.symm.trans hdig2)
  rw [List.head?_eq_some_head hrev_ne, hhead, List.head?_cons, Option.some.injEq] at hcongr
  exact Nat.getLast_digit_ne_zero b hn0 hcongr

/-- Base-`b` digit reversal is an involution on integers not divisible by `b`. -/
theorem digitReverse_digitReverse_of_not_dvd {b n : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) :
    digitReverse b (digitReverse b n) = n := by
  rw [digitReverse_def, digits_digitReverse_of_not_dvd hb hdvd, List.reverse_reverse,
    Nat.ofDigits_digits]

/-- Multiplying by the base `b` drops trailing zeros under `digitReverse b`. -/
theorem digitReverse_mul_base {b n : ℕ} (hb : 2 ≤ b) :
    digitReverse b (b * n) = digitReverse b n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [digitReverse_def, Nat.digits_base_mul (by omega) (Nat.pos_of_ne_zero hn0),
      Nat.ofDigits_reverse_zero_cons, ← digitReverse_def]

/-- For `2 ≤ b` and `0 < n`, `digitReverse b n = n` holds if and only if `n` is a base-`b`
palindrome in the sense of `Nat.IsBasePalindrome b n`. -/
theorem digitReverse_eq_self_iff_isBasePalindrome {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    digitReverse b n = n ↔ Nat.IsBasePalindrome b n := by
  constructor
  · intro heq
    have hdvd : ¬ b ∣ n := by
      rintro ⟨q, rfl⟩
      have hq : 0 < q := Nat.pos_of_mul_pos_left hn
      have hL : 1 ≤ (Nat.digits b q).length :=
        List.length_pos_iff_ne_nil.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hq.ne')
      have hpow : b ^ ((Nat.digits b q).length - 1) ≤ q :=
        ((Nat.length_digits_eq_iff hb hL).mp rfl).1
      have hmul_pow : b ^ (Nat.digits b q).length ≤ b * q := by
        calc
          b ^ (Nat.digits b q).length = b ^ ((Nat.digits b q).length - 1 + 1) := by
            rw [Nat.sub_add_cancel hL]
          _ = b * b ^ ((Nat.digits b q).length - 1) := by rw [pow_succ']
          _ ≤ b * q := Nat.mul_le_mul_left b hpow
      have hlt : digitReverse b (b * q) < b ^ (Nat.digits b q).length := by
        rw [digitReverse_mul_base hb]
        exact digitReverse_lt_base_pow_length hb
      omega
    have hdig := digits_digitReverse_of_not_dvd hb hdvd
    rw [heq] at hdig
    exact Nat.isBasePalindrome_iff.mpr ⟨hb, hn, List.Palindrome.of_reverse_eq hdig.symm⟩
  · intro hpal
    rw [digitReverse_def, hpal.palindrome_digits.reverse_eq, Nat.ofDigits_digits]

/-- Concrete base-`b` digit reversal evaluations: $r_{10}(18) = 81$, $r_{10}(2) = 2$,
$r_{10}(200) = 2$, $r_2(2) = 1$, $r_{10}(198) = 891$, $r_{16}(109) = 214$, and
$r_{276}(467) = 52717$. -/
theorem digitReverse_examples :
    digitReverse 10 18 = 81 ∧
      digitReverse 10 2 = 2 ∧
      digitReverse 10 200 = 2 ∧
      digitReverse 2 2 = 1 ∧
      digitReverse 10 198 = 891 ∧
      digitReverse 16 109 = 214 ∧
      digitReverse 276 467 = 52717 := by
  decide

/-- If `2 ≤ b`, `2 ≤ k`, `1 ≤ n`, and `k * n = digitReverse b n`, then `k < n`. -/
theorem lt_of_mul_eq_digitReverse {b k n : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (heq : k * n = digitReverse b n) : k < n := by
  have hbn : b ≤ n := by
    by_contra hlt
    have hrev : digitReverse b n = n := digitReverse_of_lt (by omega) (by omega)
    rw [hrev] at heq
    have : 2 * n ≤ k * n := Nat.mul_le_mul_right n hk
    omega
  have hlt_sq : k * n < n * n := by
    calc
      k * n = digitReverse b n := heq
      _ < b ^ (Nat.digits b n).length := digitReverse_lt_base_pow_length hb
      _ ≤ b * n := Nat.base_pow_length_digits_le b n (by omega) (by omega)
      _ ≤ n * n := Nat.mul_le_mul_right n hbn
  exact Nat.lt_of_mul_lt_mul_right hlt_sq

/-! ### The Additive Factorization-Sum Function $v(n)$ -/

/-- Prime-power contribution to $v(n)$ for a prime `p` at exponent `e`:
`0` when `e = 0`, `p` when `e = 1`, and `p + e` when `e ≥ 2`. -/
def primeFactorTerm (p e : ℕ) : ℕ :=
  if e = 0 then 0 else if e = 1 then p else p + e

/-- Definitional expansion of `primeFactorTerm`. -/
theorem primeFactorTerm_def (p e : ℕ) :
    primeFactorTerm p e = if e = 0 then 0 else if e = 1 then p else p + e :=
  rfl

/-- At exponent `0`, `primeFactorTerm p 0 = 0`. -/
@[simp, grind =]
theorem primeFactorTerm_zero (p : ℕ) : primeFactorTerm p 0 = 0 := rfl

/-- At exponent `1`, `primeFactorTerm p 1 = p`. -/
@[simp, grind =]
theorem primeFactorTerm_one (p : ℕ) : primeFactorTerm p 1 = p := rfl

/-- For exponents `e ≥ 2`, `primeFactorTerm p e = p + e`. -/
theorem primeFactorTerm_of_two_le (p : ℕ) {e : ℕ} (he : 2 ≤ e) :
    primeFactorTerm p e = p + e := by
  rw [primeFactorTerm_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- The arithmetic function $v(n)$ summing the primes and exponents (`≥ 2`) in the prime
factorization $n = p_1^{\varepsilon_1} \cdots p_s^{\varepsilon_s} q_1 \cdots q_t$, i.e.,
$v(n) = \sum_{i=1}^s (p_i + \varepsilon_i) + \sum_{j=1}^t q_j$ (OEIS A338038). -/
noncomputable def factorizationSum : ArithmeticFunction ℕ where
  toFun n := n.factorization.sum primeFactorTerm
  map_zero' := by simp

/-- Definitional expansion of `factorizationSum`. -/
theorem factorizationSum_def (n : ℕ) :
    factorizationSum n = n.factorization.sum primeFactorTerm :=
  rfl

/-- `factorizationSum 1 = 0`. -/
@[simp, grind =]
theorem factorizationSum_one : factorizationSum 1 = 0 := by
  simp [factorizationSum_def]

/-- For any prime `p`, `factorizationSum p = p`. -/
@[simp, grind =]
theorem factorizationSum_prime {p : ℕ} (hp : p.Prime) : factorizationSum p = p := by
  rw [factorizationSum_def, hp.factorization, Finsupp.sum_single_index (primeFactorTerm_zero p),
    primeFactorTerm_one]

/-- For any prime `p` and exponent `k`, `factorizationSum (p ^ k) = primeFactorTerm p k`. -/
theorem factorizationSum_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    factorizationSum (p ^ k) = primeFactorTerm p k := by
  rw [factorizationSum_def, hp.factorization_pow,
    Finsupp.sum_single_index (primeFactorTerm_zero p)]

/-- For any prime `p` and exponent `k ≥ 2`, `factorizationSum (p ^ k) = p + k`. -/
theorem factorizationSum_prime_pow_of_two_le {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    factorizationSum (p ^ k) = p + k := by
  rw [factorizationSum_prime_pow hp k, primeFactorTerm_of_two_le p hk]

/-- `factorizationSum` is additive on all coprime pairs `m, n : ℕ`:
`factorizationSum (m * n) = factorizationSum m + factorizationSum n`. -/
theorem factorizationSum_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    factorizationSum (m * n) = factorizationSum m + factorizationSum n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain rfl : n = 1 := by simpa using hmn
    simp
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : m = 1 := by simpa using hmn
    simp
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  have hsub_m : m.factorization.support ⊆ (m * n).primeFactors := by
    rw [Nat.support_factorization, ← Nat.support_factorization]
    exact Finsupp.support_mono ((Nat.factorization_le_iff_dvd hm0 hmn0).mpr (dvd_mul_right m n))
  have hsub_n : n.factorization.support ⊆ (m * n).primeFactors := by
    rw [Nat.support_factorization, ← Nat.support_factorization]
    exact Finsupp.support_mono ((Nat.factorization_le_iff_dvd hn0 hmn0).mpr (dvd_mul_left n m))
  rw [factorizationSum_def, factorizationSum_def, factorizationSum_def,
    Finsupp.sum_of_support_subset _ hsub_m _ (fun _ _ ↦ primeFactorTerm_zero _),
    Finsupp.sum_of_support_subset _ hsub_n _ (fun _ _ ↦ primeFactorTerm_zero _),
    Finsupp.sum, Nat.support_factorization, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_mul_apply_of_coprime hmn]
  by_cases hm_p : m.factorization p = 0
  · rw [hm_p, zero_add, primeFactorTerm_zero, zero_add]
  · have hp_prime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hm_p)
    have hpm : p ∣ m := (hp_prime.dvd_iff_one_le_factorization hm0).mpr (Nat.pos_of_ne_zero hm_p)
    have hpn : ¬ p ∣ n := fun hpn ↦
      Nat.Prime.not_dvd_one hp_prime (hmn.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
    have hn_p : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
    rw [hn_p, add_zero, primeFactorTerm_zero, add_zero]

/-- `factorizationSum` satisfies `ArithmeticFunction.IsAdditive`. -/
theorem factorizationSum_isAdditive : factorizationSum.IsAdditive :=
  ArithmeticFunction.isAdditive_iff.mpr
    ⟨factorizationSum_one, fun _ _ hmn ↦ factorizationSum_mul_of_coprime hmn⟩

/-- Auxiliary trial-division power stripper returning `(exponent, quotient)` after dividing `n`
by `d` up to `fuel` times. -/
def stripFactor : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n => (0, n)
  | fuel + 1, d, n =>
    if d ≤ 1 then (0, n)
    else if n % d = 0 then
      let res := stripFactor fuel d (n / d)
      (res.1 + 1, res.2)
    else (0, n)

private lemma stripFactor_spec {d : ℕ} (hd : 2 ≤ d) :
    ∀ {k n : ℕ}, 1 ≤ n → n < d ^ k →
      let res := stripFactor k d n
      n = d ^ res.1 * res.2 ∧ 1 ≤ res.2 ∧ res.2 ≤ n ∧ ¬ d ∣ res.2
  | 0, n, hn1, hlt => by simp at hlt; omega
  | k + 1, n, hn1, hlt => by
    rw [stripFactor, ite_eq_right_iff.mpr (by omega)]
    split_ifs with hmod
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) (by omega)
      have hdiv_lt_n : n / d < n := Nat.div_lt_self hn1 (by omega)
      have hdiv_lt_pow : n / d < d ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← pow_succ']
        exact hlt
      have ih := stripFactor_spec hd hdiv_pos hdiv_lt_pow
      dsimp only at ih ⊢
      refine ⟨?_, ih.2.1, ih.2.2.1.trans hdiv_lt_n.le, ih.2.2.2⟩
      calc
        n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
        _ = d * (d ^ (stripFactor k d (n / d)).1 * (stripFactor k d (n / d)).2) := by
            rw [← ih.1]
        _ = d ^ ((stripFactor k d (n / d)).1 + 1) * (stripFactor k d (n / d)).2 := by
            rw [pow_succ', mul_assoc]
    · exact ⟨by simp, hn1, le_rfl, fun hdvd ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩

/-- Auxiliary structurally recursive trial-division loop computing `factorizationSum n`. -/
def factorSumGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => if n ≤ 1 then 0 else n
  | fuel + 1, d, n =>
    if n ≤ 1 then 0
    else if d * d > n then n
    else if n % d = 0 then
      let res := stripFactor n d n
      primeFactorTerm d res.1 + factorSumGo fuel (d + 1) res.2
    else
      factorSumGo fuel (d + 1) n

private lemma prime_of_minimal_factor {d n : ℕ} (hn : 2 ≤ n)
    (hmin : ∀ p ∈ n.primeFactors, d ≤ p) (hgt : n < d * d) : n.Prime := by
  by_contra hnp
  have hp_mem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  have hdp : d ≤ n.minFac := hmin n.minFac hp_mem
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmul : d * d ≤ n.minFac * n.minFac := Nat.mul_le_mul hdp hdp
  omega

private lemma factorSumGo_eq :
    ∀ (fuel d n : ℕ), 2 ≤ d → (∀ p ∈ n.primeFactors, d ≤ p) → n ≤ d + fuel →
      factorSumGo fuel d n = factorizationSum n
  | 0, d, n, hd, hmin, hle => by
    rw [factorSumGo]
    split_ifs with hn1
    · interval_cases n <;> simp
    · exact (factorizationSum_prime (prime_of_minimal_factor (by omega) hmin (by nlinarith))).symm
  | fuel + 1, d, n, hd, hmin, hle => by
    rw [factorSumGo]
    split_ifs with hn1 hgt hmod
    · interval_cases n <;> simp
    · exact (factorizationSum_prime (prime_of_minimal_factor (by omega) hmin hgt)).symm
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd_prime : d.Prime := by
        have hmf_mem : d.minFac ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr
            ⟨Nat.minFac_prime (by omega), (Nat.minFac_dvd d).trans hdvd, by omega⟩
        have hle_mf : d ≤ d.minFac := hmin d.minFac hmf_mem
        have hmf_le : d.minFac ≤ d := Nat.minFac_le (by omega)
        have heq : d.minFac = d := by omega
        exact heq ▸ Nat.minFac_prime (by omega)
      have hn_lt_pow : n < d ^ n :=
        (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd n)
      have hstrip := stripFactor_spec hd (by omega) hn_lt_pow
      dsimp only at hstrip ⊢
      set res := stripFactor n d n
      obtain ⟨hdecomp, hm1, hmn_le, hndvd_m⟩ := hstrip
      have hm_min : ∀ p ∈ res.2.primeFactors, d + 1 ≤ p := by
        intro p hp
        have hp_dvd_m : p ∣ res.2 := Nat.dvd_of_mem_primeFactors hp
        have hp_n : p ∈ n.primeFactors := by
          refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, ?_, by omega⟩
          exact hp_dvd_m.trans ⟨d ^ res.1, by rw [hdecomp, mul_comm]⟩
        have hdp : d ≤ p := hmin p hp_n
        have hne : p ≠ d := fun hpeq ↦ hndvd_m (hpeq ▸ hp_dvd_m)
        omega
      have hcop : Nat.Coprime (d ^ res.1) res.2 :=
        (hd_prime.coprime_iff_not_dvd.mpr hndvd_m).pow_left _
      rw [factorSumGo_eq fuel (d + 1) res.2 (by omega) hm_min (by omega),
        hdecomp, factorizationSum_mul_of_coprime hcop, factorizationSum_prime_pow hd_prime]
    · have hn_min : ∀ p ∈ n.primeFactors, d + 1 ≤ p := by
        intro p hp
        have hdp : d ≤ p := hmin p hp
        have hne : p ≠ d := fun hpeq ↦
          hmod (Nat.mod_eq_zero_of_dvd (hpeq ▸ Nat.dvd_of_mem_primeFactors hp))
        omega
      exact factorSumGo_eq fuel (d + 1) n (by omega) hn_min (by omega)

/-- Computable evaluator for `factorizationSum` via trial division. -/
def factorizationSumEval (n : ℕ) : ℕ :=
  factorSumGo n 2 n

/-- Definitional expansion of `factorizationSumEval`. -/
theorem factorizationSumEval_def (n : ℕ) :
    factorizationSumEval n = factorSumGo n 2 n :=
  rfl

/-- `factorizationSumEval n` agrees with `factorizationSum n` for every `n : ℕ`. -/
theorem factorizationSumEval_eq (n : ℕ) : factorizationSumEval n = factorizationSum n :=
  factorSumGo_eq n 2 n le_rfl (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) (by omega)

/-! ### Base-`b` $v$-Palindromes $\mathbb{V}_b$ -/

/-- A natural number `n` is a *$v$-palindrome in base `b`* if `b ≥ 2`, `b ∤ n`, `n ≠ r_b(n)`, and
`v(n) = v(r_b(n))`. -/
def IsVPalindrome (b n : ℕ) : Prop :=
  2 ≤ b ∧ ¬ b ∣ n ∧ n ≠ digitReverse b n ∧ factorizationSum n = factorizationSum (digitReverse b n)

/-- Definitional expansion of `IsVPalindrome`. -/
theorem isVPalindrome_def (b n : ℕ) :
    IsVPalindrome b n =
      (2 ≤ b ∧ ¬ b ∣ n ∧ n ≠ digitReverse b n ∧
        factorizationSum n = factorizationSum (digitReverse b n)) :=
  rfl

/-- Logical characterization of `IsVPalindrome`. -/
@[simp, grind =]
theorem isVPalindrome_iff {b n : ℕ} :
    IsVPalindrome b n ↔
      2 ≤ b ∧ ¬ b ∣ n ∧ n ≠ digitReverse b n ∧
        factorizationSum n = factorizationSum (digitReverse b n) :=
  Iff.rfl

/-- The set $\mathbb{V}_b$ of all $v$-palindromes in base `b`. -/
def vPalindromes (b : ℕ) : Set ℕ :=
  {n : ℕ | IsVPalindrome b n}

/-- Definitional expansion of `vPalindromes`. -/
theorem vPalindromes_def (b : ℕ) : vPalindromes b = {n : ℕ | IsVPalindrome b n} :=
  rfl

/-- Membership characterization for `vPalindromes b`. -/
@[simp, grind =]
theorem mem_vPalindromes_iff {b n : ℕ} : n ∈ vPalindromes b ↔ IsVPalindrome b n :=
  Iff.rfl

/-- Computable decidability of `IsVPalindrome b n` via `factorizationSumEval`. -/
instance instDecidableIsVPalindrome (b n : ℕ) : Decidable (IsVPalindrome b n) :=
  decidable_of_iff
    (2 ≤ b ∧ ¬ b ∣ n ∧ n ≠ digitReverse b n ∧
      factorizationSumEval n = factorizationSumEval (digitReverse b n))
    (by simp [isVPalindrome_iff, factorizationSumEval_eq])

/-- Every $v$-palindrome has base `2 ≤ b`. -/
theorem IsVPalindrome.two_le_base {b n : ℕ} (h : IsVPalindrome b n) : 2 ≤ b := h.1

/-- No $v$-palindrome in base `b` is divisible by `b`. -/
theorem IsVPalindrome.not_dvd {b n : ℕ} (h : IsVPalindrome b n) : ¬ b ∣ n := h.2.1

/-- Every $v$-palindrome is strictly positive. -/
theorem IsVPalindrome.pos {b n : ℕ} (h : IsVPalindrome b n) : 0 < n := by
  refine Nat.pos_of_ne_zero fun h0 ↦ h.not_dvd ?_
  rw [h0]
  exact dvd_zero b

/-- Every $v$-palindrome differs from its base-`b` digit reversal. -/
theorem IsVPalindrome.ne_digitReverse {b n : ℕ} (h : IsVPalindrome b n) :
    n ≠ digitReverse b n :=
  h.2.2.1

/-- Every $v$-palindrome satisfies `v(n) = v(r_b(n))`. -/
theorem IsVPalindrome.factorizationSum_eq {b n : ℕ} (h : IsVPalindrome b n) :
    factorizationSum n = factorizationSum (digitReverse b n) :=
  h.2.2.2

/-- Base-`b` $v$-palindromicity is preserved under base-`b` digit reversal. -/
theorem IsVPalindrome.digitReverse {b n : ℕ} (h : IsVPalindrome b n) :
    IsVPalindrome b (digitReverse b n) := by
  have hrev := digitReverse_digitReverse_of_not_dvd h.two_le_base h.not_dvd
  refine ⟨h.two_le_base, not_dvd_digitReverse_of_not_dvd h.two_le_base h.not_dvd, ?_, ?_⟩
  · rw [hrev]
    exact h.ne_digitReverse.symm
  · rw [hrev]
    exact h.factorizationSum_eq.symm

/-- Multiples of `b` are never base-`b` $v$-palindromes. -/
theorem not_isVPalindrome_of_dvd {b n : ℕ} (hdvd : b ∣ n) : ¬ IsVPalindrome b n :=
  fun h ↦ h.not_dvd hdvd

/-- Single-digit integers `n < b` are never base-`b` $v$-palindromes. -/
theorem not_isVPalindrome_of_lt {b n : ℕ} (hnb : n < b) : ¬ IsVPalindrome b n := by
  intro h
  rcases eq_or_ne n 0 with rfl | hn0
  · exact h.not_dvd (dvd_zero b)
  · exact h.ne_digitReverse (digitReverse_of_lt hn0 hnb).symm

/-- Concrete $v$-palindrome examples: $198 \in \mathbb{V}_{10}$ with $v(198) = v(891) = 18$,
$109 \in \mathbb{V}_{16}$ (prime $v$-palindrome), and $467 \in \mathbb{V}_{276}$
(non-twin-prime $v$-palindrome). -/
theorem isVPalindrome_section_one_examples :
    198 ∈ vPalindromes 10 ∧
      factorizationSum 198 = 18 ∧
      factorizationSum 891 = 18 ∧
      (109 ∈ vPalindromes 16 ∧ Nat.Prime 109) ∧
      (467 ∈ vPalindromes 276 ∧ Nat.Prime 467 ∧ ¬ Nat.Prime 465 ∧ ¬ Nat.Prime 469) := by
  simp only [mem_vPalindromes_iff, ← factorizationSumEval_eq 198, ← factorizationSumEval_eq 891]
  refine ⟨by decide, by decide, by decide, ⟨by decide, by norm_num⟩,
    ⟨by decide, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### Repeated Base-`b` Concatenations $n(k)_b$ -/

/-- Repeated base-`b` concatenation $n(k)_b$ of `k` copies of the canonical base-`b` digits of
`n`. -/
def repeatConcat (b n k : ℕ) : ℕ :=
  Nat.ofDigits b (List.replicate k (Nat.digits b n)).flatten

/-- Definitional expansion of `repeatConcat`. -/
theorem repeatConcat_def (b n k : ℕ) :
    repeatConcat b n k = Nat.ofDigits b (List.replicate k (Nat.digits b n)).flatten :=
  rfl

/-- Concatenating `0` copies produces `0`. -/
@[simp, grind =]
theorem repeatConcat_zero_count (b n : ℕ) : repeatConcat b n 0 = 0 :=
  rfl

/-- Concatenating `1` copy recovers `n`. -/
@[simp, grind =]
theorem repeatConcat_one_count (b n : ℕ) : repeatConcat b n 1 = n := by
  simp [repeatConcat_def, Nat.ofDigits_digits]

/-- Repunit formula $n(k)_b = n \cdot \mathrm{repunit}(b^L, k)$ where $L$ is the base-`b` digit
length of `n`. -/
theorem repeatConcat_eq_mul_repunit (b n k : ℕ) :
    repeatConcat b n k = n * Nat.repunit (b ^ (Nat.digits b n).length) k := by
  rw [repeatConcat_def, Nat.ofDigits_flatten_replicate, Nat.ofDigits_digits]

/-- Geometric-series formula $n(k)_b = n \cdot \frac{b^{Lk} - 1}{b^L - 1}$ for `2 ≤ b` and
`0 < n`. -/
theorem repeatConcat_eq_mul_pow_sub_one_div {b n k : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    repeatConcat b n k =
      n * ((b ^ ((Nat.digits b n).length * k) - 1) / (b ^ (Nat.digits b n).length - 1)) := by
  have hL : 1 ≤ (Nat.digits b n).length :=
    List.length_pos_iff_ne_nil.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  have hpow : 2 ≤ b ^ (Nat.digits b n).length := by
    calc
      2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (Nat.digits b n).length := Nat.pow_le_pow_right (by omega) hL
  rw [repeatConcat_eq_mul_repunit, Nat.repunit_eq_pow_sub_one_div hpow k, pow_mul]

/-- Canonical base-`b` digit list of $n(k)_b$ for `2 ≤ b`, `0 < n`, and `1 ≤ k`. -/
theorem digits_repeatConcat {b n k : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hk : 1 ≤ k) :
    Nat.digits b (repeatConcat b n k) = (List.replicate k (Nat.digits b n)).flatten := by
  rw [repeatConcat_eq_mul_repunit]
  conv_lhs => enter [2, 1]; rw [← Nat.ofDigits_digits b n]
  exact Nat.digits_ofDigits_mul_repunit_pow hb hk
    (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
    (fun d hd ↦ Nat.digits_lt_base (by omega) hd)
    (Nat.getLast_digit_ne_zero b hn.ne')

/-- When `¬ b ∣ n` and `1 ≤ k`, $n(k)_b$ is not divisible by `b`. -/
theorem not_dvd_repeatConcat {b n k : ℕ} (hdvd : ¬ b ∣ n) (hk : 1 ≤ k) :
    ¬ b ∣ repeatConcat b n k := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hdvd (dvd_zero b)
  have hL : 1 ≤ (Nat.digits b n).length :=
    List.length_pos_iff_ne_nil.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn0)
  have hbdvd : b ∣ b ^ (Nat.digits b n).length := dvd_pow_self b (by omega)
  have hrep : Nat.repunit (b ^ (Nat.digits b n).length) k ≡ 1 [MOD b] :=
    Nat.repunit_modEq_one hk hbdvd
  have hmod : repeatConcat b n k ≡ n [MOD b] := by
    rw [repeatConcat_eq_mul_repunit]
    simpa only [Nat.mul_one] using Nat.ModEq.mul_left n hrep
  intro hdvd_rc
  exact hdvd (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd_rc)))

/-- Digit reversal commutes with repeated concatenation when `2 ≤ b`, `¬ b ∣ n`, and `1 ≤ k`:
$r_b(n(k)_b) = (r_b(n))(k)_b$. -/
theorem digitReverse_repeatConcat {b n k : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) (hk : 1 ≤ k) :
    digitReverse b (repeatConcat b n k) = repeatConcat b (digitReverse b n) k := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hdvd (dvd_zero b)
  rw [digitReverse_def, digits_repeatConcat hb (Nat.pos_of_ne_zero hn0) hk, List.reverse_flatten,
    List.map_replicate, ← digits_digitReverse_of_not_dvd hb hdvd, List.reverse_replicate,
    ← repeatConcat_def]

/-- Repeated concatenations of `n` differ from their digit reversals whenever `2 ≤ b`, `¬ b ∣ n`,
`n ≠ r_b(n)`, and `1 ≤ k`. -/
theorem repeatConcat_ne_digitReverse {b n k : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n)
    (hne : n ≠ digitReverse b n) (hk : 1 ≤ k) :
    repeatConcat b n k ≠ digitReverse b (repeatConcat b n k) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hdvd (dvd_zero b)
  have hL : 1 ≤ (Nat.digits b n).length :=
    List.length_pos_iff_ne_nil.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn0)
  have hpow : 1 ≤ b ^ (Nat.digits b n).length := Nat.one_le_pow _ b (by omega)
  have hrep_pos : 0 < Nat.repunit (b ^ (Nat.digits b n).length) k :=
    Nat.repunit_pos _ hk
  rw [digitReverse_repeatConcat hb hdvd hk, repeatConcat_eq_mul_repunit,
    repeatConcat_eq_mul_repunit, length_digits_digitReverse_of_not_dvd hb hdvd]
  intro heq
  exact hne (Nat.eq_of_mul_eq_mul_right hrep_pos heq)

/-- For `2 ≤ b` and `0 < n`, `repeatConcat b n k` is strictly increasing in `k`. -/
theorem repeatConcat_lt_repeatConcat {b n k₁ k₂ : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hlt : k₁ < k₂) :
    repeatConcat b n k₁ < repeatConcat b n k₂ := by
  rw [repeatConcat_eq_mul_repunit, repeatConcat_eq_mul_repunit]
  refine Nat.mul_lt_mul_of_pos_left ?_ hn
  set B := b ^ (Nat.digits b n).length
  have hB : 1 ≤ B := Nat.one_le_pow _ b (by omega)
  rw [Nat.repunit_def, Nat.repunit_def]
  exact Finset.sum_lt_sum_of_subset (Finset.range_mono hlt.le) (Finset.mem_range.mpr hlt)
    Finset.notMem_range_self (pow_pos (by omega) k₁) (fun _ _ _ ↦ Nat.zero_le _)

/-- `repeatConcat b n` is strictly monotone on `ℕ` whenever `2 ≤ b` and `0 < n`. -/
theorem strictMono_repeatConcat {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    StrictMono (repeatConcat b n) :=
  fun _ _ hlt ↦ repeatConcat_lt_repeatConcat hb hn hlt

end Papers.arxiv_2405_05267
