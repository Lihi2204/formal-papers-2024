module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, "Remark on Pascal's
   Triangle", arXiv:2405.13060 (v1), https://arxiv.org/abs/2405.13060. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Factorial

/-!
# Place-Value Digits, Legendre's Formula, and Theorem 3

This module formalizes the place-value and factorial valuation results of Chaim Goodman-Strauss,
*Remark on Pascal's Triangle* (`arXiv:2405.13060v1`, `remarkonpascalstriangle.tex`, lines 165–227):
the floor formula for base-`b` digits ("A lemma"), Legendre's 1808 prime-power series for `v_p(n!)`
("Another lemma"), and their telescoping combination proving `v_p(n!) = (n - N) / (p - 1)`
(Theorem 3).

## Main declarations

* `Papers.«arxiv-2405.13060».baseDigit`: the `k`-th base-`b` digit of `n ∈ ℕ`.
* `Papers.«arxiv-2405.13060».baseDigit_eq_div_sub`: "A lemma" in natural-number floor division,
  `n_k = n / b^k - b * (n / b^(k + 1))`.
* `Papers.«arxiv-2405.13060».baseDigit_eq_floor_sub`: "A lemma" using `Int.floor` on `ℚ`,
  `(n_k : ℤ) = ⌊n / b^k⌋ - b * ⌊n / b^(k + 1)⌋`.
* `Papers.«arxiv-2405.13060».padicValNat_factorial_eq_sum`: Legendre's formula as a finite sum
  `∑ k ∈ Finset.range K, n / p^(k + 1)` for `n < p^K`.
* `Papers.«arxiv-2405.13060».padicValNat_factorial_eq_tsum`: Legendre's formula as an infinite
  series `∑' k : ℕ, n / p^(k + 1)` whose terms eventually vanish.
* `Papers.«arxiv-2405.13060».digitSum_add_sub_one_mul_sum_div_eq`: telescoping identity
  `N + (b - 1) * ∑_{k=1}^K ⌊n / b^k⌋ = n`.
* `Papers.«arxiv-2405.13060».padicValNat_factorial_eq_sub_digitSum_div`: Theorem 3,
  `padicValNat p n! = (n - (Nat.digits p n).sum) / (p - 1)`.

## Source correspondence

* `remarkonpascalstriangle.tex:172-179`: base-9 expansion `2932_10 = 4017_9`.
* `remarkonpascalstriangle.tex:185`: "A lemma" (floor formula for the `k`-th digit in base `b`).
* `remarkonpascalstriangle.tex:192`: Theorem 3 (`v_p(n!) = (n - N) / (p - 1)`).
* `remarkonpascalstriangle.tex:203-205`: "Another lemma" (Legendre, 1808).
* `remarkonpascalstriangle.tex:220-226`: telescoping proof of Theorem 3.
-/

public section

namespace Papers.arxiv_2405_13060

/-- The `k`-th digit `n_k` of `n ∈ ℕ` written in base `b`, padded with `0` for positions beyond the
most significant digit (`remarkonpascalstriangle.tex:183`). -/
@[expose] def baseDigit (b n k : ℕ) : ℕ :=
  (Nat.digits b n).getD k 0

theorem baseDigit_def (b n k : ℕ) : baseDigit b n k = (Nat.digits b n).getD k 0 :=
  rfl

/-- For `1 < b`, the `k`-th base-`b` digit of `n` is `(n / b ^ k) % b`. -/
theorem baseDigit_eq_div_mod {b : ℕ} (hb : 1 < b) (n k : ℕ) :
    baseDigit b n k = (n / b ^ k) % b := by
  rw [baseDigit_def]
  induction k generalizing n with
  | zero =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_eq_cons_digits_div hb hn]
      simp
  | succ k ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Nat.digits_eq_cons_digits_div hb hn, List.getD_cons_succ, ih, Nat.div_div_eq_div_mul,
        ← pow_succ']

theorem baseDigit_lt {b : ℕ} (hb : 1 < b) (n k : ℕ) : baseDigit b n k < b := by
  rw [baseDigit_eq_div_mod hb]
  exact Nat.mod_lt _ (by omega)

theorem baseDigit_eq_zero_of_lt_pow {b : ℕ} (hb : 1 < b) {n k : ℕ} (h : n < b ^ k) :
    baseDigit b n k = 0 := by
  rw [baseDigit_eq_div_mod hb, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- **A lemma** (`remarkonpascalstriangle.tex:185`, natural-number floor division form): in base
`b > 1`, the `k`-th digit `n_k` of `n` equals `⌊n / b^k⌋ - b * ⌊n / b^(k + 1)⌋`. -/
theorem baseDigit_eq_div_sub {b : ℕ} (hb : 1 < b) (n k : ℕ) :
    baseDigit b n k = n / b ^ k - b * (n / b ^ (k + 1)) := by
  rw [baseDigit_eq_div_mod hb, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_def]

private theorem floor_natCast_div_eq (a b : ℕ) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = ((a / b : ℕ) : ℤ) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · have hb : (0 : ℚ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hb]
      exact_mod_cast Nat.div_mul_le_self a b
    · rw [div_lt_iff₀ hb, mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ a (Nat.pos_of_ne_zero hb0)

/-- **A lemma** (`remarkonpascalstriangle.tex:185`, `Int.floor` form on `ℚ`): in base `b > 1`,
`(n_k : ℤ) = ⌊(n : ℚ) / (b : ℚ) ^ k⌋ - (b : ℤ) * ⌊(n : ℚ) / (b : ℚ) ^ (k + 1)⌋`. -/
theorem baseDigit_eq_floor_sub {b : ℕ} (hb : 1 < b) (n k : ℕ) :
    (baseDigit b n k : ℤ) =
      ⌊(n : ℚ) / (b : ℚ) ^ k⌋ - (b : ℤ) * ⌊(n : ℚ) / (b : ℚ) ^ (k + 1)⌋ := by
  have hdiv : n / b ^ k = (n / b ^ k) % b + b * (n / b ^ (k + 1)) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.mod_add_div (n / b ^ k) b).symm
  have h1 : ⌊(n : ℚ) / (b : ℚ) ^ k⌋ = ((n / b ^ k : ℕ) : ℤ) := by
    rw [← Nat.cast_pow, floor_natCast_div_eq]
  have h2 : ⌊(n : ℚ) / (b : ℚ) ^ (k + 1)⌋ = ((n / b ^ (k + 1) : ℕ) : ℤ) := by
    rw [← Nat.cast_pow, floor_natCast_div_eq]
  rw [h1, h2, baseDigit_eq_div_mod hb]
  have hcast : ((n / b ^ k : ℕ) : ℤ) =
      (((n / b ^ k) % b : ℕ) : ℤ) + (b : ℤ) * ((n / b ^ (k + 1) : ℕ) : ℤ) :=
    by exact_mod_cast hdiv
  linarith

/-- Concrete verification of base-9 digits on the paper's example
(`remarkonpascalstriangle.tex:172-179`): `2932_10 = 4017_9`. -/
theorem baseDigit_example_2932_base_9 :
    baseDigit 9 2932 0 = 7 ∧ baseDigit 9 2932 1 = 1 ∧
      baseDigit 9 2932 2 = 0 ∧ baseDigit 9 2932 3 = 4 := by
  decide

private theorem div_pow_succ_eq_zero_of_lt {p n k : ℕ} (h : n < p ^ (k + 1)) :
    n / p ^ (k + 1) = 0 :=
  Nat.div_eq_of_lt h

/-- **Another lemma** (Legendre, 1808; `remarkonpascalstriangle.tex:203-205`, finite sum form):
for a prime `p` and any cutoff `K` with `n < p ^ K`, the number of factors of `p` in `n!` is
`∑ k ∈ Finset.range K, n / p ^ (k + 1)`. -/
theorem padicValNat_factorial_eq_sum {p : ℕ} (hp : p.Prime) {n K : ℕ} (hK : n < p ^ K) :
    padicValNat p n.factorial = ∑ k ∈ Finset.range K, n / p ^ (k + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [TauCeti.padicValNat_factorial_eq_add_sum p n K, Nat.div_eq_of_lt hK, Nat.factorial_zero,
    Nat.padicValNat_def]
  simp

/-- **Another lemma** (Legendre, 1808; `remarkonpascalstriangle.tex:203-205`, infinite series form):
for a prime `p`, `padicValNat p n!` equals the infinite sum `∑' k : ℕ, n / p ^ (k + 1)`. -/
theorem padicValNat_factorial_eq_tsum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.factorial = ∑' k : ℕ, n / p ^ (k + 1) := by
  have hlt : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  rw [padicValNat_factorial_eq_sum hp hlt, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  apply Nat.div_eq_of_lt
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp.pos (by omega))

private theorem list_sum_eq_sum_getD (L : List ℕ) {K : ℕ} (hK : L.length ≤ K) :
    L.sum = ∑ k ∈ Finset.range K, L.getD k 0 := by
  induction L generalizing K with
  | nil => simp
  | cons a tl ih =>
    cases K with
    | zero => simp at hK
    | succ K' =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hK
      rw [List.sum_cons, Finset.sum_range_succ', List.getD_cons_zero, add_comm]
      simp only [List.getD_cons_succ]
      rw [ih hK]

/-- The sum of the base-`b` digits of `n` equals `∑ k ∈ Finset.range K, baseDigit b n k` whenever
`n < b ^ K`. -/
theorem digits_sum_eq_sum_baseDigit {b : ℕ} (hb : 1 < b) {n K : ℕ} (hK : n < b ^ K) :
    (Nat.digits b n).sum = ∑ k ∈ Finset.range K, baseDigit b n k :=
  list_sum_eq_sum_getD (Nat.digits b n) ((Nat.digits_length_le_iff hb n).mpr hK)

/-- Telescoping identity from the paper's proof of Theorem 3
(`remarkonpascalstriangle.tex:220-226`): summing `n_k = ⌊n / b^k⌋ - b * ⌊n / b^(k + 1)⌋` for
`0 ≤ k < K` yields `N + (b - 1) * ∑ k ∈ Finset.range K, n / b ^ (k + 1) = n`. -/
theorem digitSum_add_sub_one_mul_sum_div_eq {b : ℕ} (hb : 1 < b) {n K : ℕ} (hK : n < b ^ K) :
    (Nat.digits b n).sum + (b - 1) * ∑ k ∈ Finset.range K, n / b ^ (k + 1) = n := by
  rw [digits_sum_eq_sum_baseDigit hb hK]
  have hdig : ∀ k ∈ Finset.range K,
      baseDigit b n k + b * (n / b ^ (k + 1)) = n / b ^ k := by
    intro k _
    rw [baseDigit_eq_div_sub hb]
    apply Nat.sub_add_cancel
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le (n / b ^ k) b
  have hsum_eq : ∑ k ∈ Finset.range K, (baseDigit b n k + b * (n / b ^ (k + 1))) =
      ∑ k ∈ Finset.range K, n / b ^ k :=
    Finset.sum_congr rfl hdig
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_eq
  have hshift : ∑ k ∈ Finset.range K, n / b ^ k =
      n + ∑ k ∈ Finset.range K, n / b ^ (k + 1) := by
    cases K with
    | zero =>
      simp only [pow_zero] at hK
      have hn0 : n = 0 := by omega
      subst hn0
      simp
    | succ K =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, Nat.div_one,
        Nat.div_eq_of_lt hK, add_zero, add_comm]
  rw [hshift] at hsum_eq
  have hb1 : 1 ≤ b := le_of_lt hb
  zify [hb1] at hsum_eq ⊢
  linarith

/-- Multiplicative form of **Theorem 3** (`remarkonpascalstriangle.tex:192`): for a prime `p` and
`n ∈ ℕ` with base-`p` digit sum `N = (Nat.digits p n).sum`,
`(p - 1) * padicValNat p n! = n - N`. -/
theorem sub_one_mul_padicValNat_factorial_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum := by
  have hlt : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  rw [padicValNat_factorial_eq_sum hp hlt]
  have htel := digitSum_add_sub_one_mul_sum_div_eq hp.one_lt hlt
  omega

/-- **Theorem 3** (`remarkonpascalstriangle.tex:192`): let `p` be a prime number, `n ∈ ℕ`, and
`N = (Nat.digits p n).sum` be the sum of the base-`p` digits of `n`. Then the number of factors
of `p` in `n!` is `(n - N) / (p - 1)`. -/
theorem padicValNat_factorial_eq_sub_digitSum_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p n.factorial = (n - (Nat.digits p n).sum) / (p - 1) := by
  rw [← sub_one_mul_padicValNat_factorial_eq hp n,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- Rational division form of **Theorem 3** (`remarkonpascalstriangle.tex:192`). -/
theorem padicValNat_factorial_eq_sub_digitSum_div_rat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p n.factorial : ℚ) =
      ((n : ℚ) - ((Nat.digits p n).sum : ℚ)) / ((p : ℚ) - 1) := by
  have hmul := sub_one_mul_padicValNat_factorial_eq hp n
  have hle : (Nat.digits p n).sum ≤ n := Nat.digit_sum_le p n
  have hp1 : 1 ≤ p := hp.one_le
  have hne : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < p := Nat.one_lt_cast.mpr hp.one_lt
    linarith
  have hcast : (((p - 1) * padicValNat p n.factorial : ℕ) : ℚ) =
      ((n - (Nat.digits p n).sum : ℕ) : ℚ) :=
    congrArg Nat.cast hmul
  rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_sub hle] at hcast
  rw [eq_div_iff hne, mul_comm]
  exact hcast

end Papers.arxiv_2405_13060
