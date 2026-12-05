module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evelina Dubovski, "Divisor Functions:
   Train-like Structure and Density Properties", arXiv:2406.03497,
   https://arxiv.org/abs/2406.03497. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.FactorisationProperties

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Divisor Functions and Normalized Divisor Ratios

Foundational definitions and algebraic/analytic identities for the real-parameter generalized
divisor sum $\sigma_s(n) = \sum_{d \mid n} d^s$ and the normalized divisor ratio
$f_s(n) = \sigma_s(n) / n^s$:

* `sigmaReal`: real-exponent generalized divisor sum $\sigma_s(n) = \sum_{d \mid n} d^s$, with
  specializations at $n = 0$, $n = 1$, $s = 0$, natural exponents $k \in \mathbb{N}$ via
  `ArithmeticFunction.sigma`, positivity on positive integers, and coprime multiplicativity.
* `divisorRatio`: normalized generalized divisor ratio $f_s(n) = \sigma_s(n) / n^s$, with
  divisor-reciprocal representations $f_s(n) = \sum_{d \mid n} d^{-s} = \sum_{d \mid n} 1 / d^s$,
  bounds $1 \le f_s(n)$ for $n \ge 1$ and $1 < f_s(n)$ for $n > 1$, strict monotonicity under
  proper divisibility, coprime multiplicativity, prime-multiple formulas, prime-power geometric-sum
  and closed-form difference identities, prime-factor product decompositions, and Euler-factor
  upper bounds for $s > 0$.
* `posDivisorRange` and `divisorRatioRat`: the positive-integer range
  $R(f_s) = \{f_s(n) : n \ge 1\} \subseteq [1, \infty)$, the exact rational specialization
  $f_s(n) \in \mathbb{Q}$ for $s \in \mathbb{N}$, and bridges at $s = 1$ to `Nat.abundancyIndex`.

## Main declarations

- `Papers.arxiv_2406_03497.sigmaReal`, `Papers.arxiv_2406_03497.sigmaReal_def`,
  `Papers.arxiv_2406_03497.sigmaReal_zero`, `Papers.arxiv_2406_03497.sigmaReal_one`,
  `Papers.arxiv_2406_03497.sigmaReal_nonneg`, `Papers.arxiv_2406_03497.sigmaReal_pos`,
  `Papers.arxiv_2406_03497.sigmaReal_zero_eq_card_divisors`,
  `Papers.arxiv_2406_03497.sigmaReal_natCast`,
  `Papers.arxiv_2406_03497.sigmaReal_mul_of_coprime`.
- `Papers.arxiv_2406_03497.divisorRatio`, `Papers.arxiv_2406_03497.divisorRatio_def`,
  `Papers.arxiv_2406_03497.divisorRatio_zero`, `Papers.arxiv_2406_03497.divisorRatio_one`,
  `Papers.arxiv_2406_03497.divisorRatio_nonneg`,
  `Papers.arxiv_2406_03497.divisorRatio_zero_eq_card_divisors`,
  `Papers.arxiv_2406_03497.divisorRatio_one_eq_sigma_div`.
- `Papers.arxiv_2406_03497.posDivisorRange`, `Papers.arxiv_2406_03497.posDivisorRange_def`,
  `Papers.arxiv_2406_03497.mem_posDivisorRange`,
  `Papers.arxiv_2406_03497.one_mem_posDivisorRange`,
  `Papers.arxiv_2406_03497.one_le_of_mem_posDivisorRange`.
- `Papers.arxiv_2406_03497.divisorRatioRat`, `Papers.arxiv_2406_03497.divisorRatioRat_def`,
  `Papers.arxiv_2406_03497.cast_divisorRatioRat`,
  `Papers.arxiv_2406_03497.divisorRatioRat_one_eq_abundancyIndex`,
  `Papers.arxiv_2406_03497.divisorRatio_one_eq_abundancyIndex`.
- `Papers.arxiv_2406_03497.divisorRatio_eq_sum_inv_rpow`,
  `Papers.arxiv_2406_03497.divisorRatio_eq_sum_one_div_rpow`,
  `Papers.arxiv_2406_03497.one_le_divisorRatio`,
  `Papers.arxiv_2406_03497.one_lt_divisorRatio`,
  `Papers.arxiv_2406_03497.divisorRatio_pos`,
  `Papers.arxiv_2406_03497.divisorRatio_dvd_lt`,
  `Papers.arxiv_2406_03497.divisorRatio_mul_of_coprime`,
  `Papers.arxiv_2406_03497.divisorRatio_prime`,
  `Papers.arxiv_2406_03497.divisorRatio_prime_eq_one_add_div`,
  `Papers.arxiv_2406_03497.divisorRatio_mul_prime_of_not_dvd`,
  `Papers.arxiv_2406_03497.divisorRatio_prime_pow_eq_geom_sum`,
  `Papers.arxiv_2406_03497.divisorRatio_prime_pow_eq_sub`,
  `Papers.arxiv_2406_03497.divisorRatio_prime_pow_lt`,
  `Papers.arxiv_2406_03497.divisorRatio_prod_prime_pow`,
  `Papers.arxiv_2406_03497.divisorRatio_eq_prod_primeFactors`,
  `Papers.arxiv_2406_03497.divisorRatio_eq_prod_primeFactors_sub`,
  `Papers.arxiv_2406_03497.divisorRatio_le_prod_primeFactors`,
  `Papers.arxiv_2406_03497.divisorRatio_lt_prod_primeFactors`.

## Source correspondence

- `main.tex` (`arXiv:2406.03497`):
  - Introduction: generalized divisor sum $\sigma_s(n)$, normalized divisor
    function $f_s(n) = \sigma_s(n) / n^s$, positive-integer range $R(f_s)$, specializations
    $s = 0$ and $s = 1$, and rational values for $s \in \mathbb{N}$.
  - Local density: coprime multiplicativity of $\sigma_s$ and $f_s$,
    prime-factorization product formula, and prime-multiple identity
    $f_s(np) = f_s(n) f_s(p) = f_s(n)(1 + p^{-s})$ for $p \nmid n$.
  - Global density: prime-power geometric sum and closed-form difference formula, strict
    prime-power bound $f_s(p^k) < 1 + (p^s - 1)^{-1}$, and Euler-product
    upper bound over prime factors.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_03497

section SigmaReal

/-- The generalized divisor sum $\sigma_s(n) = \sum_{d \mid n} d^s$ for $s \in \mathbb{R}$ and
$n \in \mathbb{N}$, vanishing at $n = 0$. -/
noncomputable def sigmaReal (s : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ) ^ s

/-- Definitional unfolding of `sigmaReal`. -/
theorem sigmaReal_def (s : ℝ) (n : ℕ) :
    sigmaReal s n = ∑ d ∈ n.divisors, (d : ℝ) ^ s :=
  rfl

/-- At $n = 0$, `sigmaReal` vanishes for every real exponent $s$. -/
@[simp, grind =]
theorem sigmaReal_zero (s : ℝ) : sigmaReal s 0 = 0 := by
  simp [sigmaReal]

/-- At $n = 1$, `sigmaReal` equals $1$ for every real exponent $s$. -/
@[simp, grind =]
theorem sigmaReal_one (s : ℝ) : sigmaReal s 1 = 1 := by
  simp [sigmaReal]

/-- For every real exponent $s$ and natural number $n$, `sigmaReal s n` is nonnegative. -/
theorem sigmaReal_nonneg (s : ℝ) (n : ℕ) : 0 ≤ sigmaReal s n :=
  Finset.sum_nonneg fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) s

/-- For every positive natural number $n$ and real exponent $s$, `sigmaReal s n` is positive. -/
theorem sigmaReal_pos {s : ℝ} {n : ℕ} (hn : 0 < n) : 0 < sigmaReal s n := by
  rw [sigmaReal_def]
  have h1 : (1 : ℝ) ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s := by
    simpa using Finset.single_le_sum (fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) s)
      (Nat.one_mem_divisors.mpr hn.ne')
  linarith

/-- At $s = 0$, `sigmaReal 0 n` equals the number of divisors of $n$. -/
theorem sigmaReal_zero_eq_card_divisors (n : ℕ) :
    sigmaReal 0 n = (n.divisors.card : ℝ) := by
  simp [sigmaReal_def]

/-- For a natural number exponent $k$, `sigmaReal (k : ℝ) n` coincides with the cast of
`ArithmeticFunction.sigma k n`. -/
theorem sigmaReal_natCast (k n : ℕ) :
    sigmaReal (k : ℝ) n = ((ArithmeticFunction.sigma k n : ℕ) : ℝ) := by
  rw [sigmaReal_def, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Real.rpow_natCast, Nat.cast_pow]

private lemma divisors_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    (m * n).divisors = (m.divisors ×ˢ n.divisors).image (fun p : ℕ × ℕ ↦ p.1 * p.2) := by
  classical
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hd, hmn⟩
    refine ⟨m.gcd d, n.gcd d, ⟨⟨Nat.gcd_dvd_left m d, left_ne_zero_of_mul hmn⟩,
      ⟨Nat.gcd_dvd_left n d, right_ne_zero_of_mul hmn⟩⟩, ?_⟩
    rw [Nat.gcd_comm m d, Nat.gcd_comm n d]
    exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hd
  · rintro ⟨a, b, ⟨⟨ham, hm⟩, ⟨hbn, hn⟩⟩, rfl⟩
    refine ⟨?_, mul_ne_zero hm hn⟩
    exact ((hcop.coprime_dvd_left ham).coprime_dvd_right hbn).mul_dvd_of_dvd_of_dvd
      (ham.trans (dvd_mul_right m n)) (hbn.trans (dvd_mul_left n m))

/-- Coprime multiplicativity of `sigmaReal`: if $\gcd(m, n) = 1$, then
$\sigma_s(mn) = \sigma_s(m)\sigma_s(n)$. -/
theorem sigmaReal_mul_of_coprime {s : ℝ} {m n : ℕ} (hcop : Nat.Coprime m n) :
    sigmaReal s (m * n) = sigmaReal s m * sigmaReal s n := by
  classical
  simp only [sigmaReal_def, divisors_mul_of_coprime hcop]
  rw [Finset.sum_image, Finset.sum_product, Finset.sum_mul_sum]
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  · intro p hp q hq hpq
    dsimp only at hpq
    simp only [Finset.mem_coe, Finset.mem_product] at hp hq
    have ha1 : p.1 ∣ m := Nat.dvd_of_mem_divisors hp.1
    have hb1 : p.2 ∣ n := Nat.dvd_of_mem_divisors hp.2
    have ha2 : q.1 ∣ m := Nat.dvd_of_mem_divisors hq.1
    have hb2 : q.2 ∣ n := Nat.dvd_of_mem_divisors hq.2
    have h12 : p.1 = q.1 := Nat.dvd_antisymm
      (((hcop.coprime_dvd_left ha1).coprime_dvd_right hb2).dvd_of_dvd_mul_right
        (hpq ▸ dvd_mul_right p.1 p.2))
      (((hcop.coprime_dvd_left ha2).coprime_dvd_right hb1).dvd_of_dvd_mul_right
        (hpq.symm ▸ dvd_mul_right q.1 q.2))
    have h34 : p.2 = q.2 := Nat.dvd_antisymm
      (((hcop.symm.coprime_dvd_left hb1).coprime_dvd_right ha2).dvd_of_dvd_mul_left
        (hpq ▸ dvd_mul_left p.2 p.1))
      (((hcop.symm.coprime_dvd_left hb2).coprime_dvd_right ha1).dvd_of_dvd_mul_left
        (hpq.symm ▸ dvd_mul_left q.2 q.1))
    exact Prod.ext h12 h34

end SigmaReal

section DivisorRatio

/-- The normalized generalized divisor function $f_s(n) = \sigma_s(n) / n^s$ for
$s \in \mathbb{R}$ and $n \in \mathbb{N}$, vanishing at $n = 0$. -/
noncomputable def divisorRatio (s : ℝ) (n : ℕ) : ℝ :=
  sigmaReal s n / (n : ℝ) ^ s

/-- Definitional unfolding of `divisorRatio`. -/
theorem divisorRatio_def (s : ℝ) (n : ℕ) :
    divisorRatio s n = sigmaReal s n / (n : ℝ) ^ s :=
  rfl

/-- At $n = 0$, `divisorRatio` vanishes for every real exponent $s$. -/
@[simp, grind =]
theorem divisorRatio_zero (s : ℝ) : divisorRatio s 0 = 0 := by
  simp [divisorRatio]

/-- At $n = 1$, `divisorRatio` equals $1$ for every real exponent $s$. -/
@[simp, grind =]
theorem divisorRatio_one (s : ℝ) : divisorRatio s 1 = 1 := by
  simp [divisorRatio]

/-- For every real exponent $s$ and natural number $n$, `divisorRatio s n` is nonnegative. -/
theorem divisorRatio_nonneg (s : ℝ) (n : ℕ) : 0 ≤ divisorRatio s n :=
  div_nonneg (sigmaReal_nonneg s n) (Real.rpow_nonneg (Nat.cast_nonneg n) s)

/-- At $s = 0$, `divisorRatio 0 n` equals the number of divisors of $n$. -/
theorem divisorRatio_zero_eq_card_divisors (n : ℕ) :
    divisorRatio 0 n = (n.divisors.card : ℝ) := by
  rw [divisorRatio_def, Real.rpow_zero, div_one, sigmaReal_zero_eq_card_divisors]

/-- At $s = 1$, `divisorRatio 1 n` equals $\sigma_1(n) / n$. -/
theorem divisorRatio_one_eq_sigma_div (n : ℕ) :
    divisorRatio 1 n = ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / (n : ℝ) := by
  rw [divisorRatio_def, Real.rpow_one]
  simpa using congrArg (· / (n : ℝ)) (sigmaReal_natCast 1 n)

/-- The range $R(f_s) = \{f_s(n) : n \ge 1\}$ of the normalized divisor function on positive
natural numbers. -/
def posDivisorRange (s : ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 0 < n ∧ divisorRatio s n = x}

/-- Definitional unfolding of `posDivisorRange`. -/
theorem posDivisorRange_def (s : ℝ) :
    posDivisorRange s = {x : ℝ | ∃ n : ℕ, 0 < n ∧ divisorRatio s n = x} :=
  rfl

/-- Membership characterization for `posDivisorRange`. -/
@[simp, grind =]
theorem mem_posDivisorRange {s x : ℝ} :
    x ∈ posDivisorRange s ↔ ∃ n : ℕ, 0 < n ∧ divisorRatio s n = x :=
  Iff.rfl

/-- For every real exponent $s$, $1 = f_s(1)$ belongs to `posDivisorRange s`. -/
theorem one_mem_posDivisorRange (s : ℝ) : 1 ∈ posDivisorRange s :=
  ⟨1, Nat.one_pos, divisorRatio_one s⟩

/-- Exact rational representation $f_s(n) = \sigma_s(n) / n^s \in \mathbb{Q}$ for a natural
number exponent $s \in \mathbb{N}$. -/
def divisorRatioRat (s n : ℕ) : ℚ :=
  ((ArithmeticFunction.sigma s n : ℕ) : ℚ) / ((n ^ s : ℕ) : ℚ)

/-- Definitional unfolding of `divisorRatioRat`. -/
theorem divisorRatioRat_def (s n : ℕ) :
    divisorRatioRat s n = ((ArithmeticFunction.sigma s n : ℕ) : ℚ) / ((n ^ s : ℕ) : ℚ) :=
  rfl

/-- Casting `divisorRatioRat s n` from $\mathbb{Q}$ to $\mathbb{R}$ recovers
`divisorRatio (s : ℝ) n`. -/
theorem cast_divisorRatioRat (s n : ℕ) :
    ((divisorRatioRat s n : ℚ) : ℝ) = divisorRatio (s : ℝ) n := by
  rw [divisorRatioRat_def, divisorRatio_def, sigmaReal_natCast]
  push_cast
  rw [Real.rpow_natCast]

/-- At $s = 1$, `divisorRatioRat 1 n` coincides with `Nat.abundancyIndex n`. -/
theorem divisorRatioRat_one_eq_abundancyIndex (n : ℕ) :
    divisorRatioRat 1 n = Nat.abundancyIndex n := by
  rw [divisorRatioRat_def, Nat.abundancyIndex, ArithmeticFunction.sigma_apply]
  simp

/-- At $s = 1$, `divisorRatio 1 n` equals the real cast of `Nat.abundancyIndex n`. -/
theorem divisorRatio_one_eq_abundancyIndex (n : ℕ) :
    divisorRatio 1 n = ((Nat.abundancyIndex n : ℚ) : ℝ) := by
  rw [← divisorRatioRat_one_eq_abundancyIndex, cast_divisorRatioRat, Nat.cast_one]

/-- For nonzero $n$, $f_s(n) = \sum_{d \mid n} d^{-s}$. -/
theorem divisorRatio_eq_sum_inv_rpow {s : ℝ} {n : ℕ} (hn : n ≠ 0) :
    divisorRatio s n = ∑ d ∈ n.divisors, (d : ℝ) ^ (-s) := by
  rw [divisorRatio_def, sigmaReal_def, ← Nat.sum_div_divisors, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (Nat.cast_ne_zero.mpr hd_pos.ne'),
    Real.div_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg d) s,
    div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hn_pos s).ne', one_mul,
    ← Real.rpow_neg (Nat.cast_nonneg d) s]

/-- For nonzero $n$, $f_s(n) = \sum_{d \mid n} 1 / d^s$. -/
theorem divisorRatio_eq_sum_one_div_rpow {s : ℝ} {n : ℕ} (hn : n ≠ 0) :
    divisorRatio s n = ∑ d ∈ n.divisors, 1 / (d : ℝ) ^ s := by
  rw [divisorRatio_eq_sum_inv_rpow hn]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg d) s, one_div]

/-- For every positive natural number $n$ and real exponent $s$, $1 \le f_s(n)$. -/
theorem one_le_divisorRatio {s : ℝ} {n : ℕ} (hn : 0 < n) : 1 ≤ divisorRatio s n := by
  rw [divisorRatio_eq_sum_inv_rpow hn.ne']
  simpa using Finset.single_le_sum (fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) (-s))
    (Nat.one_mem_divisors.mpr hn.ne')

/-- Every element of `posDivisorRange s` is at least $1$. -/
theorem one_le_of_mem_posDivisorRange {s x : ℝ} (hx : x ∈ posDivisorRange s) : 1 ≤ x := by
  rcases mem_posDivisorRange.mp hx with ⟨n, hn, rfl⟩
  exact one_le_divisorRatio hn

/-- For every natural number $n > 1$ and real exponent $s$, $1 < f_s(n)$. -/
theorem one_lt_divisorRatio {s : ℝ} {n : ℕ} (hn : 1 < n) : 1 < divisorRatio s n := by
  rw [divisorRatio_eq_sum_inv_rpow (by omega)]
  have hsub : {1} ⊆ n.divisors :=
    Finset.singleton_subset_iff.mpr (Nat.one_mem_divisors.mpr (by omega))
  have hnot : n ∉ ({1} : Finset ℕ) := by simp; omega
  have hlt := Finset.sum_lt_sum_of_subset hsub (Nat.mem_divisors_self n (by omega)) hnot
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-s))
    fun d _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) (-s)
  simpa using hlt

/-- For every positive natural number $n$ and real exponent $s$, $0 < f_s(n)$. -/
theorem divisorRatio_pos {s : ℝ} {n : ℕ} (hn : 0 < n) : 0 < divisorRatio s n :=
  zero_lt_one.trans_le (one_le_divisorRatio hn)

/-- Proper divisibility strictly increases `divisorRatio`: if $0 < m < n$ and $m \mid n$, then
$f_s(m) < f_s(n)$. -/
theorem divisorRatio_dvd_lt {s : ℝ} {m n : ℕ} (hm : 0 < m) (hdvd : m ∣ n) (hlt : m < n) :
    divisorRatio s m < divisorRatio s n := by
  have hn : n ≠ 0 := by omega
  rw [divisorRatio_eq_sum_inv_rpow hm.ne', divisorRatio_eq_sum_inv_rpow hn]
  have hsub : m.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn hdvd
  have hnot : n ∉ m.divisors := fun hmem ↦ (Nat.divisor_le hmem).not_gt hlt
  exact Finset.sum_lt_sum_of_subset hsub (Nat.mem_divisors_self n hn) hnot
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-s))
    fun d _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) (-s)

end DivisorRatio

section MultiplicativityAndPrimePowers

/-- Coprime multiplicativity of `divisorRatio`: if $\gcd(m, n) = 1$, then
$f_s(mn) = f_s(m) f_s(n)$. -/
theorem divisorRatio_mul_of_coprime {s : ℝ} {m n : ℕ} (hcop : Nat.Coprime m n) :
    divisorRatio s (m * n) = divisorRatio s m * divisorRatio s n := by
  simp only [divisorRatio_def, sigmaReal_mul_of_coprime hcop, Nat.cast_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), div_mul_div_comm]

/-- For every prime $p$ and real exponent $s$, $f_s(p) = 1 + p^{-s}$. -/
theorem divisorRatio_prime {s : ℝ} {p : ℕ} (hp : p.Prime) :
    divisorRatio s p = 1 + (p : ℝ) ^ (-s) := by
  rw [divisorRatio_eq_sum_inv_rpow hp.ne_zero, hp.divisors,
    Finset.sum_pair hp.ne_one.symm, Nat.cast_one, Real.one_rpow]

/-- For every prime $p$ and real exponent $s$, $f_s(p) = 1 + 1 / p^s$. -/
theorem divisorRatio_prime_eq_one_add_div {s : ℝ} {p : ℕ} (hp : p.Prime) :
    divisorRatio s p = 1 + 1 / (p : ℝ) ^ s := by
  rw [divisorRatio_prime hp, Real.rpow_neg (Nat.cast_nonneg p) s, one_div]

/-- Multiplying $n$ by a prime $p \nmid n$ multiplies `divisorRatio s n` by $1 + p^{-s}$. -/
theorem divisorRatio_mul_prime_of_not_dvd {s : ℝ} {n p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ n) :
    divisorRatio s (n * p) = divisorRatio s n * (1 + (p : ℝ) ^ (-s)) := by
  rw [divisorRatio_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hndvd).symm,
    divisorRatio_prime hp]

/-- Geometric-sum formula for `divisorRatio` at a prime power:
$f_s(p^k) = \sum_{i=0}^{k} (p^{-s})^i$. -/
theorem divisorRatio_prime_pow_eq_geom_sum {s : ℝ} {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorRatio s (p ^ k) = ∑ i ∈ Finset.range (k + 1), ((p : ℝ) ^ (-s)) ^ i := by
  rw [divisorRatio_eq_sum_inv_rpow (pow_ne_zero k hp.ne_zero), Nat.divisors_prime_pow hp,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow]
  rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) i, ← Real.rpow_natCast (p : ℝ) i,
    ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]

/-- Closed-form difference identity for `divisorRatio` at a prime power $p^k$ when $s > 0$:
$f_s(p^k) = \frac{p^s}{p^s - 1} - \frac{p^{-ks}}{p^s - 1}$. -/
theorem divisorRatio_prime_pow_eq_sub {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorRatio s (p ^ k) =
      (p : ℝ) ^ s / ((p : ℝ) ^ s - 1) - (p : ℝ) ^ (-((k : ℝ) * s)) / ((p : ℝ) ^ s - 1) := by
  rw [divisorRatio_prime_pow_eq_geom_sum hp k]
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hps_gt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp_gt hs
  have hps_ne : (p : ℝ) ^ s ≠ 0 := (zero_lt_one.trans hps_gt).ne'
  have hsub_ne : (p : ℝ) ^ s - 1 ≠ 0 := sub_ne_zero.mpr hps_gt.ne'
  have hr_lt : (p : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg hp_pos.le s]
    exact inv_lt_one_of_one_lt₀ hps_gt
  rw [geom_sum_eq hr_lt.ne, pow_succ, ← Real.rpow_natCast ((p : ℝ) ^ (-s)) k,
    ← Real.rpow_mul hp_pos.le, neg_mul, Real.rpow_neg hp_pos.le s,
    show (-(s * (k : ℝ))) = -((k : ℝ) * s) by ring]
  have h1s : 1 - (p : ℝ) ^ s ≠ 0 := sub_ne_zero.mpr hps_gt.ne
  field_simp
  ring

/-- Strict prime-power upper bound for $s > 0$: $f_s(p^k) < 1 + \frac{1}{p^s - 1}$. -/
theorem divisorRatio_prime_pow_lt {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorRatio s (p ^ k) < 1 + 1 / ((p : ℝ) ^ s - 1) := by
  rw [divisorRatio_prime_pow_eq_sub hs hp k]
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hps_gt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp_gt hs
  have hsub_pos : (0 : ℝ) < (p : ℝ) ^ s - 1 := sub_pos.mpr hps_gt
  have hid : 1 + 1 / ((p : ℝ) ^ s - 1) = (p : ℝ) ^ s / ((p : ℝ) ^ s - 1) := by
    field_simp
    ring
  rw [hid]
  exact sub_lt_self _ (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hp_gt) _) hsub_pos)

/-- Multiplicativity of `divisorRatio` across finite products of distinct prime powers. -/
theorem divisorRatio_prod_prime_pow {s : ℝ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℕ) :
    divisorRatio s (∏ p ∈ S, p ^ f p) = ∏ p ∈ S, divisorRatio s (p ^ f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT,
      ← ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)]
    refine divisorRatio_mul_of_coprime (Nat.Coprime.prod_right fun q hq ↦ ?_)
    have hp : p.Prime := hS p (Finset.mem_insert_self p T)
    have hq' : q.Prime := hS q (Finset.mem_insert_of_mem hq)
    exact ((Nat.coprime_primes hp hq').mpr (fun h ↦ hpT (h ▸ hq))).pow _ _

/-- Prime-factorization product formula for `divisorRatio`: for nonzero $n$,
$f_s(n) = \prod_{p \mid n} f_s(p^{v_p(n)})$. -/
theorem divisorRatio_eq_prod_primeFactors {s : ℝ} {n : ℕ} (hn : n ≠ 0) :
    divisorRatio s n = ∏ p ∈ n.primeFactors, divisorRatio s (p ^ (n.factorization p)) := by
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hn_prod]
  exact divisorRatio_prod_prime_pow (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) n.factorization

/-- Prime-factorization closed-form difference product for `divisorRatio` when $s > 0$ and
$n \ne 0$: $f_s(n) = \prod_{p \mid n} \bigl(\frac{p^s}{p^s - 1} -
\frac{p^{-v_p(n) s}}{p^s - 1}\bigr)$. -/
theorem divisorRatio_eq_prod_primeFactors_sub {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : n ≠ 0) :
    divisorRatio s n = ∏ p ∈ n.primeFactors,
      ((p : ℝ) ^ s / ((p : ℝ) ^ s - 1) -
        (p : ℝ) ^ (-((n.factorization p : ℝ) * s)) / ((p : ℝ) ^ s - 1)) := by
  rw [divisorRatio_eq_prod_primeFactors hn]
  exact Finset.prod_congr rfl fun p hp ↦
    divisorRatio_prime_pow_eq_sub hs (Nat.prime_of_mem_primeFactors hp) (n.factorization p)

/-- Euler-factor upper bound for `divisorRatio` when $s > 0$ and $n \ne 0$:
$f_s(n) \le \prod_{p \mid n} \left(1 + \frac{1}{p^s - 1}\right)$. -/
theorem divisorRatio_le_prod_primeFactors {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : n ≠ 0) :
    divisorRatio s n ≤ ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) ^ s - 1)) := by
  rw [divisorRatio_eq_prod_primeFactors hn]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ divisorRatio_nonneg s _)
    fun p hp ↦ (divisorRatio_prime_pow_lt hs (Nat.prime_of_mem_primeFactors hp) _).le

/-- Strict Euler-factor upper bound for `divisorRatio` when $s > 0$ and $n > 1$:
$f_s(n) < \prod_{p \mid n} \left(1 + \frac{1}{p^s - 1}\right)$. -/
theorem divisorRatio_lt_prod_primeFactors {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 < n) :
    divisorRatio s n < ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) ^ s - 1)) := by
  rw [divisorRatio_eq_prod_primeFactors (by omega)]
  exact Finset.prod_lt_prod_of_nonempty₀
    (fun _ _ ↦ divisorRatio_pos (pow_pos (Nat.Prime.pos (Nat.prime_of_mem_primeFactors ‹_›)) _))
    (fun p hp ↦ divisorRatio_prime_pow_lt hs (Nat.prime_of_mem_primeFactors hp) _)
    (Nat.nonempty_primeFactors.mpr hn)

end MultiplicativityAndPrimePowers

end Papers.arxiv_2406_03497
