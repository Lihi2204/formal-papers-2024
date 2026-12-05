module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Sellers, Roberto Tauraso,
   "Arithmetic properties of MacMahon-type sums of divisors", arXiv:2411.11404,
   https://arxiv.org/abs/2411.11404, DOI: https://doi.org/10.1007/s11139-025-01097-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2411_11404.CoefficientTable

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Divisibility and Congruence Lemmas for MacMahon Table Coefficients

Lucas-theorem and Frobenius divisibility lemmas for the polynomial-expansion coefficients
$c_n(a, t)$ defined in `Papers.arxiv-2411.11404.CoefficientTable`, together with counterexamples
and sharp repairs for misprinted modulus hypotheses in Section 6 of `arXiv:2411.11404`.

## Main declarations

* `Papers.arxiv_2411_11404.three_dvd_macMahonC_one_three_mul_add_one`,
  `Papers.arxiv_2411_11404.nine_dvd_macMahonC_one_three_mul_add_one`:
  divisibility of $c_{3m+1}(1, t)$ by $3$ ($t \not\equiv 1 \pmod 3$) and by $9$ ($t = 3J + 2$).
* `Papers.arxiv_2411_11404.five_dvd_macMahonC_one_of_not_mod_five`,
  `Papers.arxiv_2411_11404.seven_dvd_macMahonC_one_of_not_mod_seven`,
  `Papers.arxiv_2411_11404.eleven_dvd_macMahonC_one_of_not_mod_eleven`:
  Lucas-theorem divisibility of $c_n(1, pJ + p - 1)$ for $p \in \{5, 7, 11\}$.
* `Papers.arxiv_2411_11404.two_dvd_macMahonC_neg_one_pow_two_sub_two`,
  `Papers.arxiv_2411_11404.five_dvd_macMahonC_neg_one_three`:
  characteristic-$2$ and characteristic-$5$ power-series congruences for $c_n(-1, t)$.
* `Papers.arxiv_2411_11404.three_dvd_macMahonC_two_nine_mul_add_four`,
  `Papers.arxiv_2411_11404.three_dvd_macMahonC_two_nine_mul_add_seven`,
  `Papers.arxiv_2411_11404.prime_dvd_macMahonC_two_sq`:
  Lucas-theorem divisibility for $c_n(2, t)$.
* `Papers.arxiv_2411_11404.prime_dvd_macMahonC_neg_two_half_sub_three`,
  `Papers.arxiv_2411_11404.prime_dvd_macMahonC_neg_two_pred`,
  `Papers.arxiv_2411_11404.prime_dvd_macMahonC_neg_two_sq_half_sub_three`,
  `Papers.arxiv_2411_11404.prime_dvd_macMahonC_neg_two_sq_pred`,
  `Papers.arxiv_2411_11404.three_dvd_macMahonC_neg_two_three_mul_add_one`:
  divisibility lemmas for $c_n(-2, t)$ over odd primes and modulo $3$.
* `Papers.arxiv_2411_11404.three_dvd_macMahonC_zero_twenty_seven`:
  divisibility $3 \mid c_n(0, 27J + 26)$ when $n \not\equiv 0, 26 \pmod{27}$.
* `Papers.arxiv_2411_11404.erratum_remark_neg_two_mod_eleven_false`,
  `Papers.arxiv_2411_11404.erratum_neg_two_mod_twenty_five_false`,
  `Papers.arxiv_2411_11404.erratum_neg_two_mod_twenty_five_implication_false`,
  `Papers.arxiv_2411_11404.erratum_neg_two_mod_forty_nine_false`,
  `Papers.arxiv_2411_11404.erratum_neg_two_mod_forty_nine_implication_false`:
  counterexamples disproving the misprinted modulus hypotheses in Section 6 of `arXiv:2411.11404`.

## Source correspondence

Corresponds to the $c_n(a, t)$ divisibility steps in Sections 3–7 of
`main.tex` (`arXiv:2411.11404`):

* Section 3.
* Section 4.
* Section 5.
* Section 6 (`\label{MOm211}`, remark after `\label{MOm211}`).
* Section 7.

## Formalization Notes

1. Remark after `\label{MOm211}` (line 574 of `main.tex`): the
   hypothesis $t \equiv p - 1 \pmod{11}$ is a misprint for $t \equiv p - 1 \pmod{p}$. Counterexample
   at $(p, t, n) = (3, 13, 13)$ (`erratum_remark_neg_two_mod_eleven_false`); repaired statement in
   `prime_dvd_macMahonC_neg_two_pred`.
2. Proof of `\label{MOm225}` (lines 627–628 and 639–640): the conditions $c_n(-2, t) \not\equiv 0
   \pmod{25}$ and $c_n(-2, t) \not\equiv 0 \pmod{49}$ are misprints for $\pmod{5}$ and $\pmod{7}$.
   Counterexamples at $(t, n) = (24, 29)$ and $(48, 55)$ (`erratum_neg_two_mod_twenty_five_false`,
   `erratum_neg_two_mod_twenty_five_implication_false`, `erratum_neg_two_mod_forty_nine_false`,
   `erratum_neg_two_mod_forty_nine_implication_false`); sharp repaired statement in
   `prime_dvd_macMahonC_neg_two_sq_pred`.
-/

@[expose] public section

namespace Papers.arxiv_2411_11404

open PowerSeries

section LucasHelpers

private lemma prime_dvd_choose_of_mod_lt {p n k : ℕ} (hp : p.Prime) (hlt : n % p < k % p) :
    p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div (n := n) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, Int.modEq_zero_iff_dvd] at hmod
  exact Int.natCast_dvd_natCast.mp hmod

private lemma prime_dvd_choose_of_mod_sq_lt {p n k : ℕ} (hp : p.Prime)
    (hlt : n % p < k % p ∨ (n / p) % p < (k / p) % p) : p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hlt with h0 | h1
  · exact prime_dvd_choose_of_mod_lt hp h0
  · have hmod := Choose.choose_modEq_choose_mod_mul_choose_div (n := n) (k := k) (p := p)
    have hdiv : p ∣ (n / p).choose (k / p) := prime_dvd_choose_of_mod_lt hp h1
    rw [Int.modEq_iff_dvd] at hmod
    have hdvd_rhs : (p : ℤ) ∣ ((n % p).choose (k % p) : ℤ) * ((n / p).choose (k / p) : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdiv) _
    have hdvd_lhs : (p : ℤ) ∣ (n.choose k : ℤ) := by
      have := dvd_sub hdvd_rhs hmod
      simpa using this
    exact Int.natCast_dvd_natCast.mp hdvd_lhs

private lemma prime_dvd_choose_of_mod_cube_lt {p n k : ℕ} (hp : p.Prime)
    (hlt : n % p < k % p ∨ (n / p) % p < (k / p) % p ∨ (n / p ^ 2) % p < (k / p ^ 2) % p) :
    p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hlt with h0 | h1 | h2
  · exact prime_dvd_choose_of_mod_lt hp h0
  · exact prime_dvd_choose_of_mod_sq_lt hp (Or.inr h1)
  · have hmod := Choose.choose_modEq_choose_mul_prod_range_choose (n := n) (k := k) (p := p) 2
    have hdiv : p ∣ (n / p ^ 2).choose (k / p ^ 2) := prime_dvd_choose_of_mod_lt hp h2
    rw [Int.modEq_iff_dvd] at hmod
    have hdvd_rhs : (p : ℤ) ∣ ((n / p ^ 2).choose (k / p ^ 2) : ℤ) *
        ∏ i ∈ Finset.range 2, ((n / p ^ i % p).choose (k / p ^ i % p) : ℤ) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdiv) _
    have hdvd_lhs : (p : ℤ) ∣ (n.choose k : ℤ) := by
      have := dvd_sub hdvd_rhs (by simpa using hmod)
      simpa using this
    exact Int.natCast_dvd_natCast.mp hdvd_lhs

private lemma mod_sq_eq_mul_div_add_mod (m p : ℕ) (hp : 0 < p) :
    m % p ^ 2 = (m / p % p) * p + m % p := by
  have h1 := Nat.div_add_mod m p
  have h2 := Nat.div_add_mod (m / p) p
  have h3 : m = p ^ 2 * (m / p / p) + ((m / p % p) * p + m % p) := by
    calc
      m = p * (m / p) + m % p := h1.symm
      _ = p * (p * (m / p / p) + m / p % p) + m % p := by rw [h2]
      _ = _ := by ring
  have hlt : (m / p % p) * p + m % p < p ^ 2 := by
    have ha := Nat.mod_lt (m / p) hp
    have hb := Nat.mod_lt m hp
    nlinarith
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma mod_sq_mul_digits {p x r : ℕ} (hp : 0 < p) (hr : r < p)
    (hm : x % p ^ 2 = p * (p - 1) + r) : x % p = r ∧ (x / p) % p = p - 1 := by
  have hsplit : x = p * (p * (x / p ^ 2) + (p - 1)) + r := by
    conv_lhs => rw [← Nat.div_add_mod x (p ^ 2), hm]
    ring
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hsplit]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · have hq : x / p = p * (x / p ^ 2) + (p - 1) := by
      conv_lhs => rw [hsplit]
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hp zero_lt_one)]

private lemma int_dvd_of_coprime_mul {a : ℕ} {b : ℤ} {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p a) (hdvd : (p : ℤ) ∣ (a : ℤ) * b) : (p : ℤ) ∣ b := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpi.dvd_or_dvd hdvd with ha | hb
  · exfalso
    exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (by
      simpa using dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mp ha) 1))
  · exact hb

private lemma coprime_two_mul_add_one_of_dvd_add_two {p t : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hdvd : p ∣ 2 * t + 3) : Nat.Coprime p (2 * t + 1) := by
  refine hp.coprime_iff_not_dvd.mpr fun h ↦ ?_
  have h2 : p ∣ 2 := by
    obtain ⟨a, ha⟩ := hdvd
    obtain ⟨b, hb⟩ := h
    have hsub : (2 : ℤ) = (p : ℤ) * ((a : ℤ) - b) := by
      have ha' : (2 * t + 3 : ℤ) = p * a := by exact_mod_cast ha
      have hb' : (2 * t + 1 : ℤ) = p * b := by exact_mod_cast hb
      linarith
    exact Int.natCast_dvd_natCast.mp ⟨(a : ℤ) - b, hsub⟩
  exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)

private lemma coprime_two_mul_add_one_of_dvd_succ {p t : ℕ} (hp : p.Prime)
    (hdvd : p ∣ t + 1) : Nat.Coprime p (2 * t + 1) := by
  refine hp.coprime_iff_not_dvd.mpr fun h ↦ ?_
  have h2 : p ∣ 2 * (t + 1) := dvd_mul_of_dvd_right hdvd 2
  have h1 : p ∣ 1 := by
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := h
    have hsub : (1 : ℤ) = (p : ℤ) * ((a : ℤ) - b) := by
      have ha' : (2 * (t + 1) : ℤ) = p * a := by exact_mod_cast ha
      have hb' : (2 * t + 1 : ℤ) = p * b := by exact_mod_cast hb
      linarith
    exact Int.natCast_dvd_natCast.mp ⟨(a : ℤ) - b, hsub⟩
  exact hp.not_dvd_one h1

private lemma prime_dvd_macMahonC_neg_two_of_coprime_mul {p t n : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (2 * t + 1)) (hdvd : p ∣ (2 * n + 1) * Nat.choose (n + t) (2 * t)) :
    (p : ℤ) ∣ macMahonC (-2) t n := by
  have hmul := mul_macMahonC_neg_two t n
  have hdvd_z : (p : ℤ) ∣ ((2 * t + 1 : ℕ) : ℤ) * macMahonC (-2 : ℤ) t n := by
    push_cast
    rw [hmul]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd) _
  exact int_dvd_of_coprime_mul hp hcop hdvd_z

private lemma prime_dvd_macMahonC_sub_two_pred {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (u : ℤ) {t n : ℕ} (ht : t % p = p - 1) (hn0 : n % p ≠ 0) (hnp : n % p ≠ p - 1) :
    (p : ℤ) ∣ macMahonC (u - 2) t n := by
  rw [macMahonC_sub_two]
  refine Finset.dvd_sum fun k _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
  by_cases hkp : k % p = p - 1
  · have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
    have hr0 : 0 < n % p := Nat.pos_of_ne_zero hn0
    have hr_lt : n % p < p - 1 := Nat.lt_of_le_of_ne (by have := Nat.mod_lt n hp.pos; omega) hnp
    have h2k1 : (2 * k + 1) % p = p - 1 := by
      calc
        (2 * k + 1) % p = (2 * (k % p) + 1) % p := by simp [Nat.add_mod, Nat.mul_mod]
        _ = (p + (p - 1)) % p := by rw [hkp, show 2 * (p - 1) + 1 = p + (p - 1) by omega]
        _ = p - 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnk1 : (n + k + 1) % p = n % p := by
      calc
        (n + k + 1) % p = (n % p + (k % p + 1) % p) % p := by simp [Nat.add_mod, add_assoc]
        _ = (n % p + p % p) % p := by rw [hkp, show p - 1 + 1 = p by omega]
        _ = n % p := by simp [Nat.mod_eq_of_lt (Nat.mod_lt n hp.pos)]
    have hnk0 : (n + k) % p = n % p - 1 := by
      calc
        (n + k) % p = (n % p + k % p) % p := Nat.add_mod n k p
        _ = (p + (n % p - 1)) % p := by rw [hkp, show n % p + (p - 1) = p + (n % p - 1) by omega]
        _ = n % p - 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hd1 : p ∣ Nat.choose (n + k + 1) (2 * k + 1) :=
      prime_dvd_choose_of_mod_lt hp (by rw [hnk1, h2k1]; exact hr_lt)
    have hd2 : p ∣ Nat.choose (n + k) (2 * k + 1) :=
      prime_dvd_choose_of_mod_lt hp (by rw [hnk0, h2k1]; omega)
    exact dvd_mul_of_dvd_left (by exact_mod_cast dvd_add hd1 hd2) _
  · have hkt : k % p < t % p := by have := Nat.mod_lt k hp.pos; omega
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (prime_dvd_choose_of_mod_lt hp hkt)) _

end LucasHelpers

section CaseOneCongruences

/-- Divisibility $3 \mid c_{3m + 1}(1, t)$ whenever $t \not\equiv 1 \pmod 3$. -/
theorem three_dvd_macMahonC_one_three_mul_add_one (t m : ℕ) (ht : t % 3 ≠ 1) :
    (3 : ℤ) ∣ macMahonC 1 t (3 * m + 1) := by
  rw [macMahonC_one]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  rcases eq_or_lt_of_le hk.1 with rfl | hlt
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    have hmul := two_mul_add_one_mul_choose_add_choose t (3 * m + 1)
    have hdvd : 3 ∣ (2 * t + 1) * (Nat.choose (3 * m + 1 + t + 1) (2 * t + 1) +
        Nat.choose (3 * m + 1 + t) (2 * t + 1)) := by
      rw [hmul, show 2 * (3 * m + 1) + 1 = 3 * (2 * m + 1) by omega]
      exact dvd_mul_of_dvd_left (dvd_mul_right 3 _) _
    have hcop : Nat.Coprime 3 (2 * t + 1) :=
      Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (by omega)
    exact_mod_cast hcop.dvd_of_dvd_mul_left hdvd
  · have hpow : (3 : ℤ) ∣ (3 : ℤ) ^ (k - t) := dvd_pow_self 3 (by omega)
    exact dvd_mul_of_dvd_right hpow _

/-- Strengthened divisibility $9 \mid c_{3m + 1}(1, 3J + 2)$. -/
theorem nine_dvd_macMahonC_one_three_mul_add_one (J m : ℕ) :
    (9 : ℤ) ∣ macMahonC 1 (3 * J + 2) (3 * m + 1) := by
  rw [macMahonC_one]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  rcases lt_trichotomy k (3 * J + 3) with hlt | heq | hgt
  · have hk_eq : k = 3 * J + 2 := by omega
    subst hk_eq
    rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    have hmul := two_mul_add_one_mul_choose_add_choose (3 * J + 2) (3 * m + 1)
    have hchoose_dvd : 3 ∣ Nat.choose (3 * m + 1 + (3 * J + 2)) (2 * (3 * J + 2)) := by
      have hcop4 : Nat.Coprime 3 (6 * J + 4) :=
        Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (by omega)
      have hdiv3 : 3 ∣ Nat.choose (3 * (m + J + 1)) (6 * J + 4) * (6 * J + 4) := by
        have hmul_eq : Nat.choose (3 * (m + J + 1)) (6 * J + 4) * (6 * J + 4) =
            3 * (m + J + 1) * Nat.choose (3 * (m + J + 1) - 1) (6 * J + 3) := by
          have hadd := Nat.add_one_mul_choose_eq (3 * (m + J + 1) - 1) (6 * J + 3)
          rw [Nat.sub_add_cancel (by omega)] at hadd
          exact hadd.symm
        rw [hmul_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_right 3 _) _
      have h3 := hcop4.dvd_of_dvd_mul_right hdiv3
      simpa [show 3 * m + 1 + (3 * J + 2) = 3 * (m + J + 1) by omega,
        show 2 * (3 * J + 2) = 6 * J + 4 by omega] using h3
    have h9dvd : 9 ∣ (2 * (3 * J + 2) + 1) *
        (Nat.choose (3 * m + 1 + (3 * J + 2) + 1) (2 * (3 * J + 2) + 1) +
          Nat.choose (3 * m + 1 + (3 * J + 2)) (2 * (3 * J + 2) + 1)) := by
      rw [hmul, show 2 * (3 * m + 1) + 1 = 3 * (2 * m + 1) by omega]
      obtain ⟨q, hq⟩ := hchoose_dvd
      rw [hq]
      exact ⟨(2 * m + 1) * q, by ring⟩
    have hcop9 : Nat.Coprime 9 (2 * (3 * J + 2) + 1) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
      exact Nat.Coprime.pow_left 2 (Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (by omega))
    exact_mod_cast hcop9.dvd_of_dvd_mul_left h9dvd
  · subst heq
    rw [show 3 * J + 3 - (3 * J + 2) = 1 by omega, pow_one,
      show 3 * J + 3 = (3 * J + 2) + 1 by omega, Nat.choose_succ_self_right]
    have h9 : (9 : ℤ) ∣ ((3 * J + 2 + 1 : ℕ) : ℤ) * 3 := by
      push_cast
      exact ⟨J + 1, by ring⟩
    simpa [mul_assoc] using dvd_mul_of_dvd_right h9
      ((Nat.choose (3 * m + 1 + (3 * J + 2 + 1) + 1) (2 * (3 * J + 2 + 1) + 1) +
        Nat.choose (3 * m + 1 + (3 * J + 2 + 1)) (2 * (3 * J + 2 + 1) + 1) : ℕ) : ℤ)
  · have hpow : (9 : ℤ) ∣ (3 : ℤ) ^ (k - (3 * J + 2)) := by
      have hle2 : 2 ≤ k - (3 * J + 2) := by omega
      rw [show (9 : ℤ) = (3 : ℤ) ^ 2 by norm_num]
      exact pow_dvd_pow 3 hle2
    exact dvd_mul_of_dvd_right hpow _

/-- Divisibility $5 \mid c_n(1, 5J + 4)$ when $n \not\equiv 0, 4 \pmod 5$. -/
theorem five_dvd_macMahonC_one_of_not_mod_five (J n : ℕ) (hn0 : n % 5 ≠ 0) (hn4 : n % 5 ≠ 4) :
    (5 : ℤ) ∣ macMahonC 1 (5 * J + 4) n := by
  simpa [show (3 - 2 : ℤ) = 1 by norm_num] using
    prime_dvd_macMahonC_sub_two_pred (by decide : Nat.Prime 5) (by decide) 3
      (by omega : (5 * J + 4) % 5 = 5 - 1) hn0 hn4

/-- Divisibility $7 \mid c_n(1, 7J + 6)$ when $n \not\equiv 0, 6 \pmod 7$. -/
theorem seven_dvd_macMahonC_one_of_not_mod_seven (J n : ℕ) (hn0 : n % 7 ≠ 0) (hn6 : n % 7 ≠ 6) :
    (7 : ℤ) ∣ macMahonC 1 (7 * J + 6) n := by
  simpa [show (3 - 2 : ℤ) = 1 by norm_num] using
    prime_dvd_macMahonC_sub_two_pred (by decide : Nat.Prime 7) (by decide) 3
      (by omega : (7 * J + 6) % 7 = 7 - 1) hn0 hn6

/-- Divisibility $11 \mid c_n(1, 11J + 10)$ when $n \not\equiv 0, 10 \pmod{11}$. -/
theorem eleven_dvd_macMahonC_one_of_not_mod_eleven (J n : ℕ) (hn0 : n % 11 ≠ 0)
    (hn10 : n % 11 ≠ 10) : (11 : ℤ) ∣ macMahonC 1 (11 * J + 10) n := by
  simpa [show (3 - 2 : ℤ) = 1 by norm_num] using
    prime_dvd_macMahonC_sub_two_pred (by decide : Nat.Prime 11) (by decide) 3
      (by omega : (11 * J + 10) % 11 = 11 - 1) hn0 hn10

end CaseOneCongruences

section CaseNegOneCongruences

/-- Parity vanishing $2 \mid c_n(-1, 2^J - 2)$ for $J \ge 2$ and $n \equiv 1 \pmod 3$. -/
theorem two_dvd_macMahonC_neg_one_pow_two_sub_two (J n : ℕ) (hJ : 2 ≤ J) (hn : n % 3 = 1) :
    (2 : ℤ) ∣ macMahonC (-1) (2 ^ J - 2) n := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast := map_macMahonC (Int.castRingHom (ZMod 2)) (-1) (2 ^ J - 2) n
  simp only [Int.coe_castRingHom, Int.cast_neg, Int.cast_one] at hcast
  rw [hcast, macMahonC_def]
  have hp2 : 4 ≤ 2 ^ J := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hJ
  have hchar : CharP (ZMod 2)⟦X⟧ 2 := charP_of_injective_ringHom C_injective 2
  have hprime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hsub_add : (1 + C (-1 : ZMod 2) * (X : (ZMod 2)⟦X⟧) + X ^ 2) = 1 + X + X ^ 2 := by
    have hneg1 : (-1 : ZMod 2) = 1 := by
      refine (eq_neg_of_add_eq_zero_right ?_).symm
      exact_mod_cast ZMod.natCast_self 2
    rw [hneg1, map_one, one_mul]
  have hcyc : (1 + (X : (ZMod 2)⟦X⟧)) * (1 + X + X ^ 2) = 1 + X ^ 3 := by
    have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := CharP.cast_eq_zero _ 2
    calc
      (1 + (X : (ZMod 2)⟦X⟧)) * (1 + X + X ^ 2) = 1 + 2 * X + 2 * X ^ 2 + X ^ 3 := by ring
      _ = 1 + X ^ 3 := by rw [h2]; ring
  have hpow2J : (1 + (X : (ZMod 2)⟦X⟧)) ^ (2 ^ J) = 1 + X ^ (2 ^ J) := by
    rw [add_pow_char_pow, one_pow]
  have hpow3 : (1 + (X : (ZMod 2)⟦X⟧) ^ 3) ^ (2 ^ J) = 1 + X ^ (3 * 2 ^ J) := by
    rw [add_pow_char_pow, one_pow, ← pow_mul]
  have hinv_den :
      invOfUnit ((1 + C (-1 : ZMod 2) * (X : (ZMod 2)⟦X⟧) + X ^ 2) ^ (2 ^ J - 2 + 1)) 1 =
        (1 + X + X ^ 2) * (1 + X ^ (2 ^ J)) * invOfUnit (1 + X ^ (3 * 2 ^ J)) 1 := by
    rw [hsub_add]
    have hmul : (1 + (X : (ZMod 2)⟦X⟧) + X ^ 2) ^ (2 ^ J - 2 + 1) *
        ((1 + X + X ^ 2) * (1 + X ^ (2 ^ J)) * invOfUnit (1 + X ^ (3 * 2 ^ J)) 1) = 1 := by
      have hexp : 2 ^ J - 2 + 1 + 1 = 2 ^ J := by omega
      calc
        (1 + (X : (ZMod 2)⟦X⟧) + X ^ 2) ^ (2 ^ J - 2 + 1) *
            ((1 + X + X ^ 2) * (1 + X ^ (2 ^ J)) * invOfUnit (1 + X ^ (3 * 2 ^ J)) 1)
          = ((1 + X + X ^ 2) ^ (2 ^ J - 2 + 1) * (1 + X + X ^ 2)) * (1 + X ^ (2 ^ J)) *
              invOfUnit (1 + X ^ (3 * 2 ^ J)) 1 := by ring
        _ = (1 + X + X ^ 2) ^ (2 ^ J) * (1 + X) ^ (2 ^ J) *
              invOfUnit (1 + X ^ (3 * 2 ^ J)) 1 := by
              rw [← pow_succ, hexp, ← hpow2J]
        _ = ((1 + X) * (1 + X + X ^ 2)) ^ (2 ^ J) * invOfUnit (1 + X ^ (3 * 2 ^ J)) 1 := by
              rw [← mul_pow, mul_comm (1 + X)]
        _ = (1 + X ^ (3 * 2 ^ J)) * invOfUnit (1 + X ^ (3 * 2 ^ J)) 1 := by rw [hcyc, hpow3]
        _ = 1 := mul_invOfUnit _ 1 (by simp [show 3 * 2 ^ J ≠ 0 by omega])
    have h1 := invOfUnit_mul ((1 + (X : (ZMod 2)⟦X⟧) + X ^ 2) ^ (2 ^ J - 2 + 1)) 1 (by simp)
    calc
      invOfUnit ((1 + (X : (ZMod 2)⟦X⟧) + X ^ 2) ^ (2 ^ J - 2 + 1)) 1
        = invOfUnit ((1 + X + X ^ 2) ^ (2 ^ J - 2 + 1)) 1 *
            ((1 + X + X ^ 2) ^ (2 ^ J - 2 + 1) *
              ((1 + X + X ^ 2) * (1 + X ^ (2 ^ J)) * invOfUnit (1 + X ^ (3 * 2 ^ J)) 1)) := by
            rw [hmul, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have h3ne : 3 * 2 ^ J ≠ 0 := by omega
  have hinv_exp : invOfUnit (1 + (X : (ZMod 2)⟦X⟧) ^ (3 * 2 ^ J)) 1 =
      expand (3 * 2 ^ J) h3ne (invOfUnit (1 + X) 1) := by
    have h := congrArg (expand (3 * 2 ^ J) h3ne)
      (mul_invOfUnit (1 + (X : (ZMod 2)⟦X⟧)) 1 (by simp))
    simp only [map_mul, map_add, map_one, expand_X] at h
    have h1 := invOfUnit_mul (1 + (X : (ZMod 2)⟦X⟧) ^ (3 * 2 ^ J)) 1 (by simp [h3ne])
    calc
      invOfUnit (1 + (X : (ZMod 2)⟦X⟧) ^ (3 * 2 ^ J)) 1
        = invOfUnit (1 + X ^ (3 * 2 ^ J)) 1 *
            ((1 + X ^ (3 * 2 ^ J)) * expand (3 * 2 ^ J) h3ne (invOfUnit (1 + X) 1)) := by
            rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have hfull : (X : (ZMod 2)⟦X⟧) ^ (2 ^ J - 2) * (1 + X) *
      invOfUnit ((1 + C (-1 : ZMod 2) * X + X ^ 2) ^ (2 ^ J - 2 + 1)) 1 =
      ((X ^ (2 ^ J - 2) + X ^ (2 ^ J + 1)) +
        (X ^ (2 ^ (J + 1) - 2) + X ^ (2 ^ (J + 1) + 1))) *
        expand (3 * 2 ^ J) h3ne (invOfUnit (1 + X) 1) := by
    rw [hinv_den, hinv_exp]
    have hmul_num :
        (X : (ZMod 2)⟦X⟧) ^ (2 ^ J - 2) * (1 + X) * ((1 + X + X ^ 2) * (1 + X ^ (2 ^ J))) =
          (X ^ (2 ^ J - 2) + X ^ (2 ^ J + 1)) +
            (X ^ (2 ^ (J + 1) - 2) + X ^ (2 ^ (J + 1) + 1)) := by
      calc
        (X : (ZMod 2)⟦X⟧) ^ (2 ^ J - 2) * (1 + X) * ((1 + X + X ^ 2) * (1 + X ^ (2 ^ J)))
          = X ^ (2 ^ J - 2) * (1 + X ^ 3) * (1 + X ^ (2 ^ J)) := by rw [← hcyc]; ring
        _ = X ^ (2 ^ J - 2) + X ^ (2 ^ J - 2) * X ^ 3 +
              X ^ (2 ^ J - 2) * X ^ (2 ^ J) + (X ^ (2 ^ J - 2) * X ^ 3) * X ^ (2 ^ J) := by ring
        _ = (X ^ (2 ^ J - 2) + X ^ (2 ^ J + 1)) +
              (X ^ (2 ^ (J + 1) - 2) + X ^ (2 ^ (J + 1) + 1)) := by
            rw [← pow_add, ← pow_add, ← pow_add,
              show 2 ^ J - 2 + 3 = 2 ^ J + 1 by omega,
              show 2 ^ J - 2 + 2 ^ J = 2 ^ (J + 1) - 2 by rw [pow_succ]; omega,
              show 2 ^ J + 1 + 2 ^ J = 2 ^ (J + 1) + 1 by rw [pow_succ]; omega, add_assoc]
    have hL : (X : (ZMod 2)⟦X⟧) ^ (2 ^ J - 2) * (1 + X) *
        ((1 + X + X ^ 2) * (1 + X ^ (2 ^ J)) * expand (3 * 2 ^ J) h3ne (invOfUnit (1 + X) 1)) =
        ((X : (ZMod 2)⟦X⟧) ^ (2 ^ J - 2) * (1 + X) * ((1 + X + X ^ 2) * (1 + X ^ (2 ^ J)))) *
          expand (3 * 2 ^ J) h3ne (invOfUnit (1 + X) 1) := by ring
    rw [hL, hmul_num]
  have hmod2 : 2 ^ J % 3 = 1 ∨ 2 ^ J % 3 = 2 := by
    have hndvd : ¬ 3 ∣ 2 ^ J := fun h ↦ by
      have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h
      omega
    have := Nat.mod_lt (2 ^ J) (by decide : 0 < 3)
    omega
  have hcoeff0 : ∀ e : ℕ, e % 3 ≠ 1 →
      ((X : (ZMod 2)⟦X⟧) ^ e * expand (3 * 2 ^ J) h3ne (invOfUnit (1 + X) 1)).coeff n = 0 := by
    intro e he
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_expand]
      split_ifs with hdvd
      · exfalso
        have h3dvd : 3 ∣ n - e := dvd_trans ⟨2 ^ J, rfl⟩ hdvd
        have : n % 3 = e % 3 := by omega
        exact he (hn ▸ this.symm)
      · rfl
    · rfl
  have hexp_ne : ∀ r ∈ ({2 ^ J - 2, 2 ^ J + 1, 2 ^ (J + 1) - 2, 2 ^ (J + 1) + 1} : Finset ℕ),
      r % 3 ≠ 1 := by
    intro r hr
    rw [pow_succ] at hr
    rcases hmod2 with h1 | h2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hr <;>
      rcases hr with rfl | rfl | rfl | rfl <;> omega
  rw [hfull, add_mul, add_mul, add_mul, map_add, map_add, map_add,
    hcoeff0 (2 ^ J - 2) (hexp_ne _ (by simp)),
    hcoeff0 (2 ^ J + 1) (hexp_ne _ (by simp)),
    hcoeff0 (2 ^ (J + 1) - 2) (hexp_ne _ (by simp)),
    hcoeff0 (2 ^ (J + 1) + 1) (hexp_ne _ (by simp))]
  simp only [add_zero, smul_zero]

/-- Modulo-$5$ vanishing $5 \mid c_n(-1, 3)$ when $n \bmod 15 \notin \{3, 6, 8, 11\}$. -/
theorem five_dvd_macMahonC_neg_one_three (n : ℕ) (hn : n % 15 ∉ ({3, 6, 8, 11} : Finset ℕ)) :
    (5 : ℤ) ∣ macMahonC (-1) 3 n := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast := map_macMahonC (Int.castRingHom (ZMod 5)) (-1) 3 n
  simp only [Int.coe_castRingHom, Int.cast_neg, Int.cast_one] at hcast
  rw [hcast, macMahonC_def]
  have hchar : CharP (ZMod 5)⟦X⟧ 5 := charP_of_injective_ringHom C_injective 5
  have hprime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcyc : (1 + (X : (ZMod 5)⟦X⟧)) * (1 + C (-1 : ZMod 5) * X + X ^ 2) = 1 + X ^ 3 := by
    simp only [map_neg, map_one]; ring
  have hpow5 : (1 + C (-1 : ZMod 5) * (X : (ZMod 5)⟦X⟧) + X ^ 2) ^ 5 = 1 - X ^ 5 + X ^ 10 := by
    have hsplit : 1 + C (-1 : ZMod 5) * (X : (ZMod 5)⟦X⟧) + X ^ 2 = (1 - X) + X ^ 2 := by
      simp only [map_neg, map_one]; ring
    rw [hsplit, add_pow_char, sub_pow_char, one_pow, ← pow_mul, show 2 * 5 = 10 by norm_num]
  have hcyc5 : (1 - (X : (ZMod 5)⟦X⟧) ^ 5 + X ^ 10) * (1 + X ^ 5) = 1 + X ^ 15 := by ring
  have hinv_den : invOfUnit ((1 + C (-1 : ZMod 5) * (X : (ZMod 5)⟦X⟧) + X ^ 2) ^ (3 + 1)) 1 =
      (1 + C (-1 : ZMod 5) * X + X ^ 2) * (1 + X ^ 5) * invOfUnit (1 + X ^ 15) 1 := by
    have hmul : (1 + C (-1 : ZMod 5) * (X : (ZMod 5)⟦X⟧) + X ^ 2) ^ (3 + 1) *
        ((1 + C (-1 : ZMod 5) * X + X ^ 2) * (1 + X ^ 5) * invOfUnit (1 + X ^ 15) 1) = 1 := by
      calc
        (1 + C (-1 : ZMod 5) * (X : (ZMod 5)⟦X⟧) + X ^ 2) ^ (3 + 1) *
            ((1 + C (-1 : ZMod 5) * X + X ^ 2) * (1 + X ^ 5) * invOfUnit (1 + X ^ 15) 1)
          = ((1 + C (-1 : ZMod 5) * X + X ^ 2) ^ (3 + 1) *
              (1 + C (-1 : ZMod 5) * X + X ^ 2)) * (1 + X ^ 5) *
              invOfUnit (1 + X ^ 15) 1 := by ring
        _ = (1 + C (-1 : ZMod 5) * X + X ^ 2) ^ 5 * (1 + X ^ 5) *
              invOfUnit (1 + X ^ 15) 1 := by rw [← pow_succ]
        _ = (1 + X ^ 15) * invOfUnit (1 + X ^ 15) 1 := by rw [hpow5, hcyc5]
        _ = 1 := mul_invOfUnit _ 1 (by simp)
    have h1 := invOfUnit_mul ((1 + C (-1 : ZMod 5) * (X : (ZMod 5)⟦X⟧) + X ^ 2) ^ (3 + 1)) 1
      (by simp)
    calc
      invOfUnit ((1 + C (-1 : ZMod 5) * (X : (ZMod 5)⟦X⟧) + X ^ 2) ^ (3 + 1)) 1
        = invOfUnit ((1 + C (-1 : ZMod 5) * X + X ^ 2) ^ (3 + 1)) 1 *
            ((1 + C (-1 : ZMod 5) * X + X ^ 2) ^ (3 + 1) *
              ((1 + C (-1 : ZMod 5) * X + X ^ 2) * (1 + X ^ 5) *
                invOfUnit (1 + X ^ 15) 1)) := by
            rw [hmul, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have hinv_exp : invOfUnit (1 + (X : (ZMod 5)⟦X⟧) ^ 15) 1 =
      expand 15 (by decide) (invOfUnit (1 + X) 1) := by
    have h := congrArg (expand 15 (by decide)) (mul_invOfUnit (1 + (X : (ZMod 5)⟦X⟧)) 1 (by simp))
    simp only [map_mul, map_add, map_one, expand_X] at h
    have h1 := invOfUnit_mul (1 + (X : (ZMod 5)⟦X⟧) ^ 15) 1 (by simp)
    calc
      invOfUnit (1 + (X : (ZMod 5)⟦X⟧) ^ 15) 1
        = invOfUnit (1 + X ^ 15) 1 *
            ((1 + X ^ 15) * expand 15 (by decide) (invOfUnit (1 + X) 1)) := by
            rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have hfull : (X : (ZMod 5)⟦X⟧) ^ 3 * (1 + X) *
      invOfUnit ((1 + C (-1 : ZMod 5) * X + X ^ 2) ^ (3 + 1)) 1 =
      (X ^ 3 + X ^ 6 + X ^ 8 + X ^ 11) * expand 15 (by decide) (invOfUnit (1 + X) 1) := by
    rw [hinv_den, hinv_exp]
    have hnum : (X : (ZMod 5)⟦X⟧) ^ 3 * (1 + X) *
        ((1 + C (-1 : ZMod 5) * X + X ^ 2) * (1 + X ^ 5)) = X ^ 3 + X ^ 6 + X ^ 8 + X ^ 11 := by
      calc
        (X : (ZMod 5)⟦X⟧) ^ 3 * (1 + X) * ((1 + C (-1 : ZMod 5) * X + X ^ 2) * (1 + X ^ 5))
          = X ^ 3 * (1 + X ^ 3) * (1 + X ^ 5) := by rw [← hcyc]; ring
        _ = X ^ 3 + X ^ 6 + X ^ 8 + X ^ 11 := by ring
    have hL : (X : (ZMod 5)⟦X⟧) ^ 3 * (1 + X) *
        ((1 + C (-1 : ZMod 5) * X + X ^ 2) * (1 + X ^ 5) *
          expand 15 (by decide) (invOfUnit (1 + X) 1)) =
        ((X : (ZMod 5)⟦X⟧) ^ 3 * (1 + X) *
          ((1 + C (-1 : ZMod 5) * X + X ^ 2) * (1 + X ^ 5))) *
          expand 15 (by decide) (invOfUnit (1 + X) 1) := by ring
    rw [hL, hnum]
  have hcoeff0 : ∀ r ∈ ({3, 6, 8, 11} : Finset ℕ),
      ((X : (ZMod 5)⟦X⟧) ^ r * expand 15 (by decide) (invOfUnit (1 + X) 1)).coeff n = 0 := by
    intro r hr
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · rw [coeff_expand]
      split_ifs with hdvd
      · exfalso
        have hr15 : r < 15 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> omega
        have hmod : n % 15 = r := by obtain ⟨q, hq⟩ := hdvd; omega
        exact hn (hmod ▸ hr)
      · rfl
    · rfl
  rw [hfull, add_mul, add_mul, add_mul, map_add, map_add, map_add,
    hcoeff0 3 (by simp), hcoeff0 6 (by simp), hcoeff0 8 (by simp), hcoeff0 11 (by simp)]
  simp only [add_zero, smul_zero]

end CaseNegOneCongruences

section CaseTwoCongruences

/-- Divisibility $3 \mid c_n(2, 9J + 4)$ when $n \not\equiv 4 \pmod 9$. -/
theorem three_dvd_macMahonC_two_nine_mul_add_four (J n : ℕ) (hn : n % 9 ≠ 4) :
    (3 : ℤ) ∣ macMahonC 2 (9 * J + 4) n := by
  rw [macMahonC_two]
  refine Int.natCast_dvd_natCast.mpr (prime_dvd_choose_of_mod_sq_lt (by decide : Nat.Prime 3) ?_)
  have h1 : (2 * (9 * J + 4)) % 3 = 2 := by omega
  have h2 : (2 * (9 * J + 4) / 3) % 3 = 2 := by omega
  have hdecomp := mod_sq_eq_mul_div_add_mod (n + (9 * J + 4)) 3 (by decide)
  rw [h1, h2]
  by_contra hnot
  push Not at hnot
  have hd0 : (n + (9 * J + 4)) % 3 = 2 := by
    have := Nat.mod_lt (n + (9 * J + 4)) (by decide : 0 < 3); omega
  have hd1 : ((n + (9 * J + 4)) / 3) % 3 = 2 := by
    have := Nat.mod_lt ((n + (9 * J + 4)) / 3) (by decide : 0 < 3); omega
  rw [hd0, hd1] at hdecomp
  norm_num at hdecomp
  omega

/-- Divisibility $3 \mid c_n(2, 9J + 7)$ when $n \not\equiv 1, 7 \pmod 9$. -/
theorem three_dvd_macMahonC_two_nine_mul_add_seven (J n : ℕ) (hn1 : n % 9 ≠ 1) (hn7 : n % 9 ≠ 7) :
    (3 : ℤ) ∣ macMahonC 2 (9 * J + 7) n := by
  rw [macMahonC_two]
  refine Int.natCast_dvd_natCast.mpr (prime_dvd_choose_of_mod_sq_lt (by decide : Nat.Prime 3) ?_)
  have h1 : (2 * (9 * J + 7)) % 3 = 2 := by omega
  have h2 : (2 * (9 * J + 7) / 3) % 3 = 1 := by omega
  have hdecomp := mod_sq_eq_mul_div_add_mod (n + (9 * J + 7)) 3 (by decide)
  rw [h1, h2]
  by_contra hnot
  push Not at hnot
  have hd0 : (n + (9 * J + 7)) % 3 = 2 := by
    have := Nat.mod_lt (n + (9 * J + 7)) (by decide : 0 < 3); omega
  have hd1 : ((n + (9 * J + 7)) / 3) % 3 = 1 ∨ ((n + (9 * J + 7)) / 3) % 3 = 2 := by
    have := Nat.mod_lt ((n + (9 * J + 7)) / 3) (by decide : 0 < 3); omega
  rw [hd0] at hdecomp
  rcases hd1 with hd1 | hd1 <;> rw [hd1] at hdecomp <;> norm_num at hdecomp <;> omega

/-- Divisibility $p \mid c_n(2, t)$ for any odd prime $p$ when
$t \equiv (p^2 - 1)/2 \pmod{p^2}$ and $n \not\equiv (p^2 - 1)/2 \pmod{p^2}$. -/
theorem prime_dvd_macMahonC_two_sq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {t n : ℕ}
    (ht : t % p ^ 2 = (p ^ 2 - 1) / 2) (hn : n % p ^ 2 ≠ (p ^ 2 - 1) / 2) :
    (p : ℤ) ∣ macMahonC 2 t n := by
  rw [macMahonC_two]
  refine Int.natCast_dvd_natCast.mpr (prime_dvd_choose_of_mod_sq_lt hp ?_)
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
  have hp2_ge : 9 ≤ p ^ 2 := by nlinarith
  have hp2_odd : Odd (p ^ 2) := hp_odd.pow
  have h2half : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := by obtain ⟨k, hk⟩ := hp2_odd; omega
  have h2t_mod : (2 * t) % p ^ 2 = p ^ 2 - 1 := by
    calc
      (2 * t) % p ^ 2 = (2 * (t % p ^ 2)) % p ^ 2 := by simp [Nat.mul_mod]
      _ = (p ^ 2 - 1) % p ^ 2 := by rw [ht, h2half]
      _ = p ^ 2 - 1 := Nat.mod_eq_of_lt (by omega)
  have hp2_sub1 : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by omega]
    ring
  obtain ⟨h2t_d0, h2t_d1⟩ := mod_sq_mul_digits hp.pos (by omega : p - 1 < p)
    (h2t_mod.trans hp2_sub1)
  rw [h2t_d0, h2t_d1]
  have hnt_ne : (n + t) % p ^ 2 ≠ p ^ 2 - 1 := by
    intro h
    have hsum : (n % p ^ 2 + (p ^ 2 - 1) / 2) % p ^ 2 = p ^ 2 - 1 := by
      rw [← ht, ← Nat.add_mod, h]
    have hnlt := Nat.mod_lt n (by positivity : 0 < p ^ 2)
    rcases lt_or_ge (n % p ^ 2 + (p ^ 2 - 1) / 2) (p ^ 2) with hlt_p2 | hge_p2
    · rw [Nat.mod_eq_of_lt hlt_p2] at hsum
      exact hn (by omega)
    · have hlt2 : n % p ^ 2 + (p ^ 2 - 1) / 2 - p ^ 2 < p ^ 2 := by omega
      have hmod_sub : (n % p ^ 2 + (p ^ 2 - 1) / 2) % p ^ 2 =
          n % p ^ 2 + (p ^ 2 - 1) / 2 - p ^ 2 := by
        calc
          (n % p ^ 2 + (p ^ 2 - 1) / 2) % p ^ 2
            = (p ^ 2 + (n % p ^ 2 + (p ^ 2 - 1) / 2 - p ^ 2)) % p ^ 2 := by
                rw [Nat.add_sub_cancel' hge_p2]
          _ = n % p ^ 2 + (p ^ 2 - 1) / 2 - p ^ 2 := by
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hmod_sub] at hsum
      omega
  by_contra hnot
  push Not at hnot
  have hd0 : (n + t) % p = p - 1 := by have := Nat.mod_lt (n + t) hp.pos; omega
  have hd1 : ((n + t) / p) % p = p - 1 := by have := Nat.mod_lt ((n + t) / p) hp.pos; omega
  have hmod_p2 := mod_sq_eq_mul_div_add_mod (n + t) p hp.pos
  rw [hd0, hd1, mul_comm (p - 1) p, ← hp2_sub1] at hmod_p2
  exact hnt_ne hmod_p2

end CaseTwoCongruences

section CaseNegTwoCongruences

/-- Divisibility $p \mid c_n(-2, t)$ for odd prime $p$ when $t \equiv (p - 3)/2 \pmod p$
and $n \not\equiv (p - 3)/2, (p + 1)/2 \pmod p$. -/
theorem prime_dvd_macMahonC_neg_two_half_sub_three {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {t n : ℕ} (ht : t % p = (p - 3) / 2) (hn : n % p ≠ (p - 3) / 2 ∧ n % p ≠ (p + 1) / 2) :
    (p : ℤ) ∣ macMahonC (-2) t n := by
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
  have h2half : 2 * ((p - 3) / 2) = p - 3 := by obtain ⟨k, hk⟩ := hp_odd; omega
  have h2mid : 2 * ((p - 1) / 2) = p - 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
  have h2p1 : 2 * ((p + 1) / 2) = p + 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hdvd3 : p ∣ 2 * t + 3 := by
    apply Nat.dvd_of_mod_eq_zero
    calc
      (2 * t + 3) % p = (2 * (t % p) + 3) % p := by simp [Nat.add_mod, Nat.mul_mod]
      _ = p % p := by rw [ht, h2half, show p - 3 + 3 = p by omega]
      _ = 0 := Nat.mod_self p
  have hcop := coprime_two_mul_add_one_of_dvd_add_two hp hp3 hdvd3
  refine prime_dvd_macMahonC_neg_two_of_coprime_mul hp hcop ?_
  by_cases hn_mid : n % p = (p - 1) / 2
  · refine dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ?_) _
    calc
      (2 * n + 1) % p = (2 * (n % p) + 1) % p := by simp [Nat.add_mod, Nat.mul_mod]
      _ = p % p := by rw [hn_mid, h2mid, show p - 1 + 1 = p by omega]
      _ = 0 := Nat.mod_self p
  · refine dvd_mul_of_dvd_right (prime_dvd_choose_of_mod_lt hp ?_) _
    have h2t_mod : (2 * t) % p = p - 3 := by
      calc
        (2 * t) % p = (2 * (t % p)) % p := by simp [Nat.mul_mod]
        _ = (p - 3) % p := by rw [ht, h2half]
        _ = p - 3 := Nat.mod_eq_of_lt (by omega)
    have hnt_mod : (n + t) % p = (n % p + (p - 3) / 2) % p := by
      calc
        (n + t) % p = (n % p + t % p) % p := Nat.add_mod n t p
        _ = (n % p + (p - 3) / 2) % p := by rw [ht]
    rw [h2t_mod, hnt_mod]
    have hn_lt := Nat.mod_lt n hp.pos
    rcases lt_or_ge (n % p + (p - 3) / 2) p with hlt_p | hge_p
    · rw [Nat.mod_eq_of_lt hlt_p]
      omega
    · have hlt2 : n % p + (p - 3) / 2 - p < p := by omega
      have hmod_sub : (n % p + (p - 3) / 2) % p = n % p + (p - 3) / 2 - p := by
        calc
          (n % p + (p - 3) / 2) % p = (p + (n % p + (p - 3) / 2 - p)) % p := by
            rw [Nat.add_sub_cancel' hge_p]
          _ = n % p + (p - 3) / 2 - p := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hmod_sub]
      omega

/-- Divisibility $p \mid c_n(-2, t)$ for any odd prime $p$ when $t \equiv p - 1 \pmod p$
and $n \not\equiv 0, p - 1 \pmod p$. -/
theorem prime_dvd_macMahonC_neg_two_pred {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {t n : ℕ}
    (ht : t % p = p - 1) (hn : n % p ≠ 0 ∧ n % p ≠ p - 1) :
    (p : ℤ) ∣ macMahonC (-2) t n := by
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
  have hdvd1 : p ∣ t + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    calc
      (t + 1) % p = (t % p + 1) % p := by simp [Nat.add_mod]
      _ = p % p := by rw [ht, show p - 1 + 1 = p by omega]
      _ = 0 := Nat.mod_self p
  have hcop := coprime_two_mul_add_one_of_dvd_succ hp hdvd1
  refine prime_dvd_macMahonC_neg_two_of_coprime_mul hp hcop (dvd_mul_of_dvd_right ?_ _)
  refine prime_dvd_choose_of_mod_lt hp ?_
  have h2t_mod : (2 * t) % p = p - 2 := by
    calc
      (2 * t) % p = (2 * (t % p)) % p := by simp [Nat.mul_mod]
      _ = (p + (p - 2)) % p := by rw [ht, show 2 * (p - 1) = p + (p - 2) by omega]
      _ = p - 2 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hn_lt := Nat.mod_lt n hp.pos
  have hnt_mod : (n + t) % p = n % p - 1 := by
    calc
      (n + t) % p = (n % p + t % p) % p := Nat.add_mod n t p
      _ = (p + (n % p - 1)) % p := by rw [ht, show n % p + (p - 1) = p + (n % p - 1) by omega]
      _ = n % p - 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [h2t_mod, hnt_mod]
  omega

/-- Divisibility $p \mid c_n(-2, t)$ for any odd prime $p$ when
$t \equiv (p^2 - 3)/2 \pmod{p^2}$ and $n \not\equiv (p^2 - 3)/2, (p^2 + 1)/2 \pmod{p^2}$. -/
theorem prime_dvd_macMahonC_neg_two_sq_half_sub_three {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {t n : ℕ} (ht : t % p ^ 2 = (p ^ 2 - 3) / 2)
    (hn : n % p ^ 2 ≠ (p ^ 2 - 3) / 2 ∧ n % p ^ 2 ≠ (p ^ 2 + 1) / 2) :
    (p : ℤ) ∣ macMahonC (-2) t n := by
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
  have hp2_ge : 9 ≤ p ^ 2 := by nlinarith
  have hp2_odd : Odd (p ^ 2) := hp_odd.pow
  have h2half : 2 * ((p ^ 2 - 3) / 2) = p ^ 2 - 3 := by obtain ⟨k, hk⟩ := hp2_odd; omega
  have h2mid : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := by obtain ⟨k, hk⟩ := hp2_odd; omega
  have h2p1 : 2 * ((p ^ 2 + 1) / 2) = p ^ 2 + 1 := by obtain ⟨k, hk⟩ := hp2_odd; omega
  have hdvd3_p2 : p ^ 2 ∣ 2 * t + 3 := by
    apply Nat.dvd_of_mod_eq_zero
    calc
      (2 * t + 3) % p ^ 2 = (2 * (t % p ^ 2) + 3) % p ^ 2 := by simp [Nat.add_mod, Nat.mul_mod]
      _ = p ^ 2 % p ^ 2 := by rw [ht, h2half, show p ^ 2 - 3 + 3 = p ^ 2 by omega]
      _ = 0 := Nat.mod_self (p ^ 2)
  have hcop := coprime_two_mul_add_one_of_dvd_add_two hp hp3
    (dvd_trans (dvd_pow_self p two_ne_zero) hdvd3_p2)
  refine prime_dvd_macMahonC_neg_two_of_coprime_mul hp hcop ?_
  by_cases hn_mid : n % p ^ 2 = (p ^ 2 - 1) / 2
  · refine dvd_mul_of_dvd_left (dvd_trans (dvd_pow_self p two_ne_zero) ?_) _
    apply Nat.dvd_of_mod_eq_zero
    calc
      (2 * n + 1) % p ^ 2 = (2 * (n % p ^ 2) + 1) % p ^ 2 := by simp [Nat.add_mod, Nat.mul_mod]
      _ = p ^ 2 % p ^ 2 := by rw [hn_mid, h2mid, show p ^ 2 - 1 + 1 = p ^ 2 by omega]
      _ = 0 := Nat.mod_self (p ^ 2)
  · refine dvd_mul_of_dvd_right (prime_dvd_choose_of_mod_sq_lt hp ?_) _
    have h2t_mod : (2 * t) % p ^ 2 = p ^ 2 - 3 := by
      calc
        (2 * t) % p ^ 2 = (2 * (t % p ^ 2)) % p ^ 2 := by simp [Nat.mul_mod]
        _ = (p ^ 2 - 3) % p ^ 2 := by rw [ht, h2half]
        _ = p ^ 2 - 3 := Nat.mod_eq_of_lt (by omega)
    have hp2_sub3 : p ^ 2 - 3 = p * (p - 1) + (p - 3) := by
      have hp2_3 : 3 ≤ p ^ 2 := by omega
      zify [show 1 ≤ p by omega, hp3, hp2_3]
      ring
    obtain ⟨h2t_d0, h2t_d1⟩ := mod_sq_mul_digits hp.pos (by omega : p - 3 < p)
      (h2t_mod.trans hp2_sub3)
    rw [h2t_d0, h2t_d1]
    by_contra hnot
    push Not at hnot
    have hmd1 : (n + t) / p % p = p - 1 := by have := Nat.mod_lt ((n + t) / p) hp.pos; omega
    have hmod_p2 := mod_sq_eq_mul_div_add_mod (n + t) p hp.pos
    rw [hmd1] at hmod_p2
    have hlt_p : (n + t) % p < p := Nat.mod_lt (n + t) hp.pos
    have hrange_p2 : p ^ 2 - 3 ≤ (n + t) % p ^ 2 ∧ (n + t) % p ^ 2 < p ^ 2 := by
      rw [hmod_p2]
      constructor
      · have hp2_3 : 3 ≤ p ^ 2 := by omega
        have hle_rem : p - 3 ≤ (n + t) % p := by omega
        calc
          p ^ 2 - 3 = (p - 1) * p + (p - 3) := by rw [hp2_sub3, mul_comm]
          _ ≤ (p - 1) * p + (n + t) % p := Nat.add_le_add_left hle_rem _
      · calc
          (p - 1) * p + (n + t) % p < (p - 1) * p + p := Nat.add_lt_add_left hlt_p _
          _ = p ^ 2 := by zify [show 1 ≤ p by omega]; ring
    have hnt_mod : (n + t) % p ^ 2 = (n % p ^ 2 + (p ^ 2 - 3) / 2) % p ^ 2 := by
      rw [Nat.add_mod, ht]
    have hn_lt := Nat.mod_lt n (by positivity : 0 < p ^ 2)
    rcases lt_or_ge (n % p ^ 2 + (p ^ 2 - 3) / 2) (p ^ 2) with hlt_p2 | hge_p2
    · rw [hnt_mod, Nat.mod_eq_of_lt hlt_p2] at hrange_p2
      omega
    · have hlt2 : n % p ^ 2 + (p ^ 2 - 3) / 2 - p ^ 2 < p ^ 2 := by omega
      have hsub_mod : (n % p ^ 2 + (p ^ 2 - 3) / 2) % p ^ 2 =
          n % p ^ 2 + (p ^ 2 - 3) / 2 - p ^ 2 := by
        calc
          (n % p ^ 2 + (p ^ 2 - 3) / 2) % p ^ 2
            = (p ^ 2 + (n % p ^ 2 + (p ^ 2 - 3) / 2 - p ^ 2)) % p ^ 2 := by
                rw [Nat.add_sub_cancel' hge_p2]
          _ = n % p ^ 2 + (p ^ 2 - 3) / 2 - p ^ 2 := by
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hnt_mod, hsub_mod] at hrange_p2
      omega

/-- Divisibility $p \mid c_n(-2, t)$ for any odd prime $p$ when
$t \equiv p^2 - 1 \pmod{p^2}$ and $n \not\equiv 0, p^2 - 1 \pmod{p^2}$. -/
theorem prime_dvd_macMahonC_neg_two_sq_pred {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {t n : ℕ}
    (ht : t % p ^ 2 = p ^ 2 - 1) (hn : n % p ^ 2 ≠ 0 ∧ n % p ^ 2 ≠ p ^ 2 - 1) :
    (p : ℤ) ∣ macMahonC (-2) t n := by
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
  have hp2_ge : 9 ≤ p ^ 2 := by nlinarith
  have hdvd1_p2 : p ^ 2 ∣ t + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    calc
      (t + 1) % p ^ 2 = (t % p ^ 2 + 1) % p ^ 2 := by simp [Nat.add_mod]
      _ = p ^ 2 % p ^ 2 := by rw [ht, show p ^ 2 - 1 + 1 = p ^ 2 by omega]
      _ = 0 := Nat.mod_self (p ^ 2)
  have hcop := coprime_two_mul_add_one_of_dvd_succ hp
    (dvd_trans (dvd_pow_self p two_ne_zero) hdvd1_p2)
  refine prime_dvd_macMahonC_neg_two_of_coprime_mul hp hcop (dvd_mul_of_dvd_right ?_ _)
  refine prime_dvd_choose_of_mod_sq_lt hp ?_
  have h2t_mod : (2 * t) % p ^ 2 = p ^ 2 - 2 := by
    calc
      (2 * t) % p ^ 2 = (2 * (t % p ^ 2)) % p ^ 2 := by simp [Nat.mul_mod]
      _ = (p ^ 2 + (p ^ 2 - 2)) % p ^ 2 := by
            rw [ht, show 2 * (p ^ 2 - 1) = p ^ 2 + (p ^ 2 - 2) by omega]
      _ = p ^ 2 - 2 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hp2_sub2 : p ^ 2 - 2 = p * (p - 1) + (p - 2) := by
    have hp2_2 : 2 ≤ p ^ 2 := by omega
    zify [show 1 ≤ p by omega, show 2 ≤ p by omega, hp2_2]
    ring
  obtain ⟨h2t_d0, h2t_d1⟩ := mod_sq_mul_digits hp.pos (by omega : p - 2 < p)
    (h2t_mod.trans hp2_sub2)
  rw [h2t_d0, h2t_d1]
  have hn_lt := Nat.mod_lt n (by positivity : 0 < p ^ 2)
  have hn_pos : 1 ≤ n % p ^ 2 := Nat.pos_of_ne_zero hn.1
  have hnt_mod : (n + t) % p ^ 2 = n % p ^ 2 - 1 := by
    calc
      (n + t) % p ^ 2 = (n % p ^ 2 + t % p ^ 2) % p ^ 2 := Nat.add_mod n t (p ^ 2)
      _ = (p ^ 2 + (n % p ^ 2 - 1)) % p ^ 2 := by
            rw [ht, show n % p ^ 2 + (p ^ 2 - 1) = p ^ 2 + (n % p ^ 2 - 1) by omega]
      _ = n % p ^ 2 - 1 := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hnt_lt : (n + t) % p ^ 2 < p ^ 2 - 2 := by omega
  by_contra hnot
  push Not at hnot
  have hmd1 : (n + t) / p % p = p - 1 := by have := Nat.mod_lt ((n + t) / p) hp.pos; omega
  have hmod_p2 := mod_sq_eq_mul_div_add_mod (n + t) p hp.pos
  rw [hmd1] at hmod_p2
  have hge_p2 : p ^ 2 - 2 ≤ (n + t) % p ^ 2 := by
    rw [hmod_p2]
    have hle_rem : p - 2 ≤ (n + t) % p := by omega
    calc
      p ^ 2 - 2 = (p - 1) * p + (p - 2) := by rw [hp2_sub2, mul_comm]
      _ ≤ (p - 1) * p + (n + t) % p := Nat.add_le_add_left hle_rem _
  omega

/-- Divisibility $3 \mid c_n(-2, t)$ when $t \equiv 0, 2 \pmod 3$ and $n \equiv 1 \pmod 3$. -/
theorem three_dvd_macMahonC_neg_two_three_mul_add_one {t n : ℕ}
    (ht : t % 3 = 0 ∨ t % 3 = 2) (hn : n % 3 = 1) : (3 : ℤ) ∣ macMahonC (-2) t n := by
  have hcop : Nat.Coprime 3 (2 * t + 1) :=
    Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (by omega)
  have hdvd : 3 ∣ (2 * n + 1) * Nat.choose (n + t) (2 * t) :=
    dvd_mul_of_dvd_left ⟨2 * (n / 3) + 1, by omega⟩ _
  exact prime_dvd_macMahonC_neg_two_of_coprime_mul (by decide : Nat.Prime 3) hcop hdvd

end CaseNegTwoCongruences

section CaseZeroAndErrata

/-- Divisibility $3 \mid c_n(0, 27J + 26)$ when $n \not\equiv 0, 26 \pmod{27}$. -/
theorem three_dvd_macMahonC_zero_twenty_seven (J n : ℕ) (hn : n % 27 ≠ 0 ∧ n % 27 ≠ 26) :
    (3 : ℤ) ∣ macMahonC 0 (27 * J + 26) n := by
  rw [macMahonC_zero, Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr ?_) _
  refine prime_dvd_choose_of_mod_cube_lt (by decide : Nat.Prime 3) ?_
  set m := (n + (27 * J + 26)) / 2
  have hm27 : m % 27 ≠ 26 := by
    intro h
    have hdiv2 : n + (27 * J + 26) = 2 * m ∨ n + (27 * J + 26) = 2 * m + 1 := by omega
    rcases hdiv2 with h2 | h2 <;> omega
  have ht0 : (27 * J + 26) % 3 = 2 := by omega
  have ht1 : ((27 * J + 26) / 3) % 3 = 2 := by omega
  have ht2 : ((27 * J + 26) / 3 ^ 2) % 3 = 2 := by omega
  rw [ht0, ht1, ht2]
  have hm9 := mod_sq_eq_mul_div_add_mod m 3 (by decide)
  have hm27_d : m % 27 = (m / 9 % 3) * 9 + (m / 3 % 3) * 3 + m % 3 := by
    have hm_div : m = 27 * (m / 27) + m % 27 := (Nat.div_add_mod m 27).symm
    have h9_div : m / 9 = 3 * (m / 27) + m / 9 % 3 := by omega
    omega
  by_contra hnot
  push Not at hnot
  have hd0 : m % 3 = 2 := by have := Nat.mod_lt m (by decide : 0 < 3); omega
  have hd1 : (m / 3) % 3 = 2 := by have := Nat.mod_lt (m / 3) (by decide : 0 < 3); omega
  have hd2 : (m / 3 ^ 2) % 3 = 2 := by have := Nat.mod_lt (m / 3 ^ 2) (by decide : 0 < 3); omega
  rw [show (3 ^ 2 : ℕ) = 9 by norm_num] at hd2
  rw [hd0, hd1, hd2] at hm27_d
  norm_num at hm27_d
  exact hm27 hm27_d

/-- Counterexample refuting the modulo-$11$ condition on $t$ for arbitrary odd primes $p$
witnessed at `p = 3`, `t = 13`, `n = 13`. -/
theorem erratum_remark_neg_two_mod_eleven_false :
    ¬ (∀ p : ℕ, p.Prime → Odd p → ∀ t n : ℕ, t % 11 = (p - 1) % 11 →
      ¬ (p : ℤ) ∣ macMahonC (-2) t n → n % p = 0 ∨ n % p = p - 1) := by
  intro h
  have h3 := h 3 (by decide) (by decide) 13 13 (by decide) (by
    rw [macMahonC_self]
    decide)
  omega

/-- Concrete non-divisibility witness $25 \nmid c_{29}(-2, 24)$. -/
theorem erratum_neg_two_mod_twenty_five_false : ¬ (25 : ℤ) ∣ macMahonC (-2) 24 29 := by
  intro h
  have hmul := mul_macMahonC_neg_two 24 29
  have hdvd : (25 : ℤ) ∣ (49 : ℤ) * macMahonC (-2 : ℤ) 24 29 := dvd_mul_of_dvd_right h _
  norm_num at hmul
  rw [hmul] at hdvd
  have hval : Int.negOnePow 53 * (59 * (Nat.choose 53 48 : ℤ)) = -(59 * 2869685) := by
    have hc : Nat.choose 53 48 = 2869685 := by
      rw [← Nat.choose_symm (by decide : 48 ≤ 53), Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
    rw [hc, show Int.negOnePow 53 = -1 by decide]
    norm_num
  rw [hval] at hdvd
  norm_num at hdvd

/-- Refutation of the universal modulo-$25$ implication $t \equiv 24 \pmod{25} \implies
(25 \nmid c_n(-2, t) \implies n \equiv 0, 24 \pmod{25})$, witnessed at $(t, n) = (24, 29)$. -/
theorem erratum_neg_two_mod_twenty_five_implication_false :
    ¬ (∀ t n : ℕ, t % 25 = 24 → ¬ (25 : ℤ) ∣ macMahonC (-2) t n →
      n % 25 = 0 ∨ n % 25 = 24) := by
  intro h
  have h29 := h 24 29 (by decide) erratum_neg_two_mod_twenty_five_false
  omega

/-- Concrete non-divisibility witness $49 \nmid c_{55}(-2, 48)$. -/
theorem erratum_neg_two_mod_forty_nine_false : ¬ (49 : ℤ) ∣ macMahonC (-2) 48 55 := by
  intro h
  have hmul := mul_macMahonC_neg_two 48 55
  have hdvd : (49 : ℤ) ∣ (97 : ℤ) * macMahonC (-2 : ℤ) 48 55 := dvd_mul_of_dvd_right h _
  norm_num at hmul
  rw [hmul] at hdvd
  have hval : Int.negOnePow 103 * (111 * (Nat.choose 103 96 : ℤ)) = -(111 * 19813501785) := by
    have hc : Nat.choose 103 96 = 19813501785 := by
      rw [← Nat.choose_symm (by decide : 96 ≤ 103), Nat.choose_eq_descFactorial_div_factorial]
      norm_num [Nat.descFactorial_succ, Nat.factorial_succ]
    rw [hc, show Int.negOnePow 103 = -1 by decide]
    norm_num
  rw [hval] at hdvd
  norm_num at hdvd

/-- Refutation of the universal modulo-$49$ implication $t \equiv 48 \pmod{49} \implies
(49 \nmid c_n(-2, t) \implies n \equiv 0, 48 \pmod{49})$, witnessed at $(t, n) = (48, 55)$. -/
theorem erratum_neg_two_mod_forty_nine_implication_false :
    ¬ (∀ t n : ℕ, t % 49 = 48 → ¬ (49 : ℤ) ∣ macMahonC (-2) t n →
      n % 49 = 0 ∨ n % 49 = 48) := by
  intro h
  have h55 := h 48 55 (by decide) erratum_neg_two_mod_forty_nine_false
  omega

end CaseZeroAndErrata

end Papers.arxiv_2411_11404
