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

public import Papers.arxiv_2411_11404.CoefficientTable

import PaperLib.Combinatorics.Enumerative.ColoredPartitionCongruence
import PaperLib.Combinatorics.Overpartition.AlmostRegular
import PaperLib.NumberTheory.ModularForms.LevelOneCongruence
import Papers.arxiv_2411_11404.AppendixModFive
import Papers.arxiv_2411_11404.CoefficientCongruences
import Papers.arxiv_2411_11404.CongruencesCaseTwoNegTwoZero
import Papers.arxiv_2411_11404.ProductIdentity

/-!
# MacMahon-Type Congruences for $a = 1$ and $a = -1$

Formalization of all arithmetic congruence families for $a = 1$ and $a = -1$ in Sections 3 and 4
of `main.tex` (`arXiv:2411.11404`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (in `Papers.arxiv_2411_11404`)

* `macMahonCoeff_one_three_mul_add_three_three_mul_add_one`,
  `macMahonCoeff_one_three_mul_add_two_three_mul_add_one`:
  $MO(1, 3J + 3; 3N + 1) \equiv MO(1, 3J + 2; 3N + 1) \equiv 0 \pmod{3}$.
* `macMahonCoeff_one_three_mul_add_two_three_mul_add_one_mod_nine`:
  $MO(1, 3J + 2; 3N + 1) \equiv 0 \pmod{9}$.
* `macMahonCoeff_one_five_mul_add_four_five_mul_add_two`,
  `macMahonCoeff_one_seven_mul_add_six_seven_mul_add_one`,
  `macMahonCoeff_one_eleven_mul_add_ten_eleven_mul_add_seven`:
  congruences modulo $5$, $7$, and $11$ for $a = 1$.
* `macMahonCoeff_neg_one_three_mul_add_two`:
  parity congruence $MO(-1, t; 3N + 2) \equiv 0 \pmod{2}$ for all $t, N \in \mathbb{N}$
  (generalizing the $t \ge 1$ statement in the source).
* `macMahonCoeff_neg_one_pow_two_sub_two_three_mul_add_two`:
  $MO(-1, 2^J - 2; 3N + 2) \equiv 0 \pmod{4}$ for $J \ge 2$.
* `macMahonCoeff_neg_one_three_fifteen_mul_add_thirteen`:
  isolated modulo-$5$ congruence $MO(-1, 3; 15N + 13) \equiv 0 \pmod{5}$.
* `macMahonCoeff_neg_one_nine_mul_add_four_twenty_seven_mul_add_nine`,
  `macMahonCoeff_neg_one_nine_mul_add_seven_twenty_seven_mul`:
  modulo-$3$ congruences for $a = -1$ via $MO(-1, t; n) \equiv MO(2, t; n) \pmod{3}$.

## Source correspondence

* Section 3:
  `macMahonCoeff_one_three_mul_add_three_three_mul_add_one`,
  `macMahonCoeff_one_three_mul_add_two_three_mul_add_one`,
  `macMahonCoeff_one_three_mul_add_two_three_mul_add_one_mod_nine`,
  `macMahonCoeff_one_five_mul_add_four_five_mul_add_two`,
  `macMahonCoeff_one_seven_mul_add_six_seven_mul_add_one`,
  `macMahonCoeff_one_eleven_mul_add_ten_eleven_mul_add_seven`.
* Section 4:
  `macMahonCoeff_neg_one_three_mul_add_two`,
  `macMahonCoeff_neg_one_pow_two_sub_two_three_mul_add_two`,
  `macMahonCoeff_neg_one_three_fifteen_mul_add_thirteen`,
  `macMahonCoeff_neg_one_nine_mul_add_four_twenty_seven_mul_add_nine`,
  `macMahonCoeff_neg_one_nine_mul_add_seven_twenty_seven_mul`.

## Formalization Notes

None in these sections (`macMahonCoeff_neg_one_three_mul_add_two` omits the redundant $1 \le t$
assumption, strictly generalizing the paper's `1 ≤ t` statement).
-/

public section

namespace Papers.arxiv_2411_11404

section SharedHelpers

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma tri_mod_eq_mod_of_odd {M : ℕ} (hM : Odd M) (n : ℕ) :
    (n * (n + 1) / 2) % M = ((n % M) * (n % M + 1) / 2) % M := by
  set q := n / M
  set r := n % M
  have h2dvd : 2 ∣ q * (M * q + 2 * r + 1) := by
    obtain ⟨a, ha⟩ := hM
    rcases Nat.even_or_odd' q with ⟨b, hq | hq⟩
    · exact ⟨b * (M * (2 * b) + 2 * r + 1), by rw [hq]; ring⟩
    · exact ⟨(2 * b + 1) * (2 * a * b + a + b + r + 1), by rw [hq, ha]; ring⟩
  obtain ⟨k, hk⟩ := h2dvd
  have h1 := two_mul_tri_nat n
  have h2 := two_mul_tri_nat r
  have hn : n = M * q + r := (Nat.div_add_mod n M).symm
  have htri : n * (n + 1) / 2 = M * k + r * (r + 1) / 2 := by
    have hmul : 2 * (n * (n + 1) / 2) = 2 * (M * k + r * (r + 1) / 2) := by
      have hstep : 2 * (n * (n + 1) / 2) = M * (2 * k) + r * (r + 1) := by
        calc 2 * (n * (n + 1) / 2)
            = (M * q + r) * (M * q + r + 1) := by rw [h1, hn]
          _ = M * (q * (M * q + 2 * r + 1)) + r * (r + 1) := by ring
          _ = M * (2 * k) + r * (r + 1) := by rw [hk]
      linarith [hstep, h2]
    omega
  rw [htri, Nat.mul_add_mod]

private lemma tri_mod_of_mod_eq {M r a n : ℕ} (hM : Odd M) (hn : n % M = r)
    (hr : (r * (r + 1) / 2) % M = a) : (n * (n + 1) / 2) % M = a := by
  rw [tri_mod_eq_mod_of_odd hM n, hn, hr]

private lemma tri_mod_three_of_ne_one {n : ℕ} (hn : n % 3 ≠ 1) :
    n * (n + 1) / 2 % 3 = 0 := by
  rcases show n % 3 = 0 ∨ n % 3 = 2 by omega with h | h <;>
    exact tri_mod_of_mod_eq (by decide : Odd 3) h (by decide)

private lemma tri_mod_three_of_eq_one {n : ℕ} (hn : n % 3 = 1) :
    n * (n + 1) / 2 % 3 = 1 :=
  tri_mod_of_mod_eq (by decide : Odd 3) hn (by decide)

private lemma int_dvd_of_nat_modEq {p n : ℕ} (h : n ≡ 0 [MOD p]) : (p : ℤ) ∣ (n : ℤ) :=
  Int.natCast_dvd_natCast.mpr (Nat.modEq_zero_iff_dvd.mp h)

end SharedHelpers

section SectionThreeCaseOne

private lemma macMahonCoeff_one_three_mul_add_one_of_not_mod_three (t N : ℕ) (ht : t % 3 ≠ 1) :
    macMahonCoeff 1 t (3 * N + 1) ≡ 0 [ZMOD 3] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_one_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  have hp2 : p.2 % 3 = 1 := by
    by_contra hne
    have htri : p.2 * (p.2 + 1) / 2 % 3 = 0 := tri_mod_three_of_ne_one hne
    omega
  refine dvd_mul_of_dvd_right ?_ _
  rw [show p.2 = 3 * (p.2 / 3) + 1 by omega]
  exact three_dvd_macMahonC_one_three_mul_add_one t (p.2 / 3) ht

/-- Modulo-$3$ congruence $MO(1, 3J + 3; 3N + 1) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_one_three_mul_add_three_three_mul_add_one (J N : ℕ) :
    macMahonCoeff 1 (3 * J + 3) (3 * N + 1) ≡ 0 [ZMOD 3] :=
  macMahonCoeff_one_three_mul_add_one_of_not_mod_three (3 * J + 3) N (by omega)

/-- Modulo-$3$ congruence $MO(1, 3J + 2; 3N + 1) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_one_three_mul_add_two_three_mul_add_one (J N : ℕ) :
    macMahonCoeff 1 (3 * J + 2) (3 * N + 1) ≡ 0 [ZMOD 3] :=
  macMahonCoeff_one_three_mul_add_one_of_not_mod_three (3 * J + 2) N (by omega)

/-- Strengthened modulo-$9$ congruence $MO(1, 3J + 2; 3N + 1) \equiv 0 \pmod{9}$. -/
theorem macMahonCoeff_one_three_mul_add_two_three_mul_add_one_mod_nine (J N : ℕ) :
    macMahonCoeff 1 (3 * J + 2) (3 * N + 1) ≡ 0 [ZMOD 9] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_one_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  have hp2 : p.2 % 3 = 1 := by
    by_contra hne
    have htri : p.2 * (p.2 + 1) / 2 % 3 = 0 := tri_mod_three_of_ne_one hne
    omega
  refine dvd_mul_of_dvd_right ?_ _
  rw [show p.2 = 3 * (p.2 / 3) + 1 by omega]
  exact nine_dvd_macMahonC_one_three_mul_add_one J (p.2 / 3)

/-- Modulo-$5$ congruence $MO(1, 5J + 4; 5N + 2) \equiv 0 \pmod{5}$. -/
theorem macMahonCoeff_one_five_mul_add_four_five_mul_add_two (J N : ℕ) :
    macMahonCoeff 1 (5 * J + 4) (5 * N + 2) ≡ 0 [ZMOD 5] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_one_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 5 = 0 ∨ p.2 % 5 = 4
  · have htri : p.2 * (p.2 + 1) / 2 % 5 = 0 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 5) h (by decide)
    have hp1 : p.1 = 5 * (p.1 / 5) + 4 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Nat.Partition.card_partition_five_mul_add_four_mod_five (p.1 / 5))
  · refine dvd_mul_of_dvd_right ?_ _
    exact five_dvd_macMahonC_one_of_not_mod_five J p.2 (by omega) (by omega)

/-- Modulo-$7$ congruence $MO(1, 7J + 6; 7N + 1) \equiv 0 \pmod{7}$. -/
theorem macMahonCoeff_one_seven_mul_add_six_seven_mul_add_one (J N : ℕ) :
    macMahonCoeff 1 (7 * J + 6) (7 * N + 1) ≡ 0 [ZMOD 7] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_one_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 7 = 0 ∨ p.2 % 7 = 6
  · have htri : p.2 * (p.2 + 1) / 2 % 7 = 0 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 7) h (by decide)
    have hp1 : p.1 = 7 * (p.1 / 7) + 5 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Nat.Partition.card_partition_seven_mul_add_five_mod_seven (p.1 / 7))
  · refine dvd_mul_of_dvd_right ?_ _
    exact seven_dvd_macMahonC_one_of_not_mod_seven J p.2 (by omega) (by omega)

/-- Modulo-$11$ congruence $MO(1, 11J + 10; 11N + 7) \equiv 0 \pmod{11}$. -/
theorem macMahonCoeff_one_eleven_mul_add_ten_eleven_mul_add_seven (J N : ℕ) :
    macMahonCoeff 1 (11 * J + 10) (11 * N + 7) ≡ 0 [ZMOD 11] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_one_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 11 = 0 ∨ p.2 % 11 = 10
  · have htri : p.2 * (p.2 + 1) / 2 % 11 = 0 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 11) h (by decide)
    have hp1 : p.1 = 11 * (p.1 / 11) + 6 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Nat.Partition.card_partition_eleven_mul_add_six_mod_eleven (p.1 / 11))
  · refine dvd_mul_of_dvd_right ?_ _
    exact eleven_dvd_macMahonC_one_of_not_mod_eleven J p.2 (by omega) (by omega)

end SectionThreeCaseOne

section SectionFourCaseNegOne

/-- Modulo-$2$ congruence $MO(-1, t; 3N + 2) \equiv 0 \pmod{2}$ for all $t, N \ge 0$
(strictly generalizing the $t \ge 1$ statement via $MO(-1, t; n) \equiv MO(1, t; n) \pmod{2}$
and $MO(1, t; 3N + 2) = 0$). -/
theorem macMahonCoeff_neg_one_three_mul_add_two (t N : ℕ) :
    macMahonCoeff (-1) t (3 * N + 2) ≡ 0 [ZMOD 2] :=
  (macMahonCoeff_neg_one_modEq_one t (3 * N + 2)).trans
    (by rw [macMahonCoeff_one_three_mul_add_two])

/-- Modulo-$4$ congruence $MO(-1, 2^J - 2; 3N + 2) \equiv 0 \pmod{4}$ for all $J \ge 2$
and $N \ge 0$. -/
theorem macMahonCoeff_neg_one_pow_two_sub_two_three_mul_add_two (J N : ℕ) (hJ : 2 ≤ J) :
    macMahonCoeff (-1) (2 ^ J - 2) (3 * N + 2) ≡ 0 [ZMOD 4] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_one_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn1 : p.2 % 3 = 1
  · have htri : p.2 * (p.2 + 1) / 2 % 3 = 1 := tri_mod_three_of_eq_one hn1
    have hp1 : p.1 = 3 * (p.1 / 3) + 1 := by omega
    have hdiv_left : (2 : ℤ) ∣ (Nat.Partition.almostRegularOverpartitionCount 3 p.1 : ℤ) := by
      rw [hp1]
      exact int_dvd_of_nat_modEq
        (Nat.Partition.almostRegularOverpartitionCount_three_mod_two (p.1 / 3)).1
    have hdiv_right : (2 : ℤ) ∣ macMahonC (-1) (2 ^ J - 2) p.2 :=
      two_dvd_macMahonC_neg_one_pow_two_sub_two J p.2 hJ hn1
    rw [show (4 : ℤ) = 2 * 2 by norm_num]
    exact mul_dvd_mul hdiv_left hdiv_right
  · have htri : p.2 * (p.2 + 1) / 2 % 3 = 0 := tri_mod_three_of_ne_one hn1
    have hp1 : p.1 = 3 * (p.1 / 3) + 2 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Nat.Partition.almostRegularOverpartitionCount_three_mod_four (p.1 / 3))

/-- Modulo-$5$ congruence $MO(-1, 3; 15N + 13) \equiv 0 \pmod{5}$. -/
theorem macMahonCoeff_neg_one_three_fifteen_mul_add_thirteen (N : ℕ) :
    macMahonCoeff (-1) 3 (15 * N + 13) ≡ 0 [ZMOD 5] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_one_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 15 ∈ ({3, 6, 8, 11} : Finset ℕ)
  · have htri : p.2 * (p.2 + 1) / 2 % 15 = 6 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with h | h | h | h <;>
        exact tri_mod_of_mod_eq (by decide : Odd 15) h (by decide)
    have hp1 : p.1 = 15 * (p.1 / 15) + 7 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (almostRegularOverpartitionCount_three_fifteen_mul_add_seven_mod_five (p.1 / 15))
  · refine dvd_mul_of_dvd_right ?_ _
    exact five_dvd_macMahonC_neg_one_three p.2 hn

/-- Modulo-$3$ congruence $MO(-1, 9J + 4; 27N + 9) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_neg_one_nine_mul_add_four_twenty_seven_mul_add_nine (J N : ℕ) :
    macMahonCoeff (-1) (9 * J + 4) (27 * N + 9) ≡ 0 [ZMOD 3] :=
  (macMahonCoeff_neg_one_modEq_two (9 * J + 4) (27 * N + 9)).trans
    (macMahonCoeff_two_nine_mul_add_four_twenty_seven_mul_add_nine J N)

/-- Modulo-$3$ congruence $MO(-1, 9J + 7; 27N) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_neg_one_nine_mul_add_seven_twenty_seven_mul (J N : ℕ) :
    macMahonCoeff (-1) (9 * J + 7) (27 * N) ≡ 0 [ZMOD 3] :=
  (macMahonCoeff_neg_one_modEq_two (9 * J + 7) (27 * N)).trans
    (macMahonCoeff_two_nine_mul_add_seven_twenty_seven_mul J N)

end SectionFourCaseNegOne

end Papers.arxiv_2411_11404
