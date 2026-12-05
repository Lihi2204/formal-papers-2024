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

public import PaperLib.Combinatorics.Enumerative.ColoredPartitionCongruence
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2411_11404.CoefficientTable

import PaperLib.NumberTheory.ModularForms.LevelOneCongruence
import PaperLib.NumberTheory.QSeries.PentagonalDissection
import Mathlib.Data.Finset.Basic
import Papers.arxiv_2411_11404.CoefficientCongruences
import Papers.arxiv_2411_11404.PodCongruences
import Papers.arxiv_2411_11404.ProductIdentity

/-!
# MacMahon-Type Congruences for $a \in \{2, -2, 0\}$ and Cited $a = -2$ Families

Formalization of the cited $a = -2$ congruences from Section 2 (`\label{AATConjecture}` and
Amdeberhan--Ono--Singh Theorems 1.5 and 1.6) together with all arithmetic congruences and
errata counterexamples from Sections 5 (`a = 2`), 6 (`a = -2`), and 7 (`a = 0`) of
`main.tex` (`arXiv:2411.11404`), proved under standard Lean axioms.

## Source correspondence

* Section 2 (`main.tex` lines 209--220, AOS Theorems 1.5 and 1.6):
  `macMahonCoeff_neg_two_ten_eleven_mul_add_seven`,
  `macMahonCoeff_neg_two_three_mul_add_two_three_mul_add_one`,
  `macMahonCoeff_neg_two_three_mul_add_two_three_mul_add_two`,
  `macMahonCoeff_neg_two_eleven_mul_add_ten_eleven_mul_add_seven`,
  `macMahonCoeff_neg_two_seventeen_mul_add_sixteen_seventeen_mul_add_fifteen`.
* Section 5 (`main.tex` lines 445--508):
  `macMahonCoeff_two_nine_mul_add_four_twenty_seven_mul_add_nine`,
  `macMahonCoeff_two_nine_mul_add_seven_twenty_seven_mul`,
  `macMahonCoeff_two_twenty_five_mul_add_twelve_six_twenty_five_mul_add_two_fifty`,
  `macMahonCoeff_two_twenty_five_mul_add_twelve_six_twenty_five_mul_add_three_seven_five`.
* Section 6 (`main.tex` lines 552--678):
  `macMahonCoeff_neg_two_eleven_mul_add_four_eleven_mul_add_six`,
  `macMahonCoeff_neg_two_twenty_five_mul_add_eleven_twenty_five_mul_add_thirteen`,
  `macMahonCoeff_neg_two_twenty_five_mul_add_twenty_four_twenty_five_mul_add_twenty_two`,
  `macMahonCoeff_neg_two_forty_nine_mul_add_twenty_three_mod_seven`,
  `macMahonCoeff_neg_two_forty_nine_mul_add_forty_eight_mod_seven`,
  `macMahonCoeff_neg_two_three_mul_three_mul_add_two`,
  `macMahonCoeff_neg_two_three_mul_add_two_three_mul_add_two_mod_nine`.
* Section 7 (`main.tex` lines 693--706):
  `macMahonCoeff_zero_twenty_seven_mul_add_twenty_six`.

## Formalization Notes

1. Proof of `\label{MO2}` (`main.tex` line 464): writes the index condition
   $k + \binom{n+t}{2t} = 27N$ instead of $k + \binom{n+1}{2} = 27N$. At $(J, N) = (0, 26)$
   ($t = 7$, $27N = 702$), the misprinted sum is congruent to $1 \pmod{3}$
   (`erratum_mo2_misprinted_index_mod_three`, `erratum_mo2_misprinted_index_not_mod_three`).
2. Remark after `\label{MOm211}` (`main.tex` line 580): writes $c_n(-2, 11J + 7)$ instead of
   $c_n(-2, 11J + 10)$ inside the convolution for $MO(-2, 11J + 10; 11N + 7)$. At
   $(J, N) = (0, 2)$ ($29$), the LHS is $0$ while the misprinted RHS is $3$
   (`erratum_remark_neg_two_eleven_mul_add_seven_rhs_false`,
   `erratum_remark_neg_two_eleven_mul_add_seven_mod_eleven_false`).
-/

public section

namespace Papers.arxiv_2411_11404

open PowerSeries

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

private lemma macMahonCoeff_neg_two_three_mul_add_two_mod_nine (t N : ℕ)
    (ht : t % 3 = 0 ∨ t % 3 = 2) : macMahonCoeff (-2) t (3 * N + 2) ≡ 0 [ZMOD 9] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn1 : p.2 % 3 = 1
  · have htri : p.2 * (p.2 + 1) / 2 % 3 = 1 := tri_mod_three_of_eq_one hn1
    have hp1 : p.1 = 3 * (p.1 / 3) + 1 := by omega
    have hdiv_left : (3 : ℤ) ∣ (Combinatorics.weightedPartitionCount (fun _ ↦ 3) p.1 : ℤ) := by
      rw [hp1]
      exact int_dvd_of_nat_modEq
        (Combinatorics.weightedPartitionCount_const_three_mod_three (p.1 / 3)).1
    have hdiv_right : (3 : ℤ) ∣ macMahonC (-2) t p.2 :=
      three_dvd_macMahonC_neg_two_three_mul_add_one ht hn1
    simpa only [show (9 : ℤ) = 3 * 3 by norm_num] using mul_dvd_mul hdiv_left hdiv_right
  · have htri : p.2 * (p.2 + 1) / 2 % 3 = 0 := tri_mod_three_of_ne_one hn1
    have hp1 : p.1 = 3 * (p.1 / 3) + 2 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq (Combinatorics.weightedPartitionCount_const_three_mod_nine (p.1 / 3))

end SharedHelpers

section SectionTwoNegTwo

/-- The Amdeberhan--Ono--Singh congruence $MO(-2, 3J + 2; 3N + 1) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_neg_two_three_mul_add_two_three_mul_add_one (J N : ℕ) :
    macMahonCoeff (-2) (3 * J + 2) (3 * N + 1) ≡ 0 [ZMOD 3] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn1 : p.2 % 3 = 1
  · refine dvd_mul_of_dvd_right ?_ _
    exact three_dvd_macMahonC_neg_two_three_mul_add_one (Or.inr (by omega)) hn1
  · have htri : p.2 * (p.2 + 1) / 2 % 3 = 0 := tri_mod_three_of_ne_one hn1
    have hp1 : p.1 = 3 * (p.1 / 3) + 1 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Combinatorics.weightedPartitionCount_const_three_mod_three (p.1 / 3)).1

/-- The Amdeberhan--Ono--Singh congruence $MO(-2, 3J + 2; 3N + 2) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_neg_two_three_mul_add_two_three_mul_add_two (J N : ℕ) :
    macMahonCoeff (-2) (3 * J + 2) (3 * N + 2) ≡ 0 [ZMOD 3] :=
  (macMahonCoeff_neg_two_three_mul_add_two_mod_nine (3 * J + 2) N (Or.inr (by omega))).of_dvd
    (by decide)

/-- The Amdeberhan--Ono--Singh congruence $MO(-2, 11J + 10; 11N + 7) \equiv 0 \pmod{11}$. -/
theorem macMahonCoeff_neg_two_eleven_mul_add_ten_eleven_mul_add_seven (J N : ℕ) :
    macMahonCoeff (-2) (11 * J + 10) (11 * N + 7) ≡ 0 [ZMOD 11] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 11 = 0 ∨ p.2 % 11 = 10
  · have htri : p.2 * (p.2 + 1) / 2 % 11 = 0 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 11) h (by decide)
    have hp1 : p.1 = 11 * (p.1 / 11) + 7 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Combinatorics.weightedPartitionCount_const_three_eleven_mul_add_seven_mod_eleven (p.1 / 11))
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_neg_two_pred (by decide : Nat.Prime 11) (by decide) (by omega)
      ⟨by omega, by omega⟩

/-- The Amdeberhan--Andrews--Tauraso conjecture proved by Amdeberhan--Ono--Singh:
$MO(-2, 10; 11N + 7) \equiv 0 \pmod{11}$. -/
theorem macMahonCoeff_neg_two_ten_eleven_mul_add_seven (N : ℕ) :
    macMahonCoeff (-2) 10 (11 * N + 7) ≡ 0 [ZMOD 11] := by
  simpa using macMahonCoeff_neg_two_eleven_mul_add_ten_eleven_mul_add_seven 0 N

/-- The Amdeberhan--Ono--Singh congruence $MO(-2, 17J + 16; 17N + 15) \equiv 0 \pmod{17}$. -/
theorem macMahonCoeff_neg_two_seventeen_mul_add_sixteen_seventeen_mul_add_fifteen (J N : ℕ) :
    macMahonCoeff (-2) (17 * J + 16) (17 * N + 15) ≡ 0 [ZMOD 17] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 17 = 0 ∨ p.2 % 17 = 16
  · have htri : p.2 * (p.2 + 1) / 2 % 17 = 0 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 17) h (by decide)
    have hp1 : p.1 = 17 * (p.1 / 17) + 15 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Combinatorics.weightedPartitionCount_const_three_seventeen_mul_add_fifteen_mod_seventeen
        (p.1 / 17))
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_neg_two_pred (by decide : Nat.Prime 17) (by decide) (by omega)
      ⟨by omega, by omega⟩

end SectionTwoNegTwo

section SectionFiveCaseTwo

/-- Modulo-$3$ congruence $MO(2, 9J + 4; 27N + 9) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_two_nine_mul_add_four_twenty_seven_mul_add_nine (J N : ℕ) :
    macMahonCoeff 2 (9 * J + 4) (27 * N + 9) ≡ 0 [ZMOD 3] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 9 = 4
  · set q := p.2 / 9
    have hp2 : p.2 = 9 * q + 4 := by omega
    have hq2 := two_mul_tri_nat q
    have h2tri := two_mul_tri_nat p.2
    have htri_eq : p.2 * (p.2 + 1) / 2 = 27 * (3 * (q * (q + 1) / 2)) + 10 := by
      have hmul : 2 * (p.2 * (p.2 + 1) / 2) = 2 * (27 * (3 * (q * (q + 1) / 2)) + 10) := by
        calc 2 * (p.2 * (p.2 + 1) / 2)
            = (9 * q + 4) * (9 * q + 5) := by rw [h2tri, hp2]
          _ = 27 * (3 * (q * (q + 1))) + 20 := by ring
          _ = 27 * (3 * (2 * (q * (q + 1) / 2))) + 20 := by rw [hq2]
          _ = 2 * (27 * (3 * (q * (q + 1) / 2)) + 10) := by ring
      omega
    have hp1 : p.1 = 27 * (p.1 / 27) + 26 := by omega
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    rw [hp1]
    exact int_dvd_of_nat_modEq (podCount_twenty_seven_mul_add_twenty_six_mod_three (p.1 / 27))
  · refine dvd_mul_of_dvd_right ?_ _
    exact three_dvd_macMahonC_two_nine_mul_add_four J p.2 hn

/-- Modulo-$3$ congruence $MO(2, 9J + 7; 27N) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_two_nine_mul_add_seven_twenty_seven_mul (J N : ℕ) :
    macMahonCoeff 2 (9 * J + 7) (27 * N) ≡ 0 [ZMOD 3] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 9 = 1 ∨ p.2 % 9 = 7
  · set q := p.2 / 9
    have h2tri := two_mul_tri_nat p.2
    have htri_mod : p.2 * (p.2 + 1) / 2 % 27 = 1 := by
      rcases hn with h1 | h7
      · have hp2 : p.2 = 9 * q + 1 := by omega
        have h2dvd : 2 ∣ q * (3 * q + 1) := by
          rcases Nat.even_or_odd' q with ⟨b, hq | hq⟩
          · exact ⟨b * (3 * (2 * b) + 1), by rw [hq]; ring⟩
          · exact ⟨(2 * b + 1) * (3 * b + 2), by rw [hq]; ring⟩
        obtain ⟨k, hk⟩ := h2dvd
        have htri_eq : p.2 * (p.2 + 1) / 2 = 27 * k + 1 := by
          have hmul : 2 * (p.2 * (p.2 + 1) / 2) = 2 * (27 * k + 1) := by
            calc 2 * (p.2 * (p.2 + 1) / 2)
                = (9 * q + 1) * (9 * q + 2) := by rw [h2tri, hp2]
              _ = 27 * (q * (3 * q + 1)) + 2 := by ring
              _ = 2 * (27 * k + 1) := by rw [hk]; ring
          omega
        omega
      · have hp2 : p.2 = 9 * q + 7 := by omega
        have h2dvd : 2 ∣ q * (3 * q + 5) + 2 := by
          rcases Nat.even_or_odd' q with ⟨b, hq | hq⟩
          · exact ⟨b * (3 * (2 * b) + 5) + 1, by rw [hq]; ring⟩
          · exact ⟨(2 * b + 1) * (3 * b + 4) + 1, by rw [hq]; ring⟩
        obtain ⟨k, hk⟩ := h2dvd
        have htri_eq : p.2 * (p.2 + 1) / 2 = 27 * k + 1 := by
          have hmul : 2 * (p.2 * (p.2 + 1) / 2) = 2 * (27 * k + 1) := by
            calc 2 * (p.2 * (p.2 + 1) / 2)
                = (9 * q + 7) * (9 * q + 8) := by rw [h2tri, hp2]
              _ = 27 * (q * (3 * q + 5) + 2) + 2 := by ring
              _ = 2 * (27 * k + 1) := by rw [hk]; ring
          omega
        omega
    have hp1 : p.1 = 27 * (p.1 / 27) + 26 := by omega
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    rw [hp1]
    exact int_dvd_of_nat_modEq (podCount_twenty_seven_mul_add_twenty_six_mod_three (p.1 / 27))
  · refine dvd_mul_of_dvd_right ?_ _
    exact three_dvd_macMahonC_two_nine_mul_add_seven J p.2 (by omega) (by omega)

private lemma tri_mod_six_twenty_five_of_mod_twenty_five {n : ℕ} (hn : n % 25 = 12) :
    n * (n + 1) / 2 % 625 = 78 := by
  set q := n / 25
  have hn_eq : n = 25 * q + 12 := by omega
  have h2n := two_mul_tri_nat n
  have h2q := two_mul_tri_nat q
  have htri : n * (n + 1) / 2 = 625 * (q * (q + 1) / 2) + 78 := by
    have hmul : 2 * (n * (n + 1) / 2) = 2 * (625 * (q * (q + 1) / 2) + 78) := by
      calc 2 * (n * (n + 1) / 2)
          = (25 * q + 12) * (25 * q + 13) := by rw [h2n, hn_eq]
        _ = 625 * (q * (q + 1)) + 156 := by ring
        _ = 625 * (2 * (q * (q + 1) / 2)) + 156 := by rw [h2q]
        _ = 2 * (625 * (q * (q + 1) / 2) + 78) := by ring
    omega
  omega

/-- Modulo-$5$ congruence $MO(2, 25J + 12; 625N + 250) \equiv 0 \pmod{5}$. -/
theorem macMahonCoeff_two_twenty_five_mul_add_twelve_six_twenty_five_mul_add_two_fifty
    (J N : ℕ) : macMahonCoeff 2 (25 * J + 12) (625 * N + 250) ≡ 0 [ZMOD 5] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 25 = 12
  · have htri := tri_mod_six_twenty_five_of_mod_twenty_five hn
    have hp1 : p.1 = 625 * (p.1 / 625) + 172 := by omega
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (podCount_six_twenty_five_mul_add_one_seven_two_mod_five (p.1 / 625))
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_two_sq (by decide : Nat.Prime 5) (by decide) (by omega) hn

/-- Modulo-$5$ congruence $MO(2, 25J + 12; 625N + 375) \equiv 0 \pmod{5}$. -/
theorem macMahonCoeff_two_twenty_five_mul_add_twelve_six_twenty_five_mul_add_three_seven_five
    (J N : ℕ) : macMahonCoeff 2 (25 * J + 12) (625 * N + 375) ≡ 0 [ZMOD 5] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 25 = 12
  · have htri := tri_mod_six_twenty_five_of_mod_twenty_five hn
    have hp1 : p.1 = 625 * (p.1 / 625) + 297 := by omega
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (podCount_six_twenty_five_mul_add_two_nine_seven_mod_five (p.1 / 625))
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_two_sq (by decide : Nat.Prime 5) (by decide) (by omega) hn

private lemma coeff_rescale_neg_one_ramanujanPsi_eq_zero_of_le_22 {j : ℕ} (hj : j ≤ 22)
    (hmem : j ∉ ({0, 1, 3, 6, 10, 15, 21} : Finset ℕ)) :
    (rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3))).coeff j = 0 := by
  rw [coeff_rescale, coeff_ramanujanPsi_eq_zero (ZMod 3) fun k hk ↦ ?_, mul_zero]
  rcases lt_or_ge k 7 with hk7 | hk7
  · have htri_mem : ∀ m : ℕ, m < 7 →
        m * (m + 1) / 2 ∈ ({0, 1, 3, 6, 10, 15, 21} : Finset ℕ) := by
      intro m hm; interval_cases m <;> decide
    exact hmem (hk ▸ htri_mem k hk7)
  · have h2k := two_mul_tri_nat k
    nlinarith

private lemma coeff_rescale_psi_tri_val (k a : ℕ) (v : ZMod 3) (ha : k * (k + 1) / 2 = a)
    (hv : (-1 : ZMod 3) ^ a = v) :
    (rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3))).coeff a = v := by
  rw [← ha, coeff_rescale, coeff_ramanujanPsi_tri, mul_one, ha, hv]

private def pod3Ref : ℕ → ZMod 3
  | 0 | 1 | 2 | 5 | 7 | 8 | 9 | 10 | 12 | 14 | 15 | 16 | 19 | 21 => 1
  | 3 | 6 | 13 | 17 | 20 | 22 => 2
  | _ => 0

private lemma podCount_mod_three_le_22 :
    ∀ n : ℕ, n ≤ 22 → (Nat.Partition.podCount n : ZMod 3) = pod3Ref n := by
  have hPΨ : Nat.Partition.podSeries (ZMod 3) *
      rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3)) = 1 :=
    podSeries_mul_rescale_neg_one_ramanujanPsi (ZMod 3)
  set P := Nat.Partition.podSeries (ZMod 3)
  set Ψ := rescale (-1 : ZMod 3) (ramanujanPsi (ZMod 3))
  have hrec : ∀ n : ℕ, 1 ≤ n → n ≤ 22 →
      (Nat.Partition.podCount n : ZMod 3) =
        (Nat.Partition.podCount (n - 1) : ZMod 3) +
        (if 3 ≤ n then (Nat.Partition.podCount (n - 3) : ZMod 3) else 0) -
        (if 6 ≤ n then (Nat.Partition.podCount (n - 6) : ZMod 3) else 0) -
        (if 10 ≤ n then (Nat.Partition.podCount (n - 10) : ZMod 3) else 0) +
        (if 15 ≤ n then (Nat.Partition.podCount (n - 15) : ZMod 3) else 0) +
        (if 21 ≤ n then (Nat.Partition.podCount (n - 21) : ZMod 3) else 0) := by
    intro n hn1 hn22
    have hc := congrArg (coeff n) hPΨ
    rw [mul_comm P Ψ, coeff_mul, coeff_one, ite_eq_right (by omega : n ≠ 0),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Ψ.coeff i * P.coeff j) n] at hc
    have hsum0 : ∑ j ∈ Finset.range (n + 1), Ψ.coeff j * P.coeff (n - j) =
        ∑ j ∈ Finset.range (n + 1), if j ≤ n then Ψ.coeff j * P.coeff (n - j) else 0 :=
      Finset.sum_congr rfl fun j hj ↦
        (ite_eq_left (by rw [Finset.mem_range] at hj; omega)).symm
    have hsum1 : (∑ j ∈ Finset.range (n + 1),
          if j ≤ n then Ψ.coeff j * P.coeff (n - j) else 0) =
        ∑ j ∈ Finset.range 23, if j ≤ n then Ψ.coeff j * P.coeff (n - j) else 0 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjn ↦ ?_
      rw [Finset.mem_range] at hjn
      exact ite_eq_right (by omega)
    have hsub23 : ({0, 1, 3, 6, 10, 15, 21} : Finset ℕ) ⊆ Finset.range 23 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    have hsum2 : (∑ j ∈ Finset.range 23, if j ≤ n then Ψ.coeff j * P.coeff (n - j) else 0) =
        ∑ j ∈ ({0, 1, 3, 6, 10, 15, 21} : Finset ℕ),
          if j ≤ n then Ψ.coeff j * P.coeff (n - j) else 0 := by
      symm
      refine Finset.sum_subset hsub23 fun j hj hmem ↦ ?_
      rw [Finset.mem_range] at hj
      rw [coeff_rescale_neg_one_ramanujanPsi_eq_zero_of_le_22 (by omega) hmem, zero_mul, ite_self]
    rw [hsum0, hsum1, hsum2] at hc
    have hΨ0 : Ψ.coeff 0 = 1 := coeff_rescale_psi_tri_val 0 0 1 (by rfl) (by decide)
    have hΨ1 : Ψ.coeff 1 = -1 := coeff_rescale_psi_tri_val 1 1 (-1) (by rfl) (by decide)
    have hΨ3 : Ψ.coeff 3 = -1 := coeff_rescale_psi_tri_val 2 3 (-1) (by rfl) (by decide)
    have hΨ6 : Ψ.coeff 6 = 1 := coeff_rescale_psi_tri_val 3 6 1 (by rfl) (by decide)
    have hΨ10 : Ψ.coeff 10 = 1 := coeff_rescale_psi_tri_val 4 10 1 (by rfl) (by decide)
    have hΨ15 : Ψ.coeff 15 = -1 := coeff_rescale_psi_tri_val 5 15 (-1) (by rfl) (by decide)
    have hΨ21 : Ψ.coeff 21 = -1 := coeff_rescale_psi_tri_val 6 21 (-1) (by rfl) (by decide)
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, ite_eq_left (Nat.zero_le n), ite_eq_left hn1,
      Nat.sub_zero, hΨ0, hΨ1, hΨ3, hΨ6, hΨ10, hΨ15, hΨ21, one_mul, neg_one_mul,
      Nat.Partition.coeff_podSeries, P] at hc
    have hneg : ∀ (p : Prop) [Decidable p] (x : ZMod 3),
        (if p then -x else 0) = -(if p then x else 0) := by
      intro p _ x; split_ifs <;> simp
    simp only [hneg] at hc
    linear_combination hc
  have htab : ∀ n : ℕ, 1 ≤ n → n ≤ 22 →
      pod3Ref n = pod3Ref (n - 1) + (if 3 ≤ n then pod3Ref (n - 3) else 0) -
        (if 6 ≤ n then pod3Ref (n - 6) else 0) - (if 10 ≤ n then pod3Ref (n - 10) else 0) +
        (if 15 ≤ n then pod3Ref (n - 15) else 0) + (if 21 ≤ n then pod3Ref (n - 21) else 0) := by
    intro n hn1 hn22
    interval_cases n <;> decide
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn22
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [Nat.Partition.podCount_zero, pod3Ref]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [hrec n hn1 hn22, ih (n - 1) (by omega) (by omega)]
      have ih3 : (if 3 ≤ n then (Nat.Partition.podCount (n - 3) : ZMod 3) else 0) =
          if 3 ≤ n then pod3Ref (n - 3) else 0 := by
        split_ifs with h <;> [exact ih (n - 3) (by omega) (by omega); rfl]
      have ih6 : (if 6 ≤ n then (Nat.Partition.podCount (n - 6) : ZMod 3) else 0) =
          if 6 ≤ n then pod3Ref (n - 6) else 0 := by
        split_ifs with h <;> [exact ih (n - 6) (by omega) (by omega); rfl]
      have ih10 : (if 10 ≤ n then (Nat.Partition.podCount (n - 10) : ZMod 3) else 0) =
          if 10 ≤ n then pod3Ref (n - 10) else 0 := by
        split_ifs with h <;> [exact ih (n - 10) (by omega) (by omega); rfl]
      have ih15 : (if 15 ≤ n then (Nat.Partition.podCount (n - 15) : ZMod 3) else 0) =
          if 15 ≤ n then pod3Ref (n - 15) else 0 := by
        split_ifs with h <;> [exact ih (n - 15) (by omega) (by omega); rfl]
      have ih21 : (if 21 ≤ n then (Nat.Partition.podCount (n - 21) : ZMod 3) else 0) =
          if 21 ≤ n then pod3Ref (n - 21) else 0 := by
        split_ifs with h <;> [exact ih (n - 21) (by omega) (by omega); rfl]
      rw [ih3, ih6, ih10, ih15, ih21, ← htab n hn1 hn22]

private lemma choose_14_14 : Nat.choose 14 14 = 1 := Nat.choose_self 14

private lemma choose_15_14 : Nat.choose 15 14 = 15 := by
  rw [← Nat.choose_symm (by decide : 14 ≤ 15), Nat.choose_one_right]

private lemma choose_16_14 : Nat.choose 16 14 = 120 := by
  rw [← Nat.choose_symm (by decide : 14 ≤ 16), Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ]

private lemma choose_17_14 : Nat.choose 17 14 = 680 := by
  rw [← Nat.choose_symm (by decide : 14 ≤ 17), Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ]

private lemma choose_18_14 : Nat.choose 18 14 = 3060 := by
  rw [← Nat.choose_symm (by decide : 14 ≤ 18), Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ]

private lemma sum_filter_choose_eq (M : ℕ) (hM : 702 ≤ M) :
    ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
        (fun p : ℕ × ℕ ↦ p.1 + Nat.choose (p.2 + 7) 14 = 702),
      (-1 : ℤ) ^ p.1 * (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 7 p.2 =
    ∑ p ∈ ({(701, 7), (687, 8), (582, 9), (22, 10)} : Finset (ℕ × ℕ)),
      (-1 : ℤ) ^ p.1 * (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 7 p.2 := by
  set S : Finset (ℕ × ℕ) := {(701, 7), (687, 8), (582, 9), (22, 10)}
  have hsub : S ⊆ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p : ℕ × ℕ ↦ p.1 + Nat.choose (p.2 + 7) 14 = 702) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⟨by omega, by omega⟩, by dsimp only; rw [show 7 + 7 = 14 by rfl, choose_14_14]⟩
    · exact ⟨⟨by omega, by omega⟩, by dsimp only; rw [show 8 + 7 = 15 by rfl, choose_15_14]⟩
    · exact ⟨⟨by omega, by omega⟩, by dsimp only; rw [show 9 + 7 = 16 by rfl, choose_16_14]⟩
    · exact ⟨⟨by omega, by omega⟩, by dsimp only; rw [show 10 + 7 = 17 by rfl, choose_17_14]⟩
  symm
  refine Finset.sum_subset hsub fun p hp hnot ↦ ?_
  rw [Finset.mem_filter] at hp
  rcases lt_or_ge p.2 7 with hlt | hge
  · rw [macMahonC_eq_zero_of_lt (2 : ℤ) hlt, mul_zero]
  · rcases lt_or_ge p.2 11 with hlt11 | hge11
    · have hcases : p.2 = 7 ∨ p.2 = 8 ∨ p.2 = 9 ∨ p.2 = 10 := by omega
      exfalso; apply hnot
      rcases hcases with h | h | h | h
      · have hk : p.1 = 701 := by have := hp.2; rw [h, choose_14_14] at this; omega
        simp [S, Prod.ext_iff, hk, h]
      · have hk : p.1 = 687 := by have := hp.2; rw [h, choose_15_14] at this; omega
        simp [S, Prod.ext_iff, hk, h]
      · have hk : p.1 = 582 := by have := hp.2; rw [h, choose_16_14] at this; omega
        simp [S, Prod.ext_iff, hk, h]
      · have hk : p.1 = 22 := by have := hp.2; rw [h, choose_17_14] at this; omega
        simp [S, Prod.ext_iff, hk, h]
    · exfalso
      have hle := Nat.choose_le_choose 14 (by omega : 18 ≤ p.2 + 7)
      rw [choose_18_14] at hle
      omega

private lemma erratum_mo2_filter_sum :
    ∑ p ∈ (Finset.range 703 ×ˢ Finset.range 703).filter
        (fun p : ℕ × ℕ ↦ p.1 + Nat.choose (p.2 + 7) 14 = 702),
      (-1 : ℤ) ^ p.1 * (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 7 p.2 =
    ∑ p ∈ ({(701, 7), (687, 8), (582, 9), (22, 10)} : Finset (ℕ × ℕ)),
      (-1 : ℤ) ^ p.1 * (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 7 p.2 :=
  sum_filter_choose_eq 702 le_rfl

/-- Counterexample at $(J, N) = (0, 26)$ ($t = 7$, $27N = 702$) showing that the misprinted
binomial-index sum $\sum_{k + \binom{n+t}{2t} = 27N} (-1)^k \mathrm{pod}(k)\,c_n(2, t)$ is
congruent to $1 \pmod{3}$. -/
theorem erratum_mo2_misprinted_index_mod_three :
    (∑ p ∈ (Finset.range 703 ×ˢ Finset.range 703).filter
        (fun p : ℕ × ℕ ↦ p.1 + Nat.choose (p.2 + 7) 14 = 702),
      (-1 : ℤ) ^ p.1 * (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 7 p.2) ≡ 1 [ZMOD 3] := by
  rw [erratum_mo2_filter_sum]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff, and_self, macMahonC_two]
  rw [show (7 + 7 : ℕ) = 14 by rfl, show (8 + 7 : ℕ) = 15 by rfl,
    show (9 + 7 : ℕ) = 16 by rfl, show (10 + 7 : ℕ) = 17 by rfl,
    choose_14_14, choose_15_14, choose_16_14, choose_17_14]
  rw [show (-1 : ℤ) ^ 701 = -1 from Odd.neg_one_pow ⟨350, rfl⟩,
    show (-1 : ℤ) ^ 687 = -1 from Odd.neg_one_pow ⟨343, rfl⟩,
    show (-1 : ℤ) ^ 582 = 1 from Even.neg_one_pow ⟨291, rfl⟩,
    show (-1 : ℤ) ^ 22 = 1 from Even.neg_one_pow ⟨11, rfl⟩]
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  have hpod701 : (Nat.Partition.podCount 701 : ZMod 3) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.modEq_zero_iff_dvd.mp (podCount_twenty_seven_mul_add_twenty_six_mod_three 25)
  have hpod22 : (Nat.Partition.podCount 22 : ZMod 3) = 2 := by
    rw [podCount_mod_three_le_22 22 le_rfl]
    decide
  rw [hpod701, hpod22, show (15 : ZMod 3) = 0 by decide, show (120 : ZMod 3) = 0 by decide,
    show (680 : ZMod 3) = 2 by decide]
  simp only [mul_zero, zero_mul, zero_add, one_mul, neg_one_mul]
  rfl

/-- Refutation of the modulo-$3$ vanishing of the misprinted sum at $(J, N) = (0, 26)$. -/
theorem erratum_mo2_misprinted_index_not_mod_three :
    ¬ (∑ p ∈ (Finset.range 703 ×ˢ Finset.range 703).filter
        (fun p : ℕ × ℕ ↦ p.1 + Nat.choose (p.2 + 7) 14 = 702),
      (-1 : ℤ) ^ p.1 * (Nat.Partition.podCount p.1 : ℤ) * macMahonC 2 7 p.2) ≡ 0 [ZMOD 3] := by
  intro h
  have h10 := erratum_mo2_misprinted_index_mod_three.symm.trans h
  exact absurd h10 (by decide)

end SectionFiveCaseTwo

section SectionSixCaseNegTwo

/-- Modulo-$11$ congruence $MO(-2, 11J + 4; 11N + 6) \equiv 0 \pmod{11}$. -/
theorem macMahonCoeff_neg_two_eleven_mul_add_four_eleven_mul_add_six (J N : ℕ) :
    macMahonCoeff (-2) (11 * J + 4) (11 * N + 6) ≡ 0 [ZMOD 11] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 11 = 4 ∨ p.2 % 11 = 6
  · have htri : p.2 * (p.2 + 1) / 2 % 11 = 10 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 11) h (by decide)
    have hp1 : p.1 = 11 * (p.1 / 11) + 7 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Combinatorics.weightedPartitionCount_const_three_eleven_mul_add_seven_mod_eleven (p.1 / 11))
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_neg_two_half_sub_three (by decide : Nat.Prime 11) (by decide)
      (by omega) ⟨by omega, by omega⟩

private lemma macMahonCoeff_neg_two_ten_twenty_nine : macMahonCoeff (-2) 10 29 = 0 := by
  rw [macMahonCoeff_neg_two_eq_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  have hp2 : p.2 < 10 := by
    by_contra hge
    have htri : 10 * 11 / 2 ≤ p.2 * (p.2 + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  rw [macMahonC_eq_zero_of_lt (-2 : ℤ) hp2, mul_zero]

private lemma misprinted_remark_sum_eq_three :
    ∑ p ∈ (Finset.range 30 ×ˢ Finset.range 30).filter
        (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = 29),
      (Combinatorics.weightedPartitionCount (fun _ ↦ 3) p.1 : ℤ) * macMahonC (-2) 7 p.2 = 3 := by
  set F := (Finset.range 30 ×ˢ Finset.range 30).filter
    (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = 29)
  have h17 : (1, 7) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by decide⟩
  rw [Finset.sum_eq_single (1, 7)]
  · rw [Combinatorics.weightedPartitionCount_const_three_one, macMahonC_self]
    norm_num
  · intro p hp hne
    rw [Finset.mem_filter] at hp
    rcases lt_or_ge p.2 7 with hlt | hge
    · rw [macMahonC_eq_zero_of_lt (-2 : ℤ) hlt, mul_zero]
    · have hle7 : p.2 ≤ 7 := by
        by_contra hgt
        have htri : 8 * 9 / 2 ≤ p.2 * (p.2 + 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        omega
      have hp2 : p.2 = 7 := by omega
      have hp1 : p.1 = 1 := by have := hp.2; rw [hp2] at this; omega
      exact absurd (Prod.ext hp1 hp2) hne
  · intro hnot
    exact absurd h17 hnot

/-- Counterexample at $(J, N) = (0, 2)$ ($29$) refuting the equality with misprinted index
$c_n(-2, 11J + 7)$ instead of $c_n(-2, 11J + 10)$ in the remark after `\label{MOm211}`
(LHS is $0$, RHS is $3$). -/
theorem erratum_remark_neg_two_eleven_mul_add_seven_rhs_false :
    macMahonCoeff (-2) 10 29 ≠
      ∑ p ∈ (Finset.range 30 ×ˢ Finset.range 30).filter
          (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = 29),
        (Combinatorics.weightedPartitionCount (fun _ ↦ 3) p.1 : ℤ) * macMahonC (-2) 7 p.2 := by
  rw [macMahonCoeff_neg_two_ten_twenty_nine, misprinted_remark_sum_eq_three]
  norm_num

/-- Even modulo $11$, the misprinted right-hand side with $c_n(-2, 7)$ at $(J, N) = (0, 2)$
($29$) is not congruent to $MO(-2, 10; 29)$. -/
theorem erratum_remark_neg_two_eleven_mul_add_seven_mod_eleven_false :
    ¬ macMahonCoeff (-2) 10 29 ≡
      ∑ p ∈ (Finset.range 30 ×ˢ Finset.range 30).filter
          (fun p : ℕ × ℕ ↦ p.1 + p.2 * (p.2 + 1) / 2 = 29),
        (Combinatorics.weightedPartitionCount (fun _ ↦ 3) p.1 : ℤ) *
          macMahonC (-2) 7 p.2 [ZMOD 11] := by
  rw [macMahonCoeff_neg_two_ten_twenty_nine, misprinted_remark_sum_eq_three]
  decide

/-- Modulo-$5$ congruence $MO(-2, 25J + 11; 25N + 13) \equiv 0 \pmod{5}$. -/
theorem macMahonCoeff_neg_two_twenty_five_mul_add_eleven_twenty_five_mul_add_thirteen
    (J N : ℕ) : macMahonCoeff (-2) (25 * J + 11) (25 * N + 13) ≡ 0 [ZMOD 5] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 25 = 11 ∨ p.2 % 25 = 13
  · have htri : p.2 * (p.2 + 1) / 2 % 25 = 16 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 25) h (by decide)
    have hp1 : p.1 = 25 * (p.1 / 25) + 22 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Combinatorics.weightedPartitionCount_const_three_twenty_five_mul_add_twenty_two_mod_five
        (p.1 / 25))
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_neg_two_sq_half_sub_three (by decide : Nat.Prime 5) (by decide)
      (by omega) ⟨by omega, by omega⟩

/-- Modulo-$5$ congruence $MO(-2, 25J + 24; 25N + 22) \equiv 0 \pmod{5}$. -/
theorem macMahonCoeff_neg_two_twenty_five_mul_add_twenty_four_twenty_five_mul_add_twenty_two
    (J N : ℕ) : macMahonCoeff (-2) (25 * J + 24) (25 * N + 22) ≡ 0 [ZMOD 5] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 25 = 0 ∨ p.2 % 25 = 24
  · have htri : p.2 * (p.2 + 1) / 2 % 25 = 0 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 25) h (by decide)
    have hp1 : p.1 = 25 * (p.1 / 25) + 22 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Combinatorics.weightedPartitionCount_const_three_twenty_five_mul_add_twenty_two_mod_five
        (p.1 / 25))
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_neg_two_sq_pred (by decide : Nat.Prime 5) (by decide)
      (by omega) ⟨by omega, by omega⟩

/-- Modulo-$7$ congruence $MO(-2, 49J + 23; 49N + 7M + 11) \equiv 0 \pmod{7}$ for
$M \in \{0, 1, 2, 5\}$. -/
theorem macMahonCoeff_neg_two_forty_nine_mul_add_twenty_three_mod_seven (J N M : ℕ)
    (hM : M ∈ ({0, 1, 2, 5} : Finset ℕ)) :
    macMahonCoeff (-2) (49 * J + 23) (49 * N + 7 * M + 11) ≡ 0 [ZMOD 7] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 49 = 23 ∨ p.2 % 49 = 25
  · have htri : p.2 * (p.2 + 1) / 2 % 49 = 31 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 49) h (by decide)
    set M' := (M + 4) % 7
    have hM' : M' ∈ ({2, 4, 5, 6} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM ⊢
      rcases hM with rfl | rfl | rfl | rfl <;> simp [M']
    have hp1 : p.1 = 49 * (p.1 / 49) + 7 * M' + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl <;> dsimp only [M'] <;> omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Combinatorics.weightedPartitionCount_const_three_mod_seven_of_mem (p.1 / 49) hM')
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_neg_two_sq_half_sub_three (by decide : Nat.Prime 7) (by decide)
      (by omega) ⟨by omega, by omega⟩

/-- Modulo-$7$ congruence $MO(-2, 49J + 48; 49N + 7M + 1) \equiv 0 \pmod{7}$ for
$M \in \{2, 4, 5, 6\}$. -/
theorem macMahonCoeff_neg_two_forty_nine_mul_add_forty_eight_mod_seven (J N M : ℕ)
    (hM : M ∈ ({2, 4, 5, 6} : Finset ℕ)) :
    macMahonCoeff (-2) (49 * J + 48) (49 * N + 7 * M + 1) ≡ 0 [ZMOD 7] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_neg_two_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 49 = 0 ∨ p.2 % 49 = 48
  · have htri : p.2 * (p.2 + 1) / 2 % 49 = 0 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 49) h (by decide)
    have hM_lt : M < 7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl | rfl | rfl <;> decide
    have hp1 : p.1 = 49 * (p.1 / 49) + 7 * M + 1 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq
      (Combinatorics.weightedPartitionCount_const_three_mod_seven_of_mem (p.1 / 49) hM)
  · refine dvd_mul_of_dvd_right ?_ _
    exact prime_dvd_macMahonC_neg_two_sq_pred (by decide : Nat.Prime 7) (by decide)
      (by omega) ⟨by omega, by omega⟩

/-- Modulo-$9$ congruence $MO(-2, 3J; 3N + 2) \equiv 0 \pmod{9}$. -/
theorem macMahonCoeff_neg_two_three_mul_three_mul_add_two (J N : ℕ) :
    macMahonCoeff (-2) (3 * J) (3 * N + 2) ≡ 0 [ZMOD 9] :=
  macMahonCoeff_neg_two_three_mul_add_two_mod_nine (3 * J) N (Or.inl (by omega))

/-- Modulo-$9$ congruence $MO(-2, 3J + 2; 3N + 2) \equiv 0 \pmod{9}$. -/
theorem macMahonCoeff_neg_two_three_mul_add_two_three_mul_add_two_mod_nine (J N : ℕ) :
    macMahonCoeff (-2) (3 * J + 2) (3 * N + 2) ≡ 0 [ZMOD 9] :=
  macMahonCoeff_neg_two_three_mul_add_two_mod_nine (3 * J + 2) N (Or.inr (by omega))

end SectionSixCaseNegTwo

section SectionSevenCaseZero

/-- Modulo-$3$ congruence $MO(0, 27J + 26; 27N + 26) \equiv 0 \pmod{3}$. -/
theorem macMahonCoeff_zero_twenty_seven_mul_add_twenty_six (J N : ℕ) :
    macMahonCoeff 0 (27 * J + 26) (27 * N + 26) ≡ 0 [ZMOD 3] := by
  rw [Int.modEq_zero_iff_dvd, macMahonCoeff_zero_eq_sum]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_cases hn : p.2 % 27 = 0 ∨ p.2 % 27 = 26
  · have htri : p.2 * (p.2 + 1) / 2 % 27 = 0 := by
      rcases hn with h | h <;> exact tri_mod_of_mod_eq (by decide : Odd 27) h (by decide)
    have hp1 : p.1 = 27 * (p.1 / 27) + 26 := by omega
    refine dvd_mul_of_dvd_left ?_ _
    rw [hp1]
    exact int_dvd_of_nat_modEq (podCount_twenty_seven_mul_add_twenty_six_mod_three (p.1 / 27))
  · refine dvd_mul_of_dvd_right ?_ _
    exact three_dvd_macMahonC_zero_twenty_seven J p.2 ⟨by omega, by omega⟩

end SectionSevenCaseZero

end Papers.arxiv_2411_11404
