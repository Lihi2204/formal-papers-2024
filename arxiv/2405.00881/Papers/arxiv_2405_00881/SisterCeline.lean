module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Doron Zeilberger, "Bijective and
   Automated Approaches to Abel Sums", arXiv:2405.00881, https://arxiv.org/abs/2405.00881v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automated Approaches to Abel Sums: WZ Proof and Sister Celine's Technique

This module formalizes the first two developments of Part II of Gil Kalai and Doron Zeilberger,
*Bijective and Automated Approaches to Abel Sums* (`arXiv:2405.00881v1`), in Lean with standard
axioms:

1. **Abel's identity via the Ekhad–Majewicz WZ certificate**: definitions of the Abel summand
   `abelSummand`, Abel sum `abelSum`, and WZ certificate `abelWZCert`; proof of the summand-level
   telescoping identity `abelSummand_wz_eq_sub`, the functional recurrence
   `abelSum_recurrence_eq_zero`, matching closed-form recurrence `abelClosedForm_recurrence_eq_zero`
   and initial values, universal polynomial identity `mul_abel_poly_identity` over any commutative
   ring via formal rational functions `FractionRing (MvPolynomial (Fin 2) ℚ)` and integer pullback,
   and unconditional `abel_identity` over every field for `r ≠ 0`.
2. **Sister Celine's summation and existence theory**: bilateral shift-invariant summation
   (`finsum_double_shift_eq_zero`), summation from shifted bivariate summand annihilation to pure
   linear recurrences (`celineSum`, `celineSum_recurrence_eq_zero`), linear-algebraic existence of
   nonzero recurrence operators when numerator degrees grow linearly in the shift orders
   (`exists_celine_poly_operator`, `exists_celine_poly_operator_linear`), and cleared binomial
   shift numerators (`binomClearedNumerator`) together with their exact evaluation certificate
   (`choose_mul_eval_binomClearedNumerator`), linear degree bound
   (`binomClearedNumerator_natDegree_le`), explicit Pascal annihilator
   (`pascal_binomClearedNumerator_sum_eq_zero`), and Sister Celine existence instantiation
   (`exists_binom_celine_operator`).

## Main declarations

* `Papers.arxiv_2405_00881.abelSummand`, `Papers.arxiv_2405_00881.abelSum`,
  `Papers.arxiv_2405_00881.abelWZCert`: Abel summand, Abel sum, and Ekhad–Majewicz WZ
  certificate.
* `Papers.arxiv_2405_00881.abelSummand_wz_eq_sub`,
  `Papers.arxiv_2405_00881.abelSum_recurrence_eq_zero`,
  `Papers.arxiv_2405_00881.abelClosedForm_recurrence_eq_zero`: WZ telescoping identity and
  functional recurrence.
* `Papers.arxiv_2405_00881.mul_abel_poly_identity`,
  `Papers.arxiv_2405_00881.abel_identity`,
  `Papers.arxiv_2405_00881.abelSum_eq_closedForm`: cleared commutative-ring Abel identity and
  general-field Abel identity proved via the WZ recurrence.
* `Papers.arxiv_2405_00881.celineSum`,
  `Papers.arxiv_2405_00881.finsum_double_shift_eq_zero`,
  `Papers.arxiv_2405_00881.celineSum_recurrence_eq_zero`,
  `Papers.arxiv_2405_00881.exists_celine_poly_operator`,
  `Papers.arxiv_2405_00881.exists_celine_poly_operator_linear`: Sister Celine summation and
  operator-existence theorems.
* `Papers.arxiv_2405_00881.binomClearedNumerator`,
  `Papers.arxiv_2405_00881.choose_mul_eval_binomClearedNumerator`,
  `Papers.arxiv_2405_00881.binomClearedNumerator_natDegree_le`,
  `Papers.arxiv_2405_00881.pascal_binomClearedNumerator_sum_eq_zero`,
  `Papers.arxiv_2405_00881.exists_binom_celine_operator`: cleared binomial shift numerators,
  exact evaluation certificate, Pascal annihilator, and order-$(1, 1)$ operator existence.

## Source correspondence

* Part II, Equation (8) (`main.tex`, lines 158–162): `abel_identity`, `abelSum_eq_closedForm`,
  `mul_abel_poly_identity`.
* Part II, Ekhad–Majewicz WZ proof and Equation (9) (`main.tex`, lines 164–182): `abelSummand`,
  `abelSum`, `abelWZCert`, `abelSummand_wz_eq_sub`, `abelSum_recurrence_eq_zero_of_ne`,
  `abelSum_recurrence_eq_zero`, `abelClosedForm_recurrence_eq_zero`.
* Part II, Sister Celine's technique, Equations (10)–(11) (`main.tex`, lines 183–206): `celineSum`,
  `finsum_double_shift_eq_zero`, `celineSum_recurrence_eq_zero`, `exists_celine_poly_operator`,
  `exists_celine_poly_operator_linear`, `binomClearedNumerator`,
  `choose_mul_eval_binomClearedNumerator`, `binomClearedNumerator_natDegree_le`,
  `pascal_binomClearedNumerator_sum_eq_zero`, `exists_binom_celine_operator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00881

open scoped Polynomial

/-! ### Part 1: Abel's Identity and the Ekhad–Majewicz WZ Proof -/

section AbelWZ

variable {K : Type*} [Field K]

/-- The summand $\binom{n}{k} (r + k)^{k - 1} (s - k)^{n - k}$ of Abel's identity for $k \le n$,
extended by $0$ for $k > n$. -/
def abelSummand (n k : ℕ) (r s : K) : K :=
  if k ≤ n then (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1) * (s - (k : K)) ^ (n - k) else 0

/-- Definitional unfolding of `abelSummand`. -/
theorem abelSummand_def (n k : ℕ) (r s : K) :
    abelSummand n k r s =
      if k ≤ n then
        (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1) * (s - (k : K)) ^ (n - k)
      else 0 := by
  rfl

@[simp, grind =]
theorem abelSummand_of_le {n k : ℕ} (hk : k ≤ n) (r s : K) :
    abelSummand n k r s =
      (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1) * (s - (k : K)) ^ (n - k) := by
  simp [abelSummand, hk]

@[simp, grind =]
theorem abelSummand_of_lt {n k : ℕ} (hk : n < k) (r s : K) :
    abelSummand n k r s = 0 := by
  rw [abelSummand, ite_eq_right (not_le.mpr hk)]

/-- Evaluation of the $k = 0$ Abel summand $F_{n, 0}(r, s) = r^{-1} s^n$. -/
theorem abelSummand_zero_right (n : ℕ) (r s : K) :
    abelSummand n 0 r s = r⁻¹ * s ^ n := by
  simp [abelSummand]

/-- The Abel sum $a_n(r, s) = \sum_{k=0}^n \binom{n}{k} (r + k)^{k - 1} (s - k)^{n - k}$. -/
def abelSum (n : ℕ) (r s : K) : K :=
  ∑ k ∈ Finset.range (n + 1), abelSummand n k r s

/-- Definitional unfolding of `abelSum` as a finite sum over `Finset.range (n + 1)`. -/
theorem abelSum_def (n : ℕ) (r s : K) :
    abelSum n r s = ∑ k ∈ Finset.range (n + 1), abelSummand n k r s := by rfl

@[simp, grind =]
theorem abelSum_zero (r s : K) : abelSum 0 r s = r⁻¹ := by
  simp [abelSum, abelSummand]

/-- Initial value $a_1(r, s) = (r + s) / r$ of the Abel sum when $r \ne 0$. -/
theorem abelSum_one {r : K} (hr : r ≠ 0) (s : K) :
    abelSum 1 r s = (r + s) / r := by
  rw [abelSum, Finset.sum_range_succ, Finset.sum_range_one]
  simp [abelSummand]; field_simp [hr]; ring

/-- The Ekhad–Majewicz WZ certificate
$G_{n, k}(r, s) = (s - n) \binom{n - 1}{k - 1} (k + r)^{k - 1} (s - k)^{n - k - 1}$ for
$1 \le k \le n$, extended by $0$ outside $1 \le k \le n$. -/
def abelWZCert (n k : ℕ) (r s : K) : K :=
  if 1 ≤ k ∧ k ≤ n then
    (s - (n : K)) * ((n - 1).choose (k - 1) : K) *
      ((k : K) + r) ^ (k - 1) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) - 1)
  else 0

/-- Definitional unfolding of `abelWZCert`. -/
theorem abelWZCert_def (n k : ℕ) (r s : K) :
    abelWZCert n k r s =
      if 1 ≤ k ∧ k ≤ n then
        (s - (n : K)) * ((n - 1).choose (k - 1) : K) *
          ((k : K) + r) ^ (k - 1) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) - 1)
      else 0 := by rfl

@[simp, grind =]
theorem abelWZCert_zero (n : ℕ) (r s : K) : abelWZCert n 0 r s = 0 := by
  simp [abelWZCert]

@[simp, grind =]
theorem abelWZCert_of_gt {n k : ℕ} (hk : n < k) (r s : K) : abelWZCert n k r s = 0 := by
  rw [abelWZCert, ite_eq_right]; omega

/-- Upper telescoping boundary vanishing $G_{n, n+1}(r, s) = 0$. -/
theorem abelWZCert_succ_self (n : ℕ) (r s : K) : abelWZCert n (n + 1) r s = 0 :=
  abelWZCert_of_gt (Nat.lt_succ_self n) r s

private lemma choose_sub_absorption {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n.choose k : K) - ((n - 1).choose k : K) = ((n - 1).choose (k - 1) : K) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcast := congr_arg (Nat.cast (R := K)) (Nat.choose_succ_succ' n' k')
  simp only [Nat.add_sub_cancel, Nat.cast_add] at hcast ⊢
  rw [hcast]; ring

private lemma choose_mul_absorption_left {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : K) * (n.choose k : K) = (n : K) * ((n - 1).choose (k - 1) : K) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcast := congr_arg (Nat.cast (R := K)) (Nat.add_one_mul_choose_eq n' k').symm
  simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast ⊢
  rw [mul_comm, hcast]

private lemma choose_mul_absorption_right {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    ((n : K) - (k : K)) * (n.choose k : K) = (n : K) * ((n - 1).choose k : K) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcast := congr_arg (Nat.cast (R := K)) (Nat.choose_mul_succ_eq n' k).symm
  simp only [Nat.add_sub_cancel] at hcast ⊢
  rw [Nat.cast_mul, Nat.cast_sub hkn, Nat.cast_mul] at hcast
  rw [mul_comm, hcast, mul_comm]

private lemma abel_wz_part1 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (r : K) {s : K} (hsn : s ≠ (n : K)) :
    abelSummand n k r s - s * abelSummand (n - 1) k r s = abelWZCert n k r s := by
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [abelSummand_zero_right, abelSummand_zero_right, abelWZCert_zero]
    simp only [Nat.add_sub_cancel, pow_succ]; ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    by_cases hkn : k ≤ n
    · rcases eq_or_lt_of_le hkn with rfl | hklt
      · rw [abelSummand_of_le le_rfl, abelSummand_of_lt (by omega : k - 1 < k), abelWZCert_def,
          ite_eq_left ⟨hk1, le_rfl⟩, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
          Nat.sub_self, pow_zero, Nat.choose_self, Nat.choose_self, Nat.cast_one,
          show ((k : ℤ) - (k : ℤ) - 1) = -1 by omega, zpow_neg_one]
        field_simp [sub_ne_zero.mpr hsn]; ring
      · rw [abelSummand_of_le hkn, abelSummand_of_le (by omega), abelWZCert_def,
          ite_eq_left ⟨hk1, hkn⟩, show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
          show ((n : ℤ) - (k : ℤ) - 1) = ((n - 1 - k : ℕ) : ℤ) by omega, zpow_natCast,
          show n - k = (n - 1 - k) + 1 by omega, pow_succ]
        have hch1 := choose_sub_absorption (K := K) hn hk1
        have hch2 := choose_mul_absorption_right (K := K) hn hkn
        have hsum : (n.choose k : K) = ((n - 1).choose (k - 1) : K) + ((n - 1).choose k : K) := by
          calc (n.choose k : K) = ((n.choose k : K) - ((n - 1).choose k : K)) +
                ((n - 1).choose k : K) := by ring
            _ = ((n - 1).choose (k - 1) : K) + ((n - 1).choose k : K) := by rw [hch1]
        have hkey : (n.choose k : K) * (s - (k : K)) - s * ((n - 1).choose k : K) =
            (s - (n : K)) * ((n - 1).choose (k - 1) : K) := by
          calc (n.choose k : K) * (s - (k : K)) - s * ((n - 1).choose k : K)
              = s * ((n.choose k : K) - ((n - 1).choose k : K)) -
                  ((n : K) * (n.choose k : K) - ((n : K) - (k : K)) * (n.choose k : K)) := by ring
            _ = (s - (n : K)) * ((n - 1).choose (k - 1) : K) := by rw [hch1, hch2, hsum]; ring
        calc (n.choose k : K) * (r + (k : K)) ^ (k - 1) *
                ((s - (k : K)) ^ (n - 1 - k) * (s - (k : K))) -
              s * (((n - 1).choose k : K) * (r + (k : K)) ^ (k - 1) * (s - (k : K)) ^ (n - 1 - k))
            = ((n.choose k : K) * (s - (k : K)) - s * ((n - 1).choose k : K)) *
                (r + (k : K)) ^ (k - 1) * (s - (k : K)) ^ (n - 1 - k) := by ring
          _ = (s - (n : K)) * ((n - 1).choose (k - 1) : K) *
                ((k : K) + r) ^ (k - 1) * (s - (k : K)) ^ (n - 1 - k) := by rw [hkey]; ring
    · have hgt : n < k := not_le.mp hkn
      rw [abelSummand_of_lt hgt, abelSummand_of_lt (by omega), abelWZCert_of_gt hgt]; ring

/-- The Ekhad–Majewicz WZ telescoping identity for the Abel summand:
for $n \ge 2$, $r + 1 \ne 0$, and $s \ne n$,
$F_{n,k}(r,s) - s F_{n-1,k}(r,s) - (n+r) F_{n-1,k}(r+1,s-1) + (n-1)(r+s) F_{n-2,k}(r+1,s-1)
= G_{n,k}(r,s) - G_{n,k+1}(r,s)$. -/
theorem abelSummand_wz_eq_sub {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {r s : K} (hr1 : r + 1 ≠ 0) (hsn : s ≠ (n : K)) :
    abelSummand n k r s - s * abelSummand (n - 1) k r s -
        ((n : K) + r) * abelSummand (n - 1) k (r + 1) (s - 1) +
        ((n : K) - 1) * (r + s) * abelSummand (n - 2) k (r + 1) (s - 1) =
      abelWZCert n k r s - abelWZCert n (k + 1) r s := by
  have hn1 : 1 ≤ n := by omega
  have hp1 := abel_wz_part1 hn1 k r hsn
  suffices hp2 :
      ((n : K) + r) * abelSummand (n - 1) k (r + 1) (s - 1) -
        ((n : K) - 1) * (r + s) * abelSummand (n - 2) k (r + 1) (s - 1) =
      abelWZCert n (k + 1) r s by
    calc abelSummand n k r s - s * abelSummand (n - 1) k r s -
            ((n : K) + r) * abelSummand (n - 1) k (r + 1) (s - 1) +
            ((n : K) - 1) * (r + s) * abelSummand (n - 2) k (r + 1) (s - 1)
        = (abelSummand n k r s - s * abelSummand (n - 1) k r s) -
            (((n : K) + r) * abelSummand (n - 1) k (r + 1) (s - 1) -
              ((n : K) - 1) * (r + s) * abelSummand (n - 2) k (r + 1) (s - 1)) := by ring
      _ = abelWZCert n k r s - abelWZCert n (k + 1) r s := by rw [hp1, hp2]
  have hn1_ge : 1 ≤ n - 1 := by omega
  by_cases hk : k ≤ n - 1
  · rw [abelWZCert_def, ite_eq_left (by omega : 1 ≤ k + 1 ∧ k + 1 ≤ n)]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [abelSummand_zero_right, abelSummand_zero_right,
        show ((n : ℤ) - ((0 + 1 : ℕ) : ℤ) - 1) = ((n - 2 : ℕ) : ℤ) by omega, zpow_natCast,
        show n - 1 = (n - 2) + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, pow_zero]
      field_simp [hr1]; ring
    · rcases eq_or_lt_of_le hk with hkeq | hklt
      · rw [abelSummand_of_le hk, abelSummand_of_lt (by omega : n - 2 < k),
          show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
          show n - 1 - k = 0 by omega, pow_zero,
          show ((n : ℤ) - ((k + 1 : ℕ) : ℤ) - 1) = -1 by omega, zpow_neg_one]
        subst hkeq
        simp only [Nat.choose_self, Nat.cast_one, Nat.add_sub_cancel, Nat.cast_add,
          Nat.cast_sub hn1]
        have hsub : s - ((n : K) - 1 + 1) ≠ 0 := by convert sub_ne_zero.mpr hsn using 1; ring
        have hpow_k : (r + 1 + ((n : K) - 1)) ^ (n - 1 - 1) * ((n : K) + r) =
            ((n : K) - 1 + 1 + r) ^ (n - 1) := by
          conv_rhs => rw [show n - 1 = (n - 1 - 1) + 1 by omega, pow_succ]
          ring
        field_simp [hsub]
        calc (((n : K) + r) * (r + 1 + ((n : K) - 1)) ^ (n - 1 - 1) -
                ((n : K) - 1) * (r + s) * 0) * (s - ((n : K) - 1 + 1))
            = (s - (n : K)) * ((r + 1 + ((n : K) - 1)) ^ (n - 1 - 1) * ((n : K) + r)) := by ring
          _ = (s - (n : K)) * ((n : K) - 1 + 1 + r) ^ (n - 1) := by rw [hpow_k]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        rw [abelSummand_of_le hk, abelSummand_of_le (by omega),
          show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast,
          show ((n : ℤ) - ((k + 1 : ℕ) : ℤ) - 1) = ((n - 2 - k : ℕ) : ℤ) by omega, zpow_natCast,
          show n - 1 - k = (n - 2 - k) + 1 by omega, pow_succ, Nat.add_sub_cancel]
        have hch := choose_mul_absorption_right (K := K) hn1_ge hk
        rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub hn1, Nat.cast_one] at hch
        have hpow_r : ((n : K) + r) * (r + 1 + (k : K)) ^ (k - 1) *
              (((n - 1).choose k : K) * (s - 1 - (k : K))) -
            ((n : K) - 1) * (r + s) * ((n - 2).choose k : K) * (r + 1 + (k : K)) ^ (k - 1) =
            (s - (n : K)) * ((n - 1).choose k : K) * (((k + 1 : ℕ) : K) + r) ^ k := by
          push_cast
          have hpow_succ : ((k : K) + 1 + r) ^ k =
              ((k : K) + 1 + r) ^ (k - 1) * ((k : K) + 1 + r) := by
            obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1; simp [pow_succ]
          rw [hpow_succ]
          calc ((n : K) + r) * (r + 1 + (k : K)) ^ (k - 1) *
                  (((n - 1).choose k : K) * (s - 1 - (k : K))) -
                ((n : K) - 1) * (r + s) * ((n - 2).choose k : K) * (r + 1 + (k : K)) ^ (k - 1)
              = (r + 1 + (k : K)) ^ (k - 1) *
                  (((n : K) + r) * (s - 1 - (k : K)) * ((n - 1).choose k : K) -
                    (r + s) * (((n : K) - 1) * ((n - 2).choose k : K))) := by ring
            _ = (s - (n : K)) * ((n - 1).choose k : K) *
                  (((k : K) + 1 + r) ^ (k - 1) * ((k : K) + 1 + r)) := by rw [← hch]; ring
        calc ((n : K) + r) * (((n - 1).choose k : K) * (r + 1 + (k : K)) ^ (k - 1) *
                ((s - 1 - (k : K)) ^ (n - 2 - k) * (s - 1 - (k : K)))) -
              ((n : K) - 1) * (r + s) * (((n - 2).choose k : K) *
                (r + 1 + (k : K)) ^ (k - 1) * (s - 1 - (k : K)) ^ (n - 2 - k))
            = (((n : K) + r) * (r + 1 + (k : K)) ^ (k - 1) *
                  (((n - 1).choose k : K) * (s - 1 - (k : K))) -
                ((n : K) - 1) * (r + s) * ((n - 2).choose k : K) *
                  (r + 1 + (k : K)) ^ (k - 1)) *
                (s - 1 - (k : K)) ^ (n - 2 - k) := by ring
          _ = (s - (n : K)) * ((n - 1).choose k : K) * (((k + 1 : ℕ) : K) + r) ^ k *
                (s - ((k + 1 : ℕ) : K)) ^ (n - 2 - k) := by rw [hpow_r]; push_cast; ring
  · rw [abelSummand_of_lt (not_le.mp hk), abelSummand_of_lt (by omega),
      abelWZCert_of_gt (by omega)]; ring

private lemma sum_abelSummand_range_eq (m M : ℕ) (hm : m ≤ M) (r s : K) :
    ∑ k ∈ Finset.range (M + 1), abelSummand m k r s = abelSum m r s := by
  rw [abelSum_def]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  exact abelSummand_of_lt (by omega) r s

/-- Functional recurrence for the Abel sum proved directly by summing the Ekhad–Majewicz WZ
telescoping identity over $k = 0, \dots, n$ when $2 \le n$, $r + 1 \ne 0$, and $s \ne n$. -/
theorem abelSum_recurrence_eq_zero_of_ne {n : ℕ} (hn : 2 ≤ n)
    {r s : K} (hr1 : r + 1 ≠ 0) (hsn : s ≠ (n : K)) :
    abelSum n r s - s * abelSum (n - 1) r s -
        ((n : K) + r) * abelSum (n - 1) (r + 1) (s - 1) +
        ((n : K) - 1) * (r + s) * abelSum (n - 2) (r + 1) (s - 1) = 0 := by
  have ht := Finset.sum_range_sub' (fun k ↦ abelWZCert n k r s) (n + 1)
  rw [abelWZCert_zero, abelWZCert_succ_self, sub_zero] at ht
  have hcongr : ∑ k ∈ Finset.range (n + 1),
      (abelSummand n k r s - s * abelSummand (n - 1) k r s -
        ((n : K) + r) * abelSummand (n - 1) k (r + 1) (s - 1) +
        ((n : K) - 1) * (r + s) * abelSummand (n - 2) k (r + 1) (s - 1)) = 0 := by
    rw [Finset.sum_congr rfl fun k _ ↦ abelSummand_wz_eq_sub hn k hr1 hsn, ht]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcongr
  rwa [← abelSum_def, sum_abelSummand_range_eq (n - 1) n (by omega),
    sum_abelSummand_range_eq (n - 1) n (by omega),
    sum_abelSummand_range_eq (n - 2) n (by omega)] at hcongr

/-- The closed form $(r + s)^n / r$ satisfies the Ekhad–Majewicz functional recurrence for all
$n \ge 2$ when $r \ne 0$ and $r + 1 \ne 0$. -/
theorem abelClosedForm_recurrence_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {r : K} (hr : r ≠ 0) (hr1 : r + 1 ≠ 0) (s : K) :
    (r + s) ^ n / r - s * ((r + s) ^ (n - 1) / r) -
        ((n : K) + r) * (((r + 1) + (s - 1)) ^ (n - 1) / (r + 1)) +
        ((n : K) - 1) * (r + s) * (((r + 1) + (s - 1)) ^ (n - 2) / (r + 1)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show (r + 1) + (s - 1) = r + s by ring, show 2 + m - 1 = m + 1 by omega,
    show 2 + m - 2 = m by omega, show 2 + m = m + 2 by omega,
    pow_succ (r + s) (m + 1), pow_succ (r + s) m]
  push_cast; field_simp [hr, hr1]; ring

end AbelWZ

section AbelIdentityProof

private abbrev QPoly2 := MvPolynomial (Fin 2) ℚ
private abbrev QFrac2 := FractionRing QPoly2

private noncomputable def qVarR : QFrac2 := algebraMap QPoly2 QFrac2 (MvPolynomial.X 0)
private noncomputable def qVarS : QFrac2 := algebraMap QPoly2 QFrac2 (MvPolynomial.X 1)

private lemma qVarR_add_int_ne_zero (z : ℤ) : qVarR + (z : QFrac2) ≠ 0 := by
  intro h
  have hp : (MvPolynomial.X 0 + (z : QPoly2) : QPoly2) = 0 :=
    IsFractionRing.injective QPoly2 QFrac2 (by rw [map_add, map_intCast, map_zero]; exact h)
  have hev := congr_arg (MvPolynomial.eval (![(1 : ℚ) - (z : ℚ), 0])) hp
  simp at hev

private lemma qVarS_add_int_ne_nat (z : ℤ) (m : ℕ) :
    qVarS + (z : QFrac2) ≠ (m : QFrac2) := by
  intro h
  have hp : (MvPolynomial.X 1 + (z : QPoly2) : QPoly2) = (m : QPoly2) :=
    IsFractionRing.injective QPoly2 QFrac2 (by rw [map_add, map_intCast, map_natCast]; exact h)
  have hev := congr_arg (MvPolynomial.eval (![0, (m : ℚ) + 1 - (z : ℚ)])) hp
  simp at hev

private lemma abelSum_qFrac2_eq :
    ∀ (n : ℕ) (a b : ℤ),
      abelSum n (qVarR + (a : QFrac2)) (qVarS + (b : QFrac2)) =
        ((qVarR + (a : QFrac2)) + (qVarS + (b : QFrac2))) ^ n / (qVarR + (a : QFrac2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b
    rcases n with _ | _ | m
    · rw [abelSum_zero, pow_zero, one_div]
    · simpa [pow_one] using abelSum_one (qVarR_add_int_ne_zero a) (qVarS + (b : QFrac2))
    · set r' : QFrac2 := qVarR + (a : QFrac2)
      set s' : QFrac2 := qVarS + (b : QFrac2)
      have hr : r' ≠ 0 := qVarR_add_int_ne_zero a
      have hr_shift : r' + 1 = qVarR + (((a + 1 : ℤ) : QFrac2)) := by simp [r', add_assoc]
      have hs_shift : s' - 1 = qVarS + (((b - 1 : ℤ) : QFrac2)) := by simp [s']; ring
      have hr1 : r' + 1 ≠ 0 := hr_shift ▸ qVarR_add_int_ne_zero (a + 1)
      have hsn : s' ≠ ((m + 2 : ℕ) : QFrac2) := qVarS_add_int_ne_nat b (m + 2)
      have hrec := abelSum_recurrence_eq_zero_of_ne (n := m + 2) (by omega) hr1 hsn
      have hcf := abelClosedForm_recurrence_eq_zero (n := m + 2) (by omega) hr hr1 s'
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hrec hcf
      have ih1 := ih (m + 1) (by omega) a b
      have ih2 := ih (m + 1) (by omega) (a + 1) (b - 1)
      have ih3 := ih m (by omega) (a + 1) (b - 1)
      rw [← hr_shift, ← hs_shift] at ih2 ih3
      change abelSum (m + 1) r' s' = (r' + s') ^ (m + 1) / r' at ih1
      rw [ih1, ih2, ih3] at hrec
      have hdiff : abelSum (m + 2) r' s' - (r' + s') ^ (m + 2) / r' = 0 := by
        convert sub_eq_zero_of_eq (hrec.trans hcf.symm) using 1; ring
      exact sub_eq_zero.mp hdiff

/-- Universal polynomial form of Abel's identity over any commutative ring $R$ after clearing the
$k = 0$ denominator $r$:
$s^n + \sum_{k=1}^n \binom{n}{k} r (r + k)^{k - 1} (s - k)^{n - k} = (r + s)^n$. -/
theorem mul_abel_poly_identity {R : Type*} [CommRing R] (n : ℕ) (r s : R) :
    s ^ n +
        ∑ k ∈ Finset.Ico 1 (n + 1),
          (n.choose k : R) * r * (r + (k : R)) ^ (k - 1) * (s - (k : R)) ^ (n - k) =
      (r + s) ^ n := by
  let Pℤ : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.X 1 ^ n +
      ∑ k ∈ Finset.Ico 1 (n + 1),
        (n.choose k : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 0 *
          (MvPolynomial.X 0 + (k : MvPolynomial (Fin 2) ℤ)) ^ (k - 1) *
          (MvPolynomial.X 1 - (k : MvPolynomial (Fin 2) ℤ)) ^ (n - k)
  let Qℤ : MvPolynomial (Fin 2) ℤ := (MvPolynomial.X 0 + MvPolynomial.X 1) ^ n
  suffices hPQ : Pℤ = Qℤ by
    simpa [Pℤ, Qℤ, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_X, Finset.sum_Ico_eq_sum_range] using
      congr_arg (MvPolynomial.eval₂ (Int.castRingHom R) ![r, s]) hPQ
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply IsFractionRing.injective QPoly2 QFrac2
  have hQFrac := abelSum_qFrac2_eq n 0 0
  simp only [Int.cast_zero, add_zero] at hQFrac
  have hr0 : qVarR ≠ 0 := by simpa using qVarR_add_int_ne_zero 0
  have hmul : qVarR * abelSum n qVarR qVarS = (qVarR + qVarS) ^ n := by
    rw [hQFrac, mul_div_cancel₀ _ hr0]
  have hlhs : qVarR * abelSum n qVarR qVarS =
      algebraMap QPoly2 QFrac2 (MvPolynomial.map (Int.castRingHom ℚ) Pℤ) := by
    rw [abelSum_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), mul_add,
      abelSummand_zero_right, mul_inv_cancel_left₀ hr0, Finset.mul_sum]
    simp only [Pℤ, map_add, map_pow, map_sum, map_mul, map_sub, map_natCast, MvPolynomial.map_X]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [abelSummand_of_le (by omega), show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
      zpow_natCast]
    simp only [qVarR, qVarS]; ring
  rw [← hlhs, show algebraMap QPoly2 QFrac2 (MvPolynomial.map (Int.castRingHom ℚ) Qℤ) =
    (qVarR + qVarS) ^ n by simp [Qℤ, qVarR, qVarS], hmul]

/-- **Abel's identity**: over every field $K$, for every $n \in \mathbb{N}$, $r, s \in K$ with
$r \ne 0$,
$\sum_{k=0}^n \binom{n}{k} (r + k)^{k - 1} (s - k)^{n - k} = \frac{(r + s)^n}{r}$. -/
theorem abel_identity {K : Type*} [Field K] (n : ℕ) (r s : K) (hr : r ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (r + (k : K)) ^ ((k : ℤ) - 1) * (s - (k : K)) ^ (n - k) =
      (r + s) ^ n / r := by
  rw [eq_div_iff hr, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), add_mul, Finset.sum_mul,
    ← mul_abel_poly_identity n r s]
  congr 1
  · simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, sub_zero,
      zero_sub, zpow_neg_one, one_mul, Nat.sub_zero]
    field_simp [hr]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]; ring

/-- Reformulation of `abel_identity` directly in terms of `abelSum`. -/
theorem abelSum_eq_closedForm {K : Type*} [Field K] (n : ℕ) {r : K} (hr : r ≠ 0) (s : K) :
    abelSum n r s = (r + s) ^ n / r := by
  rw [abelSum_def, ← abel_identity n r s hr]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact abelSummand_of_le (by omega) r s

/-- The Ekhad–Majewicz functional recurrence holds unconditionally for all $n \ge 2$, $r \ne 0$,
and $r + 1 \ne 0$ (even at $s = n$, where the WZ certificate has a removable singularity). -/
theorem abelSum_recurrence_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {r : K} (hr : r ≠ 0) (hr1 : r + 1 ≠ 0) (s : K) :
    abelSum n r s - s * abelSum (n - 1) r s -
        ((n : K) + r) * abelSum (n - 1) (r + 1) (s - 1) +
        ((n : K) - 1) * (r + s) * abelSum (n - 2) (r + 1) (s - 1) = 0 := by
  rw [abelSum_eq_closedForm n hr s, abelSum_eq_closedForm (n - 1) hr s,
    abelSum_eq_closedForm (n - 1) hr1 (s - 1), abelSum_eq_closedForm (n - 2) hr1 (s - 1)]
  exact abelClosedForm_recurrence_eq_zero hn hr hr1 s

end AbelIdentityProof

/-! ### Part 2: Sister Celine's Summation and Existence Theory -/

section SisterCeline

/-- Bilateral hypergeometric-style sum $a_m = \sum_{k \in \mathbb{Z}} F(m, k)$ over a commutative
ring, defined via finitely supported summation. -/
noncomputable def celineSum {R : Type*} [CommRing R] (F : ℕ → ℤ → R) (m : ℕ) : R :=
  ∑ᶠ k : ℤ, F m k

/-- Definitional unfolding of `celineSum` as a bilateral finitely supported sum over `ℤ`. -/
theorem celineSum_def {R : Type*} [CommRing R] (F : ℕ → ℤ → R) (m : ℕ) :
    celineSum F m = ∑ᶠ k : ℤ, F m k := by
  rfl

private lemma finiteSupport_shift_int {R : Type*} [Zero R] {g : ℤ → R}
    (hg : (Function.support g).Finite) (s : ℤ) :
    (Function.support fun k : ℤ ↦ g (k + s)).Finite :=
  hg.preimage (add_left_injective s).injOn

private lemma finsum_shift_int {R : Type*} [AddCommMonoid R] (g : ℤ → R) (s : ℤ) :
    (∑ᶠ k : ℤ, g (k + s)) = ∑ᶠ k : ℤ, g k :=
  finsum_comp_equiv (Equiv.addRight s)

/-- Double-sum shift-invariance principle for finitely supported bilateral sequences: if each
$g_{i, j} : \mathbb{Z} \to R$ has finite support and
$\sum_{i=0}^L \sum_{j=0}^M b_{i, j} g_{i, j}(k + s_j) = 0$ for every $k \in \mathbb{Z}$, then
$\sum_{i=0}^L \sum_{j=0}^M b_{i, j} \sum_{k \in \mathbb{Z}} g_{i, j}(k) = 0$. -/
theorem finsum_double_shift_eq_zero {R : Type*} [CommRing R] {L M : ℕ}
    (b : Fin (L + 1) → Fin (M + 1) → R) (g : Fin (L + 1) → Fin (M + 1) → ℤ → R)
    (s : Fin (M + 1) → ℤ)
    (hsupp : ∀ i j, Function.HasFiniteSupport (g i j))
    (hrec : ∀ k : ℤ, ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), b i j * g i j (k + s j) = 0) :
    ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), b i j * (∑ᶠ k : ℤ, g i j k) = 0 := by
  have hzero : (∑ᶠ k : ℤ, ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), b i j * g i j (k + s j)) = 0 := by
    simp [hrec]
  have hinner : ∀ i j, Function.HasFiniteSupport (fun k : ℤ ↦ b i j * g i j (k + s j)) :=
    fun i j ↦ (finiteSupport_shift_int (hsupp i j) (s j)).subset fun _ hk ↦ right_ne_zero_of_mul hk
  have houter : ∀ i, Function.HasFiniteSupport
      (fun k : ℤ ↦ ∑ j : Fin (M + 1), b i j * g i j (k + s j)) := fun i ↦
    ((Set.finite_univ (α := Fin (M + 1))).biUnion fun j _ ↦ hinner i j).subset fun k hk ↦ by
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.mp hk)
      exact Set.mem_iUnion₂.mpr ⟨j, Set.mem_univ j, hj⟩
  rw [finsum_sum_comm Finset.univ _ (fun i _ ↦ houter i)] at hzero
  have hstep : ∀ i : Fin (L + 1),
      (∑ᶠ k : ℤ, ∑ j : Fin (M + 1), b i j * g i j (k + s j)) =
        ∑ j : Fin (M + 1), b i j * (∑ᶠ k : ℤ, g i j k) := fun i ↦ by
    rw [finsum_sum_comm Finset.univ _ (fun j _ ↦ hinner i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_finsum' _ (b i j) (finiteSupport_shift_int (hsupp i j) (s j)), finsum_shift_int]
  simpa [hstep] using hzero

/-- **Sister Celine's summation theorem**: if $F(m, \cdot)$ has finite support for every $m$ and
the shifted summand combination $\sum_{i=0}^L \sum_{j=0}^M b_{i,j} F(n + i, k + j) = 0$ holds for
every $k \in \mathbb{Z}$, then the sums $a_m = \sum_{k \in \mathbb{Z}} F(m, k)$ satisfy the pure
recurrence $\sum_{i=0}^L c_i a_{n + i} = 0$ with $c_i = \sum_{j=0}^M b_{i,j}$. -/
theorem celineSum_recurrence_eq_zero {R : Type*} [CommRing R]
    {F : ℕ → ℤ → R} (hsupp : ∀ m : ℕ, (Function.support (F m)).Finite)
    {L M : ℕ} (n : ℕ) (b : Fin (L + 1) → Fin (M + 1) → R)
    (hrec : ∀ k : ℤ, ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), b i j * F (n + i.1) (k + j.1) = 0) :
    ∑ i : Fin (L + 1), (∑ j : Fin (M + 1), b i j) * celineSum F (n + i.1) = 0 := by
  have h := finsum_double_shift_eq_zero b (fun i _ k ↦ F (n + i.1) k) (fun j ↦ (j.1 : ℤ))
    (fun i _ ↦ hsupp (n + i.1)) hrec
  simpa [Finset.sum_mul, celineSum_def] using h

/-- **Sister Celine operator existence**: over any field $E$, if cleared numerator polynomials
$N_{i,j}(X) \in E[X]$ have $\deg N_{i,j} \le d$ and $d + 1 < (L + 1)(M + 1)$, then there exist
coefficients $b : \mathrm{Fin}(L + 1) \to \mathrm{Fin}(M + 1) \to E$, not all zero, such that
$\sum_{i=0}^L \sum_{j=0}^M b_{i,j} N_{i,j}(X) = 0$ as a polynomial (and hence upon evaluation at
every $x \in E$). -/
theorem exists_celine_poly_operator {E : Type*} [Field E] {L M d : ℕ}
    (N : Fin (L + 1) → Fin (M + 1) → E[X])
    (hdeg : ∀ i j, (N i j).natDegree ≤ d)
    (hdim : d + 1 < (L + 1) * (M + 1)) :
    ∃ b : Fin (L + 1) → Fin (M + 1) → E,
      b ≠ 0 ∧ ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), Polynomial.C (b i j) * N i j = 0 := by
  have hmem : ∀ p : Fin (L + 1) × Fin (M + 1), N p.1 p.2 ∈ Polynomial.degreeLT E (d + 1) := by
    intro p; rw [Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le (hdeg p.1 p.2)
  let φ₀ : (Fin (L + 1) × Fin (M + 1) → E) →ₗ[E] Polynomial.degreeLT E (d + 1) :=
    { toFun := fun c ↦ ⟨∑ p, c p • N p.1 p.2,
        Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (c p) (hmem p)⟩
      map_add' := fun _ _ ↦ by ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [mul_smul, Finset.smul_sum] }
  let φ : (Fin (L + 1) × Fin (M + 1) → E) →ₗ[E] (Fin (d + 1) → E) :=
    (Polynomial.degreeLTEquiv E (d + 1)).toLinearMap.comp φ₀
  have hnot_inj : ¬Function.Injective φ := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨c, hc0, hcnz⟩ := hnot_inj
  have hφ₀ : φ₀ c = 0 := (Polynomial.degreeLTEquiv E (d + 1)).injective (by simpa [φ] using hc0)
  refine ⟨fun i j ↦ c (i, j),
    fun hb0 ↦ hcnz (funext fun ⟨i, j⟩ ↦ congr_fun (congr_fun hb0 i) j), ?_⟩
  have hval : (φ₀ c : E[X]) = 0 := congr_arg Subtype.val hφ₀
  change ∑ p : Fin (L + 1) × Fin (M + 1), c p • N p.1 p.2 = 0 at hval
  rw [Fintype.sum_prod_type] at hval
  simpa [Polynomial.smul_eq_C_mul] using hval

/-- Linear-degree Sister Celine solvability: whenever numerator polynomial families $N_{L, M}$
satisfy $\deg N_{L, M}(i, j) \le A (L + M) + B$, there exist shift orders $(L, M)$ admitting a
nonzero annihilating polynomial operator. -/
theorem exists_celine_poly_operator_linear {E : Type*} [Field E] (A B : ℕ)
    (N : ∀ L M : ℕ, Fin (L + 1) → Fin (M + 1) → E[X])
    (hdeg : ∀ L M (i : Fin (L + 1)) (j : Fin (M + 1)),
      (N L M i j).natDegree ≤ A * (L + M) + B) :
    ∃ L M : ℕ, ∃ b : Fin (L + 1) → Fin (M + 1) → E,
      b ≠ 0 ∧ ∑ i : Fin (L + 1), ∑ j : Fin (M + 1), Polynomial.C (b i j) * N L M i j = 0 :=
  ⟨2 * A + B + 1, 2 * A + B + 1,
    exists_celine_poly_operator (N (2 * A + B + 1) (2 * A + B + 1))
      (hdeg (2 * A + B + 1) (2 * A + B + 1)) (by nlinarith)⟩

/-- Cleared polynomial numerators over a commutative ring $R$ for the Sister Celine binomial shift
ratios $\binom{n + i}{k + j} / \binom{n}{k}$ at fixed $n \in \mathbb{N}$: multiplying by the common
denominator $\prod_{u=0}^{M-1} (k + 1 + u) \cdot \prod_{v=0}^{L-1} (n + L - v - k)$ produces
$N_{i,j}(X) = (\prod_{t=0}^{i-1} (n + 1 + t)) (\prod_{u=j}^{M-1} (X + 1 + u))
(\prod_{v=0}^{L + j - i - 1} (n + L - v - X))$, of $X$-degree at most $L + M - i \le L + M$. -/
noncomputable def binomClearedNumerator {R : Type*} [CommRing R] (n L M : ℕ)
    (i : Fin (L + 1)) (j : Fin (M + 1)) : R[X] :=
  (∏ t ∈ Finset.range i.1, Polynomial.C ((n + 1 + t : ℕ) : R)) *
    (∏ u ∈ Finset.Ico j.1 M, (Polynomial.X + Polynomial.C ((1 + u : ℕ) : R))) *
    (∏ v ∈ Finset.range (L + j.1 - i.1),
      (Polynomial.C ((n : R) + (L : R) - (v : R)) - Polynomial.X))

/-- Definitional unfolding of `binomClearedNumerator`. -/
theorem binomClearedNumerator_def {R : Type*} [CommRing R] (n L M : ℕ)
    (i : Fin (L + 1)) (j : Fin (M + 1)) :
    binomClearedNumerator (R := R) n L M i j =
      (∏ t ∈ Finset.range i.1, Polynomial.C ((n + 1 + t : ℕ) : R)) *
        (∏ u ∈ Finset.Ico j.1 M, (Polynomial.X + Polynomial.C ((1 + u : ℕ) : R))) *
        (∏ v ∈ Finset.range (L + j.1 - i.1),
          (Polynomial.C ((n : R) + (L : R) - (v : R)) - Polynomial.X)) := by
  rfl

@[simp, grind =]
theorem eval_binomClearedNumerator {R : Type*} [CommRing R] (n L M : ℕ)
    (i : Fin (L + 1)) (j : Fin (M + 1)) (x : R) :
    (binomClearedNumerator (R := R) n L M i j).eval x =
      (∏ t ∈ Finset.range i.1, ((n + 1 + t : ℕ) : R)) *
        (∏ u ∈ Finset.Ico j.1 M, (x + ((1 + u : ℕ) : R))) *
        (∏ v ∈ Finset.range (L + j.1 - i.1), ((n : R) + (L : R) - (v : R) - x)) := by
  simp [binomClearedNumerator_def, Polynomial.eval_prod]

private lemma factorial_mul_prod_rising (a m : ℕ) :
    (a.factorial : ℤ) * (∏ t ∈ Finset.range m, ((a : ℤ) + 1 + (t : ℤ))) =
      ((a + m).factorial : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast; ring

private lemma factorial_mul_prod_descending (a d : ℕ) :
    (a.factorial : ℤ) * (∏ w ∈ Finset.range d, ((a : ℤ) + (d : ℤ) - (w : ℤ))) =
      ((a + d).factorial : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ w ∈ Finset.range d, ((a : ℤ) + ((d + 1 : ℕ) : ℤ) - ((w + 1 : ℕ) : ℤ))) =
        ∏ w ∈ Finset.range d, ((a : ℤ) + (d : ℤ) - (w : ℤ)) :=
      Finset.prod_congr rfl fun w _ ↦ by push_cast; ring
    rw [hshift, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast; ring

private lemma choose_mul_eval_binomClearedNumerator_int
    (n k L M : ℕ) (i : Fin (L + 1)) (j : Fin (M + 1)) :
    (n.choose k : ℤ) * (binomClearedNumerator (R := ℤ) n L M i j).eval (k : ℤ) =
      ((n + i.1).choose (k + j.1) : ℤ) *
        (∏ u ∈ Finset.range M, ((k : ℤ) + 1 + (u : ℤ))) *
        (∏ v ∈ Finset.range L, ((n : ℤ) + (L : ℤ) - (v : ℤ) - (k : ℤ))) := by
  have hi : i.1 ≤ L := Nat.lt_succ_iff.mp i.2
  have hj : j.1 ≤ M := Nat.lt_succ_iff.mp j.2
  rw [eval_binomClearedNumerator]
  by_cases hkn : n < k
  · rw [Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero, zero_mul]
    by_cases hshift : n + i.1 < k + j.1
    · rw [Nat.choose_eq_zero_of_lt hshift, Nat.cast_zero, zero_mul, zero_mul]
    · push Not at hshift
      have hv0 : n + L - k ∈ Finset.range L := Finset.mem_range.mpr (by omega)
      have hprod0 : (∏ v ∈ Finset.range L, ((n : ℤ) + (L : ℤ) - (v : ℤ) - (k : ℤ))) = 0 :=
        Finset.prod_eq_zero hv0 (by
          rw [Nat.cast_sub (by omega : k ≤ n + L), Nat.cast_add]; ring)
      rw [hprod0, mul_zero]
  · push Not at hkn
    by_cases hshift : n + i.1 < k + j.1
    · rw [Nat.choose_eq_zero_of_lt hshift, Nat.cast_zero, zero_mul, zero_mul]
      have hv0 : n + L - k ∈ Finset.range (L + j.1 - i.1) := Finset.mem_range.mpr (by omega)
      have hprod0 : (∏ v ∈ Finset.range (L + j.1 - i.1),
          ((n : ℤ) + (L : ℤ) - (v : ℤ) - (k : ℤ))) = 0 :=
        Finset.prod_eq_zero hv0 (by
          rw [Nat.cast_sub (by omega : k ≤ n + L), Nat.cast_add]; ring)
      rw [hprod0, mul_zero, mul_zero]
    · push Not at hshift
      set Pt : ℤ := ∏ t ∈ Finset.range i.1, ((n + 1 + t : ℕ) : ℤ)
      set Pu_hi : ℤ := ∏ u ∈ Finset.Ico j.1 M, ((k : ℤ) + ((1 + u : ℕ) : ℤ))
      set Pu_lo : ℤ := ∏ u ∈ Finset.range j.1, ((k : ℤ) + 1 + (u : ℤ))
      set Pu_all : ℤ := ∏ u ∈ Finset.range M, ((k : ℤ) + 1 + (u : ℤ))
      set Pv_lhs : ℤ := ∏ v ∈ Finset.range (L + j.1 - i.1),
        ((n : ℤ) + (L : ℤ) - (v : ℤ) - (k : ℤ))
      set Pv_rhs : ℤ := ∏ v ∈ Finset.range L, ((n : ℤ) + (L : ℤ) - (v : ℤ) - (k : ℤ))
      have ht : (n.factorial : ℤ) * Pt = ((n + i.1).factorial : ℤ) := by
        simpa [Pt, Nat.cast_add, Nat.cast_one, add_assoc] using factorial_mul_prod_rising n i.1
      have hu_eq : Pu_hi = ∏ u ∈ Finset.Ico j.1 M, ((k : ℤ) + 1 + (u : ℤ)) :=
        Finset.prod_congr rfl fun u _ ↦ by push_cast; ring
      have hu_split : Pu_lo * Pu_hi = Pu_all := by
        rw [hu_eq]
        exact Finset.prod_range_mul_prod_Ico (fun u ↦ (k : ℤ) + 1 + (u : ℤ)) hj
      have hu_lo : (k.factorial : ℤ) * Pu_lo = ((k + j.1).factorial : ℤ) :=
        factorial_mul_prod_rising k j.1
      have hu_comb : ((k + j.1).factorial : ℤ) * Pu_hi = (k.factorial : ℤ) * Pu_all := by
        rw [← hu_lo, mul_assoc, hu_split]
      have hv_lhs : ((n + i.1 - (k + j.1)).factorial : ℤ) * Pv_lhs =
          ((n - k + L).factorial : ℤ) := by
        have h := factorial_mul_prod_descending (n + i.1 - (k + j.1)) (L + j.1 - i.1)
        have hsum : n + i.1 - (k + j.1) + (L + j.1 - i.1) = n - k + L := by omega
        have hp : (∏ w ∈ Finset.range (L + j.1 - i.1),
            (((n + i.1 - (k + j.1) : ℕ) : ℤ) + ((L + j.1 - i.1 : ℕ) : ℤ) - (w : ℤ))) = Pv_lhs :=
          Finset.prod_congr rfl fun w _ ↦ by
            rw [Nat.cast_sub hshift, Nat.cast_sub (by omega : i.1 ≤ L + j.1)]
            push_cast; ring
        rwa [hsum, hp] at h
      have hv_rhs : ((n - k).factorial : ℤ) * Pv_rhs = ((n - k + L).factorial : ℤ) := by
        have h := factorial_mul_prod_descending (n - k) L
        have hp : (∏ w ∈ Finset.range L, (((n - k : ℕ) : ℤ) + (L : ℤ) - (w : ℤ))) = Pv_rhs :=
          Finset.prod_congr rfl fun w _ ↦ by rw [Nat.cast_sub hkn]; ring
        rwa [hp] at h
      have hch1 : (n.choose k : ℤ) * (k.factorial : ℤ) * ((n - k).factorial : ℤ) =
          (n.factorial : ℤ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hch2 : ((n + i.1).choose (k + j.1) : ℤ) * ((k + j.1).factorial : ℤ) *
          ((n + i.1 - (k + j.1)).factorial : ℤ) = ((n + i.1).factorial : ℤ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hshift
      have hD : (k.factorial : ℤ) * ((k + j.1).factorial : ℤ) *
          ((n - k).factorial : ℤ) * ((n + i.1 - (k + j.1)).factorial : ℤ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_right_cancel₀ hD
      calc (n.choose k : ℤ) * (Pt * Pu_hi * Pv_lhs) *
              ((k.factorial : ℤ) * ((k + j.1).factorial : ℤ) *
                ((n - k).factorial : ℤ) * ((n + i.1 - (k + j.1)).factorial : ℤ))
          = ((n.choose k : ℤ) * (k.factorial : ℤ) * ((n - k).factorial : ℤ)) * Pt *
              (((k + j.1).factorial : ℤ) * Pu_hi) *
              (((n + i.1 - (k + j.1)).factorial : ℤ) * Pv_lhs) := by ring
        _ = ((n + i.1).factorial : ℤ) * ((k.factorial : ℤ) * Pu_all) *
              ((n - k + L).factorial : ℤ) := by rw [hch1, ht, hu_comb, hv_lhs]
        _ = (((n + i.1).choose (k + j.1) : ℤ) * ((k + j.1).factorial : ℤ) *
              ((n + i.1 - (k + j.1)).factorial : ℤ)) *
              ((k.factorial : ℤ) * Pu_all) * (((n - k).factorial : ℤ) * Pv_rhs) := by
              rw [hch2, hv_rhs]
        _ = ((n + i.1).choose (k + j.1) : ℤ) * Pu_all * Pv_rhs *
              ((k.factorial : ℤ) * ((k + j.1).factorial : ℤ) *
                ((n - k).factorial : ℤ) * ((n + i.1 - (k + j.1)).factorial : ℤ)) := by ring

/-- Exact cleared evaluation certificate for `binomClearedNumerator` over any commutative ring $R$:
for all $n, k, L, M \in \mathbb{N}$ and shifts $(i, j) \in \mathrm{Fin}(L + 1) \times
\mathrm{Fin}(M + 1)$, evaluating `binomClearedNumerator n L M i j` at $k$ and multiplying by
$\binom{n}{k}$ recovers $\binom{n + i}{k + j}$ times the $(i, j)$-independent common denominator
$\prod_{u=0}^{M-1} (k + 1 + u) \cdot \prod_{v=0}^{L-1} (n + L - v - k)$. -/
theorem choose_mul_eval_binomClearedNumerator {R : Type*} [CommRing R]
    (n k L M : ℕ) (i : Fin (L + 1)) (j : Fin (M + 1)) :
    (n.choose k : R) * (binomClearedNumerator (R := R) n L M i j).eval (k : R) =
      ((n + i.1).choose (k + j.1) : R) *
        (∏ u ∈ Finset.range M, ((k : R) + 1 + (u : R))) *
        (∏ v ∈ Finset.range L, ((n : R) + (L : R) - (v : R) - (k : R))) := by
  have hℤ := choose_mul_eval_binomClearedNumerator_int n k L M i j
  rw [eval_binomClearedNumerator] at hℤ ⊢
  simpa only [map_mul, map_prod, map_add, map_sub, map_one, map_natCast] using
    congr_arg (Int.castRingHom R) hℤ

/-- Degree bound $\deg \mathrm{binomClearedNumerator}(n, L, M, i, j) \le L + M$ over any
commutative ring $R$. -/
theorem binomClearedNumerator_natDegree_le {R : Type*} [CommRing R] (n L M : ℕ)
    (i : Fin (L + 1)) (j : Fin (M + 1)) :
    (binomClearedNumerator (R := R) n L M i j).natDegree ≤ L + M := by
  rw [binomClearedNumerator_def]
  have hX : (Polynomial.X : R[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
  have hc : (∏ t ∈ Finset.range i.1, Polynomial.C ((n + 1 + t : ℕ) : R)).natDegree = 0 := by
    rw [← map_prod]; exact Polynomial.natDegree_C _
  have hu : (∏ u ∈ Finset.Ico j.1 M,
      (Polynomial.X + Polynomial.C ((1 + u : ℕ) : R))).natDegree ≤ M - j.1 :=
    (Polynomial.natDegree_prod_le _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ 1 fun u _ ↦ by
        have h1 := Polynomial.natDegree_add_le (Polynomial.X : R[X])
          (Polynomial.C ((1 + u : ℕ) : R))
        rw [Polynomial.natDegree_C] at h1; omega).trans_eq (by simp)
  have hv : (∏ v ∈ Finset.range (L + j.1 - i.1),
      (Polynomial.C ((n : R) + (L : R) - (v : R)) - Polynomial.X)).natDegree ≤ L + j.1 - i.1 :=
    (Polynomial.natDegree_prod_le _ _).trans <|
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ ↦ by
        have h1 := Polynomial.natDegree_sub_le
          (Polynomial.C ((n : R) + (L : R) - (v : R))) (Polynomial.X : R[X])
        rw [Polynomial.natDegree_C] at h1; omega).trans_eq (by simp)
  have hmul1 := Polynomial.natDegree_mul_le
    (p := ∏ t ∈ Finset.range i.1, Polynomial.C ((n + 1 + t : ℕ) : R))
    (q := ∏ u ∈ Finset.Ico j.1 M, (Polynomial.X + Polynomial.C ((1 + u : ℕ) : R)))
  have hmul2 := Polynomial.natDegree_mul_le
    (p := (∏ t ∈ Finset.range i.1, Polynomial.C ((n + 1 + t : ℕ) : R)) *
      (∏ u ∈ Finset.Ico j.1 M, (Polynomial.X + Polynomial.C ((1 + u : ℕ) : R))))
    (q := ∏ v ∈ Finset.range (L + j.1 - i.1),
      (Polynomial.C ((n : R) + (L : R) - (v : R)) - Polynomial.X))
  omega

/-- Explicit Sister Celine polynomial annihilator for binomial shifts at order $L = M = 1$ over any
commutative ring $R$: Pascal's recurrence weights
$b = \begin{pmatrix} 1 & 1 \\ 0 & -1 \end{pmatrix}$ satisfy
$\sum_{i=0}^1 \sum_{j=0}^1 b_{i,j} N_{i,j}(X) = 0$ identically in $R[X]$. -/
theorem pascal_binomClearedNumerator_sum_eq_zero {R : Type*} [CommRing R] (n : ℕ) :
    let b : Fin 2 → Fin 2 → R := ![![(1 : R), 1], ![0, -1]]
    ∑ i : Fin 2, ∑ j : Fin 2, Polynomial.C (b i j) * binomClearedNumerator n 1 1 i j = 0 := by
  intro b
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, binomClearedNumerator_def,
    Fin.val_zero, Fin.val_one, Nat.Ico_zero_eq_range, Finset.Ico_self, Finset.prod_empty,
    show 1 + 0 - 0 = 1 by rfl, show 1 + 1 - 0 = 2 by rfl, show 1 + 0 - 1 = 0 by rfl,
    Finset.prod_range_zero, Finset.prod_range_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
    map_zero, map_one, map_neg, map_add, map_sub, map_natCast]
  ring

/-- Concrete instantiation of Sister Celine's existence theorem on cleared binomial hypergeometric
shifts at order $L = M = 1$ (indeed $(1 + 1)(1 + 1) = 4 > 3 = (1 + 1) + 1$, matching the order of
Pascal's recurrence). -/
theorem exists_binom_celine_operator {E : Type*} [Field E] (n : ℕ) :
    ∃ b : Fin 2 → Fin 2 → E,
      b ≠ 0 ∧
        ∑ i : Fin 2, ∑ j : Fin 2,
          Polynomial.C (b i j) * binomClearedNumerator n 1 1 i j = 0 :=
  exists_celine_poly_operator (binomClearedNumerator n 1 1)
    (fun i j ↦ binomClearedNumerator_natDegree_le n 1 1 i j) (by norm_num)

end SisterCeline

end Papers.arxiv_2405_00881
