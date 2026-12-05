module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2407_08437.Defs
public import Papers.arxiv_2407_08437.QSeriesTrig
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Character Theta Bilateral Reductions and First Jacobi Product Identity

This module formalizes the bilateral character-sum reductions for $\chi_{-4}$ and $\chi_{12}$
and establishes `Lemma \ref{jacobi_plus}` (1) of Amdeberhan, Ono, and Singh (`arXiv:2407.08437`)
over an arbitrary commutative $\mathbb{Q}$-algebra $R$.

## Main declarations

- `Papers.arxiv_2407_08437.half_tsum_kronecker_neg_four_sin`: bilateral character reduction for
  $\chi_{-4}$ (`Lemma \ref{jacobi_plus}` (1) LHS).
- `Papers.arxiv_2407_08437.half_tsum_kronecker_twelve_cos`: bilateral character reduction for
  $\chi_{12}$ (`Lemma \ref{jacobi_plus}` (2) LHS).
- `Papers.arxiv_2407_08437.jacobi_plus_one`: `Lemma \ref{jacobi_plus}` (1) over an arbitrary
  commutative $\mathbb{Q}$-algebra $R$.

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 3.3:
  `Lemma \ref{jacobi_plus}` (1) (lines 506–536) and the left-hand side reduction for
  `Lemma \ref{jacobi_plus}` (2) (lines 553–560).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries
open scoped PowerSeries.WithPiTopology

section TrigIdentities
section JacobiPlusLemma

private lemma kroneckerSym_neg_four_even (m : ℤ) :
    TauCeti.kroneckerSym (-4) (2 * m) = 0 := by
  rw [TauCeti.kroneckerSym_eq_zero_iff]
  intro h
  have hdvd : 2 ∣ Int.gcd (-4) (2 * m) := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs]
    exact Nat.dvd_gcd (by decide) ⟨m.natAbs, by omega⟩
  rw [h] at hdvd
  norm_num at hdvd

private lemma kroneckerSym_neg_four_two_mul_add_one (k : ℤ) :
    TauCeti.kroneckerSym (-4) (2 * k + 1) = k.negOnePow := by
  rw [TauCeti.kroneckerSym_mod_right (Or.inl (by decide : (-4 : ℤ) ≡ 0 [ZMOD 4])), Int.emod_neg]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hmod : (2 * (2 * m) + 1) % 4 = 1 := by omega
    rw [hmod, Int.negOnePow_two_mul]
    simp
  · have hmod : (2 * (2 * m + 1) + 1) % 4 = 3 := by omega
    rw [hmod, Int.negOnePow_two_mul_add_one, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
      TauCeti.kroneckerSym_eq_jacobiSym (-4) (by decide),
      ← jacobiSym.div_four_left (a := -4) (by decide) (by decide),
      show (-4 : ℤ) / 4 = -1 by decide, jacobiSym.at_neg_one (by decide)]
    decide

private lemma kroneckerSym_neg_four_neg (n : ℤ) :
    TauCeti.kroneckerSym (-4) (-n) = -TauCeti.kroneckerSym (-4) n := by
  rw [show (-n : ℤ) = (-1 : ℤ) * n by ring,
    TauCeti.kroneckerSym_mul_right_of_ne_neg_one (by decide : (-4 : ℤ) ≠ -1) (-1) n,
    TauCeti.kroneckerSym_neg_one_right]
  simp

private lemma kroneckerSym_twelve_of_not_coprime {n : ℤ} (h : Int.gcd 12 n ≠ 1) :
    TauCeti.kroneckerSym 12 n = 0 :=
  TauCeti.kroneckerSym_eq_zero_iff.mpr h

private lemma kroneckerSym_twelve_six_mul_add_one (k : ℤ) :
    TauCeti.kroneckerSym 12 (6 * k + 1) = k.negOnePow := by
  rw [TauCeti.kroneckerSym_mod_right (Or.inl (by decide : (12 : ℤ) ≡ 0 [ZMOD 4]))]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hmod : (6 * (2 * m) + 1) % 12 = 1 := by omega
    rw [hmod, Int.negOnePow_two_mul]
    simp
  · have hmod : (6 * (2 * m + 1) + 1) % 12 = 7 := by omega
    rw [hmod, Int.negOnePow_two_mul_add_one, show (7 : ℤ) = ((7 : ℕ) : ℤ) by rfl,
      TauCeti.kroneckerSym_eq_jacobiSym 12 (by decide),
      ← jacobiSym.div_four_left (a := 12) (by decide) (by decide),
      show (12 : ℤ) / 4 = ((3 : ℕ) : ℤ) by rfl,
      jacobiSym.quadratic_reciprocity (by decide) (by decide),
      jacobiSym.mod_left, show ((7 : ℕ) : ℤ) % (3 : ℕ) = 1 by decide,
      jacobiSym.one_left]
    decide

private lemma kroneckerSym_twelve_neg (n : ℤ) :
    TauCeti.kroneckerSym 12 (-n) = TauCeti.kroneckerSym 12 n := by
  rw [neg_eq_neg_one_mul,
    TauCeti.kroneckerSym_mul_right_of_ne_neg_one (by decide : (12 : ℤ) ≠ -1) (-1) n,
    TauCeti.kroneckerSym_neg_one_right]
  simp

private lemma gcd_twelve_eq_one_iff (n : ℤ) :
    Int.gcd 12 n = 1 ↔ ∃ k : ℤ, n = 6 * k + 1 ∨ n = -(6 * k + 1) := by
  constructor
  · intro h
    have h2 : ¬ (2 : ℤ) ∣ n := by
      intro hd
      have h' : 2 ∣ Int.gcd 12 n := by
        rw [Int.gcd_eq_natAbs_gcd_natAbs]
        exact Nat.dvd_gcd (by decide) (Int.natCast_dvd.mp hd)
      rw [h] at h'; norm_num at h'
    have h3 : ¬ (3 : ℤ) ∣ n := by
      intro hd
      have h' : 3 ∣ Int.gcd 12 n := by
        rw [Int.gcd_eq_natAbs_gcd_natAbs]
        exact Nat.dvd_gcd (by decide) (Int.natCast_dvd.mp hd)
      rw [h] at h'; norm_num at h'
    have hm : n % 6 = 1 ∨ n % 6 = 5 := by omega
    rcases hm with hm1 | hm5
    · exact ⟨n / 6, Or.inl (by omega)⟩
    · exact ⟨-(n / 6 + 1), Or.inr (by omega)⟩
  · rintro ⟨k, rfl | rfl⟩
    · rw [Int.gcd_eq_natAbs_gcd_natAbs, ← Nat.coprime_iff_gcd_eq_one]
      have h2 : ¬ 2 ∣ (6 * k + 1).natAbs := by
        rw [← Int.natCast_dvd]; norm_num; omega
      have h3 : ¬ 3 ∣ (6 * k + 1).natAbs := by
        rw [← Int.natCast_dvd]; norm_num; omega
      rw [show Int.natAbs 12 = 3 * 4 by decide]
      exact Nat.Coprime.mul_left
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr h3)
        (Nat.Coprime.pow_left 2 (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2))
    · rw [Int.gcd_neg, Int.gcd_eq_natAbs_gcd_natAbs, ← Nat.coprime_iff_gcd_eq_one]
      have h2 : ¬ 2 ∣ (6 * k + 1).natAbs := by
        rw [← Int.natCast_dvd]; norm_num; omega
      have h3 : ¬ 3 ∣ (6 * k + 1).natAbs := by
        rw [← Int.natCast_dvd]; norm_num; omega
      rw [show Int.natAbs 12 = 3 * 4 by decide]
      exact Nat.Coprime.mul_left
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr h3)
        (Nat.Coprime.pow_left 2 (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2))

/-- Bilateral character-series reduction for $\chi_{-4}$ (`Lemma \ref{jacobi_plus}` (1) LHS):
$\frac{1}{2} \sum_{n \in \mathbb{Z}} \chi_{-4}(n) \sin(nY) q^{(n^2-1)/8} =
\sum_{m=0}^\infty (-1)^m \sin((2m+1)Y) q^{m(m+1)/2}$ in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem half_tsum_kronecker_neg_four_sin (R : Type*) [CommRing R] [Algebra ℚ R]
    [TopologicalSpace R] [T2Space R] :
    C (C (algebraMap ℚ R (1 / 2 : ℚ))) *
      ∑' n : ℤ, C ((TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n) *
        (X : (R⟦X⟧)⟦X⟧) ^ ((n ^ 2 - 1) / 8).toNat =
    ∑' m : ℕ, C ((-1 : R) ^ m • sinScaled R (2 * m + 1)) *
      (X : (R⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2) := by
  refine PowerSeries.ext fun d ↦ ?_
  have hsumL : HasSum
      (fun n : ℤ ↦ C ((TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n) *
        (X : (R⟦X⟧)⟦X⟧) ^ ((n ^ 2 - 1) / 8).toNat)
      (mk fun r ↦ ∑ n ∈ Finset.Icc (-(8 * (r : ℤ) + 2)) (8 * (r : ℤ) + 2),
        if ((n ^ 2 - 1) / 8).toNat = r then
          (TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n else 0) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro r
    have hsum_eq :
        (∑ n ∈ Finset.Icc (-(8 * (r : ℤ) + 2)) (8 * (r : ℤ) + 2),
          if ((n ^ 2 - 1) / 8).toNat = r then
            (TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n else 0) =
        ∑ n ∈ Finset.Icc (-(8 * (r : ℤ) + 2)) (8 * (r : ℤ) + 2),
          coeff r (C ((TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n) *
            (X : (R⟦X⟧)⟦X⟧) ^ ((n ^ 2 - 1) / 8).toNat) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    rw [coeff_mk, hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro heq
    have hsq : 8 * (r : ℤ) + 9 ≤ n ^ 2 := by rcases hn with hn | hn <;> nlinarith
    omega
  have hsumR : HasSum
      (fun m : ℕ ↦ C ((-1 : R) ^ m • sinScaled R (2 * m + 1)) *
        (X : (R⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2))
      (mk fun r ↦ ∑ m ∈ Finset.range (4 * r + 1),
        if m * (m + 1) / 2 = r then (-1 : R) ^ m • sinScaled R (2 * m + 1) else 0) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro r
    have hsum_eq :
        (∑ m ∈ Finset.range (4 * r + 1),
          if m * (m + 1) / 2 = r then (-1 : R) ^ m • sinScaled R (2 * m + 1) else 0) =
        ∑ m ∈ Finset.range (4 * r + 1),
          coeff r (C ((-1 : R) ^ m • sinScaled R (2 * m + 1)) *
            (X : (R⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2)) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    rw [coeff_mk, hsum_eq]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [coeff_C_mul_X_pow, ite_eq_right]
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
    have : m * (m + 1) / 2 = t := by
      rw [ht, ← two_mul, Nat.mul_div_right _ (by decide)]
    nlinarith
  rw [hsumL.tsum_eq, hsumR.tsum_eq, coeff_C_mul, coeff_mk, coeff_mk]
  have hzero_even : ∀ n ∈ Finset.Icc (-(8 * (d : ℤ) + 2)) (8 * (d : ℤ) + 2),
      Even n → (if ((n ^ 2 - 1) / 8).toNat = d then
        (TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n else 0) = 0 := by
    rintro n _ ⟨m, rfl⟩
    rw [← two_mul, kroneckerSym_neg_four_even, zero_smul, ite_self]
  rw [← Finset.sum_filter_of_ne (p := fun n : ℤ ↦ ¬ Even n)
    (fun n hn hne ↦ by by_contra hnot; exact hne (hzero_even n hn hnot)),
    ← Finset.sum_filter_add_sum_filter_not _ (fun n : ℤ ↦ 0 ≤ n)]
  have heq_term : ∀ m : ℕ,
      (if (((2 * (m : ℤ) + 1) ^ 2 - 1) / 8).toNat = d then
        (TauCeti.kroneckerSym (-4) (2 * (m : ℤ) + 1) : ℤ) •
          sinScaledInt R (2 * (m : ℤ) + 1) else 0) =
      (if m * (m + 1) / 2 = d then (-1 : R) ^ m • sinScaled R (2 * m + 1) else 0) := by
    intro m
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
    have hexp : (((2 * (m : ℤ) + 1) ^ 2 - 1) / 8).toNat = m * (m + 1) / 2 := by
      have h1 : (2 * (m : ℤ) + 1) ^ 2 - 1 = 8 * (t : ℤ) := by
        have : (m : ℤ) * ((m : ℤ) + 1) = (t : ℤ) + (t : ℤ) := by exact_mod_cast ht
        linarith
      have h2 : m * (m + 1) / 2 = t := by
        rw [ht, ← two_mul, Nat.mul_div_right _ (by decide)]
      rw [h1, h2, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
    have hpow : ((↑((m : ℤ).negOnePow) : ℤ) : R) = (-1 : R) ^ m := by
      rw [Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hpowC : ((↑((m : ℤ).negOnePow) : ℤ) : R⟦X⟧) = C ((-1 : R) ^ m) := by
      rw [← map_intCast (C : R →+* R⟦X⟧), hpow]
    rw [hexp, kroneckerSym_neg_four_two_mul_add_one,
      show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
      sinScaledInt_natCast, zsmul_eq_mul, hpowC, Algebra.smul_def]
    rfl
  have heq_neg_term : ∀ m : ℕ,
      (if (((-(2 * (m : ℤ) + 1)) ^ 2 - 1) / 8).toNat = d then
        (TauCeti.kroneckerSym (-4) (-(2 * (m : ℤ) + 1)) : ℤ) •
          sinScaledInt R (-(2 * (m : ℤ) + 1)) else 0) =
      (if m * (m + 1) / 2 = d then (-1 : R) ^ m • sinScaled R (2 * m + 1) else 0) := by
    intro m
    rw [neg_sq, kroneckerSym_neg_four_neg, sinScaledInt_neg, neg_smul, smul_neg, neg_neg]
    exact heq_term m
  have hpos :
      ∑ n ∈ ((Finset.Icc (-(8 * (d : ℤ) + 2)) (8 * (d : ℤ) + 2)).filter
        (fun n : ℤ ↦ ¬ Even n)).filter (fun n : ℤ ↦ 0 ≤ n),
        (if ((n ^ 2 - 1) / 8).toNat = d then
          (TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n else 0) =
      ∑ m ∈ Finset.range (4 * d + 1),
        if m * (m + 1) / 2 = d then (-1 : R) ^ m • sinScaled R (2 * m + 1) else 0 := by
    rw [← Finset.sum_congr rfl fun m _ ↦ heq_term m]
    refine (Finset.sum_nbij (fun m : ℕ ↦ 2 * (m : ℤ) + 1) ?_ ?_ ?_ ?_).symm
    · intro m hm
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rintro ⟨k, hk⟩; omega
    · intro m₁ _ m₂ _ h; dsimp only at h; omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hn.1.2
      refine ⟨k.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only; omega
    · intro _ _; rfl
  have hneg :
      ∑ n ∈ ((Finset.Icc (-(8 * (d : ℤ) + 2)) (8 * (d : ℤ) + 2)).filter
        (fun n : ℤ ↦ ¬ Even n)).filter (fun n : ℤ ↦ ¬ 0 ≤ n),
        (if ((n ^ 2 - 1) / 8).toNat = d then
          (TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n else 0) =
      ∑ m ∈ Finset.range (4 * d + 1),
        if m * (m + 1) / 2 = d then (-1 : R) ^ m • sinScaled R (2 * m + 1) else 0 := by
    rw [← Finset.sum_congr rfl fun m _ ↦ heq_neg_term m]
    refine (Finset.sum_nbij (fun m : ℕ ↦ -(2 * (m : ℤ) + 1)) ?_ ?_ ?_ ?_).symm
    · intro m hm
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      rintro ⟨k, hk⟩; omega
    · intro m₁ _ m₂ _ h; dsimp only at h; omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hn.1.2
      refine ⟨(-(2 * k + 1)).toNat / 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only; omega
    · intro _ _; rfl
  rw [hpos, hneg, ← two_mul, ← mul_assoc, ← map_ofNat (C : R →+* R⟦X⟧) 2, ← map_mul,
    ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

/-- Bilateral character-series reduction for $\chi_{12}$ (`Lemma \ref{jacobi_plus}` (2) LHS):
$\frac{1}{2} \sum_{n \in \mathbb{Z}} \chi_{12}(n) \cos(nY) q^{(n^2-1)/24} =
\sum_{k \in \mathbb{Z}} (-1)^k \cos((6k+1)Y) q^{k(3k+1)/2}$ in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem half_tsum_kronecker_twelve_cos (R : Type*) [CommRing R] [Algebra ℚ R]
    [TopologicalSpace R] [T2Space R] :
    C (C (algebraMap ℚ R (1 / 2 : ℚ))) *
      ∑' n : ℤ, C ((TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n) *
        (X : (R⟦X⟧)⟦X⟧) ^ ((n ^ 2 - 1) / 24).toNat =
    ∑' k : ℤ, C (k.negOnePow • cosScaledInt R (6 * k + 1)) *
      (X : (R⟦X⟧)⟦X⟧) ^ pentagonal (-k) := by
  refine PowerSeries.ext fun d ↦ ?_
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hsumL : HasSum
      (fun n : ℤ ↦ C ((TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n) *
        (X : (R⟦X⟧)⟦X⟧) ^ ((n ^ 2 - 1) / 24).toNat)
      (mk fun r ↦ ∑ n ∈ Finset.Icc (-(24 * (r : ℤ) + 7)) (24 * (r : ℤ) + 7),
        if ((n ^ 2 - 1) / 24).toNat = r then
          (TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n else 0) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro r
    have hsum_eq :
        (∑ n ∈ Finset.Icc (-(24 * (r : ℤ) + 7)) (24 * (r : ℤ) + 7),
          if ((n ^ 2 - 1) / 24).toNat = r then
            (TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n else 0) =
        ∑ n ∈ Finset.Icc (-(24 * (r : ℤ) + 7)) (24 * (r : ℤ) + 7),
          coeff r (C ((TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n) *
            (X : (R⟦X⟧)⟦X⟧) ^ ((n ^ 2 - 1) / 24).toNat) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    rw [coeff_mk, hsum_eq]
    refine hasSum_sum_of_ne_finset_zero (α := R⟦X⟧) (L := SummationFilter.unconditional _)
      fun n hn ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro heq
    have hsq : 24 * (r : ℤ) + 25 ≤ n ^ 2 := by rcases hn with hn | hn <;> nlinarith
    omega
  have hsumR : HasSum
      (fun k : ℤ ↦ C (k.negOnePow • cosScaledInt R (6 * k + 1)) *
        (X : (R⟦X⟧)⟦X⟧) ^ pentagonal (-k))
      (mk fun r ↦ ∑ k ∈ Finset.Icc (-(4 * (r : ℤ) + 1)) (4 * (r : ℤ) + 1),
        if pentagonal (-k) = r then k.negOnePow • cosScaledInt R (6 * k + 1) else 0) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro r
    have hsum_eq :
        (∑ k ∈ Finset.Icc (-(4 * (r : ℤ) + 1)) (4 * (r : ℤ) + 1),
          if pentagonal (-k) = r then k.negOnePow • cosScaledInt R (6 * k + 1) else 0) =
        ∑ k ∈ Finset.Icc (-(4 * (r : ℤ) + 1)) (4 * (r : ℤ) + 1),
          coeff r (C (k.negOnePow • cosScaledInt R (6 * k + 1)) *
            (X : (R⟦X⟧)⟦X⟧) ^ pentagonal (-k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    rw [coeff_mk, hsum_eq]
    refine hasSum_sum_of_ne_finset_zero (α := R⟦X⟧) (L := SummationFilter.unconditional _)
      fun k hk ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro heq
    have hp := two_mul_natCast_pentagonal_neg k
    rcases hk with hk | hk <;> nlinarith
  rw [hsumL.tsum_eq, hsumR.tsum_eq, coeff_C_mul, coeff_mk, coeff_mk]
  have hzero_nc : ∀ n ∈ Finset.Icc (-(24 * (d : ℤ) + 7)) (24 * (d : ℤ) + 7),
      Int.gcd 12 n ≠ 1 → (if ((n ^ 2 - 1) / 24).toNat = d then
        (TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n else 0) = 0 := by
    intro n _ hnc
    rw [kroneckerSym_twelve_of_not_coprime hnc, zero_smul, ite_self]
  rw [← Finset.sum_filter_of_ne (p := fun n : ℤ ↦ Int.gcd 12 n = 1)
    (fun n hn hne ↦ by by_contra hnot; exact hne (hzero_nc n hn hnot)),
    ← Finset.sum_filter_add_sum_filter_not _ (fun n : ℤ ↦ n % 6 = 1)]
  have hexp_six : ∀ k : ℤ, (((6 * k + 1) ^ 2 - 1) / 24).toNat = pentagonal (-k) := by
    intro k
    have hp := two_mul_natCast_pentagonal_neg k
    have h1 : (6 * k + 1) ^ 2 - 1 = 24 * (pentagonal (-k) : ℤ) := by linarith
    rw [h1, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]
  have heq_pos : ∀ k : ℤ,
      (if (((6 * k + 1) ^ 2 - 1) / 24).toNat = d then
        (TauCeti.kroneckerSym 12 (6 * k + 1) : ℤ) • cosScaledInt R (6 * k + 1) else 0) =
      (if pentagonal (-k) = d then k.negOnePow • cosScaledInt R (6 * k + 1) else 0) := by
    intro k
    rw [hexp_six, kroneckerSym_twelve_six_mul_add_one, Units.smul_def]
  have heq_neg : ∀ k : ℤ,
      (if (((-(6 * k + 1)) ^ 2 - 1) / 24).toNat = d then
        (TauCeti.kroneckerSym 12 (-(6 * k + 1)) : ℤ) • cosScaledInt R (-(6 * k + 1)) else 0) =
      (if pentagonal (-k) = d then k.negOnePow • cosScaledInt R (6 * k + 1) else 0) := by
    intro k
    rw [neg_sq, hexp_six, kroneckerSym_twelve_neg, kroneckerSym_twelve_six_mul_add_one,
      cosScaledInt_neg, Units.smul_def]
  have hpos :
      ∑ n ∈ ((Finset.Icc (-(24 * (d : ℤ) + 7)) (24 * (d : ℤ) + 7)).filter
        (fun n : ℤ ↦ Int.gcd 12 n = 1)).filter (fun n : ℤ ↦ n % 6 = 1),
        (if ((n ^ 2 - 1) / 24).toNat = d then
          (TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n else 0) =
      ∑ k ∈ Finset.Icc (-(4 * (d : ℤ) + 1)) (4 * (d : ℤ) + 1),
        if pentagonal (-k) = d then k.negOnePow • cosScaledInt R (6 * k + 1) else 0 := by
    rw [← Finset.sum_congr rfl fun k _ ↦ heq_pos k]
    refine (Finset.sum_nbij (fun k : ℤ ↦ 6 * k + 1) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, (gcd_twelve_eq_one_iff _).mpr ⟨k, Or.inl rfl⟩⟩, by omega⟩
    · intro k₁ _ k₂ _ h; dsimp only at h; omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨n / 6, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only; omega
    · intro _ _; rfl
  have hneg :
      ∑ n ∈ ((Finset.Icc (-(24 * (d : ℤ) + 7)) (24 * (d : ℤ) + 7)).filter
        (fun n : ℤ ↦ Int.gcd 12 n = 1)).filter (fun n : ℤ ↦ ¬ n % 6 = 1),
        (if ((n ^ 2 - 1) / 24).toNat = d then
          (TauCeti.kroneckerSym 12 n : ℤ) • cosScaledInt R n else 0) =
      ∑ k ∈ Finset.Icc (-(4 * (d : ℤ) + 1)) (4 * (d : ℤ) + 1),
        if pentagonal (-k) = d then k.negOnePow • cosScaledInt R (6 * k + 1) else 0 := by
    rw [← Finset.sum_congr rfl fun k _ ↦ heq_neg k]
    refine (Finset.sum_nbij (fun k : ℤ ↦ -(6 * k + 1)) ?_ ?_ ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_Icc] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, (gcd_twelve_eq_one_iff _).mpr ⟨k, Or.inr rfl⟩⟩, by omega⟩
    · intro k₁ _ k₂ _ h; dsimp only at h; omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨k, rfl | rfl⟩ := (gcd_twelve_eq_one_iff n).mp hn.1.2
      · exfalso; exact hn.2 (by omega)
      · refine ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
    · intro _ _; rfl
  rw [hpos, hneg, ← two_mul, ← mul_assoc, ← map_ofNat (C : R →+* R⟦X⟧) 2, ← map_mul,
    ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
  norm_num

section
local notation "A" => (ℂ⟦X⟧)⟦X⟧

private lemma jacobi_plus_one_complex :
    (∑' m : ℕ, C ((-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1)) *
      (X : A) ^ (m * (m + 1) / 2)) =
    C (sinScaled ℂ 1) *
      (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
      (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
        (X : A) ^ (2 * (j + 1)))) := by
  have h12 : expI 2 * expI (-2) = 1 := by rw [expI_mul_expI, add_neg_cancel, expI_zero]
  have hjtp := jtp_unit_shift ℂ (ε₁ := -1) (ε₂ := -1) (by norm_num) h12
  have hmulI := congrArg (fun F : A ↦ C (expI 1) * F) hjtp
  have hlhs :
      C (expI 1) *
        ((∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
          (∏' j : ℕ, (1 + C ((-1 : ℂ) • expI 2) * (X : A) ^ (j + 1))) *
          (∏' j : ℕ, (1 + C ((-1 : ℂ) • expI (-2)) * (X : A) ^ j))) =
      C (C (2 * Complex.I)) * (C (sinScaled ℂ 1) *
        (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
        (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
          (X : A) ^ (2 * (j + 1))))) := by
    have hsplit : (∏' j : ℕ, (1 + C ((-1 : ℂ) • expI (-2)) * (X : A) ^ j)) =
        (1 - C (expI (-2))) * ∏' j : ℕ, (1 - C (expI (-2)) * (X : A) ^ (j + 1)) := by
      rw [tprod_succ_mul (by
        intro d; refine ⟨d + 1, fun i hi ↦ ?_⟩
        rw [add_sub_cancel_left]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (X : A) (by omega)) _), pow_zero, mul_one,
        neg_one_smul, map_neg, sub_eq_add_neg]
      congr 2; funext j; rw [neg_mul, ← sub_eq_add_neg]
    have hprod_cos :
        (∏' j : ℕ, (1 + C ((-1 : ℂ) • expI 2) * (X : A) ^ (j + 1))) *
          (∏' j : ℕ, (1 - C (expI (-2)) * (X : A) ^ (j + 1))) =
        ∏' j : ℕ, (1 - C (2 * cosScaled ℂ 2) * (X : A) ^ (j + 1) +
          (X : A) ^ (2 * (j + 1))) := by
      rw [PowerSeries.tprod_mul_tprod
        (by simpa only [one_mul] using
          dvd_one_add_C_mul_X_pow (fun _ ↦ (-1 : ℂ) • expI 2) one_ne_zero)
        (by simpa only [one_mul] using
          dvd_one_sub_C_mul_X_pow (fun _ ↦ expI (-2)) one_ne_zero)]
      congr 1; funext j
      rw [neg_one_smul, map_neg, neg_mul, ← sub_eq_add_neg,
        one_sub_C_expI_mul_one_sub_C_expI_neg 2 ((X : A) ^ (j + 1)), ← pow_mul, mul_comm (j + 1) 2,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, cosScaledInt_natCast]
    have hsin1 : C (expI 1) * (1 - C (expI (-2))) = C (C (2 * Complex.I)) * C (sinScaled ℂ 1) := by
      rw [mul_sub, mul_one, ← map_mul, expI_mul_expI, show (1 : ℤ) + (-2) = -1 by norm_num,
        ← map_sub, expI_sub_expI_neg 1, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
        sinScaledInt_natCast, map_mul]
    rw [hsplit]
    calc C (expI 1) * ((∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
          (∏' j : ℕ, (1 + C ((-1 : ℂ) • expI 2) * (X : A) ^ (j + 1))) *
          ((1 - C (expI (-2))) * ∏' j : ℕ, (1 - C (expI (-2)) * (X : A) ^ (j + 1))))
        = (C (expI 1) * (1 - C (expI (-2)))) * (∏' j : ℕ, (1 - (X : A) ^ (j + 1))) *
            ((∏' j : ℕ, (1 + C ((-1 : ℂ) • expI 2) * (X : A) ^ (j + 1))) *
              (∏' j : ℕ, (1 - C (expI (-2)) * (X : A) ^ (j + 1)))) := by ring
      _ = _ := by rw [hsin1, hprod_cos]; ring
  have hrhs :
      C (expI 1) *
        (∑' k : ℤ, QAnalogue.jacobiTerm (C ((-1 : ℂ) • expI 2) * (X : A))
          (C ((-1 : ℂ) • expI (-2))) k) =
      C (C (2 * Complex.I)) *
        (∑' m : ℕ, C ((-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1)) *
          (X : A) ^ (m * (m + 1) / 2)) := by
    refine PowerSeries.ext fun d ↦ ?_
    have hsum1 : HasSum
        (fun k : ℤ ↦ QAnalogue.jacobiTerm (C ((-1 : ℂ) • expI 2) * (X : A))
          (C ((-1 : ℂ) • expI (-2))) k)
        (mk fun r ↦ ∑ k ∈ Finset.Icc (-((r + 2 : ℕ) : ℤ)) (r + 1),
          coeff r (QAnalogue.jacobiTerm (C ((-1 : ℂ) • expI 2) * (X : A))
            (C ((-1 : ℂ) • expI (-2))) k)) := by
      rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := ℂ⟦X⟧)]
      intro r; simp only [coeff_mk]
      refine hasSum_sum_of_ne_finset_zero (α := ℂ⟦X⟧) (L := SummationFilter.unconditional _)
        fun k hk ↦ ?_
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      refine X_pow_dvd_iff.mp ?_ r (Nat.lt_succ_self r)
      cases k with
      | ofNat m =>
        rw [Int.ofNat_eq_natCast] at hk
        have hm : r + 2 ≤ m := by omega
        have hexp : r + 1 ≤ m * (m + 1) / 2 := by
          obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
          have : m * (m + 1) / 2 = t := by
            rw [show m * (m + 1) = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
          nlinarith
        rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast]
        simp only [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : A) hexp) _) _
      | negSucc m =>
        have hm : r + 2 ≤ m := by omega
        have hexp : r + 1 ≤ m * (m + 1) / 2 := by
          obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
          have : m * (m + 1) / 2 = t := by
            rw [show m * (m + 1) = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
          nlinarith
        rw [QAnalogue.jacobiTerm_negSucc]
        simp only [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : A) hexp) _) _
    have hsum2 : HasSum
        (fun m : ℕ ↦ C ((-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1)) * (X : A) ^ (m * (m + 1) / 2))
        (mk fun r ↦ ∑ m ∈ Finset.range (r + 2),
          if m * (m + 1) / 2 = r then (-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1) else 0) := by
      rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := ℂ⟦X⟧)]
      intro r
      have hsum_eq :
          (∑ m ∈ Finset.range (r + 2),
            if m * (m + 1) / 2 = r then (-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1) else 0) =
          ∑ m ∈ Finset.range (r + 2), coeff r
            (C ((-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1)) * (X : A) ^ (m * (m + 1) / 2)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
      rw [coeff_mk, hsum_eq]
      refine hasSum_sum_of_ne_finset_zero (α := ℂ⟦X⟧) (L := SummationFilter.unconditional _)
        fun m hm ↦ ?_
      rw [Finset.mem_range, not_lt] at hm
      rw [coeff_C_mul_X_pow, ite_eq_right]
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
      have : m * (m + 1) / 2 = t := by
        rw [ht, ← two_mul, Nat.mul_div_right _ (by decide)]
      nlinarith
    rw [hsum1.tsum_eq, hsum2.tsum_eq, coeff_C_mul, coeff_C_mul, coeff_mk, coeff_mk,
      Finset.mul_sum, Finset.mul_sum]
    have hpair : ∑ k ∈ Finset.Icc (-((d + 2 : ℕ) : ℤ)) (d + 1),
        expI 1 * coeff d (QAnalogue.jacobiTerm (C ((-1 : ℂ) • expI 2) * (X : A))
          (C ((-1 : ℂ) • expI (-2))) k) =
        ∑ m ∈ Finset.range (d + 2),
          (expI 1 * coeff d (QAnalogue.jacobiTerm (C ((-1 : ℂ) • expI 2) * (X : A))
            (C ((-1 : ℂ) • expI (-2))) (m : ℤ)) +
           expI 1 * coeff d (QAnalogue.jacobiTerm (C ((-1 : ℂ) • expI 2) * (X : A))
            (C ((-1 : ℂ) • expI (-2))) (Int.negSucc m))) := by
      rw [Finset.sum_add_distrib]
      have hdisj : Disjoint
          ((Finset.range (d + 2)).image (fun m : ℕ ↦ (m : ℤ)))
          ((Finset.range (d + 2)).image (fun m : ℕ ↦ Int.negSucc m)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
        omega
      have hunion : Finset.Icc (-((d + 2 : ℕ) : ℤ)) (d + 1) =
          ((Finset.range (d + 2)).image (fun m : ℕ ↦ (m : ℤ))) ∪
          ((Finset.range (d + 2)).image (fun m : ℕ ↦ Int.negSucc m)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        cases k with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast]
          have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
          constructor
          · intro h; left; exact ⟨m, by omega, rfl⟩
          · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩)
            · have : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a; omega
            · have : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a; omega
        | negSucc m =>
          rw [Int.negSucc_eq]
          have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
          constructor
          · intro h; right; exact ⟨m, by omega, rfl⟩
          · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩)
            · have : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a; omega
            · have : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
              rw [Int.negSucc_eq] at h; omega
      rw [hunion, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h),
        Finset.sum_image (fun a _ b _ h ↦ Int.negSucc.inj h)]
    rw [hpair]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hterm_nat :
        QAnalogue.jacobiTerm (C ((-1 : ℂ) • expI 2) * (X : A))
          (C ((-1 : ℂ) • expI (-2))) (m : ℤ) =
        C ((-1 : ℂ) ^ m • expI (2 * (m : ℤ))) * (X : A) ^ (m * (m + 1) / 2) := by
      rw [QAnalogue.jacobiTerm_natCast, mul_pow, ← map_pow, ← map_pow]
      have hpar : (-1 : ℂ) ^ (m * (m + 1) / 2 + m * (m - 1) / 2) = (-1 : ℂ) ^ m := by
        rcases m with _ | k
        · simp
        · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
          have h1 : (k + 1) * (k + 2) / 2 = t + k + 1 := by
            rw [show (k + 1) * (k + 2) = 2 * (t + k + 1) by linarith,
              Nat.mul_div_right _ (by decide)]
          have h2 : (k + 1) * k / 2 = t := by
            rw [show (k + 1) * k = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
          rw [Nat.add_sub_cancel, h1, h2, show t + k + 1 + t = 2 * t + (k + 1) by omega,
            pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      have hexp_diff : ((m * (m + 1) / 2 : ℕ) : ℤ) - ((m * (m - 1) / 2 : ℕ) : ℤ) = (m : ℤ) := by
        rcases m with _ | k
        · simp
        · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
          have h1 : (k + 1) * (k + 2) / 2 = t + k + 1 := by
            rw [show (k + 1) * (k + 2) = 2 * (t + k + 1) by linarith,
              Nat.mul_div_right _ (by decide)]
          have h2 : (k + 1) * k / 2 = t := by
            rw [show (k + 1) * k = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
          rw [Nat.add_sub_cancel, h1, h2]
          push_cast; ring
      have hexp_ring : (expI 2) ^ (m * (m + 1) / 2) * (expI (-2)) ^ (m * (m - 1) / 2) =
          expI (2 * (m : ℤ)) := by
        have hp1 : ∀ k : ℕ, (expI 2) ^ k = expI (2 * (k : ℤ)) := fun k ↦ by
          induction k with
          | zero => simp [expI_zero]
          | succ k ih =>
            rw [pow_succ, ih, expI_mul_expI]
            exact congrArg expI (by push_cast; ring)
        have hp2 : ∀ k : ℕ, (expI (-2)) ^ k = expI (-2 * (k : ℤ)) := fun k ↦ by
          induction k with
          | zero => simp [expI_zero]
          | succ k ih =>
            rw [pow_succ, ih, expI_mul_expI]
            exact congrArg expI (by push_cast; ring)
        rw [hp1, hp2, expI_mul_expI]
        congr 1
        linear_combination 2 * hexp_diff
      rw [mul_assoc, mul_comm ((X : A) ^ _), ← mul_assoc, ← map_mul]
      congr 1
      rw [smul_pow, smul_pow, smul_mul_smul_comm, ← pow_add, hpar, hexp_ring]
    have hterm_neg :
        QAnalogue.jacobiTerm (C ((-1 : ℂ) • expI 2) * (X : A))
          (C ((-1 : ℂ) • expI (-2))) (Int.negSucc m) =
        C (-((-1 : ℂ) ^ m) • expI (-(2 * (m : ℤ) + 2))) * (X : A) ^ (m * (m + 1) / 2) := by
      rw [QAnalogue.jacobiTerm_negSucc, mul_pow, ← map_pow, ← map_pow]
      have hpar : (-1 : ℂ) ^ (m * (m + 1) / 2 + (m + 1) * (m + 2) / 2) = -((-1 : ℂ) ^ m) := by
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
        have h1 : m * (m + 1) / 2 = t := by
          rw [show m * (m + 1) = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
        have h2 : (m + 1) * (m + 2) / 2 = t + m + 1 := by
          rw [show (m + 1) * (m + 2) = 2 * (t + m + 1) by linarith,
            Nat.mul_div_right _ (by decide)]
        rw [h1, h2, show t + (t + m + 1) = 2 * t + m + 1 by omega, pow_succ, pow_add, pow_mul,
          neg_one_sq, one_pow, one_mul]
        ring
      have hexp_diff :
          ((m * (m + 1) / 2 : ℕ) : ℤ) - (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) = -((m : ℤ) + 1) := by
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
        have h1 : m * (m + 1) / 2 = t := by
          rw [show m * (m + 1) = 2 * t by linarith, Nat.mul_div_right _ (by decide)]
        have h2 : (m + 1) * (m + 2) / 2 = t + m + 1 := by
          rw [show (m + 1) * (m + 2) = 2 * (t + m + 1) by linarith,
            Nat.mul_div_right _ (by decide)]
        rw [h1, h2]
        push_cast; ring
      have hexp_ring : (expI 2) ^ (m * (m + 1) / 2) * (expI (-2)) ^ ((m + 1) * (m + 2) / 2) =
          expI (-(2 * (m : ℤ) + 2)) := by
        have hp1 : ∀ k : ℕ, (expI 2) ^ k = expI (2 * (k : ℤ)) := fun k ↦ by
          induction k with
          | zero => simp [expI_zero]
          | succ k ih =>
            rw [pow_succ, ih, expI_mul_expI]
            exact congrArg expI (by push_cast; ring)
        have hp2 : ∀ k : ℕ, (expI (-2)) ^ k = expI (-2 * (k : ℤ)) := fun k ↦ by
          induction k with
          | zero => simp [expI_zero]
          | succ k ih =>
            rw [pow_succ, ih, expI_mul_expI]
            exact congrArg expI (by push_cast; ring)
        rw [hp1, hp2, expI_mul_expI]
        congr 1
        linear_combination 2 * hexp_diff
      rw [mul_assoc, mul_comm ((X : A) ^ _), ← mul_assoc, ← map_mul]
      congr 1
      rw [smul_pow, smul_pow, smul_mul_smul_comm, ← pow_add, hpar, hexp_ring]
    rw [hterm_nat, hterm_neg, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases hmd : m * (m + 1) / 2 = d
    · rw [ite_eq_left hmd.symm, ite_eq_left hmd.symm, ite_eq_left hmd]
      simp_rw [smul_eq_C_mul]
      rw [← mul_add]
      calc expI 1 * (C ((-1 : ℂ) ^ m) * expI (2 * (m : ℤ)) +
            C (-((-1 : ℂ) ^ m)) * expI (-(2 * (m : ℤ) + 2)))
          = C ((-1 : ℂ) ^ m) *
              (expI 1 * expI (2 * (m : ℤ)) - expI 1 * expI (-(2 * (m : ℤ) + 2))) := by
            rw [map_neg]; ring
        _ = C ((-1 : ℂ) ^ m) * (expI (2 * (m : ℤ) + 1) - expI (-(2 * (m : ℤ) + 1))) := by
            rw [expI_mul_expI, expI_mul_expI,
              show (1 : ℤ) + 2 * (m : ℤ) = 2 * (m : ℤ) + 1 by ring,
              show (1 : ℤ) + -(2 * (m : ℤ) + 2) = -(2 * (m : ℤ) + 1) by ring]
        _ = C ((-1 : ℂ) ^ m) * (C (2 * Complex.I) * sinScaled ℂ (2 * m + 1)) := by
            rw [expI_sub_expI_neg (2 * (m : ℤ) + 1),
              show (2 * (m : ℤ) + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
              sinScaledInt_natCast]
        _ = C (2 * Complex.I) * (C ((-1 : ℂ) ^ m) * sinScaled ℂ (2 * m + 1)) := by ring
    · simp [hmd, Ne.symm hmd]
  rw [hlhs, hrhs] at hmulI
  ext d m
  have hdm := congrArg (fun F : A ↦ coeff m (coeff d F)) hmulI
  rw [coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul] at hdm
  exact mul_left_cancel₀ (by norm_num [Complex.I_ne_zero] : (2 * Complex.I : ℂ) ≠ 0) hdm.symm

end

/-- **Lemma 3.2 (1)** (`Lemma \ref{jacobi_plus}` (1) of Amdeberhan–Ono–Singh):
$\frac{1}{2} \sum_{n \in \mathbb{Z}} \chi_{-4}(n) q^{(n^2-1)/8} \sin(nY) =
\sin Y \cdot \prod_{j \ge 1} (1 - q^j)(1 - 2\cos(2Y) q^j + q^{2j})$ in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem jacobi_plus_one (R : Type*) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [T2Space R] :
    C (C (algebraMap ℚ R (1 / 2 : ℚ))) *
      ∑' n : ℤ, C ((TauCeti.kroneckerSym (-4) n : ℤ) • sinScaledInt R n) *
        (X : (R⟦X⟧)⟦X⟧) ^ ((n ^ 2 - 1) / 8).toNat =
    C (sinScaled R 1) *
      (∏' j : ℕ, (1 - (X : (R⟦X⟧)⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) := by
  rw [half_tsum_kronecker_neg_four_sin R]
  have hdvd_quad : ∀ (S : Type) [CommRing S] [Algebra ℚ S],
      ∀ d, ∃ B, ∀ i, B ≤ i →
        X ^ (d + 1) ∣ (1 - C (2 * cosScaled S 2) * (X : (S⟦X⟧)⟦X⟧) ^ (i + 1) +
          (X : (S⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 := by
    intro S _ _ d
    refine ⟨d + 1, fun i hi ↦ ?_⟩
    rw [show (1 - C (2 * cosScaled S 2) * (X : (S⟦X⟧)⟦X⟧) ^ (i + 1) +
        (X : (S⟦X⟧)⟦X⟧) ^ (2 * (i + 1))) - 1 =
      (X : (S⟦X⟧)⟦X⟧) ^ (i + 1) * (-C (2 * cosScaled S 2) + (X : (S⟦X⟧)⟦X⟧) ^ (i + 1)) by
        rw [two_mul (i + 1), pow_add]; ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (X : (S⟦X⟧)⟦X⟧) (by omega)) _
  have hcoeff_tsum_tri : ∀ (S : Type) [CommRing S] [Algebra ℚ S]
      [TopologicalSpace S] [T2Space S] (r : ℕ),
      coeff r (∑' m : ℕ, C ((-1 : S) ^ m • sinScaled S (2 * m + 1)) *
        (X : (S⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2)) =
      ∑ m ∈ Finset.range (r + 1),
        if m * (m + 1) / 2 = r then (-1 : S) ^ m • sinScaled S (2 * m + 1) else 0 := by
    intro S _ _ _ _ r
    have hhs : HasSum
        (fun m : ℕ ↦ C ((-1 : S) ^ m • sinScaled S (2 * m + 1)) *
          (X : (S⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2))
        (mk fun k ↦ ∑ m ∈ Finset.range (k + 1),
          if m * (m + 1) / 2 = k then (-1 : S) ^ m • sinScaled S (2 * m + 1) else 0) := by
      rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := S⟦X⟧)]
      intro k
      have hsum_eq :
          (∑ m ∈ Finset.range (k + 1),
            if m * (m + 1) / 2 = k then (-1 : S) ^ m • sinScaled S (2 * m + 1) else 0) =
          ∑ m ∈ Finset.range (k + 1), coeff k
            (C ((-1 : S) ^ m • sinScaled S (2 * m + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
      rw [coeff_mk, hsum_eq]
      refine hasSum_sum_of_ne_finset_zero (α := S⟦X⟧) (L := SummationFilter.unconditional _)
        fun m hm ↦ ?_
      rw [Finset.mem_range, not_lt] at hm; rw [coeff_C_mul_X_pow, ite_eq_right]
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
      have : m * (m + 1) / 2 = t := by
        rw [ht, ← two_mul, Nat.mul_div_right _ (by decide)]
      nlinarith
    rw [hhs.tsum_eq, coeff_mk]
  have hQ :
      (∑' m : ℕ, C ((-1 : ℚ) ^ m • sinScaled ℚ (2 * m + 1)) *
        (X : (ℚ⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2)) =
      C (sinScaled ℚ 1) *
        (∏' j : ℕ, (1 - (X : (ℚ⟦X⟧)⟦X⟧) ^ (j + 1))) *
        (∏' j : ℕ, (1 - C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (j + 1) +
          (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) := by
    refine map_C_map_C_injective_rat_complex ?_
    have hC_eq := jacobi_plus_one_complex
    refine PowerSeries.ext fun d ↦ ?_
    have h1 := congrArg (coeff d) hC_eq
    have hC_lhs :
        coeff d (∑' m : ℕ, C ((-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1)) *
          (X : (ℂ⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2)) =
        ∑ m ∈ Finset.range (d + 1),
          if m * (m + 1) / 2 = d then (-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1) else 0 :=
      hcoeff_tsum_tri ℂ d
    rw [hC_lhs] at h1
    rw [PowerSeries.coeff_map, hcoeff_tsum_tri ℚ d, map_sum]
    have hsum_eq :
        (∑ m ∈ Finset.range (d + 1), PowerSeries.map (algebraMap ℚ ℂ)
          (if m * (m + 1) / 2 = d then (-1 : ℚ) ^ m • sinScaled ℚ (2 * m + 1) else 0)) =
        ∑ m ∈ Finset.range (d + 1),
          if m * (m + 1) / 2 = d then (-1 : ℂ) ^ m • sinScaled ℂ (2 * m + 1) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with heq
      · have hC : PowerSeries.map (algebraMap ℚ ℂ) (sinScaled ℚ (2 * m + 1)) =
            sinScaled ℂ (2 * m + 1) := by
          have := congrArg (coeff 0) (map_C_sinScaled (algebraMap ℚ ℂ) (2 * m + 1))
          simpa using this
        have hc1 : PowerSeries.map (algebraMap ℚ ℂ) (C ((-1 : ℚ) ^ m)) = C ((-1 : ℂ) ^ m) := by
          ext k; simp
        simp_rw [smul_eq_C_mul]
        rw [map_mul, hc1, hC]
      · simp
    have hpushC :
        PowerSeries.map (PowerSeries.map (algebraMap ℚ ℂ))
          (C (sinScaled ℚ 1) *
            (∏' j : ℕ, (1 - (X : (ℚ⟦X⟧)⟦X⟧) ^ (j + 1))) *
            (∏' j : ℕ, (1 - C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (j + 1) +
              (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (j + 1))))) =
        C (sinScaled ℂ 1) *
          (∏' j : ℕ, (1 - (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1))) *
          (∏' j : ℕ, (1 - C (2 * cosScaled ℂ 2) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1) +
            (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (j + 1)))) := by
      have hdvd_1 : ∀ r, ∃ B, ∀ i, B ≤ i →
          X ^ (r + 1) ∣ (1 - (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1)) - 1 := fun r ↦
        ⟨r + 1, fun i hi ↦ by
          rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : (ℚ⟦X⟧)⟦X⟧) (by omega))⟩
      have hfactor2 :
          (∏' i : ℕ, PowerSeries.map (PowerSeries.map (algebraMap ℚ ℂ))
            (1 - C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1) +
              (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (i + 1)))) =
          ∏' j : ℕ, (1 - C (2 * cosScaled ℂ 2) * (X : (ℂ⟦X⟧)⟦X⟧) ^ (j + 1) +
            (X : (ℂ⟦X⟧)⟦X⟧) ^ (2 * (j + 1))) := by
        congr 1; funext j
        have hcos : PowerSeries.map (algebraMap ℚ ℂ) (cosScaled ℚ 2) = cosScaled ℂ 2 := by
          have := congrArg (coeff 0) (map_C_cosScaled (algebraMap ℚ ℂ) 2)
          simpa using this
        rw [map_add, map_sub, map_one, map_mul, map_pow, map_pow, PowerSeries.map_X,
          map_C, map_mul, map_ofNat (PowerSeries.map (algebraMap ℚ ℂ)) 2, hcos]
      rw [map_mul, map_mul, map_C_sinScaled,
        map_tprod_of_X_pow_dvd (algebraMap ℚ ℂ) hdvd_1,
        map_tprod_of_X_pow_dvd (algebraMap ℚ ℂ) (hdvd_quad ℚ)]
      simp only [map_sub, map_one, map_pow, PowerSeries.map_X, hfactor2]
    rw [hsum_eq, h1, ← hpushC]
  let Ψ := PowerSeries.map (PowerSeries.map (algebraMap ℚ R))
  have hpush := congrArg Ψ hQ
  have hmap_tprod_top : ∀ {f : ℕ → (ℚ⟦X⟧)⟦X⟧},
      (∀ r, ∃ B, ∀ i, B ≤ i → X ^ (r + 1) ∣ f i - 1) →
      Ψ (∏' i : ℕ, f i) = ∏' i : ℕ, Ψ (f i) := by
    intro f hf
    refine PowerSeries.ext fun r ↦ ?_
    choose B hB using hf
    have hfin1 : HasProd f (mk fun k ↦ coeff k (∏ i ∈ Finset.range (B k), f i)) := by
      refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun k ↦ Finset.range (B k))
        fun k i hi ↦ hB k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
    have hfR : ∀ k i, B k ≤ i → X ^ (k + 1) ∣ Ψ (f i) - 1 := by
      intro k i hi; obtain ⟨q, hq⟩ := hB k i hi; refine ⟨Ψ q, ?_⟩
      have hq' := congrArg Ψ hq
      simp only [Ψ, map_sub, map_one, map_mul, map_pow, PowerSeries.map_X] at hq'
      exact hq'
    have hfin2 : HasProd (fun i ↦ Ψ (f i))
        (mk fun k ↦ coeff k (∏ i ∈ Finset.range (B k), Ψ (f i))) := by
      refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun k ↦ Finset.range (B k))
        fun k i hi ↦ hfR k i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
    rw [hfin1.tprod_eq, hfin2.tprod_eq, coeff_map, coeff_mk, coeff_mk, ← map_prod Ψ, coeff_map]
  have hdvd_1 : ∀ r, ∃ B, ∀ i, B ≤ i →
      X ^ (r + 1) ∣ (1 - (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1)) - 1 := fun r ↦
    ⟨r + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : (ℚ⟦X⟧)⟦X⟧) (by omega))⟩
  have hX : Ψ (X : (ℚ⟦X⟧)⟦X⟧) = (X : (R⟦X⟧)⟦X⟧) := PowerSeries.map_X _
  have hfactor2R :
      (∏' i : ℕ, Ψ (1 - C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1) +
        (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (i + 1)))) =
      ∏' j : ℕ, (1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ (j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (j + 1))) := by
    congr 1; funext j
    have hcos : PowerSeries.map (algebraMap ℚ R) (cosScaled ℚ 2) = cosScaled R 2 := by
      have := congrArg (coeff 0) (map_C_cosScaled (algebraMap ℚ R) 2)
      simpa using this
    rw [show Ψ = PowerSeries.map (PowerSeries.map (algebraMap ℚ R)) from rfl,
      map_add, map_sub, map_one, map_mul, map_pow, map_pow, PowerSeries.map_X,
      map_C, map_mul, map_ofNat (PowerSeries.map (algebraMap ℚ R)) 2, hcos]
  dsimp only [Ψ] at hpush
  rw [map_mul, map_mul, map_C_sinScaled, hmap_tprod_top hdvd_1,
    hmap_tprod_top (hdvd_quad ℚ)] at hpush
  simp only [map_sub, map_one, map_pow, hX] at hpush
  rw [show (∏' i : ℕ, PowerSeries.map (PowerSeries.map (algebraMap ℚ R))
      (1 - C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1) +
        (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (i + 1)))) =
    (∏' i : ℕ, Ψ (1 - C (2 * cosScaled ℚ 2) * (X : (ℚ⟦X⟧)⟦X⟧) ^ (i + 1) +
      (X : (ℚ⟦X⟧)⟦X⟧) ^ (2 * (i + 1)))) from rfl, hfactor2R] at hpush
  refine PowerSeries.ext fun d ↦ ?_
  have hd := congrArg (coeff d) hpush
  rw [coeff_map, hcoeff_tsum_tri ℚ d] at hd
  rw [← hd]
  have hhsR : HasSum
      (fun m : ℕ ↦ C ((-1 : R) ^ m • sinScaled R (2 * m + 1)) *
        (X : (R⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2))
      (mk fun k ↦ ∑ m ∈ Finset.range (k + 1),
        if m * (m + 1) / 2 = k then (-1 : R) ^ m • sinScaled R (2 * m + 1) else 0) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := R⟦X⟧)]
    intro k
    have hsum_eq' :
        (∑ m ∈ Finset.range (k + 1),
          if m * (m + 1) / 2 = k then (-1 : R) ^ m • sinScaled R (2 * m + 1) else 0) =
        ∑ m ∈ Finset.range (k + 1), coeff k
          (C ((-1 : R) ^ m • sinScaled R (2 * m + 1)) * (X : (R⟦X⟧)⟦X⟧) ^ (m * (m + 1) / 2)) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [coeff_C_mul_X_pow]; split_ifs <;> first | rfl | omega
    rw [coeff_mk, hsum_eq']
    refine hasSum_sum_of_ne_finset_zero (α := R⟦X⟧) (L := SummationFilter.unconditional _)
      fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm; rw [coeff_C_mul_X_pow, ite_eq_right]
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
    have : m * (m + 1) / 2 = t := by
      rw [ht, ← two_mul, Nat.mul_div_right _ (by decide)]
    nlinarith
  rw [hhsR.tsum_eq, coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with heq
  · have hC : PowerSeries.map (algebraMap ℚ R) (sinScaled ℚ (2 * m + 1)) =
        sinScaled R (2 * m + 1) := by
      have := congrArg (coeff 0) (map_C_sinScaled (algebraMap ℚ R) (2 * m + 1))
      simpa using this
    have hc1 : PowerSeries.map (algebraMap ℚ R) (C ((-1 : ℚ) ^ m)) = C ((-1 : R) ^ m) := by
      ext k; simp
    simp_rw [smul_eq_C_mul]
    rw [map_mul, hc1, hC]
  · simp

end JacobiPlusLemma
end TrigIdentities

end Papers.arxiv_2407_08437

end
