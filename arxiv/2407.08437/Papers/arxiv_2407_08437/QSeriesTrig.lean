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
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trigonometric Formal Power Series and Complex Exponential Jacobi Bridge

This module develops scaled formal trigonometric power series $\cos(nY)$ and $\sin(nY)$ over
commutative $\mathbb{Q}$-algebras $R$, trigonometric product-to-sum and quadratic $q$-factor
decompositions, and the complex exponential specialization of `PowerSeries.jacobi_triple_product`
used in Section 3.3 of Amdeberhan, Ono, and Singh (`arXiv:2407.08437`).

## Main declarations

- `Papers.arxiv_2407_08437.cosScaled`, `Papers.arxiv_2407_08437.sinScaled`,
  `Papers.arxiv_2407_08437.cosScaledInt`, `Papers.arxiv_2407_08437.sinScaledInt`:
  scaled formal cosine and sine power series $\cos(nY)$ and $\sin(nY)$.
- `Papers.arxiv_2407_08437.two_sin_mul_cos`, `Papers.arxiv_2407_08437.two_cos_mul_cos`,
  `Papers.arxiv_2407_08437.two_sin_mul_sin`,
  `Papers.arxiv_2407_08437.cos_two_eq_one_sub_two_sin_sq`,
  `Papers.arxiv_2407_08437.cos_four_eq_one_sub_two_sin_two_sq`,
  `Papers.arxiv_2407_08437.one_sub_two_cos_two_mul_add_sq`,
  `Papers.arxiv_2407_08437.one_add_two_cos_two_mul_add_sq`,
  `Papers.arxiv_2407_08437.one_sub_two_cos_four_mul_add_sq`:
  trigonometric product-to-sum and quadratic factor identities.
- `Papers.arxiv_2407_08437.expI`, `Papers.arxiv_2407_08437.jtp_unit_shift`:
  complex exponential series $e^{icY}$ and unit-shifted Jacobi triple product specialization.

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 3.3:
  trigonometric and Jacobi triple product identities underlying `Lemma \ref{jacobi_plus}`
  (lines 506–561) and `Theorem \ref{PowerSeriesIdentities}` (lines 568–608).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries
open scoped PowerSeries.WithPiTopology

section TrigIdentities

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Scaled formal cosine power series $\cos(nY) \in R\llbracket Y \rrbracket$ for
$n \in \mathbb{N}$. -/
noncomputable def cosScaled (n : ℕ) : R⟦X⟧ :=
  PowerSeries.rescale (n : R) (PowerSeries.cos R)

theorem cosScaled_def (n : ℕ) :
    cosScaled R n = PowerSeries.rescale (n : R) (PowerSeries.cos R) := by
  rw [cosScaled]

/-- Scaled formal sine power series $\sin(nY) \in R\llbracket Y \rrbracket$ for
$n \in \mathbb{N}$. -/
noncomputable def sinScaled (n : ℕ) : R⟦X⟧ :=
  PowerSeries.rescale (n : R) (PowerSeries.sin R)

theorem sinScaled_def (n : ℕ) :
    sinScaled R n = PowerSeries.rescale (n : R) (PowerSeries.sin R) := by
  rw [sinScaled]

/-- Scaled formal cosine power series $\cos(nY) \in R\llbracket Y \rrbracket$ for
$n \in \mathbb{Z}$. -/
noncomputable def cosScaledInt (n : ℤ) : R⟦X⟧ :=
  PowerSeries.rescale (n : R) (PowerSeries.cos R)

theorem cosScaledInt_def (n : ℤ) :
    cosScaledInt R n = PowerSeries.rescale (n : R) (PowerSeries.cos R) := by
  rw [cosScaledInt]

/-- Scaled formal sine power series $\sin(nY) \in R\llbracket Y \rrbracket$ for
$n \in \mathbb{Z}$. -/
noncomputable def sinScaledInt (n : ℤ) : R⟦X⟧ :=
  PowerSeries.rescale (n : R) (PowerSeries.sin R)

theorem sinScaledInt_def (n : ℤ) :
    sinScaledInt R n = PowerSeries.rescale (n : R) (PowerSeries.sin R) := by
  rw [sinScaledInt]

@[simp]
theorem cosScaledInt_natCast (n : ℕ) :
    cosScaledInt R n = cosScaled R n := by
  rw [cosScaledInt_def, cosScaled_def, Int.cast_natCast]

@[simp]
theorem sinScaledInt_natCast (n : ℕ) :
    sinScaledInt R n = sinScaled R n := by
  rw [sinScaledInt_def, sinScaled_def, Int.cast_natCast]

private lemma constantCoeff_cos_loc :
    constantCoeff (PowerSeries.cos R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, PowerSeries.cos, coeff_mk]
  simp

private lemma constantCoeff_sin_loc :
    constantCoeff (PowerSeries.sin R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, PowerSeries.sin, coeff_mk]
  simp

@[simp]
theorem cosScaled_zero :
    cosScaled R 0 = 1 := by
  ext n
  rw [cosScaled_def, coeff_rescale, Nat.cast_zero]
  rcases n with _ | n
  · simp [constantCoeff_cos_loc]
  · simp [PowerSeries.cos]

@[simp]
theorem sinScaled_zero :
    sinScaled R 0 = 0 := by
  ext n
  rw [sinScaled_def, coeff_rescale, Nat.cast_zero, map_zero]
  rcases n with _ | n
  · simp [constantCoeff_sin_loc]
  · simp

@[simp]
theorem cosScaled_one :
    cosScaled R 1 = PowerSeries.cos R := by
  rw [cosScaled_def, Nat.cast_one, rescale_one]
  rfl

@[simp]
theorem sinScaled_one :
    sinScaled R 1 = PowerSeries.sin R := by
  rw [sinScaled_def, Nat.cast_one, rescale_one]
  rfl

@[simp]
theorem cosScaledInt_zero :
    cosScaledInt R 0 = 1 := by
  rw [← Nat.cast_zero, cosScaledInt_natCast, cosScaled_zero]

@[simp]
theorem sinScaledInt_zero :
    sinScaledInt R 0 = 0 := by
  rw [← Nat.cast_zero, sinScaledInt_natCast, sinScaled_zero]

@[simp]
theorem constantCoeff_cosScaled (n : ℕ) :
    constantCoeff (cosScaled R n) = 1 := by
  rw [cosScaled_def, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff, constantCoeff_cos_loc]

@[simp]
theorem constantCoeff_sinScaled (n : ℕ) :
    constantCoeff (sinScaled R n) = 0 := by
  rw [sinScaled_def, ← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff, constantCoeff_sin_loc]

@[simp]
theorem cosScaledInt_neg (n : ℤ) :
    cosScaledInt R (-n) = cosScaledInt R n := by
  ext k
  rw [cosScaledInt_def, cosScaledInt_def, coeff_rescale, coeff_rescale, Int.cast_neg,
    PowerSeries.cos, coeff_mk]
  split_ifs with hk
  · rw [hk.neg_pow]
  · simp

@[simp]
theorem sinScaledInt_neg (n : ℤ) :
    sinScaledInt R (-n) = -sinScaledInt R n := by
  ext k
  rw [sinScaledInt_def, sinScaledInt_def, map_neg, coeff_rescale, coeff_rescale, Int.cast_neg,
    PowerSeries.sin, coeff_mk]
  split_ifs with hk
  · simp
  · rw [(Nat.not_even_iff_odd.mp hk).neg_pow, neg_mul]

omit [Algebra ℚ R] in
private lemma add_pow_add_sub_pow (a b : R) (n : ℕ) :
    (a + b) ^ n + (a - b) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * a ^ k * b ^ (n - k) * (1 + (-1 : R) ^ (n - k)) := by
  rw [sub_eq_add_neg a b, add_pow, add_pow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow]
  ring

omit [Algebra ℚ R] in
private lemma add_pow_sub_sub_pow (a b : R) (n : ℕ) :
    (a + b) ^ n - (a - b) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * a ^ k * b ^ (n - k) * (1 - (-1 : R) ^ (n - k)) := by
  rw [sub_eq_add_neg a b, add_pow, add_pow, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow]
  ring

omit [CommRing R] [Algebra ℚ R] in
private lemma choose_mul_inv_factorial_rat (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℚ) * (1 / (n.factorial : ℚ)) =
      (1 / (k.factorial : ℚ)) * (1 / ((n - k).factorial : ℚ)) := by
  have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h3 : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp
  linarith

omit [CommRing R] [Algebra ℚ R] in
private lemma coeff_trig_term_rat (n k : ℕ) (hk : k ≤ n) (s₁ s₂ : ℚ) :
    (s₁ / (k.factorial : ℚ)) * (s₂ / ((n - k).factorial : ℚ)) =
      (n.choose k : ℚ) * (s₁ * s₂ / (n.factorial : ℚ)) := by
  have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h3 : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp
  linear_combination s₁ * s₂ * hch.symm

omit [CommRing R] [Algebra ℚ R] in
private lemma neg_one_pow_half_odd_mul_even {n k : ℕ} (hn : Odd n) (hk : Odd k) (hkn : k ≤ n) :
    (-1 : ℚ) ^ (n / 2) = (-1 : ℚ) ^ (k / 2) * (-1 : ℚ) ^ ((n - k) / 2) := by
  rcases hn with ⟨m, rfl⟩
  rcases hk with ⟨i, rfl⟩
  have him : i ≤ m := by omega
  rw [show (2 * m + 1) / 2 = m by omega, show (2 * i + 1) / 2 = i by omega,
    show (2 * m + 1 - (2 * i + 1)) / 2 = m - i by omega, ← pow_add, Nat.add_sub_of_le him]

omit [CommRing R] [Algebra ℚ R] in
private lemma neg_one_pow_half_even_mul_even {n k : ℕ} (hn : Even n) (hk : Even k) (hkn : k ≤ n) :
    (-1 : ℚ) ^ (n / 2) = (-1 : ℚ) ^ (k / 2) * (-1 : ℚ) ^ ((n - k) / 2) := by
  rcases hn with ⟨m, rfl⟩
  rcases hk with ⟨i, rfl⟩
  have him : i ≤ m := by omega
  rw [show (m + m) / 2 = m by omega, show (i + i) / 2 = i by omega,
    show (m + m - (i + i)) / 2 = m - i by omega, ← pow_add, Nat.add_sub_of_le him]

private lemma trig_antidiag_prod (a b : R) (n k : ℕ) (hk : k ≤ n) (s₁ s₂ : ℚ) :
    a ^ k * algebraMap ℚ R (s₁ / (k.factorial : ℚ)) *
        (b ^ (n - k) * algebraMap ℚ R (s₂ / ((n - k).factorial : ℚ))) =
      (n.choose k : R) * a ^ k * b ^ (n - k) *
        algebraMap ℚ R (s₁ * s₂ / (n.factorial : ℚ)) := by
  rw [show a ^ k * algebraMap ℚ R (s₁ / (k.factorial : ℚ)) *
        (b ^ (n - k) * algebraMap ℚ R (s₂ / ((n - k).factorial : ℚ))) =
      a ^ k * b ^ (n - k) *
        (algebraMap ℚ R (s₁ / (k.factorial : ℚ)) *
          algebraMap ℚ R (s₂ / ((n - k).factorial : ℚ))) by ring,
    ← map_mul, coeff_trig_term_rat n k hk, map_mul, map_natCast]
  ring

/-- Product-to-sum identity $2 \sin(aY) \cos(bY) = \sin((a+b)Y) + \sin((a-b)Y)$ in
$R\llbracket Y \rrbracket$. -/
theorem two_sin_mul_cos (a b : R) :
    2 * PowerSeries.rescale a (PowerSeries.sin R) * PowerSeries.rescale b (PowerSeries.cos R) =
      PowerSeries.rescale (a + b) (PowerSeries.sin R) +
        PowerSeries.rescale (a - b) (PowerSeries.sin R) := by
  ext n
  rw [mul_assoc, coeff_ofNat_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p ↦
      coeff p.1 (PowerSeries.rescale a (PowerSeries.sin R)) *
        coeff p.2 (PowerSeries.rescale b (PowerSeries.cos R))),
    map_add, coeff_rescale, coeff_rescale,
    show coeff n (PowerSeries.sin R) =
      if Even n then 0 else algebraMap ℚ R ((-1) ^ (n / 2) / n.factorial) by
        rw [PowerSeries.sin, coeff_mk]]
  dsimp only
  rcases Nat.even_or_odd n with he | ho
  · have hsum : ∑ k ∈ Finset.range (n + 1),
        coeff k (PowerSeries.rescale a (PowerSeries.sin R)) *
          coeff (n - k) (PowerSeries.rescale b (PowerSeries.cos R)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      simp only [coeff_rescale, PowerSeries.sin, PowerSeries.cos, coeff_mk]
      by_cases hke : Even k
      · simp [hke]
      · have hnk : ¬ Even (n - k) := by
          rintro ⟨j, hj⟩; obtain ⟨m, rfl⟩ := he; obtain ⟨i, rfl⟩ := Nat.not_even_iff_odd.mp hke
          omega
        simp [hke, hnk]
    rw [hsum, ite_eq_left he]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ← add_mul, add_pow_add_sub_pow,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    simp only [coeff_rescale, PowerSeries.sin, PowerSeries.cos, coeff_mk]
    by_cases hke : Even k
    · have hnk_odd : Odd (n - k) := by
        obtain ⟨m, rfl⟩ := ho; obtain ⟨i, rfl⟩ := hke; exact ⟨m - i, by omega⟩
      rw [ite_eq_left hke, hnk_odd.neg_one_pow]
      ring
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hke
      have hnk_even : Even (n - k) := by
        obtain ⟨m, rfl⟩ := ho; obtain ⟨i, rfl⟩ := hk_odd; exact ⟨m - i, by omega⟩
      rw [ite_eq_right hke, ite_eq_left hnk_even, hnk_even.neg_one_pow, one_add_one_eq_two,
        neg_one_pow_half_odd_mul_even ho hk_odd hkn, trig_antidiag_prod R a b n k hkn]
      ring

/-- Product-to-sum identity $2 \cos(aY) \cos(bY) = \cos((a+b)Y) + \cos((a-b)Y)$ in
$R\llbracket Y \rrbracket$. -/
theorem two_cos_mul_cos (a b : R) :
    2 * PowerSeries.rescale a (PowerSeries.cos R) * PowerSeries.rescale b (PowerSeries.cos R) =
      PowerSeries.rescale (a + b) (PowerSeries.cos R) +
        PowerSeries.rescale (a - b) (PowerSeries.cos R) := by
  ext n
  rw [mul_assoc, coeff_ofNat_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p ↦
      coeff p.1 (PowerSeries.rescale a (PowerSeries.cos R)) *
        coeff p.2 (PowerSeries.rescale b (PowerSeries.cos R))),
    map_add, coeff_rescale, coeff_rescale,
    show coeff n (PowerSeries.cos R) =
      if Even n then algebraMap ℚ R ((-1) ^ (n / 2) / n.factorial) else 0 by
        rw [PowerSeries.cos, coeff_mk]]
  dsimp only
  rcases Nat.even_or_odd n with he | ho
  · rw [ite_eq_left he, ← add_mul, add_pow_add_sub_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    simp only [coeff_rescale, PowerSeries.cos, coeff_mk]
    by_cases hke : Even k
    · have hnk_even : Even (n - k) := by
        obtain ⟨m, rfl⟩ := he; obtain ⟨i, rfl⟩ := hke; exact ⟨m - i, by omega⟩
      rw [ite_eq_left hke, ite_eq_left hnk_even, hnk_even.neg_one_pow, one_add_one_eq_two,
        neg_one_pow_half_even_mul_even he hke hkn, trig_antidiag_prod R a b n k hkn]
      ring
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hke
      have hnk_odd : Odd (n - k) := by
        obtain ⟨m, rfl⟩ := he; obtain ⟨i, rfl⟩ := hk_odd; exact ⟨m - i - 1, by omega⟩
      rw [ite_eq_right hke, hnk_odd.neg_one_pow]
      ring
  · have hsum : ∑ k ∈ Finset.range (n + 1),
        coeff k (PowerSeries.rescale a (PowerSeries.cos R)) *
          coeff (n - k) (PowerSeries.rescale b (PowerSeries.cos R)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      simp only [coeff_rescale, PowerSeries.cos, coeff_mk]
      by_cases hke : Even k
      · have hnk : ¬ Even (n - k) := by
          rintro ⟨j, hj⟩; obtain ⟨m, rfl⟩ := ho; obtain ⟨i, rfl⟩ := hke; omega
        simp [hke, hnk]
      · simp [hke]
    rw [hsum, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    ring

/-- Product-to-sum identity $2 \sin(aY) \sin(bY) = \cos((a-b)Y) - \cos((a+b)Y)$ in
$R\llbracket Y \rrbracket$. -/
theorem two_sin_mul_sin (a b : R) :
    2 * PowerSeries.rescale a (PowerSeries.sin R) * PowerSeries.rescale b (PowerSeries.sin R) =
      PowerSeries.rescale (a - b) (PowerSeries.cos R) -
        PowerSeries.rescale (a + b) (PowerSeries.cos R) := by
  ext n
  rw [mul_assoc, coeff_ofNat_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p ↦
      coeff p.1 (PowerSeries.rescale a (PowerSeries.sin R)) *
        coeff p.2 (PowerSeries.rescale b (PowerSeries.sin R))),
    map_sub, coeff_rescale, coeff_rescale,
    show coeff n (PowerSeries.cos R) =
      if Even n then algebraMap ℚ R ((-1) ^ (n / 2) / n.factorial) else 0 by
        rw [PowerSeries.cos, coeff_mk]]
  dsimp only
  rcases Nat.even_or_odd n with he | ho
  · rw [ite_eq_left he, ← sub_mul, ← neg_sub ((a + b) ^ n) ((a - b) ^ n),
      add_pow_sub_sub_pow, neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    simp only [coeff_rescale, PowerSeries.sin, coeff_mk]
    by_cases hke : Even k
    · have hnk_even : Even (n - k) := by
        obtain ⟨m, rfl⟩ := he; obtain ⟨i, rfl⟩ := hke; exact ⟨m - i, by omega⟩
      rw [ite_eq_left hke, hnk_even.neg_one_pow]
      ring
    · have hk_odd : Odd k := Nat.not_even_iff_odd.mp hke
      have hnk_odd : Odd (n - k) := by
        obtain ⟨m, rfl⟩ := he; obtain ⟨i, rfl⟩ := hk_odd; exact ⟨m - i - 1, by omega⟩
      rw [ite_eq_right hke, ite_eq_right (Nat.not_even_iff_odd.mpr hnk_odd),
        hnk_odd.neg_one_pow, sub_neg_eq_add, one_add_one_eq_two]
      have hpow : (-1 : ℚ) ^ (n / 2) = -((-1 : ℚ) ^ (k / 2) * (-1 : ℚ) ^ ((n - k) / 2)) := by
        obtain ⟨m, rfl⟩ := he; obtain ⟨i, rfl⟩ := hk_odd
        rw [show (m + m) / 2 = m by omega, show (2 * i + 1) / 2 = i by omega,
          show (m + m - (2 * i + 1)) / 2 = m - i - 1 by omega, ← pow_add]
        have hm_eq : m = (i + (m - i - 1)) + 1 := by omega
        conv_lhs => rw [hm_eq, pow_succ]
        ring
      rw [trig_antidiag_prod R a b n k hkn, hpow, neg_div, map_neg]
      ring
  · have hsum : ∑ k ∈ Finset.range (n + 1),
        coeff k (PowerSeries.rescale a (PowerSeries.sin R)) *
          coeff (n - k) (PowerSeries.rescale b (PowerSeries.sin R)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      simp only [coeff_rescale, PowerSeries.sin, coeff_mk]
      by_cases hke : Even k
      · simp [hke]
      · have hnk : Even (n - k) := by
          obtain ⟨m, rfl⟩ := ho; obtain ⟨i, rfl⟩ := Nat.not_even_iff_odd.mp hke
          exact ⟨m - i, by omega⟩
        simp [hke, hnk]
    rw [hsum, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    ring

/-- Double-angle identity $\cos(2Y) = 1 - 2\sin^2(Y)$ in $R\llbracket Y \rrbracket$. -/
theorem cos_two_eq_one_sub_two_sin_sq :
    cosScaled R 2 = 1 - 2 * sinScaled R 1 ^ 2 := by
  have h := two_sin_mul_sin R 1 1
  have h1 : PowerSeries.rescale (1 : R) (PowerSeries.sin R) = sinScaled R 1 := by
    rw [sinScaled_def, Nat.cast_one]
  have h2 : PowerSeries.rescale ((1 : R) + 1) (PowerSeries.cos R) = cosScaled R 2 := by
    rw [cosScaled_def, one_add_one_eq_two, Nat.cast_ofNat]
  have h0 : PowerSeries.rescale ((1 : R) - 1) (PowerSeries.cos R) = 1 := by
    rw [sub_self, ← Nat.cast_zero, ← cosScaled_def, cosScaled_zero]
  rw [h1, h2, h0] at h
  rw [sq, ← mul_assoc]
  linear_combination h

/-- Double-angle identity $\cos(4Y) = 1 - 2\sin^2(2Y)$ in $R\llbracket Y \rrbracket$. -/
theorem cos_four_eq_one_sub_two_sin_two_sq :
    cosScaled R 4 = 1 - 2 * sinScaled R 2 ^ 2 := by
  have h := two_sin_mul_sin R 2 2
  have h2 : PowerSeries.rescale (2 : R) (PowerSeries.sin R) = sinScaled R 2 := by
    rw [sinScaled_def, Nat.cast_ofNat]
  have h4 : PowerSeries.rescale ((2 : R) + 2) (PowerSeries.cos R) = cosScaled R 4 := by
    rw [cosScaled_def, show (2 : R) + 2 = (4 : ℕ) by norm_num]
  have h0 : PowerSeries.rescale ((2 : R) - 2) (PowerSeries.cos R) = 1 := by
    rw [sub_self, ← Nat.cast_zero, ← cosScaled_def, cosScaled_zero]
  rw [h2, h4, h0] at h
  rw [sq, ← mul_assoc]
  linear_combination h

/-- Quadratic $q$-factor identity
$1 - 2\cos(2Y) q^j + q^{2j} = (1 - q^j)^2 + 4\sin^2(Y) q^j$ in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem one_sub_two_cos_two_mul_add_sq (j : ℕ) :
    1 - C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ j + (X : (R⟦X⟧)⟦X⟧) ^ (2 * j) =
      (1 - (X : (R⟦X⟧)⟦X⟧) ^ j) ^ 2 + C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ j := by
  rw [cos_two_eq_one_sub_two_sin_sq R,
    show 2 * (1 - 2 * sinScaled R 1 ^ 2) = 2 - 4 * sinScaled R 1 ^ 2 by ring,
    map_sub, map_ofNat, two_mul j, pow_add]
  ring

/-- Quadratic $q$-factor identity
$1 + 2\cos(2Y) q^j + q^{2j} = (1 + q^j)^2 - 4\sin^2(Y) q^j$ in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem one_add_two_cos_two_mul_add_sq (j : ℕ) :
    1 + C (2 * cosScaled R 2) * (X : (R⟦X⟧)⟦X⟧) ^ j + (X : (R⟦X⟧)⟦X⟧) ^ (2 * j) =
      (1 + (X : (R⟦X⟧)⟦X⟧) ^ j) ^ 2 - C (4 * sinScaled R 1 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ j := by
  rw [cos_two_eq_one_sub_two_sin_sq R,
    show 2 * (1 - 2 * sinScaled R 1 ^ 2) = 2 - 4 * sinScaled R 1 ^ 2 by ring,
    map_sub, map_ofNat, two_mul j, pow_add]
  ring

/-- Quadratic odd-$q$-factor identity
$1 - 2\cos(4Y) q^{2j+1} + q^{2(2j+1)} = (1 - q^{2j+1})^2 + 4\sin^2(2Y) q^{2j+1}$ in
$(R\llbracket Y \rrbracket)\llbracket q \rrbracket$. -/
theorem one_sub_two_cos_four_mul_add_sq (j : ℕ) :
    1 - C (2 * cosScaled R 4) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) +
        (X : (R⟦X⟧)⟦X⟧) ^ (2 * (2 * j + 1)) =
      (1 - (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1)) ^ 2 +
        C (4 * sinScaled R 2 ^ 2) * (X : (R⟦X⟧)⟦X⟧) ^ (2 * j + 1) := by
  rw [cos_four_eq_one_sub_two_sin_two_sq R,
    show 2 * (1 - 2 * sinScaled R 2 ^ 2) = 2 - 4 * sinScaled R 2 ^ 2 by ring,
    map_sub, map_ofNat, two_mul (2 * j + 1), pow_add]
  ring

end TrigIdentities

section ComplexExponentialBridge

/-- Complex exponential formal power series $e^{icY} \in \mathbb{C}\llbracket Y \rrbracket$. -/
noncomputable def expI (c : ℤ) : ℂ⟦X⟧ :=
  PowerSeries.rescale ((c : ℂ) * Complex.I) (PowerSeries.exp ℂ)

theorem expI_def (c : ℤ) :
    expI c = PowerSeries.rescale ((c : ℂ) * Complex.I) (PowerSeries.exp ℂ) := by
  rw [expI]

theorem expI_zero : expI 0 = 1 := by
  ext n
  rw [expI, coeff_rescale, Int.cast_zero, zero_mul]
  rcases n with _ | n
  · simp
  · simp

theorem expI_mul_expI (a b : ℤ) : expI a * expI b = expI (a + b) := by
  rw [expI, expI, expI, PowerSeries.exp_mul_exp_eq_exp_add, Int.cast_add, add_mul]

theorem expI_eq_cos_add_I_mul_sin (c : ℤ) :
    expI c = cosScaledInt ℂ c + C Complex.I * sinScaledInt ℂ c := by
  ext n
  rw [expI, cosScaledInt_def, sinScaledInt_def, map_add, coeff_C_mul, coeff_rescale,
    coeff_rescale, coeff_rescale, coeff_exp, PowerSeries.cos, PowerSeries.sin, coeff_mk, coeff_mk]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have he : Even (m + m) := ⟨m, rfl⟩
    simp only [he, ↓reduceIte, mul_zero, add_zero]
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega, mul_pow,
      pow_mul Complex.I 2 m, Complex.I_sq, map_div₀, map_div₀, map_pow, map_neg, map_one,
      map_natCast]
    ring
  · have ho : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    simp only [ho, ↓reduceIte, mul_zero, zero_add]
    rw [show (2 * m + 1) / 2 = m by omega, mul_pow, pow_succ Complex.I (2 * m),
      pow_mul Complex.I 2 m, Complex.I_sq, map_div₀, map_div₀, map_pow, map_neg, map_one,
      map_natCast]
    ring

theorem expI_neg_eq_cos_sub_I_mul_sin (c : ℤ) :
    expI (-c) = cosScaledInt ℂ c - C Complex.I * sinScaledInt ℂ c := by
  rw [expI_eq_cos_add_I_mul_sin (-c), cosScaledInt_neg, sinScaledInt_neg, mul_neg, sub_eq_add_neg]

theorem expI_add_expI_neg (c : ℤ) :
    expI c + expI (-c) = 2 * cosScaledInt ℂ c := by
  rw [expI_eq_cos_add_I_mul_sin, expI_neg_eq_cos_sub_I_mul_sin]
  ring

theorem expI_sub_expI_neg (c : ℤ) :
    expI c - expI (-c) = C (2 * Complex.I) * sinScaledInt ℂ c := by
  rw [expI_eq_cos_add_I_mul_sin, expI_neg_eq_cos_sub_I_mul_sin, map_mul, map_ofNat]
  ring

theorem one_sub_C_expI_mul_one_sub_C_expI_neg (c : ℤ) (u : (ℂ⟦X⟧)⟦X⟧) :
    (1 - C (expI c) * u) * (1 - C (expI (-c)) * u) =
      1 - C (2 * cosScaledInt ℂ c) * u + u ^ 2 := by
  calc (1 - C (expI c) * u) * (1 - C (expI (-c)) * u)
      = 1 - C (expI c + expI (-c)) * u + C (expI c * expI (-c)) * u ^ 2 := by
          rw [map_add, map_mul]; ring
    _ = 1 - C (2 * cosScaledInt ℂ c) * u + u ^ 2 := by
          rw [expI_add_expI_neg, expI_mul_expI, add_neg_cancel, expI_zero, map_one, one_mul]

theorem one_add_C_expI_mul_one_add_C_expI_neg (c : ℤ) (u : (ℂ⟦X⟧)⟦X⟧) :
    (1 + C (expI c) * u) * (1 + C (expI (-c)) * u) =
      1 + C (2 * cosScaledInt ℂ c) * u + u ^ 2 := by
  calc (1 + C (expI c) * u) * (1 + C (expI (-c)) * u)
      = 1 + C (expI c + expI (-c)) * u + C (expI c * expI (-c)) * u ^ 2 := by
          rw [map_add, map_mul]; ring
    _ = 1 + C (2 * cosScaledInt ℂ c) * u + u ^ 2 := by
          rw [expI_add_expI_neg, expI_mul_expI, add_neg_cancel, expI_zero, map_one, one_mul]

private lemma tri_eq_of_even {m t : ℕ} (ht : m * (m + 1) = 2 * t) :
    m * (m + 1) / 2 = t := by
  rw [ht, Nat.mul_div_right _ (by decide)]

private lemma le_tri_of_le {n m : ℕ} (h : n + 1 ≤ m) :
    n + 1 ≤ m * (m + 1) / 2 := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  rw [← two_mul] at ht
  rw [tri_eq_of_even ht]
  nlinarith

theorem coeff_eq_of_X_pow_dvd_sub {A : Type*} [CommRing A] {f g : A⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 : coeff n (f - g) = 0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma jacobiTerm_C_mul_X {A : Type*} [CommRing A] (a₀ b₀ : A) (k : ℤ) :
    QAnalogue.jacobiTerm (C a₀ * (X : A⟦X⟧)) (C b₀ * (X : A⟦X⟧)) k =
      C (QAnalogue.jacobiTerm a₀ b₀ k) * (X : A⟦X⟧) ^ (k.natAbs ^ 2) := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, QAnalogue.jacobiTerm_natCast,
      Int.natAbs_natCast, mul_pow, mul_pow, map_mul, map_pow, map_pow]
    have hexp : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
      rcases n with _ | m
      · rfl
      · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
        rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m,
          tri_eq_of_even (show (m + 1) * (m + 2) = 2 * (t + m + 1) by linarith),
          tri_eq_of_even (show m * (m + 1) = 2 * t by linarith)]
        nlinarith
    rw [← hexp, pow_add]; ring
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc,
      Nat.succ_eq_add_one, mul_pow, mul_pow, map_mul, map_pow, map_pow]
    have hexp : n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = (n + 1) ^ 2 := by
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self n
      rw [← two_mul] at ht
      rw [tri_eq_of_even ht,
        tri_eq_of_even (show (n + 1) * (n + 2) = 2 * (t + n + 1) by linarith)]
      nlinarith
    rw [← hexp, pow_add]; ring

private lemma coeff_mul_eq_zero_of_degree_lt {B : Type*} [Semiring B] {f g : B⟦X⟧} {d₁ d₂ r : ℕ}
    (hf : ∀ m, d₁ < m → coeff m f = 0) (hg : ∀ m, d₂ < m → coeff m g = 0)
    (hr : d₁ + d₂ < r) : coeff r (f * g) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : d₁ < p.1
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

private lemma sum_range_coeff_mul_eq {B : Type*} [Semiring B] {f g : B⟦X⟧} {d₁ d₂ D : ℕ}
    (hf : ∀ m, d₁ < m → coeff m f = 0) (hg : ∀ m, d₂ < m → coeff m g = 0)
    (hD : d₁ + d₂ ≤ D) :
    (∑ r ∈ Finset.range (D + 1), coeff r (f * g)) =
      (∑ r ∈ Finset.range (d₁ + 1), coeff r f) * (∑ r ∈ Finset.range (d₂ + 1), coeff r g) := by
  have hsplit : ∀ (h : B⟦X⟧) (dh : ℕ), dh ≤ D → (∀ m, dh < m → coeff m h = 0) →
      ∑ r ∈ Finset.range (D + 1), coeff r h = ∑ r ∈ Finset.range (dh + 1), coeff r h := by
    intro h dh hdh hh
    rw [← Finset.sum_subset (Finset.range_mono (by omega : dh + 1 ≤ D + 1))]
    intro r hr hnot; rw [Finset.mem_range] at hr hnot; exact hh r (by omega)
  rw [← hsplit f d₁ (by omega) hf, ← hsplit g d₂ (by omega) hg, Finset.sum_mul_sum]
  simp_rw [coeff_mul]
  have hzero : ∀ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
      coeff p.1 f * coeff p.2 g ≠ 0 → p.1 + p.2 ≤ D := by
    intro p _ hp
    by_contra! hgt
    apply hp
    by_cases h1 : d₁ < p.1
    · rw [hf p.1 h1, zero_mul]
    · rw [hg p.2 (by omega), mul_zero]
  rw [Finset.sum_sigma', ← Finset.sum_product',
    ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ D) hzero]
  refine Finset.sum_nbij (fun x : Σ _ : ℕ, ℕ × ℕ ↦ x.2) ?_ ?_ ?_ ?_
  · intro ⟨r, p⟩ hrp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hrp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · intro ⟨r₁, p₁⟩ h1 ⟨r₂, p₂⟩ h2 (h : p₁ = p₂)
    have ha1 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp h1).2
    have ha2 := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp h2).2
    dsimp only at ha1 ha2
    subst h
    have hr : r₁ = r₂ := by omega
    subst hr; rfl
  · intro p hp
    have hpf := Finset.mem_filter.mp hp
    exact ⟨⟨p.1 + p.2, p⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpf.2),
        Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩
  · intro _ _; rfl

private lemma dvd_finset_prod_sub_one {A : Type*} [CommRing A] {ι : Type*}
    (s : Finset ι) {f : ι → A⟦X⟧} {d : ℕ} (hf : ∀ i ∈ s, X ^ (d + 1) ∣ f i - 1) :
    X ^ (d + 1) ∣ (∏ i ∈ s, f i) - 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons,
      show f a * (∏ r ∈ t, f r) - 1 =
        (f a - 1) * (∏ r ∈ t, f r) + ((∏ r ∈ t, f r) - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hf a (Finset.mem_cons_self a t)) _)
      (ih fun r hr ↦ hf r (Finset.mem_cons_of_mem hr))

private lemma coeff_prod_eq_coeff_prod_of_dvd_sub {A : Type*} [CommRing A] {ι : Type*}
    [DecidableEq ι] {s₁ s₂ : Finset ι} (hs : s₁ ⊆ s₂) {f : ι → A⟦X⟧} {d : ℕ}
    (hf : ∀ i ∈ s₂ \ s₁, X ^ (d + 1) ∣ f i - 1) :
    coeff d (∏ i ∈ s₁, f i) = coeff d (∏ i ∈ s₂, f i) := by
  rw [← Finset.prod_sdiff hs, mul_comm]
  have hdvd := dvd_finset_prod_sub_one (s₂ \ s₁) hf
  have hmul : X ^ (d + 1) ∣ (∏ i ∈ s₁, f i) * (∏ i ∈ s₂ \ s₁, f i) - ∏ i ∈ s₁, f i := by
    rw [show (∏ i ∈ s₁, f i) * (∏ i ∈ s₂ \ s₁, f i) - ∏ i ∈ s₁, f i =
      (∏ i ∈ s₁, f i) * ((∏ i ∈ s₂ \ s₁, f i) - 1) by ring]
    exact dvd_mul_of_dvd_right hdvd _
  exact (coeff_eq_of_X_pow_dvd_sub hmul).symm

private lemma coeff_tprod_eq_coeff_prod_range {A : Type*} [CommRing A] [TopologicalSpace A]
    [T2Space A] {f : ℕ → A⟦X⟧} (hf : ∀ n, ∃ B, ∀ i, B ≤ i → X ^ (n + 1) ∣ f i - 1)
    {d N : ℕ} (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ f i - 1) :
    coeff d (∏' i : ℕ, f i) = coeff d (∏ i ∈ Finset.range N, f i) := by
  choose B hB using hf
  let s : ℕ → Finset ℕ := fun n ↦ Finset.range (max N (B n))
  have hs : ∀ n i, i ∉ s n → X ^ (n + 1) ∣ f i - 1 := by
    intro n i hi
    exact hB n i (le_trans (le_max_right N (B n)) (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)))
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one s hs
  rw [hp.tprod_eq, coeff_mk]
  refine (coeff_prod_eq_coeff_prod_of_dvd_sub (Finset.range_mono (le_max_left N (B d)))
    fun i hi ↦ ?_).symm
  exact hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))

private lemma X_pow_dvd_tprod_sub_prod {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f g : ℕ → A⟦X⟧} (hf_all : ∀ n, ∃ B, ∀ i, B ≤ i → X ^ (n + 1) ∣ f i - 1)
    {K : ℕ} (hfg : ∀ j ∈ Finset.range K, f j = g j)
    (hf : ∀ i, K ≤ i → X ^ K ∣ f i - 1) :
    X ^ K ∣ (∏' j : ℕ, f j) - ∏ j ∈ Finset.range K, g j := by
  rw [X_pow_dvd_iff]; intro d hd
  rw [map_sub, coeff_tprod_eq_coeff_prod_range hf_all (N := K) fun i hi ↦
    (pow_dvd_pow (X : A⟦X⟧) hd).trans (hf i hi), Finset.prod_congr rfl hfg, sub_self]

theorem tprod_succ_mul {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f : ℕ → A⟦X⟧} (hf : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ f i - 1) :
    (∏' j : ℕ, f j) = f 0 * ∏' j : ℕ, f (j + 1) := by
  refine PowerSeries.ext fun d ↦ ?_
  choose B hB using hf
  let M := Finset.sup (Finset.range (d + 1)) B
  have hM : ∀ k ≤ d, ∀ i, M ≤ i → X ^ (k + 1) ∣ f i - 1 := fun k hk i hi ↦
    hB k i (le_trans (Finset.le_sup (Finset.mem_range_succ_iff.mpr hk)) hi)
  rw [coeff_tprod_eq_coeff_prod_range (fun n ↦ ⟨B n, hB n⟩) (N := M + 1)
      (fun i hi ↦ hM d le_rfl i (by omega)),
    Finset.prod_range_succ', mul_comm, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  congr 1
  symm
  exact coeff_tprod_eq_coeff_prod_range
    (f := fun j ↦ f (j + 1)) (fun n ↦ ⟨B n, fun i hi ↦ hB n (i + 1) (by omega)⟩)
    (N := M) fun i hi ↦ hM p.2 (by omega) (i + 1) (by omega)

private lemma sum_two_mul_add_two_eq (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1), (2 * j + 2)) = (K + 1) * (K + 2) := by
  induction K with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_two_mul_add_one_eq (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1), (2 * j + 1)) = (K + 1) ^ 2 := by
  induction K with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma one_add_C_neg_X_pow_eq {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    1 + C (-x ^ (j + 1)) * (X : R⟦X⟧) ^ (2 * j + 2) =
      1 - (C x * (X : R⟦X⟧) ^ 2) ^ (j + 1) := by
  rw [mul_pow, ← pow_mul, map_neg, map_pow]
  ring

private lemma one_add_C_mul_X_pow_eq {R : Type*} [CommRing R] (c x : R) (j : ℕ) :
    1 + C (c * x ^ j) * (X : R⟦X⟧) ^ (2 * j + 1) =
      1 + (C c * X) * (C x * (X : R⟦X⟧) ^ 2) ^ j := by
  rw [mul_pow, ← pow_mul, map_mul, map_pow, pow_succ]
  ring

private lemma coeff_one_add_C_mul_X_pow_eq_zero {B : Type*} [CommRing B] (c : B) (e m : ℕ)
    (hm : e < m) : coeff m (1 + C c * (X : B⟦X⟧) ^ e) = 0 := by
  rw [map_add, coeff_one, coeff_C_mul_X_pow, ite_eq_right (by omega), ite_eq_right (by omega),
    add_zero]

private lemma coeff_prod_one_add_C_mul_X_pow_eq_zero {B : Type*} [CommRing B]
    (c : ℕ → B) (e : ℕ → ℕ) (K m : ℕ) (hm : (∑ j ∈ Finset.range K, e j) < m) :
    coeff m (∏ j ∈ Finset.range K, (1 + C (c j) * (X : B⟦X⟧) ^ e j)) = 0 := by
  induction K generalizing m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Finset.prod_empty] at hm ⊢
    rw [coeff_one, ite_eq_right (by omega)]
  | succ K ih =>
    rw [Finset.sum_range_succ] at hm
    rw [Finset.prod_range_succ]
    exact coeff_mul_eq_zero_of_degree_lt ih (coeff_one_add_C_mul_X_pow_eq_zero (c K) (e K)) hm

private lemma sum_range_coeff_prod_one_add_C_mul_X_pow {B : Type*} [CommRing B]
    (c : ℕ → B) (e : ℕ → ℕ) (K : ℕ) :
    (∑ r ∈ Finset.range ((∑ j ∈ Finset.range K, e j) + 1),
      coeff r (∏ j ∈ Finset.range K, (1 + C (c j) * (X : B⟦X⟧) ^ e j))) =
    ∏ j ∈ Finset.range K, (1 + c j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ e K, Finset.prod_range_succ,
      sum_range_coeff_mul_eq (coeff_prod_one_add_C_mul_X_pow_eq_zero c e K)
        (coeff_one_add_C_mul_X_pow_eq_zero (c K) (e K)) le_rfl, ih, Finset.prod_range_succ]
    congr 1
    by_cases he0 : e K = 0
    · rw [he0]; simp [coeff_one]
    · rw [← Finset.sum_subset (s₁ := {0, e K})
        (fun r hr ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                       rw [Finset.mem_range]; rcases hr with rfl | rfl <;> omega)
        (fun r _ hnot ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [map_add, coeff_one, coeff_C_mul_X_pow, ite_eq_right hnot.1,
            ite_eq_right hnot.2, add_zero]),
        Finset.sum_pair (by omega), map_add, map_add, coeff_one, coeff_one,
        coeff_C_mul_X_pow, coeff_C_mul_X_pow, ite_eq_left rfl, ite_eq_right (by omega),
        ite_eq_right he0, ite_eq_left rfl, add_zero, zero_add]

private lemma dvd_coeff_half_mul {S : Type*} [CommRing S] {f g : (S⟦X⟧)⟦X⟧}
    (hf : ∀ r, (X : S⟦X⟧) ^ ((r + 1) / 2) ∣ coeff r f)
    (hg : ∀ r, (X : S⟦X⟧) ^ ((r + 1) / 2) ∣ coeff r g) (r : ℕ) :
    (X : S⟦X⟧) ^ ((r + 1) / 2) ∣ coeff r (f * g) := by
  rw [coeff_mul]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hdiv := mul_dvd_mul (hf p.1) (hg p.2)
  rw [← pow_add] at hdiv
  exact dvd_trans (pow_dvd_pow (X : S⟦X⟧) (by omega)) hdiv

private lemma dvd_coeff_half_prod {S : Type*} [CommRing S] (c : ℕ → S⟦X⟧) (e : ℕ → ℕ)
    (hc : ∀ j, (X : S⟦X⟧) ^ ((e j + 1) / 2) ∣ c j) (K r : ℕ) :
    (X : S⟦X⟧) ^ ((r + 1) / 2) ∣
      coeff r (∏ j ∈ Finset.range K, (1 + C (c j) * (X : (S⟦X⟧)⟦X⟧) ^ e j)) := by
  induction K generalizing r with
  | zero => cases r <;> simp
  | succ K ih =>
    rw [Finset.prod_range_succ]
    refine dvd_coeff_half_mul ih (fun m ↦ ?_) r
    rw [map_add, coeff_one, coeff_C_mul_X_pow]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hme : m = e K
      · rw [ite_eq_right hm0, hme, ite_eq_left rfl, zero_add]; exact hc K
      · simp [hm0, hme]

private lemma dvd_coeff_ceilThird_mul {S : Type*} [CommRing S] {f g : (S⟦X⟧)⟦X⟧}
    (hf : ∀ r, (X : S⟦X⟧) ^ ((r + 2) / 3) ∣ coeff r f)
    (hg : ∀ r, (X : S⟦X⟧) ^ ((r + 2) / 3) ∣ coeff r g) (r : ℕ) :
    (X : S⟦X⟧) ^ ((r + 2) / 3) ∣ coeff r (f * g) := by
  rw [coeff_mul]
  refine Finset.dvd_sum fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hdiv := mul_dvd_mul (hf p.1) (hg p.2)
  rw [← pow_add] at hdiv
  exact dvd_trans (pow_dvd_pow (X : S⟦X⟧) (by omega)) hdiv

private lemma dvd_coeff_ceilThird_prod {S : Type*} [CommRing S] (c : ℕ → S⟦X⟧) (e : ℕ → ℕ)
    (hc : ∀ j, (X : S⟦X⟧) ^ ((e j + 2) / 3) ∣ c j) (K r : ℕ) :
    (X : S⟦X⟧) ^ ((r + 2) / 3) ∣
      coeff r (∏ j ∈ Finset.range K, (1 + C (c j) * (X : (S⟦X⟧)⟦X⟧) ^ e j)) := by
  induction K generalizing r with
  | zero => cases r <;> simp
  | succ K ih =>
    rw [Finset.prod_range_succ]
    refine dvd_coeff_ceilThird_mul ih (fun m ↦ ?_) r
    rw [map_add, coeff_one, coeff_C_mul_X_pow]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hme : m = e K
      · rw [ite_eq_right hm0, hme, ite_eq_left rfl, zero_add]; exact hc K
      · simp [hm0, hme]

private lemma dvd_diff_prod_X_pow {S : Type*} [CommRing S] (c : S⟦X⟧) {N M : ℕ}
    (hNM : N + 1 ≤ M + 1) :
    (X : S⟦X⟧) ^ (N + 1) ∣
      (∏ j ∈ Finset.range (M + 1), (1 + c * (X : S⟦X⟧) ^ j)) -
        ∏ j ∈ Finset.range (N + 1), (1 + c * (X : S⟦X⟧) ^ j) := by
  rw [← Finset.prod_sdiff (Finset.range_mono hNM),
    show (∏ i ∈ Finset.range (M + 1) \ Finset.range (N + 1), (1 + c * (X : S⟦X⟧) ^ i)) *
        (∏ i ∈ Finset.range (N + 1), (1 + c * (X : S⟦X⟧) ^ i)) -
      ∏ j ∈ Finset.range (N + 1), (1 + c * (X : S⟦X⟧) ^ j) =
    ((∏ i ∈ Finset.range (M + 1) \ Finset.range (N + 1), (1 + c * (X : S⟦X⟧) ^ i)) - 1) *
      ∏ j ∈ Finset.range (N + 1), (1 + c * (X : S⟦X⟧) ^ j) by ring]
  refine dvd_mul_of_dvd_left (dvd_finset_prod_sub_one _ fun i hi ↦ ?_) _
  have hnot := (Finset.mem_sdiff.mp hi).2; rw [Finset.mem_range, not_lt] at hnot
  rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧) hnot) _

private lemma jtp_unit_shift_T_coeff {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    (a₀ b₀ : S⟦X⟧) (hab₀ : a₀ * b₀ = (X : S⟦X⟧)) (M r : ℕ) (hr : r ≤ M) :
    let aS : (S⟦X⟧)⟦X⟧ := C a₀ * X
    let bS : (S⟦X⟧)⟦X⟧ := C b₀ * X
    coeff r ((∏' j : ℕ, (1 - (aS * bS) ^ (j + 1))) *
      (∏' j : ℕ, (1 + aS * (aS * bS) ^ j)) *
      (∏' j : ℕ, (1 + bS * (aS * bS) ^ j))) =
    coeff r ((∏ j ∈ Finset.range (M + 1),
        (1 + C (-(X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 2))) *
      (∏ j ∈ Finset.range (M + 1),
        (1 + C (a₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))) *
      (∏ j ∈ Finset.range (M + 1),
        (1 + C (b₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1)))) := by
  dsimp only
  set aS : (S⟦X⟧)⟦X⟧ := C a₀ * X
  set bS : (S⟦X⟧)⟦X⟧ := C b₀ * X
  have habS : aS * bS = C (X : S⟦X⟧) * (X : (S⟦X⟧)⟦X⟧) ^ 2 := by
    have hc : C a₀ * C b₀ = C (X : S⟦X⟧) := by rw [← map_mul, hab₀]
    dsimp only [aS, bS]; rw [sq]
    linear_combination (X : (S⟦X⟧)⟦X⟧) * (X : (S⟦X⟧)⟦X⟧) * hc
  have hT0 : ∀ m ≤ M,
      coeff m (∏' j : ℕ, (1 - (aS * bS) ^ (j + 1))) =
      coeff m (∏ j ∈ Finset.range (M + 1),
        (1 + C (-(X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 2))) := fun m hm ↦ by
    rw [coeff_tprod_eq_coeff_prod_range (f := fun i ↦ 1 - (aS * bS) ^ (i + 1))
      (fun n ↦ ⟨n + 1, fun i hi ↦ by
        rw [sub_sub_cancel_left, habS, mul_pow, ← pow_mul]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)⟩)
      (N := M + 1) fun i hi ↦ by
        rw [sub_sub_cancel_left, habS, mul_pow, ← pow_mul]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [habS]; exact (one_add_C_neg_X_pow_eq (X : S⟦X⟧) j).symm
  have hT1 : ∀ m ≤ M,
      coeff m (∏' j : ℕ, (1 + aS * (aS * bS) ^ j)) =
      coeff m (∏ j ∈ Finset.range (M + 1),
        (1 + C (a₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))) := fun m hm ↦ by
    rw [coeff_tprod_eq_coeff_prod_range (f := fun i ↦ 1 + aS * (aS * bS) ^ i)
      (fun n ↦ ⟨n + 1, fun i hi ↦ by
        rw [add_sub_cancel_left, habS, mul_pow, ← pow_mul, ← mul_assoc]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _⟩)
      (N := M + 1) fun i hi ↦ by
        rw [add_sub_cancel_left, habS, mul_pow, ← pow_mul, ← mul_assoc]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [habS]; exact (one_add_C_mul_X_pow_eq a₀ (X : S⟦X⟧) j).symm
  have hT2 : ∀ m ≤ M,
      coeff m (∏' j : ℕ, (1 + bS * (aS * bS) ^ j)) =
      coeff m (∏ j ∈ Finset.range (M + 1),
        (1 + C (b₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))) := fun m hm ↦ by
    rw [coeff_tprod_eq_coeff_prod_range (f := fun i ↦ 1 + bS * (aS * bS) ^ i)
      (fun n ↦ ⟨n + 1, fun i hi ↦ by
        rw [add_sub_cancel_left, habS, mul_pow, ← pow_mul, ← mul_assoc]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _⟩)
      (N := M + 1) fun i hi ↦ by
        rw [add_sub_cancel_left, habS, mul_pow, ← pow_mul, ← mul_assoc]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [habS]; exact (one_add_C_mul_X_pow_eq b₀ (X : S⟦X⟧) j).symm
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have h01 : coeff p.1 ((∏' j : ℕ, (1 - (aS * bS) ^ (j + 1))) *
      (∏' j : ℕ, (1 + aS * (aS * bS) ^ j))) =
      coeff p.1 ((∏ j ∈ Finset.range (M + 1),
        (1 + C (-(X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 2))) *
        ∏ j ∈ Finset.range (M + 1),
          (1 + C (a₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_antidiagonal] at hq
    rw [hT0 q.1 (by omega), hT1 q.2 (by omega)]
  rw [h01, hT2 p.2 (by omega)]

private lemma jtp_unit_shift_F_eval_and_quarter {S : Type*} [CommRing S]
    (a₀ b₀ : S⟦X⟧) (hab₀ : a₀ * b₀ = (X : S⟦X⟧)) (M : ℕ) :
    let F0 := ∏ j ∈ Finset.range (M + 1),
      (1 + C (-(X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 2))
    let F1 := ∏ j ∈ Finset.range (M + 1),
      (1 + C (a₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))
    let F2 := ∏ j ∈ Finset.range (M + 1),
      (1 + C (b₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))
    let D_big : ℕ :=
      ((∑ j ∈ Finset.range (M + 1), (2 * j + 2)) +
        ∑ j ∈ Finset.range (M + 1), (2 * j + 1)) +
        ∑ j ∈ Finset.range (M + 1), (2 * j + 1)
    (∀ r, (X : S⟦X⟧) ^ ((r + 1) / 3) ∣ coeff r (F0 * F1 * F2)) ∧
    (∑ r ∈ Finset.range (D_big + 1), coeff r (F0 * F1 * F2) =
      (∏ j ∈ Finset.range (M + 1), (1 - (X : S⟦X⟧) ^ (j + 1))) *
      (∏ j ∈ Finset.range (M + 1), (1 + a₀ * (X : S⟦X⟧) ^ j)) *
      (∏ j ∈ Finset.range (M + 1), (1 + b₀ * (X : S⟦X⟧) ^ j))) := by
  dsimp only
  constructor
  · intro r
    let F0 := ∏ j ∈ Finset.range (M + 1),
      (1 + C (-(X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 2))
    let F1t := ∏ j ∈ Finset.range M,
      (1 + C (a₀ * (X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 3))
    let F2t := ∏ j ∈ Finset.range M,
      (1 + C (b₀ * (X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 3))
    have hF0 : ∀ m, (X : S⟦X⟧) ^ ((m + 2) / 3) ∣ coeff m F0 :=
      dvd_coeff_ceilThird_prod _ _ (fun j ↦ by
        rw [show (2 * j + 2 + 2) / 3 = (2 * j + 4) / 3 by omega]
        exact dvd_neg.mpr (pow_dvd_pow (X : S⟦X⟧) (by omega))) (M + 1)
    have hF1t : ∀ m, (X : S⟦X⟧) ^ ((m + 2) / 3) ∣ coeff m F1t :=
      dvd_coeff_ceilThird_prod _ _ (fun j ↦ by
        rw [show (2 * j + 3 + 2) / 3 = (2 * j + 5) / 3 by omega]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧) (by omega)) _) M
    have hF2t : ∀ m, (X : S⟦X⟧) ^ ((m + 2) / 3) ∣ coeff m F2t :=
      dvd_coeff_ceilThird_prod _ _ (fun j ↦ by
        rw [show (2 * j + 3 + 2) / 3 = (2 * j + 5) / 3 by omega]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧) (by omega)) _) M
    have hP : ∀ m, (X : S⟦X⟧) ^ ((m + 2) / 3) ∣ coeff m (F0 * (F1t * F2t)) :=
      dvd_coeff_ceilThird_mul hF0 (dvd_coeff_ceilThird_mul hF1t hF2t)
    have hsplit : (∏ j ∈ Finset.range (M + 1),
          (1 + C (-(X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 2))) *
        (∏ j ∈ Finset.range (M + 1),
          (1 + C (a₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))) *
        (∏ j ∈ Finset.range (M + 1),
          (1 + C (b₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))) =
        (1 + C (a₀ + b₀) * (X : (S⟦X⟧)⟦X⟧) + C (X : S⟦X⟧) * (X : (S⟦X⟧)⟦X⟧) ^ 2) *
          (F0 * (F1t * F2t)) := by
      have h1 : ∏ j ∈ Finset.range (M + 1),
            (1 + C (a₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1)) =
          (1 + C a₀ * (X : (S⟦X⟧)⟦X⟧)) * F1t := by
        rw [Finset.prod_range_succ', pow_zero, mul_one, mul_zero, zero_add, pow_one, mul_comm]
        rfl
      have h2 : ∏ j ∈ Finset.range (M + 1),
            (1 + C (b₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1)) =
          (1 + C b₀ * (X : (S⟦X⟧)⟦X⟧)) * F2t := by
        rw [Finset.prod_range_succ', pow_zero, mul_one, mul_zero, zero_add, pow_one, mul_comm]
        rfl
      have h00 : (1 + C a₀ * (X : (S⟦X⟧)⟦X⟧)) * (1 + C b₀ * (X : (S⟦X⟧)⟦X⟧)) =
          1 + C (a₀ + b₀) * (X : (S⟦X⟧)⟦X⟧) + C (X : S⟦X⟧) * (X : (S⟦X⟧)⟦X⟧) ^ 2 := by
        rw [map_add, ← hab₀, map_mul]
        ring
      rw [h1, h2]
      calc F0 * ((1 + C a₀ * X) * F1t) * ((1 + C b₀ * X) * F2t)
          = ((1 + C a₀ * X) * (1 + C b₀ * X)) * (F0 * (F1t * F2t)) := by ring
        _ = _ := by rw [h00]
    rw [hsplit, add_mul, add_mul, one_mul, map_add, map_add]
    refine dvd_add (dvd_add (dvd_trans (pow_dvd_pow (X : S⟦X⟧) (by omega)) (hP r)) ?_) ?_
    · rw [mul_assoc, coeff_C_mul]
      rcases r with _ | r
      · simp
      · rw [coeff_succ_X_mul]
        exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (X : S⟦X⟧) (by omega)) (hP r)) _
    · rw [mul_assoc, coeff_C_mul]
      rcases r with _ | _ | r
      · simp
      · simp
      · rw [show (r + 1 + 1) = r + 2 from rfl, coeff_X_pow_mul]
        have hdiv := mul_dvd_mul_left (X : S⟦X⟧) (hP r)
        rw [← pow_succ'] at hdiv
        exact dvd_trans (pow_dvd_pow (X : S⟦X⟧) (by omega)) hdiv
  · rw [sum_range_coeff_mul_eq
        (fun m hm ↦ coeff_mul_eq_zero_of_degree_lt
          (coeff_prod_one_add_C_mul_X_pow_eq_zero _ _ (M + 1))
          (coeff_prod_one_add_C_mul_X_pow_eq_zero _ _ (M + 1)) hm)
        (coeff_prod_one_add_C_mul_X_pow_eq_zero _ _ (M + 1)) le_rfl,
      sum_range_coeff_mul_eq (coeff_prod_one_add_C_mul_X_pow_eq_zero _ _ (M + 1))
        (coeff_prod_one_add_C_mul_X_pow_eq_zero _ _ (M + 1)) le_rfl,
      sum_range_coeff_prod_one_add_C_mul_X_pow, sum_range_coeff_prod_one_add_C_mul_X_pow,
      sum_range_coeff_prod_one_add_C_mul_X_pow]
    simp only [sub_eq_add_neg]

private lemma jtp_unit_shift_lhs_X {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    (a₀ b₀ : S⟦X⟧) (hab₀ : a₀ * b₀ = (X : S⟦X⟧)) (N : ℕ) :
    let M : ℕ := (2 * N + 2) ^ 2
    let aS : (S⟦X⟧)⟦X⟧ := C a₀ * X
    let bS : (S⟦X⟧)⟦X⟧ := C b₀ * X
    (X : S⟦X⟧) ^ (N + 1) ∣
      (∑ r ∈ Finset.range (M + 1),
        coeff r ((∏' j : ℕ, (1 - (aS * bS) ^ (j + 1))) *
          (∏' j : ℕ, (1 + aS * (aS * bS) ^ j)) *
          (∏' j : ℕ, (1 + bS * (aS * bS) ^ j)))) -
      ((∏ j ∈ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (j + 1))) *
        (∏ j ∈ Finset.range (N + 1), (1 + a₀ * (X : S⟦X⟧) ^ j)) *
        (∏ j ∈ Finset.range (N + 1), (1 + b₀ * (X : S⟦X⟧) ^ j))) := by
  dsimp only
  set M : ℕ := (2 * N + 2) ^ 2
  have hNM : N + 1 ≤ M + 1 := by dsimp only [M]; nlinarith
  let D_big : ℕ :=
    ((∑ j ∈ Finset.range (M + 1), (2 * j + 2)) +
      ∑ j ∈ Finset.range (M + 1), (2 * j + 1)) +
      ∑ j ∈ Finset.range (M + 1), (2 * j + 1)
  have hMD : M ≤ D_big := by
    dsimp only [D_big]
    rw [sum_two_mul_add_two_eq, sum_two_mul_add_one_eq]; dsimp only [M]; nlinarith
  obtain ⟨hF_quarter, heval_F⟩ := jtp_unit_shift_F_eval_and_quarter a₀ b₀ hab₀ M
  set F0 := ∏ j ∈ Finset.range (M + 1),
    (1 + C (-(X : S⟦X⟧) ^ (j + 1)) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 2))
  set F1 := ∏ j ∈ Finset.range (M + 1),
    (1 + C (a₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))
  set F2 := ∏ j ∈ Finset.range (M + 1),
    (1 + C (b₀ * (X : S⟦X⟧) ^ j) * (X : (S⟦X⟧)⟦X⟧) ^ (2 * j + 1))
  have hcoeff_eq : ∀ r ∈ Finset.range (M + 1),
      coeff r ((∏' j : ℕ, (1 - (C a₀ * X * (C b₀ * X)) ^ (j + 1))) *
        (∏' j : ℕ, (1 + C a₀ * X * (C a₀ * X * (C b₀ * X)) ^ j)) *
        (∏' j : ℕ, (1 + C b₀ * X * (C a₀ * X * (C b₀ * X)) ^ j))) =
      coeff r (F0 * F1 * F2) := fun r hr ↦
    jtp_unit_shift_T_coeff a₀ b₀ hab₀ M r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  set PM0 := ∏ j ∈ Finset.range (M + 1), (1 - (X : S⟦X⟧) ^ (j + 1))
  set PM1 := ∏ j ∈ Finset.range (M + 1), (1 + a₀ * (X : S⟦X⟧) ^ j)
  set PM2 := ∏ j ∈ Finset.range (M + 1), (1 + b₀ * (X : S⟦X⟧) ^ j)
  set QN0 := ∏ j ∈ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (j + 1))
  set QN1 := ∏ j ∈ Finset.range (N + 1), (1 + a₀ * (X : S⟦X⟧) ^ j)
  set QN2 := ∏ j ∈ Finset.range (N + 1), (1 + b₀ * (X : S⟦X⟧) ^ j)
  have h0_diff : (X : S⟦X⟧) ^ (N + 1) ∣ PM0 - QN0 := by
    dsimp only [PM0, QN0]
    rw [← Finset.prod_sdiff (Finset.range_mono hNM),
      show (∏ i ∈ Finset.range (M + 1) \ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (i + 1))) *
          (∏ i ∈ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (i + 1))) -
        ∏ j ∈ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (j + 1)) =
      ((∏ i ∈ Finset.range (M + 1) \ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (i + 1))) - 1) *
        ∏ j ∈ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (j + 1)) by ring]
    refine dvd_mul_of_dvd_left (dvd_finset_prod_sub_one _ fun i hi ↦ ?_) _
    have hnot := (Finset.mem_sdiff.mp hi).2; rw [Finset.mem_range, not_lt] at hnot
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : S⟦X⟧) (by omega))
  have htail_F : (X : S⟦X⟧) ^ (N + 1) ∣
      ∑ r ∈ Finset.range (D_big + 1) \ Finset.range (M + 1), coeff r (F0 * F1 * F2) := by
    refine Finset.dvd_sum fun r hr ↦ ?_
    have hnot := (Finset.mem_sdiff.mp hr).2; rw [Finset.mem_range, not_lt] at hnot
    have h3N : 3 * (N + 1) ≤ r + 1 := by dsimp only [M] at hnot; nlinarith
    exact dvd_trans (pow_dvd_pow (X : S⟦X⟧) (by omega)) (hF_quarter r)
  rw [Finset.sum_congr rfl hcoeff_eq]
  have hsplit_F :
      (∑ r ∈ Finset.range (M + 1), coeff r (F0 * F1 * F2)) - QN0 * QN1 * QN2 =
      (PM0 * PM1 * PM2 - QN0 * QN1 * QN2) -
        ∑ r ∈ Finset.range (D_big + 1) \ Finset.range (M + 1), coeff r (F0 * F1 * F2) := by
    have hs := Finset.sum_sdiff (f := fun r ↦ coeff r (F0 * F1 * F2))
      (Finset.range_mono (by omega : M + 1 ≤ D_big + 1))
    rw [heval_F] at hs
    linear_combination hs
  rw [hsplit_F, show PM0 * PM1 * PM2 - QN0 * QN1 * QN2 =
    (PM0 - QN0) * (PM1 * PM2) + QN0 * ((PM1 - QN1) * PM2 + QN1 * (PM2 - QN2)) by ring]
  exact dvd_sub
    (dvd_add (dvd_mul_of_dvd_left h0_diff _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (dvd_diff_prod_X_pow a₀ hNM) _)
        (dvd_mul_of_dvd_right (dvd_diff_prod_X_pow b₀ hNM) _)) _))
    htail_F

private lemma jtp_unit_shift_rhs_eq {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    (a₀ b₀ : S⟦X⟧) (N : ℕ) :
    let M : ℕ := (2 * N + 2) ^ 2
    let aS : (S⟦X⟧)⟦X⟧ := C a₀ * X
    let bS : (S⟦X⟧)⟦X⟧ := C b₀ * X
    ∑ r ∈ Finset.range (M + 1), coeff r (∑' k : ℤ, QAnalogue.jacobiTerm aS bS k) =
    ∑ k ∈ Finset.Icc (-((2 * N + 2 : ℕ) : ℤ)) (2 * N + 2), QAnalogue.jacobiTerm a₀ b₀ k := by
  dsimp only
  set M : ℕ := (2 * N + 2) ^ 2
  set aS : (S⟦X⟧)⟦X⟧ := C a₀ * X
  set bS : (S⟦X⟧)⟦X⟧ := C b₀ * X
  have hcoeff_sum : ∀ r ∈ Finset.range (M + 1),
      coeff r (∑' k : ℤ, QAnalogue.jacobiTerm aS bS k) =
      ∑ k ∈ Finset.Icc (-((2 * N + 2 : ℕ) : ℤ)) (2 * N + 2),
        coeff r (C (QAnalogue.jacobiTerm a₀ b₀ k) * (X : (S⟦X⟧)⟦X⟧) ^ (k.natAbs ^ 2)) := by
    intro r hr; rw [Finset.mem_range] at hr
    rw [coeff_tsum_jacobiTerm (by simp [aS]) (by simp [bS]) r, map_sum]
    dsimp only [aS, bS]
    simp_rw [jacobiTerm_C_mul_X]
    let B_icc := Finset.Icc (-((max r (2 * N + 2) : ℕ) : ℤ)) (max r (2 * N + 2) : ℕ)
    have h1 :
        ∑ x ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          coeff r (C (QAnalogue.jacobiTerm a₀ b₀ x) * (X : (S⟦X⟧)⟦X⟧) ^ (x.natAbs ^ 2)) =
        ∑ x ∈ B_icc,
          coeff r (C (QAnalogue.jacobiTerm a₀ b₀ x) * (X : (S⟦X⟧)⟦X⟧) ^ (x.natAbs ^ 2)) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hnot ↦ ?_
      have hgt : r < k.natAbs := by rw [Finset.mem_Icc] at hnot; omega
      have hsq : r < k.natAbs ^ 2 := by nlinarith
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    have h2 :
        ∑ k ∈ Finset.Icc (-((2 * N + 2 : ℕ) : ℤ)) (2 * N + 2),
          coeff r (C (QAnalogue.jacobiTerm a₀ b₀ k) * (X : (S⟦X⟧)⟦X⟧) ^ (k.natAbs ^ 2)) =
        ∑ k ∈ B_icc,
          coeff r (C (QAnalogue.jacobiTerm a₀ b₀ k) * (X : (S⟦X⟧)⟦X⟧) ^ (k.natAbs ^ 2)) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hnot ↦ ?_
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro hsq; apply hnot; rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ 2 * N + 2 := by
        by_contra hgt; push Not at hgt
        have hpow : (2 * N + 2) ^ 2 < k.natAbs ^ 2 := Nat.pow_lt_pow_left hgt two_ne_zero
        dsimp only [M] at hr; omega
      omega
    rw [h1, h2]
  rw [Finset.sum_congr rfl hcoeff_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hkabs : k.natAbs ≤ 2 * N + 2 := by omega
  have hsq_le : k.natAbs ^ 2 ≤ (2 * N + 2) ^ 2 := Nat.pow_le_pow_left hkabs 2
  have hsq : k.natAbs ^ 2 < M + 1 := by dsimp only [M]; omega
  rw [Finset.sum_eq_single (k.natAbs ^ 2)]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro r _ hr; rw [coeff_C_mul_X_pow, ite_eq_right hr]
  · intro hnot; exact absurd (Finset.mem_range.mpr hsq) hnot

private lemma jtp_unit_shift_prod_lhs {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    (c₁ c₂ : S) (N : ℕ) :
    let a₀ : S⟦X⟧ := C c₁ * X
    let b₀ : S⟦X⟧ := C c₂
    coeff N ((∏' j : ℕ, (1 - (X : S⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 + C c₁ * (X : S⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 + C c₂ * (X : S⟦X⟧) ^ j))) =
    coeff N ((∏ j ∈ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (j + 1))) *
      (∏ j ∈ Finset.range (N + 1), (1 + a₀ * (X : S⟦X⟧) ^ j)) *
      (∏ j ∈ Finset.range (N + 1), (1 + b₀ * (X : S⟦X⟧) ^ j))) := by
  dsimp only
  set a₀ : S⟦X⟧ := C c₁ * X
  set b₀ : S⟦X⟧ := C c₂
  have hd0 := X_pow_dvd_tprod_sub_prod (A := S)
    (fun n ↦ ⟨n + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : S⟦X⟧) (by omega))⟩)
    (K := N + 1) (f := fun j ↦ 1 - (X : S⟦X⟧) ^ (j + 1))
    (g := fun j ↦ 1 - (X : S⟦X⟧) ^ (j + 1)) (fun _ _ ↦ rfl) fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : S⟦X⟧) (by omega))
  have hd1 := X_pow_dvd_tprod_sub_prod (A := S)
    (fun n ↦ ⟨n + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧) (by omega)) _⟩)
    (K := N + 1) (f := fun j ↦ 1 + C c₁ * (X : S⟦X⟧) ^ (j + 1))
    (g := fun j ↦ 1 + a₀ * (X : S⟦X⟧) ^ j)
    (fun j _ ↦ by simp only [a₀]; ring) fun i hi ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧) (by omega)) _
  have hd2 := X_pow_dvd_tprod_sub_prod (A := S)
    (fun n ↦ ⟨n + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧) (by omega)) _⟩)
    (K := N + 1) (f := fun j ↦ 1 + C c₂ * (X : S⟦X⟧) ^ j)
    (g := fun j ↦ 1 + b₀ * (X : S⟦X⟧) ^ j)
    (fun _ _ ↦ rfl) fun i hi ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧) (by omega)) _
  set P0 := ∏' j : ℕ, (1 - (X : S⟦X⟧) ^ (j + 1))
  set P1 := ∏' j : ℕ, (1 + C c₁ * (X : S⟦X⟧) ^ (j + 1))
  set P2 := ∏' j : ℕ, (1 + C c₂ * (X : S⟦X⟧) ^ j)
  set Q0 := ∏ j ∈ Finset.range (N + 1), (1 - (X : S⟦X⟧) ^ (j + 1))
  set Q1 := ∏ j ∈ Finset.range (N + 1), (1 + a₀ * (X : S⟦X⟧) ^ j)
  set Q2 := ∏ j ∈ Finset.range (N + 1), (1 + b₀ * (X : S⟦X⟧) ^ j)
  refine coeff_eq_of_X_pow_dvd_sub ?_
  rw [show P0 * P1 * P2 - Q0 * Q1 * Q2 =
    (P0 - Q0) * (P1 * P2) + Q0 * ((P1 - Q1) * P2 + Q1 * (P2 - Q2)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hd0 _)
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)) _)

private lemma jtp_unit_shift_sum_rhs {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]
    (c₁ c₂ : S) (N : ℕ) :
    let a₀ : S⟦X⟧ := C c₁ * X
    let b₀ : S⟦X⟧ := C c₂
    coeff N (∑' k : ℤ, QAnalogue.jacobiTerm a₀ b₀ k) =
    coeff N (∑ k ∈ Finset.Icc (-((2 * N + 2 : ℕ) : ℤ)) (2 * N + 2),
      QAnalogue.jacobiTerm a₀ b₀ k) := by
  dsimp only
  set a₀ : S⟦X⟧ := C c₁ * X
  set b₀ : S⟦X⟧ := C c₂
  have hhs : HasSum (QAnalogue.jacobiTerm a₀ b₀)
      (mk fun n ↦ coeff n (∑ k ∈ Finset.Icc (-((2 * n + 2 : ℕ) : ℤ)) (2 * n + 2),
        QAnalogue.jacobiTerm a₀ b₀ k)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff (R := S)]
    intro n; simp only [coeff_mk, map_sum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    refine X_pow_dvd_iff.mp ?_ n (Nat.lt_succ_self n)
    cases k with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast] at hk
      rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast]; simp only [a₀, mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧)
        (le_tri_of_le (by omega))) _) _
    | negSucc m =>
      rw [QAnalogue.jacobiTerm_negSucc]; simp only [a₀, mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : S⟦X⟧)
        (le_tri_of_le (by omega))) _) _
  rw [hhs.tsum_eq, coeff_mk]

/-- Unit-shifted specialization of `PowerSeries.jacobi_triple_product` in `(S⟦Y⟧)⟦q⟧`:
$(q; q)_\infty (- \varepsilon_1 u q; q)_\infty (-\varepsilon_2 v; q)_\infty =
\sum_{k \in \mathbb{Z}} \mathrm{jacobiTerm}(\varepsilon_1 u q, \varepsilon_2 v, k)$ when
$\varepsilon_1 \varepsilon_2 = 1$ and $u v = 1$. -/
theorem jtp_unit_shift (S : Type*) [CommRing S] [TopologicalSpace S] [T2Space S]
    {ε₁ ε₂ : S} (hε : ε₁ * ε₂ = 1) {u v : S⟦X⟧} (huv : u * v = 1) :
    (∏' j : ℕ, (1 - (X : (S⟦X⟧)⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 + C (ε₁ • u) * (X : (S⟦X⟧)⟦X⟧) ^ (j + 1))) *
      (∏' j : ℕ, (1 + C (ε₂ • v) * (X : (S⟦X⟧)⟦X⟧) ^ j)) =
    ∑' k : ℤ, QAnalogue.jacobiTerm
      (C (ε₁ • u) * (X : (S⟦X⟧)⟦X⟧)) (C (ε₂ • v)) k := by
  let a₀ : (S⟦X⟧)⟦X⟧ := C (ε₁ • u) * X
  let b₀ : (S⟦X⟧)⟦X⟧ := C (ε₂ • v)
  have hab₀ : a₀ * b₀ = (X : (S⟦X⟧)⟦X⟧) := by
    dsimp only [a₀, b₀]
    have hc : C (ε₁ • u) * C (ε₂ • v) = (1 : (S⟦X⟧)⟦X⟧) := by
      rw [← map_mul, smul_mul_smul_comm, hε, huv, one_smul, map_one]
    linear_combination (X : (S⟦X⟧)⟦X⟧) * hc
  let aS : ((S⟦X⟧)⟦X⟧)⟦X⟧ := C a₀ * X
  let bS : ((S⟦X⟧)⟦X⟧)⟦X⟧ := C b₀ * X
  have hjtp := PowerSeries.jacobi_triple_product (a := aS) (b := bS) (by simp [aS]) (by simp [bS])
  refine PowerSeries.ext fun N ↦ ?_
  let M : ℕ := (2 * N + 2) ^ 2
  have hsum := congrArg (fun F : ((S⟦X⟧)⟦X⟧)⟦X⟧ ↦ ∑ r ∈ Finset.range (M + 1), coeff r F) hjtp
  have hlhs_X := jtp_unit_shift_lhs_X a₀ b₀ hab₀ N
  have hrhs_eq := jtp_unit_shift_rhs_eq a₀ b₀ N
  dsimp only at hsum hlhs_X hrhs_eq
  rw [hsum, hrhs_eq] at hlhs_X
  have hdiff := coeff_eq_of_X_pow_dvd_sub hlhs_X
  rw [jtp_unit_shift_prod_lhs (ε₁ • u) (ε₂ • v) N, jtp_unit_shift_sum_rhs (ε₁ • u) (ε₂ • v) N]
  exact hdiff.symm

end ComplexExponentialBridge

section IteratedSeriesBridge

theorem dvd_one_sub_C_mul_X_pow {A : Type*} [CommRing A] (c : ℕ → A) {s : ℕ} (hs : s ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - C (c i) * (X : A⟦X⟧) ^ (s * i + 1)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hs)
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow (X : A⟦X⟧) (by omega)) _)⟩

theorem dvd_one_add_C_mul_X_pow {A : Type*} [CommRing A] (c : ℕ → A) {s : ℕ} (hs : s ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + C (c i) * (X : A⟦X⟧) ^ (s * i + 1)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hs)
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (X : A⟦X⟧) (by omega)) _⟩

theorem map_C_cosScaled {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (n : ℕ) :
    PowerSeries.map (PowerSeries.map φ) (C (cosScaled R n)) = C (cosScaled S n) := by
  rw [map_C]; congr 1; ext k
  rw [cosScaled_def, cosScaled_def, coeff_map, coeff_rescale, coeff_rescale, PowerSeries.cos,
    PowerSeries.cos, coeff_mk, coeff_mk, map_mul, map_pow, map_natCast]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

theorem map_C_sinScaled {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (n : ℕ) :
    PowerSeries.map (PowerSeries.map φ) (C (sinScaled R n)) = C (sinScaled S n) := by
  rw [map_C]; congr 1; ext k
  rw [sinScaled_def, sinScaled_def, coeff_map, coeff_rescale, coeff_rescale, PowerSeries.sin,
    PowerSeries.sin, coeff_mk, coeff_mk, map_mul, map_pow, map_natCast]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

theorem map_C_cosScaledInt {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (φ : R →+* S) (n : ℤ) :
    PowerSeries.map (PowerSeries.map φ) (C (cosScaledInt R n)) = C (cosScaledInt S n) := by
  rw [map_C]; congr 1; ext k
  rw [cosScaledInt_def, cosScaledInt_def, coeff_map, coeff_rescale, coeff_rescale, PowerSeries.cos,
    PowerSeries.cos, coeff_mk, coeff_mk, map_mul, map_pow, map_intCast]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

theorem map_C_sinScaledInt {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] (φ : R →+* S) (n : ℤ) :
    PowerSeries.map (PowerSeries.map φ) (C (sinScaledInt R n)) = C (sinScaledInt S n) := by
  rw [map_C]; congr 1; ext k
  rw [sinScaledInt_def, sinScaledInt_def, coeff_map, coeff_rescale, coeff_rescale, PowerSeries.sin,
    PowerSeries.sin, coeff_mk, coeff_mk, map_mul, map_pow, map_intCast]
  split_ifs <;> simp [RingHom.map_rat_algebraMap]

theorem map_C_map_C_injective_rat_complex :
    Function.Injective (PowerSeries.map (PowerSeries.map (algebraMap ℚ ℂ))) := by
  intro f g h
  ext d m
  have h1 := congrArg (fun F : (ℂ⟦X⟧)⟦X⟧ ↦ coeff m (coeff d F)) h
  rw [coeff_map, coeff_map, coeff_map, coeff_map] at h1
  exact RingHom.injective (algebraMap ℚ ℂ) h1

theorem map_tprod_of_X_pow_dvd {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [T2Space R] [TopologicalSpace S] [T2Space S] (φ : R →+* S)
    {f : ℕ → (R⟦X⟧)⟦X⟧} (hf : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ f i - 1) :
    PowerSeries.map (PowerSeries.map φ) (∏' i : ℕ, f i) =
      ∏' i : ℕ, PowerSeries.map (PowerSeries.map φ) (f i) := by
  let Φ := PowerSeries.map (PowerSeries.map φ)
  refine PowerSeries.ext fun d ↦ ?_
  obtain ⟨B, hB⟩ := hf d
  have hprod_map : coeff d (∏ i ∈ Finset.range B, Φ (f i)) =
      PowerSeries.map φ (coeff d (∏ i ∈ Finset.range B, f i)) := by
    rw [← map_prod Φ, coeff_map]
  rw [coeff_map, coeff_tprod_eq_coeff_prod_range hf (N := B) hB, ← hprod_map]
  symm
  refine coeff_tprod_eq_coeff_prod_range (f := fun i ↦ Φ (f i))
    (fun n ↦ ⟨Classical.choose (hf n), fun i hi ↦ ?_⟩) (N := B) fun i hi ↦ ?_
  · obtain ⟨q, hq⟩ := Classical.choose_spec (hf n) i hi
    refine ⟨Φ q, ?_⟩
    have hq' := congrArg Φ hq
    simp only [Φ, map_sub, map_one, map_mul, map_pow, PowerSeries.map_X] at hq'
    exact hq'
  · obtain ⟨q, hq⟩ := hB i hi
    refine ⟨Φ q, ?_⟩
    have hq' := congrArg Φ hq
    simp only [Φ, map_sub, map_one, map_mul, map_pow, PowerSeries.map_X] at hq'
    exact hq'

end IteratedSeriesBridge

end Papers.arxiv_2407_08437

end
