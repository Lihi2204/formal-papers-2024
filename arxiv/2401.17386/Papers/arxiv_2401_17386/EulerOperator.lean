module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Gawron, Maciej Ulas, "Signs behaviour
   of sums of weighted numbers of compositions", arXiv:2401.17386v1,
   https://arxiv.org/abs/2401.17386v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.CharP.Derivation
public import Mathlib.Basic.Real.Basic

import TauCeti.RingTheory.Derivation.Basic

/-!
# Properties of the Polynomial Euler Derivation

This module establishes the linearity, degree preservation, iterated Leibniz rule, and explicit
monomial and coefficient formulas for the Euler derivation `Polynomial.eulerDerivation R`, defined
on `R[X]` by `f ↦ X * f.derivative`, together with a concrete witness on `ℝ[X]`.

## Main declarations

* `Polynomial.eulerDerivation_smul_add_smul`: `R`-linearity of `eulerDerivation R` on
  `u • f + v • g`.
* `Polynomial.coeff_eulerDerivation`: coefficient action
  `(eulerDerivation R f).coeff i = (i : R) * f.coeff i`.
* `Polynomial.natDegree_eulerDerivation_le`: degree bound
  `(eulerDerivation R f).natDegree ≤ f.natDegree` over any commutative semiring `R`.
* `Polynomial.natDegree_eulerDerivation_of_natDegree_pos`,
  `Polynomial.natDegree_eulerDerivation_of_not_mem_range_C`,
  `Polynomial.degree_eulerDerivation_of_not_mem_range_C`: degree preservation for non-constant
  polynomials over a commutative semiring `R` with `[CharZero R] [NoZeroDivisors R]`.
* `Polynomial.natDegree_iterate_eulerDerivation_le`: degree bound for arbitrary iterates of
  `eulerDerivation R`.
* `Polynomial.iterate_eulerDerivation_mul`: iterated Leibniz rule for
  `(eulerDerivation R)^[k] (f * g)`.
* `Polynomial.eulerDerivation_C_mul_X_pow`, `Polynomial.iterate_eulerDerivation_C_mul_X_pow`,
  `Polynomial.iterate_eulerDerivation_sum_range`, `Polynomial.coeff_iterate_eulerDerivation`:
  explicit action of `eulerDerivation R` and its iterates on monomials, finite polynomial sums,
  and individual coefficients.
* `Polynomial.exists_eulerDerivation_witness_real`: concrete non-vacuity witness on
  `1 + C 2 * X + C 3 * X ^ 3 : ℝ[X]`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2401.17386`).
- `\label{delta}` (1): `Polynomial.eulerDerivation_smul_add_smul`.
- `\label{delta}` (2): `Polynomial.natDegree_eulerDerivation_le`,
  `Polynomial.natDegree_eulerDerivation_of_natDegree_pos`,
  `Polynomial.natDegree_eulerDerivation_of_not_mem_range_C`,
  `Polynomial.degree_eulerDerivation_of_not_mem_range_C`,
  `Polynomial.natDegree_iterate_eulerDerivation_le`.
- `\label{delta}` (3): `Polynomial.iterate_eulerDerivation_mul`.
- `\label{delta}` (4): `eulerDerivation_C_mul_X_pow`,
  `iterate_eulerDerivation_C_mul_X_pow`,
  `iterate_eulerDerivation_sum_range`,
  `coeff_iterate_eulerDerivation`, `coeff_eulerDerivation`.
-/

public section

namespace Papers.arxiv_2401_17386

open Polynomial

section CommSemiring

/-- The Euler derivation `eulerDerivation R` is `R`-linear on combinations `u • f + v • g`. -/
theorem eulerDerivation_smul_add_smul {R : Type*} [CommSemiring R] (u v : R) (f g : R[X]) :
    eulerDerivation R (u • f + v • g) = u • eulerDerivation R f + v • eulerDerivation R g := by
  rw [map_add, Derivation.map_smul, Derivation.map_smul]

/-- Coefficient formula for `eulerDerivation R`: the `i`-th coefficient of `eulerDerivation R f`
is `(i : R) * f.coeff i`. -/
theorem coeff_eulerDerivation {R : Type*} [CommSemiring R] (i : ℕ) (f : R[X]) :
    (eulerDerivation R f).coeff i = (i : R) * f.coeff i := by
  cases i with
  | zero =>
    rw [eulerDerivation_apply, mul_comm, coeff_mul_X_zero, Nat.cast_zero, zero_mul]
  | succ i =>
    rw [eulerDerivation_apply, coeff_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]

/-- Iterated coefficient formula for `eulerDerivation R`: the `i`-th coefficient of
`(eulerDerivation R)^[k] f` is `(i : R) ^ k * f.coeff i`. -/
theorem coeff_iterate_eulerDerivation {R : Type*} [CommSemiring R] (k i : ℕ) (f : R[X]) :
    ((eulerDerivation R)^[k] f).coeff i = (i : R) ^ k * f.coeff i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_eulerDerivation, ih, ← mul_assoc, ← pow_succ']

/-- The Euler derivation never increases the natural degree of a polynomial over a commutative
semiring `R`. -/
theorem natDegree_eulerDerivation_le {R : Type*} [CommSemiring R] (f : R[X]) :
    (eulerDerivation R f).natDegree ≤ f.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [coeff_eulerDerivation, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

/-- Iterating `eulerDerivation R` never increases the natural degree of a polynomial over a
commutative semiring `R`. -/
theorem natDegree_iterate_eulerDerivation_le {R : Type*} [CommSemiring R] (k : ℕ) (f : R[X]) :
    ((eulerDerivation R)^[k] f).natDegree ≤ f.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [coeff_iterate_eulerDerivation, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

/-- Over a commutative semiring `R` with `[CharZero R] [NoZeroDivisors R]`, `eulerDerivation R`
preserves the natural degree of every polynomial with `0 < f.natDegree`. -/
theorem natDegree_eulerDerivation_of_natDegree_pos {R : Type*} [CommSemiring R] [CharZero R]
    [NoZeroDivisors R] {f : R[X]} (hf : 0 < f.natDegree) :
    (eulerDerivation R f).natDegree = f.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_eulerDerivation_le f) ?_
  rw [coeff_eulerDerivation]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf
    exact lt_irrefl 0 hf
  have hcast : (f.natDegree : R) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  exact mul_ne_zero hcast hlead

/-- Over a commutative semiring `R` with `[CharZero R] [NoZeroDivisors R]`, `eulerDerivation R`
preserves the natural degree of every non-constant polynomial `f ∉ Set.range Polynomial.C`. -/
theorem natDegree_eulerDerivation_of_not_mem_range_C {R : Type*} [CommSemiring R] [CharZero R]
    [NoZeroDivisors R] {f : R[X]} (hf : f ∉ Set.range (Polynomial.C : R →+* R[X])) :
    (eulerDerivation R f).natDegree = f.natDegree := by
  have hf_pos : 0 < f.natDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hf ⟨f.coeff 0, (eq_C_of_natDegree_eq_zero h0).symm⟩
  exact natDegree_eulerDerivation_of_natDegree_pos hf_pos

/-- Over a commutative semiring `R` with `[CharZero R] [NoZeroDivisors R]`, `eulerDerivation R`
preserves the degree of every non-constant polynomial `f ∉ Set.range Polynomial.C`. -/
theorem degree_eulerDerivation_of_not_mem_range_C {R : Type*} [CommSemiring R] [CharZero R]
    [NoZeroDivisors R] {f : R[X]} (hf : f ∉ Set.range (Polynomial.C : R →+* R[X])) :
    (eulerDerivation R f).degree = f.degree := by
  have hf_pos : 0 < f.natDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hf ⟨f.coeff 0, (eq_C_of_natDegree_eq_zero h0).symm⟩
  have hnat : (eulerDerivation R f).natDegree = f.natDegree :=
    natDegree_eulerDerivation_of_natDegree_pos hf_pos
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hf_pos; exact lt_irrefl 0 hf_pos
  have hed_ne : eulerDerivation R f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hnat
    exact hf_pos.ne hnat
  rw [degree_eq_natDegree hed_ne, degree_eq_natDegree hf_ne, hnat]

/-- Iterated Leibniz rule for `eulerDerivation R` on a product `f * g`. -/
theorem iterate_eulerDerivation_mul {R : Type*} [CommSemiring R] (k : ℕ) (f g : R[X]) :
    (eulerDerivation R)^[k] (f * g) =
      ∑ i ∈ Finset.range (k + 1),
        k.choose i • ((eulerDerivation R)^[i] f * (eulerDerivation R)^[k - i] g) := by
  rw [Derivation.iterate_apply_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ k.choose i • ((eulerDerivation R)^[i] f * (eulerDerivation R)^[j] g)) k

/-- Action of `eulerDerivation R` on a monomial `C a * X ^ i`. -/
theorem eulerDerivation_C_mul_X_pow {R : Type*} [CommSemiring R] (a : R) (i : ℕ) :
    eulerDerivation R (C a * X ^ i) = C (a * (i : R)) * X ^ i := by
  ext j
  rw [coeff_eulerDerivation, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs with hj
  · subst hj
    ring
  · rw [mul_zero]

/-- Action of the `k`-th iterate of `eulerDerivation R` on a monomial `C a * X ^ i`. -/
theorem iterate_eulerDerivation_C_mul_X_pow {R : Type*} [CommSemiring R] (k : ℕ) (a : R)
    (i : ℕ) :
    (eulerDerivation R)^[k] (C a * X ^ i) = C (a * (i : R) ^ k) * X ^ i := by
  ext j
  rw [coeff_iterate_eulerDerivation, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs with hj
  · subst hj
    ring
  · rw [mul_zero]

/-- Action of the `k`-th iterate of `eulerDerivation R` on a polynomial written as a finite sum
`∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i`. -/
theorem iterate_eulerDerivation_sum_range {R : Type*} [CommSemiring R] (k n : ℕ) (a : ℕ → R) :
    (eulerDerivation R)^[k] (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i) =
      ∑ i ∈ Finset.range (n + 1), C (a i * (i : R) ^ k) * X ^ i := by
  have hsum : ∀ s : Finset ℕ, ∀ g : ℕ → R[X],
      (eulerDerivation R)^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, (eulerDerivation R)^[k] (g i) := by
    intro s g
    induction k generalizing s g with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      simp_rw [← Function.iterate_succ_apply']
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ iterate_eulerDerivation_C_mul_X_pow k (a i) i

end CommSemiring

section RealWitness

/-- Concrete non-vacuity witness over `ℝ` on `f = 1 + C 2 * X + C 3 * X ^ 3`: `f` is not
constant, has natural degree `3` preserved by `eulerDerivation ℝ`, and transforms explicitly under
its first two iterates. -/
theorem exists_eulerDerivation_witness_real :
    ∃ f : ℝ[X],
      f = 1 + C 2 * X + C 3 * X ^ 3 ∧
      f ∉ Set.range (Polynomial.C : ℝ →+* ℝ[X]) ∧
      f.natDegree = 3 ∧
      (eulerDerivation ℝ f).natDegree = 3 ∧
      eulerDerivation ℝ f = C 2 * X + C 9 * X ^ 3 ∧
      (eulerDerivation ℝ)^[2] f = C 2 * X + C 27 * X ^ 3 := by
  let f : ℝ[X] := 1 + C 2 * X + C 3 * X ^ 3
  have hf_le : f.natDegree ≤ 3 := by
    refine natDegree_add_le_of_degree_le ?_ (natDegree_C_mul_X_pow_le 3 3)
    exact natDegree_add_le_of_degree_le (by simp) (by simp)
  have hf_coeff : f.coeff 3 = 3 := by
    simp [f, coeff_one]
  have hf_deg : f.natDegree = 3 :=
    natDegree_eq_of_le_of_coeff_ne_zero hf_le (by rw [hf_coeff]; norm_num)
  have hf_not_C : f ∉ Set.range (Polynomial.C : ℝ →+* ℝ[X]) := by
    rintro ⟨c, hc⟩
    have hc_deg := congrArg Polynomial.natDegree hc
    simp [hf_deg] at hc_deg
  have hed_deg : (eulerDerivation ℝ f).natDegree = 3 := by
    rw [natDegree_eulerDerivation_of_not_mem_range_C hf_not_C, hf_deg]
  have hed1 : eulerDerivation ℝ f = C 2 * X + C 9 * X ^ 3 := by
    have hf1 : f = C 1 * X ^ 0 + C 2 * X ^ 1 + C 3 * X ^ 3 := by
      simp [f]
    rw [hf1, map_add, map_add, eulerDerivation_C_mul_X_pow, eulerDerivation_C_mul_X_pow,
      eulerDerivation_C_mul_X_pow]
    norm_num
  have hed2 : (eulerDerivation ℝ)^[2] f = C 2 * X + C 27 * X ^ 3 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hed1, map_add]
    have h1 : eulerDerivation ℝ (C (2 : ℝ) * X) = C 2 * X := by
      rw [← pow_one (X : ℝ[X]), eulerDerivation_C_mul_X_pow, Nat.cast_one, mul_one]
    have h3 : eulerDerivation ℝ (C (9 : ℝ) * X ^ 3) = C 27 * X ^ 3 := by
      rw [eulerDerivation_C_mul_X_pow]
      norm_num
    rw [h1, h3]
  exact ⟨f, rfl, hf_not_C, hf_deg, hed_deg, hed1, hed2⟩

end RealWitness

end Papers.arxiv_2401_17386
