module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumandeep Kaur, Surender Kumar, László
   Remete, "On the index of power compositional polynomials", arXiv:2404.17351,
   https://arxiv.org/abs/2404.17351, DOI: https://doi.org/10.1016/j.ffa.2025.102642. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17351.PrimePowerTheorems

import PaperLib.RingTheory.AdjoinRoot.Uchida
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.Algebra.Polynomial.MapZMod
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.RootEnumeration

/-!
# Perturbed-Binomial Trinomial Families and Kaur–Kumar Monogenicity

This module formalizes the discriminant formula, the Kaur–Kumar monogenicity criterion (proved
unconditionally under standard Lean axioms), Proposition 4.4 (including its `rad(k) ∣ rad(A)`
specialization), Eisenstein irreducibility for squarefree `A ≠ ±1`, and an infinite-family
monogenicity witness for `f(X) = X ^ d + A (B X + 1) ^ m` from Section 4 of Sumandeep Kaur,
Surender Kumar, and László Remete, *On the index of power compositional polynomials*
(`arXiv:2404.17351`, DOI `10.1016/j.ffa.2025.102642`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_17351.monic_trinomial_perturbed`,
  `natDegree_trinomial_perturbed`, `eval_zero_trinomial_perturbed`,
  `trinomialPerturbed_B_ne_zero`: structural properties of `X ^ d + C A * (C B * X + 1) ^ m`.
* `Papers.arxiv_2404_17351.discr_trinomial_perturbed`: exact discriminant formula for
  `X ^ d + C A * (C B * X + 1) ^ m`.
* `Papers.arxiv_2404_17351.dvd_intIndex_trinomial_perturbed_iff`: prime-divisor criterion for
  `intIndex (X ^ d + C A * (C B * X + 1) ^ m)`.
* `Papers.arxiv_2404_17351.isMonogenic_trinomial_perturbed_iff`: Kaur–Kumar Theorem 1.1,
  `f.IsMonogenic ↔ Squarefree A ∧ Squarefree Δ`.
* `Papers.arxiv_2404_17351.isMonogenic_trinomial_perturbed_comp_X_pow_iff`: Proposition 4.4,
  characterizing monogenicity of `f(X ^ k)`.
* `Papers.arxiv_2404_17351.isMonogenic_trinomial_perturbed_comp_X_pow_of_radical_dvd`:
  Proposition 4.4 (`Furthermore`), when `rad(k) ∣ rad(A)`.
* `Papers.arxiv_2404_17351.isEisensteinAt_trinomial_perturbed_comp_X_pow`,
  `irreducible_trinomial_perturbed_comp_X_pow_of_squarefree`,
  `isMonogenic_trinomial_perturbed_comp_X_pow_of_squarefree_of_radical_dvd`: infinite-family
  Eisenstein irreducibility and monogenicity for squarefree `A ≠ ±1`.
* `Papers.arxiv_2404_17351.isMonogenic_X_cube_add_two_mul_X_add_one_sq_comp_two_pow`:
  concrete infinite-family non-vacuity witness `(X ^ 3 + 2 (X + 1) ^ 2)(X ^ (2 ^ u))`.
* `Papers.arxiv_2404_17351.counterexample_prop44_eisenstein_prime_of_k`: counterexample to the
  proof slip in `main.tex` line 851 claiming Eisenstein property at a prime divisor of `k`.

## Source correspondence

* `main.tex` (`arXiv:2404.17351`), Section 4:
  - Proposition 4.4 (lines 840–849): `isMonogenic_trinomial_perturbed_comp_X_pow_iff`,
    `isMonogenic_trinomial_perturbed_comp_X_pow_of_radical_dvd`;
  - Proof of Proposition 4.4 (lines 850–851), invoking `\cite[Theorem 1.1]{susu}`:
    `discr_trinomial_perturbed`, `isMonogenic_trinomial_perturbed_iff`,
    `isEisensteinAt_trinomial_perturbed_comp_X_pow`,
    `irreducible_trinomial_perturbed_comp_X_pow_of_squarefree`,
    `isMonogenic_trinomial_perturbed_comp_X_pow_of_squarefree_of_radical_dvd`.

## Formalization Notes

In the proof of Proposition 4.4 (`main.tex` line 851), the printed text writes "with respect to a
prime divisor of `k`" (a slip for a prime divisor of `A`, witnessed by
`counterexample_prop44_eisenstein_prime_of_k`) and "`C ^ d`" (a slip for `B ^ d`); the
formalized statements here use the prime divisors of `A` and `B ^ d`.
-/

public section

namespace Papers.arxiv_2404_17351

open Polynomial
open PaperLib.Polynomial
open scoped NumberField

section TrinomialPerturbedSetup

private lemma degree_C_mul_X_add_one_pow_lt {B : ℤ} {d m : ℕ} (hmd : m < d) :
    ((C B * X + 1 : ℤ[X]) ^ m).degree < d := by
  have hle : ∀ n : ℕ, ((C B * X + 1 : ℤ[X]) ^ n).degree ≤ (n : WithBot ℕ) := by
    have hlin : (C B * X + 1 : ℤ[X]).degree ≤ (1 : WithBot ℕ) :=
      degree_add_le_of_le (degree_C_mul_X_le B) (degree_one_le.trans zero_le_one)
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc ((C B * X + 1 : ℤ[X]) ^ k * (C B * X + 1)).degree
          ≤ ((C B * X + 1 : ℤ[X]) ^ k).degree + (C B * X + 1 : ℤ[X]).degree :=
            degree_mul_le _ _
        _ ≤ (k : WithBot ℕ) + 1 := add_le_add ih hlin
        _ = ((k + 1 : ℕ) : WithBot ℕ) := by norm_cast
  exact (hle m).trans_lt (Nat.cast_lt.mpr hmd)

/-- The perturbed-binomial polynomial `X ^ d + C A * (C B * X + 1) ^ m` is monic when `m < d`. -/
theorem monic_trinomial_perturbed {A B : ℤ} {d m : ℕ} (hmd : m < d) :
    (X ^ d + C A * (C B * X + 1) ^ m).Monic :=
  monic_X_pow_add_C_mul (degree_C_mul_X_add_one_pow_lt hmd)

/-- The perturbed-binomial polynomial `X ^ d + C A * (C B * X + 1) ^ m` has `natDegree = d`
when `m < d`. -/
theorem natDegree_trinomial_perturbed {A B : ℤ} {d m : ℕ} (hmd : m < d) :
    (X ^ d + C A * (C B * X + 1) ^ m).natDegree = d :=
  natDegree_X_pow_add_C_mul (degree_C_mul_X_add_one_pow_lt hmd)

/-- Evaluating `X ^ d + C A * (C B * X + 1) ^ m` at `0` for `0 < d` gives `A`. -/
theorem eval_zero_trinomial_perturbed {A B : ℤ} {d m : ℕ} (hd : 0 < d) :
    (X ^ d + C A * (C B * X + 1) ^ m).eval 0 = A := by
  rw [coeff_zero_X_pow_add_C_mul hd]
  simp

/-- From `0 < m < d` and `Int.gcd (d : ℤ) ((m : ℤ) * B) = 1`, we have `B ≠ 0`. -/
theorem trinomialPerturbed_B_ne_zero {B : ℤ} {d m : ℕ} (hm : 0 < m) (hmd : m < d)
    (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1) : B ≠ 0 := by
  rintro rfl
  simp only [mul_zero, Int.gcd_zero_right, Int.natAbs_natCast] at hgcd
  omega

private lemma eval_map_trinomial_perturbed (A B : ℤ) (d m : ℕ) {R : Type*} [CommRing R]
    (φ : ℤ →+* R) (t : R) :
    ((X ^ d + C A * (C B * X + 1) ^ m).map φ).eval t =
      t ^ d + φ A * (φ B * t + 1) ^ m := by
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_one, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]

end TrinomialPerturbedSetup

section DiscriminantFormula

private lemma derivative_trinomial_perturbed (A B : ℤ) (d m : ℕ) :
    (X ^ d + C A * (C B * X + 1) ^ m).derivative =
      C (d : ℤ) * X ^ (d - 1) + C (A * (m : ℤ) * B) * (C B * X + 1) ^ (m - 1) := by
  rw [derivative_add, derivative_X_pow, derivative_C_mul, derivative_pow,
    derivative_add, derivative_C_mul, derivative_X, mul_one, derivative_one, add_zero]
  simp only [C_mul, C_eq_natCast]
  ring

private lemma eval_map_derivative_trinomial_perturbed (A B : ℤ) (d m : ℕ)
    {R : Type*} [CommRing R] (φ : ℤ →+* R) (t : R) :
    ((X ^ d + C A * (C B * X + 1) ^ m).derivative.map φ).eval t =
      (d : R) * t ^ (d - 1) + φ A * (m : R) * φ B * (φ B * t + 1) ^ (m - 1) := by
  rw [derivative_trinomial_perturbed A B d m]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_natCast, eval_add, eval_mul, eval_C,
    eval_pow, eval_X, eval_one, eval_natCast, map_mul, map_natCast]

private lemma prod_eval_root_eq {f : ℤ[X]} (hf : f.Monic) {L : Type*} [Field L]
    {lam : Fin f.natDegree → L} (hlam : IsRootEnumeration f lam) (t : L) :
    ∏ i : Fin f.natDegree, (t - lam i) = (f.map (Int.castRingHom L)).eval t := by
  have hfac : f.map (Int.castRingHom L) = ∏ i : Fin f.natDegree, (X - C (lam i)) := by
    have h := hlam.map_eq_C_mul_prod_X_sub_C
    rw [hf.leadingCoeff, map_one, C_1, one_mul] at h
    exact h
  rw [hfac, eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private lemma eval_neg_inv_trinomial_perturbed {A B : ℤ} {d m : ℕ} (hm : 0 < m)
    {L : Type*} [Field L] [CharZero L] (hB : B ≠ 0) :
    ((X ^ d + C A * (C B * X + 1) ^ m).map (Int.castRingHom L)).eval (-(1 : L) / (B : L)) =
      (-(1 : L) / (B : L)) ^ d := by
  have hBL : (B : L) ≠ 0 := Int.cast_ne_zero.mpr hB
  rw [eval_map_trinomial_perturbed]
  simp only [Int.coe_castRingHom]
  have hzero : (B : L) * (-(1 : L) / (B : L)) + 1 = 0 := by
    field_simp [hBL]
    ring
  rw [hzero, zero_pow hm.ne', mul_zero, add_zero]

private lemma eval_crit_trinomial_perturbed {A B : ℤ} {d m : ℕ} (hmd : m < d)
    {L : Type*} [Field L] [CharZero L] (hB : B ≠ 0) :
    (-((B : L) * ((d - m : ℕ) : L))) ^ d *
        ((X ^ d + C A * (C B * X + 1) ^ m).map (Int.castRingHom L)).eval
          (-(d : L) / ((B : L) * ((d - m : ℕ) : L))) =
      ((d : L) ^ d +
        (-1 : L) ^ (d + m) * (B : L) ^ d * (m : L) ^ m * ((d - m : ℕ) : L) ^ (d - m) *
          (A : L)) := by
  have hBL : (B : L) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hdm_ne : ((d - m : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : (B : L) * ((d - m : ℕ) : L) ≠ 0 := mul_ne_zero hBL hdm_ne
  set c : L := (B : L) * ((d - m : ℕ) : L)
  rw [eval_map_trinomial_perturbed]
  simp only [Int.coe_castRingHom]
  have hterm1 : (-c) ^ d * (-(d : L) / c) ^ d = (d : L) ^ d := by
    rw [← mul_pow]
    have hmul : (-c) * (-(d : L) / c) = (d : L) := by field_simp [hc_ne]
    rw [hmul]
  have hinner : (B : L) * (-(d : L) / c) + 1 = -(m : L) / ((d - m : ℕ) : L) := by
    dsimp [c]
    have hsub : ((d - m : ℕ) : L) = (d : L) - (m : L) := Nat.cast_sub hmd.le
    field_simp [hBL, hdm_ne]
    rw [hsub]
    ring
  have hd_split : d = m + (d - m) := (Nat.add_sub_of_le hmd.le).symm
  have hterm2 : (-c) ^ d * ((A : L) * (-(m : L) / ((d - m : ℕ) : L)) ^ m) =
      (-1 : L) ^ (d + m) * (B : L) ^ d * (m : L) ^ m * ((d - m : ℕ) : L) ^ (d - m) * (A : L) := by
    have hnegc : (-c) ^ d = (-1 : L) ^ d * (B : L) ^ d * ((d - m : ℕ) : L) ^ d := by
      rw [show -c = (-1 : L) * (B : L) * ((d - m : ℕ) : L) by dsimp [c]; ring, mul_pow, mul_pow]
    have hfrac : (-(m : L) / ((d - m : ℕ) : L)) ^ m =
        (-1 : L) ^ m * (m : L) ^ m / ((d - m : ℕ) : L) ^ m := by
      rw [div_pow, show -(m : L) = (-1 : L) * (m : L) by ring, mul_pow]
    have hpow_dm : ((d - m : ℕ) : L) ^ d =
        ((d - m : ℕ) : L) ^ m * ((d - m : ℕ) : L) ^ (d - m) := by
      conv_lhs => arg 2; rw [hd_split]
      rw [pow_add]
    rw [hnegc, hfrac, hpow_dm, pow_add]
    field_simp [pow_ne_zero m hdm_ne]
  rw [mul_add, hterm1, hinner, hterm2]

/-- Exact discriminant formula for `f(X) = X ^ d + A (B X + 1) ^ m` with `0 < m < d`:
`f.discr = (-1) ^ (d * (d - 1) / 2) * A ^ (d - 1) *`
`(d ^ d + (-1) ^ (d + m) * B ^ d * m ^ m * (d - m) ^ (d - m) * A)`. -/
theorem discr_trinomial_perturbed {A B : ℤ} {d m : ℕ} (hm : 0 < m) (hmd : m < d) :
    (X ^ d + C A * (C B * X + 1) ^ m).discr =
      (-1) ^ (d * (d - 1) / 2) * A ^ (d - 1) *
        ((d : ℤ) ^ d +
          (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A) := by
  set f : ℤ[X] := X ^ d + C A * (C B * X + 1) ^ m
  set Δ : ℤ :=
    (d : ℤ) ^ d + (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A
  have hd2 : 2 ≤ d := by omega
  by_cases hA : A = 0
  · subst hA
    have hf0 : f = X ^ d - C 0 := by simp [f]
    rw [hf0, discr_X_pow_sub_C 0 d]
    simp [zero_pow (by omega : d - 1 ≠ 0)]
  · by_cases hB : B = 0
    · subst hB
      have hfB : f = X ^ d - C (-A) := by simp [f]
      have hΔB : Δ = (d : ℤ) ^ d := by simp [Δ, zero_pow (by omega : d ≠ 0)]
      rw [hfB, discr_X_pow_sub_C (-A) d, neg_neg, hΔB]
      ring
    · have hf_mon : f.Monic := monic_trinomial_perturbed hmd
      have hf_deg : f.natDegree = d := natDegree_trinomial_perturbed hmd
      have hf_ne : f ≠ 0 := hf_mon.ne_zero
      have hder_deg : f.derivative.natDegree = d - 1 := by
        refine le_antisymm ((natDegree_derivative_le f).trans_eq (congrArg (· - 1) hf_deg))
          (le_natDegree_of_ne_zero ?_)
        rw [coeff_derivative, Nat.sub_add_cancel (by omega : 0 < d), ← hf_deg,
          hf_mon.coeff_natDegree, one_mul]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hder_ne : f.derivative ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hder_deg
        omega
      let L := (f.map (algebraMap ℤ ℚ)).SplittingField
      let π : ℤ →+* L := Int.castRingHom L
      apply RingHom.injective_int π
      have hsplits : (f.map (algebraMap ℤ L)).Splits := by
        have hmap : f.map (algebraMap ℤ L) = (f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L) := by
          rw [Polynomial.map_map]
          rfl
        rw [hmap]
        exact SplittingField.splits _
      have hdegL : (f.map (algebraMap ℤ L)).natDegree = Fintype.card (Fin f.natDegree) := by
        rw [hf_mon.natDegree_map, Fintype.card_fin]
      obtain ⟨lam, hlam⟩ := (exists_isRootEnumeration_iff_splits hdegL).mpr hsplits
      have hdiscr_res : f.discr = (-1) ^ (d * (d - 1) / 2) * f.resultant f.derivative := by
        have hres := discr_eq_neg_one_pow_mul_resultant hf_mon
        change f.discr =
          (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
            f.resultant f.derivative f.natDegree (f.natDegree - 1) at hres
        have hres_eq : f.resultant f.derivative f.natDegree (f.natDegree - 1) =
            f.resultant f.derivative := by
          change f.resultant f.derivative f.natDegree (f.natDegree - 1) =
            f.resultant f.derivative f.natDegree f.derivative.natDegree
          rw [hf_deg, hder_deg]
        rw [hres, hres_eq, show f.natDegree * (f.natDegree - 1) / 2 = d * (d - 1) / 2 by
          rw [hf_deg]]
      have hres_prod : π (f.resultant f.derivative) =
          ∏ i : Fin f.natDegree, (f.derivative.map π).eval (lam i) := by
        dsimp only [π]
        simpa [hf_mon.leadingCoeff] using resultant_eq_prod_eval_left hf_ne hder_ne hlam
      have hroot_eq : ∀ i : Fin f.natDegree,
          (lam i) ^ d = -(A : L) * ((B : L) * lam i + 1) ^ m := by
        intro i
        have hev : (f.map π).eval (lam i) = 0 := by
          have hr : lam i ∈ (f.map (algebraMap ℤ L)).roots := by
            rw [isRootEnumeration_iff.mp hlam]
            exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
          have hpi : π = algebraMap ℤ L := RingHom.ext_int _ _
          rw [hpi]
          exact (mem_roots (hf_mon.map (algebraMap ℤ L)).ne_zero).mp hr
        change ((X ^ d + C A * (C B * X + 1) ^ m).map π).eval (lam i) = 0 at hev
        rw [eval_map_trinomial_perturbed] at hev
        simp only [Int.coe_castRingHom, π] at hev
        linear_combination hev
      have hlam_der : ∀ i : Fin f.natDegree,
          lam i * (f.derivative.map π).eval (lam i) =
            -(A : L) * ((B : L) * lam i + 1) ^ (m - 1) *
              ((B : L) * ((d - m : ℕ) : L) * lam i + (d : L)) := by
        intro i
        have hder_eval : (f.derivative.map π).eval (lam i) =
            (d : L) * (lam i) ^ (d - 1) +
              (A : L) * (m : L) * (B : L) * ((B : L) * lam i + 1) ^ (m - 1) := by
          change ((X ^ d + C A * (C B * X + 1) ^ m).derivative.map π).eval (lam i) = _
          rw [eval_map_derivative_trinomial_perturbed A B d m]
          simp only [Int.coe_castRingHom, π]
        have hpow_d : lam i * ((d : L) * (lam i) ^ (d - 1)) = (d : L) * (lam i) ^ d := by
          rw [← mul_assoc, mul_comm (lam i) (d : L), mul_assoc, ← pow_succ',
            Nat.sub_add_cancel (by omega : 1 ≤ d)]
        have hpow_m : ((B : L) * lam i + 1) ^ m =
            ((B : L) * lam i + 1) ^ (m - 1) * ((B : L) * lam i + 1) := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
        have hdm_sub : ((d - m : ℕ) : L) = (d : L) - (m : L) := Nat.cast_sub hmd.le
        rw [hder_eval, mul_add, hpow_d, hroot_eq i, hpow_m, hdm_sub]
        ring
      have hcard : Fintype.card (Fin f.natDegree) = d := by rw [Fintype.card_fin, hf_deg]
      have hprod_lam : ∏ i : Fin f.natDegree, lam i = (-1 : L) ^ d * (A : L) := by
        have hev0 : (f.map π).eval 0 = (A : L) := by
          change ((X ^ d + C A * (C B * X + 1) ^ m).map π).eval 0 = (A : L)
          rw [eval_map_trinomial_perturbed]
          simp [zero_pow (by omega : d ≠ 0), π]
        have h0 : ∏ i : Fin f.natDegree, (0 - lam i) = (A : L) := by
          rw [prod_eval_root_eq hf_mon hlam 0]
          exact hev0
        have hneg : ∏ i : Fin f.natDegree, (0 - lam i) =
            (-1 : L) ^ d * ∏ i : Fin f.natDegree, lam i := by
          calc ∏ i : Fin f.natDegree, (0 - lam i)
              = ∏ i : Fin f.natDegree, (-1 : L) * lam i := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                ring
            _ = (-1 : L) ^ d * ∏ i : Fin f.natDegree, lam i := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
        rw [hneg] at h0
        calc ∏ i : Fin f.natDegree, lam i
            = (-1 : L) ^ d * ((-1 : L) ^ d * ∏ i : Fin f.natDegree, lam i) := by
              rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
          _ = (-1 : L) ^ d * (A : L) := by rw [h0]
      have hprod_B : ∏ i : Fin f.natDegree, ((B : L) * lam i + 1) = 1 := by
        have hfac : ∀ i : Fin f.natDegree,
            (B : L) * lam i + 1 = -(B : L) * ((-(1 : L) / (B : L)) - lam i) := by
          intro i
          have hBL : (B : L) ≠ 0 := Int.cast_ne_zero.mpr hB
          field_simp [hBL]
          ring
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
          prod_eval_root_eq hf_mon hlam (-(1 : L) / (B : L))]
        change (-(B : L)) ^ d *
          ((X ^ d + C A * (C B * X + 1) ^ m).map π).eval (-(1 : L) / (B : L)) = 1
        rw [eval_neg_inv_trinomial_perturbed hm hB, ← mul_pow]
        have hBL : (B : L) ≠ 0 := Int.cast_ne_zero.mpr hB
        have h1 : -(B : L) * (-(1 : L) / (B : L)) = 1 := by field_simp [hBL]
        rw [h1, one_pow]
      have hprod_crit : ∏ i : Fin f.natDegree, ((B : L) * ((d - m : ℕ) : L) * lam i + (d : L)) =
          (Δ : L) := by
        set c : L := (B : L) * ((d - m : ℕ) : L)
        have hBL : (B : L) ≠ 0 := Int.cast_ne_zero.mpr hB
        have hdm_ne : ((d - m : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc_ne : c ≠ 0 := mul_ne_zero hBL hdm_ne
        have hfac : ∀ i : Fin f.natDegree,
            c * lam i + (d : L) = (-c) * ((-(d : L) / c) - lam i) := by
          intro i
          field_simp [hc_ne]
          ring
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
          prod_eval_root_eq hf_mon hlam (-(d : L) / c)]
        have hcrit := eval_crit_trinomial_perturbed (A := A) (B := B) (L := L) hmd hB
        dsimp [f, Δ, c, π]
        push_cast
        exact hcrit
      have hmul_prod :
          (∏ i : Fin f.natDegree, lam i) *
              ∏ i : Fin f.natDegree, (f.derivative.map π).eval (lam i) =
            (-1 : L) ^ d * (A : L) ^ d * (Δ : L) := by
        rw [← Finset.prod_mul_distrib]
        simp_rw [hlam_der, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
          Finset.prod_pow, hprod_B, one_pow, mul_one, hprod_crit,
          neg_eq_neg_one_mul (A : L), mul_pow]
      rw [hprod_lam, ← hres_prod] at hmul_prod
      have hA_pow : (A : L) ^ d = (A : L) * (A : L) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      have hnz : (-1 : L) ^ d * (A : L) ≠ 0 :=
        mul_ne_zero (pow_ne_zero d (by norm_num)) (Int.cast_ne_zero.mpr hA)
      have hres_val : π (f.resultant f.derivative) = (A : L) ^ (d - 1) * (Δ : L) := by
        refine mul_left_cancel₀ hnz ?_
        calc ((-1 : L) ^ d * (A : L)) * π (f.resultant f.derivative)
            = (-1 : L) ^ d * (A : L) ^ d * (Δ : L) := hmul_prod
          _ = ((-1 : L) ^ d * (A : L)) * ((A : L) ^ (d - 1) * (Δ : L)) := by
            rw [hA_pow]
            ring
      have hdiscr_map :
          π f.discr = (-1 : L) ^ (d * (d - 1) / 2) * π (f.resultant f.derivative) := by
        rw [hdiscr_res, map_mul, map_pow, map_neg, map_one]
      have hrhs : π ((-1) ^ (d * (d - 1) / 2) * A ^ (d - 1) * Δ) =
          (-1 : L) ^ (d * (d - 1) / 2) * ((A : L) ^ (d - 1) * (Δ : L)) := by
        simp only [map_mul, map_pow, map_neg, map_one, Int.coe_castRingHom, π]
        ring
      rw [hdiscr_map, hres_val, hrhs]

end DiscriminantFormula

section KaurKumarTheorem

private lemma isCoprime_prime_crit_coeff_of_dvd_d {B : ℤ} {d m : ℕ} (hmd : m < d)
    (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1) {p : ℕ} (hp : p.Prime) (hpd : p ∣ d) :
    IsCoprime (p : ℤ)
      ((-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m)) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_mB : ¬ (p : ℤ) ∣ (m : ℤ) * B := by
    intro hpmB
    have h1 : (p : ℤ) ∣ (Int.gcd (d : ℤ) ((m : ℤ) * B) : ℤ) :=
      Int.dvd_coe_gcd (Int.natCast_dvd_natCast.mpr hpd) hpmB
    rw [hgcd] at h1
    exact hpZ.not_dvd_one h1
  have hp_not_B : ¬ (p : ℤ) ∣ B := fun h ↦ hp_not_mB (dvd_mul_of_dvd_right h _)
  have hp_not_m : ¬ p ∣ m :=
    fun h ↦ hp_not_mB (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) _)
  have hp_not_dm : ¬ p ∣ d - m := by
    intro hdm
    have hm_eq : m = d - (d - m) := (Nat.sub_sub_self hmd.le).symm
    exact hp_not_m (hm_eq ▸ Nat.dvd_sub hpd hdm)
  refine IsCoprime.mul_right ?_
    ((hpZ.coprime_iff_not_dvd.mpr (Int.natCast_dvd_natCast.not.mpr hp_not_dm)).pow_right)
  refine IsCoprime.mul_right ?_
    ((hpZ.coprime_iff_not_dvd.mpr (Int.natCast_dvd_natCast.not.mpr hp_not_m)).pow_right)
  refine IsCoprime.mul_right ?_ ((hpZ.coprime_iff_not_dvd.mpr hp_not_B).pow_right)
  exact ⟨0, (-1) ^ (d + m), by
    rw [zero_mul, zero_add, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]⟩

private lemma dvd_A_of_dvd_A_of_sq_dvd_delta {A B : ℤ} {d m : ℕ} (hm : 0 < m) (hmd : m < d)
    (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1) {p : ℕ} (hp : p.Prime)
    (hpA : (p : ℤ) ∣ A)
    (hp2Δ : (p : ℤ) ^ 2 ∣
      (d : ℤ) ^ d + (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A) :
    (p : ℤ) ^ 2 ∣ A := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dd : (p : ℤ) ∣ (d : ℤ) ^ d := by
    have h1 : (p : ℤ) ∣
        (d : ℤ) ^ d + (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A :=
      dvd_trans (dvd_pow_self _ two_ne_zero) hp2Δ
    have h2 : (p : ℤ) ∣
        (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A :=
      dvd_mul_of_dvd_right hpA _
    exact (dvd_add_left h2).mp h1
  have hp_d : p ∣ d := Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hp_dd)
  have hp2_dd : (p : ℤ) ^ 2 ∣ (d : ℤ) ^ d := by
    have hd2 : 2 ≤ d := by omega
    exact dvd_trans (pow_dvd_pow (p : ℤ) hd2)
      (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp_d) d)
  have hp2_prod : (p : ℤ) ^ 2 ∣
      ((-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m)) * A := by
    have hdiff := dvd_sub hp2Δ hp2_dd
    rwa [add_sub_cancel_left] at hdiff
  exact (isCoprime_prime_crit_coeff_of_dvd_d hmd hgcd hp hp_d).pow_left.dvd_of_dvd_mul_left
    hp2_prod

private lemma not_dvd_crit_coeff_of_dvd_delta {A B : ℤ} {d m : ℕ} (hm : 0 < m) (hmd : m < d)
    (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1) {p : ℕ} (hp : p.Prime)
    (hpA : ¬ (p : ℤ) ∣ A)
    (hpΔ : (p : ℤ) ∣
      (d : ℤ) ^ d + (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A) :
    ¬ (p : ℤ) ∣ B * ((d - m : ℕ) : ℤ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_d : ¬ p ∣ d := by
    intro hpd
    have hp_dd : (p : ℤ) ∣ (d : ℤ) ^ d := dvd_pow (Int.natCast_dvd_natCast.mpr hpd) (by omega)
    have hprod : (p : ℤ) ∣
        ((-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m)) * A :=
      (dvd_add_right hp_dd).mp hpΔ
    exact hpA ((isCoprime_prime_crit_coeff_of_dvd_d hmd hgcd hp hpd).dvd_of_dvd_mul_left hprod)
  intro hpc
  have hp_prod : (p : ℤ) ∣
      (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A := by
    rcases hpZ.dvd_or_dvd hpc with hpB | hpdm
    · have h1 : (p : ℤ) ∣ B ^ d := dvd_pow hpB (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h1 _) _) _) _
    · have h1 : (p : ℤ) ∣ ((d - m : ℕ) : ℤ) ^ (d - m) := dvd_pow hpdm (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  have hp_dd : (p : ℤ) ∣ (d : ℤ) ^ d := (dvd_add_left hp_prod).mp hpΔ
  exact hp_not_d (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hp_dd))

private lemma crit_ring_eval_identity {A B : ℤ} {d m : ℕ} (hmd : m < d)
    {R : Type*} [CommRing R] {γ : ℤ}
    (hγ : ((B * ((d - m : ℕ) : ℤ) : ℤ) : R) * (γ : R) + (d : R) = 0) :
    (((B * ((d - m : ℕ) : ℤ) : ℤ) : R) ^ d) *
        (((X ^ d + C A * (C B * X + 1) ^ m).map (Int.castRingHom R)).eval (γ : R)) =
      (-1 : R) ^ d *
        ((d : R) ^ d +
          (-1 : R) ^ (d + m) * (B : R) ^ d * (m : R) ^ m * ((d - m : ℕ) : R) ^ (d - m) *
            (A : R)) := by
  set c : R := (B : R) * ((d - m : ℕ) : R)
  have hc_cast : ((B * ((d - m : ℕ) : ℤ) : ℤ) : R) = c := by
    dsimp [c]
    push_cast
    rfl
  rw [hc_cast] at hγ ⊢
  rw [eval_map_trinomial_perturbed]
  simp only [Int.coe_castRingHom]
  have h1 : c * (γ : R) = -(d : R) := by linear_combination hγ
  have h2 : c * ((B : R) * (γ : R) + 1) = -(B : R) * (m : R) := by
    have hsub : ((d - m : ℕ) : R) = (d : R) - (m : R) := Nat.cast_sub hmd.le
    calc c * ((B : R) * (γ : R) + 1)
        = (B : R) * (c * (γ : R) + ((d - m : ℕ) : R)) := by dsimp [c]; ring
      _ = (B : R) * (-(d : R) + ((d : R) - (m : R))) := by rw [h1, hsub]
      _ = -(B : R) * (m : R) := by ring
  have hd_split : d = (d - m) + m := (Nat.sub_add_cancel hmd.le).symm
  have hpow_split : c ^ d = c ^ (d - m) * c ^ m := by
    conv_lhs => rw [hd_split, pow_add]
  have hB_pow : (B : R) ^ (d - m) * (B : R) ^ m = (B : R) ^ d := by
    rw [← pow_add, ← hd_split]
  have hsign : (-1 : R) ^ d * (-1 : R) ^ (d + m) = (-1 : R) ^ m := by
    rw [← pow_add, show d + (d + m) = 2 * d + m by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul]
  have hpow1 : c ^ d * (γ : R) ^ d = (c * (γ : R)) ^ d := (mul_pow _ _ d).symm
  have hpow2 : c ^ d * ((A : R) * ((B : R) * (γ : R) + 1) ^ m) =
      (A : R) * c ^ (d - m) * (c * ((B : R) * (γ : R) + 1)) ^ m := by
    rw [hpow_split, mul_pow c ((B : R) * (γ : R) + 1) m]
    ring
  have hterm1 : (-(d : R)) ^ d = (-1 : R) ^ d * (d : R) ^ d := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hterm2 : (A : R) * c ^ (d - m) * (-(B : R) * (m : R)) ^ m =
      (-1 : R) ^ d *
        ((-1 : R) ^ (d + m) * (B : R) ^ d * (m : R) ^ m * ((d - m : ℕ) : R) ^ (d - m) *
          (A : R)) := by
    have hc_pow : c ^ (d - m) = (B : R) ^ (d - m) * ((d - m : ℕ) : R) ^ (d - m) := mul_pow _ _ _
    have hm_pow : (-(B : R) * (m : R)) ^ m = (-1 : R) ^ m * (B : R) ^ m * (m : R) ^ m := by
      rw [show -(B : R) * (m : R) = (-1 : R) * (B : R) * (m : R) by ring, mul_pow, mul_pow]
    calc (A : R) * c ^ (d - m) * (-(B : R) * (m : R)) ^ m
        = (-1 : R) ^ m * ((B : R) ^ (d - m) * (B : R) ^ m) * (m : R) ^ m *
            ((d - m : ℕ) : R) ^ (d - m) * (A : R) := by
          rw [hc_pow, hm_pow]
          ring
      _ = (-1 : R) ^ d *
            ((-1 : R) ^ (d + m) * (B : R) ^ d * (m : R) ^ m * ((d - m : ℕ) : R) ^ (d - m) *
              (A : R)) := by
          rw [hB_pow, ← hsign]
          ring
  rw [mul_add, hpow1, hpow2, h1, h2, hterm1, hterm2, mul_add]

private lemma crit_ring_deriv_identity {A B : ℤ} {d m : ℕ} (hm : 0 < m) (hmd : m < d)
    {R : Type*} [CommRing R] {γ : ℤ}
    (hγ : ((B * ((d - m : ℕ) : ℤ) : ℤ) : R) * (γ : R) + (d : R) = 0) :
    (((B * ((d - m : ℕ) : ℤ) : ℤ) : R) ^ (d - 1)) *
        (((X ^ d + C A * (C B * X + 1) ^ m).derivative.map (Int.castRingHom R)).eval (γ : R)) =
      (-1 : R) ^ (d - 1) *
        ((d : R) ^ d +
          (-1 : R) ^ (d + m) * (B : R) ^ d * (m : R) ^ m * ((d - m : ℕ) : R) ^ (d - m) *
            (A : R)) := by
  set c : R := (B : R) * ((d - m : ℕ) : R)
  have hc_cast : ((B * ((d - m : ℕ) : ℤ) : ℤ) : R) = c := by
    dsimp [c]
    push_cast
    rfl
  rw [hc_cast] at hγ ⊢
  rw [eval_map_derivative_trinomial_perturbed A B d m]
  simp only [Int.coe_castRingHom]
  have h1 : c * (γ : R) = -(d : R) := by linear_combination hγ
  have h2 : c * ((B : R) * (γ : R) + 1) = -(B : R) * (m : R) := by
    have hsub : ((d - m : ℕ) : R) = (d : R) - (m : R) := Nat.cast_sub hmd.le
    calc c * ((B : R) * (γ : R) + 1)
        = (B : R) * (c * (γ : R) + ((d - m : ℕ) : R)) := by dsimp [c]; ring
      _ = (B : R) * (-(d : R) + ((d : R) - (m : R))) := by rw [h1, hsub]
      _ = -(B : R) * (m : R) := by ring
  have hd1_split : d - 1 = (d - m) + (m - 1) := by omega
  have hpow_split : c ^ (d - 1) = c ^ (d - m) * c ^ (m - 1) := by
    conv_lhs => rw [hd1_split, pow_add]
  have hB_pow : (B : R) * (B : R) ^ (d - m) * (B : R) ^ (m - 1) = (B : R) ^ d := by
    have hBexp : d - m + 1 + (m - 1) = d := by omega
    rw [← pow_succ', ← pow_add, hBexp]
  have hm_pow : (m : R) * (m : R) ^ (m - 1) = (m : R) ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hd_pow : (d : R) * (d : R) ^ (d - 1) = (d : R) ^ d := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hsign : (-1 : R) ^ (d - 1) * (-1 : R) ^ (d + m) = (-1 : R) ^ (m - 1) := by
    have hexp : (d - 1) + (d + m) = 2 * d + (m - 1) := by omega
    rw [← pow_add, hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hpow1 :
      c ^ (d - 1) * ((d : R) * (γ : R) ^ (d - 1)) = (d : R) * (c * (γ : R)) ^ (d - 1) := by
    rw [mul_pow]
    ring
  have hpow2 : c ^ (d - 1) * ((A : R) * (m : R) * (B : R) * ((B : R) * (γ : R) + 1) ^ (m - 1)) =
      (A : R) * (m : R) * (B : R) * c ^ (d - m) * (c * ((B : R) * (γ : R) + 1)) ^ (m - 1) := by
    rw [hpow_split, mul_pow c ((B : R) * (γ : R) + 1) (m - 1)]
    ring
  have hterm1 : (d : R) * (-(d : R)) ^ (d - 1) = (-1 : R) ^ (d - 1) * (d : R) ^ d := by
    rw [neg_eq_neg_one_mul, mul_pow, ← hd_pow]
    ring
  have hterm2 : (A : R) * (m : R) * (B : R) * c ^ (d - m) * (-(B : R) * (m : R)) ^ (m - 1) =
      (-1 : R) ^ (d - 1) *
        ((-1 : R) ^ (d + m) * (B : R) ^ d * (m : R) ^ m * ((d - m : ℕ) : R) ^ (d - m) *
          (A : R)) := by
    have hc_pow : c ^ (d - m) = (B : R) ^ (d - m) * ((d - m : ℕ) : R) ^ (d - m) := mul_pow _ _ _
    have hm_sub : (-(B : R) * (m : R)) ^ (m - 1) =
        (-1 : R) ^ (m - 1) * (B : R) ^ (m - 1) * (m : R) ^ (m - 1) := by
      rw [show -(B : R) * (m : R) = (-1 : R) * (B : R) * (m : R) by ring, mul_pow, mul_pow]
    calc (A : R) * (m : R) * (B : R) * c ^ (d - m) * (-(B : R) * (m : R)) ^ (m - 1)
        = (-1 : R) ^ (m - 1) * ((B : R) * (B : R) ^ (d - m) * (B : R) ^ (m - 1)) *
            ((m : R) * (m : R) ^ (m - 1)) * ((d - m : ℕ) : R) ^ (d - m) * (A : R) := by
          rw [hc_pow, hm_sub]
          ring
      _ = (-1 : R) ^ (d - 1) *
            ((-1 : R) ^ (d + m) * (B : R) ^ d * (m : R) ^ m * ((d - m : ℕ) : R) ^ (d - m) *
              (A : R)) := by
          rw [hB_pow, hm_pow, ← hsign]
          ring
  rw [mul_add, hpow1, hpow2, h1, h2, hterm1, hterm2, mul_add]

private lemma X_sub_C_sq_dvd_of_eval_eq_zero {R : Type*} [CommRing R] {P : R[X]} {a : R}
    (ha : P.eval a = 0) (hda : P.derivative.eval a = 0) : (X - C a) ^ 2 ∣ P := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr ha
  have hder : P.derivative = Q + (X - C a) * Q.derivative := by
    rw [hQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hQ0 : Q.eval a = 0 := by
    have h1 := congrArg (eval a) hder
    simp only [hda, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      add_zero] at h1
    exact h1.symm
  obtain ⟨S, hS⟩ := dvd_iff_isRoot.mpr hQ0
  exact ⟨S, by rw [hQ, hS, pow_two, mul_assoc]⟩

/-- Prime-divisor criterion for the index of `f(X) = X ^ d + A (B X + 1) ^ m` (`0 < m < d`,
`gcd(d, m B) = 1`): `p ∣ intIndex f ↔ p ^ 2 ∣ A ∨ p ^ 2 ∣ Δ`. -/
theorem dvd_intIndex_trinomial_perturbed_iff {A B : ℤ} {d m : ℕ} (hm : 0 < m) (hmd : m < d)
    (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1)
    (hirr : Irreducible ((X ^ d + C A * (C B * X + 1) ^ m).map (algebraMap ℤ ℚ)))
    {p : ℕ} (hp : p.Prime) :
    p ∣ intIndex (monic_trinomial_perturbed hmd) hirr ↔
      (p : ℤ) ^ 2 ∣ A ∨
        (p : ℤ) ^ 2 ∣
          ((d : ℤ) ^ d +
            (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A) := by
  set f : ℤ[X] := X ^ d + C A * (C B * X + 1) ^ m
  set Δ : ℤ :=
    (d : ℤ) ^ d + (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A
  have hf_mon : f.Monic := monic_trinomial_perturbed hmd
  have hf_deg : f.natDegree = d := natDegree_trinomial_perturbed hmd
  have hd2 : 2 ≤ d := by omega
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  constructor
  · intro hpidx
    by_cases hpA : (p : ℤ) ∣ A
    · left
      by_contra hp2A
      refine not_dvd_intIndex_of_eisenstein hf_mon hirr ?_ ?_ hpidx
      · intro i hi
        rw [hf_deg] at hi
        change (p : ℤ) ∣ (X ^ d + C A * (C B * X + 1) ^ m).coeff i
        rw [coeff_add, coeff_X_pow,
          (Ne.ite_eq_right_iff (by norm_num : (1 : ℤ) ≠ 0)).mpr hi.ne, zero_add, coeff_C_mul]
        exact dvd_mul_of_dvd_left hpA _
      · rwa [coeff_zero_eq_eval_zero, eval_zero_trinomial_perturbed (by omega : 0 < d)]
    · right
      have hp2_discr : (p : ℤ) ^ 2 ∣ f.discr := by
        rw [discr_eq_intIndex_sq_mul_discr hf_mon hirr]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpidx) 2) _
      rw [discr_trinomial_perturbed hm hmd] at hp2_discr
      have hcopA : IsCoprime ((p : ℤ) ^ 2) (A ^ (d - 1)) :=
        (hpZ.coprime_iff_not_dvd.mpr hpA).pow_left.pow_right
      have hunit : IsUnit ((-1 : ℤ) ^ (d * (d - 1) / 2)) := (IsUnit.neg isUnit_one).pow _
      rw [mul_assoc] at hp2_discr
      exact hcopA.dvd_of_dvd_mul_left (hunit.dvd_mul_left.mp hp2_discr)
  · intro hsq
    have hcase_A : (p : ℤ) ^ 2 ∣ A → p ∣ intIndex hf_mon hirr := by
      intro hp2A
      have hpA : (p : ℤ) ∣ A := dvd_trans (dvd_pow_self _ two_ne_zero) hp2A
      refine (dvd_intIndex_iff_exists_mem_span_sq hf_mon hirr hp).mpr
        ⟨X, monic_X, by rw [Polynomial.map_X]; exact irreducible_X, ?_⟩
      rw [Ideal.mem_span_int_prime_monic_sq_iff monic_X]
      constructor
      · have hmodX : f %ₘ X = C A := by
          conv_lhs => rhs; rw [show (X : ℤ[X]) = X - C 0 by simp]
          rw [modByMonic_X_sub_C_eq_C_eval, eval_zero_trinomial_perturbed (by omega : 0 < d)]
        obtain ⟨q, hq⟩ := hp2A
        rw [hmodX]
        refine ⟨C q, ?_⟩
        rw [hq, map_mul, ← C_eq_natCast, C_pow]
      · have hA0 : π A = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr hpA
        have hf_bar : f.map π = X ^ d := by
          simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_mul, Polynomial.map_C, hA0, C_0, zero_mul, add_zero]
        rw [Polynomial.map_X, hf_bar]
        exact pow_dvd_pow X hd2
    rcases hsq with hp2A | hp2Δ
    · exact hcase_A hp2A
    · by_cases hpA : (p : ℤ) ∣ A
      · exact hcase_A (dvd_A_of_dvd_A_of_sq_dvd_delta hm hmd hgcd hp hpA hp2Δ)
      · have hpΔ : (p : ℤ) ∣ Δ := dvd_trans (dvd_pow_self _ two_ne_zero) hp2Δ
        have hpc : ¬ (p : ℤ) ∣ B * ((d - m : ℕ) : ℤ) :=
          not_dvd_crit_coeff_of_dvd_delta hm hmd hgcd hp hpA hpΔ
        set c : ℤ := B * ((d - m : ℕ) : ℤ)
        have hcop_cp2 : IsCoprime c ((p : ℤ) ^ 2) :=
          (hpZ.coprime_iff_not_dvd.mpr hpc).symm.pow_right
        obtain ⟨u, v, huv⟩ := hcop_cp2
        set γ : ℤ := -(d : ℤ) * u
        have hcong : (p : ℤ) ^ 2 ∣ c * γ + (d : ℤ) := by
          refine ⟨(d : ℤ) * v, ?_⟩
          linear_combination -(d : ℤ) * huv
        have hγ_p2 :
            ((B * ((d - m : ℕ) : ℤ) : ℤ) : ZMod (p ^ 2)) * (γ : ZMod (p ^ 2)) +
              (d : ZMod (p ^ 2)) = 0 := by
          have hz : ((c * γ + (d : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr
              (by simpa [Nat.cast_pow] using hcong)
          simpa [c] using hz
        have hγ_p :
            ((B * ((d - m : ℕ) : ℤ) : ℤ) : ZMod p) * (γ : ZMod p) + (d : ZMod p) = 0 := by
          have hp_cong : (p : ℤ) ∣ c * γ + (d : ℤ) :=
            dvd_trans (dvd_pow_self _ two_ne_zero) hcong
          have hz : ((c * γ + (d : ℤ) : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_cong
          simpa [c] using hz
        have hf_eval_z : f.eval γ = γ ^ d + A * (B * γ + 1) ^ m := by
          dsimp [f]
          simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
        have hp2_eval : (p : ℤ) ^ 2 ∣ f.eval γ := by
          have hΔ_p2 : (Δ : ZMod (p ^ 2)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd Δ (p ^ 2)).mpr (by simpa [Nat.cast_pow] using hp2Δ)
          have hid := crit_ring_eval_identity (A := A) (B := B) hmd (R := ZMod (p ^ 2)) hγ_p2
          have hf_eval :
              ((X ^ d + C A * (C B * X + 1) ^ m).map (Int.castRingHom (ZMod (p ^ 2)))).eval
                  (γ : ZMod (p ^ 2)) = ((f.eval γ : ℤ) : ZMod (p ^ 2)) := by
            rw [eval_map_trinomial_perturbed, hf_eval_z]
            simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_pow, Int.cast_mul,
              Int.cast_one]
          rw [hf_eval] at hid
          have hΔ_eq : ((d : ZMod (p ^ 2)) ^ d +
              (-1 : ZMod (p ^ 2)) ^ (d + m) * (B : ZMod (p ^ 2)) ^ d * (m : ZMod (p ^ 2)) ^ m *
                ((d - m : ℕ) : ZMod (p ^ 2)) ^ (d - m) * (A : ZMod (p ^ 2))) =
              (Δ : ZMod (p ^ 2)) := by
            simp [Δ]
          rw [hΔ_eq, hΔ_p2, mul_zero] at hid
          have hdiv_prod : (p : ℤ) ^ 2 ∣ c ^ d * f.eval γ := by
            have hz : ((c ^ d * f.eval γ : ℤ) : ZMod (p ^ 2)) = 0 := by
              simpa [c] using hid
            simpa [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hz
          have hcop_cd : IsCoprime ((p : ℤ) ^ 2) (c ^ d) :=
            (hpZ.coprime_iff_not_dvd.mpr hpc).pow_left.pow_right
          exact hcop_cd.dvd_of_dvd_mul_left hdiv_prod
        have hp_eval : (f.map π).eval (γ : ZMod p) = 0 := by
          have hp1 : (p : ℤ) ∣ f.eval γ := dvd_trans (dvd_pow_self _ two_ne_zero) hp2_eval
          have hz : ((f.eval γ : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp1
          have hf_eval : (f.map π).eval (γ : ZMod p) = ((f.eval γ : ℤ) : ZMod p) := by
            change ((X ^ d + C A * (C B * X + 1) ^ m).map π).eval (γ : ZMod p) = _
            rw [eval_map_trinomial_perturbed, hf_eval_z]
            simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_pow, Int.cast_mul,
              Int.cast_one, π]
          rw [hf_eval, hz]
        have hp_deriv : (f.map π).derivative.eval (γ : ZMod p) = 0 := by
          have hΔ_p : (Δ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mpr hpΔ
          have hid := crit_ring_deriv_identity (A := A) (B := B) hm hmd (R := ZMod p) hγ_p
          have hΔ_eq : ((d : ZMod p) ^ d +
              (-1 : ZMod p) ^ (d + m) * (B : ZMod p) ^ d * (m : ZMod p) ^ m *
                ((d - m : ℕ) : ZMod p) ^ (d - m) * (A : ZMod p)) = (Δ : ZMod p) := by
            simp [Δ]
          rw [hΔ_eq, hΔ_p, mul_zero, ← derivative_map] at hid
          have hc_ne : (c : ZMod p) ≠ 0 := by
            intro h0
            exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
          exact mul_eq_zero.mp hid |>.resolve_left
            (pow_ne_zero (d - 1) (by simpa [c] using hc_ne))
        refine (dvd_intIndex_iff_exists_mem_span_sq hf_mon hirr hp).mpr
          ⟨X - C γ, monic_X_sub_C γ, ?_, ?_⟩
        · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          exact irreducible_X_sub_C _
        · rw [Ideal.mem_span_int_prime_monic_sq_iff (monic_X_sub_C γ)]
          constructor
          · rw [modByMonic_X_sub_C_eq_C_eval]
            obtain ⟨q, hq⟩ := hp2_eval
            refine ⟨C q, ?_⟩
            rw [hq, map_mul, ← C_eq_natCast, C_pow]
          · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            exact X_sub_C_sq_dvd_of_eval_eq_zero hp_eval hp_deriv

/-- Let `A, B : ℤ`, `0 < m < d`, and `gcd(d, m B) = 1`. If `f(X) = X ^ d + A (B X + 1) ^ m` is
irreducible over `ℚ`, then `f` is monogenic if and only if both `A` and
`d ^ d + (-1) ^ (d + m) B ^ d m ^ m (d - m) ^ (d - m) A` are squarefree. -/
theorem isMonogenic_trinomial_perturbed_iff {A B : ℤ} {d m : ℕ} (hm : 0 < m) (hmd : m < d)
    (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1)
    (hirr : Irreducible ((X ^ d + C A * (C B * X + 1) ^ m).map (algebraMap ℤ ℚ))) :
    IsMonogenic (X ^ d + C A * (C B * X + 1) ^ m) ↔
      Squarefree A ∧
        Squarefree
          ((d : ℤ) ^ d +
            (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A) := by
  set f : ℤ[X] := X ^ d + C A * (C B * X + 1) ^ m
  set Δ : ℤ :=
    (d : ℤ) ^ d + (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A
  have hf_mon : f.Monic := monic_trinomial_perturbed hmd
  have hA_ne : A ≠ 0 := by
    have hirr1 : Irreducible ((f.comp (X ^ 1)).map (algebraMap ℤ ℚ)) := by simpa using hirr
    exact ne_zero_of_irreducible_X_pow_add_C_mul_comp (by omega : 1 < d) zero_lt_one hirr1
  have hdiscr_ne : f.discr ≠ 0 :=
    (hf_mon.discr_ne_zero_iff_separable_map ℚ).mpr hirr.separable
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    dsimp [Δ] at h0
    rw [discr_trinomial_perturbed hm hmd, h0, mul_zero] at hdiscr_ne
    exact hdiscr_ne rfl
  rw [isMonogenic_iff_index_eq_one hf_mon hirr, int_squarefree_iff_forall_prime hA_ne,
    int_squarefree_iff_forall_prime hΔ_ne]
  constructor
  · intro hidx1
    refine ⟨fun p hp hp2A ↦ ?_, fun p hp hp2Δ ↦ ?_⟩
    · have hdvd := (dvd_intIndex_trinomial_perturbed_iff hm hmd hgcd hirr hp).mpr (Or.inl hp2A)
      rw [hidx1] at hdvd
      exact hp.not_dvd_one hdvd
    · have hdvd := (dvd_intIndex_trinomial_perturbed_iff hm hmd hgcd hirr hp).mpr (Or.inr hp2Δ)
      rw [hidx1] at hdvd
      exact hp.not_dvd_one hdvd
  · rintro ⟨hsqA, hsqΔ⟩
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    rcases (dvd_intIndex_trinomial_perturbed_iff hm hmd hgcd hirr hp).mp hpdvd with hp2A | hp2Δ
    · exact hsqA p hp hp2A
    · exact hsqΔ p hp hp2Δ

end KaurKumarTheorem

section PropositionFourFourAndFamily

private lemma h_perturbed_eval_zero (B : ℤ) (m : ℕ) :
    (((C B * X + 1 : ℤ[X]) ^ m).eval 0).natAbs = 1 := by
  simp

/-- Let `A, B : ℤ`, `0 < m < d`, `gcd(d, m B) = 1`, `f(X) = X ^ d + A (B X + 1) ^ m`, and
`0 < k` such that `f(X ^ k)` is irreducible over `ℚ`. Then `f(X ^ k)` is monogenic if and
only if:
1. both `A` and `d ^ d + (-1) ^ (d + m) B ^ d m ^ m (d - m) ^ (d - m) A` are squarefree; and
2. `\frac{1}{p} ((-A (B X + 1) ^ m) ^ p + A (B X ^ p + 1) ^ m)` is coprime to `f(X)` modulo
   `p` for every prime `p ∣ k`. -/
theorem isMonogenic_trinomial_perturbed_comp_X_pow_iff {A B : ℤ} {d m : ℕ} (hm : 0 < m)
    (hmd : m < d) (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1) {k : ℕ} (hk : 0 < k)
    (hirr :
      Irreducible
        (((X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)).map (algebraMap ℤ ℚ))) :
    IsMonogenic ((X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)) ↔
      (Squarefree A ∧
        Squarefree
          ((d : ℤ) ^ d +
            (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A)) ∧
        ∀ p : ℕ, p.Prime → p ∣ k →
          IsCoprime
            ((intDiv p ((-C A * (C B * X + 1) ^ m) ^ p + C A * (C B * X ^ p + 1) ^ m)).map
              (Int.castRingHom (ZMod p)))
            ((X ^ d + C A * (C B * X + 1) ^ m).map (Int.castRingHom (ZMod p))) := by
  have hirr_f : Irreducible ((X ^ d + C A * (C B * X + 1) ^ m).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_comp_X_pow hirr
  rw [isMonogenic_comp_X_pow_perturbed_monomial_iff (by omega : 1 < d)
    (h_perturbed_eval_zero B m) (degree_C_mul_X_add_one_pow_lt hmd) hk hirr,
    isMonogenic_trinomial_perturbed_iff hm hmd hgcd hirr_f]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ forall_congr' fun _ ↦ ?_
  have hcomp_eq :
      C A * ((C B * X + 1) ^ m).comp (X ^ p) + (-C A * (C B * X + 1) ^ m) ^ p =
        (-C A * (C B * X + 1) ^ m) ^ p + C A * (C B * X ^ p + 1) ^ m := by
    simp only [pow_comp, add_comp, mul_comp, C_comp, X_comp, one_comp]
    ring
  rw [hcomp_eq]

/-- When `rad(k) ∣ rad(A)` in `ℤ`, `0 < m < d`, `gcd(d, m B) = 1`, `0 < k`, and
`f(X ^ k)` is irreducible over `ℚ` for `f(X) = X ^ d + A (B X + 1) ^ m`, `f(X ^ k)` is
monogenic if and only if both `A` and
`d ^ d + (-1) ^ (d + m) * B ^ d * m ^ m * (d - m) ^ (d - m) * A` are squarefree. -/
theorem isMonogenic_trinomial_perturbed_comp_X_pow_of_radical_dvd {A B : ℤ} {d m : ℕ}
    (hm : 0 < m) (hmd : m < d) (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1) {k : ℕ} (hk : 0 < k)
    (hirr :
      Irreducible
        (((X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)).map (algebraMap ℤ ℚ)))
    (hrad : UniqueFactorizationMonoid.radical (k : ℤ) ∣ UniqueFactorizationMonoid.radical A) :
    IsMonogenic ((X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)) ↔
      Squarefree A ∧
        Squarefree
          ((d : ℤ) ^ d +
            (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A) := by
  have hirr_f : Irreducible ((X ^ d + C A * (C B * X + 1) ^ m).map (algebraMap ℤ ℚ)) :=
    irreducible_map_rat_of_comp_X_pow hirr
  rw [← isMonogenic_iff_isMonogenic_comp_X_pow_of_radical_dvd (by omega : 1 < d)
    (h_perturbed_eval_zero B m) (degree_C_mul_X_add_one_pow_lt hmd) hk hirr hrad,
    isMonogenic_trinomial_perturbed_iff hm hmd hgcd hirr_f]

/-- If `m < d`, `0 < k`, and `p` is a prime dividing `A` with `p ^ 2 ∤ A`, then `f(X ^ k)` is
`p`-Eisenstein for `f(X) = X ^ d + A (B X + 1) ^ m`. -/
theorem isEisensteinAt_trinomial_perturbed_comp_X_pow {A B : ℤ} {d m k p : ℕ} (hmd : m < d)
    (hk : 0 < k) (hp : p.Prime) (hpA : (p : ℤ) ∣ A) (hp2A : ¬ (p : ℤ) ^ 2 ∣ A) :
    ((X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  set g : ℤ[X] := (X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)
  have hg_mon : g.Monic := monic_comp_X_pow (monic_trinomial_perturbed hmd) hk
  have hg_deg : g.natDegree = d * k := by
    rw [natDegree_comp_X_pow, natDegree_trinomial_perturbed hmd]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP_ne_top : Ideal.span {(p : ℤ)} ≠ ⊤ :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr hpZ |>.ne_top
  refine hg_mon.isEisensteinAt_of_mem_of_notMem hP_ne_top ?_ ?_
  · intro i hi
    rw [hg_deg] at hi
    rw [Ideal.mem_span_singleton]
    have hg_split : g = X ^ (d * k) + C A * ((C B * X + 1) ^ m).comp (X ^ k) := by
      simp only [g, add_comp, pow_comp, X_comp, mul_comp, C_comp, ← pow_mul, mul_comm d k]
    rw [hg_split, coeff_add, coeff_X_pow,
      (Ne.ite_eq_right_iff (by norm_num : (1 : ℤ) ≠ 0)).mpr hi.ne, zero_add, coeff_C_mul]
    exact dvd_mul_of_dvd_left hpA _
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_zero_eq_eval_zero,
      eval_zero_comp_X_pow _ hk, eval_zero_trinomial_perturbed (by omega : 0 < d)]
    exact hp2A

/-- Infinite-family irreducibility: if `A ≠ ±1` is squarefree, `m < d`, and `0 < k`, then
`(X ^ d + A (B X + 1) ^ m)(X ^ k)` is `p`-Eisenstein at any prime divisor `p ∣ A`, and hence
irreducible over `ℚ`. -/
theorem irreducible_trinomial_perturbed_comp_X_pow_of_squarefree {A B : ℤ} {d m k : ℕ}
    (hmd : m < d) (hk : 0 < k) (hsqA : Squarefree A) (hA1 : A ≠ 1) (hAm1 : A ≠ -1) :
    Irreducible (((X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)).map (algebraMap ℤ ℚ)) := by
  have hA_ne : A ≠ 0 := hsqA.ne_zero
  have h_abs_ne1 : A.natAbs ≠ 1 := by
    intro h1
    rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl
    · exact hA1 rfl
    · exact hAm1 rfl
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h_abs_ne1
  have hpA : (p : ℤ) ∣ A := Int.natCast_dvd.mpr hpdvd
  have hp2A : ¬ (p : ℤ) ^ 2 ∣ A := (int_squarefree_iff_forall_prime hA_ne).mp hsqA p hp
  have heis := isEisensteinAt_trinomial_perturbed_comp_X_pow (B := B) hmd hk hp hpA hp2A
  set g : ℤ[X] := (X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)
  have hg_mon : g.Monic := monic_comp_X_pow (monic_trinomial_perturbed hmd) hk
  have hg_deg : 0 < g.natDegree := by
    rw [natDegree_comp_X_pow, natDegree_trinomial_perturbed hmd]
    exact Nat.mul_pos (by omega) hk
  exact irreducible_map_rat_of_eisenstein hg_mon hp hg_deg
    (fun i hi ↦ Ideal.mem_span_singleton.mp (heis.mem hi))
    (fun h2 ↦ heis.notMem (by rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]))

/-- Infinite-family monogenicity for squarefree `A ≠ ±1` and `rad(k) ∣ rad(A)` in `ℤ`. -/
theorem isMonogenic_trinomial_perturbed_comp_X_pow_of_squarefree_of_radical_dvd
    {A B : ℤ} {d m : ℕ} (hm : 0 < m) (hmd : m < d)
    (hgcd : Int.gcd (d : ℤ) ((m : ℤ) * B) = 1) {k : ℕ} (hk : 0 < k)
    (hsqA : Squarefree A) (hA1 : A ≠ 1) (hAm1 : A ≠ -1)
    (hrad : UniqueFactorizationMonoid.radical (k : ℤ) ∣ UniqueFactorizationMonoid.radical A) :
    IsMonogenic ((X ^ d + C A * (C B * X + 1) ^ m).comp (X ^ k)) ↔
      Squarefree
        ((d : ℤ) ^ d +
          (-1) ^ (d + m) * B ^ d * (m : ℤ) ^ m * ((d - m : ℕ) : ℤ) ^ (d - m) * A) := by
  have hirr := irreducible_trinomial_perturbed_comp_X_pow_of_squarefree (B := B) hmd hk hsqA
    hA1 hAm1
  rw [isMonogenic_trinomial_perturbed_comp_X_pow_of_radical_dvd hm hmd hgcd hk hirr hrad]
  exact and_iff_right hsqA

/-- Concrete infinite-family non-vacuity witness: for every `u : ℕ`,
`(X ^ 3 + 2 (X + 1) ^ 2)(X ^ (2 ^ u))` is monogenic. -/
theorem isMonogenic_X_cube_add_two_mul_X_add_one_sq_comp_two_pow (u : ℕ) :
    IsMonogenic ((X ^ 3 + C (2 : ℤ) * (C (1 : ℤ) * X + 1) ^ 2).comp (X ^ (2 ^ u))) := by
  have hm : (0 : ℕ) < 2 := by decide
  have hmd : (2 : ℕ) < 3 := by decide
  have hgcd : Int.gcd ((3 : ℕ) : ℤ) (((2 : ℕ) : ℤ) * 1) = 1 := by decide
  have hsq2 : Squarefree (2 : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree
  have hrad : UniqueFactorizationMonoid.radical (((2 ^ u : ℕ) : ℤ)) ∣
      UniqueFactorizationMonoid.radical (2 : ℤ) := by
    have hdvd_pow : ((2 ^ u : ℕ) : ℤ) ∣ (2 : ℤ) ^ u := by norm_num
    have hrad1 : UniqueFactorizationMonoid.radical (((2 ^ u : ℕ) : ℤ)) ∣ (2 : ℤ) :=
      (UniqueFactorizationMonoid.exists_dvd_pow_iff_radical_dvd
        (Int.natCast_ne_zero.mpr (pow_ne_zero u two_ne_zero))).mp ⟨u, hdvd_pow⟩
    exact hrad1.trans ((dvd_radical_iff_dvd_of_prime Nat.prime_two (by norm_num)).mpr dvd_rfl)
  rw [isMonogenic_trinomial_perturbed_comp_X_pow_of_squarefree_of_radical_dvd hm hmd hgcd
    (pow_pos (by decide : 0 < 2) u) hsq2 (by norm_num) (by norm_num) hrad]
  have hΔ : ((3 : ℕ) : ℤ) ^ 3 +
      (-1) ^ (3 + 2) * (1 : ℤ) ^ 3 * ((2 : ℕ) : ℤ) ^ 2 * ((3 - 2 : ℕ) : ℤ) ^ (3 - 2) * 2 =
      (19 : ℤ) := by
    norm_num
  rw [hΔ]
  exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 19)).squarefree

/-- Counterexample to the proof slip in `main.tex` line 851: for
`f(X) = X ^ 3 + 2 (X + 1) ^ 2` and `k = 3`, `A = 2 ≠ ±1` is squarefree and `f(X ^ 3)` is
`2`-Eisenstein, yet `f(X ^ 3)` is not `p`-Eisenstein for any prime divisor `p ∣ 3`. -/
theorem counterexample_prop44_eisenstein_prime_of_k :
    ((X ^ 3 + C (2 : ℤ) * (C (1 : ℤ) * X + 1) ^ 2).comp (X ^ 3)).IsEisensteinAt
        (Ideal.span {(2 : ℤ)}) ∧
      ∀ p : ℕ, p.Prime → p ∣ 3 →
        ¬ ((X ^ 3 + C (2 : ℤ) * (C (1 : ℤ) * X + 1) ^ 2).comp (X ^ 3)).IsEisensteinAt
            (Ideal.span {(p : ℤ)}) := by
  refine ⟨isEisensteinAt_trinomial_perturbed_comp_X_pow (by decide : 2 < 3) (by decide : 0 < 3)
    Nat.prime_two dvd_rfl (by decide), fun p hp hp3 heis ↦ ?_⟩
  have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
  subst hp_eq
  have hdeg :
      0 < ((X ^ 3 + C (2 : ℤ) * (C (1 : ℤ) * X + 1) ^ 2).comp (X ^ 3)).natDegree := by
    rw [natDegree_comp_X_pow, natDegree_trinomial_perturbed (by decide : 2 < 3)]
    decide
  have hmem := heis.mem hdeg
  rw [Ideal.mem_span_singleton, coeff_zero_eq_eval_zero,
    eval_zero_comp_X_pow _ (by decide : 0 < 3),
    eval_zero_trinomial_perturbed (by decide : 0 < 3)] at hmem
  exact (by decide : ¬ (3 : ℤ) ∣ 2) hmem

end PropositionFourFourAndFamily

end Papers.arxiv_2404_17351

end
