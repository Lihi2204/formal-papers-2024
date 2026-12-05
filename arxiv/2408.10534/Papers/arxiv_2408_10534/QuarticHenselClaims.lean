module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "The Proportion of
   Irreducible p-adic Polynomials", arXiv:2408.10534, https://arxiv.org/abs/2408.10534. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2408_10534.HaarMeasure
public import Papers.arxiv_2408_10534.HenselBridges

import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Quartic Hensel Reducibility Claims, Modular Uniqueness, and Square Residue Counting

This module formalizes the quartic factorization infrastructure and Appendix A claims of
`arXiv:2408.10534`:

* `quarticDoubleQuadPoly`, `quarticDiffSqPoly`, `quarticDiffSqPoly_params`: quadratic-product
  and difference-of-squares parameterizations of traceless quartics over `ℤ_[p]`.
* `claim1`, `claim3_case1`, `claim3_case2`, `claim3`: Hensel Form 1 reducibility criteria for
  quartic congruence classes in the inert and slope-`-1/2` regimes.
* `claim2`, `claim4_part1`, `claim4_part2`, `claim5_part1`, `claim5_part2`, `claim6_part1`,
  `claim6_part2`: modular coefficient extraction and fiber uniqueness.
* `card_image_linear_sq`, `card_image_linear_sq_case1_one`, `card_image_linear_sq_case1_two`,
  `card_image_linear_sq_case2_two`, `card_image_linear_sq_case2_three`: square-residue count
  lemmas over `ZMod (p ^ m)`.

## Source correspondence

* `new.tex` (`\label{sectionquartics}` and Appendix A):
  * `Claim \ref{claim1}`: `claim1`; `Claim \ref{claim2}`: `claim2`; `Claim \ref{claim3}`:
    `claim3_case1`, `claim3_case2`, `claim3`.
  * `Claim \ref{claim4}`: `claim4_part1`, `claim4_part2`; `Claim \ref{claim5}`: `claim5_part1`,
    `claim5_part2`; `Claim \ref{claim6}`: `claim6_part1`, `claim6_part2`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2408_10534

/-! ### 1. Quartic Parameterizations and Algebraic Identities -/

section QuarticParameterizations

/-- Product of two monic quadratic factors over `ℤ_[p]` with opposite `X`-coefficients
`± p * α` and constant terms `p * β + ζ` and `p * γ + ζ`. -/
noncomputable def quarticDoubleQuadPoly (p : ℕ) [Fact p.Prime] (ζ α β γ : ℤ_[p]) : ℤ_[p][X] :=
  (X ^ 2 + C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * β + ζ)) *
    (X ^ 2 - C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * γ + ζ))

/-- Definitional unfolding lemma for `quarticDoubleQuadPoly`. -/
theorem quarticDoubleQuadPoly_def (p : ℕ) [Fact p.Prime] (ζ α β γ : ℤ_[p]) :
    quarticDoubleQuadPoly p ζ α β γ =
      (X ^ 2 + C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * β + ζ)) *
        (X ^ 2 - C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * γ + ζ)) := rfl

/-- Difference-of-squares parameterization `(X ^ 2 + p * A + ζ) ^ 2 - p ^ 2 * (B * X + C) ^ 2`
of traceless quartics over `ℤ_[p]`. -/
noncomputable def quarticDiffSqPoly (p : ℕ) [Fact p.Prime] (ζ A B C : ℤ_[p]) : ℤ_[p][X] :=
  (X ^ 2 + Polynomial.C ((p : ℤ_[p]) * A + ζ)) ^ 2 -
    Polynomial.C (p : ℤ_[p]) ^ 2 * (Polynomial.C B * X + Polynomial.C C) ^ 2

/-- Definitional unfolding lemma for `quarticDiffSqPoly`. -/
theorem quarticDiffSqPoly_def (p : ℕ) [Fact p.Prime] (ζ A B C : ℤ_[p]) :
    quarticDiffSqPoly p ζ A B C =
      (X ^ 2 + Polynomial.C ((p : ℤ_[p]) * A + ζ)) ^ 2 -
        Polynomial.C (p : ℤ_[p]) ^ 2 * (Polynomial.C B * X + Polynomial.C C) ^ 2 := rfl

/-- Algebraic identity equating `quarticDoubleQuadPoly p ζ B (A + C') (A - C')` with
`quarticDiffSqPoly p ζ A B C'`. -/
theorem quarticDiffSqPoly_params (p : ℕ) [Fact p.Prime] (ζ A B C' : ℤ_[p]) :
    quarticDoubleQuadPoly p ζ B (A + C') (A - C') = quarticDiffSqPoly p ζ A B C' := by
  rw [quarticDoubleQuadPoly_def, quarticDiffSqPoly_def]; simp only [map_add, map_sub, map_mul]; ring

private theorem degree_C_mul_X_add_C_lt {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (C b * X + C c).degree < (X ^ 2 : R[X]).degree := by
  rw [degree_X_pow]; exact (degree_add_le _ _).trans_lt (max_lt
    ((degree_C_mul_X_le b).trans_lt (by decide : (1 : WithBot ℕ) < 2))
    (degree_C_le.trans_lt (by decide : (0 : WithBot ℕ) < 2)))

private theorem monic_quad_add_sub {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c).Monic ∧ (X ^ 2 - C b * X + C c).Monic := by
  refine ⟨?_, ?_⟩
  · rw [add_assoc]; exact (monic_X_pow 2).add_of_left (degree_C_mul_X_add_C_lt b c)
  · rw [sub_eq_add_neg, add_assoc, ← neg_mul, ← map_neg]
    exact (monic_X_pow 2).add_of_left (degree_C_mul_X_add_C_lt (-b) c)

private theorem natDegree_quad_add_sub {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c).natDegree = 2 ∧ (X ^ 2 - C b * X + C c).natDegree = 2 := by
  refine ⟨?_, ?_⟩
  · rw [add_assoc, natDegree_add_eq_left_of_degree_lt (degree_C_mul_X_add_C_lt b c),
      natDegree_X_pow]
  · rw [sub_eq_add_neg, add_assoc, ← neg_mul, ← map_neg,
      natDegree_add_eq_left_of_degree_lt (degree_C_mul_X_add_C_lt (-b) c), natDegree_X_pow]

/-- Every `quarticDoubleQuadPoly p ζ α β γ` is monic. -/
theorem monic_quarticDoubleQuadPoly (p : ℕ) [Fact p.Prime] (ζ α β γ : ℤ_[p]) :
    (quarticDoubleQuadPoly p ζ α β γ).Monic := by
  rw [quarticDoubleQuadPoly_def]
  exact (monic_quad_add_sub ((p : ℤ_[p]) * α) ((p : ℤ_[p]) * β + ζ)).1.mul
    (monic_quad_add_sub ((p : ℤ_[p]) * α) ((p : ℤ_[p]) * γ + ζ)).2

/-- Every `quarticDoubleQuadPoly p ζ α β γ` has degree `4`. -/
theorem natDegree_quarticDoubleQuadPoly (p : ℕ) [Fact p.Prime] (ζ α β γ : ℤ_[p]) :
    (quarticDoubleQuadPoly p ζ α β γ).natDegree = 4 := by
  rw [quarticDoubleQuadPoly_def]
  have hm := monic_quad_add_sub ((p : ℤ_[p]) * α) ((p : ℤ_[p]) * β + ζ)
  have hm' := monic_quad_add_sub ((p : ℤ_[p]) * α) ((p : ℤ_[p]) * γ + ζ)
  have hd := natDegree_quad_add_sub ((p : ℤ_[p]) * α) ((p : ℤ_[p]) * β + ζ)
  have hd' := natDegree_quad_add_sub ((p : ℤ_[p]) * α) ((p : ℤ_[p]) * γ + ζ)
  rw [hm.1.natDegree_mul hm'.2, hd.1, hd'.2]

/-- Over `ℤ_[p]` with odd prime `p`, `2` is a unit. -/
theorem isUnit_two_padicInt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  have hnot : ¬ p ∣ 2 := fun hd ↦
    hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  rw [PadicInt.isUnit_iff, ← Nat.cast_ofNat, PadicInt.norm_natCast_eq_one_iff]
  exact hp.coprime_iff_not_dvd.mpr hnot

/-- Re-parameterization of `quarticDoubleQuadPoly p ζ α β γ` as `quarticDiffSqPoly p ζ A B C'`
when `p` is an odd prime, using `Ring.inverse (2 : ℤ_[p])`. -/
theorem quarticDoubleQuadPoly_eq_diffSq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (ζ α β γ : ℤ_[p]) :
    (β + γ) * Ring.inverse (2 : ℤ_[p]) + (β - γ) * Ring.inverse (2 : ℤ_[p]) = β ∧
      (β + γ) * Ring.inverse (2 : ℤ_[p]) - (β - γ) * Ring.inverse (2 : ℤ_[p]) = γ ∧
      quarticDoubleQuadPoly p ζ α β γ =
        quarticDiffSqPoly p ζ ((β + γ) * Ring.inverse (2 : ℤ_[p])) α
          ((β - γ) * Ring.inverse (2 : ℤ_[p])) := by
  have h2 : Ring.inverse (2 : ℤ_[p]) * 2 = 1 :=
    Ring.inverse_mul_cancel (2 : ℤ_[p]) (isUnit_two_padicInt hp2)
  have hadd : (β + γ) * Ring.inverse (2 : ℤ_[p]) + (β - γ) * Ring.inverse (2 : ℤ_[p]) = β := by
    calc (β + γ) * Ring.inverse (2 : ℤ_[p]) + (β - γ) * Ring.inverse (2 : ℤ_[p])
        = β * (Ring.inverse (2 : ℤ_[p]) * 2) := by ring
      _ = β := by rw [h2, mul_one]
  have hsub : (β + γ) * Ring.inverse (2 : ℤ_[p]) - (β - γ) * Ring.inverse (2 : ℤ_[p]) = γ := by
    calc (β + γ) * Ring.inverse (2 : ℤ_[p]) - (β - γ) * Ring.inverse (2 : ℤ_[p])
        = γ * (Ring.inverse (2 : ℤ_[p]) * 2) := by ring
      _ = γ := by rw [h2, mul_one]
  exact ⟨hadd, hsub, by rw [← quarticDiffSqPoly_params, hadd, hsub]⟩

/-- Existential form of `quarticDoubleQuadPoly_eq_diffSq`. -/
theorem exists_quarticDiffSqPoly_params {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (ζ α β γ : ℤ_[p]) :
    ∃ A B C' : ℤ_[p],
      A + C' = β ∧ A - C' = γ ∧ B = α ∧
        quarticDoubleQuadPoly p ζ α β γ = quarticDiffSqPoly p ζ A B C' := by
  obtain ⟨hadd, hsub, heq⟩ := quarticDoubleQuadPoly_eq_diffSq hp2 ζ α β γ
  exact ⟨(β + γ) * Ring.inverse (2 : ℤ_[p]), α, (β - γ) * Ring.inverse (2 : ℤ_[p]),
    hadd, hsub, rfl, heq⟩

/-- Expanded form of `quarticDiffSqPoly p ζ A B C` in the standard monomial basis. -/
theorem quarticDiffSqPoly_eq_expanded (p : ℕ) [Fact p.Prime] (ζ A B C : ℤ_[p]) :
    quarticDiffSqPoly p ζ A B C =
      X ^ 4 + Polynomial.C (2 * ((p : ℤ_[p]) * A + ζ) - (p : ℤ_[p]) ^ 2 * B ^ 2) * X ^ 2 +
        Polynomial.C (-2 * (p : ℤ_[p]) ^ 2 * B * C) * X +
        Polynomial.C (((p : ℤ_[p]) * A + ζ) ^ 2 - (p : ℤ_[p]) ^ 2 * C ^ 2) := by
  rw [quarticDiffSqPoly_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; ring

private theorem coeff_quarticDiffSqPoly_map {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (φ : ℤ_[p] →+* R) (ζ A B C : ℤ_[p]) :
    ((quarticDiffSqPoly p ζ A B C).map φ).coeff 2 =
        φ (2 * ((p : ℤ_[p]) * A + ζ) - (p : ℤ_[p]) ^ 2 * B ^ 2) ∧
      ((quarticDiffSqPoly p ζ A B C).map φ).coeff 1 = φ (-2 * (p : ℤ_[p]) ^ 2 * B * C) ∧
      ((quarticDiffSqPoly p ζ A B C).map φ).coeff 0 =
        φ (((p : ℤ_[p]) * A + ζ) ^ 2 - (p : ℤ_[p]) ^ 2 * C ^ 2) := by
  rw [quarticDiffSqPoly_eq_expanded]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

private theorem coeff_quarticDiffSqPoly_map_ge_three {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] (φ : ℤ_[p] →+* R) (ζ A B C : ℤ_[p]) {n : ℕ} (hn : 3 ≤ n) :
    ((quarticDiffSqPoly p ζ A B C).map φ).coeff n = if n = 4 then 1 else 0 := by
  rw [quarticDiffSqPoly_eq_expanded]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp only [hn0, hn1, hn2, ↓reduceIte, add_zero]

end QuarticParameterizations

/-! ### 2. Hensel Form 1 Applications (Claims 1 and 3) -/

section HenselClaims

private theorem toZMod_p (p : ℕ) [Fact p.Prime] : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h20
  have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one)

private theorem not_isRoot_of_irreducible_X_sq_add_C {p : ℕ} [Fact p.Prime] {z₀ : ZMod p}
    (hζ : Irreducible (X ^ 2 + Polynomial.C z₀ : (ZMod p)[X])) (r : ZMod p) :
    r ^ 2 + z₀ ≠ 0 := by
  intro hr
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (by simpa [IsRoot] using hr :
    (X ^ 2 + Polynomial.C z₀ : (ZMod p)[X]).IsRoot r)
  have hdeg2 : (X ^ 2 + Polynomial.C z₀ : (ZMod p)[X]).natDegree = 2 := natDegree_X_pow_add_C
  have hq0 : q ≠ 0 := fun hqz ↦ by
    rw [hqz, mul_zero] at hq; exact absurd (congrArg natDegree hq) (by simp [hdeg2])
  have hmul := natDegree_mul (X_sub_C_ne_zero r) hq0
  rw [← hq, hdeg2, natDegree_X_sub_C] at hmul
  have hdeg_xsub : (X - Polynomial.C r : (ZMod p)[X]).natDegree = 1 := natDegree_X_sub_C r
  rcases hζ.isUnit_or_isUnit hq with hu | hu <;>
    exact absurd (natDegree_eq_zero_of_isUnit hu) (by omega)

private theorem toZMod_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem toZModPow_eq_iff_pow_dvd {p : ℕ} [Fact p.Prime] (m : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔ (p : ℤ_[p]) ^ m ∣ (x - y) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

private theorem quarticDoubleQuadPoly_root_identities {p : ℕ} [Fact p.Prime]
    {R : Type*} [CommRing R] (ψ : ℤ_[p] →+* R) (ζ α β γ : ℤ_[p]) {y : R}
    (hy : y ^ 2 + ψ ((p : ℤ_[p]) * α) * y + ψ ((p : ℤ_[p]) * β + ζ) = 0) :
    let ybar : R := -(ψ ((p : ℤ_[p]) * α)) - y
    (y + ybar = -ψ ((p : ℤ_[p]) * α)) ∧ (y * ybar = ψ ((p : ℤ_[p]) * β + ζ)) ∧
      ((2 * y + ψ ((p : ℤ_[p]) * α)) ^ 2 =
        ψ ((p : ℤ_[p]) ^ 2 * α ^ 2 - 4 * ((p : ℤ_[p]) * β + ζ))) ∧
      (((quarticDoubleQuadPoly p ζ α β γ).map ψ).eval y = 0) ∧
      (((quarticDoubleQuadPoly p ζ α β γ).derivative.map ψ).eval y =
        (2 * y + ψ ((p : ℤ_[p]) * α)) * ψ (p : ℤ_[p]) * (-2 * ψ α * y + ψ (γ - β))) ∧
      (∀ a₀ b₀ : ℤ_[p],
        (-2 * ψ a₀ * y + ψ b₀) * (-2 * ψ a₀ * ybar + ψ b₀) =
          ψ (4 * a₀ ^ 2 * ((p : ℤ_[p]) * β + ζ) + 2 * (p : ℤ_[p]) * α * a₀ * b₀ + b₀ ^ 2)) := by
  intro ybar
  have hsum : y + ybar = -ψ ((p : ℤ_[p]) * α) := by dsimp only [ybar]; ring
  have hprod : y * ybar = ψ ((p : ℤ_[p]) * β + ζ) := by dsimp only [ybar]; linear_combination -hy
  have hdiff_sq : (2 * y + ψ ((p : ℤ_[p]) * α)) ^ 2 =
      ψ ((p : ℤ_[p]) ^ 2 * α ^ 2 - 4 * ((p : ℤ_[p]) * β + ζ)) := by
    calc (2 * y + ψ ((p : ℤ_[p]) * α)) ^ 2
        = 4 * (y ^ 2 + ψ ((p : ℤ_[p]) * α) * y + ψ ((p : ℤ_[p]) * β + ζ)) +
            (ψ ((p : ℤ_[p]) * α)) ^ 2 - 4 * ψ ((p : ℤ_[p]) * β + ζ) := by ring
      _ = ψ ((p : ℤ_[p]) ^ 2 * α ^ 2 - 4 * ((p : ℤ_[p]) * β + ζ)) := by
          rw [hy]; simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
  have hq1 : ((X ^ 2 + C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * β + ζ)).map ψ).eval y = 0 := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]; exact hy
  have heval : ((quarticDoubleQuadPoly p ζ α β γ).map ψ).eval y = 0 := by
    rw [quarticDoubleQuadPoly_def, Polynomial.map_mul, eval_mul, hq1, zero_mul]
  have hderiv : ((quarticDoubleQuadPoly p ζ α β γ).derivative.map ψ).eval y =
      (2 * y + ψ ((p : ℤ_[p]) * α)) * ψ (p : ℤ_[p]) * (-2 * ψ α * y + ψ (γ - β)) := by
    rw [quarticDoubleQuadPoly_def, derivative_mul, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, eval_add, eval_mul, eval_mul]
    have hq1' : ((X ^ 2 + C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * β + ζ)).derivative.map
        ψ).eval y = 2 * y + ψ ((p : ℤ_[p]) * α) := by
      simp only [derivative_add, derivative_X_sq, derivative_C_mul_X, derivative_C, add_zero,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, eval_add,
        eval_mul, eval_X, eval_C]
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    have hq2 : ((X ^ 2 - C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * γ + ζ)).map ψ).eval y =
        ψ (p : ℤ_[p]) * (-2 * ψ α * y + ψ (γ - β)) := by
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
        eval_C]
      simp only [map_add, map_sub, map_mul] at hy ⊢
      calc y ^ 2 - ψ (p : ℤ_[p]) * ψ α * y + (ψ (p : ℤ_[p]) * ψ γ + ψ ζ)
          = (y ^ 2 + ψ (p : ℤ_[p]) * ψ α * y + (ψ (p : ℤ_[p]) * ψ β + ψ ζ)) +
              ψ (p : ℤ_[p]) * (-2 * ψ α * y + (ψ γ - ψ β)) := by ring
        _ = ψ (p : ℤ_[p]) * (-2 * ψ α * y + (ψ γ - ψ β)) := by rw [hy, zero_add]
    rw [hq1, zero_mul, add_zero, hq1', hq2]; ring
  refine ⟨hsum, hprod, hdiff_sq, heval, hderiv, fun a₀ b₀ ↦ ?_⟩
  simp only [map_add, map_mul, map_pow, map_ofNat]
  calc (-2 * ψ a₀ * y + ψ b₀) * (-2 * ψ a₀ * ybar + ψ b₀)
      = 4 * (ψ a₀) ^ 2 * (y * ybar) - 2 * ψ a₀ * ψ b₀ * (y + ybar) + (ψ b₀) ^ 2 := by ring
    _ = 4 * (ψ a₀) ^ 2 * (ψ (p : ℤ_[p]) * ψ β + ψ ζ) +
          2 * ψ (p : ℤ_[p]) * ψ α * ψ a₀ * ψ b₀ + (ψ b₀) ^ 2 := by
        rw [hprod, hsum]; simp only [map_add, map_mul]; ring

private theorem norm_algebraMap_padicInt {p : ℕ} [Fact p.Prime]
    (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (a : ℤ_[p]) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
    ‖(algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] a)‖ = ‖a‖ := by
  intro _; rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap]
  change ((TauCeti.normalizedAbsoluteValue ℚ_[p] (a : ℚ_[p]) : NNReal) : ℝ) = ‖a‖
  rw [Padic.normalizedAbsoluteValue_eq_nnnorm]; rfl

private theorem norm_psi_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime]
    (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {a : ℤ_[p]} (ha : ¬ (p : ℤ_[p]) ∣ a) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
    ‖(algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] a)‖ = 1 := by
  intro _; rw [norm_algebraMap_padicInt L a]
  exact le_antisymm (PadicInt.norm_le_one a)
    (not_lt.mp fun hlt ↦ ha ((PadicInt.norm_lt_one_iff_dvd a).mp hlt))

private theorem norm_psi_le_one {p : ℕ} [Fact p.Prime]
    (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (a : ℤ_[p]) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
    ‖(algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] a)‖ ≤ 1 := by
  intro _; rw [norm_algebraMap_padicInt L a]; exact PadicInt.norm_le_one a

private theorem norm_psi_p_pow {p : ℕ} [Fact p.Prime]
    (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (n : ℕ) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
    ‖(algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ n))‖ =
      (p : ℝ) ^ (-(n : ℤ)) := by
  intro _; rw [norm_algebraMap_padicInt L ((p : ℤ_[p]) ^ n), PadicInt.norm_p_pow]

private theorem norm_le_one_of_quad_root {p : ℕ} [Fact p.Prime]
    (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (α β ζ : ℤ_[p]) {y : L}
    (hy : y ^ 2 + (algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * α)) * y +
      (algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * β + ζ)) = 0) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
    ‖y‖ ≤ 1 := by
  intro _
  have hultra := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
  change y ^ 2 + ψ ((p : ℤ_[p]) * α) * y + ψ ((p : ℤ_[p]) * β + ζ) = 0 at hy
  by_contra hlt; rw [not_le] at hlt
  have hy_sq : y ^ 2 = -(ψ ((p : ℤ_[p]) * α) * y + ψ ((p : ℤ_[p]) * β + ζ)) := by
    linear_combination hy
  have hA : ‖ψ ((p : ℤ_[p]) * α) * y‖ ≤ ‖y‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg y) (norm_psi_le_one L ((p : ℤ_[p]) * α))
  have hB : ‖ψ ((p : ℤ_[p]) * β + ζ)‖ ≤ ‖y‖ :=
    (norm_psi_le_one L ((p : ℤ_[p]) * β + ζ)).trans hlt.le
  have hle : ‖y‖ ^ 2 ≤ ‖y‖ := by
    calc ‖y‖ ^ 2 = ‖y ^ 2‖ := (norm_pow y 2).symm
      _ = ‖ψ ((p : ℤ_[p]) * α) * y + ψ ((p : ℤ_[p]) * β + ζ)‖ := by rw [hy_sq, norm_neg]
      _ ≤ max ‖ψ ((p : ℤ_[p]) * α) * y‖ ‖ψ ((p : ℤ_[p]) * β + ζ)‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖y‖ := max_le hA hB
  have hlt2 : ‖y‖ < ‖y‖ ^ 2 := lt_self_pow₀ hlt one_lt_two
  linarith

private theorem not_irreducible_quarticDoubleQuadPoly_of_deriv_bound
    {p : ℕ} [Fact p.Prime] (ζ α β γ : ℤ_[p]) {m : ℕ}
    {g : ℤ_[p][X]} (hg : g.Monic) (hdeg : g.natDegree = 4)
    (hcongr : g.map (PadicInt.toZModPow m) =
      (quarticDoubleQuadPoly p ζ α β γ).map (PadicInt.toZModPow m))
    (hbound : ∀ (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
      (y : L),
      y ^ 2 + (algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * α)) * y +
        (algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * β + ζ)) = 0 →
      let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
      (p : ℝ) ^ (-(m : ℤ)) <
        ‖((quarticDoubleQuadPoly p ζ α β γ).derivative.map
          (algebraMap ℤ_[p] ℚ_[p])).aeval y‖ ^ 2) :
    ¬ Irreducible g := by
  let q₁ : ℤ_[p][X] := X ^ 2 + C ((p : ℤ_[p]) * α) * X + C ((p : ℤ_[p]) * β + ζ)
  have hq₁_monic : q₁.Monic := (monic_quad_add_sub ((p : ℤ_[p]) * α) ((p : ℤ_[p]) * β + ζ)).1
  have hq₁_deg : q₁.natDegree = 2 :=
    (natDegree_quad_add_sub ((p : ℤ_[p]) * α) ((p : ℤ_[p]) * β + ζ)).1
  let q₁Q : ℚ_[p][X] := q₁.map (algebraMap ℤ_[p] ℚ_[p])
  have hq₁Q_monic : q₁Q.Monic := hq₁_monic.map _
  have hq₁Q_deg : q₁Q.natDegree = 2 := by rw [hq₁_monic.natDegree_map, hq₁_deg]
  let K := q₁Q.SplittingField
  have hsplits : (q₁Q.map (algebraMap ℚ_[p] K)).Splits := Polynomial.SplittingField.splits q₁Q
  have hdeg_ne : (q₁Q.map (algebraMap ℚ_[p] K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hq₁Q_monic.map (algebraMap ℚ_[p] K)).ne_zero,
      hq₁Q_monic.natDegree_map, hq₁Q_deg]
    decide
  obtain ⟨y, hy⟩ := hsplits.exists_eval_eq_zero hdeg_ne
  have hy_aeval : q₁Q.aeval y = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hint_y : IsIntegral ℚ_[p] y := ⟨q₁Q, hq₁Q_monic, hy_aeval⟩
  let L := IntermediateField.adjoin ℚ_[p] ({y} : Set K)
  have hfin_L : FiniteDimensional ℚ_[p] L := IntermediateField.adjoin.finiteDimensional hint_y
  have hrank_L : Module.finrank ℚ_[p] L < g.natDegree := by
    rw [hdeg, IntermediateField.adjoin.finrank hint_y]
    have hdvd := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ_[p] y hy_aeval) hq₁Q_monic.ne_zero
    omega
  let yL : L := ⟨y, IntermediateField.mem_adjoin_simple_self ℚ_[p] y⟩
  have hyL_q1 : q₁Q.aeval yL = 0 := by
    apply L.val.injective; rw [map_zero]
    exact (aeval_algHom_apply L.val yL q₁Q).symm.trans hy_aeval
  let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
  have hyL_quad : yL ^ 2 + ψ ((p : ℤ_[p]) * α) * yL + ψ ((p : ℤ_[p]) * β + ζ) = 0 := by
    have h1 : q₁Q.aeval yL = (q₁.map ψ).eval yL := by
      dsimp only [q₁Q, ψ]; rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
    rw [h1] at hyL_q1; simpa [q₁] using hyL_q1
  have hyL_root :
      ((quarticDoubleQuadPoly p ζ α β γ).map (algebraMap ℤ_[p] ℚ_[p])).aeval yL = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
    exact (quarticDoubleQuadPoly_root_identities ψ ζ α β γ hyL_quad).2.2.2.1
  exact not_irreducible_of_congr_root L hg hrank_L hyL_root
    (norm_le_one_of_quad_root L α β ζ hyL_quad) hcongr (hbound L yL hyL_quad)

private theorem norm_add_eq_left_of_lt {E : Type*} [NormedField E] [IsUltrametricDist E]
    {a b : E} (hab : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_le le_rfl hab.le)) ?_
  have hmax : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
    simpa [norm_neg] using IsUltrametricDist.norm_add_le_max (a + b) (-b)
  rcases le_max_iff.mp hmax with h | h
  · exact h
  · exact absurd (hab.trans_le h) (lt_irrefl _)

private theorem norm_linear_eq_one_of_prod_eq_one {p : ℕ} [Fact p.Prime]
    {L : Type} [NormedField L] [IsUltrametricDist L] (ψ : ℤ_[p] →+* L)
    (a₀ b₀ : ℤ_[p]) {y ybar : L} (h2_le : ‖(2 : L)‖ ≤ 1)
    (ha₀_le : ‖ψ a₀‖ ≤ 1) (hb₀_le : ‖ψ b₀‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hybar : ‖ybar‖ ≤ 1)
    (hprod : ‖(-2 * ψ a₀ * y + ψ b₀) * (-2 * ψ a₀ * ybar + ψ b₀)‖ = 1) :
    ‖-2 * ψ a₀ * y + ψ b₀‖ = 1 := by
  have hle : ∀ z : L, ‖z‖ ≤ 1 → ‖-2 * ψ a₀ * z + ψ b₀‖ ≤ 1 := by
    intro z hz
    refine (IsUltrametricDist.norm_add_le_max (-2 * ψ a₀ * z) (ψ b₀)).trans (max_le ?_ hb₀_le)
    rw [norm_mul, norm_mul, norm_neg]
    have h1 : ‖(2 : L)‖ * ‖ψ a₀‖ ≤ 1 :=
      (mul_le_of_le_one_right (norm_nonneg (2 : L)) ha₀_le).trans h2_le
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg (2 : L)) (norm_nonneg (ψ a₀))) hz).trans
      h1
  refine le_antisymm (hle y hy) ?_
  calc (1 : ℝ) = ‖(-2 * ψ a₀ * y + ψ b₀) * (-2 * ψ a₀ * ybar + ψ b₀)‖ := hprod.symm
    _ = ‖-2 * ψ a₀ * y + ψ b₀‖ * ‖-2 * ψ a₀ * ybar + ψ b₀‖ := norm_mul _ _
    _ ≤ ‖-2 * ψ a₀ * y + ψ b₀‖ * 1 := mul_le_mul_of_nonneg_left (hle ybar hybar) (norm_nonneg _)
    _ = ‖-2 * ψ a₀ * y + ψ b₀‖ := mul_one _

private theorem deriv_factor_aeval {p : ℕ} [Fact p.Prime]
    {L : Type} [Field L] [Algebra ℚ_[p] L]
    (ζ α β γ a₀ b₀ : ℤ_[p]) (k : ℕ)
    (ha₀ : α = (p : ℤ_[p]) ^ k * a₀) (hgb : γ - β = (p : ℤ_[p]) ^ k * b₀) {y : L}
    (hy : y ^ 2 + (algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * α)) * y +
      (algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * β + ζ)) = 0) :
    let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
    ((quarticDoubleQuadPoly p ζ α β γ).derivative.map (algebraMap ℤ_[p] ℚ_[p])).aeval y =
      (2 * y + ψ ((p : ℤ_[p]) * α)) * ψ ((p : ℤ_[p]) ^ (k + 1)) * (-2 * ψ a₀ * y + ψ b₀) := by
  intro ψ
  change y ^ 2 + ψ ((p : ℤ_[p]) * α) * y + ψ ((p : ℤ_[p]) * β + ζ) = 0 at hy
  have haeval : ((quarticDoubleQuadPoly p ζ α β γ).derivative.map
      (algebraMap ℤ_[p] ℚ_[p])).aeval y =
      ((quarticDoubleQuadPoly p ζ α β γ).derivative.map ψ).eval y := by
    dsimp only [ψ]; rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
  rw [haeval, (quarticDoubleQuadPoly_root_identities ψ ζ α β γ hy).2.2.2.2.1]
  have hlin : ψ (p : ℤ_[p]) * (-2 * ψ α * y + ψ (γ - β)) =
      ψ ((p : ℤ_[p]) ^ (k + 1)) * (-2 * ψ a₀ * y + ψ b₀) := by
    rw [ha₀, hgb]; simp only [map_mul, map_pow, pow_succ]; ring
  rw [mul_assoc, hlin, ← mul_assoc]

/-- Hensel reducibility in the inert double-quadratic case: if `p` is an odd prime,
`X ^ 2 + C (PadicInt.toZMod ζ)` is irreducible in `(ZMod p)[X]`, `p ^ k ∣ α` and `p ^ k ∣ β - γ`,
and not both `α` and `β - γ` are divisible by `p ^ (k + 1)`, then every monic quartic `g : ℤ_[p][X]`
congruent to `quarticDoubleQuadPoly p ζ α β γ` modulo `p ^ (2 * k + 3)` is reducible in
`ℤ_[p][X]`. -/
theorem claim1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ζ α β γ : ℤ_[p]}
    (hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod ζ) : (ZMod p)[X]))
    {k : ℕ} (hα : (p : ℤ_[p]) ^ k ∣ α) (hβγ : (p : ℤ_[p]) ^ k ∣ (β - γ))
    (hnot : ¬ ((p : ℤ_[p]) ^ (k + 1) ∣ α ∧ (p : ℤ_[p]) ^ (k + 1) ∣ (β - γ)))
    {g : ℤ_[p][X]} (hg : g.Monic) (hdeg : g.natDegree = 4)
    (hcongr : g.map (PadicInt.toZModPow (2 * k + 3)) =
      (quarticDoubleQuadPoly p ζ α β γ).map (PadicInt.toZModPow (2 * k + 3))) :
    ¬ Irreducible g := by
  have hp : p.Prime := Fact.out
  obtain ⟨a₀, ha₀⟩ := hα; obtain ⟨d₀, hd₀⟩ := hβγ
  set b₀ : ℤ_[p] := -d₀
  have hgb : γ - β = (p : ℤ_[p]) ^ k * b₀ := by dsimp only [b₀]; linear_combination -hd₀
  have ha₀_not : ¬ ((p : ℤ_[p]) ∣ a₀ ∧ (p : ℤ_[p]) ∣ b₀) := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact hnot ⟨⟨u, by rw [ha₀, hu, pow_succ, mul_assoc]⟩,
      ⟨-v, by rw [show β - γ = -(γ - β) by ring, hgb, hv, pow_succ]; ring⟩⟩
  refine not_irreducible_quarticDoubleQuadPoly_of_deriv_bound ζ α β γ hg hdeg hcongr ?_
  intro L _ _ _ y hy _
  have hultra := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
  have hy_int : ‖y‖ ≤ 1 := norm_le_one_of_quad_root L α β ζ hy
  obtain ⟨_, _, hdiff_sq, _, _, hww⟩ := quarticDoubleQuadPoly_root_identities ψ ζ α β γ hy
  let ybar : L := -(ψ ((p : ℤ_[p]) * α)) - y
  have hybar_int : ‖ybar‖ ≤ 1 := by
    dsimp only [ybar]; rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by rw [norm_neg]; exact norm_psi_le_one L ((p : ℤ_[p]) * α))
        (by rw [norm_neg]; exact hy_int))
  have h2zmod : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h2z : PadicInt.toZMod (2 : ℤ_[p]) ≠ 0 := by
    rw [← Nat.cast_ofNat, map_natCast]; exact h2zmod
  have hζ_ne0 : PadicInt.toZMod ζ ≠ 0 := by simpa using not_isRoot_of_irreducible_X_sq_add_C hζ 0
  have hdisc_not_dvd : ¬ (p : ℤ_[p]) ∣ ((p : ℤ_[p]) ^ 2 * α ^ 2 - 4 * ((p : ℤ_[p]) * β + ζ)) := by
    rw [← toZMod_eq_zero_iff_dvd, show (4 : ℤ_[p]) = 2 * 2 by ring]
    simp only [map_sub, map_add, map_mul, map_pow, toZMod_p]
    intro h0; apply neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2z h2z) hζ_ne0)
    linear_combination h0
  have hu1_sq : ‖2 * y + ψ ((p : ℤ_[p]) * α)‖ ^ 2 = 1 := by
    rw [← norm_pow, hdiff_sq]; exact norm_psi_eq_one_of_not_dvd L hdisc_not_dvd
  let D : ℤ_[p] :=
    4 * a₀ ^ 2 * ((p : ℤ_[p]) * β + ζ) + 2 * (p : ℤ_[p]) * α * a₀ * b₀ + b₀ ^ 2
  have hD_not_dvd : ¬ (p : ℤ_[p]) ∣ D := by
    rw [← toZMod_eq_zero_iff_dvd]; intro h0; dsimp only [D] at h0
    simp only [map_add, map_mul, map_pow, map_ofNat, toZMod_p] at h0
    by_cases ha_z : PadicInt.toZMod a₀ = 0
    · have hb_sq : PadicInt.toZMod b₀ * PadicInt.toZMod b₀ = 0 := by
        rw [ha_z] at h0; linear_combination h0
      rcases mul_eq_zero.mp hb_sq with hb_z | hb_z <;>
        exact ha₀_not ⟨(toZMod_eq_zero_iff_dvd a₀).mp ha_z, (toZMod_eq_zero_iff_dvd b₀).mp hb_z⟩
    · let r : ZMod p := -(PadicInt.toZMod b₀) / (2 * PadicInt.toZMod a₀)
      have h2a_ne : (2 : ZMod p) * PadicInt.toZMod a₀ ≠ 0 := mul_ne_zero h2zmod ha_z
      apply not_isRoot_of_irreducible_X_sq_add_C hζ r
      dsimp only [r]; field_simp; linear_combination h0
  have h2_le : ‖(2 : L)‖ ≤ 1 := by rw [← map_ofNat ψ 2]; exact norm_psi_le_one L 2
  have hw_eq1 : ‖-2 * ψ a₀ * y + ψ b₀‖ = 1 :=
    norm_linear_eq_one_of_prod_eq_one ψ a₀ b₀ h2_le (norm_psi_le_one L a₀)
      (norm_psi_le_one L b₀) hy_int hybar_int
      (by rw [hww a₀ b₀]; exact norm_psi_eq_one_of_not_dvd L hD_not_dvd)
  have hpk_norm : ‖ψ ((p : ℤ_[p]) ^ (k + 1))‖ = (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
    norm_psi_p_pow L (k + 1)
  rw [deriv_factor_aeval ζ α β γ a₀ b₀ k ha₀ hgb hy, norm_mul, norm_mul, mul_pow, mul_pow,
    hu1_sq, hw_eq1, one_pow, one_mul, mul_one, hpk_norm, ← zpow_natCast, ← zpow_mul,
    zpow_lt_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.one_lt)]
  omega

private theorem norm_y_and_u1_claim3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α β : ℤ_[p]}
    (hβ : ¬ (p : ℤ_[p]) ∣ β)
    (L : Type) [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (y : L)
    (hy : y ^ 2 + (algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * α)) * y +
      (algebraMap ℚ_[p] L) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * β + 0)) = 0) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] L
    let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
    let ybar : L := -(ψ ((p : ℤ_[p]) * α)) - y
    ‖y‖ ≤ 1 ∧ ‖ybar‖ ≤ 1 ∧
      ‖2 * y + ψ ((p : ℤ_[p]) * α)‖ ^ 2 = (p : ℝ)⁻¹ ∧ ‖y‖ ^ 2 = (p : ℝ)⁻¹ := by
  intro _
  have hultra := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
  have hy_int : ‖y‖ ≤ 1 := norm_le_one_of_quad_root L α β 0 hy
  obtain ⟨_, hprod, hdiff_sq, _, _, _⟩ := quarticDoubleQuadPoly_root_identities ψ 0 α β 0 hy
  let ybar : L := -(ψ ((p : ℤ_[p]) * α)) - y
  have hybar_int : ‖ybar‖ ≤ 1 := by
    dsimp only [ybar]; rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by rw [norm_neg]; exact norm_psi_le_one L ((p : ℤ_[p]) * α))
        (by rw [norm_neg]; exact hy_int))
  have hnot_4β : ¬ (p : ℤ_[p]) ∣ ((p : ℤ_[p]) * α ^ 2 - 4 * β) := by
    rw [← toZMod_eq_zero_iff_dvd, show (4 : ℤ_[p]) = 2 * 2 by ring]
    simp only [map_sub, map_mul, toZMod_p, zero_mul, zero_sub]
    have h2z : PadicInt.toZMod (2 : ℤ_[p]) ≠ 0 := by
      rw [← Nat.cast_ofNat, map_natCast]; exact two_ne_zero_zmod hp2
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2z h2z)
      (fun h0 ↦ hβ ((toZMod_eq_zero_iff_dvd β).mp h0)))
  have hp1 : ‖ψ (p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by simpa using norm_psi_p_pow L 1
  have hu1_sq : ‖2 * y + ψ ((p : ℤ_[p]) * α)‖ ^ 2 = (p : ℝ)⁻¹ := by
    have hnot4_norm : ‖ψ ((p : ℤ_[p]) * α ^ 2 - 4 * β)‖ = 1 :=
      norm_psi_eq_one_of_not_dvd L hnot_4β
    rw [← norm_pow, hdiff_sq, show (p : ℤ_[p]) ^ 2 * α ^ 2 - 4 * ((p : ℤ_[p]) * β + 0) =
      (p : ℤ_[p]) * ((p : ℤ_[p]) * α ^ 2 - 4 * β) by ring, map_mul, norm_mul, hp1,
      hnot4_norm, mul_one]
  have hy_ybar_norm : ‖y‖ * ‖ybar‖ = (p : ℝ)⁻¹ := by
    have hβ_norm : ‖ψ β‖ = 1 := norm_psi_eq_one_of_not_dvd L hβ
    rw [← norm_mul, show y * ybar = ψ (p : ℤ_[p]) * ψ β by rw [hprod, add_zero, map_mul],
      norm_mul, hp1, hβ_norm, mul_one]
  have hy_sub_ybar : y - ybar = 2 * y + ψ ((p : ℤ_[p]) * α) := by dsimp only [ybar]; ring
  have hy_eq_ybar : ‖y‖ = ‖ybar‖ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hnorm_diff : ‖y - ybar‖ = ‖ybar‖ := by
        rw [sub_eq_add_neg, add_comm]
        simpa [norm_neg] using norm_add_eq_left_of_lt (a := -ybar) (b := y) (by simpa using hlt)
      have hsq : ‖ybar‖ ^ 2 = ‖y‖ * ‖ybar‖ := by
        rw [hy_ybar_norm, ← hu1_sq, ← hy_sub_ybar, hnorm_diff]
      have hybar_pos : 0 < ‖ybar‖ := lt_of_le_of_lt (norm_nonneg y) hlt
      exact hne (by nlinarith : ‖ybar‖ = ‖y‖).symm
    · have hnorm_diff : ‖y - ybar‖ = ‖y‖ := by
        rw [sub_eq_add_neg]; exact norm_add_eq_left_of_lt (a := y) (b := -ybar) (by simpa using hlt)
      have hsq : ‖y‖ ^ 2 = ‖y‖ * ‖ybar‖ := by
        rw [hy_ybar_norm, ← hu1_sq, ← hy_sub_ybar, hnorm_diff]
      have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg ybar) hlt
      exact hne (by nlinarith : ‖y‖ = ‖ybar‖)
  exact ⟨hy_int, hybar_int, hu1_sq, by
    calc ‖y‖ ^ 2 = ‖y‖ * ‖y‖ := sq ‖y‖
      _ = ‖y‖ * ‖ybar‖ := by rw [hy_eq_ybar]
      _ = (p : ℝ)⁻¹ := hy_ybar_norm⟩

/-- Hensel reducibility in the slope-`-1/2` regime (Case 1): for an odd prime `p`, `¬ p ∣ β`,
`p ^ k ∣ α`, `p ^ k ∣ β - γ`, and `p ^ (k + 1) ∤ β - γ`, every monic quartic `g : ℤ_[p][X]`
congruent to `quarticDoubleQuadPoly p 0 α β γ` modulo `p ^ (2 * k + 4)` is reducible in
`ℤ_[p][X]`. -/
theorem claim3_case1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α β γ : ℤ_[p]}
    (hβ : ¬ (p : ℤ_[p]) ∣ β)
    {k : ℕ} (hα : (p : ℤ_[p]) ^ k ∣ α) (hβγ : (p : ℤ_[p]) ^ k ∣ (β - γ))
    (hcase1 : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ (β - γ))
    {g : ℤ_[p][X]} (hg : g.Monic) (hdeg : g.natDegree = 4)
    (hcongr : g.map (PadicInt.toZModPow (2 * k + 4)) =
      (quarticDoubleQuadPoly p 0 α β γ).map (PadicInt.toZModPow (2 * k + 4))) :
    ¬ Irreducible g := by
  have hp : p.Prime := Fact.out
  obtain ⟨a₀, ha₀⟩ := hα; obtain ⟨d₀, hd₀⟩ := hβγ
  set b₀ : ℤ_[p] := -d₀
  have hgb : γ - β = (p : ℤ_[p]) ^ k * b₀ := by dsimp only [b₀]; linear_combination -hd₀
  have hb₀_not : ¬ (p : ℤ_[p]) ∣ b₀ := fun ⟨v, hv⟩ ↦
    hcase1 ⟨-v, by rw [show β - γ = -(γ - β) by ring, hgb, hv, pow_succ]; ring⟩
  refine not_irreducible_quarticDoubleQuadPoly_of_deriv_bound 0 α β γ hg hdeg hcongr ?_
  intro L _ _ _ y hy _
  have hultra := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
  obtain ⟨hy_int, hybar_int, hu1_sq, _⟩ := norm_y_and_u1_claim3 hp2 hβ L y hy
  obtain ⟨_, _, _, _, _, hww⟩ := quarticDoubleQuadPoly_root_identities ψ 0 α β γ hy
  let D : ℤ_[p] := 4 * a₀ ^ 2 * ((p : ℤ_[p]) * β + 0) + 2 * (p : ℤ_[p]) * α * a₀ * b₀ + b₀ ^ 2
  have hD_not_dvd : ¬ (p : ℤ_[p]) ∣ D := by
    rw [← toZMod_eq_zero_iff_dvd]; dsimp only [D]
    simp only [add_zero, map_add, map_mul, map_pow, toZMod_p, zero_mul, mul_zero, zero_add]
    exact pow_ne_zero 2 (fun h0 ↦ hb₀_not ((toZMod_eq_zero_iff_dvd b₀).mp h0))
  have h2_le : ‖(2 : L)‖ ≤ 1 := by rw [← map_ofNat ψ 2]; exact norm_psi_le_one L 2
  have hw_eq1 : ‖-2 * ψ a₀ * y + ψ b₀‖ = 1 :=
    norm_linear_eq_one_of_prod_eq_one ψ a₀ b₀ h2_le (norm_psi_le_one L a₀)
      (norm_psi_le_one L b₀) hy_int hybar_int
      (by rw [hww a₀ b₀]; exact norm_psi_eq_one_of_not_dvd L hD_not_dvd)
  have hpk_norm : ‖ψ ((p : ℤ_[p]) ^ (k + 1))‖ = (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
    norm_psi_p_pow L (k + 1)
  rw [deriv_factor_aeval 0 α β γ a₀ b₀ k ha₀ hgb hy, norm_mul, norm_mul, mul_pow, mul_pow,
    hu1_sq, hw_eq1, one_pow, mul_one, hpk_norm]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow_eq : (p : ℝ)⁻¹ * ((p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ 2 =
      (p : ℝ) ^ (-((2 * k + 3 : ℕ) : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp0]; congr 1; omega
  rw [hpow_eq, zpow_lt_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.one_lt)]; omega

/-- Hensel reducibility in the slope-`-1/2` regime (Case 2): for an odd prime `p`, `¬ p ∣ β`,
`p ^ k ∣ α`, `p ^ k ∣ β - γ`, and `p ^ (k + 1) ∤ α`, every monic quartic `g : ℤ_[p][X]`
congruent to `quarticDoubleQuadPoly p 0 α β γ` modulo `p ^ (2 * k + 5)` is reducible in
`ℤ_[p][X]`. -/
theorem claim3_case2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α β γ : ℤ_[p]}
    (hβ : ¬ (p : ℤ_[p]) ∣ β)
    {k : ℕ} (hα : (p : ℤ_[p]) ^ k ∣ α)
    (hcase2_βγ : (p : ℤ_[p]) ^ (k + 1) ∣ (β - γ))
    (hcase2_α : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ α)
    {g : ℤ_[p][X]} (hg : g.Monic) (hdeg : g.natDegree = 4)
    (hcongr : g.map (PadicInt.toZModPow (2 * k + 5)) =
      (quarticDoubleQuadPoly p 0 α β γ).map (PadicInt.toZModPow (2 * k + 5))) :
    ¬ Irreducible g := by
  have hp : p.Prime := Fact.out
  obtain ⟨a₀, ha₀⟩ := hα; obtain ⟨d₁, hd₁⟩ := hcase2_βγ
  set b₁ : ℤ_[p] := -d₁
  have hgb : γ - β = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * b₁) := by
    dsimp only [b₁]; rw [pow_succ'] at hd₁; linear_combination -hd₁
  have ha₀_not : ¬ (p : ℤ_[p]) ∣ a₀ := fun ⟨u, hu⟩ ↦
    hcase2_α ⟨u, by rw [ha₀, hu, pow_succ, mul_assoc]⟩
  have h2_not : ¬ (p : ℤ_[p]) ∣ (2 : ℤ_[p]) := by
    rw [← PadicInt.norm_lt_one_iff_dvd, ← Nat.cast_ofNat, PadicInt.norm_natCast_lt_one_iff]
    exact fun hdvd2 ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one)
  refine not_irreducible_quarticDoubleQuadPoly_of_deriv_bound 0 α β γ hg hdeg hcongr ?_
  intro L _ _ _ y hy _
  have hultra := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] L
  let ψ : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])
  obtain ⟨_, _, hu1_sq, hy_sq⟩ := norm_y_and_u1_claim3 hp2 hβ L y hy
  have hp_norm : ‖ψ (p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by simpa using norm_psi_p_pow L 1
  have ha0_norm : ‖ψ a₀‖ = 1 := norm_psi_eq_one_of_not_dvd L ha₀_not
  have hterm1 : ‖-2 * ψ a₀ * y‖ = ‖y‖ := by
    have h2 : ‖(2 : L)‖ = 1 := by
      rw [← map_ofNat ψ 2]; exact norm_psi_eq_one_of_not_dvd L h2_not
    rw [norm_mul, norm_mul, norm_neg, h2, one_mul, ha0_norm, one_mul]
  have hterm2_lt : ‖ψ ((p : ℤ_[p]) * b₁)‖ < ‖-2 * ψ a₀ * y‖ := by
    rw [hterm1, map_mul, norm_mul, hp_norm]
    refine (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
      (norm_psi_le_one L b₁)).trans_lt ?_
    have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
    have hsq_lt : ((p : ℝ)⁻¹) ^ 2 < ‖y‖ ^ 2 := by
      rw [hy_sq, sq]
      exact mul_lt_of_lt_one_left hp_inv_pos (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt))
    nlinarith [norm_nonneg y]
  have hw_norm : ‖-2 * ψ a₀ * y + ψ ((p : ℤ_[p]) * b₁)‖ = ‖y‖ := by
    rw [norm_add_eq_left_of_lt hterm2_lt, hterm1]
  have hpk_norm : ‖ψ ((p : ℤ_[p]) ^ (k + 1))‖ = (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
    norm_psi_p_pow L (k + 1)
  rw [deriv_factor_aeval 0 α β γ a₀ ((p : ℤ_[p]) * b₁) k ha₀ hgb hy, norm_mul, norm_mul,
    mul_pow, mul_pow, hu1_sq, hw_norm, hy_sq, hpk_norm]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow_eq : (p : ℝ)⁻¹ * ((p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ 2 * (p : ℝ)⁻¹ =
      (p : ℝ) ^ (-((2 * k + 4 : ℕ) : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hp0, ← zpow_add₀ hp0]
    congr 1; omega
  rw [hpow_eq, zpow_lt_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.one_lt)]; omega

/-- Combined Hensel reducibility in the slope-`-1/2` regime: for an odd prime `p`,
`¬ p ∣ β`, `p ^ k ∣ α`, `p ^ k ∣ β - γ`, and not both `α` and `β - γ` divisible by `p ^ (k + 1)`,
every monic quartic `g : ℤ_[p][X]` congruent to `quarticDoubleQuadPoly p 0 α β γ` modulo
`p ^ (2 * k + 4)` in Case 1 (`p ^ (k + 1) ∤ β - γ`) or modulo `p ^ (2 * k + 5)` in Case 2
(`p ^ (k + 1) ∣ β - γ`) is reducible in `ℤ_[p][X]`. -/
theorem claim3 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α β γ : ℤ_[p]}
    (hβ : ¬ (p : ℤ_[p]) ∣ β)
    {k : ℕ} (hα : (p : ℤ_[p]) ^ k ∣ α) (hβγ : (p : ℤ_[p]) ^ k ∣ (β - γ))
    (hnot : ¬ ((p : ℤ_[p]) ^ (k + 1) ∣ α ∧ (p : ℤ_[p]) ^ (k + 1) ∣ (β - γ)))
    {g : ℤ_[p][X]} (hg : g.Monic) (hdeg : g.natDegree = 4) :
    (¬ (p : ℤ_[p]) ^ (k + 1) ∣ (β - γ) →
      g.map (PadicInt.toZModPow (2 * k + 4)) =
        (quarticDoubleQuadPoly p 0 α β γ).map (PadicInt.toZModPow (2 * k + 4)) →
      ¬ Irreducible g) ∧
    ((p : ℤ_[p]) ^ (k + 1) ∣ (β - γ) →
      g.map (PadicInt.toZModPow (2 * k + 5)) =
        (quarticDoubleQuadPoly p 0 α β γ).map (PadicInt.toZModPow (2 * k + 5)) →
      ¬ Irreducible g) :=
  ⟨fun hcase hcongr ↦ claim3_case1 hp2 hβ hα hβγ hcase hg hdeg hcongr,
   fun hcase hcongr ↦ claim3_case2 hp2 hβ hα hcase (fun h ↦ hnot ⟨h, hcase⟩) hg hdeg hcongr⟩

end HenselClaims

/-! ### 3. Modular Coefficient Extraction and Fiber Uniqueness (Claims 2, 4, 5, 6) -/

section ModularUniqueness

private theorem map_toZModPow_of_le {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    {f g : ℤ_[p][X]}
    (hcongr : f.map (PadicInt.toZModPow n) = g.map (PadicInt.toZModPow n)) :
    f.map (PadicInt.toZModPow m) = g.map (PadicInt.toZModPow m) := by
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← Polynomial.map_map, ← Polynomial.map_map,
    hcongr]

private theorem pow_dvd_of_pow_add_dvd_mul {p : ℕ} [Fact p.Prime] (a b : ℕ) {x : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ (a + b) ∣ (p : ℤ_[p]) ^ a * x) :
    (p : ℤ_[p]) ^ b ∣ x := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero a hp0)).mp h

private theorem pow_dvd_of_pow_dvd_mul_not_dvd {p : ℕ} [Fact p.Prime] (n : ℕ) {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ n ∣ x * y) (hy : ¬ (p : ℤ_[p]) ∣ y) :
    (p : ℤ_[p]) ^ n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd x
  | succ n ih =>
    have hp_dvd : (p : ℤ_[p]) ∣ x * y :=
      (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero n)).trans h
    rcases PadicInt.prime_p.dvd_or_dvd hp_dvd with ⟨x₁, rfl⟩ | hpy
    · have hn : (p : ℤ_[p]) ^ n ∣ x₁ * y := by
        rw [pow_succ', mul_assoc] at h
        have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        exact (mul_dvd_mul_iff_left hp0).mp h
      rw [pow_succ']; exact mul_dvd_mul_left (p : ℤ_[p]) (ih hn)
    · exact absurd hpy hy

private theorem dvd_or_dvd_of_dvd_sub_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ)
    {x y : ℤ_[p]} (h : (p : ℤ_[p]) ^ n ∣ x ^ 2 - y ^ 2) (hx : ¬ (p : ℤ_[p]) ∣ x) :
    (p : ℤ_[p]) ^ n ∣ (x - y) ∨ (p : ℤ_[p]) ^ n ∣ (x + y) := by
  have hfac : (p : ℤ_[p]) ^ n ∣ (x - y) * (x + y) := by convert h using 1; ring
  by_cases hp_add : (p : ℤ_[p]) ∣ (x + y)
  · have hp_sub_not : ¬ (p : ℤ_[p]) ∣ (x - y) := by
      intro hp_sub
      have h2x : (p : ℤ_[p]) ∣ 2 * x := by
        rw [show 2 * x = (x - y) + (x + y) by ring]; exact dvd_add hp_sub hp_add
      exact hx ((isUnit_two_padicInt hp2).dvd_mul_left.mp h2x)
    rw [mul_comm] at hfac; exact Or.inr (pow_dvd_of_pow_dvd_mul_not_dvd n hfac hp_sub_not)
  · exact Or.inl (pow_dvd_of_pow_dvd_mul_not_dvd n hfac hp_add)

private theorem dvd_sq_sub_sq_of_dvd_mul_sub_mul {p : ℕ} [Fact p.Prime] (n : ℕ)
    {u u' v v' : ℤ_[p]}
    (huv : (p : ℤ_[p]) ^ n ∣ u * v - u' * v') (hu : ¬ (p : ℤ_[p]) ∣ u)
    (hu_sign : (p : ℤ_[p]) ^ n ∣ (u - u') ∨ (p : ℤ_[p]) ^ n ∣ (u + u')) :
    (p : ℤ_[p]) ^ n ∣ v ^ 2 - v' ^ 2 := by
  rcases hu_sign with hsub | hadd
  · have hudvd : (p : ℤ_[p]) ^ n ∣ u * (v - v') := by
      rw [show u * (v - v') = (u * v - u' * v') - v' * (u - u') by ring]
      exact dvd_sub huv (dvd_mul_of_dvd_right hsub v')
    have hvdvd : (p : ℤ_[p]) ^ n ∣ (v - v') := by
      rw [mul_comm] at hudvd; exact pow_dvd_of_pow_dvd_mul_not_dvd n hudvd hu
    rw [show v ^ 2 - v' ^ 2 = (v - v') * (v + v') by ring]
    exact dvd_mul_of_dvd_left hvdvd (v + v')
  · have hudvd : (p : ℤ_[p]) ^ n ∣ u * (v + v') := by
      rw [show u * (v + v') = (u * v - u' * v') + v' * (u + u') by ring]
      exact dvd_add huv (dvd_mul_of_dvd_right hadd v')
    have hvdvd : (p : ℤ_[p]) ^ n ∣ (v + v') := by
      rw [mul_comm] at hudvd; exact pow_dvd_of_pow_dvd_mul_not_dvd n hudvd hu
    rw [show v ^ 2 - v' ^ 2 = (v - v') * (v + v') by ring]
    exact dvd_mul_of_dvd_right hvdvd (v - v')

private theorem map_quarticDiffSqPoly_zero_zero_of_toZModPow {p : ℕ} [Fact p.Prime]
    (ζ : ℤ_[p]) {m : ℕ} {A A' : ℤ_[p]}
    (hA : PadicInt.toZModPow m A = PadicInt.toZModPow m A') :
    (quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow (m + 1)) =
      (quarticDiffSqPoly p ζ A' 0 0).map (PadicInt.toZModPow (m + 1)) := by
  rw [toZModPow_eq_iff_pow_dvd] at hA
  have hpA : PadicInt.toZModPow (m + 1) ((p : ℤ_[p]) * A + ζ) =
      PadicInt.toZModPow (m + 1) ((p : ℤ_[p]) * A' + ζ) := by
    rw [toZModPow_eq_iff_pow_dvd,
      show ((p : ℤ_[p]) * A + ζ) - ((p : ℤ_[p]) * A' + ζ) = (p : ℤ_[p]) * (A - A') by ring,
      pow_succ']
    exact mul_dvd_mul_left (p : ℤ_[p]) hA
  rw [quarticDiffSqPoly_def, quarticDiffSqPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, hpA]

private theorem diffSq_congr_coeff_dvd {p : ℕ} [Fact p.Prime] {m k : ℕ}
    {ζ A B C A' B' C' b c b' c' : ℤ_[p]}
    (hB : B = (p : ℤ_[p]) ^ k * b) (hC : C = (p : ℤ_[p]) ^ k * c)
    (hB' : B' = (p : ℤ_[p]) ^ k * b') (hC' : C' = (p : ℤ_[p]) ^ k * c')
    (hcongr : (quarticDiffSqPoly p ζ A B C).map (PadicInt.toZModPow m) =
      (quarticDiffSqPoly p ζ A' B' C').map (PadicInt.toZModPow m)) :
    ((p : ℤ_[p]) ^ m ∣
        2 * (p : ℤ_[p]) * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2)) ∧
      ((p : ℤ_[p]) ^ m ∣
        -2 * (p : ℤ_[p]) ^ (2 * k + 2) * (b * c - b' * c')) ∧
      ((p : ℤ_[p]) ^ m ∣
        (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) + 2 * (p : ℤ_[p]) * ζ * (A - A') -
          (p : ℤ_[p]) ^ (2 * k + 2) * (c ^ 2 - c' ^ 2)) := by
  have hc := coeff_quarticDiffSqPoly_map (PadicInt.toZModPow m) ζ A B C
  have hc' := coeff_quarticDiffSqPoly_map (PadicInt.toZModPow m) ζ A' B' C'
  have hc2 : (p : ℤ_[p]) ^ m ∣ (2 * ((p : ℤ_[p]) * A + ζ) - (p : ℤ_[p]) ^ 2 * B ^ 2) -
      (2 * ((p : ℤ_[p]) * A' + ζ) - (p : ℤ_[p]) ^ 2 * B' ^ 2) := by
    rw [← toZModPow_eq_iff_pow_dvd, ← hc.1, ← hc'.1, hcongr]
  have hc1 : (p : ℤ_[p]) ^ m ∣
      (-2 * (p : ℤ_[p]) ^ 2 * B * C) - (-2 * (p : ℤ_[p]) ^ 2 * B' * C') := by
    rw [← toZModPow_eq_iff_pow_dvd, ← hc.2.1, ← hc'.2.1, hcongr]
  have hc0 : (p : ℤ_[p]) ^ m ∣ (((p : ℤ_[p]) * A + ζ) ^ 2 - (p : ℤ_[p]) ^ 2 * C ^ 2) -
      (((p : ℤ_[p]) * A' + ζ) ^ 2 - (p : ℤ_[p]) ^ 2 * C' ^ 2) := by
    rw [← toZModPow_eq_iff_pow_dvd, ← hc.2.2, ← hc'.2.2, hcongr]
  refine ⟨?_, ?_, ?_⟩
  · convert hc2 using 1; rw [hB, hB']; ring_nf
  · convert hc1 using 1; rw [hB, hC, hB', hC']; ring_nf
  · convert hc0 using 1; rw [hC, hC']; ring_nf

private theorem pow_2k_add_dvd_sub_of_pow_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (r : ℕ) {A A' : ℤ_[p]} (h : (p : ℤ_[p]) ^ (r + 1) ∣ 2 * (p : ℤ_[p]) * (A - A')) :
    (p : ℤ_[p]) ^ r ∣ (A - A') := by
  rw [show 2 * (p : ℤ_[p]) * (A - A') = (p : ℤ_[p]) * (2 * (A - A')) by ring,
    show r + 1 = 1 + r by omega] at h
  exact (isUnit_two_padicInt hp2).dvd_mul_left.mp
    (pow_dvd_of_pow_add_dvd_mul 1 r (by simpa [pow_one] using h))

private theorem pow_2k1_dvd_sub_of_diffSq_congr {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m k : ℕ} (hm : 2 * k + 2 ≤ m) {A A' b b' : ℤ_[p]}
    (hc2 : (p : ℤ_[p]) ^ m ∣
      2 * (p : ℤ_[p]) * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2)) :
    (p : ℤ_[p]) ^ (2 * k + 1) ∣ (A - A') := by
  have h2k2_dvd : (p : ℤ_[p]) ^ ((2 * k + 1) + 1) ∣ 2 * (p : ℤ_[p]) * (A - A') := by
    rw [show 2 * (p : ℤ_[p]) * (A - A') =
      (2 * (p : ℤ_[p]) * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2)) +
        (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2) by ring]
    exact dvd_add ((pow_dvd_pow (p : ℤ_[p]) hm).trans hc2) (dvd_mul_right _ _)
  exact pow_2k_add_dvd_sub_of_pow_mul hp2 (2 * k + 1) h2k2_dvd

/-- Modular uniqueness in the inert double-quadratic case: for an odd prime `p` with
`X ^ 2 + C (PadicInt.toZMod ζ)` irreducible in `(ZMod p)[X]`, if `p ^ k ∣ B, C, B', C'` and
`quarticDiffSqPoly p ζ A B C ≡ quarticDiffSqPoly p ζ A' B' C' (mod p ^ (2 * k + 3))`, then
`A ≡ A' (mod p ^ (2 * k + 2))` and
`quarticDiffSqPoly p ζ A 0 0 ≡ quarticDiffSqPoly p ζ A' 0 0 (mod p ^ (2 * k + 3))`. -/
theorem claim2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ζ A B C A' B' C' : ℤ_[p]}
    (hζ : Irreducible (X ^ 2 + Polynomial.C (PadicInt.toZMod ζ) : (ZMod p)[X]))
    {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B) (hC : (p : ℤ_[p]) ^ k ∣ C)
    (hB' : (p : ℤ_[p]) ^ k ∣ B') (hC' : (p : ℤ_[p]) ^ k ∣ C')
    (hcongr : (quarticDiffSqPoly p ζ A B C).map (PadicInt.toZModPow (2 * k + 3)) =
      (quarticDiffSqPoly p ζ A' B' C').map (PadicInt.toZModPow (2 * k + 3))) :
    PadicInt.toZModPow (2 * k + 2) A = PadicInt.toZModPow (2 * k + 2) A' ∧
      (quarticDiffSqPoly p ζ A 0 0).map (PadicInt.toZModPow (2 * k + 3)) =
        (quarticDiffSqPoly p ζ A' 0 0).map (PadicInt.toZModPow (2 * k + 3)) := by
  obtain ⟨b, rfl⟩ := hB; obtain ⟨c, rfl⟩ := hC; obtain ⟨b', rfl⟩ := hB'; obtain ⟨c', rfl⟩ := hC'
  obtain ⟨hc2, hc1, hc0⟩ := diffSq_congr_coeff_dvd rfl rfl rfl rfl hcongr
  have h2k1 := pow_2k1_dvd_sub_of_diffSq_congr hp2 (by omega) hc2
  have hp2_AA' : (p : ℤ_[p]) ^ (2 * k + 3) ∣ (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) := by
    rw [show 2 * k + 3 = 2 + (2 * k + 1) by omega, pow_add,
      show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left h2k1 _)
  have hc0' : (p : ℤ_[p]) ^ (2 * k + 3) ∣
      2 * (p : ℤ_[p]) * ζ * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (c ^ 2 - c' ^ 2) := by
    rw [show 2 * (p : ℤ_[p]) * ζ * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (c ^ 2 - c' ^ 2) =
      ((p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) + 2 * (p : ℤ_[p]) * ζ * (A - A') -
        (p : ℤ_[p]) ^ (2 * k + 2) * (c ^ 2 - c' ^ 2)) - (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) by ring]
    exact dvd_sub hc0 hp2_AA'
  have hcomb : (p : ℤ_[p]) ^ ((2 * k + 2) + 1) ∣
      (p : ℤ_[p]) ^ (2 * k + 2) * (ζ * (b ^ 2 - b' ^ 2) - (c ^ 2 - c' ^ 2)) := by
    rw [show (p : ℤ_[p]) ^ (2 * k + 2) * (ζ * (b ^ 2 - b' ^ 2) - (c ^ 2 - c' ^ 2)) =
      (2 * (p : ℤ_[p]) * ζ * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (c ^ 2 - c' ^ 2)) -
        ζ * (2 * (p : ℤ_[p]) * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2)) by ring]
    exact dvd_sub hc0' (dvd_mul_of_dvd_right hc2 ζ)
  have hζ_dvd : (p : ℤ_[p]) ∣ ζ * (b ^ 2 - b' ^ 2) - (c ^ 2 - c' ^ 2) := by
    simpa [pow_one] using pow_dvd_of_pow_add_dvd_mul (2 * k + 2) 1 hcomb
  have hbc_dvd : (p : ℤ_[p]) ∣ (b * c - b' * c') := by
    rw [show -2 * (p : ℤ_[p]) ^ (2 * k + 2) * (b * c - b' * c') =
      (p : ℤ_[p]) ^ (2 * k + 2) * (-2 * (b * c - b' * c')) by ring,
      show 2 * k + 3 = (2 * k + 2) + 1 by omega] at hc1
    exact (isUnit_two_padicInt hp2).neg.dvd_mul_left.mp
      (by simpa [pow_one] using pow_dvd_of_pow_add_dvd_mul (2 * k + 2) 1 hc1)
  have hz_eq : PadicInt.toZMod ζ * ((PadicInt.toZMod b) ^ 2 - (PadicInt.toZMod b') ^ 2) =
      (PadicInt.toZMod c) ^ 2 - (PadicInt.toZMod c') ^ 2 := by
    rw [← sub_eq_zero]
    simpa [map_sub, map_mul, map_pow] using (toZMod_eq_zero_iff_dvd _).mpr hζ_dvd
  have hbc_eq :
      PadicInt.toZMod b * PadicInt.toZMod c = PadicInt.toZMod b' * PadicInt.toZMod c' := by
    rw [← sub_eq_zero]
    simpa [map_sub, map_mul] using (toZMod_eq_zero_iff_dvd _).mpr hbc_dvd
  have hb_sq_zmod : (PadicInt.toZMod b) ^ 2 = (PadicInt.toZMod b') ^ 2 := by
    by_contra hne; rw [← sub_eq_zero] at hne
    set b₀ := PadicInt.toZMod b; set b₁ := PadicInt.toZMod b'
    set c₀ := PadicInt.toZMod c; set c₁ := PadicInt.toZMod c'; set z₀ := PadicInt.toZMod ζ
    have hid1 : (b₀ ^ 2 - b₁ ^ 2) * (c₁ ^ 2 + z₀ * b₀ ^ 2) = 0 := by
      calc (b₀ ^ 2 - b₁ ^ 2) * (c₁ ^ 2 + z₀ * b₀ ^ 2)
          = b₀ ^ 2 * (z₀ * (b₀ ^ 2 - b₁ ^ 2) - (c₀ ^ 2 - c₁ ^ 2)) +
              (b₀ * c₀ - b₁ * c₁) * (b₀ * c₀ + b₁ * c₁) := by ring
        _ = 0 := by rw [hz_eq, hbc_eq]; ring
    have hid2 : (b₀ ^ 2 - b₁ ^ 2) * (c₀ ^ 2 + z₀ * b₁ ^ 2) = 0 := by
      calc (b₀ ^ 2 - b₁ ^ 2) * (c₀ ^ 2 + z₀ * b₁ ^ 2)
          = b₁ ^ 2 * (z₀ * (b₀ ^ 2 - b₁ ^ 2) - (c₀ ^ 2 - c₁ ^ 2)) +
              (b₀ * c₀ - b₁ * c₁) * (b₀ * c₀ + b₁ * c₁) := by ring
        _ = 0 := by rw [hz_eq, hbc_eq]; ring
    by_cases hb0 : b₀ = 0
    · have hb1 : b₁ ≠ 0 := fun h1 ↦ hne (by rw [hb0, h1]; ring)
      apply not_isRoot_of_irreducible_X_sq_add_C hζ (c₀ / b₁); field_simp
      linear_combination (mul_eq_zero.mp hid2).resolve_left hne
    · apply not_isRoot_of_irreducible_X_sq_add_C hζ (c₁ / b₀); field_simp
      linear_combination (mul_eq_zero.mp hid1).resolve_left hne
  have hb_sq_dvd : (p : ℤ_[p]) ∣ (b ^ 2 - b' ^ 2) := by
    rw [← toZMod_eq_zero_iff_dvd, map_sub, map_pow, map_pow, hb_sq_zmod, sub_self]
  have h2k3_dvd : (p : ℤ_[p]) ^ ((2 * k + 2) + 1) ∣ 2 * (p : ℤ_[p]) * (A - A') := by
    rw [show 2 * (p : ℤ_[p]) * (A - A') =
      (2 * (p : ℤ_[p]) * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2)) +
        (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2) by ring]
    refine dvd_add hc2 ?_; rw [pow_succ]; exact mul_dvd_mul_left _ hb_sq_dvd
  have hA := (toZModPow_eq_iff_pow_dvd (2 * k + 2) A A').mpr
    (pow_2k_add_dvd_sub_of_pow_mul hp2 (2 * k + 2) h2k3_dvd)
  exact ⟨hA, map_quarticDiffSqPoly_zero_zero_of_toZModPow ζ hA⟩

private theorem claim4_aux {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ)
    {A B C A' B' C' : ℤ_[p]} {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B) (hC : (p : ℤ_[p]) ^ k ∣ C)
    (hB' : (p : ℤ_[p]) ^ k ∣ B') (hC' : (p : ℤ_[p]) ^ k ∣ C')
    (hC_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ C) (hAA' : (p : ℤ_[p]) ^ (2 * k + r) ∣ (A - A'))
    (hcongr : (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow (2 * k + 2 + r)) =
      (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow (2 * k + 2 + r))) :
    PadicInt.toZModPow (2 * k + 1 + r) A = PadicInt.toZModPow (2 * k + 1 + r) A' := by
  obtain ⟨b, rfl⟩ := hB; obtain ⟨c, rfl⟩ := hC; obtain ⟨b', rfl⟩ := hB'; obtain ⟨c', rfl⟩ := hC'
  have hc_not : ¬ (p : ℤ_[p]) ∣ c := fun ⟨v, hv⟩ ↦ hC_not ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
  obtain ⟨hc2, hc1, hc0⟩ := diffSq_congr_coeff_dvd rfl rfl rfl rfl hcongr
  have hp2_AA' : (p : ℤ_[p]) ^ (2 * k + 2 + r) ∣ (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) := by
    rw [show 2 * k + 2 + r = 2 + (2 * k + r) by omega, pow_add,
      show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hAA' _)
  have hc_sq_dvd : (p : ℤ_[p]) ^ r ∣ (c ^ 2 - c' ^ 2) := by
    have h2kr : (p : ℤ_[p]) ^ (2 * k + 2 + r) ∣ (p : ℤ_[p]) ^ (2 * k + 2) * (c ^ 2 - c' ^ 2) := by
      rw [show (p : ℤ_[p]) ^ (2 * k + 2) * (c ^ 2 - c' ^ 2) =
        (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) -
          ((p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) + 2 * (p : ℤ_[p]) * 0 * (A - A') -
            (p : ℤ_[p]) ^ (2 * k + 2) * (c ^ 2 - c' ^ 2)) by ring]
      exact dvd_sub hp2_AA' hc0
    exact pow_dvd_of_pow_add_dvd_mul (2 * k + 2) r h2kr
  have hc_sign := dvd_or_dvd_of_dvd_sub_sq hp2 r hc_sq_dvd hc_not
  have hbc_dvd : (p : ℤ_[p]) ^ r ∣ (c * b - c' * b') := by
    rw [show -2 * (p : ℤ_[p]) ^ (2 * k + 2) * (b * c - b' * c') =
      (p : ℤ_[p]) ^ (2 * k + 2) * (-2 * (c * b - c' * b')) by ring] at hc1
    exact (isUnit_two_padicInt hp2).neg.dvd_mul_left.mp
      (pow_dvd_of_pow_add_dvd_mul (2 * k + 2) r hc1)
  have hb_sq_dvd := dvd_sq_sub_sq_of_dvd_mul_sub_mul r hbc_dvd hc_not hc_sign
  have h2kr_dvd : (p : ℤ_[p]) ^ ((2 * k + 1 + r) + 1) ∣ 2 * (p : ℤ_[p]) * (A - A') := by
    rw [show 2 * (p : ℤ_[p]) * (A - A') =
      (2 * (p : ℤ_[p]) * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2)) +
        (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2) by ring,
      show (2 * k + 1 + r) + 1 = 2 * k + 2 + r by omega]
    refine dvd_add hc2 ?_; rw [pow_add]; exact mul_dvd_mul_left _ hb_sq_dvd
  exact (toZModPow_eq_iff_pow_dvd (2 * k + 1 + r) A A').mpr
    (pow_2k_add_dvd_sub_of_pow_mul hp2 (2 * k + 1 + r) h2kr_dvd)

/-- Modular uniqueness in Case 1 at level `2 * k + 3`: for odd `p`, `p ^ k ∣ B, C, B', C'`,
`p ^ (k + 1) ∤ C`, and congruence of `quarticDiffSqPoly p 0` mod `p ^ (2 * k + 3)` imply
`A ≡ A' (mod p ^ (2 * k + 2))` and `quarticDiffSqPoly p 0 A 0 0 ≡ quarticDiffSqPoly p 0 A' 0 0`. -/
theorem claim4_part2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B C A' B' C' : ℤ_[p]}
    {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B) (hC : (p : ℤ_[p]) ^ k ∣ C)
    (hB' : (p : ℤ_[p]) ^ k ∣ B') (hC' : (p : ℤ_[p]) ^ k ∣ C')
    (hC_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ C)
    (hcongr : (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow (2 * k + 3)) =
      (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow (2 * k + 3))) :
    PadicInt.toZModPow (2 * k + 2) A = PadicInt.toZModPow (2 * k + 2) A' ∧
      (quarticDiffSqPoly p 0 A 0 0).map (PadicInt.toZModPow (2 * k + 3)) =
        (quarticDiffSqPoly p 0 A' 0 0).map (PadicInt.toZModPow (2 * k + 3)) := by
  have h2k1 : (p : ℤ_[p]) ^ (2 * k + 1) ∣ (A - A') := by
    obtain ⟨b, rfl⟩ := hB; obtain ⟨c, rfl⟩ := hC; obtain ⟨b', rfl⟩ := hB'; obtain ⟨c', rfl⟩ := hC'
    exact pow_2k1_dvd_sub_of_diffSq_congr hp2 (by omega)
      (diffSq_congr_coeff_dvd rfl rfl rfl rfl hcongr).1
  have hA := claim4_aux hp2 1 hB hC hB' hC' hC_not h2k1 hcongr
  exact ⟨hA, map_quarticDiffSqPoly_zero_zero_of_toZModPow 0 hA⟩

/-- Modular uniqueness in Case 1 at level `2 * k + 4`: for odd `p`, `p ^ k ∣ B, C, B', C'`,
`p ^ (k + 1) ∤ C`, and congruence of `quarticDiffSqPoly p 0` mod `p ^ (2 * k + 4)` imply
`A ≡ A' (mod p ^ (2 * k + 3))` and `quarticDiffSqPoly p 0 A 0 0 ≡ quarticDiffSqPoly p 0 A' 0 0`. -/
theorem claim4_part1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B C A' B' C' : ℤ_[p]}
    {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B) (hC : (p : ℤ_[p]) ^ k ∣ C)
    (hB' : (p : ℤ_[p]) ^ k ∣ B') (hC' : (p : ℤ_[p]) ^ k ∣ C')
    (hC_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ C)
    (hcongr : (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow (2 * k + 4)) =
      (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow (2 * k + 4))) :
    PadicInt.toZModPow (2 * k + 3) A = PadicInt.toZModPow (2 * k + 3) A' ∧
      (quarticDiffSqPoly p 0 A 0 0).map (PadicInt.toZModPow (2 * k + 4)) =
        (quarticDiffSqPoly p 0 A' 0 0).map (PadicInt.toZModPow (2 * k + 4)) := by
  have h2k2 : (p : ℤ_[p]) ^ (2 * k + 2) ∣ (A - A') := by
    rw [← toZModPow_eq_iff_pow_dvd]
    exact (claim4_part2 hp2 hB hC hB' hC' hC_not
      (map_toZModPow_of_le (by omega) hcongr)).1
  have hA := claim4_aux hp2 2 hB hC hB' hC' hC_not h2k2 hcongr
  exact ⟨hA, map_quarticDiffSqPoly_zero_zero_of_toZModPow 0 hA⟩

private theorem pow_dvd_sub_A_case2_aux {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k s : ℕ) {A A' c c' : ℤ_[p]} (hAA' : (p : ℤ_[p]) ∣ (A - A'))
    (hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - ((p : ℤ_[p]) ^ (k + 1) * c) ^ 2))
    (hc_sq : (p : ℤ_[p]) ^ s ∣ (c ^ 2 - c' ^ 2))
    (hc0 : (p : ℤ_[p]) ^ (2 * k + 4 + s) ∣
      (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) + 2 * (p : ℤ_[p]) * 0 * (A - A') -
        (p : ℤ_[p]) ^ (2 * k + 2) * (((p : ℤ_[p]) * c) ^ 2 - ((p : ℤ_[p]) * c') ^ 2)) :
    PadicInt.toZModPow (2 * k + 2 + s) A = PadicInt.toZModPow (2 * k + 2 + s) A' := by
  have hA_not : ¬ (p : ℤ_[p]) ∣ A := fun hA ↦ hAC (dvd_sub (dvd_pow hA two_ne_zero)
    (dvd_pow (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero k)) c) two_ne_zero))
  have hadd_not : ¬ (p : ℤ_[p]) ∣ (A + A') := fun hadd ↦ hA_not
    ((isUnit_two_padicInt hp2).dvd_mul_left.mp
      (by rw [show 2 * A = (A - A') + (A + A') by ring]; exact dvd_add hAA' hadd))
  have hcc' : (p : ℤ_[p]) ^ (2 * k + 4 + s) ∣
      (p : ℤ_[p]) ^ (2 * k + 2) * (((p : ℤ_[p]) * c) ^ 2 - ((p : ℤ_[p]) * c') ^ 2) := by
    rw [show (p : ℤ_[p]) ^ (2 * k + 2) * (((p : ℤ_[p]) * c) ^ 2 - ((p : ℤ_[p]) * c') ^ 2) =
      (p : ℤ_[p]) ^ (2 * k + 4) * (c ^ 2 - c' ^ 2) by
        rw [show 2 * k + 4 = (2 * k + 2) + 2 by omega, pow_add]; ring,
      show 2 * k + 4 + s = (2 * k + 4) + s by omega, pow_add]
    exact mul_dvd_mul_left _ hc_sq
  have hAA'_sq : (p : ℤ_[p]) ^ (2 * k + 4 + s) ∣ (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) := by
    rw [show (p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) =
      ((p : ℤ_[p]) ^ 2 * (A ^ 2 - A' ^ 2) + 2 * (p : ℤ_[p]) * 0 * (A - A') -
        (p : ℤ_[p]) ^ (2 * k + 2) * (((p : ℤ_[p]) * c) ^ 2 - ((p : ℤ_[p]) * c') ^ 2)) +
        (p : ℤ_[p]) ^ (2 * k + 2) * (((p : ℤ_[p]) * c) ^ 2 - ((p : ℤ_[p]) * c') ^ 2) by ring]
    exact dvd_add hc0 hcc'
  rw [show 2 * k + 4 + s = 2 + (2 * k + 2 + s) by omega] at hAA'_sq
  have hsq : (p : ℤ_[p]) ^ (2 * k + 2 + s) ∣ (A - A') * (A + A') := by
    simpa [show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring] using
      pow_dvd_of_pow_add_dvd_mul 2 (2 * k + 2 + s) hAA'_sq
  rw [toZModPow_eq_iff_pow_dvd]
  exact pow_dvd_of_pow_dvd_mul_not_dvd (2 * k + 2 + s) hsq hadd_not

private theorem claim56_part2_aux {p : ℕ} [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s)
    {A B C A' : ℤ_[p]} {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B)
    (hB_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B) (hC : (p : ℤ_[p]) ^ (k + 1) ∣ C)
    (hA : PadicInt.toZModPow (2 * k + 1 + s) A = PadicInt.toZModPow (2 * k + 1 + s) A') :
    ∃! Q : (ZMod (p ^ (2 * k + 3 + s)))[X],
      ∃ B' C' : ℤ_[p],
        (p : ℤ_[p]) ^ k ∣ B' ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B' ∧ (p : ℤ_[p]) ^ (k + 1) ∣ C' ∧
        Q = (Polynomial.C (p : ℤ_[p]) ^ 2 *
          (Polynomial.C B' * X + Polynomial.C C') ^ 2).map (PadicInt.toZModPow (2 * k + 3 + s)) ∧
        (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow (2 * k + 3 + s)) =
          (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow (2 * k + 3 + s)) := by
  obtain ⟨b, rfl⟩ := hB; obtain ⟨c, rfl⟩ := hC
  have hb_not : ¬ (p : ℤ_[p]) ∣ b := fun ⟨v, hv⟩ ↦ hB_not ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
  rw [toZModPow_eq_iff_pow_dvd] at hA; obtain ⟨ε, hε⟩ := hA
  have hb_zmod : PadicInt.toZMod b ≠ 0 := fun h0 ↦ hb_not ((toZMod_eq_zero_iff_dvd b).mp h0)
  obtain ⟨δ, hδ⟩ := ZMod.ringHom_surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
    (-(PadicInt.toZMod ε) / PadicInt.toZMod b)
  have hεbδ : (p : ℤ_[p]) ∣ (ε + b * δ) := by
    rw [← toZMod_eq_zero_iff_dvd, map_add, map_mul, hδ]; field_simp; ring
  set b' : ℤ_[p] := b + (p : ℤ_[p]) ^ s * δ
  set B' : ℤ_[p] := (p : ℤ_[p]) ^ k * b'; set C' : ℤ_[p] := (p : ℤ_[p]) ^ (k + 1) * c
  set m : ℕ := 2 * k + 3 + s
  set Q₀ : (ZMod (p ^ m))[X] := (Polynomial.C (p : ℤ_[p]) ^ 2 *
    (Polynomial.C B' * X + Polynomial.C C') ^ 2).map (PadicInt.toZModPow m)
  have hB'_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B' := by
    rintro ⟨v, hv⟩; apply hb_not; dsimp only [B'] at hv; rw [pow_succ, mul_assoc] at hv
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hb'_eq := mul_left_cancel₀ (pow_ne_zero k hp0) hv
    obtain ⟨q, hq⟩ := dvd_pow_self (p : ℤ_[p]) (by omega : s ≠ 0)
    exact ⟨v - q * δ, by calc b = b' - (p : ℤ_[p]) ^ s * δ := by dsimp only [b']; ring
      _ = (p : ℤ_[p]) * (v - q * δ) := by rw [hb'_eq, hq]; ring⟩
  have hcongr : (quarticDiffSqPoly p 0 A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ (k + 1) * c)).map
      (PadicInt.toZModPow m) =
      (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow m) := by
    rw [← sub_eq_zero]; ext n; rw [coeff_sub, coeff_zero]
    rcases lt_or_ge n 3 with hn3 | hn3
    · have hc_lhs := coeff_quarticDiffSqPoly_map (PadicInt.toZModPow m) 0 A
        ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ (k + 1) * c)
      have hc_rhs := coeff_quarticDiffSqPoly_map (PadicInt.toZModPow m) 0 A' B' C'
      have hA' : A = A' + (p : ℤ_[p]) ^ (2 * k + 1 + s) * ε := by linear_combination hε
      interval_cases n
      · rw [hc_lhs.2.2, hc_rhs.2.2, sub_eq_zero, toZModPow_eq_iff_pow_dvd]
        exact ⟨ε * (A + A'), by dsimp only [C', m]; rw [hA', show 2 * k + 3 + s =
          2 + (2 * k + 1 + s) by omega, pow_add]; ring⟩
      · rw [hc_lhs.2.1, hc_rhs.2.1, sub_eq_zero, toZModPow_eq_iff_pow_dvd]
        exact ⟨2 * δ * c, by dsimp only [B', C', b', m]; rw [show 2 * k + 3 + s =
          2 + k + (k + 1) + s by omega, pow_add, pow_add, pow_add]; ring⟩
      · rw [hc_lhs.1, hc_rhs.1, sub_eq_zero, toZModPow_eq_iff_pow_dvd]
        rw [show (2 * ((p : ℤ_[p]) * A + 0) - (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ k * b) ^ 2) -
            (2 * ((p : ℤ_[p]) * A' + 0) - (p : ℤ_[p]) ^ 2 * B' ^ 2) =
            (p : ℤ_[p]) ^ (2 * k + 2 + s) * (2 * (ε + b * δ)) +
              (p : ℤ_[p]) ^ (2 * k + 2 + 2 * s) * δ ^ 2 by
          dsimp only [B', b']; rw [hA', show 2 * k + 2 + s = 1 + (2 * k + 1 + s) by omega,
            show 2 * k + 2 + 2 * s = 2 + k + k + s + s by omega]
          simp only [pow_add, pow_one]; ring]
        refine dvd_add ?_ (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) (by omega)) _)
        rw [show m = (2 * k + 2 + s) + 1 by omega, pow_succ]
        exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hεbδ 2)
    · rw [coeff_quarticDiffSqPoly_map_ge_three _ _ _ _ _ hn3,
        coeff_quarticDiffSqPoly_map_ge_three _ _ _ _ _ hn3, sub_self]
  refine ⟨Q₀, ⟨B', C', dvd_mul_right _ _, hB'_not, dvd_mul_right _ _, rfl, hcongr⟩, ?_⟩
  rintro Q ⟨B₁, C₁, _, _, _, rfl, hcongr₁⟩
  have hdiff : ∀ u v w : ℤ_[p], (quarticDiffSqPoly p 0 u v w).map (PadicInt.toZModPow m) =
      (quarticDiffSqPoly p 0 u 0 0).map (PadicInt.toZModPow m) - (Polynomial.C (p : ℤ_[p]) ^ 2 *
        (Polynomial.C v * X + Polynomial.C w) ^ 2).map (PadicInt.toZModPow m) := by
    intro u v w; rw [quarticDiffSqPoly_def, quarticDiffSqPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, map_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero]
  exact sub_right_inj.mp (by rw [← hdiff A' B₁ C₁, ← hcongr₁, hcongr, hdiff A' B' C'])

/-- Modular `A`-congruence in Case 2 at level `2 * k + 4`: for odd `p` with `p ∤ A ^ 2 - C ^ 2`,
`p ^ k ∣ B, B'`, `p ^ (k + 1) ∤ B`, `p ^ (k + 1) ∣ C, C'`, and congruence of
`quarticDiffSqPoly p 0` mod `p ^ (2 * k + 4)` imply `A ≡ A' (mod p ^ (2 * k + 2))`. -/
theorem claim5_part1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B C A' B' C' : ℤ_[p]}
    {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B) (hB' : (p : ℤ_[p]) ^ k ∣ B')
    (hB_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B)
    (hC : (p : ℤ_[p]) ^ (k + 1) ∣ C) (hC' : (p : ℤ_[p]) ^ (k + 1) ∣ C')
    (hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - C ^ 2))
    (hcongr : (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow (2 * k + 4)) =
      (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow (2 * k + 4))) :
    PadicInt.toZModPow (2 * k + 2) A = PadicInt.toZModPow (2 * k + 2) A' := by
  obtain ⟨b, rfl⟩ := hB; obtain ⟨b', rfl⟩ := hB'; obtain ⟨c, rfl⟩ := hC; obtain ⟨c', rfl⟩ := hC'
  have hC_k : (p : ℤ_[p]) ^ (k + 1) * c = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * c) := by
    rw [pow_succ, mul_assoc]
  have hC'_k : (p : ℤ_[p]) ^ (k + 1) * c' = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * c') := by
    rw [pow_succ, mul_assoc]
  obtain ⟨hc2, _, hc0⟩ := diffSq_congr_coeff_dvd rfl hC_k rfl hC'_k hcongr
  have hp_AA' : (p : ℤ_[p]) ∣ (A - A') :=
    (dvd_pow_self (p : ℤ_[p]) (by omega : 2 * k + 1 ≠ 0)).trans
      (pow_2k1_dvd_sub_of_diffSq_congr hp2 (by omega) hc2)
  exact pow_dvd_sub_A_case2_aux hp2 k 0 hp_AA' hAC (by simp) hc0

/-- Unique quadratic-square fiber in Case 2 at level `2 * k + 4`: if `p ^ k ∣ B`,
`p ^ (k + 1) ∤ B`, `p ^ (k + 1) ∣ C`, and `A ≡ A' (mod p ^ (2 * k + 2))`, there is a unique
`Q = p ^ 2 * (B' * X + C') ^ 2 (mod p ^ (2 * k + 4))` matching `quarticDiffSqPoly p 0 A B C`. -/
theorem claim5_part2 {p : ℕ} [Fact p.Prime] {A B C A' : ℤ_[p]}
    {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B) (hB_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B)
    (hC : (p : ℤ_[p]) ^ (k + 1) ∣ C)
    (hA : PadicInt.toZModPow (2 * k + 2) A = PadicInt.toZModPow (2 * k + 2) A') :
    ∃! Q : (ZMod (p ^ (2 * k + 4)))[X],
      ∃ B' C' : ℤ_[p],
        (p : ℤ_[p]) ^ k ∣ B' ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B' ∧ (p : ℤ_[p]) ^ (k + 1) ∣ C' ∧
        Q = (Polynomial.C (p : ℤ_[p]) ^ 2 *
          (Polynomial.C B' * X + Polynomial.C C') ^ 2).map (PadicInt.toZModPow (2 * k + 4)) ∧
        (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow (2 * k + 4)) =
          (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow (2 * k + 4)) :=
  claim56_part2_aux 1 le_rfl hB hB_not hC hA

/-- Modular `A`-congruence in Case 2 at level `2 * k + 5`: for odd `p` with `p ∤ A ^ 2 - C ^ 2`,
`p ^ k ∣ B, B'`, `p ^ (k + 1) ∤ B`, `p ^ (k + 1) ∣ C, C'`, and congruence of
`quarticDiffSqPoly p 0` mod `p ^ (2 * k + 5)` imply `A ≡ A' (mod p ^ (2 * k + 3))`. -/
theorem claim6_part1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B C A' B' C' : ℤ_[p]}
    {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B) (hB' : (p : ℤ_[p]) ^ k ∣ B')
    (hB_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B)
    (hC : (p : ℤ_[p]) ^ (k + 1) ∣ C) (hC' : (p : ℤ_[p]) ^ (k + 1) ∣ C')
    (hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - C ^ 2))
    (hcongr : (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow (2 * k + 5)) =
      (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow (2 * k + 5))) :
    PadicInt.toZModPow (2 * k + 3) A = PadicInt.toZModPow (2 * k + 3) A' := by
  have h2k2 : (p : ℤ_[p]) ^ (2 * k + 2) ∣ (A - A') := by
    rw [← toZModPow_eq_iff_pow_dvd]
    exact claim5_part1 hp2 hB hB' hB_not hC hC' hAC
      (map_toZModPow_of_le (by omega) hcongr)
  obtain ⟨b, rfl⟩ := hB; obtain ⟨b', rfl⟩ := hB'; obtain ⟨c, rfl⟩ := hC; obtain ⟨c', rfl⟩ := hC'
  have hb_not : ¬ (p : ℤ_[p]) ∣ b := fun ⟨v, hv⟩ ↦ hB_not ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
  have hC_k : (p : ℤ_[p]) ^ (k + 1) * c = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * c) := by
    rw [pow_succ, mul_assoc]
  have hC'_k : (p : ℤ_[p]) ^ (k + 1) * c' = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * c') := by
    rw [pow_succ, mul_assoc]
  obtain ⟨hc2, hc1, hc0⟩ := diffSq_congr_coeff_dvd rfl hC_k rfl hC'_k hcongr
  have hp_AA' : (p : ℤ_[p]) ∣ (A - A') :=
    (dvd_pow_self (p : ℤ_[p]) (by omega : 2 * k + 2 ≠ 0)).trans h2k2
  have hb_sq_dvd : (p : ℤ_[p]) ∣ (b ^ 2 - b' ^ 2) := by
    have h2pA : (p : ℤ_[p]) ^ (2 * k + 3) ∣ 2 * (p : ℤ_[p]) * (A - A') := by
      rw [show 2 * k + 3 = 1 + (2 * k + 2) by omega, pow_add, pow_one, mul_comm 2 (p : ℤ_[p]),
        mul_assoc]
      exact mul_dvd_mul_left (p : ℤ_[p]) (dvd_mul_of_dvd_right h2k2 2)
    have h2k3_b : (p : ℤ_[p]) ^ (2 * k + 3) ∣ (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2) := by
      rw [show (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2) = 2 * (p : ℤ_[p]) * (A - A') -
        (2 * (p : ℤ_[p]) * (A - A') - (p : ℤ_[p]) ^ (2 * k + 2) * (b ^ 2 - b' ^ 2)) by ring]
      exact dvd_sub h2pA ((pow_dvd_pow (p : ℤ_[p]) (by omega : 2 * k + 3 ≤ 2 * k + 5)).trans hc2)
    rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega] at h2k3_b
    simpa [pow_one] using pow_dvd_of_pow_add_dvd_mul (2 * k + 2) 1 h2k3_b
  have hb_sign := dvd_or_dvd_of_dvd_sub_sq hp2 1 (by simpa [pow_one] using hb_sq_dvd) hb_not
  have hbc_dvd : (p : ℤ_[p]) ^ 1 ∣ (b * c - b' * c') := by
    rw [show -2 * (p : ℤ_[p]) ^ (2 * k + 2) * (b * ((p : ℤ_[p]) * c) - b' * ((p : ℤ_[p]) * c')) =
      (p : ℤ_[p]) ^ (2 * k + 3) * (-2 * (b * c - b' * c')) by rw [pow_succ']; ring,
      show 2 * k + 5 = (2 * k + 3) + 2 by omega] at hc1
    rw [pow_one]
    exact (isUnit_two_padicInt hp2).neg.dvd_mul_left.mp
      ((dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans (pow_dvd_of_pow_add_dvd_mul (2 * k + 3) 2 hc1))
  exact pow_dvd_sub_A_case2_aux hp2 k 1 hp_AA' hAC
    (dvd_sq_sub_sq_of_dvd_mul_sub_mul 1 hbc_dvd hb_not hb_sign) hc0

/-- Unique quadratic-square fiber in Case 2 at level `2 * k + 5`: if `p ^ k ∣ B`,
`p ^ (k + 1) ∤ B`, `p ^ (k + 1) ∣ C`, and `A ≡ A' (mod p ^ (2 * k + 3))`, there is a unique
`Q = p ^ 2 * (B' * X + C') ^ 2 (mod p ^ (2 * k + 5))` matching `quarticDiffSqPoly p 0 A B C`. -/
theorem claim6_part2 {p : ℕ} [Fact p.Prime] {A B C A' : ℤ_[p]}
    {k : ℕ} (hB : (p : ℤ_[p]) ^ k ∣ B) (hB_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B)
    (hC : (p : ℤ_[p]) ^ (k + 1) ∣ C)
    (hA : PadicInt.toZModPow (2 * k + 3) A = PadicInt.toZModPow (2 * k + 3) A') :
    ∃! Q : (ZMod (p ^ (2 * k + 5)))[X],
      ∃ B' C' : ℤ_[p],
        (p : ℤ_[p]) ^ k ∣ B' ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B' ∧ (p : ℤ_[p]) ^ (k + 1) ∣ C' ∧
        Q = (Polynomial.C (p : ℤ_[p]) ^ 2 *
          (Polynomial.C B' * X + Polynomial.C C') ^ 2).map (PadicInt.toZModPow (2 * k + 5)) ∧
        (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow (2 * k + 5)) =
          (quarticDiffSqPoly p 0 A' B' C').map (PadicInt.toZModPow (2 * k + 5)) :=
  claim56_part2_aux 2 (by decide) hB hB_not hC hA

end ModularUniqueness

/-! ### 4. Quadratic-Square Residue Counting -/

section SquareResidueCounting

private theorem zmod_pow_isUnit_iff_not_dvd {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (z : ZMod (p ^ m)) :
    IsUnit z ↔ ¬ p ∣ z.val := by
  have hp : p.Prime := Fact.out
  have hne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < m), Nat.coprime_comm,
    hp.coprime_iff_not_dvd]

private theorem zmod_pow_isUnit_two {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsUnit (2 : ZMod (p ^ m)) := by
  have hp : p.Prime := Fact.out
  have h2p : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)).symm
  change IsUnit ((2 : ℕ) : ZMod (p ^ m))
  rw [ZMod.isUnit_iff_coprime]
  exact h2p.pow_right m

private theorem zmod_pow_isUnit_sub_or_add {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    {u v : ZMod (p ^ m)} (hu : IsUnit u) :
    IsUnit (u - v) ∨ IsUnit (u + v) := by
  have hp : p.Prime := Fact.out
  have hne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  by_contra hnot
  rw [not_or, zmod_pow_isUnit_iff_not_dvd hm, zmod_pow_isUnit_iff_not_dvd hm, not_not, not_not]
    at hnot
  have hdvd_sum : p ∣ (u - v).val + (u + v).val := dvd_add hnot.1 hnot.2
  have hcast : (((u - v).val + (u + v).val : ℕ) : ZMod (p ^ m)) = 2 * u := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  have hval : (2 * u).val = ((u - v).val + (u + v).val) % p ^ m := by
    rw [← hcast, ZMod.val_natCast]
  have hp_dvd_2u : p ∣ (2 * u).val :=
    hval ▸ (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mpr hdvd_sum
  exact (zmod_pow_isUnit_iff_not_dvd hm (2 * u)).mp ((zmod_pow_isUnit_two hp2).mul hu) hp_dvd_2u

private theorem zmod_pow_eq_or_eq_neg_of_sq_eq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) {u v : ZMod (p ^ m)} (hu : IsUnit u) (hsq : u ^ 2 = v ^ 2) :
    v = u ∨ v = -u := by
  have hmul : (u - v) * (u + v) = 0 := by linear_combination hsq
  rcases zmod_pow_isUnit_sub_or_add hp2 hm (v := v) hu with hsub | hadd
  · right; exact eq_neg_of_add_eq_zero_right (hsub.mul_left_cancel (by rw [mul_zero]; exact hmul))
  · left; exact (sub_eq_zero.mp (hadd.mul_right_cancel (by rw [zero_mul]; exact hmul))).symm

private theorem linear_sq_eq_iff {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    {x y : ZMod (p ^ m) × ZMod (p ^ m)} (hx : IsUnit x.1 ∨ IsUnit x.2)
    (hsq : (C x.1 * X + C x.2) ^ 2 = (C y.1 * X + C y.2) ^ 2) :
    y = x ∨ y = -x := by
  rcases x with ⟨b, c⟩; rcases y with ⟨b', c'⟩
  have hcoeff : ∀ u v : ZMod (p ^ m),
      (C u * X + C v) ^ 2 = C (u ^ 2) * X ^ 2 + C (2 * u * v) * X + C (v ^ 2) := fun u v ↦ by
    calc (C u * X + C v) ^ 2
        = C u ^ 2 * X ^ 2 + (C u * C v + C u * C v) * X + C v ^ 2 := by ring
      _ = C (u ^ 2) * X ^ 2 + C (2 * u * v) * X + C (v ^ 2) := by
          rw [← C_pow, ← C_pow, ← C_mul, ← C_add, ← two_mul, mul_assoc]
  rw [hcoeff b c, hcoeff b' c'] at hsq
  have hb2 : b ^ 2 = b' ^ 2 := by
    have h := congrArg (fun q : (ZMod (p ^ m))[X] ↦ q.coeff 2) hsq
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h; norm_num at h; exact h
  have hbc : 2 * b * c = 2 * b' * c' := by
    have h := congrArg (fun q : (ZMod (p ^ m))[X] ↦ q.coeff 1) hsq
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h; norm_num at h; exact h
  have hc2 : c ^ 2 = c' ^ 2 := by
    have h := congrArg (fun q : (ZMod (p ^ m))[X] ↦ q.coeff 0) hsq
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at h; norm_num at h; exact h
  have hbc' : b * c = b' * c' :=
    (zmod_pow_isUnit_two hp2).mul_left_cancel (by linear_combination hbc)
  rcases hx with hb_u | hc_u
  · rcases zmod_pow_eq_or_eq_neg_of_sq_eq hp2 hm hb_u hb2 with rfl | rfl
    · exact Or.inl (Prod.ext rfl (hb_u.mul_left_cancel hbc').symm)
    · exact Or.inr (Prod.ext rfl (eq_neg_of_add_eq_zero_right (hb_u.mul_left_cancel
        (by calc b * (c + c') = b * c + b * c' := mul_add b c c'
          _ = -b * c' + b * c' := by rw [hbc']
          _ = b * 0 := by ring))))
  · rcases zmod_pow_eq_or_eq_neg_of_sq_eq hp2 hm hc_u hc2 with rfl | rfl
    · exact Or.inl (Prod.ext (hc_u.mul_right_cancel hbc').symm rfl)
    · exact Or.inr (Prod.ext (eq_neg_of_add_eq_zero_right (hc_u.mul_right_cancel
        (by calc (b + b') * c = b * c + b' * c := add_mul b b' c
          _ = b' * -c + b' * c := by rw [hbc']
          _ = 0 * c := by ring))) rfl)

private theorem card_eq_two_mul_image_linear_sq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (S : Finset (ZMod (p ^ m) × ZMod (p ^ m)))
    (hneg : ∀ x ∈ S, -x ∈ S) (hunit : ∀ x ∈ S, IsUnit x.1 ∨ IsUnit x.2) :
    S.card =
      (S.image fun x : ZMod (p ^ m) × ZMod (p ^ m) ↦ (C x.1 * X + C x.2) ^ 2).card * 2 := by
  have hp : p.Prime := Fact.out
  have hnt : Nontrivial (ZMod (p ^ m)) :=
    ZMod.nontrivial_iff.mpr (by have := Nat.one_lt_pow (by omega : m ≠ 0) hp.one_lt; omega)
  let f : ZMod (p ^ m) × ZMod (p ^ m) → (ZMod (p ^ m))[X] := fun x ↦ (C x.1 * X + C x.2) ^ 2
  have hf_neg : ∀ x : ZMod (p ^ m) × ZMod (p ^ m), f (-x) = f x := fun x ↦ by
    dsimp only [f]; simp only [Prod.fst_neg, Prod.snd_neg, map_neg]; ring
  have hne_neg : ∀ x ∈ S, x ≠ -x := by
    intro x hx heq
    have h0_of : ∀ z : ZMod (p ^ m), z = -z → z = 0 := fun z hz ↦
      (zmod_pow_isUnit_two hp2).mul_left_cancel
        (by calc 2 * z = z + z := two_mul z
          _ = z + -z := by rw [← hz]
          _ = 2 * 0 := by ring)
    rcases hunit x hx with hu | hu <;>
      simp [h0_of x.1 (congrArg Prod.fst heq), h0_of x.2 (congrArg Prod.snd heq)] at hu
  have hfib : ∀ q ∈ S.image f, (S.filter fun y ↦ f y = q).card = 2 := by
    intro q hq; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    have hset : (S.filter fun y ↦ f y = f x) = ({x, -x} : Finset _) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, hfy⟩ ↦ linear_sq_eq_iff hp2 hm (hunit x hx) hfy.symm,
        fun h ↦ h.elim (fun h ↦ h.symm ▸ ⟨hx, rfl⟩) (fun h ↦ h.symm ▸ ⟨hneg x hx, hf_neg x⟩)⟩
    rw [hset, Finset.card_pair (hne_neg x hx)]
  rw [Finset.card_eq_sum_card_fiberwise fun x hx ↦ Finset.mem_image_of_mem f hx,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- **2-to-1 fiber cardinality lemma for quadratic squares `(b, c) ↦ (C b * X + C c) ^ 2`**. -/
theorem card_image_linear_sq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (S : Finset (ZMod (p ^ m) × ZMod (p ^ m)))
    (hneg : ∀ x ∈ S, -x ∈ S) (hunit : ∀ x ∈ S, IsUnit x.1 ∨ IsUnit x.2) :
    (S.image fun x : ZMod (p ^ m) × ZMod (p ^ m) ↦ (C x.1 * X + C x.2) ^ 2).card = S.card / 2 := by
  have hmul := card_eq_two_mul_image_linear_sq hp2 hm S hneg hunit; omega

/-- Double of `card_image_linear_sq`: `2 * (S.image ...).card = S.card`. -/
theorem two_mul_card_image_linear_sq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (S : Finset (ZMod (p ^ m) × ZMod (p ^ m)))
    (hneg : ∀ x ∈ S, -x ∈ S) (hunit : ∀ x ∈ S, IsUnit x.1 ∨ IsUnit x.2) :
    2 * (S.image fun x : ZMod (p ^ m) × ZMod (p ^ m) ↦ (C x.1 * X + C x.2) ^ 2).card = S.card := by
  have hmul := card_eq_two_mul_image_linear_sq hp2 hm S hneg hunit; omega

private theorem card_filter_isUnit_zmod_pow {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) :
    ((Finset.univ : Finset (ZMod (p ^ r))).filter IsUnit).card = p ^ (r - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out; have hne : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hbij : ((Finset.univ : Finset (ZMod (p ^ r))).filter IsUnit).card =
      (Finset.univ : Finset (ZMod (p ^ r))ˣ).card :=
    Finset.card_bij (fun (z : ZMod (p ^ r)) hz ↦ (Finset.mem_filter.mp hz).2.unit)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ by simpa using congrArg Units.val heq)
      (fun u _ ↦ ⟨(u : ZMod (p ^ r)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by simp⟩)
  rw [hbij, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega : 0 < r)]

private theorem card_filter_p_dvd_zmod_pow {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) :
    ((Finset.univ : Finset (ZMod (p ^ r))).filter fun y : ZMod (p ^ r) ↦ p ∣ y.val).card =
      p ^ (r - 1) := by
  have hp : p.Prime := Fact.out; have hne : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hpr_eq : p ^ r = p * p ^ (r - 1) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
  have himg : ((Finset.univ : Finset (ZMod (p ^ r))).filter fun y : ZMod (p ^ r) ↦ p ∣ y.val) =
      (Finset.range (p ^ (r - 1))).image fun k : ℕ ↦ (p : ZMod (p ^ r)) * k := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      have hk_lt : k < p ^ (r - 1) := by
        have hy := y.val_lt; rw [hk, hpr_eq] at hy; exact Nat.lt_of_mul_lt_mul_left hy
      refine ⟨k, hk_lt, ?_⟩
      conv_rhs => rw [← ZMod.natCast_zmod_val y, hk, Nat.cast_mul]
    · rintro ⟨k, hk, rfl⟩
      have hlt : p * k < p ^ r := by rw [hpr_eq]; exact Nat.mul_lt_mul_left hp.pos |>.mpr hk
      rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right p k
  rw [himg, Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    have h1 : p * k₁ < p ^ r := by rw [hpr_eq]; exact Nat.mul_lt_mul_left hp.pos |>.mpr hk₁
    have h2 : p * k₂ < p ^ r := by rw [hpr_eq]; exact Nat.mul_lt_mul_left hp.pos |>.mpr hk₂
    have hval := congrArg ZMod.val heq
    dsimp only at hval
    rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.val_natCast_of_lt h1,
      ZMod.val_natCast_of_lt h2] at hval
    exact Nat.mul_left_cancel hp.pos hval

/-- **Square-residue count for `DoubleQuadratics` (`(p ^ 2 - 1) / 2`)** over `ZMod (p ^ 1)`. -/
theorem card_image_linear_sq_nonzero_pow_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (((Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).erase (0, 0)).image
      fun x : ZMod (p ^ 1) × ZMod (p ^ 1) ↦ (C x.1 * X + C x.2) ^ 2).card =
      (p ^ 2 - 1) / 2 := by
  have hp : p.Prime := Fact.out
  let S : Finset (ZMod (p ^ 1) × ZMod (p ^ 1)) := Finset.univ.erase (0, 0)
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun h0 ↦ (Finset.mem_erase.mp hx).1 (neg_eq_zero.mp h0), Finset.mem_univ _⟩
  have hunit : ∀ x ∈ S, IsUnit x.1 ∨ IsUnit x.2 := by
    intro x hx
    have hnot0 : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra h; push Not at h; exact (Finset.mem_erase.mp hx).1 (Prod.ext h.1 h.2)
    have hpow1 : ∀ z : ZMod (p ^ 1), z ≠ 0 → IsUnit z := fun z hz ↦
      (zmod_pow_isUnit_iff_not_dvd le_rfl z).mpr fun hdvd ↦ hz (by
        rw [← ZMod.natCast_zmod_val z,
          Nat.eq_zero_of_dvd_of_lt hdvd (by simpa using z.val_lt), Nat.cast_zero])
    exact hnot0.imp (hpow1 x.1) (hpow1 x.2)
  have hcard : S.card = p ^ 2 - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, pow_one, sq]
  rw [card_image_linear_sq hp2 le_rfl S hneg hunit, hcard]

/-- **Square-residue count for `DoubleQuadratics` (`(p ^ 2 - 1) / 2`)** over `ZMod p`. -/
theorem card_image_linear_sq_nonzero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (((Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0)).image
      fun x : ZMod p × ZMod p ↦ (C x.1 * X + C x.2) ^ 2).card =
      (p ^ 2 - 1) / 2 := by
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have himg : ((Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0)).image
      (fun x : ZMod p × ZMod p ↦ (C x.1 * X + C x.2) ^ 2) =
      (((Finset.univ : Finset (ZMod (p ^ 1) × ZMod (p ^ 1))).erase (0, 0)).image
        fun x : ZMod (p ^ 1) × ZMod (p ^ 1) ↦ (C x.1 * X + C x.2) ^ 2).image
          (Polynomial.map e.toRingHom) := by
    ext q; rw [Finset.mem_image, Finset.mem_image]; constructor
    · rintro ⟨⟨b, c⟩, hbc, rfl⟩
      exact ⟨(C (e.symm b) * X + C (e.symm c)) ^ 2, Finset.mem_image.mpr ⟨⟨e.symm b, e.symm c⟩,
        Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp hbc).1 (Prod.ext (e.symm.injective
          (by simpa using congrArg Prod.fst h0)) (e.symm.injective
            (by simpa using congrArg Prod.snd h0))), Finset.mem_univ _⟩, rfl⟩,
        by simp [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul]⟩
    · rintro ⟨q₀, hq₀, rfl⟩; obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp hq₀
      exact ⟨⟨e b, e c⟩, Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp hbc).1 (Prod.ext
        (e.injective (by simpa using congrArg Prod.fst h0))
        (e.injective (by simpa using congrArg Prod.snd h0))), Finset.mem_univ _⟩,
        by simp [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul]⟩
  rw [himg, Finset.card_image_of_injective _ (Polynomial.map_injective e.toRingHom e.injective)]
  exact card_image_linear_sq_nonzero_pow_one p hp2

/-- General Case 1 square-residue count over `ZMod (p ^ r)` (`1 ≤ r`). -/
theorem card_image_linear_sq_unit_snd (p r : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hr : 1 ≤ r) :
    (((Finset.univ : Finset (ZMod (p ^ r))) ×ˢ
        ((Finset.univ : Finset (ZMod (p ^ r))).filter IsUnit)).image
      fun x : ZMod (p ^ r) × ZMod (p ^ r) ↦ (C x.1 * X + C x.2) ^ 2).card =
      p ^ (2 * r - 1) * (p - 1) / 2 := by
  have hp : p.Prime := Fact.out; have hne : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let S := (Finset.univ : Finset (ZMod (p ^ r))) ×ˢ
    ((Finset.univ : Finset (ZMod (p ^ r))).filter IsUnit)
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    rw [Finset.mem_product, Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, Finset.mem_univ _, hx.2.2.neg⟩
  rw [card_image_linear_sq hp2 hr S hneg (fun x hx ↦
      Or.inr (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2),
    Finset.card_product, Finset.card_univ, ZMod.card, card_filter_isUnit_zmod_pow hr,
    ← mul_assoc, ← pow_add, show r + (r - 1) = 2 * r - 1 by omega]

/-- **Square-residue count for `SlopeHalfQuartics`, Case 1 at `m = 1` (`p * (p - 1) / 2`)**. -/
theorem card_image_linear_sq_case1_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (((Finset.univ : Finset (ZMod (p ^ 1))) ×ˢ
        ((Finset.univ : Finset (ZMod (p ^ 1))).filter IsUnit)).image
      fun x : ZMod (p ^ 1) × ZMod (p ^ 1) ↦ (C x.1 * X + C x.2) ^ 2).card =
      p * (p - 1) / 2 := by simpa using card_image_linear_sq_unit_snd p 1 hp2 le_rfl

/-- **Square-residue count for `SlopeHalfQuartics`, Case 1 at `m = 2` (`p ^ 3 * (p - 1) / 2`)**. -/
theorem card_image_linear_sq_case1_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (((Finset.univ : Finset (ZMod (p ^ 2))) ×ˢ
        ((Finset.univ : Finset (ZMod (p ^ 2))).filter IsUnit)).image
      fun x : ZMod (p ^ 2) × ZMod (p ^ 2) ↦ (C x.1 * X + C x.2) ^ 2).card =
      p ^ 3 * (p - 1) / 2 := by simpa using card_image_linear_sq_unit_snd p 2 hp2 (by decide)

/-- General Case 2 square-residue count over `ZMod (p ^ r)` (`1 ≤ r`). -/
theorem card_image_linear_sq_unit_fst_p_dvd_snd (p r : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 1 ≤ r) :
    ((((Finset.univ : Finset (ZMod (p ^ r))).filter IsUnit) ×ˢ
        ((Finset.univ : Finset (ZMod (p ^ r))).filter fun y : ZMod (p ^ r) ↦ p ∣ y.val)).image
      (fun x : ZMod (p ^ r) × ZMod (p ^ r) ↦ (C x.1 * X + C x.2) ^ 2)).card =
      p ^ (2 * r - 2) * (p - 1) / 2 := by
  have hp : p.Prime := Fact.out; have hne : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let S := ((Finset.univ : Finset (ZMod (p ^ r))).filter IsUnit) ×ˢ
    ((Finset.univ : Finset (ZMod (p ^ r))).filter fun y : ZMod (p ^ r) ↦ p ∣ y.val)
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hx ⊢
    refine ⟨⟨Finset.mem_univ _, hx.1.2.neg⟩, Finset.mem_univ _, ?_⟩
    have hnot_u : ¬ IsUnit (-x).2 := by
      rw [Prod.snd_neg, IsUnit.neg_iff, zmod_pow_isUnit_iff_not_dvd hr x.2, not_not]
      exact hx.2.2
    exact not_not.mp ((zmod_pow_isUnit_iff_not_dvd hr (-x).2).not.mp hnot_u)
  rw [card_image_linear_sq hp2 hr S hneg (fun x hx ↦
      Or.inl (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2),
    Finset.card_product, card_filter_isUnit_zmod_pow hr, card_filter_p_dvd_zmod_pow hr,
    mul_right_comm, ← pow_add, show (r - 1) + (r - 1) = 2 * r - 2 by omega]

/-- **Square-residue count for `SlopeHalfQuartics`, Case 2 at `m = 2` (`p ^ 2 * (p - 1) / 2`)**. -/
theorem card_image_linear_sq_case2_two (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((((Finset.univ : Finset (ZMod (p ^ 2))).filter IsUnit) ×ˢ
        ((Finset.univ : Finset (ZMod (p ^ 2))).filter fun y : ZMod (p ^ 2) ↦ p ∣ y.val)).image
      (fun x : ZMod (p ^ 2) × ZMod (p ^ 2) ↦ (C x.1 * X + C x.2) ^ 2)).card =
      p ^ 2 * (p - 1) / 2 := by
  simpa using card_image_linear_sq_unit_fst_p_dvd_snd p 2 hp2 (by decide)

/-- **Square-residue count for `SlopeHalfQuartics`, Case 2 at `m = 3` (`p ^ 4 * (p - 1) / 2`)**. -/
theorem card_image_linear_sq_case2_three (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((((Finset.univ : Finset (ZMod (p ^ 3))).filter IsUnit) ×ˢ
        ((Finset.univ : Finset (ZMod (p ^ 3))).filter fun y : ZMod (p ^ 3) ↦ p ∣ y.val)).image
      (fun x : ZMod (p ^ 3) × ZMod (p ^ 3) ↦ (C x.1 * X + C x.2) ^ 2)).card =
      p ^ 4 * (p - 1) / 2 := by
  simpa using card_image_linear_sq_unit_fst_p_dvd_snd p 3 hp2 (by decide)

end SquareResidueCounting

end Papers.arxiv_2408_10534
