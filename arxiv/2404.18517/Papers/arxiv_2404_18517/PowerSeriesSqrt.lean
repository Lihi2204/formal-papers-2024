module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joanna N. Chen, Sergey Kitaev, and Philip B.
Zhang, "Distributions of statistics on separable permutations", arXiv:2404.18517v1,
https://arxiv.org/abs/2404.18517v1.
Original paper copyright (c) 2024 Joanna N. Chen, Sergey Kitaev, and Philip B. Zhang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Formal Square Roots and Nested-Radical Generating Series for Separable Permutations

Formal power-series square-root infrastructure and nested-radical generating-function identities
for `arXiv:2404.18517v1` under standard Lean axioms. Over any commutative `ℚ`-algebra `R`, we
define the constant-term-`1` formal square root `unitSqrt`, evaluate `√(X^2 - 6 X + 1)` via
`Nat.largeSchroderSeries`, and solve the single-statistic quadratic functional equation in `R⟦X⟧`
and `LaurentSeries K`.

## Main declarations
- `unitSqrt`, `unitSqrt_def`, `constantCoeff_unitSqrt`, `unitSqrt_sq`, `coeff_one_unitSqrt`,
  `map_unitSqrt`, `eq_unitSqrt_of_sq_eq`.
- `schroderDiscr`, `unitSqrt_schroderDiscr_eq`, `X_mul_map_largeSchroderSeries`,
  `X_add_half_mul_X_mul_map_largeSchroderSeries_sub_X`,
  `coeff_one_two_mul_unitSqrt_schroderDiscr_sub`.
- `sepStatRadicand`, `sepStatRadicalNum`, `sepStatRadicalDen`,
  `sepStatRadicalDen_mul_eq_sepStatRadicalNum`, `sepStatRadicalDen_mul_eq_sepStatRadicalNum_iff`,
  `coe_eq_sepStatRadicalNum_div_sepStatRadicalDen`,
  `coe_eq_sepStatRadicalNum_div_sepStatRadicalDen_iff`.

## Source correspondence
- Section 1.1 (generating series for `S(t)`): `unitSqrt_schroderDiscr_eq`,
  `X_mul_map_largeSchroderSeries`.
- Section 1.1 (generating series for `I(t)`): `X_add_half_mul_X_mul_map_largeSchroderSeries_sub_X`.
- Theorem 5 and Section 2.2 (quadratic equation for `S(t, y)`): `sepStatRadicand`,
  `sepStatRadicalNum`, `sepStatRadicalDen`, `sepStatRadicalDen_mul_eq_sepStatRadicalNum`,
  `coe_eq_sepStatRadicalNum_div_sepStatRadicalDen`.
-/

@[expose] public section

open scoped PowerSeries
open PowerSeries

namespace Papers.arxiv_2404_18517

section Helpers
private lemma constantCoeff_sub_C_constantCoeff {R : Type*} [CommRing R] (f : R⟦X⟧) :
    constantCoeff (f - C (constantCoeff f)) = 0 := by rw [map_sub, constantCoeff_C, sub_self]

private lemma hasSubst_sub_C_constantCoeff {R : Type*} [CommRing R] (f : R⟦X⟧) :
    HasSubst (f - C (constantCoeff f)) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_sub_C_constantCoeff f)

private lemma natCast_ne_zero_of_ratAlgebra {A : Type*} [CommRing A] [Algebra ℚ A] [Nontrivial A]
    {n : ℕ} (hn : n ≠ 0) (h : (n : A) = 0) : False := by
  have h1 : (1 : A) = (n : A) * algebraMap ℚ A (n : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ A) n, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
      map_one]
  rw [h, zero_mul] at h1; exact one_ne_zero h1

private lemma four_mul_C_quarter (R : Type*) [CommRing R] [Algebra ℚ R] :
    (4 : R⟦X⟧) * C (algebraMap ℚ R (1 / 4)) = 1 := by
  rw [← map_ofNat C 4, ← map_ofNat (algebraMap ℚ R) 4, ← map_mul, ← map_mul]; norm_num
end Helpers

section UnitSqrt
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Canonical formal square root of a power series `f : R⟦X⟧` normalized to constant
coefficient `1`, obtained by substituting `f - C (constantCoeff f)` into `(1 + X)^(1/2)`. -/
noncomputable def unitSqrt (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.subst (f - C (constantCoeff f)) (PowerSeries.binomialSeries R (1 / 2 : ℚ))

theorem unitSqrt_def (f : R⟦X⟧) : unitSqrt f =
    PowerSeries.subst (f - C (constantCoeff f)) (PowerSeries.binomialSeries R (1 / 2 : ℚ)) := rfl

@[simp, grind =] theorem constantCoeff_unitSqrt (f : R⟦X⟧) : constantCoeff (unitSqrt f) = 1 := by
  have h0 : MvPowerSeries.constantCoeff (f - C (constantCoeff f)) = 0 :=
    constantCoeff_sub_C_constantCoeff f
  change MvPowerSeries.constantCoeff (unitSqrt f) = 1
  rw [unitSqrt_def, constantCoeff_subst_of_constantCoeff_zero h0]; simp

@[simp, grind =] theorem unitSqrt_C (r : R) : unitSqrt (C r) = 1 := by
  rw [unitSqrt_def, constantCoeff_C, sub_self, subst_zero_eq_C_constantCoeff]; simp

@[simp, grind =] theorem unitSqrt_one : unitSqrt (1 : R⟦X⟧) = 1 := by simpa using unitSqrt_C (1 : R)

/-- For any power series `f : R⟦X⟧` with `constantCoeff f = 1`, `(unitSqrt f)^2 = f`. -/
theorem unitSqrt_sq {f : R⟦X⟧} (hf : constantCoeff f = 1) : unitSqrt f ^ 2 = f := by
  have ha := hasSubst_sub_C_constantCoeff f
  have hbin : (PowerSeries.binomialSeries R (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
      binomialSeries_nat, pow_one]
  rw [unitSqrt_def, ← subst_pow ha, hbin, subst_add ha, ← map_one C, subst_C, subst_X ha, hf,
    map_one]
  change 1 + (f - 1) = f; abel

/-- Linear coefficient of `unitSqrt f`: `[X^1] (unitSqrt f) = (1 / 2) * [X^1] f`. -/
theorem coeff_one_unitSqrt (f : R⟦X⟧) :
    coeff 1 (unitSqrt f) = algebraMap ℚ R (1 / 2) * coeff 1 f := by
  set a : R⟦X⟧ := f - C (constantCoeff f)
  have ha0 : constantCoeff a = 0 := constantCoeff_sub_C_constantCoeff f
  rw [unitSqrt_def, coeff_subst' (HasSubst.of_constantCoeff_zero' ha0), finsum_eq_single _ 1]
  · simp [a, Algebra.algebraMap_eq_smul_one, smul_eq_mul]
  · rintro (_ | _ | d) hd
    · simp
    · exact absurd rfl hd
    · rw [(X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ha0) (d + 2))) 1 (by lia),
        smul_zero]

/-- Naturality of `unitSqrt` under any ring homomorphism between `ℚ`-algebras. -/
theorem map_unitSqrt {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S) (f : R⟦X⟧) :
    (unitSqrt f).map φ = unitSqrt (f.map φ) := by
  have hrat : φ.comp (algebraMap ℚ R) = algebraMap ℚ S := RingHom.ext_rat _ _
  have hbin : (binomialSeries R (1 / 2 : ℚ)).map φ = binomialSeries S (1 / 2 : ℚ) := by
    ext n; simp only [coeff_map, binomialSeries_coeff, ← Algebra.algebraMap_eq_smul_one]
    exact RingHom.congr_fun hrat _
  have harg : MvPowerSeries.map φ (f - C (constantCoeff f)) =
      f.map φ - C (constantCoeff (f.map φ)) := by
    change PowerSeries.map φ (f - C (constantCoeff f)) = _
    rw [map_sub, map_C, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map]
  exact (PowerSeries.map_subst (hasSubst_sub_C_constantCoeff f)
    (h := φ) (binomialSeries R (1 / 2 : ℚ))).trans (by rw [hbin, harg, ← unitSqrt_def])
end UnitSqrt

section UnitSqrtDomain
variable {R : Type*} [CommRing R] [Algebra ℚ R] [IsDomain R]

/-- Uniqueness of the formal square root with constant coefficient `1` over an integral domain
`ℚ`-algebra: if `constantCoeff g = 1` and `g ^ 2 = f`, then `g = unitSqrt f`. -/
theorem eq_unitSqrt_of_sq_eq {f g : R⟦X⟧} (hg : constantCoeff g = 1) (hsq : g ^ 2 = f) :
    g = unitSqrt f := by
  have hf : constantCoeff f = 1 := by rw [← hsq, map_pow, hg, one_pow]
  rcases mul_eq_zero.mp (show (g - unitSqrt f) * (g + unitSqrt f) = 0 by
    linear_combination hsq - unitSqrt_sq hf) with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hc : constantCoeff (g + unitSqrt f) = 0 := by rw [hadd, map_zero]
    rw [map_add, hg, constantCoeff_unitSqrt, one_add_one_eq_two] at hc
    exact natCast_ne_zero_of_ratAlgebra (n := 2) (by decide) (by simpa using hc)

@[simp, grind =] theorem unitSqrt_sq_cancel {g : R⟦X⟧} (hg : constantCoeff g = 1) :
    unitSqrt (g ^ 2) = g := (eq_unitSqrt_of_sq_eq hg rfl).symm
end UnitSqrtDomain

section SchroderDiscr
/-- The Schröder quadratic discriminant `X^2 - 6 X + 1` in `R⟦X⟧`. -/
noncomputable def schroderDiscr (R : Type*) [CommRing R] : R⟦X⟧ := X ^ 2 - 6 * X + 1
theorem schroderDiscr_def (R : Type*) [CommRing R] : schroderDiscr R = X ^ 2 - 6 * X + 1 := rfl
@[simp, grind =] theorem constantCoeff_schroderDiscr (R : Type*) [CommRing R] :
    constantCoeff (schroderDiscr R) = 1 := by simp [schroderDiscr]
@[simp, grind =] theorem coeff_one_schroderDiscr (R : Type*) [CommRing R] :
    coeff 1 (schroderDiscr R) = -6 := by simp [schroderDiscr_def, sq, coeff_X]
@[simp, grind =] theorem map_schroderDiscr {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (schroderDiscr R).map φ = schroderDiscr S := by simp [schroderDiscr, map_ofNat]

/-- Denominator `2 (√(X^2 - 6 X + 1) - X - 1)` of the single-statistic generating series on
separable permutations. -/
noncomputable def sepStatRadicalDen (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  2 * (unitSqrt (schroderDiscr R) - X - 1)
theorem sepStatRadicalDen_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    sepStatRadicalDen R = 2 * (unitSqrt (schroderDiscr R) - X - 1) := rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal square root of `schroderDiscr R` squares to `X^2 - 6 X + 1`. -/
theorem unitSqrt_schroderDiscr_sq : unitSqrt (schroderDiscr R) ^ 2 = X ^ 2 - 6 * X + 1 :=
  unitSqrt_sq (constantCoeff_schroderDiscr R)

@[simp, grind =] theorem coeff_one_unitSqrt_schroderDiscr :
    coeff 1 (unitSqrt (schroderDiscr R)) = -3 := by
  rw [coeff_one_unitSqrt, coeff_one_schroderDiscr, ← map_ofNat (algebraMap ℚ R) 6, ← map_neg,
    ← map_mul, show (1 / 2 : ℚ) * (-6) = -3 by norm_num, map_neg, map_ofNat]

/-- Linear coefficient `[X^1] (2 (√(X^2 - 6 X + 1) - X - 1)) = -8`. -/
theorem coeff_one_two_mul_unitSqrt_schroderDiscr_sub :
    coeff 1 (2 * (unitSqrt (schroderDiscr R) - X - 1)) = -8 := by
  rw [← map_ofNat C 2, coeff_C_mul, map_sub, map_sub, coeff_one_unitSqrt_schroderDiscr,
    coeff_X, coeff_one, ite_eq_left rfl, ite_eq_right one_ne_zero]; norm_num

/-- Over a nontrivial `ℚ`-algebra, `2 (√(X^2 - 6 X + 1) - X - 1)` is nonzero in `R⟦X⟧`. -/
theorem two_mul_unitSqrt_schroderDiscr_sub_ne_zero [Nontrivial R] :
    2 * (unitSqrt (schroderDiscr R) - X - 1) ≠ 0 := fun h ↦
  natCast_ne_zero_of_ratAlgebra (n := 8) (by decide) (by
    have hc := congrArg (coeff 1) h
    rw [coeff_one_two_mul_unitSqrt_schroderDiscr_sub, map_zero, neg_eq_zero] at hc
    simpa using hc)

/-- Explicit generating-series evaluation `√(X^2 - 6 X + 1) = 1 - X - 2 X R(X)` in terms of
the large Schröder generating series `Nat.largeSchroderSeries`. -/
theorem unitSqrt_schroderDiscr_eq : unitSqrt (schroderDiscr R) =
    1 - X - 2 * X * PowerSeries.map (algebraMap ℚ R) Nat.largeSchroderSeries := by
  have hrat : unitSqrt (schroderDiscr ℚ) = 1 - X - 2 * X * Nat.largeSchroderSeries :=
    (eq_unitSqrt_of_sq_eq (by simp) (by
      rw [schroderDiscr_def]; linear_combination Nat.largeSchroderSeries_discriminant_eq)).symm
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  rw [map_unitSqrt, map_schroderDiscr] at hmap; simpa [map_ofNat] using hmap

/-- Closed-form radical expression `(1 - X - √(X^2 - 6 X + 1)) / 2` for `X R(X)`. -/
theorem X_mul_map_largeSchroderSeries :
    X * PowerSeries.map (algebraMap ℚ R) Nat.largeSchroderSeries =
      (1 - X - unitSqrt (schroderDiscr R)) * C (algebraMap ℚ R (1 / 2)) := by
  have hc2 : (2 : R⟦X⟧) * C (algebraMap ℚ R (1 / 2)) = 1 := by
    rw [← map_ofNat C 2, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_mul]; norm_num
  rw [unitSqrt_schroderDiscr_eq]
  linear_combination -X * PowerSeries.map (algebraMap ℚ R) Nat.largeSchroderSeries * hc2

/-- Closed-form radical expression `(1 + X - √(X^2 - 6 X + 1)) / 4` for the generating series
`X + (X R(X) - X) / 2` of irreducible separable permutations. -/
theorem X_add_half_mul_X_mul_map_largeSchroderSeries_sub_X :
    X + C (algebraMap ℚ R (1 / 2)) *
        (X * PowerSeries.map (algebraMap ℚ R) Nat.largeSchroderSeries - X) =
      (1 + X - unitSqrt (schroderDiscr R)) * C (algebraMap ℚ R (1 / 4)) := by
  have hq22 : C (algebraMap ℚ R (1 / 2)) * C (algebraMap ℚ R (1 / 2)) =
      C (algebraMap ℚ R (1 / 4)) := by rw [← map_mul, ← map_mul]; congr 2; norm_num
  have hq2 : C (algebraMap ℚ R (1 / 2)) = 2 * C (algebraMap ℚ R (1 / 4)) := by
    rw [← map_ofNat C 2, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_mul]; congr 2; norm_num
  rw [X_mul_map_largeSchroderSeries]
  linear_combination
    (1 - X - unitSqrt (schroderDiscr R)) * hq22 - X * hq2 - X * four_mul_C_quarter R

/-- Inner radicand `(-√(X^2 - 6 X + 1) / 4 - z X + X / 4 + 5 / 4)^2 + √(X^2 - 6 X + 1) - X - 1`
of the single-statistic generating series on separable permutations. -/
noncomputable def sepStatRadicand (z : R) : R⟦X⟧ :=
  (-C (algebraMap ℚ R (1 / 4)) * unitSqrt (schroderDiscr R) - C z * X +
    C (algebraMap ℚ R (1 / 4)) * X + C (algebraMap ℚ R (5 / 4))) ^ 2 +
    unitSqrt (schroderDiscr R) - X - 1

theorem sepStatRadicand_def (z : R) : sepStatRadicand z =
    (-C (algebraMap ℚ R (1 / 4)) * unitSqrt (schroderDiscr R) - C z * X +
      C (algebraMap ℚ R (1 / 4)) * X + C (algebraMap ℚ R (5 / 4))) ^ 2 +
      unitSqrt (schroderDiscr R) - X - 1 := rfl

@[simp, grind =] theorem constantCoeff_sepStatRadicand (z : R) :
    constantCoeff (sepStatRadicand z) = 1 := by
  rw [sepStatRadicand_def]
  simp only [map_sub, map_add, map_pow, map_mul, map_neg, constantCoeff_C,
    constantCoeff_unitSqrt, constantCoeff_X, map_one, mul_one, mul_zero, sub_zero, add_zero]
  have h1 : -algebraMap ℚ R (1 / 4) + algebraMap ℚ R (5 / 4) = 1 := by
    rw [← map_neg, ← map_add, show -(1 / 4 : ℚ) + 5 / 4 = 1 by norm_num, map_one]
  rw [h1, one_pow]; abel

/-- The formal square root of `sepStatRadicand z` squares back to `sepStatRadicand z`. -/
theorem unitSqrt_sepStatRadicand_sq (z : R) :
    unitSqrt (sepStatRadicand z) ^ 2 = sepStatRadicand z :=
  unitSqrt_sq (constantCoeff_sepStatRadicand z)

/-- Numerator `4 √(sepStatRadicand z) - √(X^2 - 6 X + 1) + 4 z X + X - 3` of the
single-statistic generating series on separable permutations. -/
noncomputable def sepStatRadicalNum (z : R) : R⟦X⟧ :=
  4 * unitSqrt (sepStatRadicand z) - unitSqrt (schroderDiscr R) + 4 * C z * X + X - 3

theorem sepStatRadicalNum_def (z : R) : sepStatRadicalNum z =
    4 * unitSqrt (sepStatRadicand z) - unitSqrt (schroderDiscr R) + 4 * C z * X + X - 3 := rfl

@[simp, grind =] theorem constantCoeff_sepStatRadicalNum (z : R) :
    constantCoeff (sepStatRadicalNum z) = 0 := by
  simp only [sepStatRadicalNum, map_sub, map_add, map_mul, map_ofNat, constantCoeff_unitSqrt,
    constantCoeff_C, constantCoeff_X, mul_one, mul_zero, add_zero]; norm_num

@[simp, grind =] theorem constantCoeff_sepStatRadicalDen :
    constantCoeff (sepStatRadicalDen R) = 0 := by simp [sepStatRadicalDen]
@[simp, grind =] theorem coeff_one_sepStatRadicalDen : coeff 1 (sepStatRadicalDen R) = -8 :=
  coeff_one_two_mul_unitSqrt_schroderDiscr_sub

/-- Over a nontrivial `ℚ`-algebra, `sepStatRadicalDen R` is nonzero in `R⟦X⟧`. -/
theorem sepStatRadicalDen_ne_zero [Nontrivial R] : sepStatRadicalDen R ≠ 0 :=
  two_mul_unitSqrt_schroderDiscr_sub_ne_zero

/-- Over a nontrivial `ℚ`-algebra, `(sepStatRadicalDen R : LaurentSeries R)` is nonzero. -/
theorem coe_sepStatRadicalDen_ne_zero [Nontrivial R] :
    (sepStatRadicalDen R : LaurentSeries R) ≠ 0 := by
  rw [← PowerSeries.coe_zero]; exact HahnSeries.ofPowerSeries_injective.ne sepStatRadicalDen_ne_zero

/-- Naturality of `sepStatRadicand` under any ring homomorphism between `ℚ`-algebras. -/
theorem map_sepStatRadicand {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S) (z : R) :
    (sepStatRadicand z).map φ = sepStatRadicand (φ z) := by simp [sepStatRadicand, map_unitSqrt]
/-- Naturality of `sepStatRadicalNum` under any ring homomorphism between `ℚ`-algebras. -/
theorem map_sepStatRadicalNum {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S) (z : R) :
    (sepStatRadicalNum z).map φ = sepStatRadicalNum (φ z) := by
  simp [sepStatRadicalNum, map_unitSqrt, map_sepStatRadicand, map_ofNat]
/-- Naturality of `sepStatRadicalDen` under any ring homomorphism between `ℚ`-algebras. -/
theorem map_sepStatRadicalDen {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S) :
    (sepStatRadicalDen R).map φ = sepStatRadicalDen S := by
  simp [sepStatRadicalDen, map_unitSqrt, map_ofNat]

/-- Any power series satisfying the single-statistic quadratic equation has zero constant term. -/
theorem constantCoeff_eq_zero_of_sepStatQuadratic {z : R} {S : R⟦X⟧}
    (hS : S = C z * X * (S + 1) +
      ((1 + X - unitSqrt (schroderDiscr R)) * C (algebraMap ℚ R (1 / 4))) * (S + 1) * S) :
    constantCoeff S = 0 := by simpa using congrArg constantCoeff hS

private lemma sixteen_mul_sepStatRadicand (z : R) : 16 * sepStatRadicand z =
    (unitSqrt (schroderDiscr R) - 4 * C z * X - X + 3) ^ 2 +
      16 * C z * X * (unitSqrt (schroderDiscr R) - X - 1) := by
  have hq5 : (4 : R⟦X⟧) * C (algebraMap ℚ R (5 / 4)) = 5 := by
    rw [← map_ofNat C 4, ← map_ofNat C 5, ← map_ofNat (algebraMap ℚ R) 4,
      ← map_ofNat (algebraMap ℚ R) 5, ← map_mul, ← map_mul]; congr 2; norm_num
  have hinner : 4 * (-C (algebraMap ℚ R (1 / 4)) * unitSqrt (schroderDiscr R) - C z * X +
      C (algebraMap ℚ R (1 / 4)) * X + C (algebraMap ℚ R (5 / 4))) =
        -unitSqrt (schroderDiscr R) - 4 * C z * X + X + 5 := by
    linear_combination (-unitSqrt (schroderDiscr R) + X) * four_mul_C_quarter R + hq5
  rw [sepStatRadicand_def]
  linear_combination (4 * (-C (algebraMap ℚ R (1 / 4)) * unitSqrt (schroderDiscr R) - C z * X +
    C (algebraMap ℚ R (1 / 4)) * X + C (algebraMap ℚ R (5 / 4))) +
    (-unitSqrt (schroderDiscr R) - 4 * C z * X + X + 5)) * hinner
end SchroderDiscr

section SepStatQuadraticSolver
variable {R : Type*} [CommRing R] [Algebra ℚ R] [IsDomain R]

/-- Cleared-denominator nested-radical solution in `R⟦X⟧` of the single-statistic quadratic
functional equation on separable permutations. -/
theorem sepStatRadicalDen_mul_eq_sepStatRadicalNum {z : R} {S : R⟦X⟧}
    (hS : S = C z * X * (S + 1) +
      ((1 + X - unitSqrt (schroderDiscr R)) * C (algebraMap ℚ R (1 / 4))) * (S + 1) * S) :
    sepStatRadicalDen R * S = sepStatRadicalNum z := by
  have hq4 := four_mul_C_quarter R
  have hquad : (unitSqrt (schroderDiscr R) - X - 1) * S ^ 2 +
      (unitSqrt (schroderDiscr R) - 4 * C z * X - X + 3) * S - 4 * C z * X = 0 := by
    linear_combination 4 * hS + (1 + X - unitSqrt (schroderDiscr R)) * (S + 1) * S * hq4
  set q4 : R⟦X⟧ := C (algebraMap ℚ R (1 / 4))
  set A : R⟦X⟧ := unitSqrt (schroderDiscr R) - X - 1
  set B : R⟦X⟧ := unitSqrt (schroderDiscr R) - 4 * C z * X - X + 3
  have hcomp : (2 * A * S + B) ^ 2 = B ^ 2 + 16 * C z * X * A := by linear_combination 4 * A * hquad
  have hrad16 : 16 * sepStatRadicand z = B ^ 2 + 16 * C z * X * A := sixteen_mul_sepStatRadicand z
  have hsq_cand : (q4 * (2 * A * S + B)) ^ 2 = sepStatRadicand z := by
    linear_combination q4 ^ 2 * hcomp - q4 ^ 2 * hrad16 + (4 * q4 + 1) * sepStatRadicand z * hq4
  have hc_cand : constantCoeff (q4 * (2 * A * S + B)) = 1 := by
    have hA0 : constantCoeff A = 0 := by simp [A]
    have hB4 : constantCoeff B = 4 := by
      simp only [B, map_add, map_sub, map_mul, map_ofNat, constantCoeff_unitSqrt,
        constantCoeff_C, constantCoeff_X, mul_zero, sub_zero]; norm_num
    rw [map_mul, constantCoeff_C, map_add, map_mul, map_mul, hA0, mul_zero, zero_mul, zero_add,
      hB4, ← map_ofNat (algebraMap ℚ R) 4, ← map_mul]; norm_num
  have h4eq : 2 * A * S + B = 4 * unitSqrt (sepStatRadicand z) := by
    linear_combination 4 * eq_unitSqrt_of_sq_eq hc_cand hsq_cand - (2 * A * S + B) * hq4
  dsimp [A, B] at h4eq; rw [sepStatRadicalDen_def, sepStatRadicalNum_def]; linear_combination h4eq

/-- Over an integral domain `ℚ`-algebra, `sepStatRadicalDen R * S = sepStatRadicalNum z` holds if
and only if `S` satisfies the single-statistic quadratic functional equation. -/
theorem sepStatRadicalDen_mul_eq_sepStatRadicalNum_iff {z : R} {S : R⟦X⟧} :
    sepStatRadicalDen R * S = sepStatRadicalNum z ↔
      S = C z * X * (S + 1) +
        ((1 + X - unitSqrt (schroderDiscr R)) * C (algebraMap ℚ R (1 / 4))) * (S + 1) * S := by
  refine ⟨fun hden ↦ ?_, sepStatRadicalDen_mul_eq_sepStatRadicalNum⟩
  have hq4 := four_mul_C_quarter R
  have hlin0 : 2 * (unitSqrt (schroderDiscr R) - X - 1) * S +
      (unitSqrt (schroderDiscr R) - 4 * C z * X - X + 3) = 4 * unitSqrt (sepStatRadicand z) := by
    rw [sepStatRadicalDen_def, sepStatRadicalNum_def] at hden; linear_combination hden
  set A : R⟦X⟧ := unitSqrt (schroderDiscr R) - X - 1
  set B : R⟦X⟧ := unitSqrt (schroderDiscr R) - 4 * C z * X - X + 3
  have hlin : 2 * A * S + B = 4 * unitSqrt (sepStatRadicand z) := hlin0
  have hprod : 2 * (2 * A) * (A * S ^ 2 + B * S - 4 * C z * X) = 0 := by
    linear_combination (2 * A * S + B + 4 * unitSqrt (sepStatRadicand z)) * hlin +
      16 * unitSqrt_sepStatRadicand_sq z + sixteen_mul_sepStatRadicand z
  have h2ne : (2 : R⟦X⟧) ≠ 0 := fun h2 ↦ natCast_ne_zero_of_ratAlgebra (n := 2) (by decide)
    (by simpa [map_ofNat] using congrArg constantCoeff h2)
  have hquad : A * S ^ 2 + B * S - 4 * C z * X = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h2ne sepStatRadicalDen_ne_zero)
  dsimp [A, B] at hquad
  linear_combination C (algebraMap ℚ R (1 / 4)) * hquad - (S - C z * X * (S + 1)) * hq4
end SepStatQuadraticSolver

section SepStatLaurent
variable {K : Type*} [Field K] [CharZero K]

/-- Over any characteristic-zero field `K`, a formal power series `S : K⟦X⟧` satisfying the
single-statistic quadratic functional equation equals the nested-radical fraction
`sepStatRadicalNum z / sepStatRadicalDen K` in `LaurentSeries K`. -/
theorem coe_eq_sepStatRadicalNum_div_sepStatRadicalDen (z : K) {S : K⟦X⟧}
    (hS : S = C z * X * (S + 1) +
      ((1 + X - unitSqrt (schroderDiscr K)) * C (algebraMap ℚ K (1 / 4))) * (S + 1) * S) :
    (S : LaurentSeries K) =
      (sepStatRadicalNum z : LaurentSeries K) / (sepStatRadicalDen K : LaurentSeries K) := by
  rw [eq_div_iff coe_sepStatRadicalDen_ne_zero, mul_comm, ← PowerSeries.coe_mul,
    sepStatRadicalDen_mul_eq_sepStatRadicalNum hS]

/-- Over any characteristic-zero field `K`, a formal power series `S : K⟦X⟧` coerces to
`sepStatRadicalNum z / sepStatRadicalDen K` in `LaurentSeries K` if and only if `S` satisfies
the single-statistic quadratic functional equation. -/
theorem coe_eq_sepStatRadicalNum_div_sepStatRadicalDen_iff (z : K) {S : K⟦X⟧} :
    (S : LaurentSeries K) =
        (sepStatRadicalNum z : LaurentSeries K) / (sepStatRadicalDen K : LaurentSeries K) ↔
      S = C z * X * (S + 1) +
        ((1 + X - unitSqrt (schroderDiscr K)) * C (algebraMap ℚ K (1 / 4))) * (S + 1) * S := by
  rw [eq_div_iff coe_sepStatRadicalDen_ne_zero, mul_comm, ← PowerSeries.coe_mul,
    HahnSeries.ofPowerSeries_injective.eq_iff, sepStatRadicalDen_mul_eq_sepStatRadicalNum_iff]
end SepStatLaurent

end Papers.arxiv_2404_18517
