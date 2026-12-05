module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2408_10331.CyclotomicIdentities

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Formal Power-Series `(1 - X^d)` Units and Linear-Coefficient Lemma

This module constructs the formal power-series `(1 - X^d)` unit machinery in `(PowerSeries ℤ)ˣ`
for detecting negative coefficients in products of cyclotomic polynomials, reusing the canonical
carriers `PowerSeries.oneSubXPowUnit` (`PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic`)
and `Multiset.eq_of_prod_map_one_sub_X_pow_eq` (`TauCeti.RingTheory.PowerSeries.ProdOneSubXPow`),
in Lean with standard axioms, following Yikai Chao, Josh Gabel, Carlye Larson, and George David
Nasr, *Revisiting Dice Relabeling using Cyclotomic Polynomials* (`arXiv:2408.10331v2`).

## Main declarations

* `Papers.arxiv_2408_10331.polyToPowerSeries`,
  `Papers.arxiv_2408_10331.coeff_val_inv_oneSubXPowUnit`,
  `Papers.arxiv_2408_10331.constantCoeff_val_inv_oneSubXPowUnit`,
  `Papers.arxiv_2408_10331.one_sub_X_pow_mul_val_inv_oneSubXPowUnit`: canonical embedding
  `ℤ[X] →+* ℤ⟦X⟧` and coefficient/inverse lemmas for `(PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹`.
* `Papers.arxiv_2408_10331.polyToPowerSeries_cyclotomic_prime`,
  `Papers.arxiv_2408_10331.polyToPowerSeries_cyclotomic_prime_sq`,
  `Papers.arxiv_2408_10331.polyToPowerSeries_cyclotomic_mul_primes`,
  `Papers.arxiv_2408_10331.polyToPowerSeries_cyclotomic_sq_mul_prime`,
  `Papers.arxiv_2408_10331.polyToPowerSeries_cyclotomic_mul_three_primes`,
  `Papers.arxiv_2408_10331.polyToPowerSeries_cyclotomic_eq_prod_moebius`: explicit and
  Möbius-inversion representations of cyclotomic polynomials in `(PowerSeries ℤ)ˣ`.
* `Papers.arxiv_2408_10331.coeff_one_prod_oneSubXPowUnit_zpow`,
  `Papers.arxiv_2408_10331.coeff_one_prod_Finset_oneSubXPowUnit_zpow`,
  `Papers.arxiv_2408_10331.coeff_one_prod_oneSubXPowUnit_zpow_neg`: exact linear coefficient
  `[X^1]` of `∏_{i ∈ S} (1 - X^{d(i)})^{m(i)}` and negativity criterion.
* `Papers.arxiv_2408_10331.prod_oneSubXPowUnit_zpow_injective`: exponent uniqueness for products
  of `(1 - X^d)^{a(d)}` over finite sets of positive integers.

## Source correspondence

* Section 3, Equation `\label{eq:prod_roots}` and series expansions:
  `polyToPowerSeries`, `coeff_val_inv_oneSubXPowUnit`, `one_sub_X_pow_mul_val_inv_oneSubXPowUnit`,
  `polyToPowerSeries_cyclotomic_eq_prod_moebius`, `prod_oneSubXPowUnit_zpow_injective`.
* Lemma 4.1: `coeff_one_prod_oneSubXPowUnit_zpow`,
  `coeff_one_prod_Finset_oneSubXPowUnit_zpow`, `coeff_one_prod_oneSubXPowUnit_zpow_neg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_10331

/-- The natural ring homomorphism embedding `Polynomial ℤ` into `PowerSeries ℤ`. -/
def polyToPowerSeries : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom

theorem polyToPowerSeries_def :
    polyToPowerSeries = (Polynomial.coeToPowerSeries.ringHom : Polynomial ℤ →+* PowerSeries ℤ) :=
  by rfl

@[simp, grind =] theorem coeff_polyToPowerSeries (P : Polynomial ℤ) (j : ℕ) :
    PowerSeries.coeff j (polyToPowerSeries P) = P.coeff j := Polynomial.coeff_coe P j

@[simp] theorem polyToPowerSeries_X : polyToPowerSeries Polynomial.X = PowerSeries.X :=
  Polynomial.coe_X

theorem polyToPowerSeries_C (a : ℤ) :
    polyToPowerSeries (Polynomial.C a) = PowerSeries.C a := Polynomial.coe_C a

/-- Embedding `Polynomial ℤ` into `PowerSeries ℤ` is injective. -/
theorem polyToPowerSeries_injective : Function.Injective polyToPowerSeries :=
  Polynomial.coe_injective ℤ

/-- For `d ≠ 0`, the `n`-th coefficient of `(PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹` is `1` when
`d ∣ n` and `0` otherwise. -/
theorem coeff_val_inv_oneSubXPowUnit {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    PowerSeries.coeff n
        (((PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      if d ∣ n then 1 else 0 := by
  rw [PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.coeff_expand]
  simp

/-- For `d ≠ 0`, `(PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹` has constant coefficient `1`. -/
theorem constantCoeff_val_inv_oneSubXPowUnit {d : ℕ} (hd : d ≠ 0) :
    PowerSeries.constantCoeff
        (((PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  simp

/-- For `d ≠ 0`, multiplying `1 - X^d` by `(PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹` gives `1`. -/
theorem one_sub_X_pow_mul_val_inv_oneSubXPowUnit {d : ℕ} (hd : d ≠ 0) :
    (1 - PowerSeries.X ^ d) *
        (((PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  rw [← PowerSeries.val_oneSubXPowUnit (R := ℤ) d hd, ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

private lemma polyToPowerSeries_one_sub_X_pow {d : ℕ} (hd : d ≠ 0) :
    polyToPowerSeries (1 - Polynomial.X ^ d) = (PowerSeries.oneSubXPowUnit ℤ d hd).val := by
  rw [map_sub, map_one, map_pow, polyToPowerSeries_X, PowerSeries.val_oneSubXPowUnit]

private lemma eq_val_mul_inv_of_mul_val_eq {P : Polynomial ℤ} {u v : (PowerSeries ℤ)ˣ}
    (h : polyToPowerSeries P * v.val = u.val) :
    polyToPowerSeries P = (u * v⁻¹).val := by
  calc
    polyToPowerSeries P = polyToPowerSeries P * (v.val * (v⁻¹).val) := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (polyToPowerSeries P * v.val) * (v⁻¹).val := by ring
    _ = (u * v⁻¹).val := by rw [h, Units.val_mul]

/-- Power-series representation of `Φ_p` at prime `p` as `(1 - X^p)(1 - X)⁻¹`. -/
theorem polyToPowerSeries_cyclotomic_prime {p : ℕ} (hp : p.Prime) :
    polyToPowerSeries (Polynomial.cyclotomic p ℤ) =
      (PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero *
        (PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹).val := by
  have : Fact p.Prime := ⟨hp⟩
  refine eq_val_mul_inv_of_mul_val_eq ?_
  have hmul : Polynomial.cyclotomic p ℤ * (1 - Polynomial.X ^ 1) = 1 - Polynomial.X ^ p := by
    rw [pow_one]; linear_combination -Polynomial.cyclotomic_prime_mul_X_sub_one ℤ p
  simpa only [map_mul, polyToPowerSeries_one_sub_X_pow one_ne_zero,
    polyToPowerSeries_one_sub_X_pow hp.ne_zero] using congrArg polyToPowerSeries hmul

/-- Power-series representation of `Φ_{p^2}` at prime `p` as `(1 - X^{p^2})(1 - X^p)⁻¹`. -/
theorem polyToPowerSeries_cyclotomic_prime_sq {p : ℕ} (hp : p.Prime) :
    polyToPowerSeries (Polynomial.cyclotomic (p ^ 2) ℤ) =
      (PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero) *
        (PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero)⁻¹).val := by
  have : Fact p.Prime := ⟨hp⟩
  refine eq_val_mul_inv_of_mul_val_eq ?_
  have hmul : Polynomial.cyclotomic (p ^ 2) ℤ * (1 - Polynomial.X ^ p) =
      1 - Polynomial.X ^ (p ^ 2) := by
    have h := Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p 1
    simp only [pow_one] at h; linear_combination -h
  simpa only [map_mul, polyToPowerSeries_one_sub_X_pow hp.ne_zero,
    polyToPowerSeries_one_sub_X_pow (pow_ne_zero 2 hp.ne_zero)] using
    congrArg polyToPowerSeries hmul

/-- Power-series representation of `Φ_{p q}` for distinct primes `p ≠ q` as
`(1 - X)(1 - X^{p q})(1 - X^p)⁻¹(1 - X^q)⁻¹`. -/
theorem polyToPowerSeries_cyclotomic_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    polyToPowerSeries (Polynomial.cyclotomic (p * q) ℤ) =
      (PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero *
        PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero) *
        (PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero)⁻¹ *
        (PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero)⁻¹).val := by
  have h := congrArg polyToPowerSeries
    (cyclotomic_prime_pow_mul_prime_one_sub hp hq hpq (le_refl 1))
  simp only [Nat.sub_self, pow_zero, pow_one, one_mul, map_mul] at h
  rw [show (1 - Polynomial.X : Polynomial ℤ) = 1 - Polynomial.X ^ 1 by simp,
    polyToPowerSeries_one_sub_X_pow hp.ne_zero, polyToPowerSeries_one_sub_X_pow hq.ne_zero,
    polyToPowerSeries_one_sub_X_pow one_ne_zero,
    polyToPowerSeries_one_sub_X_pow (mul_ne_zero hp.ne_zero hq.ne_zero)] at h
  have heq := eq_val_mul_inv_of_mul_val_eq
    (P := Polynomial.cyclotomic (p * q) ℤ)
    (u := PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero *
      PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))
    (v := PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero *
      PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero)
    (by simpa only [Units.val_mul, mul_assoc] using h)
  rw [heq]; congr 1; rw [mul_inv_rev]; simp only [mul_assoc]
  rw [mul_comm (PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero)⁻¹]

/-- Power-series representation of `Φ_{p^2 q}` for distinct primes `p ≠ q` as
`(1 - X^p)(1 - X^{p^2 q})(1 - X^{p^2})⁻¹(1 - X^{p q})⁻¹`. -/
theorem polyToPowerSeries_cyclotomic_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    polyToPowerSeries (Polynomial.cyclotomic (p ^ 2 * q) ℤ) =
      (PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero *
        PowerSeries.oneSubXPowUnit ℤ (p ^ 2 * q)
          (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero) *
        (PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ *
        (PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹).val := by
  have h := congrArg polyToPowerSeries
    (cyclotomic_prime_pow_mul_prime_one_sub hp hq hpq (by decide : 1 ≤ 2))
  simp only [Nat.reduceSub, pow_one, map_mul] at h
  rw [polyToPowerSeries_one_sub_X_pow (pow_ne_zero 2 hp.ne_zero),
    polyToPowerSeries_one_sub_X_pow (mul_ne_zero hp.ne_zero hq.ne_zero),
    polyToPowerSeries_one_sub_X_pow hp.ne_zero,
    polyToPowerSeries_one_sub_X_pow (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero)] at h
  have heq := eq_val_mul_inv_of_mul_val_eq
    (P := Polynomial.cyclotomic (p ^ 2 * q) ℤ)
    (u := PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero *
      PowerSeries.oneSubXPowUnit ℤ (p ^ 2 * q)
        (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero))
    (v := PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero) *
      PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))
    (by simpa only [Units.val_mul, mul_assoc] using h)
  rw [heq]; congr 1; rw [mul_inv_rev]; simp only [mul_assoc]
  rw [mul_comm (PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹]

/-- Power-series representation of `Φ_{p q r}` for pairwise distinct primes `p, q, r`. -/
theorem polyToPowerSeries_cyclotomic_mul_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    polyToPowerSeries (Polynomial.cyclotomic (p * q * r) ℤ) =
      (PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero *
        PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero *
        PowerSeries.oneSubXPowUnit ℤ r hr.ne_zero *
        PowerSeries.oneSubXPowUnit ℤ (p * q * r)
          (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero) *
        (PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ *
        (PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ *
        (PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ *
        (PowerSeries.oneSubXPowUnit ℤ (q * r)
          (mul_ne_zero hq.ne_zero hr.ne_zero))⁻¹).val := by
  have h := congrArg polyToPowerSeries (cyclotomic_three_primes_one_sub hp hq hr hpq hpr hqr)
  simp only [map_mul] at h
  rw [show (1 - Polynomial.X : Polynomial ℤ) = 1 - Polynomial.X ^ 1 by simp,
    polyToPowerSeries_one_sub_X_pow one_ne_zero,
    polyToPowerSeries_one_sub_X_pow (mul_ne_zero hp.ne_zero hq.ne_zero),
    polyToPowerSeries_one_sub_X_pow (mul_ne_zero hp.ne_zero hr.ne_zero),
    polyToPowerSeries_one_sub_X_pow (mul_ne_zero hq.ne_zero hr.ne_zero),
    polyToPowerSeries_one_sub_X_pow hp.ne_zero, polyToPowerSeries_one_sub_X_pow hq.ne_zero,
    polyToPowerSeries_one_sub_X_pow hr.ne_zero,
    polyToPowerSeries_one_sub_X_pow
      (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero)] at h
  let u := PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero *
    PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero *
    PowerSeries.oneSubXPowUnit ℤ r hr.ne_zero *
    PowerSeries.oneSubXPowUnit ℤ (p * q * r)
      (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero)
  let v := PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero *
    PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero) *
    PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero) *
    PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero)
  have heq := eq_val_mul_inv_of_mul_val_eq
    (P := Polynomial.cyclotomic (p * q * r) ℤ) (u := u) (v := v)
    (by
      calc
        polyToPowerSeries (Polynomial.cyclotomic (p * q * r) ℤ) * v.val =
            polyToPowerSeries (Polynomial.cyclotomic (p * q * r) ℤ) *
              (PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero).val *
              (PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero)).val *
              (PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero)).val *
              (PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero)).val := by
            simp only [v, Units.val_mul]; ring
        _ = u.val := by rw [h]; simp only [u, Units.val_mul])
  rw [heq]; congr 1
  simp only [u, v, mul_inv_rev, mul_assoc]
  ac_rfl

/-- General Möbius inversion identity for cyclotomic polynomials in `(PowerSeries ℤ)ˣ`:
for `1 < n`, `Φ_n(X) = ∏_{d ∣ n} (1 - X^d)^{μ(n / d)}` as formal power series over `ℤ`
(because `∑_{d ∣ n} μ(n / d) = 0` cancels the `(-1)` sign between `X^d - 1` and `1 - X^d`). -/
theorem polyToPowerSeries_cyclotomic_eq_prod_moebius {n : ℕ} (hn : 1 < n) :
    polyToPowerSeries (Polynomial.cyclotomic n ℤ) =
      (∏ d ∈ n.divisors.attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (Nat.pos_of_mem_divisors d.2).ne' ^
          (ArithmeticFunction.moebius (n / d.1) : ℤ)).val := by
  have hunit : ∀ m : ℕ, 0 < m →
      IsUnit ((-1 : PowerSeries ℤ) ^ (if m = 1 then 1 else 0) *
        polyToPowerSeries (Polynomial.cyclotomic m ℤ)) := by
    intro m hm; refine (isUnit_neg_one.pow _).mul ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_polyToPowerSeries]
    have hm1 : 1 ≤ m := hm
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · simp
    · rw [Polynomial.cyclotomic_coeff_zero ℤ hm2]; exact isUnit_one
  let f : ℕ → (PowerSeries ℤ)ˣ := fun m ↦ if hm : 0 < m then (hunit m hm).unit else 1
  let u : ℕ → (PowerSeries ℤ)ˣ := fun m ↦
    if hm : m ≠ 0 then PowerSeries.oneSubXPowUnit ℤ m hm else 1
  have hf_prod : ∀ m > 0, ∏ d ∈ m.divisors, f d = u m := by
    intro m hm; apply Units.ext
    rw [Units.coe_prod, show (u m).val = 1 - PowerSeries.X ^ m by
      simp [u, hm.ne', PowerSeries.val_oneSubXPowUnit]]
    have hcongr : (∏ d ∈ m.divisors, (f d).val) =
        (∏ d ∈ m.divisors, (-1 : PowerSeries ℤ) ^ (if d = 1 then 1 else 0)) *
          ∏ d ∈ m.divisors, polyToPowerSeries (Polynomial.cyclotomic d ℤ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d hd ↦ ?_
      simp only [f, dite_eq_left (Nat.pos_of_mem_divisors hd), IsUnit.unit_spec]
    have h1_mem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
    have hsign_prod : (∏ d ∈ m.divisors, (-1 : PowerSeries ℤ) ^ (if d = 1 then 1 else 0)) = -1 := by
      rw [Finset.prod_eq_single 1]
      · simp
      · intro d _ hd1; simp [hd1]
      · intro hnot; exact absurd h1_mem hnot
    rw [hcongr, hsign_prod, ← map_prod, prod_cyclotomic_divisors hm, map_sub, map_pow, map_one,
      polyToPowerSeries_X]
    ring
  have hmoeb :=
    (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq.mp hf_prod) n (Nat.zero_lt_of_lt hn)
  rw [Nat.prod_divisorsAntidiagonal'
    (f := fun x y ↦ u y ^ (ArithmeticFunction.moebius x : ℤ))] at hmoeb
  have hval := congrArg Units.val hmoeb
  simp only [f, dite_eq_left (Nat.zero_lt_of_lt hn), IsUnit.unit_spec,
    ite_eq_right hn.ne', pow_zero, one_mul] at hval
  rw [← hval]
  congr 1
  rw [← Finset.prod_attach n.divisors fun d ↦ u d ^ (ArithmeticFunction.moebius (n / d) : ℤ)]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  simp [u, (Nat.pos_of_mem_divisors d.2).ne']

/-- Linear coefficient `[X^1]` of `∏_{i ∈ S} (1 - X^{d(i)})^{m(i)}` in `(PowerSeries ℤ)ˣ` equals
`-∑_{i ∈ S, d(i) = 1} m(i)`. -/
theorem coeff_one_prod_oneSubXPowUnit_zpow {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ S, d i ≠ 0) (m : ι → ℤ) :
    PowerSeries.coeff 1
        (∏ i ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ (d i.1) (hd i.1 i.2) ^ m i.1).val =
      -∑ i ∈ S, if d i = 1 then m i else 0 := by
  classical
  let u : ℕ → (PowerSeries ℤ)ˣ := fun k ↦
    if hk : k ≠ 0 then PowerSeries.oneSubXPowUnit ℤ k hk else 1
  have hu_const : ∀ k (c : ℤ), PowerSeries.constantCoeff ((u k ^ c).val) = 1 := fun k c ↦ by
    by_cases hk : k = 0
    · subst hk; simp [u]
    · simp [u, hk]
  have h1_zpow : ∀ {k : ℕ} (hk : k ≠ 0) (a : ℤ),
      PowerSeries.coeff 1 ((PowerSeries.oneSubXPowUnit ℤ k hk ^ a).val) =
        if k = 1 then -a else 0 := by
    have hbase : ∀ {k : ℕ} (hk : k ≠ 0) (r : ℕ),
        PowerSeries.coeff 1 ((PowerSeries.oneSubXPowUnit ℤ k hk ^ r).val) =
          if k = 1 then -(r : ℤ) else 0 := by
      intro k hk r
      have hc0 : PowerSeries.constantCoeff (PowerSeries.oneSubXPowUnit ℤ k hk).val = 1 := by
        simpa using PowerSeries.constantCoeff_oneSubXPowUnit_zpow (R := ℤ) k hk 1
      rw [Units.val_pow_eq_pow_val, PowerSeries.coeff_one_pow, hc0, one_pow, mul_one,
        PowerSeries.val_oneSubXPowUnit, map_sub, PowerSeries.coeff_one,
        ite_eq_right one_ne_zero, zero_sub, PowerSeries.coeff_X_pow]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · simp [hk1, Ne.symm hk1]
    intro k hk a
    cases a with
    | ofNat r =>
      change PowerSeries.coeff 1 ((PowerSeries.oneSubXPowUnit ℤ k hk ^ (r : ℤ)).val) = _
      rw [zpow_natCast]; exact hbase hk r
    | negSucc r =>
      have hc := congrArg (PowerSeries.coeff 1)
        (Units.mul_inv (PowerSeries.oneSubXPowUnit ℤ k hk ^ (r + 1)))
      have hc0 : PowerSeries.constantCoeff (PowerSeries.oneSubXPowUnit ℤ k hk).val = 1 := by
        simpa using PowerSeries.constantCoeff_oneSubXPowUnit_zpow (R := ℤ) k hk 1
      rw [PowerSeries.coeff_one_mul, hbase hk (r + 1), Units.val_pow_eq_pow_val, map_pow, hc0,
        one_pow, mul_one, ← zpow_negSucc, PowerSeries.constantCoeff_oneSubXPowUnit_zpow,
        mul_one, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at hc
      split_ifs at hc ⊢ with hk1
      · have hval :
            PowerSeries.coeff 1 (PowerSeries.oneSubXPowUnit ℤ k hk ^ Int.negSucc r).val =
              ((r + 1 : ℕ) : ℤ) := by linarith
        rw [hval, Int.negSucc_eq]; push_cast; ring
      · linarith
  have hU :
      (∏ i ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ (d i.1) (hd i.1 i.2) ^ m i.1) =
        ∏ i ∈ S, u (d i) ^ m i := by
    conv_rhs => rw [← Finset.prod_attach]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [u, hd i.1 i.2]
  rw [hU, ← Finset.sum_neg_distrib]
  clear hU
  induction S using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | insert a s ha ih =>
    have hda : d a ≠ 0 := hd a (Finset.mem_insert_self a s)
    have hds : ∀ i ∈ s, d i ≠ 0 := fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have hconst_s : PowerSeries.constantCoeff (∏ i ∈ s, u (d i) ^ m i).val = 1 := by
      rw [Units.coe_prod, map_prod]
      exact Finset.prod_eq_one fun i _ ↦ hu_const _ _
    rw [Finset.prod_insert ha, Units.val_mul, PowerSeries.coeff_one_mul,
      show u (d a) = PowerSeries.oneSubXPowUnit ℤ (d a) hda by simp [u, hda],
      h1_zpow hda (m a), hconst_s, PowerSeries.constantCoeff_oneSubXPowUnit_zpow,
      mul_one, mul_one, ih hds, Finset.sum_insert ha]
    split_ifs <;> ring

/-- Specialization of `coeff_one_prod_oneSubXPowUnit_zpow` to `S : Finset ℕ` with positive
elements: `[X^1] ∏_{d ∈ S} (1 - X^d)^{m(d)} = -(if 1 ∈ S then m 1 else 0)`. -/
theorem coeff_one_prod_Finset_oneSubXPowUnit_zpow {S : Finset ℕ} (hd : ∀ d ∈ S, d ≠ 0)
    (m : ℕ → ℤ) :
    PowerSeries.coeff 1
        (∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ m d.1).val =
      -(if 1 ∈ S then m 1 else 0) := by
  have h := coeff_one_prod_oneSubXPowUnit_zpow S id hd m
  dsimp only [id] at h
  rw [h]
  congr 1
  by_cases h1 : 1 ∈ S
  · rw [ite_eq_left h1, Finset.sum_eq_single 1]
    · simp
    · intro d _ hd1; simp [hd1]
    · intro hn; exact absurd h1 hn
  · rw [ite_eq_right h1]; refine Finset.sum_eq_zero fun d hdS ↦ ?_
    have hd1 : d ≠ 1 := fun h ↦ h1 (h ▸ hdS)
    simp [hd1]

/-- When `1 ∈ S`, every `d ∈ S` is nonzero, and `0 < m 1`, the linear coefficient `[X^1]` of
`∏_{d ∈ S} (1 - X^d)^{m(d)}` is strictly negative. -/
theorem coeff_one_prod_oneSubXPowUnit_zpow_neg {S : Finset ℕ} (hd : ∀ d ∈ S, d ≠ 0)
    (h1 : 1 ∈ S) {m : ℕ → ℤ} (hm1 : 0 < m 1) :
    PowerSeries.coeff 1
        (∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ m d.1).val < 0 := by
  rw [coeff_one_prod_Finset_oneSubXPowUnit_zpow hd m, ite_eq_left h1]; lia

private lemma multiset_prod_bind_replicate {S : Finset ℕ} (k : ℕ → ℕ) (hd : ∀ d ∈ S, d ≠ 0) :
    ((S.val.bind fun d ↦ Multiset.replicate (k d) d).map
        fun d ↦ (1 - PowerSeries.X ^ d : PowerSeries ℤ)).prod =
      (∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ (k d.1 : ℤ)).val := by
  rw [Multiset.map_bind, Multiset.prod_bind]
  have hmap : (S.val.map fun d ↦
      ((Multiset.replicate (k d) d).map fun x ↦ (1 - PowerSeries.X ^ x : PowerSeries ℤ)).prod) =
      S.val.map fun d ↦ (1 - PowerSeries.X ^ d : PowerSeries ℤ) ^ k d := by
    refine Multiset.map_congr rfl fun d _ ↦ ?_
    rw [Multiset.map_replicate, Multiset.prod_replicate]
  rw [hmap, ← Finset.prod_eq_multiset_prod,
    ← Finset.prod_attach S (fun d ↦ (1 - PowerSeries.X ^ d : PowerSeries ℤ) ^ k d),
    Units.coe_prod]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val, PowerSeries.val_oneSubXPowUnit]

private lemma count_bind_replicate_of_nodup {L : Multiset ℕ} (hL : L.Nodup) (k : ℕ → ℕ)
    {d : ℕ} (hd : d ∈ L) :
    (L.bind fun x ↦ Multiset.replicate (k x) x).count d = k d := by
  induction L using Multiset.induction_on with
  | empty => simp at hd
  | cons a s ih =>
    rw [Multiset.nodup_cons] at hL
    rw [Multiset.cons_bind, Multiset.count_add]
    rcases Multiset.mem_cons.mp hd with rfl | hds
    · have hnot : d ∉ s.bind fun x ↦ Multiset.replicate (k x) x := by
        rw [Multiset.mem_bind]
        rintro ⟨x, hxs, hxd⟩
        exact hL.1 ((Multiset.eq_of_mem_replicate hxd).symm ▸ hxs)
      rw [Multiset.count_replicate_self, Multiset.count_eq_zero.mpr hnot, add_zero]
    · have had : a ≠ d := fun h ↦ hL.1 (h ▸ hds)
      rw [Multiset.count_replicate, ite_eq_right had, zero_add, ih hL.2 hds]

/-- Uniqueness of `(1 - X^d)` exponents in `(PowerSeries ℤ)ˣ` over any finite set `S` of positive
integers: if `∏_{d ∈ S} (1 - X^d)^{a(d)} = ∏_{d ∈ S} (1 - X^d)^{b(d)}`, then `a d = b d`
for all `d ∈ S`. -/
theorem prod_oneSubXPowUnit_zpow_injective {S : Finset ℕ} (hd : ∀ d ∈ S, d ≠ 0) {a b : ℕ → ℤ}
    (h : ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ a d.1 =
      ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ b d.1) :
    ∀ d ∈ S, a d = b d := by
  let posExp : ℕ → ℕ := fun d ↦ (a d - b d).toNat
  let negExp : ℕ → ℕ := fun d ↦ (b d - a d).toNat
  have hc_diff :
      ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ (a d.1 - b d.1) = 1 := by
    apply mul_right_cancel (b :=
      ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ b d.1)
    rw [← Finset.prod_mul_distrib, one_mul, ← h]
    exact Finset.prod_congr rfl fun d _ ↦ by rw [← zpow_add, sub_add_cancel]
  have heq_units :
      ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ (posExp d.1 : ℤ) =
        ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ (negExp d.1 : ℤ) := by
    calc
      ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ (posExp d.1 : ℤ) =
          (∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ (a d.1 - b d.1)) *
            ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ (negExp d.1 : ℤ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun d _ ↦ ?_
        rw [← zpow_add, show (posExp d.1 : ℤ) = a d.1 - b d.1 + (negExp d.1 : ℤ) by
          dsimp [posExp, negExp]; omega]
      _ = ∏ d ∈ S.attach, PowerSeries.oneSubXPowUnit ℤ d.1 (hd d.1 d.2) ^ (negExp d.1 : ℤ) := by
        rw [hc_diff, one_mul]
  let s : Multiset ℕ := S.val.bind fun d ↦ Multiset.replicate (posExp d) d
  let t : Multiset ℕ := S.val.bind fun d ↦ Multiset.replicate (negExp d) d
  have hs0 : 0 ∉ s := by
    rw [Multiset.mem_bind]
    rintro ⟨d, hdS, h0⟩
    exact hd d hdS (Multiset.eq_of_mem_replicate h0).symm
  have ht0 : 0 ∉ t := by
    rw [Multiset.mem_bind]
    rintro ⟨d, hdS, h0⟩
    exact hd d hdS (Multiset.eq_of_mem_replicate h0).symm
  have hprod :
      (s.map fun d ↦ (1 - PowerSeries.X ^ d : PowerSeries ℤ)).prod =
        (t.map fun d ↦ (1 - PowerSeries.X ^ d : PowerSeries ℤ)).prod := by
    rw [multiset_prod_bind_replicate posExp hd, multiset_prod_bind_replicate negExp hd]
    exact congrArg Units.val heq_units
  have hst : s = t := Multiset.eq_of_prod_map_one_sub_X_pow_eq hs0 ht0 hprod
  intro d hdS
  have hcnt := congrArg (Multiset.count d) hst
  rw [count_bind_replicate_of_nodup S.nodup posExp hdS,
    count_bind_replicate_of_nodup S.nodup negExp hdS] at hcnt
  dsimp [posExp, negExp] at hcnt
  omega

end Papers.arxiv_2408_10331
