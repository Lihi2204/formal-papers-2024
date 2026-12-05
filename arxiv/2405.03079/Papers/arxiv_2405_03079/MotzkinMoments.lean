module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger,
"Explicit Expressions for the First 20 Moments of the Area Under Dyck and Motzkin Paths",
arXiv:2405.03079 (v1), https://arxiv.org/abs/2405.03079v1. Original paper copyright (c) 2024
AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_03079.Defs

import PaperLib.Combinatorics.LatticePath.Asymptotics
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Expressions for the First Four Motzkin Area Power Sums

Generating-function recurrences and explicit closed-form expressions for the first four power sums
$M_1(n), M_2(n), M_3(n), M_4(n)$ of areas under Motzkin excursions of length $n$ in terms of the
Motzkin numbers $M_n$ and $M_{n + 1}$ together with the exponential sequences $3^n$ and $(-1)^n$.

## Main declarations

- `Papers.arxiv_2405_03079.motzkinAreaPowerSum_one_eq`: explicit closed-form formula for $M_1(n)$.
- `Papers.arxiv_2405_03079.motzkinAreaPowerSum_two_eq`: explicit closed-form formula for $M_2(n)$.
- `Papers.arxiv_2405_03079.motzkinAreaPowerSum_three_eq`: explicit closed-form formula for
  $M_3(n)$.
- `Papers.arxiv_2405_03079.motzkinAreaPowerSum_four_eq`: explicit closed-form formula for
  $M_4(n)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.03079v1`, lines 168–206):

- Explicit closed-form expressions for $M_1(n), M_2(n), M_3(n), M_4(n)$ (lines 168–206):
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_one_eq`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_two_eq`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_three_eq`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_four_eq`.

## Formalization Notes

None.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2405_03079

open Combinatorics

/-! ### Generating series, discriminant inverse radical, and Euler differential operators -/

private noncomputable abbrev xP : ℚ⟦X⟧ := PowerSeries.X
private abbrev motzkinM : ℚ⟦X⟧ := PowerSeries.motzkinSeries ℚ

private noncomputable def motzkinV : ℚ⟦X⟧ :=
  PowerSeries.invSqrtOneSubThreeX * PowerSeries.invSqrtOneAddX

private noncomputable def areaGF (r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (motzkinAreaPowerSum r n : ℚ)

private lemma coeff_areaGF (r n : ℕ) :
    PowerSeries.coeff n (areaGF r) = (motzkinAreaPowerSum r n : ℚ) :=
  PowerSeries.coeff_mk n _

private lemma areaGF_zero : areaGF 0 = motzkinM := by
  ext n; rw [coeff_areaGF, motzkinAreaPowerSum_zero, PowerSeries.coeff_motzkinSeries]

private lemma smul_eq_C_mul (c : ℚ) (F : ℚ⟦X⟧) : c • F = PowerSeries.C c * F := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_eq]

private lemma eq_div_smul_of_smul_eq {a b : ℚ} (hb : b ≠ 0) {x y : ℚ⟦X⟧}
    (h : b • x = a • y) : x = (a / b) • y := by
  have h1 := congrArg (b⁻¹ • ·) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, inv_mul_eq_div] at h1

private lemma eq_of_natCast_mul_eq {k : ℕ} (hk : k ≠ 0) {x y : ℚ⟦X⟧}
    (h : (k : ℚ⟦X⟧) * x = (k : ℚ⟦X⟧) * y) : x = y := by
  have hsmul : (k : ℚ) • x = (k : ℚ) • y := by simpa [smul_eq_C_mul, map_natCast] using h
  have h1 := eq_div_smul_of_smul_eq (Nat.cast_ne_zero.mpr hk) hsmul
  rwa [div_self (Nat.cast_ne_zero.mpr hk), one_smul] at h1

private lemma one_sub_X_sub_two_X_sq_mul_M_mul_v :
    (1 - xP - 2 * xP ^ 2 * motzkinM) * motzkinV = 1 := by
  rw [xP, motzkinM, PowerSeries.one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries_eq_posSqrt ℚ,
    PowerSeries.posSqrt_motzkinDiscriminant ℚ, motzkinV]
  calc
    (PowerSeries.posSqrt (1 - 3 * PowerSeries.X : ℚ⟦X⟧) *
          PowerSeries.posSqrt (1 + PowerSeries.X : ℚ⟦X⟧)) *
        (PowerSeries.invSqrtOneSubThreeX * PowerSeries.invSqrtOneAddX)
      = (PowerSeries.posSqrt (1 - 3 * PowerSeries.X : ℚ⟦X⟧) * PowerSeries.invSqrtOneSubThreeX) *
          (PowerSeries.posSqrt (1 + PowerSeries.X : ℚ⟦X⟧) * PowerSeries.invSqrtOneAddX) := by ring
    _ = 1 := by
      rw [PowerSeries.posSqrt_one_sub_three_mul_X_mul_invSqrtOneSubThreeX,
        PowerSeries.posSqrt_one_add_X_mul_invSqrtOneAddX, one_mul]

private lemma disc_mul_v_sq : (1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ 2 = 1 := by
  rw [motzkinV, mul_pow]
  calc
    (1 - 2 * xP - 3 * xP ^ 2) *
        (PowerSeries.invSqrtOneSubThreeX ^ 2 * PowerSeries.invSqrtOneAddX ^ 2)
      = ((1 - 3 * PowerSeries.X) * PowerSeries.invSqrtOneSubThreeX ^ 2) *
          ((1 + PowerSeries.X) * PowerSeries.invSqrtOneAddX ^ 2) := by dsimp [xP]; ring
    _ = 1 := by
      rw [PowerSeries.one_sub_three_mul_X_mul_invSqrtOneSubThreeX_sq,
        PowerSeries.one_add_X_mul_invSqrtOneAddX_sq, one_mul]

private lemma two_X_sq_mul_M :
    2 * xP ^ 2 * motzkinM = (1 - xP) - (1 - 2 * xP - 3 * xP ^ 2) * motzkinV := by
  have hsq : (1 - xP - 2 * xP ^ 2 * motzkinM) ^ 2 = 1 - 2 * xP - 3 * xP ^ 2 := by
    simpa [xP, motzkinM, PowerSeries.motzkinDiscriminant_def] using
      PowerSeries.sq_one_sub_X_sub_two_mul_X_sq_mul_motzkinSeries ℚ
  linear_combination -motzkinV * hsq +
    (1 - xP - 2 * xP ^ 2 * motzkinM) * one_sub_X_sub_two_X_sq_mul_M_mul_v

private lemma derivative_natCast (n : ℕ) : d⁄dX (n : ℚ⟦X⟧) = 0 := by
  rw [← map_natCast PowerSeries.C, PowerSeries.derivative_C]

private lemma derivative_ofNat (n : ℕ) [n.AtLeastTwo] : d⁄dX (ofNat(n) : ℚ⟦X⟧) = 0 :=
  derivative_natCast n

private lemma derivative_v : d⁄dX motzkinV = (1 + 3 * xP) * motzkinV ^ 3 := by
  have hd : d⁄dX ((1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ 2) = 0 := by
    rw [disc_mul_v_sq, PowerSeries.derivative_one]
  have hd_disc : d⁄dX (1 - 2 * xP - 3 * xP ^ 2) = -2 - 6 * xP := by
    dsimp [xP]
    simp only [map_sub, PowerSeries.derivative_one, Derivation.leibniz,
      PowerSeries.derivative_pow, PowerSeries.derivative_X, derivative_ofNat, smul_eq_mul]
    ring
  rw [Derivation.leibniz, hd_disc, PowerSeries.derivative_pow, smul_eq_mul, smul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hd
  have h2 : (2 : ℚ⟦X⟧) * d⁄dX motzkinV = (2 : ℚ⟦X⟧) * ((1 + 3 * xP) * motzkinV ^ 3) := by
    linear_combination motzkinV * hd - 2 * d⁄dX motzkinV * disc_mul_v_sq
  exact eq_of_natCast_mul_eq (by norm_num : (2 : ℕ) ≠ 0) h2

private noncomputable def theta0 (F : ℚ⟦X⟧) : ℚ⟦X⟧ := xP * d⁄dX F

private lemma coeff_theta0 (F : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (theta0 F) = (n : ℚ) * PowerSeries.coeff n F := by
  cases n with
  | zero => simp [theta0, xP, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [theta0, xP, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private lemma coeff_theta0_iterate (F : ℚ⟦X⟧) (s n : ℕ) :
    PowerSeries.coeff n (theta0^[s] F) = (n : ℚ) ^ s * PowerSeries.coeff n F := by
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', coeff_theta0, ih, pow_succ']; ring

private lemma theta0_one : theta0 1 = 0 := by simp [theta0]

private lemma theta0_natCast (n : ℕ) : theta0 (n : ℚ⟦X⟧) = 0 := by
  rw [theta0, derivative_natCast, mul_zero]

private lemma theta0_ofNat (n : ℕ) [n.AtLeastTwo] : theta0 (ofNat(n) : ℚ⟦X⟧) = 0 :=
  theta0_natCast n

private lemma theta0_add (A B : ℚ⟦X⟧) : theta0 (A + B) = theta0 A + theta0 B := by
  rw [theta0, theta0, theta0, map_add, mul_add]

private lemma theta0_sub (A B : ℚ⟦X⟧) : theta0 (A - B) = theta0 A - theta0 B := by
  rw [theta0, theta0, theta0, map_sub, mul_sub]

private lemma theta0_neg (A : ℚ⟦X⟧) : theta0 (-A) = -theta0 A := by
  rw [theta0, theta0, map_neg, mul_neg]

private lemma theta0_mul (A B : ℚ⟦X⟧) : theta0 (A * B) = theta0 A * B + A * theta0 B := by
  rw [theta0, theta0, theta0, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private lemma theta0_X : theta0 xP = xP := by simp [theta0, xP]

private lemma theta0_X_pow (k : ℕ) : theta0 (xP ^ k) = (k : ℚ⟦X⟧) * xP ^ k := by
  induction k with
  | zero => simp [theta0_one]
  | succ k ih => rw [pow_succ, theta0_mul, ih, theta0_X]; push_cast; ring

private lemma theta0_v : theta0 motzkinV = xP * (1 + 3 * xP) * motzkinV ^ 3 := by
  rw [theta0, derivative_v]; ring

private lemma theta0_v_pow (m : ℕ) :
    theta0 (motzkinV ^ m) = (m : ℚ⟦X⟧) * xP * (1 + 3 * xP) * motzkinV ^ (m + 2) := by
  induction m with
  | zero => simp [theta0_one]
  | succ m ih => rw [pow_succ, theta0_mul, ih, theta0_v]; push_cast; ring

private noncomputable def theta1 (F : ℚ⟦X⟧) : ℚ⟦X⟧ := theta0 F + F

private lemma coeff_theta1_iterate (F : ℚ⟦X⟧) (s n : ℕ) :
    PowerSeries.coeff n (theta1^[s] F) = ((n : ℚ) + 1) ^ s * PowerSeries.coeff n F := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', theta1, map_add, coeff_theta0, ih, pow_succ']; ring

private noncomputable def thetaTilde (F : ℚ⟦X⟧) : ℚ⟦X⟧ := theta0 F - F

private lemma X_sq_mul_theta1_iterate (F : ℚ⟦X⟧) (s : ℕ) :
    xP ^ 2 * theta1^[s] F = thetaTilde^[s] (xP ^ 2 * F) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, theta1, thetaTilde,
      theta0_mul, theta0_X_pow]; push_cast; ring

private lemma one_sub_X_mul_areaGF {r : ℕ} (hr : 1 ≤ r) :
    (1 - xP) * areaGF r =
      xP ^ 2 * ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
          (theta1^[s] (areaGF i) * areaGF (r - s - i)) := by
  ext m
  rcases m with _ | _ | n
  · rw [sub_mul, one_mul, map_sub, xP, PowerSeries.coeff_zero_X_mul, sub_zero, coeff_areaGF,
      motzkinAreaPowerSum_zero_right hr, Nat.cast_zero, PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [sub_mul, one_mul, map_sub, xP, PowerSeries.coeff_succ_X_mul, coeff_areaGF, coeff_areaGF,
      motzkinAreaPowerSum_one_right hr, motzkinAreaPowerSum_zero_right hr, sub_self,
      PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · change PowerSeries.coeff (n + 2) ((1 - xP) * areaGF r) =
      PowerSeries.coeff (n + 2)
        (xP ^ 2 * ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
          ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
            (theta1^[s] (areaGF i) * areaGF (r - s - i)))
    have hlhs : PowerSeries.coeff (n + 2) ((1 - xP) * areaGF r) =
        (motzkinAreaPowerSum r (n + 2) : ℚ) - (motzkinAreaPowerSum r (n + 1) : ℚ) := by
      rw [sub_mul, one_mul, map_sub, xP, PowerSeries.coeff_succ_X_mul, coeff_areaGF, coeff_areaGF]
    have hrec : (motzkinAreaPowerSum r (n + 2) : ℚ) - (motzkinAreaPowerSum r (n + 1) : ℚ) =
        ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
          (r.choose s : ℚ) * ((r - s).choose i : ℚ) * ((k : ℚ) + 1) ^ s *
            (motzkinAreaPowerSum i k : ℚ) * (motzkinAreaPowerSum (r - s - i) (n - k) : ℚ) := by
      have hsucc := congrArg (Nat.cast (R := ℚ)) (motzkinAreaPowerSum_succ r (n + 1))
      rw [Nat.add_sub_cancel] at hsucc
      push_cast at hsucc
      linarith
    rw [hlhs, hrec, xP, PowerSeries.coeff_X_pow_mul, map_sum]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k j ↦ PowerSeries.coeff k (theta1^[s] (areaGF i)) *
          PowerSeries.coeff j (areaGF (r - s - i))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_theta1_iterate, coeff_areaGF, coeff_areaGF]; push_cast; ring

private lemma X_sq_mul_areaGF_rec {r : ℕ} (hr : 1 ≤ r) :
    xP ^ 2 * areaGF r =
      motzkinV * (
        ∑ i ∈ Finset.Ico 1 r,
          (r.choose i : ℚ) • ((xP ^ 2 * areaGF i) * (xP ^ 2 * areaGF (r - i))) +
        ∑ s ∈ Finset.Ico 1 (r + 1), ∑ i ∈ Finset.range (r - s + 1),
          ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
            (thetaTilde^[s] (xP ^ 2 * areaGF i) * (xP ^ 2 * areaGF (r - s - i)))) := by
  have h1 := one_sub_X_mul_areaGF hr
  have hsplit_s :
      (∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
          (theta1^[s] (areaGF i) * areaGF (r - s - i))) =
      (∑ i ∈ Finset.range (r + 1), (r.choose i : ℚ) • (areaGF i * areaGF (r - i))) +
      ∑ s ∈ Finset.Ico 1 (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
          (theta1^[s] (areaGF i) * areaGF (r - s - i)) := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ r + 1),
      Nat.Ico_zero_eq_range, Finset.sum_range_one]; simp
  have hsplit_i :
      (∑ i ∈ Finset.range (r + 1), (r.choose i : ℚ) • (areaGF i * areaGF (r - i))) =
        2 * motzkinM * areaGF r +
          ∑ i ∈ Finset.Ico 1 r, (r.choose i : ℚ) • (areaGF i * areaGF (r - i)) := by
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hr, Nat.Ico_zero_eq_range,
      Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      areaGF_zero]
    simp only [Nat.cast_one, one_smul]; ring
  rw [hsplit_s, hsplit_i] at h1
  have h2 : (1 - xP - 2 * xP ^ 2 * motzkinM) * (xP ^ 2 * areaGF r) =
      ∑ i ∈ Finset.Ico 1 r,
        (r.choose i : ℚ) • ((xP ^ 2 * areaGF i) * (xP ^ 2 * areaGF (r - i))) +
      ∑ s ∈ Finset.Ico 1 (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
          (thetaTilde^[s] (xP ^ 2 * areaGF i) * (xP ^ 2 * areaGF (r - s - i))) := by
    have hmul := congrArg (xP ^ 2 * ·) h1
    have hsum1 : xP ^ 2 * (xP ^ 2 * ∑ i ∈ Finset.Ico 1 r,
          (r.choose i : ℚ) • (areaGF i * areaGF (r - i))) =
        ∑ i ∈ Finset.Ico 1 r,
          (r.choose i : ℚ) • ((xP ^ 2 * areaGF i) * (xP ^ 2 * areaGF (r - i))) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm]; congr 1; ring
    have hsum2 : xP ^ 2 * (xP ^ 2 * ∑ s ∈ Finset.Ico 1 (r + 1),
          ∑ i ∈ Finset.range (r - s + 1),
            ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
              (theta1^[s] (areaGF i) * areaGF (r - s - i))) =
        ∑ s ∈ Finset.Ico 1 (r + 1), ∑ i ∈ Finset.range (r - s + 1),
          ((r.choose s * (r - s).choose i : ℕ) : ℚ) •
            (thetaTilde^[s] (xP ^ 2 * areaGF i) * (xP ^ 2 * areaGF (r - s - i))) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm, ← X_sq_mul_theta1_iterate]; congr 1; ring
    rw [mul_add, mul_add, mul_add, mul_add, hsum1, hsum2] at hmul
    linear_combination hmul
  calc
    xP ^ 2 * areaGF r
      = (motzkinV * (1 - xP - 2 * xP ^ 2 * motzkinM)) * (xP ^ 2 * areaGF r) := by
          rw [mul_comm motzkinV, one_sub_X_sub_two_X_sq_mul_M_mul_v, one_mul]
    _ = motzkinV * ((1 - xP - 2 * xP ^ 2 * motzkinM) * (xP ^ 2 * areaGF r)) := by ring
    _ = _ := by rw [h2]

/-! ### Geometric series and shifted Motzkin derivative blocks for explicit closed forms -/

private noncomputable def geomPow (c : ℚ) : ℚ⟦X⟧ := PowerSeries.rescale c (PowerSeries.mk 1)

private lemma coeff_geomPow (c : ℚ) (n : ℕ) : PowerSeries.coeff n (geomPow c) = c ^ n := by
  simp [geomPow, PowerSeries.coeff_rescale]

private lemma one_sub_C_mul_X_mul_geomPow (c : ℚ) :
    (1 - PowerSeries.C c * xP) * geomPow c = 1 := by
  have h := congrArg (PowerSeries.rescale c) (PowerSeries.mk_one_mul_one_sub_eq_one (S := ℚ))
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at h
  dsimp [geomPow, xP]; linear_combination h

private lemma geomPow_three_eq : geomPow 3 = (1 + xP) * motzkinV ^ 2 := by
  have h1 : (1 - 3 * xP) * geomPow 3 = 1 := by
    simpa [map_ofNat] using one_sub_C_mul_X_mul_geomPow 3
  linear_combination -geomPow 3 * disc_mul_v_sq + (1 + xP) * motzkinV ^ 2 * h1

private lemma geomPow_neg_one_eq : geomPow (-1) = (1 - 3 * xP) * motzkinV ^ 2 := by
  have h1 : (1 + xP) * geomPow (-1) = 1 := by
    have h0 := one_sub_C_mul_X_mul_geomPow (-1)
    rw [map_neg, map_one] at h0; linear_combination h0
  linear_combination -geomPow (-1) * disc_mul_v_sq + (1 - 3 * xP) * motzkinV ^ 2 * h1

private lemma coeff_geomPow_pow_succ (c : ℚ) (k n : ℕ) :
    PowerSeries.coeff n (geomPow c ^ (k + 1)) = ((n + k).choose k : ℚ) * c ^ n := by
  rw [geomPow, ← map_pow, PowerSeries.coeff_rescale, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.coeff_mk, add_comm k n, mul_comm]

private lemma choose_add_one_cast (n : ℕ) : ((n + 1).choose 1 : ℚ) = (n : ℚ) + 1 := by simp

private lemma choose_add_two_cast (n : ℕ) :
    ((n + 2).choose 2 : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add, ih,
      choose_add_one_cast]; push_cast; ring

private lemma choose_add_three_cast (n : ℕ) :
    ((n + 3).choose 3 : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add, ih,
      choose_add_two_cast]; push_cast; ring

private lemma choose_add_four_cast (n : ℕ) :
    ((n + 4).choose 4 : ℚ) =
      ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) / 24 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add, ih,
      choose_add_three_cast]; push_cast; ring

private lemma coeff_geomPow_one (c : ℚ) (n : ℕ) :
    PowerSeries.coeff n (geomPow c ^ 1) = c ^ n := by rw [pow_one, coeff_geomPow]
private lemma coeff_geomPow_two (c : ℚ) (n : ℕ) :
    PowerSeries.coeff n (geomPow c ^ 2) = ((n : ℚ) + 1) * c ^ n := by
  rw [coeff_geomPow_pow_succ c 1 n, choose_add_one_cast]
private lemma coeff_geomPow_three (c : ℚ) (n : ℕ) :
    PowerSeries.coeff n (geomPow c ^ 3) = ((n : ℚ) + 1) * ((n : ℚ) + 2) / 2 * c ^ n := by
  rw [coeff_geomPow_pow_succ c 2 n, choose_add_two_cast]
private lemma coeff_geomPow_four (c : ℚ) (n : ℕ) :
    PowerSeries.coeff n (geomPow c ^ 4) =
      ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) / 6 * c ^ n := by
  rw [coeff_geomPow_pow_succ c 3 n, choose_add_three_cast]
private lemma coeff_geomPow_five (c : ℚ) (n : ℕ) :
    PowerSeries.coeff n (geomPow c ^ 5) =
      ((n : ℚ) + 1) * ((n : ℚ) + 2) * ((n : ℚ) + 3) * ((n : ℚ) + 4) / 24 * c ^ n := by
  rw [coeff_geomPow_pow_succ c 4 n, choose_add_four_cast]

private noncomputable def motzkinW (k : ℕ) : ℚ⟦X⟧ := 2 * xP ^ 2 * theta0^[k] motzkinM

private lemma motzkinW_zero :
    motzkinW 0 = (1 - xP) + (-1 + 2 * xP + 3 * xP ^ 2) * motzkinV := by
  rw [motzkinW, Function.iterate_zero_apply, two_X_sq_mul_M]; ring

private lemma motzkinW_succ (k : ℕ) :
    motzkinW (k + 1) = theta0 (motzkinW k) - 2 * motzkinW k := by
  rw [motzkinW, motzkinW, Function.iterate_succ_apply',
    show 2 * xP ^ 2 * theta0 (theta0^[k] motzkinM) =
      2 * (xP ^ 2 * theta0 (theta0^[k] motzkinM)) by ring,
    show 2 * xP ^ 2 * theta0^[k] motzkinM = 2 * (xP ^ 2 * theta0^[k] motzkinM) by ring,
    theta0_mul, theta0_mul, theta0_ofNat, theta0_X_pow]
  push_cast; ring

private lemma coeff_add_three_X_mul_motzkinW (k n : ℕ) :
    PowerSeries.coeff (n + 3) (xP * motzkinW k) = 2 * (n : ℚ) ^ k * (Nat.motzkin n : ℚ) := by
  rw [motzkinW, show xP * (2 * xP ^ 2 * theta0^[k] motzkinM) =
      xP ^ 3 * (2 * theta0^[k] motzkinM) by ring,
    xP, PowerSeries.coeff_X_pow_mul, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul,
    coeff_theta0_iterate, PowerSeries.coeff_motzkinSeries]; ring

private lemma coeff_add_three_motzkinW (k n : ℕ) :
    PowerSeries.coeff (n + 3) (motzkinW k) =
      2 * ((n : ℚ) + 1) ^ k * (Nat.motzkin (n + 1) : ℚ) := by
  rw [motzkinW, show (n + 3 : ℕ) = (n + 1) + 2 by omega,
    show 2 * xP ^ 2 * theta0^[k] motzkinM = xP ^ 2 * (2 * theta0^[k] motzkinM) by ring,
    xP, PowerSeries.coeff_X_pow_mul, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul,
    coeff_theta0_iterate, PowerSeries.coeff_motzkinSeries]; push_cast; ring

private lemma motzkinW_one :
    motzkinW 1 = (-2 + xP) + (2 - 3 * xP - 3 * xP ^ 2) * motzkinV := by
  rw [motzkinW_succ 0, motzkinW_zero]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((-xP - 3 * xP ^ 2) * motzkinV) * disc_mul_v_sq

private lemma motzkinW_two :
    motzkinW 2 =
      (4 - xP) + (-4 + 13 * xP + 9 * xP ^ 2 - 21 * xP ^ 3 - 9 * xP ^ 4) * motzkinV ^ 3 := by
  rw [motzkinW_succ 1, motzkinW_one]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((4 - 3 * xP) * motzkinV) * disc_mul_v_sq

private lemma motzkinW_three :
    motzkinW 3 =
      (-8 + xP) + (8 - 41 * xP + 5 * xP ^ 2 + 162 * xP ^ 3 + 42 * xP ^ 4 - 117 * xP ^ 5 -
        27 * xP ^ 6) * motzkinV ^ 5 := by
  rw [motzkinW_succ 2, motzkinW_two]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((-8 + 13 * xP + 21 * xP ^ 3 + 18 * xP ^ 4) * motzkinV ^ 3) * disc_mul_v_sq

private lemma motzkinW_four :
    motzkinW 4 =
      (16 - xP) + (-16 + 113 * xP - 119 * xP ^ 2 - 551 * xP ^ 3 + 645 * xP ^ 4 +
        1635 * xP ^ 5 + 387 * xP ^ 6 - 621 * xP ^ 7 - 81 * xP ^ 8) * motzkinV ^ 7 := by
  rw [motzkinW_succ 3, motzkinW_three]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((16 - 41 * xP - 162 * xP ^ 3 - 84 * xP ^ 4 + 351 * xP ^ 5 +
    108 * xP ^ 6) * motzkinV ^ 5) * disc_mul_v_sq

private lemma motzkinW_five :
    motzkinW 5 =
      (-32 + xP) + (32 - 289 * xP + 585 * xP ^ 2 + 1328 * xP ^ 3 - 3964 * xP ^ 4 -
        3078 * xP ^ 5 + 12858 * xP ^ 6 + 16128 * xP ^ 7 + 4860 * xP ^ 8 - 3321 * xP ^ 9 -
        243 * xP ^ 10) * motzkinV ^ 9 := by
  rw [motzkinW_succ 4, motzkinW_four]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((-32 + 113 * xP + 551 * xP ^ 3 - 1290 * xP ^ 4 - 4905 * xP ^ 5 -
    1548 * xP ^ 6 + 3105 * xP ^ 7 + 486 * xP ^ 8) * motzkinV ^ 7) * disc_mul_v_sq

private lemma motzkinW_six :
    motzkinW 6 =
      (64 - xP) + (-64 + 705 * xP - 2123 * xP ^ 2 - 2077 * xP ^ 3 + 17163 * xP ^ 4 +
        2818 * xP ^ 5 - 41046 * xP ^ 6 + 38094 * xP ^ 7 + 205902 * xP ^ 8 + 155709 * xP ^ 9 +
        58401 * xP ^ 10 - 18225 * xP ^ 11 - 729 * xP ^ 12) * motzkinV ^ 11 := by
  rw [motzkinW_succ 5, motzkinW_five]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((64 - 289 * xP - 1328 * xP ^ 3 + 7928 * xP ^ 4 + 9234 * xP ^ 5 -
    51432 * xP ^ 6 - 80640 * xP ^ 7 - 29160 * xP ^ 8 + 23247 * xP ^ 9 +
    1944 * xP ^ 10) * motzkinV ^ 9) * disc_mul_v_sq

/-! ### Explicit generating functions and closed-form formulas for $M_1(n) \dots M_4(n)$ -/

private noncomputable def areaU (r : ℕ) : ℚ⟦X⟧ := 2 * xP ^ 2 * areaGF r

private lemma areaU_zero :
    areaU 0 = (1 - xP) + (-1 + 2 * xP + 3 * xP ^ 2) * motzkinV := by
  rw [areaU, areaGF_zero, ← motzkinW_zero, motzkinW, Function.iterate_zero_apply]

private lemma thetaTilde_two_mul (F : ℚ⟦X⟧) (s : ℕ) :
    2 * thetaTilde^[s] F = thetaTilde^[s] (2 * F) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, thetaTilde, thetaTilde,
      theta0_mul, theta0_ofNat]; ring

private lemma two_mul_areaU_rec {r : ℕ} (hr : 1 ≤ r) :
    2 * areaU r =
      motzkinV * (
        ∑ i ∈ Finset.Ico 1 r, (r.choose i : ℚ⟦X⟧) * (areaU i * areaU (r - i)) +
        ∑ s ∈ Finset.Ico 1 (r + 1), ∑ i ∈ Finset.range (r - s + 1),
          ((r.choose s * (r - s).choose i : ℕ) : ℚ⟦X⟧) *
            (thetaTilde^[s] (areaU i) * areaU (r - s - i))) := by
  have hrec := congrArg (4 * ·) (X_sq_mul_areaGF_rec hr)
  have hlhs : 4 * (xP ^ 2 * areaGF r) = 2 * areaU r := by dsimp [areaU]; ring
  rw [hlhs, ← mul_assoc 4 motzkinV, mul_comm 4 motzkinV, mul_assoc motzkinV, mul_add] at hrec
  rw [hrec]
  congr 1; congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_C_mul, map_natCast]; dsimp [areaU]; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_C_mul, map_natCast, areaU, areaU,
      show 2 * xP ^ 2 * areaGF i = 2 * (xP ^ 2 * areaGF i) by ring, ← thetaTilde_two_mul]; ring

private lemma dt_zero_one : thetaTilde (areaU 0) = -1 + (1 - xP) * motzkinV := by
  rw [thetaTilde, areaU_zero]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((-xP - 3 * xP ^ 2) * motzkinV) * disc_mul_v_sq

private lemma areaU_one :
    areaU 1 = (-1 + xP) * motzkinV + (1 - 2 * xP - xP ^ 2) * motzkinV ^ 2 := by
  have h2 := two_mul_areaU_rec (by omega : 1 ≤ 1)
  rw [show Finset.Ico 1 1 = ∅ from rfl, show Finset.Ico 1 2 = {1} from rfl, Finset.sum_empty,
    zero_add, Finset.sum_singleton, Nat.sub_self, Finset.sum_range_one] at h2
  simp only [Nat.choose_self, mul_one, Nat.cast_one, one_mul, Function.iterate_one] at h2
  rw [dt_zero_one, areaU_zero] at h2
  have hgoal : (2 : ℚ⟦X⟧) * areaU 1 =
      (2 : ℚ⟦X⟧) * ((-1 + xP) * motzkinV + (1 - 2 * xP - xP ^ 2) * motzkinV ^ 2) := by
    rw [h2]; linear_combination ((-1 + xP) * motzkinV) * disc_mul_v_sq
  exact eq_of_natCast_mul_eq (by norm_num : (2 : ℕ) ≠ 0) hgoal

private lemma dt_zero_two :
    thetaTilde^[2] (areaU 0) =
      1 + (-1 + 3 * xP + 5 * xP ^ 2 - 3 * xP ^ 3) * motzkinV ^ 3 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, dt_zero_one, thetaTilde]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X, theta0_v, theta0_one]
  linear_combination motzkinV * disc_mul_v_sq

private lemma dt_one_one :
    thetaTilde (areaU 1) =
      (1 - 3 * xP - 5 * xP ^ 2 + 3 * xP ^ 3) * motzkinV ^ 3 +
        (-1 + 4 * xP + 4 * xP ^ 2 - 12 * xP ^ 3 - 3 * xP ^ 4) * motzkinV ^ 4 := by
  rw [thetaTilde, areaU_one]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_v, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination (-motzkinV + (1 + xP ^ 2) * motzkinV ^ 2) * disc_mul_v_sq

private lemma areaU_two :
    areaU 2 =
      (1 - 4 * xP - 6 * xP ^ 2 + 12 * xP ^ 3 - 3 * xP ^ 4) * motzkinV ^ 4 +
        (-1 + 5 * xP + 4 * xP ^ 2 - 24 * xP ^ 3 + xP ^ 4 + 3 * xP ^ 5) * motzkinV ^ 5 := by
  have h2 := two_mul_areaU_rec (by omega : 1 ≤ 2)
  rw [show Finset.Ico 1 2 = {1} from rfl, show Finset.Ico 1 3 = {1, 2} from rfl,
    Finset.sum_singleton, Finset.sum_pair (by decide)] at h2
  simp only [Finset.sum_range_succ] at h2
  rw [Finset.sum_range_zero, Finset.sum_range_zero, dt_zero_two] at h2
  norm_num [Function.iterate_one] at h2
  rw [dt_zero_one, dt_one_one, areaU_zero, areaU_one] at h2
  have hgoal : (2 : ℚ⟦X⟧) * areaU 2 =
      (2 : ℚ⟦X⟧) * ((1 - 4 * xP - 6 * xP ^ 2 + 12 * xP ^ 3 - 3 * xP ^ 4) * motzkinV ^ 4 +
        (-1 + 5 * xP + 4 * xP ^ 2 - 24 * xP ^ 3 + xP ^ 4 + 3 * xP ^ 5) * motzkinV ^ 5) := by
    rw [h2]
    linear_combination ((-1 + xP) * motzkinV + (-1 - 3 * xP ^ 2) * motzkinV ^ 2 +
      (1 - xP - xP ^ 2 - 3 * xP ^ 3) * motzkinV ^ 3 +
      (2 - 8 * xP - 8 * xP ^ 2 + 24 * xP ^ 3 + 6 * xP ^ 4) * motzkinV ^ 4) * disc_mul_v_sq
  exact eq_of_natCast_mul_eq (by norm_num : (2 : ℕ) ≠ 0) hgoal

private lemma dt_zero_three :
    thetaTilde^[3] (areaU 0) =
      -1 + (1 - 5 * xP + 2 * xP ^ 2 + 26 * xP ^ 3 + 33 * xP ^ 4 - 9 * xP ^ 5) * motzkinV ^ 5 := by
  rw [Function.iterate_succ_apply' thetaTilde 2, dt_zero_two, thetaTilde]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((-1 - 5 * xP ^ 2 + 6 * xP ^ 3) * motzkinV ^ 3) * disc_mul_v_sq

private lemma dt_one_two :
    thetaTilde^[2] (areaU 1) =
      (-1 + 5 * xP - 2 * xP ^ 2 - 26 * xP ^ 3 - 33 * xP ^ 4 + 9 * xP ^ 5) * motzkinV ^ 5 +
        (1 - 6 * xP + 5 * xP ^ 2 + 32 * xP ^ 3 + 27 * xP ^ 4 - 66 * xP ^ 5 - 9 * xP ^ 6) *
          motzkinV ^ 6 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, dt_one_one, thetaTilde]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((1 + 5 * xP ^ 2 - 6 * xP ^ 3) * motzkinV ^ 3 +
    (-1 - 4 * xP ^ 2 + 24 * xP ^ 3 + 9 * xP ^ 4) * motzkinV ^ 4) * disc_mul_v_sq

private lemma dt_two_one :
    thetaTilde (areaU 2) =
      (-1 + 6 * xP - 7 * xP ^ 2 - 36 * xP ^ 3 - 63 * xP ^ 4 + 78 * xP ^ 5 - 9 * xP ^ 6) *
          motzkinV ^ 6 +
        (1 - 7 * xP + 11 * xP ^ 2 + 39 * xP ^ 3 + 27 * xP ^ 4 - 205 * xP ^ 5 - 3 * xP ^ 6 +
          9 * xP ^ 7) * motzkinV ^ 7 := by
  rw [thetaTilde, areaU_two]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((1 + 6 * xP ^ 2 - 24 * xP ^ 3 + 9 * xP ^ 4) * motzkinV ^ 4 +
    (-1 - 4 * xP ^ 2 + 48 * xP ^ 3 - 3 * xP ^ 4 - 12 * xP ^ 5) * motzkinV ^ 5) * disc_mul_v_sq

private lemma areaU_three :
    areaU 3 =
      (-1 + 7 * xP - 15 * xP ^ 2 - 43 * xP ^ 3 - 131 * xP ^ 4 + 309 * xP ^ 5 - 153 * xP ^ 6 +
          27 * xP ^ 7) * motzkinV ^ 7 +
        (1 - 8 * xP + 20 * xP ^ 2 + 40 * xP ^ 3 + 70 * xP ^ 4 - 532 * xP ^ 5 + 192 * xP ^ 6 +
          36 * xP ^ 7 - 27 * xP ^ 8) * motzkinV ^ 8 := by
  have h2 := two_mul_areaU_rec (by omega : 1 ≤ 3)
  rw [show Finset.Ico 1 3 = {1, 2} from rfl, show Finset.Ico 1 4 = {1, 2, 3} from rfl] at h2
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  rw [dt_zero_three, dt_zero_two, dt_one_two] at h2
  norm_num [Function.iterate_one] at h2
  rw [dt_zero_one, dt_one_one, dt_two_one, areaU_zero, areaU_one, areaU_two] at h2
  have hgoal : (2 : ℚ⟦X⟧) * areaU 3 =
      (2 : ℚ⟦X⟧) * ((-1 + 7 * xP - 15 * xP ^ 2 - 43 * xP ^ 3 - 131 * xP ^ 4 + 309 * xP ^ 5 -
          153 * xP ^ 6 + 27 * xP ^ 7) * motzkinV ^ 7 +
        (1 - 8 * xP + 20 * xP ^ 2 + 40 * xP ^ 3 + 70 * xP ^ 4 - 532 * xP ^ 5 + 192 * xP ^ 6 +
          36 * xP ^ 7 - 27 * xP ^ 8) * motzkinV ^ 8) := by
    rw [h2]
    linear_combination ((1 - xP) * motzkinV + (2 - xP + 3 * xP ^ 2) * motzkinV ^ 2 +
      (-2 + 3 * xP + 2 * xP ^ 2 + 3 * xP ^ 3) * motzkinV ^ 3 +
      (2 - 5 * xP - xP ^ 2 - 3 * xP ^ 3 - 9 * xP ^ 4) * motzkinV ^ 4 +
      (4 - 17 * xP - 22 * xP ^ 2 + 50 * xP ^ 3 - 30 * xP ^ 4 - 9 * xP ^ 5) * motzkinV ^ 5 +
      (-5 + 24 * xP + 23 * xP ^ 2 - 100 * xP ^ 3 + 29 * xP ^ 4 - 12 * xP ^ 5 +
        45 * xP ^ 6) * motzkinV ^ 6 +
      (-3 + 21 * xP - 33 * xP ^ 2 - 117 * xP ^ 3 - 81 * xP ^ 4 + 615 * xP ^ 5 + 9 * xP ^ 6 -
        27 * xP ^ 7) * motzkinV ^ 7) * disc_mul_v_sq
  exact eq_of_natCast_mul_eq (by norm_num : (2 : ℕ) ≠ 0) hgoal

private lemma dt_zero_four :
    thetaTilde^[4] (areaU 0) =
      1 + (-1 + 7 * xP - 5 * xP ^ 2 - 17 * xP ^ 3 + 149 * xP ^ 4 + 165 * xP ^ 5 +
        225 * xP ^ 6 - 27 * xP ^ 7) * motzkinV ^ 7 := by
  rw [Function.iterate_succ_apply' thetaTilde 3, dt_zero_three, thetaTilde]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((1 - 2 * xP ^ 2 - 52 * xP ^ 3 - 99 * xP ^ 4 + 36 * xP ^ 5) *
    motzkinV ^ 5) * disc_mul_v_sq

private lemma dt_one_three :
    thetaTilde^[3] (areaU 1) =
      (1 - 7 * xP + 5 * xP ^ 2 + 17 * xP ^ 3 - 149 * xP ^ 4 - 165 * xP ^ 5 - 225 * xP ^ 6 +
          27 * xP ^ 7) * motzkinV ^ 7 +
        (-1 + 8 * xP - 10 * xP ^ 2 - 24 * xP ^ 3 + 220 * xP ^ 4 + 120 * xP ^ 5 +
          330 * xP ^ 6 - 360 * xP ^ 7 - 27 * xP ^ 8) * motzkinV ^ 8 := by
  rw [Function.iterate_succ_apply' thetaTilde 2, dt_one_two, thetaTilde]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((-1 + 2 * xP ^ 2 + 52 * xP ^ 3 + 99 * xP ^ 4 - 36 * xP ^ 5) *
    motzkinV ^ 5 + (1 - 5 * xP ^ 2 - 64 * xP ^ 3 - 81 * xP ^ 4 + 264 * xP ^ 5 +
      45 * xP ^ 6) * motzkinV ^ 6) * disc_mul_v_sq

private lemma dt_two_two :
    thetaTilde^[2] (areaU 2) =
      (1 - 8 * xP + 8 * xP ^ 2 + 8 * xP ^ 3 - 366 * xP ^ 4 - 120 * xP ^ 5 - 768 * xP ^ 6 +
          504 * xP ^ 7 - 27 * xP ^ 8) * motzkinV ^ 8 +
        (-1 + 9 * xP - 14 * xP ^ 2 - 14 * xP ^ 3 + 396 * xP ^ 4 - 208 * xP ^ 5 +
          514 * xP ^ 6 - 1782 * xP ^ 7 - 63 * xP ^ 8 + 27 * xP ^ 9) * motzkinV ^ 9 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, dt_two_one, thetaTilde]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((-1 + 7 * xP ^ 2 + 72 * xP ^ 3 + 189 * xP ^ 4 - 312 * xP ^ 5 +
    45 * xP ^ 6) * motzkinV ^ 6 + (1 - 11 * xP ^ 2 - 78 * xP ^ 3 - 81 * xP ^ 4 +
      820 * xP ^ 5 + 15 * xP ^ 6 - 54 * xP ^ 7) * motzkinV ^ 7) * disc_mul_v_sq

private lemma dt_three_one :
    thetaTilde (areaU 3) =
      (1 - 9 * xP + 10 * xP ^ 2 - 14 * xP ^ 3 - 792 * xP ^ 4 + 460 * xP ^ 5 - 2646 * xP ^ 6 +
          3402 * xP ^ 7 - 1053 * xP ^ 8 + 81 * xP ^ 9) * motzkinV ^ 9 +
        (-1 + 10 * xP - 17 * xP ^ 2 + 8 * xP ^ 3 + 790 * xP ^ 4 - 1268 * xP ^ 5 +
          2010 * xP ^ 6 - 6552 * xP ^ 7 + 1395 * xP ^ 8 + 378 * xP ^ 9 - 81 * xP ^ 10) *
          motzkinV ^ 10 := by
  rw [thetaTilde, areaU_three]
  simp only [theta0_add, theta0_sub, theta0_neg, theta0_mul, theta0_X_pow, theta0_X,
    theta0_v_pow, theta0_one, theta0_ofNat, Nat.cast_ofNat]
  linear_combination ((-1 + 15 * xP ^ 2 + 86 * xP ^ 3 + 393 * xP ^ 4 - 1236 * xP ^ 5 +
    765 * xP ^ 6 - 162 * xP ^ 7) * motzkinV ^ 7 + (1 - 20 * xP ^ 2 - 80 * xP ^ 3 -
      210 * xP ^ 4 + 2128 * xP ^ 5 - 960 * xP ^ 6 - 216 * xP ^ 7 +
      189 * xP ^ 8) * motzkinV ^ 8) * disc_mul_v_sq

private lemma areaU_four :
    areaU 4 =
      (1 - 10 * xP + 9 * xP ^ 2 - 56 * xP ^ 3 - 1726 * xP ^ 4 + 2628 * xP ^ 5 -
          9750 * xP ^ 6 + 16968 * xP ^ 7 - 11331 * xP ^ 8 + 3510 * xP ^ 9 - 243 * xP ^ 10) *
          motzkinV ^ 10 +
        (-1 + 11 * xP - 17 * xP ^ 2 + 47 * xP ^ 3 + 1674 * xP ^ 4 - 4466 * xP ^ 5 +
          9234 * xP ^ 6 - 25010 * xP ^ 7 + 14055 * xP ^ 8 - 1161 * xP ^ 9 - 2241 * xP ^ 10 +
          243 * xP ^ 11) * motzkinV ^ 11 := by
  have h2 := two_mul_areaU_rec (by omega : 1 ≤ 4)
  rw [show Finset.Ico 1 4 = {1, 2, 3} from rfl,
    show Finset.Ico 1 5 = {1, 2, 3, 4} from rfl] at h2
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_zero] at h2
  rw [dt_zero_four, dt_zero_three, dt_one_three, dt_zero_two, dt_one_two, dt_two_two] at h2
  have hc42 : Nat.choose 4 2 = 6 := rfl
  norm_num [Function.iterate_one, hc42] at h2
  rw [dt_zero_one, dt_one_one, dt_two_one, dt_three_one, areaU_zero, areaU_one, areaU_two,
    areaU_three] at h2
  have hgoal : (2 : ℚ⟦X⟧) * areaU 4 =
      (2 : ℚ⟦X⟧) * ((1 - 10 * xP + 9 * xP ^ 2 - 56 * xP ^ 3 - 1726 * xP ^ 4 + 2628 * xP ^ 5 -
          9750 * xP ^ 6 + 16968 * xP ^ 7 - 11331 * xP ^ 8 + 3510 * xP ^ 9 - 243 * xP ^ 10) *
          motzkinV ^ 10 +
        (-1 + 11 * xP - 17 * xP ^ 2 + 47 * xP ^ 3 + 1674 * xP ^ 4 - 4466 * xP ^ 5 +
          9234 * xP ^ 6 - 25010 * xP ^ 7 + 14055 * xP ^ 8 - 1161 * xP ^ 9 - 2241 * xP ^ 10 +
          243 * xP ^ 11) * motzkinV ^ 11) := by
    rw [h2]
    linear_combination ((-1 + xP) * motzkinV + (-3 + 2 * xP - 3 * xP ^ 2) * motzkinV ^ 2 +
      (3 - 5 * xP - 3 * xP ^ 2 - 3 * xP ^ 3) * motzkinV ^ 3 +
      (-3 + 8 * xP + 2 * xP ^ 2 + 9 * xP ^ 4) * motzkinV ^ 4 +
      (-3 + 13 * xP + 34 * xP ^ 2 - 54 * xP ^ 3 + 33 * xP ^ 4 + 9 * xP ^ 5) * motzkinV ^ 5 +
      (3 - 16 * xP - 29 * xP ^ 2 + 116 * xP ^ 3 - 3 * xP ^ 4 - 36 * xP ^ 5 -
        27 * xP ^ 6) * motzkinV ^ 6 +
      (-11 + 67 * xP - 39 * xP ^ 2 - 353 * xP ^ 3 - 17 * xP ^ 4 + 441 * xP ^ 5 -
        189 * xP ^ 6 - 27 * xP ^ 7) * motzkinV ^ 7 +
      (-2 + 16 * xP - 44 * xP ^ 2 - 112 * xP ^ 3 - 600 * xP ^ 4 + 1088 * xP ^ 5 -
        1164 * xP ^ 6 - 144 * xP ^ 7 + 162 * xP ^ 8) * motzkinV ^ 8 +
      (14 - 112 * xP + 200 * xP ^ 2 + 768 * xP ^ 3 + 700 * xP ^ 4 - 5016 * xP ^ 5 +
        6192 * xP ^ 6 - 1704 * xP ^ 7 + 3582 * xP ^ 8 - 432 * xP ^ 9) * motzkinV ^ 9 +
      (4 - 40 * xP + 68 * xP ^ 2 - 32 * xP ^ 3 - 3160 * xP ^ 4 + 5072 * xP ^ 5 -
        8040 * xP ^ 6 + 26208 * xP ^ 7 - 5580 * xP ^ 8 - 1512 * xP ^ 9 +
        324 * xP ^ 10) * motzkinV ^ 10) * disc_mul_v_sq
  exact eq_of_natCast_mul_eq (by norm_num : (2 : ℕ) ≠ 0) hgoal

private lemma coeff_add_three_natCast_mul_X_areaU (m r n : ℕ) :
    PowerSeries.coeff (n + 3) ((m : ℚ⟦X⟧) * (xP * areaU r)) =
      2 * (m : ℚ) * (motzkinAreaPowerSum r n : ℚ) := by
  rw [areaU, show (m : ℚ⟦X⟧) * (xP * (2 * xP ^ 2 * areaGF r)) =
      xP ^ 3 * (PowerSeries.C (2 * (m : ℚ)) * areaGF r) by
        rw [map_mul, map_ofNat, map_natCast]; ring,
    xP, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul, coeff_areaGF]

private lemma coeff_add_three_natCast_mul_X_cube (m : ℕ) (F : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 3) ((m : ℚ⟦X⟧) * xP ^ 3 * F) = (m : ℚ) * PowerSeries.coeff n F := by
  rw [show (m : ℚ⟦X⟧) * xP ^ 3 * F = xP ^ 3 * (PowerSeries.C (m : ℚ) * F) by
      rw [map_natCast]; ring,
    xP, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul]

private lemma coeff_add_three_natCast_mul_X_motzkinW (m k n : ℕ) :
    PowerSeries.coeff (n + 3) ((m : ℚ⟦X⟧) * (xP * motzkinW k)) =
      2 * (m : ℚ) * (n : ℚ) ^ k * (Nat.motzkin n : ℚ) := by
  rw [← map_natCast PowerSeries.C m, PowerSeries.coeff_C_mul, coeff_add_three_X_mul_motzkinW]; ring

private lemma coeff_add_three_natCast_mul_motzkinW (m k n : ℕ) :
    PowerSeries.coeff (n + 3) ((m : ℚ⟦X⟧) * motzkinW k) =
      2 * (m : ℚ) * ((n : ℚ) + 1) ^ k * (Nat.motzkin (n + 1) : ℚ) := by
  rw [← map_natCast PowerSeries.C m, PowerSeries.coeff_C_mul, coeff_add_three_motzkinW]; ring

/-- Explicit closed-form formula for the first Motzkin area power sum $M_1(n)$:
$$M_1(n) = (-n - 1) M_n + \frac{3^{n + 1}}{4} + \frac{(-1)^n}{4}.$$ -/
theorem motzkinAreaPowerSum_one_eq (n : ℕ) :
    (motzkinAreaPowerSum 1 n : ℚ) =
      (-(n : ℚ) - 1) * (Nat.motzkin n : ℚ) + (3 : ℚ) ^ (n + 1) / 4 + (-1 : ℚ) ^ n / 4 := by
  have hgf : ((2 : ℕ) : ℚ⟦X⟧) * (xP * areaU 1) =
      -((2 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 0) - ((2 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 1) +
        ((3 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 1 +
        ((1 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 1 := by
    push_cast
    rw [areaU_one, motzkinW_zero, motzkinW_one, geomPow_three_eq, geomPow_neg_one_eq]
    linear_combination (2 * xP) * disc_mul_v_sq
  have hc := congrArg (PowerSeries.coeff (n + 3)) hgf
  simp only [map_add, map_sub, neg_mul, map_neg, coeff_add_three_natCast_mul_X_areaU,
    coeff_add_three_natCast_mul_X_motzkinW, coeff_add_three_natCast_mul_X_cube,
    coeff_geomPow_one] at hc
  push_cast at hc; rw [pow_succ]; linarith

/-- Explicit closed-form formula for the second Motzkin area power sum $M_2(n)$. -/
theorem motzkinAreaPowerSum_two_eq (n : ℕ) :
    (motzkinAreaPowerSum 2 n : ℚ) =
      ((25 / 36 : ℚ) * (n : ℚ) ^ 3 + (11 / 3 : ℚ) * (n : ℚ) ^ 2 +
          (191 / 36 : ℚ) * (n : ℚ) + 7 / 3) * (Nat.motzkin n : ℚ) +
        (-(5 / 36 : ℚ) * (n : ℚ) ^ 3 - (2 / 3 : ℚ) * (n : ℚ) ^ 2 -
          (31 / 36 : ℚ) * (n : ℚ) - 1 / 3) * (Nat.motzkin (n + 1) : ℚ) +
        (-(3 : ℚ) * (n : ℚ) / 2 - 3 / 2) * (3 : ℚ) ^ n +
        (-(n : ℚ) / 2 - 1 / 2) * (-1 : ℚ) ^ n := by
  have hgf : ((36 : ℕ) : ℚ⟦X⟧) * (xP * areaU 2) =
      ((84 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 0) + ((191 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 1) +
        ((132 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 2) + ((25 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 3) +
        ((2 : ℕ) : ℚ⟦X⟧) * motzkinW 1 - ((9 : ℕ) : ℚ⟦X⟧) * motzkinW 2 -
        ((5 : ℕ) : ℚ⟦X⟧) * motzkinW 3 - ((108 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 2 -
        ((36 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 2 := by
    push_cast
    rw [areaU_two, motzkinW_zero, motzkinW_one, motzkinW_two, motzkinW_three, geomPow_three_eq,
      geomPow_neg_one_eq]
    linear_combination ((36 * xP) + (4 + 292 * xP - 411 * xP ^ 2 - 321 * xP ^ 3) * motzkinV +
      (36 * xP - 72 * xP ^ 2 - 108 * xP ^ 3) * motzkinV ^ 2 +
      (40 - 361 * xP + 628 * xP ^ 2 + 1002 * xP ^ 3 - 816 * xP ^ 4 -
        225 * xP ^ 5) * motzkinV ^ 3) * disc_mul_v_sq
  have hc := congrArg (PowerSeries.coeff (n + 3)) hgf
  simp only [map_add, map_sub, coeff_add_three_natCast_mul_X_areaU,
    coeff_add_three_natCast_mul_X_motzkinW, coeff_add_three_natCast_mul_motzkinW,
    coeff_add_three_natCast_mul_X_cube, coeff_geomPow_two] at hc
  push_cast at hc; linarith

/-- Explicit closed-form formula for the third Motzkin area power sum $M_3(n)$. -/
theorem motzkinAreaPowerSum_three_eq (n : ℕ) :
    (motzkinAreaPowerSum 3 n : ℚ) =
      (-(25 / 12 : ℚ) * (n : ℚ) ^ 4 - (133 / 12 : ℚ) * (n : ℚ) ^ 3 -
          (251 / 12 : ℚ) * (n : ℚ) ^ 2 - (203 / 12 : ℚ) * (n : ℚ) - 5) *
          (Nat.motzkin n : ℚ) +
        ((5 / 12 : ℚ) * (n : ℚ) ^ 4 + (29 / 12 : ℚ) * (n : ℚ) ^ 3 +
          (55 / 12 : ℚ) * (n : ℚ) ^ 2 + (43 / 12 : ℚ) * (n : ℚ) + 1) *
          (Nat.motzkin (n + 1) : ℚ) +
        ((15 / 64 : ℚ) * (n : ℚ) ^ 3 + (207 / 64 : ℚ) * (n : ℚ) ^ 2 +
          (1521 / 256 : ℚ) * (n : ℚ) + 1503 / 512) * (3 : ℚ) ^ n +
        ((15 / 64 : ℚ) * (n : ℚ) ^ 3 + (93 / 64 : ℚ) * (n : ℚ) ^ 2 +
          (585 / 256 : ℚ) * (n : ℚ) + 545 / 512) * (-1 : ℚ) ^ n := by
  have hgf : ((768 : ℕ) : ℚ⟦X⟧) * (xP * areaU 3) =
      -((3840 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 0) - ((12992 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 1) -
        ((16064 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 2) - ((8512 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 3) -
        ((1600 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 4) - ((128 : ℕ) : ℚ⟦X⟧) * motzkinW 2 +
        ((576 : ℕ) : ℚ⟦X⟧) * motzkinW 3 + ((320 : ℕ) : ℚ⟦X⟧) * motzkinW 4 -
        ((9 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 1 -
        ((3258 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 2 +
        ((5616 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 3 +
        ((2160 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 4 -
        ((3 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 1 -
        ((666 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 2 +
        ((144 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 3 +
        ((2160 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 4 := by
    push_cast
    rw [areaU_three, motzkinW_zero, motzkinW_one, motzkinW_two, motzkinW_three, motzkinW_four,
      geomPow_three_eq, geomPow_neg_one_eq]
    linear_combination ((768 * xP) +
      (-22144 * xP + 31296 * xP ^ 2 + 27456 * xP ^ 3) * motzkinV +
      (768 * xP - 1536 * xP ^ 2 - 2316 * xP ^ 3) * motzkinV ^ 2 +
      (512 + 40448 * xP - 134400 * xP ^ 2 - 110592 * xP ^ 3 + 189696 * xP ^ 4 +
        62208 * xP ^ 5) * motzkinV ^ 3 +
      (768 * xP - 3072 * xP ^ 2 - 5472 * xP ^ 3 + 6720 * xP ^ 4 - 2304 * xP ^ 5) * motzkinV ^ 4 +
      (5120 - 52288 * xP + 135040 * xP ^ 2 + 87616 * xP ^ 3 - 540672 * xP ^ 4 -
        410304 * xP ^ 5 + 286848 * xP ^ 6 + 43200 * xP ^ 7) * motzkinV ^ 5 +
      (768 * xP - 4608 * xP ^ 2 + 4128 * xP ^ 3 + 42432 * xP ^ 4 + 21408 * xP ^ 5 -
        13824 * xP ^ 6 + 6912 * xP ^ 7) * motzkinV ^ 6) * disc_mul_v_sq
  have hc := congrArg (PowerSeries.coeff (n + 3)) hgf
  simp only [map_add, map_sub, neg_mul, map_neg, coeff_add_three_natCast_mul_X_areaU,
    coeff_add_three_natCast_mul_X_motzkinW, coeff_add_three_natCast_mul_motzkinW,
    coeff_add_three_natCast_mul_X_cube, coeff_geomPow_one, coeff_geomPow_two,
    coeff_geomPow_three, coeff_geomPow_four] at hc
  push_cast at hc; linarith

/-- Explicit closed-form formula for the fourth Motzkin area power sum $M_4(n)$. -/
theorem motzkinAreaPowerSum_four_eq (n : ℕ) :
    (motzkinAreaPowerSum 4 n : ℚ) =
      ((221 / 324 : ℚ) * (n : ℚ) ^ 6 + (31441 / 3780 : ℚ) * (n : ℚ) ^ 5 +
          (411613 / 11340 : ℚ) * (n : ℚ) ^ 4 + (72251 / 945 : ℚ) * (n : ℚ) ^ 3 +
          (34189 / 405 : ℚ) * (n : ℚ) ^ 2 + (59401 / 1260 : ℚ) * (n : ℚ) + 3314 / 315) *
          (Nat.motzkin n : ℚ) +
        (-(221 / 1134 : ℚ) * (n : ℚ) ^ 6 - (1409 / 630 : ℚ) * (n : ℚ) ^ 5 -
          (27248 / 2835 : ℚ) * (n : ℚ) ^ 4 - (10781 / 540 : ℚ) * (n : ℚ) ^ 3 -
          (122653 / 5670 : ℚ) * (n : ℚ) ^ 2 - (6349 / 540 : ℚ) * (n : ℚ) - 794 / 315) *
          (Nat.motzkin (n + 1) : ℚ) +
        (-(15 / 16 : ℚ) * (n : ℚ) ^ 4 - (63 / 8 : ℚ) * (n : ℚ) ^ 3 -
          (1197 / 64 : ℚ) * (n : ℚ) ^ 2 - (2241 / 128 : ℚ) * (n : ℚ) - 735 / 128) *
          (3 : ℚ) ^ n +
        (-(15 / 16 : ℚ) * (n : ℚ) ^ 4 - (19 / 4 : ℚ) * (n : ℚ) ^ 3 -
          (573 / 64 : ℚ) * (n : ℚ) ^ 2 - (947 / 128 : ℚ) * (n : ℚ) - 289 / 128) *
          (-1 : ℚ) ^ n := by
  have hgf : ((181440 : ℕ) : ℚ⟦X⟧) * (xP * areaU 4) =
      ((1908864 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 0) +
        ((8553744 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 1) +
        ((15316672 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 2) +
        ((13872192 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 3) +
        ((6585808 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 4) +
        ((1509168 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 5) +
        ((123760 : ℕ) : ℚ⟦X⟧) * (xP * motzkinW 6) + ((7968 : ℕ) : ℚ⟦X⟧) * motzkinW 1 +
        ((6640 : ℕ) : ℚ⟦X⟧) * motzkinW 2 + ((2352 : ℕ) : ℚ⟦X⟧) * motzkinW 3 -
        ((245312 : ℕ) : ℚ⟦X⟧) * motzkinW 4 - ((193632 : ℕ) : ℚ⟦X⟧) * motzkinW 5 -
        ((35360 : ℕ) : ℚ⟦X⟧) * motzkinW 6 - ((893025 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 2 +
        ((3708180 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 3 +
        ((3265920 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 4 -
        ((8164800 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow 3 ^ 5 +
        ((99225 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 2 -
        ((2823660 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 3 +
        ((10069920 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 4 -
        ((8164800 : ℕ) : ℚ⟦X⟧) * xP ^ 3 * geomPow (-1) ^ 5 := by
    push_cast
    rw [areaU_four, motzkinW_zero, motzkinW_one, motzkinW_two, motzkinW_three, motzkinW_four,
      motzkinW_five, motzkinW_six, geomPow_three_eq, geomPow_neg_one_eq]
    linear_combination ((181440 * xP) +
      (15936 + 15174720 * xP - 21867408 * xP ^ 2 - 19934640 * xP ^ 3) * motzkinV +
      (181440 * xP - 362880 * xP ^ 2 - 544320 * xP ^ 3) * motzkinV ^ 2 +
      (-10624 - 46037520 * xP + 146911840 * xP ^ 2 + 115986624 * xP ^ 3 -
        216238368 * xP ^ 4 - 78046128 * xP ^ 5) * motzkinV ^ 3 +
      (181440 * xP - 725760 * xP ^ 2 - 1156680 * xP ^ 3 - 204120 * xP ^ 4 +
        1632960 * xP ^ 5) * motzkinV ^ 4 +
      (8192 + 64864832 * xP - 329729360 * xP ^ 2 + 30017488 * xP ^ 3 +
        1358446752 * xP ^ 4 + 588827616 * xP ^ 5 - 818302608 * xP ^ 6 -
        140410800 * xP ^ 7) * motzkinV ^ 5 +
      (181440 * xP - 1088640 * xP ^ 2 + 635040 * xP ^ 3 + 40824000 * xP ^ 4 -
        59603040 * xP ^ 5 + 77293440 * xP ^ 6 - 4898880 * xP ^ 7) * motzkinV ^ 6 +
      (3933184 - 68244736 * xP + 313904832 * xP ^ 2 - 153662528 * xP ^ 3 -
        1499406592 * xP ^ 4 + 1628642688 * xP ^ 5 + 4601562240 * xP ^ 6 +
        2430758016 * xP ^ 7 - 1334187072 * xP ^ 8 - 112218048 * xP ^ 9) * motzkinV ^ 7 +
      (181440 * xP - 1451520 * xP ^ 2 + 15603840 * xP ^ 3 - 64955520 * xP ^ 4 +
        420215040 * xP ^ 5 - 1000460160 * xP ^ 6 + 838252800 * xP ^ 7 -
        222082560 * xP ^ 8 + 14696640 * xP ^ 9) * motzkinV ^ 8 +
      (-2263040 + 28141920 * xP - 110829520 * xP ^ 2 + 48982000 * xP ^ 3 +
        637936320 * xP ^ 4 - 297899200 * xP ^ 5 - 1292442720 * xP ^ 6 +
        4623690720 * xP ^ 7 + 3398420160 * xP ^ 8 + 3241490400 * xP ^ 9 -
        737897040 * xP ^ 10 - 30073680 * xP ^ 11) * motzkinV ^ 9) * disc_mul_v_sq
  have hc := congrArg (PowerSeries.coeff (n + 3)) hgf
  simp only [map_add, map_sub, coeff_add_three_natCast_mul_X_areaU,
    coeff_add_three_natCast_mul_X_motzkinW, coeff_add_three_natCast_mul_motzkinW,
    coeff_add_three_natCast_mul_X_cube, coeff_geomPow_two, coeff_geomPow_three,
    coeff_geomPow_four, coeff_geomPow_five] at hc
  push_cast at hc; linarith

end Papers.arxiv_2405_03079
