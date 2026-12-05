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
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Combinatorics.LatticePath.Asymptotics
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Exponential Structure for Motzkin Area Power Sums

Proof of the general structural theorem expressing every $r$-th power sum $M_r(n)$ of areas under
Motzkin excursions of length $n$ as a linear combination of $M_n$, $M_{n + 1}$, $3^n$, and
$(-1)^n$ with rational polynomial coefficients in $n$.

## Main declarations

- `Papers.arxiv_2405_03079.exists_poly_motzkinAreaPowerSum`: existence of polynomials
  $Q_1, Q_2, Q_3, Q_4 \in \mathbb{Q}[X]$ for every $r \in \mathbb{N}$ such that
  $M_r(n) = Q_1(n) M_n + Q_2(n) M_{n + 1} + Q_3(n) 3^n + Q_4(n) (-1)^n$ for all $n \in \mathbb{N}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.03079v1`, lines 94–103):

- Polynomial-exponential format of $M_r(n)$ (Fact 2, lines 94–103):
  `Papers.arxiv_2405_03079.exists_poly_motzkinAreaPowerSum`.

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

private lemma theta0_zero : theta0 0 = 0 := by simp [theta0]
private lemma theta0_one : theta0 1 = 0 := by simp [theta0]
private lemma theta0_add (A B : ℚ⟦X⟧) : theta0 (A + B) = theta0 A + theta0 B := by
  rw [theta0, theta0, theta0, map_add, mul_add]
private lemma theta0_smul (c : ℚ) (A : ℚ⟦X⟧) : theta0 (c • A) = c • theta0 A := by
  rw [theta0, theta0, smul_eq_C_mul, smul_eq_C_mul, Derivation.leibniz, PowerSeries.derivative_C,
    smul_zero, add_zero, smul_eq_mul]; ring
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

/-! ### General polynomial-exponential structure for all $r \in \mathbb{N}$ -/

private def InMotzkinSpan (F : ℚ⟦X⟧) : Prop :=
  ∃ Q₁ Q₂ Q₃ Q₄ : Polynomial ℚ, ∀ n : ℕ,
    PowerSeries.coeff n F =
      Q₁.eval (n : ℚ) * (Nat.motzkin n : ℚ) + Q₂.eval (n : ℚ) * (Nat.motzkin (n + 1) : ℚ) +
        Q₃.eval (n : ℚ) * (3 : ℚ) ^ n + Q₄.eval (n : ℚ) * (-1 : ℚ) ^ n

private def InRatSpan (F : ℚ⟦X⟧) : Prop :=
  ∃ Q₃ Q₄ : Polynomial ℚ, ∀ n : ℕ,
    PowerSeries.coeff n F = Q₃.eval (n : ℚ) * (3 : ℚ) ^ n + Q₄.eval (n : ℚ) * (-1 : ℚ) ^ n

private lemma InRatSpan.to_inMotzkinSpan {F : ℚ⟦X⟧} (hF : InRatSpan F) : InMotzkinSpan F := by
  obtain ⟨Q₃, Q₄, h⟩ := hF; exact ⟨0, 0, Q₃, Q₄, fun n ↦ by simp [h n]⟩

private lemma inMotzkinSpan_zero : InMotzkinSpan 0 := ⟨0, 0, 0, 0, fun _ ↦ by simp⟩
private lemma inMotzkinSpan_motzkinM : InMotzkinSpan motzkinM := ⟨1, 0, 0, 0, fun _ ↦ by simp⟩

private lemma InMotzkinSpan.add {A B : ℚ⟦X⟧} (hA : InMotzkinSpan A) (hB : InMotzkinSpan B) :
    InMotzkinSpan (A + B) := by
  obtain ⟨P₁, P₂, P₃, P₄, hA⟩ := hA; obtain ⟨Q₁, Q₂, Q₃, Q₄, hB⟩ := hB
  refine ⟨P₁ + Q₁, P₂ + Q₂, P₃ + Q₃, P₄ + Q₄, fun n ↦ ?_⟩
  rw [map_add, hA n, hB n]; simp only [Polynomial.eval_add]; ring
private lemma InMotzkinSpan.smul (c : ℚ) {A : ℚ⟦X⟧} (hA : InMotzkinSpan A) :
    InMotzkinSpan (c • A) := by
  obtain ⟨Q₁, Q₂, Q₃, Q₄, hA⟩ := hA
  refine ⟨Polynomial.C c * Q₁, Polynomial.C c * Q₂, Polynomial.C c * Q₃, Polynomial.C c * Q₄,
    fun n ↦ ?_⟩
  rw [PowerSeries.coeff_smul, smul_eq_mul, hA n]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
private lemma InMotzkinSpan.sub {A B : ℚ⟦X⟧} (hA : InMotzkinSpan A) (hB : InMotzkinSpan B) :
    InMotzkinSpan (A - B) := by
  rw [sub_eq_add_neg, show -B = (-1 : ℚ) • B by simp]; exact hA.add (hB.smul (-1))
private lemma InMotzkinSpan.theta0_mem {A : ℚ⟦X⟧} (hA : InMotzkinSpan A) :
    InMotzkinSpan (theta0 A) := by
  obtain ⟨Q₁, Q₂, Q₃, Q₄, hA⟩ := hA
  refine ⟨Polynomial.X * Q₁, Polynomial.X * Q₂, Polynomial.X * Q₃, Polynomial.X * Q₄, fun n ↦ ?_⟩
  rw [coeff_theta0, hA n]; simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring

private lemma InRatSpan.add {A B : ℚ⟦X⟧} (hA : InRatSpan A) (hB : InRatSpan B) :
    InRatSpan (A + B) := by
  obtain ⟨P₃, P₄, hA⟩ := hA; obtain ⟨Q₃, Q₄, hB⟩ := hB
  refine ⟨P₃ + Q₃, P₄ + Q₄, fun n ↦ ?_⟩
  rw [map_add, hA n, hB n]; simp only [Polynomial.eval_add]; ring
private lemma InRatSpan.smul (c : ℚ) {A : ℚ⟦X⟧} (hA : InRatSpan A) : InRatSpan (c • A) := by
  obtain ⟨Q₃, Q₄, hA⟩ := hA
  refine ⟨Polynomial.C c * Q₃, Polynomial.C c * Q₄, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_smul, smul_eq_mul, hA n]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
private lemma InRatSpan.sub {A B : ℚ⟦X⟧} (hA : InRatSpan A) (hB : InRatSpan B) :
    InRatSpan (A - B) := by
  rw [sub_eq_add_neg, show -B = (-1 : ℚ) • B by simp]; exact hA.add (hB.smul (-1))
private lemma InRatSpan.theta0_mem {A : ℚ⟦X⟧} (hA : InRatSpan A) : InRatSpan (theta0 A) := by
  obtain ⟨Q₃, Q₄, hA⟩ := hA
  refine ⟨Polynomial.X * Q₃, Polynomial.X * Q₄, fun n ↦ ?_⟩
  rw [coeff_theta0, hA n]; simp only [Polynomial.eval_mul, Polynomial.eval_X]; ring

private lemma InRatSpan.derivative_mem {A : ℚ⟦X⟧} (hA : InRatSpan A) : InRatSpan (d⁄dX A) := by
  obtain ⟨Q₃, Q₄, hA⟩ := hA
  refine ⟨3 * (Polynomial.X + 1) * Q₃.comp (Polynomial.X + 1),
    -(Polynomial.X + 1) * Q₄.comp (Polynomial.X + 1), fun n ↦ ?_⟩
  rw [PowerSeries.coeff_derivative, hA (n + 1)]
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_comp, Nat.cast_add, Nat.cast_one,
    pow_succ]; ring

private noncomputable def shift1 (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) F
private noncomputable def shift2 (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2) F

private lemma coeff_shift1 (F : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (shift1 F) = PowerSeries.coeff (n + 1) F := PowerSeries.coeff_mk n _
private lemma coeff_shift2 (F : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (shift2 F) = PowerSeries.coeff (n + 2) F := PowerSeries.coeff_mk n _
private lemma shift2_zero : shift2 0 = 0 := by ext n; simp [coeff_shift2]
private lemma shift2_add (A B : ℚ⟦X⟧) : shift2 (A + B) = shift2 A + shift2 B := by
  ext n; simp [coeff_shift2]
private lemma shift2_sub (A B : ℚ⟦X⟧) : shift2 (A - B) = shift2 A - shift2 B := by
  ext n; simp [coeff_shift2]
private lemma shift2_smul (c : ℚ) (A : ℚ⟦X⟧) : shift2 (c • A) = c • shift2 A := by
  ext n; simp [coeff_shift2]
private lemma shift2_X_mul (F : ℚ⟦X⟧) : shift2 (xP * F) = shift1 F := by
  ext n; rw [coeff_shift2, coeff_shift1, xP, PowerSeries.coeff_succ_X_mul]
private lemma shift2_X_sq_mul (F : ℚ⟦X⟧) : shift2 (xP ^ 2 * F) = F := by
  ext n; rw [coeff_shift2, xP, PowerSeries.coeff_X_pow_mul]
private lemma shift2_eq_shift1_shift1 (F : ℚ⟦X⟧) : shift2 F = shift1 (shift1 F) := by
  ext n; rw [coeff_shift2, coeff_shift1, coeff_shift1]

private lemma shift2_theta0 (F : ℚ⟦X⟧) :
    shift2 (theta0 F) = theta0 (shift2 F) + (2 : ℚ) • shift2 F := by
  ext n
  rw [coeff_shift2, coeff_theta0, map_add, coeff_theta0, PowerSeries.coeff_smul, coeff_shift2,
    smul_eq_mul]; push_cast; ring

private lemma InRatSpan.shift1_mem {A : ℚ⟦X⟧} (hA : InRatSpan A) : InRatSpan (shift1 A) := by
  obtain ⟨Q₃, Q₄, hA⟩ := hA
  refine ⟨3 * Q₃.comp (Polynomial.X + 1), -Q₄.comp (Polynomial.X + 1), fun n ↦ ?_⟩
  rw [coeff_shift1, hA (n + 1)]
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one,
    pow_succ]; ring

private lemma motzkin_quad_and_deriv :
    (xP ^ 2 * motzkinM ^ 2 + xP * motzkinM + 1 - motzkinM = 0) ∧
      (2 * xP * motzkinM ^ 2 + 2 * xP ^ 2 * motzkinM * d⁄dX motzkinM + motzkinM +
        xP * d⁄dX motzkinM - d⁄dX motzkinM = 0) := by
  have hm : xP ^ 2 * motzkinM ^ 2 + xP * motzkinM + 1 - motzkinM = 0 := by
    have h0 := PowerSeries.motzkinSeries_eq ℚ
    dsimp [xP, motzkinM]; linear_combination h0
  refine ⟨hm, ?_⟩
  have hd0 := congrArg d⁄dX hm
  dsimp [xP] at hd0 ⊢
  simp only [map_sub, map_add, map_zero, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, smul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one] at hd0
  linear_combination hd0

private lemma motzkin_ode :
    xP * (1 - 2 * xP - 3 * xP ^ 2) * d⁄dX motzkinM + (2 - 3 * xP - 3 * xP ^ 2) * motzkinM = 2 := by
  obtain ⟨hm, hd⟩ := motzkin_quad_and_deriv
  linear_combination (-4 * xP ^ 3 * d⁄dX motzkinM - 4 * xP ^ 2 * motzkinM - 2) * hm -
    xP * (1 - xP - 2 * xP ^ 2 * motzkinM) * hd

private lemma motzkin_three_term_rec (n : ℕ) :
    ((n : ℚ) + 4) * (Nat.motzkin (n + 2) : ℚ) =
      (2 * (n : ℚ) + 5) * (Nat.motzkin (n + 1) : ℚ) + 3 * ((n : ℚ) + 1) * (Nat.motzkin n : ℚ) := by
  have hrew : xP * (1 - 2 * xP - 3 * xP ^ 2) * d⁄dX motzkinM +
      (2 - 3 * xP - 3 * xP ^ 2) * motzkinM =
      theta0 motzkinM - 2 * xP * theta0 motzkinM - 3 * xP ^ 2 * theta0 motzkinM +
        2 * motzkinM - 3 * xP * motzkinM - 3 * xP ^ 2 * motzkinM := by dsimp [theta0]; ring
  have hc := congrArg (PowerSeries.coeff (n + 2)) (hrew ▸ motzkin_ode)
  have hc2 : PowerSeries.coeff (n + 2) (2 : ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have h1 : PowerSeries.coeff (n + 2) (2 * xP * theta0 motzkinM) =
      2 * ((n : ℚ) + 1) * (Nat.motzkin (n + 1) : ℚ) := by
    rw [mul_assoc, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, xP,
      PowerSeries.coeff_succ_X_mul, coeff_theta0, PowerSeries.coeff_motzkinSeries]; push_cast; ring
  have h2 : PowerSeries.coeff (n + 2) (3 * xP ^ 2 * theta0 motzkinM) =
      3 * (n : ℚ) * (Nat.motzkin n : ℚ) := by
    rw [mul_assoc, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul, xP,
      PowerSeries.coeff_X_pow_mul, coeff_theta0, PowerSeries.coeff_motzkinSeries]; ring
  have h3 : PowerSeries.coeff (n + 2) (2 * motzkinM) = 2 * (Nat.motzkin (n + 2) : ℚ) := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, PowerSeries.coeff_motzkinSeries]
  have h4 : PowerSeries.coeff (n + 2) (3 * xP * motzkinM) = 3 * (Nat.motzkin (n + 1) : ℚ) := by
    rw [mul_assoc, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul, xP,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_motzkinSeries]
  have h5 : PowerSeries.coeff (n + 2) (3 * xP ^ 2 * motzkinM) = 3 * (Nat.motzkin n : ℚ) := by
    rw [mul_assoc, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul, xP,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_motzkinSeries]
  rw [map_sub, map_sub, map_add, map_sub, map_sub, coeff_theta0, PowerSeries.coeff_motzkinSeries,
    h1, h2, h3, h4, h5, hc2] at hc
  push_cast at hc; linarith

private lemma two_mul_motzkinV_eq :
    2 * motzkinV = (2 - xP) * motzkinM + (xP - xP ^ 2) * d⁄dX motzkinM := by
  obtain ⟨hm, hd⟩ := motzkin_quad_and_deriv
  have hprod : (1 - xP - 2 * xP ^ 2 * motzkinM) *
      ((2 - xP) * motzkinM + (xP - xP ^ 2) * d⁄dX motzkinM) = 2 := by
    linear_combination -2 * hm - (xP - xP ^ 2) * hd
  linear_combination ((2 - xP) * motzkinM + (xP - xP ^ 2) * d⁄dX motzkinM) *
    one_sub_X_sub_two_X_sq_mul_M_mul_v - motzkinV * hprod

private lemma coeff_motzkinV (n : ℕ) :
    PowerSeries.coeff n motzkinV =
      ((5 * (n : ℚ) + 9) / 6) * (Nat.motzkin n : ℚ) -
        (((n : ℚ) + 3) / 6) * (Nat.motzkin (n + 1) : ℚ) := by
  have h2 := congrArg (PowerSeries.coeff n)
    (show (2 : ℚ) • motzkinV =
        (2 : ℚ) • motzkinM - xP * motzkinM + theta0 motzkinM - xP * theta0 motzkinM by
      rw [smul_eq_C_mul, smul_eq_C_mul, map_ofNat, two_mul_motzkinV_eq, theta0]; ring)
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, map_add, map_sub, PowerSeries.coeff_smul,
    smul_eq_mul, coeff_theta0, PowerSeries.coeff_motzkinSeries] at h2
  dsimp [xP] at h2
  rcases n with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul] at h2
    norm_num [Nat.motzkin_zero, Nat.motzkin_one] at h2 ⊢; linarith
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_theta0,
      PowerSeries.coeff_motzkinSeries] at h2
    have hrec := motzkin_three_term_rec k
    push_cast at h2 ⊢; linarith

private lemma inMotzkinSpan_motzkinV : InMotzkinSpan motzkinV := by
  refine ⟨Polynomial.C (5 / 6) * Polynomial.X + Polynomial.C (3 / 2),
    -Polynomial.C (1 / 6) * Polynomial.X - Polynomial.C (1 / 2), 0, 0, fun n ↦ ?_⟩
  rw [coeff_motzkinV n]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]; ring

private lemma coeff_succ_motzkinV (n : ℕ) :
    PowerSeries.coeff (n + 1) motzkinV =
      -(((n : ℚ) + 1) / 2) * (Nat.motzkin n : ℚ) +
        (((n : ℚ) + 3) / 2) * (Nat.motzkin (n + 1) : ℚ) := by
  rw [coeff_motzkinV (n + 1)]; have hrec := motzkin_three_term_rec n; push_cast; linarith

private lemma inMotzkinSpan_shift1_motzkinV : InMotzkinSpan (shift1 motzkinV) := by
  refine ⟨-Polynomial.C (1 / 2) * (Polynomial.X + 1),
    Polynomial.C (1 / 2) * (Polynomial.X + 3), 0, 0, fun n ↦ ?_⟩
  rw [coeff_shift1, coeff_succ_motzkinV]
  simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero]; ring

private lemma inMotzkinSpan_derivative_motzkinV : InMotzkinSpan (d⁄dX motzkinV) := by
  refine ⟨-Polynomial.C (1 / 2) * (Polynomial.X + 1) ^ 2,
    Polynomial.C (1 / 2) * (Polynomial.X + 1) * (Polynomial.X + 3), 0, 0, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_derivative, coeff_succ_motzkinV]
  simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_zero]; ring

private noncomputable def diffOpL (F : ℚ⟦X⟧) : ℚ⟦X⟧ := xP * d⁄dX (d⁄dX F) + 4 * d⁄dX F

private lemma coeff_diffOpL (F : ℚ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (diffOpL F) =
      ((n : ℚ) + 4) * ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) F := by
  rw [diffOpL, map_add, show xP * d⁄dX (d⁄dX F) = theta0 (d⁄dX F) from rfl, coeff_theta0,
    ← map_ofNat PowerSeries.C 4, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]; ring

private lemma InMotzkinSpan.diffOpL_mem {F : ℚ⟦X⟧} (hF : InMotzkinSpan F) :
    InMotzkinSpan (diffOpL F) := by
  obtain ⟨Q₁, Q₂, Q₃, Q₄, hF⟩ := hF
  let S₁ := Q₁.comp (Polynomial.X + 1)
  let S₂ := Q₂.comp (Polynomial.X + 1)
  let S₃ := Q₃.comp (Polynomial.X + 1)
  let S₄ := Q₄.comp (Polynomial.X + 1)
  refine ⟨3 * (Polynomial.X + 1) ^ 2 * S₂,
    (Polynomial.X + 1) * ((Polynomial.X + 4) * S₁ + (2 * Polynomial.X + 5) * S₂),
    3 * (Polynomial.X + 4) * (Polynomial.X + 1) * S₃,
    -(Polynomial.X + 4) * (Polynomial.X + 1) * S₄, fun n ↦ ?_⟩
  rw [coeff_diffOpL, hF (n + 1)]
  have hrec := motzkin_three_term_rec n
  simp only [S₁, S₂, S₃, S₄, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, Nat.cast_add, Nat.cast_one, pow_succ]
  linear_combination ((n : ℚ) + 1) * Q₂.eval ((n : ℚ) + 1) * hrec

private lemma inRatSpan_geomPow_three : InRatSpan (geomPow 3) :=
  ⟨1, 0, fun n ↦ by rw [coeff_geomPow]; simp⟩
private lemma inRatSpan_geomPow_neg_one : InRatSpan (geomPow (-1)) :=
  ⟨0, 1, fun n ↦ by rw [coeff_geomPow]; simp⟩

private lemma one_sub_X_mul_v_pow_add_two {m : ℕ} (hm : 1 ≤ m) :
    (1 - xP) * motzkinV ^ (m + 2) = (1 / (m : ℚ)) • theta0 (motzkinV ^ m) + motzkinV ^ m := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : (m : ℚ) • ((1 - xP) * motzkinV ^ (m + 2) - motzkinV ^ m) =
      (1 : ℚ) • theta0 (motzkinV ^ m) := by
    rw [one_smul, smul_eq_C_mul, map_natCast, theta0_v_pow]
    have hpow : motzkinV ^ m * ((1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ 2) = motzkinV ^ m := by
      rw [disc_mul_v_sq, mul_one]
    have hpow2 : motzkinV ^ m * motzkinV ^ 2 = motzkinV ^ (m + 2) := (pow_add _ m 2).symm
    linear_combination (m : ℚ⟦X⟧) * hpow - (m : ℚ⟦X⟧) * (1 - 2 * xP - 3 * xP ^ 2) * hpow2
  rw [← eq_div_smul_of_smul_eq hm_ne hrel, sub_add_cancel]

private lemma derivative_v_pow {m : ℕ} (hm : 1 ≤ m) :
    d⁄dX (motzkinV ^ m) = (m : ℚ⟦X⟧) * (1 + 3 * xP) * motzkinV ^ (m + 2) := by
  rw [PowerSeries.derivative_pow, derivative_v, mul_assoc (m : ℚ⟦X⟧),
    show motzkinV ^ (m - 1) * ((1 + 3 * xP) * motzkinV ^ 3) =
      (1 + 3 * xP) * (motzkinV ^ (m - 1) * motzkinV ^ 3) by ring,
    ← pow_add, show m - 1 + 3 = m + 2 by omega]; ring

private lemma inRatSpan_even_pow_v :
    ∀ j : ℕ, 1 ≤ j → InRatSpan (motzkinV ^ (2 * j)) ∧ InRatSpan (xP * motzkinV ^ (2 * j)) := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  induction k with
  | zero =>
    have hv2 : motzkinV ^ 2 = (3 / 4 : ℚ) • geomPow 3 + (1 / 4 : ℚ) • geomPow (-1) := by
      have h4 : (4 : ℚ) • (motzkinV ^ 2) =
          (4 : ℚ) • ((3 / 4 : ℚ) • geomPow 3 + (1 / 4 : ℚ) • geomPow (-1)) := by
        rw [smul_add, smul_smul, smul_smul]; norm_num
        rw [smul_eq_C_mul, smul_eq_C_mul, map_ofNat, map_ofNat, geomPow_three_eq,
          geomPow_neg_one_eq]; ring
      have hdiv := eq_div_smul_of_smul_eq (by norm_num : (4 : ℚ) ≠ 0) h4
      rwa [div_self (by norm_num), one_smul] at hdiv
    have hxv2 : xP * motzkinV ^ 2 = (1 / 4 : ℚ) • geomPow 3 - (1 / 4 : ℚ) • geomPow (-1) := by
      have h4 : (4 : ℚ) • (xP * motzkinV ^ 2) =
          (4 : ℚ) • ((1 / 4 : ℚ) • geomPow 3 - (1 / 4 : ℚ) • geomPow (-1)) := by
        rw [smul_sub, smul_smul, smul_smul]; norm_num
        rw [smul_eq_C_mul, map_ofNat, geomPow_three_eq, geomPow_neg_one_eq]; ring
      have hdiv := eq_div_smul_of_smul_eq (by norm_num : (4 : ℚ) ≠ 0) h4
      rwa [div_self (by norm_num), one_smul] at hdiv
    simp only [Nat.zero_add, mul_one]
    exact ⟨hv2 ▸ (inRatSpan_geomPow_three.smul _).add (inRatSpan_geomPow_neg_one.smul _),
      hxv2 ▸ (inRatSpan_geomPow_three.smul _).sub (inRatSpan_geomPow_neg_one.smul _)⟩
  | succ k ih =>
    let m : ℕ := 2 * (k + 1)
    have hm : 1 ≤ m := by omega
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1sub : InRatSpan ((1 - xP) * motzkinV ^ (m + 2)) :=
      one_sub_X_mul_v_pow_add_two hm ▸ (ih.1.theta0_mem.smul _).add ih.1
    have h1add3 : InRatSpan ((1 + 3 * xP) * motzkinV ^ (m + 2)) := by
      have hder : (m : ℚ) • ((1 + 3 * xP) * motzkinV ^ (m + 2)) =
          (1 : ℚ) • d⁄dX (motzkinV ^ m) := by
        rw [one_smul, derivative_v_pow hm, smul_eq_C_mul, map_natCast]; ring
      rw [eq_div_smul_of_smul_eq hm_ne hder]
      exact ih.1.derivative_mem.smul _
    have hv_next : motzkinV ^ (m + 2) =
        (1 / 4 : ℚ) • ((1 + 3 * xP) * motzkinV ^ (m + 2) +
          (3 : ℚ) • ((1 - xP) * motzkinV ^ (m + 2))) := by
      refine eq_div_smul_of_smul_eq (by norm_num : (4 : ℚ) ≠ 0) ?_
      simp only [one_smul, smul_eq_C_mul, map_ofNat]; ring
    have hxv_next : xP * motzkinV ^ (m + 2) =
        (1 / 4 : ℚ) • ((1 + 3 * xP) * motzkinV ^ (m + 2) - (1 - xP) * motzkinV ^ (m + 2)) := by
      refine eq_div_smul_of_smul_eq (by norm_num : (4 : ℚ) ≠ 0) ?_
      simp only [one_smul, smul_eq_C_mul, map_ofNat]; ring
    have hexp : 2 * (k + 1 + 1) = m + 2 := by dsimp [m]; omega
    rw [hexp]
    exact ⟨hv_next ▸ (h1add3.add (h1sub.smul 3)).smul _,
      hxv_next ▸ (h1add3.sub h1sub).smul _⟩

private lemma diffOpL_v_pow {k : ℕ} (hk : 1 ≤ k) :
    diffOpL (motzkinV ^ k) =
      (4 * (k : ℚ)) • motzkinV ^ (k + 2) + (15 * (k : ℚ)) • (xP * motzkinV ^ (k + 2)) +
        ((k : ℚ) * ((k : ℚ) + 2)) • (xP * (1 + 3 * xP) ^ 2 * motzkinV ^ (k + 4)) := by
  have hd1 := derivative_v_pow hk
  have hd2 : d⁄dX (d⁄dX (motzkinV ^ k)) =
      3 * (k : ℚ⟦X⟧) * motzkinV ^ (k + 2) +
        (k : ℚ⟦X⟧) * ((k : ℚ⟦X⟧) + 2) * (1 + 3 * xP) ^ 2 * motzkinV ^ (k + 4) := by
    rw [hd1, Derivation.leibniz, Derivation.leibniz, derivative_natCast, map_add,
      PowerSeries.derivative_one, Derivation.leibniz, derivative_ofNat, PowerSeries.derivative_X,
      derivative_v_pow (by omega : 1 ≤ k + 2)]
    simp only [smul_eq_mul, zero_add, mul_one, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [diffOpL, hd2, hd1]
  simp only [smul_eq_C_mul, map_mul, map_add, map_ofNat, map_natCast]; ring

private lemma inMotzkinSpan_odd_pow_v :
    ∀ j : ℕ, 1 ≤ j →
      InMotzkinSpan (motzkinV ^ (2 * j + 1)) ∧ InMotzkinSpan (xP * motzkinV ^ (2 * j + 1)) := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases eq_or_lt_of_le hj with rfl | hgt
    · have h1sub : InMotzkinSpan ((1 - xP) * motzkinV ^ 3) := by
        have h := one_sub_X_mul_v_pow_add_two (by omega : 1 ≤ 1)
        rw [Nat.cast_one, div_one, one_smul, pow_one] at h; rw [h]
        exact inMotzkinSpan_motzkinV.theta0_mem.add inMotzkinSpan_motzkinV
      have h1add3 : InMotzkinSpan ((1 + 3 * xP) * motzkinV ^ 3) :=
        derivative_v ▸ inMotzkinSpan_derivative_motzkinV
      have hv3 : motzkinV ^ 3 =
          (1 / 4 : ℚ) • ((1 + 3 * xP) * motzkinV ^ 3 + (3 : ℚ) • ((1 - xP) * motzkinV ^ 3)) := by
        refine eq_div_smul_of_smul_eq (by norm_num : (4 : ℚ) ≠ 0) ?_
        simp only [one_smul, smul_eq_C_mul, map_ofNat]; ring
      have hxv3 : xP * motzkinV ^ 3 =
          (1 / 4 : ℚ) • ((1 + 3 * xP) * motzkinV ^ 3 - (1 - xP) * motzkinV ^ 3) := by
        refine eq_div_smul_of_smul_eq (by norm_num : (4 : ℚ) ≠ 0) ?_
        simp only [one_smul, smul_eq_C_mul, map_ofNat]; ring
      exact ⟨hv3 ▸ (h1add3.add (h1sub.smul 3)).smul _, hxv3 ▸ (h1add3.sub h1sub).smul _⟩
    · let k : ℕ := 2 * j - 3
      have hk_pos : 1 ≤ k := by omega
      have hk_add4 : k + 4 = 2 * j + 1 := by omega
      have hk_add2 : k + 2 = 2 * (j - 1) + 1 := by omega
      have hprev : InMotzkinSpan (motzkinV ^ (k + 2)) ∧
          InMotzkinSpan (xP * motzkinV ^ (k + 2)) := hk_add2 ▸ ih (j - 1) (by omega) (by omega)
      have hprev2 : InMotzkinSpan (motzkinV ^ k) := by
        rcases eq_or_lt_of_le (by omega : 2 ≤ j) with rfl | hj3
        · simpa [k] using inMotzkinSpan_motzkinV
        · rw [show k = 2 * (j - 2) + 1 by omega]; exact (ih (j - 2) (by omega) (by omega)).1
      have hcoef_ne : (k : ℚ) * ((k : ℚ) + 2) ≠ 0 := by positivity
      have hx13_sq : InMotzkinSpan (xP * (1 + 3 * xP) ^ 2 * motzkinV ^ (k + 4)) := by
        have hsub : ((k : ℚ) * ((k : ℚ) + 2)) • (xP * (1 + 3 * xP) ^ 2 * motzkinV ^ (k + 4)) =
            (1 : ℚ) • (diffOpL (motzkinV ^ k) - (4 * (k : ℚ)) • motzkinV ^ (k + 2) -
              (15 * (k : ℚ)) • (xP * motzkinV ^ (k + 2))) := by
          rw [one_smul, diffOpL_v_pow hk_pos]; abel
        rw [eq_div_smul_of_smul_eq hcoef_ne hsub]
        exact ((hprev2.diffOpL_mem.sub (hprev.1.smul _)).sub (hprev.2.smul _)).smul _
      have hx_disc : xP * (1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ (k + 4) =
          xP * motzkinV ^ (k + 2) := by
        calc
          xP * (1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ (k + 4)
            = (xP * motzkinV ^ (k + 2)) * ((1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ 2) := by
                rw [show k + 4 = (k + 2) + 2 by omega, pow_add]; ring
          _ = xP * motzkinV ^ (k + 2) := by rw [disc_mul_v_sq, mul_one]
      have hxv_next : InMotzkinSpan (xP * motzkinV ^ (k + 4)) := by
        have h4x : xP * motzkinV ^ (k + 4) =
            (1 / 4 : ℚ) • (xP * (1 + 3 * xP) ^ 2 * motzkinV ^ (k + 4) +
              (3 : ℚ) • (xP * motzkinV ^ (k + 2))) := by
          rw [← hx_disc]
          refine eq_div_smul_of_smul_eq (by norm_num : (4 : ℚ) ≠ 0) ?_
          simp only [one_smul, smul_eq_C_mul, map_ofNat]; ring
        exact h4x ▸ (hx13_sq.add (hprev.2.smul 3)).smul _
      have h1sub : InMotzkinSpan ((1 - xP) * motzkinV ^ (k + 4)) := by
        rw [show k + 4 = (k + 2) + 2 by omega, one_sub_X_mul_v_pow_add_two (by omega : 1 ≤ k + 2)]
        exact (hprev.1.theta0_mem.smul _).add hprev.1
      have hv_next : InMotzkinSpan (motzkinV ^ (k + 4)) :=
        (show motzkinV ^ (k + 4) = (1 - xP) * motzkinV ^ (k + 4) + xP * motzkinV ^ (k + 4) by
          ring) ▸ h1sub.add hxv_next
      rw [← hk_add4]; exact ⟨hv_next, hxv_next⟩

private lemma inMotzkinSpan_v_pow {m : ℕ} (hm : 1 ≤ m) : InMotzkinSpan (motzkinV ^ m) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact (inRatSpan_even_pow_v k (by omega)).1.to_inMotzkinSpan
  · rcases k.eq_zero_or_pos with rfl | hk
    · simpa using inMotzkinSpan_motzkinV
    · exact (inMotzkinSpan_odd_pow_v k hk).1

private lemma inMotzkinSpan_X_mul_v_pow {m : ℕ} (hm : 2 ≤ m) :
    InMotzkinSpan (xP * motzkinV ^ m) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact (inRatSpan_even_pow_v k (by omega)).2.to_inMotzkinSpan
  · exact (inMotzkinSpan_odd_pow_v k (by omega)).2

private lemma inMotzkinSpan_shift2_v_pow :
    ∀ m : ℕ,
      InMotzkinSpan (shift2 (motzkinV ^ m)) ∧ InMotzkinSpan (shift2 (xP * motzkinV ^ m)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | _ | k
    · have h0 : shift2 (motzkinV ^ 0) = 0 := by ext n; simp [coeff_shift2, PowerSeries.coeff_one]
      have hx0 : shift2 (xP * motzkinV ^ 0) = 0 := by
        ext n; simp [coeff_shift2, xP, PowerSeries.coeff_X]
      exact ⟨h0 ▸ inMotzkinSpan_zero, hx0 ▸ inMotzkinSpan_zero⟩
    · change InMotzkinSpan (shift2 (motzkinV ^ 1)) ∧ InMotzkinSpan (shift2 (xP * motzkinV ^ 1))
      rw [pow_one]
      have hxv : InMotzkinSpan (shift2 (xP * motzkinV)) :=
        shift2_X_mul motzkinV ▸ inMotzkinSpan_shift1_motzkinV
      have hv : shift2 motzkinV =
          (2 : ℚ) • shift2 (xP * motzkinV) + (3 : ℚ) • motzkinV - (2 : ℚ) • motzkinM := by
        have hrel := congrArg shift2 two_X_sq_mul_M
        have hsh_sub : shift2 (1 - xP) = 0 := by
          ext n; simp [coeff_shift2, xP, PowerSeries.coeff_one, PowerSeries.coeff_X]
        have hdisc : shift2 ((1 - 2 * xP - 3 * xP ^ 2) * motzkinV) =
            shift2 motzkinV - (2 : ℚ) • shift2 (xP * motzkinV) - (3 : ℚ) • motzkinV := by
          rw [show (1 - 2 * xP - 3 * xP ^ 2) * motzkinV =
              motzkinV - (2 : ℚ) • (xP * motzkinV) - (3 : ℚ) • (xP ^ 2 * motzkinV) by
                simp only [smul_eq_C_mul, map_ofNat]; ring,
            shift2_sub, shift2_sub, shift2_smul, shift2_smul, shift2_X_sq_mul]
        have hlhs : shift2 (2 * xP ^ 2 * motzkinM) = (2 : ℚ) • motzkinM := by
          rw [show 2 * xP ^ 2 * motzkinM = (2 : ℚ) • (xP ^ 2 * motzkinM) by
              rw [smul_eq_C_mul, map_ofNat]; ring, shift2_smul, shift2_X_sq_mul]
        rw [hlhs, shift2_sub, hsh_sub, hdisc, zero_sub] at hrel
        ext n
        have hn := congrArg (PowerSeries.coeff n) hrel
        simp only [map_add, map_sub, map_neg, PowerSeries.coeff_smul, smul_eq_mul] at hn ⊢
        linarith
      exact ⟨hv ▸ ((hxv.smul 2).add (inMotzkinSpan_motzkinV.smul 3)).sub
        (inMotzkinSpan_motzkinM.smul 2), hxv⟩
    · have hv2 := (inRatSpan_even_pow_v 1 le_rfl).1
      exact ⟨(shift2_eq_shift1_shift1 _ ▸ hv2.shift1_mem.shift1_mem).to_inMotzkinSpan,
        (shift2_X_mul _ ▸ hv2.shift1_mem).to_inMotzkinSpan⟩
    · let p : ℕ := k + 1
      change InMotzkinSpan (shift2 (motzkinV ^ (p + 2))) ∧
        InMotzkinSpan (shift2 (xP * motzkinV ^ (p + 2)))
      have h_ih := ih p (by omega)
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hx3 : (xP + 3 * xP ^ 2) * motzkinV ^ (p + 2) =
          (1 / (p : ℚ)) • theta0 (motzkinV ^ p) := by
        refine eq_div_smul_of_smul_eq hp_ne ?_
        rw [one_smul, theta0_v_pow, smul_eq_C_mul, map_natCast]; ring
      have hsh_x : shift2 (xP * motzkinV ^ (p + 2)) =
          (1 / (p : ℚ)) • (theta0 (shift2 (motzkinV ^ p)) + (2 : ℚ) • shift2 (motzkinV ^ p)) -
            (3 : ℚ) • motzkinV ^ (p + 2) := by
        have h1 := congrArg shift2 hx3
        rw [add_mul, shift2_add, show 3 * xP ^ 2 * motzkinV ^ (p + 2) =
            (3 : ℚ) • (xP ^ 2 * motzkinV ^ (p + 2)) by rw [smul_eq_C_mul, map_ofNat]; ring,
          shift2_smul, shift2_X_sq_mul, shift2_smul, shift2_theta0] at h1
        exact eq_sub_of_add_eq h1
      have hsh_x_mem : InMotzkinSpan (shift2 (xP * motzkinV ^ (p + 2))) :=
        hsh_x ▸ ((h_ih.1.theta0_mem.add (h_ih.1.smul 2)).smul _).sub
          ((inMotzkinSpan_v_pow (by omega : 1 ≤ p + 2)).smul 3)
      have hdisc_p : (1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ (p + 2) = motzkinV ^ p := by
        calc
          (1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ (p + 2)
            = motzkinV ^ p * ((1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ 2) := by rw [pow_add]; ring
          _ = motzkinV ^ p := by rw [disc_mul_v_sq, mul_one]
      have hsh_v : shift2 (motzkinV ^ (p + 2)) =
          shift2 (motzkinV ^ p) + (2 : ℚ) • shift2 (xP * motzkinV ^ (p + 2)) +
            (3 : ℚ) • motzkinV ^ (p + 2) := by
        have h2 := congrArg shift2 hdisc_p
        rw [show (1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ (p + 2) =
            motzkinV ^ (p + 2) - (2 : ℚ) • (xP * motzkinV ^ (p + 2)) -
              (3 : ℚ) • (xP ^ 2 * motzkinV ^ (p + 2)) by
              simp only [smul_eq_C_mul, map_ofNat]; ring,
          shift2_sub, shift2_sub, shift2_smul, shift2_smul, shift2_X_sq_mul] at h2
        ext n
        have hn := congrArg (PowerSeries.coeff n) h2
        simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul] at hn ⊢; linarith
      exact ⟨hsh_v ▸ (h_ih.1.add (hsh_x_mem.smul 2)).add
        ((inMotzkinSpan_v_pow (by omega : 1 ≤ p + 2)).smul 3), hsh_x_mem⟩

private lemma inMotzkinSpan_shift2_monomial :
    ∀ s m d : ℕ, m + d = s → d ≤ m + 1 → InMotzkinSpan (shift2 (xP ^ d * motzkinV ^ m)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m d hsum hd
    rcases d with _ | _ | _ | _ | c
    · simpa using (inMotzkinSpan_shift2_v_pow m).1
    · simpa using (inMotzkinSpan_shift2_v_pow m).2
    · rw [shift2_X_sq_mul]; exact inMotzkinSpan_v_pow (by omega)
    · rw [show xP ^ (0 + 1 + 1 + 1) * motzkinV ^ m = xP ^ 2 * (xP * motzkinV ^ m) by ring,
        shift2_X_sq_mul]
      exact inMotzkinSpan_X_mul_v_pow (by omega)
    · have hm3 : 3 ≤ m := by omega
      have hsplit : motzkinV ^ m = motzkinV ^ (m - 2) * motzkinV ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ m)]
      have hdisc_m : (1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ m = motzkinV ^ (m - 2) := by
        calc
          (1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ m
            = motzkinV ^ (m - 2) * ((1 - 2 * xP - 3 * xP ^ 2) * motzkinV ^ 2) := by
                rw [hsplit]; ring
          _ = motzkinV ^ (m - 2) := by rw [disc_mul_v_sq, mul_one]
      have hred : xP ^ (c + 4) * motzkinV ^ m =
          (1 / 3 : ℚ) • (xP ^ (c + 2) * motzkinV ^ m - (2 : ℚ) • (xP ^ (c + 3) * motzkinV ^ m) -
            xP ^ (c + 2) * motzkinV ^ (m - 2)) := by
        refine eq_div_smul_of_smul_eq (by norm_num : (3 : ℚ) ≠ 0) ?_
        rw [one_smul, smul_eq_C_mul, smul_eq_C_mul, map_ofNat, map_ofNat]
        linear_combination -xP ^ (c + 2) * hdisc_m
      change InMotzkinSpan (shift2 (xP ^ (c + 4) * motzkinV ^ m))
      rw [hred, shift2_smul, shift2_sub, shift2_sub, shift2_smul]
      have h1 := ih (m + (c + 2)) (by omega) m (c + 2) rfl (by omega)
      have h2 := ih (m + (c + 3)) (by omega) m (c + 3) rfl (by omega)
      have h3 := ih ((m - 2) + (c + 2)) (by omega) (m - 2) (c + 2) rfl (by omega)
      exact ((h1.sub (h2.smul 2)).sub h3).smul _

private inductive InWeightedV : ℚ⟦X⟧ → Prop
  | mono {d m : ℕ} (hd : d ≤ m + 1) : InWeightedV (xP ^ d * motzkinV ^ m)
  | zero : InWeightedV 0
  | add {A B : ℚ⟦X⟧} : InWeightedV A → InWeightedV B → InWeightedV (A + B)
  | smul (c : ℚ) {A : ℚ⟦X⟧} : InWeightedV A → InWeightedV (c • A)

private lemma InWeightedV.sub {A B : ℚ⟦X⟧} (hA : InWeightedV A) (hB : InWeightedV B) :
    InWeightedV (A - B) := by
  rw [sub_eq_add_neg, show -B = (-1 : ℚ) • B by simp]; exact hA.add (hB.smul (-1))

private lemma InWeightedV.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, InWeightedV (f i)) : InWeightedV (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InWeightedV.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma InWeightedV.v_mul {A B : ℚ⟦X⟧} (hA : InWeightedV A) (hB : InWeightedV B) :
    InWeightedV (motzkinV * (A * B)) := by
  induction hA with
  | @mono d₁ m₁ hd₁ =>
    induction hB with
    | @mono d₂ m₂ hd₂ =>
      rw [show motzkinV * ((xP ^ d₁ * motzkinV ^ m₁) * (xP ^ d₂ * motzkinV ^ m₂)) =
          xP ^ (d₁ + d₂) * motzkinV ^ (m₁ + m₂ + 1) by rw [pow_add, pow_add, pow_succ]; ring]
      exact InWeightedV.mono (by omega)
    | zero => simpa using InWeightedV.zero
    | add _ _ ih₁ ih₂ => rw [mul_add, mul_add]; exact ih₁.add ih₂
    | smul c _ ih => rw [mul_smul_comm, mul_smul_comm]; exact ih.smul c
  | zero => simpa using InWeightedV.zero
  | add _ _ ih₁ ih₂ => rw [add_mul, mul_add]; exact ih₁.add ih₂
  | smul c _ ih => rw [smul_mul_assoc, mul_smul_comm]; exact ih.smul c

private lemma InWeightedV.thetaTilde_mem {F : ℚ⟦X⟧} (hF : InWeightedV F) :
    InWeightedV (thetaTilde F) := by
  induction hF with
  | @mono d m hd =>
    have heq : thetaTilde (xP ^ d * motzkinV ^ m) =
        ((d : ℚ) - 1) • (xP ^ d * motzkinV ^ m) +
          (m : ℚ) • (xP ^ (d + 1) * motzkinV ^ (m + 2)) +
          (3 * (m : ℚ)) • (xP ^ (d + 2) * motzkinV ^ (m + 2)) := by
      rw [thetaTilde, theta0_mul, theta0_X_pow, theta0_v_pow]
      simp only [smul_eq_C_mul, map_sub, map_mul, map_one, map_ofNat, map_natCast, pow_add, pow_one]
      ring
    rw [heq]
    exact (((InWeightedV.mono hd).smul _).add
      ((InWeightedV.mono (by omega : d + 1 ≤ (m + 2) + 1)).smul _)).add
      ((InWeightedV.mono (by omega : d + 2 ≤ (m + 2) + 1)).smul _)
  | zero =>
    rw [show thetaTilde 0 = 0 by simp [thetaTilde, theta0_zero]]; exact InWeightedV.zero
  | @add A B _ _ ih₁ ih₂ =>
    rw [show thetaTilde (A + B) = thetaTilde A + thetaTilde B by
      simp only [thetaTilde, theta0_add]; abel]
    exact ih₁.add ih₂
  | @smul c A _ ih =>
    rw [show thetaTilde (c • A) = c • thetaTilde A by simp only [thetaTilde, theta0_smul, smul_sub]]
    exact ih.smul c

private lemma InWeightedV.thetaTilde_iterate_mem {F : ℚ⟦X⟧} (hF : InWeightedV F) (s : ℕ) :
    InWeightedV (thetaTilde^[s] F) := by
  induction s with
  | zero => simpa using hF
  | succ s ih => rw [Function.iterate_succ_apply']; exact ih.thetaTilde_mem

private lemma inWeightedV_X_sq_mul_areaGF : ∀ r : ℕ, InWeightedV (xP ^ 2 * areaGF r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r.eq_zero_or_pos with rfl | hr
    · have h0 : xP ^ 2 * areaGF 0 =
          (1 / 2 : ℚ) • (xP ^ 0 * motzkinV ^ 0) - (1 / 2 : ℚ) • (xP ^ 1 * motzkinV ^ 0) -
            (1 / 2 : ℚ) • (xP ^ 0 * motzkinV ^ 1) + (1 : ℚ) • (xP ^ 1 * motzkinV ^ 1) +
            (3 / 2 : ℚ) • (xP ^ 2 * motzkinV ^ 1) := by
        rw [areaGF_zero]
        have h2 : (2 : ℚ) • (xP ^ 2 * motzkinM) =
            (2 : ℚ) • ((1 / 2 : ℚ) • (xP ^ 0 * motzkinV ^ 0) -
              (1 / 2 : ℚ) • (xP ^ 1 * motzkinV ^ 0) -
              (1 / 2 : ℚ) • (xP ^ 0 * motzkinV ^ 1) + (1 : ℚ) • (xP ^ 1 * motzkinV ^ 1) +
              (3 / 2 : ℚ) • (xP ^ 2 * motzkinV ^ 1)) := by
          simp only [smul_add, smul_sub, smul_smul, pow_zero, pow_one]
          norm_num
          simp only [smul_eq_C_mul, map_ofNat]
          rw [← mul_assoc, two_X_sq_mul_M]
          ring
        have hdiv := eq_div_smul_of_smul_eq (by norm_num : (2 : ℚ) ≠ 0) h2
        rwa [div_self (by norm_num), one_smul] at hdiv
      rw [h0]
      exact (((((InWeightedV.mono (by omega)).smul _).sub
        ((InWeightedV.mono (by omega)).smul _)).sub
        ((InWeightedV.mono (by omega)).smul _)).add
        ((InWeightedV.mono (by omega)).smul _)).add ((InWeightedV.mono (by omega)).smul _)
    · rw [X_sq_mul_areaGF_rec hr, mul_add]
      refine InWeightedV.add ?_ ?_
      · rw [Finset.mul_sum]
        refine InWeightedV.sum _ _ fun i hi ↦ ?_
        obtain ⟨_, hir⟩ := Finset.mem_Ico.mp hi
        rw [mul_smul_comm]
        exact ((ih i hir).v_mul (ih (r - i) (by omega))).smul _
      · rw [Finset.mul_sum]
        refine InWeightedV.sum _ _ fun s hs ↦ ?_
        obtain ⟨hs1, hsr⟩ := Finset.mem_Ico.mp hs
        rw [Finset.mul_sum]
        refine InWeightedV.sum _ _ fun i hi ↦ ?_
        have hir := Finset.mem_range.mp hi
        rw [mul_smul_comm]
        exact (((ih i (by omega)).thetaTilde_iterate_mem s).v_mul
          (ih (r - s - i) (by omega))).smul _

private lemma InWeightedV.shift2_inMotzkinSpan {U : ℚ⟦X⟧} (hU : InWeightedV U) :
    InMotzkinSpan (shift2 U) := by
  induction hU with
  | @mono d m hd => exact inMotzkinSpan_shift2_monomial (m + d) m d rfl hd
  | zero => rw [shift2_zero]; exact inMotzkinSpan_zero
  | add _ _ ih₁ ih₂ => rw [shift2_add]; exact ih₁.add ih₂
  | smul c _ ih => rw [shift2_smul]; exact ih.smul c

/-- For every exponent $r \in \mathbb{N}$, there exist rational polynomials
$Q_1, Q_2, Q_3, Q_4 \in \mathbb{Q}[X]$ expressing the $r$-th Motzkin area power sum $M_r(n)$ as
$Q_1(n) M_n + Q_2(n) M_{n + 1} + Q_3(n) 3^n + Q_4(n) (-1)^n$ for all $n \in \mathbb{N}$. -/
theorem exists_poly_motzkinAreaPowerSum (r : ℕ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : Polynomial ℚ, ∀ n : ℕ,
      (motzkinAreaPowerSum r n : ℚ) =
        Q₁.eval (n : ℚ) * (Nat.motzkin n : ℚ) +
          Q₂.eval (n : ℚ) * (Nat.motzkin (n + 1) : ℚ) +
          Q₃.eval (n : ℚ) * (3 : ℚ) ^ n +
          Q₄.eval (n : ℚ) * (-1 : ℚ) ^ n := by
  have hmem : InMotzkinSpan (areaGF r) := by
    rw [← shift2_X_sq_mul (areaGF r)]
    exact (inWeightedV_X_sq_mul_areaGF r).shift2_inMotzkinSpan
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h⟩ := hmem
  exact ⟨Q₁, Q₂, Q₃, Q₄, fun n ↦ by simpa [coeff_areaGF] using h n⟩

end Papers.arxiv_2405_03079
