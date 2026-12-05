module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20400.ChebyshevIdentities

/-!
# Cyclotomic Specializations and Recurrences for Modified Chebyshev Polynomials

This module establishes the cyclotomic Riordan power-series specializations ($a = 0$ and $a = 1$),
inverse cyclotomic cube coefficient formulas (`OEIS A128504`), the modulo-$3$ closed forms for
$[X^2]\,to_n((X + 3)/4)$ and its hypergeometric binomial sum, and the reflected two-parameter
sequence $f_t(n)$ together with the disproof of the unshifted recurrence in Proposition 7.1 and
proof of the sharp repaired recurrence.

## Main declarations

* `coeff_modifiedChebyshev_add_two_div_four` and
  `coeff_modifiedChebyshev_add_two_div_four_field`: closed-form evaluation of
  $[X^t]\,to_n((X + 2)/4)$ ($a = 0$) as $(-1)^{n + \lfloor (n + t)/2 \rfloor}
  \binom{\lfloor (n + t)/2 \rfloor}{t}$, together with even/odd parity splits.
* `invCyclotomicPowerSeries`: the formal power series
  $(1 + z + z^2)^{-r} = ((1 - z)/(1 - z^3))^r \in \mathbb{Q}\llbracket z \rrbracket$.
* `coeff_modifiedChebyshev_add_three_div_four_eq_invCyclotomic` and
  `coeff_modifiedChebyshev_add_three_div_four_of_succ_le`: Riordan generating formula
  and two-term shifted recurrence for $[X^t]\,to_n((X + 3)/4)$ ($a = 1$).
* `invCyclotomicCubeCoeff`: the integer sequence $a_n = [z^n]\,(1 + z + z^2)^{-3}$
  (`OEIS A128504`) and its explicit modulo-$3$ closed forms.
* `coeff_two_modifiedChebyshev_add_three_div_four_three_mul`,
  `coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_one`,
  `coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_two`,
  `coeff_two_modifiedChebyshev_add_three_div_four_three_mul_sub_one`, and the
  `sum_modifiedChebyshev_choose_two_three_pow_*` family: modulo-$3$ evaluations of
  $[X^2]\,to_n((X + 3)/4)$ and its explicit hypergeometric binomial sum.
* `macMahonChebyshevSeq`: the reflected $a = 1$ binomial sum $f_t(n)$, its bridge to
  $[X^t]\,to_n((X + 3)/4)$, its rational ordinary generating series, disproof of the verbatim
  recurrence (`not_forall_macMahonChebyshevSeq_verbatim_recurrence`), and proof of the
  sharp repaired recurrence (`macMahonChebyshevSeq_recurrence`).

## Source correspondence

From `main.tex` (`arXiv:2409.20400v1`):

* Section 5 (`main.tex` line 403) & Appendix 2 (`main.tex` lines 760–765):
  `coeff_modifiedChebyshev_add_two_div_four`,
  `coeff_modifiedChebyshev_add_two_div_four_field`,
  `coeff_modifiedChebyshev_add_two_div_four_of_add_eq_two_mul`,
  `coeff_modifiedChebyshev_add_two_div_four_of_add_eq_two_mul_add_one`.
* Appendix 2 (`main.tex` lines 767–772):
  `invCyclotomicPowerSeries`,
  `one_add_X_add_X_sq_pow_mul_invCyclotomicPowerSeries`,
  `one_sub_X_cube_pow_mul_invCyclotomicPowerSeries`,
  `coeff_modifiedChebyshev_add_three_div_four_eq_invCyclotomic`,
  `coeff_modifiedChebyshev_add_three_div_four_of_succ_le`,
  `coeff_modifiedChebyshev_add_three_div_four_self`,
  `coeff_modifiedChebyshev_add_three_div_four_of_lt`.
* Section 3 (`main.tex` lines 226–232), `\label{WZ2}` (`main.tex` lines 721–727), and `\label{R2}`
  (`main.tex` lines 775–792):
  `invCyclotomicCubeCoeff`,
  `invCyclotomicCubeCoeff_three_mul`,
  `invCyclotomicCubeCoeff_three_mul_add_one`,
  `invCyclotomicCubeCoeff_three_mul_add_two`,
  `invCyclotomicCubeCoeff_three_mul_sub_one`,
  `coeff_two_modifiedChebyshev_add_three_div_four_three_mul`,
  `coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_one`,
  `coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_two`,
  `coeff_two_modifiedChebyshev_add_three_div_four_three_mul_sub_one`,
  `sum_modifiedChebyshev_choose_two_three_pow_three_mul`,
  `sum_modifiedChebyshev_choose_two_three_pow_three_mul_add_one`,
  `sum_modifiedChebyshev_choose_two_three_pow_three_mul_add_two`,
  `sum_modifiedChebyshev_choose_two_three_pow_three_mul_sub_one`.
* Section 7 Proposition 7.1(a) (`main.tex` lines 589–592):
  `macMahonChebyshevSeq`,
  `macMahonChebyshevSeq_eq_coeff_modifiedChebyshev`,
  `powerSeries_macMahonChebyshevSeq_mul`,
  `macMahonChebyshevSeq_one_two_sub_ne`,
  `macMahonChebyshevSeq_two_two_sub_ne`,
  `not_forall_macMahonChebyshevSeq_verbatim_recurrence`,
  `macMahonChebyshevSeq_recurrence`,
  `macMahonChebyshevSeq_succ_recurrence`,
  `macMahonChebyshevSeq_succ_one_sub_zero`,
  `macMahonChebyshevSeq_succ_zero`.

## Formalization Notes

* **Erratum 3(a) (`main.tex` line 592, Proposition 7.1)**: The source states the recurrence
  $f_t(n + 2) - f_t(n + 1) + f_t(n) = f_{t - 1}(n)$ for $t \ge 1$. Because
  $to_{n+2}((x+3)/4) - to_{n+1}((x+3)/4) + to_n((x+3)/4) = x\,to_{n+1}((x+3)/4)$, extracting
  $[x^t]$ yields $f_{t-1}(n + 1)$ rather than $f_{t-1}(n)$. At $(t, n) = (1, 0)$ the verbatim
  equation gives $1 - 1 + 0 = 0 \ne 1 = f_0(0)$, and at $(t, n) = (2, 0)$ (where $t - 1 \ge 1$ is
  non-degenerate) it gives $1 - 0 + 0 = 1 \ne 0 = f_1(0)$. We disprove the verbatim claim in
  `macMahonChebyshevSeq_one_two_sub_ne`,
  `macMahonChebyshevSeq_two_two_sub_ne`, and
  `not_forall_macMahonChebyshevSeq_verbatim_recurrence`, and prove the sharp repaired
  recurrence $f_t(n + 2) - f_t(n + 1) + f_t(n) = f_{t - 1}(n + 1)$ in
  `macMahonChebyshevSeq_recurrence`.
-/

public section

namespace Papers.arxiv_2409_20400

open Polynomial

section ZeroShiftSpecialization

private lemma coeff_add_two_one_add_X_sq_mul {R : Type*} [CommRing R] (F : PowerSeries R)
    (d : ℕ) :
    PowerSeries.coeff (d + 2) ((1 + PowerSeries.X ^ 2) * F) =
      PowerSeries.coeff (d + 2) F + PowerSeries.coeff d F := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega : 2 ≤ d + 2), Nat.add_sub_cancel]

private lemma coeff_invOfUnit_one_add_X_sq_pow (R : Type*) [CommRing R] (m : ℕ) :
    ∀ d : ℕ,
      PowerSeries.coeff d
          (PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1 ^ (m + 1) : PowerSeries R) =
        if d % 2 = 0 then (-1 : R) ^ (d / 2) * ((d / 2 + m).choose m : R) else 0 := by
  set V : PowerSeries R := PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1
  have hV : (1 + PowerSeries.X ^ 2) * V = 1 :=
    PowerSeries.mul_invOfUnit (1 + PowerSeries.X ^ 2) 1 (by simp [sq])
  induction m with
  | zero =>
    intro d
    induction d using Nat.twoStepInduction with
    | zero =>
      rw [pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_invOfUnit]
      simp
    | one =>
      have h1 := congr_arg (PowerSeries.coeff 1) hV
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ 2 ≤ 1), add_zero, PowerSeries.coeff_one,
        ite_eq_right one_ne_zero] at h1
      simpa [pow_one] using h1
    | more d ih0 _ =>
      have hd := congr_arg (PowerSeries.coeff (d + 2)) hV
      rw [coeff_add_two_one_add_X_sq_mul, PowerSeries.coeff_one,
        ite_eq_right (by omega : d + 2 ≠ 0), add_eq_zero_iff_eq_neg] at hd
      rw [pow_one] at ih0 ⊢
      rw [hd, ih0, show (d + 2) % 2 = d % 2 by omega, show (d + 2) / 2 = d / 2 + 1 by omega]
      split_ifs with hmod
      · simp [pow_succ]
      · simp
  | succ m ihm =>
    have hstep : (1 + PowerSeries.X ^ 2) * V ^ (m + 2) = V ^ (m + 1) := by
      calc
        (1 + PowerSeries.X ^ 2) * V ^ (m + 2) = ((1 + PowerSeries.X ^ 2) * V) * V ^ (m + 1) := by
          ring
        _ = V ^ (m + 1) := by rw [hV, one_mul]
    intro d
    induction d using Nat.twoStepInduction with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
        PowerSeries.constantCoeff_invOfUnit]
      simp
    | one =>
      have h1 := congr_arg (PowerSeries.coeff 1) hstep
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ 2 ≤ 1), add_zero, ihm 1] at h1
      simpa using h1
    | more d ih0 _ =>
      have hd := congr_arg (PowerSeries.coeff (d + 2)) hstep
      rw [coeff_add_two_one_add_X_sq_mul] at hd
      rw [eq_sub_iff_add_eq.mpr hd, ihm (d + 2), ih0,
        show (d + 2) % 2 = d % 2 by omega, show (d + 2) / 2 = d / 2 + 1 by omega]
      split_ifs with hmod
      · rw [pow_succ, show d / 2 + 1 + m = d / 2 + m + 1 by omega,
          show d / 2 + (m + 1) = d / 2 + m + 1 by omega,
          show d / 2 + 1 + (m + 1) = d / 2 + m + 2 by omega]
        have hch : (((d / 2 + m + 2).choose (m + 1) : ℕ) : R) =
            ((d / 2 + m + 1).choose m : R) + ((d / 2 + m + 1).choose (m + 1) : R) := by
          rw [← Nat.cast_add]; rfl
        rw [hch]; ring
      · ring

private lemma coeff_one_add_X_mul_invOfUnit_one_add_X_sq_pow (R : Type*) [CommRing R]
    (t d : ℕ) :
    PowerSeries.coeff d ((1 + PowerSeries.X) *
        PowerSeries.invOfUnit (1 + PowerSeries.X ^ 2) 1 ^ (t + 1) : PowerSeries R) =
      (-1 : R) ^ (d / 2) * ((d / 2 + t).choose t : R) := by
  rcases d with _ | d
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      coeff_invOfUnit_one_add_X_sq_pow]
    simp
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      coeff_invOfUnit_one_add_X_sq_pow, coeff_invOfUnit_one_add_X_sq_pow]
    rcases Nat.even_or_odd' d with ⟨q, rfl | rfl⟩
    · simp [show (2 * q + 1) % 2 = 1 by omega, show (2 * q) % 2 = 0 by omega,
        show (2 * q + 1) / 2 = q by omega]
    · simp [show (2 * q + 1 + 1) % 2 = 0 by omega, show (2 * q + 1) % 2 = 1 by omega,
        show (2 * q + 1 + 1) / 2 = q + 1 by omega]

/-- Closed form for $[X^t]\,to_n((X + 2) / 4)$ (the $a = 0$ specialization):
$[X^t]\,to_n((X + 2) / 4) = (-1)^{n + \lfloor (n + t) / 2 \rfloor}
\binom{\lfloor (n + t) / 2 \rfloor}{t}$. -/
theorem coeff_modifiedChebyshev_add_two_div_four (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + C 2) * C (1 / 4))).coeff t =
      (-1 : ℚ) ^ (n + (n + t) / 2) * (((n + t) / 2).choose t : ℚ) := by
  have harg : (X + C (0 : ℚ) + 2 : ℚ[X]) = X + C 2 := by
    rw [map_zero, map_ofNat]; ring
  have hQ : (1 + PowerSeries.C (0 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) =
      1 + PowerSeries.X ^ 2 := by
    rw [map_zero, zero_mul, add_zero]
  rw [← harg, coeff_modifiedChebyshev_shift_eq_riordan 0 n t, hQ, mul_assoc,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with htn
  · rw [coeff_one_add_X_mul_invOfUnit_one_add_X_sq_pow ℚ t (n - t)]
    have hdiv : (n - t) / 2 + t = (n + t) / 2 := by
      have hn : n + t = n - t + 2 * t := by omega
      rw [hn, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have hsign : (-1 : ℚ) ^ (n + t) * (-1 : ℚ) ^ ((n - t) / 2) =
        (-1 : ℚ) ^ (n + (n + t) / 2) := by
      rw [← pow_add, show n + t + (n - t) / 2 = n + ((n - t) / 2 + t) by omega, hdiv]
    rw [hdiv, ← mul_assoc, hsign]
  · have hlt : (n + t) / 2 < t := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero]

/-- Characteristic-zero field version of `coeff_modifiedChebyshev_add_two_div_four`. -/
theorem coeff_modifiedChebyshev_add_two_div_four_field (K : Type*) [Field K] [CharZero K]
    (n t : ℕ) :
    ((modifiedChebyshev K n).comp ((X + C 2) * C (1 / 4 : K))).coeff t =
      (-1 : K) ^ (n + (n + t) / 2) * (((n + t) / 2).choose t : K) := by
  have hmap : ((modifiedChebyshev ℚ n).comp ((X + C 2) * C (1 / 4 : ℚ))).map (Rat.castHom K) =
      (modifiedChebyshev K n).comp ((X + C 2) * C (1 / 4 : K)) := by
    rw [Polynomial.map_comp, map_modifiedChebyshev]
    congr 1
    simp [Polynomial.map_mul, Polynomial.map_add]
  rw [← hmap, coeff_map, coeff_modifiedChebyshev_add_two_div_four]
  simp

/-- Even-parity specialization of $[X^t]\,to_n((X + 2) / 4)$ when $n + t = 2j$. -/
theorem coeff_modifiedChebyshev_add_two_div_four_of_add_eq_two_mul {n t j : ℕ}
    (h : n + t = 2 * j) :
    ((modifiedChebyshev ℚ n).comp ((X + C 2) * C (1 / 4))).coeff t =
      (-1 : ℚ) ^ (n + j) * (j.choose t : ℚ) := by
  rw [coeff_modifiedChebyshev_add_two_div_four, h, show 2 * j / 2 = j by omega]

/-- Odd-parity specialization of $[X^t]\,to_n((X + 2) / 4)$ when $n + t = 2j + 1$. -/
theorem coeff_modifiedChebyshev_add_two_div_four_of_add_eq_two_mul_add_one {n t j : ℕ}
    (h : n + t = 2 * j + 1) :
    ((modifiedChebyshev ℚ n).comp ((X + C 2) * C (1 / 4))).coeff t =
      (-1 : ℚ) ^ (n + j) * (j.choose t : ℚ) := by
  rw [coeff_modifiedChebyshev_add_two_div_four, h, show (2 * j + 1) / 2 = j by omega]

end ZeroShiftSpecialization

section CyclotomicPowerSeries

/-- The formal power series $(1 + X + X^2)^{-r} = ((1 - X)/(1 - X^3))^r$ over $\mathbb{Q}$
appearing in the $a = 1$ Riordan expansion of $to_n((X + 3) / 4)$. -/
noncomputable def invCyclotomicPowerSeries (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1 ^ r

/-- Explicit definition of `invCyclotomicPowerSeries`. -/
theorem invCyclotomicPowerSeries_def (r : ℕ) :
    invCyclotomicPowerSeries r =
      PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1 ^ r := by rfl

/-- Zeroth power evaluation `invCyclotomicPowerSeries 0 = 1`. -/
@[simp, grind =]
theorem invCyclotomicPowerSeries_zero : invCyclotomicPowerSeries 0 = 1 := by
  exact pow_zero _

/-- Addition law for exponents of `invCyclotomicPowerSeries`. -/
theorem invCyclotomicPowerSeries_add (r s : ℕ) :
    invCyclotomicPowerSeries (r + s) =
      invCyclotomicPowerSeries r * invCyclotomicPowerSeries s := by
  exact pow_add _ r s

/-- Constant coefficient of `invCyclotomicPowerSeries`. -/
@[simp, grind =]
theorem constantCoeff_invCyclotomicPowerSeries (r : ℕ) :
    PowerSeries.constantCoeff (invCyclotomicPowerSeries r) = 1 := by
  rw [invCyclotomicPowerSeries_def, map_pow, PowerSeries.constantCoeff_invOfUnit]; simp

/-- Degree-zero coefficient of `invCyclotomicPowerSeries`. -/
@[simp, grind =]
theorem coeff_zero_invCyclotomicPowerSeries (r : ℕ) :
    PowerSeries.coeff 0 (invCyclotomicPowerSeries r) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invCyclotomicPowerSeries]

/-- Defining inverse identity $(1 + X + X^2)^r \cdot \mathrm{invCyclotomicPowerSeries}(r) = 1$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
@[simp, grind =]
theorem one_add_X_add_X_sq_pow_mul_invCyclotomicPowerSeries (r : ℕ) :
    (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ r * invCyclotomicPowerSeries r = 1 := by
  rw [invCyclotomicPowerSeries_def, ← mul_pow,
    PowerSeries.mul_invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2) 1 (by simp [sq]), one_pow]

/-- Cyclotomic ratio identity $(1 - X^3)^r \cdot \mathrm{invCyclotomicPowerSeries}(r) = (1 - X)^r$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_X_cube_pow_mul_invCyclotomicPowerSeries (r : ℕ) :
    (1 - PowerSeries.X ^ 3) ^ r * invCyclotomicPowerSeries r = (1 - PowerSeries.X) ^ r := by
  have hfac : (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) =
      (1 - PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    ring
  calc
    (1 - PowerSeries.X ^ 3) ^ r * invCyclotomicPowerSeries r
        = (1 - PowerSeries.X) ^ r *
            ((1 + PowerSeries.X + PowerSeries.X ^ 2) ^ r * invCyclotomicPowerSeries r) := by
          rw [hfac, mul_pow, mul_assoc]
    _ = (1 - PowerSeries.X) ^ r := by
          rw [one_add_X_add_X_sq_pow_mul_invCyclotomicPowerSeries, mul_one]

/-- Riordan generating formula for $[X^t]\,to_n((X + 3) / 4)$ ($a = 1$), valid for all
$n, t \in \mathbb{N}$:
$[X^t]\,to_n((X + 3) / 4) = (-1)^{n+t}\,[z^n]\,(z^t(1 + z)(1 + z + z^2)^{-(t+1)})$. -/
theorem coeff_modifiedChebyshev_add_three_div_four_eq_invCyclotomic (n t : ℕ) :
    ((modifiedChebyshev ℚ n).comp ((X + C 3) * C (1 / 4))).coeff t =
      (-1 : ℚ) ^ (n + t) *
        PowerSeries.coeff n (PowerSeries.X ^ t * (1 + PowerSeries.X) *
          invCyclotomicPowerSeries (t + 1)) := by
  have harg : (X + C (1 : ℚ) + 2 : ℚ[X]) = X + C 3 := by
    rw [map_one, map_ofNat]; ring
  have hQ : (1 + PowerSeries.C (1 : ℚ) * PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℚ) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [map_one, one_mul]
  rw [← harg, coeff_modifiedChebyshev_shift_eq_riordan 1 n t, hQ, invCyclotomicPowerSeries_def]

/-- Shifted two-term cyclotomic coefficient formula for $[X^t]\,to_n((X + 3) / 4)$ when
$t + 1 \le n$:
$[X^t]\,to_n((X + 3) / 4) = (-1)^{n+t}([z^{n-t}]\,h_{t+1}(z) + [z^{n-t-1}]\,h_{t+1}(z))$. -/
theorem coeff_modifiedChebyshev_add_three_div_four_of_succ_le {n t : ℕ} (htn : t + 1 ≤ n) :
    ((modifiedChebyshev ℚ n).comp ((X + C 3) * C (1 / 4))).coeff t =
      (-1 : ℚ) ^ (n + t) *
        (PowerSeries.coeff (n - t) (invCyclotomicPowerSeries (t + 1)) +
          PowerSeries.coeff (n - t - 1) (invCyclotomicPowerSeries (t + 1))) := by
  rw [coeff_modifiedChebyshev_add_three_div_four_eq_invCyclotomic, mul_assoc,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : t ≤ n)]
  congr 1
  have hnt : n - t = (n - t - 1) + 1 := by omega
  conv_lhs => rw [hnt]
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, ← hnt]

/-- Leading diagonal coefficient $[X^t]\,to_t((X + 3) / 4) = 1$. -/
theorem coeff_modifiedChebyshev_add_three_div_four_self (t : ℕ) :
    ((modifiedChebyshev ℚ t).comp ((X + C 3) * C (1 / 4))).coeff t = 1 := by
  rw [coeff_modifiedChebyshev_add_three_div_four_eq_invCyclotomic, mul_assoc,
    PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, add_mul, one_mul, map_add,
    PowerSeries.coeff_zero_X_mul, add_zero, coeff_zero_invCyclotomicPowerSeries, mul_one,
    show t + t = 2 * t by omega, pow_mul, neg_one_sq, one_pow]

/-- Vanishing above the diagonal: $[X^t]\,to_n((X + 3) / 4) = 0$ whenever $n < t$. -/
theorem coeff_modifiedChebyshev_add_three_div_four_of_lt {n t : ℕ} (hnt : n < t) :
    ((modifiedChebyshev ℚ n).comp ((X + C 3) * C (1 / 4))).coeff t = 0 := by
  rw [coeff_modifiedChebyshev_add_three_div_four_eq_invCyclotomic, mul_assoc,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hnt), mul_zero]

end CyclotomicPowerSeries

section InvCyclotomicCubeAndWZ2

/-- The integer sequence $a_n = [X^n]\,(1 + X + X^2)^{-3}$ (`OEIS A128504`). -/
noncomputable def invCyclotomicCubeCoeff (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) 1 ^ 3)

/-- Explicit definition of `invCyclotomicCubeCoeff`. -/
theorem invCyclotomicCubeCoeff_def (n : ℕ) :
    invCyclotomicCubeCoeff n =
      PowerSeries.coeff n
        (PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) 1 ^ 3) := by
  rfl

/-- Bridge from the integer sequence `invCyclotomicCubeCoeff` to the rational formal power series
`invCyclotomicPowerSeries 3`. -/
@[simp, grind =]
theorem cast_invCyclotomicCubeCoeff (n : ℕ) :
    (invCyclotomicCubeCoeff n : ℚ) = PowerSeries.coeff n (invCyclotomicPowerSeries 3) := by
  set ZSeries : PowerSeries ℤ :=
    PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) 1 ^ 3
  have hZ : (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) ^ 3 * ZSeries = 1 := by
    dsimp only [ZSeries]
    rw [← mul_pow,
      PowerSeries.mul_invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) 1
        (by simp [sq]),
      one_pow]
  have hmap := congr_arg (PowerSeries.map (Int.castRingHom ℚ)) hZ
  simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] at hmap
  have heq : PowerSeries.map (Int.castRingHom ℚ) ZSeries = invCyclotomicPowerSeries 3 := by
    calc
      PowerSeries.map (Int.castRingHom ℚ) ZSeries
          = (invCyclotomicPowerSeries 3 *
              (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 3) *
              PowerSeries.map (Int.castRingHom ℚ) ZSeries := by
            rw [mul_comm (invCyclotomicPowerSeries 3),
              one_add_X_add_X_sq_pow_mul_invCyclotomicPowerSeries, one_mul]
      _ = invCyclotomicPowerSeries 3 := by rw [mul_assoc, hmap, mul_one]
  rw [← heq, PowerSeries.coeff_map, invCyclotomicCubeCoeff_def]
  rfl

private lemma coeff_add_three_one_sub_X_cube_mul {R : Type*} [CommRing R] (F : PowerSeries R)
    (d : ℕ) :
    PowerSeries.coeff (d + 3) ((1 - PowerSeries.X ^ 3) * F) =
      PowerSeries.coeff (d + 3) F - PowerSeries.coeff d F := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega : 3 ≤ d + 3), Nat.add_sub_cancel]

private lemma coeff_invOfUnit_one_sub_X_cube_pow (m : ℕ) :
    ∀ d : ℕ,
      PowerSeries.coeff d
          (PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 ^ (m + 1)) =
        if d % 3 = 0 then ((d / 3 + m).choose m : ℤ) else 0 := by
  set U : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3) 1
  have hU : (1 - PowerSeries.X ^ 3) * U = 1 :=
    PowerSeries.mul_invOfUnit (1 - PowerSeries.X ^ 3) 1 (by simp [pow_succ])
  induction m with
  | zero =>
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      rcases d with _ | _ | _ | d
      · rw [pow_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_invOfUnit]
        simp
      · have h1 := congr_arg (PowerSeries.coeff 1) hU
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by omega : ¬ 3 ≤ 1), sub_zero, PowerSeries.coeff_one,
          ite_eq_right one_ne_zero] at h1
        simpa [pow_one] using h1
      · have h2 := congr_arg (PowerSeries.coeff 2) hU
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by omega : ¬ 3 ≤ 2), sub_zero, PowerSeries.coeff_one,
          ite_eq_right (by omega : (2 : ℕ) ≠ 0)] at h2
        simpa [pow_one] using h2
      · have hd := congr_arg (PowerSeries.coeff (d + 3)) hU
        rw [coeff_add_three_one_sub_X_cube_mul, PowerSeries.coeff_one,
          ite_eq_right (by omega : d + 3 ≠ 0), sub_eq_zero] at hd
        have ihd := ih d (by omega)
        rw [pow_one] at ihd ⊢
        rw [hd, ihd, show (d + 3) % 3 = d % 3 by omega]
        split_ifs <;> simp
  | succ m ihm =>
    have hstep : (1 - PowerSeries.X ^ 3) * U ^ (m + 2) = U ^ (m + 1) := by
      calc
        (1 - PowerSeries.X ^ 3) * U ^ (m + 2) = ((1 - PowerSeries.X ^ 3) * U) * U ^ (m + 1) := by
          ring
        _ = U ^ (m + 1) := by rw [hU, one_mul]
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      rcases d with _ | _ | _ | d
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
          PowerSeries.constantCoeff_invOfUnit]
        simp
      · have h1 := congr_arg (PowerSeries.coeff 1) hstep
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by omega : ¬ 3 ≤ 1), sub_zero, ihm 1] at h1
        simpa using h1
      · have h2 := congr_arg (PowerSeries.coeff 2) hstep
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by omega : ¬ 3 ≤ 2), sub_zero, ihm 2] at h2
        simpa using h2
      · have hd := congr_arg (PowerSeries.coeff (d + 3)) hstep
        rw [coeff_add_three_one_sub_X_cube_mul, sub_eq_iff_eq_add] at hd
        rw [hd, ihm (d + 3), ih d (by omega), show (d + 3) % 3 = d % 3 by omega,
          show (d + 3) / 3 = d / 3 + 1 by omega]
        split_ifs with hmod
        · rw [← Nat.cast_add, show d / 3 + 1 + m = d / 3 + m + 1 by omega,
            show d / 3 + (m + 1) = d / 3 + m + 1 by omega,
            show d / 3 + 1 + (m + 1) = d / 3 + m + 2 by omega]
          rfl
        · simp

private lemma invCyclotomicCube_decomp :
    (PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) 1 ^ 3) =
      PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 ^ 2 -
        3 * (PowerSeries.X *
          PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 ^ 3) +
        3 * (PowerSeries.X ^ 2 *
          PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 ^ 3) := by
  set C : PowerSeries ℤ :=
    PowerSeries.invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) 1 ^ 3
  set U : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1
  have hC : (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 3 * C = 1 := by
    dsimp only [C]
    rw [← mul_pow,
      PowerSeries.mul_invOfUnit (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) 1
        (by simp [sq]),
      one_pow]
  have hU : U * (1 - PowerSeries.X ^ 3) = 1 :=
    PowerSeries.invOfUnit_mul (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) 1 (by simp [pow_succ])
  have hfac : (1 - PowerSeries.X ^ 3 : PowerSeries ℤ) =
      (1 - PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    ring
  have hCU : C = (1 - PowerSeries.X) ^ 3 * U ^ 3 := by
    calc
      C = (U ^ 3 * (1 - PowerSeries.X ^ 3) ^ 3) * C := by
        rw [← mul_pow, hU, one_pow, one_mul]
      _ = (U ^ 3 * (1 - PowerSeries.X) ^ 3) *
            ((1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 3 * C) := by
        rw [hfac, mul_pow]; ring
      _ = (1 - PowerSeries.X) ^ 3 * U ^ 3 := by rw [hC, mul_one, mul_comm]
  have hpoly : (1 - PowerSeries.X : PowerSeries ℤ) ^ 3 =
      (1 - PowerSeries.X ^ 3) - 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2 := by
    ring
  have hU2 : (1 - PowerSeries.X ^ 3) * U ^ 3 = U ^ 2 := by
    calc
      (1 - PowerSeries.X ^ 3) * U ^ 3 = (U * (1 - PowerSeries.X ^ 3)) * U ^ 2 := by ring
      _ = U ^ 2 := by rw [hU, one_mul]
  calc
    C = ((1 - PowerSeries.X ^ 3) - 3 * PowerSeries.X + 3 * PowerSeries.X ^ 2) * U ^ 3 := by
      rw [hCU, hpoly]
    _ = (1 - PowerSeries.X ^ 3) * U ^ 3 - 3 * (PowerSeries.X * U ^ 3) +
          3 * (PowerSeries.X ^ 2 * U ^ 3) := by
      ring
    _ = U ^ 2 - 3 * (PowerSeries.X * U ^ 3) + 3 * (PowerSeries.X ^ 2 * U ^ 3) := by rw [hU2]

private lemma three_mul_choose_two_add_two (m : ℕ) :
    3 * (m + 2).choose 2 = 3 * (m + 1) * (m + 2) / 2 := by
  rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 2) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
    have h2 : 3 * (2 * k + 1) * (2 * k + 2) = 2 * (3 * (k + 1) * (2 * k + 1)) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; ring
  · have h1 : (2 * k + 1 + 2) * (2 * k + 1 + 1) = 2 * ((2 * k + 3) * (k + 1)) := by ring
    have h2 : 3 * (2 * k + 1 + 1) * (2 * k + 1 + 2) = 2 * (3 * (k + 1) * (2 * k + 3)) := by ring
    rw [h1, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; ring

private lemma cast_three_mul_div_two (m : ℕ) :
    (((3 * (m + 1) * (m + 2) / 2 : ℕ) : ℤ) : ℚ) =
      3 * ((m : ℚ) + 1) * ((m : ℚ) + 2) / 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h : 3 * (2 * k + 1) * (2 * k + 2) = 2 * (3 * (2 * k + 1) * (k + 1)) := by ring
    rw [h, Nat.mul_div_right _ (by omega)]; push_cast; ring
  · have h : 3 * (2 * k + 1 + 1) * (2 * k + 1 + 2) = 2 * (3 * (k + 1) * (2 * k + 3)) := by ring
    rw [h, Nat.mul_div_right _ (by omega)]; push_cast; ring

/-- Closed form for `invCyclotomicCubeCoeff` on multiples of $3$:
$[z^{3j}]\,(1 + z + z^2)^{-3} = j + 1$. -/
theorem invCyclotomicCubeCoeff_three_mul (j : ℕ) :
    invCyclotomicCubeCoeff (3 * j) = (j : ℤ) + 1 := by
  rw [invCyclotomicCubeCoeff_def, invCyclotomicCube_decomp, map_add, map_sub,
    show (3 : PowerSeries ℤ) = PowerSeries.C 3 by rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_invOfUnit_one_sub_X_cube_pow 1 (3 * j),
    ite_eq_left (by omega : 3 * j % 3 = 0), show 3 * j / 3 = j by omega, Nat.choose_one_right]
  rcases j with _ | j
  · simp [PowerSeries.coeff_X_pow_mul']
  · rw [show 3 * (j + 1) = (3 * j + 2) + 1 by omega, PowerSeries.coeff_succ_X_mul,
      coeff_invOfUnit_one_sub_X_cube_pow 2 (3 * j + 2), ite_eq_right (by omega),
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 3 * j + 2 + 1),
      show 3 * j + 2 + 1 - 2 = 3 * j + 1 by omega,
      coeff_invOfUnit_one_sub_X_cube_pow 2 (3 * j + 1), ite_eq_right (by omega)]
    push_cast; ring

/-- Closed form for `invCyclotomicCubeCoeff` on $3j + 1$:
$[z^{3j+1}]\,(1 + z + z^2)^{-3} = -3(j + 1)(j + 2) / 2$. -/
theorem invCyclotomicCubeCoeff_three_mul_add_one (j : ℕ) :
    invCyclotomicCubeCoeff (3 * j + 1) = -((3 * (j + 1) * (j + 2) / 2 : ℕ) : ℤ) := by
  rw [invCyclotomicCubeCoeff_def, invCyclotomicCube_decomp, map_add, map_sub,
    show (3 : PowerSeries ℤ) = PowerSeries.C 3 by rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_invOfUnit_one_sub_X_cube_pow 1 (3 * j + 1),
    ite_eq_right (by omega), PowerSeries.coeff_succ_X_mul,
    coeff_invOfUnit_one_sub_X_cube_pow 2 (3 * j), ite_eq_left (by omega : 3 * j % 3 = 0),
    show 3 * j / 3 = j by omega, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_invOfUnit_one_sub_X_cube_pow 2 (3 * j + 1 - 2), ite_eq_right (by omega), mul_zero,
      add_zero, zero_sub, ← three_mul_choose_two_add_two j]
    push_cast; ring
  · rw [mul_zero, add_zero, zero_sub, ← three_mul_choose_two_add_two j]
    push_cast; ring

/-- Closed form for `invCyclotomicCubeCoeff` on $3m + 2$:
$[z^{3m+2}]\,(1 + z + z^2)^{-3} = 3(m + 1)(m + 2) / 2$. -/
theorem invCyclotomicCubeCoeff_three_mul_add_two (m : ℕ) :
    invCyclotomicCubeCoeff (3 * m + 2) = ((3 * (m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
  rw [invCyclotomicCubeCoeff_def, invCyclotomicCube_decomp, map_add, map_sub,
    show (3 : PowerSeries ℤ) = PowerSeries.C 3 by rfl, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_invOfUnit_one_sub_X_cube_pow 1 (3 * m + 2),
    ite_eq_right (by omega), show 3 * m + 2 = (3 * m + 1) + 1 by omega,
    PowerSeries.coeff_succ_X_mul, coeff_invOfUnit_one_sub_X_cube_pow 2 (3 * m + 1),
    ite_eq_right (by omega), PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega : 2 ≤ 3 * m + 1 + 1), show 3 * m + 1 + 1 - 2 = 3 * m by omega,
    coeff_invOfUnit_one_sub_X_cube_pow 2 (3 * m), ite_eq_left (by omega : 3 * m % 3 = 0),
    show 3 * m / 3 = m by omega, ← three_mul_choose_two_add_two m]
  push_cast; ring

/-- Shifted index form of `invCyclotomicCubeCoeff` at $3j - 1$ for $1 \le j$:
$[z^{3j-1}]\,(1 + z + z^2)^{-3} = 3j(j + 1) / 2$. -/
theorem invCyclotomicCubeCoeff_three_mul_sub_one {j : ℕ} (hj : 1 ≤ j) :
    invCyclotomicCubeCoeff (3 * j - 1) = ((3 * j * (j + 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega, invCyclotomicCubeCoeff_three_mul_add_two]

private lemma neg_one_pow_three_mul_eq_zpow (j : ℕ) :
    (-1 : ℚ) ^ (3 * j) = -((-1 : ℚ) ^ ((j : ℤ) - 1)) := by
  have h3 : (-1 : ℚ) ^ (3 * j) = (-1 : ℚ) ^ j := by
    rw [pow_mul, show (-1 : ℚ) ^ 3 = -1 by norm_num]
  have hz : (-1 : ℚ) ^ ((j : ℤ) - 1) = -((-1 : ℚ) ^ j) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one, div_neg, div_one]
  rw [h3, hz, neg_neg]

/-- Evaluation of $[X^2]\,to_{3j}((X + 3) / 4)$ for every $j \in \mathbb{N}$ (including $j = 0$):
$[X^2]\,to_{3j}((X + 3) / 4) = (-1)^{j - 1} j (3j + 1) / 2$. -/
theorem coeff_two_modifiedChebyshev_add_three_div_four_three_mul (j : ℕ) :
    ((modifiedChebyshev ℚ (3 * j)).comp ((X + C 3) * C (1 / 4))).coeff 2 =
      (-1 : ℚ) ^ ((j : ℤ) - 1) * (j : ℚ) * (3 * (j : ℚ) + 1) / 2 := by
  rcases j with _ | m
  · rw [mul_zero, coeff_modifiedChebyshev_add_three_div_four_of_lt (by omega : 0 < 2)]
    simp
  · rw [coeff_modifiedChebyshev_add_three_div_four_of_succ_le (by omega : 3 ≤ 3 * (m + 1)),
      pow_add, neg_one_sq, mul_one, neg_one_pow_three_mul_eq_zpow (m + 1),
      show 3 * (m + 1) - 2 - 1 = 3 * m by omega, show 3 * (m + 1) - 2 = 3 * m + 1 by omega,
      ← cast_invCyclotomicCubeCoeff, ← cast_invCyclotomicCubeCoeff,
      invCyclotomicCubeCoeff_three_mul_add_one, invCyclotomicCubeCoeff_three_mul, Int.cast_neg,
      cast_three_mul_div_two]
    push_cast; ring

/-- Vanishing of $[X^2]\,to_{3j+1}((X + 3) / 4)$ for every $j \in \mathbb{N}$. -/
theorem coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_one (j : ℕ) :
    ((modifiedChebyshev ℚ (3 * j + 1)).comp ((X + C 3) * C (1 / 4))).coeff 2 = 0 := by
  rcases j with _ | m
  · exact coeff_modifiedChebyshev_add_three_div_four_of_lt (by omega : 3 * 0 + 1 < 2)
  · rw [coeff_modifiedChebyshev_add_three_div_four_of_succ_le (by omega : 3 ≤ 3 * (m + 1) + 1),
      show 3 * (m + 1) + 1 - 2 - 1 = 3 * m + 1 by omega,
      show 3 * (m + 1) + 1 - 2 = 3 * m + 2 by omega,
      ← cast_invCyclotomicCubeCoeff, ← cast_invCyclotomicCubeCoeff,
      invCyclotomicCubeCoeff_three_mul_add_two, invCyclotomicCubeCoeff_three_mul_add_one]
    push_cast; ring

/-- Evaluation of $[X^2]\,to_{3j+2}((X + 3) / 4)$ for every $j \in \mathbb{N}$:
$[X^2]\,to_{3j+2}((X + 3) / 4) = (-1)^j (j + 1)(3j + 2) / 2$. -/
theorem coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_two (j : ℕ) :
    ((modifiedChebyshev ℚ (3 * j + 2)).comp ((X + C 3) * C (1 / 4))).coeff 2 =
      (-1 : ℚ) ^ (j : ℤ) * ((j : ℚ) + 1) * (3 * (j : ℚ) + 2) / 2 := by
  rcases j with _ | m
  · rw [mul_zero, zero_add, coeff_modifiedChebyshev_add_three_div_four_self]
    norm_num
  · rw [coeff_modifiedChebyshev_add_three_div_four_of_succ_le (by omega : 3 ≤ 3 * (m + 1) + 2),
      show 3 * (m + 1) + 2 + 2 = 3 * (m + 1) + 4 by omega, pow_add,
      show (-1 : ℚ) ^ 4 = 1 by norm_num, mul_one, pow_mul, show (-1 : ℚ) ^ 3 = -1 by norm_num,
      zpow_natCast, show 3 * (m + 1) + 2 - 2 - 1 = 3 * m + 2 by omega,
      show 3 * (m + 1) + 2 - 2 = 3 * (m + 1) by omega,
      ← cast_invCyclotomicCubeCoeff, ← cast_invCyclotomicCubeCoeff,
      invCyclotomicCubeCoeff_three_mul, invCyclotomicCubeCoeff_three_mul_add_two,
      cast_three_mul_div_two]
    push_cast; ring

/-- Shifted evaluation of $[X^2]\,to_{3j-1}((X + 3) / 4)$ for $1 \le j$:
$[X^2]\,to_{3j-1}((X + 3) / 4) = (-1)^{j - 1} j (3j - 1) / 2$. -/
theorem coeff_two_modifiedChebyshev_add_three_div_four_three_mul_sub_one {j : ℕ} (hj : 1 ≤ j) :
    ((modifiedChebyshev ℚ (3 * j - 1)).comp ((X + C 3) * C (1 / 4))).coeff 2 =
      (-1 : ℚ) ^ ((j : ℤ) - 1) * (j : ℚ) * (3 * (j : ℚ) - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega,
    coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_two,
    show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
  push_cast; ring

private lemma coeff_two_modifiedChebyshev_add_three_div_four_eq_sum (n : ℕ) :
    (2 * (n : ℚ) + 1) * ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n + k) * (((n + k + 1).choose (2 * k + 1) : ℚ) / ((n : ℚ) + k + 1)) *
          (k.choose 2 : ℚ) * (3 : ℚ) ^ ((k : ℤ) - 2) =
      ((modifiedChebyshev ℚ n).comp ((X + C 3) * C (1 / 4))).coeff 2 := by
  have h := coeff_modifiedChebyshev_shift 1 n 2
  have harg : (X + C (1 : ℚ) + 2 : ℚ[X]) = X + C 3 := by
    rw [map_one, map_ofNat]; ring
  rw [harg] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show ((1 : ℚ) + 2) = 3 by norm_num, show ((2 : ℕ) : ℤ) = 2 by rfl]
  ring

/-- Hypergeometric binomial sum evaluation at $n = 3j$ (for all $j \in \mathbb{N}$):
$(2(3j)+1)\sum_{k=0}^{3j} (-1)^{3j+k} \frac{\binom{3j+k+1}{2k+1}}{3j+k+1}\binom{k}{2} 3^{k-2} =
(-1)^{j-1} j(3j + 1) / 2$. -/
theorem sum_modifiedChebyshev_choose_two_three_pow_three_mul (j : ℕ) :
    (2 * ((3 * j : ℕ) : ℚ) + 1) * ∑ k ∈ Finset.range (3 * j + 1),
        (-1 : ℚ) ^ (3 * j + k) *
          (((3 * j + k + 1).choose (2 * k + 1) : ℚ) / (((3 * j : ℕ) : ℚ) + k + 1)) *
          (k.choose 2 : ℚ) * (3 : ℚ) ^ ((k : ℤ) - 2) =
      (-1 : ℚ) ^ ((j : ℤ) - 1) * (j : ℚ) * (3 * (j : ℚ) + 1) / 2 := by
  rw [coeff_two_modifiedChebyshev_add_three_div_four_eq_sum (3 * j),
    coeff_two_modifiedChebyshev_add_three_div_four_three_mul]

/-- Hypergeometric binomial sum vanishing at $n = 3j + 1$ (for all $j \in \mathbb{N}$). -/
theorem sum_modifiedChebyshev_choose_two_three_pow_three_mul_add_one (j : ℕ) :
    (2 * ((3 * j + 1 : ℕ) : ℚ) + 1) * ∑ k ∈ Finset.range (3 * j + 1 + 1),
        (-1 : ℚ) ^ (3 * j + 1 + k) *
          (((3 * j + 1 + k + 1).choose (2 * k + 1) : ℚ) / (((3 * j + 1 : ℕ) : ℚ) + k + 1)) *
          (k.choose 2 : ℚ) * (3 : ℚ) ^ ((k : ℤ) - 2) = 0 := by
  rw [coeff_two_modifiedChebyshev_add_three_div_four_eq_sum (3 * j + 1),
    coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_one]

/-- Hypergeometric binomial sum evaluation at $n = 3j + 2$ (for all $j \in \mathbb{N}$):
equals $(-1)^j (j + 1)(3j + 2) / 2$. -/
theorem sum_modifiedChebyshev_choose_two_three_pow_three_mul_add_two (j : ℕ) :
    (2 * ((3 * j + 2 : ℕ) : ℚ) + 1) * ∑ k ∈ Finset.range (3 * j + 2 + 1),
        (-1 : ℚ) ^ (3 * j + 2 + k) *
          (((3 * j + 2 + k + 1).choose (2 * k + 1) : ℚ) / (((3 * j + 2 : ℕ) : ℚ) + k + 1)) *
          (k.choose 2 : ℚ) * (3 : ℚ) ^ ((k : ℤ) - 2) =
      (-1 : ℚ) ^ (j : ℤ) * ((j : ℚ) + 1) * (3 * (j : ℚ) + 2) / 2 := by
  rw [coeff_two_modifiedChebyshev_add_three_div_four_eq_sum (3 * j + 2),
    coeff_two_modifiedChebyshev_add_three_div_four_three_mul_add_two]

/-- Hypergeometric binomial sum evaluation at $n = 3j - 1$ for $1 \le j$:
equals $(-1)^{j-1} j(3j - 1) / 2$. -/
theorem sum_modifiedChebyshev_choose_two_three_pow_three_mul_sub_one {j : ℕ} (hj : 1 ≤ j) :
    (2 * ((3 * j - 1 : ℕ) : ℚ) + 1) * ∑ k ∈ Finset.range (3 * j - 1 + 1),
        (-1 : ℚ) ^ (3 * j - 1 + k) *
          (((3 * j - 1 + k + 1).choose (2 * k + 1) : ℚ) / (((3 * j - 1 : ℕ) : ℚ) + k + 1)) *
          (k.choose 2 : ℚ) * (3 : ℚ) ^ ((k : ℤ) - 2) =
      (-1 : ℚ) ^ ((j : ℤ) - 1) * (j : ℚ) * (3 * (j : ℚ) - 1) / 2 := by
  rw [coeff_two_modifiedChebyshev_add_three_div_four_eq_sum (3 * j - 1),
    coeff_two_modifiedChebyshev_add_three_div_four_three_mul_sub_one hj]

end InvCyclotomicCubeAndWZ2

section MacMahonChebyshevSeq

/-- The two-parameter rational binomial sum
$$f_t(n) = \sum_{k=0}^n \frac{(-1)^k (2n + 1)\binom{2n + 1 - k}{k}}{2n + 1 - k}
  \binom{n - k}{t} 3^{n - k - t}.$$ -/
noncomputable def macMahonChebyshevSeq (t n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ k * (2 * (n : ℚ) + 1) *
      (((2 * n + 1 - k).choose k : ℚ) / (2 * (n : ℚ) + 1 - k)) *
      ((n - k).choose t : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) - (t : ℤ))

/-- Explicit definition of `macMahonChebyshevSeq`. -/
theorem macMahonChebyshevSeq_def (t n : ℕ) :
    macMahonChebyshevSeq t n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (2 * (n : ℚ) + 1) *
          (((2 * n + 1 - k).choose k : ℚ) / (2 * (n : ℚ) + 1 - k)) *
          ((n - k).choose t : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) - (t : ℤ)) := by
  rfl

/-- Reversing the summation index $k \mapsto n - k$ identifies `macMahonChebyshevSeq t n` with the
$t$-th polynomial coefficient of $to_n((X + 3) / 4)$. -/
theorem macMahonChebyshevSeq_eq_coeff_modifiedChebyshev (t n : ℕ) :
    macMahonChebyshevSeq t n =
      ((modifiedChebyshev ℚ n).comp ((X + C 3) * C (1 / 4))).coeff t := by
  have h := coeff_modifiedChebyshev_shift 1 n t
  have harg : (X + C (1 : ℚ) + 2 : ℚ[X]) = X + C 3 := by rw [map_one, map_ofNat]; ring
  rw [harg] at h
  rw [h, Finset.mul_sum, ← Finset.sum_range_reflect, macMahonChebyshevSeq_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega]
  have hchoose : (n + (n - k) + 1).choose (2 * (n - k) + 1) = (2 * n + 1 - k).choose k := by
    rw [show n + (n - k) + 1 = 2 * n + 1 - k by omega,
      ← Nat.choose_symm (by omega : 2 * (n - k) + 1 ≤ 2 * n + 1 - k)]
    congr 1; omega
  have hsign : (-1 : ℚ) ^ (n + (n - k)) = (-1 : ℚ) ^ k := by
    have hev : (-1 : ℚ) ^ (n + (n - k)) * (-1 : ℚ) ^ k = (-1 : ℚ) ^ (2 * n) := by
      rw [← pow_add, show n + (n - k) + k = 2 * n by omega]
    have h2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℚ) ^ (n + (n - k)) = ((-1 : ℚ) ^ (n + (n - k)) * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ k := by
        rw [mul_assoc, h2, mul_one]
      _ = (-1 : ℚ) ^ k := by rw [hev, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hchoose, hsign, show ((n : ℚ) + ((n - k : ℕ) : ℚ) + 1) = 2 * (n : ℚ) + 1 - k by
      rw [Nat.cast_sub hkn]; ring,
    show (((n - k : ℕ) : ℤ) - (t : ℤ)) = (n : ℤ) - (k : ℤ) - (t : ℤ) by omega,
    show ((1 : ℚ) + 2) = 3 by norm_num]
  ring

private lemma modifiedChebyshev_add_three_div_four_recurrence_poly (n : ℕ) :
    (modifiedChebyshev ℚ (n + 2)).comp ((X + C 3) * C (1 / 4)) -
      (modifiedChebyshev ℚ (n + 1)).comp ((X + C 3) * C (1 / 4)) +
      (modifiedChebyshev ℚ n).comp ((X + C 3) * C (1 / 4)) =
      X * (modifiedChebyshev ℚ (n + 1)).comp ((X + C 3) * C (1 / 4)) := by
  have hrec := congr_arg (fun p : ℚ[X] ↦ p.comp ((X + C 3) * C (1 / 4)))
    (modifiedChebyshev_add_two ℚ n)
  simp only [sub_comp, mul_comp, ofNat_comp, X_comp, Nat.cast_ofNat] at hrec
  have hu : (4 : ℚ[X]) * ((X + C 3) * C (1 / 4)) - 2 = X + 1 := by
    calc
      (4 : ℚ[X]) * ((X + C 3) * C (1 / 4)) - 2
          = (X + C 3) * C ((4 : ℚ) * (1 / 4)) - 2 := by
            rw [C_mul, show (4 : ℚ[X]) = C 4 by rfl]; ring
      _ = X + 1 := by norm_num; rw [map_ofNat]; ring
  rw [hu] at hrec
  linear_combination hrec

private lemma modifiedChebyshev_one_comp_add_three_div_four :
    (modifiedChebyshev ℚ 1).comp ((X + C 3) * C (1 / 4)) = X := by
  rw [modifiedChebyshev_one]
  simp only [sub_comp, mul_comp, ofNat_comp, X_comp, Nat.cast_ofNat]
  calc
    (4 : ℚ[X]) * ((X + C 3) * C (1 / 4)) - 3
        = (X + C 3) * C ((4 : ℚ) * (1 / 4)) - 3 := by
          rw [C_mul, show (4 : ℚ[X]) = C 4 by rfl]; ring
    _ = X := by norm_num; rw [map_ofNat]; ring

/-- Initial evaluation $f_0(0) = 1$. -/
@[simp, grind =]
theorem macMahonChebyshevSeq_zero_zero : macMahonChebyshevSeq 0 0 = 1 := by
  rw [macMahonChebyshevSeq_eq_coeff_modifiedChebyshev,
    coeff_modifiedChebyshev_add_three_div_four_self]

/-- Initial evaluation $f_0(1) = 0$. -/
@[simp, grind =]
theorem macMahonChebyshevSeq_zero_one : macMahonChebyshevSeq 0 1 = 0 := by
  rw [macMahonChebyshevSeq_eq_coeff_modifiedChebyshev,
    modifiedChebyshev_one_comp_add_three_div_four, coeff_X_zero]

/-- Vanishing initial condition $f_{t+1}(0) = 0$ for every $t \in \mathbb{N}$. -/
@[simp, grind =]
theorem macMahonChebyshevSeq_succ_zero (t : ℕ) : macMahonChebyshevSeq (t + 1) 0 = 0 := by
  rw [macMahonChebyshevSeq_eq_coeff_modifiedChebyshev]
  exact coeff_modifiedChebyshev_add_three_div_four_of_lt (Nat.zero_lt_succ t)

/-- Initial difference identity $f_{t+1}(1) - f_{t+1}(0) = f_t(0)$ for every $t \in \mathbb{N}$. -/
theorem macMahonChebyshevSeq_succ_one_sub_zero (t : ℕ) :
    macMahonChebyshevSeq (t + 1) 1 - macMahonChebyshevSeq (t + 1) 0 =
      macMahonChebyshevSeq t 0 := by
  rw [macMahonChebyshevSeq_succ_zero, sub_zero, macMahonChebyshevSeq_eq_coeff_modifiedChebyshev,
    macMahonChebyshevSeq_eq_coeff_modifiedChebyshev, modifiedChebyshev_one_comp_add_three_div_four,
    modifiedChebyshev_zero, one_comp, coeff_X, coeff_one]
  rcases t with _ | t <;> simp

/-- Homogeneous recurrence at $t = 0$: $f_0(n + 2) - f_0(n + 1) + f_0(n) = 0$. -/
theorem macMahonChebyshevSeq_zero_recurrence (n : ℕ) :
    macMahonChebyshevSeq 0 (n + 2) - macMahonChebyshevSeq 0 (n + 1) + macMahonChebyshevSeq 0 n =
      0 := by
  simp only [macMahonChebyshevSeq_eq_coeff_modifiedChebyshev]
  have h := congr_arg (fun p : ℚ[X] ↦ p.coeff 0)
    (modifiedChebyshev_add_three_div_four_recurrence_poly n)
  simpa [coeff_add, coeff_sub] using h

/-- Successor-indexed repaired recurrence:
$f_{t+1}(n + 2) - f_{t+1}(n + 1) + f_{t+1}(n) = f_t(n + 1)$ for all $t, n \in \mathbb{N}$. -/
theorem macMahonChebyshevSeq_succ_recurrence (t n : ℕ) :
    macMahonChebyshevSeq (t + 1) (n + 2) - macMahonChebyshevSeq (t + 1) (n + 1) +
        macMahonChebyshevSeq (t + 1) n =
      macMahonChebyshevSeq t (n + 1) := by
  simp only [macMahonChebyshevSeq_eq_coeff_modifiedChebyshev]
  have h := congr_arg (fun p : ℚ[X] ↦ p.coeff (t + 1))
    (modifiedChebyshev_add_three_div_four_recurrence_poly n)
  simpa [coeff_add, coeff_sub, coeff_X_mul] using h

/-- Sharp repaired two-parameter recurrence for $1 \le t$:
$f_t(n + 2) - f_t(n + 1) + f_t(n) = f_{t - 1}(n + 1)$. -/
theorem macMahonChebyshevSeq_recurrence {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    macMahonChebyshevSeq t (n + 2) - macMahonChebyshevSeq t (n + 1) + macMahonChebyshevSeq t n =
      macMahonChebyshevSeq (t - 1) (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simpa using macMahonChebyshevSeq_succ_recurrence m n

/-- Rational ordinary generating function for $n \mapsto f_t(n)$ in
$\mathbb{Q}\llbracket X \rrbracket$:
$(\sum_{n \ge 0} f_t(n) X^n) \cdot (1 - X + X^2)^{t+1} = X^t (1 - X)$. -/
theorem powerSeries_macMahonChebyshevSeq_mul (t : ℕ) :
    PowerSeries.mk (fun n ↦ macMahonChebyshevSeq t n) *
        (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ (t + 1) =
      PowerSeries.X ^ t * (1 - PowerSeries.X) := by
  have hquad : ∀ (F : PowerSeries ℚ) (n : ℕ),
      PowerSeries.coeff (n + 2) (F * (1 - PowerSeries.X + PowerSeries.X ^ 2)) =
        PowerSeries.coeff (n + 2) F - PowerSeries.coeff (n + 1) F + PowerSeries.coeff n F := by
    intro F n
    rw [mul_comm, add_mul, sub_mul, one_mul, PowerSeries.X_mul,
      show PowerSeries.X ^ 2 * F = PowerSeries.X * (PowerSeries.X * F) by ring]
    simp
  have hquad1 : ∀ F : PowerSeries ℚ,
      PowerSeries.coeff 1 (F * (1 - PowerSeries.X + PowerSeries.X ^ 2)) =
        PowerSeries.coeff 1 F - PowerSeries.coeff 0 F := by
    intro F
    rw [mul_comm, add_mul, sub_mul, one_mul, map_add, map_sub,
      show (1 : ℕ) = 0 + 1 by rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega : ¬ 2 ≤ 0 + 1), add_zero]
  induction t with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_mul]
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | _ | n
    · simp
    · rw [hquad1]; simp
    · rw [show n + 1 + 1 = n + 2 by rfl, hquad]
      simp only [PowerSeries.coeff_mk]
      rw [macMahonChebyshevSeq_zero_recurrence n, map_sub,
        PowerSeries.coeff_one, ite_eq_right (by omega : n + 2 ≠ 0),
        PowerSeries.coeff_X, ite_eq_right (by omega : n + 2 ≠ 1), sub_zero]
  | succ t ih =>
    have hstep : PowerSeries.mk (fun n ↦ macMahonChebyshevSeq (t + 1) n) *
        (1 - PowerSeries.X + PowerSeries.X ^ 2) =
        PowerSeries.X * PowerSeries.mk (fun n ↦ macMahonChebyshevSeq t n) := by
      refine PowerSeries.ext fun n ↦ ?_
      rcases n with _ | _ | n
      · simp
      · rw [hquad1]; simpa using macMahonChebyshevSeq_succ_one_sub_zero t
      · rw [show n + 1 + 1 = n + 2 by rfl, hquad]
        simpa using macMahonChebyshevSeq_succ_recurrence t n
    calc
      PowerSeries.mk (fun n ↦ macMahonChebyshevSeq (t + 1) n) *
            (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ (t + 2)
          = (PowerSeries.mk (fun n ↦ macMahonChebyshevSeq (t + 1) n) *
              (1 - PowerSeries.X + PowerSeries.X ^ 2)) *
              (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ (t + 1) := by ring
      _ = PowerSeries.X * (PowerSeries.mk (fun n ↦ macMahonChebyshevSeq t n) *
            (1 - PowerSeries.X + PowerSeries.X ^ 2) ^ (t + 1)) := by rw [hstep, mul_assoc]
      _ = PowerSeries.X ^ (t + 1) * (1 - PowerSeries.X) := by rw [ih]; ring

/-- Concrete counterexample at $(t, n) = (1, 0)$ refuting the verbatim unshifted recurrence
$f_t(n + 2) - f_t(n + 1) + f_t(n) = f_{t - 1}(n)$: the left-hand side equals $0$ whereas
$f_0(0) = 1$. -/
theorem macMahonChebyshevSeq_one_two_sub_ne :
    macMahonChebyshevSeq 1 2 - macMahonChebyshevSeq 1 1 + macMahonChebyshevSeq 1 0 ≠
      macMahonChebyshevSeq 0 0 := by
  rw [macMahonChebyshevSeq_succ_recurrence 0 0, macMahonChebyshevSeq_zero_one,
    macMahonChebyshevSeq_zero_zero]
  exact zero_ne_one

/-- Non-degenerate counterexample at $(t, n) = (2, 0)$ (where $t - 1 = 1 \ge 1$): the left-hand
side equals $1$ whereas $f_1(0) = 0$. -/
theorem macMahonChebyshevSeq_two_two_sub_ne :
    macMahonChebyshevSeq 2 2 - macMahonChebyshevSeq 2 1 + macMahonChebyshevSeq 2 0 ≠
      macMahonChebyshevSeq 1 0 := by
  have hf11 : macMahonChebyshevSeq 1 1 = 1 := by
    have h := macMahonChebyshevSeq_succ_one_sub_zero 0
    rwa [macMahonChebyshevSeq_succ_zero, sub_zero, macMahonChebyshevSeq_zero_zero] at h
  rw [macMahonChebyshevSeq_succ_recurrence 1 0, hf11, macMahonChebyshevSeq_succ_zero 0]
  exact one_ne_zero

/-- Disproof of the verbatim recurrence stated in the source ($f_t(n + 2) - f_t(n + 1) + f_t(n) =
f_{t - 1}(n)$ for all $t \ge 1$ and $n \in \mathbb{N}$). -/
theorem not_forall_macMahonChebyshevSeq_verbatim_recurrence :
    ¬ ∀ t ≥ 1, ∀ n : ℕ,
      macMahonChebyshevSeq t (n + 2) - macMahonChebyshevSeq t (n + 1) + macMahonChebyshevSeq t n =
        macMahonChebyshevSeq (t - 1) n := fun h ↦
  macMahonChebyshevSeq_two_two_sub_ne (h 2 (by omega) 0)

end MacMahonChebyshevSeq

end Papers.arxiv_2409_20400
