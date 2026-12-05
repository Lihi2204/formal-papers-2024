module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "Prefixes of Stanley's Catalan paths with odd returns to the
   x-axis -- standard version and skew Catalan-Stanley paths", arXiv:2402.01429 (v1),
   https://arxiv.org/abs/2402.01429. Copyright (c) 2024 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Polynomial.RingDivision
public import Papers.arxiv_2402_01429.SkewSection

import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Skew Stanley--Dyck Rational Expansions, Total Prefix Generating Function, and Coefficients

Formalization of the rational expansions, geometric decompositions, total prefix generating
function, and weighted trinomial coefficient formulas in Section 3 (and OEIS A002212 from
Section 1) of Helmut Prodinger, *Prefixes of Stanley's Catalan paths with odd returns to the
$x$-axis -- standard version and skew Catalan-Stanley paths* (`arXiv:2402.01429v1`,
lines 202--203, 760--800).

## Main declarations

- `Combinatorics.skewS_sq_mul_denom`, `Combinatorics.skewR2_sq_mul_denom`,
  `Combinatorics.skewE_rational_expansion_mul`, `Combinatorics.skewF_rational_expansion_mul`,
  `Combinatorics.skewF_rational_expansion_scaled_mul`, `Combinatorics.skewG_rational_pos`,
  `Combinatorics.skewH_rational_expansion_mul`,
  `Combinatorics.skewH_rational_expansion_scaled_mul`,
  `Combinatorics.skewK_rational_expansion_mul`: expansion-ready rational forms for `E, F, G, H, K`.
- `Combinatorics.skewE_expansion`, `Combinatorics.skewF_expansion`,
  `Combinatorics.skewH_expansion`, `Combinatorics.skewK_expansion`: even/odd geometric series
  expansions in $u$ with ratio $(r_2 / (2 - z^2))^2$.
- `Combinatorics.skewG_decomp_mul`, `Combinatorics.skewG_decomp_scaled`,
  `Combinatorics.skewG_decomp_inv`, `Combinatorics.skewG_expansion`, `Combinatorics.skewGSeq_eq`:
  decomposition and expansion of $G(u)$ and closed form for $g_k(z)$ ($k \ge 1$).
- `Combinatorics.two_mul_skewPrefixGF_mul_eq`, `Combinatorics.skewPrefixGF_eq`,
  `Combinatorics.skewStanleyPrefixCount_values`: total prefix generating function
  $E(1) + F(1) + G(1) + H(1) + K(1)$ and exact prefix counts for $n = 0, \dots, 9$.
- `Combinatorics.weightedTrinomial`, `Combinatorics.weightedTrinomial_def`,
  `Combinatorics.coeff_weightedTrinomial`, `Combinatorics.skewS_eq_two_add_X_mul`,
  `Combinatorics.two_mul_X_sq_mul_skewS`, `Combinatorics.coeff_skewS_pow_zero`,
  `Combinatorics.coeff_skewS_pow`, `Combinatorics.coeff_add_skewR2_pow`,
  `Combinatorics.coeff_add_skewR2_pow_alt`, `Combinatorics.coeff_skewV_values`,
  `Combinatorics.coeff_skewR2_odd_values`: weighted $(1, 3, 1)$ trinomial coefficients, exact
  formulas for $[Z^n] s(Z)^\ell = [z^{2n+\ell}] r_2(z)^\ell$, and OEIS A002212 values.

## Source correspondence

- `main.tex` (`arXiv:2402.01429v1`, Sections 1 and 3):
  - Lines 202--203: `coeff_skewV_values`, `coeff_skewR2_odd_values`.
  - Lines 760--769: `skewS_sq_mul_denom`, `skewR2_sq_mul_denom`,
    `skewE_rational_expansion_mul`, `skewF_rational_expansion_mul`,
    `skewF_rational_expansion_scaled_mul`, `skewG_rational_pos`,
    `skewH_rational_expansion_mul`, `skewH_rational_expansion_scaled_mul`,
    `skewK_rational_expansion_mul`, `skewE_expansion`, `skewF_expansion`,
    `skewH_expansion`, `skewK_expansion`.
  - Lines 773--775: `skewG_decomp_mul`, `skewG_decomp_scaled`, `skewG_decomp_inv`,
    `skewG_expansion`, `skewGSeq_eq`.
  - Lines 780--782: `two_mul_skewPrefixGF_mul_eq`, `skewPrefixGF_eq`,
    `skewStanleyPrefixCount_values`.
  - Lines 789--800: `weightedTrinomial`, `skewS_eq_two_add_X_mul`,
    `two_mul_X_sq_mul_skewS`, `coeff_skewS_pow_zero`, `coeff_skewS_pow`,
    `coeff_add_skewR2_pow`, `coeff_add_skewR2_pow_alt`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01429

namespace Combinatorics

open PowerSeries

section ExpansionForms

private lemma ne_zero_of_const_ne_zero {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) : f ≠ 0 :=
  fun h0 ↦ hf (by rw [h0, map_zero])

private lemma ne_zero_C_of_const_ne_zero {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    (C f : ℚ⟦X⟧⟦X⟧) ≠ 0 := by
  intro h0
  have h1 := congrArg (PowerSeries.constantCoeff (R := ℚ⟦X⟧)) h0
  rw [constantCoeff_C, constantCoeff_zero] at h1
  exact hf (by rw [h1, map_zero])

private lemma expand_skewS_quadratic :
    (PowerSeries.X : ℚ⟦X⟧) ^ 2 * (PowerSeries.expand 2 two_ne_zero skewS) ^ 2 -
        (1 + PowerSeries.X ^ 2) * PowerSeries.expand 2 two_ne_zero skewS +
        (2 - PowerSeries.X ^ 2) = 0 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) skewS_quadratic
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, expand_X] at h
  exact h

/-- Denominator-clearing identity for `skewS.expand 2`:
$(1 + 2z^4 - z r_2 - z^3 r_2) \cdot s(z^2)^2 = (2 - z^2)^2$. -/
theorem skewS_sq_mul_denom :
    (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
        PowerSeries.X ^ 3 * skewR2) *
      (PowerSeries.expand 2 two_ne_zero skewS) ^ 2 =
      (2 - PowerSeries.X ^ 2) ^ 2 := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let W : ℚ⟦X⟧ := PowerSeries.expand 2 two_ne_zero skewS
  have hzW : z * W = skewR2 := skewR2_def.symm
  have hS := expand_skewS_quadratic
  change z ^ 2 * W ^ 2 - (1 + z ^ 2) * W + (2 - z ^ 2) = 0 at hS
  rw [← hzW]
  linear_combination (-(1 + z ^ 2) * W - (2 - z ^ 2)) * hS

/-- Denominator-clearing identity for `skewR2`:
$(1 + 2z^4 - z r_2 - z^3 r_2) \cdot r_2^2 = z^2 (2 - z^2)^2$. -/
theorem skewR2_sq_mul_denom :
    (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
        PowerSeries.X ^ 3 * skewR2) * skewR2 ^ 2 =
      PowerSeries.X ^ 2 * (2 - PowerSeries.X ^ 2) ^ 2 := by
  linear_combination (-(1 + PowerSeries.X ^ 2) * skewR2 -
    PowerSeries.X * (2 - PowerSeries.X ^ 2)) * skewR2_quadratic

private lemma two_sub_X_sq_mul_inv :
    (2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [map_ofNat])

private lemma one_add_X_sq_mul_inv :
    (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 2)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

private lemma denom_even_factor_eq :
    C (PowerSeries.expand 2 two_ne_zero skewS ^ 2) *
        (C (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
            PowerSeries.X ^ 3 * skewR2) - C (PowerSeries.X ^ 2) * X ^ 2) =
      C ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) ^ 2) *
        (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let W : ℚ⟦X⟧ := PowerSeries.expand 2 two_ne_zero skewS
  have hW : C (W ^ 2) * C (1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2) =
      C ((2 - z ^ 2) ^ 2) := by
    rw [← map_mul, mul_comm, skewS_sq_mul_denom]
  have hWr : C (W ^ 2) * C (z ^ 2) = C (skewR2 ^ 2) := by
    rw [← map_mul, show W ^ 2 * z ^ 2 = (z * W) ^ 2 by ring, ← skewR2_def]
  have hinv : C ((2 - z ^ 2) ^ 2) * C (((2 - z ^ 2)⁻¹) ^ 2) = 1 := by
    rw [← map_mul, ← mul_pow, two_sub_X_sq_mul_inv, one_pow, map_one]
  calc
    C (W ^ 2) *
        (C (1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2) - C (z ^ 2) * X ^ 2)
        = C (W ^ 2) * C (1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2) -
            (C (W ^ 2) * C (z ^ 2)) * X ^ 2 := by ring
    _ = C ((2 - z ^ 2) ^ 2) - C (skewR2 ^ 2) * X ^ 2 := by rw [hW, hWr]
    _ = C ((2 - z ^ 2) ^ 2) -
          (C ((2 - z ^ 2) ^ 2) * C (((2 - z ^ 2)⁻¹) ^ 2)) * C (skewR2 ^ 2) * X ^ 2 := by
        rw [hinv, one_mul]
    _ = C ((2 - z ^ 2) ^ 2) * (1 - C ((skewR2 * (2 - z ^ 2)⁻¹) ^ 2) * X ^ 2) := by
        simp only [mul_pow, map_mul]; ring

private lemma skewE_rhs_W_sq :
    (PowerSeries.expand 2 two_ne_zero skewS) ^ 2 *
        ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X ^ 3) =
      (skewR2 - 2 * PowerSeries.X) * PowerSeries.X * skewR2 ^ 2 := by
  have hzW : PowerSeries.X * PowerSeries.expand 2 two_ne_zero skewS = skewR2 := skewR2_def.symm
  calc
    (PowerSeries.expand 2 two_ne_zero skewS) ^ 2 *
        ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X ^ 3)
        = (skewR2 - 2 * PowerSeries.X) * PowerSeries.X *
            (PowerSeries.X * PowerSeries.expand 2 two_ne_zero skewS) ^ 2 := by ring
    _ = (skewR2 - 2 * PowerSeries.X) * PowerSeries.X * skewR2 ^ 2 := by rw [hzW]

private lemma skewK_rhs_W_sq :
    (PowerSeries.expand 2 two_ne_zero skewS) ^ 2 *
        ((-3 * PowerSeries.X + 2 * skewR2) * PowerSeries.X ^ 4) =
      (2 * skewR2 - 3 * PowerSeries.X) * PowerSeries.X ^ 2 * skewR2 ^ 2 := by
  have hzW : PowerSeries.X * PowerSeries.expand 2 two_ne_zero skewS = skewR2 := skewR2_def.symm
  calc
    (PowerSeries.expand 2 two_ne_zero skewS) ^ 2 *
        ((-3 * PowerSeries.X + 2 * skewR2) * PowerSeries.X ^ 4)
        = (2 * skewR2 - 3 * PowerSeries.X) * PowerSeries.X ^ 2 *
            (PowerSeries.X * PowerSeries.expand 2 two_ne_zero skewS) ^ 2 := by ring
    _ = (2 * skewR2 - 3 * PowerSeries.X) * PowerSeries.X ^ 2 * skewR2 ^ 2 := by rw [hzW]

/-- Repaired expansion-ready rational form for `skewE` (line 760):
$(1 + z^2)(2 - z^2)^2 \bigl(1 - \bigl(\tfrac{r_2}{2-z^2}\bigr)^2 u^2\bigr) E(u) =
(r_2 - 2z) z r_2^2 (u + 2z)$. -/
theorem skewE_rational_expansion_mul :
    C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewE =
      C ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X * skewR2 ^ 2) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  let W : ℚ⟦X⟧ := PowerSeries.expand 2 two_ne_zero skewS
  have h1 := congrArg (C (W ^ 2) * ·) skewE_rational_alt
  have hL :
      C (W ^ 2) *
          (C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                  PowerSeries.X ^ 3 * skewR2) -
                C (PowerSeries.X ^ 2) * X ^ 2) * skewE) =
        C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
          (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewE := by
    calc
      C (W ^ 2) *
          (C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                  PowerSeries.X ^ 3 * skewR2) -
                C (PowerSeries.X ^ 2) * X ^ 2) * skewE)
          = C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (W ^ 2) *
                (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                    PowerSeries.X ^ 3 * skewR2) -
                  C (PowerSeries.X ^ 2) * X ^ 2)) * skewE := by ring
      _ = C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
            (C ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) ^ 2) *
              (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2)) * skewE := by
          rw [denom_even_factor_eq]
      _ = C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
            (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewE := by
          rw [map_mul]; ring
  have hR :
      C (W ^ 2) * (C ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X ^ 3) *
          (X + 2 * C (PowerSeries.X : ℚ⟦X⟧))) =
        C ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X * skewR2 ^ 2) *
          (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
    rw [← mul_assoc, ← map_mul, skewE_rhs_W_sq]
  rw [hL, hR] at h1
  exact h1

/-- Repaired expansion-ready rational form for `skewF` without $z^2$-scaling (line 762, using
$s(z^2)^2 = (r_2/z)^2$):
$(1 + z^2)(2 - z^2)^2 \bigl(1 - \bigl(\tfrac{r_2}{2-z^2}\bigr)^2 u^2\bigr) F(u) =
(r_2 - 2z) s(z^2)^2 (1 - z r_2 - z^3 r_2 + z^3 u)$. -/
theorem skewF_rational_expansion_mul :
    C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewF =
      C ((skewR2 - 2 * PowerSeries.X) * (PowerSeries.expand 2 two_ne_zero skewS) ^ 2) *
        (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
          C (PowerSeries.X ^ 3) * X) := by
  let W : ℚ⟦X⟧ := PowerSeries.expand 2 two_ne_zero skewS
  have h1 := congrArg (C (W ^ 2) * ·) skewF_rational_alt
  have hL :
      C (W ^ 2) *
          (C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                  PowerSeries.X ^ 3 * skewR2) -
                C (PowerSeries.X ^ 2) * X ^ 2) * skewF) =
        C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
          (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewF := by
    calc
      C (W ^ 2) *
          (C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                  PowerSeries.X ^ 3 * skewR2) -
                C (PowerSeries.X ^ 2) * X ^ 2) * skewF)
          = C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (W ^ 2) *
                (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                    PowerSeries.X ^ 3 * skewR2) -
                  C (PowerSeries.X ^ 2) * X ^ 2)) * skewF := by ring
      _ = C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
            (C ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) ^ 2) *
              (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2)) * skewF := by
          rw [denom_even_factor_eq]
      _ = C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
            (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewF := by
          rw [map_mul]; ring
  have hR :
      C (W ^ 2) *
          (-C (skewR2 - 2 * PowerSeries.X) *
            (C (PowerSeries.X * skewR2 + PowerSeries.X ^ 3 * skewR2 - 1) -
              C (PowerSeries.X ^ 3) * X)) =
        C ((skewR2 - 2 * PowerSeries.X) * W ^ 2) *
          (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
            C (PowerSeries.X ^ 3) * X) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one]; ring
  rw [hL, hR] at h1
  exact h1

/-- Repaired $z^2$-scaled expansion-ready rational form for `skewF` (line 762):
$z^2 (1 + z^2)(2 - z^2)^2 \bigl(1 - \bigl(\tfrac{r_2}{2-z^2}\bigr)^2 u^2\bigr) F(u) =
(r_2 - 2z) r_2^2 (1 - z r_2 - z^3 r_2 + z^3 u)$. -/
theorem skewF_rational_expansion_scaled_mul :
    C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * (1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewF =
      C ((skewR2 - 2 * PowerSeries.X) * skewR2 ^ 2) *
        (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
          C (PowerSeries.X ^ 3) * X) := by
  have h := congrArg (C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * ·) skewF_rational_expansion_mul
  have hzW :
      (PowerSeries.X : ℚ⟦X⟧) ^ 2 *
          ((skewR2 - 2 * PowerSeries.X) * (PowerSeries.expand 2 two_ne_zero skewS) ^ 2) =
        (skewR2 - 2 * PowerSeries.X) * skewR2 ^ 2 := by
    calc
      (PowerSeries.X : ℚ⟦X⟧) ^ 2 *
          ((skewR2 - 2 * PowerSeries.X) * (PowerSeries.expand 2 two_ne_zero skewS) ^ 2)
          = (skewR2 - 2 * PowerSeries.X) *
              (PowerSeries.X * PowerSeries.expand 2 two_ne_zero skewS) ^ 2 := by ring
      _ = (skewR2 - 2 * PowerSeries.X) * skewR2 ^ 2 := by rw [← skewR2_def]
  rw [← mul_assoc, ← mul_assoc, ← map_mul,
    show (PowerSeries.X : ℚ⟦X⟧) ^ 2 * ((1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) =
      PowerSeries.X ^ 2 * (1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2 by ring,
    mul_assoc, ← mul_assoc (C ((PowerSeries.X : ℚ⟦X⟧) ^ 2)), ← map_mul, hzW] at h
  rw [← mul_assoc] at h
  exact h

/-- Positive-denominator rational form for `skewG` (line 763):
$z^3 (1 + z^2)(1 - r_2 z + z^2 - z u) G(u) =
(r_2 - 2z)(r_2 z^5 - 2z^4 - z^5 u - r_2 z - z^2 + 1)$. -/
theorem skewG_rational_pos :
    C ((PowerSeries.X : ℚ⟦X⟧) ^ 3 * (1 + PowerSeries.X ^ 2)) *
        (C (1 - PowerSeries.X * skewR2 + PowerSeries.X ^ 2) -
          C (PowerSeries.X : ℚ⟦X⟧) * X) * skewG =
      C (skewR2 - 2 * PowerSeries.X) *
        (C (skewR2 * PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 4 -
            skewR2 * PowerSeries.X - PowerSeries.X ^ 2 + 1) -
          C (PowerSeries.X ^ 5) * X) := by
  have h := skewG_rational_alt
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at h ⊢
  linear_combination -h

/-- Repaired expansion-ready rational form for `skewH` without $z$-scaling (line 766, using
$s(z^2)^2 = (r_2/z)^2$):
$(1 + z^2)(2 - z^2)^2 \bigl(1 - \bigl(\tfrac{r_2}{2-z^2}\bigr)^2 u^2\bigr) H(u) =
z (2 r_2 - 3z) s(z^2)^2 (1 - z r_2 - z^3 r_2 + z^3 u)$. -/
theorem skewH_rational_expansion_mul :
    C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewH =
      C ((PowerSeries.X : ℚ⟦X⟧) * (2 * skewR2 - 3 * PowerSeries.X) *
          (PowerSeries.expand 2 two_ne_zero skewS) ^ 2) *
        (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
          C (PowerSeries.X ^ 3) * X) := by
  let W : ℚ⟦X⟧ := PowerSeries.expand 2 two_ne_zero skewS
  have h1 := congrArg (C (W ^ 2) * ·) skewH_rational_alt
  have hL :
      C (W ^ 2) *
          (C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                  PowerSeries.X ^ 3 * skewR2) -
                C (PowerSeries.X ^ 2) * X ^ 2) * skewH) =
        C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
          (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewH := by
    calc
      C (W ^ 2) *
          (C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                  PowerSeries.X ^ 3 * skewR2) -
                C (PowerSeries.X ^ 2) * X ^ 2) * skewH)
          = C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (W ^ 2) *
                (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                    PowerSeries.X ^ 3 * skewR2) -
                  C (PowerSeries.X ^ 2) * X ^ 2)) * skewH := by ring
      _ = C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
            (C ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) ^ 2) *
              (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2)) * skewH := by
          rw [denom_even_factor_eq]
      _ = C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
            (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewH := by
          rw [map_mul]; ring
  have hR :
      C (W ^ 2) *
          (-C ((PowerSeries.X : ℚ⟦X⟧) * (2 * skewR2 - 3 * PowerSeries.X)) *
            (C (PowerSeries.X * skewR2 + PowerSeries.X ^ 3 * skewR2 - 1) -
              C (PowerSeries.X ^ 3) * X)) =
        C ((PowerSeries.X : ℚ⟦X⟧) * (2 * skewR2 - 3 * PowerSeries.X) * W ^ 2) *
          (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
            C (PowerSeries.X ^ 3) * X) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one]; ring
  rw [hL, hR] at h1
  exact h1

/-- Repaired $z$-scaled expansion-ready rational form for `skewH` (line 766):
$z (1 + z^2)(2 - z^2)^2 \bigl(1 - \bigl(\tfrac{r_2}{2-z^2}\bigr)^2 u^2\bigr) H(u) =
(2 r_2 - 3z) r_2^2 (1 - z r_2 - z^3 r_2 + z^3 u)$. -/
theorem skewH_rational_expansion_scaled_mul :
    C ((PowerSeries.X : ℚ⟦X⟧) * (1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewH =
      C ((2 * skewR2 - 3 * PowerSeries.X) * skewR2 ^ 2) *
        (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
          C (PowerSeries.X ^ 3) * X) := by
  have h := congrArg (C (PowerSeries.X : ℚ⟦X⟧) * ·) skewH_rational_expansion_mul
  have hzW :
      (PowerSeries.X : ℚ⟦X⟧) *
          (PowerSeries.X * (2 * skewR2 - 3 * PowerSeries.X) *
            (PowerSeries.expand 2 two_ne_zero skewS) ^ 2) =
        (2 * skewR2 - 3 * PowerSeries.X) * skewR2 ^ 2 := by
    calc
      (PowerSeries.X : ℚ⟦X⟧) *
          (PowerSeries.X * (2 * skewR2 - 3 * PowerSeries.X) *
            (PowerSeries.expand 2 two_ne_zero skewS) ^ 2)
          = (2 * skewR2 - 3 * PowerSeries.X) *
              (PowerSeries.X * PowerSeries.expand 2 two_ne_zero skewS) ^ 2 := by ring
      _ = (2 * skewR2 - 3 * PowerSeries.X) * skewR2 ^ 2 := by rw [← skewR2_def]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, show PowerSeries.X *
      ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) =
      PowerSeries.X * (1 + PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2 by ring,
    mul_assoc, ← mul_assoc (C (PowerSeries.X : ℚ⟦X⟧)), ← map_mul, hzW] at h
  rw [← mul_assoc] at h
  exact h

/-- Repaired expansion-ready rational form for `skewK` (line 768):
$(1 + z^2)(2 - z^2)^2 \bigl(1 - \bigl(\tfrac{r_2}{2-z^2}\bigr)^2 u^2\bigr) K(u) =
(2 r_2 - 3z) z^2 r_2^2 (u + 2z)$. -/
theorem skewK_rational_expansion_mul :
    C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewK =
      C ((2 * skewR2 - 3 * PowerSeries.X) * PowerSeries.X ^ 2 * skewR2 ^ 2) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  let W : ℚ⟦X⟧ := PowerSeries.expand 2 two_ne_zero skewS
  have h1 := congrArg (C (W ^ 2) * ·) skewK_rational_alt
  have hL :
      C (W ^ 2) *
          (C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                  PowerSeries.X ^ 3 * skewR2) -
                C (PowerSeries.X ^ 2) * X ^ 2) * skewK) =
        C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
          (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewK := by
    calc
      C (W ^ 2) *
          (C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                  PowerSeries.X ^ 3 * skewR2) -
                C (PowerSeries.X ^ 2) * X ^ 2) * skewK)
          = C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
              (C (W ^ 2) *
                (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 -
                    PowerSeries.X ^ 3 * skewR2) -
                  C (PowerSeries.X ^ 2) * X ^ 2)) * skewK := by ring
      _ = C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
            (C ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) ^ 2) *
              (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2)) * skewK := by
          rw [denom_even_factor_eq]
      _ = C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
            (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * skewK := by
          rw [map_mul]; ring
  have hR :
      C (W ^ 2) * (C ((-3 * PowerSeries.X + 2 * skewR2) * PowerSeries.X ^ 4) *
          (X + 2 * C (PowerSeries.X : ℚ⟦X⟧))) =
        C ((2 * skewR2 - 3 * PowerSeries.X) * PowerSeries.X ^ 2 * skewR2 ^ 2) *
          (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
    rw [← mul_assoc, ← map_mul, skewK_rhs_W_sq]
  rw [hL, hR] at h1
  exact h1

private lemma eq_evenGeomSeriesU_of_scaled {num : ℚ⟦X⟧} {F N : ℚ⟦X⟧⟦X⟧}
    (h : C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) *
        (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * F = C num * N) :
    F = C (num * ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹ * ((2 - PowerSeries.X ^ 2)⁻¹) ^ 2)) *
      N * evenGeomSeriesU ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) := by
  let invD : ℚ⟦X⟧ := (1 + PowerSeries.X ^ 2)⁻¹ * ((2 - PowerSeries.X ^ 2)⁻¹) ^ 2
  have hinv :
      C invD * C ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) = 1 := by
    rw [← map_mul]
    have hm : invD * ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2) = 1 := by
      calc
        invD * ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2) ^ 2)
            = ((1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 2)⁻¹) *
                ((2 - PowerSeries.X ^ 2) * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2 := by
              dsimp [invD]; ring
        _ = 1 := by rw [one_add_X_sq_mul_inv, two_sub_X_sq_mul_inv, one_pow, mul_one]
    rw [hm, map_one]
  have h2 :
      (1 - C ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) * X ^ 2) * F =
        C (num * invD) * N := by
    have hm := congrArg (C invD * ·) h
    rw [← mul_assoc, ← mul_assoc, hinv, one_mul, ← mul_assoc, ← map_mul, mul_comm invD num] at hm
    exact hm
  rw [eq_evenGeomSeriesU_mul_of_mul_eq h2]
  ring

/-- Even/odd geometric series expansion for `skewE` (line 760 repaired). -/
theorem skewE_expansion :
    skewE =
      C ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X * skewR2 ^ 2 *
          ((1 + PowerSeries.X ^ 2)⁻¹ * ((2 - PowerSeries.X ^ 2)⁻¹) ^ 2)) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) *
        evenGeomSeriesU ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) :=
  eq_evenGeomSeriesU_of_scaled skewE_rational_expansion_mul

/-- Even/odd geometric series expansion for `skewF` (line 762 repaired). -/
theorem skewF_expansion :
    skewF =
      C ((skewR2 - 2 * PowerSeries.X) * (PowerSeries.expand 2 two_ne_zero skewS) ^ 2 *
          ((1 + PowerSeries.X ^ 2)⁻¹ * ((2 - PowerSeries.X ^ 2)⁻¹) ^ 2)) *
        (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
          C (PowerSeries.X ^ 3) * X) *
        evenGeomSeriesU ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) :=
  eq_evenGeomSeriesU_of_scaled skewF_rational_expansion_mul

/-- Even/odd geometric series expansion for `skewH` (line 766 repaired). -/
theorem skewH_expansion :
    skewH =
      C ((PowerSeries.X : ℚ⟦X⟧) * (2 * skewR2 - 3 * PowerSeries.X) *
          (PowerSeries.expand 2 two_ne_zero skewS) ^ 2 *
          ((1 + PowerSeries.X ^ 2)⁻¹ * ((2 - PowerSeries.X ^ 2)⁻¹) ^ 2)) *
        (C (1 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) +
          C (PowerSeries.X ^ 3) * X) *
        evenGeomSeriesU ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) :=
  eq_evenGeomSeriesU_of_scaled skewH_rational_expansion_mul

/-- Even/odd geometric series expansion for `skewK` (line 768 repaired). -/
theorem skewK_expansion :
    skewK =
      C ((2 * skewR2 - 3 * PowerSeries.X) * PowerSeries.X ^ 2 * skewR2 ^ 2 *
          ((1 + PowerSeries.X ^ 2)⁻¹ * ((2 - PowerSeries.X ^ 2)⁻¹) ^ 2)) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) *
        evenGeomSeriesU ((skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) ^ 2) :=
  eq_evenGeomSeriesU_of_scaled skewK_rational_expansion_mul

end ExpansionForms

section SkewGDecomposition

private lemma skewG_decomp_num_rel :
    C ((PowerSeries.X : ℚ⟦X⟧) ^ 3) *
        (C (1 + PowerSeries.X ^ 2) *
            (C (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2) - C (PowerSeries.X : ℚ⟦X⟧) * X) +
          C (PowerSeries.X * (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2)) * X) =
      C (skewR2 - 2 * PowerSeries.X) *
        (C (skewR2 * PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 4 -
            skewR2 * PowerSeries.X - PowerSeries.X ^ 2 + 1) -
          C (PowerSeries.X ^ 5) * X) := by
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) skewR2_quadratic
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] at hC
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  linear_combination (1 - C (PowerSeries.X : ℚ⟦X⟧) ^ 4) * hC

/-- Decomposition of $G(u)$ isolating the constant term `1` (line 773):
$(1 + z^2)(1 + z^2 - z r_2 - z u) G(u) =
(1 + z^2)(1 + z^2 - z r_2 - z u) + z u (1 + 3 z^2 - z r_2)$. -/
theorem skewG_decomp_mul :
    C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2) - C (PowerSeries.X : ℚ⟦X⟧) * X) *
        skewG =
      C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
          (C (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2) - C (PowerSeries.X : ℚ⟦X⟧) * X) +
        C ((PowerSeries.X : ℚ⟦X⟧) * (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2)) * X := by
  have hz3 : (C ((PowerSeries.X : ℚ⟦X⟧) ^ 3) : ℚ⟦X⟧⟦X⟧) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.constantCoeff (R := ℚ⟦X⟧)) h0
    rw [constantCoeff_C, constantCoeff_zero] at h1
    exact (pow_ne_zero 3 X_ne_zero) h1
  refine mul_cancel_of_ne_zero hz3 ?_
  calc
    C ((PowerSeries.X : ℚ⟦X⟧) ^ 3) *
        (C (1 + PowerSeries.X ^ 2) *
            (C (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2) - C (PowerSeries.X : ℚ⟦X⟧) * X) *
            skewG)
        = C ((PowerSeries.X : ℚ⟦X⟧) ^ 3 * (1 + PowerSeries.X ^ 2)) *
            (C (1 - PowerSeries.X * skewR2 + PowerSeries.X ^ 2) -
              C (PowerSeries.X : ℚ⟦X⟧) * X) * skewG := by
          simp only [map_mul, map_add, map_sub, map_pow, map_one]; ring
    _ = C (skewR2 - 2 * PowerSeries.X) *
          (C (skewR2 * PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 4 -
              skewR2 * PowerSeries.X - PowerSeries.X ^ 2 + 1) -
            C (PowerSeries.X ^ 5) * X) := skewG_rational_pos
    _ = C ((PowerSeries.X : ℚ⟦X⟧) ^ 3) *
          (C (1 + PowerSeries.X ^ 2) *
              (C (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2) -
                C (PowerSeries.X : ℚ⟦X⟧) * X) +
            C (PowerSeries.X * (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2)) * X) := by
          rw [← skewG_decomp_num_rel]

private lemma skewA_neg_mul_skewR2 :
    (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2 - PowerSeries.X * skewR2) * skewR2 =
      PowerSeries.X * (2 - PowerSeries.X ^ 2) := by
  linear_combination -skewR2_quadratic

/-- Geometric-denominator rational form for $G(u)$ (line 774, cleared denominator):
$(2 - z^2)(1 + z^2) \bigl(1 - \tfrac{r_2}{2-z^2} u\bigr) G(u) =
(2 - z^2)(1 + z^2)\bigl(1 - \tfrac{r_2}{2-z^2} u\bigr) +
r_2 (1 + 3z^2 - z r_2) u$. -/
theorem skewG_decomp_scaled :
    C ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 2)) *
        (1 - C (skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) * X) * skewG =
      C ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 2)) *
          (1 - C (skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) * X) +
        C (skewR2 * (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2)) * X := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have h1 := congrArg (C skewR2 * ·) skewG_decomp_mul
  have hden :
      C skewR2 *
          (C (1 + z ^ 2) * (C (1 + z ^ 2 - z * skewR2) - C z * X)) =
        C z *
          (C ((2 - z ^ 2) * (1 + z ^ 2)) *
            (1 - C (skewR2 * (2 - z ^ 2)⁻¹) * X)) := by
    have hr := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) skewA_neg_mul_skewR2
    have hinv : C (2 - z ^ 2) * C ((2 - z ^ 2)⁻¹) = 1 := by
      rw [← map_mul, two_sub_X_sq_mul_inv, map_one]
    have hm1 : C (z * (2 - z ^ 2)) = C z * C (2 - z ^ 2) := map_mul C z (2 - z ^ 2)
    calc
      C skewR2 * (C (1 + z ^ 2) * (C (1 + z ^ 2 - z * skewR2) - C z * X))
          = C (1 + z ^ 2) *
              (C ((1 + z ^ 2 - z * skewR2) * skewR2) - C z * C skewR2 * X) := by
            simp only [map_mul, map_sub]; ring
      _ = C (1 + z ^ 2) * (C (z * (2 - z ^ 2)) - C z * C skewR2 * X) := by rw [hr]
      _ = C z * (C (2 - z ^ 2) * C (1 + z ^ 2) -
            (C (2 - z ^ 2) * C ((2 - z ^ 2)⁻¹)) * C (1 + z ^ 2) * C skewR2 * X) := by
          rw [hm1, hinv]; ring
      _ = C z * (C ((2 - z ^ 2) * (1 + z ^ 2)) *
            (1 - C (skewR2 * (2 - z ^ 2)⁻¹) * X)) := by
          simp only [map_mul, mul_sub, mul_one]; ring
  have hL :
      C skewR2 *
          (C (1 + z ^ 2) * (C (1 + z ^ 2 - z * skewR2) - C z * X) * skewG) =
        C z * (C ((2 - z ^ 2) * (1 + z ^ 2)) *
          (1 - C (skewR2 * (2 - z ^ 2)⁻¹) * X) * skewG) := by
    calc
      C skewR2 *
          (C (1 + z ^ 2) * (C (1 + z ^ 2 - z * skewR2) - C z * X) * skewG)
          = (C skewR2 * (C (1 + z ^ 2) * (C (1 + z ^ 2 - z * skewR2) - C z * X))) *
              skewG := by ring
      _ = C z * (C ((2 - z ^ 2) * (1 + z ^ 2)) *
            (1 - C (skewR2 * (2 - z ^ 2)⁻¹) * X) * skewG) := by rw [hden]; ring
  have hR :
      C skewR2 *
          (C (1 + z ^ 2) * (C (1 + z ^ 2 - z * skewR2) - C z * X) +
            C (z * (1 + 3 * z ^ 2 - z * skewR2)) * X) =
        C z * (C ((2 - z ^ 2) * (1 + z ^ 2)) *
            (1 - C (skewR2 * (2 - z ^ 2)⁻¹) * X) +
          C (skewR2 * (1 + 3 * z ^ 2 - z * skewR2)) * X) := by
    rw [mul_add, hden]; simp only [map_mul]; ring
  rw [hL, hR] at h1
  have hCz : (C z : ℚ⟦X⟧⟦X⟧) ≠ 0 := by
    intro h0
    have hconst := congrArg (PowerSeries.constantCoeff (R := ℚ⟦X⟧)) h0
    rw [constantCoeff_C, constantCoeff_zero] at hconst
    exact X_ne_zero hconst
  exact mul_cancel_of_ne_zero hCz h1

/-- Inverted-denominator form for `skewG` (line 774):
$(1 - \tfrac{r_2}{2-z^2} u) G(u) = (1 - \tfrac{r_2}{2-z^2} u) +
\tfrac{r_2}{2-z^2} \tfrac{1 + 3z^2 - z r_2}{1 + z^2} u$. -/
theorem skewG_decomp_inv :
    (1 - C (skewR2 * (2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹) * X) * skewG =
      (1 - C (skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) * X) +
        C (skewR2 * (2 - PowerSeries.X ^ 2)⁻¹ *
          (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2) *
          (1 + PowerSeries.X ^ 2)⁻¹) * X := by
  let invD : ℚ⟦X⟧ := (2 - PowerSeries.X ^ 2)⁻¹ * (1 + PowerSeries.X ^ 2)⁻¹
  have hinv : C invD * C ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 2)) = 1 := by
    rw [← map_mul]
    have hm : invD * ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 2)) = 1 := by
      calc
        invD * ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 + PowerSeries.X ^ 2))
            = ((2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (2 - PowerSeries.X ^ 2)⁻¹) *
                ((1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2)⁻¹) := by
              dsimp [invD]; ring
        _ = 1 := by rw [two_sub_X_sq_mul_inv, one_add_X_sq_mul_inv, mul_one]
    rw [hm, map_one]
  have h := congrArg (C invD * ·) skewG_decomp_scaled
  rw [← mul_assoc, ← mul_assoc, hinv, one_mul, mul_add, ← mul_assoc, hinv, one_mul,
    ← mul_assoc (C invD), ← map_mul] at h
  have hnum :
      invD * (skewR2 * (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2)) =
        skewR2 * (2 - PowerSeries.X ^ 2)⁻¹ *
          (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2) * (1 + PowerSeries.X ^ 2)⁻¹ := by
    dsimp [invD]; ring
  rwa [hnum] at h

/-- Geometric expansion of $G(u)$ (line 775):
$G(u) = 1 + \sum_{k \ge 1} \bigl(\tfrac{r_2}{2 - z^2}\bigr)^k
\tfrac{1 + 3z^2 - z r_2}{1 + z^2} u^k$. -/
theorem skewG_expansion :
    skewG =
      1 + C (skewR2 * (2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹ *
          (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2) *
          (1 + PowerSeries.X ^ 2)⁻¹) *
        X * geomSeriesU (skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) := by
  rw [eq_geomSeriesU_mul_of_mul_eq skewG_decomp_inv, mul_add]
  have h1 : geomSeriesU (skewR2 * (2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹) *
      (1 - C (skewR2 * (2 - PowerSeries.X ^ 2)⁻¹) * X) = 1 :=
    geomSeriesU_mul_one_sub_C_mul_X _
  rw [h1]; ring

/-- Closed-form formula for $g_k(z)$ ($k \ge 1$, line 775):
$g_k(z) = \bigl(\tfrac{r_2}{2 - z^2}\bigr)^k \tfrac{1 + 3z^2 - z r_2}{1 + z^2}$. -/
theorem skewGSeq_eq {k : ℕ} (hk : 1 ≤ k) :
    skewGSeq k =
      (skewR2 * (2 - (PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹) ^ k *
        (1 + 3 * PowerSeries.X ^ 2 - PowerSeries.X * skewR2) * (1 + PowerSeries.X ^ 2)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hc := congrArg (coeff (m + 1)) skewG_expansion
  have hone : coeff (m + 1) (1 : ℚ⟦X⟧⟦X⟧) = 0 := by simp
  rw [coeff_skewG, map_add, hone, zero_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
    coeff_geomSeriesU] at hc
  rw [hc, pow_add, pow_one]
  ring

end SkewGDecomposition

section TotalPrefixGF

private lemma coeff_lt_two_X_sq {m : ℕ} (hm : m < 2) :
    coeff m ((PowerSeries.X : ℚ⟦X⟧) ^ 2) = 0 := by
  rcases m with _ | _ | m
  · simp
  · simp [coeff_X_pow]
  · omega

private lemma one_add_sq_mul_sub_F_rel :
    (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) -
        PowerSeries.X ^ 2 =
      (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2 - PowerSeries.X) *
        (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2 + PowerSeries.X) := by
  linear_combination -PowerSeries.X * skewR2_quadratic

private lemma sum_efhk_at_one :
    (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2 - PowerSeries.X) *
        (evalTri 1 skewE + evalTri 1 skewF + evalTri 1 skewH + evalTri 1 skewK) =
      PowerSeries.X ^ 2 - 4 * PowerSeries.X ^ 3 - 5 * PowerSeries.X ^ 4 +
        (2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3) * skewR2 := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let D1 : ℚ⟦X⟧ := 1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2
  let Fm : ℚ⟦X⟧ := 1 + z ^ 2 - z * skewR2 - z
  let Fp : ℚ⟦X⟧ := 1 + z ^ 2 - z * skewR2 + z
  have htri_den : IsTriangular
      (C (1 + z ^ 2) * (C D1 - C (z ^ 2) * X ^ 2) : ℚ⟦X⟧⟦X⟧) :=
    (isTriangular_C (1 + z ^ 2)).mul
      ((isTriangular_C D1).sub (isTriangular_C_mul_X_pow fun m hm ↦ coeff_lt_two_X_sq hm))
  have hz2 : ∀ m < 2, coeff m (z ^ 2) = 0 := fun m hm ↦ coeff_lt_two_X_sq hm
  have hE1 : (1 + z ^ 2) * (D1 - z ^ 2) * evalTri 1 skewE =
      (skewR2 - 2 * z) * z ^ 3 * (1 + 2 * z) := by
    have h := skewE_rational_alt
    rw [show C ((skewR2 - 2 * z) * z ^ 3) * (X + 2 * C z) =
        C ((skewR2 - 2 * z) * z ^ 3) * X + C ((skewR2 - 2 * z) * z ^ 3 * (2 * z)) by
      simp only [map_mul, map_ofNat]; ring] at h
    have h1 := congrArg (evalTri 1) h
    rw [evalTri_mul 1 htri_den isTriangular_skewE, evalTri_mul 1 (isTriangular_C _)
        ((isTriangular_C D1).sub (isTriangular_C_mul_X_pow hz2)),
      evalTri_C, evalTri_sub, evalTri_C, evalTri_C_mul_X_pow 1 hz2, one_pow, mul_one,
      evalTri_add, evalTri_C_mul_X 1 (by simp [z]), mul_one, evalTri_C] at h1
    dsimp [D1, z] at h1 ⊢
    linear_combination h1
  have hK1 : (1 + z ^ 2) * (D1 - z ^ 2) * evalTri 1 skewK =
      (-3 * z + 2 * skewR2) * z ^ 4 * (1 + 2 * z) := by
    have h := skewK_rational_alt
    rw [show C ((-3 * z + 2 * skewR2) * z ^ 4) * (X + 2 * C z) =
        C ((-3 * z + 2 * skewR2) * z ^ 4) * X + C ((-3 * z + 2 * skewR2) * z ^ 4 * (2 * z)) by
      simp only [map_mul, map_ofNat]; ring] at h
    have h1 := congrArg (evalTri 1) h
    rw [evalTri_mul 1 htri_den isTriangular_skewK, evalTri_mul 1 (isTriangular_C _)
        ((isTriangular_C D1).sub (isTriangular_C_mul_X_pow hz2)),
      evalTri_C, evalTri_sub, evalTri_C, evalTri_C_mul_X_pow 1 hz2, one_pow, mul_one,
      evalTri_add, evalTri_C_mul_X 1 (by simp [z]), mul_one, evalTri_C] at h1
    dsimp [D1, z] at h1 ⊢
    linear_combination h1
  have htri_mid : IsTriangular (C (z * skewR2 + z ^ 3 * skewR2 - 1) - C (z ^ 3) * X : ℚ⟦X⟧⟦X⟧) :=
    (isTriangular_C _).sub (isTriangular_C_mul_X (by simp [z]))
  have hF1 : (1 + z ^ 2) * (D1 - z ^ 2) * evalTri 1 skewF =
      -(skewR2 - 2 * z) * (z * skewR2 + z ^ 3 * skewR2 - z ^ 3 - 1) := by
    have h := congrArg (evalTri 1) skewF_rational_alt
    rw [evalTri_mul 1 htri_den isTriangular_skewF, evalTri_mul 1 (isTriangular_C _)
        ((isTriangular_C D1).sub (isTriangular_C_mul_X_pow fun m hm ↦ coeff_lt_two_X_sq hm)),
      evalTri_C, evalTri_sub, evalTri_C, evalTri_C_mul_X_pow 1 fun m hm ↦ coeff_lt_two_X_sq hm,
      one_pow, mul_one, neg_mul, evalTri_neg, evalTri_C_mul 1 _ htri_mid, evalTri_sub, evalTri_C,
      evalTri_C_mul_X 1 (by simp [z]), mul_one] at h
    rw [show D1 = 1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2 from rfl]
    linear_combination h
  have hH1 : (1 + z ^ 2) * (D1 - z ^ 2) * evalTri 1 skewH =
      -(z * (2 * skewR2 - 3 * z)) * (z * skewR2 + z ^ 3 * skewR2 - z ^ 3 - 1) := by
    have h := congrArg (evalTri 1) skewH_rational_alt
    rw [evalTri_mul 1 htri_den isTriangular_skewH, evalTri_mul 1 (isTriangular_C _)
        ((isTriangular_C D1).sub (isTriangular_C_mul_X_pow fun m hm ↦ coeff_lt_two_X_sq hm)),
      evalTri_C, evalTri_sub, evalTri_C, evalTri_C_mul_X_pow 1 fun m hm ↦ coeff_lt_two_X_sq hm,
      one_pow, mul_one, neg_mul, evalTri_neg, evalTri_C_mul 1 _ htri_mid, evalTri_sub, evalTri_C,
      evalTri_C_mul_X 1 (by simp [z]), mul_one] at h
    rw [show D1 = 1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2 from rfl]
    linear_combination h
  have hFp_ne : Fp ≠ 0 := ne_zero_of_const_ne_zero (by simp [Fp, z])
  have hD_fact : D1 - z ^ 2 = Fm * Fp := one_add_sq_mul_sub_F_rel
  refine mul_left_cancel₀ hFp_ne ?_
  calc
    Fp * ((1 + z ^ 2) * Fm *
        (evalTri 1 skewE + evalTri 1 skewF + evalTri 1 skewH + evalTri 1 skewK))
        = (1 + z ^ 2) * (D1 - z ^ 2) * evalTri 1 skewE +
            (1 + z ^ 2) * (D1 - z ^ 2) * evalTri 1 skewF +
            (1 + z ^ 2) * (D1 - z ^ 2) * evalTri 1 skewH +
            (1 + z ^ 2) * (D1 - z ^ 2) * evalTri 1 skewK := by
          rw [hD_fact]; ring
    _ = Fp * (z ^ 2 - 4 * z ^ 3 - 5 * z ^ 4 + (2 * z ^ 2 + 3 * z ^ 3) * skewR2) := by
          rw [hE1, hF1, hH1, hK1]
          dsimp [Fp, z]
          linear_combination (-1 - 2 * z + z ^ 2 + z ^ 3) * skewR2_quadratic

private lemma sum_all_at_one :
    (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (1 + PowerSeries.X ^ 2 - PowerSeries.X * skewR2 - PowerSeries.X) * skewPrefixGF =
      (1 + 3 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 - 4 * PowerSeries.X ^ 4) +
        (-PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * skewR2 := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let Fm : ℚ⟦X⟧ := 1 + z ^ 2 - z * skewR2 - z
  have htri_G : IsTriangular (C (1 + z ^ 2 - z * skewR2) - C z * X : ℚ⟦X⟧⟦X⟧) :=
    (isTriangular_C _).sub (isTriangular_C_mul_X (by simp [z]))
  have hG1 : (1 + z ^ 2) * Fm * evalTri 1 skewG =
      (1 + z ^ 2) * Fm + z * (1 + 3 * z ^ 2 - z * skewR2) := by
    have h := congrArg (evalTri 1) skewG_decomp_mul
    rw [evalTri_mul 1 ((isTriangular_C _).mul htri_G) isTriangular_skewG,
      evalTri_mul 1 (isTriangular_C _) htri_G, evalTri_C, evalTri_sub, evalTri_C,
      evalTri_C_mul_X 1 (by simp [z]), mul_one, evalTri_add,
      evalTri_mul 1 (isTriangular_C _) htri_G, evalTri_C, evalTri_sub, evalTri_C,
      evalTri_C_mul_X 1 (by simp [z]), mul_one, evalTri_C_mul_X 1 (by simp), mul_one] at h
    simpa [Fm, z, sub_eq_add_neg, add_assoc] using h
  rw [← evalTri_one_skewSum]
  have h4 := sum_efhk_at_one
  change (1 + z ^ 2) * Fm *
      (evalTri 1 skewE + evalTri 1 skewF + evalTri 1 skewH + evalTri 1 skewK) =
    z ^ 2 - 4 * z ^ 3 - 5 * z ^ 4 + (2 * z ^ 2 + 3 * z ^ 3) * skewR2 at h4
  calc
    (1 + z ^ 2) * Fm *
        (evalTri 1 skewE + evalTri 1 skewF + evalTri 1 skewG + evalTri 1 skewH + evalTri 1 skewK)
        = (1 + z ^ 2) * Fm *
            (evalTri 1 skewE + evalTri 1 skewF + evalTri 1 skewH + evalTri 1 skewK) +
          (1 + z ^ 2) * Fm * evalTri 1 skewG := by ring
    _ = (z ^ 2 - 4 * z ^ 3 - 5 * z ^ 4 + (2 * z ^ 2 + 3 * z ^ 3) * skewR2) +
          ((1 + z ^ 2) * Fm + z * (1 + 3 * z ^ 2 - z * skewR2)) := by rw [h4, hG1]
    _ = (1 + 3 * z ^ 2 - 2 * z ^ 3 - 4 * z ^ 4) + (-z + z ^ 2 + 2 * z ^ 3) * skewR2 := by
          dsimp [Fm]; ring

private lemma one_add_sq_mul_skewPrefixGF_mul :
    (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) *
        skewPrefixGF =
      (2 * PowerSeries.X ^ 4 + 7 * PowerSeries.X ^ 3 + 4 * PowerSeries.X ^ 2 -
          PowerSeries.X + 1) -
        (2 * PowerSeries.X ^ 2 + 5 * PowerSeries.X + 2) * PowerSeries.X * skewR2 := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hneg : -(1 - z) ≠ 0 := by
    intro h0
    have h1 := congrArg constantCoeff h0
    simp [z] at h1
  have hFmr : (1 + z ^ 2 - z * skewR2 - z) * (skewR2 - 1) =
      -(1 - z) * (1 - 2 * z - z ^ 2) := by
    linear_combination -skewR2_quadratic
  have hr := congrArg ((skewR2 - 1) * ·) sum_all_at_one
  refine mul_left_cancel₀ hneg ?_
  calc
    -(1 - z) * ((1 + z ^ 2) * (1 - 2 * z - z ^ 2) * skewPrefixGF)
        = (1 + z ^ 2) * (-(1 - z) * (1 - 2 * z - z ^ 2)) * skewPrefixGF := by ring
    _ = (1 + z ^ 2) * ((1 + z ^ 2 - z * skewR2 - z) * (skewR2 - 1)) * skewPrefixGF := by
        rw [hFmr]
    _ = (skewR2 - 1) *
          ((1 + z ^ 2) * (1 + z ^ 2 - z * skewR2 - z) * skewPrefixGF) := by ring
    _ = (skewR2 - 1) * ((1 + 3 * z ^ 2 - 2 * z ^ 3 - 4 * z ^ 4) +
          (-z + z ^ 2 + 2 * z ^ 3) * skewR2) := by rw [sum_all_at_one]
    _ = -(1 - z) * ((2 * z ^ 4 + 7 * z ^ 3 + 4 * z ^ 2 - z + 1) -
          (2 * z ^ 2 + 5 * z + 2) * z * skewR2) := by
        dsimp [z]; linear_combination (-1 + z + 2 * z ^ 2) * skewR2_quadratic

/-- Polynomial-denominator square-root identity for the total prefix generating function of
skew Stanley--Dyck paths (line 781):
$2(1 + z^2)(1 - 2z - z^2)(E(1) + F(1) + G(1) + H(1) + K(1)) =
z(2z^3 + 9z^2 + 4z - 7) + (z + 2)(2z + 1)\sqrt{1 - 6z^2 + 5z^4}$. -/
theorem two_mul_skewPrefixGF_mul_eq :
    2 * (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) *
        skewPrefixGF =
      PowerSeries.X * (2 * PowerSeries.X ^ 3 + 9 * PowerSeries.X ^ 2 + 4 * PowerSeries.X - 7) +
        (PowerSeries.X + 2) * (2 * PowerSeries.X + 1) *
          posSqrt (1 - 6 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4) := by
  have h1 := congrArg (2 * ·) one_add_sq_mul_skewPrefixGF_mul
  have hsq : posSqrt (1 - 6 * (PowerSeries.X : ℚ⟦X⟧) ^ 2 + 5 * PowerSeries.X ^ 4) =
      1 + PowerSeries.X ^ 2 - 2 * PowerSeries.X * skewR2 := by
    linear_combination two_mul_X_mul_skewR2
  rw [hsq]
  linear_combination h1

/-- Explicit closed form for the total skew Stanley--Dyck prefix generating function (line 781):
$E(1) + F(1) + G(1) + H(1) + K(1) =
\frac{z(2z^3 + 9z^2 + 4z - 7) + (z + 2)(2z + 1)\sqrt{1 - 6z^2 + 5z^4}}{2(1 + z^2)(1 - 2z - z^2)}$.
-/
theorem skewPrefixGF_eq :
    skewPrefixGF =
      (PowerSeries.X * (2 * PowerSeries.X ^ 3 + 9 * PowerSeries.X ^ 2 + 4 * PowerSeries.X - 7) +
          (PowerSeries.X + 2) * (2 * PowerSeries.X + 1) *
            posSqrt (1 - 6 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4)) *
        (C (2⁻¹ : ℚ) * (1 + PowerSeries.X ^ 2)⁻¹ *
          (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)⁻¹) := by
  have h2C : (2 : ℚ⟦X⟧) * C (2⁻¹ : ℚ) = 1 := by
    rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hden2 : (1 - 2 * (PowerSeries.X : ℚ⟦X⟧) - PowerSeries.X ^ 2) *
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hcancel :
      (2 * (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)) *
        (C (2⁻¹ : ℚ) * (1 + PowerSeries.X ^ 2)⁻¹ *
          (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)⁻¹) = 1 := by
    calc
      (2 * (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)) *
          (C (2⁻¹ : ℚ) * (1 + PowerSeries.X ^ 2)⁻¹ *
            (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)⁻¹)
          = (2 * C (2⁻¹ : ℚ)) * ((1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2)⁻¹) *
              ((1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) *
                (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)⁻¹) := by ring
      _ = 1 := by rw [h2C, one_add_X_sq_mul_inv, hden2, mul_one, mul_one]
  have h := congrArg ((C (2⁻¹ : ℚ) * (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2)⁻¹ *
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)⁻¹) * ·) two_mul_skewPrefixGF_mul_eq
  rw [← mul_assoc, mul_comm _ (2 * _ * _), hcancel, one_mul, mul_comm] at h
  exact h

end TotalPrefixGF

section WeightedTrinomialsAndCoefficients

/-- The weighted trinomial coefficient $\binom{n; 1, 3, 1}{k} = [t^k](1 + 3t + t^2)^n$. -/
noncomputable def weightedTrinomial (n k : ℕ) : ℕ :=
  ((1 + 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff k

/-- Definitional expansion of `weightedTrinomial`. -/
theorem weightedTrinomial_def (n k : ℕ) :
    weightedTrinomial n k =
      ((1 + 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff k := rfl

@[simp, grind =] theorem weightedTrinomial_zero_left (k : ℕ) :
    weightedTrinomial 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0 <;> simp [weightedTrinomial_def, hk, Polynomial.coeff_one]

@[simp, grind =] theorem weightedTrinomial_zero_right (n : ℕ) : weightedTrinomial n 0 = 1 := by
  simp [weightedTrinomial_def, Polynomial.coeff_zero_eq_eval_zero]

/-- In any commutative semiring `R`, the coefficient of $X^k$ in $(1 + 3X + X^2)^n$ in `R⟦X⟧`
equals the cast of `weightedTrinomial n k`. -/
theorem coeff_weightedTrinomial {R : Type*} [CommSemiring R] (n k : ℕ) :
    coeff k ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) ^ n) =
      (weightedTrinomial n k : R) := by
  have hpoly :
      ((((1 + 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n :
          Polynomial ℕ).map (Nat.castRingHom R) : Polynomial R) : R⟦X⟧) =
        (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) ^ n := by
    rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X,
      ← map_ofNat (Polynomial.C : R →+* Polynomial R) 3,
      Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, map_ofNat, Polynomial.coe_pow, Polynomial.coe_X]
  rw [← hpoly, Polynomial.coeff_coe, Polynomial.coeff_map, Nat.coe_castRingHom,
    weightedTrinomial_def]

/-- Characterization $s(Z) = 2 + T_{1 + 3Z + Z^2}(Z)$ (lines 790--792). -/
theorem skewS_eq_two_add_X_mul :
    skewS = 2 + lagrangeSeries (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) (by simp) :=
  rfl

/-- Square-root formula for $s(Z)$ (line 790):
$2 Z s(Z) = 1 + Z - \sqrt{1 - 6Z + 5Z^2}$. -/
theorem two_mul_X_sq_mul_skewS :
    2 * PowerSeries.X * skewS =
      1 + PowerSeries.X - posSqrt (1 - 6 * PowerSeries.X + 5 * PowerSeries.X ^ 2) := by
  let S : ℚ⟦X⟧ := 1 + PowerSeries.X - 2 * PowerSeries.X * skewS
  have hS0 : constantCoeff S = 1 := by simp [S]
  have hS2 : S ^ 2 = 1 - 6 * PowerSeries.X + 5 * PowerSeries.X ^ 2 := by
    dsimp [S]; linear_combination 4 * PowerSeries.X * skewS_quadratic
  have hS := eq_posSqrt_of_sq_eq hS0 hS2
  dsimp [S] at hS
  linear_combination -hS

private lemma coeff_subst_skewV_pow (ℓ n : ℕ) (hn : 1 ≤ n) :
    coeff n (skewS ^ ℓ) =
      coeff n ((1 - PowerSeries.X ^ 2) *
        (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) ^ (n - 1) * (2 + PowerSeries.X) ^ ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  let φ : ℚ⟦X⟧ := 1 + 3 * PowerSeries.X + PowerSeries.X ^ 2
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  have hV : HasSubst skewV := hasSubst_lagrangeSeries φ hφ
  let g : ℚ⟦X⟧ := (2 + PowerSeries.X) ^ ℓ
  have hsub : g.subst skewV = skewS ^ ℓ := by
    rw [← coe_substAlgHom hV]
    simp only [g, map_pow, map_add, map_ofNat, coe_substAlgHom, subst_X hV, skewS_def]
  have hLB := coeff_succ_subst_lagrangeSeries φ g hφ m
  rw [← skewV_def, hsub, Algebra.algebraMap_self, RingHom.id_apply] at hLB
  have hφ_deriv : d⁄dX φ = 3 + 2 * PowerSeries.X := by
    dsimp [φ]
    rw [map_add, map_add, derivative_one, zero_add,
      ← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 3, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_X, derivative_C, mul_one, mul_zero, add_zero,
      derivative_pow, derivative_X, mul_one, map_ofNat]
    push_cast; ring
  have hprod_deriv : d⁄dX (g * φ ^ (m + 1)) =
      d⁄dX g * φ ^ (m + 1) + C ((m + 1 : ℚ)) * g * φ ^ m * d⁄dX φ := by
    rw [Derivation.leibniz, derivative_pow, Nat.add_sub_cancel]
    simp only [smul_eq_mul, map_natCast, map_add, map_one]
    push_cast; ring
  have hcoeff_deriv : coeff m (d⁄dX (g * φ ^ (m + 1))) =
      (m + 1 : ℚ) * coeff (m + 1) (g * φ ^ (m + 1)) := by
    rw [coeff_derivative]; ring
  have hm_ne : (m + 1 : ℚ) ≠ 0 := by positivity
  have hmain : (m + 1 : ℚ) * coeff (m + 1) (skewS ^ ℓ) =
      coeff m (d⁄dX g * φ ^ (m + 1)) := by
    rw [hLB, one_div, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  have hderiv_extract := congrArg (coeff m) hprod_deriv
  rw [hcoeff_deriv, map_add, ← hmain] at hderiv_extract
  have hcancel : (m + 1 : ℚ) * coeff (m + 1) (skewS ^ ℓ) =
      (m + 1 : ℚ) * (coeff (m + 1) (g * φ ^ (m + 1)) - coeff m (g * φ ^ m * d⁄dX φ)) := by
    have hcm : coeff m (C (m + 1 : ℚ) * g * φ ^ m * d⁄dX φ) =
        (m + 1 : ℚ) * coeff m (g * φ ^ m * d⁄dX φ) := by
      rw [mul_assoc (C (m + 1 : ℚ)), mul_assoc (C (m + 1 : ℚ)), coeff_C_mul]
    rw [hcm] at hderiv_extract
    linear_combination -hderiv_extract
  have hstep := mul_left_cancel₀ hm_ne hcancel
  have hX_shift : coeff m (g * φ ^ m * d⁄dX φ) =
      coeff (m + 1) (PowerSeries.X * g * φ ^ m * d⁄dX φ) := by
    rw [mul_assoc PowerSeries.X, mul_assoc PowerSeries.X, coeff_succ_X_mul]
  rw [hstep, hX_shift, ← map_sub]
  congr 1
  have hsub_phi : φ - PowerSeries.X * d⁄dX φ = 1 - PowerSeries.X ^ 2 := by
    rw [hφ_deriv]; dsimp [φ]; ring
  calc
    g * φ ^ (m + 1) - PowerSeries.X * g * φ ^ m * d⁄dX φ
        = (φ - PowerSeries.X * d⁄dX φ) * φ ^ m * g := by ring
    _ = (1 - PowerSeries.X ^ 2) * φ ^ m * g := by rw [hsub_phi]

private lemma coeff_two_add_X_pow (ℓ k : ℕ) :
    coeff k ((2 + PowerSeries.X : ℚ⟦X⟧) ^ ℓ) =
      if k ≤ ℓ then (ℓ.choose k : ℚ) * 2 ^ (ℓ - k) else 0 := by
  have hpoly : (((2 + Polynomial.X : Polynomial ℚ) ^ ℓ : Polynomial ℚ) : ℚ⟦X⟧) =
      (2 + PowerSeries.X : ℚ⟦X⟧) ^ ℓ := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X,
      ← map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2, Polynomial.coe_C, map_ofNat]
  rw [← hpoly, Polynomial.coeff_coe, add_comm (2 : Polynomial ℚ),
    ← Polynomial.C_ofNat, Polynomial.coeff_X_add_C_pow]
  by_cases hk : k ≤ ℓ
  · simp [hk, mul_comm]
  · simp [hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)]

private lemma coeff_one_sub_X_sq_mul (p : ℚ⟦X⟧) (m : ℕ) :
    coeff m ((1 - PowerSeries.X ^ 2) * p) =
      coeff m p - if 2 ≤ m then coeff (m - 2) p else 0 := by
  rw [sub_mul, one_mul, map_sub, mul_comm, ← coeff_mul_X_pow', mul_comm p]

/-- Constant-term evaluation $[Z^0] s(Z)^\ell = 2^\ell$. -/
@[simp] theorem coeff_skewS_pow_zero (ℓ : ℕ) : coeff 0 (skewS ^ ℓ) = 2 ^ ℓ := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_skewS]

/-- Closed-form weighted trinomial expansion for $[Z^n] s(Z)^\ell$ ($n \ge 1$, lines 793--798):
$[Z^n] s(Z)^\ell = \sum_{k=0}^{\ell} \binom{\ell}{k} 2^{\ell - k}
\bigl(\binom{n-1; 1,3,1}{n-k} - \binom{n-1; 1,3,1}{n-k-2}\bigr)$, guarded for `k ≤ n` and
`k + 2 ≤ n`. -/
theorem coeff_skewS_pow {ℓ n : ℕ} (hn : 1 ≤ n) :
    coeff n (skewS ^ ℓ) =
      ∑ k ∈ Finset.range (ℓ + 1),
        (ℓ.choose k : ℚ) * 2 ^ (ℓ - k) *
          ((if k ≤ n then (weightedTrinomial (n - 1) (n - k) : ℚ) else 0) -
            (if k + 2 ≤ n then (weightedTrinomial (n - 1) (n - k - 2) : ℚ) else 0)) := by
  rw [coeff_subst_skewV_pow ℓ n hn, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let P : ℚ⟦X⟧ := (1 - PowerSeries.X ^ 2) *
    (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) ^ (n - 1)
  have hsplit :
      ∑ k ∈ Finset.range (n + 1), coeff k P * coeff (n - k) ((2 + PowerSeries.X : ℚ⟦X⟧) ^ ℓ) =
        ∑ k ∈ Finset.range (n + 1), coeff (n - k) P * coeff k ((2 + PowerSeries.X : ℚ⟦X⟧) ^ ℓ) := by
    rw [← Finset.sum_range_reflect (fun k ↦ coeff (n - k) P * coeff k ((2 + PowerSeries.X) ^ ℓ))
      (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hk_le]
  rw [hsplit]
  have h1 : ∀ k ∈ Finset.range (n + 1),
      coeff (n - k) P * coeff k ((2 + PowerSeries.X : ℚ⟦X⟧) ^ ℓ) =
        (if k ≤ ℓ then (ℓ.choose k : ℚ) * 2 ^ (ℓ - k) * coeff (n - k) P else 0) := fun k _ ↦ by
    rw [coeff_two_add_X_pow]
    split_ifs <;> simp [mul_comm]
  rw [Finset.sum_congr rfl h1]
  have hfilter :
      ∑ k ∈ Finset.range (n + 1),
          (if k ≤ ℓ then (ℓ.choose k : ℚ) * 2 ^ (ℓ - k) * coeff (n - k) P else 0) =
        ∑ k ∈ (Finset.range (n + 1)).filter (· ≤ ℓ),
          (ℓ.choose k : ℚ) * 2 ^ (ℓ - k) * coeff (n - k) P := by
    rw [Finset.sum_filter]
  have hfilter2 :
      ∑ k ∈ Finset.range (ℓ + 1),
          (ℓ.choose k : ℚ) * 2 ^ (ℓ - k) *
            ((if k ≤ n then (weightedTrinomial (n - 1) (n - k) : ℚ) else 0) -
              (if k + 2 ≤ n then (weightedTrinomial (n - 1) (n - k - 2) : ℚ) else 0)) =
        ∑ k ∈ (Finset.range (ℓ + 1)).filter (· ≤ n),
          (ℓ.choose k : ℚ) * 2 ^ (ℓ - k) * coeff (n - k) P := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      dsimp [P]
      rw [coeff_one_sub_X_sq_mul, coeff_weightedTrinomial, coeff_weightedTrinomial]
      have h2le : 2 ≤ n - k ↔ k + 2 ≤ n := by omega
      simp only [h2le]
    · have h2not : ¬ k + 2 ≤ n := by omega
      simp [hkn, h2not]
  have hset : (Finset.range (n + 1)).filter (· ≤ ℓ) = (Finset.range (ℓ + 1)).filter (· ≤ n) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilter, hfilter2, hset]

private lemma skewR2_pow_eq (ℓ : ℕ) :
    skewR2 ^ ℓ = PowerSeries.X ^ ℓ * PowerSeries.expand 2 two_ne_zero (skewS ^ ℓ) := by
  rw [skewR2_def, mul_pow, ← map_pow]

/-- Exact weighted trinomial coefficient formula for $[z^{2n + \ell}] r_2(z)^\ell$ ($n \ge 1$,
repaired line 793--798):
$[z^{2n + \ell}] r_2(z)^\ell = \sum_{k=0}^{\ell} \binom{\ell}{k} 2^{\ell - k}
\bigl(\binom{n-1; 1,3,1}{n-k} - \binom{n-1; 1,3,1}{n-k-2}\bigr)$. -/
theorem coeff_add_skewR2_pow (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    coeff (2 * n + ℓ) (skewR2 ^ ℓ) =
      ∑ k ∈ Finset.range (ℓ + 1),
        (ℓ.choose k : ℚ) * 2 ^ (ℓ - k) *
          ((if k ≤ n then (weightedTrinomial (n - 1) (n - k) : ℚ) else 0) -
            (if k + 2 ≤ n then (weightedTrinomial (n - 1) (n - k - 2) : ℚ) else 0)) := by
  rw [skewR2_pow_eq, coeff_X_pow_mul, coeff_expand_mul, coeff_skewS_pow hn]

/-- Equivalence $[z^{2n + \ell}] r_2(z)^\ell = [Z^n] s(Z)^\ell$ for all $n, \ell \in \mathbb{N}$
(lines 790--793). -/
theorem coeff_add_skewR2_pow_alt (ℓ n : ℕ) :
    coeff (2 * n + ℓ) (skewR2 ^ ℓ) = coeff n (skewS ^ ℓ) := by
  rw [skewR2_pow_eq, coeff_X_pow_mul, coeff_expand_mul]

private lemma coeff_skewV_step {n : ℕ} (hn : 1 ≤ n) :
    coeff n skewV =
      coeff (n - 1) (1 + 3 * skewV + skewV ^ 2) := by
  have hlag : skewV = PowerSeries.X * (1 + 3 * skewV + skewV ^ 2) := by
    let φ : ℚ⟦X⟧ := 1 + 3 * PowerSeries.X + PowerSeries.X ^ 2
    have hφ : IsUnit (constantCoeff φ) := by simp [φ]
    have hV : HasSubst skewV := hasSubst_lagrangeSeries φ hφ
    have hsub : φ.subst skewV = 1 + 3 * skewV + skewV ^ 2 := by
      rw [← coe_substAlgHom hV]
      simp only [φ, map_add, map_one, map_mul, map_ofNat, map_pow, coe_substAlgHom, subst_X hV]
    rw [← hsub, skewV_def]
    exact lagrangeSeries_eq_X_mul_subst φ hφ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  conv_lhs => rw [hlag, coeff_succ_X_mul]

/-- Exact coefficients $[Z^n] v(Z)$ of OEIS A002212 for $n = 1, \dots, 11$ (line 203):
`1, 3, 10, 36, 137, 543, 2219, 9285, 39587, 171369, 751236`. -/
theorem coeff_skewV_values :
    coeff 1 skewV = 1 ∧ coeff 2 skewV = 3 ∧ coeff 3 skewV = 10 ∧
      coeff 4 skewV = 36 ∧ coeff 5 skewV = 137 ∧ coeff 6 skewV = 543 ∧
      coeff 7 skewV = 2219 ∧ coeff 8 skewV = 9285 ∧ coeff 9 skewV = 39587 ∧
      coeff 10 skewV = 171369 ∧ coeff 11 skewV = 751236 := by
  have c0 : coeff 0 skewV = 0 := by simp [coeff_zero_eq_constantCoeff_apply]
  have step : ∀ m : ℕ, coeff (m + 1) skewV =
      (if m = 0 then (1 : ℚ) else 0) + 3 * coeff m skewV +
        ∑ i ∈ Finset.range (m + 1), coeff i skewV * coeff (m - i) skewV := fun m ↦ by
    rw [coeff_skewV_step (by omega), Nat.add_sub_cancel, map_add, map_add, coeff_one,
      coeff_ofNat_mul, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have c1 : coeff 1 skewV = 1 := by
    have h := step 0
    rw [Finset.sum_range_one, Nat.sub_self, c0, mul_zero, add_zero, mul_zero, add_zero] at h
    simpa using h
  have c2 : coeff 2 skewV = 3 := by
    have h := step 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, c0, c1] at h
    norm_num at h; exact h
  have c3 : coeff 3 skewV = 10 := by
    have h := step 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2] at h
    norm_num at h; exact h
  have c4 : coeff 4 skewV = 36 := by
    have h := step 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, c0, c1, c2, c3] at h
    norm_num at h; exact h
  have c5 : coeff 5 skewV = 137 := by
    have h := step 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2, c3, c4] at h
    norm_num at h; exact h
  have c6 : coeff 6 skewV = 543 := by
    have h := step 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      c0, c1, c2, c3, c4, c5] at h
    norm_num at h; exact h
  have c7 : coeff 7 skewV = 2219 := by
    have h := step 6
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, c0, c1, c2, c3, c4, c5, c6] at h
    norm_num at h; exact h
  have c8 : coeff 8 skewV = 9285 := by
    have h := step 7
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2, c3, c4, c5, c6, c7] at h
    norm_num at h; exact h
  have c9 : coeff 9 skewV = 39587 := by
    have h := step 8
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      c0, c1, c2, c3, c4, c5, c6, c7, c8] at h
    norm_num at h; exact h
  have c10 : coeff 10 skewV = 171369 := by
    have h := step 9
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] at h
    norm_num at h; exact h
  have c11 : coeff 11 skewV = 751236 := by
    have h := step 10
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10] at h
    norm_num at h; exact h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩

/-- Odd coefficients $[z^{2n+1}] r_2(z)$ matching $2$ at $n = 0$ and OEIS A002212 for
$n = 1, \dots, 11$ (line 203). -/
theorem coeff_skewR2_odd_values :
    coeff 1 skewR2 = 2 ∧ coeff 3 skewR2 = 1 ∧ coeff 5 skewR2 = 3 ∧
      coeff 7 skewR2 = 10 ∧ coeff 9 skewR2 = 36 ∧ coeff 11 skewR2 = 137 ∧
      coeff 13 skewR2 = 543 ∧ coeff 15 skewR2 = 2219 ∧ coeff 17 skewR2 = 9285 ∧
      coeff 19 skewR2 = 39587 ∧ coeff 21 skewR2 = 171369 ∧ coeff 23 skewR2 = 751236 := by
  have hodd : ∀ m : ℕ, 1 ≤ m → coeff (2 * m + 1) skewR2 = coeff m skewV := fun m hm ↦ by
    have h2 : coeff m (2 : ℚ⟦X⟧) = 0 := by
      rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2, coeff_C, ite_eq_right (by omega : m ≠ 0)]
    rw [skewR2_def, coeff_succ_X_mul, coeff_expand_mul, skewS_def, map_add, h2, zero_add]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := coeff_skewV_values
  refine ⟨coeff_one_skewR2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hodd 1 (by omega)] using c1
  · simpa [hodd 2 (by omega)] using c2
  · simpa [hodd 3 (by omega)] using c3
  · simpa [hodd 4 (by omega)] using c4
  · simpa [hodd 5 (by omega)] using c5
  · simpa [hodd 6 (by omega)] using c6
  · simpa [hodd 7 (by omega)] using c7
  · simpa [hodd 8 (by omega)] using c8
  · simpa [hodd 9 (by omega)] using c9
  · simpa [hodd 10 (by omega)] using c10
  · simpa [hodd 11 (by omega)] using c11

private lemma coeff_two_mul_skewR2 (k : ℕ) : coeff (2 * k) skewR2 = 0 := by
  rcases k with _ | k
  · simp [coeff_zero_eq_constantCoeff_apply]
  · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, skewR2_def, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega : ¬2 ∣ 2 * k + 1)]

/-- Exact counts of skew Stanley--Dyck path prefixes of lengths $n = 0, \dots, 9$ (line 782):
`1, 1, 2, 3, 5, 10, 20, 38, 75, 150`. -/
theorem skewStanleyPrefixCount_values :
    skewStanleyPrefixCount 0 = 1 ∧ skewStanleyPrefixCount 1 = 1 ∧
      skewStanleyPrefixCount 2 = 2 ∧ skewStanleyPrefixCount 3 = 3 ∧
      skewStanleyPrefixCount 4 = 5 ∧ skewStanleyPrefixCount 5 = 10 ∧
      skewStanleyPrefixCount 6 = 20 ∧ skewStanleyPrefixCount 7 = 38 ∧
      skewStanleyPrefixCount 8 = 75 ∧ skewStanleyPrefixCount 9 = 150 := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let L : ℚ⟦X⟧ := (1 + z ^ 2) * (1 - 2 * z - z ^ 2)
  let A : ℚ⟦X⟧ := 2 * z ^ 4 + 7 * z ^ 3 + 4 * z ^ 2 - z + 1
  let B : ℚ⟦X⟧ := (2 * z ^ 2 + 5 * z + 2) * z * skewR2
  have hL_eq : L = 1 - 2 * z - 2 * z ^ 3 - z ^ 4 := by dsimp [L]; ring
  have hB_eq : B = (2 * z + 5 * z ^ 2 + 2 * z ^ 3) * skewR2 := by dsimp [B]; ring
  have hmain := one_add_sq_mul_skewPrefixGF_mul
  change L * skewPrefixGF = A - B at hmain
  have hP0 : (skewStanleyPrefixCount 0 : ℚ) = 1 := by
    have hc := congrArg (coeff 0) hmain
    rw [hL_eq, hB_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simp only [Finset.sum_range_one, Nat.sub_zero] at hc
    simpa [A, z] using hc
  have h_coeff : ∀ k : ℕ,
      (skewStanleyPrefixCount (k + 1) : ℚ) =
        2 * (skewStanleyPrefixCount k : ℚ) +
          (if 3 ≤ k + 1 then 2 * (skewStanleyPrefixCount (k + 1 - 3) : ℚ) else 0) +
          (if 4 ≤ k + 1 then (skewStanleyPrefixCount (k + 1 - 4) : ℚ) else 0) +
          (coeff (k + 1) A - coeff (k + 1) B) := fun k ↦ by
    have hc := congrArg (coeff (k + 1)) hmain
    have hL_split : L * skewPrefixGF =
        skewPrefixGF - 2 * z * skewPrefixGF - 2 * z ^ 3 * skewPrefixGF -
          z ^ 4 * skewPrefixGF := by
      rw [hL_eq]; ring
    rw [hL_split, map_sub, map_sub, map_sub, mul_assoc 2 z, coeff_ofNat_mul,
      show 2 * z ^ 3 * skewPrefixGF = 2 * (z ^ 3 * skewPrefixGF) by ring, coeff_ofNat_mul,
      coeff_succ_X_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_skewPrefixGF,
      coeff_skewPrefixGF, coeff_skewPrefixGF, coeff_skewPrefixGF, map_sub] at hc
    by_cases h3 : 3 ≤ k + 1 <;> simp only [h3, ↓reduceIte] at hc ⊢ <;>
      (by_cases h4 : 4 ≤ k + 1 <;> simp only [h4, ↓reduceIte] at hc ⊢) <;>
      linear_combination hc
  have hA1 : coeff 1 A = -1 := by
    dsimp [A, z]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hA2 : coeff 2 A = 4 := by
    dsimp [A, z]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hA3 : coeff 3 A = 7 := by
    dsimp [A, z]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hA4 : coeff 4 A = 2 := by
    dsimp [A, z]; simp [coeff_X_pow, coeff_X, coeff_one]
  have hA_ge5 : ∀ n : ℕ, 5 ≤ n → coeff n A = 0 := fun n hn ↦ by
    dsimp [A, z]
    simp [coeff_X_pow, coeff_X, coeff_one, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]
  have hB1 : coeff 1 B = 2 * coeff 0 skewR2 := by
    rw [hB_eq, add_mul, add_mul, map_add, map_add, mul_assoc 2 z, coeff_ofNat_mul,
      mul_assoc 5 (z ^ 2), coeff_ofNat_mul, mul_assoc 2 (z ^ 3), coeff_ofNat_mul,
      show z * skewR2 = PowerSeries.X ^ 1 * skewR2 by rw [pow_one],
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
    simp
  have hB2 : coeff 2 B = 2 * coeff 1 skewR2 + 5 * coeff 0 skewR2 := by
    rw [hB_eq, add_mul, add_mul, map_add, map_add, mul_assoc 2 z, coeff_ofNat_mul,
      mul_assoc 5 (z ^ 2), coeff_ofNat_mul, mul_assoc 2 (z ^ 3), coeff_ofNat_mul,
      show z * skewR2 = PowerSeries.X ^ 1 * skewR2 by rw [pow_one],
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
    simp
  have hB_ge3 : ∀ n : ℕ, 3 ≤ n → coeff n B =
      2 * coeff (n - 1) skewR2 + 5 * coeff (n - 2) skewR2 + 2 * coeff (n - 3) skewR2 :=
    fun n hn ↦ by
      rw [hB_eq, add_mul, add_mul, map_add, map_add, mul_assoc 2 z, coeff_ofNat_mul,
        mul_assoc 5 (z ^ 2), coeff_ofNat_mul, mul_assoc 2 (z ^ 3), coeff_ofNat_mul,
        show z * skewR2 = PowerSeries.X ^ 1 * skewR2 by rw [pow_one],
        coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
      simp [show 1 ≤ n by omega, show 2 ≤ n by omega, hn]
  obtain ⟨r1, r3, r5, r7, _⟩ := coeff_skewR2_odd_values
  have r0 : coeff 0 skewR2 = 0 := coeff_two_mul_skewR2 0
  have r2 : coeff 2 skewR2 = 0 := coeff_two_mul_skewR2 1
  have r4 : coeff 4 skewR2 = 0 := coeff_two_mul_skewR2 2
  have r6 : coeff 6 skewR2 = 0 := coeff_two_mul_skewR2 3
  have r8 : coeff 8 skewR2 = 0 := coeff_two_mul_skewR2 4
  have hP1 : (skewStanleyPrefixCount 1 : ℚ) = 1 := by
    have h := h_coeff 0
    simp only [Nat.not_le_of_gt (by omega : 0 + 1 < 3),
      Nat.not_le_of_gt (by omega : 0 + 1 < 4), ↓reduceIte, add_zero] at h
    rw [hA1, hB1, r0, hP0] at h; linarith
  have hP2 : (skewStanleyPrefixCount 2 : ℚ) = 2 := by
    have h := h_coeff 1
    simp only [Nat.not_le_of_gt (by omega : 1 + 1 < 3),
      Nat.not_le_of_gt (by omega : 1 + 1 < 4), ↓reduceIte, add_zero] at h
    rw [hA2, hB2, r1, r0, hP1] at h; linarith
  have hP3 : (skewStanleyPrefixCount 3 : ℚ) = 3 := by
    have h := h_coeff 2
    simp only [show (3 : ℕ) ≤ 2 + 1 by omega,
      Nat.not_le_of_gt (by omega : 2 + 1 < 4), ↓reduceIte, add_zero] at h
    rw [hA3, hB_ge3 3 (by omega), r2, r1, r0, hP2, hP0] at h; linarith
  have hP4 : (skewStanleyPrefixCount 4 : ℚ) = 5 := by
    have h := h_coeff 3
    simp only [show (3 : ℕ) ≤ 3 + 1 by omega, show (4 : ℕ) ≤ 3 + 1 by omega, ↓reduceIte] at h
    rw [hA4, hB_ge3 4 (by omega), r3, r2, r1, hP3, hP1, hP0] at h; linarith
  have hP5 : (skewStanleyPrefixCount 5 : ℚ) = 10 := by
    have h := h_coeff 4
    simp only [show (3 : ℕ) ≤ 4 + 1 by omega, show (4 : ℕ) ≤ 4 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 5 (by omega), hB_ge3 5 (by omega), r4, r3, r2, hP4, hP2, hP1] at h; linarith
  have hP6 : (skewStanleyPrefixCount 6 : ℚ) = 20 := by
    have h := h_coeff 5
    simp only [show (3 : ℕ) ≤ 5 + 1 by omega, show (4 : ℕ) ≤ 5 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 6 (by omega), hB_ge3 6 (by omega), r5, r4, r3, hP5, hP3, hP2] at h; linarith
  have hP7 : (skewStanleyPrefixCount 7 : ℚ) = 38 := by
    have h := h_coeff 6
    simp only [show (3 : ℕ) ≤ 6 + 1 by omega, show (4 : ℕ) ≤ 6 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 7 (by omega), hB_ge3 7 (by omega), r6, r5, r4, hP6, hP4, hP3] at h; linarith
  have hP8 : (skewStanleyPrefixCount 8 : ℚ) = 75 := by
    have h := h_coeff 7
    simp only [show (3 : ℕ) ≤ 7 + 1 by omega, show (4 : ℕ) ≤ 7 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 8 (by omega), hB_ge3 8 (by omega), r7, r6, r5, hP7, hP5, hP4] at h; linarith
  have hP9 : (skewStanleyPrefixCount 9 : ℚ) = 150 := by
    have h := h_coeff 8
    simp only [show (3 : ℕ) ≤ 8 + 1 by omega, show (4 : ℕ) ≤ 8 + 1 by omega, ↓reduceIte] at h
    rw [hA_ge5 9 (by omega), hB_ge3 9 (by omega), r8, r7, r6, hP8, hP6, hP5] at h; linarith
  exact ⟨by exact_mod_cast hP0, by exact_mod_cast hP1, by exact_mod_cast hP2,
    by exact_mod_cast hP3, by exact_mod_cast hP4, by exact_mod_cast hP5,
    by exact_mod_cast hP6, by exact_mod_cast hP7, by exact_mod_cast hP8,
    by exact_mod_cast hP9⟩

end WeightedTrinomialsAndCoefficients

end Combinatorics

end Papers.arxiv_2402_01429
