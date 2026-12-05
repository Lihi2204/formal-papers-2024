module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović, Nikola Tuneski, "Improvements of certain results of the class \mathcal{S} of
univalent functions", arXiv:2411.13102 (v1), https://arxiv.org/abs/2411.13102v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.UnivalentFunctions.FeketeSzegoUnivalent
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import PaperLib.Analysis.UnivalentFunctions.LebedevGrunsky
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Papers.arxiv_2411_13102.AuxiliaryMaxima

import Mathlib.Tactic.Positivity

/-!
# Vanishing-Coefficient Bounds and Hankel Determinants for $\mathcal{S}$ (`arXiv:2411.13102`)

Formalization of the vanishing-coefficient bounds and second/third Hankel determinant estimates
from Section 1 and Section 2 of Milutin Obradović and Nikola Tuneski, *Improvements of certain
results of the class $\mathcal{S}$ of univalent functions* (`arXiv:2411.13102v1`), proved under
standard Lean axioms using the Lebedev–Grunsky identities
(`PaperLib.Analysis.UnivalentFunctions.LebedevGrunsky`) and algebraic optimization bounds
(`Papers.arxiv_2411_13102.AuxiliaryMaxima`).

## Main declarations

- `Papers.arxiv_2411_13102.taylorHankelDet_two_two`,
  `Papers.arxiv_2411_13102.taylorHankelDet_three_one_eq_paper`: Hankel determinants $H_2(2)$
  and $H_3(1)$.
- `Papers.arxiv_2411_13102.th4_part1`, `Papers.arxiv_2411_13102.th4_part2`,
  `Papers.arxiv_2411_13102.th4_part2_le`: improved bounds for $f \in \mathcal{S}$ with
  $a_2 = 0$ (Theorem 4).
- `Papers.arxiv_2411_13102.th1_part1`–`Papers.arxiv_2411_13102.th1_part5`: bounds for
  $f \in \mathcal{S}$ with $a_2 = 0$ (Theorem 1), including $|a_4| \le 2/3$ via the third-column
  odd Grunsky estimate.
- `Papers.arxiv_2411_13102.oddKoebeFun`, `Papers.arxiv_2411_13102.isSchlicht_oddKoebeFun`,
  `Papers.arxiv_2411_13102.taylorCoeffZero_oddKoebeFun_two`,
  `Papers.arxiv_2411_13102.norm_taylorCoeffZero_oddKoebeFun_three`,
  `Papers.arxiv_2411_13102.norm_taylorHankelDet_oddKoebeFun_two_two`: sharpness of Theorem 1(i)
  and Theorem 1(iv) at the odd Koebe function $z / (1 - z^2)$.
- `Papers.arxiv_2411_13102.th5_part1`–`Papers.arxiv_2411_13102.th5_part5`: improved bounds for
  $f \in \mathcal{S}$ with $a_3 = 0$ (Theorem 5).
- `Papers.arxiv_2411_13102.th2_part1`–`Papers.arxiv_2411_13102.th2_part5`: bounds for
  $f \in \mathcal{S}$ with $a_3 = 0$ (Theorem 2).
- `Papers.arxiv_2411_13102.taylorHankelDet_three_one_a3_zero_eq_grunsky`,
  `Papers.arxiv_2411_13102.quarticCounterexample`,
  `Papers.arxiv_2411_13102.isSchlicht_quarticCounterexample`,
  `Papers.arxiv_2411_13102.taylorCoeffZero_quarticCounterexample_three`,
  `Papers.arxiv_2411_13102.eq27_counterexample`: corrected $a_3 = 0$ Grunsky expansion of
  $H_3(1)$ and counterexample to the printed form of `\eqref{eq 27}`.
- `Papers.arxiv_2411_13102.quadraticWitness`,
  `Papers.arxiv_2411_13102.isSchlicht_quadraticWitness`,
  `Papers.arxiv_2411_13102.exists_isSchlicht_a2_ne_zero_a3_zero`: non-vacuity witness with
  $a_2 \ne 0$ and $a_3 = 0$.

## Source correspondence

Corresponds to `main.tex`:
- `\eqref{eq 2}` and `\eqref{eq 3}`: `taylorHankelDet_two_two`,
  `taylorHankelDet_three_one_eq_paper`.
-  and : `th1_part1`–`th1_part5`, `th4_part1`, `th4_part2`.
- Odd Koebe sharpness (line 436): `oddKoebeFun` and `isSchlicht_oddKoebeFun`.
-  and : `th2_part1`–`th2_part5`, `th5_part1`–`th5_part5`.
- `\eqref{eq 27}`: `taylorHankelDet_three_one_a3_zero_eq_grunsky`, `eq27_counterexample`.

## Formalization Notes

In `\eqref{eq 27}` of `main.tex`, the leading term
$-\omega_{15}^2$ is missing a factor of $4$; the exact identity is
$H_3(1) = -4\omega_{15}^2 - 4\omega_{11}^3\omega_{15} - 8\omega_{11}^2\omega_{17}$, witnessed by
`quarticCounterexample` ($z + \frac{1}{4} z^4$). Theorem 5(v) (`th5_part5`) nevertheless remains
true via the coupled third-column Grunsky estimate (`AuxiliaryMaxima.norm_H3_a3_zero_lt`).
-/

public section

namespace Papers.arxiv_2411_13102

open Complex

/-! ### Hankel determinant identities -/

/-- Explicit second Hankel determinant $H_2(2)(f) = a_2 a_4 - a_3^2$ (`\eqref{eq 2}`). -/
theorem taylorHankelDet_two_two (f : ℂ → ℂ) :
    taylorHankelDet f 2 2 =
      taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2 := by
  rw [taylorHankelDet_def, coeffHankelDet_two]

/-- Explicit third Hankel determinant $H_3(1)(f)$ in the paper's expanded form (`\eqref{eq 3}`)
for $f \in \mathcal{S}$. -/
theorem taylorHankelDet_three_one_eq_paper {f : ℂ → ℂ} (hf : IsSchlicht f) :
    taylorHankelDet f 3 1 =
      taylorCoeffZero f 3 *
          (taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2) -
        taylorCoeffZero f 4 * (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3) +
        taylorCoeffZero f 5 * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
  rw [taylorHankelDet_three_one_of_normalized hf.isNormalizedAnalytic.deriv_zero]
  ring

private lemma norm_taylorCoeffZero_three_sub_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤ 1 := by
  have h := norm_iteratedDeriv_three_div_six_sub_sq_le_one hf
  rwa [taylorCoeffZero_three, taylorCoeffZero_two,
    show iteratedDeriv 3 f 0 / 6 = (6 : ℂ)⁻¹ * iteratedDeriv 3 f 0 by ring,
    show iteratedDeriv 2 f 0 / 2 = (2 : ℂ)⁻¹ * iteratedDeriv 2 f 0 by ring]

/-! ### Case `a₂ = 0`: Theorems 4 and 1, and odd Koebe sharpness -/

private lemma a2_zero_grunsky_one_one {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha2 : taylorCoeffZero f 2 = 0) : grunskyCoeff (oddSqrtLift f) 1 1 = 0 := by
  have h := taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf
  rw [ha2] at h
  linear_combination -h / 2

private lemma a2_zero_a3_eq {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    taylorCoeffZero f 3 = 2 * grunskyCoeff (oddSqrtLift f) 1 3 := by
  rw [taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf, a2_zero_grunsky_one_one hf ha2]
  ring

private lemma a2_zero_a4_eq {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    taylorCoeffZero f 4 = 2 * grunskyCoeff (oddSqrtLift f) 3 3 := by
  rw [taylorCoeffZero_four_eq_grunsky_oddSqrtLift hf, a2_zero_grunsky_one_one hf ha2]
  ring

private lemma a2_zero_a5_eq {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    taylorCoeffZero f 5 =
      2 * grunskyCoeff (oddSqrtLift f) 1 7 + 3 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 2 := by
  rw [taylorCoeffZero_five_eq_grunsky_oddSqrtLift hf, grunskyCoeff_three_five_oddSqrtLift hf,
    a2_zero_grunsky_one_one hf ha2]
  ring

private lemma a2_zero_H3_eq {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    taylorHankelDet f 3 1 =
      -2 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 3 - 4 * grunskyCoeff (oddSqrtLift f) 1 5 ^ 2 +
        4 * grunskyCoeff (oddSqrtLift f) 1 3 * grunskyCoeff (oddSqrtLift f) 1 7 := by
  rw [taylorHankelDet_three_one_eq_paper hf, ha2, a2_zero_a3_eq hf ha2, a2_zero_a4_eq hf ha2,
    grunskyCoeff_three_three_oddSqrtLift hf, a2_zero_grunsky_one_one hf ha2, a2_zero_a5_eq hf ha2]
  ring

private lemma a2_zero_norm_grunsky_one_three_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha2 : taylorCoeffZero f 2 = 0) : ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ≤ 1 / 2 := by
  have h3 := norm_taylorCoeffZero_three_sub_sq_le_one hf
  rw [ha2, zero_pow two_ne_zero, sub_zero, a2_zero_a3_eq hf ha2, norm_mul,
    Complex.norm_ofNat] at h3
  linarith

private lemma a2_zero_col1_ineq {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    3 * ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2 + 5 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ^ 2 +
      7 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ ^ 2 ≤ 1 := by
  have hcol := odd_grunsky_col1_le_one hf.isSchlicht_oddSqrtLift
  rw [a2_zero_grunsky_one_one hf ha2, norm_zero, zero_pow two_ne_zero, zero_add] at hcol
  exact hcol

private lemma a2_zero_norm_grunsky_one_seven_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha2 : taylorCoeffZero f 2 = 0) :
    ‖grunskyCoeff (oddSqrtLift f) 1 7‖ ≤
      1 / Real.sqrt 7 * Real.sqrt (1 - 3 * ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2) := by
  have hcol := a2_zero_col1_ineq hf ha2
  have hsq : (Real.sqrt 7 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖) ^ 2 ≤
      1 - 3 * ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 5‖]
  have hrt := Real.le_sqrt_of_sq_le hsq
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr (by norm_num))).mpr hrt

/-- **Theorem 4(i)**: if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$|a_5| \le \frac{3}{4} + \frac{1}{\sqrt{7}}$. -/
theorem th4_part1 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 5‖ ≤ 3 / 4 + 1 / Real.sqrt 7 := by
  set y : ℝ := ‖grunskyCoeff (oddSqrtLift f) 1 3‖
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy : y ≤ 1 / 2 := a2_zero_norm_grunsky_one_three_le hf ha2
  have h7 := a2_zero_norm_grunsky_one_seven_le hf ha2
  have htri : ‖taylorCoeffZero f 5‖ ≤
      2 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ + 3 * y ^ 2 := by
    rw [a2_zero_a5_eq hf ha2]
    calc
      ‖2 * grunskyCoeff (oddSqrtLift f) 1 7 + 3 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 2‖
          ≤ ‖2 * grunskyCoeff (oddSqrtLift f) 1 7‖ +
            ‖3 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ + 3 * y ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, norm_pow]
  have hbound : 2 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ + 3 * y ^ 2 ≤
      2 / Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2) + 3 * y ^ 2 := by
    nlinarith [show 2 / Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2) =
      2 * (1 / Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2)) by ring]
  exact htri.trans (hbound.trans (bound_th4_part1 hy0 hy))

/-- **Theorem 4(ii)**: if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$|H_3(1)(f)| < 1.02609$. Note that `grunskyAuxF1_witness` shows the auxiliary upper bound
$F_1(y)$ attains values strictly above `1.026` (namely `1.026 < F_1(0.28667)`), corresponding to
the truncated decimal `1.026...` in the source paper. -/
theorem th4_part2 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    ‖taylorHankelDet f 3 1‖ < 1.02609 := by
  set y : ℝ := ‖grunskyCoeff (oddSqrtLift f) 1 3‖
  have hy0 : 0 ≤ y := norm_nonneg _
  have hy : y ≤ 1 / 2 := a2_zero_norm_grunsky_one_three_le hf ha2
  have hcol := a2_zero_col1_ineq hf ha2
  have h7 := a2_zero_norm_grunsky_one_seven_le hf ha2
  have h5 : 4 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ^ 2 ≤ 4 / 5 * (1 - 3 * y ^ 2) := by
    nlinarith [sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 7‖]
  have htri : ‖taylorHankelDet f 3 1‖ ≤
      2 * y ^ 3 + 4 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ^ 2 +
        4 * y * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ := by
    rw [a2_zero_H3_eq hf ha2]
    have h1 := norm_add_le
      (-2 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 3 - 4 * grunskyCoeff (oddSqrtLift f) 1 5 ^ 2)
      (4 * grunskyCoeff (oddSqrtLift f) 1 3 * grunskyCoeff (oddSqrtLift f) 1 7)
    have h2 := norm_sub_le (-2 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 3)
      (4 * grunskyCoeff (oddSqrtLift f) 1 5 ^ 2)
    have h3 : ‖-2 * grunskyCoeff (oddSqrtLift f) 1 3 ^ 3‖ = 2 * y ^ 3 := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
    have h4 : ‖4 * grunskyCoeff (oddSqrtLift f) 1 5 ^ 2‖ =
        4 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ^ 2 := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow]
    have h6 : ‖4 * grunskyCoeff (oddSqrtLift f) 1 3 * grunskyCoeff (oddSqrtLift f) 1 7‖ =
        4 * y * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have h47 : 4 * y * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ ≤
      4 / Real.sqrt 7 * y * Real.sqrt (1 - 3 * y ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left h7 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hy0)
    linarith [show 4 * y * (1 / Real.sqrt 7 * Real.sqrt (1 - 3 * y ^ 2)) =
      4 / Real.sqrt 7 * y * Real.sqrt (1 - 3 * y ^ 2) by ring]
  have hf1 : ‖taylorHankelDet f 3 1‖ ≤ grunskyAuxF1 y := by
    rw [grunskyAuxF1_apply]
    linarith
  exact lt_of_le_of_lt hf1 (grunskyAuxF1_lt hy0 hy)

/-- Non-strict corollary of `th4_part2`: $|H_3(1)(f)| \le 1.02609$ when $a_2 = 0$. -/
theorem th4_part2_le {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    ‖taylorHankelDet f 3 1‖ ≤ 1.02609 :=
  (th4_part2 hf ha2).le

/-- **Theorem 1(i)**: if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$|a_3| \le 1$. -/
theorem th1_part1 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 3‖ ≤ 1 := by
  have h := norm_taylorCoeffZero_three_sub_sq_le_one hf
  rwa [ha2, zero_pow two_ne_zero, sub_zero] at h

/-- **Theorem 1(ii)**: if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$|a_4| \le \frac{2}{3}$. -/
theorem th1_part2 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 4‖ ≤ 2 / 3 := by
  rw [a2_zero_a4_eq hf ha2, norm_mul, Complex.norm_ofNat]
  have h33 := norm_grunskyCoeff_three_three_le_of_odd hf.isSchlicht_oddSqrtLift
  have hsq : Real.sqrt (1 - 3 * ‖grunskyCoeff (oddSqrtLift f) 1 3‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 3‖])
  linarith

/-- **Theorem 1(iii)**: if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$|a_5| \le \frac{5}{4} + \frac{1}{\sqrt{15}}$. -/
theorem th1_part3 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 5‖ ≤ 5 / 4 + 1 / Real.sqrt 15 :=
  (th4_part1 hf ha2).trans three_fourths_add_inv_sqrt_seven_le

/-- **Theorem 1(iv)**: if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$|H_2(2)(f)| \le 1$. -/
theorem th1_part4 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    ‖taylorHankelDet f 2 2‖ ≤ 1 := by
  rw [taylorHankelDet_two_two, ha2, zero_mul, zero_sub, norm_neg, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (th1_part1 hf ha2)

/-- **Theorem 1(v)**: if $f \in \mathcal{S}$ satisfies $a_2 = 0$, then
$|H_3(1)(f)| \le \frac{41}{20}$. -/
theorem th1_part5 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha2 : taylorCoeffZero f 2 = 0) :
    ‖taylorHankelDet f 3 1‖ ≤ 41 / 20 :=
  (th4_part2 hf ha2).le.trans (by norm_num)

/-- The odd Koebe function $f(z) = \frac{z}{1 - z^2}$, witnessing sharpness of Theorem 1(i) and
Theorem 1(iv). -/
noncomputable def oddKoebeFun (z : ℂ) : ℂ :=
  z / (1 - z ^ 2)

/-- Definitional formula for `oddKoebeFun`. -/
theorem oddKoebeFun_def : oddKoebeFun = fun z : ℂ ↦ z / (1 - z ^ 2) := by
  ext z
  rw [oddKoebeFun]

/-- Pointwise evaluation formula for `oddKoebeFun`. -/
@[simp, grind =]
theorem oddKoebeFun_apply (z : ℂ) : oddKoebeFun z = z / (1 - z ^ 2) := by
  rw [oddKoebeFun]

private lemma one_sub_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ≠ 0 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  intro h0
  have hz2 : z ^ 2 = 1 := sub_eq_zero.mp h0 |>.symm
  have hn : ‖z ^ 2‖ = 1 := by rw [hz2, norm_one]
  rw [norm_pow] at hn
  nlinarith [norm_nonneg z]

/-- The odd Koebe function `oddKoebeFun` belongs to the univalent class $\mathcal{S}$. -/
theorem isSchlicht_oddKoebeFun : IsSchlicht oddKoebeFun := by
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn, isNormalizedAnalytic_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [oddKoebeFun_def]
    exact differentiableOn_id.div ((differentiableOn_const 1).sub (differentiableOn_id.pow 2))
      fun z hz ↦ one_sub_sq_ne_zero_of_mem_ball hz
  · simp [oddKoebeFun_apply]
  · rw [oddKoebeFun_def]
    simp
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [oddKoebeFun_apply] at heq
    have h1 := one_sub_sq_ne_zero_of_mem_ball hz₁
    have h2 := one_sub_sq_ne_zero_of_mem_ball hz₂
    have hcross : z₁ * (1 - z₂ ^ 2) = z₂ * (1 - z₁ ^ 2) := (div_eq_div_iff h1 h2).mp heq
    have hfac : (z₁ - z₂) * (1 + z₁ * z₂) = 0 := by linear_combination hcross
    have h12 : 1 + z₁ * z₂ ≠ 0 := by
      have hz1' : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
      have hz2' : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
      have hprod : ‖z₁ * z₂‖ < 1 := by
        rw [norm_mul]
        nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      intro h0
      have hneg : z₁ * z₂ = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hneg, norm_neg, norm_one] at hprod
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h12)

/-- Exact Taylor coefficients of `oddKoebeFun` at `0`: $a_n = 1$ for odd $n$ and $0$ for even
$n$. -/
theorem taylorCoeffZero_oddKoebeFun (n : ℕ) :
    taylorCoeffZero oddKoebeFun n = if Odd n then 1 else 0 := by
  let a : ℕ → ℂ := fun k ↦ if Odd k then 1 else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (oddKoebeFun z) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz2 : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]
      nlinarith [norm_nonneg z]
    have hgeom : HasSum (fun k : ℕ ↦ z * (z ^ 2) ^ k) (oddKoebeFun z) := by
      rw [oddKoebeFun_apply, div_eq_mul_inv]
      exact (hasSum_geometric_of_norm_lt_one hz2).mul_left z
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun k₁ k₂ h ↦ by
      dsimp only at h
      omega
    have hzero : ∀ m ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), a m * z ^ m = 0 := by
      intro m hm
      have hnot : ¬ Odd m := by
        intro hodd
        obtain ⟨k, rfl⟩ := hodd
        exact hm ⟨k, rfl⟩
      simp [a, hnot]
    refine (hinj.hasSum_iff hzero).mp ?_
    refine hgeom.congr_fun fun k ↦ ?_
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have ha_eq : a (2 * k + 1) = 1 := by simp [a, hodd]
    rw [Function.comp_apply, ha_eq, one_mul, pow_add, pow_one, pow_mul]
    ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- The second Taylor coefficient of `oddKoebeFun` vanishes: $a_2 = 0$. -/
theorem taylorCoeffZero_oddKoebeFun_two : taylorCoeffZero oddKoebeFun 2 = 0 := by
  rw [taylorCoeffZero_oddKoebeFun]
  simp [show ¬ Odd 2 by decide]

/-- Sharpness of Theorem 1(i): $|a_3(\mathrm{oddKoebeFun})| = 1$. -/
theorem norm_taylorCoeffZero_oddKoebeFun_three : ‖taylorCoeffZero oddKoebeFun 3‖ = 1 := by
  rw [taylorCoeffZero_oddKoebeFun]
  simp [show Odd 3 by decide]

/-- Sharpness of Theorem 1(iv): $|H_2(2)(\mathrm{oddKoebeFun})| = 1$. -/
theorem norm_taylorHankelDet_oddKoebeFun_two_two : ‖taylorHankelDet oddKoebeFun 2 2‖ = 1 := by
  have h2 : taylorCoeffZero oddKoebeFun 2 = 0 := taylorCoeffZero_oddKoebeFun_two
  have h3 : taylorCoeffZero oddKoebeFun 3 = 1 := by
    rw [taylorCoeffZero_oddKoebeFun]
    simp [show Odd 3 by decide]
  have h4 : taylorCoeffZero oddKoebeFun 4 = 0 := by
    rw [taylorCoeffZero_oddKoebeFun]
    simp [show ¬ Odd 4 by decide]
  rw [taylorHankelDet_two_two, h2, h3, h4]
  norm_num

/-! ### Case `a₃ = 0`: Theorems 5 and 2, and corrected `\eqref{eq 27}` -/

private lemma a3_zero_grunsky_one_three {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha3 : taylorCoeffZero f 3 = 0) :
    grunskyCoeff (oddSqrtLift f) 1 3 = -(3 / 2 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 2 := by
  have h := taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf
  rw [ha3] at h
  linear_combination -h / 2

private lemma a3_zero_grunsky_three_three {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha3 : taylorCoeffZero f 3 = 0) :
    grunskyCoeff (oddSqrtLift f) 3 3 =
      grunskyCoeff (oddSqrtLift f) 1 5 + (11 / 6 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3 := by
  rw [grunskyCoeff_three_three_oddSqrtLift hf, a3_zero_grunsky_one_three hf ha3]
  ring

private lemma a3_zero_grunsky_three_five {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha3 : taylorCoeffZero f 3 = 0) :
    grunskyCoeff (oddSqrtLift f) 3 5 =
      grunskyCoeff (oddSqrtLift f) 1 7 -
        grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 5 -
        (15 / 4 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4 := by
  rw [grunskyCoeff_three_five_oddSqrtLift hf, a3_zero_grunsky_three_three hf ha3,
    a3_zero_grunsky_one_three hf ha3]
  ring

private lemma a3_zero_a4_eq {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    taylorCoeffZero f 4 =
      2 * grunskyCoeff (oddSqrtLift f) 1 5 - 5 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3 := by
  rw [taylorCoeffZero_four_eq_grunsky_oddSqrtLift hf, a3_zero_grunsky_three_three hf ha3,
    a3_zero_grunsky_one_three hf ha3]
  ring

private lemma a3_zero_a5_eq {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    taylorCoeffZero f 5 =
      2 * grunskyCoeff (oddSqrtLift f) 1 7 +
        6 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 5 -
        (25 / 4 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4 := by
  rw [taylorCoeffZero_five_eq_grunsky_oddSqrtLift hf, a3_zero_grunsky_three_five hf ha3,
    a3_zero_grunsky_three_three hf ha3, a3_zero_grunsky_one_three hf ha3]
  ring

/-- Repaired exact Grunsky formula for $H_3(1)(f)$ when $f \in \mathcal{S}$ and $a_3 = 0$,
correcting the missing factor of $4$ on $\omega_{15}^2$ in `\eqref{eq 27}`. -/
theorem taylorHankelDet_three_one_a3_zero_eq_grunsky {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha3 : taylorCoeffZero f 3 = 0) :
    taylorHankelDet f 3 1 =
      -4 * grunskyCoeff (oddSqrtLift f) 1 5 ^ 2 -
        4 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3 * grunskyCoeff (oddSqrtLift f) 1 5 -
        8 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 2 * grunskyCoeff (oddSqrtLift f) 1 7 := by
  rw [taylorHankelDet_three_one_eq_paper hf, ha3, taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf,
    a3_zero_a4_eq hf ha3, a3_zero_a5_eq hf ha3]
  ring

/-- **Theorem 5(i)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|a_2| \le 1$. -/
theorem th5_part1 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorCoeffZero f 2‖ ≤ 1 := by
  have h := norm_taylorCoeffZero_three_sub_sq_le_one hf
  rw [ha3, zero_sub, norm_neg, norm_pow] at h
  nlinarith [norm_nonneg (taylorCoeffZero f 2)]

private lemma a3_zero_norm_grunsky_one_one_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha3 : taylorCoeffZero f 3 = 0) : ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ≤ 1 / 2 := by
  have h2 := th5_part1 hf ha3
  rw [taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf, norm_mul, Complex.norm_ofNat] at h2
  linarith

private lemma a3_zero_col1_ineq {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 + 27 / 4 * ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 4 +
      5 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ^ 2 +
      7 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ ^ 2 ≤ 1 := by
  have hcol := odd_grunsky_col1_le_one hf.isSchlicht_oddSqrtLift
  have h13 : ‖grunskyCoeff (oddSqrtLift f) 1 3‖ =
      3 / 2 * ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 := by
    rw [a3_zero_grunsky_one_three hf ha3, norm_mul, norm_neg, norm_pow,
      show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
  rw [h13] at hcol
  nlinarith

private lemma a3_zero_norm_grunsky_one_five_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha3 : taylorCoeffZero f 3 = 0) :
    ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ≤
      1 / Real.sqrt 5 *
        Real.sqrt (1 - ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 -
          27 / 4 * ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 4) := by
  have hcol := a3_zero_col1_ineq hf ha3
  have hsq : (Real.sqrt 5 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖) ^ 2 ≤
      1 - ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 -
        27 / 4 * ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 4 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 7‖]
  have hrt := Real.le_sqrt_of_sq_le hsq
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr (by norm_num))).mpr hrt

private lemma a3_zero_norm_grunsky_one_seven_le {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha3 : taylorCoeffZero f 3 = 0) :
    ‖grunskyCoeff (oddSqrtLift f) 1 7‖ ≤
      1 / Real.sqrt 7 *
        Real.sqrt (1 - ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 -
          27 / 4 * ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 4) := by
  have hcol := a3_zero_col1_ineq hf ha3
  have hsq : (Real.sqrt 7 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖) ^ 2 ≤
      1 - ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 2 -
        27 / 4 * ‖grunskyCoeff (oddSqrtLift f) 1 1‖ ^ 4 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖grunskyCoeff (oddSqrtLift f) 1 5‖]
  have hrt := Real.le_sqrt_of_sq_le hsq
  rw [one_div, inv_mul_eq_div]
  exact (le_div_iff₀' (Real.sqrt_pos.mpr (by norm_num))).mpr hrt

/-- **Theorem 5(ii)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|a_4| \le \frac{1}{4}\sqrt{\frac{21}{5}} + \frac{5}{8}$. -/
theorem th5_part2 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorCoeffZero f 4‖ ≤ 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 := by
  set x : ℝ := ‖grunskyCoeff (oddSqrtLift f) 1 1‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx : x ≤ 1 / 2 := a3_zero_norm_grunsky_one_one_le hf ha3
  have h5 := a3_zero_norm_grunsky_one_five_le hf ha3
  have htri : ‖taylorCoeffZero f 4‖ ≤ 2 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ + 5 * x ^ 3 := by
    rw [a3_zero_a4_eq hf ha3]
    calc
      ‖2 * grunskyCoeff (oddSqrtLift f) 1 5 - 5 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3‖
          ≤ ‖2 * grunskyCoeff (oddSqrtLift f) 1 5‖ +
            ‖5 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3‖ := norm_sub_le _ _
      _ = 2 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ + 5 * x ^ 3 := by
        rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, norm_pow]
  have hf2 : ‖taylorCoeffZero f 4‖ ≤ grunskyAuxF2 x := by
    rw [grunskyAuxF2_apply]
    linarith [show 2 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) =
      2 * (1 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4)) by ring]
  exact hf2.trans (grunskyAuxF2_le hx0 hx)

/-- **Theorem 5(iii)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|a_5| < 1.674896578$ (compare `grunskyAuxF3_witness`, giving `1.674896577 < F_3(0.43957885)`). -/
theorem th5_part3 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorCoeffZero f 5‖ < 1.674896578 := by
  set x : ℝ := ‖grunskyCoeff (oddSqrtLift f) 1 1‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx : x ≤ 1 / 2 := a3_zero_norm_grunsky_one_one_le hf ha3
  have h5 := a3_zero_norm_grunsky_one_five_le hf ha3
  have h7 := a3_zero_norm_grunsky_one_seven_le hf ha3
  have htri : ‖taylorCoeffZero f 5‖ ≤
      2 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ + 6 * x * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ +
        25 / 4 * x ^ 4 := by
    rw [a3_zero_a5_eq hf ha3]
    have h1 := norm_sub_le
      (2 * grunskyCoeff (oddSqrtLift f) 1 7 +
        6 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 5)
      ((25 / 4 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4)
    have h2 := norm_add_le (2 * grunskyCoeff (oddSqrtLift f) 1 7)
      (6 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 5)
    have ha : ‖2 * grunskyCoeff (oddSqrtLift f) 1 7‖ =
        2 * ‖grunskyCoeff (oddSqrtLift f) 1 7‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    have hb : ‖6 * grunskyCoeff (oddSqrtLift f) 1 1 * grunskyCoeff (oddSqrtLift f) 1 5‖ =
        6 * x * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hc : ‖(25 / 4 : ℂ) * grunskyCoeff (oddSqrtLift f) 1 1 ^ 4‖ = 25 / 4 * x ^ 4 := by
      rw [norm_mul, norm_pow, show ‖(25 / 4 : ℂ)‖ = 25 / 4 by norm_num]
    linarith
  have hmul5 : 6 * x * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ≤
      6 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) := by
    have hm := mul_le_mul_of_nonneg_left h5 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hx0)
    linarith [show 6 * x * (1 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4)) =
      6 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) by ring]
  have hf3 : ‖taylorCoeffZero f 5‖ ≤ grunskyAuxF3 x := by
    rw [grunskyAuxF3_apply]
    linarith [show 2 / Real.sqrt 7 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) =
      2 * (1 / Real.sqrt 7 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4)) by ring,
      show (2 / Real.sqrt 7 + 6 / Real.sqrt 5 * x) * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) +
        25 / 4 * x ^ 4 =
        2 / Real.sqrt 7 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) +
          6 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) + 25 / 4 * x ^ 4 by ring]
  exact lt_of_le_of_lt hf3 (grunskyAuxF3_lt hx0 hx)

/-- **Theorem 5(iv)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|H_2(2)(f)| \le \frac{1}{4}\sqrt{\frac{21}{5}} + \frac{5}{8}$. -/
theorem th5_part4 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorHankelDet f 2 2‖ ≤ 1 / 4 * Real.sqrt (21 / 5) + 5 / 8 := by
  set x : ℝ := ‖grunskyCoeff (oddSqrtLift f) 1 1‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx : x ≤ 1 / 2 := a3_zero_norm_grunsky_one_one_le hf ha3
  have h5 := a3_zero_norm_grunsky_one_five_le hf ha3
  have htri : ‖taylorHankelDet f 2 2‖ ≤
      4 * x * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ + 10 * x ^ 4 := by
    rw [taylorHankelDet_two_two, ha3, zero_pow two_ne_zero, sub_zero,
      taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf, a3_zero_a4_eq hf ha3, norm_mul,
      norm_mul, Complex.norm_ofNat]
    have hsub := norm_sub_le (2 * grunskyCoeff (oddSqrtLift f) 1 5)
      (5 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3)
    have ha : ‖2 * grunskyCoeff (oddSqrtLift f) 1 5‖ =
        2 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    have hb : ‖5 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3‖ = 5 * x ^ 3 := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow]
    have hmul : 2 * x * ‖2 * grunskyCoeff (oddSqrtLift f) 1 5 -
        5 * grunskyCoeff (oddSqrtLift f) 1 1 ^ 3‖ ≤
        2 * x * (2 * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ + 5 * x ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h45 : 4 * x * ‖grunskyCoeff (oddSqrtLift f) 1 5‖ ≤
      4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) := by
    have hm := mul_le_mul_of_nonneg_left h5 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hx0)
    linarith [show 4 * x * (1 / Real.sqrt 5 * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4)) =
      4 / Real.sqrt 5 * x * Real.sqrt (1 - x ^ 2 - 27 / 4 * x ^ 4) by ring]
  have hf4 : ‖taylorHankelDet f 2 2‖ ≤ grunskyAuxF4 x := by
    rw [grunskyAuxF4_apply]
    linarith
  exact hf4.trans (grunskyAuxF4_le hx0 hx)

/-- **Theorem 5(v)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|H_3(1)(f)| < 0.6647958756$. Proved using unit-scalar rotation so $\omega_{11} \in
\mathbb{R}_{\ge 0}$, the corrected Grunsky formula `taylorHankelDet_three_one_a3_zero_eq_grunsky`,
and the coupled third-column Grunsky certificate `AuxiliaryMaxima.norm_H3_a3_zero_lt`. -/
theorem th5_part5 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorHankelDet f 3 1‖ < 0.6647958756 := by
  set a₂ : ℂ := taylorCoeffZero f 2
  set u : ℂ := if a₂ = 0 then 1 else ((‖a₂‖ : ℂ) / a₂)
  have hu : ‖u‖ = 1 := by
    by_cases ha2 : a₂ = 0
    · simp [u, ha2]
    · have hu_eq : u = (‖a₂‖ : ℂ) / a₂ := by simp [u, ha2]
      rw [hu_eq, norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr ha2)
  set g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hg : IsSchlicht g := hf.conj_unit hu
  have hg3 : taylorCoeffZero g 3 = 0 := by
    rw [hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 2, ha3, mul_zero]
  have hg2 : taylorCoeffZero g 2 = (‖a₂‖ : ℂ) := by
    rw [hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 1, pow_one]
    change u * a₂ = (‖a₂‖ : ℂ)
    by_cases ha2 : a₂ = 0
    · simp [a₂, ha2]
    · have hu_eq : u = (‖a₂‖ : ℂ) / a₂ := by simp [u, ha2]
      rw [hu_eq, div_mul_cancel₀ _ ha2]
  have hH_norm : ‖taylorHankelDet g 3 1‖ = ‖taylorHankelDet f 3 1‖ := by
    have hH_eq : taylorHankelDet g 3 1 = u ^ 6 * taylorHankelDet f 3 1 := by
      rw [taylorHankelDet_three_one_eq_paper hg, taylorHankelDet_three_one_eq_paper hf, hg3, ha3,
        hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 1,
        hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 3,
        hf.isNormalizedAnalytic.taylorCoeffZero_conj_unit hu 4]
      ring
    rw [hH_eq, norm_mul, norm_pow, hu, one_pow, one_mul]
  set x : ℝ := ‖a₂‖ / 2
  have hx0 : 0 ≤ x := by positivity
  have ha2_le : ‖a₂‖ ≤ 1 := th5_part1 hf ha3
  have hx : x ≤ 1 / 2 := by dsimp [x]; linarith
  have h11 : grunskyCoeff (oddSqrtLift g) 1 1 = (x : ℂ) := by
    have h2g := taylorCoeffZero_two_eq_grunsky_oddSqrtLift hg
    rw [hg2] at h2g
    have h2x : (‖a₂‖ : ℂ) = 2 * (x : ℂ) := by push_cast [x]; ring
    linear_combination (-h2g + h2x) / 2
  have h13 : grunskyCoeff (oddSqrtLift g) 1 3 = -(3 / 2 : ℂ) * (x : ℂ) ^ 2 := by
    rw [a3_zero_grunsky_one_three hg hg3, h11]
  have h11_norm : ‖grunskyCoeff (oddSqrtLift g) 1 1‖ = x := by
    rw [h11, Complex.norm_of_nonneg hx0]
  have h13_norm : ‖grunskyCoeff (oddSqrtLift g) 1 3‖ = 3 / 2 * x ^ 2 := by
    rw [h13, norm_mul, norm_neg, norm_pow, Complex.norm_of_nonneg hx0,
      show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
  set z : ℂ := grunskyCoeff (oddSqrtLift g) 1 5
  set w : ℂ := grunskyCoeff (oddSqrtLift g) 1 7
  have hzw : 5 * ‖z‖ ^ 2 + 7 * ‖w‖ ^ 2 ≤ 1 - x ^ 2 - 27 / 4 * x ^ 4 := by
    have hcol := a3_zero_col1_ineq hg hg3
    rw [h11_norm] at hcol
    linarith
  have hz : ‖z + ((11 / 6 * x ^ 3 : ℝ) : ℂ)‖ ≤ 1 / 3 * Real.sqrt (1 - 27 / 4 * x ^ 4) := by
    have h33 := norm_grunskyCoeff_three_three_le_of_odd hg.isSchlicht_oddSqrtLift
    have h33_eq : grunskyCoeff (oddSqrtLift g) 3 3 = z + ((11 / 6 * x ^ 3 : ℝ) : ℂ) := by
      rw [a3_zero_grunsky_three_three hg hg3, h11]
      push_cast
      ring
    rw [h33_eq, h13_norm] at h33
    rwa [show 3 * (3 / 2 * x ^ 2) ^ 2 = 27 / 4 * x ^ 4 by ring] at h33
  have hdet : taylorHankelDet g 3 1 =
      -(4 * z ^ 2) - 4 * (x : ℂ) ^ 3 * z - 8 * (x : ℂ) ^ 2 * w := by
    rw [taylorHankelDet_three_one_a3_zero_eq_grunsky hg hg3, h11]
    ring
  rw [← hH_norm, hdet]
  exact norm_H3_a3_zero_lt hx0 hx hzw hz

/-- **Theorem 2(i)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|a_2| \le 1$. -/
theorem th2_part1 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorCoeffZero f 2‖ ≤ 1 :=
  th5_part1 hf ha3

/-- **Theorem 2(ii)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|a_4| \le \frac{\sqrt{37} + 13}{12}$. -/
theorem th2_part2 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorCoeffZero f 4‖ ≤ (Real.sqrt 37 + 13) / 12 :=
  (th5_part2 hf ha3).trans grunskyAuxF2_max_le_th2

/-- **Theorem 2(iii)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|a_5| \le \frac{1}{4}\sqrt{\frac{757}{15}} + 1$. -/
theorem th2_part3 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorCoeffZero f 5‖ ≤ 1 / 4 * Real.sqrt (757 / 15) + 1 :=
  (th5_part3 hf ha3).le.trans th5_bound_le_th2

/-- **Theorem 2(iv)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|H_2(2)(f)| \le 1.75088$. -/
theorem th2_part4 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorHankelDet f 2 2‖ ≤ 1.75088 :=
  (th5_part4 hf ha3).trans (grunskyAuxF2_max_bounds.2.le.trans (by norm_num))

/-- **Theorem 2(v)**: if $f \in \mathcal{S}$ satisfies $a_3 = 0$, then
$|H_3(1)(f)| \le 1.114596$. -/
theorem th2_part5 {f : ℂ → ℂ} (hf : IsSchlicht f) (ha3 : taylorCoeffZero f 3 = 0) :
    ‖taylorHankelDet f 3 1‖ ≤ 1.114596 :=
  (th5_part5 hf ha3).le.trans (by norm_num)

/-! ### Counterexample to `\eqref{eq 27}` and non-vacuity witnesses -/

/-- The schlicht polynomial $f(z) = z + \frac{1}{4} z^4$ used to refute the printed coefficient
of $\omega_{15}^2$ in `\eqref{eq 27}`. -/
noncomputable def quarticCounterexample (z : ℂ) : ℂ :=
  z + (1 / 4 : ℂ) * z ^ 4

/-- Definitional formula for `quarticCounterexample`. -/
theorem quarticCounterexample_def :
    quarticCounterexample = fun z : ℂ ↦ z + (1 / 4 : ℂ) * z ^ 4 := by
  ext z
  rw [quarticCounterexample]

/-- Pointwise evaluation formula for `quarticCounterexample`. -/
@[simp, grind =]
theorem quarticCounterexample_apply (z : ℂ) :
    quarticCounterexample z = z + (1 / 4 : ℂ) * z ^ 4 := by
  rw [quarticCounterexample]

/-- `quarticCounterexample` belongs to $\mathcal{S}$ by the Noshiro–Warschawski criterion, since
$\mathrm{Re}(f'(z)) = 1 + \mathrm{Re}(z^3) > 0$ on $\mathbb{D}$. -/
theorem isSchlicht_quarticCounterexample : IsSchlicht quarticCounterexample := by
  have hd : ∀ z : ℂ, HasDerivAt quarticCounterexample (1 + z ^ 3) z := by
    intro z
    rw [quarticCounterexample_def]
    have h : HasDerivAt (fun w : ℂ ↦ w + (1 / 4 : ℂ) * w ^ 4)
        (1 + (1 / 4 : ℂ) * ((4 : ℕ) * z ^ (4 - 1) * 1)) z :=
      (hasDerivAt_id z).add (((hasDerivAt_id z).pow 4).const_mul (1 / 4 : ℂ))
    exact h.congr_deriv (by norm_num; ring)
  have hnw : IsNoshiroWarschawski quarticCounterexample := by
    rw [isNoshiroWarschawski_iff_deriv_re_pos, isNormalizedAnalytic_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt
    · simp [quarticCounterexample_apply]
    · simpa using (hd 0).deriv
    · intro z hz
      rw [(hd z).deriv, add_re, one_re]
      have hz3 : ‖z ^ 3‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by norm_num)
      have hre : -(z ^ 3).re ≤ ‖z ^ 3‖ := (neg_le_abs (z ^ 3).re).trans (abs_re_le_norm _)
      linarith
  exact hnw.isSchlicht

/-- Exact Taylor coefficients of `quarticCounterexample` at `0`. -/
theorem taylorCoeffZero_quarticCounterexample (n : ℕ) :
    taylorCoeffZero quarticCounterexample n =
      if n = 1 then 1 else if n = 4 then 1 / 4 else 0 := by
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else if k = 4 then 1 / 4 else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (quarticCounterexample z) := by
    intro z _
    have hfin : HasSum (fun k : ℕ ↦ a k * z ^ k) (∑ k ∈ Finset.range 5, a k * z ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hk5 : 5 ≤ k := Finset.mem_range.not.mp hk |> Nat.le_of_not_lt
        have hk1 : k ≠ 1 := by omega
        have hk4 : k ≠ 4 := by omega
        simp [a, hk1, hk4]
    convert hfin using 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a]
    norm_num
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- `quarticCounterexample` satisfies $a_3 = 0$. -/
theorem taylorCoeffZero_quarticCounterexample_three :
    taylorCoeffZero quarticCounterexample 3 = 0 := by
  rw [taylorCoeffZero_quarticCounterexample]
  norm_num

/-- Counterexample refuting the printed form of `\eqref{eq 27}` (`main.tex` line 573): for
$f(z) = z + \frac{1}{4} z^4 \in \mathcal{S}$ (which has $a_3 = 0$), $H_3(1)(f) = -\frac{1}{16}$
whereas $-\omega_{15}^2 - 4\omega_{11}^3\omega_{15} - 8\omega_{11}^2\omega_{17} =
-\frac{1}{64}$. -/
theorem eq27_counterexample :
    taylorHankelDet quarticCounterexample 3 1 ≠
      -(grunskyCoeff (oddSqrtLift quarticCounterexample) 1 5 ^ 2) -
        4 * grunskyCoeff (oddSqrtLift quarticCounterexample) 1 1 ^ 3 *
          grunskyCoeff (oddSqrtLift quarticCounterexample) 1 5 -
        8 * grunskyCoeff (oddSqrtLift quarticCounterexample) 1 1 ^ 2 *
          grunskyCoeff (oddSqrtLift quarticCounterexample) 1 7 := by
  have hs := isSchlicht_quarticCounterexample
  have ha2 : taylorCoeffZero quarticCounterexample 2 = 0 := by
    rw [taylorCoeffZero_quarticCounterexample]; norm_num
  have ha3 := taylorCoeffZero_quarticCounterexample_three
  have ha4 : taylorCoeffZero quarticCounterexample 4 = 1 / 4 := by
    rw [taylorCoeffZero_quarticCounterexample]; norm_num
  have ha5 : taylorCoeffZero quarticCounterexample 5 = 0 := by
    rw [taylorCoeffZero_quarticCounterexample]; norm_num
  have h11 : grunskyCoeff (oddSqrtLift quarticCounterexample) 1 1 = 0 :=
    a2_zero_grunsky_one_one hs ha2
  have h15 : grunskyCoeff (oddSqrtLift quarticCounterexample) 1 5 = 1 / 8 := by
    have h4 := a3_zero_a4_eq hs ha3
    rw [ha4, h11] at h4
    linear_combination -h4 / 2
  have hdet : taylorHankelDet quarticCounterexample 3 1 = -(1 / 16 : ℂ) := by
    rw [taylorHankelDet_three_one_eq_paper hs, ha2, ha3, ha4, ha5]
    norm_num
  rw [hdet, h11, h15]
  norm_num

/-- Non-vacuity witness $f(z) = z + \frac{1}{4} z^2$ for the hypothesis $a_3 = 0$ with
$a_2 \ne 0$. -/
noncomputable def quadraticWitness (z : ℂ) : ℂ :=
  z + (1 / 4 : ℂ) * z ^ 2

/-- Definitional formula for `quadraticWitness`. -/
theorem quadraticWitness_def : quadraticWitness = fun z : ℂ ↦ z + (1 / 4 : ℂ) * z ^ 2 := by
  ext z
  rw [quadraticWitness]

/-- Pointwise evaluation formula for `quadraticWitness`. -/
@[simp, grind =]
theorem quadraticWitness_apply (z : ℂ) : quadraticWitness z = z + (1 / 4 : ℂ) * z ^ 2 := by
  rw [quadraticWitness]

/-- `quadraticWitness` belongs to $\mathcal{S}$ by the Noshiro–Warschawski criterion. -/
theorem isSchlicht_quadraticWitness : IsSchlicht quadraticWitness := by
  have hd : ∀ z : ℂ, HasDerivAt quadraticWitness (1 + (1 / 2 : ℂ) * z) z := by
    intro z
    rw [quadraticWitness_def]
    have h : HasDerivAt (fun w : ℂ ↦ w + (1 / 4 : ℂ) * w ^ 2)
        (1 + (1 / 4 : ℂ) * ((2 : ℕ) * z ^ (2 - 1) * 1)) z :=
      (hasDerivAt_id z).add (((hasDerivAt_id z).pow 2).const_mul (1 / 4 : ℂ))
    exact h.congr_deriv (by norm_num; ring)
  have hnw : IsNoshiroWarschawski quadraticWitness := by
    rw [isNoshiroWarschawski_iff_deriv_re_pos, isNormalizedAnalytic_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt
    · simp [quadraticWitness_apply]
    · simpa using (hd 0).deriv
    · intro z hz
      rw [(hd z).deriv, add_re, one_re]
      have hhz : ‖(1 / 2 : ℂ) * z‖ < 1 := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        linarith
      have hre : -((1 / 2 : ℂ) * z).re ≤ ‖(1 / 2 : ℂ) * z‖ :=
        (neg_le_abs ((1 / 2 : ℂ) * z).re).trans (abs_re_le_norm _)
      linarith
  exact hnw.isSchlicht

/-- Exact Taylor coefficients of `quadraticWitness` at `0`. -/
theorem taylorCoeffZero_quadraticWitness (n : ℕ) :
    taylorCoeffZero quadraticWitness n = if n = 1 then 1 else if n = 2 then 1 / 4 else 0 := by
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else if k = 2 then 1 / 4 else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (quadraticWitness z) := by
    intro z _
    have hfin : HasSum (fun k : ℕ ↦ a k * z ^ k) (∑ k ∈ Finset.range 3, a k * z ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hk3 : 3 ≤ k := Finset.mem_range.not.mp hk |> Nat.le_of_not_lt
        have hk1 : k ≠ 1 := by omega
        have hk2 : k ≠ 2 := by omega
        simp [a, hk1, hk2]
    convert hfin using 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a]
    norm_num
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- Non-vacuity witness showing there exists $f \in \mathcal{S}$ with $a_2 \ne 0$ and
$a_3 = 0$. -/
theorem exists_isSchlicht_a2_ne_zero_a3_zero :
    ∃ f : ℂ → ℂ, IsSchlicht f ∧ taylorCoeffZero f 2 ≠ 0 ∧ taylorCoeffZero f 3 = 0 := by
  refine ⟨quadraticWitness, isSchlicht_quadraticWitness, ?_, ?_⟩ <;>
    · rw [taylorCoeffZero_quadraticWitness]
      norm_num

end Papers.arxiv_2411_13102
