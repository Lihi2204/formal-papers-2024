module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović, Nikola Tuneski, "Improvements of certain results of the class \mathcal{S} of
univalent functions", arXiv:2411.13102 (v1), https://arxiv.org/abs/2411.13102v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_13102.AuxiliaryMaxima
public import PaperLib.Analysis.UnivalentFunctions.LebedevGrunsky
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import PaperLib.Analysis.UnivalentFunctions.FeketeSzegoUnivalent
public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe

import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Tactic.Positivity

/-!
# Coefficient Difference Bounds for $\mathcal{S}$ (`arXiv:2411.13102`)

Formalization of Theorems 3 and 6 (and the comparison remark following Theorem 6) from Milutin
Obradović and Nikola Tuneski, *Improvements of certain results of the class $\mathcal{S}$ of
univalent functions* (`arXiv:2411.13102v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_13102.taylorCoeffZero_four_sub_grunsky_mul_three`: Lebedev–Grunsky identity
  `a_4 - ω₁₁ * a_3 = 2 * ω₁₅ + 4 * ω₁₁ * ω₁₃ + ω₁₁ ^ 3` for `Complex.IsSchlicht f`.
- `Papers.arxiv_2411_13102.th6_part1`: `‖a_4‖ - ‖a_3‖ < 1.75186` for `f ∈ 𝒮`.
- `Papers.arxiv_2411_13102.th3_coeff_diff`: `‖a_4‖ - ‖a_3‖ ≤ 2.1033299` for `f ∈ 𝒮`.
- `Papers.arxiv_2411_13102.th6_part2`: `‖a_5‖ - ‖a_3‖ ≤ 2 / √7` for odd `f ∈ 𝒮`.
- `Papers.arxiv_2411_13102.th6_part2_lt_remark`,
  `Papers.arxiv_2411_13102.th6_part2_enclosure`: `< 1` and `< 0.7560` comparison bounds with
  `0.7559 < 2 / √7 < 0.7560`.
- `Papers.arxiv_2411_13102.koebeFun_norm_a4_sub_norm_a3`,
  `Papers.arxiv_2411_13102.oddKoebeFunCoeffDiff`,
  `Papers.arxiv_2411_13102.oddKoebeFunCoeffDiff_norm_a5_sub_norm_a3`: intended-domain non-vacuity
  and coefficient-difference witnesses at `Complex.koebeFun` and `z / (1 - z ^ 2)`.
- `Papers.arxiv_2411_13102.quarticCoeffDiffExample`,
  `Papers.arxiv_2411_13102.isSchlicht_quarticCoeffDiffExample`,
  `Papers.arxiv_2411_13102.th6_line626_counterexample`,
  `Papers.arxiv_2411_13102.th6_line628_koebe_counterexample`: genuine-carrier counterexamples to
  two intermediate display typos in the proof of Theorem 6(i).

## Source correspondence

Corresponds to `main.tex`:
-  (lines 269–272): `th3_coeff_diff`.
-  (lines 602–678): `taylorCoeffZero_four_sub_grunsky_mul_three`, `th6_part1`,
  `th6_part2`.
- Remark after  (lines 680–682): `th6_part2_lt_remark`, `th6_part2_enclosure`.

## Formalization Notes

In the proof of (i) in `main.tex`:
- Line 626 drops the factor `2` on `|\omega_{15}|`, writing
  `|\omega_{15}| + 4|\omega_{11}||\omega_{13}| + |\omega_{11}|^3`, which fails for
  `f(z) = z + (1/4) z^4 ∈ 𝒮` (`1/4 > 1/8`; see `th6_line626_counterexample`).
- Line 628 writes `+ |\omega_{13}|^3` in place of `+ |\omega_{11}|^3`, which fails for
  `Complex.koebeFun` (`1 > 0`; see `th6_line628_koebe_counterexample`); line 636 restores the
  intended `F_6(x, y)`.
-/

public section

namespace Papers.arxiv_2411_13102

open Filter Metric Set

/-! ### Theorem 6(i) and Theorem 3: bound on `|a_4| - |a_3|` -/

/-- Repaired Lebedev–Grunsky identity for `a_4 - ω₁₁ * a_3` in terms of the first-column Grunsky
coefficients of `h = Complex.oddSqrtLift f`. -/
theorem taylorCoeffZero_four_sub_grunsky_mul_three {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorCoeffZero f 4 -
        Complex.grunskyCoeff (Complex.oddSqrtLift f) 1 1 * Complex.taylorCoeffZero f 3 =
      2 * Complex.grunskyCoeff (Complex.oddSqrtLift f) 1 5 +
        4 * Complex.grunskyCoeff (Complex.oddSqrtLift f) 1 1 *
          Complex.grunskyCoeff (Complex.oddSqrtLift f) 1 3 +
        Complex.grunskyCoeff (Complex.oddSqrtLift f) 1 1 ^ 3 := by
  have ha3 := Complex.taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf
  have ha4 := Complex.taylorCoeffZero_four_eq_grunsky_oddSqrtLift hf
  have h33 := Complex.grunskyCoeff_three_three_oddSqrtLift hf
  rw [ha4, ha3, h33]
  ring

private lemma two_mul_norm_grunskyCoeff_one_five_le {h : ℂ → ℂ} (hh : Complex.IsSchlicht h) :
    2 * ‖Complex.grunskyCoeff h 1 5‖ ≤
      2 / Real.sqrt 5 *
        Real.sqrt (1 - ‖Complex.grunskyCoeff h 1 1‖ ^ 2 -
          3 * ‖Complex.grunskyCoeff h 1 3‖ ^ 2) := by
  have hcol := Complex.odd_grunsky_col1_le_one hh
  have h5 : (Real.sqrt 5 * ‖Complex.grunskyCoeff h 1 5‖) ^ 2 ≤
      1 - ‖Complex.grunskyCoeff h 1 1‖ ^ 2 - 3 * ‖Complex.grunskyCoeff h 1 3‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖Complex.grunskyCoeff h 1 7‖]
  have hsqrt : Real.sqrt 5 * ‖Complex.grunskyCoeff h 1 5‖ ≤
      Real.sqrt (1 - ‖Complex.grunskyCoeff h 1 1‖ ^ 2 -
        3 * ‖Complex.grunskyCoeff h 1 3‖ ^ 2) :=
    Real.le_sqrt_of_sq_le h5
  have hdiv : ‖Complex.grunskyCoeff h 1 5‖ ≤
      Real.sqrt (1 - ‖Complex.grunskyCoeff h 1 1‖ ^ 2 -
        3 * ‖Complex.grunskyCoeff h 1 3‖ ^ 2) / Real.sqrt 5 :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
  linarith [show 2 / Real.sqrt 5 *
      Real.sqrt (1 - ‖Complex.grunskyCoeff h 1 1‖ ^ 2 -
        3 * ‖Complex.grunskyCoeff h 1 3‖ ^ 2) =
      2 * (Real.sqrt (1 - ‖Complex.grunskyCoeff h 1 1‖ ^ 2 -
        3 * ‖Complex.grunskyCoeff h 1 3‖ ^ 2) / Real.sqrt 5) by ring]

/-- **Theorem 6(i):** for every normalized univalent function `f ∈ 𝒮`,
`|a_4| - |a_3| < 1.75186`. -/
theorem th6_part1 {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 4‖ - ‖Complex.taylorCoeffZero f 3‖ < 1.75186 := by
  set h := Complex.oddSqrtLift f
  have hh : Complex.IsSchlicht h := hf.isSchlicht_oddSqrtLift
  set ω₁₁ := Complex.grunskyCoeff h 1 1
  set ω₁₃ := Complex.grunskyCoeff h 1 3
  set ω₁₅ := Complex.grunskyCoeff h 1 5
  have hcol := Complex.odd_grunsky_col1_le_one hh
  have hx0 : 0 ≤ ‖ω₁₁‖ := norm_nonneg ω₁₁
  have hx1 : ‖ω₁₁‖ ≤ 1 := Complex.norm_grunskyCoeff_one_one_le_one_of_odd hh
  have hy0 : 0 ≤ ‖ω₁₃‖ := norm_nonneg ω₁₃
  have hy : 3 * ‖ω₁₃‖ ^ 2 ≤ 1 - ‖ω₁₁‖ ^ 2 := by
    nlinarith [sq_nonneg ‖ω₁₅‖, sq_nonneg ‖Complex.grunskyCoeff h 1 7‖]
  have hid := taylorCoeffZero_four_sub_grunsky_mul_three hf
  change Complex.taylorCoeffZero f 4 - ω₁₁ * Complex.taylorCoeffZero f 3 =
    2 * ω₁₅ + 4 * ω₁₁ * ω₁₃ + ω₁₁ ^ 3 at hid
  have hmul_le : ‖ω₁₁‖ * ‖Complex.taylorCoeffZero f 3‖ ≤ ‖Complex.taylorCoeffZero f 3‖ := by
    nlinarith [norm_nonneg (Complex.taylorCoeffZero f 3)]
  have hsub_le : ‖Complex.taylorCoeffZero f 4‖ - ‖ω₁₁‖ * ‖Complex.taylorCoeffZero f 3‖ ≤
      ‖Complex.taylorCoeffZero f 4 - ω₁₁ * Complex.taylorCoeffZero f 3‖ := by
    have htri := norm_add_le (Complex.taylorCoeffZero f 4 - ω₁₁ * Complex.taylorCoeffZero f 3)
      (ω₁₁ * Complex.taylorCoeffZero f 3)
    rw [sub_add_cancel, norm_mul] at htri
    linarith
  have hnorm_rhs : ‖2 * ω₁₅ + 4 * ω₁₁ * ω₁₃ + ω₁₁ ^ 3‖ ≤
      2 * ‖ω₁₅‖ + 4 * ‖ω₁₁‖ * ‖ω₁₃‖ + ‖ω₁₁‖ ^ 3 := by
    calc
      ‖2 * ω₁₅ + 4 * ω₁₁ * ω₁₃ + ω₁₁ ^ 3‖
          ≤ ‖2 * ω₁₅ + 4 * ω₁₁ * ω₁₃‖ + ‖ω₁₁ ^ 3‖ := norm_add_le _ _
      _ ≤ (‖2 * ω₁₅‖ + ‖4 * ω₁₁ * ω₁₃‖) + ‖ω₁₁ ^ 3‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = 2 * ‖ω₁₅‖ + 4 * ‖ω₁₁‖ * ‖ω₁₃‖ + ‖ω₁₁‖ ^ 3 := by
        simp only [norm_mul, norm_pow, Complex.norm_ofNat, mul_assoc]
  have hω15 : 2 * ‖ω₁₅‖ ≤
      2 / Real.sqrt 5 * Real.sqrt (1 - ‖ω₁₁‖ ^ 2 - 3 * ‖ω₁₃‖ ^ 2) :=
    two_mul_norm_grunskyCoeff_one_five_le hh
  have hf6 : grunskyAuxF6 ‖ω₁₁‖ ‖ω₁₃‖ < 1.75186 := grunskyAuxF6_lt hx0 hx1 hy0 hy
  rw [grunskyAuxF6_apply] at hf6
  have hdiff_le : ‖Complex.taylorCoeffZero f 4‖ - ‖Complex.taylorCoeffZero f 3‖ ≤
      2 / Real.sqrt 5 * Real.sqrt (1 - ‖ω₁₁‖ ^ 2 - 3 * ‖ω₁₃‖ ^ 2) +
        4 * ‖ω₁₁‖ * ‖ω₁₃‖ + ‖ω₁₁‖ ^ 3 := by
    linarith [congrArg norm hid]
  exact hdiff_le.trans_lt hf6

/-- **Theorem 3 (improved via Theorem 6(i)):** for every `f ∈ 𝒮`,
`|a_4| - |a_3| ≤ 2.1033299`. -/
theorem th3_coeff_diff {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 4‖ - ‖Complex.taylorCoeffZero f 3‖ ≤ 2.1033299 := by
  have h := th6_part1 hf
  linarith

/-! ### Theorem 6(ii) and comparison remark: odd `f ∈ 𝒮` bound on `|a_5| - |a_3|` -/

private lemma grunsky_one_one_eq_zero_of_odd {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (-z) = -f z) :
    Complex.grunskyCoeff (Complex.oddSqrtLift f) 1 1 = 0 := by
  have ha2 : Complex.taylorCoeffZero f 2 = 0 :=
    Complex.taylorCoeffZero_even_eq_zero_of_odd hf.differentiableOn hodd 1
  have hrel := Complex.taylorCoeffZero_two_eq_grunsky_oddSqrtLift hf
  rw [ha2] at hrel
  exact (mul_eq_zero.mp hrel.symm).resolve_left two_ne_zero

/-- **Theorem 6(ii):** for every odd normalized univalent function `f ∈ 𝒮`,
`|a_5| - |a_3| ≤ 2 / √7`. -/
theorem th6_part2 {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (-z) = -f z) :
    ‖Complex.taylorCoeffZero f 5‖ - ‖Complex.taylorCoeffZero f 3‖ ≤ 2 / Real.sqrt 7 := by
  set h := Complex.oddSqrtLift f
  have hh : Complex.IsSchlicht h := hf.isSchlicht_oddSqrtLift
  set ω₁₃ := Complex.grunskyCoeff h 1 3
  set ω₁₇ := Complex.grunskyCoeff h 1 7
  have hω11 : Complex.grunskyCoeff h 1 1 = 0 := grunsky_one_one_eq_zero_of_odd hf hodd
  have ha2 : Complex.taylorCoeffZero f 2 = 0 :=
    Complex.taylorCoeffZero_even_eq_zero_of_odd hf.differentiableOn hodd 1
  have ha3 : Complex.taylorCoeffZero f 3 = 2 * ω₁₃ := by
    have hrel := Complex.taylorCoeffZero_three_eq_grunsky_oddSqrtLift hf
    change Complex.taylorCoeffZero f 3 = 2 * ω₁₃ + 3 * Complex.grunskyCoeff h 1 1 ^ 2 at hrel
    rw [hω11] at hrel
    simpa using hrel
  have ha3_norm : ‖Complex.taylorCoeffZero f 3‖ ≤ 1 := by
    have hfs := Complex.norm_iteratedDeriv_three_div_six_sub_sq_le_one hf
    have h2 : (2 : ℂ)⁻¹ * iteratedDeriv 2 f 0 = 0 := by
      have ht2 := Complex.taylorCoeffZero_def f 2
      rw [ha2, Nat.factorial_two] at ht2
      linear_combination -ht2
    have h3 : (6 : ℂ)⁻¹ * iteratedDeriv 3 f 0 = Complex.taylorCoeffZero f 3 := by
      have ht3 := Complex.taylorCoeffZero_def f 3
      have hfac : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
      rw [ht3, hfac]
      ring
    rwa [h2, zero_pow two_ne_zero, sub_zero, h3] at hfs
  have hω13_le : ‖ω₁₃‖ ≤ 1 / 2 := by
    have h2 : 2 * ‖ω₁₃‖ ≤ 1 := by
      simpa [ha3, norm_mul] using ha3_norm
    linarith
  have ha5 : Complex.taylorCoeffZero f 5 = 2 * ω₁₇ + 3 * ω₁₃ ^ 2 := by
    have hrel5 := Complex.taylorCoeffZero_five_eq_grunsky_oddSqrtLift hf
    have hrel35 := Complex.grunskyCoeff_three_five_oddSqrtLift hf
    change Complex.taylorCoeffZero f 5 =
      2 * Complex.grunskyCoeff h 3 5 +
        8 * Complex.grunskyCoeff h 1 1 * Complex.grunskyCoeff h 3 3 +
        5 * ω₁₃ ^ 2 + 18 * Complex.grunskyCoeff h 1 1 ^ 2 * ω₁₃ +
        (7 / 3 : ℂ) * Complex.grunskyCoeff h 1 1 ^ 4 at hrel5
    change Complex.grunskyCoeff h 3 5 =
      ω₁₇ - Complex.grunskyCoeff h 1 1 * Complex.grunskyCoeff h 3 3 - ω₁₃ ^ 2 +
        (1 / 3 : ℂ) * Complex.grunskyCoeff h 1 1 ^ 4 at hrel35
    rw [hrel5, hrel35, hω11]
    ring
  have hω17_le : 2 * ‖ω₁₇‖ ≤ 2 / Real.sqrt 7 * Real.sqrt (1 - 3 * ‖ω₁₃‖ ^ 2) := by
    have hcol := Complex.odd_grunsky_col1_le_one hh
    have h7 : (Real.sqrt 7 * ‖ω₁₇‖) ^ 2 ≤ 1 - 3 * ‖ω₁₃‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg ‖Complex.grunskyCoeff h 1 1‖,
        sq_nonneg ‖Complex.grunskyCoeff h 1 5‖]
    have hsqrt : Real.sqrt 7 * ‖ω₁₇‖ ≤ Real.sqrt (1 - 3 * ‖ω₁₃‖ ^ 2) :=
      Real.le_sqrt_of_sq_le h7
    have hdiv : ‖ω₁₇‖ ≤ Real.sqrt (1 - 3 * ‖ω₁₃‖ ^ 2) / Real.sqrt 7 :=
      (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    linarith [show 2 / Real.sqrt 7 * Real.sqrt (1 - 3 * ‖ω₁₃‖ ^ 2) =
        2 * (Real.sqrt (1 - 3 * ‖ω₁₃‖ ^ 2) / Real.sqrt 7) by ring]
  have ha3_n : ‖Complex.taylorCoeffZero f 3‖ = 2 * ‖ω₁₃‖ := by
    rw [ha3, norm_mul, Complex.norm_ofNat]
  have hstep1 : ‖Complex.taylorCoeffZero f 5‖ - ‖Complex.taylorCoeffZero f 3‖ ≤
      ‖Complex.taylorCoeffZero f 5‖ - 4 * ‖ω₁₃‖ ^ 2 := by
    have hmul : 2 * ‖ω₁₃‖ * ‖Complex.taylorCoeffZero f 3‖ ≤ ‖Complex.taylorCoeffZero f 3‖ := by
      nlinarith [norm_nonneg (Complex.taylorCoeffZero f 3)]
    rw [ha3_n] at hmul ⊢
    linarith
  have h4sq : ‖4 * ω₁₃ ^ 2‖ = 4 * ‖ω₁₃‖ ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat, norm_pow]
  have hstep2 : ‖Complex.taylorCoeffZero f 5‖ - 4 * ‖ω₁₃‖ ^ 2 ≤
      ‖Complex.taylorCoeffZero f 5 - 4 * ω₁₃ ^ 2‖ := by
    have htri := norm_add_le (Complex.taylorCoeffZero f 5 - 4 * ω₁₃ ^ 2) (4 * ω₁₃ ^ 2)
    rw [sub_add_cancel, h4sq] at htri
    linarith
  have hstep3 : ‖Complex.taylorCoeffZero f 5 - 4 * ω₁₃ ^ 2‖ ≤ 2 * ‖ω₁₇‖ + ‖ω₁₃‖ ^ 2 := by
    have hdiff : Complex.taylorCoeffZero f 5 - 4 * ω₁₃ ^ 2 = 2 * ω₁₇ - ω₁₃ ^ 2 := by
      rw [ha5]
      ring
    rw [hdiff]
    calc
      ‖2 * ω₁₇ - ω₁₃ ^ 2‖ ≤ ‖2 * ω₁₇‖ + ‖ω₁₃ ^ 2‖ := norm_sub_le _ _
      _ = 2 * ‖ω₁₇‖ + ‖ω₁₃‖ ^ 2 := by rw [norm_mul, Complex.norm_ofNat, norm_pow]
  have hopt : 2 / Real.sqrt 7 * Real.sqrt (1 - 3 * ‖ω₁₃‖ ^ 2) + ‖ω₁₃‖ ^ 2 ≤ 2 / Real.sqrt 7 :=
    bound_th6_part2 (norm_nonneg ω₁₃) hω13_le
  linarith

/-- **Remark after Theorem 6(ii):** for every odd `f ∈ 𝒮`, `|a_5| - |a_3| < 1` (improving the
Lecko–Partyka bound). -/
theorem th6_part2_lt_remark {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (-z) = -f z) :
    ‖Complex.taylorCoeffZero f 5‖ - ‖Complex.taylorCoeffZero f 3‖ < 1 := by
  have hle := th6_part2 hf hodd
  have hbounds := two_div_sqrt_seven_bounds
  linarith

/-- Decimal enclosure of the Theorem 6(ii) bound: `0.7559 < 2 / √7 < 0.7560` and hence
`|a_5| - |a_3| < 0.7560` for every odd `f ∈ 𝒮`. -/
theorem th6_part2_enclosure {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (-z) = -f z) :
    (0.7559 : ℝ) < 2 / Real.sqrt 7 ∧ 2 / Real.sqrt 7 < 0.7560 ∧
      ‖Complex.taylorCoeffZero f 5‖ - ‖Complex.taylorCoeffZero f 3‖ < 0.7560 := by
  have hle := th6_part2 hf hodd
  have hbounds := two_div_sqrt_seven_bounds
  exact ⟨hbounds.1, hbounds.2, by linarith⟩

/-! ### Sharpness and intended-domain non-vacuity witnesses -/

/-- Non-vacuity witness at `Complex.koebeFun`: `koebeFun ∈ 𝒮` and `|a_4| - |a_3| = 1`. -/
theorem koebeFun_norm_a4_sub_norm_a3 :
    Complex.IsSchlicht Complex.koebeFun ∧
      ‖Complex.taylorCoeffZero Complex.koebeFun 4‖ -
        ‖Complex.taylorCoeffZero Complex.koebeFun 3‖ = 1 := by
  refine ⟨Complex.isSchlicht_koebeFun, ?_⟩
  have ha3 : Complex.taylorCoeffZero Complex.koebeFun 3 = 3 := by
    simpa using Complex.taylorCoeffZero_koebeFun_succ 2
  have ha4 : Complex.taylorCoeffZero Complex.koebeFun 4 = 4 := by
    simpa using Complex.taylorCoeffZero_koebeFun_succ 3
  rw [ha3, ha4]
  norm_num

/-- The odd Koebe function `z ↦ z / (1 - z ^ 2)` on `ℂ`. -/
noncomputable def oddKoebeFunCoeffDiff (z : ℂ) : ℂ := z / (1 - z ^ 2)

/-- Definitional formula for `oddKoebeFunCoeffDiff`. -/
theorem oddKoebeFunCoeffDiff_def :
    oddKoebeFunCoeffDiff = fun z : ℂ ↦ z / (1 - z ^ 2) := by rfl

/-- Pointwise evaluation formula for `oddKoebeFunCoeffDiff`. -/
@[simp, grind =]
theorem oddKoebeFunCoeffDiff_apply (z : ℂ) :
    oddKoebeFunCoeffDiff z = z / (1 - z ^ 2) := by rfl

/-- `oddKoebeFunCoeffDiff` is an odd function on `ℂ`. -/
theorem oddKoebeFunCoeffDiff_neg (z : ℂ) :
    oddKoebeFunCoeffDiff (-z) = -oddKoebeFunCoeffDiff z := by
  simp only [oddKoebeFunCoeffDiff_apply, neg_sq, neg_div]

private lemma one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 : ℂ) - z ^ 2 ≠ 0 := by
  intro h
  have hnorm : ‖z‖ ^ 2 = 1 := by
    rw [← norm_pow, (sub_eq_zero.mp h).symm, norm_one]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z]

/-- `oddKoebeFunCoeffDiff` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_oddKoebeFunCoeffDiff : Complex.IsSchlicht oddKoebeFunCoeffDiff := by
  have hdiff : DifferentiableOn ℂ oddKoebeFunCoeffDiff (Metric.ball 0 1) := by
    rw [oddKoebeFunCoeffDiff_def]
    exact differentiableOn_id.div
      ((differentiableOn_const 1).sub (differentiableOn_id.pow 2))
      fun z hz ↦ one_sub_sq_ne_zero hz
  have hderiv : deriv oddKoebeFunCoeffDiff 0 = 1 := by
    rw [oddKoebeFunCoeffDiff_def]
    have hden : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (0 : ℂ) 0 := by
      have hp := (hasDerivAt_id (0 : ℂ)).pow 2
      simpa using hp.const_sub (1 : ℂ)
    have hq := (hasDerivAt_id (0 : ℂ)).div hden (by norm_num)
    exact hq.deriv.trans (by norm_num)
  have hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      oddKoebeFunCoeffDiff z ^ 2 = Complex.koebeFun (z ^ 2) := by
    intro z _
    rw [oddKoebeFunCoeffDiff_apply, Complex.koebeFun_apply, div_pow]
  have heq : Set.EqOn oddKoebeFunCoeffDiff (Complex.oddSqrtLift Complex.koebeFun)
      (Metric.ball 0 1) :=
    Complex.isSchlicht_koebeFun.oddSqrtLift_eq_of_sq hdiff hderiv hsq
  exact Complex.isSchlicht_koebeFun.isSchlicht_oddSqrtLift.congr heq.symm

/-- Exact Taylor coefficients of `oddKoebeFunCoeffDiff`: `a_n = 1` for odd `n` and `0` for
even `n`. -/
theorem taylorCoeffZero_oddKoebeFunCoeffDiff (n : ℕ) :
    Complex.taylorCoeffZero oddKoebeFunCoeffDiff n = if Odd n then 1 else 0 := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if Odd m then (1 : ℂ) else 0) * z ^ m)
        (oddKoebeFunCoeffDiff z) := by
    intro z hz
    have hz2 : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
    have hgeom := (hasSum_geometric_of_norm_lt_one hz2).mul_left z
    have hval : z * (1 - z ^ 2)⁻¹ = oddKoebeFunCoeffDiff z := by
      rw [oddKoebeFunCoeffDiff_apply, div_eq_mul_inv]
    rw [hval] at hgeom
    let g : ℕ → ℕ := fun k ↦ 2 * k + 1
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      dsimp [g] at hab
      omega
    have hsupp : ∀ m ∉ Set.range g, (if Odd m then (1 : ℂ) else 0) * z ^ m = 0 := by
      intro m hm
      have hnot : ¬ Odd m := by
        rintro ⟨k, rfl⟩
        exact hm ⟨k, rfl⟩
      simp [hnot]
    refine (hg_inj.hasSum_iff hsupp).mp ?_
    refine hgeom.congr_fun fun k ↦ ?_
    have hodd_k : Odd (g k) := ⟨k, rfl⟩
    rw [Function.comp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hodd_k h, one_mul,
      show g k = 2 * k + 1 from rfl, pow_succ', pow_mul]
  exact Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum n

/-- Non-vacuity and zero-difference witness for Theorem 6(ii) at `oddKoebeFunCoeffDiff`:
`a_3 = 1`, `a_5 = 1`, and `|a_5| - |a_3| = 0`. -/
theorem oddKoebeFunCoeffDiff_norm_a5_sub_norm_a3 :
    Complex.IsSchlicht oddKoebeFunCoeffDiff ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, oddKoebeFunCoeffDiff (-z) = -oddKoebeFunCoeffDiff z) ∧
      Complex.taylorCoeffZero oddKoebeFunCoeffDiff 3 = 1 ∧
      Complex.taylorCoeffZero oddKoebeFunCoeffDiff 5 = 1 ∧
      ‖Complex.taylorCoeffZero oddKoebeFunCoeffDiff 5‖ -
        ‖Complex.taylorCoeffZero oddKoebeFunCoeffDiff 3‖ = 0 := by
  have ha3 : Complex.taylorCoeffZero oddKoebeFunCoeffDiff 3 = 1 := by
    rw [taylorCoeffZero_oddKoebeFunCoeffDiff 3]
    simp [show Odd 3 by decide]
  have ha5 : Complex.taylorCoeffZero oddKoebeFunCoeffDiff 5 = 1 := by
    rw [taylorCoeffZero_oddKoebeFunCoeffDiff 5]
    simp [show Odd 5 by decide]
  refine ⟨isSchlicht_oddKoebeFunCoeffDiff, fun z _ ↦ oddKoebeFunCoeffDiff_neg z,
    ha3, ha5, ?_⟩
  rw [ha3, ha5]
  norm_num

/-! ### Counterexamples to intermediate display typos in the proof of Theorem 6(i) -/

/-- Genuine schlicht polynomial `f(z) = z + (1 / 4) * z ^ 4` refuting the dropped factor `2` in
line 626 of `main.tex`. -/
noncomputable def quarticCoeffDiffExample (z : ℂ) : ℂ := z + (1 / 4 : ℂ) * z ^ 4

/-- Definitional formula for `quarticCoeffDiffExample`. -/
theorem quarticCoeffDiffExample_def :
    quarticCoeffDiffExample = fun z : ℂ ↦ z + (1 / 4 : ℂ) * z ^ 4 := by rfl

/-- Pointwise evaluation formula for `quarticCoeffDiffExample`. -/
@[simp, grind =]
theorem quarticCoeffDiffExample_apply (z : ℂ) :
    quarticCoeffDiffExample z = z + (1 / 4 : ℂ) * z ^ 4 := by rfl

/-- `quarticCoeffDiffExample` belongs to `Complex.IsSchlicht` (via the Noshiro–Warschawski
criterion `Re f'(z) > 0` on `Metric.ball 0 1`). -/
theorem isSchlicht_quarticCoeffDiffExample : Complex.IsSchlicht quarticCoeffDiffExample := by
  have hderiv : ∀ z : ℂ, deriv quarticCoeffDiffExample z = 1 + z ^ 3 := by
    intro z
    rw [quarticCoeffDiffExample_def]
    have hp : HasDerivAt (fun w : ℂ ↦ (1 / 4 : ℂ) * w ^ 4) (z ^ 3) z := by
      have h1 := ((hasDerivAt_id z).pow 4).const_mul (1 / 4 : ℂ)
      refine h1.congr_deriv ?_
      dsimp only [id_eq]
      ring
    exact ((hasDerivAt_id z).add hp).deriv
  have hdiff : DifferentiableOn ℂ quarticCoeffDiffExample (Metric.ball 0 1) := by
    rw [quarticCoeffDiffExample_def]
    exact differentiableOn_id.add ((differentiableOn_id.pow 4).const_mul _)
  have h0 : quarticCoeffDiffExample 0 = 0 := by simp [quarticCoeffDiffExample_apply]
  have hnorm : Complex.IsNormalizedAnalytic quarticCoeffDiffExample :=
    Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, by simp [hderiv 0]⟩
  have hnw : Complex.IsNoshiroWarschawski quarticCoeffDiffExample := by
    refine Complex.isNoshiroWarschawski_iff_deriv_re_pos.mpr ⟨hnorm, fun z hz ↦ ?_⟩
    rw [hderiv z, Complex.add_re, Complex.one_re]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hre : |(z ^ 3).re| ≤ ‖z ^ 3‖ := Complex.abs_re_le_norm (z ^ 3)
    have hpow : ‖z ^ 3‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
    linarith [(abs_le.mp hre).1]
  exact hnw.isSchlicht

/-- Counterexample to line 626 of `main.tex`: at `f(z) = z + (1 / 4) * z ^ 4 ∈ 𝒮`, the RHS with
dropped factor `2` equals `1 / 8`, strictly less than `|2 * ω₁₅ + 4 * ω₁₁ * ω₁₃ + ω₁₁ ^ 3| = 1 / 4`.
-/
theorem th6_line626_counterexample :
    let h := Complex.oddSqrtLift quarticCoeffDiffExample
    let ω₁₁ := Complex.grunskyCoeff h 1 1
    let ω₁₃ := Complex.grunskyCoeff h 1 3
    let ω₁₅ := Complex.grunskyCoeff h 1 5
    Complex.IsSchlicht quarticCoeffDiffExample ∧
      ‖ω₁₅‖ + 4 * ‖ω₁₁‖ * ‖ω₁₃‖ + ‖ω₁₁‖ ^ 3 < ‖2 * ω₁₅ + 4 * ω₁₁ * ω₁₃ + ω₁₁ ^ 3‖ := by
  have hfq := isSchlicht_quarticCoeffDiffExample
  let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 4 then 1 / 4 else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a n * z ^ n) (quarticCoeffDiffExample z) := by
    intro z _
    have hfin : HasSum (fun n : ℕ ↦ a n * z ^ n) (∑ n ∈ Finset.range 5, a n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        have hn5 : 5 ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
        simp [a, show n ≠ 1 by omega, show n ≠ 4 by omega]
    have hval : (∑ n ∈ Finset.range 5, a n * z ^ n) = quarticCoeffDiffExample z := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, a, quarticCoeffDiffExample_apply]
      norm_num
    rwa [hval] at hfin
  have ha2 : Complex.taylorCoeffZero quarticCoeffDiffExample 2 = 0 := by
    simpa [a] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
  have ha3 : Complex.taylorCoeffZero quarticCoeffDiffExample 3 = 0 := by
    simpa [a] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 3
  have ha4 : Complex.taylorCoeffZero quarticCoeffDiffExample 4 = 1 / 4 := by
    simpa [a] using Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum 4
  have hω11 : Complex.grunskyCoeff (Complex.oddSqrtLift quarticCoeffDiffExample) 1 1 = 0 := by
    have hrel := Complex.taylorCoeffZero_two_eq_grunsky_oddSqrtLift hfq
    rw [ha2] at hrel
    exact (mul_eq_zero.mp hrel.symm).resolve_left two_ne_zero
  have hω13 : Complex.grunskyCoeff (Complex.oddSqrtLift quarticCoeffDiffExample) 1 3 = 0 := by
    have hrel := Complex.taylorCoeffZero_three_eq_grunsky_oddSqrtLift hfq
    rw [ha3, hω11] at hrel
    linear_combination -hrel / 2
  have hω33 : Complex.grunskyCoeff (Complex.oddSqrtLift quarticCoeffDiffExample) 3 3 =
      1 / 8 := by
    have hrel := Complex.taylorCoeffZero_four_eq_grunsky_oddSqrtLift hfq
    rw [ha4, hω11, hω13] at hrel
    linear_combination -hrel / 2
  have hω15 : Complex.grunskyCoeff (Complex.oddSqrtLift quarticCoeffDiffExample) 1 5 =
      1 / 8 := by
    have hrel := Complex.grunskyCoeff_three_three_oddSqrtLift hfq
    rw [hω33, hω11, hω13] at hrel
    linear_combination -hrel
  refine ⟨hfq, ?_⟩
  rw [hω11, hω13, hω15]
  norm_num

/-- Counterexample to line 628 of `main.tex`: at `Complex.koebeFun`, the literal RHS with
`+ ‖ω₁₃‖ ^ 3` instead of `+ ‖ω₁₁‖ ^ 3` equals `0`, strictly less than
`‖2 * ω₁₅ + 4 * ω₁₁ * ω₁₃ + ω₁₁ ^ 3‖ = 1`. -/
theorem th6_line628_koebe_counterexample :
    let h := Complex.oddSqrtLift Complex.koebeFun
    let ω₁₁ := Complex.grunskyCoeff h 1 1
    let ω₁₃ := Complex.grunskyCoeff h 1 3
    let ω₁₅ := Complex.grunskyCoeff h 1 5
    2 / Real.sqrt 5 * Real.sqrt (1 - ‖ω₁₁‖ ^ 2 - 3 * ‖ω₁₃‖ ^ 2) +
        4 * ‖ω₁₁‖ * ‖ω₁₃‖ + ‖ω₁₃‖ ^ 3 <
      ‖2 * ω₁₅ + 4 * ω₁₁ * ω₁₃ + ω₁₁ ^ 3‖ := by
  have hk := Complex.isSchlicht_koebeFun
  have ha2 : Complex.taylorCoeffZero Complex.koebeFun 2 = 2 := by
    simpa using Complex.taylorCoeffZero_koebeFun_succ 1
  have ha3 : Complex.taylorCoeffZero Complex.koebeFun 3 = 3 := by
    simpa using Complex.taylorCoeffZero_koebeFun_succ 2
  have ha4 : Complex.taylorCoeffZero Complex.koebeFun 4 = 4 := by
    simpa using Complex.taylorCoeffZero_koebeFun_succ 3
  have hω11 : Complex.grunskyCoeff (Complex.oddSqrtLift Complex.koebeFun) 1 1 = 1 := by
    have hrel := Complex.taylorCoeffZero_two_eq_grunsky_oddSqrtLift hk
    rw [ha2] at hrel
    linear_combination -hrel / 2
  have hω13 : Complex.grunskyCoeff (Complex.oddSqrtLift Complex.koebeFun) 1 3 = 0 := by
    have hrel := Complex.taylorCoeffZero_three_eq_grunsky_oddSqrtLift hk
    rw [ha3, hω11] at hrel
    linear_combination -hrel / 2
  have hω33 : Complex.grunskyCoeff (Complex.oddSqrtLift Complex.koebeFun) 3 3 = 1 / 3 := by
    have hrel := Complex.taylorCoeffZero_four_eq_grunsky_oddSqrtLift hk
    rw [ha4, hω11, hω13] at hrel
    linear_combination -hrel / 2
  have hω15 : Complex.grunskyCoeff (Complex.oddSqrtLift Complex.koebeFun) 1 5 = 0 := by
    have hrel := Complex.grunskyCoeff_three_three_oddSqrtLift hk
    rw [hω33, hω11, hω13] at hrel
    linear_combination -hrel
  dsimp only
  rw [hω11, hω13, hω15]
  norm_num

end Papers.arxiv_2411_13102
