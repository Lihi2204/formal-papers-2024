module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.Glossary

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Section 7: Symbolic Evaluations for the Numerical Benchmark Tables

This module formalizes the exact symbolic expressions in Section 7 (`\ref{sec:num}`, lines
847–903) of *Exact mean and covariance formulas after diagonal transformations of a multivariate
normal* for the canonical benchmark covariance matrix `S = bivariateCovMatrix 1 1 (1 / 4)` with
`σ_{00} = σ_{11} = 1` and `σ_{01} = 1 / 4`:

1. **Table `\ref{tab:tvn}` (rows 1–14, lines 860–876)**: exact closed-form/series values for both
   off-diagonal `τ_{01}` and diagonal `τ_{00}`.
2. **Table `\ref{tab:bad}` (rows 3, 6, 8, lines 894–896)**: exact high-variance benchmark values for
   `sin(3 x)`, `cosh(5 x / 2)`, and `e^{2 x}`.

## Formalization Notes

* Table `\ref{tab:tvn}` Row 11 (line 870) and Row 13 (lines 874–875) inherit the two typos from
  Table `\ref{tab:t}` (see `Glossary.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Polynomial
open scoped BigOperators NNReal

namespace Papers.arxiv_2407_00240

private lemma section7Cov_00 : section7Cov 0 0 = 1 :=
  section7Cov_zero_zero

private lemma section7Cov_11 : section7Cov 1 1 = 1 :=
  section7Cov_one_one

private lemma section7Cov_01 : section7Cov 0 1 = 1 / 4 :=
  section7Cov_zero_one

/-! ### 1. Table `\ref{tab:tvn}` Symbolic Evaluations (lines 860–876) -/

/-- **Table 2 Row 1** (line 860): `f(x) = sin x` on `section7Cov`. -/
theorem table2_row1_sin :
    transformedCovPair section7Cov 0 1 Real.sin Real.sin =
      Real.exp (-1) * Real.sinh (1 / 4) ∧
    transformedCovPair section7Cov 0 0 Real.sin Real.sin =
      Real.exp (-1) * Real.sinh 1 := by
  refine ⟨?_, ?_⟩
  · rw [table1_row1_sin section7Cov_posSemidef 0 1, section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row1_sin section7Cov_posSemidef 0 0, section7Cov_00]
    norm_num

/-- **Table 2 Row 2** (line 861): `f(x) = cos x` on `section7Cov`. -/
theorem table2_row2_cos :
    transformedCovPair section7Cov 0 1 Real.cos Real.cos =
      Real.exp (-1) * (Real.cosh (1 / 4) - 1) ∧
    transformedCovPair section7Cov 0 0 Real.cos Real.cos =
      Real.exp (-1) * (Real.cosh 1 - 1) := by
  refine ⟨?_, ?_⟩
  · rw [table1_row2_cos section7Cov_posSemidef 0 1, section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row2_cos section7Cov_posSemidef 0 0, section7Cov_00]
    norm_num

/-- **Table 2 Row 3** (line 862): `f(x) = sin(2 x)` (`a = 2`) on `section7Cov`. -/
theorem table2_row3_sin_two :
    transformedCovPair section7Cov 0 1 (fun x ↦ Real.sin (2 * x)) (fun x ↦ Real.sin (2 * x)) =
      Real.exp (-4) * Real.sinh 1 ∧
    transformedCovPair section7Cov 0 0 (fun x ↦ Real.sin (2 * x)) (fun x ↦ Real.sin (2 * x)) =
      Real.exp (-4) * Real.sinh 4 := by
  refine ⟨?_, ?_⟩
  · rw [table1_row3_sin_mul section7Cov_posSemidef 0 1 2, section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row3_sin_mul section7Cov_posSemidef 0 0 2, section7Cov_00]
    norm_num

/-- **Table 2 Row 4** (line 863): `f(x) = cos((1 / 2) * x)` (`a = 1/2`) on `section7Cov`. -/
theorem table2_row4_cos_half :
    transformedCovPair section7Cov 0 1
        (fun x ↦ Real.cos ((1 / 2) * x)) (fun x ↦ Real.cos ((1 / 2) * x)) =
      Real.exp (-(1 / 4)) * (Real.cosh (1 / 16) - 1) ∧
    transformedCovPair section7Cov 0 0
        (fun x ↦ Real.cos ((1 / 2) * x)) (fun x ↦ Real.cos ((1 / 2) * x)) =
      Real.exp (-(1 / 4)) * (Real.cosh (1 / 4) - 1) := by
  refine ⟨?_, ?_⟩
  · rw [table1_row4_cos_mul section7Cov_posSemidef 0 1 (1 / 2), section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row4_cos_mul section7Cov_posSemidef 0 0 (1 / 2), section7Cov_00]
    norm_num

/-- **Table 2 Row 5** (line 864): `f(x) = sinh(1 * x)` (`a = 1`) on `section7Cov`. -/
theorem table2_row5_sinh_one :
    transformedCovPair section7Cov 0 1 (fun x ↦ Real.sinh (1 * x)) (fun x ↦ Real.sinh (1 * x)) =
      Real.exp 1 * Real.sinh (1 / 4) ∧
    transformedCovPair section7Cov 0 0 (fun x ↦ Real.sinh (1 * x)) (fun x ↦ Real.sinh (1 * x)) =
      Real.exp 1 * Real.sinh 1 := by
  refine ⟨?_, ?_⟩
  · rw [table1_row5_sinh_mul section7Cov_posSemidef 0 1 1, section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row5_sinh_mul section7Cov_posSemidef 0 0 1, section7Cov_00]
    norm_num

/-- **Table 2 Row 6** (line 865): `f(x) = cosh((3 / 2) * x)` (`a = 3/2`) on `section7Cov`. -/
theorem table2_row6_cosh_three_halves :
    transformedCovPair section7Cov 0 1
        (fun x ↦ Real.cosh ((3 / 2) * x)) (fun x ↦ Real.cosh ((3 / 2) * x)) =
      Real.exp (9 / 4) * (Real.cosh (9 / 16) - 1) ∧
    transformedCovPair section7Cov 0 0
        (fun x ↦ Real.cosh ((3 / 2) * x)) (fun x ↦ Real.cosh ((3 / 2) * x)) =
      Real.exp (9 / 4) * (Real.cosh (9 / 4) - 1) := by
  refine ⟨?_, ?_⟩
  · rw [table1_row6_cosh_mul section7Cov_posSemidef 0 1 (3 / 2), section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row6_cosh_mul section7Cov_posSemidef 0 0 (3 / 2), section7Cov_00]
    norm_num

/-- **Table 2 Row 7** (line 866): `f(x) = e^x` on `section7Cov`. -/
theorem table2_row7_exp :
    transformedCovPair section7Cov 0 1 Real.exp Real.exp =
      Real.exp 1 * (Real.exp (1 / 4) - 1) ∧
    transformedCovPair section7Cov 0 0 Real.exp Real.exp =
      Real.exp 1 * (Real.exp 1 - 1) := by
  refine ⟨?_, ?_⟩
  · rw [table1_row7_exp section7Cov_posSemidef 0 1, section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row7_exp section7Cov_posSemidef 0 0, section7Cov_00]
    norm_num

/-- **Table 2 Row 8** (line 867): `f(x) = e^{(1/3) x}` (`a = 1/3`) on `section7Cov`. -/
theorem table2_row8_exp_third :
    transformedCovPair section7Cov 0 1
        (fun x ↦ Real.exp ((1 / 3) * x)) (fun x ↦ Real.exp ((1 / 3) * x)) =
      Real.exp (1 / 9) * (Real.exp (1 / 36) - 1) ∧
    transformedCovPair section7Cov 0 0
        (fun x ↦ Real.exp ((1 / 3) * x)) (fun x ↦ Real.exp ((1 / 3) * x)) =
      Real.exp (1 / 9) * (Real.exp (1 / 9) - 1) := by
  refine ⟨?_, ?_⟩
  · rw [table1_row8_exp_mul section7Cov_posSemidef 0 1 (1 / 3), section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row8_exp_mul section7Cov_posSemidef 0 0 (1 / 3), section7Cov_00]
    norm_num

/-- **Table 2 Row 9** (line 868): `f(x) = x^2 / 2!` (`n = 1`) on `section7Cov` yields exact
rationals `τ_{01} = 1 / 32` (`0.03125`) and `τ_{00} = 1 / 2` (`0.5000`). -/
theorem table2_row9_quadratic :
    transformedCovPair section7Cov 0 1
        (fun x ↦ x ^ (2 * 1) / ((2 * 1).factorial : ℝ))
        (fun x ↦ x ^ (2 * 1) / ((2 * 1).factorial : ℝ)) = 1 / 32 ∧
    transformedCovPair section7Cov 0 0
        (fun x ↦ x ^ (2 * 1) / ((2 * 1).factorial : ℝ))
        (fun x ↦ x ^ (2 * 1) / ((2 * 1).factorial : ℝ)) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [table1_row9_even_monomial section7Cov_posSemidef (by rw [section7Cov_00]; norm_num)
      (by rw [section7Cov_11]; norm_num) 1, section7Cov_00, section7Cov_11, section7Cov_01]
    norm_num [Finset.Icc_self]
  · rw [table1_row9_even_monomial section7Cov_posSemidef (by rw [section7Cov_00]; norm_num)
      (by rw [section7Cov_00]; norm_num) 1, section7Cov_00]
    norm_num [Finset.Icc_self]

/-- **Table 2 Row 10** (line 869): `f(x) = x^5 / 5!` (`n = 2`) on `section7Cov` yields exact
rationals `τ_{01} = 187 / 40960` (`≈ 0.004565`) and `τ_{00} = 21 / 320` (`= 0.065625`). -/
theorem table2_row10_quintic :
    transformedCovPair section7Cov 0 1
        (fun x ↦ x ^ (2 * 2 + 1) / ((2 * 2 + 1).factorial : ℝ))
        (fun x ↦ x ^ (2 * 2 + 1) / ((2 * 2 + 1).factorial : ℝ)) = 187 / 40960 ∧
    transformedCovPair section7Cov 0 0
        (fun x ↦ x ^ (2 * 2 + 1) / ((2 * 2 + 1).factorial : ℝ))
        (fun x ↦ x ^ (2 * 2 + 1) / ((2 * 2 + 1).factorial : ℝ)) = 21 / 320 := by
  refine ⟨?_, ?_⟩
  · rw [table1_row10_odd_monomial section7Cov_posSemidef (by rw [section7Cov_00]; norm_num)
      (by rw [section7Cov_11]; norm_num) 2, section7Cov_00, section7Cov_11, section7Cov_01]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  · rw [table1_row10_odd_monomial section7Cov_posSemidef (by rw [section7Cov_00]; norm_num)
      (by rw [section7Cov_00]; norm_num) 2, section7Cov_00]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]

/-- **Table 2 Row 11** (line 870, corrected): `f(x) = (2π)^{-1/2} e^{-x^2/2}` (`a = 1`) on
`section7Cov`. -/
theorem table2_row11_gaussian_pdf :
    transformedCovPair section7Cov 0 1
        (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-(x ^ 2 / (2 * 1))))
        (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-(x ^ 2 / (2 * 1)))) =
      (2 * Real.pi)⁻¹ * ((63 / 16 : ℝ) ^ (-(1 / 2 : ℝ)) - (4 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    transformedCovPair section7Cov 0 0
        (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-(x ^ 2 / (2 * 1))))
        (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-(x ^ 2 / (2 * 1)))) =
      (2 * Real.pi)⁻¹ * ((3 : ℝ) ^ (-(1 / 2 : ℝ)) - (4 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · rw [table1_row11_gaussian_pdf section7Cov_posSemidef 0 1 zero_lt_one,
      section7Cov_00, section7Cov_11, section7Cov_01]
    norm_num
  · rw [table1_row11_gaussian_pdf section7Cov_posSemidef 0 0 zero_lt_one, section7Cov_00]
    norm_num

/-- **Table 2 Row 12** (line 872): `f(x) = χ_{[-1,1]}` on `section7Cov`. -/
theorem table2_row12_indicator_Icc :
    transformedCovPair section7Cov 0 1 (Set.indicator (Set.Icc (-1) 1) 1)
        (Set.indicator (Set.Icc (-1) 1) 1) =
      (Real.pi * Real.exp 1)⁻¹ * ∑' k : ℕ,
        (1 / 4 : ℝ) ^ (2 * (k + 1)) /
          (((2 * (k + 1)).factorial : ℝ) * (2 : ℝ) ^ (2 * k)) *
          (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) ^ 2 ∧
    transformedCovPair section7Cov 0 0 (Set.indicator (Set.Icc (-1) 1) 1)
        (Set.indicator (Set.Icc (-1) 1) 1) =
      TauCeti.Real.erf (1 / Real.sqrt 2) - TauCeti.Real.erf (1 / Real.sqrt 2) ^ 2 := by
  have h := table1_row12_indicator_Icc section7Cov_posSemidef section7Cov_00 section7Cov_11
    (by rw [section7Cov_01]; norm_num)
  rwa [section7Cov_01] at h

/-- **Table 2 Row 13** (lines 874–875, corrected): `f(x) = x · χ_{[-1,1]}` on `section7Cov`. -/
theorem table2_row13_id_mul_indicator_Icc :
    transformedCovPair section7Cov 0 1 (Set.indicator (Set.Icc (-1) 1) id)
        (Set.indicator (Set.Icc (-1) 1) id) =
      (TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1))) ^ 2 *
          (1 / 4) +
        (Real.pi * Real.exp 1)⁻¹ * ∑' k : ℕ,
          (1 / 4 : ℝ) ^ (2 * (k + 1) + 1) /
            (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) *
            (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
              Real.sqrt 2 *
                Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1)))) ^ 2 ∧
    transformedCovPair section7Cov 0 0 (Set.indicator (Set.Icc (-1) 1) id)
        (Set.indicator (Set.Icc (-1) 1) id) =
      TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
  have h := table1_row13_id_mul_indicator_Icc section7Cov_posSemidef section7Cov_00 section7Cov_11
    (by rw [section7Cov_01]; norm_num)
  rwa [section7Cov_01] at h

/-- **Table 2 Row 14** (line 876): `f(x) = Φ(x)` on `section7Cov` yields
`τ_{01} = (2π)⁻¹ arcsin(1 / 8)` and `τ_{00} = 1 / 12`. -/
theorem table2_row14_stdNormalCDF :
    transformedCovPair section7Cov 0 1 (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1)) =
      (2 * Real.pi)⁻¹ * Real.arcsin (1 / 8) ∧
    transformedCovPair section7Cov 0 0 (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1)) =
      1 / 12 := by
  have h := table1_row14_stdNormalCDF section7Cov_posSemidef section7Cov_00 section7Cov_11
    (by rw [section7Cov_01]; norm_num)
  have h8 : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
  rw [section7Cov_01, h8] at h
  exact h

/-! ### 2. Table `\ref{tab:bad}` High-Variance Benchmark Evaluations (lines 894–896) -/

/-- **Table 3 Row 3** (line 894): `f(x) = sin(3 x)` (`a = 3`) on `section7Cov`. -/
theorem table3_row3_sin_three :
    transformedCovPair section7Cov 0 1 (fun x ↦ Real.sin (3 * x)) (fun x ↦ Real.sin (3 * x)) =
      Real.exp (-9) * Real.sinh (9 / 4) ∧
    transformedCovPair section7Cov 0 0 (fun x ↦ Real.sin (3 * x)) (fun x ↦ Real.sin (3 * x)) =
      Real.exp (-9) * Real.sinh 9 := by
  refine ⟨?_, ?_⟩
  · rw [table1_row3_sin_mul section7Cov_posSemidef 0 1 3, section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row3_sin_mul section7Cov_posSemidef 0 0 3, section7Cov_00]
    norm_num

/-- **Table 3 Row 6** (line 895): `f(x) = cosh((5 / 2) * x)` (`a = 5/2`) on `section7Cov`. -/
theorem table3_row6_cosh_five_halves :
    transformedCovPair section7Cov 0 1
        (fun x ↦ Real.cosh ((5 / 2) * x)) (fun x ↦ Real.cosh ((5 / 2) * x)) =
      Real.exp (25 / 4) * (Real.cosh (25 / 16) - 1) ∧
    transformedCovPair section7Cov 0 0
        (fun x ↦ Real.cosh ((5 / 2) * x)) (fun x ↦ Real.cosh ((5 / 2) * x)) =
      Real.exp (25 / 4) * (Real.cosh (25 / 4) - 1) := by
  refine ⟨?_, ?_⟩
  · rw [table1_row6_cosh_mul section7Cov_posSemidef 0 1 (5 / 2), section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row6_cosh_mul section7Cov_posSemidef 0 0 (5 / 2), section7Cov_00]
    norm_num

/-- **Table 3 Row 8** (line 896): `f(x) = e^{2 x}` (`a = 2`) on `section7Cov`. -/
theorem table3_row8_exp_two :
    transformedCovPair section7Cov 0 1
        (fun x ↦ Real.exp (2 * x)) (fun x ↦ Real.exp (2 * x)) =
      Real.exp 4 * (Real.exp 1 - 1) ∧
    transformedCovPair section7Cov 0 0
        (fun x ↦ Real.exp (2 * x)) (fun x ↦ Real.exp (2 * x)) =
      Real.exp 4 * (Real.exp 4 - 1) := by
  refine ⟨?_, ?_⟩
  · rw [table1_row8_exp_mul section7Cov_posSemidef 0 1 2, section7Cov_00, section7Cov_11,
      section7Cov_01]
    norm_num
  · rw [table1_row8_exp_mul section7Cov_posSemidef 0 0 2, section7Cov_00]
    norm_num

end Papers.arxiv_2407_00240
