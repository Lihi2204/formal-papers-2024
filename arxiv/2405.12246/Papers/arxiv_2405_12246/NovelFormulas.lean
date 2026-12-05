module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Ripke, "A Family of New Formulas for
   the Euler-Mascheroni Constant", arXiv:2405.12246 (v1), https://arxiv.org/abs/2405.12246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12246.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Two Novel Formulas for the Euler-Mascheroni Constant

This module formalizes Section 3 of `arXiv:2405.12246v1`, deriving the two primary formulas
for the Euler-Mascheroni constant `γ` from the E-harmonic linearization limits:

* `lim_{n → ∞} (H_n + log (exp (1 / (n + 1)) - 1)) = γ` (from `E(n + 1) - E(n)`),
* `lim_{n → ∞} (H_n + 1 / (2 (n + 1)) - (1 / 2) log (n^2 + n)) = γ` (from `E(n + 1) E(n)`),

together with the asymptotic comparison `(exp (1 / (n + 1)) - 1) ~ 1 / n` and the truncated
formula `lim_{n → ∞} (H_n - (1 / 2) log (n^2 + n)) = γ` obtained by dropping the `1 / (2 (n + 1))`
term.

## Main declarations

* `Papers.arxiv_2405_12246.tendsto_formula_one`: first novel formula
  `lim_{n → ∞} (H_n + log (exp (1 / (n + 1)) - 1)) = γ`.
* `Papers.arxiv_2405_12246.tendsto_exp_inv_add_one_sub_one_mul_nat`: asymptotic comparison
  `lim_{n → ∞} n * (exp (1 / (n + 1)) - 1) = 1`.
* `Papers.arxiv_2405_12246.tendsto_two_mul_formula_two`: unscaled logarithmic product limit
  `lim_{n → ∞} (2 H_n + 1 / (n + 1) - log (n^2 + n)) = 2 γ`.
* `Papers.arxiv_2405_12246.tendsto_formula_two`: second novel formula
  `lim_{n → ∞} (H_n + 1 / (2 (n + 1)) - (1 / 2) log (n^2 + n)) = γ`.
* `Papers.arxiv_2405_12246.tendsto_formula_two_without_leftover`: truncated formula
  `lim_{n → ∞} (H_n - (1 / 2) log (n^2 + n)) = γ`.

## Source correspondence

* `main.tex` (`arXiv:2405.12246v1`):
  * Section 3.1, Equation (1) (lines 108–122): `tendsto_formula_one`.
  * Section 3.1, asymptotic remark `e^{1/(x+1)} - 1 ~ 1/x` (line 123):
    `tendsto_exp_inv_add_one_sub_one_mul_nat`.
  * Section 3.2, unscaled logarithmic limit (line 142): `tendsto_two_mul_formula_two`.
  * Section 3.2, Equation (2) (lines 131–145): `tendsto_formula_two`.
  * Section 3.2, leftover-removed formula (lines 147–169): `tendsto_formula_two_without_leftover`.

## Formalization Notes

None.
-/

public section

open Filter Real
open scoped Topology

namespace Papers.arxiv_2405_12246

/-! ### Subsection 3.1: `E(n + 1) - E(n)` -/

/-- **First novel formula**: `lim_{n → ∞} (H_n + log (exp (1 / (n + 1)) - 1)) = γ`. -/
theorem tendsto_formula_one :
    Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) + Real.log (Real.exp (1 / ((n : ℝ) + 1)) - 1))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hlog :
      Tendsto (fun n : ℕ ↦ Real.log (eHarmonic (n + 1) - eHarmonic n)) atTop
        (𝓝 (Real.log (Real.exp Real.eulerMascheroniConstant))) :=
    (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp tendsto_eHarmonic_succ_sub
  rw [Real.log_exp] at hlog
  refine hlog.congr' ?_
  filter_upwards with n
  have hexp_pos : 0 < Real.exp (1 / ((n : ℝ) + 1)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hdiff : eHarmonic (n + 1) - eHarmonic n =
      eHarmonic n * (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by
    rw [eHarmonic_succ]
    ring
  rw [hdiff, Real.log_mul (eHarmonic_pos n).ne' hexp_pos.ne', log_eHarmonic]

/-- Asymptotic equivalence `exp (1 / (n + 1)) - 1 ~ 1 / n`, expressed as
`lim_{n → ∞} n * (exp (1 / (n + 1)) - 1) = 1`. -/
theorem tendsto_exp_inv_add_one_sub_one_mul_nat :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1)) atTop (𝓝 1) := by
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards with n
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hderiv : HasDerivAt Real.exp 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  rw [hasDerivAt_iff_tendsto_slope] at hderiv
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    filter_upwards with n
    exact one_div_ne_zero (by positivity)
  have hslope :
      Tendsto (fun n : ℕ ↦ (Real.exp (1 / ((n : ℝ) + 1)) - 1) / (1 / ((n : ℝ) + 1)))
        atTop (𝓝 1) := by
    refine (hderiv.comp hinv_tendsto).congr' ?_
    filter_upwards with n
    simp [slope_def_field]
  have hprod := hratio.mul hslope
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards with n
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

/-! ### Subsection 3.2: `E(n + 1) * E(n)` -/

/-- Unscaled logarithmic product limit:
`lim_{n → ∞} (2 H_n + 1 / (n + 1) - log (n^2 + n)) = 2 γ`. -/
theorem tendsto_two_mul_formula_two :
    Tendsto (fun n : ℕ ↦
      2 * (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) - Real.log ((n : ℝ) ^ 2 + n))
      atTop (𝓝 (2 * Real.eulerMascheroniConstant)) := by
  have hlog :
      Tendsto (fun n : ℕ ↦ Real.log (eHarmonic (n + 1) * eHarmonic n / ((n : ℝ) ^ 2 + n)))
        atTop (𝓝 (Real.log (Real.exp (2 * Real.eulerMascheroniConstant)))) :=
    (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp tendsto_eHarmonic_mul_succ_div
  rw [Real.log_exp] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod_ne : eHarmonic (n + 1) * eHarmonic n ≠ 0 :=
    mul_ne_zero (eHarmonic_pos _).ne' (eHarmonic_pos _).ne'
  have hden_ne : (n : ℝ) ^ 2 + n ≠ 0 := by positivity
  rw [Real.log_div hprod_ne hden_ne, Real.log_mul (eHarmonic_pos _).ne' (eHarmonic_pos _).ne',
    log_eHarmonic, log_eHarmonic, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one, one_div]
  ring

/-- **Second novel formula**:
`lim_{n → ∞} (H_n + 1 / (2 (n + 1)) - (1 / 2) log (n^2 + n)) = γ`. -/
theorem tendsto_formula_two :
    Tendsto (fun n : ℕ ↦
      (harmonic n : ℝ) + 1 / (2 * ((n : ℝ) + 1)) - (1 / 2) * Real.log ((n : ℝ) ^ 2 + n))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hhalf := tendsto_const_nhds (x := (1 / 2 : ℝ)).mul tendsto_two_mul_formula_two
  have hlim : (1 / 2 : ℝ) * (2 * Real.eulerMascheroniConstant) = Real.eulerMascheroniConstant := by
    ring
  rw [hlim] at hhalf
  refine hhalf.congr' ?_
  filter_upwards with n
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

/-- Formula obtained by dropping the `1 / (2 (n + 1))` term from the second formula:
`lim_{n → ∞} (H_n - (1 / 2) log (n^2 + n)) = γ`. -/
theorem tendsto_formula_two_without_leftover :
    Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - (1 / 2) * Real.log ((n : ℝ) ^ 2 + n))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hrem : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at hrem
  have hsub := tendsto_formula_two.sub hrem
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards with n
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

end Papers.arxiv_2405_12246
