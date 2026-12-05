module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential and Logarithmic Auxiliary Bounds

This module formalizes the logarithmic and exponential bounds from Section 5 (`section5.tex`)
together with supporting floor-of-logarithm and exponential
Maclaurin auxiliary bounds used in Sections 4 and 6 of Jonatan Gomez, *On the Stieltjes
Approximation Error to the Logarithmic Integral* (`arXiv:2406.12152v4`), under standard Lean
axioms:

* Floor-of-logarithm reciprocal square-root error bounds and `=o[atTop]` asymptotics for
  `1 / √⌊log x⌋` and `1 / √(⌊log x⌋ + 1)` relative to `1 / √(log x)`.
* Exponential Maclaurin series identities, alternating partial-sum inequalities on `(-∞, 0]`
  and `[0, 1]`, and majorant remainder bounds on `[0, 1)` and `(-1, 1)`.
* Quartic and cubic alternating bounds for `log (1 + t)` on `[0, ∞)`, uniform two-sided bounds on
  `log ((n + α) / n)`, and uniform bounds on `(n + 1 / 2) * log (n / (n + α))` and
  `(n / (n + α)) ^ (n + 1 / 2)` for `α ∈ [0, 1]`.

## Main declarations

* `abs_inv_sqrt_natFloor_log_sub_le`, `abs_inv_sqrt_natFloor_log_sub_le_rpow`,
  `abs_inv_sqrt_natFloor_log_add_one_sub_le`: explicit quantitative bounds on
  `|1 / √⌊log x⌋₊ - 1 / √(log x)|` and `|1 / √(⌊log x⌋₊ + 1) - 1 / √(log x)|` for `exp 1 ≤ x`.
* `isLittleO_inv_sqrt_natFloor_log_sub`,
  `isLittleO_inv_sqrt_natFloor_log_add_one_sub`,
  `isLittleO_inv_sqrt_intFloor_log_sub`,
  `isLittleO_inv_sqrt_intFloor_log_add_one_sub`: asymptotic `=o[atTop]` relations comparing
  `1 / √⌊log x⌋` and `1 / √(⌊log x⌋ + 1)` to `1 / √(log x)`.
* `hasSum_pow_div_factorial_exp`, `tsum_pow_div_factorial_eq_exp`: Maclaurin series
  convergence and `tsum` identity for `Real.exp`.
* `sum_pow_div_factorial_le_exp_of_mem_Icc`,
  `sum_odd_taylor_le_exp_of_nonpos`, `exp_le_sum_even_taylor_of_nonpos`:
  truncated exponential Taylor lower and upper bounds on `[0, 1]` and `(-∞, 0]`.
* `exp_le_sum_even_pow_div_factorial_add_rem_of_nonneg`,
  `exp_le_sum_even_pow_div_factorial_add_abs_rem`: auxiliary exponential Taylor-remainder upper
  bounds for `Real.exp x` on `[0, 1)` and `(-1, 1)`.
* `log_one_add_ge_quartic`, `log_one_add_le_cubic`: alternating quartic lower bound
  and cubic upper bound for `log (1 + t)` (`0 ≤ t`).
* `log_add_div_bounds`: uniform two-sided bounds
  `2 * α / (2 * n + α) ≤ log ((n + α) / n) ≤ α / n - α ^ 2 / (2 * n ^ 2) + α ^ 3 / (3 * n ^ 3)`
  (`1 ≤ n`, `0 ≤ α ≤ 1`).
* `add_half_mul_log_div_bounds`, `div_rpow_add_half_bounds`: uniform bounds on
  `(n + 1 / 2) * log (n / (n + α))` and `(n / (n + α)) ^ (n + 1 / 2)` (`1 ≤ n`, `0 ≤ α ≤ 1`).

## Source correspondence

* Section 5 (`section5.tex`):
  * Lemma `\label{lem:log-bounds}` (`\label{eq:log_bounds_formula}`, lines 14–19) →
    `log_add_div_bounds` (via `log_one_add_le_cubic`, together with `log_one_add_ge_quartic`).
  * Lemma `\label{lem:exp-bound}` (`\label{eq:exp_bounds_formula}`, lines 33–38) →
    `add_half_mul_log_div_bounds`, `div_rpow_add_half_bounds`.
* Supporting auxiliary lemmas for Sections 4 and 6 (`section4.tex`, `section6.tex`):
  * Proof of Theorem `\label{thm:sv_main}` (`section6.tex`, lines 171–188) →
    `abs_inv_sqrt_natFloor_log_sub_le`, `abs_inv_sqrt_natFloor_log_sub_le_rpow`,
    `abs_inv_sqrt_natFloor_log_add_one_sub_le`,
    `isLittleO_inv_sqrt_natFloor_log_sub`,
    `isLittleO_inv_sqrt_natFloor_log_add_one_sub`,
    `isLittleO_inv_sqrt_intFloor_log_sub`,
    `isLittleO_inv_sqrt_intFloor_log_add_one_sub`.
  * Exponential Maclaurin series and Taylor bounds →
    `hasSum_pow_div_factorial_exp`, `tsum_pow_div_factorial_eq_exp`,
    `sum_pow_div_factorial_le_exp_of_mem_Icc`,
    `sum_odd_taylor_le_exp_of_nonpos`, `exp_le_sum_even_taylor_of_nonpos`.
  * Auxiliary exponential Taylor-remainder bounds →
    `exp_le_sum_even_pow_div_factorial_add_rem_of_nonneg`,
    `exp_le_sum_even_pow_div_factorial_add_abs_rem`.
-/

public section

namespace Papers.arxiv_2406_12152

open Asymptotics Filter Real Set Topology

/-! ### Floor-of-logarithm reciprocal square-root asymptotics -/

private lemma inv_sqrt_sub_inv_sqrt_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / √a - 1 / √b = (b - a) / (√a * √b * (√a + √b)) := by
  have hsa : 0 < √a := sqrt_pos.mpr ha
  have hsb : 0 < √b := sqrt_pos.mpr hb
  have hsum : 0 < √a + √b := by positivity
  have hdiff : (√b - √a) * (√a + √b) = b - a := by
    calc
      (√b - √a) * (√a + √b) = √b ^ 2 - √a ^ 2 := by ring
      _ = b - a := by rw [sq_sqrt hb.le, sq_sqrt ha.le]
  rw [div_sub_div _ _ hsa.ne' hsb.ne', eq_div_iff (by positivity)]
  calc
    (1 * √b - √a * 1) / (√a * √b) * (√a * √b * (√a + √b))
      = (√b - √a) * (√a + √b) := by
        field_simp [hsa.ne', hsb.ne']
    _ = b - a := hdiff

/-- Quantitative bound on `|1 / √⌊log x⌋₊ - 1 / √(log x)|` for `exp 1 ≤ x`. -/
theorem abs_inv_sqrt_natFloor_log_sub_le {x : ℝ} (hx : exp 1 ≤ x) :
    |1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x)| ≤ 1 / (2 * (⌊log x⌋₊ : ℝ) * √(log x)) := by
  have hx_pos : 0 < x := (exp_pos 1).trans_le hx
  have hlog_ge : 1 ≤ log x := by
    simpa [log_exp] using log_le_log (exp_pos 1) hx
  have hfl_one : 1 ≤ ⌊log x⌋₊ := (Nat.one_le_floor_iff (log x)).mpr hlog_ge
  have ha_ge : (1 : ℝ) ≤ (⌊log x⌋₊ : ℝ) := by exact_mod_cast hfl_one
  have ha_pos : 0 < (⌊log x⌋₊ : ℝ) := by linarith
  have hb_pos : 0 < log x := by linarith
  have ha_le_b : (⌊log x⌋₊ : ℝ) ≤ log x := Nat.floor_le hb_pos.le
  have hb_lt : log x < (⌊log x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (log x)
  rw [inv_sqrt_sub_inv_sqrt_eq ha_pos hb_pos]
  have hnum_nonneg : 0 ≤ log x - (⌊log x⌋₊ : ℝ) := sub_nonneg.mpr ha_le_b
  have hden_pos : 0 < √(⌊log x⌋₊ : ℝ) * √(log x) * (√(⌊log x⌋₊ : ℝ) + √(log x)) := by positivity
  rw [abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
  have hsa_le : √(⌊log x⌋₊ : ℝ) ≤ √(log x) := sqrt_le_sqrt ha_le_b
  have hden_ge : 2 * (⌊log x⌋₊ : ℝ) * √(log x) ≤
      √(⌊log x⌋₊ : ℝ) * √(log x) * (√(⌊log x⌋₊ : ℝ) + √(log x)) := by
    calc
      2 * (⌊log x⌋₊ : ℝ) * √(log x)
        = √(⌊log x⌋₊ : ℝ) * √(log x) * (2 * √(⌊log x⌋₊ : ℝ)) := by
          have hsq : √(⌊log x⌋₊ : ℝ) * √(⌊log x⌋₊ : ℝ) = (⌊log x⌋₊ : ℝ) := mul_self_sqrt ha_pos.le
          calc
            2 * (⌊log x⌋₊ : ℝ) * √(log x)
              = 2 * (√(⌊log x⌋₊ : ℝ) * √(⌊log x⌋₊ : ℝ)) * √(log x) := by rw [hsq]
            _ = √(⌊log x⌋₊ : ℝ) * √(log x) * (2 * √(⌊log x⌋₊ : ℝ)) := by ring
      _ ≤ √(⌊log x⌋₊ : ℝ) * √(log x) * (√(⌊log x⌋₊ : ℝ) + √(log x)) := by
        gcongr
        linarith
  calc
    (log x - (⌊log x⌋₊ : ℝ)) / (√(⌊log x⌋₊ : ℝ) * √(log x) * (√(⌊log x⌋₊ : ℝ) + √(log x)))
      ≤ 1 / (√(⌊log x⌋₊ : ℝ) * √(log x) * (√(⌊log x⌋₊ : ℝ) + √(log x))) := by
        gcongr
        linarith
    _ ≤ 1 / (2 * (⌊log x⌋₊ : ℝ) * √(log x)) :=
      one_div_le_one_div_of_le (by positivity) hden_ge

/-- Global power-of-logarithm bound `|1 / √⌊log x⌋₊ - 1 / √(log x)| ≤ 1 / (log x) ^ (3 / 2)`
for `exp 1 ≤ x`. -/
theorem abs_inv_sqrt_natFloor_log_sub_le_rpow {x : ℝ} (hx : exp 1 ≤ x) :
    |1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x)| ≤ 1 / (log x) ^ ((3 : ℝ) / 2) := by
  have hlog_ge : 1 ≤ log x := by
    simpa [log_exp] using log_le_log (exp_pos 1) hx
  have hb_pos : 0 < log x := by linarith
  have h2fl : log x ≤ 2 * (⌊log x⌋₊ : ℝ) := by
    rcases lt_or_ge (log x) 2 with hlt2 | hge2
    · have hfl_one : 1 ≤ ⌊log x⌋₊ := (Nat.one_le_floor_iff (log x)).mpr hlog_ge
      have ha_ge : (1 : ℝ) ≤ (⌊log x⌋₊ : ℝ) := by exact_mod_cast hfl_one
      linarith
    · have hsub : log x - 1 < (⌊log x⌋₊ : ℝ) := Nat.sub_one_lt_floor (log x)
      linarith
  have hrpow : (log x) ^ ((3 : ℝ) / 2) = log x * √(log x) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, rpow_add hb_pos, rpow_one, sqrt_eq_rpow]
  refine (abs_inv_sqrt_natFloor_log_sub_le hx).trans ?_
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [hrpow]
  gcongr

/-- Quantitative bound on `|1 / √(⌊log x⌋₊ + 1) - 1 / √(log x)|` for `exp 1 ≤ x`. -/
theorem abs_inv_sqrt_natFloor_log_add_one_sub_le {x : ℝ} (hx : exp 1 ≤ x) :
    |1 / √((⌊log x⌋₊ : ℝ) + 1) - 1 / √(log x)| ≤ 1 / (2 * (log x) ^ ((3 : ℝ) / 2)) := by
  have hx_pos : 0 < x := (exp_pos 1).trans_le hx
  have hlog_ge : 1 ≤ log x := by
    simpa [log_exp] using log_le_log (exp_pos 1) hx
  have hb_pos : 0 < log x := by linarith
  have ha_le_b : (⌊log x⌋₊ : ℝ) ≤ log x := Nat.floor_le hb_pos.le
  have hb_lt : log x < (⌊log x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (log x)
  have hc_pos : 0 < (⌊log x⌋₊ : ℝ) + 1 := by linarith
  rw [abs_sub_comm, inv_sqrt_sub_inv_sqrt_eq hb_pos hc_pos]
  have hnum_nonneg : 0 ≤ (⌊log x⌋₊ : ℝ) + 1 - log x := by linarith
  have hden_pos : 0 < √(log x) * √((⌊log x⌋₊ : ℝ) + 1) * (√(log x) + √((⌊log x⌋₊ : ℝ) + 1)) := by
    positivity
  rw [abs_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
  have hsb_le : √(log x) ≤ √((⌊log x⌋₊ : ℝ) + 1) := sqrt_le_sqrt hb_lt.le
  have hrpow : (log x) ^ ((3 : ℝ) / 2) = log x * √(log x) := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, rpow_add hb_pos, rpow_one, sqrt_eq_rpow]
  have hden_ge : 2 * (log x) ^ ((3 : ℝ) / 2) ≤
      √(log x) * √((⌊log x⌋₊ : ℝ) + 1) * (√(log x) + √((⌊log x⌋₊ : ℝ) + 1)) := by
    rw [hrpow]
    have hsq : √(log x) * √(log x) = log x := mul_self_sqrt hb_pos.le
    calc
      2 * (log x * √(log x))
        = √(log x) * √(log x) * (2 * √(log x)) := by
          calc
            2 * (log x * √(log x)) = 2 * ((√(log x) * √(log x)) * √(log x)) := by rw [hsq]
            _ = √(log x) * √(log x) * (2 * √(log x)) := by ring
      _ ≤ √(log x) * √((⌊log x⌋₊ : ℝ) + 1) * (√(log x) + √((⌊log x⌋₊ : ℝ) + 1)) := by
        have h1 : √(log x) * √(log x) ≤ √(log x) * √((⌊log x⌋₊ : ℝ) + 1) := by gcongr
        have h2 : 2 * √(log x) ≤ √(log x) + √((⌊log x⌋₊ : ℝ) + 1) := by linarith
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc
    ((⌊log x⌋₊ : ℝ) + 1 - log x) /
        (√(log x) * √((⌊log x⌋₊ : ℝ) + 1) * (√(log x) + √((⌊log x⌋₊ : ℝ) + 1)))
      ≤ 1 / (√(log x) * √((⌊log x⌋₊ : ℝ) + 1) * (√(log x) + √((⌊log x⌋₊ : ℝ) + 1))) := by
        gcongr
        linarith
    _ ≤ 1 / (2 * (log x) ^ ((3 : ℝ) / 2)) :=
      one_div_le_one_div_of_le (by positivity) hden_ge

/-- The difference `1 / √⌊log x⌋₊ - 1 / √(log x)` is `o(1 / √(log x))` as `x → ∞`. -/
theorem isLittleO_inv_sqrt_natFloor_log_sub :
    (fun x : ℝ ↦ 1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x)) =o[atTop] (fun x : ℝ ↦ 1 / √(log x)) := by
  rw [isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' (a := fun x : ℝ ↦ 1 / log x) ?_ ?_
    · filter_upwards [eventually_ge_atTop (exp 1)] with x hx
      have hlog1 : 1 ≤ log x := by
        simpa [log_exp] using log_le_log (exp_pos 1) hx
      have hlog_pos : 0 < log x := by linarith
      have hs_pos : 0 < √(log x) := sqrt_pos.mpr hlog_pos
      have hrpow : (log x) ^ ((3 : ℝ) / 2) = log x * √(log x) := by
        rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, rpow_add hlog_pos, rpow_one, sqrt_eq_rpow]
      have hdiv_eq : |1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x)| / (1 / √(log x)) =
          |1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x)| * √(log x) := by
        field_simp [hs_pos.ne']
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (one_div_pos.mpr hs_pos), hdiv_eq]
      calc
        |1 / √(⌊log x⌋₊ : ℝ) - 1 / √(log x)| * √(log x)
          ≤ 1 / (log x) ^ ((3 : ℝ) / 2) * √(log x) := by
            gcongr
            exact abs_inv_sqrt_natFloor_log_sub_le_rpow hx
        _ = 1 / log x := by
            rw [hrpow]
            field_simp [hlog_pos.ne', hs_pos.ne']
    · exact tendsto_const_nhds.div_atTop tendsto_log_atTop
  · filter_upwards [eventually_ge_atTop (exp 1)] with x hx hzero
    have hlog1 : 1 ≤ log x := by
      simpa [log_exp] using log_le_log (exp_pos 1) hx
    have hs_pos : 0 < √(log x) := sqrt_pos.mpr (by linarith)
    exact False.elim ((one_div_ne_zero hs_pos.ne') hzero)

/-- The difference `1 / √(⌊log x⌋₊ + 1) - 1 / √(log x)` is `o(1 / √(log x))` as `x → ∞`. -/
theorem isLittleO_inv_sqrt_natFloor_log_add_one_sub :
    (fun x : ℝ ↦ 1 / √((⌊log x⌋₊ : ℝ) + 1) - 1 / √(log x)) =o[atTop]
      (fun x : ℝ ↦ 1 / √(log x)) := by
  rw [isLittleO_iff_tendsto']
  · refine squeeze_zero_norm' (a := fun x : ℝ ↦ 1 / (2 * log x)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (exp 1)] with x hx
      have hlog1 : 1 ≤ log x := by
        simpa [log_exp] using log_le_log (exp_pos 1) hx
      have hlog_pos : 0 < log x := by linarith
      have hs_pos : 0 < √(log x) := sqrt_pos.mpr hlog_pos
      have hrpow : (log x) ^ ((3 : ℝ) / 2) = log x * √(log x) := by
        rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, rpow_add hlog_pos, rpow_one, sqrt_eq_rpow]
      have hdiv_eq : |1 / √((⌊log x⌋₊ : ℝ) + 1) - 1 / √(log x)| / (1 / √(log x)) =
          |1 / √((⌊log x⌋₊ : ℝ) + 1) - 1 / √(log x)| * √(log x) := by
        field_simp [hs_pos.ne']
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (one_div_pos.mpr hs_pos), hdiv_eq]
      calc
        |1 / √((⌊log x⌋₊ : ℝ) + 1) - 1 / √(log x)| * √(log x)
          ≤ 1 / (2 * (log x) ^ ((3 : ℝ) / 2)) * √(log x) := by
            gcongr
            exact abs_inv_sqrt_natFloor_log_add_one_sub_le hx
        _ = 1 / (2 * log x) := by
            rw [hrpow]
            field_simp [hlog_pos.ne', hs_pos.ne']
    · exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num) tendsto_log_atTop)
  · filter_upwards [eventually_ge_atTop (exp 1)] with x hx hzero
    have hlog1 : 1 ≤ log x := by
      simpa [log_exp] using log_le_log (exp_pos 1) hx
    have hs_pos : 0 < √(log x) := sqrt_pos.mpr (by linarith)
    exact False.elim ((one_div_ne_zero hs_pos.ne') hzero)

private lemma cast_intFloor_log_eq_natFloor {x : ℝ} (hx : 1 ≤ x) :
    (⌊log x⌋ : ℝ) = (⌊log x⌋₊ : ℝ) := by
  have hfl : ⌊log x⌋ = (⌊log x⌋₊ : ℤ) :=
    Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le (log_nonneg hx),
        by exact_mod_cast Nat.lt_floor_add_one (log x)⟩
  rw [hfl, Int.cast_natCast]

/-- Integer-floor counterpart: `1 / √⌊log x⌋ - 1 / √(log x)` is `o(1 / √(log x))` as `x → ∞`. -/
theorem isLittleO_inv_sqrt_intFloor_log_sub :
    (fun x : ℝ ↦ 1 / √(⌊log x⌋ : ℝ) - 1 / √(log x)) =o[atTop] (fun x : ℝ ↦ 1 / √(log x)) := by
  refine isLittleO_inv_sqrt_natFloor_log_sub.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [cast_intFloor_log_eq_natFloor hx]

/-- Integer-floor counterpart: `1 / √(⌊log x⌋ + 1) - 1 / √(log x)` is `o(1 / √(log x))`
as `x → ∞`. -/
theorem isLittleO_inv_sqrt_intFloor_log_add_one_sub :
    (fun x : ℝ ↦ 1 / √((⌊log x⌋ : ℝ) + 1) - 1 / √(log x)) =o[atTop]
      (fun x : ℝ ↦ 1 / √(log x)) := by
  refine isLittleO_inv_sqrt_natFloor_log_add_one_sub.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [cast_intFloor_log_eq_natFloor hx]

/-! ### Exponential Maclaurin series and remainder bounds -/

/-- The Maclaurin series `∑ k, x ^ k / k!` converges to `Real.exp x` for every `x : ℝ`. -/
theorem hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Total sum identity `(∑' k, x ^ k / k!) = Real.exp x` for every `x : ℝ`. -/
theorem tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' k : ℕ, x ^ k / (k.factorial : ℝ)) = exp x :=
  (hasSum_pow_div_factorial_exp x).tsum_eq

/-- For `x ∈ [0, 1]` and `m : ℕ`, the degree-`m` Maclaurin polynomial bounds `exp x` from below. -/
theorem sum_pow_div_factorial_le_exp_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), x ^ k / (k.factorial : ℝ)) ≤ exp x := by
  rw [← tsum_pow_div_factorial_eq_exp x]
  refine Summable.sum_le_tsum (Finset.range (m + 1))
    (fun k _ ↦ div_nonneg (pow_nonneg hx0 k) (Nat.cast_nonneg k.factorial)) ?_
  exact Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (pow_nonneg hx0 k) (Nat.cast_nonneg k.factorial))
    (fun k ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 k) (Nat.cast_nonneg k.factorial))
    (hasSum_pow_div_factorial_exp 1).summable

private lemma hasDerivAt_exp_sub_sum_range (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ exp u - ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ))
      (exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)) t := by
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ))
      (∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)) t := by
    induction n with
    | zero =>
      simpa using hasDerivAt_const t (1 : ℝ)
    | succ m ih =>
      have hterm : HasDerivAt (fun u : ℝ ↦ u ^ (m + 1) / ((m + 1).factorial : ℝ))
          (t ^ m / (m.factorial : ℝ)) t := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t := by
          simpa using hasDerivAt_pow (m + 1) t
        refine (hp.div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm]
      have hadd := ih.fun_add hterm
      simpa only [Finset.sum_range_succ] using hadd
  exact (Real.hasDerivAt_exp t).fun_sub hsum

private lemma nonneg_neg_one_pow_mul_exp_sub_sum_of_nonpos :
    ∀ (n : ℕ) {x : ℝ}, x ≤ 0 →
      0 ≤ (-1 : ℝ) ^ n * (exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ))
  | 0, x, _ => by simp [(exp_pos x).le]
  | n + 1, x, hx => by
    let F : ℝ → ℝ := fun u ↦
      (-1 : ℝ) ^ (n + 1) * (exp u - ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ))
    have hderiv : ∀ t, HasDerivAt F
        ((-1 : ℝ) ^ (n + 1) * (exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ))) t :=
      fun t ↦ (hasDerivAt_exp_sub_sum_range n t).const_mul ((-1 : ℝ) ^ (n + 1))
    have hcont : ContinuousOn F (Icc x 0) :=
      fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ F (interior (Icc x 0)) :=
      fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    have hnonpos : ∀ t ∈ interior (Icc x 0), deriv F t ≤ 0 := by
      intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hih := nonneg_neg_one_pow_mul_exp_sub_sum_of_nonpos n ht.2.le
      rw [pow_succ, mul_comm ((-1 : ℝ) ^ n) (-1), mul_assoc, neg_one_mul]
      linarith
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc x 0) hcont hdiff hnonpos
    have hF0 : F 0 = 0 := by
      simp [F, Finset.sum_range_succ']
    have hFx := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    rwa [hF0] at hFx

/-- Alternating Maclaurin lower bound for `exp x` on `(-∞, 0]`: truncating strictly before an
even power `2 * m` (ending at odd degree `2 * m - 1` when `1 ≤ m`) underestimates `exp x`. -/
theorem sum_odd_taylor_le_exp_of_nonpos {x : ℝ} (hx : x ≤ 0) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m), x ^ k / (k.factorial : ℝ)) ≤ exp x := by
  have h := nonneg_neg_one_pow_mul_exp_sub_sum_of_nonpos (2 * m) hx
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  rw [hpow, one_mul] at h
  linarith

/-- Alternating Maclaurin upper bound for `exp x` on `(-∞, 0]`: truncating at an even degree
`2 * m` overestimates `exp x`. -/
theorem exp_le_sum_even_taylor_of_nonpos {x : ℝ} (hx : x ≤ 0) (m : ℕ) :
    exp x ≤ ∑ k ∈ Finset.range (2 * m + 1), x ^ k / (k.factorial : ℝ) := by
  have h := nonneg_neg_one_pow_mul_exp_sub_sum_of_nonpos (2 * m + 1) hx
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
  rw [hpow, neg_one_mul] at h
  linarith

/-- Auxiliary exponential Taylor-remainder upper bound for `Real.exp x` when `0 ≤ x < 1`. -/
theorem exp_le_sum_even_pow_div_factorial_add_rem_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (m : ℕ) :
    exp x ≤ (∑ k ∈ Finset.range (2 * m), x ^ k / (k.factorial : ℝ)) +
      x ^ (2 * m) / ((1 - x) * ((2 * m).factorial : ℝ)) := by
  refine le_of_tendsto (hasSum_pow_div_factorial_exp x).tendsto_sum_nat ?_
  filter_upwards [eventually_ge_atTop (2 * m)] with N hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Finset.sum_range_add]
  have hfac_pos : (0 : ℝ) < (2 * m).factorial := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hgeom_le : ∑ k ∈ Finset.range d, x ^ k ≤ 1 / (1 - x) := by
    rw [geom_sum_eq hx1.ne]
    have heq : (x ^ d - 1) / (x - 1) = (1 - x ^ d) / (1 - x) := by
      have hx_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1.ne
      field_simp [hx_ne, h1x_pos.ne']
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hx0 d]) h1x_pos.le
  have htail_le : ∑ k ∈ Finset.range d, x ^ (2 * m + k) / ((2 * m + k).factorial : ℝ) ≤
      x ^ (2 * m) / ((1 - x) * ((2 * m).factorial : ℝ)) :=
    calc
      ∑ k ∈ Finset.range d, x ^ (2 * m + k) / ((2 * m + k).factorial : ℝ)
        ≤ ∑ k ∈ Finset.range d, x ^ (2 * m) / ((2 * m).factorial : ℝ) * x ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hfac_le : ((2 * m).factorial : ℝ) ≤ ((2 * m + k).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_add_right (2 * m) k)
          calc
            x ^ (2 * m + k) / ((2 * m + k).factorial : ℝ)
              ≤ x ^ (2 * m + k) / ((2 * m).factorial : ℝ) :=
                div_le_div_of_nonneg_left (pow_nonneg hx0 _) hfac_pos hfac_le
            _ = x ^ (2 * m) / ((2 * m).factorial : ℝ) * x ^ k := by
                rw [pow_add]
                ring
      _ = x ^ (2 * m) / ((2 * m).factorial : ℝ) * ∑ k ∈ Finset.range d, x ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ x ^ (2 * m) / ((2 * m).factorial : ℝ) * (1 / (1 - x)) :=
          mul_le_mul_of_nonneg_left hgeom_le (div_nonneg (pow_nonneg hx0 _) hfac_pos.le)
      _ = x ^ (2 * m) / ((1 - x) * ((2 * m).factorial : ℝ)) := by
          field_simp [h1x_pos.ne', hfac_pos.ne']
  linarith

/-- Auxiliary exponential Taylor-remainder upper bound for `Real.exp x` on the symmetric
interval `-1 < x < 1` using `1 - |x|` in the denominator. -/
theorem exp_le_sum_even_pow_div_factorial_add_abs_rem {x : ℝ} (hx_gt : -1 < x) (hx_lt : x < 1)
    (m : ℕ) :
    exp x ≤ (∑ k ∈ Finset.range (2 * m), x ^ k / (k.factorial : ℝ)) +
      x ^ (2 * m) / ((1 - |x|) * ((2 * m).factorial : ℝ)) := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    exact exp_le_sum_even_pow_div_factorial_add_rem_of_nonneg hx0 hx_lt m
  · have heven := exp_le_sum_even_taylor_of_nonpos hx0.le m
    rw [Finset.sum_range_succ] at heven
    have habs_lt : |x| < 1 := abs_lt.mpr ⟨hx_gt, hx_lt⟩
    have h1abs_pos : 0 < 1 - |x| := by linarith
    have h1abs_le : 1 - |x| ≤ 1 := by linarith [abs_nonneg x]
    have hx_even_nonneg : 0 ≤ x ^ (2 * m) := by
      rw [pow_mul]
      positivity
    have hrem : x ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
        x ^ (2 * m) / ((1 - |x|) * ((2 * m).factorial : ℝ)) := by
      have hfac_pos : 0 < ((2 * m).factorial : ℝ) := by positivity
      calc
        x ^ (2 * m) / ((2 * m).factorial : ℝ)
          = x ^ (2 * m) / (1 * ((2 * m).factorial : ℝ)) := by ring
        _ ≤ x ^ (2 * m) / ((1 - |x|) * ((2 * m).factorial : ℝ)) := by
          gcongr
    linarith

/-! ### Logarithmic and exponential-ratio bounds -/

private lemma nonneg_of_hasDerivAt_nonneg_Icc {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf0 : f 0 = 0) (hderiv : ∀ u : ℝ, 0 ≤ u → HasDerivAt f (f' u) u)
    (hf' : ∀ u : ℝ, 0 ≤ u → 0 ≤ f' u) : 0 ≤ f t := by
  have hcont : ContinuousOn f (Icc 0 t) :=
    fun u hu ↦ (hderiv u hu.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc 0 t)) := by
    intro u hu
    rw [interior_Icc] at hu
    exact (hderiv u hu.1.le).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ u ∈ interior (Icc 0 t), 0 ≤ deriv f u := by
    intro u hu
    rw [interior_Icc] at hu
    rw [(hderiv u hu.1.le).deriv]
    exact hf' u hu.1.le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff hnonneg
  have hft := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rwa [hf0] at hft

/-- Alternating quartic Maclaurin lower bound `t - t^2 / 2 + t^3 / 3 - t^4 / 4 ≤ log (1 + t)`
for `0 ≤ t`. -/
theorem log_one_add_ge_quartic {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ log (1 + t) := by
  have h := nonneg_of_hasDerivAt_nonneg_Icc
    (f := fun u ↦ log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4))
    (f' := fun u ↦ u ^ 4 / (1 + u)) ht (by simp)
    (fun u hu ↦ by
      have h1u : 1 + u ≠ 0 := by positivity
      have hlog : HasDerivAt (fun v : ℝ ↦ log (1 + v)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_id' u).const_add 1).log h1u
      have hp1 : HasDerivAt (fun v : ℝ ↦ v) 1 u := hasDerivAt_id' u
      have hp2 := (hasDerivAt_pow 2 u).div_const 2
      have hp3 := (hasDerivAt_pow 3 u).div_const 3
      have hp4 := (hasDerivAt_pow 4 u).div_const 4
      have hpoly : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2 + v ^ 3 / 3 - v ^ 4 / 4)
          (1 - u + u ^ 2 - u ^ 3) u :=
        (((hp1.fun_sub hp2).fun_add hp3).fun_sub hp4).congr_deriv (by norm_num)
      exact (hlog.fun_sub hpoly).congr_deriv (by field_simp [h1u]; ring))
    (fun u hu ↦ by positivity)
  linarith

/-- Alternating cubic Maclaurin upper bound `log (1 + t) ≤ t - t^2 / 2 + t^3 / 3` for `0 ≤ t`. -/
theorem log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  have h := nonneg_of_hasDerivAt_nonneg_Icc
    (f := fun u ↦ (u - u ^ 2 / 2 + u ^ 3 / 3) - log (1 + u))
    (f' := fun u ↦ u ^ 3 / (1 + u)) ht (by simp)
    (fun u hu ↦ by
      have h1u : 1 + u ≠ 0 := by positivity
      have hlog : HasDerivAt (fun v : ℝ ↦ log (1 + v)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_id' u).const_add 1).log h1u
      have hp1 : HasDerivAt (fun v : ℝ ↦ v) 1 u := hasDerivAt_id' u
      have hp2 := (hasDerivAt_pow 2 u).div_const 2
      have hp3 := (hasDerivAt_pow 3 u).div_const 3
      have hpoly : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2 + v ^ 3 / 3) (1 - u + u ^ 2) u :=
        ((hp1.fun_sub hp2).fun_add hp3).congr_deriv (by norm_num)
      exact (hpoly.fun_sub hlog).congr_deriv (by field_simp [h1u]; ring))
    (fun u hu ↦ by positivity)
  linarith

/-- Uniform two-sided bounds on `log ((n + α) / n)` (`section5.tex`,
Lemma `\label{lem:log-bounds}`):
$$\frac{2\alpha}{2n + \alpha} \le \log\left(\frac{n + \alpha}{n}\right) \le
  \frac{\alpha}{n} - \frac{\alpha^2}{2n^2} + \frac{\alpha^3}{3n^3}$$
for all `n ≥ 1` and `0 ≤ α ≤ 1`. -/
theorem log_add_div_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    2 * α / (2 * (n : ℝ) + α) ≤ log (((n : ℝ) + α) / (n : ℝ)) ∧
      log (((n : ℝ) + α) / (n : ℝ)) ≤
        α / (n : ℝ) - α ^ 2 / (2 * (n : ℝ) ^ 2) + α ^ 3 / (3 * (n : ℝ) ^ 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  refine ⟨?_, ?_⟩
  · let x : ℝ := α / (2 * (n : ℝ) + α)
    have h2na_pos : 0 < 2 * (n : ℝ) + α := by linarith
    have hx_nonneg : 0 ≤ x := div_nonneg hα0 h2na_pos.le
    have hx_le : x ≤ 1 / 3 := by
      dsimp [x]
      rw [div_le_iff₀ h2na_pos]
      linarith
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsum := hasSum_log_sub_log_of_abs_lt_one hx_abs
    have h1x_pos : 0 < 1 + x := by linarith
    have h1mx_pos : 0 < 1 - x := by linarith
    have hlog_eq : log (1 + x) - log (1 - x) = log (((n : ℝ) + α) / (n : ℝ)) := by
      rw [← log_div h1x_pos.ne' h1mx_pos.ne']
      congr 1
      dsimp [x]
      field_simp [hn_pos.ne', h2na_pos.ne']
      ring
    rw [hlog_eq] at hsum
    have hterm0 : (fun k : ℕ ↦ (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)) 0 =
        2 * α / (2 * (n : ℝ) + α) := by
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one, x]
      ring
    have hle := hsum.summable.sum_le_tsum {0} fun k _ ↦ by positivity
    rw [hsum.tsum_eq, Finset.sum_singleton] at hle
    exact hterm0 ▸ hle
  · have hdiv_eq : ((n : ℝ) + α) / (n : ℝ) = 1 + α / (n : ℝ) := by
      rw [add_div, div_self hn_pos.ne']
    have hupp := log_one_add_le_cubic (div_nonneg hα0 hn_pos.le)
    have halg : α / (n : ℝ) - (α / (n : ℝ)) ^ 2 / 2 + (α / (n : ℝ)) ^ 3 / 3 =
        α / (n : ℝ) - α ^ 2 / (2 * (n : ℝ) ^ 2) + α ^ 3 / (3 * (n : ℝ) ^ 3) := by
      ring
    rwa [← hdiv_eq, halg] at hupp

/-- Uniform two-sided bounds on `(n + 1 / 2) * log (n / (n + α))` for `1 ≤ n` and
`0 ≤ α ≤ 1`. -/
theorem add_half_mul_log_div_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    -α - α * (1 - α) / (4 * (n : ℝ)) - 1 / (16 * (n : ℝ)) ≤
      ((n : ℝ) + 1 / 2) * log ((n : ℝ) / ((n : ℝ) + α)) ∧
    ((n : ℝ) + 1 / 2) * log ((n : ℝ) / ((n : ℝ) + α)) ≤
      -α - α * (1 - α) / (4 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hna_pos : 0 < (n : ℝ) + α := by linarith
  have hlog_eq : log ((n : ℝ) / ((n : ℝ) + α)) = -log (1 + α / (n : ℝ)) := by
    rw [log_div hn_pos.ne' hna_pos.ne',
      show (1 : ℝ) + α / (n : ℝ) = ((n : ℝ) + α) / (n : ℝ) by field_simp [hn_pos.ne'],
      log_div hna_pos.ne' hn_pos.ne']
    ring
  rw [hlog_eq]
  -- Lower bound on `(n + 1 / 2) * log (1 + α / n)` gives the upper bound on its negation
  have hlow_pos : α + α * (1 - α) / (4 * (n : ℝ)) ≤
      ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ)) := by
    have h1 := le_log_one_add_of_nonneg (show 0 ≤ α / (n : ℝ) by positivity)
    have hmul : ((n : ℝ) + 1 / 2) * (2 * (α / (n : ℝ)) / (α / (n : ℝ) + 2)) ≤
        ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ)) := by gcongr
    have h2na : 2 * (n : ℝ) + α ≠ 0 := by positivity
    have halg : ((n : ℝ) + 1 / 2) * (2 * (α / (n : ℝ)) / (α / (n : ℝ) + 2)) -
        (α + α * (1 - α) / (4 * (n : ℝ))) =
        α * (1 - α) * (2 * (n : ℝ) - α) / (4 * (n : ℝ) * (2 * (n : ℝ) + α)) := by
      field_simp [hn_pos.ne', h2na]
      ring
    have hnn : 0 ≤ α * (1 - α) * (2 * (n : ℝ) - α) / (4 * (n : ℝ) * (2 * (n : ℝ) + α)) :=
      div_nonneg (mul_nonneg (mul_nonneg hα0 (by linarith)) (by linarith)) (by positivity)
    linarith
  -- Upper bound on `(n + 1 / 2) * log (1 + α / n)` via maximizer `u = 1 / 2` of `g`
  have hupp_pos : ((n : ℝ) + 1 / 2) * log (1 + α / (n : ℝ)) ≤
      α + α * (1 - α) / (4 * (n : ℝ)) + 1 / (16 * (n : ℝ)) := by
    let g : ℝ → ℝ := fun u ↦
      ((n : ℝ) + 1 / 2) * log (1 + u / (n : ℝ)) - u - u * (1 - u) / (4 * (n : ℝ))
    have hderiv : ∀ u : ℝ, 0 ≤ u → HasDerivAt g
        ((1 - 2 * u) * ((n : ℝ) - u) / (4 * (n : ℝ) * ((n : ℝ) + u))) u := by
      intro u hu
      have hnu : (n : ℝ) + u ≠ 0 := by positivity
      have h1un : 1 + u / (n : ℝ) ≠ 0 := by positivity
      have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v / (n : ℝ)) (1 / (n : ℝ)) u := by
        simpa using ((hasDerivAt_id' u).div_const (n : ℝ)).const_add 1
      have hlog : HasDerivAt (fun v : ℝ ↦ ((n : ℝ) + 1 / 2) * log (1 + v / (n : ℝ)))
          (((n : ℝ) + 1 / 2) * ((1 / (n : ℝ)) / (1 + u / (n : ℝ)))) u := by
        simpa [mul_comm] using (hlin.log h1un).const_mul ((n : ℝ) + 1 / 2)
      have hquad : HasDerivAt (fun v : ℝ ↦ v * (1 - v) / (4 * (n : ℝ)))
          ((1 - 2 * u) / (4 * (n : ℝ))) u := by
        have hq : HasDerivAt (fun v : ℝ ↦ v - v ^ 2) (1 - 2 * u) u :=
          ((hasDerivAt_id' u).fun_sub (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
        have hfun : (fun v : ℝ ↦ v * (1 - v) / (4 * (n : ℝ))) =
            fun v : ℝ ↦ (v - v ^ 2) / (4 * (n : ℝ)) := by
          ext v; ring
        rw [hfun]
        exact hq.div_const (4 * (n : ℝ))
      exact ((hlog.fun_sub (hasDerivAt_id' u)).fun_sub hquad).congr_deriv
        (by field_simp [hn_pos.ne', hnu, h1un]; ring)
    have hg_le_half : g α ≤ g (1 / 2) := by
      rcases le_total α (1 / 2) with hαh | hαh
      · have hcont : ContinuousOn g (Icc 0 (1 / 2)) :=
          fun u hu ↦ (hderiv u hu.1).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (interior (Icc 0 (1 / 2))) := by
          intro u hu
          rw [interior_Icc] at hu
          exact (hderiv u hu.1.le).differentiableAt.differentiableWithinAt
        have hnn : ∀ u ∈ interior (Icc 0 (1 / 2)), 0 ≤ deriv g u := by
          intro u hu
          rw [interior_Icc] at hu
          rw [(hderiv u hu.1.le).deriv]
          have hu0 : 0 ≤ u := hu.1.le
          exact div_nonneg (mul_nonneg (by linarith [hu.1, hu.2]) (by linarith [hu.1, hu.2]))
            (by positivity)
        exact monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont hdiff hnn
          ⟨hα0, hαh⟩ ⟨by norm_num, le_rfl⟩ hαh
      · have hcont : ContinuousOn g (Icc (1 / 2) 1) :=
          fun u hu ↦ (hderiv u (by linarith [hu.1])).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (interior (Icc (1 / 2) 1)) := by
          intro u hu
          rw [interior_Icc] at hu
          exact (hderiv u (by linarith [hu.1])).differentiableAt.differentiableWithinAt
        have hnp : ∀ u ∈ interior (Icc (1 / 2) 1), deriv g u ≤ 0 := by
          intro u hu
          rw [interior_Icc] at hu
          rw [(hderiv u (by linarith [hu.1])).deriv]
          have hu0 : 0 ≤ u := by linarith [hu.1]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (by linarith [hu.2]))
            (by positivity)
        exact antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) hcont hdiff hnp
          ⟨le_rfl, by norm_num⟩ ⟨hαh, hα1⟩ hαh
    have hcub := log_one_add_le_cubic (show 0 ≤ (1 / 2 : ℝ) / (n : ℝ) by positivity)
    have hg_half : g (1 / 2) ≤ 1 / (16 * (n : ℝ)) := by
      dsimp [g]
      have hmul : ((n : ℝ) + 1 / 2) * log (1 + (1 / 2 : ℝ) / (n : ℝ)) ≤
          ((n : ℝ) + 1 / 2) *
            ((1 / 2 : ℝ) / (n : ℝ) - ((1 / 2 : ℝ) / (n : ℝ)) ^ 2 / 2 +
              ((1 / 2 : ℝ) / (n : ℝ)) ^ 3 / 3) := by gcongr
      have halg : 1 / (16 * (n : ℝ)) -
          (((n : ℝ) + 1 / 2) *
            ((1 / 2 : ℝ) / (n : ℝ) - ((1 / 2 : ℝ) / (n : ℝ)) ^ 2 / 2 +
              ((1 / 2 : ℝ) / (n : ℝ)) ^ 3 / 3) - 1 / 2 -
            1 / 2 * (1 - 1 / 2) / (4 * (n : ℝ))) =
          ((n : ℝ) - 1) / (48 * (n : ℝ) ^ 3) := by
        field_simp [hn_pos.ne']
        ring
      have hnn : 0 ≤ ((n : ℝ) - 1) / (48 * (n : ℝ) ^ 3) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hgα : g α ≤ 1 / (16 * (n : ℝ)) := hg_le_half.trans hg_half
    dsimp [g] at hgα
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Uniform exponential bounds on `(n / (n + α)) ^ (n + 1 / 2)` for `1 ≤ n` and `0 ≤ α ≤ 1`. -/
theorem div_rpow_add_half_bounds {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    exp (-α - α * (1 - α) / (4 * (n : ℝ)) - 1 / (16 * (n : ℝ))) ≤
      ((n : ℝ) / ((n : ℝ) + α)) ^ ((n : ℝ) + 1 / 2) ∧
    ((n : ℝ) / ((n : ℝ) + α)) ^ ((n : ℝ) + 1 / 2) ≤
      exp (-α - α * (1 - α) / (4 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) + α := by linarith
  have hdiv_pos : 0 < (n : ℝ) / ((n : ℝ) + α) := div_pos hn_pos hna_pos
  obtain ⟨hlow, hupp⟩ := add_half_mul_log_div_bounds hn hα0 hα1
  rw [rpow_def_of_pos hdiv_pos, mul_comm (log _)]
  exact ⟨exp_le_exp.mpr hlow, exp_le_exp.mpr hupp⟩

end Papers.arxiv_2406_12152
end
