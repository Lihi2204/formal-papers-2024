

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Haruyama, Hiroyuki Takamura, "Blow-up
   of classical solutions of quasilinear wave equations in one space dimension",
   arXiv:2404.06274v2, https://arxiv.org/abs/2404.06274v2, DOI:
   https://doi.org/10.1016/j.nonrwa.2024.104212. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quasilinear 1D Wave Equations: ODE Iteration Lemma and Proof-Step Analysis

Formalization of the Section 3 ordinary differential inequality iteration lemma from Haruyama and
Takamura (*Blow-up of classical solutions of quasilinear wave equations in one space dimension*),
together with verified witnesses for the Section 3 proof-step discrepancies.

1. **Iteration Sequences**: `iterExpA`, `iterExpB`, `iterCoeff`, `exactIterCoeff`, and
   `repairedIterSeries` satisfy their step recurrences, positivity, summability, and
   `exp_le_iterCoeff`.
2. **ODE Iteration & Blow-Up**: `iteration_frame`, `iteration_step_bound`, `iteration_final_est`,
   `not_exists_blowup_functional`, and `not_exists_blowup_functional_of_le`.
3. **Proof-Step Discrepancies**: `paperIterSeries`, `paperIterSeries_two_one`,
   `repairedIterSeries_two_one`, `paper_iterSeries_counterexample`,
   `paper_iterSeries_iterCoeff_counterexample`, and `exp_iterCoeff_step_counterexample`.

## Main declarations

* `Papers.arxiv_2404_06274.iterExpA`, `Papers.arxiv_2404_06274.iterExpB`,
  `Papers.arxiv_2404_06274.iterCoeff`,
  `Papers.arxiv_2404_06274.exactIterCoeff`, `Papers.arxiv_2404_06274.repairedIterSeries`,
  `Papers.arxiv_2404_06274.exp_le_iterCoeff`
* `Papers.arxiv_2404_06274.iteration_frame`, `Papers.arxiv_2404_06274.iteration_step_bound`,
  `Papers.arxiv_2404_06274.iteration_final_est`,
  `Papers.arxiv_2404_06274.not_exists_blowup_functional`,
  `Papers.arxiv_2404_06274.not_exists_blowup_functional_of_le`
* `Papers.arxiv_2404_06274.paperIterSeries`, `Papers.arxiv_2404_06274.paperIterSeries_two_one`,
  `Papers.arxiv_2404_06274.repairedIterSeries_two_one`,
  `Papers.arxiv_2404_06274.repairedIterSeries_eq_paperIterSeries_add`,
  `Papers.arxiv_2404_06274.iterCoeff_ge_counterexample`,
  `Papers.arxiv_2404_06274.paper_iterSeries_counterexample`,
  `Papers.arxiv_2404_06274.paper_iterSeries_iterCoeff_counterexample`,
  `Papers.arxiv_2404_06274.exp_iterCoeff_step_counterexample`

## Source correspondence

* `main.tex` (arXiv:2404.06274): `\label{ineq:H}`,
  `\label{j-step}`, `\label{frame}`, `\label{est:final}`, `\label{condition}`, `\label{conclusion}`.

## Formalization notes

1. `main.tex` Section 3 writes `C_{j+1} ≥ D * C_j^p / (p * a_j + 2)^2`; advancing `\label{j-step}`
   needs `≤`, while the exponential bound uses `≥`. Recursive equality satisfies both, whereas the
   `≥` inequality alone fails `\label{j-step}` (`iterCoeff_ge_counterexample`).
2. `main.tex` Section 3 drops the `+ 1` shift (`p^{2(i+1)}` to `p^{2i}`) in `E`, giving
   `paperIterSeries` (`6 * log 2` at `(2, 1)`) instead of `repairedIterSeries` (`8 * log 2`),
   failing at `k = 4` (`paper_iterSeries_counterexample`).
3. `main.tex` Section 3 states `C_j := exp(p^{j-1} * (log B - E))` as a definition, which violates
   the step inequality at `(p, D, B) = (2, 1, 1)` (`exp_iterCoeff_step_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_06274

open Filter MeasureTheory Set

/-! ### 1. Iteration Exponents, Coefficients, and Series -/

section IterationSeq

/-- Spatial shift exponent `a_{k+1} = (2 / (p - 1)) * (p ^ (k + 1) - 1)` in `\label{j-step}`. -/
def iterExpA (p : ℝ) (k : ℕ) : ℝ := (2 / (p - 1)) * (p ^ (k + 1) - 1)

/-- Definitional unfolding of `iterExpA`. -/
theorem iterExpA_def (p : ℝ) (k : ℕ) : iterExpA p k = (2 / (p - 1)) * (p ^ (k + 1) - 1) := rfl

/-- Evaluation formula for `iterExpA`. -/
@[simp, grind =] theorem iterExpA_apply (p : ℝ) (k : ℕ) :
    iterExpA p k = (2 / (p - 1)) * (p ^ (k + 1) - 1) := rfl

/-- Base value `iterExpA p 0 = 2` for `p ≠ 1`. -/
theorem iterExpA_zero {p : ℝ} (hp : p ≠ 1) : iterExpA p 0 = 2 := by
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp; rw [iterExpA_def]; simp; field_simp [hsub]

/-- Step recurrence `iterExpA p (k + 1) = p * iterExpA p k + 2` for `p ≠ 1`. -/
theorem iterExpA_succ {p : ℝ} (hp : p ≠ 1) (k : ℕ) : iterExpA p (k + 1) = p * iterExpA p k + 2 := by
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [iterExpA_def, iterExpA_def]; field_simp [hsub]; ring

/-- For `1 < p`, `2 ≤ iterExpA p k` for every `k : ℕ`. -/
theorem two_le_iterExpA {p : ℝ} (hp : 1 < p) (k : ℕ) : 2 ≤ iterExpA p k := by
  induction k with | zero => rw [iterExpA_zero hp.ne'] | succ k ih =>
    rw [iterExpA_succ hp.ne']; nlinarith

/-- For `1 < p`, `iterExpA p k` is strictly positive for every `k : ℕ`. -/
theorem iterExpA_pos {p : ℝ} (hp : 1 < p) (k : ℕ) : 0 < iterExpA p k :=
  lt_of_lt_of_le (by norm_num) (two_le_iterExpA hp k)

/-- Upper bound `iterExpA p k < (2 / (p - 1)) * p ^ (k + 1)` for `1 < p`. -/
theorem iterExpA_lt {p : ℝ} (hp : 1 < p) (k : ℕ) : iterExpA p k < (2 / (p - 1)) * p ^ (k + 1) :=
  mul_lt_mul_of_pos_left (sub_lt_self _ zero_lt_one) (div_pos zero_lt_two (sub_pos.mpr hp))

/-- Polynomial time exponent `b_{k+1} = (1 / (p - 1)) * (p ^ k - 1)` in `\label{j-step}`. -/
def iterExpB (p : ℝ) (k : ℕ) : ℝ := (1 / (p - 1)) * (p ^ k - 1)

/-- Definitional unfolding of `iterExpB`. -/
theorem iterExpB_def (p : ℝ) (k : ℕ) : iterExpB p k = (1 / (p - 1)) * (p ^ k - 1) := rfl

/-- Evaluation formula for `iterExpB` in `simp` normal form. -/
@[simp, grind =] theorem iterExpB_apply (p : ℝ) (k : ℕ) :
    iterExpB p k = (p - 1)⁻¹ * (p ^ k - 1) := by rw [iterExpB_def, one_div]

/-- Base value `iterExpB p 0 = 0`. -/
theorem iterExpB_zero (p : ℝ) : iterExpB p 0 = 0 := by simp

/-- Step recurrence `iterExpB p (k + 1) = p * iterExpB p k + 1` for `p ≠ 1`. -/
theorem iterExpB_succ {p : ℝ} (hp : p ≠ 1) (k : ℕ) : iterExpB p (k + 1) = p * iterExpB p k + 1 := by
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [iterExpB_def, iterExpB_def]; field_simp [hsub]; ring

/-- For `1 < p`, `iterExpB p k` is nonnegative for every `k : ℕ`. -/
theorem iterExpB_nonneg {p : ℝ} (hp : 1 < p) (k : ℕ) : 0 ≤ iterExpB p k :=
  mul_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr hp.le)) (sub_nonneg.mpr (one_le_pow₀ hp.le))

/-- For `1 < p`, `iterExpB p (k + 1)` is strictly positive for every `k : ℕ`. -/
theorem iterExpB_succ_pos {p : ℝ} (hp : 1 < p) (k : ℕ) : 0 < iterExpB p (k + 1) := by
  rw [iterExpB_succ hp.ne']; linarith [mul_nonneg (zero_le_one.trans hp.le) (iterExpB_nonneg hp k)]

/-- Recursive lower-bound coefficient `C_{k+1}` using `(p * a_k + 2)^2`. -/
def iterCoeff (p D B : ℝ) : ℕ → ℝ
  | 0 => B
  | k + 1 => D * (iterCoeff p D B k) ^ p / ((p * iterExpA p k + 2) ^ 2)

/-- Definitional characterization of `iterCoeff`. -/
theorem iterCoeff_def (p D B : ℝ) (k : ℕ) :
    iterCoeff p D B k =
      Nat.rec B (fun m cm ↦ D * cm ^ p / ((p * iterExpA p m + 2) ^ 2)) k := by
  induction k with | zero => rfl | succ k ih => simp [iterCoeff, ih]

/-- Base value of `iterCoeff` at `0`. -/
@[simp, grind =] theorem iterCoeff_zero (p D B : ℝ) : iterCoeff p D B 0 = B := rfl

/-- Step recurrence of `iterCoeff` at `k + 1`. -/
@[grind =] theorem iterCoeff_succ (p D B : ℝ) (k : ℕ) :
    iterCoeff p D B (k + 1) = D * (iterCoeff p D B k) ^ p / ((p * iterExpA p k + 2) ^ 2) := rfl

/-- Positivity of `iterCoeff p D B k` when `1 < p`, `0 < D`, and `0 < B`. -/
theorem iterCoeff_pos {p D B : ℝ} (hp : 1 < p) (hD : 0 < D) (hB : 0 < B) (k : ℕ) :
    0 < iterCoeff p D B k := by
  induction k with | zero => exact hB | succ k ih =>
    rw [iterCoeff_succ, ← iterExpA_succ hp.ne']
    exact div_pos (mul_pos hD (Real.rpow_pos_of_pos ih p)) (sq_pos_of_pos (iterExpA_pos hp (k + 1)))

/-- Nonnegativity of `iterCoeff p D B k` when `0 ≤ D` and `0 ≤ B`. -/
theorem iterCoeff_nonneg {p D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (k : ℕ) : 0 ≤ iterCoeff p D B k := by
  induction k with | zero => exact hB | succ k ih =>
    rw [iterCoeff_succ]; exact div_nonneg (mul_nonneg hD (Real.rpow_nonneg ih p)) (sq_nonneg _)

/-- Exact recursive coefficient `C_{k+1}` using `(p * a_k + 1) * (p * a_k + 2)`. -/
def exactIterCoeff (p D B : ℝ) : ℕ → ℝ
  | 0 => B
  | k + 1 => D * (exactIterCoeff p D B k) ^ p / ((p * iterExpA p k + 1) * (p * iterExpA p k + 2))

/-- Definitional characterization of `exactIterCoeff`. -/
theorem exactIterCoeff_def (p D B : ℝ) (k : ℕ) :
    exactIterCoeff p D B k =
      Nat.rec B (fun m cm ↦ D * cm ^ p / ((p * iterExpA p m + 1) * (p * iterExpA p m + 2))) k := by
  induction k with | zero => rfl | succ k ih => simp [exactIterCoeff, ih]

/-- Base value of `exactIterCoeff` at `0`. -/
@[simp, grind =] theorem exactIterCoeff_zero (p D B : ℝ) : exactIterCoeff p D B 0 = B := rfl

/-- Step recurrence of `exactIterCoeff` at `k + 1`. -/
@[grind =] theorem exactIterCoeff_succ (p D B : ℝ) (k : ℕ) :
    exactIterCoeff p D B (k + 1) =
      D * (exactIterCoeff p D B k) ^ p / ((p * iterExpA p k + 1) * (p * iterExpA p k + 2)) := rfl

/-- Positivity of `exactIterCoeff p D B k` when `1 < p`, `0 < D`, and `0 < B`. -/
theorem exactIterCoeff_pos {p D B : ℝ} (hp : 1 < p) (hD : 0 < D) (hB : 0 < B) (k : ℕ) :
    0 < exactIterCoeff p D B k := by
  induction k with | zero => exact hB | succ k ih =>
    rw [exactIterCoeff_succ]
    have ha : 0 < p * iterExpA p k + 2 := by
      rw [← iterExpA_succ hp.ne']; exact iterExpA_pos hp (k + 1)
    exact div_pos (mul_pos hD (Real.rpow_pos_of_pos ih p))
      (mul_pos (by linarith [mul_pos (zero_lt_one.trans hp) (iterExpA_pos hp k)]) ha)

/-- Comparison `iterCoeff p D B k ≤ exactIterCoeff p D B k` for `1 < p`, `0 ≤ D`, `0 ≤ B`. -/
theorem iterCoeff_le_exactIterCoeff {p D B : ℝ} (hp : 1 < p) (hD : 0 ≤ D) (hB : 0 ≤ B) (k : ℕ) :
    iterCoeff p D B k ≤ exactIterCoeff p D B k := by
  induction k with | zero => exact le_rfl | succ k ih =>
    rw [iterCoeff_succ, exactIterCoeff_succ]
    have hnum := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (iterCoeff_nonneg hD hB k) ih (zero_le_one.trans hp.le)) hD
    have ha2 : 0 < p * iterExpA p k + 2 := by
      rw [← iterExpA_succ hp.ne']; exact iterExpA_pos hp (k + 1)
    have hden : (p * iterExpA p k + 1) * (p * iterExpA p k + 2) ≤ (p * iterExpA p k + 2) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) ha2.le
    exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans (div_le_div_of_nonneg_left
      (mul_nonneg hD (Real.rpow_nonneg ((iterCoeff_nonneg hD hB k).trans ih) p))
      (mul_pos (by linarith [mul_pos (zero_lt_one.trans hp) (iterExpA_pos hp k)]) ha2) hden)

/-- Repaired infinite series `E` using the shifted exponent `p ^ (2 * (m + 2))` from line 545. -/
def repairedIterSeries (p D : ℝ) : ℝ :=
  ∑' m : ℕ, (p⁻¹) ^ (m + 1) * (Real.log (p ^ (2 * (m + 2))) + |Real.log (D * (p - 1) ^ 2 / 4)|)

/-- Definitional unfolding of `repairedIterSeries`. -/
theorem repairedIterSeries_def (p D : ℝ) :
    repairedIterSeries p D = ∑' m : ℕ,
      (p⁻¹) ^ (m + 1) * (Real.log (p ^ (2 * (m + 2))) + |Real.log (D * (p - 1) ^ 2 / 4)|) := rfl

/-- Evaluation formula for `repairedIterSeries` in `simp` normal form. -/
@[simp, grind =] theorem repairedIterSeries_apply (p D : ℝ) :
    repairedIterSeries p D = ∑' m : ℕ,
      (p ^ (m + 1))⁻¹ * (2 * ((m : ℝ) + 2) * Real.log p + |Real.log (D * (p - 1) ^ 2 / 4)|) := by
  rw [repairedIterSeries_def]; refine tsum_congr fun m ↦ ?_; simp [Real.log_pow]

private lemma hasSum_linear_mul_inv_pow {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    HasSum (fun m : ℕ ↦ (p⁻¹) ^ (m + 1) * (a * (m : ℝ) + b)) (a / (p - 1) ^ 2 + b / (p - 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'; have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hr_nn : 0 ≤ p⁻¹ := inv_nonneg.mpr (zero_le_one.trans hp.le)
  have hr_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hr_norm : ‖p⁻¹‖ < 1 := by rw [Real.norm_of_nonneg hr_nn]; exact hr_lt
  have h1 : HasSum (fun m : ℕ ↦ (m : ℝ) * (p⁻¹) ^ m) (p⁻¹ / (1 - p⁻¹) ^ 2) := by
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm).hasSum
    simp only [pow_one] at hs; rwa [tsum_coe_mul_geometric_of_norm_lt_one hr_norm] at hs
  have h2 : HasSum (fun m : ℕ ↦ (p⁻¹) ^ m) (1 - p⁻¹)⁻¹ := by
    have hs := (summable_geometric_of_lt_one hr_nn hr_lt).hasSum
    rwa [tsum_geometric_of_lt_one hr_nn hr_lt] at hs
  have ha : HasSum (fun m : ℕ ↦ (p⁻¹) ^ (m + 1) * (a * (m : ℝ))) (a / (p - 1) ^ 2) := by
    have hm : HasSum (fun m : ℕ ↦ (p⁻¹) ^ (m + 1) * (a * (m : ℝ)))
        (p⁻¹ * a * (p⁻¹ / (1 - p⁻¹) ^ 2)) :=
      (h1.mul_left (p⁻¹ * a)).congr_fun fun m ↦ by rw [pow_succ]; ring
    convert hm using 1; field_simp [hp0, hsub]
  have hb : HasSum (fun m : ℕ ↦ (p⁻¹) ^ (m + 1) * b) (b / (p - 1)) := by
    have hm : HasSum (fun m : ℕ ↦ (p⁻¹) ^ (m + 1) * b) (p⁻¹ * b * (1 - p⁻¹)⁻¹) :=
      (h2.mul_left (p⁻¹ * b)).congr_fun fun m ↦ by rw [pow_succ]; ring
    convert hm using 1; field_simp [hp0, hsub]
  exact (ha.add hb).congr_fun fun m ↦ by ring

/-- Summability of the defining series of `repairedIterSeries` for `1 < p`. -/
theorem summable_repairedIterSeries {p : ℝ} (hp : 1 < p) (D : ℝ) :
    Summable fun m : ℕ ↦
      (p⁻¹) ^ (m + 1) * (Real.log (p ^ (2 * (m + 2))) + |Real.log (D * (p - 1) ^ 2 / 4)|) := by
  refine (hasSum_linear_mul_inv_pow hp (2 * Real.log p)
    (4 * Real.log p + |Real.log (D * (p - 1) ^ 2 / 4)|)).summable.congr fun m ↦ ?_
  rw [Real.log_pow]; push_cast; ring

/-- Nonnegativity of `repairedIterSeries p D` for `1 < p`. -/
theorem repairedIterSeries_nonneg {p : ℝ} (hp : 1 < p) (D : ℝ) : 0 ≤ repairedIterSeries p D := by
  rw [repairedIterSeries_def]
  exact tsum_nonneg fun m ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hp.le)) _)
    (add_nonneg (Real.log_nonneg (one_le_pow₀ hp.le)) (abs_nonneg _))

/-- Closed-form sum for `repairedIterSeries p D` when `1 < p`. -/
theorem repairedIterSeries_eq {p : ℝ} (hp : 1 < p) (D : ℝ) :
    repairedIterSeries p D = 2 * Real.log p / (p - 1) ^ 2 +
      (4 * Real.log p + |Real.log (D * (p - 1) ^ 2 / 4)|) / (p - 1) := by
  rw [repairedIterSeries_def]
  refine (hasSum_linear_mul_inv_pow hp (2 * Real.log p)
    (4 * Real.log p + |Real.log (D * (p - 1) ^ 2 / 4)|)).congr_fun (fun m ↦ ?_) |>.tsum_eq
  rw [Real.log_pow]; push_cast; ring

/-- Repaired inductive lower bound: `exp (p ^ k * (log B - E)) ≤ iterCoeff p D B k`. -/
theorem exp_le_iterCoeff {p D B : ℝ} (hp : 1 < p) (hD : 0 < D) (hB : 0 < B) (k : ℕ) :
    Real.exp (p ^ k * (Real.log B - repairedIterSeries p D)) ≤ iterCoeff p D B k := by
  let u : ℕ → ℝ := fun m ↦
    (p⁻¹) ^ (m + 1) * (Real.log (p ^ (2 * (m + 2))) + |Real.log (D * (p - 1) ^ 2 / 4)|)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlog_ind : ∀ m : ℕ,
      p ^ m * (Real.log B - ∑ i ∈ Finset.range m, u i) ≤ Real.log (iterCoeff p D B m) := by
    intro m; induction m with | zero => simp | succ m ih =>
      have hCm := iterCoeff_pos hp hD hB m; have ha_pos := iterExpA_pos hp (m + 1)
      have hsq : (iterExpA p (m + 1)) ^ 2 < 4 * p ^ (2 * (m + 2)) / (p - 1) ^ 2 := by
        convert pow_lt_pow_left₀ (iterExpA_lt hp (m + 1)) ha_pos.le two_ne_zero using 1
        rw [mul_pow, div_pow, ← pow_mul, mul_comm (m + 2) 2]; ring
      have hinv : (p - 1) ^ 2 / (4 * p ^ (2 * (m + 2))) ≤ ((iterExpA p (m + 1)) ^ 2)⁻¹ := by
        rw [← inv_div (4 * p ^ (2 * (m + 2))) ((p - 1) ^ 2)]
        exact inv_anti₀ (sq_pos_of_pos ha_pos) hsq.le
      have hstep : (D * (p - 1) ^ 2 / 4) / p ^ (2 * (m + 2)) * (iterCoeff p D B m) ^ p ≤
          iterCoeff p D B (m + 1) := by
        rw [iterCoeff_succ, ← iterExpA_succ hp.ne', div_eq_mul_inv]
        convert mul_le_mul_of_nonneg_left hinv
          (mul_pos hD (Real.rpow_pos_of_pos hCm p)).le using 1 <;> ring
      have hlog_step := Real.log_le_log (by positivity) hstep
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hCm p).ne',
        Real.log_div (by positivity) (pow_pos hp0 _).ne', Real.log_rpow hCm] at hlog_step
      have habs := neg_abs_le (Real.log (D * (p - 1) ^ 2 / 4))
      have hu_m : p ^ (m + 1) * u m =
          Real.log (p ^ (2 * (m + 2))) + |Real.log (D * (p - 1) ^ 2 / 4)| := by
        dsimp [u]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow, one_mul]
      have hih_mul : p ^ (m + 1) * (Real.log B - ∑ i ∈ Finset.range m, u i) ≤
          p * Real.log (iterCoeff p D B m) := by
        rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih hp0.le
      rw [Finset.sum_range_succ]; linarith
  have hsum_le : ∑ i ∈ Finset.range k, u i ≤ repairedIterSeries p D := by
    rw [repairedIterSeries_def]
    exact (summable_repairedIterSeries hp D).sum_le_tsum (Finset.range k) fun m _hm ↦
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hp0.le) _)
        (add_nonneg (Real.log_nonneg (one_le_pow₀ hp.le)) (abs_nonneg _))
  exact (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (sub_le_sub_left hsum_le _)
    (pow_nonneg hp0.le k)).trans (hlog_ind k))).trans_eq (Real.exp_log (iterCoeff_pos hp hD hB k))

end IterationSeq

/-! ### 2. ODE Iteration Frame and Blow-Up Theorem -/

section ODEIteration

private lemma integral_eq_sub_on_Ico {F F' : ℝ → ℝ} {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbT : b < T) (hF_cont : ContinuousOn F (Set.Ico 0 T))
    (hF'_cont : ContinuousOn F' (Set.Ico 0 T))
    (hF_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt F (F' t) (Set.Ico 0 T) t) :
    ∫ u in a..b, F' u = F b - F a := by
  have hsub : Set.Icc a b ⊆ Set.Ico 0 T := fun x hx ↦ ⟨ha.trans hx.1, lt_of_le_of_lt hx.2 hbT⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hF_cont.mono hsub)
    (fun x hx ↦ ?_) ((hF'_cont.mono hsub).intervalIntegrable_of_Icc hab)
  have hx_in : x ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt ha hx.1, lt_trans hx.2 hbT⟩
  exact (hF_deriv x (Set.Ioo_subset_Ico_self hx_in)).hasDerivAt (Ico_mem_nhds hx_in.1 hx_in.2)

private lemma continuousOn_time_rpow_mul_H_pow {p σ₁ t T : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁)
    (htT : t < T) {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Ico 0 T)) :
    ContinuousOn (fun τ : ℝ ↦ τ ^ (1 - 2 * p) * H τ ^ p) (Set.Icc σ₁ t) :=
  (ContinuousOn.rpow_const continuousOn_id fun _ (hτ : _ ∈ Set.Icc σ₁ t) ↦
    Or.inl (lt_of_lt_of_le hσ₁ hτ.1).ne').mul
    ((hH_cont.mono fun _ (hτ : _ ∈ Set.Icc σ₁ t) ↦
      ⟨hσ₁.le.trans hτ.1, lt_of_le_of_lt hτ.2 htT⟩).rpow_const
      fun _ _ ↦ Or.inr (zero_le_one.trans hp.le))

private lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) : ContinuousOn (fun s ↦ ∫ τ in a..s, g τ) (Set.Icc a b) :=
  Set.uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval
    (Set.uIcc_of_le hab ▸ hg.integrableOn_Icc)

private lemma deriv_nonneg_on_Ico {H' H'' : ℝ → ℝ} {T : ℝ}
    (hH'_cont : ContinuousOn H' (Set.Ico 0 T)) (hH''_cont : ContinuousOn H'' (Set.Ico 0 T))
    (hH'_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H' (H'' t) (Set.Ico 0 T) t)
    (hH'0 : H' 0 = 0) (hH''_nonneg : ∀ t ∈ Set.Ico 0 T, 0 ≤ H'' t) :
    ∀ t ∈ Set.Ico 0 T, 0 ≤ H' t := fun t ht ↦ by
  have hftc := integral_eq_sub_on_Ico le_rfl ht.1 ht.2 hH'_cont hH''_cont hH'_deriv
  have hint : 0 ≤ ∫ u in (0 : ℝ)..t, H'' u := intervalIntegral.integral_nonneg (μ := volume) ht.1
    fun x hx ↦ hH''_nonneg x (Set.Icc_subset_Ico_right ht.2 hx)
  linarith

private lemma integral_sub_rpow {σ₁ t α : ℝ} (hσ₁t : σ₁ ≤ t) (hα : 0 ≤ α) :
    ∫ τ in σ₁..t, (τ - σ₁) ^ α = (t - σ₁) ^ (α + 1) / (α + 1) := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ (τ - σ₁) ^ (α + 1) / (α + 1)) (Set.Icc σ₁ t) :=
    ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by linarith)).div_const _
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (τ - σ₁) ^ α) volume σ₁ t :=
    ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
      Or.inr hα).intervalIntegrable_of_Icc hσ₁t
  have hd : ∀ x ∈ Set.Ioo σ₁ t,
      HasDerivAt (fun τ : ℝ ↦ (τ - σ₁) ^ (α + 1) / (α + 1)) ((x - σ₁) ^ α) x := fun x _hx ↦ by
    refine (((Real.hasDerivAt_rpow_const (x := x - σ₁) (p := α + 1)
      (Or.inr (by linarith))).comp x ((hasDerivAt_id x).sub_const σ₁)).div_const
      (α + 1)).congr_deriv ?_
    simp only [mul_one, add_sub_cancel_right]; field_simp [show α + 1 ≠ 0 by linarith]
  simpa [Real.zero_rpow (show α + 1 ≠ 0 by linarith)] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ₁t hcont hd hint

private lemma double_integral_sub_rpow {σ₁ t c α : ℝ} (hσ₁t : σ₁ ≤ t) (hα : 0 ≤ α) :
    ∫ s in σ₁..t, c * ((s - σ₁) ^ (α + 1) / (α + 1)) =
      c * ((t - σ₁) ^ (α + 2) / ((α + 1) * (α + 2))) := by
  rw [intervalIntegral.integral_const_mul]
  simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [integral_sub_rpow hσ₁t (by linarith), show α + 1 + 1 = α + 2 by ring]
  field_simp [show α + 1 ≠ 0 by linarith, show α + 2 ≠ 0 by linarith]

/-- Iteration frame `\label{frame}`: for `t ∈ [σ₁, T)`,
`D * ∫ s in σ₁..t, ∫ τ in σ₁..s, τ ^ (1 - 2 * p) * H τ ^ p ≤ H t`. -/
theorem iteration_frame {p σ₁ D T : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁)
    {H H' H'' : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Ico 0 T))
    (hH'_cont : ContinuousOn H' (Set.Ico 0 T)) (hH''_cont : ContinuousOn H'' (Set.Ico 0 T))
    (hH_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H (H' t) (Set.Ico 0 T) t)
    (hH'_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H' (H'' t) (Set.Ico 0 T) t)
    (hH0 : H 0 = 0) (hH'0 : H' 0 = 0) (hH''_nonneg : ∀ t ∈ Set.Ico 0 T, 0 ≤ H'' t)
    (hH_odi : ∀ t ∈ Set.Ioo σ₁ T, D * t ^ (1 - 2 * p) * H t ^ p ≤ H'' t)
    {t : ℝ} (ht : t ∈ Set.Ico σ₁ T) :
    D * ∫ s in σ₁..t, (∫ τ in σ₁..s, τ ^ (1 - 2 * p) * H τ ^ p) ≤ H t := by
  have hH'_nonneg := deriv_nonneg_on_Ico hH'_cont hH''_cont hH'_deriv hH'0 hH''_nonneg
  have hg_cont := continuousOn_time_rpow_mul_H_pow hp hσ₁ ht.2 hH_cont
  have hinner_le : ∀ s ∈ Set.Icc σ₁ t, D * ∫ τ in σ₁..s, τ ^ (1 - 2 * p) * H τ ^ p ≤ H' s := by
    intro s hs; have hsT := lt_of_le_of_lt hs.2 ht.2
    have hftc' := integral_eq_sub_on_Ico hσ₁.le hs.1 hsT hH'_cont hH''_cont hH'_deriv
    have hmul_cont : ContinuousOn (fun τ : ℝ ↦ D * τ ^ (1 - 2 * p) * H τ ^ p) (Set.Icc σ₁ s) :=
      ((hg_cont.mono (Set.Icc_subset_Icc_right hs.2)).const_mul D).congr fun _ _ ↦ by ring
    have hH''_sub : Set.Icc σ₁ s ⊆ Set.Ico 0 T :=
      fun _ hτ ↦ ⟨hσ₁.le.trans hτ.1, lt_of_le_of_lt hτ.2 hsT⟩
    have hmono : ∫ τ in σ₁..s, D * τ ^ (1 - 2 * p) * H τ ^ p ≤ ∫ τ in σ₁..s, H'' τ :=
      intervalIntegral.integral_mono_on_of_le_Ioo hs.1
        (hmul_cont.intervalIntegrable_of_Icc (μ := volume) hs.1)
        ((hH''_cont.mono hH''_sub).intervalIntegrable_of_Icc (μ := volume) hs.1)
        fun τ hτ ↦ hH_odi τ ⟨hτ.1, lt_trans hτ.2 hsT⟩
    have hpull : ∫ τ in σ₁..s, D * τ ^ (1 - 2 * p) * H τ ^ p =
        D * ∫ τ in σ₁..s, τ ^ (1 - 2 * p) * H τ ^ p := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    have hH'σ₁ := hH'_nonneg σ₁ ⟨hσ₁.le, lt_of_le_of_lt ht.1 ht.2⟩; linarith
  have hH'_sub : Set.Icc σ₁ t ⊆ Set.Ico 0 T :=
    fun _ hs ↦ ⟨hσ₁.le.trans hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have houter : ∫ s in σ₁..t, D * ∫ τ in σ₁..s, τ ^ (1 - 2 * p) * H τ ^ p ≤ ∫ s in σ₁..t, H' s :=
    intervalIntegral.integral_mono_on ht.1
      (((continuousOn_primitive_Icc ht.1 hg_cont).const_mul D).intervalIntegrable_of_Icc ht.1)
      ((hH'_cont.mono hH'_sub).intervalIntegrable_of_Icc ht.1) hinner_le
  have hftc := integral_eq_sub_on_Ico hσ₁.le ht.1 ht.2 hH_cont hH'_cont hH_deriv
  have hftc0 := integral_eq_sub_on_Ico le_rfl hσ₁.le (lt_of_le_of_lt ht.1 ht.2) hH_cont
    hH'_cont hH_deriv
  have hint : 0 ≤ ∫ x in (0 : ℝ)..σ₁, H' x := intervalIntegral.integral_nonneg (μ := volume) hσ₁.le
    fun x hx ↦ hH'_nonneg x ⟨hx.1, lt_of_le_of_lt hx.2 (lt_of_le_of_lt ht.1 ht.2)⟩
  rw [intervalIntegral.integral_const_mul] at houter; linarith

private lemma step_rpow_integrand_le {p σ₁ t τ C a b : ℝ} {k : ℕ} (hp : 1 < p) (hσ₁τ : σ₁ ≤ τ)
    (hτt : τ ≤ t) (hσ₁ : 0 < σ₁) (hC : 0 ≤ C) {H_τ : ℝ}
    (hIH : C * (τ - σ₁) ^ a * τ ^ ((1 - 2 * p) * b) ≤ H_τ)
    (hb_eq : 1 + b * p = iterExpB p (k + 1))
    (hexp_neg : (1 - 2 * p) * iterExpB p (k + 1) ≤ 0) :
    C ^ p * t ^ ((1 - 2 * p) * iterExpB p (k + 1)) * (τ - σ₁) ^ (p * a) ≤
      τ ^ (1 - 2 * p) * H_τ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hτ_pos := lt_of_lt_of_le hσ₁ hσ₁τ
  have hpow_le := Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr hσ₁τ) _))
      (Real.rpow_nonneg hτ_pos.le _)) hIH hp0.le
  rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr hσ₁τ) _))
      (Real.rpow_nonneg hτ_pos.le _),
    Real.mul_rpow hC (Real.rpow_nonneg (sub_nonneg.mpr hσ₁τ) _),
    ← Real.rpow_mul (sub_nonneg.mpr hσ₁τ), ← Real.rpow_mul hτ_pos.le] at hpow_le
  have hm1 := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hτ_pos.le (1 - 2 * p))
  have hexp_eq : 1 - 2 * p + (1 - 2 * p) * b * p = (1 - 2 * p) * iterExpB p (k + 1) := by
    linear_combination (1 - 2 * p) * hb_eq
  have hτ_combine : τ ^ (1 - 2 * p) * τ ^ ((1 - 2 * p) * b * p) =
      τ ^ ((1 - 2 * p) * iterExpB p (k + 1)) := by
    rw [← Real.rpow_add hτ_pos, hexp_eq]
  have hτ_mono := Real.rpow_le_rpow_of_nonpos hτ_pos hτt hexp_neg
  calc C ^ p * t ^ ((1 - 2 * p) * iterExpB p (k + 1)) * (τ - σ₁) ^ (p * a)
      ≤ C ^ p * τ ^ ((1 - 2 * p) * iterExpB p (k + 1)) * (τ - σ₁) ^ (p * a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_mono (by positivity))
          (Real.rpow_nonneg (sub_nonneg.mpr hσ₁τ) _)
    _ = τ ^ (1 - 2 * p) * (C ^ p * (τ - σ₁) ^ (a * p) * τ ^ ((1 - 2 * p) * b * p)) := by
        rw [← hτ_combine, mul_comm p a]; ring
    _ ≤ τ ^ (1 - 2 * p) * H_τ ^ p := hm1

/-- Inductive polynomial lower bound `\label{j-step}` for every `k : ℕ` and `t ∈ [σ₁, T)`. -/
theorem iteration_step_bound {p σ₁ D K ε T : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁)
    (hD : 0 < D) (hK : 0 < K) (hε : 0 < ε)
    {H H' H'' : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Ico 0 T))
    (hH'_cont : ContinuousOn H' (Set.Ico 0 T)) (hH''_cont : ContinuousOn H'' (Set.Ico 0 T))
    (hH_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H (H' t) (Set.Ico 0 T) t)
    (hH'_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H' (H'' t) (Set.Ico 0 T) t)
    (hH0 : H 0 = 0) (hH'0 : H' 0 = 0) (hH''_nonneg : ∀ t ∈ Set.Ico 0 T, 0 ≤ H'' t)
    (hH_base : ∀ t ∈ Set.Ico σ₁ T, (K * ε / 2) * t ^ 2 ≤ H t)
    (hH_odi : ∀ t ∈ Set.Ioo σ₁ T, D * t ^ (1 - 2 * p) * H t ^ p ≤ H'' t) (k : ℕ) :
    ∀ t ∈ Set.Ico σ₁ T,
      iterCoeff p D (K * ε / 2) k * (t - σ₁) ^ iterExpA p k * t ^ ((1 - 2 * p) * iterExpB p k) ≤
        H t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hB : 0 < K * ε / 2 := by positivity
  induction k with
  | zero =>
    intro t ht
    rw [iterCoeff_zero, iterExpA_zero hp.ne', iterExpB_zero, mul_zero, Real.rpow_zero, mul_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [ht.1, hσ₁]) (by linarith [hσ₁])) hB.le).trans (hH_base t ht)
  | succ k ih =>
    intro t ht
    let C := iterCoeff p D (K * ε / 2) k; let a := iterExpA p k
    have hC_pos := iterCoeff_pos hp hD hB k; have ha_pos := iterExpA_pos hp k
    have hexp_neg : (1 - 2 * p) * iterExpB p (k + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (iterExpB_succ_pos hp k).le
    have hg_cont := continuousOn_time_rpow_mul_H_pow hp hσ₁ ht.2 hH_cont
    have hinner_bound : ∀ s ∈ Set.Icc σ₁ t,
        C ^ p * t ^ ((1 - 2 * p) * iterExpB p (k + 1)) * ((s - σ₁) ^ (p * a + 1) / (p * a + 1)) ≤
          ∫ τ in σ₁..s, τ ^ (1 - 2 * p) * H τ ^ p := fun s hs ↦ by
      have hcont_l : ContinuousOn (fun τ : ℝ ↦
          C ^ p * t ^ ((1 - 2 * p) * iterExpB p (k + 1)) * (τ - σ₁) ^ (p * a)) (Set.Icc σ₁ s) :=
        ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
          Or.inr (mul_pos hp0 ha_pos).le).const_mul _
      have hmono : ∫ τ in σ₁..s,
          C ^ p * t ^ ((1 - 2 * p) * iterExpB p (k + 1)) * (τ - σ₁) ^ (p * a) ≤
          ∫ τ in σ₁..s, τ ^ (1 - 2 * p) * H τ ^ p :=
        intervalIntegral.integral_mono_on hs.1 (hcont_l.intervalIntegrable_of_Icc hs.1)
          ((hg_cont.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
          fun τ hτ ↦ step_rpow_integrand_le hp hτ.1 (le_trans hτ.2 hs.2) hσ₁ hC_pos.le
            (ih τ ⟨hτ.1, lt_of_le_of_lt (le_trans hτ.2 hs.2) ht.2⟩)
            (by rw [iterExpB_succ hp.ne']; ring) hexp_neg
      rwa [intervalIntegral.integral_const_mul,
        integral_sub_rpow hs.1 (mul_pos hp0 ha_pos).le] at hmono
    have hcont_ol : ContinuousOn (fun s : ℝ ↦
        C ^ p * t ^ ((1 - 2 * p) * iterExpB p (k + 1)) * ((s - σ₁) ^ (p * a + 1) / (p * a + 1)))
        (Set.Icc σ₁ t) :=
      (((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
        Or.inr (by linarith [mul_pos hp0 ha_pos])).div_const _).const_mul _
    have houter : ∫ s in σ₁..t, C ^ p * t ^ ((1 - 2 * p) * iterExpB p (k + 1)) *
        ((s - σ₁) ^ (p * a + 1) / (p * a + 1)) ≤
        ∫ s in σ₁..t, ∫ τ in σ₁..s, τ ^ (1 - 2 * p) * H τ ^ p :=
      intervalIntegral.integral_mono_on ht.1 (hcont_ol.intervalIntegrable_of_Icc ht.1)
        ((continuousOn_primitive_Icc ht.1 hg_cont).intervalIntegrable_of_Icc ht.1) hinner_bound
    rw [double_integral_sub_rpow ht.1 (mul_pos hp0 ha_pos).le] at houter
    have hframe := iteration_frame hp hσ₁ hH_cont hH'_cont hH''_cont hH_deriv hH'_deriv
      hH0 hH'0 hH''_nonneg hH_odi ht
    have ha1_pos : 0 < p * a + 1 := by linarith [mul_pos hp0 ha_pos]
    have ha2_pos : 0 < p * a + 2 := by linarith
    have hden_le : (p * a + 1) * (p * a + 2) ≤ (p * a + 2) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) ha2_pos.le
    have hts : 0 ≤ t - σ₁ := sub_nonneg.mpr ht.1
    have ht_nn : 0 ≤ t := hσ₁.le.trans ht.1
    have hrec_le : iterCoeff p D (K * ε / 2) (k + 1) * (t - σ₁) ^ iterExpA p (k + 1) *
        t ^ ((1 - 2 * p) * iterExpB p (k + 1)) ≤
        D * (C ^ p * t ^ ((1 - 2 * p) * iterExpB p (k + 1)) *
          ((t - σ₁) ^ (p * a + 2) / ((p * a + 1) * (p * a + 2)))) := by
      rw [iterCoeff_succ, iterExpA_succ hp.ne']
      convert mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos ha1_pos ha2_pos) hden_le)
        (by positivity : 0 ≤ D * C ^ p * (t - σ₁) ^ (p * a + 2) *
          t ^ ((1 - 2 * p) * iterExpB p (k + 1))) using 1 <;> ring
    exact hrec_le.trans ((mul_le_mul_of_nonneg_left houter hD.le).trans hframe)

/-- Final iteration lower bound `\label{est:final}` for `t ∈ (σ₁, T)` and every `k : ℕ`. -/
theorem iteration_final_est {p σ₁ D K ε T : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁)
    (hD : 0 < D) (hK : 0 < K) (hε : 0 < ε)
    {H H' H'' : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Ico 0 T))
    (hH'_cont : ContinuousOn H' (Set.Ico 0 T)) (hH''_cont : ContinuousOn H'' (Set.Ico 0 T))
    (hH_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H (H' t) (Set.Ico 0 T) t)
    (hH'_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H' (H'' t) (Set.Ico 0 T) t)
    (hH0 : H 0 = 0) (hH'0 : H' 0 = 0) (hH''_nonneg : ∀ t ∈ Set.Ico 0 T, 0 ≤ H'' t)
    (hH_base : ∀ t ∈ Set.Ico σ₁ T, (K * ε / 2) * t ^ 2 ≤ H t)
    (hH_odi : ∀ t ∈ Set.Ioo σ₁ T, D * t ^ (1 - 2 * p) * H t ^ p ≤ H'' t)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo σ₁ T) :
    t ^ ((2 * p - 1) / (p - 1)) / (t - σ₁) ^ (2 / (p - 1)) *
      Real.exp (p ^ k * (Real.log ((t - σ₁) ^ (2 * p / (p - 1))) -
        Real.log (t ^ ((2 * p - 1) / (p - 1))) + Real.log (K * ε / 2) -
        repairedIterSeries p D)) ≤ H t := by
  have ht_pos := hσ₁.trans ht.1
  have hts_pos := sub_pos.mpr ht.1
  have hB : 0 < K * ε / 2 := by positivity
  have hsub : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hstep := iteration_step_bound hp hσ₁ hD hK hε hH_cont hH'_cont hH''_cont hH_deriv
    hH'_deriv hH0 hH'0 hH''_nonneg hH_base hH_odi k t ⟨ht.1.le, ht.2⟩
  have hC := exp_le_iterCoeff hp hD hB k
  have hexp_split : Real.exp (p ^ k * (Real.log ((t - σ₁) ^ (2 * p / (p - 1))) -
      Real.log (t ^ ((2 * p - 1) / (p - 1))) + Real.log (K * ε / 2) -
      repairedIterSeries p D)) =
      Real.exp (p ^ k * (Real.log (K * ε / 2) - repairedIterSeries p D)) *
        ((t - σ₁) ^ (p ^ k * (2 * p / (p - 1))) * t ^ (-(p ^ k * ((2 * p - 1) / (p - 1))))) := by
    have h_exp1 : Real.exp (p ^ k * Real.log ((t - σ₁) ^ (2 * p / (p - 1)))) =
        (t - σ₁) ^ (p ^ k * (2 * p / (p - 1))) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (Real.rpow_pos_of_pos hts_pos _),
        ← Real.rpow_mul hts_pos.le, mul_comm]
    have h_exp2 : Real.exp (-(p ^ k * Real.log (t ^ ((2 * p - 1) / (p - 1))))) =
        t ^ (-(p ^ k * ((2 * p - 1) / (p - 1)))) := by
      rw [Real.exp_neg, mul_comm (p ^ k), ← Real.rpow_def_of_pos (Real.rpow_pos_of_pos ht_pos _),
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_neg ht_pos.le, mul_comm (p ^ k)]
    rw [show p ^ k * (Real.log ((t - σ₁) ^ (2 * p / (p - 1))) -
          Real.log (t ^ ((2 * p - 1) / (p - 1))) + Real.log (K * ε / 2) -
          repairedIterSeries p D) = p ^ k * (Real.log (K * ε / 2) - repairedIterSeries p D) +
          (p ^ k * Real.log ((t - σ₁) ^ (2 * p / (p - 1))) +
            -(p ^ k * Real.log (t ^ ((2 * p - 1) / (p - 1))))) by ring,
      Real.exp_add, Real.exp_add, h_exp1, h_exp2]
  have hpowA : (t - σ₁) ^ (p ^ k * (2 * p / (p - 1))) / (t - σ₁) ^ (2 / (p - 1)) =
      (t - σ₁) ^ iterExpA p k := by
    rw [← Real.rpow_sub hts_pos, iterExpA_def]; congr 1; field_simp [hsub]; ring
  have hpowB : t ^ ((2 * p - 1) / (p - 1)) * t ^ (-(p ^ k * ((2 * p - 1) / (p - 1)))) =
      t ^ ((1 - 2 * p) * iterExpB p k) := by
    rw [← Real.rpow_add ht_pos, iterExpB_def]; congr 1; field_simp [hsub]; ring
  rw [show t ^ ((2 * p - 1) / (p - 1)) / (t - σ₁) ^ (2 / (p - 1)) *
      Real.exp (p ^ k * (Real.log ((t - σ₁) ^ (2 * p / (p - 1))) -
        Real.log (t ^ ((2 * p - 1) / (p - 1))) + Real.log (K * ε / 2) -
        repairedIterSeries p D)) =
      Real.exp (p ^ k * (Real.log (K * ε / 2) - repairedIterSeries p D)) *
        (t - σ₁) ^ iterExpA p k * t ^ ((1 - 2 * p) * iterExpB p k) by
    rw [hexp_split, ← hpowA, ← hpowB]; ring]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hts_pos.le _))
    (Real.rpow_nonneg ht_pos.le _)).trans hstep

/-- Nonexistence of a blow-up functional `\label{condition}`–`\label{conclusion}` beyond the
critical time threshold `T`. -/
theorem not_exists_blowup_functional
    {p σ₁ D K ε T : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁) (hD : 0 < D) (hK : 0 < K) (hε : 0 < ε)
    {H H' H'' : ℝ → ℝ} (hH_cont : ContinuousOn H (Set.Ico 0 T))
    (hH'_cont : ContinuousOn H' (Set.Ico 0 T)) (hH''_cont : ContinuousOn H'' (Set.Ico 0 T))
    (hH_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H (H' t) (Set.Ico 0 T) t)
    (hH'_deriv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H' (H'' t) (Set.Ico 0 T) t)
    (hH0 : H 0 = 0) (hH'0 : H' 0 = 0)
    (hH_nonneg : ∀ t ∈ Set.Ico 0 T, 0 ≤ H t) (hH''_nonneg : ∀ t ∈ Set.Ico 0 T, 0 ≤ H'' t)
    (hH_base : ∀ t ∈ Set.Ico σ₁ T, (K * ε / 2) * t ^ 2 ≤ H t)
    (hH_odi : ∀ t ∈ Set.Ioo σ₁ T, D * t ^ (1 - 2 * p) * H t ^ p ≤ H'' t)
    (hT1 : 2 * σ₁ < T)
    (hT2 : 2 ^ (3 * p - 1) * (Real.exp (repairedIterSeries p D) / K) ^ (p - 1) *
      ε ^ (-(p - 1)) < T) :
    False := by
  let M := max (2 * σ₁)
    (2 ^ (3 * p - 1) * (Real.exp (repairedIterSeries p D) / K) ^ (p - 1) * ε ^ (-(p - 1)))
  let t := (M + T) / 2
  have hMT := max_lt hT1 hT2
  have ht_gt_M : M < t := by dsimp [t]; linarith
  have ht_ge_2σ₁ := (le_max_left _ _).trans ht_gt_M.le
  have ht_gt_thresh := (le_max_right _ _).trans_lt ht_gt_M
  have ht_mem : t ∈ Set.Ioo σ₁ T := ⟨by linarith [hσ₁, ht_ge_2σ₁], by dsimp [t]; linarith⟩
  have ht_pos := hσ₁.trans ht_mem.1; have hts_pos := sub_pos.mpr ht_mem.1
  have hsub_pos := sub_pos.mpr hp
  have hpow_ts : (t / 2) ^ (2 * p / (p - 1)) ≤ (t - σ₁) ^ (2 * p / (p - 1)) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hrpow_thresh : 2 ^ ((3 * p - 1) / (p - 1)) * (Real.exp (repairedIterSeries p D) / (K * ε)) <
      t ^ (1 / (p - 1)) := by
    have hlt := Real.rpow_lt_rpow (by positivity) ht_gt_thresh (one_div_pos.mpr hsub_pos)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hε.le,
      mul_one_div_cancel hsub_pos.ne',
      show -(p - 1) * (1 / (p - 1)) = -1 by field_simp [hsub_pos.ne'],
      Real.rpow_one, Real.rpow_neg_one,
      show (3 * p - 1) * (1 / (p - 1)) = (3 * p - 1) / (p - 1) by ring,
      show ∀ x y z : ℝ, x * (y / K) * z⁻¹ = x * (y / (K * z)) from fun x y z ↦ by ring] at hlt
  have hratio_gt_one : 1 < (K * ε / 2) * (t - σ₁) ^ (2 * p / (p - 1)) /
      (t ^ ((2 * p - 1) / (p - 1)) * Real.exp (repairedIterSeries p D)) := by
    have h2exp : (2 : ℝ) * (2 : ℝ) ^ (2 * p / (p - 1)) = (2 : ℝ) ^ ((3 * p - 1) / (p - 1)) := by
      nth_rw 1 [← Real.rpow_one 2]
      rw [← Real.rpow_add zero_lt_two]; congr 1
      field_simp [hsub_pos.ne']; ring
    have htexp : t ^ (2 * p / (p - 1)) / t ^ ((2 * p - 1) / (p - 1)) = t ^ (1 / (p - 1)) := by
      rw [← Real.rpow_sub ht_pos]; congr 1; field_simp [hsub_pos.ne']; ring
    have hstep2 : 1 < K * ε * t ^ (1 / (p - 1)) /
        (2 ^ ((3 * p - 1) / (p - 1)) * Real.exp (repairedIterSeries p D)) := by
      rw [one_lt_div (by positivity)]
      convert mul_lt_mul_of_pos_left hrpow_thresh (mul_pos hK hε) using 1
      field_simp [hK.ne', hε.ne']
    calc 1 < K * ε * t ^ (1 / (p - 1)) /
          (2 ^ ((3 * p - 1) / (p - 1)) * Real.exp (repairedIterSeries p D)) := hstep2
      _ = (K * ε / 2) * (t / 2) ^ (2 * p / (p - 1)) /
          (t ^ ((2 * p - 1) / (p - 1)) * Real.exp (repairedIterSeries p D)) := by
          rw [Real.div_rpow ht_pos.le zero_le_two, ← htexp, ← h2exp]; ring
      _ ≤ (K * ε / 2) * (t - σ₁) ^ (2 * p / (p - 1)) /
          (t ^ ((2 * p - 1) / (p - 1)) * Real.exp (repairedIterSeries p D)) := by gcongr
  let Λ := (K * ε / 2) * (t - σ₁) ^ (2 * p / (p - 1)) /
    (t ^ ((2 * p - 1) / (p - 1)) * Real.exp (repairedIterSeries p D))
  have hJ_pos := Real.log_pos hratio_gt_one
  have hJ_eq : Real.log Λ = Real.log ((t - σ₁) ^ (2 * p / (p - 1))) -
      Real.log (t ^ ((2 * p - 1) / (p - 1))) + Real.log (K * ε / 2) - repairedIterSeries p D := by
    dsimp [Λ]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hts_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos ht_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  let c₀ := t ^ ((2 * p - 1) / (p - 1)) / (t - σ₁) ^ (2 / (p - 1))
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (|H t| / (c₀ * Real.log Λ))
  rw [abs_of_nonneg (hH_nonneg t ⟨(hσ₁.le.trans ht_mem.1.le), ht_mem.2⟩)] at hm
  obtain ⟨k, hk⟩ := exists_nat_ge ((m : ℝ) / (p - 1))
  have hpk : (m : ℝ) ≤ p ^ k := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ p - 1 by linarith) k
    rw [add_sub_cancel, add_comm] at hbern; linarith [(div_le_iff₀ hsub_pos).mp hk]
  have hexp_ge : 1 + (m : ℝ) * Real.log Λ ≤ Real.exp (p ^ k * Real.log Λ) :=
    (by gcongr : 1 + (m : ℝ) * Real.log Λ ≤ 1 + p ^ k * Real.log Λ).trans
      (by linarith [Real.add_one_le_exp (p ^ k * Real.log Λ)])
  have hfinal := iteration_final_est hp hσ₁ hD hK hε hH_cont hH'_cont hH''_cont hH_deriv
    hH'_deriv hH0 hH'0 hH''_nonneg hH_base hH_odi k ht_mem
  rw [← hJ_eq] at hfinal
  have hcontra : H t < c₀ * Real.exp (p ^ k * Real.log Λ) := by
    have h1 := (div_lt_iff₀ (mul_pos hc₀_pos hJ_pos)).mp hm
    have h2 : (m : ℝ) * (c₀ * Real.log Λ) ≤ c₀ * (1 + (m : ℝ) * Real.log Λ) := by
      nlinarith [hc₀_pos.le]
    exact h1.trans_le (h2.trans (mul_le_mul_of_nonneg_left hexp_ge hc₀_pos.le))
  exact absurd (hcontra.trans_le hfinal) (lt_irrefl _)

/-- Lower bound `2 * σ₁ ≤ C * ε ^ (-(p - 1))` for all `ε ∈ Set.Ioc 0 ε₀`. -/
theorem two_mul_sigma_le_blowupConst {p σ₁ D K ε : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁)
    (hK : 0 < K) (hε_pos : 0 < ε)
    (hε_le : ε ≤ (2 ^ (3 * p - 1) / (2 * σ₁)) ^ (1 / (p - 1)) *
      (Real.exp (repairedIterSeries p D) / K)) :
    2 * σ₁ ≤ 2 ^ (3 * p - 1) * (Real.exp (repairedIterSeries p D) / K) ^ (p - 1) *
      ε ^ (-(p - 1)) := by
  have hsub_pos := sub_pos.mpr hp
  have hpow_le := Real.rpow_le_rpow hε_pos.le hε_le hsub_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hsub_pos.ne', Real.rpow_one] at hpow_le
  have hneg_ge :
      ((2 ^ (3 * p - 1) / (2 * σ₁)) * (Real.exp (repairedIterSeries p D) / K) ^ (p - 1))⁻¹ ≤
        ε ^ (-(p - 1)) := by
    rw [Real.rpow_neg hε_pos.le]; exact inv_anti₀ (Real.rpow_pos_of_pos hε_pos _) hpow_le
  convert mul_le_mul_of_nonneg_left hneg_ge
    (by positivity : 0 ≤ 2 ^ (3 * p - 1) * (Real.exp (repairedIterSeries p D) / K) ^ (p - 1))
    using 1
  field_simp [hσ₁.ne', (Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) hK) (p - 1)).ne']

/-- Direct `0 < ε ≤ ε₀` blow-up corollary `\label{conclusion}` of
`not_exists_blowup_functional`. -/
theorem not_exists_blowup_functional_of_le
    {p σ₁ D K : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁) (hD : 0 < D) (hK : 0 < K) :
    let ε₀ := (2 ^ (3 * p - 1) / (2 * σ₁)) ^ (1 / (p - 1)) *
      (Real.exp (repairedIterSeries p D) / K)
    let C := 2 ^ (3 * p - 1) * (Real.exp (repairedIterSeries p D) / K) ^ (p - 1)
    0 < ε₀ ∧ 0 < C ∧
      ∀ ⦃ε T : ℝ⦄, 0 < ε → ε ≤ ε₀ → C * ε ^ (-(p - 1)) < T →
        ∀ (H H' H'' : ℝ → ℝ), ContinuousOn H (Set.Ico 0 T) → ContinuousOn H' (Set.Ico 0 T) →
          ContinuousOn H'' (Set.Ico 0 T) →
          (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H (H' t) (Set.Ico 0 T) t) →
          (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt H' (H'' t) (Set.Ico 0 T) t) →
          H 0 = 0 → H' 0 = 0 → (∀ t ∈ Set.Ico 0 T, 0 ≤ H t) →
          (∀ t ∈ Set.Ico 0 T, 0 ≤ H'' t) → (∀ t ∈ Set.Ico σ₁ T, (K * ε / 2) * t ^ 2 ≤ H t) →
          (∀ t ∈ Set.Ioo σ₁ T, D * t ^ (1 - 2 * p) * H t ^ p ≤ H'' t) → False := by
  refine ⟨by positivity, by positivity, ?_⟩
  intro ε T hε hε_le hT H H' H'' hHc hH'c hH''c hHd hH'd hH0 hH'0 hHnn hH''nn hbase hodi
  exact not_exists_blowup_functional hp hσ₁ hD hK hε hHc hH'c hH''c hHd hH'd hH0 hH'0
    hHnn hH''nn hbase hodi ((two_mul_sigma_le_blowupConst hp hσ₁ hK hε hε_le).trans_lt hT) hT

end ODEIteration

/-! ### 3. Section 3 Proof-Step Discrepancy Witnesses -/

section ProofStepDiscrepancies

/-- Infinite series `E` as written on line 554 of `main.tex` with unshifted `p ^ (2 * (m + 1))`. -/
def paperIterSeries (p D : ℝ) : ℝ :=
  ∑' m : ℕ, (p⁻¹) ^ (m + 1) * (Real.log (p ^ (2 * (m + 1))) + |Real.log (D * (p - 1) ^ 2 / 4)|)

/-- Definitional unfolding of `paperIterSeries`. -/
theorem paperIterSeries_def (p D : ℝ) :
    paperIterSeries p D = ∑' m : ℕ,
      (p⁻¹) ^ (m + 1) * (Real.log (p ^ (2 * (m + 1))) + |Real.log (D * (p - 1) ^ 2 / 4)|) := rfl

/-- Evaluation formula for `paperIterSeries` in `simp` normal form. -/
@[simp, grind =] theorem paperIterSeries_apply (p D : ℝ) :
    paperIterSeries p D = ∑' m : ℕ,
      (p ^ (m + 1))⁻¹ * (2 * ((m : ℝ) + 1) * Real.log p + |Real.log (D * (p - 1) ^ 2 / 4)|) := by
  rw [paperIterSeries_def]; refine tsum_congr fun m ↦ ?_; simp [Real.log_pow]

/-- Summability of the defining series of `paperIterSeries` for `1 < p`. -/
theorem summable_paperIterSeries {p : ℝ} (hp : 1 < p) (D : ℝ) :
    Summable fun m : ℕ ↦
      (p⁻¹) ^ (m + 1) * (Real.log (p ^ (2 * (m + 1))) + |Real.log (D * (p - 1) ^ 2 / 4)|) := by
  refine (hasSum_linear_mul_inv_pow hp (2 * Real.log p)
    (2 * Real.log p + |Real.log (D * (p - 1) ^ 2 / 4)|)).summable.congr fun m ↦ ?_
  rw [Real.log_pow]; push_cast; ring

/-- Nonnegativity of `paperIterSeries p D` for `1 < p`. -/
theorem paperIterSeries_nonneg {p : ℝ} (hp : 1 < p) (D : ℝ) : 0 ≤ paperIterSeries p D := by
  rw [paperIterSeries_def]
  exact tsum_nonneg fun m ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hp.le)) _)
    (add_nonneg (Real.log_nonneg (one_le_pow₀ hp.le)) (abs_nonneg _))

/-- Closed-form sum for `paperIterSeries p D` when `1 < p`. -/
theorem paperIterSeries_eq {p : ℝ} (hp : 1 < p) (D : ℝ) :
    paperIterSeries p D = 2 * Real.log p / (p - 1) ^ 2 +
      (2 * Real.log p + |Real.log (D * (p - 1) ^ 2 / 4)|) / (p - 1) := by
  rw [paperIterSeries_def]
  refine (hasSum_linear_mul_inv_pow hp (2 * Real.log p)
    (2 * Real.log p + |Real.log (D * (p - 1) ^ 2 / 4)|)).congr_fun (fun m ↦ ?_) |>.tsum_eq
  rw [Real.log_pow]; push_cast; ring

/-- Exact shift relating `repairedIterSeries` and `paperIterSeries` for `1 < p`. -/
theorem repairedIterSeries_eq_paperIterSeries_add {p : ℝ} (hp : 1 < p) (D : ℝ) :
    repairedIterSeries p D = paperIterSeries p D + 2 * Real.log p / (p - 1) := by
  rw [repairedIterSeries_eq hp, paperIterSeries_eq hp]; ring

/-- Closed value `paperIterSeries 2 1 = 6 * Real.log 2`. -/
theorem paperIterSeries_two_one : paperIterSeries 2 1 = 6 * Real.log 2 := by
  rw [paperIterSeries_eq (by norm_num)]
  have hlog : |Real.log ((1 : ℝ) * ((2 : ℝ) - 1) ^ 2 / 4)| = 2 * Real.log 2 := by
    rw [show (1 : ℝ) * ((2 : ℝ) - 1) ^ 2 / 4 = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv,
      Real.log_pow, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two))]
    norm_num
  rw [hlog]; norm_num; ring

/-- Closed value `repairedIterSeries 2 1 = 8 * Real.log 2`. -/
theorem repairedIterSeries_two_one : repairedIterSeries 2 1 = 8 * Real.log 2 := by
  rw [repairedIterSeries_eq_paperIterSeries_add (by norm_num), paperIterSeries_two_one]
  norm_num; ring

/-- Witness that the unshifted series `paperIterSeries` breaks the lower bound at step `k = 4`
for `(p, D) = (2, 1)` and every `B > 0`. -/
theorem paper_iterSeries_counterexample (B : ℝ) (hB : 0 < B) :
    exactIterCoeff 2 1 B 4 < Real.exp ((2 : ℝ) ^ 4 * (Real.log B - paperIterSeries 2 1)) := by
  have ha0 : iterExpA 2 0 = 2 := iterExpA_zero (by norm_num)
  have ha1 : iterExpA 2 1 = 6 := by rw [iterExpA_succ (by norm_num), ha0]; norm_num
  have ha2 : iterExpA 2 2 = 14 := by rw [iterExpA_succ (by norm_num), ha1]; norm_num
  have ha3 : iterExpA 2 3 = 30 := by rw [iterExpA_succ (by norm_num), ha2]; norm_num
  have h1 : exactIterCoeff 2 1 B 1 = B ^ 2 / 30 := by
    rw [exactIterCoeff_succ, exactIterCoeff_zero, ha0, Real.rpow_two]; norm_num
  have h2 : exactIterCoeff 2 1 B 2 = B ^ 4 / (30 ^ 2 * 182) := by
    rw [exactIterCoeff_succ, h1, ha1, Real.rpow_two]; ring
  have h3 : exactIterCoeff 2 1 B 3 = B ^ 8 / (30 ^ 4 * 182 ^ 2 * 870) := by
    rw [exactIterCoeff_succ, h2, ha2, Real.rpow_two]; ring
  have h4 : exactIterCoeff 2 1 B 4 = B ^ 16 / (30 ^ 8 * 182 ^ 4 * 870 ^ 2 * 3782) := by
    rw [exactIterCoeff_succ, h3, ha3, Real.rpow_two]; ring
  have hexp :
      Real.exp ((2 : ℝ) ^ 4 * (Real.log B - paperIterSeries 2 1)) = B ^ 16 / (2 : ℝ) ^ 96 := by
    rw [paperIterSeries_two_one, show (2 : ℝ) ^ 4 * (Real.log B - 6 * Real.log 2) =
        ((16 : ℕ) : ℝ) * Real.log B - ((96 : ℕ) : ℝ) * Real.log 2 by norm_num; ring,
      Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hB, Real.exp_log zero_lt_two]
  rw [h4, hexp]; exact div_lt_div_of_pos_left (pow_pos hB 16) (by norm_num) (by norm_num)

/-- Witness that the unshifted series `paperIterSeries` also breaks the lower bound on `iterCoeff`
at step `k = 4` for `(p, D) = (2, 1)` and every `B > 0`. -/
theorem paper_iterSeries_iterCoeff_counterexample (B : ℝ) (hB : 0 < B) :
    iterCoeff 2 1 B 4 < Real.exp ((2 : ℝ) ^ 4 * (Real.log B - paperIterSeries 2 1)) :=
  (iterCoeff_le_exactIterCoeff (by norm_num) zero_le_one hB.le 4).trans_lt
    (paper_iterSeries_counterexample B hB)

/-- Witness that setting `C_k := exp (2 ^ k * (log 1 - repairedIterSeries 2 1))` violates the
inductive step inequality `C 1 ≤ D * (C 0) ^ p / (p * a_0 + 2)^2` at `(p, D, B) = (2, 1, 1)`. -/
theorem exp_iterCoeff_step_counterexample :
    let C := fun k : ℕ ↦ Real.exp ((2 : ℝ) ^ k * (Real.log 1 - repairedIterSeries 2 1))
    ¬ (C 1 ≤ 1 * (C 0) ^ (2 : ℝ) / ((2 * iterExpA 2 0 + 2) ^ 2)) := by
  intro C hle; dsimp only [C] at hle
  rw [repairedIterSeries_two_one, Real.log_one, zero_sub, iterExpA_zero (by norm_num)] at hle
  have hLHS : Real.exp ((2 : ℝ) ^ 1 * -(8 * Real.log 2)) = ((2 : ℝ) ^ (16 : ℕ))⁻¹ := by
    rw [show (2 : ℝ) ^ 1 * -(8 * Real.log 2) = -(((16 : ℕ) : ℝ) * Real.log 2) by norm_num; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have hRHS : 1 * (Real.exp ((2 : ℝ) ^ 0 * -(8 * Real.log 2))) ^ (2 : ℝ) / ((2 * 2 + 2) ^ 2) =
      ((2 : ℝ) ^ (16 : ℕ))⁻¹ / 36 := by
    rw [pow_zero, one_mul, Real.rpow_two, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (1 * -(8 * Real.log 2)) =
        -(((16 : ℕ) : ℝ) * Real.log 2) by norm_num; ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two]
    norm_num
  rw [hLHS, hRHS] at hle; norm_num at hle

/-- Witness that the reversed step inequality `C (k + 1) ≥ D * (C k) ^ p / (p * a_k + 2) ^ 2`
from line 522 fails to preserve `\label{j-step}`, even for an explicit smooth quadratic functional
`H(t) = t^2` satisfying every iteration-frame and ODE hypothesis on `[0, 2)`. -/
theorem iterCoeff_ge_counterexample :
    let H : ℝ → ℝ := fun t ↦ t ^ 2
    let H' : ℝ → ℝ := fun t ↦ 2 * t
    let H'' : ℝ → ℝ := fun _ ↦ 2
    let C : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (100 : ℝ) ^ (2 ^ k)
    ContinuousOn H (Set.Ico 0 2) ∧ ContinuousOn H' (Set.Ico 0 2) ∧ ContinuousOn H'' (Set.Ico 0 2) ∧
      (∀ t ∈ Set.Ico 0 2, HasDerivWithinAt H (H' t) (Set.Ico 0 2) t) ∧
      (∀ t ∈ Set.Ico 0 2, HasDerivWithinAt H' (H'' t) (Set.Ico 0 2) t) ∧
      H 0 = 0 ∧ H' 0 = 0 ∧
      (∀ t ∈ Set.Ico 0 2, 0 ≤ H t) ∧ (∀ t ∈ Set.Ico 0 2, 0 ≤ H'' t) ∧
      (∀ t ∈ Set.Ico 1 2, (2 * 1 / 2 : ℝ) * t ^ 2 ≤ H t) ∧
      (∀ t ∈ Set.Ioo 1 2, (1 : ℝ) * t ^ ((1 : ℝ) - 2 * 2) * H t ^ (2 : ℝ) ≤ H'' t) ∧
      C 0 = 1 ∧
      (∀ k : ℕ, 1 * (C k) ^ (2 : ℝ) / ((2 * iterExpA 2 k + 2) ^ 2) ≤ C (k + 1)) ∧
      ¬ (C 1 * ((3 / 2 : ℝ) - 1) ^ iterExpA 2 1 *
          (3 / 2 : ℝ) ^ (((1 : ℝ) - 2 * 2) * iterExpB 2 1) ≤ H (3 / 2)) := by
  intro H H' H'' C
  have hH_cd : Continuous H := continuous_pow 2
  have hH'_cd : Continuous H' := continuous_const.mul continuous_id
  refine ⟨hH_cd.continuousOn, hH'_cd.continuousOn, continuousOn_const, ?_, ?_,
    by simp [H], by simp [H'], fun t _ ↦ sq_nonneg t, fun _ _ ↦ by norm_num,
    fun t _ ↦ by dsimp [H]; norm_num, ?_, rfl, ?_, ?_⟩
  · intro t _
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * t) t := by
      simpa [sq, two_mul] using (hasDerivAt_id t).fun_mul (hasDerivAt_id t)
    exact hsq.hasDerivWithinAt
  · intro t _
    exact (((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)).hasDerivWithinAt
  · intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    dsimp [H, H'']
    rw [one_mul, Real.rpow_two, ← pow_mul, ← Real.rpow_natCast t (2 * 2),
      ← Real.rpow_add ht_pos, show (1 : ℝ) - 2 * 2 + ((2 * 2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
    exact ht.2.le
  · intro k
    cases k with
    | zero =>
      dsimp [C]
      norm_num [iterExpA_apply]
    | succ m =>
      dsimp [C]
      have ha : 2 ≤ iterExpA 2 (m + 1) := two_le_iterExpA (by norm_num) (m + 1)
      have hden : 1 ≤ (2 * iterExpA 2 (m + 1) + 2) ^ 2 := by nlinarith
      have hpow : (((100 : ℝ) ^ (2 ^ (m + 1))) ^ (2 : ℝ)) = (100 : ℝ) ^ (2 ^ (m + 2)) := by
        rw [Real.rpow_two, ← pow_mul, ← pow_succ]
      rw [one_mul, hpow]
      exact div_le_self (pow_nonneg (by positivity) _) hden
  · dsimp [C, H]
    norm_num [iterExpA_apply, iterExpB_apply]

end ProofStepDiscrepancies

end Papers.arxiv_2404_06274
