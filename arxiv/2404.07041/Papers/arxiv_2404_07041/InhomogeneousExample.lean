module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Denis Sidorov, "A note on spectral theory of integral-functional Volterra operators",
arXiv:2404.07041, https://arxiv.org/abs/2404.07041. Original paper copyright (c) 2024
Denis Sidorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_07041.HomogeneousExample

import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Inhomogeneous Example: Logarithmic-Analytic Solution, General Solution, and Errata

This module constructs and verifies the repaired logarithmic-analytic particular solution
`Papers.arxiv_2404_07041.inhomParticularSol` for the inhomogeneous integral-functional equation
$x(t) = \int_0^t x(s)\,ds + x(t/2) + 2$ on $(0, \infty)$ (corresponding to $\lambda = 1$ in
eq. (6)), characterizes the general solution of the form $y + \hat{x}$ with $y$ continuous on
$[0, T]$ on $(0, T]$, and provides compiling counterexamples for three statement discrepancies in
the inhomogeneous and footnote formulas of the source preprint.

## Main declarations

* `Papers.arxiv_2404_07041.inhomB`, `Papers.arxiv_2404_07041.inhomB_def`,
  `Papers.arxiv_2404_07041.inhomB_apply`, `Papers.arxiv_2404_07041.inhomB_zero`,
  `Papers.arxiv_2404_07041.inhomB_one`, `Papers.arxiv_2404_07041.inhomB_succ`,
  `Papers.arxiv_2404_07041.inhomB_pos`,
  `Papers.arxiv_2404_07041.one_sub_half_pow_mul_inhomB`,
  `Papers.arxiv_2404_07041.summable_inhomB_mul_pow`.
* `Papers.arxiv_2404_07041.inhomBSeries`, `Papers.arxiv_2404_07041.inhomBSeries_def`,
  `Papers.arxiv_2404_07041.inhomBSeries_apply`, `Papers.arxiv_2404_07041.inhomBSeries_eq`,
  `Papers.arxiv_2404_07041.continuous_inhomBSeries`,
  `Papers.arxiv_2404_07041.inhomBSeries_zero`.
* `Papers.arxiv_2404_07041.inhomM`, `Papers.arxiv_2404_07041.inhomM_zero`,
  `Papers.arxiv_2404_07041.inhomM_succ`, `Papers.arxiv_2404_07041.inhomM_one`,
  `Papers.arxiv_2404_07041.one_sub_half_pow_mul_inhomM`,
  `Papers.arxiv_2404_07041.abs_inhomM_le`, `Papers.arxiv_2404_07041.summable_inhomM_mul_pow`.
* `Papers.arxiv_2404_07041.inhomMSeries`, `Papers.arxiv_2404_07041.inhomMSeries_def`,
  `Papers.arxiv_2404_07041.inhomMSeries_apply`,
  `Papers.arxiv_2404_07041.continuous_inhomMSeries`,
  `Papers.arxiv_2404_07041.inhomMSeries_zero`,
  `Papers.arxiv_2404_07041.integral_inhomMSeries`.
* `Papers.arxiv_2404_07041.inhomParticularSol`,
  `Papers.arxiv_2404_07041.inhomParticularSol_def`,
  `Papers.arxiv_2404_07041.inhomParticularSol_apply`,
  `Papers.arxiv_2404_07041.continuousOn_inhomParticularSol_Ioi`,
  `Papers.arxiv_2404_07041.intervalIntegrable_inhomParticularSol`,
  `Papers.arxiv_2404_07041.integral_inhomParticularSol`,
  `Papers.arxiv_2404_07041.inhomParticularSol_solves_eq6`.
* `Papers.arxiv_2404_07041.generalSol_solves_eq6`,
  `Papers.arxiv_2404_07041.eqOn_generalSol_of_sub_continuousOn`.
* `Papers.arxiv_2404_07041.paperInhomB`, `Papers.arxiv_2404_07041.paperInhomB_zero`,
  `Papers.arxiv_2404_07041.paperInhomB_one`, `Papers.arxiv_2404_07041.paperInhomB_add_two`,
  `Papers.arxiv_2404_07041.paperInhomB_two_ne`,
  `Papers.arxiv_2404_07041.not_summable_paperInhomB_at_one`.
* `Papers.arxiv_2404_07041.paperInhomM1`, `Papers.arxiv_2404_07041.paperInhomM1_eq`,
  `Papers.arxiv_2404_07041.paperInhomM`, `Papers.arxiv_2404_07041.paperInhomM_zero`,
  `Papers.arxiv_2404_07041.paperInhomM_one`, `Papers.arxiv_2404_07041.paperInhomM_add_two`,
  `Papers.arxiv_2404_07041.paperInhomM_succ_sub_inhomM`,
  `Papers.arxiv_2404_07041.summable_paperInhomM_mul_pow`,
  `Papers.arxiv_2404_07041.paperInhomXHat`, `Papers.arxiv_2404_07041.paperInhomXHat_def`,
  `Papers.arxiv_2404_07041.paperInhomXHat_apply`, `Papers.arxiv_2404_07041.paperInhomXHat_eq`,
  `Papers.arxiv_2404_07041.not_solves_eq6_paperInhomXHat`.
* `Papers.arxiv_2404_07041.not_solves_footnote_paper_B`,
  `Papers.arxiv_2404_07041.footnote_log_sol`.

## Source correspondence

* `templateArxiv.tex`, lines 204–240 (eq. (6) inhomogeneous ansatz):
  `Papers.arxiv_2404_07041.inhomB`, `Papers.arxiv_2404_07041.inhomBSeries`,
  `Papers.arxiv_2404_07041.inhomM`, `Papers.arxiv_2404_07041.inhomMSeries`,
  `Papers.arxiv_2404_07041.inhomParticularSol`,
  `Papers.arxiv_2404_07041.intervalIntegrable_inhomParticularSol`,
  `Papers.arxiv_2404_07041.integral_inhomParticularSol`,
  `Papers.arxiv_2404_07041.inhomParticularSol_solves_eq6`.
* `templateArxiv.tex`, line 244 (general solution on `(0, T]`):
  `Papers.arxiv_2404_07041.generalSol_solves_eq6`,
  `Papers.arxiv_2404_07041.eqOn_generalSol_of_sub_continuousOn`.
* `templateArxiv.tex`, lines 246–250 (footnote equation):
  `Papers.arxiv_2404_07041.footnote_log_sol`,
  `Papers.arxiv_2404_07041.not_solves_footnote_paper_B`.
-/

@[expose] public section

open Set Filter intervalIntegral MeasureTheory
open scoped Nat Topology

namespace Papers.arxiv_2404_07041

/-! ### 1. Repaired Logarithmic-Analytic Coefficients and Particular Solution -/

section InhomogeneousSeries

/-- Logarithmic-branch Taylor coefficients `inhomB n = (2 / Real.log 2) * homCoeff n` for the
particular solution of `x t = ∫ s in 0..t, x s + x (t / 2) + 2`. -/
noncomputable def inhomB (n : ℕ) : ℝ := (2 / Real.log 2) * homCoeff n

/-- Function-level definitional equality for `MeasureTheory.inhomB`. -/
theorem inhomB_def : inhomB = fun n : ℕ ↦ (2 / Real.log 2) * homCoeff n := rfl

/-- Pointwise evaluation of `MeasureTheory.inhomB`. -/
theorem inhomB_apply (n : ℕ) : inhomB n = (2 / Real.log 2) * homCoeff n := rfl

/-- Value of `MeasureTheory.inhomB` at `0`. -/
@[simp, grind =]
theorem inhomB_zero : inhomB 0 = 2 / Real.log 2 := by rw [inhomB_apply, homCoeff_zero, mul_one]

/-- Value of `MeasureTheory.inhomB` at `1`. -/
@[simp, grind =]
theorem inhomB_one : inhomB 1 = 4 / Real.log 2 := by
  rw [inhomB_apply, homCoeff_succ, homCoeff_zero]; norm_num [div_eq_mul_inv]; ring

private lemma one_sub_half_pow_pos (n : ℕ) : 0 < 1 - (1 / 2 : ℝ) ^ (n + 1) :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n))

private lemma one_sub_half_pow_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) := by
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
  linarith

/-- Step recurrence for `MeasureTheory.inhomB`. -/
@[grind =]
theorem inhomB_succ (n : ℕ) :
    inhomB (n + 1) = (2 ^ (n + 1) / ((2 ^ (n + 1) - 1) * ((n + 1 : ℕ) : ℝ))) * inhomB n := by
  rw [inhomB_apply, homCoeff_succ, inhomB_apply]; ring

/-- Every coefficient `inhomB n` is strictly positive. -/
theorem inhomB_pos (n : ℕ) : 0 < inhomB n := by
  rw [inhomB_apply]
  exact mul_pos (div_pos (by norm_num) (Real.log_pos (by norm_num))) (homCoeff_pos n)

/-- Recurrence `(1 - (1 / 2) ^ (n + 1)) * inhomB (n + 1) = inhomB n / (n + 1)`. -/
theorem one_sub_half_pow_mul_inhomB (n : ℕ) :
    (1 - (1 / 2 : ℝ) ^ (n + 1)) * inhomB (n + 1) = inhomB n / ((n + 1 : ℕ) : ℝ) := by
  rw [inhomB_apply, inhomB_apply, mul_left_comm, one_sub_half_pow_mul_homCoeff n]
  ring

/-- The power series `∑' n, inhomB n * t ^ n` is summable for every `t : ℝ`. -/
theorem summable_inhomB_mul_pow (t : ℝ) : Summable fun n : ℕ ↦ inhomB n * t ^ n := by
  have heq : (fun n : ℕ ↦ inhomB n * t ^ n) = fun n : ℕ ↦ (2 / Real.log 2) * (homCoeff n * t ^ n) :=
    funext fun n ↦ by rw [inhomB_apply, mul_assoc]
  rw [heq]
  exact (summable_homCoeff_mul_pow t).mul_left (2 / Real.log 2)

/-- Entire analytic logarithmic-branch coefficient series
`inhomBSeries t = ∑' n, inhomB n * t ^ n`. -/
noncomputable def inhomBSeries (t : ℝ) : ℝ := ∑' n : ℕ, inhomB n * t ^ n

/-- Function-level definitional equality for `MeasureTheory.inhomBSeries`. -/
theorem inhomBSeries_def : inhomBSeries = fun t : ℝ ↦ ∑' n : ℕ, inhomB n * t ^ n := rfl

/-- Pointwise series expansion of `MeasureTheory.inhomBSeries`. -/
theorem inhomBSeries_apply (t : ℝ) : inhomBSeries t = ∑' n : ℕ, inhomB n * t ^ n := rfl

/-- Exact scaling relation `inhomBSeries t = (2 / Real.log 2) * homEigenfn t`. -/
theorem inhomBSeries_eq (t : ℝ) : inhomBSeries t = (2 / Real.log 2) * homEigenfn t := by
  have heq : (fun n : ℕ ↦ inhomB n * t ^ n) = fun n : ℕ ↦ (2 / Real.log 2) * (homCoeff n * t ^ n) :=
    funext fun n ↦ by rw [inhomB_apply, mul_assoc]
  rw [inhomBSeries_apply, heq, tsum_mul_left, homEigenfn_apply]

/-- Continuity of `MeasureTheory.inhomBSeries` on `ℝ`. -/
theorem continuous_inhomBSeries : Continuous inhomBSeries := by
  rw [show inhomBSeries = fun t : ℝ ↦ (2 / Real.log 2) * homEigenfn t from funext inhomBSeries_eq]
  exact continuous_const.mul continuous_homEigenfn

/-- Normalization `inhomBSeries 0 = 2 / Real.log 2`. -/
@[simp, grind =]
theorem inhomBSeries_zero : inhomBSeries 0 = 2 / Real.log 2 := by
  rw [inhomBSeries_eq, homEigenfn_zero, mul_one]

/-- Analytic-branch Taylor coefficients `inhomM n` for the particular solution of
`x t = ∫ s in 0..t, x s + x (t / 2) + 2`. -/
noncomputable def inhomM : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    (-Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) +
        inhomM n / ((n + 1 : ℕ) : ℝ) - inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) /
      (1 - (1 / 2 : ℝ) ^ (n + 1))

/-- Value of `MeasureTheory.inhomM` at `0`. -/
@[simp, grind =]
theorem inhomM_zero : inhomM 0 = 1 := rfl

/-- Step recurrence for `MeasureTheory.inhomM`. -/
@[grind =]
theorem inhomM_succ (n : ℕ) :
    inhomM (n + 1) =
      (-Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) +
          inhomM n / ((n + 1 : ℕ) : ℝ) - inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) /
        (1 - (1 / 2 : ℝ) ^ (n + 1)) := rfl

/-- Value of `MeasureTheory.inhomM` at `1`. -/
@[simp, grind =]
theorem inhomM_one : inhomM 1 = -2 - 4 / Real.log 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [inhomM_succ 0, inhomM_zero, inhomB_zero, inhomB_one]
  field_simp
  ring

/-- Cleared-denominator recurrence for `MeasureTheory.inhomM (n + 1)`. -/
theorem one_sub_half_pow_mul_inhomM (n : ℕ) :
    (1 - (1 / 2 : ℝ) ^ (n + 1)) * inhomM (n + 1) =
      -Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) +
        inhomM n / ((n + 1 : ℕ) : ℝ) - inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [inhomM_succ, mul_div_cancel₀ _ (one_sub_half_pow_pos n).ne']

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_neg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hexp_q : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at hexp_neg; linarith
  have hexp_h : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
    linarith [mul_le_mul hexp_q hexp_q (Real.exp_pos _).le (by norm_num)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_h

/-- Explicit factorial-exponential bound `|inhomM n| ≤ 6 * 4 ^ n / n!` for every `n : ℕ`. -/
theorem abs_inhomM_le (n : ℕ) : |inhomM n| ≤ 6 * 4 ^ n / (n ! : ℝ) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf_lt : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hB_bound : ∀ k : ℕ, inhomB k ≤ (2 / Real.log 2) * (2 ^ k / (k ! : ℝ)) := fun k ↦ by
    rw [inhomB_apply]
    exact mul_le_mul_of_nonneg_left (homCoeff_le_two_pow_div_factorial k)
      (div_nonneg (by norm_num) hlog_pos.le)
  induction n with
  | zero => simp
  | succ n ih =>
    have hden_ge := one_sub_half_pow_ge_half n
    have hden_pos := one_sub_half_pow_pos n
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
    have hfac1_eq : (((n + 1)! : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1 : |-Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1)| =
        Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) := by
      have hB := (inhomB_pos (n + 1)).le
      have hnonneg : 0 ≤ Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) := by positivity
      rw [abs_of_nonpos (by linarith)]; ring
    have htri : |inhomM (n + 1)| ≤
        2 * (Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) +
          |inhomM n| / ((n + 1 : ℕ) : ℝ) + inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [inhomM_succ, abs_div, abs_of_pos hden_pos, div_eq_mul_inv, mul_comm _ (1 - _)⁻¹]
      refine mul_le_mul (by simpa using inv_anti₀ (by norm_num) hden_ge) ?_ (abs_nonneg _)
        (by norm_num)
      calc |(-Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) +
              inhomM n / ((n + 1 : ℕ) : ℝ) - inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2)|
          ≤ |-Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) +
              inhomM n / ((n + 1 : ℕ) : ℝ)| + |inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2| := abs_sub _ _
        _ ≤ |-Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1)| +
              |inhomM n / ((n + 1 : ℕ) : ℝ)| + |inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by
            rw [h1, abs_div, abs_of_pos hn1_pos,
              abs_of_nonneg (div_nonneg (inhomB_pos n).le (sq_nonneg _))]
    have hterm1 : 2 * (Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1)) ≤
        4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by
      have hB1 := hB_bound (n + 1)
      have hpow4 : (4 : ℝ) ≤ 4 ^ (n + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos n)
      calc 2 * (Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1))
          ≤ 2 * (Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) *
              ((2 / Real.log 2) * (2 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ)))) := by gcongr
        _ = 4 / (((n + 1)! : ℕ) : ℝ) := by
            rw [one_div, inv_pow]; have : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
            have : Real.log 2 ≠ 0 := hlog_pos.ne'; field_simp; ring
        _ ≤ 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by gcongr
    have hterm2 : 2 * (|inhomM n| / ((n + 1 : ℕ) : ℝ)) ≤
        3 * 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) :=
      calc 2 * (|inhomM n| / ((n + 1 : ℕ) : ℝ))
          ≤ 2 * ((6 * 4 ^ n / (n ! : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by gcongr
        _ = 3 * 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by
            rw [hfac1_eq, pow_succ]; field_simp; ring
    have hterm3 : 2 * (inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        2 * 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by
      have hBn := hB_bound n
      have h2div : 2 / Real.log 2 ≤ 4 := (div_le_iff₀ hlog_pos).mpr (by linarith)
      have h2pow_le : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have hn1_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc 2 * (inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ 2 * (((2 / Real.log 2) * (2 ^ n / (n ! : ℝ))) / ((n + 1 : ℕ) : ℝ) ^ 2) := by gcongr
        _ ≤ 2 * ((4 * (4 ^ n / (n ! : ℝ))) / ((n + 1 : ℕ) : ℝ) ^ 2) := by gcongr
        _ = 2 * 4 ^ (n + 1) / ((((n + 1)! : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            rw [hfac1_eq, pow_succ]; field_simp; ring
        _ ≤ 2 * 4 ^ (n + 1) / ((((n + 1)! : ℕ) : ℝ) * 1) := by gcongr
        _ = 2 * 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by rw [mul_one]
    calc |inhomM (n + 1)|
        ≤ 2 * (Real.log 2 * (1 / 2 : ℝ) ^ (n + 1) * inhomB (n + 1) +
            |inhomM n| / ((n + 1 : ℕ) : ℝ) + inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) := htri
      _ ≤ 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) + 3 * 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) +
            2 * 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by linarith
      _ = 6 * 4 ^ (n + 1) / (((n + 1)! : ℕ) : ℝ) := by ring

private lemma summable_powerSeries_of_bound {c : ℕ → ℝ} {C r : ℝ}
    (hc : ∀ n, |c n| ≤ C * r ^ n / (n ! : ℝ)) (t : ℝ) : Summable fun n : ℕ ↦ c n * t ^ n := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (r * |t|)).mul_left C)
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c n| * |t| ^ n ≤ (C * r ^ n / (n ! : ℝ)) * |t| ^ n := by gcongr; exact hc n
    _ = C * ((r * |t|) ^ n / (n ! : ℝ)) := by rw [mul_pow]; ring

private lemma continuous_powerSeries_of_bound {c : ℕ → ℝ} {C r : ℝ}
    (hc : ∀ n, |c n| ≤ C * r ^ n / (n ! : ℝ)) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    Continuous fun t : ℝ ↦ ∑' n : ℕ, c n * t ^ n := by
  rw [continuous_iff_continuousAt]
  intro t
  set R : ℝ := |t| + 1
  have hunif : TendstoUniformlyOn (fun N x ↦ ∑ n ∈ Finset.range N, c n * x ^ n)
      (fun x ↦ ∑' n : ℕ, c n * x ^ n) atTop (Icc (-R) R) := by
    refine tendstoUniformlyOn_tsum_nat
      ((Real.summable_pow_div_factorial (r * |R|)).mul_left C) fun n x hx ↦ ?_
    have hx_abs : |x| ≤ |R| :=
      abs_le.mpr ⟨(neg_le_neg (le_abs_self R)).trans hx.1, hx.2.trans (le_abs_self R)⟩
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |c n| * |x| ^ n ≤ (C * r ^ n / (n ! : ℝ)) * |R| ^ n :=
          mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg x) hx_abs n)
            (pow_nonneg (abs_nonneg x) n) (by positivity)
      _ = C * ((r * |R|) ^ n / (n ! : ℝ)) := by rw [mul_pow]; ring
  have hcont_on : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, c n * x ^ n) (Icc (-R) R) :=
    hunif.continuousOn (Frequently.of_forall fun _ ↦
      continuousOn_finsetSum _ fun n _ ↦ by fun_prop)
  refine hcont_on.continuousAt (mem_of_superset (Ioo_mem_nhds ?_ ?_) Ioo_subset_Icc_self)
  · linarith [neg_abs_le t]
  · linarith [le_abs_self t]

/-- The power series `∑' n, inhomM n * t ^ n` is summable for every `t : ℝ`. -/
theorem summable_inhomM_mul_pow (t : ℝ) : Summable fun n : ℕ ↦ inhomM n * t ^ n :=
  summable_powerSeries_of_bound abs_inhomM_le t

/-- Entire analytic series `inhomMSeries t = ∑' n, inhomM n * t ^ n`. -/
noncomputable def inhomMSeries (t : ℝ) : ℝ := ∑' n : ℕ, inhomM n * t ^ n

/-- Function-level definitional equality for `MeasureTheory.inhomMSeries`. -/
theorem inhomMSeries_def : inhomMSeries = fun t : ℝ ↦ ∑' n : ℕ, inhomM n * t ^ n := rfl

/-- Pointwise series expansion of `MeasureTheory.inhomMSeries`. -/
theorem inhomMSeries_apply (t : ℝ) : inhomMSeries t = ∑' n : ℕ, inhomM n * t ^ n := rfl

/-- Continuity of `MeasureTheory.inhomMSeries` on `ℝ`. -/
theorem continuous_inhomMSeries : Continuous inhomMSeries := by
  simpa [inhomMSeries_def] using
    continuous_powerSeries_of_bound abs_inhomM_le (by norm_num) (by norm_num)

/-- Normalization `inhomMSeries 0 = 1`. -/
@[simp, grind =]
theorem inhomMSeries_zero : inhomMSeries 0 = 1 := by
  rw [inhomMSeries_apply, tsum_eq_single 0] <;> simp +contextual

/-- Term-by-term integration of `MeasureTheory.inhomMSeries` on `[0, t]`:
`∫ s in 0..t, inhomMSeries s = ∑' n, (inhomM n / (n + 1)) * t ^ (n + 1)`. -/
theorem integral_inhomMSeries (t : ℝ) :
    ∫ s in (0 : ℝ)..t, inhomMSeries s =
      ∑' n : ℕ, (inhomM n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1) := by
  have hhasSum : HasSum (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, inhomM n * s ^ n)
      (∫ s in (0 : ℝ)..t, inhomMSeries s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ 6 * ((4 * |t|) ^ n / (n ! : ℝ)))
      (fun n ↦ (by fun_prop : Continuous fun s : ℝ ↦ inhomM n * s ^ n).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun s hs ↦ ?_)
      (ae_of_all _ fun _ _ ↦ (Real.summable_pow_div_factorial (4 * |t|)).mul_left 6)
      intervalIntegrable_const (ae_of_all _ fun s _ ↦ (summable_inhomM_mul_pow s).hasSum)
    have hs_abs : |s| ≤ |t| := abs_le.mpr
      (uIcc_subset_Icc ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩ (abs_le.mp le_rfl)
        (uIoc_subset_uIcc hs))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |inhomM n| * |s| ^ n ≤ (6 * 4 ^ n / (n ! : ℝ)) * |t| ^ n :=
          mul_le_mul (abs_inhomM_le n) (pow_le_pow_left₀ (abs_nonneg s) hs_abs n)
            (pow_nonneg (abs_nonneg s) n) (by positivity)
      _ = 6 * ((4 * |t|) ^ n / (n ! : ℝ)) := by rw [mul_pow]; ring
  rw [← hhasSum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  push_cast; ring

/-- Particular logarithmic-analytic solution `inhomParticularSol t = inhomMSeries t +
Real.log t * inhomBSeries t` of the inhomogeneous equation
`x t = ∫ s in 0..t, x s + x (t / 2) + 2` for `t > 0`. -/
noncomputable def inhomParticularSol (t : ℝ) : ℝ :=
  inhomMSeries t + Real.log t * inhomBSeries t

/-- Function-level definitional equality for `MeasureTheory.inhomParticularSol`. -/
theorem inhomParticularSol_def :
    inhomParticularSol = fun t : ℝ ↦ inhomMSeries t + Real.log t * inhomBSeries t := rfl

/-- Pointwise evaluation of `MeasureTheory.inhomParticularSol`. -/
theorem inhomParticularSol_apply (t : ℝ) :
    inhomParticularSol t = inhomMSeries t + Real.log t * inhomBSeries t := rfl

/-- Continuity of `MeasureTheory.inhomParticularSol` on `(0, ∞)`. -/
theorem continuousOn_inhomParticularSol_Ioi : ContinuousOn inhomParticularSol (Ioi 0) := by
  rw [inhomParticularSol_def]
  exact continuous_inhomMSeries.continuousOn.add
    ((Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).mul continuous_inhomBSeries.continuousOn)

private noncomputable def inhomBSeriesTail (s : ℝ) : ℝ := ∑' k : ℕ, inhomB (k + 1) * s ^ k

private lemma continuous_inhomBSeriesTail : Continuous inhomBSeriesTail := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : ∀ k : ℕ, |inhomB (k + 1)| ≤ (4 / Real.log 2) * (2 : ℝ) ^ k / (k ! : ℝ) := fun k ↦ by
    rw [abs_of_pos (inhomB_pos (k + 1))]
    have hB : inhomB (k + 1) ≤ (2 / Real.log 2) * (2 ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) := by
      rw [inhomB_apply]
      exact mul_le_mul_of_nonneg_left (homCoeff_le_two_pow_div_factorial (k + 1))
        (div_nonneg (by norm_num) hlog.le)
    have hfac_le : (k ! : ℝ) ≤ (((k + 1)! : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
    calc inhomB (k + 1) ≤ (2 / Real.log 2) * (2 ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) := hB
      _ ≤ (2 / Real.log 2) * (2 ^ (k + 1) / (k ! : ℝ)) := by gcongr
      _ = (4 / Real.log 2) * (2 : ℝ) ^ k / (k ! : ℝ) := by rw [pow_succ']; ring
  exact continuous_powerSeries_of_bound hbound (div_nonneg (by norm_num) hlog.le) (by norm_num)

private lemma log_mul_inhomBSeries_eq (s : ℝ) :
    Real.log s * inhomBSeries s =
      (2 / Real.log 2) * Real.log s + (s * Real.log s) * inhomBSeriesTail s := by
  have hB : inhomBSeries s = 2 / Real.log 2 + s * inhomBSeriesTail s := by
    rw [inhomBSeries_apply, (summable_inhomB_mul_pow s).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, inhomB_zero]
    congr 1
    rw [inhomBSeriesTail, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_succ']; ring
  rw [hB]; ring

/-- Interval integrability of `MeasureTheory.inhomParticularSol` on `[0, t]` for every `t : ℝ`. -/
theorem intervalIntegrable_inhomParticularSol (t : ℝ) :
    IntervalIntegrable inhomParticularSol volume 0 t := by
  have hcongr : inhomParticularSol = fun s : ℝ ↦
      inhomMSeries s + ((2 / Real.log 2) * Real.log s + (s * Real.log s) * inhomBSeriesTail s) :=
    funext fun s ↦ by rw [inhomParticularSol_apply, log_mul_inhomBSeries_eq]
  rw [hcongr]
  exact (continuous_inhomMSeries.intervalIntegrable 0 t).add
    ((intervalIntegrable_log'.const_mul (2 / Real.log 2)).add
      ((Real.continuous_mul_log.mul continuous_inhomBSeriesTail).intervalIntegrable 0 t))

private lemma integral_pow_mul_log (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, Real.log s * s ^ n =
      Real.log t * (t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) -
        t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  let F : ℝ → ℝ := fun s ↦
    (s * Real.log s) * (s ^ n / ((n + 1 : ℕ) : ℝ)) - s ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hF_cont : Continuous F :=
    (Real.continuous_mul_log.mul ((continuous_pow n).div_const _)).sub
      ((continuous_pow (n + 1)).div_const _)
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt F (Real.log s * s ^ n) s := by
    intro s hs
    have hsub := ((Real.hasDerivAt_mul_log hs.1.ne').mul
      ((hasDerivAt_pow n s).div_const ((n + 1 : ℕ) : ℝ))).sub
      ((hasDerivAt_pow (n + 1) s).div_const (((n + 1 : ℕ) : ℝ) ^ 2))
    convert hsub using 1
    have hn1_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    cases n with
    | zero =>
      simp only [Nat.zero_add, pow_zero, Nat.cast_zero, zero_mul, mul_zero,
        add_zero, Nat.cast_one, one_pow, div_one, mul_one]
      ring
    | succ m =>
      have hm_eq : s * s ^ m = s ^ (m + 1) := (pow_succ' s m).symm
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp; rw [mul_assoc (Real.log s * (↑m + 1)), hm_eq]; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.log s * s ^ n) volume 0 t := by
    cases n with
    | zero => simp [intervalIntegrable_log']
    | succ m =>
      rw [show (fun s : ℝ ↦ Real.log s * s ^ (m + 1)) = fun s : ℝ ↦ (s * Real.log s) * s ^ m from
        funext fun s ↦ by rw [pow_succ']; ring]
      exact (Real.continuous_mul_log.mul (continuous_pow m)).intervalIntegrable 0 t
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hF_deriv hint
    (tendsto_nhdsWithin_of_tendsto_nhds hF_cont.continuousAt.tendsto)
    (tendsto_nhdsWithin_of_tendsto_nhds hF_cont.continuousAt.tendsto)
  have hF_zero : F 0 = 0 := by simp [F]
  rw [hres, hF_zero, sub_zero]; dsimp [F]; rw [pow_succ']; ring

private lemma summable_inhomB_div_pow_mul_pow (p : ℕ) (t : ℝ) :
    Summable fun n : ℕ ↦ (inhomB n / ((n + 1 : ℕ) : ℝ) ^ p) * t ^ (n + 1) := by
  refine Summable.of_norm_bounded ((summable_inhomB_mul_pow |t|).mul_left |t|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (inhomB_pos n) (by positivity)), abs_pow]
  have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ p := by
    exact_mod_cast Nat.one_le_pow p _ (Nat.succ_pos n)
  have hle : inhomB n / ((n + 1 : ℕ) : ℝ) ^ p ≤ inhomB n := div_le_self (inhomB_pos n).le hge
  calc (inhomB n / ((n + 1 : ℕ) : ℝ) ^ p) * |t| ^ (n + 1)
      ≤ inhomB n * |t| ^ (n + 1) := mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg t) _)
    _ = |t| * (inhomB n * |t| ^ n) := by rw [pow_succ']; ring

/-- Term-by-term integration of `MeasureTheory.inhomParticularSol` on `[0, t]` for `0 < t`. -/
theorem integral_inhomParticularSol {t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, inhomParticularSol s =
      (∑' n : ℕ, (inhomM n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1)) +
        Real.log t * (∑' n : ℕ, (inhomB n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1)) -
        ∑' n : ℕ, (inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) * t ^ (n + 1) := by
  have hint_M : IntervalIntegrable inhomMSeries volume 0 t :=
    continuous_inhomMSeries.intervalIntegrable 0 t
  have hint_logB : IntervalIntegrable (fun s : ℝ ↦ Real.log s * inhomBSeries s) volume 0 t := by
    rw [show (fun s : ℝ ↦ Real.log s * inhomBSeries s) = fun s : ℝ ↦
        (2 / Real.log 2) * Real.log s + (s * Real.log s) * inhomBSeriesTail s from
      funext log_mul_inhomBSeries_eq]
    exact (intervalIntegrable_log'.const_mul _).add
      ((Real.continuous_mul_log.mul continuous_inhomBSeriesTail).intervalIntegrable 0 t)
  have hhasSum_logB :
      HasSum (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, Real.log s * (inhomB n * s ^ n))
        (∫ s in (0 : ℝ)..t, Real.log s * inhomBSeries s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n s ↦ (inhomB n * t ^ n) * |Real.log s|)
      (fun n ↦ (Real.measurable_log.mul
        ((continuous_const.mul (continuous_pow n)).measurable)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun s hs ↦ ?_)
      (ae_of_all _ fun s _ ↦ (summable_inhomB_mul_pow t).mul_right |Real.log s|)
      (by simpa only [tsum_mul_right] using intervalIntegrable_log'.abs.const_mul _)
      (ae_of_all _ fun s _ ↦ ((summable_inhomB_mul_pow s).hasSum).mul_left (Real.log s))
    have hs_Ioc : s ∈ Ioc 0 t := uIoc_of_le ht.le ▸ hs
    have hB := (inhomB_pos n).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inhomB_pos n), abs_pow,
      abs_of_pos hs_Ioc.1]
    have hpow : s ^ n ≤ t ^ n := pow_le_pow_left₀ hs_Ioc.1.le hs_Ioc.2 n
    calc |Real.log s| * (inhomB n * s ^ n) ≤ |Real.log s| * (inhomB n * t ^ n) := by gcongr
      _ = (inhomB n * t ^ n) * |Real.log s| := mul_comm _ _
  have hterm : ∀ n : ℕ,
      (∫ s in (0 : ℝ)..t, Real.log s * (inhomB n * s ^ n)) =
        Real.log t * ((inhomB n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1)) -
          (inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) * t ^ (n + 1) := fun n ↦ by
    rw [show (fun s : ℝ ↦ Real.log s * (inhomB n * s ^ n)) =
        fun s : ℝ ↦ inhomB n * (Real.log s * s ^ n) from funext fun s ↦ by ring,
      intervalIntegral.integral_const_mul, integral_pow_mul_log n ht]
    ring
  have hs1 := summable_inhomB_div_pow_mul_pow 1 t
  have hs2 := summable_inhomB_div_pow_mul_pow 2 t
  simp only [pow_one] at hs1
  have hint_logB_eq : (∫ s in (0 : ℝ)..t, Real.log s * inhomBSeries s) =
      Real.log t * (∑' n : ℕ, (inhomB n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1)) -
        ∑' n : ℕ, (inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) * t ^ (n + 1) := by
    rw [← hhasSum_logB.tsum_eq]
    simp_rw [hterm]
    rw [(hs1.mul_left (Real.log t)).tsum_sub hs2, tsum_mul_left]
  have hsplit : (∫ s in (0 : ℝ)..t, inhomParticularSol s) =
      (∫ s in (0 : ℝ)..t, inhomMSeries s) + ∫ s in (0 : ℝ)..t, Real.log s * inhomBSeries s := by
    simpa [inhomParticularSol_def] using intervalIntegral.integral_add hint_M hint_logB
  rw [hsplit, integral_inhomMSeries, hint_logB_eq]; ring

/-- `MeasureTheory.inhomParticularSol` solves the inhomogeneous equation
`x t = ∫ s in 0..t, x s + x (t / 2) + 2` for every `t > 0`. -/
theorem inhomParticularSol_solves_eq6 {t : ℝ} (ht : 0 < t) :
    inhomParticularSol t =
      (∫ s in (0 : ℝ)..t, inhomParticularSol s) + inhomParticularSol (t / 2) + 2 := by
  have hlog_div : Real.log (t / 2) = Real.log t - Real.log 2 := Real.log_div ht.ne' (by norm_num)
  have hlog_eq :
      (∑' n : ℕ, (inhomB n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1)) + inhomBSeries (t / 2) =
        inhomBSeries t := by
    have h1 : (∑' n : ℕ, (inhomB n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1)) =
        (2 / Real.log 2) * ∫ s in (0 : ℝ)..t, homEigenfn s := by
      rw [integral_homEigenfn, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [inhomB_apply]; ring
    rw [h1, inhomBSeries_eq (t / 2), inhomBSeries_eq t, ← mul_add, ← homEigenfn_solves_eq7 t]
  have hm_t : inhomMSeries t = 1 + ∑' n : ℕ, inhomM (n + 1) * t ^ (n + 1) := by
    rw [inhomMSeries_apply, (summable_inhomM_mul_pow t).tsum_eq_zero_add]; simp
  have hm_half : inhomMSeries (t / 2) = 1 + ∑' n : ℕ, inhomM (n + 1) * (t / 2) ^ (n + 1) := by
    rw [inhomMSeries_apply, (summable_inhomM_mul_pow (t / 2)).tsum_eq_zero_add]; simp
  have hb_half : Real.log 2 * inhomBSeries (t / 2) =
      2 + ∑' n : ℕ, Real.log 2 * inhomB (n + 1) * (t / 2) ^ (n + 1) := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [inhomBSeries_apply, (summable_inhomB_mul_pow (t / 2)).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, inhomB_zero]
    rw [mul_add, mul_div_cancel₀ _ hlog2, ← tsum_mul_left]
    exact congrArg (2 + ·) (tsum_congr fun n ↦ by ring)
  have hs_M_half := (summable_nat_add_iff 1).mpr (summable_inhomM_mul_pow (t / 2))
  have hs_B_half : Summable fun n : ℕ ↦ Real.log 2 * inhomB (n + 1) * (t / 2) ^ (n + 1) := by
    simpa [mul_assoc] using
      ((summable_nat_add_iff 1).mpr (summable_inhomB_mul_pow (t / 2))).mul_left (Real.log 2)
  have hs_M_int : Summable fun n : ℕ ↦ (inhomM n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1) := by
    refine Summable.of_norm_bounded ((summable_inhomM_mul_pow |t|).abs.mul_left |t|) fun n ↦ ?_
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn1_pos, abs_pow]
    have hle : |inhomM n| / ((n + 1 : ℕ) : ℝ) ≤ |inhomM n| :=
      div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_pos n)
    calc (|inhomM n| / ((n + 1 : ℕ) : ℝ)) * |t| ^ (n + 1)
        ≤ |inhomM n| * |t| ^ (n + 1) := mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg t) _)
      _ = |t| * |inhomM n * |t| ^ n| := by rw [abs_mul, abs_pow, abs_abs, pow_succ']; ring
  have hs_B_int := summable_inhomB_div_pow_mul_pow 2 t
  have hnonlog : inhomMSeries t =
      (∑' n : ℕ, (inhomM n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1)) -
        (∑' n : ℕ, (inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) * t ^ (n + 1)) +
        inhomMSeries (t / 2) - Real.log 2 * inhomBSeries (t / 2) + 2 := by
    rw [hm_t, hm_half, hb_half]
    have hcomb :
        (∑' n : ℕ, (inhomM n / ((n + 1 : ℕ) : ℝ)) * t ^ (n + 1)) -
          (∑' n : ℕ, (inhomB n / ((n + 1 : ℕ) : ℝ) ^ 2) * t ^ (n + 1)) +
          (∑' n : ℕ, inhomM (n + 1) * (t / 2) ^ (n + 1)) -
          (∑' n : ℕ, Real.log 2 * inhomB (n + 1) * (t / 2) ^ (n + 1)) =
          ∑' n : ℕ, inhomM (n + 1) * t ^ (n + 1) := by
      rw [← hs_M_int.tsum_sub hs_B_int, ← (hs_M_int.sub hs_B_int).tsum_add hs_M_half,
        ← ((hs_M_int.sub hs_B_int).add hs_M_half).tsum_sub hs_B_half]
      refine tsum_congr fun n ↦ ?_
      rw [show (t / 2) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) * t ^ (n + 1) by
        rw [div_eq_mul_inv, mul_comm t, mul_pow, one_div]]
      linarith [congrArg (· * t ^ (n + 1)) (one_sub_half_pow_mul_inhomM n)]
    linarith
  rw [inhomParticularSol_apply t, integral_inhomParticularSol ht, inhomParticularSol_apply (t / 2),
    hlog_div, hnonlog, ← hlog_eq]; ring

end InhomogeneousSeries

/-! ### 2. General Solution on `(0, T]` -/

section GeneralSolution

/-- Every linear combination `c * homEigenfn t + inhomParticularSol t` solves the inhomogeneous
equation `x t = ∫ s in 0..t, x s + x (t / 2) + 2` for every `t > 0`. -/
theorem generalSol_solves_eq6 (c : ℝ) {t : ℝ} (ht : 0 < t) :
    c * homEigenfn t + inhomParticularSol t =
      (∫ s in (0 : ℝ)..t, (c * homEigenfn s + inhomParticularSol s)) +
        (c * homEigenfn (t / 2) + inhomParticularSol (t / 2)) + 2 := by
  have hint_hom : IntervalIntegrable (fun s : ℝ ↦ c * homEigenfn s) volume 0 t :=
    (continuous_const.mul continuous_homEigenfn).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add hint_hom (intervalIntegrable_inhomParticularSol t),
    intervalIntegral.integral_const_mul]
  linarith [congrArg (c * ·) (homEigenfn_solves_eq7 t), inhomParticularSol_solves_eq6 ht]

private lemma geom_sum_half_le (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

private lemma eq_zero_on_small_Icc_of_homEq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4)
    {d : ℝ → ℝ} (hd_cont : ContinuousOn d (Icc 0 r)) (hd0 : d 0 = 0)
    (hd_eq : ∀ t ∈ Icc 0 r, d t = (∫ s in (0 : ℝ)..t, d s) + d (t / 2)) :
    EqOn d 0 (Icc 0 r) := by
  obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hr0⟩⟩ hd_cont.abs
  set M : ℝ := |d t₀|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hdiv_mem : ∀ t ∈ Icc 0 r, ∀ k : ℕ, t / 2 ^ k ∈ Icc 0 r := fun t ht k ↦
    ⟨div_nonneg ht.1 (by positivity), (div_le_self ht.1 (one_le_pow₀ (by norm_num))).trans ht.2⟩
  have hiter : ∀ (N : ℕ) t, t ∈ Icc 0 r →
      d t = (∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t / 2 ^ k), d s) + d (t / 2 ^ N) := by
    intro N; induction N with
    | zero => intro t _; simp
    | succ N ih =>
      intro t ht
      rw [ih t ht, Finset.sum_range_succ, add_assoc]
      congr 1
      rw [hd_eq (t / 2 ^ N) (hdiv_mem t ht N), show (t / 2 ^ N) / 2 = t / 2 ^ (N + 1) by ring]
  have hstep : ∀ N : ℕ, M ≤ 2 * r * M + |d (t₀ / 2 ^ N)| := fun N ↦ by
    have hint_le : ∀ k : ℕ, |∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s| ≤ M * (r / 2 ^ k) := fun k ↦ by
      have hk_mem := hdiv_mem t₀ ht₀ k
      have hk_abs : |(t₀ / 2 ^ k) - 0| ≤ r / 2 ^ k := by
        rw [sub_zero, abs_of_nonneg hk_mem.1]
        exact div_le_div_of_nonneg_right ht₀.2 (by positivity)
      have hnle : ‖∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s‖ ≤ M * |(t₀ / 2 ^ k) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        simpa [Real.norm_eq_abs] using ht₀_max (uIcc_subset_Icc ⟨le_rfl, hr0⟩ hk_mem
          (uIoc_subset_uIcc hs))
      exact hnle.trans (mul_le_mul_of_nonneg_left hk_abs hM0)
    have hsum_le : |∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s| ≤ 2 * r * M :=
      calc |∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s|
          ≤ ∑ k ∈ Finset.range N, |∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, M * (r / 2 ^ k) := Finset.sum_le_sum fun k _ ↦ hint_le k
        _ = M * r * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
              rw [one_div, inv_pow, mul_assoc, ← div_eq_mul_inv]
        _ ≤ M * r * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le N) (mul_nonneg hM0 hr0)
        _ = 2 * r * M := by ring
    calc M = |d t₀| := rfl
      _ = |(∑ k ∈ Finset.range N, ∫ s in (0 : ℝ)..(t₀ / 2 ^ k), d s) + d (t₀ / 2 ^ N)| := by
          rw [hiter N t₀ ht₀]
      _ ≤ 2 * r * M + |d (t₀ / 2 ^ N)| := (abs_add_le _ _).trans (add_le_add_left hsum_le _)
  have htend_arg : Tendsto (fun N : ℕ ↦ t₀ / 2 ^ N) atTop (𝓝[Icc 0 r] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun N ↦ hdiv_mem t₀ ht₀ N)
    simpa [div_eq_mul_inv, one_div, inv_pow] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have htend_val : Tendsto (fun N : ℕ ↦ 2 * r * M + |d (t₀ / 2 ^ N)|) atTop (𝓝 (2 * r * M)) := by
    have hd_lim := (hd_cont.abs 0 ⟨le_rfl, hr0⟩).tendsto.comp htend_arg
    simpa [hd0] using tendsto_const_nhds.add hd_lim
  have hM0_eq : M = 0 := by nlinarith [ge_of_tendsto htend_val (Eventually.of_forall hstep)]
  intro t ht; rw [Pi.zero_apply, ← abs_eq_zero]
  exact le_antisymm ((ht₀_max ht).trans_eq hM0_eq) (abs_nonneg _)

private lemma eq_zero_on_double_Icc_of_homEq {r₀ R : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ ≤ R)
    (hR2 : R ≤ 2 * r₀) {d : ℝ → ℝ} (hd_cont : ContinuousOn d (Icc 0 R))
    (hd_prev : EqOn d 0 (Icc 0 r₀))
    (hd_eq : ∀ t ∈ Icc 0 R, d t = (∫ s in (0 : ℝ)..t, d s) + d (t / 2)) :
    EqOn d 0 (Icc 0 R) := by
  have hsub_pos : Icc r₀ R ⊆ Icc 0 R := Icc_subset_Icc_left hr₀.le
  let K₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hK₁ : ContinuousOn K₁.uncurry (Icc r₀ R ×ˢ Icc r₀ R) := continuousOn_const
  have hd_sol_pos : IsVolterraSecondKindSolutionOn K₁ r₀ R 0 d := by
    refine ⟨hd_cont.mono hsub_pos, fun t ht ↦ ?_⟩
    have hhalf0 : d (t / 2) = 0 := hd_prev ⟨by linarith [ht.1, hr₀], by linarith [ht.2, hR2]⟩
    have hint0r : IntervalIntegrable d volume 0 r₀ :=
      (hd_cont.mono (Icc_subset_Icc_right hrR)).intervalIntegrable_of_Icc hr₀.le
    have hintrt : IntervalIntegrable d volume r₀ t :=
      (hd_cont.mono ((Icc_subset_Icc_right ht.2).trans hsub_pos)).intervalIntegrable_of_Icc ht.1
    have hzero_int : (∫ s in (0 : ℝ)..r₀, d s) = 0 := by
      simpa using intervalIntegral.integral_congr fun s hs ↦ hd_prev (uIcc_of_le hr₀.le ▸ hs)
    have hdt := hd_eq t (hsub_pos ht)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0r hintrt, hzero_int, zero_add,
      hhalf0, add_zero] at hdt
    rw [hdt, show volterraOp K₁ r₀ d t = ∫ s in r₀..t, d s by simp [K₁, volterraOp_apply],
      sub_self, Pi.zero_apply]
  have heq_pos : EqOn d 0 (Icc r₀ R) :=
    hd_sol_pos.eqOn hK₁ ⟨continuousOn_const, fun t _ ↦ by simp⟩
  intro t ht
  rcases le_or_gt t r₀ with htr | htg
  · exact hd_prev ⟨ht.1, htr⟩
  · exact heq_pos ⟨htg.le, ht.2⟩

/-- **Uniqueness for solutions of the inhomogeneous equation on `(0, T]`.** If `0 < T`, `y` is
continuous on `[0, T]`, `x t = y t + inhomParticularSol t` on `(0, T]`, and `x` solves
`x t = ∫ s in 0..t, x s + x (t / 2) + 2` on `(0, T]`, then `x t = y 0 * homEigenfn t +
inhomParticularSol t` for every `t ∈ (0, T]`. -/
theorem eqOn_generalSol_of_sub_continuousOn {T : ℝ} (hT : 0 < T) {x y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hxy : ∀ t ∈ Ioc 0 T, x t = y t + inhomParticularSol t)
    (hx_eq : ∀ t ∈ Ioc 0 T, x t = (∫ s in (0 : ℝ)..t, x s) + x (t / 2) + 2) :
    ∀ t ∈ Ioc 0 T, x t = y 0 * homEigenfn t + inhomParticularSol t := by
  have hy_eq : ∀ t ∈ Icc 0 T, y t = (∫ s in (0 : ℝ)..t, y s) + y (t / 2) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have ht_Ioc : t ∈ Ioc 0 T := ⟨ht_pos, ht.2⟩
      have hhalf_Ioc : t / 2 ∈ Ioc 0 T := ⟨by positivity, by linarith [ht.2]⟩
      have hint_congr :
          (∫ s in (0 : ℝ)..t, x s) = ∫ s in (0 : ℝ)..t, (y s + inhomParticularSol s) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
        have hs_Ioc : s ∈ Ioc 0 t := uIoc_of_le ht_pos.le ▸ hs
        exact hxy s ⟨hs_Ioc.1, hs_Ioc.2.trans ht.2⟩
      have hint_y : IntervalIntegrable y volume 0 t :=
        (hy_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht_pos.le
      have hint_add : (∫ s in (0 : ℝ)..t, (y s + inhomParticularSol s)) =
          (∫ s in (0 : ℝ)..t, y s) + ∫ s in (0 : ℝ)..t, inhomParticularSol s :=
        intervalIntegral.integral_add hint_y (intervalIntegrable_inhomParticularSol t)
      have hxt := hx_eq t ht_Ioc
      rw [hxy t ht_Ioc, hxy (t / 2) hhalf_Ioc, hint_congr, hint_add] at hxt
      linarith [inhomParticularSol_solves_eq6 ht_pos]
  let d : ℝ → ℝ := fun t ↦ y t - y 0 * homEigenfn t
  have hd_cont : ContinuousOn d (Icc 0 T) :=
    hy_cont.sub (continuous_const.mul continuous_homEigenfn).continuousOn
  have hd0 : d 0 = 0 := by simp [d]
  have hd_eq : ∀ t ∈ Icc 0 T, d t = (∫ s in (0 : ℝ)..t, d s) + d (t / 2) := fun t ht ↦ by
    have hint_y : IntervalIntegrable y volume 0 t :=
      (hy_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hint_h : IntervalIntegrable (fun s ↦ y 0 * homEigenfn s) volume 0 t :=
      (continuous_const.mul continuous_homEigenfn).intervalIntegrable 0 t
    have hint_sub : (∫ s in (0 : ℝ)..t, d s) =
        (∫ s in (0 : ℝ)..t, y s) - y 0 * ∫ s in (0 : ℝ)..t, homEigenfn s := by
      change (∫ s in (0 : ℝ)..t, y s - y 0 * homEigenfn s) = _
      rw [intervalIntegral.integral_sub hint_y hint_h, intervalIntegral.integral_const_mul]
    dsimp [d]; rw [hint_sub, hy_eq t ht, homEigenfn_solves_eq7 t]; ring
  have hd_zero : EqOn d 0 (Icc 0 T) := by
    rcases le_or_gt T (1 / 4) with hTle | hTgt
    · exact eq_zero_on_small_Icc_of_homEq hT.le hTle hd_cont hd0 hd_eq
    · have hbase : EqOn d 0 (Icc 0 (1 / 4 : ℝ)) := by
        have hsub : Icc 0 (1 / 4 : ℝ) ⊆ Icc 0 T := Icc_subset_Icc_right hTgt.le
        exact eq_zero_on_small_Icc_of_homEq (by norm_num) le_rfl (hd_cont.mono hsub) hd0
          fun t ht ↦ hd_eq t (hsub ht)
      have hind : ∀ n : ℕ, EqOn d 0 (Icc 0 (min T (2 ^ n * (1 / 4 : ℝ)))) := fun n ↦ by
        induction n with
        | zero =>
          have hmin0 : min T ((2 : ℝ) ^ 0 * (1 / 4 : ℝ)) = 1 / 4 := by
            simpa using min_eq_right hTgt.le
          rw [hmin0]; exact hbase
        | succ n ih =>
          set r₀ : ℝ := min T (2 ^ n * (1 / 4 : ℝ))
          set R : ℝ := min T (2 ^ (n + 1) * (1 / 4 : ℝ))
          have hr₀_pos : 0 < r₀ := lt_min (lt_of_lt_of_le (by norm_num) hTgt.le) (by positivity)
          have hrR : r₀ ≤ R := min_le_min le_rfl (by
            have hpow : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
            nlinarith)
          have hR2 : R ≤ 2 * r₀ := by
            rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
            exact le_min (le_trans (min_le_left _ _) (by linarith))
              (le_trans (min_le_right _ _) (le_of_eq (by rw [pow_succ']; ring)))
          have hsub : Icc 0 R ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_left _ _)
          exact eq_zero_on_double_Icc_of_homEq hr₀_pos hrR hR2 (hd_cont.mono hsub) ih
            fun t ht ↦ hd_eq t (hsub ht)
      obtain ⟨N, hN⟩ := exists_nat_gt (4 * T)
      have hN_real : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
      have hmin : min T ((2 : ℝ) ^ N * (1 / 4 : ℝ)) = T := min_eq_left (by linarith)
      have hindN := hind N; rwa [hmin] at hindN
  intro t ht
  have hdt : d t = 0 := hd_zero ⟨ht.1.le, ht.2⟩
  dsimp [d] at hdt; rw [hxy t ht]; linarith

end GeneralSolution

/-! ### 3. Erratum Counterexamples -/

section Errata

/-- Coefficient recurrence `b_0 = 2 / Real.log 2`, `b_1 = 4 / Real.log 2`, and
`b_{n+2} = (2 ^ (n + 2) / (2 ^ (n + 2) - 1)) * b_{n+1}`, omitting the `1 / (n + 2)` factor from
`MeasureTheory.inhomB`. -/
noncomputable def paperInhomB : ℕ → ℝ
  | 0 => 2 / Real.log 2
  | 1 => 4 / Real.log 2
  | n + 2 => (2 ^ (n + 2) / (2 ^ (n + 2) - 1)) * paperInhomB (n + 1)

/-- Value of `MeasureTheory.paperInhomB` at `0`. -/
@[simp, grind =]
theorem paperInhomB_zero : paperInhomB 0 = 2 / Real.log 2 := rfl

/-- Value of `MeasureTheory.paperInhomB` at `1`. -/
@[simp, grind =]
theorem paperInhomB_one : paperInhomB 1 = 4 / Real.log 2 := rfl

/-- Step recurrence for `MeasureTheory.paperInhomB (n + 2)`. -/
@[grind =]
theorem paperInhomB_add_two (n : ℕ) :
    paperInhomB (n + 2) = (2 ^ (n + 2) / (2 ^ (n + 2) - 1)) * paperInhomB (n + 1) := rfl

/-- `paperInhomB` fails the `i = 2` coefficient identity `(1 - 1 / 2 ^ 2) * b_2 = b_1 / 2`. -/
theorem paperInhomB_two_ne : (1 - (1 / 2 : ℝ) ^ 2) * paperInhomB 2 ≠ paperInhomB 1 / 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [paperInhomB_add_two 0, paperInhomB_one]
  intro h
  have h2 : (2 : ℝ) / Real.log 2 = 0 := by
    have : (1 - (1 / 2 : ℝ) ^ 2) * (2 ^ 2 / (2 ^ 2 - 1) * (4 / Real.log 2)) = 4 / Real.log 2 := by
      ring
    linarith [show (4 / Real.log 2) / 2 = 2 / Real.log 2 by ring]
  exact absurd (div_eq_zero_iff.mp h2) (by norm_num [hlog])

/-- The power series formed from `MeasureTheory.paperInhomB` fails to converge at `t = 1`. -/
theorem not_summable_paperInhomB_at_one :
    ¬ Summable (fun n : ℕ ↦ paperInhomB n * (1 : ℝ) ^ n) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hge : ∀ n : ℕ, 4 / Real.log 2 ≤ paperInhomB (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [paperInhomB_add_two n]
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (n + 2) := one_lt_pow₀ (by norm_num) (by omega)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 2) / ((2 : ℝ) ^ (n + 2) - 1) :=
        (one_le_div (by linarith)).mpr (by linarith)
      calc 4 / Real.log 2 ≤ paperInhomB (n + 1) := ih
        _ = 1 * paperInhomB (n + 1) := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ (n + 2) / ((2 : ℝ) ^ (n + 2) - 1)) * paperInhomB (n + 1) :=
            mul_le_mul_of_nonneg_right hge1 (le_trans (div_pos (by norm_num) hlog_pos).le ih)
  intro hsum
  have hlim := hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have hle0 : 4 / Real.log 2 ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall fun n ↦ by simpa using hge n)
  linarith [div_pos (by norm_num : (0 : ℝ) < 4) hlog_pos]

/-- Scalar `(-Real.log 2 * (1 / 2) * inhomB 1 - 2 / Real.log 2) / (1 - 1 / 2)`, omitting the
`+ 1` term from `MeasureTheory.inhomM 1`. -/
noncomputable def paperInhomM1 : ℝ :=
  (-Real.log 2 * (1 / 2 : ℝ) * inhomB 1 - 2 / Real.log 2) / (1 - (1 / 2 : ℝ))

/-- Simplified value `paperInhomM1 = -4 - 4 / Real.log 2`. -/
theorem paperInhomM1_eq : paperInhomM1 = -4 - 4 / Real.log 2 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [paperInhomM1, inhomB_one]
  field_simp; ring

/-- Coefficient sequence obtained from `paperInhomM1` at `1` and the same `inhomM` recurrence
for `n + 2`. -/
noncomputable def paperInhomM : ℕ → ℝ
  | 0 => 1
  | 1 => paperInhomM1
  | n + 2 =>
    (-Real.log 2 * (1 / 2 : ℝ) ^ (n + 2) * inhomB (n + 2) +
        paperInhomM (n + 1) / ((n + 2 : ℕ) : ℝ) -
        inhomB (n + 1) / ((n + 2 : ℕ) : ℝ) ^ 2) /
      (1 - (1 / 2 : ℝ) ^ (n + 2))

/-- Value of `MeasureTheory.paperInhomM` at `0`. -/
@[simp, grind =]
theorem paperInhomM_zero : paperInhomM 0 = 1 := rfl

/-- Value of `MeasureTheory.paperInhomM` at `1`. -/
@[simp, grind =]
theorem paperInhomM_one : paperInhomM 1 = paperInhomM1 := rfl

/-- Step recurrence for `MeasureTheory.paperInhomM (n + 2)`. -/
@[grind =]
theorem paperInhomM_add_two (n : ℕ) :
    paperInhomM (n + 2) =
      (-Real.log 2 * (1 / 2 : ℝ) ^ (n + 2) * inhomB (n + 2) +
          paperInhomM (n + 1) / ((n + 2 : ℕ) : ℝ) -
          inhomB (n + 1) / ((n + 2 : ℕ) : ℝ) ^ 2) /
        (1 - (1 / 2 : ℝ) ^ (n + 2)) := rfl

/-- Exact discrepancy `paperInhomM (n + 1) - inhomM (n + 1) = -homCoeff (n + 1)` for every
`n : ℕ`. -/
theorem paperInhomM_succ_sub_inhomM (n : ℕ) :
    paperInhomM (n + 1) - inhomM (n + 1) = -homCoeff (n + 1) := by
  induction n with
  | zero =>
    rw [paperInhomM_one, paperInhomM1_eq, inhomM_one, homCoeff_succ, homCoeff_zero]; norm_num
  | succ n ih =>
    have hden_ne : 1 - (1 / 2 : ℝ) ^ (n + 2) ≠ 0 := (one_sub_half_pow_pos (n + 1)).ne'
    have hpm : (1 - (1 / 2 : ℝ) ^ (n + 2)) * paperInhomM (n + 2) =
        -Real.log 2 * (1 / 2 : ℝ) ^ (n + 2) * inhomB (n + 2) +
          paperInhomM (n + 1) / ((n + 2 : ℕ) : ℝ) -
          inhomB (n + 1) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
      rw [paperInhomM_add_two n, mul_div_cancel₀ _ hden_ne]
    refine mul_left_cancel₀ hden_ne ?_
    calc (1 - (1 / 2 : ℝ) ^ (n + 2)) * (paperInhomM (n + 2) - inhomM (n + 2))
        = (1 - (1 / 2 : ℝ) ^ (n + 2)) * paperInhomM (n + 2) -
            (1 - (1 / 2 : ℝ) ^ (n + 2)) * inhomM (n + 2) := by ring
      _ = (paperInhomM (n + 1) - inhomM (n + 1)) / ((n + 2 : ℕ) : ℝ) := by
          rw [hpm, one_sub_half_pow_mul_inhomM (n + 1)]; ring
      _ = (-homCoeff (n + 1)) / ((n + 2 : ℕ) : ℝ) := by rw [ih]
      _ = (1 - (1 / 2 : ℝ) ^ (n + 2)) * (-homCoeff (n + 2)) := by
          rw [neg_div, ← one_sub_half_pow_mul_homCoeff (n + 1)]; ring

/-- The power series `∑' n, paperInhomM n * t ^ n` is summable for every `t : ℝ`. -/
theorem summable_paperInhomM_mul_pow (t : ℝ) : Summable fun n : ℕ ↦ paperInhomM n * t ^ n := by
  rw [← summable_nat_add_iff 1]
  have heq : (fun n : ℕ ↦ paperInhomM (n + 1) * t ^ (n + 1)) =
      fun n : ℕ ↦ inhomM (n + 1) * t ^ (n + 1) - homCoeff (n + 1) * t ^ (n + 1) := by
    ext n; linarith [congrArg (· * t ^ (n + 1)) (paperInhomM_succ_sub_inhomM n)]
  rw [heq]
  exact ((summable_nat_add_iff 1).mpr (summable_inhomM_mul_pow t)).sub
    ((summable_nat_add_iff 1).mpr (summable_homCoeff_mul_pow t))

/-- Logarithmic-analytic series `paperInhomXHat t = ∑' n, paperInhomM n * t ^ n +
Real.log t * inhomBSeries t` built from `MeasureTheory.paperInhomM` and
`MeasureTheory.inhomBSeries`. -/
noncomputable def paperInhomXHat (t : ℝ) : ℝ :=
  (∑' n : ℕ, paperInhomM n * t ^ n) + Real.log t * inhomBSeries t

/-- Function-level definitional equality for `MeasureTheory.paperInhomXHat`. -/
theorem paperInhomXHat_def :
    paperInhomXHat = fun t : ℝ ↦ (∑' n : ℕ, paperInhomM n * t ^ n) +
      Real.log t * inhomBSeries t := rfl

/-- Pointwise evaluation of `MeasureTheory.paperInhomXHat`. -/
theorem paperInhomXHat_apply (t : ℝ) :
    paperInhomXHat t = (∑' n : ℕ, paperInhomM n * t ^ n) + Real.log t * inhomBSeries t := rfl

/-- Exact discrepancy identity `paperInhomXHat t = inhomParticularSol t + (1 - homEigenfn t)`. -/
theorem paperInhomXHat_eq (t : ℝ) :
    paperInhomXHat t = inhomParticularSol t + (1 - homEigenfn t) := by
  have hp : (∑' n : ℕ, paperInhomM n * t ^ n) =
      1 + ∑' n : ℕ, paperInhomM (n + 1) * t ^ (n + 1) := by
    rw [(summable_paperInhomM_mul_pow t).tsum_eq_zero_add]; simp
  have hm : inhomMSeries t = 1 + ∑' n : ℕ, inhomM (n + 1) * t ^ (n + 1) := by
    rw [inhomMSeries_apply, (summable_inhomM_mul_pow t).tsum_eq_zero_add]; simp
  have hh : homEigenfn t = 1 + ∑' n : ℕ, homCoeff (n + 1) * t ^ (n + 1) := by
    rw [homEigenfn_apply, (summable_homCoeff_mul_pow t).tsum_eq_zero_add]; simp
  have heq : (fun n : ℕ ↦ paperInhomM (n + 1) * t ^ (n + 1)) =
      fun n : ℕ ↦ inhomM (n + 1) * t ^ (n + 1) - homCoeff (n + 1) * t ^ (n + 1) := by
    ext n; linarith [congrArg (· * t ^ (n + 1)) (paperInhomM_succ_sub_inhomM n)]
  have hdiff : (∑' n : ℕ, paperInhomM (n + 1) * t ^ (n + 1)) =
      (∑' n : ℕ, inhomM (n + 1) * t ^ (n + 1)) - ∑' n : ℕ, homCoeff (n + 1) * t ^ (n + 1) := by
    rw [heq]
    exact ((summable_nat_add_iff 1).mpr (summable_inhomM_mul_pow t)).tsum_sub
      ((summable_nat_add_iff 1).mpr (summable_homCoeff_mul_pow t))
  rw [paperInhomXHat_apply, hp, hdiff, inhomParticularSol_apply]; linarith

/-- `MeasureTheory.paperInhomXHat` fails the inhomogeneous equation
`x t = ∫ s in 0..t, x s + x (t / 2) + 2` at every `t > 0` (with residual `-t`). -/
theorem not_solves_eq6_paperInhomXHat {t : ℝ} (ht : 0 < t) :
    paperInhomXHat t ≠ (∫ s in (0 : ℝ)..t, paperInhomXHat s) + paperInhomXHat (t / 2) + 2 := by
  have hint_congr : (∫ s in (0 : ℝ)..t, paperInhomXHat s) =
      ∫ s in (0 : ℝ)..t, (inhomParticularSol s + (1 - homEigenfn s)) :=
    intervalIntegral.integral_congr fun s _ ↦ paperInhomXHat_eq s
  have hint1 : IntervalIntegrable inhomParticularSol volume 0 t :=
    intervalIntegrable_inhomParticularSol t
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ 1 - homEigenfn s) volume 0 t :=
    (continuous_const.sub continuous_homEigenfn).intervalIntegrable 0 t
  have hint_split : (∫ s in (0 : ℝ)..t, (inhomParticularSol s + (1 - homEigenfn s))) =
      (∫ s in (0 : ℝ)..t, inhomParticularSol s) +
        ((∫ _ in (0 : ℝ)..t, (1 : ℝ)) - ∫ s in (0 : ℝ)..t, homEigenfn s) := by
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
        (continuous_homEigenfn.intervalIntegrable 0 t)]
  rw [hint_congr, hint_split, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
    paperInhomXHat_eq t, paperInhomXHat_eq (t / 2)]
  intro heq; linarith [inhomParticularSol_solves_eq6 ht, homEigenfn_solves_eq7 t]

/-- With `α = 1 / 2` and `B(t) = -2 / Real.log t`, the function `x(t) = B(t) * Real.log t`
fails `x(t) = x(α * t) + 2` at `t = 4` (where `Real.log 4 ≠ 0` and
`Real.log ((1 / 2) * 4) = Real.log 2 ≠ 0`). -/
theorem not_solves_footnote_paper_B :
    let x : ℝ → ℝ := fun t ↦ (-2 / Real.log t) * Real.log t
    x 4 ≠ x ((1 / 2 : ℝ) * 4) + 2 := by
  intro x
  have hlog4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hx4 : x 4 = -2 := by simp [x, div_mul_cancel₀ _ hlog4]
  have hx2 : x ((1 / 2 : ℝ) * 4) = -2 := by
    rw [show (1 / 2 : ℝ) * 4 = 2 by norm_num]
    simp [x, div_mul_cancel₀ _ hlog2]
  linarith

/-- Corrected footnote solution: for `0 < α < 1` and `t > 0`,
`(-2 / Real.log α) * Real.log t` solves `x(t) = x(α * t) + 2`. -/
theorem footnote_log_sol {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    (-2 / Real.log α) * Real.log t = (-2 / Real.log α) * Real.log (α * t) + 2 := by
  have hlog_ne : Real.log α ≠ 0 := (Real.log_neg hα0 hα1).ne
  rw [Real.log_mul hα0.ne' ht.ne']; field_simp; ring

end Errata

end Papers.arxiv_2404_07041
