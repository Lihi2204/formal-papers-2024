/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoli Ivanov, Sergiy Shelyag, "Explicit
   Periodic Solutions in a Delay Differential Equation", arXiv:2402.08197,
   https://arxiv.org/abs/2402.08197. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08197.Defs
public import Papers.arxiv_2402_08197.ExplicitPeriodic
public import Papers.arxiv_2402_08197.SmoothedPeriodic
public import Papers.arxiv_2402_08197.StepMethod

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Parameter Openness, Numerical Examples, Non-Vacuity, and Discrepancy Witnesses

Establishes openness of the repaired admissible parameter region `FixedShapeAdmissible`, verifies
all nine numerical parameter examples, records a joint non-vacuity witness combining the piecewise
constant, smoothed, and trivial zero solutions, documents the fifth-branch offset discrepancy in
`a_δ`, and verifies `2 < p₁` and `t₁* + 2 < p₁` at `(4, 1, 5 / 2, 1 / 2)`.

## Main declarations

* `Papers.arxiv_2402_08197.isOpen_fixedShapeAdmissible`: openness of `FixedShapeAdmissible` in
  `ℝ × ℝ × ℝ × ℝ`.
* `Papers.arxiv_2402_08197.table1_row1` through `Papers.arxiv_2402_08197.table1_row9`:
  admissibility, exact `fixedHeight`, period `p₁ + p₂`, and rounding proximity for rows 6, 8, 9.
* `Papers.arxiv_2402_08197.nonvacuity_witness_row1`: joint non-vacuity witness at row 1.
* `Papers.arxiv_2402_08197.literal_aDelta_fifth_branch_discrepancy`,
  `Papers.arxiv_2402_08197.literal_aDelta_fifth_branch_example`: fifth-branch offset witnesses.
* `Papers.arxiv_2402_08197.literal_theorem1_counterexample_p1_gt_two`: counterexample check
  showing `2 < 5 / 2` and `t₁* + 2 < 5 / 2` hold alongside `IsPositiveParams`, `0 < shiftB`,
  and `1 < 4`.

## Source correspondence

* `main.tex` (`arXiv:2402.08197`):
  * Subsection `\label{ExplicitPS}`, Theorem `\label{Thm1}` (lines 162--165, 199--203):
    `literal_theorem1_counterexample_p1_gt_two`.
  * Subsection `\label{Smooth}`, equation `\label{A0d}` (lines 234--243):
    `literal_aDelta_fifth_branch_discrepancy`, `literal_aDelta_fifth_branch_example`.
  * Subsection `\label{Numer}`, Table `\label{tab:param_table}` (lines 266--294):
    `isOpen_fixedShapeAdmissible`, `table1_row1`--`table1_row9`, `nonvacuity_witness_row1`.

## Formalization Notes

* Equation `\label{A0d}` (`main.tex:240`) prints `t - (p₂ - δ)` instead of `t - (p₁ + p₂ - δ)`
  in the fifth branch on `[p₁ + p₂ - δ, p₁ + p₂ + δ]`, causing a discontinuity at `p₁ + p₂ - δ`
  for `a₁ ≠ a₂`, `p₁ ≠ 0`, `0 < δ`.
* Theorem `\label{Thm1}` (`main.tex:199--203`) fails at `(4, 1, 5 / 2, 1 / 2)` even though
  `2 < p₁` and `t₁* + 2 < p₁` hold alongside `IsPositiveParams`, `0 < shiftB`, and `1 < 4`.
-/

public section

namespace Papers.arxiv_2402_08197

open Set

/-! ### 1. Openness of `FixedShapeAdmissible` -/

private lemma fixedShapeAdmissible_iff_poly (a₁ a₂ p₁ p₂ : ℝ) :
    FixedShapeAdmissible a₁ a₂ p₁ p₂ ↔
      0 < a₂ ∧ a₂ < a₁ ∧ 0 < p₁ ∧ 0 < p₂ ∧ 0 < shiftB a₁ a₂ p₁ p₂ ∧
      shiftB a₁ a₂ p₁ p₂ + 4 * (a₁ - a₂) < 2 * (a₁ - a₂) * p₁ ∧
      2 * (a₁ - a₂) * p₁ < shiftB a₁ a₂ p₁ p₂ + 6 * (a₁ - a₂) ∧
      shiftB a₁ a₂ p₁ p₂ + 6 * (a₁ - a₂) < 2 * (a₁ - a₂) * (p₁ + p₂) := by
  rw [fixedShapeAdmissible_iff]
  constructor
  · rintro ⟨ha₂, ha₂₁, hp₁, hp₂, hb, h1, h2, h3⟩
    have ha₁ : 0 < a₁ := ha₂.trans ha₂₁
    have hden : 0 < 2 * (a₁ - a₂) := by linarith
    have ht₁ : firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) =
        shiftB a₁ a₂ p₁ p₂ / (2 * (a₁ - a₂)) := by
      rw [firstZero_apply, fixedHeight_apply]
      field_simp [ha₁.ne', hden.ne']
    rw [ht₁] at h1 h2 h3
    refine ⟨ha₂, ha₂₁, hp₁, hp₂, hb, ?_, ?_, ?_⟩
    · have hlt := (div_lt_iff₀ hden).mp (by linarith :
        shiftB a₁ a₂ p₁ p₂ / (2 * (a₁ - a₂)) < p₁ - 2)
      have hmul : (p₁ - 2) * (2 * (a₁ - a₂)) = 2 * (a₁ - a₂) * p₁ - 4 * (a₁ - a₂) := by ring
      linarith
    · have hlt := (lt_div_iff₀ hden).mp (by linarith :
        p₁ - 3 < shiftB a₁ a₂ p₁ p₂ / (2 * (a₁ - a₂)))
      have hmul : (p₁ - 3) * (2 * (a₁ - a₂)) = 2 * (a₁ - a₂) * p₁ - 6 * (a₁ - a₂) := by ring
      linarith
    · have hlt := (div_lt_iff₀ hden).mp (by linarith :
        shiftB a₁ a₂ p₁ p₂ / (2 * (a₁ - a₂)) < p₁ + p₂ - 3)
      have hmul : (p₁ + p₂ - 3) * (2 * (a₁ - a₂)) =
          2 * (a₁ - a₂) * (p₁ + p₂) - 6 * (a₁ - a₂) := by ring
      linarith
  · rintro ⟨ha₂, ha₂₁, hp₁, hp₂, hb, h1, h2, h3⟩
    have ha₁ : 0 < a₁ := ha₂.trans ha₂₁
    have hden : 0 < 2 * (a₁ - a₂) := by linarith
    have ht₁ : firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) =
        shiftB a₁ a₂ p₁ p₂ / (2 * (a₁ - a₂)) := by
      rw [firstZero_apply, fixedHeight_apply]
      field_simp [ha₁.ne', hden.ne']
    rw [ht₁]
    refine ⟨ha₂, ha₂₁, hp₁, hp₂, hb, ?_, ?_, ?_⟩
    · have hmul : (p₁ - 2) * (2 * (a₁ - a₂)) = 2 * (a₁ - a₂) * p₁ - 4 * (a₁ - a₂) := by ring
      have hlt := (div_lt_iff₀ hden).mpr (by linarith :
        shiftB a₁ a₂ p₁ p₂ < (p₁ - 2) * (2 * (a₁ - a₂)))
      linarith
    · have hmul : (p₁ - 3) * (2 * (a₁ - a₂)) = 2 * (a₁ - a₂) * p₁ - 6 * (a₁ - a₂) := by ring
      have hlt := (lt_div_iff₀ hden).mpr (by linarith :
        (p₁ - 3) * (2 * (a₁ - a₂)) < shiftB a₁ a₂ p₁ p₂)
      linarith
    · have hmul : (p₁ + p₂ - 3) * (2 * (a₁ - a₂)) =
          2 * (a₁ - a₂) * (p₁ + p₂) - 6 * (a₁ - a₂) := by ring
      have hlt := (div_lt_iff₀ hden).mpr (by linarith :
        shiftB a₁ a₂ p₁ p₂ < (p₁ + p₂ - 3) * (2 * (a₁ - a₂)))
      linarith

/-- The admissible parameter set `{p : ℝ × ℝ × ℝ × ℝ | FixedShapeAdmissible p.1 p.2.1 p.2.2.1
p.2.2.2}` is open in `ℝ × ℝ × ℝ × ℝ`. -/
theorem isOpen_fixedShapeAdmissible :
    IsOpen {p : ℝ × ℝ × ℝ × ℝ | FixedShapeAdmissible p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  have heq : {p : ℝ × ℝ × ℝ × ℝ | FixedShapeAdmissible p.1 p.2.1 p.2.2.1 p.2.2.2} =
      {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.1} ∩
      ({p : ℝ × ℝ × ℝ × ℝ | p.2.1 < p.1} ∩
      ({p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1} ∩
      ({p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.2} ∩
      ({p : ℝ × ℝ × ℝ × ℝ | 0 < shiftB p.1 p.2.1 p.2.2.1 p.2.2.2} ∩
      ({p : ℝ × ℝ × ℝ × ℝ | shiftB p.1 p.2.1 p.2.2.1 p.2.2.2 + 4 * (p.1 - p.2.1) <
        2 * (p.1 - p.2.1) * p.2.2.1} ∩
      ({p : ℝ × ℝ × ℝ × ℝ | 2 * (p.1 - p.2.1) * p.2.2.1 <
        shiftB p.1 p.2.1 p.2.2.1 p.2.2.2 + 6 * (p.1 - p.2.1)} ∩
      {p : ℝ × ℝ × ℝ × ℝ | shiftB p.1 p.2.1 p.2.2.1 p.2.2.2 + 6 * (p.1 - p.2.1) <
        2 * (p.1 - p.2.1) * (p.2.2.1 + p.2.2.2)})))))) := by
    ext p
    exact fixedShapeAdmissible_iff_poly p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [heq]
  have hc1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1 := continuous_fst
  have hc2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1 := continuous_fst.comp continuous_snd
  have hc3 : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc4 : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hcb : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ shiftB p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [shiftB_apply]
    fun_prop
  refine (isOpen_lt continuous_const hc2).inter
    ((isOpen_lt hc2 hc1).inter
    ((isOpen_lt continuous_const hc3).inter
    ((isOpen_lt continuous_const hc4).inter
    ((isOpen_lt continuous_const hcb).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (by fun_prop))))))))

/-! ### 2. Numerical Parameter Examples -/

private lemma fixedShapeAdmissible_eval {a₁ a₂ p₁ p₂ : ℝ}
    (h : 0 < a₂ ∧ a₂ < a₁ ∧ 0 < p₁ ∧ 0 < p₂ ∧
      0 < a₁ * (p₁ - 2) + a₂ * (6 - (2 * p₁ + p₂)) ∧
      (a₁ * (a₁ * (p₁ - 2) + a₂ * (6 - (2 * p₁ + p₂))) / (2 * (a₁ - a₂))) / a₁ + 2 < p₁ ∧
      p₁ < (a₁ * (a₁ * (p₁ - 2) + a₂ * (6 - (2 * p₁ + p₂))) / (2 * (a₁ - a₂))) / a₁ + 3 ∧
      (a₁ * (a₁ * (p₁ - 2) + a₂ * (6 - (2 * p₁ + p₂))) / (2 * (a₁ - a₂))) / a₁ + 3 < p₁ + p₂) :
    FixedShapeAdmissible a₁ a₂ p₁ p₂ := by
  rw [fixedShapeAdmissible_iff, shiftB_apply, firstZero_apply, fixedHeight_apply, shiftB_apply]
  exact h

/-- First numerical parameter tuple `(1, 1 / 4, 5 / 2, 3 / 2)` with exact fixed height `1 / 4`
and period `4`. -/
theorem table1_row1 :
    FixedShapeAdmissible 1 (1 / 4) (5 / 2) (3 / 2) ∧
    fixedHeight 1 (1 / 4) (5 / 2) (3 / 2) = 1 / 4 ∧
    (5 / 2 : ℝ) + 3 / 2 = 4 := by
  refine ⟨fixedShapeAdmissible_eval (by norm_num), ?_, by norm_num⟩
  rw [fixedHeight_apply, shiftB_apply]; norm_num

/-- Second numerical parameter tuple `(2, 1 / 2, 5 / 2, 2)` with exact fixed height `1 / 3`
and period `9 / 2`. -/
theorem table1_row2 :
    FixedShapeAdmissible 2 (1 / 2) (5 / 2) 2 ∧
    fixedHeight 2 (1 / 2) (5 / 2) 2 = 1 / 3 ∧
    (5 / 2 : ℝ) + 2 = 9 / 2 := by
  refine ⟨fixedShapeAdmissible_eval (by norm_num), ?_, by norm_num⟩
  rw [fixedHeight_apply, shiftB_apply]; norm_num

/-- Third numerical parameter tuple `(2, 1 / 4, 5 / 2, 1)` with exact fixed height `4 / 7`
and period `7 / 2`. -/
theorem table1_row3 :
    FixedShapeAdmissible 2 (1 / 4) (5 / 2) 1 ∧
    fixedHeight 2 (1 / 4) (5 / 2) 1 = 4 / 7 ∧
    (5 / 2 : ℝ) + 1 = 7 / 2 := by
  refine ⟨fixedShapeAdmissible_eval (by norm_num), ?_, by norm_num⟩
  rw [fixedHeight_apply, shiftB_apply]; norm_num

/-- Fourth numerical parameter tuple `(1, 1 / 2, 3, 1)` with exact fixed height `1 / 2`
and period `4`. -/
theorem table1_row4 :
    FixedShapeAdmissible 1 (1 / 2) 3 1 ∧
    fixedHeight 1 (1 / 2) 3 1 = 1 / 2 ∧
    (3 : ℝ) + 1 = 4 := by
  refine ⟨fixedShapeAdmissible_eval (by norm_num), ?_, by norm_num⟩
  rw [fixedHeight_apply, shiftB_apply]; norm_num

/-- Fifth numerical parameter tuple `(2, 1, 3, 3 / 2)` with exact fixed height `1 / 2`
and period `9 / 2`. -/
theorem table1_row5 :
    FixedShapeAdmissible 2 1 3 (3 / 2) ∧
    fixedHeight 2 1 3 (3 / 2) = 1 / 2 ∧
    (3 : ℝ) + 3 / 2 = 9 / 2 := by
  refine ⟨fixedShapeAdmissible_eval (by norm_num), ?_, by norm_num⟩
  rw [fixedHeight_apply, shiftB_apply]; norm_num

/-- Sixth numerical parameter tuple `(5 / 2, 1 / 2, 3, 4)` with exact fixed height `5 / 16`,
period `7`, and rounding bound `|fixedHeight ... - 31 / 100| < 5 / 1000`. -/
theorem table1_row6 :
    FixedShapeAdmissible (5 / 2) (1 / 2) 3 4 ∧
    fixedHeight (5 / 2) (1 / 2) 3 4 = 5 / 16 ∧
    (3 : ℝ) + 4 = 7 ∧
    |fixedHeight (5 / 2) (1 / 2) 3 4 - 31 / 100| < 5 / 1000 := by
  have hfh : fixedHeight (5 / 2) (1 / 2) 3 4 = 5 / 16 := by
    rw [fixedHeight_apply, shiftB_apply]; norm_num
  exact ⟨fixedShapeAdmissible_eval (by norm_num), hfh, by norm_num,
    by rw [hfh]; norm_num⟩

/-- Seventh numerical parameter tuple `(3, 1 / 2, 3, 9 / 2)` with exact fixed height `9 / 20`
and period `15 / 2`. -/
theorem table1_row7 :
    FixedShapeAdmissible 3 (1 / 2) 3 (9 / 2) ∧
    fixedHeight 3 (1 / 2) 3 (9 / 2) = 9 / 20 ∧
    (3 : ℝ) + 9 / 2 = 15 / 2 := by
  refine ⟨fixedShapeAdmissible_eval (by norm_num), ?_, by norm_num⟩
  rw [fixedHeight_apply, shiftB_apply]; norm_num

/-- Eighth numerical parameter tuple `(5, 1 / 2, 3, 3)` with exact fixed height `35 / 18`,
period `6`, and rounding bound `|fixedHeight ... - 194 / 100| < 5 / 1000`. -/
theorem table1_row8 :
    FixedShapeAdmissible 5 (1 / 2) 3 3 ∧
    fixedHeight 5 (1 / 2) 3 3 = 35 / 18 ∧
    (3 : ℝ) + 3 = 6 ∧
    |fixedHeight 5 (1 / 2) 3 3 - 194 / 100| < 5 / 1000 := by
  have hfh : fixedHeight 5 (1 / 2) 3 3 = 35 / 18 := by
    rw [fixedHeight_apply, shiftB_apply]; norm_num
  exact ⟨fixedShapeAdmissible_eval (by norm_num), hfh, by norm_num,
    by rw [hfh]; norm_num⟩

/-- Ninth numerical parameter tuple `(5, 1, 3, 2)` with exact fixed height `15 / 8`,
period `5`, and rounding bound `|fixedHeight ... - 188 / 100| ≤ 5 / 1000`. -/
theorem table1_row9 :
    FixedShapeAdmissible 5 1 3 2 ∧
    fixedHeight 5 1 3 2 = 15 / 8 ∧
    (3 : ℝ) + 2 = 5 ∧
    |fixedHeight 5 1 3 2 - 188 / 100| ≤ 5 / 1000 := by
  have hfh : fixedHeight 5 1 3 2 = 15 / 8 := by
    rw [fixedHeight_apply, shiftB_apply]; norm_num
  exact ⟨fixedShapeAdmissible_eval (by norm_num), hfh, by norm_num,
    by rw [hfh]; norm_num⟩

/-! ### 3. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness at `(1, 1 / 4, 5 / 2, 3 / 2)` showing simultaneously that
`FixedShapeAdmissible`, the piecewise-constant periodic solution results, the smoothed `C¹`
periodic solution results, and the trivial zero periodic solutions all hold. -/
theorem nonvacuity_witness_row1 :
    FixedShapeAdmissible 1 (1 / 4) (5 / 2) (3 / 2) ∧
    IsPeriodicDDESol (a₀ 1 (1 / 4) (5 / 2) (3 / 2)) f₀ (5 / 2 + 3 / 2)
      (fixedPeriodicSol 1 (1 / 4) (5 / 2) (3 / 2)) ∧
    IsSlowlyOscillating (fixedPeriodicSol 1 (1 / 4) (5 / 2) (3 / 2)) ∧
    IsAsymptoticallyStablePeriodicSol (a₀ 1 (1 / 4) (5 / 2) (3 / 2)) f₀
      (fixedPeriodicSol 1 (1 / 4) (5 / 2) (3 / 2)) ∧
    (∀ t ≥ 0, stepSol (a₀ 1 (1 / 4) (5 / 2) (3 / 2)) f₀
      (fun _ ↦ fixedHeight 1 (1 / 4) (5 / 2) (3 / 2)) t =
      fixedPeriodicSol 1 (1 / 4) (5 / 2) (3 / 2) t) ∧
    (∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      IsC1PeriodicDDESol (aDelta 1 (1 / 4) (5 / 2) (3 / 2) δ) (fDelta δ) (5 / 2 + 3 / 2)
        (smoothedFixedPeriodicSol 1 (1 / 4) (5 / 2) (3 / 2) δ) ∧
      IsSlowlyOscillating (smoothedFixedPeriodicSol 1 (1 / 4) (5 / 2) (3 / 2) δ) ∧
      IsAsymptoticallyStablePeriodicSol (aDelta 1 (1 / 4) (5 / 2) (3 / 2) δ) (fDelta δ)
        (smoothedFixedPeriodicSol 1 (1 / 4) (5 / 2) (3 / 2) δ) ∧
      IsPeriodicDDESol (aDelta 1 (1 / 4) (5 / 2) (3 / 2) δ) (fDelta δ) (5 / 2 + 3 / 2) 0) ∧
    IsPeriodicDDESol (a₀ 1 (1 / 4) (5 / 2) (3 / 2)) f₀ (5 / 2 + 3 / 2) 0 := by
  have hAdm : FixedShapeAdmissible 1 (1 / 4) (5 / 2) (3 / 2) := table1_row1.1
  obtain ⟨hper, hosc, hstab, hgen⟩ := theorem1_repaired hAdm
  obtain ⟨δ₀, hδ₀, hsm⟩ := exists_smoothedFixedPeriodicSol hAdm
  refine ⟨hAdm, hper, hosc, hstab, hgen, ?_, isPeriodicDDESol_zero (by norm_num) f₀_zero⟩
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨hc1, hosc_s, hstab_s⟩ := hsm δ hδ
  exact ⟨hc1, hosc_s, hstab_s, isPeriodicDDESol_zero (by norm_num) (fDelta_zero hδ.1)⟩

/-! ### 4. Literal Fifth-Branch Offset Discrepancy and Counterexample Check -/

/-- For `a₁ ≠ a₂`, `p₁ ≠ 0`, and `0 < δ`, the printed fifth-branch formula using `t - (p₂ - δ)`
does not equal `a₂` at `t = p₁ + p₂ - δ`, whereas under `2 * δ < p₁` and `2 * δ < p₂`, the
repaired function `aDelta` equals `a₂` at `p₁ + p₂ - δ` and is globally continuous and
`(p₁ + p₂)`-periodic. -/
theorem literal_aDelta_fifth_branch_discrepancy {a₁ a₂ p₁ p₂ δ : ℝ} (ha : a₁ ≠ a₂)
    (hp₁ : p₁ ≠ 0) (hδ : 0 < δ) :
    a₂ + (a₁ - a₂) / (2 * δ) * ((p₁ + p₂ - δ) - (p₂ - δ)) ≠ a₂ ∧
    (2 * δ < p₁ → 2 * δ < p₂ →
      aDelta a₁ a₂ p₁ p₂ δ (p₁ + p₂ - δ) = a₂ ∧
      Continuous (aDelta a₁ a₂ p₁ p₂ δ) ∧
      Function.Periodic (aDelta a₁ a₂ p₁ p₂ δ) (p₁ + p₂)) := by
  refine ⟨?_, fun h1 h2 ↦ ?_⟩
  · intro heq
    have hmul : (a₁ - a₂) / (2 * δ) * p₁ = 0 := by
      have hid : (p₁ + p₂ - δ) - (p₂ - δ) = p₁ := by ring
      rw [hid] at heq
      linarith
    rcases mul_eq_zero.mp hmul with hdiv | hp0
    · exact sub_ne_zero.mpr ha ((div_eq_zero_iff.mp hdiv).resolve_right (by positivity))
    · exact hp₁ hp0
  · refine ⟨?_, continuous_aDelta hδ h1 h2, periodic_aDelta (by linarith) δ⟩
    rw [aDelta_of_mem_Icc_right hδ h1 h2 ⟨by linarith, le_rfl⟩]

/-- Concrete witness of the fifth-branch offset discrepancy at `(1, 1 / 4, 5 / 2, 3 / 2, 1 / 10)`.
-/
theorem literal_aDelta_fifth_branch_example :
    (1 / 4 : ℝ) + (1 - 1 / 4) / (2 * (1 / 10)) * ((5 / 2 + 3 / 2 - 1 / 10) - (3 / 2 - 1 / 10)) =
      77 / 8 ∧
    (1 / 4 : ℝ) + (1 - 1 / 4) / (2 * (1 / 10)) * ((5 / 2 + 3 / 2 - 1 / 10) - (3 / 2 - 1 / 10)) ≠
      1 / 4 ∧
    aDelta 1 (1 / 4) (5 / 2) (3 / 2) (1 / 10) (5 / 2 + 3 / 2 - 1 / 10) = 1 / 4 ∧
    Continuous (aDelta 1 (1 / 4) (5 / 2) (3 / 2) (1 / 10)) ∧
    Function.Periodic (aDelta 1 (1 / 4) (5 / 2) (3 / 2) (1 / 10)) (5 / 2 + 3 / 2) := by
  have hdisc := literal_aDelta_fifth_branch_discrepancy (a₁ := 1) (a₂ := 1 / 4) (p₁ := 5 / 2)
    (p₂ := 3 / 2) (δ := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨haDelta, hcont, hper⟩ := hdisc.2 (by norm_num) (by norm_num)
  exact ⟨by norm_num, hdisc.1, haDelta, hcont, hper⟩

/-- At the counterexample tuple `(4, 1, 5 / 2, 1 / 2)`, both `2 < 5 / 2` and
`firstZero 4 (fixedHeight 4 1 (5 / 2) (1 / 2)) + 2 < 5 / 2` hold alongside `IsPositiveParams`,
`0 < shiftB`, and `1 < 4`, yet no forward solution starting at `fixedHeight 4 1 (5 / 2) (1 / 2)`
is `(5 / 2 + 1 / 2)`-periodic. -/
theorem literal_theorem1_counterexample_p1_gt_two :
    IsPositiveParams 4 1 (5 / 2) (1 / 2) ∧ 0 < shiftB 4 1 (5 / 2) (1 / 2) ∧ (1 : ℝ) < 4 ∧
    (2 : ℝ) < 5 / 2 ∧ firstZero 4 (fixedHeight 4 1 (5 / 2) (1 / 2)) + 2 < 5 / 2 ∧
    ∀ x : ℝ → ℝ,
      IsForwardDDESol (a₀ 4 1 (5 / 2) (1 / 2)) f₀ (fun _ ↦ fixedHeight 4 1 (5 / 2) (1 / 2)) x →
      x (5 / 2 + 1 / 2) = 5 / 6 ∧ x (5 / 2 + 1 / 2) ≠ x 0 ∧
      ¬ Function.Periodic x (5 / 2 + 1 / 2) ∧
      ¬ ∃ y : ℝ → ℝ, IsPeriodicDDESol (a₀ 4 1 (5 / 2) (1 / 2)) f₀ (5 / 2 + 1 / 2) y ∧
          ∀ t ≥ 0, y t = x t := by
  obtain ⟨hpos, hb, ha, hfail⟩ := literal_theorem1_counterexample
  refine ⟨hpos, hb, ha, by norm_num, ?_, hfail⟩
  rw [firstZero_apply, fixedHeight_apply, shiftB_apply]
  norm_num

end Papers.arxiv_2402_08197
