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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2402_08197.Defs
public import Papers.arxiv_2402_08197.StepMethod

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Slowly Oscillating Periodic Solutions for Piecewise-Constant DDEs

Constructs `explicitPiece`, proves `stepSol_eq_explicitPiece_on_Icc` for positive continuous
histories on `[-1, 0]` (without `firstZero a₁ h < 1`), proves existence, slow oscillation,
constant-history generation, Lipschitz stability, asymptotic stability, and odd symmetry of
`fixedPeriodicSol` under `FixedShapeAdmissible`, and refutes `(4, 1, 5 / 2, 1 / 2)`.

## Main declarations

* `Papers.arxiv_2402_08197.explicitPiece`, `Papers.arxiv_2402_08197.explicitPiece_def`,
  `Papers.arxiv_2402_08197.explicitPiece_apply`, `Papers.arxiv_2402_08197.explicitPiece_zero`,
  `Papers.arxiv_2402_08197.explicitPiece_of_le_t1_add_one`,
  `Papers.arxiv_2402_08197.explicitPiece_of_mem_Icc_two`,
  `Papers.arxiv_2402_08197.explicitPiece_of_mem_Icc_three`,
  `Papers.arxiv_2402_08197.explicitPiece_of_ge_t1_add_three`,
  `Papers.arxiv_2402_08197.explicitPiece_at_t1`,
  `Papers.arxiv_2402_08197.explicitPiece_at_t1_add_one`,
  `Papers.arxiv_2402_08197.explicitPiece_at_t1_add_two`,
  `Papers.arxiv_2402_08197.explicitPiece_at_p1`,
  `Papers.arxiv_2402_08197.explicitPiece_at_t1_add_three`,
  `Papers.arxiv_2402_08197.explicitPiece_at_period`,
  `Papers.arxiv_2402_08197.continuousOn_explicitPiece`,
  `Papers.arxiv_2402_08197.explicitPiece_pos_of_mem_Ico`,
  `Papers.arxiv_2402_08197.explicitPiece_neg_of_mem_Ioo`,
  `Papers.arxiv_2402_08197.explicitPiece_ge_of_mem_Icc`,
  `Papers.arxiv_2402_08197.explicitPiece_pos_of_mem_Ioc`,
  `Papers.arxiv_2402_08197.explicitPiece_nonneg_of_mem_Icc`,
  `Papers.arxiv_2402_08197.explicitPiece_lipschitz_Icc`,
  `Papers.arxiv_2402_08197.stepSol_eq_explicitPiece_on_Icc`,
  `Papers.arxiv_2402_08197.explicitPeriodic`, `Papers.arxiv_2402_08197.explicitPeriodic_def`,
  `Papers.arxiv_2402_08197.explicitPeriodic_apply`,
  `Papers.arxiv_2402_08197.fixedPeriodicSol`, `Papers.arxiv_2402_08197.fixedPeriodicSol_def`,
  `Papers.arxiv_2402_08197.fixedPeriodicSol_apply`,
  `Papers.arxiv_2402_08197.fixed_periodic_solution_exists`,
  `Papers.arxiv_2402_08197.fixed_periodic_solution_slowly_oscillating`,
  `Papers.arxiv_2402_08197.fixed_periodic_solution_generated_by_const`,
  `Papers.arxiv_2402_08197.fixed_periodic_solution_lipschitz_Icc`,
  `Papers.arxiv_2402_08197.fixed_periodic_solution_asymptotically_stable`,
  `Papers.arxiv_2402_08197.fixed_periodic_solution_symmetric`,
  `Papers.arxiv_2402_08197.abs_slopeM_lt_one_iff`,
  `Papers.arxiv_2402_08197.returnMap_fixedPoint_iff`,
  `Papers.arxiv_2402_08197.theorem1_repaired`,
  `Papers.arxiv_2402_08197.literal_theorem1_counterexample_exists`,
  `Papers.arxiv_2402_08197.literal_theorem1_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2402.08197`), Subsection `\label{ExplicitPS}`
  (lines 152--207): `explicitPiece`, `stepSol_eq_explicitPiece_on_Icc`, repaired `\label{Thm1}`.

## Formalization Notes

* `\label{Thm1}` (`main.tex:199--203`) omits `t₁* + 2 < p₁ < t₁* + 3 < p₁ + p₂`; refuted at
  `(4, 1, 5 / 2, 1 / 2)` (`x 3 = 5 / 6 ≠ x 0`).
-/

public section

namespace Papers.arxiv_2402_08197

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Explicit One-Period Trajectory `explicitPiece` -/

/-- Explicit four-branch piecewise-affine trajectory on `[0, p₁ + p₂]` starting from `h`. -/
noncomputable def explicitPiece (a₁ a₂ p₁ h t : ℝ) : ℝ :=
  let t₁ := firstZero a₁ h
  if t ≤ t₁ + 1 then h - a₁ * t else if t ≤ p₁ then -h + a₁ * t - 2 * a₁
  else if t ≤ t₁ + 3 then valAtP1 a₁ p₁ h + a₂ * (t - p₁)
  else valAtPeak a₁ a₂ p₁ h - a₂ * (t - (t₁ + 3))

/-- Definitional unfolding of `explicitPiece`. -/
theorem explicitPiece_def (a₁ a₂ p₁ h : ℝ) : explicitPiece a₁ a₂ p₁ h = fun t ↦
    let t₁ := firstZero a₁ h; if t ≤ t₁ + 1 then h - a₁ * t else if t ≤ p₁ then
      -h + a₁ * t - 2 * a₁ else if t ≤ t₁ + 3 then valAtP1 a₁ p₁ h + a₂ * (t - p₁)
    else valAtPeak a₁ a₂ p₁ h - a₂ * (t - (t₁ + 3)) := by unfold explicitPiece; rfl

/-- Pointwise evaluation of `explicitPiece`. -/
theorem explicitPiece_apply (a₁ a₂ p₁ h t : ℝ) : explicitPiece a₁ a₂ p₁ h t =
    let t₁ := firstZero a₁ h; if t ≤ t₁ + 1 then h - a₁ * t else if t ≤ p₁ then
      -h + a₁ * t - 2 * a₁ else if t ≤ t₁ + 3 then valAtP1 a₁ p₁ h + a₂ * (t - p₁)
    else valAtPeak a₁ a₂ p₁ h - a₂ * (t - (t₁ + 3)) := by unfold explicitPiece; rfl

/-- First branch of `explicitPiece`: on `(-∞, t₁ + 1]`, it equals `h - a₁ * t`. -/
theorem explicitPiece_of_le_t1_add_one {a₁ a₂ p₁ h t : ℝ} (ht : t ≤ firstZero a₁ h + 1) :
    explicitPiece a₁ a₂ p₁ h t = h - a₁ * t := by
  rw [explicitPiece_apply]; exact ite_eq_left_iff.mpr fun hn ↦ absurd ht hn

/-- Second branch of `explicitPiece`: on `[t₁ + 1, p₁]` with `a₁ ≠ 0`. -/
theorem explicitPiece_of_mem_Icc_two {a₁ a₂ p₁ h t : ℝ} (ha₁ : a₁ ≠ 0)
    (ht : t ∈ Icc (firstZero a₁ h + 1) p₁) :
    explicitPiece a₁ a₂ p₁ h t = -h + a₁ * t - 2 * a₁ := by
  rw [explicitPiece_apply]; dsimp only; split_ifs <;> first | rfl | linarith [ht.2] |
    (rw [show t = firstZero a₁ h + 1 by linarith [ht.1], firstZero_apply]; field_simp; ring)

/-- Third branch of `explicitPiece`: on `[p₁, t₁ + 3]` with `t₁ + 1 < p₁`. -/
theorem explicitPiece_of_mem_Icc_three {a₁ a₂ p₁ h t : ℝ} (h1 : firstZero a₁ h + 1 < p₁)
    (ht : t ∈ Icc p₁ (firstZero a₁ h + 3)) :
    explicitPiece a₁ a₂ p₁ h t = valAtP1 a₁ p₁ h + a₂ * (t - p₁) := by
  rw [explicitPiece_apply]; dsimp only; split_ifs <;> first | rfl | linarith [ht.1, ht.2] |
    (rw [show t = p₁ by linarith [ht.1], valAtP1_apply]; ring)

/-- Fourth branch of `explicitPiece`: on `[t₁ + 3, ∞)` with `a₁ ≠ 0` and `p₁ < t₁ + 3`. -/
theorem explicitPiece_of_ge_t1_add_three {a₁ a₂ p₁ h t : ℝ} (ha₁ : a₁ ≠ 0)
    (hp₁ : p₁ < firstZero a₁ h + 3) (ht : firstZero a₁ h + 3 ≤ t) :
    explicitPiece a₁ a₂ p₁ h t = valAtPeak a₁ a₂ p₁ h - a₂ * (t - (firstZero a₁ h + 3)) := by
  rw [explicitPiece_apply]; dsimp only; split_ifs <;> first | rfl | linarith |
    (rw [show t = firstZero a₁ h + 3 by linarith, valAtP1_apply, valAtPeak_apply,
      firstZero_apply]; field_simp; ring)

/-- Value of `explicitPiece` at `t = 0` when `0 < a₁` and `0 ≤ h`. -/
theorem explicitPiece_zero {a₁ a₂ p₁ h : ℝ} (ha₁ : 0 < a₁) (hh : 0 ≤ h) :
    explicitPiece a₁ a₂ p₁ h 0 = h := by
  rw [explicitPiece_of_le_t1_add_one (by rw [firstZero_apply]; linarith [div_nonneg hh ha₁.le])]
  ring

/-- `explicitPiece` vanishes at `t₁ = firstZero a₁ h` when `a₁ ≠ 0`. -/
theorem explicitPiece_at_t1 {a₁ a₂ p₁ h : ℝ} (ha₁ : a₁ ≠ 0) :
    explicitPiece a₁ a₂ p₁ h (firstZero a₁ h) = 0 := by
  rw [explicitPiece_of_le_t1_add_one (by linarith), firstZero_apply]; field_simp; ring

/-- Value of `explicitPiece` at `t₁ + 1` is `-a₁` when `a₁ ≠ 0`. -/
theorem explicitPiece_at_t1_add_one {a₁ a₂ p₁ h : ℝ} (ha₁ : a₁ ≠ 0) :
    explicitPiece a₁ a₂ p₁ h (firstZero a₁ h + 1) = -a₁ := by
  rw [explicitPiece_of_le_t1_add_one le_rfl, firstZero_apply]; field_simp; ring

/-- `explicitPiece` vanishes at `t₁ + 2` when `a₁ ≠ 0` and `t₁ + 2 ≤ p₁`. -/
theorem explicitPiece_at_t1_add_two {a₁ a₂ p₁ h : ℝ} (ha₁ : a₁ ≠ 0)
    (h2 : firstZero a₁ h + 2 ≤ p₁) : explicitPiece a₁ a₂ p₁ h (firstZero a₁ h + 2) = 0 := by
  rw [explicitPiece_of_mem_Icc_two ha₁ ⟨by linarith, h2⟩, firstZero_apply]; field_simp; ring

/-- Value of `explicitPiece` at `p₁` equals `valAtP1 a₁ p₁ h`. -/
theorem explicitPiece_at_p1 {a₁ a₂ p₁ h : ℝ} (ha₁ : a₁ ≠ 0) (h1 : firstZero a₁ h + 1 ≤ p₁) :
    explicitPiece a₁ a₂ p₁ h p₁ = valAtP1 a₁ p₁ h := by
  rw [explicitPiece_of_mem_Icc_two ha₁ ⟨h1, le_rfl⟩, valAtP1_apply]

/-- Value of `explicitPiece` at `t₁ + 3` equals `valAtPeak a₁ a₂ p₁ h`. -/
theorem explicitPiece_at_t1_add_three {a₁ a₂ p₁ h : ℝ} (ha₁ : a₁ ≠ 0)
    (hp₁ : p₁ < firstZero a₁ h + 3) :
    explicitPiece a₁ a₂ p₁ h (firstZero a₁ h + 3) = valAtPeak a₁ a₂ p₁ h := by
  rw [explicitPiece_of_ge_t1_add_three ha₁ hp₁ le_rfl]; ring

/-- Value of `explicitPiece` at `p₁ + p₂` equals `returnMap a₁ a₂ p₁ p₂ h`. -/
theorem explicitPiece_at_period {a₁ a₂ p₁ p₂ h : ℝ} (ha₁ : a₁ ≠ 0)
    (hp₁ : p₁ < firstZero a₁ h + 3) (hT : firstZero a₁ h + 3 ≤ p₁ + p₂) :
    explicitPiece a₁ a₂ p₁ h (p₁ + p₂) = returnMap a₁ a₂ p₁ p₂ h := by
  rw [explicitPiece_of_ge_t1_add_three ha₁ hp₁ hT, valAtPeak_apply, firstZero_apply,
    returnMap_apply, slopeM_apply, shiftB_apply]; field_simp; ring

/-- `explicitPiece` is continuous on `[0, p₁ + p₂]` when `a₁ ≠ 0` and `t₁ + 1 < p₁ < t₁ + 3`. -/
theorem continuousOn_explicitPiece {a₁ a₂ p₁ p₂ h : ℝ} (ha₁ : a₁ ≠ 0)
    (h1 : firstZero a₁ h + 1 < p₁) (hp₁ : p₁ < firstZero a₁ h + 3) :
    ContinuousOn (explicitPiece a₁ a₂ p₁ h) (Icc 0 (p₁ + p₂)) := by
  have hu : ∀ {a b : ℝ}, a ≤ b → Iic a ∪ Icc a b = Iic b := fun hab ↦ by
    ext t; exact ⟨(·.elim (·.trans hab) And.right), fun ht ↦ (le_total t _).imp id (⟨·, ht⟩)⟩
  have aff : ∀ c m x₀ : ℝ, Continuous fun t ↦ c + m * (t - x₀) := fun _ _ _ ↦ by fun_prop
  have c12 : ContinuousOn (explicitPiece a₁ a₂ p₁ h) (Iic p₁) := hu h1.le ▸
    ((aff h (-a₁) 0).continuousOn.congr fun _ ht ↦ by
      rw [explicitPiece_of_le_t1_add_one ht]; ring).union_of_isClosed
      ((aff (-h - 2 * a₁) a₁ 0).continuousOn.congr fun _ ht ↦ by
        rw [explicitPiece_of_mem_Icc_two ha₁ ht]; ring) isClosed_Iic isClosed_Icc
  have c13 : ContinuousOn (explicitPiece a₁ a₂ p₁ h) (Iic (firstZero a₁ h + 3)) := hu hp₁.le ▸
    c12.union_of_isClosed ((aff (valAtP1 a₁ p₁ h) a₂ p₁).continuousOn.congr fun _ ↦
      explicitPiece_of_mem_Icc_three h1) isClosed_Iic isClosed_Icc
  exact (c13.union_of_isClosed ((aff (valAtPeak a₁ a₂ p₁ h) (-a₂)
    (firstZero a₁ h + 3)).continuousOn.congr fun _ ht ↦ by
    rw [explicitPiece_of_ge_t1_add_three ha₁ hp₁ ht]; ring)
    isClosed_Iic isClosed_Ici).mono (by rw [Iic_union_Ici]; exact subset_univ _)

/-- Positivity of `explicitPiece` on `[0, t₁)` under `0 < a₁`. -/
theorem explicitPiece_pos_of_mem_Ico {a₁ a₂ p₁ h t : ℝ} (ha₁ : 0 < a₁)
    (ht : t ∈ Ico 0 (firstZero a₁ h)) : 0 < explicitPiece a₁ a₂ p₁ h t := by
  rw [explicitPiece_of_le_t1_add_one (by linarith [ht.2])]
  linarith [(lt_div_iff₀ ha₁).mp (firstZero_apply a₁ h ▸ ht.2)]

/-- Negativity of `explicitPiece` on `(t₁, t₁ + 2)` under `0 < a₁` and `t₁ + 2 ≤ p₁`. -/
theorem explicitPiece_neg_of_mem_Ioo {a₁ a₂ p₁ h t : ℝ} (ha₁ : 0 < a₁)
    (h2 : firstZero a₁ h + 2 ≤ p₁) (ht : t ∈ Ioo (firstZero a₁ h) (firstZero a₁ h + 2)) :
    explicitPiece a₁ a₂ p₁ h t < 0 := by
  rcases le_or_gt t (firstZero a₁ h + 1) with hle | hgt
  · rw [explicitPiece_of_le_t1_add_one hle]
    linarith [(div_lt_iff₀ ha₁).mp (firstZero_apply a₁ h ▸ ht.1)]
  · rw [explicitPiece_of_mem_Icc_two ha₁.ne' ⟨hgt.le, by linarith [ht.2, h2]⟩]
    linarith [(lt_div_iff₀ ha₁).mp (by rw [← firstZero_apply]; linarith [ht.2] :
      t - 2 < h / a₁)]

private lemma valAtP1_eq {a₁ p₁ h : ℝ} (ha₁ : a₁ ≠ 0) :
    valAtP1 a₁ p₁ h = a₁ * (p₁ - (firstZero a₁ h + 2)) := by
  rw [valAtP1_apply, firstZero_apply]; field_simp; ring

/-- Positive lower bound on `explicitPiece` over `[u, p₁ + p₂]` whenever `t₁ + 2 < u`. -/
theorem explicitPiece_ge_of_mem_Icc {a₁ a₂ p₁ p₂ h u t : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hadm : ShapeAdmissible a₁ a₂ p₁ p₂ h) (hu : firstZero a₁ h + 2 < u)
    (ht : t ∈ Icc u (p₁ + p₂)) : min (a₁ * (u - (firstZero a₁ h + 2)))
      (min (valAtP1 a₁ p₁ h) (returnMap a₁ a₂ p₁ p₂ h)) ≤ explicitPiece a₁ a₂ p₁ h t := by
  obtain ⟨_, h2, hp₁, hT, _⟩ := (shapeAdmissible_iff _ _ _ _ _).mp hadm
  rcases le_or_gt t p₁ with htp | hpt
  · rw [explicitPiece_of_mem_Icc_two ha₁.ne' ⟨by linarith [hu, ht.1], htp⟩, show -h + a₁ * t -
      2 * a₁ = a₁ * (t - (firstZero a₁ h + 2)) by rw [firstZero_apply]; field_simp; ring]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) ha₁.le)
  rcases le_or_gt t (firstZero a₁ h + 3) with ht3 | h3t
  · rw [explicitPiece_of_mem_Icc_three (by linarith) ⟨hpt.le, ht3⟩]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by nlinarith [hpt.le, ha₂.le])
  rw [explicitPiece_of_ge_t1_add_three ha₁.ne' hp₁ h3t.le, ← explicitPiece_at_period ha₁.ne' hp₁
    hT.le, explicitPiece_of_ge_t1_add_three ha₁.ne' hp₁ hT.le]
  exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by nlinarith [ht.2, ha₂.le])

/-- Positivity of `explicitPiece` on `(t₁ + 2, p₁ + p₂]` under `ShapeAdmissible`. -/
theorem explicitPiece_pos_of_mem_Ioc {a₁ a₂ p₁ p₂ h t : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hadm : ShapeAdmissible a₁ a₂ p₁ p₂ h) (ht : t ∈ Ioc (firstZero a₁ h + 2) (p₁ + p₂)) :
    0 < explicitPiece a₁ a₂ p₁ h t := by
  obtain ⟨_, h2, _, _, hret⟩ := (shapeAdmissible_iff _ _ _ _ _).mp hadm
  exact lt_of_lt_of_le (lt_min (mul_pos ha₁ (by linarith [ht.1]))
    (lt_min (by rw [valAtP1_eq ha₁.ne']; exact mul_pos ha₁ (by linarith)) hret))
    (explicitPiece_ge_of_mem_Icc ha₁ ha₂ hadm ht.1 ⟨le_rfl, ht.2⟩)

/-- Nonnegativity of `explicitPiece` on `[t₁ + 2, p₁ + p₂]` under `ShapeAdmissible`. -/
theorem explicitPiece_nonneg_of_mem_Icc {a₁ a₂ p₁ p₂ h t : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hadm : ShapeAdmissible a₁ a₂ p₁ p₂ h) (ht : t ∈ Icc (firstZero a₁ h + 2) (p₁ + p₂)) :
    0 ≤ explicitPiece a₁ a₂ p₁ h t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [explicitPiece_at_t1_add_two ha₁.ne' ((shapeAdmissible_iff _ _ _ _ _).mp hadm).2.1.le]
  · exact (explicitPiece_pos_of_mem_Ioc ha₁ ha₂ hadm ⟨hlt, ht.2⟩).le

private lemma explicitPiece_lipschitz_of_le {a₁ a₂ p₁ h₁ h₂ t : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₁₂ : a₂ ≤ a₁) (h₁p : p₁ < firstZero a₁ h₁ + 3) (h₂l : firstZero a₁ h₂ + 1 < p₁)
    (hle : h₁ ≤ h₂) : |explicitPiece a₁ a₂ p₁ h₁ t - explicitPiece a₁ a₂ p₁ h₂ t| ≤ h₂ - h₁ := by
  let t₁ := firstZero a₁ h₁; let t₂ := firstZero a₁ h₂
  have ht₁₂ : t₁ ≤ t₂ := by
    simp only [t₁, t₂, firstZero_apply]; exact div_le_div_of_nonneg_right hle ha₁.le
  have hat₁ : a₁ * t₁ = h₁ := by dsimp [t₁]; rw [firstZero_apply]; field_simp
  have hat₂ : a₁ * t₂ = h₂ := by dsimp [t₂]; rw [firstZero_apply]; field_simp
  have hpk : ∀ x, valAtPeak a₁ a₂ p₁ x =
      a₂ * firstZero a₁ x - x + a₁ * p₁ - 2 * a₁ + 3 * a₂ - a₂ * p₁ := fun _ ↦ by
    rw [valAtPeak_apply, firstZero_apply]; field_simp
  rcases le_or_gt t (t₁ + 1) with ht1 | ht1
  · rw [explicitPiece_of_le_t1_add_one ht1, explicitPiece_of_le_t1_add_one (by linarith), abs_le]
    constructor <;> linarith
  rcases le_or_gt t (t₂ + 1) with ht2 | ht2
  · rw [explicitPiece_of_mem_Icc_two ha₁.ne' ⟨ht1.le, ht2.trans h₂l.le⟩,
      explicitPiece_of_le_t1_add_one ht2, abs_le]; constructor <;> nlinarith [ht1.le, ht2]
  rcases le_or_gt t p₁ with htp | htp
  · rw [explicitPiece_of_mem_Icc_two ha₁.ne' ⟨by linarith, htp⟩,
      explicitPiece_of_mem_Icc_two ha₁.ne' ⟨ht2.le, htp⟩, abs_le]; constructor <;> linarith
  rcases le_or_gt t (t₁ + 3) with ht3 | ht3
  · rw [explicitPiece_of_mem_Icc_three (by linarith) ⟨htp.le, ht3⟩,
      explicitPiece_of_mem_Icc_three h₂l ⟨htp.le, by linarith⟩,
      valAtP1_apply, valAtP1_apply, abs_le]; constructor <;> linarith
  rcases le_or_gt t (t₂ + 3) with ht4 | ht4
  · rw [explicitPiece_of_ge_t1_add_three ha₁.ne' h₁p ht3.le,
      explicitPiece_of_mem_Icc_three h₂l ⟨htp.le, ht4⟩, hpk h₁, valAtP1_apply, abs_le]
    have := mul_nonneg (sub_nonneg.mpr ha₁₂) (sub_nonneg.mpr ht3.le)
    constructor <;> nlinarith [ht3, ht4, ha₂.le]
  rw [explicitPiece_of_ge_t1_add_three ha₁.ne' h₁p (by linarith),
    explicitPiece_of_ge_t1_add_three ha₁.ne' (by linarith) ht4.le, hpk h₁, hpk h₂, abs_le]
  have := mul_nonneg (sub_nonneg.mpr ha₁₂) (sub_nonneg.mpr ht₁₂)
  have := mul_nonneg ha₂.le (sub_nonneg.mpr ht₁₂)
  constructor <;> linarith

/-- Uniform Lipschitz estimate on `[0, p₁ + p₂]` for `explicitPiece` with respect to `h`. -/
theorem explicitPiece_lipschitz_Icc {a₁ a₂ p₁ p₂ h₁ h₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₁₂ : a₂ ≤ a₁) (hadm₁ : ShapeAdmissible a₁ a₂ p₁ p₂ h₁)
    (hadm₂ : ShapeAdmissible a₁ a₂ p₁ p₂ h₂) : ∀ t ∈ Icc 0 (p₁ + p₂),
      |explicitPiece a₁ a₂ p₁ h₁ t - explicitPiece a₁ a₂ p₁ h₂ t| ≤ |h₁ - h₂| := fun _ _ ↦ by
  obtain ⟨_, h₁2, h₁p, _, _⟩ := (shapeAdmissible_iff _ _ _ _ _).mp hadm₁
  obtain ⟨_, h₂2, h₂p, _, _⟩ := (shapeAdmissible_iff _ _ _ _ _).mp hadm₂
  rcases le_total h₁ h₂ with hle | hle
  · rw [abs_sub_comm h₁ h₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact explicitPiece_lipschitz_of_le ha₁ ha₂ ha₁₂ h₁p (by linarith) hle
  · rw [abs_sub_comm (explicitPiece _ _ _ h₁ _), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact explicitPiece_lipschitz_of_le ha₁ ha₂ ha₁₂ h₂p (by linarith) hle

/-! ### 2. One-Period DDE Identification and Periodic Extensions -/

private lemma hasDerivAt_aff_eq (c m x₀ : ℝ) {f : ℝ → ℝ} {u v t : ℝ} (ht : t ∈ Ioo u v)
    (h : ∀ r ∈ Ioo u v, f r = c + m * (r - x₀)) : HasDerivAt f m t :=
  (by simpa using (((hasDerivAt_id t).sub_const x₀).const_mul m).const_add c :
    HasDerivAt (fun r ↦ c + m * (r - x₀)) m t).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) h)

private lemma explicitPiece_hasDerivAt_off {a₁ a₂ p₁ p₂ h : ℝ} (ha₁ : 0 < a₁) (hh : 0 < h)
    (h2 : firstZero a₁ h + 2 < p₁) (hp₁ : p₁ < firstZero a₁ h + 3) (hp₂ : 0 < p₂)
    (hpos4 : ∀ s ∈ Ioc (firstZero a₁ h + 2) (p₁ + p₂), 0 < explicitPiece a₁ a₂ p₁ h s)
    {z : ℝ → ℝ} (hz_neg : ∀ s ∈ Ico (-1 : ℝ) 0, 0 < z s)
    (hz_pos : ∀ s ∈ Ico 0 (p₁ + p₂), z s = explicitPiece a₁ a₂ p₁ h s) :
    ∀ t ∈ Ioo 0 (p₁ + p₂) \ {firstZero a₁ h + 1, p₁, firstZero a₁ h + 3},
      HasDerivAt (explicitPiece a₁ a₂ p₁ h) (a₀ a₁ a₂ p₁ p₂ t * f₀ (z (t - 1))) t := by
  let t₁ := firstZero a₁ h
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; rw [firstZero_apply]; exact div_pos hh ha₁
  have hT_pos : 0 < p₁ + p₂ := by linarith
  intro t ⟨ht, htS⟩
  rcases lt_or_gt_of_ne (mt Or.inl htS) with hlt1 | hgt1
  · have hlag : 0 < z (t - 1) := (lt_or_ge (t - 1) 0).elim
      (fun h0 ↦ hz_neg _ ⟨by linarith [ht.1], h0⟩) fun h0 ↦ by
        rw [hz_pos _ ⟨h0, by linarith [ht.2]⟩]
        exact explicitPiece_pos_of_mem_Ico ha₁ ⟨h0, by linarith⟩
    rw [a₀_of_mem_Ico_left hp₂.le hT_pos ⟨ht.1.le, by linarith [h2]⟩, f₀_of_pos hlag, mul_neg_one]
    exact hasDerivAt_aff_eq h (-a₁) 0 ⟨ht.1, hlt1⟩ fun r hr ↦ by
      rw [explicitPiece_of_le_t1_add_one hr.2.le]; ring
  rcases lt_or_gt_of_ne (mt (Or.inr ∘ Or.inl) htS) with hltp | hgtp
  · rw [a₀_of_mem_Ico_left hp₂.le hT_pos ⟨by linarith, hltp⟩, f₀_of_neg (by
      rw [hz_pos _ ⟨by linarith, by linarith [ht.2]⟩]
      exact explicitPiece_neg_of_mem_Ioo ha₁ h2.le ⟨by linarith, by linarith [hp₁]⟩), mul_one]
    exact hasDerivAt_aff_eq (-h - 2 * a₁) a₁ 0 ⟨hgt1, hltp⟩ fun r hr ↦ by
      rw [explicitPiece_of_mem_Icc_two ha₁.ne' ⟨hr.1.le, hr.2.le⟩]; ring
  rcases lt_or_gt_of_ne (mt (Or.inr ∘ Or.inr) htS) with hlt3 | hgt3
  · rw [a₀_of_mem_Ico_right (by linarith) hT_pos ⟨hgtp.le, ht.2⟩, f₀_of_neg (by
      rw [hz_pos _ ⟨by linarith [h2], by linarith [ht.2]⟩]
      exact explicitPiece_neg_of_mem_Ioo ha₁ h2.le ⟨by linarith [h2], by linarith⟩), mul_one]
    exact hasDerivAt_aff_eq (valAtP1 a₁ p₁ h) a₂ p₁ ⟨hgtp, hlt3⟩ fun _ hr ↦
      explicitPiece_of_mem_Icc_three (by linarith) ⟨hr.1.le, hr.2.le⟩
  rw [a₀_of_mem_Ico_right (by linarith) hT_pos ⟨by linarith [hp₁], ht.2⟩, f₀_of_pos (by
    rw [hz_pos _ ⟨by linarith [ht₁_pos], by linarith [ht.2]⟩]
    exact hpos4 _ ⟨by linarith, by linarith [ht.2]⟩), mul_neg_one]
  exact hasDerivAt_aff_eq (valAtPeak a₁ a₂ p₁ h) (-a₂) (t₁ + 3) ⟨hgt3, ht.2⟩ fun r hr ↦ by
    rw [explicitPiece_of_ge_t1_add_three ha₁.ne' hp₁ hr.1.le]; ring

private lemma stepSol_eq_explicitPiece_on_Icc_of_pos {a₁ a₂ p₁ p₂ h : ℝ} (ha₁ : 0 < a₁)
    (hh : 0 < h) (h2 : firstZero a₁ h + 2 < p₁) (hp₁ : p₁ < firstZero a₁ h + 3) (hp₂ : 0 < p₂)
    (hpos4 : ∀ t ∈ Ioc (firstZero a₁ h + 2) (p₁ + p₂), 0 < explicitPiece a₁ a₂ p₁ h t)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    (hφ_pos : ∀ s ∈ Icc (-1 : ℝ) 0, 0 < φ s) (hφ0 : φ 0 = h) :
    ∀ t ∈ Icc 0 (p₁ + p₂), stepSol (a₀ a₁ a₂ p₁ p₂) f₀ φ t = explicitPiece a₁ a₂ p₁ h t := by
  let t₁ := firstZero a₁ h; let T := p₁ + p₂
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; rw [firstZero_apply]; exact div_pos hh ha₁
  let y : ℝ → ℝ := fun t ↦ if t ≤ 0 then φ t else explicitPiece a₁ a₂ p₁ h t
  have hy_neg : ∀ s ∈ Icc (-1 : ℝ) 0, y s = φ s := fun _ hs ↦ ite_eq_left_iff.mpr (absurd hs.2)
  have hy_pos : ∀ t ∈ Icc 0 T, y t = explicitPiece a₁ a₂ p₁ h t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [y, hφ0, explicitPiece_zero ha₁ hh.le]
    · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hlt.not_ge
  have hy_cont : ContinuousOn y (Icc (-1) T) :=
    (Icc_union_Icc_eq_Icc (a := (-1 : ℝ)) (b := 0) (c := T) (by norm_num) (by linarith)) ▸
    (hφ.congr hy_neg).union_of_isClosed ((continuousOn_explicitPiece (a₂ := a₂) ha₁.ne'
      (by linarith) hp₁).congr hy_pos) isClosed_Icc isClosed_Icc
  have hd_ep := explicitPiece_hasDerivAt_off ha₁ hh h2 hp₁ hp₂ hpos4
    (fun s hs ↦ by rw [hy_neg s ⟨hs.1, hs.2.le⟩]; exact hφ_pos s ⟨hs.1, hs.2.le⟩)
    (fun s hs ↦ hy_pos s ⟨hs.1, hs.2.le⟩)
  have heq : ∀ t ∈ Icc (-1) T, stepSol (a₀ a₁ a₂ p₁ p₂) f₀ φ t = y t := eqOn_Icc_of_integral
    (fun s hs ↦ by rw [stepSol_of_le_zero _ _ _ hs.2, hy_neg s hs])
    (fun t ht ↦ by
      rw [stepSol_of_le_zero _ _ _ le_rfl]
      exact stepSol_eq_integral (measurable_a₀ _ _ _ _) measurable_f₀ (abs_a₀_le _ _ _ _)
        abs_f₀_le_one hφ ht.1)
    fun t ht ↦ by
      have hi : IntervalIntegrable (fun s ↦ a₀ a₁ a₂ p₁ p₂ s * f₀ (y (s - 1))) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (IntegrableOn.of_bound
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          ((measurable_a₀ a₁ a₂ p₁ p₂).aemeasurable.mul (measurable_f₀.comp_aemeasurable
            ((hy_cont.comp (continuous_sub_right 1).continuousOn fun _ hs ↦
              ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩).aemeasurable
              measurableSet_Icc))).aestronglyMeasurable (max |a₁| |a₂|)
          (ae_of_all _ fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (abs_f₀_le_one _)).trans
              (abs_a₀_le _ _ _ _ s)))
      have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le y
        (fun s ↦ a₀ a₁ a₂ p₁ p₂ s * f₀ (y (s - 1))) ht.1
        (((finite_singleton (t₁ + 3)).insert p₁).insert (t₁ + 1)).countable
        (hy_cont.mono (Icc_subset_Icc (by norm_num) ht.2))
        (fun s ⟨hs, hsS⟩ ↦ (hd_ep s ⟨⟨hs.1, hs.2.trans_le ht.2⟩, hsS⟩).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hs.1 (hs.2.trans_le ht.2)) fun r hr ↦
            hy_pos r ⟨hr.1.le, hr.2.le⟩)) hi
      linarith [hftc]
  intro t ht; rw [heq t ⟨by linarith [ht.1], ht.2⟩, hy_pos t ht]

/-- For any continuous initial function `φ > 0` on `[-1, 0]` with `φ 0 = h` and any
`ShapeAdmissible` height `h`, `stepSol` equals `explicitPiece` on `[0, p₁ + p₂]`. -/
theorem stepSol_eq_explicitPiece_on_Icc {a₁ a₂ p₁ p₂ h : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hadm : ShapeAdmissible a₁ a₂ p₁ p₂ h) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-1) 0)) (hφ_pos : ∀ s ∈ Icc (-1 : ℝ) 0, 0 < φ s)
    (hφ0 : φ 0 = h) :
    ∀ t ∈ Icc 0 (p₁ + p₂), stepSol (a₀ a₁ a₂ p₁ p₂) f₀ φ t = explicitPiece a₁ a₂ p₁ h t := by
  obtain ⟨hh, h2, hp₁, hT, _⟩ := (shapeAdmissible_iff _ _ _ _ _).mp hadm
  exact stepSol_eq_explicitPiece_on_Icc_of_pos ha₁ hh h2 hp₁ (by linarith)
    (fun t ht ↦ explicitPiece_pos_of_mem_Ioc ha₁ ha₂ hadm ht) hφ hφ_pos hφ0

/-- Periodic extension of `explicitPiece` with period `p₁ + p₂`. -/
noncomputable def explicitPeriodic (a₁ a₂ p₁ p₂ h : ℝ) : ℝ → ℝ :=
  periodicExtend (p₁ + p₂) (explicitPiece a₁ a₂ p₁ h)

/-- Definitional unfolding of `explicitPeriodic`. -/
theorem explicitPeriodic_def (a₁ a₂ p₁ p₂ h : ℝ) : explicitPeriodic a₁ a₂ p₁ p₂ h =
    periodicExtend (p₁ + p₂) (explicitPiece a₁ a₂ p₁ h) := by unfold explicitPeriodic; rfl

/-- Pointwise evaluation of `explicitPeriodic`. -/
theorem explicitPeriodic_apply (a₁ a₂ p₁ p₂ h t : ℝ) : explicitPeriodic a₁ a₂ p₁ p₂ h t =
    periodicExtend (p₁ + p₂) (explicitPiece a₁ a₂ p₁ h) t := by unfold explicitPeriodic; rfl

/-- Candidate fixed-point periodic solution at initial height `fixedHeight a₁ a₂ p₁ p₂`. -/
noncomputable def fixedPeriodicSol (a₁ a₂ p₁ p₂ : ℝ) : ℝ → ℝ :=
  explicitPeriodic a₁ a₂ p₁ p₂ (fixedHeight a₁ a₂ p₁ p₂)

/-- Definitional unfolding of `fixedPeriodicSol`. -/
theorem fixedPeriodicSol_def (a₁ a₂ p₁ p₂ : ℝ) : fixedPeriodicSol a₁ a₂ p₁ p₂ =
    explicitPeriodic a₁ a₂ p₁ p₂ (fixedHeight a₁ a₂ p₁ p₂) := by unfold fixedPeriodicSol; rfl

/-- Pointwise evaluation of `fixedPeriodicSol`. -/
theorem fixedPeriodicSol_apply (a₁ a₂ p₁ p₂ t : ℝ) : fixedPeriodicSol a₁ a₂ p₁ p₂ t =
    explicitPeriodic a₁ a₂ p₁ p₂ (fixedHeight a₁ a₂ p₁ p₂) t := by unfold fixedPeriodicSol; rfl

/-! ### 3. Repaired Main Periodicity, Stability, and Symmetry Theorems -/

private lemma FixedShapeAdmissible.one_lt_period {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) : 1 < p₁ + p₂ :=
  (isPositiveParams_iff _ _ _ _).mp hAdm.isPositiveParams |>.2.2.2.2

private lemma periodic_fixedPeriodicSol {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    Function.Periodic (fixedPeriodicSol a₁ a₂ p₁ p₂) (p₁ + p₂) := by
  rw [fixedPeriodicSol_def, explicitPeriodic_def]
  exact periodic_periodicExtend (by linarith [hAdm.one_lt_period]) _

private lemma fixedPeriodic_endpoint {a₁ a₂ p₁ p₂ : ℝ} (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂) (p₁ + p₂) =
      explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂) 0 := by
  have ha₁ := hAdm.a1_pos
  rw [explicitPiece_at_period ha₁.ne' hAdm.p1_lt_t1_add_three hAdm.t1_add_three_lt_period.le,
    returnMap_fixedHeight ha₁.ne' hAdm.a2_lt_a1.ne',
    explicitPiece_zero ha₁ hAdm.fixedHeight_pos.le]

private lemma fixedPeriodicSol_eq_of_mem_Icc {a₁ a₂ p₁ p₂ t : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) (ht : t ∈ Icc 0 (p₁ + p₂)) :
    fixedPeriodicSol a₁ a₂ p₁ p₂ t = explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂) t := by
  rw [fixedPeriodicSol_apply, explicitPeriodic_apply]
  exact periodicExtend_eq_of_mem_Icc (by linarith [hAdm.one_lt_period])
    (fixedPeriodic_endpoint hAdm) ht

private lemma fixedPeriodicSol_zero {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    fixedPeriodicSol a₁ a₂ p₁ p₂ 0 = fixedHeight a₁ a₂ p₁ p₂ := by
  rw [fixedPeriodicSol_eq_of_mem_Icc hAdm ⟨le_rfl, by linarith [hAdm.one_lt_period]⟩,
    explicitPiece_zero hAdm.a1_pos hAdm.fixedHeight_pos.le]

/-- Under `FixedShapeAdmissible`, `fixedPeriodicSol a₁ a₂ p₁ p₂` is a global `(p₁ + p₂)`-periodic
DDE solution `IsPeriodicDDESol (a₀ a₁ a₂ p₁ p₂) f₀ (p₁ + p₂)`. -/
theorem fixed_periodic_solution_exists {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    IsPeriodicDDESol (a₀ a₁ a₂ p₁ p₂) f₀ (p₁ + p₂) (fixedPeriodicSol a₁ a₂ p₁ p₂) := by
  have ha₁ := hAdm.a1_pos; have hT : 0 < p₁ + p₂ := by linarith [hAdm.one_lt_period]
  have hd := explicitPiece_hasDerivAt_off ha₁ hAdm.fixedHeight_pos hAdm.t1_add_two_lt_p1
    hAdm.p1_lt_t1_add_three hAdm.p2_pos
    (fun _ hs ↦ explicitPiece_pos_of_mem_Ioc ha₁ hAdm.a2_pos hAdm.shapeAdmissible hs)
    (fun s hs ↦ by
      rw [← periodic_periodicExtend hT.ne' _ s, periodicExtend_eq_of_mem_Ico hT
        ⟨by linarith [hs.1, hAdm.one_lt_period], by linarith [hs.2]⟩]
      exact explicitPiece_pos_of_mem_Ioc ha₁ hAdm.a2_pos hAdm.shapeAdmissible
        ⟨by linarith [hs.1, hAdm.t1_add_three_lt_period], by linarith [hs.2]⟩)
    (fun s hs ↦ periodicExtend_eq_of_mem_Ico hT hs _)
  rw [fixedPeriodicSol_def, explicitPeriodic_def]
  exact isPeriodicDDESol_periodicExtend hT (periodic_a₀ hT.ne')
    (continuousOn_explicitPiece ha₁.ne' (by linarith [hAdm.t1_add_two_lt_p1])
      hAdm.p1_lt_t1_add_three) (fixedPeriodic_endpoint hAdm)
    (((finite_singleton _).insert _).insert _).countable hd

private lemma explicitPiece_zero_iff_of_mem_Ico {a₁ a₂ p₁ p₂ h u : ℝ} (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hadm : ShapeAdmissible a₁ a₂ p₁ p₂ h) (hu : u ∈ Ico 0 (p₁ + p₂))
    (hzu : explicitPiece a₁ a₂ p₁ h u = 0) : u = firstZero a₁ h ∨ u = firstZero a₁ h + 2 := by
  rcases lt_trichotomy u (firstZero a₁ h) with h1 | rfl | h1
  · exact absurd hzu (explicitPiece_pos_of_mem_Ico ha₁ ⟨hu.1, h1⟩).ne'
  · exact Or.inl rfl
  rcases lt_trichotomy u (firstZero a₁ h + 2) with h2 | rfl | h2
  · exact absurd hzu (explicitPiece_neg_of_mem_Ioo ha₁
      ((shapeAdmissible_iff _ _ _ _ _).mp hadm).2.1.le ⟨h1, h2⟩).ne
  · exact Or.inr rfl
  · exact absurd hzu (explicitPiece_pos_of_mem_Ioc ha₁ ha₂ hadm ⟨h2, hu.2.le⟩).ne'

/-- Under `FixedShapeAdmissible`, `fixedPeriodicSol a₁ a₂ p₁ p₂` is slowly oscillating. -/
theorem fixed_periodic_solution_slowly_oscillating {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    IsSlowlyOscillating (fixedPeriodicSol a₁ a₂ p₁ p₂) := by
  have ha₁ := hAdm.a1_pos; have hfix := hAdm.fixedHeight_pos
  have hper := periodic_fixedPeriodicSol hAdm
  let hStar := fixedHeight a₁ a₂ p₁ p₂; let t₁ := firstZero a₁ hStar; let T := p₁ + p₂
  have hT : 0 < T := by linarith [hAdm.one_lt_period]
  have ht₁_pos : 0 < t₁ := by dsimp [t₁]; rw [firstZero_apply]; exact div_pos hfix ha₁
  have hper_at : ∀ y ∈ Icc 0 T, ∀ M : ℝ,
      ∃ t ≥ M, fixedPeriodicSol a₁ a₂ p₁ p₂ t = explicitPiece a₁ a₂ p₁ hStar y := fun y hy M ↦
    ⟨y + (⌈M / T⌉ : ℝ) * T, by linarith [hy.1, (div_le_iff₀ hT).mp (Int.le_ceil (M / T))], by
      rw [hper.int_mul _ y, fixedPeriodicSol_eq_of_mem_Icc hAdm hy]⟩
  have hzero : ∀ z : ℝ, fixedPeriodicSol a₁ a₂ p₁ p₂ z = 0 →
      z - (⌊z / T⌋ : ℝ) * T = t₁ ∨ z - (⌊z / T⌋ : ℝ) * T = t₁ + 2 := fun z hz ↦ by
    have hu : z - (⌊z / T⌋ : ℝ) * T ∈ Ico 0 T :=
      ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (z / T))],
       by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (z / T))]⟩
    have hp := hper.int_mul ⌊z / T⌋ (z - (⌊z / T⌋ : ℝ) * T)
    rw [sub_add_cancel, fixedPeriodicSol_eq_of_mem_Icc hAdm ⟨hu.1, hu.2.le⟩] at hp
    exact explicitPiece_zero_iff_of_mem_Ico ha₁ hAdm.a2_pos hAdm.shapeAdmissible hu
      (hp.symm.trans hz)
  refine (isSlowlyOscillating_iff _).mpr ⟨fun M ↦ ?_, fun M ↦ ?_, fun M ↦ ?_,
      fun z₁ z₂ hz₁ hz₂ hlt ↦ ?_⟩
  · obtain ⟨t, ht, h⟩ := hper_at t₁ ⟨ht₁_pos.le, by linarith [hAdm.t1_add_three_lt_period]⟩ M
    exact ⟨t, ht, by rw [h, explicitPiece_at_t1 ha₁.ne']⟩
  · obtain ⟨t, ht, h⟩ := hper_at 0 ⟨le_rfl, hT.le⟩ M
    exact ⟨t, ht, by rw [h, explicitPiece_zero ha₁ hfix.le]; exact hfix⟩
  · obtain ⟨t, ht, h⟩ :=
      hper_at (t₁ + 1) ⟨by linarith, by linarith [hAdm.t1_add_three_lt_period]⟩ M
    exact ⟨t, ht, by rw [h, explicitPiece_at_t1_add_one ha₁.ne']; linarith⟩
  rcases eq_or_lt_of_le (Int.floor_mono (div_le_div_of_nonneg_right hlt.le hT.le)) with
    hkeq | hklt
  · have h1 := hzero z₁ hz₁; have h2 := hzero z₂ hz₂; rw [hkeq] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  · have h2 : (⌊z₁ / T⌋ : ℝ) + 1 ≤ ⌊z₂ / T⌋ := by exact_mod_cast Int.add_one_le_of_lt hklt
    have hT_le : T ≤ ((⌊z₂ / T⌋ : ℝ) - ⌊z₁ / T⌋) * T := by nlinarith
    rcases hzero z₁ hz₁ with h1 | h1 <;> rcases hzero z₂ hz₂ with h2' | h2' <;>
      linarith [hAdm.t1_add_three_lt_period]

private lemma shapeAdmissible_near_fixedHeight {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    ∃ δ₁ > 0, ∀ h : ℝ, |h - fixedHeight a₁ a₂ p₁ p₂| < δ₁ → ShapeAdmissible a₁ a₂ p₁ p₂ h := by
  have ha₁ := hAdm.a1_pos; let hStar := fixedHeight a₁ a₂ p₁ p₂; let t₁ := firstZero a₁ hStar
  let d := min (p₁ - (t₁ + 2)) (min (t₁ + 3 - p₁) (p₁ + p₂ - (t₁ + 3)))
  have hd : 0 < d := lt_min (by linarith [hAdm.t1_add_two_lt_p1])
    (lt_min (by linarith [hAdm.p1_lt_t1_add_three]) (by linarith [hAdm.t1_add_three_lt_period]))
  refine ⟨min hStar (a₁ * d), lt_min hAdm.fixedHeight_pos (mul_pos ha₁ hd), fun h hh ↦ ?_⟩
  have h1 := hh.trans_le (min_le_left _ _)
  have h2 : |firstZero a₁ h - t₁| < d := by
    rw [firstZero_apply, show t₁ = firstZero a₁ hStar from rfl, firstZero_apply, ← sub_div,
      abs_div, abs_of_pos ha₁, div_lt_iff₀ ha₁, mul_comm d a₁]
    exact hh.trans_le (min_le_right _ _)
  have hret : |returnMap a₁ a₂ p₁ p₂ h - hStar| < hStar := by
    rw [returnMap_sub_fixedHeight ha₁.ne' hAdm.a2_lt_a1.ne', abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_slopeM_lt_one hAdm.a2_pos hAdm.a2_lt_a1).le).trans_lt h1
  obtain ⟨h2l, h2u⟩ := abs_lt.mp h2
  have ⟨hd1, hd2, hd3⟩ : d ≤ p₁ - (t₁ + 2) ∧ d ≤ t₁ + 3 - p₁ ∧ d ≤ p₁ + p₂ - (t₁ + 3) :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  exact (shapeAdmissible_iff _ _ _ _ _).mpr ⟨by linarith [(abs_lt.mp h1).1],
    by linarith, by linarith, by linarith, by linarith [(abs_lt.mp hret).1]⟩

private lemma forward_sol_decay_bound {a₁ a₂ p₁ p₂ δ₁ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂)
    (hball : ∀ h, |h - fixedHeight a₁ a₂ p₁ p₂| < δ₁ → ShapeAdmissible a₁ a₂ p₁ p₂ h)
    {φ x : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc (-1) 0))
    (hφ_pos : ∀ s ∈ Icc (-1 : ℝ) 0, 0 < φ s)
    (hφ0 : |φ 0 - fixedHeight a₁ a₂ p₁ p₂| < δ₁)
    (hx : IsForwardDDESol (a₀ a₁ a₂ p₁ p₂) f₀ φ x) : ∀ t ≥ 0,
      |x t - fixedPeriodicSol a₁ a₂ p₁ p₂ t| ≤
        |slopeM a₁ a₂| ^ Nat.floor (t / (p₁ + p₂)) * |φ 0 - fixedHeight a₁ a₂ p₁ p₂| := by
  have ha₁ := hAdm.a1_pos; let hStar := fixedHeight a₁ a₂ p₁ p₂; let T := p₁ + p₂
  have hT_pos : 0 < T := by linarith [hAdm.one_lt_period]
  have hm_lt : |slopeM a₁ a₂| < 1 := abs_slopeM_lt_one hAdm.a2_pos hAdm.a2_lt_a1
  let P : ℕ → Prop := fun k ↦ ContinuousOn (fun s ↦ x (s + (k : ℝ) * T)) (Icc (-1) 0) ∧
    (∀ s ∈ Icc (-1 : ℝ) 0, 0 < x (s + (k : ℝ) * T)) ∧
    |x ((k : ℝ) * T) - hStar| ≤ |slopeM a₁ a₂| ^ k * |φ 0 - hStar|
  have hstep : ∀ k : ℕ, P k → ShapeAdmissible a₁ a₂ p₁ p₂ (x ((k : ℝ) * T)) ∧
      (∀ u ∈ Icc 0 T, x (u + (k : ℝ) * T) = explicitPiece a₁ a₂ p₁ (x ((k : ℝ) * T)) u) :=
    fun k ⟨hck, hpk, hbk⟩ ↦ by
      have hadm_k := hball _ ((hbk.trans (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg (slopeM a₁ a₂)) hm_lt.le (n := k)))).trans_lt hφ0)
      have huniq := eqOn_of_isForwardDDESol (measurable_a₀ _ _ _ _) measurable_f₀
        (abs_a₀_le _ _ _ _) abs_f₀_le_one
        (isForwardDDESol_shift_nat_mul_period hT_pos.le (periodic_a₀ hT_pos.ne') hx k)
        (isForwardDDESol_stepSol_a₀ ha₁ hAdm.a2_pos hAdm.p1_pos hAdm.p2_pos hck hpk)
      exact ⟨hadm_k, fun u hu ↦ by
        rw [huniq u (by linarith [hu.1])]
        exact stepSol_eq_explicitPiece_on_Icc ha₁ hAdm.a2_pos hadm_k hck hpk (by simp) u hu⟩
  have hind : ∀ k : ℕ, P k := Nat.rec
    (have hx0 : ∀ s ∈ Icc (-1 : ℝ) 0, x (s + ((0 : ℕ) : ℝ) * T) = φ s := fun s hs ↦ by
      simpa using ((isForwardDDESol_iff _ _ _ _).mp hx).1 s hs
    ⟨hφ_cont.congr hx0, fun s hs ↦ by rw [hx0 s hs]; exact hφ_pos s hs,
      by rw [show x (((0 : ℕ) : ℝ) * T) = φ 0 by simpa using hx0 0 ⟨by norm_num, le_rfl⟩,
        pow_zero, one_mul]⟩)
    fun k ih ↦ by
      obtain ⟨hadm_k, heq⟩ := hstep k ih
      have ha := (shapeAdmissible_iff _ _ _ _ _).mp hadm_k
      refine ⟨((isForwardDDESol_iff _ _ _ _).mp hx).2.1.comp
        (continuous_id.add continuous_const).continuousOn fun s hs ↦ mem_Ici.mpr (by
          linarith [hs.1, mul_nonneg (Nat.cast_nonneg (k + 1)) hT_pos.le]), fun s hs ↦ ?_, ?_⟩
      · rw [show s + ((k + 1 : ℕ) : ℝ) * T = (s + T) + (k : ℝ) * T by push_cast; ring,
          heq (s + T) ⟨by linarith [hs.1, hAdm.one_lt_period], by linarith [hs.2]⟩]
        exact explicitPiece_pos_of_mem_Ioc ha₁ hAdm.a2_pos hadm_k
          ⟨by linarith [hs.1, ha.2.2.2.1], by linarith [hs.2]⟩
      · rw [show ((k + 1 : ℕ) : ℝ) * T = T + (k : ℝ) * T by push_cast; ring,
          heq T ⟨hT_pos.le, le_rfl⟩, explicitPiece_at_period ha₁.ne' ha.2.2.1 ha.2.2.2.1.le,
          returnMap_sub_fixedHeight ha₁.ne' hAdm.a2_lt_a1.ne', abs_mul, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih.2.2 (abs_nonneg _)
  intro t ht; let k := Nat.floor (t / T)
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT_pos).mp (Nat.floor_le (div_nonneg ht hT_pos.le))
  have hlt_k : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp (Nat.lt_floor_add_one _)
  obtain ⟨hadm_k, heq⟩ := hstep k (hind k)
  have hbd := (explicitPiece_lipschitz_Icc ha₁ hAdm.a2_pos hAdm.a2_lt_a1.le hadm_k
    hAdm.shapeAdmissible (t - (k : ℝ) * T) ⟨by linarith, by linarith⟩).trans (hind k).2.2
  rwa [← heq _ ⟨by linarith, by linarith⟩, ← fixedPeriodicSol_eq_of_mem_Icc hAdm
    ⟨by linarith, by linarith⟩, ← (periodic_fixedPeriodicSol hAdm).nat_mul k,
    sub_add_cancel] at hbd

/-- Under `FixedShapeAdmissible`, the forward solution starting from `φ ≡ fixedHeight` agrees
with `fixedPeriodicSol` for all `t ≥ 0`. -/
theorem fixed_periodic_solution_generated_by_const {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) : ∀ t ≥ 0,
      stepSol (a₀ a₁ a₂ p₁ p₂) f₀ (fun _ ↦ fixedHeight a₁ a₂ p₁ p₂) t =
        fixedPeriodicSol a₁ a₂ p₁ p₂ t := fun t ht ↦ by
  obtain ⟨δ₁, hδ₁, hball⟩ := shapeAdmissible_near_fixedHeight hAdm
  have hbd := forward_sol_decay_bound hAdm hball continuousOn_const
    (fun _ _ ↦ hAdm.fixedHeight_pos) (by simpa using hδ₁)
    (isForwardDDESol_stepSol_a₀ hAdm.a1_pos hAdm.a2_pos hAdm.p1_pos hAdm.p2_pos
      continuousOn_const fun _ _ ↦ hAdm.fixedHeight_pos) t ht
  rw [sub_self, abs_zero, mul_zero] at hbd
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbd)

/-- Uniform Lipschitz estimate on `[0, p₁ + p₂]` between `explicitPiece ... h` and
`explicitPiece ... (fixedHeight ...)`. -/
theorem fixed_periodic_solution_lipschitz_Icc {a₁ a₂ p₁ p₂ h : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) (hadm : ShapeAdmissible a₁ a₂ p₁ p₂ h) :
    ∀ t ∈ Icc 0 (p₁ + p₂), |explicitPiece a₁ a₂ p₁ h t -
      explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂) t| ≤ |h - fixedHeight a₁ a₂ p₁ p₂| :=
  explicitPiece_lipschitz_Icc hAdm.a1_pos hAdm.a2_pos hAdm.a2_lt_a1.le hadm hAdm.shapeAdmissible

private lemma fixedPeriodicSol_pos_lb {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    ∃ m₀ > 0, ∀ s ∈ Icc (-1 : ℝ) 0, m₀ ≤ fixedPeriodicSol a₁ a₂ p₁ p₂ s := by
  have ha₁ := hAdm.a1_pos
  have hval1 : 0 < valAtP1 a₁ p₁ (fixedHeight a₁ a₂ p₁ p₂) := by
    rw [valAtP1_eq ha₁.ne']; exact mul_pos ha₁ (by linarith [hAdm.t1_add_two_lt_p1])
  refine ⟨min (a₁ * (p₁ + p₂ - 1 - (firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 2)))
      (min (valAtP1 a₁ p₁ (fixedHeight a₁ a₂ p₁ p₂)) (fixedHeight a₁ a₂ p₁ p₂)),
    lt_min (mul_pos ha₁ (by linarith [hAdm.t1_add_three_lt_period]))
      (lt_min hval1 hAdm.fixedHeight_pos), fun s hs ↦ ?_⟩
  rw [← periodic_fixedPeriodicSol hAdm s, fixedPeriodicSol_eq_of_mem_Icc hAdm
    ⟨by linarith [hs.1, hAdm.one_lt_period], by linarith [hs.2]⟩]
  simpa [returnMap_fixedHeight ha₁.ne' hAdm.a2_lt_a1.ne'] using explicitPiece_ge_of_mem_Icc
    (u := p₁ + p₂ - 1) (t := s + (p₁ + p₂)) ha₁ hAdm.a2_pos hAdm.shapeAdmissible
    (by linarith [hAdm.t1_add_three_lt_period]) ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Under `FixedShapeAdmissible`, `fixedPeriodicSol a₁ a₂ p₁ p₂` is asymptotically stable. -/
theorem fixed_periodic_solution_asymptotically_stable {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    IsAsymptoticallyStablePeriodicSol (a₀ a₁ a₂ p₁ p₂) f₀ (fixedPeriodicSol a₁ a₂ p₁ p₂) := by
  obtain ⟨δ₁, hδ₁, hball⟩ := shapeAdmissible_near_fixedHeight hAdm
  obtain ⟨m₀, hm₀, hm₀_lb⟩ := fixedPeriodicSol_pos_lb hAdm
  let hStar := fixedHeight a₁ a₂ p₁ p₂; let T := p₁ + p₂
  have hT_pos : 0 < T := by linarith [hAdm.one_lt_period]
  have hm_lt : |slopeM a₁ a₂| < 1 := abs_slopeM_lt_one hAdm.a2_pos hAdm.a2_lt_a1
  have hbd_of : ∀ η ≤ min m₀ δ₁, ∀ {φ x : ℝ → ℝ}, ContinuousOn φ (Icc (-1) 0) →
      (∀ s ∈ Icc (-1 : ℝ) 0, |φ s - fixedPeriodicSol a₁ a₂ p₁ p₂ s| < η) →
      IsForwardDDESol (a₀ a₁ a₂ p₁ p₂) f₀ φ x → ∀ t ≥ 0,
        |x t - fixedPeriodicSol a₁ a₂ p₁ p₂ t| ≤
          |slopeM a₁ a₂| ^ Nat.floor (t / T) * |φ 0 - hStar| :=
    fun η hη φ x hc hcl hx ↦ forward_sol_decay_bound hAdm hball hc
      (fun s hs ↦ by linarith [(abs_lt.mp (hcl s hs)).1, hm₀_lb s hs, hη.trans (min_le_left _ _)])
      (by rw [← fixedPeriodicSol_zero hAdm]
          exact (hcl 0 ⟨by norm_num, le_rfl⟩).trans_le (hη.trans (min_le_right _ _))) hx
  refine (isAsymptoticallyStablePeriodicSol_iff _ _ _).mpr ⟨fun ε hε ↦ ?_,
      ⟨min m₀ δ₁, lt_min hm₀ hδ₁, fun φ x hc hcl hx ↦ ?_⟩⟩
  · refine ⟨min ε (min m₀ δ₁), lt_min hε (lt_min hm₀ hδ₁), fun φ x hc hcl hx t ht ↦ ?_⟩
    have hbd := hbd_of _ (min_le_right _ _) hc hcl hx t ht
    have hφ0 : |φ 0 - hStar| < ε := by
      dsimp only [hStar]; rw [← fixedPeriodicSol_zero hAdm]
      exact (hcl 0 ⟨by norm_num, le_rfl⟩).trans_le (min_le_left _ _)
    have hpow := pow_le_one₀ (abs_nonneg (slopeM a₁ a₂)) hm_lt.le (n := Nat.floor (t / T))
    exact hbd.trans_lt (by nlinarith [abs_nonneg (φ 0 - hStar)])
  · have hpow_t : Tendsto (fun k : ℕ ↦ |slopeM a₁ a₂| ^ k * |φ 0 - hStar|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hm_lt).mul_const _
    have hfl_t : Tendsto (fun t : ℝ ↦ Nat.floor (t / T)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ) * T, fun _ ht ↦
        Nat.le_floor ((le_div_iff₀ hT_pos).mpr ht)⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hpow_t.comp hfl_t)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, hbd_of _ le_rfl hc hcl hx⟩)

/-- Under `FixedShapeAdmissible`, `-fixedPeriodicSol a₁ a₂ p₁ p₂` is also a slowly oscillating,
asymptotically stable `(p₁ + p₂)`-periodic solution generated by `φ ≡ -fixedHeight`. -/
theorem fixed_periodic_solution_symmetric {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    IsPeriodicDDESol (a₀ a₁ a₂ p₁ p₂) f₀ (p₁ + p₂) (-fixedPeriodicSol a₁ a₂ p₁ p₂) ∧
    IsSlowlyOscillating (-fixedPeriodicSol a₁ a₂ p₁ p₂) ∧
    IsAsymptoticallyStablePeriodicSol (a₀ a₁ a₂ p₁ p₂) f₀ (-fixedPeriodicSol a₁ a₂ p₁ p₂) ∧
    ∀ t ≥ 0, stepSol (a₀ a₁ a₂ p₁ p₂) f₀ (fun _ ↦ -fixedHeight a₁ a₂ p₁ p₂) t =
      (-fixedPeriodicSol a₁ a₂ p₁ p₂) t := by
  refine ⟨(fixed_periodic_solution_exists hAdm).neg f₀_neg,
    (fixed_periodic_solution_slowly_oscillating hAdm).neg,
    (fixed_periodic_solution_asymptotically_stable hAdm).neg f₀_neg, fun t ht ↦ ?_⟩
  let a := a₀ a₁ a₂ p₁ p₂; let hStar := fixedHeight a₁ a₂ p₁ p₂
  have hi : ∀ c u, 0 ≤ u → stepSol a f₀ (fun _ ↦ c) u =
      c + ∫ s in (0 : ℝ)..u, a s * f₀ (stepSol a f₀ (fun _ ↦ c) (s - 1)) := fun c u hu ↦ by
    have hs := stepSol_eq_integral (a := a) (f := f₀) (φ := fun _ ↦ c)
      (measurable_a₀ _ _ _ _) measurable_f₀ (abs_a₀_le _ _ _ _) abs_f₀_le_one
      continuousOn_const hu
    simpa [stepSol_of_le_zero _ _ _ le_rfl] using hs
  have heq := eqOn_of_integral (a := a) (f := f₀)
    (x := stepSol a f₀ (fun _ ↦ -hStar)) (y := -stepSol a f₀ (fun _ ↦ hStar))
    (fun s hs ↦ by simp only [Pi.neg_apply, stepSol_of_le_zero _ _ _ hs.2])
    (fun u hu ↦ by rw [stepSol_of_le_zero _ _ _ le_rfl]; exact hi (-hStar) u hu)
    (fun u hu ↦ by
      simp only [Pi.neg_apply, stepSol_of_le_zero _ _ _ le_rfl, f₀_neg, mul_neg,
        intervalIntegral.integral_neg]; linarith [hi hStar u hu])
  rw [heq t (by linarith), Pi.neg_apply, fixed_periodic_solution_generated_by_const hAdm t ht]
  rfl

/-- For `a₁ > 0`, the stability condition `|slopeM a₁ a₂| < 1` is equivalent to `0 < a₂ < a₁`. -/
theorem abs_slopeM_lt_one_iff {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) :
    |slopeM a₁ a₂| < 1 ↔ 0 < a₂ ∧ a₂ < a₁ := by
  rw [slopeM_apply, abs_lt]
  constructor
  · intro ⟨hlo, hhi⟩
    have h0 : 0 < a₂ / a₁ := by linarith
    have h1 : a₂ / a₁ < 1 := by linarith
    exact ⟨(div_pos_iff_of_pos_right ha₁).mp h0, (div_lt_one ha₁).mp h1⟩
  · intro ⟨ha₂, ha₂₁⟩
    have h0 : 0 < a₂ / a₁ := div_pos ha₂ ha₁
    have h1 : a₂ / a₁ < 1 := (div_lt_one ha₁).mpr ha₂₁
    exact ⟨by linarith, by linarith⟩

/-- For `0 < a₂ < a₁`, `fixedHeight a₁ a₂ p₁ p₂` is the unique fixed point of `returnMap`. -/
theorem returnMap_fixedPoint_iff {a₁ a₂ p₁ p₂ h : ℝ} (ha₁ : a₁ ≠ 0) (ha : a₁ ≠ a₂) :
    returnMap a₁ a₂ p₁ p₂ h = h ↔ h = fixedHeight a₁ a₂ p₁ p₂ := by
  constructor
  · intro hfix
    have hsub : (1 - slopeM a₁ a₂) * (h - fixedHeight a₁ a₂ p₁ p₂) = 0 := by
      have h0 := returnMap_sub_fixedHeight (p₁ := p₁) (p₂ := p₂) ha₁ ha h
      linarith
    have h1m : 1 - slopeM a₁ a₂ ≠ 0 := by
      have hid : 1 - slopeM a₁ a₂ = 2 * (a₁ - a₂) / a₁ := by
        rw [slopeM_apply]; field_simp; ring
      rw [hid]
      exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ha)) ha₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h1m)
  · intro heq
    rw [heq]
    exact returnMap_fixedHeight ha₁ ha

/-- Combined repaired Theorem 1 under `FixedShapeAdmissible`: `fixedPeriodicSol a₁ a₂ p₁ p₂`
is an asymptotically stable slowly oscillating `(p₁ + p₂)`-periodic solution generated by the
constant initial history `φ ≡ fixedHeight a₁ a₂ p₁ p₂`. -/
theorem theorem1_repaired {a₁ a₂ p₁ p₂ : ℝ} (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    IsPeriodicDDESol (a₀ a₁ a₂ p₁ p₂) f₀ (p₁ + p₂) (fixedPeriodicSol a₁ a₂ p₁ p₂) ∧
    IsSlowlyOscillating (fixedPeriodicSol a₁ a₂ p₁ p₂) ∧
    IsAsymptoticallyStablePeriodicSol (a₀ a₁ a₂ p₁ p₂) f₀ (fixedPeriodicSol a₁ a₂ p₁ p₂) ∧
    ∀ t ≥ 0, stepSol (a₀ a₁ a₂ p₁ p₂) f₀ (fun _ ↦ fixedHeight a₁ a₂ p₁ p₂) t =
      fixedPeriodicSol a₁ a₂ p₁ p₂ t :=
  ⟨fixed_periodic_solution_exists hAdm, fixed_periodic_solution_slowly_oscillating hAdm,
    fixed_periodic_solution_asymptotically_stable hAdm,
    fixed_periodic_solution_generated_by_const hAdm⟩

/-! ### 4. Literal Parameter Counterexample -/

private lemma counterexample_fixedHeight : fixedHeight 4 1 (5 / 2) (1 / 2) = 5 / 3 := by
  rw [fixedHeight_apply, shiftB_apply]; norm_num

/-- Existence witness showing the forward Cauchy problem at `(4, 1, 5 / 2, 1 / 2)` with constant
history `φ ≡ fixedHeight 4 1 (5 / 2) (1 / 2)` admits a forward DDE solution. -/
theorem literal_theorem1_counterexample_exists : ∃ x : ℝ → ℝ, IsForwardDDESol
    (a₀ 4 1 (5 / 2) (1 / 2)) f₀ (fun _ ↦ fixedHeight 4 1 (5 / 2) (1 / 2)) x :=
  ⟨_, isForwardDDESol_stepSol_a₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    continuousOn_const fun _ _ ↦ by rw [counterexample_fixedHeight]; norm_num⟩

/-- Counterexample to the literal parameter hypothesis without shape-ordering conditions: at
`(a₁, a₂, p₁, p₂) = (4, 1, 5 / 2, 1 / 2)`, `IsPositiveParams`, `0 < shiftB`, and `1 < 4` hold,
yet every forward solution from `φ ≡ fixedHeight 4 1 (5 / 2) (1 / 2)` satisfies
`x (5 / 2 + 1 / 2) = 5 / 6 ≠ x 0` and is not `(5 / 2 + 1 / 2)`-periodic. -/
theorem literal_theorem1_counterexample :
    IsPositiveParams 4 1 (5 / 2) (1 / 2) ∧ 0 < shiftB 4 1 (5 / 2) (1 / 2) ∧ (1 : ℝ) < 4 ∧
    ∀ x : ℝ → ℝ,
      IsForwardDDESol (a₀ 4 1 (5 / 2) (1 / 2)) f₀ (fun _ ↦ fixedHeight 4 1 (5 / 2) (1 / 2)) x →
      x (5 / 2 + 1 / 2) = 5 / 6 ∧ x (5 / 2 + 1 / 2) ≠ x 0 ∧
      ¬ Function.Periodic x (5 / 2 + 1 / 2) ∧
      ¬ ∃ y : ℝ → ℝ, IsPeriodicDDESol (a₀ 4 1 (5 / 2) (1 / 2)) f₀ (5 / 2 + 1 / 2) y ∧
          ∀ t ≥ 0, y t = x t := by
  have ht1 : firstZero 4 (5 / 3) = 5 / 12 := by rw [firstZero_apply]; norm_num
  have hstep := stepSol_eq_explicitPiece_on_Icc_of_pos (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2)
    (p₂ := 1 / 2) (h := 5 / 3) (by norm_num) (by norm_num) (by rw [ht1]; norm_num)
    (by rw [ht1]; norm_num) (by norm_num)
    (fun t ht ↦ by
      rcases le_or_gt t (5 / 2) with htp | hpt
      · rw [explicitPiece_of_mem_Icc_two (by norm_num) ⟨by rw [ht1]; linarith [ht.1], htp⟩]
        linarith [ht.1]
      · rw [explicitPiece_of_mem_Icc_three (by rw [ht1]; norm_num)
          ⟨hpt.le, by rw [ht1]; linarith [ht.2]⟩, valAtP1_apply]; linarith)
    continuousOn_const (fun _ _ ↦ by norm_num) rfl
  refine ⟨(isPositiveParams_iff _ _ _ _).mpr (by norm_num), by rw [shiftB_apply]; norm_num,
    by norm_num, fun x hx ↦ ?_⟩
  have heq := eqOn_of_isForwardDDESol (measurable_a₀ 4 1 (5 / 2) (1 / 2)) measurable_f₀
    (abs_a₀_le 4 1 (5 / 2) (1 / 2)) abs_f₀_le_one hx (isForwardDDESol_stepSol_a₀
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) continuousOn_const
      fun _ _ ↦ by rw [counterexample_fixedHeight]; norm_num)
  have hx3 : x (5 / 2 + 1 / 2) = 5 / 6 := by
    rw [heq (5 / 2 + 1 / 2) (by norm_num), counterexample_fixedHeight,
      hstep _ ⟨by norm_num, le_rfl⟩, explicitPiece_of_mem_Icc_three (by rw [ht1]; norm_num)
        (by rw [ht1]; constructor <;> norm_num), valAtP1_apply]; norm_num
  have hx0 : x 0 = 5 / 3 := by
    rw [((isForwardDDESol_iff _ _ _ _).mp hx).1 0 ⟨by norm_num, le_rfl⟩,
      counterexample_fixedHeight]
  have hne : x (5 / 2 + 1 / 2) ≠ x 0 := by rw [hx3, hx0]; norm_num
  refine ⟨hx3, hne, fun hper ↦ hne (by simpa using hper 0), fun ⟨z, hz, hzx⟩ ↦ ?_⟩
  have hzp := (isPeriodicDDESol_iff _ _ _ _).mp hz |>.2.1 0; rw [zero_add] at hzp
  exact hne (by rw [← hzx (5 / 2 + 1 / 2) (by norm_num), hzp, hzx 0 le_rfl])

end Papers.arxiv_2402_08197
