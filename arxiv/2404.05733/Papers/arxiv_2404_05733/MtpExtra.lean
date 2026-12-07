module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Banjac, Branko Malesevic, Milos
   Micovic, Bojana Mihailovic, Milica Savatovic, "The best possible constants approach for
   Wilker-Cusa-Huygens inequalities via stratification", arXiv:2404.05733 (v2),
   https://arxiv.org/abs/2404.05733v2, DOI: https://doi.org/10.2298/AADM240308012B. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries
public import PaperLib.Analysis.SpecialFunctions.TrigMaclaurinBounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.OfScalars

/-!
# MTP Positivity and Higher-Derivative Power Series for Statements 5 and 6

This module supplies the missing proofs for Statements 5 and 6 of Banjac, Malesevic, Micovic,
Mihailovic, and Savatovic (`arXiv:2404.05733v2`), proved entirely under standard Lean axioms:

1. **Part A (MTP Positivity)**: Mixed trigonometric-polynomial positivity certificates `f5_pos`
   and `f6_pos` on `(0, π / 2)` for the derivative numerators of the stratified ratio functions in
   Statements 5 and 6, proved via multiple-angle splitting and downward Maclaurin polynomial
   bounds from `PaperLib.Analysis.SpecialFunctions.TrigMaclaurinBounds`.
2. **Part B (Power Series, Regularity, Endpoints, and Nike Hypotheses)**: Definitions `phi5` and
   `phi6`, `ContDiffOn ℝ ⊤` regularity on `(0, π)`, endpoint limits at `0⁺` and `(π / 2)⁻`,
   convergent Bernoulli scalar power-series representations on `Metric.eball 0 (5 / 2)` via
   `PaperLib.Analysis.MonotoneRatio.BernoulliSeries` and `TauCeti.Analysis.Analytic.OfScalars`,
   backward sign-change negativity in `𝓝[>] 0`, positivity of the `5`-th (`phi5`) and `7`-th
   (`phi6`) iterated derivatives on `(0, π / 2)`, and positivity of lower-order derivatives at
   `π / 2` and in `𝓝[<] (π / 2)`.
-/

namespace Papers.arxiv_2404_05733

public section

open Filter Set
open scoped Nat Topology NNReal ENNReal Real

/-! ### Part A: MTP Positivity for Statements 5 and 6 -/

/-- Numerator of the derivative of the stratification ratio `g₅` on `(0, π / 2)`. -/
noncomputable def f5 (x : ℝ) : ℝ :=
  -2 * x ^ 3 * Real.cos x - 3 * x ^ 2 * Real.sin x -
    3 * x * Real.sin x ^ 2 * Real.cos x + 8 * Real.sin x ^ 3

/-- Definitional expansion of `f5`. -/
theorem f5_def :
    f5 = fun x : ℝ ↦
      -2 * x ^ 3 * Real.cos x - 3 * x ^ 2 * Real.sin x -
        3 * x * Real.sin x ^ 2 * Real.cos x + 8 * Real.sin x ^ 3 := by
  rfl

/-- Pointwise evaluation lemma for `f5`. -/
@[simp]
theorem f5_apply (x : ℝ) :
    f5 x =
      -2 * x ^ 3 * Real.cos x - 3 * x ^ 2 * Real.sin x -
        3 * x * Real.sin x ^ 2 * Real.cos x + 8 * Real.sin x ^ 3 := by
  rfl

/-- Numerator of the derivative of the stratification ratio `g₆` on `(0, π / 2)`. -/
noncomputable def f6 (x : ℝ) : ℝ :=
  -30 * x ^ 2 * Real.cos x - 150 * x * Real.sin x +
    2 * (x ^ 4 - 5 * x * Real.sin x - 30 * Real.cos x + 120) * Real.sin x ^ 2

/-- Definitional expansion of `f6`. -/
theorem f6_def :
    f6 = fun x : ℝ ↦
      -30 * x ^ 2 * Real.cos x - 150 * x * Real.sin x +
        2 * (x ^ 4 - 5 * x * Real.sin x - 30 * Real.cos x + 120) * Real.sin x ^ 2 := by
  rfl

/-- Pointwise evaluation lemma for `f6`. -/
@[simp]
theorem f6_apply (x : ℝ) :
    f6 x =
      -30 * x ^ 2 * Real.cos x - 150 * x * Real.sin x +
        2 * (x ^ 4 - 5 * x * Real.sin x - 30 * Real.cos x + 120) * Real.sin x ^ 2 := by
  rfl

private lemma sinMaclaurinPoly_five (t : ℝ) :
    Real.sinMaclaurinPoly 5 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  simp only [Real.sinMaclaurinPoly_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial]; ring

private lemma sinMaclaurinPoly_six (t : ℝ) :
    Real.sinMaclaurinPoly 6 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 := by
  conv_lhs =>
    rw [show (6 : ℕ) = 5 + 1 from rfl, Real.sinMaclaurinPoly_succ, sinMaclaurinPoly_five]
  norm_num [Nat.factorial]; ring

private lemma sinMaclaurinPoly_seven (t : ℝ) :
    Real.sinMaclaurinPoly 7 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 +
        t ^ 13 / 6227020800 := by
  conv_lhs =>
    rw [show (7 : ℕ) = 6 + 1 from rfl, Real.sinMaclaurinPoly_succ, sinMaclaurinPoly_six]
  norm_num [Nat.factorial]

private lemma cosMaclaurinPoly_five (t : ℝ) :
    Real.cosMaclaurinPoly 5 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  simp only [Real.cosMaclaurinPoly_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.factorial]; ring

private lemma cosMaclaurinPoly_six (t : ℝ) :
    Real.cosMaclaurinPoly 6 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
  conv_lhs =>
    rw [show (6 : ℕ) = 5 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_five]
  norm_num [Nat.factorial]; ring

private lemma cosMaclaurinPoly_seven (t : ℝ) :
    Real.cosMaclaurinPoly 7 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
        t ^ 12 / 479001600 := by
  conv_lhs =>
    rw [show (7 : ℕ) = 6 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_six]
  norm_num [Nat.factorial]

private lemma cosMaclaurinPoly_eight (t : ℝ) :
    Real.cosMaclaurinPoly 8 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
        t ^ 12 / 479001600 - t ^ 14 / 87178291200 := by
  conv_lhs =>
    rw [show (8 : ℕ) = 7 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_seven]
  norm_num [Nat.factorial]; ring

private lemma sq_lt_five_halves_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    x ^ 2 < 5 / 2 := by
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have hx' : x < 1.5708 := by linarith [hx.2]
  nlinarith [hx.1]

private lemma f5_split (x : ℝ) :
    f5 x =
      (3 / 4 * x * Real.cos (3 * x) + 6 * Real.sin x) +
        ((-2 * x ^ 3 - 3 / 4 * x) * Real.cos x - 3 * x ^ 2 * Real.sin x -
          2 * Real.sin (3 * x)) := by
  rw [f5_apply, Real.sin_three_mul, Real.cos_three_mul]
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  linear_combination (-3 * x * Real.cos x) * hsc

/-- Positivity of `f5` on `(0, π / 2)` via multiple-angle splitting and downward Maclaurin
polynomial bounds. -/
theorem f5_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < f5 x := by
  have hx0 : 0 < x := hx.1
  have hsq : x ^ 2 < 5 / 2 := sq_lt_five_halves_of_mem_Ioo hx
  have hsq3 : (3 * x) ^ 2 < 45 / 2 := by nlinarith
  have hc3 : Real.cosMaclaurinPoly 6 (3 * x) ≤ Real.cos (3 * x) :=
    Real.cosMaclaurin_le_cos (by decide) (by norm_num; linarith)
  have hs1_lo : Real.sinMaclaurinPoly 4 x ≤ Real.sin x :=
    Real.sinMaclaurin_le_sin (by decide) hx0.le (by norm_num; linarith)
  have hc1_hi : Real.cos x ≤ Real.cosMaclaurinPoly 5 x :=
    Real.cos_le_cosMaclaurin (by decide) (by norm_num; linarith)
  have hs1_hi : Real.sin x ≤ Real.sinMaclaurinPoly 3 x :=
    Real.sin_le_sinMaclaurin (by decide) hx0.le (by norm_num; linarith)
  have hs3_hi : Real.sin (3 * x) ≤ Real.sinMaclaurinPoly 7 (3 * x) :=
    Real.sin_le_sinMaclaurin (by decide) (by positivity) (by norm_num; linarith)
  have h1 : 3 / 4 * x * Real.cosMaclaurinPoly 6 (3 * x) ≤ 3 / 4 * x * Real.cos (3 * x) :=
    mul_le_mul_of_nonneg_left hc3 (by positivity)
  have h2 : (-2 * x ^ 3 - 3 / 4 * x) * Real.cosMaclaurinPoly 5 x ≤
      (-2 * x ^ 3 - 3 / 4 * x) * Real.cos x :=
    mul_le_mul_of_nonpos_left hc1_hi (by nlinarith)
  have h3 : (-3 * x ^ 2) * Real.sinMaclaurinPoly 3 x ≤ (-3 * x ^ 2) * Real.sin x :=
    mul_le_mul_of_nonpos_left hs1_hi (by nlinarith)
  have hlb :
      (3 / 4 * x * Real.cosMaclaurinPoly 6 (3 * x) + 6 * Real.sinMaclaurinPoly 4 x) +
        ((-2 * x ^ 3 - 3 / 4 * x) * Real.cosMaclaurinPoly 5 x -
          3 * x ^ 2 * Real.sinMaclaurinPoly 3 x - 2 * Real.sinMaclaurinPoly 7 (3 * x)) ≤
      f5 x := by
    rw [f5_split]; linarith
  have hpoly :
      (3 / 4 * x * Real.cosMaclaurinPoly 6 (3 * x) + 6 * Real.sinMaclaurinPoly 4 x) +
        ((-2 * x ^ 3 - 3 / 4 * x) * Real.cosMaclaurinPoly 5 x -
          3 * x ^ 2 * Real.sinMaclaurinPoly 3 x - 2 * Real.sinMaclaurinPoly 7 (3 * x)) =
      x ^ 9 * (47 / 2880 - 59929 / 17740800 * x ^ 2 - 6561 / 12812800 * x ^ 4) := by
    rw [cosMaclaurinPoly_six, Real.sinMaclaurinPoly_four, cosMaclaurinPoly_five,
      Real.sinMaclaurinPoly_three, sinMaclaurinPoly_seven]
    ring
  have hx4 : x ^ 4 < 25 / 4 := by nlinarith [sq_nonneg x]
  have hP_pos : 0 < x ^ 9 *
      (47 / 2880 - 59929 / 17740800 * x ^ 2 - 6561 / 12812800 * x ^ 4) :=
    mul_pos (pow_pos hx0 9) (by linarith)
  linarith

private lemma f6_split (x : ℝ) :
    f6 x =
      (15 * Real.cos (3 * x) + 5 / 2 * x * Real.sin (3 * x) + x ^ 4 + 120) +
        ((-30 * x ^ 2 - 15) * Real.cos x - 315 / 2 * x * Real.sin x -
          (x ^ 4 + 120) * Real.cos (2 * x)) := by
  rw [f6_apply, Real.sin_three_mul, Real.cos_three_mul, Real.cos_two_mul']
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  linear_combination (-60 * Real.cos x + x ^ 4 + 120) * hsc

/-- Positivity of `f6` on `(0, π / 2)` via multiple-angle splitting and downward Maclaurin
polynomial bounds. -/
theorem f6_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) : 0 < f6 x := by
  have hx0 : 0 < x := hx.1
  have hsq : x ^ 2 < 5 / 2 := sq_lt_five_halves_of_mem_Ioo hx
  have hsq2 : (2 * x) ^ 2 < 10 := by nlinarith
  have hsq3 : (3 * x) ^ 2 < 45 / 2 := by nlinarith
  have hc3_lo : Real.cosMaclaurinPoly 8 (3 * x) ≤ Real.cos (3 * x) :=
    Real.cosMaclaurin_le_cos (by decide) (by norm_num; linarith)
  have hs3_lo : Real.sinMaclaurinPoly 6 (3 * x) ≤ Real.sin (3 * x) :=
    Real.sinMaclaurin_le_sin (by decide) (by positivity) (by norm_num; linarith)
  have hc1_hi : Real.cos x ≤ Real.cosMaclaurinPoly 5 x :=
    Real.cos_le_cosMaclaurin (by decide) (by norm_num; linarith)
  have hs1_hi : Real.sin x ≤ Real.sinMaclaurinPoly 5 x :=
    Real.sin_le_sinMaclaurin (by decide) hx0.le (by norm_num; linarith)
  have hc2_hi : Real.cos (2 * x) ≤ Real.cosMaclaurinPoly 7 (2 * x) :=
    Real.cos_le_cosMaclaurin (by decide) (by norm_num; linarith)
  have h1 : 5 / 2 * x * Real.sinMaclaurinPoly 6 (3 * x) ≤ 5 / 2 * x * Real.sin (3 * x) :=
    mul_le_mul_of_nonneg_left hs3_lo (by positivity)
  have h2 : (-30 * x ^ 2 - 15) * Real.cosMaclaurinPoly 5 x ≤
      (-30 * x ^ 2 - 15) * Real.cos x :=
    mul_le_mul_of_nonpos_left hc1_hi (by nlinarith)
  have h3 : (-315 / 2 * x) * Real.sinMaclaurinPoly 5 x ≤ (-315 / 2 * x) * Real.sin x :=
    mul_le_mul_of_nonpos_left hs1_hi (by linarith)
  have h4 : (-(x ^ 4 + 120)) * Real.cosMaclaurinPoly 7 (2 * x) ≤
      (-(x ^ 4 + 120)) * Real.cos (2 * x) :=
    mul_le_mul_of_nonpos_left hc2_hi (by linarith [pow_nonneg hx0.le 4])
  have hlb :
      (15 * Real.cosMaclaurinPoly 8 (3 * x) +
          5 / 2 * x * Real.sinMaclaurinPoly 6 (3 * x) + x ^ 4 + 120) +
        ((-30 * x ^ 2 - 15) * Real.cosMaclaurinPoly 5 x -
          315 / 2 * x * Real.sinMaclaurinPoly 5 x -
          (x ^ 4 + 120) * Real.cosMaclaurinPoly 7 (2 * x)) ≤
      f6 x := by
    rw [f6_split]; linarith
  have hpoly :
      (15 * Real.cosMaclaurinPoly 8 (3 * x) +
          5 / 2 * x * Real.sinMaclaurinPoly 6 (3 * x) + x ^ 4 + 120) +
        ((-30 * x ^ 2 - 15) * Real.cosMaclaurinPoly 5 x -
          315 / 2 * x * Real.sinMaclaurinPoly 5 x -
          (x ^ 4 + 120) * Real.cosMaclaurinPoly 7 (2 * x)) =
      x ^ 10 * (3167 / 241920 - 8339 / 4561920 * x ^ 2 -
        15714653 / 29059430400 * x ^ 4 - 4 / 467775 * x ^ 6) := by
    rw [cosMaclaurinPoly_eight, sinMaclaurinPoly_six, cosMaclaurinPoly_five,
      sinMaclaurinPoly_five, cosMaclaurinPoly_seven]
    ring
  have hx4 : x ^ 4 < 25 / 4 := by nlinarith [sq_nonneg x]
  have hx6 : x ^ 6 < 125 / 8 := by nlinarith [sq_nonneg x]
  have hP_pos : 0 < x ^ 10 *
      (3167 / 241920 - 8339 / 4561920 * x ^ 2 -
        15714653 / 29059430400 * x ^ 4 - 4 / 467775 * x ^ 6) :=
    mul_pos (pow_pos hx0 10) (by linarith)
  linarith

/-! ### Part B: Definitions, Regularity, Endpoints, and Power Series for `φ₅` and `φ₆` -/

/-- Stratified function family for Statement 5:
`φ₅(p, x) = (x / sin x)^2 + x / tan x - 2 - p * x^4`. -/
noncomputable def phi5 (p x : ℝ) : ℝ :=
  (x / Real.sin x) ^ 2 + x / Real.tan x - 2 - p * x ^ 4

/-- Definitional expansion of `phi5`. -/
theorem phi5_def :
    phi5 = fun p x : ℝ ↦ (x / Real.sin x) ^ 2 + x / Real.tan x - 2 - p * x ^ 4 := by
  rfl

/-- Pointwise evaluation lemma for `phi5`. -/
@[simp]
theorem phi5_apply (p x : ℝ) :
    phi5 p x = (x / Real.sin x) ^ 2 + x / Real.tan x - 2 - p * x ^ 4 := by
  rfl

/-- Stratified function family for Statement 6:
`φ₆(p, x) = 3 * x / sin x + cos x - 4 - 1 / 10 * x^4 - p * x^6`. -/
noncomputable def phi6 (p x : ℝ) : ℝ :=
  3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4 - p * x ^ 6

/-- Definitional expansion of `phi6`. -/
theorem phi6_def :
    phi6 = fun p x : ℝ ↦ 3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4 - p * x ^ 6 := by
  rfl

/-- Pointwise evaluation lemma for `phi6`. -/
@[simp]
theorem phi6_apply (p x : ℝ) :
    phi6 p x = 3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4 - p * x ^ 6 := by
  rfl

private lemma phi5_eq_cos_div_sin (p x : ℝ) :
    phi5 p x = (x / Real.sin x) ^ 2 + x * Real.cos x / Real.sin x - 2 - p * x ^ 4 := by
  rw [phi5_apply, Real.tan_eq_sin_div_cos, div_div_eq_mul_div]

/-- `phi5 p` is `C^∞` on `(0, π)`. -/
theorem phi5_contDiffOn_Ioo_pi (p : ℝ) : ContDiffOn ℝ ⊤ (phi5 p) (Set.Ioo 0 π) := by
  have hEq : Set.EqOn (phi5 p)
      (fun x : ℝ ↦ (x / Real.sin x) ^ 2 + x * Real.cos x / Real.sin x - 2 - p * x ^ 4)
      (Set.Ioo 0 π) := fun x _ ↦ phi5_eq_cos_div_sin p x
  have hsin : ∀ x ∈ Set.Ioo 0 π, Real.sin x ≠ 0 := fun x hx ↦ (Real.sin_pos_of_mem_Ioo hx).ne'
  exact ((((contDiffOn_id.div Real.contDiff_sin.contDiffOn hsin).pow 2).add
      ((contDiffOn_id.mul Real.contDiff_cos.contDiffOn).div
        Real.contDiff_sin.contDiffOn hsin)).sub contDiffOn_const).sub
      (contDiffOn_const.mul (contDiffOn_id.pow 4)) |>.congr hEq

/-- `phi5 p` is `C^∞` on `(0, π / 2)`. -/
theorem phi5_contDiffOn (p : ℝ) : ContDiffOn ℝ ⊤ (phi5 p) (Set.Ioo 0 (π / 2)) :=
  (phi5_contDiffOn_Ioo_pi p).mono fun _ hx ↦ ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩

/-- `phi5 p` is continuous on `(0, π / 2)`. -/
theorem phi5_continuousOn (p : ℝ) : ContinuousOn (phi5 p) (Set.Ioo 0 (π / 2)) :=
  (phi5_contDiffOn p).continuousOn

/-- Every iterated derivative of `phi5 p` is differentiable on `(0, π / 2)`. -/
theorem phi5_differentiableOn_iteratedDeriv (p : ℝ) (k : ℕ) :
    DifferentiableOn ℝ (iteratedDeriv k (phi5 p)) (Set.Ioo 0 (π / 2)) :=
  ((phi5_contDiffOn p).differentiableOn_iteratedDerivWithin (m := k) (by simp)
    (uniqueDiffOn_Ioo 0 (π / 2))).congr fun _ hx ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

/-- `phi6 p` is `C^∞` on `(0, π)`. -/
theorem phi6_contDiffOn_Ioo_pi (p : ℝ) : ContDiffOn ℝ ⊤ (phi6 p) (Set.Ioo 0 π) := by
  have hsin : ∀ x ∈ Set.Ioo 0 π, Real.sin x ≠ 0 := fun x hx ↦ (Real.sin_pos_of_mem_Ioo hx).ne'
  have hEq : Set.EqOn (phi6 p)
      (fun x : ℝ ↦ 3 * x / Real.sin x + Real.cos x - 4 - 1 / 10 * x ^ 4 - p * x ^ 6)
      (Set.Ioo 0 π) := fun x _ ↦ phi6_apply p x
  exact ((((((contDiffOn_const.mul contDiffOn_id).div Real.contDiff_sin.contDiffOn hsin).add
    Real.contDiff_cos.contDiffOn).sub contDiffOn_const).sub
    (contDiffOn_const.mul (contDiffOn_id.pow 4))).sub
    (contDiffOn_const.mul (contDiffOn_id.pow 6))).congr hEq

/-- `phi6 p` is `C^∞` on `(0, π / 2)`. -/
theorem phi6_contDiffOn (p : ℝ) : ContDiffOn ℝ ⊤ (phi6 p) (Set.Ioo 0 (π / 2)) :=
  (phi6_contDiffOn_Ioo_pi p).mono fun _ hx ↦ ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩

/-- `phi6 p` is continuous on `(0, π / 2)`. -/
theorem phi6_continuousOn (p : ℝ) : ContinuousOn (phi6 p) (Set.Ioo 0 (π / 2)) :=
  (phi6_contDiffOn p).continuousOn

/-- Every iterated derivative of `phi6 p` is differentiable on `(0, π / 2)`. -/
theorem phi6_differentiableOn_iteratedDeriv (p : ℝ) (k : ℕ) :
    DifferentiableOn ℝ (iteratedDeriv k (phi6 p)) (Set.Ioo 0 (π / 2)) :=
  ((phi6_contDiffOn p).differentiableOn_iteratedDerivWithin (m := k) (by simp)
    (uniqueDiffOn_Ioo 0 (π / 2))).congr fun _ hx ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm

/-- Left-hand limit of `phi5 p` at `π / 2`. -/
theorem phi5_tendsto_nhdsLT_pi_div_two (p : ℝ) :
    Tendsto (phi5 p) (𝓝[<] (π / 2)) (𝓝 ((π / 2) ^ 2 - 2 - p * (π / 2) ^ 4)) := by
  have hmem : π / 2 ∈ Set.Ioo 0 π := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hcont : ContinuousAt (phi5 p) (π / 2) :=
    (phi5_contDiffOn_Ioo_pi p).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)
  have hval : phi5 p (π / 2) = (π / 2) ^ 2 - 2 - p * (π / 2) ^ 4 := by
    rw [phi5_eq_cos_div_sin, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Left-hand limit of `phi6 p` at `π / 2`. -/
theorem phi6_tendsto_nhdsLT_pi_div_two (p : ℝ) :
    Tendsto (phi6 p) (𝓝[<] (π / 2))
      (𝓝 (3 * π / 2 - 4 - 1 / 10 * (π / 2) ^ 4 - p * (π / 2) ^ 6)) := by
  have hmem : π / 2 ∈ Set.Ioo 0 π := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hcont : ContinuousAt (phi6 p) (π / 2) :=
    (phi6_contDiffOn_Ioo_pi p).continuousOn.continuousAt (isOpen_Ioo.mem_nhds hmem)
  have hval : phi6 p (π / 2) = 3 * π / 2 - 4 - 1 / 10 * (π / 2) ^ 4 - p * (π / 2) ^ 6 := by
    rw [phi6_apply, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-! #### Explicit Bernoulli numbers and power-series representations -/

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero,
    bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5, bernoulli_six_eq, h7] at h
  norm_num [Nat.choose] at h; linarith

private lemma five_halves_mem_Ioo_pi : (5 / 2 : ℝ) ∈ Set.Ioo 0 π :=
  ⟨by norm_num, by linarith [Real.pi_gt_three]⟩

private noncomputable def c5 (p : ℝ) (n : ℕ) : ℝ :=
  if n = 4 then 2 / 45 - p
  else if Even n ∧ 6 ≤ n then
    (2 : ℝ) ^ n * ((n : ℝ) - 2) * |(bernoulli n : ℝ)| / (n.factorial : ℝ)
  else 0

private lemma c5_lt_four (p : ℝ) {k : ℕ} (hk : k < 4) : c5 p k = 0 := by
  interval_cases k <;> simp [c5]

private lemma c5_four (p : ℝ) : c5 p 4 = 2 / 45 - p := by simp [c5]

private lemma c5_odd (p : ℝ) {n : ℕ} (hn : Odd n) : c5 p n = 0 := by
  simp only [c5]
  split_ifs with h1 h2
  · subst h1; exact absurd hn (by decide)
  · exact absurd h2.1 (Nat.not_even_iff_odd.mpr hn)
  · rfl

private lemma c5_two_mul_succ (p : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    c5 p (2 * (k + 1)) =
      (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ)) * |(bernoulli (2 * (k + 1)) : ℝ)| /
        ((2 * (k + 1)).factorial : ℝ) := by
  simp only [c5]
  split_ifs with h1 h2
  · omega
  · push_cast; ring
  · exact absurd ⟨⟨k + 1, by omega⟩, by omega⟩ h2

private lemma c5_nonneg_of_ne_four (p : ℝ) {n : ℕ} (hn : n ≠ 4) : 0 ≤ c5 p n := by
  simp only [c5]
  split_ifs with h1 h2
  · exact absurd h1 hn
  · have hm2 : 0 ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    positivity
  · exact le_rfl

private lemma summable_even_if {g : ℕ → ℝ} (hg : Summable g) :
    Summable (fun n : ℕ ↦ if Even n ∧ 2 ≤ n then g (n / 2 - 1) else 0) := by
  let f' : ℕ → ℝ := fun n ↦ if Even n ∧ 2 ≤ n then g (n / 2 - 1) else 0
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1)) := fun a b h ↦ by dsimp at h; omega
  have hsub : HasSum (f' ∘ fun k : ℕ ↦ 2 * (k + 1)) (∑' k : ℕ, g k) := by
    refine hg.hasSum.congr_fun fun k ↦ ?_
    have hcond : Even (2 * (k + 1)) ∧ 2 ≤ 2 * (k + 1) := ⟨⟨k + 1, by omega⟩, by omega⟩
    dsimp only [f', Function.comp_apply]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    congr 1; omega
  refine ((hinj.hasSum_iff fun n hn ↦ ?_).mp hsub).summable
  exact ite_eq_right_iff.mpr fun ⟨⟨m, hm⟩, h2⟩ ↦ absurd ⟨m - 1, by dsimp; omega⟩ hn

private lemma c5_radius_ge (p : ℝ) :
    ((5 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ (c5 p)).radius := by
  refine FormalMultilinearSeries.le_radius_of_summable _ ?_
  rw [← summable_nat_add_iff 6]
  have hdiv : Summable (fun k : ℕ ↦
      (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
        ((2 * (k + 1)).factorial : ℝ) * (5 / 2 : ℝ) ^ (2 * (k + 1))) :=
    (PaperLib.Real.hasSum_div_sin_sq_sub_one five_halves_mem_Ioo_pi).summable
  have hdom6 := (summable_nat_add_iff 6).mpr (summable_even_if hdiv)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hdom6
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
    abs_of_nonneg (c5_nonneg_of_ne_four p (by omega))]
  simp only [NNReal.coe_div, NNReal.coe_ofNat]
  rcases (n + 6).even_or_odd with ⟨m, hm⟩ | hodd
  · have hm3 : 3 ≤ m := by omega
    have hcond : Even (n + 6) ∧ 2 ≤ n + 6 := ⟨⟨m, hm⟩, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have hdiv2 : (n + 6) / 2 - 1 = m - 1 := by omega
    have h2m : 2 * (m - 1 + 1) = n + 6 := by omega
    rw [hdiv2, ← h2m, c5_two_mul_succ p (by omega)]
    have hm_le : (2 * ((m - 1 : ℕ) : ℝ)) ≤ 2 * ((m - 1 : ℕ) : ℝ) + 1 := by linarith
    gcongr
  · rw [c5_odd p hodd, zero_mul]
    split_ifs with h
    · exact absurd h.1 (Nat.not_even_iff_odd.mpr hodd)
    · exact le_rfl

private noncomputable def psi5 (p x : ℝ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (c5 p) x

private lemma phi5_eq_psi5_on {p x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    phi5 p x = psi5 p x := by
  have hxpi : x ∈ Set.Ioo 0 π := ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩
  have hsub :=
    (PaperLib.Real.hasSum_div_sin_sq_sub_one hxpi).sub
      ((PaperLib.Real.hasSum_inv_sub_cot hxpi).mul_right x)
  have hdiff_eq : (x / Real.sin x) ^ 2 - 1 - (1 / x - Real.cot x) * x =
      (x / Real.sin x) ^ 2 + x / Real.tan x - 2 := by
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hsin_ne : Real.sin x ≠ 0 := (Real.sin_pos_of_mem_Ioo hxpi).ne'
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
    field_simp [hx_ne, hsin_ne]; ring
  rw [hdiff_eq] at hsub
  have hsum_d : HasSum (fun k : ℕ ↦
      (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ)) * |(bernoulli (2 * (k + 1)) : ℝ)| /
        ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      ((x / Real.sin x) ^ 2 + x / Real.tan x - 2) := by
    refine hsub.congr_fun fun k ↦ ?_
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ x (2 * k + 1)]; ring
  have hsum_phi : HasSum (fun k : ℕ ↦ c5 p (2 * (k + 1)) * x ^ (2 * (k + 1))) (phi5 p x) := by
    have hpt := hsum_d.add (hasSum_ite_eq 1 (-p * x ^ 4))
    rw [show (x / Real.sin x) ^ 2 + x / Real.tan x - 2 + (-p * x ^ 4) = phi5 p x by
      rw [phi5_apply]; ring] at hpt
    refine hpt.congr_fun fun k ↦ ?_
    rcases lt_trichotomy k 1 with hk0 | rfl | hk2
    · have : k = 0 := by omega
      subst this; simp [c5_lt_four p (by decide : 2 < 4)]
    · simp only [↓reduceIte, c5_four, show 2 * (1 + 1) = 4 by rfl, bernoulli_four_eq]
      norm_num [Nat.factorial]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero, c5_two_mul_succ p hk2]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1)) := fun a b h ↦ by dsimp at h; omega
  have hfull : HasSum (fun n : ℕ ↦ c5 p n * x ^ n) (phi5 p x) := by
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp hsum_phi
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm0 : m = 0 := by by_contra hm; exact hn ⟨m - 1, by dsimp; omega⟩
      subst hm0; simp [c5_lt_four p (by decide : 0 < 4)]
    · rw [c5_odd p ⟨m, rfl⟩, zero_mul]
  rw [psi5, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
  simpa only [smul_eq_mul] using hfull.tsum_eq.symm

private noncomputable def c6 (p : ℝ) (n : ℕ) : ℝ :=
  if n = 6 then 1 / 210 - p
  else if Even n ∧ 8 ≤ n then
    (6 * ((2 : ℝ) ^ (n - 1) - 1) * |(bernoulli n : ℝ)| + (-1 : ℝ) ^ (n / 2)) / (n.factorial : ℝ)
  else 0

private lemma c6_lt_six (p : ℝ) {k : ℕ} (hk : k < 6) : c6 p k = 0 := by
  interval_cases k <;> simp [c6]

private lemma c6_six (p : ℝ) : c6 p 6 = 1 / 210 - p := by simp [c6]

private lemma c6_odd (p : ℝ) {n : ℕ} (hn : Odd n) : c6 p n = 0 := by
  simp only [c6]
  split_ifs with h1 h2
  · subst h1; exact absurd hn (by decide)
  · exact absurd h2.1 (Nat.not_even_iff_odd.mpr hn)
  · rfl

private lemma c6_two_mul (p : ℝ) {m : ℕ} (hm : 4 ≤ m) :
    c6 p (2 * m) =
      (6 * ((2 : ℝ) ^ (2 * m - 1) - 1) * |(bernoulli (2 * m) : ℝ)| + (-1 : ℝ) ^ m) /
        ((2 * m).factorial : ℝ) := by
  simp only [c6]
  split_ifs with h1 h2
  · omega
  · simp only [Nat.mul_div_right m two_pos]
  · exact absurd ⟨⟨m, by omega⟩, by omega⟩ h2

private lemma six_mul_pow_sub_one_mul_bernoulli_gt_one {m : ℕ} (hm : 4 ≤ m) :
    1 < 6 * ((2 : ℝ) ^ (2 * m - 1) - 1) * |(bernoulli (2 * m) : ℝ)| := by
  induction m, hm using Nat.le_induction with
  | base => rw [show 2 * 4 = 8 by rfl, bernoulli_eight_eq]; norm_num
  | succ k hk ih =>
    have hrat := (PaperLib.Real.abs_bernoulli_even_ratio_bounds (by omega : 1 ≤ k)).1
    have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| :=
      PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
    have h2k1_pos : 0 < (2 : ℝ) ^ (2 * k + 1) - 1 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h2km1_pos : 0 < (2 : ℝ) ^ (2 * k - 1) - 1 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hpi2 : π ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hfac_gt : 1 < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / π ^ 2 :=
      (one_lt_div (by positivity [Real.pi_pos])).mpr (by nlinarith)
    have hmul : ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 : ℝ) ^ (2 * k + 1) - 1) <
        ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 : ℝ) ^ (2 * k + 1) - 1) *
          ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / π ^ 2) := by
      simpa only [mul_one] using
        mul_lt_mul_of_pos_left hfac_gt (div_pos h2km1_pos h2k1_pos)
    have hstep1 :
        ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 : ℝ) ^ (2 * k + 1) - 1) <
          |(bernoulli (2 * k + 2) : ℝ)| / |(bernoulli (2 * k) : ℝ)| := hmul.trans hrat
    rw [div_lt_div_iff₀ h2k1_pos hBk_pos] at hstep1
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    linarith

private lemma c6_pos_two_mul (p : ℝ) {m : ℕ} (hm : 4 ≤ m) : 0 < c6 p (2 * m) := by
  rw [c6_two_mul p hm]
  have hgt := six_mul_pow_sub_one_mul_bernoulli_gt_one hm
  have hsign : (-1 : ℝ) ≤ (-1 : ℝ) ^ m := by
    rcases m.even_or_odd with he | ho
    · rw [he.neg_one_pow]; norm_num
    · rw [ho.neg_one_pow]
  have hnum : 0 < 6 * ((2 : ℝ) ^ (2 * m - 1) - 1) * |(bernoulli (2 * m) : ℝ)| + (-1 : ℝ) ^ m := by
    linarith
  positivity

private lemma c6_nonneg_of_ne_six (p : ℝ) {n : ℕ} (hn : n ≠ 6) : 0 ≤ c6 p n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases lt_or_ge m 4 with hm4 | hm4
    · have : 2 * m < 6 := by omega
      rw [c6_lt_six p this]
    · exact (c6_pos_two_mul p hm4).le
  · rw [c6_odd p ⟨m, rfl⟩]

private lemma c6_radius_ge (p : ℝ) :
    ((5 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ (c6 p)).radius := by
  refine FormalMultilinearSeries.le_radius_of_summable _ ?_
  rw [← summable_nat_add_iff 8]
  have hsin : Summable (fun k : ℕ ↦
      6 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
        ((2 * (k + 1)).factorial : ℝ) * (5 / 2 : ℝ) ^ (2 * (k + 1))) := by
    refine ((PaperLib.Real.hasSum_div_sin_sub_one
      five_halves_mem_Ioo_pi).summable.mul_left 3).congr fun k ↦ ?_
    ring
  have hdom8 := (summable_nat_add_iff 8).mpr
    ((summable_even_if hsin).add (Real.summable_pow_div_factorial (5 / 2)))
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hdom8
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
    abs_of_nonneg (c6_nonneg_of_ne_six p (by omega))]
  simp only [NNReal.coe_div, NNReal.coe_ofNat]
  rcases (n + 8).even_or_odd with ⟨m, hm⟩ | hodd
  · have hm4 : 4 ≤ m := by omega
    have hcond : Even (n + 8) ∧ 2 ≤ n + 8 := ⟨⟨m, hm⟩, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    have hdiv2 : (n + 8) / 2 - 1 = m - 1 := by omega
    have h2k1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    have h2m : 2 * (m - 1 + 1) = 2 * m := by omega
    have hn8 : n + 8 = 2 * m := by omega
    rw [hdiv2, h2k1, h2m, hn8, c6_two_mul p hm4]
    have hpow_le : (-1 : ℝ) ^ m ≤ 1 := by
      rcases m.even_or_odd with he | ho
      · rw [he.neg_one_pow]
      · rw [ho.neg_one_pow]; norm_num
    rw [add_div, add_mul]
    refine add_le_add le_rfl ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) hpow_le) (by positivity)
  · rw [c6_odd p hodd, zero_mul]
    split_ifs with h
    · exact absurd h.1 (Nat.not_even_iff_odd.mpr hodd)
    · positivity

private noncomputable def psi6 (p x : ℝ) : ℝ :=
  FormalMultilinearSeries.ofScalarsSum (E := ℝ) (c6 p) x

private lemma phi6_eq_psi6_on {p x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    phi6 p x = psi6 p x := by
  have hxpi : x ∈ Set.Ioo 0 π := ⟨hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩
  have h1 := (PaperLib.Real.hasSum_div_sin_sub_one hxpi).mul_left 3
  have h2 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos x)
  norm_num [Finset.sum_range_one] at h2
  have hadd := h1.add h2
  have hsum_d : HasSum (fun k : ℕ ↦
      (6 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| +
        (-1 : ℝ) ^ (k + 1)) / ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (3 * x / Real.sin x + Real.cos x - 4) := by
    rw [show 3 * (x / Real.sin x - 1) + (Real.cos x - 1) =
        3 * x / Real.sin x + Real.cos x - 4 by ring] at hadd
    refine hadd.congr_fun fun k ↦ ?_; ring
  have hsum_phi : HasSum (fun k : ℕ ↦ c6 p (2 * (k + 1)) * x ^ (2 * (k + 1))) (phi6 p x) := by
    have hpt := (hsum_d.add (hasSum_ite_eq 1 (-(1 / 10 : ℝ) * x ^ 4))).add
      (hasSum_ite_eq 2 (-p * x ^ 6))
    rw [show 3 * x / Real.sin x + Real.cos x - 4 + -(1 / 10 : ℝ) * x ^ 4 + (-p * x ^ 6) =
        phi6 p x by rw [phi6_apply]; ring] at hpt
    refine hpt.congr_fun fun k ↦ ?_
    rcases lt_trichotomy k 1 with hk0 | rfl | hk1
    · have : k = 0 := by omega
      subst this
      rw [show 2 * (0 + 1) = 2 by rfl, c6_lt_six p (by decide : 2 < 6)]
      norm_num [bernoulli_two, Nat.factorial]
    · rw [show 2 * (1 + 1) = 4 by rfl, c6_lt_six p (by decide : 4 < 6)]
      norm_num [bernoulli_four_eq, Nat.factorial]
    · rcases lt_trichotomy k 2 with hk_lt2 | rfl | hk3
      · omega
      · rw [show 2 * (2 + 1) = 6 by rfl, c6_six]
        norm_num [bernoulli_six_eq, Nat.factorial]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero, add_zero,
          c6_two_mul p (by omega), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * (k + 1)) := fun a b h ↦ by dsimp at h; omega
  have hfull : HasSum (fun n : ℕ ↦ c6 p n * x ^ n) (phi6 p x) := by
    refine (hinj.hasSum_iff fun n hn ↦ ?_).mp hsum_phi
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm0 : m = 0 := by by_contra hm; exact hn ⟨m - 1, by dsimp; omega⟩
      subst hm0; simp [c6_lt_six p (by decide : 0 < 6)]
    · rw [c6_odd p ⟨m, rfl⟩, zero_mul]
  rw [psi6, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
  simpa only [smul_eq_mul] using hfull.tsum_eq.symm

/-! #### General power-series Nike helpers and `0⁺` / `(0, π / 2)` theorems -/

private lemma eball_mem_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    ‖x‖ₑ < ((5 / 2 : ℝ≥0) : ℝ≥0∞) := by
  rw [eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hx.1]
  push_cast
  exact hx.2.trans (by linarith [Real.pi_lt_four])

private lemma tendsto_nhdsGT_zero_of_powerSeries {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hr : ((5 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius)
    (heq : Set.EqOn f (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) (Set.Ioo 0 (π / 2)))
    (hc0 : c 0 = 0) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    lt_of_lt_of_le (by positivity) hr
  have hfps := (FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall hrad
  have hcont : ContinuousAt (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) 0 :=
    hfps.hasFPowerSeriesAt.continuousAt
  have h0 : FormalMultilinearSeries.ofScalarsSum (E := ℝ) c 0 = 0 := by simp [hc0]
  have htend : Tendsto (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) (𝓝[>] 0) (𝓝 0) := by
    have ht := hcont.tendsto
    rw [h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with x hx
  exact (heq hx).symm

private lemma eventually_iteratedDeriv_neg_nhdsGT_of_powerSeries {f : ℝ → ℝ} {c : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m)
    (hr : ((5 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius)
    (heq : Set.EqOn f (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) (Set.Ioo 0 (π / 2)))
    (hzero : ∀ k < m - 1, c k = 0) (hneg : c (m - 1) < 0) :
    ∀ᶠ x in 𝓝[>] 0, ∀ k < m, iteratedDeriv k f x < 0 := by
  let ψ : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (E := ℝ) c
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    lt_of_lt_of_le (by positivity) hr
  have hfps : HasFPowerSeriesOnBall ψ (FormalMultilinearSeries.ofScalars ℝ c) 0 (5 / 2 : ℝ≥0) :=
    ((FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall hrad_pos).mono
      (by positivity) hr
  have hcd : ContDiffOn ℝ ⊤ ψ (Metric.eball (0 : ℝ) (5 / 2 : ℝ≥0)) :=
    hfps.analyticOnNhd.contDiffOn Metric.isOpen_eball.uniqueDiffOn
  have hid_zero : ∀ k < m - 1, iteratedDeriv k ψ 0 = 0 := fun k hk ↦ by
    rw [FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hrad_pos k,
      hzero k hk, mul_zero]
  have hid_top : iteratedDeriv (m - 1) ψ 0 < 0 := by
    rw [FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hrad_pos (m - 1)]
    exact mul_neg_of_pos_of_neg (by positivity) hneg
  have hcont : ∀ k : ℕ, ContinuousOn (iteratedDeriv k ψ) (Metric.eball (0 : ℝ) (5 / 2 : ℝ≥0)) :=
    fun k ↦ (hcd.continuousOn_iteratedDerivWithin (m := k) le_top
      Metric.isOpen_eball.uniqueDiffOn).congr fun y hy ↦
        (iteratedDerivWithin_of_isOpen Metric.isOpen_eball hy).symm
  have hdown : ∀ d ≤ m - 1, ∀ᶠ x in 𝓝[>] 0, iteratedDeriv (m - 1 - d) ψ x < 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      have hct0 : ContinuousAt (iteratedDeriv (m - 1) ψ) 0 :=
        (hcont (m - 1)).continuousAt
          (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self (by positivity)))
      simpa using (hct0.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt
        tendsto_const_nhds hid_top
    | succ d ih =>
      intro hd
      have ih' := ih (Nat.le_of_succ_le hd)
      have hk_eq : m - 1 - (d + 1) + 1 = m - 1 - d := by omega
      have h0 : iteratedDeriv (m - 1 - (d + 1)) ψ 0 = 0 := hid_zero _ (by omega)
      rw [(nhdsGT_basis (0 : ℝ)).eventually_iff] at ih' ⊢
      obtain ⟨δ, hδ, hδ_neg⟩ := ih'
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx ↦ ?_⟩
      have hx_eb : Set.Icc (0 : ℝ) x ⊆ Metric.eball (0 : ℝ) (5 / 2 : ℝ≥0) := fun y hy ↦ by
        rw [mem_eball_zero_iff, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
          Real.norm_eq_abs, abs_of_nonneg hy.1]
        have hx1 : x < 1 := hx.2.trans_le (min_le_right _ _)
        push_cast; linarith [hy.2]
      have hderiv_neg : ∀ y ∈ interior (Set.Icc 0 x),
          deriv (iteratedDeriv (m - 1 - (d + 1)) ψ) y < 0 := fun y hy ↦ by
        rw [interior_Icc] at hy
        rw [← iteratedDeriv_succ, hk_eq]
        exact hδ_neg ⟨hy.1, hy.2.trans (hx.2.trans_le (min_le_left _ _))⟩
      have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 x)
        ((hcont _).mono hx_eb) hderiv_neg
      simpa [h0] using hanti ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
  have hall_ψ : ∀ᶠ x in 𝓝[>] 0, ∀ k < m, iteratedDeriv k ψ x < 0 := by
    have hfin : ∀ k ∈ Finset.range m, ∀ᶠ x in 𝓝[>] 0, iteratedDeriv k ψ x < 0 := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      simpa [show m - 1 - (m - 1 - k) = k by omega] using hdown (m - 1 - k) (by omega)
    rw [← Finset.eventually_all] at hfin
    exact hfin.mono fun x hx k hk ↦ hx k (Finset.mem_range.mpr hk)
  filter_upwards [hall_ψ, Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with x hx_neg hx_Ioo k hk
  rw [Set.EqOn.iteratedDeriv_of_isOpen heq isOpen_Ioo k hx_Ioo]
  exact hx_neg k hk

private lemma iteratedDeriv_pos_of_powerSeries {f : ℝ → ℝ} {c : ℕ → ℝ}
    {m k₀ : ℕ} (hm_lt : m < k₀)
    (hr : ((5 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius)
    (heq : Set.EqOn f (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) (Set.Ioo 0 (π / 2)))
    (hc_nonneg : ∀ k : ℕ, m ≤ k → 0 ≤ c k) (hc_pos : 0 < c k₀)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    0 < iteratedDeriv m f x := by
  have hx0 : 0 < x := hx.1
  let ψ : ℝ → ℝ := FormalMultilinearSeries.ofScalarsSum (E := ℝ) c
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    lt_of_lt_of_le (by positivity) hr
  have hfps : HasFPowerSeriesOnBall ψ (FormalMultilinearSeries.ofScalars ℝ c) 0 (5 / 2 : ℝ≥0) :=
    ((FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall hrad_pos).mono
      (by positivity) hr
  have hid := hfps.iteratedDeriv_eq_tsum_descFactorial_mul_pow (eball_mem_of_Ioo hx) m
  rw [Set.EqOn.iteratedDeriv_of_isOpen heq isOpen_Ioo m hx, hid]
  have hsum : Summable (fun k : ℕ ↦ (k.descFactorial m : ℝ) * c k * x ^ (k - m)) := by
    have hlt_r : ‖x‖ < (2 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_pos hx0]
      exact hx.2.trans (by linarith [Real.pi_lt_four])
    have hr2 : ((2 : ℝ≥0) : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
      lt_of_lt_of_le (by rw [ENNReal.coe_lt_coe]; norm_num) hr
    have hnorm := (FormalMultilinearSeries.ofScalars ℝ c).summable_norm_mul_pow hr2
    simp_rw [FormalMultilinearSeries.ofScalars_norm] at hnorm
    have hq_lt : ‖x‖ / 2 < 1 := (div_lt_one (by norm_num)).mpr hlt_r
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ k : ℕ, ((k : ℝ) ^ m) * (‖x‖ / 2) ^ k ≤ C := by
      have ht := tendsto_pow_const_mul_const_pow_of_lt_one m
        (div_nonneg (norm_nonneg x) (by norm_num)) hq_lt
      obtain ⟨N, hN⟩ :=
        (ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
      let M := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
        fun k ↦ ((k : ℝ) ^ m) * (‖x‖ / 2) ^ k
      refine ⟨max 1 M, fun k ↦ ?_⟩
      rcases le_or_gt k N with hkN | hkN
      · exact le_trans (Finset.le_sup' (fun j : ℕ ↦ ((j : ℝ) ^ m) * (‖x‖ / 2) ^ j)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN))) (le_max_right _ _)
      · have hk1 := hN k hkN.le
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hk1
        exact hk1.le.trans (le_max_left _ _)
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦
        (C * (2 : ℝ) ^ m / (x ^ m)) * (‖c k‖ * (2 : ℝ) ^ k))
      (hnorm.mul_left (C * (2 : ℝ) ^ m / x ^ m)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
      abs_of_pos hx0]
    rcases lt_or_ge k m with hkm | hmk
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkm, Nat.cast_zero, zero_mul, zero_mul]
      have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
      have hxpow : 0 < x ^ m := pow_pos hx0 m
      positivity
    · have hdesc : (k.descFactorial m : ℝ) ≤ (k : ℝ) ^ m := by
        exact_mod_cast Nat.descFactorial_le_pow k m
      have hpow_eq : x ^ (k - m) = x ^ k / x ^ m := by
        rw [eq_div_iff (pow_ne_zero m hx0.ne'), ← pow_add, Nat.sub_add_cancel hmk]
      have hC_k : ((k : ℝ) ^ m) * (x / 2) ^ k ≤ C := by
        simpa [Real.norm_eq_abs, abs_of_pos hx0] using hC k
      have hpow2 : (2 : ℝ) ^ (k - m) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le k m)
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hmk]
      rw [hpow_eq, Real.norm_eq_abs]
      calc (k.descFactorial m : ℝ) * |c k| * (x ^ k / x ^ m)
          ≤ (k : ℝ) ^ m * |c k| * (x ^ k / x ^ m) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdesc (abs_nonneg _))
              (by positivity)
        _ = (k : ℝ) ^ m * (x / 2) ^ k * ((2 : ℝ) ^ m / x ^ m) *
              (|c k| * (2 : ℝ) ^ (k - m)) := by
            rw [div_pow, h2k]; field_simp [hx0.ne']
        _ ≤ (k : ℝ) ^ m * (x / 2) ^ k * ((2 : ℝ) ^ m / x ^ m) * (|c k| * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _))
              (by positivity)
        _ ≤ C * ((2 : ℝ) ^ m / x ^ m) * (|c k| * (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_k (by positivity))
              (by positivity)
        _ = (C * (2 : ℝ) ^ m / x ^ m) * (|c k| * (2 : ℝ) ^ k) := by ring
  refine hsum.tsum_pos (fun k ↦ ?_) k₀ ?_
  · rcases lt_or_ge k m with hkm | hmk
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkm]
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc_nonneg k hmk)) (pow_nonneg hx0.le _)
  · have hdesc_pos : 0 < (k₀.descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm_lt.le)
    exact mul_pos (mul_pos hdesc_pos hc_pos) (pow_pos hx0 _)

private lemma div_pow_tendsto_nhdsGT_zero {f : ℝ → ℝ} {c : ℕ → ℝ} {d : ℕ}
    (hr : ((5 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius)
    (heq : Set.EqOn f (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c) (Set.Ioo 0 (π / 2)))
    (hzero : ∀ k < d, c k = 0) :
    Tendsto (fun x : ℝ ↦ f x / x ^ d) (𝓝[>] 0) (𝓝 (c d)) := by
  let c' : ℕ → ℝ := fun k ↦ c (k + d)
  have hr2 : ((2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c').radius := by
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    have hrad2 : ((2 : ℝ≥0) : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
      lt_of_lt_of_le (by rw [ENNReal.coe_lt_coe]; norm_num) hr
    have hshift : Summable (fun k : ℕ ↦
        ‖FormalMultilinearSeries.ofScalars ℝ c (k + d)‖ * (2 : ℝ) ^ (k + d)) :=
      (summable_nat_add_iff d).mpr
        ((FormalMultilinearSeries.ofScalars ℝ c).summable_norm_mul_pow hrad2)
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (hshift.mul_right ((2 : ℝ) ^ d)⁻¹)
    rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.ofScalars_norm, pow_add]
    have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h2d]; exact le_rfl
  have hrad' : 0 < (FormalMultilinearSeries.ofScalars ℝ c').radius :=
    lt_of_lt_of_le (by positivity) hr2
  have hfps' := (FormalMultilinearSeries.ofScalars ℝ c').hasFPowerSeriesOnBall hrad'
  have hcont : ContinuousAt (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c') 0 :=
    hfps'.hasFPowerSeriesAt.continuousAt
  have h0 : FormalMultilinearSeries.ofScalarsSum (E := ℝ) c' 0 = c d := by simp [c']
  have htend :
      Tendsto (FormalMultilinearSeries.ofScalarsSum (E := ℝ) c') (𝓝[>] 0) (𝓝 (c d)) := by
    have ht := hcont.tendsto
    rw [h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with x hx
  have hrad_pos : 0 < (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    lt_of_lt_of_le (by positivity) hr
  have hfps := ((FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall hrad_pos).mono
    (by positivity) hr
  have hs := hfps.hasSum (mem_eball_zero_iff.mpr (eball_mem_of_Ioo hx))
  have hx_sum : HasSum (fun n : ℕ ↦ c n * x ^ n) (f x) := by
    rw [heq hx, FormalMultilinearSeries.ofScalarsSum]
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs
  have htail := (hasSum_nat_add_iff' d).mpr hx_sum
  have hsum_zero : (∑ i ∈ Finset.range d, c i * x ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hzero i (Finset.mem_range.mp hi), zero_mul]
  rw [hsum_zero, sub_zero] at htail
  have hx_ne : x ^ d ≠ 0 := pow_ne_zero d hx.1.ne'
  have hdiv_eq : HasSum (fun k : ℕ ↦ c' k * x ^ k) (f x / x ^ d) := by
    rw [div_eq_mul_inv]
    refine (htail.mul_right (x ^ d)⁻¹).congr_fun fun k ↦ ?_
    simp only [c', pow_add]; field_simp [hx_ne]
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
  simpa only [smul_eq_mul] using hdiv_eq.tsum_eq

/-- Right-hand limit of `phi5 p` at `0`: `phi5 p x → 0` as `x → 0⁺`. -/
theorem phi5_tendsto_nhdsGT_zero (p : ℝ) : Tendsto (phi5 p) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsGT_zero_of_powerSeries (c5_radius_ge p) (fun _ hx ↦ phi5_eq_psi5_on hx)
    (c5_lt_four p (by decide))

/-- Right-hand limit of `phi6 p` at `0`: `phi6 p x → 0` as `x → 0⁺`. -/
theorem phi6_tendsto_nhdsGT_zero (p : ℝ) : Tendsto (phi6 p) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsGT_zero_of_powerSeries (c6_radius_ge p) (fun _ hx ↦ phi6_eq_psi6_on hx)
    (c6_lt_six p (by decide))

/-- Right-hand limit of `phi5 p x / x ^ 4` at `0`: `phi5 p x / x ^ 4 → 2 / 45 - p` as `x → 0⁺`. -/
theorem phi5_div_pow_tendsto_nhdsGT_zero (p : ℝ) :
    Tendsto (fun x : ℝ ↦ phi5 p x / x ^ 4) (𝓝[>] 0) (𝓝 (2 / 45 - p)) := by
  simpa [c5_four] using div_pow_tendsto_nhdsGT_zero (c5_radius_ge p)
    (fun _ hx ↦ phi5_eq_psi5_on hx) (fun _ hk ↦ c5_lt_four p hk)

/-- Right-hand limit of `phi6 p x / x ^ 6` at `0`:
`phi6 p x / x ^ 6 → 1 / 210 - p` as `x → 0⁺`. -/
theorem phi6_div_pow_tendsto_nhdsGT_zero (p : ℝ) :
    Tendsto (fun x : ℝ ↦ phi6 p x / x ^ 6) (𝓝[>] 0) (𝓝 (1 / 210 - p)) := by
  simpa [c6_six] using div_pow_tendsto_nhdsGT_zero (c6_radius_ge p)
    (fun _ hx ↦ phi6_eq_psi6_on hx) (fun _ hk ↦ c6_lt_six p hk)

/-- Nike left-neighborhood hypothesis for `phi5 p`: when `2 / 45 < p`, all derivatives of order
`k < 5` are strictly negative in a right neighborhood of `0`. -/
theorem phi5_iteratedDeriv_neg_nhdsGT {p : ℝ} (hp : 2 / 45 < p) :
    ∀ᶠ x in 𝓝[>] 0, ∀ k < 5, iteratedDeriv k (phi5 p) x < 0 :=
  eventually_iteratedDeriv_neg_nhdsGT_of_powerSeries (by decide) (c5_radius_ge p)
    (fun _ hx ↦ phi5_eq_psi5_on hx) (fun _ hk ↦ c5_lt_four p hk) (by rw [c5_four]; linarith)

/-- Positivity of `iteratedDeriv 5 (phi5 p)` on `(0, π / 2)` for every `p : ℝ`. -/
theorem phi5_iteratedDeriv_five_pos (p : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    0 < iteratedDeriv 5 (phi5 p) x := by
  have hc6_pos : 0 < c5 p 6 := by
    rw [show (6 : ℕ) = 2 * (2 + 1) by rfl, c5_two_mul_succ p le_rfl, bernoulli_six_eq]
    norm_num [Nat.factorial]
  exact iteratedDeriv_pos_of_powerSeries (by decide) (c5_radius_ge p)
    (fun _ hy ↦ phi5_eq_psi5_on hy) (fun _ hk ↦ c5_nonneg_of_ne_four p (by omega)) hc6_pos hx

/-- Nike left-neighborhood hypothesis for `phi6 p`: when `1 / 210 < p`, all derivatives of order
`k < 7` are strictly negative in a right neighborhood of `0`. -/
theorem phi6_iteratedDeriv_neg_nhdsGT {p : ℝ} (hp : 1 / 210 < p) :
    ∀ᶠ x in 𝓝[>] 0, ∀ k < 7, iteratedDeriv k (phi6 p) x < 0 :=
  eventually_iteratedDeriv_neg_nhdsGT_of_powerSeries (by decide) (c6_radius_ge p)
    (fun _ hx ↦ phi6_eq_psi6_on hx) (fun _ hk ↦ c6_lt_six p hk) (by rw [c6_six]; linarith)

/-- Positivity of `iteratedDeriv 7 (phi6 p)` on `(0, π / 2)` for every `p : ℝ`. -/
theorem phi6_iteratedDeriv_seven_pos (p : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    0 < iteratedDeriv 7 (phi6 p) x :=
  iteratedDeriv_pos_of_powerSeries (by decide) (c6_radius_ge p)
    (fun _ hy ↦ phi6_eq_psi6_on hy) (fun _ hk ↦ c6_nonneg_of_ne_six p (by omega))
    (c6_pos_two_mul p (by decide : 4 ≤ 4)) hx

/-! #### Iterated derivatives at `π / 2` and left-neighborhood positivity -/

private noncomputable def secZero (h : ℝ) : ℝ := (Real.cos h)⁻¹

private noncomputable def tanZero (h : ℝ) : ℝ := Real.sin h / Real.cos h

private lemma cos_ne_zero_of_mem_ball_one {h : ℝ} (hh : h ∈ Metric.ball (0 : ℝ) 1) :
    Real.cos h ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
  have hpi : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

private lemma contDiffAt_secZero_zero : ContDiffAt ℝ ⊤ secZero 0 :=
  (Real.contDiff_cos.contDiffOn.inv fun _ hh ↦ cos_ne_zero_of_mem_ball_one hh).contDiffAt
    (Metric.ball_mem_nhds 0 zero_lt_one)

private lemma contDiffAt_tanZero_zero : ContDiffAt ℝ ⊤ tanZero 0 :=
  (Real.contDiff_sin.contDiffOn.div Real.contDiff_cos.contDiffOn
    fun _ hh ↦ cos_ne_zero_of_mem_ball_one hh).contDiffAt (Metric.ball_mem_nhds 0 zero_lt_one)

private lemma iteratedDeriv_cos_zero (k : ℕ) :
    iteratedDeriv k Real.cos 0 =
      if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.cos_zero, mul_one]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * (2 * j) = 4 * j by omega, Nat.mul_mod_right]; norm_num
    · rw [show 2 * (2 * j + 1) = 4 * j + 2 by omega, Nat.add_mod, Nat.mul_mod_right]
      norm_num [pow_add, pow_mul]
  · rw [Real.iteratedDeriv_odd_cos]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.sin_zero, mul_zero]
    rcases (by omega : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3) with h | h <;> simp [h]

private lemma iteratedDeriv_sin_zero (k : ℕ) :
    iteratedDeriv k Real.sin 0 =
      if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0 := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [Real.iteratedDeriv_even_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.sin_zero, mul_zero]
    rcases (by omega : (2 * m) % 4 = 0 ∨ (2 * m) % 4 = 2) with h | h <;> simp [h]
  · rw [Real.iteratedDeriv_odd_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Real.cos_zero, mul_one]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * (2 * j) + 1 = 4 * j + 1 by omega, Nat.add_mod, Nat.mul_mod_right]; norm_num
    · rw [show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega, Nat.add_mod, Nat.mul_mod_right]
      norm_num [pow_add, pow_mul]

private lemma iteratedDeriv_secZero_step {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i secZero 0 * iteratedDeriv (k - i) Real.cos 0) = 0 := by
  have heq_nhds : (fun h : ℝ ↦ secZero h * Real.cos h) =ᶠ[𝓝 0] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    simp [secZero, cos_ne_zero_of_mem_ball_one hh]
  have heq := heq_nhds.iteratedDeriv_eq k
  rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at heq
  exact (iteratedDeriv_fun_mul (contDiffAt_secZero_zero.of_le le_top)
    (Real.contDiff_cos.contDiffAt.of_le le_top)).symm.trans heq

private lemma iteratedDeriv_secZero_0 : iteratedDeriv 0 secZero 0 = 1 := by simp [secZero]

private lemma iteratedDeriv_secZero_1 : iteratedDeriv 1 secZero 0 = 0 := by
  have h := iteratedDeriv_secZero_step (k := 1) le_rfl
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero] at h
  rw [iteratedDeriv_one]; linarith

private lemma iteratedDeriv_secZero_2 : iteratedDeriv 2 secZero 0 = 1 := by
  have h := iteratedDeriv_secZero_step (k := 2) (by decide)
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_secZero_0] at h; linarith

private lemma iteratedDeriv_secZero_3 : iteratedDeriv 3 secZero 0 = 0 := by
  have h := iteratedDeriv_secZero_step (k := 3) (by decide)
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_secZero_1, Nat.choose] at h
  linarith

private lemma iteratedDeriv_secZero_4 : iteratedDeriv 4 secZero 0 = 5 := by
  have h := iteratedDeriv_secZero_step (k := 4) (by decide)
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_secZero_0,
    iteratedDeriv_secZero_2, Nat.choose] at h
  linarith

private lemma iteratedDeriv_secZero_5 : iteratedDeriv 5 secZero 0 = 0 := by
  have h := iteratedDeriv_secZero_step (k := 5) (by decide)
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_secZero_1,
    iteratedDeriv_secZero_3, Nat.choose] at h
  linarith

private lemma iteratedDeriv_secZero_6 : iteratedDeriv 6 secZero 0 = 61 := by
  have h := iteratedDeriv_secZero_step (k := 6) (by decide)
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_secZero_0,
    iteratedDeriv_secZero_2, iteratedDeriv_secZero_4, Nat.choose] at h
  linarith

private lemma iteratedDeriv_tanZero_step (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i tanZero 0 * iteratedDeriv (k - i) Real.cos 0) =
      iteratedDeriv k Real.sin 0 := by
  have heq_nhds : (fun h : ℝ ↦ tanZero h * Real.cos h) =ᶠ[𝓝 0] Real.sin := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    simp [tanZero, cos_ne_zero_of_mem_ball_one hh]
  exact (iteratedDeriv_fun_mul (contDiffAt_tanZero_zero.of_le le_top)
    (Real.contDiff_cos.contDiffAt.of_le le_top)).symm.trans (heq_nhds.iteratedDeriv_eq k)

private lemma iteratedDeriv_tanZero_0 : iteratedDeriv 0 tanZero 0 = 0 := by simp [tanZero]

private lemma iteratedDeriv_tanZero_1 : iteratedDeriv 1 tanZero 0 = 1 := by
  have h := iteratedDeriv_tanZero_step 1
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_sin_zero] at h
  rw [iteratedDeriv_one]; linarith

private lemma iteratedDeriv_tanZero_2 : iteratedDeriv 2 tanZero 0 = 0 := by
  have h := iteratedDeriv_tanZero_step 2
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_sin_zero,
    iteratedDeriv_tanZero_0] at h
  linarith

private lemma iteratedDeriv_tanZero_3 : iteratedDeriv 3 tanZero 0 = 2 := by
  have h := iteratedDeriv_tanZero_step 3
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_sin_zero,
    iteratedDeriv_tanZero_1, Nat.choose] at h
  linarith

private lemma iteratedDeriv_tanZero_4 : iteratedDeriv 4 tanZero 0 = 0 := by
  have h := iteratedDeriv_tanZero_step 4
  simp [Finset.sum_range_succ, iteratedDeriv_cos_zero, iteratedDeriv_sin_zero,
    iteratedDeriv_tanZero_0, iteratedDeriv_tanZero_2, Nat.choose] at h
  linarith

private lemma iteratedDeriv_lin_mul (f : ℝ → ℝ) (hf : ContDiffAt ℝ ⊤ f 0) (k : ℕ) :
    iteratedDeriv k (fun h : ℝ ↦ (π / 2 + h) * f h) 0 =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (if i = 0 then π / 2 else if i = 1 then 1 else 0) *
          iteratedDeriv (k - i) f 0 := by
  have hlin : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ π / 2 + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  refine (iteratedDeriv_fun_mul (hlin.of_le le_top) (hf.of_le le_top) (n := k)).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hid : iteratedDeriv i (fun h : ℝ ↦ π / 2 + h) 0 =
      if i = 0 then π / 2 else if i = 1 then 1 else 0 := by
    cases i with
    | zero => simp
    | succ j =>
      rw [iteratedDeriv_const_add (Nat.succ_pos j) (π / 2) (f := fun a : ℝ ↦ a),
        iteratedDeriv_fun_id_zero]
      rcases j with _ | j <;> simp
  rw [hid]

private lemma iteratedDeriv_lin_mul_succ (f : ℝ → ℝ) (hf : ContDiffAt ℝ ⊤ f 0) (n : ℕ) :
    iteratedDeriv (n + 1) (fun h : ℝ ↦ (π / 2 + h) * f h) 0 =
      (π / 2) * iteratedDeriv (n + 1) f 0 + ((n : ℝ) + 1) * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_lin_mul f hf (n + 1), Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ↓reduceIte, Nat.sub_zero]
  rw [Finset.sum_range_succ', add_comm]
  have hzero : ∀ i ∈ Finset.range n,
      ((n + 1).choose (i + 2) : ℝ) *
        (if i + 2 = 0 then π / 2 else if i + 2 = 1 then 1 else 0) *
        iteratedDeriv (n + 1 - (i + 2)) f 0 = 0 := by
    intro i _
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      mul_zero, zero_mul]
  rw [Finset.sum_eq_zero hzero, zero_add, Nat.choose_one_right]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    mul_one]

private lemma iteratedDeriv_shift_pow (m k : ℕ) :
    iteratedDeriv k (fun h : ℝ ↦ (π / 2 + h) ^ m) 0 =
      (m.descFactorial k : ℝ) * (π / 2) ^ (m - k) := by
  have h := congrFun (iteratedDeriv_comp_const_add k (fun x : ℝ ↦ x ^ m) (π / 2)) 0
  simpa [iteratedDeriv_pow] using h

private lemma phi5_shift_eq (p h : ℝ) :
    phi5 p (π / 2 + h) =
      ((π / 2 + h) * secZero h) * ((π / 2 + h) * secZero h) -
        (π / 2 + h) * tanZero h - 2 - p * (π / 2 + h) ^ 4 := by
  rw [phi5_eq_cos_div_sin,
    show Real.sin (π / 2 + h) = Real.cos h by rw [add_comm, Real.sin_add_pi_div_two],
    show Real.cos (π / 2 + h) = -Real.sin h by rw [add_comm, Real.cos_add_pi_div_two]]
  simp only [secZero, tanZero, div_eq_mul_inv]; ring

private lemma phi6_shift_eq (p h : ℝ) :
    phi6 p (π / 2 + h) =
      3 * ((π / 2 + h) * secZero h) - Real.sin h - 4 -
        1 / 10 * (π / 2 + h) ^ 4 - p * (π / 2 + h) ^ 6 := by
  rw [phi6_apply,
    show Real.sin (π / 2 + h) = Real.cos h by rw [add_comm, Real.sin_add_pi_div_two],
    show Real.cos (π / 2 + h) = -Real.sin h by rw [add_comm, Real.cos_add_pi_div_two]]
  simp only [secZero, div_eq_mul_inv]; ring

private lemma phi5_iteratedDeriv_at_pi_div_two_val (p : ℝ) (k : ℕ) (hk : k ≤ 4) :
    iteratedDeriv k (phi5 p) (π / 2) =
      match k with
      | 0 => (π / 2) ^ 2 - 2 - p * (π / 2) ^ 4
      | 1 => π / 2 - p * π ^ 3 / 2
      | 2 => π ^ 2 / 2 - 3 * p * π ^ 2
      | 3 => 5 * π - 12 * p * π
      | 4 => 4 * π ^ 2 + 16 - 24 * p
      | _ + 5 => 0 := by
  have hshift : iteratedDeriv k (phi5 p) (π / 2) =
      iteratedDeriv k (fun h : ℝ ↦ phi5 p (π / 2 + h)) 0 := by
    simpa using (congrFun (iteratedDeriv_comp_const_add k (phi5 p) (π / 2)) 0).symm
  rw [hshift, show (fun h : ℝ ↦ phi5 p (π / 2 + h)) = fun h : ℝ ↦
      ((π / 2 + h) * secZero h) * ((π / 2 + h) * secZero h) -
        (π / 2 + h) * tanZero h - 2 - p * (π / 2 + h) ^ 4 from funext (phi5_shift_eq p)]
  have hlin : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ π / 2 + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  have hu : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 :=
    hlin.mul contDiffAt_secZero_zero
  have hw : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ (π / 2 + h) * tanZero h) 0 :=
    hlin.mul contDiffAt_tanZero_zero
  have hp4 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ p * (π / 2 + h) ^ 4) 0 :=
    (contDiffAt_const (c := p)).mul (hlin.pow 4)
  have hsub1 := (hu.mul hu).sub hw
  have hsub2 := hsub1.sub (contDiffAt_const (c := (2 : ℝ)))
  rw [iteratedDeriv_fun_sub (hsub2.of_le le_top) (hp4.of_le le_top),
    iteratedDeriv_fun_sub (hsub1.of_le le_top) (contDiffAt_const (c := (2 : ℝ))),
    iteratedDeriv_fun_sub ((hu.mul hu).of_le le_top) (hw.of_le le_top),
    iteratedDeriv_fun_mul (hu.of_le le_top) (hu.of_le le_top),
    iteratedDeriv_const_mul_field, iteratedDeriv_shift_pow 4 k,
    iteratedDeriv_const (c := (2 : ℝ))]
  have hu_vals :
      iteratedDeriv 0 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = π / 2 ∧
      iteratedDeriv 1 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = 1 ∧
      iteratedDeriv 2 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = π / 2 ∧
      iteratedDeriv 3 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = 3 ∧
      iteratedDeriv 4 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = 5 * π / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_zero]; simp [secZero]
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 0,
        iteratedDeriv_secZero_1, iteratedDeriv_secZero_0]; ring
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 1,
        iteratedDeriv_secZero_2, iteratedDeriv_secZero_1]; ring
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 2,
        iteratedDeriv_secZero_3, iteratedDeriv_secZero_2]; ring
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 3,
        iteratedDeriv_secZero_4, iteratedDeriv_secZero_3]; ring
  have hw_vals :
      iteratedDeriv 0 (fun h : ℝ ↦ (π / 2 + h) * tanZero h) 0 = 0 ∧
      iteratedDeriv 1 (fun h : ℝ ↦ (π / 2 + h) * tanZero h) 0 = π / 2 ∧
      iteratedDeriv 2 (fun h : ℝ ↦ (π / 2 + h) * tanZero h) 0 = 2 ∧
      iteratedDeriv 3 (fun h : ℝ ↦ (π / 2 + h) * tanZero h) 0 = π ∧
      iteratedDeriv 4 (fun h : ℝ ↦ (π / 2 + h) * tanZero h) 0 = 8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_zero]; simp [tanZero]
    · rw [iteratedDeriv_lin_mul_succ tanZero contDiffAt_tanZero_zero 0,
        iteratedDeriv_tanZero_1, iteratedDeriv_tanZero_0]; ring
    · rw [iteratedDeriv_lin_mul_succ tanZero contDiffAt_tanZero_zero 1,
        iteratedDeriv_tanZero_2, iteratedDeriv_tanZero_1]; ring
    · rw [iteratedDeriv_lin_mul_succ tanZero contDiffAt_tanZero_zero 2,
        iteratedDeriv_tanZero_3, iteratedDeriv_tanZero_2]; ring
    · rw [iteratedDeriv_lin_mul_succ tanZero contDiffAt_tanZero_zero 3,
        iteratedDeriv_tanZero_4, iteratedDeriv_tanZero_3]; ring
  rcases k with _ | _ | _ | _ | _ | _
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
      Nat.choose_zero_right, Nat.descFactorial_zero, ↓reduceIte, hu_vals, hw_vals]
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only [Nat.reduceSub, Nat.choose, Nat.descFactorial]
    simp only [hu_vals, hw_vals, ite_false]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only [Nat.reduceSub, Nat.choose, Nat.descFactorial]
    simp only [hu_vals, hw_vals, ite_false]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only [Nat.reduceSub, Nat.choose, Nat.descFactorial]
    simp only [hu_vals, hw_vals, ite_false]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num only [Nat.reduceSub, Nat.choose, Nat.descFactorial]
    simp only [hu_vals, hw_vals, ite_false]; ring
  · omega

/-- Positivity of `iteratedDeriv k (phi5 p) (π / 2)` for `k < 5` when
`p < (4 * π ^ 2 - 32) / π ^ 4`. -/
theorem phi5_iteratedDeriv_pos_at_pi_div_two {p : ℝ}
    (hp : p < (4 * π ^ 2 - 32) / π ^ 4) :
    ∀ k < 5, 0 < iteratedDeriv k (phi5 p) (π / 2) := by
  have hpi0 : 0 < π := Real.pi_pos
  have hpi4 : π < 3.1416 := Real.pi_lt_d4
  let B5 : ℝ := (4 * π ^ 2 - 32) / π ^ 4
  intro k hk
  rw [phi5_iteratedDeriv_at_pi_div_two_val p k (by omega)]
  rcases k with _ | _ | _ | _ | _ | _
  · have hlt : p * (π / 2) ^ 4 < B5 * (π / 2) ^ 4 := mul_lt_mul_of_pos_right hp (by positivity)
    have hid : B5 * (π / 2) ^ 4 = (π / 2) ^ 2 - 2 := by dsimp [B5]; field_simp [hpi0.ne']; ring
    linarith
  · have hlt : p * π ^ 3 / 2 < B5 * π ^ 3 / 2 := by gcongr
    have hid : π / 2 - B5 * π ^ 3 / 2 = (32 - 3 * π ^ 2) / (2 * π) := by
      dsimp [B5]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (32 - 3 * π ^ 2) / (2 * π) :=
      div_pos (by nlinarith) (by positivity)
    linarith
  · have hlt : 3 * p * π ^ 2 < 3 * B5 * π ^ 2 := by gcongr
    have hid : π ^ 2 / 2 - 3 * B5 * π ^ 2 = (π ^ 4 - 24 * π ^ 2 + 192) / (2 * π ^ 2) := by
      dsimp [B5]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (π ^ 4 - 24 * π ^ 2 + 192) / (2 * π ^ 2) :=
      div_pos (by nlinarith [sq_nonneg (π ^ 2 - 12)]) (by positivity)
    linarith
  · have hlt : 12 * p * π < 12 * B5 * π := by gcongr
    have hid : 5 * π - 12 * B5 * π = (5 * π ^ 4 - 48 * π ^ 2 + 384) / π ^ 3 := by
      dsimp [B5]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (5 * π ^ 4 - 48 * π ^ 2 + 384) / π ^ 3 :=
      div_pos (by nlinarith [sq_nonneg (π ^ 2 - 24 / 5)]) (by positivity)
    linarith
  · have hlt : 24 * p < 24 * B5 := by linarith
    have hid : 4 * π ^ 2 + 16 - 24 * B5 =
        (4 * π ^ 6 + 16 * π ^ 4 - 96 * π ^ 2 + 768) / π ^ 4 := by
      dsimp [B5]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (4 * π ^ 6 + 16 * π ^ 4 - 96 * π ^ 2 + 768) / π ^ 4 := by
      rw [show 4 * π ^ 6 + 16 * π ^ 4 - 96 * π ^ 2 + 768 =
          4 * π ^ 6 + 16 * (π ^ 2 - 3) ^ 2 + 624 by ring]
      positivity
    linarith
  · omega

/-- Nike right-endpoint hypothesis for `phi5 p`: when `p < (4 * π ^ 2 - 32) / π ^ 4`, all
derivatives of order `k < 5` are strictly positive in a left neighborhood of `π / 2`. -/
theorem phi5_iteratedDeriv_pos_nhdsLT {p : ℝ}
    (hp : p < (4 * π ^ 2 - 32) / π ^ 4) :
    ∀ᶠ x in 𝓝[<] (π / 2), ∀ k < 5, 0 < iteratedDeriv k (phi5 p) x := by
  have hmem : π / 2 ∈ Set.Ioo 0 π := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hcont : ∀ k : ℕ, ContinuousAt (iteratedDeriv k (phi5 p)) (π / 2) := fun k ↦
    ((phi5_contDiffOn_Ioo_pi p).continuousOn_iteratedDerivWithin (m := k) le_top
      (uniqueDiffOn_Ioo 0 π) |>.congr fun x hx ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm).continuousAt (isOpen_Ioo.mem_nhds hmem)
  have hpos := phi5_iteratedDeriv_pos_at_pi_div_two hp
  have hev : ∀ k ∈ Finset.range 5, ∀ᶠ x in 𝓝[<] (π / 2), 0 < iteratedDeriv k (phi5 p) x :=
    fun k hk ↦ tendsto_const_nhds.eventually_lt
      ((hcont k).tendsto.mono_left nhdsWithin_le_nhds) (hpos k (Finset.mem_range.mp hk))
  rw [← Finset.eventually_all] at hev
  exact hev.mono fun x hx k hk ↦ hx k (Finset.mem_range.mpr hk)

private lemma phi6_iteratedDeriv_at_pi_div_two_val (p : ℝ) (k : ℕ) (hk : k ≤ 6) :
    iteratedDeriv k (phi6 p) (π / 2) =
      match k with
      | 0 => 3 * π / 2 - 4 - 1 / 10 * (π / 2) ^ 4 - p * (π / 2) ^ 6
      | 1 => 2 - π ^ 3 / 20 - 3 * p * π ^ 5 / 16
      | 2 => 3 * π / 2 - 3 * π ^ 2 / 10 - 15 * p * π ^ 4 / 8
      | 3 => 10 - 6 * π / 5 - 15 * p * π ^ 3
      | 4 => 15 * π / 2 - 12 / 5 - 90 * p * π ^ 2
      | 5 => 74 - 360 * p * π
      | 6 => 183 * π / 2 - 720 * p
      | _ + 7 => 0 := by
  have hshift : iteratedDeriv k (phi6 p) (π / 2) =
      iteratedDeriv k (fun h : ℝ ↦ phi6 p (π / 2 + h)) 0 := by
    simpa using (congrFun (iteratedDeriv_comp_const_add k (phi6 p) (π / 2)) 0).symm
  rw [hshift, show (fun h : ℝ ↦ phi6 p (π / 2 + h)) = fun h : ℝ ↦
      3 * ((π / 2 + h) * secZero h) - Real.sin h - 4 -
        1 / 10 * (π / 2 + h) ^ 4 - p * (π / 2 + h) ^ 6 from funext (phi6_shift_eq p)]
  have hlin : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ π / 2 + h) 0 :=
    (contDiff_const.add contDiff_id).contDiffAt
  have h3u := (contDiffAt_const (c := (3 : ℝ))).mul (hlin.mul contDiffAt_secZero_zero)
  have hsub1 := h3u.sub Real.contDiff_sin.contDiffAt
  have hsub2 := hsub1.sub (contDiffAt_const (c := (4 : ℝ)))
  have hq4 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ (1 / 10 : ℝ) * (π / 2 + h) ^ 4) 0 :=
    (contDiffAt_const (c := (1 / 10 : ℝ))).mul (hlin.pow 4)
  have hsub3 := hsub2.sub hq4
  have hp6 : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ p * (π / 2 + h) ^ 6) 0 :=
    (contDiffAt_const (c := p)).mul (hlin.pow 6)
  rw [iteratedDeriv_fun_sub (hsub3.of_le le_top) (hp6.of_le le_top),
    iteratedDeriv_fun_sub (hsub2.of_le le_top) (hq4.of_le le_top),
    iteratedDeriv_fun_sub (hsub1.of_le le_top) (contDiffAt_const (c := (4 : ℝ))),
    iteratedDeriv_fun_sub (h3u.of_le le_top) (Real.contDiff_sin.contDiffAt.of_le le_top),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_shift_pow 4 k,
    iteratedDeriv_shift_pow 6 k, iteratedDeriv_const (c := (4 : ℝ)),
    iteratedDeriv_sin_zero k]
  have hu_vals :
      iteratedDeriv 0 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = π / 2 ∧
      iteratedDeriv 1 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = 1 ∧
      iteratedDeriv 2 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = π / 2 ∧
      iteratedDeriv 3 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = 3 ∧
      iteratedDeriv 4 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = 5 * π / 2 ∧
      iteratedDeriv 5 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = 25 ∧
      iteratedDeriv 6 (fun h : ℝ ↦ (π / 2 + h) * secZero h) 0 = 61 * π / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [iteratedDeriv_zero]; simp [secZero]
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 0,
        iteratedDeriv_secZero_1, iteratedDeriv_secZero_0]; ring
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 1,
        iteratedDeriv_secZero_2, iteratedDeriv_secZero_1]; ring
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 2,
        iteratedDeriv_secZero_3, iteratedDeriv_secZero_2]; ring
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 3,
        iteratedDeriv_secZero_4, iteratedDeriv_secZero_3]; ring
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 4,
        iteratedDeriv_secZero_5, iteratedDeriv_secZero_4]; ring
    · rw [iteratedDeriv_lin_mul_succ secZero contDiffAt_secZero_zero 5,
        iteratedDeriv_secZero_6, iteratedDeriv_secZero_5]; ring
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · norm_num only [Nat.reduceSub, Nat.descFactorial, Nat.reduceMod]
    simp only [hu_vals, ite_true, ite_false]; ring
  · norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.descFactorial, Nat.reduceMod]
    simp only [hu_vals, ite_true, ite_false]; ring
  · norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.descFactorial, Nat.reduceMod]
    simp only [hu_vals, ite_false]; ring
  · norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.descFactorial, Nat.reduceMod]
    simp only [hu_vals, ite_true, ite_false]; ring
  · norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.descFactorial, Nat.reduceMod]
    simp only [hu_vals, ite_false]; ring
  · norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.descFactorial, Nat.reduceMod]
    simp only [hu_vals, ite_true, ite_false]; ring
  · norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.descFactorial, Nat.reduceMod]
    simp only [hu_vals, ite_false]; ring
  · omega

/-- Positivity of `iteratedDeriv k (phi6 p) (π / 2)` for `k < 7` when
`p < (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6)`. -/
theorem phi6_iteratedDeriv_pos_at_pi_div_two {p : ℝ}
    (hp : p < (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6)) :
    ∀ k < 7, 0 < iteratedDeriv k (phi6 p) (π / 2) := by
  have hpi0 : 0 < π := Real.pi_pos
  have hpi_lo : 3.1415 < π := Real.pi_gt_d4
  have hpi_hi : π < 3.1416 := Real.pi_lt_d4
  have hpi3_lo : (3.1415 : ℝ) ^ 3 < π ^ 3 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi4_lo : (3.1415 : ℝ) ^ 4 < π ^ 4 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi5_lo : (3.1415 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  have hpi7_lo : (3.1415 : ℝ) ^ 7 < π ^ 7 := pow_lt_pow_left₀ hpi_lo (by positivity) (by decide)
  norm_num at hpi3_lo hpi4_lo hpi5_lo hpi7_lo
  let B6 : ℝ := (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6)
  intro k hk
  rw [phi6_iteratedDeriv_at_pi_div_two_val p k (by omega)]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _
  · have hlt : p * (π / 2) ^ 6 < B6 * (π / 2) ^ 6 := mul_lt_mul_of_pos_right hp (by positivity)
    have hid : B6 * (π / 2) ^ 6 = 3 * π / 2 - 4 - 1 / 10 * (π / 2) ^ 4 := by
      dsimp [B6]; field_simp [hpi0.ne']; ring
    linarith
  · have hlt : 3 * p * π ^ 5 / 16 < 3 * B6 * π ^ 5 / 16 := by gcongr
    have hid : 2 - π ^ 3 / 20 - 3 * B6 * π ^ 5 / 16 = (π ^ 4 - 640 * π + 1920) / (40 * π) := by
      dsimp [B6]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (π ^ 4 - 640 * π + 1920) / (40 * π) :=
      div_pos (by linarith) (by positivity)
    linarith
  · have hlt : 15 * p * π ^ 4 / 8 < 15 * B6 * π ^ 4 / 8 := by gcongr
    have hid : 3 * π / 2 - 3 * π ^ 2 / 10 - 15 * B6 * π ^ 4 / 8 =
        (30 * π ^ 3 + 9 * π ^ 4 - 3600 * π + 9600) / (20 * π ^ 2) := by
      dsimp [B6]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (30 * π ^ 3 + 9 * π ^ 4 - 3600 * π + 9600) / (20 * π ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith
  · have hlt : 15 * p * π ^ 3 < 15 * B6 * π ^ 3 := by gcongr
    have hid : 10 - 6 * π / 5 - 15 * B6 * π ^ 3 =
        (50 * π ^ 3 + 24 * π ^ 4 - 7200 * π + 19200) / (5 * π ^ 3) := by
      dsimp [B6]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (50 * π ^ 3 + 24 * π ^ 4 - 7200 * π + 19200) / (5 * π ^ 3) :=
      div_pos (by linarith) (by positivity)
    linarith
  · have hlt : 90 * p * π ^ 2 < 90 * B6 * π ^ 2 := by gcongr
    have hid : 15 * π / 2 - 12 / 5 - 90 * B6 * π ^ 2 =
        (75 * π ^ 5 + 336 * π ^ 4 - 86400 * π + 230400) / (10 * π ^ 4) := by
      dsimp [B6]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (75 * π ^ 5 + 336 * π ^ 4 - 86400 * π + 230400) / (10 * π ^ 4) :=
      div_pos (by linarith) (by positivity)
    linarith
  · have hlt : 360 * p * π < 360 * B6 * π := by gcongr
    have hid : 74 - 360 * B6 * π =
        (74 * π ^ 5 + 144 * π ^ 4 - 34560 * π + 92160) / π ^ 5 := by
      dsimp [B6]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (74 * π ^ 5 + 144 * π ^ 4 - 34560 * π + 92160) / π ^ 5 :=
      div_pos (by linarith) (by positivity)
    linarith
  · have hlt : 720 * p < 720 * B6 := by linarith
    have hid : 183 * π / 2 - 720 * B6 =
        (183 * π ^ 7 + 576 * π ^ 4 - 138240 * π + 368640) / (2 * π ^ 6) := by
      dsimp [B6]; field_simp [hpi0.ne']; ring
    have hpos : 0 < (183 * π ^ 7 + 576 * π ^ 4 - 138240 * π + 368640) / (2 * π ^ 6) :=
      div_pos (by linarith) (by positivity)
    linarith
  · omega

/-- Nike right-endpoint hypothesis for `phi6 p`: when
`p < (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6)`, all derivatives of order `k < 7` are strictly
positive in a left neighborhood of `π / 2`. -/
theorem phi6_iteratedDeriv_pos_nhdsLT {p : ℝ}
    (hp : p < (480 * π - 2 * π ^ 4 - 1280) / (5 * π ^ 6)) :
    ∀ᶠ x in 𝓝[<] (π / 2), ∀ k < 7, 0 < iteratedDeriv k (phi6 p) x := by
  have hmem : π / 2 ∈ Set.Ioo 0 π := ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hcont : ∀ k : ℕ, ContinuousAt (iteratedDeriv k (phi6 p)) (π / 2) := fun k ↦
    ((phi6_contDiffOn_Ioo_pi p).continuousOn_iteratedDerivWithin (m := k) le_top
      (uniqueDiffOn_Ioo 0 π) |>.congr fun x hx ↦
      (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm).continuousAt (isOpen_Ioo.mem_nhds hmem)
  have hpos := phi6_iteratedDeriv_pos_at_pi_div_two hp
  have hev : ∀ k ∈ Finset.range 7, ∀ᶠ x in 𝓝[<] (π / 2), 0 < iteratedDeriv k (phi6 p) x :=
    fun k hk ↦ tendsto_const_nhds.eventually_lt
      ((hcont k).tendsto.mono_left nhdsWithin_le_nhds) (hpos k (Finset.mem_range.mp hk))
  rw [← Finset.eventually_all] at hev
  exact hev.mono fun x hx k hk ↦ hx k (Finset.mem_range.mpr hk)

end

end Papers.arxiv_2404_05733
