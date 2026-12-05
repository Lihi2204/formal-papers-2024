/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05033.CitedAnalysis
public import Papers.arxiv_2406_05033.Setup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# One-Dimensional Calculus and Global Convergence (`thm:1d-convergence`)

Formalizes the 1D classification loss calculus properties (`C^3`, strict convexity when a nonzero
feature exists, `L''(w) ≤ L''(0)`, monotonicity/antitonicity of `L''` on `(-∞, 0]` and `[0, ∞)`)
and the global convergence theorem in 1D for step sizes `0 < η ≤ 1 / L''(w*)` (including the
linear-rate entry threshold `τ̄` with denominator `|L'(0)|`).

## Main declarations

* `Papers.arxiv_2406_05033.oneDimConvergenceThreshold`: the iteration threshold
  `1 + max 0 ⌈(-w₀ * signum wstar) * L''(wstar) / |L'(0)|⌉` (`1d-case.tex:25`).
* `Papers.arxiv_2406_05033.classificationLoss1D_convex_minimizer`: existence, uniqueness, and
  positivity of `L''(w*)` whenever a 1D binary classification problem attains a finite global
  minimizer `w*` and has `0 < n` with at least one nonzero feature (`∃ i, x i ≠ 0`).
* `Papers.arxiv_2406_05033.one_dim_convergence`: global convergence of 1D GD for
  `0 < η ≤ 1 / L''(w*)` and linear contraction after `oneDimConvergenceThreshold` when
  `η = 1 / L''(w*)`.

## Source correspondence

Read against `sections/1d-case.tex` (`arXiv:2406.05033v3`) and
`sections/appendix/app-1d-proofs.tex`:
* `\label{thm:1d-convergence}` (`1d-case.tex:16–28`, `app-1d-proofs.tex:18–105`):
  `oneDimConvergenceThreshold`, `one_dim_convergence`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2406_05033

/-! ### 1. Calculus and Convexity Infrastructure for 1D Classification Losses -/

section OneDimCalculus

/-- `classificationLoss1D ℓ x y` is `C^3` when `ℓ` satisfies `IndividualLossAssumption`. -/
theorem classificationLoss1D_contDiff {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) : ContDiff ℝ 3 (classificationLoss1D ℓ x y) := by
  have hterm : ∀ i : Fin n, ContDiff ℝ 3 (fun w : ℝ ↦ ℓ (-y i * (w * x i))) := fun i ↦
    hℓ.contDiff.comp (contDiff_const.mul (contDiff_id.mul contDiff_const))
  have heq : classificationLoss1D ℓ x y =
      fun w : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * (w * x i)) :=
    funext (classificationLoss1D_apply ℓ x y)
  rw [heq]
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ hterm i)

theorem classificationLoss1D_hasDerivAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (w : ℝ) :
    HasDerivAt (classificationLoss1D ℓ x y)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, deriv ℓ (-y i * (w * x i)) * (-y i * x i)) w := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ ℓ (-y i * (t * x i))) (deriv ℓ (-y i * (w * x i)) * (-y i * x i))
        w := fun i ↦ by
    have hin : HasDerivAt (fun t : ℝ ↦ -y i * (t * x i)) (-y i * (1 * x i)) w :=
      ((hasDerivAt_id w).mul_const (x i)).const_mul (-y i)
    have hcomp : HasDerivAt (fun t : ℝ ↦ ℓ (-y i * (t * x i)))
        (deriv ℓ (-y i * (w * x i)) * (-y i * (1 * x i))) w :=
      (hℓ.hasDerivAt (-y i * (w * x i))).comp w hin
    simpa [mul_one] using hcomp
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, ℓ (-y i * (t * x i)))
      (∑ i : Fin n, deriv ℓ (-y i * (w * x i)) * (-y i * x i)) w :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  change HasDerivAt (fun t : ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (-y i * (t * x i))) _ w
  exact hsum.const_mul (n : ℝ)⁻¹

theorem classificationLoss1D_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (w : ℝ) :
    deriv (classificationLoss1D ℓ x y) w =
      (n : ℝ)⁻¹ * ∑ i : Fin n, deriv ℓ (-y i * (w * x i)) * (-y i * x i) :=
  (classificationLoss1D_hasDerivAt hℓ x y w).deriv

theorem classificationLoss1D_hasDerivAt_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (w : ℝ) :
    HasDerivAt (deriv (classificationLoss1D ℓ x y))
      ((n : ℝ)⁻¹ * ∑ i : Fin n, deriv (deriv ℓ) (-y i * (w * x i)) * (-y i * x i) ^ 2) w := by
  have hfun : deriv (classificationLoss1D ℓ x y) = fun t : ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, deriv ℓ (-y i * (t * x i)) * (-y i * x i) :=
    funext (classificationLoss1D_deriv hℓ x y)
  rw [hfun]
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ ↦ deriv ℓ (-y i * (t * x i)) * (-y i * x i))
        (deriv (deriv ℓ) (-y i * (w * x i)) * (-y i * x i) ^ 2) w := fun i ↦ by
    have hin : HasDerivAt (fun t : ℝ ↦ -y i * (t * x i)) (-y i * (1 * x i)) w :=
      ((hasDerivAt_id w).mul_const (x i)).const_mul (-y i)
    have hcomp := (hℓ.hasDerivAt_deriv (-y i * (w * x i))).comp w hin
    have hmul := hcomp.mul_const (-y i * x i)
    have hmul' : HasDerivAt (fun t : ℝ ↦ deriv ℓ (-y i * (t * x i)) * (-y i * x i))
        (deriv (deriv ℓ) (-y i * (w * x i)) * (-y i * (1 * x i)) * (-y i * x i)) w := hmul
    convert hmul' using 1
    ring
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, deriv ℓ (-y i * (t * x i)) * (-y i * x i))
      (∑ i : Fin n, deriv (deriv ℓ) (-y i * (w * x i)) * (-y i * x i) ^ 2) w :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  exact hsum.const_mul (n : ℝ)⁻¹

theorem classificationLoss1D_deriv2 {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (w : ℝ) :
    deriv (deriv (classificationLoss1D ℓ x y)) w =
      (n : ℝ)⁻¹ * ∑ i : Fin n, deriv (deriv ℓ) (-y i * (w * x i)) * (-y i * x i) ^ 2 :=
  (classificationLoss1D_hasDerivAt_deriv hℓ x y w).deriv

theorem classificationLoss1D_continuous {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) : Continuous (classificationLoss1D ℓ x y) :=
  (classificationLoss1D_contDiff hℓ x y).continuous

theorem classificationLoss1D_continuous_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) : Continuous (deriv (classificationLoss1D ℓ x y)) :=
  continuous_iff_continuousAt.2 fun w ↦
    (classificationLoss1D_hasDerivAt_deriv hℓ x y w).continuousAt

theorem classificationLoss1D_continuous_deriv2 {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) : Continuous (deriv (deriv (classificationLoss1D ℓ x y))) := by
  have hfun : deriv (deriv (classificationLoss1D ℓ x y)) = fun t : ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, deriv (deriv ℓ) (-y i * (t * x i)) * (-y i * x i) ^ 2 :=
    funext (classificationLoss1D_deriv2 hℓ x y)
  rw [hfun]
  refine continuous_const.mul ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s _ ih =>
    simp only [Finset.sum_insert ‹a ∉ s›]
    refine Continuous.add ?_ ih
    exact (hℓ.continuous_deriv2.comp
      (continuous_const.mul (continuous_id.mul continuous_const))).mul continuous_const

/-- Strict positivity of `L''(w)` everywhere when `0 < n`, `y` is binary, and some `x i ≠ 0`. -/
theorem classificationLoss1D_deriv2_pos {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) (w : ℝ) :
    0 < deriv (deriv (classificationLoss1D ℓ x y)) w := by
  rw [classificationLoss1D_deriv2 hℓ x y w]
  refine mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) ?_
  obtain ⟨i₀, hi₀⟩ := hx
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ deriv (deriv ℓ) (-y i * (w * x i)) * (-y i * x i) ^ 2 := fun i _ ↦
    mul_nonneg (hℓ.deriv2_pos _).le (sq_nonneg _)
  have hy₀ : (-y i₀ * x i₀) ^ 2 ≠ 0 := by
    have hynz : y i₀ ≠ 0 := by rcases hy i₀ with h | h <;> simp [h]
    exact pow_ne_zero 2 (mul_ne_zero (neg_ne_zero.2 hynz) hi₀)
  have hi₀_pos : 0 < deriv (deriv ℓ) (-y i₀ * (w * x i₀)) * (-y i₀ * x i₀) ^ 2 :=
    mul_pos (hℓ.deriv2_pos _) (lt_of_le_of_ne (sq_nonneg _) hy₀.symm)
  exact Finset.sum_pos' hterm_nn ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩

/-- Global strict convexity of `classificationLoss1D` when `0 < n`, `y` is binary, and some
`x i ≠ 0`. -/
theorem classificationLoss1D_strictConvex {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) :
    StrictConvexOn ℝ Set.univ (classificationLoss1D ℓ x y) := by
  refine strictConvexOn_univ_of_deriv2_pos (classificationLoss1D_continuous hℓ x y) fun w ↦ ?_
  have h2 : deriv^[2] (classificationLoss1D ℓ x y) w =
      deriv (deriv (classificationLoss1D ℓ x y)) w := rfl
  rw [h2]
  exact classificationLoss1D_deriv2_pos hℓ hn hy hx w

/-- Non-negativity of `L''(w)` everywhere without rank assumptions. -/
lemma classificationLoss1D_deriv2_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (w : ℝ) :
    0 ≤ deriv (deriv (classificationLoss1D ℓ x y)) w := by
  rw [classificationLoss1D_deriv2 hℓ x y w]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hℓ.deriv2_pos _).le (sq_nonneg _))

/-- Global upper bound `L''(w) ≤ L''(0)` for every `w : ℝ`. -/
theorem classificationLoss1D_deriv2_le_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (w : ℝ) :
    deriv (deriv (classificationLoss1D ℓ x y)) w ≤
      deriv (deriv (classificationLoss1D ℓ x y)) 0 := by
  rw [classificationLoss1D_deriv2 hℓ x y w, classificationLoss1D_deriv2 hℓ x y 0]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  simp only [zero_mul, mul_zero]
  exact mul_le_mul_of_nonneg_right (hℓ.deriv2_le_zero _) (sq_nonneg _)

/-- `L''` is monotone on `(-∞, 0]` and antitone on `[0, ∞)` (hence maximized at `0`). -/
theorem classificationLoss1D_deriv2_monoOn_Iic {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) :
    MonotoneOn (deriv (deriv (classificationLoss1D ℓ x y))) (Set.Iic 0) := by
  intro a ha b hb hab
  rw [classificationLoss1D_deriv2 hℓ x y a, classificationLoss1D_deriv2 hℓ x y b]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases le_total (-y i * x i) 0 with hneg | hpos
  · have ha0 : 0 ≤ -y i * (a * x i) := by nlinarith [ha.out]
    have hb0 : 0 ≤ -y i * (b * x i) := by nlinarith [hb.out]
    have hle : -y i * (b * x i) ≤ -y i * (a * x i) := by nlinarith
    exact hℓ.deriv2_antitoneOn_Ici hb0 ha0 hle
  · have ha0 : -y i * (a * x i) ≤ 0 := by nlinarith [ha.out]
    have hb0 : -y i * (b * x i) ≤ 0 := by nlinarith [hb.out]
    have hle : -y i * (a * x i) ≤ -y i * (b * x i) := by nlinarith
    exact hℓ.deriv2_monoOn_Iic ha0 hb0 hle

theorem classificationLoss1D_deriv2_antitoneOn_Ici {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) :
    AntitoneOn (deriv (deriv (classificationLoss1D ℓ x y))) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [classificationLoss1D_deriv2 hℓ x y a, classificationLoss1D_deriv2 hℓ x y b]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.2 (Nat.cast_nonneg n))
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases le_total (-y i * x i) 0 with hneg | hpos
  · have ha0 : -y i * (a * x i) ≤ 0 := by nlinarith [ha.out]
    have hb0 : -y i * (b * x i) ≤ 0 := by nlinarith [hb.out]
    have hle : -y i * (b * x i) ≤ -y i * (a * x i) := by nlinarith
    exact hℓ.deriv2_monoOn_Iic hb0 ha0 hle
  · have ha0 : 0 ≤ -y i * (a * x i) := by nlinarith [ha.out]
    have hb0 : 0 ≤ -y i * (b * x i) := by nlinarith [hb.out]
    have hle : -y i * (a * x i) ≤ -y i * (b * x i) := by nlinarith
    exact hℓ.deriv2_antitoneOn_Ici ha0 hb0 hle

/-- `L'` is concave on `[0, ∞)` and convex on `(-∞, 0]`. -/
theorem classificationLoss1D_deriv_concaveOn_Ici {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (deriv (classificationLoss1D ℓ x y)) :=
  AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (classificationLoss1D_continuous_deriv hℓ x y).continuousOn
    (fun w _ ↦
      (classificationLoss1D_hasDerivAt_deriv hℓ x y w).differentiableAt.differentiableWithinAt)
    ((classificationLoss1D_deriv2_antitoneOn_Ici hℓ x y).mono interior_subset)

theorem classificationLoss1D_deriv_convexOn_Iic {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) :
    ConvexOn ℝ (Set.Iic 0) (deriv (classificationLoss1D ℓ x y)) :=
  MonotoneOn.convexOn_of_deriv (convex_Iic 0)
    (classificationLoss1D_continuous_deriv hℓ x y).continuousOn
    (fun w _ ↦
      (classificationLoss1D_hasDerivAt_deriv hℓ x y w).differentiableAt.differentiableWithinAt)
    ((classificationLoss1D_deriv2_monoOn_Iic hℓ x y).mono interior_subset)

/-- Symmetry flip `classificationLoss1D ℓ (-x) y w = classificationLoss1D ℓ x y (-w)`. -/
theorem classificationLoss1D_neg_x {ℓ : ℝ → ℝ} {n : ℕ} (x y : Fin n → ℝ) (w : ℝ) :
    classificationLoss1D ℓ (-x) y w = classificationLoss1D ℓ x y (-w) := by
  simp [classificationLoss1D_apply, mul_neg, neg_mul]

/-- Characterization of minimizer `wstar` via `L'(wstar) = 0`, unique minimizer, and
`L''(wstar) > 0`. -/
theorem classificationLoss1D_isMinOn_iff_deriv_eq_zero {ℓ : ℝ → ℝ}
    (hℓ : IndividualLossAssumption ℓ) {n : ℕ} (x y : Fin n → ℝ) (wstar : ℝ) :
    IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar ↔
      deriv (classificationLoss1D ℓ x y) wstar = 0 := by
  have hconv : ConvexOn ℝ Set.univ (classificationLoss1D ℓ x y) :=
    convexOn_univ_of_deriv2_nonneg
      (fun w ↦ (classificationLoss1D_hasDerivAt hℓ x y w).differentiableAt)
      (fun w ↦ (classificationLoss1D_hasDerivAt_deriv hℓ x y w).differentiableAt)
      (fun w ↦ classificationLoss1D_deriv2_nonneg hℓ x y w)
  have hg : ∀ w : ℝ, HasGradientAt (classificationLoss1D ℓ x y)
      (deriv (classificationLoss1D ℓ x y) w) w := fun w ↦
    ((classificationLoss1D_hasDerivAt hℓ x y w).differentiableAt.hasDerivAt).hasGradientAt'
  simpa using isMinOn_iff_gradient_eq_zero_of_convexOn hconv hg wstar

/-- If `wstar` is a finite minimizer of `classificationLoss1D ℓ x y` and some sample has `x i ≠ 0`
(with `0 < n` and binary labels), then `wstar` is the unique minimizer and `0 < L''(wstar)`. -/
theorem classificationLoss1D_convex_minimizer {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) :
    (∀ w : ℝ, IsMinOn (classificationLoss1D ℓ x y) Set.univ w → w = wstar) ∧
      deriv (classificationLoss1D ℓ x y) wstar = 0 ∧
      0 < deriv (deriv (classificationLoss1D ℓ x y)) wstar := by
  have hstrict := classificationLoss1D_strictConvex hℓ hn hy hx
  refine ⟨fun w hw ↦ hstrict.eq_of_isMinOn hw hmin (mem_univ w) (mem_univ wstar),
    (classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ x y wstar).1 hmin,
    classificationLoss1D_deriv2_pos hℓ hn hy hx wstar⟩

/-- Boundedness of `L'` on `ℝ`: `|L'(w)| ≤ (n : ℝ)⁻¹ * ∑ i, |y_i * x_i|`. -/
theorem classificationLoss1D_deriv_bounded {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, |deriv (classificationLoss1D ℓ x y) w| ≤ C := by
  refine ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, |y i * x i|,
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    fun w ↦ ?_⟩
  rw [classificationLoss1D_deriv hℓ x y w, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_))
    (inv_nonneg.2 (Nat.cast_nonneg n))
  intro i _
  rw [abs_mul]
  have h0 : 0 < deriv ℓ (-y i * (w * x i)) := hℓ.deriv_pos _
  have h1 : deriv ℓ (-y i * (w * x i)) < 1 := hℓ.deriv_lt_one _
  have hle : |deriv ℓ (-y i * (w * x i))| ≤ 1 := by
    rw [abs_of_pos h0]
    exact h1.le
  calc |deriv ℓ (-y i * (w * x i))| * |-y i * x i|
      ≤ 1 * |-y i * x i| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = |y i * x i| := by rw [one_mul, neg_mul, abs_neg]

/-- Sign of `L'(0)` when `wstar ≠ 0`: if `wstar > 0`, `L'(0) < 0`; if `wstar < 0`, `L'(0) > 0`. -/
lemma classificationLoss1D_deriv_zero_sign {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar) :
    (0 < wstar → deriv (classificationLoss1D ℓ x y) 0 < 0) ∧
      (wstar < 0 → 0 < deriv (classificationLoss1D ℓ x y) 0) := by
  have hmono : StrictMono (deriv (classificationLoss1D ℓ x y)) :=
    (strictConvexOn_iff_strictMono_deriv fun w ↦
      (classificationLoss1D_hasDerivAt hℓ x y w).differentiableAt.hasDerivAt).1
      (classificationLoss1D_strictConvex hℓ hn hy hx)
  have h0 : deriv (classificationLoss1D ℓ x y) wstar = 0 :=
    (classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ x y wstar).1 hmin
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have h := hmono hw
    rwa [h0] at h
  · have h := hmono hw
    rwa [h0] at h

end OneDimCalculus

/-! ### 2. Global Convergence Under `η ≤ 1 / L''(w*)` (`thm:1d-convergence`) -/

section OneDimConvergence

/-- Iteration threshold `τ̄` for linear contraction when `η = 1 / L''(w*)` (`1d-case.tex:25`,
`app-1d-proofs.tex:84, 97`): `1` when `w* = 0`, and
`1 + max 0 ⌈(-w₀ * sign(w*)) * L''(wstar) / |L'(0)|⌉` when `w* ≠ 0`. -/
def oneDimConvergenceThreshold (f : ℝ → ℝ) (wstar w₀ : ℝ) : ℕ :=
  if wstar = 0 then 1
  else
    let s : ℝ := if 0 < wstar then 1 else -1
    (1 + max 0 (Int.ceil ((-w₀ * s) * deriv (deriv f) wstar / |deriv f 0|))).toNat

theorem oneDimConvergenceThreshold_def (f : ℝ → ℝ) (wstar w₀ : ℝ) :
    oneDimConvergenceThreshold f wstar w₀ =
      if wstar = 0 then 1
      else
        let s : ℝ := if 0 < wstar then 1 else -1
        (1 + max 0 (Int.ceil ((-w₀ * s) * deriv (deriv f) wstar / |deriv f 0|))).toNat :=
  rfl

/-- Concavity tangent bound for `L'` when `0 < wstar` (`eq:concavity-of-lprime`):
for every `w ≥ 0`, `L'(w) ≤ L''(wstar) * (w - wstar)`. -/
private lemma deriv_le_deriv2_mul_sub_of_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) {wstar : ℝ} (hwstar_pos : 0 < wstar)
    (hwstar_zero : deriv (classificationLoss1D ℓ x y) wstar = 0)
    {w : ℝ} (hw : 0 ≤ w) :
    deriv (classificationLoss1D ℓ x y) w ≤
      deriv (deriv (classificationLoss1D ℓ x y)) wstar * (w - wstar) := by
  let L' := deriv (classificationLoss1D ℓ x y)
  have hwstar_zero' : L' wstar = 0 := hwstar_zero
  have hanti : AntitoneOn (deriv L') (Set.Ioi 0) :=
    (classificationLoss1D_deriv2_antitoneOn_Ici hℓ x y).mono Set.Ioi_subset_Ici_self
  have hcont : Continuous L' := classificationLoss1D_continuous_deriv hℓ x y
  have hdiff : ∀ z : ℝ, HasDerivAt L' (deriv L' z) z :=
    fun z ↦ (classificationLoss1D_hasDerivAt_deriv hℓ x y z).differentiableAt.hasDerivAt
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope L' hwstar_pos hcont.continuousOn
      (fun z _ ↦ (hdiff z).differentiableAt.differentiableWithinAt)
    have hc_le : deriv L' wstar ≤ deriv L' c :=
      (classificationLoss1D_deriv2_antitoneOn_Ici hℓ x y) hc.1.le hwstar_pos.le hc.2.le
    have hmul : L' wstar - L' 0 = deriv L' c * (wstar - 0) := by
      rw [hce, div_mul_cancel₀ _ (sub_ne_zero.2 hwstar_pos.ne')]
    rw [hwstar_zero', zero_sub] at hmul
    have h1 : deriv L' wstar * (wstar - 0) ≤ deriv L' c * (wstar - 0) :=
      mul_le_mul_of_nonneg_right hc_le (sub_nonneg.2 hwstar_pos.le)
    change L' 0 ≤ deriv L' wstar * (0 - wstar)
    linarith
  · rcases lt_trichotomy w wstar with hlt | heq | hgt
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope L' hlt hcont.continuousOn
        (fun z _ ↦ (hdiff z).differentiableAt.differentiableWithinAt)
      have hc_le : deriv L' wstar ≤ deriv L' c :=
        hanti (lt_trans hw_pos hc.1) hwstar_pos hc.2.le
      have hmul : L' wstar - L' w = deriv L' c * (wstar - w) := by
        rw [hce, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
      rw [hwstar_zero', zero_sub] at hmul
      have hpos_sub : 0 < wstar - w := sub_pos.2 hlt
      have h1 : deriv L' wstar * (wstar - w) ≤ deriv L' c * (wstar - w) :=
        mul_le_mul_of_nonneg_right hc_le hpos_sub.le
      change L' w ≤ deriv L' wstar * (w - wstar)
      linarith
    · subst heq
      simp [hwstar_zero]
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope L' hgt hcont.continuousOn
        (fun z _ ↦ (hdiff z).differentiableAt.differentiableWithinAt)
      have hc_le : deriv L' c ≤ deriv L' wstar :=
        hanti hwstar_pos (lt_trans hwstar_pos hc.1) hc.1.le
      have hmul : L' w - L' wstar = deriv L' c * (w - wstar) := by
        rw [hce, div_mul_cancel₀ _ (sub_ne_zero.2 hgt.ne')]
      rw [hwstar_zero', sub_zero] at hmul
      have hpos_sub : 0 < w - wstar := sub_pos.2 hgt
      have h1 : deriv L' c * (w - wstar) ≤ deriv L' wstar * (w - wstar) :=
        mul_le_mul_of_nonneg_right hc_le hpos_sub.le
      change L' w ≤ deriv L' wstar * (w - wstar)
      linarith

/-- Mean value identity on `[wstar, w]` or `[w, wstar]` relating `gdStep1D L η w - wstar` to
`(1 - η * L''(c)) * (w - wstar)`. -/
private lemma gdStep1D_sub_wstar_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} (x y : Fin n → ℝ) (η wstar : ℝ)
    (hwstar_zero : deriv (classificationLoss1D ℓ x y) wstar = 0) (w : ℝ) :
    ∃ c : ℝ, c ∈ Set.uIcc w wstar ∧
      gdStep1D (classificationLoss1D ℓ x y) η w - wstar =
        (1 - η * deriv (deriv (classificationLoss1D ℓ x y)) c) * (w - wstar) := by
  let L' := deriv (classificationLoss1D ℓ x y)
  have hwstar_zero' : L' wstar = 0 := hwstar_zero
  have hcont : Continuous L' := classificationLoss1D_continuous_deriv hℓ x y
  have hdiff : ∀ z : ℝ, DifferentiableAt ℝ L' z := fun z ↦
    (classificationLoss1D_hasDerivAt_deriv hℓ x y z).differentiableAt
  rcases lt_trichotomy w wstar with hlt | heq | hgt
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope L' hlt hcont.continuousOn
      (fun z _ ↦ (hdiff z).differentiableWithinAt)
    refine ⟨c, ?_, ?_⟩
    · rw [Set.uIcc_of_le hlt.le]
      exact Set.Ioo_subset_Icc_self hc
    · have hmul : L' wstar - L' w = deriv L' c * (wstar - w) := by
        rw [hce, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
      rw [hwstar_zero'] at hmul
      have hL' : L' w = deriv L' c * (w - wstar) := by linarith
      rw [gdStep1D_apply]
      change w - η * L' w - wstar = (1 - η * deriv L' c) * (w - wstar)
      rw [hL']
      ring
  · subst heq
    refine ⟨w, Set.right_mem_uIcc, ?_⟩
    simp [gdStep1D_apply, hwstar_zero]
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope L' hgt hcont.continuousOn
      (fun z _ ↦ (hdiff z).differentiableWithinAt)
    refine ⟨c, ?_, ?_⟩
    · rw [Set.uIcc_of_ge hgt.le]
      exact Set.Ioo_subset_Icc_self hc
    · have hmul : L' w - L' wstar = deriv L' c * (w - wstar) := by
        rw [hce, div_mul_cancel₀ _ (sub_ne_zero.2 hgt.ne')]
      rw [hwstar_zero', sub_zero] at hmul
      rw [gdStep1D_apply]
      change w - η * L' w - wstar = (1 - η * deriv L' c) * (w - wstar)
      rw [hmul]
      ring

/-- Core convergence lemma in the `0 ≤ wstar` half-line case (`wstar > 0` or `wstar = 0`), covering
both `wstar = 0` contraction, `w* > 0` invariance of `[w*, ∞)`, linear rate on `[w*, w₀]`, and
bounded finite crossing from `(-∞, w*)`. -/
private lemma one_dim_convergence_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar)
    (hwstar_nn : 0 ≤ wstar) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ (deriv (deriv (classificationLoss1D ℓ x y)) wstar)⁻¹) (w₀ : ℝ) :
    Tendsto (fun t : ℕ ↦ gdIterate1D (classificationLoss1D ℓ x y) η t w₀) atTop (𝓝 wstar) ∧
      (η = (deriv (deriv (classificationLoss1D ℓ x y)) wstar)⁻¹ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
          ∀ t ≥ oneDimConvergenceThreshold (classificationLoss1D ℓ x y) wstar w₀,
            (gdIterate1D (classificationLoss1D ℓ x y) η (t + 1) w₀ - wstar) ^ 2 ≤
              ρ * (gdIterate1D (classificationLoss1D ℓ x y) η t w₀ - wstar) ^ 2) := by
  let L := classificationLoss1D ℓ x y
  let w : ℕ → ℝ := fun t ↦ gdIterate1D L η t w₀
  have hL_deriv2_pos : ∀ z : ℝ, 0 < deriv (deriv L) z :=
    fun z ↦ classificationLoss1D_deriv2_pos hℓ hn hy hx z
  have hL_deriv2_le0 : ∀ z : ℝ, deriv (deriv L) z ≤ deriv (deriv L) 0 :=
    classificationLoss1D_deriv2_le_zero hℓ x y
  have hwstar_zero : deriv L wstar = 0 :=
    (classificationLoss1D_isMinOn_iff_deriv_eq_zero hℓ x y wstar).1 hmin
  have hL_strictMono : StrictMono (deriv L) :=
    (strictConvexOn_iff_strictMono_deriv fun z ↦
      (classificationLoss1D_hasDerivAt hℓ x y z).differentiableAt.hasDerivAt).1
      (classificationLoss1D_strictConvex hℓ hn hy hx)
  have hη_mul_wstar_le : η * deriv (deriv L) wstar ≤ 1 := by
    calc η * deriv (deriv L) wstar ≤ (deriv (deriv L) wstar)⁻¹ * deriv (deriv L) wstar :=
          mul_le_mul_of_nonneg_right hη_le (hL_deriv2_pos wstar).le
      _ = 1 := inv_mul_cancel₀ (hL_deriv2_pos wstar).ne'
  rcases eq_or_lt_of_le hwstar_nn with rfl | hwstar_pos
  · -- Case `wstar = 0`: `L''(c) ≤ L''(0)` gives global contraction on `[-|w₀|, |w₀|]`.
    have hstep_abs : ∀ z : ℝ, |gdStep1D L η z - 0| ≤ |z - 0| := fun z ↦ by
      obtain ⟨c, _, hc_eq⟩ := gdStep1D_sub_wstar_eq hℓ x y η 0 hwstar_zero z
      have hc0 : 0 ≤ 1 - η * deriv (deriv L) c := by
        have h1 : η * deriv (deriv L) c ≤ η * deriv (deriv L) 0 :=
          mul_le_mul_of_nonneg_left (hL_deriv2_le0 c) hη_pos.le
        linarith
      have hc1 : 1 - η * deriv (deriv L) c < 1 := by
        have hpos : 0 < η * deriv (deriv L) c := mul_pos hη_pos (hL_deriv2_pos c)
        linarith
      rw [hc_eq, abs_mul, abs_of_nonneg hc0]
      exact mul_le_of_le_one_left (abs_nonneg _) hc1.le
    have hw_bdd : ∀ t : ℕ, |w t| ≤ |w₀| := by
      intro t
      induction t with
      | zero => simp [w]
      | succ k ih =>
        calc |w (k + 1)| = |gdStep1D L η (w k) - 0| := by simp [w, gdIterate1D_succ]
          _ ≤ |w k - 0| := hstep_abs (w k)
          _ ≤ |w₀| := by simpa using ih
    let ρ₀ : ℝ :=
      1 - η * min (deriv (deriv L) (-|w₀|)) (deriv (deriv L) |w₀|)
    have hmin_pos : 0 < min (deriv (deriv L) (-|w₀|)) (deriv (deriv L) |w₀|) :=
      lt_min (hL_deriv2_pos _) (hL_deriv2_pos _)
    have hmin_le : min (deriv (deriv L) (-|w₀|)) (deriv (deriv L) |w₀|) ≤ deriv (deriv L) 0 :=
      (min_le_right _ _).trans (hL_deriv2_le0 _)
    have hρ₀_nonneg : 0 ≤ ρ₀ := by
      have h1 : η * min (deriv (deriv L) (-|w₀|)) (deriv (deriv L) |w₀|) ≤
          η * deriv (deriv L) 0 := mul_le_mul_of_nonneg_left hmin_le hη_pos.le
      dsimp only [ρ₀]
      linarith
    have hρ₀_lt_one : ρ₀ < 1 := by
      have hpos : 0 < η * min (deriv (deriv L) (-|w₀|)) (deriv (deriv L) |w₀|) :=
        mul_pos hη_pos hmin_pos
      dsimp only [ρ₀]
      linarith
    have hderiv2_min_le : ∀ c ∈ Set.Icc (-|w₀|) |w₀|,
        min (deriv (deriv L) (-|w₀|)) (deriv (deriv L) |w₀|) ≤ deriv (deriv L) c := by
      intro c hc
      rcases le_total c 0 with hc0 | hc0
      · exact (min_le_left _ _).trans
          ((classificationLoss1D_deriv2_monoOn_Iic hℓ x y)
            (show -|w₀| ≤ (0 : ℝ) by linarith [abs_nonneg w₀]) hc0 hc.1)
      · exact (min_le_right _ _).trans
          ((classificationLoss1D_deriv2_antitoneOn_Ici hℓ x y)
            hc0 (abs_nonneg w₀) hc.2)
    have hstep_contr : ∀ t : ℕ, |w (t + 1)| ≤ ρ₀ * |w t| := fun t ↦ by
      obtain ⟨c, hc_mem, hc_eq⟩ := gdStep1D_sub_wstar_eq hℓ x y η 0 hwstar_zero (w t)
      have hc_sub : c ∈ Set.Icc (-|w₀|) |w₀| := by
        rw [Set.uIcc_comm] at hc_mem
        have hsub : Set.uIcc 0 (w t) ⊆ Set.Icc (-|w₀|) |w₀| :=
          Set.uIcc_subset_Icc ⟨by linarith [abs_nonneg w₀], abs_nonneg w₀⟩
            (abs_le.1 (hw_bdd t))
        exact hsub hc_mem
      have hc0 : 0 ≤ 1 - η * deriv (deriv L) c := by
        have h1 : η * deriv (deriv L) c ≤ η * deriv (deriv L) 0 :=
          mul_le_mul_of_nonneg_left (hL_deriv2_le0 c) hη_pos.le
        linarith
      have hc_le : 1 - η * deriv (deriv L) c ≤ ρ₀ := by
        have h1 := mul_le_mul_of_nonneg_left (hderiv2_min_le c hc_sub) hη_pos.le
        dsimp only [ρ₀]
        linarith
      rw [show w (t + 1) = gdStep1D L η (w t) from gdIterate1D_succ L η t w₀]
      have h0 : |gdStep1D L η (w t)| = |gdStep1D L η (w t) - 0| := by simp
      have h1 : |w t| = |w t - 0| := by simp
      rw [h0, h1, hc_eq, abs_mul, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)
    have hpow : ∀ t : ℕ, |w t| ≤ ρ₀ ^ t * |w₀| := by
      intro t
      induction t with
      | zero => simp [w]
      | succ k ih =>
        calc |w (k + 1)| ≤ ρ₀ * |w k| := hstep_contr k
          _ ≤ ρ₀ * (ρ₀ ^ k * |w₀|) := mul_le_mul_of_nonneg_left ih hρ₀_nonneg
          _ = ρ₀ ^ (k + 1) * |w₀| := by ring
    have htend : Tendsto w atTop (𝓝 0) := by
      have hlim : Tendsto (fun t : ℕ ↦ ρ₀ ^ t * |w₀|) atTop (𝓝 (0 * |w₀|)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀_nonneg hρ₀_lt_one).mul tendsto_const_nhds
      rw [zero_mul] at hlim
      exact (tendsto_zero_iff_abs_tendsto_zero _).2
        (squeeze_zero (fun _ ↦ abs_nonneg _) hpow hlim)
    refine ⟨htend, fun _ ↦ ?_⟩
    let ρ : ℝ := (1 + ρ₀ ^ 2) / 2
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt : ρ < 1 := by
      have hsq : ρ₀ ^ 2 < 1 := by nlinarith
      dsimp only [ρ]
      linarith
    refine ⟨ρ, hρ_pos, hρ_lt, fun t _ ↦ ?_⟩
    have hsq1 : (w (t + 1) - 0) ^ 2 ≤ ρ₀ ^ 2 * (w t - 0) ^ 2 := by
      have h1 := hstep_contr t
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [mul_pow, sq_abs] using h2
    have hle : ρ₀ ^ 2 * (w t - 0) ^ 2 ≤ ρ * (w t - 0) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp only [ρ]
      nlinarith
    exact hsq1.trans hle
  · -- Case `0 < wstar`: invariant interval `I = [wstar, ∞)`.
    have hinv_I : ∀ z : ℝ, wstar ≤ z → wstar ≤ gdStep1D L η z ∧ gdStep1D L η z ≤ z := by
      intro z hz
      have htangent := deriv_le_deriv2_mul_sub_of_nonneg hℓ x y hwstar_pos hwstar_zero
        (hwstar_pos.le.trans hz)
      have hge_wstar : wstar ≤ gdStep1D L η z := by
        rw [gdStep1D_apply]
        have hmul_le : η * deriv L z ≤ η * (deriv (deriv L) wstar * (z - wstar)) :=
          mul_le_mul_of_nonneg_left htangent hη_pos.le
        have hstep_le : η * (deriv (deriv L) wstar * (z - wstar)) ≤ z - wstar := by
          have : η * (deriv (deriv L) wstar * (z - wstar)) =
              (η * deriv (deriv L) wstar) * (z - wstar) := by ring
          rw [this]
          exact mul_le_of_le_one_left (sub_nonneg.2 hz) hη_mul_wstar_le
        linarith
      have hle_z : gdStep1D L η z ≤ z := by
        rw [gdStep1D_apply]
        have hL_nn : 0 ≤ deriv L z := by
          rw [← hwstar_zero]
          exact hL_strictMono.monotone hz
        linarith [mul_nonneg hη_pos.le hL_nn]
      exact ⟨hge_wstar, hle_z⟩
    -- Helper: for any `t₀` with `wstar ≤ w t₀`, linear contraction holds for all `t ≥ t₀`.
    have hconv_from : ∀ t₀ : ℕ, wstar ≤ w t₀ →
        Tendsto w atTop (𝓝 wstar) ∧
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
            ∀ t ≥ t₀, (w (t + 1) - wstar) ^ 2 ≤ ρ * (w t - wstar) ^ 2 := by
      intro t₀ ht₀
      have hge_from : ∀ t ≥ t₀, wstar ≤ w t ∧ w t ≤ w t₀ := by
        intro t ht
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        induction k with
        | zero => simp [ht₀]
        | succ k ih =>
          have ih' := ih (Nat.le_add_right t₀ k)
          have hstep := hinv_I (w (t₀ + k)) ih'.1
          have hsucc : w (t₀ + (k + 1)) = gdStep1D L η (w (t₀ + k)) := by
            simpa [w, Nat.add_assoc] using gdIterate1D_succ L η (t₀ + k) w₀
          rw [hsucc]
          exact ⟨hstep.1, hstep.2.trans ih'.2⟩
      let q : ℝ := 1 - η * deriv (deriv L) (w t₀)
      have h_wstar_le_wt₀ : deriv (deriv L) (w t₀) ≤ deriv (deriv L) wstar :=
        (classificationLoss1D_deriv2_antitoneOn_Ici hℓ x y) hwstar_pos.le
          (hwstar_pos.le.trans ht₀) ht₀
      have hq_nn : 0 ≤ q := by
        have h1 : η * deriv (deriv L) (w t₀) ≤ η * deriv (deriv L) wstar :=
          mul_le_mul_of_nonneg_left h_wstar_le_wt₀ hη_pos.le
        dsimp only [q]
        linarith
      have hq_lt_one : q < 1 := by
        have hpos : 0 < η * deriv (deriv L) (w t₀) := mul_pos hη_pos (hL_deriv2_pos _)
        dsimp only [q]
        linarith
      have hstep_contr : ∀ t ≥ t₀, w (t + 1) - wstar ≤ q * (w t - wstar) := fun t ht ↦ by
        obtain ⟨c, hc_mem, hc_eq⟩ := gdStep1D_sub_wstar_eq hℓ x y η wstar hwstar_zero (w t)
        have hwt := hge_from t ht
        have hc_sub : c ∈ Set.Icc wstar (w t₀) := by
          rw [Set.uIcc_comm] at hc_mem
          exact (Set.uIcc_subset_Icc ⟨le_rfl, ht₀⟩ hwt) hc_mem
        have hc_le : deriv (deriv L) (w t₀) ≤ deriv (deriv L) c :=
          (classificationLoss1D_deriv2_antitoneOn_Ici hℓ x y)
            (hwstar_pos.le.trans hc_sub.1) (hwstar_pos.le.trans ht₀) hc_sub.2
        have hc_coef : 1 - η * deriv (deriv L) c ≤ q := by
          have h1 := mul_le_mul_of_nonneg_left hc_le hη_pos.le
          dsimp only [q]
          linarith
        rw [show w (t + 1) = gdStep1D L η (w t) from gdIterate1D_succ L η t w₀, hc_eq]
        exact mul_le_mul_of_nonneg_right hc_coef (sub_nonneg.2 hwt.1)
      have hpow : ∀ k : ℕ,
          0 ≤ w (t₀ + k) - wstar ∧ w (t₀ + k) - wstar ≤ q ^ k * (w t₀ - wstar) := by
        intro k
        induction k with
        | zero => simp [sub_nonneg.2 ht₀]
        | succ k ih =>
          have hge' := (hge_from (t₀ + k + 1) (by omega)).1
          have hstep := hstep_contr (t₀ + k) (by omega)
          refine ⟨sub_nonneg.2 hge', ?_⟩
          calc w (t₀ + (k + 1)) - wstar
              = w (t₀ + k + 1) - wstar := by ring_nf
            _ ≤ q * (w (t₀ + k) - wstar) := hstep
            _ ≤ q * (q ^ k * (w t₀ - wstar)) := mul_le_mul_of_nonneg_left ih.2 hq_nn
            _ = q ^ (k + 1) * (w t₀ - wstar) := by ring
      have htend : Tendsto w atTop (𝓝 wstar) := by
        have hshift : Tendsto (fun k : ℕ ↦ w (k + t₀) - wstar) atTop (𝓝 0) := by
          have hlim : Tendsto (fun k : ℕ ↦ q ^ k * (w t₀ - wstar)) atTop (𝓝 (0 * (w t₀ - wstar))) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt_one).mul tendsto_const_nhds
          rw [zero_mul] at hlim
          refine squeeze_zero (fun k ↦ by simpa [add_comm] using (hpow k).1)
            (fun k ↦ by simpa [add_comm] using (hpow k).2) hlim
        have hadd : Tendsto (fun k : ℕ ↦ w (k + t₀)) atTop (𝓝 wstar) := by
          have h : Tendsto (fun k : ℕ ↦ (w (k + t₀) - wstar) + wstar) atTop (𝓝 (0 + wstar)) :=
            hshift.add tendsto_const_nhds
          simpa using h
        exact (tendsto_add_atTop_iff_nat t₀).1 hadd
      let ρ : ℝ := (1 + q ^ 2) / 2
      have hρ_pos : 0 < ρ := by positivity
      have hρ_lt : ρ < 1 := by
        have hsq : q ^ 2 < 1 := by nlinarith
        dsimp only [ρ]
        linarith
      refine ⟨htend, ρ, hρ_pos, hρ_lt, fun t ht ↦ ?_⟩
      have h1 := hstep_contr t ht
      have h0 : 0 ≤ w (t + 1) - wstar := sub_nonneg.2 (hge_from (t + 1) (by omega)).1
      have hsq : (w (t + 1) - wstar) ^ 2 ≤ q ^ 2 * (w t - wstar) ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ h0 h1 2
      have hle : q ^ 2 * (w t - wstar) ^ 2 ≤ ρ * (w t - wstar) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        dsimp only [ρ]
        nlinarith
      exact hsq.trans hle
    -- Split between `w₀ ≥ wstar` and `w₀ < wstar`.
    by_cases h_in_I : wstar ≤ w₀
    · obtain ⟨htend, ρ, hρ0, hρ1, hcontr⟩ := hconv_from 0 h_in_I
      refine ⟨htend, fun _ ↦ ⟨ρ, hρ0, hρ1, fun t _ ↦ hcontr t (Nat.zero_le t)⟩⟩
    · push Not at h_in_I
      by_cases hcross : ∃ t : ℕ, wstar ≤ w t
      · -- Handle convergence + threshold bound when `η = 1 / L''(w*)`.
        let t_first := Nat.find hcross
        have ht_first_ge : wstar ≤ w t_first := Nat.find_spec hcross
        have htend : Tendsto w atTop (𝓝 wstar) := (hconv_from t_first ht_first_ge).1
        refine ⟨htend, fun hη_eq ↦ ?_⟩
        have hτ : t_first ≤ oneDimConvergenceThreshold L wstar w₀ := by
          by_cases hw₀_nn : 0 ≤ w₀
          · -- Case 3: `0 ≤ w₀ < wstar`: `w 1 = T(w₀) ≥ wstar` in 1 step!
            have hstep1 : wstar ≤ w 1 := by
              have htan := deriv_le_deriv2_mul_sub_of_nonneg hℓ x y hwstar_pos hwstar_zero hw₀_nn
              have hmul : η * deriv (deriv L) wstar = 1 := by
                rw [hη_eq, inv_mul_cancel₀ (hL_deriv2_pos wstar).ne']
              rw [show w 1 = gdStep1D L η w₀ from gdIterate1D_succ L η 0 w₀, gdStep1D_apply]
              have h1 : η * deriv L w₀ ≤ η * (deriv (deriv L) wstar * (w₀ - wstar)) :=
                mul_le_mul_of_nonneg_left htan hη_pos.le
              have h2 : η * (deriv (deriv L) wstar * (w₀ - wstar)) = w₀ - wstar := by
                calc η * (deriv (deriv L) wstar * (w₀ - wstar))
                    = (η * deriv (deriv L) wstar) * (w₀ - wstar) := by ring
                  _ = w₀ - wstar := by rw [hmul, one_mul]
              linarith
            have ht1 : t_first ≤ 1 := Nat.find_le hstep1
            have hτ1 : 1 ≤ oneDimConvergenceThreshold L wstar w₀ := by
              rw [oneDimConvergenceThreshold_def, ite_eq_right (fun h ↦ hwstar_pos.ne' h)]
              dsimp only
              have : 0 ≤ (1 + max 0 (Int.ceil ((-w₀ * (if 0 < wstar then 1 else -1)) *
                  deriv (deriv L) wstar / |deriv L 0|)) : ℤ) := by
                omega
              omega
            exact ht1.trans hτ1
          · -- Case 2: `w₀ < 0`: reaches `[0, ∞)` in `≤ τ₀ := ⌈-w₀ / (η |L'(0)|)⌉` steps,
            -- then enters `[wstar, ∞)` in at most `1` more step (`app-1d-proofs.tex:75`).
            push Not at hw₀_nn
            have hL'0_neg : deriv L 0 < 0 :=
              (classificationLoss1D_deriv_zero_sign hℓ hn hy hx hmin).1 hwstar_pos
            have hL'0_abs : |deriv L 0| = -deriv L 0 := abs_of_neg hL'0_neg
            let τ₀ : ℕ := Int.toNat (Int.ceil (-w₀ / (η * |deriv L 0|)))
            have hτ₀_neg : -w₀ / (η * |deriv L 0|) ≤ τ₀ := by
              have hpos : 0 < -w₀ / (η * |deriv L 0|) :=
                div_pos (neg_pos.2 hw₀_nn) (mul_pos hη_pos (abs_pos.2 hL'0_neg.ne))
              have hceil : (0 : ℤ) ≤ Int.ceil (-w₀ / (η * |deriv L 0|)) := by
                exact_mod_cast hpos.le.trans (Int.le_ceil _)
              rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg hceil]
              exact Int.le_ceil _
            have h_reach_nonneg : ∃ k ≤ τ₀, 0 ≤ w k := by
              by_contra hno
              push Not at hno
              have hinc : ∀ k ≤ τ₀, w₀ + (k : ℝ) * (η * |deriv L 0|) ≤ w k := by
                intro k hk
                induction k with
                | zero => simp [w]
                | succ k ih =>
                  have hk_lt : w k < 0 := hno k (Nat.le_of_succ_le hk)
                  have ih' := ih (Nat.le_of_succ_le hk)
                  have hL'_le : deriv L (w k) ≤ deriv L 0 :=
                    (hL_strictMono hk_lt).le
                  have hstep : w k + η * |deriv L 0| ≤ w (k + 1) := by
                    rw [show w (k + 1) = gdStep1D L η (w k) from gdIterate1D_succ L η k w₀,
                      gdStep1D_apply, hL'0_abs]
                    linarith [mul_le_mul_of_nonneg_left hL'_le hη_pos.le]
                  calc w₀ + ((k + 1 : ℕ) : ℝ) * (η * |deriv L 0|)
                      = (w₀ + (k : ℝ) * (η * |deriv L 0|)) + η * |deriv L 0| := by
                          push_cast; ring
                    _ ≤ w k + η * |deriv L 0| := add_le_add_left ih' _
                    _ ≤ w (k + 1) := hstep
              have hbad := hinc τ₀ le_rfl
              have hnonneg_τ₀ : 0 ≤ w₀ + (τ₀ : ℝ) * (η * |deriv L 0|) := by
                have hden_pos : 0 < η * |deriv L 0| := mul_pos hη_pos (abs_pos.2 hL'0_neg.ne)
                have hmul := (div_le_iff₀ hden_pos).1 hτ₀_neg
                linarith
              linarith [hno τ₀ le_rfl]
            obtain ⟨k₀, hk₀_le, hk₀_nn⟩ := h_reach_nonneg
            have ht_first_le : t_first ≤ k₀ + 1 := by
              by_cases hk₀_ge : wstar ≤ w k₀
              · exact (Nat.find_le hk₀_ge).trans (Nat.le_succ k₀)
              · push Not at hk₀_ge
                have htan := deriv_le_deriv2_mul_sub_of_nonneg hℓ x y hwstar_pos hwstar_zero hk₀_nn
                have hmul : η * deriv (deriv L) wstar = 1 := by
                  rw [hη_eq, inv_mul_cancel₀ (hL_deriv2_pos wstar).ne']
                have hstep1 : wstar ≤ w (k₀ + 1) := by
                  rw [show w (k₀ + 1) = gdStep1D L η (w k₀) from gdIterate1D_succ L η k₀ w₀,
                    gdStep1D_apply]
                  have h1 : η * deriv L (w k₀) ≤ η * (deriv (deriv L) wstar * (w k₀ - wstar)) :=
                    mul_le_mul_of_nonneg_left htan hη_pos.le
                  have h2 : η * (deriv (deriv L) wstar * (w k₀ - wstar)) = w k₀ - wstar := by
                    calc η * (deriv (deriv L) wstar * (w k₀ - wstar))
                        = (η * deriv (deriv L) wstar) * (w k₀ - wstar) := by ring
                      _ = w k₀ - wstar := by rw [hmul, one_mul]
                  linarith
                exact Nat.find_le hstep1
            have hτ_eq : oneDimConvergenceThreshold L wstar w₀ = 1 + τ₀ := by
              rw [oneDimConvergenceThreshold_def, ite_eq_right (fun h ↦ hwstar_pos.ne' h)]
              dsimp only
              rw [ite_eq_left hwstar_pos, mul_one]
              have hdiv_eq : -w₀ * deriv (deriv L) wstar / |deriv L 0| =
                  -w₀ / (η * |deriv L 0|) := by
                have hη_eq' : η = (deriv (deriv L) wstar)⁻¹ := hη_eq
                rw [hη_eq']
                field_simp [(hL_deriv2_pos wstar).ne', (abs_pos.2 hL'0_neg.ne).ne']
              rw [hdiv_eq]
              have h_pos_ratio : 0 < -w₀ / (η * |deriv L 0|) :=
                div_pos (neg_pos.2 hw₀_nn) (mul_pos hη_pos (abs_pos.2 hL'0_neg.ne))
              have hceil_nn : (0 : ℤ) ≤ Int.ceil (-w₀ / (η * |deriv L 0|)) := by
                exact_mod_cast h_pos_ratio.le.trans (Int.le_ceil _)
              rw [max_eq_right hceil_nn]
              dsimp only [τ₀]
              omega
            omega
        obtain ⟨_, ρ, hρ0, hρ1, hcontr⟩ := hconv_from t_first ht_first_ge
        exact ⟨ρ, hρ0, hρ1, fun t ht ↦ hcontr t (hτ.trans ht)⟩
      · -- Case where `∀ t, w t < wstar` (`hcross` is false).
        push Not at hcross
        have hstrict_mono : ∀ t : ℕ, w t < w (t + 1) := fun t ↦ by
          have hL'_neg : deriv L (w t) < 0 := by
            rw [← hwstar_zero]
            exact hL_strictMono (hcross t)
          rw [show w (t + 1) = gdStep1D L η (w t) from gdIterate1D_succ L η t w₀, gdStep1D_apply]
          linarith [mul_neg_of_pos_of_neg hη_pos hL'_neg]
        have hmono : Monotone w := monotone_nat_of_le_succ fun t ↦ (hstrict_mono t).le
        have hbdd : BddAbove (Set.range w) := ⟨wstar, fun y ⟨t, ht⟩ ↦ ht ▸ (hcross t).le⟩
        let wbar : ℝ := ⨆ t : ℕ, w t
        have hlim : Tendsto w atTop (𝓝 wbar) := tendsto_atTop_ciSup hmono hbdd
        have hwbar_le : wbar ≤ wstar := ciSup_le fun t ↦ (hcross t).le
        have hT_cont : Continuous (gdStep1D L η) :=
          continuous_id.sub (continuous_const.mul (classificationLoss1D_continuous_deriv hℓ x y))
        have hwbar_fix : gdStep1D L η wbar = wbar := by
          have h1 : Tendsto (fun t : ℕ ↦ gdStep1D L η (w t)) atTop (𝓝 (gdStep1D L η wbar)) :=
            (hT_cont.continuousAt).tendsto.comp hlim
          have h2 : Tendsto (fun t : ℕ ↦ w (t + 1)) atTop (𝓝 wbar) :=
            (tendsto_add_atTop_iff_nat 1).2 hlim
          have heq_fun : (fun t : ℕ ↦ gdStep1D L η (w t)) = (fun t : ℕ ↦ w (t + 1)) :=
            funext fun t ↦ (gdIterate1D_succ L η t w₀).symm
          rw [heq_fun] at h1
          exact tendsto_nhds_unique h1 h2
        have hwbar_zero : deriv L wbar = 0 := by
          rw [gdStep1D_apply] at hwbar_fix
          have hmul0 : η * deriv L wbar = 0 := by linarith
          exact (mul_eq_zero.1 hmul0).resolve_left hη_pos.ne'
        have hwbar_eq : wbar = wstar := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (hL_strictMono hlt).ne (by rw [hwbar_zero, hwstar_zero])
          · linarith
        rw [hwbar_eq] at hlim
        refine ⟨hlim, fun hη_eq ↦ ?_⟩
        -- When `η = 1 / L''(w*)`, `w` MUST cross `[wstar, ∞)`, contradicting `hcross`!
        exfalso
        have hmul : η * deriv (deriv L) wstar = 1 := by
          rw [hη_eq, inv_mul_cancel₀ (hL_deriv2_pos wstar).ne']
        have hstep_ge : ∀ z : ℝ, 0 ≤ z → z < wstar → wstar ≤ gdStep1D L η z := by
          intro z hz _
          have htan := deriv_le_deriv2_mul_sub_of_nonneg hℓ x y hwstar_pos hwstar_zero hz
          rw [gdStep1D_apply]
          have h1 : η * deriv L z ≤ η * (deriv (deriv L) wstar * (z - wstar)) :=
            mul_le_mul_of_nonneg_left htan hη_pos.le
          have h2 : η * (deriv (deriv L) wstar * (z - wstar)) = wstar - wstar + (z - wstar) := by
            calc η * (deriv (deriv L) wstar * (z - wstar))
                = (η * deriv (deriv L) wstar) * (z - wstar) := by ring
              _ = z - wstar := by rw [hmul, one_mul]
              _ = wstar - wstar + (z - wstar) := by ring
          linarith
        have hno_nonneg : ∀ t : ℕ, w t < 0 := by
          intro t
          by_contra hnn
          push Not at hnn
          have hcross' : w (t + 1) < wstar := hcross (t + 1)
          rw [show w (t + 1) = gdStep1D L η (w t) from gdIterate1D_succ L η t w₀] at hcross'
          exact not_le_of_gt hcross' (hstep_ge (w t) hnn (hcross t))
        have hL'0_neg : deriv L 0 < 0 :=
          (classificationLoss1D_deriv_zero_sign hℓ hn hy hx hmin).1 hwstar_pos
        have hL'0_abs : |deriv L 0| = -deriv L 0 := abs_of_neg hL'0_neg
        have hinc : ∀ k : ℕ, w₀ + (k : ℝ) * (η * |deriv L 0|) ≤ w k := by
          intro k
          induction k with
          | zero => simp [w]
          | succ k ih =>
            have hk_lt : w k < 0 := hno_nonneg k
            have hL'_le : deriv L (w k) ≤ deriv L 0 := (hL_strictMono hk_lt).le
            have hstep : w k + η * |deriv L 0| ≤ w (k + 1) := by
              rw [show w (k + 1) = gdStep1D L η (w k) from gdIterate1D_succ L η k w₀,
                gdStep1D_apply, hL'0_abs]
              linarith [mul_le_mul_of_nonneg_left hL'_le hη_pos.le]
            calc w₀ + ((k + 1 : ℕ) : ℝ) * (η * |deriv L 0|)
                = (w₀ + (k : ℝ) * (η * |deriv L 0|)) + η * |deriv L 0| := by push_cast; ring
              _ ≤ w k + η * |deriv L 0| := add_le_add_left ih _
              _ ≤ w (k + 1) := hstep
        obtain ⟨K, hK⟩ := exists_nat_gt (-w₀ / (η * |deriv L 0|))
        have hden_pos : 0 < η * |deriv L 0| := mul_pos hη_pos (abs_pos.2 hL'0_neg.ne)
        have hpos_K : 0 < w₀ + (K : ℝ) * (η * |deriv L 0|) := by
          have hmul := (div_lt_iff₀ hden_pos).1 hK
          linarith
        linarith [hinc K, hno_nonneg K]

/-- Global convergence in 1D (`thm:1d-convergence`, `1d-case.tex:16–28`,
`app-1d-proofs.tex:18–105`): for any `ℓ` satisfying `IndividualLossAssumption`, any 1D binary
classification problem with `0 < n` and some nonzero feature (`∃ i, x i ≠ 0`) attaining its global
minimum at `wstar`, and any step size `0 < η ≤ 1 / L''(wstar)`, gradient descent converges to
`wstar` from every initialization `w₀ : ℝ`. When `η = 1 / L''(wstar)`,
`(w_{t+1} - wstar)^2 ≤ ρ (w_t - wstar)^2` holds for all
`t ≥ oneDimConvergenceThreshold L wstar w₀` with some `ρ ∈ (0, 1)`. -/
theorem one_dim_convergence {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {n : ℕ} {x y : Fin n → ℝ} (hn : 0 < n) (hy : IsBinaryLabels y)
    (hx : ∃ i : Fin n, x i ≠ 0) {wstar : ℝ}
    (hmin : IsMinOn (classificationLoss1D ℓ x y) Set.univ wstar)
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ (deriv (deriv (classificationLoss1D ℓ x y)) wstar)⁻¹) (w₀ : ℝ) :
    Tendsto (fun t : ℕ ↦ gdIterate1D (classificationLoss1D ℓ x y) η t w₀) atTop (𝓝 wstar) ∧
      (η = (deriv (deriv (classificationLoss1D ℓ x y)) wstar)⁻¹ →
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
          ∀ t ≥ oneDimConvergenceThreshold (classificationLoss1D ℓ x y) wstar w₀,
            (gdIterate1D (classificationLoss1D ℓ x y) η (t + 1) w₀ - wstar) ^ 2 ≤
              ρ * (gdIterate1D (classificationLoss1D ℓ x y) η t w₀ - wstar) ^ 2) := by
  rcases lt_or_ge wstar 0 with hwstar_neg | hwstar_nn
  · -- Reduce `wstar < 0` to `0 < -wstar` via `x ↦ -x`, `w ↦ -w`.
    let L := classificationLoss1D ℓ x y
    let L_flip := classificationLoss1D ℓ (-x) y
    have hL_flip_eq : L_flip = fun w : ℝ ↦ L (-w) :=
      funext (classificationLoss1D_neg_x x y)
    have hmin_flip : IsMinOn L_flip Set.univ (-wstar) := by
      intro w _
      rw [hL_flip_eq]
      dsimp only
      rw [neg_neg]
      exact hmin (mem_univ (-w))
    have hx_flip : ∃ i : Fin n, (-x) i ≠ 0 := by
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, by simp [hi]⟩
    have hderiv_flip : ∀ w : ℝ, deriv L_flip w = -deriv L (-w) := by
      intro w
      rw [hL_flip_eq]
      have hd : HasDerivAt (fun t : ℝ ↦ L (-t)) (deriv L (-w) * (-1)) w :=
        (classificationLoss1D_hasDerivAt hℓ x y (-w)).differentiableAt.hasDerivAt.comp w
          (hasDerivAt_id w).neg
      simpa using hd.deriv
    have hderiv2_flip : ∀ w : ℝ, deriv (deriv L_flip) w = deriv (deriv L) (-w) := by
      intro w
      have hfun : deriv L_flip = fun t : ℝ ↦ -deriv L (-t) := funext hderiv_flip
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ ↦ -deriv L (-t)) (-(deriv (deriv L) (-w) * (-1))) w :=
        ((classificationLoss1D_hasDerivAt_deriv hℓ x y (-w)).differentiableAt.hasDerivAt.comp w
          (hasDerivAt_id w).neg).neg
      simpa using hd.deriv
    have hη_le_flip : η ≤ (deriv (deriv L_flip) (-wstar))⁻¹ := by
      simpa [hderiv2_flip (-wstar)] using hη_le
    have hiter_flip : ∀ t : ℕ, gdIterate1D L_flip η t (-w₀) = -gdIterate1D L η t w₀ := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        rw [gdIterate1D_succ, ih, gdIterate1D_succ, gdStep1D_apply, gdStep1D_apply, hderiv_flip]
        ring_nf
    have hthresh_flip :
        oneDimConvergenceThreshold L_flip (-wstar) (-w₀) =
          oneDimConvergenceThreshold L wstar w₀ := by
      rw [oneDimConvergenceThreshold_def, oneDimConvergenceThreshold_def,
        ite_eq_right (fun h ↦ (neg_ne_zero.2 hwstar_neg.ne) h),
        ite_eq_right (fun h ↦ hwstar_neg.ne h)]
      have hpos_flip : 0 < -wstar := neg_pos.2 hwstar_neg
      have hnot_pos : ¬ (0 < wstar) := not_lt.2 hwstar_neg.le
      dsimp only
      rw [ite_eq_left hpos_flip, ite_eq_right hnot_pos]
      have h0_eq : |deriv L_flip 0| = |deriv L 0| := by
        simp [hderiv_flip 0]
      have h2_eq : deriv (deriv L_flip) (-wstar) = deriv (deriv L) wstar := by
        simpa using hderiv2_flip (-wstar)
      rw [h0_eq, h2_eq]
      have harg : -(-w₀) * 1 = -w₀ * (-1) := by ring
      rw [harg]
    obtain ⟨htend_flip, hrate_flip⟩ :=
      one_dim_convergence_nonneg hℓ hn hy hx_flip hmin_flip (neg_pos.2 hwstar_neg).le
        hη_pos hη_le_flip (-w₀)
    refine ⟨?_, fun hη_eq ↦ ?_⟩
    · have hneg_tend : Tendsto (fun t : ℕ ↦ -gdIterate1D L_flip η t (-w₀)) atTop (𝓝 (-(-wstar))) :=
        htend_flip.neg
      rw [neg_neg] at hneg_tend
      refine hneg_tend.congr fun t ↦ ?_
      rw [hiter_flip, neg_neg]
    · have hη_eq_flip : η = (deriv (deriv L_flip) (-wstar))⁻¹ := by
        simpa [hderiv2_flip (-wstar)] using hη_eq
      obtain ⟨ρ, hρ0, hρ1, hcontr⟩ := hrate_flip hη_eq_flip
      refine ⟨ρ, hρ0, hρ1, fun t ht ↦ ?_⟩
      rw [← hthresh_flip] at ht
      have h := hcontr t ht
      rw [hiter_flip, hiter_flip] at h
      have hsq1 : (-gdIterate1D L η (t + 1) w₀ - -wstar) ^ 2 =
          (gdIterate1D L η (t + 1) w₀ - wstar) ^ 2 := by ring
      have hsq2 : (-gdIterate1D L η t w₀ - -wstar) ^ 2 =
          (gdIterate1D L η t w₀ - wstar) ^ 2 := by ring
      rwa [hsq1, hsq2] at h
  · exact one_dim_convergence_nonneg hℓ hn hy hx hmin hwstar_nn hη_pos hη_le w₀

end OneDimConvergence

end Papers.arxiv_2406_05033
