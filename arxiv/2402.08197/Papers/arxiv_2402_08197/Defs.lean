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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.Floor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Piecewise-Constant and Smoothed Delay Differential Equations

Core nonlinearities (`f₀`, `fDelta`, `fParam`), periodic coefficients (`a₀`, `aDelta`,
`aParam`), one-period return-map quantities (`slopeM`, `shiftB`, `returnMap`, `fixedHeight`,
`firstZero`, `valAtP1`, `valAtPeak`, `valAtPeriod`, `smoothedShiftB`, `smoothedReturnMap`,
`smoothedFixedHeight`), and parameter admissibility conditions (`IsPositiveParams`,
`ShapeAdmissible`, `FixedShapeAdmissible`) for $x'(t) = a(t) f(x(t - 1))$.

## Main declarations

* Nonlinearities: `Papers.arxiv_2402_08197.f₀`, `Papers.arxiv_2402_08197.f₀_of_pos`,
  `Papers.arxiv_2402_08197.f₀_of_neg`, `Papers.arxiv_2402_08197.fDelta`,
  `Papers.arxiv_2402_08197.fParam`.
* Periodic coefficients: `Papers.arxiv_2402_08197.a₀`, `Papers.arxiv_2402_08197.a₀_eq_or`,
  `Papers.arxiv_2402_08197.aDelta`, `Papers.arxiv_2402_08197.aParam`.
* Return-map quantities: `Papers.arxiv_2402_08197.slopeM`,
  `Papers.arxiv_2402_08197.shiftB`, `Papers.arxiv_2402_08197.returnMap`,
  `Papers.arxiv_2402_08197.fixedHeight`, `Papers.arxiv_2402_08197.firstZero`,
  `Papers.arxiv_2402_08197.valAtP1`, `Papers.arxiv_2402_08197.valAtPeak`,
  `Papers.arxiv_2402_08197.valAtPeriod`, `Papers.arxiv_2402_08197.smoothedShiftB`,
  `Papers.arxiv_2402_08197.smoothedReturnMap`,
  `Papers.arxiv_2402_08197.smoothedFixedHeight`.
* Parameter conditions: `Papers.arxiv_2402_08197.IsPositiveParams`,
  `Papers.arxiv_2402_08197.ShapeAdmissible`,
  `Papers.arxiv_2402_08197.FixedShapeAdmissible`.

## Source correspondence

* `main.tex` (`arXiv:2402.08197`):
  * Section `\label{Intro}` (lines 96--98): negative-feedback property `mul_f₀_neg`,
    `mul_fDelta_neg`.
  * Section `\label{Prelim}`, equation `\label{DDE_COEF}` (lines 124--134): `f₀`, `a₀`,
    `IsPositiveParams`.
  * Subsection `\label{ExplicitPS}`, equations `\label{b}` and `\label{h}` (lines 162--197):
    `firstZero`, `valAtP1`, `valAtPeak`, `valAtPeriod`, `slopeM`, `shiftB`, `returnMap`,
    `fixedHeight`, `ShapeAdmissible`, and `FixedShapeAdmissible`.
  * Subsection `\label{Smooth}`, equations `\label{f_d}` and `\label{A0d}` (lines 225--243):
    `fDelta`, `aDelta`, `fParam`, `aParam`, `smoothedShiftB`, `smoothedReturnMap`,
    `smoothedFixedHeight`.

## Formalization Notes

* Equation `\label{A0d}` (`main.tex:240`) prints `t - (p₂ - δ)` instead of `t - (p₁ + p₂ - δ)`
  in the fifth branch on `[p₁ + p₂ - δ, p₁ + p₂ + δ]`, and line 241 refers to periodic extension
  outside `[0, p₁ + p₂)` while the first branch starts at `-δ`. `aDelta` formalizes the unique
  continuous `(p₁ + p₂)`-periodic extension matching the first four branches on
  `[-δ, p₁ + p₂ - δ)` and the repaired fifth branch on `[p₁ + p₂ - δ, p₁ + p₂ + δ]`.
-/

public section

namespace Papers.arxiv_2402_08197

open Filter Set

/-! ### 1. Piece-Wise Constant and Smoothed Nonlinearities -/

section Nonlinearities

/-- The piecewise-constant negative-feedback nonlinearity $f_0(x) = -\mathrm{sign}(x)$. -/
noncomputable def f₀ (x : ℝ) : ℝ := -Real.sign x

/-- Definitional unfolding of `f₀`. -/
theorem f₀_def : f₀ = fun x ↦ -Real.sign x := by
  unfold f₀; rfl

/-- Pointwise evaluation of `f₀`. -/
theorem f₀_apply (x : ℝ) : f₀ x = -Real.sign x := by
  unfold f₀; rfl

/-- `f₀` vanishes at `0`. -/
@[simp]
theorem f₀_zero : f₀ 0 = 0 := by
  rw [f₀_apply]; simp

/-- `f₀` equals `-1` on positive inputs. -/
theorem f₀_of_pos {x : ℝ} (hx : 0 < x) : f₀ x = -1 := by
  rw [f₀_apply, Real.sign_of_pos hx]

/-- `f₀` equals `1` on negative inputs. -/
theorem f₀_of_neg {x : ℝ} (hx : x < 0) : f₀ x = 1 := by
  rw [f₀_apply, Real.sign_of_neg hx]; norm_num

/-- `f₀` is an odd function. -/
@[simp]
theorem f₀_neg (x : ℝ) : f₀ (-x) = -f₀ x := by
  rw [f₀_apply, f₀_apply, Real.sign_neg]

/-- `f₀` satisfies the negative-feedback inequality `x * f₀ x < 0` for all `x ≠ 0`. -/
theorem mul_f₀_neg {x : ℝ} (hx : x ≠ 0) : x * f₀ x < 0 := by
  have h : 0 < Real.sign x * x := Real.sign_mul_pos_of_ne_zero x hx
  rw [f₀_apply]
  linarith

/-- `|f₀ x| ≤ 1` for all `x`. -/
theorem abs_f₀_le_one (x : ℝ) : |f₀ x| ≤ 1 := by
  rw [f₀_apply, abs_neg]
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- `f₀` is Borel measurable. -/
theorem measurable_f₀ : Measurable f₀ := by
  have h : f₀ = fun x ↦ if 0 < x then (-1 : ℝ) else if x < 0 then 1 else 0 := by
    funext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [f₀_of_neg hx]; simp [hx, hx.not_gt]
    · simp
    · rw [f₀_of_pos hx]; simp [hx]
  rw [h]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- The continuous piecewise-affine smoothed nonlinearity $f_\delta(x)$ for $\delta > 0$. -/
noncomputable def fDelta (δ x : ℝ) : ℝ :=
  if x ≤ -δ then 1 else if δ ≤ x then -1 else -(1 / δ) * x

/-- Definitional unfolding of `fDelta`. -/
theorem fDelta_def (δ : ℝ) :
    fDelta δ = fun x ↦ if x ≤ -δ then 1 else if δ ≤ x then -1 else -(1 / δ) * x := by
  unfold fDelta; rfl

/-- Pointwise evaluation of `fDelta`. -/
theorem fDelta_apply (δ x : ℝ) :
    fDelta δ x = if x ≤ -δ then 1 else if δ ≤ x then -1 else -(1 / δ) * x := by
  unfold fDelta; rfl

/-- `fDelta δ` equals `1` when `x ≤ -δ`. -/
theorem fDelta_of_le_neg {δ x : ℝ} (hx : x ≤ -δ) : fDelta δ x = 1 := by
  rw [fDelta_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `fDelta δ` equals `-1` when `0 < δ` and `δ ≤ x`. -/
theorem fDelta_of_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) : fDelta δ x = -1 := by
  rw [fDelta_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `fDelta δ` equals `-(1 / δ) * x` on `[-δ, δ]` when `0 < δ`. -/
theorem fDelta_of_mem_Icc {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (-δ) δ) :
    fDelta δ x = -(1 / δ) * x := by
  rcases eq_or_lt_of_le hx.1 with rfl | h1
  · rw [fDelta_of_le_neg le_rfl]; field_simp
  · rcases eq_or_lt_of_le hx.2 with rfl | h2
    · rw [fDelta_of_ge hδ le_rfl]; field_simp
    · rw [fDelta_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1.not_ge)]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h h2.not_ge

/-- `fDelta δ` vanishes at `0` when `0 < δ`. -/
@[simp]
theorem fDelta_zero {δ : ℝ} (hδ : 0 < δ) : fDelta δ 0 = 0 := by
  rw [fDelta_of_mem_Icc hδ ⟨by linarith, hδ.le⟩, mul_zero]

/-- `fDelta δ` is an odd function for `0 < δ`. -/
theorem fDelta_neg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : fDelta δ (-x) = -fDelta δ x := by
  rcases le_or_gt x (-δ) with hx1 | hx1
  · rw [fDelta_of_le_neg hx1, fDelta_of_ge hδ (by linarith)]
  · rcases le_or_gt δ x with hx2 | hx2
    · rw [fDelta_of_ge hδ hx2, fDelta_of_le_neg (by linarith)]; norm_num
    · rw [fDelta_of_mem_Icc hδ ⟨hx1.le, hx2.le⟩,
        fDelta_of_mem_Icc hδ ⟨by linarith, by linarith⟩]
      ring

/-- `fDelta δ` satisfies the negative-feedback inequality `x * fDelta δ x < 0` for `0 < δ` and
`x ≠ 0`. -/
theorem mul_fDelta_neg {δ x : ℝ} (hδ : 0 < δ) (hx : x ≠ 0) : x * fDelta δ x < 0 := by
  rcases le_or_gt x (-δ) with h1 | h1
  · rw [fDelta_of_le_neg h1]; linarith
  · rcases le_or_gt δ x with h2 | h2
    · rw [fDelta_of_ge hδ h2]; linarith
    · rw [fDelta_of_mem_Icc hδ ⟨h1.le, h2.le⟩]
      have hsq : 0 < x * x := mul_self_pos.mpr hx
      have hd : 0 < 1 / δ := one_div_pos.mpr hδ
      nlinarith

/-- `|fDelta δ x| ≤ 1` when `0 < δ`. -/
theorem abs_fDelta_le_one {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |fDelta δ x| ≤ 1 := by
  rcases le_or_gt x (-δ) with h1 | h1
  · rw [fDelta_of_le_neg h1]; norm_num
  · rcases le_or_gt δ x with h2 | h2
    · rw [fDelta_of_ge hδ h2]; norm_num
    · rw [fDelta_of_mem_Icc hδ ⟨h1.le, h2.le⟩, abs_mul, abs_neg,
        abs_of_pos (one_div_pos.mpr hδ)]
      have habs : |x| ≤ δ := abs_le.mpr ⟨h1.le, h2.le⟩
      calc (1 / δ) * |x| ≤ (1 / δ) * δ := by gcongr
        _ = 1 := by field_simp

/-- `fDelta δ` is continuous on `ℝ` for `0 < δ`. -/
theorem continuous_fDelta {δ : ℝ} (hδ : 0 < δ) : Continuous (fDelta δ) := by
  have h1 : ContinuousOn (fDelta δ) (Iic (-δ)) :=
    continuousOn_const.congr fun x hx ↦ fDelta_of_le_neg hx
  have h2 : ContinuousOn (fDelta δ) (Icc (-δ) δ) :=
    (continuous_const.mul continuous_id).continuousOn.congr fun x hx ↦ fDelta_of_mem_Icc hδ hx
  have h3 : ContinuousOn (fDelta δ) (Ici δ) :=
    continuousOn_const.congr fun x hx ↦ fDelta_of_ge hδ hx
  have h12 : ContinuousOn (fDelta δ) (Iic δ) := by
    have hunion : Iic δ = Iic (-δ) ∪ Icc (-δ) δ := by
      ext x
      simp only [mem_Iic, mem_union, mem_Icc]
      constructor
      · intro hx
        rcases le_total x (-δ) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hx⟩
      · intro hx
        rcases hx with h | h
        · linarith
        · exact h.2
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have hall : (univ : Set ℝ) = Iic δ ∪ Ici δ := by
    ext x
    simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]
    exact le_total x δ
  rw [continuousOn_univ.symm, hall]
  exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici

/-- `fDelta δ` is Borel measurable for `0 < δ`. -/
theorem measurable_fDelta {δ : ℝ} (hδ : 0 < δ) : Measurable (fDelta δ) :=
  (continuous_fDelta hδ).measurable

/-- Unified family of nonlinearities `f_δ`, equal to `f₀` at `δ = 0` and `fDelta δ` for
`δ > 0`. -/
noncomputable def fParam (δ x : ℝ) : ℝ :=
  if δ = 0 then f₀ x else fDelta δ x

/-- Definitional unfolding of `fParam`. -/
theorem fParam_def (δ : ℝ) :
    fParam δ = fun x ↦ if δ = 0 then f₀ x else fDelta δ x := by
  unfold fParam; rfl

/-- Pointwise evaluation of `fParam`. -/
theorem fParam_apply (δ x : ℝ) :
    fParam δ x = if δ = 0 then f₀ x else fDelta δ x := by
  unfold fParam; rfl

/-- At `δ = 0`, `fParam 0 = f₀`. -/
@[simp]
theorem fParam_zero (x : ℝ) : fParam 0 x = f₀ x := by
  rw [fParam_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- For `δ ≠ 0`, `fParam δ = fDelta δ`. -/
theorem fParam_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (x : ℝ) : fParam δ x = fDelta δ x := by
  rw [fParam_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hδ

/-- `fParam δ` is odd for every `δ ≥ 0`. -/
theorem fParam_neg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : fParam δ (-x) = -fParam δ x := by
  rcases eq_or_lt_of_le hδ with rfl | hpos
  · simp
  · rw [fParam_of_ne_zero hpos.ne', fParam_of_ne_zero hpos.ne', fDelta_neg hpos]

/-- `|fParam δ x| ≤ 1` for every `δ ≥ 0`. -/
theorem abs_fParam_le_one {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : |fParam δ x| ≤ 1 := by
  rcases eq_or_lt_of_le hδ with rfl | hpos
  · rw [fParam_zero]; exact abs_f₀_le_one x
  · rw [fParam_of_ne_zero hpos.ne']; exact abs_fDelta_le_one hpos x

/-- `fParam δ` is Borel measurable for every `δ ≥ 0`. -/
theorem measurable_fParam {δ : ℝ} (hδ : 0 ≤ δ) : Measurable (fParam δ) := by
  rcases eq_or_lt_of_le hδ with rfl | hpos
  · have h : fParam 0 = f₀ := funext fParam_zero
    rw [h]
    exact measurable_f₀
  · have h : fParam δ = fDelta δ := funext fun x ↦ fParam_of_ne_zero hpos.ne' x
    rw [h]
    exact measurable_fDelta hpos

end Nonlinearities

/-! ### 2. Piece-Wise Constant and Smoothed Periodic Coefficients -/

section Coefficients

private lemma rem_add_period_of_ne_zero {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    (t + T) - T * (⌊(t + T) / T⌋ : ℝ) = t - T * (⌊t / T⌋ : ℝ) := by
  have hdiv : (t + T) / T = t / T + (1 : ℤ) := by
    push_cast
    field_simp
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

private lemma rem_mem_Ico {T : ℝ} (hT : 0 < T) (t : ℝ) :
    t - T * (⌊t / T⌋ : ℝ) ∈ Ico 0 T := by
  constructor
  · have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : T * (⌊t / T⌋ : ℝ) ≤ t := by rwa [le_div_iff₀' hT] at h1
    linarith
  · have h1 : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have h2 : t < T * ((⌊t / T⌋ : ℝ) + 1) := by rwa [div_lt_iff₀' hT] at h1
    linarith

private lemma floor_div_eq_zero_of_mem_Ico {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ico 0 T) :
    ⌊t / T⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by simp [div_nonneg ht.1 hT.le], by simp [(div_lt_one hT).mpr ht.2]⟩

private lemma measurable_floor_div (T : ℝ) : Measurable (fun t : ℝ ↦ (⌊t / T⌋ : ℝ)) :=
  measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const T))

/-- The `(p₁ + p₂)`-periodic piecewise-constant coefficient `a₀(t)` taking value `a₁` on
`[0, p₁)` and `a₂` on `[p₁, p₁ + p₂)`. -/
noncomputable def a₀ (a₁ a₂ p₁ p₂ t : ℝ) : ℝ :=
  if t - (p₁ + p₂) * (⌊t / (p₁ + p₂)⌋ : ℝ) < p₁ then a₁ else a₂

/-- Definitional unfolding of `a₀`. -/
theorem a₀_def (a₁ a₂ p₁ p₂ : ℝ) :
    a₀ a₁ a₂ p₁ p₂ = fun t ↦ if t - (p₁ + p₂) * (⌊t / (p₁ + p₂)⌋ : ℝ) < p₁ then a₁ else a₂ := by
  unfold a₀; rfl

/-- Pointwise evaluation of `a₀`. -/
theorem a₀_apply (a₁ a₂ p₁ p₂ t : ℝ) :
    a₀ a₁ a₂ p₁ p₂ t = if t - (p₁ + p₂) * (⌊t / (p₁ + p₂)⌋ : ℝ) < p₁ then a₁ else a₂ := by
  unfold a₀; rfl

/-- `a₀` is periodic with period `p₁ + p₂` whenever `p₁ + p₂ ≠ 0`. -/
theorem periodic_a₀ {a₁ a₂ p₁ p₂ : ℝ} (hT : p₁ + p₂ ≠ 0) :
    Function.Periodic (a₀ a₁ a₂ p₁ p₂) (p₁ + p₂) := fun t ↦ by
  simp only [a₀_apply, rem_add_period_of_ne_zero hT t]

/-- On `[0, p₁)` with `0 < p₁ + p₂` and `0 ≤ p₂`, `a₀` evaluates to `a₁`. -/
theorem a₀_of_mem_Ico_left {a₁ a₂ p₁ p₂ t : ℝ} (hp₂ : 0 ≤ p₂) (hT : 0 < p₁ + p₂)
    (ht : t ∈ Ico 0 p₁) : a₀ a₁ a₂ p₁ p₂ t = a₁ := by
  have htT : t ∈ Ico 0 (p₁ + p₂) := ⟨ht.1, lt_of_lt_of_le ht.2 (le_add_of_nonneg_right hp₂)⟩
  rw [a₀_apply, floor_div_eq_zero_of_mem_Ico hT htT]
  simp [ht.2]

/-- On `[p₁, p₁ + p₂)` with `0 ≤ p₁` and `0 < p₁ + p₂`, `a₀` evaluates to `a₂`. -/
theorem a₀_of_mem_Ico_right {a₁ a₂ p₁ p₂ t : ℝ} (hp₁ : 0 ≤ p₁) (hT : 0 < p₁ + p₂)
    (ht : t ∈ Ico p₁ (p₁ + p₂)) : a₀ a₁ a₂ p₁ p₂ t = a₂ := by
  have htT : t ∈ Ico 0 (p₁ + p₂) := ⟨hp₁.trans ht.1, ht.2⟩
  rw [a₀_apply, floor_div_eq_zero_of_mem_Ico hT htT]
  simp [not_lt.mpr ht.1]

/-- `a₀` takes only the values `a₁` or `a₂`. -/
theorem a₀_eq_or (a₁ a₂ p₁ p₂ t : ℝ) :
    a₀ a₁ a₂ p₁ p₂ t = a₁ ∨ a₀ a₁ a₂ p₁ p₂ t = a₂ := by
  rw [a₀_apply]; split_ifs <;> simp

/-- `|a₀ a₁ a₂ p₁ p₂ t| ≤ max |a₁| |a₂|` for all `t`. -/
theorem abs_a₀_le (a₁ a₂ p₁ p₂ t : ℝ) : |a₀ a₁ a₂ p₁ p₂ t| ≤ max |a₁| |a₂| := by
  rcases a₀_eq_or a₁ a₂ p₁ p₂ t with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- `a₀` is Borel measurable. -/
theorem measurable_a₀ (a₁ a₂ p₁ p₂ : ℝ) : Measurable (a₀ a₁ a₂ p₁ p₂) := by
  have hm : Measurable (fun t : ℝ ↦ t - (p₁ + p₂) * (⌊t / (p₁ + p₂)⌋ : ℝ)) :=
    measurable_id.sub ((measurable_floor_div (p₁ + p₂)).const_mul (p₁ + p₂))
  have hdef : a₀ a₁ a₂ p₁ p₂ =
      fun t ↦ if t - (p₁ + p₂) * (⌊t / (p₁ + p₂)⌋ : ℝ) < p₁ then a₁ else a₂ :=
    a₀_def a₁ a₂ p₁ p₂
  rw [hdef]
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

/-- The continuous `(p₁ + p₂)`-periodic smoothed coefficient `a_δ(t)` extending the piecewise
affine transitions around `0`, `p₁`, and `p₁ + p₂`. -/
noncomputable def aDelta (a₁ a₂ p₁ p₂ δ t : ℝ) : ℝ :=
  let T := p₁ + p₂
  let u := t - T * (⌊(t + δ) / T⌋ : ℝ)
  if u ≤ δ then a₂ + (a₁ - a₂) / (2 * δ) * (u + δ)
  else if u < p₁ - δ then a₁
  else if u ≤ p₁ + δ then a₁ + (a₂ - a₁) / (2 * δ) * (u - (p₁ - δ))
  else a₂

/-- Definitional unfolding of `aDelta`. -/
theorem aDelta_def (a₁ a₂ p₁ p₂ δ : ℝ) :
    aDelta a₁ a₂ p₁ p₂ δ = fun t ↦
      let T := p₁ + p₂
      let u := t - T * (⌊(t + δ) / T⌋ : ℝ)
      if u ≤ δ then a₂ + (a₁ - a₂) / (2 * δ) * (u + δ)
      else if u < p₁ - δ then a₁
      else if u ≤ p₁ + δ then a₁ + (a₂ - a₁) / (2 * δ) * (u - (p₁ - δ))
      else a₂ := by
  unfold aDelta; rfl

/-- Pointwise evaluation of `aDelta`. -/
theorem aDelta_apply (a₁ a₂ p₁ p₂ δ t : ℝ) :
    aDelta a₁ a₂ p₁ p₂ δ t =
      let T := p₁ + p₂
      let u := t - T * (⌊(t + δ) / T⌋ : ℝ)
      if u ≤ δ then a₂ + (a₁ - a₂) / (2 * δ) * (u + δ)
      else if u < p₁ - δ then a₁
      else if u ≤ p₁ + δ then a₁ + (a₂ - a₁) / (2 * δ) * (u - (p₁ - δ))
      else a₂ := by
  unfold aDelta; rfl

private lemma shifted_rem_add_period {T : ℝ} (hT : T ≠ 0) (δ t : ℝ) :
    (t + T) - T * (⌊((t + T) + δ) / T⌋ : ℝ) = t - T * (⌊(t + δ) / T⌋ : ℝ) := by
  have h1 : (t + T + δ) / T = (t + δ) / T + (1 : ℤ) := by
    push_cast
    field_simp
    ring
  rw [h1, Int.floor_add_intCast]
  push_cast
  ring

/-- `aDelta` is periodic with period `p₁ + p₂` whenever `p₁ + p₂ ≠ 0`. -/
theorem periodic_aDelta {a₁ a₂ p₁ p₂ : ℝ} (hT : p₁ + p₂ ≠ 0) (δ : ℝ) :
    Function.Periodic (aDelta a₁ a₂ p₁ p₂ δ) (p₁ + p₂) := fun t ↦ by
  simp only [aDelta_apply, shifted_rem_add_period hT δ t]

private lemma floor_shifted_eq_zero {T δ t : ℝ} (hT : 0 < T) (ht1 : -δ ≤ t) (ht2 : t < T - δ) :
    ⌊(t + δ) / T⌋ = 0 :=
  floor_div_eq_zero_of_mem_Ico hT ⟨by linarith, by linarith⟩

private lemma floor_shifted_eq_one {T δ t : ℝ} (hT : 0 < T) (ht1 : T - δ ≤ t)
    (ht2 : t < 2 * T - δ) : ⌊(t + δ) / T⌋ = 1 := by
  rw [Int.floor_eq_iff]
  norm_num
  exact ⟨(le_div_iff₀ hT).mpr (by linarith), (div_lt_iff₀ hT).mpr (by linarith)⟩

/-- Branch 1 of `aDelta`: on `[-δ, δ]` (when `2 * δ < p₁ + p₂`), `aDelta` interpolates linearly
from `a₂` to `a₁`. -/
theorem aDelta_of_mem_Icc_zero {a₁ a₂ p₁ p₂ δ t : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < p₁ + p₂)
    (ht : t ∈ Icc (-δ) δ) :
    aDelta a₁ a₂ p₁ p₂ δ t = a₂ + (a₁ - a₂) / (2 * δ) * (t + δ) := by
  have hT : 0 < p₁ + p₂ := by linarith
  have hfl : ⌊(t + δ) / (p₁ + p₂)⌋ = 0 :=
    floor_shifted_eq_zero hT ht.1 (by linarith [ht.2])
  rw [aDelta_apply]; dsimp only
  rw [hfl]
  simp [ht.2]

/-- Branch 2 of `aDelta`: on `[δ, p₁ - δ]` (when `2 * δ < p₁` and `0 < p₂`), `aDelta` equals
`a₁`. -/
theorem aDelta_of_mem_Icc_left {a₁ a₂ p₁ p₂ δ t : ℝ} (hδ : 0 < δ) (hp₁ : 2 * δ < p₁)
    (hp₂ : 0 < p₂) (ht : t ∈ Icc δ (p₁ - δ)) :
    aDelta a₁ a₂ p₁ p₂ δ t = a₁ := by
  have hT : 0 < p₁ + p₂ := by linarith
  have hfl : ⌊(t + δ) / (p₁ + p₂)⌋ = 0 :=
    floor_shifted_eq_zero hT (by linarith [ht.1]) (by linarith [ht.2])
  rw [aDelta_apply]; dsimp only
  rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero]
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; field_simp; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : p₁ - δ ≤ p₁ + δ) h]
      ring
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h

/-- Branch 3 of `aDelta`: on `[p₁ - δ, p₁ + δ]` (when `2 * δ < p₁` and `2 * δ < p₂`),
`aDelta` interpolates linearly from `a₁` to `a₂`. -/
theorem aDelta_of_mem_Icc_mid {a₁ a₂ p₁ p₂ δ t : ℝ} (hδ : 0 < δ) (hp₁ : 2 * δ < p₁)
    (hp₂ : 2 * δ < p₂) (ht : t ∈ Icc (p₁ - δ) (p₁ + δ)) :
    aDelta a₁ a₂ p₁ p₂ δ t = a₁ + (a₂ - a₁) / (2 * δ) * (t - (p₁ - δ)) := by
  have hT : 0 < p₁ + p₂ := by linarith
  have hfl : ⌊(t + δ) / (p₁ + p₂)⌋ = 0 :=
    floor_shifted_eq_zero hT (by linarith [ht.1]) (by linarith [ht.2])
  rw [aDelta_apply]; dsimp only
  rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero]
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith [ht.1]]
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith [ht.1]]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h

/-- Branch 4 of `aDelta`: on `[p₁ + δ, p₁ + p₂ - δ]` (when `2 * δ < p₁` and `2 * δ < p₂`),
`aDelta` equals `a₂`. -/
theorem aDelta_of_mem_Icc_right {a₁ a₂ p₁ p₂ δ t : ℝ} (hδ : 0 < δ) (hp₁ : 2 * δ < p₁)
    (hp₂ : 2 * δ < p₂) (ht : t ∈ Icc (p₁ + δ) (p₁ + p₂ - δ)) :
    aDelta a₁ a₂ p₁ p₂ δ t = a₂ := by
  have hT : 0 < p₁ + p₂ := by linarith
  rcases eq_or_lt_of_le ht.2 with rfl | hlt2
  · rw [aDelta_apply]; dsimp only
    rw [floor_shifted_eq_one hT le_rfl (by linarith)]
    simp only [Int.cast_one, mul_one]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : p₁ + p₂ - δ - (p₁ + p₂) ≤ δ) h]
    ring
  · have hfl : ⌊(t + δ) / (p₁ + p₂)⌋ = 0 :=
      floor_shifted_eq_zero hT (by linarith [ht.1]) hlt2
    rw [aDelta_apply]; dsimp only
    rw [hfl]; simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith [ht.1]]
    rw [ite_eq_right_iff.mpr fun h ↦ by linarith [ht.1]]
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; field_simp; ring
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt1.not_ge

/-- Branch 5 of `aDelta`: on `[p₁ + p₂ - δ, p₁ + p₂ + δ]` (when `2 * δ < p₁ + p₂`), `aDelta`
interpolates linearly from `a₂` to `a₁` via `t - (p₁ + p₂ - δ)`. -/
theorem aDelta_of_mem_Icc_end {a₁ a₂ p₁ p₂ δ t : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < p₁ + p₂)
    (ht : t ∈ Icc (p₁ + p₂ - δ) (p₁ + p₂ + δ)) :
    aDelta a₁ a₂ p₁ p₂ δ t = a₂ + (a₁ - a₂) / (2 * δ) * (t - (p₁ + p₂ - δ)) := by
  have hT : p₁ + p₂ ≠ 0 := by linarith
  have hper := periodic_aDelta (a₁ := a₁) (a₂ := a₂) hT δ (t - (p₁ + p₂))
  rw [sub_add_cancel] at hper
  rw [hper, aDelta_of_mem_Icc_zero hδ h2δ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring_nf

/-- `aDelta` is continuous on `ℝ` when `0 < δ`, `2 * δ < p₁`, `2 * δ < p₂`. -/
theorem continuous_aDelta {a₁ a₂ p₁ p₂ δ : ℝ} (hδ : 0 < δ) (hp₁ : 2 * δ < p₁)
    (hp₂ : 2 * δ < p₂) : Continuous (aDelta a₁ a₂ p₁ p₂ δ) := by
  have hT : 0 < p₁ + p₂ := by linarith
  have h2δ : 2 * δ < p₁ + p₂ := by linarith
  have hc0 : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc (-δ) δ) :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.add continuous_const))).continuousOn.congr
      fun t ht ↦ aDelta_of_mem_Icc_zero hδ h2δ ht
  have hc1 : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc δ (p₁ - δ)) :=
    continuousOn_const.congr fun t ht ↦ aDelta_of_mem_Icc_left hδ hp₁ (by linarith) ht
  have hc2 : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc (p₁ - δ) (p₁ + δ)) :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr
      fun t ht ↦ aDelta_of_mem_Icc_mid hδ hp₁ hp₂ ht
  have hc3 : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc (p₁ + δ) (p₁ + p₂ - δ)) :=
    continuousOn_const.congr fun t ht ↦ aDelta_of_mem_Icc_right hδ hp₁ hp₂ ht
  have hc4 : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc (p₁ + p₂ - δ) (p₁ + p₂ + δ)) :=
    (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.congr
      fun t ht ↦ aDelta_of_mem_Icc_end hδ h2δ ht
  have h01 : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc (-δ) (p₁ - δ)) := by
    rw [← Icc_union_Icc_eq_Icc (a := -δ) (b := δ) (c := p₁ - δ) (by linarith) (by linarith)]
    exact hc0.union_of_isClosed hc1 isClosed_Icc isClosed_Icc
  have h02 : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc (-δ) (p₁ + δ)) := by
    rw [← Icc_union_Icc_eq_Icc (a := -δ) (b := p₁ - δ) (c := p₁ + δ) (by linarith) (by linarith)]
    exact h01.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  have h03 : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc (-δ) (p₁ + p₂ - δ)) := by
    rw [← Icc_union_Icc_eq_Icc (a := -δ) (b := p₁ + δ) (c := p₁ + p₂ - δ)
      (by linarith) (by linarith)]
    exact h02.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
  have hbig : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ) (Icc (-δ) (p₁ + p₂ + δ)) := by
    rw [← Icc_union_Icc_eq_Icc (a := -δ) (b := p₁ + p₂ - δ) (c := p₁ + p₂ + δ)
      (by linarith) (by linarith)]
    exact h03.union_of_isClosed hc4 isClosed_Icc isClosed_Icc
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let T := p₁ + p₂
  let n : ℤ := ⌊t / T⌋
  have hrem := rem_mem_Ico hT t
  have hshift : ContinuousOn (aDelta a₁ a₂ p₁ p₂ δ)
      (Icc (T * n - δ) (T * n + T + δ)) := by
    have hcomp : ContinuousOn (fun s : ℝ ↦ aDelta a₁ a₂ p₁ p₂ δ (s - T * n))
        (Icc (T * n - δ) (T * n + T + δ)) :=
      hbig.comp (continuous_sub_right (T * (n : ℝ))).continuousOn fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine hcomp.congr fun s _ ↦ ?_
    have hper := (periodic_aDelta (a₁ := a₁) (a₂ := a₂) hT.ne' δ).int_mul n (s - T * n)
    simpa [T, mul_comm (n : ℝ) T, sub_add_cancel] using hper
  exact hshift.continuousAt (Icc_mem_nhds (by linarith [hrem.1]) (by linarith [hrem.2]))

/-- `aDelta` is Borel measurable when `0 < δ`, `2 * δ < p₁`, `2 * δ < p₂`. -/
theorem measurable_aDelta {a₁ a₂ p₁ p₂ δ : ℝ} (hδ : 0 < δ) (hp₁ : 2 * δ < p₁)
    (hp₂ : 2 * δ < p₂) : Measurable (aDelta a₁ a₂ p₁ p₂ δ) :=
  (continuous_aDelta hδ hp₁ hp₂).measurable

/-- Pointwise bounds `a₂ ≤ aDelta a₁ a₂ p₁ p₂ δ t ≤ a₁` when `a₂ ≤ a₁`, `0 < δ`, `2 * δ < p₁`,
`2 * δ < p₂`. -/
theorem aDelta_mem_Icc {a₁ a₂ p₁ p₂ δ : ℝ} (ha : a₂ ≤ a₁) (hδ : 0 < δ)
    (hp₁ : 2 * δ < p₁) (hp₂ : 2 * δ < p₂) (t : ℝ) :
    aDelta a₁ a₂ p₁ p₂ δ t ∈ Icc a₂ a₁ := by
  have hT : 0 < p₁ + p₂ := by linarith
  have hfl := rem_mem_Ico hT (t + δ)
  let u := t - (p₁ + p₂) * (⌊(t + δ) / (p₁ + p₂)⌋ : ℝ)
  have hu1 : -δ ≤ u := by dsimp [u]; linarith [hfl.1]
  have hu2 : u < p₁ + p₂ - δ := by dsimp [u]; linarith [hfl.2]
  rw [aDelta_apply]; dsimp only
  change (if u ≤ δ then a₂ + (a₁ - a₂) / (2 * δ) * (u + δ)
    else if u < p₁ - δ then a₁
    else if u ≤ p₁ + δ then a₁ + (a₂ - a₁) / (2 * δ) * (u - (p₁ - δ))
    else a₂) ∈ Icc a₂ a₁
  split_ifs with h1 h2 h3
  · have hq0 : 0 ≤ (u + δ) / (2 * δ) := div_nonneg (by linarith) (by linarith)
    have hq1 : (u + δ) / (2 * δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hid : a₂ + (a₁ - a₂) / (2 * δ) * (u + δ) =
        a₂ + (a₁ - a₂) * ((u + δ) / (2 * δ)) := by ring
    rw [hid]
    exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨ha, le_rfl⟩
  · have hq0 : 0 ≤ (u - (p₁ - δ)) / (2 * δ) := div_nonneg (by linarith) (by linarith)
    have hq1 : (u - (p₁ - δ)) / (2 * δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hid : a₁ + (a₂ - a₁) / (2 * δ) * (u - (p₁ - δ)) =
        a₁ - (a₁ - a₂) * ((u - (p₁ - δ)) / (2 * δ)) := by ring
    rw [hid]
    exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨le_rfl, ha⟩

/-- Pointwise bound `|aDelta a₁ a₂ p₁ p₂ δ t| ≤ max |a₁| |a₂|`. -/
theorem abs_aDelta_le {a₁ a₂ p₁ p₂ δ : ℝ} (ha : a₂ ≤ a₁) (hδ : 0 < δ)
    (hp₁ : 2 * δ < p₁) (hp₂ : 2 * δ < p₂) (t : ℝ) :
    |aDelta a₁ a₂ p₁ p₂ δ t| ≤ max |a₁| |a₂| := by
  have hmem := aDelta_mem_Icc ha hδ hp₁ hp₂ t
  exact abs_le.mpr ⟨by linarith [hmem.1, neg_abs_le a₂, le_max_right |a₁| |a₂|],
    by linarith [hmem.2, le_abs_self a₁, le_max_left |a₁| |a₂|]⟩

/-- Unified family of periodic coefficients `a_δ`, equal to `a₀` at `δ = 0` and `aDelta` for
`δ > 0`. -/
noncomputable def aParam (a₁ a₂ p₁ p₂ δ t : ℝ) : ℝ :=
  if δ = 0 then a₀ a₁ a₂ p₁ p₂ t else aDelta a₁ a₂ p₁ p₂ δ t

/-- Definitional unfolding of `aParam`. -/
theorem aParam_def (a₁ a₂ p₁ p₂ δ : ℝ) :
    aParam a₁ a₂ p₁ p₂ δ =
      fun t ↦ if δ = 0 then a₀ a₁ a₂ p₁ p₂ t else aDelta a₁ a₂ p₁ p₂ δ t := by
  unfold aParam; rfl

/-- Pointwise evaluation of `aParam`. -/
theorem aParam_apply (a₁ a₂ p₁ p₂ δ t : ℝ) :
    aParam a₁ a₂ p₁ p₂ δ t =
      if δ = 0 then a₀ a₁ a₂ p₁ p₂ t else aDelta a₁ a₂ p₁ p₂ δ t := by
  unfold aParam; rfl

/-- At `δ = 0`, `aParam ... 0 = a₀`. -/
@[simp]
theorem aParam_zero (a₁ a₂ p₁ p₂ t : ℝ) : aParam a₁ a₂ p₁ p₂ 0 t = a₀ a₁ a₂ p₁ p₂ t := by
  rw [aParam_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- For `δ ≠ 0`, `aParam ... δ = aDelta ... δ`. -/
theorem aParam_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (a₁ a₂ p₁ p₂ t : ℝ) :
    aParam a₁ a₂ p₁ p₂ δ t = aDelta a₁ a₂ p₁ p₂ δ t := by
  rw [aParam_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hδ

/-- `aParam` is periodic with period `p₁ + p₂` whenever `p₁ + p₂ ≠ 0`. -/
theorem periodic_aParam {a₁ a₂ p₁ p₂ : ℝ} (hT : p₁ + p₂ ≠ 0) (δ : ℝ) :
    Function.Periodic (aParam a₁ a₂ p₁ p₂ δ) (p₁ + p₂) := fun t ↦ by
  by_cases hδ : δ = 0
  · subst hδ; simpa only [aParam_zero] using periodic_a₀ hT t
  · simp only [aParam_of_ne_zero hδ, periodic_aDelta hT δ t]

/-- `aParam` is Borel measurable for `δ = 0` or `0 < δ` with `2 * δ < p₁` and `2 * δ < p₂`. -/
theorem measurable_aParam {a₁ a₂ p₁ p₂ δ : ℝ} (hδ : δ = 0 ∨ (0 < δ ∧ 2 * δ < p₁ ∧ 2 * δ < p₂)) :
    Measurable (aParam a₁ a₂ p₁ p₂ δ) := by
  rcases hδ with rfl | ⟨hpos, hp₁, hp₂⟩
  · have h : aParam a₁ a₂ p₁ p₂ 0 = a₀ a₁ a₂ p₁ p₂ := funext fun t ↦ aParam_zero a₁ a₂ p₁ p₂ t
    rw [h]
    exact measurable_a₀ a₁ a₂ p₁ p₂
  · have h : aParam a₁ a₂ p₁ p₂ δ = aDelta a₁ a₂ p₁ p₂ δ :=
      funext fun t ↦ aParam_of_ne_zero hpos.ne' a₁ a₂ p₁ p₂ t
    rw [h]
    exact measurable_aDelta hpos hp₁ hp₂

/-- `|aParam a₁ a₂ p₁ p₂ δ t| ≤ max |a₁| |a₂|`. -/
theorem abs_aParam_le {a₁ a₂ p₁ p₂ δ : ℝ} (ha : a₂ ≤ a₁)
    (hδ : δ = 0 ∨ (0 < δ ∧ 2 * δ < p₁ ∧ 2 * δ < p₂)) (t : ℝ) :
    |aParam a₁ a₂ p₁ p₂ δ t| ≤ max |a₁| |a₂| := by
  rcases hδ with rfl | ⟨hpos, hp₁, hp₂⟩
  · rw [aParam_zero]; exact abs_a₀_le a₁ a₂ p₁ p₂ t
  · rw [aParam_of_ne_zero hpos.ne']; exact abs_aDelta_le ha hpos hp₁ hp₂ t

end Coefficients

/-! ### 3. Return-Map Algebra and Parameter Admissibility -/

section ReturnMap

/-- Slope $m = 2 \frac{a_2}{a_1} - 1$ of the one-period affine interval map $F(h) = m h + b$. -/
noncomputable def slopeM (a₁ a₂ : ℝ) : ℝ := 2 * (a₂ / a₁) - 1

/-- Definitional unfolding of `slopeM`. -/
theorem slopeM_def (a₁ a₂ : ℝ) : slopeM a₁ a₂ = 2 * (a₂ / a₁) - 1 := by
  unfold slopeM; rfl

/-- Pointwise evaluation of `slopeM`. -/
theorem slopeM_apply (a₁ a₂ : ℝ) : slopeM a₁ a₂ = 2 * (a₂ / a₁) - 1 := by
  unfold slopeM; rfl

/-- Shift $b = a_1 (p_1 - 2) + a_2 (6 - (2 p_1 + p_2))$ of the return map $F(h) = m h + b$. -/
def shiftB (a₁ a₂ p₁ p₂ : ℝ) : ℝ := a₁ * (p₁ - 2) + a₂ * (6 - (2 * p₁ + p₂))

/-- Definitional unfolding of `shiftB`. -/
theorem shiftB_def (a₁ a₂ p₁ p₂ : ℝ) :
    shiftB a₁ a₂ p₁ p₂ = a₁ * (p₁ - 2) + a₂ * (6 - (2 * p₁ + p₂)) := by
  unfold shiftB; rfl

/-- Pointwise evaluation of `shiftB`. -/
theorem shiftB_apply (a₁ a₂ p₁ p₂ : ℝ) :
    shiftB a₁ a₂ p₁ p₂ = a₁ * (p₁ - 2) + a₂ * (6 - (2 * p₁ + p₂)) := by
  unfold shiftB; rfl

/-- The one-period affine interval return map $F(h) = m h + b$. -/
noncomputable def returnMap (a₁ a₂ p₁ p₂ h : ℝ) : ℝ :=
  slopeM a₁ a₂ * h + shiftB a₁ a₂ p₁ p₂

/-- Definitional unfolding of `returnMap`. -/
theorem returnMap_def (a₁ a₂ p₁ p₂ : ℝ) :
    returnMap a₁ a₂ p₁ p₂ = fun h ↦ slopeM a₁ a₂ * h + shiftB a₁ a₂ p₁ p₂ := by
  unfold returnMap; rfl

/-- Pointwise evaluation of `returnMap`. -/
theorem returnMap_apply (a₁ a₂ p₁ p₂ h : ℝ) :
    returnMap a₁ a₂ p₁ p₂ h = slopeM a₁ a₂ * h + shiftB a₁ a₂ p₁ p₂ := by
  unfold returnMap; rfl

/-- Fixed point $h_* = \frac{a_1 [a_1(p_1 - 2) + a_2(6 - (2p_1 + p_2))]}{2(a_1 - a_2)}$ of $F$. -/
noncomputable def fixedHeight (a₁ a₂ p₁ p₂ : ℝ) : ℝ :=
  a₁ * shiftB a₁ a₂ p₁ p₂ / (2 * (a₁ - a₂))

/-- Definitional unfolding of `fixedHeight`. -/
theorem fixedHeight_def (a₁ a₂ p₁ p₂ : ℝ) :
    fixedHeight a₁ a₂ p₁ p₂ = a₁ * shiftB a₁ a₂ p₁ p₂ / (2 * (a₁ - a₂)) := by
  unfold fixedHeight; rfl

/-- Pointwise evaluation of `fixedHeight`. -/
theorem fixedHeight_apply (a₁ a₂ p₁ p₂ : ℝ) :
    fixedHeight a₁ a₂ p₁ p₂ = a₁ * shiftB a₁ a₂ p₁ p₂ / (2 * (a₁ - a₂)) := by
  unfold fixedHeight; rfl

/-- First positive zero $t_1 = h / a_1$. -/
noncomputable def firstZero (a₁ h : ℝ) : ℝ := h / a₁

/-- Definitional unfolding of `firstZero`. -/
theorem firstZero_def (a₁ : ℝ) : firstZero a₁ = fun h ↦ h / a₁ := by
  unfold firstZero; rfl

/-- Pointwise evaluation of `firstZero`. -/
theorem firstZero_apply (a₁ h : ℝ) : firstZero a₁ h = h / a₁ := by
  unfold firstZero; rfl

/-- Explicit value $x_1 = x(p_1) = -h + a_1 p_1 - 2 a_1$. -/
def valAtP1 (a₁ p₁ h : ℝ) : ℝ := -h + a₁ * p₁ - 2 * a₁

/-- Definitional unfolding of `valAtP1`. -/
theorem valAtP1_def (a₁ p₁ : ℝ) : valAtP1 a₁ p₁ = fun h ↦ -h + a₁ * p₁ - 2 * a₁ := by
  unfold valAtP1; rfl

/-- Pointwise evaluation of `valAtP1`. -/
theorem valAtP1_apply (a₁ p₁ h : ℝ) : valAtP1 a₁ p₁ h = -h + a₁ * p₁ - 2 * a₁ := by
  unfold valAtP1; rfl

/-- Explicit value $x_2 = x(t_1 + 3) = (a_2/a_1 - 1) h + a_1 p_1 - 2 a_1 + 3 a_2 - a_2 p_1$. -/
noncomputable def valAtPeak (a₁ a₂ p₁ h : ℝ) : ℝ :=
  (a₂ / a₁ - 1) * h + a₁ * p₁ - 2 * a₁ + 3 * a₂ - a₂ * p₁

/-- Definitional unfolding of `valAtPeak`. -/
theorem valAtPeak_def (a₁ a₂ p₁ : ℝ) :
    valAtPeak a₁ a₂ p₁ = fun h ↦ (a₂ / a₁ - 1) * h + a₁ * p₁ - 2 * a₁ + 3 * a₂ - a₂ * p₁ := by
  unfold valAtPeak; rfl

/-- Pointwise evaluation of `valAtPeak`. -/
theorem valAtPeak_apply (a₁ a₂ p₁ h : ℝ) :
    valAtPeak a₁ a₂ p₁ h = (a₂ / a₁ - 1) * h + a₁ * p₁ - 2 * a₁ + 3 * a₂ - a₂ * p₁ := by
  unfold valAtPeak; rfl

/-- Explicit value $x_3 = x(p_1 + p_2) = m h + b$. -/
noncomputable def valAtPeriod (a₁ a₂ p₁ p₂ h : ℝ) : ℝ :=
  returnMap a₁ a₂ p₁ p₂ h

/-- Definitional unfolding of `valAtPeriod`. -/
theorem valAtPeriod_def (a₁ a₂ p₁ p₂ : ℝ) :
    valAtPeriod a₁ a₂ p₁ p₂ = returnMap a₁ a₂ p₁ p₂ := by
  unfold valAtPeriod; rfl

/-- Pointwise evaluation of `valAtPeriod`. -/
theorem valAtPeriod_apply (a₁ a₂ p₁ p₂ h : ℝ) :
    valAtPeriod a₁ a₂ p₁ p₂ h = returnMap a₁ a₂ p₁ p₂ h := by
  unfold valAtPeriod; rfl

/-- Smoothed shift $b_\delta = b - \frac{(a_1 - a_2)^2}{2 a_1} \delta$. -/
noncomputable def smoothedShiftB (a₁ a₂ p₁ p₂ δ : ℝ) : ℝ :=
  shiftB a₁ a₂ p₁ p₂ - (a₁ - a₂) ^ 2 / (2 * a₁) * δ

/-- Definitional unfolding of `smoothedShiftB`. -/
theorem smoothedShiftB_def (a₁ a₂ p₁ p₂ δ : ℝ) :
    smoothedShiftB a₁ a₂ p₁ p₂ δ = shiftB a₁ a₂ p₁ p₂ - (a₁ - a₂) ^ 2 / (2 * a₁) * δ := by
  unfold smoothedShiftB; rfl

/-- Pointwise evaluation of `smoothedShiftB`. -/
theorem smoothedShiftB_apply (a₁ a₂ p₁ p₂ δ : ℝ) :
    smoothedShiftB a₁ a₂ p₁ p₂ δ = shiftB a₁ a₂ p₁ p₂ - (a₁ - a₂) ^ 2 / (2 * a₁) * δ := by
  unfold smoothedShiftB; rfl

/-- Smoothed one-period return map $\tilde{F}_\delta(h) = m h + b_\delta$. -/
noncomputable def smoothedReturnMap (a₁ a₂ p₁ p₂ δ h : ℝ) : ℝ :=
  slopeM a₁ a₂ * h + smoothedShiftB a₁ a₂ p₁ p₂ δ

/-- Definitional unfolding of `smoothedReturnMap`. -/
theorem smoothedReturnMap_def (a₁ a₂ p₁ p₂ δ : ℝ) :
    smoothedReturnMap a₁ a₂ p₁ p₂ δ =
      fun h ↦ slopeM a₁ a₂ * h + smoothedShiftB a₁ a₂ p₁ p₂ δ := by
  unfold smoothedReturnMap; rfl

/-- Pointwise evaluation of `smoothedReturnMap`. -/
theorem smoothedReturnMap_apply (a₁ a₂ p₁ p₂ δ h : ℝ) :
    smoothedReturnMap a₁ a₂ p₁ p₂ δ h = slopeM a₁ a₂ * h + smoothedShiftB a₁ a₂ p₁ p₂ δ := by
  unfold smoothedReturnMap; rfl

/-- Fixed point $h_*(\delta) = h_* - \frac{a_1 - a_2}{4}\delta$ of $\tilde{F}_\delta$. -/
noncomputable def smoothedFixedHeight (a₁ a₂ p₁ p₂ δ : ℝ) : ℝ :=
  fixedHeight a₁ a₂ p₁ p₂ - (a₁ - a₂) / 4 * δ

/-- Definitional unfolding of `smoothedFixedHeight`. -/
theorem smoothedFixedHeight_def (a₁ a₂ p₁ p₂ δ : ℝ) :
    smoothedFixedHeight a₁ a₂ p₁ p₂ δ = fixedHeight a₁ a₂ p₁ p₂ - (a₁ - a₂) / 4 * δ := by
  unfold smoothedFixedHeight; rfl

/-- Pointwise evaluation of `smoothedFixedHeight`. -/
theorem smoothedFixedHeight_apply (a₁ a₂ p₁ p₂ δ : ℝ) :
    smoothedFixedHeight a₁ a₂ p₁ p₂ δ = fixedHeight a₁ a₂ p₁ p₂ - (a₁ - a₂) / 4 * δ := by
  unfold smoothedFixedHeight; rfl

/-- `|slopeM a₁ a₂| < 1` whenever `0 < a₂ < a₁`. -/
theorem abs_slopeM_lt_one {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) (ha₁₂ : a₂ < a₁) :
    |slopeM a₁ a₂| < 1 := by
  have ha₁ : 0 < a₁ := ha₂.trans ha₁₂
  rw [slopeM_apply, abs_lt]
  have hpos : 0 < a₂ / a₁ := div_pos ha₂ ha₁
  have hlt : a₂ / a₁ < 1 := (div_lt_one ha₁).mpr ha₁₂
  constructor <;> linarith

/-- `fixedHeight` is a fixed point of `returnMap` when `a₁ ≠ 0` and `a₁ ≠ a₂`. -/
theorem returnMap_fixedHeight {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha : a₁ ≠ a₂) :
    returnMap a₁ a₂ p₁ p₂ (fixedHeight a₁ a₂ p₁ p₂) = fixedHeight a₁ a₂ p₁ p₂ := by
  have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha
  rw [returnMap_apply, slopeM_apply, fixedHeight_apply]
  field_simp
  ring

/-- `returnMap ... h - h_* = slopeM a₁ a₂ * (h - h_*)`. -/
theorem returnMap_sub_fixedHeight {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha : a₁ ≠ a₂) (h : ℝ) :
    returnMap a₁ a₂ p₁ p₂ h - fixedHeight a₁ a₂ p₁ p₂ =
      slopeM a₁ a₂ * (h - fixedHeight a₁ a₂ p₁ p₂) := by
  have hfix := returnMap_fixedHeight (p₁ := p₁) (p₂ := p₂) ha₁ ha
  have hdiff : returnMap a₁ a₂ p₁ p₂ h - returnMap a₁ a₂ p₁ p₂ (fixedHeight a₁ a₂ p₁ p₂) =
      slopeM a₁ a₂ * (h - fixedHeight a₁ a₂ p₁ p₂) := by
    rw [returnMap_apply, returnMap_apply]; ring
  rwa [hfix] at hdiff

/-- `smoothedFixedHeight` is a fixed point of `smoothedReturnMap` when `a₁ ≠ 0` and `a₁ ≠ a₂`. -/
theorem smoothedReturnMap_fixedHeight {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha : a₁ ≠ a₂) (δ : ℝ) :
    smoothedReturnMap a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ) =
      smoothedFixedHeight a₁ a₂ p₁ p₂ δ := by
  have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha
  rw [smoothedReturnMap_apply, smoothedShiftB_apply, smoothedFixedHeight_apply,
    slopeM_apply, fixedHeight_apply]
  field_simp
  ring

/-- `smoothedReturnMap ... h - h_*(\delta) = slopeM a₁ a₂ * (h - h_*(\delta))`. -/
theorem smoothedReturnMap_sub_fixedHeight {a₁ a₂ p₁ p₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha : a₁ ≠ a₂)
    (δ h : ℝ) :
    smoothedReturnMap a₁ a₂ p₁ p₂ δ h - smoothedFixedHeight a₁ a₂ p₁ p₂ δ =
      slopeM a₁ a₂ * (h - smoothedFixedHeight a₁ a₂ p₁ p₂ δ) := by
  have hfix := smoothedReturnMap_fixedHeight (p₁ := p₁) (p₂ := p₂) ha₁ ha δ
  have hdiff : smoothedReturnMap a₁ a₂ p₁ p₂ δ h -
      smoothedReturnMap a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ) =
      slopeM a₁ a₂ * (h - smoothedFixedHeight a₁ a₂ p₁ p₂ δ) := by
    rw [smoothedReturnMap_apply, smoothedReturnMap_apply]; ring
  rwa [hfix] at hdiff

/-- Standing positivity parameters: `a₁, a₂, p₁, p₂ > 0` and `p₁ + p₂ > 1`. -/
def IsPositiveParams (a₁ a₂ p₁ p₂ : ℝ) : Prop :=
  0 < a₁ ∧ 0 < a₂ ∧ 0 < p₁ ∧ 0 < p₂ ∧ 1 < p₁ + p₂

/-- Definitional unfolding of `IsPositiveParams`. -/
theorem isPositiveParams_def (a₁ a₂ p₁ p₂ : ℝ) :
    IsPositiveParams a₁ a₂ p₁ p₂ = (0 < a₁ ∧ 0 < a₂ ∧ 0 < p₁ ∧ 0 < p₂ ∧ 1 < p₁ + p₂) := by
  unfold IsPositiveParams; rfl

/-- Equivalence characterization of `IsPositiveParams`. -/
theorem isPositiveParams_iff (a₁ a₂ p₁ p₂ : ℝ) :
    IsPositiveParams a₁ a₂ p₁ p₂ ↔ 0 < a₁ ∧ 0 < a₂ ∧ 0 < p₁ ∧ 0 < p₂ ∧ 1 < p₁ + p₂ := by
  rw [isPositiveParams_def]

/-- Shape admissibility for a given initial height `h > 0`: `t₁ + 2 < p₁`, `p₁ < t₁ + 3 < p₁ + p₂`,
and `returnMap a₁ a₂ p₁ p₂ h > 0`. -/
def ShapeAdmissible (a₁ a₂ p₁ p₂ h : ℝ) : Prop :=
  0 < h ∧ firstZero a₁ h + 2 < p₁ ∧ p₁ < firstZero a₁ h + 3 ∧
    firstZero a₁ h + 3 < p₁ + p₂ ∧ 0 < returnMap a₁ a₂ p₁ p₂ h

/-- Definitional unfolding of `ShapeAdmissible`. -/
theorem shapeAdmissible_def (a₁ a₂ p₁ p₂ h : ℝ) :
    ShapeAdmissible a₁ a₂ p₁ p₂ h =
      (0 < h ∧ firstZero a₁ h + 2 < p₁ ∧ p₁ < firstZero a₁ h + 3 ∧
        firstZero a₁ h + 3 < p₁ + p₂ ∧ 0 < returnMap a₁ a₂ p₁ p₂ h) := by
  unfold ShapeAdmissible; rfl

/-- Equivalence characterization of `ShapeAdmissible`. -/
theorem shapeAdmissible_iff (a₁ a₂ p₁ p₂ h : ℝ) :
    ShapeAdmissible a₁ a₂ p₁ p₂ h ↔
      0 < h ∧ firstZero a₁ h + 2 < p₁ ∧ p₁ < firstZero a₁ h + 3 ∧
        firstZero a₁ h + 3 < p₁ + p₂ ∧ 0 < returnMap a₁ a₂ p₁ p₂ h := by
  rw [shapeAdmissible_def]

/-- Repaired admissibility hypotheses at the fixed point `h_* = fixedHeight a₁ a₂ p₁ p₂`:
`0 < a₂ < a₁`, `0 < p₁`, `0 < p₂`, `0 < shiftB a₁ a₂ p₁ p₂`, and the ordering
`t₁* + 2 < p₁ < t₁* + 3 < p₁ + p₂` where `t₁* = firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂)`. -/
def FixedShapeAdmissible (a₁ a₂ p₁ p₂ : ℝ) : Prop :=
  0 < a₂ ∧ a₂ < a₁ ∧ 0 < p₁ ∧ 0 < p₂ ∧ 0 < shiftB a₁ a₂ p₁ p₂ ∧
    firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 2 < p₁ ∧
    p₁ < firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 3 ∧
    firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 3 < p₁ + p₂

/-- Definitional unfolding of `FixedShapeAdmissible`. -/
theorem fixedShapeAdmissible_def (a₁ a₂ p₁ p₂ : ℝ) :
    FixedShapeAdmissible a₁ a₂ p₁ p₂ =
      (0 < a₂ ∧ a₂ < a₁ ∧ 0 < p₁ ∧ 0 < p₂ ∧ 0 < shiftB a₁ a₂ p₁ p₂ ∧
        firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 2 < p₁ ∧
        p₁ < firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 3 ∧
        firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 3 < p₁ + p₂) := by
  unfold FixedShapeAdmissible; rfl

/-- Equivalence characterization of `FixedShapeAdmissible`. -/
theorem fixedShapeAdmissible_iff (a₁ a₂ p₁ p₂ : ℝ) :
    FixedShapeAdmissible a₁ a₂ p₁ p₂ ↔
      0 < a₂ ∧ a₂ < a₁ ∧ 0 < p₁ ∧ 0 < p₂ ∧ 0 < shiftB a₁ a₂ p₁ p₂ ∧
        firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 2 < p₁ ∧
        p₁ < firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 3 ∧
        firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 3 < p₁ + p₂ := by
  rw [fixedShapeAdmissible_def]

/-- `FixedShapeAdmissible` implies `0 < a₂`. -/
theorem FixedShapeAdmissible.a2_pos {a₁ a₂ p₁ p₂ : ℝ} (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    0 < a₂ :=
  (fixedShapeAdmissible_iff a₁ a₂ p₁ p₂ |>.mp h).1

/-- `FixedShapeAdmissible` implies `a₂ < a₁`. -/
theorem FixedShapeAdmissible.a2_lt_a1 {a₁ a₂ p₁ p₂ : ℝ} (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    a₂ < a₁ :=
  (fixedShapeAdmissible_iff a₁ a₂ p₁ p₂ |>.mp h).2.1

/-- `FixedShapeAdmissible` implies `0 < a₁`. -/
theorem FixedShapeAdmissible.a1_pos {a₁ a₂ p₁ p₂ : ℝ} (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    0 < a₁ :=
  h.a2_pos.trans h.a2_lt_a1

/-- `FixedShapeAdmissible` implies `0 < p₁`. -/
theorem FixedShapeAdmissible.p1_pos {a₁ a₂ p₁ p₂ : ℝ} (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    0 < p₁ :=
  (fixedShapeAdmissible_iff a₁ a₂ p₁ p₂ |>.mp h).2.2.1

/-- `FixedShapeAdmissible` implies `0 < p₂`. -/
theorem FixedShapeAdmissible.p2_pos {a₁ a₂ p₁ p₂ : ℝ} (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    0 < p₂ :=
  (fixedShapeAdmissible_iff a₁ a₂ p₁ p₂ |>.mp h).2.2.2.1

/-- `FixedShapeAdmissible` implies `0 < shiftB a₁ a₂ p₁ p₂`. -/
theorem FixedShapeAdmissible.shiftB_pos {a₁ a₂ p₁ p₂ : ℝ}
    (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) : 0 < shiftB a₁ a₂ p₁ p₂ :=
  (fixedShapeAdmissible_iff a₁ a₂ p₁ p₂ |>.mp h).2.2.2.2.1

/-- `FixedShapeAdmissible` implies `t₁* + 2 < p₁`. -/
theorem FixedShapeAdmissible.t1_add_two_lt_p1 {a₁ a₂ p₁ p₂ : ℝ}
    (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 2 < p₁ :=
  (fixedShapeAdmissible_iff a₁ a₂ p₁ p₂ |>.mp h).2.2.2.2.2.1

/-- `FixedShapeAdmissible` implies `p₁ < t₁* + 3`. -/
theorem FixedShapeAdmissible.p1_lt_t1_add_three {a₁ a₂ p₁ p₂ : ℝ}
    (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    p₁ < firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 3 :=
  (fixedShapeAdmissible_iff a₁ a₂ p₁ p₂ |>.mp h).2.2.2.2.2.2.1

/-- `FixedShapeAdmissible` implies `t₁* + 3 < p₁ + p₂`. -/
theorem FixedShapeAdmissible.t1_add_three_lt_period {a₁ a₂ p₁ p₂ : ℝ}
    (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) + 3 < p₁ + p₂ :=
  (fixedShapeAdmissible_iff a₁ a₂ p₁ p₂ |>.mp h).2.2.2.2.2.2.2

/-- `FixedShapeAdmissible` implies `IsPositiveParams`. -/
theorem FixedShapeAdmissible.isPositiveParams {a₁ a₂ p₁ p₂ : ℝ}
    (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) : IsPositiveParams a₁ a₂ p₁ p₂ := by
  have ha₁ := h.a1_pos
  have hfix : 0 < fixedHeight a₁ a₂ p₁ p₂ := by
    rw [fixedHeight_apply]
    exact div_pos (mul_pos ha₁ h.shiftB_pos) (by linarith [h.a2_lt_a1])
  have ht₁ : 0 < firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) := by
    rw [firstZero_apply]; exact div_pos hfix ha₁
  exact (isPositiveParams_iff a₁ a₂ p₁ p₂).mpr
    ⟨ha₁, h.a2_pos, h.p1_pos, h.p2_pos, by linarith [h.t1_add_three_lt_period]⟩

/-- `FixedShapeAdmissible` implies `0 < fixedHeight a₁ a₂ p₁ p₂`. -/
theorem FixedShapeAdmissible.fixedHeight_pos {a₁ a₂ p₁ p₂ : ℝ}
    (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) : 0 < fixedHeight a₁ a₂ p₁ p₂ := by
  rw [fixedHeight_apply]
  exact div_pos (mul_pos h.a1_pos h.shiftB_pos) (by linarith [h.a2_lt_a1])

/-- `FixedShapeAdmissible` implies `ShapeAdmissible` at `h = fixedHeight a₁ a₂ p₁ p₂`. -/
theorem FixedShapeAdmissible.shapeAdmissible {a₁ a₂ p₁ p₂ : ℝ}
    (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    ShapeAdmissible a₁ a₂ p₁ p₂ (fixedHeight a₁ a₂ p₁ p₂) := by
  have ha₁ := h.a1_pos
  have hfix := h.fixedHeight_pos
  refine (shapeAdmissible_iff _ _ _ _ _).mpr
    ⟨hfix, h.t1_add_two_lt_p1, h.p1_lt_t1_add_three, h.t1_add_three_lt_period, ?_⟩
  rw [returnMap_fixedHeight ha₁.ne' h.a2_lt_a1.ne']
  exact hfix

/-- `FixedShapeAdmissible` implies `2 < p₁`. -/
theorem FixedShapeAdmissible.two_lt_p1 {a₁ a₂ p₁ p₂ : ℝ}
    (h : FixedShapeAdmissible a₁ a₂ p₁ p₂) : 2 < p₁ := by
  have ht₁ : 0 < firstZero a₁ (fixedHeight a₁ a₂ p₁ p₂) := by
    rw [firstZero_apply]; exact div_pos h.fixedHeight_pos h.a1_pos
  linarith [h.t1_add_two_lt_p1]

end ReturnMap

end Papers.arxiv_2402_08197
