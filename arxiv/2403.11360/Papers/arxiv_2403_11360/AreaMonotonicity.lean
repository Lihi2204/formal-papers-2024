/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Sagmeister, "On the area of ordinary
   hyperbolic reduced polygons", arXiv:2403.11360 (v1), https://arxiv.org/abs/2403.11360v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.ClosedSpectrum
public import Papers.arxiv_2403_11360.ExtremalArea
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Monotonicity of Regular Polygon Areas and Disk Area Upper Bound

Formalizes Section 4, Corollary 4.3 (`main.tex`, lines 356–411) of Ádám Sagmeister, *On the area
of ordinary hyperbolic reduced polygons* (`arXiv:2403.11360v1`):
1. The monotonicity helper functions `funcH`, `funcHBar`, and `funcHBar'` on `(0, funcGZero w]`
   satisfying `funcHBar (funcGZero w) = 0`, `funcHBar' (funcGZero w) = 0`, and `funcHBar'' > 0`
   on `(0, funcGZero w)`, so `funcH` is strictly increasing on `(0, funcGZero w)`.
2. Strict monotonicity of `k ↦ area(P_reg(2k + 1))` for regular odd hyperbolic `(2k + 1)`-gons
   of thickness `w` (`regularOddPolygon_area_strictMono`).
3. Convergence `lim_{m → ∞} ((m - 2) π - 2 m F_w(π / m)) = 2 π (cosh(w / 2) - 1)`, matching the
   hyperbolic area of a disk of radius `w / 2` (`regular_area_tendsto_disk_area`).
4. The strict upper bound `area(P) < 2 π (cosh(w / 2) - 1) = volume(Metric.ball z (w / 2))` for
   every ordinary reduced hyperbolic `n`-gon `P` of thickness `w` (`area_lt_disk_area`).

## Main declarations

* `Papers.arxiv_2403_11360.funcH`
* `Papers.arxiv_2403_11360.funcHBar`
* `Papers.arxiv_2403_11360.strictMonoOn_funcH`
* `Papers.arxiv_2403_11360.regularOddPolygon_area_strictMono`
* `Papers.arxiv_2403_11360.regular_area_tendsto_disk_area`
* `Papers.arxiv_2403_11360.area_lt_disk_area`

## Source correspondence

* `main.tex` (v1), Section 4, Corollary 4.3 (lines 356–411).
  Note that in the manuscript proof of Corollary 4.3, line 364 writes $g_w(x)$ for
  $g_w(\pi / n)$ and line 402 omits `- x` in `(\tanh w - x)` and `\tanh w` in `- 2 x \tanh w`;
  the formal proof uses the exact expressions.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise Topology

namespace Papers.arxiv_2403_11360

/-! ### Auxiliary Functions `h_w` and `\overline{h}_w` and their Derivatives -/

/-- The ratio `h_w(x) = arccos(x √(1 - tanh² w) / (tanh w - x)) /
arccos(x (1 - x tanh w) / (tanh w - x))` appearing in the proof of Corollary 4.3
(`main.tex`, line 380). -/
def funcH (w x : ℝ) : ℝ :=
  Real.arccos (x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - x)) /
    Real.arccos (x * (1 - x * Real.tanh w) / (Real.tanh w - x))

/-- Unfolded definition of `funcH`. -/
theorem funcH_def (w x : ℝ) :
    funcH w x =
      Real.arccos (x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - x)) /
        Real.arccos (x * (1 - x * Real.tanh w) / (Real.tanh w - x)) := by
  rfl

/-- Numerator sign function `\overline{h}_w(x)` controlling the derivative of `funcH w`
(`main.tex`, lines 388–389). -/
def funcHBar (w x : ℝ) : ℝ :=
  (x ^ 2 + 1 - 2 * x * Real.tanh w) *
      Real.arccos (x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - x)) -
    Real.sqrt ((1 - Real.tanh w ^ 2) * (1 - x ^ 2)) *
      Real.arccos (x * (1 - x * Real.tanh w) / (Real.tanh w - x))

/-- Unfolded definition of `funcHBar`. -/
theorem funcHBar_def (w x : ℝ) :
    funcHBar w x =
      (x ^ 2 + 1 - 2 * x * Real.tanh w) *
          Real.arccos (x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - x)) -
        Real.sqrt ((1 - Real.tanh w ^ 2) * (1 - x ^ 2)) *
          Real.arccos (x * (1 - x * Real.tanh w) / (Real.tanh w - x)) := by
  rfl

/-- Closed-form derivative `\overline{h}_w'(x)` (`main.tex`, line 393). -/
private def funcHBarDeriv (w x : ℝ) : ℝ :=
  x * Real.sqrt (1 - Real.tanh w ^ 2) / Real.sqrt (1 - x ^ 2) *
      Real.arccos (x * (1 - x * Real.tanh w) / (Real.tanh w - x)) -
    2 * (Real.tanh w - x) *
      Real.arccos (x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - x))

/-- Algebraic identity `(t - x)² - x² (1 - x t)² = (1 - x²) (t² x² - 2 t x + t²)`. -/
private lemma cosArg_denom_sq_eq (t x : ℝ) :
    (t - x) ^ 2 - (x * (1 - x * t)) ^ 2 = (1 - x ^ 2) * (t * (t * x ^ 2 - 2 * x + t)) := by
  ring

/-- Shared strict bounds for `x ∈ (0, funcGZero w)` when `0 < w`. -/
private lemma sub_funcGZero_bounds {w x : ℝ} (hw : 0 < w) (hx0 : 0 < x)
    (hxv : x < funcGZero w) :
    0 < Real.tanh w ∧ Real.tanh w < 1 ∧ funcGZero w < Real.tanh w ∧
      x < Real.tanh w ∧ x < 1 ∧ 0 < Real.tanh w - x ∧
      0 < 1 - Real.tanh w ^ 2 ∧ 0 < 1 - x ^ 2 := by
  set t := Real.tanh w
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have hv_lt_t : funcGZero w < t := (funcGZero_mem_Ioo hw).2.1
  have hxt : x < t := lt_trans hxv hv_lt_t
  have hx1 : x < 1 := lt_trans hxt ht_lt
  exact ⟨ht_pos, ht_lt, hv_lt_t, hxt, hx1, sub_pos.2 hxt,
    by nlinarith only [ht_pos, ht_lt], by nlinarith only [hx0, hx1]⟩

/-- Strict positivity of `tanh w * x² - 2 x + tanh w` for `x < funcGZero w`. -/
private lemma quad_den_pos_lt_zero {w x : ℝ} (hw : 0 < w) (hxv : x < funcGZero w) :
    0 < Real.tanh w * x ^ 2 - 2 * x + Real.tanh w := by
  set t := Real.tanh w
  set v := funcGZero w
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have hv_mem := funcGZero_mem_Ioo hw
  have hv1 : v < 1 := lt_trans hv_mem.2.1 ht_lt
  have hx1 : x < 1 := lt_trans (lt_trans hxv hv_mem.2.1) ht_lt
  have hv_quad : t * v ^ 2 - 2 * v + t = 0 := by
    have hq0 := funcG_quadratic_eq hw (by rw [Real.cos_zero]; norm_num)
    rw [Real.cos_zero, funcG_zero_eq] at hq0
    linarith only [hq0]
  have hfact : (t * x ^ 2 - 2 * x + t) - (t * v ^ 2 - 2 * v + t) =
      (v - x) * (2 - t * (x + v)) := by ring
  rw [hv_quad, sub_zero] at hfact
  have h2_pos : 0 < 2 - t * (x + v) := by
    nlinarith only [ht_pos, ht_lt, hv1, hx1]
  rw [hfact]
  exact mul_pos (sub_pos.2 hxv) h2_pos

/-- For `x ∈ (0, funcGZero w)`, `x (1 - x tanh w) / (tanh w - x)` lies in `(0, 1)`. -/
private lemma cosArg_mem_Ioo {w x : ℝ} (hw : 0 < w) (hx0 : 0 < x) (hxv : x < funcGZero w) :
    x * (1 - x * Real.tanh w) / (Real.tanh w - x) ∈ Set.Ioo 0 1 := by
  obtain ⟨ht_pos, ht_lt, _, _, hx1, hden_pos, _, h1x2_pos⟩ := sub_funcGZero_bounds hw hx0 hxv
  set t := Real.tanh w
  have h1xt_pos : 0 < 1 - x * t := by nlinarith only [hx0, hx1, ht_pos, ht_lt]
  have hnum_pos : 0 < x * (1 - x * t) := mul_pos hx0 h1xt_pos
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  rw [div_lt_one hden_pos]
  have hquad_pos := quad_den_pos_lt_zero hw hxv
  have hsq : (x * (1 - x * t)) ^ 2 < (t - x) ^ 2 := by
    have hid := cosArg_denom_sq_eq t x
    have hmul : 0 < (1 - x ^ 2) * (t * (t * x ^ 2 - 2 * x + t)) :=
      mul_pos h1x2_pos (mul_pos ht_pos hquad_pos)
    linarith only [hid, hmul]
  nlinarith only [hnum_pos, hden_pos, hsq]

/-- For `x ∈ (0, funcGZero w)`, `x √(1 - tanh² w) / (tanh w - x)` lies in `(0, 1)`. -/
private lemma sinArg_mem_Ioo {w x : ℝ} (hw : 0 < w) (hx0 : 0 < x) (hxv : x < funcGZero w) :
    x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - x) ∈ Set.Ioo 0 1 := by
  obtain ⟨ht_pos, _, _, _, _, hden_pos, h1t2_pos, _⟩ := sub_funcGZero_bounds hw hx0 hxv
  set t := Real.tanh w
  have hnum_pos : 0 < x * Real.sqrt (1 - t ^ 2) := mul_pos hx0 (Real.sqrt_pos.2 h1t2_pos)
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  rw [div_lt_one hden_pos]
  have hquad_pos := quad_den_pos_lt_zero hw hxv
  have hsq : (x * Real.sqrt (1 - t ^ 2)) ^ 2 < (t - x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1t2_pos.le]
    have hsub : (t - x) ^ 2 - (1 - t ^ 2) * x ^ 2 = t * (t * x ^ 2 - 2 * x + t) := by ring
    have hpos : 0 < t * (t * x ^ 2 - 2 * x + t) := mul_pos ht_pos hquad_pos
    linarith only [hsub, hpos]
  nlinarith only [hnum_pos, hden_pos, hsq]

/-- Endpoint values `a₁ = 1` and `a₂ = 1` at `x = funcGZero w`. -/
private lemma arg_eq_one_at_zero {w : ℝ} (hw : 0 < w) :
    let t := Real.tanh w
    let v := funcGZero w
    v * Real.sqrt (1 - t ^ 2) / (t - v) = 1 ∧ v * (1 - v * t) / (t - v) = 1 := by
  set t := Real.tanh w
  set v := funcGZero w
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have hv_mem := funcGZero_mem_Ioo hw
  have hv_pos : 0 < v := hv_mem.1
  have hv_lt_t : v < t := hv_mem.2.1
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt]
  have hv_quad : t * v ^ 2 - 2 * v + t = 0 := by
    have hq0 := funcG_quadratic_eq hw (by rw [Real.cos_zero]; norm_num)
    rw [Real.cos_zero, funcG_zero_eq] at hq0
    linarith only [hq0]
  have hden : 0 < t - v := sub_pos.2 hv_lt_t
  refine ⟨?_, ?_⟩
  · have hnum : 0 < v * Real.sqrt (1 - t ^ 2) := mul_pos hv_pos (Real.sqrt_pos.2 h1t2_pos)
    rw [div_eq_one_iff_eq hden.ne']
    have hsq : (v * Real.sqrt (1 - t ^ 2)) ^ 2 = (t - v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1t2_pos.le]
      have hsub : (t - v) ^ 2 - (1 - t ^ 2) * v ^ 2 = t * (t * v ^ 2 - 2 * v + t) := by ring
      rw [hv_quad, mul_zero] at hsub
      linarith only [hsub]
    nlinarith only [hnum, hden, hsq]
  · rw [div_eq_one_iff_eq hden.ne']
    linarith only [hv_quad]

/-- Value of `funcHBar w` at `x = funcGZero w`: `funcHBar w (funcGZero w) = 0`. -/
private lemma funcHBar_at_zero {w : ℝ} (hw : 0 < w) :
    funcHBar w (funcGZero w) = 0 := by
  obtain ⟨ha1, ha2⟩ := arg_eq_one_at_zero hw
  rw [funcHBar_def, ha1, ha2, Real.arccos_one, mul_zero, mul_zero, sub_zero]

/-- Value of `funcHBarDeriv w` at `x = funcGZero w`: `funcHBarDeriv w (funcGZero w) = 0`. -/
private lemma funcHBarDeriv_at_zero {w : ℝ} (hw : 0 < w) :
    funcHBarDeriv w (funcGZero w) = 0 := by
  obtain ⟨ha1, ha2⟩ := arg_eq_one_at_zero hw
  rw [funcHBarDeriv, ha2, ha1, Real.arccos_one, mul_zero, mul_zero, sub_zero]

/-- Derivative of `arccos (x √(1 - t²) / (t - x))` on `(0, funcGZero w)`. -/
private lemma hasDerivAt_arccos_sinArg {w x : ℝ} (hw : 0 < w)
    (hx0 : 0 < x) (hxv : x < funcGZero w) :
    HasDerivAt (fun z ↦ Real.arccos (z * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - z)))
      (-(Real.tanh w * Real.sqrt (1 - Real.tanh w ^ 2) /
        ((Real.tanh w - x) *
          Real.sqrt (Real.tanh w * (Real.tanh w * x ^ 2 - 2 * x + Real.tanh w)))))
      x := by
  obtain ⟨ht_pos, _, _, _, _, htg_pos, h1t2_pos, _⟩ := sub_funcGZero_bounds hw hx0 hxv
  set t := Real.tanh w
  set c := Real.sqrt (1 - t ^ 2)
  have harg_deriv : HasDerivAt (fun z ↦ z * c / (t - z)) (t * c / (t - x) ^ 2) x := by
    have hnum := (hasDerivAt_id' x).mul_const c
    have hden : HasDerivAt (fun z ↦ t - z) (-1) x := by
      simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id' x)
    convert hnum.fun_div hden htg_pos.ne' using 1
    have htg_ne : t - x ≠ 0 := htg_pos.ne'
    field_simp
    ring
  have harg_Ioo := sinArg_mem_Ioo hw hx0 hxv
  have hne1 : x * c / (t - x) ≠ -1 := by linarith only [harg_Ioo.1]
  have hne2 : x * c / (t - x) ≠ 1 := by linarith only [harg_Ioo.2]
  have harccos_d : HasDerivAt Real.arccos
      (-(1 / Real.sqrt (1 - (x * c / (t - x)) ^ 2))) (x * c / (t - x)) :=
    Real.hasDerivAt_arccos hne1 hne2
  have hcomp := harccos_d.comp x harg_deriv
  have hquad_pos := quad_den_pos_lt_zero hw hxv
  set Q := Real.sqrt (t * (t * x ^ 2 - 2 * x + t))
  have hQ_pos : 0 < Q := Real.sqrt_pos.2 (mul_pos ht_pos hquad_pos)
  have hsqrt_eq : Real.sqrt (1 - (x * c / (t - x)) ^ 2) = Q / (t - x) := by
    have h1 : 1 - (x * c / (t - x)) ^ 2 = t * (t * x ^ 2 - 2 * x + t) / (t - x) ^ 2 := by
      have hc2 : c ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t2_pos.le
      have hsub : (t - x) ^ 2 - (1 - t ^ 2) * x ^ 2 = t * (t * x ^ 2 - 2 * x + t) := by ring
      field_simp [htg_pos.ne']
      rw [hc2]
      linarith only [hsub]
    rw [h1, Real.sqrt_div (mul_pos ht_pos hquad_pos).le, Real.sqrt_sq htg_pos.le]
  rw [hsqrt_eq] at hcomp
  have heq_val : -(1 / (Q / (t - x))) * (t * c / (t - x) ^ 2) = -(t * c / ((t - x) * Q)) := by
    have hQ_ne : Q ≠ 0 := hQ_pos.ne'
    have htg_ne : t - x ≠ 0 := htg_pos.ne'
    field_simp
  rw [heq_val] at hcomp
  exact hcomp

/-- Derivative of `arccos (x (1 - x t) / (t - x))` on `(0, funcGZero w)`. -/
private lemma hasDerivAt_arccos_cosArg {w x : ℝ} (hw : 0 < w)
    (hx0 : 0 < x) (hxv : x < funcGZero w) :
    HasDerivAt (fun z ↦ Real.arccos (z * (1 - z * Real.tanh w) / (Real.tanh w - z)))
      (-(Real.tanh w * (x ^ 2 + 1 - 2 * x * Real.tanh w) /
        ((Real.tanh w - x) * Real.sqrt (1 - x ^ 2) *
          Real.sqrt (Real.tanh w * (Real.tanh w * x ^ 2 - 2 * x + Real.tanh w)))))
      x := by
  obtain ⟨ht_pos, _, _, _, _, htg_pos, _, h1x2_pos⟩ := sub_funcGZero_bounds hw hx0 hxv
  set t := Real.tanh w
  have hnum_deriv : HasDerivAt (fun z ↦ z * (1 - z * t)) (1 - 2 * x * t) x := by
    have h1 : HasDerivAt (fun z ↦ 1 - z * t) (-t) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).mul_const t)
    convert (hasDerivAt_id' x).fun_mul h1 using 1
    ring
  have hden_deriv : HasDerivAt (fun z ↦ t - z) (-1) x := by
    simpa using (hasDerivAt_const x t).fun_sub (hasDerivAt_id' x)
  have harg_deriv : HasDerivAt (fun z ↦ z * (1 - z * t) / (t - z))
      (t * (x ^ 2 + 1 - 2 * x * t) / (t - x) ^ 2) x := by
    convert hnum_deriv.fun_div hden_deriv htg_pos.ne' using 1
    have htg_ne : t - x ≠ 0 := htg_pos.ne'
    field_simp
    ring
  have harg_Ioo := cosArg_mem_Ioo hw hx0 hxv
  have hne1 : x * (1 - x * t) / (t - x) ≠ -1 := by linarith only [harg_Ioo.1]
  have hne2 : x * (1 - x * t) / (t - x) ≠ 1 := by linarith only [harg_Ioo.2]
  have harccos_d : HasDerivAt Real.arccos
      (-(1 / Real.sqrt (1 - (x * (1 - x * t) / (t - x)) ^ 2)))
      (x * (1 - x * t) / (t - x)) :=
    Real.hasDerivAt_arccos hne1 hne2
  have hcomp := harccos_d.comp x harg_deriv
  have hquad_pos := quad_den_pos_lt_zero hw hxv
  set Q := Real.sqrt (t * (t * x ^ 2 - 2 * x + t))
  have hQ_pos : 0 < Q := Real.sqrt_pos.2 (mul_pos ht_pos hquad_pos)
  have hsqrt_eq : Real.sqrt (1 - (x * (1 - x * t) / (t - x)) ^ 2) =
      Real.sqrt (1 - x ^ 2) * Q / (t - x) := by
    have h1 : 1 - (x * (1 - x * t) / (t - x)) ^ 2 =
        (1 - x ^ 2) * (t * (t * x ^ 2 - 2 * x + t)) / (t - x) ^ 2 := by
      have hid := cosArg_denom_sq_eq t x
      field_simp [htg_pos.ne']
      linarith only [hid]
    rw [h1, Real.sqrt_div (mul_nonneg h1x2_pos.le (mul_pos ht_pos hquad_pos).le),
      Real.sqrt_mul h1x2_pos.le, Real.sqrt_sq htg_pos.le]
  rw [hsqrt_eq] at hcomp
  have heq_val : -(1 / (Real.sqrt (1 - x ^ 2) * Q / (t - x))) *
      (t * (x ^ 2 + 1 - 2 * x * t) / (t - x) ^ 2) =
      -(t * (x ^ 2 + 1 - 2 * x * t) / ((t - x) * Real.sqrt (1 - x ^ 2) * Q)) := by
    have hQ_ne : Q ≠ 0 := hQ_pos.ne'
    have h1x2_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1x2_pos).ne'
    have htg_ne : t - x ≠ 0 := htg_pos.ne'
    field_simp
  rw [heq_val] at hcomp
  exact hcomp

/-- Algebraic identity for the derivative of `funcHBar`. -/
private lemma funcHBar_deriv_algebra (A₁ A₂ t x c s Q : ℝ)
    (hc_sq : c ^ 2 = 1 - t ^ 2) (hs : s ≠ 0) (hQ : Q ≠ 0) (htg : t - x ≠ 0) :
    x * c / s * A₂ - 2 * (t - x) * A₁ =
      (2 * x - 2 * t) * A₁ + (x ^ 2 + 1 - 2 * x * t) * -(t * c / ((t - x) * Q)) -
        ((1 - t ^ 2) * -(2 * x) / (2 * (c * s)) * A₂ +
          c * s * -(t * (x ^ 2 + 1 - 2 * x * t) / ((t - x) * s * Q))) := by
  rw [← hc_sq]
  field_simp
  ring

/-- First derivative of `funcHBar w` equals `funcHBarDeriv w` on `(0, funcGZero w)`
(`main.tex`, line 393). -/
private lemma hasDerivAt_funcHBar {w x : ℝ} (hw : 0 < w)
    (hx0 : 0 < x) (hxv : x < funcGZero w) :
    HasDerivAt (funcHBar w) (funcHBarDeriv w x) x := by
  obtain ⟨ht_pos, _, _, _, _, htg_pos, h1t2_pos, h1x2_pos⟩ := sub_funcGZero_bounds hw hx0 hxv
  set t := Real.tanh w
  have ha1 := hasDerivAt_arccos_sinArg hw hx0 hxv
  have ha2 := hasDerivAt_arccos_cosArg hw hx0 hxv
  have hp1 : HasDerivAt (fun z ↦ z ^ 2 + 1 - 2 * z * t) (2 * x - 2 * t) x := by
    have h1 := ((hasDerivAt_id' x).pow 2).fun_add (hasDerivAt_const x (1 : ℝ))
    have h2 := ((hasDerivAt_const x (2 : ℝ)).fun_mul (hasDerivAt_id' x)).mul_const t
    convert h1.fun_sub h2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, add_zero, zero_add,
      mul_one]
  have hterm1 := hp1.fun_mul ha1
  have hp2_in : HasDerivAt (fun z ↦ (1 - t ^ 2) * (1 - z ^ 2)) ((1 - t ^ 2) * (-(2 * x))) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).pow 2)
    have h2 := (hasDerivAt_const x (1 - t ^ 2)).fun_mul h1
    convert h2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_sub, zero_mul, zero_add,
      mul_one]
  have hp2 := hp2_in.sqrt (mul_pos h1t2_pos h1x2_pos).ne'
  have hterm2 := hp2.fun_mul ha2
  have hdiff := hterm1.fun_sub hterm2
  rw [show funcHBar w = fun z ↦
      (z ^ 2 + 1 - 2 * z * t) * Real.arccos (z * Real.sqrt (1 - t ^ 2) / (t - z)) -
        Real.sqrt ((1 - t ^ 2) * (1 - z ^ 2)) * Real.arccos (z * (1 - z * t) / (t - z))
    from funext fun z ↦ funcHBar_def w z]
  convert hdiff using 1
  have hs_mul : Real.sqrt ((1 - t ^ 2) * (1 - x ^ 2)) =
      Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - x ^ 2) := Real.sqrt_mul h1t2_pos.le _
  have hquad_pos := quad_den_pos_lt_zero hw hxv
  have hQ_pos : 0 < Real.sqrt (t * (t * x ^ 2 - 2 * x + t)) :=
    Real.sqrt_pos.2 (mul_pos ht_pos hquad_pos)
  have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 h1x2_pos
  have h1t2_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t2_pos.le
  rw [funcHBarDeriv, hs_mul]
  change x * Real.sqrt (1 - t ^ 2) / Real.sqrt (1 - x ^ 2) *
        Real.arccos (x * (1 - x * t) / (t - x)) -
      2 * (t - x) * Real.arccos (x * Real.sqrt (1 - t ^ 2) / (t - x)) =
    (2 * x - 2 * t) * Real.arccos (x * Real.sqrt (1 - t ^ 2) / (t - x)) +
      (x ^ 2 + 1 - 2 * x * t) *
        (-(t * Real.sqrt (1 - t ^ 2) /
          ((t - x) * Real.sqrt (t * (t * x ^ 2 - 2 * x + t))))) -
      ((1 - t ^ 2) * -(2 * x) / (2 * (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - x ^ 2))) *
          Real.arccos (x * (1 - x * t) / (t - x)) +
        Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - x ^ 2) *
          (-(t * (x ^ 2 + 1 - 2 * x * t) /
            ((t - x) * Real.sqrt (1 - x ^ 2) *
              Real.sqrt (t * (t * x ^ 2 - 2 * x + t))))))
  exact funcHBar_deriv_algebra _ _ t x _ _ _ h1t2_sq hs_pos.ne' hQ_pos.ne' htg_pos.ne'

/-- Algebraic identity for the second derivative of `funcHBar`. -/
private lemma funcHBarDeriv_deriv_algebra (A₁ A₂ t x c s Q : ℝ)
    (hs_sq : s ^ 2 = 1 - x ^ 2) (htg : t - x ≠ 0) (hs : s ≠ 0) (hQ : Q ≠ 0) :
    2 * A₁ + c / ((1 - x ^ 2) * s) * A₂ +
        t * c / ((1 - x ^ 2) * (t - x) * Q) * (x ^ 3 - 3 * x + 2 * t) =
      c / ((1 - x ^ 2) * s) * A₂ +
        x * c / s * -(t * (x ^ 2 + 1 - 2 * x * t) / ((t - x) * s * Q)) -
        (-2 * A₁ + 2 * (t - x) * -(t * c / ((t - x) * Q))) := by
  rw [← hs_sq]
  field_simp
  ring_nf
  have hs3 : s ^ 3 = s * (1 - x ^ 2) := by rw [pow_succ, hs_sq, mul_comm]
  rw [hs3]
  ring

/-- Derivative of `funcHBarDeriv w` is strictly positive on `(0, funcGZero w)`
(`main.tex`, lines 400–404). -/
private lemma hasDerivAt_funcHBarDeriv_pos {w x : ℝ} (hw : 0 < w)
    (hx0 : 0 < x) (hxv : x < funcGZero w) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (funcHBarDeriv w) d x := by
  obtain ⟨ht_pos, ht_lt, _, _, hx1, htg_pos, h1t2_pos, h1x2_pos⟩ :=
    sub_funcGZero_bounds hw hx0 hxv
  set t := Real.tanh w
  have hv_mem := funcGZero_mem_Ioo hw
  have hv_pos : 0 < funcGZero w := hv_mem.1
  have hv1 : funcGZero w < 1 := lt_trans hv_mem.2.1 ht_lt
  set c := Real.sqrt (1 - t ^ 2)
  set s := Real.sqrt (1 - x ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.2 h1t2_pos
  have hs_pos : 0 < s := Real.sqrt_pos.2 h1x2_pos
  have hs_deriv : HasDerivAt (fun z ↦ Real.sqrt (1 - z ^ 2)) (-(2 * x) / (2 * s)) x := by
    have h1 : HasDerivAt (fun z ↦ 1 - z ^ 2) (-(2 * x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).pow 2) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_sub, mul_one]
    exact h1.sqrt h1x2_pos.ne'
  have hq_deriv : HasDerivAt (fun z ↦ z * c / Real.sqrt (1 - z ^ 2))
      (c / ((1 - x ^ 2) * s)) x := by
    have hnum := (hasDerivAt_id' x).mul_const c
    convert hnum.fun_div hs_deriv hs_pos.ne' using 1
    have hs_sq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x2_pos.le
    have hs_ne : s ≠ 0 := hs_pos.ne'
    change c / ((1 - x ^ 2) * s) =
      (1 * c * s - x * c * (-(2 * x) / (2 * s))) / s ^ 2
    field_simp
    rw [hs_sq]
    ring
  have ha2 := hasDerivAt_arccos_cosArg hw hx0 hxv
  have hterm1 := hq_deriv.fun_mul ha2
  have hp2 : HasDerivAt (fun z ↦ 2 * (t - z)) (-2) x := by
    have h1 := (hasDerivAt_const x t).fun_sub (hasDerivAt_id' x)
    convert (hasDerivAt_const x (2 : ℝ)).fun_mul h1 using 1
    ring
  have ha1 := hasDerivAt_arccos_sinArg hw hx0 hxv
  have hterm2 := hp2.fun_mul ha1
  have hdiff := hterm1.fun_sub hterm2
  set Q := Real.sqrt (t * (t * x ^ 2 - 2 * x + t))
  have hquad_pos := quad_den_pos_lt_zero hw hxv
  have hQ_pos : 0 < Q := Real.sqrt_pos.2 (mul_pos ht_pos hquad_pos)
  let d : ℝ :=
    2 * Real.arccos (x * c / (t - x)) +
      c / ((1 - x ^ 2) * s) * Real.arccos (x * (1 - x * t) / (t - x)) +
      t * c / ((1 - x ^ 2) * (t - x) * Q) * (x ^ 3 - 3 * x + 2 * t)
  refine ⟨d, ?_, ?_⟩
  · have harc1_pos : 0 < Real.arccos (x * c / (t - x)) :=
      Real.arccos_pos.2 (sinArg_mem_Ioo hw hx0 hxv).2
    have harc2_pos : 0 < Real.arccos (x * (1 - x * t) / (t - x)) :=
      Real.arccos_pos.2 (cosArg_mem_Ioo hw hx0 hxv).2
    set v := funcGZero w
    have hv_quad : t * v ^ 2 - 2 * v + t = 0 := by
      have hq0 := funcG_quadratic_eq hw (by rw [Real.cos_zero]; norm_num)
      rw [Real.cos_zero, funcG_zero_eq] at hq0
      linarith only [hq0]
    have ht_v : t = 2 * v / (1 + v ^ 2) := by
      have hdenv : 1 + v ^ 2 ≠ 0 := (by positivity : 0 < 1 + v ^ 2).ne'
      rw [eq_div_iff hdenv]
      linarith only [hv_quad]
    have hcubic_v : 0 < v ^ 3 - 3 * v + 2 * t := by
      have h1 : v ^ 3 - 3 * v + 2 * (2 * v / (1 + v ^ 2)) =
          v * (1 - v ^ 2) ^ 2 / (1 + v ^ 2) := by
        have hdenv : 1 + v ^ 2 ≠ 0 := (by positivity : 0 < 1 + v ^ 2).ne'
        field_simp
        ring
      rw [← ht_v] at h1
      rw [h1]
      have h1v2 : 0 < 1 - v ^ 2 := by nlinarith only [hv_pos, hv1]
      exact div_pos (mul_pos hv_pos (sq_pos_of_pos h1v2)) (by positivity)
    have hcubic_x : 0 < x ^ 3 - 3 * x + 2 * t := by
      have hdiff_cub : (x ^ 3 - 3 * x + 2 * t) - (v ^ 3 - 3 * v + 2 * t) =
          (v - x) * (3 - (x ^ 2 + x * v + v ^ 2)) := by ring
      have h3 : 0 < 3 - (x ^ 2 + x * v + v ^ 2) := by
        nlinarith only [hx0, hx1, hv_pos, hv1]
      linarith only [hcubic_v, hdiff_cub, mul_pos (sub_pos.2 hxv) h3]
    have hterm_a : 0 < 2 * Real.arccos (x * c / (t - x)) := by positivity
    have hterm_b : 0 < c / ((1 - x ^ 2) * s) * Real.arccos (x * (1 - x * t) / (t - x)) := by
      positivity
    have hterm_c : 0 < t * c / ((1 - x ^ 2) * (t - x) * Q) * (x ^ 3 - 3 * x + 2 * t) := by
      positivity
    dsimp only [d]
    linarith only [hterm_a, hterm_b, hterm_c]
  · rw [show funcHBarDeriv w = fun z ↦
        z * c / Real.sqrt (1 - z ^ 2) * Real.arccos (z * (1 - z * t) / (t - z)) -
          2 * (t - z) * Real.arccos (z * c / (t - z))
      from funext fun z ↦ by simp only [funcHBarDeriv, c, t]]
    convert hdiff using 1
    have hs_sq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x2_pos.le
    dsimp only [d]
    change
      2 * Real.arccos (x * c / (t - x)) +
          c / ((1 - x ^ 2) * s) * Real.arccos (x * (1 - x * t) / (t - x)) +
          t * c / ((1 - x ^ 2) * (t - x) * Q) * (x ^ 3 - 3 * x + 2 * t) =
      c / ((1 - x ^ 2) * s) * Real.arccos (x * (1 - x * t) / (t - x)) +
        x * c / s *
          (-(t * (x ^ 2 + 1 - 2 * x * t) / ((t - x) * s * Q))) -
        (-2 * Real.arccos (x * c / (t - x)) + 2 * (t - x) * -(t * c / ((t - x) * Q)))
    exact funcHBarDeriv_deriv_algebra _ _ t x c s Q hs_sq htg_pos.ne'
      hs_pos.ne' hQ_pos.ne'

/-- Strict positivity of `funcHBar w x` on `(0, funcGZero w)` (`main.tex`, lines 395–404). -/
private lemma funcHBar_pos {w x : ℝ} (hw : 0 < w) (hx0 : 0 < x) (hxv : x < funcGZero w) :
    0 < funcHBar w x := by
  set v := funcGZero w
  set t := Real.tanh w
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have hv_lt_t : v < t := (funcGZero_mem_Ioo hw).2.1
  have hv1 : v < 1 := lt_trans hv_lt_t ht_lt
  have hcont_HBarDeriv : ContinuousOn (funcHBarDeriv w) (Set.Icc x v) := by
    rw [show funcHBarDeriv w = fun z ↦
        z * Real.sqrt (1 - t ^ 2) / Real.sqrt (1 - z ^ 2) *
            Real.arccos (z * (1 - z * t) / (t - z)) -
          2 * (t - z) * Real.arccos (z * Real.sqrt (1 - t ^ 2) / (t - z))
      from funext fun z ↦ rfl]
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul ?_ (Real.continuous_arccos.comp_continuousOn ?_)
      · refine ContinuousOn.div (continuousOn_id.mul continuousOn_const)
          (Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.sub (continuousOn_id.pow 2))) fun z hz ↦ ?_
        have hz1 : z < 1 := lt_of_le_of_lt hz.2 hv1
        have hz0 : 0 < z := lt_of_lt_of_le hx0 hz.1
        exact (Real.sqrt_pos.2 (by nlinarith only [hz0, hz1])).ne'
      · refine ContinuousOn.div
          (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)))
          (continuousOn_const.sub continuousOn_id) fun z hz ↦ ?_
        exact (sub_pos.2 (lt_of_le_of_lt hz.2 hv_lt_t)).ne'
    · refine ContinuousOn.mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (Real.continuous_arccos.comp_continuousOn ?_)
      refine ContinuousOn.div (continuousOn_id.mul continuousOn_const)
        (continuousOn_const.sub continuousOn_id) fun z hz ↦ ?_
      exact (sub_pos.2 (lt_of_le_of_lt hz.2 hv_lt_t)).ne'
  have hcont_HBar : ContinuousOn (funcHBar w) (Set.Icc x v) := by
    rw [show funcHBar w = fun z ↦
        (z ^ 2 + 1 - 2 * z * t) * Real.arccos (z * Real.sqrt (1 - t ^ 2) / (t - z)) -
          Real.sqrt ((1 - t ^ 2) * (1 - z ^ 2)) *
            Real.arccos (z * (1 - z * t) / (t - z))
      from funext fun z ↦ funcHBar_def w z]
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul
        (((continuousOn_id.pow 2).add continuousOn_const).sub
          ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
        (Real.continuous_arccos.comp_continuousOn ?_)
      refine ContinuousOn.div (continuousOn_id.mul continuousOn_const)
        (continuousOn_const.sub continuousOn_id) fun z hz ↦ ?_
      exact (sub_pos.2 (lt_of_le_of_lt hz.2 hv_lt_t)).ne'
    · refine ContinuousOn.mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))))
        (Real.continuous_arccos.comp_continuousOn ?_)
      refine ContinuousOn.div
        (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)))
        (continuousOn_const.sub continuousOn_id) fun z hz ↦ ?_
      exact (sub_pos.2 (lt_of_le_of_lt hz.2 hv_lt_t)).ne'
  have hderiv_neg : ∀ y ∈ Set.Ioo x v, funcHBarDeriv w y < 0 := by
    intro y hy
    have hsm := strictMonoOn_of_deriv_pos (convex_Icc y v) (hcont_HBarDeriv.mono
      (Set.Icc_subset_Icc hy.1.le le_rfl)) fun z hz ↦ by
      rw [interior_Icc] at hz
      obtain ⟨d, hd_pos, hd⟩ :=
        hasDerivAt_funcHBarDeriv_pos hw (lt_trans hx0 (lt_trans hy.1 hz.1)) hz.2
      rwa [hd.deriv]
    have hlt := hsm ⟨le_rfl, hy.2.le⟩ ⟨hy.2.le, le_rfl⟩ hy.2
    rwa [funcHBarDeriv_at_zero hw] at hlt
  have hsa : StrictAntiOn (funcHBar w) (Set.Icc x v) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x v) hcont_HBar fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hasDerivAt_funcHBar hw (lt_trans hx0 hy.1) hy.2).deriv]
    exact hderiv_neg y hy
  have hlt := hsa ⟨le_rfl, hxv.le⟩ ⟨hxv.le, le_rfl⟩ hxv
  rwa [funcHBar_at_zero hw] at hlt

/-- `funcH w` is strictly increasing on `Set.Ioo 0 (funcGZero w)` (`main.tex`, lines 379–404). -/
theorem strictMonoOn_funcH {w : ℝ} (hw : 0 < w) :
    StrictMonoOn (funcH w) (Set.Ioo 0 (funcGZero w)) := by
  set t := Real.tanh w
  set v := funcGZero w
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have hv_lt_t : v < t := (funcGZero_mem_Ioo hw).2.1
  have hcont : ContinuousOn (funcH w) (Set.Ioo 0 v) := by
    rw [show funcH w = fun z ↦
        Real.arccos (z * Real.sqrt (1 - t ^ 2) / (t - z)) /
          Real.arccos (z * (1 - z * t) / (t - z))
      from funext fun z ↦ funcH_def w z]
    refine ContinuousOn.div ?_ ?_ fun z hz ↦ ?_
    · refine Real.continuous_arccos.comp_continuousOn ?_
      refine ContinuousOn.div (continuousOn_id.mul continuousOn_const)
        (continuousOn_const.sub continuousOn_id) fun y hy ↦ ?_
      exact (sub_pos.2 (lt_trans hy.2 hv_lt_t)).ne'
    · refine Real.continuous_arccos.comp_continuousOn ?_
      refine ContinuousOn.div
        (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)))
        (continuousOn_const.sub continuousOn_id) fun y hy ↦ ?_
      exact (sub_pos.2 (lt_trans hy.2 hv_lt_t)).ne'
    · exact (Real.arccos_pos.2 (cosArg_mem_Ioo hw hz.1 hz.2).2).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 v) hcont fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  have ha1 := hasDerivAt_arccos_sinArg hw hx.1 hx.2
  have ha2 := hasDerivAt_arccos_cosArg hw hx.1 hx.2
  have harc2_pos : 0 < Real.arccos (x * (1 - x * t) / (t - x)) :=
    Real.arccos_pos.2 (cosArg_mem_Ioo hw hx.1 hx.2).2
  have hquot := ha1.fun_div ha2 harc2_pos.ne'
  rw [show funcH w = fun z ↦
      Real.arccos (z * Real.sqrt (1 - t ^ 2) / (t - z)) /
        Real.arccos (z * (1 - z * t) / (t - z))
    from funext fun z ↦ funcH_def w z, hquot.deriv]
  have hxt : x < t := lt_trans hx.2 hv_lt_t
  have hx1 : x < 1 := lt_trans hxt ht_lt
  have htg_pos : 0 < t - x := sub_pos.2 hxt
  have h1x2_pos : 0 < 1 - x ^ 2 := by nlinarith only [hx.1, hx1]
  have hquad_pos := quad_den_pos_lt_zero hw hx.2
  have hQ_pos : 0 < Real.sqrt (t * (t * x ^ 2 - 2 * x + t)) :=
    Real.sqrt_pos.2 (mul_pos ht_pos hquad_pos)
  set Q := Real.sqrt (t * (t * x ^ 2 - 2 * x + t))
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt]
  have hs_mul : Real.sqrt ((1 - t ^ 2) * (1 - x ^ 2)) =
      Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - x ^ 2) := Real.sqrt_mul h1t2_pos.le _
  have hnum_eq :
      (-(t * Real.sqrt (1 - t ^ 2) / ((t - x) * Q)) * Real.arccos (x * (1 - x * t) / (t - x)) -
        Real.arccos (x * Real.sqrt (1 - t ^ 2) / (t - x)) *
          (-(t * (x ^ 2 + 1 - 2 * x * t) / ((t - x) * Real.sqrt (1 - x ^ 2) * Q)))) /
        Real.arccos (x * (1 - x * t) / (t - x)) ^ 2 =
      t * funcHBar w x /
        (Real.arccos (x * (1 - x * t) / (t - x)) ^ 2 * (t - x) * Real.sqrt (1 - x ^ 2) * Q) := by
    have harc_ne : Real.arccos (x * (1 - x * t) / (t - x)) ≠ 0 := harc2_pos.ne'
    have htg_ne : t - x ≠ 0 := htg_pos.ne'
    have hs_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1x2_pos).ne'
    have hQ_ne : Q ≠ 0 := hQ_pos.ne'
    rw [funcHBar_def, show Real.tanh w = t from rfl, hs_mul]
    field_simp
    ring
  rw [hnum_eq]
  have hbar_pos := funcHBar_pos hw hx.1 hx.2
  have hs_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 h1x2_pos
  positivity

/-! ### Strict Monotonicity of Regular Polygon Areas and Hyperbolic Disk Bound -/

/-- `funcG w` is strictly decreasing on `Set.Ico 0 (π / 2)` (`main.tex`, line 376). -/
theorem strictAntiOn_funcG {w : ℝ} (hw : 0 < w) :
    StrictAntiOn (funcG w) (Set.Ico 0 (Real.pi / 2)) := by
  have hcont : ContinuousOn (funcG w) (Set.Ico 0 (Real.pi / 2)) := by
    rw [show funcG w = fun x ↦
        (1 + Real.cos x - Real.sqrt ((1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x)) /
          (2 * Real.tanh w)
      from funext fun x ↦ by rw [funcG_def, funcR_def]]
    refine ((continuousOn_const.add Real.continuous_cos.continuousOn).sub ?_).div_const _
    refine Real.continuous_sqrt.comp_continuousOn ?_
    exact (((continuousOn_const.add Real.continuous_cos.continuousOn).pow 2).sub
      (continuousOn_const.mul Real.continuous_cos.continuousOn))
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 (Real.pi / 2)) hcont fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx.1, Real.pi_pos], hx.2⟩
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith only [hx.2, Real.pi_pos])
  rw [(hasDerivAt_funcG hw hcos_pos.le).deriv]
  have htg_pos : 0 < Real.tanh w - funcG w x := sub_pos.2 (funcG_mem_Ioo hw hcos_pos).2
  have hr_pos : 0 < funcR w x := funcR_pos hw hcos_pos.le
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.2 hsin_pos) htg_pos) hr_pos

/-- Algebraic identity expressing `(m - 2) π - 2 m F_w(π / m)` in terms of `funcH w`
(`main.tex`, lines 363–373). -/
private lemma regularAreaExpr_eq_funcH {w : ℝ} {m : ℕ} (hw : 0 < w) (hm : 3 ≤ m) :
    (m - 2 : ℝ) * Real.pi - 2 * (m : ℝ) * areaAngleFn w (Real.pi / m) =
      2 * Real.pi * (funcH w (funcG w (Real.pi / m)) - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0 : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
  have hxpi : Real.pi / m < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith only [hm3])
  have hcos_pos : 0 < Real.cos (Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx0, Real.pi_pos], hxpi⟩
  set t := Real.tanh w
  set g := funcG w (Real.pi / m)
  have hg_mem := funcG_mem_Ioo hw hcos_pos
  have hcos_eq : Real.cos (Real.pi / m) = g * (1 - g * t) / (t - g) := by
    have hquad := funcG_quadratic_eq hw hcos_pos.le
    have htg_ne : t - g ≠ 0 := (sub_pos.2 hg_mem.2).ne'
    rw [eq_div_iff htg_ne]
    linear_combination hquad
  have hpi_div_m : Real.pi / m = Real.arccos (g * (1 - g * t) / (t - g)) := by
    rw [← hcos_eq, Real.arccos_cos hx0.le (by linarith only [hxpi, Real.pi_pos])]
  have harc_pos : 0 < Real.arccos (g * (1 - g * t) / (t - g)) := by
    rw [← hpi_div_m]
    exact hx0
  have hm_eq : (m : ℝ) = Real.pi / Real.arccos (g * (1 - g * t) / (t - g)) := by
    rw [← hpi_div_m, div_div_cancel₀ Real.pi_pos.ne']
  have hF_eq : Real.pi / 2 - areaAngleFn w (Real.pi / m) =
      Real.arccos (g * Real.sqrt (1 - t ^ 2) / (t - g)) := by
    rw [areaAngleFn_def, funcF_def, ← Real.arccos_eq_pi_div_two_sub_arcsin]
  rw [funcH_def, show Real.tanh w = t from rfl]
  change (m - 2 : ℝ) * Real.pi - 2 * (m : ℝ) * areaAngleFn w (Real.pi / m) =
    2 * Real.pi * (Real.arccos (g * Real.sqrt (1 - t ^ 2) / (t - g)) /
      Real.arccos (g * (1 - g * t) / (t - g)) - 1)
  have hm_ne : Real.arccos (g * (1 - g * t) / (t - g)) ≠ 0 := harc_pos.ne'
  calc (m - 2 : ℝ) * Real.pi - 2 * (m : ℝ) * areaAngleFn w (Real.pi / m)
      = 2 * (m : ℝ) * (Real.pi / 2 - areaAngleFn w (Real.pi / m)) - 2 * Real.pi := by ring
    _ = 2 * (Real.pi / Real.arccos (g * (1 - g * t) / (t - g))) *
          Real.arccos (g * Real.sqrt (1 - t ^ 2) / (t - g)) - 2 * Real.pi := by
        rw [hF_eq, ← hm_eq]
    _ = 2 * Real.pi *
          (Real.arccos (g * Real.sqrt (1 - t ^ 2) / (t - g)) /
            Real.arccos (g * (1 - g * t) / (t - g)) - 1) := by
        field_simp

/-- **Corollary 4.3, Part 1 (`main.tex`, lines 356–404)**:
The area of a regular `(2k + 1)`-gon of fixed thickness `w > 0` is a strictly increasing function
of `k` (for `k ≥ 1`). -/
theorem regularOddPolygon_area_strictMono {w : ℝ} (hw : 0 < w)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hklt : k₁ < k₂)
    (P₁ : CompactConvexPolygon (2 * k₁ + 1)) (P₂ : CompactConvexPolygon (2 * k₂ + 1))
    (hP₁ : IsRegularOddPolygon P₁ w) (hP₂ : IsRegularOddPolygon P₂ w) :
    (MeasureTheory.volume P₁.carrier).toReal < (MeasureTheory.volume P₂.carrier).toReal := by
  rw [hP₁.area_eq, hP₂.area_eq,
    regularAreaExpr_eq_funcH hw (by omega), regularAreaExpr_eq_funcH hw (by omega)]
  have hx₁_pos : 0 < Real.pi / ((2 * k₁ + 1 : ℕ) : ℝ) := by positivity
  have hx₂_pos : 0 < Real.pi / ((2 * k₂ + 1 : ℕ) : ℝ) := by positivity
  have hn₁_ge : (3 : ℝ) ≤ ((2 * k₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * k₁ + 1)
  have hn_lt : ((2 * k₁ + 1 : ℕ) : ℝ) < ((2 * k₂ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * k₁ + 1 < 2 * k₂ + 1)
  have hx₁_pi : Real.pi / ((2 * k₁ + 1 : ℕ) : ℝ) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith only [hn₁_ge])
  have hx_lt : Real.pi / ((2 * k₂ + 1 : ℕ) : ℝ) < Real.pi / ((2 * k₁ + 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) hn_lt
  have hx₂_pi : Real.pi / ((2 * k₂ + 1 : ℕ) : ℝ) < Real.pi / 2 := lt_trans hx_lt hx₁_pi
  have hg_lt : funcG w (Real.pi / ((2 * k₁ + 1 : ℕ) : ℝ)) <
      funcG w (Real.pi / ((2 * k₂ + 1 : ℕ) : ℝ)) :=
    strictAntiOn_funcG hw ⟨hx₂_pos.le, hx₂_pi⟩ ⟨hx₁_pos.le, hx₁_pi⟩ hx_lt
  have hcos₁ : 0 < Real.cos (Real.pi / ((2 * k₁ + 1 : ℕ) : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx₁_pos, Real.pi_pos], hx₁_pi⟩
  have hcos₂ : 0 < Real.cos (Real.pi / ((2 * k₂ + 1 : ℕ) : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx₂_pos, Real.pi_pos], hx₂_pi⟩
  have hg₁_mem : funcG w (Real.pi / ((2 * k₁ + 1 : ℕ) : ℝ)) ∈ Set.Ioo 0 (funcGZero w) :=
    ⟨(funcG_mem_Ioo hw hcos₁).1, funcG_lt_funcGZero hw hx₁_pos hx₁_pi⟩
  have hg₂_mem : funcG w (Real.pi / ((2 * k₂ + 1 : ℕ) : ℝ)) ∈ Set.Ioo 0 (funcGZero w) :=
    ⟨(funcG_mem_Ioo hw hcos₂).1, funcG_lt_funcGZero hw hx₂_pos hx₂_pi⟩
  have hh_lt : funcH w (funcG w (Real.pi / ((2 * k₁ + 1 : ℕ) : ℝ))) <
      funcH w (funcG w (Real.pi / ((2 * k₂ + 1 : ℕ) : ℝ))) :=
    strictMonoOn_funcH hw hg₁_mem hg₂_mem hg_lt
  nlinarith only [Real.pi_pos, hh_lt]

/-- Value of the derivative formula of `areaAngleFn w` at `x = 0`, equal to `-cosh (w / 2)`. -/
private lemma areaAngleFn_derivFormula_zero {w : ℝ} (hw : 0 < w) :
    -Real.sqrt ((1 - Real.tanh w ^ 2) * (1 - funcG w 0 ^ 2)) /
        (1 + funcG w 0 ^ 2 - 2 * Real.tanh w * funcG w 0) =
      -Real.cosh (w / 2) := by
  rw [funcG_zero_eq, funcGZero_eq_tanh_half hw]
  set v := Real.tanh (w / 2)
  have hv_pos : 0 < v := tanh_pos (half_pos hw)
  have hv_lt : v < 1 := tanh_lt_one (w / 2)
  have hdouble : Real.tanh w = 2 * v / (1 + v ^ 2) := by
    have hs : Real.sinh w = 2 * Real.sinh (w / 2) * Real.cosh (w / 2) := by
      have h := Real.sinh_two_mul (w / 2)
      rwa [show 2 * (w / 2) = w by ring] at h
    have hc : Real.cosh w = Real.cosh (w / 2) ^ 2 + Real.sinh (w / 2) ^ 2 := by
      have h := Real.cosh_two_mul (w / 2)
      rwa [show 2 * (w / 2) = w by ring] at h
    dsimp only [v]
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hs, hc]
    have hc2 : Real.cosh (w / 2) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp
  have h1v2 : 0 < 1 - v ^ 2 := by nlinarith only [hv_pos, hv_lt]
  have h1pv2 : 0 < 1 + v ^ 2 := by positivity
  have h1t2 : 1 - Real.tanh w ^ 2 = ((1 - v ^ 2) / (1 + v ^ 2)) ^ 2 := by
    rw [hdouble]
    field_simp
    ring
  have hnum : Real.sqrt ((1 - Real.tanh w ^ 2) * (1 - v ^ 2)) =
      (1 - v ^ 2) / (1 + v ^ 2) * Real.sqrt (1 - v ^ 2) := by
    rw [h1t2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg h1v2.le h1pv2.le)]
  have hden : 1 + v ^ 2 - 2 * Real.tanh w * v = (1 - v ^ 2) ^ 2 / (1 + v ^ 2) := by
    rw [hdouble]
    field_simp
    ring
  have hcosh_v : Real.cosh (w / 2) = 1 / Real.sqrt (1 - v ^ 2) := by
    have hcs : Real.cosh (w / 2) ^ 2 - Real.sinh (w / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hs : Real.sinh (w / 2) = v * Real.cosh (w / 2) := by
      dsimp only [v]
      rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
    rw [hs] at hcs
    have hsq : (Real.cosh (w / 2) * Real.sqrt (1 - v ^ 2)) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt h1v2.le]
      linear_combination hcs
    have hprod_pos : 0 < Real.cosh (w / 2) * Real.sqrt (1 - v ^ 2) :=
      mul_pos (Real.cosh_pos (w / 2)) (Real.sqrt_pos.2 h1v2)
    have hprod : Real.cosh (w / 2) * Real.sqrt (1 - v ^ 2) = 1 := by
      nlinarith only [hprod_pos, hsq]
    exact eq_one_div_of_mul_eq_one_left hprod
  rw [hnum, hden, hcosh_v]
  have h1v2_ne : 1 - v ^ 2 ≠ 0 := h1v2.ne'
  have hs1v2_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1v2).ne'
  have h1pv2_ne : 1 + v ^ 2 ≠ 0 := h1pv2.ne'
  have hsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1v2.le
  field_simp
  rw [hsq]

/-- Right derivative of `areaAngleFn w` at `0`: `(F_w(x) - π / 2) / x → -cosh (w / 2)` as
`x → 0⁺`. -/
private lemma tendsto_areaAngleFn_slope_zero {w : ℝ} (hw : 0 < w) :
    Filter.Tendsto (fun x ↦ (areaAngleFn w x - areaAngleFn w 0) / x)
      (𝓝[>] 0) (𝓝 (-Real.cosh (w / 2))) := by
  let F' : ℝ → ℝ := fun z ↦
    -Real.sqrt ((1 - Real.tanh w ^ 2) * (1 - funcG w z ^ 2)) /
      (1 + funcG w z ^ 2 - 2 * Real.tanh w * funcG w z)
  have ht_pos : 0 < Real.tanh w := tanh_pos hw
  have ht_lt : Real.tanh w < 1 := tanh_lt_one w
  have hv_lt_t : funcGZero w < Real.tanh w := (funcGZero_mem_Ioo hw).2.1
  have hv_lt_1 : funcGZero w < 1 := lt_trans hv_lt_t ht_lt
  have hcont_g : ContinuousAt (funcG w) 0 := by
    rw [show funcG w = fun z ↦
        (1 + Real.cos z - Real.sqrt ((1 + Real.cos z) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos z)) /
          (2 * Real.tanh w)
      from funext fun z ↦ by rw [funcG_def, funcR_def]]
    refine ((continuousAt_const.add Real.continuous_cos.continuousAt).sub ?_).div_const _
    exact Real.continuous_sqrt.continuousAt.comp (ContinuousAt.sub
      ((continuousAt_const.add Real.continuous_cos.continuousAt).pow 2)
      (continuousAt_const.mul Real.continuous_cos.continuousAt))
  have hden0 : 1 + funcG w 0 ^ 2 - 2 * Real.tanh w * funcG w 0 ≠ 0 := by
    rw [funcG_zero_eq]
    have h1 : 0 < 1 + funcGZero w ^ 2 - 2 * Real.tanh w * funcGZero w := by
      nlinarith only [ht_pos, ht_lt, (funcGZero_mem_Ioo hw).1, hv_lt_1, sq_nonneg (1 - funcGZero w)]
    exact h1.ne'
  have hcont_F' : ContinuousAt F' 0 := by
    dsimp only [F']
    refine ContinuousAt.div ?_ ?_ hden0
    · refine ContinuousAt.neg (Real.continuous_sqrt.continuousAt.comp ?_)
      exact continuousAt_const.mul (continuousAt_const.sub (hcont_g.pow 2))
    · exact (continuousAt_const.add (hcont_g.pow 2)).sub (continuousAt_const.mul hcont_g)
  have htend_F' : Filter.Tendsto F' (𝓝[>] 0) (𝓝 (-Real.cosh (w / 2))) := by
    have h0 : Filter.Tendsto F' (𝓝[Set.Ioi 0] 0) (𝓝 (F' 0)) :=
      hcont_F'.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [show F' 0 = -Real.cosh (w / 2) from areaAngleFn_derivFormula_zero hw] at h0
  rw [Metric.tendsto_nhds] at htend_F' ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hF'⟩ := (Metric.nhdsWithin_basis_ball (s := Set.Ioi (0 : ℝ))).mem_iff.1
    (htend_F' ε hε)
  refine (Metric.nhdsWithin_basis_ball (s := Set.Ioi (0 : ℝ))).mem_iff.2
    ⟨min δ₁ (Real.pi / 2), lt_min hδ₁ Real.pi_div_two_pos, ?_⟩
  intro x hx
  have hx_pos : 0 < x := hx.2
  have hx_lt_min : x < min δ₁ (Real.pi / 2) := by
    have h1 := Metric.mem_ball.1 hx.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at h1
    exact h1
  have hx_lt_pi : x < Real.pi / 2 := lt_of_lt_of_le hx_lt_min (min_le_right _ _)
  have hcont_x : ContinuousOn (areaAngleFn w) (Set.Icc 0 x) :=
    (continuousOn_areaAngleFn hw).mono fun z hz ↦ ⟨hz.1, hz.2.trans_lt hx_lt_pi⟩
  have hderiv_x : ∀ c ∈ Set.Ioo 0 x, HasDerivAt (areaAngleFn w) (F' c) c := fun c hc ↦
    hasDerivAt_areaAngleFn hw hc.1 (hc.2.trans hx_lt_pi)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (areaAngleFn w) F' hx_pos hcont_x hderiv_x
  rw [sub_zero] at hslope
  change dist ((areaAngleFn w x - areaAngleFn w 0) / x) (-Real.cosh (w / 2)) < ε
  rw [← hslope]
  refine hF' ⟨Metric.mem_ball.2 ?_, hc.1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
  exact lt_of_lt_of_le (hc.2.trans hx_lt_min) (min_le_left _ _)

/-- **Corollary 4.3, Part 2 (limit)**:
`(m - 2) π - 2 m F_w(π / m) → 2 π (cosh (w / 2) - 1)` as `m → ∞` (`main.tex`, line 408). -/
theorem regular_area_tendsto_disk_area {w : ℝ} (hw : 0 < w) :
    Filter.Tendsto
      (fun m : ℕ ↦ (m - 2 : ℝ) * Real.pi - 2 * (m : ℝ) * areaAngleFn w (Real.pi / m))
      Filter.atTop (𝓝 (2 * Real.pi * (Real.cosh (w / 2) - 1))) := by
  have h_arg : Filter.Tendsto (fun m : ℕ ↦ Real.pi / (m : ℝ)) Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨(tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop),
       Filter.eventually_atTop.2 ⟨1, fun m hm ↦ by
         have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
         exact div_pos Real.pi_pos hm0⟩⟩
  have h_slope := (tendsto_areaAngleFn_slope_zero hw).comp h_arg
  have h_neg := h_slope.neg
  have h_sub := h_neg.sub_const (1 : ℝ)
  have h_mul := h_sub.const_mul (2 * Real.pi)
  have h_target :
      2 * Real.pi * (- -Real.cosh (w / 2) - 1) = 2 * Real.pi * (Real.cosh (w / 2) - 1) := by
    ring
  rw [h_target] at h_mul
  refine h_mul.congr' (Filter.eventually_atTop.2 ⟨1, fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  dsimp only [Function.comp_def]
  rw [areaAngleFn_zero hw]
  field_simp [Real.pi_pos.ne', hm_ne]
  ring

/-- **Corollary 4.3, Part 3 (`main.tex`, lines 357 and 406–410)**:
Every ordinary reduced hyperbolic `n`-gon `P` of thickness `w` has strictly smaller area than a
hyperbolic circular disk of radius `w / 2`, namely
`area(P) < 2 π (cosh (w / 2) - 1) = area(B(z, w / 2))`. -/
theorem area_lt_disk_area {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (hP : P.IsOrdinaryReduced w) (z : ℍ) :
    (MeasureTheory.volume P.carrier).toReal < 2 * Real.pi * (Real.cosh (w / 2) - 1) ∧
      (MeasureTheory.volume P.carrier).toReal <
        (MeasureTheory.volume (Metric.ball z (w / 2))).toReal := by
  have hw : 0 < w := hP.pos_width
  obtain ⟨m, rfl⟩ := hP.odd
  have hm1 : 1 ≤ m := by
    have h3 := P.three_le
    omega
  obtain ⟨P_reg, hReg⟩ := exists_isRegularOddPolygon hP.odd P.three_le hw
  have hle : (MeasureTheory.volume P.carrier).toReal ≤
      (MeasureTheory.volume P_reg.carrier).toReal :=
    (area_le_regular_and_eq_iff P P_reg hP hReg).1
  obtain ⟨P_next, hNext⟩ :=
    exists_isRegularOddPolygon (⟨m + 1, by omega⟩ : Odd (2 * (m + 1) + 1)) (by omega) hw
  have hlt_next : (MeasureTheory.volume P_reg.carrier).toReal <
      (MeasureTheory.volume P_next.carrier).toReal :=
    regularOddPolygon_area_strictMono hw hm1 (Nat.lt_succ_self m) P_reg P_next hReg hNext
  have hseq_mono : Monotone fun k : ℕ ↦
      ((2 * (k + 1) + 1 : ℕ) - 2 : ℝ) * Real.pi -
        2 * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
          areaAngleFn w (Real.pi / ((2 * (k + 1) + 1 : ℕ) : ℝ)) := by
    intro k₁ k₂ hk
    rcases eq_or_lt_of_le hk with rfl | hkl
    · exact le_rfl
    · obtain ⟨Q₁, hQ₁⟩ :=
        exists_isRegularOddPolygon (⟨k₁ + 1, by ring⟩ : Odd (2 * (k₁ + 1) + 1)) (by omega) hw
      obtain ⟨Q₂, hQ₂⟩ :=
        exists_isRegularOddPolygon (⟨k₂ + 1, by ring⟩ : Odd (2 * (k₂ + 1) + 1)) (by omega) hw
      have hstrict :=
        regularOddPolygon_area_strictMono hw (by omega) (by omega : k₁ + 1 < k₂ + 1) Q₁ Q₂ hQ₁ hQ₂
      rw [hQ₁.area_eq, hQ₂.area_eq] at hstrict
      exact hstrict.le
  have htend_odd : Filter.Tendsto (fun k : ℕ ↦
      ((2 * (k + 1) + 1 : ℕ) - 2 : ℝ) * Real.pi -
        2 * ((2 * (k + 1) + 1 : ℕ) : ℝ) *
          areaAngleFn w (Real.pi / ((2 * (k + 1) + 1 : ℕ) : ℝ)))
      Filter.atTop (𝓝 (2 * Real.pi * (Real.cosh (w / 2) - 1))) := by
    refine (regular_area_tendsto_disk_area hw).comp ?_
    exact Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hnext_le_lim : (MeasureTheory.volume P_next.carrier).toReal ≤
      2 * Real.pi * (Real.cosh (w / 2) - 1) := by
    have hle_lim := hseq_mono.ge_of_tendsto htend_odd m
    simpa [hNext.area_eq] using hle_lim
  have hlt_disk : (MeasureTheory.volume P.carrier).toReal <
      2 * Real.pi * (Real.cosh (w / 2) - 1) :=
    lt_of_le_of_lt hle (lt_of_lt_of_le hlt_next hnext_le_lim)
  refine ⟨hlt_disk, ?_⟩
  rw [UpperHalfPlane.volume_ball_eq z (half_pos hw).le,
    ENNReal.toReal_ofReal (by
      have hc : 1 ≤ Real.cosh (w / 2) := Real.one_le_cosh _
      nlinarith only [Real.pi_pos, hc])]
  exact hlt_disk

end Papers.arxiv_2403_11360
