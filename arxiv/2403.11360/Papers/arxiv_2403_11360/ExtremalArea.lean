/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Sagmeister, "On the area of ordinary
   hyperbolic reduced polygons", arXiv:2403.11360 (v2), https://arxiv.org/abs/2403.11360v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11360.RegularPolygonExistence
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Extremal Area of Ordinary Hyperbolic Reduced Polygons

Formalizes Section 4, Theorem 4.2 (`\label{thm:extremum}`, `main.tex`, lines 286–353) and the
Introduction Theorem (`main.tex`, lines 126–128) of Ádám Sagmeister, *On the area of ordinary
hyperbolic reduced polygons* (`arXiv:2403.11360v2`):
1. Analyticity, first derivative `F_w'(x) = -√((1 - t²)(1 - u²)) / (1 + u² - 2 t u) < 0`
   (where `t = tanh w` and `u = g_w(x)`), and second derivative `F_w''(x) > 0` on `(0, π / 2)`
   (`strictConvexOn_areaAngleFn` / `strictConcaveOn_neg_areaAngleFn`).
2. Strictly decreasing monotonicity of `F_w` on `[0, π / 2)` (`strictAntiOn_areaAngleFn`).
3. Jensen's inequality with `∑ φ_i ≤ π` yielding Theorem 4.2 (`area_le_regular_and_eq_iff`):
   among ordinary reduced `n`-gons of thickness `w`, regular odd `n`-gons `\widetilde{R}` maximize
   area, with equality if and only if `R` is hyperbolically congruent to `\widetilde{R}`.
4. The Introduction Theorem (`exists_regularOddPolygon_maximizing_area`), proving existence of a
   regular odd `n`-gon of thickness `w` maximizing area among all ordinary reduced `n`-gons of
   thickness `w`.

## Main declarations

* `Papers.arxiv_2403_11360.funcGZero`
* `Papers.arxiv_2403_11360.funcGZero_eq_tanh_half`
* `Papers.arxiv_2403_11360.funcG_lt_funcGZero`
* `Papers.arxiv_2403_11360.areaAngleFn_zero`
* `Papers.arxiv_2403_11360.hasDerivAt_areaAngleFn`
* `Papers.arxiv_2403_11360.strictAntiOn_areaAngleFn`
* `Papers.arxiv_2403_11360.strictConvexOn_areaAngleFn`
* `Papers.arxiv_2403_11360.strictConcaveOn_neg_areaAngleFn`
* `Papers.arxiv_2403_11360.area_le_regular_and_eq_iff`
* `Papers.arxiv_2403_11360.exists_regularOddPolygon_maximizing_area`

## Source correspondence

* `main.tex` (v1), Section 1 Theorem (lines 126–128) and
  Section 4, Theorem 4.2 (`\label{thm:extremum}`, lines 286–353). Note that in the manuscript
  proof of Theorem 4.2, line 303 says "$F_w$ is concave" as a slip for convex (consistent with
  line 325 stating "$-F_w$ is strictly concave"), and lines 316–320 omit denominator factors in
  the intermediate display for $F_w''(x)$; the formal proof differentiates the simplified closed
  form for $F_w'(x)$ directly.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise

namespace Papers.arxiv_2403_11360

/-! ### Auxiliary Bounds and Derivatives for `funcR`, `funcG`, and `areaAngleFn` -/

/-- Upper endpoint `g_w(0) = (1 - √(1 - tanh² w)) / tanh w` (equal to `tanh (w / 2)`). -/
def funcGZero (w : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - Real.tanh w ^ 2)) / Real.tanh w

/-- Unfolded definition of `funcGZero`. -/
theorem funcGZero_def (w : ℝ) :
    funcGZero w = (1 - Real.sqrt (1 - Real.tanh w ^ 2)) / Real.tanh w := by
  rfl

/-- `funcG w 0 = funcGZero w`. -/
theorem funcG_zero_eq (w : ℝ) : funcG w 0 = funcGZero w := by
  rw [funcG_def, funcR_def, funcGZero_def, Real.cos_zero]
  have h1 : (1 + (1 : ℝ)) ^ 2 - 4 * Real.tanh w ^ 2 * 1 =
      4 * (1 - Real.tanh w ^ 2) := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, Real.sqrt_mul (by norm_num), hsqrt4]
  ring

/-- `funcGZero w = tanh (w / 2)` for all `0 < w`. -/
theorem funcGZero_eq_tanh_half {w : ℝ} (hw : 0 < w) :
    funcGZero w = Real.tanh (w / 2) := by
  set t := Real.tanh w
  set v := Real.tanh (w / 2)
  have ht_pos : 0 < t := tanh_pos hw
  have hv_pos : 0 < v := tanh_pos (half_pos hw)
  have hv_lt : v < 1 := tanh_lt_one (w / 2)
  have hdouble : t = 2 * v / (1 + v ^ 2) := by
    have hs : Real.sinh w = 2 * Real.sinh (w / 2) * Real.cosh (w / 2) := by
      have h := Real.sinh_two_mul (w / 2)
      rwa [show 2 * (w / 2) = w by ring] at h
    have hc : Real.cosh w = Real.cosh (w / 2) ^ 2 + Real.sinh (w / 2) ^ 2 := by
      have h := Real.cosh_two_mul (w / 2)
      rwa [show 2 * (w / 2) = w by ring] at h
    dsimp only [t, v]
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hs, hc]
    have hc2 : Real.cosh (w / 2) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp
  have hden_v : 0 < 1 + v ^ 2 := by positivity
  have h1t2 : 1 - t ^ 2 = ((1 - v ^ 2) / (1 + v ^ 2)) ^ 2 := by
    rw [hdouble]
    field_simp
    ring
  have hsqrt : Real.sqrt (1 - t ^ 2) = (1 - v ^ 2) / (1 + v ^ 2) := by
    rw [h1t2, Real.sqrt_sq (div_nonneg (by nlinarith only [hv_pos, hv_lt]) hden_v.le)]
  rw [funcGZero_def, show Real.tanh w = t from rfl, hsqrt, hdouble]
  field_simp
  ring

/-- Strict bounds `0 < funcGZero w < tanh w < 1` for `0 < w`. -/
theorem funcGZero_mem_Ioo {w : ℝ} (hw : 0 < w) :
    0 < funcGZero w ∧ funcGZero w < Real.tanh w ∧ Real.tanh w < 1 := by
  set t := Real.tanh w
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have hv : funcGZero w = Real.tanh (w / 2) := funcGZero_eq_tanh_half hw
  have hv_pos : 0 < funcGZero w := hv ▸ tanh_pos (half_pos hw)
  have hlt_t : funcGZero w < t := by
    rw [hv]
    set v := Real.tanh (w / 2)
    have hv_lt : v < 1 := tanh_lt_one (w / 2)
    have hc : Real.tanh w = 2 * v / (1 + v ^ 2) := by
      have hs : Real.sinh w = 2 * Real.sinh (w / 2) * Real.cosh (w / 2) := by
        have h := Real.sinh_two_mul (w / 2)
        rwa [show 2 * (w / 2) = w by ring] at h
      have hch : Real.cosh w = Real.cosh (w / 2) ^ 2 + Real.sinh (w / 2) ^ 2 := by
        have h := Real.cosh_two_mul (w / 2)
        rwa [show 2 * (w / 2) = w by ring] at h
      dsimp only [v]
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hs, hch]
      have hc2 : Real.cosh (w / 2) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp
    change v < t
    have ht_eq : t = 2 * v / (1 + v ^ 2) := hc
    rw [ht_eq, lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hv_pos]
  exact ⟨hv_pos, hlt_t, ht_lt⟩

/-- Bundled bounds for `x ∈ (0, π / 2)` and `w > 0`: positivity of `cos x`, `sin x`, `tanh w < 1`,
and `0 < funcG w x < tanh w`. -/
private lemma angle_funcG_bounds {w x : ℝ} (hw : 0 < w) (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    0 < Real.cos x ∧ 0 < Real.sin x ∧ 0 < Real.tanh w ∧ Real.tanh w < 1 ∧
      0 < funcG w x ∧ funcG w x < Real.tanh w := by
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx0, Real.pi_pos], hxpi⟩
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith only [hxpi, Real.pi_pos])
  have hg_mem := funcG_mem_Ioo hw hcos_pos
  exact ⟨hcos_pos, hsin_pos, tanh_pos hw, tanh_lt_one w, hg_mem.1, hg_mem.2⟩

/-- For `x ∈ (0, π / 2)`, `funcG w x < funcGZero w`. -/
theorem funcG_lt_funcGZero {w x : ℝ} (hw : 0 < w) (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    funcG w x < funcGZero w := by
  obtain ⟨hcos_pos, hsin_pos, ht_pos, ht_lt, hg_pos, hg_lt_t⟩ := angle_funcG_bounds hw hx0 hxpi
  have hcos_lt : Real.cos x < 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hsin_pos]
  set t := Real.tanh w
  set g := funcG w x
  set v := funcGZero w
  have hv_mem := funcGZero_mem_Ioo hw
  have hv_lt_t : v < t := hv_mem.2.1
  have hquad_g := funcG_quadratic_eq hw hcos_pos.le
  have hv_quad : t * v ^ 2 - 2 * v + t = 0 := by
    have hg0 : funcG w 0 = v := funcG_zero_eq w
    have hq0 := funcG_quadratic_eq hw (by rw [Real.cos_zero]; norm_num)
    rw [Real.cos_zero, hg0] at hq0
    linarith only [hq0]
  have hid : (1 - Real.cos x) * (t - g) = (v - g) * (2 - t * (v + g)) := by
    linear_combination hv_quad - hquad_g
  have h2_pos : 0 < 2 - t * (v + g) := by
    have hv1 : v < 1 := lt_trans hv_lt_t ht_lt
    have hg1 : g < 1 := lt_trans hg_lt_t ht_lt
    nlinarith only [ht_pos, ht_lt, hv_mem.1, hv1, hg_pos, hg1]
  have hlhs_pos : 0 < (1 - Real.cos x) * (t - g) :=
    mul_pos (sub_pos.2 hcos_lt) (sub_pos.2 hg_lt_t)
  have hvg_pos : 0 < v - g := by nlinarith only [hid, hlhs_pos, h2_pos]
  exact sub_pos.1 hvg_pos

/-- Algebraic identity `(t - u)² - (1 - t²) u² = t (t u² - 2 u + t)`. -/
private lemma sub_sq_sub_mul_sq (t u : ℝ) :
    (t - u) ^ 2 - (1 - t ^ 2) * u ^ 2 = t * (t * u ^ 2 - 2 * u + t) := by
  ring

/-- Positivity of `tanh w · u² - 2 u + tanh w` for `u < funcGZero w` and `0 < w`. -/
private lemma quad_den_pos_of_mem_Ioo {w u : ℝ} (hw : 0 < w)
    (huv : u < funcGZero w) :
    0 < Real.tanh w * u ^ 2 - 2 * u + Real.tanh w := by
  set t := Real.tanh w
  set v := funcGZero w
  have ht_pos : 0 < t := tanh_pos hw
  have hv_mem := funcGZero_mem_Ioo hw
  have hv_quad : t * v ^ 2 - 2 * v + t = 0 := by
    have hq0 := funcG_quadratic_eq hw (by rw [Real.cos_zero]; norm_num)
    rw [Real.cos_zero, funcG_zero_eq] at hq0
    linarith only [hq0]
  have hfact : (t * u ^ 2 - 2 * u + t) - (t * v ^ 2 - 2 * v + t) =
      (v - u) * (2 - t * (u + v)) := by ring
  rw [hv_quad, sub_zero] at hfact
  rw [hfact]
  have h2_pos : 0 < 2 - t * (u + v) := by
    have ht1 : t < 1 := hv_mem.2.2
    have hv1 : v < 1 := lt_trans hv_mem.2.1 ht1
    have hu1 : u < 1 := lt_trans huv hv1
    nlinarith only [ht_pos, ht1, hv_mem.1, hv1, hu1]
  exact mul_pos (sub_pos.2 huv) h2_pos

/-- Positivity of `(tanh w - u)² - (1 - tanh² w) u²` on `(-∞, funcGZero w)`. -/
private lemma funcF_denom_sq_pos {w u : ℝ} (hw : 0 < w) (huv : u < funcGZero w) :
    0 < (Real.tanh w - u) ^ 2 - (1 - Real.tanh w ^ 2) * u ^ 2 := by
  rw [sub_sq_sub_mul_sq]
  exact mul_pos (tanh_pos hw) (quad_den_pos_of_mem_Ioo hw huv)

/-- For `0 < u < funcGZero w`, the `arcsin` argument in `funcF w u` lies in `(0, 1)`. -/
private lemma funcF_arg_mem_Ioo {w u : ℝ} (hw : 0 < w) (hu0 : 0 < u) (huv : u < funcGZero w) :
    u * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - u) ∈ Set.Ioo 0 1 := by
  set t := Real.tanh w
  have ht_pos : 0 < t := tanh_pos hw
  have ht_lt : t < 1 := tanh_lt_one w
  have huv_t : u < t := lt_trans huv (funcGZero_mem_Ioo hw).2.1
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt]
  have hnum : 0 < u * Real.sqrt (1 - t ^ 2) := mul_pos hu0 (Real.sqrt_pos.2 h1t2)
  have hden : 0 < t - u := sub_pos.2 huv_t
  refine ⟨div_pos hnum hden, ?_⟩
  rw [div_lt_one hden]
  have hsq : (u * Real.sqrt (1 - t ^ 2)) ^ 2 < (t - u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1t2.le]
    have hpos := funcF_denom_sq_pos hw huv
    linarith only [hpos]
  nlinarith only [hnum, hden, hsq]

/-- At `x = 0`, `areaAngleFn w 0 = π / 2`. -/
theorem areaAngleFn_zero {w : ℝ} (hw : 0 < w) : areaAngleFn w 0 = Real.pi / 2 := by
  rw [areaAngleFn_def, funcG_zero_eq, funcF_def]
  set t := Real.tanh w
  set v := funcGZero w
  have hv_mem := funcGZero_mem_Ioo hw
  have harg_eq : v * Real.sqrt (1 - t ^ 2) / (t - v) = 1 := by
    have ht_lt : t < 1 := hv_mem.2.2
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith only [tanh_pos hw, ht_lt]
    have hden : 0 < t - v := sub_pos.2 hv_mem.2.1
    have hnum : 0 < v * Real.sqrt (1 - t ^ 2) := mul_pos hv_mem.1 (Real.sqrt_pos.2 h1t2)
    rw [div_eq_one_iff_eq hden.ne']
    have hv_quad : t * v ^ 2 - 2 * v + t = 0 := by
      have hq0 := funcG_quadratic_eq hw (by rw [Real.cos_zero]; norm_num)
      rw [Real.cos_zero, funcG_zero_eq] at hq0
      linarith only [hq0]
    have hsq : (v * Real.sqrt (1 - t ^ 2)) ^ 2 = (t - v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1t2.le]
      have hsub := sub_sq_sub_mul_sq t v
      rw [hv_quad, mul_zero] at hsub
      linarith only [hsub]
    nlinarith only [hnum, hden, hsq]
  rw [harg_eq, Real.arcsin_one]

/-- Key algebraic identities tying `funcR w x`, `sin x`, and `g = funcG w x` together on
`[0, π / 2)`. -/
private lemma funcR_and_sin_identities {w x : ℝ} (hw : 0 < w) (hx_pos : 0 ≤ Real.cos x) :
    let t := Real.tanh w
    let g := funcG w x
    (t - g) * funcR w x = t * (1 + g ^ 2 - 2 * t * g) ∧
      t * (t * g ^ 2 - 2 * g + t) * (1 - g ^ 2) = Real.sin x ^ 2 * (t - g) ^ 2 := by
  set t := Real.tanh w
  set g := funcG w x
  have ht_pos : 0 < t := tanh_pos hw
  have hquad := funcG_quadratic_eq hw hx_pos
  have hr_eq : funcR w x = 1 + Real.cos x - 2 * t * g := by
    have hg := funcG_def w x
    change g = (1 + Real.cos x - funcR w x) / (2 * t) at hg
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hmul := congrArg (2 * t * ·) hg
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    linarith only [hmul]
  have hid1 : (t - g) * funcR w x = t * (1 + g ^ 2 - 2 * t * g) := by
    rw [hr_eq]
    linear_combination hquad
  have hcos_mul : Real.cos x * (t - g) = g * (1 - t * g) := by
    linear_combination hquad
  have hid2 : t * (t * g ^ 2 - 2 * g + t) * (1 - g ^ 2) = Real.sin x ^ 2 * (t - g) ^ 2 := by
    have hsin : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    rw [hsin]
    calc t * (t * g ^ 2 - 2 * g + t) * (1 - g ^ 2)
        = (t - g) ^ 2 - (g * (1 - t * g)) ^ 2 := by ring
      _ = (t - g) ^ 2 - (Real.cos x * (t - g)) ^ 2 := by rw [← hcos_mul]
      _ = (1 - Real.cos x ^ 2) * (t - g) ^ 2 := by ring
  exact ⟨hid1, hid2⟩

/-- Derivative of `funcR w` wherever `0 ≤ cos x`. -/
theorem hasDerivAt_funcR {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ Real.cos x) :
    HasDerivAt (funcR w)
      (-(Real.sin x * (1 + Real.cos x - 2 * Real.tanh w ^ 2)) / funcR w x) x := by
  have hdisc := discriminant_pos hw hx
  have hinner : HasDerivAt (fun z ↦ (1 + Real.cos z) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos z)
      (2 * (1 + Real.cos x) * (-Real.sin x) - 4 * Real.tanh w ^ 2 * (-Real.sin x)) x := by
    have hcos := Real.hasDerivAt_cos x
    have h1 := ((hasDerivAt_const x (1 : ℝ)).fun_add hcos).pow 2
    have h2 := (hasDerivAt_const x (4 * Real.tanh w ^ 2)).fun_mul hcos
    convert h1.fun_sub h2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add, zero_mul]
  have hsqrt := hinner.sqrt hdisc.ne'
  rw [show funcR w = fun y ↦ Real.sqrt ((1 + Real.cos y) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos y)
    from funext (funcR_def w)]
  convert hsqrt using 1
  change -(Real.sin x * (1 + Real.cos x - 2 * Real.tanh w ^ 2)) /
      Real.sqrt ((1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x) =
    (2 * (1 + Real.cos x) * -Real.sin x - 4 * Real.tanh w ^ 2 * -Real.sin x) /
      (2 * Real.sqrt ((1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x))
  ring

/-- Derivative of `funcG w` wherever `0 ≤ cos x`:
`g_w'(x) = -sin x · (tanh w - g_w(x)) / r_w(x)`. -/
theorem hasDerivAt_funcG {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ Real.cos x) :
    HasDerivAt (funcG w) (-Real.sin x * (Real.tanh w - funcG w x) / funcR w x) x := by
  set t := Real.tanh w
  have ht_pos : 0 < t := tanh_pos hw
  have hnum : HasDerivAt (fun z ↦ 1 + Real.cos z - funcR w z)
      (-Real.sin x - (-(Real.sin x * (1 + Real.cos x - 2 * t ^ 2)) / funcR w x)) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_cos x)
    convert h1.fun_sub (hasDerivAt_funcR hw hx) using 1
    ring
  have hdiv := hnum.div_const (2 * t)
  rw [show funcG w = fun z ↦ (1 + Real.cos z - funcR w z) / (2 * t) from funext (funcG_def w)]
  convert hdiv using 1
  have hr_ne : funcR w x ≠ 0 := (funcR_pos hw hx).ne'
  have ht_ne : t ≠ 0 := ht_pos.ne'
  change -Real.sin x * (t - (1 + Real.cos x - funcR w x) / (2 * t)) / funcR w x =
    (-Real.sin x - -(Real.sin x * (1 + Real.cos x - 2 * t ^ 2)) / funcR w x) / (2 * t)
  have hsq : funcR w x ^ 2 = (1 + Real.cos x) ^ 2 - 4 * t ^ 2 * Real.cos x := by
    rw [funcR_def]
    exact Real.sq_sqrt (discriminant_pos hw hx).le
  field_simp
  ring

/-- Derivative of `areaAngleFn w` on `(0, π / 2)`:
`F_w'(x) = -√((1 - tanh² w)(1 - g_w(x)²)) / (1 + g_w(x)² - 2 tanh w · g_w(x))`. -/
theorem hasDerivAt_areaAngleFn {w x : ℝ} (hw : 0 < w) (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    HasDerivAt (areaAngleFn w)
      (-Real.sqrt ((1 - Real.tanh w ^ 2) * (1 - funcG w x ^ 2)) /
        (1 + funcG w x ^ 2 - 2 * Real.tanh w * funcG w x)) x := by
  obtain ⟨hcos_pos, hsin_pos, ht_pos, ht_lt, hg_pos, hg_lt_t⟩ := angle_funcG_bounds hw hx0 hxpi
  set t := Real.tanh w
  set g := funcG w x
  have hg_lt_v : g < funcGZero w := funcG_lt_funcGZero hw hx0 hxpi
  have hg_lt_1 : g < 1 := lt_trans hg_lt_t ht_lt
  have hg_deriv : HasDerivAt (funcG w) (-Real.sin x * (t - g) / funcR w x) x :=
    hasDerivAt_funcG hw hcos_pos.le
  set c := Real.sqrt (1 - t ^ 2)
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt]
  have hc_pos : 0 < c := Real.sqrt_pos.2 h1t2_pos
  have harg_deriv : HasDerivAt (fun z ↦ funcG w z * c / (t - funcG w z))
      (((-Real.sin x * (t - g) / funcR w x) * c * (t - g) -
        g * c * -(-Real.sin x * (t - g) / funcR w x)) / (t - g) ^ 2) x := by
    have hmul := hg_deriv.mul_const c
    have hden : HasDerivAt (fun z ↦ t - funcG w z) (-(-Real.sin x * (t - g) / funcR w x)) x := by
      convert (hasDerivAt_const x t).fun_sub hg_deriv using 1
      ring
    exact hmul.fun_div hden (sub_pos.2 hg_lt_t).ne'
  have harg_Ioo := funcF_arg_mem_Ioo hw hg_pos hg_lt_v
  have harg_ne_neg : g * c / (t - g) ≠ -1 := by linarith only [harg_Ioo.1]
  have harg_ne_pos : g * c / (t - g) ≠ 1 := by linarith only [harg_Ioo.2]
  have hcomp := (Real.hasDerivAt_arcsin harg_ne_neg harg_ne_pos).comp x harg_deriv
  rw [show areaAngleFn w = Real.arcsin ∘ fun z ↦ funcG w z * c / (t - funcG w z) from
    funext fun z ↦ by simp [areaAngleFn_def, funcF_def, c, t]]
  convert hcomp using 1
  obtain ⟨hid1, hid2⟩ := funcR_and_sin_identities hw hcos_pos.le
  have h1g2_pos : 0 < 1 - g ^ 2 := by nlinarith only [hg_pos, hg_lt_1]
  have htg_pos : 0 < t - g := sub_pos.2 hg_lt_t
  have hr_pos : 0 < funcR w x := funcR_pos hw hcos_pos.le
  have hden_pos : 0 < 1 + g ^ 2 - 2 * t * g := by
    nlinarith only [ht_pos, ht_lt, hg_pos, hg_lt_1, sq_nonneg (1 - g)]
  have hquad_den_pos : 0 < t * g ^ 2 - 2 * g + t := quad_den_pos_of_mem_Ioo hw hg_lt_v
  have hsin_tg_eq : Real.sin x * (t - g) =
      Real.sqrt (t * (t * g ^ 2 - 2 * g + t)) * Real.sqrt (1 - g ^ 2) := by
    have hlhs_pos : 0 < Real.sin x * (t - g) := mul_pos hsin_pos htg_pos
    have hrhs_pos : 0 < Real.sqrt (t * (t * g ^ 2 - 2 * g + t)) * Real.sqrt (1 - g ^ 2) :=
      mul_pos (Real.sqrt_pos.2 (mul_pos ht_pos hquad_den_pos)) (Real.sqrt_pos.2 h1g2_pos)
    have hsq : (Real.sin x * (t - g)) ^ 2 =
        (Real.sqrt (t * (t * g ^ 2 - 2 * g + t)) * Real.sqrt (1 - g ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos ht_pos hquad_den_pos).le,
        Real.sq_sqrt h1g2_pos.le]
      exact hid2.symm
    nlinarith only [hlhs_pos, hrhs_pos, hsq]
  have hsqrt_arg : Real.sqrt (1 - (g * c / (t - g)) ^ 2) =
      Real.sqrt (t * (t * g ^ 2 - 2 * g + t)) / (t - g) := by
    have h1 : 1 - (g * c / (t - g)) ^ 2 = t * (t * g ^ 2 - 2 * g + t) / (t - g) ^ 2 := by
      have hc2 : c ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t2_pos.le
      have hsub := sub_sq_sub_mul_sq t g
      field_simp [htg_pos.ne']
      rw [hc2]
      linarith only [hsub]
    rw [h1, Real.sqrt_div (mul_pos ht_pos hquad_den_pos).le, Real.sqrt_sq htg_pos.le]
  have hsqrt_prod : Real.sqrt ((1 - t ^ 2) * (1 - g ^ 2)) = c * Real.sqrt (1 - g ^ 2) :=
    Real.sqrt_mul h1t2_pos.le _
  have hsqrt_tq_ne : Real.sqrt (t * (t * g ^ 2 - 2 * g + t)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos ht_pos hquad_den_pos)).ne'
  rw [hsqrt_arg, hsqrt_prod]
  have hmid : ((-Real.sin x * (t - g) / funcR w x) * c * (t - g) -
      g * c * -(-Real.sin x * (t - g) / funcR w x)) / (t - g) ^ 2 =
      -(Real.sin x * (t - g)) * c * t / (funcR w x * (t - g) ^ 2) := by
    have htg_ne : t - g ≠ 0 := htg_pos.ne'
    have hr_ne : funcR w x ≠ 0 := hr_pos.ne'
    field_simp
    ring
  rw [hmid, hsin_tg_eq]
  have h1 : (t - g) * funcR w x = t * (1 + g ^ 2 - 2 * t * g) := hid1
  have htg_ne : t - g ≠ 0 := htg_pos.ne'
  have hr_ne : funcR w x ≠ 0 := hr_pos.ne'
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hden_ne : 1 + g ^ 2 - 2 * t * g ≠ 0 := hden_pos.ne'
  set sqq := Real.sqrt (t * (t * g ^ 2 - 2 * g + t))
  have hrhs_eq :
      1 / (sqq / (t - g)) * (-(sqq * Real.sqrt (1 - g ^ 2)) * c * t / (funcR w x * (t - g) ^ 2)) =
      -(c * Real.sqrt (1 - g ^ 2)) * (sqq * t) / (sqq * ((t - g) * funcR w x)) := by
    field_simp
  rw [hrhs_eq, h1]
  field_simp

/-- Continuity of `funcR w` on `Set.Ico 0 (π / 2)`. -/
private lemma continuousOn_funcR (w : ℝ) :
    ContinuousOn (funcR w) (Set.Ico 0 (Real.pi / 2)) := by
  rw [show funcR w = fun x ↦ Real.sqrt ((1 + Real.cos x) ^ 2 - 4 * Real.tanh w ^ 2 * Real.cos x)
    from funext (funcR_def w)]
  refine Real.continuous_sqrt.comp_continuousOn ?_
  exact (((continuousOn_const (c := (1 : ℝ))).add Real.continuous_cos.continuousOn).pow 2).sub
    ((continuousOn_const (c := 4 * Real.tanh w ^ 2)).mul Real.continuous_cos.continuousOn)

/-- Continuity of `funcG w` on `Set.Ico 0 (π / 2)`. -/
private lemma continuousOn_funcG (w : ℝ) :
    ContinuousOn (funcG w) (Set.Ico 0 (Real.pi / 2)) := by
  rw [show funcG w = fun x ↦ (1 + Real.cos x - funcR w x) / (2 * Real.tanh w)
    from funext (funcG_def w)]
  exact (((continuousOn_const (c := (1 : ℝ))).add Real.continuous_cos.continuousOn).sub
    (continuousOn_funcR w)).div_const (2 * Real.tanh w)

/-- Continuity of `areaAngleFn w` on `Set.Ico 0 (π / 2)`. -/
theorem continuousOn_areaAngleFn {w : ℝ} (hw : 0 < w) :
    ContinuousOn (areaAngleFn w) (Set.Ico 0 (Real.pi / 2)) := by
  rw [show areaAngleFn w = fun x ↦
      Real.arcsin (funcG w x * Real.sqrt (1 - Real.tanh w ^ 2) / (Real.tanh w - funcG w x))
    from funext fun x ↦ by rw [areaAngleFn_def, funcF_def]]
  refine Real.continuous_arcsin.comp_continuousOn ?_
  refine ContinuousOn.div ((continuousOn_funcG w).mul continuousOn_const)
    ((continuousOn_const (c := Real.tanh w)).sub (continuousOn_funcG w)) fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [funcG_zero_eq]
    exact (sub_pos.2 (funcGZero_mem_Ioo hw).2.1).ne'
  · have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx0, Real.pi_pos], hx.2⟩
    exact (sub_pos.2 (funcG_mem_Ioo hw hcos_pos).2).ne'

/-- `areaAngleFn w` is strictly decreasing on `Set.Ico 0 (π / 2)`. -/
theorem strictAntiOn_areaAngleFn {w : ℝ} (hw : 0 < w) :
    StrictAntiOn (areaAngleFn w) (Set.Ico 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 (Real.pi / 2)) (continuousOn_areaAngleFn hw) ?_
  intro x hx
  rw [interior_Ico] at hx
  have hd := hasDerivAt_areaAngleFn hw hx.1 hx.2
  rw [hd.deriv]
  have hcos_pos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx.1, Real.pi_pos], hx.2⟩
  have hg_mem := funcG_mem_Ioo hw hcos_pos
  have ht_pos : 0 < Real.tanh w := tanh_pos hw
  have ht_lt : Real.tanh w < 1 := tanh_lt_one w
  have hg_lt1 : funcG w x < 1 := lt_trans hg_mem.2 ht_lt
  have h1t2 : 0 < 1 - Real.tanh w ^ 2 := by nlinarith only [ht_pos, ht_lt]
  have h1g2 : 0 < 1 - funcG w x ^ 2 := by nlinarith only [hg_mem.1, hg_lt1]
  have hnum : 0 < Real.sqrt ((1 - Real.tanh w ^ 2) * (1 - funcG w x ^ 2)) :=
    Real.sqrt_pos.2 (mul_pos h1t2 h1g2)
  have hden : 0 < 1 + funcG w x ^ 2 - 2 * Real.tanh w * funcG w x := by
    nlinarith only [ht_pos, ht_lt, hg_mem.1, hg_lt1, sq_nonneg (1 - funcG w x)]
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 hnum) hden

/-- Derivative of the first derivative formula of `areaAngleFn w` on `(0, π / 2)`, showing
`F_w''(x) > 0` (`strictConvexOn_areaAngleFn`). -/
theorem deriv2_areaAngleFn_pos {w x : ℝ} (hw : 0 < w) (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    0 < (deriv^[2] (areaAngleFn w)) x := by
  let F' : ℝ → ℝ := fun z ↦
    -Real.sqrt ((1 - Real.tanh w ^ 2) * (1 - funcG w z ^ 2)) /
      (1 + funcG w z ^ 2 - 2 * Real.tanh w * funcG w z)
  have hagree : Set.EqOn (deriv (areaAngleFn w)) F' (Set.Ioo 0 (Real.pi / 2)) := by
    intro z hz
    exact (hasDerivAt_areaAngleFn hw hz.1 hz.2).deriv
  have hx_nhds : Set.Ioo 0 (Real.pi / 2) ∈ nhds x :=
    isOpen_Ioo.mem_nhds ⟨hx0, hxpi⟩
  have hderiv_eq : deriv (deriv (areaAngleFn w)) x = deriv F' x :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hx_nhds hagree)
  change 0 < deriv (deriv (areaAngleFn w)) x
  rw [hderiv_eq]
  obtain ⟨hcos_pos, hsin_pos, ht_pos, ht_lt, hg_pos, hg_lt_t⟩ := angle_funcG_bounds hw hx0 hxpi
  set t := Real.tanh w
  set g := funcG w x
  have hg_lt_v : g < funcGZero w := funcG_lt_funcGZero hw hx0 hxpi
  have hg_lt_1 : g < 1 := lt_trans hg_lt_t ht_lt
  have hr_pos : 0 < funcR w x := funcR_pos hw hcos_pos.le
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt]
  have h1g2_pos : 0 < 1 - g ^ 2 := by nlinarith only [hg_pos, hg_lt_1]
  have hden_pos : 0 < 1 + g ^ 2 - 2 * t * g := by
    nlinarith only [ht_pos, ht_lt, hg_pos, hg_lt_1, sq_nonneg (1 - g)]
  have hg_deriv : HasDerivAt (funcG w) (-Real.sin x * (t - g) / funcR w x) x :=
    hasDerivAt_funcG hw hcos_pos.le
  set gp : ℝ := -Real.sin x * (t - g) / funcR w x
  have hgp_neg : gp < 0 := by
    dsimp only [gp]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.2 hsin_pos) (sub_pos.2 hg_lt_t))
      hr_pos
  have hinside_deriv : HasDerivAt (fun z ↦ (1 - t ^ 2) * (1 - funcG w z ^ 2))
      ((1 - t ^ 2) * (-(2 * g * gp))) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).fun_sub (hg_deriv.pow 2)
    have h2 := (hasDerivAt_const x (1 - t ^ 2)).fun_mul h1
    convert h2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_sub, zero_mul, zero_add]
    ring
  have hsqrt_deriv : HasDerivAt
      (fun z ↦ -Real.sqrt ((1 - t ^ 2) * (1 - funcG w z ^ 2)))
      (-(((1 - t ^ 2) * (-(2 * g * gp))) /
        (2 * Real.sqrt ((1 - t ^ 2) * (1 - g ^ 2))))) x :=
    (hinside_deriv.sqrt (mul_pos h1t2_pos h1g2_pos).ne').neg
  have hden_deriv : HasDerivAt (fun z ↦ 1 + funcG w z ^ 2 - 2 * t * funcG w z)
      (2 * g * gp - 2 * t * gp) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).fun_add (hg_deriv.pow 2)
    have h2 := (hasDerivAt_const x (2 * t)).fun_mul hg_deriv
    convert h1.fun_sub h2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add, zero_mul]
    ring
  have hF'_deriv : HasDerivAt F'
      (((-(((1 - t ^ 2) * (-(2 * g * gp))) /
        (2 * Real.sqrt ((1 - t ^ 2) * (1 - g ^ 2))))) * (1 + g ^ 2 - 2 * t * g) -
        (-Real.sqrt ((1 - t ^ 2) * (1 - g ^ 2))) * (2 * g * gp - 2 * t * gp)) /
        (1 + g ^ 2 - 2 * t * g) ^ 2) x :=
    hsqrt_deriv.fun_div hden_deriv hden_pos.ne'
  rw [hF'_deriv.deriv]
  set s := Real.sqrt ((1 - t ^ 2) * (1 - g ^ 2))
  have hs_pos : 0 < s := Real.sqrt_pos.2 (mul_pos h1t2_pos h1g2_pos)
  have hs_sq : s ^ 2 = (1 - t ^ 2) * (1 - g ^ 2) :=
    Real.sq_sqrt (mul_pos h1t2_pos h1g2_pos).le
  have hnum_eq :
      (-(((1 - t ^ 2) * (-(2 * g * gp))) / (2 * s))) * (1 + g ^ 2 - 2 * t * g) -
        (-s) * (2 * g * gp - 2 * t * gp) =
      ((1 - t ^ 2) * (g ^ 3 - 3 * g + 2 * t) * (-gp)) / s := by
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp
    rw [hs_sq]
    ring
  rw [hnum_eq]
  have hv_mem := funcGZero_mem_Ioo hw
  set v := funcGZero w
  have hv_quad : t * v ^ 2 - 2 * v + t = 0 := by
    have hq0 := funcG_quadratic_eq hw (by rw [Real.cos_zero]; norm_num)
    rw [Real.cos_zero, funcG_zero_eq] at hq0
    linarith only [hq0]
  have ht_v : t = 2 * v / (1 + v ^ 2) := by
    have hdenv : 1 + v ^ 2 ≠ 0 := (by positivity : 0 < 1 + v ^ 2).ne'
    rw [eq_div_iff hdenv]
    linarith only [hv_quad]
  have hv1 : v < 1 := lt_trans hv_mem.2.1 ht_lt
  have hcubic_v : 0 < v ^ 3 - 3 * v + 2 * t := by
    have h1 : v ^ 3 - 3 * v + 2 * (2 * v / (1 + v ^ 2)) =
        v * (1 - v ^ 2) ^ 2 / (1 + v ^ 2) := by
      have hdenv : 1 + v ^ 2 ≠ 0 := (by positivity : 0 < 1 + v ^ 2).ne'
      field_simp
      ring
    rw [← ht_v] at h1
    rw [h1]
    have h1v2 : 0 < 1 - v ^ 2 := by nlinarith only [hv_mem.1, hv1]
    exact div_pos (mul_pos hv_mem.1 (sq_pos_of_pos h1v2)) (by positivity)
  have hcubic_g : 0 < g ^ 3 - 3 * g + 2 * t := by
    have hdiff : (g ^ 3 - 3 * g + 2 * t) - (v ^ 3 - 3 * v + 2 * t) =
        (v - g) * (3 - (g ^ 2 + g * v + v ^ 2)) := by ring
    have h3 : 0 < 3 - (g ^ 2 + g * v + v ^ 2) := by
      nlinarith only [hg_pos, hg_lt_1, hv_mem.1, hv1]
    linarith only [hcubic_v, hdiff, mul_pos (sub_pos.2 hg_lt_v) h3]
  exact div_pos
    (div_pos (mul_pos (mul_pos h1t2_pos hcubic_g) (neg_pos.2 hgp_neg)) hs_pos)
    (sq_pos_of_pos hden_pos)

/-- Strict convexity of `areaAngleFn w` on `Set.Ico 0 (π / 2)`
(`main.tex`, Theorem 4.2, lines 303–325). -/
theorem strictConvexOn_areaAngleFn {w : ℝ} (hw : 0 < w) :
    StrictConvexOn ℝ (Set.Ico 0 (Real.pi / 2)) (areaAngleFn w) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ico 0 (Real.pi / 2)) (continuousOn_areaAngleFn hw) ?_
  intro x hx
  rw [interior_Ico] at hx
  exact deriv2_areaAngleFn_pos hw hx.1 hx.2

/-- Strict concavity of `-areaAngleFn w` on `Set.Ico 0 (π / 2)`
(`main.tex`, Theorem 4.2, line 325). -/
theorem strictConcaveOn_neg_areaAngleFn {w : ℝ} (hw : 0 < w) :
    StrictConcaveOn ℝ (Set.Ico 0 (Real.pi / 2)) (fun x ↦ -areaAngleFn w x) :=
  (strictConvexOn_areaAngleFn hw).neg

/-! ### Theorem 4.2 & Introduction Theorem: Extremal Area of Regular Odd Reduced Polygons -/

/-- **Theorem 4.2 (`\label{thm:extremum}`, `main.tex`, lines 286–353)**:
Let `P` be an ordinary reduced hyperbolic `n`-gon of thickness `w` and `P_reg` be a regular odd
hyperbolic `n`-gon of thickness `w`. Then `area(P) ≤ area(P_reg)`, with equality if and only if
`P` and `P_reg` are hyperbolically congruent (`∃ g : PSL(2, ℝ), P_reg = g • P`). -/
theorem area_le_regular_and_eq_iff {n : ℕ} [NeZero n]
    (P P_reg : CompactConvexPolygon n) {w : ℝ}
    (hP : P.IsOrdinaryReduced w) (hReg : IsRegularOddPolygon P_reg w) :
    (MeasureTheory.volume P.carrier).toReal ≤ (MeasureTheory.volume P_reg.carrier).toReal ∧
      ((MeasureTheory.volume P.carrier).toReal = (MeasureTheory.volume P_reg.carrier).toReal ↔
        ∃ g : PSL(2, ℝ), P_reg = g • P) := by
  have hw : 0 < w := hP.pos_width
  have hReg_ord : P_reg.IsOrdinaryReduced w := (isRegularOddPolygon_iff P_reg w).1 hReg |>.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsum_le : ∑ i : Fin n, butterflyAnglePhi P hP i ≤ Real.pi :=
    sum_butterflyAnglePhi_le_pi P hP
  let avg : ℝ := ∑ i : Fin n, (1 / (n : ℝ)) • butterflyAnglePhi P hP i
  have havg_eq : avg = (∑ i : Fin n, butterflyAnglePhi P hP i) / n := by
    simp only [avg, smul_eq_mul, ← Finset.mul_sum]
    ring
  have hmem_phi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      butterflyAnglePhi P hP i ∈ Set.Ico 0 (Real.pi / 2) := by
    intro i _
    have hioo := butterflyAnglePhi_mem_Ioo P hP i
    exact ⟨hioo.1.le, hioo.2⟩
  have hpos_wt : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) < 1 / (n : ℝ) := fun _ _ ↦
    one_div_pos.2 hn_pos
  have hsum_wt : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsc : StrictConvexOn ℝ (Set.Ico 0 (Real.pi / 2)) (areaAngleFn w) :=
    strictConvexOn_areaAngleFn hw
  have hsa : StrictAntiOn (areaAngleFn w) (Set.Ico 0 (Real.pi / 2)) :=
    strictAntiOn_areaAngleFn hw
  have havg_nonneg : 0 ≤ avg := by
    rw [havg_eq]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ (butterflyAnglePhi_mem_Ioo P hP i).1.le)
      hn_pos.le
  have havg_le_pi_div : avg ≤ Real.pi / n := by
    rw [havg_eq]
    exact div_le_div_of_nonneg_right hsum_le hn_pos.le
  have hpi_div_lt : Real.pi / n < Real.pi / 2 := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast P.three_le
    exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith only [h3])
  have havg_mem : avg ∈ Set.Ico 0 (Real.pi / 2) := ⟨havg_nonneg, havg_le_pi_div.trans_lt hpi_div_lt⟩
  have hpi_div_mem : Real.pi / n ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨(div_pos Real.pi_pos hn_pos).le, hpi_div_lt⟩
  have hjensen : areaAngleFn w avg ≤
      ∑ i : Fin n, (1 / (n : ℝ)) • areaAngleFn w (butterflyAnglePhi P hP i) :=
    hsc.convexOn.map_sum_le (fun i hi ↦ (hpos_wt i hi).le) hsum_wt hmem_phi
  have hjensen_scaled : (n : ℝ) * areaAngleFn w avg ≤
      ∑ i : Fin n, areaAngleFn w (butterflyAnglePhi P hP i) := by
    have h := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    simp only [smul_eq_mul, ← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hn_pos.ne',
      one_mul] at h
    exact h
  have hmono : areaAngleFn w (Real.pi / n) ≤ areaAngleFn w avg :=
    hsa.antitoneOn havg_mem hpi_div_mem havg_le_pi_div
  have hsum_F_ge : (n : ℝ) * areaAngleFn w (Real.pi / n) ≤
      ∑ i : Fin n, areaAngleFn w (butterflyAnglePhi P hP i) :=
    (mul_le_mul_of_nonneg_left hmono hn_pos.le).trans hjensen_scaled
  have harea_le : (MeasureTheory.volume P.carrier).toReal ≤
      (MeasureTheory.volume P_reg.carrier).toReal := by
    rw [area_eq_sub_two_mul_sum P hP, hReg.area_eq]
    linarith only [hsum_F_ge]
  refine ⟨harea_le, ⟨?_, ?_⟩⟩
  · intro heq
    rw [area_eq_sub_two_mul_sum P hP, hReg.area_eq] at heq
    have hsum_F_eq : ∑ i : Fin n, areaAngleFn w (butterflyAnglePhi P hP i) =
        (n : ℝ) * areaAngleFn w (Real.pi / n) := by
      linarith only [heq]
    have hmono_scaled : (n : ℝ) * areaAngleFn w (Real.pi / n) ≤ (n : ℝ) * areaAngleFn w avg :=
      mul_le_mul_of_nonneg_left hmono hn_pos.le
    have havg_sum_eq : (n : ℝ) * areaAngleFn w avg =
        ∑ i : Fin n, areaAngleFn w (butterflyAnglePhi P hP i) := by
      linarith only [hjensen_scaled, hmono_scaled, hsum_F_eq]
    have hjensen_eq : areaAngleFn w avg =
        ∑ i : Fin n, (1 / (n : ℝ)) • areaAngleFn w (butterflyAnglePhi P hP i) := by
      calc areaAngleFn w avg
          = (1 / (n : ℝ)) * ((n : ℝ) * areaAngleFn w avg) := by
              rw [← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
        _ = (1 / (n : ℝ)) * ∑ i : Fin n, areaAngleFn w (butterflyAnglePhi P hP i) := by
              rw [havg_sum_eq]
        _ = ∑ i : Fin n, (1 / (n : ℝ)) • areaAngleFn w (butterflyAnglePhi P hP i) := by
              simp [smul_eq_mul, Finset.mul_sum]
    have hall_eq_avg : ∀ i : Fin n, butterflyAnglePhi P hP i = avg := fun i ↦
      (hsc.map_sum_eq_iff hpos_wt hsum_wt hmem_phi).1 hjensen_eq i (Finset.mem_univ i)
    have hmono_eq : areaAngleFn w (Real.pi / n) = areaAngleFn w avg :=
      mul_left_cancel₀ hn_pos.ne' (by linarith only [havg_sum_eq, hsum_F_eq])
    have havg_eq_pi_div : avg = Real.pi / n := by
      by_contra hne
      have hlt : avg < Real.pi / n := lt_of_le_of_ne havg_le_pi_div hne
      have := hsa havg_mem hpi_div_mem hlt
      linarith only [this, hmono_eq]
    have hphi_P : ∀ i : Fin n, butterflyAnglePhi P hP i = Real.pi / n := fun i ↦
      (hall_eq_avg i).trans havg_eq_pi_div
    have hphi_Reg : ∀ i : Fin n, butterflyAnglePhi P_reg hReg_ord i = Real.pi / n := fun i ↦
      hReg.butterflyAnglePhi_eq i
    exact congruent_of_butterflyAnglePhi_eq_pi_div hP hReg_ord hphi_P hphi_Reg
  · rintro ⟨g, rfl⟩
    rw [P.carrier_smul g, MeasureTheory.measure_smul]

/-- **Introduction Theorem (`main.tex`, lines 126–128)**:
On the hyperbolic plane `ℍ`, for every odd `n ≥ 3` and thickness `w > 0`, there exists a regular
odd `n`-gon `P_reg` of thickness `w` that maximizes area among all ordinary reduced `n`-gons of
thickness `w`. -/
theorem exists_regularOddPolygon_maximizing_area {n : ℕ} [NeZero n]
    (hn_odd : Odd n) (hn3 : 3 ≤ n) {w : ℝ} (hw : 0 < w) :
    ∃ P_reg : CompactConvexPolygon n, IsRegularOddPolygon P_reg w ∧
      ∀ P : CompactConvexPolygon n, P.IsOrdinaryReduced w →
        (MeasureTheory.volume P.carrier).toReal ≤ (MeasureTheory.volume P_reg.carrier).toReal := by
  obtain ⟨P_reg, hReg⟩ := exists_isRegularOddPolygon hn_odd hn3 hw
  exact ⟨P_reg, hReg, fun P hP ↦ (area_le_regular_and_eq_iff P P_reg hP hReg).1⟩

end Papers.arxiv_2403_11360
