module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Algebraic-Acceleration Lower-Bound ODE Profile and Smooth Subsolution

This module constructs and analyzes the characteristic ODE profile `w(t, x)`, its spatial level
curves `x_Λ(t)`, the cubic cutoff `g_ε(y)`, and the pasted `C²` spatial subsolution `v(t, x)` used
to establish the algebraic-acceleration lower bound in Section 3.2.1 and Appendix A.2 of Bouin,
Coville, and Zhang (`arXiv:2412.06505v1`).

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505».AlgLower`:

- `v0`, `w`, `xLevel`: initial profile `v₀(x)`, explicit ODE profile `w(t, x)` solving
  `∂_t w = ρ w / (1 - log w)^α`, and spatial level curve `x_Λ(t)` with `w(t, x_Λ(t)) = Λ`.
- `one_lt_xLevel`, `tendsto_xLevel_sub_xLevel`, `exists_rpow_le_xLevel`: level-curve bounds,
  spreading of distinct levels, and algebraic growth rate.
- `w_xLevel`, `contDiffOn_w_x`, `strictAntiOn_w_x`, `convexOn_w_x`, `hasDerivAt_w_t`,
  `hasDerivAt_w_x`, `exists_abs_deriv_w_xLevel_lt`, `w_le_exp_neg_rpow_add`: analytical properties
  of `w`.
- `gEps`: cubic smoothing polynomial `g_ε(y)` and its derivative and comparison estimates.
- `subsolV`, `contDiff_subsolV_x`, `hasDerivAt_subsolV_t`, `subsolV_mem_Ioc`, `deriv_subsolV_x_ge`,
  `deriv_deriv_subsolV_x_ge`, `deriv_deriv_subsolV_nonneg`, `convexOn_subsolV_x`: global `C²`
  regularity in `x`, time differentiability, derivative bounds, and tail convexity of `v(t, x)`.

## Source correspondence

- Section 3.2.1 (`\label{v0}`, `\label{apubl1}`, `\label{aplbdx}`, `\label{alwx0}`,
  `\label{alwxe}`, `\label{allbwu}`, `\label{alvdd}`, `\label{alvt}`, `\label{alvx}`,
  `\label{alvxx}`, `\label{aplblxc}`) and Appendix A.2 (`\label{appendix-alg-acc-low}`,
  `\label{aplbxtl}`, `\label{alwx}`, `\label{alwxx}`) of
  `main-arxiv.tex`.

## Formalization Notes

- In Section 3.2.1, equation `\eqref{alvx}` (`main-arxiv.tex`, lines 1259–1260 of
  `arXiv:2412.06505v1`), the spatial factor is printed with a minus sign as
  `(1 - φ₀(x))^α φ₀'(x)` where `φ₀ = -ln v₀`. For `x ≥ x_ε(t) > 1`, `φ₀(x) = x^β > 1`, so
  `1 - φ₀(x) < 0`. Consistent with `\eqref{alwx0}` (line 1210), the proof of Lemma `\ref{aplblxc}`
  (lines 1276, 1282), Zone 3 (line 1538), and Appendix A.2 `\eqref{alwx}` (line 3152), the true
  factor from differentiating `1 - ln v₀(x) = 1 + φ₀(x) = 1 + x^β` is `(1 + φ₀(x))^α φ₀'(x)`, i.e.,
  `(1 + x^β)^α (β x^(β - 1))`; `hasDerivAt_subsolV_x_of_le` and `deriv_subsolV_x_ge` formalize this
  corrected identity and lower bound.
-/

public section

namespace Papers.arxiv_2412_06505.AlgLower

/-! ### Initial profile `v₀`, ODE solution `w`, and level curves `x_Λ` -/

/-- Initial profile `v₀(x)` equal to `1` for `x < 0` and `exp(-x^β)` for `x ≥ 0`. -/
noncomputable def v0 (β x : ℝ) : ℝ :=
  if x < 0 then 1 else Real.exp (-x ^ β)

theorem v0_def (β x : ℝ) : v0 β x = if x < 0 then 1 else Real.exp (-x ^ β) := by unfold v0; rfl

theorem v0_of_lt_zero {β x : ℝ} (hx : x < 0) : v0 β x = 1 := by
  rw [v0_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem v0_of_nonneg {β x : ℝ} (hx : 0 ≤ x) : v0 β x = Real.exp (-x ^ β) := by
  rw [v0_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

@[simp, grind =]
theorem v0_zero {β : ℝ} (hβ : 0 < β) : v0 β 0 = 1 := by
  rw [v0_of_nonneg le_rfl, Real.zero_rpow hβ.ne', neg_zero, Real.exp_zero]

/-- Strict positivity of `v₀(x)` for all `β, x ∈ ℝ`. -/
theorem v0_pos (β x : ℝ) : 0 < v0 β x := by
  by_cases hx : x < 0
  · rw [v0_of_lt_zero hx]; exact zero_lt_one
  · rw [v0_of_nonneg (not_lt.mp hx)]; exact Real.exp_pos _

/-- Upper bound `v₀(x) ≤ 1` for all `β, x ∈ ℝ`. -/
theorem v0_le_one (β x : ℝ) : v0 β x ≤ 1 := by
  by_cases hx : x < 0
  · rw [v0_of_lt_zero hx]
  · rw [v0_of_nonneg (not_lt.mp hx)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (not_lt.mp hx) β))

theorem one_sub_log_v0_of_lt_zero {β x : ℝ} (hx : x < 0) :
    1 - Real.log (v0 β x) = 1 := by simp [v0_of_lt_zero hx]

theorem one_sub_log_v0_of_nonneg (β : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.log (v0 β x) = 1 + x ^ β := by rw [v0_of_nonneg hx, Real.log_exp, sub_neg_eq_add]

/-- Continuity of `v₀` for `β > 0`. -/
theorem continuous_v0 {β : ℝ} (hβ : 0 < β) : Continuous (v0 β) := by
  have heq : v0 β = fun x ↦ if 0 ≤ x then Real.exp (-x ^ β) else 1 := funext fun x ↦ by
    by_cases hx : 0 ≤ x
    · rw [v0_of_nonneg hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [v0_of_lt_zero (not_le.mp hx), ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  rw [heq]
  refine Continuous.if_le (Real.continuous_exp.comp ((Real.continuous_rpow_const hβ.le).neg))
    continuous_const continuous_const continuous_id fun x hx ↦ ?_
  subst hx; simp [Real.zero_rpow hβ.ne']

/-- Monotone non-increasing property of `v₀` for `β > 0`. -/
theorem antitone_v0 {β : ℝ} (hβ : 0 < β) : Antitone (v0 β) := fun x y hxy ↦ by
  by_cases hy : y < 0
  · rw [v0_of_lt_zero (lt_of_le_of_lt hxy hy), v0_of_lt_zero hy]
  · by_cases hx : x < 0
    · rw [v0_of_lt_zero hx]; exact v0_le_one β y
    · rw [v0_of_nonneg (not_lt.mp hx), v0_of_nonneg (not_lt.mp hy)]
      exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (not_lt.mp hx) hxy hβ.le))

/-- Explicit ODE profile `w(t, x)` solving `∂_t w = ρ w / (1 - log w)^α` with initial data `v₀`,
given by `exp(1 - ((1 + x^β)^(α + 1) - ρ (α + 1) t)^(1 / (α + 1)))` on `[0, ∞)` and by
`exp(1 - (1 - ρ (α + 1) t)^(1 / (α + 1)))` on `(-∞, 0)`. -/
noncomputable def w (α β ρ t x : ℝ) : ℝ :=
  if x < 0 then Real.exp (1 - (1 - ρ * (α + 1) * t) ^ (1 / (α + 1)))
  else Real.exp (1 - ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)))

theorem w_def (α β ρ t x : ℝ) :
    w α β ρ t x =
      if x < 0 then Real.exp (1 - (1 - ρ * (α + 1) * t) ^ (1 / (α + 1)))
      else Real.exp (1 - ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))) := by
  unfold w; rfl

/-- Representation of `w(t, x)` in terms of `v₀(x)` on all of `ℝ`. -/
theorem w_eq_exp_v0 (α β ρ t x : ℝ) :
    w α β ρ t x =
      Real.exp (1 - ((1 - Real.log (v0 β x)) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))) := by
  rw [w_def]; by_cases hx : x < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, one_sub_log_v0_of_lt_zero hx, Real.one_rpow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, one_sub_log_v0_of_nonneg β (not_lt.mp hx)]

/-- Formula for `w(t, x)` on `[0, ∞)`. -/
theorem w_of_nonneg {α β ρ t x : ℝ} (hx : 0 ≤ x) :
    w α β ρ t x =
      Real.exp (1 - ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))) := by
  rw [w_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- Strict positivity of `w(t, x)` for all real parameters and arguments. -/
theorem w_pos (α β ρ t x : ℝ) : 0 < w α β ρ t x := by rw [w_eq_exp_v0]; exact Real.exp_pos _

/-- Initial condition `w(0, x) = v₀(x)` on `ℝ` for `α > 0`. -/
@[simp, grind =]
theorem w_zero_t {α : ℝ} (hα : 0 < α) (β ρ x : ℝ) : w α β ρ 0 x = v0 β x := by
  have hlog : 0 ≤ 1 - Real.log (v0 β x) := by
    have hle := Real.log_nonpos (v0_pos β x).le (v0_le_one β x); linarith
  rw [w_eq_exp_v0]
  simp only [mul_zero, sub_zero, ← Real.rpow_mul hlog, mul_one_div_cancel (by linarith : α + 1 ≠ 0),
    Real.rpow_one, sub_sub_cancel, Real.exp_log (v0_pos β x)]

/-- Spatial level position `x_Λ(t)` at which `w(t, x_Λ(t)) = Λ`. -/
noncomputable def xLevel (α β ρ Λ t : ℝ) : ℝ :=
  (-1 + ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1))) ^ (1 / β)

theorem xLevel_def (α β ρ Λ t : ℝ) :
    xLevel α β ρ Λ t =
      (-1 + ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1))) ^ (1 / β) := by
  unfold xLevel; rfl

@[simp, grind =]
theorem xLevel_one_zero {β : ℝ} (hβ : 0 < β) (α ρ : ℝ) : xLevel α β ρ 1 0 = 0 := by
  rw [xLevel_def, Real.log_one, sub_zero, Real.one_rpow, mul_zero, add_zero, Real.one_rpow,
    neg_add_cancel, Real.zero_rpow (one_div_ne_zero hβ.ne')]

/-! ### Level-set bounds, spreading, and asymptotics -/

private lemma xLevelInner_ge_one {α ρ Λ t : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (ht : 0 ≤ t) :
    1 ≤ ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) := by
  have hlog := Real.log_nonpos hΛ0.le hΛ1
  have hpow1 : 1 ≤ (1 - Real.log Λ) ^ (α + 1) := Real.one_le_rpow (by linarith) (by linarith)
  have hpt : 0 ≤ ρ * (α + 1) * t := by positivity
  exact Real.one_le_rpow (by linarith) (by positivity)

private lemma xLevelInner_gt_one {α ρ Λ t : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    1 < ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) := by
  have hlog := Real.log_neg hΛ.1 hΛ.2
  have hpow1 : 1 < (1 - Real.log Λ) ^ (α + 1) := Real.one_lt_rpow (by linarith) (by linarith)
  have hpt : 0 ≤ ρ * (α + 1) * t := by positivity
  exact Real.one_lt_rpow (by linarith) (by positivity)

/-- Nonnegativity of `x_Λ(t)` for `α > 0`, `ρ > 0`, `Λ ∈ (0, 1]`, and `t ≥ 0`. -/
theorem xLevel_nonneg {α ρ Λ t : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (ht : 0 ≤ t) (β : ℝ) :
    0 ≤ xLevel α β ρ Λ t := by
  have h1 := xLevelInner_ge_one hα hρ hΛ0 hΛ1 ht
  rw [xLevel_def]; exact Real.rpow_nonneg (by linarith) (1 / β)

/-- Strict positivity of `x_Λ(t)` for `α > 0`, `ρ > 0`, `Λ ∈ (0, 1)`, and `t ≥ 0`. -/
theorem xLevel_pos {α ρ Λ t : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (β : ℝ) :
    0 < xLevel α β ρ Λ t := by
  have h1 := xLevelInner_gt_one hα hρ hΛ ht
  rw [xLevel_def]; exact Real.rpow_pos_of_pos (by linarith) (1 / β)

/-- Strict positivity of `x₁(t)` for `α > 0`, `ρ > 0`, and `t > 0`. -/
theorem xLevel_one_pos {α ρ t : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (ht : 0 < t) (β : ℝ) :
    0 < xLevel α β ρ 1 t := by
  have hpt : 0 < ρ * (α + 1) * t := by positivity
  have hsum : 1 < (1 - Real.log 1) ^ (α + 1) + ρ * (α + 1) * t := by
    simp only [Real.log_one, sub_zero, Real.one_rpow]; linarith
  have hinner := Real.one_lt_rpow hsum (show 0 < 1 / (α + 1) by positivity)
  rw [xLevel_def]; exact Real.rpow_pos_of_pos (by linarith) (1 / β)

/-- Algebraic inversion identity for `1 + x_Λ(t)^β` when `α, β, ρ > 0`, `Λ ∈ (0, 1]`,
and `t ≥ 0`. -/
theorem one_add_xLevel_rpow {α β ρ Λ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (ht : 0 ≤ t) :
    1 + (xLevel α β ρ Λ t) ^ β =
      ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) := by
  have h1 := xLevelInner_ge_one hα hρ hΛ0 hΛ1 ht
  rw [xLevel_def, ← Real.rpow_mul (by linarith), one_div_mul_cancel hβ.ne', Real.rpow_one]; ring

/-- Lower bound `1 < x_Λ(t)` for `α, β, ρ > 0`, `Λ ∈ (0, e⁻¹)`, and `t ≥ 0`. -/
theorem one_lt_xLevel {α β ρ Λ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    1 < xLevel α β ρ Λ t := by
  have hlog : Real.log Λ < -1 := by simpa using Real.log_lt_log hΛ.1 hΛ.2
  have hpt : 0 ≤ ρ * (α + 1) * t := by positivity
  have hpow_nonneg : 0 ≤ (1 - Real.log Λ) ^ (α + 1) := Real.rpow_nonneg (by linarith) (α + 1)
  have hinner : 1 - Real.log Λ ≤
      ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) := calc
    1 - Real.log Λ = ((1 - Real.log Λ) ^ (α + 1)) ^ (1 / (α + 1)) := by
      rw [← Real.rpow_mul (by linarith), mul_one_div_cancel (by linarith), Real.rpow_one]
    _ ≤ ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) :=
      Real.rpow_le_rpow hpow_nonneg (by linarith) (by positivity)
  rw [xLevel_def]; exact Real.one_lt_rpow (by linarith) (by positivity)

/-- Strict antitonicity of `Λ ↦ x_Λ(t)` on `(0, 1]` for `α, β, ρ > 0` and `t ≥ 0`. -/
theorem strictAntiOn_xLevel_level {α β ρ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) :
    StrictAntiOn (fun Λ ↦ xLevel α β ρ Λ t) (Set.Ioc 0 1) := by
  intro Λ₁ hΛ₁ Λ₂ hΛ₂ hlt; dsimp only
  have hlog := Real.log_lt_log hΛ₁.1 hlt
  have hlog2 := Real.log_nonpos hΛ₂.1.le hΛ₂.2
  have hpow : (1 - Real.log Λ₂) ^ (α + 1) < (1 - Real.log Λ₁) ^ (α + 1) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith)
  have hpt : 0 ≤ ρ * (α + 1) * t := by positivity
  have hsum2_pos : 0 ≤ (1 - Real.log Λ₂) ^ (α + 1) + ρ * (α + 1) * t := by
    have : 0 ≤ (1 - Real.log Λ₂) ^ (α + 1) := Real.rpow_nonneg (by linarith) (α + 1); linarith
  have hinner := Real.rpow_lt_rpow hsum2_pos
    (show (1 - Real.log Λ₂) ^ (α + 1) + ρ * (α + 1) * t <
      (1 - Real.log Λ₁) ^ (α + 1) + ρ * (α + 1) * t by linarith)
    (show 0 < 1 / (α + 1) by positivity)
  have hge1 := xLevelInner_ge_one hα hρ hΛ₂.1 hΛ₂.2 ht
  rw [xLevel_def, xLevel_def]; exact Real.rpow_lt_rpow (by linarith) (by linarith) (by positivity)

/-- Antitonicity of `Λ ↦ x_Λ(t)` on `(0, 1]` for `α, β, ρ > 0` and `t ≥ 0`. -/
theorem antitoneOn_xLevel_level {α β ρ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) :
    AntitoneOn (fun Λ ↦ xLevel α β ρ Λ t) (Set.Ioc 0 1) :=
  (strictAntiOn_xLevel_level hα hβ hρ ht).antitoneOn

/-- Strict monotonicity of `t ↦ x_Λ(t)` on `[0, ∞)` for `α, β, ρ > 0` and `Λ ∈ (0, 1]`. -/
theorem strictMonoOn_xLevel_t {α β ρ Λ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) :
    StrictMonoOn (xLevel α β ρ Λ) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hlog := Real.log_nonpos hΛ0.le hΛ1
  have hpow_nonneg : 0 ≤ (1 - Real.log Λ) ^ (α + 1) := Real.rpow_nonneg (by linarith) (α + 1)
  have hsum_lt : (1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t₁ <
      (1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t₂ := by
    have := mul_lt_mul_of_pos_left hlt (show 0 < ρ * (α + 1) by positivity); linarith
  have hsum1_nonneg : 0 ≤ (1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t₁ := by
    have ht1' : 0 ≤ t₁ := ht₁
    have : 0 ≤ ρ * (α + 1) * t₁ := by positivity
    linarith
  have hinner := Real.rpow_lt_rpow hsum1_nonneg hsum_lt (show 0 < 1 / (α + 1) by positivity)
  have hge1 := xLevelInner_ge_one hα hρ hΛ0 hΛ1 ht₁
  rw [xLevel_def, xLevel_def]; exact Real.rpow_lt_rpow (by linarith) (by linarith) (by positivity)

/-- Continuity of `t ↦ x_Λ(t)` at any `t ≥ 0` when `α, ρ > 0` and `Λ ∈ (0, 1)`. -/
theorem continuousAt_xLevel_t {α ρ Λ t : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) (β : ℝ) :
    ContinuousAt (xLevel α β ρ Λ) t := by
  have hlog := Real.log_neg hΛ.1 hΛ.2
  have hpow1 : 1 < (1 - Real.log Λ) ^ (α + 1) := Real.one_lt_rpow (by linarith) (by linarith)
  have hpt : 0 ≤ ρ * (α + 1) * t := by positivity
  have hsum_pos : 0 < (1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t := by linarith
  have hinner1 := xLevelInner_gt_one hα hρ hΛ ht
  have hc1 : ContinuousAt (fun s ↦ (1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * s) t :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have hc2 : ContinuousAt
      (fun s ↦ -1 + ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * s) ^ (1 / (α + 1))) t :=
    continuousAt_const.add (hc1.rpow continuousAt_const (Or.inl hsum_pos.ne'))
  unfold xLevel; exact hc2.rpow continuousAt_const (Or.inl (by linarith))

/-- For `α, ρ > 0`, `0 < β < 1 / (α + 1)`, and `0 < Λ₁ < Λ₂ < 1`, the level separation
`x_{Λ₁}(t) - x_{Λ₂}(t)` tends to `+∞` as `t → +∞`. -/
theorem tendsto_xLevel_sub_xLevel {α β ρ Λ₁ Λ₂ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (hΛ₁ : 0 < Λ₁) (hΛ₁₂ : Λ₁ < Λ₂) (hΛ₂ : Λ₂ < 1) :
    Filter.Tendsto (fun t ↦ xLevel α β ρ Λ₁ t - xLevel α β ρ Λ₂ t) Filter.atTop Filter.atTop := by
  have hα1 : 0 < α + 1 := by linarith
  have hβ1 : β < 1 := hβα.trans ((div_lt_one hα1).mpr (by linarith))
  have hexp_pos : 0 < 1 / (β * (α + 1)) - 1 := by
    have hgt1 := one_lt_one_div (by positivity) ((lt_div_iff₀ hα1).mp hβα); linarith
  set c₁ := (1 - Real.log Λ₁) ^ (α + 1)
  set c₂ := (1 - Real.log Λ₂) ^ (α + 1)
  have hlog2 := Real.log_neg (hΛ₁.trans hΛ₁₂) hΛ₂
  have hlog12 := Real.log_lt_log hΛ₁ hΛ₁₂
  have hc₂1 : 1 < c₂ := Real.one_lt_rpow (by linarith) hα1
  have hc₁₂ : c₂ < c₁ := Real.rpow_lt_rpow (by linarith) (by linarith) hα1
  set T₀ := max (c₁ / (ρ * (α + 1))) (2 ^ (α + 1) / (ρ * (α + 1)))
  set K := (c₁ - c₂) / (α + 1) * (2 : ℝ) ^ (1 / (α + 1) - 1) * (1 / β) *
    ((1 / 2 : ℝ) ^ (1 / β - 1)) * (ρ * (α + 1)) ^ (1 / (β * (α + 1)) - 1)
  have hK : 0 < K := by have : 0 < c₁ - c₂ := sub_pos.mpr hc₁₂; positivity
  have h_ev : ∀ᶠ t in Filter.atTop, K * t ^ (1 / (β * (α + 1)) - 1) ≤
      xLevel α β ρ Λ₁ t - xLevel α β ρ Λ₂ t := by
    filter_upwards [Filter.eventually_ge_atTop (max T₀ 1)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
    have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
    set s := ρ * (α + 1) * t
    have hs_pos : 0 < s := by positivity
    have hs_ge_c₁ : c₁ ≤ s := by
      have hm := (div_le_iff₀ (show 0 < ρ * (α + 1) by positivity)).mp
        (le_trans (le_max_left _ _) htT₀)
      dsimp only [s]; linarith
    have hs_ge_pow : (2 : ℝ) ^ (α + 1) ≤ s := by
      have hm := (div_le_iff₀ (show 0 < ρ * (α + 1) by positivity)).mp
        (le_trans (le_max_right _ _) htT₀)
      dsimp only [s]; linarith
    set b₁ := (c₁ + s) ^ (1 / (α + 1))
    set b₂ := (c₂ + s) ^ (1 / (α + 1))
    have hc₂s_pos : 0 < c₂ + s := by linarith
    have hc₁s_lt : c₂ + s < c₁ + s := by linarith
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ u ^ (1 / (α + 1)))
      (fun u ↦ (1 / (α + 1)) * u ^ (1 / (α + 1) - 1)) hc₁s_lt
      (fun u hu ↦ (Real.continuousAt_rpow_const u _
        (Or.inl (by linarith [hu.1]))).continuousWithinAt)
      (fun _ hu ↦ by
        simpa using Real.hasDerivAt_rpow_const (p := 1 / (α + 1)) (Or.inl (by linarith [hu.1])))
    have hb_diff : (c₁ - c₂) / (α + 1) * (2 * s) ^ (1 / (α + 1) - 1) ≤ b₁ - b₂ := by
      have hslope : b₁ - b₂ = (c₁ - c₂) * ((1 / (α + 1)) * ξ ^ (1 / (α + 1) - 1)) := by
        have hm := (div_eq_iff (show c₁ + s - (c₂ + s) ≠ 0 by linarith)).mp hξ_eq.symm
        dsimp only [b₁, b₂]; linarith
      have hexp_neg : 1 / (α + 1) - 1 ≤ 0 := by
        have : 1 / (α + 1) ≤ 1 := (div_le_one hα1).mpr (by linarith); linarith
      have hrpow := Real.rpow_le_rpow_of_nonpos (by linarith [hξ_mem.1])
        (show ξ ≤ 2 * s by linarith [hξ_mem.2]) hexp_neg
      rw [hslope, show (c₁ - c₂) / (α + 1) * (2 * s) ^ (1 / (α + 1) - 1) =
        (c₁ - c₂) * ((1 / (α + 1)) * (2 * s) ^ (1 / (α + 1) - 1)) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow (by positivity)) (by linarith)
    have hb₂_ge_s : s ^ (1 / (α + 1)) ≤ b₂ :=
      Real.rpow_le_rpow hs_pos.le (by linarith) (by positivity)
    have hs_rpow_ge_two : 2 ≤ s ^ (1 / (α + 1)) := calc
      (2 : ℝ) = ((2 : ℝ) ^ (α + 1)) ^ (1 / (α + 1)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα1.ne', Real.rpow_one]
      _ ≤ s ^ (1 / (α + 1)) := Real.rpow_le_rpow (by positivity) hs_ge_pow (by positivity)
    have hb₂_sub_ge : 1 / 2 * s ^ (1 / (α + 1)) ≤ -1 + b₂ := by linarith
    have hb₁₂_lt : -1 + b₂ < -1 + b₁ := by
      have := Real.rpow_lt_rpow hc₂s_pos.le hc₁s_lt (show 0 < 1 / (α + 1) by positivity); linarith
    obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope (fun y ↦ y ^ (1 / β))
      (fun y ↦ (1 / β) * y ^ (1 / β - 1)) hb₁₂_lt
      (fun y hy ↦ (Real.continuousAt_rpow_const y _
        (Or.inl (by linarith [hy.1]))).continuousWithinAt)
      (fun _ hy ↦ by
        simpa using Real.hasDerivAt_rpow_const (p := 1 / β) (Or.inl (by linarith [hy.1])))
    have hx_diff : (b₁ - b₂) * ((1 / β) * (1 / 2 * s ^ (1 / (α + 1))) ^ (1 / β - 1)) ≤
        xLevel α β ρ Λ₁ t - xLevel α β ρ Λ₂ t := by
      have hslope : xLevel α β ρ Λ₁ t - xLevel α β ρ Λ₂ t =
          (b₁ - b₂) * ((1 / β) * η ^ (1 / β - 1)) := by
        have hm := (div_eq_iff (show (-1 + b₁) - (-1 + b₂) ≠ 0 by linarith)).mp hη_eq.symm
        rw [xLevel_def, xLevel_def]; dsimp only [b₁, b₂, c₁, c₂, s] at hm ⊢; linarith
      have h1β : 0 ≤ 1 / β - 1 := by have := one_le_one_div hβ hβ1.le; linarith
      have hrpow_η := Real.rpow_le_rpow (by positivity) (le_trans hb₂_sub_ge hη_mem.1.le) h1β
      rw [hslope]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow_η (by positivity)) (by linarith)
    have h_alg : (c₁ - c₂) / (α + 1) * (2 * s) ^ (1 / (α + 1) - 1) *
        ((1 / β) * (1 / 2 * s ^ (1 / (α + 1))) ^ (1 / β - 1)) =
          K * t ^ (1 / (β * (α + 1)) - 1) := by
      have hmul1 := Real.mul_rpow (x := 2) (y := s) (z := 1 / (α + 1) - 1) (by positivity) hs_pos.le
      have hmul2 := Real.mul_rpow (x := 1 / 2) (y := s ^ (1 / (α + 1))) (z := 1 / β - 1)
        (by positivity) (by positivity)
      have hmul3 : (s ^ (1 / (α + 1))) ^ (1 / β - 1) = s ^ ((1 / (α + 1)) * (1 / β - 1)) := by
        rw [← Real.rpow_mul hs_pos.le]
      have hexp_add :
          (1 / (α + 1) - 1) + (1 / (α + 1)) * (1 / β - 1) = 1 / (β * (α + 1)) - 1 := by
        field_simp; ring
      have hmul4 : s ^ (1 / (α + 1) - 1) * s ^ ((1 / (α + 1)) * (1 / β - 1)) =
          (ρ * (α + 1)) ^ (1 / (β * (α + 1)) - 1) * t ^ (1 / (β * (α + 1)) - 1) := by
        rw [← Real.rpow_add hs_pos, hexp_add]; dsimp only [s]
        exact Real.mul_rpow (by positivity) ht0.le
      rw [hmul1, hmul2, hmul3]
      calc
        (c₁ - c₂) / (α + 1) * ((2 : ℝ) ^ (1 / (α + 1) - 1) * s ^ (1 / (α + 1) - 1)) *
            (1 / β * ((1 / 2 : ℝ) ^ (1 / β - 1) * s ^ (1 / (α + 1) * (1 / β - 1))))
            = (c₁ - c₂) / (α + 1) * (2 : ℝ) ^ (1 / (α + 1) - 1) * (1 / β) *
                (1 / 2 : ℝ) ^ (1 / β - 1) *
                  (s ^ (1 / (α + 1) - 1) * s ^ (1 / (α + 1) * (1 / β - 1))) := by ring
        _ = K * t ^ (1 / (β * (α + 1)) - 1) := by rw [hmul4]; dsimp only [K]; ring
    exact h_alg ▸ le_trans (mul_le_mul_of_nonneg_right hb_diff (by positivity)) hx_diff
  exact Filter.tendsto_atTop_mono' Filter.atTop h_ev
    ((tendsto_rpow_atTop hexp_pos).const_mul_atTop hK)

/-- Asymptotic algebraic lower bound `((ρ (α + 1) / 2) t)^(1 / (β (α + 1))) ≤ x_Λ(t)` for
`α, β, ρ > 0`, `Λ ∈ (0, 1)`, and sufficiently large `t`. -/
theorem exists_rpow_le_xLevel {α β ρ Λ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) :
    ∃ T > 0, ∀ t ≥ T, ((ρ * (α + 1) / 2) * t) ^ (1 / (β * (α + 1))) ≤ xLevel α β ρ Λ t := by
  have hα1 : 0 < α + 1 := by linarith
  set c := (2 : ℝ) ^ (1 / (α + 1)) - 1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  set T := 2 / (ρ * (α + 1)) * c ^ (-(α + 1))
  have hT : 0 < T := by positivity
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le hT ht
  have h_half_ge : c⁻¹ ≤ ((ρ * (α + 1) / 2) * t) ^ (1 / (α + 1)) := by
    have h1 : c ^ (-(α + 1)) ≤ (ρ * (α + 1) / 2) * t := calc
      c ^ (-(α + 1)) = (ρ * (α + 1) / 2) * T := by dsimp only [T]; field_simp
      _ ≤ (ρ * (α + 1) / 2) * t := mul_le_mul_of_nonneg_left ht (by positivity)
    calc
      c⁻¹ = (c ^ (-(α + 1))) ^ (1 / (α + 1)) := by
        rw [← Real.rpow_mul hc.le, neg_mul, mul_one_div_cancel hα1.ne', Real.rpow_neg_one]
      _ ≤ ((ρ * (α + 1) / 2) * t) ^ (1 / (α + 1)) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h_two_mul : (ρ * (α + 1) * t) ^ (1 / (α + 1)) =
      (2 : ℝ) ^ (1 / (α + 1)) * ((ρ * (α + 1) / 2) * t) ^ (1 / (α + 1)) := by
    rw [show ρ * (α + 1) * t = 2 * ((ρ * (α + 1) / 2) * t) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have h_sub : ((ρ * (α + 1) / 2) * t) ^ (1 / (α + 1)) ≤
      -1 + ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) := by
    have hlog := Real.log_neg hΛ.1 hΛ.2
    have hpow_pos : 0 ≤ (1 - Real.log Λ) ^ (α + 1) := Real.rpow_nonneg (by linarith) (α + 1)
    have hle_inner : (ρ * (α + 1) * t) ^ (1 / (α + 1)) ≤
        ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h_c_mul : 1 ≤ c * ((ρ * (α + 1) / 2) * t) ^ (1 / (α + 1)) :=
      (mul_inv_cancel₀ hc.ne').symm.trans_le (mul_le_mul_of_nonneg_left h_half_ge hc.le)
    have h_ident : (ρ * (α + 1) * t) ^ (1 / (α + 1)) -
        ((ρ * (α + 1) / 2) * t) ^ (1 / (α + 1)) =
          c * ((ρ * (α + 1) / 2) * t) ^ (1 / (α + 1)) := by rw [h_two_mul]; dsimp only [c]; ring
    linarith
  rw [xLevel_def, show ((ρ * (α + 1) / 2) * t) ^ (1 / (β * (α + 1))) =
      (((ρ * (α + 1) / 2) * t) ^ (1 / (α + 1))) ^ (1 / β) by
    rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp]
  exact Real.rpow_le_rpow (by positivity) h_sub (by positivity)

/-! ### Analytical properties of `w`: regularity, derivatives, convexity, and tail bound -/

private lemma rad_gt_zero_of_gt_xLevel_one {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hρ : 0 < ρ) (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    0 < (1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t := by
  have hx1_nonneg := xLevel_nonneg hα hρ zero_lt_one le_rfl ht β
  have hrpow_lt := Real.rpow_lt_rpow hx1_nonneg hx hβ
  have h1_eq := one_add_xLevel_rpow hα hβ hρ zero_lt_one le_rfl ht
  simp only [Real.log_one, sub_zero, Real.one_rpow] at h1_eq
  have hpow_lt : 1 + ρ * (α + 1) * t < (1 + x ^ β) ^ (α + 1) := calc
    1 + ρ * (α + 1) * t = ((1 + ρ * (α + 1) * t) ^ (1 / (α + 1))) ^ (α + 1) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    _ < (1 + x ^ β) ^ (α + 1) := Real.rpow_lt_rpow (by positivity) (by linarith) (by linarith)
  linarith

private lemma xLevel_one_lt_xLevel {α β ρ Λ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    xLevel α β ρ 1 t < xLevel α β ρ Λ t :=
  strictAntiOn_xLevel_level hα hβ hρ ht ⟨hΛ.1, hΛ.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hΛ.2

private lemma one_sub_log_w_eq {α β ρ t x : ℝ} (hx : 0 ≤ x) :
    1 - Real.log (w α β ρ t x) = ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)) := by
  rw [w_of_nonneg hx, Real.log_exp]; ring

/-- Level-set identity `w(t, x_Λ(t)) = Λ` for `α, β, ρ > 0`, `Λ ∈ (0, 1]`, and `t ≥ 0`. -/
@[simp, grind =]
theorem w_xLevel {α β ρ Λ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (ht : 0 ≤ t) :
    w α β ρ t (xLevel α β ρ Λ t) = Λ := by
  have hx0 := xLevel_nonneg hα hρ hΛ0 hΛ1 ht β
  have h1 := one_add_xLevel_rpow hα hβ hρ hΛ0 hΛ1 ht
  have hlog : Real.log Λ ≤ 0 := Real.log_nonpos hΛ0.le hΛ1
  have hpow0 : 0 ≤ (1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t := by
    have hp1 : 0 ≤ (1 - Real.log Λ) ^ (α + 1) := Real.rpow_nonneg (by linarith) (α + 1)
    have hp2 : 0 ≤ ρ * (α + 1) * t := by positivity
    linarith
  have hpow_eq : (1 + (xLevel α β ρ Λ t) ^ β) ^ (α + 1) =
      (1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t := by
    rw [h1, ← Real.rpow_mul hpow0, one_div_mul_cancel (by linarith), Real.rpow_one]
  rw [w_of_nonneg hx0, hpow_eq, add_sub_cancel_right, ← Real.rpow_mul (by linarith),
    mul_one_div_cancel (by linarith), Real.rpow_one, sub_sub_cancel, Real.exp_log hΛ0]

/-- Strict spatial positivity `x > 0` for `x ≥ x_Λ(t)` when `α, ρ > 0`, `Λ ∈ (0, 1)`, and
`t ≥ 0`. -/
theorem pos_of_xLevel_le {α ρ Λ t x : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) {β : ℝ} (hx : xLevel α β ρ Λ t ≤ x) :
    0 < x :=
  lt_of_lt_of_le (xLevel_pos hα hρ hΛ ht β) hx

/-- Strict spatial positivity `x > 0` for `x ≥ x₁(t)` when `α, ρ > 0` and `t > 0`. -/
theorem pos_of_xLevel_one_le {α ρ t x : ℝ} (hα : 0 < α) (hρ : 0 < ρ)
    (ht : 0 < t) {β : ℝ} (hx : xLevel α β ρ 1 t ≤ x) :
    0 < x :=
  lt_of_lt_of_le (xLevel_one_pos hα hρ ht β) hx

/-- On `(x₁(t), ∞)` with `α, β, ρ > 0` and `t ≥ 0`, `1 < 1 - log w(t, x)`. -/
theorem one_lt_one_sub_log_w {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    1 < 1 - Real.log (w α β ρ t x) := by
  have hx1_nonneg := xLevel_nonneg hα hρ zero_lt_one le_rfl ht β
  have hx_pos : 0 < x := lt_of_le_of_lt hx1_nonneg hx
  have hrpow_lt := Real.rpow_lt_rpow hx1_nonneg hx hβ
  have h1_eq := one_add_xLevel_rpow hα hβ hρ zero_lt_one le_rfl ht
  simp only [Real.log_one, sub_zero, Real.one_rpow] at h1_eq
  have hpow_lt : 1 + ρ * (α + 1) * t < (1 + x ^ β) ^ (α + 1) := calc
    1 + ρ * (α + 1) * t = ((1 + ρ * (α + 1) * t) ^ (1 / (α + 1))) ^ (α + 1) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    _ < (1 + x ^ β) ^ (α + 1) := Real.rpow_lt_rpow (by positivity) (by linarith) (by linarith)
  rw [one_sub_log_w_eq hx_pos.le]; exact Real.one_lt_rpow (by linarith) (by positivity)

/-- Smoothness (`C^n`, in particular `C²`) of `x ↦ w(t, x)` on `(x₁(t), ∞)` for `α, β, ρ > 0` and
`t ≥ 0`. -/
theorem contDiffOn_w_x_Ioi {α β ρ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (w α β ρ t) (Set.Ioi (xLevel α β ρ 1 t)) := by
  have hx1_nonneg := xLevel_nonneg hα hρ zero_lt_one le_rfl ht β
  refine ContDiffOn.congr (f := fun x ↦
      Real.exp (1 - ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)))) ?_
    (fun _ hx ↦ w_of_nonneg (lt_of_le_of_lt hx1_nonneg hx).le)
  intro x hx
  have hx_pos : 0 < x := lt_of_le_of_lt hx1_nonneg hx
  have hrad_pos := rad_gt_zero_of_gt_xLevel_one hα hβ hρ ht hx
  have h1x_pos : 0 < 1 + x ^ β := by positivity
  have hc1 : ContDiffAt ℝ n (fun y : ℝ ↦ 1 + y ^ β) x :=
    contDiffAt_const.add (contDiffAt_id.rpow_const_of_ne hx_pos.ne')
  have hc2 : ContDiffAt ℝ n (fun y : ℝ ↦ (1 + y ^ β) ^ (α + 1) - ρ * (α + 1) * t) x :=
    (hc1.rpow_const_of_ne h1x_pos.ne').sub contDiffAt_const
  exact (Real.contDiff_exp.contDiffAt.comp x
    (contDiffAt_const.sub (hc2.rpow_const_of_ne hrad_pos.ne'))).contDiffWithinAt

/-- `w(t, ·)` is `C²` on `[x_Λ(t), ∞)` for every `α, β, ρ > 0`, `Λ ∈ (0, 1)`, and `t ≥ 0`. -/
theorem contDiffOn_w_x {α β ρ Λ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    ContDiffOn ℝ 2 (w α β ρ t) (Set.Ici (xLevel α β ρ Λ t)) :=
  (contDiffOn_w_x_Ioi hα hβ hρ ht 2).mono fun _ hx ↦
    lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ hΛ ht) hx

/-- Time derivative `∂_t w(t, x) = ρ w(t, x) / (1 - log w(t, x))^α` for `α, β, ρ > 0`, `t ≥ 0`,
and `x > x₁(t)`. -/
theorem hasDerivAt_w_t {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    HasDerivAt (fun s ↦ w α β ρ s x)
      (ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) t := by
  have hx0 : 0 ≤ x := (lt_of_le_of_lt (xLevel_nonneg hα hρ zero_lt_one le_rfl ht β) hx).le
  have hrad_pos := rad_gt_zero_of_gt_xLevel_one hα hβ hρ ht hx
  set A := (1 + x ^ β) ^ (α + 1)
  rw [show (fun s ↦ w α β ρ s x) =
      fun s ↦ Real.exp (1 - (A - ρ * (α + 1) * s) ^ (1 / (α + 1))) from
    funext fun _ ↦ w_of_nonneg hx0]
  have hd1 : HasDerivAt (fun s ↦ A - ρ * (α + 1) * s) (-(ρ * (α + 1) * 1)) t :=
    ((hasDerivAt_id t).const_mul (ρ * (α + 1))).const_sub A
  have hd2 := hd1.rpow_const (p := 1 / (α + 1)) (Or.inl hrad_pos.ne')
  refine ((hd2.const_sub (1 : ℝ)).exp).congr_deriv ?_
  rw [one_sub_log_w_eq hx0, w_of_nonneg hx0]; dsimp only [A]
  have hpow : (((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))) ^ α =
      ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (α / (α + 1)) := by
    rw [← Real.rpow_mul hrad_pos.le, one_div_mul_eq_div]
  have hexp : 1 / (α + 1) - 1 = -(α / (α + 1)) := by field_simp; ring
  rw [hpow, hexp, Real.rpow_neg hrad_pos.le, div_eq_mul_inv]
  have hα1 : α + 1 ≠ 0 := by linarith
  field_simp; rfl

/-- Spatial derivative `∂_x w = - (w / (1 - log w)^α) (β x^(β - 1)) (1 + x^β)^α` on `(x₁(t), ∞)`
for `α, β, ρ > 0` and `t ≥ 0`. -/
theorem hasDerivAt_w_x {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    HasDerivAt (w α β ρ t)
      (-w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α *
        (β * x ^ (β - 1)) * (1 + x ^ β) ^ α) x := by
  have hx_pos : 0 < x := lt_of_le_of_lt (xLevel_nonneg hα hρ zero_lt_one le_rfl ht β) hx
  have hrad_pos := rad_gt_zero_of_gt_xLevel_one hα hβ hρ ht hx
  have h1x_pos : 0 < 1 + x ^ β := by positivity
  have hd_xb := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hx_pos.ne')).const_add 1
  have hd_pow := (hd_xb.rpow_const (p := α + 1) (Or.inl h1x_pos.ne')).sub_const (ρ * (α + 1) * t)
  have hd_exp := ((hd_pow.rpow_const (p := 1 / (α + 1)) (Or.inl hrad_pos.ne')).const_sub 1).exp
  have h_congr : w α β ρ t =ᶠ[nhds x] fun y ↦
      Real.exp (1 - ((1 + y ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))) := by
    filter_upwards [lt_mem_nhds hx_pos] with y hy; exact w_of_nonneg hy.le
  refine (hd_exp.congr_of_eventuallyEq h_congr).congr_deriv ?_
  rw [one_sub_log_w_eq hx_pos.le, w_of_nonneg hx_pos.le, add_sub_cancel_right]
  have hpow : (((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))) ^ α =
      ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (α / (α + 1)) := by
    rw [← Real.rpow_mul hrad_pos.le, one_div_mul_eq_div]
  have hexp : 1 / (α + 1) - 1 = -(α / (α + 1)) := by field_simp; ring
  rw [hpow, hexp, Real.rpow_neg hrad_pos.le, div_eq_mul_inv]
  have hα1 : α + 1 ≠ 0 := by linarith
  field_simp

theorem deriv_w_x {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    deriv (w α β ρ t) x =
      -w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α * (β * x ^ (β - 1)) * (1 + x ^ β) ^ α :=
  (hasDerivAt_w_x hα hβ hρ ht hx).deriv

/-- Continuity of `w(t, ·)` on `[x₁(t), ∞)` for `α, β, ρ > 0` and `t ≥ 0`. -/
theorem continuousOn_w_x_Ici_one {α β ρ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) :
    ContinuousOn (w α β ρ t) (Set.Ici (xLevel α β ρ 1 t)) := by
  have hx1_nonneg := xLevel_nonneg hα hρ zero_lt_one le_rfl ht β
  refine ContinuousOn.congr (f := fun x ↦
      Real.exp (1 - ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)))) ?_
    (fun _ hx ↦ w_of_nonneg (le_trans hx1_nonneg hx))
  refine Real.continuous_exp.comp_continuousOn (continuousOn_const.sub ?_)
  refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by positivity))
  refine (ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr (by linarith))).sub continuousOn_const
  exact continuousOn_const.add (Real.continuous_rpow_const hβ.le).continuousOn

/-- Strict spatial negativity of `∂_x w(t, x)` on `(x₁(t), ∞)` for `α, β, ρ > 0` and `t ≥ 0`. -/
theorem deriv_w_x_neg {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    deriv (w α β ρ t) x < 0 := by
  rw [deriv_w_x hα hβ hρ ht hx]
  have hx_pos : 0 < x := lt_of_le_of_lt (xLevel_nonneg hα hρ zero_lt_one le_rfl ht β) hx
  have hw_pos : 0 < w α β ρ t x := w_pos α β ρ t x
  have hlog_pos : 0 < (1 - Real.log (w α β ρ t x)) ^ α :=
    Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hx)) α
  have hprod_pos : 0 < w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α *
      (β * x ^ (β - 1)) * (1 + x ^ β) ^ α := by positivity
  rw [show -w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α * (β * x ^ (β - 1)) * (1 + x ^ β) ^ α =
      -(w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α * (β * x ^ (β - 1)) * (1 + x ^ β) ^ α) by
    ring]
  exact neg_lt_zero.mpr hprod_pos

/-- Strict spatial antitonicity of `w(t, ·)` on `[x₁(t), ∞)` for `α, β, ρ > 0` and `t ≥ 0`. -/
theorem strictAntiOn_w_x_Ici_one {α β ρ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) :
    StrictAntiOn (w α β ρ t) (Set.Ici (xLevel α β ρ 1 t)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuousOn_w_x_Ici_one hα hβ hρ ht) ?_
  rw [interior_Ici]; exact fun _ hx ↦ deriv_w_x_neg hα hβ hρ ht hx

/-- Strict spatial antitonicity of `w(t, ·)` on `[x_Λ(t), ∞)` for `α, β, ρ > 0`, `Λ ∈ (0, 1)`, and
`t ≥ 0`. -/
theorem strictAntiOn_w_x {α β ρ Λ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    StrictAntiOn (w α β ρ t) (Set.Ici (xLevel α β ρ Λ t)) :=
  (strictAntiOn_w_x_Ici_one hα hβ hρ ht).mono fun _ hx ↦
    le_of_lt (lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ hΛ ht) hx)

/-- Comparison `v₀(x) ≤ w(t, x)` on `[x₁(t), ∞)` for `α, β, ρ > 0` and `t ≥ 0`. -/
theorem v0_le_w {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t ≤ x) :
    v0 β x ≤ w α β ρ t x := by
  have hx0 := le_trans (xLevel_nonneg hα hρ zero_lt_one le_rfl ht β) hx
  rw [v0_of_nonneg hx0, w_of_nonneg hx0]; apply Real.exp_le_exp.mpr
  have hpt : 0 ≤ ρ * (α + 1) * t := by positivity
  have hrad_nonneg : 0 ≤ (1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t := by
    rcases eq_or_lt_of_le hx with rfl | hx_lt
    · have h1 := one_add_xLevel_rpow hα hβ hρ zero_lt_one le_rfl ht
      simp only [Real.log_one, sub_zero, Real.one_rpow] at h1
      rw [h1, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
      linarith
    · exact (rad_gt_zero_of_gt_xLevel_one hα hβ hρ ht hx_lt).le
  have hrpow : ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1)) ≤ 1 + x ^ β := calc
    ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))
        ≤ ((1 + x ^ β) ^ (α + 1)) ^ (1 / (α + 1)) :=
          Real.rpow_le_rpow hrad_nonneg (by linarith) (by positivity)
    _ = 1 + x ^ β := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]
  linarith

/-- Second spatial derivative identity for `w(t, ·)` on `(x₁(t), ∞)` for `α, β, ρ > 0` and
`t ≥ 0`. -/
theorem hasDerivAt_deriv_w_x {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    HasDerivAt (deriv (w α β ρ t))
      (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α *
        ((β * x ^ (β - 1)) ^ 2 * (1 + x ^ β) ^ (2 * α) *
          ((1 - Real.log (w α β ρ t x)) ^ (-α) +
            α * (1 - Real.log (w α β ρ t x)) ^ (-(α + 1)) -
            α * (1 + x ^ β) ^ (-(α + 1))) +
          β * (1 - β) * x ^ (β - 2) * (1 + x ^ β) ^ α)) x := by
  have hx_pos : 0 < x := lt_of_le_of_lt (xLevel_nonneg hα hρ zero_lt_one le_rfl ht β) hx
  have hw_pos : 0 < w α β ρ t x := w_pos α β ρ t x
  have hLw_pos := lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hx)
  have h1x_pos : 0 < 1 + x ^ β := by positivity
  set d_w := -w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α * (β * x ^ (β - 1)) * (1 + x ^ β) ^ α
  have hdw : HasDerivAt (w α β ρ t) d_w x := hasDerivAt_w_x hα hβ hρ ht hx
  have hd_f1 := HasDerivAt.fun_mul hdw.fun_neg
    (((hdw.log hw_pos.ne').const_sub 1).rpow_const (p := -α) (Or.inl hLw_pos.ne'))
  have hd_phi' := (Real.hasDerivAt_rpow_const (x := x) (p := β - 1) (Or.inl hx_pos.ne')).const_mul β
  have hd_1x := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hx_pos.ne')).const_add 1).rpow_const
    (p := α) (Or.inl h1x_pos.ne')
  have h_congr : deriv (w α β ρ t) =ᶠ[nhds x] fun y ↦
      (-w α β ρ t y * (1 - Real.log (w α β ρ t y)) ^ (-α)) *
        ((β * y ^ (β - 1)) * (1 + y ^ β) ^ α) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    have hLy_pos := lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hy)
    rw [deriv_w_x hα hβ hρ ht hy, Real.rpow_neg hLy_pos.le]; ring
  refine ((HasDerivAt.fun_mul hd_f1 (HasDerivAt.fun_mul hd_phi' hd_1x)).congr_of_eventuallyEq
    h_congr).congr_deriv ?_
  dsimp only [d_w]
  have hw_ne : w α β ρ t x ≠ 0 := hw_pos.ne'
  have hLw_α1_eq : (1 - Real.log (w α β ρ t x)) ^ (-α - 1) =
      (1 - Real.log (w α β ρ t x)) ^ (-(α + 1)) := by congr 1; ring
  have hLw_split : (1 - Real.log (w α β ρ t x)) ^ (-(α + 1)) =
      ((1 - Real.log (w α β ρ t x)) ^ α)⁻¹ * (1 - Real.log (w α β ρ t x))⁻¹ := by
    rw [Real.rpow_neg hLw_pos.le, Real.rpow_add hLw_pos, Real.rpow_one, mul_inv]
  have h1x_pow2 : (1 + x ^ β) ^ (2 * α) = ((1 + x ^ β) ^ α) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1x_pos.le]; congr 1; ring
  have h1x_m1 : (1 + x ^ β) ^ (α - 1) = (1 + x ^ β) ^ α * (1 + x ^ β)⁻¹ := by
    rw [Real.rpow_sub h1x_pos, Real.rpow_one, div_eq_mul_inv]
  have h1x_neg : (1 + x ^ β) ^ (-(α + 1)) = ((1 + x ^ β) ^ α)⁻¹ * (1 + x ^ β)⁻¹ := by
    rw [Real.rpow_neg h1x_pos.le, Real.rpow_add h1x_pos, Real.rpow_one, mul_inv]
  have hxb2 : x ^ (β - 1 - 1) = x ^ (β - 2) := by congr 1; ring
  have hLw_ne : (1 - Real.log (w α β ρ t x)) ^ α ≠ 0 := (Real.rpow_pos_of_pos hLw_pos α).ne'
  have h1x_α_ne : (1 + x ^ β) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1x_pos α).ne'
  rw [hLw_α1_eq, Real.rpow_neg hLw_pos.le α, hLw_split, h1x_pow2, h1x_m1, h1x_neg, hxb2]
  field_simp [hw_ne, hLw_ne, h1x_α_ne]; ring

theorem deriv_deriv_w_x {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    deriv (deriv (w α β ρ t)) x =
      w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α *
        ((β * x ^ (β - 1)) ^ 2 * (1 + x ^ β) ^ (2 * α) *
          ((1 - Real.log (w α β ρ t x)) ^ (-α) +
            α * (1 - Real.log (w α β ρ t x)) ^ (-(α + 1)) -
            α * (1 + x ^ β) ^ (-(α + 1))) +
          β * (1 - β) * x ^ (β - 2) * (1 + x ^ β) ^ α) :=
  (hasDerivAt_deriv_w_x hα hβ hρ ht hx).deriv

/-- Lower bound on `∂²w/∂x²` keeping the squared-gradient term for `α, ρ > 0`,
`0 < β < 1 / (α + 1)`, `t ≥ 0`, and `x > x₁(t)`. -/
theorem sq_grad_le_deriv_deriv_w_x {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ (2 * α) *
        (β * x ^ (β - 1)) ^ 2 * (1 + x ^ β) ^ (2 * α) ≤
      deriv (deriv (w α β ρ t)) x := by
  have hx_pos : 0 < x := lt_of_le_of_lt (xLevel_nonneg hα hρ zero_lt_one le_rfl ht β) hx
  have hβ1 : β < 1 := hβα.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have hLw_le_1x : 1 - Real.log (w α β ρ t x) ≤ 1 + x ^ β := by
    have hlog_le := Real.log_le_log (v0_pos β x) (v0_le_w hα hβ hρ ht hx.le)
    have hv0_eq := one_sub_log_v0_of_nonneg β hx_pos.le; linarith
  have hLw_pos := lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hx)
  have h_rpow_ge := Real.rpow_le_rpow_of_nonpos hLw_pos hLw_le_1x (show -(α + 1) ≤ 0 by linarith)
  have h_extra1 : 0 ≤ α * (1 - Real.log (w α β ρ t x)) ^ (-(α + 1)) -
      α * (1 + x ^ β) ^ (-(α + 1)) := by
    have := mul_le_mul_of_nonneg_left h_rpow_ge hα.le; linarith
  have h_extra2 : 0 ≤ β * (1 - β) * x ^ (β - 2) * (1 + x ^ β) ^ α := by
    have : 0 < 1 - β := sub_pos.mpr hβ1; positivity
  rw [deriv_deriv_w_x hα hβ hρ ht hx]
  have h2α : (1 - Real.log (w α β ρ t x)) ^ (2 * α) =
      (1 - Real.log (w α β ρ t x)) ^ α * (1 - Real.log (w α β ρ t x)) ^ α := by
    rw [← Real.rpow_add hLw_pos]; congr 1; ring
  rw [show w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ (2 * α) *
      (β * x ^ (β - 1)) ^ 2 * (1 + x ^ β) ^ (2 * α) =
        w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α *
          ((β * x ^ (β - 1)) ^ 2 * (1 + x ^ β) ^ (2 * α) *
            (1 - Real.log (w α β ρ t x)) ^ (-α)) by
    rw [h2α, Real.rpow_neg hLw_pos.le]; field_simp [(Real.rpow_pos_of_pos hLw_pos α).ne']]
  have hw_pos := w_pos α β ρ t x
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_prod_le := mul_le_mul_of_nonneg_left
    (show (1 - Real.log (w α β ρ t x)) ^ (-α) ≤
      (1 - Real.log (w α β ρ t x)) ^ (-α) + α * (1 - Real.log (w α β ρ t x)) ^ (-(α + 1)) -
        α * (1 + x ^ β) ^ (-(α + 1)) by linarith)
    (show 0 ≤ (β * x ^ (β - 1)) ^ 2 * (1 + x ^ β) ^ (2 * α) by positivity)
  linarith

/-- Nonnegativity `0 ≤ ∂²w/∂x²(t, x)` on `(x₁(t), ∞)` for `α, ρ > 0`, `0 < β < 1 / (α + 1)`, and
`t ≥ 0`. -/
theorem deriv_deriv_w_x_nonneg {α β ρ t x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (ht : 0 ≤ t) (hx : xLevel α β ρ 1 t < x) :
    0 ≤ deriv (deriv (w α β ρ t)) x := by
  refine le_trans ?_ (sq_grad_le_deriv_deriv_w_x hα hβ hβα hρ ht hx)
  have hw_pos := w_pos α β ρ t x
  have hLw_pos := lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hx)
  have hx_pos : 0 < x := lt_of_le_of_lt (xLevel_nonneg hα hρ zero_lt_one le_rfl ht β) hx
  positivity

/-- Spatial convexity of `w(t, ·)` on `[x₁(t), ∞)` for `α, ρ > 0`, `0 < β < 1 / (α + 1)`, and
`t ≥ 0`. -/
theorem convexOn_w_x_Ici_one {α β ρ t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (ht : 0 ≤ t) :
    ConvexOn ℝ (Set.Ici (xLevel α β ρ 1 t)) (w α β ρ t) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici _) (continuousOn_w_x_Ici_one hα hβ hρ ht) ?_ ?_ ?_
  · rw [interior_Ici]
    exact fun _ hx ↦ (hasDerivAt_w_x hα hβ hρ ht hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun _ hx ↦ (hasDerivAt_deriv_w_x hα hβ hρ ht hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro x hx
    simpa [Function.iterate_succ, Function.iterate_zero] using
      deriv_deriv_w_x_nonneg hα hβ hβα hρ ht hx

/-- Spatial convexity of `w(t, ·)` on `[x_Λ(t), ∞)` for `α, ρ > 0`, `0 < β < 1 / (α + 1)`,
`Λ ∈ (0, 1)`, and `t ≥ 0`. -/
theorem convexOn_w_x {α β ρ Λ t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β < 1 / (α + 1))
    (hρ : 0 < ρ) (hΛ : Λ ∈ Set.Ioo 0 1) (ht : 0 ≤ t) :
    ConvexOn ℝ (Set.Ici (xLevel α β ρ Λ t)) (w α β ρ t) :=
  (convexOn_w_x_Ici_one hα hβ hβα hρ ht).subset
    (fun _ hx ↦ le_of_lt (lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ hΛ ht) hx))
    (convex_Ici _)

/-- Uniform convergence `∂_x w(t, x_Λ(t)) → 0` as `t → +∞` over `Λ ∈ (0, 1)` for `α, ρ > 0` and
`0 < β < 1 / (α + 1)`. -/
theorem exists_abs_deriv_w_xLevel_lt {α β ρ η : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ T > 0, ∀ t ≥ T, ∀ Λ ∈ Set.Ioo 0 1, |deriv (w α β ρ t) (xLevel α β ρ Λ t)| < η := by
  have hα1 : 0 < α + 1 := by linarith
  have hexp_neg : α * β + β - 1 < 0 := by have := (lt_div_iff₀ hα1).mp hβα; linarith
  set M := β * (2 : ℝ) ^ α
  have hM : 0 < M := by positivity
  set R := max 1 ((η / M) ^ (1 / (α * β + β - 1)) + 1)
  set T := (R ^ β + 1) ^ (α + 1) / (ρ * (α + 1))
  have hT : 0 < T := by positivity
  refine ⟨T, hT, fun t ht Λ hΛ ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans hT.le ht
  have hx1_lt := xLevel_one_lt_xLevel hα hβ hρ hΛ ht0
  set x := xLevel α β ρ Λ t
  have hx_ge_R : R ≤ x := by
    have hpt_ge : (R ^ β + 1) ^ (α + 1) ≤ ρ * (α + 1) * t := by
      have hm := (div_le_iff₀ (show 0 < ρ * (α + 1) by positivity)).mp ht; linarith
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog := Real.log_neg hΛ.1 hΛ.2
    have hpow_pos : 0 ≤ (1 - Real.log Λ) ^ (α + 1) := Real.rpow_nonneg (by linarith) (α + 1)
    have hinner_ge : R ^ β + 1 ≤
        ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) := calc
      R ^ β + 1 = ((R ^ β + 1) ^ (α + 1)) ^ (1 / (α + 1)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα1.ne', Real.rpow_one]
      _ ≤ ((1 - Real.log Λ) ^ (α + 1) + ρ * (α + 1) * t) ^ (1 / (α + 1)) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    calc
      R = (R ^ β) ^ (1 / β) := by
        rw [← Real.rpow_mul hR_pos.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
      _ ≤ x := by
        dsimp only [x]; rw [xLevel_def]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx_ge_R
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [deriv_w_x hα hβ hρ ht0 hx1_lt, w_xLevel hα hβ hρ hΛ.1 hΛ.2.le ht0]
  have hlogΛ : Real.log Λ < 0 := Real.log_neg hΛ.1 hΛ.2
  have hLΛ_pos : 0 < 1 - Real.log Λ := by linarith
  have hΛ_pos : 0 < Λ := hΛ.1
  have hfac1_le : Λ / (1 - Real.log Λ) ^ α ≤ 1 :=
    div_le_one_of_le₀ (le_trans hΛ.2.le (Real.one_le_rpow (by linarith) hα.le)) (by positivity)
  have h1xb_le : 1 + x ^ β ≤ 2 * x ^ β := by
    have : 1 ≤ x ^ β := Real.one_le_rpow hx1 hβ.le; linarith
  have h1xb_α : (1 + x ^ β) ^ α ≤ (2 : ℝ) ^ α * x ^ (α * β) := calc
    (1 + x ^ β) ^ α ≤ (2 * x ^ β) ^ α := Real.rpow_le_rpow (by positivity) h1xb_le hα.le
    _ = (2 : ℝ) ^ α * (x ^ β) ^ α := Real.mul_rpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ α * x ^ (α * β) := by rw [← Real.rpow_mul hx_pos.le, mul_comm β α]
  rw [show -Λ / (1 - Real.log Λ) ^ α * (β * x ^ (β - 1)) * (1 + x ^ β) ^ α =
      -((Λ / (1 - Real.log Λ) ^ α) * (β * x ^ (β - 1) * (1 + x ^ β) ^ α)) by ring,
    abs_neg, abs_of_pos (by positivity)]
  have h_prod_le : (Λ / (1 - Real.log Λ) ^ α) * (β * x ^ (β - 1) * (1 + x ^ β) ^ α) ≤
      M * x ^ (α * β + β - 1) := calc
    (Λ / (1 - Real.log Λ) ^ α) * (β * x ^ (β - 1) * (1 + x ^ β) ^ α)
        ≤ 1 * (β * x ^ (β - 1) * ((2 : ℝ) ^ α * x ^ (α * β))) :=
          mul_le_mul hfac1_le (mul_le_mul_of_nonneg_left h1xb_α (by positivity))
            (by positivity) zero_le_one
    _ = M * (x ^ (α * β) * x ^ (β - 1)) := by dsimp only [M]; ring
    _ = M * x ^ (α * β + β - 1) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hx_gt_thresh : (η / M) ^ (1 / (α * β + β - 1)) < x := by
    have : (η / M) ^ (1 / (α * β + β - 1)) + 1 ≤ R := le_max_right _ _; linarith
  have hx_rpow_lt : x ^ (α * β + β - 1) < η / M := calc
    x ^ (α * β + β - 1) < ((η / M) ^ (1 / (α * β + β - 1))) ^ (α * β + β - 1) :=
      Real.rpow_lt_rpow_of_neg (by positivity) hx_gt_thresh hexp_neg
    _ = η / M := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_neg.ne, Real.rpow_one]
  exact h_prod_le.trans_lt ((mul_lt_mul_of_pos_left hx_rpow_lt hM).trans_eq
    (mul_div_cancel₀ η hM.ne'))

/-- Sub-exponential upper bound `w(t, x) ≤ exp(-x^β + (ρ (α + 1) t)^(1 / (α + 1)))` on
`[x_Λ(t), ∞)` for `α, β, ρ > 0`, `Λ ∈ (0, 1]`, and `t ≥ 0`. -/
theorem w_le_exp_neg_rpow_add {α β ρ Λ t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1) (ht : 0 ≤ t) (hx : xLevel α β ρ Λ t ≤ x) :
    w α β ρ t x ≤ Real.exp (-x ^ β + (ρ * (α + 1) * t) ^ (1 / (α + 1))) := by
  have hx1_le : xLevel α β ρ 1 t ≤ x :=
    le_trans (antitoneOn_xLevel_level hα hβ hρ ht ⟨hΛ0, hΛ1⟩ ⟨zero_lt_one, le_rfl⟩ hΛ1) hx
  have hx0 := le_trans (xLevel_nonneg hα hρ zero_lt_one le_rfl ht β) hx1_le
  rw [w_of_nonneg hx0]; apply Real.exp_le_exp.mpr
  set u := ((1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t) ^ (1 / (α + 1))
  set v := (ρ * (α + 1) * t) ^ (1 / (α + 1))
  have hrad_nonneg : 0 ≤ (1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t := by
    rcases eq_or_lt_of_le hx1_le with rfl | hx_lt
    · have h1 := one_add_xLevel_rpow hα hβ hρ zero_lt_one le_rfl ht
      simp only [Real.log_one, sub_zero, Real.one_rpow] at h1
      rw [h1, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
      linarith
    · exact (rad_gt_zero_of_gt_xLevel_one hα hβ hρ ht hx_lt).le
  have hu0 : 0 ≤ u := Real.rpow_nonneg hrad_nonneg _
  have hv0 : 0 ≤ v := by positivity
  have huv_pow : (1 + x ^ β) ^ (α + 1) ≤ (u + v) ^ (α + 1) := by
    have hu_pow : u ^ (α + 1) = (1 + x ^ β) ^ (α + 1) - ρ * (α + 1) * t := by
      dsimp only [u]
      rw [← Real.rpow_mul hrad_nonneg, one_div_mul_cancel (by linarith), Real.rpow_one]
    have hv_pow : v ^ (α + 1) = ρ * (α + 1) * t := by
      dsimp only [v]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    rw [show (1 + x ^ β) ^ (α + 1) = u ^ (α + 1) + v ^ (α + 1) by linarith]
    rcases eq_or_lt_of_le (add_nonneg hu0 hv0) with h_zero | h_pos
    · simp [show u = 0 by linarith, show v = 0 by linarith,
        Real.zero_rpow (by linarith : α + 1 ≠ 0)]
    · have h1 : u ^ (α + 1) = u * u ^ α := by
        rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
        · simp [← hu_eq, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
        · rw [mul_comm, ← Real.rpow_add_one hu_pos.ne', add_comm]
      have h2 : v ^ (α + 1) = v * v ^ α := by
        rcases eq_or_lt_of_le hv0 with hv_eq | hv_pos
        · simp [← hv_eq, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
        · rw [mul_comm, ← Real.rpow_add_one hv_pos.ne', add_comm]
      rw [h1, h2, show (u + v) ^ (α + 1) = u * (u + v) ^ α + v * (u + v) ^ α by
        rw [← add_mul, mul_comm, ← Real.rpow_add_one h_pos.ne', add_comm]]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0 (by linarith) hα.le) hu0)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv0 (by linarith) hα.le) hv0)
  have h1x_le_uv : 1 + x ^ β ≤ u + v := calc
    1 + x ^ β = ((1 + x ^ β) ^ (α + 1)) ^ (1 / (α + 1)) := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]
    _ ≤ ((u + v) ^ (α + 1)) ^ (1 / (α + 1)) :=
      Real.rpow_le_rpow (by positivity) huv_pow (by positivity)
    _ = u + v := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith), Real.rpow_one]
  linarith

/-! ### Cubic smoothing polynomial `g_ε` -/

/-- Cubic smoothing polynomial `g_ε(y) = 3 (1 - y/ε + y²/(3 ε²)) y` cutting off at height `ε`. -/
noncomputable def gEps (ε y : ℝ) : ℝ :=
  3 * (1 - y / ε + y ^ 2 / (3 * ε ^ 2)) * y

theorem gEps_def (ε y : ℝ) : gEps ε y = 3 * (1 - y / ε + y ^ 2 / (3 * ε ^ 2)) * y := by
  unfold gEps; rfl

/-- Factored cubic representation `g_ε(y) = ε (1 - (1 - y/ε)³)` for `ε ≠ 0`. -/
theorem gEps_eq_cube {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) :
    gEps ε y = ε * (1 - (1 - y / ε) ^ 3) := by rw [gEps_def]; field_simp; ring

@[simp, grind =]
theorem gEps_zero (ε : ℝ) : gEps ε 0 = 0 := by rw [gEps_def]; ring

@[simp, grind =]
theorem gEps_self {ε : ℝ} (hε : ε ≠ 0) : gEps ε ε = ε := by rw [gEps_eq_cube hε, div_self hε]; ring

/-- Smoothness (`C^n`) of `g_ε`. -/
theorem contDiff_gEps {n : WithTop ℕ∞} (ε : ℝ) : ContDiff ℝ n (gEps ε) := by unfold gEps; fun_prop

/-- First derivative `g_ε'(y) = 3 (1 - y/ε)²` for `ε ≠ 0`. -/
theorem hasDerivAt_gEps {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) :
    HasDerivAt (gEps ε) (3 * (1 - y / ε) ^ 2) y := by
  rw [funext (gEps_eq_cube hε)]
  have h1 : HasDerivAt (fun z ↦ 1 - z / ε) (-(1 / ε)) y :=
    ((hasDerivAt_id y).div_const ε).const_sub 1
  refine (((h1.fun_pow 3).const_sub 1).const_mul ε).congr_deriv ?_
  push_cast; field_simp

theorem deriv_gEps {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) :
    deriv (gEps ε) y = 3 * (1 - y / ε) ^ 2 :=
  (hasDerivAt_gEps hε y).deriv

@[simp, grind =]
theorem deriv_gEps_self {ε : ℝ} (hε : ε ≠ 0) : deriv (gEps ε) ε = 0 := by
  rw [deriv_gEps hε, div_self hε]; ring

/-- Second derivative `g_ε''(y) = -(6/ε) (1 - y/ε)` for `ε ≠ 0`. -/
theorem hasDerivAt_gEps_deriv {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) :
    HasDerivAt (deriv (gEps ε)) (-(6 / ε) * (1 - y / ε)) y := by
  rw [funext (deriv_gEps hε)]
  have h1 : HasDerivAt (fun z ↦ 1 - z / ε) (-(1 / ε)) y :=
    ((hasDerivAt_id y).div_const ε).const_sub 1
  refine ((h1.fun_pow 2).const_mul 3).congr_deriv ?_
  push_cast; field_simp; ring

theorem deriv_deriv_gEps {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) :
    deriv (deriv (gEps ε)) y = -(6 / ε) * (1 - y / ε) :=
  (hasDerivAt_gEps_deriv hε y).deriv

@[simp, grind =]
theorem deriv_deriv_gEps_self {ε : ℝ} (hε : ε ≠ 0) : deriv (deriv (gEps ε)) ε = 0 := by
  rw [deriv_deriv_gEps hε, div_self hε]; ring

/-- Lower comparison `y ≤ g_ε(y)` for `ε > 0` and `y ∈ [0, ε]`. -/
theorem le_gEps {ε y : ℝ} (hε : 0 < ε) (hy0 : 0 ≤ y) (hyε : y ≤ ε) :
    y ≤ gEps ε y := by
  have hdiff : gEps ε y - y = y * (ε - y) * (2 * ε - y) / ε ^ 2 := by
    rw [gEps_def]; field_simp; ring
  have h1 : 0 ≤ ε - y := sub_nonneg.mpr hyε
  have h2 : 0 ≤ 2 * ε - y := by linarith
  have hnonneg : 0 ≤ y * (ε - y) * (2 * ε - y) / ε ^ 2 := by positivity
  linarith

/-- Upper linear comparison `g_ε(y) ≤ 3 y` for `ε > 0` and `y ≤ ε`. -/
theorem gEps_le_three_mul {ε y : ℝ} (hε : 0 < ε) (hyε : y ≤ ε) :
    gEps ε y ≤ 3 * y := by
  have hdiff : 3 * y - gEps ε y = y ^ 2 * (3 * ε - y) / ε ^ 2 := by
    rw [gEps_def]; field_simp; ring
  have h1 : 0 ≤ 3 * ε - y := by linarith
  have hnonneg : 0 ≤ y ^ 2 * (3 * ε - y) / ε ^ 2 := by positivity
  linarith

/-- Cutoff bound `g_ε(y) ≤ ε` for `ε > 0` and `y ≤ ε`. -/
theorem gEps_le_self {ε y : ℝ} (hε : 0 < ε) (hyε : y ≤ ε) :
    gEps ε y ≤ ε := by
  rw [gEps_eq_cube hε.ne']
  have h1 : 0 ≤ 1 - y / ε := sub_nonneg.mpr ((div_le_one hε).mpr hyε)
  have h2 : 0 ≤ ε * (1 - y / ε) ^ 3 := by positivity
  linarith

/-- Strict positivity `0 < g_ε(y)` for `ε > 0` and `y ∈ (0, ε]`. -/
theorem gEps_pos {ε y : ℝ} (hε : 0 < ε) (hy0 : 0 < y) (hyε : y ≤ ε) :
    0 < gEps ε y :=
  lt_of_lt_of_le hy0 (le_gEps hε hy0.le hyε)

/-- Strict monotonicity of `g_ε` on `ℝ` for `ε > 0`. -/
theorem strictMono_gEps {ε : ℝ} (hε : 0 < ε) : StrictMono (gEps ε) := fun y₁ y₂ hy ↦ by
  rw [gEps_eq_cube hε.ne', gEps_eq_cube hε.ne']
  have hdiv : y₁ / ε < y₂ / ε := div_lt_div_of_pos_right hy hε
  have hpow : (1 - y₂ / ε) ^ 3 < (1 - y₁ / ε) ^ 3 := Odd.strictMono_pow (by decide) (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) hε

/-- Strict monotonicity of `g_ε` on `[0, ε]` for `ε > 0`. -/
theorem strictMonoOn_gEps {ε : ℝ} (hε : 0 < ε) : StrictMonoOn (gEps ε) (Set.Icc 0 ε) :=
  (strictMono_gEps hε).strictMonoOn _

/-! ### Pasted `C²` subsolution `v(t, x)` (`subsolV`), regularity, derivatives, and convexity -/

/-- Pasted `C²` subsolution `v(t, x)` equal to `ε` for `x < x_ε(t)` and `g_ε(w(t, x))` for
`x ≥ x_ε(t)`. -/
noncomputable def subsolV (α β ρ ε t x : ℝ) : ℝ :=
  if x < xLevel α β ρ ε t then ε else gEps ε (w α β ρ t x)

theorem subsolV_def (α β ρ ε t x : ℝ) :
    subsolV α β ρ ε t x = if x < xLevel α β ρ ε t then ε else gEps ε (w α β ρ t x) := by
  unfold subsolV; rfl

theorem subsolV_of_lt {α β ρ ε t x : ℝ} (hx : x < xLevel α β ρ ε t) :
    subsolV α β ρ ε t x = ε := by rw [subsolV_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem subsolV_of_le {α β ρ ε t x : ℝ} (hx : xLevel α β ρ ε t ≤ x) :
    subsolV α β ρ ε t x = gEps ε (w α β ρ t x) := by
  rw [subsolV_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

private lemma eps_lt_one {ε : ℝ} (hε1 : ε < Real.exp (-1)) : ε < 1 :=
  hε1.trans (Real.exp_lt_one_iff.mpr (by norm_num))

@[simp, grind =]
theorem subsolV_xLevel {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    subsolV α β ρ ε t (xLevel α β ρ ε t) = ε := by
  rw [subsolV_of_le le_rfl, w_xLevel hα hβ hρ hε.1 (eps_lt_one hε.2).le ht, gEps_self hε.1.ne']

/-- On `[x_ε(t), ∞)` with `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, and `t ≥ 0`, `w(t, x) ≤ ε`. -/
theorem w_le_eps_of_xLevel_le {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    w α β ρ t x ≤ ε := by
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, eps_lt_one hε.2⟩
  exact ((strictAntiOn_w_x hα hβ hρ hε_ioo ht).antitoneOn le_rfl hx hx).trans_eq
    (w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht)

/-- Range bound `v(t, x) ∈ (0, ε]` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, and `t ≥ 0`. -/
theorem subsolV_mem_Ioc {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    subsolV α β ρ ε t x ∈ Set.Ioc 0 ε := by
  by_cases hx : x < xLevel α β ρ ε t
  · rw [subsolV_of_lt hx]; exact ⟨hε.1, le_rfl⟩
  · have hw_le := w_le_eps_of_xLevel_le hα hβ hρ hε ht (not_lt.mp hx)
    rw [subsolV_of_le (not_lt.mp hx)]
    exact ⟨gEps_pos hε.1 (w_pos α β ρ t x) hw_le, gEps_le_self hε.1 hw_le⟩

/-- Spatial monotonicity `Antitone (subsolV α β ρ ε t)` on `ℝ` for `α, β, ρ > 0`,
`ε ∈ (0, e⁻¹)`, and `t ≥ 0`. -/
theorem antitone_subsolV_x {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    Antitone (subsolV α β ρ ε t) := fun x₁ x₂ h12 ↦ by
  by_cases hx₂ : x₂ < xLevel α β ρ ε t
  · rw [subsolV_of_lt (lt_of_le_of_lt h12 hx₂), subsolV_of_lt hx₂]
  · by_cases hx₁ : x₁ < xLevel α β ρ ε t
    · rw [subsolV_of_lt hx₁]; exact (subsolV_mem_Ioc hα hβ hρ hε ht).2
    · rw [subsolV_of_le (not_lt.mp hx₁), subsolV_of_le (not_lt.mp hx₂)]
      exact (strictMono_gEps hε.1).monotone
        ((strictAntiOn_w_x hα hβ hρ ⟨hε.1, eps_lt_one hε.2⟩ ht).antitoneOn
          (not_lt.mp hx₁) (not_lt.mp hx₂) h12)

/-- Lower comparison `w(t, x) ≤ v(t, x)` on `[x_ε(t), ∞)` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, and
`t ≥ 0`. -/
theorem w_le_subsolV {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    w α β ρ t x ≤ subsolV α β ρ ε t x := by
  rw [subsolV_of_le hx]
  exact le_gEps hε.1 (w_pos α β ρ t x).le (w_le_eps_of_xLevel_le hα hβ hρ hε ht hx)

/-- Upper comparison `v(t, x) ≤ 3 w(t, x)` on `[x_ε(t), ∞)` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, and
`t ≥ 0`. -/
theorem subsolV_le_three_mul_w {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    subsolV α β ρ ε t x ≤ 3 * w α β ρ t x := by
  rw [subsolV_of_le hx]
  exact gEps_le_three_mul hε.1 (w_le_eps_of_xLevel_le hα hβ hρ hε ht hx)

/-- Time derivative of `v(t, x)` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, `t > 0`, and `x ∈ ℝ`. -/
theorem hasDerivAt_subsolV_t {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 < t) :
    HasDerivAt (fun s ↦ subsolV α β ρ ε s x)
      (if x < xLevel α β ρ ε t then 0
       else 3 * ρ * (1 - w α β ρ t x / ε) ^ 2 * w α β ρ t x /
         (1 - Real.log (w α β ρ t x)) ^ α) t := by
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, eps_lt_one hε.2⟩
  rcases lt_trichotomy x (xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h]
    have hcont := continuousAt_xLevel_t hα hρ hε_ioo ht.le β
    refine (hasDerivAt_const t ε).congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_order.mp hcont.tendsto).1 x hx_lt] with s hs; exact subsolV_of_lt hs
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht.le, div_self hε.1.ne',
      show 3 * ρ * (1 - 1) ^ 2 * ε / (1 - Real.log ε) ^ α = 0 by ring]
    have hx1_lt := xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht.le
    have hd_gw : HasDerivAt (fun s ↦ gEps ε (w α β ρ s (xLevel α β ρ ε t))) 0 t := by
      refine ((hasDerivAt_gEps hε.1.ne' _).comp t
        (hasDerivAt_w_t hα hβ hρ ht.le hx1_lt)).congr_deriv ?_
      rw [w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht.le, div_self hε.1.ne']; ring
    have h_left : HasDerivWithinAt (fun s ↦ subsolV α β ρ ε s (xLevel α β ρ ε t))
        0 (Set.Ioc 0 t) t :=
      hd_gw.hasDerivWithinAt.congr
        (fun s hs ↦ subsolV_of_le
          ((strictMonoOn_xLevel_t hα hβ hρ hε.1 hε_ioo.2.le).monotoneOn hs.1.le ht.le hs.2))
        (by rw [subsolV_xLevel hα hβ hρ hε ht.le, w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht.le,
              gEps_self hε.1.ne'])
    have h_oi : HasDerivWithinAt (fun s ↦ subsolV α β ρ ε s (xLevel α β ρ ε t))
        0 (Set.Ioi t) t :=
      (hasDerivAt_const t ε).hasDerivWithinAt.congr
        (fun s hs ↦ subsolV_of_lt
          (strictMonoOn_xLevel_t hα hβ hρ hε.1 hε_ioo.2.le ht.le (ht.trans hs).le hs))
        (subsolV_xLevel hα hβ hρ hε ht.le)
    refine (h_left.union h_oi.Ici_of_Ioi).hasDerivAt
      (Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs ↦ ?_)
    exact (le_or_gt s t).imp (fun hst ↦ ⟨hs, hst⟩) le_of_lt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le)]
    have hx1_lt := lt_trans (xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht.le) hx_gt
    have hgw : HasDerivAt (fun s ↦ gEps ε (w α β ρ s x))
        (3 * ρ * (1 - w α β ρ t x / ε) ^ 2 * w α β ρ t x /
          (1 - Real.log (w α β ρ t x)) ^ α) t := by
      refine ((hasDerivAt_gEps hε.1.ne' _).comp t
        (hasDerivAt_w_t hα hβ hρ ht.le hx1_lt)).congr_deriv ?_; ring
    have hcont := continuousAt_xLevel_t hα hρ hε_ioo ht.le β
    refine hgw.congr_of_eventuallyEq ?_
    filter_upwards [(tendsto_order.mp hcont.tendsto).2 x hx_gt] with s hs; exact subsolV_of_le hs.le

/-- Upper bound `∂_t v(t, x) ≤ 3 ρ w(t, x) / (1 - log w(t, x))^α` for `α, β, ρ > 0`,
`ε ∈ (0, e⁻¹)`, `t > 0`, and `x ≥ x_ε(t)`. -/
theorem deriv_subsolV_t_le {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 < t) (hx : xLevel α β ρ ε t ≤ x) :
    deriv (fun s ↦ subsolV α β ρ ε s x) t ≤
      3 * ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α := by
  rw [(hasDerivAt_subsolV_t hα hβ hρ hε ht).deriv,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]
  have hw_pos := w_pos α β ρ t x
  have hw_le := w_le_eps_of_xLevel_le hα hβ hρ hε ht.le hx
  have h1_sub_le : (1 - w α β ρ t x / ε) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 - w α β ρ t x / ε := sub_nonneg.mpr ((div_le_one hε.1).mpr hw_le)
    have h1 : 0 ≤ w α β ρ t x / ε := div_nonneg hw_pos.le hε.1.le
    nlinarith
  have hx1_lt := lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ ⟨hε.1, eps_lt_one hε.2⟩ ht.le) hx
  have hLw_pos : 0 < (1 - Real.log (w α β ρ t x)) ^ α :=
    Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht.le hx1_lt)) α
  rw [show 3 * ρ * (1 - w α β ρ t x / ε) ^ 2 * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α =
      (1 - w α β ρ t x / ε) ^ 2 * (3 * ρ * w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) by ring]
  exact (mul_le_mul_of_nonneg_right h1_sub_le (by positivity)).trans_eq (one_mul _)

/-- Spatial derivative of `v(t, ·)` at every `x ∈ ℝ` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, and
`t ≥ 0`. -/
theorem hasDerivAt_subsolV_x {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    HasDerivAt (subsolV α β ρ ε t)
      (if x < xLevel α β ρ ε t then 0
       else 3 * (1 - w α β ρ t x / ε) ^ 2 * deriv (w α β ρ t) x) x := by
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, eps_lt_one hε.2⟩
  rcases lt_trichotomy x (xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h]
    refine (hasDerivAt_const x ε).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx_lt] with y hy; exact subsolV_of_lt hy
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht, div_self hε.1.ne',
      show 3 * (1 - 1) ^ 2 * deriv (w α β ρ t) (xLevel α β ρ ε t) = 0 by ring]
    have hx1_lt := xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht
    have h_io : HasDerivWithinAt (subsolV α β ρ ε t) 0
        (Set.Iio (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      (hasDerivAt_const (xLevel α β ρ ε t) ε).hasDerivWithinAt.congr
        (fun _ hy ↦ subsolV_of_lt hy) (subsolV_xLevel hα hβ hρ hε ht)
    have hgw : HasDerivAt (fun y ↦ gEps ε (w α β ρ t y)) 0 (xLevel α β ρ ε t) := by
      refine ((hasDerivAt_gEps hε.1.ne' _).comp _
        (hasDerivAt_w_x hα hβ hρ ht hx1_lt)).congr_deriv ?_
      rw [w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht, div_self hε.1.ne']; ring
    have h_right : HasDerivWithinAt (subsolV α β ρ ε t) 0
        (Set.Ici (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      hgw.hasDerivWithinAt.congr (fun _ hy ↦ subsolV_of_le hy)
        (by rw [subsolV_xLevel hα hβ hρ hε ht, w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht,
              gEps_self hε.1.ne'])
    refine (h_io.Iic_of_Iio.union h_right).hasDerivAt ?_
    rw [Set.Iic_union_Ici]; exact Filter.univ_mem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le)]
    have hx1_lt := lt_trans (xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht) hx_gt
    have hgw := (hasDerivAt_gEps hε.1.ne' (w α β ρ t x)).comp x
      (hasDerivAt_w_x hα hβ hρ ht hx1_lt)
    have h_ev : subsolV α β ρ ε t =ᶠ[nhds x] fun y ↦ gEps ε (w α β ρ t y) := by
      filter_upwards [lt_mem_nhds hx_gt] with y hy; exact subsolV_of_le hy.le
    refine (hgw.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [deriv_w_x hα hβ hρ ht hx1_lt]

theorem deriv_subsolV_x {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    deriv (subsolV α β ρ ε t) x =
      if x < xLevel α β ρ ε t then 0
      else 3 * (1 - w α β ρ t x / ε) ^ 2 * deriv (w α β ρ t) x :=
  (hasDerivAt_subsolV_x hα hβ hρ hε ht).deriv

/-- Explicit spatial derivative of `v(t, ·)` on `[x_ε(t), ∞)` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`,
and `t ≥ 0`. -/
theorem hasDerivAt_subsolV_x_of_le {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    HasDerivAt (subsolV α β ρ ε t)
      (-3 * (1 - w α β ρ t x / ε) ^ 2 *
        (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
          (1 + x ^ β) ^ α * (β * x ^ (β - 1))) x := by
  have hx1_lt := lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ ⟨hε.1, eps_lt_one hε.2⟩ ht) hx
  refine (hasDerivAt_subsolV_x hα hβ hρ hε ht).congr_deriv ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx), deriv_w_x hα hβ hρ ht hx1_lt]; ring

/-- Lower bound on `∂_x v(t, x)` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, `t ≥ 0`, and `x ≥ x_ε(t)`. -/
theorem deriv_subsolV_x_ge {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    -3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
        (1 + x ^ β) ^ α * (β * x ^ (β - 1)) ≤
      deriv (subsolV α β ρ ε t) x := by
  rw [(hasDerivAt_subsolV_x_of_le hα hβ hρ hε ht hx).deriv]
  have hw_pos := w_pos α β ρ t x
  have hw_le := w_le_eps_of_xLevel_le hα hβ hρ hε ht hx
  have h1_sub_le : (1 - w α β ρ t x / ε) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 - w α β ρ t x / ε := sub_nonneg.mpr ((div_le_one hε.1).mpr hw_le)
    have h1 : 0 ≤ w α β ρ t x / ε := div_nonneg hw_pos.le hε.1.le
    nlinarith
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, eps_lt_one hε.2⟩
  have hx_pos : 0 < x := pos_of_xLevel_le hα hρ hε_ioo ht hx
  have hx1_lt := lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht) hx
  have hLw_pos : 0 < (1 - Real.log (w α β ρ t x)) ^ α :=
    Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hx1_lt)) α
  have hmul := mul_le_mul_of_nonneg_right h1_sub_le
    (show 0 ≤ 3 * (w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ α) *
      (1 + x ^ β) ^ α * (β * x ^ (β - 1)) by positivity)
  linarith

/-- Second spatial derivative of `v(t, ·)` at every `x ∈ ℝ` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, and
`t ≥ 0`. -/
theorem hasDerivAt_deriv_subsolV_x {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    HasDerivAt (deriv (subsolV α β ρ ε t))
      (if x < xLevel α β ρ ε t then 0
       else 3 * (1 - w α β ρ t x / ε) *
         (-(2 / ε) * (deriv (w α β ρ t) x) ^ 2 +
           (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x)) x := by
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, eps_lt_one hε.2⟩
  have h_deriv_eq : ∀ y, deriv (subsolV α β ρ ε t) y =
      if y < xLevel α β ρ ε t then 0
      else 3 * (1 - w α β ρ t y / ε) ^ 2 * deriv (w α β ρ t) y :=
    fun _ ↦ deriv_subsolV_x hα hβ hρ hε ht
  rcases lt_trichotomy x (xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx_lt] with y hy
    have hy' : y < xLevel α β ρ ε t := hy
    rw [h_deriv_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
      w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht, div_self hε.1.ne']
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    have hx1_lt := xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht
    have hv'_at : deriv (subsolV α β ρ ε t) (xLevel α β ρ ε t) = 0 := by
      rw [h_deriv_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht, div_self hε.1.ne']; ring
    have h_io : HasDerivWithinAt (deriv (subsolV α β ρ ε t)) 0
        (Set.Iio (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      (hasDerivAt_const (xLevel α β ρ ε t) 0).hasDerivWithinAt.congr
        (fun y hy ↦ by
          have hy' : y < xLevel α β ρ ε t := hy
          rw [h_deriv_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy' h]) hv'_at
    have hd_g'_eq : HasDerivAt (fun y ↦ 3 * (1 - w α β ρ t y / ε) ^ 2)
        (-(6 / ε) * (1 - w α β ρ t (xLevel α β ρ ε t) / ε) *
          deriv (w α β ρ t) (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      (((hasDerivAt_gEps_deriv hε.1.ne' _).comp (xLevel α β ρ ε t)
        (hasDerivAt_w_x hα hβ hρ ht hx1_lt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ (deriv_gEps hε.1.ne' _).symm)).congr_deriv
        (by rw [deriv_w_x hα hβ hρ ht hx1_lt])
    have hd_prod : HasDerivAt
        (fun y ↦ 3 * (1 - w α β ρ t y / ε) ^ 2 * deriv (w α β ρ t) y) 0
        (xLevel α β ρ ε t) := by
      refine (HasDerivAt.fun_mul hd_g'_eq
        (hasDerivAt_deriv_w_x hα hβ hρ ht hx1_lt)).congr_deriv ?_
      rw [w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht, div_self hε.1.ne']; simp
    have h_right : HasDerivWithinAt (deriv (subsolV α β ρ ε t)) 0
        (Set.Ici (xLevel α β ρ ε t)) (xLevel α β ρ ε t) :=
      hd_prod.hasDerivWithinAt.congr
        (fun y hy ↦ by
          have hy' : xLevel α β ρ ε t ≤ y := hy
          rw [h_deriv_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy')])
        (by rw [hv'_at, w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht, div_self hε.1.ne']; ring)
    refine (h_io.Iic_of_Iio.union h_right).hasDerivAt ?_
    rw [Set.Iic_union_Ici]; exact Filter.univ_mem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le)]
    have hx1_lt := lt_trans (xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht) hx_gt
    have hd_g'_eq : HasDerivAt (fun y ↦ 3 * (1 - w α β ρ t y / ε) ^ 2)
        (-(6 / ε) * (1 - w α β ρ t x / ε) * deriv (w α β ρ t) x) x :=
      (((hasDerivAt_gEps_deriv hε.1.ne' _).comp x
        (hasDerivAt_w_x hα hβ hρ ht hx1_lt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ (deriv_gEps hε.1.ne' _).symm)).congr_deriv
        (by rw [deriv_w_x hα hβ hρ ht hx1_lt])
    have hd_prod := HasDerivAt.fun_mul hd_g'_eq (hasDerivAt_deriv_w_x hα hβ hρ ht hx1_lt)
    have h_ev : deriv (subsolV α β ρ ε t) =ᶠ[nhds x]
        fun y ↦ 3 * (1 - w α β ρ t y / ε) ^ 2 * deriv (w α β ρ t) y := by
      filter_upwards [lt_mem_nhds hx_gt] with y hy
      have hy' : xLevel α β ρ ε t < y := hy
      rw [h_deriv_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy'.le)]
    refine (hd_prod.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [← deriv_deriv_w_x hα hβ hρ ht hx1_lt]; ring

theorem deriv_deriv_subsolV_x {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    deriv (deriv (subsolV α β ρ ε t)) x =
      if x < xLevel α β ρ ε t then 0
      else 3 * (1 - w α β ρ t x / ε) *
        (-(2 / ε) * (deriv (w α β ρ t) x) ^ 2 +
          (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x) :=
  (hasDerivAt_deriv_subsolV_x hα hβ hρ hε ht).deriv

/-- Zero derivatives `∂_t v = ∂_x v = ∂²_x v = 0` for `α, β, ρ > 0`, `ε ∈ (0, e⁻¹)`, `t > 0`, and
`x < x_ε(t)`. -/
theorem derivs_subsolV_of_lt {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 < t) (hx : x < xLevel α β ρ ε t) :
    deriv (fun s ↦ subsolV α β ρ ε s x) t = 0 ∧
      deriv (subsolV α β ρ ε t) x = 0 ∧
      deriv (deriv (subsolV α β ρ ε t)) x = 0 :=
  ⟨by rw [(hasDerivAt_subsolV_t hα hβ hρ hε ht).deriv, ite_eq_left_iff.mpr fun h ↦ absurd hx h],
   by rw [deriv_subsolV_x hα hβ hρ hε ht.le, ite_eq_left_iff.mpr fun h ↦ absurd hx h],
   by rw [deriv_deriv_subsolV_x hα hβ hρ hε ht.le, ite_eq_left_iff.mpr fun h ↦ absurd hx h]⟩

/-- Global `C²` spatial regularity `ContDiff ℝ 2 (subsolV α β ρ ε t)` on `ℝ` for `α, β, ρ > 0`,
`ε ∈ (0, e⁻¹)`, and `t ≥ 0`. -/
theorem contDiff_subsolV_x {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    ContDiff ℝ 2 (subsolV α β ρ ε t) := by
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, eps_lt_one hε.2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_subsolV_x hα hβ hρ hε ht).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_deriv_subsolV_x hα hβ hρ hε ht).differentiableAt, ?_⟩
  have h_eq : deriv (deriv (subsolV α β ρ ε t)) = fun x ↦
      if x ≤ xLevel α β ρ ε t then (0 : ℝ)
      else 3 * (1 - w α β ρ t x / ε) *
        (-(2 / ε) * (deriv (w α β ρ t) x) ^ 2 +
          (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x) := funext fun x ↦ by
    rw [deriv_deriv_subsolV_x hα hβ hρ hε ht]
    rcases lt_trichotomy x (xLevel α β ρ ε t) with hx_lt | rfl | hx_gt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_lt h,
        ite_eq_left_iff.mpr fun h ↦ absurd hx_lt.le h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht, div_self hε.1.ne']; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_gt.le),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx_gt)]
  rw [h_eq]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ fun x hx ↦ ?_
  · set S := Set.Ioi (xLevel α β ρ 1 t)
    have hcw2 : ContDiffOn ℝ 2 (w α β ρ t) S := contDiffOn_w_x_Ioi hα hβ hρ ht 2
    have hcdw1 : ContDiffOn ℝ 1 (deriv (w α β ρ t)) S :=
      hcw2.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hcddw : ContinuousOn (deriv (deriv (w α β ρ t))) S :=
      hcdw1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    have h1 : ContinuousOn (fun x ↦ 1 - w α β ρ t x / ε) S :=
      continuousOn_const.sub (hcw2.continuousOn.div_const ε)
    refine ((continuousOn_const.mul h1).mul
      ((continuousOn_const.mul (hcdw1.continuousOn.pow 2)).add (h1.mul hcddw))).mono ?_
    exact fun x hx ↦ lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht) hx
  · subst hx; rw [w_xLevel hα hβ hρ hε.1 hε_ioo.2.le ht, div_self hε.1.ne']; ring

/-- Lower bound `-(6 / ε) (∂_x w)² ≤ ∂²_x v` for `α, ρ > 0`, `0 < β < 1 / (α + 1)`,
`ε ∈ (0, e⁻¹)`, `t ≥ 0`, and `x ≥ x_ε(t)`. -/
theorem deriv_deriv_subsolV_x_ge {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 (Real.exp (-1)))
    (ht : 0 ≤ t) (hx : xLevel α β ρ ε t ≤ x) :
    -(6 / ε) * (deriv (w α β ρ t) x) ^ 2 ≤ deriv (deriv (subsolV α β ρ ε t)) x := by
  rw [deriv_deriv_subsolV_x hα hβ hρ hε ht, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]
  have hw_pos := w_pos α β ρ t x
  have hw_le := w_le_eps_of_xLevel_le hα hβ hρ hε ht hx
  have h1_nonneg : 0 ≤ 1 - w α β ρ t x / ε := sub_nonneg.mpr ((div_le_one hε.1).mpr hw_le)
  have hx1_lt := lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ ⟨hε.1, eps_lt_one hε.2⟩ ht) hx
  have hddw_nonneg := deriv_deriv_w_x_nonneg hα hβ hβα hρ ht hx1_lt
  have h_drop : 3 * (1 - w α β ρ t x / ε) * (-(2 / ε) * (deriv (w α β ρ t) x) ^ 2) ≤
      3 * (1 - w α β ρ t x / ε) *
        (-(2 / ε) * (deriv (w α β ρ t) x) ^ 2 +
          (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x :=
      mul_nonneg h1_nonneg hddw_nonneg
    linarith
  have h_eq : 3 * (1 - w α β ρ t x / ε) * (-(2 / ε) * (deriv (w α β ρ t) x) ^ 2) -
      (-(6 / ε) * (deriv (w α β ρ t) x) ^ 2) =
        (6 * w α β ρ t x / ε ^ 2) * (deriv (w α β ρ t) x) ^ 2 := by
    have hε_ne : ε ≠ 0 := hε.1.ne'; field_simp; ring
  have h_pos : 0 ≤ (6 * w α β ρ t x / ε ^ 2) * (deriv (w α β ρ t) x) ^ 2 := by positivity
  linarith

/-- Nonnegativity `0 ≤ ∂²_x v(t, x)` on `[x_{ε/3}(t), ∞)` for `α, ρ > 0`, `0 < β < 1 / (α + 1)`,
`ε ∈ (0, e⁻¹)`, and `t ≥ 0`. -/
theorem deriv_deriv_subsolV_nonneg {α β ρ ε t x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 (Real.exp (-1)))
    (ht : 0 ≤ t) (hx : xLevel α β ρ (ε / 3) t ≤ x) :
    0 ≤ deriv (deriv (subsolV α β ρ ε t)) x := by
  have hε_lt1 := eps_lt_one hε.2
  have hε3_ioo : ε / 3 ∈ Set.Ioo 0 1 := ⟨by linarith [hε.1], by linarith⟩
  have hε_ioo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, hε_lt1⟩
  have hxε_lt_xε3 := strictAntiOn_xLevel_level hα hβ hρ ht ⟨hε3_ioo.1, hε3_ioo.2.le⟩
    ⟨hε.1, hε_lt1.le⟩ (by linarith [hε.1])
  have hx_ge_xε : xLevel α β ρ ε t ≤ x := le_of_lt (lt_of_lt_of_le hxε_lt_xε3 hx)
  have hx1_lt := lt_of_lt_of_le (xLevel_one_lt_xLevel hα hβ hρ hε_ioo ht) hx_ge_xε
  have hw_le_ε3 : w α β ρ t x ≤ ε / 3 :=
    ((strictAntiOn_w_x hα hβ hρ hε3_ioo ht).antitoneOn le_rfl hx hx).trans_eq
      (w_xLevel hα hβ hρ hε3_ioo.1 hε3_ioo.2.le ht)
  rw [deriv_deriv_subsolV_x hα hβ hρ hε ht,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx_ge_xε)]
  have hw_pos := w_pos α β ρ t x
  have h1_sub_pos : 0 ≤ 1 - w α β ρ t x / ε := by
    have : w α β ρ t x / ε ≤ 1 := (div_le_one hε.1).mpr (by linarith); linarith
  refine mul_nonneg (by positivity) ?_
  have hddw_ge := sq_grad_le_deriv_deriv_w_x hα hβ hβα hρ ht hx1_lt
  have hLw_pos := lt_trans zero_lt_one (one_lt_one_sub_log_w hα hβ hρ ht hx1_lt)
  have hx_pos : 0 < x := pos_of_xLevel_le hα hρ hε_ioo ht hx_ge_xε
  have h1x_pos : 0 < 1 + x ^ β := by positivity
  set G := w α β ρ t x / (1 - Real.log (w α β ρ t x)) ^ (2 * α) *
    (β * x ^ (β - 1)) ^ 2 * (1 + x ^ β) ^ (2 * α)
  have hG_nonneg : 0 ≤ G := by dsimp only [G]; positivity
  have hdw_sq_G : (deriv (w α β ρ t) x) ^ 2 = w α β ρ t x * G := by
    have hLw_2α : (1 - Real.log (w α β ρ t x)) ^ (2 * α) =
        ((1 - Real.log (w α β ρ t x)) ^ α) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLw_pos.le]; congr 1; ring
    have h1x_2α : (1 + x ^ β) ^ (2 * α) = ((1 + x ^ β) ^ α) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1x_pos.le]; congr 1; ring
    dsimp only [G]; rw [deriv_w_x hα hβ hρ ht hx1_lt, hLw_2α, h1x_2α]; ring
  have h_bracket_ge : (1 - 3 * w α β ρ t x / ε) * G ≤
      -(2 / ε) * (deriv (w α β ρ t) x) ^ 2 +
        (1 - w α β ρ t x / ε) * deriv (deriv (w α β ρ t)) x := by
    have h1 := mul_le_mul_of_nonneg_left hddw_ge h1_sub_pos
    have h_alg : -(2 / ε) * (w α β ρ t x * G) + (1 - w α β ρ t x / ε) * G =
        (1 - 3 * w α β ρ t x / ε) * G := by
      have hε_ne : ε ≠ 0 := hε.1.ne'; field_simp; ring
    rw [hdw_sq_G]; linarith
  have h_coef_nonneg : 0 ≤ 1 - 3 * w α β ρ t x / ε := by
    have : 3 * w α β ρ t x / ε ≤ 1 := (div_le_one hε.1).mpr (by linarith); linarith
  exact le_trans (mul_nonneg h_coef_nonneg hG_nonneg) h_bracket_ge

/-- Tail convexity `ConvexOn ℝ (Set.Ici (xLevel α β ρ (ε / 3) t)) (subsolV α β ρ ε t)` for
`α, ρ > 0`, `0 < β < 1 / (α + 1)`, `ε ∈ (0, e⁻¹)`, and `t ≥ 0`. -/
theorem convexOn_subsolV_x {α β ρ ε t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβα : β < 1 / (α + 1)) (hρ : 0 < ρ) (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))) (ht : 0 ≤ t) :
    ConvexOn ℝ (Set.Ici (xLevel α β ρ (ε / 3) t)) (subsolV α β ρ ε t) := by
  have hc2 := contDiff_subsolV_x hα hβ hρ hε ht
  refine convexOn_of_deriv2_nonneg (convex_Ici _) hc2.continuous.continuousOn ?_ ?_ ?_
  · exact fun _ _ ↦ (hasDerivAt_subsolV_x hα hβ hρ hε ht).differentiableAt.differentiableWithinAt
  · exact fun _ _ ↦
      (hasDerivAt_deriv_subsolV_x hα hβ hρ hε ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro x hx
    simpa [Function.iterate_succ, Function.iterate_zero] using
      deriv_deriv_subsolV_nonneg hα hβ hβα hρ hε ht hx.le

end Papers.arxiv_2412_06505.AlgLower
end
