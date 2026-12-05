module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positivity-Preserving Limiters in 1D and 2D

Formalization under standard Lean axioms of the 1D and 2D positivity-preserving limiters
$P\Pi_h^1$ and $P\Pi_h$ from Section 3.5 (lines 719–787) of Zheng, Tang, Zhang, and Xiong
(`arXiv:2401.15941v1`, 2024-01-29), including the identity fallback on $u_h^1$ when an interior
Gauss node triggers Step 2 while both linear endpoints already satisfy $\ge u_{\mathrm{cold}}$.

## Main declarations

- **1D positivity-preserving limiter**: `ppLimiter1DLinear`, `ppLimiter1DLinear_branches_disjoint`,
  `ppLimiter1DLinear_eq_uCold_at_right_endpoint`, `ppLimiter1DLinear_eq_uCold_at_left_endpoint`,
  `ppLimiter1DLinear_eq_uCold_at_violated_endpoint`, `ppLimiter1DLinear_eq_self_of_endpoints_ge`,
  `ppLimiter1DLinear_ge_uCold`, `ppLimiter1DLinear_intervalIntegral`, `ppLimiter1D`,
  `ppLimiter1D_ge_uCold_on_pts`, `ppLimiter1D_conserves_mean_of_ge`,
  `ppLimiter1D_integral_of_lt`, `ppLimiter1D_cutoff_witness`,
  `ppLimiter1D_interior_fallback_witness`.
- **2D positivity-preserving limiter on $\mathcal{P}^1$**: `p1_extrema_at_corners`,
  `p1_opposite_corners_sum_eq`, `p1_not_both_opposite_corners_lt`, `p1_at_most_two_corners_lt`,
  `p1_two_corners_lt_adjacent`, `ppLimiter2DLinearOneCorner`,
  `ppLimiter2DLinearOneCorner_corners`, `ppLimiter2DLinearOneCorner_ge_uCold`,
  `ppLimiter2DLinearOneCorner_intervalIntegral`, `ppLimiter2DLinearTwoCornersWest`,
  `ppLimiter2DLinearTwoCornersWest_corners`, `ppLimiter2DLinearTwoCornersWest_ge_uCold`,
  `ppLimiter2DLinearTwoCornersWest_intervalIntegral`, `ppLimiter2DLinear`,
  `ppLimiter2DLinear_ge_uCold`, `ppLimiter2DLinear_intervalIntegral`, `ppLimiter2D`,
  `ppLimiter2D_ge_uCold_on_pts`, `ppLimiter2D_conserves_mean_of_ge`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Section 3.5, lines 724–741: 1D $P\Pi_h$ and $P\Pi_h^1$.
  - Section 3.5, lines 764–786: 2D $P\Pi_h$ and $P\Pi_h^1$ on $\mathcal{P}^1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15941

open MeasureTheory Set

section Helpers

private lemma intervalIntegral_linear_centered (x_c h a c : ℝ) (hh : h ≠ 0) :
    (∫ x in (x_c - h / 2)..(x_c + h / 2), (a + c * ((x - x_c) / h))) = h * a := by
  let F : ℝ → ℝ := fun x ↦ a * x + c * ((x - x_c) * (x - x_c)) / (2 * h)
  have hderiv : ∀ x ∈ Set.uIcc (x_c - h / 2) (x_c + h / 2),
      HasDerivAt F (a + c * ((x - x_c) / h)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hlin : HasDerivAt (fun t : ℝ ↦ t - x_c) 1 x := (hasDerivAt_id x).sub_const x_c
    have h2 : HasDerivAt (fun t : ℝ ↦ c * ((t - x_c) * (t - x_c)) / (2 * h))
        (c * ((x - x_c) / h)) x :=
      (((hlin.fun_mul hlin).const_mul c).div_const (2 * h)).congr_deriv <| by
        field_simp [hh]; ring
    exact h1.add h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]; field_simp [hh]; ring

private lemma intervalIntegral_bilinear_centered (x_c y_c hx hy uBar c₁ c₂ : ℝ)
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      (uBar + c₁ * ((x - x_c) / hx) + c₂ * ((y - y_c) / hy))) = hx * hy * uBar := by
  have hinner : ∀ x : ℝ, (∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      (uBar + c₁ * ((x - x_c) / hx) + c₂ * ((y - y_c) / hy))) =
      hy * uBar + (hy * c₁) * ((x - x_c) / hx) := fun x ↦ by
    rw [intervalIntegral_linear_centered y_c hy _ c₂ hhy]; ring
  simp_rw [hinner, intervalIntegral_linear_centered x_c hx (hy * uBar) (hy * c₁) hhx]
  ring

private lemma linear_ge_of_endpoints {a b c x_c h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Icc (x_c - h / 2) (x_c + h / 2))
    (hL : c ≤ a - b / 2) (hR : c ≤ a + b / 2) : c ≤ a + b * ((x - x_c) / h) := by
  let s : ℝ := (x - x_c) / h
  have hs_lo : -1 / 2 ≤ s := by dsimp [s]; rw [le_div_iff₀ hh]; linarith [hx.1]
  have hs_hi : s ≤ 1 / 2 := by dsimp [s]; rw [div_le_iff₀ hh]; linarith [hx.2]
  have hid : a + b * s = (1 / 2 - s) * (a - b / 2) + (1 / 2 + s) * (a + b / 2) := by ring
  rw [show a + b * ((x - x_c) / h) = a + b * s from rfl, hid]; nlinarith

private lemma mem_Icc_reflect {x_c h x : ℝ}
    (hx : x ∈ Set.Icc (x_c - h / 2) (x_c + h / 2)) :
    2 * x_c - x ∈ Set.Icc (x_c - h / 2) (x_c + h / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩

end Helpers

/-! ### 1D Positivity-Preserving Limiter -/

section PositivityPreserving1D

/-- 1D positivity-preserving limiter $P\Pi_h^1$ applied to a local linear polynomial
$u^1(x) = \bar{u} + \alpha (x - x_c)/h$ on $[x_c - h/2, x_c + h/2]$. -/
noncomputable def ppLimiter1DLinear (x_c h uBar α uCold x : ℝ) : ℝ :=
  if uBar + α / 2 < uCold then (1 - 2 * (x - x_c) / h) * uBar + 2 * uCold * ((x - x_c) / h)
  else if uBar - α / 2 < uCold then
    (1 + 2 * (x - x_c) / h) * uBar - 2 * uCold * ((x - x_c) / h)
  else uBar + α * ((x - x_c) / h)

/-- Definitional unfolding of `ppLimiter1DLinear`. -/
theorem ppLimiter1DLinear_def (x_c h uBar α uCold x : ℝ) :
    ppLimiter1DLinear x_c h uBar α uCold x =
      if uBar + α / 2 < uCold then (1 - 2 * (x - x_c) / h) * uBar + 2 * uCold * ((x - x_c) / h)
      else if uBar - α / 2 < uCold then
        (1 + 2 * (x - x_c) / h) * uBar - 2 * uCold * ((x - x_c) / h)
      else uBar + α * ((x - x_c) / h) := by
  rfl

/-- When $u_{\mathrm{cold}} \le \bar{u}$, the right- and left-endpoint violation conditions
cannot both hold simultaneously. -/
theorem ppLimiter1DLinear_branches_disjoint {uBar α uCold : ℝ} (havg : uCold ≤ uBar) :
    ¬ (uBar + α / 2 < uCold ∧ uBar - α / 2 < uCold) := fun ⟨hR, hL⟩ ↦ by linarith

/-- When the right endpoint violates $u_{\mathrm{cold}}$, `ppLimiter1DLinear` attains
$u_{\mathrm{cold}}$ at $x_c + h / 2$. -/
theorem ppLimiter1DLinear_eq_uCold_at_right_endpoint {x_c h uBar α uCold : ℝ} (hh : h ≠ 0)
    (hviol : uBar + α / 2 < uCold) :
    ppLimiter1DLinear x_c h uBar α uCold (x_c + h / 2) = uCold := by
  rw [ppLimiter1DLinear_def]; simp only [hviol, ↓reduceIte]; field_simp [hh]; ring

/-- When $u_{\mathrm{cold}} \le \bar{u}$ and the left endpoint violates $u_{\mathrm{cold}}$,
`ppLimiter1DLinear` attains $u_{\mathrm{cold}}$ at $x_c - h / 2$. -/
theorem ppLimiter1DLinear_eq_uCold_at_left_endpoint {x_c h uBar α uCold : ℝ} (hh : h ≠ 0)
    (havg : uCold ≤ uBar) (hviol : uBar - α / 2 < uCold) :
    ppLimiter1DLinear x_c h uBar α uCold (x_c - h / 2) = uCold := by
  have hnotR : ¬ (uBar + α / 2 < uCold) := fun hR ↦
    ppLimiter1DLinear_branches_disjoint havg ⟨hR, hviol⟩
  rw [ppLimiter1DLinear_def]; simp only [hnotR, hviol, ↓reduceIte]; field_simp [hh]; ring

/-- Combined endpoint-attained identity for `ppLimiter1DLinear` at whichever cell endpoint falls
below $u_{\mathrm{cold}}$ when $u_{\mathrm{cold}} \le \bar{u}$. -/
theorem ppLimiter1DLinear_eq_uCold_at_violated_endpoint {x_c h uBar α uCold : ℝ} (hh : h ≠ 0)
    (havg : uCold ≤ uBar) :
    (uBar + α / 2 < uCold → ppLimiter1DLinear x_c h uBar α uCold (x_c + h / 2) = uCold) ∧
      (uBar - α / 2 < uCold → ppLimiter1DLinear x_c h uBar α uCold (x_c - h / 2) = uCold) :=
  ⟨ppLimiter1DLinear_eq_uCold_at_right_endpoint hh,
    ppLimiter1DLinear_eq_uCold_at_left_endpoint hh havg⟩

/-- When both endpoints of $u_h^1$ already satisfy $\ge u_{\mathrm{cold}}$, `ppLimiter1DLinear`
leaves $u_h^1$ unmodified via the implicit third branch. -/
theorem ppLimiter1DLinear_eq_self_of_endpoints_ge {x_c h uBar α uCold : ℝ}
    (hL : uCold ≤ uBar - α / 2) (hR : uCold ≤ uBar + α / 2) (x : ℝ) :
    ppLimiter1DLinear x_c h uBar α uCold x = uBar + α * ((x - x_c) / h) := by
  rw [ppLimiter1DLinear_def]
  simp only [not_lt.mpr hR, not_lt.mpr hL, ↓reduceIte]

/-- Pointwise lower bound: whenever $h > 0$ and $u_{\mathrm{cold}} \le \bar{u}$,
`ppLimiter1DLinear` is at least $u_{\mathrm{cold}}$ everywhere on $[x_c - h/2, x_c + h/2]$. -/
theorem ppLimiter1DLinear_ge_uCold {x_c h uBar α uCold x : ℝ} (hh : 0 < h)
    (havg : uCold ≤ uBar) (hx : x ∈ Set.Icc (x_c - h / 2) (x_c + h / 2)) :
    uCold ≤ ppLimiter1DLinear x_c h uBar α uCold x := by
  rw [ppLimiter1DLinear_def]
  split_ifs with hR hL
  · rw [show (1 - 2 * (x - x_c) / h) * uBar + 2 * uCold * ((x - x_c) / h) =
        uBar + 2 * (uCold - uBar) * ((x - x_c) / h) by ring]
    exact linear_ge_of_endpoints hh hx (by linarith) (by linarith)
  · rw [show (1 + 2 * (x - x_c) / h) * uBar - 2 * uCold * ((x - x_c) / h) =
        uBar + 2 * (uBar - uCold) * ((x - x_c) / h) by ring]
    exact linear_ge_of_endpoints hh hx (by linarith) (by linarith)
  · exact linear_ge_of_endpoints hh hx (not_lt.mp hL) (not_lt.mp hR)

/-- Exact cell-average conservation for `ppLimiter1DLinear` on $[x_c - h/2, x_c + h/2]$ for
$h > 0$. -/
theorem ppLimiter1DLinear_intervalIntegral {x_c h uBar α uCold : ℝ} (hh : 0 < h) :
    (∫ x in (x_c - h / 2)..(x_c + h / 2), ppLimiter1DLinear x_c h uBar α uCold x) = h * uBar := by
  simp only [ppLimiter1DLinear_def]
  split_ifs
  · simp_rw [show ∀ x : ℝ, (1 - 2 * (x - x_c) / h) * uBar + 2 * uCold * ((x - x_c) / h) =
        uBar + (2 * (uCold - uBar)) * ((x - x_c) / h) by intro x; ring]
    exact intervalIntegral_linear_centered x_c h uBar (2 * (uCold - uBar)) hh.ne'
  · simp_rw [show ∀ x : ℝ, (1 + 2 * (x - x_c) / h) * uBar - 2 * uCold * ((x - x_c) / h) =
        uBar + (2 * (uBar - uCold)) * ((x - x_c) / h) by intro x; ring]
    exact intervalIntegral_linear_centered x_c h uBar (2 * (uBar - uCold)) hh.ne'
  · exact intervalIntegral_linear_centered x_c h uBar α hh.ne'

/-- Full 1D positivity-preserving limiter $P\Pi_h$ on a local function `u` with cell average
`uBar`, linear $L^2$-projection slope `α`, sample points `pts` (endpoints and interior Gaussian
quadrature nodes), and threshold `uCold`. -/
noncomputable def ppLimiter1D (x_c h uBar α uCold : ℝ) (pts : Finset ℝ) (u : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  if uBar < uCold then uCold
  else if ∃ p ∈ pts, u p < uCold then ppLimiter1DLinear x_c h uBar α uCold x else u x

/-- Definitional unfolding of `ppLimiter1D`. -/
theorem ppLimiter1D_def (x_c h uBar α uCold : ℝ) (pts : Finset ℝ) (u : ℝ → ℝ) (x : ℝ) :
    ppLimiter1D x_c h uBar α uCold pts u x =
      if uBar < uCold then uCold
      else if ∃ p ∈ pts, u p < uCold then ppLimiter1DLinear x_c h uBar α uCold x else u x := by
  rfl

/-- At every sample point $x \in \mathrm{pts} \subseteq [x_c - h/2, x_c + h/2]$,
`ppLimiter1D` satisfies the lower bound $\ge u_{\mathrm{cold}}$. -/
theorem ppLimiter1D_ge_uCold_on_pts {x_c h uBar α uCold : ℝ} {pts : Finset ℝ} {u : ℝ → ℝ}
    (hh : 0 < h) (hpts : ∀ p ∈ pts, p ∈ Set.Icc (x_c - h / 2) (x_c + h / 2))
    {x : ℝ} (hx : x ∈ pts) : uCold ≤ ppLimiter1D x_c h uBar α uCold pts u x := by
  classical
  rw [ppLimiter1D_def]; split_ifs with hlt hex
  · exact le_rfl
  · exact ppLimiter1DLinear_ge_uCold hh (not_lt.mp hlt) (hpts x hx)
  · push Not at hex; exact hex x hx

/-- When $u_{\mathrm{cold}} \le \bar{u}$ and $u$ has cell average $\bar{u}$, `ppLimiter1D`
exactly conserves the cell average. -/
theorem ppLimiter1D_conserves_mean_of_ge {x_c h uBar α uCold : ℝ} (pts : Finset ℝ) {u : ℝ → ℝ}
    (hh : 0 < h) (havg : uCold ≤ uBar)
    (hmean : (∫ x in (x_c - h / 2)..(x_c + h / 2), u x) = h * uBar) :
    (∫ x in (x_c - h / 2)..(x_c + h / 2), ppLimiter1D x_c h uBar α uCold pts u x) =
      h * uBar := by
  classical
  simp only [ppLimiter1D_def, not_lt.mpr havg, ↓reduceIte]
  split_ifs <;> [exact ppLimiter1DLinear_intervalIntegral hh; exact hmean]

/-- When $\bar{u} < u_{\mathrm{cold}}$, step 1 of `ppLimiter1D` acts as a constant cut-off at
$u_{\mathrm{cold}}$, strictly raising the cell integral from $h \bar{u}$ to $h u_{\mathrm{cold}}$.
-/
theorem ppLimiter1D_integral_of_lt {x_c h uBar α uCold : ℝ} (pts : Finset ℝ) (u : ℝ → ℝ)
    (hh : 0 < h) (hlt : uBar < uCold) :
    (∫ x in (x_c - h / 2)..(x_c + h / 2), ppLimiter1D x_c h uBar α uCold pts u x) =
        h * uCold ∧
      h * uBar < h * uCold := by
  simp only [ppLimiter1D_def, hlt, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul]
  exact ⟨by ring, mul_lt_mul_of_pos_left hlt hh⟩

/-- Concrete witness showing that when $\bar{u} < u_{\mathrm{cold}}$, the cut-off branch of
`ppLimiter1D` raises the cell average strictly above $\bar{u}$. -/
theorem ppLimiter1D_cutoff_witness :
    (∫ _x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ), (-1 : ℝ)) = 1 * (-1 : ℝ) ∧
      (∫ x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ),
        ppLimiter1D 0 1 (-1) 0 0 {0} (fun _ ↦ (-1 : ℝ)) x) = 0 ∧ (1 * (-1 : ℝ)) < 0 := by
  have hint : (∫ _x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ), (-1 : ℝ)) = 1 * (-1 : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcut := (ppLimiter1D_integral_of_lt (x_c := 0) (h := 1) (uBar := -1) (α := 0)
    (uCold := 0) {0} (fun _ ↦ (-1 : ℝ)) one_pos (by norm_num)).1
  have h2 : (∫ x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ),
      ppLimiter1D 0 1 (-1) 0 0 {0} (fun _ ↦ (-1 : ℝ)) x) = 0 := by
    convert (show (∫ x in ((0 : ℝ) - 1 / 2)..(0 + 1 / 2),
      ppLimiter1D 0 1 (-1) 0 0 {0} (fun _ ↦ (-1 : ℝ)) x) = 0 by simpa using hcut) using 2 <;>
      norm_num
  exact ⟨hint, h2, by norm_num⟩

/-- Witness for the fallback branch of the 1D positivity-preserving limiter: on the quadratic
$u(x) = 12 (x^2 - 1/12) + 1/2$ over $[-1/2, 1/2]$ with $u_{\mathrm{cold}} = 0$, the cell
average is $\bar{u} = 1/2 \ge 0$ and its $L^2$-projected linear polynomial $u_h^1 \equiv 1/2$
has both endpoints $\ge 0$, yet the interior Gauss node $x = 0$ satisfies $u(0) = -1/2 < 0$; step 2
invokes $P\Pi_h^1 u_h^1$ and falls back to keeping $u_h^1 = 1/2$. -/
theorem ppLimiter1D_interior_fallback_witness :
    let u : ℝ → ℝ := fun x ↦ 12 * (x ^ 2 - 1 / 12) + 1 / 2
    (∫ x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ), u x) = 1 * (1 / 2 : ℝ) ∧
      u 0 < 0 ∧
      ¬ ((1 / 2 : ℝ) + 0 / 2 < 0) ∧
      ¬ ((1 / 2 : ℝ) - 0 / 2 < 0) ∧
      ∀ x : ℝ, ppLimiter1D 0 1 (1 / 2) 0 0 {-1 / 2, 0, 1 / 2} u x = 1 / 2 := by
  let u : ℝ → ℝ := fun x ↦ 12 * (x ^ 2 - 1 / 12) + 1 / 2
  have hint : (∫ x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ), u x) = 1 * (1 / 2 : ℝ) := by
    have hd : ∀ x ∈ Set.uIcc ((-1 : ℝ) / 2) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ 4 * (t * (t * t)) - t / 2) (u x) x := fun x _ ↦ by
      have hi := hasDerivAt_id x
      have h1 : HasDerivAt (fun t : ℝ ↦ 4 * (t * (t * t))) (12 * x ^ 2) x :=
        ((((hi.fun_mul (hi.fun_mul hi)).const_mul 4).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp; ring))
      have h2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
        simpa using hi.div_const 2
      exact (h1.sub h2).congr_deriv (by dsimp [u]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by dsimp [u]; fun_prop) _ _)]
    norm_num
  have hu0 : u 0 < 0 := by dsimp [u]; norm_num
  refine ⟨hint, hu0, by norm_num, by norm_num, fun x ↦ ?_⟩
  classical
  have hex : ∃ p ∈ ({-1 / 2, 0, 1 / 2} : Finset ℝ), u p < 0 :=
    ⟨0, by simp, hu0⟩
  rw [ppLimiter1D_def, ite_eq_right (by norm_num), ite_eq_left hex,
    ppLimiter1DLinear_eq_self_of_endpoints_ge (by norm_num) (by norm_num)]
  ring

end PositivityPreserving1D

/-! ### 2D Positivity-Preserving Limiter on $\mathcal{P}^1$ -/

section PositivityPreserving2D

/-- On a 2D cell $[x_c - h_x/2, x_c + h_x/2] \times [y_c - h_y/2, y_c + h_y/2]$, any
$\mathcal{P}^1$ linear polynomial $u^1(x, y) = \bar{u} + \alpha_1 (x - x_c)/h_x +
\alpha_2 (y - y_c)/h_y$ attains its minimum and maximum at the four cell corners. -/
theorem p1_extrema_at_corners {x_c y_c hx hy uBar α₁ α₂ x y : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (hxI : x ∈ Set.Icc (x_c - hx / 2) (x_c + hx / 2))
    (hyI : y ∈ Set.Icc (y_c - hy / 2) (y_c + hy / 2)) :
    min (uBar - α₁ / 2 - α₂ / 2) (min (uBar + α₁ / 2 - α₂ / 2)
        (min (uBar - α₁ / 2 + α₂ / 2) (uBar + α₁ / 2 + α₂ / 2))) ≤
      uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy) ∧
    uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy) ≤
      max (uBar - α₁ / 2 - α₂ / 2) (max (uBar + α₁ / 2 - α₂ / 2)
        (max (uBar - α₁ / 2 + α₂ / 2) (uBar + α₁ / 2 + α₂ / 2))) := by
  let s : ℝ := (x - x_c) / hx; let t : ℝ := (y - y_c) / hy
  let wSW : ℝ := (1 / 2 - s) * (1 / 2 - t); let wSE : ℝ := (1 / 2 + s) * (1 / 2 - t)
  let wNW : ℝ := (1 / 2 - s) * (1 / 2 + t); let wNE : ℝ := (1 / 2 + s) * (1 / 2 + t)
  let uSW : ℝ := uBar - α₁ / 2 - α₂ / 2; let uSE : ℝ := uBar + α₁ / 2 - α₂ / 2
  let uNW : ℝ := uBar - α₁ / 2 + α₂ / 2; let uNE : ℝ := uBar + α₁ / 2 + α₂ / 2
  have hs_lo : -1 / 2 ≤ s := by dsimp [s]; rw [le_div_iff₀ hhx]; linarith [hxI.1]
  have hs_hi : s ≤ 1 / 2 := by dsimp [s]; rw [div_le_iff₀ hhx]; linarith [hxI.2]
  have ht_lo : -1 / 2 ≤ t := by dsimp [t]; rw [le_div_iff₀ hhy]; linarith [hyI.1]
  have ht_hi : t ≤ 1 / 2 := by dsimp [t]; rw [div_le_iff₀ hhy]; linarith [hyI.2]
  have hwSW : 0 ≤ wSW := mul_nonneg (by linarith) (by linarith)
  have hwSE : 0 ≤ wSE := mul_nonneg (by linarith) (by linarith)
  have hwNW : 0 ≤ wNW := mul_nonneg (by linarith) (by linarith)
  have hwNE : 0 ≤ wNE := mul_nonneg (by linarith) (by linarith)
  have hsum : wSW + wSE + wNW + wNE = 1 := by dsimp [wSW, wSE, wNW, wNE]; ring
  have hconv : uBar + α₁ * s + α₂ * t = wSW * uSW + wSE * uSE + wNW * uNW + wNE * uNE := by
    dsimp [wSW, wSE, wNW, wNE, uSW, uSE, uNW, uNE]; ring
  rw [show uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy) =
      uBar + α₁ * s + α₂ * t from rfl, hconv]
  refine ⟨?_, ?_⟩
  · let m := min uSW (min uSE (min uNW uNE))
    have hm1 : m ≤ uSW := min_le_left _ _
    have hm2 : m ≤ uSE := (min_le_right _ _).trans (min_le_left _ _)
    have hm3 : m ≤ uNW := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm4 : m ≤ uNE := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc m = (wSW + wSE + wNW + wNE) * m := by rw [hsum, one_mul]
      _ = wSW * m + wSE * m + wNW * m + wNE * m := by ring
      _ ≤ wSW * uSW + wSE * uSE + wNW * uNW + wNE * uNE := by gcongr
  · let M := max uSW (max uSE (max uNW uNE))
    have hM1 : uSW ≤ M := le_max_left _ _
    have hM2 : uSE ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM3 : uNW ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hM4 : uNE ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    calc wSW * uSW + wSE * uSE + wNW * uNW + wNE * uNE
        ≤ wSW * M + wSE * M + wNW * M + wNE * M := by gcongr
      _ = (wSW + wSE + wNW + wNE) * M := by ring
      _ = M := by rw [hsum, one_mul]

private lemma p1_ge_of_corners_ge {x_c y_c hx hy uBar α₁ α₂ c x y : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hxI : x ∈ Set.Icc (x_c - hx / 2) (x_c + hx / 2))
    (hyI : y ∈ Set.Icc (y_c - hy / 2) (y_c + hy / 2))
    (hSW : c ≤ uBar - α₁ / 2 - α₂ / 2) (hSE : c ≤ uBar + α₁ / 2 - α₂ / 2)
    (hNW : c ≤ uBar - α₁ / 2 + α₂ / 2) (hNE : c ≤ uBar + α₁ / 2 + α₂ / 2) :
    c ≤ uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy) :=
  (le_min hSW (le_min hSE (le_min hNW hNE))).trans (p1_extrema_at_corners hhx hhy hxI hyI).1

/-- Opposite corner sum identities for a $\mathcal{P}^1$ linear function on a rectangle:
$u_{\mathrm{SW}} + u_{\mathrm{NE}} = 2 \bar{u}$ and
$u_{\mathrm{SE}} + u_{\mathrm{NW}} = 2 \bar{u}$. -/
theorem p1_opposite_corners_sum_eq (uBar α₁ α₂ : ℝ) :
    (uBar - α₁ / 2 - α₂ / 2) + (uBar + α₁ / 2 + α₂ / 2) = 2 * uBar ∧
      (uBar + α₁ / 2 - α₂ / 2) + (uBar - α₁ / 2 + α₂ / 2) = 2 * uBar := ⟨by ring, by ring⟩

/-- When $u_{\mathrm{cold}} \le \bar{u}$, opposite corners of a $\mathcal{P}^1$ polynomial cannot
both lie strictly below $u_{\mathrm{cold}}$. -/
theorem p1_not_both_opposite_corners_lt {uBar α₁ α₂ uCold : ℝ} (havg : uCold ≤ uBar) :
    ¬ (uBar - α₁ / 2 - α₂ / 2 < uCold ∧ uBar + α₁ / 2 + α₂ / 2 < uCold) ∧
      ¬ (uBar + α₁ / 2 - α₂ / 2 < uCold ∧ uBar - α₁ / 2 + α₂ / 2 < uCold) := by
  have ⟨h1, h2⟩ := p1_opposite_corners_sum_eq uBar α₁ α₂
  exact ⟨fun ⟨ha, hb⟩ ↦ by linarith, fun ⟨ha, hb⟩ ↦ by linarith⟩

/-- When $u_{\mathrm{cold}} \le \bar{u}$, at most two of the four corners of a $\mathcal{P}^1$
polynomial lie strictly below $u_{\mathrm{cold}}$ (forcing any two violated corners to be
adjacent). -/
theorem p1_at_most_two_corners_lt {uBar α₁ α₂ uCold : ℝ} (havg : uCold ≤ uBar) :
    let uSW := uBar - α₁ / 2 - α₂ / 2; let uSE := uBar + α₁ / 2 - α₂ / 2
    let uNW := uBar - α₁ / 2 + α₂ / 2; let uNE := uBar + α₁ / 2 + α₂ / 2
    ((if uSW < uCold then (1 : ℕ) else 0) + (if uSE < uCold then 1 else 0) +
      (if uNW < uCold then 1 else 0) + (if uNE < uCold then 1 else 0)) ≤ 2 := by
  have ⟨hopp1, hopp2⟩ := p1_not_both_opposite_corners_lt (α₁ := α₁) (α₂ := α₂) havg
  dsimp only; split_ifs with hSW hSE hNW hNE <;> simp_all

/-- When $u_{\mathrm{cold}} \le \bar{u}$, if two distinct corners of a $\mathcal{P}^1$ polynomial
lie strictly below $u_{\mathrm{cold}}$, they must form one of the four adjacent edge pairs. -/
theorem p1_two_corners_lt_adjacent {uBar α₁ α₂ uCold : ℝ} (havg : uCold ≤ uBar) :
    let uSW := uBar - α₁ / 2 - α₂ / 2; let uSE := uBar + α₁ / 2 - α₂ / 2
    let uNW := uBar - α₁ / 2 + α₂ / 2; let uNE := uBar + α₁ / 2 + α₂ / 2
    ((uSW < uCold ∧ uNE < uCold) ∨ (uSE < uCold ∧ uNW < uCold)) = False := by
  have ⟨hopp1, hopp2⟩ := p1_not_both_opposite_corners_lt (α₁ := α₁) (α₂ := α₂) havg
  exact eq_false (fun h ↦ h.elim hopp1 hopp2)

/-- Single-corner modification of the 2D $P\Pi_h^1$ limiter when only the SW corner
$(x_{i-1/2}, y_{j-1/2})$ falls below $u_{\mathrm{cold}}$. -/
noncomputable def ppLimiter2DLinearOneCorner (x_c y_c hx hy uBar α₁ α₂ uCold x y : ℝ) : ℝ :=
  let uSE := uBar + α₁ / 2 - α₂ / 2; let uNW := uBar - α₁ / 2 + α₂ / 2
  uBar + (uBar - uCold + (uSE - uNW) / 2) * ((x - x_c) / hx) +
    (uBar - uCold - (uSE - uNW) / 2) * ((y - y_c) / hy)

/-- Definitional unfolding of `ppLimiter2DLinearOneCorner`. -/
theorem ppLimiter2DLinearOneCorner_def (x_c y_c hx hy uBar α₁ α₂ uCold x y : ℝ) :
    ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold x y =
      uBar + (uBar - uCold + ((uBar + α₁ / 2 - α₂ / 2) - (uBar - α₁ / 2 + α₂ / 2)) / 2) *
          ((x - x_c) / hx) +
        (uBar - uCold - ((uBar + α₁ / 2 - α₂ / 2) - (uBar - α₁ / 2 + α₂ / 2)) / 2) *
          ((y - y_c) / hy) := by
  rfl

/-- Exact corner values of `ppLimiter2DLinearOneCorner`: SW $= u_{\mathrm{cold}}$,
SE $= u_{\mathrm{SE}}$, NW $= u_{\mathrm{NW}}$, and NE $= 2\bar{u} - u_{\mathrm{cold}}$. -/
theorem ppLimiter2DLinearOneCorner_corners {x_c y_c hx hy uBar α₁ α₂ uCold : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold (x_c - hx / 2) (y_c - hy / 2) =
        uCold ∧
      ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold (x_c + hx / 2) (y_c - hy / 2) =
        uBar + α₁ / 2 - α₂ / 2 ∧
      ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold (x_c - hx / 2) (y_c + hy / 2) =
        uBar - α₁ / 2 + α₂ / 2 ∧
      ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold (x_c + hx / 2) (y_c + hy / 2) =
        2 * uBar - uCold := by
  simp only [ppLimiter2DLinearOneCorner_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hhx, hhy] <;> ring

/-- Pointwise lower bound $\ge u_{\mathrm{cold}}$ for `ppLimiter2DLinearOneCorner` on the entire
rectangle $[x_c - h_x/2, x_c + h_x/2] \times [y_c - h_y/2, y_c + h_y/2]$. -/
theorem ppLimiter2DLinearOneCorner_ge_uCold {x_c y_c hx hy uBar α₁ α₂ uCold x y : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (havg : uCold ≤ uBar)
    (hSE : uCold ≤ uBar + α₁ / 2 - α₂ / 2) (hNW : uCold ≤ uBar - α₁ / 2 + α₂ / 2)
    (hxI : x ∈ Set.Icc (x_c - hx / 2) (x_c + hx / 2))
    (hyI : y ∈ Set.Icc (y_c - hy / 2) (y_c + hy / 2)) :
    uCold ≤ ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold x y := by
  rw [ppLimiter2DLinearOneCorner_def]
  exact p1_ge_of_corners_ge hhx hhy hxI hyI (by linarith) (by linarith) (by linarith) (by linarith)

/-- Exact 2D iterated cell-average conservation for `ppLimiter2DLinearOneCorner`. -/
theorem ppLimiter2DLinearOneCorner_intervalIntegral
    {x_c y_c hx hy uBar α₁ α₂ uCold : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold x y) = hx * hy * uBar := by
  simp_rw [ppLimiter2DLinearOneCorner_def]
  exact intervalIntegral_bilinear_centered x_c y_c hx hy uBar _ _ hhx.ne' hhy.ne'

/-- Two-adjacent-corner modification of the 2D $P\Pi_h^1$ limiter when both west corners
$(x_{i-1/2}, y_{j-1/2})$ and $(x_{i-1/2}, y_{j+1/2})$ fall below $u_{\mathrm{cold}}$. -/
noncomputable def ppLimiter2DLinearTwoCornersWest (x_c hx uBar uCold x : ℝ) : ℝ :=
  uBar + 2 * (uBar - uCold) * ((x - x_c) / hx)

/-- Definitional unfolding of `ppLimiter2DLinearTwoCornersWest`. -/
theorem ppLimiter2DLinearTwoCornersWest_def (x_c hx uBar uCold x : ℝ) :
    ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold x =
      uBar + 2 * (uBar - uCold) * ((x - x_c) / hx) := by
  rfl

/-- Exact corner values of `ppLimiter2DLinearTwoCornersWest`:
west endpoints equal $u_{\mathrm{cold}}$ and east endpoints equal $2\bar{u} - u_{\mathrm{cold}}$. -/
theorem ppLimiter2DLinearTwoCornersWest_corners {x_c hx uBar uCold : ℝ} (hhx : hx ≠ 0) :
    ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold (x_c - hx / 2) = uCold ∧
      ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold (x_c + hx / 2) = 2 * uBar - uCold := by
  simp only [ppLimiter2DLinearTwoCornersWest_def]
  refine ⟨?_, ?_⟩ <;> field_simp [hhx] <;> ring

/-- Pointwise lower bound $\ge u_{\mathrm{cold}}$ for `ppLimiter2DLinearTwoCornersWest` on the
entire rectangle. -/
theorem ppLimiter2DLinearTwoCornersWest_ge_uCold {x_c hx uBar uCold x : ℝ}
    (hhx : 0 < hx) (havg : uCold ≤ uBar) (hxI : x ∈ Set.Icc (x_c - hx / 2) (x_c + hx / 2)) :
    uCold ≤ ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold x := by
  rw [ppLimiter2DLinearTwoCornersWest_def]
  exact linear_ge_of_endpoints hhx hxI (by linarith) (by linarith)

/-- Exact 2D iterated cell-average conservation for `ppLimiter2DLinearTwoCornersWest`. -/
theorem ppLimiter2DLinearTwoCornersWest_intervalIntegral
    {x_c y_c hx hy uBar uCold : ℝ} (hhx : 0 < hx) :
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ _y in (y_c - hy / 2)..(y_c + hy / 2),
      ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold x) = hx * hy * uBar := by
  have hinner : ∀ x : ℝ, (∫ _y in (y_c - hy / 2)..(y_c + hy / 2),
      ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold x) =
      (hy * uBar) + (hy * (2 * (uBar - uCold))) * ((x - x_c) / hx) := fun x ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, ppLimiter2DLinearTwoCornersWest_def]; ring
  simp_rw [hinner,
    intervalIntegral_linear_centered x_c hx (hy * uBar) (hy * (2 * (uBar - uCold))) hhx.ne']
  ring

/-- Full symmetric 2D positivity-preserving limiter $P\Pi_h^1$ on $\mathcal{P}^1$ covering all
four two-adjacent-corner cases and all four one-corner cases via coordinate reflections, plus the
unmodified $\mathcal{P}^1$ branch. -/
noncomputable def ppLimiter2DLinear (x_c y_c hx hy uBar α₁ α₂ uCold x y : ℝ) : ℝ :=
  let uSW := uBar - α₁ / 2 - α₂ / 2; let uSE := uBar + α₁ / 2 - α₂ / 2
  let uNW := uBar - α₁ / 2 + α₂ / 2; let uNE := uBar + α₁ / 2 + α₂ / 2
  if uSW < uCold ∧ uNW < uCold then ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold x
  else if uSE < uCold ∧ uNE < uCold then
    ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold (2 * x_c - x)
  else if uSW < uCold ∧ uSE < uCold then ppLimiter2DLinearTwoCornersWest y_c hy uBar uCold y
  else if uNW < uCold ∧ uNE < uCold then
    ppLimiter2DLinearTwoCornersWest y_c hy uBar uCold (2 * y_c - y)
  else if uSW < uCold then ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold x y
  else if uSE < uCold then
    ppLimiter2DLinearOneCorner x_c y_c hx hy uBar (-α₁) α₂ uCold (2 * x_c - x) y
  else if uNW < uCold then
    ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ (-α₂) uCold x (2 * y_c - y)
  else if uNE < uCold then
    ppLimiter2DLinearOneCorner x_c y_c hx hy uBar (-α₁) (-α₂) uCold (2 * x_c - x) (2 * y_c - y)
  else uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy)

/-- Definitional unfolding of `ppLimiter2DLinear`. -/
theorem ppLimiter2DLinear_def (x_c y_c hx hy uBar α₁ α₂ uCold x y : ℝ) :
    ppLimiter2DLinear x_c y_c hx hy uBar α₁ α₂ uCold x y =
      let uSW := uBar - α₁ / 2 - α₂ / 2; let uSE := uBar + α₁ / 2 - α₂ / 2
      let uNW := uBar - α₁ / 2 + α₂ / 2; let uNE := uBar + α₁ / 2 + α₂ / 2
      if uSW < uCold ∧ uNW < uCold then ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold x
      else if uSE < uCold ∧ uNE < uCold then
        ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold (2 * x_c - x)
      else if uSW < uCold ∧ uSE < uCold then ppLimiter2DLinearTwoCornersWest y_c hy uBar uCold y
      else if uNW < uCold ∧ uNE < uCold then
        ppLimiter2DLinearTwoCornersWest y_c hy uBar uCold (2 * y_c - y)
      else if uSW < uCold then ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ α₂ uCold x y
      else if uSE < uCold then
        ppLimiter2DLinearOneCorner x_c y_c hx hy uBar (-α₁) α₂ uCold (2 * x_c - x) y
      else if uNW < uCold then
        ppLimiter2DLinearOneCorner x_c y_c hx hy uBar α₁ (-α₂) uCold x (2 * y_c - y)
      else if uNE < uCold then
        ppLimiter2DLinearOneCorner x_c y_c hx hy uBar (-α₁) (-α₂) uCold (2 * x_c - x) (2 * y_c - y)
      else uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy) := by
  rfl

/-- Pointwise lower bound $\ge u_{\mathrm{cold}}$ for the full symmetric 2D limiter
`ppLimiter2DLinear` on the entire rectangle
$[x_c - h_x/2, x_c + h_x/2] \times [y_c - h_y/2, y_c + h_y/2]$ whenever
$u_{\mathrm{cold}} \le \bar{u}$. -/
theorem ppLimiter2DLinear_ge_uCold {x_c y_c hx hy uBar α₁ α₂ uCold x y : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (havg : uCold ≤ uBar)
    (hxI : x ∈ Set.Icc (x_c - hx / 2) (x_c + hx / 2))
    (hyI : y ∈ Set.Icc (y_c - hy / 2) (y_c + hy / 2)) :
    uCold ≤ ppLimiter2DLinear x_c y_c hx hy uBar α₁ α₂ uCold x y := by
  rw [ppLimiter2DLinear_def]
  dsimp only
  split_ifs with hW hE hS hN hSW hSE hNW hNE
  · exact ppLimiter2DLinearTwoCornersWest_ge_uCold hhx havg hxI
  · exact ppLimiter2DLinearTwoCornersWest_ge_uCold hhx havg (mem_Icc_reflect hxI)
  · exact ppLimiter2DLinearTwoCornersWest_ge_uCold hhy havg hyI
  · exact ppLimiter2DLinearTwoCornersWest_ge_uCold hhy havg (mem_Icc_reflect hyI)
  · exact ppLimiter2DLinearOneCorner_ge_uCold hhx hhy havg
      (by by_contra hc; exact hS ⟨hSW, by linarith⟩)
      (by by_contra hc; exact hW ⟨hSW, by linarith⟩) hxI hyI
  · exact ppLimiter2DLinearOneCorner_ge_uCold hhx hhy havg
      (by by_contra hc; exact hS ⟨by linarith, hSE⟩)
      (by by_contra hc; exact hE ⟨hSE, by linarith⟩) (mem_Icc_reflect hxI) hyI
  · exact ppLimiter2DLinearOneCorner_ge_uCold hhx hhy havg
      (by by_contra hc; exact hN ⟨hNW, by linarith⟩)
      (by by_contra hc; exact hW ⟨by linarith, hNW⟩) hxI (mem_Icc_reflect hyI)
  · exact ppLimiter2DLinearOneCorner_ge_uCold hhx hhy havg
      (by by_contra hc; exact hN ⟨by linarith, hNE⟩)
      (by by_contra hc; exact hE ⟨by linarith, hNE⟩) (mem_Icc_reflect hxI) (mem_Icc_reflect hyI)
  · exact p1_ge_of_corners_ge hhx hhy hxI hyI
      (not_lt.mp hSW) (not_lt.mp hSE) (not_lt.mp hNW) (not_lt.mp hNE)

private lemma ppLimiter2DLinearOneCorner_reflect_integral (x_c y_c hx hy uBar β₁ β₂ uCold : ℝ)
    (rx ry : Bool) (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      ppLimiter2DLinearOneCorner x_c y_c hx hy uBar β₁ β₂ uCold
        (if rx then 2 * x_c - x else x) (if ry then 2 * y_c - y else y)) = hx * hy * uBar := by
  let sx : ℝ := if rx then -1 else 1; let sy : ℝ := if ry then -1 else 1
  simp_rw [show ∀ x y : ℝ, ppLimiter2DLinearOneCorner x_c y_c hx hy uBar β₁ β₂ uCold
      (if rx then 2 * x_c - x else x) (if ry then 2 * y_c - y else y) =
    uBar + (sx * (uBar - uCold +
        (((uBar + β₁ / 2 - β₂ / 2) - (uBar - β₁ / 2 + β₂ / 2)) / 2))) *
      ((x - x_c) / hx) +
      (sy * (uBar - uCold -
        (((uBar + β₁ / 2 - β₂ / 2) - (uBar - β₁ / 2 + β₂ / 2)) / 2))) *
        ((y - y_c) / hy) by
      intro x y
      cases rx <;> cases ry <;> (dsimp [sx, sy]; rw [ppLimiter2DLinearOneCorner_def]; ring)]
  exact intervalIntegral_bilinear_centered x_c y_c hx hy uBar _ _ hhx hhy

/-- Exact 2D iterated cell-average conservation for the full symmetric 2D limiter
`ppLimiter2DLinear`. -/
theorem ppLimiter2DLinear_intervalIntegral {x_c y_c hx hy uBar α₁ α₂ uCold : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      ppLimiter2DLinear x_c y_c hx hy uBar α₁ α₂ uCold x y) = hx * hy * uBar := by
  simp only [ppLimiter2DLinear_def]
  split_ifs
  · exact ppLimiter2DLinearTwoCornersWest_intervalIntegral hhx
  · have hinner : ∀ x : ℝ, (∫ _y in (y_c - hy / 2)..(y_c + hy / 2),
        ppLimiter2DLinearTwoCornersWest x_c hx uBar uCold (2 * x_c - x)) =
        (hy * uBar) + (-2 * hy * (uBar - uCold)) * ((x - x_c) / hx) := fun x ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, ppLimiter2DLinearTwoCornersWest_def]; ring
    simp_rw [hinner,
      intervalIntegral_linear_centered x_c hx (hy * uBar) (-2 * hy * (uBar - uCold)) hhx.ne']
    ring
  · have hinner : (∫ y in (y_c - hy / 2)..(y_c + hy / 2),
        ppLimiter2DLinearTwoCornersWest y_c hy uBar uCold y) = hy * uBar := by
      simp_rw [ppLimiter2DLinearTwoCornersWest_def]
      exact intervalIntegral_linear_centered y_c hy uBar (2 * (uBar - uCold)) hhy.ne'
    simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]; ring
  · have hinner : (∫ y in (y_c - hy / 2)..(y_c + hy / 2),
        ppLimiter2DLinearTwoCornersWest y_c hy uBar uCold (2 * y_c - y)) = hy * uBar := by
      simp_rw [show ∀ y : ℝ, ppLimiter2DLinearTwoCornersWest y_c hy uBar uCold (2 * y_c - y) =
        uBar + (-2 * (uBar - uCold)) * ((y - y_c) / hy) by
          intro y; rw [ppLimiter2DLinearTwoCornersWest_def]; ring]
      exact intervalIntegral_linear_centered y_c hy uBar (-2 * (uBar - uCold)) hhy.ne'
    simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]; ring
  · exact ppLimiter2DLinearOneCorner_intervalIntegral hhx hhy
  · exact ppLimiter2DLinearOneCorner_reflect_integral x_c y_c hx hy uBar (-α₁) α₂ uCold
      true false hhx.ne' hhy.ne'
  · exact ppLimiter2DLinearOneCorner_reflect_integral x_c y_c hx hy uBar α₁ (-α₂) uCold
      false true hhx.ne' hhy.ne'
  · exact ppLimiter2DLinearOneCorner_reflect_integral x_c y_c hx hy uBar (-α₁) (-α₂) uCold
      true true hhx.ne' hhy.ne'
  · exact intervalIntegral_bilinear_centered x_c y_c hx hy uBar α₁ α₂ hhx.ne' hhy.ne'

/-- Full 2D positivity-preserving limiter $P\Pi_h$ on a local function `u` with cell average
`uBar`, linear $L^2$-projection slopes `(α₁, α₂)`, sample points `pts` (cell corners and interior
Gaussian quadrature points), and threshold `uCold`. -/
noncomputable def ppLimiter2D (x_c y_c hx hy uBar α₁ α₂ uCold : ℝ)
    (pts : Finset (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if uBar < uCold then uCold
  else if ∃ p ∈ pts, u p.1 p.2 < uCold then ppLimiter2DLinear x_c y_c hx hy uBar α₁ α₂ uCold x y
  else u x y

/-- Definitional unfolding of `ppLimiter2D`. -/
theorem ppLimiter2D_def (x_c y_c hx hy uBar α₁ α₂ uCold : ℝ)
    (pts : Finset (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    ppLimiter2D x_c y_c hx hy uBar α₁ α₂ uCold pts u x y =
      if uBar < uCold then uCold
      else if ∃ p ∈ pts, u p.1 p.2 < uCold then
        ppLimiter2DLinear x_c y_c hx hy uBar α₁ α₂ uCold x y
      else u x y := by
  rfl

/-- At every sample point $p \in \mathrm{pts} \subseteq I_{ij}$, `ppLimiter2D` satisfies
$\ge u_{\mathrm{cold}}$. -/
theorem ppLimiter2D_ge_uCold_on_pts {x_c y_c hx hy uBar α₁ α₂ uCold : ℝ}
    {pts : Finset (ℝ × ℝ)} {u : ℝ → ℝ → ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (hpts : ∀ p ∈ pts, p.1 ∈ Set.Icc (x_c - hx / 2) (x_c + hx / 2) ∧
      p.2 ∈ Set.Icc (y_c - hy / 2) (y_c + hy / 2))
    {p : ℝ × ℝ} (hp : p ∈ pts) :
    uCold ≤ ppLimiter2D x_c y_c hx hy uBar α₁ α₂ uCold pts u p.1 p.2 := by
  classical
  rw [ppLimiter2D_def]; split_ifs with hlt hex
  · exact le_rfl
  · exact ppLimiter2DLinear_ge_uCold hhx hhy (not_lt.mp hlt) (hpts p hp).1 (hpts p hp).2
  · push Not at hex; exact hex p hp

/-- When $u_{\mathrm{cold}} \le \bar{u}$ and $u$ has 2D cell integral $h_x h_y \bar{u}$,
`ppLimiter2D` exactly conserves the 2D cell average. -/
theorem ppLimiter2D_conserves_mean_of_ge {x_c y_c hx hy uBar α₁ α₂ uCold : ℝ}
    (pts : Finset (ℝ × ℝ)) {u : ℝ → ℝ → ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (havg : uCold ≤ uBar)
    (hmean : (∫ x in (x_c - hx / 2)..(x_c + hx / 2),
      ∫ y in (y_c - hy / 2)..(y_c + hy / 2), u x y) = hx * hy * uBar) :
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      ppLimiter2D x_c y_c hx hy uBar α₁ α₂ uCold pts u x y) = hx * hy * uBar := by
  classical
  simp only [ppLimiter2D_def, not_lt.mpr havg, ↓reduceIte]
  split_ifs <;> [exact ppLimiter2DLinear_intervalIntegral hhx hhy; exact hmean]

end PositivityPreserving2D

end Papers.arxiv_2401_15941
