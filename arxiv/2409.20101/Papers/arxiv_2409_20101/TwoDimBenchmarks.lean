module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Raghurama Rao, K. S. Shrinath, Ankit
   Ruhi, Veeredhi Vasudeva Rao, "A Flexible Velocity Boltzmann Scheme for Convection-Diffusion
   Equations", arXiv:2409.20101, https://arxiv.org/abs/2409.20101. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20101.ShallowWaterAndTwoDim
public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Dimensional Convection, Burgers, and Shallow-Water Benchmarks (Test Cases 10--15)

Formalizes Section 9 Test Cases 10--15 of `arXiv:2409.20101v1` (`TV-KFDS_V1.1.tex`, lines
2080--2234) under standard Lean axioms on canonical `TauCeti.PDE`,
`NumericalAnalysis.FiniteVolume`, `MeasureTheory`, `Real`, and `Fin 3 → ℝ` carriers:

1. **Test Case 10 (2-D linear convection equation)**: `tc10Exact`, characteristic invariance,
   inflow boundary traces, $\phi = \pi/4$ velocity specialization, and steady 2-D LCE PDE
   $a\,\partial_x u + b\,\partial_y u = 0$ away from the contact discontinuity $bx = ay$
   (`tc10Exact_steady_lce_pde`).
2. **Test Cases 11 & 12 (2-D inviscid Burgers normal & oblique shocks)**: `tc11Exact` and
   `tc12Exact` piecewise exact solutions on $[0, 1]^2$, boundary/initial traces, expansion-fan
   edge continuity, steady 2-D Burgers PDE $u\,\partial_x u + \partial_y u = 0$ inside the smooth
   fan and outer constant sectors, and Rankine--Hugoniot/Lax shock geometry
   (`tc11_and_tc12_shock_geometry`, `tc11Exact_properties`, `tc12Exact_properties`).
3. **Test Case 13 (2-D viscous Burgers traveling wave)**: `tc13Exact` and full PDE verification
   $\partial_t u + u\,\partial_x u + u\,\partial_y u = \nu(\partial_{xx} u + \partial_{yy} u)$
   (`tc13Exact_viscous_burgers_2d`).
4. **Test Case 14 (2-D doubly periodic viscous Burgers initial data)**: `tc14IC`, $1$-periodicity,
   amplitude/extrema, Laplacian eigenfunction identity $\Delta u_0 = -8\pi^2 u_0$, and zero spatial
   mean (`tc14IC_properties`, `tc14IC_zero_mean`).
5. **Test Case 15 (2-D circular dam break)**: `tc15CircularDam`, $D_4$ symmetries, $40 \times 40$
   grid geometry, and exact discrete shallow-water conservation via `sum_Icc_swe2DRectStep_area`
   (`tc15CircularDam_properties`, `tc15_swe2D_grid_conservation`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_20101

open Filter Set Matrix NumericalAnalysis.FiniteVolume TauCeti.PDE
open scoped Real Topology

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_of_eventuallyEq_const {f : ℝ → ℝ} {x₀ c : ℝ}
    (hev : ∀ᶠ z in 𝓝 x₀, f z = c) : HasDerivAt f 0 x₀ :=
  (hasDerivAt_const x₀ c).congr_of_eventuallyEq hev

private lemma hasDerivAt_div_one_sub_two {c z₀ : ℝ} (hz : z₀ < (1 / 2 : ℝ)) :
    HasDerivAt (fun z : ℝ ↦ c / (1 - 2 * z)) (2 * c / (1 - 2 * z₀) ^ 2) z₀ := by
  have hne : 1 - 2 * z₀ ≠ 0 := by linarith
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 - 2 * z) (-2) z₀ := by
    simpa using ((hasDerivAt_id z₀).const_mul 2).const_sub 1
  have hinv := (hlin.inv hne).const_mul c
  have hfn : (fun z : ℝ ↦ c / (1 - 2 * z)) = fun z ↦ c * (1 - 2 * z)⁻¹ :=
    funext fun z ↦ div_eq_mul_inv _ _
  rw [hfn]
  exact hinv.congr_deriv (by ring)

private lemma hasDerivAt_tanh_aff (a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.tanh (a * z + b)) (a * (1 - Real.tanh (a * x + b) ^ 2)) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ a * z + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hcomp := (Real.hasDerivAt_tanh (a * x + b)).comp x hlin
  have heq : 1 / Real.cosh (a * x + b) ^ 2 = 1 - Real.tanh (a * x + b) ^ 2 :=
    (Real.one_sub_tanh_sq (a * x + b)).symm
  exact hcomp.congr_deriv (by rw [heq]; ring)

private lemma hasDerivAt_tanh_aff_sq (a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.tanh (a * z + b) ^ 2)
      (2 * Real.tanh (a * x + b) * (a * (1 - Real.tanh (a * x + b) ^ 2))) x := by
  have ht := hasDerivAt_tanh_aff a b x
  have hfn : (fun z ↦ Real.tanh (a * z + b) ^ 2) =
      fun z ↦ Real.tanh (a * z + b) * Real.tanh (a * z + b) := funext fun z ↦ sq _
  rw [hfn]
  exact (ht.mul ht).congr_deriv (by ring)

/-! ### 1. Test Case 10: 2-D Linear Convection Diagonal Discontinuity -/

/-- Test Case 10 exact diagonal-discontinuity steady solution (`TV-KFDS_V1.1.tex`, Eq. (2086)). -/
def tc10Exact (a b x y : ℝ) : ℝ := if b * x - a * y < 0 then 1 else 0

/-- Definitional unfolding of `tc10Exact`. -/
theorem tc10Exact_def (a b x y : ℝ) :
    tc10Exact a b x y = if b * x - a * y < 0 then 1 else 0 := by
  rw [tc10Exact]

/-- Characteristic invariance, inflow boundary traces ($u(0, y) = 1$ for $y > 0$, $u(x, 0) = 0$
for $x > 0$), and $\phi = \pi/4$ specialization ($a = b = \sqrt{2}/2 > 0$) for Test Case 10. -/
theorem tc10Exact_properties {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ x y t : ℝ, tc10Exact a b (x + a * t) (y + b * t) = tc10Exact a b x y) ∧
      (∀ y : ℝ, 0 < y → tc10Exact a b 0 y = 1) ∧
      (∀ x : ℝ, 0 < x → tc10Exact a b x 0 = 0) ∧
      (Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 ∧ Real.sin (Real.pi / 4) = Real.sqrt 2 / 2) := by
  refine ⟨fun x y t ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_,
    ⟨Real.cos_pi_div_four, Real.sin_pi_div_four⟩⟩
  · rw [tc10Exact_def, tc10Exact_def,
      show b * (x + a * t) - a * (y + b * t) = b * x - a * y by ring]
  · rw [tc10Exact_def]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by nlinarith) hnot
  · rw [tc10Exact_def]
    have hnonneg : ¬ (b * x - a * 0 < 0) := by
      have hpos : 0 < b * x := mul_pos hb hx
      linarith
    exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnonneg

/-- Away from the diagonal contact discontinuity $bx = ay$, `tc10Exact a b` is differentiable in
both coordinates and satisfies the steady 2-D linear convection PDE
$a\,\partial_x u + b\,\partial_y u = 0$. -/
theorem tc10Exact_steady_lce_pde (a b x y : ℝ) (hneq : b * x ≠ a * y) :
    DifferentiableAt ℝ (fun ξ ↦ tc10Exact a b ξ y) x ∧
      DifferentiableAt ℝ (fun η ↦ tc10Exact a b x η) y ∧
      a * deriv (fun ξ ↦ tc10Exact a b ξ y) x +
        b * deriv (fun η ↦ tc10Exact a b x η) y = 0 := by
  have hcx : Continuous (fun ξ : ℝ ↦ b * ξ - a * y) := by fun_prop
  have hcy : Continuous (fun η : ℝ ↦ b * x - a * η) := by fun_prop
  have hdx : HasDerivAt (fun ξ ↦ tc10Exact a b ξ y) 0 x := by
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hev : ∀ᶠ ξ in 𝓝 x, tc10Exact a b ξ y = 1 := by
        filter_upwards [hcx.continuousAt.eventually_lt continuousAt_const (sub_neg.mpr hlt)] with
          ξ hξ
        rw [tc10Exact_def]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hξ hnot
      exact hasDerivAt_of_eventuallyEq_const hev
    · have hev : ∀ᶠ ξ in 𝓝 x, tc10Exact a b ξ y = 0 := by
        filter_upwards [continuousAt_const.eventually_lt hcx.continuousAt (sub_pos.mpr hgt)] with
          ξ hξ
        rw [tc10Exact_def]
        exact ite_eq_right_iff.mpr fun hlt' ↦ absurd hlt' (not_lt.mpr hξ.le)
      exact hasDerivAt_of_eventuallyEq_const hev
  have hdy : HasDerivAt (fun η ↦ tc10Exact a b x η) 0 y := by
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hev : ∀ᶠ η in 𝓝 y, tc10Exact a b x η = 1 := by
        filter_upwards [hcy.continuousAt.eventually_lt continuousAt_const (sub_neg.mpr hlt)] with
          η hη
        rw [tc10Exact_def]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hη hnot
      exact hasDerivAt_of_eventuallyEq_const hev
    · have hev : ∀ᶠ η in 𝓝 y, tc10Exact a b x η = 0 := by
        filter_upwards [continuousAt_const.eventually_lt hcy.continuousAt (sub_pos.mpr hgt)] with
          η hη
        rw [tc10Exact_def]
        exact ite_eq_right_iff.mpr fun hlt' ↦ absurd hlt' (not_lt.mpr hη.le)
      exact hasDerivAt_of_eventuallyEq_const hev
  refine ⟨hdx.differentiableAt, hdy.differentiableAt, ?_⟩
  rw [hdx.deriv, hdy.deriv]; ring

/-! ### 2. Test Cases 11 & 12: 2-D Inviscid Burgers Normal and Oblique Shocks -/

/-- Test Cases 11 & 12 2D Burgers shock geometry (`TV-KFDS_V1.1.tex`, lines 2106--2158):
- TC11 ($u_L = 1, u_R = -1$, linear transition $1 - 2x$ at $y = 0$): boundary consistency at
  $x = 0, 1$, focusing of characteristics $x = x_0 + (1 - 2x_0)y$ at $(1/2, 1/2)$, and normal
  shock speed $(1 + (-1))/2 = 0$ from $(0.5, 0.5)$ to $(0.5, 1.0)$.
- TC12 ($u_L = 1.5, u_R = -0.5$, linear transition $1.5 - 2x$ at $y = 0$): boundary consistency
  at $x = 0, 1$, focusing at $(0.75, 0.5)$, and oblique shock speed $(1.5 + (-0.5))/2 = 0.5$ whose
  line $x = 0.5 + 0.5 y$ passes through $(0.75, 0.5)$ and $(1.0, 1.0)$. -/
theorem tc11_and_tc12_shock_geometry (x₀ : ℝ) :
    ((1 - 2 * (0 : ℝ) = 1 ∧ 1 - 2 * (1 : ℝ) = -1) ∧
      x₀ + (1 - 2 * x₀) * (1 / 2 : ℝ) = 1 / 2 ∧
      rankineHugoniotSpeed burgersFlux 1 (-1) = 0) ∧
    (((1.5 : ℝ) - 2 * 0 = 1.5 ∧ (1.5 : ℝ) - 2 * 1 = -0.5) ∧
      x₀ + (1.5 - 2 * x₀) * (1 / 2 : ℝ) = 0.75 ∧
      rankineHugoniotSpeed burgersFlux 1.5 (-0.5) = 0.5 ∧
      (0.5 : ℝ) + 0.5 * 0.5 = 0.75 ∧ (0.5 : ℝ) + 0.5 * 1.0 = 1.0) := by
  refine ⟨⟨by norm_num, by ring,
      by rw [rankineHugoniotSpeed_burgersFlux (by norm_num)]; norm_num⟩,
    ⟨by norm_num, by ring,
      by rw [rankineHugoniotSpeed_burgersFlux (by norm_num)]; norm_num,
      by norm_num, by norm_num⟩⟩

/-- Test Case 11 exact 2-D steady Burgers solution on $[0, 1]^2$ (`TV-KFDS_V1.1.tex`, lines
2106--2131): smooth linear compression fan $(1 - 2x)/(1 - 2y)$ for $y < 1/2$ transitioning to a
stationary normal shock along $x = 1/2$ for $y \ge 1/2$. -/
def tc11Exact (x y : ℝ) : ℝ :=
  if y < (1 / 2 : ℝ) then
    if x < y then 1 else if x ≤ 1 - y then (1 - 2 * x) / (1 - 2 * y) else -1
  else
    if x < (1 / 2 : ℝ) then 1 else -1

/-- Definitional unfolding of `tc11Exact`. -/
theorem tc11Exact_def (x y : ℝ) :
    tc11Exact x y =
      if y < (1 / 2 : ℝ) then
        if x < y then 1 else if x ≤ 1 - y then (1 - 2 * x) / (1 - 2 * y) else -1
      else
        if x < (1 / 2 : ℝ) then 1 else -1 := by
  rw [tc11Exact]

/-- Boundary/initial traces, fan-edge continuity at $x = y$ and $x = 1 - y$, and exact steady
2-D Burgers PDE $u\,\partial_x u + \partial_y u = 0$ inside the smooth fan and outer constant
sectors for Test Case 11 `tc11Exact`. -/
theorem tc11Exact_properties :
    (∀ x ∈ Icc (0 : ℝ) 1, tc11Exact x 0 = 1 - 2 * x) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, tc11Exact 0 y = 1) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, tc11Exact 1 y = -1) ∧
      (∀ y < (1 / 2 : ℝ),
        (1 - 2 * y) / (1 - 2 * y) = 1 ∧ (1 - 2 * (1 - y)) / (1 - 2 * y) = -1) ∧
      (∀ x y : ℝ, y < (1 / 2 : ℝ) → y < x → x < 1 - y →
        DifferentiableAt ℝ (fun ξ ↦ tc11Exact ξ y) x ∧
          DifferentiableAt ℝ (fun η ↦ tc11Exact x η) y ∧
          tc11Exact x y * deriv (fun ξ ↦ tc11Exact ξ y) x +
            deriv (fun η ↦ tc11Exact x η) y = 0) ∧
      (∀ x y : ℝ,
        (y < (1 / 2 : ℝ) ∧ (x < y ∨ 1 - y < x)) ∨ ((1 / 2 : ℝ) < y ∧ x ≠ 1 / 2) →
          DifferentiableAt ℝ (fun ξ ↦ tc11Exact ξ y) x ∧
            DifferentiableAt ℝ (fun η ↦ tc11Exact x η) y ∧
            tc11Exact x y * deriv (fun ξ ↦ tc11Exact ξ y) x +
              deriv (fun η ↦ tc11Exact x η) y = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [tc11Exact_def]
    split_ifs <;> linarith [hx.1, hx.2]
  · intro y hy
    rw [tc11Exact_def]
    split_ifs <;> linarith [hy.1, hy.2]
  · intro y hy
    rw [tc11Exact_def]
    split_ifs <;> linarith [hy.1, hy.2]
  · intro y hy
    have hne : 1 - 2 * y ≠ 0 := by linarith
    exact ⟨div_self hne, by field_simp; ring⟩
  · intro x y hy hyx hx1y
    have hne : 1 - 2 * y ≠ 0 := by linarith
    have hu : tc11Exact x y = (1 - 2 * x) / (1 - 2 * y) := by
      rw [tc11Exact_def]
      split_ifs <;> linarith
    have hdx_ev : ∀ᶠ ξ in 𝓝 x, tc11Exact ξ y = (1 - 2 * ξ) / (1 - 2 * y) := by
      filter_upwards [Ioi_mem_nhds hyx, Iio_mem_nhds hx1y] with ξ h1 h2
      rw [tc11Exact_def]
      simp only [mem_Iio, mem_Ioi] at h1 h2
      split_ifs <;> linarith
    have hdy_ev : ∀ᶠ η in 𝓝 y, tc11Exact x η = (1 - 2 * x) / (1 - 2 * η) := by
      filter_upwards [Iio_mem_nhds hy, Iio_mem_nhds hyx,
        Iio_mem_nhds (by linarith : y < 1 - x)] with η h1 h2 h3
      rw [tc11Exact_def]
      simp only [mem_Iio] at h1 h2 h3
      split_ifs <;> linarith
    have hdx : HasDerivAt (fun ξ ↦ tc11Exact ξ y) (-2 / (1 - 2 * y)) x := by
      have hd : HasDerivAt (fun ξ : ℝ ↦ (1 - 2 * ξ) / (1 - 2 * y)) (-2 / (1 - 2 * y)) x := by
        simpa using (((hasDerivAt_id x).const_mul 2).const_sub 1).div_const (1 - 2 * y)
      exact hd.congr_of_eventuallyEq hdx_ev
    have hdy : HasDerivAt (fun η ↦ tc11Exact x η) (2 * (1 - 2 * x) / (1 - 2 * y) ^ 2) y :=
      (hasDerivAt_div_one_sub_two hy).congr_of_eventuallyEq hdy_ev
    refine ⟨hdx.differentiableAt, hdy.differentiableAt, ?_⟩
    rw [hu, hdx.deriv, hdy.deriv]
    field_simp
    ring
  · intro x y hcase
    have hconst : ∃ c : ℝ,
        (∀ᶠ ξ in 𝓝 x, tc11Exact ξ y = c) ∧ (∀ᶠ η in 𝓝 y, tc11Exact x η = c) := by
      rcases hcase with ⟨hy, hlt | hgt⟩ | ⟨hy, hne⟩
      · refine ⟨1, ?_, ?_⟩
        · filter_upwards [Iio_mem_nhds hlt] with ξ hξ
          rw [tc11Exact_def]
          have hξ' : ξ < y := hξ
          split_ifs; linarith
        · filter_upwards [Iio_mem_nhds hy, Ioi_mem_nhds hlt] with η h1 h2
          rw [tc11Exact_def]
          simp only [mem_Iio, mem_Ioi] at h1 h2
          split_ifs <;> linarith
      · refine ⟨-1, ?_, ?_⟩
        · filter_upwards [Ioi_mem_nhds hgt] with ξ hξ
          rw [tc11Exact_def]
          have hξ' : 1 - y < ξ := hξ
          split_ifs <;> linarith
        · filter_upwards [Iio_mem_nhds hy, Ioi_mem_nhds (by linarith : 1 - x < y)] with η h1 h2
          rw [tc11Exact_def]
          simp only [mem_Iio, mem_Ioi] at h1 h2
          split_ifs <;> linarith
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨1, ?_, ?_⟩
          · filter_upwards [Iio_mem_nhds hlt] with ξ hξ
            rw [tc11Exact_def]
            have hξ' : ξ < 1 / 2 := hξ
            split_ifs <;> linarith
          · filter_upwards [Ioi_mem_nhds hy] with η hη
            rw [tc11Exact_def]
            have hη' : 1 / 2 < η := hη
            split_ifs <;> linarith
        · refine ⟨-1, ?_, ?_⟩
          · filter_upwards [Ioi_mem_nhds hgt] with ξ hξ
            rw [tc11Exact_def]
            have hξ' : 1 / 2 < ξ := hξ
            split_ifs <;> linarith
          · filter_upwards [Ioi_mem_nhds hy] with η hη
            rw [tc11Exact_def]
            have hη' : 1 / 2 < η := hη
            split_ifs <;> linarith
    rcases hconst with ⟨c, hx_ev, hy_ev⟩
    have hdx := hasDerivAt_of_eventuallyEq_const hx_ev
    have hdy := hasDerivAt_of_eventuallyEq_const hy_ev
    refine ⟨hdx.differentiableAt, hdy.differentiableAt, ?_⟩
    rw [hdx.deriv, hdy.deriv]; ring

/-- Test Case 12 exact 2-D steady Burgers solution on $[0, 1]^2$ (`TV-KFDS_V1.1.tex`, lines
2132--2158): smooth linear compression fan $((3/2) - 2x)/(1 - 2y)$ for $y < 1/2$ coalescing at
$(3/4, 1/2)$ into an oblique Lax shock along $x = 1/2 + (1/2)y$ for $y \ge 1/2$. -/
def tc12Exact (x y : ℝ) : ℝ :=
  if y < (1 / 2 : ℝ) then
    if x < (3 / 2 : ℝ) * y then 3 / 2
    else if x ≤ 1 - (1 / 2 : ℝ) * y then ((3 / 2 : ℝ) - 2 * x) / (1 - 2 * y)
    else -(1 / 2)
  else
    if x < (1 / 2 : ℝ) + (1 / 2 : ℝ) * y then 3 / 2 else -(1 / 2)

/-- Definitional unfolding of `tc12Exact`. -/
theorem tc12Exact_def (x y : ℝ) :
    tc12Exact x y =
      if y < (1 / 2 : ℝ) then
        if x < (3 / 2 : ℝ) * y then 3 / 2
        else if x ≤ 1 - (1 / 2 : ℝ) * y then ((3 / 2 : ℝ) - 2 * x) / (1 - 2 * y)
        else -(1 / 2)
      else
        if x < (1 / 2 : ℝ) + (1 / 2 : ℝ) * y then 3 / 2 else -(1 / 2) := by
  rw [tc12Exact]

/-- Boundary/initial traces, fan-edge continuity at $x = \frac{3}{2}y$ and $x = 1 - \frac{1}{2}y$,
steady 2-D Burgers PDE $u\,\partial_x u + \partial_y u = 0$ inside the smooth fan and outer constant
sectors, and the oblique strict Lax shock of speed $1/2$ for Test Case 12 `tc12Exact`. -/
theorem tc12Exact_properties :
    (∀ x ∈ Icc (0 : ℝ) 1, tc12Exact x 0 = 3 / 2 - 2 * x) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, tc12Exact 0 y = 3 / 2) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, tc12Exact 1 y = -(1 / 2)) ∧
      (∀ y < (1 / 2 : ℝ),
        ((3 / 2 : ℝ) - 2 * ((3 / 2 : ℝ) * y)) / (1 - 2 * y) = 3 / 2 ∧
          ((3 / 2 : ℝ) - 2 * (1 - (1 / 2 : ℝ) * y)) / (1 - 2 * y) = -(1 / 2)) ∧
      (∀ x y : ℝ, y < (1 / 2 : ℝ) → (3 / 2 : ℝ) * y < x → x < 1 - (1 / 2 : ℝ) * y →
        DifferentiableAt ℝ (fun ξ ↦ tc12Exact ξ y) x ∧
          DifferentiableAt ℝ (fun η ↦ tc12Exact x η) y ∧
          tc12Exact x y * deriv (fun ξ ↦ tc12Exact ξ y) x +
            deriv (fun η ↦ tc12Exact x η) y = 0) ∧
      (∀ x y : ℝ,
        (y < (1 / 2 : ℝ) ∧ (x < (3 / 2 : ℝ) * y ∨ 1 - (1 / 2 : ℝ) * y < x)) ∨
          ((1 / 2 : ℝ) < y ∧ x ≠ 1 / 2 + (1 / 2 : ℝ) * y) →
          DifferentiableAt ℝ (fun ξ ↦ tc12Exact ξ y) x ∧
            DifferentiableAt ℝ (fun η ↦ tc12Exact x η) y ∧
            tc12Exact x y * deriv (fun ξ ↦ tc12Exact ξ y) x +
              deriv (fun η ↦ tc12Exact x η) y = 0) ∧
      (IsStrictLaxShock burgersFlux (3 / 2) (-(1 / 2)) ∧
        rankineHugoniotSpeed burgersFlux (3 / 2) (-(1 / 2)) = 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [tc12Exact_def]
    split_ifs <;> linarith [hx.1, hx.2]
  · intro y hy
    rw [tc12Exact_def]
    split_ifs <;> linarith [hy.1, hy.2]
  · intro y hy
    rw [tc12Exact_def]
    split_ifs <;> linarith [hy.1, hy.2]
  · intro y hy
    have hne : 1 - 2 * y ≠ 0 := by linarith
    exact ⟨by rw [div_eq_iff hne]; ring, by rw [div_eq_iff hne]; ring⟩
  · intro x y hy hyx hx1y
    have hne : 1 - 2 * y ≠ 0 := by linarith
    have hu : tc12Exact x y = ((3 / 2 : ℝ) - 2 * x) / (1 - 2 * y) := by
      rw [tc12Exact_def]; split_ifs <;> linarith
    have hdx_ev : ∀ᶠ ξ in 𝓝 x, tc12Exact ξ y = ((3 / 2 : ℝ) - 2 * ξ) / (1 - 2 * y) := by
      filter_upwards [Ioi_mem_nhds hyx, Iio_mem_nhds hx1y] with ξ h1 h2
      rw [tc12Exact_def]; simp only [mem_Iio, mem_Ioi] at h1 h2
      split_ifs <;> linarith
    have hdy_ev : ∀ᶠ η in 𝓝 y, tc12Exact x η = ((3 / 2 : ℝ) - 2 * x) / (1 - 2 * η) := by
      filter_upwards [Iio_mem_nhds hy, Iio_mem_nhds (by linarith : y < 2 / 3 * x),
        Iio_mem_nhds (by linarith : y < 2 * (1 - x))] with η h1 h2 h3
      rw [tc12Exact_def]; simp only [mem_Iio] at h1 h2 h3
      split_ifs <;> linarith
    have hdx : HasDerivAt (fun ξ ↦ tc12Exact ξ y) (-2 / (1 - 2 * y)) x := by
      have hd : HasDerivAt (fun ξ : ℝ ↦ ((3 / 2 : ℝ) - 2 * ξ) / (1 - 2 * y))
          (-2 / (1 - 2 * y)) x := by
        simpa using (((hasDerivAt_id x).const_mul 2).const_sub (3 / 2 : ℝ)).div_const (1 - 2 * y)
      exact hd.congr_of_eventuallyEq hdx_ev
    have hdy : HasDerivAt (fun η ↦ tc12Exact x η)
        (2 * ((3 / 2 : ℝ) - 2 * x) / (1 - 2 * y) ^ 2) y :=
      (hasDerivAt_div_one_sub_two hy).congr_of_eventuallyEq hdy_ev
    refine ⟨hdx.differentiableAt, hdy.differentiableAt, ?_⟩
    rw [hu, hdx.deriv, hdy.deriv]
    field_simp
    ring
  · intro x y hcase
    have hconst : ∃ c : ℝ,
        (∀ᶠ ξ in 𝓝 x, tc12Exact ξ y = c) ∧ (∀ᶠ η in 𝓝 y, tc12Exact x η = c) := by
      rcases hcase with ⟨hy, hlt | hgt⟩ | ⟨hy, hne⟩
      · refine ⟨3 / 2, ?_, ?_⟩
        · filter_upwards [Iio_mem_nhds hlt] with ξ hξ
          rw [tc12Exact_def]; have hξ' : ξ < 3 / 2 * y := hξ
          split_ifs; linarith
        · filter_upwards [Iio_mem_nhds hy, Ioi_mem_nhds (by linarith : 2 / 3 * x < y)] with
            η h1 h2
          rw [tc12Exact_def]; simp only [mem_Iio, mem_Ioi] at h1 h2
          split_ifs <;> linarith
      · refine ⟨-(1 / 2), ?_, ?_⟩
        · filter_upwards [Ioi_mem_nhds hgt] with ξ hξ
          rw [tc12Exact_def]; have hξ' : 1 - 1 / 2 * y < ξ := hξ
          split_ifs <;> linarith
        · filter_upwards [Iio_mem_nhds hy, Ioi_mem_nhds (by linarith : 2 * (1 - x) < y)] with
            η h1 h2
          rw [tc12Exact_def]; simp only [mem_Iio, mem_Ioi] at h1 h2
          split_ifs <;> linarith
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨3 / 2, ?_, ?_⟩
          · filter_upwards [Iio_mem_nhds hlt] with ξ hξ
            rw [tc12Exact_def]; have hξ' : ξ < 1 / 2 + 1 / 2 * y := hξ
            split_ifs <;> linarith
          · filter_upwards [Ioi_mem_nhds hy, Ioi_mem_nhds (by linarith : 2 * x - 1 < y)] with
              η h1 h2
            rw [tc12Exact_def]; simp only [mem_Ioi] at h1 h2
            split_ifs <;> linarith
        · refine ⟨-(1 / 2), ?_, ?_⟩
          · filter_upwards [Ioi_mem_nhds hgt] with ξ hξ
            rw [tc12Exact_def]; have hξ' : 1 / 2 + 1 / 2 * y < ξ := hξ
            split_ifs <;> linarith
          · filter_upwards [Ioi_mem_nhds hy, Iio_mem_nhds (by linarith : y < 2 * x - 1)] with
              η h1 h2
            rw [tc12Exact_def]; simp only [mem_Iio, mem_Ioi] at h1 h2
            split_ifs <;> linarith
    rcases hconst with ⟨c, hx_ev, hy_ev⟩
    have hdx := hasDerivAt_of_eventuallyEq_const hx_ev
    have hdy := hasDerivAt_of_eventuallyEq_const hy_ev
    refine ⟨hdx.differentiableAt, hdy.differentiableAt, ?_⟩
    rw [hdx.deriv, hdy.deriv]; ring
  · refine ⟨isStrictLaxShock_burgersFlux_iff.mpr (by norm_num), ?_⟩
    rw [rankineHugoniotSpeed_burgersFlux (by norm_num)]
    norm_num

/-! ### 3. Test Case 13: 2-D Viscous Burgers Traveling Wave -/

/-- Test Case 13 exact 2D viscous Burgers solution (`TV-KFDS_V1.1.tex`, Eq. (2163)):
$u(x, y, t) = 0.5 - \tanh((x + y - t)/(2\nu))$. -/
def tc13Exact (ν x y t : ℝ) : ℝ :=
  0.5 - Real.tanh ((x + y - t) / (2 * ν))

/-- Definitional unfolding of `tc13Exact`. -/
theorem tc13Exact_def (ν x y t : ℝ) :
    tc13Exact ν x y t = 0.5 - Real.tanh ((x + y - t) / (2 * ν)) := by
  rw [tc13Exact]

/-- Exact 2D viscous Burgers PDE theorem for Test Case 13: for all $\nu > 0$ and all
$(x, y, t) \in \mathbb{R}^3$, `tc13Exact ν` is differentiable to all orders in each variable and
satisfies
$$\partial_t u + u\,\partial_x u + u\,\partial_y u = \nu(\partial_{xx} u + \partial_{yy} u).$$ -/
theorem tc13Exact_viscous_burgers_2d {ν : ℝ} (hν : 0 < ν) (x y t : ℝ) :
    let u := tc13Exact ν
    DifferentiableAt ℝ (fun s ↦ u x y s) t ∧
      DifferentiableAt ℝ (fun ξ ↦ u ξ y t) x ∧
      DifferentiableAt ℝ (deriv (fun ξ ↦ u ξ y t)) x ∧
      DifferentiableAt ℝ (fun η ↦ u x η t) y ∧
      DifferentiableAt ℝ (deriv (fun η ↦ u x η t)) y ∧
      deriv (fun s ↦ u x y s) t +
          u x y t * deriv (fun ξ ↦ u ξ y t) x +
          u x y t * deriv (fun η ↦ u x η t) y =
        ν * (deriv (deriv (fun ξ ↦ u ξ y t)) x + deriv (deriv (fun η ↦ u x η t)) y) := by
  intro u
  let a : ℝ := 1 / (2 * ν)
  let θ : ℝ := (x + y - t) / (2 * ν)
  have hfn_t : (fun s ↦ u x y s) = fun s ↦ 0.5 - Real.tanh (-a * s + (x + y) / (2 * ν)) := by
    funext s
    change tc13Exact ν x y s = _
    rw [tc13Exact_def]; dsimp only [a]; ring_nf
  have hfn_x : (fun ξ ↦ u ξ y t) = fun ξ ↦ 0.5 - Real.tanh (a * ξ + (y - t) / (2 * ν)) := by
    funext ξ
    change tc13Exact ν ξ y t = _
    rw [tc13Exact_def]; dsimp only [a]; ring_nf
  have hfn_y : (fun η ↦ u x η t) = fun η ↦ 0.5 - Real.tanh (a * η + (x - t) / (2 * ν)) := by
    funext η
    change tc13Exact ν x η t = _
    rw [tc13Exact_def]; dsimp only [a]; ring_nf
  have h_tanh_lin : ∀ c₀ b₀ z₀ : ℝ,
      HasDerivAt (fun z ↦ (0.5 : ℝ) - Real.tanh (c₀ * z + b₀))
        (-c₀ * (1 - Real.tanh (c₀ * z₀ + b₀) ^ 2)) z₀ :=
    fun c₀ b₀ z₀ ↦ ((hasDerivAt_tanh_aff c₀ b₀ z₀).const_sub (0.5 : ℝ)).congr_deriv (by ring)
  have h_sech_lin : ∀ b₀ z₀ : ℝ,
      HasDerivAt (fun z ↦ -a * (1 - Real.tanh (a * z + b₀) ^ 2))
        (2 * a ^ 2 * Real.tanh (a * z₀ + b₀) * (1 - Real.tanh (a * z₀ + b₀) ^ 2)) z₀ :=
    fun b₀ z₀ ↦
      (((hasDerivAt_tanh_aff_sq a b₀ z₀).const_sub 1).const_mul (-a)).congr_deriv (by ring)
  have hd_t : HasDerivAt (fun s ↦ u x y s) (a * (1 - Real.tanh θ ^ 2)) t := by
    rw [hfn_t]
    have hθ : -a * t + (x + y) / (2 * ν) = θ := by dsimp only [a, θ]; ring
    exact (h_tanh_lin (-a) ((x + y) / (2 * ν)) t).congr_deriv (by rw [neg_neg, hθ])
  have hd_x : ∀ ξ, HasDerivAt (fun z ↦ u z y t)
      (-a * (1 - Real.tanh (a * ξ + (y - t) / (2 * ν)) ^ 2)) ξ := by
    intro ξ; rw [hfn_x]; exact h_tanh_lin a ((y - t) / (2 * ν)) ξ
  have hd_xx : HasDerivAt (deriv (fun ξ ↦ u ξ y t))
      (2 * a ^ 2 * Real.tanh θ * (1 - Real.tanh θ ^ 2)) x := by
    have hfun : deriv (fun ξ ↦ u ξ y t) =
        fun ξ ↦ -a * (1 - Real.tanh (a * ξ + (y - t) / (2 * ν)) ^ 2) :=
      funext fun ξ ↦ (hd_x ξ).deriv
    rw [hfun]
    have hθ : a * x + (y - t) / (2 * ν) = θ := by dsimp only [a, θ]; ring
    exact (h_sech_lin ((y - t) / (2 * ν)) x).congr_deriv (by rw [hθ])
  have hd_y : ∀ η, HasDerivAt (fun z ↦ u x z t)
      (-a * (1 - Real.tanh (a * η + (x - t) / (2 * ν)) ^ 2)) η := by
    intro η; rw [hfn_y]; exact h_tanh_lin a ((x - t) / (2 * ν)) η
  have hd_yy : HasDerivAt (deriv (fun η ↦ u x η t))
      (2 * a ^ 2 * Real.tanh θ * (1 - Real.tanh θ ^ 2)) y := by
    have hfun : deriv (fun η ↦ u x η t) =
        fun η ↦ -a * (1 - Real.tanh (a * η + (x - t) / (2 * ν)) ^ 2) :=
      funext fun η ↦ (hd_y η).deriv
    rw [hfun]
    have hθ : a * y + (x - t) / (2 * ν) = θ := by dsimp only [a, θ]; ring
    exact (h_sech_lin ((x - t) / (2 * ν)) y).congr_deriv (by rw [hθ])
  refine ⟨hd_t.differentiableAt, (hd_x x).differentiableAt, hd_xx.differentiableAt,
    (hd_y y).differentiableAt, hd_yy.differentiableAt, ?_⟩
  rw [hd_t.deriv, (hd_x x).deriv, hd_xx.deriv, (hd_y y).deriv, hd_yy.deriv]
  have hθx : a * x + (y - t) / (2 * ν) = θ := by dsimp only [a, θ]; ring
  have hθy : a * y + (x - t) / (2 * ν) = θ := by dsimp only [a, θ]; ring
  rw [hθx, hθy]
  have hu : u x y t = 0.5 - Real.tanh θ := by
    rw [show u x y t = tc13Exact ν x y t from rfl, tc13Exact_def]
  rw [hu]
  dsimp only [a]
  field_simp [hν.ne']
  ring

/-! ### 4. Test Case 14: Doubly Periodic 2-D Viscous Burgers Initial Condition -/

/-- Test Case 14 periodic 2D viscous Burgers initial condition (`TV-KFDS_V1.1.tex`, Eq. (2189)):
$u(x, y, 0) = \sin(2\pi x)\cos(2\pi y)$ on $[0, 1]^2$ with $\nu = 0.01$ and $t = 0.1\,\mathrm{s}$.
-/
def tc14IC (x y : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)

/-- Definitional unfolding of `tc14IC`. -/
theorem tc14IC_def (x y : ℝ) :
    tc14IC x y = Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) := by
  rw [tc14IC]

/-- Double $1$-periodicity, amplitude bound $|u_0| \le 1$, extrema, and Laplacian eigenfunction
identity $\Delta u_0 = -8\pi^2 u_0$ for Test Case 14 `tc14IC`. -/
theorem tc14IC_properties (x y : ℝ) :
    (tc14IC (x + 1) y = tc14IC x y ∧ tc14IC x (y + 1) = tc14IC x y) ∧
      (|tc14IC x y| ≤ 1 ∧ tc14IC (1 / 4) 0 = 1 ∧ tc14IC (3 / 4) 0 = -1) ∧
      DifferentiableAt ℝ (fun ξ ↦ tc14IC ξ y) x ∧
      DifferentiableAt ℝ (deriv (fun ξ ↦ tc14IC ξ y)) x ∧
      DifferentiableAt ℝ (fun η ↦ tc14IC x η) y ∧
      DifferentiableAt ℝ (deriv (fun η ↦ tc14IC x η)) y ∧
      deriv (deriv (fun ξ ↦ tc14IC ξ y)) x + deriv (deriv (fun η ↦ tc14IC x η)) y =
        -(8 * Real.pi ^ 2) * tc14IC x y := by
  have hx1 : ∀ ξ : ℝ, HasDerivAt (fun z ↦ tc14IC z y)
      (2 * Real.pi * Real.cos (2 * Real.pi * ξ) * Real.cos (2 * Real.pi * y)) ξ := fun ξ ↦ by
    have hfun : (fun z ↦ tc14IC z y) =
        fun z ↦ Real.sin (2 * Real.pi * z) * Real.cos (2 * Real.pi * y) :=
      funext fun z ↦ tc14IC_def z y
    rw [hfun]
    have hsin : HasDerivAt (fun z ↦ Real.sin (2 * Real.pi * z))
        (2 * Real.pi * Real.cos (2 * Real.pi * ξ)) ξ :=
      ((Real.hasDerivAt_sin (2 * Real.pi * ξ)).comp ξ
        ((hasDerivAt_id ξ).const_mul (2 * Real.pi))).congr_deriv (by ring)
    exact (hsin.mul_const (Real.cos (2 * Real.pi * y))).congr_deriv (by ring)
  have hy1 : ∀ η : ℝ, HasDerivAt (fun z ↦ tc14IC x z)
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * η)) η := fun η ↦ by
    have hfun : (fun z ↦ tc14IC x z) =
        fun z ↦ Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * z) :=
      funext fun z ↦ tc14IC_def x z
    rw [hfun]
    have hcos : HasDerivAt (fun z ↦ Real.cos (2 * Real.pi * z))
        (-(2 * Real.pi * Real.sin (2 * Real.pi * η))) η :=
      ((Real.hasDerivAt_cos (2 * Real.pi * η)).comp η
        ((hasDerivAt_id η).const_mul (2 * Real.pi))).congr_deriv (by ring)
    exact (hcos.const_mul (Real.sin (2 * Real.pi * x))).congr_deriv (by ring)
  have hx2 : HasDerivAt (deriv (fun ξ ↦ tc14IC ξ y))
      (-(4 * Real.pi ^ 2) * tc14IC x y) x := by
    have hfun : deriv (fun ξ ↦ tc14IC ξ y) =
        fun ξ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * ξ) * Real.cos (2 * Real.pi * y) :=
      funext fun ξ ↦ (hx1 ξ).deriv
    rw [hfun]
    have hcos : HasDerivAt (fun z ↦ Real.cos (2 * Real.pi * z))
        (-(2 * Real.pi * Real.sin (2 * Real.pi * x))) x :=
      ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
        ((hasDerivAt_id x).const_mul (2 * Real.pi))).congr_deriv (by ring)
    have hmul : HasDerivAt
        (fun z ↦ 2 * Real.pi * Real.cos (2 * Real.pi * z) * Real.cos (2 * Real.pi * y))
        (2 * Real.pi * (-(2 * Real.pi * Real.sin (2 * Real.pi * x))) *
          Real.cos (2 * Real.pi * y)) x := by
      simpa only [mul_assoc] using (hcos.mul_const (Real.cos (2 * Real.pi * y))).const_mul
        (2 * Real.pi)
    exact hmul.congr_deriv (by rw [tc14IC_def]; ring)
  have hy2 : HasDerivAt (deriv (fun η ↦ tc14IC x η))
      (-(4 * Real.pi ^ 2) * tc14IC x y) y := by
    have hfun : deriv (fun η ↦ tc14IC x η) =
        fun η ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * η) :=
      funext fun η ↦ (hy1 η).deriv
    rw [hfun]
    have hsin : HasDerivAt (fun z ↦ Real.sin (2 * Real.pi * z))
        (2 * Real.pi * Real.cos (2 * Real.pi * y)) y :=
      ((Real.hasDerivAt_sin (2 * Real.pi * y)).comp y
        ((hasDerivAt_id y).const_mul (2 * Real.pi))).congr_deriv (by ring)
    have hmul : HasDerivAt
        (fun z ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * z))
        (-(2 * Real.pi) * Real.sin (2 * Real.pi * x) *
          (2 * Real.pi * Real.cos (2 * Real.pi * y))) y :=
      hsin.const_mul (-(2 * Real.pi) * Real.sin (2 * Real.pi * x))
    exact hmul.congr_deriv (by rw [tc14IC_def]; ring)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, (hx1 x).differentiableAt, hx2.differentiableAt,
    (hy1 y).differentiableAt, hy2.differentiableAt, ?_⟩
  · rw [tc14IC_def, tc14IC_def, show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by
      ring, Real.sin_add, Real.sin_two_pi, Real.cos_two_pi]; ring
  · rw [tc14IC_def, tc14IC_def, show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by
      ring, Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]; ring
  · rw [tc14IC_def, abs_mul]
    simpa only [one_mul] using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one
  · rw [tc14IC_def, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      mul_zero, Real.cos_zero, mul_one]
  · rw [tc14IC_def, show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add,
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, mul_zero, Real.cos_zero]; ring
  · rw [hx2.deriv, hy2.deriv]; ring

/-- Zero spatial mean of Test Case 14 initial data `tc14IC` along every horizontal/vertical
cross-section and over the periodic unit square $[0, 1] \times [0, 1]$. -/
theorem tc14IC_zero_mean :
    (∀ y : ℝ, (∫ x in (0 : ℝ)..1, tc14IC x y) = 0) ∧
      (∀ x : ℝ, (∫ y in (0 : ℝ)..1, tc14IC x y) = 0) ∧
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, tc14IC x y) = 0 := by
  have hx0 : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, tc14IC x y) = 0 := fun y ↦ by
    let F : ℝ → ℝ :=
      fun x ↦ -(Real.cos (2 * Real.pi * x) / (2 * Real.pi)) * Real.cos (2 * Real.pi * y)
    have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (tc14IC x y) x := fun x _ ↦ by
      have hcos : HasDerivAt (fun z ↦ Real.cos (2 * Real.pi * z))
          (-(2 * Real.pi * Real.sin (2 * Real.pi * x))) x :=
        ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
          ((hasDerivAt_id x).const_mul (2 * Real.pi))).congr_deriv (by ring)
      have hdiv := ((hcos.div_const (2 * Real.pi)).neg).mul_const (Real.cos (2 * Real.pi * y))
      refine hdiv.congr_deriv ?_
      rw [tc14IC_def]; field_simp [Real.pi_ne_zero]
    have hint : IntervalIntegrable (fun x ↦ tc14IC x y) MeasureTheory.volume 0 1 := by
      have hc : Continuous (fun x ↦ tc14IC x y) := by
        have hfn : (fun x ↦ tc14IC x y) =
            fun x ↦ Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) :=
          funext fun x ↦ tc14IC_def x y
        rw [hfn]; fun_prop
      exact hc.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    dsimp only [F]
    rw [mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero, sub_self]
  have hy0 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, tc14IC x y) = 0 := fun x ↦ by
    let G : ℝ → ℝ :=
      fun y ↦ Real.sin (2 * Real.pi * x) * (Real.sin (2 * Real.pi * y) / (2 * Real.pi))
    have hG : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt G (tc14IC x y) y := fun y _ ↦ by
      have hsin : HasDerivAt (fun z ↦ Real.sin (2 * Real.pi * z))
          (2 * Real.pi * Real.cos (2 * Real.pi * y)) y :=
        ((Real.hasDerivAt_sin (2 * Real.pi * y)).comp y
          ((hasDerivAt_id y).const_mul (2 * Real.pi))).congr_deriv (by ring)
      have hdiv := (hsin.div_const (2 * Real.pi)).const_mul (Real.sin (2 * Real.pi * x))
      refine hdiv.congr_deriv ?_
      rw [tc14IC_def]; field_simp [Real.pi_ne_zero]
    have hint : IntervalIntegrable (fun y ↦ tc14IC x y) MeasureTheory.volume 0 1 := by
      have hc : Continuous (fun y ↦ tc14IC x y) := by
        have hfn : (fun y ↦ tc14IC x y) =
            fun y ↦ Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) :=
          funext fun y ↦ tc14IC_def x y
        rw [hfn]; fun_prop
      exact hc.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    dsimp only [G]
    rw [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero, zero_div, mul_zero, sub_self]
  exact ⟨hx0, hy0, by simp_rw [hy0]; simp⟩

/-! ### 5. Test Case 15: 2-D Circular Dam Break and Grid Conservation -/

/-- Test Case 15 circular dam-break initial water depth (`TV-KFDS_V1.1.tex`, lines 2212--2214):
circular dam of radius $11\,\mathrm{m}$ centered at $(25, 25)$ inside the $[0, 50]^2$ square
domain discretized on a $40 \times 40$ grid at final time $t = 0.69\,\mathrm{s}$. -/
def tc15CircularDam (hIn hOut x y : ℝ) : ℝ :=
  if (x - 25) ^ 2 + (y - 25) ^ 2 ≤ 11 ^ 2 then hIn else hOut

/-- Definitional unfolding of `tc15CircularDam`. -/
theorem tc15CircularDam_def (hIn hOut x y : ℝ) :
    tc15CircularDam hIn hOut x y =
      if (x - 25) ^ 2 + (y - 25) ^ 2 ≤ 11 ^ 2 then hIn else hOut := by
  rw [tc15CircularDam]

/-- Inside/outside classification, exact $D_4$ symmetries around the dam center $(25, 25)$,
and $40 \times 40$ rectangular grid geometry ($\Delta x = \Delta y = 5/4$, domain area $2500$)
for Test Case 15. -/
theorem tc15CircularDam_properties (hIn hOut x y : ℝ) :
    (tc15CircularDam hIn hOut 25 25 = hIn ∧ tc15CircularDam hIn hOut 36 25 = hIn) ∧
      (tc15CircularDam hIn hOut 0 0 = hOut ∧ tc15CircularDam hIn hOut 50 0 = hOut ∧
        tc15CircularDam hIn hOut 0 50 = hOut ∧ tc15CircularDam hIn hOut 50 50 = hOut) ∧
      (tc15CircularDam hIn hOut (50 - x) y = tc15CircularDam hIn hOut x y ∧
        tc15CircularDam hIn hOut x (50 - y) = tc15CircularDam hIn hOut x y ∧
        tc15CircularDam hIn hOut y x = tc15CircularDam hIn hOut x y ∧
        tc15CircularDam hIn hOut (50 - y) x = tc15CircularDam hIn hOut x y) ∧
      ((50 : ℝ) / 40 = 5 / 4 ∧ ((5 / 4 : ℝ) * (5 / 4)) * (40 * 40) = 50 * 50) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, by norm_num⟩
  all_goals simp only [tc15CircularDam_def]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
  · rw [show (50 - x - 25) ^ 2 + (y - 25) ^ 2 = (x - 25) ^ 2 + (y - 25) ^ 2 by ring]
  · rw [show (x - 25) ^ 2 + (50 - y - 25) ^ 2 = (x - 25) ^ 2 + (y - 25) ^ 2 by ring]
  · rw [add_comm]
  · rw [show (50 - y - 25) ^ 2 + (x - 25) ^ 2 = (x - 25) ^ 2 + (y - 25) ^ 2 by ring]

/-- Exact 2-D shallow-water discrete conservation of `swe2DRectStep` over the $40 \times 40$
Test Case 15 grid covering $[0, 50]^2$ ($\Delta x = \Delta y = 50/40 = 5/4$), together with exact
preservation of any quiescent constant-depth still-water state. -/
theorem tc15_swe2D_grid_conservation (g dt hIn hOut h0 : ℝ) (lamX lamY u v : ℤ → ℤ → ℝ)
    (j0 k0 : ℤ) (i : Fin 3) :
    let dx : ℤ → ℝ := fun _ ↦ 50 / 40
    let dy : ℤ → ℝ := fun _ ↦ 50 / 40
    let xC : ℤ → ℝ := fun j ↦ (j : ℝ) * (5 / 4) + 5 / 8
    let yC : ℤ → ℝ := fun k ↦ (k : ℝ) * (5 / 4) + 5 / 8
    let h : ℤ → ℤ → ℝ := fun j k ↦ tc15CircularDam hIn hOut (xC j) (yC k)
    ((∑ j ∈ Finset.Icc (0 : ℤ) 39, ∑ k ∈ Finset.Icc (0 : ℤ) 39,
        (dx j * dy k) * swe2DRectStep g dt dx dy lamX lamY h u v j k i) =
      (∑ j ∈ Finset.Icc (0 : ℤ) 39, ∑ k ∈ Finset.Icc (0 : ℤ) 39,
        (dx j * dy k) * swe2DState (h j k) (u j k) (v j k) i) -
        dt * (∑ k ∈ Finset.Icc (0 : ℤ) 39,
          (fv2DRectFluxXMap (fun a b ↦ swe2DFluxX g (h a b) (u a b) (v a b) i) lamX
              (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) 39 k -
            fv2DRectFluxXMap (fun a b ↦ swe2DFluxX g (h a b) (u a b) (v a b) i) lamX
              (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) (-1) k) * dy k) -
        dt * (∑ j ∈ Finset.Icc (0 : ℤ) 39,
          (fv2DRectFluxYMap (fun a b ↦ swe2DFluxY g (h a b) (u a b) (v a b) i) lamY
              (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) j 39 -
            fv2DRectFluxYMap (fun a b ↦ swe2DFluxY g (h a b) (u a b) (v a b) i) lamY
              (fun a b ↦ swe2DState (h a b) (u a b) (v a b) i) j (-1)) * dx j)) ∧
      swe2DRectStep g dt dx dy lamX lamY (fun _ _ ↦ h0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) j0 k0 i =
        swe2DState h0 0 0 i := by
  intro dx dy xC yC h
  have hdx : ∀ j : ℤ, dx j ≠ 0 := fun _ ↦ by norm_num
  have hdy : ∀ k : ℤ, dy k ≠ 0 := fun _ ↦ by norm_num
  refine ⟨?_, swe2DRectStep_const g dt dx dy lamX lamY h0 0 0 j0 k0 i⟩
  simpa using sum_Icc_swe2DRectStep_area g dt hdx hdy lamX lamY h u v
    (by omega : (0 : ℤ) ≤ 39) (by omega : (0 : ℤ) ≤ 39) i

end Papers.arxiv_2409_20101
