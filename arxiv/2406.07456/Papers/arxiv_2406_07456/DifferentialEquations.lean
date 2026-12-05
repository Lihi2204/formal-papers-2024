module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Afzal Aghaei, "fKAN: Fractional
   Kolmogorov-Arnold Networks with trainable Jacobi basis functions", arXiv:2406.07456 (v1),
   https://arxiv.org/abs/2406.07456v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Differential Equations for Physics-Informed fKAN Experiments

Formalizes the three benchmark differential equation problems and their exact analytical solutions
studied in Section 4.2 (*Physics-informed Deep Learning tasks*) of Alireza Afzal Aghaei,
*fKAN: Fractional Kolmogorov-Arnold Networks with trainable Jacobi basis functions*,
`arXiv:2406.07456v1`, proved under standard Lean axioms:

1. **Lane–Emden ordinary differential equation** (`main.tex` Section 4.2.1, Table 1): the
   second-order singular ODE $\chi''(\zeta) + \frac{2}{\zeta}\chi'(\zeta) + \chi(\zeta)^m = 0$
   with initial conditions $\chi(0) = 1$, $\chi'(0) = 0$, the closed-form analytical solutions
   $\chi_0(\zeta) = 1 - \zeta^2 / 6$ (for $m = 0$) and $\chi_1(\zeta) = \sin(\zeta)/\zeta$ (for
   $m = 1$), their initial conditions, ODE satisfaction for $\zeta \neq 0$, and their first
   positive roots $\zeta = \sqrt{6}$ and $\zeta = \pi$.
2. **One-dimensional viscous Burgers partial differential equation** (`main.tex` Section 4.2.2,
   Figure 5): the nonlinear convection–diffusion PDE
   $\partial_\tau \chi + m_0 \chi \partial_\zeta \chi - m_1 \partial_\zeta^2 \chi = 0$, the exact
   traveling-wave solution $\chi(\zeta, \tau) = \frac{m_2}{m_0} - 2\frac{m_1}{m_0}\tanh(\zeta -
   m_2 \tau)$, its initial profile at $\tau = 0$, PDE satisfaction for all $m_0 \neq 0$, and the
   two parameter specializations $(m_0, m_1, m_2) = (1, 0.01, 0.1)$ and $(0.1, 0.0001, 0.5)$.
3. **Caputo fractional delay differential equation** (`main.tex` Section 4.2.3, Figure 6): the
   order-$0.3$ Caputo fractional delay equation
   $({}^C D_{0^+}^{0.3} \chi)(\zeta) = \chi(\zeta - 1) - \chi(\zeta) + 1 - 3\zeta + 3\zeta^2 +
   \frac{2000\,\zeta^{2.7}}{1071\,\Gamma(0.7)}$ with $\chi(0) = 0$ and exact solution
   $\chi(\zeta) = \zeta^3$ for $\zeta > 0$.

## Main declarations

- `Papers.arxiv_2406_07456.laneEmdenResidual`: Lane–Emden differential operator.
- `Papers.arxiv_2406_07456.laneEmdenSolZero`,
  `Papers.arxiv_2406_07456.laneEmdenSolZero_initial`,
  `Papers.arxiv_2406_07456.laneEmdenSolZero_ode`,
  `Papers.arxiv_2406_07456.laneEmdenSolZero_first_root`: exact solution, initial values, ODE,
  and unique positive root $\sqrt{6}$ for polytropic index $m = 0$.
- `Papers.arxiv_2406_07456.laneEmdenSolOne`,
  `Papers.arxiv_2406_07456.laneEmdenSolOne_initial`,
  `Papers.arxiv_2406_07456.laneEmdenSolOne_ode`,
  `Papers.arxiv_2406_07456.laneEmdenSolOne_first_root`: exact solution, initial values (with
  removable singularity at $\zeta = 0$), ODE, and first positive root $\pi$ for $m = 1$.
- `Papers.arxiv_2406_07456.burgersSpatialResidual`,
  `Papers.arxiv_2406_07456.burgersTravelingWave`,
  `Papers.arxiv_2406_07456.burgersTravelingWave_initial`,
  `Papers.arxiv_2406_07456.burgersTravelingWave_pde`,
  `Papers.arxiv_2406_07456.burgersTravelingWave_fig_case1_pde`,
  `Papers.arxiv_2406_07456.burgersTravelingWave_fig_case2_pde`: Burgers PDE residual, traveling
  wave, initial data, general PDE verification, and Figure 5 parameter cases.
- `Papers.arxiv_2406_07456.fractionalDelaySol`,
  `Papers.arxiv_2406_07456.fractionalDelaySol_initial`,
  `Papers.arxiv_2406_07456.fractionalDelaySol_eq`: Caputo fractional delay equation and exact
  cubic solution $\chi(\zeta) = \zeta^3$.

## Source correspondence

* `main.tex` Section 4.2 (`lines 592–701`):
  - Section 4.2.1 (`lines 603–635`, `tbl:lane-emden`, `fig:lane-emden`):
    `Papers.arxiv_2406_07456.laneEmdenResidual`,
    `Papers.arxiv_2406_07456.laneEmdenSolZero`,
    `Papers.arxiv_2406_07456.laneEmdenSolZero_initial`,
    `Papers.arxiv_2406_07456.laneEmdenSolZero_ode`,
    `Papers.arxiv_2406_07456.laneEmdenSolZero_first_root`,
    `Papers.arxiv_2406_07456.laneEmdenSolOne`,
    `Papers.arxiv_2406_07456.laneEmdenSolOne_initial`,
    `Papers.arxiv_2406_07456.laneEmdenSolOne_ode`,
    `Papers.arxiv_2406_07456.laneEmdenSolOne_first_root`.
  - Section 4.2.2 (`lines 637–674`, `fig:burgers`):
    `Papers.arxiv_2406_07456.burgersSpatialResidual`,
    `Papers.arxiv_2406_07456.burgersTravelingWave`,
    `Papers.arxiv_2406_07456.burgersTravelingWave_initial`,
    `Papers.arxiv_2406_07456.burgersTravelingWave_pde`,
    `Papers.arxiv_2406_07456.burgersTravelingWave_fig_case1_initial`,
    `Papers.arxiv_2406_07456.burgersTravelingWave_fig_case1_pde`,
    `Papers.arxiv_2406_07456.burgersTravelingWave_fig_case2_initial`,
    `Papers.arxiv_2406_07456.burgersTravelingWave_fig_case2_pde`.
  - Section 4.2.3 (`lines 676–700`, `fig:delay`):
    `Papers.arxiv_2406_07456.fractionalDelaySol`,
    `Papers.arxiv_2406_07456.fractionalDelaySol_initial`,
    `Papers.arxiv_2406_07456.fractionalDelaySol_eq`.

## Formalization Notes

* `main.tex`, Section 4.2.1 (`line 608`): the initial derivative
  condition for the Lane–Emden equation is printed as $\chi'(0) = 1$ instead of $\chi'(0) = 0$. Both
  exact solutions in Table 1 (`tbl:lane-emden`, `lines 620–621`), $\chi_0(\zeta) = 1 - \zeta^2/6$
  and $\chi_1(\zeta) = \sin(\zeta)/\zeta$, satisfy $\chi'(0) = 0$.
* `main.tex`, Section 4.2.2 (`lines 641–642`, `645`): the diffusive
  term of the Burgers PDE is printed as $-m_1 \frac{\partial^2}{\partial \tau^2}\chi(\zeta, \tau)$
  instead of $-m_1 \frac{\partial^2}{\partial \zeta^2}\chi(\zeta, \tau)$, the spatial argument
  inside $\tanh$ is printed as $x$ rather than $\zeta$, and the sign before
  $2\frac{m_1}{m_0}\tanh$ is printed as $+$ rather than $-$ (with $+$, the residual evaluates to
  $\frac{8 m_1^2}{m_0}\tanh(\zeta - m_2 \tau)/\cosh^2(\zeta - m_2 \tau) \neq 0$, as recorded
  in `Papers.arxiv_2406_07456.burgersPaperSignResidual_eq`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2406_07456

/-! ### 1. Lane–Emden Ordinary Differential Equation -/

/-- Residual operator $\chi''(\zeta) + \frac{2}{\zeta}\chi'(\zeta) + \chi(\zeta)^m$ of the
Lane–Emden ordinary differential equation of polytropic index $m \in \mathbb{N}$. -/
@[expose] noncomputable def laneEmdenResidual (m : ℕ) (χ : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv (deriv χ) ζ + (2 / ζ) * deriv χ ζ + (χ ζ) ^ m

/-- Definitional equality for `laneEmdenResidual`. -/
theorem laneEmdenResidual_def :
    laneEmdenResidual = fun (m : ℕ) (χ : ℝ → ℝ) (ζ : ℝ) ↦
      deriv (deriv χ) ζ + (2 / ζ) * deriv χ ζ + (χ ζ) ^ m := rfl

/-- Evaluation formula for `laneEmdenResidual`. -/
@[simp] theorem laneEmdenResidual_apply (m : ℕ) (χ : ℝ → ℝ) (ζ : ℝ) :
    laneEmdenResidual m χ ζ = deriv (deriv χ) ζ + (2 / ζ) * deriv χ ζ + (χ ζ) ^ m := rfl

/-- Exact analytical solution $\chi_0(\zeta) = 1 - \zeta^2 / 6$ to the Lane–Emden equation for
polytropic index $m = 0$. -/
@[expose] noncomputable def laneEmdenSolZero (ζ : ℝ) : ℝ :=
  1 - ζ ^ 2 / 6

/-- Definitional equality for `laneEmdenSolZero`. -/
theorem laneEmdenSolZero_def :
    laneEmdenSolZero = fun ζ : ℝ ↦ 1 - ζ ^ 2 / 6 := rfl

/-- Evaluation formula for `laneEmdenSolZero`. -/
@[simp] theorem laneEmdenSolZero_apply (ζ : ℝ) :
    laneEmdenSolZero ζ = 1 - ζ ^ 2 / 6 := rfl

private theorem deriv_laneEmdenSolZero :
    deriv laneEmdenSolZero = fun ζ : ℝ ↦ -(ζ / 3) := by
  funext ζ
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 6) (-((2 * ζ ^ (2 - 1)) / 6)) ζ :=
    ((hasDerivAt_pow 2 ζ).div_const 6).const_sub (1 : ℝ)
  rw [laneEmdenSolZero_def, h1.deriv]
  ring

private theorem hasDerivAt_deriv_laneEmdenSolZero (ζ : ℝ) :
    HasDerivAt (deriv laneEmdenSolZero) (-(1 / 3)) ζ := by
  rw [deriv_laneEmdenSolZero]
  exact ((hasDerivAt_id ζ).div_const 3).neg

/-- Initial conditions $\chi_0(0) = 1$ and $\chi_0'(0) = 0$ for the $m = 0$ Lane–Emden
solution. -/
theorem laneEmdenSolZero_initial :
    laneEmdenSolZero 0 = 1 ∧ deriv laneEmdenSolZero 0 = 0 := by
  refine ⟨?_, ?_⟩
  · simp
  · rw [deriv_laneEmdenSolZero]
    simp

/-- `laneEmdenSolZero` satisfies the $m = 0$ Lane–Emden ODE for every $\zeta \neq 0$. -/
theorem laneEmdenSolZero_ode :
    ∀ {ζ : ℝ}, ζ ≠ 0 → laneEmdenResidual 0 laneEmdenSolZero ζ = 0 := by
  intro ζ hζ
  rw [laneEmdenResidual_apply, (hasDerivAt_deriv_laneEmdenSolZero ζ).deriv, deriv_laneEmdenSolZero]
  dsimp only
  rw [pow_zero]
  field_simp [hζ]
  ring

/-- $\zeta = \sqrt{6}$ is the unique positive root of `laneEmdenSolZero` (Table 1, $m = 0$). -/
theorem laneEmdenSolZero_first_root :
    laneEmdenSolZero (Real.sqrt 6) = 0 ∧ 0 < Real.sqrt 6 ∧
      ∀ ζ : ℝ, 0 < ζ → laneEmdenSolZero ζ = 0 → ζ = Real.sqrt 6 := by
  refine ⟨?_, Real.sqrt_pos.mpr (by norm_num), ?_⟩
  · simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  · intro ζ hζ h0
    simp only [laneEmdenSolZero_apply, sub_eq_zero] at h0
    have hsq : ζ ^ 2 = 6 := by linarith
    rw [← hsq, Real.sqrt_sq hζ.le]

/-- Exact analytical solution $\chi_1(\zeta) = \sin(\zeta)/\zeta$ (continuously extended by
$\chi_1(0) = 1$) to the Lane–Emden equation for polytropic index $m = 1$. -/
@[expose] noncomputable def laneEmdenSolOne (ζ : ℝ) : ℝ :=
  if ζ = 0 then 1 else Real.sin ζ / ζ

/-- Definitional equality for `laneEmdenSolOne`. -/
theorem laneEmdenSolOne_def :
    laneEmdenSolOne = fun ζ : ℝ ↦ if ζ = 0 then 1 else Real.sin ζ / ζ := rfl

/-- Value of `laneEmdenSolOne` at the origin $\zeta = 0$. -/
@[simp] theorem laneEmdenSolOne_zero :
    laneEmdenSolOne 0 = 1 := by
  simp [laneEmdenSolOne]

/-- Evaluation formula for `laneEmdenSolOne` away from $\zeta = 0$. -/
theorem laneEmdenSolOne_of_ne_zero {ζ : ℝ} (hζ : ζ ≠ 0) :
    laneEmdenSolOne ζ = Real.sin ζ / ζ := by
  simp [laneEmdenSolOne, hζ]

private theorem norm_laneEmdenSolOne_sub_one_le (ζ : ℝ) :
    ‖laneEmdenSolOne ζ - 1‖ ≤ (1 / 6) * ‖ζ‖ ^ 2 := by
  rcases lt_trichotomy ζ 0 with hneg | rfl | hpos
  · have hpos' : 0 < -ζ := neg_pos.mpr hneg
    have h1 : -ζ - (-ζ) ^ 3 / 6 < Real.sin (-ζ) := Real.sin_gt_sub_cube hpos'
    have h2 : Real.sin (-ζ) ≤ -ζ := Real.sin_le hpos'.le
    rw [Real.sin_neg] at h1 h2
    have hlow : 1 - ζ ^ 2 / 6 < Real.sin ζ / ζ := by
      rw [lt_div_iff_of_neg hneg]
      nlinarith
    have hhigh : Real.sin ζ / ζ ≤ 1 := by
      rw [div_le_iff_of_neg hneg]
      linarith
    rw [laneEmdenSolOne_of_ne_zero hneg.ne, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_le]
    constructor <;> linarith
  · simp
  · have h1 : ζ - ζ ^ 3 / 6 < Real.sin ζ := Real.sin_gt_sub_cube hpos
    have h2 : Real.sin ζ ≤ ζ := Real.sin_le hpos.le
    have hlow : 1 - ζ ^ 2 / 6 < Real.sin ζ / ζ := by
      rw [lt_div_iff₀ hpos]
      nlinarith
    have hhigh : Real.sin ζ / ζ ≤ 1 := by
      rw [div_le_iff₀ hpos]
      linarith
    rw [laneEmdenSolOne_of_ne_zero hpos.ne', Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_le]
    constructor <;> linarith

private theorem hasDerivAt_laneEmdenSolOne_zero :
    HasDerivAt laneEmdenSolOne 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm (a := fun t : ℝ ↦ (1 / 6 : ℝ) * ‖t‖) ?_ ?_
  · intro t
    by_cases ht : t = 0
    · subst ht
      simp
    · rw [zero_add, laneEmdenSolOne_zero, norm_smul, norm_inv, inv_mul_eq_div]
      calc ‖laneEmdenSolOne t - 1‖ / ‖t‖
          ≤ ((1 / 6) * ‖t‖ ^ 2) / ‖t‖ :=
            div_le_div_of_nonneg_right (norm_laneEmdenSolOne_sub_one_le t) (norm_nonneg t)
        _ = (1 / 6) * ‖t‖ := by
            have htn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
            field_simp [htn]
  · have hlim : Tendsto (fun t : ℝ ↦ (1 / 6 : ℝ) * ‖t‖) (𝓝[≠] 0) (𝓝 ((1 / 6 : ℝ) * ‖(0 : ℝ)‖)) :=
      (continuous_const.mul continuous_norm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlim

private theorem hasDerivAt_laneEmdenSolOne_of_ne_zero {ζ : ℝ} (hζ : ζ ≠ 0) :
    HasDerivAt laneEmdenSolOne ((Real.cos ζ * ζ - Real.sin ζ) / ζ ^ 2) ζ := by
  have hquot : HasDerivAt (fun x : ℝ ↦ Real.sin x / x)
      ((Real.cos ζ * ζ - Real.sin ζ * 1) / ζ ^ 2) ζ :=
    (Real.hasDerivAt_sin ζ).fun_div (hasDerivAt_id ζ) hζ
  have hev : laneEmdenSolOne =ᶠ[𝓝 ζ] fun x : ℝ ↦ Real.sin x / x := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with x hx
    exact laneEmdenSolOne_of_ne_zero hx
  convert hquot.congr_of_eventuallyEq hev using 1
  ring

private theorem hasDerivAt_deriv_laneEmdenSolOne_of_ne_zero {ζ : ℝ} (hζ : ζ ≠ 0) :
    HasDerivAt (deriv laneEmdenSolOne)
      (((-Real.sin ζ * ζ) * ζ ^ 2 - (Real.cos ζ * ζ - Real.sin ζ) * (2 * ζ)) / (ζ ^ 2) ^ 2) ζ := by
  have hnum : HasDerivAt (fun x : ℝ ↦ Real.cos x * x - Real.sin x) (-Real.sin ζ * ζ) ζ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.cos x * x - Real.sin x)
        (-Real.sin ζ * ζ + Real.cos ζ * 1 - Real.cos ζ) ζ :=
      ((Real.hasDerivAt_cos ζ).fun_mul (hasDerivAt_id ζ)).fun_sub (Real.hasDerivAt_sin ζ)
    convert h1 using 1
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ζ) ζ := by
    simpa using hasDerivAt_pow 2 ζ
  have hquot := hnum.fun_div hden (pow_ne_zero 2 hζ)
  have hev : deriv laneEmdenSolOne =ᶠ[𝓝 ζ]
      fun x : ℝ ↦ (Real.cos x * x - Real.sin x) / x ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hζ] with x hx
    exact (hasDerivAt_laneEmdenSolOne_of_ne_zero hx).deriv
  exact hquot.congr_of_eventuallyEq hev

/-- Initial conditions $\chi_1(0) = 1$ and $\chi_1'(0) = 0$ for the $m = 1$ Lane–Emden
solution. -/
theorem laneEmdenSolOne_initial :
    laneEmdenSolOne 0 = 1 ∧ HasDerivAt laneEmdenSolOne 0 0 ∧ deriv laneEmdenSolOne 0 = 0 :=
  ⟨laneEmdenSolOne_zero, hasDerivAt_laneEmdenSolOne_zero, hasDerivAt_laneEmdenSolOne_zero.deriv⟩

/-- `laneEmdenSolOne` satisfies the $m = 1$ Lane–Emden ODE for every $\zeta \neq 0$. -/
theorem laneEmdenSolOne_ode :
    ∀ {ζ : ℝ}, ζ ≠ 0 → laneEmdenResidual 1 laneEmdenSolOne ζ = 0 := by
  intro ζ hζ
  rw [laneEmdenResidual_apply, (hasDerivAt_deriv_laneEmdenSolOne_of_ne_zero hζ).deriv,
    (hasDerivAt_laneEmdenSolOne_of_ne_zero hζ).deriv, laneEmdenSolOne_of_ne_zero hζ, pow_one]
  field_simp [hζ]
  ring

/-- $\zeta = \pi$ is the first positive root of `laneEmdenSolOne`, with $\chi_1(\zeta) > 0$ on
$(0, \pi)$ (Table 1, $m = 1$). -/
theorem laneEmdenSolOne_first_root :
    laneEmdenSolOne Real.pi = 0 ∧ 0 < Real.pi ∧
      ∀ ζ : ℝ, 0 < ζ → ζ < Real.pi → 0 < laneEmdenSolOne ζ := by
  refine ⟨?_, Real.pi_pos, ?_⟩
  · rw [laneEmdenSolOne_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  · intro ζ hζ0 hζpi
    rw [laneEmdenSolOne_of_ne_zero hζ0.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hζ0 hζpi) hζ0

/-! ### 2. One-Dimensional Viscous Burgers Partial Differential Equation -/

/-- Spatial-diffusion residual operator
$\partial_\tau u(\zeta, \tau) + m_0 u(\zeta, \tau) \partial_\zeta u(\zeta, \tau) -
m_1 \partial_\zeta^2 u(\zeta, \tau)$ for the one-dimensional viscous Burgers equation. -/
@[expose] noncomputable def burgersSpatialResidual (m₀ m₁ : ℝ) (u : ℝ → ℝ → ℝ) (ζ τ : ℝ) : ℝ :=
  deriv (fun t ↦ u ζ t) τ + m₀ * u ζ τ * deriv (fun x ↦ u x τ) ζ -
    m₁ * deriv (fun x ↦ deriv (fun y ↦ u y τ) x) ζ

/-- Definitional equality for `burgersSpatialResidual`. -/
theorem burgersSpatialResidual_def :
    burgersSpatialResidual = fun (m₀ m₁ : ℝ) (u : ℝ → ℝ → ℝ) (ζ τ : ℝ) ↦
      deriv (fun t ↦ u ζ t) τ + m₀ * u ζ τ * deriv (fun x ↦ u x τ) ζ -
        m₁ * deriv (fun x ↦ deriv (fun y ↦ u y τ) x) ζ := rfl

/-- Evaluation formula for `burgersSpatialResidual`. -/
@[simp] theorem burgersSpatialResidual_apply (m₀ m₁ : ℝ) (u : ℝ → ℝ → ℝ) (ζ τ : ℝ) :
    burgersSpatialResidual m₀ m₁ u ζ τ =
      deriv (fun t ↦ u ζ t) τ + m₀ * u ζ τ * deriv (fun x ↦ u x τ) ζ -
        m₁ * deriv (fun x ↦ deriv (fun y ↦ u y τ) x) ζ := rfl

/-- Exact traveling-wave shock profile
$\chi(\zeta, \tau) = \frac{m_2}{m_0} - 2\frac{m_1}{m_0}\tanh(\zeta - m_2 \tau)$
for the one-dimensional viscous Burgers equation. -/
@[expose] noncomputable def burgersTravelingWave (m₀ m₁ m₂ ζ τ : ℝ) : ℝ :=
  m₂ / m₀ - 2 * (m₁ / m₀) * Real.tanh (ζ - m₂ * τ)

/-- Definitional equality for `burgersTravelingWave`. -/
theorem burgersTravelingWave_def :
    burgersTravelingWave = fun m₀ m₁ m₂ ζ τ : ℝ ↦
      m₂ / m₀ - 2 * (m₁ / m₀) * Real.tanh (ζ - m₂ * τ) := rfl

/-- Evaluation formula for `burgersTravelingWave`. -/
@[simp] theorem burgersTravelingWave_apply (m₀ m₁ m₂ ζ τ : ℝ) :
    burgersTravelingWave m₀ m₁ m₂ ζ τ =
      m₂ / m₀ - 2 * (m₁ / m₀) * Real.tanh (ζ - m₂ * τ) := rfl

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hcosh
  have heq : (fun y : ℝ ↦ Real.sinh y / Real.cosh y) = Real.tanh := by
    funext y
    exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [heq] at hdiv
  have hid : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq x
  rwa [hid] at hdiv

private theorem hasDerivAt_inv_cosh_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 / Real.cosh y ^ 2)
      (-(2 * Real.tanh x / Real.cosh x ^ 2)) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2)
      (2 * Real.cosh x ^ (2 - 1) * Real.sinh x) x :=
    (hasDerivAt_pow 2 (Real.cosh x)).comp x (Real.hasDerivAt_cosh x)
  have hinv := hden.inv (pow_ne_zero 2 hcosh)
  convert hinv using 1
  · funext y
    exact one_div _
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
    ring

private theorem deriv_burgersTravelingWave_tau (m₀ m₁ m₂ ζ τ : ℝ) :
    deriv (fun t ↦ burgersTravelingWave m₀ m₁ m₂ ζ t) τ =
      (2 * m₁ * m₂ / m₀) * (1 / Real.cosh (ζ - m₂ * τ) ^ 2) := by
  have harg : HasDerivAt (fun t : ℝ ↦ ζ - m₂ * t) (-(m₂ * 1)) τ :=
    ((hasDerivAt_id τ).const_mul m₂).const_sub ζ
  have htanh := (hasDerivAt_tanh (ζ - m₂ * τ)).comp τ harg
  have hfull := (htanh.const_mul (2 * (m₁ / m₀))).const_sub (m₂ / m₀)
  dsimp only [Function.comp_apply] at hfull
  simp only [burgersTravelingWave_def]
  rw [hfull.deriv]
  ring

private theorem deriv_burgersTravelingWave_zeta (m₀ m₁ m₂ τ : ℝ) :
    deriv (fun x ↦ burgersTravelingWave m₀ m₁ m₂ x τ) =
      fun x : ℝ ↦ -(2 * (m₁ / m₀)) * (1 / Real.cosh (x - m₂ * τ) ^ 2) := by
  funext x
  have harg : HasDerivAt (fun y : ℝ ↦ y - m₂ * τ) 1 x :=
    (hasDerivAt_id x).sub_const (m₂ * τ)
  have htanh := (hasDerivAt_tanh (x - m₂ * τ)).comp x harg
  have hfull := (htanh.const_mul (2 * (m₁ / m₀))).const_sub (m₂ / m₀)
  dsimp only [Function.comp_apply] at hfull
  simp only [burgersTravelingWave_def]
  rw [hfull.deriv]
  ring

private theorem deriv2_burgersTravelingWave_zeta (m₀ m₁ m₂ ζ τ : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ burgersTravelingWave m₀ m₁ m₂ y τ) x) ζ =
      (4 * (m₁ / m₀)) * (Real.tanh (ζ - m₂ * τ) / Real.cosh (ζ - m₂ * τ) ^ 2) := by
  rw [deriv_burgersTravelingWave_zeta]
  have harg : HasDerivAt (fun x : ℝ ↦ x - m₂ * τ) 1 ζ :=
    (hasDerivAt_id ζ).sub_const (m₂ * τ)
  have hsec := (hasDerivAt_inv_cosh_sq (ζ - m₂ * τ)).comp ζ harg
  have hfull := hsec.const_mul (-(2 * (m₁ / m₀)))
  dsimp only [Function.comp_apply] at hfull
  rw [hfull.deriv]
  ring

/-- Initial condition at $\tau = 0$ for `burgersTravelingWave`. -/
theorem burgersTravelingWave_initial :
    ∀ m₀ m₁ m₂ ζ : ℝ,
      burgersTravelingWave m₀ m₁ m₂ ζ 0 = m₂ / m₀ - 2 * (m₁ / m₀) * Real.tanh ζ := by
  intro m₀ m₁ m₂ ζ
  simp

/-- `burgersTravelingWave` solves the one-dimensional viscous Burgers PDE for every $m_0 \neq 0$
and all $m_1, m_2, \zeta, \tau \in \mathbb{R}$. -/
theorem burgersTravelingWave_pde :
    ∀ {m₀ : ℝ} (_hm₀ : m₀ ≠ 0) (m₁ m₂ ζ τ : ℝ),
      burgersSpatialResidual m₀ m₁ (burgersTravelingWave m₀ m₁ m₂) ζ τ = 0 := by
  intro m₀ hm₀ m₁ m₂ ζ τ
  have hcosh : Real.cosh (ζ - m₂ * τ) ≠ 0 := (Real.cosh_pos _).ne'
  rw [burgersSpatialResidual_apply, deriv_burgersTravelingWave_tau,
    deriv2_burgersTravelingWave_zeta, deriv_burgersTravelingWave_zeta, burgersTravelingWave_apply]
  field_simp [hm₀, hcosh]
  ring

/-- Initial condition for the first parameter set $(m_0, m_1, m_2) = (1, 0.01, 0.1)$ in
Figure 5 (`fig:burgers`). -/
theorem burgersTravelingWave_fig_case1_initial (ζ : ℝ) :
    burgersTravelingWave 1 (1 / 100) (1 / 10) ζ 0 = 1 / 10 - (1 / 50) * Real.tanh ζ := by
  rw [burgersTravelingWave_initial]
  ring

/-- PDE verification for the first parameter set $(m_0, m_1, m_2) = (1, 0.01, 0.1)$ in
Figure 5 (`fig:burgers`). -/
theorem burgersTravelingWave_fig_case1_pde (ζ τ : ℝ) :
    burgersSpatialResidual 1 (1 / 100) (burgersTravelingWave 1 (1 / 100) (1 / 10)) ζ τ = 0 :=
  burgersTravelingWave_pde one_ne_zero (1 / 100) (1 / 10) ζ τ

/-- Initial condition for the second parameter set $(m_0, m_1, m_2) = (0.1, 0.0001, 0.5)$ in
Figure 5 (`fig:burgers`). -/
theorem burgersTravelingWave_fig_case2_initial (ζ : ℝ) :
    burgersTravelingWave (1 / 10) (1 / 10000) (1 / 2) ζ 0 = 5 - (1 / 500) * Real.tanh ζ := by
  rw [burgersTravelingWave_initial]
  ring

/-- PDE verification for the second parameter set $(m_0, m_1, m_2) = (0.1, 0.0001, 0.5)$ in
Figure 5 (`fig:burgers`). -/
theorem burgersTravelingWave_fig_case2_pde (ζ τ : ℝ) :
    burgersSpatialResidual (1 / 10) (1 / 10000)
      (burgersTravelingWave (1 / 10) (1 / 10000) (1 / 2)) ζ τ = 0 :=
  burgersTravelingWave_pde (by norm_num) (1 / 10000) (1 / 2) ζ τ

/-- Exact spatial Burgers residual of the unadjusted $+$ sign profile printed in `main.tex`
lines 642 and 645, demonstrating that it does not vanish when $m_0 \neq 0$, $m_1 \neq 0$, and
$\zeta \neq m_2 \tau$. -/
theorem burgersPaperSignResidual_eq {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (m₁ m₂ ζ τ : ℝ) :
    burgersSpatialResidual m₀ m₁
      (fun x t ↦ m₂ / m₀ + 2 * (m₁ / m₀) * Real.tanh (x - m₂ * t)) ζ τ =
      (8 * m₁ ^ 2 / m₀) * Real.tanh (ζ - m₂ * τ) / Real.cosh (ζ - m₂ * τ) ^ 2 := by
  have hcosh : Real.cosh (ζ - m₂ * τ) ≠ 0 := (Real.cosh_pos _).ne'
  have heq : (fun x t ↦ m₂ / m₀ + 2 * (m₁ / m₀) * Real.tanh (x - m₂ * t)) =
      burgersTravelingWave m₀ (-m₁) m₂ := by
    funext x t
    simp only [burgersTravelingWave_apply]
    ring
  rw [heq, burgersSpatialResidual_apply, deriv_burgersTravelingWave_tau,
    deriv2_burgersTravelingWave_zeta, deriv_burgersTravelingWave_zeta, burgersTravelingWave_apply]
  field_simp [hm₀, hcosh]
  ring

/-! ### 3. Caputo Fractional Delay Differential Equation -/

/-- Exact analytical solution $\chi(\zeta) = \zeta^3$ to the order-$0.3$ Caputo fractional delay
differential equation (`main.tex` Section 4.2.3, Figure 6). -/
@[expose] def fractionalDelaySol (ζ : ℝ) : ℝ :=
  ζ ^ 3

/-- Definitional equality for `fractionalDelaySol`. -/
theorem fractionalDelaySol_def :
    fractionalDelaySol = fun ζ : ℝ ↦ ζ ^ 3 := rfl

/-- Evaluation formula for `fractionalDelaySol`. -/
@[simp] theorem fractionalDelaySol_apply (ζ : ℝ) :
    fractionalDelaySol ζ = ζ ^ 3 := rfl

private theorem deriv_fractionalDelaySol :
    deriv fractionalDelaySol = fun t : ℝ ↦ 3 * t ^ 2 := by
  funext t
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ (3 - 1)) t := hasDerivAt_pow 3 t
  rw [fractionalDelaySol_def, h.deriv]

/-- Initial condition $\chi(0) = 0$ for `fractionalDelaySol`. -/
theorem fractionalDelaySol_initial :
    fractionalDelaySol 0 = 0 := by
  simp

/-- `fractionalDelaySol` satisfies the Caputo fractional delay differential equation of order
$\alpha = 3 / 10$ for every $\zeta > 0$. -/
theorem fractionalDelaySol_eq (ζ : ℝ) (hζ : 0 < ζ) :
    MeasureTheory.caputoDeriv ((3 : ℝ) / 10) 0 fractionalDelaySol ζ =
      fractionalDelaySol (ζ - 1) - fractionalDelaySol ζ + 1 - 3 * ζ + 3 * ζ ^ 2 +
        (2000 * ζ ^ ((27 : ℝ) / 10)) / (1071 * Real.Gamma ((7 : ℝ) / 10)) := by
  rw [MeasureTheory.caputoDeriv_def, deriv_fractionalDelaySol]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - (3 : ℝ) / 10) 0
      (fun t : ℝ ↦ 3 * t ^ 2) ζ =
      MeasureTheory.riemannLiouvilleIntegral (1 - (3 : ℝ) / 10) 0
        ((3 : ℝ) • fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) ζ := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    dsimp only [Pi.smul_apply]
    rw [sub_zero, smul_eq_mul, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) hζ,
    smul_eq_mul, sub_zero]
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    have h1 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [show (2 : ℝ) + 1 = ((1 : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one (by norm_num), h1, mul_one]
    norm_num
  have hG37 : Real.Gamma (1 - (3 : ℝ) / 10 + 2 + 1) =
      (27 / 10) * ((17 / 10) * ((7 / 10) * Real.Gamma ((7 : ℝ) / 10))) := by
    rw [show 1 - (3 : ℝ) / 10 + 2 + 1 = (27 : ℝ) / 10 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num),
      show (27 : ℝ) / 10 = (17 : ℝ) / 10 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num),
      show (17 : ℝ) / 10 = (7 : ℝ) / 10 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num)]
  have hG7 : Real.Gamma ((7 : ℝ) / 10) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [hG3, hG37, show 1 - (3 : ℝ) / 10 + 2 = (27 : ℝ) / 10 by norm_num]
  simp only [fractionalDelaySol_apply]
  field_simp [hG7]
  ring

end Papers.arxiv_2406_07456
