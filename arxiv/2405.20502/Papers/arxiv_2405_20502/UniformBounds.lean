module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20502.LyapunovStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Exponential Stability, Uniform Lyapunov Bounds, and Safe Initial Conditions

This module formalizes Section VI-A (local exponential stability), Section VI-B (analytical
maximizer time, uniform Lyapunov bound, and Corollaries 1–2), and the Section VI-C initial-set
setup of Mohamed Serry, Haocheng Chang, and Jun Liu, *"Reach-Avoid Control Synthesis for a
Quadrotor UAV with Formal Safety Guarantees"*, arXiv:2405.20502v1, under standard Lean axioms.

## Main declarations

- **Properties of `lyapBoundL` and local exponential stability (Section VI-A)**:
  `continuous_lyapBoundL`, `lyapBoundL_nonneg`, `lyapBoundL_mono`, `lyapBoundL_zero_zero`,
  `lyapBoundL_zero_right`, `lyapBoundL_at_zero`, `lyapBoundL2_le_exp_decay`,
  `lyapBoundL1_le_exp_decay`, `lyapBoundL_le_exp_decay`, `tendsto_lyapBoundL_atTop_zero`,
  `sqrt_lyapV_le_exp_decay`, `local_exponential_stability`.
- **Maximizer time, erratum witness, and uniform tracking bounds (Section VI-B)**:
  `maximizerTime`, `maximizerTime_nonneg`, `maximizerTimePrinted`,
  `maximizerTimePrinted_counterexample`, `maximizerTimePrinted_counterexample_physical`,
  `uniformLyapunovBound`, `lyapBoundL_le_uniformLyapunovBound`, `isGreatest_lyapBoundL_Ici`,
  `uniformLyapunovBound_nonneg`, `uniformLyapunovBound_mono`, `uniformLyapunovBound_zero_right`,
  `sqrt_lyapV_le_uniformLyapunovBound`, `posErrorBound`, `velErrorBound`, `forceErrorBound`,
  `uniform_pos_vel_force_bounds`, `uniform_rot_angVel_bounds`.
- **Initial rotational Lyapunov bound and safe initial set (Section VI-C setup)**:
  `initV2Bound`, `initV2Bound_nonneg`, `lyapV2_le_initV2Bound`, `safeInitialSet`.

## Source correspondence

- Section VI-A (lines 738–766): continuity, monotonicity, asymptotic decay of `\label{eq:L}`,
  exponential decay bound on $\sqrt{V(t)}$, and local exponential stability for arbitrary positive
  gains.
- Section VI-B (lines 768–804): Corollary 1 `\label{cor:V_bound}`, uniform bound `\label{eq:L_u}`,
  maximizer time `\label{eq:Tm}`, Corollary 2 `\label{lem:LpLvLf}`, and tracking bounds
  `\label{eq:L_p}`–`\label{eq:L_f}`.
- Section VI-C setup (lines 865–893): initial rotational Lyapunov bound `\label{eq:BarV2}` and
  safe initial set `\label{eq:InitialSet}`.

## Formalization Notes

- In `\label{eq:Tm}` (line 783), the first branch for $\alpha_0 / 2 \neq \beta$ prints the
  prefactor $\frac{1}{\alpha_0 / 2 - \beta}$ instead of $\frac{1}{\beta - \alpha_0 / 2}$. Because
  $\alpha_0 / 2 < \beta$ makes $\alpha_0 / 2 - \beta < 0$, the printed formula evaluates to $0$
  whenever the true maximizer is strictly positive. `maximizerTime` implements the corrected
  formula, `maximizerTimePrinted` records the printed formula verbatim, and
  `maximizerTimePrinted_counterexample` (together with the physical-parameter witness
  `maximizerTimePrinted_counterexample_physical`) proves that the printed formula strictly
  underestimates the maximum of $\mathcal{L}$.
-/

namespace Papers.arxiv_2405_20502

open Matrix Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

public section

/-! ### 1. Analytical Properties of `lyapBoundL` and Local Exponential Stability -/

private lemma integral_exp_mul_eq_of_ne {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (r * s)) = (Real.exp (r * t) - 1) / r := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (r * u) / r) (Real.exp (r * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u ↦ r * u) r s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul r
    have h2 : HasDerivAt (fun u ↦ Real.exp (r * u)) (Real.exp (r * s) * r) s := h1.exp
    simpa [mul_div_cancel_right₀ _ hr] using h2.div_const r
  have hint : IntervalIntegrable (fun s ↦ Real.exp (r * s)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

private lemma integral_exp_mul_eq_of_eq {r : ℝ} (hr : r = 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (r * s)) = t := by
  subst hr
  simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_one]

private lemma integral_exp_mul_nonneg (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (r * s) :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le

private lemma continuous_integral_exp_mul (r : ℝ) :
    Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (r * s)) := by
  by_cases hr : r = 0
  · have hfun : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (r * s)) = fun t ↦ t :=
      funext (integral_exp_mul_eq_of_eq hr)
    rw [hfun]
    exact continuous_id
  · have hfun : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, Real.exp (r * s)) =
        fun t ↦ (Real.exp (r * t) - 1) / r :=
      funext (integral_exp_mul_eq_of_ne hr)
    rw [hfun]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div_const r

/-- Global continuity of the Lyapunov bounding function $(x, y, t) \mapsto \mathcal{L}(x, y, t)$
on $\mathbb{R}^3$. -/
theorem continuous_lyapBoundL (β α₀ α₁ α₂ : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ lyapBoundL β α₀ α₁ α₂ p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ lyapBoundL β α₀ α₁ α₂ p.1 p.2.1 p.2.2) =
      fun p ↦
        Real.exp (α₁ * Real.sqrt p.2.1 / (2 * β)) * Real.sqrt (p.1 + p.2.1) *
            Real.exp (-(α₀ / 2) * p.2.2) +
          Real.exp (α₁ * Real.sqrt p.2.1 / (2 * β)) * (α₂ * Real.sqrt p.2.1 / 2) *
            Real.exp (-(α₀ / 2) * p.2.2) *
            ∫ s in (0 : ℝ)..p.2.2, Real.exp ((α₀ / 2 - β) * s) := by
    ext p
    rw [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def]
  rw [hfun]
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have h3 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
  have hexp_y : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.exp (α₁ * Real.sqrt p.2.1 / (2 * β))) :=
    Real.continuous_exp.comp ((continuous_const.mul (Real.continuous_sqrt.comp h2)).div_const _)
  have hexp_t : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.exp (-(α₀ / 2) * p.2.2)) :=
    Real.continuous_exp.comp (continuous_const.mul h3)
  have hint : Continuous (fun p : ℝ × ℝ × ℝ ↦
      ∫ s in (0 : ℝ)..p.2.2, Real.exp ((α₀ / 2 - β) * s)) :=
    (continuous_integral_exp_mul (α₀ / 2 - β)).comp h3
  exact ((hexp_y.mul (Real.continuous_sqrt.comp (h1.add h2))).mul hexp_t).add
    (((hexp_y.mul ((continuous_const.mul (Real.continuous_sqrt.comp h2)).div_const _)).mul
      hexp_t).mul hint)

/-- Nonnegativity of $\mathcal{L}(x, y, t)$ for $\alpha_2 \ge 0$ and $t \ge 0$. -/
theorem lyapBoundL_nonneg {β α₀ α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ lyapBoundL β α₀ α₁ α₂ x y t := by
  rw [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def]
  have h1 : 0 ≤ Real.exp (α₁ * Real.sqrt y / (2 * β)) * Real.sqrt (x + y) *
      Real.exp (-(α₀ / 2) * t) := by positivity
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s) :=
    integral_exp_mul_nonneg _ ht
  have h2 : 0 ≤ Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / 2) *
      Real.exp (-(α₀ / 2) * t) * ∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s) := by positivity
  exact add_nonneg h1 h2

/-- Monotonicity of $\mathcal{L}(x, y, t)$ in $(x, y)$ for $\beta > 0$, $\alpha_1, \alpha_2 \ge 0$,
and $t \ge 0$. -/
theorem lyapBoundL_mono {β α₀ α₁ α₂ x₁ x₂ y₁ y₂ t : ℝ} (hβ : 0 < β) (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (ht : 0 ≤ t) :
    lyapBoundL β α₀ α₁ α₂ x₁ y₁ t ≤ lyapBoundL β α₀ α₁ α₂ x₂ y₂ t := by
  rw [lyapBoundL_def, lyapBoundL_def, lyapBoundL1_def, lyapBoundL1_def, lyapBoundL2_def,
    lyapBoundL2_def]
  have hsq_y : Real.sqrt y₁ ≤ Real.sqrt y₂ := Real.sqrt_le_sqrt hy
  have hsq_xy : Real.sqrt (x₁ + y₁) ≤ Real.sqrt (x₂ + y₂) :=
    Real.sqrt_le_sqrt (add_le_add hx hy)
  have hexp_y : Real.exp (α₁ * Real.sqrt y₁ / (2 * β)) ≤
      Real.exp (α₁ * Real.sqrt y₂ / (2 * β)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_y hα₁) (by positivity)
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s) :=
    integral_exp_mul_nonneg _ ht
  have hL1 : Real.exp (α₁ * Real.sqrt y₁ / (2 * β)) * Real.sqrt (x₁ + y₁) *
      Real.exp (-(α₀ / 2) * t) ≤
      Real.exp (α₁ * Real.sqrt y₂ / (2 * β)) * Real.sqrt (x₂ + y₂) *
      Real.exp (-(α₀ / 2) * t) := by
    gcongr
  have hL2 : Real.exp (α₁ * Real.sqrt y₁ / (2 * β)) * (α₂ * Real.sqrt y₁ / 2) *
      Real.exp (-(α₀ / 2) * t) * (∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s)) ≤
      Real.exp (α₁ * Real.sqrt y₂ / (2 * β)) * (α₂ * Real.sqrt y₂ / 2) *
      Real.exp (-(α₀ / 2) * t) * (∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s)) := by
    gcongr
  exact add_le_add hL1 hL2

/-- Vanishing of the Lyapunov bounding function at the origin: $\mathcal{L}(0, 0, t) = 0$. -/
theorem lyapBoundL_zero_zero (β α₀ α₁ α₂ t : ℝ) :
    lyapBoundL β α₀ α₁ α₂ 0 0 t = 0 := by
  simp [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def]

/-- Reduction of $\mathcal{L}(x, 0, t)$ when $y = 0$:
$\mathcal{L}(x, 0, t) = \sqrt{x}\, e^{-(\alpha_0 / 2) t}$. -/
@[simp] theorem lyapBoundL_zero_right (β α₀ α₁ α₂ x t : ℝ) :
    lyapBoundL β α₀ α₁ α₂ x 0 t = Real.sqrt x * Real.exp (-(α₀ / 2) * t) := by
  simp [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def]

/-- Initial value $\mathcal{L}(x, y, 0) = e^{\frac{\alpha_1 \sqrt{y}}{2 \beta}} \sqrt{x + y}$. -/
@[simp] theorem lyapBoundL_at_zero (β α₀ α₁ α₂ x y : ℝ) :
    lyapBoundL β α₀ α₁ α₂ x y 0 = Real.exp (α₁ * Real.sqrt y / (2 * β)) * Real.sqrt (x + y) := by
  simp [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def]

/-- Exponential decay upper bound on $\mathcal{L}_2(y, t)$ for any $\nu > 0$ when
$\alpha_0 / 2 \le \beta$, $\alpha_2 \ge 0$, and $t \ge 0$. -/
theorem lyapBoundL2_le_exp_decay {β α₀ α₁ α₂ ν y t : ℝ} (hα₀β : α₀ / 2 ≤ β) (hα₂ : 0 ≤ α₂)
    (hν : 0 < ν) (ht : 0 ≤ t) :
    lyapBoundL2 β α₀ α₁ α₂ y t ≤
      Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / (2 * ν)) *
        Real.exp (-(α₀ / 2 - ν) * t) := by
  rw [lyapBoundL2_def]
  have hint_le : (∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s)) ≤ Real.exp (ν * t) / ν := by
    have hmono : (∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s)) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (ν * s) := by
      refine intervalIntegral.integral_mono_on ht
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
        fun s hs ↦ Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hs.1
    calc (∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s))
        ≤ ∫ s in (0 : ℝ)..t, Real.exp (ν * s) := hmono
      _ = (Real.exp (ν * t) - 1) / ν := integral_exp_mul_eq_of_ne hν.ne' t
      _ ≤ Real.exp (ν * t) / ν :=
          div_le_div_of_nonneg_right (by linarith) hν.le
  have hfac : 0 ≤ Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / 2) *
      Real.exp (-(α₀ / 2) * t) := by positivity
  calc Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / 2) *
        Real.exp (-(α₀ / 2) * t) * (∫ s in (0 : ℝ)..t, Real.exp ((α₀ / 2 - β) * s))
      ≤ Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / 2) *
          Real.exp (-(α₀ / 2) * t) * (Real.exp (ν * t) / ν) :=
        mul_le_mul_of_nonneg_left hint_le hfac
    _ = Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / (2 * ν)) *
          (Real.exp (-(α₀ / 2) * t) * Real.exp (ν * t)) := by ring
    _ = Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / (2 * ν)) *
          Real.exp (-(α₀ / 2 - ν) * t) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Exponential decay upper bound on $\mathcal{L}_1(x, y, t)$ for any $\nu \ge 0$ and
$t \ge 0$. -/
theorem lyapBoundL1_le_exp_decay {β α₀ α₁ ν x y t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    lyapBoundL1 β α₀ α₁ x y t ≤
      Real.exp (α₁ * Real.sqrt y / (2 * β)) * Real.sqrt (x + y) *
        Real.exp (-(α₀ / 2 - ν) * t) := by
  rw [lyapBoundL1_def]
  have hexp : Real.exp (-(α₀ / 2) * t) ≤ Real.exp (-(α₀ / 2 - ν) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  gcongr

/-- Combined exponential decay upper bound on $\mathcal{L}(x, y, t)$ for any $\nu > 0$ when
$\alpha_0 / 2 \le \beta$, $\alpha_2 \ge 0$, and $t \ge 0$. -/
theorem lyapBoundL_le_exp_decay {β α₀ α₁ α₂ ν x y t : ℝ} (hα₀β : α₀ / 2 ≤ β) (hα₂ : 0 ≤ α₂)
    (hν : 0 < ν) (ht : 0 ≤ t) :
    lyapBoundL β α₀ α₁ α₂ x y t ≤
      Real.exp (α₁ * Real.sqrt y / (2 * β)) * (Real.sqrt (x + y) + α₂ * Real.sqrt y / (2 * ν)) *
        Real.exp (-(α₀ / 2 - ν) * t) := by
  rw [lyapBoundL_def]
  have h1 := lyapBoundL1_le_exp_decay (β := β) (α₀ := α₀) (α₁ := α₁) (x := x) (y := y) hν.le ht
  have h2 := lyapBoundL2_le_exp_decay (α₁ := α₁) (y := y) hα₀β hα₂ hν ht
  linarith

/-- Asymptotic convergence $\mathcal{L}(x, y, t) \to 0$ as $t \to \infty$ whenever
$\alpha_0 > 0$, $\alpha_0 / 2 \le \beta$, and $\alpha_2 \ge 0$. -/
theorem tendsto_lyapBoundL_atTop_zero {β α₀ α₁ α₂ : ℝ} (hα₀ : 0 < α₀) (hα₀β : α₀ / 2 ≤ β)
    (hα₂ : 0 ≤ α₂) (x y : ℝ) :
    Tendsto (fun t ↦ lyapBoundL β α₀ α₁ α₂ x y t) atTop (nhds 0) := by
  set ν := α₀ / 4
  have hν : 0 < ν := by positivity
  set C := Real.exp (α₁ * Real.sqrt y / (2 * β)) *
    (Real.sqrt (x + y) + α₂ * Real.sqrt y / (2 * ν))
  have hlow : ∀ᶠ t in atTop, (0 : ℝ) ≤ lyapBoundL β α₀ α₁ α₂ x y t :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ lyapBoundL_nonneg hα₂ x y ht
  have hhigh : ∀ᶠ t in atTop,
      lyapBoundL β α₀ α₁ α₂ x y t ≤ C * Real.exp (-(α₀ / 2 - ν) * t) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ lyapBoundL_le_exp_decay hα₀β hα₂ hν ht
  have hrate : 0 < α₀ / 2 - ν := by dsimp only [ν]; linarith
  have htop : Tendsto (fun t ↦ C * Real.exp (-(α₀ / 2 - ν) * t)) atTop (nhds 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -((α₀ / 2 - ν) * t)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hrate tendsto_id)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(α₀ / 2 - ν) * t)) atTop (nhds 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hmul
    simpa only [mul_zero] using hexp.const_mul C
  exact squeeze_zero' hlow hhigh htop

/-- Exponential decay of $\sqrt{V(t)}$ along any closed-loop trajectory satisfying the stability
hypotheses, for every $\nu \in (0, \alpha_0 / 2)$. -/
theorem sqrt_lyapV_le_exp_decay {m g kp kv kR kω c1 c2 αψ Ψbar ν : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ} {I : Set ℝ} [OrdConnected I]
    (h0 : (0 : ℝ) ∈ I) (hI_nonneg : ∀ t ∈ I, 0 ≤ t)
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    (hν : ν ∈ Set.Ioo 0 (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar / 2))
    {p v pd pd1 pd2 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ}
    {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : quadrotorODE m g J I p v R ω (fun t ↦ thrustControl (Fd t) (R t))
      (fun t ↦ torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t)))
    (hFd_def : ∀ t ∈ I, Fd t =
      desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t))
    (hFd_wd : ∀ t ∈ I, forceWellDefined (Fd t))
    (hRd_def : ∀ t ∈ I, Rd t = desiredAttitude (Fd t))
    (hpd : ∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t)
    (hpd1 : ∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t)
    (hRd_deriv : ∀ t ∈ I, ∀ i j,
      HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hωd_deriv : ∀ t ∈ I, HasDerivWithinAt ωd (ωd_dot t) I t)
    (hAcc : ∀ t ∈ I, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hΨ0 : configError (Rd 0) (R 0) ≤ αψ * Ψbar)
    (heω0 : (1 / 2 : ℝ) * (angVelError (Rd 0) (R 0) (ωd 0) (ω 0) ⬝ᵥ
      (J *ᵥ angVelError (Rd 0) (R 0) (ωd 0) (ω 0))) ≤ kR * (1 - αψ) * Ψbar) :
    let β := lyapBeta J kR kω c2 Ψbar
    let α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
    let α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
    let α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
    let V := fun t ↦ lyapV m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
      (Rd t) (R t) (ωd t) (ω t)
    ∀ t ∈ I,
      Real.sqrt (V t) ≤
        Real.sqrt (V 0) * Real.exp (α₁ * Real.sqrt (V 0) / (2 * β)) * (1 + α₂ / (2 * ν)) *
          Real.exp (-(α₀ / 2 - ν) * t) := by
  intro β α₀ α₁ α₂ V t ht
  have hstab := lyapunov_stability h0 hI_nonneg hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
    hODE hFd_def hFd_wd hRd_def hpd hpd1 hRd_deriv hωd_deriv hAcc hΨ0 heω0
  rcases hstab with ⟨hM1, _, hM21, _, _, _, _, _, hV_bound⟩
  have hβ_pos : 0 < β := lyapBeta_pos hJ hkR hkω hΨbar hc2
  have hα₀β : α₀ / 2 ≤ β := lyapAlpha0_div_two_le_lyapBeta m kp kv c1 J kR kω c2 Ψbar
  have hα₁ : 0 ≤ α₁ := lyapAlpha1_nonneg m kp kv c1 J kR c2 Ψbar
  have hα₂ : 0 ≤ α₂ := lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax
  set V1_0 := lyapV1 m kp c1 (posError (p 0) (pd 0)) (velError (v 0) (pd1 0))
  set V2_0 := lyapV2 J kR c2 (Rd 0) (R 0) (ωd 0) (ω 0)
  have hV1_nonneg : 0 ≤ V1_0 := lyapV1_nonneg hM1 _ _
  have hV0_eq : V1_0 + V2_0 = V 0 := (lyapV_def _ _ _ _ _ _ _ _ _ _ _ _).symm
  have hV2_le : V2_0 ≤ V 0 := by linarith
  have hsqrt_V2_le : Real.sqrt V2_0 ≤ Real.sqrt (V 0) := Real.sqrt_le_sqrt hV2_le
  have hexp_le : Real.exp (α₁ * Real.sqrt V2_0 / (2 * β)) ≤
      Real.exp (α₁ * Real.sqrt (V 0) / (2 * β)) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_V2_le hα₁) (by positivity)
  have hsum_le : Real.sqrt (V1_0 + V2_0) + α₂ * Real.sqrt V2_0 / (2 * ν) ≤
      Real.sqrt (V 0) * (1 + α₂ / (2 * ν)) := by
    rw [hV0_eq]
    have hmul : α₂ * Real.sqrt V2_0 / (2 * ν) ≤ α₂ * Real.sqrt (V 0) / (2 * ν) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_V2_le hα₂)
        (by linarith [hν.1])
    linarith [show Real.sqrt (V 0) + α₂ * Real.sqrt (V 0) / (2 * ν) =
      Real.sqrt (V 0) * (1 + α₂ / (2 * ν)) by ring]
  have hdec := lyapBoundL_le_exp_decay (α₁ := α₁) (x := V1_0) (y := V2_0) hα₀β hα₂ hν.1
    (hI_nonneg t ht)
  have hprod : Real.exp (α₁ * Real.sqrt V2_0 / (2 * β)) *
        (Real.sqrt (V1_0 + V2_0) + α₂ * Real.sqrt V2_0 / (2 * ν)) *
        Real.exp (-(α₀ / 2 - ν) * t) ≤
      Real.sqrt (V 0) * Real.exp (α₁ * Real.sqrt (V 0) / (2 * β)) * (1 + α₂ / (2 * ν)) *
        Real.exp (-(α₀ / 2 - ν) * t) := by
    have h0' : 0 ≤ Real.sqrt (V1_0 + V2_0) + α₂ * Real.sqrt V2_0 / (2 * ν) := by
      have hν_pos : 0 < ν := hν.1
      positivity
    have hle1 : Real.exp (α₁ * Real.sqrt V2_0 / (2 * β)) *
          (Real.sqrt (V1_0 + V2_0) + α₂ * Real.sqrt V2_0 / (2 * ν)) ≤
        Real.exp (α₁ * Real.sqrt (V 0) / (2 * β)) *
          (Real.sqrt (V 0) * (1 + α₂ / (2 * ν))) :=
      mul_le_mul hexp_le hsum_le h0' (Real.exp_pos _).le
    have hle2 := mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (-(α₀ / 2 - ν) * t)).le
    linarith [show Real.exp (α₁ * Real.sqrt (V 0) / (2 * β)) *
        (Real.sqrt (V 0) * (1 + α₂ / (2 * ν))) * Real.exp (-(α₀ / 2 - ν) * t) =
      Real.sqrt (V 0) * Real.exp (α₁ * Real.sqrt (V 0) / (2 * β)) * (1 + α₂ / (2 * ν)) *
        Real.exp (-(α₀ / 2 - ν) * t) by ring]
  exact ((hV_bound t ht).trans hdec).trans hprod

private lemma closedLoop_sqrt_lyapV1_lyapV2_le {m g kp kv kR kω c1 c2 : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (hkp : 0 < kp) (hkR : 0 < kR) (hJ : J.PosDef)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    {p v pd pd1 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ} {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : quadrotorODE m g J I p v R ω (fun s ↦ thrustControl (Fd s) (R s))
      (fun s ↦ torqueControl J kR kω (Rd s) (R s) (ω s) (ωd s) (ωd_dot s)))
    (hFd_wd : ∀ s ∈ I, forceWellDefined (Fd s))
    (hRd_def : ∀ s ∈ I, Rd s = desiredAttitude (Fd s)) :
    (lyapMatM1 m kp c1).PosDef ∧
    (lyapMatM21 J kR c2).PosDef ∧
    R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    Rd t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    Real.sqrt (lyapV1 m kp c1 (posError (p t) (pd t)) (velError (v t) (pd1 t))) ≤
      Real.sqrt (lyapV m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
        (Rd t) (R t) (ωd t) (ω t)) ∧
    Real.sqrt (lyapV2 J kR c2 (Rd t) (R t) (ωd t) (ω t)) ≤
      Real.sqrt (lyapV m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
        (Rd t) (R t) (ωd t) (ω t)) := by
  have hM1 := posDef_lyapMatM1 hkp hc1
  have hM21 := posDef_lyapMatM21 hJ hkR hc2
  have hR_SO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := (quadrotorODE_iff.mp hODE).1 t ht
  have hRd_SO : Rd t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [hRd_def t ht]; exact desiredAttitude_mem_specialOrthogonalGroup (hFd_wd t ht)
  have hV1_nonneg : 0 ≤ lyapV1 m kp c1 (posError (p t) (pd t)) (velError (v t) (pd1 t)) :=
    lyapV1_nonneg hM1 _ _
  have hV2_nonneg : 0 ≤ lyapV2 J kR c2 (Rd t) (R t) (ωd t) (ω t) :=
    lyapV2_nonneg hM21 hRd_SO hR_SO hkR.le _ _
  have hV_eq := lyapV_def m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
    (Rd t) (R t) (ωd t) (ω t)
  exact ⟨hM1, hM21, hR_SO, hRd_SO, Real.sqrt_le_sqrt (by linarith),
    Real.sqrt_le_sqrt (by linarith)⟩

/-- Local exponential stability of the closed-loop tracking error system for arbitrary positive
control gains $k_p, k_v, k_R, k_\omega > 0$: there exist admissible coupling constants
$c_1, c_2$, a decay rate $\lambda > 0$, and a uniform gain $C > 0$ such that all four tracking
error norms decay exponentially along every admissible closed-loop trajectory. -/
theorem local_exponential_stability {m kp kv kR kω αψ Ψbar : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {aMax : Fin 3 → ℝ} (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω)
    (hJ : J.PosDef) (hΨbar : Ψbar ∈ Set.Ioo 0 2) :
    ∃ c1 c2 lam C : ℝ,
      validLyapC1 m kp kv c1 ∧
      validLyapC2 J kR kω c2 ∧
      0 < lam ∧ 0 < C ∧
      ∀ {g : ℝ} {I : Set ℝ} [OrdConnected I]
        (_ : (0 : ℝ) ∈ I) (_ : ∀ t ∈ I, 0 ≤ t)
        {p v pd pd1 pd2 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ}
        {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ},
        quadrotorODE m g J I p v R ω (fun t ↦ thrustControl (Fd t) (R t))
          (fun t ↦ torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t)) →
        (∀ t ∈ I, Fd t =
          desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t)) →
        (∀ t ∈ I, forceWellDefined (Fd t)) →
        (∀ t ∈ I, Rd t = desiredAttitude (Fd t)) →
        (∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t) →
        (∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t) →
        (∀ t ∈ I, ∀ i j,
          HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t) →
        (∀ t ∈ I, HasDerivWithinAt ωd (ωd_dot t) I t) →
        (∀ t ∈ I, vecAbs (g • e3Vec + pd2 t) ≤ aMax) →
        configError (Rd 0) (R 0) ≤ αψ * Ψbar →
        (1 / 2 : ℝ) * (angVelError (Rd 0) (R 0) (ωd 0) (ω 0) ⬝ᵥ
          (J *ᵥ angVelError (Rd 0) (R 0) (ωd 0) (ω 0))) ≤ kR * (1 - αψ) * Ψbar →
        let β := lyapBeta J kR kω c2 Ψbar
        let α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
        let V0 := lyapV m kp c1 J kR c2 (posError (p 0) (pd 0)) (velError (v 0) (pd1 0))
          (Rd 0) (R 0) (ωd 0) (ω 0)
        let B := fun t ↦ C * Real.sqrt V0 * Real.exp (α₁ * Real.sqrt V0 / (2 * β)) *
          Real.exp (-lam * t)
        ∀ t ∈ I,
          euclideanNorm (posError (p t) (pd t)) ≤ B t ∧
          euclideanNorm (velError (v t) (pd1 t)) ≤ B t ∧
          euclideanNorm (rotError (Rd t) (R t)) ≤ B t ∧
          euclideanNorm (angVelError (Rd t) (R t) (ωd t) (ω t)) ≤ B t := by
  obtain ⟨c1, hc1⟩ := exists_validLyapC1 hm hkp hkv
  obtain ⟨c2, hc2⟩ := exists_validLyapC2 hJ hkR hkω
  set β := lyapBeta J kR kω c2 Ψbar
  set α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
  set α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
  set α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
  have hα₀ : 0 < α₀ := lyapAlpha0_pos hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
  have hα₂ : 0 ≤ α₂ := lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax
  set ν := α₀ / 4
  have hν : ν ∈ Set.Ioo 0 (α₀ / 2) := ⟨by positivity, by dsimp only [ν]; linarith⟩
  set lam := α₀ / 2 - ν
  have hlam : 0 < lam := by dsimp only [lam, ν]; linarith
  set Kp := ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM1 m kp c1)‖
  set Kv := ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖
  set KR := ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖
  set Kω := ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM21 J kR c2)‖
  set K := max (max Kp Kv) (max KR Kω) + 1
  have hK_pos : 0 < K := by
    have h0 : 0 ≤ max (max Kp Kv) (max KR Kω) :=
      le_trans (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have hfac_pos : 0 < 1 + α₂ / (2 * ν) := by
    have hν_pos : 0 < ν := hν.1
    positivity
  set C := K * (1 + α₂ / (2 * ν))
  have hC_pos : 0 < C := mul_pos hK_pos hfac_pos
  refine ⟨c1, c2, lam, C, hc1, hc2, hlam, hC_pos, ?_⟩
  intro g I _ h0 hI_nonneg p v pd pd1 pd2 Fd ω ωd ωd_dot R Rd hODE hFd_def hFd_wd hRd_def
    hpd hpd1 hRd_deriv hωd_deriv hAcc hΨ0 heω0 β' α₁' V0 B t ht
  obtain ⟨hM1, hM21, hR_SO, hRd_SO, hsqrt_V1, hsqrt_V2⟩ :=
    closedLoop_sqrt_lyapV1_lyapV2_le ht hkp hkR hJ hc1 hc2 hODE hFd_wd hRd_def
  set Vt := lyapV m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
    (Rd t) (R t) (ωd t) (ω t)
  have hV_dec := sqrt_lyapV_le_exp_decay h0 hI_nonneg hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
    hν hODE hFd_def hFd_wd hRd_def hpd hpd1 hRd_deriv hωd_deriv hAcc hΨ0 heω0 t ht
  have hK_bound : K * Real.sqrt Vt ≤ B t := by
    calc K * Real.sqrt Vt
        ≤ K * (Real.sqrt V0 * Real.exp (α₁ * Real.sqrt V0 / (2 * β)) * (1 + α₂ / (2 * ν)) *
            Real.exp (-lam * t)) := mul_le_mul_of_nonneg_left hV_dec hK_pos.le
      _ = B t := by dsimp only [B, C, β', α₁']; ring
  have hKp_le : Kp ≤ K := by
    have := le_trans (le_max_left Kp Kv) (le_max_left (max Kp Kv) (max KR Kω))
    linarith
  have hKv_le : Kv ≤ K := by
    have := le_trans (le_max_right Kp Kv) (le_max_left (max Kp Kv) (max KR Kω))
    linarith
  have hKR_le : KR ≤ K := by
    have := le_trans (le_max_left KR Kω) (le_max_right (max Kp Kv) (max KR Kω))
    linarith
  have hKω_le : Kω ≤ K := by
    have := le_trans (le_max_right KR Kω) (le_max_right (max Kp Kv) (max KR Kω))
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (euclideanNorm_posError_le_sqrt_lyapV1 hM1 _ _).trans
      ((mul_le_mul hKp_le hsqrt_V1 (Real.sqrt_nonneg _) hK_pos.le).trans hK_bound)
  · exact (euclideanNorm_velError_le_sqrt_lyapV1 hM1 _ _).trans
      ((mul_le_mul hKv_le hsqrt_V1 (Real.sqrt_nonneg _) hK_pos.le).trans hK_bound)
  · exact (euclideanNorm_rotError_le_sqrt_lyapV2 hM21 hRd_SO hR_SO hkR.le _ _).trans
      ((mul_le_mul hKR_le hsqrt_V2 (Real.sqrt_nonneg _) hK_pos.le).trans hK_bound)
  · exact (euclideanNorm_angVelError_le_sqrt_lyapV2 hM21 hRd_SO hR_SO hkR.le _ _).trans
      ((mul_le_mul hKω_le hsqrt_V2 (Real.sqrt_nonneg _) hK_pos.le).trans hK_bound)

/-! ### 2. Maximizer Time, Printed-Formula Erratum, and Uniform Bounds -/

/-- Analytical maximizer time $t_m(x, y) \ge 0$ of $t \mapsto \mathcal{L}(x, y, t)$ on
$[0, \infty)$ (repaired formula with positive denominator $\beta - \alpha_0 / 2$ in the
$\alpha_0 / 2 \neq \beta$ branch). -/
noncomputable def maximizerTime (β α₀ α₂ x y : ℝ) : ℝ :=
  if α₀ / 2 ≠ β ∧ 0 < y ∧ 0 < α₂ then
    max ((1 / (β - α₀ / 2)) *
      Real.log ((α₂ * β * Real.sqrt y / (2 * β - α₀)) /
        ((α₀ / 2) * Real.sqrt (x + y) + α₀ * α₂ * Real.sqrt y / (2 * (2 * β - α₀))))) 0
  else if α₀ / 2 = β ∧ 0 < y ∧ 0 < α₂ then
    max (2 * (α₂ * Real.sqrt y - α₀ * Real.sqrt (x + y)) / (α₀ * α₂ * Real.sqrt y)) 0
  else 0

theorem maximizerTime_def (β α₀ α₂ x y : ℝ) :
    maximizerTime β α₀ α₂ x y =
      if α₀ / 2 ≠ β ∧ 0 < y ∧ 0 < α₂ then
        max ((1 / (β - α₀ / 2)) *
          Real.log ((α₂ * β * Real.sqrt y / (2 * β - α₀)) /
            ((α₀ / 2) * Real.sqrt (x + y) + α₀ * α₂ * Real.sqrt y / (2 * (2 * β - α₀))))) 0
      else if α₀ / 2 = β ∧ 0 < y ∧ 0 < α₂ then
        max (2 * (α₂ * Real.sqrt y - α₀ * Real.sqrt (x + y)) / (α₀ * α₂ * Real.sqrt y)) 0
      else 0 := by rfl

/-- Nonnegativity of the maximizer time $t_m(x, y) \ge 0$. -/
theorem maximizerTime_nonneg (β α₀ α₂ x y : ℝ) : 0 ≤ maximizerTime β α₀ α₂ x y := by
  rw [maximizerTime_def]
  split_ifs
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_rfl

/-- Verbatim printed maximizer-time formula with the erroneous prefactor
$\frac{1}{\alpha_0 / 2 - \beta}$ in the $\alpha_0 / 2 \neq \beta$ branch. -/
noncomputable def maximizerTimePrinted (β α₀ α₂ x y : ℝ) : ℝ :=
  if α₀ / 2 ≠ β ∧ 0 < y then
    max ((1 / (α₀ / 2 - β)) *
      Real.log ((α₂ * β * Real.sqrt y / (2 * β - α₀)) /
        ((α₀ / 2) * Real.sqrt (x + y) + α₀ * α₂ * Real.sqrt y / (2 * (2 * β - α₀))))) 0
  else if α₀ / 2 = β ∧ 0 < y then
    max (2 * (α₂ * Real.sqrt y - α₀ * Real.sqrt (x + y)) / (α₀ * α₂ * Real.sqrt y)) 0
  else 0

theorem maximizerTimePrinted_def (β α₀ α₂ x y : ℝ) :
    maximizerTimePrinted β α₀ α₂ x y =
      if α₀ / 2 ≠ β ∧ 0 < y then
        max ((1 / (α₀ / 2 - β)) *
          Real.log ((α₂ * β * Real.sqrt y / (2 * β - α₀)) /
            ((α₀ / 2) * Real.sqrt (x + y) + α₀ * α₂ * Real.sqrt y / (2 * (2 * β - α₀))))) 0
      else if α₀ / 2 = β ∧ 0 < y then
        max (2 * (α₂ * Real.sqrt y - α₀ * Real.sqrt (x + y)) / (α₀ * α₂ * Real.sqrt y)) 0
      else 0 := by rfl

private lemma lyapBoundL_eq_exp_mul_eqCase {β α₀ α₁ α₂ x y : ℝ} (hEq : α₀ / 2 = β) (t : ℝ) :
    lyapBoundL β α₀ α₁ α₂ x y t =
      Real.exp (α₁ * Real.sqrt y / (2 * β)) *
        ((Real.sqrt (x + y) + (α₂ * Real.sqrt y / 2) * t) * Real.exp (-(α₀ / 2) * t)) := by
  rw [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def,
    integral_exp_mul_eq_of_eq (sub_eq_zero.mpr hEq)]
  ring

private lemma lyapBoundL_eq_exp_mul_neCase {β α₀ α₁ α₂ x y : ℝ} (hNe : α₀ / 2 ≠ β) (t : ℝ) :
    lyapBoundL β α₀ α₁ α₂ x y t =
      Real.exp (α₁ * Real.sqrt y / (2 * β)) *
        ((Real.sqrt (x + y) + α₂ * Real.sqrt y / (2 * β - α₀)) * Real.exp (-(α₀ / 2) * t) -
          (α₂ * Real.sqrt y / (2 * β - α₀)) * Real.exp (-β * t)) := by
  have hr : α₀ / 2 - β ≠ 0 := sub_ne_zero.mpr hNe
  have h2 : 2 * β - α₀ ≠ 0 := by intro h; apply hNe; linarith
  rw [lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def, integral_exp_mul_eq_of_ne hr]
  have hexp : Real.exp (-(α₀ / 2) * t) * Real.exp ((α₀ / 2 - β) * t) = Real.exp (-β * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : Real.exp (-(α₀ / 2) * t) * ((Real.exp ((α₀ / 2 - β) * t) - 1) / (α₀ / 2 - β)) =
      (Real.exp (-(α₀ / 2) * t) - Real.exp (-β * t)) / (β - α₀ / 2) := by
    have hsub : Real.exp (-(α₀ / 2) * t) * (Real.exp ((α₀ / 2 - β) * t) - 1) =
        Real.exp (-β * t) - Real.exp (-(α₀ / 2) * t) := by
      rw [mul_sub, mul_one, hexp]
    rw [mul_div_assoc', hsub]
    have hneg : α₀ / 2 - β = -(β - α₀ / 2) := by ring
    rw [hneg, div_neg]
    ring
  rw [mul_assoc (Real.exp (α₁ * Real.sqrt y / (2 * β)) * (α₂ * Real.sqrt y / 2)), hmul]
  field_simp [h2]
  ring

private lemma hasDerivAt_eqCase (A B α₀ : ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ (A + B * u) * Real.exp (-(α₀ / 2) * u))
      ((B - (α₀ / 2) * (A + B * t)) * Real.exp (-(α₀ / 2) * t)) t := by
  have h1 : HasDerivAt (fun u ↦ A + B * u) B t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul B).const_add A
  have h2 : HasDerivAt (fun u ↦ Real.exp (-(α₀ / 2) * u))
      (Real.exp (-(α₀ / 2) * t) * -(α₀ / 2)) t := by
    have hlin : HasDerivAt (fun u ↦ -(α₀ / 2) * u) (-(α₀ / 2)) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-(α₀ / 2))
    exact hlin.exp
  refine (h1.mul h2).congr_deriv ?_
  ring

private lemma hasDerivAt_neCase (C₁ C₂ α₀ β : ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ C₁ * Real.exp (-(α₀ / 2) * u) - C₂ * Real.exp (-β * u))
      (Real.exp (-β * t) * (β * C₂ - (α₀ / 2) * C₁ * Real.exp ((β - α₀ / 2) * t))) t := by
  have h1 : HasDerivAt (fun u ↦ C₁ * Real.exp (-(α₀ / 2) * u))
      (C₁ * (Real.exp (-(α₀ / 2) * t) * -(α₀ / 2))) t := by
    have hlin : HasDerivAt (fun u ↦ -(α₀ / 2) * u) (-(α₀ / 2)) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-(α₀ / 2))
    exact hlin.exp.const_mul C₁
  have h2 : HasDerivAt (fun u ↦ C₂ * Real.exp (-β * u))
      (C₂ * (Real.exp (-β * t) * (-β))) t := by
    have hlin : HasDerivAt (fun u ↦ -β * u) (-β) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-β)
    exact hlin.exp.const_mul C₂
  refine (h1.sub h2).congr_deriv ?_
  have hexp : Real.exp (-β * t) * Real.exp ((β - α₀ / 2) * t) = Real.exp (-(α₀ / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc C₁ * (Real.exp (-(α₀ / 2) * t) * -(α₀ / 2)) - C₂ * (Real.exp (-β * t) * -β)
      = β * C₂ * Real.exp (-β * t) - (α₀ / 2) * C₁ * Real.exp (-(α₀ / 2) * t) := by ring
    _ = β * C₂ * Real.exp (-β * t) -
          (α₀ / 2) * C₁ * (Real.exp (-β * t) * Real.exp ((β - α₀ / 2) * t)) := by rw [hexp]
    _ = Real.exp (-β * t) * (β * C₂ - (α₀ / 2) * C₁ * Real.exp ((β - α₀ / 2) * t)) := by ring

private lemma maximizerTime_neCase_le {β α₀ α₂ x y t : ℝ} (hα₀ : 0 < α₀) (hLt : α₀ / 2 < β)
    (hα₂ : 0 < α₂) (hy : 0 < y) (ht : 0 ≤ t) :
    let C₂ := α₂ * Real.sqrt y / (2 * β - α₀)
    let C₁ := Real.sqrt (x + y) + C₂
    let f := fun u ↦ C₁ * Real.exp (-(α₀ / 2) * u) - C₂ * Real.exp (-β * u)
    let t₀ := (1 / (β - α₀ / 2)) *
      Real.log ((α₂ * β * Real.sqrt y / (2 * β - α₀)) /
        ((α₀ / 2) * Real.sqrt (x + y) + α₀ * α₂ * Real.sqrt y / (2 * (2 * β - α₀))))
    f t ≤ f (max t₀ 0) := by
  intro C₂ C₁ f t₀
  have hd : 0 < β - α₀ / 2 := sub_pos.mpr hLt
  have h2d : 0 < 2 * β - α₀ := by linarith
  have hβ : 0 < β := by linarith
  have hsqy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hC₂ : 0 < C₂ := div_pos (mul_pos hα₂ hsqy) h2d
  have hC₁ : 0 < C₁ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hC₂
  set P := α₂ * β * Real.sqrt y / (2 * β - α₀)
  set Q := (α₀ / 2) * Real.sqrt (x + y) + α₀ * α₂ * Real.sqrt y / (2 * (2 * β - α₀))
  have hP_eq : P = β * C₂ := by dsimp only [P, C₂]; ring
  have hQ_eq : Q = (α₀ / 2) * C₁ := by
    dsimp only [Q, C₁, C₂]; have h2d_ne : 2 * β - α₀ ≠ 0 := h2d.ne'; field_simp
  have hP_pos : 0 < P := by rw [hP_eq]; exact mul_pos hβ hC₂
  have hQ_pos : 0 < Q := by rw [hQ_eq]; exact mul_pos (half_pos hα₀) hC₁
  have hexp_t₀ : Real.exp ((β - α₀ / 2) * t₀) = P / Q := by
    have hmul : (β - α₀ / 2) * t₀ = Real.log (P / Q) := by
      dsimp only [t₀, P, Q]; rw [one_div, mul_inv_cancel_left₀ hd.ne']
    rw [hmul, Real.exp_log (div_pos hP_pos hQ_pos)]
  have hderiv : ∀ u, deriv f u =
      Real.exp (-β * u) * (Q * (Real.exp ((β - α₀ / 2) * t₀) - Real.exp ((β - α₀ / 2) * u))) := by
    intro u
    rw [(hasDerivAt_neCase C₁ C₂ α₀ β u).deriv, hexp_t₀, ← hP_eq, ← hQ_eq]
    have hQ_ne : Q ≠ 0 := hQ_pos.ne'
    field_simp
  have hdiff : Differentiable ℝ f := fun u ↦ (hasDerivAt_neCase C₁ C₂ α₀ β u).differentiableAt
  have hmono : MonotoneOn f (Set.Iic t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic t₀) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun u hu ↦ ?_
    rw [interior_Iic] at hu
    rw [hderiv u]
    have hle : Real.exp ((β - α₀ / 2) * u) ≤ Real.exp ((β - α₀ / 2) * t₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.le hd.le)
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hQ_pos.le (sub_nonneg.mpr hle))
  have hanti : AntitoneOn f (Set.Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [hderiv u]
    have hle : Real.exp ((β - α₀ / 2) * t₀) ≤ Real.exp ((β - α₀ / 2) * u) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.le hd.le)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (sub_nonpos.mpr hle))
  by_cases ht₀ : t₀ ≤ 0
  · rw [max_eq_right ht₀]
    exact hanti ht₀ (ht₀.trans ht) ht
  · push Not at ht₀
    rw [max_eq_left ht₀.le]
    rcases le_total t t₀ with hle | hge
    · exact hmono hle le_rfl hle
    · exact hanti le_rfl hge hge

private lemma maximizerTime_eqCase_le {α₀ α₂ x y t : ℝ} (hα₀ : 0 < α₀) (hα₂ : 0 < α₂)
    (hy : 0 < y) (ht : 0 ≤ t) :
    let A := Real.sqrt (x + y)
    let B := α₂ * Real.sqrt y / 2
    let f := fun u ↦ (A + B * u) * Real.exp (-(α₀ / 2) * u)
    let t₀ := 2 * (α₂ * Real.sqrt y - α₀ * Real.sqrt (x + y)) / (α₀ * α₂ * Real.sqrt y)
    f t ≤ f (max t₀ 0) := by
  intro A B f t₀
  have hsqy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hB : 0 < B := div_pos (mul_pos hα₂ hsqy) zero_lt_two
  have hden : 0 < α₀ * α₂ * Real.sqrt y := by positivity
  have hderiv : ∀ u, deriv f u =
      ((α₀ / 2) * B * (t₀ - u)) * Real.exp (-(α₀ / 2) * u) := by
    intro u
    rw [(hasDerivAt_eqCase A B α₀ u).deriv]
    congr 1
    dsimp only [A, B, t₀]
    field_simp [hden.ne']
    ring
  have hdiff : Differentiable ℝ f := fun u ↦ (hasDerivAt_eqCase A B α₀ u).differentiableAt
  have hmono : MonotoneOn f (Set.Iic t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic t₀) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun u hu ↦ ?_
    rw [interior_Iic] at hu
    rw [hderiv u]
    have h1 : 0 ≤ (α₀ / 2) * B * (t₀ - u) := by
      have : 0 ≤ t₀ - u := sub_nonneg.mpr hu.le
      positivity
    exact mul_nonneg h1 (Real.exp_pos _).le
  have hanti : AntitoneOn f (Set.Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun u hu ↦ ?_
    rw [interior_Ici] at hu
    rw [hderiv u]
    have h1 : (α₀ / 2) * B * (t₀ - u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu.le)
    exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
  by_cases ht₀ : t₀ ≤ 0
  · rw [max_eq_right ht₀]
    exact hanti ht₀ (ht₀.trans ht) ht
  · push Not at ht₀
    rw [max_eq_left ht₀.le]
    rcases le_total t t₀ with hle | hge
    · exact hmono hle le_rfl hle
    · exact hanti le_rfl hge hge

/-- Whenever $\alpha_0 > 0$, $\alpha_0 / 2 < \beta$, $\alpha_2 > 0$, $y > 0$, and
$\alpha_0 \sqrt{x + y} < \alpha_2 \sqrt{y}$, the verbatim printed formula evaluates to $0$ while
the true maximizer is strictly positive and yields a strictly larger value of $\mathcal{L}$. -/
theorem maximizerTimePrinted_lt_of_params {β α₀ α₁ α₂ x y : ℝ} (hα₀ : 0 < α₀)
    (hLt : α₀ / 2 < β) (hα₂ : 0 < α₂) (hy : 0 < y)
    (hgrow : α₀ * Real.sqrt (x + y) < α₂ * Real.sqrt y) :
    maximizerTimePrinted β α₀ α₂ x y = 0 ∧
      0 < maximizerTime β α₀ α₂ x y ∧
      lyapBoundL β α₀ α₁ α₂ x y (maximizerTimePrinted β α₀ α₂ x y) <
        lyapBoundL β α₀ α₁ α₂ x y (maximizerTime β α₀ α₂ x y) := by
  have hNe : α₀ / 2 ≠ β := ne_of_lt hLt
  have hd : 0 < β - α₀ / 2 := sub_pos.mpr hLt
  have h2d : 0 < 2 * β - α₀ := by linarith
  have hβ : 0 < β := by linarith
  have hsqy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  set C₂ := α₂ * Real.sqrt y / (2 * β - α₀)
  set C₁ := Real.sqrt (x + y) + C₂
  have hC₂ : 0 < C₂ := div_pos (mul_pos hα₂ hsqy) h2d
  have hC₁ : 0 < C₁ := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hC₂
  set P := α₂ * β * Real.sqrt y / (2 * β - α₀)
  set Q := (α₀ / 2) * Real.sqrt (x + y) + α₀ * α₂ * Real.sqrt y / (2 * (2 * β - α₀))
  have hP_eq : P = β * C₂ := by dsimp only [P, C₂]; ring
  have hQ_eq : Q = (α₀ / 2) * C₁ := by
    dsimp only [Q, C₁, C₂]; have h2d_ne : 2 * β - α₀ ≠ 0 := h2d.ne'; field_simp
  have hP_pos : 0 < P := by rw [hP_eq]; exact mul_pos hβ hC₂
  have hQ_pos : 0 < Q := by rw [hQ_eq]; exact mul_pos (half_pos hα₀) hC₁
  have hPQ : Q < P := by
    have hdiff : P - Q = (α₂ * Real.sqrt y - α₀ * Real.sqrt (x + y)) / 2 := by
      have h2d_ne : 2 * β - α₀ ≠ 0 := h2d.ne'
      apply mul_left_cancel₀ h2d_ne
      dsimp only [P, Q]
      rw [mul_sub, mul_add, mul_div_cancel₀ _ h2d_ne]
      have hdiv : (2 * β - α₀) * (α₀ * α₂ * Real.sqrt y / (2 * (2 * β - α₀))) =
          α₀ * α₂ * Real.sqrt y / 2 := by
        rw [← mul_div_assoc, mul_comm (2 * β - α₀), mul_div_mul_right _ _ h2d_ne]
      rw [hdiv]
      ring
    linarith
  have hlog : 0 < Real.log (P / Q) := Real.log_pos ((one_lt_div hQ_pos).mpr hPQ)
  set t₀ := (1 / (β - α₀ / 2)) * Real.log (P / Q)
  have ht₀_pos : 0 < t₀ := mul_pos (one_div_pos.mpr hd) hlog
  have hprint_eq : maximizerTimePrinted β α₀ α₂ x y = 0 := by
    rw [maximizerTimePrinted_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hNe, hy⟩ h]
    refine max_eq_right ?_
    have hneg : 1 / (α₀ / 2 - β) < 0 := one_div_neg.mpr (sub_neg.mpr hLt)
    exact (mul_neg_of_neg_of_pos hneg hlog).le
  have htrue_eq : maximizerTime β α₀ α₂ x y = t₀ := by
    rw [maximizerTime_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hNe, hy, hα₂⟩ h]
    exact max_eq_left ht₀_pos.le
  refine ⟨hprint_eq, by rw [htrue_eq]; exact ht₀_pos, ?_⟩
  rw [hprint_eq, htrue_eq, lyapBoundL_eq_exp_mul_neCase hNe, lyapBoundL_eq_exp_mul_neCase hNe]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  set f : ℝ → ℝ := fun u ↦ C₁ * Real.exp (-(α₀ / 2) * u) - C₂ * Real.exp (-β * u)
  have hexp_t₀ : Real.exp ((β - α₀ / 2) * t₀) = P / Q := by
    have hmul : (β - α₀ / 2) * t₀ = Real.log (P / Q) := by
      dsimp only [t₀]; rw [one_div, mul_inv_cancel_left₀ hd.ne']
    rw [hmul, Real.exp_log (div_pos hP_pos hQ_pos)]
  have hdiff : Differentiable ℝ f := fun u ↦ (hasDerivAt_neCase C₁ C₂ α₀ β u).differentiableAt
  have hstrict : StrictMonoOn f (Set.Icc 0 t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₀) hdiff.continuous.continuousOn fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [(hasDerivAt_neCase C₁ C₂ α₀ β u).deriv, ← hP_eq, ← hQ_eq]
    have hlt_exp : Real.exp ((β - α₀ / 2) * u) < Real.exp ((β - α₀ / 2) * t₀) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hu.2 hd)
    rw [hexp_t₀] at hlt_exp
    have hmul_lt : Q * Real.exp ((β - α₀ / 2) * u) < P := by
      have := mul_lt_mul_of_pos_left hlt_exp hQ_pos
      rwa [mul_div_cancel₀ _ hQ_pos.ne'] at this
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr hmul_lt)
  exact hstrict ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos

/-- Concrete counterexample showing that the printed formula `maximizerTimePrinted` fails to
attain the maximum of $\mathcal{L}$ on $[0, \infty)$ under valid parameters
($\beta = 2$, $\alpha_0 = 1$, $\alpha_1 = 0$, $\alpha_2 = 4$, $x = 0$, $y = 1$). -/
theorem maximizerTimePrinted_counterexample :
    ∃ β α₀ α₁ α₂ x y : ℝ,
      0 < α₀ ∧ 0 < β ∧ α₀ / 2 < β ∧ 0 ≤ α₁ ∧ 0 < α₂ ∧ 0 ≤ x ∧ 0 < y ∧
      maximizerTimePrinted β α₀ α₂ x y = 0 ∧
      0 < maximizerTime β α₀ α₂ x y ∧
      lyapBoundL β α₀ α₁ α₂ x y (maximizerTimePrinted β α₀ α₂ x y) <
        lyapBoundL β α₀ α₁ α₂ x y (maximizerTime β α₀ α₂ x y) := by
  refine ⟨2, 1, 0, 4, 0, 1, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, le_rfl,
    by norm_num, ?_⟩
  exact maximizerTimePrinted_lt_of_params (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Genuine physical-parameter counterexample showing that there exist positive quadrotor mass,
gains, positive definite inertia matrix, admissible coupling constants $c_1, c_2$, attitude bound
$\overline{\Psi} \in (0, 2)$, acceleration bound $a_{\max}$, and nonnegative initial Lyapunov
values $(x, y)$ such that the printed formula `maximizerTimePrinted` strictly underestimates
the maximum of $\mathcal{L}$. -/
theorem maximizerTimePrinted_counterexample_physical :
    ∃ (m kp kv kR kω c1 c2 Ψbar x y : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (aMax : Fin 3 → ℝ),
      0 < m ∧ 0 < kp ∧ 0 < kv ∧ 0 < kR ∧ 0 < kω ∧ J.PosDef ∧
      Ψbar ∈ Set.Ioo 0 2 ∧ validLyapC1 m kp kv c1 ∧ validLyapC2 J kR kω c2 ∧
      0 ≤ x ∧ 0 < y ∧
      let β := lyapBeta J kR kω c2 Ψbar
      let α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
      let α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
      let α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
      α₀ / 2 < β ∧
      maximizerTimePrinted β α₀ α₂ x y = 0 ∧
      0 < maximizerTime β α₀ α₂ x y ∧
      lyapBoundL β α₀ α₁ α₂ x y (maximizerTimePrinted β α₀ α₂ x y) <
        lyapBoundL β α₀ α₁ α₂ x y (maximizerTime β α₀ α₂ x y) := by
  let J : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hJ : J.PosDef := Matrix.PosDef.one
  have hΨbar : (1 : ℝ) ∈ Set.Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c2, hc2⟩ := exists_validLyapC2 hJ (kR := 1) (kω := 1) zero_lt_one zero_lt_one
  set β := lyapBeta J 1 1 c2 1
  have hβ_pos : 0 < β := lyapBeta_pos hJ zero_lt_one zero_lt_one hΨbar hc2
  set kv := β / 2
  have hkv : 0 < kv := half_pos hβ_pos
  obtain ⟨c1, hc1⟩ := exists_validLyapC1 (m := 1) (kp := 1) zero_lt_one zero_lt_one hkv
  have hM1 := posDef_lyapMatM1 zero_lt_one hc1
  have hW1 := posDef_lyapMatW1 zero_lt_one zero_lt_one hkv hc1
  have hM21 := posDef_lyapMatM21 hJ zero_lt_one hc2
  set α₀ := lyapAlpha0 1 1 kv c1 J 1 1 c2 1
  have hα₀_pos : 0 < α₀ := lyapAlpha0_pos zero_lt_one zero_lt_one hkv zero_lt_one zero_lt_one hJ
    hΨbar hc1 hc2
  have he1_dot : e1Vec ⬝ᵥ e1Vec = 1 := by
    rw [← euclideanNorm_sq, euclideanNorm_e1Vec]; norm_num
  have hα₀_lt : α₀ / 2 < β := by
    have hconj := minEigenvalue_conj_mul_posDefSqrt_sq_le hM1 hW1 (stackVec6 0 e1Vec)
    rw [← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hM1,
      ← dotProduct_mulVec_eq_euclideanNorm_posDefSqrt_sq hW1] at hconj
    have hqM1 : stackVec6 0 e1Vec ⬝ᵥ (lyapMatM1 1 1 c1 *ᵥ stackVec6 0 e1Vec) = (1 / 2 : ℝ) := by
      rw [lyapMatM1_def, Matrix.smul_mulVec, dotProduct_smul, dotProduct_blockMat6_stackVec6]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero, dotProduct_zero,
        zero_dotProduct, dotProduct_smul, smul_eq_mul, he1_dot]
      norm_num
    have hqW1 : stackVec6 0 e1Vec ⬝ᵥ (lyapMatW1 1 1 kv c1 *ᵥ stackVec6 0 e1Vec) = kv - c1 := by
      rw [lyapMatW1_def, dotProduct_blockMat6_stackVec6]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero, dotProduct_zero,
        zero_dotProduct, dotProduct_smul, smul_eq_mul, he1_dot]
      ring
    rw [hqM1, hqW1] at hconj
    have hc1_pos : 0 < c1 := (validLyapC1_iff.mp hc1).1
    have hα₀_le : α₀ ≤ minEigenvalue
        (posDefInvSqrt (lyapMatM1 1 1 c1) * lyapMatW1 1 1 kv c1 *
          posDefInvSqrt (lyapMatM1 1 1 c1)) := by
      dsimp only [α₀]; rw [lyapAlpha0_def]; exact min_le_left _ _
    dsimp only [kv] at hconj
    linarith
  have he1_ne : e1Vec ≠ 0 := by
    intro h
    have h1 := euclideanNorm_e1Vec
    rw [h, euclideanNorm_zero] at h1
    norm_num at h1
  set baseα₂ := lyapAlpha2 1 1 c1 J 1 c2 1 e1Vec
  have hbase_pos : 0 < baseα₂ := lyapAlpha2_pos zero_lt_one hM1 hM21 hΨbar.2 he1_ne
  set s : ℝ := α₀ / baseα₂ + 1
  have hs_pos : 0 < s := by positivity
  set aMax : Fin 3 → ℝ := s • e1Vec
  have hα₂_eq : lyapAlpha2 1 1 c1 J 1 c2 1 aMax = s * baseα₂ := by
    dsimp only [aMax, baseα₂]
    rw [lyapAlpha2_def, lyapAlpha2_def, euclideanNorm_smul, abs_of_pos hs_pos, euclideanNorm_e1Vec]
    ring
  have hα₂_gt : α₀ < lyapAlpha2 1 1 c1 J 1 c2 1 aMax := by
    rw [hα₂_eq]
    have : s * baseα₂ = α₀ + baseα₂ := by dsimp only [s]; field_simp [hbase_pos.ne']
    linarith
  refine ⟨1, 1, kv, 1, 1, c1, c2, 1, 0, 1, J, aMax, zero_lt_one, zero_lt_one, hkv, zero_lt_one,
    zero_lt_one, hJ, hΨbar, hc1, hc2, le_rfl, zero_lt_one, hα₀_lt, ?_⟩
  exact maximizerTimePrinted_lt_of_params hα₀_pos hα₀_lt (hα₀_pos.trans hα₂_gt) zero_lt_one
    (by simpa using hα₂_gt)

/-- Uniform Lyapunov bound $\mathcal{L}_u(x, y) = \mathcal{L}(x, y, t_m(x, y))$. -/
noncomputable def uniformLyapunovBound (β α₀ α₁ α₂ x y : ℝ) : ℝ :=
  lyapBoundL β α₀ α₁ α₂ x y (maximizerTime β α₀ α₂ x y)

theorem uniformLyapunovBound_def (β α₀ α₁ α₂ x y : ℝ) :
    uniformLyapunovBound β α₀ α₁ α₂ x y =
      lyapBoundL β α₀ α₁ α₂ x y (maximizerTime β α₀ α₂ x y) := by rfl

/-- Optimality of $t_m(x, y)$: $\mathcal{L}(x, y, t) \le \mathcal{L}_u(x, y)$ for all $t \ge 0$
whenever $\alpha_0 > 0$, $\alpha_0 / 2 \le \beta$, and $\alpha_2 \ge 0$. -/
theorem lyapBoundL_le_uniformLyapunovBound {β α₀ α₁ α₂ x y t : ℝ} (hα₀ : 0 < α₀)
    (hα₀β : α₀ / 2 ≤ β) (hα₂ : 0 ≤ α₂) (ht : 0 ≤ t) :
    lyapBoundL β α₀ α₁ α₂ x y t ≤ uniformLyapunovBound β α₀ α₁ α₂ x y := by
  rw [uniformLyapunovBound_def]
  by_cases hpos : 0 < y ∧ 0 < α₂
  · rcases hpos with ⟨hy, hα₂_pos⟩
    rcases lt_or_eq_of_le hα₀β with hLt | hEq
    · have hNe : α₀ / 2 ≠ β := ne_of_lt hLt
      rw [maximizerTime_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hNe, hy, hα₂_pos⟩ h,
        lyapBoundL_eq_exp_mul_neCase hNe, lyapBoundL_eq_exp_mul_neCase hNe]
      exact mul_le_mul_of_nonneg_left
        (maximizerTime_neCase_le hα₀ hLt hα₂_pos hy ht) (Real.exp_pos _).le
    · rw [maximizerTime_def, ite_eq_right_iff.mpr fun h ↦ absurd hEq h.1,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hEq, hy, hα₂_pos⟩ h,
        lyapBoundL_eq_exp_mul_eqCase hEq, lyapBoundL_eq_exp_mul_eqCase hEq]
      exact mul_le_mul_of_nonneg_left
        (maximizerTime_eqCase_le hα₀ hα₂_pos hy ht) (Real.exp_pos _).le
  · have htm : maximizerTime β α₀ α₂ x y = 0 := by
      rw [maximizerTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hpos,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hpos]
    rw [htm, lyapBoundL_at_zero, lyapBoundL_def, lyapBoundL1_def, lyapBoundL2_def]
    have hL2 : α₂ * Real.sqrt y = 0 := by
      by_cases hy : 0 < y
      · have hα₂_zero : α₂ = 0 := le_antisymm (not_lt.mp fun h ↦ hpos ⟨hy, h⟩) hα₂
        simp [hα₂_zero]
      · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hy), mul_zero]
    rw [hL2, zero_div, mul_zero, zero_mul, zero_mul, add_zero]
    have hexp : Real.exp (-(α₀ / 2) * t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (α₁ * Real.sqrt y / (2 * β)) * Real.sqrt (x + y) * Real.exp (-(α₀ / 2) * t)
        ≤ Real.exp (α₁ * Real.sqrt y / (2 * β)) * Real.sqrt (x + y) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = Real.exp (α₁ * Real.sqrt y / (2 * β)) * Real.sqrt (x + y) := mul_one _

/-- Characterization of $\mathcal{L}_u(x, y)$ as the maximum of $t \mapsto \mathcal{L}(x, y, t)$
over $[0, \infty)$. -/
theorem isGreatest_lyapBoundL_Ici {β α₀ α₁ α₂ x y : ℝ} (hα₀ : 0 < α₀) (hα₀β : α₀ / 2 ≤ β)
    (hα₂ : 0 ≤ α₂) :
    IsGreatest ((fun t ↦ lyapBoundL β α₀ α₁ α₂ x y t) '' Set.Ici 0)
      (uniformLyapunovBound β α₀ α₁ α₂ x y) := by
  refine ⟨⟨maximizerTime β α₀ α₂ x y, maximizerTime_nonneg β α₀ α₂ x y, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact lyapBoundL_le_uniformLyapunovBound hα₀ hα₀β hα₂ ht

/-- Nonnegativity of $\mathcal{L}_u(x, y)$ whenever $\alpha_2 \ge 0$. -/
theorem uniformLyapunovBound_nonneg {β α₀ α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (x y : ℝ) :
    0 ≤ uniformLyapunovBound β α₀ α₁ α₂ x y :=
  lyapBoundL_nonneg hα₂ x y (maximizerTime_nonneg β α₀ α₂ x y)

/-- Monotonicity of $\mathcal{L}_u(x, y)$ in both arguments whenever $\alpha_0 > 0$, $\beta > 0$,
$\alpha_0 / 2 \le \beta$, and $\alpha_1, \alpha_2 \ge 0$. -/
theorem uniformLyapunovBound_mono {β α₀ α₁ α₂ x₁ x₂ y₁ y₂ : ℝ} (hα₀ : 0 < α₀) (hβ : 0 < β)
    (hα₀β : α₀ / 2 ≤ β) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    uniformLyapunovBound β α₀ α₁ α₂ x₁ y₁ ≤ uniformLyapunovBound β α₀ α₁ α₂ x₂ y₂ :=
  (lyapBoundL_mono hβ hα₁ hα₂ hx hy (maximizerTime_nonneg β α₀ α₂ x₁ y₁)).trans
    (lyapBoundL_le_uniformLyapunovBound hα₀ hα₀β hα₂ (maximizerTime_nonneg β α₀ α₂ x₁ y₁))

/-- Reduction of $\mathcal{L}_u(x, 0) = \sqrt{x}$ when $y = 0$. -/
@[simp] theorem uniformLyapunovBound_zero_right (β α₀ α₁ α₂ x : ℝ) :
    uniformLyapunovBound β α₀ α₁ α₂ x 0 = Real.sqrt x := by
  have htm : maximizerTime β α₀ α₂ x 0 = 0 := by
    rw [maximizerTime_def]
    simp
  rw [uniformLyapunovBound_def, htm, lyapBoundL_zero_right]
  simp

/-- Uniform upper bound $\sqrt{V(t)} \le \mathcal{L}_u(V_1(0), V_2(0))$ along any closed-loop
trajectory satisfying the stability hypotheses. -/
theorem sqrt_lyapV_le_uniformLyapunovBound {m g kp kv kR kω c1 c2 αψ Ψbar : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ} {I : Set ℝ} [OrdConnected I]
    (h0 : (0 : ℝ) ∈ I) (hI_nonneg : ∀ t ∈ I, 0 ≤ t)
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    {p v pd pd1 pd2 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ}
    {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : quadrotorODE m g J I p v R ω (fun t ↦ thrustControl (Fd t) (R t))
      (fun t ↦ torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t)))
    (hFd_def : ∀ t ∈ I, Fd t =
      desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t))
    (hFd_wd : ∀ t ∈ I, forceWellDefined (Fd t))
    (hRd_def : ∀ t ∈ I, Rd t = desiredAttitude (Fd t))
    (hpd : ∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t)
    (hpd1 : ∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t)
    (hRd_deriv : ∀ t ∈ I, ∀ i j,
      HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hωd_deriv : ∀ t ∈ I, HasDerivWithinAt ωd (ωd_dot t) I t)
    (hAcc : ∀ t ∈ I, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hΨ0 : configError (Rd 0) (R 0) ≤ αψ * Ψbar)
    (heω0 : (1 / 2 : ℝ) * (angVelError (Rd 0) (R 0) (ωd 0) (ω 0) ⬝ᵥ
      (J *ᵥ angVelError (Rd 0) (R 0) (ωd 0) (ω 0))) ≤ kR * (1 - αψ) * Ψbar) :
    let β := lyapBeta J kR kω c2 Ψbar
    let α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
    let α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
    let α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
    let V1 := fun t ↦ lyapV1 m kp c1 (posError (p t) (pd t)) (velError (v t) (pd1 t))
    let V2 := fun t ↦ lyapV2 J kR c2 (Rd t) (R t) (ωd t) (ω t)
    let V := fun t ↦ lyapV m kp c1 J kR c2 (posError (p t) (pd t)) (velError (v t) (pd1 t))
      (Rd t) (R t) (ωd t) (ω t)
    ∀ t ∈ I, Real.sqrt (V t) ≤ uniformLyapunovBound β α₀ α₁ α₂ (V1 0) (V2 0) := by
  intro β α₀ α₁ α₂ V1 V2 V t ht
  have hstab := lyapunov_stability h0 hI_nonneg hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
    hODE hFd_def hFd_wd hRd_def hpd hpd1 hRd_deriv hωd_deriv hAcc hΨ0 heω0
  have hα₀ : 0 < α₀ := lyapAlpha0_pos hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
  have hα₀β : α₀ / 2 ≤ β := lyapAlpha0_div_two_le_lyapBeta m kp kv c1 J kR kω c2 Ψbar
  have hα₂ : 0 ≤ α₂ := lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax
  exact (hstab.2.2.2.2.2.2.2.2 t ht).trans
    (lyapBoundL_le_uniformLyapunovBound hα₀ hα₀β hα₂ (hI_nonneg t ht))

/-- Uniform position-error bound
$\mathcal{L}_p(x, y) = \|[I_3, 0] M_1^{-1/2}\| \mathcal{L}_u(x, y)$. -/
noncomputable def posErrorBound (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
    uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
      (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
      (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
      (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) x y

theorem posErrorBound_def (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) :
    posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x y =
      ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
          (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
          (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
          (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) x y := by rfl

/-- Uniform velocity-error bound
$\mathcal{L}_v(x, y) = \|[0, I_3] M_1^{-1/2}\| \mathcal{L}_u(x, y)$. -/
noncomputable def velErrorBound (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
    uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
      (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
      (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
      (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) x y

theorem velErrorBound_def (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) :
    velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x y =
      ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
          (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
          (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
          (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) x y := by rfl

/-- Uniform feedback-force-error bound
$\mathcal{L}_f(x, y) = \|[k_p I_3, k_v I_3] M_1^{-1/2}\| \mathcal{L}_u(x, y)$. -/
noncomputable def forceErrorBound (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  ‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
    uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
      (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
      (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
      (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) x y

theorem forceErrorBound_def (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) :
    forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x y =
      ‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ *
        uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
          (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
          (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
          (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) x y := by rfl

/-- Nonnegativity of $\mathcal{L}_p(x, y)$ for $m \ge 0$. -/
theorem posErrorBound_nonneg {m : ℝ} (hm : 0 ≤ m) (kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) :
    0 ≤ posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x y := by
  rw [posErrorBound_def]
  exact mul_nonneg (norm_nonneg _)
    (uniformLyapunovBound_nonneg (lyapAlpha2_nonneg hm kp c1 J kR c2 Ψbar aMax) x y)

/-- Nonnegativity of $\mathcal{L}_v(x, y)$ for $m \ge 0$. -/
theorem velErrorBound_nonneg {m : ℝ} (hm : 0 ≤ m) (kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) :
    0 ≤ velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x y := by
  rw [velErrorBound_def]
  exact mul_nonneg (norm_nonneg _)
    (uniformLyapunovBound_nonneg (lyapAlpha2_nonneg hm kp c1 J kR c2 Ψbar aMax) x y)

/-- Nonnegativity of $\mathcal{L}_f(x, y)$ for $m \ge 0$. -/
theorem forceErrorBound_nonneg {m : ℝ} (hm : 0 ≤ m) (kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x y : ℝ) :
    0 ≤ forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x y := by
  rw [forceErrorBound_def]
  exact mul_nonneg (norm_nonneg _)
    (uniformLyapunovBound_nonneg (lyapAlpha2_nonneg hm kp c1 J kR c2 Ψbar aMax) x y)

private lemma uniformLyapunovBound_mono_of_params {m kp kv kR kω c1 c2 Ψbar x₁ x₂ y₁ y₂ : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ}
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2) (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
      (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
      (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
      (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) x₁ y₁ ≤
    uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
      (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
      (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
      (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) x₂ y₂ :=
  uniformLyapunovBound_mono (lyapAlpha0_pos hm hkp hkv hkR hkω hJ hΨbar hc1 hc2)
    (lyapBeta_pos hJ hkR hkω hΨbar hc2)
    (lyapAlpha0_div_two_le_lyapBeta m kp kv c1 J kR kω c2 Ψbar)
    (lyapAlpha1_nonneg m kp kv c1 J kR c2 Ψbar)
    (lyapAlpha2_nonneg hm.le kp c1 J kR c2 Ψbar aMax) hx hy

/-- Monotonicity of $\mathcal{L}_p(x, y)$ in $(x, y)$ under admissible system parameters. -/
theorem posErrorBound_mono {m kp kv kR kω c1 c2 Ψbar x₁ x₂ y₁ y₂ : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ}
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2) (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x₁ y₁ ≤
      posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x₂ y₂ := by
  rw [posErrorBound_def, posErrorBound_def]
  exact mul_le_mul_of_nonneg_left
    (uniformLyapunovBound_mono_of_params hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hx hy)
    (norm_nonneg _)

/-- Monotonicity of $\mathcal{L}_v(x, y)$ in $(x, y)$ under admissible system parameters. -/
theorem velErrorBound_mono {m kp kv kR kω c1 c2 Ψbar x₁ x₂ y₁ y₂ : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ}
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2) (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x₁ y₁ ≤
      velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x₂ y₂ := by
  rw [velErrorBound_def, velErrorBound_def]
  exact mul_le_mul_of_nonneg_left
    (uniformLyapunovBound_mono_of_params hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hx hy)
    (norm_nonneg _)

/-- Monotonicity of $\mathcal{L}_f(x, y)$ in $(x, y)$ under admissible system parameters. -/
theorem forceErrorBound_mono {m kp kv kR kω c1 c2 Ψbar x₁ x₂ y₁ y₂ : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ}
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2) (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x₁ y₁ ≤
      forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x₂ y₂ := by
  rw [forceErrorBound_def, forceErrorBound_def]
  exact mul_le_mul_of_nonneg_left
    (uniformLyapunovBound_mono_of_params hm hkp hkv hkR hkω hJ hΨbar hc1 hc2 hx hy)
    (norm_nonneg _)

/-- Value of $\mathcal{L}_f(x, 0) = \|[k_p I_3, k_v I_3] M_1^{-1/2}\| \sqrt{x}$. -/
@[simp] theorem forceErrorBound_zero_right (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (x : ℝ) :
    forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax x 0 =
      ‖blockRow3x6 (kp • 1) (kv • 1) * posDefInvSqrt (lyapMatM1 m kp c1)‖ * Real.sqrt x := by
  rw [forceErrorBound_def, uniformLyapunovBound_zero_right]

/-- Uniform upper bounds on position error $\|e_p(t)\|$, velocity error $\|e_v(t)\|$, and
feedback-force error $\|k_p e_p(t) + k_v e_v(t)\|$ along any closed-loop trajectory satisfying
the stability hypotheses. -/
theorem uniform_pos_vel_force_bounds {m g kp kv kR kω c1 c2 αψ Ψbar : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ} {I : Set ℝ} [OrdConnected I]
    (h0 : (0 : ℝ) ∈ I) (hI_nonneg : ∀ t ∈ I, 0 ≤ t)
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    {p v pd pd1 pd2 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ}
    {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : quadrotorODE m g J I p v R ω (fun t ↦ thrustControl (Fd t) (R t))
      (fun t ↦ torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t)))
    (hFd_def : ∀ t ∈ I, Fd t =
      desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t))
    (hFd_wd : ∀ t ∈ I, forceWellDefined (Fd t))
    (hRd_def : ∀ t ∈ I, Rd t = desiredAttitude (Fd t))
    (hpd : ∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t)
    (hpd1 : ∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t)
    (hRd_deriv : ∀ t ∈ I, ∀ i j,
      HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hωd_deriv : ∀ t ∈ I, HasDerivWithinAt ωd (ωd_dot t) I t)
    (hAcc : ∀ t ∈ I, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hΨ0 : configError (Rd 0) (R 0) ≤ αψ * Ψbar)
    (heω0 : (1 / 2 : ℝ) * (angVelError (Rd 0) (R 0) (ωd 0) (ω 0) ⬝ᵥ
      (J *ᵥ angVelError (Rd 0) (R 0) (ωd 0) (ω 0))) ≤ kR * (1 - αψ) * Ψbar) :
    let V1_0 := lyapV1 m kp c1 (posError (p 0) (pd 0)) (velError (v 0) (pd1 0))
    let V2_0 := lyapV2 J kR c2 (Rd 0) (R 0) (ωd 0) (ω 0)
    ∀ t ∈ I,
      euclideanNorm (posError (p t) (pd t)) ≤
        posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1_0 V2_0 ∧
      euclideanNorm (velError (v t) (pd1 t)) ≤
        velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1_0 V2_0 ∧
      euclideanNorm (kp • posError (p t) (pd t) + kv • velError (v t) (pd1 t)) ≤
        forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1_0 V2_0 := by
  intro V1_0 V2_0 t ht
  obtain ⟨hM1, _, _, _, hsqrt_V1_le, _⟩ :=
    closedLoop_sqrt_lyapV1_lyapV2_le ht hkp hkR hJ hc1 hc2 hODE hFd_wd hRd_def
  have hsqrt_V1 :
      Real.sqrt (lyapV1 m kp c1 (posError (p t) (pd t)) (velError (v t) (pd1 t))) ≤
        uniformLyapunovBound (lyapBeta J kR kω c2 Ψbar)
          (lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar)
          (lyapAlpha1 m kp kv c1 J kR c2 Ψbar)
          (lyapAlpha2 m kp c1 J kR c2 Ψbar aMax) V1_0 V2_0 :=
    hsqrt_V1_le.trans
      (sqrt_lyapV_le_uniformLyapunovBound h0 hI_nonneg hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
        hODE hFd_def hFd_wd hRd_def hpd hpd1 hRd_deriv hωd_deriv hAcc hΨ0 heω0 t ht)
  refine ⟨?_, ?_, ?_⟩
  · rw [posErrorBound_def]
    exact (euclideanNorm_posError_le_sqrt_lyapV1 hM1 _ _).trans
      (mul_le_mul_of_nonneg_left hsqrt_V1 (norm_nonneg _))
  · rw [velErrorBound_def]
    exact (euclideanNorm_velError_le_sqrt_lyapV1 hM1 _ _).trans
      (mul_le_mul_of_nonneg_left hsqrt_V1 (norm_nonneg _))
  · rw [forceErrorBound_def]
    exact (euclideanNorm_linearComb_le_sqrt_lyapV1 hM1 kp kv _ _).trans
      (mul_le_mul_of_nonneg_left hsqrt_V1 (norm_nonneg _))

/-- Uniform upper bounds on rotational error $\|e_R(t)\|$ and angular-velocity error
$\|e_\omega(t)\|$ via $\mathcal{L}_u(V_1(0), V_2(0))$ along any closed-loop trajectory satisfying
the stability hypotheses. -/
theorem uniform_rot_angVel_bounds {m g kp kv kR kω c1 c2 αψ Ψbar : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {aMax : Fin 3 → ℝ} {I : Set ℝ} [OrdConnected I]
    (h0 : (0 : ℝ) ∈ I) (hI_nonneg : ∀ t ∈ I, 0 ≤ t)
    (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef)
    (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2)
    {p v pd pd1 pd2 Fd ω ωd ωd_dot : ℝ → Fin 3 → ℝ}
    {R Rd : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hODE : quadrotorODE m g J I p v R ω (fun t ↦ thrustControl (Fd t) (R t))
      (fun t ↦ torqueControl J kR kω (Rd t) (R t) (ω t) (ωd t) (ωd_dot t)))
    (hFd_def : ∀ t ∈ I, Fd t =
      desiredForce m g kp kv (posError (p t) (pd t)) (velError (v t) (pd1 t)) (pd2 t))
    (hFd_wd : ∀ t ∈ I, forceWellDefined (Fd t))
    (hRd_def : ∀ t ∈ I, Rd t = desiredAttitude (Fd t))
    (hpd : ∀ t ∈ I, HasDerivWithinAt pd (pd1 t) I t)
    (hpd1 : ∀ t ∈ I, HasDerivWithinAt pd1 (pd2 t) I t)
    (hRd_deriv : ∀ t ∈ I, ∀ i j,
      HasDerivWithinAt (fun s ↦ Rd s i j) ((Rd t * hatMap (ωd t)) i j) I t)
    (hωd_deriv : ∀ t ∈ I, HasDerivWithinAt ωd (ωd_dot t) I t)
    (hAcc : ∀ t ∈ I, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hΨ0 : configError (Rd 0) (R 0) ≤ αψ * Ψbar)
    (heω0 : (1 / 2 : ℝ) * (angVelError (Rd 0) (R 0) (ωd 0) (ω 0) ⬝ᵥ
      (J *ᵥ angVelError (Rd 0) (R 0) (ωd 0) (ω 0))) ≤ kR * (1 - αψ) * Ψbar) :
    let β := lyapBeta J kR kω c2 Ψbar
    let α₀ := lyapAlpha0 m kp kv c1 J kR kω c2 Ψbar
    let α₁ := lyapAlpha1 m kp kv c1 J kR c2 Ψbar
    let α₂ := lyapAlpha2 m kp c1 J kR c2 Ψbar aMax
    let V1_0 := lyapV1 m kp c1 (posError (p 0) (pd 0)) (velError (v 0) (pd1 0))
    let V2_0 := lyapV2 J kR c2 (Rd 0) (R 0) (ωd 0) (ω 0)
    ∀ t ∈ I,
      euclideanNorm (rotError (Rd t) (R t)) ≤
        ‖blockRow3x6 1 0 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
          uniformLyapunovBound β α₀ α₁ α₂ V1_0 V2_0 ∧
      euclideanNorm (angVelError (Rd t) (R t) (ωd t) (ω t)) ≤
        ‖blockRow3x6 0 1 * posDefInvSqrt (lyapMatM21 J kR c2)‖ *
          uniformLyapunovBound β α₀ α₁ α₂ V1_0 V2_0 := by
  intro β α₀ α₁ α₂ V1_0 V2_0 t ht
  obtain ⟨_, hM21, hR_SO, hRd_SO, _, hsqrt_V2_le⟩ :=
    closedLoop_sqrt_lyapV1_lyapV2_le ht hkp hkR hJ hc1 hc2 hODE hFd_wd hRd_def
  have hsqrt_V2 :
      Real.sqrt (lyapV2 J kR c2 (Rd t) (R t) (ωd t) (ω t)) ≤
        uniformLyapunovBound β α₀ α₁ α₂ V1_0 V2_0 :=
    hsqrt_V2_le.trans
      (sqrt_lyapV_le_uniformLyapunovBound h0 hI_nonneg hm hkp hkv hkR hkω hJ hΨbar hc1 hc2
        hODE hFd_def hFd_wd hRd_def hpd hpd1 hRd_deriv hωd_deriv hAcc hΨ0 heω0 t ht)
  exact ⟨(euclideanNorm_rotError_le_sqrt_lyapV2 hM21 hRd_SO hR_SO hkR.le _ _).trans
      (mul_le_mul_of_nonneg_left hsqrt_V2 (norm_nonneg _)),
    (euclideanNorm_angVelError_le_sqrt_lyapV2 hM21 hRd_SO hR_SO hkR.le _ _).trans
      (mul_le_mul_of_nonneg_left hsqrt_V2 (norm_nonneg _))⟩

/-! ### 3. Initial Rotational Lyapunov Bound and Safe Initial Set -/

/-- Upper bound $\overline{\mathcal{V}}_2 =
\left(k_R + 2 c_2 \sqrt{\frac{k_R}{\underline{\lambda}(J)} \alpha_\psi (1 - \alpha_\psi)}\right)
\overline{\Psi}$ on the initial rotational Lyapunov value $V_2(0)$. -/
noncomputable def initV2Bound (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 αψ Ψbar : ℝ) : ℝ :=
  (kR + 2 * c2 * Real.sqrt ((kR / minEigenvalue J) * αψ * (1 - αψ))) * Ψbar

theorem initV2Bound_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR c2 αψ Ψbar : ℝ) :
    initV2Bound J kR c2 αψ Ψbar =
      (kR + 2 * c2 * Real.sqrt ((kR / minEigenvalue J) * αψ * (1 - αψ))) * Ψbar := by rfl

/-- Nonnegativity of $\overline{\mathcal{V}}_2$ for $k_R \ge 0$, $c_2 \ge 0$, and
$\overline{\Psi} \ge 0$. -/
theorem initV2Bound_nonneg (J : Matrix (Fin 3) (Fin 3) ℝ) {kR c2 αψ Ψbar : ℝ}
    (hkR : 0 ≤ kR) (hc2 : 0 ≤ c2) (hΨbar : 0 ≤ Ψbar) :
    0 ≤ initV2Bound J kR c2 αψ Ψbar := by
  rw [initV2Bound_def]
  positivity

/-- Initial rotational Lyapunov bound $V_2 \le \overline{\mathcal{V}}_2$ under the initial
attitude configuration and angular-velocity kinetic-energy constraints. -/
theorem lyapV2_le_initV2Bound {J : Matrix (Fin 3) (Fin 3) ℝ} {kR c2 αψ Ψbar : ℝ}
    {Rd R : Matrix (Fin 3) (Fin 3) ℝ} {ωd ω : Fin 3 → ℝ}
    (hJ : J.PosDef) (hkR : 0 < kR) (hc2 : 0 ≤ c2) (hαψ : αψ ∈ Set.Ioo 0 1) (hΨbar : 0 < Ψbar)
    (hRd : Rd ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hΨ : configError Rd R ≤ αψ * Ψbar)
    (heω : (1 / 2 : ℝ) * (angVelError Rd R ωd ω ⬝ᵥ (J *ᵥ angVelError Rd R ωd ω)) ≤
      kR * (1 - αψ) * Ψbar) :
    lyapV2 J kR c2 Rd R ωd ω ≤ initV2Bound J kR c2 αψ Ψbar := by
  have hlam : 0 < minEigenvalue J := minEigenvalue_pos_of_posDef hJ
  have hαψ0 : 0 < αψ := hαψ.1
  have h1αψ : 0 < 1 - αψ := sub_pos.mpr hαψ.2
  set eR := rotError Rd R
  set eω := angVelError Rd R ωd ω
  have heR_sq : euclideanNorm eR ^ 2 ≤ 2 * αψ * Ψbar := by
    have hlow := half_euclideanNorm_rotError_sq_le_configError hRd hR
    linarith
  have heR_le : euclideanNorm eR ≤ Real.sqrt (2 * αψ * Ψbar) := by
    rw [← Real.sqrt_sq (euclideanNorm_nonneg eR)]
    exact Real.sqrt_le_sqrt heR_sq
  have heω_sq : euclideanNorm eω ^ 2 ≤ 2 * kR * (1 - αψ) * Ψbar / minEigenvalue J := by
    have hray := (minEigenvalue_mul_sq_le_dotProduct_and_le_maxEigenvalue hJ eω).1
    rw [le_div_iff₀ hlam]
    linarith
  have heω_le : euclideanNorm eω ≤ Real.sqrt (2 * kR * (1 - αψ) * Ψbar / minEigenvalue J) := by
    rw [← Real.sqrt_sq (euclideanNorm_nonneg eω)]
    exact Real.sqrt_le_sqrt heω_sq
  have hdot : eR ⬝ᵥ eω ≤
      2 * Ψbar * Real.sqrt ((kR / minEigenvalue J) * αψ * (1 - αψ)) := by
    calc eR ⬝ᵥ eω
        ≤ |eR ⬝ᵥ eω| := le_abs_self _
      _ ≤ euclideanNorm eR * euclideanNorm eω :=
          abs_dotProduct_le_euclideanNorm_mul_euclideanNorm eR eω
      _ ≤ Real.sqrt (2 * αψ * Ψbar) *
            Real.sqrt (2 * kR * (1 - αψ) * Ψbar / minEigenvalue J) :=
          mul_le_mul heR_le heω_le (euclideanNorm_nonneg eω) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 * αψ * Ψbar) * (2 * kR * (1 - αψ) * Ψbar / minEigenvalue J)) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((2 * Ψbar) ^ 2 * ((kR / minEigenvalue J) * αψ * (1 - αψ))) := by
          congr 1; ring
      _ = Real.sqrt ((2 * Ψbar) ^ 2) * Real.sqrt ((kR / minEigenvalue J) * αψ * (1 - αψ)) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = 2 * Ψbar * Real.sqrt ((kR / minEigenvalue J) * αψ * (1 - αψ)) := by
          rw [Real.sqrt_sq (by positivity)]
  rw [lyapV2_def, initV2Bound_def]
  have hkRΨ : kR * configError Rd R ≤ kR * (αψ * Ψbar) := mul_le_mul_of_nonneg_left hΨ hkR.le
  have hc2dot : c2 * (eR ⬝ᵥ eω) ≤
      c2 * (2 * Ψbar * Real.sqrt ((kR / minEigenvalue J) * αψ * (1 - αψ))) :=
    mul_le_mul_of_nonneg_left hdot hc2
  linarith

/-- Safe initial-condition predicate specifying the initial attitude configuration bound, initial
angular-velocity kinetic-energy bound, and initial translational Lyapunov bound. -/
def safeInitialSet (m kp c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kR αψ Ψbar V1bar : ℝ)
    (pd0 pd1 : Fin 3 → ℝ) (Rd0 : Matrix (Fin 3) (Fin 3) ℝ) (ωd0 : Fin 3 → ℝ)
    (p0 v0 : Fin 3 → ℝ) (R0 : Matrix (Fin 3) (Fin 3) ℝ) (ω0 : Fin 3 → ℝ) : Prop :=
  configError Rd0 R0 ≤ αψ * Ψbar ∧
    (1 / 2 : ℝ) * (angVelError Rd0 R0 ωd0 ω0 ⬝ᵥ (J *ᵥ angVelError Rd0 R0 ωd0 ω0)) ≤
      kR * (1 - αψ) * Ψbar ∧
    lyapV1 m kp c1 (posError p0 pd0) (velError v0 pd1) ≤ V1bar

theorem safeInitialSet_def (m kp c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ) (kR αψ Ψbar V1bar : ℝ)
    (pd0 pd1 : Fin 3 → ℝ) (Rd0 : Matrix (Fin 3) (Fin 3) ℝ) (ωd0 : Fin 3 → ℝ)
    (p0 v0 : Fin 3 → ℝ) (R0 : Matrix (Fin 3) (Fin 3) ℝ) (ω0 : Fin 3 → ℝ) :
    safeInitialSet m kp c1 J kR αψ Ψbar V1bar pd0 pd1 Rd0 ωd0 p0 v0 R0 ω0 =
      (configError Rd0 R0 ≤ αψ * Ψbar ∧
        (1 / 2 : ℝ) * (angVelError Rd0 R0 ωd0 ω0 ⬝ᵥ (J *ᵥ angVelError Rd0 R0 ωd0 ω0)) ≤
          kR * (1 - αψ) * Ψbar ∧
        lyapV1 m kp c1 (posError p0 pd0) (velError v0 pd1) ≤ V1bar) := by rfl

@[simp, grind =] theorem safeInitialSet_iff {m kp c1 : ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    {kR αψ Ψbar V1bar : ℝ} {pd0 pd1 : Fin 3 → ℝ} {Rd0 : Matrix (Fin 3) (Fin 3) ℝ}
    {ωd0 p0 v0 : Fin 3 → ℝ} {R0 : Matrix (Fin 3) (Fin 3) ℝ} {ω0 : Fin 3 → ℝ} :
    safeInitialSet m kp c1 J kR αψ Ψbar V1bar pd0 pd1 Rd0 ωd0 p0 v0 R0 ω0 ↔
      configError Rd0 R0 ≤ αψ * Ψbar ∧
        (1 / 2 : ℝ) * (angVelError Rd0 R0 ωd0 ω0 ⬝ᵥ (J *ᵥ angVelError Rd0 R0 ωd0 ω0)) ≤
          kR * (1 - αψ) * Ψbar ∧
        lyapV1 m kp c1 (posError p0 pd0) (velError v0 pd1) ≤ V1bar := Iff.rfl

end

end Papers.arxiv_2405_20502
