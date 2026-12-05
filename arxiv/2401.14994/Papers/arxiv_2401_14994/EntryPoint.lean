module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2401_14994.FocalLine

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lady in the Lake: Focal Line Entry Point, Non-Crossing, and Coverage

Formalization of the Focal Line (FL) entry-point root equations (Cases 1 and 2), exact
monotonicity and case-splitting threshold, equivalence with the retrograde equilibrium flowfield,
global non-crossing and coverage of FL tributaries above $\mathcal{P}$, and the Case 2
spurious-root counterexample for the Lady in the Lake differential game (`arXiv:2401.14994`).

## Main declarations

- `Papers.arxiv_2401_14994.tLCase1`, `Papers.arxiv_2401_14994.tMCase1`,
  `Papers.arxiv_2401_14994.deltaCase1`,
  `Papers.arxiv_2401_14994.tLCase2`, `Papers.arxiv_2401_14994.tMCase2`,
  `Papers.arxiv_2401_14994.deltaCase2`: arrival-time and
  discrepancy functions $t_L(s)$, $t_M(s)$, and $\delta(s) = t_L(s) - t_M(s)$ in Cases 1 and 2.
- `Papers.arxiv_2401_14994.flAngleCase1`, `Papers.arxiv_2401_14994.flAngleCase2`,
  `Papers.arxiv_2401_14994.flCaseThreshold`,
  `Papers.arxiv_2401_14994.IsFLCase1`: angle-only discrepancy maps, boundary curve $\theta_c(r)$,
  and Case 1
  predicate $\theta \le \theta_c(r)$.
- `Papers.arxiv_2401_14994.continuousOn_flAngleCase1`,
  `Papers.arxiv_2401_14994.hasDerivAt_flAngleCase1`,
  `Papers.arxiv_2401_14994.strictMonoOn_flAngleCase1`,
  `Papers.arxiv_2401_14994.continuousOn_flAngleCase2`,
  `Papers.arxiv_2401_14994.hasDerivAt_flAngleCase2`,
  `Papers.arxiv_2401_14994.strictAntiOn_flAngleCase2`,
  `Papers.arxiv_2401_14994.r_div_mu_lt_flCaseThreshold_lt_pi`: continuity, derivatives, strict
  monotonicity,
  and threshold bounds.
- `Papers.arxiv_2401_14994.flFlow_case1_of_ge_turnTime`,
  `Papers.arxiv_2401_14994.flFlow_case2_of_le_turnTime`,
  `Papers.arxiv_2401_14994.flFlow_of_case1_root`,
  `Papers.arxiv_2401_14994.flFlow_of_case2_root`,
  `Papers.arxiv_2401_14994.flFlow_eq_iff_case1_or_case2`: exact equivalence between the retrograde
  FL
  flowfield and the Case 1 / Case 2 arrival-time equations.
- `Papers.arxiv_2401_14994.existsUnique_case1_root`,
  `Papers.arxiv_2401_14994.existsUnique_case2_root`,
  `Papers.arxiv_2401_14994.flFlow_above_partition`, `Papers.arxiv_2401_14994.flFlow_injective`,
  `Papers.arxiv_2401_14994.existsUnique_flFlow_of_above_partition`: unique roots and analytic
  proofs that FL
  tributaries stay strictly above $\mathcal{P}$, never cross, and uniquely cover the FL region.
- `Papers.arxiv_2401_14994.flEntryPoint`, `Papers.arxiv_2401_14994.flTransitTime`,
  `Papers.arxiv_2401_14994.flEntryPoint_spec`,
  `Papers.arxiv_2401_14994.flEntryPoint_unique`,
  `Papers.arxiv_2401_14994.flTransitTime_eq_tLCase1`,
  `Papers.arxiv_2401_14994.flTransitTime_eq_tLCase2`,
  `Papers.arxiv_2401_14994.flFlow_at_flEntryPoint_flTransitTime`:
  canonical FL entry-point and transit-time selectors with full specification and uniqueness APIs.
- `Papers.arxiv_2401_14994.exists_case2_spurious_root_lt_r`,
  `Papers.arxiv_2401_14994.case2_spurious_root_lt_r_counterexample`: negative-time spurious root
  $s < r$ of
  Case 2's $\delta_2(s) = 0$.

## Source correspondence

- `\label{sec:Computation_of_the_FL_Entry_Point}`, `\label{eq:t_M_case2}`:
  `Papers.arxiv_2401_14994.tLCase1`, `Papers.arxiv_2401_14994.tMCase1`,
  `Papers.arxiv_2401_14994.deltaCase1`,
  `Papers.arxiv_2401_14994.tLCase2`, `Papers.arxiv_2401_14994.tMCase2`,
  `Papers.arxiv_2401_14994.deltaCase2`,
  `Papers.arxiv_2401_14994.flAngleCase1`, `Papers.arxiv_2401_14994.flAngleCase2`,
  `Papers.arxiv_2401_14994.flCaseThreshold`,
  `Papers.arxiv_2401_14994.IsFLCase1`, `Papers.arxiv_2401_14994.flFlow_eq_iff_case1_or_case2`,
  `Papers.arxiv_2401_14994.existsUnique_case1_root`,
  `Papers.arxiv_2401_14994.existsUnique_case2_root`,
  `Papers.arxiv_2401_14994.flEntryPoint`, `Papers.arxiv_2401_14994.flTransitTime`.
- `\label{lem:FL_UL_boundary}` (analytic proof of Properties 1 and 2 in the proof of Lemma 8):
  `Papers.arxiv_2401_14994.flFlow_above_partition`, `Papers.arxiv_2401_14994.flFlow_injective`,
  `Papers.arxiv_2401_14994.existsUnique_flFlow_of_above_partition`,
  `Papers.arxiv_2401_14994.existsUnique_flFlow_of_mem_flRegion_diff_focalLine`.

## Formalization Notes

- In `\label{eq:determine_rf}` with Case 2,
  minimizing $s \in (0, \mu]$ subject to $\delta(s) = 0$ can select a spurious root
  $s_{\mathrm{bad}} \in (0, r)$ with negative arrival time $t_L(s_{\mathrm{bad}}) < 0$ below the
  unique physical entry point $s^* \in (r, \sqrt{\mu r})$. Restricting Case 2 to
  $s \in (r, \sqrt{\mu r}]$ (equivalently $t_L(s) > 0$) recovers $s^*$; see
  `Papers.arxiv_2401_14994.existsUnique_case2_root`,
  `Papers.arxiv_2401_14994.exists_case2_spurious_root_lt_r`, and
  `Papers.arxiv_2401_14994.case2_spurious_root_lt_r_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2401_14994

/-! ### 1. Arrival Times, Discrepancy Functions, and Threshold Curve -/

/-- Case 1 arrival time of $L$:
$t_{L,1}(s) = \frac{1}{\mu}(\sqrt{r^2 - s^4 / \mu^2} + \sqrt{s^2 - s^4 / \mu^2})$. -/
noncomputable def tLCase1 (μ r s : ℝ) : ℝ :=
  (1 / μ) * (Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) + Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2))
theorem tLCase1_def (μ r s : ℝ) : tLCase1 μ r s =
    (1 / μ) * (Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) + Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2)) := rfl
@[simp, grind =] theorem tLCase1_zero_right (μ r : ℝ) : tLCase1 μ r 0 = |r| / μ := by
  simp [tLCase1_def, Real.sqrt_sq_eq_abs, div_eq_mul_inv, mul_comm]

/-- Case 1 arrival time of $M$:
$t_{M,1}(s) = \theta + \arccos(s^2 / (\mu r)) + \arccos(s / \mu) - \pi$. -/
noncomputable def tMCase1 (μ r θ s : ℝ) : ℝ :=
  θ + Real.arccos (s ^ 2 / (μ * r)) + Real.arccos (s / μ) - Real.pi
theorem tMCase1_def (μ r θ s : ℝ) : tMCase1 μ r θ s =
    θ + Real.arccos (s ^ 2 / (μ * r)) + Real.arccos (s / μ) - Real.pi := rfl
@[simp, grind =] theorem tMCase1_zero_right (μ r θ : ℝ) : tMCase1 μ r θ 0 = θ := by
  simp [tMCase1_def]; ring

/-- Case 1 arrival-time discrepancy $\delta_1(s) = t_{L,1}(s) - t_{M,1}(s)$. -/
noncomputable def deltaCase1 (μ r θ s : ℝ) : ℝ := tLCase1 μ r s - tMCase1 μ r θ s
theorem deltaCase1_def (μ r θ s : ℝ) :
    deltaCase1 μ r θ s = tLCase1 μ r s - tMCase1 μ r θ s := rfl
@[simp, grind =] theorem deltaCase1_zero_right (μ r θ : ℝ) :
    deltaCase1 μ r θ 0 = |r| / μ - θ := by simp [deltaCase1_def]

/-- Case 2 arrival time of $L$:
$t_{L,2}(s) = \frac{1}{\mu}(\sqrt{s^2 - s^4 / \mu^2} - \sqrt{r^2 - s^4 / \mu^2})$. -/
noncomputable def tLCase2 (μ r s : ℝ) : ℝ :=
  (1 / μ) * (Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2) - Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2))
theorem tLCase2_def (μ r s : ℝ) : tLCase2 μ r s =
    (1 / μ) * (Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2) - Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) := rfl
@[simp, grind =] theorem tLCase2_zero_right (μ r : ℝ) : tLCase2 μ r 0 = -(|r| / μ) := by
  simp [tLCase2_def, Real.sqrt_sq_eq_abs]; ring
@[simp, grind =] theorem tLCase2_self (μ r : ℝ) : tLCase2 μ r r = 0 := by simp [tLCase2_def]

/-- Case 2 arrival time of $M$:
$t_{M,2}(s) = \theta - \arccos(s^2 / (\mu r)) + \arccos(s / \mu) - \pi$. -/
noncomputable def tMCase2 (μ r θ s : ℝ) : ℝ :=
  θ - Real.arccos (s ^ 2 / (μ * r)) + Real.arccos (s / μ) - Real.pi
theorem tMCase2_def (μ r θ s : ℝ) : tMCase2 μ r θ s =
    θ - Real.arccos (s ^ 2 / (μ * r)) + Real.arccos (s / μ) - Real.pi := rfl
@[simp, grind =] theorem tMCase2_zero_right (μ r θ : ℝ) :
    tMCase2 μ r θ 0 = θ - Real.pi := by simp [tMCase2_def]

/-- Case 2 arrival-time discrepancy $\delta_2(s) = t_{L,2}(s) - t_{M,2}(s)$. -/
noncomputable def deltaCase2 (μ r θ s : ℝ) : ℝ := tLCase2 μ r s - tMCase2 μ r θ s
theorem deltaCase2_def (μ r θ s : ℝ) :
    deltaCase2 μ r θ s = tLCase2 μ r s - tMCase2 μ r θ s := rfl
@[simp, grind =] theorem deltaCase2_zero_right (μ r θ : ℝ) :
    deltaCase2 μ r θ 0 = Real.pi - |r| / μ - θ := by simp [deltaCase2_def]; ring

/-- Case 1 angle-only map $\Theta_1(s) = t_{L,1}(s) - \arccos(s^2 / (\mu r)) -
\arccos(s / \mu) + \pi$. -/
noncomputable def flAngleCase1 (μ r s : ℝ) : ℝ :=
  tLCase1 μ r s - Real.arccos (s ^ 2 / (μ * r)) - Real.arccos (s / μ) + Real.pi
theorem flAngleCase1_def (μ r s : ℝ) : flAngleCase1 μ r s =
    tLCase1 μ r s - Real.arccos (s ^ 2 / (μ * r)) - Real.arccos (s / μ) + Real.pi := rfl
@[simp, grind =] theorem flAngleCase1_zero_right (μ r : ℝ) : flAngleCase1 μ r 0 = |r| / μ := by
  simp [flAngleCase1_def]; ring

/-- Relation $\delta_1(s) = \Theta_1(s) - \theta$. -/
theorem deltaCase1_eq_flAngleCase1_sub (μ r θ s : ℝ) :
    deltaCase1 μ r θ s = flAngleCase1 μ r s - θ := by
  rw [deltaCase1_def, tMCase1_def, flAngleCase1_def]; ring

/-- Root equivalence $\delta_1(s) = 0 \iff \Theta_1(s) = \theta$. -/
theorem deltaCase1_eq_zero_iff (μ r θ s : ℝ) :
    deltaCase1 μ r θ s = 0 ↔ flAngleCase1 μ r s = θ := by
  rw [deltaCase1_eq_flAngleCase1_sub, sub_eq_zero]

/-- Case 2 angle-only map $\Theta_2(s) = t_{L,2}(s) + \arccos(s^2 / (\mu r)) -
\arccos(s / \mu) + \pi$. -/
noncomputable def flAngleCase2 (μ r s : ℝ) : ℝ :=
  tLCase2 μ r s + Real.arccos (s ^ 2 / (μ * r)) - Real.arccos (s / μ) + Real.pi
theorem flAngleCase2_def (μ r s : ℝ) : flAngleCase2 μ r s =
    tLCase2 μ r s + Real.arccos (s ^ 2 / (μ * r)) - Real.arccos (s / μ) + Real.pi := rfl
@[simp, grind =] theorem flAngleCase2_zero_right (μ r : ℝ) :
    flAngleCase2 μ r 0 = Real.pi - |r| / μ := by simp [flAngleCase2_def]; ring

/-- Relation $\delta_2(s) = \Theta_2(s) - \theta$. -/
theorem deltaCase2_eq_flAngleCase2_sub (μ r θ s : ℝ) :
    deltaCase2 μ r θ s = flAngleCase2 μ r s - θ := by
  rw [deltaCase2_def, tMCase2_def, flAngleCase2_def]; ring

/-- Root equivalence $\delta_2(s) = 0 \iff \Theta_2(s) = \theta$. -/
theorem deltaCase2_eq_zero_iff (μ r θ s : ℝ) :
    deltaCase2 μ r θ s = 0 ↔ flAngleCase2 μ r s = θ := by
  rw [deltaCase2_eq_flAngleCase2_sub, sub_eq_zero]

/-- Exact Case 1 / Case 2 boundary curve $\theta_c(r) = \Theta_1(\min(\mu, \sqrt{\mu r}))$. -/
noncomputable def flCaseThreshold (μ r : ℝ) : ℝ :=
  flAngleCase1 μ r (min μ (Real.sqrt (μ * r)))
theorem flCaseThreshold_def (μ r : ℝ) :
    flCaseThreshold μ r = flAngleCase1 μ r (min μ (Real.sqrt (μ * r))) := rfl

/-- Predicate distinguishing Case 1 ($\theta \le \theta_c(r)$) from Case 2 ($\theta > \theta_c(r)$).
-/
def IsFLCase1 (μ r θ : ℝ) : Prop := θ ≤ flCaseThreshold μ r
theorem isFLCase1_def (μ r θ : ℝ) : IsFLCase1 μ r θ = (θ ≤ flCaseThreshold μ r) := rfl
@[simp, grind =] theorem isFLCase1_iff (μ r θ : ℝ) :
    IsFLCase1 μ r θ ↔ θ ≤ flCaseThreshold μ r := Iff.rfl

private lemma inv_mu_mul_sqrt_s_eq_turnTime {μ s : ℝ} (hs : 0 ≤ s) :
    (1 / μ) * Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2) = flTurnTime μ s := by
  rw [flTurnTime_def, show s ^ 2 - s ^ 4 / μ ^ 2 = s ^ 2 * (1 - s ^ 2 / μ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]; ring

private lemma radicand_pos_of_lt_sqrt {μ r s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s)
    (hs_rt : s < Real.sqrt (μ * r)) : 0 < r ^ 2 - s ^ 4 / μ ^ 2 := by
  have hs2 : s ^ 2 < μ * r := by linarith [(Real.lt_sqrt hs₀.le).mp hs_rt, sq s]
  rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hμ)]
  have h4 : s ^ 4 < (μ * r) ^ 2 := by nlinarith
  linarith [show (μ * r) ^ 2 = r ^ 2 * μ ^ 2 by ring]

private lemma radicand_nonneg_of_le_sqrt {μ r s : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hs₀ : 0 ≤ s)
    (hs_le : s ≤ Real.sqrt (μ * r)) : 0 ≤ r ^ 2 - s ^ 4 / μ ^ 2 := by
  have hs2 : s ^ 2 ≤ μ * r := by linarith [(Real.le_sqrt hs₀ (mul_pos hμ hr).le).mp hs_le, sq s]
  rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hμ)]
  have h4 : s ^ 4 ≤ (μ * r) ^ 2 := by nlinarith
  linarith [show (μ * r) ^ 2 = r ^ 2 * μ ^ 2 by ring]

/-- Endpoint value $\Theta_1(0) = r / \mu$ for $r \ge 0$. -/
theorem flAngleCase1_zero {μ r : ℝ} (hr : 0 ≤ r) : flAngleCase1 μ r 0 = r / μ := by
  rw [flAngleCase1_zero_right, abs_of_nonneg hr]

/-- Endpoint value $\Theta_2(0) = \pi - r / \mu$ for $r \ge 0$. -/
theorem flAngleCase2_zero {μ r : ℝ} (hr : 0 ≤ r) : flAngleCase2 μ r 0 = Real.pi - r / μ := by
  rw [flAngleCase2_zero_right, abs_of_nonneg hr]

/-- Endpoint value $\Theta_2(r) = \pi$ and $t_{L,2}(r) = 0$ for $r \ne 0$. -/
theorem flAngleCase2_self {μ r : ℝ} (hr : r ≠ 0) :
    flAngleCase2 μ r r = Real.pi ∧ tLCase2 μ r r = 0 :=
  ⟨by rw [flAngleCase2_def, tLCase2_self, show r ^ 2 / (μ * r) = r / μ by field_simp]; ring,
    tLCase2_self μ r⟩

/-- Agreement of Case 1 and Case 2 at $s = \sqrt{\mu r}$ for $\mu > 0$, $r > 0$. -/
theorem flAngleCase1_eq_flAngleCase2_at_sqrt {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    flAngleCase1 μ r (Real.sqrt (μ * r)) = flAngleCase2 μ r (Real.sqrt (μ * r)) ∧
      tLCase1 μ r (Real.sqrt (μ * r)) = flTurnTime μ (Real.sqrt (μ * r)) ∧
      tLCase2 μ r (Real.sqrt (μ * r)) = flTurnTime μ (Real.sqrt (μ * r)) := by
  set s := Real.sqrt (μ * r)
  have hs2 : s ^ 2 = μ * r := Real.sq_sqrt (mul_pos hμ hr).le
  have hzero : r ^ 2 - s ^ 4 / μ ^ 2 = 0 := by
    have := hμ.ne'; rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; field_simp; ring
  have ht1 : tLCase1 μ r s = flTurnTime μ s := by
    rw [tLCase1_def, hzero, Real.sqrt_zero, zero_add,
      inv_mu_mul_sqrt_s_eq_turnTime (Real.sqrt_nonneg _)]
  have ht2 : tLCase2 μ r s = flTurnTime μ s := by
    rw [tLCase2_def, hzero, Real.sqrt_zero, sub_zero,
      inv_mu_mul_sqrt_s_eq_turnTime (Real.sqrt_nonneg _)]
  exact ⟨by rw [flAngleCase1_def, flAngleCase2_def, ht1, ht2, hs2,
      div_self (mul_pos hμ hr).ne', Real.arccos_one]; ring, ht1, ht2⟩

/-- For $0 < r \le \mu$, $\theta_c(r) = \Theta_1(\sqrt{\mu r}) = \Theta_2(\sqrt{\mu r})$. -/
theorem flCaseThreshold_of_le {μ r : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r) (hrμ : r ≤ μ) :
    flCaseThreshold μ r = flAngleCase1 μ r (Real.sqrt (μ * r)) ∧
      flCaseThreshold μ r = flAngleCase2 μ r (Real.sqrt (μ * r)) := by
  rw [flCaseThreshold_def, min_eq_right ((Real.sqrt_le_left hμ.le).mpr (by nlinarith))]
  exact ⟨rfl, (flAngleCase1_eq_flAngleCase2_at_sqrt hμ hr₀).1⟩

/-- Closed form of the threshold for $0 < \mu \le r$:
$\theta_c(r) = \sqrt{r^2 / \mu^2 - 1} - \arccos(\mu / r) + \pi$. -/
theorem flCaseThreshold_of_ge {μ r : ℝ} (hμ : 0 < μ) (hμr : μ ≤ r) :
    flCaseThreshold μ r = Real.sqrt (r ^ 2 / μ ^ 2 - 1) - Real.arccos (μ / r) + Real.pi := by
  have hle : μ ≤ Real.sqrt (μ * r) :=
    (Real.le_sqrt hμ.le (mul_pos hμ (lt_of_lt_of_le hμ hμr)).le).mpr (by nlinarith)
  have hμ_ne := hμ.ne'; have hr_ne := (lt_of_lt_of_le hμ hμr).ne'
  rw [flCaseThreshold_def, min_eq_left hle, flAngleCase1_def, tLCase1_def,
    show μ ^ 4 / μ ^ 2 = μ ^ 2 by field_simp, sub_self, Real.sqrt_zero, add_zero,
    show μ ^ 2 / (μ * r) = μ / r by field_simp, div_self hμ_ne, Real.arccos_one, sub_zero,
    show r ^ 2 / μ ^ 2 - 1 = (r ^ 2 - μ ^ 2) / μ ^ 2 by field_simp,
    Real.sqrt_div (by nlinarith), Real.sqrt_sq hμ.le]; ring

/-- At $r = \mu > 0$, $\theta_c(\mu) = \pi$. -/
theorem flCaseThreshold_self {μ : ℝ} (hμ : 0 < μ) : flCaseThreshold μ μ = Real.pi := by
  rw [flCaseThreshold_of_ge hμ le_rfl, div_self (pow_ne_zero 2 hμ.ne'), div_self hμ.ne']; simp

private lemma strictMonoOn_sin_sub_mul_cos :
    StrictMonoOn (fun x ↦ Real.sin x - x * Real.cos x) (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
    (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun t ↦ Real.sin t - t * Real.cos t) (x * Real.sin x) x := by
    convert (Real.hasDerivAt_sin x).fun_sub
      ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x)) using 1; ring
  rw [hd.deriv]
  exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos]))

/-- For $0 < \mu \le r$, $\pi \le \theta_c(r)$, with $\pi < \theta_c(r)$ when $\mu < r$. -/
theorem flCaseThreshold_ge_pi_of_ge {μ r : ℝ} (hμ : 0 < μ) (hμr : μ ≤ r) :
    Real.pi ≤ flCaseThreshold μ r ∧ (μ < r → Real.pi < flCaseThreshold μ r) := by
  have hstrict : μ < r → Real.pi < flCaseThreshold μ r := fun hlt ↦ by
    have hr : 0 < r := hμ.trans hlt; rw [flCaseThreshold_of_ge hμ hμr]
    set α := Real.arccos (μ / r)
    have hdiv_pos : 0 < μ / r := div_pos hμ hr
    have hdiv_lt : μ / r < 1 := (div_lt_one hr).mpr hlt
    have hα_pos : 0 < α :=
      Real.arccos_one ▸ Real.arccos_lt_arccos (by linarith) hdiv_lt le_rfl
    have hα_lt : α < Real.pi / 2 :=
      Real.arccos_zero ▸ Real.arccos_lt_arccos (by norm_num) hdiv_pos hdiv_lt.le
    have hval : 0 < Real.sin α - α * Real.cos α := by
      simpa using strictMonoOn_sin_sub_mul_cos ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨hα_pos.le, hα_lt.le⟩ hα_pos
    have hcos : Real.cos α = μ / r := Real.cos_arccos (by linarith) hdiv_lt.le
    have htan : Real.sin α / Real.cos α = Real.sqrt (r ^ 2 / μ ^ 2 - 1) := by
      rw [Real.sin_arccos, hcos]
      have hsub : 0 ≤ r ^ 2 - μ ^ 2 := by nlinarith
      have hμ_ne := hμ.ne'; have hr_ne := hr.ne'
      rw [show 1 - (μ / r) ^ 2 = (r ^ 2 - μ ^ 2) / r ^ 2 by field_simp,
        show r ^ 2 / μ ^ 2 - 1 = (r ^ 2 - μ ^ 2) / μ ^ 2 by field_simp,
        Real.sqrt_div hsub, Real.sqrt_div hsub, Real.sqrt_sq hr.le, Real.sqrt_sq hμ.le]
      field_simp
    have hα_lt_tan : α < Real.sqrt (r ^ 2 / μ ^ 2 - 1) := by
      rw [← htan, lt_div_iff₀ (hcos.symm ▸ hdiv_pos)]; linarith
    linarith
  exact ⟨hμr.eq_or_lt.elim (fun h ↦ by rw [← h, flCaseThreshold_self hμ]) fun h ↦ (hstrict h).le,
    hstrict⟩

/-! ### 2. Continuity, Exact Derivatives, and Strict Monotonicity -/

private lemma continuous_flAngleCase1 (μ r : ℝ) : Continuous (flAngleCase1 μ r) := by
  have h : flAngleCase1 μ r = fun s ↦
      (1 / μ) * (Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) + Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2)) -
        Real.arccos (s ^ 2 / (μ * r)) - Real.arccos (s / μ) + Real.pi := rfl
  rw [h]; fun_prop

private lemma continuous_flAngleCase2 (μ r : ℝ) : Continuous (flAngleCase2 μ r) := by
  have h : flAngleCase2 μ r = fun s ↦
      (1 / μ) * (Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2) - Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) +
        Real.arccos (s ^ 2 / (μ * r)) - Real.arccos (s / μ) + Real.pi := rfl
  rw [h]; fun_prop

/-- Continuity of `flAngleCase1 μ r` on `[0, min μ (√(μ r))]`. -/
theorem continuousOn_flAngleCase1 (μ r : ℝ) :
    ContinuousOn (flAngleCase1 μ r) (Set.Icc 0 (min μ (Real.sqrt (μ * r)))) :=
  (continuous_flAngleCase1 μ r).continuousOn

/-- Continuity of `flAngleCase2 μ r` on `[r, √(μ r)]`. -/
theorem continuousOn_flAngleCase2 (μ r : ℝ) :
    ContinuousOn (flAngleCase2 μ r) (Set.Icc r (Real.sqrt (μ * r))) :=
  (continuous_flAngleCase2 μ r).continuousOn

private lemma hasDerivAt_flAnglePartA {μ r s : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hs₀ : 0 < s) (hs_lt : s < Real.sqrt (μ * r)) :
    HasDerivAt
      (fun x ↦ (1 / μ) * Real.sqrt (r ^ 2 - x ^ 4 / μ ^ 2) - Real.arccos (x ^ 2 / (μ * r)))
      (2 * s * (1 - s ^ 2 / μ ^ 2) / (μ * Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2))) s := by
  have hs2_lt : s ^ 2 < μ * r := by linarith [(Real.lt_sqrt hs₀.le).mp hs_lt, sq s]
  have hrad_pos : 0 < r ^ 2 - s ^ 4 / μ ^ 2 := radicand_pos_of_lt_sqrt hμ hs₀ hs_lt
  have hdiv_pos : 0 < s ^ 2 / (μ * r) := div_pos (sq_pos_of_pos hs₀) (mul_pos hμ hr)
  have hdiv_lt : s ^ 2 / (μ * r) < 1 := (div_lt_one (mul_pos hμ hr)).mpr hs2_lt
  have hinner1 : HasDerivAt (fun x ↦ r ^ 2 - x ^ 4 / μ ^ 2) (-(4 * s ^ 3 / μ ^ 2)) s := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 4 / μ ^ 2) (4 * s ^ 3 / μ ^ 2) s := by
      simpa using (hasDerivAt_pow 4 s).div_const (μ ^ 2)
    convert (hasDerivAt_const s (r ^ 2)).fun_sub hp using 1; ring
  have hpart1 := ((Real.hasDerivAt_sqrt hrad_pos.ne').comp s hinner1).const_mul (1 / μ)
  have hinner2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (μ * r)) (2 * s / (μ * r)) s := by
    simpa using (hasDerivAt_pow 2 s).div_const (μ * r)
  have hpart2 : HasDerivAt (fun x ↦ Real.arccos (x ^ 2 / (μ * r)))
      (-(1 / Real.sqrt (1 - (s ^ 2 / (μ * r)) ^ 2)) * (2 * s / (μ * r))) s := by
    have hcomp := (Real.hasDerivAt_arccos (by linarith) hdiv_lt.ne).comp s hinner2; exact hcomp
  convert hpart1.fun_sub hpart2 using 1
  · rfl
  · have hμ_ne := hμ.ne'; have hr_ne := hr.ne'; have hsq_ne := (Real.sqrt_pos.mpr hrad_pos).ne'
    rw [show 1 - (s ^ 2 / (μ * r)) ^ 2 = (r ^ 2 - s ^ 4 / μ ^ 2) / r ^ 2 by field_simp,
      Real.sqrt_div hrad_pos.le, Real.sqrt_sq hr.le]; field_simp; ring

private lemma hasDerivAt_flAnglePartB {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    HasDerivAt
      (fun x ↦ (1 / μ) * Real.sqrt (x ^ 2 - x ^ 4 / μ ^ 2) - Real.arccos (x / μ))
      ((2 / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2)) s := by
  have hw_pos : 0 < 1 - s ^ 2 / μ ^ 2 := by rw [sub_pos, div_lt_one (sq_pos_of_pos hμ)]; nlinarith
  have hrad_pos : 0 < s ^ 2 - s ^ 4 / μ ^ 2 := by
    rw [show s ^ 2 - s ^ 4 / μ ^ 2 = s ^ 2 * (1 - s ^ 2 / μ ^ 2) by ring]
    exact mul_pos (sq_pos_of_pos hs₀) hw_pos
  have hdiv_pos : 0 < s / μ := div_pos hs₀ hμ
  have hdiv_lt : s / μ < 1 := (div_lt_one hμ).mpr hsμ
  have hinner1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - x ^ 4 / μ ^ 2) (2 * s - 4 * s ^ 3 / μ ^ 2) s := by
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / μ ^ 2) (4 * s ^ 3 / μ ^ 2) s := by
      simpa using (hasDerivAt_pow 4 s).div_const (μ ^ 2)
    exact h2.fun_sub h4
  have hpart1 := ((Real.hasDerivAt_sqrt hrad_pos.ne').comp s hinner1).const_mul (1 / μ)
  have hinner2 : HasDerivAt (fun x : ℝ ↦ x / μ) (1 / μ) s := by
    simpa using (hasDerivAt_id' s).div_const μ
  have hpart2 : HasDerivAt (fun x ↦ Real.arccos (x / μ))
      (-(1 / Real.sqrt (1 - (s / μ) ^ 2)) * (1 / μ)) s := by
    have hcomp := (Real.hasDerivAt_arccos (by linarith) hdiv_lt.ne).comp s hinner2; exact hcomp
  convert hpart1.fun_sub hpart2 using 1
  · rfl
  · rw [show s ^ 2 - s ^ 4 / μ ^ 2 = s ^ 2 * (1 - s ^ 2 / μ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs₀.le, div_pow]
    set w := Real.sqrt (1 - s ^ 2 / μ ^ 2)
    have hw_ne : w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
    have hw_sq : w ^ 2 = 1 - s ^ 2 / μ ^ 2 := Real.sq_sqrt hw_pos.le
    have hμ_ne := hμ.ne'; have hs_ne := hs₀.ne'
    field_simp; rw [hw_sq]; field_simp; ring

/-- Exact derivative of `flAngleCase1 μ r` on `(0, min μ (√(μ r)))`, strictly positive. -/
theorem hasDerivAt_flAngleCase1 {μ r s : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hs₀ : 0 < s) (hs_lt : s < min μ (Real.sqrt (μ * r))) :
    HasDerivAt (flAngleCase1 μ r)
      ((2 / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2) *
        (1 + s * Real.sqrt (1 - s ^ 2 / μ ^ 2) / Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2))) s ∧
      0 < (2 / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2) *
        (1 + s * Real.sqrt (1 - s ^ 2 / μ ^ 2) / Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) := by
  have hsμ : s < μ := lt_of_lt_of_le hs_lt (min_le_left _ _)
  have hs_rt : s < Real.sqrt (μ * r) := lt_of_lt_of_le hs_lt (min_le_right _ _)
  have hw_pos : 0 < 1 - s ^ 2 / μ ^ 2 := by rw [sub_pos, div_lt_one (sq_pos_of_pos hμ)]; nlinarith
  have hrad_pos : 0 < r ^ 2 - s ^ 4 / μ ^ 2 := radicand_pos_of_lt_sqrt hμ hs₀ hs_rt
  have hsum := ((hasDerivAt_flAnglePartB hμ hs₀ hsμ).fun_add
    (hasDerivAt_flAnglePartA hμ hr hs₀ hs_rt)).add_const Real.pi
  refine ⟨?_, by positivity⟩
  convert hsum using 1
  · ext x; rw [flAngleCase1_def, tLCase1_def]; ring
  · rw [mul_add, mul_one, show (2 / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2) *
        (s * Real.sqrt (1 - s ^ 2 / μ ^ 2) / Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) =
      2 * s * Real.sqrt (1 - s ^ 2 / μ ^ 2) ^ 2 / (μ * Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) by ring,
      Real.sq_sqrt hw_pos.le]

/-- Strict monotonicity of `flAngleCase1 μ r` on `[0, min μ (√(μ r))]`. -/
theorem strictMonoOn_flAngleCase1 {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    StrictMonoOn (flAngleCase1 μ r) (Set.Icc 0 (min μ (Real.sqrt (μ * r)))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_flAngleCase1 μ r) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  obtain ⟨hd, hpos⟩ := hasDerivAt_flAngleCase1 hμ hr hs.1 hs.2; rwa [hd.deriv]

/-- Exact derivative of `flAngleCase2 μ r` on `(r, √(μ r))` (for $0 < r < \mu$), strictly negative.
-/
theorem hasDerivAt_flAngleCase2 {μ r s : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r) (hrs : r < s)
    (hs_rt : s < Real.sqrt (μ * r)) :
    HasDerivAt (flAngleCase2 μ r)
      ((2 / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2) *
        (1 - s * Real.sqrt (1 - s ^ 2 / μ ^ 2) / Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2))) s ∧
      (2 / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2) *
        (1 - s * Real.sqrt (1 - s ^ 2 / μ ^ 2) / Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) < 0 := by
  have hs₀ : 0 < s := hr₀.trans hrs
  have hs2_lt : s ^ 2 < μ * r := by linarith [(Real.lt_sqrt hs₀.le).mp hs_rt, sq s]
  have hsμ : s < μ := by nlinarith
  have hw_pos : 0 < 1 - s ^ 2 / μ ^ 2 := by rw [sub_pos, div_lt_one (sq_pos_of_pos hμ)]; nlinarith
  have hrad_pos : 0 < r ^ 2 - s ^ 4 / μ ^ 2 := radicand_pos_of_lt_sqrt hμ hs₀ hs_rt
  have hdiff := ((hasDerivAt_flAnglePartB hμ hs₀ hsμ).fun_sub
    (hasDerivAt_flAnglePartA hμ hr₀ hs₀ hs_rt)).add_const Real.pi
  refine ⟨?_, ?_⟩
  · convert hdiff using 1
    · ext x; rw [flAngleCase2_def, tLCase2_def]; ring
    · rw [mul_sub, mul_one, show (2 / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2) *
          (s * Real.sqrt (1 - s ^ 2 / μ ^ 2) / Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) =
        2 * s * Real.sqrt (1 - s ^ 2 / μ ^ 2) ^ 2 /
          (μ * Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2)) by ring, Real.sq_sqrt hw_pos.le]
  · have hfac_pos : 0 < (2 / μ) * Real.sqrt (1 - s ^ 2 / μ ^ 2) := by positivity
    have hgt : Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) < s * Real.sqrt (1 - s ^ 2 / μ ^ 2) := by
      rw [show s * Real.sqrt (1 - s ^ 2 / μ ^ 2) = Real.sqrt (s ^ 2 - s ^ 4 / μ ^ 2) by
        rw [show s ^ 2 - s ^ 4 / μ ^ 2 = s ^ 2 * (1 - s ^ 2 / μ ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs₀.le]]
      exact Real.sqrt_lt_sqrt hrad_pos.le (by nlinarith)
    have hratio := (one_lt_div (Real.sqrt_pos.mpr hrad_pos)).mpr hgt
    exact mul_neg_of_pos_of_neg hfac_pos (by linarith)

/-- Strict antitonicity of `flAngleCase2 μ r` on `[r, √(μ r)]` for $0 < r < \mu$. -/
theorem strictAntiOn_flAngleCase2 {μ r : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r) :
    StrictAntiOn (flAngleCase2 μ r) (Set.Icc r (Real.sqrt (μ * r))) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_flAngleCase2 μ r) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  obtain ⟨hd, hneg⟩ := hasDerivAt_flAngleCase2 hμ hr₀ hs.1 hs.2; rwa [hd.deriv]

/-- For $0 < r < \mu$, the Case 1 / Case 2 threshold lies strictly between $r / \mu$ and $\pi$. -/
theorem r_div_mu_lt_flCaseThreshold_lt_pi {μ r : ℝ} (hr₀ : 0 < r) (hrμ : r < μ) :
    r / μ < flCaseThreshold μ r ∧ flCaseThreshold μ r < Real.pi := by
  have hμ : 0 < μ := hr₀.trans hrμ
  have hrt_pos : 0 < Real.sqrt (μ * r) := Real.sqrt_pos.mpr (mul_pos hμ hr₀)
  have hr_lt_rt : r < Real.sqrt (μ * r) := (Real.lt_sqrt hr₀.le).mpr (by nlinarith)
  have hrt_le : Real.sqrt (μ * r) ≤ μ := (Real.sqrt_le_left hμ.le).mpr (by nlinarith)
  obtain ⟨hth1, hth2⟩ := flCaseThreshold_of_le hμ hr₀ hrμ.le
  refine ⟨?_, ?_⟩
  · rw [hth1, ← flAngleCase1_zero hr₀.le]
    exact strictMonoOn_flAngleCase1 hμ hr₀
      ⟨le_rfl, le_min hμ.le hrt_pos.le⟩ ⟨hrt_pos.le, le_min hrt_le le_rfl⟩ hrt_pos
  · rw [hth2, ← (flAngleCase2_self hr₀.ne').1]
    exact strictAntiOn_flAngleCase2 hμ hr₀ ⟨le_rfl, hr_lt_rt.le⟩ ⟨hr_lt_rt.le, le_rfl⟩ hr_lt_rt

/-! ### 3. Equivalence Between Flowfield and Case 1 / Case 2 Root Equations -/

private lemma arctan_sqrt_eq_arccos {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) :
    Real.arctan (Real.sqrt (μ ^ 2 / s ^ 2 - 1)) = Real.arccos (s / μ) := by
  set a := Real.sqrt (μ ^ 2 / s ^ 2 - 1)
  have hsub : 0 ≤ μ ^ 2 - s ^ 2 := by nlinarith
  have hs_ne := hs₀.ne'
  have ha_sq : 1 + a ^ 2 = (μ / s) ^ 2 := by
    rw [show a = Real.sqrt (μ ^ 2 - s ^ 2) / s by
      dsimp only [a]; rw [show μ ^ 2 / s ^ 2 - 1 = (μ ^ 2 - s ^ 2) / s ^ 2 by field_simp,
        Real.sqrt_div hsub, Real.sqrt_sq hs₀.le], div_pow, Real.sq_sqrt hsub]; field_simp; ring
  have hcos : Real.cos (Real.arctan a) = s / μ := by
    rw [Real.cos_arctan, ha_sq, Real.sqrt_sq (div_nonneg hμ.le hs₀.le)]; field_simp
  rw [← hcos, Real.arccos_cos (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
    (by linarith [Real.arctan_lt_pi_div_two a, Real.pi_pos])]

private lemma flFlow_arctan_u_cos {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    let u := (μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)
    u = (μ ^ 2 / s ^ 2) * (τ - flTurnTime μ s) ∧
      Real.cos (Real.arctan u) = s ^ 2 / (μ * flFlowR μ s τ) ∧
      (flFlowR μ s τ) ^ 2 - s ^ 4 / μ ^ 2 = (μ * (τ - flTurnTime μ s)) ^ 2 := by
  dsimp only; have hsub : 0 ≤ μ ^ 2 - s ^ 2 := by nlinarith
  have hr_pos : 0 < flFlowR μ s τ := flFlowR_pos hμ hs₀ hsμ τ
  have hs_ne := hs₀.ne'; have hμ_ne := hμ.ne'; have hr_ne := hr_pos.ne'
  have hturn := flTurnTime_eq_div_sq hμ hsμ.le hs₀.le
  have hu_eq : (μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1) =
      (μ ^ 2 / s ^ 2) * (τ - flTurnTime μ s) := by
    rw [show Real.sqrt (μ ^ 2 / s ^ 2 - 1) = Real.sqrt (μ ^ 2 - s ^ 2) / s by
      rw [show μ ^ 2 / s ^ 2 - 1 = (μ ^ 2 - s ^ 2) / s ^ 2 by field_simp,
        Real.sqrt_div hsub, Real.sqrt_sq hs₀.le], hturn]; field_simp
  have hsq_sub : (flFlowR μ s τ) ^ 2 - s ^ 4 / μ ^ 2 = (μ * (τ - flTurnTime μ s)) ^ 2 := by
    rw [flFlowR_sq_eq hμ hs₀ hsμ τ, hturn]; field_simp; ring
  have h1u : 1 + ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)) ^ 2 =
      (μ * flFlowR μ s τ / s ^ 2) ^ 2 := by
    rw [hu_eq, show (μ * flFlowR μ s τ / s ^ 2) ^ 2 = (μ ^ 2 / s ^ 4) * (flFlowR μ s τ) ^ 2 by ring,
      show (flFlowR μ s τ) ^ 2 = s ^ 4 / μ ^ 2 + (μ * (τ - flTurnTime μ s)) ^ 2 by linarith]
    field_simp
  have hcos : Real.cos (Real.arctan ((μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1))) =
      s ^ 2 / (μ * flFlowR μ s τ) := by
    rw [Real.cos_arctan, h1u, Real.sqrt_sq (div_nonneg (mul_nonneg hμ.le hr_pos.le) (sq_nonneg s))]
    field_simp
  exact ⟨hu_eq, hcos, hsq_sub⟩

private lemma s_le_sqrt_mu_flFlowR {μ s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (τ : ℝ) :
    s ≤ Real.sqrt (μ * flFlowR μ s τ) ∧
      (τ ≠ flTurnTime μ s → s < Real.sqrt (μ * flFlowR μ s τ)) := by
  have hmin := (flFlowR_ge_min hμ hs₀ hsμ τ).1
  refine ⟨(Real.le_sqrt hs₀.le (mul_pos hμ (flFlowR_pos hμ hs₀ hsμ τ)).le).mpr
    (by linarith [(div_le_iff₀ hμ).mp hmin]), fun hne ↦ ?_⟩
  obtain ⟨_, _, hsq_sub⟩ := flFlow_arctan_u_cos hμ hs₀ hsμ τ
  have hpos : 0 < (μ * (τ - flTurnTime μ s)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero hμ.ne' (sub_ne_zero.mpr hne))
  have hr_gt : s ^ 2 / μ < flFlowR μ s τ := by
    have : s ^ 4 / μ ^ 2 = (s ^ 2 / μ) ^ 2 := by ring
    nlinarith [flFlowR_pos hμ hs₀ hsμ τ, div_pos (sq_pos_of_pos hs₀) hμ]
  exact (Real.lt_sqrt hs₀.le).mpr (by linarith [(div_lt_iff₀ hμ).mp hr_gt])

/-- Forward flowfield-to-root theorem in Case 1 ($\tau \ge \bar{\tau}(s)$). -/
theorem flFlow_case1_of_ge_turnTime {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hτ : flTurnTime μ s ≤ τ) :
    s ≤ min μ (Real.sqrt (μ * flFlowR μ s τ)) ∧
      tLCase1 μ (flFlowR μ s τ) s = τ ∧
      tMCase1 μ (flFlowR μ s τ) (flFlowTheta μ s τ) s = τ ∧
      deltaCase1 μ (flFlowR μ s τ) (flFlowTheta μ s τ) s = 0 := by
  obtain ⟨hu_eq, hcos, hsq_sub⟩ := flFlow_arctan_u_cos hμ hs₀ hsμ τ
  set u := (μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)
  have hu_nn : 0 ≤ u := by rw [hu_eq]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hτ)
  have harc_u : Real.arctan u = Real.arccos (s ^ 2 / (μ * flFlowR μ s τ)) := by
    rw [← hcos, Real.arccos_cos (Real.arctan_nonneg.mpr hu_nn)
      (by linarith [Real.arctan_lt_pi_div_two u, Real.pi_pos])]
  have htL : tLCase1 μ (flFlowR μ s τ) s = τ := by
    rw [tLCase1_def, mul_add, hsq_sub, Real.sqrt_sq (mul_nonneg hμ.le (sub_nonneg.mpr hτ)),
      inv_mu_mul_sqrt_s_eq_turnTime hs₀.le]; have := hμ.ne'; field_simp; ring
  have htM : tMCase1 μ (flFlowR μ s τ) (flFlowTheta μ s τ) s = τ := by
    rw [tMCase1_def, flFlowTheta_def, ← harc_u, ← arctan_sqrt_eq_arccos hμ hs₀ hsμ]; ring
  exact ⟨le_min hsμ.le (s_le_sqrt_mu_flFlowR hμ hs₀ hsμ τ).1, htL, htM,
    by rw [deltaCase1_def, htL, htM, sub_self]⟩

/-- Forward flowfield-to-root theorem in Case 2 ($0 < \tau \le \bar{\tau}(s)$). -/
theorem flFlow_case2_of_le_turnTime {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hτ₀ : 0 < τ) (hτ : τ ≤ flTurnTime μ s) :
    flFlowR μ s τ < s ∧ s ≤ Real.sqrt (μ * flFlowR μ s τ) ∧
      tLCase2 μ (flFlowR μ s τ) s = τ ∧
      tMCase2 μ (flFlowR μ s τ) (flFlowTheta μ s τ) s = τ ∧
      deltaCase2 μ (flFlowR μ s τ) (flFlowTheta μ s τ) s = 0 := by
  obtain ⟨hu_eq, hcos, hsq_sub⟩ := flFlow_arctan_u_cos hμ hs₀ hsμ τ
  set u := (μ ^ 2 / s ^ 2) * τ - Real.sqrt (μ ^ 2 / s ^ 2 - 1)
  have hu_np : u ≤ 0 := by
    rw [hu_eq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hτ)
  have harc_u : -Real.arctan u = Real.arccos (s ^ 2 / (μ * flFlowR μ s τ)) := by
    have hlo : 0 ≤ -Real.arctan u := by
      rw [← Real.arctan_neg]; exact Real.arctan_nonneg.mpr (by linarith)
    have hhi : -Real.arctan u ≤ Real.pi := by
      linarith [Real.neg_pi_div_two_lt_arctan u, Real.pi_pos]
    rw [← hcos, ← Real.cos_neg, Real.arccos_cos hlo hhi]
  have htL : tLCase2 μ (flFlowR μ s τ) s = τ := by
    rw [tLCase2_def, mul_sub, hsq_sub,
      show (μ * (τ - flTurnTime μ s)) ^ 2 = (μ * (flTurnTime μ s - τ)) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hμ.le (sub_nonneg.mpr hτ)),
      inv_mu_mul_sqrt_s_eq_turnTime hs₀.le]; have := hμ.ne'; field_simp; ring
  have htM : tMCase2 μ (flFlowR μ s τ) (flFlowTheta μ s τ) s = τ := by
    rw [tMCase2_def, flFlowTheta_def, ← harc_u, ← arctan_sqrt_eq_arccos hμ hs₀ hsμ]; ring
  have hr_lt_s : flFlowR μ s τ < s := by
    have hsq_eq : (flFlowR μ s τ) ^ 2 = s ^ 2 - μ ^ 2 * τ * (2 * flTurnTime μ s - τ) := by
      rw [flFlowR_sq_eq hμ hs₀ hsμ τ, flTurnTime_eq_div_sq hμ hsμ.le hs₀.le]
      have hsq_rad : Real.sqrt (μ ^ 2 - s ^ 2) ^ 2 = μ ^ 2 - s ^ 2 := Real.sq_sqrt (by nlinarith)
      have := hμ.ne'; field_simp; linear_combination s ^ 2 * hsq_rad
    have hdrop : 0 < μ ^ 2 * τ * (2 * flTurnTime μ s - τ) :=
      mul_pos (mul_pos (sq_pos_of_pos hμ) hτ₀) (by linarith)
    nlinarith [flFlowR_pos hμ hs₀ hsμ τ]
  exact ⟨hr_lt_s, (s_le_sqrt_mu_flFlowR hμ hs₀ hsμ τ).1, htL, htM,
    by rw [deltaCase2_def, htL, htM, sub_self]⟩

/-- Converse root-to-flowfield theorem in Case 1. -/
theorem flFlow_of_case1_root {μ r θ s : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hs₀ : 0 < s) (hsμ : s < μ)
    (hs_le : s ≤ Real.sqrt (μ * r)) (hδ : deltaCase1 μ r θ s = 0) :
    flTurnTime μ s ≤ tLCase1 μ r s ∧ 0 < tLCase1 μ r s ∧
      flFlowR μ s (tLCase1 μ r s) = r ∧ flFlowTheta μ s (tLCase1 μ r s) = θ := by
  set τ := tLCase1 μ r s
  have hrad : 0 ≤ r ^ 2 - s ^ 4 / μ ^ 2 := radicand_nonneg_of_le_sqrt hμ hr hs₀.le hs_le
  have hτ_eq : τ = (1 / μ) * Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) + flTurnTime μ s := by
    rw [show τ = tLCase1 μ r s from rfl, tLCase1_def, mul_add,
      inv_mu_mul_sqrt_s_eq_turnTime hs₀.le]
  have hτ_ge : flTurnTime μ s ≤ τ := by
    have hnn := mul_nonneg (one_div_nonneg.mpr hμ.le) (Real.sqrt_nonneg (r ^ 2 - s ^ 4 / μ ^ 2))
    rw [hτ_eq]; linarith
  have hr_eq : flFlowR μ s τ = r := by
    have hsub := (flFlow_arctan_u_cos hμ hs₀ hsμ τ).2.2
    rw [show μ * (τ - flTurnTime μ s) = Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) by
      rw [hτ_eq]; have := hμ.ne'; field_simp; ring, Real.sq_sqrt hrad] at hsub
    nlinarith [flFlowR_pos hμ hs₀ hsμ τ]
  have hθ_eq : flFlowTheta μ s τ = θ := by
    have hfwd := (flFlow_case1_of_ge_turnTime hμ hs₀ hsμ hτ_ge).2.2.2
    rw [hr_eq, deltaCase1_eq_zero_iff] at hfwd; rw [deltaCase1_eq_zero_iff] at hδ; linarith
  exact ⟨hτ_ge, lt_of_lt_of_le (flTurnTime_pos hμ hs₀ hsμ) hτ_ge, hr_eq, hθ_eq⟩

/-- Converse root-to-flowfield theorem in Case 2. -/
theorem flFlow_of_case2_root {μ r θ s : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hrs : r < s) (hsμ : s < μ)
    (hs_le : s ≤ Real.sqrt (μ * r)) (hδ : deltaCase2 μ r θ s = 0) :
    0 < tLCase2 μ r s ∧ tLCase2 μ r s ≤ flTurnTime μ s ∧
      flFlowR μ s (tLCase2 μ r s) = r ∧ flFlowTheta μ s (tLCase2 μ r s) = θ := by
  set τ := tLCase2 μ r s; have hs₀ : 0 < s := hr.trans hrs
  have hrad : 0 ≤ r ^ 2 - s ^ 4 / μ ^ 2 := radicand_nonneg_of_le_sqrt hμ hr hs₀.le hs_le
  have hτ_eq : τ = flTurnTime μ s - (1 / μ) * Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) := by
    rw [show τ = tLCase2 μ r s from rfl, tLCase2_def, mul_sub,
      inv_mu_mul_sqrt_s_eq_turnTime hs₀.le]
  have hτ_le : τ ≤ flTurnTime μ s := by
    have hnn := mul_nonneg (one_div_nonneg.mpr hμ.le) (Real.sqrt_nonneg (r ^ 2 - s ^ 4 / μ ^ 2))
    rw [hτ_eq]; linarith
  have hτ_pos : 0 < τ :=
    mul_pos (one_div_pos.mpr hμ) (sub_pos.mpr (Real.sqrt_lt_sqrt hrad (by nlinarith)))
  have hr_eq : flFlowR μ s τ = r := by
    have hsub := (flFlow_arctan_u_cos hμ hs₀ hsμ τ).2.2
    rw [show μ * (τ - flTurnTime μ s) = -Real.sqrt (r ^ 2 - s ^ 4 / μ ^ 2) by
      rw [hτ_eq]; have := hμ.ne'; field_simp; ring, neg_sq, Real.sq_sqrt hrad] at hsub
    nlinarith [flFlowR_pos hμ hs₀ hsμ τ]
  have hθ_eq : flFlowTheta μ s τ = θ := by
    have hfwd := (flFlow_case2_of_le_turnTime hμ hs₀ hsμ hτ_pos hτ_le).2.2.2.2
    rw [hr_eq, deltaCase2_eq_zero_iff] at hfwd; rw [deltaCase2_eq_zero_iff] at hδ; linarith
  exact ⟨hτ_pos, hτ_le, hr_eq, hθ_eq⟩

/-- Exact equivalence between the retrograde FL equilibrium flowfield and the Case 1 / Case 2
arrival-time root equations for $0 < s < \mu$, $\tau > 0$, and $r > 0$. -/
theorem flFlow_eq_iff_case1_or_case2 {μ r θ s τ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hs₀ : 0 < s) (hsμ : s < μ) (hτ : 0 < τ) :
    (flFlowR μ s τ = r ∧ flFlowTheta μ s τ = θ) ↔
      (s ≤ Real.sqrt (μ * r) ∧ τ = tLCase1 μ r s ∧ deltaCase1 μ r θ s = 0) ∨
        (r < s ∧ s ≤ Real.sqrt (μ * r) ∧ τ = tLCase2 μ r s ∧ deltaCase2 μ r θ s = 0) := by
  constructor
  · rintro ⟨hr_eq, hθ_eq⟩
    rcases le_or_gt (flTurnTime μ s) τ with hge | hlt
    · obtain ⟨hs_le, htL, _, hδ⟩ := flFlow_case1_of_ge_turnTime hμ hs₀ hsμ hge
      rw [hr_eq] at hs_le htL hδ; rw [hθ_eq] at hδ
      exact Or.inl ⟨le_trans hs_le (min_le_right _ _), htL.symm, hδ⟩
    · obtain ⟨hr_lt, hs_le, htL, _, hδ⟩ := flFlow_case2_of_le_turnTime hμ hs₀ hsμ hτ hlt.le
      rw [hr_eq] at hr_lt hs_le htL hδ; rw [hθ_eq] at hδ
      exact Or.inr ⟨hr_lt, hs_le, htL.symm, hδ⟩
  · rintro (⟨hs_le, rfl, hδ⟩ | ⟨hrs, hs_le, rfl, hδ⟩)
    · exact let ⟨_, _, h1, h2⟩ := flFlow_of_case1_root hμ hr hs₀ hsμ hs_le hδ; ⟨h1, h2⟩
    · exact let ⟨_, _, h1, h2⟩ := flFlow_of_case2_root hμ hr hrs hsμ hs_le hδ; ⟨h1, h2⟩

/-! ### 4. Existence, Uniqueness, Entry-Point Map, Non-Crossing, and Coverage -/

/-- Unique Case 1 root on `(0, min μ (√(μ r))]` whenever $r / \mu < \theta \le \theta_c(r)$. -/
theorem existsUnique_case1_root_Ioc {μ r θ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hlo : r / μ < θ) (hhi : θ ≤ flCaseThreshold μ r) :
    ∃! s, s ∈ Set.Ioc 0 (min μ (Real.sqrt (μ * r))) ∧ deltaCase1 μ r θ s = 0 := by
  have hsMax_pos : 0 < min μ (Real.sqrt (μ * r)) := lt_min hμ (Real.sqrt_pos.mpr (mul_pos hμ hr))
  have hθ_mem : θ ∈ Set.Icc (flAngleCase1 μ r 0) (flAngleCase1 μ r (min μ (Real.sqrt (μ * r)))) :=
    ⟨by rw [flAngleCase1_zero hr.le]; exact hlo.le, hhi⟩
  obtain ⟨s, hs_mem, hs_eq⟩ :=
    intermediate_value_Icc hsMax_pos.le (continuousOn_flAngleCase1 μ r) hθ_mem
  have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h0 ↦ by
    rw [← h0, flAngleCase1_zero hr.le] at hs_eq; linarith
  exact ⟨s, ⟨⟨hs_pos, hs_mem.2⟩, (deltaCase1_eq_zero_iff μ r θ s).mpr hs_eq⟩,
    fun y ⟨hy, hy_eq⟩ ↦ (strictMonoOn_flAngleCase1 hμ hr).injOn ⟨hy.1.le, hy.2⟩ hs_mem
      (((deltaCase1_eq_zero_iff μ r θ y).mp hy_eq).trans hs_eq.symm)⟩

/-- Unique Case 1 root $s \in (0, \mu)$ with $s \le \sqrt{\mu r}$ when $r / \mu < \theta \le
\theta_c(r)$ and $\mu \le r \to \theta < \theta_c(r)$. -/
theorem existsUnique_case1_root {μ r θ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hlo : r / μ < θ) (hhi : θ ≤ flCaseThreshold μ r) (hstrict : μ ≤ r → θ < flCaseThreshold μ r) :
    ∃! s, 0 < s ∧ s < μ ∧ s ≤ Real.sqrt (μ * r) ∧ deltaCase1 μ r θ s = 0 := by
  obtain ⟨s, ⟨hs_mem, hs_δ⟩, hs_uniq⟩ := existsUnique_case1_root_Ioc hμ hr hlo hhi
  have hs_lt_μ : s < μ := by
    rcases lt_or_ge r μ with hrμ | hμr
    · exact lt_of_le_of_lt (le_trans hs_mem.2 (min_le_right _ _))
        ((Real.sqrt_lt' hμ).mpr (by nlinarith))
    · refine lt_of_le_of_ne (le_trans hs_mem.2 (min_le_left _ _)) fun hsm ↦ ?_
      have hth : flCaseThreshold μ r = flAngleCase1 μ r μ := by
        rw [flCaseThreshold_def,
          min_eq_left ((Real.le_sqrt hμ.le (mul_pos hμ hr).le).mpr (by nlinarith))]
      have heq : flAngleCase1 μ r μ = θ := hsm ▸ (deltaCase1_eq_zero_iff μ r θ s).mp hs_δ
      linarith [hstrict hμr]
  exact ⟨s, ⟨hs_mem.1, hs_lt_μ, le_trans hs_mem.2 (min_le_right _ _), hs_δ⟩,
    fun y ⟨hy₀, hyμ, hy_rt, hy_δ⟩ ↦ hs_uniq y ⟨⟨hy₀, le_min hyμ.le hy_rt⟩, hy_δ⟩⟩

/-- Unique Case 2 root $s \in (r, \sqrt{\mu r})$ when $0 < r < \mu$ and
$\theta_c(r) < \theta < \pi$. -/
theorem existsUnique_case2_root {μ r θ : ℝ} (hr₀ : 0 < r) (hrμ : r < μ)
    (hlo : flCaseThreshold μ r < θ) (hhi : θ < Real.pi) :
    ∃! s, s ∈ Set.Ioo r (Real.sqrt (μ * r)) ∧ deltaCase2 μ r θ s = 0 := by
  have hμ : 0 < μ := hr₀.trans hrμ
  have hr_lt_rt : r < Real.sqrt (μ * r) := (Real.lt_sqrt hr₀.le).mpr (by nlinarith)
  have hθ_mem : θ ∈ Set.Icc (flAngleCase2 μ r (Real.sqrt (μ * r))) (flAngleCase2 μ r r) :=
    ⟨by rw [← (flCaseThreshold_of_le hμ hr₀ hrμ.le).2]; exact hlo.le,
      by rw [(flAngleCase2_self hr₀.ne').1]; exact hhi.le⟩
  obtain ⟨s, hs_mem, hs_eq⟩ :=
    intermediate_value_Icc' hr_lt_rt.le (continuousOn_flAngleCase2 μ r) hθ_mem
  have hs_gt : r < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by
    rw [← h, (flAngleCase2_self hr₀.ne').1] at hs_eq; linarith
  have hs_lt : s < Real.sqrt (μ * r) := lt_of_le_of_ne hs_mem.2 fun h ↦ by
    rw [h, ← (flCaseThreshold_of_le hμ hr₀ hrμ.le).2] at hs_eq; linarith
  exact ⟨s, ⟨⟨hs_gt, hs_lt⟩, (deltaCase2_eq_zero_iff μ r θ s).mpr hs_eq⟩,
    fun y ⟨hy, hy_eq⟩ ↦ (strictAntiOn_flAngleCase2 hμ hr₀).injOn ⟨hy.1.le, hy.2.le⟩ hs_mem
      (((deltaCase2_eq_zero_iff μ r θ y).mp hy_eq).trans hs_eq.symm)⟩

private lemma flFlow_theta_case_split {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hτ : 0 < τ) :
    let r := flFlowR μ s τ
    let θ := flFlowTheta μ s τ
    (flTurnTime μ s ≤ τ → r / μ < θ ∧ θ ≤ flCaseThreshold μ r ∧ (r ≤ μ → θ < Real.pi)) ∧
      (τ < flTurnTime μ s → r < μ ∧ r < s ∧ s < Real.sqrt (μ * r) ∧
        flCaseThreshold μ r < θ ∧ θ < Real.pi) := by
  dsimp only; set r := flFlowR μ s τ; set θ := flFlowTheta μ s τ
  have hr_pos : 0 < r := flFlowR_pos hμ hs₀ hsμ τ
  refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨hs_le, _, _, hδ⟩ := flFlow_case1_of_ge_turnTime hμ hs₀ hsμ hge
    have hθ_eq : θ = flAngleCase1 μ r s := ((deltaCase1_eq_zero_iff μ r θ s).mp hδ).symm
    have hmono := strictMonoOn_flAngleCase1 hμ hr_pos
    have hsMax_nn : 0 ≤ min μ (Real.sqrt (μ * r)) := le_trans hs₀.le hs_le
    have hle : θ ≤ flCaseThreshold μ r := by
      rw [hθ_eq, flCaseThreshold_def]
      exact hmono.monotoneOn ⟨hs₀.le, hs_le⟩ ⟨hsMax_nn, le_rfl⟩ hs_le
    refine ⟨by
        rw [hθ_eq, ← flAngleCase1_zero hr_pos.le]
        exact hmono ⟨le_rfl, hsMax_nn⟩ ⟨hs₀.le, hs_le⟩ hs₀,
      hle, fun hrμ ↦ ?_⟩
    rcases hrμ.eq_or_lt with hr_eq_μ | hlt_r
    · have hmin : min μ (Real.sqrt (μ * r)) = μ := by
        rw [hr_eq_μ, ← sq, Real.sqrt_sq hμ.le, min_self]
      have hth_eq : flCaseThreshold μ r = Real.pi := by rw [hr_eq_μ, flCaseThreshold_self hμ]
      rw [hθ_eq, ← hth_eq, flCaseThreshold_def]
      exact hmono ⟨hs₀.le, hs_le⟩ ⟨hsMax_nn, le_rfl⟩ (hmin.symm ▸ hsμ)
    · exact lt_of_le_of_lt hle (r_div_mu_lt_flCaseThreshold_lt_pi hr_pos hlt_r).2
  · obtain ⟨hr_lt_s, _, _, _, hδ⟩ := flFlow_case2_of_le_turnTime hμ hs₀ hsμ hτ hlt.le
    have hs_lt_rt : s < Real.sqrt (μ * r) := (s_le_sqrt_mu_flFlowR hμ hs₀ hsμ τ).2 hlt.ne
    have hrμ : r < μ := hr_lt_s.trans hsμ
    have hθ_eq : θ = flAngleCase2 μ r s := ((deltaCase2_eq_zero_iff μ r θ s).mp hδ).symm
    have hanti := strictAntiOn_flAngleCase2 hμ hr_pos
    exact ⟨hrμ, hr_lt_s, hs_lt_rt,
      by rw [hθ_eq, (flCaseThreshold_of_le hμ hr_pos hrμ.le).2]
         exact hanti ⟨hr_lt_s.le, hs_lt_rt.le⟩ ⟨(hr_lt_s.trans hs_lt_rt).le, le_rfl⟩ hs_lt_rt,
      by rw [hθ_eq, ← (flAngleCase2_self hr_pos.ne').1]
         exact hanti ⟨le_rfl, (hr_lt_s.trans hs_lt_rt).le⟩ ⟨hr_lt_s.le, hs_lt_rt.le⟩ hr_lt_s⟩

/-- Every FL tributary stays strictly above $\mathcal{P}$: $r(\tau; s) / \mu < \theta(\tau; s)$
for all $0 < s < \mu$ and $\tau > 0$. -/
theorem flFlow_above_partition {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (hτ : 0 < τ) :
    flFlowR μ s τ / μ < flFlowTheta μ s τ := by
  obtain ⟨h1, h2⟩ := flFlow_theta_case_split hμ hs₀ hsμ hτ
  rcases le_or_gt (flTurnTime μ s) τ with hge | hlt
  · exact (h1 hge).1
  · obtain ⟨hrμ, _, _, hlo, _⟩ := h2 hlt
    exact (r_div_mu_lt_flCaseThreshold_lt_pi (flFlowR_pos hμ hs₀ hsμ τ) hrμ).1.trans hlo

/-- Global non-crossing of FL tributaries: $(s, \tau) \mapsto (r(\tau; s), \theta(\tau; s))$ is
injective on $(0, \mu) \times (0, \infty)$. -/
theorem flFlow_injective {μ s₁ τ₁ s₂ τ₂ : ℝ} (hμ : 0 < μ)
    (hs₁₀ : 0 < s₁) (hs₁μ : s₁ < μ) (hτ₁ : 0 < τ₁)
    (hs₂₀ : 0 < s₂) (hs₂μ : s₂ < μ) (hτ₂ : 0 < τ₂)
    (hr_eq : flFlowR μ s₁ τ₁ = flFlowR μ s₂ τ₂)
    (hθ_eq : flFlowTheta μ s₁ τ₁ = flFlowTheta μ s₂ τ₂) : s₁ = s₂ ∧ τ₁ = τ₂ := by
  set r := flFlowR μ s₁ τ₁; set θ := flFlowTheta μ s₁ τ₁
  have hr_pos : 0 < r := flFlowR_pos hμ hs₁₀ hs₁μ τ₁
  obtain ⟨h1_ge, h1_lt⟩ := flFlow_theta_case_split hμ hs₁₀ hs₁μ hτ₁
  obtain ⟨h2_ge, h2_lt⟩ := flFlow_theta_case_split hμ hs₂₀ hs₂μ hτ₂
  rw [← hr_eq, ← hθ_eq] at h2_ge h2_lt
  rcases le_or_gt θ (flCaseThreshold μ r) with hle | hgt
  · have hτ₁_ge : flTurnTime μ s₁ ≤ τ₁ := not_lt.mp fun hlt ↦ by linarith [(h1_lt hlt).2.2.2.1]
    have hτ₂_ge : flTurnTime μ s₂ ≤ τ₂ := not_lt.mp fun hlt ↦ by linarith [(h2_lt hlt).2.2.2.1]
    obtain ⟨hs₁_le, ht₁, _, hδ₁⟩ := flFlow_case1_of_ge_turnTime hμ hs₁₀ hs₁μ hτ₁_ge
    obtain ⟨hs₂_le, ht₂, _, hδ₂⟩ := flFlow_case1_of_ge_turnTime hμ hs₂₀ hs₂μ hτ₂_ge
    rw [← hr_eq] at hs₂_le ht₂ hδ₂; rw [← hθ_eq] at hδ₂
    have hs_eq : s₁ = s₂ := (strictMonoOn_flAngleCase1 hμ hr_pos).injOn
      ⟨hs₁₀.le, hs₁_le⟩ ⟨hs₂₀.le, hs₂_le⟩
      (((deltaCase1_eq_zero_iff μ r θ s₁).mp hδ₁).trans
        ((deltaCase1_eq_zero_iff μ r θ s₂).mp hδ₂).symm)
    exact ⟨hs_eq, by rw [← ht₁, ← ht₂, ← hs_eq]⟩
  · have hτ₁_lt : τ₁ < flTurnTime μ s₁ := not_le.mp fun hge ↦ by linarith [(h1_ge hge).2.1]
    have hτ₂_lt : τ₂ < flTurnTime μ s₂ := not_le.mp fun hge ↦ by linarith [(h2_ge hge).2.1]
    obtain ⟨hr_lt₁, hs₁_le, ht₁, _, hδ₁⟩ := flFlow_case2_of_le_turnTime hμ hs₁₀ hs₁μ hτ₁ hτ₁_lt.le
    obtain ⟨hr_lt₂, hs₂_le, ht₂, _, hδ₂⟩ := flFlow_case2_of_le_turnTime hμ hs₂₀ hs₂μ hτ₂ hτ₂_lt.le
    rw [← hr_eq] at hr_lt₂ hs₂_le ht₂ hδ₂; rw [← hθ_eq] at hδ₂
    have hs_eq : s₁ = s₂ := (strictAntiOn_flAngleCase2 hμ hr_pos).injOn
      ⟨hr_lt₁.le, hs₁_le⟩ ⟨hr_lt₂.le, hs₂_le⟩
      (((deltaCase2_eq_zero_iff μ r θ s₁).mp hδ₁).trans
        ((deltaCase2_eq_zero_iff μ r θ s₂).mp hδ₂).symm)
    exact ⟨hs_eq, by rw [← ht₁, ← ht₂, ← hs_eq]⟩

/-- Complete unique coverage of the FL tributary region strictly above $\mathcal{P}$. -/
theorem existsUnique_flFlow_of_above_partition {μ r θ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hlo : r / μ < θ) (hhi : θ ≤ Real.pi) (hfl : r ≤ μ → θ < Real.pi) :
    ∃! p : ℝ × ℝ, (0 < p.1 ∧ p.1 < μ ∧ 0 < p.2) ∧
      flFlowR μ p.1 p.2 = r ∧ flFlowTheta μ p.1 p.2 = θ := by
  have hex : ∃ p : ℝ × ℝ, (0 < p.1 ∧ p.1 < μ ∧ 0 < p.2) ∧
      flFlowR μ p.1 p.2 = r ∧ flFlowTheta μ p.1 p.2 = θ := by
    rcases le_or_gt θ (flCaseThreshold μ r) with hle | hgt
    · have hstrict : μ ≤ r → θ < flCaseThreshold μ r := fun hμr ↦
        hμr.eq_or_lt.elim (fun h ↦ by rw [← h, flCaseThreshold_self hμ]; exact hfl h.ge)
          fun hlt ↦ lt_of_le_of_lt hhi ((flCaseThreshold_ge_pi_of_ge hμ hμr).2 hlt)
      obtain ⟨s, ⟨hs₀, hsμ, hs_le, hδ⟩, _⟩ := existsUnique_case1_root hμ hr hlo hle hstrict
      obtain ⟨_, hτ_pos, hr_eq, hθ_eq⟩ := flFlow_of_case1_root hμ hr hs₀ hsμ hs_le hδ
      exact ⟨(s, tLCase1 μ r s), ⟨hs₀, hsμ, hτ_pos⟩, hr_eq, hθ_eq⟩
    · have hrμ : r < μ := not_le.mp fun hμr ↦
        by linarith [(flCaseThreshold_ge_pi_of_ge hμ hμr).1]
      obtain ⟨s, ⟨⟨hrs, hs_rt⟩, hδ⟩, _⟩ := existsUnique_case2_root hr hrμ hgt (hfl hrμ.le)
      have hsμ : s < μ := lt_of_lt_of_le hs_rt ((Real.sqrt_le_left hμ.le).mpr (by nlinarith))
      obtain ⟨hτ_pos, _, hr_eq, hθ_eq⟩ := flFlow_of_case2_root hμ hr hrs hsμ hs_rt.le hδ
      exact ⟨(s, tLCase2 μ r s), ⟨hr.trans hrs, hsμ, hτ_pos⟩, hr_eq, hθ_eq⟩
  obtain ⟨p, hp⟩ := hex
  exact ⟨p, hp, fun q hq ↦
    let ⟨h1, h2⟩ := flFlow_injective hμ hq.1.1 hq.1.2.1 hq.1.2.2 hp.1.1 hp.1.2.1 hp.1.2.2
      (hq.2.1.trans hp.2.1.symm) (hq.2.2.trans hp.2.2.symm)
    Prod.ext h1 h2⟩

/-- Specialization of `existsUnique_flFlow_of_above_partition` to `flRegion μ \ focalLine μ`. -/
theorem existsUnique_flFlow_of_mem_flRegion_diff_focalLine {μ : ℝ} {p : ℝ × ℝ} (hμ : 0 < μ)
    (hp : p ∈ flRegion μ \ focalLine μ) :
    ∃! q : ℝ × ℝ, (0 < q.1 ∧ q.1 < μ ∧ 0 < q.2) ∧
      flFlowR μ q.1 q.2 = p.1 ∧ flFlowTheta μ q.1 q.2 = p.2 :=
  existsUnique_flFlow_of_above_partition hμ hp.1.1 hp.1.2.2.1 hp.1.2.2.2 fun hrμ ↦
    lt_of_le_of_ne hp.1.2.2.2 fun hθ ↦ hp.2 ⟨hp.1.1, hrμ, hθ⟩

private lemma not_exists_flFlow_on_focalLine {μ r : ℝ} (hrμ : r ≤ μ) :
    ¬ ∃ p : ℝ × ℝ, (0 < p.1 ∧ p.1 < μ ∧ 0 < p.2) ∧
      flFlowR μ p.1 p.2 = r ∧ flFlowTheta μ p.1 p.2 = Real.pi := by
  rintro ⟨⟨s, τ⟩, ⟨hs₀, hsμ, hτ⟩, hr_eq, hθ_eq⟩
  obtain ⟨h1, h2⟩ := flFlow_theta_case_split (hs₀.trans hsμ) hs₀ hsμ hτ
  rcases le_or_gt (flTurnTime μ s) τ with hge | hlt
  · linarith [(h1 hge).2.2 (hr_eq ▸ hrμ)]
  · linarith [(h2 hlt).2.2.2.2]

/-- Canonical FL entry point $s^*(\mu, r, \theta)$: unique $s \in (0, \mu)$ reaching $(r, \theta)$
in positive retrograde time, extended by $r$ on $\mathcal{F}$ and $0$ elsewhere. -/
noncomputable def flEntryPoint (μ r θ : ℝ) : ℝ :=
  @dite _ (∃ p : ℝ × ℝ, (0 < p.1 ∧ p.1 < μ ∧ 0 < p.2) ∧
      flFlowR μ p.1 p.2 = r ∧ flFlowTheta μ p.1 p.2 = θ) (Classical.propDecidable _)
    (fun h ↦ (Classical.choose h).1)
    (fun _ ↦ @ite _ ((r, θ) ∈ focalLine μ) (Classical.propDecidable _) r 0)

/-- Canonical FL tributary transit time $\tau^*(\mu, r, \theta)$: unique $\tau > 0$ reaching
$(r, \theta)$ in the FL tributary region, and $0$ elsewhere. -/
noncomputable def flTransitTime (μ r θ : ℝ) : ℝ :=
  @dite _ (∃ p : ℝ × ℝ, (0 < p.1 ∧ p.1 < μ ∧ 0 < p.2) ∧
      flFlowR μ p.1 p.2 = r ∧ flFlowTheta μ p.1 p.2 = θ) (Classical.propDecidable _)
    (fun h ↦ (Classical.choose h).2) (fun _ ↦ 0)

/-- On the Focal Line $\mathcal{F}$ ($0 < r \le \mu$, $\theta = \pi$), `flEntryPoint μ r π = r`. -/
theorem flEntryPoint_on_focalLine {μ r : ℝ} (hr₀ : 0 < r) (hrμ : r ≤ μ) :
    flEntryPoint μ r Real.pi = r := by
  rw [flEntryPoint, dite_eq_right (not_exists_flFlow_on_focalLine hrμ),
    ite_eq_left ⟨hr₀, hrμ, rfl⟩]

/-- On the Focal Line $\mathcal{F}$ ($0 < r \le \mu$, $\theta = \pi$), `flTransitTime μ r π = 0`. -/
theorem flTransitTime_on_focalLine {μ r : ℝ} (hrμ : r ≤ μ) : flTransitTime μ r Real.pi = 0 := by
  rw [flTransitTime, dite_eq_right (not_exists_flFlow_on_focalLine hrμ)]

/-- Left-inverse property of `flEntryPoint` and `flTransitTime` on $(0, \mu) \times (0, \infty)$. -/
theorem flEntryPoint_flFlow {μ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ) (hτ : 0 < τ) :
    flEntryPoint μ (flFlowR μ s τ) (flFlowTheta μ s τ) = s ∧
      flTransitTime μ (flFlowR μ s τ) (flFlowTheta μ s τ) = τ := by
  have hex : ∃ p : ℝ × ℝ, (0 < p.1 ∧ p.1 < μ ∧ 0 < p.2) ∧
      flFlowR μ p.1 p.2 = flFlowR μ s τ ∧ flFlowTheta μ p.1 p.2 = flFlowTheta μ s τ :=
    ⟨(s, τ), ⟨hs₀, hsμ, hτ⟩, rfl, rfl⟩
  have hspec := Classical.choose_spec hex
  rw [flEntryPoint, flTransitTime, dite_eq_left hex, dite_eq_left hex]
  exact flFlow_injective hμ hspec.1.1 hspec.1.2.1 hspec.1.2.2 hs₀ hsμ hτ hspec.2.1 hspec.2.2

/-- Specification of `flEntryPoint` and `flTransitTime` on the FL tributary region above
$\mathcal{P}$. -/
theorem flEntryPoint_spec {μ r θ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hlo : r / μ < θ) (hhi : θ ≤ Real.pi) (hfl : r ≤ μ → θ < Real.pi) :
    0 < flEntryPoint μ r θ ∧ flEntryPoint μ r θ < μ ∧ 0 < flTransitTime μ r θ ∧
      flFlowR μ (flEntryPoint μ r θ) (flTransitTime μ r θ) = r ∧
      flFlowTheta μ (flEntryPoint μ r θ) (flTransitTime μ r θ) = θ := by
  have hex := (existsUnique_flFlow_of_above_partition hμ hr hlo hhi hfl).exists
  have hspec := Classical.choose_spec hex
  rw [flEntryPoint, flTransitTime, dite_eq_left hex, dite_eq_left hex]
  exact ⟨hspec.1.1, hspec.1.2.1, hspec.1.2.2, hspec.2.1, hspec.2.2⟩

/-- Uniqueness characterization of `flEntryPoint` and `flTransitTime`. -/
theorem flEntryPoint_unique {μ r θ s τ : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsμ : s < μ)
    (hτ : 0 < τ) (hr_eq : flFlowR μ s τ = r) (hθ_eq : flFlowTheta μ s τ = θ) :
    s = flEntryPoint μ r θ ∧ τ = flTransitTime μ r θ := by
  subst hr_eq; subst hθ_eq
  exact let ⟨h1, h2⟩ := flEntryPoint_flFlow hμ hs₀ hsμ hτ; ⟨h1.symm, h2.symm⟩

/-- Evaluation of the FL flowfield at `(flEntryPoint μ r θ, flTransitTime μ r θ)` recovers
$(r, \theta)$ across all $r > 0$, $r / \mu < \theta \le \pi$ (including $\mathcal{F}$). -/
theorem flFlow_at_flEntryPoint_flTransitTime {μ r θ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hlo : r / μ < θ) (hhi : θ ≤ Real.pi) :
    flFlowR μ (flEntryPoint μ r θ) (flTransitTime μ r θ) = r ∧
      flFlowTheta μ (flEntryPoint μ r θ) (flTransitTime μ r θ) = θ := by
  by_cases hfl : r ≤ μ ∧ θ = Real.pi
  · rw [hfl.2, flEntryPoint_on_focalLine hr hfl.1, flTransitTime_on_focalLine hfl.1,
      flFlowR_zero hr.le, flFlowTheta_zero]; exact ⟨rfl, rfl⟩
  · have hlt : r ≤ μ → θ < Real.pi := fun hrμ ↦ lt_of_le_of_ne hhi fun hθ ↦ hfl ⟨hrμ, hθ⟩
    exact let ⟨_, _, _, h1, h2⟩ := flEntryPoint_spec hμ hr hlo hhi hlt; ⟨h1, h2⟩

/-- Identification of `flEntryPoint` and `flTransitTime` from a Case 1 root. -/
theorem flEntryPoint_eq_of_case1 {μ r θ s : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hs₀ : 0 < s) (hsμ : s < μ) (hs_le : s ≤ Real.sqrt (μ * r)) (hδ : deltaCase1 μ r θ s = 0) :
    flEntryPoint μ r θ = s ∧ flTransitTime μ r θ = tLCase1 μ r s := by
  obtain ⟨_, hτ_pos, hr_eq, hθ_eq⟩ := flFlow_of_case1_root hμ hr hs₀ hsμ hs_le hδ
  exact let ⟨h1, h2⟩ := flEntryPoint_unique hμ hs₀ hsμ hτ_pos hr_eq hθ_eq; ⟨h1.symm, h2.symm⟩

/-- Identification of `flEntryPoint` and `flTransitTime` from a Case 2 root. -/
theorem flEntryPoint_eq_of_case2 {μ r θ s : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hrs : r < s) (hsμ : s < μ) (hs_le : s ≤ Real.sqrt (μ * r)) (hδ : deltaCase2 μ r θ s = 0) :
    flEntryPoint μ r θ = s ∧ flTransitTime μ r θ = tLCase2 μ r s := by
  obtain ⟨hτ_pos, _, hr_eq, hθ_eq⟩ := flFlow_of_case2_root hμ hr hrs hsμ hs_le hδ
  exact let ⟨h1, h2⟩ := flEntryPoint_unique hμ (hr.trans hrs) hsμ hτ_pos hr_eq hθ_eq
    ⟨h1.symm, h2.symm⟩

/-- In Case 1 (`IsFLCase1 μ r θ`), `flTransitTime μ r θ = tLCase1 μ r (flEntryPoint μ r θ)`,
$\delta_1(s^*) = 0$, $s^* \le \sqrt{\mu r}$, and $\bar{\tau}(s^*) \le \tau^*$. -/
theorem flTransitTime_eq_tLCase1 {μ r θ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hlo : r / μ < θ) (hhi : θ ≤ Real.pi) (hfl : r ≤ μ → θ < Real.pi)
    (hcase : IsFLCase1 μ r θ) :
    flEntryPoint μ r θ ≤ Real.sqrt (μ * r) ∧
      flTurnTime μ (flEntryPoint μ r θ) ≤ flTransitTime μ r θ ∧
      flTransitTime μ r θ = tLCase1 μ r (flEntryPoint μ r θ) ∧
      deltaCase1 μ r θ (flEntryPoint μ r θ) = 0 := by
  obtain ⟨hs₀, hsμ, hτ₀, hr_eq, hθ_eq⟩ := flEntryPoint_spec hμ hr hlo hhi hfl
  obtain ⟨_, h2⟩ := flFlow_theta_case_split hμ hs₀ hsμ hτ₀
  rw [hr_eq, hθ_eq] at h2
  have hge : flTurnTime μ (flEntryPoint μ r θ) ≤ flTransitTime μ r θ :=
    not_lt.mp fun hlt ↦ by linarith [(h2 hlt).2.2.2.1, (isFLCase1_iff μ r θ).mp hcase]
  obtain ⟨hs_le, htL, _, hδ⟩ := flFlow_case1_of_ge_turnTime hμ hs₀ hsμ hge
  rw [hr_eq] at hs_le htL hδ; rw [hθ_eq] at hδ
  exact ⟨le_trans hs_le (min_le_right _ _), hge, htL.symm, hδ⟩

/-- In Case 2 (`¬ IsFLCase1 μ r θ`), $r < \mu$, $r < s^* < \sqrt{\mu r}$,
`flTransitTime μ r θ = tLCase2 μ r (flEntryPoint μ r θ)`, $\delta_2(s^*) = 0$, and
$\tau^* < \bar{\tau}(s^*)$. -/
theorem flTransitTime_eq_tLCase2 {μ r θ : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hlo : r / μ < θ) (hhi : θ ≤ Real.pi) (hfl : r ≤ μ → θ < Real.pi)
    (hcase : ¬ IsFLCase1 μ r θ) :
    r < μ ∧ r < flEntryPoint μ r θ ∧ flEntryPoint μ r θ < Real.sqrt (μ * r) ∧
      flTransitTime μ r θ < flTurnTime μ (flEntryPoint μ r θ) ∧
      flTransitTime μ r θ = tLCase2 μ r (flEntryPoint μ r θ) ∧
      deltaCase2 μ r θ (flEntryPoint μ r θ) = 0 := by
  obtain ⟨hs₀, hsμ, hτ₀, hr_eq, hθ_eq⟩ := flEntryPoint_spec hμ hr hlo hhi hfl
  obtain ⟨h1, h2⟩ := flFlow_theta_case_split hμ hs₀ hsμ hτ₀
  rw [hr_eq, hθ_eq] at h1 h2
  have hlt : flTransitTime μ r θ < flTurnTime μ (flEntryPoint μ r θ) :=
    not_le.mp fun hge ↦ hcase (h1 hge).2.1
  obtain ⟨hrμ, hrs, hs_rt, _, _⟩ := h2 hlt
  obtain ⟨_, _, htL, _, hδ⟩ := flFlow_case2_of_le_turnTime hμ hs₀ hsμ hτ₀ hlt.le
  rw [hr_eq] at htL hδ; rw [hθ_eq] at hδ
  exact ⟨hrμ, hrs, hs_rt, hlt, htL.symm, hδ⟩

/-! ### 5. Case 2 Spurious-Root Erratum Counterexample -/

/-- For $0 < \mu$ and $0 < s < r \le \mu$, the Case 2 arrival time $t_{L,2}(s)$ is negative. -/
theorem tLCase2_neg_of_lt {μ r s : ℝ} (hμ : 0 < μ) (hs₀ : 0 < s) (hsr : s < r) (hsμ : s ≤ μ) :
    tLCase2 μ r s < 0 := by
  rw [tLCase2_def]
  refine mul_neg_of_pos_of_neg (one_div_pos.mpr hμ) (sub_neg.mpr ?_)
  have hnn : 0 ≤ s ^ 2 - s ^ 4 / μ ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hμ)]
    have hs2 : s ^ 2 ≤ μ ^ 2 := by nlinarith
    nlinarith [sq_nonneg s]
  exact Real.sqrt_lt_sqrt hnn (by nlinarith)

/-- Whenever $0 < r < \mu$ and $\pi - r / \mu < \theta < \pi$, $\delta_2(s)$ has a spurious root
$s_{\mathrm{bad}} \in (0, r)$ with negative arrival time $t_{L,2}(s_{\mathrm{bad}}) < 0$. -/
theorem exists_case2_spurious_root_lt_r {μ r θ : ℝ} (hr₀ : 0 < r) (hrμ : r < μ)
    (hlo : Real.pi - r / μ < θ) (hhi : θ < Real.pi) :
    ∃ s ∈ Set.Ioo 0 r, deltaCase2 μ r θ s = 0 ∧ tLCase2 μ r s < 0 := by
  have hμ : 0 < μ := hr₀.trans hrμ
  have hθ_mem : θ ∈ Set.Icc (flAngleCase2 μ r 0) (flAngleCase2 μ r r) :=
    ⟨by rw [flAngleCase2_zero hr₀.le]; exact hlo.le,
      by rw [(flAngleCase2_self hr₀.ne').1]; exact hhi.le⟩
  obtain ⟨s, hs_mem, hs_eq⟩ :=
    intermediate_value_Icc hr₀.le (continuous_flAngleCase2 μ r).continuousOn hθ_mem
  have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by
    rw [← h, flAngleCase2_zero hr₀.le] at hs_eq; linarith
  have hs_lt : s < r := lt_of_le_of_ne hs_mem.2 fun h ↦ by
    rw [h, (flAngleCase2_self hr₀.ne').1] at hs_eq; linarith
  exact ⟨s, ⟨hs_pos, hs_lt⟩, (deltaCase2_eq_zero_iff μ r θ s).mpr hs_eq,
    tLCase2_neg_of_lt hμ hs_pos hs_lt (hs_lt.le.trans hrμ.le)⟩

/-- Concrete erratum counterexample for `\label{eq:determine_rf}` in Case 2 at
$(\mu, r, \theta) = (1 / 2, 1 / 10, 3)$: $(r, \theta) \in \mathrm{flRegion}(\mu)$ lies in Case 2
with no Case 1 root, `flEntryPoint μ r θ` is the unique physical root in $(r, \sqrt{\mu r})$ with
$t_{L,2}(s^*) > 0$, yet there exists $s_{\mathrm{bad}} \in (0, r)$ with $s_{\mathrm{bad}} < s^*$,
$\delta_2(s_{\mathrm{bad}}) = 0$, and $t_{L,2}(s_{\mathrm{bad}}) < 0$. -/
theorem case2_spurious_root_lt_r_counterexample :
    let μ : ℝ := 1 / 2; let r : ℝ := 1 / 10; let θ : ℝ := 3
    (r, θ) ∈ flRegion μ ∧ ¬ IsFLCase1 μ r θ ∧
      (∀ s ∈ Set.Ioc 0 (min μ (Real.sqrt (μ * r))), deltaCase1 μ r θ s ≠ 0) ∧
      (∃! sStar, sStar ∈ Set.Ioo r (Real.sqrt (μ * r)) ∧ deltaCase2 μ r θ sStar = 0) ∧
      0 < tLCase2 μ r (flEntryPoint μ r θ) ∧
      (∃ sBad ∈ Set.Ioo 0 r, sBad < flEntryPoint μ r θ ∧
        deltaCase2 μ r θ sBad = 0 ∧ tLCase2 μ r sBad < 0) := by
  dsimp only; set μ : ℝ := 1 / 2; set r : ℝ := 1 / 10; set θ : ℝ := 3
  have hμ : 0 < μ := by norm_num [μ]
  have hr₀ : 0 < r := by norm_num [r]
  have hrμ : r < μ := by norm_num [μ, r]
  have hθ_lt_pi : θ < Real.pi := by linarith [Real.pi_gt_three]
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hmem : (r, θ) ∈ flRegion μ := by
    rw [mem_flRegion]; exact ⟨hr₀, by norm_num [r], by norm_num [μ, r, θ], hθ_lt_pi.le⟩
  have hth_lt : flCaseThreshold μ r < θ := by
    rw [(flCaseThreshold_of_le hμ hr₀ hrμ.le).1, flAngleCase1_def,
      (flAngleCase1_eq_flAngleCase2_at_sqrt hμ hr₀).2.1]
    set s₀ := Real.sqrt (μ * r)
    have hs₀_sq : s₀ ^ 2 = 1 / 20 := by
      dsimp only [s₀, μ, r]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hdiv1 : s₀ ^ 2 / (μ * r) = 1 := by rw [hs₀_sq]; norm_num [μ, r]
    have htL_eq : flTurnTime μ s₀ = 2 / 5 := by
      rw [flTurnTime_def, hs₀_sq, show s₀ = Real.sqrt (1 / 20) by dsimp only [s₀, μ, r]; norm_num,
        show (1 : ℝ) - (1 / 20) / (1 / 2) ^ 2 = 4 / 5 by norm_num,
        show Real.sqrt (1 / 20) / (1 / 2) * Real.sqrt (4 / 5) =
          2 * (Real.sqrt (1 / 20) * Real.sqrt (4 / 5)) by ring, ← Real.sqrt_mul (by norm_num),
        show (1 / 20 : ℝ) * (4 / 5) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hdiv_nn : 0 ≤ s₀ / μ := div_nonneg (Real.sqrt_nonneg _) hμ.le
    have hdiv_lt : s₀ / μ < 1 / 2 := by
      have hs₀_lt : s₀ < 1 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [μ, r])
      dsimp only [μ]; linarith
    have harccos_gt : Real.pi / 3 < Real.arccos (s₀ / μ) := by
      have hhalf : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      rw [← hhalf]; exact Real.arccos_lt_arccos (by linarith) hdiv_lt (by norm_num)
    rw [htL_eq, hdiv1, Real.arccos_one]; linarith
  have hnot1 : ¬ IsFLCase1 μ r θ := not_le.mpr hth_lt
  have hno_case1 : ∀ s ∈ Set.Ioc 0 (min μ (Real.sqrt (μ * r))), deltaCase1 μ r θ s ≠ 0 := by
    intro s hs hδ
    have hle : flAngleCase1 μ r s ≤ flCaseThreshold μ r := by
      rw [flCaseThreshold_def]
      exact (strictMonoOn_flAngleCase1 hμ hr₀).monotoneOn ⟨hs.1.le, hs.2⟩
        ⟨le_trans hs.1.le hs.2, le_rfl⟩ hs.2
    rw [deltaCase1_eq_zero_iff] at hδ; linarith
  have hspec := flEntryPoint_spec hμ hr₀ (by norm_num [μ, r, θ]) hθ_lt_pi.le (fun _ ↦ hθ_lt_pi)
  have hcase2 := flTransitTime_eq_tLCase2 hμ hr₀ (by norm_num [μ, r, θ]) hθ_lt_pi.le
    (fun _ ↦ hθ_lt_pi) hnot1
  obtain ⟨sBad, hsBad_mem, hsBad_δ, hsBad_neg⟩ :=
    exists_case2_spurious_root_lt_r hr₀ hrμ (by dsimp only [μ, r, θ]; linarith) hθ_lt_pi
  exact ⟨hmem, hnot1, hno_case1, existsUnique_case2_root hr₀ hrμ hth_lt hθ_lt_pi,
    by rw [← hcase2.2.2.2.2.1]; exact hspec.2.2.1,
    ⟨sBad, hsBad_mem, hsBad_mem.2.trans hcase2.2.1, hsBad_δ, hsBad_neg⟩⟩

end Papers.arxiv_2401_14994

end
