module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Duerr, J. Ziehn, R. Kohlhaas, M.
   Roschani, M. Ruf, J. Beyerer, "Realtime Global Optimization of a Fail-Safe Emergency Stop
   Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving",
   arXiv:2405.08401 (v1), https://arxiv.org/abs/2405.08401v1, DOI:
   https://doi.org/10.1109/ITSC45102.2020.9294578. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Basic

/-!
# Fail-Safe Emergency Stop Kinematics and Risk Model (`Papers/arxiv_2405_08401/Kinematics`)

Formalization of Section III ("Mathematical Model") of F. Duerr, J. Ziehn, R. Kohlhaas,
M. Roschani, M. Ruf, and J. Beyerer, *"Realtime Global Optimization of a Fail-Safe Emergency Stop
Maneuver for Arbitrary Electrical / Electronical Failures in Automated Driving"*,
`arXiv:2405.08401v1` (2020 IEEE 23rd International Conference on Intelligent Transportation
Systems).

All results are proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Regular planning & path--velocity decomposition (PVD)**:
  `PlanarTrajectory`, `IsArcLengthPath`, `IsPathVelocityDecomp`, `hasDerivAt_pathVelocityDecomp`,
  `eulerLagrangePenalty`, `riskPenalty`, `eulerLagrangePenalty_eq_riskPenalty`.
* **Single emergency stopping trajectory**:
  `stoppingTime`, `stoppingTime_ge_of_nonneg_of_neg`, `stoppingDist`,
  `stoppingDist_strictAntiOn_accel`, `stoppingDist_strictMonoOn_accel`, `stoppingDist_mono_tFail`,
  `stoppingTiming`, `rawStoppingTiming`, `stoppingVelocity`, `stoppingTiming_eq_min_max`,
  `continuous_stoppingTiming`, `hasDerivAt_stoppingTiming`, `monotone_stoppingTiming`,
  `stoppingTiming_le_stoppingDist`, `stoppingTiming_nonneg`, `stoppingTiming_mono_accel`,
  `singleTrajectoryPenalty`, `IsOptimalSingleAccel`, `isOptimalSingleAccel_iff`.
* **Valve transition & expected risk optimization**:
  `valveTransitionTime`, `rawValveTransitionTime`, `effectiveAccel`, `effectiveAccel_eq_min`,
  `continuous_effectiveAccel`, `effectiveAccel_mem_Icc`, `familyTiming`,
  `continuousOn_familyTiming_uncurry`, `expectedPenalty`, `normalizedExpectedPenalty`,
  `IsOptimalDeceleration`, `isOptimalDeceleration_iff`,
  `isOptimalDeceleration_iff_isMinOn_expectedPenalty`.

## Source correspondence

* Section III-A ("Regular Planning"):
  * Planar rear-axle trajectory $\xi : [t_{\mathrm{now}}, t_{\mathrm{hzn}}] \to \mathbb{R}^2$:
    `PlanarTrajectory`.
  * Arc-length path $\bar{\xi}(s)$ and decomposition $\xi(t) = \bar{\xi}(\sigma(t))$:
    `IsArcLengthPath`, `IsPathVelocityDecomp`, `hasDerivAt_pathVelocityDecomp`.
  * Variational penalty functional $\mathcal{P}[\sigma]$ and risk simplification
    $L(t, \sigma(t), \dot{\sigma}(t), \dots) = W(t, \sigma(t))$:
    `eulerLagrangePenalty`, `riskPenalty`, `eulerLagrangePenalty_eq_riskPenalty`.
* Section III-B ("A Single Stopping Trajectory"):
  * Stopping time $t_\blacksquare = t_{\mathrm{fail}} - v_0 / a$ and stopping distance
    $s_\blacksquare = v_0 t_{\mathrm{fail}} - v_0^2 / (2a)$:
    `stoppingTime`, `stoppingDist`.
  * Single stopping timing $\sigma(t, v_0, t_{\mathrm{fail}}, a)$ and velocity $\dot{\sigma}$:
    `stoppingTiming` (repaired middle branch), `rawStoppingTiming` (literal middle branch),
    `stoppingVelocity`.
  * Single-trajectory penalty $P(v_0, t_{\mathrm{fail}}, a)$ and optimization
    $a^* \in \arg\min_a P(a)$:
    `singleTrajectoryPenalty`, `IsOptimalSingleAccel`, `isOptimalSingleAccel_iff`.
* Section III-C ("Adaptation to the Actual Problem"):
  * Valve transition instant $t_{\mathrm{valve}}$ and effective deceleration
    $\alpha(a_{\mathrm{prev}}, a_{\mathrm{next}}, t_{\mathrm{fail}})$:
    `valveTransitionTime`, `rawValveTransitionTime`, `effectiveAccel`.
  * Timing family $\sigma(t, v_0, t_{\mathrm{fail}}, \alpha(a_{\mathrm{prev}}, a_{\mathrm{next}},
    t_{\mathrm{fail}}))$: `familyTiming`, `continuousOn_familyTiming_uncurry`.
  * Unnormalized and normalized expected penalties $\langle P \rangle$ and
    $\frac{1}{\Delta t_{\mathrm{plan}}} \langle P \rangle$ and optimal deceleration $a^*$:
    `expectedPenalty`, `normalizedExpectedPenalty`, `IsOptimalDeceleration`,
    `isOptimalDeceleration_iff`, `isOptimalDeceleration_iff_isMinOn_expectedPenalty`.

## Formalization Notes

1. **Middle branch of the single stopping timing in Section III-B (`arXiv:2405.08401v1`)**:
   The displayed piecewise formula for $\sigma(t, v_0, t_{\mathrm{fail}}, a)$ writes
   $v_0 t_{\mathrm{fail}} + \frac{1}{2} a (t - t_{\mathrm{fail}})^2$ for
   $t_{\mathrm{fail}} < t < t_\blacksquare$. At $t \to t_\blacksquare^- = (t_{\mathrm{fail}} -
   v_0 / a)^-$, this evaluates to $v_0 t_{\mathrm{fail}} + v_0^2 / (2a)$, which differs from
   $s_\blacksquare = v_0 t_{\mathrm{fail}} - v_0^2 / (2a)$ by $v_0^2 / a \neq 0$ whenever
   $v_0 \neq 0$ and $a < 0$, causing a jump discontinuity at $t_\blacksquare$
   (`not_continuousAt_rawStoppingTiming`) and dropping the initial velocity $v_0$ at
   $t_{\mathrm{fail}}$. Subsequent formulas in Section IV use the kinematically consistent
   middle branch $v_0 t + \frac{1}{2} a (t - t_{\mathrm{fail}})^2$, which matches both
   $v_0 t_{\mathrm{fail}}$ at $t = t_{\mathrm{fail}}$ and $s_\blacksquare$ at $t = t_\blacksquare$
   and is globally $C^1$ (`continuous_stoppingTiming`, `hasDerivAt_stoppingTiming`). Both
   `stoppingTiming` (repaired) and `rawStoppingTiming` (literal) are formalized here.
2. **Valve transition time formula in Section III-C (`arXiv:2405.08401v1`)**:
   The inline text writes $t_{\mathrm{valve}} = t_{\mathrm{now}} + \kappa (a_{\mathrm{next}} -
   a_{\mathrm{prev}})$ with signed $\kappa$, which multiplies by $\kappa$ rather than dividing by
   the valve speed $\kappa$ (units $\mathrm{m}\,\mathrm{s}^{-3}$ in Table I, where
   $\Delta t_{\mathrm{valve}} \le (a_{\max} - a_{\min}) / \kappa = 0.08\,\mathrm{s}$ and the
   transition probability is $0.08 / 0.25 = 32\%$). With positive scalar valve speed $\kappa > 0$,
   the transition time is $t_{\mathrm{now}} + |a_{\mathrm{next}} - a_{\mathrm{prev}}| / \kappa$.
   Both `valveTransitionTime` (repaired) and `rawValveTransitionTime` (literal) are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2405_08401

open MeasureTheory Set Filter
open scoped Topology

/-! ### Section III-A: Regular Planning and Path--Velocity Decomposition -/

/-- A planar vehicle trajectory mapping time `t : ℝ` to rear-axle ground coordinates in `ℝ²`. -/
abbrev PlanarTrajectory := ℝ → EuclideanSpace ℝ (Fin 2)

/-- A planar path `path : PlanarTrajectory` is parametrized by arc length if it is everywhere
differentiable and has unit tangent vector `‖deriv path s‖ = 1` for all `s : ℝ`. -/
def IsArcLengthPath (path : PlanarTrajectory) : Prop :=
  ∀ s : ℝ, DifferentiableAt ℝ path s ∧ ‖deriv path s‖ = 1

/-- A trajectory `ξ` admits a path--velocity decomposition `(path, σ)` if `path` is parametrized by
arc length and `ξ t = path (σ t)` for all `t : ℝ`. -/
def IsPathVelocityDecomp (ξ path : PlanarTrajectory) (σ : ℝ → ℝ) : Prop :=
  IsArcLengthPath path ∧ ∀ t : ℝ, ξ t = path (σ t)

/-- Chain rule for path--velocity decomposition: if `ξ` decomposes along an arc-length path `path`
with timing `σ` and `σ` has derivative `v` at `t`, then `ξ` has derivative `v • deriv path (σ t)`
at `t`. -/
theorem hasDerivAt_pathVelocityDecomp {ξ path : PlanarTrajectory} {σ : ℝ → ℝ}
    (h : IsPathVelocityDecomp ξ path σ) {t v : ℝ} (hσ : HasDerivAt σ v t) :
    HasDerivAt ξ (v • deriv path (σ t)) t := by
  have hpath : HasDerivAt path (deriv path (σ t)) (σ t) := (h.1 (σ t)).1.hasDerivAt
  have hcomp : HasDerivAt (fun s => path (σ s)) (v • deriv path (σ t)) t :=
    HasDerivAt.scomp t hpath hσ
  have heq : (fun s => path (σ s)) = ξ := funext fun s => (h.2 s).symm
  rwa [heq] at hcomp

/-- Under an arc-length path--velocity decomposition, the Euclidean speed `‖deriv ξ t‖` equals
`|v|`, where `v` is the time derivative of the scalar timing `σ`. -/
theorem norm_deriv_pathVelocityDecomp {ξ path : PlanarTrajectory} {σ : ℝ → ℝ}
    (h : IsPathVelocityDecomp ξ path σ) {t v : ℝ} (hσ : HasDerivAt σ v t) :
    ‖deriv ξ t‖ = |v| := by
  have hderiv := hasDerivAt_pathVelocityDecomp h hσ
  rw [hderiv.deriv, norm_smul, Real.norm_eq_abs, (h.1 (σ t)).2, mul_one]

/-- Variational Euler--Lagrange penalty functional accumulating `L(t, σ(t), σ'(t), ...)` over the
horizon `[tNow, tHzn]`. -/
noncomputable def eulerLagrangePenalty
    (L : ℝ → (ℕ → ℝ) → ℝ) (tNow tHzn : ℝ) (σ : ℝ → ℝ) : ℝ :=
  ∫ t in tNow..tHzn, L t (fun k => iteratedDeriv k σ t)

/-- Definitional unfolding of `eulerLagrangePenalty`. -/
theorem eulerLagrangePenalty_def (L : ℝ → (ℕ → ℝ) → ℝ) (tNow tHzn : ℝ) (σ : ℝ → ℝ) :
    eulerLagrangePenalty L tNow tHzn σ =
      ∫ t in tNow..tHzn, L t (fun k => iteratedDeriv k σ t) :=
  rfl

/-- Simplified emergency risk penalty functional integrating time--space risk `W(t, σ(t))` over
`[tNow, tHzn]`. -/
noncomputable def riskPenalty (W : ℝ → ℝ → ℝ) (tNow tHzn : ℝ) (σ : ℝ → ℝ) : ℝ :=
  ∫ t in tNow..tHzn, W t (σ t)

/-- Definitional unfolding of `riskPenalty`. -/
theorem riskPenalty_def (W : ℝ → ℝ → ℝ) (tNow tHzn : ℝ) (σ : ℝ → ℝ) :
    riskPenalty W tNow tHzn σ = ∫ t in tNow..tHzn, W t (σ t) :=
  rfl

/-- When the Lagrangian `L` depends only on time `t` and the zeroth derivative `jet 0 = σ t` via
`W t (jet 0)` on the horizon interval, `eulerLagrangePenalty` reduces to `riskPenalty`. -/
theorem eulerLagrangePenalty_eq_riskPenalty (L : ℝ → (ℕ → ℝ) → ℝ) (W : ℝ → ℝ → ℝ)
    (tNow tHzn : ℝ) (σ : ℝ → ℝ)
    (hLW : ∀ t ∈ uIcc tNow tHzn, ∀ jet : ℕ → ℝ, L t jet = W t (jet 0)) :
    eulerLagrangePenalty L tNow tHzn σ = riskPenalty W tNow tHzn σ := by
  rw [eulerLagrangePenalty_def, riskPenalty_def]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [hLW t ht, iteratedDeriv_zero]

/-! ### Section III-B: A Single Stopping Trajectory -/

/-- Stopping instant `t_■ = tFail - v₀ / a` at which a trajectory with initial speed `v₀`,
deceleration onset `tFail`, and constant acceleration `a` comes to rest. -/
noncomputable def stoppingTime (v₀ tFail a : ℝ) : ℝ :=
  tFail - v₀ / a

/-- Definitional unfolding of `stoppingTime`. -/
theorem stoppingTime_def (v₀ tFail a : ℝ) :
    stoppingTime v₀ tFail a = tFail - v₀ / a :=
  rfl

/-- For non-negative initial speed `0 ≤ v₀` and strictly negative acceleration `a < 0`, the
stopping time satisfies `tFail ≤ stoppingTime v₀ tFail a`. -/
theorem stoppingTime_ge_of_nonneg_of_neg {v₀ tFail a : ℝ} (hv : 0 ≤ v₀) (ha : a < 0) :
    tFail ≤ stoppingTime v₀ tFail a := by
  rw [stoppingTime_def]
  have hdiv : v₀ / a ≤ 0 := div_nonpos_of_nonneg_of_nonpos hv ha.le
  linarith

/-- Stopping arc length `s_■ = v₀ * tFail - v₀ ^ 2 / (2 * a)` reached at `stoppingTime`. -/
noncomputable def stoppingDist (v₀ tFail a : ℝ) : ℝ :=
  v₀ * tFail - v₀ ^ 2 / (2 * a)

/-- Definitional unfolding of `stoppingDist`. -/
theorem stoppingDist_def (v₀ tFail a : ℝ) :
    stoppingDist v₀ tFail a = v₀ * tFail - v₀ ^ 2 / (2 * a) :=
  rfl

/-- As a function of positive deceleration magnitude `d = -a > 0`, the stopping distance
`stoppingDist v₀ tFail (-d)` is strictly antitone when `0 < v₀`. -/
theorem stoppingDist_strictAntiOn_accel {v₀ tFail : ℝ} (hv : 0 < v₀) :
    StrictAntiOn (fun d => stoppingDist v₀ tFail (-d)) (Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hd
  dsimp only
  rw [stoppingDist_def, stoppingDist_def]
  have hpos1 : 0 < 2 * d₁ := by linarith [mem_Ioi.mp hd₁]
  have hlt : 2 * d₁ < 2 * d₂ := by linarith
  have hdiv : v₀ ^ 2 / (2 * d₂) < v₀ ^ 2 / (2 * d₁) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hv) hpos1 hlt
  have heq1 : v₀ * tFail - v₀ ^ 2 / (2 * -d₁) = v₀ * tFail + v₀ ^ 2 / (2 * d₁) := by ring
  have heq2 : v₀ * tFail - v₀ ^ 2 / (2 * -d₂) = v₀ * tFail + v₀ ^ 2 / (2 * d₂) := by ring
  linarith

/-- As a function of signed negative acceleration `a < 0`, `stoppingDist v₀ tFail a` is strictly
monotone increasing when `0 < v₀` (gentler braking yields a longer stopping distance). -/
theorem stoppingDist_strictMonoOn_accel {v₀ tFail : ℝ} (hv : 0 < v₀) :
    StrictMonoOn (stoppingDist v₀ tFail) (Iio 0) := by
  intro a₁ ha₁ a₂ ha₂ ha
  have hanti := stoppingDist_strictAntiOn_accel (tFail := tFail) hv
    (mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp ha₂)))
    (mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp ha₁)))
    (neg_lt_neg ha)
  simpa only [neg_neg] using hanti

/-- For non-negative initial speed `0 ≤ v₀`, the stopping distance is monotone nondecreasing in
the failure time `tFail`. -/
theorem stoppingDist_mono_tFail {v₀ a : ℝ} (hv : 0 ≤ v₀) :
    Monotone (fun tFail => stoppingDist v₀ tFail a) := by
  intro t₁ t₂ ht
  dsimp only
  rw [stoppingDist_def, stoppingDist_def]
  have hmul : v₀ * t₁ ≤ v₀ * t₂ := mul_le_mul_of_nonneg_left ht hv
  linarith

/-- Kinematically consistent single-maneuver timing `σ(t, v₀, tFail, a)`: constant speed `v₀` for
`t ≤ tFail`, constant deceleration `a` on `[tFail, stoppingTime v₀ tFail a]`, and stationary at
`stoppingDist v₀ tFail a` for `stoppingTime v₀ tFail a ≤ t`. -/
noncomputable def stoppingTiming (v₀ tFail a t : ℝ) : ℝ :=
  if t ≤ tFail then v₀ * t
  else if stoppingTime v₀ tFail a ≤ t then stoppingDist v₀ tFail a
  else v₀ * t + a * (t - tFail) ^ 2 / 2

/-- Definitional unfolding of `stoppingTiming`. -/
theorem stoppingTiming_def (v₀ tFail a t : ℝ) :
    stoppingTiming v₀ tFail a t =
      if t ≤ tFail then v₀ * t
      else if stoppingTime v₀ tFail a ≤ t then stoppingDist v₀ tFail a
      else v₀ * t + a * (t - tFail) ^ 2 / 2 :=
  rfl

/-- Literal piecewise timing from the source text, retaining `v₀ * tFail + a * (t - tFail) ^ 2 / 2`
in the middle branch (which exhibits a jump discontinuity at `stoppingTime` when `v₀ ≠ 0`). -/
noncomputable def rawStoppingTiming (v₀ tFail a t : ℝ) : ℝ :=
  if t ≤ tFail then v₀ * t
  else if stoppingTime v₀ tFail a ≤ t then stoppingDist v₀ tFail a
  else v₀ * tFail + a * (t - tFail) ^ 2 / 2

/-- Definitional unfolding of `rawStoppingTiming`. -/
theorem rawStoppingTiming_def (v₀ tFail a t : ℝ) :
    rawStoppingTiming v₀ tFail a t =
      if t ≤ tFail then v₀ * t
      else if stoppingTime v₀ tFail a ≤ t then stoppingDist v₀ tFail a
      else v₀ * tFail + a * (t - tFail) ^ 2 / 2 :=
  rfl

/-- Longitudinal speed `dσ/dt` along a single emergency stopping trajectory. -/
noncomputable def stoppingVelocity (v₀ tFail a t : ℝ) : ℝ :=
  if t ≤ tFail then v₀
  else if stoppingTime v₀ tFail a ≤ t then 0
  else v₀ + a * (t - tFail)

/-- Definitional unfolding of `stoppingVelocity`. -/
theorem stoppingVelocity_def (v₀ tFail a t : ℝ) :
    stoppingVelocity v₀ tFail a t =
      if t ≤ tFail then v₀
      else if stoppingTime v₀ tFail a ≤ t then 0
      else v₀ + a * (t - tFail) :=
  rfl

/-- Prior to failure (`t ≤ tFail`), `stoppingTiming` advances linearly at speed `v₀`. -/
@[simp, grind =]
theorem stoppingTiming_of_le {v₀ tFail a t : ℝ} (ht : t ≤ tFail) :
    stoppingTiming v₀ tFail a t = v₀ * t := by
  rw [stoppingTiming_def]
  split_ifs
  rfl

/-- After the stopping instant (`stoppingTime v₀ tFail a ≤ t`), `stoppingTiming` remains constant
at `stoppingDist v₀ tFail a`. -/
@[simp, grind =]
theorem stoppingTiming_of_stoppingTime_le {v₀ tFail a t : ℝ}
    (hv : 0 ≤ v₀) (ha : a < 0) (ht : stoppingTime v₀ tFail a ≤ t) :
    stoppingTiming v₀ tFail a t = stoppingDist v₀ tFail a := by
  rw [stoppingTiming_def]
  split_ifs with h1
  · have hge : tFail ≤ stoppingTime v₀ tFail a := stoppingTime_ge_of_nonneg_of_neg hv ha
    have htEq : t = tFail := le_antisymm h1 (le_trans hge ht)
    have hstopEq : stoppingTime v₀ tFail a = tFail := le_antisymm (le_trans ht h1) hge
    rw [stoppingTime_def] at hstopEq
    have hdiv0 : v₀ / a = 0 := by linarith
    have hv0 : v₀ = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right ha.ne
    rw [stoppingDist_def, hv0, htEq]
    ring
  · rfl

/-- During the deceleration phase (`tFail ≤ t ≤ stoppingTime v₀ tFail a`), `stoppingTiming` follows
the quadratic kinematic law `v₀ * t + a * (t - tFail) ^ 2 / 2`. -/
@[simp, grind =]
theorem stoppingTiming_of_between {v₀ tFail a t : ℝ}
    (ht₁ : tFail ≤ t) (ht₂ : t ≤ stoppingTime v₀ tFail a) :
    stoppingTiming v₀ tFail a t = v₀ * t + a * (t - tFail) ^ 2 / 2 := by
  rw [stoppingTiming_def]
  split_ifs with h1 h2
  · have htEq : t = tFail := le_antisymm h1 ht₁
    rw [htEq]
    ring
  · have htEq : t = stoppingTime v₀ tFail a := le_antisymm ht₂ h2
    have hlt : tFail < tFail - v₀ / a := by
      rw [← stoppingTime_def, ← htEq]
      exact lt_of_not_ge h1
    have hdiv : v₀ / a < 0 := by linarith
    have ha0 : a ≠ 0 := fun ha => by rw [ha, div_zero] at hdiv; exact lt_irrefl 0 hdiv
    rw [htEq, stoppingTime_def, stoppingDist_def]
    field_simp
    ring
  · rfl

/-- Prior to failure (`t ≤ tFail`), `stoppingVelocity` equals `v₀`. -/
@[simp, grind =]
theorem stoppingVelocity_of_le {v₀ tFail a t : ℝ} (ht : t ≤ tFail) :
    stoppingVelocity v₀ tFail a t = v₀ := by
  rw [stoppingVelocity_def]
  split_ifs
  rfl

/-- After the stopping instant (`stoppingTime v₀ tFail a ≤ t`), `stoppingVelocity` is `0`. -/
@[simp, grind =]
theorem stoppingVelocity_of_stoppingTime_le {v₀ tFail a t : ℝ}
    (hv : 0 ≤ v₀) (ha : a < 0) (ht : stoppingTime v₀ tFail a ≤ t) :
    stoppingVelocity v₀ tFail a t = 0 := by
  rw [stoppingVelocity_def]
  split_ifs with h1
  · have hge : tFail ≤ stoppingTime v₀ tFail a := stoppingTime_ge_of_nonneg_of_neg hv ha
    have hstopEq : stoppingTime v₀ tFail a = tFail := le_antisymm (le_trans ht h1) hge
    rw [stoppingTime_def] at hstopEq
    have hdiv0 : v₀ / a = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv0).resolve_right ha.ne
  · rfl

/-- During the deceleration phase (`tFail ≤ t ≤ stoppingTime v₀ tFail a`), `stoppingVelocity`
decreases linearly as `v₀ + a * (t - tFail)`. -/
@[simp, grind =]
theorem stoppingVelocity_of_between {v₀ tFail a t : ℝ}
    (ht₁ : tFail ≤ t) (ht₂ : t ≤ stoppingTime v₀ tFail a) :
    stoppingVelocity v₀ tFail a t = v₀ + a * (t - tFail) := by
  rw [stoppingVelocity_def]
  split_ifs with h1 h2
  · have htEq : t = tFail := le_antisymm h1 ht₁
    rw [htEq]
    ring
  · have htEq : t = stoppingTime v₀ tFail a := le_antisymm ht₂ h2
    have hlt : tFail < tFail - v₀ / a := by
      rw [← stoppingTime_def, ← htEq]
      exact lt_of_not_ge h1
    have hdiv : v₀ / a < 0 := by linarith
    have ha0 : a ≠ 0 := fun ha => by rw [ha, div_zero] at hdiv; exact lt_irrefl 0 hdiv
    rw [htEq, stoppingTime_def]
    field_simp
    ring
  · rfl

/-- Clamped `min`/`max` representation of `stoppingTiming` valid for all `t : ℝ` whenever
`0 ≤ v₀` and `a < 0`. -/
theorem stoppingTiming_eq_min_max {v₀ tFail a t : ℝ} (hv : 0 ≤ v₀) (ha : a < 0) :
    stoppingTiming v₀ tFail a t =
      v₀ * min t (stoppingTime v₀ tFail a) +
        a * (max (min t (stoppingTime v₀ tFail a) - tFail) 0) ^ 2 / 2 := by
  have hge : tFail ≤ stoppingTime v₀ tFail a := stoppingTime_ge_of_nonneg_of_neg hv ha
  rcases le_total t tFail with ht1 | ht1
  · have hmin : min t (stoppingTime v₀ tFail a) = t := min_eq_left (le_trans ht1 hge)
    have hmax : max (t - tFail) 0 = 0 := max_eq_right (sub_nonpos.mpr ht1)
    rw [stoppingTiming_of_le ht1, hmin, hmax]
    ring
  · rcases le_total t (stoppingTime v₀ tFail a) with ht2 | ht2
    · have hmin : min t (stoppingTime v₀ tFail a) = t := min_eq_left ht2
      have hmax : max (t - tFail) 0 = t - tFail := max_eq_left (sub_nonneg.mpr ht1)
      rw [stoppingTiming_of_between ht1 ht2, hmin, hmax]
    · have hmin : min t (stoppingTime v₀ tFail a) = stoppingTime v₀ tFail a := min_eq_right ht2
      have hmax : max (stoppingTime v₀ tFail a - tFail) 0 = stoppingTime v₀ tFail a - tFail :=
        max_eq_left (sub_nonneg.mpr hge)
      rw [stoppingTiming_of_stoppingTime_le hv ha ht2, hmin, hmax, stoppingTime_def,
        stoppingDist_def]
      have ha0 : a ≠ 0 := ha.ne
      field_simp
      ring

/-- Global continuity of `stoppingTiming v₀ tFail a` in `t : ℝ` for `0 ≤ v₀` and `a < 0`. -/
theorem continuous_stoppingTiming {v₀ tFail a : ℝ} (hv : 0 ≤ v₀) (ha : a < 0) :
    Continuous (stoppingTiming v₀ tFail a) := by
  have heq : stoppingTiming v₀ tFail a = fun t =>
      v₀ * min t (stoppingTime v₀ tFail a) +
        a * (max (min t (stoppingTime v₀ tFail a) - tFail) 0) ^ 2 / 2 :=
    funext fun t => stoppingTiming_eq_min_max hv ha
  rw [heq]
  fun_prop

private theorem hasDerivAt_quad_branch (v₀ tFail a t : ℝ) :
    HasDerivAt (fun s => v₀ * s + a * (s - tFail) ^ 2 / 2) (v₀ + a * (t - tFail)) t := by
  have h1 : HasDerivAt (fun s => v₀ * s) v₀ t := by
    simpa using (hasDerivAt_id t).const_mul v₀
  have h2 : HasDerivAt (fun s => (s - tFail) ^ 2) (2 * (t - tFail) ^ 1 * 1) t :=
    ((hasDerivAt_id t).sub_const tFail).pow 2
  have h3 : HasDerivAt (fun s => a * (s - tFail) ^ 2 / 2)
      (a * (2 * (t - tFail) ^ 1 * 1) / 2) t :=
    (h2.const_mul a).div_const 2
  convert h1.add h3 using 1
  ring

/-- Global differentiability of `stoppingTiming v₀ tFail a` with derivative `stoppingVelocity` at
every `t : ℝ` when `0 ≤ v₀` and `a < 0`. -/
theorem hasDerivAt_stoppingTiming {v₀ tFail a : ℝ} (hv : 0 ≤ v₀) (ha : a < 0) (t : ℝ) :
    HasDerivAt (stoppingTiming v₀ tFail a) (stoppingVelocity v₀ tFail a t) t := by
  rcases eq_or_lt_of_le hv with rfl | hvPos
  · have hzero : stoppingTiming 0 tFail a = fun _ => 0 := by
      ext s
      rcases le_total s tFail with hs | hs
      · simp [stoppingTiming_of_le hs]
      · have hstop : stoppingTime 0 tFail a ≤ s := by simpa [stoppingTime_def] using hs
        simp [stoppingTiming_of_stoppingTime_le le_rfl ha hstop, stoppingDist_def]
    have hvzero : stoppingVelocity 0 tFail a t = 0 := by
      rcases le_total t tFail with ht | ht
      · simp [stoppingVelocity_of_le ht]
      · have hstop : stoppingTime 0 tFail a ≤ t := by simpa [stoppingTime_def] using ht
        simp [stoppingVelocity_of_stoppingTime_le le_rfl ha hstop]
    rw [hzero, hvzero]
    exact hasDerivAt_const t 0
  · let tStop := stoppingTime v₀ tFail a
    have htStop : tStop = tFail - v₀ / a := rfl
    have htLt : tFail < tStop := by
      have hdiv : v₀ / a < 0 := div_neg_of_pos_of_neg hvPos ha
      linarith
    rcases lt_trichotomy t tFail with ht1 | htEq | ht1
    · rw [stoppingVelocity_of_le ht1.le]
      have hlin : HasDerivAt (fun s => v₀ * s) v₀ t := by
        simpa using (hasDerivAt_id t).const_mul v₀
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht1] with s hs
      exact stoppingTiming_of_le hs.le
    · rw [htEq, stoppingVelocity_of_le le_rfl]
      have hleft : HasDerivWithinAt (stoppingTiming v₀ tFail a) v₀ (Iic tFail) tFail := by
        have hlin : HasDerivWithinAt (fun s => v₀ * s) v₀ (Iic tFail) tFail := by
          simpa using ((hasDerivAt_id tFail).const_mul v₀).hasDerivWithinAt
        exact hlin.congr (fun s hs => stoppingTiming_of_le hs) (stoppingTiming_of_le le_rfl)
      have hright : HasDerivWithinAt (stoppingTiming v₀ tFail a) v₀ (Ici tFail) tFail := by
        have hquad : HasDerivWithinAt (fun s => v₀ * s + a * (s - tFail) ^ 2 / 2)
            v₀ (Icc tFail tStop) tFail := by
          simpa using (hasDerivAt_quad_branch v₀ tFail a tFail).hasDerivWithinAt
        have hquad' : HasDerivWithinAt (stoppingTiming v₀ tFail a)
            v₀ (Icc tFail tStop) tFail :=
          hquad.congr (fun s hs => stoppingTiming_of_between hs.1 hs.2)
            (stoppingTiming_of_between le_rfl htLt.le)
        exact hquad'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE htLt)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := tFail)]
      exact hleft.union hright
    · rcases lt_trichotomy t tStop with ht2 | htEq2 | ht2
      · rw [stoppingVelocity_of_between ht1.le ht2.le]
        refine (hasDerivAt_quad_branch v₀ tFail a t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        exact stoppingTiming_of_between hs.1.le hs.2.le
      · rw [htEq2, stoppingVelocity_of_stoppingTime_le hvPos.le ha le_rfl]
        have hvEnd : v₀ + a * (tStop - tFail) = 0 := by
          have ha0 : a ≠ 0 := ha.ne
          rw [htStop]
          field_simp
          ring
        have hleft : HasDerivWithinAt (stoppingTiming v₀ tFail a) 0 (Iic tStop) tStop := by
          have hquad : HasDerivWithinAt (fun s => v₀ * s + a * (s - tFail) ^ 2 / 2)
              0 (Icc tFail tStop) tStop := by
            rw [← hvEnd]
            exact (hasDerivAt_quad_branch v₀ tFail a tStop).hasDerivWithinAt
          have hquad' : HasDerivWithinAt (stoppingTiming v₀ tFail a)
              0 (Icc tFail tStop) tStop :=
            hquad.congr (fun s hs => stoppingTiming_of_between hs.1 hs.2)
              (stoppingTiming_of_between htLt.le le_rfl)
          exact hquad'.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE htLt)
        have hright : HasDerivWithinAt (stoppingTiming v₀ tFail a) 0 (Ici tStop) tStop := by
          have hconst : HasDerivWithinAt (fun _ => stoppingDist v₀ tFail a)
              0 (Ici tStop) tStop :=
            hasDerivWithinAt_const tStop (Ici tStop) (stoppingDist v₀ tFail a)
          exact hconst.congr (fun s hs => stoppingTiming_of_stoppingTime_le hvPos.le ha hs)
            (stoppingTiming_of_stoppingTime_le hvPos.le ha le_rfl)
        rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := tStop)]
        exact hleft.union hright
      · rw [stoppingVelocity_of_stoppingTime_le hvPos.le ha ht2.le]
        have hconst : HasDerivAt (fun _ => stoppingDist v₀ tFail a) 0 t :=
          hasDerivAt_const t (stoppingDist v₀ tFail a)
        refine hconst.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht2] with s hs
        exact stoppingTiming_of_stoppingTime_le hvPos.le ha hs.le

/-- Non-negativity of `stoppingVelocity v₀ tFail a t` for all `t : ℝ` when `0 ≤ v₀` and
`a < 0`. -/
theorem stoppingVelocity_nonneg {v₀ tFail a : ℝ} (hv : 0 ≤ v₀) (ha : a < 0) (t : ℝ) :
    0 ≤ stoppingVelocity v₀ tFail a t := by
  rcases le_total t tFail with ht1 | ht1
  · rw [stoppingVelocity_of_le ht1]
    exact hv
  · rcases le_total t (stoppingTime v₀ tFail a) with ht2 | ht2
    · rw [stoppingVelocity_of_between ht1 ht2]
      have hmul : a * (t - tFail) ≥ a * (stoppingTime v₀ tFail a - tFail) :=
        mul_le_mul_of_nonpos_left (sub_le_sub_right ht2 tFail) ha.le
      have ha0 : a ≠ 0 := ha.ne
      have hzero : v₀ + a * (stoppingTime v₀ tFail a - tFail) = 0 := by
        rw [stoppingTime_def]
        field_simp
        ring
      linarith
    · rw [stoppingVelocity_of_stoppingTime_le hv ha ht2]

/-- Monotonicity of `stoppingTiming v₀ tFail a` in `t : ℝ` (the vehicle never moves backward). -/
theorem monotone_stoppingTiming {v₀ tFail a : ℝ} (hv : 0 ≤ v₀) (ha : a < 0) :
    Monotone (stoppingTiming v₀ tFail a) := by
  refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_stoppingTiming hv ha t).differentiableAt)
    fun t => ?_
  rw [(hasDerivAt_stoppingTiming hv ha t).deriv]
  exact stoppingVelocity_nonneg hv ha t

/-- Upper bound `stoppingTiming v₀ tFail a t ≤ stoppingDist v₀ tFail a` for all `t : ℝ`. -/
theorem stoppingTiming_le_stoppingDist {v₀ tFail a : ℝ} (hv : 0 ≤ v₀) (ha : a < 0) (t : ℝ) :
    stoppingTiming v₀ tFail a t ≤ stoppingDist v₀ tFail a := by
  rcases le_total t (stoppingTime v₀ tFail a) with ht | ht
  · calc
      stoppingTiming v₀ tFail a t ≤ stoppingTiming v₀ tFail a (stoppingTime v₀ tFail a) :=
        monotone_stoppingTiming hv ha ht
      _ = stoppingDist v₀ tFail a :=
        stoppingTiming_of_stoppingTime_le hv ha le_rfl
  · rw [stoppingTiming_of_stoppingTime_le hv ha ht]

/-- Non-negativity of `stoppingTiming v₀ tFail a t` for `0 ≤ t` when `0 ≤ tFail`, `0 ≤ v₀`, and
`a < 0`. -/
theorem stoppingTiming_nonneg {v₀ tFail a t : ℝ}
    (hv : 0 ≤ v₀) (ha : a < 0) (htFail : 0 ≤ tFail) (ht : 0 ≤ t) :
    0 ≤ stoppingTiming v₀ tFail a t := by
  calc
    (0 : ℝ) = v₀ * 0 := (mul_zero v₀).symm
    _ = stoppingTiming v₀ tFail a 0 := (stoppingTiming_of_le htFail).symm
    _ ≤ stoppingTiming v₀ tFail a t := monotone_stoppingTiming hv ha ht

/-- Monotonicity of `stoppingTiming v₀ tFail a t` with respect to negative acceleration `a < 0`:
stronger braking (`a₁ ≤ a₂ < 0`) yields a smaller or equal traveled distance at every time `t`. -/
theorem stoppingTiming_mono_accel {v₀ tFail t : ℝ} (hv : 0 ≤ v₀) :
    MonotoneOn (fun a => stoppingTiming v₀ tFail a t) (Iio 0) := by
  intro a₁ ha₁ a₂ ha₂ ha
  dsimp only
  have ha1Neg : a₁ < 0 := mem_Iio.mp ha₁
  have ha2Neg : a₂ < 0 := mem_Iio.mp ha₂
  have hstopLe : stoppingTime v₀ tFail a₁ ≤ stoppingTime v₀ tFail a₂ := by
    rw [stoppingTime_def, stoppingTime_def]
    have hle : -a₂ ≤ -a₁ := neg_le_neg ha
    have hdiv : v₀ / (-a₁) ≤ v₀ / (-a₂) :=
      div_le_div_of_nonneg_left hv (neg_pos.mpr ha2Neg) hle
    have heq1 : -v₀ / a₁ = v₀ / (-a₁) := by ring
    have heq2 : -v₀ / a₂ = v₀ / (-a₂) := by ring
    linarith
  rcases le_total t tFail with ht1 | ht1
  · rw [stoppingTiming_of_le ht1, stoppingTiming_of_le ht1]
  · rcases le_total t (stoppingTime v₀ tFail a₁) with ht2 | ht2
    · rw [stoppingTiming_of_between ht1 ht2,
        stoppingTiming_of_between ht1 (le_trans ht2 hstopLe)]
      have hsq : 0 ≤ (t - tFail) ^ 2 / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right ha hsq]
    · set t₁ := stoppingTime v₀ tFail a₁
      have htFailLe1 : tFail ≤ t₁ := stoppingTime_ge_of_nonneg_of_neg hv ha1Neg
      calc
        stoppingTiming v₀ tFail a₁ t = stoppingDist v₀ tFail a₁ :=
          stoppingTiming_of_stoppingTime_le hv ha1Neg ht2
        _ = stoppingTiming v₀ tFail a₁ t₁ :=
          (stoppingTiming_of_stoppingTime_le hv ha1Neg le_rfl).symm
        _ = v₀ * t₁ + a₁ * (t₁ - tFail) ^ 2 / 2 :=
          stoppingTiming_of_between htFailLe1 le_rfl
        _ ≤ v₀ * t₁ + a₂ * (t₁ - tFail) ^ 2 / 2 := by
          have hsq : 0 ≤ (t₁ - tFail) ^ 2 / 2 := by positivity
          linarith [mul_le_mul_of_nonneg_right ha hsq]
        _ = stoppingTiming v₀ tFail a₂ t₁ :=
          (stoppingTiming_of_between htFailLe1 hstopLe).symm
        _ ≤ stoppingTiming v₀ tFail a₂ t :=
          monotone_stoppingTiming hv ha2Neg ht2

/-- Jump discontinuity of the literal formula `rawStoppingTiming` at `stoppingTime v₀ tFail a`
when `0 < v₀` and `a < 0`: the left limit equals `stoppingDist v₀ tFail a + v₀ ^ 2 / a`, which is
strictly less than `stoppingDist v₀ tFail a`. -/
theorem not_continuousAt_rawStoppingTiming {v₀ tFail a : ℝ} (hv : 0 < v₀) (ha : a < 0) :
    ¬ ContinuousAt (rawStoppingTiming v₀ tFail a) (stoppingTime v₀ tFail a) := by
  intro hcont
  let tStop := stoppingTime v₀ tFail a
  have htStop : tStop = tFail - v₀ / a := rfl
  have htLt : tFail < tStop := by
    have hdiv : v₀ / a < 0 := div_neg_of_pos_of_neg hv ha
    linarith
  have hval : rawStoppingTiming v₀ tFail a tStop = stoppingDist v₀ tFail a := by
    rw [rawStoppingTiming_def]
    split_ifs <;> linarith
  have htendLeft : Tendsto (rawStoppingTiming v₀ tFail a) (𝓝[<] tStop)
      (𝓝 (stoppingDist v₀ tFail a + v₀ ^ 2 / a)) := by
    have hquad : Continuous (fun s => v₀ * tFail + a * (s - tFail) ^ 2 / 2) := by fun_prop
    have htendQuad : Tendsto (fun s => v₀ * tFail + a * (s - tFail) ^ 2 / 2) (𝓝[<] tStop)
        (𝓝 (v₀ * tFail + a * (tStop - tFail) ^ 2 / 2)) :=
      hquad.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have heqVal : v₀ * tFail + a * (tStop - tFail) ^ 2 / 2 =
        stoppingDist v₀ tFail a + v₀ ^ 2 / a := by
      have ha0 : a ≠ 0 := ha.ne
      rw [htStop, stoppingDist_def]
      field_simp
      ring
    rw [heqVal] at htendQuad
    refine htendQuad.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT htLt] with s hs
    rw [rawStoppingTiming_def]
    split_ifs <;> linarith [hs.1, hs.2]
  have htendRight : Tendsto (rawStoppingTiming v₀ tFail a) (𝓝[<] tStop)
      (𝓝 (stoppingDist v₀ tFail a)) := by
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlimEq : stoppingDist v₀ tFail a + v₀ ^ 2 / a = stoppingDist v₀ tFail a :=
    tendsto_nhds_unique htendLeft htendRight
  have hneg : v₀ ^ 2 / a < 0 := div_neg_of_pos_of_neg (sq_pos_of_pos hv) ha
  linarith

/-- Penalty cost `P(v₀, tFail, a)` of a single emergency stopping trajectory over `[tNow, tHzn]`. -/
noncomputable def singleTrajectoryPenalty (W : ℝ → ℝ → ℝ) (tNow tHzn v₀ tFail a : ℝ) : ℝ :=
  riskPenalty W tNow tHzn (stoppingTiming v₀ tFail a)

/-- Definitional unfolding of `singleTrajectoryPenalty`. -/
theorem singleTrajectoryPenalty_def (W : ℝ → ℝ → ℝ) (tNow tHzn v₀ tFail a : ℝ) :
    singleTrajectoryPenalty W tNow tHzn v₀ tFail a =
      ∫ t in tNow..tHzn, W t (stoppingTiming v₀ tFail a t) :=
  rfl

/-- Optimality predicate `aStar ∈ argmin_{a ∈ A} P(v₀, tFail, a)` for a single stopping
trajectory over an admissible deceleration set `A`. -/
def IsOptimalSingleAccel (W : ℝ → ℝ → ℝ) (tNow tHzn v₀ tFail : ℝ)
    (A : Set ℝ) (aStar : ℝ) : Prop :=
  aStar ∈ A ∧ IsMinOn (singleTrajectoryPenalty W tNow tHzn v₀ tFail) A aStar

/-- Characterization of `IsOptimalSingleAccel` in terms of membership in `A` and pointwise
inequality over `A`. -/
theorem isOptimalSingleAccel_iff (W : ℝ → ℝ → ℝ) (tNow tHzn v₀ tFail : ℝ)
    (A : Set ℝ) (aStar : ℝ) :
    IsOptimalSingleAccel W tNow tHzn v₀ tFail A aStar ↔
      aStar ∈ A ∧ ∀ a ∈ A,
        singleTrajectoryPenalty W tNow tHzn v₀ tFail aStar ≤
          singleTrajectoryPenalty W tNow tHzn v₀ tFail a :=
  Iff.rfl

/-! ### Section III-C: Valve Transition and Expected Risk Optimization -/

/-- Instant `t_valve = tNow + |aNext - aPrev| / κ` at which the pressure regulation valve
finishes transitioning from `aPrev` to `aNext` at unsigned valve speed `κ > 0`. -/
noncomputable def valveTransitionTime (tNow κ aPrev aNext : ℝ) : ℝ :=
  tNow + |aNext - aPrev| / κ

/-- Definitional unfolding of `valveTransitionTime`. -/
theorem valveTransitionTime_def (tNow κ aPrev aNext : ℝ) :
    valveTransitionTime tNow κ aPrev aNext = tNow + |aNext - aPrev| / κ :=
  rfl

/-- Literal valve transition formula `tNow + κ * (aNext - aPrev)` from the inline text of Section
III-C (which multiplies by `κ` rather than dividing by the valve speed `κ`). -/
noncomputable def rawValveTransitionTime (tNow κ aPrev aNext : ℝ) : ℝ :=
  tNow + κ * (aNext - aPrev)

/-- Definitional unfolding of `rawValveTransitionTime`. -/
theorem rawValveTransitionTime_def (tNow κ aPrev aNext : ℝ) :
    rawValveTransitionTime tNow κ aPrev aNext = tNow + κ * (aNext - aPrev) :=
  rfl

/-- Effective braking acceleration `α(aPrev, aNext, tFail)` frozen upon failure at `tFail`: equal
to `aPrev` for `tFail ≤ tNow`, transitioning linearly to `aNext` over `[tNow, t_valve]`, and equal
to `aNext` for `t_valve ≤ tFail`. -/
noncomputable def effectiveAccel (tNow κ aPrev aNext tFail : ℝ) : ℝ :=
  if tFail ≤ tNow then aPrev
  else if valveTransitionTime tNow κ aPrev aNext ≤ tFail then aNext
  else aPrev + (tFail - tNow) /
    (valveTransitionTime tNow κ aPrev aNext - tNow) * (aNext - aPrev)

/-- Definitional unfolding of `effectiveAccel`. -/
theorem effectiveAccel_def (tNow κ aPrev aNext tFail : ℝ) :
    effectiveAccel tNow κ aPrev aNext tFail =
      if tFail ≤ tNow then aPrev
      else if valveTransitionTime tNow κ aPrev aNext ≤ tFail then aNext
      else aPrev + (tFail - tNow) /
        (valveTransitionTime tNow κ aPrev aNext - tNow) * (aNext - aPrev) :=
  rfl

/-- Prior to or at `tNow`, `effectiveAccel` equals the previous valve state `aPrev`. -/
@[simp, grind =]
theorem effectiveAccel_of_le_tNow {tNow κ aPrev aNext tFail : ℝ} (ht : tFail ≤ tNow) :
    effectiveAccel tNow κ aPrev aNext tFail = aPrev := by
  rw [effectiveAccel_def]
  split_ifs
  rfl

/-- During the valve transition interval `[tNow, valveTransitionTime tNow κ aPrev aNext]`,
`effectiveAccel` interpolates linearly between `aPrev` and `aNext`. -/
@[simp, grind =]
theorem effectiveAccel_of_between {tNow κ aPrev aNext tFail : ℝ}
    (ht₁ : tNow ≤ tFail) (ht₂ : tFail ≤ valveTransitionTime tNow κ aPrev aNext) :
    effectiveAccel tNow κ aPrev aNext tFail =
      aPrev + (tFail - tNow) /
        (valveTransitionTime tNow κ aPrev aNext - tNow) * (aNext - aPrev) := by
  rw [effectiveAccel_def]
  split_ifs with h1 h2
  · have htEq : tFail = tNow := le_antisymm h1 ht₁
    rw [htEq]
    ring
  · have htEq : tFail = valveTransitionTime tNow κ aPrev aNext := le_antisymm ht₂ h2
    have hlt : tNow < valveTransitionTime tNow κ aPrev aNext := by
      rw [← htEq]
      exact lt_of_not_ge h1
    have hne : valveTransitionTime tNow κ aPrev aNext - tNow ≠ 0 := sub_ne_zero.mpr hlt.ne'
    rw [htEq, div_self hne]
    ring
  · rfl

/-- Once the valve transition completes (`valveTransitionTime tNow κ aPrev aNext ≤ tFail`),
`effectiveAccel` equals the target deceleration `aNext`. -/
@[simp, grind =]
theorem effectiveAccel_of_valve_le {tNow κ aPrev aNext tFail : ℝ}
    (hκ : 0 < κ) (ht : valveTransitionTime tNow κ aPrev aNext ≤ tFail) :
    effectiveAccel tNow κ aPrev aNext tFail = aNext := by
  rw [effectiveAccel_def]
  split_ifs with h1
  · rw [valveTransitionTime_def] at ht
    have hnonneg : 0 ≤ |aNext - aPrev| / κ := div_nonneg (abs_nonneg _) hκ.le
    have habs0 : |aNext - aPrev| / κ = 0 := by linarith
    have habs : |aNext - aPrev| = 0 := (div_eq_zero_iff.mp habs0).resolve_right hκ.ne'
    exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm
  · rfl

/-- When the target deceleration matches the previous state (`aNext = aPrev`), `effectiveAccel` is
identically `aPrev`. -/
@[simp, grind =]
theorem effectiveAccel_self (tNow κ a tFail : ℝ) :
    effectiveAccel tNow κ a a tFail = a := by
  rw [effectiveAccel_def, valveTransitionTime_def]
  split_ifs with h1 h2
  · rfl
  · rfl
  · simp only [sub_self, abs_zero, zero_div, add_zero] at h2
    exact absurd (le_of_not_ge h1) h2

/-- When `aPrev ≤ aNext` and `0 < κ`, for any `tNow ≤ tFail`, `effectiveAccel` equals
`min aNext (aPrev + κ * (tFail - tNow))`. -/
theorem effectiveAccel_eq_min {tNow κ aPrev aNext tFail : ℝ}
    (hκ : 0 < κ) (ha : aPrev ≤ aNext) (ht : tNow ≤ tFail) :
    effectiveAccel tNow κ aPrev aNext tFail = min aNext (aPrev + κ * (tFail - tNow)) := by
  rcases eq_or_lt_of_le ha with rfl | haLt
  · rw [effectiveAccel_self]
    have hnonneg : 0 ≤ κ * (tFail - tNow) := mul_nonneg hκ.le (sub_nonneg.mpr ht)
    exact (min_eq_left (by linarith)).symm
  · let tValve := valveTransitionTime tNow κ aPrev aNext
    have htValve : tValve = tNow + |aNext - aPrev| / κ := rfl
    have hdiff : tValve - tNow = (aNext - aPrev) / κ := by
      rw [htValve, abs_of_pos (sub_pos.mpr haLt)]
      ring
    rcases le_total tFail tValve with htv | htv
    · have htValveEq : valveTransitionTime tNow κ aPrev aNext = tValve := rfl
      rw [effectiveAccel_of_between ht htv, htValveEq, hdiff]
      have ha0 : aNext - aPrev ≠ 0 := (sub_pos.mpr haLt).ne'
      have hκ0 : κ ≠ 0 := hκ.ne'
      have heq : aPrev + (tFail - tNow) / ((aNext - aPrev) / κ) * (aNext - aPrev) =
          aPrev + κ * (tFail - tNow) := by
        field_simp
      have hle : aPrev + κ * (tFail - tNow) ≤ aNext := by
        have h1 : tFail - tNow ≤ (aNext - aPrev) / κ := by linarith
        have h2 : κ * (tFail - tNow) ≤ κ * ((aNext - aPrev) / κ) :=
          mul_le_mul_of_nonneg_left h1 hκ.le
        have h3 : κ * ((aNext - aPrev) / κ) = aNext - aPrev := mul_div_cancel₀ _ hκ0
        linarith
      rw [heq, min_eq_right hle]
    · rw [effectiveAccel_of_valve_le hκ htv]
      have h1 : (aNext - aPrev) / κ ≤ tFail - tNow := by linarith
      have h2 : κ * ((aNext - aPrev) / κ) ≤ κ * (tFail - tNow) :=
        mul_le_mul_of_nonneg_left h1 hκ.le
      have h3 : κ * ((aNext - aPrev) / κ) = aNext - aPrev := mul_div_cancel₀ _ hκ.ne'
      exact (min_eq_left (by linarith)).symm

/-- When `aNext ≤ aPrev` and `0 < κ`, for any `tNow ≤ tFail`, `effectiveAccel` equals
`max aNext (aPrev - κ * (tFail - tNow))`. -/
theorem effectiveAccel_eq_max {tNow κ aPrev aNext tFail : ℝ}
    (hκ : 0 < κ) (ha : aNext ≤ aPrev) (ht : tNow ≤ tFail) :
    effectiveAccel tNow κ aPrev aNext tFail = max aNext (aPrev - κ * (tFail - tNow)) := by
  rcases eq_or_lt_of_le ha with rfl | haLt
  · rw [effectiveAccel_self]
    have hnonneg : 0 ≤ κ * (tFail - tNow) := mul_nonneg hκ.le (sub_nonneg.mpr ht)
    exact (max_eq_left (by linarith)).symm
  · let tValve := valveTransitionTime tNow κ aPrev aNext
    have htValve : tValve = tNow + |aNext - aPrev| / κ := rfl
    have hdiff : tValve - tNow = (aPrev - aNext) / κ := by
      rw [htValve, abs_of_neg (sub_neg.mpr haLt)]
      ring
    rcases le_total tFail tValve with htv | htv
    · have htValveEq : valveTransitionTime tNow κ aPrev aNext = tValve := rfl
      rw [effectiveAccel_of_between ht htv, htValveEq, hdiff]
      have ha0 : aPrev - aNext ≠ 0 := (sub_pos.mpr haLt).ne'
      have hκ0 : κ ≠ 0 := hκ.ne'
      have heq : aPrev + (tFail - tNow) / ((aPrev - aNext) / κ) * (aNext - aPrev) =
          aPrev - κ * (tFail - tNow) := by
        field_simp
        ring
      have hge : aNext ≤ aPrev - κ * (tFail - tNow) := by
        have h1 : tFail - tNow ≤ (aPrev - aNext) / κ := by linarith
        have h2 : κ * (tFail - tNow) ≤ κ * ((aPrev - aNext) / κ) :=
          mul_le_mul_of_nonneg_left h1 hκ.le
        have h3 : κ * ((aPrev - aNext) / κ) = aPrev - aNext := mul_div_cancel₀ _ hκ0
        linarith
      rw [heq, max_eq_right hge]
    · rw [effectiveAccel_of_valve_le hκ htv]
      have h1 : (aPrev - aNext) / κ ≤ tFail - tNow := by linarith
      have h2 : κ * ((aPrev - aNext) / κ) ≤ κ * (tFail - tNow) :=
        mul_le_mul_of_nonneg_left h1 hκ.le
      have h3 : κ * ((aPrev - aNext) / κ) = aPrev - aNext := mul_div_cancel₀ _ hκ.ne'
      exact (max_eq_left (by linarith)).symm

/-- Global continuity of `effectiveAccel tNow κ aPrev aNext` in `tFail : ℝ` for `0 < κ`. -/
theorem continuous_effectiveAccel {tNow κ aPrev aNext : ℝ} (hκ : 0 < κ) :
    Continuous (effectiveAccel tNow κ aPrev aNext) := by
  rcases le_total aPrev aNext with ha | ha
  · have heq : effectiveAccel tNow κ aPrev aNext =
        fun tFail => min aNext (aPrev + κ * max (tFail - tNow) 0) := by
      ext tFail
      rcases le_total tFail tNow with ht | ht
      · rw [effectiveAccel_of_le_tNow ht, max_eq_right (sub_nonpos.mpr ht), mul_zero, add_zero,
          min_eq_right ha]
      · rw [effectiveAccel_eq_min hκ ha ht, max_eq_left (sub_nonneg.mpr ht)]
    rw [heq]
    fun_prop
  · have heq : effectiveAccel tNow κ aPrev aNext =
        fun tFail => max aNext (aPrev - κ * max (tFail - tNow) 0) := by
      ext tFail
      rcases le_total tFail tNow with ht | ht
      · rw [effectiveAccel_of_le_tNow ht, max_eq_right (sub_nonpos.mpr ht), mul_zero, sub_zero,
          max_eq_right ha]
      · rw [effectiveAccel_eq_max hκ ha ht, max_eq_left (sub_nonneg.mpr ht)]
    rw [heq]
    fun_prop

/-- Range bound: `effectiveAccel tNow κ aPrev aNext tFail` always lies in
`[min aPrev aNext, max aPrev aNext]`. -/
theorem effectiveAccel_mem_Icc (tNow κ aPrev aNext tFail : ℝ) :
    effectiveAccel tNow κ aPrev aNext tFail ∈ Icc (min aPrev aNext) (max aPrev aNext) := by
  rw [effectiveAccel_def]
  split_ifs with h1 h2
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · set tValve := valveTransitionTime tNow κ aPrev aNext
    have hlt1 : tNow < tFail := lt_of_not_ge h1
    have hlt2 : tFail < tValve := lt_of_not_ge h2
    have hdenPos : 0 < tValve - tNow := sub_pos.mpr (lt_trans hlt1 hlt2)
    set θ := (tFail - tNow) / (tValve - tNow)
    have hθNonneg : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlt1.le) hdenPos.le
    have hθLeOne : θ ≤ 1 := (div_le_one hdenPos).mpr (sub_le_sub_right hlt2.le tNow)
    have hconv : aPrev + θ * (aNext - aPrev) = (1 - θ) * aPrev + θ * aNext := by ring
    rw [hconv]
    constructor
    · calc
        min aPrev aNext = (1 - θ) * min aPrev aNext + θ * min aPrev aNext := by ring
        _ ≤ (1 - θ) * aPrev + θ * aNext :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hθLeOne))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hθNonneg)
    · calc
        (1 - θ) * aPrev + θ * aNext ≤ (1 - θ) * max aPrev aNext + θ * max aPrev aNext :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθLeOne))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθNonneg)
        _ = max aPrev aNext := by ring

/-- Two-parameter emergency stopping timing family
`σ(t, v₀, tFail, α(aPrev, aNext, tFail))`. -/
noncomputable def familyTiming (v₀ tNow κ aPrev aNext t tFail : ℝ) : ℝ :=
  stoppingTiming v₀ tFail (effectiveAccel tNow κ aPrev aNext tFail) t

/-- Definitional unfolding of `familyTiming`. -/
theorem familyTiming_def (v₀ tNow κ aPrev aNext t tFail : ℝ) :
    familyTiming v₀ tNow κ aPrev aNext t tFail =
      stoppingTiming v₀ tFail (effectiveAccel tNow κ aPrev aNext tFail) t :=
  rfl

/-- Joint continuity of `(t, tFail) ↦ familyTiming v₀ tNow κ aPrev aNext t tFail` on
`[tNow, tHzn] × [tNow, tPlan]` when `0 ≤ v₀`, `0 < κ`, `aPrev < 0`, and `aNext < 0`. -/
theorem continuousOn_familyTiming_uncurry {v₀ tNow tPlan tHzn κ aPrev aNext : ℝ}
    (hv : 0 ≤ v₀) (hκ : 0 < κ) (haPrev : aPrev < 0) (haNext : aNext < 0) :
    ContinuousOn (Function.uncurry (familyTiming v₀ tNow κ aPrev aNext))
      (Icc tNow tHzn ×ˢ Icc tNow tPlan) := by
  have haNeg : ∀ tFail : ℝ, effectiveAccel tNow κ aPrev aNext tFail < 0 := fun tFail =>
    lt_of_le_of_lt (effectiveAccel_mem_Icc tNow κ aPrev aNext tFail).2 (max_lt haPrev haNext)
  have heq : Function.uncurry (familyTiming v₀ tNow κ aPrev aNext) = fun p : ℝ × ℝ =>
      v₀ * min p.1 (stoppingTime v₀ p.2 (effectiveAccel tNow κ aPrev aNext p.2)) +
        effectiveAccel tNow κ aPrev aNext p.2 *
          (max (min p.1 (stoppingTime v₀ p.2 (effectiveAccel tNow κ aPrev aNext p.2)) - p.2) 0) ^
            2 / 2 := by
    ext ⟨t, tFail⟩
    exact stoppingTiming_eq_min_max hv (haNeg tFail)
  rw [heq]
  have hα : Continuous (fun p : ℝ × ℝ => effectiveAccel tNow κ aPrev aNext p.2) :=
    (continuous_effectiveAccel hκ).comp continuous_snd
  have hstop : Continuous (fun p : ℝ × ℝ =>
      stoppingTime v₀ p.2 (effectiveAccel tNow κ aPrev aNext p.2)) := by
    simp only [stoppingTime_def]
    exact continuous_snd.sub (continuous_const.div hα fun p => (haNeg p.2).ne)
  have hmin : Continuous (fun p : ℝ × ℝ =>
      min p.1 (stoppingTime v₀ p.2 (effectiveAccel tNow κ aPrev aNext p.2))) :=
    continuous_fst.min hstop
  refine Continuous.continuousOn ?_
  exact (continuous_const.mul hmin).add
    (((hα.mul (((hmin.sub continuous_snd).max continuous_const).pow 2))).div_const 2)

/-- Non-normalized expected risk penalty `⟨P(..., aNext, ...)⟩` obtained by integrating
`singleTrajectoryPenalty` over `tFail ∈ [tNow, tPlan]`. -/
noncomputable def expectedPenalty (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn v₀ κ aPrev aNext : ℝ) : ℝ :=
  ∫ tFail in tNow..tPlan,
    singleTrajectoryPenalty W tNow tHzn v₀ tFail (effectiveAccel tNow κ aPrev aNext tFail)

/-- Definitional unfolding of `expectedPenalty`. -/
theorem expectedPenalty_def (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn v₀ κ aPrev aNext : ℝ) :
    expectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext =
      ∫ tFail in tNow..tPlan,
        singleTrajectoryPenalty W tNow tHzn v₀ tFail (effectiveAccel tNow κ aPrev aNext tFail) :=
  rfl

/-- Normalized expected risk penalty `⟨P(..., aNext, ...)⟩ / (tPlan - tNow)` under uniform failure
time `tFail ~ U([tNow, tPlan])`. -/
noncomputable def normalizedExpectedPenalty
    (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn v₀ κ aPrev aNext : ℝ) : ℝ :=
  expectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext / (tPlan - tNow)

/-- Definitional unfolding of `normalizedExpectedPenalty`. -/
theorem normalizedExpectedPenalty_def (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn v₀ κ aPrev aNext : ℝ) :
    normalizedExpectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext =
      expectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext / (tPlan - tNow) :=
  rfl

/-- Global optimality predicate `aStar ∈ argmin_{aNext ∈ A} (1 / Δt_plan) ⟨P(..., aNext, ...)⟩`
for the emergency stop planning problem. -/
def IsOptimalDeceleration (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn v₀ κ aPrev : ℝ)
    (A : Set ℝ) (aStar : ℝ) : Prop :=
  aStar ∈ A ∧ IsMinOn (normalizedExpectedPenalty W tNow tPlan tHzn v₀ κ aPrev) A aStar

/-- Characterization of `IsOptimalDeceleration` in terms of membership in `A` and pointwise
inequality over `A`. -/
theorem isOptimalDeceleration_iff (W : ℝ → ℝ → ℝ) (tNow tPlan tHzn v₀ κ aPrev : ℝ)
    (A : Set ℝ) (aStar : ℝ) :
    IsOptimalDeceleration W tNow tPlan tHzn v₀ κ aPrev A aStar ↔
      aStar ∈ A ∧ ∀ aNext ∈ A,
        normalizedExpectedPenalty W tNow tPlan tHzn v₀ κ aPrev aStar ≤
          normalizedExpectedPenalty W tNow tPlan tHzn v₀ κ aPrev aNext :=
  Iff.rfl

/-- For a positive planning interval `tNow < tPlan`, minimizing `normalizedExpectedPenalty` over
`A` is equivalent to minimizing the non-normalized `expectedPenalty` over `A`. -/
theorem isOptimalDeceleration_iff_isMinOn_expectedPenalty
    (W : ℝ → ℝ → ℝ) {tNow tPlan : ℝ} (ht : tNow < tPlan)
    (tHzn v₀ κ aPrev : ℝ) (A : Set ℝ) (aStar : ℝ) :
    IsOptimalDeceleration W tNow tPlan tHzn v₀ κ aPrev A aStar ↔
      aStar ∈ A ∧ IsMinOn (expectedPenalty W tNow tPlan tHzn v₀ κ aPrev) A aStar := by
  have hpos : 0 < tPlan - tNow := sub_pos.mpr ht
  rw [IsOptimalDeceleration, isMinOn_iff, isMinOn_iff]
  refine and_congr_right fun _ => forall₂_congr fun aNext _ => ?_
  rw [normalizedExpectedPenalty_def, normalizedExpectedPenalty_def,
    div_le_div_iff_of_pos_right hpos]

/-- Benchmark non-vacuity check on the reference scenario (`v₀ = 15 m/s`, `aPrev = -2.2 m/s²`,
`aNext = -3.0 m/s²`, `κ = 100 m/s³`, `tNow = 0 s`, `tPlan = 0.25 s`, `tHzn = 10 s`): verifies
arc-length path--velocity decomposition, valve transition duration `0.008 s`, stopping distance
`37.5 m`, joint continuity of the trajectory family, and equivalence of normalized and unnormalized
expected risk minimization. -/
theorem benchmark_reference_scenario :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let path : PlanarTrajectory := fun s => s • e₀
    let σ : ℝ → ℝ := stoppingTiming 15 0 (-3.0)
    let ξ : PlanarTrajectory := fun t => σ t • e₀
    IsArcLengthPath path ∧
      IsPathVelocityDecomp ξ path σ ∧
      valveTransitionTime 0 100 (-2.2) (-3.0) = 0.008 ∧
      stoppingDist 15 0 (-3.0) = 37.5 ∧
      ContinuousOn (Function.uncurry (familyTiming 15 0 100 (-2.2) (-3.0)))
        (Icc 0 10 ×ˢ Icc 0 0.25) ∧
      (∀ W : ℝ → ℝ → ℝ, ∀ aStar : ℝ,
        IsOptimalDeceleration W 0 0.25 10 15 100 (-2.2) (Icc (-9) (-1)) aStar ↔
          aStar ∈ Icc (-9 : ℝ) (-1) ∧
            IsMinOn (expectedPenalty W 0 0.25 10 15 100 (-2.2)) (Icc (-9) (-1)) aStar) := by
  intro e₀ path σ ξ
  have hpath : IsArcLengthPath path := by
    intro s
    have hd : HasDerivAt path e₀ s := by simpa [path] using (hasDerivAt_id s).smul_const e₀
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    simp [e₀]
  refine ⟨hpath, ⟨hpath, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [valveTransitionTime_def]
    norm_num
  · rw [stoppingDist_def]
    norm_num
  · exact continuousOn_familyTiming_uncurry (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro W aStar
    exact isOptimalDeceleration_iff_isMinOn_expectedPenalty W (by norm_num) 10 15 100 (-2.2)
      (Icc (-9) (-1)) aStar

end Papers.arxiv_2405_08401
