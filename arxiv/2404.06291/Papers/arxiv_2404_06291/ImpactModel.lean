module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanjing Bao, Rachel Kuske, Daniil
   Yurchenko, Igor Belykh, "Computer-Assisted Global Analysis for Vibro-Impact Dynamics: A
   Reduced Smooth Maps Approach", arXiv:2404.06291, https://arxiv.org/abs/2404.06291. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TentLogistic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Vibro-Impact Pair Equations, Non-Dimensionalization, and Transcendental Return Maps

This module formalizes the canonical vibro-impact (VI) pair model (an externally forced capsule of
mass $M$ containing a freely moving ball subject to gravity and instantaneous restitution impacts
against the bottom membrane $\partial B$ and top membrane $\partial T$), its exact chain-rule
non-dimensionalization to relative displacement $Z(t) = X^*(t) - x^*(t)$, exact inter-impact ODE
integration and initial-value uniqueness on $[t_j, t_{j+1}]$, the four basic consecutive-impact
relations ($P_{\mathrm{BB}}, P_{\mathrm{BT}}, P_{\mathrm{TB}}, P_{\mathrm{TT}}$) and composed
first-return relation $P_{\mathrm{BTB}} = P_{\mathrm{TB}} \circ P_{\mathrm{BT}}$, the coupled
transcendental quadratic-equals-cosine impact equations under harmonic forcing
$F(\pi t + \psi) = \cos(\pi t + \psi)$, the $2\pi$-periodic impact phase
$\psi_j = (\pi t_j + \psi) \bmod 2\pi$, the logistic fixed-point diagonal slope criterion, and
concrete intended-domain witnesses of both $P_{\mathrm{BB}}$ and $P_{\mathrm{BTB}}$ under the
benchmark parameters.

## Main declarations

- `Papers.arxiv_2404_06291.capsuleImpactReset`, `Papers.arxiv_2404_06291.IsCapsuleMotionOn`,
  `Papers.arxiv_2404_06291.IsBallMotionOn`:
  instantaneous ball velocity reset law and dimensional capsule/ball Newton equations.
- `Papers.arxiv_2404_06291.dimensionlessTime`, `Papers.arxiv_2404_06291.dimensionlessDispScale`,
  `Papers.arxiv_2404_06291.dimensionlessVelScale`, `Papers.arxiv_2404_06291.dimensionlessGravity`,
  `Papers.arxiv_2404_06291.dimensionlessLength`, `Papers.arxiv_2404_06291.dimensionlessDisp`,
  `Papers.arxiv_2404_06291.dimensionlessVel`:
  non-dimensional time, displacement, velocity, gravity, and capsule-length scalings, together
  with `Papers.arxiv_2404_06291.hasDerivAt_dimensionless_relative` and
  `Papers.arxiv_2404_06291.capsuleImpactReset_nondim_iff`.
- `Papers.arxiv_2404_06291.vibroBenchR`, `Papers.arxiv_2404_06291.vibroBenchFnorm`,
  `Papers.arxiv_2404_06291.vibroBenchMass`, `Papers.arxiv_2404_06291.vibroBenchOmega`,
  `Papers.arxiv_2404_06291.vibroBenchBeta`, `Papers.arxiv_2404_06291.vibroBenchG`:
  benchmark physical parameters and exact simplified formulas
  `Papers.arxiv_2404_06291.dimensionlessLength_vibroBench` and
  `Papers.arxiv_2404_06291.dimensionlessGravity_vibroBench`.
- `Papers.arxiv_2404_06291.interImpactVel`, `Papers.arxiv_2404_06291.interImpactDisp`,
  `Papers.arxiv_2404_06291.hasDerivAt_interImpact_on_Icc`,
  `Papers.arxiv_2404_06291.eq_interImpact_on_Icc`:
  exact inter-impact relative velocity/displacement formulas and ODE IVP existence and uniqueness
  on $[t_j, t_{j+1}]$.
- `Papers.arxiv_2404_06291.IsConsecutiveImpactStep`, `Papers.arxiv_2404_06291.IsBBImpactStep`,
  `Papers.arxiv_2404_06291.IsBTImpactStep`, `Papers.arxiv_2404_06291.IsTBImpactStep`,
  `Papers.arxiv_2404_06291.IsTTImpactStep`, `Papers.arxiv_2404_06291.IsBTBReturnStep`:
  exact consecutive-impact relations and first-return composition $P_{\mathrm{BTB}}$.
- `Papers.arxiv_2404_06291.harmonicF1`, `Papers.arxiv_2404_06291.harmonicF2`,
  `Papers.arxiv_2404_06291.impactPhase`, `Papers.arxiv_2404_06291.harmonicVelStep`,
  `Papers.arxiv_2404_06291.btbMidVel`, `Papers.arxiv_2404_06291.btbReturnTime`,
  `Papers.arxiv_2404_06291.btbReturnPhase`, `Papers.arxiv_2404_06291.btbReturnVel`:
  harmonic forcing antiderivatives, quadratic-equals-cosine rearrangements for $P_{\mathrm{BB}}$,
  $P_{\mathrm{BT}}$, and $P_{\mathrm{TB}}$, $2\pi$-reduced impact phase, and functional
  $P_{\mathrm{BTB}}$ composition.
- `Papers.arxiv_2404_06291.isFixedPt_logisticMap_iff`,
  `Papers.arxiv_2404_06291.deriv_logisticMap_one_sub_inv`,
  `Papers.arxiv_2404_06291.abs_deriv_logisticMap_one_sub_inv_lt_one_iff`,
  `Papers.arxiv_2404_06291.one_lt_abs_deriv_logisticMap_one_sub_inv_iff`:
  fixed-point slope criterion for `Dynamics.logisticMap` at $x^* = 1 - 1/r$.
- `Papers.arxiv_2404_06291.exists_isBBImpactStep_vibroBench`,
  `Papers.arxiv_2404_06291.exists_isBTBReturnStep_vibroBench`:
  non-vacuous harmonic-forcing witnesses under the benchmark physical parameters.

## Source correspondence

- `SIADS_computer_assisted_global_analysis.tex`:
  - Section 2 (`\label{S2model}`, `\eqref{cyl_dim}`, `\eqref{ball_dim}`, `\eqref{simpact_dim}`):
    `Papers.arxiv_2404_06291.capsuleImpactReset`, `Papers.arxiv_2404_06291.capsuleImpactReset_zero`,
    `Papers.arxiv_2404_06291.capsuleImpactReset_one`,
    `Papers.arxiv_2404_06291.sub_capsuleImpactReset`,
    `Papers.arxiv_2404_06291.IsCapsuleMotionOn`, `Papers.arxiv_2404_06291.IsBallMotionOn`.
  - Section 2 (`\eqref{nondXYt}`, `\eqref{dimlessrel}`, `\eqref{eq_relative}`,
    `\eqref{eq_impact}`): `Papers.arxiv_2404_06291.dimensionlessTime`,
    `Papers.arxiv_2404_06291.dimensionlessDispScale`,
    `Papers.arxiv_2404_06291.dimensionlessVelScale`,
    `Papers.arxiv_2404_06291.dimensionlessGravity`,
    `Papers.arxiv_2404_06291.dimensionlessLength`, `Papers.arxiv_2404_06291.dimensionlessDisp`,
    `Papers.arxiv_2404_06291.dimensionlessVel`,
    `Papers.arxiv_2404_06291.hasDerivAt_dimensionless_relative`,
    `Papers.arxiv_2404_06291.hasDerivAt_relative_of_nondim_scaling`,
    `Papers.arxiv_2404_06291.capsuleImpactReset_nondim_iff`,
    `Papers.arxiv_2404_06291.bottom_membrane_nondim_iff`,
    `Papers.arxiv_2404_06291.top_membrane_nondim_iff`.
  - Section 2 (`\eqref{relvar}`, `\eqref{basicmapdZ}`, `\eqref{PBBt}`, `\eqref{PBBdZj+1}`,
    `\eqref{PBBt1}`, `\eqref{PBBtj1}`, line 185):
    `Papers.arxiv_2404_06291.interImpactVel`, `Papers.arxiv_2404_06291.interImpactDisp`,
    `Papers.arxiv_2404_06291.hasDerivAt_interImpact_on_Icc`,
    `Papers.arxiv_2404_06291.eq_interImpact_on_Icc`,
    `Papers.arxiv_2404_06291.IsConsecutiveImpactStep`,
    `Papers.arxiv_2404_06291.isConsecutiveImpactStep_iff_interImpact`,
    `Papers.arxiv_2404_06291.IsBBImpactStep`, `Papers.arxiv_2404_06291.IsBTImpactStep`,
    `Papers.arxiv_2404_06291.IsTBImpactStep`, `Papers.arxiv_2404_06291.IsTTImpactStep`,
    `Papers.arxiv_2404_06291.harmonicF1`, `Papers.arxiv_2404_06291.harmonicF2`,
    `Papers.arxiv_2404_06291.isBBImpactStep_harmonic_iff_expanded`,
    `Papers.arxiv_2404_06291.isBBImpactStep_harmonic_iff_quad_eq_cos`,
    `Papers.arxiv_2404_06291.impactPhase`,
    `Papers.arxiv_2404_06291.impactPhase_nonneg_and_lt_two_pi`,
    `Papers.arxiv_2404_06291.cos_impactPhase`, `Papers.arxiv_2404_06291.sin_impactPhase`.
  - Section 2, Remark 2.1 (`\label{num_bif}`): `Papers.arxiv_2404_06291.vibroBenchR`,
    `Papers.arxiv_2404_06291.vibroBenchFnorm`, `Papers.arxiv_2404_06291.vibroBenchMass`,
    `Papers.arxiv_2404_06291.vibroBenchOmega`, `Papers.arxiv_2404_06291.vibroBenchBeta`,
    `Papers.arxiv_2404_06291.vibroBenchG`,
    `Papers.arxiv_2404_06291.dimensionlessLength_vibroBench`,
    `Papers.arxiv_2404_06291.dimensionlessLength_vibroBench_pos`,
    `Papers.arxiv_2404_06291.dimensionlessGravity_vibroBench`,
    `Papers.arxiv_2404_06291.dimensionlessGravity_vibroBench_pos`.
  - Section 3 (`\label{S3return-map}`, `\eqref{exactmap}`):
    `Papers.arxiv_2404_06291.IsBTBReturnStep`,
    `Papers.arxiv_2404_06291.exists_isBBImpactStep_vibroBench`,
    `Papers.arxiv_2404_06291.exists_isBTBReturnStep_vibroBench`.
  - Section 3, Remark 3.3 (`\label{diagonals}`):
    `Papers.arxiv_2404_06291.logisticMap_one_sub_inv`,
    `Papers.arxiv_2404_06291.isFixedPt_logisticMap_iff`,
    `Papers.arxiv_2404_06291.hasDerivAt_logisticMap_one_sub_inv`,
    `Papers.arxiv_2404_06291.deriv_logisticMap_one_sub_inv`,
    `Papers.arxiv_2404_06291.abs_deriv_logisticMap_one_sub_inv_lt_one_iff`,
    `Papers.arxiv_2404_06291.one_lt_abs_deriv_logisticMap_one_sub_inv_iff`.
- `Supplements_computer_assisted_global_analysis.tex`:
  - Section I (`\eqref{p2zj1}`, `\eqref{p2map}`, `\eqref{p2tj1}`, `\eqref{p3j2}`,
    `\eqref{p3map}`, `\eqref{h1}`, `\eqref{h3}`, `\eqref{h5}`, lines 62--131):
    `Papers.arxiv_2404_06291.isBTImpactStep_harmonic_iff_diff`,
    `Papers.arxiv_2404_06291.isBTImpactStep_harmonic_iff_quad_eq_cos`,
    `Papers.arxiv_2404_06291.isTBImpactStep_harmonic_iff_diff`,
    `Papers.arxiv_2404_06291.isTBImpactStep_harmonic_iff_quad_eq_cos`,
    `Papers.arxiv_2404_06291.harmonicVelStep`, `Papers.arxiv_2404_06291.btbMidVel`,
    `Papers.arxiv_2404_06291.btbReturnTime`, `Papers.arxiv_2404_06291.btbReturnPhase`,
    `Papers.arxiv_2404_06291.btbReturnVel`,
    `Papers.arxiv_2404_06291.isBTBReturnStep_of_branch_selectors`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06291

open Set Function

/-! ### 1. Dimensional Equations and Instantaneous Impact Reset Law -/

section DimensionalModel

/-- Instantaneous post-impact ball velocity $\dot{x}^+ = -r \dot{x}^- + (1 + r) \dot{X}$ upon
colliding with a heavy capsule moving at velocity $\dot{X}$ with restitution coefficient $r$. -/
def capsuleImpactReset (r xdotMinus Xdot : ℝ) : ℝ := -r * xdotMinus + (1 + r) * Xdot

theorem capsuleImpactReset_def :
    capsuleImpactReset = fun r xdotMinus Xdot ↦ -r * xdotMinus + (1 + r) * Xdot := rfl

@[grind =] theorem capsuleImpactReset_apply (r xdotMinus Xdot : ℝ) :
    capsuleImpactReset r xdotMinus Xdot = -r * xdotMinus + (1 + r) * Xdot := rfl

/-- Perfectly inelastic specialization ($r = 0$): the ball adopts the capsule velocity $\dot{X}$. -/
@[simp, grind =] theorem capsuleImpactReset_zero (xdotMinus Xdot : ℝ) :
    capsuleImpactReset 0 xdotMinus Xdot = Xdot := by
  rw [capsuleImpactReset_apply]; ring

/-- Perfectly elastic specialization ($r = 1$): $\dot{x}^+ = -\dot{x}^- + 2 \dot{X}$. -/
@[simp, grind =] theorem capsuleImpactReset_one (xdotMinus Xdot : ℝ) :
    capsuleImpactReset 1 xdotMinus Xdot = -xdotMinus + 2 * Xdot := by
  rw [capsuleImpactReset_apply]; ring

/-- Zero-relative-velocity fixed point: when $\dot{x}^- = \dot{X}$, the reset leaves velocity
unchanged. -/
@[simp, grind =] theorem capsuleImpactReset_self (r Xdot : ℝ) :
    capsuleImpactReset r Xdot Xdot = Xdot := by
  rw [capsuleImpactReset_apply]; ring

/-- Relative velocity reversal across impact:
$\dot{X} - \dot{x}^+ = -r (\dot{X} - \dot{x}^-)$. -/
@[simp, grind =] theorem sub_capsuleImpactReset (r xdotMinus Xdot : ℝ) :
    Xdot - capsuleImpactReset r xdotMinus Xdot = -r * (Xdot - xdotMinus) := by
  rw [capsuleImpactReset_apply]; ring

/-- Dimensional Newton equation for the externally forced capsule of nonzero mass $M \ne 0$ on a
dimensional time set $s \subseteq \mathbb{R}$: $dX/d\tau = \dot{X}$ and
$d\dot{X}/d\tau = \hat{F}(\omega \tau + \psi) / M$ for every $\tau \in s$. -/
def IsCapsuleMotionOn (Fhat : ℝ → ℝ) (M ω ψ : ℝ) (X Xdot : ℝ → ℝ) (s : Set ℝ) : Prop :=
  M ≠ 0 ∧ ∀ τ ∈ s, HasDerivAt X (Xdot τ) τ ∧ HasDerivAt Xdot (Fhat (ω * τ + ψ) / M) τ

theorem isCapsuleMotionOn_def (Fhat : ℝ → ℝ) (M ω ψ : ℝ) (X Xdot : ℝ → ℝ) (s : Set ℝ) :
    IsCapsuleMotionOn Fhat M ω ψ X Xdot s =
      (M ≠ 0 ∧ ∀ τ ∈ s, HasDerivAt X (Xdot τ) τ ∧ HasDerivAt Xdot (Fhat (ω * τ + ψ) / M) τ) :=
  rfl

@[simp, grind =] theorem isCapsuleMotionOn_iff {Fhat : ℝ → ℝ} {M ω ψ : ℝ} {X Xdot : ℝ → ℝ}
    {s : Set ℝ} :
    IsCapsuleMotionOn Fhat M ω ψ X Xdot s ↔
      M ≠ 0 ∧ ∀ τ ∈ s, HasDerivAt X (Xdot τ) τ ∧ HasDerivAt Xdot (Fhat (ω * τ + ψ) / M) τ :=
  Iff.rfl

/-- Dimensional Newton equation for the freely moving ball inclined at angle $\beta$ under gravity
$g$ on a dimensional time set $s \subseteq \mathbb{R}$: $dx/d\tau = \dot{x}$ and
$d\dot{x}/d\tau = -g \sin \beta$ for every $\tau \in s$. -/
def IsBallMotionOn (g β : ℝ) (x xdot : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ τ ∈ s, HasDerivAt x (xdot τ) τ ∧ HasDerivAt xdot (-g * Real.sin β) τ

theorem isBallMotionOn_def (g β : ℝ) (x xdot : ℝ → ℝ) (s : Set ℝ) :
    IsBallMotionOn g β x xdot s =
      (∀ τ ∈ s, HasDerivAt x (xdot τ) τ ∧ HasDerivAt xdot (-g * Real.sin β) τ) := rfl

@[simp, grind =] theorem isBallMotionOn_iff {g β : ℝ} {x xdot : ℝ → ℝ} {s : Set ℝ} :
    IsBallMotionOn g β x xdot s ↔
      ∀ τ ∈ s, HasDerivAt x (xdot τ) τ ∧ HasDerivAt xdot (-g * Real.sin β) τ := Iff.rfl

end DimensionalModel

/-! ### 2. Non-Dimensionalization, Relative Motion, and Benchmark Parameters -/

section NonDimensionalization

/-- Dimensional time $\tau = (\pi / \omega) t$ associated with dimensionless time $t$ at angular
forcing frequency $\omega$. -/
noncomputable def dimensionlessTime (ω t : ℝ) : ℝ := (Real.pi / ω) * t

theorem dimensionlessTime_def (ω : ℝ) : dimensionlessTime ω = fun t ↦ (Real.pi / ω) * t := rfl
@[simp, grind =] theorem dimensionlessTime_apply (ω t : ℝ) :
    dimensionlessTime ω t = (Real.pi / ω) * t := rfl

/-- Characteristic displacement scale $\lVert \hat{F} \rVert \pi^2 / (M \omega^2)$ converting
dimensionless displacements to dimensional displacements. -/
noncomputable def dimensionlessDispScale (Fnorm M ω : ℝ) : ℝ :=
  Fnorm * Real.pi ^ 2 / (M * ω ^ 2)

theorem dimensionlessDispScale_def :
    dimensionlessDispScale = fun Fnorm M ω ↦ Fnorm * Real.pi ^ 2 / (M * ω ^ 2) := rfl
@[simp, grind =] theorem dimensionlessDispScale_apply (Fnorm M ω : ℝ) :
    dimensionlessDispScale Fnorm M ω = Fnorm * Real.pi ^ 2 / (M * ω ^ 2) := rfl

/-- Characteristic velocity scale $\lVert \hat{F} \rVert \pi / (M \omega)$ converting dimensionless
velocities to dimensional velocities. -/
noncomputable def dimensionlessVelScale (Fnorm M ω : ℝ) : ℝ :=
  Fnorm * Real.pi / (M * ω)

theorem dimensionlessVelScale_def :
    dimensionlessVelScale = fun Fnorm M ω ↦ Fnorm * Real.pi / (M * ω) := rfl
@[simp, grind =] theorem dimensionlessVelScale_apply (Fnorm M ω : ℝ) :
    dimensionlessVelScale Fnorm M ω = Fnorm * Real.pi / (M * ω) := rfl

/-- Dimensionless effective gravity $\bar{g} = M g \sin \beta / \lVert \hat{F} \rVert$. -/
noncomputable def dimensionlessGravity (M g β Fnorm : ℝ) : ℝ :=
  M * g * Real.sin β / Fnorm

theorem dimensionlessGravity_def :
    dimensionlessGravity = fun M g β Fnorm ↦ M * g * Real.sin β / Fnorm := rfl
@[simp, grind =] theorem dimensionlessGravity_apply (M g β Fnorm : ℝ) :
    dimensionlessGravity M g β Fnorm = M * g * Real.sin β / Fnorm := rfl

/-- Dimensionless capsule length $d = s M \omega^2 / (\lVert \hat{F} \rVert \pi^2)$ associated with
physical capsule length $s$. -/
noncomputable def dimensionlessLength (s M ω Fnorm : ℝ) : ℝ :=
  s * M * ω ^ 2 / (Fnorm * Real.pi ^ 2)

theorem dimensionlessLength_def :
    dimensionlessLength = fun s M ω Fnorm ↦ s * M * ω ^ 2 / (Fnorm * Real.pi ^ 2) := rfl
@[simp, grind =] theorem dimensionlessLength_apply (s M ω Fnorm : ℝ) :
    dimensionlessLength s M ω Fnorm = s * M * ω ^ 2 / (Fnorm * Real.pi ^ 2) := rfl

/-- Non-dimensionalized displacement profile
$y^*(t) = y((\pi / \omega) t) / (\lVert \hat{F} \rVert \pi^2 / (M \omega^2))$. -/
noncomputable def dimensionlessDisp (Fnorm M ω : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y (dimensionlessTime ω t) / dimensionlessDispScale Fnorm M ω

theorem dimensionlessDisp_def (Fnorm M ω : ℝ) (y : ℝ → ℝ) :
    dimensionlessDisp Fnorm M ω y =
      fun t ↦ y (dimensionlessTime ω t) / dimensionlessDispScale Fnorm M ω := rfl
@[simp, grind =] theorem dimensionlessDisp_apply (Fnorm M ω : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    dimensionlessDisp Fnorm M ω y t =
      y (dimensionlessTime ω t) / dimensionlessDispScale Fnorm M ω := rfl

/-- Non-dimensionalized velocity profile
$\dot{y}^*(t) = \dot{y}((\pi / \omega) t) / (\lVert \hat{F} \rVert \pi / (M \omega))$. -/
noncomputable def dimensionlessVel (Fnorm M ω : ℝ) (ydot : ℝ → ℝ) (t : ℝ) : ℝ :=
  ydot (dimensionlessTime ω t) / dimensionlessVelScale Fnorm M ω

theorem dimensionlessVel_def (Fnorm M ω : ℝ) (ydot : ℝ → ℝ) :
    dimensionlessVel Fnorm M ω ydot =
      fun t ↦ ydot (dimensionlessTime ω t) / dimensionlessVelScale Fnorm M ω := rfl
@[simp, grind =] theorem dimensionlessVel_apply (Fnorm M ω : ℝ) (ydot : ℝ → ℝ) (t : ℝ) :
    dimensionlessVel Fnorm M ω ydot t =
      ydot (dimensionlessTime ω t) / dimensionlessVelScale Fnorm M ω := rfl

/-- Nonvanishing of the displacement scale whenever $F_{\mathrm{norm}} \ne 0$, $M \ne 0$, and
$\omega \ne 0$. -/
theorem dimensionlessDispScale_ne_zero {Fnorm M ω : ℝ}
    (hFnorm : Fnorm ≠ 0) (hM : M ≠ 0) (hω : ω ≠ 0) :
    dimensionlessDispScale Fnorm M ω ≠ 0 := by
  rw [dimensionlessDispScale_apply]
  exact div_ne_zero (mul_ne_zero hFnorm (pow_ne_zero 2 Real.pi_ne_zero))
    (mul_ne_zero hM (pow_ne_zero 2 hω))

/-- Nonvanishing of the velocity scale whenever $F_{\mathrm{norm}} \ne 0$, $M \ne 0$, and
$\omega \ne 0$. -/
theorem dimensionlessVelScale_ne_zero {Fnorm M ω : ℝ}
    (hFnorm : Fnorm ≠ 0) (hM : M ≠ 0) (hω : ω ≠ 0) :
    dimensionlessVelScale Fnorm M ω ≠ 0 := by
  rw [dimensionlessVelScale_apply]
  exact div_ne_zero (mul_ne_zero hFnorm Real.pi_ne_zero) (mul_ne_zero hM hω)

private lemma hasDerivAt_dimensionlessTime (ω t : ℝ) :
    HasDerivAt (dimensionlessTime ω) (Real.pi / ω) t := by
  rw [dimensionlessTime_def]
  exact ((hasDerivAt_id' t).const_mul (Real.pi / ω)).congr_deriv (by ring)

private lemma hasDerivAt_dimensionlessDisp {Fnorm M ω : ℝ} {y ydot : ℝ → ℝ} {t : ℝ}
    (hFnorm : Fnorm ≠ 0) (hM : M ≠ 0) (hω : ω ≠ 0)
    (hy : HasDerivAt y (ydot (dimensionlessTime ω t)) (dimensionlessTime ω t)) :
    HasDerivAt (dimensionlessDisp Fnorm M ω y) (dimensionlessVel Fnorm M ω ydot t) t := by
  rw [dimensionlessDisp_def, dimensionlessVel_apply]
  have hcomp : HasDerivAt (fun u ↦ y (dimensionlessTime ω u))
      (ydot (dimensionlessTime ω t) * (Real.pi / ω)) t :=
    hy.comp t (hasDerivAt_dimensionlessTime ω t)
  refine (hcomp.div_const (dimensionlessDispScale Fnorm M ω)).congr_deriv ?_
  rw [dimensionlessDispScale_apply, dimensionlessVelScale_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **Chain-rule non-dimensionalization of the relative equation**: if $(X, \dot{X})$ satisfies
`Dynamics.IsCapsuleMotionOn` and $(x, \dot{x})$ satisfies `Dynamics.IsBallMotionOn` on $s$, then at
every dimensionless time $t$ with $\tau = (\pi / \omega) t \in s$ (for $\omega \ne 0$ and
$F_{\mathrm{norm}} \ne 0$), the dimensionless relative displacement
$Z(t) = X^*(t) - x^*(t)$ and velocity $\dot{Z}(t) = \dot{X}^*(t) - \dot{x}^*(t)$ satisfy
$\dot{Z}(t) = dZ/dt$ and
$d\dot{Z}/dt = \hat{F}(\pi t + \psi) / F_{\mathrm{norm}} + \bar{g}$. -/
theorem hasDerivAt_dimensionless_relative
    {Fhat : ℝ → ℝ} {Fnorm M ω ψ g β : ℝ} {X Xdot x xdot : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hω : ω ≠ 0) (hFnorm : Fnorm ≠ 0)
    (hCap : IsCapsuleMotionOn Fhat M ω ψ X Xdot s)
    (hBall : IsBallMotionOn g β x xdot s)
    (ht : dimensionlessTime ω t ∈ s) :
    HasDerivAt
        (fun u ↦ dimensionlessDisp Fnorm M ω X u - dimensionlessDisp Fnorm M ω x u)
        (dimensionlessVel Fnorm M ω Xdot t - dimensionlessVel Fnorm M ω xdot t) t ∧
      HasDerivAt
        (fun u ↦ dimensionlessVel Fnorm M ω Xdot u - dimensionlessVel Fnorm M ω xdot u)
        (Fhat (Real.pi * t + ψ) / Fnorm + dimensionlessGravity M g β Fnorm) t := by
  rcases hCap with ⟨hM, hCapOn⟩
  rcases hCapOn _ ht with ⟨hX, hXdot⟩
  rcases hBall _ ht with ⟨hx, hxdot⟩
  refine ⟨(hasDerivAt_dimensionlessDisp hFnorm hM hω hX).fun_sub
    (hasDerivAt_dimensionlessDisp hFnorm hM hω hx), ?_⟩
  have harg : ω * dimensionlessTime ω t + ψ = Real.pi * t + ψ := by
    rw [dimensionlessTime_apply]; field_simp
  rw [harg] at hXdot
  have hXvel : HasDerivAt (dimensionlessVel Fnorm M ω Xdot)
      ((Fhat (Real.pi * t + ψ) / M) * (Real.pi / ω) / dimensionlessVelScale Fnorm M ω) t := by
    rw [dimensionlessVel_def]
    exact (hXdot.comp t (hasDerivAt_dimensionlessTime ω t)).div_const _
  have hxvel : HasDerivAt (dimensionlessVel Fnorm M ω xdot)
      ((-g * Real.sin β) * (Real.pi / ω) / dimensionlessVelScale Fnorm M ω) t := by
    rw [dimensionlessVel_def]
    exact (hxdot.comp t (hasDerivAt_dimensionlessTime ω t)).div_const _
  refine (hXvel.fun_sub hxvel).congr_deriv ?_
  rw [dimensionlessVelScale_apply, dimensionlessGravity_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Multiplicative scaling formulation of chain-rule non-dimensionalization: for any dimensionless
profiles $X^*, \dot{X}^*, x^*, \dot{x}^*$ satisfying the multiplicative scaling identities for all
$u \in \mathbb{R}$, the relative variables $Z = X^* - x^*$ and $\dot{Z} = \dot{X}^* - \dot{x}^*$
satisfy $dZ/dt = \dot{Z}(t)$ and
$d\dot{Z}/dt = \hat{F}(\pi t + \psi) / F_{\mathrm{norm}} + \bar{g}$. -/
theorem hasDerivAt_relative_of_nondim_scaling
    {Fhat : ℝ → ℝ} {Fnorm M ω ψ g β : ℝ}
    {X Xdot x xdot Xstar Xstardot xstar xstardot : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hω : ω ≠ 0) (hFnorm : Fnorm ≠ 0)
    (hCap : IsCapsuleMotionOn Fhat M ω ψ X Xdot s)
    (hBall : IsBallMotionOn g β x xdot s)
    (hX : ∀ u, X (dimensionlessTime ω u) = dimensionlessDispScale Fnorm M ω * Xstar u)
    (hXdot : ∀ u, Xdot (dimensionlessTime ω u) = dimensionlessVelScale Fnorm M ω * Xstardot u)
    (hx : ∀ u, x (dimensionlessTime ω u) = dimensionlessDispScale Fnorm M ω * xstar u)
    (hxdot : ∀ u, xdot (dimensionlessTime ω u) = dimensionlessVelScale Fnorm M ω * xstardot u)
    (ht : dimensionlessTime ω t ∈ s) :
    HasDerivAt (fun u ↦ Xstar u - xstar u) (Xstardot t - xstardot t) t ∧
      HasDerivAt (fun u ↦ Xstardot u - xstardot u)
        (Fhat (Real.pi * t + ψ) / Fnorm + dimensionlessGravity M g β Fnorm) t := by
  have hM : M ≠ 0 := hCap.1
  have hds : dimensionlessDispScale Fnorm M ω ≠ 0 := dimensionlessDispScale_ne_zero hFnorm hM hω
  have hvs : dimensionlessVelScale Fnorm M ω ≠ 0 := dimensionlessVelScale_ne_zero hFnorm hM hω
  have hXeq : Xstar = dimensionlessDisp Fnorm M ω X := by
    ext u; rw [dimensionlessDisp_apply, hX u, mul_div_cancel_left₀ _ hds]
  have hxEq : xstar = dimensionlessDisp Fnorm M ω x := by
    ext u; rw [dimensionlessDisp_apply, hx u, mul_div_cancel_left₀ _ hds]
  have hXdoteq : Xstardot = dimensionlessVel Fnorm M ω Xdot := by
    ext u; rw [dimensionlessVel_apply, hXdot u, mul_div_cancel_left₀ _ hvs]
  have hxdoteq : xstardot = dimensionlessVel Fnorm M ω xdot := by
    ext u; rw [dimensionlessVel_apply, hxdot u, mul_div_cancel_left₀ _ hvs]
  subst hXeq hxEq hXdoteq hxdoteq
  exact hasDerivAt_dimensionless_relative hω hFnorm hCap hBall ht

/-- Non-dimensionalization of the instantaneous impact velocity law: under nonzero
$F_{\mathrm{norm}}$, $M$, and $\omega$, the dimensional reset
$\dot{x}^+ = -r \dot{x}^- + (1 + r) \dot{X}$ is equivalent to the dimensionless relative velocity
reversal $\dot{Z}^+ = -r \dot{Z}^-$. -/
theorem capsuleImpactReset_nondim_iff
    {Fnorm M ω r Xstardot xstardotMinus xstardotPlus : ℝ}
    (hFnorm : Fnorm ≠ 0) (hM : M ≠ 0) (hω : ω ≠ 0) :
    dimensionlessVelScale Fnorm M ω * xstardotPlus =
        capsuleImpactReset r (dimensionlessVelScale Fnorm M ω * xstardotMinus)
          (dimensionlessVelScale Fnorm M ω * Xstardot) ↔
      Xstardot - xstardotPlus = -r * (Xstardot - xstardotMinus) := by
  have hvs : dimensionlessVelScale Fnorm M ω ≠ 0 := dimensionlessVelScale_ne_zero hFnorm hM hω
  rw [capsuleImpactReset_apply]
  constructor <;> intro h
  · apply mul_left_cancel₀ hvs; linear_combination -h
  · linear_combination -dimensionlessVelScale Fnorm M ω * h

/-- Bottom membrane ($\partial B$) position equivalence: under nonzero $F_{\mathrm{norm}}$, $M$, and
$\omega$, a dimensional offset $X - x = s / 2$ is equivalent to the dimensionless relative position
$X^* - x^* = d / 2$ where $d = \text{`dimensionlessLength` } s\, M\, \omega\, F_{\mathrm{norm}}$. -/
theorem bottom_membrane_nondim_iff {s Fnorm M ω Xstar xstar : ℝ}
    (hFnorm : Fnorm ≠ 0) (hM : M ≠ 0) (hω : ω ≠ 0) :
    dimensionlessDispScale Fnorm M ω * Xstar - dimensionlessDispScale Fnorm M ω * xstar = s / 2 ↔
      Xstar - xstar = dimensionlessLength s M ω Fnorm / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hprod :
      dimensionlessDispScale Fnorm M ω * (dimensionlessLength s M ω Fnorm / 2) = s / 2 := by
    rw [dimensionlessDispScale_apply, dimensionlessLength_apply]; field_simp
  have hds : dimensionlessDispScale Fnorm M ω ≠ 0 := dimensionlessDispScale_ne_zero hFnorm hM hω
  rw [← hprod, ← mul_sub]
  exact mul_right_inj' hds

/-- Top membrane ($\partial T$) position equivalence: under nonzero $F_{\mathrm{norm}}$, $M$, and
$\omega$, a dimensional offset $X - x = -(s / 2)$ is equivalent to the dimensionless relative
position $X^* - x^* = -(d / 2)$ where
$d = \text{`dimensionlessLength` } s\, M\, \omega\, F_{\mathrm{norm}}$. -/
theorem top_membrane_nondim_iff {s Fnorm M ω Xstar xstar : ℝ}
    (hFnorm : Fnorm ≠ 0) (hM : M ≠ 0) (hω : ω ≠ 0) :
    dimensionlessDispScale Fnorm M ω * Xstar -
        dimensionlessDispScale Fnorm M ω * xstar = -(s / 2) ↔
      Xstar - xstar = -(dimensionlessLength s M ω Fnorm / 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hprod :
      dimensionlessDispScale Fnorm M ω * (-(dimensionlessLength s M ω Fnorm / 2)) = -(s / 2) := by
    rw [dimensionlessDispScale_apply, dimensionlessLength_apply]; field_simp
  have hds : dimensionlessDispScale Fnorm M ω ≠ 0 := dimensionlessDispScale_ne_zero hFnorm hM hω
  rw [← hprod, ← mul_sub]
  exact mul_right_inj' hds

/-- Benchmark restitution coefficient $r = 1/2$. -/
noncomputable def vibroBenchR : ℝ := 1 / 2
theorem vibroBenchR_def : vibroBenchR = 1 / 2 := rfl

/-- Benchmark forcing norm $\lVert \hat{F} \rVert = 5$ (in $\mathrm{N}$). -/
def vibroBenchFnorm : ℝ := 5
theorem vibroBenchFnorm_def : vibroBenchFnorm = 5 := rfl

/-- Benchmark capsule mass $M = 124.5\;\mathrm{g} = 1245 / 10000\;\mathrm{kg}$. -/
noncomputable def vibroBenchMass : ℝ := 1245 / 10000
theorem vibroBenchMass_def : vibroBenchMass = 1245 / 10000 := rfl

/-- Benchmark angular forcing frequency $\omega = 5 \pi$. -/
noncomputable def vibroBenchOmega : ℝ := 5 * Real.pi
theorem vibroBenchOmega_def : vibroBenchOmega = 5 * Real.pi := rfl

/-- Benchmark capsule inclination angle $\beta = \pi / 3$. -/
noncomputable def vibroBenchBeta : ℝ := Real.pi / 3
theorem vibroBenchBeta_def : vibroBenchBeta = Real.pi / 3 := rfl

/-- Benchmark gravitational acceleration $g = 9.8\;\mathrm{m/s^2} = 98 / 10$. -/
noncomputable def vibroBenchG : ℝ := 98 / 10
theorem vibroBenchG_def : vibroBenchG = 98 / 10 := rfl

/-- Exact simplified formula for the dimensionless capsule length under the benchmark parameters:
$d = (249 / 400) s$. -/
theorem dimensionlessLength_vibroBench (s : ℝ) :
    dimensionlessLength s vibroBenchMass vibroBenchOmega vibroBenchFnorm = (249 / 400) * s := by
  rw [dimensionlessLength_apply, vibroBenchMass_def, vibroBenchOmega_def, vibroBenchFnorm_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Strict positivity of the dimensionless capsule length $d$ under the benchmark parameters for
every positive physical length $s > 0$. -/
theorem dimensionlessLength_vibroBench_pos {s : ℝ} (hs : 0 < s) :
    0 < dimensionlessLength s vibroBenchMass vibroBenchOmega vibroBenchFnorm := by
  rw [dimensionlessLength_vibroBench]; linarith

/-- Exact simplified formula for the dimensionless gravity under the benchmark parameters:
$\bar{g} = (12201 / 100000) \sqrt{3}$. -/
theorem dimensionlessGravity_vibroBench :
    dimensionlessGravity vibroBenchMass vibroBenchG vibroBenchBeta vibroBenchFnorm =
      (12201 / 100000) * Real.sqrt 3 := by
  rw [dimensionlessGravity_apply, vibroBenchMass_def, vibroBenchG_def, vibroBenchBeta_def,
    vibroBenchFnorm_def, Real.sin_pi_div_three]
  ring

/-- Strict positivity of the dimensionless gravity $\bar{g}$ under the benchmark parameters. -/
theorem dimensionlessGravity_vibroBench_pos :
    0 < dimensionlessGravity vibroBenchMass vibroBenchG vibroBenchBeta vibroBenchFnorm := by
  rw [dimensionlessGravity_vibroBench]; positivity

end NonDimensionalization

/-! ### 3. Exact Inter-Impact ODE Integration and Initial-Value Uniqueness -/

section InterImpactODE

/-- Exact inter-impact dimensionless relative velocity
$\dot{Z}(t) = -r \dot{Z}_j + \bar{g} (t - t_j) + F_1(t) - F_1(t_j)$ following an impact at $t_j$. -/
def interImpactVel (r Zdotj gbar : ℝ) (F1 : ℝ → ℝ) (tj t : ℝ) : ℝ :=
  -r * Zdotj + gbar * (t - tj) + F1 t - F1 tj

theorem interImpactVel_def (r Zdotj gbar : ℝ) (F1 : ℝ → ℝ) (tj : ℝ) :
    interImpactVel r Zdotj gbar F1 tj =
      fun t ↦ -r * Zdotj + gbar * (t - tj) + F1 t - F1 tj := rfl
@[simp, grind =] theorem interImpactVel_apply (r Zdotj gbar : ℝ) (F1 : ℝ → ℝ) (tj t : ℝ) :
    interImpactVel r Zdotj gbar F1 tj t =
      -r * Zdotj + gbar * (t - tj) + F1 t - F1 tj := rfl

/-- Initial value of `Dynamics.interImpactVel` at $t = t_j$ equals $-r \dot{Z}_j$. -/
theorem interImpactVel_self (r Zdotj gbar : ℝ) (F1 : ℝ → ℝ) (tj : ℝ) :
    interImpactVel r Zdotj gbar F1 tj tj = -r * Zdotj := by
  rw [interImpactVel_apply]; ring

/-- Exact inter-impact dimensionless relative displacement
$Z(t) = Z_j - r \dot{Z}_j (t - t_j) + (\bar{g} / 2) (t - t_j)^2 + F_2(t) - F_2(t_j) -
F_1(t_j) (t - t_j)$ following an impact at $t_j$. -/
noncomputable def interImpactDisp (Zj r Zdotj gbar : ℝ) (F1 F2 : ℝ → ℝ) (tj t : ℝ) : ℝ :=
  Zj - r * Zdotj * (t - tj) + (gbar / 2) * (t - tj) ^ 2 + F2 t - F2 tj - F1 tj * (t - tj)

theorem interImpactDisp_def (Zj r Zdotj gbar : ℝ) (F1 F2 : ℝ → ℝ) (tj : ℝ) :
    interImpactDisp Zj r Zdotj gbar F1 F2 tj =
      fun t ↦ Zj - r * Zdotj * (t - tj) + (gbar / 2) * (t - tj) ^ 2 +
        F2 t - F2 tj - F1 tj * (t - tj) := rfl
@[simp, grind =] theorem interImpactDisp_apply (Zj r Zdotj gbar : ℝ) (F1 F2 : ℝ → ℝ) (tj t : ℝ) :
    interImpactDisp Zj r Zdotj gbar F1 F2 tj t =
      Zj - r * Zdotj * (t - tj) + (gbar / 2) * (t - tj) ^ 2 +
        F2 t - F2 tj - F1 tj * (t - tj) := rfl

/-- Initial value of `Dynamics.interImpactDisp` at $t = t_j$ equals $Z_j$. -/
theorem interImpactDisp_self (Zj r Zdotj gbar : ℝ) (F1 F2 : ℝ → ℝ) (tj : ℝ) :
    interImpactDisp Zj r Zdotj gbar F1 F2 tj tj = Zj := by
  rw [interImpactDisp_apply]; ring

/-- Pointwise derivative of `Dynamics.interImpactVel` whenever $F_1'(t) = F(\pi t + \psi)$. -/
theorem hasDerivAt_interImpactVel {r Zdotj gbar ψ : ℝ} {F F1 : ℝ → ℝ} {tj t : ℝ}
    (hF1 : HasDerivAt F1 (F (Real.pi * t + ψ)) t) :
    HasDerivAt (interImpactVel r Zdotj gbar F1 tj) (F (Real.pi * t + ψ) + gbar) t := by
  rw [interImpactVel_def]
  have hlin : HasDerivAt (fun u ↦ -r * Zdotj + gbar * (u - tj)) (gbar * 1) t :=
    (((hasDerivAt_id' t).sub_const tj).const_mul gbar).const_add (-r * Zdotj)
  exact ((hlin.fun_add hF1).sub_const (F1 tj)).congr_deriv (by ring)

/-- Pointwise derivative of `Dynamics.interImpactDisp` whenever $F_2'(t) = F_1(t)$. -/
theorem hasDerivAt_interImpactDisp {Zj r Zdotj gbar : ℝ} {F1 F2 : ℝ → ℝ} {tj t : ℝ}
    (hF2 : HasDerivAt F2 (F1 t) t) :
    HasDerivAt (interImpactDisp Zj r Zdotj gbar F1 F2 tj)
      (interImpactVel r Zdotj gbar F1 tj t) t := by
  rw [interImpactDisp_def, interImpactVel_apply]
  have hsub : HasDerivAt (fun u ↦ u - tj) 1 t := (hasDerivAt_id' t).sub_const tj
  have hquad : HasDerivAt (fun u ↦ (gbar / 2) * (u - tj) ^ 2) (gbar * (t - tj)) t :=
    ((hsub.pow 2).const_mul (gbar / 2)).congr_deriv (by ring)
  have hbase : HasDerivAt (fun u ↦ Zj - r * Zdotj * (u - tj) + (gbar / 2) * (u - tj) ^ 2)
      (-r * Zdotj + gbar * (t - tj)) t :=
    (((hasDerivAt_const t Zj).fun_sub (hsub.const_mul (r * Zdotj))).fun_add hquad).congr_deriv
      (by ring)
  have htail : HasDerivAt (fun u ↦ F1 tj * (u - tj)) (F1 tj * 1) t :=
    hsub.const_mul (F1 tj)
  exact (((hbase.fun_add hF2).sub_const (F2 tj)).fun_sub htail).congr_deriv (by ring)

/-- **Exact inter-impact IVP verification on $[t_j, t_{j+1}]$**: if $F_1' = F(\pi \cdot + \psi)$
and $F_2' = F_1$ on $[t_j, t_{j+1}]$, then `(interImpactDisp, interImpactVel)` satisfies the
post-impact initial conditions $Z(t_j) = Z_j$, $\dot{Z}(t_j) = -r \dot{Z}_j$ and the relative ODE
system on $[t_j, t_{j+1}]$. -/
theorem hasDerivAt_interImpact_on_Icc {Zj r Zdotj gbar ψ : ℝ} {F F1 F2 : ℝ → ℝ} {tj tj1 : ℝ}
    (hAntideriv : ∀ t ∈ Icc tj tj1,
      HasDerivAt F1 (F (Real.pi * t + ψ)) t ∧ HasDerivAt F2 (F1 t) t) :
    interImpactDisp Zj r Zdotj gbar F1 F2 tj tj = Zj ∧
      interImpactVel r Zdotj gbar F1 tj tj = -r * Zdotj ∧
      ∀ t ∈ Icc tj tj1,
        HasDerivAt (interImpactDisp Zj r Zdotj gbar F1 F2 tj)
          (interImpactVel r Zdotj gbar F1 tj t) t ∧
        HasDerivAt (interImpactVel r Zdotj gbar F1 tj)
          (F (Real.pi * t + ψ) + gbar) t :=
  ⟨interImpactDisp_self Zj r Zdotj gbar F1 F2 tj,
    interImpactVel_self r Zdotj gbar F1 tj,
    fun t ht ↦ ⟨hasDerivAt_interImpactDisp (hAntideriv t ht).2,
      hasDerivAt_interImpactVel (hAntideriv t ht).1⟩⟩

private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ u ∈ Icc a b, HasDerivAt f 0 u) {t : ℝ} (ht : t ∈ Icc a b) :
    f t = f a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hcont : ContinuousOn f (Icc a t) :=
      fun u hu ↦ (hf u (hsub hu)).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont
      (fun u hu ↦ hf u (hsub (Ioo_subset_Icc_self hu)))
    have hne : t - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub_eq : f t - f a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    exact sub_eq_zero.mp hsub_eq

/-- **Uniqueness of the inter-impact IVP on $[t_j, t_{j+1}]$**: any pair $(Z, \dot{Z})$ satisfying
$Z(t_j) = Z_j$, $\dot{Z}(t_j) = -r \dot{Z}_j$, and the relative ODE system on $[t_j, t_{j+1}]$
coincides pointwise on $[t_j, t_{j+1}]$ with `(interImpactDisp, interImpactVel)`. -/
theorem eq_interImpact_on_Icc {Zj r Zdotj gbar ψ : ℝ} {F F1 F2 Z Zdot : ℝ → ℝ} {tj tj1 : ℝ}
    (hAntideriv : ∀ t ∈ Icc tj tj1,
      HasDerivAt F1 (F (Real.pi * t + ψ)) t ∧ HasDerivAt F2 (F1 t) t)
    (hZ0 : Z tj = Zj)
    (hZdot0 : Zdot tj = -r * Zdotj)
    (hODE : ∀ t ∈ Icc tj tj1,
      HasDerivAt Z (Zdot t) t ∧ HasDerivAt Zdot (F (Real.pi * t + ψ) + gbar) t) :
    ∀ t ∈ Icc tj tj1,
      Z t = interImpactDisp Zj r Zdotj gbar F1 F2 tj t ∧
        Zdot t = interImpactVel r Zdotj gbar F1 tj t := by
  have hVelZero : ∀ u ∈ Icc tj tj1,
      HasDerivAt (fun s ↦ Zdot s - interImpactVel r Zdotj gbar F1 tj s) 0 u := fun u hu ↦
    ((hODE u hu).2.fun_sub
      (hasDerivAt_interImpactVel (r := r) (Zdotj := Zdotj) (tj := tj)
        (hAntideriv u hu).1)).congr_deriv (sub_self _)
  have hVelEq : ∀ u ∈ Icc tj tj1, Zdot u = interImpactVel r Zdotj gbar F1 tj u := by
    intro u hu
    have h0 : Zdot u - interImpactVel r Zdotj gbar F1 tj u =
        Zdot tj - interImpactVel r Zdotj gbar F1 tj tj :=
      eq_of_hasDerivAt_zero_on_Icc hVelZero hu
    rw [hZdot0, interImpactVel_self, sub_self] at h0
    exact sub_eq_zero.mp h0
  have hDispZero : ∀ u ∈ Icc tj tj1,
      HasDerivAt (fun s ↦ Z s - interImpactDisp Zj r Zdotj gbar F1 F2 tj s) 0 u := by
    intro u hu
    have hd1 : HasDerivAt Z (interImpactVel r Zdotj gbar F1 tj u) u :=
      hVelEq u hu ▸ (hODE u hu).1
    exact (hd1.fun_sub
      (hasDerivAt_interImpactDisp (Zj := Zj) (r := r) (Zdotj := Zdotj) (gbar := gbar) (tj := tj)
        (hAntideriv u hu).2)).congr_deriv (sub_self _)
  intro t ht
  refine ⟨?_, hVelEq t ht⟩
  have h0 : Z t - interImpactDisp Zj r Zdotj gbar F1 F2 tj t =
      Z tj - interImpactDisp Zj r Zdotj gbar F1 F2 tj tj :=
    eq_of_hasDerivAt_zero_on_Icc hDispZero ht
  rw [hZ0, interImpactDisp_self, sub_self] at h0
  exact sub_eq_zero.mp h0

/-- Endpoint evaluation of the unique inter-impact IVP solution at $t_{j+1}$ when
$t_j \le t_{j+1}$. -/
theorem eq_interImpact_at_right {Zj r Zdotj gbar ψ : ℝ} {F F1 F2 Z Zdot : ℝ → ℝ} {tj tj1 : ℝ}
    (htj : tj ≤ tj1)
    (hAntideriv : ∀ t ∈ Icc tj tj1,
      HasDerivAt F1 (F (Real.pi * t + ψ)) t ∧ HasDerivAt F2 (F1 t) t)
    (hZ0 : Z tj = Zj)
    (hZdot0 : Zdot tj = -r * Zdotj)
    (hODE : ∀ t ∈ Icc tj tj1,
      HasDerivAt Z (Zdot t) t ∧ HasDerivAt Zdot (F (Real.pi * t + ψ) + gbar) t) :
    Z tj1 = interImpactDisp Zj r Zdotj gbar F1 F2 tj tj1 ∧
      Zdot tj1 = interImpactVel r Zdotj gbar F1 tj tj1 :=
  eq_interImpact_on_Icc hAntideriv hZ0 hZdot0 hODE tj1 ⟨htj, le_rfl⟩

end InterImpactODE

/-! ### 4. Consecutive-Impact Relations and First-Return Maps -/

section ImpactRelations

/-- Exact relation between consecutive impact states $(\dot{Z}_j, t_j)$ at relative position
$Z_{\mathrm{start}}$ and $(\dot{Z}_{j+1}, t_{j+1})$ at relative position $Z_{\mathrm{end}}$ with
$t_j < t_{j+1}$. -/
def IsConsecutiveImpactStep (r gbar Zstart Zend : ℝ) (F1 F2 : ℝ → ℝ)
    (Zdotj tj Zdotj1 tj1 : ℝ) : Prop :=
  tj < tj1 ∧
    Zdotj1 = -r * Zdotj + gbar * (tj1 - tj) + F1 tj1 - F1 tj ∧
    Zend = Zstart - r * Zdotj * (tj1 - tj) + (gbar / 2) * (tj1 - tj) ^ 2 +
      F2 tj1 - F2 tj - F1 tj * (tj1 - tj)

theorem isConsecutiveImpactStep_def (r gbar Zstart Zend : ℝ) (F1 F2 : ℝ → ℝ)
    (Zdotj tj Zdotj1 tj1 : ℝ) :
    IsConsecutiveImpactStep r gbar Zstart Zend F1 F2 Zdotj tj Zdotj1 tj1 =
      (tj < tj1 ∧
        Zdotj1 = -r * Zdotj + gbar * (tj1 - tj) + F1 tj1 - F1 tj ∧
        Zend = Zstart - r * Zdotj * (tj1 - tj) + (gbar / 2) * (tj1 - tj) ^ 2 +
          F2 tj1 - F2 tj - F1 tj * (tj1 - tj)) := rfl

@[simp, grind =] theorem isConsecutiveImpactStep_iff {r gbar Zstart Zend : ℝ} {F1 F2 : ℝ → ℝ}
    {Zdotj tj Zdotj1 tj1 : ℝ} :
    IsConsecutiveImpactStep r gbar Zstart Zend F1 F2 Zdotj tj Zdotj1 tj1 ↔
      tj < tj1 ∧
        Zdotj1 = -r * Zdotj + gbar * (tj1 - tj) + F1 tj1 - F1 tj ∧
        Zend = Zstart - r * Zdotj * (tj1 - tj) + (gbar / 2) * (tj1 - tj) ^ 2 +
          F2 tj1 - F2 tj - F1 tj * (tj1 - tj) := Iff.rfl

/-- Equivalence between `Dynamics.IsConsecutiveImpactStep` and endpoint evaluation of the integrated
inter-impact solution `(interImpactDisp, interImpactVel)` at $t_{j+1} > t_j$. -/
theorem isConsecutiveImpactStep_iff_interImpact {r gbar Zstart Zend : ℝ} {F1 F2 : ℝ → ℝ}
    {Zdotj tj Zdotj1 tj1 : ℝ} :
    IsConsecutiveImpactStep r gbar Zstart Zend F1 F2 Zdotj tj Zdotj1 tj1 ↔
      tj < tj1 ∧
        Zdotj1 = interImpactVel r Zdotj gbar F1 tj tj1 ∧
        Zend = interImpactDisp Zstart r Zdotj gbar F1 F2 tj tj1 := Iff.rfl

/-- Equivalence between `Dynamics.IsConsecutiveImpactStep` and endpoint evaluation $(Z(t_{j+1}),
\dot{Z}(t_{j+1}))$ of any solution $(Z, \dot{Z})$ to the inter-impact IVP on $[t_j, t_{j+1}]$. -/
theorem isConsecutiveImpactStep_iff_ode_endpoint
    {Zstart Zend r Zdotj gbar ψ Zdotj1 tj tj1 : ℝ} {F F1 F2 Z Zdot : ℝ → ℝ}
    (hAntideriv : ∀ t ∈ Icc tj tj1,
      HasDerivAt F1 (F (Real.pi * t + ψ)) t ∧ HasDerivAt F2 (F1 t) t)
    (hZ0 : Z tj = Zstart)
    (hZdot0 : Zdot tj = -r * Zdotj)
    (hODE : ∀ t ∈ Icc tj tj1,
      HasDerivAt Z (Zdot t) t ∧ HasDerivAt Zdot (F (Real.pi * t + ψ) + gbar) t) :
    IsConsecutiveImpactStep r gbar Zstart Zend F1 F2 Zdotj tj Zdotj1 tj1 ↔
      tj < tj1 ∧ Zdotj1 = Zdot tj1 ∧ Zend = Z tj1 := by
  rw [isConsecutiveImpactStep_iff_interImpact]
  constructor
  · rintro ⟨hlt, hV, hD⟩
    obtain ⟨hZ1, hZdot1⟩ := eq_interImpact_at_right hlt.le hAntideriv hZ0 hZdot0 hODE
    exact ⟨hlt, hV.trans hZdot1.symm, hD.trans hZ1.symm⟩
  · rintro ⟨hlt, hV, hD⟩
    obtain ⟨hZ1, hZdot1⟩ := eq_interImpact_at_right hlt.le hAntideriv hZ0 hZdot0 hODE
    exact ⟨hlt, hV.trans hZdot1, hD.trans hZ1⟩

/-- Consecutive bottom-to-bottom impact relation $P_{\mathrm{BB}}$ ($\partial B \to \partial B$,
from $+d/2$ to $+d/2$). -/
def IsBBImpactStep (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj1 tj1 : ℝ) : Prop :=
  IsConsecutiveImpactStep r gbar (d / 2) (d / 2) F1 F2 Zdotj tj Zdotj1 tj1

theorem isBBImpactStep_def (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj1 tj1 : ℝ) :
    IsBBImpactStep r gbar d F1 F2 Zdotj tj Zdotj1 tj1 =
      IsConsecutiveImpactStep r gbar (d / 2) (d / 2) F1 F2 Zdotj tj Zdotj1 tj1 := rfl
@[simp, grind =] theorem isBBImpactStep_iff {r gbar d : ℝ} {F1 F2 : ℝ → ℝ}
    {Zdotj tj Zdotj1 tj1 : ℝ} :
    IsBBImpactStep r gbar d F1 F2 Zdotj tj Zdotj1 tj1 ↔
      IsConsecutiveImpactStep r gbar (d / 2) (d / 2) F1 F2 Zdotj tj Zdotj1 tj1 := Iff.rfl

/-- Consecutive bottom-to-top impact relation $P_{\mathrm{BT}}$ ($\partial B \to \partial T$, from
$+d/2$ to $-d/2$). -/
def IsBTImpactStep (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj1 tj1 : ℝ) : Prop :=
  IsConsecutiveImpactStep r gbar (d / 2) (-(d / 2)) F1 F2 Zdotj tj Zdotj1 tj1

theorem isBTImpactStep_def (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj1 tj1 : ℝ) :
    IsBTImpactStep r gbar d F1 F2 Zdotj tj Zdotj1 tj1 =
      IsConsecutiveImpactStep r gbar (d / 2) (-(d / 2)) F1 F2 Zdotj tj Zdotj1 tj1 := rfl
@[simp, grind =] theorem isBTImpactStep_iff {r gbar d : ℝ} {F1 F2 : ℝ → ℝ}
    {Zdotj tj Zdotj1 tj1 : ℝ} :
    IsBTImpactStep r gbar d F1 F2 Zdotj tj Zdotj1 tj1 ↔
      IsConsecutiveImpactStep r gbar (d / 2) (-(d / 2)) F1 F2 Zdotj tj Zdotj1 tj1 := Iff.rfl

/-- Consecutive top-to-bottom impact relation $P_{\mathrm{TB}}$ ($\partial T \to \partial B$, from
$-d/2$ to $+d/2$). -/
def IsTBImpactStep (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj1 tj1 : ℝ) : Prop :=
  IsConsecutiveImpactStep r gbar (-(d / 2)) (d / 2) F1 F2 Zdotj tj Zdotj1 tj1

theorem isTBImpactStep_def (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj1 tj1 : ℝ) :
    IsTBImpactStep r gbar d F1 F2 Zdotj tj Zdotj1 tj1 =
      IsConsecutiveImpactStep r gbar (-(d / 2)) (d / 2) F1 F2 Zdotj tj Zdotj1 tj1 := rfl
@[simp, grind =] theorem isTBImpactStep_iff {r gbar d : ℝ} {F1 F2 : ℝ → ℝ}
    {Zdotj tj Zdotj1 tj1 : ℝ} :
    IsTBImpactStep r gbar d F1 F2 Zdotj tj Zdotj1 tj1 ↔
      IsConsecutiveImpactStep r gbar (-(d / 2)) (d / 2) F1 F2 Zdotj tj Zdotj1 tj1 := Iff.rfl

/-- Consecutive top-to-top impact relation $P_{\mathrm{TT}}$ ($\partial T \to \partial T$, from
$-d/2$ to $-d/2$). -/
def IsTTImpactStep (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj1 tj1 : ℝ) : Prop :=
  IsConsecutiveImpactStep r gbar (-(d / 2)) (-(d / 2)) F1 F2 Zdotj tj Zdotj1 tj1

theorem isTTImpactStep_def (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj1 tj1 : ℝ) :
    IsTTImpactStep r gbar d F1 F2 Zdotj tj Zdotj1 tj1 =
      IsConsecutiveImpactStep r gbar (-(d / 2)) (-(d / 2)) F1 F2 Zdotj tj Zdotj1 tj1 := rfl
@[simp, grind =] theorem isTTImpactStep_iff {r gbar d : ℝ} {F1 F2 : ℝ → ℝ}
    {Zdotj tj Zdotj1 tj1 : ℝ} :
    IsTTImpactStep r gbar d F1 F2 Zdotj tj Zdotj1 tj1 ↔
      IsConsecutiveImpactStep r gbar (-(d / 2)) (-(d / 2)) F1 F2 Zdotj tj Zdotj1 tj1 := Iff.rfl

/-- Composed bottom-top-bottom first-return relation
$P_{\mathrm{BTB}} = P_{\mathrm{TB}} \circ P_{\mathrm{BT}}$ ($\partial B \to \partial T \to
\partial B$) from $(\dot{Z}_j, t_j)$ to $(\dot{Z}_{j+2}, t_{j+2})$ via an intermediate top-membrane
impact $(\dot{Z}_{\mathrm{mid}}, t_{\mathrm{mid}})$. -/
def IsBTBReturnStep (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj2 tj2 : ℝ) : Prop :=
  ∃ ZdotMid tMid,
    IsBTImpactStep r gbar d F1 F2 Zdotj tj ZdotMid tMid ∧
      IsTBImpactStep r gbar d F1 F2 ZdotMid tMid Zdotj2 tj2

theorem isBTBReturnStep_def (r gbar d : ℝ) (F1 F2 : ℝ → ℝ) (Zdotj tj Zdotj2 tj2 : ℝ) :
    IsBTBReturnStep r gbar d F1 F2 Zdotj tj Zdotj2 tj2 =
      (∃ ZdotMid tMid,
        IsBTImpactStep r gbar d F1 F2 Zdotj tj ZdotMid tMid ∧
          IsTBImpactStep r gbar d F1 F2 ZdotMid tMid Zdotj2 tj2) := rfl
@[simp, grind =] theorem isBTBReturnStep_iff {r gbar d : ℝ} {F1 F2 : ℝ → ℝ}
    {Zdotj tj Zdotj2 tj2 : ℝ} :
    IsBTBReturnStep r gbar d F1 F2 Zdotj tj Zdotj2 tj2 ↔
      ∃ ZdotMid tMid,
        IsBTImpactStep r gbar d F1 F2 Zdotj tj ZdotMid tMid ∧
          IsTBImpactStep r gbar d F1 F2 ZdotMid tMid Zdotj2 tj2 := Iff.rfl

end ImpactRelations

/-! ### 5. Harmonic Forcing Transcendental Equations and $2\pi$-Reduced Impact Phase -/

section HarmonicForcing

/-- First antiderivative $F_1(t) = \sin(\pi t + \psi) / \pi$ of unit-norm harmonic forcing
$F(\pi t + \psi) = \cos(\pi t + \psi)$. -/
noncomputable def harmonicF1 (ψ t : ℝ) : ℝ := Real.sin (Real.pi * t + ψ) / Real.pi

theorem harmonicF1_def (ψ : ℝ) : harmonicF1 ψ = fun t ↦ Real.sin (Real.pi * t + ψ) / Real.pi := rfl
@[simp, grind =] theorem harmonicF1_apply (ψ t : ℝ) :
    harmonicF1 ψ t = Real.sin (Real.pi * t + ψ) / Real.pi := rfl

/-- Second antiderivative $F_2(t) = -\cos(\pi t + \psi) / \pi^2$ of unit-norm harmonic forcing
$F(\pi t + \psi) = \cos(\pi t + \psi)$. -/
noncomputable def harmonicF2 (ψ t : ℝ) : ℝ := -Real.cos (Real.pi * t + ψ) / Real.pi ^ 2

theorem harmonicF2_def (ψ : ℝ) :
    harmonicF2 ψ = fun t ↦ -Real.cos (Real.pi * t + ψ) / Real.pi ^ 2 := rfl
@[simp, grind =] theorem harmonicF2_apply (ψ t : ℝ) :
    harmonicF2 ψ t = -Real.cos (Real.pi * t + ψ) / Real.pi ^ 2 := rfl

/-- Derivative identity $F_1'(t) = \cos(\pi t + \psi)$ for `Dynamics.harmonicF1`. -/
theorem hasDerivAt_harmonicF1 (ψ t : ℝ) :
    HasDerivAt (harmonicF1 ψ) (Real.cos (Real.pi * t + ψ)) t := by
  rw [harmonicF1_def]
  have hlin : HasDerivAt (fun u ↦ Real.pi * u + ψ) Real.pi t :=
    (((hasDerivAt_id' t).const_mul Real.pi).add_const ψ).congr_deriv (by ring)
  refine (((Real.hasDerivAt_sin (Real.pi * t + ψ)).comp t hlin).div_const Real.pi).congr_deriv ?_
  exact mul_div_cancel_right₀ _ Real.pi_ne_zero

/-- Derivative identity $F_2'(t) = F_1(t)$ for `Dynamics.harmonicF2`. -/
theorem hasDerivAt_harmonicF2 (ψ t : ℝ) :
    HasDerivAt (harmonicF2 ψ) (harmonicF1 ψ t) t := by
  rw [harmonicF2_def, harmonicF1_apply]
  have hlin : HasDerivAt (fun u ↦ Real.pi * u + ψ) Real.pi t :=
    (((hasDerivAt_id' t).const_mul Real.pi).add_const ψ).congr_deriv (by ring)
  have hcos : HasDerivAt (fun u ↦ -Real.cos (Real.pi * u + ψ))
      (Real.sin (Real.pi * t + ψ) * Real.pi) t :=
    hlin.cos.fun_neg.congr_deriv (by ring)
  refine (hcos.div_const (Real.pi ^ 2)).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma harmonic_disp_quad_iff {r gbar ψ Zstart Zend Zdotj tj tj1 : ℝ} :
    Zend = Zstart - r * Zdotj * (tj1 - tj) + (gbar / 2) * (tj1 - tj) ^ 2 +
        harmonicF2 ψ tj1 - harmonicF2 ψ tj - harmonicF1 ψ tj * (tj1 - tj) ↔
      (gbar / 2) * tj1 ^ 2 -
          (r * Zdotj + gbar * tj + Real.sin (Real.pi * tj + ψ) / Real.pi) * tj1 +
          ((Zstart - Zend) + r * Zdotj * tj + (gbar / 2) * tj ^ 2 +
            Real.cos (Real.pi * tj + ψ) / Real.pi ^ 2 +
            (tj / Real.pi) * Real.sin (Real.pi * tj + ψ)) =
        Real.cos (Real.pi * tj1 + ψ) / Real.pi ^ 2 := by
  rw [harmonicF1_apply, harmonicF2_apply, harmonicF2_apply]
  constructor <;> intro h <;> linear_combination -h

/-- Expanded harmonic-forcing characterization of $P_{\mathrm{BB}}$ separating $t_{j+1}$ and $t_j$
terms in both velocity and displacement equations. -/
theorem isBBImpactStep_harmonic_iff_expanded {r gbar d ψ Zdotj tj Zdotj1 tj1 : ℝ} :
    IsBBImpactStep r gbar d (harmonicF1 ψ) (harmonicF2 ψ) Zdotj tj Zdotj1 tj1 ↔
      tj < tj1 ∧
        Zdotj1 = -r * Zdotj + gbar * tj1 - gbar * tj +
          Real.sin (Real.pi * tj1 + ψ) / Real.pi - Real.sin (Real.pi * tj + ψ) / Real.pi ∧
        0 = -r * Zdotj * tj1 + r * Zdotj * tj + (gbar / 2) * tj1 ^ 2 - gbar * tj1 * tj +
          (gbar / 2) * tj ^ 2 - Real.cos (Real.pi * tj1 + ψ) / Real.pi ^ 2 +
          Real.cos (Real.pi * tj + ψ) / Real.pi ^ 2 -
          (Real.sin (Real.pi * tj + ψ) / Real.pi) * tj1 +
          (Real.sin (Real.pi * tj + ψ) / Real.pi) * tj := by
  rw [isBBImpactStep_iff, isConsecutiveImpactStep_iff, harmonicF1_apply, harmonicF1_apply,
    harmonicF2_apply, harmonicF2_apply]
  refine and_congr_right' (and_congr ?_ ?_)
  · constructor <;> intro h <;> linear_combination h
  · constructor <;> intro h <;> linear_combination h

/-- Quadratic-equals-cosine transcendental characterization of $P_{\mathrm{BB}}$ under harmonic
forcing. -/
theorem isBBImpactStep_harmonic_iff_quad_eq_cos {r gbar d ψ Zdotj tj Zdotj1 tj1 : ℝ} :
    IsBBImpactStep r gbar d (harmonicF1 ψ) (harmonicF2 ψ) Zdotj tj Zdotj1 tj1 ↔
      tj < tj1 ∧
        Zdotj1 = -r * Zdotj + gbar * (tj1 - tj) +
          (Real.sin (Real.pi * tj1 + ψ) - Real.sin (Real.pi * tj + ψ)) / Real.pi ∧
        (gbar / 2) * tj1 ^ 2 -
            (r * Zdotj + gbar * tj + Real.sin (Real.pi * tj + ψ) / Real.pi) * tj1 +
            (r * Zdotj * tj + (gbar / 2) * tj ^ 2 +
              Real.cos (Real.pi * tj + ψ) / Real.pi ^ 2 +
              (tj / Real.pi) * Real.sin (Real.pi * tj + ψ)) =
          Real.cos (Real.pi * tj1 + ψ) / Real.pi ^ 2 := by
  rw [isBBImpactStep_iff, isConsecutiveImpactStep_iff, harmonic_disp_quad_iff, sub_self, zero_add,
    harmonicF1_apply, harmonicF1_apply]
  refine and_congr_right' (and_congr ?_ Iff.rfl)
  constructor <;> intro h <;> linear_combination h

/-- Difference-form characterization of $P_{\mathrm{BT}}$ under harmonic forcing with displacement
change $-d$. -/
theorem isBTImpactStep_harmonic_iff_diff {r gbar d ψ Zdotj tj Zdotj1 tj1 : ℝ} :
    IsBTImpactStep r gbar d (harmonicF1 ψ) (harmonicF2 ψ) Zdotj tj Zdotj1 tj1 ↔
      tj < tj1 ∧
        Zdotj1 = -r * Zdotj + gbar * (tj1 - tj) +
          (Real.sin (Real.pi * tj1 + ψ) - Real.sin (Real.pi * tj + ψ)) / Real.pi ∧
        -d = -r * Zdotj * (tj1 - tj) + (gbar / 2) * (tj1 - tj) ^ 2 -
          (Real.cos (Real.pi * tj1 + ψ) - Real.cos (Real.pi * tj + ψ)) / Real.pi ^ 2 -
          ((tj1 - tj) / Real.pi) * Real.sin (Real.pi * tj + ψ) := by
  rw [isBTImpactStep_iff, isConsecutiveImpactStep_iff, harmonicF1_apply, harmonicF1_apply,
    harmonicF2_apply, harmonicF2_apply]
  refine and_congr_right' (and_congr ?_ ?_)
  · constructor <;> intro h <;> linear_combination h
  · constructor <;> intro h <;> linear_combination h

/-- Quadratic-equals-cosine transcendental characterization of $P_{\mathrm{BT}}$ under harmonic
forcing, shifting the constant term by $+d$. -/
theorem isBTImpactStep_harmonic_iff_quad_eq_cos {r gbar d ψ Zdotj tj Zdotj1 tj1 : ℝ} :
    IsBTImpactStep r gbar d (harmonicF1 ψ) (harmonicF2 ψ) Zdotj tj Zdotj1 tj1 ↔
      tj < tj1 ∧
        Zdotj1 = -r * Zdotj + gbar * (tj1 - tj) +
          (Real.sin (Real.pi * tj1 + ψ) - Real.sin (Real.pi * tj + ψ)) / Real.pi ∧
        (gbar / 2) * tj1 ^ 2 -
            (r * Zdotj + gbar * tj + Real.sin (Real.pi * tj + ψ) / Real.pi) * tj1 +
            (d + r * Zdotj * tj + (gbar / 2) * tj ^ 2 +
              Real.cos (Real.pi * tj + ψ) / Real.pi ^ 2 +
              (tj / Real.pi) * Real.sin (Real.pi * tj + ψ)) =
          Real.cos (Real.pi * tj1 + ψ) / Real.pi ^ 2 := by
  rw [isBTImpactStep_iff, isConsecutiveImpactStep_iff, harmonic_disp_quad_iff,
    show d / 2 - -(d / 2) = d by ring, harmonicF1_apply, harmonicF1_apply]
  refine and_congr_right' (and_congr ?_ Iff.rfl)
  constructor <;> intro h <;> linear_combination h

/-- Difference-form characterization of $P_{\mathrm{TB}}$ under harmonic forcing with displacement
change $+d$. -/
theorem isTBImpactStep_harmonic_iff_diff {r gbar d ψ Zdotj1 tj1 Zdotj2 tj2 : ℝ} :
    IsTBImpactStep r gbar d (harmonicF1 ψ) (harmonicF2 ψ) Zdotj1 tj1 Zdotj2 tj2 ↔
      tj1 < tj2 ∧
        Zdotj2 = -r * Zdotj1 + gbar * (tj2 - tj1) +
          (Real.sin (Real.pi * tj2 + ψ) - Real.sin (Real.pi * tj1 + ψ)) / Real.pi ∧
        d = -r * Zdotj1 * (tj2 - tj1) + (gbar / 2) * (tj2 - tj1) ^ 2 -
          (Real.cos (Real.pi * tj2 + ψ) - Real.cos (Real.pi * tj1 + ψ)) / Real.pi ^ 2 -
          ((tj2 - tj1) / Real.pi) * Real.sin (Real.pi * tj1 + ψ) := by
  rw [isTBImpactStep_iff, isConsecutiveImpactStep_iff, harmonicF1_apply, harmonicF1_apply,
    harmonicF2_apply, harmonicF2_apply]
  refine and_congr_right' (and_congr ?_ ?_)
  · constructor <;> intro h <;> linear_combination h
  · constructor <;> intro h <;> linear_combination h

/-- Quadratic-equals-cosine transcendental characterization of $P_{\mathrm{TB}}$ under harmonic
forcing, shifting the constant term by $-d$. -/
theorem isTBImpactStep_harmonic_iff_quad_eq_cos {r gbar d ψ Zdotj1 tj1 Zdotj2 tj2 : ℝ} :
    IsTBImpactStep r gbar d (harmonicF1 ψ) (harmonicF2 ψ) Zdotj1 tj1 Zdotj2 tj2 ↔
      tj1 < tj2 ∧
        Zdotj2 = -r * Zdotj1 + gbar * (tj2 - tj1) +
          (Real.sin (Real.pi * tj2 + ψ) - Real.sin (Real.pi * tj1 + ψ)) / Real.pi ∧
        (gbar / 2) * tj2 ^ 2 -
            (r * Zdotj1 + gbar * tj1 + Real.sin (Real.pi * tj1 + ψ) / Real.pi) * tj2 +
            (-d + r * Zdotj1 * tj1 + (gbar / 2) * tj1 ^ 2 +
              Real.cos (Real.pi * tj1 + ψ) / Real.pi ^ 2 +
              (tj1 / Real.pi) * Real.sin (Real.pi * tj1 + ψ)) =
          Real.cos (Real.pi * tj2 + ψ) / Real.pi ^ 2 := by
  rw [isTBImpactStep_iff, isConsecutiveImpactStep_iff, harmonic_disp_quad_iff,
    show -(d / 2) - d / 2 = -d by ring, harmonicF1_apply, harmonicF1_apply]
  refine and_congr_right' (and_congr ?_ Iff.rfl)
  constructor <;> intro h <;> linear_combination h

/-- Impact phase $\psi_j = (\pi t_j + \psi) - 2\pi \lfloor (\pi t_j + \psi) / (2\pi) \rfloor \in
[0, 2\pi)$ reducing the forcing argument $\pi t_j + \psi$ modulo the forcing period $2\pi$. -/
noncomputable def impactPhase (ψ t : ℝ) : ℝ :=
  Real.pi * t + ψ - 2 * Real.pi * ⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋

theorem impactPhase_def (ψ : ℝ) :
    impactPhase ψ =
      fun t ↦ Real.pi * t + ψ - 2 * Real.pi * ⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋ := rfl
@[grind =] theorem impactPhase_apply (ψ t : ℝ) :
    impactPhase ψ t =
      Real.pi * t + ψ - 2 * Real.pi * ⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋ := rfl

/-- Fundamental domain bounds $0 \le \text{`impactPhase` } \psi\, t < 2\pi$. -/
theorem impactPhase_nonneg_and_lt_two_pi (ψ t : ℝ) :
    0 ≤ impactPhase ψ t ∧ impactPhase ψ t < 2 * Real.pi := by
  rw [impactPhase_apply]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hle : (⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ Real.pi * t + ψ :=
    (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hlt : Real.pi * t + ψ <
      ((⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  exact ⟨by linarith, by linarith⟩

/-- Membership of `Dynamics.impactPhase` in $[0, 2\pi)$. -/
theorem impactPhase_mem_Ico (ψ t : ℝ) :
    impactPhase ψ t ∈ Ico 0 (2 * Real.pi) :=
  impactPhase_nonneg_and_lt_two_pi ψ t

/-- Cosine invariance under $2\pi$-phase reduction:
$\cos(\text{`impactPhase` } \psi\, t) = \cos(\pi t + \psi)$. -/
@[simp] theorem cos_impactPhase (ψ t : ℝ) :
    Real.cos (impactPhase ψ t) = Real.cos (Real.pi * t + ψ) := by
  rw [impactPhase_apply, show Real.pi * t + ψ -
      2 * Real.pi * (⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋ : ℝ) =
    (Real.pi * t + ψ) - (⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) by ring]
  exact Real.cos_sub_int_mul_two_pi _ _

/-- Sine invariance under $2\pi$-phase reduction:
$\sin(\text{`impactPhase` } \psi\, t) = \sin(\pi t + \psi)$. -/
@[simp] theorem sin_impactPhase (ψ t : ℝ) :
    Real.sin (impactPhase ψ t) = Real.sin (Real.pi * t + ψ) := by
  rw [impactPhase_apply, show Real.pi * t + ψ -
      2 * Real.pi * (⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋ : ℝ) =
    (Real.pi * t + ψ) - (⌊(Real.pi * t + ψ) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) by ring]
  exact Real.sin_sub_int_mul_two_pi _ _

/-- Explicit three-argument velocity update map
$h_2(\dot{Z}, t_{\mathrm{next}}, t_{\mathrm{curr}}) = -r \dot{Z} + \bar{g} (t_{\mathrm{next}} -
t_{\mathrm{curr}}) + (\sin(\pi t_{\mathrm{next}} + \psi) - \sin(\pi t_{\mathrm{curr}} + \psi)) /
\pi$ shared by $h_2$ and $h_7$ under harmonic forcing. -/
noncomputable def harmonicVelStep (r gbar ψ Zdot tNext tCurr : ℝ) : ℝ :=
  -r * Zdot + gbar * (tNext - tCurr) +
    (Real.sin (Real.pi * tNext + ψ) - Real.sin (Real.pi * tCurr + ψ)) / Real.pi

theorem harmonicVelStep_def (r gbar ψ : ℝ) :
    harmonicVelStep r gbar ψ = fun Zdot tNext tCurr ↦
      -r * Zdot + gbar * (tNext - tCurr) +
        (Real.sin (Real.pi * tNext + ψ) - Real.sin (Real.pi * tCurr + ψ)) / Real.pi := rfl
@[simp, grind =] theorem harmonicVelStep_apply (r gbar ψ Zdot tNext tCurr : ℝ) :
    harmonicVelStep r gbar ψ Zdot tNext tCurr =
      -r * Zdot + gbar * (tNext - tCurr) +
        (Real.sin (Real.pi * tNext + ψ) - Real.sin (Real.pi * tCurr + ψ)) / Real.pi := rfl

/-- Intermediate top-impact velocity $h_3(\dot{Z}_j, t_j) = h_2(\dot{Z}_j, h_1(\dot{Z}_j, t_j),
t_j)$ induced by a bottom-to-top impact time selector $h_1$. -/
noncomputable def btbMidVel (r gbar ψ : ℝ) (h1 : ℝ → ℝ → ℝ) (Zdotj tj : ℝ) : ℝ :=
  harmonicVelStep r gbar ψ Zdotj (h1 Zdotj tj) tj

theorem btbMidVel_def (r gbar ψ : ℝ) (h1 : ℝ → ℝ → ℝ) :
    btbMidVel r gbar ψ h1 = fun Zdotj tj ↦ harmonicVelStep r gbar ψ Zdotj (h1 Zdotj tj) tj := rfl
@[simp, grind =] theorem btbMidVel_apply (r gbar ψ : ℝ) (h1 : ℝ → ℝ → ℝ) (Zdotj tj : ℝ) :
    btbMidVel r gbar ψ h1 Zdotj tj = harmonicVelStep r gbar ψ Zdotj (h1 Zdotj tj) tj := rfl

/-- Composed bottom-return impact time $h_5(\dot{Z}_j, t_j) = h_4(h_3(\dot{Z}_j, t_j),
h_1(\dot{Z}_j, t_j))$ induced by branch time selectors $h_1$ (for $P_{\mathrm{BT}}$) and $h_4$ (for
$P_{\mathrm{TB}}$). -/
noncomputable def btbReturnTime (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) (Zdotj tj : ℝ) : ℝ :=
  h4 (btbMidVel r gbar ψ h1 Zdotj tj) (h1 Zdotj tj)

theorem btbReturnTime_def (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) :
    btbReturnTime r gbar ψ h1 h4 =
      fun Zdotj tj ↦ h4 (btbMidVel r gbar ψ h1 Zdotj tj) (h1 Zdotj tj) := rfl
@[simp, grind =] theorem btbReturnTime_apply (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) (Zdotj tj : ℝ) :
    btbReturnTime r gbar ψ h1 h4 Zdotj tj =
      h4 (btbMidVel r gbar ψ h1 Zdotj tj) (h1 Zdotj tj) := rfl

/-- Composed bottom-return impact phase $h_6(\dot{Z}_j, t_j) =
\text{`impactPhase` } \psi\, (h_5(\dot{Z}_j, t_j)) \in [0, 2\pi)$. -/
noncomputable def btbReturnPhase (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) (Zdotj tj : ℝ) : ℝ :=
  impactPhase ψ (btbReturnTime r gbar ψ h1 h4 Zdotj tj)

theorem btbReturnPhase_def (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) :
    btbReturnPhase r gbar ψ h1 h4 =
      fun Zdotj tj ↦ impactPhase ψ (btbReturnTime r gbar ψ h1 h4 Zdotj tj) := rfl
@[simp, grind =] theorem btbReturnPhase_apply (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) (Zdotj tj : ℝ) :
    btbReturnPhase r gbar ψ h1 h4 Zdotj tj =
      impactPhase ψ (btbReturnTime r gbar ψ h1 h4 Zdotj tj) := rfl

/-- Composed bottom-return relative impact velocity
$h_8(\dot{Z}_j, t_j) = h_7(h_3(\dot{Z}_j, t_j), h_5(\dot{Z}_j, t_j), h_1(\dot{Z}_j, t_j))$. -/
noncomputable def btbReturnVel (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) (Zdotj tj : ℝ) : ℝ :=
  harmonicVelStep r gbar ψ (btbMidVel r gbar ψ h1 Zdotj tj)
    (btbReturnTime r gbar ψ h1 h4 Zdotj tj) (h1 Zdotj tj)

theorem btbReturnVel_def (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) :
    btbReturnVel r gbar ψ h1 h4 = fun Zdotj tj ↦
      harmonicVelStep r gbar ψ (btbMidVel r gbar ψ h1 Zdotj tj)
        (btbReturnTime r gbar ψ h1 h4 Zdotj tj) (h1 Zdotj tj) := rfl
@[simp, grind =] theorem btbReturnVel_apply (r gbar ψ : ℝ) (h1 h4 : ℝ → ℝ → ℝ) (Zdotj tj : ℝ) :
    btbReturnVel r gbar ψ h1 h4 Zdotj tj =
      harmonicVelStep r gbar ψ (btbMidVel r gbar ψ h1 Zdotj tj)
        (btbReturnTime r gbar ψ h1 h4 Zdotj tj) (h1 Zdotj tj) := rfl

/-- **Functional $P_{\mathrm{BTB}}$ composition theorem**: if $h_1(\dot{Z}_j, t_j) > t_j$ solves
the $P_{\mathrm{BT}}$ quadratic-equals-cosine equation and
$h_4(h_3(\dot{Z}_j, t_j), h_1(\dot{Z}_j, t_j)) > h_1(\dot{Z}_j, t_j)$ solves the $P_{\mathrm{TB}}$
displacement equation, then $(h_8(\dot{Z}_j, t_j), h_5(\dot{Z}_j, t_j))$ satisfies
`Dynamics.IsBTBReturnStep` and $h_6(\dot{Z}_j, t_j) = \text{`impactPhase` } \psi\, (h_5(\dot{Z}_j,
t_j)) \in [0, 2\pi)$. -/
theorem isBTBReturnStep_of_branch_selectors
    {r gbar d ψ Zdotj tj : ℝ} {h1 h4 : ℝ → ℝ → ℝ}
    (ht1 : tj < h1 Zdotj tj)
    (hh1 : (gbar / 2) * (h1 Zdotj tj) ^ 2 -
        (r * Zdotj + gbar * tj + Real.sin (Real.pi * tj + ψ) / Real.pi) * h1 Zdotj tj +
        (d + r * Zdotj * tj + (gbar / 2) * tj ^ 2 +
          Real.cos (Real.pi * tj + ψ) / Real.pi ^ 2 +
          (tj / Real.pi) * Real.sin (Real.pi * tj + ψ)) =
      Real.cos (Real.pi * h1 Zdotj tj + ψ) / Real.pi ^ 2)
    (ht2 : h1 Zdotj tj < h4 (btbMidVel r gbar ψ h1 Zdotj tj) (h1 Zdotj tj))
    (hh4 : d = -r * btbMidVel r gbar ψ h1 Zdotj tj *
          (h4 (btbMidVel r gbar ψ h1 Zdotj tj) (h1 Zdotj tj) - h1 Zdotj tj) +
        (gbar / 2) * (h4 (btbMidVel r gbar ψ h1 Zdotj tj) (h1 Zdotj tj) - h1 Zdotj tj) ^ 2 -
        (Real.cos (Real.pi * h4 (btbMidVel r gbar ψ h1 Zdotj tj) (h1 Zdotj tj) + ψ) -
          Real.cos (Real.pi * h1 Zdotj tj + ψ)) / Real.pi ^ 2 -
        ((h4 (btbMidVel r gbar ψ h1 Zdotj tj) (h1 Zdotj tj) - h1 Zdotj tj) / Real.pi) *
          Real.sin (Real.pi * h1 Zdotj tj + ψ)) :
    IsBTBReturnStep r gbar d (harmonicF1 ψ) (harmonicF2 ψ) Zdotj tj
        (btbReturnVel r gbar ψ h1 h4 Zdotj tj)
        (btbReturnTime r gbar ψ h1 h4 Zdotj tj) ∧
      btbReturnPhase r gbar ψ h1 h4 Zdotj tj =
        impactPhase ψ (btbReturnTime r gbar ψ h1 h4 Zdotj tj) ∧
      btbReturnPhase r gbar ψ h1 h4 Zdotj tj ∈ Ico 0 (2 * Real.pi) := by
  refine ⟨⟨btbMidVel r gbar ψ h1 Zdotj tj, h1 Zdotj tj, ?_, ?_⟩,
    btbReturnPhase_apply r gbar ψ h1 h4 Zdotj tj,
    impactPhase_mem_Ico ψ (btbReturnTime r gbar ψ h1 h4 Zdotj tj)⟩
  · rw [isBTImpactStep_harmonic_iff_quad_eq_cos]
    exact ⟨ht1, by rw [btbMidVel_apply, harmonicVelStep_apply], hh1⟩
  · rw [isTBImpactStep_harmonic_iff_diff]
    exact ⟨ht2, by rw [btbReturnVel_apply, btbReturnTime_apply, harmonicVelStep_apply], hh4⟩

end HarmonicForcing

/-! ### 6. Logistic Fixed-Point Diagonal Slope Criterion and Benchmark Return-Map Witnesses -/

section LogisticSlopeAndWitnesses

open Dynamics (logisticMap logisticMap_apply logisticMap_def)

/-- Nonzero-parameter fixed point $x^* = 1 - 1 / r$ of `Dynamics.logisticMap`: for $r \ne 0$,
$L_r(1 - 1 / r) = 1 - 1 / r$. -/
theorem logisticMap_one_sub_inv {r : ℝ} (hr : r ≠ 0) :
    logisticMap r (1 - 1 / r) = 1 - 1 / r := by
  rw [logisticMap_apply]; field_simp; ring

/-- Complete characterization of fixed points of `Dynamics.logisticMap` for $r \ne 0$:
$L_r(x) = x$ if and only if $x = 0$ or $x = 1 - 1 / r$. -/
theorem isFixedPt_logisticMap_iff {r x : ℝ} (hr : r ≠ 0) :
    IsFixedPt (logisticMap r) x ↔ x = 0 ∨ x = 1 - 1 / r := by
  rw [IsFixedPt, logisticMap_apply]
  constructor
  · intro hx
    have hmul : x * (r * (1 - x) - 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp hmul with rfl | hlin
    · exact Or.inl rfl
    · right
      apply mul_left_cancel₀ hr
      field_simp
      linear_combination -hlin
  · rintro (rfl | rfl)
    · ring
    · field_simp; ring

/-- Derivative `HasDerivAt` of `Dynamics.logisticMap` at the nontrivial fixed point
$x^* = 1 - 1 / r$ equals $2 - r$ whenever $r \ne 0$. -/
theorem hasDerivAt_logisticMap_one_sub_inv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (logisticMap r) (2 - r) (1 - 1 / r) := by
  rw [logisticMap_def]
  have h1 : HasDerivAt (fun x ↦ r * x) (r * 1) (1 - 1 / r) :=
    (hasDerivAt_id' (1 - 1 / r)).const_mul r
  have h2 : HasDerivAt (fun x ↦ 1 - x) (0 - 1) (1 - 1 / r) :=
    (hasDerivAt_const (1 - 1 / r) (1 : ℝ)).fun_sub (hasDerivAt_id' (1 - 1 / r))
  refine (h1.fun_mul h2).congr_deriv ?_
  field_simp; ring

/-- Slope of `Dynamics.logisticMap` at the fixed point $x^* = 1 - 1 / r$ equals $2 - r$ whenever
$r \ne 0$. -/
theorem deriv_logisticMap_one_sub_inv {r : ℝ} (hr : r ≠ 0) :
    deriv (logisticMap r) (1 - 1 / r) = 2 - r :=
  (hasDerivAt_logisticMap_one_sub_inv hr).deriv

/-- **Attractor slope criterion for `Dynamics.logisticMap` at $x^* = 1 - 1 / r$**: for $r \ne 0$,
$|L_r'(1 - 1 / r)| < 1$ if and only if $r \in (1, 3)$. -/
theorem abs_deriv_logisticMap_one_sub_inv_lt_one_iff {r : ℝ} (hr : r ≠ 0) :
    |deriv (logisticMap r) (1 - 1 / r)| < 1 ↔ r ∈ Ioo 1 3 := by
  rw [deriv_logisticMap_one_sub_inv hr, abs_lt, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Repeller slope criterion for `Dynamics.logisticMap` at $x^* = 1 - 1 / r$**: for $r \ne 0$,
$1 < |L_r'(1 - 1 / r)|$ if and only if $r < 1$ or $3 < r$. -/
theorem one_lt_abs_deriv_logisticMap_one_sub_inv_iff {r : ℝ} (hr : r ≠ 0) :
    1 < |deriv (logisticMap r) (1 - 1 / r)| ↔ r < 1 ∨ 3 < r := by
  rw [deriv_logisticMap_one_sub_inv hr, lt_abs]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h2 ↦ Or.inr (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h2 ↦ Or.inr (by linarith))⟩

private lemma vibroBench_gbar_bounds :
    21 / 100 < dimensionlessGravity vibroBenchMass vibroBenchG vibroBenchBeta vibroBenchFnorm ∧
      dimensionlessGravity vibroBenchMass vibroBenchG vibroBenchBeta vibroBenchFnorm <
        22 / 100 := by
  rw [dimensionlessGravity_vibroBench]
  have hlo : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 3 < (175 / 100 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 175 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- **Concrete benchmark witness for `Dynamics.IsBBImpactStep`**: under the physical benchmark
parameters ($r = 1/2$, $d = 35/100$, $\bar{g}$ from `Dynamics.dimensionlessGravity`) and harmonic
forcing ($\psi = 0$) from initial impact state $(\dot{Z}_0, t_0) = (1/2, 0)$, there exists a genuine
subsequent bottom-membrane impact $(\dot{Z}_1, t_1)$ with $t_1 \in [1/3, 3]$. -/
theorem exists_isBBImpactStep_vibroBench :
    ∃ Zdot1 t1, t1 ∈ Icc (1 / 3 : ℝ) 3 ∧
      IsBBImpactStep vibroBenchR
        (dimensionlessGravity vibroBenchMass vibroBenchG vibroBenchBeta vibroBenchFnorm)
        (35 / 100) (harmonicF1 0) (harmonicF2 0) (1 / 2) 0 Zdot1 t1 := by
  let gbar := dimensionlessGravity vibroBenchMass vibroBenchG vibroBenchBeta vibroBenchFnorm
  have hglo : 21 / 100 < gbar := vibroBench_gbar_bounds.1
  have hghi : gbar < 22 / 100 := vibroBench_gbar_bounds.2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  set φ : ℝ → ℝ := fun t ↦
    interImpactDisp (35 / 100 / 2) vibroBenchR (1 / 2) gbar (harmonicF1 0) (harmonicF2 0) 0 t -
      35 / 100 / 2
  have hcont : Continuous φ := by
    dsimp only [φ]
    rw [interImpactDisp_def, harmonicF2_def]
    fun_prop
  have hφ_third : φ (1 / 3) ≤ 0 := by
    dsimp only [φ]
    rw [interImpactDisp_apply, vibroBenchR_def, harmonicF1_apply, harmonicF2_apply,
      harmonicF2_apply]
    have harg3 : Real.pi * (1 / 3 : ℝ) + 0 = Real.pi / 3 := by ring
    have harg0 : Real.pi * (0 : ℝ) + 0 = 0 := by ring
    rw [harg3, harg0, Real.cos_pi_div_three, Real.cos_zero, Real.sin_zero]
    have hsimp : 35 / 100 / 2 - 1 / 2 * (1 / 2) * (1 / 3 - 0) + gbar / 2 * (1 / 3 - 0) ^ 2 +
        -(1 / 2) / Real.pi ^ 2 - -1 / Real.pi ^ 2 - 0 / Real.pi * (1 / 3 - 0) - 35 / 100 / 2 =
        -1 / 12 + gbar / 18 + (1 / 2) / Real.pi ^ 2 := by ring
    rw [hsimp]
    have hterm : (1 / 2 : ℝ) / Real.pi ^ 2 < 1 / 18 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hφ_three : 0 ≤ φ 3 := by
    dsimp only [φ]
    rw [interImpactDisp_apply, vibroBenchR_def, harmonicF1_apply, harmonicF2_apply,
      harmonicF2_apply]
    have harg0 : Real.pi * (0 : ℝ) + 0 = 0 := by ring
    rw [harg0, Real.cos_zero, Real.sin_zero]
    have hsimp : 35 / 100 / 2 - 1 / 2 * (1 / 2) * (3 - 0) + gbar / 2 * (3 - 0) ^ 2 +
        -Real.cos (Real.pi * 3 + 0) / Real.pi ^ 2 - -1 / Real.pi ^ 2 -
        0 / Real.pi * (3 - 0) - 35 / 100 / 2 =
        -(3 / 4) + (9 / 2) * gbar + (1 - Real.cos (Real.pi * 3 + 0)) / Real.pi ^ 2 := by ring
    rw [hsimp]
    have hnonneg : 0 ≤ (1 - Real.cos (Real.pi * 3 + 0)) / Real.pi ^ 2 :=
      div_nonneg (by linarith [Real.cos_le_one (Real.pi * 3 + 0)]) (by positivity)
    linarith
  obtain ⟨t1, ht1_mem, ht1_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 3) hcont.continuousOn ⟨hφ_third, hφ_three⟩
  refine ⟨interImpactVel vibroBenchR (1 / 2) gbar (harmonicF1 0) 0 t1, t1, ht1_mem, ?_⟩
  rw [isBBImpactStep_iff, isConsecutiveImpactStep_iff_interImpact]
  exact ⟨by linarith [ht1_mem.1], rfl, (sub_eq_zero.mp ht1_zero).symm⟩

/-- **Concrete benchmark witness for `Dynamics.IsBTBReturnStep`**: under the physical benchmark
parameters ($r = 1/2$, $d = 35/100$, $\bar{g}$ from `Dynamics.dimensionlessGravity`) and harmonic
forcing ($\psi = 0$) from initial bottom-membrane impact state $(\dot{Z}_0, t_0) = (1, 0)$, there
exists a genuine bottom-top-bottom first-return state $(\dot{Z}_2, t_2)$. -/
theorem exists_isBTBReturnStep_vibroBench :
    ∃ Zdot2 t2,
      IsBTBReturnStep vibroBenchR
        (dimensionlessGravity vibroBenchMass vibroBenchG vibroBenchBeta vibroBenchFnorm)
        (35 / 100) (harmonicF1 0) (harmonicF2 0) 1 0 Zdot2 t2 := by
  let gbar := dimensionlessGravity vibroBenchMass vibroBenchG vibroBenchBeta vibroBenchFnorm
  have hglo : 21 / 100 < gbar := vibroBench_gbar_bounds.1
  have hghi : gbar < 22 / 100 := vibroBench_gbar_bounds.2
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  set φBT : ℝ → ℝ := fun t ↦
    interImpactDisp (35 / 100 / 2) vibroBenchR 1 gbar (harmonicF1 0) (harmonicF2 0) 0 t -
      (-(35 / 100 / 2))
  have hcontBT : Continuous φBT := by
    dsimp only [φBT]
    rw [interImpactDisp_def, harmonicF2_def]
    fun_prop
  have hφBT_zero : (0 : ℝ) ≤ φBT 0 := by
    dsimp only [φBT]; rw [interImpactDisp_self]; norm_num
  have hφBT_zero_ne : φBT 0 ≠ 0 := by
    dsimp only [φBT]; rw [interImpactDisp_self]; norm_num
  have hφBT_two : φBT 2 ≤ 0 := by
    dsimp only [φBT]
    rw [interImpactDisp_apply, vibroBenchR_def, harmonicF1_apply, harmonicF2_apply,
      harmonicF2_apply]
    have harg2 : Real.pi * (2 : ℝ) + 0 = 2 * Real.pi := by ring
    have harg0 : Real.pi * (0 : ℝ) + 0 = 0 := by ring
    rw [harg2, harg0, Real.cos_two_pi, Real.cos_zero, Real.sin_zero]
    have hsimp : 35 / 100 / 2 - 1 / 2 * 1 * (2 - 0) + gbar / 2 * (2 - 0) ^ 2 +
        -1 / Real.pi ^ 2 - -1 / Real.pi ^ 2 - 0 / Real.pi * (2 - 0) - -(35 / 100 / 2) =
        35 / 100 - 1 + 2 * gbar := by ring
    rw [hsimp]
    linarith
  obtain ⟨t1, ht1_mem, ht1_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) hcontBT.continuousOn ⟨hφBT_two, hφBT_zero⟩
  have ht1_pos : 0 < t1 := lt_of_le_of_ne ht1_mem.1 (fun h0 ↦ hφBT_zero_ne (h0 ▸ ht1_eq))
  set Zdot1 := interImpactVel vibroBenchR 1 gbar (harmonicF1 0) 0 t1
  have hBT : IsBTImpactStep vibroBenchR gbar (35 / 100) (harmonicF1 0) (harmonicF2 0)
      1 0 Zdot1 t1 := by
    rw [isBTImpactStep_iff, isConsecutiveImpactStep_iff_interImpact]
    exact ⟨ht1_pos, rfl, (sub_eq_zero.mp ht1_eq).symm⟩
  have hsin_le_one : |harmonicF1 0 t1| ≤ 1 / 3 := by
    rw [harmonicF1_apply, abs_div, abs_of_pos hpi_pos]
    have hs : |Real.sin (Real.pi * t1 + 0)| ≤ 1 := Real.abs_sin_le_one _
    rw [div_le_div_iff₀ hpi_pos (by norm_num)]
    linarith
  have hf1_le : harmonicF1 0 t1 ≤ 1 / 3 := (le_abs_self _).trans hsin_le_one
  have hZdot1_le : Zdot1 ≤ 1 := by
    dsimp only [Zdot1]
    rw [interImpactVel_apply, vibroBenchR_def, harmonicF1_apply (0 : ℝ) 0]
    have harg0 : Real.pi * (0 : ℝ) + 0 = 0 := by ring
    rw [harg0, Real.sin_zero, zero_div, sub_zero]
    nlinarith [ht1_mem.1, ht1_mem.2]
  set φTB : ℝ → ℝ := fun t ↦
    interImpactDisp (-(35 / 100 / 2)) vibroBenchR Zdot1 gbar (harmonicF1 0) (harmonicF2 0) t1 t -
      35 / 100 / 2
  have hcontTB : Continuous φTB := by
    dsimp only [φTB]
    rw [interImpactDisp_def, harmonicF2_def]
    fun_prop
  have hφTB_t1 : φTB t1 ≤ 0 := by
    dsimp only [φTB]; rw [interImpactDisp_self]; norm_num
  have hφTB_t1_ne : φTB t1 ≠ 0 := by
    dsimp only [φTB]; rw [interImpactDisp_self]; norm_num
  have hφTB_far : 0 ≤ φTB (t1 + 20) := by
    dsimp only [φTB]
    rw [interImpactDisp_apply, vibroBenchR_def]
    have hdt : t1 + 20 - t1 = 20 := by ring
    rw [hdt]
    have hf2_ge : -(1 / 4 : ℝ) ≤ harmonicF2 0 (t1 + 20) - harmonicF2 0 t1 := by
      rw [harmonicF2_apply, harmonicF2_apply]
      have hc1 : Real.cos (Real.pi * (t1 + 20) + 0) ≤ 1 := Real.cos_le_one _
      have hc2 : -1 ≤ Real.cos (Real.pi * t1 + 0) := Real.neg_one_le_cos _
      have hdiff : -Real.cos (Real.pi * (t1 + 20) + 0) / Real.pi ^ 2 -
          -Real.cos (Real.pi * t1 + 0) / Real.pi ^ 2 =
        (Real.cos (Real.pi * t1 + 0) - Real.cos (Real.pi * (t1 + 20) + 0)) / Real.pi ^ 2 := by ring
      rw [hdiff]
      have h2 : (-2 : ℝ) / Real.pi ^ 2 ≤
          (Real.cos (Real.pi * t1 + 0) - Real.cos (Real.pi * (t1 + 20) + 0)) / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [neg_div] at h2
      have hpos : (2 : ℝ) / Real.pi ^ 2 < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    linarith
  obtain ⟨t2, ht2_mem, ht2_eq⟩ :=
    intermediate_value_Icc (by linarith : t1 ≤ t1 + 20) hcontTB.continuousOn ⟨hφTB_t1, hφTB_far⟩
  have ht2_gt : t1 < t2 := lt_of_le_of_ne ht2_mem.1 (fun h0 ↦ hφTB_t1_ne (h0 ▸ ht2_eq))
  refine ⟨interImpactVel vibroBenchR Zdot1 gbar (harmonicF1 0) t1 t2, t2, Zdot1, t1, hBT, ?_⟩
  rw [isTBImpactStep_iff, isConsecutiveImpactStep_iff_interImpact]
  exact ⟨ht2_gt, rfl, (sub_eq_zero.mp ht2_eq).symm⟩

end LogisticSlopeAndWitnesses

end Papers.arxiv_2404_06291
