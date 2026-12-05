module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
   general maps and an approximate inverse function result", arXiv:2412.05324,
   https://arxiv.org/abs/2412.05324v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario Amrein, "Residual growth control for
general maps and an approximate inverse function result", arXiv:2412.05324 (v1),
https://arxiv.org/abs/2412.05324v1 (Archiv der Mathematik, 2024,
https://doi.org/10.1007/s00013-024-02035-4). Original paper copyright (c) 2024 Mario Amrein,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2412_05324/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Residual Growth Control via Davidenko, Continuous Newton, and Preconditioned ODEs

This module formalizes the differential-equation motivation, time-reparametrization equivalence,
residual homotopy, operator-norm deviation supremum, and Bochner-integral residual bounds from
Mario Amrein, *Residual growth control for general maps and an approximate inverse function
result* (arXiv:2412.05324v1, Section 1 and Section 3), under standard Lean axioms.

Given a nonlinear map $\mathcal{F} : X \to Y$ between real normed spaces and an initial point
$x_0 \in X$, Section 1 motivates directional-derivative residual control by analyzing trajectories
$t \mapsto x(t)$ of three initial value problems:
1. **Davidenko's method**: $\dot{x}(t) = -[\mathcal{F}'(x(t))]^{-1}\mathcal{F}(x_0)$ with
   $x(0) = x_0$, along which $\mathcal{F}(x(t)) = (1 - t)\mathcal{F}(x_0)$ on $[0, 1]$ and
   $\mathcal{F}(x(1)) = 0$.
2. **Continuous Newton's method**: $\dot{z}(t) = -[\mathcal{F}'(z(t))]^{-1}\mathcal{F}(z(t))$ with
   $z(0) = x_0$, along which $\mathcal{F}(z(t)) = \mathrm{e}^{-t}\mathcal{F}(x_0)$ on $[0, \infty)$,
   conjugated to Davidenko's method on $[0, 1)$ via $w(t) = 1 - \mathrm{e}^{-t}$ and
   $w^{-1}(s) = \ln(1 / (1 - s))$.
3. **General preconditioned trajectories**: $\dot{x}(t) = \mathcal{M}(x(t))\mathcal{F}(x_0)$ with
   $x(0) = x_0$ and composed operator $\mathcal{A}(u) = \mathcal{F}'(u)\mathcal{M}(u)$, yielding
   the integral representation of the residual homotopy
   $H(x(t), t) = \mathcal{F}(x(t)) - (1 - t)\mathcal{F}(x_0)$ and the trajectory bound
   $\|\mathcal{F}(x(t)) - (1 - t)\mathcal{F}(x_0)\| \le \kappa t \|\mathcal{F}(x_0)\|$ with
   $\kappa = \sup_{u \in U} \|\mathcal{A}(u) + \mathrm{Id}_Y\|$, together with Euclidean
   specializations on $\mathbb{R}^n \to \mathbb{R}^m$ and sharpness on damped affine systems.

## Main declarations

- **Davidenko–Continuous Newton time reparametrization**:
  - `Papers.arxiv_2412_05324.davidenkoTime`, `Papers.arxiv_2412_05324.davidenkoTime_def`,
    `Papers.arxiv_2412_05324.davidenkoTime_zero`,
    `Papers.arxiv_2412_05324.one_sub_davidenkoTime`,
    `Papers.arxiv_2412_05324.davidenkoTime_lt_one`,
    `Papers.arxiv_2412_05324.davidenkoTime_nonneg`,
    `Papers.arxiv_2412_05324.strictMono_davidenkoTime`,
    `Papers.arxiv_2412_05324.continuous_davidenkoTime`,
    `Papers.arxiv_2412_05324.hasDerivAt_davidenkoTime`,
    `Papers.arxiv_2412_05324.mapsTo_davidenkoTime`.
  - `Papers.arxiv_2412_05324.davidenkoInvTime`, `Papers.arxiv_2412_05324.davidenkoInvTime_def`,
    `Papers.arxiv_2412_05324.davidenkoInvTime_zero`,
    `Papers.arxiv_2412_05324.davidenkoInvTime_nonneg`,
    `Papers.arxiv_2412_05324.strictMonoOn_davidenkoInvTime`,
    `Papers.arxiv_2412_05324.continuousOn_davidenkoInvTime`,
    `Papers.arxiv_2412_05324.hasDerivAt_davidenkoInvTime`,
    `Papers.arxiv_2412_05324.mapsTo_davidenkoInvTime`.
  - `Papers.arxiv_2412_05324.davidenkoInvTime_davidenkoTime`,
    `Papers.arxiv_2412_05324.exp_neg_davidenkoInvTime`,
    `Papers.arxiv_2412_05324.davidenkoTime_davidenkoInvTime`,
    `Papers.arxiv_2412_05324.bijOn_davidenkoTime`,
    `Papers.arxiv_2412_05324.bijOn_davidenkoInvTime`,
    `Papers.arxiv_2412_05324.davidenkoTimeOrderIso`,
    `Papers.arxiv_2412_05324.davidenkoTimeOrderIso_apply`,
    `Papers.arxiv_2412_05324.davidenkoTimeOrderIso_symm_apply`.
- **Residual homotopy and operator-norm deviation supremum**:
  - `Papers.arxiv_2412_05324.residualHomotopy`, `Papers.arxiv_2412_05324.residualHomotopy_def`,
    `Papers.arxiv_2412_05324.residualHomotopy_zero`,
    `Papers.arxiv_2412_05324.residualHomotopy_self_zero`,
    `Papers.arxiv_2412_05324.residualHomotopy_one`.
  - `Papers.arxiv_2412_05324.residualDeviationSup`,
  `Papers.arxiv_2412_05324.residualDeviationSup_def`,
    `Papers.arxiv_2412_05324.residualDeviationSup_empty`,
    `Papers.arxiv_2412_05324.residualDeviationSup_singleton`,
    `Papers.arxiv_2412_05324.residualDeviationSup_neg_id`,
    `Papers.arxiv_2412_05324.bddAbove_norm_add_id_image_of_isCompact`,
    `Papers.arxiv_2412_05324.norm_add_id_le_residualDeviationSup`,
    `Papers.arxiv_2412_05324.residualDeviationSup_nonneg`,
    `Papers.arxiv_2412_05324.norm_apply_add_self_le_residualDeviationSup`.
- **Exact ODE trajectories, time-reparametrization equivalence, and integral residual bounds**:
  - `Papers.arxiv_2412_05324.davidenko_trajectory_eq`,
  `Papers.arxiv_2412_05324.davidenko_trajectory_eq_Ico`,
    `Papers.arxiv_2412_05324.davidenko_one_eq_zero`,
    `Papers.arxiv_2412_05324.continuousNewton_trajectory_eq`.
  - `Papers.arxiv_2412_05324.davidenko_comp_davidenkoTime_zero`,
    `Papers.arxiv_2412_05324.davidenko_comp_davidenkoTime_trajectory_eq`,
    `Papers.arxiv_2412_05324.hasDerivWithinAt_davidenko_comp_davidenkoTime`,
    `Papers.arxiv_2412_05324.continuousNewton_of_davidenko`,
    `Papers.arxiv_2412_05324.continuousNewton_comp_davidenkoInvTime_zero`,
    `Papers.arxiv_2412_05324.continuousNewton_comp_davidenkoInvTime_trajectory_eq`,
    `Papers.arxiv_2412_05324.hasDerivWithinAt_continuousNewton_comp_davidenkoInvTime`,
    `Papers.arxiv_2412_05324.davidenko_of_continuousNewton`.
  - `Papers.arxiv_2412_05324.hasDerivWithinAt_comp_preconditioned_ode`,
    `Papers.arxiv_2412_05324.preconditioned_ode_integral_eq`,
    `Papers.arxiv_2412_05324.preconditioned_ode_homotopy_integral_eq`,
    `Papers.arxiv_2412_05324.norm_residualHomotopy_preconditioned_ode_le`,
    `Papers.arxiv_2412_05324.norm_sub_preconditioned_ode_le`,
    `Papers.arxiv_2412_05324.norm_apply_one_preconditioned_ode_le`,
    `Papers.arxiv_2412_05324.residualDeviationSup_comp_neg_symm`.
  - Euclidean specializations and damped-Newton sharpness:
    `Papers.arxiv_2412_05324.davidenko_trajectory_eq_euclidean`,
    `Papers.arxiv_2412_05324.davidenko_one_eq_zero_euclidean`,
    `Papers.arxiv_2412_05324.preconditioned_ode_homotopy_integral_eq_euclidean`,
    `Papers.arxiv_2412_05324.norm_residualHomotopy_preconditioned_ode_le_euclidean`,
    `Papers.arxiv_2412_05324.norm_apply_one_preconditioned_ode_le_euclidean`,
    `Papers.arxiv_2412_05324.norm_damped_affine_trajectory_eq`.

## Source correspondence

References to arXiv:2412.05324v1:
- Section 1 (`\label{eq:01}`, time change
  $w(t) = 1 - \mathrm{e}^{-t}$ and $w^{-1}(s) = \ln(1 / (1 - s))$):
  `Papers.arxiv_2412_05324.davidenkoTime`, `Papers.arxiv_2412_05324.davidenkoInvTime`,
  `Papers.arxiv_2412_05324.davidenkoTimeOrderIso`,
  `Papers.arxiv_2412_05324.davidenko_trajectory_eq`,
  `Papers.arxiv_2412_05324.davidenko_one_eq_zero`,
  `Papers.arxiv_2412_05324.continuousNewton_trajectory_eq`,
  `Papers.arxiv_2412_05324.continuousNewton_of_davidenko`,
  `Papers.arxiv_2412_05324.davidenko_of_continuousNewton`.
- Section 1:
  `Papers.arxiv_2412_05324.residualDeviationSup`,
  `Papers.arxiv_2412_05324.hasDerivWithinAt_comp_preconditioned_ode`,
  `Papers.arxiv_2412_05324.preconditioned_ode_integral_eq`,
  `Papers.arxiv_2412_05324.preconditioned_ode_homotopy_integral_eq`,
  `Papers.arxiv_2412_05324.norm_residualHomotopy_preconditioned_ode_le`,
  `Papers.arxiv_2412_05324.norm_sub_preconditioned_ode_le`,
  `Papers.arxiv_2412_05324.norm_apply_one_preconditioned_ode_le`,
  `Papers.arxiv_2412_05324.residualDeviationSup_comp_neg_symm`, and Euclidean specializations.
- Section 3 (residual homotopy $H(x, t) = \mathcal{F}(x) - (1 - t)\mathcal{F}(x_0)$):
  `Papers.arxiv_2412_05324.residualHomotopy`, `Papers.arxiv_2412_05324.residualHomotopy_zero`,
  `Papers.arxiv_2412_05324.residualHomotopy_self_zero`,
  `Papers.arxiv_2412_05324.residualHomotopy_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05324

/-! ### Davidenko–Continuous Newton time reparametrization -/

section TimeReparametrization

/-- The Davidenko time reparametrization $w(t) = 1 - \mathrm{e}^{-t}$ mapping $[0, \infty)$
bijectively onto $[0, 1)$, relating continuous Newton trajectories to Davidenko trajectories. -/
noncomputable def davidenkoTime (t : ℝ) : ℝ :=
  1 - Real.exp (-t)

/-- Explicit formula for `davidenkoTime`. -/
theorem davidenkoTime_def (t : ℝ) : davidenkoTime t = 1 - Real.exp (-t) := by
  rfl

@[simp, grind =]
theorem davidenkoTime_zero : davidenkoTime 0 = 0 := by
  simp [davidenkoTime]

@[simp, grind =]
theorem one_sub_davidenkoTime (t : ℝ) : 1 - davidenkoTime t = Real.exp (-t) := by
  simp [davidenkoTime]

/-- For every $t \in \mathbb{R}$, the reparametrized time $w(t) = 1 - \mathrm{e}^{-t}$ is strictly
less than $1$. -/
theorem davidenkoTime_lt_one (t : ℝ) : davidenkoTime t < 1 :=
  sub_lt_self 1 (Real.exp_pos (-t))

/-- For $t \ge 0$, the reparametrized time $w(t) = 1 - \mathrm{e}^{-t}$ is nonnegative. -/
theorem davidenkoTime_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ davidenkoTime t :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

/-- The Davidenko time map $t \mapsto 1 - \mathrm{e}^{-t}$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_davidenkoTime : StrictMono davidenkoTime :=
  fun _ _ hab ↦ sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hab)) 1

/-- The Davidenko time map $t \mapsto 1 - \mathrm{e}^{-t}$ is continuous on $\mathbb{R}$. -/
theorem continuous_davidenkoTime : Continuous davidenkoTime :=
  continuous_const.sub (Real.continuous_exp.comp continuous_neg)

/-- The Davidenko time map $w(t) = 1 - \mathrm{e}^{-t}$ has derivative $\mathrm{e}^{-t}$ at every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_davidenkoTime (t : ℝ) : HasDerivAt davidenkoTime (Real.exp (-t)) t := by
  unfold davidenkoTime
  convert ((hasDerivAt_neg t).exp).const_sub (1 : ℝ) using 1
  ring

/-- The Davidenko time map sends $[0, \infty)$ into $[0, 1)$. -/
theorem mapsTo_davidenkoTime : Set.MapsTo davidenkoTime (Set.Ici 0) (Set.Ico 0 1) :=
  fun _ ht ↦ ⟨davidenkoTime_nonneg ht, davidenkoTime_lt_one _⟩

/-- The inverse Davidenko time reparametrization $w^{-1}(s) = \ln(1 / (1 - s))$ mapping $[0, 1)$
bijectively onto $[0, \infty)$. -/
noncomputable def davidenkoInvTime (s : ℝ) : ℝ :=
  Real.log (1 / (1 - s))

/-- Explicit formula for `davidenkoInvTime`. -/
theorem davidenkoInvTime_def (s : ℝ) : davidenkoInvTime s = Real.log (1 / (1 - s)) := by
  rfl

private lemma davidenkoInvTime_eq_neg_log (s : ℝ) : davidenkoInvTime s = -Real.log (1 - s) := by
  rw [davidenkoInvTime, one_div, Real.log_inv]

@[simp, grind =]
theorem davidenkoInvTime_zero : davidenkoInvTime 0 = 0 := by
  simp [davidenkoInvTime]

/-- For $0 \le s < 1$, the inverse time $w^{-1}(s) = \ln(1 / (1 - s))$ is nonnegative. -/
theorem davidenkoInvTime_nonneg {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1) :
    0 ≤ davidenkoInvTime s :=
  Real.log_nonneg (one_le_one_div (sub_pos.mpr hs₁) (sub_le_self 1 hs₀))

/-- The inverse Davidenko time map $w^{-1}(s) = \ln(1 / (1 - s))$ is strictly increasing on
$[0, 1)$. -/
theorem strictMonoOn_davidenkoInvTime : StrictMonoOn davidenkoInvTime (Set.Ico 0 1) := by
  intro a ha b hb hab
  have hb₁ : 0 < 1 - b := sub_pos.mpr hb.2
  have ha₁ : 0 < 1 - a := sub_pos.mpr ha.2
  exact Real.log_lt_log (one_div_pos.mpr ha₁)
    (one_div_lt_one_div_of_lt hb₁ (sub_lt_sub_left hab 1))

/-- The inverse Davidenko time map $w^{-1}(s) = \ln(1 / (1 - s))$ is continuous on $[0, 1)$. -/
theorem continuousOn_davidenkoInvTime : ContinuousOn davidenkoInvTime (Set.Ico 0 1) := by
  rw [show davidenkoInvTime = fun s ↦ -Real.log (1 - s) from funext davidenkoInvTime_eq_neg_log]
  refine ContinuousOn.neg ?_
  exact (continuousOn_const.sub continuousOn_id).log fun s hs ↦ sub_ne_zero.mpr hs.2.ne'

/-- At every $s < 1$, the inverse Davidenko time map $w^{-1}(s) = \ln(1 / (1 - s))$ has derivative
$(1 - s)^{-1}$. -/
theorem hasDerivAt_davidenkoInvTime {s : ℝ} (hs : s < 1) :
    HasDerivAt davidenkoInvTime ((1 - s)⁻¹) s := by
  have hne : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
  have hlog : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - u)) ((1 - s)⁻¹) s := by
    convert (hsub.log hne).neg using 1
    ring
  rw [show davidenkoInvTime = fun u ↦ -Real.log (1 - u) from funext davidenkoInvTime_eq_neg_log]
  exact hlog

/-- The inverse Davidenko time map sends $[0, 1)$ into $[0, \infty)$. -/
theorem mapsTo_davidenkoInvTime : Set.MapsTo davidenkoInvTime (Set.Ico 0 1) (Set.Ici 0) :=
  fun _ hs ↦ davidenkoInvTime_nonneg hs.1 hs.2

@[simp, grind =]
theorem davidenkoInvTime_davidenkoTime (t : ℝ) : davidenkoInvTime (davidenkoTime t) = t := by
  rw [davidenkoInvTime_eq_neg_log, one_sub_davidenkoTime, Real.log_exp, neg_neg]

/-- For $s < 1$, $\mathrm{e}^{-w^{-1}(s)} = 1 - s$. -/
theorem exp_neg_davidenkoInvTime {s : ℝ} (hs : s < 1) :
    Real.exp (-davidenkoInvTime s) = 1 - s := by
  rw [davidenkoInvTime_eq_neg_log, neg_neg, Real.exp_log (sub_pos.mpr hs)]

/-- On $(-\infty, 1)$, `davidenkoTime` is a right inverse to `davidenkoInvTime`. -/
theorem davidenkoTime_davidenkoInvTime {s : ℝ} (hs : s < 1) :
    davidenkoTime (davidenkoInvTime s) = s := by
  rw [davidenkoTime, exp_neg_davidenkoInvTime hs, sub_sub_cancel]

/-- The Davidenko time map $w(t) = 1 - \mathrm{e}^{-t}$ restricts to a bijection from $[0, \infty)$
onto $[0, 1)$. -/
theorem bijOn_davidenkoTime : Set.BijOn davidenkoTime (Set.Ici 0) (Set.Ico 0 1) :=
  ⟨mapsTo_davidenkoTime, strictMono_davidenkoTime.injective.injOn, fun s hs ↦
    ⟨davidenkoInvTime s, mapsTo_davidenkoInvTime hs, davidenkoTime_davidenkoInvTime hs.2⟩⟩

/-- The inverse Davidenko time map $w^{-1}(s) = \ln(1 / (1 - s))$ restricts to a bijection from
$[0, 1)$ onto $[0, \infty)$. -/
theorem bijOn_davidenkoInvTime : Set.BijOn davidenkoInvTime (Set.Ico 0 1) (Set.Ici 0) :=
  ⟨mapsTo_davidenkoInvTime, strictMonoOn_davidenkoInvTime.injOn, fun t ht ↦
    ⟨davidenkoTime t, mapsTo_davidenkoTime ht, davidenkoInvTime_davidenkoTime t⟩⟩

/-- Order isomorphism $[0, \infty) \simeq_o [0, 1)$ given by `davidenkoTime` and its inverse
`davidenkoInvTime`. -/
noncomputable def davidenkoTimeOrderIso : Set.Ici (0 : ℝ) ≃o Set.Ico (0 : ℝ) 1 where
  toFun t := ⟨davidenkoTime t.1, mapsTo_davidenkoTime t.2⟩
  invFun s := ⟨davidenkoInvTime s.1, mapsTo_davidenkoInvTime s.2⟩
  left_inv t := Subtype.ext (davidenkoInvTime_davidenkoTime t.1)
  right_inv s := Subtype.ext (davidenkoTime_davidenkoInvTime s.2.2)
  map_rel_iff' := strictMono_davidenkoTime.le_iff_le

@[simp, grind =]
theorem davidenkoTimeOrderIso_apply (t : Set.Ici (0 : ℝ)) :
    (davidenkoTimeOrderIso t : ℝ) = davidenkoTime t := by
  rfl

@[simp, grind =]
theorem davidenkoTimeOrderIso_symm_apply (s : Set.Ico (0 : ℝ) 1) :
    (davidenkoTimeOrderIso.symm s : ℝ) = davidenkoInvTime s := by
  rfl

/-- Initial condition preservation when reparametrizing a curve by `davidenkoTime`. -/
theorem davidenko_comp_davidenkoTime_zero {X : Type*} {x : ℝ → X} {x₀ : X} (hx₀ : x 0 = x₀) :
    (x ∘ davidenkoTime) 0 = x₀ := by
  simp [hx₀]

/-- Initial condition preservation when reparametrizing a curve by `davidenkoInvTime`. -/
theorem continuousNewton_comp_davidenkoInvTime_zero {X : Type*} {z : ℝ → X} {x₀ : X}
    (hz₀ : z 0 = x₀) :
    (z ∘ davidenkoInvTime) 0 = x₀ := by
  simp [hz₀]

end TimeReparametrization

/-! ### Residual homotopy and operator-norm deviation supremum -/

section ResidualHomotopy

variable {X Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- The residual homotopy $H(x, t) = \mathcal{F}(x) - (1 - t)\mathcal{F}(x_0)$ measuring the
deviation of $\mathcal{F}(x)$ from the linear homotopy decay $(1 - t)\mathcal{F}(x_0)$ starting at
$x_0$. -/
def residualHomotopy (F : X → Y) (x₀ x : X) (t : ℝ) : Y :=
  F x - (1 - t) • F x₀

/-- Explicit formula for `residualHomotopy`. -/
theorem residualHomotopy_def (F : X → Y) (x₀ x : X) (t : ℝ) :
    residualHomotopy F x₀ x t = F x - (1 - t) • F x₀ := by
  rfl

@[simp, grind =]
theorem residualHomotopy_zero (F : X → Y) (x₀ x : X) :
    residualHomotopy F x₀ x 0 = F x - F x₀ := by
  simp [residualHomotopy]

/-- At the initial point $x_0$ and initial time $t = 0$, the residual homotopy vanishes:
$H(x_0, 0) = 0$. -/
@[grind =]
theorem residualHomotopy_self_zero (F : X → Y) (x₀ : X) :
    residualHomotopy F x₀ x₀ 0 = 0 := by
  simp

@[simp, grind =]
theorem residualHomotopy_one (F : X → Y) (x₀ x : X) :
    residualHomotopy F x₀ x 1 = F x := by
  simp [residualHomotopy]

end ResidualHomotopy

section ResidualDeviationSup

variable {X Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The supremum $\kappa = \sup_{x \in U} \|\mathcal{A}(x) + \mathrm{Id}_Y\|$ of the operator-norm
deviation of $\mathcal{A}(x)$ from $-\mathrm{Id}_Y$ over $U \subseteq X$. -/
noncomputable def residualDeviationSup (A : X → Y →L[ℝ] Y) (U : Set X) : ℝ :=
  sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' U)

/-- Explicit formula for `residualDeviationSup`. -/
theorem residualDeviationSup_def (A : X → Y →L[ℝ] Y) (U : Set X) :
    residualDeviationSup A U = sSup ((fun x ↦ ‖A x + ContinuousLinearMap.id ℝ Y‖) '' U) := by
  rfl

@[simp, grind =]
theorem residualDeviationSup_empty (A : X → Y →L[ℝ] Y) :
    residualDeviationSup A ∅ = 0 := by
  simp [residualDeviationSup]

@[simp, grind =]
theorem residualDeviationSup_singleton (A : X → Y →L[ℝ] Y) (x : X) :
    residualDeviationSup A {x} = ‖A x + ContinuousLinearMap.id ℝ Y‖ := by
  simp [residualDeviationSup]

@[simp, grind =]
theorem residualDeviationSup_neg_id (U : Set X) :
    residualDeviationSup (fun _ ↦ -ContinuousLinearMap.id ℝ Y) U = 0 := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp [residualDeviationSup, hne]

/-- If $U$ is compact and $\mathcal{A}$ is continuous on $U$, the operator-norm family
$\{\|\mathcal{A}(u) + \mathrm{Id}_Y\| : u \in U\}$ is bounded above. -/
theorem bddAbove_norm_add_id_image_of_isCompact [TopologicalSpace X] {A : X → Y →L[ℝ] Y}
    {U : Set X} (hU : IsCompact U) (hA : ContinuousOn A U) :
    BddAbove ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' U) :=
  (hU.image_of_continuousOn (hA.add continuousOn_const).norm).bddAbove

/-- Pointwise operator-norm bound $\|\mathcal{A}(x) + \mathrm{Id}_Y\| \le \kappa$ for $x \in U$
when the image of $U$ is bounded above. -/
theorem norm_add_id_le_residualDeviationSup {A : X → Y →L[ℝ] Y} {U : Set X} {x : X}
    (hx : x ∈ U) (hbdd : BddAbove ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' U)) :
    ‖A x + ContinuousLinearMap.id ℝ Y‖ ≤ residualDeviationSup A U :=
  le_csSup hbdd (Set.mem_image_of_mem _ hx)

/-- Nonnegativity of `residualDeviationSup A U` when $U$ is nonempty and the operator-norm image is
bounded above. -/
theorem residualDeviationSup_nonneg {A : X → Y →L[ℝ] Y} {U : Set X}
    (hne : U.Nonempty) (hbdd : BddAbove ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' U)) :
    0 ≤ residualDeviationSup A U := by
  obtain ⟨x, hx⟩ := hne
  exact (norm_nonneg _).trans (norm_add_id_le_residualDeviationSup hx hbdd)

/-- Pointwise vector bound $\|\mathcal{A}(x)w + w\| \le \kappa \|w\|$ for $x \in U$ and
$w \in Y$. -/
theorem norm_apply_add_self_le_residualDeviationSup {A : X → Y →L[ℝ] Y} {U : Set X} {x : X}
    (hx : x ∈ U) (hbdd : BddAbove ((fun u ↦ ‖A u + ContinuousLinearMap.id ℝ Y‖) '' U)) (w : Y) :
    ‖A x w + w‖ ≤ residualDeviationSup A U * ‖w‖ := by
  calc
    ‖A x w + w‖ = ‖(A x + ContinuousLinearMap.id ℝ Y) w‖ := rfl
    _ ≤ ‖A x + ContinuousLinearMap.id ℝ Y‖ * ‖w‖ := (A x + ContinuousLinearMap.id ℝ Y).le_opNorm w
    _ ≤ residualDeviationSup A U * ‖w‖ :=
      mul_le_mul_of_nonneg_right (norm_add_id_le_residualDeviationSup hx hbdd) (norm_nonneg w)

end ResidualDeviationSup

/-! ### Exact ODE trajectory formulas and time-reparametrization equivalence -/

section ExactTrajectories

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma eq_of_hasDerivWithinAt_zero {g : ℝ → Y} {I : Set ℝ} (hI : Convex ℝ I)
    (hg : ∀ t ∈ I, HasDerivWithinAt g 0 I t) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    g t = g t₀ := by
  have hzero : ContinuousLinearMap.toSpanSingleton ℝ (0 : Y) = 0 := by
    ext
    simp
  have hfderiv : ∀ s ∈ I, HasFDerivWithinAt g (0 : ℝ →L[ℝ] Y) I s := by
    intro s hs
    rw [← hzero]
    exact (hg s hs).hasFDerivWithinAt
  have hbound : ‖g t - g t₀‖ ≤ (0 : ℝ) * ‖t - t₀‖ :=
    hI.norm_image_sub_le_of_norm_hasFDerivWithin_le hfderiv (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound

private lemma davidenko_trajectory_eq_on_convex {F : X → Y} {DF : X → X ≃L[ℝ] Y}
    {x : ℝ → X} {x₀ : X} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hx₀ : x 0 = x₀)
    (hDF : ∀ t ∈ I, HasFDerivAt F (DF (x t) : X →L[ℝ] Y) (x t))
    (hx : ∀ t ∈ I, HasDerivWithinAt x (-(DF (x t)).symm (F x₀)) I t)
    {t : ℝ} (ht : t ∈ I) :
    F (x t) = (1 - t) • F x₀ := by
  let g : ℝ → Y := fun s ↦ residualHomotopy F x₀ (x s) s
  have hg : ∀ s ∈ I, HasDerivWithinAt g 0 I s := by
    intro s hs
    have hFx : HasDerivWithinAt (fun u ↦ F (x u)) (-F x₀) I s := by
      have hc := (hDF s hs).comp_hasDerivWithinAt s (hx s hs)
      simpa only [Function.comp_def, map_neg, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using hc
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ (1 - u) • F x₀) (-F x₀) I s := by
      have hsub : HasDerivWithinAt (fun u : ℝ ↦ 1 - u) (-1) I s :=
        (hasDerivWithinAt_id s I).const_sub (1 : ℝ)
      simpa using hsub.smul_const (F x₀)
    simpa only [g, residualHomotopy, sub_self] using hFx.fun_sub hlin
  have hgt : g t = g 0 := eq_of_hasDerivWithinAt_zero hI hg h0 ht
  have hg0 : g 0 = 0 := by simp [g, hx₀]
  exact sub_eq_zero.mp (hgt.trans hg0)

/-- Along any solution $x : [0, 1] \to X$ of Davidenko's initial value problem
$\dot{x}(t) = -[\mathcal{F}'(x(t))]^{-1}\mathcal{F}(x_0)$ with $x(0) = x_0$, the residual satisfies
$\mathcal{F}(x(t)) = (1 - t)\mathcal{F}(x_0)$ for every $t \in [0, 1]$. -/
theorem davidenko_trajectory_eq {F : X → Y} {DF : X → X ≃L[ℝ] Y} {x : ℝ → X} {x₀ : X}
    (hx₀ : x 0 = x₀)
    (hDF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt F (DF (x t) : X →L[ℝ] Y) (x t))
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x (-(DF (x t)).symm (F x₀)) (Set.Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F (x t) = (1 - t) • F x₀ :=
  davidenko_trajectory_eq_on_convex (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hx₀ hDF hx ht

/-- Along any solution $x : [0, 1) \to X$ of Davidenko's initial value problem on the half-open
interval $[0, 1)$ with $x(0) = x_0$, the residual satisfies
$\mathcal{F}(x(s)) = (1 - s)\mathcal{F}(x_0)$ for every $s \in [0, 1)$. -/
theorem davidenko_trajectory_eq_Ico {F : X → Y} {DF : X → X ≃L[ℝ] Y} {x : ℝ → X} {x₀ : X}
    (hx₀ : x 0 = x₀)
    (hDF : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasFDerivAt F (DF (x s) : X →L[ℝ] Y) (x s))
    (hx : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt x (-(DF (x s)).symm (F x₀)) (Set.Ico 0 1) s)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    F (x s) = (1 - s) • F x₀ :=
  davidenko_trajectory_eq_on_convex (convex_Ico 0 1) ⟨le_rfl, zero_lt_one⟩ hx₀ hDF hx hs

/-- Terminal zero-finding property of Davidenko's method: if $x$ solves Davidenko's initial value
problem on $[0, 1]$ with $x(0) = x_0$, then $\mathcal{F}(x(1)) = 0$. -/
theorem davidenko_one_eq_zero {F : X → Y} {DF : X → X ≃L[ℝ] Y} {x : ℝ → X} {x₀ : X}
    (hx₀ : x 0 = x₀)
    (hDF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt F (DF (x t) : X →L[ℝ] Y) (x t))
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x (-(DF (x t)).symm (F x₀)) (Set.Icc 0 1) t) :
    F (x 1) = 0 := by
  simpa using davidenko_trajectory_eq hx₀ hDF hx ⟨zero_le_one, le_rfl⟩

/-- Along any solution $z : [0, \infty) \to X$ of the continuous Newton initial value problem
$\dot{z}(t) = -[\mathcal{F}'(z(t))]^{-1}\mathcal{F}(z(t))$ with $z(0) = x_0$, the residual decays
exponentially as $\mathcal{F}(z(t)) = \mathrm{e}^{-t}\mathcal{F}(x_0)$ for all $t \ge 0$. -/
theorem continuousNewton_trajectory_eq {F : X → Y} {DF : X → X ≃L[ℝ] Y} {z : ℝ → X} {x₀ : X}
    (hz₀ : z 0 = x₀)
    (hDF : ∀ t ∈ Set.Ici (0 : ℝ), HasFDerivAt F (DF (z t) : X →L[ℝ] Y) (z t))
    (hz : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (-(DF (z t)).symm (F (z t))) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    F (z t) = Real.exp (-t) • F x₀ := by
  let h : ℝ → Y := fun s ↦ Real.exp s • F (z s)
  have hh : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt h 0 (Set.Ici 0) s := by
    intro s hs
    have hFz : HasDerivWithinAt (fun u ↦ F (z u)) (-F (z s)) (Set.Ici 0) s := by
      have hc := (hDF s hs).comp_hasDerivWithinAt s (hz s hs)
      simpa only [Function.comp_def, map_neg, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using hc
    have hexp : HasDerivWithinAt Real.exp (Real.exp s) (Set.Ici 0) s :=
      (Real.hasDerivAt_exp s).hasDerivWithinAt
    simpa only [h, smul_neg, neg_add_cancel] using hexp.fun_smul hFz
  have hconst : h t = h 0 :=
    eq_of_hasDerivWithinAt_zero (convex_Ici 0) hh (Set.mem_Ici.mpr le_rfl) ht
  have h0 : h 0 = F x₀ := by simp [h, hz₀]
  have heq : Real.exp t • F (z t) = F x₀ := hconst.trans h0
  calc
    F (z t) = Real.exp (-t) • (Real.exp t • F (z t)) := by
      rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t) • F x₀ := by rw [heq]

/-- Reparametrizing a Davidenko trajectory $x$ on $[0, 1)$ by `davidenkoTime` yields the exponential
residual law $\mathcal{F}(x(w(t))) = \mathrm{e}^{-t}\mathcal{F}(x_0)$ for all $t \ge 0$. -/
theorem davidenko_comp_davidenkoTime_trajectory_eq {F : X → Y} {DF : X → X ≃L[ℝ] Y}
    {x : ℝ → X} {x₀ : X} (hx₀ : x 0 = x₀)
    (hDF : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasFDerivAt F (DF (x s) : X →L[ℝ] Y) (x s))
    (hx : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt x (-(DF (x s)).symm (F x₀)) (Set.Ico 0 1) s)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    F ((x ∘ davidenkoTime) t) = Real.exp (-t) • F x₀ := by
  have hmem : davidenkoTime t ∈ Set.Ico (0 : ℝ) 1 := mapsTo_davidenkoTime ht
  have hval := davidenko_trajectory_eq_Ico hx₀ hDF hx hmem
  simpa only [Function.comp_apply, one_sub_davidenkoTime] using hval

/-- Reparametrizing a Davidenko trajectory $x$ on $[0, 1)$ by `davidenkoTime` produces a solution
$z = x \circ w$ of the continuous Newton differential equation on $[0, \infty)$. -/
theorem hasDerivWithinAt_davidenko_comp_davidenkoTime {F : X → Y} {DF : X → X ≃L[ℝ] Y}
    {x : ℝ → X} {x₀ : X} (hx₀ : x 0 = x₀)
    (hDF : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasFDerivAt F (DF (x s) : X →L[ℝ] Y) (x s))
    (hx : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt x (-(DF (x s)).symm (F x₀)) (Set.Ico 0 1) s)
    {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (x ∘ davidenkoTime)
      (-(DF ((x ∘ davidenkoTime) t)).symm (F ((x ∘ davidenkoTime) t))) (Set.Ici 0) t := by
  have hmem : davidenkoTime t ∈ Set.Ico (0 : ℝ) 1 := mapsTo_davidenkoTime ht
  have hcomp := (hx (davidenkoTime t) hmem).scomp t
    (hasDerivAt_davidenkoTime t).hasDerivWithinAt mapsTo_davidenkoTime
  have hFzt : F (x (davidenkoTime t)) = Real.exp (-t) • F x₀ :=
    davidenko_comp_davidenkoTime_trajectory_eq hx₀ hDF hx ht
  have hvec : -(DF ((x ∘ davidenkoTime) t)).symm (F ((x ∘ davidenkoTime) t)) =
      Real.exp (-t) • -(DF (x (davidenkoTime t))).symm (F x₀) := by
    simp only [Function.comp_apply]
    rw [hFzt, map_smul, smul_neg]
  rwa [hvec]

/-- Forward time-reparametrization theorem: if $x$ solves Davidenko's initial value problem on
$[0, 1)$ with $x(0) = x_0$, then $z = x \circ w$ with $w(t) = 1 - \mathrm{e}^{-t}$ satisfies
$z(0) = x_0$, $\mathcal{F}(z(t)) = \mathrm{e}^{-t}\mathcal{F}(x_0)$, and the continuous Newton ODE
on $[0, \infty)$. -/
theorem continuousNewton_of_davidenko {F : X → Y} {DF : X → X ≃L[ℝ] Y}
    {x : ℝ → X} {x₀ : X} (hx₀ : x 0 = x₀)
    (hDF : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasFDerivAt F (DF (x s) : X →L[ℝ] Y) (x s))
    (hx : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt x (-(DF (x s)).symm (F x₀)) (Set.Ico 0 1) s) :
    (x ∘ davidenkoTime) 0 = x₀ ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        F ((x ∘ davidenkoTime) t) = Real.exp (-t) • F x₀ ∧
          HasDerivWithinAt (x ∘ davidenkoTime)
            (-(DF ((x ∘ davidenkoTime) t)).symm (F ((x ∘ davidenkoTime) t))) (Set.Ici 0) t :=
  ⟨davidenko_comp_davidenkoTime_zero hx₀, fun _ ht ↦
    ⟨davidenko_comp_davidenkoTime_trajectory_eq hx₀ hDF hx ht,
      hasDerivWithinAt_davidenko_comp_davidenkoTime hx₀ hDF hx ht⟩⟩

/-- Reparametrizing a continuous Newton trajectory $z$ on $[0, \infty)$ by `davidenkoInvTime` yields
the linear residual law $\mathcal{F}(z(w^{-1}(s))) = (1 - s)\mathcal{F}(x_0)$ on $[0, 1)$. -/
theorem continuousNewton_comp_davidenkoInvTime_trajectory_eq {F : X → Y} {DF : X → X ≃L[ℝ] Y}
    {z : ℝ → X} {x₀ : X} (hz₀ : z 0 = x₀)
    (hDF : ∀ t ∈ Set.Ici (0 : ℝ), HasFDerivAt F (DF (z t) : X →L[ℝ] Y) (z t))
    (hz : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (-(DF (z t)).symm (F (z t))) (Set.Ici 0) t)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    F ((z ∘ davidenkoInvTime) s) = (1 - s) • F x₀ := by
  have hmem : davidenkoInvTime s ∈ Set.Ici (0 : ℝ) := mapsTo_davidenkoInvTime hs
  have hval := continuousNewton_trajectory_eq hz₀ hDF hz hmem
  simpa only [Function.comp_apply, exp_neg_davidenkoInvTime hs.2] using hval

/-- Reparametrizing a continuous Newton trajectory $z$ on $[0, \infty)$ by `davidenkoInvTime`
produces a solution $x = z \circ w^{-1}$ of Davidenko's differential equation on $[0, 1)$. -/
theorem hasDerivWithinAt_continuousNewton_comp_davidenkoInvTime {F : X → Y}
    {DF : X → X ≃L[ℝ] Y} {z : ℝ → X} {x₀ : X} (hz₀ : z 0 = x₀)
    (hDF : ∀ t ∈ Set.Ici (0 : ℝ), HasFDerivAt F (DF (z t) : X →L[ℝ] Y) (z t))
    (hz : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (-(DF (z t)).symm (F (z t))) (Set.Ici 0) t)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivWithinAt (z ∘ davidenkoInvTime)
      (-(DF ((z ∘ davidenkoInvTime) s)).symm (F x₀)) (Set.Ico 0 1) s := by
  have hmem : davidenkoInvTime s ∈ Set.Ici (0 : ℝ) := mapsTo_davidenkoInvTime hs
  have hcomp := (hz (davidenkoInvTime s) hmem).scomp s
    (hasDerivAt_davidenkoInvTime hs.2).hasDerivWithinAt mapsTo_davidenkoInvTime
  have hFxs : F (z (davidenkoInvTime s)) = (1 - s) • F x₀ :=
    continuousNewton_comp_davidenkoInvTime_trajectory_eq hz₀ hDF hz hs
  have hne : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hvec : -(DF ((z ∘ davidenkoInvTime) s)).symm (F x₀) =
      (1 - s)⁻¹ • -(DF (z (davidenkoInvTime s))).symm (F (z (davidenkoInvTime s))) := by
    simp only [Function.comp_apply]
    rw [hFxs, map_smul, smul_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rwa [hvec]

/-- Converse time-reparametrization theorem: if $z$ solves the continuous Newton initial value
problem on $[0, \infty)$ with $z(0) = x_0$, then $x = z \circ w^{-1}$ with
$w^{-1}(s) = \ln(1 / (1 - s))$ satisfies $x(0) = x_0$,
$\mathcal{F}(x(s)) = (1 - s)\mathcal{F}(x_0)$, and Davidenko's ODE on $[0, 1)$. -/
theorem davidenko_of_continuousNewton {F : X → Y} {DF : X → X ≃L[ℝ] Y}
    {z : ℝ → X} {x₀ : X} (hz₀ : z 0 = x₀)
    (hDF : ∀ t ∈ Set.Ici (0 : ℝ), HasFDerivAt F (DF (z t) : X →L[ℝ] Y) (z t))
    (hz : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (-(DF (z t)).symm (F (z t))) (Set.Ici 0) t) :
    (z ∘ davidenkoInvTime) 0 = x₀ ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1,
        F ((z ∘ davidenkoInvTime) s) = (1 - s) • F x₀ ∧
          HasDerivWithinAt (z ∘ davidenkoInvTime)
            (-(DF ((z ∘ davidenkoInvTime) s)).symm (F x₀)) (Set.Ico 0 1) s :=
  ⟨continuousNewton_comp_davidenkoInvTime_zero hz₀, fun _ hs ↦
    ⟨continuousNewton_comp_davidenkoInvTime_trajectory_eq hz₀ hDF hz hs,
      hasDerivWithinAt_continuousNewton_comp_davidenkoInvTime hz₀ hDF hz hs⟩⟩

end ExactTrajectories

/-! ### General preconditioned ODE and Bochner-integral residual bounds -/

section PreconditionedOdeChainRule

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Chain-rule formula along a preconditioned curve
$\dot{x}(t) = \mathcal{M}(x(t))\mathcal{F}(x_0)$: if $\mathcal{F}$ has Fréchet derivative
$\mathcal{F}'(x(t))$ at $x(t)$, then the derivative of $\mathcal{F} \circ x$ within $[0, T]$ at $t$
is $(\mathcal{F}'(x(t))\mathcal{M}(x(t)))\mathcal{F}(x_0)$. -/
theorem hasDerivWithinAt_comp_preconditioned_ode {F : X → Y} {DF : X → X →L[ℝ] Y}
    {M : X → Y →L[ℝ] X} {x : ℝ → X} {x₀ : X} {T t : ℝ}
    (hDF : HasFDerivAt F (DF (x t)) (x t))
    (hx : HasDerivWithinAt x (M (x t) (F x₀)) (Set.Icc 0 T) t) :
    HasDerivWithinAt (F ∘ x) (((DF (x t)).comp (M (x t))) (F x₀)) (Set.Icc 0 T) t :=
  hDF.comp_hasDerivWithinAt t hx

/-- When the preconditioner is the exact negative inverse derivative
$\mathcal{M}(u) = -[\mathcal{F}'(u)]^{-1}$, the operator-norm deviation supremum $\kappa$ vanishes
on every subset $U \subseteq X$. -/
theorem residualDeviationSup_comp_neg_symm (DF : X → X ≃L[ℝ] Y) (U : Set X) :
    residualDeviationSup (fun u ↦ (DF u : X →L[ℝ] Y).comp (-(DF u).symm : Y →L[ℝ] X)) U = 0 := by
  simp

end PreconditionedOdeChainRule

section PreconditionedOdeIntegralBounds

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Fundamental-theorem-of-calculus identity along a preconditioned trajectory
$\dot{x}(s) = \mathcal{M}(x(s))\mathcal{F}(x_0)$ with $x(0) = x_0$: for every $t \in [0, T]$,
$\mathcal{F}(x(t)) = \mathcal{F}(x_0) + \int_0^t \mathcal{A}(x(s))\mathcal{F}(x_0)\,\mathrm{d}s$
where $\mathcal{A}(u) = \mathcal{F}'(u)\mathcal{M}(u)$. -/
theorem preconditioned_ode_integral_eq {F : X → Y} {DF : X → X →L[ℝ] Y}
    {M : X → Y →L[ℝ] X} {x : ℝ → X} {x₀ : X} {T : ℝ}
    (hx₀ : x 0 = x₀)
    (hA_cont : ContinuousOn (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T))
    (hDF : ∀ s ∈ Set.Icc 0 T, HasFDerivAt F (DF (x s)) (x s))
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (M (x s) (F x₀)) (Set.Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    F (x t) = F x₀ + ∫ s in (0 : ℝ)..t, ((DF (x s)).comp (M (x s))) (F x₀) := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hFx_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (F ∘ x) (((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T) s :=
    fun s hs ↦ hasDerivWithinAt_comp_preconditioned_ode (hDF s hs) (hx s hs)
  have hFx_cont_T : ContinuousOn (F ∘ x) (Set.Icc 0 T) :=
    fun s hs ↦ (hFx_deriv s hs).continuousWithinAt
  have hFx_cont : ContinuousOn (F ∘ x) (Set.Icc 0 t) := hFx_cont_T.mono hsub
  have hFx_ioo : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt (F ∘ x) (((DF (x s)).comp (M (x s))) (F x₀)) s := by
    intro s hs
    exact (hFx_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hint : IntervalIntegrable (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀))
      MeasureTheory.volume 0 t :=
    (hA_cont.mono hsub).intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hFx_cont hFx_ioo hint
  simp only [Function.comp_apply, hx₀] at hftc
  rw [hftc, add_sub_cancel]

/-- Decomposed homotopy integral identity along a preconditioned trajectory: for every
$t \in [0, T]$, $\mathcal{F}(x(t))$ equals $(1 - t)\mathcal{F}(x_0)$ plus the Bochner integral of
$(\mathcal{A}(x(s)) + \mathrm{Id}_Y)\mathcal{F}(x_0)$ over $[0, t]$. -/
theorem preconditioned_ode_homotopy_integral_eq {F : X → Y} {DF : X → X →L[ℝ] Y}
    {M : X → Y →L[ℝ] X} {x : ℝ → X} {x₀ : X} {T : ℝ}
    (hx₀ : x 0 = x₀)
    (hA_cont : ContinuousOn (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T))
    (hDF : ∀ s ∈ Set.Icc 0 T, HasFDerivAt F (DF (x s)) (x s))
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (M (x s) (F x₀)) (Set.Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    F (x t) = (1 - t) • F x₀ +
      ∫ s in (0 : ℝ)..t, ((DF (x s)).comp (M (x s)) + ContinuousLinearMap.id ℝ Y) (F x₀) := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hintA : IntervalIntegrable (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀))
      MeasureTheory.volume 0 t :=
    (hA_cont.mono hsub).intervalIntegrable_of_Icc ht.1
  have hintC : IntervalIntegrable (fun _ : ℝ ↦ F x₀) MeasureTheory.volume 0 t :=
    intervalIntegrable_const
  have hadd : (∫ s in (0 : ℝ)..t,
        ((DF (x s)).comp (M (x s)) + ContinuousLinearMap.id ℝ Y) (F x₀)) =
      (∫ s in (0 : ℝ)..t, ((DF (x s)).comp (M (x s))) (F x₀)) + t • F x₀ := by
    calc
      (∫ s in (0 : ℝ)..t,
          ((DF (x s)).comp (M (x s)) + ContinuousLinearMap.id ℝ Y) (F x₀))
        = ∫ s in (0 : ℝ)..t, (((DF (x s)).comp (M (x s))) (F x₀) + F x₀) := rfl
      _ = (∫ s in (0 : ℝ)..t, ((DF (x s)).comp (M (x s))) (F x₀)) +
            ∫ _ in (0 : ℝ)..t, F x₀ := intervalIntegral.integral_add hintA hintC
      _ = (∫ s in (0 : ℝ)..t, ((DF (x s)).comp (M (x s))) (F x₀)) + t • F x₀ := by
        rw [intervalIntegral.integral_const, sub_zero]
  rw [hadd, ← add_assoc, add_comm ((1 - t) • F x₀), add_assoc, ← add_smul, sub_add_cancel,
    one_smul, add_comm]
  exact preconditioned_ode_integral_eq hx₀ hA_cont hDF hx ht

/-- Trajectory bound on the residual homotopy along a preconditioned ODE: if $x([0, T]) \subseteq U$
and $\kappa = \sup_{u \in U} \|\mathcal{F}'(u)\mathcal{M}(u) + \mathrm{Id}_Y\|$ is finite, then
$\|H(x(t), t)\| \le \kappa t \|\mathcal{F}(x_0)\|$ for every $t \in [0, T]$. -/
theorem norm_residualHomotopy_preconditioned_ode_le {F : X → Y} {DF : X → X →L[ℝ] Y}
    {M : X → Y →L[ℝ] X} {x : ℝ → X} {x₀ : X} {U : Set X} {T : ℝ}
    (hx₀ : x 0 = x₀)
    (hA_cont : ContinuousOn (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T))
    (hDF : ∀ s ∈ Set.Icc 0 T, HasFDerivAt F (DF (x s)) (x s))
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (M (x s) (F x₀)) (Set.Icc 0 T) s)
    (hxU : Set.MapsTo x (Set.Icc 0 T) U)
    (hbdd : BddAbove ((fun u ↦ ‖(DF u).comp (M u) + ContinuousLinearMap.id ℝ Y‖) '' U))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖residualHomotopy F x₀ (x t) t‖ ≤
      residualDeviationSup (fun u ↦ (DF u).comp (M u)) U * t * ‖F x₀‖ := by
  have hhom : residualHomotopy F x₀ (x t) t =
      ∫ s in (0 : ℝ)..t, ((DF (x s)).comp (M (x s)) + ContinuousLinearMap.id ℝ Y) (F x₀) := by
    rw [residualHomotopy, preconditioned_ode_homotopy_integral_eq hx₀ hA_cont hDF hx ht,
      add_sub_cancel_left]
  rw [hhom]
  have hpt : ∀ s ∈ Set.uIoc 0 t,
      ‖((DF (x s)).comp (M (x s)) + ContinuousLinearMap.id ℝ Y) (F x₀)‖ ≤
        residualDeviationSup (fun u ↦ (DF u).comp (M u)) U * ‖F x₀‖ := by
    intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact norm_apply_add_self_le_residualDeviationSup (hxU hsT) hbdd (F x₀)
  calc
    ‖∫ s in (0 : ℝ)..t, ((DF (x s)).comp (M (x s)) + ContinuousLinearMap.id ℝ Y) (F x₀)‖
      ≤ residualDeviationSup (fun u ↦ (DF u).comp (M u)) U * ‖F x₀‖ * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = residualDeviationSup (fun u ↦ (DF u).comp (M u)) U * t * ‖F x₀‖ := by
      rw [sub_zero, abs_of_nonneg ht.1]
      ring

/-- Trajectory residual growth inequality
$\|\mathcal{F}(x(t)) - (1 - t)\mathcal{F}(x_0)\| \le \kappa t \|\mathcal{F}(x_0)\|$ along a
preconditioned ODE on $[0, T]$. -/
theorem norm_sub_preconditioned_ode_le {F : X → Y} {DF : X → X →L[ℝ] Y}
    {M : X → Y →L[ℝ] X} {x : ℝ → X} {x₀ : X} {U : Set X} {T : ℝ}
    (hx₀ : x 0 = x₀)
    (hA_cont : ContinuousOn (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T))
    (hDF : ∀ s ∈ Set.Icc 0 T, HasFDerivAt F (DF (x s)) (x s))
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (M (x s) (F x₀)) (Set.Icc 0 T) s)
    (hxU : Set.MapsTo x (Set.Icc 0 T) U)
    (hbdd : BddAbove ((fun u ↦ ‖(DF u).comp (M u) + ContinuousLinearMap.id ℝ Y‖) '' U))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖F (x t) - (1 - t) • F x₀‖ ≤
      residualDeviationSup (fun u ↦ (DF u).comp (M u)) U * t * ‖F x₀‖ :=
  norm_residualHomotopy_preconditioned_ode_le hx₀ hA_cont hDF hx hxU hbdd ht

/-- Unit-time residual bound $\|\mathcal{F}(x(1))\| \le \kappa \|\mathcal{F}(x_0)\|$ along a
preconditioned ODE defined on $[0, T]$ with $1 \le T$. -/
theorem norm_apply_one_preconditioned_ode_le {F : X → Y} {DF : X → X →L[ℝ] Y}
    {M : X → Y →L[ℝ] X} {x : ℝ → X} {x₀ : X} {U : Set X} {T : ℝ}
    (hT : 1 ≤ T) (hx₀ : x 0 = x₀)
    (hA_cont : ContinuousOn (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T))
    (hDF : ∀ s ∈ Set.Icc 0 T, HasFDerivAt F (DF (x s)) (x s))
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (M (x s) (F x₀)) (Set.Icc 0 T) s)
    (hxU : Set.MapsTo x (Set.Icc 0 T) U)
    (hbdd : BddAbove ((fun u ↦ ‖(DF u).comp (M u) + ContinuousLinearMap.id ℝ Y‖) '' U)) :
    ‖F (x 1)‖ ≤ residualDeviationSup (fun u ↦ (DF u).comp (M u)) U * ‖F x₀‖ := by
  simpa using norm_residualHomotopy_preconditioned_ode_le hx₀ hA_cont hDF hx hxU hbdd
    ⟨zero_le_one, hT⟩

end PreconditionedOdeIntegralBounds

/-! ### Finite-dimensional Euclidean specializations and sharpness witness -/

section EuclideanSpecialization

/-- Finite-dimensional Davidenko trajectory formula on $\mathbb{R}^m$: along a solution of
$\dot{x}(t) = -[\mathcal{F}'(x(t))]^{-1}\mathcal{F}(x_0)$ on $[0, 1]$ with $x(0) = x_0$,
$\mathcal{F}(x(t)) = (1 - t)\mathcal{F}(x_0)$. -/
theorem davidenko_trajectory_eq_euclidean {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {DF : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hx₀ : x 0 = x₀)
    (hDF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt F (DF (x t) :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (x t))
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x (-(DF (x t)).symm (F x₀)) (Set.Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F (x t) = (1 - t) • F x₀ :=
  davidenko_trajectory_eq hx₀ hDF hx ht

/-- Finite-dimensional zero-finding identity $\mathcal{F}(x(1)) = 0$ for Davidenko's method on
$\mathbb{R}^m$. -/
theorem davidenko_one_eq_zero_euclidean {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {DF : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hx₀ : x 0 = x₀)
    (hDF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt F (DF (x t) :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (x t))
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt x (-(DF (x t)).symm (F x₀)) (Set.Icc 0 1) t) :
    F (x 1) = 0 :=
  davidenko_one_eq_zero hx₀ hDF hx

/-- Finite-dimensional homotopy integral representation on $\mathbb{R}^n \to \mathbb{R}^m$ along a
preconditioned ODE $\dot{x}(s) = \mathcal{M}(x(s))\mathcal{F}(x_0)$. -/
theorem preconditioned_ode_homotopy_integral_eq_euclidean {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {DF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hx₀ : x 0 = x₀)
    (hA_cont : ContinuousOn (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T))
    (hDF : ∀ s ∈ Set.Icc 0 T, HasFDerivAt F (DF (x s)) (x s))
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (M (x s) (F x₀)) (Set.Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    F (x t) = (1 - t) • F x₀ +
      ∫ s in (0 : ℝ)..t,
        ((DF (x s)).comp (M (x s)) +
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) (F x₀) :=
  preconditioned_ode_homotopy_integral_eq hx₀ hA_cont hDF hx ht

/-- Finite-dimensional residual homotopy bound
$\|\mathcal{F}(x(t)) - (1 - t)\mathcal{F}(x_0)\| \le \kappa t \|\mathcal{F}(x_0)\|$ for maps
$\mathcal{F} : \mathbb{R}^n \to \mathbb{R}^m$ equipped with the standard Euclidean $L^2$ norm. -/
theorem norm_residualHomotopy_preconditioned_ode_le_euclidean {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {DF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hx₀ : x 0 = x₀)
    (hA_cont : ContinuousOn (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T))
    (hDF : ∀ s ∈ Set.Icc 0 T, HasFDerivAt F (DF (x s)) (x s))
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (M (x s) (F x₀)) (Set.Icc 0 T) s)
    (hxU : Set.MapsTo x (Set.Icc 0 T) U)
    (hbdd : BddAbove ((fun u ↦
      ‖(DF u).comp (M u) + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) '' U))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖residualHomotopy F x₀ (x t) t‖ ≤
      residualDeviationSup (fun u ↦ (DF u).comp (M u)) U * t * ‖F x₀‖ :=
  norm_residualHomotopy_preconditioned_ode_le hx₀ hA_cont hDF hx hxU hbdd ht

/-- Finite-dimensional unit-time residual bound
$\|\mathcal{F}(x(1))\| \le \kappa \|\mathcal{F}(x_0)\|$ for maps
$\mathcal{F} : \mathbb{R}^n \to \mathbb{R}^m$ equipped with the standard Euclidean $L^2$ norm. -/
theorem norm_apply_one_preconditioned_ode_le_euclidean {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {DF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 1 ≤ T) (hx₀ : x 0 = x₀)
    (hA_cont : ContinuousOn (fun s ↦ ((DF (x s)).comp (M (x s))) (F x₀)) (Set.Icc 0 T))
    (hDF : ∀ s ∈ Set.Icc 0 T, HasFDerivAt F (DF (x s)) (x s))
    (hx : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt x (M (x s) (F x₀)) (Set.Icc 0 T) s)
    (hxU : Set.MapsTo x (Set.Icc 0 T) U)
    (hbdd : BddAbove ((fun u ↦
      ‖(DF u).comp (M u) + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖) '' U)) :
    ‖F (x 1)‖ ≤ residualDeviationSup (fun u ↦ (DF u).comp (M u)) U * ‖F x₀‖ :=
  norm_apply_one_preconditioned_ode_le hT hx₀ hA_cont hDF hx hxU hbdd

/-- Sharpness and joint non-vacuity of the preconditioned ODE residual bound: for an affine map
$\mathcal{F}(u) = L(u) - y_0$ with $L : X \simeq_L Y$ over a nontrivial normed space $Y$ and damped
preconditioner $\mathcal{M}(u) = -(1 - c) L^{-1}$ ($c \ge 0$), the curve
$x(t) = x_0 - (1 - c)t\, L^{-1}(\mathcal{F}(x_0))$ solves $\dot{x} = \mathcal{M}(x)\mathcal{F}(x_0)$
with $\kappa = c$ and attains equality
$\|H(x(t), t)\| = \kappa t \|\mathcal{F}(x_0)\|$ for every $t \ge 0$. -/
theorem norm_damped_affine_trajectory_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    (L : X ≃L[ℝ] Y) (y₀ : Y) (x₀ : X) {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    let F : X → Y := fun u ↦ L u - y₀
    let M : X → Y →L[ℝ] X := fun _ ↦ -((1 - c) • (L.symm : Y →L[ℝ] X))
    let x : ℝ → X := fun s ↦ x₀ - ((1 - c) * s) • L.symm (F x₀)
    HasFDerivAt F (L : X →L[ℝ] Y) (x t) ∧
      HasDerivAt x (M (x t) (F x₀)) t ∧
      residualDeviationSup (fun u ↦ (L : X →L[ℝ] Y).comp (M u)) Set.univ = c ∧
      ‖residualHomotopy F x₀ (x t) t‖ =
        residualDeviationSup (fun u ↦ (L : X →L[ℝ] Y).comp (M u)) Set.univ * t * ‖F x₀‖ := by
  intro F M x
  have hDF : HasFDerivAt F (L : X →L[ℝ] Y) (x t) := by
    simpa [F] using L.toContinuousLinearMap.hasFDerivAt.sub_const y₀
  have hx : HasDerivAt x (M (x t) (F x₀)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 - c) * s) (1 - c) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - c)
    have hsmul : HasDerivAt (fun s : ℝ ↦ ((1 - c) * s) • L.symm (F x₀))
        ((1 - c) • L.symm (F x₀)) t := hmul.smul_const (L.symm (F x₀))
    simpa [x, M] using hsmul.const_sub x₀
  have hnorm : (fun u : X ↦ ‖(L : X →L[ℝ] Y).comp (M u) + ContinuousLinearMap.id ℝ Y‖) =
      fun _ ↦ c := by
    ext u
    have hop : (L : X →L[ℝ] Y).comp (M u) + ContinuousLinearMap.id ℝ Y =
        c • ContinuousLinearMap.id ℝ Y := by
      ext w
      simp only [M, add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_neg, map_smul,
        ContinuousLinearEquiv.apply_symm_apply]
      module
    rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hc]
  have hκ : residualDeviationSup (fun u ↦ (L : X →L[ℝ] Y).comp (M u)) Set.univ = c := by
    have hne : (Set.univ : Set X).Nonempty := ⟨x₀, trivial⟩
    rw [residualDeviationSup, hnorm, hne.image_const, csSup_singleton]
  have hhom : residualHomotopy F x₀ (x t) t = (c * t) • F x₀ := by
    simp only [residualHomotopy, F, x, map_sub, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    module
  refine ⟨hDF, hx, hκ, ?_⟩
  rw [hhom, hκ, norm_smul, Real.norm_of_nonneg (mul_nonneg hc ht)]

end EuclideanSpecialization

end Papers.arxiv_2412_05324
