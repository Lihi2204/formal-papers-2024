module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Piccioli, "Computing an Aircraft's
   Gliding Range and Minimal Return Altitude in Presence of Obstacles and Wind",
   arXiv:2407.18056 (v1), https://arxiv.org/abs/2407.18056v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Aircraft Gliding Dynamics, GRRP, and MRAP Definitions

This module defines the three-degree-of-freedom gliding aircraft model, glide-ratio functions,
admissible trajectories, optimal control value functions, and static Hamilton-Jacobi-Bellman (HJB)
equations from `arXiv:2407.18056v1` (*Computing an Aircraft's Gliding Range and Minimal Return
Altitude in Presence of Obstacles and Wind* by Giovanni Piccioli).

## Main declarations

- `Papers.arxiv_2407_18056.vec2` and `Papers.arxiv_2407_18056.airspeedVec`: horizontal
  position/velocity vectors in `EuclideanSpace ℝ (Fin 2)` and three-dimensional airspeed vectors
  in `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2407_18056.allowedAirspeeds` and
  `Papers.arxiv_2407_18056.allowedGroundSpeeds`: admissible airspeed and ground-speed control
  sets bounded by stall speed and never-exceed speed.
- `Papers.arxiv_2407_18056.glideRatio`, `Papers.arxiv_2407_18056.altitudeLossVel`, and
  `Papers.arxiv_2407_18056.dirGlideRatio`: point-and-control glide ratio $\tilde g$, lost-altitude
  horizontal velocity, and directional optimal glide ratio $g$ on the unit circle.
- `Papers.arxiv_2407_18056.AdmissibleTimeTraj`,
  `Papers.arxiv_2407_18056.AdmissibleHeightTraj`,
  `Papers.arxiv_2407_18056.glidingReachableRegionTime`,
  `Papers.arxiv_2407_18056.glidingReachableRegion`,
  `Papers.arxiv_2407_18056.minAltitudeLossTime`, and
  `Papers.arxiv_2407_18056.minAltitudeLoss`: time-parametrized and lost-altitude-parametrized
  formulations of the Gliding Reachable Region Problem (GRRP).
- `Papers.arxiv_2407_18056.minReturnAltitude`,
  `Papers.arxiv_2407_18056.RelaxedDescTraj`,
  `Papers.arxiv_2407_18056.minReturnAltitudeRelaxed`,
  `Papers.arxiv_2407_18056.RelaxedClimbTraj`, and
  `Papers.arxiv_2407_18056.minReturnAltitudeReversed`: original ($V$), relaxed descending ($V_2$),
  and reversed climbing ($V_3$) formulations of the Minimal Return Altitude Problem (MRAP).
- `Papers.arxiv_2407_18056.IsGRRPHJBSolution`,
  `Papers.arxiv_2407_18056.IsGRRPOptimalDir`,
  `Papers.arxiv_2407_18056.IsMRAPHJBSolution`, and
  `Papers.arxiv_2407_18056.IsMRAPWindlessHJBSolution`: static HJB PDE predicates and optimal
  direction predicate.

## Source correspondence

- `apssamp.tex` Section II.A (`eq:dyn1`, `eq:dyn2`): aircraft dynamics, polar sink rate, and
  admissible ground speeds $\mathcal A_{gs}(\bm r)$.
- `apssamp.tex` Section II.B (`sec:GRRP_theory`, `eq:optimal_control_t`--`eq:opt_vect_field_grrp`):
  GRRP optimal control formulations, directional glide ratio, static HJB equation, and optimal
  path direction field (windless Section II.C eikonal reduction is formalized via
  `NumericalAnalysis.IsStationaryEikonalOn` in `ReachableRegion.lean`).
- `apssamp.tex` Section II.D (`sec:mrap_main`, `eq:V_mrap`--`eq:HJB_mrap_inicond`) and Appendix A
  (`app:mrap`, `eq:mrap_app`--`eq:mrap_windless`): MRAP value functions $V$, $V_2$, $V_3$ and
  MRAP HJB equations.

## Formalization Notes

See `README.md#formalization-notes` for documented statement discrepancies in Appendix A.1,
Appendix B, and Appendix H.
-/

public section

namespace Papers.arxiv_2407_18056

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Euclidean Plane and Airspeed Vectors -/

/-- Constructs a horizontal vector in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) from its East
and North coordinates. -/
noncomputable def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₁, x₂]

theorem vec2_def (x₁ x₂ : ℝ) : vec2 x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := by rfl

@[simp] theorem vec2_apply_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := by rfl

@[simp] theorem vec2_apply_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := by rfl

@[simp]
theorem vec2_zero : vec2 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

theorem eq_vec2 (v : EuclideanSpace ℝ (Fin 2)) : v = vec2 (v 0) (v 1) := by
  ext i; fin_cases i <;> rfl

theorem vec2_ext_iff {x₁ x₂ y₁ y₂ : ℝ} :
    vec2 x₁ x₂ = vec2 y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
      by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp]
theorem vec2_add (x₁ x₂ y₁ y₂ : ℝ) :
    vec2 x₁ x₂ + vec2 y₁ y₂ = vec2 (x₁ + y₁) (x₂ + y₂) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_sub (x₁ x₂ y₁ y₂ : ℝ) :
    vec2 x₁ x₂ - vec2 y₁ y₂ = vec2 (x₁ - y₁) (x₂ - y₂) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_neg (x₁ x₂ : ℝ) : -vec2 x₁ x₂ = vec2 (-x₁) (-x₂) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem vec2_smul (c x₁ x₂ : ℝ) : c • vec2 x₁ x₂ = vec2 (c * x₁) (c * x₂) := by
  ext i; fin_cases i <;> simp [vec2]

/-- Squared Euclidean norm of a horizontal vector `(x₁, x₂)`. -/
theorem norm_sq_vec2 (x₁ x₂ : ℝ) : ‖vec2 x₁ x₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Euclidean norm of a horizontal vector `(x₁, x₂)`. -/
theorem norm_vec2 (x₁ x₂ : ℝ) : ‖vec2 x₁ x₂‖ = √(x₁ ^ 2 + x₂ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]

/-- Euclidean inner product of two horizontal vectors `(x₁, x₂)` and `(y₁, y₂)`. -/
theorem inner_vec2 (x₁ x₂ y₁ y₂ : ℝ) :
    ⟪vec2 x₁ x₂, vec2 y₁ y₂⟫ = x₁ * y₁ + x₂ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_eq_coords (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The unit circle $S^1 \subset \mathbb{R}^2$ of unit horizontal direction vectors. -/
noncomputable def unitCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere 0 1

theorem unitCircle_def :
    unitCircle = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

@[simp]
theorem mem_unitCircle_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ unitCircle ↔ ‖u‖ = 1 := by
  simp [unitCircle]

/-- Three-dimensional airspeed vector $\bm V_{\mathrm{air}} = (\tilde a_1, \tilde a_2,
s(\|\tilde{\bm a}\|))$ associated with horizontal airspeed $\tilde{\bm a}$ and polar sink-rate
function $s$. -/
noncomputable def airspeedVec (s : ℝ → ℝ)
    (aTilde : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![aTilde 0, aTilde 1, s ‖aTilde‖]

theorem airspeedVec_def (s : ℝ → ℝ) (aTilde : EuclideanSpace ℝ (Fin 2)) :
    airspeedVec s aTilde = WithLp.toLp 2 ![aTilde 0, aTilde 1, s ‖aTilde‖] := by rfl

@[simp]
theorem airspeedVec_apply_zero (s : ℝ → ℝ) (aTilde : EuclideanSpace ℝ (Fin 2)) :
    airspeedVec s aTilde 0 = aTilde 0 := by rfl

@[simp]
theorem airspeedVec_apply_one (s : ℝ → ℝ) (aTilde : EuclideanSpace ℝ (Fin 2)) :
    airspeedVec s aTilde 1 = aTilde 1 := by rfl

@[simp]
theorem airspeedVec_apply_two (s : ℝ → ℝ) (aTilde : EuclideanSpace ℝ (Fin 2)) :
    airspeedVec s aTilde 2 = s ‖aTilde‖ := by rfl

/-- Squared Euclidean norm of the three-dimensional airspeed vector. -/
theorem norm_sq_airspeedVec (s : ℝ → ℝ) (aTilde : EuclideanSpace ℝ (Fin 2)) :
    ‖airspeedVec s aTilde‖ ^ 2 = ‖aTilde‖ ^ 2 + (s ‖aTilde‖) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, norm_sq_eq_coords]
  simp [add_assoc]

/-- Euclidean norm of the three-dimensional airspeed vector. -/
theorem norm_airspeedVec (s : ℝ → ℝ) (aTilde : EuclideanSpace ℝ (Fin 2)) :
    ‖airspeedVec s aTilde‖ = √(‖aTilde‖ ^ 2 + (s ‖aTilde‖) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_airspeedVec]

/-! ### Admissible Controls, Dynamics, and Glide Ratios -/

section DynamicsAndGlide

variable (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
  (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))

/-- Set of horizontal airspeeds $\tilde{\bm a} \in \mathbb{R}^2$ whose three-dimensional airspeed
magnitude lies strictly between the stall speed $V_{\mathrm{S}}$ and never-exceed speed
$V_{\mathrm{NE}}$. -/
def allowedAirspeeds : Set (EuclideanSpace ℝ (Fin 2)) :=
  {aTilde | vStall < ‖airspeedVec s aTilde‖ ∧ ‖airspeedVec s aTilde‖ < vNeverExceed}

theorem allowedAirspeeds_def :
    allowedAirspeeds s vStall vNeverExceed =
      {aTilde | vStall < ‖airspeedVec s aTilde‖ ∧ ‖airspeedVec s aTilde‖ < vNeverExceed} := by
  rfl

/-- Set $\mathcal{A}_{gs}(\bm r) \subset \mathbb{R}^2$ of admissible horizontal ground speeds at
three-dimensional position $\bm r = (\bm x, z)$ under wind field $\bm W$. -/
def allowedGroundSpeeds (r : EuclideanSpace ℝ (Fin 2) × ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {a | a - W r ∈ allowedAirspeeds s vStall vNeverExceed}

theorem allowedGroundSpeeds_def (r : EuclideanSpace ℝ (Fin 2) × ℝ) :
    allowedGroundSpeeds s vStall vNeverExceed W r =
      {a | a - W r ∈ allowedAirspeeds s vStall vNeverExceed} := by rfl

/-- Classical ODE form of the airspeed-controlled dynamics $\dot{\bm x}(t) = \tilde{\bm a}(t) +
\bm W(\bm x(t), z(t))$ and $\dot z(t) = s(\|\tilde{\bm a}(t)\|)$ on $[0, t_f]$. -/
def IsAirspeedODETraj (aTilde x : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → ℝ) (t_f : ℝ) : Prop :=
  0 ≤ t_f ∧
    (∀ t ∈ Icc 0 t_f, HasDerivWithinAt x (aTilde t + W (x t, z t)) (Icc 0 t_f) t) ∧
    (∀ t ∈ Icc 0 t_f, HasDerivWithinAt z (s ‖aTilde t‖) (Icc 0 t_f) t)

/-- Classical ODE form of the ground-speed-controlled dynamics $\dot{\bm x}(t) = \bm a(t)$ and
$\dot z(t) = s(\|\bm a(t) - \bm W(\bm x(t), z(t))\|)$ on $[0, t_f]$. -/
def IsGroundSpeedODETraj (a x : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → ℝ) (t_f : ℝ) : Prop :=
  0 ≤ t_f ∧
    (∀ t ∈ Icc 0 t_f, HasDerivWithinAt x (a t) (Icc 0 t_f) t) ∧
    (∀ t ∈ Icc 0 t_f, HasDerivWithinAt z (s ‖a t - W (x t, z t)‖) (Icc 0 t_f) t)

/-- Equivalence between airspeed-controlled dynamics and ground-speed-controlled dynamics under
$\bm a(t) = \tilde{\bm a}(t) + \bm W(\bm x(t), z(t))$. -/
theorem isAirspeedODETraj_iff_isGroundSpeedODETraj
    (aTilde x : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → ℝ) (t_f : ℝ) :
    IsAirspeedODETraj s W aTilde x z t_f ↔
      IsGroundSpeedODETraj s W (fun t ↦ aTilde t + W (x t, z t)) x z t_f := by
  simp [IsAirspeedODETraj, IsGroundSpeedODETraj]

/-- Glide ratio $\tilde g(\bm x, z, \bm a) = \|\bm a\| / |s(\|\bm a - \bm W(\bm x, z)\|)|$, giving
horizontal distance traveled per unit of lost altitude. -/
noncomputable def glideRatio (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖a‖ / |s ‖a - W (x, z)‖|

theorem glideRatio_def (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    glideRatio s W x z a = ‖a‖ / |s ‖a - W (x, z)‖| := by rfl

/-- Pointwise nonnegativity of `glideRatio`. -/
theorem glideRatio_nonneg (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ glideRatio s W x z a :=
  div_nonneg (norm_nonneg a) (abs_nonneg _)

@[simp]
theorem glideRatio_zero_right (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    glideRatio s W x z 0 = 0 := by simp [glideRatio]

/-- Horizontal velocity with respect to lost altitude $h$, namely
$\bm a / |s(\|\bm a - \bm W(\bm x, z)\|)| = \tilde g(\bm x, z, \bm a) (\bm a / \|\bm a\|)$. -/
noncomputable def altitudeLossVel (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (|s ‖a - W (x, z)‖|)⁻¹ • a

theorem altitudeLossVel_def (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    altitudeLossVel s W x z a = (|s ‖a - W (x, z)‖|)⁻¹ • a := by rfl

@[simp]
theorem altitudeLossVel_zero (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    altitudeLossVel s W x z 0 = 0 := by simp [altitudeLossVel]

@[simp]
theorem norm_altitudeLossVel (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    ‖altitudeLossVel s W x z a‖ = glideRatio s W x z a := by
  rw [altitudeLossVel, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs, glideRatio, div_eq_inv_mul]

/-- The horizontal velocity with respect to lost altitude factors as
$\tilde g(\bm x, z, \bm a) (\bm a / \|\bm a\|)$ for every ground speed $\bm a \in \mathbb{R}^2$. -/
theorem altitudeLossVel_eq_glideRatio_smul (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    altitudeLossVel s W x z a = glideRatio s W x z a • (‖a‖⁻¹ • a) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hnorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    rw [altitudeLossVel, glideRatio, smul_smul, div_eq_mul_inv, mul_comm ‖a‖, mul_assoc,
      mul_inv_cancel₀ hnorm, mul_one]

/-- Directional optimal glide ratio
$g(\bm y, z, \hat{\bm a}) = \sup_{r > 0,\, r \hat{\bm a} \in \mathcal{A}_{gs}(\bm y, z)}
\tilde g(\bm y, z, r \hat{\bm a})$ in direction $\hat{\bm a} \in S^1$. -/
noncomputable def dirGlideRatio (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (aHat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup {v : ℝ | ∃ r > (0 : ℝ), r • aHat ∈ allowedGroundSpeeds s vStall vNeverExceed W (y, z) ∧
    v = glideRatio s W y z (r • aHat)}

theorem dirGlideRatio_def (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (aHat : EuclideanSpace ℝ (Fin 2)) :
    dirGlideRatio s vStall vNeverExceed W y z aHat =
      sSup {v : ℝ | ∃ r > (0 : ℝ),
        r • aHat ∈ allowedGroundSpeeds s vStall vNeverExceed W (y, z) ∧
        v = glideRatio s W y z (r • aHat)} := by rfl

/-- Unrelaxed climbing horizontal velocity $\tilde g(\bm x, z, -\bm a)(\bm a / \|\bm a\|)$ for the
time-reversed Minimal Return Altitude Problem. -/
noncomputable def climbVel (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (|s ‖-a - W (x, z)‖|)⁻¹ • a

theorem climbVel_def (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    climbVel s W x z a = (|s ‖-a - W (x, z)‖|)⁻¹ • a := by rfl

@[simp]
theorem climbVel_eq_neg_altitudeLossVel_neg (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    climbVel s W x z a = -altitudeLossVel s W x z (-a) := by
  simp [climbVel, altitudeLossVel]

/-- Factorization of `climbVel` as $\tilde g(\bm x, z, -\bm a) (\bm a / \|\bm a\|)$. -/
theorem climbVel_eq_glideRatio_neg_smul (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    climbVel s W x z a = glideRatio s W x z (-a) • (‖a‖⁻¹ • a) := by
  rw [climbVel_eq_neg_altitudeLossVel_neg, altitudeLossVel_eq_glideRatio_smul]
  simp [smul_neg]

end DynamicsAndGlide

@[simp]
theorem mem_allowedAirspeeds_iff {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {aTilde : EuclideanSpace ℝ (Fin 2)} :
    aTilde ∈ allowedAirspeeds s vStall vNeverExceed ↔
      vStall < ‖airspeedVec s aTilde‖ ∧ ‖airspeedVec s aTilde‖ < vNeverExceed := by rfl

@[simp]
theorem mem_allowedGroundSpeeds_iff {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2) × ℝ} {a : EuclideanSpace ℝ (Fin 2)} :
    a ∈ allowedGroundSpeeds s vStall vNeverExceed W r ↔
      vStall < ‖airspeedVec s (a - W r)‖ ∧ ‖airspeedVec s (a - W r)‖ < vNeverExceed := by rfl

theorem mem_allowedGroundSpeeds_iff_sub {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2) × ℝ} {a : EuclideanSpace ℝ (Fin 2)} :
    a ∈ allowedGroundSpeeds s vStall vNeverExceed W r ↔
      a - W r ∈ allowedAirspeeds s vStall vNeverExceed := by rfl

@[simp]
theorem isAirspeedODETraj_iff {s : ℝ → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {aTilde x : ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ → ℝ} {t_f : ℝ} :
    IsAirspeedODETraj s W aTilde x z t_f ↔
      0 ≤ t_f ∧
        (∀ t ∈ Icc 0 t_f, HasDerivWithinAt x (aTilde t + W (x t, z t)) (Icc 0 t_f) t) ∧
        (∀ t ∈ Icc 0 t_f, HasDerivWithinAt z (s ‖aTilde t‖) (Icc 0 t_f) t) := by rfl

@[simp]
theorem isGroundSpeedODETraj_iff {s : ℝ → ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {a x : ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ → ℝ} {t_f : ℝ} :
    IsGroundSpeedODETraj s W a x z t_f ↔
      0 ≤ t_f ∧
        (∀ t ∈ Icc 0 t_f, HasDerivWithinAt x (a t) (Icc 0 t_f) t) ∧
        (∀ t ∈ Icc 0 t_f, HasDerivWithinAt z (s ‖a t - W (x t, z t)‖) (Icc 0 t_f) t) := by rfl

/-! ### GRRP and MRAP Admissible Trajectories and Value Functions -/

section OptimalControlProblems

variable (s : ℝ → ℝ) (vStall vNeverExceed : ℝ)
  (W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
  (hMin : EuclideanSpace ℝ (Fin 2) → ℝ)

/-- Admissible time-parametrized gliding trajectory on $[0, t_f]$ from $(\bm x_0, z_0)$ to $\bm y$,
satisfying the measurable ground-speed integral dynamics and obstacle/control constraints. -/
def AdmissibleTimeTraj (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → ℝ)
    (a : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ t_f ∧
    Measurable a ∧
    IntervalIntegrable a volume 0 t_f ∧
    IntervalIntegrable (fun τ ↦ s ‖a τ - W (x τ, z τ)‖) volume 0 t_f ∧
    (∀ t ∈ Icc 0 t_f, x t = x₀ + ∫ τ in (0 : ℝ)..t, a τ) ∧
    (∀ t ∈ Icc 0 t_f, z t = z₀ + ∫ τ in (0 : ℝ)..t, s ‖a τ - W (x τ, z τ)‖) ∧
    x t_f = y ∧
    (∀ t ∈ Icc 0 t_f, hMin (x t) ≤ z t) ∧
    (∀ t ∈ Icc 0 t_f, a t ∈ allowedGroundSpeeds s vStall vNeverExceed W (x t, z t))

theorem admissibleTimeTraj_def (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (t_f : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (z : ℝ → ℝ)
    (a : ℝ → EuclideanSpace ℝ (Fin 2)) :
    AdmissibleTimeTraj s vStall vNeverExceed W hMin x₀ z₀ y t_f x z a ↔
      0 ≤ t_f ∧
        Measurable a ∧
        IntervalIntegrable a volume 0 t_f ∧
        IntervalIntegrable (fun τ ↦ s ‖a τ - W (x τ, z τ)‖) volume 0 t_f ∧
        (∀ t ∈ Icc 0 t_f, x t = x₀ + ∫ τ in (0 : ℝ)..t, a τ) ∧
        (∀ t ∈ Icc 0 t_f, z t = z₀ + ∫ τ in (0 : ℝ)..t, s ‖a τ - W (x τ, z τ)‖) ∧
        x t_f = y ∧
        (∀ t ∈ Icc 0 t_f, hMin (x t) ≤ z t) ∧
        (∀ t ∈ Icc 0 t_f, a t ∈ allowedGroundSpeeds s vStall vNeverExceed W (x t, z t)) := by rfl

/-- Gliding reachable region $\mathrm{GRR}(\bm x_0, z_0)$ defined from the time-parametrized
optimal control constraints. -/
def glidingReachableRegionTime (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∃ t_f x z a, AdmissibleTimeTraj s vStall vNeverExceed W hMin x₀ z₀ y t_f x z a}

/-- Minimal altitude loss $U(\bm y) = \inf (z_0 - z(t_f))$ in the time-parametrized Gliding
Reachable Region Problem. -/
noncomputable def minAltitudeLossTime (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {loss : ℝ | ∃ t_f x z a,
    AdmissibleTimeTraj s vStall vNeverExceed W hMin x₀ z₀ y t_f x z a ∧ loss = z₀ - z t_f}

theorem minAltitudeLossTime_def (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    minAltitudeLossTime s vStall vNeverExceed W hMin x₀ z₀ y =
      sInf {loss : ℝ | ∃ t_f x z a,
        AdmissibleTimeTraj s vStall vNeverExceed W hMin x₀ z₀ y t_f x z a ∧
          loss = z₀ - z t_f} := by rfl

/-- Admissible lost-altitude-parametrized gliding trajectory on $[0, h_f]$ from $(\bm x_0, z_0)$ to
$\bm y$ satisfying the lost-altitude integral dynamics and obstacle/control constraints. -/
def AdmissibleHeightTraj (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (h_f : ℝ)
    (x a : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ h_f ∧
    Measurable a ∧
    IntervalIntegrable (fun h ↦ altitudeLossVel s W (x h) (z₀ - h) (a h)) volume 0 h_f ∧
    (∀ h ∈ Icc 0 h_f, x h = x₀ + ∫ u in (0 : ℝ)..h, altitudeLossVel s W (x u) (z₀ - u) (a u)) ∧
    x h_f = y ∧
    (∀ h ∈ Icc 0 h_f, hMin (x h) ≤ z₀ - h) ∧
    (∀ h ∈ Icc 0 h_f, a h ∈ allowedGroundSpeeds s vStall vNeverExceed W (x h, z₀ - h))

theorem admissibleHeightTraj_def (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (h_f : ℝ)
    (x a : ℝ → EuclideanSpace ℝ (Fin 2)) :
    AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a ↔
      0 ≤ h_f ∧
        Measurable a ∧
        IntervalIntegrable (fun h ↦ altitudeLossVel s W (x h) (z₀ - h) (a h)) volume 0 h_f ∧
        (∀ h ∈ Icc 0 h_f,
          x h = x₀ + ∫ u in (0 : ℝ)..h, altitudeLossVel s W (x u) (z₀ - u) (a u)) ∧
        x h_f = y ∧
        (∀ h ∈ Icc 0 h_f, hMin (x h) ≤ z₀ - h) ∧
        (∀ h ∈ Icc 0 h_f, a h ∈ allowedGroundSpeeds s vStall vNeverExceed W (x h, z₀ - h)) := by
  rfl

/-- Gliding reachable region $\mathrm{GRR}(\bm x_0, z_0)$ in the lost-altitude parametrization. -/
def glidingReachableRegion (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∃ h_f x a, AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a}

/-- Minimal altitude loss $U(\bm y) = \inf h_f$ in the lost-altitude-parametrized Gliding Reachable
Region Problem. -/
noncomputable def minAltitudeLoss (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {h_f : ℝ | ∃ x a, AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a}

theorem minAltitudeLoss_def (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    minAltitudeLoss s vStall vNeverExceed W hMin x₀ z₀ y =
      sInf {h_f : ℝ | ∃ x a,
        AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a} := by rfl

/-- Minimal return altitude function $V(\bm y) = \inf \{z_0 \mid \bm x_a \in \mathrm{GRR}(\bm y,
z_0)\}$ to reach airfield $\bm x_a$ from horizontal position $\bm y$. -/
noncomputable def minReturnAltitude (x_a y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {z₀ : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀}

theorem minReturnAltitude_def (x_a y : EuclideanSpace ℝ (Fin 2)) :
    minReturnAltitude s vStall vNeverExceed W hMin x_a y =
      sInf {z₀ : ℝ | x_a ∈ glidingReachableRegion s vStall vNeverExceed W hMin y z₀} := by rfl

/-- Admissible trajectory for the relaxed descending Minimal Return Altitude Problem dynamics,
allowing a measurable glide-ratio relaxation factor $\lambda(h) \in [0, 1]$. -/
def RelaxedDescTraj (y : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2)) (h_f : ℝ)
    (x a : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ) : Prop :=
  0 ≤ h_f ∧
    Measurable a ∧
    Measurable lam ∧
    (∀ h ∈ Icc 0 h_f, lam h ∈ Icc 0 1) ∧
    IntervalIntegrable
      (fun h ↦ lam h • altitudeLossVel s W (x h) (z₀ - h) (a h)) volume 0 h_f ∧
    (∀ h ∈ Icc 0 h_f,
      x h = y + ∫ u in (0 : ℝ)..h, lam u • altitudeLossVel s W (x u) (z₀ - u) (a u)) ∧
    x h_f = x_a ∧
    (∀ h ∈ Icc 0 h_f, hMin (x h) ≤ z₀ - h) ∧
    (∀ h ∈ Icc 0 h_f, a h ∈ allowedGroundSpeeds s vStall vNeverExceed W (x h, z₀ - h))

theorem relaxedDescTraj_def (y : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2)) (h_f : ℝ)
    (x a : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ) :
    RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam ↔
      0 ≤ h_f ∧
        Measurable a ∧
        Measurable lam ∧
        (∀ h ∈ Icc 0 h_f, lam h ∈ Icc 0 1) ∧
        IntervalIntegrable
          (fun h ↦ lam h • altitudeLossVel s W (x h) (z₀ - h) (a h)) volume 0 h_f ∧
        (∀ h ∈ Icc 0 h_f,
          x h = y + ∫ u in (0 : ℝ)..h, lam u • altitudeLossVel s W (x u) (z₀ - u) (a u)) ∧
        x h_f = x_a ∧
        (∀ h ∈ Icc 0 h_f, hMin (x h) ≤ z₀ - h) ∧
        (∀ h ∈ Icc 0 h_f, a h ∈ allowedGroundSpeeds s vStall vNeverExceed W (x h, z₀ - h)) := by
  rfl

/-- Relaxed descending minimal return altitude value function $V_2(\bm y)$. -/
noncomputable def minReturnAltitudeRelaxed (x_a y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {z₀ : ℝ | ∃ h_f x a lam,
    RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam}

theorem minReturnAltitudeRelaxed_def (x_a y : EuclideanSpace ℝ (Fin 2)) :
    minReturnAltitudeRelaxed s vStall vNeverExceed W hMin x_a y =
      sInf {z₀ : ℝ | ∃ h_f x a lam,
        RelaxedDescTraj s vStall vNeverExceed W hMin y z₀ x_a h_f x a lam} := by rfl

/-- Admissible trajectory for the time-reversed climbing Minimal Return Altitude Problem dynamics,
starting at altitude $\bar z_0$ over the airfield $\bm x_a$ and climbing by $h_f$ to reach
$\bm y$. -/
def RelaxedClimbTraj (x_a : EuclideanSpace ℝ (Fin 2)) (zBar₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (h_f : ℝ)
    (x a : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ) : Prop :=
  0 ≤ h_f ∧
    Measurable a ∧
    Measurable lam ∧
    (∀ h ∈ Icc 0 h_f, lam h ∈ Icc 0 1) ∧
    IntervalIntegrable
      (fun h ↦ lam h • climbVel s W (x h) (zBar₀ + h) (a h)) volume 0 h_f ∧
    (∀ h ∈ Icc 0 h_f,
      x h = x_a + ∫ u in (0 : ℝ)..h, lam u • climbVel s W (x u) (zBar₀ + u) (a u)) ∧
    x h_f = y ∧
    (∀ h ∈ Icc 0 h_f, hMin (x h) ≤ zBar₀ + h) ∧
    (∀ h ∈ Icc 0 h_f, -a h ∈ allowedGroundSpeeds s vStall vNeverExceed W (x h, zBar₀ + h))

theorem relaxedClimbTraj_def (x_a : EuclideanSpace ℝ (Fin 2)) (zBar₀ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (h_f : ℝ)
    (x a : ℝ → EuclideanSpace ℝ (Fin 2)) (lam : ℝ → ℝ) :
    RelaxedClimbTraj s vStall vNeverExceed W hMin x_a zBar₀ y h_f x a lam ↔
      0 ≤ h_f ∧
        Measurable a ∧
        Measurable lam ∧
        (∀ h ∈ Icc 0 h_f, lam h ∈ Icc 0 1) ∧
        IntervalIntegrable
          (fun h ↦ lam h • climbVel s W (x h) (zBar₀ + h) (a h)) volume 0 h_f ∧
        (∀ h ∈ Icc 0 h_f,
          x h = x_a + ∫ u in (0 : ℝ)..h, lam u • climbVel s W (x u) (zBar₀ + u) (a u)) ∧
        x h_f = y ∧
        (∀ h ∈ Icc 0 h_f, hMin (x h) ≤ zBar₀ + h) ∧
        (∀ h ∈ Icc 0 h_f,
          -a h ∈ allowedGroundSpeeds s vStall vNeverExceed W (x h, zBar₀ + h)) := by rfl

/-- Time-reversed climbing minimal return altitude value function
$V_3(\bm y) = \inf (\bar z_0 + h_f)$. -/
noncomputable def minReturnAltitudeReversed (x_a y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {alt : ℝ | ∃ zBar₀ h_f x a lam,
    RelaxedClimbTraj s vStall vNeverExceed W hMin x_a zBar₀ y h_f x a lam ∧ alt = zBar₀ + h_f}

theorem minReturnAltitudeReversed_def (x_a y : EuclideanSpace ℝ (Fin 2)) :
    minReturnAltitudeReversed s vStall vNeverExceed W hMin x_a y =
      sInf {alt : ℝ | ∃ zBar₀ h_f x a lam,
        RelaxedClimbTraj s vStall vNeverExceed W hMin x_a zBar₀ y h_f x a lam ∧
          alt = zBar₀ + h_f} := by rfl

end OptimalControlProblems

@[simp]
theorem mem_glidingReachableRegionTime_iff {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {hMin : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ glidingReachableRegionTime s vStall vNeverExceed W hMin x₀ z₀ ↔
      ∃ t_f x z a, AdmissibleTimeTraj s vStall vNeverExceed W hMin x₀ z₀ y t_f x z a := by rfl

@[simp]
theorem mem_glidingReachableRegion_iff {s : ℝ → ℝ} {vStall vNeverExceed : ℝ}
    {W : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    {hMin : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {z₀ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ glidingReachableRegion s vStall vNeverExceed W hMin x₀ z₀ ↔
      ∃ h_f x a, AdmissibleHeightTraj s vStall vNeverExceed W hMin x₀ z₀ y h_f x a := by rfl

/-! ### Static HJB Equations for GRRP and MRAP -/

/-- Classical solution predicate on a domain $\Omega \subseteq \mathbb{R}^2$ for the static GRRP
Hamilton-Jacobi-Bellman PDE:
$\sup_{\hat{\bm a} \in S^1} \langle \nabla U(\bm y), \hat{\bm a}\rangle g(\bm y, z_0 - U(\bm y),
\hat{\bm a}) = 1$, $z_0 - U(\bm y) \ge h_{\min}(\bm y)$, and $U(\bm x_0) = 0$. -/
def IsGRRPHJBSolution (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (U : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  U x₀ = 0 ∧
    (∀ y ∈ Ω, hMin y ≤ z₀ - U y) ∧
    (∀ y ∈ Ω \ {x₀}, DifferentiableAt ℝ U y ∧
      (⨆ aHat : unitCircle, ⟪gradient U y, (aHat : EuclideanSpace ℝ (Fin 2))⟫ *
        g y (z₀ - U y) aHat) = 1)

theorem isGRRPHJBSolution_def (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (z₀ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (U : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsGRRPHJBSolution g hMin x₀ z₀ Ω U ↔
      U x₀ = 0 ∧
        (∀ y ∈ Ω, hMin y ≤ z₀ - U y) ∧
        (∀ y ∈ Ω \ {x₀}, DifferentiableAt ℝ U y ∧
          (⨆ aHat : unitCircle, ⟪gradient U y, (aHat : EuclideanSpace ℝ (Fin 2))⟫ *
            g y (z₀ - U y) aHat) = 1) := by rfl

/-- Predicate stating that $\hat{\bm a}_G(\bm y) \in S^1$ attains the directional HJB supremum for
the Gliding Reachable Region Problem. -/
def IsGRRPOptimalDir (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : ℝ) (U : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y aHatG : EuclideanSpace ℝ (Fin 2)) : Prop :=
  aHatG ∈ unitCircle ∧
    ∀ aHat ∈ unitCircle,
      ⟪gradient U y, aHat⟫ * g y (z₀ - U y) aHat ≤
        ⟪gradient U y, aHatG⟫ * g y (z₀ - U y) aHatG

@[simp]
theorem isGRRPOptimalDir_iff {g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {z₀ : ℝ} {U : EuclideanSpace ℝ (Fin 2) → ℝ}
    {y aHatG : EuclideanSpace ℝ (Fin 2)} :
    IsGRRPOptimalDir g z₀ U y aHatG ↔
      aHatG ∈ unitCircle ∧
        ∀ aHat ∈ unitCircle,
          ⟪gradient U y, aHat⟫ * g y (z₀ - U y) aHat ≤
            ⟪gradient U y, aHatG⟫ * g y (z₀ - U y) aHatG := by rfl

/-- Classical solution predicate on $\Omega \subseteq \mathbb{R}^2$ for the general Minimal Return
Altitude Problem HJB system, requiring differentiability of $h_{\min}$ at obstacle-contact points
$V(\bm y) = h_{\min}(\bm y)$. -/
def IsMRAPHJBSolution (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (V : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  V x_a = hMin x_a ∧
    (∀ y ∈ Ω, hMin y ≤ V y) ∧
    (∀ y ∈ Ω \ {x_a}, DifferentiableAt ℝ V y ∧
      (V y = hMin y → DifferentiableAt ℝ hMin y ∧
        (⨆ aHat : unitCircle,
          ⟪gradient V y, (aHat : EuclideanSpace ℝ (Fin 2))⟫ *
            (max (1 / g y (V y) (-(aHat : EuclideanSpace ℝ (Fin 2))))
              ⟪gradient hMin y, (aHat : EuclideanSpace ℝ (Fin 2))⟫)⁻¹) = 1) ∧
      (hMin y < V y →
        (⨆ aHat : unitCircle,
          ⟪gradient V y, (aHat : EuclideanSpace ℝ (Fin 2))⟫ *
            g y (V y) (-(aHat : EuclideanSpace ℝ (Fin 2)))) = 1))

theorem isMRAPHJBSolution_def (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (V : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMRAPHJBSolution g hMin x_a Ω V ↔
      V x_a = hMin x_a ∧
        (∀ y ∈ Ω, hMin y ≤ V y) ∧
        (∀ y ∈ Ω \ {x_a}, DifferentiableAt ℝ V y ∧
          (V y = hMin y → DifferentiableAt ℝ hMin y ∧
            (⨆ aHat : unitCircle,
              ⟪gradient V y, (aHat : EuclideanSpace ℝ (Fin 2))⟫ *
                (max (1 / g y (V y) (-(aHat : EuclideanSpace ℝ (Fin 2))))
                  ⟪gradient hMin y, (aHat : EuclideanSpace ℝ (Fin 2))⟫)⁻¹) = 1) ∧
          (hMin y < V y →
            (⨆ aHat : unitCircle,
              ⟪gradient V y, (aHat : EuclideanSpace ℝ (Fin 2))⟫ *
                g y (V y) (-(aHat : EuclideanSpace ℝ (Fin 2)))) = 1)) := by rfl

/-- Classical solution predicate on $\Omega \subseteq \mathbb{R}^2$ for the simplified windless
Minimal Return Altitude Problem HJB equation, requiring differentiability of $h_{\min}$ at
obstacle-contact points $V(\bm y) = h_{\min}(\bm y)$. -/
def IsMRAPWindlessHJBSolution (gConst : ℝ)
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (V : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  V x_a = hMin x_a ∧
    (∀ y ∈ Ω, hMin y ≤ V y) ∧
    (∀ y ∈ Ω \ {x_a}, DifferentiableAt ℝ V y ∧
      (hMin y < V y → ‖gradient V y‖ = 1 / gConst) ∧
      (V y = hMin y → DifferentiableAt ℝ hMin y ∧
        ‖gradient V y‖ = max (1 / gConst) ‖gradient hMin y‖))

theorem isMRAPWindlessHJBSolution_def (gConst : ℝ)
    (hMin : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x_a : EuclideanSpace ℝ (Fin 2))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (V : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsMRAPWindlessHJBSolution gConst hMin x_a Ω V ↔
      V x_a = hMin x_a ∧
        (∀ y ∈ Ω, hMin y ≤ V y) ∧
        (∀ y ∈ Ω \ {x_a}, DifferentiableAt ℝ V y ∧
          (hMin y < V y → ‖gradient V y‖ = 1 / gConst) ∧
          (V y = hMin y → DifferentiableAt ℝ hMin y ∧
            ‖gradient V y‖ = max (1 / gConst) ‖gradient hMin y‖)) := by rfl

end Papers.arxiv_2407_18056
