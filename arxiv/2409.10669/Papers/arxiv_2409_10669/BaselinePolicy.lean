module
/- Source paper attribution (adapted work):
   Adapted from: Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling,
   Xilin Zhou, and Marco Pavone, "Realistic Extreme Behavior Generation for Improved AV Testing",
   arXiv:2409.10669 (v1), https://arxiv.org/abs/2409.10669v1. Copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Baseline Autonomous Vehicle Policy for Counterfactual Safety Evaluation

This module formalizes the reactive baseline autonomous vehicle (AV) policy used to evaluate
non-adversarial vehicle responses in synthetic counterfactual driving scenarios in Robert Dyro,
Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling, Xilin Zhou, and Marco Pavone,
*Realistic Extreme Behavior Generation for Improved AV Testing* (`arXiv:2409.10669v1`).

At each step, the ego vehicle monitors the planar positions and velocities in
`EuclideanSpace ℝ (Fin 2)` of surrounding traffic participants, predicts the minimum future
separation and the extended-nonnegative time-to-collision (`ENNReal`) under constant-velocity
extrapolation, triggers emergency braking if either safety measure falls below a prescribed
threshold, and otherwise tracks a reference state via a single-step Model Predictive Control (MPC)
quadratic program subject to componentwise acceleration bounds and pairwise safety constraints.

## Main declarations

* `eulerPos`, `eulerVel`: single-step explicit Euler position and
  velocity updates in `EuclideanSpace ℝ (Fin 2)`.
* `extrapSep`, `closestApproachTime`, `minExtrapDist`:
  constant-velocity extrapolated Euclidean separation, clamped closest-approach time, and minimum
  future separation (`Papers.arxiv_2409_10669.minExtrapDist_le_extrapSep`).
* `timeToCollision`, `emergencyBrakeTrigger`: extended-nonnegative
  time-to-collision in `ENNReal` (`Papers.arxiv_2409_10669.timeToCollision_eq_top_iff`,
  `Papers.arxiv_2409_10669.timeToCollision_eq_top_of_rCol_lt_minExtrapDist`,
  `ofReal_le_timeToCollision_iff`) and the dual-threshold emergency-braking trigger.
* `mpcTrackingCost`, `accelBox`, `mpcFeasibleSet`:
  single-step MPC quadratic tracking objective, compact convex acceleration box, and multi-agent
  distance and time-to-collision feasible set (`strictConvexOn_mpcTrackingCost`,
  `Papers.arxiv_2409_10669.exists_isMinOn_mpcTrackingCost_of_isClosed`).
* `nominalMpcAccel`: closed-form coordinatewise clamped nominal solution and its
  unique global optimality on `accelBox` (`isMinOn_mpcTrackingCost_nominalMpcAccel`,
  `Papers.arxiv_2409_10669.eq_nominalMpcAccel_of_isMinOn`) and whenever feasible in `mpcFeasibleSet`
  (`Papers.arxiv_2409_10669.isMinOn_mpcFeasibleSet_nominalMpcAccel`).
* `norm_eulerVel_brake_eq`, `norm_eulerVel_brake_lt`: exact speed
  reduction under antiparallel emergency braking deceleration.
* `exists_baselinePolicy_witness`: concrete planar witness contrasting head-on
  emergency braking with collision-free parallel-lane nominal MPC tracking.

## Source correspondence

* Section V (`sections/07_results.tex`) and Appendix "Baseline AV Policy For Evaluation"
  (`\label{sec:appendix-baseline-policy}`, `sections/20_appendix.tex`, `arXiv:2409.10669v1`):
  explicit Euler vehicle dynamics, constant-velocity minimum separation and time-to-collision
  monitoring, emergency-braking switch, and single-step MPC formulation.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2409_10669

/-! ### Explicit Euler single-step planar vehicle kinematics -/

/-- Single-step explicit Euler planar position update `x(t + 1) = x(t) + Δt • v(t)`. -/
noncomputable def eulerPos (x v : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  x + dt • v

/-- Definitional expansion of `eulerPos`. -/
theorem eulerPos_def (x v : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) :
    eulerPos x v dt = x + dt • v := by
  rfl

/-- Coordinatewise evaluation of `eulerPos`. -/
@[simp, grind =]
theorem eulerPos_apply (x v : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) (j : Fin 2) :
    eulerPos x v dt j = x j + dt * v j := by
  rfl

/-- With zero time step, `eulerPos` leaves the position unchanged. -/
@[simp, grind =]
theorem eulerPos_zero_dt (x v : EuclideanSpace ℝ (Fin 2)) :
    eulerPos x v 0 = x := by
  simp [eulerPos]

/-- Single-step explicit Euler planar velocity update `v(t + 1) = v(t) + Δt • a(t)`. -/
noncomputable def eulerVel (v a : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  v + dt • a

/-- Definitional expansion of `eulerVel`. -/
theorem eulerVel_def (v a : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) :
    eulerVel v a dt = v + dt • a := by
  rfl

/-- Coordinatewise evaluation of `eulerVel`. -/
@[simp, grind =]
theorem eulerVel_apply (v a : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) (j : Fin 2) :
    eulerVel v a dt j = v j + dt * a j := by
  rfl

/-- With zero time step, `eulerVel` leaves the velocity unchanged. -/
@[simp, grind =]
theorem eulerVel_zero_dt (v a : EuclideanSpace ℝ (Fin 2)) :
    eulerVel v a 0 = v := by
  simp [eulerVel]

/-- With zero acceleration, `eulerVel` leaves the velocity unchanged. -/
@[simp, grind =]
theorem eulerVel_zero_accel (v : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) :
    eulerVel v 0 dt = v := by
  simp [eulerVel]

/-! ### Constant-velocity extrapolation separation and closest-approach distance -/

/-- Euclidean distance between two planar vehicles at horizon `τ` under constant-velocity
extrapolation `(x + τ • v)` and `(xi + τ • vi)`. -/
noncomputable def extrapSep (x v xi vi : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) : ℝ :=
  ‖(x + τ • v) - (xi + τ • vi)‖

/-- Definitional expansion of `extrapSep`. -/
theorem extrapSep_def (x v xi vi : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    extrapSep x v xi vi τ = ‖(x + τ • v) - (xi + τ • vi)‖ := by
  rfl

/-- Extrapolated separation is always nonnegative. -/
theorem extrapSep_nonneg (x v xi vi : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    0 ≤ extrapSep x v xi vi τ :=
  norm_nonneg _

/-- At horizon `τ = 0`, the extrapolated separation equals the initial Euclidean separation. -/
@[simp, grind =]
theorem extrapSep_zero (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    extrapSep x v xi vi 0 = ‖x - xi‖ := by
  simp [extrapSep]

/-- Quadratic expansion of the squared constant-velocity separation as a polynomial in `τ`. -/
theorem extrapSep_sq_eq (x v xi vi : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    extrapSep x v xi vi τ ^ 2 =
      ‖x - xi‖ ^ 2 + 2 * τ * ⟪x - xi, v - vi⟫_ℝ + τ ^ 2 * ‖v - vi‖ ^ 2 := by
  have hvec : (x + τ • v) - (xi + τ • vi) = (x - xi) + τ • (v - vi) := by
    rw [smul_sub, add_sub_add_comm]
  rw [extrapSep_def, hvec, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Nonnegative horizon `τ ≥ 0` minimizing the future constant-velocity separation between
`(x, v)` and `(xi, vi)`. -/
noncomputable def closestApproachTime (x v xi vi : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if v = vi then 0 else max 0 (-⟪x - xi, v - vi⟫_ℝ / ‖v - vi‖ ^ 2)

/-- Definitional expansion of `closestApproachTime`. -/
theorem closestApproachTime_def (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    closestApproachTime x v xi vi =
      if v = vi then 0 else max 0 (-⟪x - xi, v - vi⟫_ℝ / ‖v - vi‖ ^ 2) := by
  rfl

/-- The closest-approach horizon is always nonnegative. -/
theorem closestApproachTime_nonneg (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ closestApproachTime x v xi vi := by
  rw [closestApproachTime_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

/-- When the relative position and relative velocity have nonnegative inner product (diverging or
orthogonal relative motion), the closest future approach occurs immediately at `τ = 0`. -/
theorem closestApproachTime_eq_zero_of_inner_nonneg {x v xi vi : EuclideanSpace ℝ (Fin 2)}
    (h : 0 ≤ ⟪x - xi, v - vi⟫_ℝ) :
    closestApproachTime x v xi vi = 0 := by
  rw [closestApproachTime_def]
  split_ifs with hv
  · rfl
  · exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

/-- Minimum future Euclidean separation over `[0, ∞)` under constant-velocity extrapolation. -/
noncomputable def minExtrapDist (x v xi vi : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  extrapSep x v xi vi (closestApproachTime x v xi vi)

/-- Definitional expansion of `minExtrapDist`. -/
theorem minExtrapDist_def (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    minExtrapDist x v xi vi = extrapSep x v xi vi (closestApproachTime x v xi vi) := by
  rfl

/-- The minimum future extrapolated separation is always nonnegative. -/
theorem minExtrapDist_nonneg (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ minExtrapDist x v xi vi :=
  extrapSep_nonneg x v xi vi _

/-- Global minimum future separation property: `minExtrapDist x v xi vi` lower-bounds the
constant-velocity separation `extrapSep x v xi vi τ` at every nonnegative future time `0 ≤ τ`. -/
theorem minExtrapDist_le_extrapSep (x v xi vi : EuclideanSpace ℝ (Fin 2)) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    minExtrapDist x v xi vi ≤ extrapSep x v xi vi τ := by
  rw [← sq_le_sq₀ (minExtrapDist_nonneg x v xi vi) (extrapSep_nonneg x v xi vi τ),
    minExtrapDist_def, extrapSep_sq_eq, extrapSep_sq_eq, closestApproachTime_def]
  split_ifs with hv
  · simp [hv]
  · set p : ℝ := ⟪x - xi, v - vi⟫_ℝ
    set q : ℝ := ‖v - vi‖ ^ 2
    have hq_pos : 0 < q := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) 2
    rcases le_or_gt (-p / q) 0 with hratio | hratio
    · rw [max_eq_left hratio]
      have hp_nonneg : 0 ≤ p := by
        have hnp : -p ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hratio hq_pos.le
          rwa [div_mul_cancel₀ _ hq_pos.ne'] at this
        linarith
      nlinarith
    · rw [max_eq_right hratio.le]
      have hdiff :
          (‖x - xi‖ ^ 2 + 2 * τ * p + τ ^ 2 * q) -
            (‖x - xi‖ ^ 2 + 2 * (-p / q) * p + (-p / q) ^ 2 * q) =
              q * (τ + p / q) ^ 2 := by
        have hq_ne : q ≠ 0 := hq_pos.ne'
        field_simp
        ring
      have hsq_nonneg : 0 ≤ q * (τ + p / q) ^ 2 := by positivity
      linarith

/-- The minimum future extrapolated separation never exceeds the initial separation `‖x - xi‖`. -/
theorem minExtrapDist_le_init (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    minExtrapDist x v xi vi ≤ ‖x - xi‖ := by
  simpa using minExtrapDist_le_extrapSep x v xi vi (le_rfl : (0 : ℝ) ≤ 0)

/-! ### Extended-nonnegative time-to-collision and emergency-braking trigger -/

/-- Extended-nonnegative time-to-collision in `ENNReal` at collision radius `rCol` under
constant-velocity extrapolation, taking the value `⊤` precisely when no future collision occurs. -/
noncomputable def timeToCollision (rCol : ℝ) (x v xi vi : EuclideanSpace ℝ (Fin 2)) : ENNReal :=
  ⨅ τ ∈ {τ : ℝ | 0 ≤ τ ∧ extrapSep x v xi vi τ ≤ rCol}, ENNReal.ofReal τ

/-- Definitional expansion of `timeToCollision`. -/
theorem timeToCollision_def (rCol : ℝ) (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    timeToCollision rCol x v xi vi =
      ⨅ τ ∈ {τ : ℝ | 0 ≤ τ ∧ extrapSep x v xi vi τ ≤ rCol}, ENNReal.ofReal τ := by
  rfl

/-- `timeToCollision` equals `⊤` if and only if the extrapolated separation stays strictly above
`rCol` at all nonnegative future horizons `τ ≥ 0`. -/
theorem timeToCollision_eq_top_iff (rCol : ℝ) (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    timeToCollision rCol x v xi vi = ⊤ ↔
      ∀ τ : ℝ, 0 ≤ τ → rCol < extrapSep x v xi vi τ := by
  simp only [timeToCollision_def, iInf_eq_top, Set.mem_ofPred_eq, ENNReal.ofReal_ne_top,
    imp_false, not_and, not_le]

/-- Whenever the collision radius `rCol` is strictly smaller than the minimum future separation
`minExtrapDist`, no collision ever occurs and `timeToCollision` equals `⊤`. -/
theorem timeToCollision_eq_top_of_rCol_lt_minExtrapDist {rCol : ℝ}
    {x v xi vi : EuclideanSpace ℝ (Fin 2)} (h : rCol < minExtrapDist x v xi vi) :
    timeToCollision rCol x v xi vi = ⊤ := by
  rw [timeToCollision_eq_top_iff]
  intro τ hτ
  exact h.trans_le (minExtrapDist_le_extrapSep x v xi vi hτ)

/-- `ENNReal.ofReal tMin` lower-bounds `timeToCollision` if and only if every future collision
instant `τ ≥ 0` with separation at most `rCol` satisfies `tMin ≤ τ`. -/
theorem ofReal_le_timeToCollision_iff (tMin rCol : ℝ) (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal tMin ≤ timeToCollision rCol x v xi vi ↔
      ∀ τ : ℝ, 0 ≤ τ → extrapSep x v xi vi τ ≤ rCol → tMin ≤ τ := by
  rw [timeToCollision_def, le_iInf₂_iff]
  refine ⟨fun h τ hτ hsep ↦ ?_, fun h τ ⟨hτ, hsep⟩ ↦ ?_⟩
  · by_cases ht : 0 ≤ tMin
    · exact (ENNReal.ofReal_le_ofReal_iff hτ).mp (h τ ⟨hτ, hsep⟩)
    · linarith
  · exact ENNReal.ofReal_le_ofReal (h τ hτ hsep)

/-- `timeToCollision` is strictly below `ENNReal.ofReal tMin` if and only if a collision within
radius `rCol` occurs at some nonnegative horizon `0 ≤ τ < tMin`. -/
theorem timeToCollision_lt_ofReal_iff (tMin rCol : ℝ) (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    timeToCollision rCol x v xi vi < ENNReal.ofReal tMin ↔
      ∃ τ : ℝ, 0 ≤ τ ∧ extrapSep x v xi vi τ ≤ rCol ∧ τ < tMin := by
  rw [← not_iff_not, not_lt, ofReal_le_timeToCollision_iff]
  push Not
  rfl

/-- Emergency-braking trigger predicate: activates when either the minimum extrapolated distance
is strictly below `dMin` or the time-to-collision is strictly below `tMin`. -/
def emergencyBrakeTrigger (rCol dMin tMin : ℝ) (x v xi vi : EuclideanSpace ℝ (Fin 2)) : Prop :=
  minExtrapDist x v xi vi < dMin ∨ timeToCollision rCol x v xi vi < ENNReal.ofReal tMin

/-- Definitional expansion of `emergencyBrakeTrigger`. -/
theorem emergencyBrakeTrigger_def (rCol dMin tMin : ℝ) (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    emergencyBrakeTrigger rCol dMin tMin x v xi vi =
      (minExtrapDist x v xi vi < dMin ∨ timeToCollision rCol x v xi vi < ENNReal.ofReal tMin) := by
  rfl

/-- Logical characterization of `emergencyBrakeTrigger`. -/
@[simp, grind =]
theorem emergencyBrakeTrigger_iff (rCol dMin tMin : ℝ) (x v xi vi : EuclideanSpace ℝ (Fin 2)) :
    emergencyBrakeTrigger rCol dMin tMin x v xi vi ↔
      minExtrapDist x v xi vi < dMin ∨ timeToCollision rCol x v xi vi < ENNReal.ofReal tMin := by
  rfl

/-! ### Single-step MPC formulation, compactness, strict convexity, and nominal solution -/

/-- Single-step Model Predictive Control quadratic trajectory-tracking cost
`‖x(t + 1) - x_ref(t + 1)‖² + (1 / 10) ‖v(t + 1) - v_ref(t + 1)‖²`. -/
noncomputable def mpcTrackingCost (x v xRef vRef : EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖eulerPos x v dt - xRef‖ ^ 2 + (1 / 10 : ℝ) * ‖eulerVel v a dt - vRef‖ ^ 2

/-- Definitional expansion of `mpcTrackingCost`. -/
theorem mpcTrackingCost_def (x v xRef vRef : EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    mpcTrackingCost x v xRef vRef dt a =
      ‖eulerPos x v dt - xRef‖ ^ 2 + (1 / 10 : ℝ) * ‖eulerVel v a dt - vRef‖ ^ 2 := by
  rfl

/-- The quadratic MPC tracking cost is nonnegative for every acceleration command. -/
theorem mpcTrackingCost_nonneg (x v xRef vRef : EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mpcTrackingCost x v xRef vRef dt a := by
  rw [mpcTrackingCost_def]
  positivity

/-- Componentwise planar acceleration box `{a | ∀ j : Fin 2, -aMax ≤ a j ∧ a j ≤ aMax}`. -/
def accelBox (aMax : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {a | ∀ j : Fin 2, -aMax ≤ a j ∧ a j ≤ aMax}

/-- Definitional expansion of `accelBox`. -/
theorem accelBox_def (aMax : ℝ) :
    accelBox aMax = {a | ∀ j : Fin 2, -aMax ≤ a j ∧ a j ≤ aMax} := by
  rfl

/-- Membership characterization for `accelBox`. -/
@[simp, grind =]
theorem mem_accelBox_iff (aMax : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    a ∈ accelBox aMax ↔ ∀ j : Fin 2, -aMax ≤ a j ∧ a j ≤ aMax := by
  rfl

/-- Zero acceleration belongs to `accelBox aMax` whenever `0 ≤ aMax`. -/
theorem zero_mem_accelBox {aMax : ℝ} (ha : 0 ≤ aMax) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ accelBox aMax :=
  fun _ ↦ ⟨by simp [ha], by simp [ha]⟩

/-- `accelBox aMax` is nonempty whenever `0 ≤ aMax`. -/
theorem accelBox_nonempty {aMax : ℝ} (ha : 0 ≤ aMax) :
    (accelBox aMax).Nonempty :=
  ⟨0, zero_mem_accelBox ha⟩

/-- The componentwise acceleration box `accelBox aMax` is convex. -/
theorem convex_accelBox (aMax : ℝ) : Convex ℝ (accelBox aMax) := by
  intro a₁ ha₁ a₂ ha₂ α β hα hβ hαβ j
  obtain ⟨h1l, h1u⟩ := ha₁ j
  obtain ⟨h2l, h2u⟩ := ha₂ j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The componentwise acceleration box `accelBox aMax` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_accelBox (aMax : ℝ) : IsCompact (accelBox aMax) := by
  have heq :
      accelBox aMax =
        WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-aMax) aMax) := by
    ext a
    simp only [mem_accelBox_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_true_left]
    exact ⟨fun ha ↦ ⟨a.ofLp, ha, rfl⟩, fun ⟨y, hy, hya⟩ ↦ hya ▸ hy⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))

/-- The componentwise acceleration box `accelBox aMax` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_accelBox (aMax : ℝ) : IsClosed (accelBox aMax) :=
  (isCompact_accelBox aMax).isClosed

/-- Single-step MPC feasible acceleration set combining the box constraint `-aMax ≤ a(t) ≤ aMax`
with next-step Euclidean separation `≥ dMin` and next-step time-to-collision `≥ tMin` against all
agents `i : ι`. -/
def mpcFeasibleSet {ι : Type*} (aMax dMin tMin rCol dt : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) (xNextAgent vNextAgent : ι → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {a ∈ accelBox aMax | ∀ i : ι,
    dMin ≤ dist (eulerPos x v dt) (xNextAgent i) ∧
    ENNReal.ofReal tMin ≤
      timeToCollision rCol (eulerPos x v dt) (eulerVel v a dt) (xNextAgent i) (vNextAgent i)}

/-- Definitional expansion of `mpcFeasibleSet`. -/
theorem mpcFeasibleSet_def {ι : Type*} (aMax dMin tMin rCol dt : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) (xNextAgent vNextAgent : ι → EuclideanSpace ℝ (Fin 2)) :
    mpcFeasibleSet aMax dMin tMin rCol dt x v xNextAgent vNextAgent =
      {a ∈ accelBox aMax | ∀ i : ι,
        dMin ≤ dist (eulerPos x v dt) (xNextAgent i) ∧
        ENNReal.ofReal tMin ≤
          timeToCollision rCol (eulerPos x v dt) (eulerVel v a dt)
            (xNextAgent i) (vNextAgent i)} := by
  rfl

/-- Membership characterization for `mpcFeasibleSet`. -/
@[simp, grind =]
theorem mem_mpcFeasibleSet_iff {ι : Type*} (aMax dMin tMin rCol dt : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) (xNextAgent vNextAgent : ι → EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 2)) :
    a ∈ mpcFeasibleSet aMax dMin tMin rCol dt x v xNextAgent vNextAgent ↔
      a ∈ accelBox aMax ∧ ∀ i : ι,
        dMin ≤ dist (eulerPos x v dt) (xNextAgent i) ∧
        ENNReal.ofReal tMin ≤
          timeToCollision rCol (eulerPos x v dt) (eulerVel v a dt)
            (xNextAgent i) (vNextAgent i) := by
  rfl

/-- Every feasible MPC acceleration belongs to the box `accelBox aMax`. -/
theorem mpcFeasibleSet_subset_accelBox {ι : Type*} (aMax dMin tMin rCol dt : ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) (xNextAgent vNextAgent : ι → EuclideanSpace ℝ (Fin 2)) :
    mpcFeasibleSet aMax dMin tMin rCol dt x v xNextAgent vNextAgent ⊆ accelBox aMax :=
  fun _ ha ↦ ha.1

/-- Convex-combination squared-norm identity in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma norm_convex_combo_sq (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    ‖α • u₁ + β • u₂‖ ^ 2 =
      α * ‖u₁‖ ^ 2 + β * ‖u₂‖ ^ 2 - α * β * ‖u₁ - u₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ, mul_pow, mul_pow]
  obtain rfl := eq_sub_of_add_eq hαβ
  ring

/-- For any positive time step `0 < dt`, `mpcTrackingCost` is strictly convex on the entire
planar acceleration space. -/
theorem strictConvexOn_mpcTrackingCost (x v xRef vRef : EuclideanSpace ℝ (Fin 2)) {dt : ℝ}
    (hdt : 0 < dt) :
    StrictConvexOn ℝ Set.univ (mpcTrackingCost x v xRef vRef dt) := by
  refine ⟨convex_univ, fun a₁ _ a₂ _ hne α β hα hβ hαβ ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin 2) := eulerVel v a₁ dt - vRef
  let u₂ : EuclideanSpace ℝ (Fin 2) := eulerVel v a₂ dt - vRef
  have hcomb : eulerVel v (α • a₁ + β • a₂) dt - vRef = α • u₁ + β • u₂ := by
    ext j
    simp only [eulerVel_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₁,
      u₂]
    linear_combination (v j - vRef j) * hαβ.symm
  have hdiff_u : u₁ - u₂ = dt • (a₁ - a₂) := by
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, eulerVel_apply, smul_eq_mul, u₁, u₂]
    ring
  have hpara := norm_convex_combo_sq u₁ u₂ hα.le hβ.le hαβ
  have hpos_diff : 0 < ‖u₁ - u₂‖ ^ 2 := by
    rw [hdiff_u, norm_smul, Real.norm_of_nonneg hdt.le, mul_pow]
    have ha_pos : 0 < ‖a₁ - a₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    positivity
  have hgap : 0 < (1 / 10 : ℝ) * (α * β * ‖u₁ - u₂‖ ^ 2) := by positivity
  have hc :
      (α + β) * ‖eulerPos x v dt - xRef‖ ^ 2 = ‖eulerPos x v dt - xRef‖ ^ 2 := by
    rw [hαβ, one_mul]
  simp only [mpcTrackingCost_def, smul_eq_mul]
  rw [hcomb]
  change ‖eulerPos x v dt - xRef‖ ^ 2 + 1 / 10 * ‖α • u₁ + β • u₂‖ ^ 2 <
    α * (‖eulerPos x v dt - xRef‖ ^ 2 + 1 / 10 * ‖u₁‖ ^ 2) +
      β * (‖eulerPos x v dt - xRef‖ ^ 2 + 1 / 10 * ‖u₂‖ ^ 2)
  rw [hpara]
  linarith

/-- `mpcTrackingCost` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_mpcTrackingCost (x v xRef vRef : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) :
    Continuous (mpcTrackingCost x v xRef vRef dt) := by
  unfold mpcTrackingCost eulerVel
  fun_prop

/-- Existence of an optimal MPC acceleration on any nonempty closed subset of `accelBox aMax`. -/
theorem exists_isMinOn_mpcTrackingCost_of_isClosed (x v xRef vRef : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) {aMax : ℝ} {s : Set (EuclideanSpace ℝ (Fin 2))} (hs_sub : s ⊆ accelBox aMax)
    (hs_closed : IsClosed s) (hs_ne : s.Nonempty) :
    ∃ aStar ∈ s, IsMinOn (mpcTrackingCost x v xRef vRef dt) s aStar :=
  ((isCompact_accelBox aMax).of_isClosed_subset hs_closed hs_sub).exists_isMinOn hs_ne
    (continuous_mpcTrackingCost x v xRef vRef dt).continuousOn

/-- Closed-form nominal single-step MPC acceleration obtained by coordinatewise clamping of the
unconstrained target acceleration `(vRef - v) / dt` to `[-aMax, aMax]`. -/
noncomputable def nominalMpcAccel (v vRef : EuclideanSpace ℝ (Fin 2)) (dt aMax : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ max (-aMax) (min aMax ((vRef j - v j) / dt)))

/-- Definitional expansion of `nominalMpcAccel`. -/
theorem nominalMpcAccel_def (v vRef : EuclideanSpace ℝ (Fin 2)) (dt aMax : ℝ) :
    nominalMpcAccel v vRef dt aMax =
      WithLp.toLp 2 (fun j : Fin 2 ↦ max (-aMax) (min aMax ((vRef j - v j) / dt))) := by
  rfl

/-- Coordinatewise evaluation of `nominalMpcAccel`. -/
@[simp, grind =]
theorem nominalMpcAccel_apply (v vRef : EuclideanSpace ℝ (Fin 2)) (dt aMax : ℝ) (j : Fin 2) :
    nominalMpcAccel v vRef dt aMax j = max (-aMax) (min aMax ((vRef j - v j) / dt)) := by
  rfl

/-- Whenever `0 ≤ aMax`, the clamped nominal acceleration `nominalMpcAccel` lies in `accelBox`. -/
theorem nominalMpcAccel_mem_accelBox (v vRef : EuclideanSpace ℝ (Fin 2)) (dt : ℝ) {aMax : ℝ}
    (ha : 0 ≤ aMax) :
    nominalMpcAccel v vRef dt aMax ∈ accelBox aMax := by
  intro j
  rw [nominalMpcAccel_apply]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Scalar clamping strong-optimality bound on `[-aMax, aMax]`. -/
private lemma sq_sub_clamp_le_sq_diff {aMax t s : ℝ} (ha : 0 ≤ aMax) (ht₁ : -aMax ≤ t)
    (ht₂ : t ≤ aMax) :
    (t - max (-aMax) (min aMax s)) ^ 2 ≤
      (t - s) ^ 2 - (max (-aMax) (min aMax s) - s) ^ 2 := by
  rcases lt_trichotomy s (-aMax) with hs | rfl | hs
  · rw [min_eq_right (by linarith), max_eq_left hs.le]
    nlinarith
  · rw [min_eq_right (by linarith), max_self]
    nlinarith
  · rcases le_or_gt s aMax with hs' | hs'
    · rw [min_eq_right hs', max_eq_right hs.le]
      nlinarith
    · rw [min_eq_left hs'.le, max_eq_right (by linarith)]
      nlinarith

/-- Quantitative strong optimality of `nominalMpcAccel` over `accelBox aMax`: for every box-feasible
acceleration `a`, the tracking cost exceeds that of `nominalMpcAccel` by at least
`(1 / 10) * dt ^ 2 * ‖a - nominalMpcAccel v vRef dt aMax‖ ^ 2`. -/
theorem mpcTrackingCost_sub_nominalMpcAccel_ge (x v xRef vRef : EuclideanSpace ℝ (Fin 2))
    {dt aMax : ℝ} (hdt : 0 < dt) (ha : 0 ≤ aMax) {a : EuclideanSpace ℝ (Fin 2)}
    (ha_mem : a ∈ accelBox aMax) :
    (1 / 10 : ℝ) * dt ^ 2 * ‖a - nominalMpcAccel v vRef dt aMax‖ ^ 2 ≤
      mpcTrackingCost x v xRef vRef dt a -
        mpcTrackingCost x v xRef vRef dt (nominalMpcAccel v vRef dt aMax) := by
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hcoord : ∀ j : Fin 2,
      dt ^ 2 * (a j - nominalMpcAccel v vRef dt aMax j) ^ 2 ≤
        (v j + dt * a j - vRef j) ^ 2 -
          (v j + dt * nominalMpcAccel v vRef dt aMax j - vRef j) ^ 2 := by
    intro j
    have hfac : ∀ u : ℝ, v j + dt * u - vRef j = dt * (u - (vRef j - v j) / dt) := by
      intro u
      field_simp
      ring
    rw [hfac (a j), hfac (nominalMpcAccel v vRef dt aMax j), mul_pow, mul_pow, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg dt)
    rw [nominalMpcAccel_apply]
    exact sq_sub_clamp_le_sq_diff ha (ha_mem j).1 (ha_mem j).2
  simp only [mpcTrackingCost_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    PiLp.sub_apply, eulerVel_apply]
  have h0 := hcoord 0
  have h1 := hcoord 1
  nlinarith

/-- For `0 < dt` and `0 ≤ aMax`, `nominalMpcAccel v vRef dt aMax` is a global minimizer of
`mpcTrackingCost` over `accelBox aMax`. -/
theorem isMinOn_mpcTrackingCost_nominalMpcAccel (x v xRef vRef : EuclideanSpace ℝ (Fin 2))
    {dt aMax : ℝ} (hdt : 0 < dt) (ha : 0 ≤ aMax) :
    IsMinOn (mpcTrackingCost x v xRef vRef dt) (accelBox aMax)
      (nominalMpcAccel v vRef dt aMax) := by
  rw [isMinOn_iff]
  intro a ha_mem
  have hge := mpcTrackingCost_sub_nominalMpcAccel_ge x v xRef vRef hdt ha ha_mem
  have hnn : 0 ≤ (1 / 10 : ℝ) * dt ^ 2 * ‖a - nominalMpcAccel v vRef dt aMax‖ ^ 2 := by
    positivity
  linarith

/-- Uniqueness of the box-constrained nominal MPC minimizer: any `a ∈ accelBox aMax` minimizing
`mpcTrackingCost` on `accelBox aMax` equals `nominalMpcAccel v vRef dt aMax`. -/
theorem eq_nominalMpcAccel_of_isMinOn {x v xRef vRef a : EuclideanSpace ℝ (Fin 2)}
    {dt aMax : ℝ} (hdt : 0 < dt) (ha : 0 ≤ aMax) (ha_mem : a ∈ accelBox aMax)
    (hmin : IsMinOn (mpcTrackingCost x v xRef vRef dt) (accelBox aMax) a) :
    a = nominalMpcAccel v vRef dt aMax := by
  have hle :
      mpcTrackingCost x v xRef vRef dt a ≤
        mpcTrackingCost x v xRef vRef dt (nominalMpcAccel v vRef dt aMax) :=
    hmin (nominalMpcAccel_mem_accelBox v vRef dt ha)
  have hge := mpcTrackingCost_sub_nominalMpcAccel_ge x v xRef vRef hdt ha ha_mem
  have hpos_c : 0 < (1 / 10 : ℝ) * dt ^ 2 := by positivity
  have hsq_le : ‖a - nominalMpcAccel v vRef dt aMax‖ ^ 2 ≤ 0 := by nlinarith
  have hsq_eq : ‖a - nominalMpcAccel v vRef dt aMax‖ ^ 2 = 0 :=
    le_antisymm hsq_le (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq))

/-- Whenever `nominalMpcAccel` satisfies the multi-agent distance and time-to-collision constraints
in `mpcFeasibleSet`, it minimizes `mpcTrackingCost` over `mpcFeasibleSet`. -/
theorem isMinOn_mpcFeasibleSet_nominalMpcAccel {ι : Type*}
    {aMax dMin tMin rCol dt : ℝ} (xRef : EuclideanSpace ℝ (Fin 2))
    {x v vRef : EuclideanSpace ℝ (Fin 2)} {xNextAgent vNextAgent : ι → EuclideanSpace ℝ (Fin 2)}
    (hdt : 0 < dt)
    (hfeas :
      nominalMpcAccel v vRef dt aMax ∈
        mpcFeasibleSet aMax dMin tMin rCol dt x v xNextAgent vNextAgent) :
    IsMinOn (mpcTrackingCost x v xRef vRef dt)
      (mpcFeasibleSet aMax dMin tMin rCol dt x v xNextAgent vNextAgent)
      (nominalMpcAccel v vRef dt aMax) := by
  have ha : 0 ≤ aMax := by linarith [(hfeas.1 0).1, (hfeas.1 0).2]
  exact (isMinOn_mpcTrackingCost_nominalMpcAccel x v xRef vRef hdt ha).of_subset
    (mpcFeasibleSet_subset_accelBox aMax dMin tMin rCol dt x v xNextAgent vNextAgent)

/-- Whenever `nominalMpcAccel` belongs to `mpcFeasibleSet`, it is the unique minimizer of
`mpcTrackingCost` over `mpcFeasibleSet`. -/
theorem eq_nominalMpcAccel_of_isMinOn_mpcFeasibleSet {ι : Type*}
    {aMax dMin tMin rCol dt : ℝ} {x v xRef vRef a : EuclideanSpace ℝ (Fin 2)}
    {xNextAgent vNextAgent : ι → EuclideanSpace ℝ (Fin 2)} (hdt : 0 < dt)
    (hfeas :
      nominalMpcAccel v vRef dt aMax ∈
        mpcFeasibleSet aMax dMin tMin rCol dt x v xNextAgent vNextAgent)
    (ha_feas : a ∈ mpcFeasibleSet aMax dMin tMin rCol dt x v xNextAgent vNextAgent)
    (hmin :
      IsMinOn (mpcTrackingCost x v xRef vRef dt)
        (mpcFeasibleSet aMax dMin tMin rCol dt x v xNextAgent vNextAgent) a) :
    a = nominalMpcAccel v vRef dt aMax := by
  have ha : 0 ≤ aMax := by linarith [(hfeas.1 0).1, (hfeas.1 0).2]
  have hle :
      mpcTrackingCost x v xRef vRef dt a ≤
        mpcTrackingCost x v xRef vRef dt (nominalMpcAccel v vRef dt aMax) :=
    hmin hfeas
  have hge := mpcTrackingCost_sub_nominalMpcAccel_ge x v xRef vRef hdt ha ha_feas.1
  have hpos_c : 0 < (1 / 10 : ℝ) * dt ^ 2 := by positivity
  have hsq_le : ‖a - nominalMpcAccel v vRef dt aMax‖ ^ 2 ≤ 0 := by nlinarith
  have hsq_eq : ‖a - nominalMpcAccel v vRef dt aMax‖ ^ 2 = 0 :=
    le_antisymm hsq_le (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq))

/-! ### Emergency braking speed reduction and concrete planar evaluation witness -/

/-- Applying antiparallel braking deceleration `aBrake = -(b / ‖v‖) • v` for one step with
`b * dt ≤ ‖v‖` reduces the Euclidean speed exactly to `‖v‖ - b * dt`. -/
theorem norm_eulerVel_brake_eq {v : EuclideanSpace ℝ (Fin 2)} {b dt : ℝ} (hv : v ≠ 0)
    (hbdt : b * dt ≤ ‖v‖) :
    ‖eulerVel v (-(b / ‖v‖) • v) dt‖ = ‖v‖ - b * dt := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
  have hscale : eulerVel v (-(b / ‖v‖) • v) dt = (1 - b * dt / ‖v‖) • v := by
    ext j
    simp only [eulerVel_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcoeff_nonneg : 0 ≤ 1 - b * dt / ‖v‖ := by
    rw [sub_nonneg, div_le_one hv_pos]
    exact hbdt
  rw [hscale, norm_smul, Real.norm_of_nonneg hcoeff_nonneg]
  field_simp

/-- For nonzero velocity `v ≠ 0`, positive step `0 < dt`, positive braking magnitude `0 < b`, and
`b * dt ≤ ‖v‖`, emergency braking strictly reduces the vehicle speed. -/
theorem norm_eulerVel_brake_lt {v : EuclideanSpace ℝ (Fin 2)} {b dt : ℝ} (hv : v ≠ 0)
    (hdt : 0 < dt) (hb : 0 < b) (hbdt : b * dt ≤ ‖v‖) :
    ‖eulerVel v (-(b / ‖v‖) • v) dt‖ < ‖v‖ := by
  rw [norm_eulerVel_brake_eq hv hbdt]
  linarith [mul_pos hb hdt]

/-- Coordinate lower bound on the Euclidean norm of a planar vector. -/
private lemma abs_apply_le_norm (w : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |w j| ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  fin_cases j
  · dsimp
    nlinarith [sq_nonneg (w 1)]
  · dsimp
    nlinarith [sq_nonneg (w 0)]

/-- Planar vector constructor for explicit concrete coordinates. -/
private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then a else b)

@[simp]
private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := by
  rfl

@[simp]
private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := by
  rfl

/-- Concrete planar witness exercising both operating modes of the baseline AV policy:
1. Against an oncoming vehicle on the same lane (`xHeadOn`, `vHeadOn`), `emergencyBrakeTrigger`
   fires and antiparallel emergency braking strictly reduces the ego speed while remaining within
   `accelBox aMax`.
2. Against a vehicle in a separated parallel lane (`xSafe`, `vSafe`), `emergencyBrakeTrigger` does
   not fire, and `nominalMpcAccel` is feasible in `mpcFeasibleSet` and uniquely minimizes
   `mpcTrackingCost`. -/
theorem exists_baselinePolicy_witness :
    ∃ (rCol dMin tMin dt aMax b : ℝ)
      (x v xRef vRef xHeadOn vHeadOn xSafe vSafe : EuclideanSpace ℝ (Fin 2)),
      0 < rCol ∧ 0 < dMin ∧ 0 < tMin ∧ 0 < dt ∧ 0 < aMax ∧ 0 < b ∧ v ≠ 0 ∧ b * dt ≤ ‖v‖ ∧
      emergencyBrakeTrigger rCol dMin tMin x v xHeadOn vHeadOn ∧
      (-(b / ‖v‖) • v) ∈ accelBox aMax ∧
      ‖eulerVel v (-(b / ‖v‖) • v) dt‖ < ‖v‖ ∧
      ¬ emergencyBrakeTrigger rCol dMin tMin x v xSafe vSafe ∧
      nominalMpcAccel v vRef dt aMax ∈
        mpcFeasibleSet aMax dMin tMin rCol dt x v
          (fun _ : Fin 1 ↦ eulerPos xSafe vSafe dt) (fun _ : Fin 1 ↦ vSafe) ∧
      IsMinOn (mpcTrackingCost x v xRef vRef dt)
        (mpcFeasibleSet aMax dMin tMin rCol dt x v
          (fun _ : Fin 1 ↦ eulerPos xSafe vSafe dt) (fun _ : Fin 1 ↦ vSafe))
        (nominalMpcAccel v vRef dt aMax) := by
  let x : EuclideanSpace ℝ (Fin 2) := vec2 0 0
  let v : EuclideanSpace ℝ (Fin 2) := vec2 4 0
  let xRef : EuclideanSpace ℝ (Fin 2) := vec2 2 0
  let vRef : EuclideanSpace ℝ (Fin 2) := vec2 5 0
  let xHeadOn : EuclideanSpace ℝ (Fin 2) := vec2 10 0
  let vHeadOn : EuclideanSpace ℝ (Fin 2) := vec2 (-6) 0
  let xSafe : EuclideanSpace ℝ (Fin 2) := vec2 10 5
  let vSafe : EuclideanSpace ℝ (Fin 2) := vec2 5 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : v 0 = 0 := by simp [hv0]
    have hv0_val : v 0 = 4 := rfl
    linarith
  have hv_norm : ‖v‖ = 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [vec2_zero, vec2_one, v]
    norm_num
  have hfeas :
      nominalMpcAccel v vRef (1 / 2) 4 ∈
        mpcFeasibleSet 4 2 3 1 (1 / 2) x v
          (fun _ : Fin 1 ↦ eulerPos xSafe vSafe (1 / 2)) (fun _ : Fin 1 ↦ vSafe) := by
    refine ⟨nominalMpcAccel_mem_accelBox v vRef (1 / 2) (by norm_num), fun _ ↦ ⟨?_, ?_⟩⟩
    · dsimp only
      rw [dist_eq_norm]
      have h1 := abs_apply_le_norm (eulerPos x v (1 / 2) - eulerPos xSafe vSafe (1 / 2)) 1
      have hy : (eulerPos x v (1 / 2) - eulerPos xSafe vSafe (1 / 2)) 1 = -5 := by
        simp only [PiLp.sub_apply, eulerPos_apply, vec2_one, x, v, xSafe, vSafe]
        norm_num
      rw [hy] at h1
      norm_num at h1
      linarith
    · dsimp only
      have hsep_next : ∀ τ : ℝ,
          5 ≤ extrapSep (eulerPos x v (1 / 2))
            (eulerVel v (nominalMpcAccel v vRef (1 / 2) 4) (1 / 2))
            (eulerPos xSafe vSafe (1 / 2)) vSafe τ := by
        intro τ
        have h1 := abs_apply_le_norm
          ((eulerPos x v (1 / 2) + τ • eulerVel v (nominalMpcAccel v vRef (1 / 2) 4) (1 / 2)) -
            (eulerPos xSafe vSafe (1 / 2) + τ • vSafe)) 1
        have hy :
            ((eulerPos x v (1 / 2) + τ • eulerVel v (nominalMpcAccel v vRef (1 / 2) 4) (1 / 2)) -
              (eulerPos xSafe vSafe (1 / 2) + τ • vSafe)) 1 = -5 := by
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, eulerPos_apply,
            eulerVel_apply, nominalMpcAccel_apply, smul_eq_mul, vec2_one, x, v, vRef, xSafe,
            vSafe]
          norm_num
        rw [hy] at h1
        norm_num at h1
        exact h1
      have hr :
          (1 : ℝ) < minExtrapDist (eulerPos x v (1 / 2))
            (eulerVel v (nominalMpcAccel v vRef (1 / 2) 4) (1 / 2))
            (eulerPos xSafe vSafe (1 / 2)) vSafe := by
        have hmin := hsep_next (closestApproachTime (eulerPos x v (1 / 2))
          (eulerVel v (nominalMpcAccel v vRef (1 / 2) 4) (1 / 2))
          (eulerPos xSafe vSafe (1 / 2)) vSafe)
        rw [← minExtrapDist_def] at hmin
        linarith
      rw [timeToCollision_eq_top_of_rCol_lt_minExtrapDist hr]
      exact le_top
  refine ⟨1, 2, 3, 1 / 2, 4, 2, x, v, xRef, vRef, xHeadOn, vHeadOn, xSafe, vSafe,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hv_ne,
    by linarith, ?_, ?_, norm_eulerVel_brake_lt hv_ne (by norm_num) (by norm_num) (by linarith),
    ?_, hfeas, isMinOn_mpcFeasibleSet_nominalMpcAccel xRef (by norm_num) hfeas⟩
  · rw [emergencyBrakeTrigger_iff]
    left
    have hsep1 : extrapSep x v xHeadOn vHeadOn 1 = 0 := by
      rw [extrapSep_def, norm_eq_zero]
      ext j
      fin_cases j
      · dsimp
        simp only [vec2_zero, x, v, xHeadOn, vHeadOn]
        norm_num
      · dsimp
        simp only [vec2_one, x, v, xHeadOn, vHeadOn]
        norm_num
    have hmin_le : minExtrapDist x v xHeadOn vHeadOn ≤ 0 := by
      simpa [hsep1] using minExtrapDist_le_extrapSep x v xHeadOn vHeadOn (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  · intro j
    rw [hv_norm]
    fin_cases j
    · dsimp
      simp only [vec2_zero, v]
      norm_num
    · dsimp
      simp only [vec2_one, v]
      norm_num
  · rw [emergencyBrakeTrigger_iff, not_or, not_lt, not_lt]
    have hsep_ge : ∀ τ : ℝ, 5 ≤ extrapSep x v xSafe vSafe τ := by
      intro τ
      have h1 : |((x + τ • v) - (xSafe + τ • vSafe)) 1| ≤ extrapSep x v xSafe vSafe τ :=
        abs_apply_le_norm _ 1
      have hy : ((x + τ • v) - (xSafe + τ • vSafe)) 1 = -5 := by
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_one,
          x, v, xSafe, vSafe]
        norm_num
      rw [hy] at h1
      norm_num at h1
      exact h1
    have hmin_ge : 5 ≤ minExtrapDist x v xSafe vSafe := hsep_ge _
    refine ⟨by linarith, ?_⟩
    have hr : (1 : ℝ) < minExtrapDist x v xSafe vSafe := by linarith
    rw [timeToCollision_eq_top_of_rCol_lt_minExtrapDist hr]
    exact le_top

end Papers.arxiv_2409_10669
