module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriramkrishnan Muralikrishnan, Robert
   Speck, "Error Analysis and Parallel Scaling Study of a Parareal Parallel-in-Time Integration
   Algorithm for Particle-in-Fourier Schemes", arXiv:2407.00485,
   https://arxiv.org/abs/2407.00485, DOI: https://doi.org/10.1137/24m1673097. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00485.PhaseSpaceDynamics

import Mathlib.Analysis.ODE.Gronwall

/-!
# Kick-Drift-Kick Velocity Verlet and Boris Time Integrators for PIF

Formalization under standard Lean axioms of the Boris magnetic rotation, kick-drift-kick velocity
Verlet and Boris particle pushers on `PhaseSpace3D N_p`, exact discrete and continuous total
momentum conservation, `C^∞` smoothness, global exponential derivative/Lipschitz bounds, and
bounded-ball forward invariance for Muralikrishnan and Speck, *Error Analysis and Parallel Scaling
Study of a Parareal Parallel-in-Time Integration Algorithm for Particle-in-Fourier Schemes*
(`arXiv:2407.00485`). Second-order (`p = 2`, `O(Δt³)`) local truncation errors are proved in
`IntegratorAccuracy.lean`.

## Main declarations

- `ParticleInFourier.borisRotation`, `ParticleInFourier.borisRotationCLM`,
  `ParticleInFourier.norm_borisRotation`, `ParticleInFourier.borisRotation_neg_comp`,
  `ParticleInFourier.norm_borisRotation_sub_quadratic_le`: Boris magnetic rotation operator,
  isometry, exact time-reversibility, and cubic remainder bound.
- `ParticleInFourier.elecAccel`, `ParticleInFourier.borisHalfVelStep`,
  `ParticleInFourier.borisStep`, `ParticleInFourier.velocityVerletStep`,
  `ParticleInFourier.borisStep_zero_bfield`, `ParticleInFourier.borisStep_reversible`,
  `ParticleInFourier.velocityVerletStep_reversible`: kick-drift-kick pushers and reversibility.
- `ParticleInFourier.totalMomentum`, `ParticleInFourier.totalMomentumCLM`,
  `ParticleInFourier.totalMomentum_velocityVerletStep_matrix`,
  `ParticleInFourier.totalMomentum_pifExactPropagator`: exact discrete and continuous total
  momentum conservation independent of matrix approximation.
- `ParticleInFourier.contDiff_borisStep`, `ParticleInFourier.norm_fderiv_borisStep_le`,
  `ParticleInFourier.norm_borisStep_sub_le`, `ParticleInFourier.norm_borisStep_iterate_sub_le`,
  `ParticleInFourier.norm_borisStep_iterate_le`, `ParticleInFourier.norm_flowOfLipschitz_le`:
  smoothness, exponential derivative/Lipschitz stability, and bounded-ball forward invariance.

## Source correspondence

- Section 2 (`parapif.tex`, lines 191--195): `\eqnlab{velposPIF}` (`elecAccel`,
  `velocityVerletStep`, `borisStep`).
- Section 6.2 (`parapif.tex`, lines 508--510): kick-drift-kick velocity Verlet and Boris schemes at
  integer steps.
- Appendix A.2 (`parapif.tex`, lines 803--812): exact momentum conservation independent of matrix
  approximation.

## Formalization Notes

None.
-/

public section

open Set WithLp
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2407_00485

namespace ParticleInFourier

/-! ### 1. Boris Magnetic Rotation Operator -/

/-- Boris magnetic rotation `v ↦ v + (v + v × t) × ((2 / (1 + ‖t‖²)) • t)` implementing the
Cayley transform `(I - [t]×)⁻¹ (I + [t]×)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def borisRotation (t v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v + VlasovPoisson.euclidCross (v + VlasovPoisson.euclidCross v t) ((2 / (1 + ‖t‖ ^ 2)) • t)
/-- Definitional unfolding of `borisRotation`. -/
lemma borisRotation_def (t v : EuclideanSpace ℝ (Fin 3)) :
    borisRotation t v = v + VlasovPoisson.euclidCross (v + VlasovPoisson.euclidCross v t)
      ((2 / (1 + ‖t‖ ^ 2)) • t) := by rfl
/-- Zero rotation vector leaves every velocity fixed. -/
@[simp, grind =] lemma borisRotation_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    borisRotation 0 v = v := by simp [borisRotation_def]
/-- Zero velocity is fixed by every Boris rotation. -/
@[simp, grind =] lemma borisRotation_zero_right (t : EuclideanSpace ℝ (Fin 3)) :
    borisRotation t 0 = 0 := by simp [borisRotation_def]
/-- Additivity of `borisRotation t` in the velocity argument. -/
lemma borisRotation_add_right (t v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    borisRotation t (v₁ + v₂) = borisRotation t v₁ + borisRotation t v₂ := by
  simp only [borisRotation_def, VlasovPoisson.euclidCross_add_left]; abel
/-- Scalar homogeneity of `borisRotation t` in the velocity argument. -/
lemma borisRotation_smul_right (t : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : borisRotation t (c • v) = c • borisRotation t v := by
  rw [borisRotation_def, borisRotation_def, VlasovPoisson.euclidCross_smul_left, ← smul_add,
    VlasovPoisson.euclidCross_smul_left, smul_add]
/-- Subtraction linearity of `borisRotation t` in the velocity argument. -/
lemma borisRotation_sub_right (t v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    borisRotation t (v₁ - v₂) = borisRotation t v₁ - borisRotation t v₂ := by
  rw [sub_eq_add_neg, borisRotation_add_right, ← neg_one_smul ℝ v₂, borisRotation_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

private lemma euclidCross_triple_self (v t : EuclideanSpace ℝ (Fin 3)) :
    VlasovPoisson.euclidCross (VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t) t =
      -(‖t‖ ^ 2) • VlasovPoisson.euclidCross v t := by
  ext i; rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

/-- Exact Cayley transform identity `R_t v - (R_t v) × t = v + v × t` for `borisRotation`. -/
theorem borisRotation_sub_cross (t v : EuclideanSpace ℝ (Fin 3)) :
    borisRotation t v - VlasovPoisson.euclidCross (borisRotation t v) t =
      v + VlasovPoisson.euclidCross v t := by
  set α : ℝ := 2 / (1 + ‖t‖ ^ 2)
  have hα : α - 1 + α * ‖t‖ ^ 2 = 1 := by
    dsimp only [α]; field_simp [show 1 + ‖t‖ ^ 2 ≠ 0 by positivity]; ring
  have hR : borisRotation t v = v + α • VlasovPoisson.euclidCross v t +
      α • VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t := by
    rw [borisRotation_def, VlasovPoisson.euclidCross_smul_right,
      VlasovPoisson.euclidCross_add_left, smul_add, add_assoc]
  have hRt : VlasovPoisson.euclidCross (borisRotation t v) t = VlasovPoisson.euclidCross v t +
      α • VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t -
      (α * ‖t‖ ^ 2) • VlasovPoisson.euclidCross v t := by
    rw [hR, VlasovPoisson.euclidCross_add_left, VlasovPoisson.euclidCross_add_left,
      VlasovPoisson.euclidCross_smul_left, VlasovPoisson.euclidCross_smul_left,
      euclidCross_triple_self, smul_smul, mul_neg, neg_smul, ← sub_eq_add_neg]
  rw [hRt, hR]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination VlasovPoisson.euclidCross v t i * hα

/-- Exact Euclidean isometry `‖borisRotation t v‖ = ‖v‖` of the Boris magnetic rotation. -/
theorem norm_borisRotation (t v : EuclideanSpace ℝ (Fin 3)) : ‖borisRotation t v‖ = ‖v‖ := by
  set u := borisRotation t v
  have hinner_t : ⟪u, t⟫_ℝ = ⟪v, t⟫_ℝ := by
    dsimp only [u]; rw [borisRotation_def, inner_add_left, VlasovPoisson.euclidCross_smul_right,
      real_inner_smul_left, real_inner_comm t (VlasovPoisson.euclidCross (v +
        VlasovPoisson.euclidCross v t) t), VlasovPoisson.inner_self_euclidCross_right,
      mul_zero, add_zero]
  have hcay := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) (borisRotation_sub_cross t v)
  have hlhs : ‖u - VlasovPoisson.euclidCross u t‖ ^ 2 =
      ‖u‖ ^ 2 + ‖VlasovPoisson.euclidCross u t‖ ^ 2 := by
    rw [norm_sub_sq_real, VlasovPoisson.inner_self_euclidCross_left]; ring
  have hrhs : ‖v + VlasovPoisson.euclidCross v t‖ ^ 2 =
      ‖v‖ ^ 2 + ‖VlasovPoisson.euclidCross v t‖ ^ 2 := by
    rw [norm_add_sq_real, VlasovPoisson.inner_self_euclidCross_left]; ring
  have hlag_u := VlasovPoisson.norm_euclidCross_sq_add_inner_sq u t
  rw [hinner_t] at hlag_u
  have hmul : (1 + ‖t‖ ^ 2) * ‖u‖ ^ 2 = (1 + ‖t‖ ^ 2) * ‖v‖ ^ 2 := by
    nlinarith [hcay, hlhs, hrhs, hlag_u, VlasovPoisson.norm_euclidCross_sq_add_inner_sq v t]
  exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp
    (mul_left_cancel₀ (by positivity : 1 + ‖t‖ ^ 2 ≠ 0) hmul)

/-- Exact time-reversibility `borisRotation (-t) (borisRotation t v) = v`. -/
theorem borisRotation_neg_comp (t v : EuclideanSpace ℝ (Fin 3)) :
    borisRotation (-t) (borisRotation t v) = v := by
  set u := borisRotation t v; set w := borisRotation (-t) u
  have h1 : w + VlasovPoisson.euclidCross w t = u - VlasovPoisson.euclidCross u t := by
    have hneg : ∀ z : EuclideanSpace ℝ (Fin 3),
        VlasovPoisson.euclidCross z (-t) = -VlasovPoisson.euclidCross z t := fun z ↦ by
      rw [← neg_one_smul ℝ t, VlasovPoisson.euclidCross_smul_right, neg_one_smul]
    simpa only [w, hneg, sub_neg_eq_add, ← sub_eq_add_neg] using borisRotation_sub_cross (-t) u
  have hdiff : (w - v) + VlasovPoisson.euclidCross (w - v) t = 0 := by
    rw [VlasovPoisson.euclidCross_sub_left]
    have hsub := sub_eq_zero.mpr (h1.trans (borisRotation_sub_cross t v))
    simpa only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, neg_add_rev] using hsub
  have hinner := congrArg (fun z ↦ ⟪w - v, z⟫_ℝ) hdiff
  rw [inner_add_right, VlasovPoisson.inner_self_euclidCross_left, add_zero, inner_zero_right,
    real_inner_self_eq_norm_sq] at hinner
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))

/-- Continuous linear map packaging `borisRotation t` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def borisRotationCLM (t : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := borisRotation t, map_add' := borisRotation_add_right t
      map_smul' := fun c v ↦ by simpa using borisRotation_smul_right t c v }
    1 (fun v ↦ by change ‖borisRotation t v‖ ≤ 1 * ‖v‖; rw [one_mul, norm_borisRotation])
/-- Definitional unfolding of `borisRotationCLM`. -/
lemma borisRotationCLM_def (t : EuclideanSpace ℝ (Fin 3)) :
    borisRotationCLM t = LinearMap.mkContinuous
      { toFun := borisRotation t, map_add' := borisRotation_add_right t
        map_smul' := fun c v ↦ by simpa using borisRotation_smul_right t c v }
      1 (fun v ↦ by change ‖borisRotation t v‖ ≤ 1 * ‖v‖; rw [one_mul, norm_borisRotation]) := by
  rfl
/-- Evaluation of `borisRotationCLM` agrees with `borisRotation`. -/
@[simp, grind =] lemma borisRotationCLM_apply (t v : EuclideanSpace ℝ (Fin 3)) :
    borisRotationCLM t v = borisRotation t v := by rfl
/-- At `t = 0`, `borisRotationCLM` is the identity operator. -/
@[simp, grind =] lemma borisRotationCLM_zero :
    borisRotationCLM 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by ext v; simp
/-- Pointwise isometry `‖borisRotationCLM t v‖ = ‖v‖`. -/
theorem norm_borisRotationCLM_apply (t v : EuclideanSpace ℝ (Fin 3)) :
    ‖borisRotationCLM t v‖ = ‖v‖ := norm_borisRotation t v
/-- Operator norm bound `‖borisRotationCLM t‖ ≤ 1`. -/
theorem opNorm_borisRotationCLM_le (t : EuclideanSpace ℝ (Fin 3)) : ‖borisRotationCLM t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Exact second-order algebraic remainder identity for `borisRotation`. -/
theorem borisRotation_sub_quadratic (t v : EuclideanSpace ℝ (Fin 3)) :
    borisRotation t v - (v + (2 : ℝ) • VlasovPoisson.euclidCross v t +
        (2 : ℝ) • VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t) =
      (-(2 * ‖t‖ ^ 2 / (1 + ‖t‖ ^ 2))) • (VlasovPoisson.euclidCross v t +
        VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t) := by
  have hcoef : 2 / (1 + ‖t‖ ^ 2) - 2 = -(2 * ‖t‖ ^ 2 / (1 + ‖t‖ ^ 2)) := by
    field_simp [show 1 + ‖t‖ ^ 2 ≠ 0 by positivity]; ring
  rw [borisRotation_def, VlasovPoisson.euclidCross_smul_right, VlasovPoisson.euclidCross_add_left]
  set w := VlasovPoisson.euclidCross v t +
    VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t
  rw [show v + (2 : ℝ) • VlasovPoisson.euclidCross v t +
      (2 : ℝ) • VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t = v + (2 : ℝ) • w by
    dsimp only [w]; rw [smul_add, add_assoc], add_sub_add_left_eq_sub, ← sub_smul, hcoef]

/-- Cubic norm bound on the second-order remainder of `borisRotation`. -/
theorem norm_borisRotation_sub_quadratic_le (t v : EuclideanSpace ℝ (Fin 3)) :
    ‖borisRotation t v - (v + (2 : ℝ) • VlasovPoisson.euclidCross v t +
        (2 : ℝ) • VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t)‖ ≤
      2 * (1 + ‖t‖) * ‖t‖ ^ 3 * ‖v‖ := by
  rw [borisRotation_sub_quadratic, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2 * ‖t‖ ^ 2 / (1 + ‖t‖ ^ 2))]
  have hfrac : 2 * ‖t‖ ^ 2 / (1 + ‖t‖ ^ 2) ≤ 2 * ‖t‖ ^ 2 :=
    div_le_self (by positivity) (by linarith [sq_nonneg ‖t‖])
  have hw : ‖VlasovPoisson.euclidCross v t +
      VlasovPoisson.euclidCross (VlasovPoisson.euclidCross v t) t‖ ≤ (1 + ‖t‖) * ‖t‖ * ‖v‖ :=
    (norm_add_le _ _).trans (by
      have h1 := VlasovPoisson.norm_euclidCross_le v t
      have h2 := (VlasovPoisson.norm_euclidCross_le _ t).trans
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg t))
      nlinarith)
  exact (mul_le_mul hfrac hw (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-! ### 2. Kick-Drift-Kick Velocity Verlet and Boris Pushers on `PhaseSpace3D N_p` -/

section Pushers

variable {N_p : ℕ} (q_e m_e : ℝ) (E_self : ParticleConfig3D N_p → ParticleConfig3D N_p)
  (E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  (B_ext : EuclideanSpace ℝ (Fin 3))

/-- Electric acceleration `x ↦ (q_e / m_e) • (E_self x + E_ext ∘ x)` on `ParticleConfig3D N_p`. -/
noncomputable def elecAccel (x : ParticleConfig3D N_p) : ParticleConfig3D N_p :=
  toLp 2 fun i ↦ (q_e / m_e) • (E_self x i + E_ext (x i))
/-- Definitional unfolding of `elecAccel`. -/
lemma elecAccel_def (x : ParticleConfig3D N_p) :
    elecAccel q_e m_e E_self E_ext x =
      toLp 2 fun i ↦ (q_e / m_e) • (E_self x i + E_ext (x i)) := by rfl
/-- Particlewise evaluation of `elecAccel`. -/
@[simp, grind =] lemma elecAccel_apply (x : ParticleConfig3D N_p) (i : Fin N_p) :
    elecAccel q_e m_e E_self E_ext x i = (q_e / m_e) • (E_self x i + E_ext (x i)) := by rfl

/-- Symmetric half-step Boris velocity update at fixed `x` with half-step angle
`t_half = (q_e * Δt / (4 * m_e)) • B_ext`. -/
noncomputable def borisHalfVelStep (Δt : ℝ) (x v : ParticleConfig3D N_p) : ParticleConfig3D N_p :=
  toLp 2 fun i ↦ borisRotation ((q_e * Δt / (4 * m_e)) • B_ext)
    (v i + (Δt / 4) • elecAccel q_e m_e E_self E_ext x i) +
    (Δt / 4) • elecAccel q_e m_e E_self E_ext x i
/-- Definitional unfolding of `borisHalfVelStep`. -/
lemma borisHalfVelStep_def (Δt : ℝ) (x v : ParticleConfig3D N_p) :
    borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x v = toLp 2 fun i ↦
      borisRotation ((q_e * Δt / (4 * m_e)) • B_ext)
        (v i + (Δt / 4) • elecAccel q_e m_e E_self E_ext x i) +
        (Δt / 4) • elecAccel q_e m_e E_self E_ext x i := by rfl
/-- Particlewise evaluation of `borisHalfVelStep`. -/
@[simp, grind =] lemma borisHalfVelStep_apply (Δt : ℝ) (x v : ParticleConfig3D N_p) (i : Fin N_p) :
    borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x v i =
      borisRotation ((q_e * Δt / (4 * m_e)) • B_ext)
        (v i + (Δt / 4) • elecAccel q_e m_e E_self E_ext x i) +
        (Δt / 4) • elecAccel q_e m_e E_self E_ext x i := by rfl
/-- At `B_ext = 0`, `borisHalfVelStep` reduces to the half electric kick `v + (Δt / 2) • a(x)`. -/
lemma borisHalfVelStep_zero_bfield (Δt : ℝ) (x v : ParticleConfig3D N_p) :
    borisHalfVelStep q_e m_e E_self E_ext 0 Δt x v =
      v + (Δt / 2) • elecAccel q_e m_e E_self E_ext x := by
  ext i d
  simp only [borisHalfVelStep_apply, smul_zero, borisRotation_zero_left, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; ring
/-- At `Δt = 0`, `borisHalfVelStep` leaves the velocity unchanged. -/
@[simp, grind =] lemma borisHalfVelStep_zero_dt (x v : ParticleConfig3D N_p) :
    borisHalfVelStep q_e m_e E_self E_ext B_ext 0 x v = v := by ext i d; simp
/-- Exact time-reversibility of `borisHalfVelStep` at fixed configuration `x`. -/
theorem borisHalfVelStep_reversible (Δt : ℝ) (x v : ParticleConfig3D N_p) :
    borisHalfVelStep q_e m_e E_self E_ext B_ext (-Δt) x
        (borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x v) = v := by
  ext i d
  have ht : (q_e * (-Δt) / (4 * m_e)) • B_ext = -((q_e * Δt / (4 * m_e)) • B_ext) := by
    rw [← neg_smul]; congr 1; ring
  have hq : (-Δt / 4) • elecAccel q_e m_e E_self E_ext x i =
      -((Δt / 4) • elecAccel q_e m_e E_self E_ext x i) := by rw [← neg_smul]; congr 1; ring
  simp only [borisHalfVelStep_apply, ht, hq, add_neg_cancel_right, borisRotation_neg_comp]

/-- Symmetric kick-drift-kick Boris pusher on `PhaseSpace3D N_p` (`parapif.tex`, Section 6.2). -/
noncomputable def borisStep (Δt : ℝ) (u : PhaseSpace3D N_p) : PhaseSpace3D N_p :=
  let v_half := borisHalfVelStep q_e m_e E_self E_ext B_ext Δt (phasePos u) (phaseVel u)
  let x_next := phasePos u + Δt • v_half
  mkPhaseState x_next (borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x_next v_half)
/-- Definitional unfolding of `borisStep`. -/
lemma borisStep_def (Δt : ℝ) (u : PhaseSpace3D N_p) :
    borisStep q_e m_e E_self E_ext B_ext Δt u =
      let v_half := borisHalfVelStep q_e m_e E_self E_ext B_ext Δt (phasePos u) (phaseVel u)
      let x_next := phasePos u + Δt • v_half
      mkPhaseState x_next (borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x_next v_half) := by rfl

/-- Kick-drift-kick velocity Verlet pusher on `PhaseSpace3D N_p` for `B_ext = 0`. -/
noncomputable def velocityVerletStep (Δt : ℝ) (u : PhaseSpace3D N_p) : PhaseSpace3D N_p :=
  let v_half := phaseVel u + (Δt / 2) • elecAccel q_e m_e E_self E_ext (phasePos u)
  let x_next := phasePos u + Δt • v_half
  mkPhaseState x_next (v_half + (Δt / 2) • elecAccel q_e m_e E_self E_ext x_next)
/-- Definitional unfolding of `velocityVerletStep`. -/
lemma velocityVerletStep_def (Δt : ℝ) (u : PhaseSpace3D N_p) :
    velocityVerletStep q_e m_e E_self E_ext Δt u =
      let v_half := phaseVel u + (Δt / 2) • elecAccel q_e m_e E_self E_ext (phasePos u)
      let x_next := phasePos u + Δt • v_half
      mkPhaseState x_next (v_half + (Δt / 2) • elecAccel q_e m_e E_self E_ext x_next) := by rfl
/-- In zero magnetic field, `borisStep` coincides identically with `velocityVerletStep`. -/
theorem borisStep_zero_bfield (Δt : ℝ) (u : PhaseSpace3D N_p) :
    borisStep q_e m_e E_self E_ext 0 Δt u = velocityVerletStep q_e m_e E_self E_ext Δt u := by
  simp only [borisStep_def, velocityVerletStep_def, borisHalfVelStep_zero_bfield]
private lemma velocityVerletStep_eq_borisStep (Δt : ℝ) :
    velocityVerletStep q_e m_e E_self E_ext Δt = borisStep q_e m_e E_self E_ext 0 Δt :=
  funext fun u ↦ (borisStep_zero_bfield q_e m_e E_self E_ext Δt u).symm
/-- At `Δt = 0`, `borisStep` is the identity map on `PhaseSpace3D N_p`. -/
@[simp, grind =] theorem borisStep_zero_dt (u : PhaseSpace3D N_p) :
    borisStep q_e m_e E_self E_ext B_ext 0 u = u := by simp [borisStep_def]
/-- At `Δt = 0`, `velocityVerletStep` is the identity map on `PhaseSpace3D N_p`. -/
@[simp, grind =] theorem velocityVerletStep_zero_dt (u : PhaseSpace3D N_p) :
    velocityVerletStep q_e m_e E_self E_ext 0 u = u := by
  rw [← borisStep_zero_bfield, borisStep_zero_dt]
/-- Exact time-reversibility `borisStep ... (-Δt) (borisStep ... Δt u) = u`. -/
theorem borisStep_reversible (Δt : ℝ) (u : PhaseSpace3D N_p) :
    borisStep q_e m_e E_self E_ext B_ext (-Δt) (borisStep q_e m_e E_self E_ext B_ext Δt u) = u := by
  rw [borisStep_def, borisStep_def]; dsimp only
  rw [phasePos_mkPhaseState, phaseVel_mkPhaseState, borisHalfVelStep_reversible, neg_smul,
    add_neg_cancel_right, borisHalfVelStep_reversible, mkPhaseState_phasePos_phaseVel]
/-- Exact time-reversibility `velocityVerletStep ... (-Δt) (velocityVerletStep ... Δt u) = u`. -/
theorem velocityVerletStep_reversible (Δt : ℝ) (u : PhaseSpace3D N_p) :
    velocityVerletStep q_e m_e E_self E_ext (-Δt)
        (velocityVerletStep q_e m_e E_self E_ext Δt u) = u := by
  rw [← borisStep_zero_bfield, ← borisStep_zero_bfield, borisStep_reversible]

end Pushers

/-! ### 3. Exact Total Momentum Conservation -/

private noncomputable abbrev configEquiv (N_p : ℕ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))
private noncomputable abbrev configProj (N_p : ℕ) (i : Fin N_p) :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i

/-- Total mechanical momentum `∑ i, m_e • v_i` of an `N_p`-particle phase-space state. -/
def totalMomentum {N_p : ℕ} (m_e : ℝ) (u : PhaseSpace3D N_p) : EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin N_p, m_e • phaseVel u i
/-- Definitional unfolding of `totalMomentum`. -/
lemma totalMomentum_def {N_p : ℕ} (m_e : ℝ) (u : PhaseSpace3D N_p) :
    totalMomentum m_e u = ∑ i : Fin N_p, m_e • phaseVel u i := by rfl
/-- Total momentum of the zero phase-space state vanishes. -/
@[simp, grind =] lemma totalMomentum_zero {N_p : ℕ} (m_e : ℝ) :
    totalMomentum m_e (0 : PhaseSpace3D N_p) = 0 := by simp [totalMomentum_def]
/-- Additivity of `totalMomentum`. -/
lemma totalMomentum_add {N_p : ℕ} (m_e : ℝ) (u w : PhaseSpace3D N_p) :
    totalMomentum m_e (u + w) = totalMomentum m_e u + totalMomentum m_e w := by
  simp only [totalMomentum_def, phaseVel_add, PiLp.add_apply, smul_add, Finset.sum_add_distrib]
/-- Subtraction compatibility of `totalMomentum`. -/
lemma totalMomentum_sub {N_p : ℕ} (m_e : ℝ) (u w : PhaseSpace3D N_p) :
    totalMomentum m_e (u - w) = totalMomentum m_e u - totalMomentum m_e w := by
  simp only [totalMomentum_def, phaseVel_sub, PiLp.sub_apply, smul_sub, Finset.sum_sub_distrib]
/-- Scalar homogeneity of `totalMomentum`. -/
lemma totalMomentum_smul {N_p : ℕ} (m_e c : ℝ) (u : PhaseSpace3D N_p) :
    totalMomentum m_e (c • u) = c • totalMomentum m_e u := by
  simp only [totalMomentum_def, phaseVel_smul, PiLp.smul_apply, smul_comm m_e c, ← Finset.smul_sum]

/-- Continuous linear map packaging `totalMomentum m_e` on `PhaseSpace3D N_p`. -/
noncomputable def totalMomentumCLM (N_p : ℕ) (m_e : ℝ) :
    PhaseSpace3D N_p →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin N_p, m_e • ((configProj N_p i).comp (phaseVelCLM N_p))
/-- Definitional unfolding of `totalMomentumCLM`. -/
lemma totalMomentumCLM_def (N_p : ℕ) (m_e : ℝ) :
    totalMomentumCLM N_p m_e = ∑ i : Fin N_p, m_e • ((PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i).comp (phaseVelCLM N_p)) := by rfl
/-- Evaluation of `totalMomentumCLM` agrees with `totalMomentum`. -/
@[simp, grind =] lemma totalMomentumCLM_apply {N_p : ℕ} (m_e : ℝ) (u : PhaseSpace3D N_p) :
    totalMomentumCLM N_p m_e u = totalMomentum m_e u := by
  simp [totalMomentumCLM_def, totalMomentum_def]

/-- Unconditional zero net self-force `∑ i, q_e • E_self(P)_i = 0` for any particle-to-mode matrix
`P : Matrix (Mode3D N) (Fin N_p) ℂ` (covering NUDFT-PIF, NUFFT-PIF, and FFT-PIC). -/
theorem sum_smul_matrixElectrostaticField_eq_zero {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ)
    (P : Matrix (Mode3D N) (Fin N_p) ℂ) :
    ∑ i : Fin N_p, q_e • matrixElectrostaticField wavevec q_e P i = 0 := by
  ext d; simp only [PiLp.zero_apply]
  rw [show (∑ i : Fin N_p, q_e • matrixElectrostaticField wavevec q_e P i) d =
      ∑ i : Fin N_p, q_e * matrixElectrostaticField wavevec q_e P i d by simp]
  simp_rw [matrixElectrostaticField_apply]
  exact sum_re_conjTranspose_poissonFourierMatrix_mul_eq_zero wavevec d P (fun _ ↦ q_e)

/-- Zero sum of matrix-induced electrostatic fields `∑ i, E_self(P)_i = 0` whenever `q_e ≠ 0`. -/
theorem sum_matrixElectrostaticField_eq_zero {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) {q_e : ℝ} (hq : q_e ≠ 0)
    (P : Matrix (Mode3D N) (Fin N_p) ℂ) :
    ∑ i : Fin N_p, matrixElectrostaticField wavevec q_e P i = 0 := by
  have h := sum_smul_matrixElectrostaticField_eq_zero wavevec q_e P
  rw [← Finset.smul_sum] at h; exact smul_right_injective _ hq (h.trans (smul_zero q_e).symm)

private lemma sum_mass_elecAccel_matrix_eq_zero {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ) {m_e : ℝ} (hm : m_e ≠ 0)
    (P : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ) (x : ParticleConfig3D N_p) :
    ∑ i : Fin N_p, m_e • elecAccel q_e m_e
        (fun y ↦ matrixElectrostaticField wavevec q_e (P y)) 0 x i = 0 := by
  simp_rw [elecAccel_apply, Pi.zero_apply, add_zero, smul_smul, mul_div_cancel₀ _ hm]
  exact sum_smul_matrixElectrostaticField_eq_zero wavevec q_e (P x)

/-- Exact discrete total momentum conservation for one `velocityVerletStep` under any matrix-induced
self-consistent electrostatic field (`parapif.tex`, Appendix A.2). -/
theorem totalMomentum_velocityVerletStep_matrix {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ) {m_e : ℝ} (hm : m_e ≠ 0)
    (P : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ) (Δt : ℝ) (u : PhaseSpace3D N_p) :
    totalMomentum m_e (velocityVerletStep q_e m_e
        (fun x ↦ matrixElectrostaticField wavevec q_e (P x)) 0 Δt u) = totalMomentum m_e u := by
  have hsum : ∀ x, ∑ i : Fin N_p, m_e • ((Δt / 2) • elecAccel q_e m_e
      (fun y ↦ matrixElectrostaticField wavevec q_e (P y)) 0 x i) = 0 := fun x ↦ by
    simp_rw [smul_comm m_e (Δt / 2)]
    rw [← Finset.smul_sum, sum_mass_elecAccel_matrix_eq_zero wavevec q_e hm P, smul_zero]
  rw [velocityVerletStep_def, totalMomentum_def]; dsimp only
  simp only [phaseVel_mkPhaseState, PiLp.add_apply, PiLp.smul_apply, smul_add,
    Finset.sum_add_distrib, hsum, add_zero]; rfl

/-- Exact discrete total momentum conservation over arbitrarily many `velocityVerletStep` steps. -/
theorem totalMomentum_velocityVerletStep_matrix_iterate {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ) {m_e : ℝ} (hm : m_e ≠ 0)
    (P : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ)
    (Δt : ℝ) (n : ℕ) (u : PhaseSpace3D N_p) :
    totalMomentum m_e ((velocityVerletStep q_e m_e
        (fun x ↦ matrixElectrostaticField wavevec q_e (P x)) 0 Δt)^[n] u) =
      totalMomentum m_e u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', totalMomentum_velocityVerletStep_matrix wavevec q_e hm P, ih]

/-- Exact discrete total momentum conservation for `borisStep` with `E_ext = 0` and `B_ext = 0`. -/
theorem totalMomentum_borisStep_zero_bfield_matrix {N N_p : ℕ}
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) (q_e : ℝ) {m_e : ℝ} (hm : m_e ≠ 0)
    (P : ParticleConfig3D N_p → Matrix (Mode3D N) (Fin N_p) ℂ) (Δt : ℝ) (u : PhaseSpace3D N_p) :
    totalMomentum m_e (borisStep q_e m_e
        (fun x ↦ matrixElectrostaticField wavevec q_e (P x)) 0 0 Δt u) = totalMomentum m_e u := by
  rw [borisStep_zero_bfield, totalMomentum_velocityVerletStep_matrix wavevec q_e hm P]

/-- Exact continuous-time total momentum conservation along `pifExactPropagator` when `m_e ≠ 0`,
`E_ext = 0`, and `B_ext = 0`. -/
theorem totalMomentum_pifExactPropagator {N N_p : ℕ} {L : ℝ} (hL : 0 < L)
    (q_e : ℝ) {m_e : ℝ} (hm : m_e ≠ 0) (S_k : Mode3D N → ℂ)
    (wavevec : Mode3D N → EuclideanSpace ℝ (Fin 3)) {K_ext : ℝ≥0}
    (hext : LipschitzWith K_ext (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (t : ℝ) (u : PhaseSpace3D N_p) :
    totalMomentum m_e (pifExactPropagator hL q_e m_e S_k wavevec hext 0 t u) =
      totalMomentum m_e u := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ totalMomentumCLM N_p m_e (pifExactPropagator hL q_e m_e S_k wavevec hext 0 s u)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦
    ((totalMomentumCLM N_p m_e).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pifExactPropagator hL q_e m_e S_k wavevec hext 0 u s)).congr_deriv (by
      rw [totalMomentumCLM_apply, totalMomentum_def]
      simp_rw [phaseVel_pifPhaseVectorField_apply, Pi.zero_apply, add_zero,
        VlasovPoisson.lorentzAccel_zero_bfield, smul_smul, mul_div_cancel₀ _ hm,
        pifElectrostaticField_def]
      exact sum_smul_matrixElectrostaticField_eq_zero wavevec q_e _)
  simpa only [g, totalMomentumCLM_apply, pifExactPropagator_zero] using
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv)
      t 0

/-! ### 4. Smoothness, Derivative Norm Bound, Global Lipschitz Continuity, and Ball Invariance -/

/-- Particlewise Boris magnetic rotation operator on `ParticleConfig3D N_p`. -/
noncomputable def borisRotationConfigCLM (N_p : ℕ) (t : EuclideanSpace ℝ (Fin 3)) :
    ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin N_p ↦ (borisRotationCLM t).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i))
/-- Particlewise evaluation of `borisRotationConfigCLM`. -/
@[simp, grind =] lemma borisRotationConfigCLM_apply {N_p : ℕ} (t : EuclideanSpace ℝ (Fin 3))
    (v : ParticleConfig3D N_p) (i : Fin N_p) :
    borisRotationConfigCLM N_p t v i = borisRotation t (v i) := by rfl
/-- Exact `L²` isometry `‖borisRotationConfigCLM N_p t v‖ = ‖v‖`. -/
theorem norm_borisRotationConfigCLM_apply {N_p : ℕ} (t : EuclideanSpace ℝ (Fin 3))
    (v : ParticleConfig3D N_p) : ‖borisRotationConfigCLM N_p t v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [borisRotationConfigCLM_apply, norm_borisRotation])
/-- Operator norm bound `‖borisRotationConfigCLM N_p t‖ ≤ 1`. -/
theorem opNorm_borisRotationConfigCLM_le {N_p : ℕ} (t : EuclideanSpace ℝ (Fin 3)) :
    ‖borisRotationConfigCLM N_p t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, norm_borisRotationConfigCLM_apply]
/-- Operator norm bound `‖borisRotationConfigCLM N_p t + I‖ ≤ 2`. -/
theorem opNorm_borisRotationConfigCLM_add_id_le {N_p : ℕ} (t : EuclideanSpace ℝ (Fin 3)) :
    ‖borisRotationConfigCLM N_p t + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)‖ ≤ 2 :=
  (norm_add_le _ _).trans (by
    linarith [opNorm_borisRotationConfigCLM_le (N_p := N_p) t,
      ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ParticleConfig3D N_p)])

/-- Linear free-drift map `(x, v) ↦ (x + Δt • v, v)` on `PhaseSpace3D N_p`. -/
noncomputable def driftCLM (N_p : ℕ) (Δt : ℝ) : PhaseSpace3D N_p →L[ℝ] PhaseSpace3D N_p :=
  (mkPhaseStateCLM N_p).comp ((phasePosCLM N_p + Δt • phaseVelCLM N_p).prod (phaseVelCLM N_p))
/-- Evaluation of `driftCLM`. -/
@[simp, grind =] lemma driftCLM_apply {N_p : ℕ} (Δt : ℝ) (u : PhaseSpace3D N_p) :
    driftCLM N_p Δt u = mkPhaseState (phasePos u + Δt • phaseVel u) (phaseVel u) := by
  simp [driftCLM]
private lemma norm_phasePos_le {N_p : ℕ} (u : PhaseSpace3D N_p) : ‖phasePos u‖ ≤ ‖u‖ := by
  simpa using norm_phasePos_sub_le u 0
private lemma norm_phaseVel_le {N_p : ℕ} (u : PhaseSpace3D N_p) : ‖phaseVel u‖ ≤ ‖u‖ := by
  simpa using norm_phaseVel_sub_le u 0
private lemma opNorm_driftCLM_le {N_p : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    ‖driftCLM N_p Δt‖ ≤ 1 + Δt := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun h ↦ ?_
  have hadd : ‖mkPhaseState (Δt • phaseVel h) 0‖ = Δt * ‖phaseVel h‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [norm_sq_phaseState]; simp [norm_smul, Real.norm_of_nonneg hΔt, mul_pow])
  rw [show driftCLM N_p Δt h = h + mkPhaseState (Δt • phaseVel h) 0 from
    phaseState_ext (by simp) (by simp)]
  exact ((norm_add_le _ _).trans (add_le_add le_rfl (hadd.le.trans (mul_le_mul_of_nonneg_left
    (norm_phaseVel_le h) hΔt)))).trans_eq (by ring)
private lemma norm_driftCLM_le_exp {N_p : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (u : PhaseSpace3D N_p) :
    ‖driftCLM N_p Δt u‖ ≤ Real.exp Δt * ‖u‖ :=
  ((driftCLM N_p Δt).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    ((opNorm_driftCLM_le hΔt).trans (by linarith [Real.add_one_le_exp Δt])) (norm_nonneg u))
private lemma norm_driftCLM_sub_le {N_p : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (u w : PhaseSpace3D N_p) :
    ‖driftCLM N_p Δt u - driftCLM N_p Δt w‖ ≤ Real.exp Δt * ‖u - w‖ := by
  rw [← map_sub]; exact norm_driftCLM_le_exp hΔt (u - w)

/-- Velocity-component embedding `v ↦ (0, v)` into `PhaseSpace3D N_p`. -/
noncomputable def inrPhaseCLM (N_p : ℕ) : ParticleConfig3D N_p →L[ℝ] PhaseSpace3D N_p :=
  (mkPhaseStateCLM N_p).comp (ContinuousLinearMap.inr ℝ _ _)
/-- Evaluation of `inrPhaseCLM`. -/
@[simp, grind =] lemma inrPhaseCLM_apply {N_p : ℕ} (v : ParticleConfig3D N_p) :
    inrPhaseCLM N_p v = mkPhaseState 0 v := by simp [inrPhaseCLM]
/-- Isometric norm preservation `‖inrPhaseCLM N_p v‖ = ‖v‖`. -/
theorem norm_inrPhaseCLM_apply {N_p : ℕ} (v : ParticleConfig3D N_p) :
    ‖inrPhaseCLM N_p v‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm_sq_phaseState]; simp)
private lemma norm_mkPhaseState_rot_add_le {N_p : ℕ} (t : EuclideanSpace ℝ (Fin 3))
    (u : PhaseSpace3D N_p) (w : ParticleConfig3D N_p) :
    ‖mkPhaseState (phasePos u) (borisRotationConfigCLM N_p t (phaseVel u) + w)‖ ≤ ‖u‖ + ‖w‖ := by
  have hiso : ‖mkPhaseState (phasePos u) (borisRotationConfigCLM N_p t (phaseVel u))‖ = ‖u‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_phaseState, phasePos_mkPhaseState, phaseVel_mkPhaseState,
        norm_borisRotationConfigCLM_apply, ← norm_sq_phaseState])
  rw [show mkPhaseState (phasePos u) (borisRotationConfigCLM N_p t (phaseVel u) + w) =
      mkPhaseState (phasePos u) (borisRotationConfigCLM N_p t (phaseVel u)) + inrPhaseCLM N_p w from
    phaseState_ext (by simp) (by simp)]
  exact (norm_add_le _ _).trans (by rw [hiso, norm_inrPhaseCLM_apply])

/-- Linearized half-step Boris kick operator on `PhaseSpace3D N_p` for acceleration Jacobian `A`. -/
noncomputable def borisKickCLM {N_p : ℕ} (t : EuclideanSpace ℝ (Fin 3)) (Δt : ℝ)
    (A : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p) :
    PhaseSpace3D N_p →L[ℝ] PhaseSpace3D N_p :=
  (mkPhaseStateCLM N_p).comp ((phasePosCLM N_p).prod
    ((borisRotationConfigCLM N_p t).comp (phaseVelCLM N_p) + (Δt / 4) • (((borisRotationConfigCLM
      N_p t + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)).comp A).comp (phasePosCLM N_p))))
/-- Evaluation of `borisKickCLM` on a phase-space tangent vector. -/
@[simp, grind =] lemma borisKickCLM_apply {N_p : ℕ} (t : EuclideanSpace ℝ (Fin 3)) (Δt : ℝ)
    (A : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p) (h : PhaseSpace3D N_p) :
    borisKickCLM t Δt A h =
      mkPhaseState (phasePos h)
        (borisRotationConfigCLM N_p t (phaseVel h) +
          (Δt / 4) • ((borisRotationConfigCLM N_p t +
            ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) (A (phasePos h)))) := by
  simp [borisKickCLM]
private lemma opNorm_borisKickCLM_le {N_p : ℕ} (t : EuclideanSpace ℝ (Fin 3))
    {Δt K_a : ℝ} (hΔt : 0 ≤ Δt) (hK : 0 ≤ K_a)
    {A : ParticleConfig3D N_p →L[ℝ] ParticleConfig3D N_p} (hA : ‖A‖ ≤ K_a) :
    ‖borisKickCLM t Δt A‖ ≤ 1 + (K_a / 2) * Δt := by
  let R := borisRotationConfigCLM N_p t
  let R1 := R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have htail : ‖(Δt / 4) • (R1 (A (phasePos h)))‖ ≤ (K_a / 2) * Δt * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_left ((R1.le_opNorm _).trans (mul_le_mul
      (opNorm_borisRotationConfigCLM_add_id_le t) ((A.le_opNorm _).trans (mul_le_mul hA
        (norm_phasePos_le h) (norm_nonneg _) hK)) (norm_nonneg _) zero_le_two))
      (by linarith)).trans_eq (by ring)
  rw [borisKickCLM_apply]
  exact ((norm_mkPhaseState_rot_add_le t h _).trans (add_le_add le_rfl htail)).trans_eq (by ring)

section StabilityAndInvariance

variable {N_p : ℕ} (q_e m_e : ℝ) {E_self : ParticleConfig3D N_p → ParticleConfig3D N_p}
  {E_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (B_ext : EuclideanSpace ℝ (Fin 3))

private noncomputable def borisKickMap (Δt : ℝ) (u : PhaseSpace3D N_p) : PhaseSpace3D N_p :=
  mkPhaseState (phasePos u)
    (borisHalfVelStep q_e m_e E_self E_ext B_ext Δt (phasePos u) (phaseVel u))
private lemma borisStep_eq_comp (Δt : ℝ) :
    borisStep q_e m_e E_self E_ext B_ext Δt =
      borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt ∘
        (driftCLM N_p Δt ∘ borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt) := by
  ext u : 1; simp [borisStep_def, borisKickMap]
/-- Linear-operator representation of `borisHalfVelStep` in terms of `borisRotationConfigCLM`. -/
lemma borisHalfVelStep_eq_linear (Δt : ℝ) (x v : ParticleConfig3D N_p) :
    borisHalfVelStep q_e m_e E_self E_ext B_ext Δt x v =
      borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext) v +
        (Δt / 4) • ((borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext) +
          ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)) (elecAccel q_e m_e E_self E_ext x)) := by
  ext i d
  simp only [borisHalfVelStep_apply, PiLp.add_apply, PiLp.smul_apply, add_apply,
    ContinuousLinearMap.id_apply, borisRotationConfigCLM_apply, borisRotation_add_right,
    borisRotation_smul_right, smul_add, add_assoc]
private lemma elecAccel_eq_pi (x : ParticleConfig3D N_p) :
    elecAccel q_e m_e E_self E_ext x = (q_e / m_e) • (E_self x +
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm (fun i ↦ E_ext (x i))) := by
  ext i d; rfl
/-- `C^n` smoothness of `elecAccel` inherited from `E_self` and `E_ext`. -/
theorem contDiff_elecAccel {n : WithTop ℕ∞}
    (hself : ContDiff ℝ n E_self) (hext : ContDiff ℝ n E_ext) :
    ContDiff ℝ n (elecAccel q_e m_e E_self E_ext) := by
  rw [funext (elecAccel_eq_pi q_e m_e (E_self := E_self) (E_ext := E_ext))]
  exact (contDiff_const (c := q_e / m_e)).smul (hself.add ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp (contDiff_pi.mpr fun i ↦
      hext.comp (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i).contDiff)))
/-- Fréchet differentiability of `elecAccel` inherited from `E_self` and `E_ext`. -/
theorem differentiable_elecAccel (hself : Differentiable ℝ E_self)
    (hext : Differentiable ℝ E_ext) : Differentiable ℝ (elecAccel q_e m_e E_self E_ext) := by
  rw [funext (elecAccel_eq_pi q_e m_e (E_self := E_self) (E_ext := E_ext))]
  exact (hself.add ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3))).symm.differentiable.comp
      (differentiable_pi.mpr fun i ↦ hext.comp (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : Fin N_p ↦ EuclideanSpace ℝ (Fin 3)) i).differentiable))).const_smul
    (q_e / m_e)
/-- Global Lipschitz bound on `elecAccel` with constant `|q_e| / |m_e| * (K_self + K_ext)`. -/
theorem norm_elecAccel_sub_le {K_self K_ext : ℝ≥0}
    (hself : LipschitzWith K_self E_self) (hext : LipschitzWith K_ext E_ext)
    (x y : ParticleConfig3D N_p) :
    ‖elecAccel q_e m_e E_self E_ext x - elecAccel q_e m_e E_self E_ext y‖ ≤
      (|q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * ‖x - y‖ := by
  let diffExt : ParticleConfig3D N_p := toLp 2 fun i ↦ E_ext (x i) - E_ext (y i)
  have hext_le : ‖diffExt‖ ≤ (K_ext : ℝ) * ‖x - y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [diffExt, PiLp.toLp_apply, PiLp.sub_apply, mul_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (hext.norm_sub_le (x i) (y i)) 2)
  rw [show elecAccel q_e m_e E_self E_ext x - elecAccel q_e m_e E_self E_ext y =
      (q_e / m_e) • ((E_self x - E_self y) + diffExt) by ext i d; simp [diffExt]; ring,
    norm_smul, Real.norm_eq_abs, abs_div]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (hself.norm_sub_le x y) hext_le)) (by positivity)).trans_eq (by ring)
/-- Uniform Fréchet-derivative operator-norm bound on `elecAccel`. -/
theorem norm_fderiv_elecAccel_le {K_self K_ext : ℝ≥0}
    (hself : LipschitzWith K_self E_self) (hext : LipschitzWith K_ext E_ext)
    (x : ParticleConfig3D N_p) :
    ‖fderiv ℝ (elecAccel q_e m_e E_self E_ext) x‖ ≤
      |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ)) := by
  have hlip : LipschitzWith (|q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))).toNNReal
      (elecAccel q_e m_e E_self E_ext) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact norm_elecAccel_sub_le q_e m_e hself hext a b
  simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ)))]
    using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
private lemma borisKickMap_eq_linear (Δt : ℝ) :
    borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt = fun w ↦
      mkPhaseStateCLM N_p (phasePosCLM N_p w,
        borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext) (phaseVelCLM N_p w) +
        (Δt / 4) • ((borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext) +
          ContinuousLinearMap.id ℝ (ParticleConfig3D N_p))
            (elecAccel q_e m_e E_self E_ext (phasePosCLM N_p w)))) := by
  ext w : 1; simp only [borisKickMap, mkPhaseStateCLM_apply, phasePosCLM_apply, phaseVelCLM_apply]
  exact congrArg (mkPhaseState (phasePos w)) (borisHalfVelStep_eq_linear q_e m_e B_ext Δt _ _)
private lemma hasFDerivAt_borisKickMap (hself : Differentiable ℝ E_self)
    (hext : Differentiable ℝ E_ext) (Δt : ℝ) (u : PhaseSpace3D N_p) :
    HasFDerivAt (borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt)
      (borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt
        (fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u))) u := by
  let R := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext)
  let R1 := R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)
  have ha : HasFDerivAt (fun w : PhaseSpace3D N_p ↦
        elecAccel q_e m_e E_self E_ext (phasePosCLM N_p w))
      ((fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u)).comp (phasePosCLM N_p)) u := by
    have h1 := (differentiable_elecAccel q_e m_e hself hext (phasePosCLM N_p u)).hasFDerivAt.comp
      u (phasePosCLM N_p).hasFDerivAt
    rwa [phasePosCLM_apply] at h1
  rw [borisKickMap_eq_linear]
  exact ((mkPhaseStateCLM N_p).hasFDerivAt.comp u ((phasePosCLM N_p).hasFDerivAt.prodMk
    ((R.hasFDerivAt.comp u (phaseVelCLM N_p).hasFDerivAt).add
      ((R1.hasFDerivAt.comp u ha).const_smul (Δt / 4))))).congr_fderiv (by
    ext h : 1; simp [borisKickCLM_apply, R, R1])

/-- Smoothness (`C^∞`) of `borisStep` whenever `E_self` and `E_ext` are `C^∞`. -/
theorem contDiff_borisStep (hself : ContDiff ℝ ⊤ E_self) (hext : ContDiff ℝ ⊤ E_ext) (Δt : ℝ) :
    ContDiff ℝ ⊤ (borisStep q_e m_e E_self E_ext B_ext Δt) := by
  let R := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext)
  let R1 := R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)
  have hkick : ContDiff ℝ ⊤
      (borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt) := by
    rw [borisKickMap_eq_linear]
    exact (mkPhaseStateCLM N_p).contDiff.comp ((phasePosCLM N_p).contDiff.prodMk
      ((R.contDiff.comp (phaseVelCLM N_p).contDiff).add ((contDiff_const (c := Δt / 4)).smul
        (R1.contDiff.comp ((contDiff_elecAccel q_e m_e hself hext).comp
          (phasePosCLM N_p).contDiff)))))
  rw [borisStep_eq_comp]; exact hkick.comp ((driftCLM N_p Δt).contDiff.comp hkick)
/-- Smoothness (`C^∞`) of `velocityVerletStep` whenever `E_self` and `E_ext` are `C^∞`. -/
theorem contDiff_velocityVerletStep (hself : ContDiff ℝ ⊤ E_self) (hext : ContDiff ℝ ⊤ E_ext)
    (Δt : ℝ) : ContDiff ℝ ⊤ (velocityVerletStep q_e m_e E_self E_ext Δt) := by
  rw [velocityVerletStep_eq_borisStep]; exact contDiff_borisStep q_e m_e 0 hself hext Δt

/-- Fréchet differentiability of `borisStep` when `E_self` and `E_ext` are differentiable. -/
theorem differentiable_borisStep (hself : Differentiable ℝ E_self) (hext : Differentiable ℝ E_ext)
    (Δt : ℝ) : Differentiable ℝ (borisStep q_e m_e E_self E_ext B_ext Δt) := by
  have hkick : Differentiable ℝ
      (borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt) :=
    fun u ↦ (hasFDerivAt_borisKickMap q_e m_e B_ext hself hext Δt u).differentiableAt
  rw [borisStep_eq_comp]; exact hkick.comp ((driftCLM N_p Δt).differentiable.comp hkick)
/-- Fréchet differentiability of `velocityVerletStep`. -/
theorem differentiable_velocityVerletStep (hself : Differentiable ℝ E_self)
    (hext : Differentiable ℝ E_ext) (Δt : ℝ) :
    Differentiable ℝ (velocityVerletStep q_e m_e E_self E_ext Δt) := by
  rw [velocityVerletStep_eq_borisStep]; exact differentiable_borisStep q_e m_e 0 hself hext Δt

/-- Exact kick-drift-kick chain-rule formula for the Fréchet derivative of `borisStep`. -/
theorem fderiv_borisStep_eq (hself : Differentiable ℝ E_self)
    (hext : Differentiable ℝ E_ext) (Δt : ℝ) (u : PhaseSpace3D N_p) :
    fderiv ℝ (borisStep q_e m_e E_self E_ext B_ext Δt) u =
      (borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt
        (fderiv ℝ (elecAccel q_e m_e E_self E_ext)
          (phasePos u + Δt • borisHalfVelStep q_e m_e E_self E_ext B_ext Δt
            (phasePos u) (phaseVel u)))).comp
        ((driftCLM N_p Δt).comp (borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt
          (fderiv ℝ (elecAccel q_e m_e E_self E_ext) (phasePos u)))) := by
  have h2 := (driftCLM N_p Δt).hasFDerivAt.comp u
    (hasFDerivAt_borisKickMap q_e m_e B_ext hself hext Δt u)
  have h3 := (hasFDerivAt_borisKickMap q_e m_e B_ext hself hext Δt
    (driftCLM N_p Δt (borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt u))).comp
    u h2
  rw [borisStep_eq_comp]
  simpa only [driftCLM_apply, borisKickMap, phasePos_mkPhaseState, phaseVel_mkPhaseState] using
    h3.fderiv

/-- Exponential operator-norm derivative bound `‖D(borisStep Δt)(u)‖ ≤ exp((1 + K_a) Δt)`
independent of `B_ext`, where `K_a = |q_e| / |m_e| * (K_self + K_ext)`. -/
theorem norm_fderiv_borisStep_le {K_self K_ext : ℝ≥0} (hd_self : Differentiable ℝ E_self)
    (hself : LipschitzWith K_self E_self) (hd_ext : Differentiable ℝ E_ext)
    (hext : LipschitzWith K_ext E_ext) {Δt : ℝ} (hΔt : 0 ≤ Δt) (u : PhaseSpace3D N_p) :
    ‖fderiv ℝ (borisStep q_e m_e E_self E_ext B_ext Δt) u‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * Δt) := by
  set K_a := |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))
  rw [fderiv_borisStep_eq q_e m_e B_ext hd_self hd_ext Δt u]
  have hK : ∀ x, ‖borisKickCLM ((q_e * Δt / (4 * m_e)) • B_ext) Δt
      (fderiv ℝ (elecAccel q_e m_e E_self E_ext) x)‖ ≤ Real.exp (K_a / 2 * Δt) := fun x ↦
    (opNorm_borisKickCLM_le _ hΔt (by positivity)
      (norm_fderiv_elecAccel_le q_e m_e hself hext x)).trans
      (by linarith [Real.add_one_le_exp (K_a / 2 * Δt)])
  have hD : ‖driftCLM N_p Δt‖ ≤ Real.exp Δt :=
    (opNorm_driftCLM_le hΔt).trans (by linarith [Real.add_one_le_exp Δt])
  refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
    ((mul_le_mul (hK _) (mul_le_mul hD (hK _) (norm_nonneg _) (Real.exp_nonneg _))
      (by positivity) (Real.exp_nonneg _)).trans_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
/-- Exponential operator-norm derivative bound for `velocityVerletStep`. -/
theorem norm_fderiv_velocityVerletStep_le {K_self K_ext : ℝ≥0} (hd_self : Differentiable ℝ E_self)
    (hself : LipschitzWith K_self E_self) (hd_ext : Differentiable ℝ E_ext)
    (hext : LipschitzWith K_ext E_ext) {Δt : ℝ} (hΔt : 0 ≤ Δt) (u : PhaseSpace3D N_p) :
    ‖fderiv ℝ (velocityVerletStep q_e m_e E_self E_ext Δt) u‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * Δt) := by
  rw [velocityVerletStep_eq_borisStep]
  exact norm_fderiv_borisStep_le q_e m_e 0 hd_self hself hd_ext hext hΔt u

private lemma norm_borisKickMap_sub_le {K_self K_ext : ℝ≥0} (hself : LipschitzWith K_self E_self)
    (hext : LipschitzWith K_ext E_ext) {Δt : ℝ} (hΔt : 0 ≤ Δt) (u w : PhaseSpace3D N_p) :
    ‖borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt u -
        borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt w‖ ≤
      Real.exp (|q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ)) / 2 * Δt) * ‖u - w‖ := by
  set K_a := |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))
  let R := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext)
  let R1 := R + ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)
  have hsplit : borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt u -
      borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt w =
      mkPhaseState (phasePos (u - w)) (R (phaseVel (u - w)) + (Δt / 4) •
        (R1 (elecAccel q_e m_e E_self E_ext (phasePos u) -
          elecAccel q_e m_e E_self E_ext (phasePos w)))) := by
    refine phaseState_ext (by simp [borisKickMap]) ?_
    simp only [borisKickMap, phaseVel_sub, phaseVel_mkPhaseState, borisHalfVelStep_eq_linear,
      map_sub, smul_sub]; dsimp only [R, R1]; abel
  have htail : ‖(Δt / 4) • (R1 (elecAccel q_e m_e E_self E_ext (phasePos u) -
      elecAccel q_e m_e E_self E_ext (phasePos w)))‖ ≤ K_a / 2 * Δt * ‖u - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have ha := (norm_elecAccel_sub_le q_e m_e hself hext (phasePos u) (phasePos w)).trans
      (mul_le_mul_of_nonneg_left (norm_phasePos_sub_le u w) (by positivity))
    exact (mul_le_mul_of_nonneg_left ((R1.le_opNorm _).trans (mul_le_mul
      (opNorm_borisRotationConfigCLM_add_id_le _) ha (norm_nonneg _) zero_le_two))
      (by linarith)).trans_eq (by ring)
  rw [hsplit]
  exact ((norm_mkPhaseState_rot_add_le _ (u - w) _).trans (add_le_add le_rfl htail)).trans (by
    nlinarith [Real.add_one_le_exp (K_a / 2 * Δt), norm_nonneg (u - w)])

/-- Global Lipschitz bound `‖borisStep Δt u - borisStep Δt w‖ ≤ exp((1 + K_a) Δt) ‖u - w‖`
independent of `B_ext`. -/
theorem norm_borisStep_sub_le {K_self K_ext : ℝ≥0} (hself : LipschitzWith K_self E_self)
    (hext : LipschitzWith K_ext E_ext) {Δt : ℝ} (hΔt : 0 ≤ Δt) (u w : PhaseSpace3D N_p) :
    ‖borisStep q_e m_e E_self E_ext B_ext Δt u - borisStep q_e m_e E_self E_ext B_ext Δt w‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * Δt) * ‖u - w‖ := by
  rw [borisStep_eq_comp]; simp only [Function.comp_apply]
  refine ((norm_borisKickMap_sub_le q_e m_e B_ext hself hext hΔt _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_driftCLM_sub_le hΔt _ _).trans
      (mul_le_mul_of_nonneg_left (norm_borisKickMap_sub_le q_e m_e B_ext hself hext hΔt u w)
        (Real.exp_nonneg _))) (Real.exp_nonneg _))).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
/-- Global Lipschitz bound over `n_g` iterated Boris substeps with constant
`exp((1 + K_a) * (n_g * Δt))`, independent of `Δt` (at fixed `ΔT = n_g * Δt`) and `B_ext`. -/
theorem norm_borisStep_iterate_sub_le {K_self K_ext : ℝ≥0} (hself : LipschitzWith K_self E_self)
    (hext : LipschitzWith K_ext E_ext) {Δt : ℝ} (hΔt : 0 ≤ Δt) (n_g : ℕ)
    (u w : PhaseSpace3D N_p) :
    ‖(borisStep q_e m_e E_self E_ext B_ext Δt)^[n_g] u -
        (borisStep q_e m_e E_self E_ext B_ext Δt)^[n_g] w‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * ((n_g : ℝ) * Δt)) *
        ‖u - w‖ := by
  induction n_g with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((norm_borisStep_sub_le q_e m_e B_ext hself hext hΔt _ _).trans
      (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))).trans_eq (by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring)
/-- Global Lipschitz bound for `velocityVerletStep`. -/
theorem norm_velocityVerletStep_sub_le {K_self K_ext : ℝ≥0} (hself : LipschitzWith K_self E_self)
    (hext : LipschitzWith K_ext E_ext) {Δt : ℝ} (hΔt : 0 ≤ Δt) (u w : PhaseSpace3D N_p) :
    ‖velocityVerletStep q_e m_e E_self E_ext Δt u -
        velocityVerletStep q_e m_e E_self E_ext Δt w‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * Δt) * ‖u - w‖ := by
  rw [velocityVerletStep_eq_borisStep]; exact norm_borisStep_sub_le q_e m_e 0 hself hext hΔt u w
/-- Global Lipschitz bound over `n_g` iterated velocity Verlet substeps. -/
theorem norm_velocityVerletStep_iterate_sub_le {K_self K_ext : ℝ≥0}
    (hself : LipschitzWith K_self E_self) (hext : LipschitzWith K_ext E_ext)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (n_g : ℕ) (u w : PhaseSpace3D N_p) :
    ‖(velocityVerletStep q_e m_e E_self E_ext Δt)^[n_g] u -
        (velocityVerletStep q_e m_e E_self E_ext Δt)^[n_g] w‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * ((n_g : ℝ) * Δt)) *
        ‖u - w‖ := by
  rw [velocityVerletStep_eq_borisStep]
  exact norm_borisStep_iterate_sub_le q_e m_e 0 hself hext hΔt n_g u w

/-- One-step bounded-ball growth bound for `borisStep`: for `0 ≤ Δt`,
`‖borisStep Δt u‖ ≤ exp((1 + K_a) Δt) (‖u‖ + Δt ‖elecAccel 0‖)`. -/
theorem norm_borisStep_le {K_self K_ext : ℝ≥0} (hself : LipschitzWith K_self E_self)
    (hext : LipschitzWith K_ext E_ext) {Δt : ℝ} (hΔt : 0 ≤ Δt) (u : PhaseSpace3D N_p) :
    ‖borisStep q_e m_e E_self E_ext B_ext Δt u‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * Δt) *
        (‖u‖ + Δt * ‖elecAccel q_e m_e E_self E_ext 0‖) := by
  set K_a := |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))
  let Kmap := borisKickMap q_e m_e (E_self := E_self) (E_ext := E_ext) B_ext Δt
  let R1 := borisRotationConfigCLM N_p ((q_e * Δt / (4 * m_e)) • B_ext) +
    ContinuousLinearMap.id ℝ (ParticleConfig3D N_p)
  have hK0 : ‖Kmap 0‖ ≤ (Δt / 2) * ‖elecAccel q_e m_e E_self E_ext 0‖ := by
    rw [show Kmap 0 = inrPhaseCLM N_p ((Δt / 4) • (R1 (elecAccel q_e m_e E_self E_ext 0))) from
      phaseState_ext (by simp [Kmap, borisKickMap])
        (by simp [Kmap, borisKickMap, borisHalfVelStep_eq_linear, R1]),
      norm_inrPhaseCLM_apply, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_left ((R1.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (opNorm_borisRotationConfigCLM_add_id_le _) (norm_nonneg _))) (by linarith)).trans_eq
      (by ring)
  have hK : ∀ w, ‖Kmap w‖ ≤ Real.exp (K_a / 2 * Δt) * ‖w‖ +
      (Δt / 2) * ‖elecAccel q_e m_e E_self E_ext 0‖ := fun w ↦ by
    rw [show Kmap w = (Kmap w - Kmap 0) + Kmap 0 by abel]
    exact (norm_add_le _ _).trans (add_le_add
      (by simpa using norm_borisKickMap_sub_le q_e m_e B_ext hself hext hΔt w 0) hK0)
  rw [borisStep_eq_comp]; simp only [Function.comp_apply]
  have h1 : 1 ≤ Real.exp ((1 + K_a) * Δt) := Real.one_le_exp (by positivity)
  have h2 : Real.exp (K_a / 2 * Δt) * Real.exp Δt ≤ Real.exp ((1 + K_a) * Δt) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ K_a by positivity])
  have h3 : Real.exp (K_a / 2 * Δt) * (Real.exp Δt * Real.exp (K_a / 2 * Δt)) =
      Real.exp ((1 + K_a) * Δt) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hstep := (hK (driftCLM N_p Δt (Kmap u))).trans (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_driftCLM_le_exp hΔt (Kmap u)).trans (mul_le_mul_of_nonneg_left (hK u)
      (Real.exp_nonneg _))) (Real.exp_nonneg _)) le_rfl)
  dsimp only [Kmap] at hstep
  have ha0 : 0 ≤ (Δt / 2) * ‖elecAccel q_e m_e E_self E_ext 0‖ := by positivity
  nlinarith [norm_nonneg u]
/-- Multi-step bounded-ball forward invariance for iterated Boris steps. -/
theorem norm_borisStep_iterate_le {K_self K_ext : ℝ≥0} (hself : LipschitzWith K_self E_self)
    (hext : LipschitzWith K_ext E_ext) {Δt : ℝ} (hΔt : 0 ≤ Δt) (m : ℕ) (u : PhaseSpace3D N_p) :
    ‖(borisStep q_e m_e E_self E_ext B_ext Δt)^[m] u‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * ((m : ℝ) * Δt)) *
        (‖u‖ + ((m : ℝ) * Δt) * ‖elecAccel q_e m_e E_self E_ext 0‖) := by
  set Λ := 1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hterm : Δt * ‖elecAccel q_e m_e E_self E_ext 0‖ ≤
        Real.exp (Λ * ((m : ℝ) * Δt)) * (Δt * ‖elecAccel q_e m_e E_self E_ext 0‖) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.one_le_exp (by positivity : 0 ≤ Λ * ((m : ℝ) * Δt))) (by positivity)
    exact ((norm_borisStep_le q_e m_e B_ext hself hext hΔt _).trans
      (mul_le_mul_of_nonneg_left (add_le_add ih hterm) (Real.exp_nonneg _))).trans_eq (by
        rw [← mul_add, ← mul_assoc, ← Real.exp_add]; congr 1
        · congr 1; push_cast; ring
        · push_cast; ring)
/-- Multi-step bounded-ball forward invariance for iterated velocity Verlet steps. -/
theorem norm_velocityVerletStep_iterate_le {K_self K_ext : ℝ≥0}
    (hself : LipschitzWith K_self E_self) (hext : LipschitzWith K_ext E_ext)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (m : ℕ) (u : PhaseSpace3D N_p) :
    ‖(velocityVerletStep q_e m_e E_self E_ext Δt)^[m] u‖ ≤
      Real.exp ((1 + |q_e| / |m_e| * ((K_self : ℝ) + (K_ext : ℝ))) * ((m : ℝ) * Δt)) *
        (‖u‖ + ((m : ℝ) * Δt) * ‖elecAccel q_e m_e E_self E_ext 0‖) := by
  rw [velocityVerletStep_eq_borisStep]
  exact norm_borisStep_iterate_le q_e m_e 0 hself hext hΔt m u

end StabilityAndInvariance

/-- Bounded-ball forward invariance bound for `TauCeti.flowOfLipschitz`: for any globally
`K`-Lipschitz vector field `v` and `0 ≤ t`, `‖φ_t(u)‖ ≤ exp(K t) (‖u‖ + t ‖v 0‖)`. -/
theorem norm_flowOfLipschitz_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {t : ℝ} (ht : 0 ≤ t) (u : E) :
    ‖TauCeti.flowOfLipschitz v hv t u‖ ≤ Real.exp ((K : ℝ) * t) * (‖u‖ + t * ‖v 0‖) := by
  let γ : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz v hv s u
  have hderiv : ∀ s : ℝ, HasDerivAt γ (v (γ s)) s := TauCeti.hasDerivAt_flowOfLipschitz hv u
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖u‖) (K := (K : ℝ)) (ε := ‖v 0‖)
    (Differentiable.continuous fun s ↦ (hderiv s).differentiableAt).continuousOn
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) (by simp [γ])
    (fun s _ ↦ by
      rw [show v (γ s) = (v (γ s) - v 0) + v 0 by abel]
      exact (norm_add_le _ _).trans (add_le_add (by simpa using hv.norm_sub_le (γ s) 0) le_rfl))
    t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgron; refine hgron.trans ?_
  by_cases hK0 : (K : ℝ) = 0
  · rw [hK0, congrFun (gronwallBound_K0 ‖u‖ ‖v 0‖) t, zero_mul, Real.exp_zero, one_mul]
    ring_nf; rfl
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.2 (Ne.symm hK0)
    rw [congrFun (gronwallBound_of_K_ne_0 hK0) t]
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((K : ℝ) * t)))
      (Real.exp_nonneg ((K : ℝ) * t))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    have hdiv : (Real.exp ((K : ℝ) * t) - 1) / (K : ℝ) ≤ t * Real.exp ((K : ℝ) * t) :=
      (div_le_iff₀ hKpos).mpr (by linarith)
    have h2 : ‖v 0‖ / (K : ℝ) * (Real.exp ((K : ℝ) * t) - 1) ≤
        Real.exp ((K : ℝ) * t) * (t * ‖v 0‖) :=
      (show _ = (Real.exp ((K : ℝ) * t) - 1) / (K : ℝ) * ‖v 0‖ by ring).trans_le
        ((mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)).trans_eq (by ring))
    linarith

end ParticleInFourier

end Papers.arxiv_2407_00485

end
