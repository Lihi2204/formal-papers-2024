module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jushan Chen, "A Brief Tutorial on Consensus
   ADMM for Distributed Optimization with Applications in Robotics", arXiv:2410.03753,
   https://arxiv.org/abs/2410.03753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2410_03753.AugmentedLagrangian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Module

/-!
# 12-DOF Drone Dynamics, RK4 Discretization, and Distributed MPC via Consensus ADMM

Formalization under standard Lean axioms of Section IV of Jushan Chen, *A Brief Tutorial on
Consensus ADMM for Distributed Optimization with Applications in Robotics* (`arXiv:2410.03753v1`),
covering:

1. **12-DOF drone state and 4D input spaces**: Euclidean carriers `Vec3`, `DroneState`, and
   `DroneInput`, coordinate packing `packDroneState` and `packDroneInput`, projections
   `dronePos`, `droneVel`, `droneOrient`, `droneAngVel`, `droneThrust`, and `droneTorque`,
   linearity, continuity, and Euclidean norm-square preservation.
2. **Continuous drone dynamics and RK4 discretization**: trajectory ODE predicate
   `IsContinuousDroneTrajectory`, RK4 transition operator `droneRK4Step` built on `rk4Step`,
   zero-step, equilibrium, continuity, and Lipschitz stability properties, and exact RK4
   integration on the 12-DOF double-integrator benchmark `droneDoubleIntegrator`.
3. **Weighted quadratic MPC tracking cost**: matrix-weighted quadratic semi-norm
   `weightedNormSq` with positive-(semi)definite positivity, convexity, and continuity, plus
   finite-horizon tracking cost `mpcTrackingCost`.
4. **Stacked multi-agent trajectories and local MPC feasible sets**: stacked Euclidean carrier
   `MPCStackedVec N H`, coordinate packing `packMPCStacked` and extractions
   `extractMPCState`/`extractMPCInput`, norm-square decomposition `norm_packMPCStacked_sq`,
   local feasible set `mpcLocalFeasibleSet`, causal rollout bridge
   `extractMPCState_eq_stateRollout_iff` via `Dynamics.stateRollout`, and geometric
   nonconvexity of the collision-avoidance keep-out region (`not_convex_collisionKeepOut`).
5. **Consensus ADMM-MPC embedding and three-drone witness**: local MPC objective
   `dmpcLocalCost`, specialization of `IsConsensusPrimalUpdate` and `consensusDualUpdate`,
   global connected-graph equivalence `dmpc_consensus_iff_coupledMultiDroneFeasible`,
   compactness `isCompact_mpcLocalFeasibleSet`, primal update attainment
   `exists_isConsensusPrimalUpdate_dmpc`, and the concrete non-vacuity witness
   `threeDrone_dmpc_intended_domain_witness` on `pathGraph3`.

## Main declarations

- `Papers.arxiv_2410_03753.Vec3`, `Papers.arxiv_2410_03753.DroneState`,
  `Papers.arxiv_2410_03753.DroneInput`, `Papers.arxiv_2410_03753.packDroneState`,
  `Papers.arxiv_2410_03753.dronePos`, `Papers.arxiv_2410_03753.droneVel`,
  `Papers.arxiv_2410_03753.droneOrient`, `Papers.arxiv_2410_03753.droneAngVel`,
  `Papers.arxiv_2410_03753.norm_packDroneState_sq`,
  `Papers.arxiv_2410_03753.packDroneInput`, `Papers.arxiv_2410_03753.droneThrust`,
  `Papers.arxiv_2410_03753.droneTorque`, `Papers.arxiv_2410_03753.norm_packDroneInput_sq`.
- `Papers.arxiv_2410_03753.IsContinuousDroneTrajectory`,
  `Papers.arxiv_2410_03753.droneRK4Step`, `Papers.arxiv_2410_03753.droneRK4Step_zero`,
  `Papers.arxiv_2410_03753.droneRK4Step_of_eq_zero`,
  `Papers.arxiv_2410_03753.norm_droneRK4Step_sub_le`,
  `Papers.arxiv_2410_03753.droneDoubleIntegrator`,
  `Papers.arxiv_2410_03753.dronePos_droneRK4Step_droneDoubleIntegrator`,
  `Papers.arxiv_2410_03753.droneVel_droneRK4Step_droneDoubleIntegrator`.
- `Papers.arxiv_2410_03753.weightedNormSq`,
  `Papers.arxiv_2410_03753.weightedNormSq_nonneg_of_posSemidef`,
  `Papers.arxiv_2410_03753.weightedNormSq_pos_of_posDef`,
  `Papers.arxiv_2410_03753.weightedNormSq_eq_zero_iff_of_posDef`,
  `Papers.arxiv_2410_03753.convexOn_weightedNormSq_of_posSemidef`,
  `Papers.arxiv_2410_03753.mpcTrackingCost`,
  `Papers.arxiv_2410_03753.mpcTrackingCost_nonneg`,
  `Papers.arxiv_2410_03753.mpcTrackingCost_eq_zero_iff`.
- `Papers.arxiv_2410_03753.mpcStateCombinedDim`,
  `Papers.arxiv_2410_03753.mpcInputCombinedDim`,
  `Papers.arxiv_2410_03753.mpcStackedDim`,
  `Papers.arxiv_2410_03753.MPCStackedVec`,
  `Papers.arxiv_2410_03753.packMPCStacked`,
  `Papers.arxiv_2410_03753.extractMPCState`,
  `Papers.arxiv_2410_03753.extractMPCInput`,
  `Papers.arxiv_2410_03753.norm_packMPCStacked_sq`,
  `Papers.arxiv_2410_03753.mpcLocalFeasibleSet`,
  `Papers.arxiv_2410_03753.extractMPCState_eq_stateRollout_iff`,
  `Papers.arxiv_2410_03753.not_convex_collisionKeepOut`.
- `Papers.arxiv_2410_03753.dmpcLocalCost`,
  `Papers.arxiv_2410_03753.isConsensusPrimalUpdate_dmpc_zero_iff`,
  `Papers.arxiv_2410_03753.dmpc_consensus_iff_coupledMultiDroneFeasible`,
  `Papers.arxiv_2410_03753.isCompact_mpcLocalFeasibleSet`,
  `Papers.arxiv_2410_03753.exists_isConsensusPrimalUpdate_dmpc`,
  `Papers.arxiv_2410_03753.threeDrone_dmpc_intended_domain_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.03753v1`):

- Section IV-A and IV-B (`\label{sec:admm_Application}`, line 155):
  `Vec3`, `DroneState`, `DroneInput`, `packDroneState`, `packDroneInput`,
  `IsContinuousDroneTrajectory`, `droneRK4Step`, and `droneDoubleIntegrator`.
- Section IV-C (`\label{sec:mpc_constrained}`, line 160):
  `weightedNormSq`, `mpcTrackingCost`, `mpcStateCombinedDim`, `mpcInputCombinedDim`,
  `mpcStackedDim`, `MPCStackedVec`, `packMPCStacked`, `extractMPCState`, `extractMPCInput`,
  `mpcLocalFeasibleSet`, `extractMPCState_eq_stateRollout_iff`, and
  `not_convex_collisionKeepOut`.
- Section IV-D (line 182, primal and dual updates):
  `dmpcLocalCost`, `isConsensusPrimalUpdate_dmpc_zero_iff`,
  `consensusDualUpdate_dmpc_of_mem_consensusFeasibleSet`,
  `dmpc_consensus_iff_coupledMultiDroneFeasible`, `isCompact_mpcLocalFeasibleSet`,
  `exists_isConsensusPrimalUpdate_dmpc`, and `threeDrone_dmpc_intended_domain_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_03753

open scoped InnerProductSpace Matrix

/-! ### 1. 12-DOF Drone State and 4D Input Spaces -/

section DroneSpaces

/-- Three-dimensional Euclidean space `\mathbb{R}^3` for drone positions, velocities,
orientations, and angular velocities. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Twelve-dimensional Euclidean state space `[p; v; \theta; \omega] \in \mathbb{R}^{12}` for
a 12-DOF drone. -/
abbrev DroneState : Type := EuclideanSpace ℝ (Fin 12)

/-- Four-dimensional Euclidean control input space `[F; \tau] \in \mathbb{R}^4` consisting of
scalar thrust and three-axis torque. -/
abbrev DroneInput : Type := EuclideanSpace ℝ (Fin 4)

/-- Pack 3D position, velocity, orientation, and angular velocity blocks into a 12-DOF
`DroneState`. -/
def packDroneState (p v θ ω : Vec3) : DroneState :=
  WithLp.toLp 2 fun idx : Fin 12 ↦
    let q := (finProdFinEquiv (m := 4) (n := 3)).symm idx
    match q.1 with
    | ⟨0, _⟩ => p q.2
    | ⟨1, _⟩ => v q.2
    | ⟨2, _⟩ => θ q.2
    | ⟨3, _⟩ => ω q.2

lemma packDroneState_def (p v θ ω : Vec3) :
    packDroneState p v θ ω = WithLp.toLp 2 fun idx : Fin 12 ↦
      let q := (finProdFinEquiv (m := 4) (n := 3)).symm idx
      match q.1 with
      | ⟨0, _⟩ => p q.2
      | ⟨1, _⟩ => v q.2
      | ⟨2, _⟩ => θ q.2
      | ⟨3, _⟩ => ω q.2 := rfl

/-- Extract the 3D position block (coordinates `0..2`) from a 12-DOF `DroneState`. -/
def dronePos (x : DroneState) : Vec3 :=
  WithLp.toLp 2 fun k : Fin 3 ↦ x (finProdFinEquiv (m := 4) (n := 3) (0, k))

lemma dronePos_def (x : DroneState) :
    dronePos x = WithLp.toLp 2 fun k : Fin 3 ↦
      x (finProdFinEquiv (m := 4) (n := 3) (0, k)) := rfl

/-- Extract the 3D velocity block (coordinates `3..5`) from a 12-DOF `DroneState`. -/
def droneVel (x : DroneState) : Vec3 :=
  WithLp.toLp 2 fun k : Fin 3 ↦ x (finProdFinEquiv (m := 4) (n := 3) (1, k))

lemma droneVel_def (x : DroneState) :
    droneVel x = WithLp.toLp 2 fun k : Fin 3 ↦
      x (finProdFinEquiv (m := 4) (n := 3) (1, k)) := rfl

/-- Extract the 3D orientation block (coordinates `6..8`) from a 12-DOF `DroneState`. -/
def droneOrient (x : DroneState) : Vec3 :=
  WithLp.toLp 2 fun k : Fin 3 ↦ x (finProdFinEquiv (m := 4) (n := 3) (2, k))

lemma droneOrient_def (x : DroneState) :
    droneOrient x = WithLp.toLp 2 fun k : Fin 3 ↦
      x (finProdFinEquiv (m := 4) (n := 3) (2, k)) := rfl

/-- Extract the 3D angular velocity block (coordinates `9..11`) from a 12-DOF `DroneState`. -/
def droneAngVel (x : DroneState) : Vec3 :=
  WithLp.toLp 2 fun k : Fin 3 ↦ x (finProdFinEquiv (m := 4) (n := 3) (3, k))

lemma droneAngVel_def (x : DroneState) :
    droneAngVel x = WithLp.toLp 2 fun k : Fin 3 ↦
      x (finProdFinEquiv (m := 4) (n := 3) (3, k)) := rfl

/-- Position projection of a packed drone state recovers `p`. -/
@[simp, grind =]
lemma dronePos_packDroneState (p v θ ω : Vec3) :
    dronePos (packDroneState p v θ ω) = p := by
  ext k
  simp [dronePos, packDroneState]

/-- Velocity projection of a packed drone state recovers `v`. -/
@[simp, grind =]
lemma droneVel_packDroneState (p v θ ω : Vec3) :
    droneVel (packDroneState p v θ ω) = v := by
  ext k
  simp [droneVel, packDroneState]

/-- Orientation projection of a packed drone state recovers `θ`. -/
@[simp, grind =]
lemma droneOrient_packDroneState (p v θ ω : Vec3) :
    droneOrient (packDroneState p v θ ω) = θ := by
  ext k
  simp [droneOrient, packDroneState]

/-- Angular velocity projection of a packed drone state recovers `ω`. -/
@[simp, grind =]
lemma droneAngVel_packDroneState (p v θ ω : Vec3) :
    droneAngVel (packDroneState p v θ ω) = ω := by
  ext k
  simp [droneAngVel, packDroneState]

/-- Packing the four projections of `x : DroneState` reconstructs `x`. -/
@[simp, grind =]
lemma packDroneState_proj (x : DroneState) :
    packDroneState (dronePos x) (droneVel x) (droneOrient x) (droneAngVel x) = x := by
  ext idx
  rw [← (finProdFinEquiv (m := 4) (n := 3)).apply_symm_apply idx]
  rcases (finProdFinEquiv (m := 4) (n := 3)).symm idx with ⟨i, k⟩
  fin_cases i <;>
    simp [packDroneState, dronePos, droneVel, droneOrient, droneAngVel]

lemma packDroneState_add (p₁ v₁ θ₁ ω₁ p₂ v₂ θ₂ ω₂ : Vec3) :
    packDroneState (p₁ + p₂) (v₁ + v₂) (θ₁ + θ₂) (ω₁ + ω₂) =
      packDroneState p₁ v₁ θ₁ ω₁ + packDroneState p₂ v₂ θ₂ ω₂ := by
  ext idx
  rcases hq : (finProdFinEquiv (m := 4) (n := 3)).symm idx with ⟨i, k⟩
  fin_cases i <;> simp [packDroneState, hq]

lemma packDroneState_smul (c : ℝ) (p v θ ω : Vec3) :
    packDroneState (c • p) (c • v) (c • θ) (c • ω) = c • packDroneState p v θ ω := by
  ext idx
  rcases hq : (finProdFinEquiv (m := 4) (n := 3)).symm idx with ⟨i, k⟩
  fin_cases i <;> simp [packDroneState, hq]

@[simp] lemma dronePos_zero : dronePos 0 = 0 := by ext k; simp [dronePos]
@[simp] lemma droneVel_zero : droneVel 0 = 0 := by ext k; simp [droneVel]
@[simp] lemma droneOrient_zero : droneOrient 0 = 0 := by ext k; simp [droneOrient]
@[simp] lemma droneAngVel_zero : droneAngVel 0 = 0 := by ext k; simp [droneAngVel]

@[simp]
lemma packDroneState_zero : packDroneState 0 0 0 0 = 0 := by
  have h := packDroneState_proj 0
  rwa [dronePos_zero, droneVel_zero, droneOrient_zero, droneAngVel_zero] at h

lemma dronePos_add (x y : DroneState) : dronePos (x + y) = dronePos x + dronePos y := by
  ext k; simp [dronePos]

lemma droneVel_add (x y : DroneState) : droneVel (x + y) = droneVel x + droneVel y := by
  ext k; simp [droneVel]

lemma droneOrient_add (x y : DroneState) :
    droneOrient (x + y) = droneOrient x + droneOrient y := by
  ext k; simp [droneOrient]

lemma droneAngVel_add (x y : DroneState) :
    droneAngVel (x + y) = droneAngVel x + droneAngVel y := by
  ext k; simp [droneAngVel]

lemma dronePos_sub (x y : DroneState) : dronePos (x - y) = dronePos x - dronePos y := by
  ext k; simp [dronePos]

lemma droneVel_sub (x y : DroneState) : droneVel (x - y) = droneVel x - droneVel y := by
  ext k; simp [droneVel]

lemma dronePos_smul (c : ℝ) (x : DroneState) : dronePos (c • x) = c • dronePos x := by
  ext k; simp [dronePos]

lemma droneVel_smul (c : ℝ) (x : DroneState) : droneVel (c • x) = c • droneVel x := by
  ext k; simp [droneVel]

lemma droneOrient_smul (c : ℝ) (x : DroneState) :
    droneOrient (c • x) = c • droneOrient x := by
  ext k; simp [droneOrient]

lemma droneAngVel_smul (c : ℝ) (x : DroneState) :
    droneAngVel (c • x) = c • droneAngVel x := by
  ext k; simp [droneAngVel]

/-- Continuity of `dronePos` composed with a continuous map. -/
@[fun_prop]
theorem continuous_dronePos {α : Type*} [TopologicalSpace α] {f : α → DroneState}
    (hf : Continuous f) : Continuous (fun a ↦ dronePos (f a)) := by
  unfold dronePos
  fun_prop

/-- Continuity of `droneVel` composed with a continuous map. -/
@[fun_prop]
theorem continuous_droneVel {α : Type*} [TopologicalSpace α] {f : α → DroneState}
    (hf : Continuous f) : Continuous (fun a ↦ droneVel (f a)) := by
  unfold droneVel
  fun_prop

/-- Continuity of `droneOrient` composed with a continuous map. -/
@[fun_prop]
theorem continuous_droneOrient {α : Type*} [TopologicalSpace α] {f : α → DroneState}
    (hf : Continuous f) : Continuous (fun a ↦ droneOrient (f a)) := by
  unfold droneOrient
  fun_prop

/-- Continuity of `droneAngVel` composed with a continuous map. -/
@[fun_prop]
theorem continuous_droneAngVel {α : Type*} [TopologicalSpace α] {f : α → DroneState}
    (hf : Continuous f) : Continuous (fun a ↦ droneAngVel (f a)) := by
  unfold droneAngVel
  fun_prop

/-- Continuity of `packDroneState` composed with continuous block maps. -/
@[fun_prop]
theorem continuous_packDroneState {α : Type*} [TopologicalSpace α]
    {fp fv fθ fω : α → Vec3} (hp : Continuous fp) (hv : Continuous fv)
    (hθ : Continuous fθ) (hω : Continuous fω) :
    Continuous (fun a ↦ packDroneState (fp a) (fv a) (fθ a) (fω a)) := by
  refine continuous_induced_rng.2 (continuous_pi fun idx ↦ ?_)
  change Continuous fun a ↦
    match ((finProdFinEquiv (m := 4) (n := 3)).symm idx).1 with
    | ⟨0, _⟩ => fp a ((finProdFinEquiv (m := 4) (n := 3)).symm idx).2
    | ⟨1, _⟩ => fv a ((finProdFinEquiv (m := 4) (n := 3)).symm idx).2
    | ⟨2, _⟩ => fθ a ((finProdFinEquiv (m := 4) (n := 3)).symm idx).2
    | ⟨3, _⟩ => fω a ((finProdFinEquiv (m := 4) (n := 3)).symm idx).2
  rcases hq : (finProdFinEquiv (m := 4) (n := 3)).symm idx with ⟨i, k⟩
  fin_cases i
  · change Continuous fun a ↦ fp a k; fun_prop
  · change Continuous fun a ↦ fv a k; fun_prop
  · change Continuous fun a ↦ fθ a k; fun_prop
  · change Continuous fun a ↦ fω a k; fun_prop

/-- Orthogonal block decomposition of the squared Euclidean norm on `DroneState`. -/
theorem norm_packDroneState_sq (p v θ ω : Vec3) :
    ‖packDroneState p v θ ω‖ ^ 2 = ‖p‖ ^ 2 + ‖v‖ ^ 2 + ‖θ‖ ^ 2 + ‖ω‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← (finProdFinEquiv (m := 4) (n := 3)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [packDroneState, PiLp.toLp_apply, Equiv.symm_apply_apply,
    EuclideanSpace.real_norm_sq_eq]

/-- Pack scalar thrust `F` and 3D torque vector `τ` into a 4D `DroneInput`. -/
def packDroneInput (F : ℝ) (τ : Vec3) : DroneInput :=
  WithLp.toLp 2 (Fin.cases F (fun k : Fin 3 ↦ τ k))

lemma packDroneInput_def (F : ℝ) (τ : Vec3) :
    packDroneInput F τ = WithLp.toLp 2 (Fin.cases F (fun k : Fin 3 ↦ τ k)) := rfl

/-- Extract the scalar thrust force (coordinate `0`) from a 4D `DroneInput`. -/
def droneThrust (u : DroneInput) : ℝ := u 0

lemma droneThrust_def (u : DroneInput) : droneThrust u = u 0 := rfl

/-- Extract the 3D torque vector (coordinates `1..3`) from a 4D `DroneInput`. -/
def droneTorque (u : DroneInput) : Vec3 :=
  WithLp.toLp 2 fun k : Fin 3 ↦ u k.succ

lemma droneTorque_def (u : DroneInput) :
    droneTorque u = WithLp.toLp 2 fun k : Fin 3 ↦ u k.succ := rfl

/-- Thrust projection of a packed drone input recovers `F`. -/
@[simp, grind =]
lemma droneThrust_packDroneInput (F : ℝ) (τ : Vec3) :
    droneThrust (packDroneInput F τ) = F := rfl

/-- Torque projection of a packed drone input recovers `τ`. -/
@[simp, grind =]
lemma droneTorque_packDroneInput (F : ℝ) (τ : Vec3) :
    droneTorque (packDroneInput F τ) = τ := by
  ext k
  simp [droneTorque, packDroneInput]

/-- Packing the thrust and torque projections of `u : DroneInput` reconstructs `u`. -/
@[simp, grind =]
lemma packDroneInput_proj (u : DroneInput) :
    packDroneInput (droneThrust u) (droneTorque u) = u := by
  ext idx
  refine Fin.cases rfl (fun k ↦ rfl) idx

@[simp] lemma droneThrust_zero : droneThrust 0 = 0 := rfl
@[simp] lemma droneTorque_zero : droneTorque 0 = 0 := by ext k; simp [droneTorque]

lemma packDroneInput_zero : packDroneInput 0 0 = 0 := by
  ext idx
  refine Fin.cases rfl (fun k ↦ rfl) idx

lemma packDroneInput_add (F₁ F₂ : ℝ) (τ₁ τ₂ : Vec3) :
    packDroneInput (F₁ + F₂) (τ₁ + τ₂) = packDroneInput F₁ τ₁ + packDroneInput F₂ τ₂ := by
  ext idx
  refine Fin.cases rfl (fun k ↦ rfl) idx

lemma packDroneInput_smul (c F : ℝ) (τ : Vec3) :
    packDroneInput (c * F) (c • τ) = c • packDroneInput F τ := by
  ext idx
  refine Fin.cases rfl (fun k ↦ rfl) idx

/-- Continuity of `droneThrust` composed with a continuous map. -/
@[fun_prop]
theorem continuous_droneThrust {α : Type*} [TopologicalSpace α] {f : α → DroneInput}
    (hf : Continuous f) : Continuous (fun a ↦ droneThrust (f a)) := by
  unfold droneThrust
  fun_prop

/-- Continuity of `droneTorque` composed with a continuous map. -/
@[fun_prop]
theorem continuous_droneTorque {α : Type*} [TopologicalSpace α] {f : α → DroneInput}
    (hf : Continuous f) : Continuous (fun a ↦ droneTorque (f a)) := by
  unfold droneTorque
  fun_prop

/-- Continuity of `packDroneInput` composed with continuous thrust and torque maps. -/
@[fun_prop]
theorem continuous_packDroneInput {α : Type*} [TopologicalSpace α]
    {fF : α → ℝ} {fτ : α → Vec3} (hF : Continuous fF) (hτ : Continuous fτ) :
    Continuous (fun a ↦ packDroneInput (fF a) (fτ a)) := by
  refine continuous_induced_rng.2 (continuous_pi fun idx ↦ ?_)
  refine Fin.cases hF (fun k ↦ ?_) idx
  change Continuous fun a ↦ fτ a k
  fun_prop

/-- Orthogonal decomposition of the squared Euclidean norm on `DroneInput`. -/
theorem norm_packDroneInput_sq (F : ℝ) (τ : Vec3) :
    ‖packDroneInput F τ‖ ^ 2 = F ^ 2 + ‖τ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  simp [packDroneInput]

end DroneSpaces

/-! ### 2. Continuous Drone ODE, RK4 Discretization, and Double-Integrator Benchmark -/

section DroneDynamicsRK4

/-- Continuous-time drone trajectory predicate `x'(t) = f(x(t), u(t))` on time set `I`. -/
def IsContinuousDroneTrajectory (f : DroneState → DroneInput → DroneState)
    (x : ℝ → DroneState) (u : ℝ → DroneInput) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (f (x t) (u t)) t

lemma isContinuousDroneTrajectory_def (f : DroneState → DroneInput → DroneState)
    (x : ℝ → DroneState) (u : ℝ → DroneInput) (I : Set ℝ) :
    IsContinuousDroneTrajectory f x u I =
      (∀ t ∈ I, HasDerivAt x (f (x t) (u t)) t) := rfl

@[simp, grind =]
lemma isContinuousDroneTrajectory_iff (f : DroneState → DroneInput → DroneState)
    (x : ℝ → DroneState) (u : ℝ → DroneInput) (I : Set ℝ) :
    IsContinuousDroneTrajectory f x u I ↔
      ∀ t ∈ I, HasDerivAt x (f (x t) (u t)) t := Iff.rfl

/-- Classical 4th-order Runge–Kutta one-step discretization of autonomous drone dynamics
`f : DroneState → DroneInput → DroneState` with time step `dt` and zero-order hold input `u`. -/
noncomputable def droneRK4Step (f : DroneState → DroneInput → DroneState) (dt : ℝ)
    (x : DroneState) (u : DroneInput) : DroneState :=
  rk4Step (fun _ z ↦ f z u) dt 0 x

lemma droneRK4Step_def (f : DroneState → DroneInput → DroneState) (dt : ℝ)
    (x : DroneState) (u : DroneInput) :
    droneRK4Step f dt x u = rk4Step (fun _ z ↦ f z u) dt 0 x := rfl

/-- Zero time-step consistency: `droneRK4Step f 0 x u = x`. -/
@[simp, grind =]
theorem droneRK4Step_zero (f : DroneState → DroneInput → DroneState)
    (x : DroneState) (u : DroneInput) :
    droneRK4Step f 0 x u = x :=
  rk4Step_zero (fun _ z ↦ f z u) 0 x

/-- Equilibrium preservation for `droneRK4Step`: if `f x u = 0`, then `droneRK4Step` keeps `x`
fixed for every step size `dt`. -/
theorem droneRK4Step_of_eq_zero {f : DroneState → DroneInput → DroneState}
    {x : DroneState} {u : DroneInput} (hx : f x u = 0) (dt : ℝ) :
    droneRK4Step f dt x u = x :=
  rk4Step_eq_self_of_equilibrium (fun _ ↦ hx) dt 0

/-- One-step Lipschitz stability bound for `droneRK4Step` governed by `rk4StabilityPoly`. -/
theorem norm_droneRK4Step_sub_le {f : DroneState → DroneInput → DroneState} {L : ℝ}
    {u : DroneInput} (hf : ∀ z₁ z₂, ‖f z₁ u - f z₂ u‖ ≤ L * ‖z₁ - z₂‖)
    (dt : ℝ) (x₁ x₂ : DroneState) :
    ‖droneRK4Step f dt x₁ u - droneRK4Step f dt x₂ u‖ ≤
      rk4StabilityPoly (|dt| * L) * ‖x₁ - x₂‖ :=
  norm_rk4Step_sub_le (fun _ ↦ hf) dt 0 x₁ x₂

/-- Continuity of `droneRK4Step` in `(x, u)` whenever `f` is jointly continuous. -/
theorem continuous_droneRK4Step {f : DroneState → DroneInput → DroneState}
    (hf : Continuous (fun p : DroneState × DroneInput ↦ f p.1 p.2)) (dt : ℝ) :
    Continuous (fun p : DroneState × DroneInput ↦ droneRK4Step f dt p.1 p.2) := by
  have hk1 : Continuous (fun p : DroneState × DroneInput ↦
      rk4Stage1 (fun _ z ↦ f z p.2) 0 p.1) := by
    simpa only [rk4Stage1_apply] using hf
  have hk2 : Continuous (fun p : DroneState × DroneInput ↦
      rk4Stage2 (fun _ z ↦ f z p.2) dt 0 p.1) := by
    simp only [rk4Stage2_apply]
    refine hf.comp (Continuous.prodMk (continuous_fst.add ?_) continuous_snd)
    exact Continuous.smul (continuous_const (y := (dt / 2 : ℝ))) hk1
  have hk3 : Continuous (fun p : DroneState × DroneInput ↦
      rk4Stage3 (fun _ z ↦ f z p.2) dt 0 p.1) := by
    simp only [rk4Stage3_apply]
    refine hf.comp (Continuous.prodMk (continuous_fst.add ?_) continuous_snd)
    exact Continuous.smul (continuous_const (y := (dt / 2 : ℝ))) hk2
  have hk4 : Continuous (fun p : DroneState × DroneInput ↦
      rk4Stage4 (fun _ z ↦ f z p.2) dt 0 p.1) := by
    simp only [rk4Stage4_apply]
    refine hf.comp (Continuous.prodMk (continuous_fst.add ?_) continuous_snd)
    exact Continuous.smul (continuous_const (y := dt)) hk3
  have hstep : (fun p : DroneState × DroneInput ↦ droneRK4Step f dt p.1 p.2) =
      fun p ↦ p.1 + (dt / 6 : ℝ) •
        (rk4Stage1 (fun _ z ↦ f z p.2) 0 p.1 +
          (2 : ℝ) • rk4Stage2 (fun _ z ↦ f z p.2) dt 0 p.1 +
          (2 : ℝ) • rk4Stage3 (fun _ z ↦ f z p.2) dt 0 p.1 +
          rk4Stage4 (fun _ z ↦ f z p.2) dt 0 p.1) := by
    ext1 p
    exact rk4Step_eq_add_div_six_smul (fun _ z ↦ f z p.2) dt 0 p.1
  rw [hstep]
  refine continuous_fst.add (Continuous.smul (continuous_const (y := (dt / 6 : ℝ))) ?_)
  refine ((hk1.add (Continuous.smul (continuous_const (y := (2 : ℝ))) hk2)).add
    (Continuous.smul (continuous_const (y := (2 : ℝ))) hk3)).add hk4

/-- Rigid-body 12-DOF double-integrator drone benchmark dynamics:
`ṗ = v`, `v̇ = (massInv * F) e₃ - gravity`, `θ̇ = ω`, `ω̇ = τ`. -/
noncomputable def droneDoubleIntegrator (massInv : ℝ) (gravity : Vec3)
    (x : DroneState) (u : DroneInput) : DroneState :=
  packDroneState (droneVel x)
    ((massInv * droneThrust u) • EuclideanSpace.single 2 1 - gravity)
    (droneAngVel x) (droneTorque u)

lemma droneDoubleIntegrator_def (massInv : ℝ) (gravity : Vec3) :
    droneDoubleIntegrator massInv gravity = fun x u ↦
      packDroneState (droneVel x)
        ((massInv * droneThrust u) • EuclideanSpace.single 2 1 - gravity)
        (droneAngVel x) (droneTorque u) := rfl

@[simp, grind =]
lemma droneDoubleIntegrator_apply (massInv : ℝ) (gravity : Vec3)
    (x : DroneState) (u : DroneInput) :
    droneDoubleIntegrator massInv gravity x u =
      packDroneState (droneVel x)
        ((massInv * droneThrust u) • EuclideanSpace.single 2 1 - gravity)
        (droneAngVel x) (droneTorque u) := rfl

/-- Joint continuity of the 12-DOF double-integrator dynamics in `(x, u)`. -/
theorem continuous_droneDoubleIntegrator (massInv : ℝ) (gravity : Vec3) :
    Continuous (fun p : DroneState × DroneInput ↦
      droneDoubleIntegrator massInv gravity p.1 p.2) := by
  simp only [droneDoubleIntegrator_apply]
  refine continuous_packDroneState
    (continuous_droneVel continuous_fst)
    (((continuous_const.mul (continuous_droneThrust continuous_snd)).smul
      continuous_const).sub continuous_const)
    (continuous_droneAngVel continuous_fst)
    (continuous_droneTorque continuous_snd)

/-- Closed-form exactness of RK4 integration on the 12-DOF double-integrator benchmark. -/
theorem droneRK4Step_droneDoubleIntegrator (massInv : ℝ) (gravity : Vec3) (dt : ℝ)
    (x : DroneState) (u : DroneInput) :
    let acc : Vec3 := (massInv * droneThrust u) • EuclideanSpace.single 2 1 - gravity
    droneRK4Step (droneDoubleIntegrator massInv gravity) dt x u =
      packDroneState
        (dronePos x + dt • droneVel x + (dt ^ 2 / 2) • acc)
        (droneVel x + dt • acc)
        (droneOrient x + dt • droneAngVel x + (dt ^ 2 / 2) • droneTorque u)
        (droneAngVel x + dt • droneTorque u) := by
  intro acc
  let A : Module.End ℝ DroneState :=
    { toFun := fun z ↦ packDroneState (droneVel z) 0 (droneAngVel z) 0
      map_add' := fun z₁ z₂ ↦ by
        simp only [droneVel_add, droneAngVel_add, ← packDroneState_add, add_zero]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, droneVel_smul, droneAngVel_smul,
          ← packDroneState_smul, smul_zero] }
  let c : DroneState := packDroneState 0 acc 0 (droneTorque u)
  have hAff : ∀ (_ : ℝ) (z : DroneState),
      droneDoubleIntegrator massInv gravity z u = A z + c := fun _ z ↦ by
    simp only [droneDoubleIntegrator_apply, A, LinearMap.coe_mk, AddHom.coe_mk, c,
      ← packDroneState_add, add_zero, zero_add, acc]
  have hA1 : A (A x + c) = packDroneState acc 0 (droneTorque u) 0 := by
    have hx : A x + c = packDroneState (droneVel x) acc (droneAngVel x) (droneTorque u) := by
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, c, ← packDroneState_add, add_zero, zero_add]
    rw [hx]
    simp [A]
  have hA2 : (A ^ 2) (A x + c) = 0 := by
    rw [pow_two, mul_apply_eq_comp, hA1]
    simp [A]
  have hA3 : (A ^ 3) (A x + c) = 0 := by
    rw [pow_succ' A 2, mul_apply_eq_comp, hA2, map_zero]
  rw [droneRK4Step_def, rk4Step_of_affine A c dt 0 x hAff, hA1, hA2, hA3,
    smul_zero, smul_zero, add_zero, add_zero, ← hAff 0 x, droneDoubleIntegrator_apply]
  nth_rw 1 [← packDroneState_proj x]
  simp only [← packDroneState_smul, ← packDroneState_add, smul_zero, add_zero, acc]

/-- Exact position update produced by `droneRK4Step` on `droneDoubleIntegrator`. -/
theorem dronePos_droneRK4Step_droneDoubleIntegrator (massInv : ℝ) (gravity : Vec3) (dt : ℝ)
    (x : DroneState) (u : DroneInput) :
    dronePos (droneRK4Step (droneDoubleIntegrator massInv gravity) dt x u) =
      dronePos x + dt • droneVel x +
        (dt ^ 2 / 2) • ((massInv * droneThrust u) • EuclideanSpace.single 2 1 - gravity) := by
  rw [droneRK4Step_droneDoubleIntegrator, dronePos_packDroneState]

/-- Exact velocity update produced by `droneRK4Step` on `droneDoubleIntegrator`. -/
theorem droneVel_droneRK4Step_droneDoubleIntegrator (massInv : ℝ) (gravity : Vec3) (dt : ℝ)
    (x : DroneState) (u : DroneInput) :
    droneVel (droneRK4Step (droneDoubleIntegrator massInv gravity) dt x u) =
      droneVel x + dt • ((massInv * droneThrust u) • EuclideanSpace.single 2 1 - gravity) := by
  rw [droneRK4Step_droneDoubleIntegrator, droneVel_packDroneState]

/-- Exact orientation update produced by `droneRK4Step` on `droneDoubleIntegrator`. -/
theorem droneOrient_droneRK4Step_droneDoubleIntegrator (massInv : ℝ) (gravity : Vec3) (dt : ℝ)
    (x : DroneState) (u : DroneInput) :
    droneOrient (droneRK4Step (droneDoubleIntegrator massInv gravity) dt x u) =
      droneOrient x + dt • droneAngVel x + (dt ^ 2 / 2) • droneTorque u := by
  rw [droneRK4Step_droneDoubleIntegrator, droneOrient_packDroneState]

/-- Exact angular velocity update produced by `droneRK4Step` on `droneDoubleIntegrator`. -/
theorem droneAngVel_droneRK4Step_droneDoubleIntegrator (massInv : ℝ) (gravity : Vec3) (dt : ℝ)
    (x : DroneState) (u : DroneInput) :
    droneAngVel (droneRK4Step (droneDoubleIntegrator massInv gravity) dt x u) =
      droneAngVel x + dt • droneTorque u := by
  rw [droneRK4Step_droneDoubleIntegrator, droneAngVel_packDroneState]

end DroneDynamicsRK4

/-! ### 3. Matrix-Weighted Quadratic Semi-Norm and MPC Tracking Cost -/

section MPCTrackingCost

/-- Matrix-weighted quadratic semi-norm `v^T M v` on `EuclideanSpace ℝ (Fin d)`. -/
def weightedNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct v.ofLp (M *ᵥ v.ofLp)

lemma weightedNormSq_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq M v = dotProduct v.ofLp (M *ᵥ v.ofLp) := rfl

@[simp, grind =]
lemma weightedNormSq_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq M v = dotProduct v.ofLp (M *ᵥ v.ofLp) := rfl

lemma weightedNormSq_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    weightedNormSq M 0 = 0 := by
  simp [weightedNormSq_apply]

lemma weightedNormSq_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq (1 : Matrix (Fin d) (Fin d) ℝ) v = ‖v‖ ^ 2 := by
  rw [weightedNormSq_apply, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq, dotProduct]
  simp only [sq]

/-- Nonnegativity of `weightedNormSq M` whenever `M` is positive semidefinite. -/
theorem weightedNormSq_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightedNormSq M v := by
  simpa only [weightedNormSq_apply, star_trivial] using hM.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity of `weightedNormSq M` on nonzero vectors when `M` is positive definite. -/
theorem weightedNormSq_pos_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < weightedNormSq M v := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (by ext i; exact congrFun h i)
  simpa only [weightedNormSq_apply, star_trivial] using hM.dotProduct_mulVec_pos hv'

/-- Zero characterization of `weightedNormSq M` for a positive definite matrix `M`. -/
theorem weightedNormSq_eq_zero_iff_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq M v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hv
  exact (weightedNormSq_pos_of_posDef hM hv).ne' h

/-- Convexity of `weightedNormSq M` on `Set.univ` whenever `M` is positive semidefinite. -/
theorem convexOn_weightedNormSq_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (weightedNormSq M) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsymm : dotProduct y.ofLp (M *ᵥ x.ofLp) = dotProduct x.ofLp (M *ᵥ y.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : M j i = M i j := by
      simpa only [star_trivial] using hM.isHermitian.apply i j
    rw [hij]
    ring
  have hxy_nonneg : 0 ≤ weightedNormSq M (x - y) := weightedNormSq_nonneg_of_posSemidef hM (x - y)
  have hcomb : weightedNormSq M (a • x + b • y) =
      a ^ 2 * weightedNormSq M x + 2 * a * b * dotProduct x.ofLp (M *ᵥ y.ofLp) +
        b ^ 2 * weightedNormSq M y := by
    simp only [weightedNormSq_apply, smul_eq_mul,
      WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul, hsymm]
    ring
  have hdiff : weightedNormSq M (x - y) =
      weightedNormSq M x - 2 * dotProduct x.ofLp (M *ᵥ y.ofLp) + weightedNormSq M y := by
    simp only [weightedNormSq_apply, WithLp.ofLp_sub, dotProduct_sub, sub_dotProduct,
      Matrix.mulVec_sub, hsymm]
    ring
  have ha_sq : a - a ^ 2 = a * b := by nlinarith
  have hb_sq : b - b ^ 2 = a * b := by nlinarith
  simp only [smul_eq_mul]
  have hgap : a * weightedNormSq M x + b * weightedNormSq M y - weightedNormSq M (a • x + b • y) =
      a * b * weightedNormSq M (x - y) := by
    rw [hcomb, hdiff]
    calc
      a * weightedNormSq M x + b * weightedNormSq M y -
          (a ^ 2 * weightedNormSq M x + 2 * a * b * (x.ofLp ⬝ᵥ M *ᵥ y.ofLp) +
            b ^ 2 * weightedNormSq M y)
          = (a - a ^ 2) * weightedNormSq M x - 2 * a * b * (x.ofLp ⬝ᵥ M *ᵥ y.ofLp) +
              (b - b ^ 2) * weightedNormSq M y := by ring
      _ = a * b * (weightedNormSq M x - 2 * (x.ofLp ⬝ᵥ M *ᵥ y.ofLp) + weightedNormSq M y) := by
          rw [ha_sq, hb_sq]; ring
  nlinarith [mul_nonneg ha hb]

/-- Continuity of `weightedNormSq M`. -/
@[fun_prop]
theorem continuous_weightedNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (weightedNormSq M) := by
  have hfun : weightedNormSq M =
      fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, v i * ∑ j : Fin d, M i j * v j := by
    ext v
    rfl
  rw [hfun]
  fun_prop

/-- Finite-horizon MPC quadratic tracking cost over horizon `H` with state weight matrix `Q` and
control weight matrix `R`. -/
def mpcTrackingCost (Q : Matrix (Fin 12) (Fin 12) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (H : ℕ) (xRef : Fin H → DroneState) (x : Fin (H + 1) → DroneState)
    (u : Fin H → DroneInput) : ℝ :=
  ∑ k : Fin H, (weightedNormSq Q (x k.castSucc - xRef k) + weightedNormSq R (u k))

lemma mpcTrackingCost_def (Q : Matrix (Fin 12) (Fin 12) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (H : ℕ) (xRef : Fin H → DroneState) (x : Fin (H + 1) → DroneState)
    (u : Fin H → DroneInput) :
    mpcTrackingCost Q R H xRef x u =
      ∑ k : Fin H, (weightedNormSq Q (x k.castSucc - xRef k) + weightedNormSq R (u k)) := rfl

@[simp, grind =]
lemma mpcTrackingCost_apply (Q : Matrix (Fin 12) (Fin 12) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (H : ℕ) (xRef : Fin H → DroneState) (x : Fin (H + 1) → DroneState)
    (u : Fin H → DroneInput) :
    mpcTrackingCost Q R H xRef x u =
      ∑ k : Fin H, (weightedNormSq Q (x k.castSucc - xRef k) + weightedNormSq R (u k)) := rfl

/-- Nonnegativity of `mpcTrackingCost` when `Q` is positive semidefinite and `R` is positive
definite. -/
theorem mpcTrackingCost_nonneg {Q : Matrix (Fin 12) (Fin 12) ℝ} {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (H : ℕ) (xRef : Fin H → DroneState)
    (x : Fin (H + 1) → DroneState) (u : Fin H → DroneInput) :
    0 ≤ mpcTrackingCost Q R H xRef x u := by
  rw [mpcTrackingCost_apply]
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
  · exact weightedNormSq_nonneg_of_posSemidef hQ _
  · exact weightedNormSq_nonneg_of_posSemidef hR.posSemidef _

/-- Zero-cost characterization for `mpcTrackingCost` when both `Q` and `R` are positive
definite: the tracking cost vanishes if and only if states track `xRef` and controls vanish. -/
theorem mpcTrackingCost_eq_zero_iff {Q : Matrix (Fin 12) (Fin 12) ℝ}
    {R : Matrix (Fin 4) (Fin 4) ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (H : ℕ)
    (xRef : Fin H → DroneState) (x : Fin (H + 1) → DroneState) (u : Fin H → DroneInput) :
    mpcTrackingCost Q R H xRef x u = 0 ↔
      (∀ k : Fin H, x k.castSucc = xRef k) ∧ (∀ k : Fin H, u k = 0) := by
  rw [mpcTrackingCost_apply, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_implies]
    constructor
    · intro h
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · have hk := (add_eq_zero_iff_of_nonneg
          (weightedNormSq_nonneg_of_posSemidef hQ.posSemidef _)
          (weightedNormSq_nonneg_of_posSemidef hR.posSemidef _)).mp (h k)
        exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff_of_posDef hQ _).mp hk.1)
      · have hk := (add_eq_zero_iff_of_nonneg
          (weightedNormSq_nonneg_of_posSemidef hQ.posSemidef _)
          (weightedNormSq_nonneg_of_posSemidef hR.posSemidef _)).mp (h k)
        exact (weightedNormSq_eq_zero_iff_of_posDef hR _).mp hk.2
    · rintro ⟨hx, hu⟩ k
      simp [hx k, hu k]
  · intro k _
    exact add_nonneg
      (weightedNormSq_nonneg_of_posSemidef hQ.posSemidef _)
      (weightedNormSq_nonneg_of_posSemidef hR.posSemidef _)

end MPCTrackingCost

/-! ### 4. Stacked Multi-Agent Trajectories and Local MPC Feasible Sets -/

section MPCStackedAndFeasible

open PaperLib

/-- Combined dimension `n = 12 * N` of the stacked state across `N` 12-DOF drones. -/
def mpcStateCombinedDim (N : ℕ) : ℕ := 12 * N

lemma mpcStateCombinedDim_def (N : ℕ) : mpcStateCombinedDim N = 12 * N := rfl

/-- Combined dimension `m = 4 * N` of the stacked input across `N` 4-input drones. -/
def mpcInputCombinedDim (N : ℕ) : ℕ := 4 * N

lemma mpcInputCombinedDim_def (N : ℕ) : mpcInputCombinedDim N = 4 * N := rfl

/-- Stacked dimension `(H + 1) * n + H * m` of a local trajectory copy `\tilde{\theta}_i` for
`N` drones over horizon `H`. -/
def mpcStackedDim (N H : ℕ) : ℕ :=
  (H + 1) * mpcStateCombinedDim N + H * mpcInputCombinedDim N

lemma mpcStackedDim_def (N H : ℕ) :
    mpcStackedDim N H = (H + 1) * mpcStateCombinedDim N + H * mpcInputCombinedDim N := rfl

/-- Local stacked multi-agent trajectory Euclidean space `\mathbb{R}^{(H+1) n + H m}`. -/
abbrev MPCStackedVec (N H : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (mpcStackedDim N H))

/-- Canonical coordinate equivalence splitting stacked multi-agent trajectories into
state blocks `(Fin (H + 1) × Fin N × Fin 12)` and input blocks `(Fin H × Fin N × Fin 4)`. -/
def mpcStackedIndexEquiv (N H : ℕ) :
    (Fin (H + 1) × Fin N × Fin 12) ⊕ (Fin H × Fin N × Fin 4) ≃
      Fin (mpcStackedDim N H) :=
  (Equiv.sumCongr
    ((Equiv.prodCongrRight fun _ ↦
        finProdFinEquiv.trans (finCongr (Nat.mul_comm N 12))).trans finProdFinEquiv)
    ((Equiv.prodCongrRight fun _ ↦
        finProdFinEquiv.trans (finCongr (Nat.mul_comm N 4))).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- Pack multi-agent state trajectory `x` and control trajectory `u` into a single stacked vector
in `MPCStackedVec N H`. -/
def packMPCStacked {N H : ℕ} (x : Fin (H + 1) → Fin N → DroneState)
    (u : Fin H → Fin N → DroneInput) : MPCStackedVec N H :=
  WithLp.toLp 2 fun idx : Fin (mpcStackedDim N H) ↦
    match (mpcStackedIndexEquiv N H).symm idx with
    | .inl (k, j, c) => x k j c
    | .inr (k, j, c) => u k j c

lemma packMPCStacked_def {N H : ℕ} (x : Fin (H + 1) → Fin N → DroneState)
    (u : Fin H → Fin N → DroneInput) :
    packMPCStacked x u = WithLp.toLp 2 fun idx : Fin (mpcStackedDim N H) ↦
      match (mpcStackedIndexEquiv N H).symm idx with
      | .inl (k, j, c) => x k j c
      | .inr (k, j, c) => u k j c := rfl

/-- Extract agent `j`'s 12-DOF state at time step `k` from a stacked vector `θ`. -/
def extractMPCState {N H : ℕ} (θ : MPCStackedVec N H) (k : Fin (H + 1))
    (j : Fin N) : DroneState :=
  WithLp.toLp 2 fun c : Fin 12 ↦ θ (mpcStackedIndexEquiv N H (.inl (k, j, c)))

lemma extractMPCState_def {N H : ℕ} (θ : MPCStackedVec N H) (k : Fin (H + 1))
    (j : Fin N) :
    extractMPCState θ k j =
      WithLp.toLp 2 fun c : Fin 12 ↦ θ (mpcStackedIndexEquiv N H (.inl (k, j, c))) := rfl

/-- Extract agent `j`'s 4D control input at time step `k` from a stacked vector `θ`. -/
def extractMPCInput {N H : ℕ} (θ : MPCStackedVec N H) (k : Fin H)
    (j : Fin N) : DroneInput :=
  WithLp.toLp 2 fun c : Fin 4 ↦ θ (mpcStackedIndexEquiv N H (.inr (k, j, c)))

lemma extractMPCInput_def {N H : ℕ} (θ : MPCStackedVec N H) (k : Fin H)
    (j : Fin N) :
    extractMPCInput θ k j =
      WithLp.toLp 2 fun c : Fin 4 ↦ θ (mpcStackedIndexEquiv N H (.inr (k, j, c))) := rfl

/-- Extracting a state block from `packMPCStacked x u` recovers `x k j`. -/
@[simp, grind =]
lemma extractMPCState_packMPCStacked {N H : ℕ} (x : Fin (H + 1) → Fin N → DroneState)
    (u : Fin H → Fin N → DroneInput) (k : Fin (H + 1)) (j : Fin N) :
    extractMPCState (packMPCStacked x u) k j = x k j := by
  ext c
  simp [extractMPCState, packMPCStacked]

/-- Extracting an input block from `packMPCStacked x u` recovers `u k j`. -/
@[simp, grind =]
lemma extractMPCInput_packMPCStacked {N H : ℕ} (x : Fin (H + 1) → Fin N → DroneState)
    (u : Fin H → Fin N → DroneInput) (k : Fin H) (j : Fin N) :
    extractMPCInput (packMPCStacked x u) k j = u k j := by
  ext c
  simp [extractMPCInput, packMPCStacked]

/-- Repacking all extracted state and input blocks of `θ` reconstructs `θ`. -/
@[simp, grind =]
lemma packMPCStacked_extract {N H : ℕ} (θ : MPCStackedVec N H) :
    packMPCStacked (extractMPCState θ) (extractMPCInput θ) = θ := by
  ext idx
  rw [← (mpcStackedIndexEquiv N H).apply_symm_apply idx]
  rcases (mpcStackedIndexEquiv N H).symm idx with ⟨k, j, c⟩ | ⟨k, j, c⟩ <;>
    simp [packMPCStacked, extractMPCState, extractMPCInput]

/-- Extensionality characterization on `MPCStackedVec N H` via state and input extractions. -/
theorem mpcStackedVec_ext_iff {N H : ℕ} (θ₁ θ₂ : MPCStackedVec N H) :
    θ₁ = θ₂ ↔
      (∀ k j, extractMPCState θ₁ k j = extractMPCState θ₂ k j) ∧
        (∀ k j, extractMPCInput θ₁ k j = extractMPCInput θ₂ k j) := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨hx, hu⟩
    rw [← packMPCStacked_extract θ₁, ← packMPCStacked_extract θ₂]
    congr 1
    · ext k j c; rw [hx k j]
    · ext k j c; rw [hu k j]

/-- Continuity of `extractMPCState` composed with a continuous map into `MPCStackedVec N H`. -/
@[fun_prop]
theorem continuous_extractMPCState {α : Type*} [TopologicalSpace α] {N H : ℕ}
    {f : α → MPCStackedVec N H} (hf : Continuous f) (k : Fin (H + 1)) (j : Fin N) :
    Continuous (fun a ↦ extractMPCState (f a) k j) := by
  unfold extractMPCState
  fun_prop

/-- Continuity of `extractMPCInput` composed with a continuous map into `MPCStackedVec N H`. -/
@[fun_prop]
theorem continuous_extractMPCInput {α : Type*} [TopologicalSpace α] {N H : ℕ}
    {f : α → MPCStackedVec N H} (hf : Continuous f) (k : Fin H) (j : Fin N) :
    Continuous (fun a ↦ extractMPCInput (f a) k j) := by
  unfold extractMPCInput
  fun_prop

/-- Continuity of `packMPCStacked` from product trajectories into `MPCStackedVec N H`. -/
theorem continuous_packMPCStacked {N H : ℕ} :
    Continuous (fun p : (Fin (H + 1) → Fin N → DroneState) × (Fin H → Fin N → DroneInput) ↦
      packMPCStacked p.1 p.2) := by
  refine continuous_induced_rng.2 (continuous_pi fun idx ↦ ?_)
  rcases hidx : (mpcStackedIndexEquiv N H).symm idx with ⟨k, j, c⟩ | ⟨k, j, c⟩
  · change Continuous fun p : (Fin (H + 1) → Fin N → DroneState) × (Fin H → Fin N → DroneInput) ↦
      (match (mpcStackedIndexEquiv N H).symm idx with
      | .inl (k, j, c) => p.1 k j c
      | .inr (k, j, c) => p.2 k j c)
    rw [hidx]
    fun_prop
  · change Continuous fun p : (Fin (H + 1) → Fin N → DroneState) × (Fin H → Fin N → DroneInput) ↦
      (match (mpcStackedIndexEquiv N H).symm idx with
      | .inl (k, j, c) => p.1 k j c
      | .inr (k, j, c) => p.2 k j c)
    rw [hidx]
    fun_prop

/-- Orthogonal block decomposition of the squared Euclidean norm on `MPCStackedVec N H`. -/
theorem norm_packMPCStacked_sq {N H : ℕ} (x : Fin (H + 1) → Fin N → DroneState)
    (u : Fin H → Fin N → DroneInput) :
    ‖packMPCStacked x u‖ ^ 2 =
      (∑ k : Fin (H + 1), ∑ j : Fin N, ‖x k j‖ ^ 2) +
        ∑ k : Fin H, ∑ j : Fin N, ‖u k j‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (mpcStackedIndexEquiv N H).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [packMPCStacked, PiLp.toLp_apply, Equiv.symm_apply_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]

/-- Local MPC feasible set `\Theta_i` for agent `i`, enforcing agent `i`'s discretized dynamics
and initial state, state/input bounds for all agents in the local copy, and neighbor collision
avoidance with minimum separation `dMin`. -/
def mpcLocalFeasibleSet {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (fBar : DroneState → DroneInput → DroneState) (H : ℕ)
    (xInit : Fin N → DroneState) (XSet : Fin N → Set DroneState)
    (USet : Fin N → Set DroneInput) (dMin : ℝ) (i : Fin N) :
    Set (MPCStackedVec N H) :=
  {θ |
    (∀ k : Fin H, extractMPCState θ k.succ i =
      fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)) ∧
    extractMPCState θ 0 i = xInit i ∧
    ((∀ k : Fin (H + 1), ∀ j : Fin N, extractMPCState θ k j ∈ XSet j) ∧
      (∀ k : Fin H, ∀ j : Fin N, extractMPCInput θ k j ∈ USet j)) ∧
    (∀ k : Fin (H + 1), ∀ j ∈ G.neighborFinset i,
      dMin ≤ ‖dronePos (extractMPCState θ k i) - dronePos (extractMPCState θ k j)‖)}

lemma mpcLocalFeasibleSet_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (fBar : DroneState → DroneInput → DroneState) (H : ℕ)
    (xInit : Fin N → DroneState) (XSet : Fin N → Set DroneState)
    (USet : Fin N → Set DroneInput) (dMin : ℝ) (i : Fin N) :
    mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i =
      {θ |
        (∀ k : Fin H, extractMPCState θ k.succ i =
          fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)) ∧
        extractMPCState θ 0 i = xInit i ∧
        ((∀ k : Fin (H + 1), ∀ j : Fin N, extractMPCState θ k j ∈ XSet j) ∧
          (∀ k : Fin H, ∀ j : Fin N, extractMPCInput θ k j ∈ USet j)) ∧
        (∀ k : Fin (H + 1), ∀ j ∈ G.neighborFinset i,
          dMin ≤ ‖dronePos (extractMPCState θ k i) - dronePos (extractMPCState θ k j)‖)} :=
  rfl

@[simp, grind =]
lemma mem_mpcLocalFeasibleSet_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (fBar : DroneState → DroneInput → DroneState) (H : ℕ)
    (xInit : Fin N → DroneState) (XSet : Fin N → Set DroneState)
    (USet : Fin N → Set DroneInput) (dMin : ℝ) (i : Fin N) (θ : MPCStackedVec N H) :
    θ ∈ mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i ↔
      (∀ k : Fin H, extractMPCState θ k.succ i =
        fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)) ∧
      extractMPCState θ 0 i = xInit i ∧
      ((∀ k : Fin (H + 1), ∀ j : Fin N, extractMPCState θ k j ∈ XSet j) ∧
        (∀ k : Fin H, ∀ j : Fin N, extractMPCInput θ k j ∈ USet j)) ∧
      (∀ k : Fin (H + 1), ∀ j ∈ G.neighborFinset i,
        dMin ≤ ‖dronePos (extractMPCState θ k i) - dronePos (extractMPCState θ k j)‖) :=
  Iff.rfl

/-- Bridge between local discrete-time dynamics constraints on `θ` and `Dynamics.stateRollout`. -/
theorem extractMPCState_eq_stateRollout_iff {N H : ℕ}
    (fBar : DroneState → DroneInput → DroneState) (x₀ : DroneState)
    (θ : MPCStackedVec N H) (i : Fin N) :
    (extractMPCState θ 0 i = x₀ ∧
        ∀ k : Fin H, extractMPCState θ k.succ i =
          fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)) ↔
      ∀ k : Fin (H + 1), extractMPCState θ k i =
        Dynamics.stateRollout (fun _ ↦ fBar) x₀
          (fun m ↦ if hm : m < H then extractMPCInput θ ⟨m, hm⟩ i else 0) k := by
  let xSeq : ℕ → DroneState := fun m ↦
    if hm : m < H + 1 then extractMPCState θ ⟨m, hm⟩ i else 0
  let uSeq : ℕ → DroneInput := fun m ↦
    if hm : m < H then extractMPCInput θ ⟨m, hm⟩ i else 0
  have hbridge :=
    Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout (fun _ ↦ fBar) x₀ uSeq xSeq H
  have hlhs :
      (extractMPCState θ 0 i = x₀ ∧
        ∀ k : Fin H, extractMPCState θ k.succ i =
          fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)) ↔
      (xSeq 0 = x₀ ∧ ∀ k < H, xSeq (k + 1) = fBar (xSeq k) (uSeq k)) := by
    have hx0 : xSeq 0 = extractMPCState θ 0 i := by
      simp [xSeq]
    rw [hx0]
    refine and_congr Iff.rfl ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
    · have hk1 : k + 1 < H + 1 := Nat.succ_lt_succ hk
      have hk0 : k < H + 1 := Nat.lt_trans hk (Nat.lt_succ_self H)
      simpa only [xSeq, uSeq, dite_eq_left hk1, dite_eq_left hk0, dite_eq_left hk,
        Fin.succ_mk, Fin.castSucc_mk] using h ⟨k, hk⟩
    · have hk1 : k.val + 1 < H + 1 := Nat.succ_lt_succ k.isLt
      have hk0 : k.val < H + 1 := Nat.lt_trans k.isLt (Nat.lt_succ_self H)
      have h' := h k.val k.isLt
      simp only [xSeq, uSeq, dite_eq_left hk1, dite_eq_left hk0, dite_eq_left k.isLt] at h'
      have hk_succ : (⟨k.val + 1, hk1⟩ : Fin (H + 1)) = k.succ := Fin.ext rfl
      have hk_cast : (⟨k.val, hk0⟩ : Fin (H + 1)) = k.castSucc := Fin.ext rfl
      have hk_in : (⟨k.val, k.isLt⟩ : Fin H) = k := Fin.eta k k.isLt
      rwa [hk_succ, hk_cast, hk_in] at h'
  have hrhs :
      (∀ k ≤ H, xSeq k = Dynamics.stateRollout (fun _ ↦ fBar) x₀ uSeq k) ↔
      (∀ k : Fin (H + 1), extractMPCState θ k i =
        Dynamics.stateRollout (fun _ ↦ fBar) x₀ uSeq k) := by
    constructor
    · intro h k
      have hk : k.val ≤ H := Nat.le_of_lt_succ k.isLt
      simpa only [xSeq, dite_eq_left k.isLt, Fin.eta] using h k.val hk
    · intro h k hk
      have hk' : k < H + 1 := Nat.lt_succ_of_le hk
      simpa only [xSeq, dite_eq_left hk'] using h ⟨k, hk'⟩
  exact hlhs.trans (hbridge.trans hrhs)

/-- Nonconvexity of the collision-avoidance keep-out exterior `{p : Vec3 | dMin ≤ ‖p - p₀‖}` for
every positive minimum separation `0 < dMin`. -/
theorem not_convex_collisionKeepOut {dMin : ℝ} (hd : 0 < dMin) (p₀ : Vec3) :
    ¬ Convex ℝ {p : Vec3 | dMin ≤ ‖p - p₀‖} := by
  intro hconv
  let e₀ : Vec3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  let p₁ : Vec3 := p₀ + dMin • e₀
  let p₂ : Vec3 := p₀ - dMin • e₀
  have hp₁ : p₁ ∈ {p : Vec3 | dMin ≤ ‖p - p₀‖} := by
    change dMin ≤ ‖p₁ - p₀‖
    have hsub : p₁ - p₀ = dMin • e₀ := by simp [p₁]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hd, he₀, mul_one]
  have hp₂ : p₂ ∈ {p : Vec3 | dMin ≤ ‖p - p₀‖} := by
    change dMin ≤ ‖p₂ - p₀‖
    have hsub : p₂ - p₀ = (-dMin) • e₀ := by
      simp only [p₂]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hd, he₀, mul_one]
  have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = p₀ := by
    simp only [p₁, p₂]
    module
  have hp₀_mem : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ ∈ {p : Vec3 | dMin ≤ ‖p - p₀‖} :=
    hconv hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  rw [hmid] at hp₀_mem
  change dMin ≤ ‖p₀ - p₀‖ at hp₀_mem
  rw [sub_self, norm_zero] at hp₀_mem
  linarith

end MPCStackedAndFeasible

/-! ### 5. Consensus ADMM-MPC Embedding, Equivalence, Attainment, and Three-Drone Witness -/

section ConsensusADMMEmbedding

/-- Local distributed MPC objective for agent `i` evaluated on its local stacked copy `θ`. -/
def dmpcLocalCost {N : ℕ} (Q : Matrix (Fin 12) (Fin 12) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (H : ℕ) (xRef : Fin N → Fin H → DroneState) (i : Fin N) (θ : MPCStackedVec N H) : ℝ :=
  mpcTrackingCost Q R H (xRef i) (fun k ↦ extractMPCState θ k i)
    (fun k ↦ extractMPCInput θ k i)

lemma dmpcLocalCost_def {N : ℕ} (Q : Matrix (Fin 12) (Fin 12) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (H : ℕ) (xRef : Fin N → Fin H → DroneState)
    (i : Fin N) (θ : MPCStackedVec N H) :
    dmpcLocalCost Q R H xRef i θ =
      mpcTrackingCost Q R H (xRef i) (fun k ↦ extractMPCState θ k i)
        (fun k ↦ extractMPCInput θ k i) := rfl

@[simp, grind =]
lemma dmpcLocalCost_apply {N : ℕ} (Q : Matrix (Fin 12) (Fin 12) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (H : ℕ) (xRef : Fin N → Fin H → DroneState)
    (i : Fin N) (θ : MPCStackedVec N H) :
    dmpcLocalCost Q R H xRef i θ =
      mpcTrackingCost Q R H (xRef i) (fun k ↦ extractMPCState θ k i)
        (fun k ↦ extractMPCInput θ k i) := rfl

/-- Continuity of `dmpcLocalCost Q R H xRef i` on `MPCStackedVec N H`. -/
@[fun_prop]
theorem continuous_dmpcLocalCost {N : ℕ} (Q : Matrix (Fin 12) (Fin 12) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (H : ℕ) (xRef : Fin N → Fin H → DroneState)
    (i : Fin N) :
    Continuous (dmpcLocalCost Q R H xRef i) := by
  unfold dmpcLocalCost mpcTrackingCost
  fun_prop

/-- At penalty `ρ = 0` and dual `lam_i = 0`, `IsConsensusPrimalUpdate` reduces to minimizing the
local MPC cost `dmpcLocalCost` over `mpcLocalFeasibleSet`. -/
theorem isConsensusPrimalUpdate_dmpc_zero_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (fBar : DroneState → DroneInput → DroneState) (H : ℕ)
    (xInit : Fin N → DroneState) (XSet : Fin N → Set DroneState)
    (USet : Fin N → Set DroneInput) (dMin : ℝ) (Q : Matrix (Fin 12) (Fin 12) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (xRef : Fin N → Fin H → DroneState) (i : Fin N)
    (θ_cur : Fin N → MPCStackedVec N H) (θ_next_i : MPCStackedVec N H) :
    IsConsensusPrimalUpdate G (mpcLocalFeasibleSet G fBar H xInit XSet USet dMin)
        (dmpcLocalCost Q R H xRef) 0 i θ_cur 0 θ_next_i ↔
      θ_next_i ∈ mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i ∧
        IsMinOn (dmpcLocalCost Q R H xRef i)
          (mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i) θ_next_i := by
  have hobj :
      consensusPrimalObj G (dmpcLocalCost Q R H xRef) 0 i θ_cur 0 =
        dmpcLocalCost Q R H xRef i := by
    ext z
    simp [consensusPrimalObj_apply]
  rw [isConsensusPrimalUpdate_iff, hobj]

/-- When a profile `θ_next` already lies in `consensusFeasibleSet G`, the Consensus ADMM dual
update `consensusDualUpdate` leaves every agent's dual variable unchanged. -/
theorem consensusDualUpdate_dmpc_of_mem_consensusFeasibleSet {N H : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (ρ : ℝ)
    {θ_next lam : Fin N → MPCStackedVec N H} (hcons : θ_next ∈ consensusFeasibleSet G)
    (i : Fin N) :
    consensusDualUpdate G ρ θ_next lam i = lam i := by
  rw [consensusDualUpdate_apply]
  have hsum : ∑ j ∈ G.neighborFinset i, (θ_next i - θ_next j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ sub_eq_zero.mpr (mem_consensusFeasibleSet_iff.mp hcons i j hj)
  rw [hsum, smul_zero, add_zero]

/-- On a connected communication graph `G`, local MPC feasibility combined with graph consensus
is equivalent to the existence of a single global coupled multi-drone trajectory `(x, u)`
satisfying every drone's dynamics, initial state, state/input bounds, and neighbor collision
avoidance constraints. -/
theorem dmpc_consensus_iff_coupledMultiDroneFeasible {N H : ℕ} [NeZero N]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (fBar : DroneState → DroneInput → DroneState) (xInit : Fin N → DroneState)
    (XSet : Fin N → Set DroneState) (USet : Fin N → Set DroneInput) (dMin : ℝ)
    (θ : Fin N → MPCStackedVec N H) :
    ((∀ i, θ i ∈ mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i) ∧
        θ ∈ consensusFeasibleSet G) ↔
      ∃ (x : Fin (H + 1) → Fin N → DroneState) (u : Fin H → Fin N → DroneInput),
        (∀ i, θ i = packMPCStacked x u) ∧
          ∀ i : Fin N,
            (∀ k : Fin H, x k.succ i = fBar (x k.castSucc i) (u k i)) ∧
            x 0 i = xInit i ∧
            ((∀ k, x k i ∈ XSet i) ∧ (∀ k, u k i ∈ USet i)) ∧
            (∀ k, ∀ j ∈ G.neighborFinset i,
              dMin ≤ ‖dronePos (x k i) - dronePos (x k j)‖) := by
  constructor
  · rintro ⟨hfeas, hcons⟩
    have hconst : ∀ i j, θ i = θ j :=
      (mem_consensusFeasibleSet_iff_const_of_connected hG).mp hcons
    let x : Fin (H + 1) → Fin N → DroneState := extractMPCState (θ 0)
    let u : Fin H → Fin N → DroneInput := extractMPCInput (θ 0)
    refine ⟨x, u, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hconst i 0]
      exact (packMPCStacked_extract (θ 0)).symm
    · have hi := (mem_mpcLocalFeasibleSet_iff G fBar H xInit XSet USet dMin i (θ i)).mp (hfeas i)
      have hθi : θ i = packMPCStacked x u := by
        rw [hconst i 0]
        exact (packMPCStacked_extract (θ 0)).symm
      rw [hθi] at hi
      simp only [extractMPCState_packMPCStacked, extractMPCInput_packMPCStacked] at hi
      exact ⟨hi.1, hi.2.1, ⟨fun k ↦ hi.2.2.1.1 k i, fun k ↦ hi.2.2.1.2 k i⟩, hi.2.2.2⟩
  · rintro ⟨x, u, hθ, hcoupled⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hθ i, mem_mpcLocalFeasibleSet_iff]
      simp only [extractMPCState_packMPCStacked, extractMPCInput_packMPCStacked]
      refine ⟨(hcoupled i).1, (hcoupled i).2.1, ⟨fun k j ↦ ?_, fun k j ↦ ?_⟩,
        (hcoupled i).2.2.2⟩
      · exact (hcoupled j).2.2.1.1 k
      · exact (hcoupled j).2.2.1.2 k
    · rw [mem_consensusFeasibleSet_iff]
      intro i j _
      rw [hθ i, hθ j]

/-- On any consensus profile `θ i = packMPCStacked x u`, the separable distributed objective
`distributedObjective (dmpcLocalCost Q R H xRef) θ` equals the sum of individual drone tracking
costs. -/
theorem distributedObjective_dmpcLocalCost_of_eq_packMPCStacked {N H : ℕ}
    (Q : Matrix (Fin 12) (Fin 12) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (xRef : Fin N → Fin H → DroneState) {θ : Fin N → MPCStackedVec N H}
    {x : Fin (H + 1) → Fin N → DroneState} {u : Fin H → Fin N → DroneInput}
    (hθ : ∀ i, θ i = packMPCStacked x u) :
    distributedObjective (dmpcLocalCost Q R H xRef) θ =
      ∑ i : Fin N, mpcTrackingCost Q R H (xRef i) (fun k ↦ x k i) (fun k ↦ u k i) := by
  rw [distributedObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hθ i, dmpcLocalCost_apply]
  simp only [extractMPCState_packMPCStacked, extractMPCInput_packMPCStacked]

/-- Combined objective evaluation on a consensus-feasible connected-graph profile. -/
theorem distributedObjective_dmpcLocalCost_of_consensus {N H : ℕ} [NeZero N]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (Q : Matrix (Fin 12) (Fin 12) ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ)
    (xRef : Fin N → Fin H → DroneState) {θ : Fin N → MPCStackedVec N H}
    (hcons : θ ∈ consensusFeasibleSet G) :
    distributedObjective (dmpcLocalCost Q R H xRef) θ =
      ∑ i : Fin N, mpcTrackingCost Q R H (xRef i)
        (fun k ↦ extractMPCState (θ 0) k i) (fun k ↦ extractMPCInput (θ 0) k i) := by
  have hconst : ∀ i j, θ i = θ j :=
    (mem_consensusFeasibleSet_iff_const_of_connected hG).mp hcons
  refine distributedObjective_dmpcLocalCost_of_eq_packMPCStacked Q R xRef fun i ↦ ?_
  rw [hconst i 0]
  exact (packMPCStacked_extract (θ 0)).symm

/-- Closedness of `mpcLocalFeasibleSet` under continuous dynamics and closed state/input sets. -/
theorem isClosed_mpcLocalFeasibleSet {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {fBar : DroneState → DroneInput → DroneState}
    (hf : Continuous (fun p : DroneState × DroneInput ↦ fBar p.1 p.2)) (H : ℕ)
    (xInit : Fin N → DroneState) {XSet : Fin N → Set DroneState}
    {USet : Fin N → Set DroneInput} (hX : ∀ j, IsClosed (XSet j))
    (hU : ∀ j, IsClosed (USet j)) (dMin : ℝ) (i : Fin N) :
    IsClosed (mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i) := by
  have h1 : IsClosed
      {θ : MPCStackedVec N H | ∀ k : Fin H, extractMPCState θ k.succ i =
        fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)} := by
    have hset :
        {θ : MPCStackedVec N H | ∀ k : Fin H, extractMPCState θ k.succ i =
          fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)} =
          ⋂ k : Fin H, {θ | extractMPCState θ k.succ i =
            fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)} := by
      ext θ; simp
    rw [hset]
    refine isClosed_iInter fun k ↦ isClosed_eq ?_ ?_
    · exact continuous_extractMPCState continuous_id k.succ i
    · exact hf.comp ((continuous_extractMPCState continuous_id k.castSucc i).prodMk
        (continuous_extractMPCInput continuous_id k i))
  have h2 : IsClosed {θ : MPCStackedVec N H | extractMPCState θ 0 i = xInit i} :=
    isClosed_eq (continuous_extractMPCState continuous_id 0 i) continuous_const
  have h3a : IsClosed {θ : MPCStackedVec N H |
      ∀ k : Fin (H + 1), ∀ j : Fin N, extractMPCState θ k j ∈ XSet j} := by
    have hset :
        {θ : MPCStackedVec N H |
          ∀ k : Fin (H + 1), ∀ j : Fin N, extractMPCState θ k j ∈ XSet j} =
          ⋂ k : Fin (H + 1), ⋂ j : Fin N, (fun θ ↦ extractMPCState θ k j) ⁻¹' XSet j := by
      ext θ; simp
    rw [hset]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun j ↦
      (hX j).preimage (continuous_extractMPCState continuous_id k j)
  have h3b : IsClosed {θ : MPCStackedVec N H |
      ∀ k : Fin H, ∀ j : Fin N, extractMPCInput θ k j ∈ USet j} := by
    have hset :
        {θ : MPCStackedVec N H |
          ∀ k : Fin H, ∀ j : Fin N, extractMPCInput θ k j ∈ USet j} =
          ⋂ k : Fin H, ⋂ j : Fin N, (fun θ ↦ extractMPCInput θ k j) ⁻¹' USet j := by
      ext θ; simp
    rw [hset]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun j ↦
      (hU j).preimage (continuous_extractMPCInput continuous_id k j)
  have h4 : IsClosed {θ : MPCStackedVec N H |
      ∀ k : Fin (H + 1), ∀ j ∈ G.neighborFinset i,
        dMin ≤ ‖dronePos (extractMPCState θ k i) - dronePos (extractMPCState θ k j)‖} := by
    have hset :
        {θ : MPCStackedVec N H |
          ∀ k : Fin (H + 1), ∀ j ∈ G.neighborFinset i,
            dMin ≤ ‖dronePos (extractMPCState θ k i) - dronePos (extractMPCState θ k j)‖} =
          ⋂ k : Fin (H + 1), ⋂ j : Fin N, ⋂ _ : j ∈ G.neighborFinset i,
            {θ : MPCStackedVec N H |
              dMin ≤ ‖dronePos (extractMPCState θ k i) - dronePos (extractMPCState θ k j)‖} := by
      ext θ; simp
    rw [hset]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    refine isClosed_le continuous_const (Continuous.norm ?_)
    exact (continuous_dronePos (continuous_extractMPCState continuous_id k i)).sub
      (continuous_dronePos (continuous_extractMPCState continuous_id k j))
  have hEq : mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i =
      {θ | ∀ k : Fin H, extractMPCState θ k.succ i =
          fBar (extractMPCState θ k.castSucc i) (extractMPCInput θ k i)} ∩
        {θ | extractMPCState θ 0 i = xInit i} ∩
        ({θ | ∀ k : Fin (H + 1), ∀ j : Fin N, extractMPCState θ k j ∈ XSet j} ∩
          {θ | ∀ k : Fin H, ∀ j : Fin N, extractMPCInput θ k j ∈ USet j}) ∩
        {θ | ∀ k : Fin (H + 1), ∀ j ∈ G.neighborFinset i,
          dMin ≤ ‖dronePos (extractMPCState θ k i) - dronePos (extractMPCState θ k j)‖} := by
    ext θ
    simp only [mem_mpcLocalFeasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hEq]
  exact (((h1.inter h2).inter (h3a.inter h3b)).inter h4)

/-- Compactness of `mpcLocalFeasibleSet` under continuous dynamics and compact state/input sets
across all agents. -/
theorem isCompact_mpcLocalFeasibleSet {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {fBar : DroneState → DroneInput → DroneState}
    (hf : Continuous (fun p : DroneState × DroneInput ↦ fBar p.1 p.2)) (H : ℕ)
    (xInit : Fin N → DroneState) {XSet : Fin N → Set DroneState}
    {USet : Fin N → Set DroneInput} (hX : ∀ j, IsCompact (XSet j))
    (hU : ∀ j, IsCompact (USet j)) (dMin : ℝ) (i : Fin N) :
    IsCompact (mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i) := by
  have hClosed := isClosed_mpcLocalFeasibleSet G hf H xInit
    (fun j ↦ (hX j).isClosed) (fun j ↦ (hU j).isClosed) dMin i
  let KX : Set (Fin (H + 1) → Fin N → DroneState) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun j ↦ XSet j
  let KU : Set (Fin H → Fin N → DroneInput) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun j ↦ USet j
  have hKX : IsCompact KX := isCompact_univ_pi fun _ ↦ isCompact_univ_pi hX
  have hKU : IsCompact KU := isCompact_univ_pi fun _ ↦ isCompact_univ_pi hU
  have hK : IsCompact ((fun p : (Fin (H + 1) → Fin N → DroneState) ×
      (Fin H → Fin N → DroneInput) ↦ packMPCStacked p.1 p.2) '' (KX ×ˢ KU)) :=
    (hKX.prod hKU).image continuous_packMPCStacked
  refine hK.of_isClosed_subset hClosed fun θ hθ ↦ ?_
  have hmem := (mem_mpcLocalFeasibleSet_iff G fBar H xInit XSet USet dMin i θ).mp hθ
  refine ⟨(extractMPCState θ, extractMPCInput θ), ⟨?_, ?_⟩, packMPCStacked_extract θ⟩
  · intro k _ j _
    exact hmem.2.2.1.1 k j
  · intro k _ j _
    exact hmem.2.2.1.2 k j

/-- Existence of a local Consensus ADMM primal update minimizer `θ_next_i` for every penalty
`ρ : ℝ`, iterate `θ_cur`, and dual variable `lam_i`, whenever the local feasible set is compact
and nonempty. -/
theorem exists_isConsensusPrimalUpdate_dmpc {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {fBar : DroneState → DroneInput → DroneState}
    (hf : Continuous (fun p : DroneState × DroneInput ↦ fBar p.1 p.2)) (H : ℕ)
    (xInit : Fin N → DroneState) {XSet : Fin N → Set DroneState}
    {USet : Fin N → Set DroneInput} (hX : ∀ j, IsCompact (XSet j))
    (hU : ∀ j, IsCompact (USet j)) (dMin : ℝ) (Q : Matrix (Fin 12) (Fin 12) ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (xRef : Fin N → Fin H → DroneState) (ρ : ℝ) (i : Fin N)
    (hne : (mpcLocalFeasibleSet G fBar H xInit XSet USet dMin i).Nonempty)
    (θ_cur : Fin N → MPCStackedVec N H) (lam_i : MPCStackedVec N H) :
    ∃ θ_next_i, IsConsensusPrimalUpdate G (mpcLocalFeasibleSet G fBar H xInit XSet USet dMin)
      (dmpcLocalCost Q R H xRef) ρ i θ_cur lam_i θ_next_i := by
  have hCompact := isCompact_mpcLocalFeasibleSet G hf H xInit hX hU dMin i
  have hCont : Continuous (consensusPrimalObj G (dmpcLocalCost Q R H xRef) ρ i θ_cur lam_i) := by
    have hfun : consensusPrimalObj G (dmpcLocalCost Q R H xRef) ρ i θ_cur lam_i =
        fun z ↦ dmpcLocalCost Q R H xRef i z + ⟪lam_i, z⟫_ℝ +
          ρ * ∑ j ∈ G.neighborFinset i, ‖z - neighborMidpoint θ_cur i j‖ ^ 2 := by
      ext z
      exact consensusPrimalObj_apply G (dmpcLocalCost Q R H xRef) ρ i θ_cur lam_i z
    rw [hfun]
    fun_prop
  obtain ⟨θ_next_i, hmem, hmin⟩ := hCompact.exists_isMinOn hne hCont.continuousOn
  exact ⟨θ_next_i, (isConsensusPrimalUpdate_iff G).mpr ⟨hmem, hmin⟩⟩

/-- Joint intended-domain non-vacuity witness on a three-drone connected path graph `pathGraph3`
with horizon `H = 2`, unit RK4 step on `droneDoubleIntegrator 1 0`, positive-definite quadratic
weights, distinct separated initial positions, distinct nonzero references, compact closed-ball
state/input constraints, consensus-feasible collision-free trajectory existence, local compactness
and nonemptiness, and universal primal-update attainment. -/
theorem threeDrone_dmpc_intended_domain_witness :
    let fBar : DroneState → DroneInput → DroneState :=
      fun x u ↦ droneRK4Step (droneDoubleIntegrator 1 0) 1 x u
    let xInit : Fin 3 → DroneState := fun i ↦
      match i with
      | 0 => packDroneState 0 0 0 0
      | 1 => packDroneState (EuclideanSpace.single 0 2) 0 0 0
      | 2 => packDroneState (EuclideanSpace.single 0 4) 0 0 0
    let xRef : Fin 3 → Fin 2 → DroneState := fun i k ↦
      packDroneState (EuclideanSpace.single 0 (2 * (i : ℝ) + (k : ℝ) + 1)) 0 0 0
    let XSet : Fin 3 → Set DroneState := fun _ ↦ Metric.closedBall 0 10
    let USet : Fin 3 → Set DroneInput := fun _ ↦ Metric.closedBall 0 5
    let S := mpcLocalFeasibleSet pathGraph3 fBar 2 xInit XSet USet 1
    let g := dmpcLocalCost (1 : Matrix (Fin 12) (Fin 12) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ) 2 xRef
    (pathGraph3.Connected ∧ (0 : ℝ) < 1 ∧
        (1 : Matrix (Fin 12) (Fin 12) ℝ).PosSemidef ∧
        (1 : Matrix (Fin 4) (Fin 4) ℝ).PosDef) ∧
      (∃ θ : Fin 3 → MPCStackedVec 3 2,
        (∀ i, θ i ∈ S i) ∧ θ ∈ consensusFeasibleSet pathGraph3) ∧
      (∀ i : Fin 3, (S i).Nonempty ∧ IsCompact (S i)) ∧
      (∀ (θ_cur : Fin 3 → MPCStackedVec 3 2) (lam : MPCStackedVec 3 2) (i : Fin 3),
        ∃ θ_next_i, IsConsensusPrimalUpdate pathGraph3 S g 1 i θ_cur lam θ_next_i) := by
  intro fBar xInit xRef XSet USet S g
  have hf_cont : Continuous (fun p : DroneState × DroneInput ↦ fBar p.1 p.2) :=
    continuous_droneRK4Step (continuous_droneDoubleIntegrator 1 0) 1
  have hX_comp : ∀ j : Fin 3, IsCompact (XSet j) := fun _ ↦ isCompact_closedBall 0 10
  have hU_comp : ∀ j : Fin 3, IsCompact (USet j) := fun _ ↦ isCompact_closedBall 0 5
  have hsingle_norm : ∀ a : ℝ, ‖EuclideanSpace.single (0 : Fin 3) a‖ = |a| := fun a ↦ by
    have hsq : ‖EuclideanSpace.single (0 : Fin 3) a‖ ^ 2 = |a| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs]
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) a), abs_nonneg a]
  have h_eq : ∀ i : Fin 3, droneDoubleIntegrator 1 0 (xInit i) 0 = 0 := fun i ↦ by
    fin_cases i <;>
      simp [droneDoubleIntegrator_apply, xInit, droneVel_packDroneState,
        droneAngVel_packDroneState, droneThrust_zero, droneTorque_zero]
  have hfBar_eq : ∀ i : Fin 3, fBar (xInit i) 0 = xInit i := fun i ↦
    droneRK4Step_of_eq_zero (h_eq i) 1
  let xTraj : Fin 3 → Fin 3 → DroneState := fun _ i ↦ xInit i
  let uTraj : Fin 2 → Fin 3 → DroneInput := fun _ _ ↦ 0
  let θWit : Fin 3 → MPCStackedVec 3 2 := fun _ ↦ packMPCStacked xTraj uTraj
  have h_sep : ∀ i : Fin 3, ∀ j ∈ pathGraph3.neighborFinset i,
      (1 : ℝ) ≤ ‖dronePos (xInit i) - dronePos (xInit j)‖ := by
    intro i j hj
    fin_cases i <;> fin_cases j
    · exact absurd hj (by decide)
    · have hsub : dronePos (xInit 0) - dronePos (xInit 1) =
          EuclideanSpace.single (0 : Fin 3) (-2) := by
        ext c
        simp [xInit, dronePos_packDroneState, PiLp.single_apply]
        split_ifs <;> ring
      rw [hsub, hsingle_norm]
      norm_num
    · exact absurd hj (by decide)
    · have hsub : dronePos (xInit 1) - dronePos (xInit 0) =
          EuclideanSpace.single (0 : Fin 3) 2 := by
        ext c
        simp [xInit, dronePos_packDroneState]
      rw [hsub, hsingle_norm]
      norm_num
    · exact absurd hj (by decide)
    · have hsub : dronePos (xInit 1) - dronePos (xInit 2) =
          EuclideanSpace.single (0 : Fin 3) (-2) := by
        ext c
        simp [xInit, dronePos_packDroneState, PiLp.single_apply]
        split_ifs <;> ring
      rw [hsub, hsingle_norm]
      norm_num
    · exact absurd hj (by decide)
    · have hsub : dronePos (xInit 2) - dronePos (xInit 1) =
          EuclideanSpace.single (0 : Fin 3) 2 := by
        ext c
        simp [xInit, dronePos_packDroneState, PiLp.single_apply]
        split_ifs <;> ring
      rw [hsub, hsingle_norm]
      norm_num
    · exact absurd hj (by decide)
  have hx_mem : ∀ k : Fin 3, ∀ j : Fin 3, xTraj k j ∈ XSet j := fun k j ↦ by
    change dist (xInit j) 0 ≤ 10
    rw [dist_zero_right]
    fin_cases j
    · simp [xInit]
    · have hsq : ‖xInit 1‖ ^ 2 = 4 := by
        simp [xInit, norm_packDroneState_sq, hsingle_norm]
        norm_num
      nlinarith [norm_nonneg (xInit 1)]
    · have hsq : ‖xInit 2‖ ^ 2 = 16 := by
        simp [xInit, norm_packDroneState_sq, hsingle_norm]
        norm_num
      nlinarith [norm_nonneg (xInit 2)]
  have hu_mem : ∀ k : Fin 2, ∀ j : Fin 3, uTraj k j ∈ USet j := fun k j ↦ by
    change dist (0 : DroneInput) 0 ≤ 5
    norm_num
  have hθ_feas : ∀ i : Fin 3, θWit i ∈ S i := fun i ↦ by
    rw [mem_mpcLocalFeasibleSet_iff]
    simp only [θWit, extractMPCState_packMPCStacked, extractMPCInput_packMPCStacked, xTraj, uTraj]
    exact ⟨fun _ ↦ (hfBar_eq i).symm, trivial, ⟨hx_mem, hu_mem⟩, fun _ j hj ↦ h_sep i j hj⟩
  have hθ_cons : θWit ∈ consensusFeasibleSet pathGraph3 :=
    const_mem_consensusFeasibleSet pathGraph3 (packMPCStacked xTraj uTraj)
  have hS_ne_comp : ∀ i : Fin 3, (S i).Nonempty ∧ IsCompact (S i) := fun i ↦
    ⟨⟨θWit i, hθ_feas i⟩,
      isCompact_mpcLocalFeasibleSet pathGraph3 hf_cont 2 xInit hX_comp hU_comp 1 i⟩
  refine ⟨⟨pathGraph3_connected, zero_lt_one, Matrix.PosSemidef.one, Matrix.PosDef.one⟩,
    ⟨θWit, hθ_feas, hθ_cons⟩, hS_ne_comp, fun θ_cur lam i ↦ ?_⟩
  exact exists_isConsensusPrimalUpdate_dmpc pathGraph3 hf_cont 2 xInit hX_comp hU_comp 1
    (1 : Matrix (Fin 12) (Fin 12) ℝ) (1 : Matrix (Fin 4) (Fin 4) ℝ) xRef 1 i
    (hS_ne_comp i).1 θ_cur lam

end ConsensusADMMEmbedding

end Papers.arxiv_2410_03753
