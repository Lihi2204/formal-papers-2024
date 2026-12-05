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

public import Papers.arxiv_2409_10669.BaselinePolicy
public import Papers.arxiv_2409_10669.CrashClustering
public import Papers.arxiv_2409_10669.LaplaceRealism
public import Papers.arxiv_2409_10669.MatrixSketching
public import Papers.arxiv_2409_10669.SubspaceProjection

/-!
# Adversarial Trajectory Generation and End-to-End Realism Optimization

This module formalizes the multi-agent planar driving scenario setup, the `softmin` collision-loss
objective, constrained Projected Gradient Descent (PGD) optimization, objective-scale invariance,
and the unified end-to-end realism-to-safety theorems of Robert Dyro, Matthew Foutter, Ruolin Li,
Luigi Di Lillo, Edward Schmerling, Xilin Zhou, and Marco Pavone, *Realistic Extreme Behavior
Generation for Improved AV Testing* (`arXiv:2409.10669v1`):

1. **Planar driving trajectories and collision-free reference scenarios**
   (`sections/03_problem.tex`, Section III-A): `Trajectory`, the linear equivalence
   `Papers.arxiv_2409_10669.trajectoryMatrixEquiv` between `T`-step Bird's-Eye-View trajectories and
   `T × 2` real state matrices, `Papers.arxiv_2409_10669.IsCollisionFreeScenario`, and
   `Papers.arxiv_2409_10669.IsSeparatedScenario`.
2. **Pairwise trajectory separation and `softmin` collision objectives**
   (`sections/04_approach.tex`, Section IV-D, Equation (7)): instantaneous Euclidean step separation
   `Papers.arxiv_2409_10669.trajStepDist`, horizon extrema `Papers.arxiv_2409_10669.minTrajDist` and
   `maxTrajDist`, Boltzmann-weighted separation `softminTrajDist` and
   normalized log-sum-exp smooth minimum `softminLogSumExp`, sandwich bounds between
   `minTrajDist` and `maxTrajDist`, exact zero-temperature convergence of both smooth minima to
   `minTrajDist` as `β → +∞`, and the parameterized adversarial objective
   `Papers.arxiv_2409_10669.adversarialCollisionLoss`.
3. **Constrained realism optimization, PGD stationarity, and scale invariance**
   (`sections/04_approach.tex`, Section IV-E, Equation (8); `sections/09_discussion.tex`,
   Section VI-A): continuity and Weierstrass existence of optimal counterfactual parameters on
   `realismConstraintSet`, the PGD operator `realismPGDStep` and its
   exact variational-inequality fixed-point characterization, hard-constraint minimizer invariance
   under positive objective rescaling (`isMinOn_pos_mul_realismConstraintSet_iff`), and
   a concrete smooth convex witness showing soft quadratic-penalty minimizers shift under positive
   objective rescaling (`Papers.arxiv_2409_10669.exists_softPenalty_minimizer_scale_sensitive`).
4. **End-to-end unified pipeline theorems**: worst-case Laplace negative log-posterior and Gaussian
   risk-contour guarantees on `realismConstraintSet θStar (topCols U hk) r`
   (`Papers.arxiv_2409_10669.gaussianNegLogPosterior_sub_le_of_mem_realismConstraintSet_topCols`,
   `mem_gaussianRiskContour_of_mem_realismConstraintSet_topCols`), antitone spectral
   diagonalization of positive semidefinite sketched Hessians `psdSketchApprox`
   (`Papers.arxiv_2409_10669.exists_ordered_eigendecomp_psdSketchApprox`,
   `inner_psdSketchApprox_le_of_mem_realismConstraintSet_topCols`), and a concrete
   anisotropic `n = 3`, `k = 1`, `T = 3` multi-step planar driving scenario witness
   (`exists_endToEnd_counterfactual_av_scenario`) connecting nominal collision-free
   prediction, curvature-guided realistic counterfactual collision generation, pre-crash kinematics,
   and baseline emergency-braking activation.

## Main declarations

* `Papers.arxiv_2409_10669.Trajectory`, `Papers.arxiv_2409_10669.trajectoryMatrixEquiv`,
  `trajectoryMatrixEquiv_def`, `trajectoryMatrixEquiv_apply`,
  `trajectoryMatrixEquiv_symm_apply`: `T`-step planar trajectories and `ℝ^(T × 2)`
  matrix representation.
* `IsCollisionFreeScenario`, `isCollisionFreeScenario_def`,
  `isCollisionFreeScenario_iff`, `IsSeparatedScenario`,
  `isSeparatedScenario_def`, `isSeparatedScenario_iff`,
  `isCollisionFreeScenario_of_isSeparatedScenario`: collision-free and uniformly
  separated multi-agent reference scenarios.
* `trajStepDist`, `minTrajDist`, `maxTrajDist`,
  `minTrajDist_eq_zero_iff`: step-wise and horizon-extremal Euclidean separations.
* `Papers.arxiv_2409_10669.softminTrajDist`, `Papers.arxiv_2409_10669.softminLogSumExp`,
  `sum_exp_neg_mul_trajStepDist_pos`, `softminTrajDist_nonneg`,
  `softminTrajDist_bounds`, `softminLogSumExp_bounds`,
  `tendsto_softminLogSumExp_atTop`, `tendsto_softminTrajDist_atTop`,
  `adversarialCollisionLoss`: Boltzmann and log-sum-exp smooth-minimum collision
  objectives, sandwich bounds, and sharpness limits as `β → +∞`.
* `Papers.arxiv_2409_10669.continuousOn_adversarialCollisionLoss`,
  `exists_isMinOn_adversarialCollisionLoss`, `realismPGDStep`,
  `realismPGDStep_mem`, `realismPGDStep_eq_self_iff_variational`,
  `realismPGDStep_eq_self_of_isMinOn`: Weierstrass existence and PGD fixed-point
  optimality on `C_realism`.
* `Papers.arxiv_2409_10669.isMinOn_pos_mul_realismConstraintSet_iff`,
  `exists_softPenalty_minimizer_scale_sensitive`: hard-constraint scale invariance
  versus soft-penalty scale sensitivity (Section VI-A, Observation 1).
* `Papers.arxiv_2409_10669.gaussianNegLogPosterior_sub_le_of_mem_realismConstraintSet_topCols`,
  `Papers.arxiv_2409_10669.mem_gaussianRiskContour_of_mem_realismConstraintSet_topCols`,
  `Papers.arxiv_2409_10669.exists_ordered_eigendecomp_psdSketchApprox`,
  `Papers.arxiv_2409_10669.inner_psdSketchApprox_le_of_mem_realismConstraintSet_topCols`,
  `exists_endToEnd_counterfactual_av_scenario`: unified end-to-end pipeline theorems
  and concrete multi-step counterfactual AV collision witness.

## Source correspondence

* `sections/03_problem.tex`, lines 15–35 (Section III-A *Problem Setup* and Section III-B
  *Objectives*, `\label{fig:risk-contour}`): `Papers.arxiv_2409_10669.Trajectory`,
  `trajectoryMatrixEquiv`, `IsCollisionFreeScenario`,
  `IsSeparatedScenario`, `isCollisionFreeScenario_of_isSeparatedScenario`.
* `sections/04_approach.tex`, lines 83–95 (Section IV-D *Adversarial, Collision-inducing Objective*,
  Equation (7)): `Papers.arxiv_2409_10669.trajStepDist`, `Papers.arxiv_2409_10669.minTrajDist`,
  `Papers.arxiv_2409_10669.maxTrajDist`, `Papers.arxiv_2409_10669.minTrajDist_eq_zero_iff`,
  `Papers.arxiv_2409_10669.softminTrajDist`, `Papers.arxiv_2409_10669.softminLogSumExp`,
  `softminTrajDist_bounds`, `softminLogSumExp_bounds`,
  `tendsto_softminLogSumExp_atTop`, `tendsto_softminTrajDist_atTop`,
  `Papers.arxiv_2409_10669.adversarialCollisionLoss`.
* `sections/04_approach.tex`, lines 98–114 (Section IV-E *Optimization with Projection Feasibility
  Constraint*, Equation (8)): `Papers.arxiv_2409_10669.continuousOn_adversarialCollisionLoss`,
  `exists_isMinOn_adversarialCollisionLoss`, `realismPGDStep`,
  `realismPGDStep_mem`, `realismPGDStep_eq_self_iff_variational`,
  `Papers.arxiv_2409_10669.realismPGDStep_eq_self_of_isMinOn`,
  `Papers.arxiv_2409_10669.gaussianNegLogPosterior_sub_le_of_mem_realismConstraintSet_topCols`,
  `Papers.arxiv_2409_10669.mem_gaussianRiskContour_of_mem_realismConstraintSet_topCols`,
  `Papers.arxiv_2409_10669.exists_ordered_eigendecomp_psdSketchApprox`,
  `Papers.arxiv_2409_10669.exists_endToEnd_counterfactual_av_scenario`.
* `sections/09_discussion.tex`, lines 6–10 (Section VI-A *The choice of `r`*,
  `\label{sec:realism-discussion}`, Observation 1):
  `Papers.arxiv_2409_10669.isMinOn_pos_mul_realismConstraintSet_iff`,
  `Papers.arxiv_2409_10669.exists_softPenalty_minimizer_scale_sensitive`.
-/

public section

open Filter InnerProductSpace Set
open scoped Topology RealInnerProductSpace Gradient ContDiff Matrix

namespace Papers.arxiv_2409_10669

/-! ### 1. Driving scenario trajectories and collision-free reference setup -/

section ScenarioSetup

/-- Planar Bird's-Eye-View vehicle trajectory of horizon `T`, mapping each discrete time step
`t : Fin T` to a 2D Euclidean state `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Trajectory (T : ℕ) : Type :=
  Fin T → EuclideanSpace ℝ (Fin 2)

/-- Linear equivalence identifying a `T`-step planar trajectory `Trajectory T` with its `T × 2`
real state matrix `Matrix (Fin T) (Fin 2) ℝ`. -/
def trajectoryMatrixEquiv (T : ℕ) : Trajectory T ≃ₗ[ℝ] Matrix (Fin T) (Fin 2) ℝ where
  toFun X := Matrix.of fun t j ↦ X t j
  map_add' _ _ := by
    ext t j
    rfl
  map_smul' _ _ := by
    ext t j
    rfl
  invFun M t := WithLp.toLp 2 (M t)
  left_inv _ := by
    ext t j
    rfl
  right_inv _ := by
    ext t j
    rfl

/-- Definitional formula for `Optimization.trajectoryMatrixEquiv`. -/
theorem trajectoryMatrixEquiv_def (T : ℕ) (X : Trajectory T) :
    trajectoryMatrixEquiv T X = Matrix.of fun t j ↦ X t j := by
  rfl

@[simp, grind =]
theorem trajectoryMatrixEquiv_apply (T : ℕ) (X : Trajectory T) (t : Fin T) (j : Fin 2) :
    trajectoryMatrixEquiv T X t j = X t j := by
  rfl

@[simp, grind =]
theorem trajectoryMatrixEquiv_symm_apply (T : ℕ) (M : Matrix (Fin T) (Fin 2) ℝ)
    (t : Fin T) (j : Fin 2) :
    (trajectoryMatrixEquiv T).symm M t j = M t j := by
  rfl

/-- Predicate asserting that `N` reference vehicle trajectories `XRef : Fin N → Trajectory T`
experience no pairwise coincidence collision at any discrete time step `t : Fin T`. -/
def IsCollisionFreeScenario {N T : ℕ} (XRef : Fin N → Trajectory T) : Prop :=
  ∀ ⦃i j : Fin N⦄, i ≠ j → ∀ t : Fin T, XRef i t ≠ XRef j t

/-- Definitional formula for `Optimization.IsCollisionFreeScenario`. -/
theorem isCollisionFreeScenario_def {N T : ℕ} (XRef : Fin N → Trajectory T) :
    IsCollisionFreeScenario XRef =
      (∀ ⦃i j : Fin N⦄, i ≠ j → ∀ t : Fin T, XRef i t ≠ XRef j t) := by
  rfl

@[simp, grind =]
theorem isCollisionFreeScenario_iff {N T : ℕ} {XRef : Fin N → Trajectory T} :
    IsCollisionFreeScenario XRef ↔
      ∀ ⦃i j : Fin N⦄, i ≠ j → ∀ t : Fin T, XRef i t ≠ XRef j t := by
  rfl

/-- Predicate asserting that every distinct pair of vehicles in `XRef : Fin N → Trajectory T`
maintains Euclidean separation at least `dSafe` across all time steps `t : Fin T`. -/
def IsSeparatedScenario {N T : ℕ} (dSafe : ℝ) (XRef : Fin N → Trajectory T) : Prop :=
  ∀ ⦃i j : Fin N⦄, i ≠ j → ∀ t : Fin T, dSafe ≤ ‖XRef i t - XRef j t‖

/-- Definitional formula for `Optimization.IsSeparatedScenario`. -/
theorem isSeparatedScenario_def {N T : ℕ} (dSafe : ℝ) (XRef : Fin N → Trajectory T) :
    IsSeparatedScenario dSafe XRef =
      (∀ ⦃i j : Fin N⦄, i ≠ j → ∀ t : Fin T, dSafe ≤ ‖XRef i t - XRef j t‖) := by
  rfl

@[simp, grind =]
theorem isSeparatedScenario_iff {N T : ℕ} {dSafe : ℝ} {XRef : Fin N → Trajectory T} :
    IsSeparatedScenario dSafe XRef ↔
      ∀ ⦃i j : Fin N⦄, i ≠ j → ∀ t : Fin T, dSafe ≤ ‖XRef i t - XRef j t‖ := by
  rfl

/-- Any multi-agent scenario separated by a strictly positive safety margin `0 < dSafe` is
collision-free. -/
theorem isCollisionFreeScenario_of_isSeparatedScenario {N T : ℕ} {dSafe : ℝ}
    {XRef : Fin N → Trajectory T} (hd : 0 < dSafe) (hsep : IsSeparatedScenario dSafe XRef) :
    IsCollisionFreeScenario XRef := by
  intro i j hij t heq
  have hle := hsep hij t
  rw [heq, sub_self, norm_zero] at hle
  linarith

end ScenarioSetup

/-! ### 2. Pairwise trajectory separation and `softmin` collision objective -/

section CollisionObjective

/-- Instantaneous Euclidean separation `‖XAdv t - XTarget t‖` between two trajectories at time step
`t : Fin T`. -/
noncomputable def trajStepDist {T : ℕ} (XAdv XTarget : Trajectory T) (t : Fin T) : ℝ :=
  ‖XAdv t - XTarget t‖

/-- Definitional formula for `Optimization.trajStepDist`. -/
theorem trajStepDist_def {T : ℕ} (XAdv XTarget : Trajectory T) (t : Fin T) :
    trajStepDist XAdv XTarget t = ‖XAdv t - XTarget t‖ := by
  rfl

/-- Instantaneous trajectory separation is always nonnegative. -/
theorem trajStepDist_nonneg {T : ℕ} (XAdv XTarget : Trajectory T) (t : Fin T) :
    0 ≤ trajStepDist XAdv XTarget t := by
  rw [trajStepDist_def]
  exact norm_nonneg _

/-- Instantaneous trajectory separation is symmetric in its two trajectory arguments. -/
theorem trajStepDist_symm {T : ℕ} (XAdv XTarget : Trajectory T) (t : Fin T) :
    trajStepDist XAdv XTarget t = trajStepDist XTarget XAdv t := by
  rw [trajStepDist_def, trajStepDist_def]
  exact norm_sub_rev (XAdv t) (XTarget t)

@[simp, grind =]
theorem trajStepDist_self {T : ℕ} (X : Trajectory T) (t : Fin T) :
    trajStepDist X X t = 0 := by
  simp [trajStepDist_def]

/-- Instantaneous separation vanishes at step `t` if and only if the two trajectories coincide at
`t`. -/
@[simp, grind =]
theorem trajStepDist_eq_zero_iff {T : ℕ} {XAdv XTarget : Trajectory T} {t : Fin T} :
    trajStepDist XAdv XTarget t = 0 ↔ XAdv t = XTarget t := by
  rw [trajStepDist_def, norm_sub_eq_zero_iff]

/-- Minimum Euclidean separation between `XAdv` and `XTarget` over all `T` horizon steps
(`[NeZero T]`). -/
noncomputable def minTrajDist {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (trajStepDist XAdv XTarget)

/-- Definitional formula for `Optimization.minTrajDist`. -/
theorem minTrajDist_def {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) :
    minTrajDist XAdv XTarget =
      Finset.univ.inf' Finset.univ_nonempty (trajStepDist XAdv XTarget) := by
  rfl

/-- `minTrajDist` lower-bounds the instantaneous separation at every step `t : Fin T`. -/
theorem minTrajDist_le_trajStepDist {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) (t : Fin T) :
    minTrajDist XAdv XTarget ≤ trajStepDist XAdv XTarget t := by
  rw [minTrajDist_def]
  exact Finset.inf'_le _ (Finset.mem_univ t)

/-- Universal lower-bound characterization of `minTrajDist`. -/
theorem le_minTrajDist_iff {T : ℕ} [NeZero T] {c : ℝ} {XAdv XTarget : Trajectory T} :
    c ≤ minTrajDist XAdv XTarget ↔ ∀ t : Fin T, c ≤ trajStepDist XAdv XTarget t := by
  rw [minTrajDist_def, Finset.le_inf'_iff]
  simp

/-- Existence of a horizon step `t : Fin T` attaining `minTrajDist`. -/
theorem exists_trajStepDist_eq_minTrajDist {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) :
    ∃ t : Fin T, trajStepDist XAdv XTarget t = minTrajDist XAdv XTarget := by
  rw [minTrajDist_def]
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (trajStepDist XAdv XTarget)
  exact ⟨t, ht.symm⟩

/-- `minTrajDist` is always nonnegative. -/
theorem minTrajDist_nonneg {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) :
    0 ≤ minTrajDist XAdv XTarget :=
  le_minTrajDist_iff.mpr (trajStepDist_nonneg XAdv XTarget)

/-- `minTrajDist` is symmetric in its two trajectory arguments. -/
theorem minTrajDist_symm {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) :
    minTrajDist XAdv XTarget = minTrajDist XTarget XAdv := by
  simp only [minTrajDist_def, trajStepDist_symm XAdv XTarget]

@[simp, grind =]
theorem minTrajDist_self {T : ℕ} [NeZero T] (X : Trajectory T) :
    minTrajDist X X = 0 := by
  obtain ⟨t, ht⟩ := exists_trajStepDist_eq_minTrajDist X X
  rw [← ht, trajStepDist_self]

/-- Zero minimum horizon distance characterizes the existence of an exact collision step
`t : Fin T` where `XAdv t = XTarget t`. -/
theorem minTrajDist_eq_zero_iff {T : ℕ} [NeZero T] {XAdv XTarget : Trajectory T} :
    minTrajDist XAdv XTarget = 0 ↔ ∃ t : Fin T, XAdv t = XTarget t := by
  constructor
  · intro h0
    obtain ⟨t, ht⟩ := exists_trajStepDist_eq_minTrajDist XAdv XTarget
    exact ⟨t, trajStepDist_eq_zero_iff.mp (ht.trans h0)⟩
  · rintro ⟨t, ht⟩
    have hle : minTrajDist XAdv XTarget ≤ 0 := by
      have hstep : trajStepDist XAdv XTarget t = 0 := trajStepDist_eq_zero_iff.mpr ht
      exact (minTrajDist_le_trajStepDist XAdv XTarget t).trans_eq hstep
    exact le_antisymm hle (minTrajDist_nonneg XAdv XTarget)

/-- Maximum Euclidean separation between `XAdv` and `XTarget` over all `T` horizon steps
(`[NeZero T]`). -/
noncomputable def maxTrajDist {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (trajStepDist XAdv XTarget)

/-- Definitional formula for `Optimization.maxTrajDist`. -/
theorem maxTrajDist_def {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) :
    maxTrajDist XAdv XTarget =
      Finset.univ.sup' Finset.univ_nonempty (trajStepDist XAdv XTarget) := by
  rfl

/-- `maxTrajDist` upper-bounds the instantaneous separation at every step `t : Fin T`. -/
theorem trajStepDist_le_maxTrajDist {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) (t : Fin T) :
    trajStepDist XAdv XTarget t ≤ maxTrajDist XAdv XTarget := by
  rw [maxTrajDist_def]
  exact Finset.le_sup' (trajStepDist XAdv XTarget) (Finset.mem_univ t)

/-- `minTrajDist` never exceeds `maxTrajDist`. -/
theorem minTrajDist_le_maxTrajDist {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) :
    minTrajDist XAdv XTarget ≤ maxTrajDist XAdv XTarget :=
  (minTrajDist_le_trajStepDist XAdv XTarget 0).trans (trajStepDist_le_maxTrajDist XAdv XTarget 0)

/-- Boltzmann/Gibbs softmin-weighted trajectory separation at inverse temperature `β : ℝ`:
`(∑ t, exp(-β * d_t) * d_t) / (∑ t, exp(-β * d_t))`. -/
noncomputable def softminTrajDist {T : ℕ} (β : ℝ) (XAdv XTarget : Trajectory T) : ℝ :=
  (∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t) * trajStepDist XAdv XTarget t) /
    (∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t))

/-- Definitional formula for `Optimization.softminTrajDist`. -/
theorem softminTrajDist_def {T : ℕ} (β : ℝ) (XAdv XTarget : Trajectory T) :
    softminTrajDist β XAdv XTarget =
      (∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t) * trajStepDist XAdv XTarget t) /
        (∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t)) := by
  rfl

/-- Normalized log-sum-exp smooth minimum trajectory separation at inverse temperature `β : ℝ`:
`-(1 / β) * log ((∑ t, exp(-β * d_t)) / T)`. -/
noncomputable def softminLogSumExp {T : ℕ} (β : ℝ) (XAdv XTarget : Trajectory T) : ℝ :=
  -(1 / β) * Real.log ((∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t)) / (T : ℝ))

/-- Definitional formula for `Optimization.softminLogSumExp`. -/
theorem softminLogSumExp_def {T : ℕ} (β : ℝ) (XAdv XTarget : Trajectory T) :
    softminLogSumExp β XAdv XTarget =
      -(1 / β) *
        Real.log ((∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t)) / (T : ℝ)) := by
  rfl

/-- For `[NeZero T]`, the Boltzmann partition sum `∑ t : Fin T, exp (-β * d_t)` is strictly
positive for every `β : ℝ`. -/
theorem sum_exp_neg_mul_trajStepDist_pos {T : ℕ} [NeZero T] (β : ℝ)
    (XAdv XTarget : Trajectory T) :
    0 < ∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t) :=
  Finset.sum_pos (fun t _ ↦ Real.exp_pos (-β * trajStepDist XAdv XTarget t)) Finset.univ_nonempty

/-- `softminTrajDist` is nonnegative for every `β : ℝ`. -/
theorem softminTrajDist_nonneg {T : ℕ} (β : ℝ) (XAdv XTarget : Trajectory T) :
    0 ≤ softminTrajDist β XAdv XTarget := by
  rw [softminTrajDist_def]
  exact div_nonneg
    (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (Real.exp_pos _).le (trajStepDist_nonneg XAdv XTarget t))
    (Finset.sum_nonneg fun t _ ↦ (Real.exp_pos _).le)

/-- Convex-combination sandwich bounds for `softminTrajDist`: for `[NeZero T]` and any `β : ℝ`,
`softminTrajDist β XAdv XTarget` lies in `[minTrajDist XAdv XTarget, maxTrajDist XAdv XTarget]`. -/
theorem softminTrajDist_bounds {T : ℕ} [NeZero T] (β : ℝ) (XAdv XTarget : Trajectory T) :
    minTrajDist XAdv XTarget ≤ softminTrajDist β XAdv XTarget ∧
      softminTrajDist β XAdv XTarget ≤ maxTrajDist XAdv XTarget := by
  have hZ : 0 < ∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t) :=
    sum_exp_neg_mul_trajStepDist_pos β XAdv XTarget
  rw [softminTrajDist_def, le_div_iff₀ hZ, div_le_iff₀ hZ]
  constructor
  · rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (minTrajDist_le_trajStepDist XAdv XTarget t) (Real.exp_pos _).le
  · rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ ↦
      mul_le_mul_of_nonneg_left (trajStepDist_le_maxTrajDist XAdv XTarget t) (Real.exp_pos _).le

/-- Lower bound `minTrajDist ≤ softminTrajDist` under `[NeZero T]`. -/
theorem minTrajDist_le_softminTrajDist {T : ℕ} [NeZero T] (β : ℝ) (XAdv XTarget : Trajectory T) :
    minTrajDist XAdv XTarget ≤ softminTrajDist β XAdv XTarget :=
  (softminTrajDist_bounds β XAdv XTarget).1

/-- Upper bound `softminTrajDist ≤ maxTrajDist` under `[NeZero T]`. -/
theorem softminTrajDist_le_maxTrajDist {T : ℕ} [NeZero T] (β : ℝ) (XAdv XTarget : Trajectory T) :
    softminTrajDist β XAdv XTarget ≤ maxTrajDist XAdv XTarget :=
  (softminTrajDist_bounds β XAdv XTarget).2

/-- Sandwich bounds for the normalized log-sum-exp smooth minimum `softminLogSumExp`: for
`[NeZero T]` and `0 < β`, `softminLogSumExp β XAdv XTarget` lies in
`[minTrajDist XAdv XTarget, maxTrajDist XAdv XTarget]`. -/
theorem softminLogSumExp_bounds {T : ℕ} [NeZero T] {β : ℝ} (hβ : 0 < β)
    (XAdv XTarget : Trajectory T) :
    minTrajDist XAdv XTarget ≤ softminLogSumExp β XAdv XTarget ∧
      softminLogSumExp β XAdv XTarget ≤ maxTrajDist XAdv XTarget := by
  set m := minTrajDist XAdv XTarget
  set M := maxTrajDist XAdv XTarget
  set Z := ∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hZ_pos : 0 < Z := sum_exp_neg_mul_trajStepDist_pos β XAdv XTarget
  have hZ_upper : Z / (T : ℝ) ≤ Real.exp (-β * m) := by
    rw [div_le_iff₀ hT_pos]
    calc
      Z ≤ ∑ _t : Fin T, Real.exp (-β * m) := by
        refine Finset.sum_le_sum fun t _ ↦ Real.exp_le_exp.mpr ?_
        have hmt := minTrajDist_le_trajStepDist XAdv XTarget t
        nlinarith
      _ = Real.exp (-β * m) * (T : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hZ_lower : Real.exp (-β * M) ≤ Z / (T : ℝ) := by
    rw [le_div_iff₀ hT_pos]
    calc
      Real.exp (-β * M) * (T : ℝ) = ∑ _t : Fin T, Real.exp (-β * M) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ Z := by
        refine Finset.sum_le_sum fun t _ ↦ Real.exp_le_exp.mpr ?_
        have hMt := trajStepDist_le_maxTrajDist XAdv XTarget t
        nlinarith
  have hlog_upper : Real.log (Z / (T : ℝ)) ≤ -β * m := by
    have h := Real.log_le_log (div_pos hZ_pos hT_pos) hZ_upper
    rwa [Real.log_exp] at h
  have hlog_lower : -β * M ≤ Real.log (Z / (T : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hZ_lower
    rwa [Real.log_exp] at h
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
  rw [softminLogSumExp_def]
  constructor
  · have hmul : -(1 / β) * (-β * m) ≤ -(1 / β) * Real.log (Z / (T : ℝ)) := by nlinarith
    have hsimp : -(1 / β) * (-β * m) = m := by field_simp
    linarith
  · have hmul : -(1 / β) * Real.log (Z / (T : ℝ)) ≤ -(1 / β) * (-β * M) := by nlinarith
    have hsimp : -(1 / β) * (-β * M) = M := by field_simp
    linarith

/-- Quantitative upper bound
`softminLogSumExp β XAdv XTarget ≤ minTrajDist XAdv XTarget + log T / β` for `0 < β`. -/
theorem softminLogSumExp_le_minTrajDist_add {T : ℕ} [NeZero T] {β : ℝ} (hβ : 0 < β)
    (XAdv XTarget : Trajectory T) :
    softminLogSumExp β XAdv XTarget ≤ minTrajDist XAdv XTarget + Real.log (T : ℝ) / β := by
  set m := minTrajDist XAdv XTarget
  set Z := ∑ t : Fin T, Real.exp (-β * trajStepDist XAdv XTarget t)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  obtain ⟨t₀, ht₀⟩ := exists_trajStepDist_eq_minTrajDist XAdv XTarget
  have hexp_le_Z : Real.exp (-β * m) ≤ Z := by
    have ht₀_m : trajStepDist XAdv XTarget t₀ = m := ht₀
    rw [← ht₀_m]
    exact Finset.single_le_sum
      (f := fun t : Fin T ↦ Real.exp (-β * trajStepDist XAdv XTarget t))
      (fun t _ ↦ (Real.exp_pos _).le) (Finset.mem_univ t₀)
  have hdiv_le : Real.exp (-β * m) / (T : ℝ) ≤ Z / (T : ℝ) :=
    div_le_div_of_nonneg_right hexp_le_Z hT_pos.le
  have hlog_le : -β * m - Real.log (T : ℝ) ≤ Real.log (Z / (T : ℝ)) := by
    have h := Real.log_le_log (div_pos (Real.exp_pos _) hT_pos) hdiv_le
    rwa [Real.log_div (Real.exp_ne_zero _) hT_pos.ne', Real.log_exp] at h
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
  rw [softminLogSumExp_def]
  have hmul :
      -(1 / β) * Real.log (Z / (T : ℝ)) ≤ -(1 / β) * (-β * m - Real.log (T : ℝ)) := by
    nlinarith
  have hsimp : -(1 / β) * (-β * m - Real.log (T : ℝ)) = m + Real.log (T : ℝ) / β := by
    field_simp
    ring
  linarith

/-- **Zero-temperature sharpness of `softminLogSumExp`**: as `β → +∞`, `softminLogSumExp β`
converges to the exact horizon minimum separation `minTrajDist`. -/
theorem tendsto_softminLogSumExp_atTop {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) :
    Tendsto (fun β : ℝ ↦ softminLogSumExp β XAdv XTarget) atTop
      (𝓝 (minTrajDist XAdv XTarget)) := by
  set m := minTrajDist XAdv XTarget
  have hinv : Tendsto (fun β : ℝ ↦ β⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hupper_tendsto :
      Tendsto (fun β : ℝ ↦ m + Real.log (T : ℝ) * β⁻¹) atTop (𝓝 m) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (softminLogSumExp_bounds hβ XAdv XTarget).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simpa only [div_eq_mul_inv] using softminLogSumExp_le_minTrajDist_add hβ XAdv XTarget

/-- **Zero-temperature sharpness of `softminTrajDist`**: as `β → +∞`, the Boltzmann-weighted
`softminTrajDist β` converges to the exact horizon minimum separation `minTrajDist`. -/
theorem tendsto_softminTrajDist_atTop {T : ℕ} [NeZero T] (XAdv XTarget : Trajectory T) :
    Tendsto (fun β : ℝ ↦ softminTrajDist β XAdv XTarget) atTop
      (𝓝 (minTrajDist XAdv XTarget)) := by
  set d := trajStepDist XAdv XTarget
  set m := minTrajDist XAdv XTarget
  let w : Fin T → ℝ := fun t ↦ if d t = m then 1 else 0
  have hfactor : ∀ β : ℝ,
      softminTrajDist β XAdv XTarget =
        (∑ t : Fin T, Real.exp (-β * (d t - m)) * d t) /
          (∑ t : Fin T, Real.exp (-β * (d t - m))) := fun β ↦ by
    have hsplit : ∀ t : Fin T,
        Real.exp (-β * d t) = Real.exp (-β * m) * Real.exp (-β * (d t - m)) := fun t ↦ by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [softminTrajDist_def]
    have hnum :
        (∑ t : Fin T, Real.exp (-β * d t) * d t) =
          Real.exp (-β * m) * ∑ t : Fin T, Real.exp (-β * (d t - m)) * d t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hsplit t, mul_assoc]
    have hden :
        (∑ t : Fin T, Real.exp (-β * d t)) =
          Real.exp (-β * m) * ∑ t : Fin T, Real.exp (-β * (d t - m)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ hsplit t
    rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_ne_zero (-β * m))]
  have hterm : ∀ t : Fin T,
      Tendsto (fun β : ℝ ↦ Real.exp (-β * (d t - m))) atTop (𝓝 (w t)) := fun t ↦ by
    dsimp only [w]
    split_ifs with ht
    · have hconst : (fun β : ℝ ↦ Real.exp (-β * (d t - m))) = fun _ ↦ (1 : ℝ) := by
        funext β
        rw [ht, sub_self, mul_zero, Real.exp_zero]
      rw [hconst]
      exact tendsto_const_nhds
    · have hgt : 0 < d t - m :=
        sub_pos.mpr (lt_of_le_of_ne (minTrajDist_le_trajStepDist XAdv XTarget t) (Ne.symm ht))
      have hlin : Tendsto (fun β : ℝ ↦ -(β * (d t - m))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const hgt tendsto_id)
      have hexp := Real.tendsto_exp_atBot.comp hlin
      simpa only [Function.comp_def, neg_mul] using hexp
  have hden_tendsto :
      Tendsto (fun β : ℝ ↦ ∑ t : Fin T, Real.exp (-β * (d t - m))) atTop
        (𝓝 (∑ t : Fin T, w t)) :=
    tendsto_finsetSum Finset.univ fun t _ ↦ hterm t
  have hnum_tendsto :
      Tendsto (fun β : ℝ ↦ ∑ t : Fin T, Real.exp (-β * (d t - m)) * d t) atTop
        (𝓝 (∑ t : Fin T, w t * d t)) :=
    tendsto_finsetSum Finset.univ fun t _ ↦ (hterm t).mul tendsto_const_nhds
  obtain ⟨t₀, ht₀⟩ := exists_trajStepDist_eq_minTrajDist XAdv XTarget
  have hw_pos : 0 < ∑ t : Fin T, w t := by
    have h1 : (1 : ℝ) ≤ ∑ t : Fin T, w t := by
      have ht₀_val : w t₀ = 1 := by
        have ht₀_m : d t₀ = m := ht₀
        simp [w, ht₀_m]
      rw [← ht₀_val]
      exact Finset.single_le_sum
        (fun t _ ↦ by dsimp only [w]; split_ifs <;> positivity) (Finset.mem_univ t₀)
    linarith
  have hw_num : (∑ t : Fin T, w t * d t) = (∑ t : Fin T, w t) * m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [w]
    split_ifs with ht
    · rw [ht]
    · ring
  have hlim :
      Tendsto (fun β : ℝ ↦
        (∑ t : Fin T, Real.exp (-β * (d t - m)) * d t) /
          (∑ t : Fin T, Real.exp (-β * (d t - m))))
        atTop (𝓝 m) := by
    have hdiv := hnum_tendsto.div hden_tendsto hw_pos.ne'
    rwa [hw_num, mul_div_cancel_left₀ m hw_pos.ne'] at hdiv
  simpa only [← hfactor] using hlim

/-- Parameterized adversarial collision-inducing objective `f₀(θ)`, evaluating `softminTrajDist β`
between the behavior model prediction `fBhv θ xAdvInit XRef S` and a targeted reference trajectory
`XTarget`. -/
noncomputable def adversarialCollisionLoss {n N T : ℕ} {Scene : Type*} (β : ℝ)
    (fBhv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) →
      (Fin N → Trajectory T) → Scene → Trajectory T)
    (xAdvInit : EuclideanSpace ℝ (Fin 2)) (XRef : Fin N → Trajectory T) (S : Scene)
    (XTarget : Trajectory T) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  softminTrajDist β (fBhv θ xAdvInit XRef S) XTarget

/-- Definitional formula for `Optimization.adversarialCollisionLoss`. -/
theorem adversarialCollisionLoss_def {n N T : ℕ} {Scene : Type*} (β : ℝ)
    (fBhv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) →
      (Fin N → Trajectory T) → Scene → Trajectory T)
    (xAdvInit : EuclideanSpace ℝ (Fin 2)) (XRef : Fin N → Trajectory T) (S : Scene)
    (XTarget : Trajectory T) (θ : EuclideanSpace ℝ (Fin n)) :
    adversarialCollisionLoss β fBhv xAdvInit XRef S XTarget θ =
      softminTrajDist β (fBhv θ xAdvInit XRef S) XTarget := by
  rfl

/-- `adversarialCollisionLoss` is nonnegative at every parameter vector `θ`. -/
theorem adversarialCollisionLoss_nonneg {n N T : ℕ} {Scene : Type*} (β : ℝ)
    (fBhv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) →
      (Fin N → Trajectory T) → Scene → Trajectory T)
    (xAdvInit : EuclideanSpace ℝ (Fin 2)) (XRef : Fin N → Trajectory T) (S : Scene)
    (XTarget : Trajectory T) (θ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ adversarialCollisionLoss β fBhv xAdvInit XRef S XTarget θ := by
  rw [adversarialCollisionLoss_def]
  exact softminTrajDist_nonneg β (fBhv θ xAdvInit XRef S) XTarget

/-- Pointwise convergence of `adversarialCollisionLoss β` to the exact minimum predicted separation
`minTrajDist (fBhv θ xAdvInit XRef S) XTarget` as `β → +∞`. -/
theorem tendsto_adversarialCollisionLoss_atTop {n N T : ℕ} [NeZero T] {Scene : Type*}
    (fBhv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) →
      (Fin N → Trajectory T) → Scene → Trajectory T)
    (xAdvInit : EuclideanSpace ℝ (Fin 2)) (XRef : Fin N → Trajectory T) (S : Scene)
    (XTarget : Trajectory T) (θ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun β : ℝ ↦ adversarialCollisionLoss β fBhv xAdvInit XRef S XTarget θ) atTop
      (𝓝 (minTrajDist (fBhv θ xAdvInit XRef S) XTarget)) := by
  simpa only [adversarialCollisionLoss_def] using
    tendsto_softminTrajDist_atTop (fBhv θ xAdvInit XRef S) XTarget

end CollisionObjective

/-! ### 3. Constrained realism optimization, PGD stationarity, and objective scale invariance -/

section ConstrainedOptimization

/-- Continuity of `adversarialCollisionLoss` on `realismConstraintSet θStar P r` whenever
`[NeZero T]` and the behavior prediction map `θ ↦ fBhv θ xAdvInit XRef S` is continuous on
`realismConstraintSet θStar P r`. -/
theorem continuousOn_adversarialCollisionLoss {n k N T : ℕ} [NeZero T] {Scene : Type*}
    (β : ℝ)
    (fBhv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) →
      (Fin N → Trajectory T) → Scene → Trajectory T)
    (xAdvInit : EuclideanSpace ℝ (Fin 2)) (XRef : Fin N → Trajectory T) (S : Scene)
    (XTarget : Trajectory T) {θStar : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} {r : ℝ}
    (hCont : ContinuousOn (fun θ ↦ fBhv θ xAdvInit XRef S) (realismConstraintSet θStar P r)) :
    ContinuousOn (adversarialCollisionLoss β fBhv xAdvInit XRef S XTarget)
      (realismConstraintSet θStar P r) := by
  set C := realismConstraintSet θStar P r
  have hd_cont : ∀ t : Fin T,
      ContinuousOn (fun θ ↦ trajStepDist (fBhv θ xAdvInit XRef S) XTarget t) C := fun t ↦ by
    have ht : ContinuousOn (fun θ ↦ fBhv θ xAdvInit XRef S t) C :=
      (continuous_apply t).comp_continuousOn hCont
    have hsub : ContinuousOn (fun θ ↦ fBhv θ xAdvInit XRef S t - XTarget t) C :=
      ht.sub continuousOn_const
    have hnorm : ContinuousOn (fun θ ↦ ‖fBhv θ xAdvInit XRef S t - XTarget t‖) C :=
      hsub.norm
    simpa only [trajStepDist_def] using hnorm
  have hexp_cont : ∀ t : Fin T,
      ContinuousOn
        (fun θ ↦ Real.exp (-β * trajStepDist (fBhv θ xAdvInit XRef S) XTarget t)) C :=
    fun t ↦ Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hd_cont t))
  have hnum : ContinuousOn
      (fun θ ↦ ∑ t : Fin T,
        Real.exp (-β * trajStepDist (fBhv θ xAdvInit XRef S) XTarget t) *
          trajStepDist (fBhv θ xAdvInit XRef S) XTarget t) C :=
    continuousOn_finsetSum Finset.univ fun t _ ↦ (hexp_cont t).mul (hd_cont t)
  have hden : ContinuousOn
      (fun θ ↦ ∑ t : Fin T,
        Real.exp (-β * trajStepDist (fBhv θ xAdvInit XRef S) XTarget t)) C :=
    continuousOn_finsetSum Finset.univ fun t _ ↦ hexp_cont t
  have hdiv : ContinuousOn
      (fun θ ↦
        (∑ t : Fin T,
          Real.exp (-β * trajStepDist (fBhv θ xAdvInit XRef S) XTarget t) *
            trajStepDist (fBhv θ xAdvInit XRef S) XTarget t) /
        (∑ t : Fin T,
          Real.exp (-β * trajStepDist (fBhv θ xAdvInit XRef S) XTarget t))) C :=
    hnum.div hden fun θ _ ↦
      (sum_exp_neg_mul_trajStepDist_pos β (fBhv θ xAdvInit XRef S) XTarget).ne'
  have hfun :
      adversarialCollisionLoss β fBhv xAdvInit XRef S XTarget =
        fun θ ↦
          (∑ t : Fin T,
            Real.exp (-β * trajStepDist (fBhv θ xAdvInit XRef S) XTarget t) *
              trajStepDist (fBhv θ xAdvInit XRef S) XTarget t) /
          (∑ t : Fin T,
            Real.exp (-β * trajStepDist (fBhv θ xAdvInit XRef S) XTarget t)) := by
    funext θ
    rw [adversarialCollisionLoss_def, softminTrajDist_def]
  rw [hfun]
  exact hdiv

/-- **Weierstrass existence of an optimal realistic adversarial parameter**: for
`[NeZero T]` and `0 ≤ r`, if `θ ↦ fBhv θ xAdvInit XRef S` is continuous on
`realismConstraintSet θStar P r`, then `adversarialCollisionLoss` attains a global minimum on
`realismConstraintSet θStar P r`. -/
theorem exists_isMinOn_adversarialCollisionLoss {n k N T : ℕ} [NeZero T] {Scene : Type*}
    (β : ℝ)
    (fBhv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 2) →
      (Fin N → Trajectory T) → Scene → Trajectory T)
    (xAdvInit : EuclideanSpace ℝ (Fin 2)) (XRef : Fin N → Trajectory T) (S : Scene)
    (XTarget : Trajectory T) (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hCont : ContinuousOn (fun θ ↦ fBhv θ xAdvInit XRef S) (realismConstraintSet θStar P r)) :
    ∃ θOpt ∈ realismConstraintSet θStar P r,
      IsMinOn (adversarialCollisionLoss β fBhv xAdvInit XRef S XTarget)
        (realismConstraintSet θStar P r) θOpt :=
  (isCompact_realismConstraintSet θStar P r).exists_isMinOn
    (realismConstraintSet_nonempty θStar P hr)
    (continuousOn_adversarialCollisionLoss β fBhv xAdvInit XRef S XTarget hCont)

/-- Single Projected Gradient Descent (PGD) update on `realismConstraintSet θStar P r` with step
size `γ` and objective `f₀`: `realismProj θStar P r (θ - γ • gradient f₀ θ)`. -/
noncomputable def realismPGDStep {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r γ : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  realismProj θStar P r (θ - γ • gradient f₀ θ)

/-- Definitional formula for `Optimization.realismPGDStep`. -/
theorem realismPGDStep_def {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin k) ℝ) (r γ : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    realismPGDStep θStar P r γ f₀ θ = realismProj θStar P r (θ - γ • gradient f₀ θ) := by
  rfl

/-- Feasibility of `realismPGDStep`: when `Pᵀ * P = 1` and `0 ≤ r`, every PGD iterate belongs to
`realismConstraintSet θStar P r`. -/
theorem realismPGDStep_mem {n k : ℕ} (θStar : EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r : ℝ} (hr : 0 ≤ r)
    (γ : ℝ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    realismPGDStep θStar P r γ f₀ θ ∈ realismConstraintSet θStar P r := by
  rw [realismPGDStep_def]
  exact realismProj_mem θStar hP hr (θ - γ • gradient f₀ θ)

/-- **Variational-inequality characterization of PGD fixed points**: for `Pᵀ * P = 1`, `0 ≤ r`,
`0 < γ`, `θHat ∈ realismConstraintSet θStar P r`, and `DifferentiableAt ℝ f₀ θHat`, `θHat` is a
fixed point of `realismPGDStep` if and only if `0 ≤ fderiv ℝ f₀ θHat (θTilde - θHat)` for every
`θTilde ∈ realismConstraintSet θStar P r`. -/
theorem realismPGDStep_eq_self_iff_variational {n k : ℕ} {θStar θHat : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r γ : ℝ} (hr : 0 ≤ r) (hγ : 0 < γ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hθHat : θHat ∈ realismConstraintSet θStar P r)
    (hf₀ : DifferentiableAt ℝ f₀ θHat) :
    realismPGDStep θStar P r γ f₀ θHat = θHat ↔
      ∀ θTilde ∈ realismConstraintSet θStar P r, 0 ≤ fderiv ℝ f₀ θHat (θTilde - θHat) := by
  set y := θHat - γ • gradient f₀ θHat
  rw [realismPGDStep_def]
  constructor
  · intro hfix θTilde hθTilde
    have hvi := inner_sub_realismProj_nonpos hP hr y hθTilde
    rw [hfix] at hvi
    have hy : y - θHat = -(γ • gradient f₀ θHat) := by
      dsimp only [y]
      abel
    rw [hy, inner_neg_left, real_inner_smul_left, inner_gradient_sub_eq_fderiv hf₀ θTilde] at hvi
    nlinarith
  · intro hvar
    set z := realismProj θStar P r y
    have hz_mem : z ∈ realismConstraintSet θStar P r := realismProj_mem θStar hP hr y
    have hz_fderiv : 0 ≤ fderiv ℝ f₀ θHat (z - θHat) := hvar z hz_mem
    have hz_inner : 0 ≤ ⟪z - θHat, γ • gradient f₀ θHat⟫_ℝ := by
      rw [real_inner_comm, real_inner_smul_left, inner_gradient_sub_eq_fderiv hf₀ z]
      exact mul_nonneg hγ.le hz_fderiv
    have hsplit : z - y = (z - θHat) + (θHat - y) := by abel
    have hθy : θHat - y = γ • gradient f₀ θHat := by
      dsimp only [y]
      abel
    have hsq : ‖θHat - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, hθy]
      nlinarith [sq_nonneg ‖z - θHat‖, hz_inner]
    have hle : ‖θHat - y‖ ≤ ‖z - y‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact (eq_realismProj_of_norm_sub_le hP hr hθHat hle).symm

/-- Every differentiable constrained minimizer `IsMinOn f₀ (realismConstraintSet θStar P r) θHat`
is a stationary fixed point of `realismPGDStep` for any positive step size `0 < γ`. -/
theorem realismPGDStep_eq_self_of_isMinOn {n k : ℕ} {θStar θHat : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin k) ℝ} (hP : Pᵀ * P = 1) {r γ : ℝ} (hr : 0 ≤ r) (hγ : 0 < γ)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hθHat : θHat ∈ realismConstraintSet θStar P r)
    (hf₀ : DifferentiableAt ℝ f₀ θHat)
    (hMin : IsMinOn f₀ (realismConstraintSet θStar P r) θHat) :
    realismPGDStep θStar P r γ f₀ θHat = θHat := by
  rw [realismPGDStep_eq_self_iff_variational hP hr hγ hθHat hf₀]
  intro θTilde hθTilde
  set d := θTilde - θHat
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ θHat + t • d
  have hg : HasDerivAt g d 0 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • d) ((1 : ℝ) • d) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const d
    rw [one_smul] at hsmul
    exact hsmul.const_add θHat
  have hf_at : HasFDerivAt f₀ (fderiv ℝ f₀ θHat) (g 0) := by
    have hg0 : g 0 = θHat := by simp [g]
    rw [hg0]
    exact hf₀.hasFDerivAt
  have hderiv : HasDerivAt (f₀ ∘ g) (fderiv ℝ f₀ θHat d) 0 :=
    hf_at.comp_hasDerivAt 0 hg
  have hslope := hderiv.tendsto_slope_zero_right
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : θHat + t • d ∈ realismConstraintSet θStar P r := by
    have hconv : (1 - t) • θHat + t • θTilde = θHat + t • d := by
      dsimp only [d]
      rw [sub_smul, smul_sub, one_smul]
      abel
    rw [← hconv]
    exact convex_realismConstraintSet θStar P r hθHat hθTilde
      (by linarith [ht.2]) ht.1.le (by ring)
  have hge : 0 ≤ f₀ (θHat + t • d) - f₀ θHat := sub_nonneg.mpr (hMin hmem)
  simp only [Function.comp_apply, g, zero_add, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) hge

/-- **Hard-constraint objective scale invariance**: rescaling any objective `f₀` by `0 < α` leaves
the set of constrained minimizers on `realismConstraintSet θStar P r` unchanged. -/
theorem isMinOn_pos_mul_realismConstraintSet_iff {n k : ℕ}
    (θStar : EuclideanSpace ℝ (Fin n)) (P : Matrix (Fin n) (Fin k) ℝ) (r : ℝ)
    {α : ℝ} (hα : 0 < α) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (θHat : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun θ ↦ α * f₀ θ) (realismConstraintSet θStar P r) θHat ↔
      IsMinOn f₀ (realismConstraintSet θStar P r) θHat := by
  simp only [isMinOn_iff, mul_le_mul_iff_right₀ hα]

/-- **Soft-penalty scale sensitivity**: there exist a smooth convex objective
`f₀ : EuclideanSpace ℝ (Fin 2) → ℝ`, center `θStar`, penalty weight `0 < μ`, and positive scales
`0 < α₁ < α₂` whose soft-penalized objectives `θ ↦ αᵢ * f₀ θ + μ * ‖θ - θStar‖ ^ 2` have distinct
unique global minimizers `θ₁ ≠ θ₂`. -/
theorem exists_softPenalty_minimizer_scale_sensitive :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (θStar θ₁ θ₂ : EuclideanSpace ℝ (Fin 2))
      (μ α₁ α₂ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞ω) f₀ ∧
      ConvexOn ℝ Set.univ f₀ ∧
      0 < μ ∧ 0 < α₁ ∧ 0 < α₂ ∧ α₁ ≠ α₂ ∧
      IsMinOn (fun θ ↦ α₁ * f₀ θ + μ * ‖θ - θStar‖ ^ 2) Set.univ θ₁ ∧
      (∀ θ, IsMinOn (fun θ' ↦ α₁ * f₀ θ' + μ * ‖θ' - θStar‖ ^ 2) Set.univ θ → θ = θ₁) ∧
      IsMinOn (fun θ ↦ α₂ * f₀ θ + μ * ‖θ - θStar‖ ^ 2) Set.univ θ₂ ∧
      (∀ θ, IsMinOn (fun θ' ↦ α₂ * f₀ θ' + μ * ‖θ' - θStar‖ ^ 2) Set.univ θ → θ = θ₂) ∧
      θ₁ ≠ θ₂ := by
  let c : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := innerSL ℝ c
  let θ₁ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let θ₂ : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
  have hquad1 : ∀ θ : EuclideanSpace ℝ (Fin 2),
      (1 * f₀ θ + 1 * ‖θ - 0‖ ^ 2) - (1 * f₀ θ₁ + 1 * ‖θ₁ - 0‖ ^ 2) = ‖θ - θ₁‖ ^ 2 := fun θ ↦ by
    simp only [f₀, c, θ₁, innerSL_apply_apply, sub_zero, one_mul, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hquad2 : ∀ θ : EuclideanSpace ℝ (Fin 2),
      (2 * f₀ θ + 1 * ‖θ - 0‖ ^ 2) - (2 * f₀ θ₂ + 1 * ‖θ₂ - 0‖ ^ 2) = ‖θ - θ₂‖ ^ 2 := fun θ ↦ by
    simp only [f₀, c, θ₂, innerSL_apply_apply, sub_zero, one_mul, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨f₀, 0, θ₁, θ₂, 1, 1, 2, (innerSL ℝ c).contDiff,
    (innerSL ℝ c).toLinearMap.convexOn convex_univ,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMinOn_iff]
    intro θ _
    linarith [hquad1 θ, sq_nonneg ‖θ - θ₁‖]
  · intro θ hmin
    have hle : 1 * f₀ θ + 1 * ‖θ - 0‖ ^ 2 ≤ 1 * f₀ θ₁ + 1 * ‖θ₁ - 0‖ ^ 2 :=
      hmin (Set.mem_univ θ₁)
    have h0 : ‖θ - θ₁‖ ^ 2 = 0 := le_antisymm (by linarith [hquad1 θ]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rw [isMinOn_iff]
    intro θ _
    linarith [hquad2 θ, sq_nonneg ‖θ - θ₂‖]
  · intro θ hmin
    have hle : 2 * f₀ θ + 1 * ‖θ - 0‖ ^ 2 ≤ 2 * f₀ θ₂ + 1 * ‖θ₂ - 0‖ ^ 2 :=
      hmin (Set.mem_univ θ₂)
    have h0 : ‖θ - θ₂‖ ^ 2 = 0 := le_antisymm (by linarith [hquad2 θ]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro heq
    have h0 : θ₁ 0 = θ₂ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [θ₁, θ₂] at h0

end ConstrainedOptimization

/-! ### 4. End-to-end unified headline theorems -/

section EndToEndHeadline

/-- **Worst-case Gaussian negative log-posterior bound on `C_realism`**: when `H` is positive
definite with orthogonal spectral decomposition `H = U * Matrix.diagonal s * Uᵀ` (`Uᵀ * U = 1`,
`0 ≤ s i`, `Antitone s`), every parameter `θ ∈ realismConstraintSet θStar (topCols U hk) r`
(`0 ≤ r`) increases `gaussianNegLogPosterior θStar H` above its MAP mode value by at most
`(1 / 2) * tailSpectralBound s k * r ^ 2`. -/
theorem gaussianNegLogPosterior_sub_le_of_mem_realismConstraintSet_topCols {n k : ℕ}
    {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} {θStar θ : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hH_pd : H.PosDef) (hU : Uᵀ * U = 1) (hH_eq : H = U * Matrix.diagonal s * Uᵀ)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) (hk : k ≤ n) (hr : 0 ≤ r)
    (hθ : θ ∈ realismConstraintSet θStar (topCols U hk) r) :
    gaussianNegLogPosterior θStar H θ - gaussianNegLogPosterior θStar H θStar ≤
      (1 / 2 : ℝ) * tailSpectralBound s k * r ^ 2 := by
  rw [gaussianNegLogPosterior_eq_add_quad hH_pd θStar θ, add_sub_cancel_left]
  have hquad := inner_le_of_mem_realismConstraintSet_topCols hU hH_eq hs_nonneg hs_anti hk hr hθ
  linarith

/-- **Gaussian risk-contour inclusion of `C_realism`**: under `H.PosDef` and orthogonal antitone
spectral decomposition `H = U * Matrix.diagonal s * Uᵀ`, every parameter
`θ ∈ realismConstraintSet θStar (topCols U hk) r` (`0 ≤ r`) lies inside the Gaussian superlevel
risk-contour `densityEnvelope` at threshold
`p(θStar) * exp(-(1 / 2) * tailSpectralBound s k * r ^ 2)`. -/
theorem mem_gaussianRiskContour_of_mem_realismConstraintSet_topCols {n k : ℕ}
    {U H : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ} {θStar θ : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hH_pd : H.PosDef) (hU : Uᵀ * U = 1) (hH_eq : H = U * Matrix.diagonal s * Uᵀ)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_anti : Antitone s) (hk : k ≤ n) (hr : 0 ≤ r)
    (hθ : θ ∈ realismConstraintSet θStar (topCols U hk) r) :
    θ ∈ densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹)
      (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar *
        Real.exp (-(1 / 2 : ℝ) * tailSpectralBound s k * r ^ 2)) := by
  have hquad :
      (1 / 2 : ℝ) * ⟪θ - θStar, H.toEuclideanLin (θ - θStar)⟫_ℝ ≤
        (1 / 2 : ℝ) * tailSpectralBound s k * r ^ 2 := by
    have h := inner_le_of_mem_realismConstraintSet_topCols hU hH_eq hs_nonneg hs_anti hk hr hθ
    linarith
  have hmem := mem_densityEnvelope_multivariateGaussianPDFReal_inv_of_quad_le hH_pd θStar hquad
  have hexp :
      -((1 / 2 : ℝ) * tailSpectralBound s k * r ^ 2) =
        -(1 / 2 : ℝ) * tailSpectralBound s k * r ^ 2 := by
    ring
  rwa [hexp] at hmem

/-- **Ordered spectral diagonalization of sketched PSD Hessians**: for any factor matrices
`U_s : Matrix (Fin n) (Fin r_s) ℝ`, `V_s : Matrix (Fin r_s) (Fin r_s) ℝ`, and spectrum
`d : Fin r_s → ℝ`, the positive semidefinite sketch `psdSketchApprox U_s V_s d` admits an
orthogonal matrix `U : Matrix (Fin n) (Fin n) ℝ` (`Uᵀ * U = 1`) and a nonnegative antitone
spectrum `s : Fin n → ℝ` such that `psdSketchApprox U_s V_s d = U * Matrix.diagonal s * Uᵀ`. -/
theorem exists_ordered_eigendecomp_psdSketchApprox {n r_s : ℕ}
    (U_s : Matrix (Fin n) (Fin r_s) ℝ) (V_s : Matrix (Fin r_s) (Fin r_s) ℝ)
    (d : Fin r_s → ℝ) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
      Uᵀ * U = 1 ∧
      (∀ i : Fin n, 0 ≤ s i) ∧
      Antitone s ∧
      psdSketchApprox U_s V_s d = U * Matrix.diagonal s * Uᵀ := by
  obtain ⟨V, e, hVtV, _, hHs_eq⟩ := exists_symm_eigendecomp (isSymm_psdSketchApprox U_s V_s d)
  have hdiagPSD : (Matrix.diagonal e).PosSemidef := by
    have hconj : (Vᵀ * psdSketchApprox U_s V_s d * V).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_psdSketchApprox U_s V_s d).conjTranspose_mul_mul_same V
    have hsimp : Vᵀ * psdSketchApprox U_s V_s d * V = Matrix.diagonal e := by
      calc
        Vᵀ * psdSketchApprox U_s V_s d * V =
            (Vᵀ * V) * Matrix.diagonal e * (Vᵀ * V) := by
          rw [hHs_eq]
          simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal e := by
          rw [hVtV, Matrix.one_mul, Matrix.mul_one]
    rwa [hsimp] at hconj
  have he_nonneg : ∀ i : Fin n, 0 ≤ e i := Matrix.posSemidef_diagonal_iff.mp hdiagPSD
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc e
  let U : Matrix (Fin n) (Fin n) ℝ := V.submatrix id σ
  let s : Fin n → ℝ := e ∘ σ
  refine ⟨U, s, ?_, fun i ↦ he_nonneg (σ i), Tuple.antitone_sortDesc e, ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun hVtV (σ i)) (σ j)
    simpa [U, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using hij
  · rw [hHs_eq]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, U, s, Function.comp_apply, Matrix.submatrix_apply, id_eq,
      Matrix.transpose_apply]
    exact (Equiv.sum_comp σ (fun j ↦ V a j * e j * V b j)).symm

/-- Quadratic realism bound for sketched PSD Hessians: given an ordered eigendecomposition
`psdSketchApprox U_s V_s d = U * Matrix.diagonal s * Uᵀ` (as guaranteed by
`exists_ordered_eigendecomp_psdSketchApprox`), every parameter in
`realismConstraintSet θStar (topCols U hk) r` (`0 ≤ r`) satisfies
`⟪θ - θStar, H_s (θ - θStar)⟫_ℝ ≤ tailSpectralBound s k * r ^ 2`. -/
theorem inner_psdSketchApprox_le_of_mem_realismConstraintSet_topCols {n r_s k : ℕ}
    {U_s : Matrix (Fin n) (Fin r_s) ℝ} {V_s : Matrix (Fin r_s) (Fin r_s) ℝ}
    {d : Fin r_s → ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    {θStar θ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hU : Uᵀ * U = 1) (hs_nonneg : ∀ i : Fin n, 0 ≤ s i) (hs_anti : Antitone s)
    (hHs : psdSketchApprox U_s V_s d = U * Matrix.diagonal s * Uᵀ)
    (hk : k ≤ n) (hr : 0 ≤ r)
    (hθ : θ ∈ realismConstraintSet θStar (topCols U hk) r) :
    ⟪θ - θStar, (psdSketchApprox U_s V_s d).toEuclideanLin (θ - θStar)⟫_ℝ ≤
      tailSpectralBound s k * r ^ 2 :=
  inner_le_of_mem_realismConstraintSet_topCols hU hHs hs_nonneg hs_anti hk hr hθ

/-- **Concrete intended-domain end-to-end counterfactual AV scenario witness**: in a `3`-parameter,
`3`-step planar driving scenario (`n = 3`, `k = 1` removed top-curvature direction, `T = 3` steps,
`N = 1` target vehicle) with anisotropic positive-definite Laplace Hessian
`H = Matrix.diagonal ![100, 4, 1]`, `U = 1`, MAP mode `θStar = 0`, radius `r = 1`, and continuous
behavior model `fBhv`:
1. `H` is positive definite with orthogonal antitone spectral decomposition
   `H = U * Matrix.diagonal ![100, 4, 1] * Uᵀ`;
2. The nominal MAP prediction `fBhv θStar` is collision-free against the target trajectory `XRef 0`
   (`0 < minTrajDist (fBhv θStar xAdvInit XRef ()) (XRef 0)`);
3. There exists a counterfactual parameter `θAdv ∈ realismConstraintSet θStar (topCols U _) r`
   inducing an exact collision (`minTrajDist (fBhv θAdv xAdvInit XRef ()) (XRef 0) = 0`), remaining
   inside the Gaussian risk contour at `p(θStar) * exp(-2)` (governed by `s₁ = 4`, completely
   avoiding the high-curvature penalty `s₀ = 100`), with strictly positive pre-crash speed
   `0 < advSpeed vAdvPre` that activates `emergencyBrakeTrigger` on the baseline ego policy. -/
theorem exists_endToEnd_counterfactual_av_scenario :
    let s : Fin 3 → ℝ := ![100, 4, 1]
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal s
    let U : Matrix (Fin 3) (Fin 3) ℝ := 1
    let θStar : EuclideanSpace ℝ (Fin 3) := 0
    let r : ℝ := 1
    ∃ (xAdvInit : EuclideanSpace ℝ (Fin 2))
      (XRef : Fin 1 → Trajectory 3)
      (fBhv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) →
        (Fin 1 → Trajectory 3) → Unit → Trajectory 3)
      (θAdv : EuclideanSpace ℝ (Fin 3))
      (rCol dMin tMin : ℝ),
      H.PosDef ∧
      Uᵀ * U = 1 ∧
      H = U * Matrix.diagonal s * Uᵀ ∧
      Antitone s ∧
      0 < rCol ∧ 0 < dMin ∧ 0 < tMin ∧
      Continuous (fun θ ↦ fBhv θ xAdvInit XRef ()) ∧
      0 < minTrajDist (fBhv θStar xAdvInit XRef ()) (XRef 0) ∧
      θAdv ∈ realismConstraintSet θStar (topCols U (by decide : 1 ≤ 3)) r ∧
      minTrajDist (fBhv θAdv xAdvInit XRef ()) (XRef 0) = 0 ∧
      θAdv ∈ densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹)
        (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar * Real.exp (-2)) ∧
      0 < advSpeed
        (fBhv θAdv xAdvInit XRef () 2 - fBhv θAdv xAdvInit XRef () 1) ∧
      emergencyBrakeTrigger rCol dMin tMin
        (XRef 0 1) (XRef 0 2 - XRef 0 1)
        (fBhv θAdv xAdvInit XRef () 1)
        (fBhv θAdv xAdvInit XRef () 2 - fBhv θAdv xAdvInit XRef () 1) := by
  intro s H U θStar r
  let xAdvInit : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let XRef : Fin 1 → Trajectory 3 := fun _ t ↦ !₂[2 * (t : ℝ), 1]
  let fBhv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) →
      (Fin 1 → Trajectory 3) → Unit → Trajectory 3 :=
    fun θ xInit _ _ t ↦ xInit + !₂[(2 + θ 0) * (t : ℝ), (θ 1 + θ 2) * ((t : ℝ) / 2)]
  let θAdv : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  have hs_pos : ∀ i : Fin 3, 0 < s i := by
    intro i
    fin_cases i <;> norm_num [s]
  have hs_nonneg : ∀ i : Fin 3, 0 ≤ s i := fun i ↦ (hs_pos i).le
  have hs_anti : Antitone s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s]; norm_num
  have hH_pd : H.PosDef := Matrix.PosDef.diagonal hs_pos
  have hU : Uᵀ * U = 1 := by simp [U]
  have hH_eq : H = U * Matrix.diagonal s * Uᵀ := by simp [H, U]
  have hCont : Continuous (fun θ ↦ fBhv θ xAdvInit XRef ()) := by
    refine continuous_pi fun t ↦ ?_
    refine continuous_const.add ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · dsimp
      exact (continuous_const.add ((PiLp.continuous_apply 2 _ 0).comp continuous_id)).mul
        continuous_const
    · dsimp
      exact (((PiLp.continuous_apply 2 _ 1).comp continuous_id).add
        ((PiLp.continuous_apply 2 _ 2).comp continuous_id)).mul continuous_const
  have hNom_pos : 0 < minTrajDist (fBhv θStar xAdvInit XRef ()) (XRef 0) := by
    have hge : (1 : ℝ) ≤ minTrajDist (fBhv θStar xAdvInit XRef ()) (XRef 0) := by
      rw [le_minTrajDist_iff]
      intro t
      rw [trajStepDist_def]
      have hsq : (1 : ℝ) ^ 2 ≤ ‖fBhv θStar xAdvInit XRef () t - XRef 0 t‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [fBhv, θStar, xAdvInit, XRef]
      exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hsq
    linarith
  have hθAdv_mem : θAdv ∈ realismConstraintSet θStar (topCols U (by decide : 1 ≤ 3)) r := by
    rw [mem_realismConstraintSet_iff]
    refine ⟨?_, ?_⟩
    · have hsq : ‖θAdv - θStar‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [θAdv, θStar]
      have hnorm : ‖θAdv - θStar‖ ≤ 1 := by
        nlinarith [norm_nonneg (θAdv - θStar), hsq]
      simpa [r] using hnorm
    · ext i
      fin_cases i <;>
        simp [θAdv, θStar, U, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Matrix.one_apply]
  have hCol : minTrajDist (fBhv θAdv xAdvInit XRef ()) (XRef 0) = 0 := by
    rw [minTrajDist_eq_zero_iff]
    refine ⟨2, ?_⟩
    ext j
    fin_cases j <;> simp [fBhv, θAdv, xAdvInit, XRef]
  have hEnv :
      θAdv ∈ densityEnvelope (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹)
        (TauCeti.Probability.multivariateGaussianPDFReal θStar H⁻¹ θStar * Real.exp (-2)) := by
    have hmem := mem_gaussianRiskContour_of_mem_realismConstraintSet_topCols hH_pd hU hH_eq
      hs_nonneg hs_anti (by decide : 1 ≤ 3) (by norm_num [r] : 0 ≤ r) hθAdv_mem
    have htail : tailSpectralBound s 1 = 4 := by
      rw [tailSpectralBound_of_lt s (by decide : 1 < 3)]
      norm_num [s]
    have hexp : -(1 / 2 : ℝ) * tailSpectralBound s 1 * r ^ 2 = -2 := by
      rw [htail]
      norm_num [r]
    rwa [hexp] at hmem
  have hSpeed :
      0 < advSpeed (fBhv θAdv xAdvInit XRef () 2 - fBhv θAdv xAdvInit XRef () 1) := by
    set vAdv := fBhv θAdv xAdvInit XRef () 2 - fBhv θAdv xAdvInit XRef () 1
    have hv_ne : vAdv ≠ 0 := by
      intro hv0
      have h0 : vAdv 0 = 0 := by simp [hv0]
      have hv0_val : vAdv 0 = 2 := by
        simp [vAdv, fBhv, θAdv, xAdvInit]
        norm_num
      linarith
    exact lt_of_le_of_ne (advSpeed_nonneg vAdv)
      (Ne.symm (mt advSpeed_eq_zero_iff.mp hv_ne))
  have hBrake :
      emergencyBrakeTrigger (1 / 2) 1 2
        (XRef 0 1) (XRef 0 2 - XRef 0 1)
        (fBhv θAdv xAdvInit XRef () 1)
        (fBhv θAdv xAdvInit XRef () 2 - fBhv θAdv xAdvInit XRef () 1) := by
    rw [emergencyBrakeTrigger_iff]
    left
    have hsep1 :
        extrapSep (XRef 0 1) (XRef 0 2 - XRef 0 1)
          (fBhv θAdv xAdvInit XRef () 1)
          (fBhv θAdv xAdvInit XRef () 2 - fBhv θAdv xAdvInit XRef () 1) 1 = 0 := by
      rw [extrapSep_def, norm_eq_zero]
      ext j
      fin_cases j <;> simp [fBhv, θAdv, xAdvInit, XRef]
    have hmin_le :
        minExtrapDist (XRef 0 1) (XRef 0 2 - XRef 0 1)
          (fBhv θAdv xAdvInit XRef () 1)
          (fBhv θAdv xAdvInit XRef () 2 - fBhv θAdv xAdvInit XRef () 1) ≤ 0 := by
      simpa only [hsep1] using
        minExtrapDist_le_extrapSep (XRef 0 1) (XRef 0 2 - XRef 0 1)
          (fBhv θAdv xAdvInit XRef () 1)
          (fBhv θAdv xAdvInit XRef () 2 - fBhv θAdv xAdvInit XRef () 1)
          (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  exact ⟨xAdvInit, XRef, fBhv, θAdv, 1 / 2, 1, 2, hH_pd, hU, hH_eq, hs_anti,
    by norm_num, by norm_num, by norm_num, hCont, hNom_pos, hθAdv_mem, hCol, hEnv, hSpeed, hBrake⟩

end EndToEndHeadline

end Papers.arxiv_2409_10669
