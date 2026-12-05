module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, "Optimal control of discrete-time
nonlinear systems", arXiv:2411.01484, https://arxiv.org/abs/2411.01484. Original paper copyright
(c) 2025 Chuanzhi Lv, Xunmin Yin, Hongdan Li, and Huanshui Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Trajectory Reduction of Discrete-Time Nonlinear Optimal Control (`arXiv:2411.01484`, Section II)

This module formalizes Section II (*Problem Statement*) of Chuanzhi Lv, Xunmin Yin, Hongdan Li,
and Huanshui Zhang, *"Optimal control of discrete-time nonlinear systems"* (`arXiv:2411.01484`):

1. **Stacked and scalar control carriers**: Extraction `controlAt`, stacking `stackControls`,
   linear equivalence `stackControlLinearEquiv`, inner-product decomposition across horizon stages,
   and isometric identification `scalarToMultiControl` between scalar controls
   `EuclideanSpace ℝ (Fin (N + 1))` and single-channel multi-input controls
   `EuclideanSpace ℝ (Fin (N + 1) × Fin 1)`, with gradient and Hessian matrix transfer lemmas.
2. **Nonlinear state rollout**: Stage-indexed `stageTrajectory`,
   time-invariant `stateTrajectory`, and scalar-input `scalarTrajectory` built on
   `Dynamics.stateRollout`, explicit nested transition expansion, and strict causal dependence of
   $x_k$ on $(x_0, u_0, \dots, u_{k-1})$.
3. **OCP-to-OP reduction (`\label{OCP1_cost}`–`\label{OP1_cost}`, Remark 1, and Bolza form)**:
   Equivalence between constrained state-control minimization and unconstrained optimization of
   `reducedCost`, stage-indexed Bolza specialization `bolzaStageCost` separating running costs
   $\sum_{k=0}^{N-1} \ell_k(x_k, u_k)$ from terminal cost $\psi(x_N)$ with independence of $u_N$,
   and $C^r$ smoothness propagation (`ContDiff ℝ r`) to reduced objectives.

## Main declarations

* `Papers.arxiv_2411_01484.controlAt`, `Papers.arxiv_2411_01484.stackControls`,
  `Papers.arxiv_2411_01484.stackControlLinearEquiv`, `Papers.arxiv_2411_01484.controlSeq`,
  `Papers.arxiv_2411_01484.scalarControlSeq`, `Papers.arxiv_2411_01484.scalarToMultiControl`.
* `Papers.arxiv_2411_01484.gradient_comp_scalarToMultiControl`,
  `Papers.arxiv_2411_01484.hessianMatrix_comp_scalarToMultiControl`.
* `Papers.arxiv_2411_01484.stageTrajectory`, `Papers.arxiv_2411_01484.stateTrajectory`,
  `Papers.arxiv_2411_01484.scalarTrajectory`, `Papers.arxiv_2411_01484.IsOCPTrajectory`.
* `Papers.arxiv_2411_01484.ocpCost`, `Papers.arxiv_2411_01484.stageReducedCost`,
  `Papers.arxiv_2411_01484.reducedCost`, `Papers.arxiv_2411_01484.scalarReducedCost`,
  `Papers.arxiv_2411_01484.bolzaStageCost`.
* `Papers.arxiv_2411_01484.ocp_minimizer_iff_reducedCost_minimizer`,
  `Papers.arxiv_2411_01484.stageReducedCost_bolzaStageCost`,
  `Papers.arxiv_2411_01484.contDiff_stageReducedCost`,
  `Papers.arxiv_2411_01484.contDiff_reducedCost`,
  `Papers.arxiv_2411_01484.contDiff_scalarReducedCost`.

## Source correspondence

* `T-arXiv.tex`, Section II (lines 139–171):
  `\label{OCP1_cost}` (`ocpCost`), `\label{OCP1_sys}` (`IsOCPTrajectory`, `stateTrajectory`,
  `stageTrajectory`), line 146 Bolza specialization (`bolzaStageCost`,
  `stageReducedCost_bolzaStageCost`, `stageReducedCost_bolzaStageCost_congr`), lines 149–164 nested
  state expansion and causality (`stateTrajectory_one`, `stateTrajectory_two`,
  `stageTrajectory_congr_lt`, `stateTrajectory_congr_lt`), `\label{OP1_cost}` (`reducedCost`,
  `stageReducedCost`, `scalarReducedCost`), and Remark 1
  (`ocp_minimizer_iff_reducedCost_minimizer`).

## Formalization Notes

None in Section II.
-/

@[expose] public section

namespace Papers.arxiv_2411_01484

open PaperLib
open scoped BigOperators Gradient InnerProductSpace ContDiff

/-! ### 1. Stacked Multi-Input and Scalar Control Carriers -/

section ControlCarriers

/-- Extract the $m$-dimensional control vector $u_k \in \mathbb{R}^m$ at stage $k$ from the stacked
control vector $z = [u_0^\top, \dots, u_N^\top]^\top \in \mathbb{R}^{(N+1)m}$. -/
def controlAt {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun r ↦ z.ofLp (k, r)

theorem controlAt_def {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : Fin (N + 1)) :
    controlAt z k = WithLp.toLp 2 fun r ↦ z.ofLp (k, r) := rfl

@[simp, grind =]
lemma controlAt_ofLp {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : Fin (N + 1))
    (r : Fin m) : (controlAt z k).ofLp r = z.ofLp (k, r) := rfl

@[simp]
lemma controlAt_zero {N m : ℕ} (k : Fin (N + 1)) :
    controlAt (0 : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) k = 0 := by
  ext r; rfl

@[simp]
lemma controlAt_add {N m : ℕ} (z w : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : Fin (N + 1)) :
    controlAt (z + w) k = controlAt z k + controlAt w k := by
  ext r; rfl

@[simp]
lemma controlAt_sub {N m : ℕ} (z w : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : Fin (N + 1)) :
    controlAt (z - w) k = controlAt z k - controlAt w k := by
  ext r; rfl

@[simp]
lemma controlAt_smul {N m : ℕ} (c : ℝ) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (k : Fin (N + 1)) : controlAt (c • z) k = c • controlAt z k := by
  ext r; rfl

/-- Continuous linear stage-control projection $z \mapsto u_k$. -/
noncomputable def controlAtCLM (N m : ℕ) (k : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin (N + 1) × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ controlAt z k
      map_add' := fun z w ↦ controlAt_add z w k
      map_smul' := fun c z ↦ controlAt_smul c z k }

theorem controlAtCLM_def (N m : ℕ) (k : Fin (N + 1)) :
    (controlAtCLM N m k : EuclideanSpace ℝ (Fin (N + 1) × Fin m) → EuclideanSpace ℝ (Fin m)) =
      fun z ↦ controlAt z k := rfl

@[simp, grind =]
lemma controlAtCLM_apply {N m : ℕ} (k : Fin (N + 1))
    (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    controlAtCLM N m k z = controlAt z k := rfl

/-- Smoothness (`ContDiff ℝ r`) of stage control extraction $z \mapsto u_k$. -/
theorem contDiff_controlAt {N m : ℕ} {r : WithTop ℕ∞} (k : Fin (N + 1)) :
    ContDiff ℝ r (fun z : EuclideanSpace ℝ (Fin (N + 1) × Fin m) ↦ controlAt z k) :=
  (controlAtCLM N m k).contDiff

/-- Stack a finite-horizon control profile $u : \mathrm{Fin}\,(N + 1) \to \mathbb{R}^m$ into a
single vector $z = [u_0^\top, \dots, u_N^\top]^\top \in \mathbb{R}^{(N+1)m}$. -/
def stackControls {N m : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (N + 1) × Fin m) :=
  WithLp.toLp 2 fun p ↦ (u p.1).ofLp p.2

theorem stackControls_def {N m : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    stackControls u = WithLp.toLp 2 fun p ↦ (u p.1).ofLp p.2 := rfl

@[simp, grind =]
lemma stackControls_ofLp {N m : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    (k : Fin (N + 1)) (r : Fin m) :
    (stackControls u).ofLp (k, r) = (u k).ofLp r := rfl

@[simp, grind =]
lemma controlAt_stackControls {N m : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m))
    (k : Fin (N + 1)) : controlAt (stackControls u) k = u k := by
  ext r; rfl

@[simp, grind =]
lemma stackControls_controlAt {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stackControls (controlAt z) = z := by
  ext ⟨k, r⟩; rfl

/-- Linear equivalence between stage-indexed control profiles and stacked Euclidean controls. -/
def stackControlLinearEquiv (N m : ℕ) :
    (Fin (N + 1) → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1) × Fin m) where
  toFun := stackControls
  invFun := controlAt
  left_inv := fun u ↦ funext (controlAt_stackControls u)
  right_inv := stackControls_controlAt
  map_add' := fun _ _ ↦ by ext ⟨k, r⟩; rfl
  map_smul' := fun _ _ ↦ by ext ⟨k, r⟩; rfl

@[simp, grind =]
lemma stackControlLinearEquiv_apply {N m : ℕ} (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    stackControlLinearEquiv N m u = stackControls u := rfl

@[simp, grind =]
lemma stackControlLinearEquiv_symm_apply {N m : ℕ}
    (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    (stackControlLinearEquiv N m).symm z = controlAt z := rfl

/-- Stagewise decomposition of the Euclidean inner product on stacked controls. -/
theorem inner_eq_sum_inner_controlAt {N m : ℕ}
    (z w : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    ⟪z, w⟫_ℝ = ∑ k : Fin (N + 1), ⟪controlAt z k, controlAt w k⟫_ℝ := by
  simp only [PiLp.inner_apply, controlAt_ofLp, Fintype.sum_prod_type]

/-- Extend a stacked control vector $z$ by zero for time indices $k \ge N + 1$ so it can drive
`Dynamics.stateRollout`. -/
def controlSeq {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  if hk : k < N + 1 then controlAt z ⟨k, hk⟩ else 0

theorem controlSeq_def {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : ℕ) :
    controlSeq z k = if hk : k < N + 1 then controlAt z ⟨k, hk⟩ else 0 := rfl

@[simp, grind =]
lemma controlSeq_coe {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : Fin (N + 1)) :
    controlSeq z k.val = controlAt z k := by
  simp [controlSeq, k.isLt]

@[simp, grind =]
lemma controlSeq_of_lt {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) {k : ℕ}
    (hk : k < N + 1) : controlSeq z k = controlAt z ⟨k, hk⟩ := by
  simp [controlSeq, hk]

@[simp, grind =]
lemma controlSeq_of_le {N m : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) {k : ℕ}
    (hk : N + 1 ≤ k) : controlSeq z k = 0 := by
  simp [controlSeq, not_lt_of_ge hk]

/-- Extend a scalar control vector $z \in \mathbb{R}^{N+1}$ by zero for $k \ge N + 1$. -/
def scalarControlSeq {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1))) (k : ℕ) : ℝ :=
  if hk : k < N + 1 then z.ofLp ⟨k, hk⟩ else 0

theorem scalarControlSeq_def {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1))) (k : ℕ) :
    scalarControlSeq z k = if hk : k < N + 1 then z.ofLp ⟨k, hk⟩ else 0 := rfl

@[simp, grind =]
lemma scalarControlSeq_coe {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1))) (k : Fin (N + 1)) :
    scalarControlSeq z k.val = z.ofLp k := by
  simp [scalarControlSeq, k.isLt]

@[simp, grind =]
lemma scalarControlSeq_of_lt {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1))) {k : ℕ}
    (hk : k < N + 1) : scalarControlSeq z k = z.ofLp ⟨k, hk⟩ := by
  simp [scalarControlSeq, hk]

@[simp, grind =]
lemma scalarControlSeq_of_le {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1))) {k : ℕ}
    (hk : N + 1 ≤ k) : scalarControlSeq z k = 0 := by
  simp [scalarControlSeq, not_lt_of_ge hk]

/-- Canonical linear isometric equivalence between scalar controls
`EuclideanSpace ℝ (Fin (N + 1))` and single-input stacked controls
`EuclideanSpace ℝ (Fin (N + 1) × Fin 1)`. -/
noncomputable def scalarToMultiControl (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N + 1) × Fin 1) where
  toFun z := WithLp.toLp 2 fun p ↦ z.ofLp p.1
  invFun w := WithLp.toLp 2 fun k ↦ w.ofLp (k, 0)
  left_inv z := by ext k; rfl
  right_inv w := by
    ext ⟨k, r⟩
    fin_cases r
    rfl
  map_add' _ _ := by ext ⟨k, r⟩; rfl
  map_smul' _ _ := by ext ⟨k, r⟩; rfl
  norm_map' z := by
    simp only [EuclideanSpace.norm_eq, Fintype.sum_prod_type, Fin.sum_univ_one]
    rfl

@[simp, grind =]
lemma scalarToMultiControl_ofLp {N : ℕ} (z : EuclideanSpace ℝ (Fin (N + 1)))
    (k : Fin (N + 1)) (r : Fin 1) :
    (scalarToMultiControl N z).ofLp (k, r) = z.ofLp k := rfl

@[simp, grind =]
lemma scalarToMultiControl_symm_ofLp {N : ℕ} (w : EuclideanSpace ℝ (Fin (N + 1) × Fin 1))
    (k : Fin (N + 1)) :
    ((scalarToMultiControl N).symm w).ofLp k = w.ofLp (k, 0) := rfl

@[simp]
lemma scalarToMultiControl_single {N : ℕ} (k : Fin (N + 1)) (c : ℝ) :
    scalarToMultiControl N (EuclideanSpace.single k c) =
      EuclideanSpace.single (k, (0 : Fin 1)) c := by
  ext ⟨j, r⟩
  fin_cases r
  simp

/-- Gradient coordinate transfer along `scalarToMultiControl`. -/
theorem gradient_comp_scalarToMultiControl {N : ℕ}
    {f : EuclideanSpace ℝ (Fin (N + 1) × Fin 1) → ℝ} {z : EuclideanSpace ℝ (Fin (N + 1))}
    (hf : DifferentiableAt ℝ f (scalarToMultiControl N z)) :
    ∇ (f ∘ scalarToMultiControl N) z =
      (scalarToMultiControl N).symm (∇ f (scalarToMultiControl N z)) := by
  let L : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1) × Fin 1) :=
    (scalarToMultiControl N).toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : HasGradientAt f (∇ f (scalarToMultiControl N z)) (scalarToMultiControl N z) :=
    hf.hasGradientAt
  have h2 : HasFDerivAt (f ∘ L)
      ((InnerProductSpace.toDual ℝ _ (∇ f (scalarToMultiControl N z))).comp L) z :=
    h1.hasFDerivAt.comp z L.hasFDerivAt
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (f ∘ L) _ z
  refine h2.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
  rfl

/-- Coordinate Hessian matrix transfer along `scalarToMultiControl`. -/
theorem hessianMatrix_comp_scalarToMultiControl {N : ℕ}
    {f : EuclideanSpace ℝ (Fin (N + 1) × Fin 1) → ℝ} {z : EuclideanSpace ℝ (Fin (N + 1))}
    (hf : Differentiable ℝ f) (h2 : DifferentiableAt ℝ (fderiv ℝ f) (scalarToMultiControl N z))
    (i j : Fin (N + 1)) :
    Optimization.hessianMatrix (f ∘ scalarToMultiControl N) z i j =
      Optimization.hessianMatrix f (scalarToMultiControl N z) (i, 0) (j, 0) := by
  let L : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1) × Fin 1) :=
    (scalarToMultiControl N).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : (L : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1) × Fin 1)) =
      scalarToMultiControl N := rfl
  have hfd : fderiv ℝ (f ∘ L) = fun y ↦ (fderiv ℝ f (L y)).comp L := by
    ext y v
    rw [((hf (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv]
  rw [Optimization.hessianMatrix_apply, Optimization.hessianMatrix_apply]
  change fderiv ℝ (fderiv ℝ (f ∘ L)) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [hfd]
  let post : StrongDual ℝ (EuclideanSpace ℝ (Fin (N + 1) × Fin 1)) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) := L.precomp ℝ
  have hcomp : (fun y ↦ (fderiv ℝ f (L y)).comp L) = post ∘ (fderiv ℝ f ∘ L) := rfl
  have h2L : DifferentiableAt ℝ (fderiv ℝ f) (L z) := h2
  rw [hcomp, (post.hasFDerivAt.comp z (h2L.hasFDerivAt.comp z L.hasFDerivAt)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, post, ContinuousLinearMap.precomp_apply, hL,
    scalarToMultiControl_single]

end ControlCarriers

/-! ### 2. Nonlinear State Rollout, OCP Feasibility, and Reduced OP Objective -/

section RolloutAndObjective

/-- Stage-indexed discrete-time state trajectory $x_k(x_0, z)$ generated via
`Dynamics.stateRollout` from $x_0$ and stacked controls $z$. -/
def stageTrajectory {N n m : ℕ}
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun t x u ↦ if ht : t < N + 1 then F ⟨t, ht⟩ x u else x) x₀
    (controlSeq z) k

theorem stageTrajectory_def {N n m : ℕ}
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) (k : ℕ) :
    stageTrajectory F x₀ z k =
      Dynamics.stateRollout
        (fun t x u ↦ if ht : t < N + 1 then F ⟨t, ht⟩ x u else x) x₀ (controlSeq z) k := rfl

@[simp, grind =]
lemma stageTrajectory_zero {N n m : ℕ}
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stageTrajectory F x₀ z 0 = x₀ := rfl

@[simp, grind =]
lemma stageTrajectory_succ_coe {N n m : ℕ}
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (k : Fin (N + 1)) :
    stageTrajectory F x₀ z (k.val + 1) = F k (stageTrajectory F x₀ z k.val) (controlAt z k) := by
  rw [stageTrajectory_def, Dynamics.stateRollout_succ, dite_eq_left_of_eq_true (eq_true k.isLt),
    controlSeq_coe, ← stageTrajectory_def]

@[simp, grind =]
lemma stageTrajectory_succ_of_lt {N n m : ℕ}
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    {k : ℕ} (hk : k < N + 1) :
    stageTrajectory F x₀ z (k + 1) =
      F ⟨k, hk⟩ (stageTrajectory F x₀ z k) (controlAt z ⟨k, hk⟩) := by
  exact stageTrajectory_succ_coe F x₀ z ⟨k, hk⟩

/-- Strict causality of `stageTrajectory`: for $k \le N + 1$, $x_k$ depends only on controls
$u_0, \dots, u_{k-1}$. -/
theorem stageTrajectory_congr_lt {N n m : ℕ}
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {z₁ z₂ : EuclideanSpace ℝ (Fin (N + 1) × Fin m)}
    {k : ℕ} (hk : k ≤ N + 1)
    (hu : ∀ j : Fin (N + 1), j.val < k → controlAt z₁ j = controlAt z₂ j) :
    stageTrajectory F x₀ z₁ k = stageTrajectory F x₀ z₂ k := by
  apply Dynamics.stateRollout_congr_control
  intro t ht
  have ht' : t < N + 1 := lt_of_lt_of_le ht hk
  rw [controlSeq_of_lt z₁ ht', controlSeq_of_lt z₂ ht']
  exact hu ⟨t, ht'⟩ ht

/-- Time-invariant discrete-time state trajectory $x_{k+1} = F(x_k, u_k)$. -/
def stateTrajectory {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ x u ↦ F x u) x₀ (controlSeq z) k

theorem stateTrajectory_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (k : ℕ) :
    stateTrajectory F N x₀ z k = Dynamics.stateRollout (fun _ x u ↦ F x u) x₀ (controlSeq z) k :=
  rfl

@[simp, grind =]
lemma stateTrajectory_zero {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stateTrajectory F N x₀ z 0 = x₀ := rfl

@[simp, grind =]
lemma stateTrajectory_succ_coe {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (k : Fin (N + 1)) :
    stateTrajectory F N x₀ z (k.val + 1) = F (stateTrajectory F N x₀ z k.val) (controlAt z k) := by
  simp [stateTrajectory]

/-- Agreement of `stateTrajectory` with constant-stage `stageTrajectory` for all $k \le N + 1$. -/
theorem stateTrajectory_eq_stageTrajectory {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    {k : ℕ} (hk : k ≤ N + 1) :
    stateTrajectory F N x₀ z k = stageTrajectory (fun _ ↦ F) x₀ z k := by
  rw [stateTrajectory_def, stageTrajectory_def]
  apply Dynamics.stateRollout_congr _ (fun _ _ ↦ rfl)
  intro t ht
  have ht' : t < N + 1 := lt_of_lt_of_le ht hk
  funext x u
  simp [ht']

/-- Explicit one-step expansion $x_1 = F(x_0, u_0)$ (`T-arXiv.tex`, Eq. `(3)`). -/
theorem stateTrajectory_one {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stateTrajectory F N x₀ z 1 = F x₀ (controlAt z 0) := by
  simpa using stateTrajectory_succ_coe F N x₀ z 0

/-- Explicit two-step nested expansion $x_2 = F(F(x_0, u_0), u_1)$ (`T-arXiv.tex`, Eq. `(3)`). -/
theorem stateTrajectory_two {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {N : ℕ} (hN : 1 ≤ N) (x₀ : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stateTrajectory F N x₀ z 2 =
      F (F x₀ (controlAt z 0)) (controlAt z ⟨1, by omega⟩) := by
  have h2 := stateTrajectory_succ_coe F N x₀ z ⟨1, by omega⟩
  simpa [stateTrajectory_one] using h2

/-- Strict causality of `stateTrajectory`: $x_k$ depends only on $(x_0, u_0, \dots, u_{k-1})$. -/
theorem stateTrajectory_congr_lt {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) {z₁ z₂ : EuclideanSpace ℝ (Fin (N + 1) × Fin m)}
    {k : ℕ} (hk : k ≤ N + 1)
    (hu : ∀ j : Fin (N + 1), j.val < k → controlAt z₁ j = controlAt z₂ j) :
    stateTrajectory F N x₀ z₁ k = stateTrajectory F N x₀ z₂ k := by
  rw [stateTrajectory_eq_stageTrajectory F N x₀ z₁ hk,
    stateTrajectory_eq_stageTrajectory F N x₀ z₂ hk]
  exact stageTrajectory_congr_lt (fun _ ↦ F) x₀ hk hu

/-- Scalar-control discrete-time state trajectory $x_{k+1} = F(x_k, u_k)$ ($u_k \in \mathbb{R}$). -/
def scalarTrajectory {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1))) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ x u ↦ F x u) x₀ (scalarControlSeq z) k

theorem scalarTrajectory_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1))) (k : ℕ) :
    scalarTrajectory F N x₀ z k =
      Dynamics.stateRollout (fun _ x u ↦ F x u) x₀ (scalarControlSeq z) k := rfl

@[simp, grind =]
lemma scalarTrajectory_zero {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    scalarTrajectory F N x₀ z 0 = x₀ := rfl

@[simp, grind =]
lemma scalarTrajectory_succ_coe {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1)))
    (k : Fin (N + 1)) :
    scalarTrajectory F N x₀ z (k.val + 1) = F (scalarTrajectory F N x₀ z k.val) (z.ofLp k) := by
  simp [scalarTrajectory]

/-- Bridge expressing `scalarTrajectory` via `stateTrajectory` along `scalarToMultiControl`. -/
theorem scalarTrajectory_eq_stateTrajectory {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1)))
    {k : ℕ} (hk : k ≤ N + 1) :
    scalarTrajectory F N x₀ z k =
      stateTrajectory (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ F x (u.ofLp 0))
        N x₀ (scalarToMultiControl N z) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < N + 1 := Nat.lt_of_succ_le hk
    rw [scalarTrajectory_def, Dynamics.stateRollout_succ, stateTrajectory_def,
      Dynamics.stateRollout_succ]
    have hprev := ih (Nat.le_of_lt hk')
    rw [scalarTrajectory_def, stateTrajectory_def] at hprev
    rw [hprev, scalarControlSeq_of_lt z hk', controlSeq_of_lt _ hk', controlAt_ofLp,
      scalarToMultiControl_ofLp]

/-- Feasibility predicate for the constrained discrete-time nonlinear OCP:
$x_0 = \sigma$ and $x_{k+1} = F(x_k, u_k)$ for $k = 0, \dots, N$. -/
def IsOCPTrajectory {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (σ : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : Prop :=
  x 0 = σ ∧ ∀ k : Fin (N + 1), x (k.val + 1) = F (x k.val) (u k)

theorem isOCPTrajectory_def {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (σ : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    IsOCPTrajectory F N σ x u =
      (x 0 = σ ∧ ∀ k : Fin (N + 1), x (k.val + 1) = F (x k.val) (u k)) := rfl

@[simp, grind =]
lemma isOCPTrajectory_iff {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (σ : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    IsOCPTrajectory F N σ x u ↔
      x 0 = σ ∧ ∀ k : Fin (N + 1), x (k.val + 1) = F (x k.val) (u k) := Iff.rfl

/-- `stateTrajectory` satisfies `IsOCPTrajectory` for every stacked control $z$. -/
theorem isOCPTrajectory_stateTrajectory {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (σ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    IsOCPTrajectory F N σ (stateTrajectory F N σ z) (controlAt z) :=
  ⟨rfl, stateTrajectory_succ_coe F N σ z⟩

/-- Unique rollout characterization of `IsOCPTrajectory` on $0 \le k \le N + 1$. -/
theorem isOCPTrajectory_iff_eq_stateTrajectory {n m : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (σ : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    IsOCPTrajectory F N σ x u ↔
      ∀ k ≤ N + 1, x k = stateTrajectory F N σ (stackControls u) k := by
  simp only [isOCPTrajectory_iff, stateTrajectory_def,
    ← Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout (fun _ x v ↦ F x v) σ
      (controlSeq (stackControls u)) x (N + 1)]
  refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
  · simpa [hk] using h ⟨k, hk⟩
  · simpa using h k.val k.isLt

/-- Constrained Lagrange objective $J = \sum_{k=0}^N \Phi(x_k, u_k)$. -/
def ocpCost {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (N : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k : Fin (N + 1), Φ (x k.val) (u k)

theorem ocpCost_def {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (N : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    ocpCost Φ N x u = ∑ k : Fin (N + 1), Φ (x k.val) (u k) := rfl

@[simp, grind =]
lemma ocpCost_apply {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (N : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)) :
    ocpCost Φ N x u = ∑ k : Fin (N + 1), Φ (x k.val) (u k) := rfl

/-- Stage-indexed unconstrained reduced objective $J(x_0, z) = \sum_{k=0}^N \Phi_k(x_k, u_k)$. -/
def stageReducedCost {N n m : ℕ}
    (Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) : ℝ :=
  ∑ k : Fin (N + 1), Φ k (stageTrajectory F x₀ z k.val) (controlAt z k)

theorem stageReducedCost_def {N n m : ℕ}
    (Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stageReducedCost Φ F x₀ z =
      ∑ k : Fin (N + 1), Φ k (stageTrajectory F x₀ z k.val) (controlAt z k) := rfl

@[simp, grind =]
lemma stageReducedCost_apply {N n m : ℕ}
    (Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stageReducedCost Φ F x₀ z =
      ∑ k : Fin (N + 1), Φ k (stageTrajectory F x₀ z k.val) (controlAt z k) := rfl

/-- Time-invariant unconstrained reduced objective $J(x_0, z)$. -/
def reducedCost {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) : ℝ :=
  ∑ k : Fin (N + 1), Φ (stateTrajectory F N x₀ z k.val) (controlAt z k)

theorem reducedCost_def {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    reducedCost Φ F N x₀ z =
      ∑ k : Fin (N + 1), Φ (stateTrajectory F N x₀ z k.val) (controlAt z k) := rfl

/-- `reducedCost` agrees with constant-stage `stageReducedCost`. -/
theorem reducedCost_eq_stageReducedCost {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    reducedCost Φ F N x₀ z = stageReducedCost (fun _ ↦ Φ) (fun _ ↦ F) x₀ z := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stateTrajectory_eq_stageTrajectory F N x₀ z (Nat.le_of_lt k.isLt)]

/-- Scalar-control unconstrained reduced objective $J(x_0, z)$ for $u_k \in \mathbb{R}$. -/
def scalarReducedCost {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  ∑ k : Fin (N + 1), Φ (scalarTrajectory F N x₀ z k.val) (z.ofLp k)

theorem scalarReducedCost_def {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1))) :
    scalarReducedCost Φ F N x₀ z =
      ∑ k : Fin (N + 1), Φ (scalarTrajectory F N x₀ z k.val) (z.ofLp k) := rfl

/-- Expressing `scalarReducedCost` as `reducedCost` composed with `scalarToMultiControl`. -/
theorem scalarReducedCost_eq_reducedCost_comp {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    scalarReducedCost Φ F N x₀ =
      reducedCost (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ Φ x (u.ofLp 0))
        (fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ F x (u.ofLp 0)) N x₀ ∘
        scalarToMultiControl N := by
  ext z
  simp only [Function.comp_apply, scalarReducedCost_def, reducedCost_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [scalarTrajectory_eq_stateTrajectory F N x₀ z (Nat.le_of_lt k.isLt)]
  rfl

/-- Evaluation of `ocpCost` along any feasible `IsOCPTrajectory` equals `reducedCost`. -/
theorem ocpCost_eq_reducedCost {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {N : ℕ} {σ : EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {u : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} (hfeas : IsOCPTrajectory F N σ x u) :
    ocpCost Φ N x u = reducedCost Φ F N σ (stackControls u) := by
  have hx := (isOCPTrajectory_iff_eq_stateTrajectory F N σ x u).mp hfeas
  simp only [ocpCost_def, reducedCost_def, controlAt_stackControls]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hx k.val (Nat.le_of_lt k.isLt)]

/-- **Equivalence of OCP `(1)–(2)` and OP `(4)` (Remark 1)**: a feasible pair `(x*, u*)` minimizes
`ocpCost Φ N` over all trajectories satisfying `IsOCPTrajectory F N σ` if and only if
`stackControls u*` minimizes `reducedCost Φ F N σ` over `EuclideanSpace ℝ (Fin (N + 1) × Fin m)`. -/
theorem ocp_minimizer_iff_reducedCost_minimizer {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {N : ℕ} {σ : EuclideanSpace ℝ (Fin n)} {xStar : ℕ → EuclideanSpace ℝ (Fin n)}
    {uStar : Fin (N + 1) → EuclideanSpace ℝ (Fin m)} (hfeas : IsOCPTrajectory F N σ xStar uStar) :
    (∀ x u, IsOCPTrajectory F N σ x u → ocpCost Φ N xStar uStar ≤ ocpCost Φ N x u) ↔
      (∀ z : EuclideanSpace ℝ (Fin (N + 1) × Fin m),
        reducedCost Φ F N σ (stackControls uStar) ≤ reducedCost Φ F N σ z) := by
  rw [← ocpCost_eq_reducedCost Φ F hfeas]
  refine ⟨fun h z ↦ ?_, fun h x u hxu ↦ ?_⟩
  · have hz := h (stateTrajectory F N σ z) (controlAt z) (isOCPTrajectory_stateTrajectory F N σ z)
    rwa [ocpCost_eq_reducedCost Φ F (isOCPTrajectory_stateTrajectory F N σ z),
      stackControls_controlAt] at hz
  · rw [ocpCost_eq_reducedCost Φ F hxu]
    exact h (stackControls u)

/-- Bolza-to-Lagrange stage cost (`T-arXiv.tex`, line 146): running stage cost $\ell_k(x_k, u_k)$
for $0 \le k < N$ and terminal state cost $\psi(x_N)$ at $k = N$. -/
def bolzaStageCost {N n m : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if hk : k.val < N then ℓ ⟨k.val, hk⟩ x u else ψ x

theorem bolzaStageCost_def {N n m : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin (N + 1)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    bolzaStageCost ℓ ψ k x u = if hk : k.val < N then ℓ ⟨k.val, hk⟩ x u else ψ x := rfl

@[simp, grind =]
lemma bolzaStageCost_castSucc {N n m : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : Fin N) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    bolzaStageCost ℓ ψ k.castSucc x u = ℓ k x u := by
  simp [bolzaStageCost, k.isLt]

@[simp, grind =]
lemma bolzaStageCost_last {N n m : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    bolzaStageCost ℓ ψ (Fin.last N) x u = ψ x := by
  simp [bolzaStageCost]

/-- **Bolza form reduction (`T-arXiv.tex`, line 146)**: `stageReducedCost` with `bolzaStageCost`
equals $\sum_{k=0}^{N-1} \ell_k(x_k, u_k) + \psi(x_N)$. -/
theorem stageReducedCost_bolzaStageCost {N n m : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    stageReducedCost (bolzaStageCost ℓ ψ) F x₀ z =
      (∑ k : Fin N, ℓ k (stageTrajectory F x₀ z k.val) (controlAt z k.castSucc)) +
        ψ (stageTrajectory F x₀ z N) := by
  rw [stageReducedCost_def, Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc]

/-- In Bolza form, `stageReducedCost` is independent of the terminal control $u_N$. -/
theorem stageReducedCost_bolzaStageCost_congr {N n m : ℕ}
    (ℓ : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {z₁ z₂ : EuclideanSpace ℝ (Fin (N + 1) × Fin m)}
    (hu : ∀ k : Fin N, controlAt z₁ k.castSucc = controlAt z₂ k.castSucc) :
    stageReducedCost (bolzaStageCost ℓ ψ) F x₀ z₁ =
      stageReducedCost (bolzaStageCost ℓ ψ) F x₀ z₂ := by
  rw [stageReducedCost_bolzaStageCost, stageReducedCost_bolzaStageCost]
  have hx : ∀ k ≤ N, stageTrajectory F x₀ z₁ k = stageTrajectory F x₀ z₂ k := fun k hk ↦
    stageTrajectory_congr_lt F x₀ (by omega) fun j hj ↦ by
      have hjN : j.val < N := lt_of_lt_of_le hj hk
      have hjeq : j = (⟨j.val, hjN⟩ : Fin N).castSucc := by ext; rfl
      rw [hjeq]
      exact hu ⟨j.val, hjN⟩
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hx k.val (Nat.le_of_lt k.isLt), hu k]
  · rw [hx N le_rfl]

end RolloutAndObjective

/-! ### 3. Smoothness Propagation to Trajectories and Reduced Objectives -/

section Smoothness

/-- $C^r$ smoothness of `stageTrajectory F x₀ · k` for $k \le N + 1$ when each stage transition map
`Function.uncurry (F k)` is $C^r$. -/
theorem contDiff_stageTrajectory {N n m : ℕ} {r : WithTop ℕ∞}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ r (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ≤ N + 1) :
    ContDiff ℝ r (fun z : EuclideanSpace ℝ (Fin (N + 1) × Fin m) ↦ stageTrajectory F x₀ z k) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih =>
    have hk' : k < N + 1 := Nat.lt_of_succ_le hk
    have hstep : (fun z ↦ stageTrajectory F x₀ z (k + 1)) =
        (Function.uncurry (F ⟨k, hk'⟩)) ∘
          fun z ↦ (stageTrajectory F x₀ z k, controlAt z ⟨k, hk'⟩) := by
      funext z
      exact stageTrajectory_succ_of_lt F x₀ z hk'
    rw [hstep]
    exact (hF ⟨k, hk'⟩).comp ((ih (Nat.le_of_lt hk')).prodMk (contDiff_controlAt ⟨k, hk'⟩))

/-- $C^r$ smoothness of `stageReducedCost Φ F x₀` when all stage costs and transitions are $C^r$. -/
theorem contDiff_stageReducedCost {N n m : ℕ} {r : WithTop ℕ∞}
    {Φ : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)}
    (hΦ : ∀ k : Fin (N + 1), ContDiff ℝ r (Function.uncurry (Φ k)))
    (hF : ∀ k : Fin (N + 1), ContDiff ℝ r (Function.uncurry (F k)))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ r (stageReducedCost Φ F x₀) := by
  change ContDiff ℝ r fun z ↦ ∑ k : Fin (N + 1), Φ k (stageTrajectory F x₀ z k.val) (controlAt z k)
  exact ContDiff.sum fun k _ ↦ (hΦ k).comp
    ((contDiff_stageTrajectory hF x₀ (Nat.le_of_lt k.isLt)).prodMk (contDiff_controlAt k))

/-- $C^r$ smoothness of `reducedCost Φ F N x₀` when `Function.uncurry Φ` and `Function.uncurry F`
are $C^r$. -/
theorem contDiff_reducedCost {n m : ℕ} {r : WithTop ℕ∞}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ r (Function.uncurry Φ)) (hF : ContDiff ℝ r (Function.uncurry F))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ r (reducedCost Φ F N x₀) := by
  have heq : reducedCost Φ F N x₀ = stageReducedCost (fun _ ↦ Φ) (fun _ ↦ F) x₀ := by
    ext z; exact reducedCost_eq_stageReducedCost Φ F N x₀ z
  rw [heq]
  exact contDiff_stageReducedCost (fun _ ↦ hΦ) (fun _ ↦ hF) x₀

/-- $C^r$ smoothness of `scalarReducedCost Φ F N x₀` when `Function.uncurry Φ` and
`Function.uncurry F` are $C^r$. -/
theorem contDiff_scalarReducedCost {n : ℕ} {r : WithTop ℕ∞}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ r (Function.uncurry Φ)) (hF : ContDiff ℝ r (Function.uncurry F))
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ r (scalarReducedCost Φ F N x₀) := by
  rw [scalarReducedCost_eq_reducedCost_comp]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hpair : ContDiff ℝ r
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦ (p.1, proj0 p.2)) :=
    contDiff_fst.prodMk (proj0.contDiff.comp contDiff_snd)
  have hΦ' : ContDiff ℝ r
      (Function.uncurry fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ Φ x (u.ofLp 0)) :=
    hΦ.comp hpair
  have hF' : ContDiff ℝ r
      (Function.uncurry fun x (u : EuclideanSpace ℝ (Fin 1)) ↦ F x (u.ofLp 0)) :=
    hF.comp hpair
  exact (contDiff_reducedCost hΦ' hF' N x₀).comp (scalarToMultiControl N).contDiff

end Smoothness

end Papers.arxiv_2411_01484
