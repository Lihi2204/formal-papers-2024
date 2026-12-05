module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Statistics.HighDimensional.SparseRegression

/-!
# Parametric State-Space Models, Condensed Training, and Multi-Experiment Encoders

This module formalizes the discrete-time state-space model structures, constrained and condensed
training formulations, linear and positive linear state-space specializations, and multi-experiment
initial-state encoders from Section 2 of Alberto Bemporad, *"An L-BFGS-B approach for linear and
nonlinear system identification under $\ell_1$ and group-Lasso regularization"*
(`arXiv:2403.03827v3`). All proofs rely only on standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2403_03827`:

- `ResidualStateSpaceModel`, `ResidualStateSpaceModel.stepState`,
  `ResidualStateSpaceModel.readout`, `ResidualStateSpaceModel.stateTrajectory`,
  `ResidualStateSpaceModel.outputTrajectory`, `totalParamDim`, `totalParamDim_eq_expanded`.
- `IsFeasibleTrajectory`, `isFeasibleTrajectory_iff_eq_stateTrajectory`,
  `constrainedTrainingCost`, `condensedEmpiricalLoss`, `condensedTrainingCost`,
  `constrainedTrainingCost_eq_condensedTrainingCost_of_isFeasibleTrajectory`,
  `isMinOn_constrainedTrainingCost_iff_isMinOn_condensedTrainingCost`,
  `isMinOn_condensedTrainingCost_iff`.
- `LinearStateSpaceModel`, `LinearStateSpaceModel.toResidualModel`,
  `LinearStateSpaceModel.stateTrajectory_toResidualModel_eq_controlTrajectory`,
  `linearCondensedLoss`, `linearCondensedLoss_eq_condensedTrainingCost`,
  `LinearStateSpaceModel.IsPositiveLinearSystem`,
  `LinearStateSpaceModel.stateTrajectory_nonneg_of_isPositiveLinearSystem`,
  `LinearStateSpaceModel.outputTrajectory_nonneg_of_isPositiveLinearSystem`.
- `InitialStateEncoder`, `InitialStateEncoder.encode`, `multiExperimentEmpiricalLoss`,
  `encodedMultiExperimentEmpiricalLoss`, `encodedMultiExperimentEmpiricalLoss_zero_encoder`.

## Source correspondence

In `main.tex` (`arXiv:2403.03827v3`, Section 2):
- `\label{eq:model}` (lines 142–148, 169): `ResidualStateSpaceModel`,
  `ResidualStateSpaceModel.stepState`, `ResidualStateSpaceModel.readout`,
  `ResidualStateSpaceModel.stateTrajectory`, `ResidualStateSpaceModel.outputTrajectory`,
  `totalParamDim`, `totalParamDim_eq_expanded`.
- `\label{eq:training}`–`\label{eq:training-condensed}` (lines 156–185): `IsFeasibleTrajectory`,
  `isFeasibleTrajectory_iff_eq_stateTrajectory`, `constrainedTrainingCost`,
  `condensedEmpiricalLoss`, `condensedTrainingCost`,
  `constrainedTrainingCost_eq_condensedTrainingCost_of_isFeasibleTrajectory`,
  `isMinOn_constrainedTrainingCost_iff_isMinOn_condensedTrainingCost`,
  `isMinOn_condensedTrainingCost_iff`.
- `\label{eq:lin-sysid}` (Section 2.1.1, lines 188–201): `LinearStateSpaceModel`,
  `LinearStateSpaceModel.toResidualModel`,
  `LinearStateSpaceModel.stateTrajectory_toResidualModel_eq_controlTrajectory`,
  `linearCondensedLoss`, `linearCondensedLoss_eq_condensedTrainingCost`,
  `LinearStateSpaceModel.IsPositiveLinearSystem`,
  `LinearStateSpaceModel.stateTrajectory_nonneg_of_isPositiveLinearSystem`,
  `LinearStateSpaceModel.outputTrajectory_nonneg_of_isPositiveLinearSystem`.
- `\label{eq:x0-encoder}` (Section 2.2, lines 253–268): `InitialStateEncoder`,
  `InitialStateEncoder.encode`, `multiExperimentEmpiricalLoss`,
  `encodedMultiExperimentEmpiricalLoss`, `encodedMultiExperimentEmpiricalLoss_zero_encoder`.
-/

public section

namespace Papers.arxiv_2403_03827

open Matrix PaperLib

/-! ### Parametric state-space models in residual form -/

section ResidualStateSpaceModel

/-- Discrete-time parametric state-space model in residual form
$x_{k+1} = A x_k + B u_k + f_x(x_k, u_k; \theta_x)$,
$\hat{y}_k = C x_k + D u_k + f_y(x_k, u_k; \theta_y)$ with state dimension `nx`, input dimension
`nu`, output dimension `ny`, state-residual parameter dimension `nθx`, and output-residual
parameter dimension `nθy`. -/
@[ext]
structure ResidualStateSpaceModel (nx nu ny nθx nθy : ℕ) where
  /-- Linear state-transition matrix $A \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Matrix (Fin nx) (Fin nx) ℝ
  /-- Linear input-to-state matrix $B \in \mathbb{R}^{n_x \times n_u}$. -/
  B : Matrix (Fin nx) (Fin nu) ℝ
  /-- Linear state-to-output matrix $C \in \mathbb{R}^{n_y \times n_x}$. -/
  C : Matrix (Fin ny) (Fin nx) ℝ
  /-- Linear feedthrough matrix $D \in \mathbb{R}^{n_y \times n_u}$. -/
  D : Matrix (Fin ny) (Fin nu) ℝ
  /-- Nonlinear state-update residual map
  $f_x : \mathbb{R}^{n_x} \times \mathbb{R}^{n_u} \times \mathbb{R}^{n_{\theta x}} \to
  \mathbb{R}^{n_x}$. -/
  fx : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nθx → ℝ) → (Fin nx → ℝ)
  /-- Nonlinear output residual map
  $f_y : \mathbb{R}^{n_x} \times \mathbb{R}^{n_u} \times \mathbb{R}^{n_{\theta y}} \to
  \mathbb{R}^{n_y}$. -/
  fy : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nθy → ℝ) → (Fin ny → ℝ)
  /-- Parameter vector $\theta_x \in \mathbb{R}^{n_{\theta x}}$ of $f_x$. -/
  θx : Fin nθx → ℝ
  /-- Parameter vector $\theta_y \in \mathbb{R}^{n_{\theta y}}$ of $f_y$. -/
  θy : Fin nθy → ℝ

namespace ResidualStateSpaceModel

variable {nx nu ny nθx nθy : ℕ}

/-- One-step state transition $A x + B u + f_x(x, u; \theta_x)$ of a
`ResidualStateSpaceModel`. -/
def stepState (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin nx → ℝ :=
  M.A *ᵥ x + M.B *ᵥ u + M.fx x u M.θx

/-- Definitional expansion of `ResidualStateSpaceModel.stepState`. -/
theorem stepState_def (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    M.stepState x u = M.A *ᵥ x + M.B *ᵥ u + M.fx x u M.θx := by rfl

/-- Coordinatewise formula for `ResidualStateSpaceModel.stepState`. -/
@[simp, grind =]
lemma stepState_apply (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin nx) :
    M.stepState x u i = (M.A *ᵥ x) i + (M.B *ᵥ u) i + M.fx x u M.θx i := by rfl

/-- Output readout $\hat{y} = C x + D u + f_y(x, u; \theta_y)$ of a
`ResidualStateSpaceModel`. -/
def readout (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin ny → ℝ :=
  M.C *ᵥ x + M.D *ᵥ u + M.fy x u M.θy

/-- Definitional expansion of `ResidualStateSpaceModel.readout`. -/
theorem readout_def (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    M.readout x u = M.C *ᵥ x + M.D *ᵥ u + M.fy x u M.θy := by rfl

/-- Coordinatewise formula for `ResidualStateSpaceModel.readout`. -/
@[simp, grind =]
lemma readout_apply (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin ny) :
    M.readout x u i = (M.C *ᵥ x) i + (M.D *ᵥ u) i + M.fy x u M.θy i := by rfl

/-- Open-loop hidden-state trajectory $k \mapsto x_k$ of a `ResidualStateSpaceModel` from initial
state `x₀` under input sequence `u`, defined via `Dynamics.stateRollout`. -/
def stateTrajectory (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) : ℕ → Fin nx → ℝ :=
  Dynamics.stateRollout (fun _ ↦ M.stepState) x₀ u

/-- Definitional identity relating `ResidualStateSpaceModel.stateTrajectory` to
`Dynamics.stateRollout`. -/
theorem stateTrajectory_def (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    M.stateTrajectory x₀ u = Dynamics.stateRollout (fun _ ↦ M.stepState) x₀ u := by rfl

/-- Initial state of `ResidualStateSpaceModel.stateTrajectory` at sample instant `0`. -/
@[simp, grind =]
lemma stateTrajectory_zero (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    M.stateTrajectory x₀ u 0 = x₀ := by rfl

/-- One-step recursion for `ResidualStateSpaceModel.stateTrajectory`. -/
@[simp, grind =]
lemma stateTrajectory_succ (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    M.stateTrajectory x₀ u (k + 1) = M.stepState (M.stateTrajectory x₀ u k) (u k) := by rfl

/-- Strict input causality of `ResidualStateSpaceModel.stateTrajectory`: the state at sample
instant `k` depends only on inputs `u t` for `t < k`. -/
theorem stateTrajectory_congr_control (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) {u₁ u₂ : ℕ → Fin nu → ℝ} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) :
    M.stateTrajectory x₀ u₁ k = M.stateTrajectory x₀ u₂ k :=
  Dynamics.stateRollout_congr_control hu

/-- Open-loop simulated output sequence $k \mapsto \hat{y}_k$ of a `ResidualStateSpaceModel` from
initial state `x₀` under input sequence `u`, defined via `Dynamics.rolledOutOutput`. -/
def outputTrajectory (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) : ℕ → Fin ny → ℝ :=
  Dynamics.rolledOutOutput (fun _ ↦ M.readout) (fun _ ↦ M.stepState) x₀ u

/-- Definitional identity relating `ResidualStateSpaceModel.outputTrajectory` to
`Dynamics.rolledOutOutput`. -/
theorem outputTrajectory_def (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    M.outputTrajectory x₀ u =
      Dynamics.rolledOutOutput (fun _ ↦ M.readout) (fun _ ↦ M.stepState) x₀ u := by rfl

/-- Sample-wise readout formula for `ResidualStateSpaceModel.outputTrajectory`. -/
@[simp, grind =]
lemma outputTrajectory_apply (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    M.outputTrajectory x₀ u k = M.readout (M.stateTrajectory x₀ u k) (u k) := by rfl

/-- Causal congruence of `ResidualStateSpaceModel.outputTrajectory`: the simulated output at
sample instant `k` depends only on inputs `u t` for `t ≤ k`. -/
theorem outputTrajectory_congr_control (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin nx → ℝ) {u₁ u₂ : ℕ → Fin nu → ℝ} {k : ℕ}
    (hu : ∀ t ≤ k, u₁ t = u₂ t) :
    M.outputTrajectory x₀ u₁ k = M.outputTrajectory x₀ u₂ k :=
  Dynamics.rolledOutOutput_congr_control hu

end ResidualStateSpaceModel

/-- Total number of optimization variables $n = n_x + (n_x + n_u)(n_x + n_y) + n_{\theta x} +
n_{\theta y}$ collecting $x_0, A, B, C, D, \theta_x, \theta_y$. -/
def totalParamDim (nx nu ny nθx nθy : ℕ) : ℕ :=
  nx + (nx + nu) * (nx + ny) + nθx + nθy

/-- Definitional formula for `totalParamDim`. -/
theorem totalParamDim_def (nx nu ny nθx nθy : ℕ) :
    totalParamDim nx nu ny nθx nθy = nx + (nx + nu) * (nx + ny) + nθx + nθy := by rfl

/-- Expanded block-entry count for `totalParamDim`: the factor $(n_x + n_u)(n_x + n_y)$ equals
the sum of entry counts $n_x^2 + n_x n_u + n_y n_x + n_y n_u$ of $A, B, C, D$. -/
theorem totalParamDim_eq_expanded (nx nu ny nθx nθy : ℕ) :
    totalParamDim nx nu ny nθx nθy =
      nx + (nx * nx + nx * nu + ny * nx + ny * nu) + nθx + nθy := by
  rw [totalParamDim_def]
  ring

end ResidualStateSpaceModel

/-! ### Constrained and condensed system identification problems -/

section TrainingProblem

variable {Z : Type*} {nx nu ny nθx nθy : ℕ}

/-- Finite-horizon dynamic feasibility of a state sequence `x : ℕ → Fin nx → ℝ` for parameter
vector `z : Z` over horizon `N`: `x 0 = initStateOf z` and
`x (k + 1) = (modelOf z).stepState (x k) (u k)` for all `k` with `k + 1 < N`
($k = 0, \ldots, N - 2$). -/
def IsFeasibleTrajectory (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (N : ℕ)
    (z : Z) (x : ℕ → Fin nx → ℝ) : Prop :=
  x 0 = initStateOf z ∧ ∀ k, k + 1 < N → x (k + 1) = (modelOf z).stepState (x k) (u k)

/-- Characterization of `IsFeasibleTrajectory` by its initial condition and step dynamics. -/
@[simp, grind =]
theorem isFeasibleTrajectory_iff (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (N : ℕ)
    (z : Z) (x : ℕ → Fin nx → ℝ) :
    IsFeasibleTrajectory modelOf initStateOf u N z x ↔
      x 0 = initStateOf z ∧ ∀ k, k + 1 < N → x (k + 1) = (modelOf z).stepState (x k) (u k) := by
  rfl

/-- The open-loop rollout `(modelOf z).stateTrajectory (initStateOf z) u` satisfies the dynamic
constraints `IsFeasibleTrajectory` over any horizon `N`. -/
theorem isFeasibleTrajectory_stateTrajectory
    (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (N : ℕ) (z : Z) :
    IsFeasibleTrajectory modelOf initStateOf u N z
      ((modelOf z).stateTrajectory (initStateOf z) u) := by
  exact ⟨rfl, fun _ _ ↦ rfl⟩

/-- Every trajectory satisfying `IsFeasibleTrajectory` over horizon `N` coincides with the
open-loop state rollout `(modelOf z).stateTrajectory (initStateOf z) u` at all sample instants
`k < N`. -/
theorem eq_stateTrajectory_of_isFeasibleTrajectory
    {modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy}
    {initStateOf : Z → Fin nx → ℝ} {u : ℕ → Fin nu → ℝ} {N : ℕ}
    {z : Z} {x : ℕ → Fin nx → ℝ}
    (hx : IsFeasibleTrajectory modelOf initStateOf u N z x) {k : ℕ} (hk : k < N) :
    x k = (modelOf z).stateTrajectory (initStateOf z) u k :=
  Dynamics.eq_stateRollout_of_lt hx.1
    (fun t ht ↦ hx.2 t (by omega)) (by omega : k ≤ N - 1)

/-- For any positive data horizon `0 < N`, a state sequence `x` satisfies the finite-horizon
dynamic constraints `IsFeasibleTrajectory` if and only if it agrees with the open-loop rollout
`(modelOf z).stateTrajectory (initStateOf z) u` for all `k < N`. -/
theorem isFeasibleTrajectory_iff_eq_stateTrajectory
    (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) {N : ℕ} (hN : 0 < N)
    (z : Z) (x : ℕ → Fin nx → ℝ) :
    IsFeasibleTrajectory modelOf initStateOf u N z x ↔
      ∀ k < N, x k = (modelOf z).stateTrajectory (initStateOf z) u k := by
  have hroll :
      (x 0 = initStateOf z ∧
          ∀ k < N - 1, x (k + 1) = (modelOf z).stepState (x k) (u k)) ↔
        ∀ k ≤ N - 1, x k = (modelOf z).stateTrajectory (initStateOf z) u k :=
    Dynamics.isStateTrajectoryUpTo_iff_eq_stateRollout
      (fun _ ↦ (modelOf z).stepState) (initStateOf z) u x (N - 1)
  rw [isFeasibleTrajectory_iff]
  refine Iff.trans ?_ (Iff.trans hroll ?_)
  · refine and_congr_right' ⟨fun hstep k hk ↦ hstep k (by omega),
      fun hstep k hk ↦ hstep k (by omega)⟩
  · exact ⟨fun hle k hk ↦ hle k (by omega), fun hlt k hk ↦ hlt k (by omega)⟩

/-- Constrained training objective
$r(z) + \frac{1}{N} \sum_{k=0}^{N-1} \ell(y_k, C x_k + D u_k + f_y(x_k, u_k; \theta_y))$
evaluated on a parameter vector `z` and state sequence `x`. -/
noncomputable def constrainedTrainingCost (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ) (r : Z → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ)
    (z : Z) (x : ℕ → Fin nx → ℝ) : ℝ :=
  r z + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ℓ (y k) ((modelOf z).readout (x k) (u k))

/-- Evaluation formula for `constrainedTrainingCost`. -/
@[simp, grind =]
theorem constrainedTrainingCost_apply (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ) (r : Z → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ)
    (z : Z) (x : ℕ → Fin nx → ℝ) :
    constrainedTrainingCost modelOf ℓ r u y N z x =
      r z + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ℓ (y k) ((modelOf z).readout (x k) (u k)) := by
  rfl

/-- Condensed empirical simulation loss
$f(z) = \frac{1}{N} \sum_{k=0}^{N-1} \ell(y_k, \hat{y}_k(z))$ obtained by eliminating the
dependent states $x_1, \ldots, x_{N-1}$ via recursive state rollout from `initStateOf z`. -/
noncomputable def condensedEmpiricalLoss (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ) (z : Z) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
    ℓ (y k) ((modelOf z).outputTrajectory (initStateOf z) u k)

/-- Definitional expansion of `condensedEmpiricalLoss`. -/
@[grind =]
theorem condensedEmpiricalLoss_def (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ) (z : Z) :
    condensedEmpiricalLoss modelOf initStateOf ℓ u y N z =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ℓ (y k) ((modelOf z).outputTrajectory (initStateOf z) u k) := by rfl

/-- Condensed regularized training cost $f(z) + r(z)$ of the unconstrained NLP reformulation. -/
noncomputable def condensedTrainingCost (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ) (r : Z → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ) (z : Z) : ℝ :=
  condensedEmpiricalLoss modelOf initStateOf ℓ u y N z + r z

/-- Evaluation formula for `condensedTrainingCost`. -/
@[simp, grind =]
theorem condensedTrainingCost_apply (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ) (r : Z → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ) (z : Z) :
    condensedTrainingCost modelOf initStateOf ℓ r u y N z =
      condensedEmpiricalLoss modelOf initStateOf ℓ u y N z + r z := by rfl

/-- On any dynamically feasible trajectory `(z, x)`, the constrained training objective
`constrainedTrainingCost` equals the condensed objective `condensedTrainingCost`. -/
theorem constrainedTrainingCost_eq_condensedTrainingCost_of_isFeasibleTrajectory
    {modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy}
    {initStateOf : Z → Fin nx → ℝ} {ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ} {r : Z → ℝ}
    {u : ℕ → Fin nu → ℝ} {y : ℕ → Fin ny → ℝ} {N : ℕ}
    {z : Z} {x : ℕ → Fin nx → ℝ}
    (hx : IsFeasibleTrajectory modelOf initStateOf u N z x) :
    constrainedTrainingCost modelOf ℓ r u y N z x =
      condensedTrainingCost modelOf initStateOf ℓ r u y N z := by
  rw [constrainedTrainingCost_apply, condensedTrainingCost_apply, condensedEmpiricalLoss_def,
    add_comm]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [ResidualStateSpaceModel.outputTrajectory_apply,
    eq_stateTrajectory_of_isFeasibleTrajectory hx hk]

/-- **Constrained-to-condensed global minimizer equivalence**: a pair `p = (z, x)` is a feasible
minimizer of `constrainedTrainingCost` over the set of dynamically feasible trajectories if and
only if `x` is dynamically feasible for `z` and `z` is a global minimizer of
`condensedTrainingCost` on `Set.univ`. -/
theorem isMinOn_constrainedTrainingCost_iff_isMinOn_condensedTrainingCost
    (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ) (r : Z → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ)
    (p : Z × (ℕ → Fin nx → ℝ)) :
    (p ∈ {q : Z × (ℕ → Fin nx → ℝ) | IsFeasibleTrajectory modelOf initStateOf u N q.1 q.2} ∧
      IsMinOn (fun q : Z × (ℕ → Fin nx → ℝ) ↦
        constrainedTrainingCost modelOf ℓ r u y N q.1 q.2)
        {q | IsFeasibleTrajectory modelOf initStateOf u N q.1 q.2} p) ↔
      (IsFeasibleTrajectory modelOf initStateOf u N p.1 p.2 ∧
        IsMinOn (condensedTrainingCost modelOf initStateOf ℓ r u y N) Set.univ p.1) := by
  refine and_congr_right fun hp ↦ ⟨fun hmin z' _ ↦ ?_, fun hmin q hq ↦ ?_⟩
  · have hq : (z', (modelOf z').stateTrajectory (initStateOf z') u) ∈
        {q : Z × (ℕ → Fin nx → ℝ) | IsFeasibleTrajectory modelOf initStateOf u N q.1 q.2} :=
      isFeasibleTrajectory_stateTrajectory modelOf initStateOf u N z'
    have hle : constrainedTrainingCost modelOf ℓ r u y N p.1 p.2 ≤
        constrainedTrainingCost modelOf ℓ r u y N z'
          ((modelOf z').stateTrajectory (initStateOf z') u) := hmin hq
    rwa [constrainedTrainingCost_eq_condensedTrainingCost_of_isFeasibleTrajectory hp,
      constrainedTrainingCost_eq_condensedTrainingCost_of_isFeasibleTrajectory hq] at hle
  · change constrainedTrainingCost modelOf ℓ r u y N p.1 p.2 ≤
      constrainedTrainingCost modelOf ℓ r u y N q.1 q.2
    rw [constrainedTrainingCost_eq_condensedTrainingCost_of_isFeasibleTrajectory hp,
      constrainedTrainingCost_eq_condensedTrainingCost_of_isFeasibleTrajectory hq]
    exact hmin trivial

/-- **Condensed minimizer lifting equivalence**: `z` minimizes the unconstrained condensed
objective `condensedTrainingCost` over `Set.univ` if and only if `(z, stateTrajectory)` minimizes
`constrainedTrainingCost` over all dynamically feasible pairs. -/
theorem isMinOn_condensedTrainingCost_iff
    (modelOf : Z → ResidualStateSpaceModel nx nu ny nθx nθy)
    (initStateOf : Z → Fin nx → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ) (r : Z → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ) (z : Z) :
    IsMinOn (condensedTrainingCost modelOf initStateOf ℓ r u y N) Set.univ z ↔
      IsMinOn (fun q : Z × (ℕ → Fin nx → ℝ) ↦
        constrainedTrainingCost modelOf ℓ r u y N q.1 q.2)
        {q | IsFeasibleTrajectory modelOf initStateOf u N q.1 q.2}
        (z, (modelOf z).stateTrajectory (initStateOf z) u) := by
  have hfeas : IsFeasibleTrajectory modelOf initStateOf u N z
      ((modelOf z).stateTrajectory (initStateOf z) u) :=
    isFeasibleTrajectory_stateTrajectory modelOf initStateOf u N z
  have hiff :=
    isMinOn_constrainedTrainingCost_iff_isMinOn_condensedTrainingCost
      modelOf initStateOf ℓ r u y N (z, (modelOf z).stateTrajectory (initStateOf z) u)
  exact ⟨fun h ↦ (hiff.mpr ⟨hfeas, h⟩).2, fun h ↦ (hiff.mp ⟨hfeas, h⟩).2⟩

end TrainingProblem

/-! ### Linear state-space models and positive linear systems -/

section LinearStateSpaceModel

/-- Linear time-invariant discrete-time state-space model
$x_{k+1} = A x_k + B u_k$, $\hat{y}_k = C x_k + D u_k$ ($n_{\theta x} = n_{\theta y} = 0$,
$f_x = 0$, $f_y = 0$). -/
@[ext]
structure LinearStateSpaceModel (nx nu ny : ℕ) where
  /-- State-transition matrix $A \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Matrix (Fin nx) (Fin nx) ℝ
  /-- Input-to-state matrix $B \in \mathbb{R}^{n_x \times n_u}$. -/
  B : Matrix (Fin nx) (Fin nu) ℝ
  /-- State-to-output matrix $C \in \mathbb{R}^{n_y \times n_x}$. -/
  C : Matrix (Fin ny) (Fin nx) ℝ
  /-- Feedthrough matrix $D \in \mathbb{R}^{n_y \times n_u}$. -/
  D : Matrix (Fin ny) (Fin nu) ℝ

namespace LinearStateSpaceModel

variable {nx nu ny : ℕ}

/-- Canonical embedding of a `LinearStateSpaceModel` into `ResidualStateSpaceModel nx nu ny 0 0`
with zero nonlinear residuals $f_x = 0$ and $f_y = 0$. -/
def toResidualModel (L : LinearStateSpaceModel nx nu ny) :
    ResidualStateSpaceModel nx nu ny 0 0 where
  A := L.A
  B := L.B
  C := L.C
  D := L.D
  fx := 0
  fy := 0
  θx := 0
  θy := 0

/-- Definitional expansion of `LinearStateSpaceModel.toResidualModel`. -/
theorem toResidualModel_def (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel =
      { A := L.A, B := L.B, C := L.C, D := L.D, fx := 0, fy := 0, θx := 0, θy := 0 } := by rfl

/-- State-transition matrix projection of `LinearStateSpaceModel.toResidualModel`. -/
@[simp, grind =]
lemma toResidualModel_A (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel.A = L.A := by rfl

/-- Input-to-state matrix projection of `LinearStateSpaceModel.toResidualModel`. -/
@[simp, grind =]
lemma toResidualModel_B (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel.B = L.B := by rfl

/-- State-to-output matrix projection of `LinearStateSpaceModel.toResidualModel`. -/
@[simp, grind =]
lemma toResidualModel_C (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel.C = L.C := by rfl

/-- Feedthrough matrix projection of `LinearStateSpaceModel.toResidualModel`. -/
@[simp, grind =]
lemma toResidualModel_D (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel.D = L.D := by rfl

/-- Zero state residual projection of `LinearStateSpaceModel.toResidualModel`. -/
@[simp, grind =]
lemma toResidualModel_fx (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel.fx = 0 := by rfl

/-- Zero output residual projection of `LinearStateSpaceModel.toResidualModel`. -/
@[simp, grind =]
lemma toResidualModel_fy (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel.fy = 0 := by rfl

/-- Zero state-residual parameter projection of `LinearStateSpaceModel.toResidualModel`. -/
@[simp, grind =]
lemma toResidualModel_θx (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel.θx = 0 := by rfl

/-- Zero output-residual parameter projection of `LinearStateSpaceModel.toResidualModel`. -/
@[simp, grind =]
lemma toResidualModel_θy (L : LinearStateSpaceModel nx nu ny) :
    L.toResidualModel.θy = 0 := by rfl

/-- One-step state transition of an embedded `LinearStateSpaceModel`. -/
@[simp, grind =]
lemma stepState_toResidualModel (L : LinearStateSpaceModel nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    L.toResidualModel.stepState x u = L.A *ᵥ x + L.B *ᵥ u := by
  ext i
  simp [ResidualStateSpaceModel.stepState_apply]

/-- Output readout of an embedded `LinearStateSpaceModel`. -/
@[simp, grind =]
lemma readout_toResidualModel (L : LinearStateSpaceModel nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    L.toResidualModel.readout x u = L.C *ᵥ x + L.D *ᵥ u := by
  ext i
  simp [ResidualStateSpaceModel.readout_apply]

/-- The state rollout of `L.toResidualModel` coincides with `Matrix.controlTrajectory L.A L.B`. -/
theorem stateTrajectory_toResidualModel_eq_controlTrajectory
    (L : LinearStateSpaceModel nx nu ny) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    L.toResidualModel.stateTrajectory x₀ u = Matrix.controlTrajectory L.A L.B x₀ u := by
  rw [ResidualStateSpaceModel.stateTrajectory_def]
  have hstep : (fun _ : ℕ ↦ L.toResidualModel.stepState) =
      fun _ x v ↦ L.A *ᵥ x + L.B *ᵥ v := by
    funext _ x v
    exact L.stepState_toResidualModel x v
  rw [hstep]
  exact Dynamics.stateRollout_linear_eq_controlTrajectory L.A L.B x₀ u

/-- Sample-wise output trajectory formula for an embedded `LinearStateSpaceModel`. -/
@[grind =]
lemma outputTrajectory_toResidualModel_apply
    (L : LinearStateSpaceModel nx nu ny) (x₀ : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    L.toResidualModel.outputTrajectory x₀ u k =
      L.C *ᵥ Matrix.controlTrajectory L.A L.B x₀ u k + L.D *ᵥ u k := by
  rw [ResidualStateSpaceModel.outputTrajectory_apply, readout_toResidualModel,
    stateTrajectory_toResidualModel_eq_controlTrajectory]

/-- A linear state-space model is a **positive linear system** when all entries of $A, B, C, D$
are nonnegative. -/
def IsPositiveLinearSystem (L : LinearStateSpaceModel nx nu ny) : Prop :=
  (∀ i j, 0 ≤ L.A i j) ∧ (∀ i j, 0 ≤ L.B i j) ∧
    (∀ i j, 0 ≤ L.C i j) ∧ (∀ i j, 0 ≤ L.D i j)

/-- Characterization of `LinearStateSpaceModel.IsPositiveLinearSystem` by entrywise
nonnegativity of $A, B, C, D$. -/
@[simp, grind =]
theorem isPositiveLinearSystem_iff (L : LinearStateSpaceModel nx nu ny) :
    L.IsPositiveLinearSystem ↔
      (∀ i j, 0 ≤ L.A i j) ∧ (∀ i j, 0 ≤ L.B i j) ∧
        (∀ i j, 0 ≤ L.C i j) ∧ (∀ i j, 0 ≤ L.D i j) := by rfl

private lemma mulVec_nonneg_of_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {v : Fin n → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hv : 0 ≤ v) :
    0 ≤ M *ᵥ v := by
  intro i
  simp only [Pi.zero_apply, mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hv j)

/-- **State-trajectory nonnegativity for positive linear systems**: if $A, B, C, D$ have
nonnegative entries, the initial state $x_0 \ge 0$ is entrywise nonnegative, and the inputs
$u_k \ge 0$ are entrywise nonnegative at all times, then the state trajectory remains entrywise
nonnegative for all $k \in \mathbb{N}$. -/
theorem stateTrajectory_nonneg_of_isPositiveLinearSystem
    {L : LinearStateSpaceModel nx nu ny} (hL : L.IsPositiveLinearSystem)
    {x₀ : Fin nx → ℝ} (hx₀ : 0 ≤ x₀) {u : ℕ → Fin nu → ℝ} (hu : ∀ k, 0 ≤ u k) (k : ℕ) :
    0 ≤ L.toResidualModel.stateTrajectory x₀ u k := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    rw [ResidualStateSpaceModel.stateTrajectory_succ, stepState_toResidualModel]
    exact add_nonneg (mulVec_nonneg_of_nonneg hL.1 ih) (mulVec_nonneg_of_nonneg hL.2.1 (hu k))

/-- **Output-trajectory nonnegativity for positive linear systems**: if $L$ is a positive linear
system, $x_0 \ge 0$, and $u_k \ge 0$ for all $k$, then the simulated output trajectory remains
entrywise nonnegative for all $k \in \mathbb{N}$. -/
theorem outputTrajectory_nonneg_of_isPositiveLinearSystem
    {L : LinearStateSpaceModel nx nu ny} (hL : L.IsPositiveLinearSystem)
    {x₀ : Fin nx → ℝ} (hx₀ : 0 ≤ x₀) {u : ℕ → Fin nu → ℝ} (hu : ∀ k, 0 ≤ u k) (k : ℕ) :
    0 ≤ L.toResidualModel.outputTrajectory x₀ u k := by
  rw [ResidualStateSpaceModel.outputTrajectory_apply, readout_toResidualModel]
  exact add_nonneg
    (mulVec_nonneg_of_nonneg hL.2.2.1
      (stateTrajectory_nonneg_of_isPositiveLinearSystem hL hx₀ hu k))
    (mulVec_nonneg_of_nonneg hL.2.2.2 (hu k))

end LinearStateSpaceModel

/-- Condensed simulation-error training cost for linear state-space identification:
$r(L, x_0) + \frac{1}{N} \sum_{k=0}^{N-1} \|y_k - C x_k - D u_k\|_2^2$ with
$x_{k+1} = A x_k + B u_k$. -/
noncomputable def linearCondensedLoss {nx nu ny : ℕ} (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (r : LinearStateSpaceModel nx nu ny → (Fin nx → ℝ) → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ) : ℝ :=
  r L x₀ + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
    Matrix.vecL2NormSq (y k - (L.C *ᵥ Matrix.controlTrajectory L.A L.B x₀ u k + L.D *ᵥ u k))

/-- Evaluation formula for `linearCondensedLoss`. -/
@[simp, grind =]
theorem linearCondensedLoss_apply {nx nu ny : ℕ} (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (r : LinearStateSpaceModel nx nu ny → (Fin nx → ℝ) → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ) :
    linearCondensedLoss L x₀ r u y N =
      r L x₀ + (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        Matrix.vecL2NormSq
          (y k - (L.C *ᵥ Matrix.controlTrajectory L.A L.B x₀ u k + L.D *ᵥ u k)) := by rfl

/-- `linearCondensedLoss` is the exact specialization of `condensedTrainingCost` to
`LinearStateSpaceModel.toResidualModel` and squared Euclidean prediction loss
`(yRef, yHat) ↦ Matrix.vecL2NormSq (yRef - yHat)`. -/
theorem linearCondensedLoss_eq_condensedTrainingCost {nx nu ny : ℕ}
    (L : LinearStateSpaceModel nx nu ny) (x₀ : Fin nx → ℝ)
    (r : LinearStateSpaceModel nx nu ny → (Fin nx → ℝ) → ℝ)
    (u : ℕ → Fin nu → ℝ) (y : ℕ → Fin ny → ℝ) (N : ℕ) :
    linearCondensedLoss L x₀ r u y N =
      condensedTrainingCost
        (fun p : LinearStateSpaceModel nx nu ny × (Fin nx → ℝ) ↦ p.1.toResidualModel)
        Prod.snd (fun yRef yHat ↦ Matrix.vecL2NormSq (yRef - yHat))
        (fun p ↦ r p.1 p.2) u y N (L, x₀) := by
  rw [linearCondensedLoss_apply, condensedTrainingCost_apply, condensedEmpiricalLoss_def, add_comm]
  simp only [LinearStateSpaceModel.outputTrajectory_toResidualModel_apply]

end LinearStateSpaceModel

/-! ### Multiple experiments and initial-state encoder -/

section MultipleExperiments

/-- Parametric initial-state encoder $x_0^j = E v_0^j + f_e(v_0^j; \theta_e)$ mapping a vector
$v_0^j \in \mathbb{R}^{n_v}$ of measurements available at time $0$ for experiment $j$ to an
estimated initial state $x_0^j \in \mathbb{R}^{n_x}$. -/
@[ext]
structure InitialStateEncoder (nx nv nθe : ℕ) where
  /-- Linear encoding matrix $E \in \mathbb{R}^{n_x \times n_v}$. -/
  E : Matrix (Fin nx) (Fin nv) ℝ
  /-- Nonlinear residual encoding map
  $f_e : \mathbb{R}^{n_v} \times \mathbb{R}^{n_{\theta_e}} \to \mathbb{R}^{n_x}$. -/
  fe : (Fin nv → ℝ) → (Fin nθe → ℝ) → (Fin nx → ℝ)
  /-- Parameter vector $\theta_e \in \mathbb{R}^{n_{\theta_e}}$ of $f_e$. -/
  θe : Fin nθe → ℝ

namespace InitialStateEncoder

variable {nx nv nθe : ℕ}

/-- Evaluate the initial-state encoder $E v_0 + f_e(v_0; \theta_e)$ on a time-$0$ measurement
vector `v₀ : Fin nv → ℝ`. -/
def encode (enc : InitialStateEncoder nx nv nθe) (v₀ : Fin nv → ℝ) : Fin nx → ℝ :=
  enc.E *ᵥ v₀ + enc.fe v₀ enc.θe

/-- Definitional expansion of `InitialStateEncoder.encode`. -/
theorem encode_def (enc : InitialStateEncoder nx nv nθe) (v₀ : Fin nv → ℝ) :
    enc.encode v₀ = enc.E *ᵥ v₀ + enc.fe v₀ enc.θe := by rfl

/-- Coordinatewise evaluation formula for `InitialStateEncoder.encode`. -/
@[simp, grind =]
lemma encode_apply (enc : InitialStateEncoder nx nv nθe) (v₀ : Fin nv → ℝ) (i : Fin nx) :
    enc.encode v₀ i = (enc.E *ᵥ v₀) i + enc.fe v₀ enc.θe i := by rfl

end InitialStateEncoder

/-- Multi-experiment condensed empirical simulation loss
$\sum_{j=1}^M \frac{1}{N_j} \sum_{k=0}^{N_j - 1} \ell(y_k^j, \hat{y}_k^j)$ across $M$
experiments with experiment-specific initial states $x_0^j$, input sequences $u^j$, output
sequences $y^j$, and horizons $N_j$. -/
noncomputable def multiExperimentEmpiricalLoss {M nx nu ny nθx nθy : ℕ}
    (model : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin M → Fin nx → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ)
    (u : Fin M → ℕ → Fin nu → ℝ) (y : Fin M → ℕ → Fin ny → ℝ)
    (N : Fin M → ℕ) : ℝ :=
  ∑ j : Fin M, (N j : ℝ)⁻¹ * ∑ k ∈ Finset.range (N j),
    ℓ (y j k) (model.outputTrajectory (x₀ j) (u j) k)

/-- Definitional expansion of `multiExperimentEmpiricalLoss`. -/
@[grind =]
theorem multiExperimentEmpiricalLoss_def {M nx nu ny nθx nθy : ℕ}
    (model : ResidualStateSpaceModel nx nu ny nθx nθy)
    (x₀ : Fin M → Fin nx → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ)
    (u : Fin M → ℕ → Fin nu → ℝ) (y : Fin M → ℕ → Fin ny → ℝ)
    (N : Fin M → ℕ) :
    multiExperimentEmpiricalLoss model x₀ ℓ u y N =
      ∑ j : Fin M, (N j : ℝ)⁻¹ * ∑ k ∈ Finset.range (N j),
        ℓ (y j k) (model.outputTrajectory (x₀ j) (u j) k) := by rfl

/-- Multi-experiment condensed empirical simulation loss using an `InitialStateEncoder`
$x_0^j = E v_0^j + f_e(v_0^j; \theta_e)$ to map each experiment's time-$0$ feature vector $v_0^j$
to its initial state. -/
noncomputable def encodedMultiExperimentEmpiricalLoss {M nx nu ny nv nθx nθy nθe : ℕ}
    (model : ResidualStateSpaceModel nx nu ny nθx nθy)
    (enc : InitialStateEncoder nx nv nθe)
    (v₀ : Fin M → Fin nv → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ)
    (u : Fin M → ℕ → Fin nu → ℝ) (y : Fin M → ℕ → Fin ny → ℝ)
    (N : Fin M → ℕ) : ℝ :=
  multiExperimentEmpiricalLoss model (fun j ↦ enc.encode (v₀ j)) ℓ u y N

/-- Evaluation formula for `encodedMultiExperimentEmpiricalLoss`. -/
@[simp, grind =]
theorem encodedMultiExperimentEmpiricalLoss_apply {M nx nu ny nv nθx nθy nθe : ℕ}
    (model : ResidualStateSpaceModel nx nu ny nθx nθy)
    (enc : InitialStateEncoder nx nv nθe)
    (v₀ : Fin M → Fin nv → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ)
    (u : Fin M → ℕ → Fin nu → ℝ) (y : Fin M → ℕ → Fin ny → ℝ)
    (N : Fin M → ℕ) :
    encodedMultiExperimentEmpiricalLoss model enc v₀ ℓ u y N =
      multiExperimentEmpiricalLoss model (fun j ↦ enc.encode (v₀ j)) ℓ u y N := by rfl

/-- When the initial-state encoder has $E = 0$ and $f_e = 0$,
`encodedMultiExperimentEmpiricalLoss` reduces to the fixed zero-initial-state multi-experiment
loss ($x_0^j = 0$ for all $j = 1, \ldots, M$). -/
theorem encodedMultiExperimentEmpiricalLoss_zero_encoder {M nx nu ny nv nθx nθy nθe : ℕ}
    (model : ResidualStateSpaceModel nx nu ny nθx nθy)
    (θe : Fin nθe → ℝ)
    (v₀ : Fin M → Fin nv → ℝ) (ℓ : (Fin ny → ℝ) → (Fin ny → ℝ) → ℝ)
    (u : Fin M → ℕ → Fin nu → ℝ) (y : Fin M → ℕ → Fin ny → ℝ)
    (N : Fin M → ℕ) :
    encodedMultiExperimentEmpiricalLoss model ⟨0, 0, θe⟩ v₀ ℓ u y N =
      multiExperimentEmpiricalLoss model (fun _ ↦ 0) ℓ u y N := by
  rw [encodedMultiExperimentEmpiricalLoss_apply]
  congr 1
  funext j
  ext i
  simp [InitialStateEncoder.encode_apply]

end MultipleExperiments

end Papers.arxiv_2403_03827
