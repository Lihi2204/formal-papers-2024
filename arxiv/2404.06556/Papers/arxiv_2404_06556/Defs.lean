module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Shared Definitions for Symmetric Discrete Optimal Control and Deep Learning

Core mathematical definitions and API lemmas for the formalization of
Anthony M. Bloch, Peter E. Crouch, and Tudor S. Ratiu,
*Symmetric Discrete Optimal Control and Deep Learning* (`arXiv:2404.06556`,
`OptDeep_2024m2.tex`), built on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

## Main declarations

- **General discrete optimal control**: `DiscreteControlProblem`, `DiscreteMLControlProblem`,
  `discreteHam`, `augmentedDiscreteHam`, `multiStep`, `multiDiscreteHam`,
  `multiAugmentedDiscreteHam`, `discreteControlCost`, `discreteMLCost`.
- **Lie algebra `so(n)`, inertia operators, and operator norm**: `IsSkewMatrix`, `soLieAlgebra`,
  `soInner`, `glInner`, `IsValidInertiaDiag`, `IsPosDefDiag`, `inertiaOp`, `inertiaOpInv`,
  `discreteInertiaOp`, `matOpNorm`, `setC`, `setS`, `setSM`.
- **Discrete and smooth rigid body systems**: `DiscreteRigidBodyProblem`,
  `DiscreteMLRigidBodyProblem`, `IsSymDiscreteRigidBodySol`, `IsMoserVeselovSol`,
  `IsClassicalRigidBodySol`, `IsSymRigidBodySol`, `IsSymMLRigidBodySol`,
  `rigidBodyReducedLagrangian`, `rigidBodyGroupLagrangian`,
  `smoothRigidBodyCost`, `smoothMLRigidBodyCost`.
- **Adjoint orbits on compact real forms**: `IsAdInvariantInner`, `SoSpace`,
  `isAdInvariantInner_soSpace`, `CompactLieForm`, `isAdInvariantInner_compactLieForm`,
  `adjointOrbitHam`, `adjointOrbitReducedHam`, `brockettPotential`, `adjointOrbitCost`,
  `adjointOrbitMLCost`.

## Source correspondence

Compiled source: `OptDeep_2024m2.tex` (`arXiv:2404.06556`):
- `\label{prob8.1}` (L125–147): `DiscreteControlProblem`, `discreteControlCost`.
- `\label{eq8.4}`, `\label{eq8.5}` (L158–169): `discreteHam`, `augmentedDiscreteHam`.
- `\label{prob8.1m}` (L277–298): `DiscreteMLControlProblem`, `discreteMLCost`.
- `\label{eq8.4m}`, `\label{eq8.5m}` (L317–328): `multiDiscreteHam`, `multiAugmentedDiscreteHam`.
- `\label{mvoptprobm}`, `\label{Ukdef1}` (L414–442, L540–558):
  `DiscreteRigidBodyProblem`, `discreteInertiaOp`, `IsSymDiscreteRigidBodySol`.
- `\label{mvoptprobm1}` (L589–616): `DiscreteMLRigidBodyProblem`, `discreteMLRigidBodyCost`.
- `\label{mv1}`–`\label{mv3}` (L683–688): `IsMoserVeselovSol`.
- `\label{killing.eqn}`, `\label{RBLag_group.eqn}` (L763–820): `soInner`,
  `inertiaOp`, `inertiaOpInv`, `IsClassicalRigidBodySol`, `rigidBodyReducedLagrangian`,
  `rigidBodyGroupLagrangian`.
- `\label{rboptcontprob}`, `\label{rboptcontprobm}` (L848–882, L937–976):
  `smoothRigidBodyCost`, `smoothMLRigidBodyCost`, `IsSymRigidBodySol`, `IsSymMLRigidBodySol`.
- `\label{CandS.definition}` (L1010–1021): `matOpNorm`, `setC`, `setS`, `setSM`.
- `\label{orb}`, `\label{varm}` (L1131–1220):
  `IsAdInvariantInner`, `SoSpace`, `CompactLieForm`, `adjointOrbitHam`,
  `adjointOrbitReducedHam`, `brockettPotential`, `adjointOrbitCost`, `adjointOrbitMLCost`.

## Source notes

None in definitions; statement discrepancies in propositions/theorems are documented under
`## Formalization Notes` in `Papers/arxiv_2404_06556/README.md`.
-/

public section

noncomputable section

open PaperLib
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2404_06556

/-! ### 1. General Discrete Optimal Control Problems (Section 2) -/

section DiscreteControlDefs

/-- A finite-horizon discrete optimal control problem with fixed initial and terminal states
`x₀, xN ∈ ℝⁿ` and equality-constrained controls `E = h⁻¹(0) ⊂ ℝᵐ`. -/
structure DiscreteControlProblem (n m l : ℕ) where
  /-- Horizon length `N > 0`. -/
  horizon : ℕ
  /-- Positivity of the horizon length. -/
  horizon_pos : 0 < horizon
  /-- Given initial state `X₀ ∈ ℝⁿ`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Given terminal state `X_N ∈ ℝⁿ`. -/
  xN : EuclideanSpace ℝ (Fin n)
  /-- Discrete dynamics `f : ℝⁿ × ℝᵐ → ℝⁿ`. -/
  dynamics : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- Running cost `g : ℝⁿ × ℝᵐ → ℝ` (nonnegative in the problem setup). -/
  cost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Control constraint map `h : ℝᵐ → ℝˡ` defining `E = h⁻¹(0)`. -/
  constraint : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l)

/-- Control constraint set `E = h⁻¹(0) ⊂ ℝᵐ` for a discrete optimal control problem. -/
def DiscreteControlProblem.constraintSet {n m l : ℕ} (P : DiscreteControlProblem n m l) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u | P.constraint u = 0}

lemma DiscreteControlProblem.constraintSet_def {n m l : ℕ} (P : DiscreteControlProblem n m l) :
    P.constraintSet = {u | P.constraint u = 0} := by rfl

@[simp]
lemma DiscreteControlProblem.mem_constraintSet_iff {n m l : ℕ} (P : DiscreteControlProblem n m l)
    {u : EuclideanSpace ℝ (Fin m)} : u ∈ P.constraintSet ↔ P.constraint u = 0 := by rfl

/-- Discrete state rollout `x_k` generated by control sequence `u : ℕ → ℝᵐ` from `P.x₀`. -/
def DiscreteControlProblem.trajectory {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ x v ↦ P.dynamics x v) P.x₀ u

lemma DiscreteControlProblem.trajectory_def {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    P.trajectory u = Dynamics.stateRollout (fun _ x v ↦ P.dynamics x v) P.x₀ u := by rfl

@[simp]
lemma DiscreteControlProblem.trajectory_zero {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) : P.trajectory u 0 = P.x₀ :=
  Dynamics.stateRollout_zero _ _ _

@[simp]
lemma DiscreteControlProblem.trajectory_succ {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    P.trajectory u (k + 1) = P.dynamics (P.trajectory u k) (u k) :=
  Dynamics.stateRollout_succ _ _ _ _

/-- Total running cost `∑_{k=0}^{N-1} g(x_k, u_k)` along the rollout of `u : Fin N → ℝᵐ`. -/
def discreteControlCost {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k : Fin P.horizon,
    P.cost (P.trajectory (fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0) k.1) (u k)

lemma discreteControlCost_def {n m l : ℕ} (P : DiscreteControlProblem n m l) :
    discreteControlCost P = fun u ↦
      ∑ k : Fin P.horizon,
        P.cost (P.trajectory (fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0) k.1) (u k) := by
  rfl

@[simp]
lemma discreteControlCost_apply {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) :
    discreteControlCost P u = ∑ k : Fin P.horizon,
      P.cost (P.trajectory (fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0) k.1) (u k) := by
  rfl

/-- Feasibility of a finite control sequence `u : Fin N → ℝᵐ` for `P`: each `u_k ∈ E` and the
terminal state satisfies `x_N = X_N`. -/
def DiscreteControlProblem.IsFeasible {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k : Fin P.horizon, P.constraint (u k) = 0) ∧
    P.trajectory (fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0) P.horizon = P.xN

lemma DiscreteControlProblem.isFeasible_def {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) :
    P.IsFeasible u =
      ((∀ k : Fin P.horizon, P.constraint (u k) = 0) ∧
        P.trajectory (fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0) P.horizon = P.xN) := by
  rfl

@[simp]
lemma DiscreteControlProblem.isFeasible_iff {n m l : ℕ} (P : DiscreteControlProblem n m l)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) :
    P.IsFeasible u ↔
      (∀ k : Fin P.horizon, P.constraint (u k) = 0) ∧
        P.trajectory (fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0) P.horizon = P.xN := by
  rfl

/-- Discrete control Hamiltonian `H(p, x, u) = ⟪p, f(x, u)⟫ - g(x, u)`. -/
def discreteHam {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (p x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪p, f x u⟫_ℝ - g x u

lemma discreteHam_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) :
    discreteHam f g = fun p x u ↦ ⟪p, f x u⟫_ℝ - g x u := by rfl

@[simp]
lemma discreteHam_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (p x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    discreteHam f g p x u = ⟪p, f x u⟫_ℝ - g x u := by rfl

/-- Augmented discrete Hamiltonian `Ĥ(p, x, u, σ) = H(p, x, u) + ⟪σ, h(u)⟫`. -/
def augmentedDiscreteHam {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l))
    (p x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin l)) : ℝ :=
  discreteHam f g p x u + ⟪σ, h u⟫_ℝ

lemma augmentedDiscreteHam_def {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l)) :
    augmentedDiscreteHam f g h = fun p x u σ ↦ discreteHam f g p x u + ⟪σ, h u⟫_ℝ := by rfl

@[simp]
lemma augmentedDiscreteHam_apply {n m l : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l))
    (p x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin l)) :
    augmentedDiscreteHam f g h p x u σ = ⟪p, f x u⟫_ℝ - g x u + ⟪σ, h u⟫_ℝ := by rfl

/-- A multi-trajectory discrete optimal control problem for deep learning with `M` initial data
`X₀ᵃ ∈ ℝⁿ`, shared controls `u_k ∈ h⁻¹(0) ⊂ ℝᵐ`, running cost `g`, and free-endpoint terminal
cost `φ`. -/
structure DiscreteMLControlProblem (n m l M : ℕ) where
  /-- Horizon length `N > 0`. -/
  horizon : ℕ
  /-- Positivity of the horizon length. -/
  horizon_pos : 0 < horizon
  /-- Family of `M` initial states `X₀ᵃ ∈ ℝⁿ`. -/
  x₀ : Fin M → EuclideanSpace ℝ (Fin n)
  /-- Parameterized dynamics `f(x, u, X₀ᵃ)`. -/
  dynamics : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)
  /-- Running cost `g(x, u)`. -/
  cost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Terminal cost `φ(x_Nᵃ)`. -/
  terminalCost : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Control constraint map `h : ℝᵐ → ℝˡ`. -/
  constraint : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l)

/-- Joint one-step state update across all `M` data trajectories for a shared control `u`. -/
def multiStep {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    Fin M → EuclideanSpace ℝ (Fin n) :=
  fun a ↦ P.dynamics (x a) u (P.x₀ a)

lemma multiStep_def {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M) :
    multiStep P = fun x u a ↦ P.dynamics (x a) u (P.x₀ a) := by rfl

@[simp]
lemma multiStep_apply {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (a : Fin M) :
    multiStep P x u a = P.dynamics (x a) u (P.x₀ a) := by rfl

/-- Multi-trajectory rollout `x_kᵃ` generated by shared control sequence `u`. -/
def DiscreteMLControlProblem.trajectory {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℕ → Fin M → EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ x v ↦ multiStep P x v) P.x₀ u

lemma DiscreteMLControlProblem.trajectory_def {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    P.trajectory u = Dynamics.stateRollout (fun _ x v ↦ multiStep P x v) P.x₀ u := by rfl

@[simp]
lemma DiscreteMLControlProblem.trajectory_zero {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (a : Fin M) : P.trajectory u 0 a = P.x₀ a := by
  simp [DiscreteMLControlProblem.trajectory]

@[simp]
lemma DiscreteMLControlProblem.trajectory_succ {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) (a : Fin M) :
    P.trajectory u (k + 1) a = P.dynamics (P.trajectory u k a) (u k) (P.x₀ a) := by
  simp [DiscreteMLControlProblem.trajectory]

/-- Total Bolza cost `∑_a ∑_{k=0}^{N-1} g(x_kᵃ, u_k) + ∑_a φ(x_Nᵃ)` for `DiscreteMLControlProblem`.
-/
def discreteMLCost {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let uExt := fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0
  (∑ a : Fin M, ∑ k : Fin P.horizon, P.cost (P.trajectory uExt k.1 a) (u k)) +
    ∑ a : Fin M, P.terminalCost (P.trajectory uExt P.horizon a)

lemma discreteMLCost_def {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M) :
    discreteMLCost P = fun u ↦
      let uExt := fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0
      (∑ a : Fin M, ∑ k : Fin P.horizon, P.cost (P.trajectory uExt k.1 a) (u k)) +
        ∑ a : Fin M, P.terminalCost (P.trajectory uExt P.horizon a) := by rfl

@[simp]
lemma discreteMLCost_apply {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (u : Fin P.horizon → EuclideanSpace ℝ (Fin m)) :
    discreteMLCost P u =
      (∑ a : Fin M, ∑ k : Fin P.horizon,
        P.cost (P.trajectory (fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0) k.1 a) (u k)) +
      ∑ a : Fin M,
        P.terminalCost
          (P.trajectory (fun t ↦ if h : t < P.horizon then u ⟨t, h⟩ else 0) P.horizon a) := by
  rfl

/-- Multi-trajectory discrete Hamiltonian `∑_a (⟪pᵃ, fᵃ(xᵃ, u)⟫ - g(xᵃ, u))`. -/
def multiDiscreteHam {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (p x : Fin M → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ a : Fin M, (⟪p a, P.dynamics (x a) u (P.x₀ a)⟫_ℝ - P.cost (x a) u)

lemma multiDiscreteHam_def {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M) :
    multiDiscreteHam P =
      fun p x u ↦ ∑ a : Fin M, (⟪p a, P.dynamics (x a) u (P.x₀ a)⟫_ℝ - P.cost (x a) u) := by rfl

@[simp]
lemma multiDiscreteHam_apply {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (p x : Fin M → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    multiDiscreteHam P p x u =
      ∑ a : Fin M, (⟪p a, P.dynamics (x a) u (P.x₀ a)⟫_ℝ - P.cost (x a) u) := by rfl

/-- Augmented multi-trajectory discrete Hamiltonian `multiDiscreteHam P p x u + ⟪σ, h(u)⟫`. -/
def multiAugmentedDiscreteHam {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (p x : Fin M → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin l)) : ℝ :=
  multiDiscreteHam P p x u + ⟪σ, P.constraint u⟫_ℝ

lemma multiAugmentedDiscreteHam_def {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M) :
    multiAugmentedDiscreteHam P = fun p x u σ ↦ multiDiscreteHam P p x u + ⟪σ, P.constraint u⟫_ℝ :=
  by rfl

@[simp]
lemma multiAugmentedDiscreteHam_apply {n m l M : ℕ} (P : DiscreteMLControlProblem n m l M)
    (p x : Fin M → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (σ : EuclideanSpace ℝ (Fin l)) :
    multiAugmentedDiscreteHam P p x u σ =
      (∑ a : Fin M, (⟪p a, P.dynamics (x a) u (P.x₀ a)⟫_ℝ - P.cost (x a) u)) +
        ⟪σ, P.constraint u⟫_ℝ := by rfl

end DiscreteControlDefs

/-! ### 2. Real Skew-Symmetric Matrices `so(n)`, Pairings, Inertia Operators, and Operator Norm -/

section MatrixLieDefs

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra `so(n)` of real `n × n` skew-symmetric matrices, represented via Mathlib's
canonical `skewAdjointMatricesLieSubalgebra 1`. -/
abbrev soLieAlgebra (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Predicate asserting that a real `n × n` matrix is skew-symmetric (`Aᵀ = -A`). -/
def IsSkewMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Aᵀ = -A

lemma isSkewMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewMatrix A = (Aᵀ = -A) := by rfl

@[simp]
lemma isSkewMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewMatrix A ↔ Aᵀ = -A := by rfl

/-- Membership in `soLieAlgebra n` is equivalent to skew-symmetry `Aᵀ = -A`. -/
theorem mem_soLieAlgebra_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ soLieAlgebra n ↔ IsSkewMatrix A := by
  simp only [soLieAlgebra, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
    Matrix.mul_one, Matrix.one_mul, isSkewMatrix_iff]

/-- Pairing `⟪ξ, η⟫ = -(1 / 2) * trace(ξ * η)` on `so(n)` (multiple of the Killing form
matching the standard dot product on `ℝ³` under the hat map). -/
def soInner {n : ℕ} (ξ η : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (ξ * η).trace

lemma soInner_def {n : ℕ} :
    (soInner (n := n)) = fun ξ η ↦ -(1 / 2 : ℝ) * (ξ * η).trace := by rfl

@[simp]
lemma soInner_apply {n : ℕ} (ξ η : Matrix (Fin n) (Fin n) ℝ) :
    soInner ξ η = -(1 / 2 : ℝ) * (ξ * η).trace := by rfl

/-- Consistent inner product `(1 / 2) * trace(Aᵀ * B)` on `gl(n)`, restricting to `soInner`
on `so(n)` and matching the symplectic structure on `gl(n) × gl(n)`. -/
def glInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Aᵀ * B).trace

lemma glInner_def {n : ℕ} :
    (glInner (n := n)) = fun A B ↦ (1 / 2 : ℝ) * (Aᵀ * B).trace := by rfl

@[simp]
lemma glInner_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    glInner A B = (1 / 2 : ℝ) * (Aᵀ * B).trace := by rfl

/-- On skew-symmetric matrices, `glInner` coincides with `soInner`. -/
theorem glInner_eq_soInner_of_skew {n : ℕ} {ξ : Matrix (Fin n) (Fin n) ℝ}
    (hξ : IsSkewMatrix ξ) (η : Matrix (Fin n) (Fin n) ℝ) :
    glInner ξ η = soInner ξ η := by
  have hξ' : ξᵀ = -ξ := (isSkewMatrix_iff ξ).mp hξ
  simp only [glInner_apply, soInner_apply, hξ', Matrix.neg_mul, Matrix.trace_neg]
  ring

/-- `glInner A B` equals `(1 / 2) * ⟪A, B⟫_F` under the Frobenius inner product. -/
theorem glInner_eq_half_frobenius {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    glInner A B =
      (1 / 2 : ℝ) *
        (@inner ℝ (Matrix (Fin n) (Fin n) ℝ)
          (Matrix.frobeniusInnerProductSpace.toInner) A B) := by
  open scoped Matrix.Norms.Frobenius in
  have h := Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [glInner_apply, h]

/-- Condition that all entries of a diagonal matrix `Λ = diag(lam)` are strictly positive. -/
def IsPosDefDiag {n : ℕ} (lam : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < lam i

lemma isPosDefDiag_def {n : ℕ} (lam : Fin n → ℝ) :
    IsPosDefDiag lam = ∀ i : Fin n, 0 < lam i := by rfl

@[simp]
lemma isPosDefDiag_iff {n : ℕ} (lam : Fin n → ℝ) :
    IsPosDefDiag lam ↔ ∀ i : Fin n, 0 < lam i := by rfl

/-- Condition `Λᵢ + Λⱼ > 0` for all `i ≠ j`, ensuring invertibility and positive definiteness
of the rigid-body inertia operator `J(Ω) = ΛΩ + ΩΛ` on `so(n)`. -/
def IsValidInertiaDiag {n : ℕ} (lam : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → 0 < lam i + lam j

lemma isValidInertiaDiag_def {n : ℕ} (lam : Fin n → ℝ) :
    IsValidInertiaDiag lam = ∀ i j : Fin n, i ≠ j → 0 < lam i + lam j := by rfl

@[simp]
lemma isValidInertiaDiag_iff {n : ℕ} (lam : Fin n → ℝ) :
    IsValidInertiaDiag lam ↔ ∀ i j : Fin n, i ≠ j → 0 < lam i + lam j := by rfl

/-- Every positive definite diagonal matrix satisfies `IsValidInertiaDiag`. -/
theorem IsPosDefDiag.isValidInertiaDiag {n : ℕ} {lam : Fin n → ℝ} (h : IsPosDefDiag lam) :
    IsValidInertiaDiag lam := fun i j _ ↦ add_pos (h i) (h j)

/-- Classical moment of inertia operator `J(Ω) = ΛΩ + ΩΛ` for `Λ = diag(lam)`. -/
def inertiaOp {n : ℕ} (lam : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal lam * Ω + Ω * Matrix.diagonal lam

lemma inertiaOp_def {n : ℕ} (lam : Fin n → ℝ) :
    inertiaOp lam = fun Ω ↦ Matrix.diagonal lam * Ω + Ω * Matrix.diagonal lam := by rfl

@[simp]
lemma inertiaOp_apply {n : ℕ} (lam : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ) :
    inertiaOp lam Ω = Matrix.diagonal lam * Ω + Ω * Matrix.diagonal lam := by rfl

/-- Entrywise formula `(J(Ω))ᵢⱼ = (Λᵢ + Λⱼ) Ωᵢⱼ`. -/
theorem inertiaOp_entry {n : ℕ} (lam : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    inertiaOp lam Ω i j = (lam i + lam j) * Ω i j := by
  simp only [inertiaOp_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- `inertiaOp lam` preserves skew-symmetry. -/
theorem isSkewMatrix_inertiaOp {n : ℕ} (lam : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsSkewMatrix Ω) : IsSkewMatrix (inertiaOp lam Ω) := by
  have hΩ' : Ωᵀ = -Ω := (isSkewMatrix_iff Ω).mp hΩ
  rw [isSkewMatrix_iff, inertiaOp_apply, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, hΩ']
  simp only [Matrix.neg_mul, Matrix.mul_neg]
  abel

/-- Explicit inverse `J⁻¹` of the moment of inertia operator on skew-symmetric matrices:
`(J⁻¹(M))ᵢⱼ = Mᵢⱼ / (Λᵢ + Λⱼ)` for `i ≠ j` and `0` on the diagonal. -/
def inertiaOpInv {n : ℕ} (lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else M i j / (lam i + lam j)

lemma inertiaOpInv_def {n : ℕ} (lam : Fin n → ℝ) :
    inertiaOpInv lam = fun M ↦ Matrix.of fun i j ↦ if i = j then 0 else M i j / (lam i + lam j) :=
  by rfl

@[simp]
lemma inertiaOpInv_apply {n : ℕ} (lam : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    inertiaOpInv lam M i j = if i = j then 0 else M i j / (lam i + lam j) := by rfl

/-- `inertiaOpInv lam` preserves skew-symmetry. -/
theorem isSkewMatrix_inertiaOpInv {n : ℕ} (lam : Fin n → ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSkewMatrix M) : IsSkewMatrix (inertiaOpInv lam M) := by
  have hM' : Mᵀ = -M := (isSkewMatrix_iff M).mp hM
  rw [isSkewMatrix_iff]
  ext i j
  simp only [Matrix.transpose_apply, inertiaOpInv_apply, Matrix.neg_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    have hMji : M j i = -M i j := by
      have := congr_fun (congr_fun hM' i) j
      simpa [Matrix.transpose_apply] using this
    simp [hij, hji, hMji, add_comm (lam j) (lam i), neg_div]

/-- `inertiaOpInv lam` is a left inverse to `inertiaOp lam` on skew-symmetric matrices. -/
theorem inertiaOpInv_inertiaOp {n : ℕ} {lam : Fin n → ℝ} (hlam : IsValidInertiaDiag lam)
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsSkewMatrix Ω) :
    inertiaOpInv lam (inertiaOp lam Ω) = Ω := by
  have hΩ' : Ωᵀ = -Ω := (isSkewMatrix_iff Ω).mp hΩ
  ext i j
  simp only [inertiaOpInv_apply, inertiaOp_entry]
  split_ifs with hij
  · subst hij
    have hdiag : Ω i i = -Ω i i := by
      have := congr_fun (congr_fun hΩ' i) i
      simpa [Matrix.transpose_apply] using this
    linarith
  · exact mul_div_cancel_left₀ (Ω i j) (ne_of_gt (hlam i j hij))

/-- `inertiaOpInv lam` is a right inverse to `inertiaOp lam` on skew-symmetric matrices. -/
theorem inertiaOp_inertiaOpInv {n : ℕ} {lam : Fin n → ℝ} (hlam : IsValidInertiaDiag lam)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSkewMatrix M) :
    inertiaOp lam (inertiaOpInv lam M) = M := by
  have hM' : Mᵀ = -M := (isSkewMatrix_iff M).mp hM
  ext i j
  rw [inertiaOp_entry, inertiaOpInv_apply]
  split_ifs with hij
  · subst hij
    have hdiag : M i i = -M i i := by
      have := congr_fun (congr_fun hM' i) i
      simpa [Matrix.transpose_apply] using this
    linarith
  · exact mul_div_cancel₀ (M i j) (ne_of_gt (hlam i j hij))

/-- Discrete moment of inertia operator `J_D(U) = U Λ - Λ Uᵀ`. -/
def discreteInertiaOp {n : ℕ} (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.diagonal lam - Matrix.diagonal lam * Uᵀ

lemma discreteInertiaOp_def {n : ℕ} (lam : Fin n → ℝ) :
    discreteInertiaOp lam = fun U ↦ U * Matrix.diagonal lam - Matrix.diagonal lam * Uᵀ := by rfl

@[simp]
lemma discreteInertiaOp_apply {n : ℕ} (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) :
    discreteInertiaOp lam U = U * Matrix.diagonal lam - Matrix.diagonal lam * Uᵀ := by rfl

/-- `discreteInertiaOp lam U` is always skew-symmetric. -/
theorem isSkewMatrix_discreteInertiaOp {n : ℕ} (lam : Fin n → ℝ) (U : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewMatrix (discreteInertiaOp lam U) := by
  rw [isSkewMatrix_iff, discreteInertiaOp_apply, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose]
  abel

/-- Euclidean operator norm `‖A‖_op = sup { ‖Ax‖ | ‖x‖ = 1 }` on real `n × n` matrices,
defined via Mathlib's canonical `Matrix.Norms.L2Operator` norm. -/
def matOpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

lemma matOpNorm_def {n : ℕ} :
    (matOpNorm (n := n)) =
      fun A ↦ @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A :=
  by rfl

section L2OpNormAPI
open scoped Matrix.Norms.L2Operator

lemma matOpNorm_eq_norm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm A = ‖A‖ := by rfl

theorem matOpNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matOpNorm A :=
  norm_nonneg A

theorem matOpNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B :=
  norm_add_le A B

theorem matOpNorm_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (A - B) ≤ matOpNorm A + matOpNorm B :=
  norm_sub_le A B

theorem matOpNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B :=
  norm_mul_le A B

theorem matOpNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (c • A) = |c| * matOpNorm A := by
  simpa [matOpNorm_eq_norm] using norm_smul c A

theorem matOpNorm_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm Aᵀ = matOpNorm A := by
  rw [matOpNorm_eq_norm, matOpNorm_eq_norm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact norm_star A

theorem matOpNorm_le_one_of_mem_SO {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : matOpNorm Q ≤ 1 := by
  have hU : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := hQ.1
  exact Matrix.l2_opNorm_unitary_le_one (⟨Q, hU⟩ : Matrix.unitaryGroup (Fin n) ℝ)

theorem matOpNorm_conj_SO {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matOpNorm (Q * M * Qᵀ) = matOpNorm M := by
  have hU : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := hQ.1
  simpa [matOpNorm_eq_norm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_unitary_conj (⟨Q, hU⟩ : Matrix.unitaryGroup (Fin n) ℝ) M

end L2OpNormAPI

/-- Critical set `C = { (Q, P) ∈ SO(n) × SO(n) | ‖QᵀP - PᵀQ‖_op = 2 }`. -/
def setC (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  {qp | qp.1 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    qp.2 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    matOpNorm (qp.1ᵀ * qp.2 - qp.2ᵀ * qp.1) = 2}

lemma setC_def (n : ℕ) :
    setC n = {qp | qp.1 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      qp.2 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      matOpNorm (qp.1ᵀ * qp.2 - qp.2ᵀ * qp.1) = 2} := by rfl

@[simp]
lemma mem_setC_iff {n : ℕ} {Q P : Matrix (Fin n) (Fin n) ℝ} :
    (Q, P) ∈ setC n ↔ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      P ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      matOpNorm (Qᵀ * P - Pᵀ * Q) = 2 := by rfl

/-- Subcritical set `S = { (Q, P) ∈ SO(n) × SO(n) | ‖QᵀP - PᵀQ‖_op < 2 }`. -/
def setS (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  {qp | qp.1 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    qp.2 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    matOpNorm (qp.1ᵀ * qp.2 - qp.2ᵀ * qp.1) < 2}

lemma setS_def (n : ℕ) :
    setS n = {qp | qp.1 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      qp.2 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      matOpNorm (qp.1ᵀ * qp.2 - qp.2ᵀ * qp.1) < 2} := by rfl

@[simp]
lemma mem_setS_iff {n : ℕ} {Q P : Matrix (Fin n) (Fin n) ℝ} :
    (Q, P) ∈ setS n ↔ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      P ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      matOpNorm (Qᵀ * P - Pᵀ * Q) < 2 := by rfl

/-- Left-trivialized cotangent open set `S_M = { (Q, M) ∈ SO(n) × so(n) | ‖M‖_op < 2 }`. -/
def setSM (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  {qM | qM.1 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    IsSkewMatrix qM.2 ∧ matOpNorm qM.2 < 2}

lemma setSM_def (n : ℕ) :
    setSM n = {qM | qM.1 ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      IsSkewMatrix qM.2 ∧ matOpNorm qM.2 < 2} := by rfl

@[simp]
lemma mem_setSM_iff {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ} :
    (Q, M) ∈ setSM n ↔ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      IsSkewMatrix M ∧ matOpNorm M < 2 := by rfl

end MatrixLieDefs

/-! ### 3. Discrete and Smooth Rigid Body Optimal Control and Dynamical Systems -/

section RigidBodyDefs

/-- Discrete rigid body optimal control problem on `SO(n)` with fixed endpoints
`Q₀, Q_N ∈ SO(n)` and positive definite diagonal matrix `Λ = diag(lam)`. -/
structure DiscreteRigidBodyProblem (n : ℕ) where
  /-- Horizon length `N > 0`. -/
  horizon : ℕ
  /-- Positivity of the horizon length. -/
  horizon_pos : 0 < horizon
  /-- Diagonal entries of `Λ`. -/
  lam : Fin n → ℝ
  /-- Positive definiteness of `Λ`. -/
  lam_pos : IsPosDefDiag lam
  /-- Fixed initial attitude `Q̄₀ ∈ SO(n)`. -/
  Q₀ : Matrix (Fin n) (Fin n) ℝ
  /-- Membership `Q̄₀ ∈ SO(n)`. -/
  Q₀_mem : Q₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ
  /-- Fixed terminal attitude `Q̄_N ∈ SO(n)`. -/
  QN : Matrix (Fin n) (Fin n) ℝ
  /-- Membership `Q̄_N ∈ SO(n)`. -/
  QN_mem : QN ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ

/-- Discrete rigid body cost `V̂(U₀, ..., U_{N-1}) = ∑_{k=0}^{N-1} trace(Λ U_k)`. -/
def discreteRigidBodyCost {n N : ℕ} (lam : Fin n → ℝ)
    (U : Fin N → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ k : Fin N, (Matrix.diagonal lam * U k).trace

lemma discreteRigidBodyCost_def {n N : ℕ} (lam : Fin n → ℝ) :
    discreteRigidBodyCost (N := N) lam = fun U ↦ ∑ k : Fin N, (Matrix.diagonal lam * U k).trace :=
  by rfl

@[simp]
lemma discreteRigidBodyCost_apply {n N : ℕ} (lam : Fin n → ℝ)
    (U : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    discreteRigidBodyCost lam U = ∑ k : Fin N, (Matrix.diagonal lam * U k).trace := by rfl

/-- Right-multiplicative rollout `Q_{k+1} = Q_k U_k` on `n × n` matrices. -/
def matrixRollout {n N : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin N → Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ :=
  Dynamics.stateRollout (fun _ Q V ↦ Q * V) Q₀
    (fun t ↦ if h : t < N then U ⟨t, h⟩ else 1)

lemma matrixRollout_def {n N : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    matrixRollout Q₀ U =
      Dynamics.stateRollout (fun _ Q V ↦ Q * V) Q₀
        (fun t ↦ if h : t < N then U ⟨t, h⟩ else 1) := by rfl

@[simp]
lemma matrixRollout_zero {n N : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin N → Matrix (Fin n) (Fin n) ℝ) : matrixRollout Q₀ U 0 = Q₀ :=
  Dynamics.stateRollout_zero _ _ _

lemma matrixRollout_succ_of_lt {n N : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (U : Fin N → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k < N) :
    matrixRollout Q₀ U (k + 1) = matrixRollout Q₀ U k * U ⟨k, hk⟩ := by
  simp [matrixRollout, hk]

/-- Symmetric representation of the discrete rigid body equations:
`Q_{k+1} = Q_k U_k`, `P_{k+1} = P_k U_k`, and `J_D(U_k) = Q_kᵀ P_k - P_kᵀ Q_k`. -/
def IsSymDiscreteRigidBodySol {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (Q P U : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ k < N,
    Q k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    Q (k + 1) = Q k * U k ∧
    P (k + 1) = P k * U k ∧
    discreteInertiaOp lam (U k) = (Q k)ᵀ * P k - (P k)ᵀ * Q k

lemma isSymDiscreteRigidBodySol_def {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (Q P U : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsSymDiscreteRigidBodySol lam N Q P U =
      ∀ k < N,
        Q k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        Q (k + 1) = Q k * U k ∧
        P (k + 1) = P k * U k ∧
        discreteInertiaOp lam (U k) = (Q k)ᵀ * P k - (P k)ᵀ * Q k := by rfl

@[simp]
lemma isSymDiscreteRigidBodySol_iff {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (Q P U : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsSymDiscreteRigidBodySol lam N Q P U ↔
      ∀ k < N,
        Q k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        U k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        Q (k + 1) = Q k * U k ∧
        P (k + 1) = P k * U k ∧
        discreteInertiaOp lam (U k) = (Q k)ᵀ * P k - (P k)ᵀ * Q k := by rfl

/-- Multi-trajectory machine-learning discrete rigid body problem on `SO(n)` with terminal cost
`φ : gl(n) → ℝ`. -/
structure DiscreteMLRigidBodyProblem (n M : ℕ) where
  /-- Horizon length `N > 0`. -/
  horizon : ℕ
  /-- Positivity of the horizon length. -/
  horizon_pos : 0 < horizon
  /-- Diagonal entries of `Λ`. -/
  lam : Fin n → ℝ
  /-- Positive definiteness of `Λ`. -/
  lam_pos : IsPosDefDiag lam
  /-- Family of `M` initial attitudes `Q̄₀ᵃ ∈ SO(n)`. -/
  Q₀ : Fin M → Matrix (Fin n) (Fin n) ℝ
  /-- Membership `Q̄₀ᵃ ∈ SO(n)`. -/
  Q₀_mem : ∀ a : Fin M, Q₀ a ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ
  /-- Smooth terminal cost `φ`. -/
  terminalCost : Matrix (Fin n) (Fin n) ℝ → ℝ

/-- Total cost `∑_{k=0}^{N-1} trace(Λ U_k) + ∑_a φ(Q_Nᵃ)` for `DiscreteMLRigidBodyProblem`. -/
def discreteMLRigidBodyCost {n M : ℕ} (P : DiscreteMLRigidBodyProblem n M)
    (U : Fin P.horizon → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  discreteRigidBodyCost P.lam U +
    ∑ a : Fin M, P.terminalCost (matrixRollout (P.Q₀ a) U P.horizon)

lemma discreteMLRigidBodyCost_def {n M : ℕ} (P : DiscreteMLRigidBodyProblem n M) :
    discreteMLRigidBodyCost P = fun U ↦
      discreteRigidBodyCost P.lam U +
        ∑ a : Fin M, P.terminalCost (matrixRollout (P.Q₀ a) U P.horizon) := by rfl

@[simp]
lemma discreteMLRigidBodyCost_apply {n M : ℕ} (P : DiscreteMLRigidBodyProblem n M)
    (U : Fin P.horizon → Matrix (Fin n) (Fin n) ℝ) :
    discreteMLRigidBodyCost P U =
      discreteRigidBodyCost P.lam U +
        ∑ a : Fin M, P.terminalCost (matrixRollout (P.Q₀ a) U P.horizon) := by rfl

/-- Classical Moser–Veselov discrete rigid body equations on indices `1 ≤ k < N`:
`Ω_k = Q_kᵀ Q_{k-1}`, `M_k = Ω_kᵀ Λ - Λ Ω_k`, and `M_{k+1} = Ω_k M_k Ω_kᵀ`. -/
def IsMoserVeselovSol {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (Q Ω M : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k, 1 ≤ k → k ≤ N →
    Q k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    Ω k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
    Ω k = (Q k)ᵀ * Q (k - 1) ∧
    M k = (Ω k)ᵀ * Matrix.diagonal lam - Matrix.diagonal lam * Ω k) ∧
  (∀ k, 1 ≤ k → k < N → M (k + 1) = Ω k * M k * (Ω k)ᵀ)

lemma isMoserVeselovSol_def {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (Q Ω M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsMoserVeselovSol lam N Q Ω M =
      ((∀ k, 1 ≤ k → k ≤ N →
        Q k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        Ω k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        Ω k = (Q k)ᵀ * Q (k - 1) ∧
        M k = (Ω k)ᵀ * Matrix.diagonal lam - Matrix.diagonal lam * Ω k) ∧
      (∀ k, 1 ≤ k → k < N → M (k + 1) = Ω k * M k * (Ω k)ᵀ)) := by rfl

@[simp]
lemma isMoserVeselovSol_iff {n : ℕ} (lam : Fin n → ℝ) (N : ℕ)
    (Q Ω M : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsMoserVeselovSol lam N Q Ω M ↔
      (∀ k, 1 ≤ k → k ≤ N →
        Q k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        Ω k ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        Ω k = (Q k)ᵀ * Q (k - 1) ∧
        M k = (Ω k)ᵀ * Matrix.diagonal lam - Matrix.diagonal lam * Ω k) ∧
      (∀ k, 1 ≤ k → k < N → M (k + 1) = Ω k * M k * (Ω k)ᵀ) := by rfl

section SmoothMatrixCalculus
open scoped Matrix.Norms.Frobenius

/-- Reduced Lagrangian `l(Ω) = (1 / 2) ⟪Ω, J(Ω)⟫` on `so(n)` (L811–L815). -/
def rigidBodyReducedLagrangian {n : ℕ} (lam : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * soInner Ω (inertiaOp lam Ω)

lemma rigidBodyReducedLagrangian_def {n : ℕ} (lam : Fin n → ℝ) :
    rigidBodyReducedLagrangian lam = fun Ω ↦ (1 / 2 : ℝ) * soInner Ω (inertiaOp lam Ω) := by rfl

@[simp]
lemma rigidBodyReducedLagrangian_apply {n : ℕ} (lam : Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) :
    rigidBodyReducedLagrangian lam Ω = (1 / 2 : ℝ) * soInner Ω (inertiaOp lam Ω) := by rfl

/-- Left-invariant Lagrangian `L(Q, Q̇) = (1 / 2) ⟪Q⁻¹ Q̇, J(Q⁻¹ Q̇)⟫` on `T SO(n)`
(eq. `RBLag_group.eqn`, L818–L820). -/
def rigidBodyGroupLagrangian {n : ℕ} (lam : Fin n → ℝ)
    (Q Qdot : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  rigidBodyReducedLagrangian lam (Q⁻¹ * Qdot)

lemma rigidBodyGroupLagrangian_def {n : ℕ} (lam : Fin n → ℝ) :
    rigidBodyGroupLagrangian lam = fun Q Qdot ↦ rigidBodyReducedLagrangian lam (Q⁻¹ * Qdot) := by
  rfl

@[simp]
lemma rigidBodyGroupLagrangian_apply {n : ℕ} (lam : Fin n → ℝ)
    (Q Qdot : Matrix (Fin n) (Fin n) ℝ) :
    rigidBodyGroupLagrangian lam Q Qdot = rigidBodyReducedLagrangian lam (Q⁻¹ * Qdot) := by rfl

/-- Smooth rigid body optimal control cost `(1 / 4) ∫_0^T ⟪U(t), J(U(t))⟫ dt`. -/
def smoothRigidBodyCost {n : ℕ} (lam : Fin n → ℝ) (T : ℝ)
    (U : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..T, soInner (U t) (inertiaOp lam (U t))

lemma smoothRigidBodyCost_def {n : ℕ} (lam : Fin n → ℝ) (T : ℝ) :
    smoothRigidBodyCost lam T =
      fun U ↦ (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..T, soInner (U t) (inertiaOp lam (U t)) := by rfl

@[simp]
lemma smoothRigidBodyCost_apply {n : ℕ} (lam : Fin n → ℝ) (T : ℝ)
    (U : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    smoothRigidBodyCost lam T U =
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..T, soInner (U t) (inertiaOp lam (U t)) := by rfl

/-- Smooth machine-learning rigid body cost `(1 / 4) ∫_0^T ⟪U, J(U)⟫ dt + ∑_a φ(Qᵃ(T))`. -/
def smoothMLRigidBodyCost {n M : ℕ} (lam : Fin n → ℝ) (T : ℝ)
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Fin M → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  smoothRigidBodyCost lam T U + ∑ a : Fin M, φ (Q a T)

lemma smoothMLRigidBodyCost_def {n M : ℕ} (lam : Fin n → ℝ) (T : ℝ)
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    smoothMLRigidBodyCost (M := M) lam T φ =
      fun Q U ↦ smoothRigidBodyCost lam T U + ∑ a : Fin M, φ (Q a T) := by rfl

@[simp]
lemma smoothMLRigidBodyCost_apply {n M : ℕ} (lam : Fin n → ℝ) (T : ℝ)
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (Q : Fin M → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    smoothMLRigidBodyCost lam T φ Q U =
      smoothRigidBodyCost lam T U + ∑ a : Fin M, φ (Q a T) := by rfl

/-- Solution of the classical left-invariant `n`-dimensional rigid body equations on `s ⊆ ℝ`:
`Q̇ = Q Ω`, `Ṁ = [M, Ω] = M Ω - Ω M`, with `M = J(Ω)` and `Ω ∈ so(n)`. -/
def IsClassicalRigidBodySol {n : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q M Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ s,
    IsSkewMatrix (Ω t) ∧
    M t = inertiaOp lam (Ω t) ∧
    HasDerivAt Q (Q t * Ω t) t ∧
    HasDerivAt M (M t * Ω t - Ω t * M t) t

lemma isClassicalRigidBodySol_def {n : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q M Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsClassicalRigidBodySol lam s Q M Ω =
      ∀ t ∈ s,
        IsSkewMatrix (Ω t) ∧
        M t = inertiaOp lam (Ω t) ∧
        HasDerivAt Q (Q t * Ω t) t ∧
        HasDerivAt M (M t * Ω t - Ω t * M t) t := by rfl

@[simp]
lemma isClassicalRigidBodySol_iff {n : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q M Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsClassicalRigidBodySol lam s Q M Ω ↔
      ∀ t ∈ s,
        IsSkewMatrix (Ω t) ∧
        M t = inertiaOp lam (Ω t) ∧
        HasDerivAt Q (Q t * Ω t) t ∧
        HasDerivAt M (M t * Ω t - Ω t * M t) t := by rfl

/-- Solution of the symmetric representation of the `n`-dimensional rigid body equations on
`s ⊆ ℝ`: `Q̇ = Q U`, `Ṗ = P U`, with `U = J⁻¹(Qᵀ P - Pᵀ Q)`. -/
def IsSymRigidBodySol {n : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q P : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ s,
    let U := inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)
    HasDerivAt Q (Q t * U) t ∧ HasDerivAt P (P t * U) t

lemma isSymRigidBodySol_def {n : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsSymRigidBodySol lam s Q P =
      ∀ t ∈ s,
        let U := inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)
        HasDerivAt Q (Q t * U) t ∧ HasDerivAt P (P t * U) t := by rfl

@[simp]
lemma isSymRigidBodySol_iff {n : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsSymRigidBodySol lam s Q P ↔
      ∀ t ∈ s,
        HasDerivAt Q (Q t * inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)) t ∧
        HasDerivAt P (P t * inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)) t := by rfl

/-- Solution of the smooth machine-learning symmetric rigid body equations on `s ⊆ ℝ`:
`Q̇ᵃ = Qᵃ U`, `Ṗᵃ = Pᵃ U`, with `U = ∑_a J⁻¹((Qᵃ)ᵀ Pᵃ - (Pᵃ)ᵀ Qᵃ)`. -/
def IsSymMLRigidBodySol {n M : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q P : Fin M → ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ s,
    let U := ∑ a : Fin M, inertiaOpInv lam ((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t)
    ∀ a : Fin M, HasDerivAt (Q a) (Q a t * U) t ∧ HasDerivAt (P a) (P a t * U) t

lemma isSymMLRigidBodySol_def {n M : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q P : Fin M → ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsSymMLRigidBodySol lam s Q P =
      ∀ t ∈ s,
        let U := ∑ a : Fin M, inertiaOpInv lam ((Q a t)ᵀ * P a t - (P a t)ᵀ * Q a t)
        ∀ a : Fin M, HasDerivAt (Q a) (Q a t * U) t ∧ HasDerivAt (P a) (P a t * U) t := by rfl

@[simp]
lemma isSymMLRigidBodySol_iff {n M : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q P : Fin M → ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsSymMLRigidBodySol lam s Q P ↔
      ∀ t ∈ s, ∀ a : Fin M,
        HasDerivAt (Q a)
          (Q a t * ∑ b : Fin M, inertiaOpInv lam ((Q b t)ᵀ * P b t - (P b t)ᵀ * Q b t)) t ∧
        HasDerivAt (P a)
          (P a t * ∑ b : Fin M, inertiaOpInv lam ((Q b t)ᵀ * P b t - (P b t)ᵀ * Q b t)) t := by
  rfl

end SmoothMatrixCalculus

end RigidBodyDefs

/-! ### 4. Adjoint Orbits on Compact Real Forms (Section 3.4) -/

section AdjointOrbitDefs

/-- `ad`-invariance of an inner product on a real inner-product Lie algebra `𝔤`:
`⟪⁅x, y⁆, z⟫ = ⟪x, ⁅y, z⁆⟫` for all `x, y, z ∈ 𝔤` (satisfied in particular by the negative
Killing form on a compact real form of a complex semisimple Lie algebra, and by `soInner` on
`so(n)`). -/
def IsAdInvariantInner (𝔤 : Type*) [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] : Prop :=
  ∀ x y z : 𝔤, ⟪⁅x, y⁆, z⟫_ℝ = ⟪x, ⁅y, z⁆⟫_ℝ

lemma isAdInvariantInner_def (𝔤 : Type*) [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] :
    IsAdInvariantInner 𝔤 = ∀ x y z : 𝔤, ⟪⁅x, y⁆, z⟫_ℝ = ⟪x, ⁅y, z⁆⟫_ℝ := by rfl

@[simp]
lemma isAdInvariantInner_iff (𝔤 : Type*) [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] :
    IsAdInvariantInner 𝔤 ↔ ∀ x y z : 𝔤, ⟪⁅x, y⁆, z⟫_ℝ = ⟪x, ⁅y, z⁆⟫_ℝ := by rfl

/-- Pontryagin Hamiltonian `H(x, p, u) = ⟪p, ⁅x, u⁆⟫ - (1 / 2) ‖u‖² + V(x)` for variational
optimal control on adjoint orbits. -/
def adjointOrbitHam {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] (V : 𝔤 → ℝ) (x p u : 𝔤) : ℝ :=
  ⟪p, ⁅x, u⁆⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2 + V x

lemma adjointOrbitHam_def {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] (V : 𝔤 → ℝ) :
    adjointOrbitHam V = fun x p u ↦ ⟪p, ⁅x, u⁆⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2 + V x := by rfl

@[simp]
lemma adjointOrbitHam_apply {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] (V : 𝔤 → ℝ) (x p u : 𝔤) :
    adjointOrbitHam V x p u = ⟪p, ⁅x, u⁆⟫_ℝ - (1 / 2 : ℝ) * ‖u‖ ^ 2 + V x := by rfl

/-- Reduced optimal Hamiltonian `H*(x, p) = -(1 / 2) ⟪x, ⁅p, ⁅p, x⁆⁆⟫ + V(x)` along `u* = ⁅p, x⁆`.
-/
def adjointOrbitReducedHam {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] (V : 𝔤 → ℝ) (xp : 𝔤 × 𝔤) : ℝ :=
  -(1 / 2 : ℝ) * ⟪xp.1, ⁅xp.2, ⁅xp.2, xp.1⁆⁆⟫_ℝ + V xp.1

lemma adjointOrbitReducedHam_def {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] (V : 𝔤 → ℝ) :
    adjointOrbitReducedHam V =
      fun xp ↦ -(1 / 2 : ℝ) * ⟪xp.1, ⁅xp.2, ⁅xp.2, xp.1⁆⁆⟫_ℝ + V xp.1 := by rfl

@[simp]
lemma adjointOrbitReducedHam_apply {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤]
    [LieAlgebra.InnerProductLieAlgebra ℝ 𝔤] (V : 𝔤 → ℝ) (x p : 𝔤) :
    adjointOrbitReducedHam V (x, p) = -(1 / 2 : ℝ) * ⟪x, ⁅p, ⁅p, x⁆⁆⟫_ℝ + V x := by rfl

/-- Brockett's double-bracket potential `V(x) = -(1 / 2) ‖⁅x, n⁆‖²`. -/
def brockettPotential {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] (n x : 𝔤) : ℝ :=
  -(1 / 2 : ℝ) * ‖⁅x, n⁆‖ ^ 2

lemma brockettPotential_def {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] (n : 𝔤) :
    brockettPotential n = fun x ↦ -(1 / 2 : ℝ) * ‖⁅x, n⁆‖ ^ 2 := by rfl

@[simp]
lemma brockettPotential_apply {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] (n x : 𝔤) :
    brockettPotential n x = -(1 / 2 : ℝ) * ‖⁅x, n⁆‖ ^ 2 := by rfl

/-- Variational functional `η(x, u) = ∫_0^{tf} ((1 / 2) ‖u(t)‖² - V(x(t))) dt` on an adjoint orbit.
-/
def adjointOrbitCost {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    (V : 𝔤 → ℝ) (tf : ℝ) (x u : ℝ → 𝔤) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ((1 / 2 : ℝ) * ‖u t‖ ^ 2 - V (x t))

lemma adjointOrbitCost_def {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    (V : 𝔤 → ℝ) (tf : ℝ) :
    adjointOrbitCost V tf = fun x u ↦ ∫ t in (0 : ℝ)..tf, ((1 / 2 : ℝ) * ‖u t‖ ^ 2 - V (x t)) :=
  by rfl

@[simp]
lemma adjointOrbitCost_apply {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    (V : 𝔤 → ℝ) (tf : ℝ) (x u : ℝ → 𝔤) :
    adjointOrbitCost V tf x u = ∫ t in (0 : ℝ)..tf, ((1 / 2 : ℝ) * ‖u t‖ ^ 2 - V (x t)) := by rfl

/-- Multi-trajectory machine-learning functional on adjoint orbits:
`∫_0^T ((1 / 2) ‖u(t)‖² - ∑_a V(xᵃ(t))) dt + ∑_a φ(xᵃ(T))`. -/
def adjointOrbitMLCost {𝔤 : Type*} [NormedAddCommGroup 𝔤] {M : ℕ}
    (V φ : 𝔤 → ℝ) (T : ℝ) (x : Fin M → ℝ → 𝔤) (u : ℝ → 𝔤) : ℝ :=
  (∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖u t‖ ^ 2 - ∑ a : Fin M, V (x a t))) +
    ∑ a : Fin M, φ (x a T)

lemma adjointOrbitMLCost_def {𝔤 : Type*} [NormedAddCommGroup 𝔤] {M : ℕ}
    (V φ : 𝔤 → ℝ) (T : ℝ) :
    adjointOrbitMLCost (M := M) V φ T = fun x u ↦
      (∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖u t‖ ^ 2 - ∑ a : Fin M, V (x a t))) +
        ∑ a : Fin M, φ (x a T) := by rfl

@[simp]
lemma adjointOrbitMLCost_apply {𝔤 : Type*} [NormedAddCommGroup 𝔤] {M : ℕ}
    (V φ : 𝔤 → ℝ) (T : ℝ) (x : Fin M → ℝ → 𝔤) (u : ℝ → 𝔤) :
    adjointOrbitMLCost V φ T x u =
      (∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖u t‖ ^ 2 - ∑ a : Fin M, V (x a t))) +
        ∑ a : Fin M, φ (x a T) := by rfl

section CompactRealFormCarriers

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Wrapper equipping `soLieAlgebra n` with `soInner` as a `TauCeti.NormedLieRing` and
`LieAlgebra.InnerProductLieAlgebra ℝ`. -/
structure SoSpace (n : ℕ) where
  /-- Underlying element of `soLieAlgebra n`. -/
  toLie : soLieAlgebra n

namespace SoSpace

/-- Underlying `n × n` real skew-symmetric matrix of an element of `SoSpace n`. -/
def toMatrix {n : ℕ} (x : SoSpace n) : Matrix (Fin n) (Fin n) ℝ := x.toLie.1

/-- Every element of `SoSpace n` has a skew-symmetric underlying matrix. -/
theorem isSkew {n : ℕ} (x : SoSpace n) : IsSkewMatrix x.toMatrix :=
  mem_soLieAlgebra_iff.mp x.toLie.2

/-- Construct an element of `SoSpace n` from a skew-symmetric matrix. -/
def mkOfSkew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSkewMatrix A) : SoSpace n :=
  ⟨⟨A, mem_soLieAlgebra_iff.mpr hA⟩⟩

@[simp]
theorem toMatrix_mkOfSkew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSkewMatrix A) :
    (mkOfSkew hA).toMatrix = A := by rfl

/-- Extensionality for `SoSpace n` in terms of underlying matrices. -/
@[ext]
theorem ext {n : ℕ} {x y : SoSpace n} (h : x.toMatrix = y.toMatrix) : x = y := by
  cases x; cases y; congr 1; exact Subtype.ext h

private lemma soInner_self_nonneg {n : ℕ} (x : SoSpace n) : 0 ≤ soInner x.toLie.1 x.toLie.1 := by
  rw [← glInner_eq_soInner_of_skew (mem_soLieAlgebra_iff.mp x.toLie.2), glInner_eq_half_frobenius]
  open scoped Matrix.Norms.Frobenius in
  have hnn : 0 ≤ ⟪x.toLie.1, x.toLie.1⟫_ℝ := real_inner_self_nonneg; linarith

private lemma soInner_add_left_aux {n : ℕ} (x y z : Matrix (Fin n) (Fin n) ℝ) :
    soInner (x + y) z = soInner x z + soInner y z := by
  simp only [soInner_apply, Matrix.add_mul, Matrix.trace_add]; ring

private lemma soInner_smul_left_aux {n : ℕ} (r : ℝ) (x y : Matrix (Fin n) (Fin n) ℝ) :
    soInner (r • x) y = (starRingEnd ℝ) r * soInner x y := by
  simp only [conj_trivial, soInner_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring

/-- Canonical `PaperLib.NormedLieRing` structure on `SoSpace n` induced by `soInner`. -/
instance instNormedLieRing (n : ℕ) : PaperLib.NormedLieRing (SoSpace n) :=
  let _ : AddCommGroup (SoSpace n) :=
    { add := fun x y ↦ ⟨x.toLie + y.toLie⟩, zero := ⟨0⟩, neg := fun x ↦ ⟨-x.toLie⟩
      sub := fun x y ↦ ⟨x.toLie - y.toLie⟩, nsmul := fun k x ↦ ⟨k • x.toLie⟩
      zsmul := fun k x ↦ ⟨k • x.toLie⟩, add_assoc := fun _ _ _ ↦ congrArg mk (add_assoc _ _ _)
      zero_add := fun _ ↦ congrArg mk (zero_add _), add_zero := fun _ ↦ congrArg mk (add_zero _)
      nsmul_zero := fun _ ↦ congrArg mk (zero_nsmul _)
      nsmul_succ := fun _ _ ↦ congrArg mk (succ_nsmul _ _)
      zsmul_zero' := fun x ↦ congrArg mk (SubNegMonoid.zsmul_zero' x.toLie)
      zsmul_succ' := fun k x ↦ congrArg mk (SubNegMonoid.zsmul_succ' k x.toLie)
      zsmul_neg' := fun k x ↦ congrArg mk (SubNegMonoid.zsmul_neg' k x.toLie)
      neg_add_cancel := fun _ ↦ congrArg mk (neg_add_cancel _)
      sub_eq_add_neg := fun _ _ ↦ congrArg mk (sub_eq_add_neg _ _)
      add_comm := fun _ _ ↦ congrArg mk (add_comm _ _) }
  let _ : Module ℝ (SoSpace n) :=
    { smul := fun r x ↦ ⟨r • x.toLie⟩, one_smul := fun _ ↦ congrArg mk (one_smul _ _)
      mul_smul := fun _ _ _ ↦ congrArg mk (mul_smul _ _ _)
      smul_zero := fun _ ↦ congrArg mk (smul_zero _)
      zero_smul := fun _ ↦ congrArg mk (zero_smul _ _)
      smul_add := fun _ _ _ ↦ congrArg mk (smul_add _ _ _)
      add_smul := fun _ _ _ ↦ congrArg mk (add_smul _ _ _) }
  let cd : InnerProductSpace.Core ℝ (SoSpace n) :=
    { inner := fun x y ↦ soInner x.toLie.1 y.toLie.1
      conj_inner_symm := fun x y ↦ by
        simp only [conj_trivial, soInner_apply, Matrix.trace_mul_comm y.toLie.1 x.toLie.1]
      re_inner_nonneg := fun x ↦ by simpa only [RCLike.re_to_real] using soInner_self_nonneg x
      add_left := fun x y z ↦ by exact soInner_add_left_aux x.toLie.1 y.toLie.1 z.toLie.1
      smul_left := fun x y r ↦ by exact soInner_smul_left_aux r x.toLie.1 y.toLie.1
      definite := fun x hx ↦ by
        rw [← glInner_eq_soInner_of_skew (mem_soLieAlgebra_iff.mp x.toLie.2),
          glInner_eq_half_frobenius] at hx
        open scoped Matrix.Norms.Frobenius in
        have hf : ⟪x.toLie.1, x.toLie.1⟫_ℝ = 0 := by linarith
        exact congrArg mk (Subtype.ext (inner_self_eq_zero.mp hf)) }
  { toNormedAddCommGroup := cd.toNormedAddCommGroup, bracket := fun x y ↦ ⟨⁅x.toLie, y.toLie⁆⟩
    add_lie := fun _ _ _ ↦ congrArg mk (add_lie _ _ _), lie_self := fun _ ↦ congrArg mk (lie_self _)
    lie_add := fun _ _ _ ↦ congrArg mk (lie_add _ _ _)
    leibniz_lie := fun _ _ _ ↦ congrArg mk (leibniz_lie _ _ _)
    exists_norm_lie_le := by
      let : NormedAddCommGroup (SoSpace n) := cd.toNormedAddCommGroup
      let : NormedSpace ℝ (SoSpace n) :=
        { norm_smul_le := fun r x ↦ by
            change √(soInner (r • x.toLie.1) (r • x.toLie.1)) ≤
              |r| * √(soInner x.toLie.1 x.toLie.1)
            rw [show soInner (r • x.toLie.1) (r • x.toLie.1) =
                r ^ 2 * soInner x.toLie.1 x.toLie.1 by
                simp only [soInner_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
                  smul_eq_mul]; ring,
              Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs] }
      have : FiniteDimensional ℝ (SoSpace n) :=
        FiniteDimensional.of_injective
          ({ toFun := toMatrix, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
            SoSpace n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) fun _ _ h ↦ ext h
      let B : SoSpace n →ₗ[ℝ] SoSpace n →ₗ[ℝ] SoSpace n :=
        { toFun := fun x ↦
            { toFun := fun y ↦ ⟨⁅x.toLie, y.toLie⁆⟩
              map_add' := fun _ _ ↦ congrArg mk (lie_add _ _ _)
              map_smul' := fun _ _ ↦ congrArg mk (lie_smul _ _ _) }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ congrArg mk (add_lie _ _ _)
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ congrArg mk (smul_lie _ _ _) }
      exact PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B }

/-- Canonical `LieAlgebra.InnerProductLieAlgebra ℝ` structure on `SoSpace n`. -/
instance instInnerProductLieAlgebra (n : ℕ) : LieAlgebra.InnerProductLieAlgebra ℝ (SoSpace n) where
  smul r x := ⟨r • x.toLie⟩
  one_smul _ := congrArg mk (one_smul _ _); mul_smul _ _ _ := congrArg mk (mul_smul _ _ _)
  smul_zero _ := congrArg mk (smul_zero _); smul_add _ _ _ := congrArg mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg mk (add_smul _ _ _); zero_smul _ := congrArg mk (zero_smul _ _)
  norm_smul_le r x := by
    change √(soInner (r • x.toLie.1) (r • x.toLie.1)) ≤ |r| * √(soInner x.toLie.1 x.toLie.1)
    rw [show soInner (r • x.toLie.1) (r • x.toLie.1) = r ^ 2 * soInner x.toLie.1 x.toLie.1 by
        simp only [soInner_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]; ring, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  inner x y := soInner x.toLie.1 y.toLie.1
  norm_sq_eq_re_inner x := by
    change (√(soInner x.toLie.1 x.toLie.1)) ^ 2 = soInner x.toLie.1 x.toLie.1
    exact Real.sq_sqrt (soInner_self_nonneg x)
  conj_inner_symm x y := by
    simp only [conj_trivial, soInner_apply, Matrix.trace_mul_comm y.toLie.1 x.toLie.1]
  add_left x y z := by exact soInner_add_left_aux x.toLie.1 y.toLie.1 z.toLie.1
  smul_left x y r := by exact soInner_smul_left_aux r x.toLie.1 y.toLie.1
  lie_smul c x y := congrArg mk (lie_smul c x.toLie y.toLie)

@[simp]
theorem toMatrix_zero {n : ℕ} : (0 : SoSpace n).toMatrix = 0 := by rfl

@[simp]
theorem toMatrix_add {n : ℕ} (x y : SoSpace n) :
    (x + y).toMatrix = x.toMatrix + y.toMatrix := by rfl

@[simp]
theorem toMatrix_neg {n : ℕ} (x : SoSpace n) : (-x).toMatrix = -x.toMatrix := by rfl

@[simp]
theorem toMatrix_sub {n : ℕ} (x y : SoSpace n) :
    (x - y).toMatrix = x.toMatrix - y.toMatrix := by rfl

@[simp]
theorem toMatrix_smul {n : ℕ} (c : ℝ) (x : SoSpace n) :
    (c • x).toMatrix = c • x.toMatrix := by rfl

@[simp]
theorem toMatrix_lie {n : ℕ} (x y : SoSpace n) :
    ⁅x, y⁆.toMatrix = x.toMatrix * y.toMatrix - y.toMatrix * x.toMatrix := by rfl

/-- The inner product on `SoSpace n` is `soInner`. -/
@[simp]
theorem inner_eq_soInner {n : ℕ} (x y : SoSpace n) :
    ⟪x, y⟫_ℝ = soInner x.toMatrix y.toMatrix := by rfl

/-- `SoSpace n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (SoSpace n) :=
  FiniteDimensional.of_injective
    ({ toFun := toMatrix, map_add' := toMatrix_add, map_smul' := toMatrix_smul } :
      SoSpace n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) fun _ _ h ↦ ext h

end SoSpace

/-- The Killing-type inner product `soInner` on `SoSpace n` is `ad`-invariant. -/
theorem isAdInvariantInner_soSpace (n : ℕ) : IsAdInvariantInner (SoSpace n) := by
  rw [isAdInvariantInner_iff]; intro x y z
  simp only [SoSpace.inner_eq_soInner, SoSpace.toMatrix_lie, soInner_apply, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm y.toMatrix (x.toMatrix * z.toMatrix), Matrix.mul_assoc]

/-- Wrapper equipping any real Lie algebra `𝔤` with negative-definite Killing form
`killingForm ℝ 𝔤` with the canonical `ad`-invariant inner product `-killingForm ℝ 𝔤`. -/
structure CompactLieForm (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (hneg : ∀ x : 𝔤, x ≠ 0 → killingForm ℝ 𝔤 x x < 0) where
  /-- Underlying element of the Lie algebra `𝔤`. -/
  toLie : 𝔤

namespace CompactLieForm
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {hneg : ∀ x : 𝔤, x ≠ 0 → killingForm ℝ 𝔤 x x < 0}

/-- Extensionality for `CompactLieForm 𝔤 hneg`. -/
@[ext]
theorem ext {x y : CompactLieForm 𝔤 hneg} (h : x.toLie = y.toLie) : x = y := by
  cases x; cases y; congr

private lemma neg_killing_self_nonneg (x : CompactLieForm 𝔤 hneg) :
    0 ≤ -killingForm ℝ 𝔤 x.toLie x.toLie := by
  by_cases hx : x.toLie = 0 <;> [simp [hx]; exact neg_nonneg.mpr (hneg x.toLie hx).le]

/-- Canonical `PaperLib.NormedLieRing` structure on `CompactLieForm 𝔤 hneg`. -/
instance instNormedLieRing : PaperLib.NormedLieRing (CompactLieForm 𝔤 hneg) :=
  let _ : AddCommGroup (CompactLieForm 𝔤 hneg) :=
    { add := fun x y ↦ ⟨x.toLie + y.toLie⟩, zero := ⟨0⟩, neg := fun x ↦ ⟨-x.toLie⟩
      sub := fun x y ↦ ⟨x.toLie - y.toLie⟩, nsmul := fun k x ↦ ⟨k • x.toLie⟩
      zsmul := fun k x ↦ ⟨k • x.toLie⟩, add_assoc := fun _ _ _ ↦ congrArg mk (add_assoc _ _ _)
      zero_add := fun _ ↦ congrArg mk (zero_add _), add_zero := fun _ ↦ congrArg mk (add_zero _)
      nsmul_zero := fun _ ↦ congrArg mk (zero_nsmul _)
      nsmul_succ := fun _ _ ↦ congrArg mk (succ_nsmul _ _)
      zsmul_zero' := fun x ↦ congrArg mk (SubNegMonoid.zsmul_zero' x.toLie)
      zsmul_succ' := fun k x ↦ congrArg mk (SubNegMonoid.zsmul_succ' k x.toLie)
      zsmul_neg' := fun k x ↦ congrArg mk (SubNegMonoid.zsmul_neg' k x.toLie)
      neg_add_cancel := fun _ ↦ congrArg mk (neg_add_cancel _)
      sub_eq_add_neg := fun _ _ ↦ congrArg mk (sub_eq_add_neg _ _)
      add_comm := fun _ _ ↦ congrArg mk (add_comm _ _) }
  let _ : Module ℝ (CompactLieForm 𝔤 hneg) :=
    { smul := fun r x ↦ ⟨r • x.toLie⟩, one_smul := fun _ ↦ congrArg mk (one_smul _ _)
      mul_smul := fun _ _ _ ↦ congrArg mk (mul_smul _ _ _)
      smul_zero := fun _ ↦ congrArg mk (smul_zero _)
      zero_smul := fun _ ↦ congrArg mk (zero_smul _ _)
      smul_add := fun _ _ _ ↦ congrArg mk (smul_add _ _ _)
      add_smul := fun _ _ _ ↦ congrArg mk (add_smul _ _ _) }
  let cd : InnerProductSpace.Core ℝ (CompactLieForm 𝔤 hneg) :=
    { inner := fun x y ↦ -killingForm ℝ 𝔤 x.toLie y.toLie
      conj_inner_symm := fun x y ↦ by
        simp only [conj_trivial, LieModule.traceForm_comm ℝ 𝔤 𝔤 y.toLie x.toLie]
      re_inner_nonneg := fun x ↦ by simpa only [RCLike.re_to_real] using neg_killing_self_nonneg x
      add_left := fun x y z ↦ by
        change -killingForm ℝ 𝔤 (x.toLie + y.toLie) z.toLie = _
        simp only [map_add, LinearMap.add_apply, neg_add]
      smul_left := fun x y r ↦ by
        change -killingForm ℝ 𝔤 (r • x.toLie) y.toLie = _
        simp only [conj_trivial, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_neg]
      definite := fun x hx ↦ by
        by_contra hne; exact (neg_pos.mpr (hneg x.toLie fun h ↦ hne (congrArg mk h))).ne' hx }
  { toNormedAddCommGroup := cd.toNormedAddCommGroup, bracket := fun x y ↦ ⟨⁅x.toLie, y.toLie⁆⟩
    add_lie := fun _ _ _ ↦ congrArg mk (add_lie _ _ _), lie_self := fun _ ↦ congrArg mk (lie_self _)
    lie_add := fun _ _ _ ↦ congrArg mk (lie_add _ _ _)
    leibniz_lie := fun _ _ _ ↦ congrArg mk (leibniz_lie _ _ _)
    exists_norm_lie_le := by
      let : NormedAddCommGroup (CompactLieForm 𝔤 hneg) := cd.toNormedAddCommGroup
      let : NormedSpace ℝ (CompactLieForm 𝔤 hneg) :=
        { norm_smul_le := fun r x ↦ by
            change √(-killingForm ℝ 𝔤 (r • x.toLie) (r • x.toLie)) ≤
              |r| * √(-killingForm ℝ 𝔤 x.toLie x.toLie)
            rw [show -killingForm ℝ 𝔤 (r • x.toLie) (r • x.toLie) =
                r ^ 2 * (-killingForm ℝ 𝔤 x.toLie x.toLie) by
                simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring,
              Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs] }
      classical
      by_cases hfin : ∃ s : Finset 𝔤, Nonempty (Module.Basis s ℝ 𝔤)
      · rcases hfin with ⟨s, ⟨b⟩⟩
        have : Module.Finite ℝ 𝔤 := Module.Finite.of_basis b
        have : FiniteDimensional ℝ (CompactLieForm 𝔤 hneg) :=
          FiniteDimensional.of_injective
            ({ toFun := toLie, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
              CompactLieForm 𝔤 hneg →ₗ[ℝ] 𝔤) fun _ _ h ↦ ext h
        let B : CompactLieForm 𝔤 hneg →ₗ[ℝ] CompactLieForm 𝔤 hneg →ₗ[ℝ]
            CompactLieForm 𝔤 hneg :=
          { toFun := fun x ↦
              { toFun := fun y ↦ ⟨⁅x.toLie, y.toLie⁆⟩
                map_add' := fun _ _ ↦ congrArg mk (lie_add _ _ _)
                map_smul' := fun _ _ ↦ congrArg mk (lie_smul _ _ _) }
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ congrArg mk (add_lie _ _ _)
            map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ congrArg mk (smul_lie _ _ _) }
        exact PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B
      · refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
        have htr : LinearMap.trace ℝ 𝔤 = 0 := by simp [LinearMap.trace, hfin]
        have hx0 : x.toLie = 0 := by
          by_contra hx
          have hlt := hneg x.toLie hx
          simp [killingForm, LieModule.traceForm, htr] at hlt
        have hbr : (⟨⁅x.toLie, y.toLie⁆⟩ : CompactLieForm 𝔤 hneg) = 0 := by
          ext; simp [hx0]; rfl
        rw [hbr, norm_zero]
        positivity }

/-- Canonical `LieAlgebra.InnerProductLieAlgebra ℝ` structure on `CompactLieForm 𝔤 hneg`. -/
instance instInnerProductLieAlgebra :
    LieAlgebra.InnerProductLieAlgebra ℝ (CompactLieForm 𝔤 hneg) where
  smul r x := ⟨r • x.toLie⟩
  one_smul _ := congrArg mk (one_smul _ _); mul_smul _ _ _ := congrArg mk (mul_smul _ _ _)
  smul_zero _ := congrArg mk (smul_zero _); smul_add _ _ _ := congrArg mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg mk (add_smul _ _ _); zero_smul _ := congrArg mk (zero_smul _ _)
  norm_smul_le r x := by
    change √(-killingForm ℝ 𝔤 (r • x.toLie) (r • x.toLie)) ≤
      |r| * √(-killingForm ℝ 𝔤 x.toLie x.toLie)
    rw [show -killingForm ℝ 𝔤 (r • x.toLie) (r • x.toLie) =
        r ^ 2 * (-killingForm ℝ 𝔤 x.toLie x.toLie) by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  inner x y := -killingForm ℝ 𝔤 x.toLie y.toLie
  norm_sq_eq_re_inner x := by
    change (√(-killingForm ℝ 𝔤 x.toLie x.toLie)) ^ 2 = -killingForm ℝ 𝔤 x.toLie x.toLie
    exact Real.sq_sqrt (neg_killing_self_nonneg x)
  conj_inner_symm x y := by
    simp only [conj_trivial, LieModule.traceForm_comm ℝ 𝔤 𝔤 y.toLie x.toLie]
  add_left x y z := by
    change -killingForm ℝ 𝔤 (x.toLie + y.toLie) z.toLie = _
    simp only [map_add, LinearMap.add_apply, neg_add]
  smul_left x y r := by
    change -killingForm ℝ 𝔤 (r • x.toLie) y.toLie = _
    simp only [conj_trivial, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_neg]
  lie_smul c x y := congrArg mk (lie_smul c x.toLie y.toLie)

@[simp]
theorem toLie_zero : (0 : CompactLieForm 𝔤 hneg).toLie = 0 := by rfl

@[simp]
theorem toLie_add (x y : CompactLieForm 𝔤 hneg) :
    (x + y).toLie = x.toLie + y.toLie := by rfl

@[simp]
theorem toLie_neg (x : CompactLieForm 𝔤 hneg) : (-x).toLie = -x.toLie := by rfl

@[simp]
theorem toLie_smul (c : ℝ) (x : CompactLieForm 𝔤 hneg) :
    (c • x).toLie = c • x.toLie := by rfl

@[simp]
theorem toLie_lie (x y : CompactLieForm 𝔤 hneg) :
    ⁅x, y⁆.toLie = ⁅x.toLie, y.toLie⁆ := by rfl

/-- The inner product on `CompactLieForm 𝔤 hneg` is `-killingForm ℝ 𝔤`. -/
@[simp]
theorem inner_eq_neg_killingForm (x y : CompactLieForm 𝔤 hneg) :
    ⟪x, y⟫_ℝ = -killingForm ℝ 𝔤 x.toLie y.toLie := by rfl

/-- `CompactLieForm 𝔤 hneg` is finite-dimensional whenever `𝔤` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional ℝ 𝔤] :
    FiniteDimensional ℝ (CompactLieForm 𝔤 hneg) :=
  FiniteDimensional.of_injective
    ({ toFun := toLie, map_add' := toLie_add, map_smul' := toLie_smul } :
      CompactLieForm 𝔤 hneg →ₗ[ℝ] 𝔤) fun _ _ h ↦ ext h

end CompactLieForm

/-- The negative Killing form on any compact real form satisfies `IsAdInvariantInner`. -/
theorem isAdInvariantInner_compactLieForm {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (hneg : ∀ x : 𝔤, x ≠ 0 → killingForm ℝ 𝔤 x x < 0) :
    IsAdInvariantInner (CompactLieForm 𝔤 hneg) := by
  rw [isAdInvariantInner_iff]; intro x y z
  simp only [CompactLieForm.inner_eq_neg_killingForm, CompactLieForm.toLie_lie, killingForm]
  rw [LieModule.traceForm_apply_lie_apply ℝ 𝔤 𝔤 x.toLie y.toLie z.toLie]

end CompactRealFormCarriers

end AdjointOrbitDefs

end Papers.arxiv_2404_06556
