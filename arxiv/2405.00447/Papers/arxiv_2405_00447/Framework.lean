module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. J. J. Heuts, M. C. F. Donkers, "A
   Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations",
   arXiv:2405.00447 (v1), https://arxiv.org/abs/2405.00447v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Modelling and Convex Relaxation Framework for Power-Network Optimal Control

This module formalizes, under standard Lean axioms, the discrete-time power-network optimal
control modelling framework and its convex relaxation for energy-management and eco-driving
problems: (1) sigma index types `StateIdx` and `InputIdx` with block slicing/assembly equivalences;
(2) the canonical `PowerNetworkOCP` problem, `Trajectory` vector space, and linear `objective`;
(3) polyhedral (`IsOmegaFeasible`), network (`IsNetworkFeasible`), nonconvex, and relaxed
feasibility, partial Lagrangian, `EReal` optimal values (`pNC`, `pCR`, `dCR`), and weak duality
`dCR ≤ pCR ≤ pNC`; (4) structural assumptions (`ReqConvex`, `ReqStrictDecOutput`,
`ReqNonnegCostAndGain`, `ReqStrictPosCostAndGain`, `ReqNoSelfLoop`, `ReqFullRowRank`) and implicit
converter Jacobians; and (5) the `Optimization.NonlinearProgram` bridge `toRelaxedNLP` with
branchwise Fréchet derivative formulas.

## Main declarations

- `Papers.arxiv_2405_00447.StateIdx`, `Papers.arxiv_2405_00447.InputIdx`,
  `Papers.arxiv_2405_00447.subsysState`, `Papers.arxiv_2405_00447.subsysInput`,
  `Papers.arxiv_2405_00447.ofSubsysState`, `Papers.arxiv_2405_00447.ofSubsysInput`.
- `Papers.arxiv_2405_00447.PowerNetworkOCP`, `Papers.arxiv_2405_00447.Trajectory`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.objective`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.IsNonconvexFeasible`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.IsRelaxedFeasible`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.partialLagrangian`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.pNC`, `Papers.arxiv_2405_00447.PowerNetworkOCP.pCR`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.dCR`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.dCR_le_pCR`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.pCR_le_pNC`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.dCR_le_pNC`.
- `Papers.arxiv_2405_00447.PowerNetworkOCP.ReqConvex`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.ReqStrictDecOutput`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.ReqNonnegCostAndGain`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.ReqStrictPosCostAndGain`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.ReqNoSelfLoop`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.implicitInputJac`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.implicitStateJac`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.ReqFullRowRank`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.toRelaxedNLP`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.toRelaxedNLP_isFeasible_iff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`):
- `\label{sec:modelling-framework}`, `\label{eq:nonconvex-opt}`:
  `StateIdx`, `InputIdx`, `PowerNetworkOCP`, `Trajectory`, `PowerNetworkOCP.objective`,
  `PowerNetworkOCP.objective_eq_sum_subsys`, `PowerNetworkOCP.IsNonconvexFeasible`,
  `PowerNetworkOCP.pNC`.
- `\label{sec:solution-framework}` (Requirements i–v): `PowerNetworkOCP.subsysBox`,
  `PowerNetworkOCP.ReqConvex`, `PowerNetworkOCP.ReqStrictDecOutput`,
  `PowerNetworkOCP.ReqNonnegCostAndGain`, `PowerNetworkOCP.ReqStrictPosCostAndGain`,
  `PowerNetworkOCP.ReqNoSelfLoop`, `PowerNetworkOCP.implicitInputJac`,
  `PowerNetworkOCP.implicitStateJac`, `PowerNetworkOCP.ReqFullRowRank`.
- `\label{eq:NLLP_rel}` and `\label{eq:dual}`: `PowerNetworkOCP.IsRelaxedFeasible`,
  `PowerNetworkOCP.IsOmegaFeasible`, `PowerNetworkOCP.partialLagrangian`, `PowerNetworkOCP.pCR`,
  `PowerNetworkOCP.dCR`, `PowerNetworkOCP.dCR_le_pCR`, `PowerNetworkOCP.pCR_le_pNC`,
  `PowerNetworkOCP.dCR_le_pNC`, `PowerNetworkOCP.toRelaxedNLP`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2405_00447

/-! ### 1. Subsystem and Stacked Vector Indexing -/

/-- Stacked buffer state index `Σ m : Fin M, Fin (nx m)` across `M` subsystems. -/
abbrev StateIdx {M : ℕ} (nx : Fin M → ℕ) : Type := Σ m : Fin M, Fin (nx m)
theorem stateIdx_def {M : ℕ} (nx : Fin M → ℕ) : StateIdx nx = (Σ m : Fin M, Fin (nx m)) := rfl

/-- Stacked converter input index `Σ m : Fin M, Fin (nu m)` across `M` subsystems. -/
abbrev InputIdx {M : ℕ} (nu : Fin M → ℕ) : Type := Σ m : Fin M, Fin (nu m)
theorem inputIdx_def {M : ℕ} (nu : Fin M → ℕ) : InputIdx nu = (Σ m : Fin M, Fin (nu m)) := rfl

section Indexing
variable {M : ℕ} {nx nu : Fin M → ℕ}

/-- Extracts the `m`-th subsystem state slice from a stacked state vector `x`. -/
def subsysState (x : StateIdx nx → ℝ) (m : Fin M) : Fin (nx m) → ℝ := fun i ↦ x ⟨m, i⟩
theorem subsysState_def (x : StateIdx nx → ℝ) (m : Fin M) : subsysState x m = fun i ↦ x ⟨m, i⟩ :=
  rfl
@[simp, grind =] theorem subsysState_apply (x : StateIdx nx → ℝ) (m : Fin M) (i : Fin (nx m)) :
    subsysState x m i = x ⟨m, i⟩ := rfl
@[simp] theorem subsysState_zero (m : Fin M) : subsysState (0 : StateIdx nx → ℝ) m = 0 := rfl
@[simp] theorem subsysState_add (x y : StateIdx nx → ℝ) (m : Fin M) :
    subsysState (x + y) m = subsysState x m + subsysState y m := rfl
@[simp] theorem subsysState_sub (x y : StateIdx nx → ℝ) (m : Fin M) :
    subsysState (x - y) m = subsysState x m - subsysState y m := rfl
@[simp] theorem subsysState_neg (x : StateIdx nx → ℝ) (m : Fin M) :
    subsysState (-x) m = -subsysState x m := rfl
@[simp] theorem subsysState_smul (c : ℝ) (x : StateIdx nx → ℝ) (m : Fin M) :
    subsysState (c • x) m = c • subsysState x m := rfl

/-- Extracts the `m`-th subsystem input slice from a stacked input vector `u`. -/
def subsysInput (u : InputIdx nu → ℝ) (m : Fin M) : Fin (nu m) → ℝ := fun i ↦ u ⟨m, i⟩
theorem subsysInput_def (u : InputIdx nu → ℝ) (m : Fin M) : subsysInput u m = fun i ↦ u ⟨m, i⟩ :=
  rfl
@[simp, grind =] theorem subsysInput_apply (u : InputIdx nu → ℝ) (m : Fin M) (i : Fin (nu m)) :
    subsysInput u m i = u ⟨m, i⟩ := rfl
@[simp] theorem subsysInput_zero (m : Fin M) : subsysInput (0 : InputIdx nu → ℝ) m = 0 := rfl
@[simp] theorem subsysInput_add (u v : InputIdx nu → ℝ) (m : Fin M) :
    subsysInput (u + v) m = subsysInput u m + subsysInput v m := rfl
@[simp] theorem subsysInput_sub (u v : InputIdx nu → ℝ) (m : Fin M) :
    subsysInput (u - v) m = subsysInput u m - subsysInput v m := rfl
@[simp] theorem subsysInput_neg (u : InputIdx nu → ℝ) (m : Fin M) :
    subsysInput (-u) m = -subsysInput u m := rfl
@[simp] theorem subsysInput_smul (c : ℝ) (u : InputIdx nu → ℝ) (m : Fin M) :
    subsysInput (c • u) m = c • subsysInput u m := rfl

/-- Linear equivalence assembling subsystem state vectors into a stacked state vector. -/
def ofSubsysState : (∀ m : Fin M, Fin (nx m) → ℝ) ≃ₗ[ℝ] (StateIdx nx → ℝ) where
  toFun x idx := x idx.1 idx.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x m := subsysState x m
  left_inv _ := rfl
  right_inv x := by ext ⟨m, i⟩; rfl

theorem ofSubsysState_def (x : ∀ m : Fin M, Fin (nx m) → ℝ) (idx : StateIdx nx) :
    ofSubsysState x idx = x idx.1 idx.2 := rfl
@[simp, grind =] theorem ofSubsysState_apply (x : ∀ m : Fin M, Fin (nx m) → ℝ) (idx : StateIdx nx) :
    ofSubsysState x idx = x idx.1 idx.2 := rfl
@[simp, grind =] theorem subsysState_ofSubsysState (x : ∀ m : Fin M, Fin (nx m) → ℝ) (m : Fin M) :
    subsysState (ofSubsysState x) m = x m := rfl
@[simp, grind =] theorem ofSubsysState_subsysState (x : StateIdx nx → ℝ) :
    ofSubsysState (subsysState x) = x := ofSubsysState.right_inv x
@[simp, grind =] theorem ofSubsysState_symm_apply (x : StateIdx nx → ℝ) (m : Fin M) :
    ofSubsysState.symm x m = subsysState x m := rfl

/-- Linear equivalence assembling subsystem input vectors into a stacked input vector. -/
def ofSubsysInput : (∀ m : Fin M, Fin (nu m) → ℝ) ≃ₗ[ℝ] (InputIdx nu → ℝ) where
  toFun u idx := u idx.1 idx.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u m := subsysInput u m
  left_inv _ := rfl
  right_inv u := by ext ⟨m, i⟩; rfl

theorem ofSubsysInput_def (u : ∀ m : Fin M, Fin (nu m) → ℝ) (idx : InputIdx nu) :
    ofSubsysInput u idx = u idx.1 idx.2 := rfl
@[simp, grind =] theorem ofSubsysInput_apply (u : ∀ m : Fin M, Fin (nu m) → ℝ) (idx : InputIdx nu) :
    ofSubsysInput u idx = u idx.1 idx.2 := rfl
@[simp, grind =] theorem subsysInput_ofSubsysInput (u : ∀ m : Fin M, Fin (nu m) → ℝ) (m : Fin M) :
    subsysInput (ofSubsysInput u) m = u m := rfl
@[simp, grind =] theorem ofSubsysInput_subsysInput (u : InputIdx nu → ℝ) :
    ofSubsysInput (subsysInput u) = u := ofSubsysInput.right_inv u
@[simp, grind =] theorem ofSubsysInput_symm_apply (u : InputIdx nu → ℝ) (m : Fin M) :
    ofSubsysInput.symm u m = subsysInput u m := rfl

/-- Block decomposition of the Euclidean dot product on stacked state vectors across subsystems. -/
theorem dotProduct_stateIdx (x y : StateIdx nx → ℝ) :
    dotProduct x y = ∑ m : Fin M, dotProduct (subsysState x m) (subsysState y m) := by
  simp only [dotProduct, Fintype.sum_sigma, subsysState_apply]

/-- Block decomposition of the Euclidean dot product on stacked input vectors across subsystems. -/
theorem dotProduct_inputIdx (a u : InputIdx nu → ℝ) :
    dotProduct a u = ∑ m : Fin M, dotProduct (subsysInput a m) (subsysInput u m) := by
  simp only [dotProduct, Fintype.sum_sigma, subsysInput_apply]

end Indexing

/-! ### 2. Canonical Power-Network Optimal Control Problem and Trajectory Carrier -/

/-- Canonical discrete-time optimal control problem over a power network of `M` subsystems,
`J` interconnection nodes, and discrete horizon length `K`. -/
@[ext]
structure PowerNetworkOCP (M J K : ℕ) (nx nu : Fin M → ℕ) where
  /-- Stage cost weight vector on stacked converter inputs. -/
  a : InputIdx nu → ℝ
  /-- Stage cost weight vector on scalar converter outputs. -/
  b : Fin M → ℝ
  /-- Nonlinear converter relation `h m xm um ym` for each subsystem `m`. -/
  h : ∀ m : Fin M, (Fin (nx m) → ℝ) → (Fin (nu m) → ℝ) → ℝ → ℝ
  /-- Stacked buffer state transition matrix. -/
  A : Matrix (StateIdx nx) (StateIdx nx) ℝ
  /-- Stacked buffer input matrix. -/
  B : Matrix (StateIdx nx) (InputIdx nu) ℝ
  /-- Initial stacked buffer state at time step `0`. -/
  xInit : StateIdx nx → ℝ
  /-- Known additive buffer disturbance signal over the horizon. -/
  f : Fin K → StateIdx nx → ℝ
  /-- Network node interconnection matrix for buffer states. -/
  E : Matrix (Fin J) (StateIdx nx) ℝ
  /-- Network node interconnection matrix for converter inputs. -/
  F : Matrix (Fin J) (InputIdx nu) ℝ
  /-- Network node interconnection matrix for scalar converter outputs. -/
  G : Matrix (Fin J) (Fin M) ℝ
  /-- Known exogenous power load signal at the network nodes over the horizon. -/
  v : Fin K → Fin J → ℝ
  /-- Node dissipativity indicator: `true` for dissipative nodes (`0 ≤ s k j`) and `false` for
  conservative nodes (`s k j = 0`). -/
  isDissipative : Fin J → Bool
  /-- Lower bounds on stacked buffer states over steps `0, ..., K`. -/
  xLower : Fin (K + 1) → StateIdx nx → ℝ
  /-- Upper bounds on stacked buffer states over steps `0, ..., K`. -/
  xUpper : Fin (K + 1) → StateIdx nx → ℝ
  /-- Lower bounds on stacked converter inputs over steps `0, ..., K - 1`. -/
  uLower : Fin K → InputIdx nu → ℝ
  /-- Upper bounds on stacked converter inputs over steps `0, ..., K - 1`. -/
  uUpper : Fin K → InputIdx nu → ℝ

/-- Primal trajectory `(x, u, y, s)` over horizon `K` for a power-network optimal control
problem. -/
@[ext]
structure Trajectory (M J K : ℕ) (nx nu : Fin M → ℕ) where
  /-- Stacked buffer state trajectory over steps `0, ..., K`. -/
  x : Fin (K + 1) → StateIdx nx → ℝ
  /-- Stacked converter input trajectory over steps `0, ..., K - 1`. -/
  u : Fin K → InputIdx nu → ℝ
  /-- Scalar converter output trajectory over steps `0, ..., K - 1`. -/
  y : Fin K → Fin M → ℝ
  /-- Network node dissipation slack trajectory over steps `0, ..., K - 1`. -/
  s : Fin K → Fin J → ℝ

namespace Trajectory
section Module
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Zero trajectory with all components identically zero. -/
instance instZero : Zero (Trajectory M J K nx nu) := ⟨⟨0, 0, 0, 0⟩⟩
/-- Componentwise addition of trajectories. -/
instance instAdd : Add (Trajectory M J K nx nu) :=
  ⟨fun w₁ w₂ ↦ ⟨w₁.x + w₂.x, w₁.u + w₂.u, w₁.y + w₂.y, w₁.s + w₂.s⟩⟩
/-- Componentwise negation of trajectories. -/
instance instNeg : Neg (Trajectory M J K nx nu) := ⟨fun w ↦ ⟨-w.x, -w.u, -w.y, -w.s⟩⟩
/-- Componentwise subtraction of trajectories. -/
instance instSub : Sub (Trajectory M J K nx nu) :=
  ⟨fun w₁ w₂ ↦ ⟨w₁.x - w₂.x, w₁.u - w₂.u, w₁.y - w₂.y, w₁.s - w₂.s⟩⟩
instance instSMulNat : SMul ℕ (Trajectory M J K nx nu) :=
  ⟨fun n w ↦ ⟨n • w.x, n • w.u, n • w.y, n • w.s⟩⟩
instance instSMulInt : SMul ℤ (Trajectory M J K nx nu) :=
  ⟨fun n w ↦ ⟨n • w.x, n • w.u, n • w.y, n • w.s⟩⟩
/-- Componentwise real scalar multiplication on trajectories. -/
instance instSMulReal : SMul ℝ (Trajectory M J K nx nu) :=
  ⟨fun c w ↦ ⟨c • w.x, c • w.u, c • w.y, c • w.s⟩⟩

@[simp, grind =] theorem zero_x : (0 : Trajectory M J K nx nu).x = 0 := rfl
@[simp, grind =] theorem zero_u : (0 : Trajectory M J K nx nu).u = 0 := rfl
@[simp, grind =] theorem zero_y : (0 : Trajectory M J K nx nu).y = 0 := rfl
@[simp, grind =] theorem zero_s : (0 : Trajectory M J K nx nu).s = 0 := rfl
@[simp, grind =] theorem add_x (w₁ w₂ : Trajectory M J K nx nu) : (w₁ + w₂).x = w₁.x + w₂.x := rfl
@[simp, grind =] theorem add_u (w₁ w₂ : Trajectory M J K nx nu) : (w₁ + w₂).u = w₁.u + w₂.u := rfl
@[simp, grind =] theorem add_y (w₁ w₂ : Trajectory M J K nx nu) : (w₁ + w₂).y = w₁.y + w₂.y := rfl
@[simp, grind =] theorem add_s (w₁ w₂ : Trajectory M J K nx nu) : (w₁ + w₂).s = w₁.s + w₂.s := rfl
@[simp, grind =] theorem neg_x (w : Trajectory M J K nx nu) : (-w).x = -w.x := rfl
@[simp, grind =] theorem neg_u (w : Trajectory M J K nx nu) : (-w).u = -w.u := rfl
@[simp, grind =] theorem neg_y (w : Trajectory M J K nx nu) : (-w).y = -w.y := rfl
@[simp, grind =] theorem neg_s (w : Trajectory M J K nx nu) : (-w).s = -w.s := rfl
@[simp, grind =] theorem sub_x (w₁ w₂ : Trajectory M J K nx nu) : (w₁ - w₂).x = w₁.x - w₂.x := rfl
@[simp, grind =] theorem sub_u (w₁ w₂ : Trajectory M J K nx nu) : (w₁ - w₂).u = w₁.u - w₂.u := rfl
@[simp, grind =] theorem sub_y (w₁ w₂ : Trajectory M J K nx nu) : (w₁ - w₂).y = w₁.y - w₂.y := rfl
@[simp, grind =] theorem sub_s (w₁ w₂ : Trajectory M J K nx nu) : (w₁ - w₂).s = w₁.s - w₂.s := rfl
@[simp, grind =] theorem smul_x (c : ℝ) (w : Trajectory M J K nx nu) : (c • w).x = c • w.x := rfl
@[simp, grind =] theorem smul_u (c : ℝ) (w : Trajectory M J K nx nu) : (c • w).u = c • w.u := rfl
@[simp, grind =] theorem smul_y (c : ℝ) (w : Trajectory M J K nx nu) : (c • w).y = c • w.y := rfl
@[simp, grind =] theorem smul_s (c : ℝ) (w : Trajectory M J K nx nu) : (c • w).s = c • w.s := rfl

/-- Equivalence of `Trajectory` with the product of its four trajectory components. -/
def toProdEquiv : Trajectory M J K nx nu ≃
    (Fin (K + 1) → StateIdx nx → ℝ) × (Fin K → InputIdx nu → ℝ) ×
      (Fin K → Fin M → ℝ) × (Fin K → Fin J → ℝ) where
  toFun w := (w.x, w.u, w.y, w.s)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Componentwise additive commutative group structure on `Trajectory`. -/
instance instAddCommGroup : AddCommGroup (Trajectory M J K nx nu) :=
  toProdEquiv.injective.addCommGroup toProdEquiv rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise real vector space structure on `Trajectory`. -/
instance instModuleReal : Module ℝ (Trajectory M J K nx nu) :=
  Function.Injective.module ℝ ⟨⟨toProdEquiv, rfl⟩, fun _ _ ↦ rfl⟩ toProdEquiv.injective
    (fun _ _ ↦ rfl)

end Module
end Trajectory

namespace PowerNetworkOCP
section Basic
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Constructs a `PowerNetworkOCP` with time-invariant lower and upper state/input box bounds. -/
def withConstBounds (a : InputIdx nu → ℝ) (b : Fin M → ℝ)
    (h : ∀ m : Fin M, (Fin (nx m) → ℝ) → (Fin (nu m) → ℝ) → ℝ → ℝ)
    (A : Matrix (StateIdx nx) (StateIdx nx) ℝ) (B : Matrix (StateIdx nx) (InputIdx nu) ℝ)
    (xInit : StateIdx nx → ℝ) (f : Fin K → StateIdx nx → ℝ)
    (E : Matrix (Fin J) (StateIdx nx) ℝ) (F : Matrix (Fin J) (InputIdx nu) ℝ)
    (G : Matrix (Fin J) (Fin M) ℝ) (v : Fin K → Fin J → ℝ) (isDissipative : Fin J → Bool)
    (xLower xUpper : StateIdx nx → ℝ) (uLower uUpper : InputIdx nu → ℝ) :
    PowerNetworkOCP M J K nx nu :=
  ⟨a, b, h, A, B, xInit, f, E, F, G, v, isDissipative,
    fun _ ↦ xLower, fun _ ↦ xUpper, fun _ ↦ uLower, fun _ ↦ uUpper⟩

section WithConstBounds
variable (a : InputIdx nu → ℝ) (b : Fin M → ℝ)
  (h : ∀ m : Fin M, (Fin (nx m) → ℝ) → (Fin (nu m) → ℝ) → ℝ → ℝ)
  (A : Matrix (StateIdx nx) (StateIdx nx) ℝ) (B : Matrix (StateIdx nx) (InputIdx nu) ℝ)
  (xInit : StateIdx nx → ℝ) (f : Fin K → StateIdx nx → ℝ)
  (E : Matrix (Fin J) (StateIdx nx) ℝ) (F : Matrix (Fin J) (InputIdx nu) ℝ)
  (G : Matrix (Fin J) (Fin M) ℝ) (v : Fin K → Fin J → ℝ) (isDissipative : Fin J → Bool)
  (xLower xUpper : StateIdx nx → ℝ) (uLower uUpper : InputIdx nu → ℝ)

theorem withConstBounds_def :
    withConstBounds a b h A B xInit f E F G v isDissipative xLower xUpper uLower uUpper =
      ⟨a, b, h, A, B, xInit, f, E, F, G, v, isDissipative,
        fun _ ↦ xLower, fun _ ↦ xUpper, fun _ ↦ uLower, fun _ ↦ uUpper⟩ := rfl
@[simp, grind =] theorem withConstBounds_xLower (k : Fin (K + 1)) :
    (withConstBounds a b h A B xInit f E F G v isDissipative xLower xUpper uLower uUpper).xLower
      k = xLower := rfl
@[simp, grind =] theorem withConstBounds_xUpper (k : Fin (K + 1)) :
    (withConstBounds a b h A B xInit f E F G v isDissipative xLower xUpper uLower uUpper).xUpper
      k = xUpper := rfl
@[simp, grind =] theorem withConstBounds_uLower (k : Fin K) :
    (withConstBounds a b h A B xInit f E F G v isDissipative xLower xUpper uLower uUpper).uLower
      k = uLower := rfl
@[simp, grind =] theorem withConstBounds_uUpper (k : Fin K) :
    (withConstBounds a b h A B xInit f E F G v isDissipative xLower xUpper uLower uUpper).uUpper
      k = uUpper := rfl
end WithConstBounds

/-- Uncurried converter function on `(Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ`. -/
def hTuple (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (z : (Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ) : ℝ := P.h m z.1 z.2.1 z.2.2
theorem hTuple_def (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (z : (Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ) : P.hTuple m z = P.h m z.1 z.2.1 z.2.2 := rfl
@[simp, grind =] theorem hTuple_apply (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (z : (Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ) : P.hTuple m z = P.h m z.1 z.2.1 z.2.2 := rfl

/-- Stage-summed linear cost functional `∑ k, (aᵀ u_k + bᵀ y_k)`. -/
def objective (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : ℝ :=
  ∑ k : Fin K, (dotProduct P.a (w.u k) + dotProduct P.b (w.y k))
theorem objective_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.objective w = ∑ k : Fin K, (dotProduct P.a (w.u k) + dotProduct P.b (w.y k)) := rfl
@[simp, grind =] theorem objective_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) :
    P.objective w = ∑ k : Fin K, (dotProduct P.a (w.u k) + dotProduct P.b (w.y k)) := rfl

/-- Linear map packaging `PowerNetworkOCP.objective`. -/
def objectiveLinearMap (P : PowerNetworkOCP M J K nx nu) : Trajectory M J K nx nu →ₗ[ℝ] ℝ where
  toFun := P.objective
  map_add' w₁ w₂ := by
    simp only [objective_apply, Trajectory.add_u, Trajectory.add_y, Pi.add_apply, dotProduct_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c w := by
    simp only [objective_apply, Trajectory.smul_u, Trajectory.smul_y, Pi.smul_apply,
      dotProduct_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem objectiveLinearMap_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.objectiveLinearMap w = P.objective w := rfl
@[simp, grind =] theorem objectiveLinearMap_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : P.objectiveLinearMap w = P.objective w := rfl

/-- Equivalence between the stacked linear objective and the subsystem-summed stage objective. -/
theorem objective_eq_sum_subsys (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.objective w = ∑ k : Fin K, ∑ m : Fin M,
      (dotProduct (subsysInput P.a m) (subsysInput (w.u k) m) + P.b m * w.y k m) := by
  simp only [objective_apply, dotProduct_inputIdx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (∑ m, subsysInput P.a m ⬝ᵥ subsysInput (w.u k) m) + ∑ m, P.b m * w.y k m = _
  rw [← Finset.sum_add_distrib]

/-! ### 3. Feasibility, Optimal Values in `EReal`, Partial Lagrangian, and Weak Duality -/

/-- Buffer dynamics feasibility: `x_0 = xInit` and `x_{k+1} = A x_k + B u_k + f_k` for all `k`. -/
def IsDynamicsFeasible (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : Prop :=
  w.x 0 = P.xInit ∧ ∀ k : Fin K, w.x k.succ = P.A *ᵥ w.x k.castSucc + P.B *ᵥ w.u k + P.f k
theorem isDynamicsFeasible_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsDynamicsFeasible w = (w.x 0 = P.xInit ∧
      ∀ k : Fin K, w.x k.succ = P.A *ᵥ w.x k.castSucc + P.B *ᵥ w.u k + P.f k) := rfl
@[simp, grind =] theorem isDynamicsFeasible_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : P.IsDynamicsFeasible w ↔ w.x 0 = P.xInit ∧
      ∀ k : Fin K, w.x k.succ = P.A *ᵥ w.x k.castSucc + P.B *ᵥ w.u k + P.f k := Iff.rfl
/-- Componentwise state and input box bound feasibility over the horizon. -/
def IsBoxFeasible (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : Prop :=
  (∀ (k : Fin (K + 1)) (i : StateIdx nx), P.xLower k i ≤ w.x k i ∧ w.x k i ≤ P.xUpper k i) ∧
    (∀ (k : Fin K) (i : InputIdx nu), P.uLower k i ≤ w.u k i ∧ w.u k i ≤ P.uUpper k i)
theorem isBoxFeasible_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsBoxFeasible w = ((∀ k i, P.xLower k i ≤ w.x k i ∧ w.x k i ≤ P.xUpper k i) ∧
      (∀ k i, P.uLower k i ≤ w.u k i ∧ w.u k i ≤ P.uUpper k i)) := rfl
@[simp, grind =] theorem isBoxFeasible_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : P.IsBoxFeasible w ↔
      (∀ k i, P.xLower k i ≤ w.x k i ∧ w.x k i ≤ P.xUpper k i) ∧
        (∀ k i, P.uLower k i ≤ w.u k i ∧ w.u k i ≤ P.uUpper k i) := Iff.rfl
/-- Node slack feasibility: all slacks are nonnegative and slacks at conservative nodes vanish. -/
def IsSlackFeasible (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : Prop :=
  (∀ (k : Fin K) (j : Fin J), 0 ≤ w.s k j) ∧
    (∀ (k : Fin K) (j : Fin J), P.isDissipative j = false → w.s k j = 0)
theorem isSlackFeasible_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsSlackFeasible w = ((∀ k j, 0 ≤ w.s k j) ∧
      (∀ k j, P.isDissipative j = false → w.s k j = 0)) := rfl
@[simp, grind =] theorem isSlackFeasible_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : P.IsSlackFeasible w ↔ (∀ k j, 0 ≤ w.s k j) ∧
      (∀ k j, P.isDissipative j = false → w.s k j = 0) := Iff.rfl

/-- Partitioned characterization of slack feasibility into dissipative inequalities (`0 ≤ s k j`)
and conservative equalities (`s k j = 0`). -/
theorem isSlackFeasible_iff_split (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsSlackFeasible w ↔
      (∀ (k : Fin K) (j : Fin J), P.isDissipative j = true → 0 ≤ w.s k j) ∧
        (∀ (k : Fin K) (j : Fin J), P.isDissipative j = false → w.s k j = 0) := by
  refine ⟨fun h ↦ ⟨fun k j _ ↦ h.1 k j, h.2⟩, fun h ↦ ⟨fun k j ↦ ?_, h.2⟩⟩
  cases hdis : P.isDissipative j <;> [rw [h.2 k j hdis]; exact h.1 k j hdis]

/-- Polyhedral domain constraint predicate `Ω` combining dynamics, box bounds, and slack bounds. -/
def IsOmegaFeasible (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : Prop :=
  P.IsDynamicsFeasible w ∧ P.IsBoxFeasible w ∧ P.IsSlackFeasible w
theorem isOmegaFeasible_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsOmegaFeasible w = (P.IsDynamicsFeasible w ∧ P.IsBoxFeasible w ∧ P.IsSlackFeasible w) := rfl
@[simp, grind =] theorem isOmegaFeasible_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) :
    P.IsOmegaFeasible w ↔ P.IsDynamicsFeasible w ∧ P.IsBoxFeasible w ∧ P.IsSlackFeasible w :=
  Iff.rfl
/-- Power-network node balance `E x_k + F u_k + G y_k + s_k = v_k` at each time step `k`. -/
def IsNetworkFeasible (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : Prop :=
  ∀ k : Fin K, P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k = P.v k
theorem isNetworkFeasible_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsNetworkFeasible w =
      (∀ k : Fin K, P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k = P.v k) := rfl
@[simp, grind =] theorem isNetworkFeasible_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : P.IsNetworkFeasible w ↔
      ∀ k : Fin K, P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k = P.v k := Iff.rfl

/-- Evaluates converter `m` at stage `k` along trajectory `w`. -/
def evalConverter (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) (m : Fin M) : ℝ :=
  P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m)
theorem evalConverter_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) (m : Fin M) : P.evalConverter w k m =
      P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) := rfl
@[simp, grind =] theorem evalConverter_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) (m : Fin M) : P.evalConverter w k m =
      P.h m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) := rfl

/-- Feasibility for the original nonconvex power-network problem (`h_m = 0`). -/
def IsNonconvexFeasible (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : Prop :=
  P.IsOmegaFeasible w ∧ P.IsNetworkFeasible w ∧ ∀ (k : Fin K) (m : Fin M), P.evalConverter w k m = 0
theorem isNonconvexFeasible_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsNonconvexFeasible w = (P.IsOmegaFeasible w ∧ P.IsNetworkFeasible w ∧
      ∀ k m, P.evalConverter w k m = 0) := rfl
@[simp, grind =] theorem isNonconvexFeasible_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : P.IsNonconvexFeasible w ↔ P.IsOmegaFeasible w ∧
      P.IsNetworkFeasible w ∧ ∀ k m, P.evalConverter w k m = 0 := Iff.rfl

/-- Feasible set of the original nonconvex power-network optimal control problem. -/
def nonconvexFeasibleSet (P : PowerNetworkOCP M J K nx nu) : Set (Trajectory M J K nx nu) :=
  {w | P.IsNonconvexFeasible w}
theorem nonconvexFeasibleSet_def (P : PowerNetworkOCP M J K nx nu) :
    P.nonconvexFeasibleSet = {w | P.IsNonconvexFeasible w} := rfl
@[simp, grind =] theorem mem_nonconvexFeasibleSet_iff (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} : w ∈ P.nonconvexFeasibleSet ↔ P.IsNonconvexFeasible w := Iff.rfl

/-- Feasibility for the relaxed power-network problem (`h_m ≤ 0`). -/
def IsRelaxedFeasible (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : Prop :=
  P.IsOmegaFeasible w ∧ P.IsNetworkFeasible w ∧ ∀ (k : Fin K) (m : Fin M), P.evalConverter w k m ≤ 0
theorem isRelaxedFeasible_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsRelaxedFeasible w = (P.IsOmegaFeasible w ∧ P.IsNetworkFeasible w ∧
      ∀ k m, P.evalConverter w k m ≤ 0) := rfl
@[simp, grind =] theorem isRelaxedFeasible_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : P.IsRelaxedFeasible w ↔ P.IsOmegaFeasible w ∧
      P.IsNetworkFeasible w ∧ ∀ k m, P.evalConverter w k m ≤ 0 := Iff.rfl

/-- Feasible set of the convex-relaxed power-network optimal control problem. -/
def relaxedFeasibleSet (P : PowerNetworkOCP M J K nx nu) : Set (Trajectory M J K nx nu) :=
  {w | P.IsRelaxedFeasible w}
theorem relaxedFeasibleSet_def (P : PowerNetworkOCP M J K nx nu) :
    P.relaxedFeasibleSet = {w | P.IsRelaxedFeasible w} := rfl
@[simp, grind =] theorem mem_relaxedFeasibleSet_iff (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} : w ∈ P.relaxedFeasibleSet ↔ P.IsRelaxedFeasible w := Iff.rfl

/-- Every trajectory feasible for the nonconvex problem is feasible for the relaxation. -/
theorem IsNonconvexFeasible.isRelaxedFeasible {P : PowerNetworkOCP M J K nx nu}
    {w : Trajectory M J K nx nu} (hw : P.IsNonconvexFeasible w) : P.IsRelaxedFeasible w :=
  ⟨hw.1, hw.2.1, fun k m ↦ le_of_eq (hw.2.2 k m)⟩

/-- Inclusion of the nonconvex feasible set into the relaxed feasible set. -/
theorem nonconvexFeasibleSet_subset_relaxedFeasibleSet (P : PowerNetworkOCP M J K nx nu) :
    P.nonconvexFeasibleSet ⊆ P.relaxedFeasibleSet := fun _ hw ↦ hw.isRelaxedFeasible

/-- Partial Lagrangian relaxing converter inequalities (`μ`) and network equalities (`lam`) while
retaining the polyhedral constraint set `Ω`. -/
def partialLagrangian (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (μ : Fin K → Fin M → ℝ) (lam : Fin K → Fin J → ℝ) : ℝ :=
  P.objective w + ∑ k : Fin K, (dotProduct (μ k) (fun m ↦ P.evalConverter w k m) +
    dotProduct (lam k) (P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k - P.v k))
theorem partialLagrangian_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (μ : Fin K → Fin M → ℝ) (lam : Fin K → Fin J → ℝ) :
    P.partialLagrangian w μ lam = P.objective w + ∑ k : Fin K,
      (dotProduct (μ k) (fun m ↦ P.evalConverter w k m) +
        dotProduct (lam k)
          (P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k - P.v k)) := rfl
@[simp, grind =] theorem partialLagrangian_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (μ : Fin K → Fin M → ℝ) (lam : Fin K → Fin J → ℝ) :
    P.partialLagrangian w μ lam = P.objective w + ∑ k : Fin K,
      (dotProduct (μ k) (fun m ↦ P.evalConverter w k m) +
        dotProduct (lam k)
          (P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k - P.v k)) := rfl

/-- Along any relaxed-feasible trajectory `w` and nonnegative converter multipliers `0 ≤ μ`,
the partial Lagrangian is bounded above by the primal objective. -/
theorem partialLagrangian_le_objective_of_isRelaxedFeasible (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} (hw : P.IsRelaxedFeasible w) {μ : Fin K → Fin M → ℝ}
    (hμ : ∀ k m, 0 ≤ μ k m) (lam : Fin K → Fin J → ℝ) :
    P.partialLagrangian w μ lam ≤ P.objective w := by
  rw [partialLagrangian_apply, add_le_iff_nonpos_right]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  rw [sub_eq_zero.2 (hw.2.1 k), dotProduct_zero, add_zero]
  exact Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ k m) (hw.2.2 k m)

/-- Under network feasibility and converter complementary slackness, the partial Lagrangian
equals the primal objective. -/
theorem partialLagrangian_eq_objective_of_compl_slackness (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} (hnet : P.IsNetworkFeasible w) {μ : Fin K → Fin M → ℝ}
    (hcs : ∀ k m, μ k m * P.evalConverter w k m = 0) (lam : Fin K → Fin J → ℝ) :
    P.partialLagrangian w μ lam = P.objective w := by
  rw [partialLagrangian_apply, add_eq_left]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [sub_eq_zero.2 (hnet k), dotProduct_zero, add_zero]
  exact Finset.sum_eq_zero fun m _ ↦ hcs k m

/-- Dual objective function in `EReal` obtained by minimizing the partial Lagrangian over `Ω`. -/
noncomputable def dualObj (P : PowerNetworkOCP M J K nx nu) (μ : Fin K → Fin M → ℝ)
    (lam : Fin K → Fin J → ℝ) : EReal :=
  ⨅ w : {w // P.IsOmegaFeasible w}, (P.partialLagrangian w.1 μ lam : EReal)
theorem dualObj_def (P : PowerNetworkOCP M J K nx nu) (μ : Fin K → Fin M → ℝ)
    (lam : Fin K → Fin J → ℝ) : P.dualObj μ lam =
      ⨅ w : {w // P.IsOmegaFeasible w}, (P.partialLagrangian w.1 μ lam : EReal) := rfl
/-- Primal optimal value `p_NC` in `EReal` of the original nonconvex problem. -/
noncomputable def pNC (P : PowerNetworkOCP M J K nx nu) : EReal :=
  ⨅ w ∈ P.nonconvexFeasibleSet, (P.objective w : EReal)
theorem pNC_def (P : PowerNetworkOCP M J K nx nu) :
    P.pNC = ⨅ w ∈ P.nonconvexFeasibleSet, (P.objective w : EReal) := rfl
/-- Primal optimal value `p_CR` in `EReal` of the convex-relaxed problem. -/
noncomputable def pCR (P : PowerNetworkOCP M J K nx nu) : EReal :=
  ⨅ w ∈ P.relaxedFeasibleSet, (P.objective w : EReal)
theorem pCR_def (P : PowerNetworkOCP M J K nx nu) :
    P.pCR = ⨅ w ∈ P.relaxedFeasibleSet, (P.objective w : EReal) := rfl
/-- Dual optimal value `d_CR` in `EReal` of the convex-relaxed problem. -/
noncomputable def dCR (P : PowerNetworkOCP M J K nx nu) : EReal :=
  ⨆ (μ : Fin K → Fin M → ℝ) (_ : ∀ k m, 0 ≤ μ k m) (lam : Fin K → Fin J → ℝ), P.dualObj μ lam
theorem dCR_def (P : PowerNetworkOCP M J K nx nu) : P.dCR =
    ⨆ (μ : Fin K → Fin M → ℝ) (_ : ∀ k m, 0 ≤ μ k m) (lam : Fin K → Fin J → ℝ), P.dualObj μ lam :=
  rfl

/-- Every relaxed-feasible trajectory upper-bounds `p_CR`. -/
theorem pCR_le_coe_of_mem (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    (hw : w ∈ P.relaxedFeasibleSet) : P.pCR ≤ (P.objective w : EReal) := iInf₂_le w hw
/-- Every nonconvex-feasible trajectory upper-bounds `p_NC`. -/
theorem pNC_le_coe_of_mem (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    (hw : w ∈ P.nonconvexFeasibleSet) : P.pNC ≤ (P.objective w : EReal) := iInf₂_le w hw
/-- Every dual-feasible multiplier pair `(μ, lam)` with `0 ≤ μ` lower-bounds `d_CR`. -/
theorem dualObj_le_dCR (P : PowerNetworkOCP M J K nx nu) {μ : Fin K → Fin M → ℝ}
    (hμ : ∀ k m, 0 ≤ μ k m) (lam : Fin K → Fin J → ℝ) : P.dualObj μ lam ≤ P.dCR :=
  le_iSup_of_le μ (le_iSup_of_le hμ (le_iSup (P.dualObj μ) lam))

/-- Weak Lagrangian duality `d_CR ≤ p_CR` between the dual and primal relaxed problems. -/
theorem dCR_le_pCR (P : PowerNetworkOCP M J K nx nu) : P.dCR ≤ P.pCR := by
  refine iSup_le fun μ ↦ iSup_le fun hμ ↦ iSup_le fun lam ↦ le_iInf₂ fun w hw ↦ ?_
  have h1 : P.dualObj μ lam ≤ (P.partialLagrangian w μ lam : EReal) :=
    iInf_le (fun v : {v // P.IsOmegaFeasible v} ↦ (P.partialLagrangian v.1 μ lam : EReal)) ⟨w, hw.1⟩
  exact h1.trans (EReal.coe_le_coe_iff.2
    (P.partialLagrangian_le_objective_of_isRelaxedFeasible hw hμ lam))

/-- Relaxation lower-bound inequality `p_CR ≤ p_NC`. -/
theorem pCR_le_pNC (P : PowerNetworkOCP M J K nx nu) : P.pCR ≤ P.pNC :=
  le_iInf₂ fun _ hw ↦ P.pCR_le_coe_of_mem (P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw)
/-- Composite weak-duality and relaxation bound `d_CR ≤ p_NC`. -/
theorem dCR_le_pNC (P : PowerNetworkOCP M J K nx nu) : P.dCR ≤ P.pNC :=
  P.dCR_le_pCR.trans P.pCR_le_pNC

/-- Characterization of real lower bounds `(c : EReal) ≤ P.dualObj μ lam` over `Ω`. -/
theorem coe_le_dualObj_iff (P : PowerNetworkOCP M J K nx nu) {μ : Fin K → Fin M → ℝ}
    {lam : Fin K → Fin J → ℝ} {c : ℝ} : (c : EReal) ≤ P.dualObj μ lam ↔
      ∀ w : Trajectory M J K nx nu, P.IsOmegaFeasible w → c ≤ P.partialLagrangian w μ lam := by
  rw [dualObj_def, le_iInf_iff]
  exact ⟨fun h w hw ↦ EReal.coe_le_coe_iff.1 (h ⟨w, hw⟩),
    fun h w ↦ EReal.coe_le_coe_iff.2 (h w.1 w.2)⟩

/-- At a global minimizer `w` of `P.objective` on `P.relaxedFeasibleSet`, `P.pCR` equals
`(P.objective w : EReal)`. -/
theorem pCR_eq_coe_of_isMinOn (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    (hw : w ∈ P.relaxedFeasibleSet) (hmin : IsMinOn P.objective P.relaxedFeasibleSet w) :
    P.pCR = (P.objective w : EReal) :=
  le_antisymm (P.pCR_le_coe_of_mem hw) (le_iInf₂ fun _ hw' ↦ EReal.coe_le_coe_iff.2 (hmin hw'))
/-- At a global minimizer `w` of `P.objective` on `P.nonconvexFeasibleSet`, `P.pNC` equals
`(P.objective w : EReal)`. -/
theorem pNC_eq_coe_of_isMinOn (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    (hw : w ∈ P.nonconvexFeasibleSet) (hmin : IsMinOn P.objective P.nonconvexFeasibleSet w) :
    P.pNC = (P.objective w : EReal) :=
  le_antisymm (P.pNC_le_coe_of_mem hw) (le_iInf₂ fun _ hw' ↦ EReal.coe_le_coe_iff.2 (hmin hw'))
/-- Conversely, a relaxed-feasible trajectory attaining `P.pCR = (P.objective w : EReal)` is a
global minimizer of `P.objective` on `P.relaxedFeasibleSet`. -/
theorem isMinOn_relaxed_of_pCR_eq_coe (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} (hw : P.pCR = (P.objective w : EReal)) :
    IsMinOn P.objective P.relaxedFeasibleSet w :=
  fun _ hw' ↦ EReal.coe_le_coe_iff.1 (hw ▸ P.pCR_le_coe_of_mem hw')
/-- Conversely, a nonconvex-feasible trajectory attaining `P.pNC = (P.objective w : EReal)` is a
global minimizer of `P.objective` on `P.nonconvexFeasibleSet`. -/
theorem isMinOn_nonconvex_of_pNC_eq_coe (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} (hw : P.pNC = (P.objective w : EReal)) :
    IsMinOn P.objective P.nonconvexFeasibleSet w :=
  fun _ hw' ↦ EReal.coe_le_coe_iff.1 (hw ▸ P.pNC_le_coe_of_mem hw')

/-- Saddle-point optimality criterion: if `w` is relaxed-feasible, `0 ≤ μ` satisfies
complementary slackness with the converters at `w`, and `w` minimizes `partialLagrangian · μ lam`
over `Ω`, then strong duality `P.dCR = P.pCR` holds and `w` attains `P.pCR`. -/
theorem dCR_eq_pCR_of_omega_min (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} (hw : P.IsRelaxedFeasible w)
    {μ : Fin K → Fin M → ℝ} (hμ : ∀ k m, 0 ≤ μ k m)
    (hcs : ∀ k m, μ k m * P.evalConverter w k m = 0) {lam : Fin K → Fin J → ℝ}
    (hmin : ∀ w' : Trajectory M J K nx nu, P.IsOmegaFeasible w' →
      P.partialLagrangian w μ lam ≤ P.partialLagrangian w' μ lam) :
    P.dCR = P.pCR ∧ P.pCR = (P.objective w : EReal) := by
  have hL : P.partialLagrangian w μ lam = P.objective w :=
    P.partialLagrangian_eq_objective_of_compl_slackness hw.2.1 hcs lam
  have hle_d : (P.objective w : EReal) ≤ P.dCR :=
    (P.coe_le_dualObj_iff.2 fun w' hw' ↦ hL ▸ hmin w' hw').trans (P.dualObj_le_dCR hμ lam)
  have hle_p : P.pCR ≤ (P.objective w : EReal) := P.pCR_le_coe_of_mem hw
  exact ⟨le_antisymm P.dCR_le_pCR (hle_p.trans hle_d),
    le_antisymm hle_p (hle_d.trans P.dCR_le_pCR)⟩

end Basic

/-! ### 4. Structural Requirements, Convexity, and Implicit Converter Jacobians -/

section Requirements
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Stage-`k`, subsystem-`m` state-input box `Icc xLower_{m,k} xUpper_{m,k} × Icc uLower_{m,k}
uUpper_{m,k}`. -/
def subsysBox (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (m : Fin M) :
    Set ((Fin (nx m) → ℝ) × (Fin (nu m) → ℝ)) :=
  {z | (∀ i : Fin (nx m),
      P.xLower k.castSucc ⟨m, i⟩ ≤ z.1 i ∧ z.1 i ≤ P.xUpper k.castSucc ⟨m, i⟩) ∧
    (∀ i : Fin (nu m), P.uLower k ⟨m, i⟩ ≤ z.2 i ∧ z.2 i ≤ P.uUpper k ⟨m, i⟩)}

theorem subsysBox_def (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (m : Fin M) :
    P.subsysBox k m = {z | (∀ i : Fin (nx m),
        P.xLower k.castSucc ⟨m, i⟩ ≤ z.1 i ∧ z.1 i ≤ P.xUpper k.castSucc ⟨m, i⟩) ∧
      (∀ i : Fin (nu m), P.uLower k ⟨m, i⟩ ≤ z.2 i ∧ z.2 i ≤ P.uUpper k ⟨m, i⟩)} := rfl
@[simp, grind =] theorem mem_subsysBox_iff (P : PowerNetworkOCP M J K nx nu) (k : Fin K)
    (m : Fin M) {z : (Fin (nx m) → ℝ) × (Fin (nu m) → ℝ)} :
    z ∈ P.subsysBox k m ↔
      (∀ i : Fin (nx m),
        P.xLower k.castSucc ⟨m, i⟩ ≤ z.1 i ∧ z.1 i ≤ P.xUpper k.castSucc ⟨m, i⟩) ∧
      (∀ i : Fin (nu m), P.uLower k ⟨m, i⟩ ≤ z.2 i ∧ z.2 i ≤ P.uUpper k ⟨m, i⟩) := Iff.rfl

/-- Product-interval representation of `PowerNetworkOCP.subsysBox`. -/
theorem subsysBox_eq_Icc_prod (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (m : Fin M) :
    P.subsysBox k m =
      Set.Icc (subsysState (P.xLower k.castSucc) m) (subsysState (P.xUpper k.castSucc) m) ×ˢ
        Set.Icc (subsysInput (P.uLower k) m) (subsysInput (P.uUpper k) m) := by
  ext ⟨xm, um⟩; simp only [mem_subsysBox_iff, mem_prod, mem_Icc, Pi.le_def, subsysState_apply,
    subsysInput_apply, forall_and]

/-- Convexity of the subsystem state-input box `P.subsysBox k m`. -/
theorem convex_subsysBox (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (m : Fin M) :
    Convex ℝ (P.subsysBox k m) := by
  rw [P.subsysBox_eq_Icc_prod]; exact (convex_Icc _ _).prod (convex_Icc _ _)

/-- Box feasibility of a trajectory implies membership of every subsystem state-input slice in
`P.subsysBox k m`. -/
theorem mem_subsysBox_of_isBoxFeasible (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} (hw : P.IsBoxFeasible w) (k : Fin K) (m : Fin M) :
    (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m) ∈ P.subsysBox k m :=
  ⟨fun i ↦ hw.1 k.castSucc ⟨m, i⟩, fun i ↦ hw.2 k ⟨m, i⟩⟩

/-- Cylinder domain `{(xm, um, ym) | (xm, um) ∈ P.subsysBox k m}` in
`(Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ`. -/
def subsysCyl (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (m : Fin M) :
    Set ((Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ) := {z | (z.1, z.2.1) ∈ P.subsysBox k m}

theorem subsysCyl_def (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (m : Fin M) :
    P.subsysCyl k m = {z | (z.1, z.2.1) ∈ P.subsysBox k m} := rfl
@[simp, grind =] theorem mem_subsysCyl_iff (P : PowerNetworkOCP M J K nx nu) (k : Fin K)
    (m : Fin M) {z : (Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ} :
    z ∈ P.subsysCyl k m ↔ (z.1, z.2.1) ∈ P.subsysBox k m := Iff.rfl

/-- Convexity of the subsystem state-input-output cylinder `P.subsysCyl k m`. -/
theorem convex_subsysCyl (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (m : Fin M) :
    Convex ℝ (P.subsysCyl k m) :=
  (P.convex_subsysBox k m).linear_preimage
    ((LinearMap.fst ℝ _ _).prod ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)))

/-- Converter convexity assumption: each converter model `P.hTuple m` is convex on
`P.subsysCyl k m`. -/
def ReqConvex (P : PowerNetworkOCP M J K nx nu) : Prop :=
  ∀ (k : Fin K) (m : Fin M), ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m)
theorem reqConvex_def (P : PowerNetworkOCP M J K nx nu) :
    P.ReqConvex = ∀ (k : Fin K) (m : Fin M), ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m) := rfl
@[simp, grind =] theorem reqConvex_iff (P : PowerNetworkOCP M J K nx nu) :
    P.ReqConvex ↔ ∀ (k : Fin K) (m : Fin M), ConvexOn ℝ (P.subsysCyl k m) (P.hTuple m) := Iff.rfl

/-- Equivalent formulation of `ReqConvex` on the left-associated product
`P.subsysBox k m ×ˢ Set.univ`. -/
theorem reqConvex_iff_prod (P : PowerNetworkOCP M J K nx nu) :
    P.ReqConvex ↔ ∀ (k : Fin K) (m : Fin M),
      ConvexOn ℝ (P.subsysBox k m ×ˢ (Set.univ : Set ℝ)) (fun z ↦ P.h m z.1.1 z.1.2 z.2) := by
  refine ⟨fun h k m ↦ ⟨(P.convex_subsysBox k m).prod convex_univ, ?_⟩,
    fun h k m ↦ ⟨P.convex_subsysCyl k m, ?_⟩⟩
  · rintro ⟨⟨x₁, u₁⟩, y₁⟩ hx ⟨⟨x₂, u₂⟩, y₂⟩ hy a b ha hb hab
    exact (h k m).2 (show (x₁, u₁, y₁) ∈ P.subsysCyl k m from hx.1)
      (show (x₂, u₂, y₂) ∈ P.subsysCyl k m from hy.1) ha hb hab
  · rintro ⟨x₁, u₁, y₁⟩ hx ⟨x₂, u₂, y₂⟩ hy a b ha hb hab
    exact (h k m).2 (show ((x₁, u₁), y₁) ∈ P.subsysBox k m ×ˢ Set.univ from ⟨hx, trivial⟩)
      (show ((x₂, u₂), y₂) ∈ P.subsysBox k m ×ˢ Set.univ from ⟨hy, trivial⟩) ha hb hab

/-- Unconditional convexity of the polyhedral constraint set `{w | P.IsOmegaFeasible w}`. -/
theorem convex_omegaFeasibleSet (P : PowerNetworkOCP M J K nx nu) :
    Convex ℝ {w : Trajectory M J K nx nu | P.IsOmegaFeasible w} := by
  rintro w₁ ⟨hd₁, hb₁, hs₁⟩ w₂ ⟨hd₂, hb₂, hs₂⟩ a b ha hb hab
  have hlow {l x₁ x₂ : ℝ} (h₁ : l ≤ x₁) (h₂ : l ≤ x₂) : l ≤ a * x₁ + b * x₂ :=
    (by rw [← add_mul, hab, one_mul] : l = a * l + b * l).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
  have hupp {u x₁ x₂ : ℝ} (h₁ : x₁ ≤ u) (h₂ : x₂ ≤ u) : a * x₁ + b * x₂ ≤ u :=
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)).trans_eq
      (by rw [← add_mul, hab, one_mul])
  refine ⟨⟨by ext i; simp [hd₁.1, hd₂.1, ← add_mul, hab], fun k ↦ ?_⟩,
    ⟨fun k i ↦ ⟨hlow (hb₁.1 k i).1 (hb₂.1 k i).1, hupp (hb₁.1 k i).2 (hb₂.1 k i).2⟩,
     fun k i ↦ ⟨hlow (hb₁.2 k i).1 (hb₂.2 k i).1, hupp (hb₁.2 k i).2 (hb₂.2 k i).2⟩⟩,
    ⟨fun k j ↦ add_nonneg (mul_nonneg ha (hs₁.1 k j)) (mul_nonneg hb (hs₂.1 k j)),
     fun k j hj ↦ by simp [hs₁.2 k j hj, hs₂.2 k j hj]⟩⟩
  simp only [Trajectory.add_x, Trajectory.smul_x, Trajectory.add_u, Trajectory.smul_u,
    Pi.add_apply, Pi.smul_apply, hd₁.2 k, hd₂.2 k, Matrix.mulVec_add, Matrix.mulVec_smul]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * ((P.A *ᵥ w₁.x k.castSucc) i + (P.B *ᵥ w₁.u k) i + P.f k i) +
        b * ((P.A *ᵥ w₂.x k.castSucc) i + (P.B *ᵥ w₂.u k) i + P.f k i)
      = a * (P.A *ᵥ w₁.x k.castSucc) i + b * (P.A *ᵥ w₂.x k.castSucc) i +
          (a * (P.B *ᵥ w₁.u k) i + b * (P.B *ᵥ w₂.u k) i) + (a + b) * P.f k i := by ring
    _ = _ := by rw [hab, one_mul]

/-- Under `ReqConvex`, the relaxed feasible set `P.relaxedFeasibleSet` is convex. -/
theorem ReqConvex.convex_relaxedFeasibleSet {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) : Convex ℝ P.relaxedFeasibleSet := by
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨P.convex_omegaFeasibleSet hw₁.1 hw₂.1 ha hb hab, fun k ↦ ?_, fun k m ↦ ?_⟩
  · simp only [Trajectory.add_x, Trajectory.smul_x, Trajectory.add_u, Trajectory.smul_u,
      Trajectory.add_y, Trajectory.smul_y, Trajectory.add_s, Trajectory.smul_s, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
    ext j
    have h₁j := congr_fun (hw₁.2.1 k) j; have h₂j := congr_fun (hw₂.2.1 k) j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁j h₂j ⊢
    calc a * (P.E *ᵥ w₁.x k.castSucc) j + b * (P.E *ᵥ w₂.x k.castSucc) j +
          (a * (P.F *ᵥ w₁.u k) j + b * (P.F *ᵥ w₂.u k) j) +
          (a * (P.G *ᵥ w₁.y k) j + b * (P.G *ᵥ w₂.y k) j) + (a * w₁.s k j + b * w₂.s k j)
        = a * ((P.E *ᵥ w₁.x k.castSucc) j + (P.F *ᵥ w₁.u k) j + (P.G *ᵥ w₁.y k) j + w₁.s k j) +
            b * ((P.E *ᵥ w₂.x k.castSucc) j + (P.F *ᵥ w₂.u k) j + (P.G *ᵥ w₂.y k) j +
              w₂.s k j) := by ring
      _ = P.v k j := by rw [h₁j, h₂j, ← add_mul, hab, one_mul]
  · have hm₁ : (subsysState (w₁.x k.castSucc) m, subsysInput (w₁.u k) m, w₁.y k m) ∈
        P.subsysCyl k m := P.mem_subsysBox_of_isBoxFeasible hw₁.1.2.1 k m
    have hm₂ : (subsysState (w₂.x k.castSucc) m, subsysInput (w₂.u k) m, w₂.y k m) ∈
        P.subsysCyl k m := P.mem_subsysBox_of_isBoxFeasible hw₂.1.2.1 k m
    have hle := (hconv k m).2 hm₁ hm₂ ha hb hab
    exact (by simpa [evalConverter, hTuple] using hle : P.evalConverter (a • w₁ + b • w₂) k m ≤
      a * P.evalConverter w₁ k m + b * P.evalConverter w₂ k m).trans
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hw₁.2.2 k m))
        (mul_nonpos_of_nonneg_of_nonpos hb (hw₂.2.2 k m)))

/-- Under `ReqConvex`, the linear objective `P.objective` is convex on `P.relaxedFeasibleSet`. -/
theorem ReqConvex.convexOn_objective {P : PowerNetworkOCP M J K nx nu} (hconv : P.ReqConvex) :
    ConvexOn ℝ P.relaxedFeasibleSet P.objective :=
  ⟨hconv.convex_relaxedFeasibleSet, fun w₁ _ w₂ _ a b _ _ _ ↦ by
    rw [← P.objectiveLinearMap_apply, map_add, map_smul, map_smul]; rfl⟩

/-- Strict decreasing converter output assumption: on `P.subsysBox k m` with arbitrary `ym`,
`P.h m` is Fréchet differentiable and strictly decreasing in `ym` (`∂h_m/∂y < 0`). -/
def ReqStrictDecOutput (P : PowerNetworkOCP M J K nx nu) : Prop :=
  ∀ (k : Fin K) (m : Fin M) (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ),
    (xm, um) ∈ P.subsysBox k m →
      DifferentiableAt ℝ (P.hTuple m) (xm, um, ym) ∧ deriv (fun y ↦ P.h m xm um y) ym < 0

theorem reqStrictDecOutput_def (P : PowerNetworkOCP M J K nx nu) : P.ReqStrictDecOutput =
    ∀ (k : Fin K) (m : Fin M) (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ),
      (xm, um) ∈ P.subsysBox k m →
        DifferentiableAt ℝ (P.hTuple m) (xm, um, ym) ∧ deriv (fun y ↦ P.h m xm um y) ym < 0 := rfl
@[simp, grind =] theorem reqStrictDecOutput_iff (P : PowerNetworkOCP M J K nx nu) :
    P.ReqStrictDecOutput ↔
      ∀ (k : Fin K) (m : Fin M) (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ),
        (xm, um) ∈ P.subsysBox k m →
          DifferentiableAt ℝ (P.hTuple m) (xm, um, ym) ∧ deriv (fun y ↦ P.h m xm um y) ym < 0 :=
  Iff.rfl

/-- Nonnegative output cost weights `0 ≤ b_m` and nonnegative network output gains `0 ≤ G_{j,m}`. -/
def ReqNonnegCostAndGain (P : PowerNetworkOCP M J K nx nu) : Prop :=
  (∀ m : Fin M, 0 ≤ P.b m) ∧ (∀ (j : Fin J) (m : Fin M), 0 ≤ P.G j m)
theorem reqNonnegCostAndGain_def (P : PowerNetworkOCP M J K nx nu) :
    P.ReqNonnegCostAndGain = ((∀ m, 0 ≤ P.b m) ∧ (∀ j m, 0 ≤ P.G j m)) := rfl
@[simp, grind =] theorem reqNonnegCostAndGain_iff (P : PowerNetworkOCP M J K nx nu) :
    P.ReqNonnegCostAndGain ↔ (∀ m, 0 ≤ P.b m) ∧ (∀ j m, 0 ≤ P.G j m) := Iff.rfl

/-- Strictly positive output cost weights `0 < b_m` and network output gains `0 < G_{j,m}`. -/
def ReqStrictPosCostAndGain (P : PowerNetworkOCP M J K nx nu) : Prop :=
  (∀ m : Fin M, 0 < P.b m) ∧ (∀ (j : Fin J) (m : Fin M), 0 < P.G j m)
theorem reqStrictPosCostAndGain_def (P : PowerNetworkOCP M J K nx nu) :
    P.ReqStrictPosCostAndGain = ((∀ m, 0 < P.b m) ∧ (∀ j m, 0 < P.G j m)) := rfl
@[simp, grind =] theorem reqStrictPosCostAndGain_iff (P : PowerNetworkOCP M J K nx nu) :
    P.ReqStrictPosCostAndGain ↔ (∀ m, 0 < P.b m) ∧ (∀ j m, 0 < P.G j m) := Iff.rfl

/-- Strict positivity of `b` and `G` implies nonnegativity of `b` and `G`. -/
theorem ReqStrictPosCostAndGain.reqNonnegCostAndGain {P : PowerNetworkOCP M J K nx nu}
    (h : P.ReqStrictPosCostAndGain) : P.ReqNonnegCostAndGain :=
  ⟨fun m ↦ (h.1 m).le, fun j m ↦ (h.2 j m).le⟩

/-- Self-loop exclusion: whenever converter `m`'s output connects to node `j` (`G j m ≠ 0`),
subsystem `m`'s states and inputs are not directly connected to node `j`. -/
def ReqNoSelfLoop (P : PowerNetworkOCP M J K nx nu) : Prop :=
  ∀ (j : Fin J) (m : Fin M), P.G j m ≠ 0 →
    (∀ i : Fin (nx m), P.E j ⟨m, i⟩ = 0) ∧ (∀ i : Fin (nu m), P.F j ⟨m, i⟩ = 0)
theorem reqNoSelfLoop_def (P : PowerNetworkOCP M J K nx nu) : P.ReqNoSelfLoop =
    ∀ (j : Fin J) (m : Fin M), P.G j m ≠ 0 →
      (∀ i : Fin (nx m), P.E j ⟨m, i⟩ = 0) ∧ (∀ i : Fin (nu m), P.F j ⟨m, i⟩ = 0) := rfl
@[simp, grind =] theorem reqNoSelfLoop_iff (P : PowerNetworkOCP M J K nx nu) :
    P.ReqNoSelfLoop ↔ ∀ (j : Fin J) (m : Fin M), P.G j m ≠ 0 →
      (∀ i : Fin (nx m), P.E j ⟨m, i⟩ = 0) ∧ (∀ i : Fin (nu m), P.F j ⟨m, i⟩ = 0) := Iff.rfl

/-- Partial derivative `∂h_m/∂y` of converter `m` with respect to its scalar output `ym`. -/
noncomputable def outputPartial (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) : ℝ := deriv (fun y ↦ P.h m xm um y) ym
theorem outputPartial_def (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) :
    P.outputPartial m xm um ym = deriv (fun y ↦ P.h m xm um y) ym := rfl
@[simp, grind =] theorem outputPartial_apply (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) :
    P.outputPartial m xm um ym = deriv (fun y ↦ P.h m xm um y) ym := rfl

/-- Coordinate partial derivative `∂h_m/∂u_{m,i}` of converter `m` with respect to input `i`. -/
noncomputable def inputPartial (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) (i : Fin (nu m)) : ℝ :=
  deriv (fun t ↦ P.h m xm (Function.update um i t) ym) (um i)
theorem inputPartial_def (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) (i : Fin (nu m)) :
    P.inputPartial m xm um ym i = deriv (fun t ↦ P.h m xm (Function.update um i t) ym) (um i) := rfl
@[simp, grind =] theorem inputPartial_apply (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) (i : Fin (nu m)) :
    P.inputPartial m xm um ym i = deriv (fun t ↦ P.h m xm (Function.update um i t) ym) (um i) := rfl

/-- Coordinate partial derivative `∂h_m/∂x_{m,i}` of converter `m` with respect to state `i`. -/
noncomputable def statePartial (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) (i : Fin (nx m)) : ℝ :=
  deriv (fun t ↦ P.h m (Function.update xm i t) um ym) (xm i)
theorem statePartial_def (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) (i : Fin (nx m)) :
    P.statePartial m xm um ym i = deriv (fun t ↦ P.h m (Function.update xm i t) um ym) (xm i) := rfl
@[simp, grind =] theorem statePartial_apply (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ) (i : Fin (nx m)) :
    P.statePartial m xm um ym i = deriv (fun t ↦ P.h m (Function.update xm i t) um ym) (xm i) := rfl

private lemma hasDerivAt_update_coord {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ Function.update v i t) (Pi.single i (1 : ℝ)) (v i) := by
  have heq : (fun t : ℝ ↦ Function.update v i t) =
      fun t : ℝ ↦ v + (t - v i) • Pi.single i (1 : ℝ) := by
    ext t j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ t - v i) 1 (v i) := (hasDerivAt_id (v i)).sub_const (v i)
  simpa [one_smul] using (hd.smul_const (Pi.single i (1 : ℝ))).const_add v

/-- Identifies `P.inputPartial m xm um ym i` with the directional Fréchet derivative along
`Pi.single i 1` whenever `u ↦ P.h m xm u ym` is differentiable at `um`. -/
theorem inputPartial_eq_fderiv (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ)
    (hu : DifferentiableAt ℝ (fun u ↦ P.h m xm u ym) um) (i : Fin (nu m)) :
    P.inputPartial m xm um ym i = fderiv ℝ (fun u ↦ P.h m xm u ym) um (Pi.single i 1) := by
  rw [inputPartial_apply]
  have hAt : HasFDerivAt (fun u ↦ P.h m xm u ym) (fderiv ℝ (fun u ↦ P.h m xm u ym) um)
      (Function.update um i (um i)) := by simpa [Function.update_eq_self] using hu.hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (um i) hAt (hasDerivAt_update_coord um i)).deriv

/-- Identifies `P.statePartial m xm um ym i` with the directional Fréchet derivative along
`Pi.single i 1` whenever `x ↦ P.h m x um ym` is differentiable at `xm`. -/
theorem statePartial_eq_fderiv (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm : Fin (nx m) → ℝ) (um : Fin (nu m) → ℝ) (ym : ℝ)
    (hx : DifferentiableAt ℝ (fun x ↦ P.h m x um ym) xm) (i : Fin (nx m)) :
    P.statePartial m xm um ym i = fderiv ℝ (fun x ↦ P.h m x um ym) xm (Pi.single i 1) := by
  rw [statePartial_apply]
  have hAt : HasFDerivAt (fun x ↦ P.h m x um ym) (fderiv ℝ (fun x ↦ P.h m x um ym) xm)
      (Function.update xm i (xm i)) := by simpa [Function.update_eq_self] using hx.hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt (xm i) hAt (hasDerivAt_update_coord xm i)).deriv

/-- Decomposes the joint Fréchet derivative of `P.hTuple m` into state, input, and output partial
derivatives whenever `P.hTuple m` is differentiable at `(xm, um, ym)`. -/
theorem fderiv_hTuple_apply (P : PowerNetworkOCP M J K nx nu) (m : Fin M)
    (xm dx : Fin (nx m) → ℝ) (um du : Fin (nu m) → ℝ) (ym dy : ℝ)
    (hd : DifferentiableAt ℝ (P.hTuple m) (xm, um, ym)) :
    fderiv ℝ (P.hTuple m) (xm, um, ym) (dx, du, dy) =
      dotProduct (P.statePartial m xm um ym) dx + dotProduct (P.inputPartial m xm um ym) du +
        P.outputPartial m xm um ym * dy := by
  let L := fderiv ℝ (P.hTuple m) (xm, um, ym)
  let gx : (Fin (nx m) → ℝ) →L[ℝ] (Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ :=
    (ContinuousLinearMap.id ℝ _).prod 0
  let gu : (Fin (nu m) → ℝ) →L[ℝ] (Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ :=
    (0 : _ →L[ℝ] _).prod ((ContinuousLinearMap.id ℝ _).prod 0)
  let gy : ℝ →L[ℝ] (Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ :=
    (0 : ℝ →L[ℝ] _).prod ((0 : ℝ →L[ℝ] _).prod (ContinuousLinearMap.id ℝ ℝ))
  have hdx : HasFDerivAt (fun x ↦ P.h m x um ym) (L.comp gx) xm := by
    have h1 : HasFDerivAt (P.hTuple m) L (gx xm + (0, um, ym)) := by
      simpa [gx, L] using hd.hasFDerivAt
    exact (show (P.hTuple m) ∘ (fun x ↦ gx x + (0, um, ym)) = fun x ↦ P.h m x um ym from
      funext fun x ↦ by simp [gx, hTuple]) ▸ h1.comp xm (gx.hasFDerivAt.add_const _)
  have hdu : HasFDerivAt (fun u ↦ P.h m xm u ym) (L.comp gu) um := by
    have h1 : HasFDerivAt (P.hTuple m) L (gu um + (xm, 0, ym)) := by
      simpa [gu, L] using hd.hasFDerivAt
    exact (show (P.hTuple m) ∘ (fun u ↦ gu u + (xm, 0, ym)) = fun u ↦ P.h m xm u ym from
      funext fun u ↦ by simp [gu, hTuple]) ▸ h1.comp um (gu.hasFDerivAt.add_const _)
  have hdy : HasFDerivAt (fun y : ℝ ↦ P.h m xm um y) (L.comp gy) ym := by
    have h1 : HasFDerivAt (P.hTuple m) L (gy ym + (xm, um, 0)) := by
      simpa [gy, L] using hd.hasFDerivAt
    exact (show (P.hTuple m) ∘ (fun y : ℝ ↦ gy y + (xm, um, 0)) = fun y ↦ P.h m xm um y from
      funext fun y ↦ by simp [gy, hTuple]) ▸ h1.comp ym (gy.hasFDerivAt.add_const _)
  have hst : ∀ i, P.statePartial m xm um ym i = L (Pi.single i 1, 0, 0) := fun i ↦ by
    rw [P.statePartial_eq_fderiv m xm um ym hdx.differentiableAt i, hdx.fderiv]; rfl
  have hin : ∀ i, P.inputPartial m xm um ym i = L (0, Pi.single i 1, 0) := fun i ↦ by
    rw [P.inputPartial_eq_fderiv m xm um ym hdu.differentiableAt i, hdu.fderiv]; rfl
  have hout : P.outputPartial m xm um ym = L (0, 0, 1) := by
    rw [outputPartial_apply, hdy.hasDerivAt.deriv]; rfl
  have hsplit : (dx, du, dy) =
      (∑ i : Fin (nx m), dx i • ((Pi.single i (1 : ℝ), (0 : Fin (nu m) → ℝ), (0 : ℝ)))) +
      (∑ i : Fin (nu m), du i • (((0 : Fin (nx m) → ℝ), Pi.single i (1 : ℝ), (0 : ℝ)))) +
      dy • ((0 : Fin (nx m) → ℝ), (0 : Fin (nu m) → ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · ext j; simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  change L (dx, du, dy) = _
  rw [hsplit, map_add, map_add, map_sum, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul, dotProduct, hst, hin, hout]
  exact congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)) (mul_comm _ _)

section ImplicitJac
variable (P : PowerNetworkOCP M J K nx nu) (xk : StateIdx nx → ℝ) (uk : InputIdx nu → ℝ)
  (yk : Fin M → ℝ)

/-- Block-diagonal implicit input Jacobian `diag(∂y_1/∂u_1, ..., ∂y_M/∂u_M)` with entries
`-(∂h_m/∂y)⁻¹ * (∂h_m/∂u_{m,i})` on subsystem block `m`. -/
noncomputable def implicitInputJac : Matrix (Fin M) (InputIdx nu) ℝ :=
  Matrix.of fun m idx ↦ if m = idx.1 then
    -(P.outputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1))⁻¹ *
      P.inputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1) idx.2 else 0

theorem implicitInputJac_def : P.implicitInputJac xk uk yk = Matrix.of fun m idx ↦ if m = idx.1 then
    -(P.outputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1))⁻¹ *
      P.inputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1) idx.2 else 0 :=
  rfl
@[simp, grind =] theorem implicitInputJac_apply (m : Fin M) (idx : InputIdx nu) :
    P.implicitInputJac xk uk yk m idx = if m = idx.1 then
      -(P.outputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1))⁻¹ *
        P.inputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1) idx.2
      else 0 := rfl

/-- Matrix-vector action of `P.implicitInputJac` on a stacked input perturbation `du`. -/
theorem implicitInputJac_mulVec_apply (du : InputIdx nu → ℝ) (m : Fin M) :
    (P.implicitInputJac xk uk yk *ᵥ du) m =
      -(P.outputPartial m (subsysState xk m) (subsysInput uk m) (yk m))⁻¹ *
        dotProduct (P.inputPartial m (subsysState xk m) (subsysInput uk m) (yk m))
          (subsysInput du m) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, implicitInputJac_apply,
    subsysInput_apply, ite_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_eq_single m
    (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (Ne.symm hx))
    (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl]; ring

/-- Entrywise formula for the product `P.G * P.implicitInputJac xk uk yk`. -/
theorem mul_implicitInputJac_apply (j : Fin J) (m : Fin M) (i : Fin (nu m)) :
    (P.G * P.implicitInputJac xk uk yk) j ⟨m, i⟩ =
      P.G j m * (-(P.outputPartial m (subsysState xk m) (subsysInput uk m) (yk m))⁻¹ *
        P.inputPartial m (subsysState xk m) (subsysInput uk m) (yk m) i) := by
  simp [Matrix.mul_apply]

/-- Block-diagonal implicit state Jacobian `diag(∂y_1/∂x_1, ..., ∂y_M/∂x_M)` with entries
`-(∂h_m/∂y)⁻¹ * (∂h_m/∂x_{m,i})` on subsystem block `m`. -/
noncomputable def implicitStateJac : Matrix (Fin M) (StateIdx nx) ℝ :=
  Matrix.of fun m idx ↦ if m = idx.1 then
    -(P.outputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1))⁻¹ *
      P.statePartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1) idx.2 else 0

theorem implicitStateJac_def : P.implicitStateJac xk uk yk = Matrix.of fun m idx ↦ if m = idx.1 then
    -(P.outputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1))⁻¹ *
      P.statePartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1) idx.2 else 0 :=
  rfl
@[simp, grind =] theorem implicitStateJac_apply (m : Fin M) (idx : StateIdx nx) :
    P.implicitStateJac xk uk yk m idx = if m = idx.1 then
      -(P.outputPartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1))⁻¹ *
        P.statePartial idx.1 (subsysState xk idx.1) (subsysInput uk idx.1) (yk idx.1) idx.2
      else 0 := rfl

/-- Matrix-vector action of `P.implicitStateJac` on a stacked state perturbation `dx`. -/
theorem implicitStateJac_mulVec_apply (dx : StateIdx nx → ℝ) (m : Fin M) :
    (P.implicitStateJac xk uk yk *ᵥ dx) m =
      -(P.outputPartial m (subsysState xk m) (subsysInput uk m) (yk m))⁻¹ *
        dotProduct (P.statePartial m (subsysState xk m) (subsysInput uk m) (yk m))
          (subsysState dx m) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, implicitStateJac_apply,
    subsysState_apply, ite_mul, zero_mul, Finset.mul_sum]
  rw [Finset.sum_eq_single m
    (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (Ne.symm hx))
    (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ite_eq_left rfl]; ring

/-- Entrywise formula for the product `P.G * P.implicitStateJac xk uk yk`. -/
theorem mul_implicitStateJac_apply (j : Fin J) (m : Fin M) (i : Fin (nx m)) :
    (P.G * P.implicitStateJac xk uk yk) j ⟨m, i⟩ =
      P.G j m * (-(P.outputPartial m (subsysState xk m) (subsysInput uk m) (yk m))⁻¹ *
        P.statePartial m (subsysState xk m) (subsysInput uk m) (yk m) i) := by
  simp [Matrix.mul_apply]
end ImplicitJac

/-- Full-row-rank condition: along every relaxed-feasible trajectory `w` and stage `k`,
`P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)` has full row rank `J`. -/
def ReqFullRowRank (P : PowerNetworkOCP M J K nx nu) : Prop :=
  ∀ w ∈ P.relaxedFeasibleSet, ∀ k : Fin K,
    Matrix.rank (P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) = J

theorem reqFullRowRank_def (P : PowerNetworkOCP M J K nx nu) :
    P.ReqFullRowRank = ∀ w ∈ P.relaxedFeasibleSet, ∀ k : Fin K,
      Matrix.rank (P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) = J := rfl
@[simp, grind =] theorem reqFullRowRank_iff (P : PowerNetworkOCP M J K nx nu) :
    P.ReqFullRowRank ↔ ∀ w ∈ P.relaxedFeasibleSet, ∀ k : Fin K,
      Matrix.rank (P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) = J :=
  Iff.rfl

/-- Sufficient box-level criterion for `ReqFullRowRank`: full row rank `J` at all `(xk, uk, yk)`
whose subsystem slices lie in `P.subsysBox k m`. -/
theorem ReqFullRowRank.of_subsysBox {P : PowerNetworkOCP M J K nx nu}
    (hrank : ∀ (k : Fin K) (xk : StateIdx nx → ℝ) (uk : InputIdx nu → ℝ) (yk : Fin M → ℝ),
      (∀ m : Fin M, (subsysState xk m, subsysInput uk m) ∈ P.subsysBox k m) →
      Matrix.rank (P.F + P.G * P.implicitInputJac xk uk yk) = J) :
    P.ReqFullRowRank :=
  fun w hw k ↦ hrank k (w.x k.castSucc) (w.u k) (w.y k) fun m ↦
    P.mem_subsysBox_of_isBoxFeasible hw.1.2.1 k m

end Requirements
end PowerNetworkOCP

/-! ### 5. Canonical `Optimization.NonlinearProgram` Bridge (`toRelaxedNLP`) -/

/-- Stacked primal variable index covering states `x`, inputs `u`, converter outputs `y`, and node
slacks `s` across the discrete horizon. -/
abbrev PrimalIdx (M J K : ℕ) (nx nu : Fin M → ℕ) : Type :=
  (Fin (K + 1) × StateIdx nx) ⊕ (Fin K × InputIdx nu) ⊕ (Fin K × Fin M) ⊕ (Fin K × Fin J)
theorem primalIdx_def (M J K : ℕ) (nx nu : Fin M → ℕ) : PrimalIdx M J K nx nu =
    ((Fin (K + 1) × StateIdx nx) ⊕ (Fin K × InputIdx nu) ⊕ (Fin K × Fin M) ⊕ (Fin K × Fin J)) :=
  rfl

namespace Trajectory
section Euclidean
variable {M J K : ℕ} {nx nu : Fin M → ℕ} (w : Trajectory M J K nx nu)
  (z : EuclideanSpace ℝ (PrimalIdx M J K nx nu))

/-- Linear equivalence between `Trajectory M J K nx nu` and the finite-dimensional Euclidean
primal space `EuclideanSpace ℝ (PrimalIdx M J K nx nu)`. -/
def equivEuclidean : Trajectory M J K nx nu ≃ₗ[ℝ] EuclideanSpace ℝ (PrimalIdx M J K nx nu) where
  toFun w := WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl (k, i) => w.x k i | Sum.inr (Sum.inl (k, i)) => w.u k i
    | Sum.inr (Sum.inr (Sum.inl (k, m))) => w.y k m
    | Sum.inr (Sum.inr (Sum.inr (k, j))) => w.s k j
  map_add' _ _ := by ext idx; rcases idx with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, m⟩ | ⟨k, j⟩ <;> simp
  map_smul' _ _ := by ext idx; rcases idx with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, m⟩ | ⟨k, j⟩ <;> simp
  invFun z := ⟨fun k i ↦ z (Sum.inl (k, i)), fun k i ↦ z (Sum.inr (Sum.inl (k, i))),
    fun k m ↦ z (Sum.inr (Sum.inr (Sum.inl (k, m)))),
    fun k j ↦ z (Sum.inr (Sum.inr (Sum.inr (k, j))))⟩
  left_inv _ := by ext <;> rfl
  right_inv z := by ext idx; rcases idx with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, m⟩ | ⟨k, j⟩ <;> rfl

theorem equivEuclidean_def (idx : PrimalIdx M J K nx nu) :
    equivEuclidean w idx = match idx with
      | Sum.inl (k, i) => w.x k i | Sum.inr (Sum.inl (k, i)) => w.u k i
      | Sum.inr (Sum.inr (Sum.inl (k, m))) => w.y k m
      | Sum.inr (Sum.inr (Sum.inr (k, j))) => w.s k j := rfl
@[simp, grind =] theorem equivEuclidean_apply_x (k : Fin (K + 1)) (i : StateIdx nx) :
    equivEuclidean w (Sum.inl (k, i)) = w.x k i := rfl
@[simp, grind =] theorem equivEuclidean_apply_u (k : Fin K) (i : InputIdx nu) :
    equivEuclidean w (Sum.inr (Sum.inl (k, i))) = w.u k i := rfl
@[simp, grind =] theorem equivEuclidean_apply_y (k : Fin K) (m : Fin M) :
    equivEuclidean w (Sum.inr (Sum.inr (Sum.inl (k, m)))) = w.y k m := rfl
@[simp, grind =] theorem equivEuclidean_apply_s (k : Fin K) (j : Fin J) :
    equivEuclidean w (Sum.inr (Sum.inr (Sum.inr (k, j)))) = w.s k j := rfl
@[simp, grind =] theorem equivEuclidean_symm_x (k : Fin (K + 1)) (i : StateIdx nx) :
    (equivEuclidean.symm z).x k i = z (Sum.inl (k, i)) := rfl
@[simp, grind =] theorem equivEuclidean_symm_u (k : Fin K) (i : InputIdx nu) :
    (equivEuclidean.symm z).u k i = z (Sum.inr (Sum.inl (k, i))) := rfl
@[simp, grind =] theorem equivEuclidean_symm_y (k : Fin K) (m : Fin M) :
    (equivEuclidean.symm z).y k m = z (Sum.inr (Sum.inr (Sum.inl (k, m)))) := rfl
@[simp, grind =] theorem equivEuclidean_symm_s (k : Fin K) (j : Fin J) :
    (equivEuclidean.symm z).s k j = z (Sum.inr (Sum.inr (Sum.inr (k, j)))) := rfl
end Euclidean
end Trajectory

namespace PowerNetworkOCP
section NLPBridge
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Equality constraint index for `toRelaxedNLP`: initial state, dynamics transitions, network
balances, and conservative node slacks `s k j = 0`. -/
abbrev RelaxedEqIdx (P : PowerNetworkOCP M J K nx nu) : Type :=
  StateIdx nx ⊕ (Fin K × StateIdx nx) ⊕ (Fin K × Fin J) ⊕
    (Fin K × {j : Fin J // P.isDissipative j = false})
theorem relaxedEqIdx_def (P : PowerNetworkOCP M J K nx nu) :
    P.RelaxedEqIdx = (StateIdx nx ⊕ (Fin K × StateIdx nx) ⊕ (Fin K × Fin J) ⊕
      (Fin K × {j : Fin J // P.isDissipative j = false})) := rfl

/-- Inequality constraint index for `toRelaxedNLP`: relaxed converter inequalities
`0 ≤ -h_m(...)`, lower/upper state bounds, lower/upper input bounds, and dissipative node slacks
`0 ≤ s k j`. -/
abbrev RelaxedIneqIdx (P : PowerNetworkOCP M J K nx nu) : Type :=
  (Fin K × Fin M) ⊕ (Fin (K + 1) × StateIdx nx) ⊕ (Fin (K + 1) × StateIdx nx) ⊕
    (Fin K × InputIdx nu) ⊕ (Fin K × InputIdx nu) ⊕
    (Fin K × {j : Fin J // P.isDissipative j = true})
theorem relaxedIneqIdx_def (P : PowerNetworkOCP M J K nx nu) :
    P.RelaxedIneqIdx = ((Fin K × Fin M) ⊕ (Fin (K + 1) × StateIdx nx) ⊕
      (Fin (K + 1) × StateIdx nx) ⊕ (Fin K × InputIdx nu) ⊕ (Fin K × InputIdx nu) ⊕
      (Fin K × {j : Fin J // P.isDissipative j = true})) := rfl

/-- Canonical `Optimization.NonlinearProgram` representation of the convex-relaxed power-network
optimal control problem on `EuclideanSpace ℝ (PrimalIdx M J K nx nu)`. -/
def toRelaxedNLP (P : PowerNetworkOCP M J K nx nu) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (PrimalIdx M J K nx nu))
      P.RelaxedEqIdx P.RelaxedIneqIdx where
  obj z := P.objective (Trajectory.equivEuclidean.symm z)
  eqCon idx z := let w := Trajectory.equivEuclidean.symm z; match idx with
    | Sum.inl i => w.x 0 i - P.xInit i
    | Sum.inr (Sum.inl (k, i)) => w.x k.succ i - (P.A *ᵥ w.x k.castSucc + P.B *ᵥ w.u k + P.f k) i
    | Sum.inr (Sum.inr (Sum.inl (k, j))) =>
        (P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k - P.v k) j
    | Sum.inr (Sum.inr (Sum.inr (k, j))) => w.s k j.1
  ineqCon idx z := let w := Trajectory.equivEuclidean.symm z; match idx with
    | Sum.inl (k, m) => -P.evalConverter w k m
    | Sum.inr (Sum.inl (k, i)) => w.x k i - P.xLower k i
    | Sum.inr (Sum.inr (Sum.inl (k, i))) => P.xUpper k i - w.x k i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i)))) => w.u k i - P.uLower k i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i))))) => P.uUpper k i - w.u k i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j))))) => w.s k j.1

theorem toRelaxedNLP_def (P : PowerNetworkOCP M J K nx nu) :
    P.toRelaxedNLP = ⟨fun z ↦ P.objective (Trajectory.equivEuclidean.symm z),
      P.toRelaxedNLP.eqCon, P.toRelaxedNLP.ineqCon⟩ := rfl

section ToRelaxedNLPSimp
variable (P : PowerNetworkOCP M J K nx nu) (z : EuclideanSpace ℝ (PrimalIdx M J K nx nu))

@[simp, grind =] theorem toRelaxedNLP_obj_apply :
    P.toRelaxedNLP.obj z = P.objective (Trajectory.equivEuclidean.symm z) := rfl
@[simp, grind =] theorem toRelaxedNLP_eqCon_init (i : StateIdx nx) :
    P.toRelaxedNLP.eqCon (Sum.inl i) z = z (Sum.inl (0, i)) - P.xInit i := rfl
@[simp, grind =] theorem toRelaxedNLP_eqCon_dyn (k : Fin K) (i : StateIdx nx) :
    P.toRelaxedNLP.eqCon (Sum.inr (Sum.inl (k, i))) z = z (Sum.inl (k.succ, i)) -
      (P.A *ᵥ (Trajectory.equivEuclidean.symm z).x k.castSucc +
        P.B *ᵥ (Trajectory.equivEuclidean.symm z).u k + P.f k) i := rfl
@[simp, grind =] theorem toRelaxedNLP_eqCon_net (k : Fin K) (j : Fin J) :
    P.toRelaxedNLP.eqCon (Sum.inr (Sum.inr (Sum.inl (k, j)))) z =
      (P.E *ᵥ (Trajectory.equivEuclidean.symm z).x k.castSucc +
        P.F *ᵥ (Trajectory.equivEuclidean.symm z).u k +
        P.G *ᵥ (Trajectory.equivEuclidean.symm z).y k +
        (Trajectory.equivEuclidean.symm z).s k - P.v k) j := rfl
@[simp, grind =] theorem toRelaxedNLP_eqCon_slack (k : Fin K)
    (j : {j : Fin J // P.isDissipative j = false}) :
    P.toRelaxedNLP.eqCon (Sum.inr (Sum.inr (Sum.inr (k, j)))) z =
      z (Sum.inr (Sum.inr (Sum.inr (k, j.1)))) := rfl
@[simp, grind =] theorem toRelaxedNLP_ineqCon_conv (k : Fin K) (m : Fin M) :
    P.toRelaxedNLP.ineqCon (Sum.inl (k, m)) z =
      -P.evalConverter (Trajectory.equivEuclidean.symm z) k m := rfl
@[simp, grind =] theorem toRelaxedNLP_ineqCon_xLower (k : Fin (K + 1)) (i : StateIdx nx) :
    P.toRelaxedNLP.ineqCon (Sum.inr (Sum.inl (k, i))) z = z (Sum.inl (k, i)) - P.xLower k i := rfl
@[simp, grind =] theorem toRelaxedNLP_ineqCon_xUpper (k : Fin (K + 1)) (i : StateIdx nx) :
    P.toRelaxedNLP.ineqCon (Sum.inr (Sum.inr (Sum.inl (k, i)))) z =
      P.xUpper k i - z (Sum.inl (k, i)) := rfl
@[simp, grind =] theorem toRelaxedNLP_ineqCon_uLower (k : Fin K) (i : InputIdx nu) :
    P.toRelaxedNLP.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i))))) z =
      z (Sum.inr (Sum.inl (k, i))) - P.uLower k i := rfl
@[simp, grind =] theorem toRelaxedNLP_ineqCon_uUpper (k : Fin K) (i : InputIdx nu) :
    P.toRelaxedNLP.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i)))))) z =
      P.uUpper k i - z (Sum.inr (Sum.inl (k, i))) := rfl
@[simp, grind =] theorem toRelaxedNLP_ineqCon_slack (k : Fin K)
    (j : {j : Fin J // P.isDissipative j = true}) :
    P.toRelaxedNLP.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j)))))) z =
      z (Sum.inr (Sum.inr (Sum.inr (k, j.1)))) := rfl
end ToRelaxedNLPSimp

/-- Exact equivalence between `Optimization.NonlinearProgram.IsFeasible` on `P.toRelaxedNLP` and
`P.IsRelaxedFeasible`. -/
theorem toRelaxedNLP_isFeasible_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) :
    P.toRelaxedNLP.IsFeasible (Trajectory.equivEuclidean w) ↔ P.IsRelaxedFeasible w := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, isRelaxedFeasible_iff, isOmegaFeasible_iff,
    isDynamicsFeasible_iff, isBoxFeasible_iff, P.isSlackFeasible_iff_split, isNetworkFeasible_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ?_, fun ⟨⟨⟨hx0, hdyn⟩, ⟨hxB, huB⟩, ⟨hsPos, hsZero⟩⟩, hnet, hconv⟩ ↦
    ⟨?_, ?_⟩⟩
  · refine ⟨⟨⟨funext fun i ↦ sub_eq_zero.1 (by simpa using heq (Sum.inl i)),
        fun k ↦ funext fun i ↦ sub_eq_zero.1 (by simpa using heq (Sum.inr (Sum.inl (k, i))))⟩,
      ⟨fun k i ↦ ⟨sub_nonneg.1 (by simpa using hineq (Sum.inr (Sum.inl (k, i)))),
          sub_nonneg.1 (by simpa using hineq (Sum.inr (Sum.inr (Sum.inl (k, i)))))⟩,
       fun k i ↦ ⟨sub_nonneg.1
            (by simpa using hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i)))))),
          sub_nonneg.1
            (by simpa using hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i)))))))⟩⟩,
      ⟨fun k j hj ↦ by
          simpa using hineq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, ⟨j, hj⟩)))))),
       fun k j hj ↦ by simpa using heq (Sum.inr (Sum.inr (Sum.inr (k, ⟨j, hj⟩))))⟩⟩,
      fun k ↦ funext fun j ↦ sub_eq_zero.1
        (by simpa using heq (Sum.inr (Sum.inr (Sum.inl (k, j))))),
      fun k m ↦ neg_nonneg.1 (by simpa using hineq (Sum.inl (k, m)))⟩
  · rintro (i | ⟨k, i⟩ | ⟨k, j⟩ | ⟨k, j, hj⟩)
    · simp [hx0]
    · simp [hdyn]
    · simp [hnet]
    · simp [hsZero k j hj]
  · rintro (⟨k, m⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, j, hj⟩)
    · simpa using hconv k m
    · simpa [sub_nonneg] using (hxB k i).1
    · simpa [sub_nonneg] using (hxB k i).2
    · simpa [sub_nonneg] using (huB k i).1
    · simpa [sub_nonneg] using (huB k i).2
    · simpa using hsPos k j hj

/-- Convexity of `P.toRelaxedNLP.feasibleSet` under `P.ReqConvex`. -/
theorem ReqConvex.convex_toRelaxedNLP_feasibleSet {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) : Convex ℝ P.toRelaxedNLP.feasibleSet := by
  have himg : P.toRelaxedNLP.feasibleSet = Trajectory.equivEuclidean '' P.relaxedFeasibleSet := by
    ext z
    exact ⟨fun hz ↦ ⟨Trajectory.equivEuclidean.symm z,
        (P.toRelaxedNLP_isFeasible_iff _).1 (by simpa using hz), by simp⟩,
      fun ⟨w, hw, hzw⟩ ↦ hzw ▸ (P.toRelaxedNLP_isFeasible_iff w).2 hw⟩
  rw [himg]
  exact hconv.convex_relaxedFeasibleSet.linear_image Trajectory.equivEuclidean.toLinearMap

/-- Convexity of `P.toRelaxedNLP.obj` on `P.toRelaxedNLP.feasibleSet` under `P.ReqConvex`. -/
theorem ReqConvex.convexOn_toRelaxedNLP_obj {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) : ConvexOn ℝ P.toRelaxedNLP.feasibleSet P.toRelaxedNLP.obj := by
  refine ⟨hconv.convex_toRelaxedNLP_feasibleSet, fun z₁ _ z₂ _ a b _ _ _ ↦ ?_⟩
  simp only [toRelaxedNLP_obj_apply, ← P.objectiveLinearMap_apply, map_add, map_smul, smul_eq_mul]
  exact le_rfl

/-- Under `P.ReqConvex`, every feasible local minimum of `P.toRelaxedNLP.obj` on
`P.toRelaxedNLP.feasibleSet` is a global minimum. -/
theorem ReqConvex.isMinOn_toRelaxedNLP_of_isLocalMinOn {P : PowerNetworkOCP M J K nx nu}
    (hconv : P.ReqConvex) {z : EuclideanSpace ℝ (PrimalIdx M J K nx nu)}
    (hz : z ∈ P.toRelaxedNLP.feasibleSet)
    (hmin : IsLocalMinOn P.toRelaxedNLP.obj P.toRelaxedNLP.feasibleSet z) :
    IsMinOn P.toRelaxedNLP.obj P.toRelaxedNLP.feasibleSet z :=
  IsMinOn.of_isLocalMinOn_of_convexOn hz hmin hconv.convexOn_toRelaxedNLP_obj

private lemma strictFDeriv_and_apply_coord {fn : EuclideanSpace ℝ (PrimalIdx M J K nx nu) → ℝ}
    (idx : PrimalIdx M J K nx nu) (s c : ℝ)
    (hfn : ∀ y, fn y = s * y idx + c) (z : EuclideanSpace ℝ (PrimalIdx M J K nx nu)) :
    HasStrictFDerivAt fn (fderiv ℝ fn z) z ∧
      ∀ dw : Trajectory M J K nx nu,
        fderiv ℝ fn z (Trajectory.equivEuclidean dw) = s * Trajectory.equivEuclidean dw idx := by
  have hs : HasStrictFDerivAt fn (s • EuclideanSpace.proj (𝕜 := ℝ) idx) z := by
    rw [show fn = fun y ↦ s • (EuclideanSpace.proj (𝕜 := ℝ) idx y) + c from
      funext fun y ↦ by simpa [smul_eq_mul] using hfn y]
    exact ((s • EuclideanSpace.proj (𝕜 := ℝ) idx).hasStrictFDerivAt).add_const c
  rw [hs.hasFDerivAt.fderiv]; exact ⟨hs, fun _ ↦ rfl⟩

private lemma strictFDeriv_and_apply_traj {fn : EuclideanSpace ℝ (PrimalIdx M J K nx nu) → ℝ}
    (g : Trajectory M J K nx nu →ₗ[ℝ] ℝ) (c : ℝ)
    (hfn : ∀ y, fn y = g (Trajectory.equivEuclidean.symm y) + c)
    (z : EuclideanSpace ℝ (PrimalIdx M J K nx nu)) :
    HasStrictFDerivAt fn (fderiv ℝ fn z) z ∧
      ∀ dw : Trajectory M J K nx nu, fderiv ℝ fn z (Trajectory.equivEuclidean dw) = g dw := by
  have hs : HasStrictFDerivAt fn
      (g.comp Trajectory.equivEuclidean.symm.toLinearMap).toContinuousLinearMap z := by
    rw [show fn = fun y ↦ g (Trajectory.equivEuclidean.symm y) + c from funext hfn]
    exact (g.comp Trajectory.equivEuclidean.symm.toLinearMap).toContinuousLinearMap
      |>.hasStrictFDerivAt.add_const c
  rw [hs.hasFDerivAt.fderiv]; exact ⟨hs, fun dw ↦ by simp⟩

private def dynLinMap (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (i : StateIdx nx) :
    Trajectory M J K nx nu →ₗ[ℝ] ℝ where
  toFun w := w.x k.succ i - (P.A *ᵥ w.x k.castSucc + P.B *ᵥ w.u k) i
  map_add' w₁ w₂ := by
    simp only [Trajectory.add_x, Trajectory.add_u, Pi.add_apply, Matrix.mulVec_add]; ring
  map_smul' r w := by
    simp only [Trajectory.smul_x, Trajectory.smul_u, Pi.add_apply, Pi.smul_apply,
      Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply]; ring

private def netLinMap (P : PowerNetworkOCP M J K nx nu) (k : Fin K) (j : Fin J) :
    Trajectory M J K nx nu →ₗ[ℝ] ℝ where
  toFun w := (P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k) j
  map_add' w₁ w₂ := by
    simp only [Trajectory.add_x, Trajectory.add_u, Trajectory.add_y, Trajectory.add_s,
      Pi.add_apply, Matrix.mulVec_add]; ring
  map_smul' r w := by
    simp only [Trajectory.smul_x, Trajectory.smul_u, Trajectory.smul_y, Trajectory.smul_s,
      Pi.add_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply]; ring

section NLPFDeriv
variable (P : PowerNetworkOCP M J K nx nu) (z : EuclideanSpace ℝ (PrimalIdx M J K nx nu))
  (dw : Trajectory M J K nx nu)

/-- Strict Fréchet differentiability of `P.toRelaxedNLP.obj` at every point `z`. -/
theorem hasStrictFDerivAt_toRelaxedNLP_obj :
    HasStrictFDerivAt P.toRelaxedNLP.obj (fderiv ℝ P.toRelaxedNLP.obj z) z :=
  (strictFDeriv_and_apply_traj P.objectiveLinearMap 0 (fun y ↦ by simp) z).1
@[simp] theorem fderiv_toRelaxedNLP_obj_apply :
    fderiv ℝ P.toRelaxedNLP.obj z (Trajectory.equivEuclidean dw) = P.objective dw :=
  (strictFDeriv_and_apply_traj P.objectiveLinearMap 0 (fun y ↦ by simp) z).2 dw

/-- Strict Fréchet differentiability of every equality constraint `P.toRelaxedNLP.eqCon idx`. -/
theorem hasStrictFDerivAt_toRelaxedNLP_eqCon (idx : P.RelaxedEqIdx) :
    HasStrictFDerivAt (P.toRelaxedNLP.eqCon idx) (fderiv ℝ (P.toRelaxedNLP.eqCon idx) z) z := by
  rcases idx with i | ⟨k, i⟩ | ⟨k, j⟩ | ⟨k, j⟩
  · exact (strictFDeriv_and_apply_coord (Sum.inl (0, i)) 1 (-P.xInit i)
      (fun y ↦ by simp; ring) z).1
  · exact (strictFDeriv_and_apply_traj (P.dynLinMap k i) (-P.f k i)
      (fun y ↦ by simp [dynLinMap]; ring) z).1
  · exact (strictFDeriv_and_apply_traj (P.netLinMap k j) (-P.v k j)
      (fun y ↦ by simp [netLinMap, sub_eq_add_neg]) z).1
  · exact (strictFDeriv_and_apply_coord (Sum.inr (Sum.inr (Sum.inr (k, j.1)))) 1 0
      (fun y ↦ by simp) z).1

@[simp] theorem fderiv_toRelaxedNLP_eqCon_init_apply (i : StateIdx nx) :
    fderiv ℝ (P.toRelaxedNLP.eqCon (Sum.inl i)) z (Trajectory.equivEuclidean dw) = dw.x 0 i := by
  simpa using (strictFDeriv_and_apply_coord (Sum.inl (0, i)) 1 (-P.xInit i)
    (fun y ↦ by simp; ring) z).2 dw
@[simp] theorem fderiv_toRelaxedNLP_eqCon_dyn_apply (k : Fin K) (i : StateIdx nx) :
    fderiv ℝ (P.toRelaxedNLP.eqCon (Sum.inr (Sum.inl (k, i)))) z (Trajectory.equivEuclidean dw) =
      dw.x k.succ i - (P.A *ᵥ dw.x k.castSucc + P.B *ᵥ dw.u k) i :=
  (strictFDeriv_and_apply_traj (P.dynLinMap k i) (-P.f k i)
    (fun y ↦ by simp [dynLinMap]; ring) z).2 dw
@[simp] theorem fderiv_toRelaxedNLP_eqCon_net_apply (k : Fin K) (j : Fin J) :
    fderiv ℝ (P.toRelaxedNLP.eqCon (Sum.inr (Sum.inr (Sum.inl (k, j))))) z
        (Trajectory.equivEuclidean dw) =
      (P.E *ᵥ dw.x k.castSucc + P.F *ᵥ dw.u k + P.G *ᵥ dw.y k + dw.s k) j :=
  (strictFDeriv_and_apply_traj (P.netLinMap k j) (-P.v k j)
    (fun y ↦ by simp [netLinMap, sub_eq_add_neg]) z).2 dw
@[simp] theorem fderiv_toRelaxedNLP_eqCon_slack_apply (k : Fin K)
    (j : {j : Fin J // P.isDissipative j = false}) :
    fderiv ℝ (P.toRelaxedNLP.eqCon (Sum.inr (Sum.inr (Sum.inr (k, j))))) z
        (Trajectory.equivEuclidean dw) = dw.s k j.1 := by
  simpa using (strictFDeriv_and_apply_coord (Sum.inr (Sum.inr (Sum.inr (k, j.1)))) 1 0
    (fun y ↦ by simp) z).2 dw
@[simp] theorem fderiv_toRelaxedNLP_ineqCon_xLower_apply (k : Fin (K + 1)) (i : StateIdx nx) :
    fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inr (Sum.inl (k, i)))) z
        (Trajectory.equivEuclidean dw) = dw.x k i := by
  simpa using (strictFDeriv_and_apply_coord (Sum.inl (k, i)) 1 (-P.xLower k i)
    (fun y ↦ by simp; ring) z).2 dw
@[simp] theorem fderiv_toRelaxedNLP_ineqCon_xUpper_apply (k : Fin (K + 1)) (i : StateIdx nx) :
    fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inr (Sum.inr (Sum.inl (k, i))))) z
        (Trajectory.equivEuclidean dw) = -dw.x k i := by
  simpa using (strictFDeriv_and_apply_coord (Sum.inl (k, i)) (-1) (P.xUpper k i)
    (fun y ↦ by simp; ring) z).2 dw
@[simp] theorem fderiv_toRelaxedNLP_ineqCon_uLower_apply (k : Fin K) (i : InputIdx nu) :
    fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i)))))) z
        (Trajectory.equivEuclidean dw) = dw.u k i := by
  simpa using (strictFDeriv_and_apply_coord (Sum.inr (Sum.inl (k, i))) 1 (-P.uLower k i)
    (fun y ↦ by simp; ring) z).2 dw
@[simp] theorem fderiv_toRelaxedNLP_ineqCon_uUpper_apply (k : Fin K) (i : InputIdx nu) :
    fderiv ℝ (P.toRelaxedNLP.ineqCon
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i))))))) z
        (Trajectory.equivEuclidean dw) = -dw.u k i := by
  simpa using (strictFDeriv_and_apply_coord (Sum.inr (Sum.inl (k, i))) (-1) (P.uUpper k i)
    (fun y ↦ by simp; ring) z).2 dw
@[simp] theorem fderiv_toRelaxedNLP_ineqCon_slack_apply (k : Fin K)
    (j : {j : Fin J // P.isDissipative j = true}) :
    fderiv ℝ (P.toRelaxedNLP.ineqCon
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j))))))) z
        (Trajectory.equivEuclidean dw) = dw.s k j.1 := by
  simpa using (strictFDeriv_and_apply_coord (Sum.inr (Sum.inr (Sum.inr (k, j.1)))) 1 0
    (fun y ↦ by simp) z).2 dw
end NLPFDeriv

private def convSliceLM (k : Fin K) (m : Fin M) :
    Trajectory M J K nx nu →ₗ[ℝ] ((Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ) where
  toFun w := (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private noncomputable def convSliceCLM (k : Fin K) (m : Fin M) :
    EuclideanSpace ℝ (PrimalIdx M J K nx nu) →L[ℝ] ((Fin (nx m) → ℝ) × (Fin (nu m) → ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    (convSliceLM (J := J) (nx := nx) (nu := nu) k m ∘ₗ Trajectory.equivEuclidean.symm.toLinearMap)

private lemma convSliceCLM_apply_equiv (k : Fin K) (m : Fin M) (w : Trajectory M J K nx nu) :
    convSliceCLM (J := J) (nx := nx) (nu := nu) k m (Trajectory.equivEuclidean w) =
      (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m) := by
  simp only [convSliceCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]; rfl

/-- Directional Fréchet derivative of the converter inequality constraint
`P.toRelaxedNLP.ineqCon (Sum.inl (k, m))` along `Trajectory.equivEuclidean dw`. -/
theorem fderiv_toRelaxedNLP_ineqCon_conv_apply (P : PowerNetworkOCP M J K nx nu) (k : Fin K)
    (m : Fin M) (w dw : Trajectory M J K nx nu)
    (hd : DifferentiableAt ℝ (P.hTuple m)
      (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m)) :
    fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k, m)))
        (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean dw) =
      -(dotProduct
          (P.statePartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m))
          (subsysState (dw.x k.castSucc) m) +
        dotProduct
          (P.inputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m))
          (subsysInput (dw.u k) m) +
        P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) *
          dw.y k m) := by
  let S := convSliceCLM (J := J) (nx := nx) (nu := nu) k m
  have heq : P.toRelaxedNLP.ineqCon (Sum.inl (k, m)) = fun z ↦ -(P.hTuple m (S z)) := rfl
  have hSw : S (Trajectory.equivEuclidean w) =
      (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m) :=
    convSliceCLM_apply_equiv k m w
  have hfd : HasFDerivAt (fun z ↦ -(P.hTuple m (S z)))
      (-((fderiv ℝ (P.hTuple m) (S (Trajectory.equivEuclidean w))).comp S))
      (Trajectory.equivEuclidean w) :=
    ((hSw.symm ▸ hd).hasFDerivAt.comp (Trajectory.equivEuclidean w) S.hasFDerivAt).neg
  rw [heq, hfd.fderiv, neg_apply, ContinuousLinearMap.comp_apply, hSw,
    convSliceCLM_apply_equiv k m dw, P.fderiv_hTuple_apply _ _ _ _ _ _ _ hd]

/-- Strict Fréchet differentiability of `P.toRelaxedNLP.ineqCon idx` whenever each converter
`P.hTuple m` is strictly Fréchet differentiable at the corresponding subsystem slice of `w`. -/
theorem hasStrictFDerivAt_toRelaxedNLP_ineqCon (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu)
    (hstrict : ∀ (k : Fin K) (m : Fin M), HasStrictFDerivAt (P.hTuple m)
      (fderiv ℝ (P.hTuple m) (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m))
      (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m))
    (idx : P.RelaxedIneqIdx) :
    HasStrictFDerivAt (P.toRelaxedNLP.ineqCon idx)
      (fderiv ℝ (P.toRelaxedNLP.ineqCon idx) (Trajectory.equivEuclidean w))
      (Trajectory.equivEuclidean w) := by
  let z := Trajectory.equivEuclidean w
  rcases idx with ⟨k, m⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, j⟩
  · let S := convSliceCLM (J := J) (nx := nx) (nu := nu) k m
    have heq : P.toRelaxedNLP.ineqCon (Sum.inl (k, m)) = fun y ↦ -(P.hTuple m (S y)) := rfl
    have hSw : S z = (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m) :=
      convSliceCLM_apply_equiv k m w
    have hs : HasStrictFDerivAt (fun y ↦ -(P.hTuple m (S y)))
        (-((fderiv ℝ (P.hTuple m) (S z)).comp S)) z :=
      ((hSw.symm ▸ hstrict k m).comp z S.hasStrictFDerivAt).neg
    rw [heq, hs.hasFDerivAt.fderiv]; exact hs
  · exact (strictFDeriv_and_apply_coord (Sum.inl (k, i)) 1 (-P.xLower k i)
      (fun y ↦ by simp; ring) z).1
  · exact (strictFDeriv_and_apply_coord (Sum.inl (k, i)) (-1) (P.xUpper k i)
      (fun y ↦ by simp; ring) z).1
  · exact (strictFDeriv_and_apply_coord (Sum.inr (Sum.inl (k, i))) 1 (-P.uLower k i)
      (fun y ↦ by simp; ring) z).1
  · exact (strictFDeriv_and_apply_coord (Sum.inr (Sum.inl (k, i))) (-1) (P.uUpper k i)
      (fun y ↦ by simp; ring) z).1
  · exact (strictFDeriv_and_apply_coord (Sum.inr (Sum.inr (Sum.inr (k, j.1)))) 1 0
      (fun y ↦ by simp) z).1

end NLPBridge
end PowerNetworkOCP

export PowerNetworkOCP (IsDynamicsFeasible IsBoxFeasible IsSlackFeasible IsOmegaFeasible
  IsNetworkFeasible IsNonconvexFeasible IsRelaxedFeasible ReqConvex ReqStrictDecOutput
  ReqNonnegCostAndGain ReqStrictPosCostAndGain ReqNoSelfLoop ReqFullRowRank
  RelaxedEqIdx RelaxedIneqIdx)

end Papers.arxiv_2405_00447
