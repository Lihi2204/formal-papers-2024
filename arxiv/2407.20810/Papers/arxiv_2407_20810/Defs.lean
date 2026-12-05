module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Rincón-Zapatero, "What does a
   dynamic oligopoly maximize? The continuous time Markov case", arXiv:2407.20810 (v1),
   https://arxiv.org/abs/2407.20810. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Differential Game Definitions, MPNE, HJB System, and Optimal Control Rationalization

This module formalizes the foundational definitions and basic theorems of continuous-time
$N$-player differential games, Markov Perfect Nash Equilibrium (MPNE), Hamilton--Jacobi--Bellman
(HJB) systems, and equivalence (rationalization) with a single-agent optimal control problem under
standard Lean axioms, from Juan Pablo Rincón-Zapatero, *What does a dynamic oligopoly maximize?
The continuous time Markov case* (arXiv:2407.20810v1, Sections 2 and 3).

## Main declarations

* `Papers.arxiv_2407_20810.updateStrategy`,
  `Papers.arxiv_2407_20810.updateFeedbackProfile`: unilateral player strategy deviation
  $(u^i \mid u^*_{-i})$ for point controls and feedback profiles.
* `Papers.arxiv_2407_20810.IsClosedLoopTrajectoryOn`: closed-loop state trajectory solving
  $\dot y(s) = F(s, y(s), u(s, y(s)))$ with $y(t) = x$ on $[t, T]$.
* `Papers.arxiv_2407_20810.DifferentialGame`,
  `Papers.arxiv_2407_20810.DifferentialGame.IsWellFormed`,
  `Papers.arxiv_2407_20810.DifferentialGame.IsSmoothData`: $N$-person $n$-state differential
  game tuple $((L^i)_{i=1}^N, (r_i)_{i=1}^N, F, (B^i)_{i=1}^N, X, (U^i)_{i=1}^N, T)$.
* `Papers.arxiv_2407_20810.IsAdmissibleFeedbackProfile`,
  `Papers.arxiv_2407_20810.IsStationaryMarkovControl`,
  `Papers.arxiv_2407_20810.stationaryFeedback`,
  `Papers.arxiv_2407_20810.isSmoothData_and_isAdmissibleFeedbackProfile_witness`: class
  $\mathcal{C}^1$ feedback admissibility with unique closed-loop trajectories, stationary Markov
  feedback controls, and a non-degenerate 2-player witness.
* `Papers.arxiv_2407_20810.playerPayoffAlong`, `Papers.arxiv_2407_20810.IsMPNE`,
  `Papers.arxiv_2407_20810.isMPNE_iff_forall_isNashEquilibriumOn`,
  `Papers.arxiv_2407_20810.IsPlayerValueFunction`: discounted payoff functional $J^i(t, x; u)$,
  Markov Perfect Nash Equilibrium, canonical subgame Nash equilibrium characterization via
  `GameTheory.IsNashEquilibriumOn`, and value functions.
* `Papers.arxiv_2407_20810.playerHamiltonian`,
  `Papers.arxiv_2407_20810.SatisfiesCurrentValueHJB`,
  `Papers.arxiv_2407_20810.SatisfiesDiscountedHJB`,
  `Papers.arxiv_2407_20810.hjb_discounted_display_counterexample`: current-value Hamiltonian,
  consistent current-value HJB system, discounted display HJB system, and a counterexample showing
  that the discounted display form fails for a true value function when $r_i > 0$.
* `Papers.arxiv_2407_20810.OptimalControlProblem`,
  `Papers.arxiv_2407_20810.controlPayoffAlong`,
  `Papers.arxiv_2407_20810.IsOptimalFeedbackControl`,
  `Papers.arxiv_2407_20810.Rationalizes`,
  `Papers.arxiv_2407_20810.rationalizes_one_player_self`: single-agent optimal control problem
  $\mathrm{OC} = (\ell, \rho, f, b)$, optimal feedback control, rationalization of an MPNE, and the
  $N = 1$ identity.

## Source correspondence

* Section 2, `\label{Sisb}`: `IsClosedLoopTrajectoryOn`.
* Section 2, `\label{Def}` (Definition 1): `IsAdmissibleFeedbackProfile`,
  `IsStationaryMarkovControl`, `stationaryFeedback`,
  `isSmoothData_and_isAdmissibleFeedbackProfile_witness`.
* Section 2, Definition 2, `\label{HJBgame}`: `playerPayoffAlong`, `IsMPNE`,
  `isMPNE_iff_forall_isNashEquilibriumOn`, `IsPlayerValueFunction`, `isValueFunction_of_isMPNE`,
  `playerHamiltonian`, `SatisfiesCurrentValueHJB`, `SatisfiesDiscountedHJB`,
  `hjb_discounted_display_counterexample`.
* Section 3, `\label{equi}` (Definition 3): `DifferentialGame`,
  `OptimalControlProblem`, `controlPayoffAlong`, `IsOptimalFeedbackControl`, `Rationalizes`,
  `isMPNE_one_iff_isOptimalFeedbackControl`, `rationalizes_one_player_self`.

## Formalization notes

* In Equation `\eqref{HJBgame}` (Section 2, line 197), the current-value HJB equation writes
  $-r_i V^i + V^i_t + \max_{u^i}\{e^{-r_i t} L^i + (F^\top) V^i_x\} = 0$, whereas the current-value
  Hamiltonian in Appendix A.1 (line 564) is $H^i(t, x, u, p) = L^i(t, x, u) + F^\top(t, x, u) p$
  without the $e^{-r_i t}$ factor on $L^i$. `hjb_discounted_display_counterexample` proves on a
  1-player differential game with $r_1 = 1$, $L^1 \equiv 1$, $F \equiv 0$, $B^1 \equiv 0$, $T = 1$
  that the true value function $V^1(t, x) = 1 - e^{-(1 - t)}$ satisfies `SatisfiesCurrentValueHJB`
  but violates `SatisfiesDiscountedHJB`.
-/

public section

namespace Papers.arxiv_2407_20810

open scoped Topology Matrix
open MeasureTheory Filter Set

/-! ### Section 2: Strategy Profile Updates and State Trajectories -/

/-- Unilateral deviation `(u^i | u_{-i})` replacing player $i$'s action in `u` with `ui`. -/
@[expose]
def updateStrategy {N : ℕ} {α : Type*} (u : Fin N → α) (i : Fin N) (ui : α) : Fin N → α :=
  Function.update u i ui

theorem updateStrategy_def {N : ℕ} {α : Type*} (u : Fin N → α) (i : Fin N) (ui : α) :
    updateStrategy u i ui = Function.update u i ui := by rfl

@[simp, grind =]
theorem updateStrategy_self {N : ℕ} {α : Type*} (u : Fin N → α) (i : Fin N) (ui : α) :
    updateStrategy u i ui i = ui := by classical exact Function.update_self i ui u

@[simp, grind =]
theorem updateStrategy_ne {N : ℕ} {α : Type*} (u : Fin N → α) (i j : Fin N) (ui : α)
    (h : j ≠ i) : updateStrategy u i ui j = u j := by
  classical exact Function.update_of_ne h ui u

@[simp, grind =]
theorem updateStrategy_eq_self {N : ℕ} {α : Type*} (u : Fin N → α) (i : Fin N) :
    updateStrategy u i (u i) = u := by classical exact Function.update_eq_self i u

@[simp, grind =]
theorem updateStrategy_idem {N : ℕ} {α : Type*} (u : Fin N → α) (i : Fin N) (ui ui' : α) :
    updateStrategy (updateStrategy u i ui) i ui' = updateStrategy u i ui' := by
  classical ext j; by_cases hj : j = i <;> simp [hj]

/-- Unilateral deviation `(ϕ^i | ϕ_{-i})` replacing player $i$'s feedback rule in `ϕ` with `ϕi`. -/
@[expose]
def updateFeedbackProfile {N : ℕ} {X α : Type*} (ϕ : Fin N → ℝ → X → α) (i : Fin N)
    (ϕi : ℝ → X → α) : Fin N → ℝ → X → α :=
  Function.update ϕ i ϕi

theorem updateFeedbackProfile_def {N : ℕ} {X α : Type*} (ϕ : Fin N → ℝ → X → α) (i : Fin N)
    (ϕi : ℝ → X → α) : updateFeedbackProfile ϕ i ϕi = Function.update ϕ i ϕi := by rfl

@[simp, grind =]
theorem updateFeedbackProfile_self {N : ℕ} {X α : Type*} (ϕ : Fin N → ℝ → X → α) (i : Fin N)
    (ϕi : ℝ → X → α) : updateFeedbackProfile ϕ i ϕi i = ϕi := by
  classical exact Function.update_self i ϕi ϕ

@[simp, grind =]
theorem updateFeedbackProfile_ne {N : ℕ} {X α : Type*} (ϕ : Fin N → ℝ → X → α) (i j : Fin N)
    (ϕi : ℝ → X → α) (h : j ≠ i) : updateFeedbackProfile ϕ i ϕi j = ϕ j := by
  classical exact Function.update_of_ne h ϕi ϕ

@[simp, grind =]
theorem updateFeedbackProfile_eq_self {N : ℕ} {X α : Type*} (ϕ : Fin N → ℝ → X → α) (i : Fin N) :
    updateFeedbackProfile ϕ i (ϕ i) = ϕ := by classical exact Function.update_eq_self i ϕ

@[simp, grind =]
theorem updateFeedbackProfile_apply {N : ℕ} {X α : Type*} (ϕ : Fin N → ℝ → X → α) (i : Fin N)
    (ϕi : ℝ → X → α) (j : Fin N) (s : ℝ) (y : X) :
    updateFeedbackProfile ϕ i ϕi j s y = updateStrategy (fun k ↦ ϕ k s y) i (ϕi s y) j := by
  classical by_cases hj : j = i <;> simp [hj]

theorem fun_updateFeedbackProfile_eval {N : ℕ} {X α : Type*} (ϕ : Fin N → ℝ → X → α) (i : Fin N)
    (ϕi : ℝ → X → α) (s : ℝ) (y : X) :
    (fun j ↦ updateFeedbackProfile ϕ i ϕi j s y) =
      updateStrategy (fun j ↦ ϕ j s y) i (ϕi s y) := by
  ext j; exact updateFeedbackProfile_apply ϕ i ϕi j s y

/-- A curve `y : ℝ → Fin n → ℝ` is a closed-loop state trajectory on `[t, T]` for dynamics `F`,
state region `X`, control regions `U`, feedback profile `ϕ`, and initial state `(t, x)` if
$y(t) = x$, $y(s) \in X$ and $\phi^i(s, y(s)) \in U^i$ on $[t, T]$, and $\dot y(s) = F(s, y(s),
\phi(s, y(s)))$ on $[t, T]$. -/
def IsClosedLoopTrajectoryOn {N n : ℕ}
    (F : ℝ → (Fin n → ℝ) → (Fin N → Fin n → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Fin N → Set (Fin n → ℝ))
    (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t T : ℝ) (x : Fin n → ℝ) (y : ℝ → Fin n → ℝ) : Prop :=
  y t = x ∧ (∀ s ∈ Set.Icc t T, y s ∈ X) ∧
    (∀ s ∈ Set.Icc t T, ∀ i : Fin N, ϕ i s (y s) ∈ U i) ∧
    ∀ s ∈ Set.Icc t T, ∀ k : Fin n,
      HasDerivWithinAt (fun τ ↦ y τ k) (F s (y s) (fun j ↦ ϕ j s (y s)) k) (Set.Icc t T) s

theorem isClosedLoopTrajectoryOn_def {N n : ℕ}
    (F : ℝ → (Fin n → ℝ) → (Fin N → Fin n → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Fin N → Set (Fin n → ℝ))
    (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t T : ℝ) (x : Fin n → ℝ) (y : ℝ → Fin n → ℝ) :
    IsClosedLoopTrajectoryOn F X U ϕ t T x y =
      (y t = x ∧ (∀ s ∈ Set.Icc t T, y s ∈ X) ∧
        (∀ s ∈ Set.Icc t T, ∀ i : Fin N, ϕ i s (y s) ∈ U i) ∧
        ∀ s ∈ Set.Icc t T, ∀ k : Fin n,
          HasDerivWithinAt (fun τ ↦ y τ k) (F s (y s) (fun j ↦ ϕ j s (y s)) k)
            (Set.Icc t T) s) := by rfl

@[simp, grind =]
theorem isClosedLoopTrajectoryOn_iff {N n : ℕ}
    (F : ℝ → (Fin n → ℝ) → (Fin N → Fin n → ℝ) → (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (U : Fin N → Set (Fin n → ℝ))
    (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t T : ℝ) (x : Fin n → ℝ) (y : ℝ → Fin n → ℝ) :
    IsClosedLoopTrajectoryOn F X U ϕ t T x y ↔
      y t = x ∧ (∀ s ∈ Set.Icc t T, y s ∈ X) ∧
        (∀ s ∈ Set.Icc t T, ∀ i : Fin N, ϕ i s (y s) ∈ U i) ∧
        ∀ s ∈ Set.Icc t T, ∀ k : Fin n,
          HasDerivWithinAt (fun τ ↦ y τ k) (F s (y s) (fun j ↦ ϕ j s (y s)) k)
            (Set.Icc t T) s := by rfl

/-! ### Differential Game Structure, Admissible Strategies, and MPNE -/

/-- An $N$-person continuous-time differential game on $[0, T]$ with $n$-dimensional state space
$X \subseteq \mathbb{R}^n$, player control constraint sets $U^i \subseteq \mathbb{R}^n$,
instantaneous utility functions $L^i$, discount rates $r_i$, state dynamics $F$, and terminal
bequest functions $B^i$. -/
@[ext]
structure DifferentialGame (N n : ℕ) where
  /-- Instantaneous utility function $L^i(t, x, u)$ of player $i$. -/
  L : Fin N → ℝ → (Fin n → ℝ) → (Fin N → Fin n → ℝ) → ℝ
  /-- Discount rate $r_i$ of player $i$. -/
  r : Fin N → ℝ
  /-- State dynamics vector field $F(t, x, u)$. -/
  F : ℝ → (Fin n → ℝ) → (Fin N → Fin n → ℝ) → (Fin n → ℝ)
  /-- Terminal bequest function $B^i(t, x)$ of player $i$. -/
  B : Fin N → ℝ → (Fin n → ℝ) → ℝ
  /-- State region $X \subseteq \mathbb{R}^n$. -/
  X : Set (Fin n → ℝ)
  /-- Control constraint regions $U^i \subseteq \mathbb{R}^n$ for each player $i$. -/
  U : Fin N → Set (Fin n → ℝ)
  /-- Finite time horizon $T$. -/
  T : ℝ

/-- Standing well-formedness conditions: $T \ge 0$ and $r_i \ge 0$ for all players $i$. -/
def DifferentialGame.IsWellFormed {N n : ℕ} (G : DifferentialGame N n) : Prop :=
  0 ≤ G.T ∧ ∀ i : Fin N, 0 ≤ G.r i

theorem DifferentialGame.isWellFormed_def {N n : ℕ} (G : DifferentialGame N n) :
    G.IsWellFormed = (0 ≤ G.T ∧ ∀ i : Fin N, 0 ≤ G.r i) := by rfl

@[simp, grind =]
theorem DifferentialGame.isWellFormed_iff {N n : ℕ} (G : DifferentialGame N n) :
    G.IsWellFormed ↔ 0 ≤ G.T ∧ ∀ i : Fin N, 0 ≤ G.r i := by rfl

/-- Smoothness assumption that the game data $F$, $L^i$, and $B^i$ are of class $\mathcal{C}^2$
on $[0, T] \times X \times U^1 \times \cdots \times U^N$ and $[0, T] \times X$, respectively. -/
def DifferentialGame.IsSmoothData {N n : ℕ} (G : DifferentialGame N n) : Prop :=
  ContDiffOn ℝ 2
      (fun p : ℝ × (Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ G.F p.1 p.2.1 p.2.2)
      (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U) ∧
    (∀ i : Fin N, ContDiffOn ℝ 2
      (fun p : ℝ × (Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ G.L i p.1 p.2.1 p.2.2)
      (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U)) ∧
    ∀ i : Fin N, ContDiffOn ℝ 2 (Function.uncurry (G.B i)) (Set.Icc 0 G.T ×ˢ G.X)

theorem DifferentialGame.isSmoothData_def {N n : ℕ} (G : DifferentialGame N n) :
    G.IsSmoothData =
      (ContDiffOn ℝ 2
          (fun p : ℝ × (Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ G.F p.1 p.2.1 p.2.2)
          (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U) ∧
        (∀ i : Fin N, ContDiffOn ℝ 2
          (fun p : ℝ × (Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ G.L i p.1 p.2.1 p.2.2)
          (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U)) ∧
        ∀ i : Fin N, ContDiffOn ℝ 2 (Function.uncurry (G.B i)) (Set.Icc 0 G.T ×ˢ G.X)) := by
  rfl

@[simp, grind =]
theorem DifferentialGame.isSmoothData_iff {N n : ℕ} (G : DifferentialGame N n) :
    G.IsSmoothData ↔
      ContDiffOn ℝ 2
          (fun p : ℝ × (Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ G.F p.1 p.2.1 p.2.2)
          (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U) ∧
        (∀ i : Fin N, ContDiffOn ℝ 2
          (fun p : ℝ × (Fin n → ℝ) × (Fin N → Fin n → ℝ) ↦ G.L i p.1 p.2.1 p.2.2)
          (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U)) ∧
        ∀ i : Fin N, ContDiffOn ℝ 2 (Function.uncurry (G.B i)) (Set.Icc 0 G.T ×ˢ G.X) := by
  rfl

/-- A Markov feedback strategy profile $\phi = (\phi^1, \ldots, \phi^N)$ is admissible for `G` if
each $\phi^i : [0, T] \times X \to U^i$ is of class $\mathcal{C}^1$ and takes values in $U^i$, and
every subgame root $(t, x) \in [0, T] \times X$ admits a unique closed-loop trajectory on
$[t, T]$. -/
def IsAdmissibleFeedbackProfile {N n : ℕ} (G : DifferentialGame N n)
    (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ i : Fin N,
    ContDiffOn ℝ 1 (Function.uncurry (ϕ i)) (Set.Icc 0 G.T ×ˢ G.X) ∧
      ∀ s ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ϕ i s x ∈ G.U i) ∧
    ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
      (∃ y : ℝ → Fin n → ℝ, IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y) ∧
        ∀ y₁ y₂ : ℝ → Fin n → ℝ,
          IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y₁ →
          IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y₂ →
          Set.EqOn y₁ y₂ (Set.Icc t G.T)

theorem isAdmissibleFeedbackProfile_def {N n : ℕ} (G : DifferentialGame N n)
    (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsAdmissibleFeedbackProfile G ϕ =
      ((∀ i : Fin N,
        ContDiffOn ℝ 1 (Function.uncurry (ϕ i)) (Set.Icc 0 G.T ×ˢ G.X) ∧
          ∀ s ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ϕ i s x ∈ G.U i) ∧
        ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
          (∃ y : ℝ → Fin n → ℝ, IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y) ∧
            ∀ y₁ y₂ : ℝ → Fin n → ℝ,
              IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y₁ →
              IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y₂ →
              Set.EqOn y₁ y₂ (Set.Icc t G.T)) := by rfl

@[simp, grind =]
theorem isAdmissibleFeedbackProfile_iff {N n : ℕ} (G : DifferentialGame N n)
    (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsAdmissibleFeedbackProfile G ϕ ↔
      (∀ i : Fin N,
        ContDiffOn ℝ 1 (Function.uncurry (ϕ i)) (Set.Icc 0 G.T ×ˢ G.X) ∧
          ∀ s ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ϕ i s x ∈ G.U i) ∧
        ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
          (∃ y : ℝ → Fin n → ℝ, IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y) ∧
            ∀ y₁ y₂ : ℝ → Fin n → ℝ,
              IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y₁ →
              IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y₂ →
              Set.EqOn y₁ y₂ (Set.Icc t G.T) := by rfl

private theorem eq_zero_on_Icc_of_hasDerivWithinAt_zero {t T : ℝ} {g : ℝ → ℝ}
    (hg_t : g t = 0)
    (hg_d : ∀ s ∈ Set.Icc t T, HasDerivWithinAt g 0 (Set.Icc t T) s) :
    ∀ s ∈ Set.Icc t T, g s = 0 := by
  intro s hs
  rcases eq_or_lt_of_le (le_trans hs.1 hs.2) with h_eq | h_lt
  · have hst : s = t := le_antisymm (hs.2.trans_eq h_eq.symm) hs.1
    rw [hst, hg_t]
  · have hdiff : DifferentiableOn ℝ g (Set.Icc t T) :=
      fun τ hτ ↦ (hg_d τ hτ).differentiableWithinAt
    have hderiv : ∀ τ ∈ Set.Ico t T, derivWithin g (Set.Icc t T) τ = 0 := by
      intro τ hτ
      have hτ_mem : τ ∈ Set.Icc t T := Set.Ico_subset_Icc_self hτ
      exact (hg_d τ hτ_mem).derivWithin ((uniqueDiffOn_Icc h_lt) τ hτ_mem)
    rw [constant_of_derivWithin_zero hdiff hderiv s hs, hg_t]

/-- Non-degenerate witness inhabiting `DifferentialGame.IsWellFormed`,
`DifferentialGame.IsSmoothData`, and `IsAdmissibleFeedbackProfile` on a 2-player 1-state
differential game with positive state and control domains $X = U^i = (0, \infty)$,
logarithmic utility and bequest functions, resource extraction dynamics
$F(t, x, u) = -(u^0 + u^1)$, and non-constant $\mathcal{C}^1$ feedback profile
$\phi^i(t, x) = (i + 1)(1 + t)x$. -/
theorem isSmoothData_and_isAdmissibleFeedbackProfile_witness :
    let G : DifferentialGame 2 1 :=
      { L := fun i t x u ↦ Real.log (u i 0) + Real.log (x 0) + t,
        r := fun i ↦ (i : ℝ) + 1,
        F := fun _ _ u _ ↦ -(u 0 0 + u 1 0),
        B := fun i t x ↦ ((i : ℝ) + 1) * Real.log (x 0) - t,
        X := {x : Fin 1 → ℝ | 0 < x 0},
        U := fun _ ↦ {u : Fin 1 → ℝ | 0 < u 0},
        T := 1 }
    let ϕ : Fin 2 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun i t x _ ↦ ((i : ℝ) + 1) * (1 + t) * x 0
    G.IsWellFormed ∧ G.IsSmoothData ∧ IsAdmissibleFeedbackProfile G ϕ := by
  intro G ϕ
  have hF_cd : ContDiff ℝ 2
      (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ G.F p.1 p.2.1 p.2.2) := by
    refine contDiff_pi.mpr fun _ ↦ ?_
    have h0 : ContDiff ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ p.2.2 0 0) :=
      (contDiff_apply ℝ _ 0).comp
        ((contDiff_apply ℝ _ 0).comp (contDiff_snd.comp contDiff_snd))
    have h1 : ContDiff ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ p.2.2 1 0) :=
      (contDiff_apply ℝ _ 0).comp
        ((contDiff_apply ℝ _ 1).comp (contDiff_snd.comp contDiff_snd))
    exact (h0.add h1).neg
  have hL_cd : ∀ i : Fin 2, ContDiffOn ℝ 2
      (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ G.L i p.1 p.2.1 p.2.2)
      (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U) := by
    intro i
    have hu_cd : ContDiff ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ p.2.2 i 0) :=
      (contDiff_apply ℝ _ 0).comp
        ((contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_snd))
    have hx_cd : ContDiff ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ p.2.1 0) :=
      (contDiff_apply ℝ _ 0).comp (contDiff_fst.comp contDiff_snd)
    have hlog_u : ContDiffOn ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ Real.log (p.2.2 i 0))
        (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U) :=
      Real.contDiffOn_log.comp hu_cd.contDiffOn
        fun p hp ↦ ne_of_gt (hp.2.2 i (Set.mem_univ i))
    have hlog_x : ContDiffOn ℝ 2
        (fun p : ℝ × (Fin 1 → ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ Real.log (p.2.1 0))
        (Set.Icc 0 G.T ×ˢ G.X ×ˢ Set.pi Set.univ G.U) :=
      Real.contDiffOn_log.comp hx_cd.contDiffOn fun p hp ↦ ne_of_gt hp.2.1
    exact (hlog_u.add hlog_x).add contDiff_fst.contDiffOn
  have hB_cd : ∀ i : Fin 2,
      ContDiffOn ℝ 2 (Function.uncurry (G.B i)) (Set.Icc 0 G.T ×ˢ G.X) := by
    intro i
    have hx_cd : ContDiff ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0) :=
      (contDiff_apply ℝ _ 0).comp contDiff_snd
    have hlog_x : ContDiffOn ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ Real.log (p.2 0))
        (Set.Icc 0 G.T ×ˢ G.X) :=
      Real.contDiffOn_log.comp hx_cd.contDiffOn fun p hp ↦ ne_of_gt hp.2
    exact (contDiffOn_const.mul hlog_x).sub contDiff_fst.contDiffOn
  have hWF : G.IsWellFormed :=
    (DifferentialGame.isWellFormed_iff G).mpr ⟨by norm_num [G], fun i ↦ by positivity⟩
  have hSmooth : G.IsSmoothData :=
    (DifferentialGame.isSmoothData_iff G).mpr ⟨hF_cd.contDiffOn, hL_cd, hB_cd⟩
  refine ⟨hWF, hSmooth, (isAdmissibleFeedbackProfile_iff G ϕ).mpr ⟨?_, ?_⟩⟩
  · intro i
    refine ⟨?_, fun s hs x hx ↦ ?_⟩
    · refine ContDiff.contDiffOn (n := 1) (contDiff_pi.mpr fun _ ↦ ?_)
      have h1t_aux : ContDiff ℝ 1 (fun p : ℝ × (Fin 1 → ℝ) ↦ 1 + p.1) :=
        contDiff_const.add contDiff_fst
      have h1t : ContDiff ℝ 1 (fun p : ℝ × (Fin 1 → ℝ) ↦ ((i : ℝ) + 1) * (1 + p.1)) :=
        contDiff_const.mul h1t_aux
      have hx_cd : ContDiff ℝ 1 (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0) :=
        (contDiff_apply ℝ _ 0).comp contDiff_snd
      exact h1t.mul hx_cd
    · have hs0 : 0 < 1 + s := by linarith [hs.1]
      have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hx0 : 0 < x 0 := hx
      dsimp [ϕ, G]
      positivity
  · intro t ht x hx
    let expDiff : ℝ → ℝ :=
      fun τ ↦ Real.exp ((3 / 2 : ℝ) * ((t + 1) * (t + 1) - (τ + 1) * (τ + 1)))
    let y₀ : ℝ → Fin 1 → ℝ := fun s _ ↦ x 0 * expDiff s
    have hexp_deriv : ∀ s : ℝ,
        HasDerivAt
          (fun τ ↦ Real.exp ((3 / 2 : ℝ) * ((t + 1) * (t + 1) - (τ + 1) * (τ + 1))))
          (-3 * (1 + s) *
            Real.exp ((3 / 2 : ℝ) * ((t + 1) * (t + 1) - (s + 1) * (s + 1)))) s := by
      intro s
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ + 1) 1 s := (hasDerivAt_id s).add_const 1
      have hsq : HasDerivAt (fun τ : ℝ ↦ (τ + 1) * (τ + 1)) (2 * (s + 1)) s := by
        convert hlin.fun_mul hlin using 1; ring
      have hexp_arg : HasDerivAt
          (fun τ : ℝ ↦ (3 / 2 : ℝ) * ((t + 1) * (t + 1) - (τ + 1) * (τ + 1)))
          (-3 * (1 + s)) s := by
        convert (hsq.const_sub ((t + 1) * (t + 1))).const_mul (3 / 2 : ℝ) using 1; ring
      convert hexp_arg.exp using 1; ring
    have h_exist : IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y₀ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext k; fin_cases k; dsimp [y₀, expDiff]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      · intro s _
        have hx0 : 0 < x 0 := hx
        dsimp [y₀, G]
        exact mul_pos hx0 (Real.exp_pos _)
      · intro s hs i
        have hs0 : 0 < 1 + s := by linarith [ht.1, hs.1]
        have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hy_pos : 0 < y₀ s 0 := mul_pos hx (Real.exp_pos _)
        dsimp [ϕ, G]
        positivity
      · intro s _ k
        fin_cases k
        have hsum : ϕ 0 s (y₀ s) 0 + ϕ 1 s (y₀ s) 0 = 3 * (1 + s) * y₀ s 0 := by
          dsimp [ϕ]; norm_num; ring
        have hd : HasDerivAt (fun τ ↦ y₀ τ 0) (-3 * (1 + s) * y₀ s 0) s := by
          convert (hexp_deriv s).const_mul (x 0) using 1
          dsimp [y₀, expDiff]; ring
        have hF_eq : G.F s (y₀ s) (fun j ↦ ϕ j s (y₀ s)) 0 = -3 * (1 + s) * y₀ s 0 := by
          dsimp [G]; rw [hsum]; ring
        rw [hF_eq]
        exact hd.hasDerivWithinAt
    refine ⟨⟨y₀, h_exist⟩, ?_⟩
    intro y₁ y₂ hy₁ hy₂
    have h_eq_y₀ : ∀ y : ℝ → Fin 1 → ℝ,
        IsClosedLoopTrajectoryOn G.F G.X G.U ϕ t G.T x y → Set.EqOn y y₀ (Set.Icc t G.T) := by
      intro y hy s hs
      have hy_t := ((isClosedLoopTrajectoryOn_iff ..).mp hy).1
      have hy_d := ((isClosedLoopTrajectoryOn_iff ..).mp hy).2.2.2
      let intFac : ℝ → ℝ := fun τ ↦ Real.exp ((3 / 2 : ℝ) * ((τ + 1) * (τ + 1)))
      let g : ℝ → ℝ := fun τ ↦ y τ 0 * intFac τ - x 0 * intFac t
      have hg_t : g t = 0 := by dsimp [g]; rw [hy_t]; ring
      have hg_d : ∀ τ ∈ Set.Icc t G.T, HasDerivWithinAt g 0 (Set.Icc t G.T) τ := by
        intro τ hτ
        have hτ_y : HasDerivWithinAt (fun u ↦ y u 0) (-3 * (1 + τ) * y τ 0)
            (Set.Icc t G.T) τ := by
          have hraw := hy_d τ hτ 0
          have hsum : ϕ 0 τ (y τ) 0 + ϕ 1 τ (y τ) 0 = 3 * (1 + τ) * y τ 0 := by
            dsimp [ϕ]; norm_num; ring
          have hF_eq : G.F τ (y τ) (fun j ↦ ϕ j τ (y τ)) 0 = -3 * (1 + τ) * y τ 0 := by
            dsimp [G]; rw [hsum]; ring
          rwa [hF_eq] at hraw
        have hlin : HasDerivAt (fun u : ℝ ↦ u + 1) 1 τ := (hasDerivAt_id τ).add_const 1
        have hsq : HasDerivAt (fun u : ℝ ↦ (u + 1) * (u + 1)) (2 * (τ + 1)) τ := by
          convert hlin.fun_mul hlin using 1; ring
        have h_ifac : HasDerivAt intFac (3 * (1 + τ) * intFac τ) τ := by
          have harg : HasDerivAt (fun u : ℝ ↦ (3 / 2 : ℝ) * ((u + 1) * (u + 1)))
              (3 * (1 + τ)) τ := by
            convert hsq.const_mul (3 / 2 : ℝ) using 1; ring
          convert harg.exp using 1; ring
        have hmul : HasDerivWithinAt (fun u ↦ y u 0 * intFac u) 0 (Set.Icc t G.T) τ := by
          convert hτ_y.fun_mul h_ifac.hasDerivWithinAt using 1; ring
        exact hmul.sub_const (x 0 * intFac t)
      have hgs := eq_zero_on_Icc_of_hasDerivWithinAt_zero hg_t hg_d s hs
      have hmul_eq : y s 0 * intFac s = x 0 * intFac t := sub_eq_zero.mp hgs
      have hy_eq_0 : y s 0 = y₀ s 0 := by
        dsimp [y₀, expDiff]
        have hpos : intFac s ≠ 0 := Real.exp_ne_zero _
        refine mul_right_cancel₀ hpos ?_
        rw [hmul_eq, mul_assoc, ← Real.exp_add]
        dsimp [intFac]
        congr 2; ring
      ext k; fin_cases k; exact hy_eq_0
    intro s hs
    rw [h_eq_y₀ y₁ hy₁ hs, h_eq_y₀ y₂ hy₂ hs]


/-- A feedback control $\phi^i$ is a stationary Markov control if it is time-independent. -/
def IsStationaryMarkovControl {n : ℕ} (ϕi : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ t₁ t₂ : ℝ, ∀ x : Fin n → ℝ, ϕi t₁ x = ϕi t₂ x

theorem isStationaryMarkovControl_def {n : ℕ} (ϕi : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsStationaryMarkovControl ϕi = (∀ t₁ t₂ : ℝ, ∀ x : Fin n → ℝ, ϕi t₁ x = ϕi t₂ x) := by rfl

@[simp, grind =]
theorem isStationaryMarkovControl_iff {n : ℕ} (ϕi : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsStationaryMarkovControl ϕi ↔ ∀ t₁ t₂ : ℝ, ∀ x : Fin n → ℝ, ϕi t₁ x = ϕi t₂ x := by rfl

/-- Embedding of a pure state-feedback rule $\psi : \mathbb{R}^n \to \mathbb{R}^n$ as a stationary
Markov control $(t, x) \mapsto \psi(x)$. -/
def stationaryFeedback {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) :
    ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun _ x ↦ ψ x

@[simp, grind =]
theorem stationaryFeedback_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin n → ℝ) : stationaryFeedback ψ t x = ψ x := by rfl

theorem isStationaryMarkovControl_stationaryFeedback {n : ℕ}
    (ψ : (Fin n → ℝ) → (Fin n → ℝ)) : IsStationaryMarkovControl (stationaryFeedback ψ) := by
  intro _ _ _; rfl

/-- Discounted payoff functional
$J^i(t, x; u) = \int_t^T e^{-r_i(s-t)} L^i(s, y(s), u(s, y(s)))\,ds + e^{-r_i(T-t)} B^i(T, y(T))$
of player $i$ starting at time $t$ along trajectory $y$ under feedback profile $\phi$. -/
noncomputable def playerPayoffAlong {N n : ℕ} (G : DifferentialGame N n) (i : Fin N) (t : ℝ)
    (y : ℝ → Fin n → ℝ) (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  (∫ s in t..G.T, Real.exp (-G.r i * (s - t)) * G.L i s (y s) (fun j ↦ ϕ j s (y s))) +
    Real.exp (-G.r i * (G.T - t)) * G.B i G.T (y G.T)

theorem playerPayoffAlong_def {N n : ℕ} (G : DifferentialGame N n) (i : Fin N) (t : ℝ)
    (y : ℝ → Fin n → ℝ) (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    playerPayoffAlong G i t y ϕ =
      (∫ s in t..G.T, Real.exp (-G.r i * (s - t)) * G.L i s (y s) (fun j ↦ ϕ j s (y s))) +
        Real.exp (-G.r i * (G.T - t)) * G.B i G.T (y G.T) := by rfl

@[simp, grind =]
theorem playerPayoffAlong_at_terminal {N n : ℕ} (G : DifferentialGame N n) (i : Fin N)
    (y : ℝ → Fin n → ℝ) (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    playerPayoffAlong G i G.T y ϕ = G.B i G.T (y G.T) := by
  simp [playerPayoffAlong]

/-- The player payoff functional depends only on the restriction of $y$ to $[t, T]$. -/
theorem playerPayoffAlong_congr_trajectory {N n : ℕ} (G : DifferentialGame N n) (i : Fin N)
    {t : ℝ} (ht : t ≤ G.T) {y₁ y₂ : ℝ → Fin n → ℝ}
    (hy : Set.EqOn y₁ y₂ (Set.Icc t G.T))
    (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    playerPayoffAlong G i t y₁ ϕ = playerPayoffAlong G i t y₂ ϕ := by
  unfold playerPayoffAlong
  have hT : y₁ G.T = y₂ G.T := hy ⟨ht, le_rfl⟩
  have hint :
      (∫ s in t..G.T, Real.exp (-G.r i * (s - t)) * G.L i s (y₁ s) (fun j ↦ ϕ j s (y₁ s))) =
        ∫ s in t..G.T, Real.exp (-G.r i * (s - t)) * G.L i s (y₂ s) (fun j ↦ ϕ j s (y₂ s)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    simp only [hy hs]
  rw [hint, hT]

/-- A strategy profile $u^* \in \mathcal{U}^1 \times \cdots \times \mathcal{U}^N$ is a Markov
Perfect Nash Equilibrium (MPNE) of `G` if for every subgame root $(t, x) \in [0, T] \times X$,
every player $i$, and every admissible unilateral deviation $u^i \in \mathcal{U}^i$,
$J^i(t, x; (u^i \mid u^*_{-i})) \le J^i(t, x; u^*)$. -/
def IsMPNE {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    Prop :=
  (∀ i : Fin N, uStar i ∈ U_adm i) ∧
    ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N, ∀ ui ∈ U_adm i,
      playerPayoffAlong G i t (traj (updateFeedbackProfile uStar i ui) t x)
        (updateFeedbackProfile uStar i ui) ≤
        playerPayoffAlong G i t (traj uStar t x) uStar

theorem isMPNE_def {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsMPNE G U_adm uStar traj =
      ((∀ i : Fin N, uStar i ∈ U_adm i) ∧
        ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N, ∀ ui ∈ U_adm i,
          playerPayoffAlong G i t (traj (updateFeedbackProfile uStar i ui) t x)
            (updateFeedbackProfile uStar i ui) ≤
            playerPayoffAlong G i t (traj uStar t x) uStar) := by rfl

@[simp, grind =]
theorem isMPNE_iff {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsMPNE G U_adm uStar traj ↔
      (∀ i : Fin N, uStar i ∈ U_adm i) ∧
        ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N, ∀ ui ∈ U_adm i,
          playerPayoffAlong G i t (traj (updateFeedbackProfile uStar i ui) t x)
            (updateFeedbackProfile uStar i ui) ≤
            playerPayoffAlong G i t (traj uStar t x) uStar := by rfl

theorem isMPNE_self_eq {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (i : Fin N) (t : ℝ) (x : Fin n → ℝ) :
    playerPayoffAlong G i t (traj (updateFeedbackProfile uStar i (uStar i)) t x)
      (updateFeedbackProfile uStar i (uStar i)) =
      playerPayoffAlong G i t (traj uStar t x) uStar := by
  rw [updateFeedbackProfile_eq_self]

/-- A feedback profile $u^*$ is an MPNE of `G` if and only if it belongs to the admissible product
set and forms a Nash equilibrium (`GameTheory.IsNashEquilibriumOn`) in every subgame rooted at
$(t, x) \in [0, T] \times X$. -/
theorem isMPNE_iff_forall_isNashEquilibriumOn {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsMPNE G U_adm uStar traj ↔
      (∀ i : Fin N, uStar i ∈ U_adm i) ∧
        ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
          GameTheory.IsNashEquilibriumOn U_adm
            (fun i ϕ ↦ playerPayoffAlong G i t (traj ϕ t x) ϕ) uStar := by
  simp only [isMPNE_iff, GameTheory.isNashEquilibriumOn_iff, updateFeedbackProfile_def]
  constructor
  · rintro ⟨hadm, hopt⟩
    exact ⟨hadm, fun t ht x hx ↦ ⟨hadm, fun i ui hui ↦ hopt t ht x hx i ui hui⟩⟩
  · rintro ⟨hadm, hne⟩
    exact ⟨hadm, fun t ht x hx i ui hui ↦ (hne t ht x hx).2 i ui hui⟩

/-- `Vi` is the value function of player $i$ under `uStar` if on $[0, T] \times X$ it equals
$J^i(t, x; u^*)$ and dominates $J^i(t, x; (u^i \mid u^*_{-i}))$ for all $u^i \in \mathcal{U}^i$. -/
def IsPlayerValueFunction {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (i : Fin N) (Vi : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
    Vi t x = playerPayoffAlong G i t (traj uStar t x) uStar ∧
      ∀ ui ∈ U_adm i,
        playerPayoffAlong G i t (traj (updateFeedbackProfile uStar i ui) t x)
          (updateFeedbackProfile uStar i ui) ≤ Vi t x

theorem isPlayerValueFunction_def {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (i : Fin N) (Vi : ℝ → (Fin n → ℝ) → ℝ) :
    IsPlayerValueFunction G U_adm uStar traj i Vi =
      (∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        Vi t x = playerPayoffAlong G i t (traj uStar t x) uStar ∧
          ∀ ui ∈ U_adm i,
            playerPayoffAlong G i t (traj (updateFeedbackProfile uStar i ui) t x)
              (updateFeedbackProfile uStar i ui) ≤ Vi t x) := by rfl

@[simp, grind =]
theorem isPlayerValueFunction_iff {N n : ℕ} (G : DifferentialGame N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (i : Fin N) (Vi : ℝ → (Fin n → ℝ) → ℝ) :
    IsPlayerValueFunction G U_adm uStar traj i Vi ↔
      ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X,
        Vi t x = playerPayoffAlong G i t (traj uStar t x) uStar ∧
          ∀ ui ∈ U_adm i,
            playerPayoffAlong G i t (traj (updateFeedbackProfile uStar i ui) t x)
              (updateFeedbackProfile uStar i ui) ≤ Vi t x := by rfl

/-- At a Markov Perfect Nash Equilibrium $u^*$, $(t, x) \mapsto J^i(t, x; u^*)$ is the value
function of each player $i$. -/
theorem isValueFunction_of_isMPNE {N n : ℕ} {G : DifferentialGame N n}
    {U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ))}
    {uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    (hMPNE : IsMPNE G U_adm uStar traj) (i : Fin N) :
    IsPlayerValueFunction G U_adm uStar traj i
      (fun t x ↦ playerPayoffAlong G i t (traj uStar t x) uStar) := by
  intro t ht x hx
  exact ⟨rfl, fun ui hui ↦ (isMPNE_iff G U_adm uStar traj).mp hMPNE |>.2 t ht x hx i ui hui⟩

/-- Current-value Hamiltonian $H^i(t, x, u, p) = L^i(t, x, u) + F(t, x, u) \cdot p$ of
player $i$. -/
def playerHamiltonian {N n : ℕ} (G : DifferentialGame N n) (i : Fin N) (t : ℝ)
    (x : Fin n → ℝ) (u : Fin N → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  G.L i t x u + G.F t x u ⬝ᵥ p

theorem playerHamiltonian_def {N n : ℕ} (G : DifferentialGame N n) (i : Fin N) (t : ℝ)
    (x : Fin n → ℝ) (u : Fin N → Fin n → ℝ) (p : Fin n → ℝ) :
    playerHamiltonian G i t x u p = G.L i t x u + G.F t x u ⬝ᵥ p := by rfl

@[simp, grind =]
theorem playerHamiltonian_apply {N n : ℕ} (G : DifferentialGame N n) (i : Fin N) (t : ℝ)
    (x : Fin n → ℝ) (u : Fin N → Fin n → ℝ) (p : Fin n → ℝ) :
    playerHamiltonian G i t x u p = G.L i t x u + G.F t x u ⬝ᵥ p := by rfl

/-- Current-value Hamilton--Jacobi--Bellman (HJB) system for value functions $V^i$ and profile
$u^*$: $-r_i V^i + V^i_t + H^i(t, x, u^*(t, x), V^i_x) = 0$ and $u^{*i}(t, x)$ maximizes
$H^i(t, x, (\cdot \mid u^*_{-i}(t, x)), V^i_x)$ over $U^i$. -/
def SatisfiesCurrentValueHJB {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ)
    (V_x : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N,
    -G.r i * V i t x + V_t i t x +
        playerHamiltonian G i t x (fun j ↦ uStar j t x) (V_x i t x) = 0 ∧
      ∀ ui ∈ G.U i,
        playerHamiltonian G i t x (updateStrategy (fun j ↦ uStar j t x) i ui) (V_x i t x) ≤
          playerHamiltonian G i t x (fun j ↦ uStar j t x) (V_x i t x)

theorem satisfiesCurrentValueHJB_def {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ)
    (V_x : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    SatisfiesCurrentValueHJB G uStar V V_t V_x =
      (∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N,
        -G.r i * V i t x + V_t i t x +
            playerHamiltonian G i t x (fun j ↦ uStar j t x) (V_x i t x) = 0 ∧
          ∀ ui ∈ G.U i,
            playerHamiltonian G i t x (updateStrategy (fun j ↦ uStar j t x) i ui) (V_x i t x) ≤
              playerHamiltonian G i t x (fun j ↦ uStar j t x) (V_x i t x)) := by rfl

@[simp, grind =]
theorem satisfiesCurrentValueHJB_iff {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ)
    (V_x : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    SatisfiesCurrentValueHJB G uStar V V_t V_x ↔
      ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N,
        -G.r i * V i t x + V_t i t x +
            playerHamiltonian G i t x (fun j ↦ uStar j t x) (V_x i t x) = 0 ∧
          ∀ ui ∈ G.U i,
            playerHamiltonian G i t x (updateStrategy (fun j ↦ uStar j t x) i ui) (V_x i t x) ≤
              playerHamiltonian G i t x (fun j ↦ uStar j t x) (V_x i t x) := by rfl

/-- Discounted display form of the HJB system with $e^{-r_i t} L^i + F^\top V^i_x$. -/
noncomputable def SatisfiesDiscountedHJB {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ)
    (V_x : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N,
    -G.r i * V i t x + V_t i t x +
        (Real.exp (-G.r i * t) * G.L i t x (fun j ↦ uStar j t x) +
          G.F t x (fun j ↦ uStar j t x) ⬝ᵥ V_x i t x) = 0 ∧
      ∀ ui ∈ G.U i,
        Real.exp (-G.r i * t) *
            G.L i t x (updateStrategy (fun j ↦ uStar j t x) i ui) +
          G.F t x (updateStrategy (fun j ↦ uStar j t x) i ui) ⬝ᵥ V_x i t x ≤
        Real.exp (-G.r i * t) * G.L i t x (fun j ↦ uStar j t x) +
          G.F t x (fun j ↦ uStar j t x) ⬝ᵥ V_x i t x

theorem satisfiesDiscountedHJB_def {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ)
    (V_x : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    SatisfiesDiscountedHJB G uStar V V_t V_x =
      (∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N,
        -G.r i * V i t x + V_t i t x +
            (Real.exp (-G.r i * t) * G.L i t x (fun j ↦ uStar j t x) +
              G.F t x (fun j ↦ uStar j t x) ⬝ᵥ V_x i t x) = 0 ∧
          ∀ ui ∈ G.U i,
            Real.exp (-G.r i * t) *
                G.L i t x (updateStrategy (fun j ↦ uStar j t x) i ui) +
              G.F t x (updateStrategy (fun j ↦ uStar j t x) i ui) ⬝ᵥ V_x i t x ≤
            Real.exp (-G.r i * t) * G.L i t x (fun j ↦ uStar j t x) +
              G.F t x (fun j ↦ uStar j t x) ⬝ᵥ V_x i t x) := by rfl

@[simp, grind =]
theorem satisfiesDiscountedHJB_iff {N n : ℕ} (G : DifferentialGame N n)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ)
    (V_x : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    SatisfiesDiscountedHJB G uStar V V_t V_x ↔
      ∀ t ∈ Set.Icc 0 G.T, ∀ x ∈ G.X, ∀ i : Fin N,
        -G.r i * V i t x + V_t i t x +
            (Real.exp (-G.r i * t) * G.L i t x (fun j ↦ uStar j t x) +
              G.F t x (fun j ↦ uStar j t x) ⬝ᵥ V_x i t x) = 0 ∧
          ∀ ui ∈ G.U i,
            Real.exp (-G.r i * t) *
                G.L i t x (updateStrategy (fun j ↦ uStar j t x) i ui) +
              G.F t x (updateStrategy (fun j ↦ uStar j t x) i ui) ⬝ᵥ V_x i t x ≤
            Real.exp (-G.r i * t) * G.L i t x (fun j ↦ uStar j t x) +
              G.F t x (fun j ↦ uStar j t x) ⬝ᵥ V_x i t x := by rfl

/-- When $r_i = 0$ for all $i$, the current-value and discounted HJB forms coincide. -/
theorem satisfiesDiscountedHJB_iff_currentValueHJB_of_zero_discount {N n : ℕ}
    (G : DifferentialGame N n) (hr : ∀ i : Fin N, G.r i = 0)
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (V V_t : Fin N → ℝ → (Fin n → ℝ) → ℝ)
    (V_x : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    SatisfiesDiscountedHJB G uStar V V_t V_x ↔ SatisfiesCurrentValueHJB G uStar V V_t V_x := by
  simp [SatisfiesDiscountedHJB, SatisfiesCurrentValueHJB, playerHamiltonian, hr]

/-- Counterexample showing that the discounted display HJB equation
$-r_i V^i + V^i_t + e^{-r_i t} L^i + F^\top V^i_x = 0$ fails for the true value function of a
well-formed 1-player differential game with $r_0 = 1$, $L^0 \equiv 1$, $F \equiv 0$,
$B^0 \equiv 0$, $T = 1$, whereas the consistent current-value HJB equation holds. -/
theorem hjb_discounted_display_counterexample :
    let G : DifferentialGame 1 1 :=
      { L := fun _ _ _ _ ↦ 1, r := fun _ ↦ 1, F := fun _ _ _ ↦ 0,
        B := fun _ _ _ ↦ 0, X := Set.univ, U := fun _ ↦ Set.univ, T := 1 }
    let uStar : Fin 1 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let V : Fin 1 → ℝ → (Fin 1 → ℝ) → ℝ := fun _ t _ ↦ 1 - Real.exp (-(1 - t))
    let V_t : Fin 1 → ℝ → (Fin 1 → ℝ) → ℝ := fun _ t _ ↦ -Real.exp (-(1 - t))
    let V_x : Fin 1 → ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    G.IsWellFormed ∧ G.IsSmoothData ∧ IsAdmissibleFeedbackProfile G uStar ∧
      (∀ t ∈ Set.Icc 0 G.T, ∀ x : Fin 1 → ℝ,
        IsClosedLoopTrajectoryOn G.F G.X G.U uStar t G.T x (fun _ ↦ x) ∧
          HasDerivAt (fun τ ↦ V 0 τ x) (V_t 0 t x) t ∧
          V 0 t x = playerPayoffAlong G 0 t (fun _ ↦ x) uStar) ∧
      SatisfiesCurrentValueHJB G uStar V V_t V_x ∧
      ¬ SatisfiesDiscountedHJB G uStar V V_t V_x := by
  intro G uStar V V_t V_x
  have hSmooth : G.IsSmoothData :=
    (DifferentialGame.isSmoothData_iff G).mpr
      ⟨contDiffOn_const, fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const⟩
  have hAdm : IsAdmissibleFeedbackProfile G uStar := by
    refine (isAdmissibleFeedbackProfile_iff G uStar).mpr
      ⟨fun _ ↦ ⟨contDiffOn_const, fun _ _ _ _ ↦ Set.mem_univ _⟩, fun t _ x _ ↦ ⟨?_, ?_⟩⟩
    · refine ⟨fun _ ↦ x, rfl, fun _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _, ?_⟩
      intro s _ k
      simpa [G] using (hasDerivWithinAt_const s (Set.Icc t G.T) (x k))
    · intro y₁ y₂ hy₁ hy₂ s hs
      ext k
      have hy₁_t := ((isClosedLoopTrajectoryOn_iff ..).mp hy₁).1
      have hy₂_t := ((isClosedLoopTrajectoryOn_iff ..).mp hy₂).1
      have hy₁_d := ((isClosedLoopTrajectoryOn_iff ..).mp hy₁).2.2.2
      have hy₂_d := ((isClosedLoopTrajectoryOn_iff ..).mp hy₂).2.2.2
      have hg_d : ∀ τ ∈ Set.Icc t G.T,
          HasDerivWithinAt (fun u ↦ y₁ u k - y₂ u k) 0 (Set.Icc t G.T) τ := by
        intro τ hτ
        have h1 : HasDerivWithinAt (fun u ↦ y₁ u k) 0 (Set.Icc t G.T) τ := by
          simpa [G] using hy₁_d τ hτ k
        have h2 : HasDerivWithinAt (fun u ↦ y₂ u k) 0 (Set.Icc t G.T) τ := by
          simpa [G] using hy₂_d τ hτ k
        rw [← sub_zero (0 : ℝ)]
        exact h1.fun_sub h2
      exact sub_eq_zero.mp (eq_zero_on_Icc_of_hasDerivWithinAt_zero
        (by rw [hy₁_t, hy₂_t, sub_self]) hg_d s hs)
  refine ⟨⟨by norm_num [G], fun _ ↦ by norm_num [G]⟩, hSmooth, hAdm, ?_, ?_, ?_⟩
  · intro t _ x
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _, fun s _ k ↦ ?_⟩
      simpa [G] using (hasDerivWithinAt_const s (Set.Icc t G.T) (x k))
    · have hlin : HasDerivAt (fun τ : ℝ ↦ -(1 - τ)) 1 t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
        convert h1.neg using 1; ring
      have hexp : HasDerivAt (fun τ ↦ Real.exp (-(1 - τ))) (Real.exp (-(1 - t))) t := by
        convert hlin.exp using 1; ring
      exact hexp.const_sub (1 : ℝ)
    · have hderiv : ∀ s ∈ Set.uIcc t (1 : ℝ),
          HasDerivAt (fun s' ↦ -Real.exp (-(s' - t))) (Real.exp (-(s - t))) s := by
        intro s _
        have hlin : HasDerivAt (fun s' : ℝ ↦ -(s' - t)) (-1) s :=
          ((hasDerivAt_id' s).sub_const t).neg
        have hexp : HasDerivAt (fun s' ↦ Real.exp (-(s' - t))) (-Real.exp (-(s - t))) s := by
          convert hlin.exp using 1; ring
        convert hexp.neg using 1; ring
      have hint_cont : Continuous (fun s ↦ Real.exp (-(s - t))) :=
        Real.continuous_exp.comp (continuous_id.sub continuous_const).neg
      have hFTC :
          (∫ s in t..(1 : ℝ), Real.exp (-(s - t))) =
            -Real.exp (-(1 - t)) - (-Real.exp (-(t - t))) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_cont.intervalIntegrable t 1)
      have hpay :
          playerPayoffAlong G 0 t (fun _ ↦ x) uStar = ∫ s in t..(1 : ℝ), Real.exp (-(s - t)) := by
        simp [playerPayoffAlong_def, G]
      rw [hpay, hFTC]
      simp [V]
      ring
  · intro t _ x _ i
    refine ⟨?_, fun ui _ ↦ by simp [G, V_x]⟩
    simp only [G, V, V_t, V_x, playerHamiltonian_apply, dotProduct_zero, add_zero]
    ring
  · intro hdisc
    have hhalf := (hdisc (1 / 2) ⟨by norm_num [G], by norm_num [G]⟩ 0 (Set.mem_univ _) 0).1
    simp only [G, V, V_t, V_x, dotProduct_zero, add_zero, mul_one] at hhalf
    have hlt : Real.exp (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have hrew : -1 * (1 - Real.exp (-(1 - 1 / 2 : ℝ))) + -Real.exp (-(1 - 1 / 2 : ℝ)) +
        Real.exp (-1 * (1 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) - 1 := by
      have heq : (-(1 - 1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
      have heq2 : (-1 * (1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
      rw [heq, heq2]
      ring
    linarith

/-! ### Section 3: Equivalent Optimal Control Problem and Rationalization -/

/-- A single-agent optimal control problem $\mathrm{OC} = (\ell, \rho, f, b)$ on $[0, T]$ with
$N$ control blocks in $\mathbb{R}^n$ and $n$-dimensional state space. -/
@[ext]
structure OptimalControlProblem (N n : ℕ) where
  /-- Instantaneous payoff integrand $\ell(t, x, u)$. -/
  ℓ : ℝ → (Fin n → ℝ) → (Fin N → Fin n → ℝ) → ℝ
  /-- Discount rate $\rho$. -/
  ρ : ℝ
  /-- State dynamics $f(t, x, u)$. -/
  f : ℝ → (Fin n → ℝ) → (Fin N → Fin n → ℝ) → (Fin n → ℝ)
  /-- Terminal bequest function $b(t, x)$. -/
  b : ℝ → (Fin n → ℝ) → ℝ
  /-- Finite time horizon $T$. -/
  T : ℝ

/-- Discounted objective functional
$J(t, x; u) = \int_t^T e^{-\rho(s-t)} \ell(s, z(s), u(s, z(s)))\,ds + e^{-\rho(T-t)} b(T, z(T))$
of the optimal control problem `OC` along trajectory $z$ under feedback profile $\phi$. -/
noncomputable def controlPayoffAlong {N n : ℕ} (OC : OptimalControlProblem N n) (t : ℝ)
    (z : ℝ → Fin n → ℝ) (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  (∫ s in t..OC.T, Real.exp (-OC.ρ * (s - t)) * OC.ℓ s (z s) (fun j ↦ ϕ j s (z s))) +
    Real.exp (-OC.ρ * (OC.T - t)) * OC.b OC.T (z OC.T)

theorem controlPayoffAlong_def {N n : ℕ} (OC : OptimalControlProblem N n) (t : ℝ)
    (z : ℝ → Fin n → ℝ) (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    controlPayoffAlong OC t z ϕ =
      (∫ s in t..OC.T, Real.exp (-OC.ρ * (s - t)) * OC.ℓ s (z s) (fun j ↦ ϕ j s (z s))) +
        Real.exp (-OC.ρ * (OC.T - t)) * OC.b OC.T (z OC.T) := by rfl

@[simp, grind =]
theorem controlPayoffAlong_at_terminal {N n : ℕ} (OC : OptimalControlProblem N n)
    (z : ℝ → Fin n → ℝ) (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    controlPayoffAlong OC OC.T z ϕ = OC.b OC.T (z OC.T) := by
  simp [controlPayoffAlong]

/-- The control payoff functional depends only on the restriction of $z$ to $[t, T]$. -/
theorem controlPayoffAlong_congr_trajectory {N n : ℕ} (OC : OptimalControlProblem N n)
    {t : ℝ} (ht : t ≤ OC.T) {z₁ z₂ : ℝ → Fin n → ℝ}
    (hz : Set.EqOn z₁ z₂ (Set.Icc t OC.T))
    (ϕ : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    controlPayoffAlong OC t z₁ ϕ = controlPayoffAlong OC t z₂ ϕ := by
  unfold controlPayoffAlong
  have hT : z₁ OC.T = z₂ OC.T := hz ⟨ht, le_rfl⟩
  have hint :
      (∫ s in t..OC.T, Real.exp (-OC.ρ * (s - t)) * OC.ℓ s (z₁ s) (fun j ↦ ϕ j s (z₁ s))) =
        ∫ s in t..OC.T, Real.exp (-OC.ρ * (s - t)) * OC.ℓ s (z₂ s) (fun j ↦ ϕ j s (z₂ s)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    simp only [hz hs]
  rw [hint, hT]

/-- A feedback profile $u^* \in \mathcal{U}$ is an optimal feedback control for `OC` if
$J(t, x; u) \le J(t, x; u^*)$ for all $(t, x) \in [0, T] \times X$ and all $u \in \mathcal{U}$. -/
def IsOptimalFeedbackControl {N n : ℕ} (OC : OptimalControlProblem N n)
    (X : Set (Fin n → ℝ))
    (U_adm : Set (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    Prop :=
  uStar ∈ U_adm ∧
    ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X, ∀ u ∈ U_adm,
      controlPayoffAlong OC t (traj u t x) u ≤ controlPayoffAlong OC t (traj uStar t x) uStar

theorem isOptimalFeedbackControl_def {N n : ℕ} (OC : OptimalControlProblem N n)
    (X : Set (Fin n → ℝ))
    (U_adm : Set (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsOptimalFeedbackControl OC X U_adm uStar traj =
      (uStar ∈ U_adm ∧
        ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X, ∀ u ∈ U_adm,
          controlPayoffAlong OC t (traj u t x) u ≤
            controlPayoffAlong OC t (traj uStar t x) uStar) := by rfl

@[simp, grind =]
theorem isOptimalFeedbackControl_iff {N n : ℕ} (OC : OptimalControlProblem N n)
    (X : Set (Fin n → ℝ))
    (U_adm : Set (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsOptimalFeedbackControl OC X U_adm uStar traj ↔
      uStar ∈ U_adm ∧
        ∀ t ∈ Set.Icc 0 OC.T, ∀ x ∈ X, ∀ u ∈ U_adm,
          controlPayoffAlong OC t (traj u t x) u ≤
            controlPayoffAlong OC t (traj uStar t x) uStar := by rfl

/-- `OC` is equivalent to `G` at $u^*$ (or rationalizes $u^*$) if `OC` shares the time horizon
`OC.T = G.T`, has nonnegative discount rate `0 ≤ OC.ρ`, and $u^*$ is both an MPNE of `G` and an
optimal feedback control of `OC` over $\mathcal{U} = \mathcal{U}^1 \times \cdots \times
\mathcal{U}^N$. -/
def Rationalizes {N n : ℕ} (G : DifferentialGame N n) (OC : OptimalControlProblem N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (trajG trajOC :
      (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    Prop :=
  OC.T = G.T ∧ 0 ≤ OC.ρ ∧ IsMPNE G U_adm uStar trajG ∧
    IsOptimalFeedbackControl OC G.X {u | ∀ i : Fin N, u i ∈ U_adm i} uStar trajOC

theorem rationalizes_def {N n : ℕ} (G : DifferentialGame N n) (OC : OptimalControlProblem N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (trajG trajOC :
      (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    Rationalizes G OC U_adm uStar trajG trajOC =
      (OC.T = G.T ∧ 0 ≤ OC.ρ ∧ IsMPNE G U_adm uStar trajG ∧
        IsOptimalFeedbackControl OC G.X {u | ∀ i : Fin N, u i ∈ U_adm i} uStar trajOC) := by rfl

@[simp, grind =]
theorem rationalizes_iff {N n : ℕ} (G : DifferentialGame N n) (OC : OptimalControlProblem N n)
    (U_adm : Fin N → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (trajG trajOC :
      (Fin N → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    Rationalizes G OC U_adm uStar trajG trajOC ↔
      OC.T = G.T ∧ 0 ≤ OC.ρ ∧ IsMPNE G U_adm uStar trajG ∧
        IsOptimalFeedbackControl OC G.X {u | ∀ i : Fin N, u i ∈ U_adm i} uStar trajOC := by rfl

/-- Canonical Optimal Control Problem associated with a 1-player differential game ($N = 1$). -/
@[expose]
def DifferentialGame.toOptimalControlProblem {n : ℕ} (G : DifferentialGame 1 n) :
    OptimalControlProblem 1 n where
  ℓ := G.L 0
  ρ := G.r 0
  f := G.F
  b := G.B 0
  T := G.T

@[simp]
theorem DifferentialGame.controlPayoffAlong_toOptimalControlProblem {n : ℕ}
    (G : DifferentialGame 1 n) (t : ℝ) (y : ℝ → Fin n → ℝ)
    (ϕ : Fin 1 → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    controlPayoffAlong G.toOptimalControlProblem t y ϕ = playerPayoffAlong G 0 t y ϕ := by rfl

/-- For $N = 1$, being an MPNE is equivalent to being an optimal feedback control of the associated
optimal control problem. -/
theorem isMPNE_one_iff_isOptimalFeedbackControl {n : ℕ} (G : DifferentialGame 1 n)
    (U_adm : Fin 1 → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin 1 → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin 1 → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsMPNE G U_adm uStar traj ↔
      IsOptimalFeedbackControl G.toOptimalControlProblem G.X
        {u | ∀ i : Fin 1, u i ∈ U_adm i} uStar traj := by
  constructor
  · rintro ⟨hadm, hopt⟩
    refine ⟨hadm, fun t ht x hx u hu ↦ ?_⟩
    have hu_eq : updateFeedbackProfile uStar 0 (u 0) = u := by
      ext i s y; fin_cases i; simp
    rw [DifferentialGame.controlPayoffAlong_toOptimalControlProblem,
      DifferentialGame.controlPayoffAlong_toOptimalControlProblem, ← hu_eq]
    exact hopt t ht x hx 0 (u 0) (hu 0)
  · rintro ⟨hadm, hopt⟩
    refine ⟨hadm, fun t ht x hx i ui hui ↦ ?_⟩
    fin_cases i
    have hmem : updateFeedbackProfile uStar 0 ui ∈ {u | ∀ j : Fin 1, u j ∈ U_adm j} := by
      intro j; fin_cases j; simpa using hui
    exact hopt t ht x hx (updateFeedbackProfile uStar 0 ui) hmem

/-- In the $N = 1$ single-player case with $r_0 \ge 0$, every MPNE is rationalized by
$\mathrm{OC} = \mathrm{DG}$. -/
theorem rationalizes_one_player_self {n : ℕ} (G : DifferentialGame 1 n)
    (U_adm : Fin 1 → Set (ℝ → (Fin n → ℝ) → (Fin n → ℝ)))
    (uStar : Fin 1 → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (traj : (Fin 1 → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (hr : 0 ≤ G.r 0)
    (hMPNE : IsMPNE G U_adm uStar traj) :
    Rationalizes G G.toOptimalControlProblem U_adm uStar traj traj :=
  ⟨rfl, hr, hMPNE, (isMPNE_one_iff_isOptimalFeedbackControl G U_adm uStar traj).mp hMPNE⟩

end Papers.arxiv_2407_20810
