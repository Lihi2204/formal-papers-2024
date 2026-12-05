module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup and Andrei Stan, "A mutual control
   problem for semilinear systems via fixed point approach", arXiv:2407.21131,
   https://arxiv.org/abs/2407.21131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.HypoexponentialRate

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Abstract Mutual Control, Matrices Convergent to Zero, and Fixed-Point Theorems

Formalization under standard Lean axioms of the abstract mutual control framework, Nash
equilibrium reduction, characterization of nonnegative matrices convergent to zero, and the
fixed-point theorems of Perov and Avramescu from Section 1 of Radu Precup and Andrei Stan,
*A mutual control problem for semilinear systems via fixed point approach* (`arXiv:2407.21131`,
`main.tex` lines 87–399).

## Main declarations

* **Single-equation and abstract mutual control**: `Papers.«arxiv-2407.21131».IsControlSol`,
  `Papers.«arxiv-2407.21131».IsControllable`, `Papers.«arxiv-2407.21131».graphLeft`,
  `Papers.«arxiv-2407.21131».graphRight`, `Papers.«arxiv-2407.21131».isControlSol_graphLeft_iff`,
  `Papers.«arxiv-2407.21131».isControllable_graphLeft_iff`,
  `Papers.«arxiv-2407.21131».isControlSol_graphRight_iff`,
  `Papers.«arxiv-2407.21131».isControllable_graphRight_iff`,
  `Papers.«arxiv-2407.21131».IsAbstractMutualControlSol`,
  `Papers.«arxiv-2407.21131».IsMutuallyControllable`, `Papers.«arxiv-2407.21131».stateControlSet₁`,
  `Papers.«arxiv-2407.21131».stateControlSet₁_def`,
  `Papers.«arxiv-2407.21131».stateControlSet₂`,
  `Papers.«arxiv-2407.21131».stateControlSet₂_def`,
  `Papers.«arxiv-2407.21131».mem_stateControlSet_iff_isAbstractMutualControlSol`,
  `Papers.«arxiv-2407.21131».mem_setValued_iff_isAbstractMutualControlSol`.
* **Nash equilibrium reduction**: `Papers.«arxiv-2407.21131».IsNashEquilibriumOn`,
  `Papers.«arxiv-2407.21131».IsNashEquilibrium`, `Papers.«arxiv-2407.21131».nashBestResponse₁`,
  `Papers.«arxiv-2407.21131».nashBestResponse₁_def`,
  `Papers.«arxiv-2407.21131».nashBestResponse₂`,
  `Papers.«arxiv-2407.21131».nashBestResponse₂_def`, `Papers.«arxiv-2407.21131».nashMinSet₁`,
  `Papers.«arxiv-2407.21131».nashMinSet₁_def`, `Papers.«arxiv-2407.21131».nashMinSet₂`,
  `Papers.«arxiv-2407.21131».nashMinSet₂_def`, `Papers.«arxiv-2407.21131».nashPartialOp₁`,
  `Papers.«arxiv-2407.21131».nashPartialOp₁_def`, `Papers.«arxiv-2407.21131».nashPartialOp₂`,
  `Papers.«arxiv-2407.21131».nashPartialOp₂_def`,
  `Papers.«arxiv-2407.21131».fderiv_eq_zero_of_isNashEquilibrium`,
  `Papers.«arxiv-2407.21131».isAbstractMutualControlSol_of_isNashEquilibrium`,
  `Papers.«arxiv-2407.21131».isAbstractMutualControlSol_of_isNashEquilibriumOn_interior`.
* **Matrices convergent to zero**: `Papers.«arxiv-2407.21131».IsConvergentToZero`,
  `Papers.«arxiv-2407.21131».pow_apply_nonneg_of_nonneg`,
  `Papers.«arxiv-2407.21131».pow_diag_le_pow_apply_of_nonneg`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_of_nonneg_of_le`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_iff_realSpectralRadius_lt_one`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_tfae`,
  `Papers.«arxiv-2407.21131».inv_one_sub_fin_two_eq`,
  `Papers.«arxiv-2407.21131».inv_one_sub_fin_two_nonneg_of_isConvergentToZero`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_fin_two_iff`.
* **Perov and Avramescu fixed-point theorems**: `Papers.«arxiv-2407.21131».perov_fixed_point`,
  `Papers.«arxiv-2407.21131».perov_fixed_point_of_isConvergentToZero`,
  `Papers.«arxiv-2407.21131».perov_fixed_point_of_componentwise`,
  `Papers.«arxiv-2407.21131».perov_fixed_point_of_componentwise_of_isConvergentToZero`,
  `Papers.«arxiv-2407.21131».avramescu_fixed_point`,
  `Papers.«arxiv-2407.21131».avramescu_partial_unique`.
* **Non-vacuity benchmarks**: `Papers.«arxiv-2407.21131».coupledPositiveMatrix`,
  `Papers.«arxiv-2407.21131».isConvergentToZero_coupledPositiveMatrix`,
  `Papers.«arxiv-2407.21131».coupledUnstableMatrix`,
  `Papers.«arxiv-2407.21131».not_isConvergentToZero_coupledUnstableMatrix`,
  `Papers.«arxiv-2407.21131».exists_unique_coupled_perov_benchmark`.

## Paper correspondence

All references correspond to `main.tex` (Section 1, lines 87–399):
* Lines 96–124 (single-equation state/control problem and graph reductions):
  `IsControlSol`, `IsControllable`, `graphLeft`, `graphRight`,
  `isControlSol_graphLeft_iff`, `isControllable_graphLeft_iff`,
  `isControlSol_graphRight_iff`, `isControllable_graphRight_iff`.
* Lines 130–175 (two-equation mutual control problem, set-valued fixed-point reformulation, and
  decoupled state-control sets): `IsAbstractMutualControlSol`, `IsMutuallyControllable`,
  `stateControlSet₁`, `stateControlSet₂`, `mem_stateControlSet_iff_isAbstractMutualControlSol`,
  `mem_setValued_iff_isAbstractMutualControlSol`.
* Lines 177–215 (Nash equilibrium problem and differentiable reduction to mutual control):
  `IsNashEquilibriumOn`, `IsNashEquilibrium`, `nashBestResponse₁`, `nashBestResponse₂`,
  `nashMinSet₁`, `nashMinSet₂`, `nashPartialOp₁`, `nashPartialOp₂`,
  `fderiv_eq_zero_of_isNashEquilibrium`, `isAbstractMutualControlSol_of_isNashEquilibrium`.
* Lines 305–333 (`\label{caracterizare}` — matrices convergent to zero and parts (a)–(d)):
  `IsConvergentToZero`, `isConvergentToZero_tfae`,
  `isConvergentToZero_iff_realSpectralRadius_lt_one`,
  `isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg`,
  `isConvergentToZero_fin_two_iff`.
* Lines 348–373 (`\label{perov}` — Perov's fixed-point theorem): `perov_fixed_point`,
  `perov_fixed_point_of_isConvergentToZero`, `perov_fixed_point_of_componentwise`.
* Lines 375–395 (Avramescu's fixed-point theorem): `avramescu_fixed_point`,
  `avramescu_partial_unique`.

## Boundary notes

* In the source display for Perov's theorem (`main.tex` lines 354–366), the right-hand vector of
  distances is typeset with $d_1(x, y)$ and $d_2(u, v)$ in place of the intended componentwise
  distances $d_1(x, u)$ and $d_2(y, v)$ between $(x, y)$ and $(u, v)$; `perov_fixed_point` uses
  the intended componentwise distances `dist p.1 q.1` and `dist p.2 q.2`.
* For Perov's and Avramescu's fixed-point theorems, nonemptiness of the ambient spaces/sets
  (`[Nonempty X₁]`, `[Nonempty X₂]`, `D₁.Nonempty`, `[Nonempty D₂]`) is made explicit.
* In `isAbstractMutualControlSol_of_isNashEquilibrium`, the partial Fréchet derivatives
  `fderiv ℝ (fun u ↦ J₁ u y) x` and `fderiv ℝ (fun v ↦ J₂ x v) y` live in `D₁ →L[ℝ] ℝ` and
  `D₂ →L[ℝ] ℝ`, so they are embedded into the common real linear space
  `(D₁ →L[ℝ] ℝ) × (D₂ →L[ℝ] ℝ)` via `nashPartialOp₁` and `nashPartialOp₂`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21131

open scoped Matrix NNReal

section AbstractMutualControl

/-- Solution pair `p = (x, λ)` to the single-equation control problem `E x λ = 0` with
controllability constraint `p ∈ C`. -/
def IsControlSol {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z) (C : Set (D₁ × D₂))
    (p : D₁ × D₂) : Prop :=
  E p.1 p.2 = 0 ∧ p ∈ C

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsControlSol`. -/
lemma isControlSol_def {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z) (C : Set (D₁ × D₂))
    (p : D₁ × D₂) : IsControlSol E C p = (E p.1 p.2 = 0 ∧ p ∈ C) := rfl

/-- Definitional characterization of `Papers.«arxiv-2407.21131».IsControlSol`. -/
@[simp, grind =] lemma isControlSol_iff {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z)
    (C : Set (D₁ × D₂)) (p : D₁ × D₂) : IsControlSol E C p ↔ E p.1 p.2 = 0 ∧ p ∈ C := Iff.rfl

/-- Existence of a control `λ ∈ D₂` and state `x ∈ D₁` satisfying `E x λ = 0` and `(x, λ) ∈ C`. -/
def IsControllable {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z) (C : Set (D₁ × D₂)) : Prop :=
  ∃ lam : D₂, ∃ x : D₁, E x lam = 0 ∧ (x, lam) ∈ C

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsControllable`. -/
lemma isControllable_def {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z) (C : Set (D₁ × D₂)) :
    IsControllable E C = (∃ lam : D₂, ∃ x : D₁, E x lam = 0 ∧ (x, lam) ∈ C) := rfl

/-- Definitional characterization of `Papers.«arxiv-2407.21131».IsControllable`. -/
@[simp, grind =] lemma isControllable_iff {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z)
    (C : Set (D₁ × D₂)) :
    IsControllable E C ↔ ∃ lam : D₂, ∃ x : D₁, E x lam = 0 ∧ (x, lam) ∈ C := Iff.rfl

/-- Product-pair characterization of `Papers.«arxiv-2407.21131».IsControllable`. -/
theorem isControllable_iff_exists_prod {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z)
    (C : Set (D₁ × D₂)) : IsControllable E C ↔ ∃ p : D₁ × D₂, IsControlSol E C p := by
  constructor
  · rintro ⟨lam, x, hE, hC⟩; exact ⟨(x, lam), hE, hC⟩
  · rintro ⟨⟨x, lam⟩, hE, hC⟩; exact ⟨lam, x, hE, hC⟩

/-- Graph controllability domain `{ (x, λ) | λ = N x }` expressing the control `λ` as a
function of the state `x`. -/
def graphLeft {D₁ D₂ : Type*} (N : D₁ → D₂) : Set (D₁ × D₂) :=
  {p : D₁ × D₂ | p.2 = N p.1}

/-- Definitional equation for `Papers.«arxiv-2407.21131».graphLeft`. -/
lemma graphLeft_def {D₁ D₂ : Type*} (N : D₁ → D₂) :
    graphLeft N = {p : D₁ × D₂ | p.2 = N p.1} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».graphLeft`. -/
@[simp, grind =] lemma mem_graphLeft_iff {D₁ D₂ : Type*} (N : D₁ → D₂) (p : D₁ × D₂) :
    p ∈ graphLeft N ↔ p.2 = N p.1 := Iff.rfl

/-- Graph controllability domain `{ (x, λ) | x = N λ }` expressing the state `x` as a
function of the control `λ`. -/
def graphRight {D₁ D₂ : Type*} (N : D₂ → D₁) : Set (D₁ × D₂) :=
  {p : D₁ × D₂ | p.1 = N p.2}

/-- Definitional equation for `Papers.«arxiv-2407.21131».graphRight`. -/
lemma graphRight_def {D₁ D₂ : Type*} (N : D₂ → D₁) :
    graphRight N = {p : D₁ × D₂ | p.1 = N p.2} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».graphRight`. -/
@[simp, grind =] lemma mem_graphRight_iff {D₁ D₂ : Type*} (N : D₂ → D₁) (p : D₁ × D₂) :
    p ∈ graphRight N ↔ p.1 = N p.2 := Iff.rfl

/-- Reduction of `IsControlSol` when the controllability domain is the graph `λ = N x`. -/
theorem isControlSol_graphLeft_iff {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z)
    (N : D₁ → D₂) (x : D₁) (lam : D₂) :
    IsControlSol E (graphLeft N) (x, lam) ↔ lam = N x ∧ E x (N x) = 0 := by
  simp only [isControlSol_iff, mem_graphLeft_iff]
  constructor
  · rintro ⟨hE, rfl⟩; exact ⟨rfl, hE⟩
  · rintro ⟨rfl, hE⟩; exact ⟨hE, rfl⟩

/-- Reduction of `IsControllable` when the controllability domain is the graph `λ = N x`. -/
theorem isControllable_graphLeft_iff {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z)
    (N : D₁ → D₂) : IsControllable E (graphLeft N) ↔ ∃ x : D₁, E x (N x) = 0 := by
  rw [isControllable_iff]
  constructor
  · rintro ⟨lam, x, hE, hC⟩
    rw [mem_graphLeft_iff] at hC
    exact ⟨x, hC ▸ hE⟩
  · rintro ⟨x, hE⟩
    exact ⟨N x, x, hE, rfl⟩

/-- Reduction of `IsControlSol` when the controllability domain is the graph `x = N λ`. -/
theorem isControlSol_graphRight_iff {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z)
    (N : D₂ → D₁) (x : D₁) (lam : D₂) :
    IsControlSol E (graphRight N) (x, lam) ↔ x = N lam ∧ E (N lam) lam = 0 := by
  simp only [isControlSol_iff, mem_graphRight_iff]
  constructor
  · rintro ⟨hE, rfl⟩; exact ⟨rfl, hE⟩
  · rintro ⟨rfl, hE⟩; exact ⟨hE, rfl⟩

/-- Reduction of `IsControllable` when the controllability domain is the graph `x = N λ`. -/
theorem isControllable_graphRight_iff {D₁ D₂ Z : Type*} [Zero Z] (E : D₁ → D₂ → Z)
    (N : D₂ → D₁) : IsControllable E (graphRight N) ↔ ∃ lam : D₂, E (N lam) lam = 0 := by
  rw [isControllable_iff]
  constructor
  · rintro ⟨lam, x, hE, hC⟩
    rw [mem_graphRight_iff] at hC
    exact ⟨lam, hC ▸ hE⟩
  · rintro ⟨lam, hE⟩
    exact ⟨lam, N lam, hE, rfl⟩

/-- Solution `p = (x, y)` to the two-equation abstract mutual control problem:
`E₁ x y = 0`, `E₂ x y = 0`, `(x, y) ∈ C₁`, and `(y, x) ∈ C₂`. -/
def IsAbstractMutualControlSol {D₁ D₂ Z : Type*} [Zero Z] (E₁ E₂ : D₁ → D₂ → Z)
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (p : D₁ × D₂) : Prop :=
  E₁ p.1 p.2 = 0 ∧ E₂ p.1 p.2 = 0 ∧ p ∈ C₁ ∧ (p.2, p.1) ∈ C₂

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsAbstractMutualControlSol`. -/
lemma isAbstractMutualControlSol_def {D₁ D₂ Z : Type*} [Zero Z] (E₁ E₂ : D₁ → D₂ → Z)
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (p : D₁ × D₂) :
    IsAbstractMutualControlSol E₁ E₂ C₁ C₂ p =
      (E₁ p.1 p.2 = 0 ∧ E₂ p.1 p.2 = 0 ∧ p ∈ C₁ ∧ (p.2, p.1) ∈ C₂) := rfl

/-- Definitional characterization of `Papers.«arxiv-2407.21131».IsAbstractMutualControlSol`. -/
@[simp, grind =] lemma isAbstractMutualControlSol_iff {D₁ D₂ Z : Type*} [Zero Z]
    (E₁ E₂ : D₁ → D₂ → Z) (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (p : D₁ × D₂) :
    IsAbstractMutualControlSol E₁ E₂ C₁ C₂ p ↔
      E₁ p.1 p.2 = 0 ∧ E₂ p.1 p.2 = 0 ∧ p ∈ C₁ ∧ (p.2, p.1) ∈ C₂ := Iff.rfl

/-- Mutual controllability of `(E₁, E₂)` under `(C₁, C₂)`: existence of a solution pair `p`. -/
def IsMutuallyControllable {D₁ D₂ Z : Type*} [Zero Z] (E₁ E₂ : D₁ → D₂ → Z)
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) : Prop :=
  ∃ p : D₁ × D₂, IsAbstractMutualControlSol E₁ E₂ C₁ C₂ p

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsMutuallyControllable`. -/
lemma isMutuallyControllable_def {D₁ D₂ Z : Type*} [Zero Z] (E₁ E₂ : D₁ → D₂ → Z)
    (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) :
    IsMutuallyControllable E₁ E₂ C₁ C₂ =
      (∃ p : D₁ × D₂, IsAbstractMutualControlSol E₁ E₂ C₁ C₂ p) := rfl

/-- Definitional characterization of `Papers.«arxiv-2407.21131».IsMutuallyControllable`. -/
@[simp, grind =] lemma isMutuallyControllable_iff {D₁ D₂ Z : Type*} [Zero Z]
    (E₁ E₂ : D₁ → D₂ → Z) (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) :
    IsMutuallyControllable E₁ E₂ C₁ C₂ ↔
      ∃ p : D₁ × D₂, IsAbstractMutualControlSol E₁ E₂ C₁ C₂ p := Iff.rfl

/-- Decoupled state-control set `{ x : D₁ | E₁ x y = 0 ∧ (x, y) ∈ C₁ }` of states `x`
controlled by `y`. -/
def stateControlSet₁ {D₁ D₂ Z : Type*} [Zero Z] (E₁ : D₁ → D₂ → Z)
    (C₁ : Set (D₁ × D₂)) (y : D₂) : Set D₁ :=
  {x : D₁ | E₁ x y = 0 ∧ (x, y) ∈ C₁}

/-- Definitional equation for `Papers.«arxiv-2407.21131».stateControlSet₁`. -/
lemma stateControlSet₁_def {D₁ D₂ Z : Type*} [Zero Z] (E₁ : D₁ → D₂ → Z)
    (C₁ : Set (D₁ × D₂)) (y : D₂) :
    stateControlSet₁ E₁ C₁ y = {x : D₁ | E₁ x y = 0 ∧ (x, y) ∈ C₁} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».stateControlSet₁`. -/
@[simp, grind =] lemma mem_stateControlSet₁_iff {D₁ D₂ Z : Type*} [Zero Z] (E₁ : D₁ → D₂ → Z)
    (C₁ : Set (D₁ × D₂)) (y : D₂) (x : D₁) :
    x ∈ stateControlSet₁ E₁ C₁ y ↔ E₁ x y = 0 ∧ (x, y) ∈ C₁ := Iff.rfl

/-- Decoupled state-control set `{ y : D₂ | E₂ x y = 0 ∧ (y, x) ∈ C₂ }` of states `y`
controlled by `x`. -/
def stateControlSet₂ {D₁ D₂ Z : Type*} [Zero Z] (E₂ : D₁ → D₂ → Z)
    (C₂ : Set (D₂ × D₁)) (x : D₁) : Set D₂ :=
  {y : D₂ | E₂ x y = 0 ∧ (y, x) ∈ C₂}

/-- Definitional equation for `Papers.«arxiv-2407.21131».stateControlSet₂`. -/
lemma stateControlSet₂_def {D₁ D₂ Z : Type*} [Zero Z] (E₂ : D₁ → D₂ → Z)
    (C₂ : Set (D₂ × D₁)) (x : D₁) :
    stateControlSet₂ E₂ C₂ x = {y : D₂ | E₂ x y = 0 ∧ (y, x) ∈ C₂} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».stateControlSet₂`. -/
@[simp, grind =] lemma mem_stateControlSet₂_iff {D₁ D₂ Z : Type*} [Zero Z] (E₂ : D₁ → D₂ → Z)
    (C₂ : Set (D₂ × D₁)) (x : D₁) (y : D₂) :
    y ∈ stateControlSet₂ E₂ C₂ x ↔ E₂ x y = 0 ∧ (y, x) ∈ C₂ := Iff.rfl

/-- Equivalence between decoupled state-control inclusion `(x, y) ∈ (N₁(y), N₂(x))` and
abstract mutual control solvability. -/
theorem mem_stateControlSet_iff_isAbstractMutualControlSol {D₁ D₂ Z : Type*} [Zero Z]
    (E₁ E₂ : D₁ → D₂ → Z) (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) (p : D₁ × D₂) :
    p.1 ∈ stateControlSet₁ E₁ C₁ p.2 ∧ p.2 ∈ stateControlSet₂ E₂ C₂ p.1 ↔
      IsAbstractMutualControlSol E₁ E₂ C₁ C₂ p := by
  simp only [mem_stateControlSet₁_iff, mem_stateControlSet₂_iff, isAbstractMutualControlSol_iff]
  tauto

/-- Equivalence between existence of a decoupled state-control equilibrium and mutual
controllability. -/
theorem exists_mem_stateControlSet_iff_isMutuallyControllable {D₁ D₂ Z : Type*} [Zero Z]
    (E₁ E₂ : D₁ → D₂ → Z) (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁)) :
    (∃ p : D₁ × D₂, p.1 ∈ stateControlSet₁ E₁ C₁ p.2 ∧ p.2 ∈ stateControlSet₂ E₂ C₂ p.1) ↔
      IsMutuallyControllable E₁ E₂ C₁ C₂ := by
  simp only [mem_stateControlSet_iff_isAbstractMutualControlSol, isMutuallyControllable_iff]

/-- Set-valued fixed-point equivalence `p.1 ∈ N₁ p ∧ p.2 ∈ N₂ p ↔ IsAbstractMutualControlSol`
when `N₁` and `N₂` encode the two equations and controllability constraints. -/
theorem mem_setValued_iff_isAbstractMutualControlSol {D₁ D₂ Z : Type*} [Zero Z]
    (E₁ E₂ : D₁ → D₂ → Z) (C₁ : Set (D₁ × D₂)) (C₂ : Set (D₂ × D₁))
    (N₁ : D₁ × D₂ → Set D₁) (N₂ : D₁ × D₂ → Set D₂)
    (hN₁ : ∀ x y, x ∈ N₁ (x, y) ↔ E₁ x y = 0 ∧ (x, y) ∈ C₁)
    (hN₂ : ∀ x y, y ∈ N₂ (x, y) ↔ E₂ x y = 0 ∧ (y, x) ∈ C₂) (p : D₁ × D₂) :
    p.1 ∈ N₁ p ∧ p.2 ∈ N₂ p ↔ IsAbstractMutualControlSol E₁ E₂ C₁ C₂ p := by
  rcases p with ⟨x, y⟩
  rw [hN₁ x y, hN₂ x y, isAbstractMutualControlSol_iff]
  tauto

/-- Any set-valued fixed-point inclusion `p.1 ∈ N₁ p ∧ p.2 ∈ N₂ p` is an instance of
`IsAbstractMutualControlSol` with controllability domains defined by `N₁` and `N₂`. -/
theorem mem_setValued_iff_isAbstractMutualControlSol_self {D₁ D₂ : Type*}
    (N₁ : D₁ × D₂ → Set D₁) (N₂ : D₁ × D₂ → Set D₂) (p : D₁ × D₂) :
    p.1 ∈ N₁ p ∧ p.2 ∈ N₂ p ↔
      IsAbstractMutualControlSol (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ))
        {q : D₁ × D₂ | q.1 ∈ N₁ q} {r : D₂ × D₁ | r.1 ∈ N₂ (r.2, r.1)} p := by
  simp only [isAbstractMutualControlSol_iff, Set.mem_ofPred_eq, true_and]

/-- Nash equilibrium on subsets `S₁ ⊆ D₁` and `S₂ ⊆ D₂` for cost functionals `J₁, J₂`. -/
def IsNashEquilibriumOn {D₁ D₂ : Type*} (J₁ J₂ : D₁ → D₂ → ℝ)
    (S₁ : Set D₁) (S₂ : Set D₂) (p : D₁ × D₂) : Prop :=
  p.1 ∈ S₁ ∧ p.2 ∈ S₂ ∧ (∀ u ∈ S₁, J₁ p.1 p.2 ≤ J₁ u p.2) ∧ (∀ v ∈ S₂, J₂ p.1 p.2 ≤ J₂ p.1 v)

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsNashEquilibriumOn`. -/
lemma isNashEquilibriumOn_def {D₁ D₂ : Type*} (J₁ J₂ : D₁ → D₂ → ℝ)
    (S₁ : Set D₁) (S₂ : Set D₂) (p : D₁ × D₂) :
    IsNashEquilibriumOn J₁ J₂ S₁ S₂ p =
      (p.1 ∈ S₁ ∧ p.2 ∈ S₂ ∧ (∀ u ∈ S₁, J₁ p.1 p.2 ≤ J₁ u p.2) ∧
        (∀ v ∈ S₂, J₂ p.1 p.2 ≤ J₂ p.1 v)) := rfl

/-- Definitional characterization of `Papers.«arxiv-2407.21131».IsNashEquilibriumOn`. -/
@[simp, grind =] lemma isNashEquilibriumOn_iff {D₁ D₂ : Type*} (J₁ J₂ : D₁ → D₂ → ℝ)
    (S₁ : Set D₁) (S₂ : Set D₂) (p : D₁ × D₂) :
    IsNashEquilibriumOn J₁ J₂ S₁ S₂ p ↔
      p.1 ∈ S₁ ∧ p.2 ∈ S₂ ∧ (∀ u ∈ S₁, J₁ p.1 p.2 ≤ J₁ u p.2) ∧
        (∀ v ∈ S₂, J₂ p.1 p.2 ≤ J₂ p.1 v) := Iff.rfl

/-- Global Nash equilibrium for cost functionals `J₁, J₂ : D₁ → D₂ → ℝ`. -/
def IsNashEquilibrium {D₁ D₂ : Type*} (J₁ J₂ : D₁ → D₂ → ℝ) (p : D₁ × D₂) : Prop :=
  (∀ u : D₁, J₁ p.1 p.2 ≤ J₁ u p.2) ∧ (∀ v : D₂, J₂ p.1 p.2 ≤ J₂ p.1 v)

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsNashEquilibrium`. -/
lemma isNashEquilibrium_def {D₁ D₂ : Type*} (J₁ J₂ : D₁ → D₂ → ℝ) (p : D₁ × D₂) :
    IsNashEquilibrium J₁ J₂ p =
      ((∀ u : D₁, J₁ p.1 p.2 ≤ J₁ u p.2) ∧ (∀ v : D₂, J₂ p.1 p.2 ≤ J₂ p.1 v)) := rfl

/-- Definitional characterization of `Papers.«arxiv-2407.21131».IsNashEquilibrium`. -/
@[simp, grind =] lemma isNashEquilibrium_iff {D₁ D₂ : Type*} (J₁ J₂ : D₁ → D₂ → ℝ)
    (p : D₁ × D₂) :
    IsNashEquilibrium J₁ J₂ p ↔
      (∀ u : D₁, J₁ p.1 p.2 ≤ J₁ u p.2) ∧ (∀ v : D₂, J₂ p.1 p.2 ≤ J₂ p.1 v) := Iff.rfl

/-- Equivalence between `IsNashEquilibrium` and `IsNashEquilibriumOn` over `Set.univ`. -/
theorem isNashEquilibrium_iff_on_univ {D₁ D₂ : Type*} (J₁ J₂ : D₁ → D₂ → ℝ) (p : D₁ × D₂) :
    IsNashEquilibrium J₁ J₂ p ↔ IsNashEquilibriumOn J₁ J₂ Set.univ Set.univ p := by
  simp only [isNashEquilibrium_iff, isNashEquilibriumOn_iff, Set.mem_univ, true_and, true_implies]

/-- Set of minimizers `s₁(y)` of `J₁(·, y)` on `S₁`. -/
def nashBestResponse₁ {D₁ D₂ : Type*} (J₁ : D₁ → D₂ → ℝ) (S₁ : Set D₁) (y : D₂) : Set D₁ :=
  {x ∈ S₁ | ∀ u ∈ S₁, J₁ x y ≤ J₁ u y}

/-- Definitional equation for `Papers.«arxiv-2407.21131».nashBestResponse₁`. -/
lemma nashBestResponse₁_def {D₁ D₂ : Type*} (J₁ : D₁ → D₂ → ℝ) (S₁ : Set D₁) (y : D₂) :
    nashBestResponse₁ J₁ S₁ y = {x ∈ S₁ | ∀ u ∈ S₁, J₁ x y ≤ J₁ u y} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».nashBestResponse₁`. -/
@[simp, grind =] lemma mem_nashBestResponse₁_iff {D₁ D₂ : Type*} (J₁ : D₁ → D₂ → ℝ)
    (S₁ : Set D₁) (y : D₂) (x : D₁) :
    x ∈ nashBestResponse₁ J₁ S₁ y ↔ x ∈ S₁ ∧ ∀ u ∈ S₁, J₁ x y ≤ J₁ u y := Iff.rfl

/-- Set of minimizers `s₂(x)` of `J₂(x, ·)` on `S₂`. -/
def nashBestResponse₂ {D₁ D₂ : Type*} (J₂ : D₁ → D₂ → ℝ) (S₂ : Set D₂) (x : D₁) : Set D₂ :=
  {y ∈ S₂ | ∀ v ∈ S₂, J₂ x y ≤ J₂ x v}

/-- Definitional equation for `Papers.«arxiv-2407.21131».nashBestResponse₂`. -/
lemma nashBestResponse₂_def {D₁ D₂ : Type*} (J₂ : D₁ → D₂ → ℝ) (S₂ : Set D₂) (x : D₁) :
    nashBestResponse₂ J₂ S₂ x = {y ∈ S₂ | ∀ v ∈ S₂, J₂ x y ≤ J₂ x v} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».nashBestResponse₂`. -/
@[simp, grind =] lemma mem_nashBestResponse₂_iff {D₁ D₂ : Type*} (J₂ : D₁ → D₂ → ℝ)
    (S₂ : Set D₂) (x : D₁) (y : D₂) :
    y ∈ nashBestResponse₂ J₂ S₂ x ↔ y ∈ S₂ ∧ ∀ v ∈ S₂, J₂ x y ≤ J₂ x v := Iff.rfl

/-- Fixed-point inclusion `(x, y) ∈ (s₁(y), s₂(x))` characterizes `IsNashEquilibriumOn`. -/
theorem mem_nashBestResponse_iff_isNashEquilibriumOn {D₁ D₂ : Type*} (J₁ J₂ : D₁ → D₂ → ℝ)
    (S₁ : Set D₁) (S₂ : Set D₂) (p : D₁ × D₂) :
    p.1 ∈ nashBestResponse₁ J₁ S₁ p.2 ∧ p.2 ∈ nashBestResponse₂ J₂ S₂ p.1 ↔
      IsNashEquilibriumOn J₁ J₂ S₁ S₂ p := by
  simp only [mem_nashBestResponse₁_iff, mem_nashBestResponse₂_iff, isNashEquilibriumOn_iff]
  tauto

/-- Minimization controllability domain `C₁` of pairs `(x, y)` where `x` minimizes `J₁(·, y)` on
`S₁`. -/
def nashMinSet₁ {D₁ D₂ : Type*} (J₁ : D₁ → D₂ → ℝ) (S₁ : Set D₁) : Set (D₁ × D₂) :=
  {p : D₁ × D₂ | p.1 ∈ S₁ ∧ ∀ u ∈ S₁, J₁ p.1 p.2 ≤ J₁ u p.2}

/-- Definitional equation for `Papers.«arxiv-2407.21131».nashMinSet₁`. -/
lemma nashMinSet₁_def {D₁ D₂ : Type*} (J₁ : D₁ → D₂ → ℝ) (S₁ : Set D₁) :
    nashMinSet₁ J₁ S₁ = {p : D₁ × D₂ | p.1 ∈ S₁ ∧ ∀ u ∈ S₁, J₁ p.1 p.2 ≤ J₁ u p.2} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».nashMinSet₁`. -/
@[simp, grind =] lemma mem_nashMinSet₁_iff {D₁ D₂ : Type*} (J₁ : D₁ → D₂ → ℝ)
    (S₁ : Set D₁) (p : D₁ × D₂) :
    p ∈ nashMinSet₁ J₁ S₁ ↔ p.1 ∈ S₁ ∧ ∀ u ∈ S₁, J₁ p.1 p.2 ≤ J₁ u p.2 := Iff.rfl

/-- Minimization controllability domain `C₂` of pairs `(y, x)` where `y` minimizes `J₂(x, ·)` on
`S₂`. -/
def nashMinSet₂ {D₁ D₂ : Type*} (J₂ : D₁ → D₂ → ℝ) (S₂ : Set D₂) : Set (D₂ × D₁) :=
  {q : D₂ × D₁ | q.1 ∈ S₂ ∧ ∀ v ∈ S₂, J₂ q.2 q.1 ≤ J₂ q.2 v}

/-- Definitional equation for `Papers.«arxiv-2407.21131».nashMinSet₂`. -/
lemma nashMinSet₂_def {D₁ D₂ : Type*} (J₂ : D₁ → D₂ → ℝ) (S₂ : Set D₂) :
    nashMinSet₂ J₂ S₂ = {q : D₂ × D₁ | q.1 ∈ S₂ ∧ ∀ v ∈ S₂, J₂ q.2 q.1 ≤ J₂ q.2 v} := rfl

/-- Membership characterization for `Papers.«arxiv-2407.21131».nashMinSet₂`. -/
@[simp, grind =] lemma mem_nashMinSet₂_iff {D₁ D₂ : Type*} (J₂ : D₁ → D₂ → ℝ)
    (S₂ : Set D₂) (q : D₂ × D₁) :
    q ∈ nashMinSet₂ J₂ S₂ ↔ q.1 ∈ S₂ ∧ ∀ v ∈ S₂, J₂ q.2 q.1 ≤ J₂ q.2 v := Iff.rfl

section DifferentiableNash

variable {D₁ D₂ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]

/-- First partial Fréchet-derivative operator for a functional `J₁ : D₁ → D₂ → ℝ`, embedded into
the product space `(D₁ →L[ℝ] ℝ) × (D₂ →L[ℝ] ℝ)`. -/
noncomputable def nashPartialOp₁ (J₁ : D₁ → D₂ → ℝ) (x : D₁) (y : D₂) :
    (D₁ →L[ℝ] ℝ) × (D₂ →L[ℝ] ℝ) :=
  (fderiv ℝ (fun u ↦ J₁ u y) x, 0)

/-- Definitional equation for `Papers.«arxiv-2407.21131».nashPartialOp₁`. -/
lemma nashPartialOp₁_def (J₁ : D₁ → D₂ → ℝ) (x : D₁) (y : D₂) :
    nashPartialOp₁ J₁ x y = (fderiv ℝ (fun u ↦ J₁ u y) x, 0) := rfl

/-- Definitional evaluation of `Papers.«arxiv-2407.21131».nashPartialOp₁`. -/
@[simp, grind =] lemma nashPartialOp₁_apply (J₁ : D₁ → D₂ → ℝ) (x : D₁) (y : D₂) :
    nashPartialOp₁ J₁ x y = (fderiv ℝ (fun u ↦ J₁ u y) x, 0) := rfl

/-- Second partial Fréchet-derivative operator for a functional `J₂ : D₁ → D₂ → ℝ`, embedded into
the product space `(D₁ →L[ℝ] ℝ) × (D₂ →L[ℝ] ℝ)`. -/
noncomputable def nashPartialOp₂ (J₂ : D₁ → D₂ → ℝ) (x : D₁) (y : D₂) :
    (D₁ →L[ℝ] ℝ) × (D₂ →L[ℝ] ℝ) :=
  (0, fderiv ℝ (fun v ↦ J₂ x v) y)

/-- Definitional equation for `Papers.«arxiv-2407.21131».nashPartialOp₂`. -/
lemma nashPartialOp₂_def (J₂ : D₁ → D₂ → ℝ) (x : D₁) (y : D₂) :
    nashPartialOp₂ J₂ x y = (0, fderiv ℝ (fun v ↦ J₂ x v) y) := rfl

/-- Definitional evaluation of `Papers.«arxiv-2407.21131».nashPartialOp₂`. -/
@[simp, grind =] lemma nashPartialOp₂_apply (J₂ : D₁ → D₂ → ℝ) (x : D₁) (y : D₂) :
    nashPartialOp₂ J₂ x y = (0, fderiv ℝ (fun v ↦ J₂ x v) y) := rfl

/-- First-order optimality conditions at a differentiable global Nash equilibrium: both partial
Fréchet derivatives vanish at `p`. -/
theorem fderiv_eq_zero_of_isNashEquilibrium {J₁ J₂ : D₁ → D₂ → ℝ} {p : D₁ × D₂}
    (h : IsNashEquilibrium J₁ J₂ p)
    (hd₁ : DifferentiableAt ℝ (fun u ↦ J₁ u p.2) p.1)
    (hd₂ : DifferentiableAt ℝ (fun v ↦ J₂ p.1 v) p.2) :
    fderiv ℝ (fun u ↦ J₁ u p.2) p.1 = 0 ∧ fderiv ℝ (fun v ↦ J₂ p.1 v) p.2 = 0 := by
  have hmin₁ : IsLocalMin (fun u ↦ J₁ u p.2) p.1 := Filter.Eventually.of_forall h.1
  have hmin₂ : IsLocalMin (fun v ↦ J₂ p.1 v) p.2 := Filter.Eventually.of_forall h.2
  exact ⟨hmin₁.hasFDerivAt_eq_zero hd₁.hasFDerivAt, hmin₂.hasFDerivAt_eq_zero hd₂.hasFDerivAt⟩

/-- A differentiable global Nash equilibrium solves the abstract mutual control problem with
partial-derivative operators and global minimization controllability sets. -/
theorem isAbstractMutualControlSol_of_isNashEquilibrium {J₁ J₂ : D₁ → D₂ → ℝ} {p : D₁ × D₂}
    (h : IsNashEquilibrium J₁ J₂ p)
    (hd₁ : DifferentiableAt ℝ (fun u ↦ J₁ u p.2) p.1)
    (hd₂ : DifferentiableAt ℝ (fun v ↦ J₂ p.1 v) p.2) :
    IsAbstractMutualControlSol (nashPartialOp₁ J₁) (nashPartialOp₂ J₂)
      (nashMinSet₁ J₁ Set.univ) (nashMinSet₂ J₂ Set.univ) p := by
  obtain ⟨hf₁, hf₂⟩ := fderiv_eq_zero_of_isNashEquilibrium h hd₁ hd₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [nashPartialOp₁_apply, hf₁, Prod.mk_zero_zero]
  · simp only [nashPartialOp₂_apply, hf₂, Prod.mk_zero_zero]
  · exact ⟨Set.mem_univ p.1, fun u _ ↦ h.1 u⟩
  · exact ⟨Set.mem_univ p.2, fun v _ ↦ h.2 v⟩

/-- An interior differentiable constrained Nash equilibrium on `S₁ × S₂` solves the abstract
mutual control problem with partial-derivative operators and minimization controllability sets. -/
theorem isAbstractMutualControlSol_of_isNashEquilibriumOn_interior {J₁ J₂ : D₁ → D₂ → ℝ}
    {S₁ : Set D₁} {S₂ : Set D₂} {p : D₁ × D₂} (h : IsNashEquilibriumOn J₁ J₂ S₁ S₂ p)
    (hp₁ : p.1 ∈ interior S₁) (hp₂ : p.2 ∈ interior S₂)
    (hd₁ : DifferentiableAt ℝ (fun u ↦ J₁ u p.2) p.1)
    (hd₂ : DifferentiableAt ℝ (fun v ↦ J₂ p.1 v) p.2) :
    IsAbstractMutualControlSol (nashPartialOp₁ J₁) (nashPartialOp₂ J₂)
      (nashMinSet₁ J₁ S₁) (nashMinSet₂ J₂ S₂) p := by
  have hmin₁ : IsLocalMin (fun u ↦ J₁ u p.2) p.1 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hp₁) h.2.2.1
  have hmin₂ : IsLocalMin (fun v ↦ J₂ p.1 v) p.2 :=
    Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hp₂) h.2.2.2
  have hf₁ : fderiv ℝ (fun u ↦ J₁ u p.2) p.1 = 0 := hmin₁.hasFDerivAt_eq_zero hd₁.hasFDerivAt
  have hf₂ : fderiv ℝ (fun v ↦ J₂ p.1 v) p.2 = 0 := hmin₂.hasFDerivAt_eq_zero hd₂.hasFDerivAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [nashPartialOp₁_apply, hf₁, Prod.mk_zero_zero]
  · simp only [nashPartialOp₂_apply, hf₂, Prod.mk_zero_zero]
  · exact ⟨h.1, h.2.2.1⟩
  · exact ⟨h.2.1, h.2.2.2⟩

end DifferentiableNash

end AbstractMutualControl

section ConvergentToZeroMatrices

open Filter Finset Topology

/-- A finite real square matrix `M` is convergent to zero if `M ^ k → 0` as `k → ∞`. -/
def IsConvergentToZero {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0)

/-- Definitional equation for `Papers.«arxiv-2407.21131».IsConvergentToZero`. -/
lemma isConvergentToZero_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    IsConvergentToZero M = Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) := rfl

/-- Definitional characterization of `Papers.«arxiv-2407.21131».IsConvergentToZero`. -/
@[simp, grind =] lemma isConvergentToZero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    IsConvergentToZero M ↔ Filter.Tendsto (fun k : ℕ ↦ M ^ k) Filter.atTop (nhds 0) := Iff.rfl

/-- Entrywise characterization of `Papers.«arxiv-2407.21131».IsConvergentToZero`. -/
theorem isConvergentToZero_iff_forall_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    IsConvergentToZero M ↔
      ∀ i j : ι, Filter.Tendsto (fun k : ℕ ↦ (M ^ k) i j) Filter.atTop (nhds 0) := by
  rw [isConvergentToZero_iff]
  refine ⟨fun h i j ↦ ?_, fun h ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr (h i)⟩
  have helem : Continuous fun A : Matrix ι ι ℝ ↦ A i j := continuous_id.matrix_elem i j
  simpa only [Function.comp_def, Matrix.zero_apply] using (helem.tendsto 0).comp h

/-- Every matrix on an empty index type is convergent to zero. -/
theorem isConvergentToZero_of_isEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (M : Matrix ι ι ℝ) : IsConvergentToZero M :=
  (isConvergentToZero_iff_forall_tendsto M).mpr fun i ↦ isEmptyElim i

/-- Entrywise nonnegativity is preserved under matrix powers `M ^ k`. -/
theorem pow_apply_nonneg_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : ι) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, zero_le_one]
    · simp only [Matrix.one_apply_ne hij, le_rfl]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM l j)

/-- For an entrywise nonnegative matrix `M`, diagonal powers satisfy `(M i i) ^ k ≤ (M ^ k) i i`. -/
theorem pow_diag_le_pow_apply_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i : ι) :
    (M i i) ^ k ≤ (M ^ k) i i := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_apply_eq, le_rfl]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    have hterm : (M i i) ^ k * M i i ≤ (M ^ k) i i * M i i :=
      mul_le_mul_of_nonneg_right ih (hM i i)
    have hsum : (M ^ k) i i * M i i ≤ ∑ l : ι, (M ^ k) i l * M l i :=
      Finset.single_le_sum (fun l _ ↦ mul_nonneg (pow_apply_nonneg_of_nonneg hM k i l) (hM l i))
        (Finset.mem_univ i)
    exact hterm.trans hsum

/-- Entrywise monotonicity of matrix powers on nonnegative matrices. -/
theorem pow_apply_le_pow_apply_of_nonneg_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    (k : ℕ) (i j : ι) : (A ^ k) i j ≤ (B ^ k) i j := by
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
  induction k generalizing i j with
  | zero => simp only [pow_zero, le_rfl]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul (ih i l) (hAB l j) (hA l j) (pow_apply_nonneg_of_nonneg hB k i l)

/-- Monotone comparison for convergence to zero: if `0 ≤ A ≤ B` entrywise and `B` converges to
zero, then `A` converges to zero. -/
theorem isConvergentToZero_of_nonneg_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    (hB : IsConvergentToZero B) : IsConvergentToZero A := by
  rw [isConvergentToZero_iff_forall_tendsto] at hB ⊢
  intro i j
  exact squeeze_zero (fun k ↦ pow_apply_nonneg_of_nonneg hA k i j)
    (fun k ↦ pow_apply_le_pow_apply_of_nonneg_of_le hA hAB k i j) (hB i j)

private lemma abs_entry_le_l1OpNorm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ M.l1OpNorm := by
  rw [Matrix.l1OpNorm_eq_sup_sum]
  have hi : |M i j| ≤ ∑ r : ι, |M r j| :=
    Finset.single_le_sum (fun r _ ↦ abs_nonneg (M r j)) (Finset.mem_univ i)
  have hcast : (∑ r : ι, |M r j|) = ((∑ r : ι, ‖M r j‖₊ : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  rw [hcast] at hi
  exact hi.trans (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun c : ι ↦ ∑ r : ι, ‖M r c‖₊)
    (Finset.mem_univ j)))

/-- Spectral radius `< 1` implies convergence to zero for any finite real square matrix. -/
theorem isConvergentToZero_of_realSpectralRadius_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hr : A.realSpectralRadius < 1) : IsConvergentToZero A := by
  let p : ℝ := (1 + A.realSpectralRadius) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith [A.realSpectralRadius_nonneg]
  have hp1 : p < 1 := by dsimp only [p]; linarith
  obtain ⟨N₀, _, hN₀⟩ := A.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
    (p := p) (by dsimp only [p]; linarith)
  rw [isConvergentToZero_iff_forall_tendsto]
  intro i j
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
  filter_upwards [eventually_ge_atTop N₀] with k hk
  rw [Real.norm_eq_abs]
  exact (abs_entry_le_l1OpNorm (A ^ k) i j).trans (hN₀ k hk)

/-- For an entrywise nonnegative matrix `A`, convergence to zero implies `A.realSpectralRadius < 1`.
-/
theorem realSpectralRadius_lt_one_of_isConvergentToZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hconv : IsConvergentToZero A) :
    A.realSpectralRadius < 1 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Matrix.realSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact zero_lt_one
  · obtain ⟨r, hr0, hρ, v, _, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hr_eq : A.realSpectralRadius = r := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (A.map Complex.ofReal)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    have hpow_mulVec : ∀ k : ℕ, (A ^ k) *ᵥ v = r ^ k • v := fun k ↦ by
      induction k with
      | zero => simp only [pow_zero, Matrix.one_mulVec, one_smul]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul,
          pow_succ, mul_comm]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hpow_tend : Tendsto (fun k : ℕ ↦ ((A ^ k) *ᵥ v) i₀) atTop (𝓝 0) := by
      have hentries : ∀ j, Tendsto (fun k : ℕ ↦ (A ^ k) i₀ j * v j) atTop (𝓝 0) := fun j ↦ by
        simpa only [zero_mul] using
          (((isConvergentToZero_iff_forall_tendsto A).mp hconv) i₀ j).mul_const (v j)
      have hsum : Tendsto (fun k : ℕ ↦ ∑ j : ι, (A ^ k) i₀ j * v j) atTop (𝓝 0) := by
        refine Finset.cons_induction tendsto_const_nhds (fun j s _ ih ↦ ?_) Finset.univ
        simpa only [Finset.sum_cons, zero_add] using (hentries j).add ih
      simpa only [Matrix.mulVec, dotProduct] using hsum
    have hrk_tend : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ (r ^ k * v i₀) * (v i₀)⁻¹) atTop (𝓝 (0 * (v i₀)⁻¹)) :=
        (hpow_tend.congr fun k ↦ by
          simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun (hpow_mulVec k) i₀).mul_const _
      simpa only [mul_assoc, mul_inv_cancel₀ hi₀, mul_one, zero_mul] using hmul
    rw [hr_eq]
    by_contra hge
    push Not at hge
    have hge1 : ∀ k : ℕ, 1 ≤ r ^ k := fun k ↦ one_le_pow₀ hge
    linarith [ge_of_tendsto' hrk_tend hge1]

/-- Equivalence between convergence to zero and spectral radius `< 1` for entrywise nonnegative
matrices. -/
theorem isConvergentToZero_iff_realSpectralRadius_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsConvergentToZero A ↔ A.realSpectralRadius < 1 :=
  ⟨realSpectralRadius_lt_one_of_isConvergentToZero hA,
    isConvergentToZero_of_realSpectralRadius_lt_one⟩

/-- If `A ≥ 0` entrywise and `A.realSpectralRadius < 1`, then `1 - A` is invertible and `(1 - A)⁻¹`
is entrywise nonnegative. -/
theorem isUnit_one_sub_and_inv_nonneg_of_realSpectralRadius_lt_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hr : A.realSpectralRadius < 1) : IsUnit (1 - A) ∧ ∀ i j, 0 ≤ (1 - A)⁻¹ i j := by
  let p : ℝ := (1 + A.realSpectralRadius) / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith [A.realSpectralRadius_nonneg]
  have hp1 : p < 1 := by dsimp only [p]; linarith
  obtain ⟨N₀, _, hN₀⟩ := A.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
    (p := p) (by dsimp only [p]; linarith)
  have hsum_ij : ∀ i j : ι, Summable (fun k : ℕ ↦ (A ^ k) i j) := fun i j ↦ by
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hp0 hp1) ?_
    filter_upwards [eventually_ge_atTop N₀] with k hk
    rw [Real.norm_eq_abs]
    exact (abs_entry_le_l1OpNorm (A ^ k) i j).trans (hN₀ k hk)
  let U : Matrix ι ι ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, (A ^ k) i j
  have hhasSum : HasSum (fun k : ℕ ↦ A ^ k) U :=
    Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ (hsum_ij i j).hasSum
  have htel : ∀ N : ℕ, (1 - A) * ∑ k ∈ Finset.range N, A ^ k = 1 - A ^ N := fun N ↦ by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hconv : Tendsto (fun N : ℕ ↦ A ^ N) atTop (𝓝 0) :=
    isConvergentToZero_of_realSpectralRadius_lt_one hr
  have hleft : Tendsto (fun N : ℕ ↦ (1 - A) * ∑ k ∈ Finset.range N, A ^ k) atTop
      (𝓝 ((1 - A) * U)) :=
    (continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp
      hhasSum.tendsto_sum_nat
  have hright : Tendsto (fun N : ℕ ↦ (1 : Matrix ι ι ℝ) - A ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hconv
  have hAU : (1 - A) * U = 1 :=
    tendsto_nhds_unique hleft (hright.congr fun N ↦ (htel N).symm)
  have hUA : U * (1 - A) = 1 := mul_eq_one_comm.mp hAU
  have hunit : IsUnit (1 - A) := ⟨⟨1 - A, U, hAU, hUA⟩, rfl⟩
  have hinv_eq : (1 - A)⁻¹ = U := Matrix.inv_eq_right_inv hAU
  refine ⟨hunit, fun i j ↦ ?_⟩
  rw [hinv_eq]
  exact tsum_nonneg fun k ↦ pow_apply_nonneg_of_nonneg hA k i j

/-- If `A ≥ 0` entrywise, `1 - A` is a unit, and `(1 - A)⁻¹ ≥ 0` entrywise, then
`A.realSpectralRadius < 1`. -/
theorem realSpectralRadius_lt_one_of_isUnit_one_sub_of_inv_nonneg {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hunit : IsUnit (1 - A)) (hinv : ∀ i j, 0 ≤ (1 - A)⁻¹ i j) : A.realSpectralRadius < 1 := by
  have hAU : (1 - A) * (1 - A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det (1 - A)).mp hunit)
  exact Matrix.realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hA hAU hinv

/-- Equivalence between `A.realSpectralRadius < 1` and `(IsUnit (1 - A) ∧ 0 ≤ (1 - A)⁻¹)` for
entrywise nonnegative matrices. -/
theorem realSpectralRadius_lt_one_iff_isUnit_one_sub_and_inv_nonneg {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.realSpectralRadius < 1 ↔ IsUnit (1 - A) ∧ ∀ i j, 0 ≤ (1 - A)⁻¹ i j :=
  ⟨isUnit_one_sub_and_inv_nonneg_of_realSpectralRadius_lt_one hA,
    fun h ↦ realSpectralRadius_lt_one_of_isUnit_one_sub_of_inv_nonneg hA h.1 h.2⟩

/-- Equivalence between convergence to zero and `(IsUnit (1 - A) ∧ 0 ≤ (1 - A)⁻¹)` for entrywise
nonnegative matrices. -/
theorem isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsConvergentToZero A ↔ IsUnit (1 - A) ∧ ∀ i j, 0 ≤ (1 - A)⁻¹ i j :=
  (isConvergentToZero_iff_realSpectralRadius_lt_one hA).trans
    (realSpectralRadius_lt_one_iff_isUnit_one_sub_and_inv_nonneg hA)

/-- Three-way characterization of nonnegative matrices convergent to zero: `A ^ k → 0`,
`A.realSpectralRadius < 1`, and `IsUnit (1 - A)` with entrywise nonnegative `(1 - A)⁻¹`. -/
theorem isConvergentToZero_tfae {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    [IsConvergentToZero A, A.realSpectralRadius < 1,
      IsUnit (1 - A) ∧ ∀ i j, 0 ≤ (1 - A)⁻¹ i j].TFAE := by
  tfae_have 1 ↔ 2 := isConvergentToZero_iff_realSpectralRadius_lt_one hA
  tfae_have 2 ↔ 3 := realSpectralRadius_lt_one_iff_isUnit_one_sub_and_inv_nonneg hA
  tfae_finish

/-- Neumann series `∑_{k=0}^\infty A ^ k = (1 - A)⁻¹` for a nonnegative matrix convergent to
zero. -/
theorem hasSum_pow_eq_inv_one_sub_of_isConvergentToZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hconv : IsConvergentToZero A) :
    HasSum (fun k : ℕ ↦ A ^ k) (1 - A)⁻¹ := by
  have hr : A.realSpectralRadius < 1 := realSpectralRadius_lt_one_of_isConvergentToZero hA hconv
  have hunit : IsUnit (1 - A) :=
    (isUnit_one_sub_and_inv_nonneg_of_realSpectralRadius_lt_one hA hr).1
  have hAU : (1 - A) * (1 - A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - A) ((Matrix.isUnit_iff_isUnit_det (1 - A)).mp hunit)
  exact Matrix.hasSum_pow_of_realSpectralRadius_lt_one hr hAU

/-- Explicit inverse formula for an invertible `2 × 2` real matrix. -/
theorem inv_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det ≠ 0) :
    M⁻¹ = (M.det)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => M 1 1
      | 0, 1 => -M 0 1
      | 1, 0 => -M 1 0
      | 1, 1 => M 0 0 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [Matrix.det_fin_two] at hdet ⊢; field_simp; ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
    rw [Matrix.det_fin_two] at hdet ⊢
    calc M 1 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 0 1) +
            M 1 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 0)
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet

/-- Explicit inverse formula for `1 - A` when `A : Matrix (Fin 2) (Fin 2) ℝ` has
`(1 - A).det ≠ 0`. -/
theorem inv_one_sub_fin_two_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : (1 - A).det ≠ 0) :
    (1 - A)⁻¹ = ((1 - A).det)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1 - A 1 1
      | 0, 1 => A 0 1
      | 1, 0 => A 1 0
      | 1, 1 => 1 - A 0 0 := by
  rw [inv_fin_two_eq (1 - A) hdet]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.isValue, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]
  · simp only [Fin.isValue, Matrix.sub_apply, Matrix.one_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, zero_sub, neg_neg, Matrix.of_apply]
  · simp only [Fin.isValue, Matrix.sub_apply, Matrix.one_apply_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, zero_sub, neg_neg, Matrix.of_apply]
  · simp only [Fin.isValue, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]

/-- Determinant expansion for `1 - A` when `A : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem det_one_sub_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 - A).det = 1 - (A 0 0 + A 1 1) + (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true, zero_sub, neg_mul, mul_neg, neg_neg]
  ring

/-- Entrywise nonnegativity of `(1 - A)⁻¹` for a `2 × 2` nonnegative matrix convergent to zero. -/
theorem inv_one_sub_fin_two_nonneg_of_isConvergentToZero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hconv : IsConvergentToZero A) (i j : Fin 2) :
    0 ≤ (1 - A)⁻¹ i j :=
  ((isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hA).mp hconv).2 i j

/-- Explicit `2 × 2` characterization of nonnegative matrices convergent to zero: `A 0 0 < 1`,
`A 1 1 < 1`, and `A 0 0 + A 1 1 < 1 + A 0 0 * A 1 1 - A 0 1 * A 1 0`. -/
theorem isConvergentToZero_fin_two_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsConvergentToZero A ↔
      A 0 0 < 1 ∧ A 1 1 < 1 ∧ A 0 0 + A 1 1 < 1 + A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  constructor
  · intro hconv
    have hdiag_lt_one : ∀ i : Fin 2, A i i < 1 := fun i ↦ by
      have hpow : Tendsto (fun k : ℕ ↦ (A ^ k) i i) atTop (𝓝 0) :=
        ((isConvergentToZero_iff_forall_tendsto A).mp hconv) i i
      have ha_tend : Tendsto (fun k : ℕ ↦ (A i i) ^ k) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ pow_nonneg (hA i i) k)
          (fun k ↦ pow_diag_le_pow_apply_of_nonneg hA k i) hpow
      by_contra hge
      push Not at hge
      have hge1 : ∀ k : ℕ, 1 ≤ (A i i) ^ k := fun k ↦ one_le_pow₀ hge
      linarith [ge_of_tendsto' ha_tend hge1]
    have ha0 : A 0 0 < 1 := hdiag_lt_one 0
    have ha1 : A 1 1 < 1 := hdiag_lt_one 1
    obtain ⟨hunit, hinv⟩ := (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hA).mp hconv
    have hdet_ne : (1 - A).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (1 - A)).mp hunit).ne_zero
    have hinv00 : (1 - A)⁻¹ 0 0 = ((1 - A).det)⁻¹ * (1 - A 1 1) := by
      rw [inv_one_sub_fin_two_eq A hdet_ne]
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have h00_nn : 0 ≤ ((1 - A).det)⁻¹ * (1 - A 1 1) := hinv00 ▸ hinv 0 0
    have h1a1_pos : 0 < 1 - A 1 1 := sub_pos.mpr ha1
    have hdet_pos : 0 < (1 - A).det := by
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · have : ((1 - A).det)⁻¹ * (1 - A 1 1) < 0 :=
          mul_neg_of_neg_of_pos (inv_lt_zero.mpr hneg) h1a1_pos
        linarith
      · exact hpos
    rw [det_one_sub_fin_two] at hdet_pos
    exact ⟨ha0, ha1, by linarith⟩
  · rintro ⟨ha0, ha1, hdet⟩
    have hdet_pos : 0 < (1 - A).det := by rw [det_one_sub_fin_two]; linarith
    have hunit : IsUnit (1 - A) :=
      (Matrix.isUnit_iff_isUnit_det (1 - A)).mpr (isUnit_iff_ne_zero.mpr hdet_pos.ne')
    have hinv : ∀ i j : Fin 2, 0 ≤ (1 - A)⁻¹ i j := fun i j ↦ by
      rw [inv_one_sub_fin_two_eq A hdet_pos.ne']
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      · exact mul_nonneg (inv_nonneg.mpr hdet_pos.le) (by linarith)
      · exact mul_nonneg (inv_nonneg.mpr hdet_pos.le) (hA 0 1)
      · exact mul_nonneg (inv_nonneg.mpr hdet_pos.le) (hA 1 0)
      · exact mul_nonneg (inv_nonneg.mpr hdet_pos.le) (by linarith)
    exact (isConvergentToZero_iff_isUnit_one_sub_and_inv_nonneg hA).mpr ⟨hunit, hinv⟩

/-- Explicit `2 × 2` characterization of `A.realSpectralRadius < 1` for entrywise nonnegative
matrices. -/
theorem realSpectralRadius_lt_one_fin_two_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    A.realSpectralRadius < 1 ↔
      A 0 0 < 1 ∧ A 1 1 < 1 ∧ A 0 0 + A 1 1 < 1 + A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  (isConvergentToZero_iff_realSpectralRadius_lt_one hA).symm.trans
    (isConvergentToZero_fin_two_iff hA)

end ConvergentToZeroMatrices

section PerovFixedPoint

open Filter Finset Topology

private lemma mulVec_mono_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {u v : ι → ℝ} (huv : u ≤ v) : M *ᵥ u ≤ M *ᵥ v := fun i ↦
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hM i j)

private lemma dist_iterate_le_pow_mulVec {X₁ X₂ : Type*} [MetricSpace X₁] [MetricSpace X₂]
    (N₁ : X₁ × X₂ → X₁) (N₂ : X₁ × X₂ → X₂) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ i j, 0 ≤ M i j)
    (hLip : ∀ p q : X₁ × X₂,
      ![dist (N₁ p) (N₁ q), dist (N₂ p) (N₂ q)] ≤ M *ᵥ ![dist p.1 q.1, dist p.2 q.2])
    (k : ℕ) (p q : X₁ × X₂) :
    ![dist ((fun r ↦ (N₁ r, N₂ r))^[k] p).1 ((fun r ↦ (N₁ r, N₂ r))^[k] q).1,
      dist ((fun r ↦ (N₁ r, N₂ r))^[k] p).2 ((fun r ↦ (N₁ r, N₂ r))^[k] q).2] ≤
      (M ^ k) *ᵥ ![dist p.1 q.1, dist p.2 q.2] := by
  let N : X₁ × X₂ → X₁ × X₂ := fun r ↦ (N₁ r, N₂ r)
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, Matrix.one_mulVec, le_rfl]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ',
      ← Matrix.mulVec_mulVec]
    exact (hLip (N^[k] p) (N^[k] q)).trans (mulVec_mono_nonneg hM ih)

/-- **Perov's fixed-point theorem**: on complete nonempty metric spaces `X₁, X₂`, if
`N₁ : X₁ × X₂ → X₁` and `N₂ : X₁ × X₂ → X₂` satisfy the vector Lipschitz contraction bound with
respect to an entrywise nonnegative `2 × 2` matrix `M` of spectral radius `< 1`, then `(N₁, N₂)`
admits a unique fixed point. -/
theorem perov_fixed_point {X₁ X₂ : Type*} [MetricSpace X₁] [CompleteSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompleteSpace X₂] [Nonempty X₂]
    (N₁ : X₁ × X₂ → X₁) (N₂ : X₁ × X₂ → X₂) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_rho : M.realSpectralRadius < 1)
    (hLip : ∀ p q : X₁ × X₂,
      ![dist (N₁ p) (N₁ q), dist (N₂ p) (N₂ q)] ≤ M *ᵥ ![dist p.1 q.1, dist p.2 q.2]) :
    ∃! p : X₁ × X₂, p = (N₁ p, N₂ p) := by
  let N : X₁ × X₂ → X₁ × X₂ := fun r ↦ (N₁ r, N₂ r)
  let p₀ : X₁ × X₂ := (Classical.arbitrary X₁, Classical.arbitrary X₂)
  let seq : ℕ → X₁ × X₂ := fun k ↦ N^[k] p₀
  let c : ℝ := PaperLib.Matrix.vecL1Norm ![dist p₀.1 (N p₀).1, dist p₀.2 (N p₀).2]
  let ρ : ℝ := (1 + M.realSpectralRadius) / 2
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [M.realSpectralRadius_nonneg]
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  obtain ⟨K₀, _, hK₀⟩ := M.exists_l1OpNorm_pow_le_of_realSpectralRadius_lt
    (p := ρ) (by dsimp only [ρ]; linarith)
  have hdist_step : ∀ k : ℕ, K₀ ≤ k → dist (seq k) (seq (k + 1)) ≤ c * ρ ^ k := fun k hk ↦ by
    have hvec := dist_iterate_le_pow_mulVec N₁ N₂ M hM_nonneg hLip k p₀ (N p₀)
    have h1 : seq (k + 1) = N^[k] (N p₀) := Function.iterate_succ_apply N k p₀
    have hle_vec : ∀ i : Fin 2,
        ((M ^ k) *ᵥ ![dist p₀.1 (N p₀).1, dist p₀.2 (N p₀).2]) i ≤ c * ρ ^ k := fun i ↦ by
      have hi_le_abs : ((M ^ k) *ᵥ ![dist p₀.1 (N p₀).1, dist p₀.2 (N p₀).2]) i ≤
          PaperLib.Matrix.vecL1Norm ((M ^ k) *ᵥ ![dist p₀.1 (N p₀).1, dist p₀.2 (N p₀).2]) := by
        rw [Matrix.vecL1Norm_apply]
        exact (le_abs_self _).trans
          (Finset.single_le_sum
            (f := fun j ↦ |((M ^ k) *ᵥ ![dist p₀.1 (N p₀).1, dist p₀.2 (N p₀).2]) j|)
            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
      have hnorm := Matrix.vecL1Norm_mulVec_le (M ^ k) ![dist p₀.1 (N p₀).1, dist p₀.2 (N p₀).2]
      have hc0 : 0 ≤ c := by
        dsimp only [c]; rw [Matrix.vecL1Norm_apply]; exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      have hmul : (M ^ k).l1OpNorm * c ≤ ρ ^ k * c :=
        mul_le_mul_of_nonneg_right (hK₀ k hk) hc0
      linarith [hi_le_abs, hnorm, hmul]
    rw [Prod.dist_eq, h1]
    exact max_le ((hvec 0).trans (hle_vec 0)) ((hvec 1).trans (hle_vec 1))
  have hsumm : Summable (fun k : ℕ ↦ dist (seq k) (seq (k + 1))) := by
    have hc_summ : Summable (fun k : ℕ ↦ c * ρ ^ k) :=
      (summable_geometric_of_lt_one hρ0 hρ1).mul_left c
    refine Summable.of_norm_bounded_eventually_nat hc_summ ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    rw [Real.norm_of_nonneg dist_nonneg]
    exact hdist_step k hk
  have hcauchy : CauchySeq seq := cauchySeq_of_summable_dist hsumm
  obtain ⟨pstar, hpstar⟩ := CompleteSpace.complete hcauchy
  have hN_cont : Continuous N := by
    let L : ℝ≥0 := ⟨max (M 0 0 + M 0 1) (M 1 0 + M 1 1),
      le_max_of_le_left (add_nonneg (hM_nonneg 0 0) (hM_nonneg 0 1))⟩
    refine LipschitzWith.continuous (K := L) (LipschitzWith.of_dist_le_mul fun a b ↦ ?_)
    have ha := hLip a b
    have h0 : dist (N₁ a) (N₁ b) ≤ M 0 0 * dist a.1 b.1 + M 0 1 * dist a.2 b.2 := by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] using ha 0
    have h1 : dist (N₂ a) (N₂ b) ≤ M 1 0 * dist a.1 b.1 + M 1 1 * dist a.2 b.2 := by
      simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] using ha 1
    have hd1 : dist a.1 b.1 ≤ dist a b := le_max_left _ _
    have hd2 : dist a.2 b.2 ≤ dist a b := le_max_right _ _
    have hL0 : M 0 0 * dist a.1 b.1 + M 0 1 * dist a.2 b.2 ≤ (L : ℝ) * dist a b := by
      have hadd : M 0 0 * dist a.1 b.1 + M 0 1 * dist a.2 b.2 ≤
          (M 0 0 + M 0 1) * dist a b := by
        nlinarith [hM_nonneg 0 0, hM_nonneg 0 1]
      exact hadd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    have hL1 : M 1 0 * dist a.1 b.1 + M 1 1 * dist a.2 b.2 ≤ (L : ℝ) * dist a b := by
      have hadd : M 1 0 * dist a.1 b.1 + M 1 1 * dist a.2 b.2 ≤
          (M 1 0 + M 1 1) * dist a b := by
        nlinarith [hM_nonneg 1 0, hM_nonneg 1 1]
      exact hadd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    rw [Prod.dist_eq]
    exact max_le (h0.trans hL0) (h1.trans hL1)
  have hfix : pstar = N pstar := by
    have hshift : Tendsto (fun k : ℕ ↦ seq (k + 1)) atTop (𝓝 pstar) :=
      Filter.Tendsto.comp hpstar (tendsto_add_atTop_nat 1)
    have hNseq : Tendsto (fun k : ℕ ↦ N (seq k)) atTop (𝓝 (N pstar)) :=
      hN_cont.continuousAt.tendsto.comp hpstar
    exact tendsto_nhds_unique hshift
      (hNseq.congr fun k ↦ (Function.iterate_succ_apply' N k p₀).symm)
  refine ⟨pstar, hfix, fun q hq ↦ ?_⟩
  have hiter_eq : ∀ k : ℕ, N^[k] q = q := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [N]; rw [Function.iterate_succ_apply', ih, ← hq]
  have hiter_p : ∀ k : ℕ, N^[k] pstar = pstar := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [N]
      rw [Function.iterate_succ_apply', ih]
      exact hfix.symm
  have hbound : ∀ (i : Fin 2) (k : ℕ),
      ![dist q.1 pstar.1, dist q.2 pstar.2] i ≤
        ((M ^ k) *ᵥ ![dist q.1 pstar.1, dist q.2 pstar.2]) i := fun i k ↦ by
    have hdk := dist_iterate_le_pow_mulVec N₁ N₂ M hM_nonneg hLip k q pstar i
    simpa only [N, hiter_eq k, hiter_p k] using hdk
  have hconv : IsConvergentToZero M := isConvergentToZero_of_realSpectralRadius_lt_one hM_rho
  have htend_mul : ∀ i : Fin 2,
      Tendsto (fun k : ℕ ↦ ((M ^ k) *ᵥ ![dist q.1 pstar.1, dist q.2 pstar.2]) i)
        atTop (𝓝 0) := fun i ↦ by
    have hsum : ∀ j : Fin 2,
        Tendsto (fun k : ℕ ↦ (M ^ k) i j * ![dist q.1 pstar.1, dist q.2 pstar.2] j)
          atTop (𝓝 0) := fun j ↦ by
      simpa only [zero_mul] using
        (((isConvergentToZero_iff_forall_tendsto M).mp hconv) i j).mul_const _
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_zero] using
      (hsum 0).add (hsum 1)
  have hd0 : dist q.1 pstar.1 = 0 :=
    le_antisymm (ge_of_tendsto (htend_mul 0) (Eventually.of_forall (hbound 0))) dist_nonneg
  have hd1 : dist q.2 pstar.2 = 0 :=
    le_antisymm (ge_of_tendsto (htend_mul 1) (Eventually.of_forall (hbound 1))) dist_nonneg
  exact Prod.ext (dist_eq_zero.mp hd0) (dist_eq_zero.mp hd1)

/-- **Perov's fixed-point theorem** phrased using `IsConvergentToZero M`. -/
theorem perov_fixed_point_of_isConvergentToZero {X₁ X₂ : Type*}
    [MetricSpace X₁] [CompleteSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompleteSpace X₂] [Nonempty X₂]
    (N₁ : X₁ × X₂ → X₁) (N₂ : X₁ × X₂ → X₂) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_conv : IsConvergentToZero M)
    (hLip : ∀ p q : X₁ × X₂,
      ![dist (N₁ p) (N₁ q), dist (N₂ p) (N₂ q)] ≤ M *ᵥ ![dist p.1 q.1, dist p.2 q.2]) :
    ∃! p : X₁ × X₂, p = (N₁ p, N₂ p) :=
  perov_fixed_point N₁ N₂ M hM_nonneg
    (realSpectralRadius_lt_one_of_isConvergentToZero hM_nonneg hM_conv) hLip

/-- **Perov's fixed-point theorem** with unpacked componentwise Lipschitz inequalities. -/
theorem perov_fixed_point_of_componentwise {X₁ X₂ : Type*}
    [MetricSpace X₁] [CompleteSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompleteSpace X₂] [Nonempty X₂]
    (N₁ : X₁ × X₂ → X₁) (N₂ : X₁ × X₂ → X₂) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_rho : M.realSpectralRadius < 1)
    (hLip₁ : ∀ x u : X₁, ∀ y v : X₂,
      dist (N₁ (x, y)) (N₁ (u, v)) ≤ M 0 0 * dist x u + M 0 1 * dist y v)
    (hLip₂ : ∀ x u : X₁, ∀ y v : X₂,
      dist (N₂ (x, y)) (N₂ (u, v)) ≤ M 1 0 * dist x u + M 1 1 * dist y v) :
    ∃! p : X₁ × X₂, p = (N₁ p, N₂ p) := by
  refine perov_fixed_point N₁ N₂ M hM_nonneg hM_rho fun p q ↦ ?_
  rw [Pi.le_def, Fin.forall_fin_two]
  constructor
  · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hLip₁ p.1 q.1 p.2 q.2
  · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hLip₂ p.1 q.1 p.2 q.2

/-- **Perov's fixed-point theorem** with unpacked componentwise Lipschitz inequalities and
`IsConvergentToZero M`. -/
theorem perov_fixed_point_of_componentwise_of_isConvergentToZero {X₁ X₂ : Type*}
    [MetricSpace X₁] [CompleteSpace X₁] [Nonempty X₁]
    [MetricSpace X₂] [CompleteSpace X₂] [Nonempty X₂]
    (N₁ : X₁ × X₂ → X₁) (N₂ : X₁ × X₂ → X₂) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_conv : IsConvergentToZero M)
    (hLip₁ : ∀ x u : X₁, ∀ y v : X₂,
      dist (N₁ (x, y)) (N₁ (u, v)) ≤ M 0 0 * dist x u + M 0 1 * dist y v)
    (hLip₂ : ∀ x u : X₁, ∀ y v : X₂,
      dist (N₂ (x, y)) (N₂ (u, v)) ≤ M 1 0 * dist x u + M 1 1 * dist y v) :
    ∃! p : X₁ × X₂, p = (N₁ p, N₂ p) :=
  perov_fixed_point_of_componentwise N₁ N₂ M hM_nonneg
    (realSpectralRadius_lt_one_of_isConvergentToZero hM_nonneg hM_conv) hLip₁ hLip₂

end PerovFixedPoint

section AvramescuFixedPoint

open Filter Topology

/-- **Avramescu's fixed-point theorem**: if `D₁` is a nonempty closed convex subset of a real
normed space `Y`, `D₂` is a nonempty complete metric space, `N₁ : D₁ × D₂ → D₁` and
`N₂ : D₁ × D₂ → D₂` are continuous, `N₁(D₁ × D₂)` is relatively compact in `Y`, and
`y ↦ N₂(x, y)` is a uniform `L`-contraction with `L ∈ [0, 1)`, then `(N₁, N₂)` has a fixed point
in `D₁ × D₂`. -/
theorem avramescu_fixed_point {Y D₂ : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D₁ : Set Y} (hD₁_closed : IsClosed D₁) (hD₁_conv : Convex ℝ D₁) (hD₁_ne : D₁.Nonempty)
    [MetricSpace D₂] [CompleteSpace D₂] [Nonempty D₂]
    (N₁ : D₁ × D₂ → D₁) (N₂ : D₁ × D₂ → D₂)
    (hN₁_cont : Continuous N₁) (hN₂_cont : Continuous N₂)
    (hN₁_comp : IsCompact (closure (Subtype.val '' Set.range N₁)))
    {L : ℝ} (hL : L ∈ Set.Ico (0 : ℝ) 1)
    (hN₂_contr : ∀ (x : D₁) (y y' : D₂), dist (N₂ (x, y)) (N₂ (x, y')) ≤ L * dist y y') :
    ∃ p : D₁ × D₂, N₁ p = p.1 ∧ N₂ p = p.2 := by
  let K : NNReal := ⟨L, hL.1⟩
  have hK_lt : K < 1 := NNReal.coe_lt_one.mp hL.2
  have hg : ∀ x : D₁, ContractingWith K (fun y : D₂ ↦ N₂ (x, y)) := fun x ↦
    ⟨hK_lt, LipschitzWith.of_dist_le_mul fun y y' ↦ hN₂_contr x y y'⟩
  let φ : D₁ → D₂ := fun x ↦ (hg x).fixedPoint (fun y : D₂ ↦ N₂ (x, y))
  have hφ_fix : ∀ x : D₁, N₂ (x, φ x) = φ x := fun x ↦ (hg x).fixedPoint_isFixedPt
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hbound : ∀ x : D₁,
        dist (φ x) (φ x₀) ≤ dist (N₂ (x₀, φ x₀)) (N₂ (x, φ x₀)) / (1 - L) := fun x ↦ by
      rw [dist_comm]
      have hdist := (hg x).dist_le_of_fixedPoint (φ x₀) ((hg x).fixedPoint_isFixedPt)
      have hKL : (K : ℝ) = L := rfl
      simpa only [φ, hφ_fix x₀, hKL] using hdist
    have hslice : Continuous (fun x : D₁ ↦ N₂ (x, φ x₀)) :=
      hN₂_cont.comp (continuous_id.prodMk continuous_const)
    have htend0 : Tendsto (fun x : D₁ ↦ dist (N₂ (x₀, φ x₀)) (N₂ (x, φ x₀)) / (1 - L))
        (𝓝 x₀) (𝓝 0) := by
      have hdist0 : Tendsto (fun x : D₁ ↦ dist (N₂ (x₀, φ x₀)) (N₂ (x, φ x₀))) (𝓝 x₀) (𝓝 0) := by
        simpa only [dist_self] using
          ((continuous_const : Continuous fun _ : D₁ ↦ N₂ (x₀, φ x₀)).dist hslice).tendsto x₀
      simpa only [zero_div] using hdist0.div_const (1 - L)
    exact squeeze_zero (fun _ ↦ dist_nonneg) hbound htend0
  let F : C(D₁, D₁) := ⟨fun x ↦ N₁ (x, φ x), hN₁_cont.comp (continuous_id.prodMk hφ_cont)⟩
  have hF_sub : (Set.range fun x : D₁ ↦ (F x : Y)) ⊆ Subtype.val '' Set.range N₁ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨F x, ⟨(x, φ x), rfl⟩, rfl⟩
  have hF_comp : IsCompact (closure (Set.range fun x : D₁ ↦ (F x : Y))) :=
    hN₁_comp.of_isClosed_subset isClosed_closure (closure_mono hF_sub)
  obtain ⟨x, hx⟩ := TauCeti.schauderFixedPoint_closedConvex hD₁_closed hD₁_conv hD₁_ne F hF_comp
  exact ⟨(x, φ x), hx.eq, hφ_fix x⟩

/-- Partial uniqueness in the second component `D₂` under a strict contraction bound in `y`. -/
theorem avramescu_partial_unique {D₁ D₂ : Type*} [MetricSpace D₂] (N₂ : D₁ × D₂ → D₂)
    {L : ℝ} (hL : L < 1) (x : D₁)
    (hN₂_contr : ∀ y y' : D₂, dist (N₂ (x, y)) (N₂ (x, y')) ≤ L * dist y y')
    {y y' : D₂} (hy : N₂ (x, y) = y) (hy' : N₂ (x, y') = y') : y = y' := by
  have hdist : dist y y' ≤ L * dist y y' := by
    calc dist y y' = dist (N₂ (x, y)) (N₂ (x, y')) := by rw [hy, hy']
      _ ≤ L * dist y y' := hN₂_contr y y'
  have hle0 : (1 - L) * dist y y' ≤ 0 := by linarith
  have hpos : 0 < 1 - L := sub_pos.mpr hL
  have hzero : dist y y' ≤ 0 := nonpos_of_mul_nonpos_right hle0 hpos
  exact dist_eq_zero.mp (le_antisymm hzero dist_nonneg)

end AvramescuFixedPoint

section Benchmarks

/-- Concrete non-degenerate coupled `2 × 2` nonnegative matrix with spectral radius `< 1`. -/
noncomputable def coupledPositiveMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 4
    | 1, 0 => 1 / 3
    | 1, 1 => 1 / 2

/-- Definitional equation for `Papers.«arxiv-2407.21131».coupledPositiveMatrix`. -/
lemma coupledPositiveMatrix_def :
    coupledPositiveMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1 / 2
        | 0, 1 => 1 / 4
        | 1, 0 => 1 / 3
        | 1, 1 => 1 / 2 := rfl

@[simp, grind =] lemma coupledPositiveMatrix_zero_zero :
    coupledPositiveMatrix 0 0 = 1 / 2 := rfl

@[simp, grind =] lemma coupledPositiveMatrix_zero_one :
    coupledPositiveMatrix 0 1 = 1 / 4 := rfl

@[simp, grind =] lemma coupledPositiveMatrix_one_zero :
    coupledPositiveMatrix 1 0 = 1 / 3 := rfl

@[simp, grind =] lemma coupledPositiveMatrix_one_one :
    coupledPositiveMatrix 1 1 = 1 / 2 := rfl

/-- Entrywise nonnegativity of `Papers.«arxiv-2407.21131».coupledPositiveMatrix`. -/
theorem coupledPositiveMatrix_nonneg (i j : Fin 2) : 0 ≤ coupledPositiveMatrix i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Positive benchmark: `coupledPositiveMatrix` is convergent to zero. -/
theorem isConvergentToZero_coupledPositiveMatrix :
    IsConvergentToZero coupledPositiveMatrix := by
  rw [isConvergentToZero_fin_two_iff coupledPositiveMatrix_nonneg]
  simp only [coupledPositiveMatrix_zero_zero, coupledPositiveMatrix_zero_one,
    coupledPositiveMatrix_one_zero, coupledPositiveMatrix_one_one]
  norm_num

/-- Positive benchmark: `coupledPositiveMatrix` has spectral radius `< 1`. -/
theorem realSpectralRadius_coupledPositiveMatrix_lt_one :
    coupledPositiveMatrix.realSpectralRadius < 1 :=
  realSpectralRadius_lt_one_of_isConvergentToZero
    coupledPositiveMatrix_nonneg isConvergentToZero_coupledPositiveMatrix

/-- Concrete non-degenerate coupled `2 × 2` nonnegative matrix with diagonal entries `< 1` whose
spectral radius is `≥ 1` (hence not convergent to zero). -/
noncomputable def coupledUnstableMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 1, 0 => 3 / 4
    | 1, 1 => 1 / 2

/-- Definitional equation for `Papers.«arxiv-2407.21131».coupledUnstableMatrix`. -/
lemma coupledUnstableMatrix_def :
    coupledUnstableMatrix =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 1 / 2
        | 0, 1 => 1 / 2
        | 1, 0 => 3 / 4
        | 1, 1 => 1 / 2 := rfl

@[simp, grind =] lemma coupledUnstableMatrix_zero_zero :
    coupledUnstableMatrix 0 0 = 1 / 2 := rfl

@[simp, grind =] lemma coupledUnstableMatrix_zero_one :
    coupledUnstableMatrix 0 1 = 1 / 2 := rfl

@[simp, grind =] lemma coupledUnstableMatrix_one_zero :
    coupledUnstableMatrix 1 0 = 3 / 4 := rfl

@[simp, grind =] lemma coupledUnstableMatrix_one_one :
    coupledUnstableMatrix 1 1 = 1 / 2 := rfl

/-- Entrywise nonnegativity of `Papers.«arxiv-2407.21131».coupledUnstableMatrix`. -/
theorem coupledUnstableMatrix_nonneg (i j : Fin 2) : 0 ≤ coupledUnstableMatrix i j := by
  fin_cases i <;> fin_cases j <;> simp
  norm_num

/-- Negative benchmark: `coupledUnstableMatrix` is not convergent to zero despite having diagonal
entries `< 1`. -/
theorem not_isConvergentToZero_coupledUnstableMatrix :
    ¬ IsConvergentToZero coupledUnstableMatrix := by
  rw [isConvergentToZero_fin_two_iff coupledUnstableMatrix_nonneg]
  simp only [coupledUnstableMatrix_zero_zero, coupledUnstableMatrix_zero_one,
    coupledUnstableMatrix_one_zero, coupledUnstableMatrix_one_one]
  norm_num

/-- Negative benchmark: `coupledUnstableMatrix` has spectral radius `≥ 1`. -/
theorem one_le_realSpectralRadius_coupledUnstableMatrix :
    1 ≤ coupledUnstableMatrix.realSpectralRadius := by
  by_contra hlt
  push Not at hlt
  exact not_isConvergentToZero_coupledUnstableMatrix
    (isConvergentToZero_of_realSpectralRadius_lt_one hlt)

/-- Non-vacuity benchmark for Perov's fixed-point theorem on a genuinely coupled contraction on
`ℝ × ℝ` governed by `coupledPositiveMatrix`. -/
theorem exists_unique_coupled_perov_benchmark :
    ∃! p : ℝ × ℝ, p = ((1 / 2 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2 + 1,
      (1 / 3 : ℝ) * p.1 + (1 / 2 : ℝ) * p.2 - 1) := by
  let N₁ : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.1 + (1 / 4 : ℝ) * p.2 + 1
  let N₂ : ℝ × ℝ → ℝ := fun p ↦ (1 / 3 : ℝ) * p.1 + (1 / 2 : ℝ) * p.2 - 1
  refine perov_fixed_point_of_componentwise_of_isConvergentToZero N₁ N₂
    coupledPositiveMatrix coupledPositiveMatrix_nonneg isConvergentToZero_coupledPositiveMatrix
    (fun x u y v ↦ ?_) (fun x u y v ↦ ?_)
  · simp only [N₁, coupledPositiveMatrix_zero_zero, coupledPositiveMatrix_zero_one, Real.dist_eq]
    have hdiff : ((1 / 2 : ℝ) * x + (1 / 4) * y + 1) - ((1 / 2) * u + (1 / 4) * v + 1) =
        (1 / 2) * (x - u) + (1 / 4) * (y - v) := by ring
    rw [hdiff]
    calc |(1 / 2 : ℝ) * (x - u) + (1 / 4) * (y - v)|
        ≤ |(1 / 2 : ℝ) * (x - u)| + |(1 / 4 : ℝ) * (y - v)| := abs_add_le _ _
      _ = 1 / 2 * |x - u| + 1 / 4 * |y - v| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  · simp only [N₂, coupledPositiveMatrix_one_zero, coupledPositiveMatrix_one_one, Real.dist_eq]
    have hdiff : ((1 / 3 : ℝ) * x + (1 / 2) * y - 1) - ((1 / 3) * u + (1 / 2) * v - 1) =
        (1 / 3) * (x - u) + (1 / 2) * (y - v) := by ring
    rw [hdiff]
    calc |(1 / 3 : ℝ) * (x - u) + (1 / 2) * (y - v)|
        ≤ |(1 / 3 : ℝ) * (x - u)| + |(1 / 2 : ℝ) * (y - v)| := abs_add_le _ _
      _ = 1 / 3 * |x - u| + 1 / 2 * |y - v| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

end Benchmarks

end Papers.arxiv_2407_21131
