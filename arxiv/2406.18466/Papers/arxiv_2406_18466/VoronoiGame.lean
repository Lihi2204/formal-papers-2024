module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nicholas Day, J. Robert Johnson,
   "Equilibria in a Hypercube Spatial Voting Model", arXiv:2406.18466,
   https://arxiv.org/abs/2406.18466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Hamming

/-!
# Metric Voronoi Game, Hypercube Specialization, Symmetries, and Uniform Measure

This module formalizes the general two-player spatial voting (Voronoi) game on a metric space,
its specialization to the discrete binary hypercube $Q_d = \{0, 1\}^d$ equipped with the Hamming
metric, the marginal zero weights and majority point, the coordinate-flip and coordinate-permutation
symmetries of the cube game, and the uniform-distribution equilibrium observation from
A. Nicholas Day and J. Robert Johnson, *Equilibria in a Hypercube Spatial Voting Model*
(`arXiv:2406.18466v1`).

## Main declarations

- **General metric-space Voronoi game**: `voronoiCell`, `voronoiTie`, `voronoiPayoff₁`,
  `voronoiPayoff₂`, `voronoiPayoff₂_eq_swap`, `IsVoronoiBestResponse`, `IsVoronoiEquilibrium`,
  `IsLocalVoronoiEquilibrium`, `voronoiGamePayoff`, `isVoronoiBestResponse_iff_isBestResponse`,
  and `isVoronoiEquilibrium_iff_isNashEquilibrium`.
- **Hypercube setup and metric bridge**: `cubeOne`, `cubeCompl`, `cubePrefix`, `cube_le_iff_coord`,
  `cubeMeasure`, `cubeVoronoiCell`, `cubeVoronoiTie`, `cubePayoff₁`, `cubePayoff₂`,
  `cubePayoff₂_eq_swap`, `IsCubeBestResponse`, `IsCubeEquilibrium`, `IsLocalCubeEquilibrium`,
  `instMeasurableSpaceHammingFinTwo`, `cubePayoff₁_eq_voronoiPayoff₁`,
  `cubePayoff₂_eq_voronoiPayoff₂`, `isCubeEquilibrium_iff_isVoronoiEquilibrium`, and
  `isLocalCubeEquilibrium_iff_isLocalVoronoiEquilibrium`.
- **Marginal weights, majority point, symmetries, and uniform measure**: `marginalZeroWeight`,
  `majorityPoint`, `cubeFlip`, `cubeFlipEquiv`, `exists_cubeFlip_majorityPoint`, `cubePerm`,
  `cubePermEquiv`, `exists_cubePerm_eq_cubePrefix`, `uniformCubeDist`,
  `isProbDist_uniformCubeDist`, `marginalZeroWeight_uniformCubeDist`, `cubePayoff₁_uniformCubeDist`,
  and `isCubeEquilibrium_uniformCubeDist`.

## Source correspondence

- **Section 1 (uniform distribution observation)**: `uniformCubeDist`,
  `isProbDist_uniformCubeDist`, `marginalZeroWeight_uniformCubeDist`, `cubePayoff₁_uniformCubeDist`,
  `cubePayoff₂_uniformCubeDist`, `isCubeEquilibrium_uniformCubeDist`.
- **Section 2 (general metric Voronoi game and hypercube specialization)**: `voronoiCell`,
  `voronoiTie`, `voronoiPayoff₁`, `voronoiPayoff₂`, `voronoiPayoff₁_add_voronoiPayoff₂`,
  `IsVoronoiBestResponse`, `IsVoronoiEquilibrium`, `voronoiGamePayoff`, `cubeOne`, `cubeCompl`,
  `cubePrefix`, `cubeMeasure`, `cubeVoronoiCell`, `cubeVoronoiTie`, `cubePayoff₁`, `cubePayoff₂`,
  `IsCubeBestResponse`, `IsCubeEquilibrium`, and the bridges to `Hamming` and `GameTheory`.
- **Section 3 (setup for equilibria, $k$-local equilibria, and symmetries)**:
  `IsLocalVoronoiEquilibrium`, `IsLocalCubeEquilibrium`, `marginalZeroWeight`, `majorityPoint`,
  `cubeFlip`, `cubeFlipEquiv`, `exists_cubeFlip_majorityPoint`, `cubePerm`, `cubePermEquiv`,
  `exists_cubePerm_eq_cubePrefix`.

## Formalization Notes

None for the definitions, basic properties, and symmetries formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2406_18466

open scoped BigOperators

section GeneralVoronoiGame

variable {X : Type*}

/-- The Voronoi cell of a player choosing $A$ against an opponent choosing $B$ in a space with
distance function `dist`, consisting of all points strictly closer to $A$ than to $B$. -/
def voronoiCell [Dist X] (A B : X) : Set X :=
  {x | dist x A < dist x B}

/-- Definitional expansion of `voronoiCell`. -/
theorem voronoiCell_def [Dist X] (A B : X) :
    voronoiCell A B = {x | dist x A < dist x B} :=
  rfl

/-- Membership characterization for `voronoiCell`. -/
@[simp, grind =]
theorem mem_voronoiCell [Dist X] {x A B : X} :
    x ∈ voronoiCell A B ↔ dist x A < dist x B :=
  Iff.rfl

/-- The Voronoi cell of $A$ against $A$ itself is empty. -/
@[simp]
theorem voronoiCell_self [Dist X] (A : X) : voronoiCell A A = ∅ := by
  ext x
  simp

/-- The tie set of points equidistant between two positions $A$ and $B$. -/
def voronoiTie [Dist X] (A B : X) : Set X :=
  {x | dist x A = dist x B}

/-- Definitional expansion of `voronoiTie`. -/
theorem voronoiTie_def [Dist X] (A B : X) :
    voronoiTie A B = {x | dist x A = dist x B} :=
  rfl

/-- Membership characterization for `voronoiTie`. -/
@[simp, grind =]
theorem mem_voronoiTie [Dist X] {x A B : X} :
    x ∈ voronoiTie A B ↔ dist x A = dist x B :=
  Iff.rfl

/-- Every point is equidistant from $A$ and $A$. -/
@[simp]
theorem voronoiTie_self [Dist X] (A : X) : voronoiTie A A = Set.univ := by
  ext x
  simp

/-- Symmetry of the Voronoi tie set in its two arguments. -/
theorem voronoiTie_comm [Dist X] (A B : X) : voronoiTie A B = voronoiTie B A := by
  ext x
  simp [eq_comm]

/-- The Voronoi cells `voronoiCell A B` and `voronoiCell B A` are disjoint. -/
theorem disjoint_voronoiCell [Dist X] (A B : X) :
    Disjoint (voronoiCell A B) (voronoiCell B A) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_voronoiCell] at hx₁ hx₂
  linarith

/-- The Voronoi cell `voronoiCell A B` and the tie set `voronoiTie A B` are disjoint. -/
theorem disjoint_voronoiCell_voronoiTie [Dist X] (A B : X) :
    Disjoint (voronoiCell A B) (voronoiTie A B) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_voronoiCell, mem_voronoiTie] at hx₁ hx₂
  linarith

/-- The opponent's Voronoi cell `voronoiCell B A` and the tie set `voronoiTie A B` are disjoint. -/
theorem disjoint_voronoiCell_swap_voronoiTie [Dist X] (A B : X) :
    Disjoint (voronoiCell B A) (voronoiTie A B) := by
  rw [voronoiTie_comm]
  exact disjoint_voronoiCell_voronoiTie B A

/-- The Voronoi cells `voronoiCell A B`, `voronoiCell B A`, and the tie set `voronoiTie A B`
partition the whole space. -/
theorem voronoiCell_union_voronoiCell_union_voronoiTie [Dist X] (A B : X) :
    voronoiCell A B ∪ voronoiCell B A ∪ voronoiTie A B = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_voronoiCell, mem_voronoiTie, Set.mem_univ, iff_true]
  rcases lt_trichotomy (dist x A) (dist x B) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · exact Or.inl (Or.inr h)

/-- In a pseudometric space, `voronoiCell A B` is open. -/
theorem isOpen_voronoiCell [PseudoMetricSpace X] (A B : X) : IsOpen (voronoiCell A B) :=
  isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- In a pseudometric space, `voronoiTie A B` is closed. -/
theorem isClosed_voronoiTie [PseudoMetricSpace X] (A B : X) : IsClosed (voronoiTie A B) :=
  isClosed_eq (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- In a pseudometric space with open sets measurable, `voronoiCell A B` is measurable. -/
theorem measurableSet_voronoiCell [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (A B : X) : MeasurableSet (voronoiCell A B) :=
  (isOpen_voronoiCell A B).measurableSet

/-- In a pseudometric space with open sets measurable, `voronoiTie A B` is measurable. -/
theorem measurableSet_voronoiTie [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (A B : X) : MeasurableSet (voronoiTie A B) :=
  (isClosed_voronoiTie A B).measurableSet

/-- Player 1's Voronoi payoff at position `(A, B)` under measure `μ`, giving full weight to
`voronoiCell A B` and half weight to `voronoiTie A B`. -/
noncomputable def voronoiPayoff₁ [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) : ℝ :=
  μ.real (voronoiCell A B) + (1 / 2 : ℝ) * μ.real (voronoiTie A B)

/-- Definitional expansion of `voronoiPayoff₁`. -/
theorem voronoiPayoff₁_def [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X) (A B : X) :
    voronoiPayoff₁ μ A B = μ.real (voronoiCell A B) + (1 / 2 : ℝ) * μ.real (voronoiTie A B) :=
  rfl

/-- Player 2's Voronoi payoff at position `(A, B)` under measure `μ`, giving full weight to
`voronoiCell B A` and half weight to `voronoiTie A B`. -/
noncomputable def voronoiPayoff₂ [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) : ℝ :=
  μ.real (voronoiCell B A) + (1 / 2 : ℝ) * μ.real (voronoiTie A B)

/-- Definitional expansion of `voronoiPayoff₂`. -/
theorem voronoiPayoff₂_def [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X) (A B : X) :
    voronoiPayoff₂ μ A B = μ.real (voronoiCell B A) + (1 / 2 : ℝ) * μ.real (voronoiTie A B) :=
  rfl

/-- Player 2's payoff at `(A, B)` equals Player 1's payoff at `(B, A)`. -/
theorem voronoiPayoff₂_eq_swap [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) : voronoiPayoff₂ μ A B = voronoiPayoff₁ μ B A := by
  rw [voronoiPayoff₂_def, voronoiPayoff₁_def, voronoiTie_comm]

/-- Player 1's Voronoi payoff is nonnegative. -/
theorem voronoiPayoff₁_nonneg [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) : 0 ≤ voronoiPayoff₁ μ A B := by
  rw [voronoiPayoff₁_def]
  positivity

/-- Player 2's Voronoi payoff is nonnegative. -/
theorem voronoiPayoff₂_nonneg [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) : 0 ≤ voronoiPayoff₂ μ A B := by
  rw [voronoiPayoff₂_eq_swap]
  exact voronoiPayoff₁_nonneg μ B A

/-- Under a probability measure on a pseudometric space with open sets measurable, the two players'
Voronoi payoffs sum to `1`. -/
theorem voronoiPayoff₁_add_voronoiPayoff₂ [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    (A B : X) : voronoiPayoff₁ μ A B + voronoiPayoff₂ μ A B = 1 := by
  have h12 : μ.real (voronoiCell A B ∪ voronoiCell B A) =
      μ.real (voronoiCell A B) + μ.real (voronoiCell B A) :=
    MeasureTheory.measureReal_union (disjoint_voronoiCell A B) (measurableSet_voronoiCell B A)
  have hdisj12t : Disjoint (voronoiCell A B ∪ voronoiCell B A) (voronoiTie A B) :=
    Set.disjoint_union_left.mpr
      ⟨disjoint_voronoiCell_voronoiTie A B, disjoint_voronoiCell_swap_voronoiTie A B⟩
  have h12t : μ.real (voronoiCell A B ∪ voronoiCell B A ∪ voronoiTie A B) =
      μ.real (voronoiCell A B ∪ voronoiCell B A) + μ.real (voronoiTie A B) :=
    MeasureTheory.measureReal_union hdisj12t (measurableSet_voronoiTie A B)
  have huniv : μ.real (voronoiCell A B) + μ.real (voronoiCell B A) + μ.real (voronoiTie A B) =
      1 := by
    rw [← h12, ← h12t, voronoiCell_union_voronoiCell_union_voronoiTie, MeasureTheory.probReal_univ]
  rw [voronoiPayoff₁_def, voronoiPayoff₂_def]
  linarith

/-- Under a probability measure, Player 1's Voronoi payoff at `(A, A)` is `1 / 2`. -/
@[simp]
theorem voronoiPayoff₁_self [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] (A : X) : voronoiPayoff₁ μ A A = 1 / 2 := by
  simp [voronoiPayoff₁_def]

/-- Under a probability measure, Player 2's Voronoi payoff at `(A, A)` is `1 / 2`. -/
@[simp]
theorem voronoiPayoff₂_self [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] (A : X) : voronoiPayoff₂ μ A A = 1 / 2 := by
  rw [voronoiPayoff₂_eq_swap, voronoiPayoff₁_self]

/-- Position `A` is a best response to `B` for Player 1 in the Voronoi game under measure `μ`. -/
def IsVoronoiBestResponse [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) : Prop :=
  ∀ A' : X, voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B

/-- Definitional expansion of `IsVoronoiBestResponse`. -/
theorem isVoronoiBestResponse_def [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) :
    IsVoronoiBestResponse μ A B = (∀ A' : X, voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B) :=
  rfl

/-- Logical characterization of `IsVoronoiBestResponse`. -/
@[simp, grind =]
theorem isVoronoiBestResponse_iff [Dist X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {A B : X} :
    IsVoronoiBestResponse μ A B ↔ ∀ A' : X, voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B :=
  Iff.rfl

/-- Position `(A, B)` is a pure Nash equilibrium of the Voronoi game under measure `μ`. -/
def IsVoronoiEquilibrium [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) : Prop :=
  (∀ A' : X, voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B) ∧
    (∀ B' : X, voronoiPayoff₂ μ A B' ≤ voronoiPayoff₂ μ A B)

/-- Definitional expansion of `IsVoronoiEquilibrium`. -/
theorem isVoronoiEquilibrium_def [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (A B : X) :
    IsVoronoiEquilibrium μ A B =
      ((∀ A' : X, voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B) ∧
        (∀ B' : X, voronoiPayoff₂ μ A B' ≤ voronoiPayoff₂ μ A B)) :=
  rfl

/-- Logical characterization of `IsVoronoiEquilibrium`. -/
@[simp, grind =]
theorem isVoronoiEquilibrium_iff [Dist X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {A B : X} :
    IsVoronoiEquilibrium μ A B ↔
      (∀ A' : X, voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B) ∧
        (∀ B' : X, voronoiPayoff₂ μ A B' ≤ voronoiPayoff₂ μ A B) :=
  Iff.rfl

/-- A pair `(A, B)` is a Voronoi equilibrium if and only if `A` is a best response to `B` and `B`
is a best response to `A`. -/
theorem isVoronoiEquilibrium_iff_isVoronoiBestResponse [Dist X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A B : X} :
    IsVoronoiEquilibrium μ A B ↔ IsVoronoiBestResponse μ A B ∧ IsVoronoiBestResponse μ B A := by
  simp only [isVoronoiEquilibrium_iff, isVoronoiBestResponse_iff, voronoiPayoff₂_eq_swap]

/-- Position `(A, B)` is an $r$-local Voronoi equilibrium under measure `μ` if neither player can
strictly improve their payoff by moving within distance `r` of their current position. -/
def IsLocalVoronoiEquilibrium [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X) (r : ℝ)
    (A B : X) : Prop :=
  (∀ A' : X, dist A A' ≤ r → voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B) ∧
    (∀ B' : X, dist B B' ≤ r → voronoiPayoff₂ μ A B' ≤ voronoiPayoff₂ μ A B)

/-- Definitional expansion of `IsLocalVoronoiEquilibrium`. -/
theorem isLocalVoronoiEquilibrium_def [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (r : ℝ) (A B : X) :
    IsLocalVoronoiEquilibrium μ r A B =
      ((∀ A' : X, dist A A' ≤ r → voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B) ∧
        (∀ B' : X, dist B B' ≤ r → voronoiPayoff₂ μ A B' ≤ voronoiPayoff₂ μ A B)) :=
  rfl

/-- Logical characterization of `IsLocalVoronoiEquilibrium`. -/
@[simp, grind =]
theorem isLocalVoronoiEquilibrium_iff [Dist X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {r : ℝ} {A B : X} :
    IsLocalVoronoiEquilibrium μ r A B ↔
      (∀ A' : X, dist A A' ≤ r → voronoiPayoff₁ μ A' B ≤ voronoiPayoff₁ μ A B) ∧
        (∀ B' : X, dist B B' ≤ r → voronoiPayoff₂ μ A B' ≤ voronoiPayoff₂ μ A B) :=
  Iff.rfl

/-- The two-player strategic-form utility profile corresponding to the Voronoi game under
measure `μ`. -/
noncomputable def voronoiGamePayoff [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X) :
    Fin 2 → (Fin 2 → X) → ℝ :=
  fun i s ↦ if i = 0 then voronoiPayoff₁ μ (s 0) (s 1) else voronoiPayoff₂ μ (s 0) (s 1)

/-- Definitional expansion of `voronoiGamePayoff`. -/
theorem voronoiGamePayoff_def [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X) :
    voronoiGamePayoff μ =
      fun i s ↦ if i = 0 then voronoiPayoff₁ μ (s 0) (s 1) else voronoiPayoff₂ μ (s 0) (s 1) :=
  rfl

/-- Evaluating `voronoiGamePayoff` for Player 1 gives `voronoiPayoff₁`. -/
@[simp, grind =]
theorem voronoiGamePayoff_zero [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (s : Fin 2 → X) : voronoiGamePayoff μ 0 s = voronoiPayoff₁ μ (s 0) (s 1) :=
  rfl

/-- Evaluating `voronoiGamePayoff` for Player 2 gives `voronoiPayoff₂`. -/
@[simp, grind =]
theorem voronoiGamePayoff_one [Dist X] [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (s : Fin 2 → X) : voronoiGamePayoff μ 1 s = voronoiPayoff₂ μ (s 0) (s 1) :=
  rfl

/-- `IsVoronoiBestResponse μ A B` coincides with `GameTheory.IsBestResponse` for Player 1 at the
profile `![A, B]`. -/
theorem isVoronoiBestResponse_iff_isBestResponse [Dist X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A B : X} :
    IsVoronoiBestResponse μ A B ↔
      GameTheory.IsBestResponse (voronoiGamePayoff μ) 0 ![A, B] A := by
  simp [isVoronoiBestResponse_iff, GameTheory.isBestResponse_iff]

/-- `IsVoronoiBestResponse μ B A` coincides with `GameTheory.IsBestResponse` for Player 2 at the
profile `![A, B]`. -/
theorem isVoronoiBestResponse_swap_iff_isBestResponse [Dist X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A B : X} :
    IsVoronoiBestResponse μ B A ↔
      GameTheory.IsBestResponse (voronoiGamePayoff μ) 1 ![A, B] B := by
  simp [isVoronoiBestResponse_iff, GameTheory.isBestResponse_iff, voronoiPayoff₂_eq_swap]

/-- `IsVoronoiEquilibrium μ A B` coincides with `GameTheory.IsNashEquilibrium` for the strategic
game `voronoiGamePayoff μ` at the profile `![A, B]`. -/
theorem isVoronoiEquilibrium_iff_isNashEquilibrium [Dist X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {A B : X} :
    IsVoronoiEquilibrium μ A B ↔
      GameTheory.IsNashEquilibrium (voronoiGamePayoff μ) ![A, B] := by
  rw [isVoronoiEquilibrium_iff, GameTheory.isNashEquilibrium_iff, Fin.forall_fin_two]
  simp

/-- For `0 ≤ r` in a pseudometric space, `IsLocalVoronoiEquilibrium μ r A B` coincides with
`GameTheory.IsNashEquilibriumOn` on the pair of closed balls of radius `r` centered at `A` and
`B`. -/
theorem isLocalVoronoiEquilibrium_iff_isNashEquilibriumOn [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {r : ℝ} (hr : 0 ≤ r) {A B : X} :
    IsLocalVoronoiEquilibrium μ r A B ↔
      GameTheory.IsNashEquilibriumOn ![Metric.closedBall A r, Metric.closedBall B r]
        (voronoiGamePayoff μ) ![A, B] := by
  rw [isLocalVoronoiEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Metric.mem_closedBall, dist_self, hr,
    and_self, true_and]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨fun A' hA' ↦ ?_, fun B' hB' ↦ ?_⟩
  · simpa [dist_comm] using h₁ A' (by simpa [dist_comm] using hA')
  · simpa [dist_comm] using h₂ B' (by simpa [dist_comm] using hB')
  · simpa [dist_comm] using h₁ A' (by simpa [dist_comm] using hA')
  · simpa [dist_comm] using h₂ B' (by simpa [dist_comm] using hB')

end GeneralVoronoiGame

section HypercubeSetupAndBridge

/-- The all-ones vertex $\mathbf{1} = (1, \ldots, 1)$ in the binary hypercube
$Q_d = \mathrm{Fin}\ d \to \mathrm{Fin}\ 2$. -/
def cubeOne (d : ℕ) : Fin d → Fin 2 :=
  fun _ ↦ 1

/-- Definitional expansion of `cubeOne`. -/
theorem cubeOne_def (d : ℕ) : cubeOne d = fun _ ↦ 1 :=
  rfl

/-- Coordinatewise evaluation of `cubeOne`. -/
@[simp, grind =]
theorem cubeOne_apply (d : ℕ) (i : Fin d) : cubeOne d i = 1 :=
  rfl

/-- The Hamming weight of `cubeOne d` is `d`. -/
@[simp]
theorem hammingNorm_cubeOne (d : ℕ) : hammingNorm (cubeOne d) = d := by
  change hammingNorm (Function.const (Fin d) (1 : Fin 2)) = d
  rw [TauCeti.hammingNorm_const]
  simp

/-- The antipodal complement $X^c = (1 - x_1, \ldots, 1 - x_d)$ of a vertex $X \in Q_d$. -/
def cubeCompl {d : ℕ} (X : Fin d → Fin 2) : Fin d → Fin 2 :=
  fun i ↦ 1 - X i

/-- Definitional expansion of `cubeCompl`. -/
theorem cubeCompl_def {d : ℕ} (X : Fin d → Fin 2) : cubeCompl X = fun i ↦ 1 - X i :=
  rfl

/-- Coordinatewise evaluation of `cubeCompl`. -/
@[simp, grind =]
theorem cubeCompl_apply {d : ℕ} (X : Fin d → Fin 2) (i : Fin d) : cubeCompl X i = 1 - X i :=
  rfl

/-- Double complementation on `Fin d → Fin 2` is the identity. -/
@[simp, grind =]
theorem cubeCompl_cubeCompl {d : ℕ} (X : Fin d → Fin 2) : cubeCompl (cubeCompl X) = X := by
  ext i
  have h : ∀ a : Fin 2, 1 - (1 - a) = a := fun a ↦ by fin_cases a <;> decide
  exact congrArg Fin.val (h (X i))

/-- The complement of `0` is `cubeOne d`. -/
@[simp]
theorem cubeCompl_zero (d : ℕ) : cubeCompl (0 : Fin d → Fin 2) = cubeOne d := by
  ext i
  simp

/-- The complement of `cubeOne d` is `0`. -/
@[simp]
theorem cubeCompl_cubeOne (d : ℕ) : cubeCompl (cubeOne d) = (0 : Fin d → Fin 2) := by
  ext i
  simp

/-- Binary antipodal distance identity: `hammingDist X Y + hammingDist (cubeCompl X) Y = d`. -/
theorem hammingDist_add_hammingDist_cubeCompl {d : ℕ} (X Y : Fin d → Fin 2) :
    hammingDist X Y + hammingDist (cubeCompl X) Y = d := by
  have h := SimpleGraph.hammingDist_add_hammingDist_compl X Y
  rw [Fintype.card_fin] at h
  exact h

/-- The Hamming weight of `cubeCompl X` equals `d - hammingNorm X`. -/
@[simp]
theorem hammingNorm_cubeCompl {d : ℕ} (X : Fin d → Fin 2) :
    hammingNorm (cubeCompl X) = d - hammingNorm X := by
  have h := hammingDist_add_hammingDist_cubeCompl X 0
  simp only [hammingDist_zero_right] at h
  omega

/-- The Hamming distance from `cubeCompl X` to `Y` equals `d - hammingDist X Y`. -/
@[simp]
theorem hammingDist_cubeCompl_left {d : ℕ} (X Y : Fin d → Fin 2) :
    hammingDist (cubeCompl X) Y = d - hammingDist X Y := by
  have h := hammingDist_add_hammingDist_cubeCompl X Y
  omega

/-- The Hamming distance from `X` to `cubeCompl Y` equals `d - hammingDist X Y`. -/
@[simp]
theorem hammingDist_cubeCompl_right {d : ℕ} (X Y : Fin d → Fin 2) :
    hammingDist X (cubeCompl Y) = d - hammingDist X Y := by
  rw [hammingDist_comm, hammingDist_cubeCompl_left, hammingDist_comm]

/-- Complementation preserves Hamming distance. -/
theorem hammingDist_cubeCompl_cubeCompl {d : ℕ} (X Y : Fin d → Fin 2) :
    hammingDist (cubeCompl X) (cubeCompl Y) = hammingDist X Y := by
  rw [hammingDist_cubeCompl_left, hammingDist_cubeCompl_right]
  have hle : hammingDist X Y ≤ d := by
    simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := X) (y := Y)
  omega

/-- The prefix vertex $[k] \in Q_d$ having `1` in its first $k$ coordinates and `0` elsewhere. -/
def cubePrefix (d k : ℕ) : Fin d → Fin 2 :=
  fun i ↦ if (i : ℕ) < k then 1 else 0

/-- Definitional expansion of `cubePrefix`. -/
theorem cubePrefix_def (d k : ℕ) :
    cubePrefix d k = fun i : Fin d ↦ if (i : ℕ) < k then (1 : Fin 2) else 0 :=
  rfl

/-- Coordinatewise evaluation of `cubePrefix`. -/
@[simp, grind =]
theorem cubePrefix_apply (d k : ℕ) (i : Fin d) :
    cubePrefix d k i = if (i : ℕ) < k then 1 else 0 :=
  rfl

/-- The Hamming weight of `cubePrefix d k` is `k` whenever `k ≤ d`. -/
@[simp]
theorem hammingNorm_cubePrefix {d k : ℕ} (hk : k ≤ d) :
    hammingNorm (cubePrefix d k) = k := by
  have hfilter : (Finset.univ.filter fun i : Fin d ↦ cubePrefix d k i ≠ 0) =
      Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k := by
    ext i
    simp [cubePrefix_apply]
  have hcard : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k).card = k := by
    have himg : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k) =
        (Finset.range k).attach.image
          fun j ↦ (⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hk⟩ : Fin d) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨j, hj, hij⟩ ↦ by subst hij; exact hj⟩
    rw [himg, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  rw [hammingNorm, hfilter, hcard]

/-- The Hamming weight of a binary vertex $X \in Q_d$ equals the number of coordinates equal to
`1`. -/
theorem hammingNorm_eq_card_filter_eq_one {d : ℕ} (X : Fin d → Fin 2) :
    hammingNorm X = (Finset.univ.filter fun i : Fin d ↦ X i = 1).card := by
  rw [hammingNorm]
  congr 1
  ext i
  have h : ∀ a : Fin 2, a ≠ 0 ↔ a = 1 := fun a ↦ by fin_cases a <;> decide
  simp [h (X i)]

/-- Coordinatewise characterization of the subset order on `Fin d → Fin 2`. -/
theorem cube_le_iff_coord {d : ℕ} {X Y : Fin d → Fin 2} : X ≤ Y ↔ ∀ i, X i ≤ Y i :=
  Pi.le_def

/-- The Hamming distance on `Fin d → Fin 2` coincides with the shortest-path graph distance in
`SimpleGraph.uniformHammingGraph d 2`. -/
theorem hammingDist_eq_dist_uniformHammingGraph {d : ℕ} (X Y : Fin d → Fin 2) :
    hammingDist X Y = (SimpleGraph.uniformHammingGraph d 2).dist X Y :=
  (SimpleGraph.dist_uniformHammingGraph X Y).symm

/-- Discrete measure of a finset `A` of hypercube vertices under a vertex weight `μ`. -/
def cubeMeasure {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A : Finset (Fin d → Fin 2)) : ℝ :=
  ∑ V ∈ A, μ V

/-- Definitional expansion of `cubeMeasure`. -/
theorem cubeMeasure_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) :
    cubeMeasure μ = fun A ↦ ∑ V ∈ A, μ V :=
  rfl

/-- Evaluation of `cubeMeasure` as a finite sum over `A`. -/
@[simp, grind =]
theorem cubeMeasure_apply {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A : Finset (Fin d → Fin 2)) :
    cubeMeasure μ A = ∑ V ∈ A, μ V :=
  rfl

/-- The discrete Voronoi cell of `A` against `B` in `Q_d`. -/
def cubeVoronoiCell {d : ℕ} (A B : Fin d → Fin 2) : Finset (Fin d → Fin 2) :=
  Finset.univ.filter fun X ↦ hammingDist X A < hammingDist X B

/-- Definitional expansion of `cubeVoronoiCell`. -/
theorem cubeVoronoiCell_def {d : ℕ} (A B : Fin d → Fin 2) :
    cubeVoronoiCell A B = Finset.univ.filter fun X ↦ hammingDist X A < hammingDist X B :=
  rfl

/-- Membership characterization for `cubeVoronoiCell`. -/
@[simp, grind =]
theorem mem_cubeVoronoiCell {d : ℕ} {X A B : Fin d → Fin 2} :
    X ∈ cubeVoronoiCell A B ↔ hammingDist X A < hammingDist X B := by
  simp [cubeVoronoiCell]

/-- The discrete Voronoi cell of `A` against itself is empty. -/
@[simp]
theorem cubeVoronoiCell_self {d : ℕ} (A : Fin d → Fin 2) : cubeVoronoiCell A A = ∅ := by
  ext X
  simp

/-- The discrete tie set of vertices in `Q_d` equidistant from `A` and `B`. -/
def cubeVoronoiTie {d : ℕ} (A B : Fin d → Fin 2) : Finset (Fin d → Fin 2) :=
  Finset.univ.filter fun X ↦ hammingDist X A = hammingDist X B

/-- Definitional expansion of `cubeVoronoiTie`. -/
theorem cubeVoronoiTie_def {d : ℕ} (A B : Fin d → Fin 2) :
    cubeVoronoiTie A B = Finset.univ.filter fun X ↦ hammingDist X A = hammingDist X B :=
  rfl

/-- Membership characterization for `cubeVoronoiTie`. -/
@[simp, grind =]
theorem mem_cubeVoronoiTie {d : ℕ} {X A B : Fin d → Fin 2} :
    X ∈ cubeVoronoiTie A B ↔ hammingDist X A = hammingDist X B := by
  simp [cubeVoronoiTie]

/-- Every vertex in `Q_d` is equidistant from `A` and `A`. -/
@[simp]
theorem cubeVoronoiTie_self {d : ℕ} (A : Fin d → Fin 2) : cubeVoronoiTie A A = Finset.univ := by
  ext X
  simp

/-- Symmetry of `cubeVoronoiTie` in its two arguments. -/
theorem cubeVoronoiTie_comm {d : ℕ} (A B : Fin d → Fin 2) :
    cubeVoronoiTie A B = cubeVoronoiTie B A := by
  ext X
  simp [eq_comm]

/-- The discrete Voronoi cells `cubeVoronoiCell A B` and `cubeVoronoiCell B A` are disjoint. -/
theorem disjoint_cubeVoronoiCell {d : ℕ} (A B : Fin d → Fin 2) :
    Disjoint (cubeVoronoiCell A B) (cubeVoronoiCell B A) := by
  rw [Finset.disjoint_left]
  intro X h₁ h₂
  simp only [mem_cubeVoronoiCell] at h₁ h₂
  omega

/-- `cubeVoronoiCell A B` and `cubeVoronoiTie A B` are disjoint. -/
theorem disjoint_cubeVoronoiCell_cubeVoronoiTie {d : ℕ} (A B : Fin d → Fin 2) :
    Disjoint (cubeVoronoiCell A B) (cubeVoronoiTie A B) := by
  rw [Finset.disjoint_left]
  intro X h₁ h₂
  simp only [mem_cubeVoronoiCell, mem_cubeVoronoiTie] at h₁ h₂
  omega

/-- `cubeVoronoiCell B A` and `cubeVoronoiTie A B` are disjoint. -/
theorem disjoint_cubeVoronoiCell_swap_cubeVoronoiTie {d : ℕ} (A B : Fin d → Fin 2) :
    Disjoint (cubeVoronoiCell B A) (cubeVoronoiTie A B) := by
  rw [cubeVoronoiTie_comm]
  exact disjoint_cubeVoronoiCell_cubeVoronoiTie B A

/-- `cubeVoronoiCell A B`, `cubeVoronoiCell B A`, and `cubeVoronoiTie A B` partition
`Finset.univ`. -/
theorem cubeVoronoiCell_union_cubeVoronoiCell_union_cubeVoronoiTie {d : ℕ}
    (A B : Fin d → Fin 2) :
    cubeVoronoiCell A B ∪ cubeVoronoiCell B A ∪ cubeVoronoiTie A B = Finset.univ := by
  ext X
  simp only [Finset.mem_union, mem_cubeVoronoiCell, mem_cubeVoronoiTie, Finset.mem_univ, iff_true]
  rcases lt_trichotomy (hammingDist X A) (hammingDist X B) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · exact Or.inl (Or.inr h)

/-- Player 1's payoff in the discrete hypercube Voronoi game at position `(A, B)` under weight
function `μ`. -/
noncomputable def cubePayoff₁ {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) : ℝ :=
  (∑ X ∈ cubeVoronoiCell A B, μ X) + (1 / 2 : ℝ) * (∑ X ∈ cubeVoronoiTie A B, μ X)

/-- Definitional expansion of `cubePayoff₁`. -/
theorem cubePayoff₁_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) :
    cubePayoff₁ μ A B =
      (∑ X ∈ cubeVoronoiCell A B, μ X) + (1 / 2 : ℝ) * (∑ X ∈ cubeVoronoiTie A B, μ X) :=
  rfl

/-- Player 2's payoff in the discrete hypercube Voronoi game at position `(A, B)` under weight
function `μ`. -/
noncomputable def cubePayoff₂ {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) : ℝ :=
  (∑ X ∈ cubeVoronoiCell B A, μ X) + (1 / 2 : ℝ) * (∑ X ∈ cubeVoronoiTie A B, μ X)

/-- Definitional expansion of `cubePayoff₂`. -/
theorem cubePayoff₂_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) :
    cubePayoff₂ μ A B =
      (∑ X ∈ cubeVoronoiCell B A, μ X) + (1 / 2 : ℝ) * (∑ X ∈ cubeVoronoiTie A B, μ X) :=
  rfl

/-- Player 2's discrete hypercube payoff at `(A, B)` equals Player 1's payoff at `(B, A)`. -/
theorem cubePayoff₂_eq_swap {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) :
    cubePayoff₂ μ A B = cubePayoff₁ μ B A := by
  rw [cubePayoff₂_def, cubePayoff₁_def, cubeVoronoiTie_comm]

/-- For a probability distribution `μ` on `Q_d`, the two players' payoffs sum to `1`. -/
theorem cubePayoff₁_add_cubePayoff₂ {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (A B : Fin d → Fin 2) :
    cubePayoff₁ μ A B + cubePayoff₂ μ A B = 1 := by
  have h12 : ∑ X ∈ cubeVoronoiCell A B ∪ cubeVoronoiCell B A, μ X =
      (∑ X ∈ cubeVoronoiCell A B, μ X) + ∑ X ∈ cubeVoronoiCell B A, μ X :=
    Finset.sum_union (disjoint_cubeVoronoiCell A B)
  have hdisj12t :
      Disjoint (cubeVoronoiCell A B ∪ cubeVoronoiCell B A) (cubeVoronoiTie A B) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_cubeVoronoiCell_cubeVoronoiTie A B,
        disjoint_cubeVoronoiCell_swap_cubeVoronoiTie A B⟩
  have h12t : ∑ X ∈ cubeVoronoiCell A B ∪ cubeVoronoiCell B A ∪ cubeVoronoiTie A B, μ X =
      (∑ X ∈ cubeVoronoiCell A B ∪ cubeVoronoiCell B A, μ X) + ∑ X ∈ cubeVoronoiTie A B, μ X :=
    Finset.sum_union hdisj12t
  have hsum : (∑ X ∈ cubeVoronoiCell A B, μ X) + (∑ X ∈ cubeVoronoiCell B A, μ X) +
      ∑ X ∈ cubeVoronoiTie A B, μ X = 1 := by
    rw [← h12, ← h12t, cubeVoronoiCell_union_cubeVoronoiCell_union_cubeVoronoiTie, hμ.sum_eq_one]
  rw [cubePayoff₁_def, cubePayoff₂_def]
  linarith

/-- For a probability distribution `μ` on `Q_d`, Player 1's payoff at `(A, A)` is `1 / 2`. -/
theorem cubePayoff₁_self {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (A : Fin d → Fin 2) :
    cubePayoff₁ μ A A = 1 / 2 := by
  simp [cubePayoff₁_def, hμ.sum_eq_one]

/-- For a probability distribution `μ` on `Q_d`, Player 2's payoff at `(A, A)` is `1 / 2`. -/
theorem cubePayoff₂_self {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (A : Fin d → Fin 2) :
    cubePayoff₂ μ A A = 1 / 2 := by
  rw [cubePayoff₂_eq_swap, cubePayoff₁_self hμ]

/-- Position `A` is a best response to `B` for Player 1 in the discrete hypercube game under `μ`. -/
def IsCubeBestResponse {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) : Prop :=
  ∀ A' : Fin d → Fin 2, cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B

/-- Definitional expansion of `IsCubeBestResponse`. -/
theorem isCubeBestResponse_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) :
    IsCubeBestResponse μ A B = (∀ A' : Fin d → Fin 2, cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) :=
  rfl

/-- Logical characterization of `IsCubeBestResponse`. -/
@[simp, grind =]
theorem isCubeBestResponse_iff {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {A B : Fin d → Fin 2} :
    IsCubeBestResponse μ A B ↔ ∀ A' : Fin d → Fin 2, cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B :=
  Iff.rfl

/-- Position `(A, B)` is an equilibrium in the discrete hypercube game under `μ`. -/
def IsCubeEquilibrium {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) : Prop :=
  (∀ A' : Fin d → Fin 2, cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) ∧
    (∀ B' : Fin d → Fin 2, cubePayoff₂ μ A B' ≤ cubePayoff₂ μ A B)

/-- Definitional expansion of `IsCubeEquilibrium`. -/
theorem isCubeEquilibrium_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (A B : Fin d → Fin 2) :
    IsCubeEquilibrium μ A B =
      ((∀ A' : Fin d → Fin 2, cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) ∧
        (∀ B' : Fin d → Fin 2, cubePayoff₂ μ A B' ≤ cubePayoff₂ μ A B)) :=
  rfl

/-- Logical characterization of `IsCubeEquilibrium`. -/
@[simp, grind =]
theorem isCubeEquilibrium_iff {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {A B : Fin d → Fin 2} :
    IsCubeEquilibrium μ A B ↔
      (∀ A' : Fin d → Fin 2, cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) ∧
        (∀ B' : Fin d → Fin 2, cubePayoff₂ μ A B' ≤ cubePayoff₂ μ A B) :=
  Iff.rfl

/-- Symmetric characterization of `IsCubeEquilibrium` entirely in terms of `cubePayoff₁`. -/
theorem isCubeEquilibrium_iff_forall_le {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {A B : Fin d → Fin 2} :
    IsCubeEquilibrium μ A B ↔
      (∀ A' : Fin d → Fin 2, cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) ∧
        (∀ B' : Fin d → Fin 2, cubePayoff₁ μ B' A ≤ cubePayoff₁ μ B A) := by
  simp only [isCubeEquilibrium_iff, cubePayoff₂_eq_swap]

/-- Position `(A, B)` is a $k$-local equilibrium in the discrete hypercube game under `μ` if
neither player can strictly improve by moving within Hamming distance `k`. -/
def IsLocalCubeEquilibrium {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (k : ℕ)
    (A B : Fin d → Fin 2) : Prop :=
  (∀ A' : Fin d → Fin 2, hammingDist A A' ≤ k → cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) ∧
    (∀ B' : Fin d → Fin 2, hammingDist B B' ≤ k → cubePayoff₂ μ A B' ≤ cubePayoff₂ μ A B)

/-- Definitional expansion of `IsLocalCubeEquilibrium`. -/
theorem isLocalCubeEquilibrium_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (k : ℕ)
    (A B : Fin d → Fin 2) :
    IsLocalCubeEquilibrium μ k A B =
      ((∀ A' : Fin d → Fin 2, hammingDist A A' ≤ k → cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) ∧
        (∀ B' : Fin d → Fin 2, hammingDist B B' ≤ k → cubePayoff₂ μ A B' ≤ cubePayoff₂ μ A B)) :=
  rfl

/-- Logical characterization of `IsLocalCubeEquilibrium`. -/
@[simp, grind =]
theorem isLocalCubeEquilibrium_iff {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {k : ℕ}
    {A B : Fin d → Fin 2} :
    IsLocalCubeEquilibrium μ k A B ↔
      (∀ A' : Fin d → Fin 2, hammingDist A A' ≤ k → cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) ∧
        (∀ B' : Fin d → Fin 2, hammingDist B B' ≤ k → cubePayoff₂ μ A B' ≤ cubePayoff₂ μ A B) :=
  Iff.rfl

/-- Symmetric characterization of `IsLocalCubeEquilibrium` entirely in terms of `cubePayoff₁`. -/
theorem isLocalCubeEquilibrium_iff_forall_le {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {k : ℕ}
    {A B : Fin d → Fin 2} :
    IsLocalCubeEquilibrium μ k A B ↔
      (∀ A' : Fin d → Fin 2, hammingDist A A' ≤ k → cubePayoff₁ μ A' B ≤ cubePayoff₁ μ A B) ∧
        (∀ B' : Fin d → Fin 2, hammingDist B B' ≤ k → cubePayoff₁ μ B' A ≤ cubePayoff₁ μ B A) := by
  simp only [isLocalCubeEquilibrium_iff, cubePayoff₂_eq_swap]

/-- Every global hypercube equilibrium is a $k$-local equilibrium for all `k`. -/
theorem isLocalCubeEquilibrium_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {k : ℕ}
    {A B : Fin d → Fin 2} (h : IsCubeEquilibrium μ A B) : IsLocalCubeEquilibrium μ k A B :=
  ⟨fun A' _ ↦ h.1 A', fun B' _ ↦ h.2 B'⟩

/-- A $d$-local equilibrium on $Q_d$ is a global equilibrium. -/
theorem isCubeEquilibrium_iff_isLocalCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    {A B : Fin d → Fin 2} :
    IsCubeEquilibrium μ A B ↔ IsLocalCubeEquilibrium μ d A B := by
  refine ⟨isLocalCubeEquilibrium_of_isCubeEquilibrium, fun h ↦ ⟨fun A' ↦ h.1 A' ?_, fun B' ↦ ?_⟩⟩
  · simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := A) (y := A')
  · refine h.2 B' ?_
    simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := B) (y := B')

/-- Scoped discrete measurable space `⊤` on the binary Hamming metric space
`Hamming (fun _ : Fin d ↦ Fin 2)`. -/
scoped instance instMeasurableSpaceHammingFinTwo (d : ℕ) :
    MeasurableSpace (Hamming (fun _ : Fin d ↦ Fin 2)) :=
  ⊤

private lemma hammingMap_measureReal_finset {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (S : Finset (Fin d → Fin 2))
    (T : Set (Hamming (fun _ : Fin d ↦ Fin 2)))
    (hT : ∀ X : Fin d → Fin 2, Hamming.toHamming X ∈ T ↔ X ∈ S) :
    (hμ.toPMF.map Hamming.toHamming).toMeasure.real T = ∑ X ∈ S, μ X := by
  let p : PMF (Hamming (fun _ : Fin d ↦ Fin 2)) := hμ.toPMF.map Hamming.toHamming
  have hp_apply : ∀ X : Fin d → Fin 2, p (Hamming.toHamming X) = ENNReal.ofReal (μ X) := by
    intro X
    rw [← hμ.toPMF_apply X]
    change (hμ.toPMF.map Hamming.toHamming) (Hamming.toHamming X) = hμ.toPMF X
    rw [PMF.map_apply]
    refine (tsum_eq_single X ?_).trans ?_
    · intro Y hY
      simp [show Hamming.toHamming X ≠ Hamming.toHamming Y from
        fun heq ↦ hY (Hamming.toHamming.injective heq).symm]
    · simp
  have hmeas : p.toMeasure T = ∑ X ∈ S, ENNReal.ofReal (μ X) := by
    rw [PMF.toMeasure_apply_fintype]
    have heq : (∑ x : Hamming (fun _ : Fin d ↦ Fin 2), T.indicator p x) =
        ∑ X : Fin d → Fin 2, if X ∈ S then ENNReal.ofReal (μ X) else 0 := by
      refine Fintype.sum_equiv Hamming.ofHamming _ _ fun x ↦ ?_
      have hx : x = Hamming.toHamming (Hamming.ofHamming x) := rfl
      by_cases hxT : x ∈ T
      · have hmem : Hamming.ofHamming x ∈ S := (hT (Hamming.ofHamming x)).mp (hx ▸ hxT)
        rw [Set.indicator_of_mem hxT, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]
        exact hx.symm ▸ hp_apply (Hamming.ofHamming x)
      · have hnotmem : Hamming.ofHamming x ∉ S := fun hmem ↦
          hxT (hx ▸ (hT (Hamming.ofHamming x)).mpr hmem)
        rw [Set.indicator_of_notMem hxT, ite_eq_right_iff.mpr fun h ↦ False.elim (hnotmem h)]
    rw [heq, Finset.sum_ite_mem, Finset.univ_inter]
  rw [MeasureTheory.Measure.real, hmeas, ← ENNReal.ofReal_sum_of_nonneg fun X _ ↦ hμ.nonneg X,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun X _ ↦ hμ.nonneg X)]

/-- The discrete hypercube payoff `cubePayoff₁` coincides with the general metric Voronoi payoff
`voronoiPayoff₁` on `Hamming (fun _ : Fin d ↦ Fin 2)` under
`(hμ.toPMF.map Hamming.toHamming).toMeasure`. -/
theorem cubePayoff₁_eq_voronoiPayoff₁ {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (A B : Fin d → Fin 2) :
    cubePayoff₁ μ A B =
      voronoiPayoff₁ (hμ.toPMF.map Hamming.toHamming).toMeasure
        (Hamming.toHamming A) (Hamming.toHamming B) := by
  have hcell : (hμ.toPMF.map Hamming.toHamming).toMeasure.real
      (voronoiCell (Hamming.toHamming A) (Hamming.toHamming B)) =
      ∑ X ∈ cubeVoronoiCell A B, μ X := by
    refine hammingMap_measureReal_finset hμ (cubeVoronoiCell A B)
      (voronoiCell (Hamming.toHamming A) (Hamming.toHamming B)) fun X ↦ ?_
    simp [mem_voronoiCell, Hamming.dist_eq_hammingDist, mem_cubeVoronoiCell]
  have htie : (hμ.toPMF.map Hamming.toHamming).toMeasure.real
      (voronoiTie (Hamming.toHamming A) (Hamming.toHamming B)) =
      ∑ X ∈ cubeVoronoiTie A B, μ X := by
    refine hammingMap_measureReal_finset hμ (cubeVoronoiTie A B)
      (voronoiTie (Hamming.toHamming A) (Hamming.toHamming B)) fun X ↦ ?_
    simp [mem_voronoiTie, Hamming.dist_eq_hammingDist, mem_cubeVoronoiTie]
  rw [cubePayoff₁_def, voronoiPayoff₁_def, hcell, htie]

/-- The discrete hypercube payoff `cubePayoff₂` coincides with the general metric Voronoi payoff
`voronoiPayoff₂` on `Hamming (fun _ : Fin d ↦ Fin 2)`. -/
theorem cubePayoff₂_eq_voronoiPayoff₂ {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (A B : Fin d → Fin 2) :
    cubePayoff₂ μ A B =
      voronoiPayoff₂ (hμ.toPMF.map Hamming.toHamming).toMeasure
        (Hamming.toHamming A) (Hamming.toHamming B) := by
  rw [cubePayoff₂_eq_swap, voronoiPayoff₂_eq_swap, cubePayoff₁_eq_voronoiPayoff₁ hμ]

/-- `IsCubeBestResponse` coincides with `IsVoronoiBestResponse` on
`Hamming (fun _ : Fin d ↦ Fin 2)`. -/
theorem isCubeBestResponse_iff_isVoronoiBestResponse {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (A B : Fin d → Fin 2) :
    IsCubeBestResponse μ A B ↔
      IsVoronoiBestResponse (hμ.toPMF.map Hamming.toHamming).toMeasure
        (Hamming.toHamming A) (Hamming.toHamming B) := by
  simp only [isCubeBestResponse_iff, isVoronoiBestResponse_iff]
  constructor
  · intro h A'
    have h' := h (Hamming.ofHamming A')
    rw [cubePayoff₁_eq_voronoiPayoff₁ hμ, cubePayoff₁_eq_voronoiPayoff₁ hμ] at h'
    exact h'
  · intro h A'
    rw [cubePayoff₁_eq_voronoiPayoff₁ hμ, cubePayoff₁_eq_voronoiPayoff₁ hμ]
    exact h (Hamming.toHamming A')

/-- `IsCubeEquilibrium` coincides with `IsVoronoiEquilibrium` on
`Hamming (fun _ : Fin d ↦ Fin 2)`. -/
theorem isCubeEquilibrium_iff_isVoronoiEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (A B : Fin d → Fin 2) :
    IsCubeEquilibrium μ A B ↔
      IsVoronoiEquilibrium (hμ.toPMF.map Hamming.toHamming).toMeasure
        (Hamming.toHamming A) (Hamming.toHamming B) := by
  rw [isCubeEquilibrium_iff, isVoronoiEquilibrium_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun A' ↦ ?_, fun B' ↦ ?_⟩
    · have h₁' := h₁ (Hamming.ofHamming A')
      rw [cubePayoff₁_eq_voronoiPayoff₁ hμ, cubePayoff₁_eq_voronoiPayoff₁ hμ] at h₁'
      exact h₁'
    · have h₂' := h₂ (Hamming.ofHamming B')
      rw [cubePayoff₂_eq_voronoiPayoff₂ hμ, cubePayoff₂_eq_voronoiPayoff₂ hμ] at h₂'
      exact h₂'
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun A' ↦ ?_, fun B' ↦ ?_⟩
    · rw [cubePayoff₁_eq_voronoiPayoff₁ hμ, cubePayoff₁_eq_voronoiPayoff₁ hμ]
      exact h₁ (Hamming.toHamming A')
    · rw [cubePayoff₂_eq_voronoiPayoff₂ hμ, cubePayoff₂_eq_voronoiPayoff₂ hμ]
      exact h₂ (Hamming.toHamming B')

/-- `IsLocalCubeEquilibrium` at radius `k : ℕ` coincides with `IsLocalVoronoiEquilibrium` at
radius `(k : ℝ)` on `Hamming (fun _ : Fin d ↦ Fin 2)`. -/
theorem isLocalCubeEquilibrium_iff_isLocalVoronoiEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (k : ℕ) (A B : Fin d → Fin 2) :
    IsLocalCubeEquilibrium μ k A B ↔
      IsLocalVoronoiEquilibrium (hμ.toPMF.map Hamming.toHamming).toMeasure (k : ℝ)
        (Hamming.toHamming A) (Hamming.toHamming B) := by
  rw [isLocalCubeEquilibrium_iff, isLocalVoronoiEquilibrium_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun A' hdist ↦ ?_, fun B' hdist ↦ ?_⟩
    · rw [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, Nat.cast_le] at hdist
      have h₁' := h₁ (Hamming.ofHamming A') hdist
      rw [cubePayoff₁_eq_voronoiPayoff₁ hμ, cubePayoff₁_eq_voronoiPayoff₁ hμ] at h₁'
      exact h₁'
    · rw [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, Nat.cast_le] at hdist
      have h₂' := h₂ (Hamming.ofHamming B') hdist
      rw [cubePayoff₂_eq_voronoiPayoff₂ hμ, cubePayoff₂_eq_voronoiPayoff₂ hμ] at h₂'
      exact h₂'
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun A' hdist ↦ ?_, fun B' hdist ↦ ?_⟩
    · rw [cubePayoff₁_eq_voronoiPayoff₁ hμ, cubePayoff₁_eq_voronoiPayoff₁ hμ]
      refine h₁ (Hamming.toHamming A') ?_
      simpa [Hamming.dist_eq_hammingDist] using hdist
    · rw [cubePayoff₂_eq_voronoiPayoff₂ hμ, cubePayoff₂_eq_voronoiPayoff₂ hμ]
      refine h₂ (Hamming.toHamming B') ?_
      simpa [Hamming.dist_eq_hammingDist] using hdist

/-- `IsCubeEquilibrium` coincides with `GameTheory.IsNashEquilibrium` for the induced Voronoi
game on `Hamming (fun _ : Fin d ↦ Fin 2)`. -/
theorem isCubeEquilibrium_iff_isNashEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (A B : Fin d → Fin 2) :
    IsCubeEquilibrium μ A B ↔
      GameTheory.IsNashEquilibrium
        (voronoiGamePayoff (hμ.toPMF.map Hamming.toHamming).toMeasure)
        ![Hamming.toHamming A, Hamming.toHamming B] :=
  (isCubeEquilibrium_iff_isVoronoiEquilibrium hμ A B).trans
    isVoronoiEquilibrium_iff_isNashEquilibrium

end HypercubeSetupAndBridge

section MarginalsSymmetriesAndUniform

/-- The marginal zero weight $w_i^0 = \mu(\{X \in Q_d : x_i = 0\})$ at coordinate $i$. -/
def marginalZeroWeight {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (i : Fin d) : ℝ :=
  ∑ X ∈ Finset.univ.filter fun X : Fin d → Fin 2 ↦ X i = 0, μ X

/-- Definitional expansion of `marginalZeroWeight`. -/
theorem marginalZeroWeight_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (i : Fin d) :
    marginalZeroWeight μ i =
      ∑ X ∈ Finset.univ.filter fun X : Fin d → Fin 2 ↦ X i = 0, μ X :=
  rfl

/-- For a probability distribution `μ`, the marginal zero weight is nonnegative. -/
theorem marginalZeroWeight_nonneg {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (i : Fin d) : 0 ≤ marginalZeroWeight μ i :=
  Finset.sum_nonneg fun X _ ↦ hμ.nonneg X

/-- Splitting the total weight of `μ` at coordinate `i` into vertices with `X i = 0` and
vertices with `X i = 1`. -/
theorem marginalZeroWeight_add_filter_eq_one {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (i : Fin d) :
    marginalZeroWeight μ i +
        ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 1), μ X =
      ∑ X : Fin d → Fin 2, μ X := by
  have hnot : (Finset.univ.filter fun X : Fin d → Fin 2 ↦ X i = 1) =
      Finset.univ.filter fun X : Fin d → Fin 2 ↦ ¬ X i = 0 := by
    ext X
    have h : ∀ a : Fin 2, a = 1 ↔ ¬ a = 0 := fun a ↦ by fin_cases a <;> decide
    simp [h (X i)]
  rw [marginalZeroWeight_def, hnot]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun X : Fin d → Fin 2 ↦ X i = 0) μ

/-- For a probability distribution `μ`, the weight of vertices with `X i = 1` equals
`1 - marginalZeroWeight μ i`. -/
theorem sum_filter_eq_one_eq_one_sub_marginalZeroWeight {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (i : Fin d) :
    ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 1), μ X =
      1 - marginalZeroWeight μ i := by
  linarith [marginalZeroWeight_add_filter_eq_one μ i, hμ.sum_eq_one]

/-- For a probability distribution `μ`, the marginal zero weight is at most `1`. -/
theorem marginalZeroWeight_le_one {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (i : Fin d) : marginalZeroWeight μ i ≤ 1 := by
  have h1 : 0 ≤ ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 1), μ X :=
    Finset.sum_nonneg fun X _ ↦ hμ.nonneg X
  linarith [marginalZeroWeight_add_filter_eq_one μ i, hμ.sum_eq_one]

/-- The majority point $M \in Q_d$ whose $i$-th coordinate is `0` when $w_i^0 > 1/2$ and `1`
otherwise. -/
noncomputable def majorityPoint {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) : Fin d → Fin 2 :=
  fun i ↦ if 1 / 2 < marginalZeroWeight μ i then 0 else 1

/-- Definitional expansion of `majorityPoint`. -/
theorem majorityPoint_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) :
    majorityPoint μ = fun i ↦ if 1 / 2 < marginalZeroWeight μ i then 0 else 1 :=
  rfl

/-- Coordinatewise evaluation of `majorityPoint`. -/
@[simp, grind =]
theorem majorityPoint_apply {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (i : Fin d) :
    majorityPoint μ i = if 1 / 2 < marginalZeroWeight μ i then 0 else 1 :=
  rfl

/-- Coordinate `i` of `majorityPoint μ` is `0` if and only if `1 / 2 < marginalZeroWeight μ i`. -/
theorem majorityPoint_eq_zero_iff {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (i : Fin d) :
    majorityPoint μ i = 0 ↔ 1 / 2 < marginalZeroWeight μ i := by
  rw [majorityPoint_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Coordinate `i` of `majorityPoint μ` is `1` if and only if `marginalZeroWeight μ i ≤ 1 / 2`. -/
theorem majorityPoint_eq_one_iff {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (i : Fin d) :
    majorityPoint μ i = 1 ↔ marginalZeroWeight μ i ≤ 1 / 2 := by
  rw [majorityPoint_apply]
  split_ifs with h
  · exact iff_of_false (by decide) (not_le.mpr h)
  · exact iff_of_true rfl (le_of_not_gt h)

/-- Flipping the coordinates in a subset `S : Finset (Fin d)` on a binary vertex `X`. -/
def cubeFlip {d : ℕ} (S : Finset (Fin d)) (X : Fin d → Fin 2) : Fin d → Fin 2 :=
  fun i ↦ if i ∈ S then 1 - X i else X i

/-- Definitional expansion of `cubeFlip`. -/
theorem cubeFlip_def {d : ℕ} (S : Finset (Fin d)) (X : Fin d → Fin 2) :
    cubeFlip S X = fun i ↦ if i ∈ S then 1 - X i else X i :=
  rfl

/-- Coordinatewise evaluation of `cubeFlip`. -/
@[simp, grind =]
theorem cubeFlip_apply {d : ℕ} (S : Finset (Fin d)) (X : Fin d → Fin 2) (i : Fin d) :
    cubeFlip S X i = if i ∈ S then 1 - X i else X i :=
  rfl

/-- Flipping no coordinates is the identity. -/
@[simp]
theorem cubeFlip_empty {d : ℕ} (X : Fin d → Fin 2) : cubeFlip ∅ X = X := by
  ext i
  simp

/-- Flipping all coordinates equals `cubeCompl`. -/
@[simp]
theorem cubeFlip_univ {d : ℕ} (X : Fin d → Fin 2) : cubeFlip Finset.univ X = cubeCompl X := by
  ext i
  simp

/-- Flipping the same coordinate set `S` twice restores `X`. -/
@[simp]
theorem cubeFlip_cubeFlip {d : ℕ} (S : Finset (Fin d)) (X : Fin d → Fin 2) :
    cubeFlip S (cubeFlip S X) = X := by
  ext i
  by_cases hi : i ∈ S
  · simp only [cubeFlip_apply, hi, ↓reduceIte]
    have h : ∀ a : Fin 2, 1 - (1 - a) = a := fun a ↦ by fin_cases a <;> decide
    exact congrArg Fin.val (h (X i))
  · simp [cubeFlip_apply, hi]

/-- `cubeFlip S` is injective. -/
theorem cubeFlip_injective {d : ℕ} (S : Finset (Fin d)) :
    Function.Injective (cubeFlip S) :=
  fun _ _ h ↦ by simpa only [cubeFlip_cubeFlip] using congrArg (cubeFlip S) h

/-- The involutive self-equivalence of `Fin d → Fin 2` given by flipping the coordinates in `S`. -/
def cubeFlipEquiv {d : ℕ} (S : Finset (Fin d)) : (Fin d → Fin 2) ≃ (Fin d → Fin 2) where
  toFun := cubeFlip S
  invFun := cubeFlip S
  left_inv := cubeFlip_cubeFlip S
  right_inv := cubeFlip_cubeFlip S

/-- Definitional expansion of `cubeFlipEquiv`. -/
theorem cubeFlipEquiv_def {d : ℕ} (S : Finset (Fin d)) :
    cubeFlipEquiv S =
      { toFun := cubeFlip S
        invFun := cubeFlip S
        left_inv := cubeFlip_cubeFlip S
        right_inv := cubeFlip_cubeFlip S } :=
  rfl

/-- Application of `cubeFlipEquiv S`. -/
@[simp, grind =]
theorem cubeFlipEquiv_apply {d : ℕ} (S : Finset (Fin d)) (X : Fin d → Fin 2) :
    cubeFlipEquiv S X = cubeFlip S X :=
  rfl

/-- Symmetry of `cubeFlipEquiv S`. -/
@[simp, grind =]
theorem cubeFlipEquiv_symm {d : ℕ} (S : Finset (Fin d)) :
    (cubeFlipEquiv S).symm = cubeFlipEquiv S :=
  rfl

/-- Flipping coordinates in `S` preserves Hamming distance. -/
@[simp]
theorem hammingDist_cubeFlip {d : ℕ} (S : Finset (Fin d)) (X Y : Fin d → Fin 2) :
    hammingDist (cubeFlip S X) (cubeFlip S Y) = hammingDist X Y := by
  refine hammingDist_comp (fun i a ↦ if i ∈ S then 1 - a else a) fun i a b hab ↦ ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte] at hab
    have h : ∀ u v : Fin 2, 1 - u = 1 - v → u = v := fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all
    exact h a b hab
  · simpa [hi] using hab

/-- Precomposition with `cubeFlip S` preserves `ProbabilityTheory.IsProbDist`
(equivalence form). -/
theorem isProbDist_comp_cubeFlip_iff {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} (S : Finset (Fin d)) :
    ProbabilityTheory.IsProbDist (μ ∘ cubeFlip S) ↔ ProbabilityTheory.IsProbDist μ :=
  ProbabilityTheory.isProbDist_comp_equiv_iff (cubeFlipEquiv S)

/-- Precomposing a probability distribution `μ` on `Q_d` with `cubeFlip S` yields a probability
distribution. -/
theorem isProbDist_comp_cubeFlip {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (S : Finset (Fin d)) :
    ProbabilityTheory.IsProbDist (μ ∘ cubeFlip S) :=
  (isProbDist_comp_cubeFlip_iff S).mpr hμ

/-- Payoff invariance for Player 1 under coordinate flips. -/
theorem cubePayoff₁_comp_cubeFlip {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (S : Finset (Fin d))
    (A B : Fin d → Fin 2) :
    cubePayoff₁ (μ ∘ cubeFlip S) A B = cubePayoff₁ μ (cubeFlip S A) (cubeFlip S B) := by
  have hcell : ∑ X ∈ cubeVoronoiCell A B, μ (cubeFlip S X) =
      ∑ Y ∈ cubeVoronoiCell (cubeFlip S A) (cubeFlip S B), μ Y := by
    refine Finset.sum_equiv (cubeFlipEquiv S) (fun X ↦ ?_) (fun _ _ ↦ rfl)
    simp [mem_cubeVoronoiCell]
  have htie : ∑ X ∈ cubeVoronoiTie A B, μ (cubeFlip S X) =
      ∑ Y ∈ cubeVoronoiTie (cubeFlip S A) (cubeFlip S B), μ Y := by
    refine Finset.sum_equiv (cubeFlipEquiv S) (fun X ↦ ?_) (fun _ _ ↦ rfl)
    simp [mem_cubeVoronoiTie]
  simp only [cubePayoff₁_def, Function.comp_apply, hcell, htie]

/-- Payoff invariance for Player 2 under coordinate flips. -/
theorem cubePayoff₂_comp_cubeFlip {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (S : Finset (Fin d))
    (A B : Fin d → Fin 2) :
    cubePayoff₂ (μ ∘ cubeFlip S) A B = cubePayoff₂ μ (cubeFlip S A) (cubeFlip S B) := by
  rw [cubePayoff₂_eq_swap, cubePayoff₁_comp_cubeFlip, cubePayoff₂_eq_swap]

/-- Equilibrium invariance under coordinate flips. -/
theorem isCubeEquilibrium_comp_cubeFlip_iff {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (S : Finset (Fin d)) (A B : Fin d → Fin 2) :
    IsCubeEquilibrium (μ ∘ cubeFlip S) A B ↔
      IsCubeEquilibrium μ (cubeFlip S A) (cubeFlip S B) := by
  simp only [isCubeEquilibrium_iff, cubePayoff₁_comp_cubeFlip, cubePayoff₂_comp_cubeFlip]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨fun A' ↦ ?_, fun B' ↦ ?_⟩
  · simpa using h₁ (cubeFlip S A')
  · simpa using h₂ (cubeFlip S B')
  · exact h₁ (cubeFlip S A')
  · exact h₂ (cubeFlip S B')

/-- Local equilibrium invariance under coordinate flips. -/
theorem isLocalCubeEquilibrium_comp_cubeFlip_iff {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (S : Finset (Fin d)) (k : ℕ) (A B : Fin d → Fin 2) :
    IsLocalCubeEquilibrium (μ ∘ cubeFlip S) k A B ↔
      IsLocalCubeEquilibrium μ k (cubeFlip S A) (cubeFlip S B) := by
  simp only [isLocalCubeEquilibrium_iff, cubePayoff₁_comp_cubeFlip, cubePayoff₂_comp_cubeFlip]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨fun A' hdist ↦ ?_, fun B' hdist ↦ ?_⟩
  · have hdist' : hammingDist A (cubeFlip S A') ≤ k := by
      simpa only [← hammingDist_cubeFlip S A (cubeFlip S A'), cubeFlip_cubeFlip] using hdist
    simpa only [cubeFlip_cubeFlip] using h₁ (cubeFlip S A') hdist'
  · have hdist' : hammingDist B (cubeFlip S B') ≤ k := by
      simpa only [← hammingDist_cubeFlip S B (cubeFlip S B'), cubeFlip_cubeFlip] using hdist
    simpa only [cubeFlip_cubeFlip] using h₂ (cubeFlip S B') hdist'
  · exact h₁ (cubeFlip S A') (by simpa only [hammingDist_cubeFlip] using hdist)
  · exact h₂ (cubeFlip S B') (by simpa only [hammingDist_cubeFlip] using hdist)

/-- Under a probability distribution `μ`, flipping coordinates in `S` replaces
`marginalZeroWeight μ i` by `1 - marginalZeroWeight μ i` for `i ∈ S` and preserves it for
`i ∉ S`. -/
theorem marginalZeroWeight_comp_cubeFlip {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (S : Finset (Fin d)) (i : Fin d) :
    marginalZeroWeight (μ ∘ cubeFlip S) i =
      if i ∈ S then 1 - marginalZeroWeight μ i else marginalZeroWeight μ i := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi),
      ← sum_filter_eq_one_eq_one_sub_marginalZeroWeight hμ i, marginalZeroWeight_def]
    refine Finset.sum_equiv (cubeFlipEquiv S) (fun X ↦ ?_) (fun _ _ ↦ rfl)
    simp [cubeFlipEquiv_apply, cubeFlip_apply, hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h), marginalZeroWeight_def,
      marginalZeroWeight_def]
    refine Finset.sum_equiv (cubeFlipEquiv S) (fun X ↦ ?_) (fun _ _ ↦ rfl)
    simp [cubeFlipEquiv_apply, cubeFlip_apply, hi]

/-- Standard coordinate-flip reduction when no coordinate is tied at `1 / 2`: flipping all
coordinates with `marginalZeroWeight μ i < 1 / 2` yields a probability distribution whose marginal
zero weights all strictly exceed `1 / 2` and whose majority point moves to `0`. -/
theorem exists_cubeFlip_majorityPoint {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hneq : ∀ i, marginalZeroWeight μ i ≠ 1 / 2) :
    ∃ S : Finset (Fin d),
      (∀ i, 1 / 2 < marginalZeroWeight (μ ∘ cubeFlip S) i) ∧
        cubeFlip S (majorityPoint μ) = 0 := by
  refine ⟨Finset.univ.filter fun i : Fin d ↦ marginalZeroWeight μ i < 1 / 2, fun i ↦ ?_, ?_⟩
  · rw [marginalZeroWeight_comp_cubeFlip hμ]
    split_ifs with hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact lt_of_le_of_ne hi (hneq i).symm
  · ext i
    by_cases hi : marginalZeroWeight μ i < 1 / 2
    · have hmem : i ∈ Finset.univ.filter fun j : Fin d ↦ marginalZeroWeight μ j < 1 / 2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hmaj : majorityPoint μ i = 1 := (majorityPoint_eq_one_iff μ i).mpr hi.le
      rw [cubeFlip_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), hmaj]
      simp
    · have hnotmem : i ∉ Finset.univ.filter fun j : Fin d ↦ marginalZeroWeight μ j < 1 / 2 :=
        fun h ↦ hi (Finset.mem_filter.mp h).2
      have hgt : 1 / 2 < marginalZeroWeight μ i :=
        lt_of_le_of_ne (not_lt.mp hi) (hneq i).symm
      have hmaj : majorityPoint μ i = 0 := (majorityPoint_eq_zero_iff μ i).mpr hgt
      rw [cubeFlip_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnotmem h), hmaj]
      rfl

/-- Permuting the coordinates of a binary vertex `X` along `σ : Equiv.Perm (Fin d)`. -/
def cubePerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) : Fin d → Fin 2 :=
  X ∘ σ

/-- Definitional expansion of `cubePerm`. -/
theorem cubePerm_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) :
    cubePerm σ X = X ∘ σ :=
  rfl

/-- Coordinatewise evaluation of `cubePerm`. -/
@[simp, grind =]
theorem cubePerm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) (i : Fin d) :
    cubePerm σ X i = X (σ i) :=
  rfl

/-- The identity permutation acts trivially via `cubePerm`. -/
@[simp]
theorem cubePerm_one {d : ℕ} (X : Fin d → Fin 2) : cubePerm 1 X = X :=
  rfl

/-- Composition law for `cubePerm` under permutation multiplication. -/
theorem cubePerm_mul {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) :
    cubePerm (σ * τ) X = cubePerm τ (cubePerm σ X) :=
  rfl

/-- Applying `cubePerm σ⁻¹` after `cubePerm σ` restores `X`. -/
@[simp]
theorem cubePerm_inv_cubePerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) :
    cubePerm σ⁻¹ (cubePerm σ X) = X := by
  ext i
  simp

/-- Applying `cubePerm σ` after `cubePerm σ⁻¹` restores `X`. -/
@[simp]
theorem cubePerm_cubePerm_inv {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) :
    cubePerm σ (cubePerm σ⁻¹ X) = X := by
  ext i
  simp

/-- The self-equivalence of `Fin d → Fin 2` induced by a coordinate permutation `σ`. -/
def cubePermEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) : (Fin d → Fin 2) ≃ (Fin d → Fin 2) where
  toFun := cubePerm σ
  invFun := cubePerm σ⁻¹
  left_inv := cubePerm_inv_cubePerm σ
  right_inv := cubePerm_cubePerm_inv σ

/-- Definitional expansion of `cubePermEquiv`. -/
theorem cubePermEquiv_def {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    cubePermEquiv σ =
      { toFun := cubePerm σ
        invFun := cubePerm σ⁻¹
        left_inv := cubePerm_inv_cubePerm σ
        right_inv := cubePerm_cubePerm_inv σ } :=
  rfl

/-- Application of `cubePermEquiv σ`. -/
@[simp, grind =]
theorem cubePermEquiv_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) :
    cubePermEquiv σ X = cubePerm σ X :=
  rfl

/-- Symmetry of `cubePermEquiv σ`. -/
@[simp, grind =]
theorem cubePermEquiv_symm {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (cubePermEquiv σ).symm = cubePermEquiv σ⁻¹ :=
  rfl

/-- Coordinate permutations preserve Hamming distance. -/
@[simp]
theorem hammingDist_cubePerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (X Y : Fin d → Fin 2) :
    hammingDist (cubePerm σ X) (cubePerm σ Y) = hammingDist X Y :=
  Equiv.hammingDist_comp σ X Y

/-- Coordinate permutations preserve Hamming weight. -/
@[simp]
theorem hammingNorm_cubePerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) :
    hammingNorm (cubePerm σ X) = hammingNorm X :=
  Equiv.hammingNorm_comp σ X

/-- Precomposition with `cubePerm σ` preserves `ProbabilityTheory.IsProbDist`
(equivalence form). -/
theorem isProbDist_comp_cubePerm_iff {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (σ : Equiv.Perm (Fin d)) :
    ProbabilityTheory.IsProbDist (μ ∘ cubePerm σ) ↔ ProbabilityTheory.IsProbDist μ :=
  ProbabilityTheory.isProbDist_comp_equiv_iff (cubePermEquiv σ)

/-- Precomposing a probability distribution `μ` on `Q_d` with `cubePerm σ` yields a probability
distribution. -/
theorem isProbDist_comp_cubePerm {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (σ : Equiv.Perm (Fin d)) :
    ProbabilityTheory.IsProbDist (μ ∘ cubePerm σ) :=
  (isProbDist_comp_cubePerm_iff σ).mpr hμ

/-- Payoff invariance for Player 1 under coordinate permutations. -/
theorem cubePayoff₁_comp_cubePerm {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (σ : Equiv.Perm (Fin d))
    (A B : Fin d → Fin 2) :
    cubePayoff₁ (μ ∘ cubePerm σ) A B = cubePayoff₁ μ (cubePerm σ A) (cubePerm σ B) := by
  have hcell : ∑ X ∈ cubeVoronoiCell A B, μ (cubePerm σ X) =
      ∑ Y ∈ cubeVoronoiCell (cubePerm σ A) (cubePerm σ B), μ Y := by
    refine Finset.sum_equiv (cubePermEquiv σ) (fun X ↦ ?_) (fun _ _ ↦ rfl)
    simp [mem_cubeVoronoiCell]
  have htie : ∑ X ∈ cubeVoronoiTie A B, μ (cubePerm σ X) =
      ∑ Y ∈ cubeVoronoiTie (cubePerm σ A) (cubePerm σ B), μ Y := by
    refine Finset.sum_equiv (cubePermEquiv σ) (fun X ↦ ?_) (fun _ _ ↦ rfl)
    simp [mem_cubeVoronoiTie]
  simp only [cubePayoff₁_def, Function.comp_apply, hcell, htie]

/-- Payoff invariance for Player 2 under coordinate permutations. -/
theorem cubePayoff₂_comp_cubePerm {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) (σ : Equiv.Perm (Fin d))
    (A B : Fin d → Fin 2) :
    cubePayoff₂ (μ ∘ cubePerm σ) A B = cubePayoff₂ μ (cubePerm σ A) (cubePerm σ B) := by
  rw [cubePayoff₂_eq_swap, cubePayoff₁_comp_cubePerm, cubePayoff₂_eq_swap]

/-- Equilibrium invariance under coordinate permutations. -/
theorem isCubeEquilibrium_comp_cubePerm_iff {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (σ : Equiv.Perm (Fin d)) (A B : Fin d → Fin 2) :
    IsCubeEquilibrium (μ ∘ cubePerm σ) A B ↔
      IsCubeEquilibrium μ (cubePerm σ A) (cubePerm σ B) := by
  simp only [isCubeEquilibrium_iff, cubePayoff₁_comp_cubePerm, cubePayoff₂_comp_cubePerm]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨fun A' ↦ ?_, fun B' ↦ ?_⟩
  · simpa using h₁ (cubePerm σ⁻¹ A')
  · simpa using h₂ (cubePerm σ⁻¹ B')
  · exact h₁ (cubePerm σ A')
  · exact h₂ (cubePerm σ B')

/-- Local equilibrium invariance under coordinate permutations. -/
theorem isLocalCubeEquilibrium_comp_cubePerm_iff {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (σ : Equiv.Perm (Fin d)) (k : ℕ) (A B : Fin d → Fin 2) :
    IsLocalCubeEquilibrium (μ ∘ cubePerm σ) k A B ↔
      IsLocalCubeEquilibrium μ k (cubePerm σ A) (cubePerm σ B) := by
  simp only [isLocalCubeEquilibrium_iff, cubePayoff₁_comp_cubePerm, cubePayoff₂_comp_cubePerm]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨fun A' hdist ↦ ?_, fun B' hdist ↦ ?_⟩
  · have hdist' : hammingDist A (cubePerm σ⁻¹ A') ≤ k := by
      simpa only [← hammingDist_cubePerm σ A (cubePerm σ⁻¹ A'), cubePerm_cubePerm_inv] using hdist
    simpa only [cubePerm_cubePerm_inv] using h₁ (cubePerm σ⁻¹ A') hdist'
  · have hdist' : hammingDist B (cubePerm σ⁻¹ B') ≤ k := by
      simpa only [← hammingDist_cubePerm σ B (cubePerm σ⁻¹ B'), cubePerm_cubePerm_inv] using hdist
    simpa only [cubePerm_cubePerm_inv] using h₂ (cubePerm σ⁻¹ B') hdist'
  · exact h₁ (cubePerm σ A') (by simpa only [hammingDist_cubePerm] using hdist)
  · exact h₂ (cubePerm σ B') (by simpa only [hammingDist_cubePerm] using hdist)

/-- Permuting coordinates shifts the marginal zero weights according to `σ⁻¹`. -/
theorem marginalZeroWeight_comp_cubePerm {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    marginalZeroWeight (μ ∘ cubePerm σ) i = marginalZeroWeight μ (σ⁻¹ i) := by
  rw [marginalZeroWeight_def, marginalZeroWeight_def]
  refine Finset.sum_equiv (cubePermEquiv σ) (fun X ↦ ?_) (fun _ _ ↦ rfl)
  simp [cubePerm_apply]

/-- Every vertex $X \in Q_d$ can be moved to the canonical prefix vertex
`cubePrefix d (hammingNorm X)` by a coordinate permutation. -/
theorem exists_cubePerm_eq_cubePrefix {d : ℕ} (X : Fin d → Fin 2) :
    ∃ σ : Equiv.Perm (Fin d), cubePerm σ X = cubePrefix d (hammingNorm X) := by
  classical
  let k : ℕ := hammingNorm X
  have hk : k ≤ d := by
    simpa [k, Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)
  have hcard_pref : Fintype.card {i : Fin d // (i : ℕ) < k} = k := by
    rw [Fintype.card_subtype]
    have hpref := hammingNorm_cubePrefix hk
    rw [hammingNorm] at hpref
    simpa [cubePrefix_apply] using hpref
  have hcard_one : Fintype.card {i : Fin d // X i = 1} = k := by
    rw [Fintype.card_subtype, ← hammingNorm_eq_card_filter_eq_one]
  have hcard_pref_compl : Fintype.card {i : Fin d // ¬ (i : ℕ) < k} = d - k := by
    have h := Fintype.card_subtype_compl (fun i : Fin d ↦ (i : ℕ) < k)
    rw [Fintype.card_fin, hcard_pref] at h
    exact h
  have hcard_one_compl : Fintype.card {i : Fin d // ¬ X i = 1} = d - k := by
    have h := Fintype.card_subtype_compl (fun i : Fin d ↦ X i = 1)
    rw [Fintype.card_fin, hcard_one] at h
    exact h
  let e₁ : {i : Fin d // (i : ℕ) < k} ≃ {i : Fin d // X i = 1} :=
    Fintype.equivOfCardEq (hcard_pref.trans hcard_one.symm)
  let e₂ : {i : Fin d // ¬ (i : ℕ) < k} ≃ {i : Fin d // ¬ X i = 1} :=
    Fintype.equivOfCardEq (hcard_pref_compl.trans hcard_one_compl.symm)
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sumCompl (fun i : Fin d ↦ (i : ℕ) < k)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun i : Fin d ↦ X i = 1)))
  refine ⟨σ, funext fun i ↦ ?_⟩
  rw [cubePerm_apply, cubePrefix_apply]
  by_cases hi : (i : ℕ) < k
  · have hσ : σ i = (e₁ ⟨i, hi⟩ : Fin d) := by
      simp [σ, hi]
    rw [hσ, ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)]
    exact (e₁ ⟨i, hi⟩).2
  · have hσ : σ i = (e₂ ⟨i, hi⟩ : Fin d) := by
      simp [σ, hi]
    rw [hσ, ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)]
    have hne : X (e₂ ⟨i, hi⟩) ≠ 1 := (e₂ ⟨i, hi⟩).2
    have h0 : ∀ a : Fin 2, a ≠ 1 → a = 0 := fun a ha ↦ by fin_cases a <;> simp_all
    exact h0 _ hne

/-- The uniform probability distribution on the hypercube $Q_d$, assigning weight $2^{-d}$ to every
vertex. -/
noncomputable def uniformCubeDist (d : ℕ) : (Fin d → Fin 2) → ℝ :=
  fun _ ↦ (2 : ℝ)⁻¹ ^ d

/-- Definitional expansion of `uniformCubeDist`. -/
theorem uniformCubeDist_def (d : ℕ) : uniformCubeDist d = fun _ ↦ (2 : ℝ)⁻¹ ^ d :=
  rfl

/-- Evaluation of `uniformCubeDist`. -/
@[simp, grind =]
theorem uniformCubeDist_apply (d : ℕ) (X : Fin d → Fin 2) : uniformCubeDist d X = (2 : ℝ)⁻¹ ^ d :=
  rfl

/-- `uniformCubeDist d` is a finite probability distribution on $Q_d$. -/
theorem isProbDist_uniformCubeDist (d : ℕ) :
    ProbabilityTheory.IsProbDist (uniformCubeDist d) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ pow_nonneg (by norm_num) d, ?_⟩
  simp only [uniformCubeDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

/-- Every coordinate marginal zero weight of the uniform distribution `uniformCubeDist d` is
`1 / 2`. -/
theorem marginalZeroWeight_uniformCubeDist {d : ℕ} (i : Fin d) :
    marginalZeroWeight (uniformCubeDist d) i = 1 / 2 := by
  have hcomp : uniformCubeDist d ∘ cubeFlip ({i} : Finset (Fin d)) = uniformCubeDist d := rfl
  have hflip :=
    marginalZeroWeight_comp_cubeFlip (isProbDist_uniformCubeDist d) ({i} : Finset (Fin d)) i
  rw [hcomp, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_singleton_self i))] at hflip
  linarith

/-- Under the uniform distribution on $Q_d$, Player 1 receives payoff `1 / 2` for every pair of
positions `(A, B)`. -/
theorem cubePayoff₁_uniformCubeDist (d : ℕ) (A B : Fin d → Fin 2) :
    cubePayoff₁ (uniformCubeDist d) A B = 1 / 2 := by
  let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ A i ≠ B i
  have hA : cubeFlip S A = B := by
    ext i
    by_cases hi : A i = B i
    · have hnot : i ∉ S := by simp [S, hi]
      simp [cubeFlip_apply, hnot, hi]
    · have hmem : i ∈ S := by simp [S, hi]
      rw [cubeFlip_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]
      have h : ∀ a b : Fin 2, a ≠ b → 1 - a = b := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all
      exact congrArg Fin.val (h (A i) (B i) hi)
  have hB : cubeFlip S B = A := by
    rw [← hA, cubeFlip_cubeFlip]
  have hcomp : uniformCubeDist d ∘ cubeFlip S = uniformCubeDist d := rfl
  have hswap : cubePayoff₁ (uniformCubeDist d) A B = cubePayoff₂ (uniformCubeDist d) A B := by
    calc
      cubePayoff₁ (uniformCubeDist d) A B
          = cubePayoff₁ (uniformCubeDist d ∘ cubeFlip S) A B := by rw [hcomp]
      _ = cubePayoff₁ (uniformCubeDist d) (cubeFlip S A) (cubeFlip S B) :=
        cubePayoff₁_comp_cubeFlip (uniformCubeDist d) S A B
      _ = cubePayoff₁ (uniformCubeDist d) B A := by rw [hA, hB]
      _ = cubePayoff₂ (uniformCubeDist d) A B := (cubePayoff₂_eq_swap (uniformCubeDist d) A B).symm
  linarith [cubePayoff₁_add_cubePayoff₂ (isProbDist_uniformCubeDist d) A B, hswap]

/-- Under the uniform distribution on $Q_d$, Player 2 receives payoff `1 / 2` for every pair of
positions `(A, B)`. -/
theorem cubePayoff₂_uniformCubeDist (d : ℕ) (A B : Fin d → Fin 2) :
    cubePayoff₂ (uniformCubeDist d) A B = 1 / 2 := by
  rw [cubePayoff₂_eq_swap, cubePayoff₁_uniformCubeDist]

/-- Under the uniform distribution on $Q_d$, every pair of positions `(A, B)` is an equilibrium. -/
theorem isCubeEquilibrium_uniformCubeDist (d : ℕ) (A B : Fin d → Fin 2) :
    IsCubeEquilibrium (uniformCubeDist d) A B := by
  rw [isCubeEquilibrium_iff]
  refine ⟨fun A' ↦ ?_, fun B' ↦ ?_⟩
  · rw [cubePayoff₁_uniformCubeDist, cubePayoff₁_uniformCubeDist]
  · rw [cubePayoff₂_uniformCubeDist, cubePayoff₂_uniformCubeDist]

end MarginalsSymmetriesAndUniform

end Papers.arxiv_2406_18466
