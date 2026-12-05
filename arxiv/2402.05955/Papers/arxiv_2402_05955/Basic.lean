module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc
   Thang, "A Hyper-Transformer model for Controllable Pareto Front Learning with Split
   Feasibility Constraints", arXiv:2402.05955 (v1), https://arxiv.org/abs/2402.05955. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.PseudoConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Multi-Objective Optimization Preliminaries and the CVX1 Benchmark

This module formalizes the foundational multi-objective optimization concepts from Section 2 and
the connected convex benchmark problem `CVX1` from Section 6.2.1 of Tran Anh Tuan, Nguyen Viet
Dung, and Tran Ngoc Thang, *"A Hyper-Transformer model for Controllable Pareto Front Learning with
Split Feasibility Constraints"* (`arXiv:2402.05955v1`), proved entirely under standard Lean axioms.

## Main declarations

- **Problem `(MOP)`, outcome set, dominance, and efficiency bridges**: `IsConvexMOP`, `outcomeSet`,
  `Dominates`, `StrictlyDominates`, exact bridges to canonical `Multiobjective.IsEfficient`,
  `Multiobjective.IsWeaklyEfficient`, `Multiobjective.paretoSet`, `Multiobjective.paretoFront`,
  `Multiobjective.weakParetoSet`, and `Multiobjective.weakParetoFront`, plus the outcome-space
  identities `paretoFront_eq_paretoSet_outcomeSet` and
  `weakParetoFront_eq_weakParetoSet_outcomeSet`.
- **Pareto stationarity and convex optimality characterization**: both the literal source formula
  `IsLiteralParetoStationary` and the feasible-direction constrained stationarity predicate
  `IsConstrainedParetoStationary` (with `Finset.sup'` maximum-inner-product characterizations and
  equivalence on `Set.univ` with `Multiobjective.IsParetoCritical`), genuine `IsConvexMOP`
  counterexamples documenting the two discrepancies in the unlabelled Section 2 proposition, and
  the sharp repaired equivalences `isWeaklyEfficient_iff_isConstrainedParetoStationary` (for
  convex objectives) and `isEfficient_iff_isConstrainedParetoStationary_of_strictConvexOn` (for
  strictly convex objectives).
- **Pseudoconvexity and Mangasarian's convex-implies-pseudoconvex relation**: contrapositive
  equivalence with `Optimization.IsPseudoConvexOn`, both global (`convexOn_imp_isPseudoConvexOn`)
  and pointwise (`IsConvexAt.isPseudoConvexAt`) convex-to-pseudoconvex implications, and smooth
  bounded-below separating witnesses (`exists_isPseudoConvexOn_not_convexOn` and
  `exists_isPseudoConvexAt_not_isConvexAt`).
- **Scalarization monotonicity**: `IsNondecreasingOn`, `IsWeaklyIncreasingOn`, and
  `IsMonotonicallyIncreasingOn` on outcome sets `Y : Set (Fin m → ℝ)` with hierarchy implications.
- **Connected convex benchmark `CVX1`**: `cvx1Set`, `cvx1Obj`, compactness, differentiability,
  convexity (`isConvexMOP_cvx1`), exact Pareto-set / weak-Pareto-set characterizations
  (`paretoSet_cvx1`, `weakParetoSet_cvx1`), and Pareto stationarity
  (`isConstrainedParetoStationary_cvx1`).

## Source correspondence

Anchored to `cas-sc-template.tex` (`arXiv:2402.05955v1`):
- Section 2 (`\label{MOP}`, unlabelled Section 2 definitions and
  proposition on dominance, Pareto optimality, weak Pareto optimality, Pareto set/front, Pareto
  stationarity, convexity/pseudoconvexity, and scalarization monotonicity).
- Section 6.2.1: connected convex benchmark problem `CVX1` (Tuan et al. 2023).

## Formalization notes

Two statement discrepancies in the unlabelled Section 2 proposition of `arXiv:2402.05955v1`
claiming that `x*` is Pareto optimal for `(MOP)` iff `x*` is Pareto stationary (under
`\label{def:paretostationary}`):
1. Under convexity alone (without strict convexity), Pareto stationarity characterizes *weak*
   Pareto optimality rather than Pareto optimality
   (`counterexample_prop2_1_stationary_not_efficient` on `X = Set.univ`, `F x = ![0, (x 0) ^ 2]`).
2. On a constrained set `X ≠ Set.univ`, quantifying `d ∈ X` instead of feasible directions
   `x - x*` (`x ∈ X`) fails even for weak Pareto optimality
   (`counterexample_prop2_1_literal_direction_mismatch` on `X = [1, 2]`, `F x = ![x 0, x 0]`).
Both are sharply repaired by `isWeaklyEfficient_iff_isConstrainedParetoStationary` and
`isEfficient_iff_isConstrainedParetoStationary_of_strictConvexOn`.
-/

public section

namespace Papers.arxiv_2402_05955

open Filter Topology

/-! ### Problem `(MOP)`, outcome set, dominance, and Pareto efficiency bridges -/

/-- Standing convexity and boundedness assumptions for the multi-objective optimization problem
`min_{x ∈ X} F(x)`: `X` is nonempty and convex in `EuclideanSpace ℝ (Fin n)`, and each scalar
objective `x ↦ F x i` is convex and bounded below on `X`. -/
def IsConvexMOP {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) : Prop :=
  X.Nonempty ∧ Convex ℝ X ∧ (∀ i, ConvexOn ℝ X (fun x ↦ F x i)) ∧
    ∀ i, BddBelow ((fun x ↦ F x i) '' X)

/-- Definitional equality for `IsConvexMOP`. -/
theorem isConvexMOP_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    IsConvexMOP X F =
      (X.Nonempty ∧ Convex ℝ X ∧ (∀ i, ConvexOn ℝ X (fun x ↦ F x i)) ∧
        ∀ i, BddBelow ((fun x ↦ F x i) '' X)) := by rfl

/-- Logical characterization of `IsConvexMOP`. -/
@[simp, grind =]
theorem isConvexMOP_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} :
    IsConvexMOP X F ↔
      X.Nonempty ∧ Convex ℝ X ∧ (∀ i, ConvexOn ℝ X (fun x ↦ F x i)) ∧
        ∀ i, BddBelow ((fun x ↦ F x i) '' X) := by rfl

/-- Nonemptiness of the feasible set in a convex multi-objective problem. -/
theorem IsConvexMOP.nonempty {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsConvexMOP X F) : X.Nonempty := h.1

/-- Convexity of the feasible set in a convex multi-objective problem. -/
theorem IsConvexMOP.convex {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsConvexMOP X F) : Convex ℝ X := h.2.1

/-- Componentwise convexity of the objective map in a convex multi-objective problem. -/
theorem IsConvexMOP.convexOn {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsConvexMOP X F) (i : Fin m) :
    ConvexOn ℝ X (fun x ↦ F x i) := h.2.2.1 i

/-- Componentwise lower boundedness of the objective map on `X` in `IsConvexMOP`. -/
theorem IsConvexMOP.bddBelow {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsConvexMOP X F) (i : Fin m) :
    BddBelow ((fun x ↦ F x i) '' X) := h.2.2.2 i

/-- The outcome set (or value set) `Y = F '' X` of feasible objective vectors. -/
def outcomeSet {U ι : Type*} (X : Set U) (F : U → ι → ℝ) : Set (ι → ℝ) := F '' X

/-- Definitional equality for `outcomeSet`. -/
theorem outcomeSet_def {U ι : Type*} (X : Set U) (F : U → ι → ℝ) :
    outcomeSet X F = F '' X := by rfl

/-- Membership characterization for `outcomeSet`. -/
@[simp, grind =]
theorem mem_outcomeSet_iff {U ι : Type*} {X : Set U} {F : U → ι → ℝ} {y : ι → ℝ} :
    y ∈ outcomeSet X F ↔ ∃ x ∈ X, F x = y := Set.mem_image F X y

/-- Nonemptiness of `outcomeSet X F` under `IsConvexMOP X F`. -/
theorem IsConvexMOP.outcomeSet_nonempty {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (h : IsConvexMOP X F) :
    (outcomeSet X F).Nonempty := h.nonempty.image F

/-- Pareto dominance between decisions: `x₁` dominates `x₂` under `F` when `F x₁ < F x₂` in the
product order on `ι → ℝ`, i.e., `F x₁ i ≤ F x₂ i` for all `i` with strict inequality in at least
one coordinate. -/
def Dominates {U ι : Type*} (F : U → ι → ℝ) (x₁ x₂ : U) : Prop := F x₁ < F x₂

/-- Definitional equality for `Dominates`. -/
theorem dominates_def {U ι : Type*} (F : U → ι → ℝ) (x₁ x₂ : U) :
    Dominates F x₁ x₂ = (F x₁ < F x₂) := by rfl

/-- Coordinatewise characterization of `Dominates`. -/
@[simp, grind =]
theorem dominates_iff {U ι : Type*} {F : U → ι → ℝ} {x₁ x₂ : U} :
    Dominates F x₁ x₂ ↔ (∀ i, F x₁ i ≤ F x₂ i) ∧ ∃ i, F x₁ i < F x₂ i := Pi.lt_def

/-- Characterization of `Dominates` via universal coordinatewise inequality and distinct objective
vectors `F x₁ ≠ F x₂`. -/
theorem dominates_iff_forall_le_and_ne {U ι : Type*} {F : U → ι → ℝ} {x₁ x₂ : U} :
    Dominates F x₁ x₂ ↔ (∀ i, F x₁ i ≤ F x₂ i) ∧ F x₁ ≠ F x₂ := by
  rw [dominates_def, lt_iff_le_and_ne, Pi.le_def]

/-- Strict (strong) Pareto dominance between decisions: `x₁` strictly dominates `x₂` under `F`
when `F x₁ i < F x₂ i` for every criterion `i`. -/
def StrictlyDominates {U ι : Type*} (F : U → ι → ℝ) (x₁ x₂ : U) : Prop :=
  Multiobjective.StronglyDominates (F x₁) (F x₂)

/-- Definitional equality for `StrictlyDominates`. -/
theorem strictlyDominates_def {U ι : Type*} (F : U → ι → ℝ) (x₁ x₂ : U) :
    StrictlyDominates F x₁ x₂ = Multiobjective.StronglyDominates (F x₁) (F x₂) := by rfl

/-- Coordinatewise characterization of `StrictlyDominates`. -/
@[simp, grind =]
theorem strictlyDominates_iff {U ι : Type*} {F : U → ι → ℝ} {x₁ x₂ : U} :
    StrictlyDominates F x₁ x₂ ↔ ∀ i, F x₁ i < F x₂ i := by rfl

/-- Equivalence between `StrictlyDominates` and `Multiobjective.StronglyDominates`. -/
theorem strictlyDominates_iff_stronglyDominates {U ι : Type*} {F : U → ι → ℝ} {x₁ x₂ : U} :
    StrictlyDominates F x₁ x₂ ↔ Multiobjective.StronglyDominates (F x₁) (F x₂) := by rfl

/-- Over a nonempty criterion index type, strict dominance implies Pareto dominance. -/
theorem StrictlyDominates.dominates {U ι : Type*} [Nonempty ι] {F : U → ι → ℝ} {x₁ x₂ : U}
    (h : StrictlyDominates F x₁ x₂) : Dominates F x₁ x₂ :=
  Multiobjective.StronglyDominates.lt h

/-- Characterization of `Multiobjective.IsEfficient` via nonexistence of a dominating feasible
solution. -/
theorem isEfficient_iff_not_exists_dominates {U ι : Type*} {X : Set U} {F : U → ι → ℝ} {x₁ : U} :
    Multiobjective.IsEfficient X F x₁ ↔ x₁ ∈ X ∧ ¬ ∃ x₂ ∈ X, Dominates F x₂ x₁ := by
  simp only [Multiobjective.isEfficient_iff, dominates_def, not_exists, not_and]

/-- Characterization of `Multiobjective.IsWeaklyEfficient` via nonexistence of a strictly
dominating feasible solution. -/
theorem isWeaklyEfficient_iff_not_exists_strictlyDominates {U ι : Type*} {X : Set U}
    {F : U → ι → ℝ} {x₁ : U} :
    Multiobjective.IsWeaklyEfficient X F x₁ ↔ x₁ ∈ X ∧ ¬ ∃ x₂ ∈ X, StrictlyDominates F x₂ x₁ := by
  simp only [Multiobjective.isWeaklyEfficient_iff, strictlyDominates_def, not_exists, not_and]

/-- Membership in `Multiobjective.paretoSet X F` via `Dominates`. -/
theorem mem_paretoSet_iff_not_exists_dominates {U ι : Type*} {X : Set U} {F : U → ι → ℝ}
    {x₁ : U} :
    x₁ ∈ Multiobjective.paretoSet X F ↔ x₁ ∈ X ∧ ¬ ∃ x₂ ∈ X, Dominates F x₂ x₁ :=
  Multiobjective.mem_paretoSet_iff.trans isEfficient_iff_not_exists_dominates

/-- Membership in `Multiobjective.weakParetoSet X F` via `StrictlyDominates`. -/
theorem mem_weakParetoSet_iff_not_exists_strictlyDominates {U ι : Type*} {X : Set U}
    {F : U → ι → ℝ} {x₁ : U} :
    x₁ ∈ Multiobjective.weakParetoSet X F ↔ x₁ ∈ X ∧ ¬ ∃ x₂ ∈ X, StrictlyDominates F x₂ x₁ :=
  Multiobjective.mem_weakParetoSet_iff.trans isWeaklyEfficient_iff_not_exists_strictlyDominates

/-- Set-builder representation of `Multiobjective.paretoFront` over `Multiobjective.paretoSet`. -/
theorem paretoFront_eq_setOf_paretoSet {U ι : Type*} (X : Set U) (F : U → ι → ℝ) :
    Multiobjective.paretoFront X F = {y | ∃ x ∈ Multiobjective.paretoSet X F, y = F x} := by
  ext y
  simp only [Multiobjective.mem_paretoFront_iff, Multiobjective.mem_paretoSet_iff,
    Set.mem_ofPred_eq, eq_comm]

/-- Set-builder representation of `Multiobjective.weakParetoFront` over
`Multiobjective.weakParetoSet`. -/
theorem weakParetoFront_eq_setOf_weakParetoSet {U ι : Type*} (X : Set U) (F : U → ι → ℝ) :
    Multiobjective.weakParetoFront X F = {y | ∃ x ∈ Multiobjective.weakParetoSet X F, y = F x} := by
  ext y
  simp only [Multiobjective.mem_weakParetoFront_iff, Multiobjective.mem_weakParetoSet_iff,
    Set.mem_ofPred_eq, eq_comm]

/-- The Pareto front is contained in `outcomeSet X F`. -/
theorem paretoFront_subset_outcomeSet {U ι : Type*} (X : Set U) (F : U → ι → ℝ) :
    Multiobjective.paretoFront X F ⊆ outcomeSet X F :=
  Multiobjective.paretoFront_subset_image X F

/-- The weak Pareto front is contained in `outcomeSet X F`. -/
theorem weakParetoFront_subset_outcomeSet {U ι : Type*} (X : Set U) (F : U → ι → ℝ) :
    Multiobjective.weakParetoFront X F ⊆ outcomeSet X F :=
  Multiobjective.weakParetoFront_subset_image X F

/-- Outcome-space characterization of the Pareto front: `paretoFront X F` coincides with the
Pareto set of `outcomeSet X F` under the identity objective map. -/
theorem paretoFront_eq_paretoSet_outcomeSet {U ι : Type*} (X : Set U) (F : U → ι → ℝ) :
    Multiobjective.paretoFront X F = Multiobjective.paretoSet (outcomeSet X F) id := by
  ext y
  simp only [Multiobjective.mem_paretoFront_iff, Multiobjective.mem_paretoSet_iff,
    Multiobjective.isEfficient_iff, mem_outcomeSet_iff, id_eq]
  constructor
  · rintro ⟨x, ⟨hx, hmin⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro z ⟨x', hx', rfl⟩ hlt
    exact hmin x' hx' hlt
  · rintro ⟨⟨x, hx, rfl⟩, hmin⟩
    exact ⟨x, ⟨hx, fun x' hx' hlt ↦ hmin (F x') ⟨x', hx', rfl⟩ hlt⟩, rfl⟩

/-- Outcome-space characterization of the weak Pareto front: `weakParetoFront X F` coincides with
the weak Pareto set of `outcomeSet X F` under the identity objective map. -/
theorem weakParetoFront_eq_weakParetoSet_outcomeSet {U ι : Type*} (X : Set U) (F : U → ι → ℝ) :
    Multiobjective.weakParetoFront X F = Multiobjective.weakParetoSet (outcomeSet X F) id := by
  ext y
  simp only [Multiobjective.mem_weakParetoFront_iff, Multiobjective.mem_weakParetoSet_iff,
    Multiobjective.isWeaklyEfficient_iff, mem_outcomeSet_iff, id_eq]
  constructor
  · rintro ⟨x, ⟨hx, hmin⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro z ⟨x', hx', rfl⟩ hdom
    exact hmin x' hx' hdom
  · rintro ⟨⟨x, hx, rfl⟩, hmin⟩
    exact ⟨x, ⟨hx, fun x' hx' hdom ↦ hmin (F x') ⟨x', hx', rfl⟩ hdom⟩, rfl⟩

/-! ### Pareto stationarity, genuine counterexamples, and convex optimality characterizations -/

/-- Literal Pareto-stationarity formula quantifying `d ∈ X`: for every vector `d ∈ X`, at least
one objective gradient at `xStar` has nonnegative inner product with `d`. -/
def IsLiteralParetoStationary {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ d ∈ X, ∃ i : Fin m, 0 ≤ inner ℝ (gradient (fun x ↦ F x i) xStar) d

/-- Definitional equality for `IsLiteralParetoStationary`. -/
theorem isLiteralParetoStationary_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsLiteralParetoStationary X F xStar =
      (∀ d ∈ X, ∃ i : Fin m, 0 ≤ inner ℝ (gradient (fun x ↦ F x i) xStar) d) := by rfl

/-- Logical characterization of `IsLiteralParetoStationary`. -/
@[simp, grind =]
theorem isLiteralParetoStationary_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsLiteralParetoStationary X F xStar ↔
      ∀ d ∈ X, ∃ i : Fin m, 0 ≤ inner ℝ (gradient (fun x ↦ F x i) xStar) d := by rfl

/-- Maximum-inner-product (`Finset.sup'`) characterization of `IsLiteralParetoStationary` when
`0 < m`. -/
theorem isLiteralParetoStationary_iff_sup' {n m : ℕ} (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsLiteralParetoStationary X F xStar ↔
      ∀ d ∈ X, 0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
        (fun i ↦ inner ℝ (gradient (fun x ↦ F x i) xStar) d) := by
  simp only [isLiteralParetoStationary_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and]

/-- Constrained feasible-direction Pareto stationarity on `X`: `xStar ∈ X` and for every `x ∈ X`,
at least one objective gradient at `xStar` has nonnegative inner product with `x - xStar`. -/
def IsConstrainedParetoStationary {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ X ∧ ∀ x ∈ X, ∃ i : Fin m, 0 ≤ inner ℝ (gradient (fun y ↦ F y i) xStar) (x - xStar)

/-- Definitional equality for `IsConstrainedParetoStationary`. -/
theorem isConstrainedParetoStationary_def {n m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsConstrainedParetoStationary X F xStar =
      (xStar ∈ X ∧
        ∀ x ∈ X, ∃ i : Fin m, 0 ≤ inner ℝ (gradient (fun y ↦ F y i) xStar) (x - xStar)) := by
  rfl

/-- Logical characterization of `IsConstrainedParetoStationary`. -/
@[simp, grind =]
theorem isConstrainedParetoStationary_iff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedParetoStationary X F xStar ↔
      xStar ∈ X ∧
        ∀ x ∈ X, ∃ i : Fin m, 0 ≤ inner ℝ (gradient (fun y ↦ F y i) xStar) (x - xStar) := by
  rfl

/-- Maximum-inner-product (`Finset.sup'`) characterization of `IsConstrainedParetoStationary` when
`0 < m`. -/
theorem isConstrainedParetoStationary_iff_sup' {n m : ℕ} (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedParetoStationary X F xStar ↔
      xStar ∈ X ∧ ∀ x ∈ X,
        0 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
          (fun i ↦ inner ℝ (gradient (fun y ↦ F y i) xStar) (x - xStar)) := by
  simp only [isConstrainedParetoStationary_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and]

/-- On the whole space `Set.univ`, constrained feasible-direction Pareto stationarity and literal
Pareto stationarity coincide. -/
theorem isConstrainedParetoStationary_univ_iff_isLiteralParetoStationary {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedParetoStationary Set.univ F xStar ↔
      IsLiteralParetoStationary Set.univ F xStar := by
  simp only [isConstrainedParetoStationary_iff, isLiteralParetoStationary_iff, Set.mem_univ,
    true_and, forall_const]
  exact ⟨fun h d ↦ by simpa [add_sub_cancel_right] using h (d + xStar), fun h x ↦ h (x - xStar)⟩

/-- On `Set.univ`, literal Pareto stationarity coincides with `Multiobjective.IsParetoCritical`
(existence of convex-combination KKT weights making the weighted gradient vanish). -/
theorem isLiteralParetoStationary_univ_iff_isParetoCritical {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsLiteralParetoStationary Set.univ F xStar ↔ Multiobjective.IsParetoCritical F xStar := by
  rw [Multiobjective.isParetoCritical_iff_gradient, isLiteralParetoStationary_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · constructor
    · intro h
      obtain ⟨i, -⟩ := h 0 (Set.mem_univ 0)
      exact Fin.elim0 i
    · rintro ⟨w, -, hw_sum, -⟩
      simp at hw_sum
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    constructor
    · intro h
      have hno_desc : ¬ ∃ d ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
          ∀ i : Fin m, inner ℝ (gradient (fun x ↦ F x i) xStar) d < 0 := by
        rintro ⟨d, hd, hlt⟩
        obtain ⟨i, hi⟩ := h d hd
        exact (hlt i).not_ge hi
      have hconv : ∀ i : Fin m, ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
          (fun d ↦ inner ℝ (gradient (fun x ↦ F x i) xStar) d) := fun i ↦
        ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
          simp only [inner_add_right, inner_smul_right, smul_eq_mul, le_rfl]⟩
      obtain ⟨w, hw_nn, hw_sum, hnonneg⟩ :=
        Multiobjective.exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt
          convex_univ hconv hno_desc
      refine ⟨w, hw_nn, hw_sum, ?_⟩
      apply ext_inner_right ℝ
      intro d
      rw [inner_zero_left, sum_inner]
      simp only [real_inner_smul_left]
      have hpos := hnonneg d (Set.mem_univ d)
      have hneg := hnonneg (-d) (Set.mem_univ (-d))
      simp only [inner_neg_right, mul_neg, Finset.sum_neg_distrib] at hneg
      linarith
    · rintro ⟨w, hw_nn, hw_sum, hzero⟩ d _
      by_contra! hlt
      have hsum_zero : ∑ i : Fin m, w i * inner ℝ (gradient (fun x ↦ F x i) xStar) d = 0 := by
        calc ∑ i : Fin m, w i * inner ℝ (gradient (fun x ↦ F x i) xStar) d
            = inner ℝ (∑ i : Fin m, w i • gradient (fun x ↦ F x i) xStar) d := by
              rw [sum_inner]; simp only [real_inner_smul_left]
          _ = inner ℝ (0 : EuclideanSpace ℝ (Fin n)) d := by rw [hzero]
          _ = 0 := inner_zero_left d
      have hex_pos : ∃ i₀ : Fin m, 0 < w i₀ := by
        by_contra! hall_le
        have : ∑ i : Fin m, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall_le i
        linarith
      obtain ⟨i₀, hi₀⟩ := hex_pos
      have hsum_neg : ∑ i : Fin m, w i * inner ℝ (gradient (fun x ↦ F x i) xStar) d < 0 := by
        calc ∑ i : Fin m, w i * inner ℝ (gradient (fun x ↦ F x i) xStar) d
            < ∑ _i : Fin m, (0 : ℝ) :=
              Finset.sum_lt_sum
                (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw_nn i) (hlt i).le)
                ⟨i₀, Finset.mem_univ i₀, mul_neg_of_pos_of_neg hi₀ (hlt i₀)⟩
          _ = 0 := by simp
      linarith

/-- On `Set.univ`, constrained feasible-direction Pareto stationarity coincides with
`Multiobjective.IsParetoCritical`. -/
theorem isConstrainedParetoStationary_univ_iff_isParetoCritical {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsConstrainedParetoStationary Set.univ F xStar ↔ Multiobjective.IsParetoCritical F xStar :=
  isConstrainedParetoStationary_univ_iff_isLiteralParetoStationary.trans
    isLiteralParetoStationary_univ_iff_isParetoCritical

private lemma convexOn_shifted_sq_coord0 (X : Set (EuclideanSpace ℝ (Fin 1)))
    (hX : Convex ℝ X) (c : ℝ) :
    ConvexOn ℝ X (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - c) ^ 2) := by
  refine ⟨hX, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hident :
      a * (x 0 - c) ^ 2 + b * (y 0 - c) ^ 2 - (a * x 0 + b * y 0 - c) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]

private lemma gradient_coord0_fin1 (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x = EuclideanSpace.single 0 1 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) =
      fun y ↦ inner ℝ (EuclideanSpace.single 0 1) y := by
    ext y
    simp [EuclideanSpace.inner_single_left]
  rw [heq]
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      inner ℝ (EuclideanSpace.single 0 1) y) (EuclideanSpace.single 0 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single 0 1)).hasFDerivAt
  exact hgrad.gradient

/-- Counterexample on `n = 1, m = 2` with `X = Set.univ`, `F x = ![0, (x 0) ^ 2]`, and
`xStar = EuclideanSpace.single 0 1`: all standing convex multi-objective assumptions
(`IsConvexMOP`), smoothness, literal Pareto stationarity, constrained Pareto stationarity, and
Pareto criticality hold at `xStar`, yet `xStar` is not Pareto optimal (`Multiobjective.IsEfficient`)
because `0` strictly improves the second objective while tying the first. -/
theorem counterexample_prop2_1_stationary_not_efficient :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![0, (x 0) ^ 2]
    let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsConvexMOP X F ∧
      (∀ i, Differentiable ℝ (fun x ↦ F x i)) ∧
      IsLiteralParetoStationary X F xStar ∧
      IsConstrainedParetoStationary X F xStar ∧
      Multiobjective.IsParetoCritical F xStar ∧
      ¬ Multiobjective.IsEfficient X F xStar := by
  dsimp only
  have hgrad0 : gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (EuclideanSpace.single 0 1) = 0 := by
    simp [gradient]
  have hlit : IsLiteralParetoStationary Set.univ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ![(0 : ℝ), (x 0) ^ 2])
      (EuclideanSpace.single 0 1) := by
    intro d _
    refine ⟨0, ?_⟩
    simp [hgrad0]
  refine ⟨⟨⟨0, Set.mem_univ 0⟩, convex_univ, ?_, ?_⟩, ?_, hlit,
    isConstrainedParetoStationary_univ_iff_isLiteralParetoStationary.mpr hlit,
    isLiteralParetoStationary_univ_iff_isParetoCritical.mp hlit, ?_⟩
  · intro i
    fin_cases i
    · simpa using convexOn_const (0 : ℝ) convex_univ
    · simpa using convexOn_shifted_sq_coord0 Set.univ convex_univ 0
  · intro i
    fin_cases i
    · refine ⟨0, ?_⟩
      rintro _ ⟨x, -, rfl⟩
      simp
    · refine ⟨0, ?_⟩
      rintro _ ⟨x, -, rfl⟩
      exact sq_nonneg (x 0)
  · intro i
    fin_cases i
    · exact differentiable_const 0
    · exact
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable.pow 2
  · intro hEff
    refine hEff.not_lt (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 1))) ?_
    rw [Pi.lt_def]
    refine ⟨fun i ↦ ?_, 1, ?_⟩
    · fin_cases i <;> simp
    · simp

/-- Counterexample on `n = 1, m = 2` with `X = {x | x 0 ∈ Set.Icc 1 2}`, `F x = ![x 0, x 0]`,
and `xStar = EuclideanSpace.single 0 2`: all standing convex multi-objective assumptions
(`IsConvexMOP`), feasibility, smoothness, and literal Pareto stationarity (`∀ d ∈ X`) hold at
`xStar`, yet `xStar` is neither weakly Pareto optimal nor Pareto optimal on `X`. -/
theorem counterexample_prop2_1_literal_direction_mismatch :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (1 : ℝ) 2}
    let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![x 0, x 0]
    let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    IsConvexMOP X F ∧
      xStar ∈ X ∧
      (∀ i, Differentiable ℝ (fun x ↦ F x i)) ∧
      IsLiteralParetoStationary X F xStar ∧
      ¬ Multiobjective.IsWeaklyEfficient X F xStar ∧
      ¬ Multiobjective.IsEfficient X F xStar := by
  dsimp only
  have hxStar : (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) ∈
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (1 : ℝ) 2} := by
    simp
  have hX_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (1 : ℝ) 2} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    exact ⟨by nlinarith, by nlinarith⟩
  have hnotW : ¬ Multiobjective.IsWeaklyEfficient
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (1 : ℝ) 2}
      (fun x ↦ ![x 0, x 0]) (EuclideanSpace.single 0 2) := by
    intro hW
    have hx1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∈
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (1 : ℝ) 2} := by simp
    refine hW.not_stronglyDominates hx1 fun i ↦ ?_
    fin_cases i <;> simp
  refine ⟨⟨⟨_, hxStar⟩, hX_conv, ?_, ?_⟩, hxStar, ?_, ?_, hnotW,
    fun hE ↦ hnotW hE.isWeaklyEfficient⟩
  · intro i
    fin_cases i
    · exact ⟨hX_conv, fun x _ y _ a b _ _ _ ↦ by
        simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, le_rfl]⟩
    · exact ⟨hX_conv, fun x _ y _ a b _ _ _ ↦ by
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, le_rfl]⟩
  · intro i
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    fin_cases i <;> exact hx.1
  · intro i
    fin_cases i <;>
      exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable
  · intro d hd
    refine ⟨0, ?_⟩
    have hgrad : gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ (![x 0, x 0] : Fin 2 → ℝ) 0)
        (EuclideanSpace.single 0 2) = EuclideanSpace.single 0 1 := gradient_coord0_fin1 _
    rw [hgrad]
    have hd1 : 1 ≤ d 0 := hd.1
    simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    linarith

private lemma inner_gradient_sub_le_of_convexOn_at {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {xStar x : E}
    (hstar : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t • x + (1 - t) • xStar) ≤ t * f x + (1 - t) * f xStar)
    (hdiff : DifferentiableAt ℝ f xStar) :
    inner ℝ (gradient f xStar) (x - xStar) ≤ f x - f xStar := by
  have hγ : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) (x - xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (xStar + t • (x - xStar)))
      (inner ℝ (gradient f xStar) (x - xStar)) 0 := by
    have hfderiv : HasFDerivAt f (innerSL ℝ (gradient f xStar)) xStar :=
      hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
    simpa [Function.comp_def] using hfderiv.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have hslope := hcomp.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (f (xStar + (0 + t) • (x - xStar)) - f (xStar + (0 : ℝ) • (x - xStar))) ≤
        f x - f xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : xStar + t • (x - xStar) = t • x + (1 - t) • xStar := by module
    have hineq := hstar t ⟨ht.1.le, ht.2.le⟩
    rw [← hpt] at hineq
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div, div_le_iff₀ ht.1]
    linarith
  exact le_of_tendsto hslope hev

/-- **Sharp characterization of constrained weak Pareto optimality for convex `(MOP)`**: when `X`
is convex and each objective `x ↦ F x i` is convex on `X` and differentiable at `xStar`, `xStar` is
weakly Pareto optimal on `X` if and only if `xStar` is constrained Pareto stationary on `X`. -/
theorem isWeaklyEfficient_iff_isConstrainedParetoStationary {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun x ↦ F x i) xStar)
    (hconv : ∀ i, ConvexOn ℝ X (fun x ↦ F x i)) :
    Multiobjective.IsWeaklyEfficient X F xStar ↔ IsConstrainedParetoStationary X F xStar := by
  constructor
  · intro hW
    refine ⟨hW.mem, fun x hx ↦ ?_⟩
    by_contra! hd
    have hγ : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) (x - xStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
    have hev_i : ∀ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] 0, F (xStar + t • (x - xStar)) i < F xStar i :=
      fun i ↦ by
        have hcomp : HasDerivAt (fun t : ℝ ↦ F (xStar + t • (x - xStar)) i)
            (inner ℝ (gradient (fun y ↦ F y i) xStar) (x - xStar)) 0 := by
          have hfderiv : HasFDerivAt (fun y ↦ F y i)
              (innerSL ℝ (gradient (fun y ↦ F y i) xStar)) xStar :=
            hasGradientAt_iff_hasFDerivAt.mp (hdiff i).hasGradientAt
          simpa [Function.comp_def] using hfderiv.comp_hasDerivAt_of_eq 0 hγ (by simp)
        have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
            t⁻¹ • (F (xStar + (0 + t) • (x - xStar)) i -
              F (xStar + (0 : ℝ) • (x - xStar)) i) < 0 :=
          hcomp.tendsto_slope_zero_right.eventually (Iio_mem_nhds (hd i))
        filter_upwards [hneg, self_mem_nhdsWithin] with t ht_neg ht_pos
        rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] at ht_neg
        have hsub : F (xStar + t • (x - xStar)) i - F xStar i < 0 := by
          have := mul_lt_mul_of_pos_left ht_neg ht_pos
          rwa [mul_div_cancel₀ _ ht_pos.ne', mul_zero] at this
        linarith
    have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Fin m, F (xStar + t • (x - xStar)) i < F xStar i :=
      Filter.eventually_all.mpr hev_i
    obtain ⟨t, ht_Ioo, ht_lt⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) hev_all).exists
    have hmem : xStar + t • (x - xStar) ∈ X := by
      have hcomb : xStar + t • (x - xStar) = (1 - t) • xStar + t • x := by module
      rw [hcomb]
      exact hX hW.mem hx (by linarith [ht_Ioo.2]) ht_Ioo.1.le (by ring)
    exact hW.not_stronglyDominates hmem ht_lt
  · rintro ⟨hxStar, hstat⟩
    refine ⟨hxStar, fun x hx hdom ↦ ?_⟩
    obtain ⟨i, hi⟩ := hstat x hx
    have hsub := inner_gradient_sub_le_of_convexOn_at
      (fun t ht ↦ (hconv i).2 hx hxStar ht.1 (sub_nonneg.mpr ht.2) (by ring)) (hdiff i)
    linarith [hdom i]

/-- **Sharp characterization of constrained Pareto optimality under strict convexity**: when
`0 < m` (`[NeZero m]`), `X` is convex, and each objective `x ↦ F x i` is strictly convex on `X`
and differentiable at `xStar`, `xStar` is Pareto optimal (`Multiobjective.IsEfficient`) on `X` if
and only if `xStar` is constrained Pareto stationary on `X`. -/
theorem isEfficient_iff_isConstrainedParetoStationary_of_strictConvexOn {n m : ℕ} [NeZero m]
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hX : Convex ℝ X)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun x ↦ F x i) xStar)
    (hstrict : ∀ i, StrictConvexOn ℝ X (fun x ↦ F x i)) :
    Multiobjective.IsEfficient X F xStar ↔ IsConstrainedParetoStationary X F xStar := by
  have hconv : ∀ i, ConvexOn ℝ X (fun x ↦ F x i) := fun i ↦ (hstrict i).convexOn
  constructor
  · intro hEff
    exact (isWeaklyEfficient_iff_isConstrainedParetoStationary hX hdiff hconv).mp
      hEff.isWeaklyEfficient
  · intro hstat
    have hW := (isWeaklyEfficient_iff_isConstrainedParetoStationary hX hdiff hconv).mpr hstat
    refine ⟨hW.mem, fun x hx hlt ↦ ?_⟩
    have hne : x ≠ xStar := fun h ↦ lt_irrefl _ (h ▸ hlt)
    have hle : ∀ i, F x i ≤ F xStar i := hlt.le
    let mid := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar
    have hmid_mem : mid ∈ X := hX hx hW.mem (by norm_num) (by norm_num) (by norm_num)
    refine hW.not_stronglyDominates hmid_mem fun i ↦ ?_
    have hsc := (hstrict i).2 hx hW.mem hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only [mid, smul_eq_mul] at hsc ⊢
    linarith [hle i]

/-! ### Pseudoconvexity and Mangasarian's convex-implies-pseudoconvex relation -/

/-- Contrapositive characterization bridging strict-decrease pseudoconvexity
(`f x₂ < f x₁ → inner ℝ (gradient f x₁) (x₂ - x₁) < 0`) to `Optimization.IsPseudoConvexOn`. -/
theorem isPseudoConvexOn_iff_lt_imp_inner_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → ℝ} :
    Optimization.IsPseudoConvexOn X f (gradient f) ↔
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, f x₂ < f x₁ → inner ℝ (gradient f x₁) (x₂ - x₁) < 0 := by
  simp only [Optimization.isPseudoConvexOn_iff]
  refine forall₂_congr fun x₁ _ ↦ forall₂_congr fun x₂ _ ↦ ?_
  constructor
  · intro h hlt
    by_contra! hge
    exact hlt.not_ge (h hge)
  · intro h hge
    by_contra! hlt
    exact (h hlt).not_ge hge

/-- Every function `f` that is convex on `X` and differentiable at every point of `X` is
pseudoconvex on `X` with respect to `gradient f`. -/
theorem convexOn_imp_isPseudoConvexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : Set E} {f : E → ℝ} (hf : ConvexOn ℝ X f)
    (hd : ∀ x ∈ X, DifferentiableAt ℝ f x) :
    Optimization.IsPseudoConvexOn X f (gradient f) := by
  intro x₁ hx₁ x₂ hx₂ hinner
  have hsub := inner_gradient_sub_le_of_convexOn_at
    (fun t ht ↦ hf.2 hx₂ hx₁ ht.1 (sub_nonneg.mpr ht.2) (by ring)) (hd x₁ hx₁)
  linarith

/-- Pointwise convexity of `f` at a base point `xBar ∈ X` over `X` in the sense of Mangasarian:
`X` is convex, `xBar ∈ X`, and every segment from `xBar` to `x ∈ X` satisfies Jensen's inequality
anchored at `xBar`. -/
def IsConvexAt {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) (f : E → ℝ) (xBar : E) :
    Prop :=
  Convex ℝ X ∧ xBar ∈ X ∧
    ∀ x ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t • x + (1 - t) • xBar) ≤ t * f x + (1 - t) * f xBar

/-- Definitional equality for `IsConvexAt`. -/
theorem isConvexAt_def {E : Type*} [AddCommGroup E] [Module ℝ E] (X : Set E) (f : E → ℝ)
    (xBar : E) :
    IsConvexAt X f xBar =
      (Convex ℝ X ∧ xBar ∈ X ∧
        ∀ x ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          f (t • x + (1 - t) • xBar) ≤ t * f x + (1 - t) * f xBar) := by
  rfl

/-- Logical characterization of `IsConvexAt`. -/
@[simp, grind =]
theorem isConvexAt_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {f : E → ℝ}
    {xBar : E} :
    IsConvexAt X f xBar ↔
      Convex ℝ X ∧ xBar ∈ X ∧
        ∀ x ∈ X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          f (t • x + (1 - t) • xBar) ≤ t * f x + (1 - t) * f xBar := by
  rfl

/-- Pointwise pseudoconvexity of `f` at `xBar ∈ X` over `X` in the sense of Mangasarian:
`xBar ∈ X` and for all `x ∈ X`, `f x < f xBar` implies
`inner ℝ (gradient f xBar) (x - xBar) < 0`. -/
def IsPseudoConvexAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (X : Set E) (f : E → ℝ) (xBar : E) : Prop :=
  xBar ∈ X ∧ ∀ x ∈ X, f x < f xBar → inner ℝ (gradient f xBar) (x - xBar) < 0

/-- Definitional equality for `IsPseudoConvexAt`. -/
theorem isPseudoConvexAt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : Set E) (f : E → ℝ) (xBar : E) :
    IsPseudoConvexAt X f xBar =
      (xBar ∈ X ∧ ∀ x ∈ X, f x < f xBar → inner ℝ (gradient f xBar) (x - xBar) < 0) := by
  rfl

/-- Logical characterization of `IsPseudoConvexAt`. -/
@[simp, grind =]
theorem isPseudoConvexAt_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : Set E} {f : E → ℝ} {xBar : E} :
    IsPseudoConvexAt X f xBar ↔
      xBar ∈ X ∧ ∀ x ∈ X, f x < f xBar → inner ℝ (gradient f xBar) (x - xBar) < 0 := by
  rfl

/-- Mangasarian's pointwise implication: if `f` is convex at `xBar ∈ X` and differentiable at
`xBar`, then `f` is pseudoconvex at `xBar`. -/
theorem IsConvexAt.isPseudoConvexAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : Set E} {f : E → ℝ} {xBar : E} (hconv : IsConvexAt X f xBar)
    (hdiff : DifferentiableAt ℝ f xBar) :
    IsPseudoConvexAt X f xBar := by
  refine ⟨hconv.2.1, fun x hx hlt ↦ ?_⟩
  have hsub := inner_gradient_sub_le_of_convexOn_at (hconv.2.2 x hx) hdiff
  linarith

/-- Smooth bounded-below function on `EuclideanSpace ℝ (Fin 1)` that is globally pseudoconvex on
`Set.univ` with respect to `gradient f` yet is not convex on `Set.univ`. -/
theorem exists_isPseudoConvexOn_not_convexOn :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      Differentiable ℝ f ∧
      BddBelow (f '' Set.univ) ∧
      Optimization.IsPseudoConvexOn Set.univ f (gradient f) ∧
      ¬ ConvexOn ℝ Set.univ f := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ Real.exp (-‖x‖ ^ 2 / 2) • x
  have hfd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x :=
    Optimization.hasLipschitzGrad_one_sub_exp.hasFDerivAt
  have hgrad_eq : gradient f = g := by
    ext x i
    have hg : HasGradientAt f (g x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hfd x
    rw [hg.gradient]
  refine ⟨f, fun x ↦ (hfd x).differentiableAt, ⟨0, ?_⟩, ?_, Optimization.not_convexOn_one_sub_exp⟩
  · rintro _ ⟨x, -, rfl⟩
    have hexp_le : Real.exp (-‖x‖ ^ 2 / 2) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        zero_le_two)
    linarith
  · rw [hgrad_eq]
    exact Optimization.isPseudoConvex_one_sub_exp.isPseudoConvexOn Set.univ

/-- Pointwise separation on the open set `Set.univ` in `EuclideanSpace ℝ (Fin 1)`: there exist a
differentiable function `f` and `xBar ∈ Set.univ` such that `f` is pseudoconvex at `xBar` yet not
convex at `xBar`. -/
theorem exists_isPseudoConvexAt_not_isConvexAt :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (xBar : EuclideanSpace ℝ (Fin 1)),
      IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      DifferentiableAt ℝ f xBar ∧
      IsPseudoConvexAt Set.univ f xBar ∧
      ¬ IsConvexAt Set.univ f xBar := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.exp (-‖x‖ ^ 2 / 2)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ Real.exp (-‖x‖ ^ 2 / 2) • x
  have hfd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x :=
    Optimization.hasLipschitzGrad_one_sub_exp.hasFDerivAt
  have hgrad_eq : gradient f = g := by
    ext x i
    have hg : HasGradientAt f (g x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hfd x
    rw [hg.gradient]
  have hpc_on : Optimization.IsPseudoConvexOn Set.univ f (gradient f) := by
    rw [hgrad_eq]
    exact Optimization.isPseudoConvex_one_sub_exp.isPseudoConvexOn Set.univ
  refine ⟨f, 0, isOpen_univ, (hfd 0).differentiableAt,
    ⟨Set.mem_univ 0, fun x hx hlt ↦
      (isPseudoConvexOn_iff_lt_imp_inner_neg.mp hpc_on) 0 (Set.mem_univ 0) x hx hlt⟩, ?_⟩
  intro hconv_at
  let p : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 4
  have hp_norm : ‖p‖ = 4 := by simp [p]
  have hmid := hconv_at.2.2 p (Set.mem_univ p) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hmid_norm : ‖(1 / 2 : ℝ) • p + (1 - 1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
    rw [smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (by norm_num), hp_norm]
    norm_num
  have hval_mid : f ((1 / 2 : ℝ) • p + (1 - 1 / 2 : ℝ) • 0) = 1 - Real.exp (-2) := by
    dsimp only [f]; rw [hmid_norm]; norm_num
  have hval_p : f p = 1 - Real.exp (-8) := by
    dsimp only [f]; rw [hp_norm]; norm_num
  have hval_0 : f 0 = 0 := by simp [f]
  rw [hval_mid, hval_p, hval_0] at hmid
  have hexp2 : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    calc (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      _ < 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul hexp1 hexp1.le (by norm_num) (Real.exp_pos 1).le
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  linarith [Real.exp_pos (-8)]

/-! ### Scalarization monotonicity on outcome sets -/

/-- A scalarization function `φ : (Fin m → ℝ) → ℝ` is nondecreasing on `Y` when `y₂ ≤ y₁` in
`Y` implies `φ y₂ ≤ φ y₁`. -/
def IsNondecreasingOn {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (Y : Set (Fin m → ℝ)) : Prop :=
  MonotoneOn φ Y

/-- Definitional equality for `IsNondecreasingOn`. -/
theorem isNondecreasingOn_def {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (Y : Set (Fin m → ℝ)) :
    IsNondecreasingOn φ Y = MonotoneOn φ Y := by rfl

/-- Pointwise dominance characterization of `IsNondecreasingOn`. -/
@[simp, grind =]
theorem isNondecreasingOn_iff {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {Y : Set (Fin m → ℝ)} :
    IsNondecreasingOn φ Y ↔ ∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → y₂ ≤ y₁ → φ y₂ ≤ φ y₁ :=
  ⟨fun h _ hy₁ _ hy₂ hle ↦ h hy₂ hy₁ hle, fun h _ hy₂ _ hy₁ hle ↦ h hy₁ hy₂ hle⟩

/-- Equivalence between `IsNondecreasingOn` and `MonotoneOn`. -/
theorem isNondecreasingOn_iff_monotoneOn {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {Y : Set (Fin m → ℝ)} :
    IsNondecreasingOn φ Y ↔ MonotoneOn φ Y := by rfl

/-- Subset restriction for `IsNondecreasingOn`. -/
theorem IsNondecreasingOn.mono {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {Y₁ Y₂ : Set (Fin m → ℝ)}
    (h : IsNondecreasingOn φ Y₂) (hsub : Y₁ ⊆ Y₂) : IsNondecreasingOn φ Y₁ :=
  MonotoneOn.mono h hsub

/-- A scalarization function `φ : (Fin m → ℝ) → ℝ` is weakly increasing on `Y` when strong
dominance `StronglyDominates y₂ y₁` on `Y` implies `φ y₂ ≤ φ y₁`. -/
def IsWeaklyIncreasingOn {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (Y : Set (Fin m → ℝ)) : Prop :=
  ∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → Multiobjective.StronglyDominates y₂ y₁ → φ y₂ ≤ φ y₁

/-- Definitional equality for `IsWeaklyIncreasingOn`. -/
theorem isWeaklyIncreasingOn_def {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (Y : Set (Fin m → ℝ)) :
    IsWeaklyIncreasingOn φ Y =
      (∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → Multiobjective.StronglyDominates y₂ y₁ → φ y₂ ≤ φ y₁) := by
  rfl

/-- Logical characterization of `IsWeaklyIncreasingOn`. -/
@[simp, grind =]
theorem isWeaklyIncreasingOn_iff {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {Y : Set (Fin m → ℝ)} :
    IsWeaklyIncreasingOn φ Y ↔
      ∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → Multiobjective.StronglyDominates y₂ y₁ → φ y₂ ≤ φ y₁ := by
  rfl

/-- Subset restriction for `IsWeaklyIncreasingOn`. -/
theorem IsWeaklyIncreasingOn.mono {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {Y₁ Y₂ : Set (Fin m → ℝ)}
    (h : IsWeaklyIncreasingOn φ Y₂) (hsub : Y₁ ⊆ Y₂) : IsWeaklyIncreasingOn φ Y₁ :=
  fun _ hy₁ _ hy₂ hdom ↦ h (hsub hy₁) (hsub hy₂) hdom

/-- A scalarization function `φ : (Fin m → ℝ) → ℝ` is monotonically increasing on `Y` when strong
dominance `StronglyDominates y₂ y₁` on `Y` implies strict inequality `φ y₂ < φ y₁`. -/
def IsMonotonicallyIncreasingOn {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (Y : Set (Fin m → ℝ)) : Prop :=
  ∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → Multiobjective.StronglyDominates y₂ y₁ → φ y₂ < φ y₁

/-- Definitional equality for `IsMonotonicallyIncreasingOn`. -/
theorem isMonotonicallyIncreasingOn_def {m : ℕ} (φ : (Fin m → ℝ) → ℝ) (Y : Set (Fin m → ℝ)) :
    IsMonotonicallyIncreasingOn φ Y =
      (∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → Multiobjective.StronglyDominates y₂ y₁ → φ y₂ < φ y₁) := by
  rfl

/-- Logical characterization of `IsMonotonicallyIncreasingOn`. -/
@[simp, grind =]
theorem isMonotonicallyIncreasingOn_iff {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {Y : Set (Fin m → ℝ)} :
    IsMonotonicallyIncreasingOn φ Y ↔
      ∀ ⦃y₁⦄, y₁ ∈ Y → ∀ ⦃y₂⦄, y₂ ∈ Y → Multiobjective.StronglyDominates y₂ y₁ → φ y₂ < φ y₁ := by
  rfl

/-- Subset restriction for `IsMonotonicallyIncreasingOn`. -/
theorem IsMonotonicallyIncreasingOn.mono {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {Y₁ Y₂ : Set (Fin m → ℝ)}
    (h : IsMonotonicallyIncreasingOn φ Y₂) (hsub : Y₁ ⊆ Y₂) : IsMonotonicallyIncreasingOn φ Y₁ :=
  fun _ hy₁ _ hy₂ hdom ↦ h (hsub hy₁) (hsub hy₂) hdom

/-- Every nondecreasing scalarization on `Y` is weakly increasing on `Y`. -/
theorem IsNondecreasingOn.isWeaklyIncreasingOn {m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    {Y : Set (Fin m → ℝ)} (h : IsNondecreasingOn φ Y) : IsWeaklyIncreasingOn φ Y :=
  fun _ hy₁ _ hy₂ hdom ↦ h hy₂ hy₁ hdom.le

/-- Every monotonically increasing scalarization on `Y` is weakly increasing on `Y`. -/
theorem IsMonotonicallyIncreasingOn.isWeaklyIncreasingOn {m : ℕ} {φ : (Fin m → ℝ) → ℝ}
    {Y : Set (Fin m → ℝ)} (h : IsMonotonicallyIncreasingOn φ Y) : IsWeaklyIncreasingOn φ Y :=
  fun _ hy₁ _ hy₂ hdom ↦ (h hy₁ hy₂ hdom).le

/-! ### Connected convex benchmark `CVX1` -/

/-- Feasible interval `[0, 1]` embedded in `EuclideanSpace ℝ (Fin 1)` for the `CVX1` benchmark. -/
def cvx1Set : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional equality for `cvx1Set`. -/
theorem cvx1Set_def :
    cvx1Set = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `cvx1Set`. -/
@[simp, grind =]
theorem mem_cvx1Set_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ cvx1Set ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Two-objective map `x ↦ (x₀, (x₀ - 1)²)` of the `CVX1` benchmark. -/
def cvx1Obj (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ := ![x 0, (x 0 - 1) ^ 2]

/-- Definitional equality for `cvx1Obj`. -/
theorem cvx1Obj_def :
    cvx1Obj = fun x : EuclideanSpace ℝ (Fin 1) ↦ ![x 0, (x 0 - 1) ^ 2] := by rfl

/-- Evaluation formula for `cvx1Obj`. -/
@[simp, grind =]
theorem cvx1Obj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    cvx1Obj x = ![x 0, (x 0 - 1) ^ 2] := by rfl

/-- First coordinate of `cvx1Obj`. -/
theorem cvx1Obj_zero (x : EuclideanSpace ℝ (Fin 1)) : cvx1Obj x 0 = x 0 := by rfl

/-- Second coordinate of `cvx1Obj`. -/
theorem cvx1Obj_one (x : EuclideanSpace ℝ (Fin 1)) : cvx1Obj x 1 = (x 0 - 1) ^ 2 := by rfl

/-- Differentiability of both coordinates of `cvx1Obj`. -/
theorem differentiable_cvx1Obj (i : Fin 2) : Differentiable ℝ (fun x ↦ cvx1Obj x i) := by
  have hp0 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable
  fin_cases i
  · exact hp0
  · exact (hp0.sub (differentiable_const 1)).pow 2

/-- Compactness of the feasible set `cvx1Set`. -/
theorem isCompact_cvx1Set : IsCompact cvx1Set := by
  have heq : cvx1Set =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_cvx1Set_iff, Set.mem_image]
    refine ⟨fun hx ↦ ⟨x 0, hx, ?_⟩, ?_⟩
    · ext i; fin_cases i; simp
    · rintro ⟨t, ht, rfl⟩; simpa using ht
  rw [heq]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

/-- The `CVX1` benchmark satisfies all standing convex multi-objective assumptions
(`IsConvexMOP`). -/
theorem isConvexMOP_cvx1 : IsConvexMOP cvx1Set cvx1Obj := by
  have hconv : Convex ℝ cvx1Set := by
    intro x hx y hy a b ha hb hab
    simp only [mem_cvx1Set_iff, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨⟨0, by simp⟩, hconv, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨hconv, fun x _ y _ a b _ _ _ ↦ ?_⟩
      change (a • x + b • y) 0 ≤ a * x 0 + b * y 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, le_rfl]
    · simpa [cvx1Obj_apply] using convexOn_shifted_sq_coord0 cvx1Set hconv 1
  · intro i
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    fin_cases i
    · exact hx.1
    · exact sq_nonneg (x 0 - 1)

/-- Every feasible point in `cvx1Set` is Pareto optimal for `cvx1Obj`:
`Multiobjective.paretoSet cvx1Set cvx1Obj = cvx1Set`. -/
theorem paretoSet_cvx1 : Multiobjective.paretoSet cvx1Set cvx1Obj = cvx1Set := by
  refine Set.Subset.antisymm (Multiobjective.paretoSet_subset cvx1Set cvx1Obj) fun x hx ↦ ?_
  rw [Multiobjective.mem_paretoSet_iff, Multiobjective.isEfficient_iff]
  refine ⟨hx, fun y hy hlt ↦ ?_⟩
  rw [Pi.lt_def] at hlt
  obtain ⟨hle, i, hi⟩ := hlt
  have h0 : y 0 ≤ x 0 := by simpa [cvx1Obj_apply] using hle 0
  have h1 : (y 0 - 1) ^ 2 ≤ (x 0 - 1) ^ 2 := by simpa [cvx1Obj_apply] using hle 1
  have hx1 : x 0 ≤ 1 := hx.2
  have hy1 : y 0 ≤ 1 := hy.2
  fin_cases i
  · have hlt0 : y 0 < x 0 := by simpa [cvx1Obj_apply] using hi
    nlinarith
  · have hlt1 : (y 0 - 1) ^ 2 < (x 0 - 1) ^ 2 := by simpa [cvx1Obj_apply] using hi
    nlinarith

/-- Every feasible point in `cvx1Set` is weakly Pareto optimal for `cvx1Obj`:
`Multiobjective.weakParetoSet cvx1Set cvx1Obj = cvx1Set`. -/
theorem weakParetoSet_cvx1 : Multiobjective.weakParetoSet cvx1Set cvx1Obj = cvx1Set := by
  refine Set.Subset.antisymm (Multiobjective.weakParetoSet_subset cvx1Set cvx1Obj) ?_
  calc cvx1Set = Multiobjective.paretoSet cvx1Set cvx1Obj := paretoSet_cvx1.symm
    _ ⊆ Multiobjective.weakParetoSet cvx1Set cvx1Obj :=
      Multiobjective.paretoSet_subset_weakParetoSet cvx1Set cvx1Obj

/-- Every feasible point in `cvx1Set` is constrained Pareto stationary for `cvx1Obj`. -/
theorem isConstrainedParetoStationary_cvx1 {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ cvx1Set) :
    IsConstrainedParetoStationary cvx1Set cvx1Obj x := by
  have hW : Multiobjective.IsWeaklyEfficient cvx1Set cvx1Obj x := by
    rw [← Multiobjective.mem_weakParetoSet_iff, weakParetoSet_cvx1]
    exact hx
  exact (isWeaklyEfficient_iff_isConstrainedParetoStationary isConvexMOP_cvx1.convex
    (fun i ↦ (differentiable_cvx1Obj i).differentiableAt) isConvexMOP_cvx1.convexOn).mp hW

end Papers.arxiv_2402_05955
