module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Maria Pacurar, Ovidiu Popescu,
   "Fixed points for three point generalized orbital triangular contractions", arXiv:2404.15682,
   https://arxiv.org/abs/2404.15682. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2404_15682.Preliminaries

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Generalized Orbital Triangular Contractions

Formalization of generalized orbital triangular contractions, their fixed-point and Picard orbit
convergence theorem on complete metric spaces without periodic points of prime period $2$, and the
comparison and separating counterexamples against Banach contractions and triangle-perimeter
contractions.

## Main declarations

- `Papers.arxiv_2404_15682.IsGenOrbitalTriangularContractionWith`,
  `Papers.arxiv_2404_15682.IsGenOrbitalTriangularContraction`: three-point generalized orbital
  triangular contraction predicates and triangle-perimeter equivalence.
- `Papers.arxiv_2404_15682.IsBanachContractionWith.isGenOrbitalTriangularWith`,
  `Papers.arxiv_2404_15682.IsBanachContraction.isGenOrbitalTriangular`,
  `Papers.arxiv_2404_15682.contractingWith_isGenOrbitalTriangular`: every Banach contraction is a
  generalized orbital triangular contraction.
- `Papers.arxiv_2404_15682.IsStrictOrbitalTriangularWith`,
  `Papers.arxiv_2404_15682.IsStrictOrbitalTriangular`,
  `Papers.arxiv_2404_15682.exists_trianglePerimeterContraction_not_genOrbitalTriangular`: strict
  orbital variant with $x \ne Tx$, inclusion of triangle-perimeter contractions, and separation
  via `equilateralTwoFixedMap`.
- `Papers.arxiv_2404_15682.IsGenOrbitalTriangularContractionWith.existsUnique_fixedPt`,
  `Papers.arxiv_2404_15682.IsGenOrbitalTriangularContractionWith.fixedPoint`,
  `Papers.arxiv_2404_15682.IsGenOrbitalTriangularContractionWith.tendsto_iterate`,
  `Papers.arxiv_2404_15682.IsGenOrbitalTriangularContraction.existsUnique_fixedPt`,
  `Papers.arxiv_2404_15682.IsGenOrbitalTriangularContraction.fixedPoint`,
  `Papers.arxiv_2404_15682.IsGenOrbitalTriangularContraction.tendsto_iterate`: existence and
  uniqueness of fixed points and global Picard orbit convergence in the absence of prime period-$2$
  points.
- `Papers.arxiv_2404_15682.exists_strictOrbitalTriangular_many_fixedPts`: multiplicity of fixed
  points under the strict orbital condition $x \ne Tx$.
- `Papers.arxiv_2404_15682.unitIntervalJumpMap`,
  `Papers.arxiv_2404_15682.exists_discontinuous_genOrbitalTriangular`,
  `Papers.arxiv_2404_15682.exists_genOrbitalTriangular_not_banach_not_perimeter`: discontinuous
  generalized orbital triangular contraction on $[0, 1]$ separating the class from Banach and
  triangle-perimeter contractions.

## Source correspondence

- Source preprint: `arXiv:2404.15682`, Section 3 (Generalized orbital triangular contractions).
- Definition 3.1: `IsGenOrbitalTriangularContractionWith`,
  `IsGenOrbitalTriangularContraction`,
  `isGenOrbitalTriangularContractionWith_iff_trianglePerimeter`.
- Remark 3.1: `IsBanachContractionWith.isGenOrbitalTriangularWith`,
  `IsBanachContraction.isGenOrbitalTriangular`, `contractingWith_isGenOrbitalTriangular`.
- Remark 3.2: `IsStrictOrbitalTriangularWith`, `IsStrictOrbitalTriangular`,
  `IsTrianglePerimeterContractionWith.isStrictOrbitalTriangularWith`,
  `IsTrianglePerimeterContraction.isStrictOrbitalTriangular`,
  `exists_trianglePerimeterContraction_not_genOrbitalTriangular`.
- Theorem 3.1:
  `IsGenOrbitalTriangularContractionWith.existsUnique_fixedPt`,
  `IsGenOrbitalTriangularContractionWith.fixedPoint`,
  `IsGenOrbitalTriangularContractionWith.tendsto_iterate_fixedPt`,
  `IsGenOrbitalTriangularContractionWith.tendsto_iterate`,
  `IsGenOrbitalTriangularContraction.existsUnique_fixedPt`,
  `IsGenOrbitalTriangularContraction.fixedPoint`,
  `IsGenOrbitalTriangularContraction.tendsto_iterate_fixedPt`,
  `IsGenOrbitalTriangularContraction.tendsto_iterate`.
- Remark 3.3: `exists_strictOrbitalTriangular_many_fixedPts`.
- Remark 3.4: `unitIntervalJumpMap`, `coe_unitIntervalJumpMap`,
  `not_continuous_unitIntervalJumpMap`, `isGenOrbitalTriangularWith_unitIntervalJumpMap`,
  `isGenOrbitalTriangular_unitIntervalJumpMap`, `minimalPeriod_ne_two_unitIntervalJumpMap`,
  `fixedPoints_unitIntervalJumpMap`, `exists_discontinuous_genOrbitalTriangular`.
- Remark 3.5: `not_isBanachContraction_unitIntervalJumpMap`,
  `not_isTrianglePerimeterContraction_unitIntervalJumpMap`,
  `exists_genOrbitalTriangular_not_banach_not_perimeter`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15682

open Filter Function
open scoped Topology NNReal

section Definitions

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized orbital triangular
contraction* with constant $\alpha \in [0, 1)$ if
$$d(Tx, T^2 x) + d(T^2 x, Ty) + d(Ty, Tx) \le \alpha \bigl(d(x, Tx) + d(Tx, y) + d(y, x)\bigr)$$
for all $x, y \in X$ satisfying $x \ne y$ and $y \ne Tx$. -/
def IsGenOrbitalTriangularContractionWith {X : Type*} [PseudoMetricSpace X] (α : ℝ)
    (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧
    ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
      dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
        α * (dist x (T x) + dist (T x) y + dist y x)

/-- Explicit unfolding identity for `IsGenOrbitalTriangularContractionWith α T`. -/
lemma isGenOrbitalTriangularContractionWith_def {X : Type*} [PseudoMetricSpace X] (α : ℝ)
    (T : X → X) :
    IsGenOrbitalTriangularContractionWith α T =
      (0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            α * (dist x (T x) + dist (T x) y + dist y x)) :=
  rfl

/-- Unfolding characterization of `IsGenOrbitalTriangularContractionWith α T`. -/
@[grind =]
lemma isGenOrbitalTriangularContractionWith_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} :
    IsGenOrbitalTriangularContractionWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            α * (dist x (T x) + dist (T x) y + dist y x) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized orbital triangular
contraction* if it satisfies `IsGenOrbitalTriangularContractionWith α T` for some
$\alpha \in [0, 1)$. -/
def IsGenOrbitalTriangularContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ α : ℝ, IsGenOrbitalTriangularContractionWith α T

/-- Explicit unfolding identity for `IsGenOrbitalTriangularContraction T`. -/
lemma isGenOrbitalTriangularContraction_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsGenOrbitalTriangularContraction T =
      ∃ α : ℝ, IsGenOrbitalTriangularContractionWith α T :=
  rfl

/-- Unfolding characterization of `IsGenOrbitalTriangularContraction T`. -/
@[grind =]
lemma isGenOrbitalTriangularContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGenOrbitalTriangularContraction T ↔
      ∃ α : ℝ, IsGenOrbitalTriangularContractionWith α T :=
  Iff.rfl

/-- Equivalence expressing `IsGenOrbitalTriangularContractionWith α T` in terms of
`trianglePerimeter`. -/
theorem isGenOrbitalTriangularContractionWith_iff_trianglePerimeter {X : Type*}
    [PseudoMetricSpace X] {α : ℝ} {T : X → X} :
    IsGenOrbitalTriangularContractionWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
          trianglePerimeter (T x) (T^[2] x) (T y) ≤ α * trianglePerimeter x (T x) y := by
  rw [isGenOrbitalTriangularContractionWith_iff]
  simp only [trianglePerimeter_eq_add_dist_comm]

/-- Equivalence expressing `IsGenOrbitalTriangularContraction T` in terms of
`trianglePerimeter`. -/
theorem isGenOrbitalTriangularContraction_iff_trianglePerimeter {X : Type*}
    [PseudoMetricSpace X] {T : X → X} :
    IsGenOrbitalTriangularContraction T ↔
      ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x →
          trianglePerimeter (T x) (T^[2] x) (T y) ≤ α * trianglePerimeter x (T x) y := by
  simp only [isGenOrbitalTriangularContraction_iff,
    isGenOrbitalTriangularContractionWith_iff_trianglePerimeter]

namespace IsGenOrbitalTriangularContractionWith

variable {X : Type*} [PseudoMetricSpace X] {α : ℝ} {T : X → X}

/-- Nonnegativity of the contraction constant $\alpha \ge 0$. -/
theorem alpha_nonneg (hT : IsGenOrbitalTriangularContractionWith α T) : 0 ≤ α :=
  (isGenOrbitalTriangularContractionWith_iff.mp hT).1

/-- Strict upper bound $\alpha < 1$ on the contraction constant. -/
theorem alpha_lt_one (hT : IsGenOrbitalTriangularContractionWith α T) : α < 1 :=
  (isGenOrbitalTriangularContractionWith_iff.mp hT).2.1

/-- Orbital perimeter contraction inequality for $x \ne y$ and $y \ne Tx$. -/
theorem bound (hT : IsGenOrbitalTriangularContractionWith α T) {x y : X}
    (hxy : x ≠ y) (hyTx : y ≠ T x) :
    dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
      α * (dist x (T x) + dist (T x) y + dist y x) :=
  (isGenOrbitalTriangularContractionWith_iff.mp hT).2.2 hxy hyTx

/-- Triangle-perimeter form of the orbital contraction inequality for $x \ne y$ and $y \ne Tx$. -/
theorem trianglePerimeter_bound (hT : IsGenOrbitalTriangularContractionWith α T) {x y : X}
    (hxy : x ≠ y) (hyTx : y ≠ T x) :
    trianglePerimeter (T x) (T^[2] x) (T y) ≤ α * trianglePerimeter x (T x) y :=
  (isGenOrbitalTriangularContractionWith_iff_trianglePerimeter.mp hT).2.2 hxy hyTx

/-- Forget the explicit constant $\alpha$ to obtain `IsGenOrbitalTriangularContraction T`. -/
theorem isGenOrbitalTriangularContraction (hT : IsGenOrbitalTriangularContractionWith α T) :
    IsGenOrbitalTriangularContraction T :=
  isGenOrbitalTriangularContraction_iff.mpr ⟨α, hT⟩

end IsGenOrbitalTriangularContractionWith

end Definitions

section BanachBridge

/-- Every Banach contraction with constant $C \in [0, 1)$ is a generalized orbital triangular
contraction with the same constant $C$. -/
theorem IsBanachContractionWith.isGenOrbitalTriangularWith {X : Type*} [PseudoMetricSpace X]
    {C : ℝ} {T : X → X} (hT : IsBanachContractionWith C T) :
    IsGenOrbitalTriangularContractionWith C T := by
  obtain ⟨hC₀, hC₁, hdist⟩ := isBanachContractionWith_iff.mp hT
  refine isGenOrbitalTriangularContractionWith_iff.mpr ⟨hC₀, hC₁, fun x y _ _ ↦ ?_⟩
  have h1 : dist (T x) (T^[2] x) ≤ C * dist x (T x) := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hdist x (T x)
  have h2 : dist (T^[2] x) (T y) ≤ C * dist (T x) y := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hdist (T x) y
  have h3 : dist (T y) (T x) ≤ C * dist y x := hdist y x
  linarith

/-- Every Banach contraction on a pseudometric space is a generalized orbital triangular
contraction. -/
theorem IsBanachContraction.isGenOrbitalTriangular {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : IsBanachContraction T) :
    IsGenOrbitalTriangularContraction T := by
  obtain ⟨C, hC⟩ := isBanachContraction_iff.mp hT
  exact hC.isGenOrbitalTriangularWith.isGenOrbitalTriangularContraction

/-- Every `ContractingWith` self-map on a metric space is a generalized orbital triangular
contraction with constant `K`. -/
theorem contractingWith_isGenOrbitalTriangularWith {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) :
    IsGenOrbitalTriangularContractionWith (K : ℝ) T :=
  (isBanachContractionWith_iff_contractingWith.mpr
    ⟨K.coe_nonneg, hT⟩).isGenOrbitalTriangularWith

/-- Every `ContractingWith` self-map on a metric space satisfies
`IsGenOrbitalTriangularContraction`. -/
theorem contractingWith_isGenOrbitalTriangular {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (hT : ContractingWith K T) :
    IsGenOrbitalTriangularContraction T :=
  (contractingWith_isGenOrbitalTriangularWith hT).isGenOrbitalTriangularContraction

end BanachBridge

section StrictOrbitalVariant

/-- Strict orbital triangular contraction predicate with parameter $\alpha \in [0, 1)$, requiring
$$d(Tx, T^2 x) + d(T^2 x, Ty) + d(Ty, Tx) \le \alpha \bigl(d(x, Tx) + d(Tx, y) + d(y, x)\bigr)$$
for all pairwise distinct points $x, y, Tx \in X$ (adding $x \ne Tx$). -/
def IsStrictOrbitalTriangularWith {X : Type*} [PseudoMetricSpace X] (α : ℝ)
    (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧
    ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x → x ≠ T x →
      dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
        α * (dist x (T x) + dist (T x) y + dist y x)

/-- Explicit unfolding identity for `IsStrictOrbitalTriangularWith α T`. -/
lemma isStrictOrbitalTriangularWith_def {X : Type*} [PseudoMetricSpace X] (α : ℝ)
    (T : X → X) :
    IsStrictOrbitalTriangularWith α T =
      (0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x → x ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            α * (dist x (T x) + dist (T x) y + dist y x)) :=
  rfl

/-- Unfolding characterization of `IsStrictOrbitalTriangularWith α T`. -/
@[grind =]
lemma isStrictOrbitalTriangularWith_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} :
    IsStrictOrbitalTriangularWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x → x ≠ T x →
          dist (T x) (T^[2] x) + dist (T^[2] x) (T y) + dist (T y) (T x) ≤
            α * (dist x (T x) + dist (T x) y + dist y x) :=
  Iff.rfl

/-- Existential strict orbital triangular contraction predicate on a pseudometric space. -/
def IsStrictOrbitalTriangular {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ α : ℝ, IsStrictOrbitalTriangularWith α T

/-- Explicit unfolding identity for `IsStrictOrbitalTriangular T`. -/
lemma isStrictOrbitalTriangular_def {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    IsStrictOrbitalTriangular T = ∃ α : ℝ, IsStrictOrbitalTriangularWith α T :=
  rfl

/-- Unfolding characterization of `IsStrictOrbitalTriangular T`. -/
@[grind =]
lemma isStrictOrbitalTriangular_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsStrictOrbitalTriangular T ↔ ∃ α : ℝ, IsStrictOrbitalTriangularWith α T :=
  Iff.rfl

/-- Equivalence expressing `IsStrictOrbitalTriangularWith α T` in terms of
`trianglePerimeter`. -/
theorem isStrictOrbitalTriangularWith_iff_trianglePerimeter {X : Type*}
    [PseudoMetricSpace X] {α : ℝ} {T : X → X} :
    IsStrictOrbitalTriangularWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y : X⦄, x ≠ y → y ≠ T x → x ≠ T x →
          trianglePerimeter (T x) (T^[2] x) (T y) ≤ α * trianglePerimeter x (T x) y := by
  rw [isStrictOrbitalTriangularWith_iff]
  simp only [trianglePerimeter_eq_add_dist_comm]

/-- Every generalized orbital triangular contraction satisfies the strict orbital condition with
the same constant $\alpha$. -/
theorem IsGenOrbitalTriangularContractionWith.isStrictOrbitalTriangularWith {X : Type*}
    [PseudoMetricSpace X] {α : ℝ} {T : X → X}
    (hT : IsGenOrbitalTriangularContractionWith α T) :
    IsStrictOrbitalTriangularWith α T :=
  isStrictOrbitalTriangularWith_iff.mpr
    ⟨hT.alpha_nonneg, hT.alpha_lt_one, fun _ _ hxy hyTx _ ↦ hT.bound hxy hyTx⟩

/-- Every generalized orbital triangular contraction satisfies `IsStrictOrbitalTriangular`. -/
theorem IsGenOrbitalTriangularContraction.isStrictOrbitalTriangular {X : Type*}
    [PseudoMetricSpace X] {T : X → X} (hT : IsGenOrbitalTriangularContraction T) :
    IsStrictOrbitalTriangular T := by
  obtain ⟨α, hα⟩ := isGenOrbitalTriangularContraction_iff.mp hT
  exact isStrictOrbitalTriangular_iff.mpr ⟨α, hα.isStrictOrbitalTriangularWith⟩

/-- Every triangle-perimeter contraction with constant $\alpha$ satisfies
`IsStrictOrbitalTriangularWith α T`. -/
theorem IsTrianglePerimeterContractionWith.isStrictOrbitalTriangularWith {X : Type*}
    [PseudoMetricSpace X] {α : ℝ} {T : X → X}
    (hT : IsTrianglePerimeterContractionWith α T) :
    IsStrictOrbitalTriangularWith α T := by
  obtain ⟨hα₀, hα₁, hbound⟩ := isTrianglePerimeterContractionWith_iff.mp hT
  refine isStrictOrbitalTriangularWith_iff_trianglePerimeter.mpr
    ⟨hα₀, hα₁, fun x y hxy hyTx hxTx ↦ ?_⟩
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
    hbound hxTx hyTx.symm hxy

/-- Every triangle-perimeter contraction satisfies `IsStrictOrbitalTriangular`. -/
theorem IsTrianglePerimeterContraction.isStrictOrbitalTriangular {X : Type*}
    [PseudoMetricSpace X] {T : X → X} (hT : IsTrianglePerimeterContraction T) :
    IsStrictOrbitalTriangular T := by
  obtain ⟨α, hα⟩ := isTrianglePerimeterContraction_iff.mp hT
  exact isStrictOrbitalTriangular_iff.mpr
    ⟨α, IsTrianglePerimeterContractionWith.isStrictOrbitalTriangularWith hα⟩

/-- The two-fixed-point equilateral map `equilateralTwoFixedMap` satisfies
`IsStrictOrbitalTriangularWith (2 / 3)`. -/
theorem isStrictOrbitalTriangularWith_equilateralTwoFixedMap :
    IsStrictOrbitalTriangularWith (2 / 3) equilateralTwoFixedMap :=
  IsTrianglePerimeterContractionWith.isStrictOrbitalTriangularWith
    isTrianglePerimeterContractionWith_equilateralTwoFixedMap

/-- The two-fixed-point equilateral map `equilateralTwoFixedMap` satisfies
`IsStrictOrbitalTriangular`. -/
theorem isStrictOrbitalTriangular_equilateralTwoFixedMap :
    IsStrictOrbitalTriangular equilateralTwoFixedMap :=
  isStrictOrbitalTriangular_iff.mpr ⟨2 / 3, isStrictOrbitalTriangularWith_equilateralTwoFixedMap⟩

/-- The two-fixed-point equilateral map `equilateralTwoFixedMap` is not a generalized orbital
triangular contraction for any parameter $\alpha \in \mathbb{R}$. -/
theorem not_isGenOrbitalTriangularWith_equilateralTwoFixedMap (α : ℝ) :
    ¬ IsGenOrbitalTriangularContractionWith α equilateralTwoFixedMap := by
  intro h
  have hbound := h.bound (x := EquilateralThreePoint.a) (y := EquilateralThreePoint.b)
    (by decide) (by simp)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    equilateralTwoFixedMap_a, equilateralTwoFixedMap_b, EquilateralThreePoint.dist_eq,
    reduceCtorEq, ↓reduceIte] at hbound
  linarith [h.alpha_lt_one]

/-- The two-fixed-point equilateral map `equilateralTwoFixedMap` is not a generalized orbital
triangular contraction. -/
theorem not_isGenOrbitalTriangular_equilateralTwoFixedMap :
    ¬ IsGenOrbitalTriangularContraction equilateralTwoFixedMap := by
  intro h
  obtain ⟨α, hα⟩ := isGenOrbitalTriangularContraction_iff.mp h
  exact not_isGenOrbitalTriangularWith_equilateralTwoFixedMap α hα

/-- Separating witness showing that the condition $x \ne Tx$ is genuinely needed: there exists a
complete metric space and a triangle-perimeter contraction (which therefore satisfies
`IsStrictOrbitalTriangular`) that fails `IsGenOrbitalTriangularContraction`. -/
theorem exists_trianglePerimeterContraction_not_genOrbitalTriangular :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsTrianglePerimeterContraction X m.toPseudoMetricSpace T ∧
        ¬ @IsGenOrbitalTriangularContraction X m.toPseudoMetricSpace T :=
  ⟨EquilateralThreePoint, inferInstance, equilateralTwoFixedMap, inferInstance, inferInstance,
    isTrianglePerimeterContractionWith_equilateralTwoFixedMap.isTrianglePerimeterContraction,
    not_isGenOrbitalTriangular_equilateralTwoFixedMap⟩

/-- Multiplicity witness under the strict orbital condition $x \ne Tx$: there exists a complete
metric space and a mapping satisfying `IsStrictOrbitalTriangular` with no periodic points of prime
period $2$ that admits at least two distinct fixed points. -/
theorem exists_strictOrbitalTriangular_many_fixedPts :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsStrictOrbitalTriangular X m.toPseudoMetricSpace T ∧
        (∀ z : X, Function.minimalPeriod T z ≠ 2) ∧
        ∃ p q : X, p ≠ q ∧ IsFixedPt T p ∧ IsFixedPt T q :=
  ⟨EquilateralThreePoint, inferInstance, equilateralTwoFixedMap, inferInstance, inferInstance,
    isStrictOrbitalTriangular_equilateralTwoFixedMap,
    minimalPeriod_ne_two_equilateralTwoFixedMap,
    .a, .b, by decide, equilateralTwoFixedMap_a, equilateralTwoFixedMap_b⟩

end StrictOrbitalVariant

section FixedPointTheorem

namespace IsGenOrbitalTriangularContractionWith

section Metric

variable {X : Type*} [MetricSpace X] {α : ℝ} {T : X → X}

/-- One-step geometric perimeter decay
$p(T^{[n+1]} x, T^{[n+2]} x, T^{[n+3]} x) \le \alpha \, p(T^{[n]} x, T^{[n+1]} x, T^{[n+2]} x)$
along a fixed-point-free Picard orbit when $T$ has no periodic points of prime period $2$. -/
theorem trianglePerimeter_iterate_succ_le (hT : IsGenOrbitalTriangularContractionWith α T)
    {x : X} (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (n : ℕ) :
    trianglePerimeter (T^[n + 1] x) (T^[n + 2] x) (T^[n + 3] x) ≤
      α * trianglePerimeter (T^[n] x) (T^[n + 1] x) (T^[n + 2] x) := by
  have h01 : T^[n] x ≠ T^[n + 1] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
  have h12 : T^[n + 1] x ≠ T^[n + 2] x := iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1))
  have h02 : T^[n] x ≠ T^[n + 2] x :=
    iterate_ne_iterate_add_two_of_not_isFixedPt_of_minimalPeriod_ne_two (hfix n) (hper (T^[n] x))
  have h2n : T^[2] (T^[n] x) = T^[n + 2] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have h1n : T (T^[n] x) = T^[n + 1] x := (Function.iterate_succ_apply' T n x).symm
  have h3n : T (T^[n + 2] x) = T^[n + 3] x := (Function.iterate_succ_apply' T (n + 2) x).symm
  have hbound := hT.trianglePerimeter_bound h02 (by rw [h1n]; exact h12.symm)
  rwa [h1n, h2n, h3n] at hbound

/-- Strict antitonicity of consecutive orbital triangle perimeters along a fixed-point-free
Picard orbit when $T$ has no periodic points of prime period $2$. -/
theorem strictAnti_trianglePerimeter_iterate (hT : IsGenOrbitalTriangularContractionWith α T)
    {x : X} (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    StrictAnti (fun n ↦ trianglePerimeter (T^[n] x) (T^[n + 1] x) (T^[n + 2] x)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hle := hT.trianglePerimeter_iterate_succ_le hfix hper n
  have hpos : 0 < trianglePerimeter (T^[n] x) (T^[n + 1] x) (T^[n + 2] x) :=
    trianglePerimeter_pos_of_ne_left (iterate_ne_iterate_succ_of_not_isFixedPt (hfix n))
  nlinarith [hT.alpha_lt_one]

/-- Geometric bound
$p(T^{[n]} x, T^{[n+1]} x, T^{[n+2]} x) \le \alpha^n p(x, Tx, T^2 x)$
along a fixed-point-free Picard orbit when $T$ has no periodic points of prime period $2$. -/
theorem trianglePerimeter_iterate_le_pow_mul (hT : IsGenOrbitalTriangularContractionWith α T)
    {x : X} (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (n : ℕ) :
    trianglePerimeter (T^[n] x) (T^[n + 1] x) (T^[n + 2] x) ≤
      α ^ n * trianglePerimeter x (T x) (T^[2] x) := by
  simpa using step_seq_add_le
    (s := fun k ↦ trianglePerimeter (T^[k] x) (T^[k + 1] x) (T^[k + 2] x))
    hT.alpha_nonneg (hT.trianglePerimeter_iterate_succ_le hfix hper) 0 n

/-- A fixed-point-free Picard orbit of a generalized orbital triangular contraction without periodic
points of prime period $2$ is injective. -/
theorem injective_iterate_of_not_isFixedPt (hT : IsGenOrbitalTriangularContractionWith α T)
    {x : X} (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    Function.Injective (fun n ↦ T^[n] x) :=
  injective_iterate_of_strictAnti_triple (hT.strictAnti_trianglePerimeter_iterate hfix hper)

/-- A fixed-point-free Picard orbit of a generalized orbital triangular contraction without periodic
points of prime period $2$ is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_not_isFixedPt (hT : IsGenOrbitalTriangularContractionWith α T)
    {x : X} (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x))
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    CauchySeq (fun n ↦ T^[n] x) :=
  cauchySeq_of_step_decay hT.alpha_nonneg hT.alpha_lt_one
    (fun n ↦ dist_le_trianglePerimeter_left (T^[n] x) (T^[n + 1] x) (T^[n + 2] x))
    (hT.trianglePerimeter_iterate_succ_le hfix hper)

/-- Any limit of a Picard orbit of a generalized orbital triangular contraction without periodic
points of prime period $2$ is a fixed point of $T$. -/
theorem isFixedPt_of_tendsto_iterate (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) :
    IsFixedPt T p := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    have hconst : Tendsto (fun m ↦ T^[m] x₀) atTop (𝓝 (T^[n] x₀)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_
      rw [← Nat.sub_add_cancel hm, Function.iterate_add_apply, hn.iterate]
    rwa [tendsto_nhds_unique hp hconst]
  · push Not at hfix
    have hinj := hT.injective_iterate_of_not_isFixedPt hfix hper
    have hev := eventually_iterate_ne_and_ne_apply (p := p) hinj
    have hp1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (𝓝 p) :=
      (tendsto_add_atTop_iff_nat 1).mpr hp
    have hp2 : Tendsto (fun n ↦ T^[n + 2] x₀) atTop (𝓝 p) :=
      (tendsto_add_atTop_iff_nat 2).mpr hp
    have hlhs : Tendsto (fun n ↦ dist (T^[n + 1] x₀) (T^[n + 2] x₀) +
        dist (T^[n + 2] x₀) (T p) + dist (T p) (T^[n + 1] x₀)) atTop
        (𝓝 (dist p p + dist p (T p) + dist (T p) p)) :=
      ((hp1.dist hp2).add (hp2.dist tendsto_const_nhds)).add (tendsto_const_nhds.dist hp1)
    have hrhs : Tendsto (fun n ↦ α * (dist (T^[n] x₀) (T^[n + 1] x₀) +
        dist (T^[n + 1] x₀) p + dist p (T^[n] x₀))) atTop
        (𝓝 (α * (dist p p + dist p p + dist p p))) :=
      (((hp.dist hp1).add (hp1.dist tendsto_const_nhds)).add
        (tendsto_const_nhds.dist hp)).const_mul α
    have hle : dist p p + dist p (T p) + dist (T p) p ≤
        α * (dist p p + dist p p + dist p p) := by
      refine le_of_tendsto_of_tendsto hlhs hrhs (hev.mono fun n ⟨h1, h2, _⟩ ↦ ?_)
      have hbound := hT.bound h1 h2
      have h1n : T (T^[n] x₀) = T^[n + 1] x₀ := (Function.iterate_succ_apply' T n x₀).symm
      have h2n : T^[2] (T^[n] x₀) = T^[n + 2] x₀ := by
        rw [← Function.iterate_add_apply, Nat.add_comm]
      rwa [h1n, h2n] at hbound
    rw [dist_self, dist_comm (T p) p] at hle
    have hzero : dist p (T p) ≤ 0 := by linarith
    exact (dist_le_zero.mp hzero).symm

/-- Uniqueness of fixed points for a generalized orbital triangular contraction on any metric
space. -/
theorem eq_of_isFixedPt (hT : IsGenOrbitalTriangularContractionWith α T) {p q : X}
    (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  by_contra hpq
  have hqTp : q ≠ T p := by rwa [hp.eq, ne_comm]
  have hbound := hT.bound hpq hqTp
  have hp2 : T^[2] p = p := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hp.eq]
  rw [hp.eq, hp2, hq.eq, dist_self, dist_comm q p] at hbound
  have hpos : 0 < dist p q := dist_pos.mpr hpq
  nlinarith [hT.alpha_lt_one]

/-- Orbit convergence on a complete metric space (without requiring `[Nonempty X]`): if $T$ is a
generalized orbital triangular contraction without periodic points of prime period $2$, then every
Picard orbit $(T^{[n]}(x_0))_{n \ge 0}$ converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X]
    (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    refine ⟨T^[n] x₀, hn, tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_⟩
    rw [← Nat.sub_add_cancel hm, Function.iterate_add_apply, hn.iterate]
  · push Not at hfix
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
      (hT.cauchySeq_iterate_of_not_isFixedPt hfix hper)
    exact ⟨p, hT.isFixedPt_of_tendsto_iterate hper hp, hp⟩

/-- Orbit convergence to any fixed point $p$ on a complete metric space (without requiring
`[Nonempty X]`). -/
theorem tendsto_iterate_fixedPt [CompleteSpace X]
    (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) {p : X} (hp : IsFixedPt T p)
    (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨q, hq, hlim⟩ := hT.exists_isFixedPt_tendsto_iterate hper x₀
  rwa [hT.eq_of_isFixedPt hq hp] at hlim

variable [CompleteSpace X] [Nonempty X]

/-- Existence and uniqueness of a fixed point for a generalized orbital triangular contraction
with constant $\alpha \in [0, 1)$ on a nonempty complete metric space without periodic points of
prime period $2$. -/
theorem existsUnique_fixedPt (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp, _⟩ := hT.exists_isFixedPt_tendsto_iterate hper x₀
  exact ⟨p, hp, fun q hq ↦ hT.eq_of_isFixedPt hq hp⟩

/-- Distinguished unique fixed point of a generalized orbital triangular contraction with constant
$\alpha$ on a nonempty complete metric space without periodic points of prime period $2$. -/
noncomputable def fixedPoint (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) : X :=
  (hT.existsUnique_fixedPt hper).choose

/-- Explicit unfolding identity for `IsGenOrbitalTriangularContractionWith.fixedPoint`. -/
lemma fixedPoint_def (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    hT.fixedPoint hper = (hT.existsUnique_fixedPt hper).choose :=
  rfl

/-- `IsGenOrbitalTriangularContractionWith.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    IsFixedPt T (hT.fixedPoint hper) :=
  (hT.existsUnique_fixedPt hper).choose_spec.1

/-- Uniqueness characterization of `IsGenOrbitalTriangularContractionWith.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) {q : X} (hq : IsFixedPt T q) :
    q = hT.fixedPoint hper :=
  (hT.existsUnique_fixedPt hper).choose_spec.2 q hq

/-- The fixed-point set of a generalized orbital triangular contraction without periodic points of
prime period $2$ is the singleton `{hT.fixedPoint hper}`. -/
theorem fixedPoints_eq_singleton (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    Function.fixedPoints T = {hT.fixedPoint hper} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ hT.eq_fixedPoint_of_isFixedPt hper hq,
     fun hq ↦ hq.symm ▸ hT.isFixedPt_fixedPoint hper⟩

/-- Every Picard orbit of a generalized orbital triangular contraction without periodic points of
prime period $2$ converges to `IsGenOrbitalTriangularContractionWith.fixedPoint`. -/
theorem tendsto_iterate (hT : IsGenOrbitalTriangularContractionWith α T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 (hT.fixedPoint hper)) :=
  hT.tendsto_iterate_fixedPt hper (hT.isFixedPt_fixedPoint hper) x₀

end Metric

end IsGenOrbitalTriangularContractionWith

namespace IsGenOrbitalTriangularContraction

section Metric

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- Uniqueness of fixed points for a generalized orbital triangular contraction on any metric
space. -/
theorem eq_of_isFixedPt (hT : IsGenOrbitalTriangularContraction T) {p q : X}
    (hp : IsFixedPt T p) (hq : IsFixedPt T q) : p = q := by
  obtain ⟨_, hα⟩ := isGenOrbitalTriangularContraction_iff.mp hT
  exact hα.eq_of_isFixedPt hp hq

/-- Orbit convergence on a complete metric space (without requiring `[Nonempty X]`): every Picard
orbit of a generalized orbital triangular contraction without periodic points of prime period $2$
converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X]
    (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨_, hα⟩ := isGenOrbitalTriangularContraction_iff.mp hT
  exact hα.exists_isFixedPt_tendsto_iterate hper x₀

/-- Orbit convergence to any fixed point $p$ on a complete metric space (without requiring
`[Nonempty X]`). -/
theorem tendsto_iterate_fixedPt [CompleteSpace X]
    (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) {p : X} (hp : IsFixedPt T p)
    (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨_, hα⟩ := isGenOrbitalTriangularContraction_iff.mp hT
  exact hα.tendsto_iterate_fixedPt hper hp x₀

variable [CompleteSpace X] [Nonempty X]

/-- Existence and uniqueness of a fixed point for a generalized orbital triangular contraction on
a nonempty complete metric space without periodic points of prime period $2$. -/
theorem existsUnique_fixedPt (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨_, hα⟩ := isGenOrbitalTriangularContraction_iff.mp hT
  exact hα.existsUnique_fixedPt hper

/-- Distinguished unique fixed point of a generalized orbital triangular contraction on a nonempty
complete metric space without periodic points of prime period $2$. -/
noncomputable def fixedPoint (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) : X :=
  (hT.existsUnique_fixedPt hper).choose

/-- Explicit unfolding identity for `IsGenOrbitalTriangularContraction.fixedPoint`. -/
lemma fixedPoint_def (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    hT.fixedPoint hper = (hT.existsUnique_fixedPt hper).choose :=
  rfl

/-- `IsGenOrbitalTriangularContraction.fixedPoint` is a fixed point of $T$. -/
theorem isFixedPt_fixedPoint (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    IsFixedPt T (hT.fixedPoint hper) :=
  (hT.existsUnique_fixedPt hper).choose_spec.1

/-- Uniqueness characterization of `IsGenOrbitalTriangularContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) {q : X} (hq : IsFixedPt T q) :
    q = hT.fixedPoint hper :=
  (hT.existsUnique_fixedPt hper).choose_spec.2 q hq

/-- The fixed-point set of a generalized orbital triangular contraction without periodic points of
prime period $2$ is the singleton `{hT.fixedPoint hper}`. -/
theorem fixedPoints_eq_singleton (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) :
    Function.fixedPoints T = {hT.fixedPoint hper} :=
  Set.ext fun _ ↦
    ⟨fun hq ↦ hT.eq_fixedPoint_of_isFixedPt hper hq,
     fun hq ↦ hq.symm ▸ hT.isFixedPt_fixedPoint hper⟩

/-- Every Picard orbit of a generalized orbital triangular contraction without periodic points of
prime period $2$ converges to `IsGenOrbitalTriangularContraction.fixedPoint`. -/
theorem tendsto_iterate (hT : IsGenOrbitalTriangularContraction T)
    (hper : ∀ z : X, Function.minimalPeriod T z ≠ 2) (x₀ : X) :
    Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 (hT.fixedPoint hper)) :=
  hT.tendsto_iterate_fixedPt hper (hT.isFixedPt_fixedPoint hper) x₀

end Metric

end IsGenOrbitalTriangularContraction

end FixedPointTheorem

section DiscontinuousWitness

/-- Discontinuous self-mapping on $[0, 1]$ defined by $T(x) = 0$ for $x \in [0, 1)$ and
$T(1) = 1/4$. -/
noncomputable def unitIntervalJumpMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) < 1 then ⟨0, by norm_num⟩ else ⟨1 / 4, by norm_num⟩

/-- Explicit unfolding identity for `unitIntervalJumpMap`. -/
lemma unitIntervalJumpMap_def :
    unitIntervalJumpMap = fun x : Set.Icc (0 : ℝ) 1 ↦
      if (x : ℝ) < 1 then ⟨0, by norm_num⟩ else ⟨1 / 4, by norm_num⟩ :=
  rfl

/-- Real-valued evaluation formula for `unitIntervalJumpMap`. -/
@[simp, grind =]
lemma coe_unitIntervalJumpMap (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalJumpMap x : ℝ) = if (x : ℝ) < 1 then 0 else 1 / 4 := by
  rw [unitIntervalJumpMap_def]
  dsimp only
  split_ifs <;> rfl

/-- The second iterate of `unitIntervalJumpMap` vanishes identically on $[0, 1]$. -/
theorem coe_unitIntervalJumpMap_iterate_two (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalJumpMap^[2] x : ℝ) = 0 := by
  have hlt : (unitIntervalJumpMap x : ℝ) < 1 := by
    rw [coe_unitIntervalJumpMap]
    split_ifs <;> norm_num
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply,
    coe_unitIntervalJumpMap]
  split_ifs
  rfl

/-- `unitIntervalJumpMap` is not continuous on $[0, 1]$ (discontinuous at $1$). -/
theorem not_continuous_unitIntervalJumpMap : ¬ Continuous unitIntervalJumpMap := by
  intro hcont
  let u : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2), by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le (by norm_num) hn
    exact ⟨by linarith, by linarith⟩⟩
  have hu_val : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [u, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hu : Tendsto u atTop (𝓝 ⟨1, by norm_num⟩) := tendsto_subtype_rng.mpr hu_val
  have hlim : Tendsto (fun n : ℕ ↦ (unitIntervalJumpMap (u n) : ℝ)) atTop
      (𝓝 (unitIntervalJumpMap ⟨1, by norm_num⟩ : ℝ)) :=
    (continuous_subtype_val.tendsto _).comp ((hcont.tendsto ⟨1, by norm_num⟩).comp hu)
  have hconst : (fun n : ℕ ↦ (unitIntervalJumpMap (u n) : ℝ)) = fun _ ↦ 0 := by
    ext n
    rw [coe_unitIntervalJumpMap]
    have hlt : (u n : ℝ) < 1 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp only [u]
      linarith
    split_ifs
    rfl
  rw [hconst, coe_unitIntervalJumpMap] at hlim
  split_ifs at hlim with hlt
  · exact absurd hlt (lt_irrefl 1)
  · have heq := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at heq

/-- `unitIntervalJumpMap` is a generalized orbital triangular contraction with constant
$\alpha = 2/3$. -/
theorem isGenOrbitalTriangularWith_unitIntervalJumpMap :
    IsGenOrbitalTriangularContractionWith (2 / 3) unitIntervalJumpMap := by
  refine isGenOrbitalTriangularContractionWith_iff.mpr ⟨by norm_num, by norm_num, ?_⟩
  intro x y hxy _
  simp only [Subtype.dist_eq, Real.dist_eq, coe_unitIntervalJumpMap_iterate_two]
  by_cases hx : (x : ℝ) < 1 <;> by_cases hy : (y : ℝ) < 1
  · rw [coe_unitIntervalJumpMap, coe_unitIntervalJumpMap]
    split_ifs
    simp only [sub_self, abs_zero, add_zero]
    positivity
  · have hy1 : (y : ℝ) = 1 := le_antisymm y.2.2 (not_lt.mp hy)
    rw [coe_unitIntervalJumpMap, coe_unitIntervalJumpMap]
    split_ifs
    rw [hy1]
    have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
    have h14 : |(1 / 4 : ℝ) - 0| = 1 / 4 := by norm_num
    have h014 : |(0 : ℝ) - 1 / 4| = 1 / 4 := by norm_num
    linarith [abs_nonneg ((x : ℝ) - 0), abs_nonneg ((1 : ℝ) - (x : ℝ))]
  · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
    rw [coe_unitIntervalJumpMap, coe_unitIntervalJumpMap]
    split_ifs
    rw [hx1]
    have h140 : |(1 / 4 : ℝ) - 0| = 1 / 4 := by norm_num
    have h014 : |(0 : ℝ) - 1 / 4| = 1 / 4 := by norm_num
    have h34 : |(1 : ℝ) - 1 / 4| = 3 / 4 := by norm_num
    linarith [abs_nonneg ((1 / 4 : ℝ) - (y : ℝ)), abs_nonneg ((y : ℝ) - 1)]
  · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
    have hy1 : (y : ℝ) = 1 := le_antisymm y.2.2 (not_lt.mp hy)
    exact absurd (Subtype.ext (hx1.trans hy1.symm)) hxy

/-- `unitIntervalJumpMap` is a generalized orbital triangular contraction on $[0, 1]$. -/
theorem isGenOrbitalTriangular_unitIntervalJumpMap :
    IsGenOrbitalTriangularContraction unitIntervalJumpMap :=
  isGenOrbitalTriangularWith_unitIntervalJumpMap.isGenOrbitalTriangularContraction

/-- `unitIntervalJumpMap` has no periodic points of prime period $2$. -/
theorem minimalPeriod_ne_two_unitIntervalJumpMap (z : Set.Icc (0 : ℝ) 1) :
    Function.minimalPeriod unitIntervalJumpMap z ≠ 2 := by
  rw [Function.minimalPeriod_ne_two_iff]
  intro h2
  have hz0 : (z : ℝ) = 0 := by
    calc (z : ℝ) = (unitIntervalJumpMap^[2] z : ℝ) := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h2]
      _ = 0 := coe_unitIntervalJumpMap_iterate_two z
  apply Subtype.ext
  rw [hz0, coe_unitIntervalJumpMap]
  split_ifs with hlt
  · rfl
  · linarith

/-- The fixed-point set of `unitIntervalJumpMap` is the singleton `{0}`. -/
theorem fixedPoints_unitIntervalJumpMap :
    Function.fixedPoints unitIntervalJumpMap = {⟨0, by norm_num⟩} := by
  ext z
  simp only [Function.mem_fixedPoints_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  constructor
  · intro hz
    have hz' : unitIntervalJumpMap z = z := Subtype.ext hz
    calc (z : ℝ) = (unitIntervalJumpMap^[2] z : ℝ) := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hz']
      _ = 0 := coe_unitIntervalJumpMap_iterate_two z
  · intro hz
    rw [hz, coe_unitIntervalJumpMap]
    split_ifs with hlt
    · rfl
    · linarith

/-- Discontinuity witness: there exists a nontrivial complete metric space and a discontinuous
generalized orbital triangular contraction on it. -/
theorem exists_discontinuous_genOrbitalTriangular :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] T ∧
        @IsGenOrbitalTriangularContraction X m.toPseudoMetricSpace T :=
  ⟨Set.Icc (0 : ℝ) 1, inferInstance, unitIntervalJumpMap,
    ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩,
    isClosed_Icc.completeSpace_coe, not_continuous_unitIntervalJumpMap,
    isGenOrbitalTriangular_unitIntervalJumpMap⟩

/-- `unitIntervalJumpMap` is not a Banach contraction. -/
theorem not_isBanachContraction_unitIntervalJumpMap :
    ¬ IsBanachContraction unitIntervalJumpMap :=
  fun h ↦ not_continuous_unitIntervalJumpMap h.continuous

/-- `unitIntervalJumpMap` is not a triangle-perimeter contraction. -/
theorem not_isTrianglePerimeterContraction_unitIntervalJumpMap :
    ¬ IsTrianglePerimeterContraction unitIntervalJumpMap :=
  fun h ↦ not_continuous_unitIntervalJumpMap h.continuous

/-- Separating witness: there exists a nontrivial complete metric space and a generalized orbital
triangular contraction that is neither a Banach contraction nor a triangle-perimeter contraction. -/
theorem exists_genOrbitalTriangular_not_banach_not_perimeter :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsGenOrbitalTriangularContraction X m.toPseudoMetricSpace T ∧
        ¬ @IsBanachContraction X m.toPseudoMetricSpace T ∧
        ¬ @IsTrianglePerimeterContraction X m.toPseudoMetricSpace T :=
  ⟨Set.Icc (0 : ℝ) 1, inferInstance, unitIntervalJumpMap,
    ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩,
    isClosed_Icc.completeSpace_coe, isGenOrbitalTriangular_unitIntervalJumpMap,
    not_isBanachContraction_unitIntervalJumpMap,
    not_isTrianglePerimeterContraction_unitIntervalJumpMap⟩

end DiscontinuousWitness

end Papers.arxiv_2404_15682
