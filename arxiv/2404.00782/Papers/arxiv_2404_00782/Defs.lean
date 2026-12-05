module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, Cristina Maria Păcurar,
   "Fixed point theorem for generalized Chatterjea type mappings", arXiv:2404.00782v1,
   https://arxiv.org/abs/2404.00782v1, DOI: https://doi.org/10.1007/s10474-024-01455-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00782.GeneralizedKannan

/-!
# Generalized Chatterjea Mappings: Introductory Results and Core Definitions

Introductory three-point fixed-point theorems, generalized Chatterjea mappings on metric and
pseudometric spaces, inclusion of ordinary Chatterjea contractions, and the three-point equilateral
two-fixed-point separating example from Sections 1 and 2 (through Example 2.1) of Ovidiu Popescu
and Cristina Maria Păcurar, *Fixed point theorem for generalized Chatterjea type mappings*
(`arXiv:2404.00782v1`).

## Main declarations

- `Papers.arxiv_2404_00782.isTrianglePerimeterContractionWith_iff_cyclic`,
  `Papers.arxiv_2404_00782.isTrianglePerimeterContraction_iff_cyclic`,
  `Papers.arxiv_2404_00782.petrov_fixedPoint_iff_and_card_le_two`,
  `Papers.arxiv_2404_00782.petrov_fixedPoint_iff_apply_apply_ne_and_card_le_two`: cyclic perimeter
  formulation and Petrov's fixed-point theorem on complete metric spaces with $|X| \ge 3$.
- `Papers.arxiv_2404_00782.three_le_enatCard_real`,
  `Papers.arxiv_2404_00782.exists_discontinuous_isGeneralizedKannan_three_le_card`,
  `Papers.arxiv_2404_00782.exists_isKannanContraction_not_isGeneralizedKannan_three_le_card`,
  `Papers.arxiv_2404_00782.exists_isGeneralizedKannan_not_isKannanContraction_three_le_card`,
  `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannanWith`,
  `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan`,
  `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan.continuous`,
  `Papers.arxiv_2404_00782.not_exists_discontinuous_isPrintedGeneralizedKannan`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isGeneralizedKannan`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_of_chatterjea_bound`: Petrov–Bisht generalized
  Kannan witnesses, analysis of the literal printed inequality in Section 1, and Chatterjea's
  fixed-point theorem.
- `Papers.arxiv_2404_00782.chatterjeaTripleSum`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_iff_dist`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.of_strictMono_triple`,
  `Papers.arxiv_2404_00782.IsChatterjeaContraction.chatterjea_triple_add`,
  `Papers.arxiv_2404_00782.IsChatterjeaContraction.isGeneralizedChatterjeaWith`,
  `Papers.arxiv_2404_00782.IsChatterjeaContraction.isGeneralizedChatterjea`: six-term
  cross-distance functional $N(x, y, z)$, generalized Chatterjea contractions, $S_3$-symmetric
  strict-order reduction, and embedding of ordinary Chatterjea contractions.
- `Papers.arxiv_2404_00782.enatCard_equilateralThreePoint`,
  `Papers.arxiv_2404_00782.three_le_enatCard_equilateralThreePoint`,
  `Papers.arxiv_2404_00782.not_isChatterjeaContraction_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.trianglePerimeter_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.exists_complete_generalizedChatterjea_two_fixedPoints_not_chatterjea`:
  equilateral three-point example with $\lambda = 2 / 5$ attaining two fixed points while failing
  the ordinary Chatterjea condition.

## Source correspondence

- Paper source: `Chatterjea.tex` (`arXiv:2404.00782v1`)
- Section 1, Definition 1.1 (lines 92–96):
  `Papers.arxiv_2404_00782.isTrianglePerimeterContractionWith_iff_cyclic`,
  `Papers.arxiv_2404_00782.isTrianglePerimeterContraction_iff_cyclic`
- Section 1, Theorem 1.1 (lines 98–100):
  `Papers.arxiv_2404_00782.petrov_fixedPoint_iff_and_card_le_two`,
  `Papers.arxiv_2404_00782.petrov_fixedPoint_iff_apply_apply_ne_and_card_le_two`
- Section 1, Definition 1.2 and remarks on discontinuity and independence (lines 104–110):
  `Papers.arxiv_2404_00782.three_le_enatCard_real`,
  `Papers.arxiv_2404_00782.exists_discontinuous_isGeneralizedKannan_three_le_card`,
  `Papers.arxiv_2404_00782.exists_isKannanContraction_not_isGeneralizedKannan_three_le_card`,
  `Papers.arxiv_2404_00782.exists_isGeneralizedKannan_not_isKannanContraction_three_le_card`,
  `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannanWith`,
  `Papers.arxiv_2404_00782.isPrintedGeneralizedKannanWith_iff`,
  `Papers.arxiv_2404_00782.isPrintedGeneralizedKannanWith_iff_trianglePerimeter`,
  `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan`,
  `Papers.arxiv_2404_00782.isPrintedGeneralizedKannan_iff`,
  `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannanWith.isTrianglePerimeterContractionWith`,
  `Papers.arxiv_2404_00782.IsPrintedGeneralizedKannan.continuous`,
  `Papers.arxiv_2404_00782.not_exists_discontinuous_isPrintedGeneralizedKannan`,
  `Papers.arxiv_2404_00782.not_exists_discontinuous_isPrintedGeneralizedKannan_three_le_card`,
  `Papers.arxiv_2404_00782.not_isPrintedGeneralizedKannan_genKannanDiscontinuousMap`,
  `Papers.arxiv_2404_00782.isPrintedGeneralizedKannanWith_half`,
  `Papers.arxiv_2404_00782.isPrintedGeneralizedKannan_half`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannanWith_half`,
  `Papers.arxiv_2404_00782.not_isGeneralizedKannan_half`
- Section 1, Theorem 1.2 (lines 112–119):
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isGeneralizedKannan`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_ncard_le_two_of_isGeneralizedKannan`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isPrintedGeneralizedKannan`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_ncard_le_two_of_isPrintedGeneralizedKannan`
- Section 1, Theorem 1.3 and `\label{Chatterjea}` (lines 123–130):
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_of_chatterjea_bound`
- Section 2, Definition 2.1 and `\label{Chatterjea-general}` (lines 139–148):
  `Papers.arxiv_2404_00782.chatterjeaTripleSum`, `Papers.arxiv_2404_00782.chatterjeaTripleSum_def`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_nonneg`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_comm_left`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_comm_right`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_comm_outer`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_rotate`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_self_left`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_self_right`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_self_outer`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_self`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_of_isFixedPt_triple`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_iff`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_iff_dist`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_iff`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_iff_dist`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.lambda_nonneg`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.lambda_lt_half`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.bound`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.bound_dist`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.mono`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.isGeneralizedChatterjea`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.of_strictMono_triple`
- Section 2, Remark 2.1 and `\label{Chatterjea-xz}`, `\label{Chatterjea-yz}` (lines 150–164):
  `Papers.arxiv_2404_00782.IsChatterjeaContraction.chatterjea_triple_add`,
  `Papers.arxiv_2404_00782.IsChatterjeaContraction.isGeneralizedChatterjeaWith`,
  `Papers.arxiv_2404_00782.IsChatterjeaContraction.isGeneralizedChatterjea`
- Section 2, Example 2.1 (lines 166–178):
  `Papers.arxiv_2404_00782.enatCard_equilateralThreePoint`,
  `Papers.arxiv_2404_00782.three_le_enatCard_equilateralThreePoint`,
  `Papers.arxiv_2404_00782.not_isChatterjeaContraction_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.trianglePerimeter_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_equilateralTwoFixedMap`,
  `Papers.arxiv_2404_00782.exists_complete_generalizedChatterjea_two_fixedPoints_not_chatterjea`
-/

@[expose] public section

namespace Papers.arxiv_2404_00782

/-! ### Section 1: Introductory Contractions and Printed-Formula Analysis -/

section IntroductoryResults

open Function
open scoped Topology

/-- Cyclic side-sum characterization of `IsTrianglePerimeterContractionWith α T` in terms of
$d(Tx, Ty) + d(Ty, Tz) + d(Tz, Tx) \le \alpha \bigl(d(x, y) + d(y, z) + d(z, x)\bigr)$ on pairwise
distinct triples. -/
theorem isTrianglePerimeterContractionWith_iff_cyclic {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} :
    IsTrianglePerimeterContractionWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
            α * (dist x y + dist y z + dist z x) := by
  simp only [isTrianglePerimeterContractionWith_iff, trianglePerimeter_eq_add_dist_comm]

/-- Cyclic side-sum characterization of `IsTrianglePerimeterContraction T`. -/
theorem isTrianglePerimeterContraction_iff_cyclic {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsTrianglePerimeterContraction T ↔
      ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
            α * (dist x y + dist y z + dist z x) := by
  simp only [isTrianglePerimeterContraction_iff, isTrianglePerimeterContractionWith_iff_cyclic]

/-- Petrov's fixed-point theorem on complete metric spaces of cardinality at least $3$: a mapping
contracting perimeters of triangles admits a fixed point if and only if it possesses no periodic
points of minimal period $2$, and the number of fixed points is at most $2$. -/
theorem petrov_fixedPoint_iff_and_card_le_two {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcard : 3 ≤ ENat.card X) {T : X → X} (hT : IsTrianglePerimeterContraction T) :
    ((∃ p : X, IsFixedPt T p) ↔ ∀ x : X, minimalPeriod T x ≠ 2) ∧
      (fixedPoints T).encard ≤ 2 ∧ (fixedPoints T).ncard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_enatCard hcard
  exact ⟨exists_isFixedPt_iff_of_isTrianglePerimeterContraction hT,
    hT.encard_fixedPoints_le_two, hT.ncard_fixedPoints_le_two⟩

/-- Variant of `Metric.petrov_fixedPoint_iff_and_card_le_two` expressing prime-period-$2$ exclusion
directly as $\forall x,\; Tx \ne x \implies T(Tx) \ne x$. -/
theorem petrov_fixedPoint_iff_apply_apply_ne_and_card_le_two {X : Type*} [MetricSpace X]
    [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hT : IsTrianglePerimeterContraction T) :
    ((∃ p : X, IsFixedPt T p) ↔ ∀ x : X, T x ≠ x → T (T x) ≠ x) ∧
      (fixedPoints T).encard ≤ 2 ∧ (fixedPoints T).ncard ≤ 2 := by
  rw [forall_apply_apply_ne_iff_minimalPeriod_ne_two]
  exact petrov_fixedPoint_iff_and_card_le_two hcard hT

/-- The real line $\mathbb{R}$ has extended cardinality at least $3$. -/
theorem three_le_enatCard_real : 3 ≤ ENat.card ℝ := by
  have hinf : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  rw [ENat.card_eq_top_of_infinite]
  exact le_top

/-- Existence of a discontinuous Petrov–Bisht generalized Kannan mapping on a complete metric space
with $|X| \ge 3$ (witnessed by `genKannanDiscontinuousMap` on $\mathbb{R}$). -/
theorem exists_discontinuous_isGeneralizedKannan_three_le_card :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      3 ≤ ENat.card X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsGeneralizedKannan X m.toPseudoMetricSpace T ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace,
          m.toUniformSpace.toTopologicalSpace] T :=
  ⟨ℝ, inferInstance, genKannanDiscontinuousMap, three_le_enatCard_real, inferInstance,
    isGeneralizedKannan_genKannanDiscontinuousMap, not_continuous_genKannanDiscontinuousMap⟩

/-- Independence witness on a complete metric space with $|X| \ge 3$: there exists a classical
Kannan contraction that is not a Petrov–Bisht generalized Kannan mapping (witnessed by
`kannanNotGenKannanMap` on $\mathbb{R}$). -/
theorem exists_isKannanContraction_not_isGeneralizedKannan_three_le_card :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      3 ≤ ENat.card X ∧ @CompleteSpace X m.toUniformSpace ∧
        (∃ a : ℝ, @IsKannanContraction X m.toPseudoMetricSpace a T) ∧
        ¬ @IsGeneralizedKannan X m.toPseudoMetricSpace T :=
  ⟨ℝ, inferInstance, kannanNotGenKannanMap, three_le_enatCard_real, inferInstance,
    ⟨4 / 9, isKannanContraction_kannanNotGenKannanMap⟩,
    not_isGeneralizedKannan_kannanNotGenKannanMap⟩

/-- Reverse independence witness on a complete metric space with $|X| \ge 3$: there exists a
Petrov–Bisht generalized Kannan mapping that is not a classical Kannan contraction for any parameter
(witnessed by `threePointGenKannanTwoFixedMap` on `ThreePointReal`). -/
theorem exists_isGeneralizedKannan_not_isKannanContraction_three_le_card :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      3 ≤ ENat.card X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsGeneralizedKannan X m.toPseudoMetricSpace T ∧
        ∀ a : ℝ, ¬ @IsKannanContraction X m.toPseudoMetricSpace a T :=
  ⟨ThreePointReal, inferInstance, threePointGenKannanTwoFixedMap,
    enatCard_threePointReal.ge, inferInstance,
    isGeneralizedKannan_threePointGenKannanTwoFixedMap,
    not_isKannanContraction_threePointGenKannanTwoFixedMap⟩

/-- Literal printed three-point perimeter inequality with parameter $\lambda \in [0, 2/3)$:
$d(Tx, Ty) + d(Ty, Tz) + d(Tz, Tx) \le \lambda \bigl(d(x, y) + d(y, z) + d(z, x)\bigr)$ for all
pairwise distinct $x, y, z \in X$. -/
def IsPrintedGeneralizedKannanWith {X : Type*} [PseudoMetricSpace X] (lam : ℝ)
    (T : X → X) : Prop :=
  0 ≤ lam ∧ lam < 2 / 3 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
        lam * (dist x y + dist y z + dist z x)

/-- Unfolding characterization of `Metric.IsPrintedGeneralizedKannanWith lam T`. -/
@[grind =]
lemma isPrintedGeneralizedKannanWith_iff {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {T : X → X} :
    IsPrintedGeneralizedKannanWith lam T ↔
      0 ≤ lam ∧ lam < 2 / 3 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
            lam * (dist x y + dist y z + dist z x) :=
  Iff.rfl

/-- Characterization of `Metric.IsPrintedGeneralizedKannanWith lam T` in terms of
`trianglePerimeter`. -/
theorem isPrintedGeneralizedKannanWith_iff_trianglePerimeter {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {T : X → X} :
    IsPrintedGeneralizedKannanWith lam T ↔
      0 ≤ lam ∧ lam < 2 / 3 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          trianglePerimeter (T x) (T y) (T z) ≤ lam * trianglePerimeter x y z := by
  simp only [isPrintedGeneralizedKannanWith_iff, trianglePerimeter_eq_add_dist_comm]

/-- Existential form of `Metric.IsPrintedGeneralizedKannanWith`. -/
def IsPrintedGeneralizedKannan {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ lam : ℝ, IsPrintedGeneralizedKannanWith lam T

/-- Unfolding characterization of `Metric.IsPrintedGeneralizedKannan T`. -/
@[grind =]
lemma isPrintedGeneralizedKannan_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsPrintedGeneralizedKannan T ↔ ∃ lam : ℝ, IsPrintedGeneralizedKannanWith lam T :=
  Iff.rfl

namespace IsPrintedGeneralizedKannanWith

/-- Nonnegativity $\lambda \ge 0$ of the parameter in `IsPrintedGeneralizedKannanWith`. -/
theorem lambda_nonneg {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}
    (hT : IsPrintedGeneralizedKannanWith lam T) : 0 ≤ lam :=
  hT.1

/-- Strict upper bound $\lambda < 2 / 3$ of the parameter in `IsPrintedGeneralizedKannanWith`. -/
theorem lambda_lt_two_thirds {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}
    (hT : IsPrintedGeneralizedKannanWith lam T) : lam < 2 / 3 :=
  hT.2.1

/-- Cyclic side-sum inequality for pairwise distinct points under
`IsPrintedGeneralizedKannanWith`. -/
theorem bound {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}
    (hT : IsPrintedGeneralizedKannanWith lam T) {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
      lam * (dist x y + dist y z + dist z x) :=
  hT.2.2 hxy hyz hxz

/-- Forget the explicit parameter $\lambda$ to obtain `IsPrintedGeneralizedKannan T`. -/
theorem isPrintedGeneralizedKannan {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}
    (hT : IsPrintedGeneralizedKannanWith lam T) : IsPrintedGeneralizedKannan T :=
  ⟨lam, hT⟩

/-- Since $\lambda < 2 / 3 < 1$, every map satisfying `IsPrintedGeneralizedKannanWith lam T` is a
triangle-perimeter contraction with the same constant $\lambda$. -/
theorem isTrianglePerimeterContractionWith {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}
    (hT : IsPrintedGeneralizedKannanWith lam T) : IsTrianglePerimeterContractionWith lam T :=
  isTrianglePerimeterContractionWith_iff_cyclic.mpr ⟨hT.1, by linarith [hT.2.1], hT.2.2⟩

/-- Every map satisfying `IsPrintedGeneralizedKannanWith lam T` satisfies
`IsTrianglePerimeterContraction T`. -/
theorem isTrianglePerimeterContraction {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}
    (hT : IsPrintedGeneralizedKannanWith lam T) : IsTrianglePerimeterContraction T :=
  hT.isTrianglePerimeterContractionWith.isTrianglePerimeterContraction

/-- Every map satisfying `IsPrintedGeneralizedKannanWith lam T` on a metric space is continuous. -/
theorem continuous {X : Type*} [MetricSpace X] {lam : ℝ} {T : X → X}
    (hT : IsPrintedGeneralizedKannanWith lam T) : Continuous T :=
  hT.isTrianglePerimeterContractionWith.continuous

end IsPrintedGeneralizedKannanWith

namespace IsPrintedGeneralizedKannan

/-- Every map satisfying `IsPrintedGeneralizedKannan T` is a triangle-perimeter contraction. -/
theorem isTrianglePerimeterContraction {X : Type*} [PseudoMetricSpace X] {T : X → X}
    (hT : IsPrintedGeneralizedKannan T) : IsTrianglePerimeterContraction T :=
  let ⟨_, hlam⟩ := hT; hlam.isTrianglePerimeterContraction

/-- Every map satisfying `IsPrintedGeneralizedKannan T` on a metric space is continuous. -/
theorem continuous {X : Type*} [MetricSpace X] {T : X → X}
    (hT : IsPrintedGeneralizedKannan T) : Continuous T :=
  hT.isTrianglePerimeterContraction.continuous

end IsPrintedGeneralizedKannan

/-- On any metric space, no self-mapping can simultaneously satisfy `IsPrintedGeneralizedKannan` and
be discontinuous. -/
theorem not_exists_discontinuous_isPrintedGeneralizedKannan {X : Type*} [MetricSpace X] :
    ¬ ∃ T : X → X, IsPrintedGeneralizedKannan T ∧ ¬ Continuous T :=
  fun ⟨_, hT, hnc⟩ ↦ hnc hT.continuous

/-- Across all complete metric spaces of cardinality at least $3$, no self-mapping can satisfy
`IsPrintedGeneralizedKannan` and be discontinuous. -/
theorem not_exists_discontinuous_isPrintedGeneralizedKannan_three_le_card :
    ¬ ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      3 ≤ ENat.card X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsPrintedGeneralizedKannan X m.toPseudoMetricSpace T ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace,
          m.toUniformSpace.toTopologicalSpace] T :=
  fun ⟨_, m, _, _, _, hT, hnc⟩ ↦ by
    let _ := m
    exact hnc hT.continuous

/-- The discontinuous Petrov–Bisht generalized Kannan map `genKannanDiscontinuousMap` on
$\mathbb{R}$ fails `IsPrintedGeneralizedKannan`. -/
theorem not_isPrintedGeneralizedKannan_genKannanDiscontinuousMap :
    ¬ IsPrintedGeneralizedKannan genKannanDiscontinuousMap :=
  fun h ↦ not_continuous_genKannanDiscontinuousMap h.continuous

/-- The contraction $x \mapsto x / 2$ on $\mathbb{R}$ satisfies
`IsPrintedGeneralizedKannanWith (1 / 2)`. -/
theorem isPrintedGeneralizedKannanWith_half :
    IsPrintedGeneralizedKannanWith (1 / 2) (fun x : ℝ ↦ x / 2) := by
  have h := isTrianglePerimeterContractionWith_iff_cyclic.mp isTrianglePerimeterContractionWith_half
  exact ⟨by norm_num, by norm_num, h.2.2⟩

/-- The contraction $x \mapsto x / 2$ on $\mathbb{R}$ satisfies `IsPrintedGeneralizedKannan`. -/
theorem isPrintedGeneralizedKannan_half :
    IsPrintedGeneralizedKannan (fun x : ℝ ↦ x / 2) :=
  isPrintedGeneralizedKannanWith_half.isPrintedGeneralizedKannan

/-- The map $x \mapsto x / 2$ on $\mathbb{R}$ fails `IsGeneralizedKannanWith lam` for every
$\lambda \in \mathbb{R}$, witnessed on $(-1, 0, 1)$ where the image perimeter is $2$ while the
displacement sum is $1$. -/
theorem not_isGeneralizedKannanWith_half (lam : ℝ) :
    ¬ IsGeneralizedKannanWith lam (fun x : ℝ ↦ x / 2) := by
  intro h
  have hlt := (isGeneralizedKannanWith_iff_dist.mp h).2.1
  have hbd := (isGeneralizedKannanWith_iff_dist.mp h).2.2
    (x := -1) (y := 0) (z := 1) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.dist_eq] at hbd
  linarith

/-- The map $x \mapsto x / 2$ on $\mathbb{R}$ is not a Petrov–Bisht generalized Kannan mapping,
showing that `IsPrintedGeneralizedKannan` does not imply `IsGeneralizedKannan` either. -/
theorem not_isGeneralizedKannan_half : ¬ IsGeneralizedKannan (fun x : ℝ ↦ x / 2) :=
  fun ⟨lam, hlam⟩ ↦ not_isGeneralizedKannanWith_half lam hlam

/-- Petrov–Bisht fixed-point theorem on complete metric spaces with $|X| \ge 3$: if
$T(Tx) \ne x$ for all $x \in X$ with $Tx \ne x$ and $T$ is a generalized Kannan mapping, then $T$
has a fixed point and at most $2$ fixed points (`encard ≤ 2`). -/
theorem exists_isFixedPt_and_encard_le_two_of_isGeneralizedKannan {X : Type*} [MetricSpace X]
    [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hT : IsGeneralizedKannan T) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).encard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_enatCard hcard
  exact ⟨hT.exists_isFixedPt hper, hT.encard_fixedPoints_le_two⟩

/-- Natural-number cardinality variant (`Finite` and `ncard ≤ 2`) of
`Metric.exists_isFixedPt_and_encard_le_two_of_isGeneralizedKannan`. -/
theorem exists_isFixedPt_and_ncard_le_two_of_isGeneralizedKannan {X : Type*} [MetricSpace X]
    [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hT : IsGeneralizedKannan T) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).Finite ∧ (fixedPoints T).ncard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_enatCard hcard
  exact ⟨hT.exists_isFixedPt hper, hT.finite_fixedPoints, hT.ncard_fixedPoints_le_two⟩

/-- Under the literal printed hypothesis `IsPrintedGeneralizedKannan T` on a complete metric space
with $|X| \ge 3$, if $T(Tx) \ne x$ whenever $Tx \ne x$, then $T$ also admits a fixed point and has
at most $2$ fixed points (`encard ≤ 2`) as a special case of Petrov's theorem. -/
theorem exists_isFixedPt_and_encard_le_two_of_isPrintedGeneralizedKannan {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hT : IsPrintedGeneralizedKannan T) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).encard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_enatCard hcard
  have htri := hT.isTrianglePerimeterContraction
  exact ⟨htri.exists_isFixedPt (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mp hper),
    htri.encard_fixedPoints_le_two⟩

/-- Natural-number cardinality variant (`Finite` and `ncard ≤ 2`) of
`Metric.exists_isFixedPt_and_encard_le_two_of_isPrintedGeneralizedKannan`. -/
theorem exists_isFixedPt_and_ncard_le_two_of_isPrintedGeneralizedKannan {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hT : IsPrintedGeneralizedKannan T) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).Finite ∧ (fixedPoints T).ncard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_enatCard hcard
  have htri := hT.isTrianglePerimeterContraction
  exact ⟨htri.exists_isFixedPt (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mp hper),
    htri.finite_fixedPoints, htri.ncard_fixedPoints_le_two⟩

/-- Chatterjea's fixed-point theorem: on a nonempty complete metric space, if $0 \le \lambda < 1/2$
and $d(Tx, Ty) \le \lambda \bigl(d(x, Ty) + d(y, Tx)\bigr)$ for every $x, y \in X$, then $T$ admits
a unique fixed point. -/
theorem existsUnique_fixedPt_of_chatterjea_bound {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1 / 2)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ lam * (dist x (T y) + dist y (T x))) :
    ∃! p : X, IsFixedPt T p :=
  (isChatterjeaContraction_iff.mpr ⟨hlam₀, hlam₁, hT⟩).existsUnique_fixedPt

end IntroductoryResults

/-! ### Section 2: Generalized Chatterjea Mappings and Equilateral Example -/

section ChatterjeaTripleSum

open Function

/-- Six-term cross-distance functional
$N_T(x, y, z) = d(x, Ty) + d(y, Tx) + d(y, Tz) + d(z, Tx) + d(z, Ty) + d(x, Tz)$ appearing on the
right-hand side of the generalized Chatterjea contraction inequality. -/
def chatterjeaTripleSum {X : Type*} [PseudoMetricSpace X] (T : X → X) (x y z : X) : ℝ :=
  dist x (T y) + dist y (T x) + dist y (T z) + dist z (T x) + dist z (T y) + dist x (T z)

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Explicit unfolding formula for `Metric.chatterjeaTripleSum`. -/
lemma chatterjeaTripleSum_def (T : X → X) (x y z : X) :
    chatterjeaTripleSum T x y z =
      dist x (T y) + dist y (T x) + dist y (T z) + dist z (T x) + dist z (T y) + dist x (T z) :=
  rfl

/-- `Metric.chatterjeaTripleSum` is nonnegative for all triples $(x, y, z)$. -/
theorem chatterjeaTripleSum_nonneg (T : X → X) (x y z : X) :
    0 ≤ chatterjeaTripleSum T x y z := by
  rw [chatterjeaTripleSum_def]
  linarith [dist_nonneg (x := x) (y := T y), dist_nonneg (x := y) (y := T x),
    dist_nonneg (x := y) (y := T z), dist_nonneg (x := z) (y := T x),
    dist_nonneg (x := z) (y := T y), dist_nonneg (x := x) (y := T z)]

/-- Swapping the first two arguments leaves `Metric.chatterjeaTripleSum` unchanged. -/
theorem chatterjeaTripleSum_comm_left (T : X → X) (x y z : X) :
    chatterjeaTripleSum T y x z = chatterjeaTripleSum T x y z := by
  rw [chatterjeaTripleSum_def, chatterjeaTripleSum_def]; ring

/-- Swapping the last two arguments leaves `Metric.chatterjeaTripleSum` unchanged. -/
theorem chatterjeaTripleSum_comm_right (T : X → X) (x y z : X) :
    chatterjeaTripleSum T x z y = chatterjeaTripleSum T x y z := by
  rw [chatterjeaTripleSum_def, chatterjeaTripleSum_def]; ring

/-- Swapping the first and third arguments leaves `Metric.chatterjeaTripleSum` unchanged. -/
theorem chatterjeaTripleSum_comm_outer (T : X → X) (x y z : X) :
    chatterjeaTripleSum T z y x = chatterjeaTripleSum T x y z := by
  rw [chatterjeaTripleSum_def, chatterjeaTripleSum_def]; ring

/-- Cyclically rotating $(x, y, z)$ leaves `Metric.chatterjeaTripleSum` unchanged. -/
theorem chatterjeaTripleSum_rotate (T : X → X) (x y z : X) :
    chatterjeaTripleSum T y z x = chatterjeaTripleSum T x y z := by
  rw [chatterjeaTripleSum_def, chatterjeaTripleSum_def]; ring

/-- Degenerate evaluation of `Metric.chatterjeaTripleSum` when the first two arguments coincide. -/
@[simp]
lemma chatterjeaTripleSum_self_left (T : X → X) (x z : X) :
    chatterjeaTripleSum T x x z =
      2 * dist x (T x) + 2 * dist x (T z) + 2 * dist z (T x) := by
  rw [chatterjeaTripleSum_def]; ring

/-- Degenerate evaluation of `Metric.chatterjeaTripleSum` when the last two arguments coincide. -/
@[simp]
lemma chatterjeaTripleSum_self_right (T : X → X) (x y : X) :
    chatterjeaTripleSum T x y y =
      2 * dist x (T y) + 2 * dist y (T x) + 2 * dist y (T y) := by
  rw [chatterjeaTripleSum_def]; ring

/-- Degenerate evaluation of `Metric.chatterjeaTripleSum` when the outer arguments coincide. -/
@[simp]
lemma chatterjeaTripleSum_self_outer (T : X → X) (x y : X) :
    chatterjeaTripleSum T x y x =
      2 * dist x (T y) + 2 * dist y (T x) + 2 * dist x (T x) := by
  rw [chatterjeaTripleSum_def]; ring

/-- Degenerate evaluation of `Metric.chatterjeaTripleSum` when all three arguments coincide. -/
@[simp 1100]
lemma chatterjeaTripleSum_self (T : X → X) (x : X) :
    chatterjeaTripleSum T x x x = 6 * dist x (T x) := by
  rw [chatterjeaTripleSum_def]; ring

/-- On any triple of fixed points of $T$, `Metric.chatterjeaTripleSum` equals twice the triangle
perimeter $2 \, p(x, y, z)$. -/
theorem chatterjeaTripleSum_of_isFixedPt_triple {T : X → X} {x y z : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    chatterjeaTripleSum T x y z = 2 * trianglePerimeter x y z := by
  rw [chatterjeaTripleSum_def, trianglePerimeter_def, hx.eq, hy.eq, hz.eq,
    dist_comm y x, dist_comm z x, dist_comm z y]
  ring

end PseudoMetric

end ChatterjeaTripleSum

section GeneralizedChatterjeaPredicates

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized Chatterjea contraction*
with parameter $\lambda \in [0, 1/2)$ if $p(Tx, Ty, Tz) \le \lambda \, N_T(x, y, z)$ for all
pairwise distinct points $x, y, z \in X$. -/
def IsGeneralizedChatterjeaWith {X : Type*} [PseudoMetricSpace X] (lam : ℝ) (T : X → X) : Prop :=
  0 ≤ lam ∧ lam < 1 / 2 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      trianglePerimeter (T x) (T y) (T z) ≤ lam * chatterjeaTripleSum T x y z

/-- Unfolding characterization of `Metric.IsGeneralizedChatterjeaWith lam T`. -/
@[grind =]
lemma isGeneralizedChatterjeaWith_iff {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X} :
    IsGeneralizedChatterjeaWith lam T ↔
      0 ≤ lam ∧ lam < 1 / 2 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          trianglePerimeter (T x) (T y) (T z) ≤ lam * chatterjeaTripleSum T x y z :=
  Iff.rfl

/-- Explicit distance characterization of `Metric.IsGeneralizedChatterjeaWith lam T` in terms of
cyclic perimeter $d(Tx, Ty) + d(Ty, Tz) + d(Tz, Tx)$ and the six cross-distances
$d(x, Ty) + d(y, Tx) + d(y, Tz) + d(z, Tx) + d(z, Ty) + d(x, Tz)$. -/
theorem isGeneralizedChatterjeaWith_iff_dist {X : Type*} [PseudoMetricSpace X] {lam : ℝ}
    {T : X → X} :
    IsGeneralizedChatterjeaWith lam T ↔
      0 ≤ lam ∧ lam < 1 / 2 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
            lam * (dist x (T y) + dist y (T x) + dist y (T z) + dist z (T x) +
              dist z (T y) + dist x (T z)) := by
  simp only [isGeneralizedChatterjeaWith_iff, trianglePerimeter_eq_add_dist_comm,
    chatterjeaTripleSum_def]

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized Chatterjea contraction*
if it satisfies `Metric.IsGeneralizedChatterjeaWith lam T` for some $\lambda \in [0, 1/2)$. -/
def IsGeneralizedChatterjea {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ lam : ℝ, IsGeneralizedChatterjeaWith lam T

/-- Unfolding characterization of `Metric.IsGeneralizedChatterjea T`. -/
@[grind =]
lemma isGeneralizedChatterjea_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGeneralizedChatterjea T ↔ ∃ lam : ℝ, IsGeneralizedChatterjeaWith lam T :=
  Iff.rfl

/-- Explicit distance characterization of `Metric.IsGeneralizedChatterjea T`. -/
theorem isGeneralizedChatterjea_iff_dist {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGeneralizedChatterjea T ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 / 2 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
            lam * (dist x (T y) + dist y (T x) + dist y (T z) + dist z (T x) +
              dist z (T y) + dist x (T z)) := by
  simp only [isGeneralizedChatterjea_iff, isGeneralizedChatterjeaWith_iff_dist]

namespace IsGeneralizedChatterjeaWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}

/-- Nonnegativity $\lambda \ge 0$ of the generalized Chatterjea parameter. -/
theorem lambda_nonneg (hT : IsGeneralizedChatterjeaWith lam T) : 0 ≤ lam :=
  hT.1

/-- Strict upper bound $\lambda < 1 / 2$ of the generalized Chatterjea parameter. -/
theorem lambda_lt_half (hT : IsGeneralizedChatterjeaWith lam T) : lam < 1 / 2 :=
  hT.2.1

/-- Generalized Chatterjea inequality in terms of `trianglePerimeter` and `chatterjeaTripleSum` on
pairwise distinct triples. -/
theorem bound (hT : IsGeneralizedChatterjeaWith lam T) {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    trianglePerimeter (T x) (T y) (T z) ≤ lam * chatterjeaTripleSum T x y z :=
  hT.2.2 hxy hyz hxz

/-- Generalized Chatterjea inequality in explicit distance form on pairwise distinct triples. -/
theorem bound_dist (hT : IsGeneralizedChatterjeaWith lam T) {x y z : X} (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) :
    dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
      lam * (dist x (T y) + dist y (T x) + dist y (T z) + dist z (T x) +
        dist z (T y) + dist x (T z)) :=
  (isGeneralizedChatterjeaWith_iff_dist.mp hT).2.2 hxy hyz hxz

/-- Monotonicity of `IsGeneralizedChatterjeaWith` in the contraction parameter $\lambda$. -/
theorem mono {μ : ℝ} (hT : IsGeneralizedChatterjeaWith lam T) (hle : lam ≤ μ) (hμ : μ < 1 / 2) :
    IsGeneralizedChatterjeaWith μ T :=
  ⟨hT.lambda_nonneg.trans hle, hμ, fun x y z hxy hyz hxz ↦
    (hT.bound hxy hyz hxz).trans
      (mul_le_mul_of_nonneg_right hle (chatterjeaTripleSum_nonneg T x y z))⟩

/-- Forget the explicit parameter $\lambda$ to obtain `IsGeneralizedChatterjea T`. -/
theorem isGeneralizedChatterjea (hT : IsGeneralizedChatterjeaWith lam T) :
    IsGeneralizedChatterjea T :=
  ⟨lam, hT⟩

end PseudoMetric

/-- On a linearly ordered pseudometric space, $S_3$-symmetry of `trianglePerimeter` and
`chatterjeaTripleSum` reduces verifying `IsGeneralizedChatterjeaWith lam T` on all pairwise
distinct triples to strictly increasing triples $x < y < z$. -/
theorem of_strictMono_triple {X : Type*} [PseudoMetricSpace X] [LinearOrder X] {lam : ℝ}
    {T : X → X} (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1 / 2)
    (hbound : ∀ ⦃x y z : X⦄, x < y → y < z →
      trianglePerimeter (T x) (T y) (T z) ≤ lam * chatterjeaTripleSum T x y z) :
    IsGeneralizedChatterjeaWith lam T := by
  have hlt_xy : ∀ {u v w : X}, u < v → v ≠ w → u ≠ w →
      trianglePerimeter (T u) (T v) (T w) ≤ lam * chatterjeaTripleSum T u v w := by
    intro u v w huv hvw huw
    rcases lt_or_gt_of_ne hvw with hvw_lt | hwv_lt
    · exact hbound huv hvw_lt
    · rcases lt_or_gt_of_ne huw with huw_lt | hwu_lt
      · rw [trianglePerimeter_comm_right, chatterjeaTripleSum_comm_right]
        exact hbound huw_lt hwv_lt
      · rw [trianglePerimeter_rotate (T w) (T u) (T v), chatterjeaTripleSum_rotate T w u v]
        exact hbound hwu_lt huv
  refine ⟨hlam₀, hlam₁, fun x y z hxy hyz hxz ↦ ?_⟩
  rcases lt_or_gt_of_ne hxy with hxy_lt | hyx_lt
  · exact hlt_xy hxy_lt hyz hxz
  · rw [trianglePerimeter_comm_left, chatterjeaTripleSum_comm_left]
    exact hlt_xy hyx_lt hxz hyz

end IsGeneralizedChatterjeaWith

end GeneralizedChatterjeaPredicates

section ChatterjeaSubclassBridge

/-- Adding the two-point Chatterjea inequalities for the three pairs $(x, y)$, $(x, z)$, and
$(y, z)$ yields $p(Tx, Ty, Tz) \le \lambda \, N_T(x, y, z)$ for every triple $x, y, z \in X$. -/
theorem IsChatterjeaContraction.chatterjea_triple_add {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {T : X → X} (hT : IsChatterjeaContraction lam T) (x y z : X) :
    trianglePerimeter (T x) (T y) (T z) ≤ lam * chatterjeaTripleSum T x y z := by
  have h := isChatterjeaContraction_iff.mp hT
  rw [trianglePerimeter_def, chatterjeaTripleSum_def]
  linarith [h.2.2 x y, h.2.2 x z, h.2.2 y z]

/-- Every classical Chatterjea contraction with parameter $\lambda \in [0, 1/2)$ is a generalized
Chatterjea contraction with the same parameter $\lambda$. -/
theorem IsChatterjeaContraction.isGeneralizedChatterjeaWith {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {T : X → X} (hT : IsChatterjeaContraction lam T) :
    IsGeneralizedChatterjeaWith lam T := by
  have h := isChatterjeaContraction_iff.mp hT
  exact ⟨h.1, h.2.1, fun x y z _ _ _ ↦ IsChatterjeaContraction.chatterjea_triple_add hT x y z⟩

/-- Every classical Chatterjea contraction satisfies
`Papers.arxiv_2404_00782.IsGeneralizedChatterjea`. -/
theorem IsChatterjeaContraction.isGeneralizedChatterjea {X : Type*} [PseudoMetricSpace X]
    {lam : ℝ} {T : X → X} (hT : IsChatterjeaContraction lam T) :
    IsGeneralizedChatterjea T :=
  ⟨lam, IsChatterjeaContraction.isGeneralizedChatterjeaWith hT⟩

end ChatterjeaSubclassBridge

section EquilateralExample

open Function

/-- `EquilateralThreePoint` has extended cardinality `ENat.card EquilateralThreePoint = 3`. -/
theorem enatCard_equilateralThreePoint : ENat.card EquilateralThreePoint = 3 := by
  let e : EquilateralThreePoint ≃ Fin 3 :=
    { toFun := fun | .a => 0 | .b => 1 | .c => 2
      invFun := fun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | _ => .c
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨n, hn⟩ ↦ by
        rcases n with _ | _ | _ | n <;> [rfl; rfl; rfl; omega] }
  rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rfl

/-- `EquilateralThreePoint` satisfies the cardinality hypothesis $|X| \ge 3$. -/
theorem three_le_enatCard_equilateralThreePoint : 3 ≤ ENat.card EquilateralThreePoint :=
  enatCard_equilateralThreePoint.ge

/-- `equilateralTwoFixedMap` ($a \mapsto a$, $b \mapsto b$, $c \mapsto a$) is not a classical
Chatterjea contraction for any $\lambda \in \mathbb{R}$, since $d(Ta, Tb) = 1$ while
$d(a, Tb) + d(b, Ta) = 2$. -/
theorem not_isChatterjeaContraction_equilateralTwoFixedMap (lam : ℝ) :
    ¬ IsChatterjeaContraction lam equilateralTwoFixedMap := by
  intro h
  have hlt := (isChatterjeaContraction_iff.mp h).2.1
  have hbd := (isChatterjeaContraction_iff.mp h).2.2 .a .b
  simp only [equilateralTwoFixedMap_a, equilateralTwoFixedMap_b,
    EquilateralThreePoint.dist_eq, reduceCtorEq, ↓reduceIte] at hbd
  linarith

/-- On any three pairwise distinct vertices of `EquilateralThreePoint`, the image triangle perimeter
under `equilateralTwoFixedMap` equals $2$. -/
theorem trianglePerimeter_equilateralTwoFixedMap {x y z : EquilateralThreePoint}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    trianglePerimeter (equilateralTwoFixedMap x) (equilateralTwoFixedMap y)
      (equilateralTwoFixedMap z) = 2 := by
  rw [trianglePerimeter_def]
  cases x <;> cases y <;> cases z <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | (simp only [equilateralTwoFixedMap_a, equilateralTwoFixedMap_b, equilateralTwoFixedMap_c,
        EquilateralThreePoint.dist_eq, reduceCtorEq, ↓reduceIte]; norm_num)

/-- On any three pairwise distinct vertices of `EquilateralThreePoint`, the six-term cross-distance
sum `Metric.chatterjeaTripleSum` for `equilateralTwoFixedMap` equals $5$. -/
theorem chatterjeaTripleSum_equilateralTwoFixedMap {x y z : EquilateralThreePoint}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    chatterjeaTripleSum equilateralTwoFixedMap x y z = 5 := by
  rw [chatterjeaTripleSum_def]
  cases x <;> cases y <;> cases z <;>
    first
    | exact absurd rfl hxy
    | exact absurd rfl hyz
    | exact absurd rfl hxz
    | (simp only [equilateralTwoFixedMap_a, equilateralTwoFixedMap_b, equilateralTwoFixedMap_c,
        EquilateralThreePoint.dist_eq, reduceCtorEq, ↓reduceIte]; norm_num)

/-- `equilateralTwoFixedMap` is a generalized Chatterjea contraction with parameter
$\lambda = 2 / 5 \in [0, 1/2)$, since $M(x, y, z) = 2 \le \frac{2}{5} \cdot 5 = \frac{2}{5}
N(x, y, z)$ on all pairwise distinct triples. -/
theorem isGeneralizedChatterjeaWith_equilateralTwoFixedMap :
    IsGeneralizedChatterjeaWith (2 / 5) equilateralTwoFixedMap := by
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  rw [trianglePerimeter_equilateralTwoFixedMap hxy hyz hxz,
    chatterjeaTripleSum_equilateralTwoFixedMap hxy hyz hxz]
  norm_num

/-- `equilateralTwoFixedMap` satisfies `Metric.IsGeneralizedChatterjea`. -/
theorem isGeneralizedChatterjea_equilateralTwoFixedMap :
    IsGeneralizedChatterjea equilateralTwoFixedMap :=
  isGeneralizedChatterjeaWith_equilateralTwoFixedMap.isGeneralizedChatterjea

/-- Separating witness on a three-point equilateral complete metric space: there exists a
generalized Chatterjea contraction without periodic points of minimal period $2$ that has exactly
two fixed points and is not a classical Chatterjea contraction for any parameter $\lambda$. -/
theorem exists_complete_generalizedChatterjea_two_fixedPoints_not_chatterjea :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      ENat.card X = 3 ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsGeneralizedChatterjea X m.toPseudoMetricSpace T ∧
        (∀ x : X, minimalPeriod T x ≠ 2) ∧
        (fixedPoints T).encard = 2 ∧
        (fixedPoints T).ncard = 2 ∧
        ∀ lam : ℝ, ¬ @IsChatterjeaContraction X m.toPseudoMetricSpace lam T :=
  ⟨EquilateralThreePoint, inferInstance, equilateralTwoFixedMap,
    enatCard_equilateralThreePoint, inferInstance,
    isGeneralizedChatterjea_equilateralTwoFixedMap,
    minimalPeriod_ne_two_equilateralTwoFixedMap,
    encard_fixedPoints_equilateralTwoFixedMap,
    ncard_fixedPoints_equilateralTwoFixedMap,
    not_isChatterjeaContraction_equilateralTwoFixedMap⟩

end EquilateralExample

end Papers.arxiv_2404_00782
