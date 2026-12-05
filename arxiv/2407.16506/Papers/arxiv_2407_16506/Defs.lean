module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Boucetta, "Kenmotsu Lie groups",
   arXiv:2407.16506, https://arxiv.org/abs/2407.16506. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

/-!
# Definitions for Kenmotsu Lie Groups and Kenmotsu Lie Algebras

Core definitions and equivalence theorems for left-invariant almost contact metric structures,
Kenmotsu Lie groups, Kenmotsu Lie algebras, and isomorphisms of Kenmotsu Lie groups, built on
canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms.

## Main declarations
- `IsLeftInvariantMetric`: left-invariance of a Riemannian metric on a Lie group, together with
  equivalence to left-translation isometry (`isLeftInvariantMetric_iff_inner_mfderiv_mul_left`).
- `IsLeftInvariantAlmostContactMetric`: left-invariance of `(g, φ, ξ)` for a smooth almost
  contact metric structure, with equivariance lemmas `φ_mfderiv_mul_left`, `ξ_mfderiv_mul_left`,
  `η_mulInvariantVectorField`, and `η_mfderiv_mul_left`.
- `IsKenmotsuLieGroup`: a Lie group equipped with a left-invariant `1`-Kenmotsu almost contact
  metric structure.
- `IsKenmotsuLieAlgebra`: algebraic Kenmotsu structure `(φ, ξ)` on a finite-dimensional real
  metric Lie algebra via `LieAlgebra.metricLeviCivita`.
- `isKenmotsuLieGroup_iff_isKenmotsuLieAlgebra`: equivalence between the manifold Kenmotsu
  condition and the algebraic Kenmotsu condition on `TangentSpace I (1 : G)`, plus the corollary
  `IsKenmotsuLieGroup.isKenmotsuLieAlgebra`.
- `IsKenmotsuLieGroupIso`: smooth Lie group isomorphisms intertwining the Riemannian metric, `ξ`,
  and `φ`, with `refl`, `trans`, `symm`, and the identity-point criterion
  `isKenmotsuLieGroupIso_of_one`.

## Source correspondence
Formalizes the definitions and equivalence in Mohamed Boucetta, "Kenmotsu Lie groups"
(`arXiv:2407.16506`, `main.tex`):
- Section 1: `IsLeftInvariantMetric`,
  `IsLeftInvariantAlmostContactMetric`, `IsKenmotsuLieGroup`, `IsKenmotsuLieGroupIso`.
- Section 2: `IsKenmotsuLieAlgebra`,
  `isKenmotsuLieGroup_iff_isKenmotsuLieAlgebra`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16506

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

section PrivateHelpers

private theorem inner_tangentSpace_congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} (hxy : x = y) (u v : E) :
    @inner ℝ (TangentSpace I x) _ u v = @inner ℝ (TangentSpace I y) _ u v := by
  subst hxy; rfl

private theorem mulInvariantVectorField_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (a b : TangentSpace I (1 : G)) (g : G) :
    mulInvariantVectorField (a - b) g =
      mulInvariantVectorField a g - mulInvariantVectorField b g := by
  change mfderiv I I (g * ·) (1 : G) (a - b) =
    mfderiv I I (g * ·) (1 : G) a - mfderiv I I (g * ·) (1 : G) b
  exact map_sub _ a b

private theorem mulInvariantVectorField_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (c : ℝ) (a : TangentSpace I (1 : G)) (g : G) :
    mulInvariantVectorField (c • a) g = c • mulInvariantVectorField a g := by
  change mfderiv I I (g * ·) (1 : G) (c • a) = c • mfderiv I I (g * ·) (1 : G) a
  exact map_smul _ c a

private theorem mulInvariantVectorField_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {ι : Type*} (s : Finset ι) (v : ι → TangentSpace I (1 : G)) (g : G) :
    mulInvariantVectorField (∑ i ∈ s, v i) g = ∑ i ∈ s, mulInvariantVectorField (v i) g := by
  change mfderiv I I (g * ·) (1 : G) (∑ i ∈ s, v i) =
    ∑ i ∈ s, mfderiv I I (g * ·) (1 : G) (v i)
  exact map_sum _ v s

end PrivateHelpers

/-! ### Left-Invariant Riemannian Metrics -/

section LeftInvariantMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]

/-- A Riemannian metric on a smooth Lie group `G` is left-invariant if the inner product of any
pair of left-invariant vector fields is constant and equals their inner product at `1`. -/
def IsLeftInvariantMetric : Prop :=
  ∀ (g : G) (a b : TangentSpace I (1 : G)),
    ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫

/-- Characterization of a left-invariant Riemannian metric on left-invariant vector fields. -/
theorem isLeftInvariantMetric_iff :
    IsLeftInvariantMetric I G ↔
      ∀ (g : G) (a b : TangentSpace I (1 : G)),
        ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫ :=
  Iff.rfl

variable {I G}

/-- Evaluating a left-invariant Riemannian metric on two left-invariant vector fields gives their
inner product at the identity. -/
theorem IsLeftInvariantMetric.inner_mulInvariantVectorField
    (h : IsLeftInvariantMetric I G) (g : G) (a b : TangentSpace I (1 : G)) :
    ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫ :=
  h g a b

/-- Every left translation on a Lie group with a left-invariant Riemannian metric is an isometry
on tangent spaces. -/
theorem IsLeftInvariantMetric.inner_mfderiv_mul_left [ContMDiffMul I 1 G]
    (h : IsLeftInvariantMetric I G) (g x : G) (u v : TangentSpace I x) :
    ⟪mfderiv I I (g * ·) x u, mfderiv I I (g * ·) x v⟫ = ⟪u, v⟫ :=
  TauCeti.inner_mfderiv_mul_left_of_inner_mulInvariantVectorField
    h.inner_mulInvariantVectorField g x u v

/-- A Riemannian metric on a smooth Lie group is left-invariant if and only if every left
translation acts by linear isometries on tangent spaces. -/
theorem isLeftInvariantMetric_iff_inner_mfderiv_mul_left [ContMDiffMul I 1 G] :
    IsLeftInvariantMetric I G ↔
      ∀ (g x : G) (u v : TangentSpace I x),
        ⟪mfderiv I I (g * ·) x u, mfderiv I I (g * ·) x v⟫ = ⟪u, v⟫ := by
  refine ⟨fun h ↦ h.inner_mfderiv_mul_left, fun h g a b ↦ ?_⟩
  exact (inner_tangentSpace_congr I (mul_one g).symm
    (mulInvariantVectorField a g) (mulInvariantVectorField b g)).trans (h g 1 a b)

end LeftInvariantMetric

/-! ### Left-Invariant Almost Contact Metric Structures -/

section LeftInvariantAlmostContact

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]

/-- A smooth almost contact metric structure `S = (φ, ξ, η, g)` on a smooth Lie group `G` is
left-invariant if its metric, characteristic vector field `ξ`, and `(1, 1)`-tensor field `φ` are
all left-invariant. -/
structure IsLeftInvariantAlmostContactMetric
    (S : TauCeti.Manifold.AlmostContactMetricStructure I G) : Prop where
  /-- The underlying Riemannian metric is left-invariant. -/
  metric_leftInvariant : IsLeftInvariantMetric I G
  /-- The characteristic vector field `ξ` is left-invariant. -/
  ξ_leftInvariant : ∀ g : G, S.ξ g = mulInvariantVectorField (S.ξ 1) g
  /-- The `(1, 1)`-tensor field `φ` commutes with left translation from the identity. -/
  φ_leftInvariant : ∀ (g : G) (v : TangentSpace I (1 : G)),
    S.φ g (mulInvariantVectorField v g) = mulInvariantVectorField (S.φ 1 v) g

/-- Unpacked characterization of `IsLeftInvariantAlmostContactMetric`. -/
@[simp, grind =]
theorem isLeftInvariantAlmostContactMetric_iff
    (S : TauCeti.Manifold.AlmostContactMetricStructure I G) :
    IsLeftInvariantAlmostContactMetric S ↔
      IsLeftInvariantMetric I G ∧
        (∀ g : G, S.ξ g = mulInvariantVectorField (S.ξ 1) g) ∧
        (∀ (g : G) (v : TangentSpace I (1 : G)),
          S.φ g (mulInvariantVectorField v g) = mulInvariantVectorField (S.φ 1 v) g) :=
  ⟨fun h ↦ ⟨h.metric_leftInvariant, h.ξ_leftInvariant, h.φ_leftInvariant⟩,
   fun ⟨hm, hξ, hφ⟩ ↦ ⟨hm, hξ, hφ⟩⟩

/-- For a left-invariant almost contact metric structure, the differential of left translation
intertwines `φ`. -/
theorem IsLeftInvariantAlmostContactMetric.φ_mfderiv_mul_left
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (h : IsLeftInvariantAlmostContactMetric S) (g x : G) (u : TangentSpace I x) :
    S.φ (g * x) (mfderiv I I (g * ·) x u) = mfderiv I I (g * ·) x (S.φ x u) := by
  obtain ⟨v, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  rw [mfderiv_mul_left_mulInvariantVectorField, h.φ_leftInvariant, h.φ_leftInvariant,
    mfderiv_mul_left_mulInvariantVectorField]

/-- For a left-invariant almost contact metric structure, the differential of left translation
maps `ξ` to `ξ`. -/
theorem IsLeftInvariantAlmostContactMetric.ξ_mfderiv_mul_left
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (h : IsLeftInvariantAlmostContactMetric S) (g x : G) :
    mfderiv I I (g * ·) x (S.ξ x) = S.ξ (g * x) := by
  rw [h.ξ_leftInvariant x, h.ξ_leftInvariant (g * x), mfderiv_mul_left_mulInvariantVectorField]

/-- For a left-invariant almost contact metric structure, `η` is constant on left-invariant vector
fields. -/
theorem IsLeftInvariantAlmostContactMetric.η_mulInvariantVectorField
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (h : IsLeftInvariantAlmostContactMetric S) (g : G) (v : TangentSpace I (1 : G)) :
    S.η g (mulInvariantVectorField v g) = S.η 1 v := by
  rw [← S.inner_ξ_right, ← S.inner_ξ_right, h.ξ_leftInvariant g,
    h.metric_leftInvariant.inner_mulInvariantVectorField]

/-- For a left-invariant almost contact metric structure, `η` is invariant under the differential
of left translation. -/
theorem IsLeftInvariantAlmostContactMetric.η_mfderiv_mul_left
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (h : IsLeftInvariantAlmostContactMetric S) (g x : G) (u : TangentSpace I x) :
    S.η (g * x) (mfderiv I I (g * ·) x u) = S.η x u := by
  obtain ⟨v, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  rw [mfderiv_mul_left_mulInvariantVectorField, h.η_mulInvariantVectorField,
    h.η_mulInvariantVectorField]

end LeftInvariantAlmostContact

/-! ### Kenmotsu Lie Groups -/

section KenmotsuLieGroup

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I ∞ E (fun g : G ↦ TangentSpace I g)]

/-- A smooth almost contact metric structure `S` on a finite-dimensional smooth Lie group `G`
makes `G` a Kenmotsu Lie group if `S` is left-invariant and satisfies the `1`-Kenmotsu covariant
derivative condition. -/
def IsKenmotsuLieGroup (S : TauCeti.Manifold.AlmostContactMetricStructure I G) : Prop :=
  IsLeftInvariantAlmostContactMetric S ∧ S.IsBetaKenmotsu (fun _ ↦ 1)

/-- Definitional unfolding of `IsKenmotsuLieGroup`. -/
theorem isKenmotsuLieGroup_def (S : TauCeti.Manifold.AlmostContactMetricStructure I G) :
    IsKenmotsuLieGroup S ↔ IsLeftInvariantAlmostContactMetric S ∧ S.IsBetaKenmotsu (fun _ ↦ 1) :=
  Iff.rfl

/-- Characterization of `IsKenmotsuLieGroup` as left-invariance together with the `1`-Kenmotsu
condition. -/
@[simp, grind =]
theorem isKenmotsuLieGroup_iff (S : TauCeti.Manifold.AlmostContactMetricStructure I G) :
    IsKenmotsuLieGroup S ↔ IsLeftInvariantAlmostContactMetric S ∧ S.IsBetaKenmotsu (fun _ ↦ 1) :=
  Iff.rfl

/-- A Kenmotsu Lie group structure is left-invariant. -/
theorem IsKenmotsuLieGroup.leftInvariant
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G} (h : IsKenmotsuLieGroup S) :
    IsLeftInvariantAlmostContactMetric S :=
  h.1

/-- A Kenmotsu Lie group structure satisfies the `1`-Kenmotsu covariant derivative identity. -/
theorem IsKenmotsuLieGroup.isBetaKenmotsu
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G} (h : IsKenmotsuLieGroup S) :
    S.IsBetaKenmotsu (fun _ ↦ 1) :=
  h.2

end KenmotsuLieGroup

/-! ### Kenmotsu Lie Algebras -/

section KenmotsuLieAlgebra

variable {L : Type*} [PaperLib.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- An algebraic Kenmotsu structure `(φ, ξ)` on a finite-dimensional real metric Lie algebra `L`,
characterized by unit norm of `ξ`, the almost contact and metric compatibility identities, and the
algebraic Kenmotsu identity for the Levi-Civita product `LieAlgebra.metricLeviCivita`. -/
structure IsKenmotsuLieAlgebra (φ : L →ₗ[ℝ] L) (ξ : L) : Prop where
  /-- Unit norm squared of the characteristic vector: `⟪ξ, ξ⟫ = 1`. -/
  inner_ξ_ξ : ⟪ξ, ξ⟫ = 1
  /-- Almost contact identity: `φ (φ X) = -X + ⟪X, ξ⟫ • ξ`. -/
  φ_apply_φ : ∀ X : L, φ (φ X) = -X + ⟪X, ξ⟫ • ξ
  /-- Metric compatibility: `⟪φ X, φ Y⟫ = ⟪X, Y⟫ - ⟪X, ξ⟫ * ⟪Y, ξ⟫`. -/
  inner_φ_φ : ∀ X Y : L, ⟪φ X, φ Y⟫ = ⟪X, Y⟫ - ⟪X, ξ⟫ * ⟪Y, ξ⟫
  /-- Algebraic Kenmotsu identity for the Levi-Civita product. -/
  metricLeviCivita_φ : ∀ X Y : L,
    LieAlgebra.metricLeviCivita X (φ Y) - φ (LieAlgebra.metricLeviCivita X Y) =
      ⟪φ X, Y⟫ • ξ - ⟪Y, ξ⟫ • φ X

/-- Definitional unfolding of `IsKenmotsuLieAlgebra`. -/
theorem isKenmotsuLieAlgebra_def (φ : L →ₗ[ℝ] L) (ξ : L) :
    IsKenmotsuLieAlgebra φ ξ ↔
      ⟪ξ, ξ⟫ = 1 ∧
        (∀ X : L, φ (φ X) = -X + ⟪X, ξ⟫ • ξ) ∧
        (∀ X Y : L, ⟪φ X, φ Y⟫ = ⟪X, Y⟫ - ⟪X, ξ⟫ * ⟪Y, ξ⟫) ∧
        (∀ X Y : L,
          LieAlgebra.metricLeviCivita X (φ Y) - φ (LieAlgebra.metricLeviCivita X Y) =
            ⟪φ X, Y⟫ • ξ - ⟪Y, ξ⟫ • φ X) :=
  ⟨fun h ↦ ⟨h.inner_ξ_ξ, h.φ_apply_φ, h.inner_φ_φ, h.metricLeviCivita_φ⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Unpacked characterization of `IsKenmotsuLieAlgebra`. -/
@[simp, grind =]
theorem isKenmotsuLieAlgebra_iff (φ : L →ₗ[ℝ] L) (ξ : L) :
    IsKenmotsuLieAlgebra φ ξ ↔
      ⟪ξ, ξ⟫ = 1 ∧
        (∀ X : L, φ (φ X) = -X + ⟪X, ξ⟫ • ξ) ∧
        (∀ X Y : L, ⟪φ X, φ Y⟫ = ⟪X, Y⟫ - ⟪X, ξ⟫ * ⟪Y, ξ⟫) ∧
        (∀ X Y : L,
          LieAlgebra.metricLeviCivita X (φ Y) - φ (LieAlgebra.metricLeviCivita X Y) =
            ⟪φ X, Y⟫ • ξ - ⟪Y, ξ⟫ • φ X) :=
  isKenmotsuLieAlgebra_def φ ξ

end KenmotsuLieAlgebra

/-! ### Lie Group to Lie Algebra Equivalence Bridge -/

section EquivalenceBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I ∞ E (fun g : G ↦ TangentSpace I g)]

private theorem covDerivPhi_zero_right
    (S : TauCeti.Manifold.AlmostContactMetricStructure I G)
    (X : Π g : G, TangentSpace I g) (g : G) :
    S.covDerivPhi X 0 g = 0 := by
  have hφ0 : (fun y ↦ S.φ y ((0 : Π x : G, TangentSpace I x) y)) = 0 :=
    funext fun y ↦ map_zero (S.φ y)
  have hcov := (leviCivitaConnection I G).isCovariantDerivativeOn (s := Set.univ)
  rw [S.covDerivPhi_def, hφ0, hcov.zero (Set.mem_univ g), zero_apply, map_zero, sub_self]

private theorem covDerivPhi_sum_right {ι : Type*}
    (S : TauCeti.Manifold.AlmostContactMetricStructure I G)
    (X : Π g : G, TangentSpace I g) (s : Finset ι)
    (V : ι → Π g : G, TangentSpace I g)
    (hV : ∀ i ∈ s, CMDiff ∞ (T% (V i))) (g : G) :
    S.covDerivPhi X (∑ i ∈ s, V i) g = ∑ i ∈ s, S.covDerivPhi X (V i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covDerivPhi_zero_right]
  | insert a s ha ih =>
    have haV : CMDiff ∞ (T% (V a)) := hV a (Finset.mem_insert_self a s)
    have hsV : ∀ i ∈ s, CMDiff ∞ (T% (V i)) := fun i hi ↦ hV i (Finset.mem_insert_of_mem hi)
    have hsum : CMDiff ∞ (T% (∑ i ∈ s, V i)) := by
      have h := ContMDiff.sum_section (I := I) (F := E)
        (V := fun y : G ↦ TangentSpace I y) (s := s) (t := V) hsV
      exact h.congr fun y ↦ by
        change TotalSpace.mk' E y ((∑ i ∈ s, V i) y) = TotalSpace.mk' E y (∑ i ∈ s, V i y)
        rw [Finset.sum_apply]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, S.covDerivPhi_add_right X haV hsum g, ih hsV]

private theorem covDerivPhi_mulInvariantVectorField
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (hinv : IsLeftInvariantAlmostContactMetric S)
    (a b : TangentSpace I (1 : G)) (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    S.covDerivPhi (mulInvariantVectorField a) (mulInvariantVectorField b) g =
      mulInvariantVectorField
        (LieAlgebra.metricLeviCivita a (S.φ 1 b) -
          S.φ 1 (LieAlgebra.metricLeviCivita a b)) g := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  dsimp only
  have hcov : (leviCivitaConnection I G).IsLeviCivitaConnection :=
    isLeviCivitaConnection_leviCivitaConnection I (M := G)
  have hφb : (fun y ↦ S.φ y (mulInvariantVectorField b y)) =
      mulInvariantVectorField (S.φ 1 b) :=
    funext fun y ↦ hinv.φ_leftInvariant y b
  rw [S.covDerivPhi_def, hφb,
    hcov.apply_mulInvariantVectorField_eq_metricLeviCivita
      hinv.metric_leftInvariant.inner_mulInvariantVectorField a (S.φ 1 b) g,
    hcov.apply_mulInvariantVectorField_eq_metricLeviCivita
      hinv.metric_leftInvariant.inner_mulInvariantVectorField a b g,
    hinv.φ_leftInvariant, ← mulInvariantVectorField_sub]

/-- For a left-invariant almost contact metric structure `S` on a finite-dimensional smooth Lie
group `G`, `S` is `1`-Kenmotsu if and only if `(S.φ 1, S.ξ 1)` is a Kenmotsu Lie algebra structure
on `TangentSpace I (1 : G)`. -/
theorem isKenmotsuLieGroup_iff_isKenmotsuLieAlgebra
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G}
    (hinv : IsLeftInvariantAlmostContactMetric S) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    S.IsBetaKenmotsu (fun _ ↦ 1) ↔ IsKenmotsuLieAlgebra (S.φ 1) (S.ξ 1) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  constructor
  · intro hK
    refine ⟨S.inner_ξ_ξ 1, fun X ↦ ?_, fun X Y ↦ ?_, fun X Y ↦ ?_⟩
    · rw [S.φ_apply_φ 1 X, S.inner_ξ_right]
    · rw [S.inner_φ_φ' 1 X Y, S.inner_ξ_right, S.inner_ξ_right]
    · have hEq := ((S.isBetaKenmotsu_iff _).mp hK).2
        (contMDiff_mulInvariantVectorField_infty X)
        (contMDiff_mulInvariantVectorField_infty Y) 1
      rw [covDerivPhi_mulInvariantVectorField hinv X Y 1, mulInvariantVectorField_one,
        mulInvariantVectorField_one, mulInvariantVectorField_one, one_smul,
        ← S.inner_ξ_right] at hEq
      exact hEq
  · intro hAlg
    rw [S.isBetaKenmotsu_iff]
    refine ⟨contMDiff_const, fun X Y _ hY g ↦ ?_⟩
    obtain ⟨a, ha⟩ := TauCeti.exists_mulInvariantVectorField_eq (X g)
    have hX_congr : S.covDerivPhi X Y g = S.covDerivPhi (mulInvariantVectorField a) Y g := by
      rw [S.covDerivPhi_def, S.covDerivPhi_def, ha]
    let b := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
    let f : Fin (Module.finrank ℝ (TangentSpace I (1 : G))) → G → ℝ :=
      fun i y ↦ ⟪Y y, mulInvariantVectorField (b i) y⟫
    have hf : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i) := fun i ↦
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : G ↦ TangentSpace I y) hY
        (contMDiff_mulInvariantVectorField_infty (b i))
    have hY_eq : Y = ∑ i, f i • mulInvariantVectorField (b i) := by
      funext y
      obtain ⟨w, hw⟩ := TauCeti.exists_mulInvariantVectorField_eq (Y y)
      rw [Finset.sum_apply, ← hw]
      have hw_sum : w = ∑ i, f i y • b i := by
        have hrepr := (b.sum_repr' w).symm
        refine hrepr.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        dsimp only [f]
        rw [← hw, hinv.metric_leftInvariant.inner_mulInvariantVectorField, real_inner_comm]
      conv_lhs => rw [hw_sum]
      rw [mulInvariantVectorField_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact mulInvariantVectorField_smul (f i y) (b i) y
    have hterm : ∀ i, CMDiff ∞ (T% (f i • mulInvariantVectorField (b i))) := fun i ↦
      (hf i).smul_section (contMDiff_mulInvariantVectorField_infty (b i))
    rw [hX_congr, one_smul]
    conv_lhs => rw [hY_eq]
    rw [covDerivPhi_sum_right S (mulInvariantVectorField a) Finset.univ
      (fun i ↦ f i • mulInvariantVectorField (b i)) (fun i _ ↦ hterm i) g]
    have hsum_eq :
        ∑ i, S.covDerivPhi (mulInvariantVectorField a) (f i • mulInvariantVectorField (b i)) g =
          ∑ i, f i g •
            (⟪S.φ g (X g), mulInvariantVectorField (b i) g⟫ • S.ξ g -
              S.η g (mulInvariantVectorField (b i) g) • S.φ g (X g)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [S.covDerivPhi_smul_right (mulInvariantVectorField a) (hf i)
        (contMDiff_mulInvariantVectorField_infty (b i)) g,
        covDerivPhi_mulInvariantVectorField hinv a (b i) g,
        hAlg.metricLeviCivita_φ a (b i),
        mulInvariantVectorField_sub, mulInvariantVectorField_smul, mulInvariantVectorField_smul,
        ← hinv.ξ_leftInvariant g, ← hinv.φ_leftInvariant g a, ha,
        ← hinv.metric_leftInvariant.inner_mulInvariantVectorField g (S.φ 1 a) (b i),
        ← hinv.φ_leftInvariant g a, ha,
        ← hinv.metric_leftInvariant.inner_mulInvariantVectorField g (b i) (S.ξ 1),
        ← hinv.ξ_leftInvariant g, S.inner_ξ_right]
    rw [hsum_eq]
    have hYg : Y g = ∑ i, f i g • mulInvariantVectorField (b i) g := by
      conv_lhs => rw [hY_eq]
      rw [Finset.sum_apply]
      rfl
    rw [hYg, inner_sum, map_sum, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, map_smul, smul_eq_mul, smul_sub, mul_smul, mul_smul]

/-- Every Kenmotsu Lie group induces a Kenmotsu Lie algebra structure on its tangent space at the
identity. -/
theorem IsKenmotsuLieGroup.isKenmotsuLieAlgebra
    {S : TauCeti.Manifold.AlmostContactMetricStructure I G} (h : IsKenmotsuLieGroup S) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    IsKenmotsuLieAlgebra (S.φ 1) (S.ξ 1) :=
  (isKenmotsuLieGroup_iff_isKenmotsuLieAlgebra h.leftInvariant).mp h.isBetaKenmotsu

end EquivalenceBridge

/-! ### Isomorphisms of Kenmotsu Lie Groups -/

section Isomorphism

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace H₁ G₁] [Group G₁] [LieGroup I₁ ∞ G₁]
  [RiemannianBundle (fun g : G₁ ↦ TangentSpace I₁ g)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [Group G₂] [LieGroup I₂ ∞ G₂]
  [RiemannianBundle (fun g : G₂ ↦ TangentSpace I₂ g)]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {G₃ : Type*} [TopologicalSpace G₃] [ChartedSpace H₃ G₃] [Group G₃] [LieGroup I₃ ∞ G₃]
  [RiemannianBundle (fun g : G₃ ↦ TangentSpace I₃ g)]

/-- A smooth diffeomorphism `Φ : Diffeomorph I₁ I₂ G₁ G₂ ∞` is an isomorphism of almost contact
metric (in particular, Kenmotsu) Lie groups if it is a group homomorphism, a Riemannian isometry,
and intertwines both `ξ` and `φ`. -/
structure IsKenmotsuLieGroupIso
    (S₁ : TauCeti.Manifold.AlmostContactMetricStructure I₁ G₁)
    (S₂ : TauCeti.Manifold.AlmostContactMetricStructure I₂ G₂)
    (Φ : Diffeomorph I₁ I₂ G₁ G₂ ∞) : Prop where
  /-- `Φ` preserves group multiplication. -/
  map_mul : ∀ g h : G₁, Φ (g * h) = Φ g * Φ h
  /-- `Φ` preserves the Riemannian inner product on all tangent spaces. -/
  isometry : ∀ (g : G₁) (u v : TangentSpace I₁ g),
    ⟪mfderiv I₁ I₂ Φ g u, mfderiv I₁ I₂ Φ g v⟫ = ⟪u, v⟫
  /-- `Φ` pushes forward the characteristic vector field `ξ`. -/
  map_ξ : ∀ g : G₁, mfderiv I₁ I₂ Φ g (S₁.ξ g) = S₂.ξ (Φ g)
  /-- `Φ` intertwines the `(1, 1)`-tensor field `φ`. -/
  map_φ : ∀ (g : G₁) (u : TangentSpace I₁ g),
    mfderiv I₁ I₂ Φ g (S₁.φ g u) = S₂.φ (Φ g) (mfderiv I₁ I₂ Φ g u)

/-- Unpacked characterization of `IsKenmotsuLieGroupIso`. -/
@[simp, grind =]
theorem isKenmotsuLieGroupIso_iff
    (S₁ : TauCeti.Manifold.AlmostContactMetricStructure I₁ G₁)
    (S₂ : TauCeti.Manifold.AlmostContactMetricStructure I₂ G₂)
    (Φ : Diffeomorph I₁ I₂ G₁ G₂ ∞) :
    IsKenmotsuLieGroupIso S₁ S₂ Φ ↔
      (∀ g h : G₁, Φ (g * h) = Φ g * Φ h) ∧
        (∀ (g : G₁) (u v : TangentSpace I₁ g),
          ⟪mfderiv I₁ I₂ Φ g u, mfderiv I₁ I₂ Φ g v⟫ = ⟪u, v⟫) ∧
        (∀ g : G₁, mfderiv I₁ I₂ Φ g (S₁.ξ g) = S₂.ξ (Φ g)) ∧
        (∀ (g : G₁) (u : TangentSpace I₁ g),
          mfderiv I₁ I₂ Φ g (S₁.φ g u) = S₂.φ (Φ g) (mfderiv I₁ I₂ Φ g u)) :=
  ⟨fun h ↦ ⟨h.map_mul, h.isometry, h.map_ξ, h.map_φ⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- A Kenmotsu Lie group isomorphism maps the identity element to the identity element. -/
theorem IsKenmotsuLieGroupIso.map_one
    {S₁ : TauCeti.Manifold.AlmostContactMetricStructure I₁ G₁}
    {S₂ : TauCeti.Manifold.AlmostContactMetricStructure I₂ G₂}
    {Φ : Diffeomorph I₁ I₂ G₁ G₂ ∞}
    (h : IsKenmotsuLieGroupIso S₁ S₂ Φ) : Φ 1 = 1 :=
  mul_left_cancel (a := Φ 1) (by rw [← h.map_mul 1 1, mul_one, mul_one])

/-- A Kenmotsu Lie group isomorphism pulls back the `1`-form `η`. -/
theorem IsKenmotsuLieGroupIso.map_η
    {S₁ : TauCeti.Manifold.AlmostContactMetricStructure I₁ G₁}
    {S₂ : TauCeti.Manifold.AlmostContactMetricStructure I₂ G₂}
    {Φ : Diffeomorph I₁ I₂ G₁ G₂ ∞}
    (h : IsKenmotsuLieGroupIso S₁ S₂ Φ) (g : G₁) (u : TangentSpace I₁ g) :
    S₂.η (Φ g) (mfderiv I₁ I₂ Φ g u) = S₁.η g u := by
  rw [← S₂.inner_ξ_right, ← S₁.inner_ξ_right, ← h.map_ξ g, h.isometry]

/-- The identity diffeomorphism is a Kenmotsu Lie group isomorphism. -/
theorem IsKenmotsuLieGroupIso.refl
    (S₁ : TauCeti.Manifold.AlmostContactMetricStructure I₁ G₁) :
    IsKenmotsuLieGroupIso S₁ S₁ (Diffeomorph.refl I₁ G₁ ∞) where
  map_mul _ _ := rfl
  isometry g u v := by simp only [Diffeomorph.coe_refl, mfderiv_id]; rfl
  map_ξ g := by simp only [Diffeomorph.coe_refl, id_eq, mfderiv_id]; rfl
  map_φ g u := by simp only [Diffeomorph.coe_refl, id_eq, mfderiv_id]; rfl

/-- The composition of two Kenmotsu Lie group isomorphisms is a Kenmotsu Lie group isomorphism. -/
theorem IsKenmotsuLieGroupIso.trans
    {S₁ : TauCeti.Manifold.AlmostContactMetricStructure I₁ G₁}
    {S₂ : TauCeti.Manifold.AlmostContactMetricStructure I₂ G₂}
    {S₃ : TauCeti.Manifold.AlmostContactMetricStructure I₃ G₃}
    {Φ : Diffeomorph I₁ I₂ G₁ G₂ ∞} {Ψ : Diffeomorph I₂ I₃ G₂ G₃ ∞}
    (h₁ : IsKenmotsuLieGroupIso S₁ S₂ Φ) (h₂ : IsKenmotsuLieGroupIso S₂ S₃ Ψ) :
    IsKenmotsuLieGroupIso S₁ S₃ (Φ.trans Ψ) := by
  have hmf (g : G₁) (u : TangentSpace I₁ g) :
      mfderiv I₁ I₃ (Φ.trans Ψ) g u = mfderiv I₂ I₃ Ψ (Φ g) (mfderiv I₁ I₂ Φ g u) := by
    rw [Diffeomorph.coe_trans, mfderiv_comp g (Ψ.mdifferentiable (by simp) (Φ g))
      (Φ.mdifferentiable (by simp) g)]
    rfl
  refine ⟨fun g h ↦ ?_, fun g u v ↦ ?_, fun g ↦ ?_, fun g u ↦ ?_⟩
  · simp only [Diffeomorph.coe_trans, Function.comp_apply, h₁.map_mul, h₂.map_mul]
  · rw [hmf g u, hmf g v]
    change ⟪mfderiv I₂ I₃ Ψ (Φ g) (mfderiv I₁ I₂ Φ g u),
      mfderiv I₂ I₃ Ψ (Φ g) (mfderiv I₁ I₂ Φ g v)⟫ = ⟪u, v⟫
    rw [h₂.isometry, h₁.isometry]
  · rw [hmf g, h₁.map_ξ, h₂.map_ξ]; rfl
  · rw [hmf g, h₁.map_φ, h₂.map_φ, hmf g]; rfl

/-- The inverse of a Kenmotsu Lie group isomorphism is a Kenmotsu Lie group isomorphism. -/
theorem IsKenmotsuLieGroupIso.symm
    {S₁ : TauCeti.Manifold.AlmostContactMetricStructure I₁ G₁}
    {S₂ : TauCeti.Manifold.AlmostContactMetricStructure I₂ G₂}
    {Φ : Diffeomorph I₁ I₂ G₁ G₂ ∞}
    (h : IsKenmotsuLieGroupIso S₁ S₂ Φ) :
    IsKenmotsuLieGroupIso S₂ S₁ Φ.symm := by
  have hright (x : G₂) (v : TangentSpace I₂ x) :
      mfderiv I₁ I₂ Φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x v) = v := by
    have hcomp : (Φ : G₁ → G₂) ∘ (Φ.symm : G₂ → G₁) = id := funext Φ.apply_symm_apply
    have hderiv := mfderiv_comp (I := I₂) (I' := I₁) (I'' := I₂) x
      (Φ.mdifferentiable (by simp) (Φ.symm x)) (Φ.symm.mdifferentiable (by simp) x)
    rw [hcomp, mfderiv_id] at hderiv
    exact congrArg (fun L ↦ L v) hderiv.symm
  have hleft (x : G₂) (w : TangentSpace I₁ (Φ.symm x)) :
      mfderiv I₂ I₁ Φ.symm x (mfderiv I₁ I₂ Φ (Φ.symm x) w) = w := by
    have hcomp : (Φ.symm : G₂ → G₁) ∘ (Φ : G₁ → G₂) = id := funext Φ.symm_apply_apply
    have hderiv := mfderiv_comp_apply_of_eq (I := I₁) (I' := I₂) (I'' := I₁) (Φ.symm x)
      (Φ.symm.mdifferentiable (by simp) x) (Φ.mdifferentiable (by simp) (Φ.symm x))
      (Φ.apply_symm_apply x) w
    rw [hcomp, mfderiv_id] at hderiv
    exact hderiv.symm
  refine ⟨fun x y ↦ ?_, fun x u v ↦ ?_, fun x ↦ ?_, fun x u ↦ ?_⟩
  · apply EquivLike.injective Φ
    rw [Φ.apply_symm_apply, h.map_mul, Φ.apply_symm_apply, Φ.apply_symm_apply]
  · rw [← h.isometry (Φ.symm x), hright x u, hright x v]
    exact inner_tangentSpace_congr I₂ (Φ.apply_symm_apply x) u v
  · have hξ : S₂.ξ x = mfderiv I₁ I₂ Φ (Φ.symm x) (S₁.ξ (Φ.symm x)) := by
      rw [h.map_ξ (Φ.symm x), Φ.apply_symm_apply]
    rw [hξ]
    exact hleft x (S₁.ξ (Φ.symm x))
  · have hφ : S₂.φ x u =
        mfderiv I₁ I₂ Φ (Φ.symm x) (S₁.φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x u)) := by
      have h1 : S₂.φ x u = S₂.φ (Φ (Φ.symm x)) u := by rw [Φ.apply_symm_apply]
      have h2 : S₂.φ (Φ (Φ.symm x)) u =
          S₂.φ (Φ (Φ.symm x)) (mfderiv I₁ I₂ Φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x u)) :=
        congrArg (S₂.φ (Φ (Φ.symm x))) (hright x u).symm
      exact h1.trans (h2.trans (h.map_φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x u)).symm)
    rw [hφ]
    exact hleft x (S₁.φ (Φ.symm x) (mfderiv I₂ I₁ Φ.symm x u))

/-- Equivariance criterion: a smooth Lie group diffeomorphism between Lie groups equipped with
left-invariant almost contact metric structures is a Kenmotsu Lie group isomorphism as soon as its
differential at the identity preserves the metric, `ξ`, and `φ`. -/
theorem isKenmotsuLieGroupIso_of_one
    {S₁ : TauCeti.Manifold.AlmostContactMetricStructure I₁ G₁}
    {S₂ : TauCeti.Manifold.AlmostContactMetricStructure I₂ G₂}
    (hS₁ : IsLeftInvariantAlmostContactMetric S₁)
    (hS₂ : IsLeftInvariantAlmostContactMetric S₂)
    (Φ : Diffeomorph I₁ I₂ G₁ G₂ ∞)
    (hmul : ∀ g h : G₁, Φ (g * h) = Φ g * Φ h)
    (hisom₁ : ∀ u v : TangentSpace I₁ (1 : G₁),
      ⟪mfderiv I₁ I₂ Φ 1 u, mfderiv I₁ I₂ Φ 1 v⟫ = ⟪u, v⟫)
    (hξ₁ : mfderiv I₁ I₂ Φ 1 (S₁.ξ 1) = S₂.ξ 1)
    (hφ₁ : ∀ u : TangentSpace I₁ (1 : G₁),
      mfderiv I₁ I₂ Φ 1 (S₁.φ 1 u) = S₂.φ 1 (mfderiv I₁ I₂ Φ 1 u)) :
    IsKenmotsuLieGroupIso S₁ S₂ Φ := by
  have h1 : Φ 1 = 1 := mul_left_cancel (a := Φ 1) (by rw [← hmul 1 1, mul_one, mul_one])
  let dΦ₁ : TangentSpace I₁ (1 : G₁) → TangentSpace I₂ (1 : G₂) :=
    fun v ↦ mfderiv I₁ I₂ Φ 1 v
  have hmf_inv (g : G₁) (v : TangentSpace I₁ (1 : G₁)) :
      mfderiv I₁ I₂ Φ g (mulInvariantVectorField v g) =
        mulInvariantVectorField (dΦ₁ v) (Φ g) := by
    have hcomp : (Φ : G₁ → G₂) ∘ (g * ·) = (Φ g * ·) ∘ (Φ : G₁ → G₂) :=
      funext fun y ↦ hmul g y
    have hL := mfderiv_comp_apply_of_eq (I := I₁) (I' := I₁) (I'' := I₂) (1 : G₁)
      (Φ.mdifferentiable (by simp) g) (mdifferentiableAt_mul_left (a := g)) (mul_one g) v
    have hR := mfderiv_comp_apply_of_eq (I := I₁) (I' := I₂) (I'' := I₂) (1 : G₁)
      (mdifferentiableAt_mul_left (a := Φ g)) (Φ.mdifferentiable (by simp) 1) h1 v
    have hLR : mfderiv I₁ I₂ ((Φ : G₁ → G₂) ∘ (g * ·)) 1 v =
        mfderiv I₁ I₂ ((Φ g * ·) ∘ (Φ : G₁ → G₂)) 1 v := by rw [hcomp]
    exact hL.symm.trans (hLR.trans hR)
  refine ⟨hmul, fun g u v ↦ ?_, fun g ↦ ?_, fun g u ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
    obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    rw [hmf_inv g a, hmf_inv g b,
      hS₂.metric_leftInvariant.inner_mulInvariantVectorField (Φ g) (dΦ₁ a) (dΦ₁ b),
      hS₁.metric_leftInvariant.inner_mulInvariantVectorField g a b]
    exact (inner_tangentSpace_congr I₂ h1.symm (dΦ₁ a) (dΦ₁ b)).trans (hisom₁ a b)
  · rw [hS₁.ξ_leftInvariant g, hmf_inv g (S₁.ξ 1)]
    have hξ' : dΦ₁ (S₁.ξ 1) = S₂.ξ 1 := hξ₁
    rw [hξ', ← hS₂.ξ_leftInvariant (Φ g)]
  · obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
    have hφ' : dΦ₁ (S₁.φ 1 a) = S₂.φ 1 (dΦ₁ a) := hφ₁ a
    rw [hS₁.φ_leftInvariant g a, hmf_inv g (S₁.φ 1 a), hφ',
      ← hS₂.φ_leftInvariant (Φ g) (dΦ₁ a), ← hmf_inv g a]

end Isomorphism

end Papers.arxiv_2407_16506
