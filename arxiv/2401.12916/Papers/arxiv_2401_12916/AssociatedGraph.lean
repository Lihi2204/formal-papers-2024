module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, Elisabete Barreiro,
   Antonio J. Calderón, José M. Sánchez, "Decompositions of linear operators on pre-euclidean
   spaces by means of graphs", arXiv:2401.12916 (v1), https://arxiv.org/abs/2401.12916, DOI:
   https://doi.org/10.3390/MATH11030725. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeaklySymmetric
public import PaperLib.LinearAlgebra.BilinearForm.DirectSum

import Mathlib.LinearAlgebra.StdBasis

/-!
# Associated Digraph of a Linear Operator on a Pre-Euclidean Space

This module formalizes the foundational definitions, constructions, and concrete examples for
pre-euclidean spaces, inherited bases, associated directed graphs, weakly connected component
subspaces, and component operators from `arXiv:2401.12916v1`:

1. **Pre-euclidean spaces, morphisms, orthogonality, and orthogonal direct sums**:
   `PreEuclideanMorphism`, `PreEuclideanIso`, `PreEuclideanAut`, elementwise orthogonality
   `AreOrtho` (with `areOrtho_def` and `@[simp, grind =] areOrtho_iff`), subspace orthogonality
   `AreOrthoSubspaces` (with `areOrthoSubspaces_def`, `@[simp, grind =] areOrthoSubspaces_iff`,
   `areOrthoSubspaces_iff_forall`, and `areOrthoSubspaces_span_iff`), internal orthogonal direct
   sums `IsOrthogonalDirectSum` (with `isOrthogonalDirectSum_def`,
   `@[simp, grind =] isOrthogonalDirectSum_iff`, and `isOrthogonalDirectSum_cond_iff`), and the
   real scalar bilinear form family `realScalarBilin`.
2. **Associated directed graphs**:
   the associated digraph `associatedDigraph B f b` on the basis index type `I` (at arbitrary
   dimension, without finiteness assumptions) and its literal vertex-subset realization
   `associatedDigraphSet B f b` on `Set.range b`, related by the canonical digraph isomorphism
   `associatedDigraphIsoSet`, together with set-inequality and nonzero-coefficient
   characterizations `associatedDigraph_adj_iff_set_ne_zero` and
   `associatedDigraph_adj_iff_exists_ne_zero`.
3. **Inherited bases and complementary partitions**:
   `HasInheritedBasis U b`, `inheritedBasis`, `@[simp] inheritedBasis_apply`, closure on spans,
   `⊥`, and `⊤` (`hasInheritedBasis_span`, `hasInheritedBasis_bot`, `hasInheritedBasis_top`),
   universe-polymorphic and set-theoretic basis characterizations
   (`hasInheritedBasis_iff_exists_basis_subset`, `hasInheritedBasis_iff_exists_basis_set`), and
   basis-index partitioning of complementary submodules (`partition_of_isCompl_hasInheritedBasis`).
4. **Weakly connected component subspaces and component operators**:
   `componentSubspace B f b W`, `componentSubspace_hasInheritedBasis`, `componentBasis`,
   `componentSubspace_ne_bot`, `pairwise_ortho_componentSubspace`,
   `isInternal_componentSubspace`, `isOrthogonalDirectSum_componentSubspace`,
   `componentSubspace_fInvariant`, `componentOperator`, `associatedDigraph_componentOperator_iso`,
   and connectivity of each restricted component digraph.
5. **Five-dimensional real examples**:
   complete arc characterizations, connectivity proofs, arc counts, and non-orthogonality
   within a connected component (`not_pairwise_ortho_within_component_exampleOne`) for the two
   5-dimensional pre-euclidean operator examples.

## Main declarations

- `PreEuclideanMorphism`, `PreEuclideanIso`, `PreEuclideanAut`, `AreOrtho`, `areOrtho_def`,
  `areOrtho_iff`, `AreOrthoSubspaces`, `areOrthoSubspaces_def`, `areOrthoSubspaces_iff`,
  `areOrthoSubspaces_iff_forall`, `areOrthoSubspaces_span_iff`, `IsOrthogonalDirectSum`,
  `isOrthogonalDirectSum_def`, `isOrthogonalDirectSum_iff`, `isOrthogonalDirectSum_cond_iff`,
  `realScalarBilin`, `realScalarBilin_def`, `realScalarBilin_apply`
- `associatedDigraph`, `associatedDigraph_def`, `associatedDigraph_adj`,
  `associatedDigraph_adj_iff_set_ne_zero`, `associatedDigraph_adj_iff_exists_ne_zero`,
  `associatedDigraphSet`, `associatedDigraphSet_def`, `associatedDigraphSet_adj`,
  `associatedDigraphIsoSet`
- `HasInheritedBasis`, `hasInheritedBasis_def`, `hasInheritedBasis_iff`, `inheritedBasis`,
  `inheritedBasis_apply`, `hasInheritedBasis_span`, `hasInheritedBasis_bot`,
  `hasInheritedBasis_top`, `hasInheritedBasis_iff_exists_basis_subset`,
  `hasInheritedBasis_iff_exists_basis_set`, `partition_of_isCompl_hasInheritedBasis`
- `componentSubspace`, `componentSubspace_def`, `componentSubspace_hasInheritedBasis`,
  `componentBasis`, `componentBasis_apply`, `componentSubspace_ne_bot`,
  `pairwise_ortho_componentSubspace`, `isInternal_componentSubspace`,
  `isOrthogonalDirectSum_componentSubspace`, `componentSubspace_fInvariant`,
  `componentOperator`, `componentOperator_apply`, `associatedDigraph_componentOperator_iso`
- `exampleOneBilin`, `exampleOneOp`, `exampleOneBasis`, `exampleOne_associatedDigraph_adj`,
  `exampleOne_associatedDigraph_preconnected`, `exampleOne_associatedDigraph_connected`,
  `not_pairwise_ortho_within_component_exampleOne`
- `exampleTwoBilin`, `exampleTwoOp`, `exampleTwoBasis`, `exampleTwo_associatedDigraph_adj`,
  `exampleTwo_associatedDigraph_arcCount`, `exampleTwo_associatedDigraph_connected`

## Source correspondence

- `main.tex` (`arXiv:2401.12916v1`):
  - Section 2: `PreEuclideanMorphism`, `PreEuclideanIso`, `PreEuclideanAut`,
    `AreOrtho`, `AreOrthoSubspaces`, `IsOrthogonalDirectSum`, `realScalarBilin`.
  - Section 3:
    - `\label{def_graph_associated}`: `associatedDigraph`, `associatedDigraphSet`,
      `associatedDigraphIsoSet`.
    - `\label{example1}` and TikZ `\label{GRAPH1}`: `exampleOneBilin`, `exampleOneOp`,
      `exampleOneBasis`, `exampleOne_associatedDigraph_adj`,
      `exampleOne_associatedDigraph_preconnected`, `exampleOne_associatedDigraph_connected`,
      `not_pairwise_ortho_within_component_exampleOne`.
    - `\label{new_exam}` and TikZ diagram: `exampleTwoBilin`, `exampleTwoOp`, `exampleTwoBasis`,
      `exampleTwo_associatedDigraph_adj`, `exampleTwo_associatedDigraph_arcCount`,
      `exampleTwo_associatedDigraph_connected`.
    - Equations `\eqref{graphdec}`–`\eqref{linsub}` and inherited bases: `HasInheritedBasis`,
      `inheritedBasis`, `partition_of_isCompl_hasInheritedBasis`, `componentSubspace`,
      `componentBasis`, `pairwise_ortho_componentSubspace`, `isInternal_componentSubspace`,
      `isOrthogonalDirectSum_componentSubspace`, `componentSubspace_fInvariant`,
      `componentOperator`, `associatedDigraph_componentOperator_iso`.
-/

@[expose] public section

namespace Papers.arxiv_2401_12916

open LinearMap (BilinForm)
open Module Submodule

/-! ### 1. Pre-Euclidean Spaces, Orthogonality, and Orthogonal Direct Sums -/

section PreEuclideanSpaces

variable {F V W : Type*} [Field F] [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]

/-- A morphism of pre-euclidean spaces `(V, B₁)` and `(W, B₂)` is an `F`-linear map preserving the
bilinear form. -/
abbrev PreEuclideanMorphism (B₁ : BilinForm F V) (B₂ : BilinForm F W) :=
  B₁ →bᵢ B₂

/-- An isomorphism of pre-euclidean spaces `(V, B₁)` and `(W, B₂)` is a bijective morphism of
pre-euclidean spaces. -/
abbrev PreEuclideanIso (B₁ : BilinForm F V) (B₂ : BilinForm F W) :=
  B₁.IsometryEquiv B₂

/-- An automorphism of a pre-euclidean space `(V, B)` is an isomorphism from `(V, B)` to itself.
-/
abbrev PreEuclideanAut (B : BilinForm F V) :=
  B.IsometryEquiv B

/-- Two elements `x, y : V` of a pre-euclidean space `(V, B)` are orthogonal if `B x y = 0`. -/
def AreOrtho (B : BilinForm F V) (x y : V) : Prop :=
  B x y = 0

/-- Definitional unfolding of `AreOrtho`. -/
lemma areOrtho_def (B : BilinForm F V) (x y : V) :
    AreOrtho B x y = (B x y = 0) :=
  rfl

/-- Elementwise characterization of `AreOrtho`. -/
@[simp, grind =]
theorem areOrtho_iff (B : BilinForm F V) (x y : V) :
    AreOrtho B x y ↔ B x y = 0 :=
  Iff.rfl

/-- Two linear subspaces `U` and `W` of `(V, B)` are orthogonal if `B u w = 0` for all `u ∈ U`
and `w ∈ W`. -/
def AreOrthoSubspaces (B : BilinForm F V) (U W : Submodule F V) : Prop :=
  B.IsOrthoSubmodules U W

/-- Definitional unfolding of `AreOrthoSubspaces`. -/
lemma areOrthoSubspaces_def (B : BilinForm F V) (U W : Submodule F V) :
    AreOrthoSubspaces B U W = B.IsOrthoSubmodules U W :=
  rfl

/-- Characterization of `AreOrthoSubspaces` via `LinearMap.BilinForm.IsOrthoSubmodules`. -/
@[simp, grind =]
theorem areOrthoSubspaces_iff (B : BilinForm F V) (U W : Submodule F V) :
    AreOrthoSubspaces B U W ↔ B.IsOrthoSubmodules U W :=
  Iff.rfl

/-- Elementwise characterization of `AreOrthoSubspaces`. -/
theorem areOrthoSubspaces_iff_forall (B : BilinForm F V) (U W : Submodule F V) :
    AreOrthoSubspaces B U W ↔ ∀ u ∈ U, ∀ w ∈ W, B u w = 0 :=
  B.isOrthoSubmodules_iff U W

/-- Two spanned subspaces `Submodule.span F s` and `Submodule.span F t` are orthogonal if and only
if `B u w = 0` for all `u ∈ s` and `w ∈ t`. -/
theorem areOrthoSubspaces_span_iff (B : BilinForm F V) (s t : Set V) :
    AreOrthoSubspaces B (Submodule.span F s) (Submodule.span F t) ↔
      ∀ u ∈ s, ∀ w ∈ t, B u w = 0 :=
  B.isOrthoSubmodules_span_iff s t

/-- A pre-euclidean space `(V, B)` is an orthogonal direct sum of linear subspaces
`U : I → Submodule F V` if `V` is the internal direct sum of `U` and distinct summands `U i` and
`U j` are orthogonal whenever `i ≠ j`. -/
def IsOrthogonalDirectSum (B : BilinForm F V) {I : Type*} [DecidableEq I]
    (U : I → Submodule F V) : Prop :=
  B.IsOrthogonalDirectSum U

/-- Definitional unfolding of `IsOrthogonalDirectSum`. -/
lemma isOrthogonalDirectSum_def (B : BilinForm F V) {I : Type*} [DecidableEq I]
    (U : I → Submodule F V) :
    IsOrthogonalDirectSum B U = B.IsOrthogonalDirectSum U :=
  rfl

/-- Characterization of `IsOrthogonalDirectSum` via `LinearMap.BilinForm.IsOrthogonalDirectSum`.
-/
@[simp, grind =]
theorem isOrthogonalDirectSum_iff (B : BilinForm F V) {I : Type*} [DecidableEq I]
    (U : I → Submodule F V) :
    IsOrthogonalDirectSum B U ↔ B.IsOrthogonalDirectSum U :=
  Iff.rfl

/-- Two-term orthogonal direct-sum characterization: `V` decomposes as `U₁ ⊥ U₂` if and only if
`U₁` and `U₂` are complementary and mutually orthogonal in both orders. -/
theorem isOrthogonalDirectSum_cond_iff (B : BilinForm F V) (U₁ U₂ : Submodule F V) :
    IsOrthogonalDirectSum B (fun q : Bool ↦ cond q U₁ U₂) ↔
      IsCompl U₁ U₂ ∧ AreOrthoSubspaces B U₁ U₂ ∧ AreOrthoSubspaces B U₂ U₁ :=
  B.isOrthogonalDirectSum_cond_iff U₁ U₂

end PreEuclideanSpaces

/-- Real scalar bilinear form `(x, y) ↦ lam * x * y` on `ℝ` for a fixed scalar `lam : ℝ`. -/
def realScalarBilin (lam : ℝ) : BilinForm ℝ ℝ :=
  LinearMap.mk₂ ℝ (fun x y : ℝ ↦ lam * x * y)
    (fun x y z ↦ by ring)
    (fun c x y ↦ by simp only [smul_eq_mul]; ring)
    (fun x y z ↦ by ring)
    (fun c x y ↦ by simp only [smul_eq_mul]; ring)

/-- Definitional unfolding of `realScalarBilin`. -/
lemma realScalarBilin_def (lam : ℝ) :
    realScalarBilin lam =
      LinearMap.mk₂ ℝ (fun x y : ℝ ↦ lam * x * y)
        (fun x y z ↦ by ring)
        (fun c x y ↦ by simp only [smul_eq_mul]; ring)
        (fun x y z ↦ by ring)
        (fun c x y ↦ by simp only [smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation of `realScalarBilin`. -/
@[simp, grind =]
theorem realScalarBilin_apply (lam x y : ℝ) :
    realScalarBilin lam x y = lam * x * y :=
  rfl

/-! ### 2. Associated Directed Graph of a Linear Operator -/

section AssociatedDigraph

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Directed graph `associatedDigraph B f b` associated to a linear operator `f : V →ₗ[F] V` on a
pre-euclidean space `(V, B)` relative to a basis `b : Module.Basis I F V`: an arc `(i, j)` exists
whenever `B (b i) (b j) ≠ 0`, `B (b j) (b i) ≠ 0`, or the `j`-th coordinate of `f (b i)` in `b`
is nonzero. -/
def associatedDigraph (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) : Digraph I where
  Adj i j := B (b i) (b j) ≠ 0 ∨ B (b j) (b i) ≠ 0 ∨ b.repr (f (b i)) j ≠ 0

/-- Definitional unfolding of `associatedDigraph`. -/
lemma associatedDigraph_def (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    associatedDigraph B f b =
      ⟨fun i j ↦ B (b i) (b j) ≠ 0 ∨ B (b j) (b i) ≠ 0 ∨ b.repr (f (b i)) j ≠ 0⟩ :=
  rfl

/-- Adjacency characterization for `associatedDigraph`. -/
@[simp, grind =]
theorem associatedDigraph_adj (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (i j : I) :
    (associatedDigraph B f b).Adj i j ↔
      B (b i) (b j) ≠ 0 ∨ B (b j) (b i) ≠ 0 ∨ b.repr (f (b i)) j ≠ 0 :=
  Iff.rfl

private lemma pair_set_ne_singleton_zero_iff {R : Type*} [Zero R] (a c : R) :
    ({a, c} : Set R) ≠ {0} ↔ a ≠ 0 ∨ c ≠ 0 := by
  refine ⟨fun hne ↦ ?_, fun hor heq ↦ ?_⟩
  · by_cases ha : a = 0
    · by_cases hc : c = 0
      · exact False.elim (hne (by subst ha hc; simp))
      · exact .inr hc
    · exact .inl ha
  · have ha : a ∈ ({0} : Set R) := heq ▸ Set.mem_insert a {c}
    have hc : c ∈ ({0} : Set R) := heq ▸ Set.mem_insert_of_mem a (Set.mem_singleton c)
    rw [Set.mem_singleton_iff] at ha hc
    rcases hor with h | h
    · exact h ha
    · exact h hc

/-- Adjacency in `associatedDigraph B f b` expressed via `{B (b i) (b j), B (b j) (b i)} ≠ {0}`.
-/
theorem associatedDigraph_adj_iff_set_ne_zero (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (i j : I) :
    (associatedDigraph B f b).Adj i j ↔
      ({B (b i) (b j), B (b j) (b i)} : Set F) ≠ {0} ∨ b.repr (f (b i)) j ≠ 0 := by
  rw [associatedDigraph_adj, pair_set_ne_singleton_zero_iff, or_assoc]

/-- Adjacency in `associatedDigraph B f b` expressed with an explicit nonzero scalar witness
`lam ≠ 0` for the `j`-th coordinate of `f (b i)`. -/
theorem associatedDigraph_adj_iff_exists_ne_zero (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (i j : I) :
    (associatedDigraph B f b).Adj i j ↔
      B (b i) (b j) ≠ 0 ∨ B (b j) (b i) ≠ 0 ∨
        ∃ lam : F, lam ≠ 0 ∧ b.repr (f (b i)) j = lam := by
  rw [associatedDigraph_adj]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact ⟨fun h ↦ ⟨b.repr (f (b i)) j, h, rfl⟩, fun ⟨lam, hlam, heq⟩ ↦ heq ▸ hlam⟩

/-- Literal vertex-subset realization `associatedDigraphSet B f b` of the associated directed graph
on `Set.range b ⊆ V`. -/
def associatedDigraphSet (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) : Digraph (Set.range b) where
  Adj u v :=
    B u.1 v.1 ≠ 0 ∨ B v.1 u.1 ≠ 0 ∨
      b.repr (f u.1) ((Equiv.ofInjective b b.injective).symm v) ≠ 0

/-- Definitional unfolding of `associatedDigraphSet`. -/
lemma associatedDigraphSet_def (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    associatedDigraphSet B f b =
      ⟨fun u v ↦ B u.1 v.1 ≠ 0 ∨ B v.1 u.1 ≠ 0 ∨
        b.repr (f u.1) ((Equiv.ofInjective b b.injective).symm v) ≠ 0⟩ :=
  rfl

/-- Adjacency characterization for `associatedDigraphSet`. -/
@[simp, grind =]
theorem associatedDigraphSet_adj (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (u v : Set.range b) :
    (associatedDigraphSet B f b).Adj u v ↔
      B u.1 v.1 ≠ 0 ∨ B v.1 u.1 ≠ 0 ∨
        b.repr (f u.1) ((Equiv.ofInjective b b.injective).symm v) ≠ 0 :=
  Iff.rfl

/-- Canonical digraph isomorphism between `associatedDigraph B f b` on `I` and
`associatedDigraphSet B f b` on `Set.range b`. -/
noncomputable def associatedDigraphIsoSet (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    (associatedDigraph B f b).Iso (associatedDigraphSet B f b) where
  toEquiv := Equiv.ofInjective b b.injective
  map_rel_iff' := by
    intro i j
    simp only [associatedDigraphSet_adj, Equiv.ofInjective_apply,
      Equiv.ofInjective_symm_apply, associatedDigraph_adj]

/-- Forward evaluation of `associatedDigraphIsoSet`. -/
@[simp]
theorem associatedDigraphIsoSet_apply (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (i : I) :
    associatedDigraphIsoSet B f b i = ⟨b i, ⟨i, rfl⟩⟩ :=
  rfl

/-- Inverse evaluation of `associatedDigraphIsoSet`. -/
@[simp]
theorem associatedDigraphIsoSet_symm_apply (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (u : Set.range b) :
    (associatedDigraphIsoSet B f b).symm u = (Equiv.ofInjective b b.injective).symm u :=
  rfl

end AssociatedDigraph

/-! ### 3. Inherited Bases and Complementary Submodule Partitions -/

section InheritedBasis

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A linear subspace `U` of `V` admits a basis inherited from `b : Module.Basis I F V` if `U` is
the linear span of `b '' S` for some subset `S : Set I`. -/
def HasInheritedBasis (U : Submodule F V) {I : Type*} (b : Module.Basis I F V) : Prop :=
  ∃ S : Set I, U = Submodule.span F (b '' S)

/-- Definitional unfolding of `HasInheritedBasis`. -/
lemma hasInheritedBasis_def (U : Submodule F V) {I : Type*} (b : Module.Basis I F V) :
    HasInheritedBasis U b = ∃ S : Set I, U = Submodule.span F (b '' S) :=
  rfl

/-- Characterization of `HasInheritedBasis`. -/
@[simp, grind =]
theorem hasInheritedBasis_iff (U : Submodule F V) {I : Type*} (b : Module.Basis I F V) :
    HasInheritedBasis U b ↔ ∃ S : Set I, U = Submodule.span F (b '' S) :=
  Iff.rfl

/-- Explicit `Module.Basis S F U` inherited from `b : Module.Basis I F V` whenever
`U = Submodule.span F (b '' S)`. -/
noncomputable def inheritedBasis {U : Submodule F V} {I : Type*} (b : Module.Basis I F V)
    {S : Set I} (hU : U = Submodule.span F (b '' S)) :
    Module.Basis S F U :=
  Module.Basis.mk
    (v := fun i : S ↦ ⟨b i.1, hU ▸ Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩)
    (by
      exact (LinearMap.linearIndependent_iff U.subtype (Submodule.ker_subtype U)).mp
        (b.linearIndependent.comp Subtype.val Subtype.val_injective))
    (by
      rw [top_le_iff]
      apply Submodule.map_injective_of_injective U.subtype_injective
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
      have himg :
          U.subtype '' Set.range
            (fun i : S ↦ (⟨b i.1, hU ▸ Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : U)) =
          b '' S := by
        ext v
        simp only [Set.mem_image, Set.mem_range, Subtype.exists]
        exact ⟨fun ⟨x, hx, ⟨i, hi, heq⟩, hv⟩ ↦ ⟨i, hi, (congrArg Subtype.val heq).trans hv⟩,
          fun ⟨i, hi, hv⟩ ↦
            ⟨b i, hU ▸ Submodule.subset_span ⟨i, hi, rfl⟩, ⟨i, hi, rfl⟩, hv⟩⟩
      rw [himg]
      exact hU.symm)

/-- Ambient coercion of an element of `inheritedBasis b hU`. -/
@[simp]
theorem inheritedBasis_apply {U : Submodule F V} {I : Type*} (b : Module.Basis I F V)
    {S : Set I} (hU : U = Submodule.span F (b '' S)) (i : S) :
    (inheritedBasis b hU i : V) = b i.1 := by
  rw [inheritedBasis, Module.Basis.coe_mk]

/-- Every span of a subfamily `b '' S` admits a basis inherited from `b`. -/
theorem hasInheritedBasis_span {I : Type*} (b : Module.Basis I F V) (S : Set I) :
    HasInheritedBasis (Submodule.span F (b '' S)) b :=
  ⟨S, rfl⟩

/-- The trivial subspace `⊥` admits a basis inherited from `b` (indexed by `∅`). -/
theorem hasInheritedBasis_bot {I : Type*} (b : Module.Basis I F V) :
    HasInheritedBasis (⊥ : Submodule F V) b :=
  ⟨∅, by simp⟩

/-- The whole space `⊤` admits a basis inherited from `b` (indexed by `Set.univ`). -/
theorem hasInheritedBasis_top {I : Type*} (b : Module.Basis I F V) :
    HasInheritedBasis (⊤ : Submodule F V) b :=
  ⟨Set.univ, by simp⟩

/-- Set-subset characterization of `HasInheritedBasis U b`: `U` admits an inherited basis from `b`
if and only if there is a subset `B' ⊆ Set.range b` forming a basis of `U`. -/
theorem hasInheritedBasis_iff_exists_basis_set {U : Submodule F V} {I : Type*}
    (b : Module.Basis I F V) :
    HasInheritedBasis U b ↔
      ∃ B' : Set V, B' ⊆ Set.range b ∧
        ∃ b' : Module.Basis B' F U, ∀ x : B', (b' x : V) = x.1 := by
  constructor
  · rintro ⟨S, hU⟩
    refine ⟨b '' S, Set.image_subset_range b S, ?_⟩
    let e : S ≃ (b '' S) :=
      { toFun := fun i ↦ ⟨b i.1, i.1, i.2, rfl⟩
        invFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
        left_inv := fun i ↦
          Subtype.ext (b.injective (Exists.choose_spec (⟨i.1, i.2, rfl⟩ : b i.1 ∈ b '' S)).2)
        right_inv := fun x ↦ Subtype.ext x.2.choose_spec.2 }
    refine ⟨(inheritedBasis b hU).reindex e, fun x ↦ ?_⟩
    rw [Module.Basis.reindex_apply, inheritedBasis_apply]
    exact x.2.choose_spec.2
  · rintro ⟨B', hsub, b', hb'⟩
    refine ⟨b ⁻¹' B', ?_⟩
    have himg : b '' (b ⁻¹' B') = B' := Set.image_preimage_eq_of_subset hsub
    rw [himg]
    have htop : Submodule.span F (Set.range b') = (⊤ : Submodule F U) := b'.span_eq
    have hmap := congrArg (Submodule.map U.subtype) htop
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
    rw [← hmap]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, fun hv ↦ ⟨b' ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hb' ⟨v, hv⟩⟩⟩
    rintro ⟨u, ⟨x, rfl⟩, rfl⟩
    rw [Submodule.coe_subtype, hb' x]
    exact x.2

end InheritedBasis

/-- Basis-subset characterization of `HasInheritedBasis U b` over any index type `K` in the
universe of `V`. -/
theorem hasInheritedBasis_iff_exists_basis_subset.{u', uF, uI}
    {F : Type uF} {V : Type u'} [Field F] [AddCommGroup V] [Module F V]
    {U : Submodule F V} {I : Type uI} (b : Module.Basis I F V) :
    HasInheritedBasis U b ↔
      ∃ (K : Type u') (b' : Module.Basis K F U),
        Set.range (fun k ↦ (b' k : V)) ⊆ Set.range b := by
  constructor
  · intro h
    obtain ⟨B', hsub, b', hb'⟩ := (hasInheritedBasis_iff_exists_basis_set b).mp h
    refine ⟨B', b', ?_⟩
    rintro v ⟨x, rfl⟩
    dsimp only
    rw [hb' x]
    exact hsub x.2
  · rintro ⟨K, b', hsub⟩
    refine ⟨{i : I | b i ∈ Set.range (fun k ↦ (b' k : V))}, ?_⟩
    have himg : b '' {i : I | b i ∈ Set.range (fun k ↦ (b' k : V))} =
        Set.range (fun k ↦ (b' k : V)) := by
      ext v
      simp only [Set.mem_image, Set.mem_range]
      refine ⟨fun ⟨i, ⟨k, hk⟩, hv⟩ ↦ ⟨k, hv ▸ hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      obtain ⟨i, hi⟩ := hsub ⟨k, rfl⟩
      exact ⟨i, ⟨k, hi.symm⟩, hi.trans hk⟩
    rw [himg]
    have htop : Submodule.span F (Set.range b') = (⊤ : Submodule F U) := b'.span_eq
    have hmap := congrArg (Submodule.map U.subtype) htop
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
    exact hmap.symm.trans (congrArg (Submodule.span F) (Set.range_comp Subtype.val b').symm)

section InheritedBasisPartition

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A spanned subspace `Submodule.span F (b '' S)` is nonzero if and only if `S` is nonempty. -/
theorem span_image_ne_bot_iff {I : Type*} (b : Module.Basis I F V) (S : Set I) :
    Submodule.span F (b '' S) ≠ ⊥ ↔ S.Nonempty := by
  refine ⟨fun hne ↦ ?_, fun ⟨i, hi⟩ hbot ↦ ?_⟩
  · by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    subst hnot
    exact hne (by simp)
  · have hmem : b i ∈ (⊥ : Submodule F V) := hbot ▸ Submodule.subset_span ⟨i, hi, rfl⟩
    rw [Submodule.mem_bot] at hmem
    exact b.ne_zero i hmem

/-- A subspace `U = Submodule.span F (b '' S)` is nonzero if and only if `S` is nonempty. -/
theorem ne_bot_iff_nonempty_of_eq_span {U : Submodule F V} {I : Type*}
    (b : Module.Basis I F V) {S : Set I} (hU : U = Submodule.span F (b '' S)) :
    U ≠ ⊥ ↔ S.Nonempty :=
  hU ▸ span_image_ne_bot_iff b S

/-- Complementary subspaces `U₁` and `U₂` admitting inherited bases from `b` indexed by
`S₁, S₂ : Set I` induce a disjoint partition `S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂`. -/
theorem partition_of_isCompl_hasInheritedBasis {U₁ U₂ : Submodule F V} {I : Type*}
    (b : Module.Basis I F V) {S₁ S₂ : Set I} (hcompl : IsCompl U₁ U₂)
    (hU₁ : U₁ = Submodule.span F (b '' S₁)) (hU₂ : U₂ = Submodule.span F (b '' S₂)) :
    S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ := by
  refine ⟨?_, ?_⟩
  · ext i
    simp only [Set.mem_univ, iff_true]
    by_contra hi
    have hmem : b i ∈ Submodule.span F (b '' (S₁ ∪ S₂)) := by
      rw [Set.image_union, Submodule.span_union, ← hU₁, ← hU₂, hcompl.sup_eq_top]
      exact Submodule.mem_top
    exact b.linearIndependent.notMem_span_image hi hmem
  · refine Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    have hmem : b i ∈ U₁ ⊓ U₂ :=
      ⟨hU₁ ▸ Submodule.subset_span ⟨i, hi₁, rfl⟩, hU₂ ▸ Submodule.subset_span ⟨i, hi₂, rfl⟩⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact b.ne_zero i hmem

end InheritedBasisPartition

/-! ### 4. Weakly Connected Component Subspaces and Component Operators -/

section ComponentSubspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Linear subspace `componentSubspace B f b W` spanned by the basis vectors `b i` belonging to a
weakly connected component `W` of `associatedDigraph B f b`. -/
noncomputable def componentSubspace (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) : Submodule F V :=
  Submodule.span F (b '' W.carrier)

/-- Definitional unfolding of `componentSubspace`. -/
lemma componentSubspace_def (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) :
    componentSubspace B f b W = Submodule.span F (b '' W.carrier) :=
  rfl

/-- A basis vector `b i` belongs to `componentSubspace B f b W` if and only if
`i ∈ W.carrier`. -/
@[simp]
theorem mem_componentSubspace_basis_iff (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) (i : I) :
    b i ∈ componentSubspace B f b W ↔ i ∈ W.carrier := by
  rw [componentSubspace_def]
  exact ⟨fun h ↦ by by_contra hi; exact b.linearIndependent.notMem_span_image hi h,
    fun hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩⟩

/-- Every component subspace `componentSubspace B f b W` admits a basis inherited from `b`. -/
theorem componentSubspace_hasInheritedBasis (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) :
    HasInheritedBasis (componentSubspace B f b W) b :=
  ⟨W.carrier, rfl⟩

/-- Basis of `componentSubspace B f b W` inherited from `b`. -/
noncomputable def componentBasis (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) :
    Module.Basis W.carrier F (componentSubspace B f b W) :=
  inheritedBasis b (componentSubspace_def B f b W)

/-- Ambient evaluation of `componentBasis B f b W`. -/
@[simp]
theorem componentBasis_apply (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) (i : W.carrier) :
    (componentBasis B f b W i : V) = b i.1 :=
  inheritedBasis_apply b (componentSubspace_def B f b W) i

/-- Every component subspace `componentSubspace B f b W` is nonzero. -/
theorem componentSubspace_ne_bot (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) :
    componentSubspace B f b W ≠ ⊥ :=
  (ne_bot_iff_nonempty_of_eq_span b (componentSubspace_def B f b W)).mpr W.carrier_nonempty

/-- Distinct weakly connected component subspaces are pairwise `B`-orthogonal. -/
theorem pairwise_ortho_componentSubspace (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    Pairwise (fun W₁ W₂ : (associatedDigraph B f b).WCC ↦
      AreOrthoSubspaces B (componentSubspace B f b W₁) (componentSubspace B f b W₂)) := by
  intro W₁ W₂ hne
  rw [componentSubspace_def, componentSubspace_def, areOrthoSubspaces_span_iff]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  by_contra h0
  have hadj : (associatedDigraph B f b).Adj i j := (associatedDigraph_adj B f b i j).mpr (.inl h0)
  have hwcc : (associatedDigraph B f b).toWCC i = (associatedDigraph B f b).toWCC j :=
    Digraph.toWCC_eq_of_adj hadj
  rw [Digraph.WCC.mem_carrier] at hi hj
  exact hne (hi.symm.trans (hwcc.trans hj))

/-- `V` is the internal direct sum of the component subspaces `componentSubspace B f b W` over all
weakly connected components `W` of `associatedDigraph B f b` (at arbitrary dimension). -/
theorem isInternal_componentSubspace (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC] :
    DirectSum.IsInternal (componentSubspace B f b) :=
  BilinForm.isInternal_span_partition b (associatedDigraph B f b).toWCC

/-- `(V, B)` decomposes as the orthogonal direct sum of `componentSubspace B f b` over all weakly
connected components of `associatedDigraph B f b` (at arbitrary dimension). -/
theorem isOrthogonalDirectSum_componentSubspace (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC] :
    IsOrthogonalDirectSum B (componentSubspace B f b) :=
  ⟨isInternal_componentSubspace B f b, pairwise_ortho_componentSubspace B f b⟩

/-- Every component subspace `componentSubspace B f b W` is `f`-invariant. -/
theorem componentSubspace_fInvariant (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) :
    ∀ x ∈ componentSubspace B f b W, f x ∈ componentSubspace B f b W := by
  intro x hx
  rw [componentSubspace_def] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, hi, rfl⟩
    have hsum :
        ∑ j ∈ (b.repr (f (b i))).support, b.repr (f (b i)) j • b j = f (b i) := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        b.linearCombination_repr (f (b i))
    rw [← hsum]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hne : b.repr (f (b i)) j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hadj : (associatedDigraph B f b).Adj i j :=
      (associatedDigraph_adj B f b i j).mpr (.inr (.inr hne))
    have hjW : j ∈ W.carrier := Digraph.WCC.mem_carrier_of_adj_left hi hadj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjW, rfl⟩)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ihx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ihx

/-- Component endomorphism `componentOperator B f b W : V →ₗ[F] V` acting as `f` on
`componentSubspace B f b W` and as `0` on all complementary component subspaces. -/
noncomputable def componentOperator (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    (W : (associatedDigraph B f b).WCC) : V →ₗ[F] V :=
  BilinForm.componentEnd (isInternal_componentSubspace B f b) f W

/-- Definitional unfolding of `componentOperator`. -/
lemma componentOperator_def (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    (W : (associatedDigraph B f b).WCC) :
    componentOperator B f b W = BilinForm.componentEnd (isInternal_componentSubspace B f b) f W :=
  rfl

/-- Pointwise evaluation of `componentOperator`. -/
@[simp]
theorem componentOperator_apply (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    (W : (associatedDigraph B f b).WCC) (x : V) :
    componentOperator B f b W x =
      BilinForm.componentEnd (isInternal_componentSubspace B f b) f W x :=
  rfl

/-- On `componentSubspace B f b W`, `componentOperator B f b W` agrees with `f`. -/
theorem componentOperator_apply_of_mem (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    {W : (associatedDigraph B f b).WCC} {x : V} (hx : x ∈ componentSubspace B f b W) :
    componentOperator B f b W x = f x :=
  BilinForm.componentEnd_apply_of_mem (isInternal_componentSubspace B f b) f hx

/-- Every value `componentOperator B f b W x` lies in `componentSubspace B f b W`. -/
theorem componentOperator_mem (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    (W : (associatedDigraph B f b).WCC) (x : V) :
    componentOperator B f b W x ∈ componentSubspace B f b W :=
  BilinForm.componentEnd_mem_of_invariant (isInternal_componentSubspace B f b) f
    (componentSubspace_fInvariant B f b W) x

/-- On any distinct component subspace `componentSubspace B f b W₁` (`W₁ ≠ W₂`),
`componentOperator B f b W₂` vanishes. -/
theorem componentOperator_apply_of_mem_ne (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    {W₁ W₂ : (associatedDigraph B f b).WCC} (hne : W₁ ≠ W₂) {x : V}
    (hx : x ∈ componentSubspace B f b W₁) :
    componentOperator B f b W₂ x = 0 :=
  BilinForm.componentEnd_apply_of_mem_ne (isInternal_componentSubspace B f b) f hne hx

/-- Pointwise finite-sum decomposition `(∑ᶠ W, componentOperator B f b W x) = f x`. -/
theorem finsum_componentOperator_apply (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC] (x : V) :
    (∑ᶠ W, componentOperator B f b W x) = f x :=
  BilinForm.finsum_componentEnd_apply (isInternal_componentSubspace B f b) f x

private lemma componentBasis_repr_eq (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC)
    (y : componentSubspace B f b W) (v : W.carrier) :
    (componentBasis B f b W).repr y v = b.repr (y : V) v.1 := by
  classical
  let c := (componentBasis B f b W).repr y
  have hy : (y : V) = ∑ k ∈ c.support, c k • b k.1 := by
    have hsum : ∑ k ∈ c.support, c k • componentBasis B f b W k = y := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        (componentBasis B f b W).linearCombination_repr y
    have hcoe := congrArg (componentSubspace B f b W).subtype hsum
    simp only [Submodule.coe_subtype, map_sum, map_smul, componentBasis_apply] at hcoe
    exact hcoe.symm
  have hrepr :
      b.repr (y : V) v.1 = ∑ k ∈ c.support, (b.repr (c k • b k.1)) v.1 := by
    rw [hy, map_sum]
    exact map_sum (Finsupp.lapply (R := F) v.1) (fun k ↦ b.repr (c k • b k.1)) c.support
  have hterm : ∀ k : W.carrier, (b.repr (c k • b k.1)) v.1 = if k = v then c k else 0 := by
    intro k
    rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hkv : k = v
    · subst hkv
      simp
    · have hk1 : k.1 ≠ v.1 := fun h ↦ hkv (Subtype.ext h)
      simp [hkv, hk1]
  rw [hrepr]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hv
  · rfl
  · exact Finsupp.notMem_support_iff.mp hv

/-- For any `x ∈ componentSubspace B f b W`, `componentOperator B f b W x` remains in
`componentSubspace B f b W`. -/
theorem componentOperator_mem_of_mem (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    (W : (associatedDigraph B f b).WCC) (x : V) (hx : x ∈ componentSubspace B f b W) :
    componentOperator B f b W x ∈ componentSubspace B f b W :=
  (componentOperator_apply_of_mem B f b hx).symm ▸
    componentSubspace_fInvariant B f b W x hx

/-- Canonical digraph isomorphism between the induced subdigraph `(associatedDigraph B f b).induce
W.carrier` on a weakly connected component `W` and the associated digraph of the restricted
component operator on `componentSubspace B f b W` relative to `componentBasis B f b W`. -/
noncomputable def associatedDigraph_componentOperator_iso (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    (W : (associatedDigraph B f b).WCC) :
    ((associatedDigraph B f b).induce W.carrier).Iso
      (associatedDigraph (B.restrict (componentSubspace B f b W))
        ((componentOperator B f b W).restrict (componentOperator_mem_of_mem B f b W))
        (componentBasis B f b W)) where
  toEquiv := Equiv.refl W.carrier
  map_rel_iff' := by
    intro u v
    rw [Digraph.induce_adj, associatedDigraph_adj, associatedDigraph_adj]
    simp only [Equiv.refl_apply, BilinForm.restrict_apply, LinearMap.domRestrict_apply]
    have hfu :
        (((componentOperator B f b W).restrict
          (componentOperator_mem_of_mem B f b W)
          (componentBasis B f b W u) : componentSubspace B f b W) : V) = f (b u.1) := by
      rw [LinearMap.restrict_apply, Submodule.coe_mk, componentBasis_apply]
      exact componentOperator_apply_of_mem B f b
        ((mem_componentSubspace_basis_iff B f b W u.1).mpr u.2)
    rw [componentBasis_repr_eq B f b W _ v, hfu, componentBasis_apply, componentBasis_apply]

/-- The associated digraph of the restricted component operator on `componentSubspace B f b W`
relative to `componentBasis B f b W` has a connected inclusive underlying simple graph. -/
theorem connected_associatedDigraph_componentOperator (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    (W : (associatedDigraph B f b).WCC) :
    (associatedDigraph (B.restrict (componentSubspace B f b W))
      ((componentOperator B f b W).restrict (componentOperator_mem_of_mem B f b W))
      (componentBasis B f b W)).toSimpleGraphInclusive.Connected := by
  have hpre :
      ((associatedDigraph B f b).induce W.carrier).toSimpleGraphInclusive.Preconnected := by
    intro u v
    have hu : (associatedDigraph B f b).toWCC u.1 = W := u.2
    have hv : (associatedDigraph B f b).toWCC v.1 = W := v.2
    obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp (hu.trans hv.symm)
    have hp : ∀ {x y : I} (q : (associatedDigraph B f b).toSimpleGraphInclusive.Walk x y)
        (hx : x ∈ W.carrier) (hy : y ∈ W.carrier),
        ((associatedDigraph B f b).induce W.carrier).toSimpleGraphInclusive.Reachable
          ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y q
      induction q with
      | nil =>
        intro hx hy
        rcases Subsingleton.elim hx hy with rfl
        exact SimpleGraph.Reachable.refl _
      | @cons a c d hadj q ih =>
        intro ha hd
        have hc : c ∈ W.carrier := by
          rcases hadj.2 with hac | hca
          · exact Digraph.WCC.mem_carrier_of_adj_left ha hac
          · exact Digraph.WCC.mem_carrier_of_adj_right ha hca
        have hadj' :
            ((associatedDigraph B f b).induce W.carrier).toSimpleGraphInclusive.Adj
              ⟨a, ha⟩ ⟨c, hc⟩ := by
          refine ⟨fun heq ↦ hadj.1 (congrArg Subtype.val heq), ?_⟩
          rcases hadj.2 with hac | hca
          · exact .inl (Digraph.induce_adj.mpr hac)
          · exact .inr (Digraph.induce_adj.mpr hca)
        exact hadj'.reachable.trans (ih hc hd)
    exact hp p u.2 v.2
  obtain ⟨i₀, hi₀⟩ := W.carrier_nonempty
  have : Nonempty W.carrier := ⟨⟨i₀, hi₀⟩⟩
  exact SimpleGraph.Connected.mk
    ((associatedDigraph_componentOperator_iso B f b W).toSimpleGraphInclusive.preconnected_iff.mp
      hpre)

end ComponentSubspaces

/-! ### 5. Concrete 5-Dimensional Real Examples -/

section Examples

/-- Standard basis `{e₁, e₂, e₃, e₄, e₅}` of `Fin 5 → ℝ` (0-indexed as `0, 1, 2, 3, 4`). -/
noncomputable def exampleOneBasis : Module.Basis (Fin 5) ℝ (Fin 5 → ℝ) :=
  Pi.basisFun ℝ (Fin 5)

/-- Basis vector evaluation of `exampleOneBasis`. -/
@[simp]
theorem exampleOneBasis_apply (i : Fin 5) :
    exampleOneBasis i = Pi.basisFun ℝ (Fin 5) i :=
  rfl

/-- Coordinate representation of `exampleOneBasis`. -/
@[simp]
theorem exampleOneBasis_repr (x : Fin 5 → ℝ) (i : Fin 5) :
    exampleOneBasis.repr x i = x i :=
  rfl

/-- Bilinear form on `Fin 5 → ℝ` with `⟨e₂, e₅⟩ = 7` (index pair `(1, 4)`) and `0` on all other
basis pairs. -/
def exampleOneBilin : BilinForm ℝ (Fin 5 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y : Fin 5 → ℝ ↦ 7 * x 1 * y 4)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `exampleOneBilin`. -/
lemma exampleOneBilin_def :
    exampleOneBilin =
      LinearMap.mk₂ ℝ (fun x y : Fin 5 → ℝ ↦ 7 * x 1 * y 4)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation of `exampleOneBilin`. -/
@[simp, grind =]
theorem exampleOneBilin_apply (x y : Fin 5 → ℝ) :
    exampleOneBilin x y = 7 * x 1 * y 4 :=
  rfl

/-- Linear operator on `Fin 5 → ℝ` sending `e₁, e₃, e₅` to `e₁ + 2e₃ + e₅` and `e₂, e₄` to
`-e₄`. -/
def exampleOneOp : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x :=
    ![x 0 + x 2 + x 4, 0, 2 * (x 0 + x 2 + x 4), -(x 1 + x 3), x 0 + x 2 + x 4]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `exampleOneOp`. -/
lemma exampleOneOp_def :
    exampleOneOp =
      { toFun := fun x : Fin 5 → ℝ ↦
          ![x 0 + x 2 + x 4, 0, 2 * (x 0 + x 2 + x 4), -(x 1 + x 3), x 0 + x 2 + x 4]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } :=
  rfl

/-- Pointwise evaluation of `exampleOneOp`. -/
@[simp, grind =]
theorem exampleOneOp_apply (x : Fin 5 → ℝ) :
    exampleOneOp x =
      ![x 0 + x 2 + x 4, 0, 2 * (x 0 + x 2 + x 4), -(x 1 + x 3), x 0 + x 2 + x 4] :=
  rfl

/-- Verification of `exampleOneBilin` and `exampleOneOp` on the basis `exampleOneBasis`. -/
theorem exampleOne_basis_spec :
    exampleOneBilin (exampleOneBasis 1) (exampleOneBasis 4) = 7 ∧
      (∀ i j : Fin 5, (i, j) ≠ (1, 4) →
        exampleOneBilin (exampleOneBasis i) (exampleOneBasis j) = 0) ∧
      exampleOneOp (exampleOneBasis 0) =
        exampleOneBasis 0 + (2 : ℝ) • exampleOneBasis 2 + exampleOneBasis 4 ∧
      exampleOneOp (exampleOneBasis 2) =
        exampleOneBasis 0 + (2 : ℝ) • exampleOneBasis 2 + exampleOneBasis 4 ∧
      exampleOneOp (exampleOneBasis 4) =
        exampleOneBasis 0 + (2 : ℝ) • exampleOneBasis 2 + exampleOneBasis 4 ∧
      exampleOneOp (exampleOneBasis 1) = -exampleOneBasis 3 ∧
      exampleOneOp (exampleOneBasis 3) = -exampleOneBasis 3 := by
  refine ⟨by simp, fun i j hij ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp

/-- Exact 13-arc adjacency characterization for the associated digraph of the first 5-dimensional
example. -/
theorem exampleOne_associatedDigraph_adj (i j : Fin 5) :
    (associatedDigraph exampleOneBilin exampleOneOp exampleOneBasis).Adj i j ↔
      ((i = 0 ∨ i = 2 ∨ i = 4) ∧ (j = 0 ∨ j = 2 ∨ j = 4)) ∨
        (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨ (i = 3 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;>
    simp [associatedDigraph_adj, exampleOneBilin_apply, exampleOneOp_apply,
      exampleOneBasis_apply, exampleOneBasis_repr]

/-- The inclusive underlying simple graph of the first example's associated digraph is
preconnected. -/
theorem exampleOne_associatedDigraph_preconnected :
    (associatedDigraph exampleOneBilin exampleOneOp
      exampleOneBasis).toSimpleGraphInclusive.Preconnected := by
  let D := associatedDigraph exampleOneBilin exampleOneOp exampleOneBasis
  have h04 : D.toWCC 0 = D.toWCC 4 :=
    Digraph.toWCC_eq_of_adj ((exampleOne_associatedDigraph_adj 0 4).mpr (by decide))
  have h02 : D.toWCC 0 = D.toWCC 2 :=
    Digraph.toWCC_eq_of_adj ((exampleOne_associatedDigraph_adj 0 2).mpr (by decide))
  have h41 : D.toWCC 4 = D.toWCC 1 :=
    Digraph.toWCC_eq_of_adj ((exampleOne_associatedDigraph_adj 4 1).mpr (by decide))
  have h13 : D.toWCC 1 = D.toWCC 3 :=
    Digraph.toWCC_eq_of_adj ((exampleOne_associatedDigraph_adj 1 3).mpr (by decide))
  have hw0 : ∀ v : Fin 5, D.toWCC 0 = D.toWCC v := by
    intro v
    fin_cases v
    · rfl
    · exact h04.trans h41
    · exact h02
    · exact (h04.trans h41).trans h13
    · exact h04
  intro u v
  exact Digraph.toWCC_eq_iff_reachable.mp ((hw0 u).symm.trans (hw0 v))

/-- The inclusive underlying simple graph of the first example's associated digraph is connected.
-/
theorem exampleOne_associatedDigraph_connected :
    (associatedDigraph exampleOneBilin exampleOneOp
      exampleOneBasis).toSimpleGraphInclusive.Connected :=
  SimpleGraph.Connected.mk exampleOne_associatedDigraph_preconnected

/-- Within a single weakly connected component, distinct basis vectors need not be orthogonal: in
the first example, `1` and `4` (`e₂` and `e₅`) lie in the same weak component yet satisfy
`exampleOneBilin (exampleOneBasis 1) (exampleOneBasis 4) = 7 ≠ 0`. -/
theorem not_pairwise_ortho_within_component_exampleOne :
    (associatedDigraph exampleOneBilin exampleOneOp exampleOneBasis).toWCC 1 =
        (associatedDigraph exampleOneBilin exampleOneOp exampleOneBasis).toWCC 4 ∧
      exampleOneBilin (exampleOneBasis 1) (exampleOneBasis 4) = 7 ∧
      exampleOneBilin (exampleOneBasis 1) (exampleOneBasis 4) ≠ 0 := by
  have h14 : (associatedDigraph exampleOneBilin exampleOneOp exampleOneBasis).Adj 1 4 :=
    (exampleOne_associatedDigraph_adj 1 4).mpr (by decide)
  refine ⟨Digraph.toWCC_eq_of_adj h14, ?_, ?_⟩
  · simp
  · simp

/-- Standard basis `{v₁, v₂, v₃, v₄, v₅}` of `Fin 5 → ℝ` (0-indexed as `0, 1, 2, 3, 4`). -/
noncomputable def exampleTwoBasis : Module.Basis (Fin 5) ℝ (Fin 5 → ℝ) :=
  Pi.basisFun ℝ (Fin 5)

/-- Basis vector evaluation of `exampleTwoBasis`. -/
@[simp]
theorem exampleTwoBasis_apply (i : Fin 5) :
    exampleTwoBasis i = Pi.basisFun ℝ (Fin 5) i :=
  rfl

/-- Coordinate representation of `exampleTwoBasis`. -/
@[simp]
theorem exampleTwoBasis_repr (x : Fin 5 → ℝ) (i : Fin 5) :
    exampleTwoBasis.repr x i = x i :=
  rfl

/-- Bilinear form on `Fin 5 → ℝ` with `⟨v₄, v₃⟩ = ⟨v₁, v₅⟩ = 1`, `⟨v₄, v₂⟩ = ⟨v₃, v₅⟩ = 3`,
and `0` on all other basis pairs. -/
def exampleTwoBilin : BilinForm ℝ (Fin 5 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y : Fin 5 → ℝ ↦ x 3 * y 2 + x 0 * y 4 + 3 * x 3 * y 1 + 3 * x 2 * y 4)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `exampleTwoBilin`. -/
lemma exampleTwoBilin_def :
    exampleTwoBilin =
      LinearMap.mk₂ ℝ
        (fun x y : Fin 5 → ℝ ↦ x 3 * y 2 + x 0 * y 4 + 3 * x 3 * y 1 + 3 * x 2 * y 4)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation of `exampleTwoBilin`. -/
@[simp, grind =]
theorem exampleTwoBilin_apply (x y : Fin 5 → ℝ) :
    exampleTwoBilin x y = x 3 * y 2 + x 0 * y 4 + 3 * x 3 * y 1 + 3 * x 2 * y 4 :=
  rfl

/-- Linear operator on `Fin 5 → ℝ` sending `v₁, v₂, v₃` to `2v₁ + 2v₂ + v₃`, `v₄` to `v₄`, and
`v₅` to `0`. -/
def exampleTwoOp : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x :=
    ![2 * (x 0 + x 1 + x 2), 2 * (x 0 + x 1 + x 2), x 0 + x 1 + x 2, x 3, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `exampleTwoOp`. -/
lemma exampleTwoOp_def :
    exampleTwoOp =
      { toFun := fun x : Fin 5 → ℝ ↦
          ![2 * (x 0 + x 1 + x 2), 2 * (x 0 + x 1 + x 2), x 0 + x 1 + x 2, x 3, 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } :=
  rfl

/-- Pointwise evaluation of `exampleTwoOp`. -/
@[simp, grind =]
theorem exampleTwoOp_apply (x : Fin 5 → ℝ) :
    exampleTwoOp x =
      ![2 * (x 0 + x 1 + x 2), 2 * (x 0 + x 1 + x 2), x 0 + x 1 + x 2, x 3, 0] :=
  rfl

/-- Verification of `exampleTwoBilin` and `exampleTwoOp` on the basis `exampleTwoBasis`. -/
theorem exampleTwo_basis_spec :
    exampleTwoBilin (exampleTwoBasis 3) (exampleTwoBasis 2) = 1 ∧
      exampleTwoBilin (exampleTwoBasis 0) (exampleTwoBasis 4) = 1 ∧
      exampleTwoBilin (exampleTwoBasis 3) (exampleTwoBasis 1) = 3 ∧
      exampleTwoBilin (exampleTwoBasis 2) (exampleTwoBasis 4) = 3 ∧
      (∀ i j : Fin 5,
        (i, j) ≠ (3, 2) → (i, j) ≠ (0, 4) → (i, j) ≠ (3, 1) → (i, j) ≠ (2, 4) →
        exampleTwoBilin (exampleTwoBasis i) (exampleTwoBasis j) = 0) ∧
      exampleTwoOp (exampleTwoBasis 0) =
        (2 : ℝ) • exampleTwoBasis 0 + (2 : ℝ) • exampleTwoBasis 1 + exampleTwoBasis 2 ∧
      exampleTwoOp (exampleTwoBasis 1) =
        (2 : ℝ) • exampleTwoBasis 0 + (2 : ℝ) • exampleTwoBasis 1 + exampleTwoBasis 2 ∧
      exampleTwoOp (exampleTwoBasis 2) =
        (2 : ℝ) • exampleTwoBasis 0 + (2 : ℝ) • exampleTwoBasis 1 + exampleTwoBasis 2 ∧
      exampleTwoOp (exampleTwoBasis 3) = exampleTwoBasis 3 ∧
      exampleTwoOp (exampleTwoBasis 4) = 0 := by
  refine ⟨by simp, by simp, by simp, by simp, fun i j h1 h2 h3 h4 ↦ ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp

/-- Exact 18-arc adjacency characterization for the associated digraph of the second 5-dimensional
example. -/
theorem exampleTwo_associatedDigraph_adj (i j : Fin 5) :
    (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoBasis).Adj i j ↔
      ((i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
        (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
        (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
        (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨
        (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
        (i = 3 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;>
    simp [associatedDigraph_adj, exampleTwoBilin_apply, exampleTwoOp_apply,
      exampleTwoBasis_apply, exampleTwoBasis_repr]

/-- Total directed arc count (`18`) of the associated digraph of the second 5-dimensional example.
-/
theorem exampleTwo_associatedDigraph_arcCount :
    (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoBasis).arcCount = 18 := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
          (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoBasis).Adj p.1 p.2) =
        Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
          ((p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ (p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2)) ∨
            (p.1 = 0 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 0) ∨
            (p.1 = 2 ∧ p.2 = 4) ∨ (p.1 = 4 ∧ p.2 = 2) ∨
            (p.1 = 3 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 3) ∨
            (p.1 = 3 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 3) ∨
            (p.1 = 3 ∧ p.2 = 3) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact exampleTwo_associatedDigraph_adj p.1 p.2
  rw [hfilter]
  decide

/-- The inclusive underlying simple graph of the second example's associated digraph is connected.
-/
theorem exampleTwo_associatedDigraph_connected :
    (associatedDigraph exampleTwoBilin exampleTwoOp
      exampleTwoBasis).toSimpleGraphInclusive.Connected := by
  let D := associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoBasis
  have h01 : D.toWCC 0 = D.toWCC 1 :=
    Digraph.toWCC_eq_of_adj ((exampleTwo_associatedDigraph_adj 0 1).mpr (by decide))
  have h02 : D.toWCC 0 = D.toWCC 2 :=
    Digraph.toWCC_eq_of_adj ((exampleTwo_associatedDigraph_adj 0 2).mpr (by decide))
  have h04 : D.toWCC 0 = D.toWCC 4 :=
    Digraph.toWCC_eq_of_adj ((exampleTwo_associatedDigraph_adj 0 4).mpr (by decide))
  have h13 : D.toWCC 1 = D.toWCC 3 :=
    Digraph.toWCC_eq_of_adj ((exampleTwo_associatedDigraph_adj 1 3).mpr (by decide))
  have hw0 : ∀ v : Fin 5, D.toWCC 0 = D.toWCC v := by
    intro v
    fin_cases v
    · rfl
    · exact h01
    · exact h02
    · exact h01.trans h13
    · exact h04
  exact SimpleGraph.Connected.mk fun u v ↦
    Digraph.toWCC_eq_iff_reachable.mp ((hw0 u).symm.trans (hw0 v))

end Examples

end Papers.arxiv_2401_12916
