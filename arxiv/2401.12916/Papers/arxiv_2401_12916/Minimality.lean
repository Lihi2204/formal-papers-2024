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

public import Papers.arxiv_2401_12916.Decomposition

import Mathlib.LinearAlgebra.StdBasis

/-!
# Minimality and Weak Symmetry of Associated Digraphs

This module formalizes the characterization of minimality for linear operators on
arbitrary-dimensional pre-euclidean spaces `(V, B)` relative to a basis `b : Module.Basis I F V`
via weak symmetry of the associated directed graph `associatedDigraph B f b`, together with all
concrete examples and counterexamples from Section 5 of `arXiv:2401.12916v1`:

1. **Weak symmetry bridge**:
   reusing `Digraph.IsWeaklySymmetric` directly from
   `PaperLib.Combinatorics.Digraph.WeaklySymmetric`, bridging
   `(associatedDigraph B f b).IsWeaklySymmetric` to vertex-list directed chains
   (`associatedDigraph_isWeaklySymmetric_iff_vertexList`), and noting that symmetric associated
   digraphs are weakly symmetric (`associatedDigraph_isWeaklySymmetric_of_isSymmetric`).
2. **Minimality of pre-euclidean spaces relative to a basis**:
   `IsMinimal f b` (every `f`-invariant subspace `U` admitting an inherited basis from `b` is
   either `⊥` or `⊤`), with `isMinimal_def`, `@[simp, grind =] isMinimal_iff`, and the
   arbitrary-index subset characterization `isMinimal_iff_forall_set`.
3. **Weak symmetry and connectivity under minimality**:
   proof that minimality of `(V, B)` relative to `b` implies weak symmetry of
   `associatedDigraph B f b` (`isWeaklySymmetric_associatedDigraph_of_isMinimal`) and of
   `associatedDigraphSet B f b` (`isWeaklySymmetric_associatedDigraphSet_of_isMinimal`), as well as
   `f`-indecomposability (`isFIndecomposable_of_isMinimal`), unconditional weak preconnectivity
   (`preconnected_associatedDigraph_of_isMinimal`), weak connectivity under `[Nonempty I]`
   (`connected_associatedDigraph_of_isMinimal`) or `[Nontrivial V]`
   (`connected_associatedDigraph_of_isMinimal_of_nontrivial`), strong connectivity
   (`isStronglyConnected_associatedDigraph_of_isMinimal`), and preconnectivity of
   `associatedDigraphSet B f b` (`preconnected_associatedDigraphSet_of_isMinimal`).
4. **Weakly symmetric non-symmetric digraphs and minimal cyclic witness**:
   explicit formalization of all three weakly symmetric non-symmetric directed graphs
   (`exampleFiveOneGraphOne` on `Fin 4`, `exampleFiveOneGraphTwo` on `Fin 5`, and
   `exampleFiveOneGraphThree` on `Fin 6`), together with the 4-dimensional real cyclic-shift
   operator `minimalCycleWitnessOp` providing a non-symmetric minimal witness whose associated
   digraph over `B = 0` is isomorphic to `exampleFiveOneGraphOne`.
5. **Four-dimensional counterexample to the converse**:
   `remarkFiveTwoBasis`, `remarkFiveTwoBilin`, `remarkFiveTwo_id_associatedDigraph_adj` (12 arcs:
   4 bidirected edges and 4 self-loops), `not_isMinimal_remarkFiveTwo_id`, and
   `remarkFiveTwo_id_associatedDigraph_weaklySymmetric_and_connected`.

## Main declarations

- `associatedDigraph_isWeaklySymmetric_iff_vertexList`,
  `associatedDigraph_isWeaklySymmetric_of_isSymmetric`
- `IsMinimal`, `isMinimal_def`, `isMinimal_iff`, `isMinimal_iff_forall_set`
- `isWeaklySymmetric_associatedDigraph_of_isMinimal`,
  `isWeaklySymmetric_associatedDigraphSet_of_isMinimal`
- `isFIndecomposable_of_isMinimal`, `preconnected_associatedDigraph_of_isMinimal`,
  `connected_associatedDigraph_of_isMinimal`,
  `connected_associatedDigraph_of_isMinimal_of_nontrivial`,
  `isStronglyConnected_associatedDigraph_of_isMinimal`,
  `preconnected_associatedDigraphSet_of_isMinimal`
- `exampleFiveOneGraphOne`, `exampleFiveOneGraphOne_def`, `exampleFiveOneGraphOne_adj`,
  `exampleFiveOneGraphOne_isWeaklySymmetric`, `not_isSymmetric_exampleFiveOneGraphOne`,
  `exampleFiveOneGraphTwo`, `exampleFiveOneGraphTwo_def`, `exampleFiveOneGraphTwo_adj`,
  `exampleFiveOneGraphTwo_isWeaklySymmetric`, `not_isSymmetric_exampleFiveOneGraphTwo`,
  `exampleFiveOneGraphThree`, `exampleFiveOneGraphThree_def`, `exampleFiveOneGraphThree_adj`,
  `exampleFiveOneGraphThree_isWeaklySymmetric`, `not_isSymmetric_exampleFiveOneGraphThree`,
  `minimalCycleWitnessOp`, `minimalCycleWitnessOp_def`, `minimalCycleWitnessOp_apply`,
  `minimalCycleWitness_isMinimal`, `minimalCycleWitness_associatedDigraph_iso`,
  `minimalCycleWitness_associatedDigraph_isWeaklySymmetric`,
  `not_isSymmetric_minimalCycleWitness_associatedDigraph`
- `remarkFiveTwoBasis`, `remarkFiveTwoBasis_def`, `remarkFiveTwoBasis_apply`,
  `remarkFiveTwoBasis_repr`, `remarkFiveTwoBilin`, `remarkFiveTwoBilin_def`,
  `remarkFiveTwoBilin_apply`, `remarkFiveTwo_basis_spec`,
  `remarkFiveTwo_id_associatedDigraph_adj`, `remarkFiveTwo_id_associatedDigraph_arcCount`,
  `not_isMinimal_remarkFiveTwo_id`,
  `remarkFiveTwo_id_associatedDigraph_weaklySymmetric_and_connected`,
  `remarkFiveTwo_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2401.12916v1`, Section 5 `\label{Sect4}`):
  - Definition `\label{Def_weakly_symmetric}`: `Digraph.IsWeaklySymmetric` (reused from
    `PaperLib.Combinatorics.Digraph.WeaklySymmetric`),
    `associatedDigraph_isWeaklySymmetric_iff_vertexList`,
    `associatedDigraph_isWeaklySymmetric_of_isSymmetric`.
  - Example 5.1 (three TikZ digraphs): `exampleFiveOneGraphOne`,
    `exampleFiveOneGraphOne_isWeaklySymmetric`, `not_isSymmetric_exampleFiveOneGraphOne`,
    `exampleFiveOneGraphTwo`, `exampleFiveOneGraphTwo_isWeaklySymmetric`,
    `not_isSymmetric_exampleFiveOneGraphTwo`, `exampleFiveOneGraphThree`,
    `exampleFiveOneGraphThree_isWeaklySymmetric`, `not_isSymmetric_exampleFiveOneGraphThree`,
    plus `minimalCycleWitnessOp` and its minimality and isomorphism witnesses.
  - Definition 5.2: `IsMinimal`, `isMinimal_def`, `isMinimal_iff`, `isMinimal_iff_forall_set`.
  - Theorem `\ref{semisimplicity}`: `isWeaklySymmetric_associatedDigraph_of_isMinimal`,
    `isWeaklySymmetric_associatedDigraphSet_of_isMinimal`.
  - Corollary 5.1: `isFIndecomposable_of_isMinimal`,
    `preconnected_associatedDigraph_of_isMinimal`, `connected_associatedDigraph_of_isMinimal`,
    `connected_associatedDigraph_of_isMinimal_of_nontrivial`,
    `isStronglyConnected_associatedDigraph_of_isMinimal`,
    `preconnected_associatedDigraphSet_of_isMinimal`.
  - Remark 5.2 (4-dimensional real counterexample and TikZ diagram): `remarkFiveTwoBasis`,
    `remarkFiveTwoBilin`, `remarkFiveTwo_basis_spec`, `remarkFiveTwo_id_associatedDigraph_adj`,
    `remarkFiveTwo_id_associatedDigraph_arcCount`, `not_isMinimal_remarkFiveTwo_id`,
    `remarkFiveTwo_id_associatedDigraph_weaklySymmetric_and_connected`,
    `remarkFiveTwo_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_12916

open LinearMap (BilinForm)
open Module Submodule

/-! ### 1. Weak Symmetry Bridge -/

section WeakSymmetryBridge

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Characterization of weak symmetry of `associatedDigraph B f b` via nonempty vertex-list
directed chains: every arc `(j, i)` admits a nonempty list `P : List I` starting at `i`, ending
at `j`, and chained by `(associatedDigraph B f b).Adj`. -/
theorem associatedDigraph_isWeaklySymmetric_iff_vertexList (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) :
    (associatedDigraph B f b).IsWeaklySymmetric ↔
      ∀ ⦃i j : I⦄, (associatedDigraph B f b).Adj j i →
        ∃ P : List I, P ≠ [] ∧ P.head? = some i ∧ P.getLast? = some j ∧
          P.IsChain (associatedDigraph B f b).Adj :=
  Digraph.isWeaklySymmetric_iff_exists_vertexList

/-- Every symmetric associated digraph is weakly symmetric. -/
theorem associatedDigraph_isWeaklySymmetric_of_isSymmetric (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) (hsymm : (associatedDigraph B f b).IsSymmetric) :
    (associatedDigraph B f b).IsWeaklySymmetric :=
  hsymm.isWeaklySymmetric

end WeakSymmetryBridge

/-! ### 2. Minimality Relative to a Basis -/

section MinimalityDefinition

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A vector space `V` endowed with a linear operator `f : V →ₗ[F] V` is minimal relative to a
basis `b : Module.Basis I F V` if the only `f`-invariant linear subspaces `U` admitting an
inherited basis from `b` are `⊥` and `⊤`. -/
def IsMinimal (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) : Prop :=
  ∀ U : Submodule F V, HasInheritedBasis U b → (∀ x ∈ U, f x ∈ U) → U = ⊥ ∨ U = ⊤

/-- Definitional unfolding of `IsMinimal`. -/
lemma isMinimal_def (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) :
    IsMinimal f b =
      (∀ U : Submodule F V, HasInheritedBasis U b → (∀ x ∈ U, f x ∈ U) → U = ⊥ ∨ U = ⊤) :=
  rfl

/-- Characterization of `IsMinimal`. -/
@[simp, grind =]
theorem isMinimal_iff (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) :
    IsMinimal f b ↔
      ∀ U : Submodule F V, HasInheritedBasis U b → (∀ x ∈ U, f x ∈ U) → U = ⊥ ∨ U = ⊤ :=
  Iff.rfl

private lemma span_image_eq_bot_iff {I : Type*} (b : Module.Basis I F V) (S : Set I) :
    Submodule.span F (b '' S) = ⊥ ↔ S = ∅ :=
  not_iff_not.mp ((span_image_ne_bot_iff b S).trans Set.nonempty_iff_ne_empty)

private lemma span_image_eq_top_iff {I : Type*} (b : Module.Basis I F V) (S : Set I) :
    Submodule.span F (b '' S) = ⊤ ↔ S = Set.univ := by
  refine ⟨fun htop ↦ ?_, fun huniv ↦ ?_⟩
  · ext i
    simp only [Set.mem_univ, iff_true]
    by_contra hi
    exact b.linearIndependent.notMem_span_image hi (htop ▸ Submodule.mem_top)
  · rw [huniv, Set.image_univ]
    exact b.span_eq

private lemma span_image_fInvariant_iff (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V)
    (S : Set I) :
    (∀ x ∈ Submodule.span F (b '' S), f x ∈ Submodule.span F (b '' S)) ↔
      ∀ i ∈ S, f (b i) ∈ Submodule.span F (b '' S) := by
  refine ⟨fun hx i hi ↦ hx (b i) (Submodule.subset_span ⟨i, hi, rfl⟩), fun hi x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, hiS, rfl⟩
    exact hi i hiS
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-- Subset characterization of `IsMinimal f b`: `IsMinimal f b` holds if and only if every
subset `S : Set I` whose span is `f`-invariant (`∀ i ∈ S, f (b i) ∈ Submodule.span F (b '' S)`)
is either `∅` or `Set.univ`. -/
theorem isMinimal_iff_forall_set (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) :
    IsMinimal f b ↔
      ∀ S : Set I, (∀ i ∈ S, f (b i) ∈ Submodule.span F (b '' S)) → S = ∅ ∨ S = Set.univ := by
  constructor
  · intro hmin S hS
    have hU : ∀ x ∈ Submodule.span F (b '' S), f x ∈ Submodule.span F (b '' S) :=
      (span_image_fInvariant_iff f b S).mpr hS
    rcases (isMinimal_iff f b).mp hmin (Submodule.span F (b '' S))
      (hasInheritedBasis_span b S) hU with hbot | htop
    · exact .inl ((span_image_eq_bot_iff b S).mp hbot)
    · exact .inr ((span_image_eq_top_iff b S).mp htop)
  · intro hset U hbas hU
    rcases (hasInheritedBasis_iff U b).mp hbas with ⟨S, rfl⟩
    rcases hset S ((span_image_fInvariant_iff f b S).mp hU) with rfl | rfl
    · exact .inl ((span_image_eq_bot_iff b ∅).mpr rfl)
    · exact .inr ((span_image_eq_top_iff b Set.univ).mpr rfl)

end MinimalityDefinition

/-! ### 3. Weak Symmetry and Connectivity Under Minimality -/

section MinimalityTheorems

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If `(V, B)` is minimal with respect to `f` and `b`, then the associated directed graph
`associatedDigraph B f b` is weakly symmetric. -/
theorem isWeaklySymmetric_associatedDigraph_of_isMinimal (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) (hmin : IsMinimal f b) :
    (associatedDigraph B f b).IsWeaklySymmetric := by
  rw [Digraph.isWeaklySymmetric_iff]
  intro i j hji
  rcases (associatedDigraph_adj B f b j i).mp hji with hBji | hBij | hfji
  · exact .single ((associatedDigraph_adj B f b i j).mpr (.inr (.inl hBji)))
  · exact .single ((associatedDigraph_adj B f b i j).mpr (.inl hBij))
  · let S : Set I := {k : I | Relation.ReflTransGen (associatedDigraph B f b).Adj i k}
    have hiS : i ∈ S := Relation.ReflTransGen.refl
    have hS_ne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨i, hiS⟩
    have hS_inv : ∀ t ∈ S, f (b t) ∈ Submodule.span F (b '' S) := by
      intro t ht
      have hsum :
          ∑ m ∈ (b.repr (f (b t))).support, b.repr (f (b t)) m • b m = f (b t) := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          b.linearCombination_repr (f (b t))
      rw [← hsum]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hm_ne : b.repr (f (b t)) m ≠ 0 := Finsupp.mem_support_iff.mp hm
      have htm : (associatedDigraph B f b).Adj t m :=
        (associatedDigraph_adj B f b t m).mpr (.inr (.inr hm_ne))
      have him : m ∈ S := Relation.ReflTransGen.tail ht htm
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, him, rfl⟩)
    have hSuniv : S = Set.univ :=
      ((isMinimal_iff_forall_set f b).mp hmin S hS_inv).resolve_left hS_ne
    have hjS : j ∈ S := hSuniv ▸ Set.mem_univ j
    exact hjS

/-- If `(V, B)` is minimal with respect to `f` and `b`, then the vertex-subset associated
directed graph `associatedDigraphSet B f b` on `Set.range b` is weakly symmetric. -/
theorem isWeaklySymmetric_associatedDigraphSet_of_isMinimal (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) (hmin : IsMinimal f b) :
    (associatedDigraphSet B f b).IsWeaklySymmetric :=
  (associatedDigraphIsoSet B f b).isWeaklySymmetric_iff.mp
    (isWeaklySymmetric_associatedDigraph_of_isMinimal B f b hmin)

/-- If `(V, B)` is minimal with respect to `f` and `b`, then `(V, B)` is `f`-indecomposable
with respect to `b`. -/
theorem isFIndecomposable_of_isMinimal (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (hmin : IsMinimal f b) :
    IsFIndecomposable B f b := by
  rw [isFIndecomposable_iff]
  rintro ⟨U₁, U₂, hsum, hU₁_ne, hU₂_ne, hU₁_bas, hU₂_bas, hf₁, _⟩
  have hU₁_top : U₁ = ⊤ :=
    ((isMinimal_iff f b).mp hmin U₁ hU₁_bas hf₁).resolve_left hU₁_ne
  obtain ⟨hcompl, -, -⟩ := (isOrthogonalDirectSum_cond_iff B U₁ U₂).mp hsum
  have hinf : U₁ ⊓ U₂ = ⊥ := hcompl.inf_eq_bot
  rw [hU₁_top, top_inf_eq] at hinf
  exact hU₂_ne hinf

/-- Unconditional over any index type `I`, if `(V, B)` is minimal with respect to `f` and `b`,
then the inclusive underlying simple graph of `associatedDigraph B f b` is preconnected. -/
theorem preconnected_associatedDigraph_of_isMinimal (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) (hmin : IsMinimal f b) :
    (associatedDigraph B f b).toSimpleGraphInclusive.Preconnected :=
  (associatedDigraph_preconnected_iff_isFIndecomposable B f b).mpr
    (isFIndecomposable_of_isMinimal B f b hmin)

/-- Over a nonempty basis index type `[Nonempty I]`, if `(V, B)` is minimal with respect to `f`
and `b`, then the inclusive underlying simple graph of `associatedDigraph B f b` is connected. -/
theorem connected_associatedDigraph_of_isMinimal (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) [Nonempty I] (hmin : IsMinimal f b) :
    (associatedDigraph B f b).toSimpleGraphInclusive.Connected :=
  (associatedDigraph_connected_iff_isFIndecomposable B f b).mpr
    (isFIndecomposable_of_isMinimal B f b hmin)

/-- Over a nontrivial vector space `[Nontrivial V]`, if `(V, B)` is minimal with respect to `f`
and `b`, then the inclusive underlying simple graph of `associatedDigraph B f b` is connected. -/
theorem connected_associatedDigraph_of_isMinimal_of_nontrivial (B : BilinForm F V)
    (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) [Nontrivial V]
    (hmin : IsMinimal f b) :
    (associatedDigraph B f b).toSimpleGraphInclusive.Connected :=
  (associatedDigraph_connected_iff_isFIndecomposable_of_nontrivial B f b).mpr
    (isFIndecomposable_of_isMinimal B f b hmin)

/-- If `(V, B)` is minimal with respect to `f` and `b`, then `associatedDigraph B f b` is
strongly connected. -/
theorem isStronglyConnected_associatedDigraph_of_isMinimal (B : BilinForm F V)
    (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) (hmin : IsMinimal f b) :
    (associatedDigraph B f b).IsStronglyConnected :=
  (isWeaklySymmetric_associatedDigraph_of_isMinimal B f b hmin).isStronglyConnected_of_preconnected
    (preconnected_associatedDigraph_of_isMinimal B f b hmin)

/-- If `(V, B)` is minimal with respect to `f` and `b`, then the inclusive underlying simple
graph of `associatedDigraphSet B f b` on `Set.range b` is preconnected. -/
theorem preconnected_associatedDigraphSet_of_isMinimal (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) (hmin : IsMinimal f b) :
    (associatedDigraphSet B f b).toSimpleGraphInclusive.Preconnected :=
  (associatedDigraphSet_preconnected_iff_isFIndecomposable B f b).mpr
    (isFIndecomposable_of_isMinimal B f b hmin)

end MinimalityTheorems

/-! ### 4. Weakly Symmetric Non-Symmetric Digraphs and Minimal Cyclic Witness -/

section Examples

private lemma reflTransGen_of_two {V : Type*} {D : Digraph V} {u m v : V}
    (h1 : D.Adj u m) (h2 : D.Adj m v) : Relation.ReflTransGen D.Adj u v :=
  (Relation.ReflTransGen.single h1).tail h2

private lemma reflTransGen_of_three {V : Type*} {D : Digraph V} {u m₁ m₂ v : V}
    (h1 : D.Adj u m₁) (h2 : D.Adj m₁ m₂) (h3 : D.Adj m₂ v) :
    Relation.ReflTransGen D.Adj u v :=
  ((Relation.ReflTransGen.single h1).tail h2).tail h3

/-- First weakly symmetric non-symmetric directed graph on `Fin 4`: the directed 4-cycle
`0 → 1 → 2 → 3 → 0`. -/
def exampleFiveOneGraphOne : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)

/-- Definitional unfolding of `exampleFiveOneGraphOne`. -/
lemma exampleFiveOneGraphOne_def :
    exampleFiveOneGraphOne =
      ⟨fun i j : Fin 4 ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0)⟩ :=
  rfl

/-- Adjacency characterization for `exampleFiveOneGraphOne`. -/
@[simp, grind =]
theorem exampleFiveOneGraphOne_adj (i j : Fin 4) :
    exampleFiveOneGraphOne.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) :=
  Iff.rfl

private lemma graphOne_adj {u v : Fin 4}
    (h : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) :
    exampleFiveOneGraphOne.Adj u v :=
  (exampleFiveOneGraphOne_adj u v).mpr h

/-- The directed 4-cycle `exampleFiveOneGraphOne` is weakly symmetric. -/
theorem exampleFiveOneGraphOne_isWeaklySymmetric :
    exampleFiveOneGraphOne.IsWeaklySymmetric := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp only [exampleFiveOneGraphOne_adj] at huv
  all_goals try exact absurd huv (by decide)
  · exact reflTransGen_of_three (m₁ := 1) (m₂ := 2)
      (graphOne_adj (by decide)) (graphOne_adj (by decide)) (graphOne_adj (by decide))
  · exact reflTransGen_of_three (m₁ := 2) (m₂ := 3)
      (graphOne_adj (by decide)) (graphOne_adj (by decide)) (graphOne_adj (by decide))
  · exact reflTransGen_of_three (m₁ := 3) (m₂ := 0)
      (graphOne_adj (by decide)) (graphOne_adj (by decide)) (graphOne_adj (by decide))
  · exact reflTransGen_of_three (m₁ := 0) (m₂ := 1)
      (graphOne_adj (by decide)) (graphOne_adj (by decide)) (graphOne_adj (by decide))

/-- The directed 4-cycle `exampleFiveOneGraphOne` is not symmetric (`0 → 1` has no reverse arc
`1 → 0`). -/
theorem not_isSymmetric_exampleFiveOneGraphOne :
    ¬ exampleFiveOneGraphOne.IsSymmetric := by
  intro h
  have h10 : exampleFiveOneGraphOne.Adj 1 0 := h (graphOne_adj (by decide))
  rw [exampleFiveOneGraphOne_adj] at h10
  exact absurd h10 (by decide)

/-- Second weakly symmetric non-symmetric directed graph on `Fin 5`: two directed 3-cycles
`0 → 1 → 4 → 0` and `4 → 3 → 2 → 4` sharing vertex `4`. -/
def exampleFiveOneGraphTwo : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 0)

/-- Definitional unfolding of `exampleFiveOneGraphTwo`. -/
lemma exampleFiveOneGraphTwo_def :
    exampleFiveOneGraphTwo =
      ⟨fun i j : Fin 5 ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
          (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 0)⟩ :=
  rfl

/-- Adjacency characterization for `exampleFiveOneGraphTwo`. -/
@[simp, grind =]
theorem exampleFiveOneGraphTwo_adj (i j : Fin 5) :
    exampleFiveOneGraphTwo.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
        (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 0) :=
  Iff.rfl

private lemma graphTwo_adj {u v : Fin 5}
    (h : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 0)) :
    exampleFiveOneGraphTwo.Adj u v :=
  (exampleFiveOneGraphTwo_adj u v).mpr h

/-- The 5-vertex two-triangle digraph `exampleFiveOneGraphTwo` is weakly symmetric. -/
theorem exampleFiveOneGraphTwo_isWeaklySymmetric :
    exampleFiveOneGraphTwo.IsWeaklySymmetric := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp only [exampleFiveOneGraphTwo_adj] at huv
  all_goals try exact absurd huv (by decide)
  · exact reflTransGen_of_two (m := 1) (graphTwo_adj (by decide)) (graphTwo_adj (by decide))
  · exact reflTransGen_of_two (m := 4) (graphTwo_adj (by decide)) (graphTwo_adj (by decide))
  · exact reflTransGen_of_two (m := 4) (graphTwo_adj (by decide)) (graphTwo_adj (by decide))
  · exact reflTransGen_of_two (m := 2) (graphTwo_adj (by decide)) (graphTwo_adj (by decide))
  · exact reflTransGen_of_two (m := 0) (graphTwo_adj (by decide)) (graphTwo_adj (by decide))
  · exact reflTransGen_of_two (m := 3) (graphTwo_adj (by decide)) (graphTwo_adj (by decide))

/-- The 5-vertex two-triangle digraph `exampleFiveOneGraphTwo` is not symmetric (`0 → 1` has no
reverse arc `1 → 0`). -/
theorem not_isSymmetric_exampleFiveOneGraphTwo :
    ¬ exampleFiveOneGraphTwo.IsSymmetric := by
  intro h
  have h10 : exampleFiveOneGraphTwo.Adj 1 0 := h (graphTwo_adj (by decide))
  rw [exampleFiveOneGraphTwo_adj] at h10
  exact absurd h10 (by decide)

/-- Third weakly symmetric non-symmetric directed graph on `Fin 6`: the closed walk
`0 → 5 → 1 → 2 → 5 → 3 → 4 → 5 → 0` through the central hub vertex `5`. -/
def exampleFiveOneGraphThree : Digraph (Fin 6) where
  Adj i j :=
    (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 5) ∨
      (i = 5 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 0)

/-- Definitional unfolding of `exampleFiveOneGraphThree`. -/
lemma exampleFiveOneGraphThree_def :
    exampleFiveOneGraphThree =
      ⟨fun i j : Fin 6 ↦
        (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 5) ∨
          (i = 5 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 0)⟩ :=
  rfl

/-- Adjacency characterization for `exampleFiveOneGraphThree`. -/
@[simp, grind =]
theorem exampleFiveOneGraphThree_adj (i j : Fin 6) :
    exampleFiveOneGraphThree.Adj i j ↔
      (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 5) ∨
        (i = 5 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 0) :=
  Iff.rfl

private lemma graphThree_adj {u v : Fin 6}
    (h : (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 5) ∨
      (u = 5 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 0)) :
    exampleFiveOneGraphThree.Adj u v :=
  (exampleFiveOneGraphThree_adj u v).mpr h

/-- The 6-vertex flower digraph `exampleFiveOneGraphThree` is weakly symmetric. -/
theorem exampleFiveOneGraphThree_isWeaklySymmetric :
    exampleFiveOneGraphThree.IsWeaklySymmetric := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp only [exampleFiveOneGraphThree_adj] at huv
  all_goals try exact absurd huv (by decide)
  · exact .single (graphThree_adj (by decide))
  · exact reflTransGen_of_two (m := 2) (graphThree_adj (by decide)) (graphThree_adj (by decide))
  · exact reflTransGen_of_two (m := 5) (graphThree_adj (by decide)) (graphThree_adj (by decide))
  · exact reflTransGen_of_two (m := 4) (graphThree_adj (by decide)) (graphThree_adj (by decide))
  · exact reflTransGen_of_two (m := 5) (graphThree_adj (by decide)) (graphThree_adj (by decide))
  · exact .single (graphThree_adj (by decide))
  · exact reflTransGen_of_two (m := 1) (graphThree_adj (by decide)) (graphThree_adj (by decide))
  · exact reflTransGen_of_two (m := 3) (graphThree_adj (by decide)) (graphThree_adj (by decide))

/-- The 6-vertex flower digraph `exampleFiveOneGraphThree` is not symmetric (`5 → 1` has no
reverse arc `1 → 5`). -/
theorem not_isSymmetric_exampleFiveOneGraphThree :
    ¬ exampleFiveOneGraphThree.IsSymmetric := by
  intro h
  have h15 : exampleFiveOneGraphThree.Adj 1 5 := h (graphThree_adj (by decide))
  rw [exampleFiveOneGraphThree_adj] at h15
  exact absurd h15 (by decide)

/-- Cyclic shift linear operator on `Fin 4 → ℝ` sending `e₀ ↦ e₁ ↦ e₂ ↦ e₃ ↦ e₀`. -/
def minimalCycleWitnessOp : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 3, x 0, x 1, x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- Definitional unfolding of `minimalCycleWitnessOp`. -/
lemma minimalCycleWitnessOp_def :
    minimalCycleWitnessOp =
      { toFun := fun x : Fin 4 → ℝ ↦ ![x 3, x 0, x 1, x 2]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } :=
  rfl

/-- Pointwise evaluation of `minimalCycleWitnessOp`. -/
@[simp, grind =]
theorem minimalCycleWitnessOp_apply (x : Fin 4 → ℝ) :
    minimalCycleWitnessOp x = ![x 3, x 0, x 1, x 2] :=
  rfl

/-- Basis evaluation of `minimalCycleWitnessOp` on `Pi.basisFun ℝ (Fin 4)`. -/
theorem minimalCycleWitnessOp_basis_spec :
    let b := Pi.basisFun ℝ (Fin 4)
    minimalCycleWitnessOp (b 0) = b 1 ∧
      minimalCycleWitnessOp (b 1) = b 2 ∧
      minimalCycleWitnessOp (b 2) = b 3 ∧
      minimalCycleWitnessOp (b 3) = b 0 := by
  intro b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;> simp [b]

/-- The 4-dimensional real space `Fin 4 → ℝ` is minimal relative to `minimalCycleWitnessOp` and
`Pi.basisFun ℝ (Fin 4)`. -/
theorem minimalCycleWitness_isMinimal :
    IsMinimal minimalCycleWitnessOp (Pi.basisFun ℝ (Fin 4)) := by
  let b := Pi.basisFun ℝ (Fin 4)
  rw [isMinimal_iff_forall_set]
  intro S hS
  by_cases hne : S.Nonempty
  · right
    obtain ⟨i₀, hi₀⟩ := hne
    have step : ∀ i : Fin 4, i ∈ S →
        (⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ∈ S := by
      intro i hi
      have hmem : minimalCycleWitnessOp (b i) ∈ Submodule.span ℝ (b '' S) := hS i hi
      have heq : minimalCycleWitnessOp (b i) =
          b ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩ := by
        ext k
        fin_cases i <;> fin_cases k <;> simp [b]
      rw [heq] at hmem
      by_contra hnot
      exact b.linearIndependent.notMem_span_image hnot hmem
    have h0 : (0 : Fin 4) ∈ S := by
      fin_cases i₀
      · exact hi₀
      · exact step 3 (step 2 (step 1 hi₀))
      · exact step 3 (step 2 hi₀)
      · exact step 3 hi₀
    have h1 : (1 : Fin 4) ∈ S := step 0 h0
    have h2 : (2 : Fin 4) ∈ S := step 1 h1
    have h3 : (3 : Fin 4) ∈ S := step 2 h2
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- Canonical digraph isomorphism between `associatedDigraph 0 minimalCycleWitnessOp
(Pi.basisFun ℝ (Fin 4))` and `exampleFiveOneGraphOne`. -/
def minimalCycleWitness_associatedDigraph_iso :
    (associatedDigraph (0 : BilinForm ℝ (Fin 4 → ℝ)) minimalCycleWitnessOp
      (Pi.basisFun ℝ (Fin 4))).Iso exampleFiveOneGraphOne where
  toEquiv := Equiv.refl (Fin 4)
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [associatedDigraph_adj, minimalCycleWitnessOp_apply, exampleFiveOneGraphOne_adj]

/-- The associated digraph of `minimalCycleWitnessOp` over `B = 0` is weakly symmetric. -/
theorem minimalCycleWitness_associatedDigraph_isWeaklySymmetric :
    (associatedDigraph (0 : BilinForm ℝ (Fin 4 → ℝ)) minimalCycleWitnessOp
      (Pi.basisFun ℝ (Fin 4))).IsWeaklySymmetric :=
  isWeaklySymmetric_associatedDigraph_of_isMinimal
    0 minimalCycleWitnessOp (Pi.basisFun ℝ (Fin 4)) minimalCycleWitness_isMinimal

/-- The associated digraph of `minimalCycleWitnessOp` over `B = 0` is not symmetric. -/
theorem not_isSymmetric_minimalCycleWitness_associatedDigraph :
    ¬ (associatedDigraph (0 : BilinForm ℝ (Fin 4 → ℝ)) minimalCycleWitnessOp
      (Pi.basisFun ℝ (Fin 4))).IsSymmetric := by
  intro hsymm
  have h01 :
      (associatedDigraph (0 : BilinForm ℝ (Fin 4 → ℝ)) minimalCycleWitnessOp
        (Pi.basisFun ℝ (Fin 4))).Adj 0 1 :=
    (minimalCycleWitness_associatedDigraph_iso.map_rel_iff (a := 0) (b := 1)).mp
      (graphOne_adj (by decide))
  have h10 :=
    (minimalCycleWitness_associatedDigraph_iso.map_rel_iff (a := 1) (b := 0)).mpr (hsymm h01)
  rw [exampleFiveOneGraphOne_adj] at h10
  exact absurd h10 (by decide)

end Examples

/-! ### 5. Four-Dimensional Counterexample to the Converse -/

section Counterexample

/-- Standard basis `{e₁, e₂, e₃, e₄}` of `Fin 4 → ℝ` (0-indexed as `0, 1, 2, 3`). -/
noncomputable def remarkFiveTwoBasis : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  Pi.basisFun ℝ (Fin 4)

/-- Definitional unfolding of `remarkFiveTwoBasis`. -/
lemma remarkFiveTwoBasis_def :
    remarkFiveTwoBasis = Pi.basisFun ℝ (Fin 4) :=
  rfl

/-- Basis vector evaluation of `remarkFiveTwoBasis`. -/
@[simp]
theorem remarkFiveTwoBasis_apply (i : Fin 4) :
    remarkFiveTwoBasis i = Pi.basisFun ℝ (Fin 4) i :=
  rfl

/-- Coordinate representation of `remarkFiveTwoBasis`. -/
@[simp]
theorem remarkFiveTwoBasis_repr (x : Fin 4 → ℝ) (i : Fin 4) :
    remarkFiveTwoBasis.repr x i = x i :=
  rfl

/-- Bilinear form on `Fin 4 → ℝ` defined by
`⟨e₁, e₂⟩ = ⟨e₂, e₃⟩ = ⟨e₃, e₄⟩ = ⟨e₄, e₁⟩ = 1` and `0` on all other basis pairs. -/
def remarkFiveTwoBilin : BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y : Fin 4 → ℝ ↦ x 0 * y 1 + x 1 * y 2 + x 2 * y 3 + x 3 * y 0)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `remarkFiveTwoBilin`. -/
lemma remarkFiveTwoBilin_def :
    remarkFiveTwoBilin =
      LinearMap.mk₂ ℝ
        (fun x y : Fin 4 → ℝ ↦ x 0 * y 1 + x 1 * y 2 + x 2 * y 3 + x 3 * y 0)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation of `remarkFiveTwoBilin`. -/
@[simp, grind =]
theorem remarkFiveTwoBilin_apply (x y : Fin 4 → ℝ) :
    remarkFiveTwoBilin x y = x 0 * y 1 + x 1 * y 2 + x 2 * y 3 + x 3 * y 0 :=
  rfl

/-- Verification of `remarkFiveTwoBilin` on `remarkFiveTwoBasis`. -/
theorem remarkFiveTwo_basis_spec :
    remarkFiveTwoBilin (remarkFiveTwoBasis 0) (remarkFiveTwoBasis 1) = 1 ∧
      remarkFiveTwoBilin (remarkFiveTwoBasis 1) (remarkFiveTwoBasis 2) = 1 ∧
      remarkFiveTwoBilin (remarkFiveTwoBasis 2) (remarkFiveTwoBasis 3) = 1 ∧
      remarkFiveTwoBilin (remarkFiveTwoBasis 3) (remarkFiveTwoBasis 0) = 1 ∧
      (∀ i j : Fin 4,
        (i, j) ≠ (0, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 3) → (i, j) ≠ (3, 0) →
        remarkFiveTwoBilin (remarkFiveTwoBasis i) (remarkFiveTwoBasis j) = 0) := by
  refine ⟨by simp, by simp, by simp, by simp, fun i j h1 h2 h3 h4 ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Exact 12-arc adjacency characterization (4 bidirected edges plus 4 self-loops) for the
associated digraph of `LinearMap.id` on `(Fin 4 → ℝ, remarkFiveTwoBilin)` relative to
`remarkFiveTwoBasis`. -/
theorem remarkFiveTwo_id_associatedDigraph_adj (i j : Fin 4) :
    (associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) remarkFiveTwoBasis).Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
        (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨
        (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
        (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;>
    simp [associatedDigraph_adj, remarkFiveTwoBilin_apply,
      remarkFiveTwoBasis_apply, remarkFiveTwoBasis_repr]

/-- Total directed arc count (`12`) for the associated digraph of `LinearMap.id` on
`(Fin 4 → ℝ, remarkFiveTwoBilin)` relative to `remarkFiveTwoBasis`. -/
theorem remarkFiveTwo_id_associatedDigraph_arcCount :
    (associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) remarkFiveTwoBasis).arcCount = 12 := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          (associatedDigraph remarkFiveTwoBilin
            (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
            remarkFiveTwoBasis).Adj p.1 p.2) =
        Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
          (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) ∨
            (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
            (p.1 = 2 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 2) ∨
            (p.1 = 3 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 3) ∨
            (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 1) ∨
            (p.1 = 2 ∧ p.2 = 2) ∨ (p.1 = 3 ∧ p.2 = 3) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact remarkFiveTwo_id_associatedDigraph_adj p.1 p.2
  rw [hfilter]
  decide

/-- The 4-dimensional real space `Fin 4 → ℝ` is not minimal relative to `LinearMap.id` and
`remarkFiveTwoBasis`, witnessed by the proper nontrivial invariant subspace `span {e₁}`. -/
theorem not_isMinimal_remarkFiveTwo_id :
    ¬ IsMinimal (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) remarkFiveTwoBasis := by
  rw [isMinimal_iff_forall_set]
  push Not
  refine ⟨{0}, fun i hi ↦ ?_, ⟨0, Set.mem_singleton 0⟩, ?_⟩
  · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · intro huniv
    have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := huniv.symm ▸ Set.mem_univ (1 : Fin 4)
    exact absurd h1 (by decide)

/-- The associated digraph of `LinearMap.id` on `(Fin 4 → ℝ, remarkFiveTwoBilin)` relative to
`remarkFiveTwoBasis` is weakly symmetric, weakly connected, and strongly connected. -/
theorem remarkFiveTwo_id_associatedDigraph_weaklySymmetric_and_connected :
    (associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      remarkFiveTwoBasis).IsWeaklySymmetric ∧
    (associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      remarkFiveTwoBasis).toSimpleGraphInclusive.Connected ∧
    (associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      remarkFiveTwoBasis).IsStronglyConnected := by
  let D :=
    associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) remarkFiveTwoBasis
  have hsymm : D.IsSymmetric := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [D]
  have hw : D.IsWeaklySymmetric := hsymm.isWeaklySymmetric
  have h01 : D.toWCC 0 = D.toWCC 1 :=
    Digraph.toWCC_eq_of_adj ((remarkFiveTwo_id_associatedDigraph_adj 0 1).mpr (by decide))
  have h12 : D.toWCC 1 = D.toWCC 2 :=
    Digraph.toWCC_eq_of_adj ((remarkFiveTwo_id_associatedDigraph_adj 1 2).mpr (by decide))
  have h23 : D.toWCC 2 = D.toWCC 3 :=
    Digraph.toWCC_eq_of_adj ((remarkFiveTwo_id_associatedDigraph_adj 2 3).mpr (by decide))
  have hw0 : ∀ v : Fin 4, D.toWCC 0 = D.toWCC v := by
    intro v
    fin_cases v
    · rfl
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
  have hpre : D.toSimpleGraphInclusive.Preconnected := fun u v ↦
    Digraph.toWCC_eq_iff_reachable.mp ((hw0 u).symm.trans (hw0 v))
  exact ⟨hw, SimpleGraph.Connected.mk hpre, hw.isStronglyConnected_of_preconnected hpre⟩

/-- Combined counterexample showing that weak symmetry, weak connectivity, and strong
connectivity of `associatedDigraph B f b` do not imply `IsMinimal f b`. -/
theorem remarkFiveTwo_counterexample :
    (associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      remarkFiveTwoBasis).IsWeaklySymmetric ∧
    (associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      remarkFiveTwoBasis).toSimpleGraphInclusive.Connected ∧
    (associatedDigraph remarkFiveTwoBilin
      (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
      remarkFiveTwoBasis).IsStronglyConnected ∧
    ¬ IsMinimal (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) remarkFiveTwoBasis :=
  ⟨remarkFiveTwo_id_associatedDigraph_weaklySymmetric_and_connected.1,
    remarkFiveTwo_id_associatedDigraph_weaklySymmetric_and_connected.2.1,
    remarkFiveTwo_id_associatedDigraph_weaklySymmetric_and_connected.2.2,
    not_isMinimal_remarkFiveTwo_id⟩

end Counterexample

end Papers.arxiv_2401_12916
