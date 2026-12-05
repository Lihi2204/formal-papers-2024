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

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2401_12916.AssociatedGraph

/-!
# F-Decomposable and F-Indecomposable Pre-Euclidean Decompositions

This module formalizes the decomposition theory for linear operators on arbitrary-dimensional
pre-euclidean spaces `(V, B)` relative to a basis `b : Module.Basis I F V` from
`arXiv:2401.12916v1`:

1. **F-decomposability and f-indecomposability**:
   `IsFDecomposable B f b` (`V` splits as a nontrivial orthogonal direct sum `U₁ ⊥ U₂` of
   `f`-invariant subspaces admitting inherited bases from `b`), `IsFIndecomposable B f b`
   (`¬ IsFDecomposable B f b`), and the cut-partition equivalence
   `isFDecomposable_iff_exists_partition`.
2. **Connectivity characterization and component indecomposability**:
   `associatedDigraph_preconnected_iff_isFIndecomposable` (unconditional over arbitrary index
   types `I`), `associatedDigraph_connected_iff_isFIndecomposable` (under `[Nonempty I]`),
   `associatedDigraph_connected_iff_isFIndecomposable_of_nontrivial` (under `[Nontrivial V]`),
   `associatedDigraphSet_preconnected_iff_isFIndecomposable`, and
   `componentSubspace_isFIndecomposable`.
3. **Pre-euclidean operator decomposition**:
   `componentOperator_apply_of_mem_iSup_ne`, `hasFiniteSupport_componentOperator`,
   `preEuclidean_operator_decomposition` (at arbitrary dimension without finiteness hypotheses),
   and `preEuclidean_operator_decomposition_fintype`.
4. **Concrete examples**:
   f-indecomposability of the first 5-dimensional real example (`exampleOne_isFIndecomposable`),
   a 5-dimensional complex f-decomposable example (`exampleThree*`), a 4-dimensional real
   f-decomposable example with two f-indecomposable components (`exampleFour*`), and a
   6-dimensional arbitrary-field example decomposing into three indecomposable components
   (`exampleFive*`).

## Main declarations

- `IsFDecomposable`, `isFDecomposable_def`, `isFDecomposable_iff`, `IsFIndecomposable`,
  `isFIndecomposable_def`, `isFIndecomposable_iff`, `isFDecomposable_iff_exists_partition`
- `associatedDigraph_preconnected_iff_isFIndecomposable`,
  `associatedDigraph_connected_iff_isFIndecomposable`,
  `associatedDigraph_connected_iff_isFIndecomposable_of_nontrivial`,
  `associatedDigraphSet_preconnected_iff_isFIndecomposable`,
  `componentSubspace_isFIndecomposable`
- `componentOperator_apply_of_mem_iSup_ne`, `hasFiniteSupport_componentOperator`,
  `preEuclidean_operator_decomposition`, `preEuclidean_operator_decomposition_fintype`
- `exampleOne_isFIndecomposable`
- `exampleThreeBasis`, `exampleThreeBilin`, `exampleThreeOp`, `exampleThree_basis_spec`,
  `exampleThree_associatedDigraph_adj`, `exampleThree_orthogonalDirectSum`,
  `exampleThree_isFDecomposable`
- `exampleFourBasis`, `exampleFourBilin`, `exampleFourOp`, `exampleFour_basis_spec`,
  `exampleFour_associatedDigraph_adj`, `exampleFour_orthogonalDirectSum`,
  `exampleFour_isFDecomposable`, `exampleFour_components_isFIndecomposable`
- `exampleFiveBasis`, `exampleFiveBilin`, `exampleFiveOp`, `exampleFiveCompOp`,
  `exampleFive_basis_spec`, `exampleFive_op_sum`, `exampleFive_sum_compOp`,
  `exampleFive_associatedDigraph_adj`, `exampleFive_orthogonalDirectSum`,
  `exampleFive_components_isFIndecomposable`, `exampleFive_isFDecomposable`

## Source correspondence

- `main.tex` (`arXiv:2401.12916v1`, Section 3 `\label{Sect2}`):
  - Definition 3.3: `IsFDecomposable`, `IsFIndecomposable`,
    `isFDecomposable_iff_exists_partition`.
  - Example 3.3: `exampleOne_isFIndecomposable`.
  - Example 3.4 and TikZ `\label{GRAPH1B}`: `exampleThreeBasis`, `exampleThreeBilin`,
    `exampleThreeOp`, `exampleThree_basis_spec`, `exampleThree_associatedDigraph_adj`,
    `exampleThree_orthogonalDirectSum`, `exampleThree_isFDecomposable`.
  - Theorem `\ref{f-ind}`: `associatedDigraph_preconnected_iff_isFIndecomposable`,
    `associatedDigraph_connected_iff_isFIndecomposable`,
    `associatedDigraph_connected_iff_isFIndecomposable_of_nontrivial`,
    `associatedDigraphSet_preconnected_iff_isFIndecomposable`.
  - Corollary `\ref{f-inde}`: `componentSubspace_isFIndecomposable`.
  - Example 3.5 and TikZ `\label{GRAPH2}`: `exampleFourBasis`, `exampleFourBilin`,
    `exampleFourOp`, `exampleFour_basis_spec`, `exampleFour_associatedDigraph_adj`,
    `exampleFour_orthogonalDirectSum`, `exampleFour_isFDecomposable`,
    `exampleFour_components_isFIndecomposable`.
  - Theorem `\ref{f-indecomposable}`: `componentOperator_apply_of_mem_iSup_ne`,
    `hasFiniteSupport_componentOperator`, `preEuclidean_operator_decomposition`,
    `preEuclidean_operator_decomposition_fintype`.
  - Example 3.6 and TikZ `\label{GRAPH1C}`: `exampleFiveBasis`, `exampleFiveBilin`,
    `exampleFiveOp`, `exampleFiveCompOp`, `exampleFive_basis_spec`, `exampleFive_op_sum`,
    `exampleFive_sum_compOp`, `exampleFive_associatedDigraph_adj`,
    `exampleFive_orthogonalDirectSum`, `exampleFive_components_isFIndecomposable`,
    `exampleFive_isFDecomposable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_12916

open LinearMap (BilinForm)
open Module Submodule

/-! ### 1. F-Decomposability and Partition Characterization -/

section Decomposability

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A pre-euclidean space `(V, B)` with basis `b : Module.Basis I F V` is `f`-decomposable if `V`
splits as an orthogonal direct sum `U₁ ⊥ U₂` of two nonzero `f`-invariant linear subspaces each
admitting an inherited basis from `b`. -/
def IsFDecomposable (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) : Prop :=
  ∃ U₁ U₂ : Submodule F V,
    IsOrthogonalDirectSum B (fun q : Bool ↦ cond q U₁ U₂) ∧
      U₁ ≠ ⊥ ∧ U₂ ≠ ⊥ ∧
      HasInheritedBasis U₁ b ∧ HasInheritedBasis U₂ b ∧
      (∀ x ∈ U₁, f x ∈ U₁) ∧ (∀ x ∈ U₂, f x ∈ U₂)

/-- Definitional unfolding of `IsFDecomposable`. -/
lemma isFDecomposable_def (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    IsFDecomposable B f b =
      (∃ U₁ U₂ : Submodule F V,
        IsOrthogonalDirectSum B (fun q : Bool ↦ cond q U₁ U₂) ∧
          U₁ ≠ ⊥ ∧ U₂ ≠ ⊥ ∧
          HasInheritedBasis U₁ b ∧ HasInheritedBasis U₂ b ∧
          (∀ x ∈ U₁, f x ∈ U₁) ∧ (∀ x ∈ U₂, f x ∈ U₂)) :=
  rfl

/-- Characterization of `IsFDecomposable`. -/
@[simp, grind =]
theorem isFDecomposable_iff (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    IsFDecomposable B f b ↔
      ∃ U₁ U₂ : Submodule F V,
        IsOrthogonalDirectSum B (fun q : Bool ↦ cond q U₁ U₂) ∧
          U₁ ≠ ⊥ ∧ U₂ ≠ ⊥ ∧
          HasInheritedBasis U₁ b ∧ HasInheritedBasis U₂ b ∧
          (∀ x ∈ U₁, f x ∈ U₁) ∧ (∀ x ∈ U₂, f x ∈ U₂) :=
  Iff.rfl

/-- A pre-euclidean space `(V, B)` with basis `b : Module.Basis I F V` is `f`-indecomposable if
it is not `f`-decomposable. -/
def IsFIndecomposable (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) : Prop :=
  ¬ IsFDecomposable B f b

/-- Definitional unfolding of `IsFIndecomposable`. -/
lemma isFIndecomposable_def (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    IsFIndecomposable B f b = ¬ IsFDecomposable B f b :=
  rfl

/-- Characterization of `IsFIndecomposable`. -/
@[simp, grind =]
theorem isFIndecomposable_iff (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    IsFIndecomposable B f b ↔ ¬ IsFDecomposable B f b :=
  Iff.rfl

private lemma repr_eq_zero_of_mem_span_image {I : Type*} (b : Module.Basis I F V) {S : Set I}
    {x : V} (hx : x ∈ Submodule.span F (b '' S)) {j : I} (hj : j ∉ S) :
    b.repr x j = 0 := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, hi, rfl⟩
    rw [b.repr_self, Finsupp.single_apply, ite_eq_right]
    intro hij
    exact False.elim (hj (hij ▸ hi))
  | zero => simp
  | add x y hx hy ihx ihy => simp [ihx, ihy]
  | smul c x hx ih => simp [ih]

private lemma span_image_fInvariant_of_no_adj {B : BilinForm F V} {f : V →ₗ[F] V} {I : Type*}
    (b : Module.Basis I F V) {S₁ S₂ : Set I} (huniv : S₁ ∪ S₂ = Set.univ)
    (hno : ∀ i ∈ S₁, ∀ j ∈ S₂, ¬ (associatedDigraph B f b).Adj i j) :
    ∀ x ∈ Submodule.span F (b '' S₁), f x ∈ Submodule.span F (b '' S₁) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, hi, rfl⟩
    have hsum :
        ∑ j ∈ (b.repr (f (b i))).support, b.repr (f (b i)) j • b j = f (b i) := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
        b.linearCombination_repr (f (b i))
    rw [← hsum]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hj_ne : b.repr (f (b i)) j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hjS₁ : j ∈ S₁ := by
      by_contra hjnot
      have hjS₂ : j ∈ S₂ :=
        (Set.mem_union j S₁ S₂).mp (huniv ▸ Set.mem_univ j) |>.resolve_left hjnot
      exact hno i hi j hjS₂ ((associatedDigraph_adj B f b i j).mpr (.inr (.inr hj_ne)))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjS₁, rfl⟩)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ih

/-- `IsFDecomposable B f b` holds if and only if the basis index type `I` admits a nonempty
disjoint partition `S₁ ∪ S₂ = Set.univ` with no arcs in `associatedDigraph B f b` crossing
between `S₁` and `S₂` in either direction. -/
theorem isFDecomposable_iff_exists_partition (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    IsFDecomposable B f b ↔
      ∃ S₁ S₂ : Set I, S₁.Nonempty ∧ S₂.Nonempty ∧ S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
        ∀ i ∈ S₁, ∀ j ∈ S₂,
          ¬ (associatedDigraph B f b).Adj i j ∧ ¬ (associatedDigraph B f b).Adj j i := by
  classical
  constructor
  · rintro ⟨U₁, U₂, hsum, hU₁_ne, hU₂_ne, ⟨S₁, hU₁⟩, ⟨S₂, hU₂⟩, hf₁, hf₂⟩
    have hS₁ : S₁.Nonempty := (ne_bot_iff_nonempty_of_eq_span b hU₁).mp hU₁_ne
    have hS₂ : S₂.Nonempty := (ne_bot_iff_nonempty_of_eq_span b hU₂).mp hU₂_ne
    rcases (isOrthogonalDirectSum_cond_iff B U₁ U₂).mp hsum with
      ⟨hcompl, hortho₁₂, hortho₂₁⟩
    rcases partition_of_isCompl_hasInheritedBasis b hcompl hU₁ hU₂ with ⟨huniv, hdisj⟩
    refine ⟨S₁, S₂, hS₁, hS₂, huniv, hdisj, fun i hi j hj ↦ ?_⟩
    have hbi : b i ∈ U₁ := hU₁ ▸ Submodule.subset_span ⟨i, hi, rfl⟩
    have hbj : b j ∈ U₂ := hU₂ ▸ Submodule.subset_span ⟨j, hj, rfl⟩
    have hBij : B (b i) (b j) = 0 :=
      (areOrthoSubspaces_iff_forall B U₁ U₂).mp hortho₁₂ (b i) hbi (b j) hbj
    have hBji : B (b j) (b i) = 0 :=
      (areOrthoSubspaces_iff_forall B U₂ U₁).mp hortho₂₁ (b j) hbj (b i) hbi
    have hfi : f (b i) ∈ Submodule.span F (b '' S₁) := hU₁ ▸ hf₁ (b i) hbi
    have hfj : f (b j) ∈ Submodule.span F (b '' S₂) := hU₂ ▸ hf₂ (b j) hbj
    have hfij : b.repr (f (b i)) j = 0 :=
      repr_eq_zero_of_mem_span_image b hfi (Set.disjoint_right.mp hdisj hj)
    have hfji : b.repr (f (b j)) i = 0 :=
      repr_eq_zero_of_mem_span_image b hfj (Set.disjoint_left.mp hdisj hi)
    refine ⟨?_, ?_⟩
    · rw [associatedDigraph_adj]
      tauto
    · rw [associatedDigraph_adj]
      tauto
  · rintro ⟨S₁, S₂, hS₁, hS₂, huniv, hdisj, hnoadj⟩
    refine ⟨Submodule.span F (b '' S₁), Submodule.span F (b '' S₂), ?_,
      (span_image_ne_bot_iff b S₁).mpr hS₁, (span_image_ne_bot_iff b S₂).mpr hS₂,
      ⟨S₁, rfl⟩, ⟨S₂, rfl⟩, ?_, ?_⟩
    · let p : I → Bool := fun i ↦ decide (i ∈ S₁)
      have hpart :
          (fun q : Bool ↦ Submodule.span F (b '' {i | p i = q})) =
            (fun q : Bool ↦ cond q (Submodule.span F (b '' S₁)) (Submodule.span F (b '' S₂))) := by
        funext q
        cases q
        · simp only [Bool.cond_false]
          refine congrArg (fun S : Set I ↦ Submodule.span F (b '' S)) ?_
          ext i
          simp only [Set.mem_ofPred_eq, p, decide_eq_false_iff_not]
          exact ⟨fun hi ↦ (Set.mem_union i S₁ S₂).mp (huniv ▸ Set.mem_univ i) |>.resolve_left hi,
            fun hi ↦ Set.disjoint_right.mp hdisj hi⟩
        · simp only [Bool.cond_true]
          refine congrArg (fun S : Set I ↦ Submodule.span F (b '' S)) ?_
          ext i
          simp [p]
      rw [isOrthogonalDirectSum_iff, ← hpart]
      refine BilinForm.isOrthogonalDirectSum_span_partition B b p fun i j hij ↦ ?_
      by_cases hi : i ∈ S₁
      · have hj : j ∈ S₂ := by
          have hjnot : j ∉ S₁ := fun hj1 ↦ hij (by simp [p, hi, hj1])
          exact (Set.mem_union j S₁ S₂).mp (huniv ▸ Set.mem_univ j) |>.resolve_left hjnot
        have hnot := (hnoadj i hi j hj).1
        rw [associatedDigraph_adj] at hnot
        tauto
      · have hi2 : i ∈ S₂ :=
          (Set.mem_union i S₁ S₂).mp (huniv ▸ Set.mem_univ i) |>.resolve_left hi
        have hj1 : j ∈ S₁ := by
          by_contra hjnot
          exact hij (by simp [p, hi, hjnot])
        have hnot := (hnoadj j hj1 i hi2).2
        rw [associatedDigraph_adj] at hnot
        tauto
    · exact span_image_fInvariant_of_no_adj b huniv fun i hi j hj ↦ (hnoadj i hi j hj).1
    · exact span_image_fInvariant_of_no_adj b (Set.union_comm S₁ S₂ ▸ huniv)
        fun j hj i hi ↦ (hnoadj i hi j hj).2

end Decomposability

/-! ### 2. Connectivity Characterization and Component Indecomposability -/

section ConnectivityCharacterization

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A pre-euclidean space `(V, B)` with basis `b : Module.Basis I F V` is `f`-indecomposable if
and only if the inclusive underlying simple graph of `associatedDigraph B f b` is preconnected
(unconditionally over any index type `I`, including empty or infinite). -/
theorem associatedDigraph_preconnected_iff_isFIndecomposable (B : BilinForm F V)
    (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) :
    (associatedDigraph B f b).toSimpleGraphInclusive.Preconnected ↔ IsFIndecomposable B f b := by
  rw [Digraph.preconnected_iff_forall_partition, isFIndecomposable_iff,
    isFDecomposable_iff_exists_partition]
  push Not
  simp only [← or_iff_not_imp_left]

/-- Over a nonempty basis index type `[Nonempty I]`, `(V, B)` is `f`-indecomposable if and only if
the inclusive underlying simple graph of `associatedDigraph B f b` is connected. -/
theorem associatedDigraph_connected_iff_isFIndecomposable (B : BilinForm F V)
    (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) [Nonempty I] :
    (associatedDigraph B f b).toSimpleGraphInclusive.Connected ↔ IsFIndecomposable B f b :=
  ⟨fun h ↦ (associatedDigraph_preconnected_iff_isFIndecomposable B f b).mp h.preconnected,
    fun h ↦ SimpleGraph.Connected.mk
      ((associatedDigraph_preconnected_iff_isFIndecomposable B f b).mpr h)⟩

/-- Over a nontrivial vector space `[Nontrivial V]`, `(V, B)` is `f`-indecomposable if and only if
the inclusive underlying simple graph of `associatedDigraph B f b` is connected. -/
theorem associatedDigraph_connected_iff_isFIndecomposable_of_nontrivial (B : BilinForm F V)
    (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) [Nontrivial V] :
    (associatedDigraph B f b).toSimpleGraphInclusive.Connected ↔ IsFIndecomposable B f b := by
  have hne : Nonempty I := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    exact hvw (b.ext_elem fun i ↦ hempty.elim i)
  exact associatedDigraph_connected_iff_isFIndecomposable B f b

/-- Equivalence between preconnectivity of `associatedDigraphSet B f b` (on `Set.range b`) and
`f`-indecomposability of `(V, B)` relative to `b`. -/
theorem associatedDigraphSet_preconnected_iff_isFIndecomposable (B : BilinForm F V)
    (f : V →ₗ[F] V) {I : Type*} (b : Module.Basis I F V) :
    (associatedDigraphSet B f b).toSimpleGraphInclusive.Preconnected ↔ IsFIndecomposable B f b :=
  (associatedDigraphIsoSet B f b).toSimpleGraphInclusive.preconnected_iff.symm.trans
    (associatedDigraph_preconnected_iff_isFIndecomposable B f b)

/-- Every weakly connected component subspace `componentSubspace B f b W` is `f`-indecomposable
with respect to its inherited basis `componentBasis B f b W`. -/
theorem componentSubspace_isFIndecomposable (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) (W : (associatedDigraph B f b).WCC) :
    IsFIndecomposable (B.restrict (componentSubspace B f b W))
      (f.restrict (componentSubspace_fInvariant B f b W)) (componentBasis B f b W) := by
  classical
  have hpre := (connected_associatedDigraph_componentOperator B f b W).preconnected
  have heq :
      (componentOperator B f b W).restrict (componentOperator_mem_of_mem B f b W) =
        f.restrict (componentSubspace_fInvariant B f b W) := by
    ext x
    exact componentOperator_apply_of_mem B f b x.2
  rw [heq] at hpre
  exact (associatedDigraph_preconnected_iff_isFIndecomposable _ _ _).mp hpre

end ConnectivityCharacterization

/-! ### 3. Pre-Euclidean Operator Decomposition Theorem -/

section OperatorDecomposition

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- On the supremum `⨆ W' ≠ W, componentSubspace B f b W'` of all complementary component
subspaces, `componentOperator B f b W` vanishes. -/
theorem componentOperator_apply_of_mem_iSup_ne (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    {W : (associatedDigraph B f b).WCC} {x : V}
    (hx : x ∈ (⨆ W' ≠ W, componentSubspace B f b W')) :
    componentOperator B f b W x = 0 :=
  BilinForm.componentEnd_apply_of_mem_iSup_ne (isInternal_componentSubspace B f b) f hx

/-- For every `x : V`, the family `W ↦ componentOperator B f b W x` has finite support. -/
theorem hasFiniteSupport_componentOperator (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC] (x : V) :
    Function.HasFiniteSupport (fun W ↦ componentOperator B f b W x) :=
  BilinForm.hasFiniteSupport_componentEnd (isInternal_componentSubspace B f b) f x

/-- **Operator Decomposition Theorem (arbitrary dimension)**: for any linear operator
`f : V →ₗ[F] V` on a pre-euclidean space `(V, B)` with basis `b : Module.Basis I F V` (over an
arbitrary index type `I` without finiteness assumptions):
1. `(V, B)` decomposes as the orthogonal direct sum
   `IsOrthogonalDirectSum B (componentSubspace B f b)` over all weakly connected components
   `W : (associatedDigraph B f b).WCC`;
2. each `componentSubspace B f b W` admits an inherited basis `componentBasis B f b W` from `b`;
3. `componentOperator B f b W` agrees with `f` on `componentSubspace B f b W`;
4. `componentOperator B f b W` maps `V` into `componentSubspace B f b W`;
5. `componentOperator B f b W` vanishes on `⨆ W' ≠ W, componentSubspace B f b W'`;
6. for each `x : V`, `W ↦ componentOperator B f b W x` has finite support and sums to `f x`;
7. each `componentSubspace B f b W` is `componentOperator B f b W`-indecomposable relative to
   `componentBasis B f b W`. -/
theorem preEuclidean_operator_decomposition (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC] :
    IsOrthogonalDirectSum B (componentSubspace B f b) ∧
      (∀ W, HasInheritedBasis (componentSubspace B f b W) b) ∧
      (∀ W, ∀ x ∈ componentSubspace B f b W, componentOperator B f b W x = f x) ∧
      (∀ W x, componentOperator B f b W x ∈ componentSubspace B f b W) ∧
      (∀ W, ∀ x ∈ (⨆ W' ≠ W, componentSubspace B f b W'), componentOperator B f b W x = 0) ∧
      (∀ x, Function.HasFiniteSupport (fun W ↦ componentOperator B f b W x) ∧
        (∑ᶠ W, componentOperator B f b W x) = f x) ∧
      (∀ W, IsFIndecomposable (B.restrict (componentSubspace B f b W))
        ((componentOperator B f b W).restrict (componentOperator_mem_of_mem B f b W))
        (componentBasis B f b W)) :=
  ⟨isOrthogonalDirectSum_componentSubspace B f b,
    componentSubspace_hasInheritedBasis B f b,
    fun W x hx ↦ componentOperator_apply_of_mem B f b (W := W) (x := x) hx,
    componentOperator_mem B f b,
    fun W x hx ↦ componentOperator_apply_of_mem_iSup_ne B f b (W := W) (x := x) hx,
    fun x ↦ ⟨hasFiniteSupport_componentOperator B f b x, finsum_componentOperator_apply B f b x⟩,
    fun W ↦ (associatedDigraph_preconnected_iff_isFIndecomposable _ _ _).mp
      (connected_associatedDigraph_componentOperator B f b W).preconnected⟩

/-- **Operator Decomposition Theorem (finite component index)**: when
`[Fintype (associatedDigraph B f b).WCC]`, `f` equals the finite sum
`∑ W, componentOperator B f b W` together with all component subspace and indecomposability
properties. -/
theorem preEuclidean_operator_decomposition_fintype (B : BilinForm F V) (f : V →ₗ[F] V)
    {I : Type*} (b : Module.Basis I F V) [DecidableEq (associatedDigraph B f b).WCC]
    [Fintype (associatedDigraph B f b).WCC] :
    IsOrthogonalDirectSum B (componentSubspace B f b) ∧
      (∀ W, HasInheritedBasis (componentSubspace B f b W) b) ∧
      (∑ W, componentOperator B f b W) = f ∧
      (∀ W, ∀ x ∈ componentSubspace B f b W, componentOperator B f b W x = f x) ∧
      (∀ W x, componentOperator B f b W x ∈ componentSubspace B f b W) ∧
      (∀ W, ∀ x ∈ (⨆ W' ≠ W, componentSubspace B f b W'), componentOperator B f b W x = 0) ∧
      (∀ W, IsFIndecomposable (B.restrict (componentSubspace B f b W))
        ((componentOperator B f b W).restrict (componentOperator_mem_of_mem B f b W))
        (componentBasis B f b W)) :=
  ⟨isOrthogonalDirectSum_componentSubspace B f b,
    componentSubspace_hasInheritedBasis B f b,
    BilinForm.sum_componentEnd_of_fintype (isInternal_componentSubspace B f b) f,
    fun W x hx ↦ componentOperator_apply_of_mem B f b (W := W) (x := x) hx,
    componentOperator_mem B f b,
    fun W x hx ↦ componentOperator_apply_of_mem_iSup_ne B f b (W := W) (x := x) hx,
    fun W ↦ (associatedDigraph_preconnected_iff_isFIndecomposable _ _ _).mp
      (connected_associatedDigraph_componentOperator B f b W).preconnected⟩

end OperatorDecomposition

/-! ### 4. Concrete Examples -/

section Examples

/-- The first 5-dimensional real pre-euclidean operator example (`exampleOne*`) is
`f`-indecomposable with respect to `exampleOneBasis`. -/
theorem exampleOne_isFIndecomposable :
    IsFIndecomposable exampleOneBilin exampleOneOp exampleOneBasis :=
  (associatedDigraph_preconnected_iff_isFIndecomposable
    exampleOneBilin exampleOneOp exampleOneBasis).mp
    exampleOne_associatedDigraph_preconnected

/-! #### 5-Dimensional Complex F-Decomposable Example -/

/-- Standard basis `{e₁, e₂, e₃, e₄, e₅}` of `Fin 5 → ℂ` (0-indexed as `0, 1, 2, 3, 4`). -/
noncomputable def exampleThreeBasis : Module.Basis (Fin 5) ℂ (Fin 5 → ℂ) :=
  Pi.basisFun ℂ (Fin 5)

/-- Definitional unfolding of `exampleThreeBasis`. -/
lemma exampleThreeBasis_def :
    exampleThreeBasis = Pi.basisFun ℂ (Fin 5) :=
  rfl

/-- Basis vector evaluation of `exampleThreeBasis`. -/
@[simp]
theorem exampleThreeBasis_apply (i : Fin 5) :
    exampleThreeBasis i = Pi.basisFun ℂ (Fin 5) i :=
  rfl

/-- Coordinate representation of `exampleThreeBasis`. -/
@[simp]
theorem exampleThreeBasis_repr (x : Fin 5 → ℂ) (i : Fin 5) :
    exampleThreeBasis.repr x i = x i :=
  rfl

/-- Bilinear form on `Fin 5 → ℂ` with `⟨e₁, e₃⟩ = 4i`, `⟨e₄, e₅⟩ = 2 - 11i`, and `0` on all
other basis pairs. -/
def exampleThreeBilin : BilinForm ℂ (Fin 5 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y : Fin 5 → ℂ ↦ 4 * Complex.I * x 0 * y 2 + (2 - 11 * Complex.I) * x 3 * y 4)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `exampleThreeBilin`. -/
lemma exampleThreeBilin_def :
    exampleThreeBilin =
      LinearMap.mk₂ ℂ
        (fun x y : Fin 5 → ℂ ↦ 4 * Complex.I * x 0 * y 2 + (2 - 11 * Complex.I) * x 3 * y 4)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation of `exampleThreeBilin`. -/
@[simp, grind =]
theorem exampleThreeBilin_apply (x y : Fin 5 → ℂ) :
    exampleThreeBilin x y = 4 * Complex.I * x 0 * y 2 + (2 - 11 * Complex.I) * x 3 * y 4 :=
  rfl

/-- Linear operator on `Fin 5 → ℂ` sending `e₁ ↦ 2e₁ - e₂`, `e₂ ↦ e₃`, and `e₃, e₄, e₅ ↦ 0`. -/
def exampleThreeOp : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 5 → ℂ) where
  toFun x := ![2 * x 0, -x 0, x 1, 0, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [mul_add, add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_left_comm]

/-- Definitional unfolding of `exampleThreeOp`. -/
lemma exampleThreeOp_def :
    exampleThreeOp =
      { toFun := fun x : Fin 5 → ℂ ↦ ![2 * x 0, -x 0, x 1, 0, 0]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add, add_comm]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] } :=
  rfl

/-- Pointwise evaluation of `exampleThreeOp`. -/
@[simp, grind =]
theorem exampleThreeOp_apply (x : Fin 5 → ℂ) :
    exampleThreeOp x = ![2 * x 0, -x 0, x 1, 0, 0] :=
  rfl

/-- Verification of `exampleThreeBilin` and `exampleThreeOp` on `exampleThreeBasis`. -/
theorem exampleThree_basis_spec :
    exampleThreeBilin (exampleThreeBasis 0) (exampleThreeBasis 2) = 4 * Complex.I ∧
      exampleThreeBilin (exampleThreeBasis 3) (exampleThreeBasis 4) = 2 - 11 * Complex.I ∧
      (∀ i j : Fin 5, (i, j) ≠ (0, 2) → (i, j) ≠ (3, 4) →
        exampleThreeBilin (exampleThreeBasis i) (exampleThreeBasis j) = 0) ∧
      exampleThreeOp (exampleThreeBasis 0) =
        (2 : ℂ) • exampleThreeBasis 0 - exampleThreeBasis 1 ∧
      exampleThreeOp (exampleThreeBasis 1) = exampleThreeBasis 2 ∧
      exampleThreeOp (exampleThreeBasis 2) = 0 ∧
      exampleThreeOp (exampleThreeBasis 3) = 0 ∧
      exampleThreeOp (exampleThreeBasis 4) = 0 := by
  refine ⟨by simp, by simp, fun i j h1 h2 ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp

/-- Exact arc characterization for the associated digraph of the 5-dimensional complex example. -/
theorem exampleThree_associatedDigraph_adj (i j : Fin 5) :
    (associatedDigraph exampleThreeBilin exampleThreeOp exampleThreeBasis).Adj i j ↔
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;>
    simp [associatedDigraph_adj, exampleThreeBilin_apply, exampleThreeOp_apply,
      exampleThreeBasis_apply, exampleThreeBasis_repr, Complex.ext_iff]

/-- Orthogonal direct-sum decomposition `V = U₁ ⊥ U₂` for the 5-dimensional complex example, where
`U₁ = span {e₁, e₂, e₃}` and `U₂ = span {e₄, e₅}`. -/
theorem exampleThree_orthogonalDirectSum :
    let U₁ : Submodule ℂ (Fin 5 → ℂ) :=
      Submodule.span ℂ (exampleThreeBasis '' ({0, 1, 2} : Set (Fin 5)))
    let U₂ : Submodule ℂ (Fin 5 → ℂ) :=
      Submodule.span ℂ (exampleThreeBasis '' ({3, 4} : Set (Fin 5)))
    IsOrthogonalDirectSum exampleThreeBilin (fun q : Bool ↦ cond q U₁ U₂) := by
  intro U₁ U₂
  let p : Fin 5 → Bool := fun i ↦ decide (i.1 < 3)
  have hpart :
      (fun q : Bool ↦ Submodule.span ℂ (exampleThreeBasis '' {i | p i = q})) =
        (fun q : Bool ↦ cond q U₁ U₂) := by
    funext q
    cases q
    · simp only [Bool.cond_false, U₂]
      refine congrArg (fun S : Set (Fin 5) ↦ Submodule.span ℂ (exampleThreeBasis '' S)) ?_
      ext i; fin_cases i <;> simp [p]
    · simp only [Bool.cond_true, U₁]
      refine congrArg (fun S : Set (Fin 5) ↦ Submodule.span ℂ (exampleThreeBasis '' S)) ?_
      ext i; fin_cases i <;> simp [p]
  rw [isOrthogonalDirectSum_iff, ← hpart]
  refine BilinForm.isOrthogonalDirectSum_span_partition exampleThreeBilin exampleThreeBasis p ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p, exampleThreeBilin_apply, exampleThreeBasis_apply]

/-- The 5-dimensional complex pre-euclidean space is `f`-decomposable with respect to
`exampleThreeBasis`. -/
theorem exampleThree_isFDecomposable :
    IsFDecomposable exampleThreeBilin exampleThreeOp exampleThreeBasis := by
  rw [isFDecomposable_iff_exists_partition]
  refine ⟨{0, 1, 2}, {3, 4}, ⟨0, by simp⟩, ⟨3, by simp⟩, ?_, ?_, fun i hi j hj ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · rw [Set.disjoint_left]; intro i hi1 hi2; fin_cases i <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all

/-! #### 4-Dimensional Real F-Decomposable Example -/

/-- Standard basis `{e₁, e₂, e₃, e₄}` of `Fin 4 → ℝ` (0-indexed as `0, 1, 2, 3`). -/
noncomputable def exampleFourBasis : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  Pi.basisFun ℝ (Fin 4)

/-- Definitional unfolding of `exampleFourBasis`. -/
lemma exampleFourBasis_def :
    exampleFourBasis = Pi.basisFun ℝ (Fin 4) :=
  rfl

/-- Basis vector evaluation of `exampleFourBasis`. -/
@[simp]
theorem exampleFourBasis_apply (i : Fin 4) :
    exampleFourBasis i = Pi.basisFun ℝ (Fin 4) i :=
  rfl

/-- Coordinate representation of `exampleFourBasis`. -/
@[simp]
theorem exampleFourBasis_repr (x : Fin 4 → ℝ) (i : Fin 4) :
    exampleFourBasis.repr x i = x i :=
  rfl

/-- Bilinear form on `Fin 4 → ℝ` with `⟨e₁, e₃⟩ = -5`, `⟨e₂, e₄⟩ = 1`, and `0` on all other
basis pairs. -/
def exampleFourBilin : BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y : Fin 4 → ℝ ↦ -5 * x 0 * y 2 + x 1 * y 3)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `exampleFourBilin`. -/
lemma exampleFourBilin_def :
    exampleFourBilin =
      LinearMap.mk₂ ℝ (fun x y : Fin 4 → ℝ ↦ -5 * x 0 * y 2 + x 1 * y 3)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation of `exampleFourBilin`. -/
@[simp, grind =]
theorem exampleFourBilin_apply (x y : Fin 4 → ℝ) :
    exampleFourBilin x y = -5 * x 0 * y 2 + x 1 * y 3 :=
  rfl

/-- Linear operator on `Fin 4 → ℝ` sending `e₁, e₃ ↦ -2e₃` and `e₂, e₄ ↦ 5e₂ + e₄`. -/
def exampleFourOp : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![0, 5 * (x 1 + x 3), -2 * (x 0 + x 2), x 1 + x 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `exampleFourOp`. -/
lemma exampleFourOp_def :
    exampleFourOp =
      { toFun := fun x : Fin 4 → ℝ ↦ ![0, 5 * (x 1 + x 3), -2 * (x 0 + x 2), x 1 + x 3]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } :=
  rfl

/-- Pointwise evaluation of `exampleFourOp`. -/
@[simp, grind =]
theorem exampleFourOp_apply (x : Fin 4 → ℝ) :
    exampleFourOp x = ![0, 5 * (x 1 + x 3), -2 * (x 0 + x 2), x 1 + x 3] :=
  rfl

/-- Verification of `exampleFourBilin` and `exampleFourOp` on `exampleFourBasis`. -/
theorem exampleFour_basis_spec :
    exampleFourBilin (exampleFourBasis 0) (exampleFourBasis 2) = -5 ∧
      exampleFourBilin (exampleFourBasis 1) (exampleFourBasis 3) = 1 ∧
      (∀ i j : Fin 4, (i, j) ≠ (0, 2) → (i, j) ≠ (1, 3) →
        exampleFourBilin (exampleFourBasis i) (exampleFourBasis j) = 0) ∧
      exampleFourOp (exampleFourBasis 0) = (-2 : ℝ) • exampleFourBasis 2 ∧
      exampleFourOp (exampleFourBasis 2) = (-2 : ℝ) • exampleFourBasis 2 ∧
      exampleFourOp (exampleFourBasis 1) =
        (5 : ℝ) • exampleFourBasis 1 + exampleFourBasis 3 ∧
      exampleFourOp (exampleFourBasis 3) =
        (5 : ℝ) • exampleFourBasis 1 + exampleFourBasis 3 := by
  refine ⟨by simp, by simp, fun i j h1 h2 ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp

/-- Exact 7-arc adjacency characterization for the associated digraph of the 4-dimensional real
example. -/
theorem exampleFour_associatedDigraph_adj (i j : Fin 4) :
    (associatedDigraph exampleFourBilin exampleFourOp exampleFourBasis).Adj i j ↔
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 2) ∨
        (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;>
    simp [associatedDigraph_adj, exampleFourBilin_apply, exampleFourOp_apply,
      exampleFourBasis_apply, exampleFourBasis_repr]

/-- Orthogonal direct-sum decomposition `V = U₁ ⊥ U₂` for the 4-dimensional real example, where
`U₁ = span {e₁, e₃}` and `U₂ = span {e₂, e₄}`. -/
theorem exampleFour_orthogonalDirectSum :
    let U₁ : Submodule ℝ (Fin 4 → ℝ) :=
      Submodule.span ℝ (exampleFourBasis '' ({0, 2} : Set (Fin 4)))
    let U₂ : Submodule ℝ (Fin 4 → ℝ) :=
      Submodule.span ℝ (exampleFourBasis '' ({1, 3} : Set (Fin 4)))
    IsOrthogonalDirectSum exampleFourBilin (fun q : Bool ↦ cond q U₁ U₂) := by
  intro U₁ U₂
  let p : Fin 4 → Bool := fun i ↦ decide (i = 0 ∨ i = 2)
  have hpart :
      (fun q : Bool ↦ Submodule.span ℝ (exampleFourBasis '' {i | p i = q})) =
        (fun q : Bool ↦ cond q U₁ U₂) := by
    funext q
    cases q
    · simp only [Bool.cond_false, U₂]
      refine congrArg (fun S : Set (Fin 4) ↦ Submodule.span ℝ (exampleFourBasis '' S)) ?_
      ext i; fin_cases i <;> simp [p]
    · simp only [Bool.cond_true, U₁]
      refine congrArg (fun S : Set (Fin 4) ↦ Submodule.span ℝ (exampleFourBasis '' S)) ?_
      ext i; fin_cases i <;> simp [p]
  rw [isOrthogonalDirectSum_iff, ← hpart]
  refine BilinForm.isOrthogonalDirectSum_span_partition exampleFourBilin exampleFourBasis p ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p, exampleFourBilin_apply, exampleFourBasis_apply]

/-- The 4-dimensional real pre-euclidean space is `f`-decomposable with respect to
`exampleFourBasis`. -/
theorem exampleFour_isFDecomposable :
    IsFDecomposable exampleFourBilin exampleFourOp exampleFourBasis := by
  rw [isFDecomposable_iff_exists_partition]
  refine ⟨{0, 2}, {1, 3}, ⟨0, by simp⟩, ⟨1, by simp⟩, ?_, ?_, fun i hi j hj ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · rw [Set.disjoint_left]; intro i hi1 hi2; fin_cases i <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Both component subspaces `U₁ = span {e₁, e₃}` and `U₂ = span {e₂, e₄}` in the 4-dimensional
real example are `f`-invariant and `f`-indecomposable relative to their inherited bases. -/
theorem exampleFour_components_isFIndecomposable :
    let S₁ : Set (Fin 4) := {0, 2}
    let S₂ : Set (Fin 4) := {1, 3}
    let U₁ : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ (exampleFourBasis '' S₁)
    let U₂ : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ (exampleFourBasis '' S₂)
    ∃ (hf₁ : ∀ x ∈ U₁, exampleFourOp x ∈ U₁) (hf₂ : ∀ x ∈ U₂, exampleFourOp x ∈ U₂),
      IsFIndecomposable (exampleFourBilin.restrict U₁) (exampleFourOp.restrict hf₁)
        (inheritedBasis exampleFourBasis (rfl : U₁ = Submodule.span ℝ (exampleFourBasis '' S₁))) ∧
      IsFIndecomposable (exampleFourBilin.restrict U₂) (exampleFourOp.restrict hf₂)
        (inheritedBasis exampleFourBasis
          (rfl : U₂ = Submodule.span ℝ (exampleFourBasis '' S₂))) := by
  intro S₁ S₂ U₁ U₂
  have hf₁ : ∀ x ∈ U₁, exampleFourOp x ∈ U₁ := by
    refine span_image_fInvariant_of_no_adj (B := exampleFourBilin) (S₂ := S₂) exampleFourBasis
      (by ext i; fin_cases i <;> simp [S₁, S₂]) fun i hi j hj ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all [S₁, S₂]
  have hf₂ : ∀ x ∈ U₂, exampleFourOp x ∈ U₂ := by
    refine span_image_fInvariant_of_no_adj (B := exampleFourBilin) (S₂ := S₁) exampleFourBasis
      (by ext i; fin_cases i <;> simp [S₁, S₂]) fun i hi j hj ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all [S₁, S₂]
  have hidx₁ : ∀ u : S₁, u = ⟨0, by simp [S₁]⟩ ∨ u = ⟨2, by simp [S₁]⟩ := by
    rintro ⟨i, hi⟩
    fin_cases i <;> first | exact absurd hi (by decide) | simp [S₁]
  have hidx₂ : ∀ u : S₂, u = ⟨1, by simp [S₂]⟩ ∨ u = ⟨3, by simp [S₂]⟩ := by
    rintro ⟨i, hi⟩
    fin_cases i <;> first | exact absurd hi (by decide) | simp [S₂]
  refine ⟨hf₁, hf₂, ?_, ?_⟩
  · rw [← associatedDigraph_preconnected_iff_isFIndecomposable]
    let b₁ :=
      inheritedBasis exampleFourBasis (rfl : U₁ = Submodule.span ℝ (exampleFourBasis '' S₁))
    have hadj02 :
        (associatedDigraph (exampleFourBilin.restrict U₁) (exampleFourOp.restrict hf₁) b₁).Adj
          ⟨0, by simp [S₁]⟩ ⟨2, by simp [S₁]⟩ := by
      rw [associatedDigraph_adj]
      left
      simp [b₁, exampleFourBilin_apply, exampleFourBasis_apply]
    have hreach02 :
        (associatedDigraph (exampleFourBilin.restrict U₁)
          (exampleFourOp.restrict hf₁) b₁).toSimpleGraphInclusive.Reachable
          ⟨0, by simp [S₁]⟩ ⟨2, by simp [S₁]⟩ :=
      SimpleGraph.Adj.reachable ⟨by decide, .inl hadj02⟩
    intro u v
    rcases hidx₁ u with rfl | rfl <;> rcases hidx₁ v with rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, hreach02, hreach02.symm, SimpleGraph.Reachable.refl _]
  · rw [← associatedDigraph_preconnected_iff_isFIndecomposable]
    let b₂ :=
      inheritedBasis exampleFourBasis (rfl : U₂ = Submodule.span ℝ (exampleFourBasis '' S₂))
    have hadj13 :
        (associatedDigraph (exampleFourBilin.restrict U₂) (exampleFourOp.restrict hf₂) b₂).Adj
          ⟨1, by simp [S₂]⟩ ⟨3, by simp [S₂]⟩ := by
      rw [associatedDigraph_adj]
      left
      simp [b₂, exampleFourBilin_apply, exampleFourBasis_apply]
    have hreach13 :
        (associatedDigraph (exampleFourBilin.restrict U₂)
          (exampleFourOp.restrict hf₂) b₂).toSimpleGraphInclusive.Reachable
          ⟨1, by simp [S₂]⟩ ⟨3, by simp [S₂]⟩ :=
      SimpleGraph.Adj.reachable ⟨by decide, .inl hadj13⟩
    intro u v
    rcases hidx₂ u with rfl | rfl <;> rcases hidx₂ v with rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, hreach13, hreach13.symm, SimpleGraph.Reachable.refl _]

/-! #### 6-Dimensional Arbitrary-Field Example -/

section ExampleFive

variable {F : Type*} [Field F]

/-- Standard basis `{e₁, e₂, e₃, e₄, e₅, e₆}` of `Fin 6 → F` (0-indexed as `0, 1, 2, 3, 4, 5`).
-/
noncomputable def exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F) :=
  Pi.basisFun F (Fin 6)

/-- Definitional unfolding of `exampleFiveBasis`. -/
lemma exampleFiveBasis_def :
    exampleFiveBasis (F := F) = Pi.basisFun F (Fin 6) :=
  rfl

/-- Basis vector evaluation of `exampleFiveBasis`. -/
@[simp]
theorem exampleFiveBasis_apply (i : Fin 6) :
    (exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)) i = Pi.basisFun F (Fin 6) i :=
  rfl

/-- Coordinate representation of `exampleFiveBasis`. -/
@[simp]
theorem exampleFiveBasis_repr (x : Fin 6 → F) (i : Fin 6) :
    (exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)).repr x i = x i :=
  rfl

/-- Bilinear form on `Fin 6 → F` with `⟨e₁, e₂⟩ = α`, `⟨e₅, e₆⟩ = β`, and `0` on all other
basis pairs. -/
def exampleFiveBilin (α β : F) : BilinForm F (Fin 6 → F) :=
  LinearMap.mk₂ F (fun x y : Fin 6 → F ↦ α * x 0 * y 1 + β * x 4 * y 5)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `exampleFiveBilin`. -/
lemma exampleFiveBilin_def (α β : F) :
    exampleFiveBilin α β =
      LinearMap.mk₂ F (fun x y : Fin 6 → F ↦ α * x 0 * y 1 + β * x 4 * y 5)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation of `exampleFiveBilin`. -/
@[simp, grind =]
theorem exampleFiveBilin_apply (α β : F) (x y : Fin 6 → F) :
    exampleFiveBilin α β x y = α * x 0 * y 1 + β * x 4 * y 5 :=
  rfl

/-- Linear operator on `Fin 6 → F` sending `e₁ ↦ α e₁`, `e₃ ↦ β e₂`, `e₄ ↦ -β e₄`,
`e₅ ↦ -α e₅ + α e₆`, and `e₂, e₆ ↦ 0`. -/
def exampleFiveOp (α β : F) : (Fin 6 → F) →ₗ[F] (Fin 6 → F) where
  toFun x := ![α * x 0, β * x 2, 0, -β * x 3, -α * x 4, α * x 4]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `exampleFiveOp`. -/
lemma exampleFiveOp_def (α β : F) :
    exampleFiveOp α β =
      { toFun := fun x : Fin 6 → F ↦ ![α * x 0, β * x 2, 0, -β * x 3, -α * x 4, α * x 4]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring } :=
  rfl

/-- Pointwise evaluation of `exampleFiveOp`. -/
@[simp, grind =]
theorem exampleFiveOp_apply (α β : F) (x : Fin 6 → F) :
    exampleFiveOp α β x = ![α * x 0, β * x 2, 0, -β * x 3, -α * x 4, α * x 4] :=
  rfl

/-- Component operators `f₁, f₂, f₃` (`k = 0, 1, 2`) on `Fin 6 → F`:
`f₁` acts on `span {e₁, e₂, e₃}`, `f₂` on `span {e₄}`, and `f₃` on `span {e₅, e₆}`. -/
def exampleFiveCompOp (α β : F) (k : Fin 3) : (Fin 6 → F) →ₗ[F] (Fin 6 → F) where
  toFun x :=
    if k = 0 then ![α * x 0, β * x 2, 0, 0, 0, 0]
    else if k = 1 then ![0, 0, 0, -β * x 3, 0, 0]
    else ![0, 0, 0, 0, -α * x 4, α * x 4]
  map_add' x y := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c x := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `exampleFiveCompOp`. -/
lemma exampleFiveCompOp_def (α β : F) (k : Fin 3) :
    exampleFiveCompOp α β k =
      { toFun := fun x : Fin 6 → F ↦
          if k = 0 then ![α * x 0, β * x 2, 0, 0, 0, 0]
          else if k = 1 then ![0, 0, 0, -β * x 3, 0, 0]
          else ![0, 0, 0, 0, -α * x 4, α * x 4]
        map_add' := fun x y ↦ by fin_cases k <;> ext i <;> fin_cases i <;> simp <;> ring
        map_smul' := fun c x ↦ by fin_cases k <;> ext i <;> fin_cases i <;> simp <;> ring } :=
  rfl

/-- Pointwise evaluation of `exampleFiveCompOp`. -/
@[simp, grind =]
theorem exampleFiveCompOp_apply (α β : F) (k : Fin 3) (x : Fin 6 → F) :
    exampleFiveCompOp α β k x =
      if k = 0 then ![α * x 0, β * x 2, 0, 0, 0, 0]
      else if k = 1 then ![0, 0, 0, -β * x 3, 0, 0]
      else ![0, 0, 0, 0, -α * x 4, α * x 4] :=
  rfl

/-- Verification of `exampleFiveBilin` and `exampleFiveOp` on `exampleFiveBasis`. -/
theorem exampleFive_basis_spec (α β : F) :
    let b : Module.Basis (Fin 6) F (Fin 6 → F) := exampleFiveBasis
    exampleFiveBilin α β (b 0) (b 1) = α ∧
      exampleFiveBilin α β (b 4) (b 5) = β ∧
      (∀ i j : Fin 6, (i, j) ≠ (0, 1) → (i, j) ≠ (4, 5) →
        exampleFiveBilin α β (b i) (b j) = 0) ∧
      exampleFiveOp α β (b 0) = α • b 0 ∧
      exampleFiveOp α β (b 1) = 0 ∧
      exampleFiveOp α β (b 2) = β • b 1 ∧
      exampleFiveOp α β (b 3) = (-β) • b 3 ∧
      exampleFiveOp α β (b 4) = (-α) • b 4 + α • b 5 ∧
      exampleFiveOp α β (b 5) = 0 := by
  intro b
  refine ⟨by simp [b], by simp [b], fun i j h1 h2 ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [b]
  · ext k; fin_cases k <;> simp [b]
  · ext k; fin_cases k <;> simp [b]
  · ext k; fin_cases k <;> simp [b]
  · ext k; fin_cases k <;> simp [b]
  · ext k; fin_cases k <;> simp [b]
  · ext k; fin_cases k <;> simp [b]

/-- Decomposition `f = f₁ + f₂ + f₃` for the 6-dimensional arbitrary-field example. -/
theorem exampleFive_op_sum (α β : F) :
    exampleFiveOp α β =
      exampleFiveCompOp α β 0 + exampleFiveCompOp α β 1 + exampleFiveCompOp α β 2 := by
  ext x i
  fin_cases i <;> simp

/-- Finite-sum form `∑ k : Fin 3, f_k = f` for the 6-dimensional arbitrary-field example. -/
theorem exampleFive_sum_compOp (α β : F) :
    (∑ k : Fin 3, exampleFiveCompOp α β k) = exampleFiveOp α β := by
  rw [Fin.sum_univ_three, exampleFive_op_sum]

/-- Exact 8-arc adjacency characterization for the associated digraph of the 6-dimensional
arbitrary-field example when `α ≠ 0` and `β ≠ 0`. -/
theorem exampleFive_associatedDigraph_adj {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0)
    (i j : Fin 6) :
    (associatedDigraph (exampleFiveBilin α β) (exampleFiveOp α β)
      exampleFiveBasis).Adj i j ↔
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
        (i = 3 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
  fin_cases i <;> fin_cases j <;>
    simp [associatedDigraph_adj, exampleFiveBilin_apply, exampleFiveOp_apply,
      exampleFiveBasis_apply, exampleFiveBasis_repr, hα, hβ]

/-- Orthogonal direct-sum decomposition `V = U₁ ⊥ U₂ ⊥ U₃` for the 6-dimensional
arbitrary-field example, where `U₁ = span {e₁, e₂, e₃}`, `U₂ = span {e₄}`, and
`U₃ = span {e₅, e₆}`. -/
theorem exampleFive_orthogonalDirectSum (α β : F) :
    let S : Fin 3 → Set (Fin 6) :=
      fun k ↦ if k = 0 then {0, 1, 2} else if k = 1 then {3} else {4, 5}
    let U : Fin 3 → Submodule F (Fin 6 → F) :=
      fun k ↦ Submodule.span F
        ((exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)) '' S k)
    IsOrthogonalDirectSum (exampleFiveBilin α β) U := by
  intro S U
  let p : Fin 6 → Fin 3 := ![0, 0, 0, 1, 2, 2]
  have hpart :
      (fun k : Fin 3 ↦
        Submodule.span F
          ((exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)) '' {i | p i = k})) = U := by
    funext k
    dsimp only [U]
    refine congrArg
      (fun T : Set (Fin 6) ↦
        Submodule.span F ((exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)) '' T)) ?_
    fin_cases k <;> ext i <;> fin_cases i <;> simp [p, S]
  rw [isOrthogonalDirectSum_iff, ← hpart]
  refine BilinForm.isOrthogonalDirectSum_span_partition
    (exampleFiveBilin α β) exampleFiveBasis p ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p, exampleFiveBilin_apply, exampleFiveBasis_apply]

private lemma exampleFiveCompOp_basis_mem (α β : F) (k : Fin 3) (i : Fin 6)
    (hi : i ∈ (if k = 0 then ({0, 1, 2} : Set (Fin 6)) else if k = 1 then {3} else {4, 5})) :
    exampleFiveCompOp α β k (exampleFiveBasis i) ∈
      Submodule.span F
        ((exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)) ''
          (if k = 0 then ({0, 1, 2} : Set (Fin 6)) else if k = 1 then {3} else {4, 5})) := by
  let b : Module.Basis (Fin 6) F (Fin 6 → F) := exampleFiveBasis
  change exampleFiveCompOp α β k (b i) ∈ Submodule.span F (b '' _)
  fin_cases k <;> dsimp at hi ⊢
  · fin_cases i <;> dsimp at hi ⊢
    · rw [show ![α * b 0 0, β * b 0 2, 0, 0, 0, 0] = α • b 0 by
        ext m; fin_cases m <;> simp [b, exampleFiveBasis_apply]]
      exact Submodule.smul_mem _ α (Submodule.subset_span ⟨0, by simp, rfl⟩)
    · rw [show ![α * b 1 0, β * b 1 2, 0, 0, 0, 0] = (0 : Fin 6 → F) by
        ext m; fin_cases m <;> simp [b, exampleFiveBasis_apply]]
      exact Submodule.zero_mem _
    · rw [show ![α * b 2 0, β * b 2 2, 0, 0, 0, 0] = β • b 1 by
        ext m; fin_cases m <;> simp [b, exampleFiveBasis_apply]]
      exact Submodule.smul_mem _ β (Submodule.subset_span ⟨1, by simp, rfl⟩)
    · simp at hi
    · simp at hi
    · simp at hi
  · fin_cases i <;> dsimp at hi ⊢
    · simp at hi
    · simp at hi
    · simp at hi
    · rw [show ![0, 0, 0, -β * b 3 3, 0, 0] = (-β) • b 3 by
        ext m; fin_cases m <;> simp [b, exampleFiveBasis_apply]]
      exact Submodule.smul_mem _ (-β) (Submodule.subset_span ⟨3, by simp, rfl⟩)
    · simp at hi
    · simp at hi
  · fin_cases i <;> dsimp at hi ⊢
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · rw [show ![0, 0, 0, 0, -α * b 4 4, α * b 4 4] = (-α) • b 4 + α • b 5 by
        ext m; fin_cases m <;> simp [b, exampleFiveBasis_apply]]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ (-α) (Submodule.subset_span ⟨4, by simp, rfl⟩))
        (Submodule.smul_mem _ α (Submodule.subset_span ⟨5, by simp, rfl⟩))
    · rw [show ![0, 0, 0, 0, -α * b 5 4, α * b 5 4] = (0 : Fin 6 → F) by
        ext m; fin_cases m <;> simp [b, exampleFiveBasis_apply]]
      exact Submodule.zero_mem _

/-- Each component subspace `U_k` (`k = 0, 1, 2`) in the 6-dimensional arbitrary-field example is
`f_k`-invariant and `f_k`-indecomposable relative to its inherited basis. -/
theorem exampleFive_components_isFIndecomposable {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0) :
    let S : Fin 3 → Set (Fin 6) :=
      fun k ↦ if k = 0 then {0, 1, 2} else if k = 1 then {3} else {4, 5}
    let U : Fin 3 → Submodule F (Fin 6 → F) :=
      fun k ↦ Submodule.span F
        ((exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)) '' S k)
    ∀ k : Fin 3, ∃ hk : ∀ x ∈ U k, exampleFiveCompOp α β k x ∈ U k,
      IsFIndecomposable ((exampleFiveBilin α β).restrict (U k))
        ((exampleFiveCompOp α β k).restrict hk)
        (inheritedBasis (exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F))
          (S := S k) rfl) := by
  intro S U k
  have hk : ∀ x ∈ U k, exampleFiveCompOp α β k x ∈ U k := by
    intro x hx
    dsimp only [U] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, hi, rfl⟩
      exact exampleFiveCompOp_basis_mem α β k i hi
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    | smul c x hx ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ih
  refine ⟨hk, ?_⟩
  rw [← associatedDigraph_preconnected_iff_isFIndecomposable]
  fin_cases k <;> dsimp only
  · have hidx0 :
        ∀ u : S 0, u = ⟨0, by simp [S]⟩ ∨ u = ⟨1, by simp [S]⟩ ∨ u = ⟨2, by simp [S]⟩ := by
      rintro ⟨i, hi⟩
      fin_cases i <;> dsimp [S] at hi <;> first | exact absurd hi (by decide) | simp
    let b₀ :=
      inheritedBasis (exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)) (S := S 0) rfl
    have hadj01 :
        (associatedDigraph ((exampleFiveBilin α β).restrict (U 0))
          ((exampleFiveCompOp α β 0).restrict hk) b₀).Adj
          ⟨0, by simp [S]⟩ ⟨1, by simp [S]⟩ := by
      rw [associatedDigraph_adj]
      left
      simp [b₀, exampleFiveBilin_apply, exampleFiveBasis_apply, hα]
    have hadj21 :
        (associatedDigraph ((exampleFiveBilin α β).restrict (U 0))
          ((exampleFiveCompOp α β 0).restrict hk) b₀).Adj
          ⟨2, by simp [S]⟩ ⟨1, by simp [S]⟩ := by
      rw [associatedDigraph_adj]
      right; right
      have hsub :
          (exampleFiveCompOp α β 0).restrict hk (b₀ ⟨2, by simp [S]⟩) =
            β • b₀ ⟨1, by simp [S]⟩ := by
        apply Subtype.ext
        ext m
        fin_cases m <;> simp [b₀, exampleFiveBasis_apply]
      rw [hsub, map_smul, b₀.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
      exact hβ
    have h01 :
        (associatedDigraph ((exampleFiveBilin α β).restrict (U 0))
          ((exampleFiveCompOp α β 0).restrict hk) b₀).toSimpleGraphInclusive.Reachable
          ⟨0, by simp [S]⟩ ⟨1, by simp [S]⟩ :=
      SimpleGraph.Adj.reachable ⟨by decide, .inl hadj01⟩
    have h21 :
        (associatedDigraph ((exampleFiveBilin α β).restrict (U 0))
          ((exampleFiveCompOp α β 0).restrict hk) b₀).toSimpleGraphInclusive.Reachable
          ⟨2, by simp [S]⟩ ⟨1, by simp [S]⟩ :=
      SimpleGraph.Adj.reachable ⟨by decide, .inl hadj21⟩
    intro u v
    rcases hidx0 u with rfl | rfl | rfl <;> rcases hidx0 v with rfl | rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, h01, h01.trans h21.symm,
      h01.symm, SimpleGraph.Reachable.refl _, h21.symm,
      h21.trans h01.symm, h21, SimpleGraph.Reachable.refl _]
  · have hidx1 : ∀ u : S 1, u = ⟨3, by simp [S]⟩ := by
      rintro ⟨i, hi⟩
      fin_cases i <;> dsimp [S] at hi <;> first | exact absurd hi (by decide) | simp
    intro u v
    rcases hidx1 u with rfl
    rcases hidx1 v with rfl
    exact SimpleGraph.Reachable.refl _
  · have hidx2 : ∀ u : S 2, u = ⟨4, by simp [S]⟩ ∨ u = ⟨5, by simp [S]⟩ := by
      rintro ⟨i, hi⟩
      fin_cases i <;> dsimp [S] at hi <;> first | exact absurd hi (by decide) | simp
    let b₂ :=
      inheritedBasis (exampleFiveBasis : Module.Basis (Fin 6) F (Fin 6 → F)) (S := S 2) rfl
    have hadj45 :
        (associatedDigraph ((exampleFiveBilin α β).restrict (U 2))
          ((exampleFiveCompOp α β 2).restrict hk) b₂).Adj
          ⟨4, by simp [S]⟩ ⟨5, by simp [S]⟩ := by
      rw [associatedDigraph_adj]
      left
      simp [b₂, exampleFiveBilin_apply, exampleFiveBasis_apply, hβ]
    have h45 :
        (associatedDigraph ((exampleFiveBilin α β).restrict (U 2))
          ((exampleFiveCompOp α β 2).restrict hk) b₂).toSimpleGraphInclusive.Reachable
          ⟨4, by simp [S]⟩ ⟨5, by simp [S]⟩ :=
      SimpleGraph.Adj.reachable ⟨by decide, .inl hadj45⟩
    intro u v
    rcases hidx2 u with rfl | rfl <;> rcases hidx2 v with rfl | rfl
    exacts [SimpleGraph.Reachable.refl _, h45, h45.symm, SimpleGraph.Reachable.refl _]

/-- The 6-dimensional arbitrary-field pre-euclidean space is `f`-decomposable with respect to
`exampleFiveBasis`. -/
theorem exampleFive_isFDecomposable (α β : F) :
    IsFDecomposable (exampleFiveBilin α β) (exampleFiveOp α β) exampleFiveBasis := by
  rw [isFDecomposable_iff_exists_partition]
  refine ⟨{0, 1, 2}, {3, 4, 5}, ⟨0, by simp⟩, ⟨3, by simp⟩, ?_, ?_, fun i hi j hj ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · rw [Set.disjoint_left]; intro i hi1 hi2; fin_cases i <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all

end ExampleFive

end Examples

end Papers.arxiv_2401_12916
