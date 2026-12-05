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
# Equivalence of Bases, Associated Digraphs, and Pre-Euclidean Decompositions

This module formalizes the basis-equivalence and decomposition-equivalence theory for linear
operators on arbitrary-dimensional pre-euclidean spaces `(V, B)` from `arXiv:2401.12916v1`:

1. **`f`-equivalence of bases**:
   `AreFEquivalent B f b b'` (`∃ φ : PreEuclideanAut B, φ '' Set.range b = Set.range b' ∧
   ∀ x, φ (f x) = f (φ x)`), its equivalence-relation laws (`areFEquivalent_refl`,
   `areFEquivalent_symm`, `areFEquivalent_trans`), and the induced basis-index bijection
   `indexEquivOfImageEq : I ≃ J`.
2. **Isomorphism of associated directed graphs**:
   explicit digraph isomorphism `associatedDigraphIsoOfFEquiv` and existence theorems
   `associatedDigraph_iso_of_areFEquivalent` and `associatedDigraphSet_iso_of_areFEquivalent`
   at arbitrary dimension without finiteness hypotheses.
3. **Equivalence of orthogonal direct-sum decompositions**:
   `AreEquivalentDecompositions B U U'` with equivalence-relation API
   (`areEquivalentDecompositions_refl`, `areEquivalentDecompositions_symm`,
   `areEquivalentDecompositions_trans`), the unconditional implication
   `fEquivalent_implies_graphIso_and_decompEquiv`, and the joint componentwise operator
   equivalence `fEquivalent_joint_equivalence`.
4. **Concrete examples and counterexample to the converse**:
   a 5-dimensional real change-of-basis example (`exampleTwoNewBasis*`) yielding a non-isomorphic
   20-arc associated digraph (`not_iso_associatedDigraph_exampleTwo_newBasis`,
   `not_areFEquivalent_exampleTwo_newBasis`), and a 3-dimensional real counterexample
   (`remarkFourOne*`) with zero operator having isomorphic associated digraphs yet
   non-`f`-equivalent bases (`not_areFEquivalent_remarkFourOne`).

## Main declarations

- `AreFEquivalent`, `areFEquivalent_def`, `areFEquivalent_iff`, `areFEquivalent_refl`,
  `areFEquivalent_symm`, `areFEquivalent_trans`, `indexEquivOfImageEq`,
  `indexEquivOfImageEq_apply`, `indexEquivOfImageEq_symm_apply`
- `associatedDigraphIsoOfFEquiv`, `associatedDigraphIsoOfFEquiv_apply`,
  `associatedDigraphIsoOfFEquiv_symm_apply`, `associatedDigraph_iso_of_areFEquivalent`,
  `associatedDigraphSetIsoOfFEquiv`, `associatedDigraphSet_iso_of_areFEquivalent`
- `AreEquivalentDecompositions`, `areEquivalentDecompositions_def`,
  `areEquivalentDecompositions_iff`, `areEquivalentDecompositions_iff_exists`,
  `areEquivalentDecompositions_refl`, `areEquivalentDecompositions_symm`,
  `areEquivalentDecompositions_trans`
- `fEquivalent_implies_graphIso_and_decompEquiv`, `fEquivalent_joint_equivalence`
- `exampleTwoNewBasis`, `exampleTwoNewBasis_spec`, `exampleTwoBilin_newBasis`,
  `exampleTwoOp_newBasis`, `exampleTwo_newBasis_associatedDigraph_adj`,
  `exampleTwo_newBasis_associatedDigraph_arcCount`,
  `not_iso_associatedDigraph_exampleTwo_newBasis`, `not_areFEquivalent_exampleTwo_newBasis`
- `remarkFourOneBasis`, `remarkFourOneNewBasis`, `remarkFourOneNewBasis_spec`,
  `remarkFourOneBilin`, `remarkFourOneBilin_basis`, `remarkFourOneBilin_newBasis`,
  `remarkFourOne_zero_associatedDigraph_adj`, `remarkFourOne_zero_associatedDigraph_iso`,
  `remarkFourOne_specific_bijection_not_isometry`, `not_areFEquivalent_remarkFourOne`

## Source correspondence

- `main.tex` (`arXiv:2401.12916v1`, Section 4 `\label{Sect3}`):
  - Example 4.1 and TikZ diagram: `exampleTwoNewBasis`, `exampleTwoNewBasis_spec`,
    `exampleTwoBilin_newBasis`, `exampleTwoOp_newBasis`,
    `exampleTwo_newBasis_associatedDigraph_adj`, `exampleTwo_newBasis_associatedDigraph_arcCount`,
    `not_iso_associatedDigraph_exampleTwo_newBasis`, `not_areFEquivalent_exampleTwo_newBasis`.
  - Definition 4.1: `AreFEquivalent`, `areFEquivalent_def`, `areFEquivalent_iff`,
    `areFEquivalent_refl`, `areFEquivalent_symm`, `areFEquivalent_trans`,
    `indexEquivOfImageEq`.
  - Lemma `\ref{isomorphism}`: `associatedDigraphIsoOfFEquiv`,
    `associatedDigraph_iso_of_areFEquivalent`, `associatedDigraphSetIsoOfFEquiv`,
    `associatedDigraphSet_iso_of_areFEquivalent`.
  - Definition 4.2: `AreEquivalentDecompositions`, `areEquivalentDecompositions_def`,
    `areEquivalentDecompositions_iff`, `areEquivalentDecompositions_refl`,
    `areEquivalentDecompositions_symm`, `areEquivalentDecompositions_trans`.
  - Theorem `\ref{Teorema___3.1}`: `fEquivalent_implies_graphIso_and_decompEquiv`,
    `fEquivalent_joint_equivalence`.
  - Remark 4.1 and TikZ diagram: `remarkFourOneBasis`, `remarkFourOneNewBasis`,
    `remarkFourOneBilin`, `remarkFourOneBilin_newBasis`,
    `remarkFourOne_zero_associatedDigraph_iso`, `remarkFourOne_specific_bijection_not_isometry`,
    `not_areFEquivalent_remarkFourOne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_12916

open LinearMap (BilinForm)
open Module Submodule

/-! ### 1. F-Equivalence of Bases and Associated Graph Isomorphism -/

section BasisFEquivalence

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Two bases `b` and `b'` of a pre-euclidean space `(V, B)` are `f`-equivalent with respect to a
linear operator `f : V →ₗ[F] V` if there exists a pre-euclidean automorphism `φ : PreEuclideanAut B`
mapping `Set.range b` onto `Set.range b'` and commuting with `f`. -/
def AreFEquivalent (B : BilinForm F V) (f : V →ₗ[F] V) {I J : Type*}
    (b : Module.Basis I F V) (b' : Module.Basis J F V) : Prop :=
  ∃ φ : PreEuclideanAut B, φ '' Set.range b = Set.range b' ∧ ∀ x : V, φ (f x) = f (φ x)

/-- Definitional unfolding of `AreFEquivalent`. -/
lemma areFEquivalent_def (B : BilinForm F V) (f : V →ₗ[F] V) {I J : Type*}
    (b : Module.Basis I F V) (b' : Module.Basis J F V) :
    AreFEquivalent B f b b' =
      ∃ φ : PreEuclideanAut B, φ '' Set.range b = Set.range b' ∧ ∀ x : V, φ (f x) = f (φ x) :=
  rfl

/-- Characterization of `AreFEquivalent`. -/
@[simp, grind =]
theorem areFEquivalent_iff (B : BilinForm F V) (f : V →ₗ[F] V) {I J : Type*}
    (b : Module.Basis I F V) (b' : Module.Basis J F V) :
    AreFEquivalent B f b b' ↔
      ∃ φ : PreEuclideanAut B, φ '' Set.range b = Set.range b' ∧ ∀ x : V, φ (f x) = f (φ x) :=
  Iff.rfl

/-- `AreFEquivalent` is reflexive. -/
@[refl]
theorem areFEquivalent_refl (B : BilinForm F V) (f : V →ₗ[F] V) {I : Type*}
    (b : Module.Basis I F V) :
    AreFEquivalent B f b b :=
  ⟨BilinForm.IsometryEquiv.refl B, Set.image_id (Set.range b), fun x ↦ Eq.refl (f x)⟩

/-- `AreFEquivalent` is symmetric. -/
@[symm]
theorem areFEquivalent_symm {B : BilinForm F V} {f : V →ₗ[F] V} {I J : Type*}
    {b : Module.Basis I F V} {b' : Module.Basis J F V}
    (h : AreFEquivalent B f b b') :
    AreFEquivalent B f b' b := by
  rcases h with ⟨φ, himg, hcomm⟩
  refine ⟨φ.symm, ?_, fun x ↦ ?_⟩
  · rw [← himg]
    ext v
    simp only [Set.mem_image]
    refine ⟨?_, fun hv ↦ ⟨φ v, ⟨v, hv, rfl⟩, φ.symm_apply_apply v⟩⟩
    rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    have hinv : φ.symm (φ u) = u := φ.symm_apply_apply u
    rw [hinv]
    exact hu
  · have h2 : φ (φ.symm x) = x := φ.apply_symm_apply x
    have h3 : φ.symm (φ (f (φ.symm x))) = f (φ.symm x) := φ.symm_apply_apply (f (φ.symm x))
    calc
      φ.symm (f x) = φ.symm (f (φ (φ.symm x))) := by rw [h2]
      _ = φ.symm (φ (f (φ.symm x))) := by rw [hcomm (φ.symm x)]
      _ = f (φ.symm x) := h3

/-- `AreFEquivalent` is transitive. -/
@[trans]
theorem areFEquivalent_trans {B : BilinForm F V} {f : V →ₗ[F] V} {I J K : Type*}
    {b : Module.Basis I F V} {b' : Module.Basis J F V} {b'' : Module.Basis K F V}
    (h₁ : AreFEquivalent B f b b') (h₂ : AreFEquivalent B f b' b'') :
    AreFEquivalent B f b b'' := by
  rcases h₁ with ⟨φ₁, himg₁, hcomm₁⟩
  rcases h₂ with ⟨φ₂, himg₂, hcomm₂⟩
  have htrans : ∀ x : V, (φ₁.trans φ₂) x = φ₂ (φ₁ x) := fun x ↦ Eq.refl (φ₂ (φ₁ x))
  refine ⟨φ₁.trans φ₂, ?_, fun x ↦ ?_⟩
  · rw [← himg₂, ← himg₁]
    ext v
    simp only [Set.mem_image, htrans]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ ⟨φ₁ u, ⟨u, hu, rfl⟩, huv⟩,
      fun ⟨w, ⟨u, hu, huw⟩, hwv⟩ ↦ ⟨u, hu, huw ▸ hwv⟩⟩
  · simp only [htrans]
    rw [hcomm₁ x, hcomm₂ (φ₁ x)]

/-- Canonical bijection `I ≃ J` between basis index types induced by a pre-euclidean
automorphism `φ` satisfying `φ '' Set.range b = Set.range b'`. -/
noncomputable def indexEquivOfImageEq {B : BilinForm F V} {I J : Type*}
    (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b') : I ≃ J :=
  let eImg : Set.range b ≃ Set.range b' :=
    { toFun := fun u ↦ ⟨φ u.1, himg ▸ Set.mem_image_of_mem φ u.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, by
        have hw : w.1 ∈ φ '' Set.range b := by rw [himg]; exact w.2
        rcases hw with ⟨u, hu, huw⟩
        have hinv : φ.symm (φ u) = u := φ.symm_apply_apply u
        rw [← huw, hinv]
        exact hu⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
  (Equiv.ofInjective b b.injective).trans
    (eImg.trans (Equiv.ofInjective b' b'.injective).symm)

/-- Forward basis-vector relation `b' (indexEquivOfImageEq b b' φ himg i) = φ (b i)`. -/
@[simp]
theorem indexEquivOfImageEq_apply {B : BilinForm F V} {I J : Type*}
    (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b') (i : I) :
    b' (indexEquivOfImageEq b b' φ himg i) = φ (b i) :=
  Equiv.apply_ofInjective_symm b'.injective _

/-- Inverse basis-vector relation `b ((indexEquivOfImageEq b b' φ himg).symm j) = φ.symm (b' j)`.
-/
@[simp]
theorem indexEquivOfImageEq_symm_apply {B : BilinForm F V} {I J : Type*}
    (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b') (j : J) :
    b ((indexEquivOfImageEq b b' φ himg).symm j) = φ.symm (b' j) :=
  Equiv.apply_ofInjective_symm b.injective _

/-- Applying `φ` to `b ((indexEquivOfImageEq b b' φ himg).symm j)` recovers `b' j`. -/
theorem map_indexEquivOfImageEq_symm {B : BilinForm F V} {I J : Type*}
    (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b') (j : J) :
    φ (b ((indexEquivOfImageEq b b' φ himg).symm j)) = b' j := by
  have happly : φ (φ.symm (b' j)) = b' j := φ.apply_symm_apply (b' j)
  rw [indexEquivOfImageEq_symm_apply, happly]

/-- Coordinate invariance under `indexEquivOfImageEq`: for any `y : V` and `k : I`,
`b'.repr (φ y) (indexEquivOfImageEq b b' φ himg k) = b.repr y k`. -/
theorem repr_indexEquivOfImageEq {B : BilinForm F V} {I J : Type*}
    (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b') (y : V) (k : I) :
    b'.repr (φ y) (indexEquivOfImageEq b b' φ himg k) = b.repr y k := by
  classical
  let σ := indexEquivOfImageEq b b' φ himg
  have hy : y = ∑ i ∈ (b.repr y).support, b.repr y i • b i := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.linearCombination_repr y).symm
  have htermφ : ∀ i : I, φ.toLinearMap (b.repr y i • b i) = b.repr y i • b' (σ i) := by
    intro i
    rw [map_smul]
    exact congrArg (fun v ↦ b.repr y i • v) (indexEquivOfImageEq_apply b b' φ himg i).symm
  have hφy : φ y = ∑ i ∈ (b.repr y).support, b.repr y i • b' (σ i) := by
    conv_lhs => rw [hy]
    change φ.toLinearMap (∑ i ∈ (b.repr y).support, b.repr y i • b i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by clear hi; exact htermφ i
  have hrepr :
      b'.repr (φ y) (σ k) = ∑ i ∈ (b.repr y).support, (b'.repr (b.repr y i • b' (σ i))) (σ k) := by
    rw [hφy, map_sum]
    exact map_sum (Finsupp.lapply (R := F) (σ k))
      (fun i ↦ b'.repr (b.repr y i • b' (σ i))) (b.repr y).support
  rw [hrepr]
  have hterm :
      ∀ i : I, (b'.repr (b.repr y i • b' (σ i))) (σ k) = if i = k then b.repr y i else 0 := by
    intro i
    rw [map_smul, b'.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik
      simp
    · have hsik : σ i ≠ σ k := σ.injective.ne hik
      simp [hik, hsik]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hk).symm

/-- Explicit digraph isomorphism between `associatedDigraph B f b` and
`associatedDigraph B f b'` induced by an `f`-equivalence witness `φ`. -/
noncomputable def associatedDigraphIsoOfFEquiv (B : BilinForm F V) (f : V →ₗ[F] V)
    {I J : Type*} (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b')
    (hcomm : ∀ x : V, φ (f x) = f (φ x)) :
    (associatedDigraph B f b).Iso (associatedDigraph B f b') where
  toEquiv := indexEquivOfImageEq b b' φ himg
  map_rel_iff' := by
    intro i k
    rw [associatedDigraph_adj, associatedDigraph_adj]
    have hbi : b' (indexEquivOfImageEq b b' φ himg i) = φ (b i) :=
      indexEquivOfImageEq_apply b b' φ himg i
    have hbk : b' (indexEquivOfImageEq b b' φ himg k) = φ (b k) :=
      indexEquivOfImageEq_apply b b' φ himg k
    have hBik : B (b' (indexEquivOfImageEq b b' φ himg i))
        (b' (indexEquivOfImageEq b b' φ himg k)) = B (b i) (b k) := by
      rw [hbi, hbk, φ.map_app]
    have hBki : B (b' (indexEquivOfImageEq b b' φ himg k))
        (b' (indexEquivOfImageEq b b' φ himg i)) = B (b k) (b i) := by
      rw [hbi, hbk, φ.map_app]
    have hfik : b'.repr (f (b' (indexEquivOfImageEq b b' φ himg i)))
        (indexEquivOfImageEq b b' φ himg k) = b.repr (f (b i)) k := by
      rw [hbi, ← hcomm (b i)]
      exact repr_indexEquivOfImageEq b b' φ himg (f (b i)) k
    rw [hBik, hBki, hfik]

/-- Forward vertex evaluation of `associatedDigraphIsoOfFEquiv`. -/
@[simp]
theorem associatedDigraphIsoOfFEquiv_apply (B : BilinForm F V) (f : V →ₗ[F] V)
    {I J : Type*} (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b')
    (hcomm : ∀ x : V, φ (f x) = f (φ x)) (i : I) :
    associatedDigraphIsoOfFEquiv B f b b' φ himg hcomm i =
      indexEquivOfImageEq b b' φ himg i :=
  rfl

/-- Inverse vertex evaluation of `associatedDigraphIsoOfFEquiv`. -/
@[simp]
theorem associatedDigraphIsoOfFEquiv_symm_apply (B : BilinForm F V) (f : V →ₗ[F] V)
    {I J : Type*} (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b')
    (hcomm : ∀ x : V, φ (f x) = f (φ x)) (j : J) :
    (associatedDigraphIsoOfFEquiv B f b b' φ himg hcomm).symm j =
      (indexEquivOfImageEq b b' φ himg).symm j :=
  rfl

/-- If two bases `b` and `b'` of `(V, B)` are `f`-equivalent, then `associatedDigraph B f b`
and `associatedDigraph B f b'` are isomorphic. -/
theorem associatedDigraph_iso_of_areFEquivalent {B : BilinForm F V} {f : V →ₗ[F] V}
    {I J : Type*} {b : Module.Basis I F V} {b' : Module.Basis J F V}
    (h : AreFEquivalent B f b b') :
    Nonempty ((associatedDigraph B f b).Iso (associatedDigraph B f b')) := by
  rcases h with ⟨φ, himg, hcomm⟩
  exact ⟨associatedDigraphIsoOfFEquiv B f b b' φ himg hcomm⟩

/-- Explicit digraph isomorphism between the literal vertex-subset associated digraphs
`associatedDigraphSet B f b` and `associatedDigraphSet B f b'` induced by an `f`-equivalence
witness `φ`. -/
noncomputable def associatedDigraphSetIsoOfFEquiv (B : BilinForm F V) (f : V →ₗ[F] V)
    {I J : Type*} (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b')
    (hcomm : ∀ x : V, φ (f x) = f (φ x)) :
    (associatedDigraphSet B f b).Iso (associatedDigraphSet B f b') :=
  (associatedDigraphIsoSet B f b).symm.trans
    ((associatedDigraphIsoOfFEquiv B f b b' φ himg hcomm).trans
      (associatedDigraphIsoSet B f b'))

/-- Ambient vector evaluation of `associatedDigraphSetIsoOfFEquiv`. -/
@[simp]
theorem associatedDigraphSetIsoOfFEquiv_coe_apply (B : BilinForm F V) (f : V →ₗ[F] V)
    {I J : Type*} (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b')
    (hcomm : ∀ x : V, φ (f x) = f (φ x)) (u : Set.range b) :
    ((associatedDigraphSetIsoOfFEquiv B f b b' φ himg hcomm u : Set.range b') : V) = φ u.1 := by
  simp only [associatedDigraphSetIsoOfFEquiv, RelIso.trans_apply,
    associatedDigraphIsoSet_symm_apply, associatedDigraphIsoOfFEquiv_apply,
    associatedDigraphIsoSet_apply, indexEquivOfImageEq_apply]
  rw [Equiv.apply_ofInjective_symm b.injective u]

/-- If two bases `b` and `b'` of `(V, B)` are `f`-equivalent, then the literal vertex-subset
associated digraphs `associatedDigraphSet B f b` and `associatedDigraphSet B f b'` are
isomorphic. -/
theorem associatedDigraphSet_iso_of_areFEquivalent {B : BilinForm F V} {f : V →ₗ[F] V}
    {I J : Type*} {b : Module.Basis I F V} {b' : Module.Basis J F V}
    (h : AreFEquivalent B f b b') :
    Nonempty ((associatedDigraphSet B f b).Iso (associatedDigraphSet B f b')) := by
  rcases h with ⟨φ, himg, hcomm⟩
  exact ⟨associatedDigraphSetIsoOfFEquiv B f b b' φ himg hcomm⟩

end BasisFEquivalence

/-! ### 2. Equivalence of Orthogonal Direct-Sum Decompositions -/

section DecompositionEquivalence

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Two indexed submodule decompositions `U : ι → Submodule F V` and `U' : κ → Submodule F V` of a
pre-euclidean space `(V, B)` are equivalent if there exist a pre-euclidean automorphism
`φ : PreEuclideanAut B` and a bijection `σ : ι ≃ κ` such that `(U i).map φ.toLinearMap = U' (σ i)`
for all `i : ι`. -/
def AreEquivalentDecompositions (B : BilinForm F V) {ι κ : Type*}
    (U : ι → Submodule F V) (U' : κ → Submodule F V) : Prop :=
  B.AreEquivalentDecompositions U U'

/-- Definitional unfolding of `AreEquivalentDecompositions`. -/
lemma areEquivalentDecompositions_def (B : BilinForm F V) {ι κ : Type*}
    (U : ι → Submodule F V) (U' : κ → Submodule F V) :
    AreEquivalentDecompositions B U U' = B.AreEquivalentDecompositions U U' :=
  rfl

/-- Characterization of `AreEquivalentDecompositions` via
`LinearMap.BilinForm.AreEquivalentDecompositions`. -/
@[simp, grind =]
theorem areEquivalentDecompositions_iff (B : BilinForm F V) {ι κ : Type*}
    (U : ι → Submodule F V) (U' : κ → Submodule F V) :
    AreEquivalentDecompositions B U U' ↔ B.AreEquivalentDecompositions U U' :=
  Iff.rfl

/-- Explicit existential characterization of `AreEquivalentDecompositions`. -/
theorem areEquivalentDecompositions_iff_exists (B : BilinForm F V) {ι κ : Type*}
    (U : ι → Submodule F V) (U' : κ → Submodule F V) :
    AreEquivalentDecompositions B U U' ↔
      ∃ (φ : PreEuclideanAut B) (σ : ι ≃ κ),
        ∀ i : ι, (U i).map φ.toLinearMap = U' (σ i) :=
  B.areEquivalentDecompositions_iff U U'

/-- Equivalence of decompositions is reflexive. -/
@[refl]
theorem areEquivalentDecompositions_refl (B : BilinForm F V) {ι : Type*}
    (U : ι → Submodule F V) :
    AreEquivalentDecompositions B U U :=
  B.areEquivalentDecompositions_refl U

/-- Equivalence of decompositions is symmetric. -/
@[symm]
theorem areEquivalentDecompositions_symm {B : BilinForm F V} {ι κ : Type*}
    {U : ι → Submodule F V} {U' : κ → Submodule F V}
    (h : AreEquivalentDecompositions B U U') :
    AreEquivalentDecompositions B U' U :=
  B.areEquivalentDecompositions_symm h

/-- Equivalence of decompositions is transitive. -/
@[trans]
theorem areEquivalentDecompositions_trans {B : BilinForm F V} {ι κ μ : Type*}
    {U : ι → Submodule F V} {U' : κ → Submodule F V} {U'' : μ → Submodule F V}
    (h₁ : AreEquivalentDecompositions B U U') (h₂ : AreEquivalentDecompositions B U' U'') :
    AreEquivalentDecompositions B U U'' :=
  B.areEquivalentDecompositions_trans h₁ h₂

private lemma componentSubspace_map_eq_of_fEquiv (B : BilinForm F V) (f : V →ₗ[F] V)
    {I J : Type*} (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (φ : PreEuclideanAut B) (himg : φ '' Set.range b = Set.range b')
    (hcomm : ∀ x : V, φ (f x) = f (φ x))
    (W : (associatedDigraph B f b).WCC) :
    (componentSubspace B f b W).map φ.toLinearMap =
      componentSubspace B f b'
        ((associatedDigraphIsoOfFEquiv B f b b' φ himg hcomm).wccEquiv W) := by
  let ψ := associatedDigraphIsoOfFEquiv B f b b' φ himg hcomm
  rw [componentSubspace_def, componentSubspace_def, Submodule.map_span]
  refine congrArg (Submodule.span F) ?_
  rw [Digraph.Iso.carrier_wccEquiv ψ W]
  ext v
  simp only [Set.mem_image]
  have hcoe : ∀ u : V, φ.toLinearMap u = φ u := fun u ↦ Eq.refl (φ u)
  have hψ : ∀ i : I, ψ i = indexEquivOfImageEq b b' φ himg i :=
    fun i ↦ Eq.refl (indexEquivOfImageEq b b' φ himg i)
  simp_rw [hcoe, hψ]
  constructor
  · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨indexEquivOfImageEq b b' φ himg i, ⟨i, hi, rfl⟩,
      indexEquivOfImageEq_apply b b' φ himg i⟩
  · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨b i, ⟨i, hi, rfl⟩, (indexEquivOfImageEq_apply b b' φ himg i).symm⟩

/-- If two bases `b` and `b'` of `(V, B)` are `f`-equivalent, then their associated directed
graphs are isomorphic and their induced weakly connected component decompositions of `V` are
equivalent (at arbitrary dimension without finiteness or decidability hypotheses). -/
theorem fEquivalent_implies_graphIso_and_decompEquiv (B : BilinForm F V) (f : V →ₗ[F] V)
    {I J : Type*} (b : Module.Basis I F V) (b' : Module.Basis J F V)
    (h : AreFEquivalent B f b b') :
    Nonempty ((associatedDigraph B f b).Iso (associatedDigraph B f b')) ∧
      AreEquivalentDecompositions B (componentSubspace B f b) (componentSubspace B f b') := by
  rcases h with ⟨φ, himg, hcomm⟩
  let ψ := associatedDigraphIsoOfFEquiv B f b b' φ himg hcomm
  refine ⟨⟨ψ⟩, ?_⟩
  rw [areEquivalentDecompositions_iff_exists]
  exact ⟨φ, ψ.wccEquiv, componentSubspace_map_eq_of_fEquiv B f b b' φ himg hcomm⟩

/-- Joint equivalence theorem for `f`-equivalent bases `b` and `b'`: witnesses a single
pre-euclidean automorphism `φ : PreEuclideanAut B` and component bijection
`τ : (associatedDigraph B f b).WCC ≃ (associatedDigraph B f b').WCC` together with graph
isomorphism, submodule transport `(componentSubspace B f b W).map φ.toLinearMap =
componentSubspace B f b' (τ W)`, component operator intertwining
`φ (componentOperator B f b W x) = componentOperator B f b' (τ W) (φ x)`, orthogonal direct-sum
decompositions, and pointwise `∑ᶠ` reconstruction for `f`. -/
theorem fEquivalent_joint_equivalence (B : BilinForm F V) (f : V →ₗ[F] V)
    {I J : Type*} (b : Module.Basis I F V) (b' : Module.Basis J F V)
    [DecidableEq (associatedDigraph B f b).WCC]
    [DecidableEq (associatedDigraph B f b').WCC]
    (h : AreFEquivalent B f b b') :
    ∃ (φ : PreEuclideanAut B)
      (τ : (associatedDigraph B f b).WCC ≃ (associatedDigraph B f b').WCC),
      Nonempty ((associatedDigraph B f b).Iso (associatedDigraph B f b')) ∧
        (∀ W, (componentSubspace B f b W).map φ.toLinearMap = componentSubspace B f b' (τ W)) ∧
        (∀ W x, φ (componentOperator B f b W x) = componentOperator B f b' (τ W) (φ x)) ∧
        IsOrthogonalDirectSum B (componentSubspace B f b) ∧
        IsOrthogonalDirectSum B (componentSubspace B f b') ∧
        (∀ x, (∑ᶠ W, componentOperator B f b W x) = f x) ∧
        (∀ x, (∑ᶠ W', componentOperator B f b' W' x) = f x) := by
  rcases h with ⟨φ, himg, hcomm⟩
  let ψ := associatedDigraphIsoOfFEquiv B f b b' φ himg hcomm
  let τ := ψ.wccEquiv
  have hsub : ∀ W, (componentSubspace B f b W).map φ.toLinearMap =
      componentSubspace B f b' (τ W) :=
    componentSubspace_map_eq_of_fEquiv B f b b' φ himg hcomm
  have hop : ∀ W x, φ (componentOperator B f b W x) = componentOperator B f b' (τ W) (φ x) := by
    intro W x
    let L₁ : V →ₗ[F] V := φ.toLinearMap ∘ₗ componentOperator B f b W
    let L₂ : V →ₗ[F] V := componentOperator B f b' (τ W) ∘ₗ φ.toLinearMap
    change L₁ x = L₂ x
    have hcomp :
        L₁ ∘ₗ DirectSum.coeLinearMap (componentSubspace B f b) =
          L₂ ∘ₗ DirectSum.coeLinearMap (componentSubspace B f b) := by
      refine DirectSum.linearMap_ext _ fun W₁ ↦ ?_
      ext ⟨y, hy⟩
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of, L₁, L₂]
      have hcoe : ∀ z : V, φ.toLinearMap z = φ z := fun z ↦ Eq.refl (φ z)
      rw [hcoe, hcoe]
      by_cases hW : W₁ = W
      · subst hW
        rw [componentOperator_apply_of_mem B f b hy, hcomm y]
        have hφy : φ y ∈ componentSubspace B f b' (τ W₁) :=
          (hsub W₁) ▸ Submodule.mem_map_of_mem hy
        exact (componentOperator_apply_of_mem B f b' hφy).symm
      · rw [componentOperator_apply_of_mem_ne B f b hW hy, map_zero]
        have hφy : φ y ∈ componentSubspace B f b' (τ W₁) :=
          (hsub W₁) ▸ Submodule.mem_map_of_mem hy
        exact (componentOperator_apply_of_mem_ne B f b' (τ.injective.ne hW) hφy).symm
    obtain ⟨z, rfl⟩ := (isInternal_componentSubspace B f b).2 x
    exact DFunLike.congr_fun hcomp z
  exact ⟨φ, τ, ⟨ψ⟩, hsub, hop, isOrthogonalDirectSum_componentSubspace B f b,
    isOrthogonalDirectSum_componentSubspace B f b',
    finsum_componentOperator_apply B f b, finsum_componentOperator_apply B f b'⟩

end DecompositionEquivalence

/-! ### 3. Concrete Five-Dimensional Change-of-Basis Example -/

section FiveDimNewBasisExample

/-- Transformed basis `B' = {w₁, w₂, w₃, w₄, w₅}` (0-indexed as `0, 1, 2, 3, 4`) of `Fin 5 → ℝ`
given by `w₁ = v₁ + v₂`, `w₂ = v₁ - v₂`, `w₃ = v₄ + v₅`, `w₄ = v₄ - v₅`, `w₅ = v₃`. -/
noncomputable def exampleTwoNewBasis : Module.Basis (Fin 5) ℝ (Fin 5 → ℝ) :=
  let e : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun x ↦ ![x 0 + x 1, x 0 - x 1, x 2, x 3 + x 4, x 3 - x 4]
      invFun := fun y ↦
        ![(y 0 + y 1) / 2, (y 0 - y 1) / 2, y 2, (y 3 + y 4) / 2, (y 3 - y 4) / 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  let σ : Fin 5 ≃ Fin 5 :=
    { toFun := ![0, 1, 4, 2, 3]
      invFun := ![0, 1, 3, 4, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  (exampleTwoBasis.map e).reindex σ

/-- Definitional unfolding of `exampleTwoNewBasis`. -/
lemma exampleTwoNewBasis_def :
    exampleTwoNewBasis =
      (exampleTwoBasis.map
        { toFun := fun x ↦ ![x 0 + x 1, x 0 - x 1, x 2, x 3 + x 4, x 3 - x 4]
          invFun := fun y ↦
            ![(y 0 + y 1) / 2, (y 0 - y 1) / 2, y 2, (y 3 + y 4) / 2, (y 3 - y 4) / 2]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring }).reindex
        { toFun := ![0, 1, 4, 2, 3]
          invFun := ![0, 1, 3, 4, 2]
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun i ↦ by fin_cases i <;> rfl } :=
  rfl

/-- Basis vector evaluation of `exampleTwoNewBasis`. -/
@[simp]
theorem exampleTwoNewBasis_apply (i : Fin 5) :
    exampleTwoNewBasis i =
      (![![1, 1, 0, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, 0, 1, 1], ![0, 0, 0, 1, -1],
        ![0, 0, 1, 0, 0]] : Fin 5 → Fin 5 → ℝ) i := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [exampleTwoNewBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]

/-- Coordinate representation of `exampleTwoNewBasis`. -/
@[simp]
theorem exampleTwoNewBasis_repr (x : Fin 5 → ℝ) (i : Fin 5) :
    exampleTwoNewBasis.repr x i =
      (![(x 0 + x 1) / 2, (x 0 - x 1) / 2, (x 3 + x 4) / 2, (x 3 - x 4) / 2, x 2] :
        Fin 5 → ℝ) i := by
  let c : Fin 5 → ℝ :=
    ![(x 0 + x 1) / 2, (x 0 - x 1) / 2, (x 3 + x 4) / 2, (x 3 - x 4) / 2, x 2]
  have hx : x = ∑ j : Fin 5, c j • exampleTwoNewBasis j := by
    ext k
    fin_cases k <;> simp [c, Fin.sum_univ_five] <;> ring
  have hrepr : exampleTwoNewBasis.repr x = ∑ j : Fin 5, c j • Finsupp.single j (1 : ℝ) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, Module.Basis.repr_self]
  rw [hrepr]
  fin_cases i <;> simp [c, Fin.sum_univ_five]

/-- Relation between `exampleTwoNewBasis` (`w₁, ..., w₅`) and `exampleTwoBasis` (`v₁, ..., v₅`).
-/
theorem exampleTwoNewBasis_spec :
    exampleTwoNewBasis 0 = exampleTwoBasis 0 + exampleTwoBasis 1 ∧
      exampleTwoNewBasis 1 = exampleTwoBasis 0 - exampleTwoBasis 1 ∧
      exampleTwoNewBasis 2 = exampleTwoBasis 3 + exampleTwoBasis 4 ∧
      exampleTwoNewBasis 3 = exampleTwoBasis 3 - exampleTwoBasis 4 ∧
      exampleTwoNewBasis 4 = exampleTwoBasis 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;> simp

/-- Verification of `exampleTwoBilin` on all pairs of basis vectors from `exampleTwoNewBasis`. -/
theorem exampleTwoBilin_newBasis :
    exampleTwoBilin (exampleTwoNewBasis 0) (exampleTwoNewBasis 2) = 1 ∧
      -exampleTwoBilin (exampleTwoNewBasis 0) (exampleTwoNewBasis 3) = 1 ∧
      exampleTwoBilin (exampleTwoNewBasis 1) (exampleTwoNewBasis 2) = 1 ∧
      -exampleTwoBilin (exampleTwoNewBasis 1) (exampleTwoNewBasis 3) = 1 ∧
      exampleTwoBilin (exampleTwoNewBasis 2) (exampleTwoNewBasis 4) = 1 ∧
      exampleTwoBilin (exampleTwoNewBasis 3) (exampleTwoNewBasis 4) = 1 ∧
      exampleTwoBilin (exampleTwoNewBasis 2) (exampleTwoNewBasis 0) = 3 ∧
      -exampleTwoBilin (exampleTwoNewBasis 2) (exampleTwoNewBasis 1) = 3 ∧
      exampleTwoBilin (exampleTwoNewBasis 3) (exampleTwoNewBasis 0) = 3 ∧
      -exampleTwoBilin (exampleTwoNewBasis 3) (exampleTwoNewBasis 1) = 3 ∧
      exampleTwoBilin (exampleTwoNewBasis 4) (exampleTwoNewBasis 2) = 3 ∧
      -exampleTwoBilin (exampleTwoNewBasis 4) (exampleTwoNewBasis 3) = 3 ∧
      (∀ i j : Fin 5,
        (i, j) ≠ (0, 2) → (i, j) ≠ (0, 3) → (i, j) ≠ (1, 2) → (i, j) ≠ (1, 3) →
        (i, j) ≠ (2, 4) → (i, j) ≠ (3, 4) → (i, j) ≠ (2, 0) → (i, j) ≠ (2, 1) →
        (i, j) ≠ (3, 0) → (i, j) ≠ (3, 1) → (i, j) ≠ (4, 2) → (i, j) ≠ (4, 3) →
        exampleTwoBilin (exampleTwoNewBasis i) (exampleTwoNewBasis j) = 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun i j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Verification of `exampleTwoOp` on each basis vector of `exampleTwoNewBasis`. -/
theorem exampleTwoOp_newBasis :
    exampleTwoOp (exampleTwoNewBasis 0) =
        (4 : ℝ) • exampleTwoNewBasis 0 + (2 : ℝ) • exampleTwoNewBasis 4 ∧
      exampleTwoOp (exampleTwoNewBasis 1) = 0 ∧
      exampleTwoOp (exampleTwoNewBasis 2) =
        (1 / 2 : ℝ) • exampleTwoNewBasis 2 + (1 / 2 : ℝ) • exampleTwoNewBasis 3 ∧
      exampleTwoOp (exampleTwoNewBasis 3) =
        (1 / 2 : ℝ) • exampleTwoNewBasis 2 + (1 / 2 : ℝ) • exampleTwoNewBasis 3 ∧
      exampleTwoOp (exampleTwoNewBasis 4) =
        (2 : ℝ) • exampleTwoNewBasis 0 + exampleTwoNewBasis 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext k; fin_cases k <;> simp <;> norm_num
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp; norm_num
  · ext k; fin_cases k <;> simp; norm_num
  · ext k; fin_cases k <;> simp

/-- Exact 20-arc adjacency characterization for the associated digraph of `exampleTwoOp` on
`exampleTwoBilin` relative to `exampleTwoNewBasis`. -/
theorem exampleTwo_newBasis_associatedDigraph_adj (i j : Fin 5) :
    (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoNewBasis).Adj i j ↔
      (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
        (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
        (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
        (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨
        (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 4) := by
  fin_cases i <;> fin_cases j <;> simp [associatedDigraph_adj]

/-- Total directed arc count (`20`) of `associatedDigraph exampleTwoBilin exampleTwoOp
exampleTwoNewBasis`. -/
theorem exampleTwo_newBasis_associatedDigraph_arcCount :
    (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoNewBasis).arcCount = 20 := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
          (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoNewBasis).Adj p.1 p.2) =
        Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
          (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) ∨
            (p.1 = 0 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 4) ∨
            (p.1 = 4 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) ∨
            (p.1 = 1 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 2) ∨
            (p.1 = 2 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 4) ∨
            (p.1 = 4 ∧ p.2 = 2) ∨ (p.1 = 3 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 4) ∨
            (p.1 = 4 ∧ p.2 = 3) ∨ (p.1 = 4 ∧ p.2 = 4) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact exampleTwo_newBasis_associatedDigraph_adj p.1 p.2
  rw [hfilter]
  decide

/-- The associated digraphs relative to `exampleTwoBasis` (18 arcs) and `exampleTwoNewBasis`
(20 arcs) are not isomorphic. -/
theorem not_iso_associatedDigraph_exampleTwo_newBasis :
    ¬ Nonempty ((associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoBasis).Iso
      (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoNewBasis)) := by
  rintro ⟨ψ⟩
  have hcount :
      (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoNewBasis).arcCount =
        (associatedDigraph exampleTwoBilin exampleTwoOp exampleTwoBasis).arcCount :=
    ψ.arcCount_eq
  rw [exampleTwo_newBasis_associatedDigraph_arcCount,
    exampleTwo_associatedDigraph_arcCount] at hcount
  exact absurd hcount (by decide)

/-- The bases `exampleTwoBasis` and `exampleTwoNewBasis` are not `exampleTwoOp`-equivalent. -/
theorem not_areFEquivalent_exampleTwo_newBasis :
    ¬ AreFEquivalent exampleTwoBilin exampleTwoOp exampleTwoBasis exampleTwoNewBasis :=
  fun h ↦ not_iso_associatedDigraph_exampleTwo_newBasis
    (associatedDigraph_iso_of_areFEquivalent h)

end FiveDimNewBasisExample

/-! ### 4. Three-Dimensional Counterexample to the Converse -/

section RemarkFourOneCounterexample

/-- Standard basis `{v₁, v₂, v₃}` of `Fin 3 → ℝ` (0-indexed as `0, 1, 2`). -/
noncomputable def remarkFourOneBasis : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
  Pi.basisFun ℝ (Fin 3)

/-- Definitional unfolding of `remarkFourOneBasis`. -/
lemma remarkFourOneBasis_def :
    remarkFourOneBasis = Pi.basisFun ℝ (Fin 3) :=
  rfl

/-- Basis vector evaluation of `remarkFourOneBasis`. -/
@[simp]
theorem remarkFourOneBasis_apply (i : Fin 3) :
    remarkFourOneBasis i = Pi.basisFun ℝ (Fin 3) i :=
  rfl

/-- Coordinate representation of `remarkFourOneBasis`. -/
@[simp]
theorem remarkFourOneBasis_repr (x : Fin 3 → ℝ) (i : Fin 3) :
    remarkFourOneBasis.repr x i = x i :=
  rfl

/-- Transformed basis `B' = {w₁, w₂, w₃}` (0-indexed as `0, 1, 2`) of `Fin 3 → ℝ` given by
`w₁ = v₁ + v₂`, `w₂ = v₁ - v₂`, `w₃ = v₃`. -/
noncomputable def remarkFourOneNewBasis : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x ↦ ![x 0 + x 1, x 0 - x 1, x 2]
      invFun := fun y ↦ ![(y 0 + y 1) / 2, (y 0 - y 1) / 2, y 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  remarkFourOneBasis.map e

/-- Definitional unfolding of `remarkFourOneNewBasis`. -/
lemma remarkFourOneNewBasis_def :
    remarkFourOneNewBasis =
      remarkFourOneBasis.map
        { toFun := fun x ↦ ![x 0 + x 1, x 0 - x 1, x 2]
          invFun := fun y ↦ ![(y 0 + y 1) / 2, (y 0 - y 1) / 2, y 2]
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
          left_inv := fun x ↦ by ext i; fin_cases i <;> simp
          right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring } :=
  rfl

/-- Basis vector evaluation of `remarkFourOneNewBasis`. -/
@[simp]
theorem remarkFourOneNewBasis_apply (i : Fin 3) :
    remarkFourOneNewBasis i =
      (![![1, 1, 0], ![1, -1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) i := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [remarkFourOneNewBasis, Module.Basis.map_apply]

/-- Coordinate representation of `remarkFourOneNewBasis`. -/
@[simp]
theorem remarkFourOneNewBasis_repr (x : Fin 3 → ℝ) (i : Fin 3) :
    remarkFourOneNewBasis.repr x i =
      (![(x 0 + x 1) / 2, (x 0 - x 1) / 2, x 2] : Fin 3 → ℝ) i := by
  let c : Fin 3 → ℝ := ![(x 0 + x 1) / 2, (x 0 - x 1) / 2, x 2]
  have hx : x = ∑ j : Fin 3, c j • remarkFourOneNewBasis j := by
    ext k
    fin_cases k <;> simp [c, Fin.sum_univ_three] <;> ring
  have hrepr : remarkFourOneNewBasis.repr x = ∑ j : Fin 3, c j • Finsupp.single j (1 : ℝ) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, Module.Basis.repr_self]
  rw [hrepr]
  fin_cases i <;> simp [c, Fin.sum_univ_three]

/-- Relation between `remarkFourOneNewBasis` (`w₁, w₂, w₃`) and `remarkFourOneBasis` (`v₁, v₂, v₃`).
-/
theorem remarkFourOneNewBasis_spec :
    remarkFourOneNewBasis 0 = remarkFourOneBasis 0 + remarkFourOneBasis 1 ∧
      remarkFourOneNewBasis 1 = remarkFourOneBasis 0 - remarkFourOneBasis 1 ∧
      remarkFourOneNewBasis 2 = remarkFourOneBasis 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;> simp

/-- Bilinear form on `Fin 3 → ℝ` with `⟨v₁, v₁⟩ = ⟨v₂, v₂⟩ = ⟨v₃, v₃⟩ = ⟨v₁, v₂⟩ = 1` and `0` on
all other basis pairs. -/
def remarkFourOneBilin : BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y : Fin 3 → ℝ ↦ x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 0 * y 1)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `remarkFourOneBilin`. -/
lemma remarkFourOneBilin_def :
    remarkFourOneBilin =
      LinearMap.mk₂ ℝ
        (fun x y : Fin 3 → ℝ ↦ x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 0 * y 1)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) :=
  rfl

/-- Pointwise evaluation of `remarkFourOneBilin`. -/
@[simp, grind =]
theorem remarkFourOneBilin_apply (x y : Fin 3 → ℝ) :
    remarkFourOneBilin x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 0 * y 1 :=
  rfl

/-- Verification of `remarkFourOneBilin` on `remarkFourOneBasis`. -/
theorem remarkFourOneBilin_basis :
    remarkFourOneBilin (remarkFourOneBasis 0) (remarkFourOneBasis 0) = 1 ∧
      remarkFourOneBilin (remarkFourOneBasis 1) (remarkFourOneBasis 1) = 1 ∧
      remarkFourOneBilin (remarkFourOneBasis 2) (remarkFourOneBasis 2) = 1 ∧
      remarkFourOneBilin (remarkFourOneBasis 0) (remarkFourOneBasis 1) = 1 ∧
      (∀ i j : Fin 3,
        (i, j) ≠ (0, 0) → (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) → (i, j) ≠ (0, 1) →
        remarkFourOneBilin (remarkFourOneBasis i) (remarkFourOneBasis j) = 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun i j h1 h2 h3 h4 ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Verification of `remarkFourOneBilin` on `remarkFourOneNewBasis`:
`⟨w₁, w₁⟩ = 3`, `⟨w₂, w₂⟩ = ⟨w₃, w₃⟩ = ⟨w₂, w₁⟩ = 1`, `⟨w₁, w₂⟩ = -1`, and `0` on the rest. -/
theorem remarkFourOneBilin_newBasis :
    remarkFourOneBilin (remarkFourOneNewBasis 0) (remarkFourOneNewBasis 0) = 3 ∧
      remarkFourOneBilin (remarkFourOneNewBasis 1) (remarkFourOneNewBasis 1) = 1 ∧
      remarkFourOneBilin (remarkFourOneNewBasis 2) (remarkFourOneNewBasis 2) = 1 ∧
      remarkFourOneBilin (remarkFourOneNewBasis 1) (remarkFourOneNewBasis 0) = 1 ∧
      remarkFourOneBilin (remarkFourOneNewBasis 0) (remarkFourOneNewBasis 1) = -1 ∧
      (∀ i j : Fin 3,
        (i, j) ≠ (0, 0) → (i, j) ≠ (1, 1) → (i, j) ≠ (2, 2) →
        (i, j) ≠ (1, 0) → (i, j) ≠ (0, 1) →
        remarkFourOneBilin (remarkFourOneNewBasis i) (remarkFourOneNewBasis j) = 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun i j h1 h2 h3 h4 h5 ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Adjacency characterization for the zero operator on `remarkFourOneBilin` relative to both
`remarkFourOneBasis` and `remarkFourOneNewBasis`. -/
theorem remarkFourOne_zero_associatedDigraph_adj (i j : Fin 3) :
    ((associatedDigraph remarkFourOneBilin 0 remarkFourOneBasis).Adj i j ↔
      (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
    ((associatedDigraph remarkFourOneBilin 0 remarkFourOneNewBasis).Adj i j ↔
      (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [associatedDigraph_adj]
  · fin_cases i <;> fin_cases j <;> simp [associatedDigraph_adj]; norm_num

/-- Explicit digraph isomorphism between the associated graphs of the zero operator with respect
to `remarkFourOneBasis` and `remarkFourOneNewBasis`. -/
def remarkFourOne_zero_associatedDigraph_iso :
    (associatedDigraph remarkFourOneBilin 0 remarkFourOneBasis).Iso
      (associatedDigraph remarkFourOneBilin 0 remarkFourOneNewBasis) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' := by
    intro i j
    have hadj := remarkFourOne_zero_associatedDigraph_adj i j
    exact hadj.2.trans hadj.1.symm

/-- The specific linear isomorphism sending `v₁ ↦ w₁`, `v₂ ↦ w₃`, `v₃ ↦ w₂` maps
`Set.range remarkFourOneBasis` onto `Set.range remarkFourOneNewBasis` yet fails to preserve
`remarkFourOneBilin` because `⟨v₁, v₃⟩ = 0 ≠ -1 = ⟨w₁, w₂⟩`. -/
theorem remarkFourOne_specific_bijection_not_isometry :
    ∃ φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      φ (remarkFourOneBasis 0) = remarkFourOneNewBasis 0 ∧
        φ (remarkFourOneBasis 1) = remarkFourOneNewBasis 2 ∧
        φ (remarkFourOneBasis 2) = remarkFourOneNewBasis 1 ∧
        φ '' Set.range remarkFourOneBasis = Set.range remarkFourOneNewBasis ∧
        remarkFourOneBilin (remarkFourOneBasis 0) (remarkFourOneBasis 2) = 0 ∧
        remarkFourOneBilin (φ (remarkFourOneBasis 0)) (φ (remarkFourOneBasis 2)) = -1 ∧
        ¬ ∀ x y : Fin 3 → ℝ, remarkFourOneBilin (φ x) (φ y) = remarkFourOneBilin x y := by
  let φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x ↦ ![x 0 + x 2, x 0 - x 2, x 1]
      invFun := fun y ↦ ![(y 0 + y 1) / 2, y 2, (y 0 - y 1) / 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  have h0 : φ (remarkFourOneBasis 0) = remarkFourOneNewBasis 0 := by
    ext k; fin_cases k <;> simp [φ]
  have h1 : φ (remarkFourOneBasis 1) = remarkFourOneNewBasis 2 := by
    ext k; fin_cases k <;> simp [φ]
  have h2 : φ (remarkFourOneBasis 2) = remarkFourOneNewBasis 1 := by
    ext k; fin_cases k <;> simp [φ]
  refine ⟨φ, h0, h1, h2, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact ⟨0, h0.symm⟩
      · exact ⟨2, h1.symm⟩
      · exact ⟨1, h2.symm⟩
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact ⟨remarkFourOneBasis 0, ⟨0, rfl⟩, h0⟩
      · exact ⟨remarkFourOneBasis 2, ⟨2, rfl⟩, h2⟩
      · exact ⟨remarkFourOneBasis 1, ⟨1, rfl⟩, h1⟩
  · norm_num
  · rw [h0, h2]
    norm_num
  · intro hiso
    have h02 := hiso (remarkFourOneBasis 0) (remarkFourOneBasis 2)
    rw [h0, h2] at h02
    norm_num at h02

/-- The bases `remarkFourOneBasis` and `remarkFourOneNewBasis` are not `0`-equivalent on
`(Fin 3 → ℝ, remarkFourOneBilin)`, providing a counterexample to the converse of graph
isomorphism under `f`-equivalence. -/
theorem not_areFEquivalent_remarkFourOne :
    ¬ AreFEquivalent remarkFourOneBilin 0 remarkFourOneBasis remarkFourOneNewBasis := by
  rintro ⟨φ, himg, -⟩
  have hw0 : remarkFourOneNewBasis 0 ∈ φ '' Set.range remarkFourOneBasis :=
    himg ▸ ⟨0, rfl⟩
  rcases hw0 with ⟨u, ⟨i, rfl⟩, hi⟩
  have hdiag :
      remarkFourOneBilin (φ (remarkFourOneBasis i)) (φ (remarkFourOneBasis i)) =
        remarkFourOneBilin (remarkFourOneBasis i) (remarkFourOneBasis i) :=
    φ.map_app (remarkFourOneBasis i) (remarkFourOneBasis i)
  rw [hi] at hdiag
  have hlhs : remarkFourOneBilin (remarkFourOneNewBasis 0) (remarkFourOneNewBasis 0) = 3 := by
    norm_num
  have hrhs : remarkFourOneBilin (remarkFourOneBasis i) (remarkFourOneBasis i) = 1 := by
    fin_cases i <;> norm_num
  linarith

end RemarkFourOneCounterexample

end Papers.arxiv_2401_12916
