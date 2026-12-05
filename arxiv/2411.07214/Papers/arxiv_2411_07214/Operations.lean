module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.UnifiedDegree

import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

/-!
# Unified Characteristic Polynomials Under Hypergraph Operations

Formalizes Section 8 of R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), together with the
principal-deletion characteristic polynomial notation from Section 2:

1. **Principal-deletion matrices and disjoint unions**: `unifiedMatrixDelete`,
   `unifiedCharpolyDelete`, binary `disjointUnion`, indexed finite `sigmaDisjointUnion`, and the
   multiplicative characteristic polynomial formulas `unifiedCharpoly_disjointUnion` and
   `unifiedCharpoly_sigmaDisjointUnion`, together with associated-graph deletion characteristic
   polynomial bridges `charpoly_induce_assocGraph_eq_unifiedCharpolyDelete` and
   `charpoly_induce_ne_assocGraph_eq_unifiedCharpolyDelete`.

All results are proved in Lean with standard axioms.

## Main declarations

- `unifiedMatrixDelete`, `unifiedCharpolyDelete`, `unifiedCharpolyDelete_empty`,
  `charpoly_induce_assocGraph_eq_unifiedCharpolyDelete`,
  `charpoly_induce_ne_assocGraph_eq_unifiedCharpolyDelete`.
- `disjointUnion`, `sigmaDisjointUnion`, `unifiedCharpoly_disjointUnion`,
  `unifiedCharpoly_sigmaDisjointUnion`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`):
  - Section 2 (`\label{sec2}`, line 104): principal-deletion submatrix `M(D | D)`.
  - Section 8 (`\label{sec8}`, lines 753--758): disjoint-union characteristic polynomial.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Polynomial BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Section8

/-! ### 1. Principal-Deletion Characteristic Polynomials and Disjoint Unions -/

section PrincipalDeleteAndUnion

variable {V E : Type*}

/-- The principal submatrix $\mathbf{U}(H)(D \mid D)$ obtained by deleting the rows and columns in
`D : Finset (unifiedIndex H)` from `unifiedMatrix R H`. -/
noncomputable def unifiedMatrixDelete (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    (D : Finset (unifiedIndex H)) :
    Matrix {S : unifiedIndex H // S ∉ D} {S : unifiedIndex H // S ∉ D} R :=
  (unifiedMatrix R H).submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `unifiedMatrixDelete`. -/
lemma unifiedMatrixDelete_def (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    (D : Finset (unifiedIndex H)) :
    unifiedMatrixDelete R H D = (unifiedMatrix R H).submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `unifiedMatrixDelete`. -/
@[simp, grind =]
lemma unifiedMatrixDelete_apply (R : Type*) [Semiring R] (H : MultiHypergraph V E)
    (D : Finset (unifiedIndex H)) (S S' : {S : unifiedIndex H // S ∉ D}) :
    unifiedMatrixDelete R H D S S' = unifiedMatrix R H S.1 S'.1 := rfl

/-- The characteristic polynomial $P_{\mathbf{U}(H)(D \mid D)}(x)$ of the principal-deletion
submatrix `unifiedMatrixDelete R H D`. -/
noncomputable def unifiedCharpolyDelete (R : Type*) [CommRing R] (H : MultiHypergraph V E)
    (D : Finset (unifiedIndex H)) : R[X] :=
  let _ := Classical.decEq (unifiedIndex H)
  let _ : Fintype {S : unifiedIndex H // S ∉ D} :=
    Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)
  (unifiedMatrixDelete R H D).charpoly

/-- Definitional unfolding of `unifiedCharpolyDelete`. -/
lemma unifiedCharpolyDelete_def (R : Type*) [CommRing R] (H : MultiHypergraph V E)
    (D : Finset (unifiedIndex H)) :
    unifiedCharpolyDelete R H D =
      let _ := Classical.decEq (unifiedIndex H)
      let _ : Fintype {S : unifiedIndex H // S ∉ D} :=
        Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)
      (unifiedMatrixDelete R H D).charpoly := rfl

/-- Deleting the empty index set recovers `unifiedCharpoly R H`. -/
@[simp, grind =]
theorem unifiedCharpolyDelete_empty (R : Type*) [CommRing R] (H : MultiHypergraph V E) :
    unifiedCharpolyDelete R H ∅ = unifiedCharpoly R H := by
  classical
  let e : {S : unifiedIndex H // S ∉ (∅ : Finset (unifiedIndex H))} ≃ unifiedIndex H :=
    { toFun := Subtype.val
      invFun := fun S ↦ ⟨S, Finset.notMem_empty S⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [unifiedCharpolyDelete_def, unifiedCharpoly_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  have hre :
      (let _ : Fintype {S : unifiedIndex H // S ∉ (∅ : Finset (unifiedIndex H))} :=
        Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ (∅ : Finset (unifiedIndex H)))
       (unifiedMatrixDelete R H ∅).charpoly) = (unifiedMatrix R H).charpoly := by
    let _ : Fintype {S : unifiedIndex H // S ∉ (∅ : Finset (unifiedIndex H))} :=
      Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ (∅ : Finset (unifiedIndex H)))
    rw [← Matrix.charpoly_reindex e]
    congr 1
  exact hre

/-- Helper equivalence for reindexing `{S : unifiedIndex H // S ∉ D}` into `{S // S ∉ D}` when
converting between `unifiedCharpolyDelete` and `assocGraph` induced characteristic polynomials. -/
lemma charpoly_induce_assocGraph_eq_unifiedCharpolyDelete (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} (hH : IsSimple H) (D : Finset (unifiedIndex H))
    [DecidableRel ((assocGraph H).induce {S : unifiedIndex H | S ∉ D}).Adj] :
    let _ := Classical.decEq (unifiedIndex H)
    let _ : Fintype ↑({S : unifiedIndex H | S ∉ D} : Set (unifiedIndex H)) :=
      Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)
    (((assocGraph H).induce {S : unifiedIndex H | S ∉ D}).adjMatrix R).charpoly =
      unifiedCharpolyDelete R H D := by
  classical
  intro _ _
  let e : ↑({S : unifiedIndex H | S ∉ D} : Set (unifiedIndex H)) ≃
      {S : unifiedIndex H // S ∉ D} :=
    { toFun := fun S ↦ ⟨S.1, S.2⟩
      invFun := fun S ↦ ⟨S.1, S.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmat :
      let _ : Fintype {S : unifiedIndex H // S ∉ D} :=
        Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)
      (((assocGraph H).induce {S : unifiedIndex H | S ∉ D}).adjMatrix R).reindex e e =
        unifiedMatrixDelete R H D := by
    ext S S'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.induce_adj, unifiedMatrixDelete_apply]
    have hM := congrFun (congrFun (adjMatrix_assocGraph_eq_unifiedMatrix R hH) S.1) S'.1
    rw [SimpleGraph.adjMatrix_apply] at hM
    rw [← hM]
    change (if (assocGraph H).Adj (e.symm S).1 (e.symm S').1 then (1 : R) else 0) =
      if (assocGraph H).Adj S.1 S'.1 then 1 else 0
    rfl
  rw [unifiedCharpolyDelete_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance]
  let _ : Fintype {S : unifiedIndex H // S ∉ D} :=
    Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ D)
  rw [← hmat, Matrix.charpoly_reindex e]

/-- Helper specializing `charpoly_induce_assocGraph_eq_unifiedCharpolyDelete` to a singleton
deletion `{a}`. -/
lemma charpoly_induce_ne_assocGraph_eq_unifiedCharpolyDelete (R : Type*) [CommRing R]
    {H : MultiHypergraph V E} (hH : IsSimple H) (a : unifiedIndex H)
    [DecidableRel ((assocGraph H).induce {S : unifiedIndex H | S ≠ a}).Adj] :
    let _ := Classical.decEq (unifiedIndex H)
    let _ : Fintype ↑({S : unifiedIndex H | S ≠ a} : Set (unifiedIndex H)) :=
      Subtype.fintype (fun S : unifiedIndex H ↦ S ≠ a)
    (((assocGraph H).induce {S : unifiedIndex H | S ≠ a}).adjMatrix R).charpoly =
      unifiedCharpolyDelete R H {a} := by
  classical
  intro _ _
  let _ : Fintype ↑({S : unifiedIndex H | S ∉ ({a} : Finset (unifiedIndex H))} :
      Set (unifiedIndex H)) :=
    Subtype.fintype (fun S : unifiedIndex H ↦ S ∉ ({a} : Finset (unifiedIndex H)))
  let e : ↑({S : unifiedIndex H | S ≠ a} : Set (unifiedIndex H)) ≃
      ↑({S : unifiedIndex H | S ∉ ({a} : Finset (unifiedIndex H))} : Set (unifiedIndex H)) :=
    { toFun := fun S ↦ ⟨S.1, Finset.notMem_singleton.mpr S.2⟩
      invFun := fun S ↦ ⟨S.1, Finset.notMem_singleton.mp S.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 := charpoly_induce_assocGraph_eq_unifiedCharpolyDelete R hH ({a} : Finset _)
  have hre :
      (((assocGraph H).induce {S : unifiedIndex H | S ≠ a}).adjMatrix R).charpoly =
        (((assocGraph H).induce
          {S : unifiedIndex H | S ∉ ({a} : Finset (unifiedIndex H))}).adjMatrix R).charpoly := by
    rw [← Matrix.charpoly_reindex e]
    congr 1
    ext S S'
    change (if (SimpleGraph.induce {S | S ≠ a} (assocGraph H)).Adj (e.symm S) (e.symm S')
        then (1 : R) else 0) =
      if (SimpleGraph.induce {S | S ∉ ({a} : Finset _)} (assocGraph H)).Adj S S' then 1 else 0
    have hiff : (SimpleGraph.induce {S | S ≠ a} (assocGraph H)).Adj (e.symm S) (e.symm S') ↔
        (SimpleGraph.induce {S | S ∉ ({a} : Finset _)} (assocGraph H)).Adj S S' := by
      simp only [SimpleGraph.induce_adj]
      rfl
    by_cases hadj : (SimpleGraph.induce {S | S ∉ ({a} : Finset _)} (assocGraph H)).Adj S S'
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hadj)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hadj (hiff.mp h)).elim,
        ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]
  exact hre.trans h1

/-- Binary disjoint union $H_1 \dot{\cup} H_2$ of two multi-hypergraphs on `V₁ ⊕ V₂` and
`E₁ ⊕ E₂`. -/
def disjointUnion {V₁ E₁ V₂ E₂ : Type*} (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) : MultiHypergraph (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  verts := H₁.verts.disjSum H₂.verts
  edges := H₁.edges.disjSum H₂.edges
  inc
    | Sum.inl e => (H₁.inc e).map ⟨Sum.inl, Sum.inl_injective⟩
    | Sum.inr e => (H₂.inc e).map ⟨Sum.inr, Sum.inr_injective⟩
  inc_subset_verts := by
    rintro (e | e) he x hx
    · rw [Finset.mem_map] at hx
      rcases hx with ⟨v, hv, rfl⟩
      exact Finset.inl_mem_disjSum.mpr
        (H₁.inc_subset_verts (Finset.inl_mem_disjSum.mp he) hv)
    · rw [Finset.mem_map] at hx
      rcases hx with ⟨v, hv, rfl⟩
      exact Finset.inr_mem_disjSum.mpr
        (H₂.inc_subset_verts (Finset.inr_mem_disjSum.mp he) hv)
  inc_eq_empty_of_notMem := by
    rintro (e | e) he
    · have he1 : e ∉ H₁.edges := fun h ↦ he (Finset.inl_mem_disjSum.mpr h)
      dsimp only
      rw [H₁.inc_eq_empty_of_notMem he1, Finset.map_empty]
    · have he2 : e ∉ H₂.edges := fun h ↦ he (Finset.inr_mem_disjSum.mpr h)
      dsimp only
      rw [H₂.inc_eq_empty_of_notMem he2, Finset.map_empty]

/-- Definitional unfolding of `disjointUnion`. -/
lemma disjointUnion_def {V₁ E₁ V₂ E₂ : Type*} (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) :
    (disjointUnion H₁ H₂).verts = H₁.verts.disjSum H₂.verts ∧
      (disjointUnion H₁ H₂).edges = H₁.edges.disjSum H₂.edges ∧
      (∀ e : E₁, (disjointUnion H₁ H₂).inc (.inl e) =
        (H₁.inc e).map ⟨Sum.inl, Sum.inl_injective⟩) ∧
      (∀ e : E₂, (disjointUnion H₁ H₂).inc (.inr e) =
        (H₂.inc e).map ⟨Sum.inr, Sum.inr_injective⟩) :=
  ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma disjointUnion_verts {V₁ E₁ V₂ E₂ : Type*} (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) :
    (disjointUnion H₁ H₂).verts = H₁.verts.disjSum H₂.verts := rfl

@[simp, grind =]
lemma disjointUnion_edges {V₁ E₁ V₂ E₂ : Type*} (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) :
    (disjointUnion H₁ H₂).edges = H₁.edges.disjSum H₂.edges := rfl

@[simp, grind =]
lemma disjointUnion_inc_inl {V₁ E₁ V₂ E₂ : Type*} (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) (e : E₁) :
    (disjointUnion H₁ H₂).inc (.inl e) = (H₁.inc e).map ⟨Sum.inl, Sum.inl_injective⟩ := rfl

@[simp, grind =]
lemma disjointUnion_inc_inr {V₁ E₁ V₂ E₂ : Type*} (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) (e : E₂) :
    (disjointUnion H₁ H₂).inc (.inr e) = (H₂.inc e).map ⟨Sum.inr, Sum.inr_injective⟩ := rfl

/-- Indexed finite disjoint union $\dot{\bigcup}_{i \in \iota} H_i$ on dependent sums
`Σ i, V i` and `Σ i, E i`. -/
def sigmaDisjointUnion {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) :
    MultiHypergraph (Σ i, V i) (Σ i, E i) where
  verts := Finset.univ.sigma fun i ↦ (H i).verts
  edges := Finset.univ.sigma fun i ↦ (H i).edges
  inc e := ((H e.1).inc e.2).map
    ⟨fun v ↦ ⟨e.1, v⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  inc_subset_verts e he x hx := by
    rw [Finset.mem_map] at hx
    rcases hx with ⟨v, hv, rfl⟩
    have he2 : e.2 ∈ (H e.1).edges := (Finset.mem_sigma.mp he).2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (H e.1).inc_subset_verts he2 hv⟩
  inc_eq_empty_of_notMem e he := by
    have he2 : e.2 ∉ (H e.1).edges := fun h ↦
      he (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, h⟩)
    rw [(H e.1).inc_eq_empty_of_notMem he2, Finset.map_empty]

/-- Definitional unfolding of `sigmaDisjointUnion`. -/
lemma sigmaDisjointUnion_def {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) :
    (sigmaDisjointUnion H).verts = (Finset.univ.sigma fun i ↦ (H i).verts) ∧
      (sigmaDisjointUnion H).edges = (Finset.univ.sigma fun i ↦ (H i).edges) ∧
      ∀ e : Σ i, E i, (sigmaDisjointUnion H).inc e = ((H e.1).inc e.2).map
        ⟨fun v ↦ ⟨e.1, v⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma sigmaDisjointUnion_verts {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) :
    (sigmaDisjointUnion H).verts = Finset.univ.sigma fun i ↦ (H i).verts := rfl

@[simp, grind =]
lemma sigmaDisjointUnion_edges {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) :
    (sigmaDisjointUnion H).edges = Finset.univ.sigma fun i ↦ (H i).edges := rfl

@[simp, grind =]
lemma sigmaDisjointUnion_inc {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) (e : Σ i, E i) :
    (sigmaDisjointUnion H).inc e = ((H e.1).inc e.2).map
      ⟨fun v ↦ ⟨e.1, v⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ := rfl

private lemma mem_unifiedIndex_disjointUnion_inl {V₁ E₁ V₂ E₂ : Type*}
    (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂) {S : Finset V₁}
    (hS : S ∈ unifiedIndex H₁) :
    S.map ⟨Sum.inl, Sum.inl_injective⟩ ∈ unifiedIndex (disjointUnion H₁ H₂) := by
  rw [mem_unifiedIndex_iff] at hS ⊢
  rcases hS with ⟨v, hv, rfl⟩ | ⟨e, he, hSne, hSsub⟩
  · left
    exact ⟨.inl v, Finset.inl_mem_disjSum.mpr hv, Finset.map_singleton _ _⟩
  · right
    refine ⟨.inl e, Finset.inl_mem_disjSum.mpr he, Finset.Nonempty.map hSne, ?_⟩
    rw [disjointUnion_inc_inl, Finset.map_ssubset_map]
    exact hSsub

private lemma mem_unifiedIndex_disjointUnion_inr {V₁ E₁ V₂ E₂ : Type*}
    (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂) {S : Finset V₂}
    (hS : S ∈ unifiedIndex H₂) :
    S.map ⟨Sum.inr, Sum.inr_injective⟩ ∈ unifiedIndex (disjointUnion H₁ H₂) := by
  rw [mem_unifiedIndex_iff] at hS ⊢
  rcases hS with ⟨v, hv, rfl⟩ | ⟨e, he, hSne, hSsub⟩
  · left
    exact ⟨.inr v, Finset.inr_mem_disjSum.mpr hv, Finset.map_singleton _ _⟩
  · right
    refine ⟨.inr e, Finset.inr_mem_disjSum.mpr he, Finset.Nonempty.map hSne, ?_⟩
    rw [disjointUnion_inc_inr, Finset.map_ssubset_map]
    exact hSsub

private lemma edgeMult_disjointUnion_inl {V₁ E₁ V₂ E₂ : Type*} (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) {S : Finset V₁} (hS : S.Nonempty) :
    edgeMult (disjointUnion H₁ H₂) (S.map ⟨Sum.inl, Sum.inl_injective⟩) = edgeMult H₁ S := by
  classical
  rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  refine Finset.card_bij (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨_, hinc⟩
      cases e with
      | inl e₁ => exact e₁
      | inr e₂ =>
        exfalso
        obtain ⟨v, hv⟩ := hS
        have hv' : Sum.inl v ∈ (disjointUnion H₁ H₂).inc (.inr e₂) :=
          hinc ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
        rw [disjointUnion_inc_inr, Finset.mem_map] at hv'
        rcases hv' with ⟨_, _, hcon⟩
        exact Sum.inr_ne_inl hcon)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun e₁ he₁ ↦ ?_)
  · rcases Finset.mem_filter.mp he with ⟨heE, hinc⟩
    cases e with
    | inl e₁ =>
      refine Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mp heE, ?_⟩
      rw [disjointUnion_inc_inl] at hinc
      exact (Finset.map_inj (f := ⟨Sum.inl, Sum.inl_injective⟩)).mp hinc
    | inr e₂ =>
      exfalso
      obtain ⟨v, hv⟩ := hS
      have hv' : Sum.inl v ∈ (disjointUnion H₁ H₂).inc (.inr e₂) :=
        hinc ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rw [disjointUnion_inc_inr, Finset.mem_map] at hv'
      rcases hv' with ⟨_, _, hcon⟩
      exact Sum.inr_ne_inl hcon
  · rcases Finset.mem_filter.mp he₁ with ⟨_, hinc₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨_, hinc₂⟩
    cases e₁ with
    | inl a₁ =>
      cases e₂ with
      | inl a₂ => exact congrArg Sum.inl h
      | inr b₂ =>
        exfalso
        obtain ⟨v, hv⟩ := hS
        have hv' : Sum.inl v ∈ (disjointUnion H₁ H₂).inc (.inr b₂) :=
          hinc₂ ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
        rw [disjointUnion_inc_inr, Finset.mem_map] at hv'
        rcases hv' with ⟨_, _, hcon⟩
        exact Sum.inr_ne_inl hcon
    | inr b₁ =>
      exfalso
      obtain ⟨v, hv⟩ := hS
      have hv' : Sum.inl v ∈ (disjointUnion H₁ H₂).inc (.inr b₁) :=
        hinc₁ ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rw [disjointUnion_inc_inr, Finset.mem_map] at hv'
      rcases hv' with ⟨_, _, hcon⟩
      exact Sum.inr_ne_inl hcon
  · rcases Finset.mem_filter.mp he₁ with ⟨heE, hinc⟩
    refine ⟨.inl e₁, Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mpr heE, ?_⟩, rfl⟩
    rw [disjointUnion_inc_inl, hinc]

private lemma edgeMult_disjointUnion_inr {V₁ E₁ V₂ E₂ : Type*} (H₁ : MultiHypergraph V₁ E₁)
    (H₂ : MultiHypergraph V₂ E₂) {S : Finset V₂} (hS : S.Nonempty) :
    edgeMult (disjointUnion H₁ H₂) (S.map ⟨Sum.inr, Sum.inr_injective⟩) = edgeMult H₂ S := by
  classical
  rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  refine Finset.card_bij (fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨_, hinc⟩
      cases e with
      | inl e₁ =>
        exfalso
        obtain ⟨v, hv⟩ := hS
        have hv' : Sum.inr v ∈ (disjointUnion H₁ H₂).inc (.inl e₁) :=
          hinc ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
        rw [disjointUnion_inc_inl, Finset.mem_map] at hv'
        rcases hv' with ⟨_, _, hcon⟩
        exact Sum.inl_ne_inr hcon
      | inr e₂ => exact e₂)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun e₂ he₂ ↦ ?_)
  · rcases Finset.mem_filter.mp he with ⟨heE, hinc⟩
    cases e with
    | inl e₁ =>
      exfalso
      obtain ⟨v, hv⟩ := hS
      have hv' : Sum.inr v ∈ (disjointUnion H₁ H₂).inc (.inl e₁) :=
        hinc ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rw [disjointUnion_inc_inl, Finset.mem_map] at hv'
      rcases hv' with ⟨_, _, hcon⟩
      exact Sum.inl_ne_inr hcon
    | inr e₂ =>
      refine Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mp heE, ?_⟩
      rw [disjointUnion_inc_inr] at hinc
      exact (Finset.map_inj (f := ⟨Sum.inr, Sum.inr_injective⟩)).mp hinc
  · rcases Finset.mem_filter.mp he₁ with ⟨_, hinc₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨_, hinc₂⟩
    cases e₁ with
    | inl a₁ =>
      exfalso
      obtain ⟨v, hv⟩ := hS
      have hv' : Sum.inr v ∈ (disjointUnion H₁ H₂).inc (.inl a₁) :=
        hinc₁ ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rw [disjointUnion_inc_inl, Finset.mem_map] at hv'
      rcases hv' with ⟨_, _, hcon⟩
      exact Sum.inl_ne_inr hcon
    | inr b₁ =>
      cases e₂ with
      | inl a₂ =>
        exfalso
        obtain ⟨v, hv⟩ := hS
        have hv' : Sum.inr v ∈ (disjointUnion H₁ H₂).inc (.inl a₂) :=
          hinc₂ ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
        rw [disjointUnion_inc_inl, Finset.mem_map] at hv'
        rcases hv' with ⟨_, _, hcon⟩
        exact Sum.inl_ne_inr hcon
      | inr b₂ => exact congrArg Sum.inr h
  · rcases Finset.mem_filter.mp he₂ with ⟨heE, hinc⟩
    refine ⟨.inr e₂, Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mpr heE, ?_⟩, rfl⟩
    rw [disjointUnion_inc_inr, hinc]

private noncomputable def unifiedIndexDisjointUnionEquiv {V₁ E₁ V₂ E₂ : Type*}
    (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂) :
    unifiedIndex H₁ ⊕ unifiedIndex H₂ ≃ unifiedIndex (disjointUnion H₁ H₂) where
  toFun
    | Sum.inl S => ⟨S.1.map ⟨Sum.inl, Sum.inl_injective⟩,
        mem_unifiedIndex_disjointUnion_inl H₁ H₂ S.2⟩
    | Sum.inr S => ⟨S.1.map ⟨Sum.inr, Sum.inr_injective⟩,
        mem_unifiedIndex_disjointUnion_inr H₁ H₂ S.2⟩
  invFun T := by
    classical
    exact if h1 : T.1.toLeft.Nonempty then
      Sum.inl ⟨T.1.toLeft, by
        rcases mem_unifiedIndex_iff.mp T.2 with ⟨x, hx, hT⟩ | ⟨e, he, _, hTsub⟩
        · cases x with
          | inl v =>
            have hL : T.1.toLeft = {v} := by
              ext z
              rw [Finset.mem_toLeft, hT, Finset.mem_singleton, Finset.mem_singleton]
              exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
            rw [hL]
            exact singleton_mem_unifiedIndex_iff.mpr (Finset.inl_mem_disjSum.mp hx)
          | inr w =>
            exfalso
            obtain ⟨v, hv⟩ := h1
            have hv' : Sum.inl v ∈ T.1 := Finset.mem_toLeft.mp hv
            rw [hT, Finset.mem_singleton] at hv'
            exact Sum.inl_ne_inr hv'
        · cases e with
          | inl e₁ =>
            refine mem_unifiedIndex_iff.mpr (Or.inr ⟨e₁, Finset.inl_mem_disjSum.mp he, h1, ?_⟩)
            change T.1 ⊂ (H₁.inc e₁).map ⟨Sum.inl, Sum.inl_injective⟩ at hTsub
            have hTsub' : T.1 ⊆ (H₁.inc e₁).map ⟨Sum.inl, Sum.inl_injective⟩ := hTsub.subset
            have hne : T.1 ≠ (H₁.inc e₁).map ⟨Sum.inl, Sum.inl_injective⟩ := hTsub.ne
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun v hv ↦ ?_, fun heq ↦ hne ?_⟩
            · have hv' : Sum.inl v ∈ (H₁.inc e₁).map ⟨Sum.inl, Sum.inl_injective⟩ :=
                hTsub' (Finset.mem_toLeft.mp hv)
              rw [Finset.mem_map] at hv'
              rcases hv' with ⟨w, hw, hwv⟩
              exact Sum.inl.inj hwv ▸ hw
            · ext x
              cases x with
              | inl v =>
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
                  exists_eq_right]
                rw [← Finset.mem_toLeft, heq]
              | inr w =>
                have hnot : Sum.inr w ∉ (H₁.inc e₁).map ⟨Sum.inl, Sum.inl_injective⟩ := by
                  simp
                exact iff_of_false (fun hw ↦ hnot (hTsub' hw)) hnot
          | inr e₂ =>
            exfalso
            obtain ⟨v, hv⟩ := h1
            have hv' : Sum.inl v ∈ (disjointUnion H₁ H₂).inc (.inr e₂) :=
              hTsub.subset (Finset.mem_toLeft.mp hv)
            rw [disjointUnion_inc_inr, Finset.mem_map] at hv'
            rcases hv' with ⟨_, _, hcon⟩
            exact Sum.inr_ne_inl hcon⟩
    else
      Sum.inr ⟨T.1.toRight, by
        have h2 : T.1.toRight.Nonempty := by
          obtain ⟨x, hx⟩ := nonempty_of_mem_unifiedIndex T.2
          cases x with
          | inl v => exact (h1 ⟨v, Finset.mem_toLeft.mpr hx⟩).elim
          | inr w => exact ⟨w, Finset.mem_toRight.mpr hx⟩
        rcases mem_unifiedIndex_iff.mp T.2 with ⟨x, hx, hT⟩ | ⟨e, he, _, hTsub⟩
        · cases x with
          | inl v =>
            exfalso
            exact h1 ⟨v, Finset.mem_toLeft.mpr (hT ▸ Finset.mem_singleton_self _)⟩
          | inr w =>
            have hR : T.1.toRight = {w} := by
              ext z
              rw [Finset.mem_toRight, hT, Finset.mem_singleton, Finset.mem_singleton]
              exact ⟨Sum.inr.inj, congrArg Sum.inr⟩
            rw [hR]
            exact singleton_mem_unifiedIndex_iff.mpr (Finset.inr_mem_disjSum.mp hx)
        · cases e with
          | inl e₁ =>
            exfalso
            obtain ⟨w, hw⟩ := h2
            have hw' : Sum.inr w ∈ (disjointUnion H₁ H₂).inc (.inl e₁) :=
              hTsub.subset (Finset.mem_toRight.mp hw)
            rw [disjointUnion_inc_inl, Finset.mem_map] at hw'
            rcases hw' with ⟨_, _, hcon⟩
            exact Sum.inl_ne_inr hcon
          | inr e₂ =>
            refine mem_unifiedIndex_iff.mpr (Or.inr ⟨e₂, Finset.inr_mem_disjSum.mp he, h2, ?_⟩)
            change T.1 ⊂ (H₂.inc e₂).map ⟨Sum.inr, Sum.inr_injective⟩ at hTsub
            have hTsub' : T.1 ⊆ (H₂.inc e₂).map ⟨Sum.inr, Sum.inr_injective⟩ := hTsub.subset
            have hne : T.1 ≠ (H₂.inc e₂).map ⟨Sum.inr, Sum.inr_injective⟩ := hTsub.ne
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun w hw ↦ ?_, fun heq ↦ hne ?_⟩
            · have hw' : Sum.inr w ∈ (H₂.inc e₂).map ⟨Sum.inr, Sum.inr_injective⟩ :=
                hTsub' (Finset.mem_toRight.mp hw)
              rw [Finset.mem_map] at hw'
              rcases hw' with ⟨z, hz, hzw⟩
              exact Sum.inr.inj hzw ▸ hz
            · ext x
              cases x with
              | inl v =>
                have hnot : Sum.inl v ∉ (H₂.inc e₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
                  simp
                exact iff_of_false (fun hv ↦ hnot (hTsub' hv)) hnot
              | inr w =>
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
                  exists_eq_right]
                rw [← Finset.mem_toRight, heq]⟩
  left_inv S := by
    classical
    cases S with
    | inl S₁ =>
      have hne : ((S₁.1.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V₁ ⊕ V₂))).toLeft.Nonempty := by
        simpa [Finset.Nonempty] using nonempty_of_mem_unifiedIndex S₁.2
      simp only [dite_eq_left hne]
      congr 1
      ext v
      simp
    | inr S₂ =>
      have hnot :
          ¬ ((S₂.1.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V₁ ⊕ V₂))).toLeft.Nonempty := by
        simp [Finset.Nonempty]
      simp only [dite_eq_right hnot]
      congr 1
      ext w
      simp
  right_inv T := by
    classical
    by_cases h1 : T.1.toLeft.Nonempty
    · simp only [dite_eq_left h1]
      ext x
      cases x with
      | inl v => simp
      | inr w =>
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
          exists_false, false_iff]
        intro hw
        rcases mem_unifiedIndex_iff.mp T.2 with ⟨z, _, hT⟩ | ⟨e, _, _, hTsub⟩
        · obtain ⟨v, hv⟩ := h1
          have hvT : Sum.inl v ∈ T.1 := Finset.mem_toLeft.mp hv
          rw [hT, Finset.mem_singleton] at hvT hw
          exact Sum.inl_ne_inr (hvT.trans hw.symm)
        · cases e with
          | inl e₁ =>
            change T.1 ⊂ (H₁.inc e₁).map ⟨Sum.inl, Sum.inl_injective⟩ at hTsub
            have hw' := hTsub.subset hw
            rw [Finset.mem_map] at hw'
            rcases hw' with ⟨_, _, hcon⟩
            exact Sum.inl_ne_inr hcon
          | inr e₂ =>
            obtain ⟨v, hv⟩ := h1
            change T.1 ⊂ (H₂.inc e₂).map ⟨Sum.inr, Sum.inr_injective⟩ at hTsub
            have hv' := hTsub.subset (Finset.mem_toLeft.mp hv)
            rw [Finset.mem_map] at hv'
            rcases hv' with ⟨_, _, hcon⟩
            exact Sum.inr_ne_inl hcon
    · simp only [dite_eq_right h1]
      ext x
      cases x with
      | inl v =>
        rw [Finset.mem_map]
        refine ⟨fun ⟨_, _, h⟩ ↦ absurd h Sum.inr_ne_inl, fun hv ↦ ?_⟩
        exact (h1 ⟨v, Finset.mem_toLeft.mpr hv⟩).elim
      | inr w => simp

/-- **Disjoint union characteristic polynomial (binary)**: over any commutative ring `R`,
`unifiedCharpoly R (disjointUnion H₁ H₂) = unifiedCharpoly R H₁ * unifiedCharpoly R H₂`. -/
theorem unifiedCharpoly_disjointUnion {R V₁ E₁ V₂ E₂ : Type*} [CommRing R]
    (H₁ : MultiHypergraph V₁ E₁) (H₂ : MultiHypergraph V₂ E₂) :
    unifiedCharpoly R (disjointUnion H₁ H₂) = unifiedCharpoly R H₁ * unifiedCharpoly R H₂ := by
  classical
  let e := unifiedIndexDisjointUnionEquiv H₁ H₂
  have hmat :
      (unifiedMatrix R (disjointUnion H₁ H₂)).reindex e.symm e.symm =
        Matrix.fromBlocks (unifiedMatrix R H₁) 0 0 (unifiedMatrix R H₂) := by
    ext (S₁ | S₂) (S₁' | S₂')
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁]
      rw [unifiedMatrix_apply, unifiedMatrix_apply,
        Subsingleton.elim (Classical.decEq (unifiedIndex (disjointUnion H₁ H₂))) inferInstance,
        Subsingleton.elim (Classical.decEq (unifiedIndex H₁)) inferInstance,
        Subsingleton.elim (Classical.decEq (V₁ ⊕ V₂)) inferInstance,
        Subsingleton.elim (Classical.decEq V₁) inferInstance]
      by_cases hS : S₁ = S₁'
      · subst hS
        have hcard : #(e (.inl S₁)).1 = #S₁.1 := Finset.card_map _
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hcard]
        by_cases h1 : #S₁.1 = 1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
          have hmem : (e (.inl S₁)).1 = S₁.1.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
          rw [hmem, edgeMult_disjointUnion_inl H₁ H₂ (nonempty_of_mem_unifiedIndex S₁.2)]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      · have hene : e (.inl S₁) ≠ e (.inl S₁') := fun h ↦ hS (Sum.inl.inj (e.injective h))
        rw [ite_eq_right_iff.mpr fun h ↦ (hene h).elim, ite_eq_right_iff.mpr fun h ↦ (hS h).elim]
        have hdj : Disjoint (e (.inl S₁)).1 (e (.inl S₁')).1 ↔ Disjoint S₁.1 S₁'.1 :=
          Finset.disjoint_map _
        rw [Subsingleton.elim (Classical.dec (Disjoint (e (.inl S₁)).1 (e (.inl S₁')).1))
            inferInstance,
          Subsingleton.elim (Classical.dec (Disjoint S₁.1 S₁'.1)) inferInstance]
        by_cases hd : Disjoint S₁.1 S₁'.1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hdj.mpr hd)).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
          have hun : (e (.inl S₁)).1 ∪ (e (.inl S₁')).1 =
              (S₁.1 ∪ S₁'.1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
            change S₁.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                S₁'.1.map ⟨Sum.inl, Sum.inl_injective⟩ = _
            rw [Finset.map_union]
          rw [hun, edgeMult_disjointUnion_inl H₁ H₂ ((nonempty_of_mem_unifiedIndex S₁.2).mono
            Finset.subset_union_left)]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hd (hdj.mp h)).elim,
            ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hdisj : Disjoint (e (.inl S₁)).1 (e (.inr S₂')).1 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        change x ∈ S₁.1.map ⟨Sum.inl, Sum.inl_injective⟩ at hx1
        change x ∈ S₂'.1.map ⟨Sum.inr, Sum.inr_injective⟩ at hx2
        rw [Finset.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, hcon⟩
        exact Sum.inr_ne_inl hcon
      rw [unifiedMatrix_apply_of_disjoint R (disjointUnion H₁ H₂) hdisj,
        Subsingleton.elim (Classical.decEq (V₁ ⊕ V₂)) inferInstance]
      suffices edgeMult (disjointUnion H₁ H₂) ((e (.inl S₁)).1 ∪ (e (.inr S₂')).1) = 0 by
        simp [this]
      apply edgeMult_eq_zero_of_notMem_distinctEdges
      intro hmem
      rcases mem_distinctEdges_iff.mp hmem with ⟨edge, _, hinc⟩
      obtain ⟨v₁, hv₁⟩ := nonempty_of_mem_unifiedIndex S₁.2
      obtain ⟨v₂, hv₂⟩ := nonempty_of_mem_unifiedIndex S₂'.2
      have h1 : Sum.inl v₁ ∈ (disjointUnion H₁ H₂).inc edge := by
        rw [hinc]
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v₁, hv₁, rfl⟩)
      have h2 : Sum.inr v₂ ∈ (disjointUnion H₁ H₂).inc edge := by
        rw [hinc]
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v₂, hv₂, rfl⟩)
      cases edge with
      | inl e₁ =>
        rw [disjointUnion_inc_inl, Finset.mem_map] at h2
        rcases h2 with ⟨_, _, hcon⟩
        exact Sum.inl_ne_inr hcon
      | inr e₂ =>
        rw [disjointUnion_inc_inr, Finset.mem_map] at h1
        rcases h1 with ⟨_, _, hcon⟩
        exact Sum.inr_ne_inl hcon
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hdisj : Disjoint (e (.inr S₂)).1 (e (.inl S₁')).1 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        change x ∈ S₂.1.map ⟨Sum.inr, Sum.inr_injective⟩ at hx1
        change x ∈ S₁'.1.map ⟨Sum.inl, Sum.inl_injective⟩ at hx2
        rw [Finset.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, hcon⟩
        exact Sum.inl_ne_inr hcon
      rw [unifiedMatrix_apply_of_disjoint R (disjointUnion H₁ H₂) hdisj,
        Subsingleton.elim (Classical.decEq (V₁ ⊕ V₂)) inferInstance]
      suffices edgeMult (disjointUnion H₁ H₂) ((e (.inr S₂)).1 ∪ (e (.inl S₁')).1) = 0 by
        simp [this]
      apply edgeMult_eq_zero_of_notMem_distinctEdges
      intro hmem
      rcases mem_distinctEdges_iff.mp hmem with ⟨edge, _, hinc⟩
      obtain ⟨v₁, hv₁⟩ := nonempty_of_mem_unifiedIndex S₁'.2
      obtain ⟨v₂, hv₂⟩ := nonempty_of_mem_unifiedIndex S₂.2
      have h1 : Sum.inl v₁ ∈ (disjointUnion H₁ H₂).inc edge := by
        rw [hinc]
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v₁, hv₁, rfl⟩)
      have h2 : Sum.inr v₂ ∈ (disjointUnion H₁ H₂).inc edge := by
        rw [hinc]
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v₂, hv₂, rfl⟩)
      cases edge with
      | inl e₁ =>
        rw [disjointUnion_inc_inl, Finset.mem_map] at h2
        rcases h2 with ⟨_, _, hcon⟩
        exact Sum.inl_ne_inr hcon
      | inr e₂ =>
        rw [disjointUnion_inc_inr, Finset.mem_map] at h1
        rcases h1 with ⟨_, _, hcon⟩
        exact Sum.inr_ne_inl hcon
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₂₂]
      rw [unifiedMatrix_apply, unifiedMatrix_apply,
        Subsingleton.elim (Classical.decEq (unifiedIndex (disjointUnion H₁ H₂))) inferInstance,
        Subsingleton.elim (Classical.decEq (unifiedIndex H₂)) inferInstance,
        Subsingleton.elim (Classical.decEq (V₁ ⊕ V₂)) inferInstance,
        Subsingleton.elim (Classical.decEq V₂) inferInstance]
      by_cases hS : S₂ = S₂'
      · subst hS
        have hcard : #(e (.inr S₂)).1 = #S₂.1 := Finset.card_map _
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hcard]
        by_cases h1 : #S₂.1 = 1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
          have hmem : (e (.inr S₂)).1 = S₂.1.map ⟨Sum.inr, Sum.inr_injective⟩ := rfl
          rw [hmem, edgeMult_disjointUnion_inr H₁ H₂ (nonempty_of_mem_unifiedIndex S₂.2)]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      · have hene : e (.inr S₂) ≠ e (.inr S₂') := fun h ↦ hS (Sum.inr.inj (e.injective h))
        rw [ite_eq_right_iff.mpr fun h ↦ (hene h).elim, ite_eq_right_iff.mpr fun h ↦ (hS h).elim]
        have hdj : Disjoint (e (.inr S₂)).1 (e (.inr S₂')).1 ↔ Disjoint S₂.1 S₂'.1 :=
          Finset.disjoint_map _
        rw [Subsingleton.elim (Classical.dec (Disjoint (e (.inr S₂)).1 (e (.inr S₂')).1))
            inferInstance,
          Subsingleton.elim (Classical.dec (Disjoint S₂.1 S₂'.1)) inferInstance]
        by_cases hd : Disjoint S₂.1 S₂'.1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hdj.mpr hd)).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
          have hun : (e (.inr S₂)).1 ∪ (e (.inr S₂')).1 =
              (S₂.1 ∪ S₂'.1).map ⟨Sum.inr, Sum.inr_injective⟩ := by
            change S₂.1.map ⟨Sum.inr, Sum.inr_injective⟩ ∪
                S₂'.1.map ⟨Sum.inr, Sum.inr_injective⟩ = _
            rw [Finset.map_union]
          rw [hun, edgeMult_disjointUnion_inr H₁ H₂ ((nonempty_of_mem_unifiedIndex S₂.2).mono
            Finset.subset_union_left)]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hd (hdj.mp h)).elim,
            ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
  rw [unifiedCharpoly_def, unifiedCharpoly_def, unifiedCharpoly_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex (disjointUnion H₁ H₂))) inferInstance,
    Subsingleton.elim (Classical.decEq (unifiedIndex H₁)) inferInstance,
    Subsingleton.elim (Classical.decEq (unifiedIndex H₂)) inferInstance,
    ← Matrix.charpoly_reindex e.symm, hmat, Matrix.charpoly_fromBlocks_zero₁₂]

private def sigmaVertEmb {ι : Type*} {V : ι → Type*} (i : ι) : V i ↪ Σ k, V k where
  toFun v := ⟨i, v⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj_iff.mp h).2

private lemma mem_unifiedIndex_sigmaDisjointUnion {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) (i : ι) {S : Finset (V i)}
    (hS : S ∈ unifiedIndex (H i)) :
    S.map (sigmaVertEmb i) ∈ unifiedIndex (sigmaDisjointUnion H) := by
  rw [mem_unifiedIndex_iff] at hS ⊢
  rcases hS with ⟨v, hv, rfl⟩ | ⟨e, he, hSne, hSsub⟩
  · left
    exact ⟨⟨i, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hv⟩, Finset.map_singleton _ _⟩
  · right
    refine ⟨⟨i, e⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, he⟩, Finset.Nonempty.map hSne, ?_⟩
    rw [sigmaDisjointUnion_inc]
    have hmap :
        (⟨fun v ↦ ⟨(⟨i, e⟩ : Σ k, E k).1, v⟩,
            fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ :
          V i ↪ Σ k, V k) = sigmaVertEmb i := rfl
    rw [hmap, Finset.map_ssubset_map]
    exact hSsub

private lemma edgeMult_sigmaDisjointUnion {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) (i : ι) {S : Finset (V i)} (hS : S.Nonempty) :
    edgeMult (sigmaDisjointUnion H) (S.map (sigmaVertEmb i)) = edgeMult (H i) S := by
  classical
  rw [edgeMult_def, edgeMult_def, Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  have hf : ∀ e ∈ (sigmaDisjointUnion H).edges,
      (sigmaDisjointUnion H).inc e = S.map (sigmaVertEmb i) → e.1 = i := by
    intro e _ hinc
    obtain ⟨v, hv⟩ := hS
    have hv' : (⟨i, v⟩ : Σ k, V k) ∈ (sigmaDisjointUnion H).inc e :=
      hinc ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
    rw [sigmaDisjointUnion_inc, Finset.mem_map] at hv'
    obtain ⟨w, _, hw⟩ := hv'
    exact (Sigma.mk.inj_iff.mp hw).1
  refine Finset.card_bij
    (fun e he ↦ (hf e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2).symm ▸ e.2)
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun e₁ he₁ ↦ ?_)
  · rcases Finset.mem_filter.mp he with ⟨heE, hinc⟩
    have hei := hf e heE hinc
    cases e with | mk j ej =>
    dsimp only at hei
    subst hei
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp heE).2, ?_⟩
    rw [sigmaDisjointUnion_inc] at hinc
    exact (Finset.map_inj (f := sigmaVertEmb j)).mp hinc
  · rcases Finset.mem_filter.mp he₁ with ⟨heE₁, hinc₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨heE₂, hinc₂⟩
    have hi₁ := hf e₁ heE₁ hinc₁
    have hi₂ := hf e₂ heE₂ hinc₂
    cases e₁ with | mk j₁ a₁ =>
    cases e₂ with | mk j₂ a₂ =>
    dsimp only at hi₁ hi₂ h
    subst hi₁; subst hi₂
    dsimp only at h
    exact congrArg (Sigma.mk _) h
  · rcases Finset.mem_filter.mp he₁ with ⟨heE, hinc⟩
    refine ⟨⟨i, e₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, heE⟩, ?_⟩, ?_⟩
    · rw [sigmaDisjointUnion_inc, hinc]
      rfl
    · rfl

private lemma unifiedIndex_sigmaDisjointUnion_fst_eq {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) {T : unifiedIndex (sigmaDisjointUnion H)}
    {x y : Σ i, V i} (hx : x ∈ T.1) (hy : y ∈ T.1) : y.1 = x.1 := by
  rcases mem_unifiedIndex_iff.mp T.2 with ⟨z, _, hT⟩ | ⟨e, _, _, hTsub⟩
  · have hx' : x = z := Finset.mem_singleton.mp (hT ▸ hx)
    have hy' : y = z := Finset.mem_singleton.mp (hT ▸ hy)
    exact (congrArg Sigma.fst hy').trans (congrArg Sigma.fst hx').symm
  · have hx' := hTsub.subset hx
    have hy' := hTsub.subset hy
    rw [sigmaDisjointUnion_inc, Finset.mem_map] at hx' hy'
    rcases hx' with ⟨_, _, hx''⟩
    rcases hy' with ⟨_, _, hy''⟩
    exact (Sigma.mk.inj_iff.mp hy'').1.symm.trans (Sigma.mk.inj_iff.mp hx'').1

private noncomputable def unifiedIndexSigmaEquiv {ι : Type*} [Fintype ι] {V E : ι → Type*}
    (H : ∀ i, MultiHypergraph (V i) (E i)) :
    (Σ i, unifiedIndex (H i)) ≃ unifiedIndex (sigmaDisjointUnion H) where
  toFun p := ⟨p.2.1.map (sigmaVertEmb p.1),
    mem_unifiedIndex_sigmaDisjointUnion H p.1 p.2.2⟩
  invFun T := by
    classical
    let x₀ := Classical.choose (nonempty_of_mem_unifiedIndex T.2)
    have hx₀ : x₀ ∈ T.1 := Classical.choose_spec (nonempty_of_mem_unifiedIndex T.2)
    let i : ι := x₀.1
    let S₀ : Finset (V i) := (H i).verts.filter fun v ↦ (⟨i, v⟩ : Σ k, V k) ∈ T.1
    have hT_eq : T.1 = S₀.map (sigmaVertEmb i) := by
      ext ⟨j, v⟩
      rw [Finset.mem_map]
      constructor
      · intro hjv
        have hji : j = i := unifiedIndex_sigmaDisjointUnion_fst_eq H hx₀ hjv
        subst hji
        have hv_verts : v ∈ (H i).verts := by
          have hvsub := subset_verts_of_mem_unifiedIndex T.2 hjv
          rw [sigmaDisjointUnion_verts, Finset.mem_sigma] at hvsub
          exact hvsub.2
        exact ⟨v, Finset.mem_filter.mpr ⟨hv_verts, hjv⟩, rfl⟩
      · rintro ⟨w, hw, hwv⟩
        rw [← hwv]
        exact (Finset.mem_filter.mp hw).2
    refine ⟨i, ⟨S₀, ?_⟩⟩
    rcases mem_unifiedIndex_iff.mp T.2 with ⟨z, hz, hT⟩ | ⟨e, he, _, hTsub⟩
    · have hzx : z = x₀ := (Finset.mem_singleton.mp (hT ▸ hx₀)).symm
      subst hzx
      have hz_verts : x₀.2 ∈ (H i).verts := (Finset.mem_sigma.mp hz).2
      have hS₀_eq : S₀ = {x₀.2} := by
        apply (Finset.map_inj (f := sigmaVertEmb i)).mp
        rw [← hT_eq, hT, Finset.map_singleton]
        rfl
      rw [hS₀_eq]
      exact singleton_mem_unifiedIndex_iff.mpr hz_verts
    · have hei : e.1 = i := by
        have hx' := hTsub.subset hx₀
        rw [sigmaDisjointUnion_inc, Finset.mem_map] at hx'
        rcases hx' with ⟨_, _, hx''⟩
        exact (Sigma.mk.inj_iff.mp hx'').1
      have he' : hei ▸ e.2 ∈ (H i).edges := by
        have := (Finset.mem_sigma.mp he).2
        cases e with | mk k ek => dsimp only at hei; subst hei; exact this
      refine mem_unifiedIndex_iff.mpr (Or.inr ⟨hei ▸ e.2, he', ?_, ?_⟩)
      · refine ⟨x₀.2, Finset.mem_filter.mpr ⟨?_, hx₀⟩⟩
        have hx' := hTsub.subset hx₀
        rw [sigmaDisjointUnion_inc, Finset.mem_map] at hx'
        rcases hx' with ⟨v, hv, hvx⟩
        cases e with | mk k ek =>
        dsimp only at hei
        subst hei
        have hvx2 : v = x₀.2 := eq_of_heq (Sigma.mk.inj_iff.mp hvx).2
        exact hvx2 ▸ (H x₀.1).inc_subset_verts (Finset.mem_sigma.mp he).2 hv
      · rw [← Finset.map_ssubset_map (f := sigmaVertEmb i), ← hT_eq]
        have hinc_eq : ((H i).inc (hei ▸ e.2)).map (sigmaVertEmb i) =
            (sigmaDisjointUnion H).inc e := by
          cases e with | mk k ek =>
          dsimp only at hei
          subst hei
          rfl
        rw [hinc_eq]
        exact hTsub
  left_inv p := by
    classical
    rcases p with ⟨i, S⟩
    dsimp only
    let T := S.1.map (sigmaVertEmb i)
    have hTne : T.Nonempty :=
      let ⟨v, hv⟩ := nonempty_of_mem_unifiedIndex S.2
      ⟨sigmaVertEmb i v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
    let x₀ := Classical.choose hTne
    have hx₀ : x₀ ∈ T := Classical.choose_spec hTne
    have hi : x₀.1 = i := by
      have hx₀' := hx₀
      rw [Finset.mem_map] at hx₀'
      rcases hx₀' with ⟨_, _, hv₀⟩
      exact (Sigma.mk.inj_iff.mp hv₀).1.symm
    have hpair : ∀ {j : ι} (h : j = i) (U : unifiedIndex (H j)),
        U.1 = ((H j).verts.filter fun v ↦ (⟨j, v⟩ : Σ k, V k) ∈ T) →
        (⟨j, U⟩ : Σ k, unifiedIndex (H k)) = ⟨i, S⟩ := by
      intro j h U hU
      subst h
      congr 1
      apply Subtype.ext
      rw [hU]
      ext v
      simp only [Finset.mem_filter, T, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨w, hw, hwi⟩⟩
        exact eq_of_heq (Sigma.mk.inj_iff.mp hwi).2 ▸ hw
      · intro hv
        exact ⟨subset_verts_of_mem_unifiedIndex S.2 hv, v, hv, rfl⟩
    exact hpair hi _ rfl
  right_inv T := by
    classical
    dsimp only
    let x₀ := Classical.choose (nonempty_of_mem_unifiedIndex T.2)
    have hx₀ : x₀ ∈ T.1 := Classical.choose_spec (nonempty_of_mem_unifiedIndex T.2)
    ext ⟨j, v⟩
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨_, hwT⟩, hw⟩
      exact hw ▸ hwT
    · intro hjv
      have hji : j = x₀.1 := unifiedIndex_sigmaDisjointUnion_fst_eq H hx₀ hjv
      subst hji
      have hv_verts : v ∈ (H x₀.1).verts := by
        have hvsub := subset_verts_of_mem_unifiedIndex T.2 hjv
        rw [sigmaDisjointUnion_verts, Finset.mem_sigma] at hvsub
        exact hvsub.2
      exact ⟨v, ⟨hv_verts, hjv⟩, rfl⟩

/-- **Disjoint union characteristic polynomial (indexed)**: over any commutative ring `R` and
finite index type `ι`, `unifiedCharpoly R (sigmaDisjointUnion H) = ∏ i, unifiedCharpoly R (H i)`
(`Part1.tex`, lines 757--758). -/
theorem unifiedCharpoly_sigmaDisjointUnion {R ι : Type*} [CommRing R] [Fintype ι]
    {V E : ι → Type*} (H : ∀ i, MultiHypergraph (V i) (E i)) :
    unifiedCharpoly R (sigmaDisjointUnion H) = ∏ i : ι, unifiedCharpoly R (H i) := by
  classical
  let e := unifiedIndexSigmaEquiv H
  have hmat :
      (unifiedMatrix R (sigmaDisjointUnion H)).reindex e.symm e.symm =
        Matrix.blockDiagonal' (fun i ↦ unifiedMatrix R (H i)) := by
    ext ⟨i, S⟩ ⟨j, S'⟩
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.blockDiagonal'_apply_eq, unifiedMatrix_apply, unifiedMatrix_apply,
        Subsingleton.elim (Classical.decEq (unifiedIndex (sigmaDisjointUnion H))) inferInstance,
        Subsingleton.elim (Classical.decEq (unifiedIndex (H i))) inferInstance,
        Subsingleton.elim (Classical.decEq (Σ k, V k)) inferInstance,
        Subsingleton.elim (Classical.decEq (V i)) inferInstance]
      by_cases hS : S = S'
      · subst hS
        have hcard : #(e ⟨i, S⟩).1 = #S.1 := Finset.card_map _
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hcard]
        by_cases h1 : #S.1 = 1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
          have heval : (e ⟨i, S⟩).1 = S.1.map (sigmaVertEmb i) := rfl
          rw [heval, edgeMult_sigmaDisjointUnion H i (nonempty_of_mem_unifiedIndex S.2)]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
      · have hene : e ⟨i, S⟩ ≠ e ⟨i, S'⟩ := fun h ↦ by
          have := e.injective h
          exact hS (eq_of_heq (Sigma.mk.inj_iff.mp this).2)
        rw [ite_eq_right_iff.mpr fun h ↦ (hene h).elim, ite_eq_right_iff.mpr fun h ↦ (hS h).elim]
        have hdj : Disjoint (e ⟨i, S⟩).1 (e ⟨i, S'⟩).1 ↔ Disjoint S.1 S'.1 :=
          Finset.disjoint_map _
        rw [Subsingleton.elim (Classical.dec (Disjoint (e ⟨i, S⟩).1 (e ⟨i, S'⟩).1)) inferInstance,
          Subsingleton.elim (Classical.dec (Disjoint S.1 S'.1)) inferInstance]
        by_cases hd : Disjoint S.1 S'.1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hdj.mpr hd)).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
          have hun : (e ⟨i, S⟩).1 ∪ (e ⟨i, S'⟩).1 = (S.1 ∪ S'.1).map (sigmaVertEmb i) := by
            change S.1.map (sigmaVertEmb i) ∪ S'.1.map (sigmaVertEmb i) = _
            rw [Finset.map_union]
          rw [hun, edgeMult_sigmaDisjointUnion H i ((nonempty_of_mem_unifiedIndex S.2).mono
            Finset.subset_union_left)]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hd (hdj.mp h)).elim,
            ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      have hdisj : Disjoint (e ⟨i, S⟩).1 (e ⟨j, S'⟩).1 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        change x ∈ S.1.map (sigmaVertEmb i) at hx1
        change x ∈ S'.1.map (sigmaVertEmb j) at hx2
        rw [Finset.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, hcon⟩
        exact hij (Sigma.mk.inj_iff.mp hcon).1.symm
      rw [unifiedMatrix_apply_of_disjoint R (sigmaDisjointUnion H) hdisj,
        Subsingleton.elim (Classical.decEq (Σ k, V k)) inferInstance]
      suffices edgeMult (sigmaDisjointUnion H) ((e ⟨i, S⟩).1 ∪ (e ⟨j, S'⟩).1) = 0 by
        simp [this]
      apply edgeMult_eq_zero_of_notMem_distinctEdges
      intro hmem
      rcases mem_distinctEdges_iff.mp hmem with ⟨edge, _, hinc⟩
      obtain ⟨v₁, hv₁⟩ := nonempty_of_mem_unifiedIndex S.2
      obtain ⟨v₂, hv₂⟩ := nonempty_of_mem_unifiedIndex S'.2
      have h1 : (⟨i, v₁⟩ : Σ k, V k) ∈ (sigmaDisjointUnion H).inc edge := by
        rw [hinc]
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v₁, hv₁, rfl⟩)
      have h2 : (⟨j, v₂⟩ : Σ k, V k) ∈ (sigmaDisjointUnion H).inc edge := by
        rw [hinc]
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v₂, hv₂, rfl⟩)
      rw [sigmaDisjointUnion_inc, Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, hcon1⟩
      rcases h2 with ⟨_, _, hcon2⟩
      exact hij ((Sigma.mk.inj_iff.mp hcon1).1.symm.trans (Sigma.mk.inj_iff.mp hcon2).1)
  rw [unifiedCharpoly_def,
    Subsingleton.elim (Classical.decEq (unifiedIndex (sigmaDisjointUnion H))) inferInstance,
    ← Matrix.charpoly_reindex e.symm, hmat, Matrix.charpoly_blockDiagonal']
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [unifiedCharpoly_def, Subsingleton.elim (Classical.decEq (unifiedIndex (H i))) inferInstance]

end PrincipalDeleteAndUnion

end Section8

end Papers.arxiv_2411_07214
