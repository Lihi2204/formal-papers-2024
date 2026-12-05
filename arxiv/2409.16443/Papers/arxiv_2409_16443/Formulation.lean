module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Diamond, Mark Kon, Louise Raphael,
   "Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Graphs",
   arXiv:2409.16443, https://arxiv.org/abs/2409.16443, DOI:
   https://doi.org/10.61091/jcmcc128-17. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Probability.Combinatorics.BinomialRandomDigraph
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Adjacency-Matrix Formulation and the Random Oriented Erdős–Rényi Model `G(n, M)`

This module formalizes the graph-theoretic formulation and random oriented graph construction in
Sections 1 and 2 of Harvey Diamond, Mark Kon, and Louise Raphael,
*Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Graphs* (`arXiv:2409.16443`):

1. **Adjacency-matrix formulation and vertex permutations**
   (`adjMatrix_mapEquiv_eq_transpose_mul_mul`, `forwardArcCount_id_eq_sum_adjMatrix`,
   `backwardArcCount_id_eq_sum_adjMatrix`):
   connects the `0/1` adjacency matrix `D.adjMatrix` to the upper-triangular forward arc count
   `X(A) = D.forwardArcCount id` and lower-triangular feedback arc count
   `Y(A) = D.backwardArcCount id`, and expresses vertex reorderings `D.mapEquiv π` as
   permutation-matrix conjugation `(π.permMatrix R)ᵀ * A * π.permMatrix R`.
2. **Random oriented Erdős–Rényi model `G(n, M)`** (`fromUpperLocations`, `upperLocations`,
   `relocatedLocations`, `orientedErdosRenyiSet`, `orientedErdosRenyiMeasure`,
   `ncard_orientedErdosRenyiSet_backwardArcCount_eq`, `ncard_orientedErdosRenyiSet`,
   `hasLaw_backwardArcCount_orientedErdosRenyiMeasure`):
   formalizes both the two-stage upper-triangular relocation construction (`M` locations chosen
   above the diagonal and each relocated below the diagonal with probability `1 / 2`) and the
   uniform probability measure on oriented directed graphs on `Fin n` with `M` arcs, proves
   permutation invariance, specialization to random tournaments at `M = n.choose 2`, and the exact
   `Bin(M, 1 / 2)` distribution of `Y(D) = D.backwardArcCount id` (with expectation `M / 2` and
   variance `M / 4`).

## Main declarations

- `Papers.arxiv_2409_16443.adjMatrix_mapEquiv_eq_transpose_mul_mul`
- `Papers.arxiv_2409_16443.forwardArcCount_id_eq_sum_adjMatrix`
- `Papers.arxiv_2409_16443.backwardArcCount_id_eq_sum_adjMatrix`
- `Papers.arxiv_2409_16443.fromUpperLocations`, `Papers.arxiv_2409_16443.upperLocations`,
  `Papers.arxiv_2409_16443.relocatedLocations`
- `Papers.arxiv_2409_16443.orientedErdosRenyiSet`
- `Papers.arxiv_2409_16443.orientedErdosRenyiMeasure`
- `Papers.arxiv_2409_16443.ncard_orientedErdosRenyiSet_backwardArcCount_eq`
- `Papers.arxiv_2409_16443.ncard_orientedErdosRenyiSet`
- `Papers.arxiv_2409_16443.orientedErdosRenyiMeasure_choose_two_eq_uniformTournamentMeasure`
- `Papers.arxiv_2409_16443.hasLaw_backwardArcCount_orientedErdosRenyiMeasure`
- `Papers.arxiv_2409_16443.integral_backwardArcCount_orientedErdosRenyiMeasure`
- `Papers.arxiv_2409_16443.variance_backwardArcCount_orientedErdosRenyiMeasure`

## Source correspondence

- `main.tex` (`arXiv:2409.16443`, `Publication Date: 2025-07-09`):
  - Section 1 (`L81, L99–101, L116`) & Section 2 (`L125–135, L150, L164, L171`): adjacency matrix
    `A(D)`, forward and backward counts `X(A)` and `Y(A)`, permutation conjugation `Pᵀ A P`,
    random oriented `G(n, M)` construction, tournament special case `M = n.choose 2`, and binomial
    distribution `B(M, 1 / 2)` of `Y` with mean `M / 2` and variance `M / 4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_16443

open Digraph MeasureTheory ProbabilityTheory
open scoped ENNReal Finset Matrix Nat NNReal unitInterval

/-! ### 1. Adjacency Matrix Representation and Vertex Permutations -/

section AdjacencyMatrix

/-- Conjugating the adjacency matrix `D.adjMatrix R` of a digraph `D` by the permutation matrix
`P = π.permMatrix R` yields the adjacency matrix of the vertex-permuted digraph `D.mapEquiv π`:
`(D.mapEquiv π).adjMatrix R = Pᵀ * D.adjMatrix R * P`. -/
theorem adjMatrix_mapEquiv_eq_transpose_mul_mul {V : Type*} [Fintype V] [DecidableEq V]
    (R : Type*) [NonAssocSemiring R] (D : Digraph V) (π : Equiv.Perm V) :
    (D.mapEquiv π).adjMatrix R =
      (π.permMatrix R)ᵀ * D.adjMatrix R * π.permMatrix R := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  have hiff : ∀ (x y : V), (π x = y) ↔ (x = π.symm y) := fun x y ↦
    ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
      fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
  simp_rw [hiff, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ite_true]
  classical
  simp [Digraph.adjMatrix_apply, Digraph.mapEquiv_adj]

/-- The forward arc count `X(A) = D.forwardArcCount id` equals the sum of entries of the `0/1`
adjacency matrix `D.adjMatrix ℕ` above the main diagonal (`j > i`). -/
theorem forwardArcCount_id_eq_sum_adjMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) :
    D.forwardArcCount id = ∑ e ∈ upperTriangularPairs V, D.adjMatrix ℕ e.1 e.2 := by
  rw [forwardArcCount_id_eq_sum_arcNatIndicator]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  classical
  simp [arcNatIndicator_def, adjMatrix_apply]

/-- The backward (feedback) arc count `Y(A) = D.backwardArcCount id` equals the sum of entries of
the `0/1` adjacency matrix `D.adjMatrix ℕ` below the main diagonal (`j < i`). -/
theorem backwardArcCount_id_eq_sum_adjMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) :
    D.backwardArcCount id = ∑ e ∈ lowerTriangularPairs V, D.adjMatrix ℕ e.1 e.2 := by
  rw [backwardArcCount_id_eq_sum_arcNatIndicator]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  classical
  simp [arcNatIndicator_def, adjMatrix_apply]

end AdjacencyMatrix

/-! ### 2. Random Oriented Erdős–Rényi Model `G(n, M)` and Binomial Law of `Y` -/

section OrientedErdosRenyiModel

private lemma finite_digraph_fin (n : ℕ) : Finite (Digraph (Fin n)) :=
  Finite.of_injective (fun D : Digraph (Fin n) ↦ D.Adj) fun D₁ D₂ h ↦ by
    ext u v
    exact iff_of_eq (congrFun (congrFun h u) v)

/-- The two-stage upper-triangular relocation construction of an oriented digraph on `Fin n`
(Section 2): starting from a set `S` of locations `(i, j)` above the diagonal (`i < j`), the subset
`B ⊆ S` is relocated to `(j, i)` below the diagonal while `S \ B` remains above the diagonal. -/
def fromUpperLocations {n : ℕ} (S B : Finset (Fin n × Fin n)) : Digraph (Fin n) :=
  ofArcSet (((S \ B : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ∪
    Prod.swap '' (B : Set (Fin n × Fin n)))

/-- Definitional unfolding of `fromUpperLocations`. -/
lemma fromUpperLocations_def {n : ℕ} (S B : Finset (Fin n × Fin n)) :
    fromUpperLocations S B =
      ofArcSet (((S \ B : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ∪
        Prod.swap '' (B : Set (Fin n × Fin n))) := by
  rfl

/-- Adjacency characterization for `fromUpperLocations S B`. -/
@[simp]
theorem fromUpperLocations_adj {n : ℕ} (S B : Finset (Fin n × Fin n)) (u v : Fin n) :
    (fromUpperLocations S B).Adj u v ↔ (u, v) ∈ S \ B ∨ (v, u) ∈ B := by
  rw [fromUpperLocations_def, ofArcSet_adj]
  simp only [Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff, Finset.mem_coe, Set.mem_image,
    Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, Finset.mem_sdiff]
  constructor
  · rintro (h | ⟨a, b, hab, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr hab
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨v, u, h, rfl, rfl⟩

/-- The finset of upper-triangular locations `(i, j)` (`i < j`) occupied by an arc of `D` in either
direction `(i, j)` or `(j, i)`. -/
noncomputable def upperLocations {n : ℕ} (D : Digraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (upperTriangularPairs (Fin n)).filter fun e ↦ D.Adj e.1 e.2 ∨ D.Adj e.2 e.1

/-- Membership characterization for `upperLocations`. -/
@[simp]
theorem mem_upperLocations_iff {n : ℕ} {D : Digraph (Fin n)} {e : Fin n × Fin n} :
    e ∈ upperLocations D ↔ e.1 < e.2 ∧ (D.Adj e.1 e.2 ∨ D.Adj e.2 e.1) := by
  classical
  simp [upperLocations, mem_upperTriangularPairs_iff]

/-- The finset of upper-triangular locations `(i, j)` (`i < j`) whose arc in `D` has been relocated
below the diagonal to `(j, i)`. -/
noncomputable def relocatedLocations {n : ℕ} (D : Digraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact (upperTriangularPairs (Fin n)).filter fun e ↦ D.Adj e.2 e.1

/-- Membership characterization for `relocatedLocations`. -/
@[simp]
theorem mem_relocatedLocations_iff {n : ℕ} {D : Digraph (Fin n)} {e : Fin n × Fin n} :
    e ∈ relocatedLocations D ↔ e.1 < e.2 ∧ D.Adj e.2 e.1 := by
  classical
  simp [relocatedLocations, mem_upperTriangularPairs_iff]

/-- Every location in `upperLocations D` lies above the diagonal (`e.1 < e.2`). -/
theorem upperLocations_subset_upperTriangularPairs {n : ℕ} (D : Digraph (Fin n)) :
    upperLocations D ⊆ upperTriangularPairs (Fin n) := by
  intro e he
  rw [mem_upperTriangularPairs_iff]
  exact (mem_upperLocations_iff.mp he).1

/-- Every relocated location of `D` belongs to `upperLocations D`. -/
theorem relocatedLocations_subset_upperLocations {n : ℕ} (D : Digraph (Fin n)) :
    relocatedLocations D ⊆ upperLocations D := by
  intro e he
  rcases mem_relocatedLocations_iff.mp he with ⟨hlt, hadj⟩
  exact mem_upperLocations_iff.mpr ⟨hlt, Or.inr hadj⟩

/-- For any `S ⊆ upperTriangularPairs (Fin n)` and `B ⊆ S`, `fromUpperLocations S B` is an
oriented directed graph. -/
theorem isOriented_fromUpperLocations {n : ℕ} {S B : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperTriangularPairs (Fin n)) (hB : B ⊆ S) :
    (fromUpperLocations S B).IsOriented := by
  intro u v huv hvu
  rw [fromUpperLocations_adj] at huv hvu
  have hlt_S : ∀ {a b : Fin n}, (a, b) ∈ S → a < b := fun hab ↦
    mem_upperTriangularPairs_iff.mp (hS hab)
  rcases huv with huv | huv
  · rw [Finset.mem_sdiff] at huv
    rcases hvu with hvu | hvu
    · rw [Finset.mem_sdiff] at hvu
      exact lt_asymm (hlt_S huv.1) (hlt_S hvu.1)
    · exact huv.2 hvu
  · rcases hvu with hvu | hvu
    · rw [Finset.mem_sdiff] at hvu
      exact hvu.2 huv
    · exact lt_asymm (hlt_S (hB huv)) (hlt_S (hB hvu))

/-- Recovering `S` from `fromUpperLocations S B` when `S ⊆ upperTriangularPairs (Fin n)` and
`B ⊆ S`. -/
@[simp]
theorem upperLocations_fromUpperLocations {n : ℕ} {S B : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperTriangularPairs (Fin n)) (hB : B ⊆ S) :
    upperLocations (fromUpperLocations S B) = S := by
  ext ⟨u, v⟩
  simp only [mem_upperLocations_iff, fromUpperLocations_adj, Finset.mem_sdiff]
  have hlt_S : ∀ {a b : Fin n}, (a, b) ∈ S → a < b := fun hab ↦
    mem_upperTriangularPairs_iff.mp (hS hab)
  constructor
  · rintro ⟨huv, (⟨h1, _⟩ | h2) | (⟨h3, _⟩ | h4)⟩
    · exact h1
    · exact (lt_asymm huv (hlt_S (hB h2))).elim
    · exact (lt_asymm huv (hlt_S h3)).elim
    · exact hB h4
  · intro huvS
    refine ⟨hlt_S huvS, ?_⟩
    by_cases huvB : (u, v) ∈ B
    · exact Or.inr (Or.inr huvB)
    · exact Or.inl (Or.inl ⟨huvS, huvB⟩)

/-- Recovering `B` from `fromUpperLocations S B` when `S ⊆ upperTriangularPairs (Fin n)` and
`B ⊆ S`. -/
@[simp]
theorem relocatedLocations_fromUpperLocations {n : ℕ} {S B : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperTriangularPairs (Fin n)) (hB : B ⊆ S) :
    relocatedLocations (fromUpperLocations S B) = B := by
  ext ⟨u, v⟩
  simp only [mem_relocatedLocations_iff, fromUpperLocations_adj, Finset.mem_sdiff]
  have hlt_S : ∀ {a b : Fin n}, (a, b) ∈ S → a < b := fun hab ↦
    mem_upperTriangularPairs_iff.mp (hS hab)
  constructor
  · rintro ⟨huv, ⟨h1, _⟩ | h2⟩
    · exact (lt_asymm huv (hlt_S h1)).elim
    · exact h2
  · intro huvB
    exact ⟨hlt_S (hB huvB), Or.inr huvB⟩

/-- Every oriented digraph `D` on `Fin n` is reconstructed from its `upperLocations D` and
`relocatedLocations D`. -/
theorem fromUpperLocations_upperLocations_relocatedLocations {n : ℕ} {D : Digraph (Fin n)}
    (hD : D.IsOriented) :
    fromUpperLocations (upperLocations D) (relocatedLocations D) = D := by
  ext u v
  simp only [fromUpperLocations_adj, Finset.mem_sdiff, mem_upperLocations_iff,
    mem_relocatedLocations_iff]
  constructor
  · rintro (⟨⟨_, huv | hvu⟩, hnot⟩ | ⟨_, huv⟩)
    · exact huv
    · exfalso
      exact hnot ⟨‹u < v›, hvu⟩
    · exact huv
  · intro huv
    have hne : u ≠ v := hD.isLoopless.ne_of_adj huv
    have hnot_vu : ¬ D.Adj v u := hD huv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨⟨hlt, Or.inl huv⟩, fun ⟨_, hvu⟩ ↦ hnot_vu hvu⟩
    · exact Or.inr ⟨hgt, huv⟩

/-- The cardinality of `relocatedLocations D` equals the backward arc count `D.backwardArcCount id`.
-/
@[simp]
theorem card_relocatedLocations {n : ℕ} (D : Digraph (Fin n)) :
    #(relocatedLocations D) = D.backwardArcCount id := by
  classical
  rw [backwardArcCount_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.swap) ?_ ?_ ?_
  · intro ⟨u, v⟩ he
    rcases mem_relocatedLocations_iff.mp he with ⟨hlt, hadj⟩
    simp [hlt, hadj]
  · intro e₁ _ e₂ _ h
    exact Prod.swap_injective h
  · intro ⟨u, v⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, id_eq, true_and] at he
    exact ⟨(v, u), mem_relocatedLocations_iff.mpr ⟨he.2, he.1⟩, rfl⟩

/-- On an oriented digraph `D` on `Fin n`, `#(upperLocations D) = D.arcCount`. -/
theorem card_upperLocations_of_isOriented {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsOriented) :
    #(upperLocations D) = D.arcCount := by
  classical
  let F : Finset (Fin n × Fin n) :=
    (upperTriangularPairs (Fin n)).filter fun e ↦ D.Adj e.1 e.2
  have hF_card : #F = D.forwardArcCount id := by
    rw [forwardArcCount_eq_card_filter]
    congr 1
    ext ⟨u, v⟩
    simp [F, mem_upperTriangularPairs_iff, and_comm]
  have hdisj : Disjoint F (relocatedLocations D) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [F, Finset.mem_filter] at h1
    rcases mem_relocatedLocations_iff.mp h2 with ⟨_, hvu⟩
    exact hD h1.2 hvu
  have hunion : F ∪ relocatedLocations D = upperLocations D := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, F, Finset.mem_filter, mem_upperTriangularPairs_iff,
      mem_relocatedLocations_iff, mem_upperLocations_iff]
    tauto
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hF_card, card_relocatedLocations,
    hD.isLoopless.forwardArcCount_add_backwardArcCount_eq_arcCount Function.injective_id]

/-- For `S ⊆ upperTriangularPairs (Fin n)` and `B ⊆ S`, `(fromUpperLocations S B).arcCount = #S`.
-/
@[simp]
theorem arcCount_fromUpperLocations {n : ℕ} {S B : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperTriangularPairs (Fin n)) (hB : B ⊆ S) :
    (fromUpperLocations S B).arcCount = #S := by
  rw [← card_upperLocations_of_isOriented (isOriented_fromUpperLocations hS hB),
    upperLocations_fromUpperLocations hS hB]

/-- For `S ⊆ upperTriangularPairs (Fin n)` and `B ⊆ S`,
`(fromUpperLocations S B).backwardArcCount id = #B`. -/
@[simp]
theorem backwardArcCount_fromUpperLocations {n : ℕ} {S B : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperTriangularPairs (Fin n)) (hB : B ⊆ S) :
    (fromUpperLocations S B).backwardArcCount id = #B := by
  rw [← card_relocatedLocations, relocatedLocations_fromUpperLocations hS hB]

/-- The support set of the random oriented Erdős–Rényi model `G(n, M)`: all oriented directed
graphs on `Fin n` with `M` directed arcs. -/
def orientedErdosRenyiSet (n M : ℕ) : Set (Digraph (Fin n)) :=
  {D : Digraph (Fin n) | D.IsOriented ∧ D.arcCount = M}

/-- Definitional unfolding of `orientedErdosRenyiSet`. -/
lemma orientedErdosRenyiSet_def (n M : ℕ) :
    orientedErdosRenyiSet n M = {D : Digraph (Fin n) | D.IsOriented ∧ D.arcCount = M} := by
  rfl

/-- Membership characterization for `orientedErdosRenyiSet`. -/
@[simp, grind =]
theorem mem_orientedErdosRenyiSet_iff {n M : ℕ} {D : Digraph (Fin n)} :
    D ∈ orientedErdosRenyiSet n M ↔ D.IsOriented ∧ D.arcCount = M := by
  rfl

/-- `orientedErdosRenyiSet n M` is finite. -/
theorem finite_orientedErdosRenyiSet (n M : ℕ) : (orientedErdosRenyiSet n M).Finite := by
  have : Finite (Digraph (Fin n)) := finite_digraph_fin n
  exact Set.toFinite _

/-- The number of oriented directed graphs on `Fin n` with `M` arcs and exactly `k` backward arcs
(`D.backwardArcCount id = k`) is `(n.choose 2).choose M * M.choose k`. -/
theorem ncard_orientedErdosRenyiSet_backwardArcCount_eq (n M k : ℕ) :
    {D : Digraph (Fin n) |
      D ∈ orientedErdosRenyiSet n M ∧ D.backwardArcCount id = k}.ncard =
      (n.choose 2).choose M * M.choose k := by
  classical
  have : Finite (Digraph (Fin n)) := finite_digraph_fin n
  let _ : Fintype (Digraph (Fin n)) := Fintype.ofFinite (Digraph (Fin n))
  let T : Finset (Digraph (Fin n)) :=
    Finset.univ.filter fun D : Digraph (Fin n) ↦
      (D.IsOriented ∧ D.arcCount = M) ∧ D.backwardArcCount id = k
  have hT : (T : Set (Digraph (Fin n))) =
      {D : Digraph (Fin n) |
        D ∈ orientedErdosRenyiSet n M ∧ D.backwardArcCount id = k} := by
    ext D
    simp [T, mem_orientedErdosRenyiSet_iff]
  rw [← hT, Set.ncard_coe_finset]
  let U := ((upperTriangularPairs (Fin n)).powersetCard M).sigma fun S ↦ S.powersetCard k
  have hbij : #U = #T := by
    refine Finset.card_bij (fun p _ ↦ fromUpperLocations p.1 p.2) ?_ ?_ ?_
    · rintro ⟨S, B⟩ hp
      simp only [U, Finset.mem_sigma, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨hS_sub, hS_card⟩, ⟨hB_sub, hB_card⟩⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨isOriented_fromUpperLocations hS_sub hB_sub,
        by rw [arcCount_fromUpperLocations hS_sub hB_sub, hS_card]⟩,
        by rw [backwardArcCount_fromUpperLocations hS_sub hB_sub, hB_card]⟩
    · rintro ⟨S₁, B₁⟩ hp₁ ⟨S₂, B₂⟩ hp₂ hEq
      simp only [U, Finset.mem_sigma, Finset.mem_powersetCard] at hp₁ hp₂
      have hS_eq : S₁ = S₂ := by
        rw [← upperLocations_fromUpperLocations hp₁.1.1 hp₁.2.1, hEq,
          upperLocations_fromUpperLocations hp₂.1.1 hp₂.2.1]
      have hB_eq : B₁ = B₂ := by
        rw [← relocatedLocations_fromUpperLocations hp₁.1.1 hp₁.2.1, hEq,
          relocatedLocations_fromUpperLocations hp₂.1.1 hp₂.2.1]
      ext <;> simp [hS_eq, hB_eq]
    · intro D hD
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hD
      rcases hD with ⟨⟨hOr, harc⟩, hback⟩
      refine ⟨⟨upperLocations D, relocatedLocations D⟩, ?_,
        fromUpperLocations_upperLocations_relocatedLocations hOr⟩
      simp only [U, Finset.mem_sigma, Finset.mem_powersetCard]
      exact ⟨⟨upperLocations_subset_upperTriangularPairs D,
        by rw [card_upperLocations_of_isOriented hOr, harc]⟩,
        ⟨relocatedLocations_subset_upperLocations D,
          by rw [card_relocatedLocations, hback]⟩⟩
  rw [← hbij]
  simp only [U, Finset.card_sigma, Finset.card_powersetCard]
  have hsum : (∑ S ∈ (upperTriangularPairs (Fin n)).powersetCard M, (#S).choose k) =
      ∑ _S ∈ (upperTriangularPairs (Fin n)).powersetCard M, M.choose k := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    card_upperTriangularPairs, Fintype.card_fin]

/-- The total number of oriented directed graphs on `Fin n` with `M` arcs is
`(n.choose 2).choose M * 2 ^ M`. -/
theorem ncard_orientedErdosRenyiSet (n M : ℕ) :
    (orientedErdosRenyiSet n M).ncard = (n.choose 2).choose M * 2 ^ M := by
  classical
  have : Finite (Digraph (Fin n)) := finite_digraph_fin n
  let _ : Fintype (Digraph (Fin n)) := Fintype.ofFinite (Digraph (Fin n))
  let T : Finset (Digraph (Fin n)) :=
    Finset.univ.filter fun D : Digraph (Fin n) ↦ D.IsOriented ∧ D.arcCount = M
  have hT : (T : Set (Digraph (Fin n))) = orientedErdosRenyiSet n M := by
    ext D
    simp [T, mem_orientedErdosRenyiSet_iff]
  rw [← hT, Set.ncard_coe_finset]
  let U := ((upperTriangularPairs (Fin n)).powersetCard M).sigma fun S ↦ S.powerset
  have hbij : #U = #T := by
    refine Finset.card_bij (fun p _ ↦ fromUpperLocations p.1 p.2) ?_ ?_ ?_
    · rintro ⟨S, B⟩ hp
      simp only [U, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hp
      rcases hp with ⟨⟨hS_sub, hS_card⟩, hB_sub⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨isOriented_fromUpperLocations hS_sub hB_sub,
        by rw [arcCount_fromUpperLocations hS_sub hB_sub, hS_card]⟩
    · rintro ⟨S₁, B₁⟩ hp₁ ⟨S₂, B₂⟩ hp₂ hEq
      simp only [U, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hp₁ hp₂
      have hS_eq : S₁ = S₂ := by
        rw [← upperLocations_fromUpperLocations hp₁.1.1 hp₁.2, hEq,
          upperLocations_fromUpperLocations hp₂.1.1 hp₂.2]
      have hB_eq : B₁ = B₂ := by
        rw [← relocatedLocations_fromUpperLocations hp₁.1.1 hp₁.2, hEq,
          relocatedLocations_fromUpperLocations hp₂.1.1 hp₂.2]
      ext <;> simp [hS_eq, hB_eq]
    · intro D hD
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hD
      rcases hD with ⟨hOr, harc⟩
      refine ⟨⟨upperLocations D, relocatedLocations D⟩, ?_,
        fromUpperLocations_upperLocations_relocatedLocations hOr⟩
      simp only [U, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
      exact ⟨⟨upperLocations_subset_upperTriangularPairs D,
        by rw [card_upperLocations_of_isOriented hOr, harc]⟩,
        relocatedLocations_subset_upperLocations D⟩
  rw [← hbij]
  simp only [U, Finset.card_sigma, Finset.card_powerset]
  have hsum : (∑ S ∈ (upperTriangularPairs (Fin n)).powersetCard M, 2 ^ #S) =
      ∑ _S ∈ (upperTriangularPairs (Fin n)).powersetCard M, 2 ^ M := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    card_upperTriangularPairs, Fintype.card_fin]

/-- For `M ≤ n.choose 2`, `orientedErdosRenyiSet n M` is nonempty. -/
theorem nonempty_orientedErdosRenyiSet {n M : ℕ} (hM : M ≤ n.choose 2) :
    (orientedErdosRenyiSet n M).Nonempty := by
  rw [← Set.ncard_pos (finite_orientedErdosRenyiSet n M), ncard_orientedErdosRenyiSet]
  exact Nat.mul_pos (Nat.choose_pos hM) (by positivity)

/-- The probability measure on `Digraph (Fin n)` of the random oriented Erdős–Rényi model `G(n, M)`,
assigning equal probability to every oriented directed graph on `Fin n` with `M` arcs. -/
noncomputable def orientedErdosRenyiMeasure (n M : ℕ) : Measure (Digraph (Fin n)) :=
  ProbabilityTheory.uniformOn (orientedErdosRenyiSet n M)

/-- Definitional unfolding of `orientedErdosRenyiMeasure`. -/
lemma orientedErdosRenyiMeasure_def (n M : ℕ) :
    orientedErdosRenyiMeasure n M = ProbabilityTheory.uniformOn (orientedErdosRenyiSet n M) := by
  rfl

/-- `orientedErdosRenyiMeasure n M` is either zero or a probability measure. -/
instance instIsZeroOrProbabilityMeasureOrientedErdosRenyiMeasure (n M : ℕ) :
    IsZeroOrProbabilityMeasure (orientedErdosRenyiMeasure n M) := by
  rw [orientedErdosRenyiMeasure_def]
  infer_instance

/-- For `M ≤ n.choose 2`, `orientedErdosRenyiMeasure n M` is a probability measure. -/
theorem isProbabilityMeasure_orientedErdosRenyiMeasure {n M : ℕ} (hM : M ≤ n.choose 2) :
    IsProbabilityMeasure (orientedErdosRenyiMeasure n M) := by
  rw [orientedErdosRenyiMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (finite_orientedErdosRenyiSet n M)
    (nonempty_orientedErdosRenyiSet hM)

/-- For `M > n.choose 2`, `orientedErdosRenyiSet n M` is empty and `orientedErdosRenyiMeasure n M`
is the zero measure. -/
theorem orientedErdosRenyiMeasure_of_gt {n M : ℕ} (hM : n.choose 2 < M) :
    orientedErdosRenyiMeasure n M = 0 := by
  have hempty : orientedErdosRenyiSet n M = ∅ := by
    rw [← Set.ncard_eq_zero (finite_orientedErdosRenyiSet n M), ncard_orientedErdosRenyiSet,
      Nat.choose_eq_zero_of_lt hM, zero_mul]
  rw [orientedErdosRenyiMeasure_def, hempty, ProbabilityTheory.uniformOn_empty_meas]

/-- Evaluation of `orientedErdosRenyiMeasure n M` on any subset `S` as a ratio of `Set.ncard`
counts. -/
theorem orientedErdosRenyiMeasure_apply (n M : ℕ) (S : Set (Digraph (Fin n))) :
    orientedErdosRenyiMeasure n M S =
      ((orientedErdosRenyiSet n M ∩ S).ncard : ℝ≥0∞) /
        ((orientedErdosRenyiSet n M).ncard : ℝ≥0∞) := by
  classical
  have : Finite (Digraph (Fin n)) := finite_digraph_fin n
  have hfinA := finite_orientedErdosRenyiSet n M
  have hfinS : S.Finite := Set.toFinite S
  rw [orientedErdosRenyiMeasure_def, ← hfinA.coe_toFinset, ← hfinS.coe_toFinset,
    ProbabilityTheory.uniformOn_apply_finset]
  congr 1
  · rw [← Set.ncard_coe_finset, Finset.coe_inter, hfinA.coe_toFinset, hfinS.coe_toFinset]
  · rw [← Set.ncard_coe_finset, hfinA.coe_toFinset]

/-- At `M = n.choose 2`, `orientedErdosRenyiSet n (n.choose 2)` is the set of all tournaments on
`Fin n`. -/
theorem orientedErdosRenyiSet_choose_two (n : ℕ) :
    orientedErdosRenyiSet n (n.choose 2) = {D : Digraph (Fin n) | D.IsTournament} := by
  ext D
  simp only [mem_orientedErdosRenyiSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hOr, harc⟩
    have hcard : #(upperLocations D) = #(upperTriangularPairs (Fin n)) := by
      rw [card_upperLocations_of_isOriented hOr, harc, card_upperTriangularPairs,
        Fintype.card_fin]
    have hEq : upperLocations D = upperTriangularPairs (Fin n) :=
      Finset.eq_of_subset_of_card_le (upperLocations_subset_upperTriangularPairs D) hcard.ge
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hOr.isLoopless, fun u v huv ↦ ⟨fun h ↦ hOr h, fun hnot ↦ ?_⟩⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hmem : (u, v) ∈ upperLocations D := by
        rw [hEq, mem_upperTriangularPairs_iff]
        exact hlt
      rcases (mem_upperLocations_iff.mp hmem).2 with h1 | h2
      · exact h1
      · exact (hnot h2).elim
    · have hmem : (v, u) ∈ upperLocations D := by
        rw [hEq, mem_upperTriangularPairs_iff]
        exact hgt
      rcases (mem_upperLocations_iff.mp hmem).2 with h1 | h2
      · exact (hnot h1).elim
      · exact h2
  · intro hT
    exact ⟨hT.isOriented, by simpa using hT.arcCount_eq_choose_two⟩

/-- **Random tournament specialization (Section 1, `L116`)**: when `M = n.choose 2`, the random
oriented Erdős–Rényi model `orientedErdosRenyiMeasure n (n.choose 2)` coincides with the uniform
random tournament measure `Digraph.uniformTournamentMeasure (Fin n)`. -/
theorem orientedErdosRenyiMeasure_choose_two_eq_uniformTournamentMeasure (n : ℕ) :
    orientedErdosRenyiMeasure n (n.choose 2) = Digraph.uniformTournamentMeasure (Fin n) := by
  rw [orientedErdosRenyiMeasure_def, orientedErdosRenyiSet_choose_two,
    Digraph.uniformTournamentMeasure_def]

/-- Almost every digraph under `orientedErdosRenyiMeasure n M` is loopless. -/
theorem ae_isLoopless_orientedErdosRenyiMeasure (n M : ℕ) :
    ∀ᵐ D ∂orientedErdosRenyiMeasure n M, D.IsLoopless := by
  rw [ae_iff, orientedErdosRenyiMeasure_def,
    ProbabilityTheory.uniformOn_eq_zero_iff (finite_orientedErdosRenyiSet n M)]
  ext D
  simp only [Set.mem_inter_iff, mem_orientedErdosRenyiSet_iff,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  rintro ⟨hOr, _⟩
  exact hOr.isLoopless

/-- Vertex permutation invariance of `orientedErdosRenyiSet n M`. -/
@[simp]
theorem preimage_mapEquiv_orientedErdosRenyiSet (n M : ℕ) (π : Equiv.Perm (Fin n)) :
    (fun D : Digraph (Fin n) ↦ D.mapEquiv π) ⁻¹' orientedErdosRenyiSet n M =
      orientedErdosRenyiSet n M := by
  ext D
  simp only [Set.mem_preimage, mem_orientedErdosRenyiSet_iff]
  have hOr : (D.mapEquiv π).IsOriented ↔ D.IsOriented := by
    constructor
    · intro h u v huv hvu
      exact h (show (D.mapEquiv π).Adj (π u) (π v) by simpa [mapEquiv_adj] using huv)
        (show (D.mapEquiv π).Adj (π v) (π u) by simpa [mapEquiv_adj] using hvu)
    · intro h u v huv hvu
      rw [mapEquiv_adj] at huv hvu
      exact h huv hvu
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hOr.mp h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨hOr.mpr h1, ?_⟩⟩
  · have hDOr : D.IsOriented := hOr.mp h1
    rw [← hDOr.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount,
      ← maxForwardArcCount_mapEquiv D π, ← feedbackArcNumber_mapEquiv D π,
      h1.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount, h2]
  · have hMapOr : (D.mapEquiv π).IsOriented := hOr.mpr h1
    rw [← hMapOr.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount,
      maxForwardArcCount_mapEquiv, feedbackArcNumber_mapEquiv,
      h1.isLoopless.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount, h2]

/-- **Permutation invariance of `orientedErdosRenyiMeasure n M`**: for any vertex permutation
`π : Equiv.Perm (Fin n)`, pushing forward `orientedErdosRenyiMeasure n M` along `D.mapEquiv π`
leaves the measure invariant. -/
theorem map_mapEquiv_perm_orientedErdosRenyiMeasure (n M : ℕ) (π : Equiv.Perm (Fin n)) :
    (orientedErdosRenyiMeasure n M).map (fun D : Digraph (Fin n) ↦ D.mapEquiv π) =
      orientedErdosRenyiMeasure n M := by
  rw [orientedErdosRenyiMeasure_def]
  refine Set.BijOn.map_uniformOn ⟨fun D hD ↦ ?_, ?_, fun D hD ↦ ?_⟩
  · exact (preimage_mapEquiv_orientedErdosRenyiSet n M π).symm.subset hD
  · intro D₁ _ D₂ _ h
    have h' := congrArg (fun E : Digraph (Fin n) ↦ E.mapEquiv π.symm) h
    ext u v
    simpa [mapEquiv_adj] using congrFun (congrFun (congrArg Digraph.Adj h') u) v
  · refine ⟨D.mapEquiv π.symm, ?_, by ext u v; simp [mapEquiv_adj]⟩
    exact (preimage_mapEquiv_orientedErdosRenyiSet n M π.symm).symm.subset hD

/-- The fair probability `1 / 2` in `unitInterval`. -/
noncomputable def halfUnitInterval : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Coercion of `halfUnitInterval` to `ℝ` is `1 / 2`. -/
@[simp]
theorem coe_halfUnitInterval : (halfUnitInterval : ℝ) = 1 / 2 := by
  rfl

/-- **Exact binomial distribution of `Y(D) = D.backwardArcCount id` (Section 2, `L131, L150`)**:
for any `M ≤ n.choose 2`, under `orientedErdosRenyiMeasure n M`, the number of feedback arcs below
the diagonal `D.backwardArcCount id` has the binomial distribution `Bin(M, 1 / 2)`. -/
theorem hasLaw_backwardArcCount_orientedErdosRenyiMeasure {n M : ℕ} (hM : M ≤ n.choose 2) :
    HasLaw (fun D : Digraph (Fin n) ↦ D.backwardArcCount id)
      (ProbabilityTheory.binomial M halfUnitInterval)
      (orientedErdosRenyiMeasure n M) := by
  refine ⟨(measurable_backwardArcCount_id (Fin n)).aemeasurable, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro k
  rw [Measure.map_apply (measurable_backwardArcCount_id (Fin n)) (measurableSet_singleton k),
    orientedErdosRenyiMeasure_apply, ProbabilityTheory.binomial_singleton]
  have hset : orientedErdosRenyiSet n M ∩
      (fun D : Digraph (Fin n) ↦ D.backwardArcCount id) ⁻¹' {k} =
      {D : Digraph (Fin n) |
        D ∈ orientedErdosRenyiSet n M ∧ D.backwardArcCount id = k} := by
    ext D
    simp
  rw [hset, ncard_orientedErdosRenyiSet, ncard_orientedErdosRenyiSet_backwardArcCount_eq]
  have hCpos : 0 < (n.choose 2).choose M := Nat.choose_pos hM
  have hCne0 : ((n.choose 2).choose M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hCpos.ne'
  have hCneTop : ((n.choose 2).choose M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_div_mul_left _ _ hCne0 hCneTop, coe_halfUnitInterval]
  by_cases hk : k ≤ M
  · have hsub : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hsub, mul_assoc, ← pow_add, Nat.add_sub_of_le hk, one_div, inv_pow, ← div_eq_mul_inv,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  · have hchoose : M.choose k = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)
    simp [hchoose]

/-- Real-valued binomial law for `(D.backwardArcCount id : ℝ)` under
`orientedErdosRenyiMeasure n M` when `M ≤ n.choose 2`. -/
theorem hasLaw_cast_backwardArcCount_orientedErdosRenyiMeasure {n M : ℕ} (hM : M ≤ n.choose 2) :
    HasLaw (fun D : Digraph (Fin n) ↦ (D.backwardArcCount id : ℝ))
      ((ProbabilityTheory.binomial M halfUnitInterval).map (Nat.cast : ℕ → ℝ))
      (orientedErdosRenyiMeasure n M) :=
  HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    (hasLaw_backwardArcCount_orientedErdosRenyiMeasure hM)

/-- **Expectation of `Y(D)` (Section 2, `L164`)**: for `M ≤ n.choose 2`, the expected number of
feedback arcs below the diagonal under `orientedErdosRenyiMeasure n M` is `M / 2`. -/
theorem integral_backwardArcCount_orientedErdosRenyiMeasure {n M : ℕ} (hM : M ≤ n.choose 2) :
    ∫ D, (D.backwardArcCount id : ℝ) ∂orientedErdosRenyiMeasure n M = (M : ℝ) / 2 := by
  have h := integral_of_hasLaw_binomial
    (hasLaw_cast_backwardArcCount_orientedErdosRenyiMeasure hM)
  rw [coe_halfUnitInterval] at h
  linarith

/-- **Variance of `Y(D)` (Section 2 Remark, `L171`)**: for `M ≤ n.choose 2`, the variance of
`D.backwardArcCount id` under `orientedErdosRenyiMeasure n M` is `M / 4`. -/
theorem variance_backwardArcCount_orientedErdosRenyiMeasure {n M : ℕ} (hM : M ≤ n.choose 2) :
    Var[fun D : Digraph (Fin n) ↦ (D.backwardArcCount id : ℝ);
      orientedErdosRenyiMeasure n M] = (M : ℝ) / 4 := by
  have h := TauCeti.Probability.variance_of_hasLaw_binomial
    (hasLaw_cast_backwardArcCount_orientedErdosRenyiMeasure hM)
  rw [coe_halfUnitInterval] at h
  linarith

end OrientedErdosRenyiModel

end Papers.arxiv_2409_16443
