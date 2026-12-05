module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vietoris-Rips Persistence Diagrams, Skeleton Filtration, and Interval Equivalence

This module formalizes Vietoris-Rips complexes and filtrations of generalized distance matrices
(Section 2.3.5), the 1-dimensional simplicial complex associated to a simple graph and why the
1-skeleton is the natural Vietoris-Rips choice (Section 4.1, Remark `\ref{rmk:natural_choice}`),
and Edelsbrunner-Harer persistence diagrams on finite filtrations and Vietoris-Rips 1-skeleton
filtrations (including grid-refinement invariance and `[0, b]` interval truncation).

## Main declarations

- `IsDistanceMatrix`, `vrComplex`, `vrSkeletonFunctor`: generalized symmetric zero-diagonal
  `ℝ≥0∞`-valued distance matrices, their Vietoris-Rips abstract simplicial precomplexes, and
  `d`-skeleton filtration functors.
- `graphComplex`, `graphDistanceMatrix`, `skeleton_one_vrComplex_eq_weightSublevel`,
  `skeleton_one_vrComplex_graphDistanceMatrix`: 1-dimensional simplicial precomplex of a simple
  graph and equality between the 1-skeleton of the Vietoris-Rips filtration and weight sublevel
  complexes.
- `rmk_natural_choice_le_graphComplex`, `rmk_natural_choice_stabilizes`,
  `rmk_natural_choice_higher_skeleton_not_le`, `rmk_natural_choice`: the three properties of
  `VR_d^ε(V(G), M(G))` established in Remark `\ref{rmk:natural_choice}`.
- `gridDiagram`, `persistenceDiagramOnFinset`, `persistenceDiagramOnIcc`, `persistenceDiagram`,
  `gridDiagram_succAbove_eq`, `persistenceDiagramOnIcc_zero_eq_persistenceDiagram`:
  Edelsbrunner-Harer persistence diagrams on finite monotone grids and face-monotone filtrations,
  redundant-threshold invariance, and interval equivalence on `[0, b]`.
- `filtrationGridDiagram`, `filtrationDiagramOnFinset`, `filtrationGridDiagram_congr`,
  `matrixThresholds`, `vrOneSkeletonDiagram`, `vrOneSkeletonDiagramOnIcc`,
  `vrOneSkeletonDiagram_graphDistanceMatrix`, `vrOneSkeletonDiagramOnIcc_eq_persistenceDiagram`:
  persistence diagrams of `ℝ`-indexed precomplex filtrations and Vietoris-Rips 1-skeleton
  filtrations, and their exact identification with `persistenceDiagram`.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- Section 2.3.5: `IsDistanceMatrix`, `vrComplex`, `vrComplex_mono`,
  `vrComplex_eq_bot_of_neg`, `finite_faces_vrComplex`, `vrSkeletonFunctor`.
- Section 4.1: `graphComplex`,
  `graphDistanceMatrix`, `skeleton_one_vrComplex_eq_weightSublevel`,
  `skeleton_one_vrComplex_graphDistanceMatrix`, `rmk_natural_choice_le_graphComplex`,
  `rmk_natural_choice_stabilizes`, `rmk_natural_choice_higher_skeleton_not_le`,
  `rmk_natural_choice`.
- Section 4.1 & Section 5.2:
  `gridDiagram`, `persistenceDiagramOnFinset`, `persistenceDiagramOnIcc`, `persistenceDiagram`,
  `gridDiagram_succAbove_eq`, `persistenceDiagramOnIcc_zero_eq_persistenceDiagram`,
  `vrOneSkeletonDiagram`, `vrOneSkeletonDiagramOnIcc`, `vrOneSkeletonDiagram_graphDistanceMatrix`,
  `vrOneSkeletonDiagramOnIcc_eq_persistenceDiagram`.

## Formalization Notes

None (see `TopologicalEdgeDiagram.lean` and `README.md#formalization-notes` for the edge-membership
condition in
Definition `\ref{defn:edge_filtration}` (2)).
-/

public section

open scoped ENNReal
open CategoryTheory PaperLib.CategoryTheory
open PreAbstractSimplicialComplex

namespace Papers.arxiv_2412_17468

/-! ### 1. Vietoris-Rips complexes and filtrations -/

section VietorisRips

/-- A generalized distance matrix on `V` is an `ℝ≥0∞`-valued kernel with zero diagonal and
symmetric off-diagonal entries (not required to satisfy the triangle inequality). -/
@[expose] def IsDistanceMatrix {V : Type*} (M : V → V → ℝ≥0∞) : Prop :=
  (∀ u, M u u = 0) ∧ (∀ u v, M u v = M v u)

/-- Definitional unfolding of `IsDistanceMatrix`. -/
lemma isDistanceMatrix_def {V : Type*} (M : V → V → ℝ≥0∞) :
    IsDistanceMatrix M ↔ (∀ u, M u u = 0) ∧ (∀ u v, M u v = M v u) := Iff.rfl

/-- Characterization of `IsDistanceMatrix`. -/
@[simp, grind =]
lemma isDistanceMatrix_iff {V : Type*} {M : V → V → ℝ≥0∞} :
    IsDistanceMatrix M ↔ (∀ u, M u u = 0) ∧ (∀ u v, M u v = M v u) := Iff.rfl

/-- The Vietoris-Rips abstract simplicial precomplex `VR^ε(V, M)` at scale `ε : ℝ`, whose faces
are nonempty finite subsets of `V` with pairwise `M`-distances bounded by `ENNReal.ofReal ε`
(empty when `ε < 0`). -/
@[expose] def vrComplex {V : Type*} (M : V → V → ℝ≥0∞) (ε : ℝ) :
    PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | 0 ≤ ε ∧ σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, M u v ≤ ENNReal.ofReal ε}
  isRelLowerSet_faces := fun {_} ⟨hε, hσne, hdist⟩ ↦
    ⟨hσne, fun _ hτσ hτne ↦ ⟨hε, hτne, fun u hu v hv ↦ hdist u (hτσ hu) v (hτσ hv)⟩⟩

/-- Definitional unfolding of `vrComplex`. -/
lemma vrComplex_def {V : Type*} (M : V → V → ℝ≥0∞) (ε : ℝ) :
    vrComplex M ε =
      { faces := {σ : Finset V | 0 ≤ ε ∧ σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, M u v ≤ ENNReal.ofReal ε}
        isRelLowerSet_faces := (vrComplex M ε).isRelLowerSet_faces } := rfl

/-- Face membership characterization for `vrComplex`. -/
@[simp, grind =]
lemma mem_vrComplex_iff {V : Type*} {M : V → V → ℝ≥0∞} {ε : ℝ} {σ : Finset V} :
    σ ∈ vrComplex M ε ↔ 0 ≤ ε ∧ σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, M u v ≤ ENNReal.ofReal ε := Iff.rfl

/-- Monotonicity of `vrComplex` in the scale parameter `ε`. -/
theorem vrComplex_mono {V : Type*} (M : V → V → ℝ≥0∞) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    vrComplex M ε₁ ≤ vrComplex M ε₂ := by
  rintro σ ⟨h0, hne, hdist⟩
  exact ⟨h0.trans hε, hne, fun u hu v hv ↦ (hdist u hu v hv).trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- At negative scales `ε < 0`, `vrComplex M ε` is the empty precomplex `⊥`. -/
theorem vrComplex_eq_bot_of_neg {V : Type*} (M : V → V → ℝ≥0∞) {ε : ℝ} (hε : ε < 0) :
    vrComplex M ε = ⊥ :=
  eq_bot_iff.mpr fun _ hσ ↦ (not_le_of_gt hε (mem_vrComplex_iff.mp hσ).1).elim

/-- On a finite vertex type `V`, `vrComplex M ε` has finitely many faces. -/
theorem finite_faces_vrComplex {V : Type*} [Finite V] (M : V → V → ℝ≥0∞) (ε : ℝ) :
    (vrComplex M ε).faces.Finite := by
  have : Fintype V := Fintype.ofFinite V
  exact Set.toFinite _

end VietorisRips

/-! ### 2. 1-dimensional graph simplicial complex and skeleton comparison -/

section GraphComplex

private lemma subset_pair_cases {V : Type*} [DecidableEq V] {u v : V} {τ : Finset V}
    (hτσ : τ ⊆ {u, v}) (hτne : τ.Nonempty) :
    τ = {u, v} ∨ τ = {u} ∨ τ = {v} := by
  have hsub : ∀ x ∈ τ, x = u ∨ x = v := fun x hx ↦ by simpa using hτσ hx
  by_cases hu : u ∈ τ <;> by_cases hv : v ∈ τ
  · exact Or.inl (Finset.Subset.antisymm hτσ
      (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)))
  · refine Or.inr (Or.inl (Finset.Subset.antisymm
      (fun x hx ↦ (hsub x hx).elim (fun h ↦ h ▸ Finset.mem_singleton_self _)
        (fun h ↦ (hv (h ▸ hx)).elim))
      (Finset.singleton_subset_iff.mpr hu)))
  · refine Or.inr (Or.inr (Finset.Subset.antisymm
      (fun x hx ↦ (hsub x hx).elim (fun h ↦ (hu (h ▸ hx)).elim)
        (fun h ↦ h ▸ Finset.mem_singleton_self _))
      (Finset.singleton_subset_iff.mpr hv)))
  · obtain ⟨x, hx⟩ := hτne; rcases hsub x hx with rfl | rfl <;> contradiction

/-- The 1-dimensional abstract simplicial precomplex associated to a simple graph `G`, whose faces
are vertex singletons `{v}` and adjacent vertex pairs `{u, v}`. -/
@[expose] def graphComplex {V : Type*} (G : SimpleGraph V) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | (∃ v, σ = {v}) ∨ (∃ u v, G.Adj u v ∧ (σ : Set V) = {u, v})}
  isRelLowerSet_faces := by
    classical
    rintro σ (⟨v, rfl⟩ | ⟨u, v, hadj, hσ⟩)
    · refine ⟨Finset.singleton_nonempty v, fun τ hτσ hτne ↦ ?_⟩
      rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
      · exact (Finset.not_nonempty_empty hτne).elim
      · exact Or.inl ⟨v, rfl⟩
    · have hσ_eq : σ = {u, v} := Finset.coe_inj.mp (by simpa using hσ)
      subst hσ_eq
      refine ⟨Finset.insert_nonempty u {v}, fun τ hτσ hτne ↦ ?_⟩
      rcases subset_pair_cases hτσ hτne with rfl | rfl | rfl
      · exact Or.inr ⟨u, v, hadj, by simp⟩
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inl ⟨v, rfl⟩

/-- Definitional unfolding of `graphComplex`. -/
lemma graphComplex_def {V : Type*} (G : SimpleGraph V) :
    graphComplex G =
      { faces := {σ : Finset V | (∃ v, σ = {v}) ∨ (∃ u v, G.Adj u v ∧ (σ : Set V) = {u, v})}
        isRelLowerSet_faces := (graphComplex G).isRelLowerSet_faces } := rfl

/-- Set-level face membership characterization for `graphComplex`. -/
lemma mem_graphComplex_iff_set {V : Type*} {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ graphComplex G ↔ (∃ v, σ = {v}) ∨ (∃ u v, G.Adj u v ∧ (σ : Set V) = {u, v}) := Iff.rfl

/-- Face membership characterization for `graphComplex` over `[DecidableEq V]`. -/
@[simp, grind =]
lemma mem_graphComplex_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ graphComplex G ↔ (∃ v, σ = {v}) ∨ (∃ u v, G.Adj u v ∧ σ = {u, v}) := by
  rw [mem_graphComplex_iff_set]
  refine or_congr_right (exists₂_congr fun u v ↦ and_congr_right fun _ ↦ ?_)
  rw [← Finset.coe_inj, Finset.coe_pair]

/-- Every face of `graphComplex G` has at most two vertices. -/
theorem card_le_two_of_mem_graphComplex {V : Type*} {G : SimpleGraph V} {σ : Finset V}
    (hσ : σ ∈ graphComplex G) : σ.card ≤ 2 := by
  classical
  rcases mem_graphComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨u, v, _, rfl⟩
  · simp
  · exact (Finset.card_insert_le u {v}).trans (by simp)

/-- `graphComplex G` has no 2-simplices. -/
theorem isEmpty_graphComplex_simplex_two {V : Type*} (G : SimpleGraph V) :
    IsEmpty ((graphComplex G).Simplex 2) := by
  refine ⟨fun σ ↦ ?_⟩
  have hle := card_le_two_of_mem_graphComplex σ.2.1; have hcard := σ.2.2; omega

/-- On a finite vertex type `V`, `graphComplex G` has finitely many faces. -/
theorem finite_faces_graphComplex {V : Type*} [Finite V] (G : SimpleGraph V) :
    (graphComplex G).faces.Finite := by
  have : Fintype V := Fintype.ofFinite V
  exact Set.toFinite _

/-- Every simplex weight on `graphComplex G` taking value `0` on vertices and nonnegative values
on edges is face-monotone on `graphComplex G`. -/
theorem isFaceMonotone_graphComplex_of_nonneg {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 ≤ w {u, v}) :
    (graphComplex G).IsFaceMonotone w := by
  rintro σ τ hσ hτne hτσ
  rcases mem_graphComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
  · rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
    · exact (Finset.not_nonempty_empty hτne).elim
    · exact le_rfl
  · rcases subset_pair_cases hτσ hτne with rfl | rfl | rfl
    · exact le_rfl
    · rw [hw_vert u]; exact hw_edge u v hadj
    · rw [hw_vert v]; exact hw_edge u v hadj

/-- At any scale `ε ≥ 0`, the 1-skeleton of `vrComplex M ε` coincides with the weight sublevel
precomplex `(graphComplex G).weightSublevel hw ε` whenever `M` vanishes on the diagonal and
satisfies `M u v ≤ ENNReal.ofReal ε ↔ G.Adj u v ∧ w {u, v} ≤ ε` for distinct vertices `u ≠ v`. -/
theorem skeleton_one_vrComplex_eq_weightSublevel {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (M : V → V → ℝ≥0∞) (hM_diag : ∀ u, M u u = 0)
    (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hM_iff : ∀ u v, u ≠ v → (M u v ≤ ENNReal.ofReal ε ↔ G.Adj u v ∧ w {u, v} ≤ ε)) :
    (vrComplex M ε).skeleton 1 = (graphComplex G).weightSublevel hw ε := by
  apply SetLike.ext; intro σ
  simp only [mem_skeleton, mem_vrComplex_iff, mem_weightSublevel_iff, mem_graphComplex_iff]
  constructor
  · rintro ⟨⟨_, hne, hdist⟩, hcard⟩
    have hpos : 1 ≤ σ.card := Finset.card_pos.mpr hne
    rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨Or.inl ⟨v, rfl⟩, by rw [hw_vert v]; exact hε⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      obtain ⟨hadj, hwle⟩ := (hM_iff u v huv).mp (hdist u (Finset.mem_insert_self u {v}) v
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
      exact ⟨Or.inr ⟨u, v, hadj, rfl⟩, hwle⟩
  · rintro ⟨⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩, hwle⟩
    · refine ⟨⟨hε, Finset.singleton_nonempty v, fun x hx y hy ↦ ?_⟩, by simp⟩
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, hM_diag v]; exact bot_le
    · refine ⟨⟨hε, Finset.insert_nonempty u {v}, fun x hx y hy ↦ ?_⟩,
        (Finset.card_insert_le u {v}).trans (by simp)⟩
      rcases eq_or_ne x y with rfl | hxy
      · rw [hM_diag x]; exact bot_le
      · rcases Finset.mem_insert.mp hx with hx_eq | hx' <;>
          rcases Finset.mem_insert.mp hy with hy_eq | hy'
        · exact (hxy (hx_eq.trans hy_eq.symm)).elim
        · rw [hx_eq, Finset.mem_singleton.mp hy'] at hxy ⊢
          exact (hM_iff u v hxy).mpr ⟨hadj, hwle⟩
        · rw [hy_eq, Finset.mem_singleton.mp hx'] at hxy ⊢
          exact (hM_iff v u hxy).mpr ⟨hadj.symm, by rwa [Finset.pair_comm]⟩
        · exact (hxy ((Finset.mem_singleton.mp hx').trans
            (Finset.mem_singleton.mp hy').symm)).elim

/-- Distance matrix `M(G)` associated to a graph `G` and simplex weight `w`, assigning `0` on the
diagonal, `ENNReal.ofReal (w {u, v})` on edges of `G`, and `⊤` on non-edges. -/
@[expose] noncomputable def graphDistanceMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) (u v : V) : ℝ≥0∞ := by
  classical
  exact if u = v then 0 else if G.Adj u v then ENNReal.ofReal (w {u, v}) else ⊤

/-- Definitional unfolding of `graphDistanceMatrix`. -/
lemma graphDistanceMatrix_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) (u v : V) :
    graphDistanceMatrix G w u v = by
      classical
      exact if u = v then 0 else if G.Adj u v then ENNReal.ofReal (w {u, v}) else ⊤ := rfl

/-- `graphDistanceMatrix G w` is a symmetric zero-diagonal distance matrix. -/
theorem isDistanceMatrix_graphDistanceMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) :
    IsDistanceMatrix (graphDistanceMatrix G w) := by
  classical
  refine ⟨fun u ↦ by simp [graphDistanceMatrix], fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simp [graphDistanceMatrix]
  · by_cases hadj : G.Adj u v
    · have hadj' : G.Adj v u := hadj.symm
      simp [graphDistanceMatrix, huv, Ne.symm huv, hadj, hadj', Finset.pair_comm]
    · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
      simp [graphDistanceMatrix, huv, Ne.symm huv, hadj, hadj']

/-- For nonnegative edge weights, the 1-skeleton of `vrComplex (graphDistanceMatrix G w) ε` equals
`(graphComplex G).weightSublevel hw ε` at every scale `ε ≥ 0`. -/
theorem skeleton_one_vrComplex_graphDistanceMatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    (hw_vert : ∀ v, w {v} = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (vrComplex (graphDistanceMatrix G w) ε).skeleton 1 =
      (graphComplex G).weightSublevel hw ε := by
  classical
  refine skeleton_one_vrComplex_eq_weightSublevel G (graphDistanceMatrix G w)
    (isDistanceMatrix_graphDistanceMatrix G w).1 w hw hw_vert hε fun u v huv ↦ ?_
  unfold graphDistanceMatrix
  split_ifs with heq hadj
  · exact (huv heq).elim
  · rw [ENNReal.ofReal_le_ofReal_iff hε]; exact ⟨fun h ↦ ⟨hadj, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ (not_lt_of_ge h ENNReal.ofReal_lt_top).elim, fun h ↦ (hadj h.1).elim⟩

end GraphComplex

/-! ### 3. Edelsbrunner-Harer persistence diagrams on finite filtrations -/

section PersistenceDiagrams

/-- Inclusion-exclusion multiplicity of a finite persistence point `(t i, t j)` (`i < j`) on a
monotone grid `t : Fin (m + 1) → ℝ`. -/
@[expose] noncomputable def gridFiniteMult {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) (i j : Fin (m + 1)) (hij : i < j) : ℕ :=
  let j' : Fin (m + 1) :=
    ⟨j.val - 1, (Nat.sub_lt (Nat.zero_lt_of_lt hij) Nat.zero_lt_one).trans j.isLt⟩
  have hij' : i ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hij)
  let diff := K.persistentSimplicialBetti hw k (ht hij') -
    K.persistentSimplicialBetti hw k (ht hij.le)
  if h0 : 0 < i.val then
    let i' : Fin (m + 1) := ⟨i.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.isLt⟩
    have hi'j' : i' ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_right hij.le 1)
    have hi'j : i' ≤ j := Fin.le_iff_val_le_val.mpr ((Nat.sub_le i.val 1).trans hij.le)
    diff - (K.persistentSimplicialBetti hw k (ht hi'j') -
      K.persistentSimplicialBetti hw k (ht hi'j))
  else diff

/-- Definitional unfolding of `gridFiniteMult`. -/
lemma gridFiniteMult_def {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) (i j : Fin (m + 1)) (hij : i < j) :
    gridFiniteMult K w hw k t ht i j hij =
      let j' : Fin (m + 1) :=
        ⟨j.val - 1, (Nat.sub_lt (Nat.zero_lt_of_lt hij) Nat.zero_lt_one).trans j.isLt⟩
      have hij' : i ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hij)
      let diff := K.persistentSimplicialBetti hw k (ht hij') -
        K.persistentSimplicialBetti hw k (ht hij.le)
      if h0 : 0 < i.val then
        let i' : Fin (m + 1) := ⟨i.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.isLt⟩
        have hi'j' : i' ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_right hij.le 1)
        have hi'j : i' ≤ j := Fin.le_iff_val_le_val.mpr ((Nat.sub_le i.val 1).trans hij.le)
        diff - (K.persistentSimplicialBetti hw k (ht hi'j') -
          K.persistentSimplicialBetti hw k (ht hi'j))
      else diff := rfl

/-- Inclusion-exclusion multiplicity of an essential persistence point `(t i, ⊤)` on a monotone
grid `t : Fin (m + 1) → ℝ`. -/
@[expose] noncomputable def gridEssentialMult {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) (i : Fin (m + 1)) : ℕ :=
  if h0 : 0 < i.val then
    let i' : Fin (m + 1) := ⟨i.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.isLt⟩
    K.persistentSimplicialBetti hw k (ht (Fin.le_last i)) -
      K.persistentSimplicialBetti hw k (ht (Fin.le_last i'))
  else K.persistentSimplicialBetti hw k (ht (Fin.le_last i))

/-- Definitional unfolding of `gridEssentialMult`. -/
lemma gridEssentialMult_def {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) (i : Fin (m + 1)) :
    gridEssentialMult K w hw k t ht i =
      if h0 : 0 < i.val then
        let i' : Fin (m + 1) := ⟨i.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.isLt⟩
        K.persistentSimplicialBetti hw k (ht (Fin.le_last i)) -
          K.persistentSimplicialBetti hw k (ht (Fin.le_last i'))
      else K.persistentSimplicialBetti hw k (ht (Fin.le_last i)) := rfl

/-- Edelsbrunner-Harer degree-`k` persistence diagram on a monotone threshold grid
`t : Fin (m + 1) → ℝ`. -/
@[expose] noncomputable def gridDiagram {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) : Multiset (ℝ × WithTop ℝ) :=
  (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    if hij : i < j then
      Multiset.replicate (gridFiniteMult K w hw k t ht i j hij) (t i, (t j : WithTop ℝ))
    else 0) +
  (∑ i : Fin (m + 1),
    Multiset.replicate (gridEssentialMult K w hw k t ht i) (t i, ⊤))

/-- Definitional unfolding of `gridDiagram`. -/
lemma gridDiagram_def {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) :
    gridDiagram K w hw k t ht =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if hij : i < j then
          Multiset.replicate (gridFiniteMult K w hw k t ht i j hij) (t i, (t j : WithTop ℝ))
        else 0) +
      (∑ i : Fin (m + 1),
        Multiset.replicate (gridEssentialMult K w hw k t ht i) (t i, ⊤)) := rfl

/-- Degree-`k` persistence diagram evaluated on the sorted enumeration of a nonempty finite set of
real thresholds `S : Finset ℝ`. -/
@[expose] noncomputable def persistenceDiagramOnFinset {V : Type*}
    (K : PreAbstractSimplicialComplex V) (w : Finset V → ℝ) (hw : K.IsFaceMonotone w)
    (k : ℕ) (S : Finset ℝ) (hS : S.Nonempty) : Multiset (ℝ × WithTop ℝ) :=
  let m := S.card - 1
  have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
  let t := S.orderEmbOfFin hcard
  gridDiagram K w hw k t t.monotone

/-- Definitional unfolding of `persistenceDiagramOnFinset`. -/
lemma persistenceDiagramOnFinset_def {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) (S : Finset ℝ) (hS : S.Nonempty) :
    persistenceDiagramOnFinset K w hw k S hS =
      let m := S.card - 1
      have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
      let t := S.orderEmbOfFin hcard
      gridDiagram K w hw k t t.monotone := rfl

private lemma persistenceDiagramOnFinset_congr {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {S₁ S₂ : Finset ℝ}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (h : S₁ = S₂) :
    persistenceDiagramOnFinset K w hw k S₁ hS₁ = persistenceDiagramOnFinset K w hw k S₂ hS₂ := by
  subst h; rfl

private lemma persistenceDiagramOnFinset_eq_gridDiagram {V : Type*}
    (K : PreAbstractSimplicialComplex V) (w : Finset V → ℝ) (hw : K.IsFaceMonotone w)
    (k : ℕ) {S : Finset ℝ} (hS : S.Nonempty) {m : ℕ} (hcard : S.card = m + 1) :
    persistenceDiagramOnFinset K w hw k S hS =
      gridDiagram K w hw k (S.orderEmbOfFin hcard) (S.orderEmbOfFin hcard).monotone := by
  rw [persistenceDiagramOnFinset_def]; dsimp only
  generalize_proofs hcard'
  have hm : S.card - 1 = m := by omega
  subst hm; rfl

private lemma iccThresholdFinset_eq {α : Type*} (s : Finset α)
    (w : α → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (insert a (insert b (s.image w))).filter (fun x ↦ a ≤ x ∧ x ≤ b) =
      insert a (insert b ((s.image w).filter (fun x ↦ a ≤ x ∧ x ≤ b))) := by
  classical
  ext x; simp only [Finset.mem_filter, Finset.mem_insert]; grind

/-- Degree-`k` persistence diagram of `(K, w)` restricted to the closed interval `[a, b]` (`a ≤ b`),
using the sorted threshold set `insert a (insert b ((hK.toFinset.image w).filter (a ≤ · ≤ b)))`. -/
@[expose] noncomputable def persistenceDiagramOnIcc {V : Type*}
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (w : Finset V → ℝ)
    (hw : K.IsFaceMonotone w) (a b : ℝ) (hab : a ≤ b) (k : ℕ) : Multiset (ℝ × WithTop ℝ) := by
  classical
  let S := (insert a (insert b (hK.toFinset.image w))).filter (fun x ↦ a ≤ x ∧ x ≤ b)
  have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_insert_self a _, le_rfl, hab⟩⟩
  exact persistenceDiagramOnFinset K w hw k S hS

/-- Definitional unfolding of `persistenceDiagramOnIcc`. -/
lemma persistenceDiagramOnIcc_def {V : Type*} (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (a b : ℝ)
    (hab : a ≤ b) (k : ℕ) :
    persistenceDiagramOnIcc K hK w hw a b hab k =
      persistenceDiagramOnFinset K w hw k
        (insert a (insert b ((hK.toFinset.image w).filter (fun x ↦ a ≤ x ∧ x ≤ b))))
        (Finset.insert_nonempty a _) := by
  classical
  exact persistenceDiagramOnFinset_congr K w hw k
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_insert_self a _, le_rfl, hab⟩⟩
    (Finset.insert_nonempty a _) (iccThresholdFinset_eq hK.toFinset w hab)

/-- Global degree-`k` persistence diagram of `(K, w)` using the sorted threshold set
`insert 0 (hK.toFinset.image w)`. -/
@[expose] noncomputable def persistenceDiagram {V : Type*} (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) :
    Multiset (ℝ × WithTop ℝ) := by
  classical
  exact persistenceDiagramOnFinset K w hw k (insert 0 (hK.toFinset.image w))
    (Finset.insert_nonempty 0 _)

/-- Definitional unfolding of `persistenceDiagram`. -/
lemma persistenceDiagram_def {V : Type*} (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) :
    persistenceDiagram K hK w hw k =
      persistenceDiagramOnFinset K w hw k (insert 0 (hK.toFinset.image w))
        (Finset.insert_nonempty 0 _) := rfl

private lemma orderEmbOfFin_last' {s : Finset ℝ} {m : ℕ} (hcard : s.card = m + 1) :
    s.orderEmbOfFin hcard (Fin.last m) = s.max' (Finset.card_pos.mp (by omega)) := by
  have h : Fin.last m = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ := rfl
  rw [h, Finset.orderEmbOfFin_last hcard (Nat.succ_pos m)]

private lemma orderEmbOfFin_zero' {s : Finset ℝ} {m : ℕ} (hcard : s.card = m + 1) :
    s.orderEmbOfFin hcard 0 = s.min' (Finset.card_pos.mp (by omega)) := by
  have h : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
  rw [h, Finset.orderEmbOfFin_zero hcard (Nat.succ_pos m)]

private lemma betti_congr_endpoints {V : Type*} (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (k : ℕ)
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    K.persistentSimplicialBetti hw k h₁ = K.persistentSimplicialBetti hw k h₂ := by
  subst ha hb; rfl

private noncomputable def bettiAt {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) (a b : ℕ) (ha : a < m + 1) (hb : b < m + 1)
    (hab : a ≤ b) : ℕ :=
  K.persistentSimplicialBetti hw k (ht (Fin.le_iff_val_le_val.mpr
    (show (⟨a, ha⟩ : Fin (m + 1)).val ≤ (⟨b, hb⟩ : Fin (m + 1)).val from hab)))

private lemma bettiAt_congr {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m₁ m₂ : ℕ}
    (t₁ : Fin (m₁ + 1) → ℝ) (ht₁ : Monotone t₁) (t₂ : Fin (m₂ + 1) → ℝ) (ht₂ : Monotone t₂)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < m₁ + 1) (hb₁ : b₁ < m₁ + 1) (hab₁ : a₁ ≤ b₁)
    (ha₂ : a₂ < m₂ + 1) (hb₂ : b₂ < m₂ + 1) (hab₂ : a₂ ≤ b₂)
    (ht_a : t₁ ⟨a₁, ha₁⟩ = t₂ ⟨a₂, ha₂⟩) (ht_b : t₁ ⟨b₁, hb₁⟩ = t₂ ⟨b₂, hb₂⟩) :
    bettiAt K w hw k t₁ ht₁ a₁ b₁ ha₁ hb₁ hab₁ = bettiAt K w hw k t₂ ht₂ a₂ b₂ ha₂ hb₂ hab₂ :=
  betti_congr_endpoints K hw k _ _ ht_a ht_b

private lemma functor_map_eqToHom_bijective {C : Type*} [Category C] {R : Type*} [Ring R]
    (F : C ⥤ ModuleCat R) {X Y : C} (h : X = Y) :
    Function.Bijective (F.map (eqToHom h)).hom := by
  cases h; simp [Function.bijective_id]

private lemma homologyMap_weightSublevel_eq {V : Type*} (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (k : ℕ) {x y : ℝ} (hxy : x ≤ y)
    (h_eq : K.weightSublevel hw x = K.weightSublevel hw y) :
    Function.Bijective (((K.persistentHomologyDiagram hw k).map (homOfLE hxy)).hom) := by
  have hsub : (K.weightSublevelFunctor hw).map (homOfLE hxy) = eqToHom h_eq := Subsingleton.elim _ _
  change Function.Bijective
    (((zmodTwoHomologyFunctor V k).map ((K.weightSublevelFunctor hw).map (homOfLE hxy))).hom)
  rw [hsub]
  exact functor_map_eqToHom_bijective (zmodTwoHomologyFunctor V k) h_eq

private lemma persistentSimplicialBetti_eq_of_weightSublevel_eq_right {V : Type*}
    (K : PreAbstractSimplicialComplex V) {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (k : ℕ)
    {a x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y)
    (h_eq : K.weightSublevel hw x = K.weightSublevel hw y) :
    K.persistentSimplicialBetti hw k (hax.trans hxy) = K.persistentSimplicialBetti hw k hax := by
  have hmor : homOfLE (hax.trans hxy) = homOfLE hax ≫ homOfLE hxy := Subsingleton.elim _ _
  have hcomp : ((K.persistentHomologyDiagram hw k).map (homOfLE (hax.trans hxy))).hom =
      ((K.persistentHomologyDiagram hw k).map (homOfLE hxy)).hom.comp
        ((K.persistentHomologyDiagram hw k).map (homOfLE hax)).hom := by
    rw [hmor, Functor.map_comp, ModuleCat.hom_comp]
  have hinj := (homologyMap_weightSublevel_eq K hw k hxy h_eq).1
  rw [persistentSimplicialBetti_def, persistentSimplicialBetti_def,
    CategoryTheory.persistentBetti_def, CategoryTheory.persistentBetti_def,
    CategoryTheory.persistentSubmodule_def, CategoryTheory.persistentSubmodule_def,
    hcomp, LinearMap.range_comp]
  exact ((LinearMap.range ((K.persistentHomologyDiagram hw k).map
    (homOfLE hax)).hom).equivMapOfInjective _ hinj).finrank_eq.symm

private lemma persistentSimplicialBetti_eq_of_weightSublevel_eq_left {V : Type*}
    (K : PreAbstractSimplicialComplex V) {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (k : ℕ)
    {x y b : ℝ} (hxy : x ≤ y) (hyb : y ≤ b)
    (h_eq : K.weightSublevel hw x = K.weightSublevel hw y) :
    K.persistentSimplicialBetti hw k (hxy.trans hyb) = K.persistentSimplicialBetti hw k hyb := by
  have hmor : homOfLE (hxy.trans hyb) = homOfLE hxy ≫ homOfLE hyb := Subsingleton.elim _ _
  have hcomp : ((K.persistentHomologyDiagram hw k).map (homOfLE (hxy.trans hyb))).hom =
      ((K.persistentHomologyDiagram hw k).map (homOfLE hyb)).hom.comp
        ((K.persistentHomologyDiagram hw k).map (homOfLE hxy)).hom := by
    rw [hmor, Functor.map_comp, ModuleCat.hom_comp]
  have hsurj := (homologyMap_weightSublevel_eq K hw k hxy h_eq).2
  rw [persistentSimplicialBetti_def, persistentSimplicialBetti_def,
    CategoryTheory.persistentBetti_def, CategoryTheory.persistentBetti_def,
    CategoryTheory.persistentSubmodule_def, CategoryTheory.persistentSubmodule_def,
    hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]

private lemma succAbove_pos_iff {m : ℕ} (s p : Fin (m + 1)) :
    0 < (Fin.succAbove s.succ p).val ↔ 0 < p.val := by
  have h0 : Fin.succAbove s.succ 0 = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero s)
  constructor
  · intro h; by_contra hnp
    have hp0 : p = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hp0; rw [h0] at h; exact lt_irrefl 0 h
  · intro h
    have hlt : Fin.succAbove s.succ 0 < Fin.succAbove s.succ p :=
      (Fin.strictMono_succAbove s.succ) (Fin.lt_def.mpr h)
    rw [h0] at hlt; exact Fin.lt_def.mp hlt

private lemma pred_succAbove_succ_cases {m : ℕ} (s p : Fin (m + 1)) (hp : 0 < p.val) :
    (Fin.succAbove s.succ p).val - 1 = (Fin.succAbove s.succ ⟨p.val - 1, by omega⟩).val ∨
    (p.val = s.val + 1 ∧ (Fin.succAbove s.succ p).val - 1 = s.succ.val ∧
      Fin.succAbove s.succ ⟨p.val - 1, by omega⟩ = s.castSucc) := by
  by_cases hps : p ≤ s
  · left
    have hp's : (⟨p.val - 1, by omega⟩ : Fin (m + 1)) ≤ s :=
      Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    simp [Fin.succAbove_succ_of_le s p hps, Fin.succAbove_succ_of_le s _ hp's]
  · have hsp : s < p := lt_of_not_ge hps
    by_cases hval : p.val = s.val + 1
    · right
      have hp'_eq : (⟨p.val - 1, by omega⟩ : Fin (m + 1)) = s := Fin.ext (by dsimp; omega)
      refine ⟨hval, ?_, ?_⟩
      · simp [Fin.succAbove_succ_of_lt s p hsp, hval]
      · rw [hp'_eq, Fin.succAbove_succ_self]
    · left
      have hp' : s < (⟨p.val - 1, by omega⟩ : Fin (m + 1)) := Fin.lt_def.mpr (by dsimp; omega)
      simp [Fin.succAbove_succ_of_lt s p hsp, Fin.succAbove_succ_of_lt s _ hp',
        Nat.sub_add_comm (by omega : 1 ≤ p.val)]

private lemma gridFiniteMult_eq_zero_of_eq_right {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t' : Fin (m + 2) → ℝ) (ht' : Monotone t') (s : Fin (m + 1))
    (h_eq : K.weightSublevel hw (t' s.castSucc) = K.weightSublevel hw (t' s.succ))
    (i : Fin (m + 2)) (hi : i < s.succ) :
    gridFiniteMult K w hw k t' ht' i s.succ hi = 0 := by
  rw [gridFiniteMult_def]; dsimp only
  have his : i ≤ s.castSucc := Nat.lt_succ_iff.mp hi
  have hj' : (⟨s.succ.val - 1, by omega⟩ : Fin (m + 2)) = s.castSucc := Fin.ext (by simp)
  have h1 :
      K.persistentSimplicialBetti hw k
        (ht' (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hi))) =
      K.persistentSimplicialBetti hw k (ht' his) :=
    betti_congr_endpoints K hw k _ _ rfl (congrArg t' hj')
  have h2 := (persistentSimplicialBetti_eq_of_weightSublevel_eq_right K hw k
    (ht' his) (ht' (Fin.castSucc_le_succ s)) h_eq).symm
  rw [h1.trans h2, Nat.sub_self]; split_ifs <;> simp

private lemma gridFiniteMult_eq_zero_of_eq_left {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t' : Fin (m + 2) → ℝ) (ht' : Monotone t') (s : Fin (m + 1))
    (h_eq : K.weightSublevel hw (t' s.castSucc) = K.weightSublevel hw (t' s.succ))
    (j : Fin (m + 2)) (hj : s.succ < j) :
    gridFiniteMult K w hw k t' ht' s.succ j hj = 0 := by
  rw [gridFiniteMult_def]; dsimp only
  split_ifs with h0
  · have hs' : (⟨s.succ.val - 1, by omega⟩ : Fin (m + 2)) = s.castSucc := Fin.ext (by simp)
    let j' : Fin (m + 2) :=
      ⟨j.val - 1, (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.zero_lt_one).trans j.isLt⟩
    have hsj' : s.succ ≤ j' :=
      Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hj)
    have h1 :
        K.persistentSimplicialBetti hw k
          (ht' (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hj))) =
        K.persistentSimplicialBetti hw k
          (ht' (Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_right hj.le 1))) :=
      (persistentSimplicialBetti_eq_of_weightSublevel_eq_left K hw k
        (ht' (Fin.castSucc_le_succ s)) (ht' hsj') h_eq).symm.trans
        (betti_congr_endpoints K hw k _ _ (congrArg t' hs'.symm) rfl)
    have h2 :
        K.persistentSimplicialBetti hw k (ht' hj.le) =
        K.persistentSimplicialBetti hw k
          (ht' (Fin.le_iff_val_le_val.mpr ((Nat.sub_le s.succ.val 1).trans hj.le))) :=
      (persistentSimplicialBetti_eq_of_weightSublevel_eq_left K hw k
        (ht' (Fin.castSucc_le_succ s)) (ht' hj.le) h_eq).symm.trans
        (betti_congr_endpoints K hw k _ _ (congrArg t' hs'.symm) rfl)
    rw [h1, h2, Nat.sub_self]
  · exact (h0 (Nat.succ_pos s.val)).elim

private lemma bettiAt_succAbove_pred {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t' : Fin (m + 2) → ℝ) (ht' : Monotone t') (s : Fin (m + 1))
    (h_eq : K.weightSublevel hw (t' s.castSucc) = K.weightSublevel hw (t' s.succ))
    (a q : Fin (m + 1)) (haq : a < q) :
    let g := Fin.succAbove s.succ
    let t := t' ∘ g
    let ht : Monotone t := ht'.comp (Fin.strictMono_succAbove s.succ).monotone
    have hga : (g a).val < m + 2 := (g a).isLt
    have hgq1 : (g q).val - 1 < m + 2 := by omega
    have hq1 : q.val - 1 < m + 1 := by omega
    have hle1 : (g a).val ≤ (g q).val - 1 := by
      dsimp only [g]
      have := Fin.val_fin_lt.mp ((Fin.strictMono_succAbove s.succ) haq); omega
    bettiAt K w hw k t' ht' (g a).val ((g q).val - 1) hga hgq1 hle1 =
      bettiAt K w hw k t ht a.val (q.val - 1) a.isLt hq1
        (by have := Fin.val_fin_lt.mp haq; omega) := by
  dsimp only
  let g := Fin.succAbove s.succ
  rcases pred_succAbove_succ_cases s q (by have := Fin.val_fin_lt.mp haq; omega) with
    hcase | ⟨hqval, hgq', hgq'_eq⟩
  · exact bettiAt_congr K w hw k _ _ _ _ _ _ _ _ _ _ rfl
      (congrArg t' (Fin.ext (a := ⟨(g q).val - 1, _⟩) (b := g ⟨q.val - 1, _⟩) hcase))
  · have has : a ≤ s := Fin.le_iff_val_le_val.mpr (by have := Fin.val_fin_lt.mp haq; omega)
    have hga_le : g a ≤ s.castSucc := by
      rw [← Fin.succAbove_succ_self s]; exact (Fin.strictMono_succAbove s.succ).monotone has
    have hm1 := betti_congr_endpoints K hw k
      (ht' (Fin.le_iff_val_le_val.mpr (show (⟨(g a).val, (g a).isLt⟩ : Fin (m + 2)).val ≤
        (⟨(g q).val - 1, by omega⟩ : Fin (m + 2)).val from by
          dsimp only [g]
          have := Fin.val_fin_lt.mp ((Fin.strictMono_succAbove s.succ) haq); omega)))
      (ht' (hga_le.trans (Fin.castSucc_le_succ s))) rfl
      (congrArg t' (Fin.ext (a := ⟨(g q).val - 1, _⟩) (b := s.succ) hgq'))
    have hm2 := persistentSimplicialBetti_eq_of_weightSublevel_eq_right K hw k
      (ht' hga_le) (ht' (Fin.castSucc_le_succ s)) h_eq
    exact hm1.trans (hm2.trans (betti_congr_endpoints K hw k _ _ rfl (congrArg t' hgq'_eq.symm)))

private lemma gridFiniteMult_succAbove_succ {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t' : Fin (m + 2) → ℝ) (ht' : Monotone t') (s : Fin (m + 1))
    (h_eq : K.weightSublevel hw (t' s.castSucc) = K.weightSublevel hw (t' s.succ))
    (p q : Fin (m + 1)) (hpq : p < q) :
    let g := Fin.succAbove s.succ
    let t := t' ∘ g
    let ht : Monotone t := ht'.comp (Fin.strictMono_succAbove s.succ).monotone
    gridFiniteMult K w hw k t' ht' (g p) (g q) ((Fin.strictMono_succAbove s.succ) hpq) =
      gridFiniteMult K w hw k t ht p q hpq := by
  dsimp only
  let g := Fin.succAbove s.succ
  let t := t' ∘ g
  let ht : Monotone t := ht'.comp (Fin.strictMono_succAbove s.succ).monotone
  have hgpq := (Fin.strictMono_succAbove s.succ) hpq
  have hdiff1 :
      K.persistentSimplicialBetti hw k
        (ht' (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hgpq))) =
      K.persistentSimplicialBetti hw k
        (ht (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hpq))) :=
    bettiAt_succAbove_pred K w hw k t' ht' s h_eq p q hpq
  have hdiff2 : K.persistentSimplicialBetti hw k (ht' hgpq.le) =
      K.persistentSimplicialBetti hw k (ht hpq.le) := rfl
  rw [gridFiniteMult_def, gridFiniteMult_def]; dsimp only
  split_ifs with hgp hp hp
  · rw [hdiff1, hdiff2]
    let p' : Fin (m + 1) := ⟨p.val - 1, (Nat.sub_lt hp Nat.zero_lt_one).trans p.isLt⟩
    let q' : Fin (m + 1) :=
      ⟨q.val - 1, (Nat.sub_lt (Nat.zero_lt_of_lt hpq) Nat.zero_lt_one).trans q.isLt⟩
    let gp' : Fin (m + 2) :=
      ⟨(g p).val - 1, (Nat.sub_lt hgp Nat.zero_lt_one).trans (g p).isLt⟩
    let gq' : Fin (m + 2) :=
      ⟨(g q).val - 1, (Nat.sub_lt (Nat.zero_lt_of_lt hgpq) Nat.zero_lt_one).trans (g q).isLt⟩
    rcases pred_succAbove_succ_cases s p hp with hcase | ⟨hpval, hgp', hgp'_eq⟩
    · have hp'q : p' < q :=
        Fin.lt_def.mpr (by dsimp [p']; have := Fin.val_fin_lt.mp hpq; omega)
      have h1 :
          K.persistentSimplicialBetti hw k
            (ht' (show gp' ≤ gq' from Nat.sub_le_sub_right hgpq.le 1)) =
          K.persistentSimplicialBetti hw k
            (ht (show p' ≤ q' from Nat.sub_le_sub_right hpq.le 1)) := by
        have hstep1 :
            bettiAt K w hw k t' ht' ((g p).val - 1) ((g q).val - 1)
              ((Nat.sub_lt hgp Nat.zero_lt_one).trans (g p).isLt)
              ((Nat.sub_lt (Nat.zero_lt_of_lt hgpq) Nat.zero_lt_one).trans (g q).isLt)
              (Nat.sub_le_sub_right hgpq.le 1) =
            bettiAt K w hw k t' ht' (g p').val ((g q).val - 1)
              (g p').isLt
              ((Nat.sub_lt (Nat.zero_lt_of_lt hgpq) Nat.zero_lt_one).trans (g q).isLt)
              (Nat.le_sub_one_of_lt ((Fin.strictMono_succAbove s.succ) hp'q)) :=
          bettiAt_congr K w hw k _ _ _ _ _ _ _ _ _ _
            (congrArg t' (Fin.ext (a := gp') (b := g p') hcase)) rfl
        exact hstep1.trans (bettiAt_succAbove_pred K w hw k t' ht' s h_eq p' q hp'q)
      have h2 :
          K.persistentSimplicialBetti hw k
            (ht' (show gp' ≤ g q from (Nat.sub_le (g p).val 1).trans hgpq.le)) =
          K.persistentSimplicialBetti hw k
            (ht (show p' ≤ q from (Nat.sub_le p.val 1).trans hpq.le)) :=
        betti_congr_endpoints K hw k _ _
          (congrArg t' (Fin.ext (a := gp') (b := g p') hcase)) rfl
      rw [h1, h2]
    · have hsq' : s < q' :=
        Fin.lt_def.mpr (by dsimp [q']; have := Fin.val_fin_lt.mp hpq; omega)
      have hsq : s < q := Fin.lt_trans (Fin.lt_def.mpr (by omega)) hpq
      have hgq'_eq : gq' = g q' := by
        apply Fin.ext
        simp [g, gq', q', Fin.succAbove_succ_of_lt s q hsq, Fin.succAbove_succ_of_lt s q' hsq',
          Nat.sub_add_comm (by omega : 1 ≤ q.val)]
      have hsq'_le : s.succ ≤ g q' := by
        dsimp only [g]
        rw [Fin.succAbove_succ_of_lt s q' hsq']; exact Fin.succ_le_succ_iff.mpr hsq'.le
      have hsq_le : s.succ ≤ g q := by
        dsimp only [g]
        rw [Fin.succAbove_succ_of_lt s q hsq]; exact Fin.succ_le_succ_iff.mpr hsq.le
      have hgp_ext : gp' = s.succ := Fin.ext hgp'
      have h1 :
          K.persistentSimplicialBetti hw k
            (ht' (show gp' ≤ gq' from Nat.sub_le_sub_right hgpq.le 1)) =
          K.persistentSimplicialBetti hw k
            (ht (show p' ≤ q' from Nat.sub_le_sub_right hpq.le 1)) :=
        (betti_congr_endpoints K hw k _ (ht' hsq'_le)
          (congrArg t' hgp_ext) (congrArg t' hgq'_eq)).trans
          ((persistentSimplicialBetti_eq_of_weightSublevel_eq_left K hw k
            (ht' (Fin.castSucc_le_succ s)) (ht' hsq'_le) h_eq).symm.trans
            (betti_congr_endpoints K hw k _ _ (congrArg t' hgp'_eq.symm) rfl))
      have h2 :
          K.persistentSimplicialBetti hw k
            (ht' (show gp' ≤ g q from (Nat.sub_le (g p).val 1).trans hgpq.le)) =
          K.persistentSimplicialBetti hw k
            (ht (show p' ≤ q from (Nat.sub_le p.val 1).trans hpq.le)) :=
        (betti_congr_endpoints K hw k _ (ht' hsq_le) (congrArg t' hgp_ext) rfl).trans
          ((persistentSimplicialBetti_eq_of_weightSublevel_eq_left K hw k
            (ht' (Fin.castSucc_le_succ s)) (ht' hsq_le) h_eq).symm.trans
            (betti_congr_endpoints K hw k _ _ (congrArg t' hgp'_eq.symm) rfl))
      rw [h1, h2]
  · exact (hp ((succAbove_pos_iff s p).mp hgp)).elim
  · exact (hgp ((succAbove_pos_iff s p).mpr hp)).elim
  · rw [hdiff1, hdiff2]

private lemma weightSublevel_last_succAbove_eq {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) {m : ℕ}
    (t' : Fin (m + 2) → ℝ) (s : Fin (m + 1))
    (h_eq : K.weightSublevel hw (t' s.castSucc) = K.weightSublevel hw (t' s.succ)) :
    K.weightSublevel hw (t' (Fin.last (m + 1))) =
      K.weightSublevel hw ((t' ∘ Fin.succAbove s.succ) (Fin.last m)) := by
  dsimp only [Function.comp_apply]
  by_cases hs : s = Fin.last m
  · subst hs; rw [Fin.succAbove_succ_self]; exact h_eq.symm
  · have hne : s.succ ≠ Fin.last (m + 1) :=
      fun h ↦ hs (Fin.succ_inj.mp (h.trans (Fin.succ_last m).symm))
    rw [Fin.succAbove_ne_last_last hne]

private lemma gridEssentialMult_eq_zero_at_succ {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t' : Fin (m + 2) → ℝ) (ht' : Monotone t') (s : Fin (m + 1))
    (h_eq : K.weightSublevel hw (t' s.castSucc) = K.weightSublevel hw (t' s.succ)) :
    gridEssentialMult K w hw k t' ht' s.succ = 0 := by
  rw [gridEssentialMult_def]; dsimp only
  split_ifs with h0
  · have hs' : (⟨s.succ.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans s.succ.isLt⟩ : Fin (m + 2)) =
        s.castSucc := Fin.ext (by simp)
    have hbetti : K.persistentSimplicialBetti hw k (ht' (Fin.le_last s.succ)) =
        K.persistentSimplicialBetti hw k
          (ht' (Fin.le_last ⟨s.succ.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans s.succ.isLt⟩)) :=
      (persistentSimplicialBetti_eq_of_weightSublevel_eq_left K hw k
        (ht' (Fin.castSucc_le_succ s)) (ht' (Fin.le_last s.succ)) h_eq).symm.trans
        (betti_congr_endpoints K hw k _ _ (congrArg t' hs'.symm) rfl)
    rw [hbetti, Nat.sub_self]
  · exact (h0 (Nat.succ_pos s.val)).elim

private lemma gridEssentialMult_succAbove_succ {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t' : Fin (m + 2) → ℝ) (ht' : Monotone t') (s : Fin (m + 1))
    (h_eq : K.weightSublevel hw (t' s.castSucc) = K.weightSublevel hw (t' s.succ))
    (p : Fin (m + 1)) :
    let g := Fin.succAbove s.succ
    let t := t' ∘ g
    let ht : Monotone t := ht'.comp (Fin.strictMono_succAbove s.succ).monotone
    gridEssentialMult K w hw k t' ht' (g p) = gridEssentialMult K w hw k t ht p := by
  dsimp only
  let g := Fin.succAbove s.succ
  let t := t' ∘ g
  let ht : Monotone t := ht'.comp (Fin.strictMono_succAbove s.succ).monotone
  have hlast_eq := weightSublevel_last_succAbove_eq K w hw t' s h_eq
  have hlast_betti : ∀ a : Fin (m + 1),
      K.persistentSimplicialBetti hw k (ht' (Fin.le_last (g a))) =
        K.persistentSimplicialBetti hw k (ht (Fin.le_last a)) := fun a ↦
    (betti_congr_endpoints K hw k _ _ rfl rfl).trans
      (persistentSimplicialBetti_eq_of_weightSublevel_eq_right K hw k
        (ht (Fin.le_last a)) (ht' (Fin.le_last (g (Fin.last m)))) hlast_eq.symm)
  rw [gridEssentialMult_def, gridEssentialMult_def]; dsimp only
  split_ifs with hgp hp hp
  · rw [hlast_betti p]
    let p' : Fin (m + 1) := ⟨p.val - 1, (Nat.sub_lt hp Nat.zero_lt_one).trans p.isLt⟩
    rcases pred_succAbove_succ_cases s p hp with hcase | ⟨_, hgp', hgp'_eq⟩
    · rw [betti_congr_endpoints K hw k _ (ht' (Fin.le_last (g p')))
        (congrArg t' (Fin.ext (a := ⟨(g p).val - 1, _⟩) (b := g p') hcase)) rfl,
        hlast_betti p']
    · have hgp_ext :
          (⟨(g p).val - 1, (Nat.sub_lt hgp Nat.zero_lt_one).trans (g p).isLt⟩ : Fin (m + 2)) =
            s.succ := Fin.ext hgp'
      have hbetti : K.persistentSimplicialBetti hw k
          (ht' (Fin.le_last ⟨(g p).val - 1, (Nat.sub_lt hgp Nat.zero_lt_one).trans (g p).isLt⟩)) =
          K.persistentSimplicialBetti hw k (ht' (Fin.le_last (g p'))) :=
        (betti_congr_endpoints K hw k _ (ht' (Fin.le_last s.succ))
          (congrArg t' hgp_ext) rfl).trans
          ((persistentSimplicialBetti_eq_of_weightSublevel_eq_left K hw k
            (ht' (Fin.castSucc_le_succ s)) (ht' (Fin.le_last s.succ)) h_eq).symm.trans
            (betti_congr_endpoints K hw k _ _ (congrArg t' hgp'_eq.symm) rfl))
      rw [hbetti, hlast_betti p']
  · exact (hp ((succAbove_pos_iff s p).mp hgp)).elim
  · exact (hgp ((succAbove_pos_iff s p).mpr hp)).elim
  · exact hlast_betti p

/-- **Grid Refinement / Redundant-Threshold Invariance Lemma**: removing a threshold `t' s.succ`
whose weight sublevel complex coincides with `t' s.castSucc` leaves `gridDiagram` unchanged. -/
theorem gridDiagram_succAbove_eq {V : Type*} (K : PreAbstractSimplicialComplex V)
    (w : Finset V → ℝ) (hw : K.IsFaceMonotone w) (k : ℕ) {m : ℕ}
    (t' : Fin (m + 2) → ℝ) (ht' : Monotone t') (s : Fin (m + 1))
    (h_eq : K.weightSublevel hw (t' s.castSucc) = K.weightSublevel hw (t' s.succ)) :
    gridDiagram K w hw k t' ht' =
      gridDiagram K w hw k (t' ∘ Fin.succAbove s.succ)
        (ht'.comp (Fin.strictMono_succAbove s.succ).monotone) := by
  let g := Fin.succAbove s.succ
  rw [gridDiagram_def, gridDiagram_def]
  congr 1
  · rw [Fin.sum_univ_succAbove _ s.succ]
    have hzero_row : (∑ j : Fin (m + 2),
        if hij : s.succ < j then
          Multiset.replicate (gridFiniteMult K w hw k t' ht' s.succ j hij)
            (t' s.succ, (t' j : WithTop ℝ))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hij
      · rw [gridFiniteMult_eq_zero_of_eq_left K w hw k t' ht' s h_eq j hij, Multiset.replicate_zero]
      · rfl
    rw [hzero_row, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fin.sum_univ_succAbove _ s.succ]
    have hzero_col : (if hij : g p < s.succ then
        Multiset.replicate (gridFiniteMult K w hw k t' ht' (g p) s.succ hij)
          (t' (g p), (t' s.succ : WithTop ℝ))
      else 0) = 0 := by
      split_ifs with hij
      · rw [gridFiniteMult_eq_zero_of_eq_right K w hw k t' ht' s h_eq (g p) hij,
          Multiset.replicate_zero]
      · rfl
    rw [hzero_col, zero_add]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hlt_iff : g p < g q ↔ p < q := (Fin.strictMono_succAbove s.succ).lt_iff_lt
    split_ifs with hij1 hij2 hij2
    · rw [gridFiniteMult_succAbove_succ K w hw k t' ht' s h_eq p q hij2]; rfl
    · exact (hij2 (hlt_iff.mp hij1)).elim
    · exact (hij1 (hlt_iff.mpr hij2)).elim
    · rfl
  · rw [Fin.sum_univ_succAbove _ s.succ,
      gridEssentialMult_eq_zero_at_succ K w hw k t' ht' s h_eq,
      Multiset.replicate_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [gridEssentialMult_succAbove_succ K w hw k t' ht' s h_eq p]; rfl

/-- When all simplex weights of `K` lie in `[0, b]`, the interval persistence diagram on `[0, b]`
coincides with the global persistence diagram `persistenceDiagram`. -/
theorem persistenceDiagramOnIcc_zero_eq_persistenceDiagram {V : Type*}
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (w : Finset V → ℝ)
    (hw : K.IsFaceMonotone w) {b : ℝ} (hb : 0 ≤ b)
    (hw_bounds : ∀ σ ∈ K, 0 ≤ w σ ∧ w σ ≤ b) (k : ℕ) :
    persistenceDiagramOnIcc K hK w hw 0 b hb k = persistenceDiagram K hK w hw k := by
  classical
  rw [persistenceDiagramOnIcc_def, persistenceDiagram_def]
  have hfilter : (hK.toFinset.image w).filter (fun x ↦ 0 ≤ x ∧ x ≤ b) =
      hK.toFinset.image w := by
    rw [Finset.filter_eq_self]
    intro x hx; rcases Finset.mem_image.mp hx with ⟨σ, hσ, rfl⟩
    exact hw_bounds σ (hK.mem_toFinset.mp hσ)
  refine Eq.trans (persistenceDiagramOnFinset_congr K w hw k _
    (Finset.insert_nonempty b (insert 0 (hK.toFinset.image w)))
    (by rw [hfilter, Finset.insert_comm 0 b])) ?_
  let S := insert 0 (hK.toFinset.image w)
  have hS : S.Nonempty := Finset.insert_nonempty 0 _
  by_cases hbS : b ∈ S
  · exact persistenceDiagramOnFinset_congr K w hw k _ hS (Finset.insert_eq_of_mem hbS)
  · let m := S.card - 1
    have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
    have hcard' : (insert b S).card = m + 2 := by rw [Finset.card_insert_of_notMem hbS, hcard]
    let t := S.orderEmbOfFin hcard
    let t' := (insert b S).orderEmbOfFin hcard'
    have hmax_le : ∀ y ∈ insert b S, y ≤ b := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact le_rfl
      · rcases Finset.mem_insert.mp hyS with rfl | hyimg
        · exact hb
        · rcases Finset.mem_image.mp hyimg with ⟨σ, hσ, rfl⟩
          exact (hw_bounds σ (hK.mem_toFinset.mp hσ)).2
    have ht'_last : t' (Fin.last (m + 1)) = b := by
      dsimp only [t']; rw [orderEmbOfFin_last' hcard']
      exact le_antisymm (Finset.max'_le _ _ _ hmax_le)
        (Finset.le_max' (insert b S) b (Finset.mem_insert_self b S))
    have ht_comp : (t' : Fin (m + 2) → ℝ) ∘ Fin.succAbove (Fin.last m).succ = t := by
      refine Finset.orderEmbOfFin_unique hcard (fun p ↦ ?_)
        (t'.strictMono.comp (Fin.strictMono_succAbove (Fin.last m).succ))
      have hmem : t' (Fin.succAbove (Fin.last m).succ p) ∈ insert b S :=
        Finset.orderEmbOfFin_mem (insert b S) hcard' _
      rcases Finset.mem_insert.mp hmem with heq | hmemS
      · exfalso
        exact Fin.succAbove_ne (Fin.last m).succ p
          (t'.injective (heq.trans (ht'_last.symm.trans (congrArg t' (Fin.succ_last m).symm))))
      · exact hmemS
    have hsub_cast : K.weightSublevel hw (t' (Fin.last m).castSucc) = K := by
      refine weightSublevel_eq_self hw fun σ hσ ↦ ?_
      have hwS : w σ ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem w (hK.mem_toFinset.mpr hσ))
      have hcast_eq : t' (Fin.last m).castSucc = t (Fin.last m) := by
        simpa [Fin.succAbove_succ_self] using congrFun ht_comp (Fin.last m)
      rw [hcast_eq]; dsimp only [t]; rw [orderEmbOfFin_last' hcard]
      exact Finset.le_max' S (w σ) hwS
    have hsub_succ : K.weightSublevel hw (t' (Fin.last m).succ) = K := by
      refine weightSublevel_eq_self hw fun σ hσ ↦ ?_
      rw [Fin.succ_last m, ht'_last]; exact (hw_bounds σ hσ).2
    rw [persistenceDiagramOnFinset_eq_gridDiagram K w hw k _ hcard',
      persistenceDiagramOnFinset_eq_gridDiagram K w hw k hS hcard]
    exact (gridDiagram_succAbove_eq K w hw k t' t'.monotone (Fin.last m)
      (hsub_cast.trans hsub_succ.symm)).trans (by congr 1)

end PersistenceDiagrams

/-! ### 4. Vietoris-Rips 1-skeleton persistence diagrams -/

section VROneSkeletonDiagrams

universe u

/-- Functor `ε ↦ (vrComplex M ε).skeleton d` from `ℝ` to `PreAbstractSimplicialComplex V`. -/
@[expose] def vrSkeletonFunctor {V : Type u} (M : V → V → ℝ≥0∞) (d : ℕ) :
    Preorder.Diagram ℝ (PreAbstractSimplicialComplex V) where
  obj ε := (vrComplex M ε).skeleton d
  map h := homOfLE (skeleton_mono (vrComplex_mono M h.le) le_rfl)

/-- Object evaluation of `vrSkeletonFunctor`. -/
@[simp, grind =]
lemma vrSkeletonFunctor_obj {V : Type u} (M : V → V → ℝ≥0∞) (d : ℕ) (ε : ℝ) :
    (vrSkeletonFunctor M d).obj ε = (vrComplex M ε).skeleton d := rfl

/-- Inclusion-exclusion multiplicity of a finite persistence point `(t i, t j)` (`i < j`) for an
arbitrary `ℝ`-indexed precomplex filtration `F`. -/
@[expose] noncomputable def filtrationFiniteMult {V : Type u}
    (F : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) (i j : Fin (m + 1)) (hij : i < j) : ℕ :=
  let D := F ⋙ zmodTwoHomologyFunctor V k
  let j' : Fin (m + 1) :=
    ⟨j.val - 1, (Nat.sub_lt (Nat.zero_lt_of_lt hij) Nat.zero_lt_one).trans j.isLt⟩
  have hij' : i ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hij)
  let diff := CategoryTheory.persistentBetti D (ht hij') -
    CategoryTheory.persistentBetti D (ht hij.le)
  if h0 : 0 < i.val then
    let i' : Fin (m + 1) := ⟨i.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.isLt⟩
    have hi'j' : i' ≤ j' := Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_right hij.le 1)
    have hi'j : i' ≤ j := Fin.le_iff_val_le_val.mpr ((Nat.sub_le i.val 1).trans hij.le)
    diff - (CategoryTheory.persistentBetti D (ht hi'j') -
      CategoryTheory.persistentBetti D (ht hi'j))
  else diff

/-- Inclusion-exclusion multiplicity of an essential persistence point `(t i, ⊤)` for an
arbitrary `ℝ`-indexed precomplex filtration `F`. -/
@[expose] noncomputable def filtrationEssentialMult {V : Type u}
    (F : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) (i : Fin (m + 1)) : ℕ :=
  let D := F ⋙ zmodTwoHomologyFunctor V k
  if h0 : 0 < i.val then
    let i' : Fin (m + 1) := ⟨i.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.isLt⟩
    CategoryTheory.persistentBetti D (ht (Fin.le_last i)) -
      CategoryTheory.persistentBetti D (ht (Fin.le_last i'))
  else CategoryTheory.persistentBetti D (ht (Fin.le_last i))

/-- Degree-`k` persistence diagram of an `ℝ`-indexed precomplex filtration `F` on a monotone grid
`t : Fin (m + 1) → ℝ`. -/
@[expose] noncomputable def filtrationGridDiagram {V : Type u}
    (F : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) : Multiset (ℝ × WithTop ℝ) :=
  (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    if hij : i < j then
      Multiset.replicate (filtrationFiniteMult F k t ht i j hij) (t i, (t j : WithTop ℝ))
    else 0) +
  (∑ i : Fin (m + 1),
    Multiset.replicate (filtrationEssentialMult F k t ht i) (t i, ⊤))

/-- Definitional unfolding of `filtrationGridDiagram`. -/
lemma filtrationGridDiagram_def {V : Type u}
    (F : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t) :
    filtrationGridDiagram F k t ht =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if hij : i < j then
          Multiset.replicate (filtrationFiniteMult F k t ht i j hij) (t i, (t j : WithTop ℝ))
        else 0) +
      (∑ i : Fin (m + 1),
        Multiset.replicate (filtrationEssentialMult F k t ht i) (t i, ⊤)) := rfl

/-- Degree-`k` persistence diagram of an `ℝ`-indexed precomplex filtration `F` evaluated on the
sorted enumeration of a nonempty finite set of real thresholds `S : Finset ℝ`. -/
@[expose] noncomputable def filtrationDiagramOnFinset {V : Type u}
    (F : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ)
    (S : Finset ℝ) (hS : S.Nonempty) : Multiset (ℝ × WithTop ℝ) :=
  let m := S.card - 1
  have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
  let t := S.orderEmbOfFin hcard
  filtrationGridDiagram F k t t.monotone

/-- Definitional unfolding of `filtrationDiagramOnFinset`. -/
lemma filtrationDiagramOnFinset_def {V : Type u}
    (F : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ)
    (S : Finset ℝ) (hS : S.Nonempty) :
    filtrationDiagramOnFinset F k S hS =
      let m := S.card - 1
      have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
      let t := S.orderEmbOfFin hcard
      filtrationGridDiagram F k t t.monotone := rfl

private lemma filtrationDiagramOnFinset_congr_set {V : Type u}
    (F : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ)
    {S₁ S₂ : Finset ℝ} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (h : S₁ = S₂) :
    filtrationDiagramOnFinset F k S₁ hS₁ = filtrationDiagramOnFinset F k S₂ hS₂ := by
  subst h; rfl

private lemma filtrationDiagramOnFinset_eq_filtrationGridDiagram {V : Type u}
    (F : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ)
    {S : Finset ℝ} (hS : S.Nonempty) {m : ℕ} (hcard : S.card = m + 1) :
    filtrationDiagramOnFinset F k S hS =
      filtrationGridDiagram F k (S.orderEmbOfFin hcard) (S.orderEmbOfFin hcard).monotone := by
  rw [filtrationDiagramOnFinset_def]; dsimp only
  generalize_proofs hcard'
  have hm : S.card - 1 = m := by omega
  subst hm; rfl

private lemma filtrationDiagramOnFinset_weightSublevelFunctor {V : Type u}
    (K : PreAbstractSimplicialComplex V) (w : Finset V → ℝ) (hw : K.IsFaceMonotone w)
    (k : ℕ) (S : Finset ℝ) (hS : S.Nonempty) :
    filtrationDiagramOnFinset (K.weightSublevelFunctor hw) k S hS =
      persistenceDiagramOnFinset K w hw k S hS := rfl

private lemma persistentBetti_comp_homology_congr {V : Type u}
    (F₁ F₂ : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ)
    {a b : ℝ} (hab : a ≤ b) (ha : F₁.obj a = F₂.obj a) (hb : F₁.obj b = F₂.obj b) :
    CategoryTheory.persistentBetti (F₁ ⋙ zmodTwoHomologyFunctor V k) hab =
      CategoryTheory.persistentBetti (F₂ ⋙ zmodTwoHomologyFunctor V k) hab := by
  let H := zmodTwoHomologyFunctor V k
  have hsq : F₁.map (homOfLE hab) ≫ eqToHom hb = eqToHom ha ≫ F₂.map (homOfLE hab) :=
    Subsingleton.elim _ _
  have hsqH := congrArg (fun f ↦ (H.map f).hom) hsq
  simp only [Functor.map_comp, ModuleCat.hom_comp] at hsqH
  have hea := functor_map_eqToHom_bijective H ha
  have heb := functor_map_eqToHom_bijective H hb
  rw [CategoryTheory.persistentBetti_def, CategoryTheory.persistentBetti_def,
    CategoryTheory.persistentSubmodule_def, CategoryTheory.persistentSubmodule_def]
  change Module.finrank (ZMod 2) (LinearMap.range ((H.map (F₁.map (homOfLE hab))).hom)) =
    Module.finrank (ZMod 2) (LinearMap.range ((H.map (F₂.map (homOfLE hab))).hom))
  have hr1 : LinearMap.range
      (((H.map (eqToHom hb)).hom).comp ((H.map (F₁.map (homOfLE hab))).hom)) =
      (LinearMap.range ((H.map (F₁.map (homOfLE hab))).hom)).map
        ((H.map (eqToHom hb)).hom) := LinearMap.range_comp _ _
  have hr2 : LinearMap.range
      (((H.map (F₂.map (homOfLE hab))).hom).comp ((H.map (eqToHom ha)).hom)) =
      LinearMap.range ((H.map (F₂.map (homOfLE hab))).hom) :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hea.2)
  rw [hsqH] at hr1
  have hrange_eq : (LinearMap.range ((H.map (F₁.map (homOfLE hab))).hom)).map
      ((H.map (eqToHom hb)).hom) =
      LinearMap.range ((H.map (F₂.map (homOfLE hab))).hom) := hr1.symm.trans hr2
  rw [← hrange_eq]
  exact ((LinearMap.range ((H.map (F₁.map (homOfLE hab))).hom)).equivMapOfInjective
    ((H.map (eqToHom hb)).hom) heb.1).finrank_eq

/-- If two precomplex filtrations `F₁` and `F₂` agree at every point of a monotone grid `t`,
their grid persistence diagrams are identical. -/
theorem filtrationGridDiagram_congr {V : Type u}
    (F₁ F₂ : Preorder.Diagram ℝ (PreAbstractSimplicialComplex V)) (k : ℕ) {m : ℕ}
    (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hobj : ∀ i : Fin (m + 1), F₁.obj (t i) = F₂.obj (t i)) :
    filtrationGridDiagram F₁ k t ht = filtrationGridDiagram F₂ k t ht := by
  have hbetti : ∀ {i j : Fin (m + 1)} (hij : i ≤ j),
      CategoryTheory.persistentBetti (F₁ ⋙ zmodTwoHomologyFunctor V k) (ht hij) =
        CategoryTheory.persistentBetti (F₂ ⋙ zmodTwoHomologyFunctor V k) (ht hij) :=
    fun hij ↦ persistentBetti_comp_homology_congr F₁ F₂ k (ht hij) (hobj _) (hobj _)
  rw [filtrationGridDiagram_def, filtrationGridDiagram_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · congr 1
      dsimp only [filtrationFiniteMult]
      rw [hbetti (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt hij)), hbetti hij.le]
      split_ifs with h0
      · rw [hbetti (Fin.le_iff_val_le_val.mpr (Nat.sub_le_sub_right hij.le 1)),
          hbetti (Fin.le_iff_val_le_val.mpr ((Nat.sub_le i.val 1).trans hij.le))]
      · rfl
    · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    dsimp only [filtrationEssentialMult]
    split_ifs with h0
    · rw [hbetti (Fin.le_last i),
        hbetti (Fin.le_last ⟨i.val - 1, (Nat.sub_lt h0 Nat.zero_lt_one).trans i.isLt⟩)]
    · exact hbetti (Fin.le_last i)

/-- Finite real-valued pairwise distance thresholds appearing in an `ℝ≥0∞`-valued distance
matrix `M`. -/
@[expose] noncomputable def matrixThresholds {V : Type*} [Fintype V]
    (M : V → V → ℝ≥0∞) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter (fun p ↦ M p.1 p.2 < ⊤)).image
    (fun p ↦ (M p.1 p.2).toReal)

@[simp, grind =]
lemma mem_matrixThresholds_iff {V : Type*} [Fintype V]
    (M : V → V → ℝ≥0∞) (x : ℝ) :
    x ∈ matrixThresholds M ↔ ∃ u v : V, M u v < ⊤ ∧ (M u v).toReal = x := by
  classical
  simp [matrixThresholds]

/-- Global degree-`k` persistence diagram of the 1-skeleton Vietoris-Rips filtration
`{VR_1^ε(V, M)}_{ε ∈ ℝ}` associated to a distance matrix `M`. -/
@[expose] noncomputable def vrOneSkeletonDiagram {V : Type u} [Fintype V]
    (M : V → V → ℝ≥0∞) (k : ℕ) : Multiset (ℝ × WithTop ℝ) := by
  classical
  exact filtrationDiagramOnFinset (vrSkeletonFunctor M 1) k
    (insert 0 (matrixThresholds M)) (Finset.insert_nonempty 0 _)

/-- Definitional unfolding of `vrOneSkeletonDiagram`. -/
lemma vrOneSkeletonDiagram_def {V : Type u} [Fintype V] (M : V → V → ℝ≥0∞) (k : ℕ) :
    vrOneSkeletonDiagram M k = by
      classical
      exact filtrationDiagramOnFinset (vrSkeletonFunctor M 1) k
        (insert 0 (matrixThresholds M)) (Finset.insert_nonempty 0 _) := rfl

/-- Degree-`k` persistence diagram of the 1-skeleton Vietoris-Rips filtration
`{VR_1^ε(V, M)}_{ε ∈ [a, b]}` restricted to the closed scale interval `[a, b]`. -/
@[expose] noncomputable def vrOneSkeletonDiagramOnIcc {V : Type u} [Fintype V]
    (M : V → V → ℝ≥0∞) (a b : ℝ) (_hab : a ≤ b) (k : ℕ) : Multiset (ℝ × WithTop ℝ) := by
  classical
  exact filtrationDiagramOnFinset (vrSkeletonFunctor M 1) k
    (insert a (insert b ((matrixThresholds M).filter (fun x ↦ a ≤ x ∧ x ≤ b))))
    (Finset.insert_nonempty a _)

/-- Definitional unfolding of `vrOneSkeletonDiagramOnIcc`. -/
lemma vrOneSkeletonDiagramOnIcc_def {V : Type u} [Fintype V]
    (M : V → V → ℝ≥0∞) (a b : ℝ) (hab : a ≤ b) (k : ℕ) :
    vrOneSkeletonDiagramOnIcc M a b hab k = by
      classical
      exact filtrationDiagramOnFinset (vrSkeletonFunctor M 1) k
        (insert a (insert b ((matrixThresholds M).filter (fun x ↦ a ≤ x ∧ x ≤ b))))
        (Finset.insert_nonempty a _) := rfl

/-- On `[0, b]`, if the 1-skeleton of `vrComplex M ε` matches `(graphComplex G).weightSublevel hw ε`
for all `ε ∈ [0, b]` and the `[0, b]`-filtered thresholds of `M` match those of `w`, then
`vrOneSkeletonDiagramOnIcc M 0 b hb k` equals `persistenceDiagram (graphComplex G) hK w hw k`. -/
theorem vrOneSkeletonDiagramOnIcc_eq_persistenceDiagram_of_threshold_eq {V : Type u}
    [Fintype V] (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite)
    (M : V → V → ℝ≥0∞) (w : Finset V → ℝ) (hw : (graphComplex G).IsFaceMonotone w)
    {b : ℝ} (hb : 0 ≤ b) (hw_bounds : ∀ σ ∈ graphComplex G, 0 ≤ w σ ∧ w σ ≤ b)
    (hsub : ∀ ε : ℝ, 0 ≤ ε → ε ≤ b →
      (vrComplex M ε).skeleton 1 = (graphComplex G).weightSublevel hw ε)
    (hthresh :
      insert 0 (insert b ((matrixThresholds M).filter (fun x ↦ 0 ≤ x ∧ x ≤ b))) =
        insert 0 (insert b ((hK.toFinset.image w).filter (fun x ↦ 0 ≤ x ∧ x ≤ b))))
    (k : ℕ) :
    vrOneSkeletonDiagramOnIcc M 0 b hb k = persistenceDiagram (graphComplex G) hK w hw k := by
  classical
  let S := insert 0 (insert b ((hK.toFinset.image w).filter (fun x ↦ 0 ≤ x ∧ x ≤ b)))
  have hS : S.Nonempty := Finset.insert_nonempty 0 _
  let m := S.card - 1
  have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
  rw [← persistenceDiagramOnIcc_zero_eq_persistenceDiagram (graphComplex G) hK w hw hb hw_bounds k,
    persistenceDiagramOnIcc_def, vrOneSkeletonDiagramOnIcc_def,
    filtrationDiagramOnFinset_congr_set (vrSkeletonFunctor M 1) k
      (Finset.insert_nonempty 0 _) hS hthresh,
    ← filtrationDiagramOnFinset_weightSublevelFunctor (graphComplex G) w hw k,
    filtrationDiagramOnFinset_eq_filtrationGridDiagram (vrSkeletonFunctor M 1) k hS hcard,
    filtrationDiagramOnFinset_eq_filtrationGridDiagram
      ((graphComplex G).weightSublevelFunctor hw) k hS hcard]
  refine filtrationGridDiagram_congr (vrSkeletonFunctor M 1)
    ((graphComplex G).weightSublevelFunctor hw) k (S.orderEmbOfFin hcard)
    (S.orderEmbOfFin hcard).monotone fun i ↦ ?_
  have hmem := Finset.orderEmbOfFin_mem S hcard i
  have hbounds : 0 ≤ S.orderEmbOfFin hcard i ∧ S.orderEmbOfFin hcard i ≤ b := by
    rcases Finset.mem_insert.mp hmem with h0 | hmem'
    · exact ⟨h0 ▸ le_rfl, h0 ▸ hb⟩
    · rcases Finset.mem_insert.mp hmem' with hb' | hfilt
      · exact ⟨hb' ▸ hb, hb' ▸ le_rfl⟩
      · exact (Finset.mem_filter.mp hfilt).2
  exact hsub _ hbounds.1 hbounds.2

/-- For any finite simple graph `G` with zero vertex weights and nonnegative edge weights `w`,
the global 1-skeleton Vietoris-Rips persistence diagram `vrOneSkeletonDiagram` of
`graphDistanceMatrix G w` equals `persistenceDiagram (graphComplex G) hK w hw k`. -/
theorem vrOneSkeletonDiagram_graphDistanceMatrix {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hK : (graphComplex G).faces.Finite) (w : Finset V → ℝ)
    (hw : (graphComplex G).IsFaceMonotone w) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 ≤ w {u, v}) (k : ℕ) :
    vrOneSkeletonDiagram (graphDistanceMatrix G w) k =
      persistenceDiagram (graphComplex G) hK w hw k := by
  classical
  have hthresh :
      insert 0 (matrixThresholds (graphDistanceMatrix G w)) =
        insert 0 (hK.toFinset.image w) := by
    ext x
    simp only [Finset.mem_insert, matrixThresholds, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, hK.mem_toFinset]
    constructor
    · rintro (rfl | ⟨⟨u, v⟩, hlt, rfl⟩)
      · exact Or.inl rfl
      · by_cases huv : u = v
        · subst huv; simp [graphDistanceMatrix]
        · by_cases hadj : G.Adj u v
          · right
            refine ⟨{u, v}, mem_graphComplex_iff.mpr (Or.inr ⟨u, v, hadj, rfl⟩), ?_⟩
            rw [graphDistanceMatrix_def]; simp [huv, hadj, ENNReal.toReal_ofReal (hw_edge u v hadj)]
          · exfalso
            rw [graphDistanceMatrix_def] at hlt
            simp [huv, hadj] at hlt
    · rintro (rfl | ⟨σ, hσ, rfl⟩)
      · exact Or.inl rfl
      · rcases mem_graphComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
        · rw [hw_vert v]; exact Or.inl rfl
        · right
          refine ⟨(u, v), ?_, ?_⟩
          · rw [graphDistanceMatrix_def]; simp [hadj.ne, hadj, ENNReal.ofReal_lt_top]
          · rw [graphDistanceMatrix_def]
            simp [hadj.ne, hadj, ENNReal.toReal_ofReal (hw_edge u v hadj)]
  let S := insert 0 (hK.toFinset.image w)
  have hS : S.Nonempty := Finset.insert_nonempty 0 _
  let m := S.card - 1
  have hcard : S.card = m + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hS)).symm
  rw [vrOneSkeletonDiagram_def, persistenceDiagram_def,
    filtrationDiagramOnFinset_congr_set (vrSkeletonFunctor (graphDistanceMatrix G w) 1) k
      (Finset.insert_nonempty 0 _) hS hthresh,
    ← filtrationDiagramOnFinset_weightSublevelFunctor (graphComplex G) w hw k,
    filtrationDiagramOnFinset_eq_filtrationGridDiagram
      (vrSkeletonFunctor (graphDistanceMatrix G w) 1) k hS hcard,
    filtrationDiagramOnFinset_eq_filtrationGridDiagram
      ((graphComplex G).weightSublevelFunctor hw) k hS hcard]
  refine filtrationGridDiagram_congr (vrSkeletonFunctor (graphDistanceMatrix G w) 1)
    ((graphComplex G).weightSublevelFunctor hw) k (S.orderEmbOfFin hcard)
    (S.orderEmbOfFin hcard).monotone fun i ↦ ?_
  have hmem := Finset.orderEmbOfFin_mem S hcard i
  have hnonneg : 0 ≤ S.orderEmbOfFin hcard i := by
    rcases Finset.mem_insert.mp hmem with h0 | himg
    · exact h0 ▸ le_rfl
    · rcases Finset.mem_image.mp himg with ⟨σ, hσ, hσw⟩
      rw [← hσw]
      rcases mem_graphComplex_iff.mp (hK.mem_toFinset.mp hσ) with ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩
      · rw [hw_vert v]
      · exact hw_edge u v hadj
  exact skeleton_one_vrComplex_graphDistanceMatrix G w hw hw_vert hnonneg

end VROneSkeletonDiagrams

/-! ### 5. Naturality of the 1-skeleton vs higher skeleta -/

section RemarkNaturalChoice

/-- For every scale `ε : ℝ` (in particular `ε > 0`), the 1-skeleton `VR_1^ε(V(G), M(G))` embeds
as a subcomplex of `graphComplex G`. -/
theorem rmk_natural_choice_le_graphComplex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) (ε : ℝ) :
    (vrComplex (graphDistanceMatrix G w) ε).skeleton 1 ≤ graphComplex G := by
  intro σ hσ
  rcases mem_skeleton.mp hσ with ⟨hvr, hcard⟩
  rcases mem_vrComplex_iff.mp hvr with ⟨_, hne, hdist⟩
  have hpos : 1 ≤ σ.card := Finset.card_pos.mpr hne
  rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    exact mem_graphComplex_iff.mpr (Or.inl ⟨v, rfl⟩)
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
    have hle := hdist u (Finset.mem_insert_self u {v}) v
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    rw [graphDistanceMatrix_def] at hle
    by_cases hadj : G.Adj u v
    · exact mem_graphComplex_iff.mpr (Or.inr ⟨u, v, hadj, rfl⟩)
    · exfalso; simp [huv, hadj] at hle

/-- On any finite simple graph `G` with zero vertex weights and nonnegative edge weights `w`,
there exists `ε₀ > 0` such that for all `ε ≥ ε₀`, `VR_1^ε(V(G), M(G)) = graphComplex G`. -/
theorem rmk_natural_choice_stabilizes {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 ≤ w {u, v}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, ε₀ ≤ ε → (vrComplex (graphDistanceMatrix G w) ε).skeleton 1 = graphComplex G := by
  let _ : Fintype V := Fintype.ofFinite V
  let hw := isFaceMonotone_graphComplex_of_nonneg G w hw_vert hw_edge
  let ε₀ : ℝ := 1 + ∑ u : V, ∑ v : V, max (w {u, v}) 0
  have hsum_nonneg : 0 ≤ ∑ u : V, ∑ v : V, max (w {u, v}) 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨ε₀, by dsimp [ε₀]; linarith, fun ε hε ↦ ?_⟩
  have hε0 : 0 ≤ ε := by dsimp [ε₀] at hε; linarith
  rw [skeleton_one_vrComplex_graphDistanceMatrix G w hw hw_vert hε0]
  refine weightSublevel_eq_self hw fun σ hσ ↦ ?_
  rcases mem_graphComplex_iff.mp hσ with ⟨v, rfl⟩ | ⟨u, v, _, rfl⟩
  · rw [hw_vert v]; exact hε0
  · have hle_inner : max (w {u, v}) 0 ≤ ∑ v' : V, max (w {u, v'}) 0 :=
      Finset.single_le_sum (f := fun v' : V ↦ max (w {u, v'}) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ v)
    have hle_outer : ∑ v' : V, max (w {u, v'}) 0 ≤ ∑ u' : V, ∑ v' : V, max (w {u', v'}) 0 :=
      Finset.single_le_sum (f := fun u' : V ↦ ∑ v' : V, max (w {u', v'}) 0)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ u)
    have hle_max : w {u, v} ≤ max (w {u, v}) 0 := le_max_left _ _
    dsimp [ε₀] at hε
    linarith

/-- For every `d ≥ 2`, there exist a finite simple graph `G` (the triangle `K_3` on `Fin 3`),
edge weights `w`, and a scale `ε > 0` (`ε = 1`) such that `VR_d^ε(V(G), M(G))` is not a
subcomplex of `graphComplex G`. -/
theorem rmk_natural_choice_higher_skeleton_not_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ (G : SimpleGraph (Fin 3)) (w : Finset (Fin 3) → ℝ) (ε : ℝ),
      (∀ v, w {v} = 0) ∧ (∀ u v, G.Adj u v → 0 < w {u, v}) ∧ 0 < ε ∧
      ¬ ((vrComplex (graphDistanceMatrix G w) ε).skeleton d ≤ graphComplex G) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let w : Finset (Fin 3) → ℝ := fun σ ↦ if σ.card ≤ 1 then 0 else 1
  refine ⟨G, w, 1, fun v ↦ by simp [w], fun u v hadj ↦ ?_, zero_lt_one, fun hle ↦ ?_⟩
  · have hcard : ({u, v} : Finset (Fin 3)).card = 2 := Finset.card_pair hadj.ne
    simp [w, hcard]
  · have huniv_vr : (Finset.univ : Finset (Fin 3)) ∈
        (vrComplex (graphDistanceMatrix G w) 1).skeleton d := by
      refine mem_skeleton.mpr ⟨mem_vrComplex_iff.mpr ⟨zero_le_one, Finset.univ_nonempty, ?_⟩, ?_⟩
      · intro u _ v _
        by_cases huv : u = v
        · subst huv; simp [graphDistanceMatrix]
        · have hadj : G.Adj u v := (SimpleGraph.top_adj u v).mpr huv
          have hcard : ({u, v} : Finset (Fin 3)).card = 2 := Finset.card_pair huv
          rw [graphDistanceMatrix_def]
          simp [huv, hadj, w, hcard]
      · simp; omega
    have hcard_le := card_le_two_of_mem_graphComplex (hle huniv_vr)
    simp at hcard_le

/-- Naturality of the 1-skeleton Vietoris-Rips filtration: for every finite graph `G` with zero
vertex weights and nonnegative edge weights `w`, `VR_1^ε(V(G), M(G))` embeds into
`graphComplex G` for all `ε > 0` and stabilizes to `graphComplex G` for large `ε`, whereas for
every `d ≥ 2`, `VR_d^ε` fails to embed into `graphComplex` on `K_3` at `ε = 1`. -/
theorem rmk_natural_choice {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ) (hw_vert : ∀ v, w {v} = 0)
    (hw_edge : ∀ u v, G.Adj u v → 0 ≤ w {u, v}) :
    (∀ ε : ℝ, 0 < ε → (vrComplex (graphDistanceMatrix G w) ε).skeleton 1 ≤ graphComplex G) ∧
    (∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, ε₀ ≤ ε → (vrComplex (graphDistanceMatrix G w) ε).skeleton 1 = graphComplex G) ∧
    (∀ d : ℕ, 2 ≤ d →
      ∃ (H : SimpleGraph (Fin 3)) (wH : Finset (Fin 3) → ℝ) (ε : ℝ),
        (∀ v, wH {v} = 0) ∧ (∀ u v, H.Adj u v → 0 < wH {u, v}) ∧ 0 < ε ∧
        ¬ ((vrComplex (graphDistanceMatrix H wH) ε).skeleton d ≤ graphComplex H)) :=
  ⟨fun ε _ ↦ rmk_natural_choice_le_graphComplex G w ε,
    rmk_natural_choice_stabilizes G w hw_vert hw_edge,
    fun _ hd ↦ rmk_natural_choice_higher_skeleton_not_le hd⟩

/-- Sharp per-graph characterization for Remark `rmk:natural_choice` item (3): if `G` contains a
triangle `(a, b, c)`, then for every `d ≥ 2`, there exists `ε > 0` such that
`VR_d^ε(V(G), M(G))` is not a subcomplex of `graphComplex G`. -/
theorem rmk_natural_choice_higher_skeleton_not_le_of_triangle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (w : Finset V → ℝ)
    (hw_edge : ∀ u v, G.Adj u v → 0 ≤ w {u, v}) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) {d : ℕ} (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧
      ¬ ((vrComplex (graphDistanceMatrix G w) ε).skeleton d ≤ graphComplex G) := by
  let ε : ℝ := 1 + w {a, b} + w {b, c} + w {a, c}
  have hε_pos : 0 < ε := by
    have := hw_edge a b hab; have := hw_edge b c hbc; have := hw_edge a c hac
    dsimp [ε]; linarith
  refine ⟨ε, hε_pos, fun hle ↦ ?_⟩
  let τ : Finset V := {a, b, c}
  have hτ_card : τ.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, hac.ne]
  have hτ_vr : τ ∈ (vrComplex (graphDistanceMatrix G w) ε).skeleton d := by
    refine mem_skeleton.mpr ⟨mem_vrComplex_iff.mpr ⟨hε_pos.le, ⟨a, by simp [τ]⟩, ?_⟩, ?_⟩
    · intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; simp [graphDistanceMatrix]
      · have h1 := hw_edge a b hab
        have h2 := hw_edge b c hbc
        have h3 := hw_edge a c hac
        simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · rw [graphDistanceMatrix_def]; simp only [hxy, ↓reduceIte, hab]
          exact ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
        · rw [graphDistanceMatrix_def]; simp only [hxy, ↓reduceIte, hac]
          exact ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
        · rw [graphDistanceMatrix_def]; simp only [hxy, ↓reduceIte, hab.symm, Finset.pair_comm]
          exact ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
        · exact absurd rfl hxy
        · rw [graphDistanceMatrix_def]; simp only [hxy, ↓reduceIte, hbc]
          exact ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
        · rw [graphDistanceMatrix_def]; simp only [hxy, ↓reduceIte, hac.symm, Finset.pair_comm]
          exact ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
        · rw [graphDistanceMatrix_def]; simp only [hxy, ↓reduceIte, hbc.symm, Finset.pair_comm]
          exact ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
        · exact absurd rfl hxy
    · rw [hτ_card]; omega
  have hcard_le := card_le_two_of_mem_graphComplex (hle hτ_vr)
  omega

/-- Counterexample to the literal per-graph reading of Remark `rmk:natural_choice` item (3) on a
triangle-free graph: on `K_2` (a connected simple graph on `Fin 2` with a positive edge weight),
for every `d ≥ 2` and every `ε > 0`, `VR_d^ε(V(K_2), M(K_2))` still embeds into
`graphComplex K_2`. -/
theorem rmk_natural_choice_triangle_free_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Finset (Fin 2) → ℝ := fun σ ↦ if σ.card ≤ 1 then 0 else 1
    (∀ v, w {v} = 0) ∧ (∀ u v, G.Adj u v → 0 < w {u, v}) ∧
    ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      (vrComplex (graphDistanceMatrix G w) ε).skeleton d ≤ graphComplex G := by
  intro G w
  refine ⟨fun v ↦ by simp [w], fun u v hadj ↦ by simp [w, Finset.card_pair hadj.ne], ?_⟩
  intro d _ ε _ σ hσ
  have hmem := (mem_skeleton.mp hσ).1
  have hcard : σ.card ≤ 2 := (Finset.card_le_univ σ).trans (by simp)
  exact rmk_natural_choice_le_graphComplex G w ε (mem_skeleton.mpr ⟨hmem, by omega⟩)

end RemarkNaturalChoice

end Papers.arxiv_2412_17468

