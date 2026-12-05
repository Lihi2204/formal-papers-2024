module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A new class of
   bi-transversal matroids", arXiv:2402.17473, https://arxiv.org/abs/2402.17473. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17473.BaseCounting
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Simple

/-!
# Worked Examples, Figure 1, and Table 1 (`arXiv:2402.17473`, Figure 1 & Example 2.2)

Formalizes Figure 1 (`\label{labeling}`), the `α`-vector calculation (`a-new-class.tex:80`),
an intended-domain non-vacuity witness for `TM(G)` on a multigraph with loops and parallel edges,
and all Table 1 and Example 2.2 (`\label{exam}`) computations from Mahdi Ebrahimi, *A new class
of bi-transversal matroids* (`a-new-class.tex`, `arXiv:2402.17473`).

## Main declarations

- `fig1Graph1`, `fig1Graph1_degree`, `fig1Alpha`, `fig1Phi1`, `fig1Phi1_isLabeling`,
  `fig1Phi1_height`, `fig1X`, `fig1X_subset_groundSet`, `fig1X_alphaVec`, `fig1Graph1_nonvacuous`,
  `fig1Graph2`, `fig1Graph2_degree`, `fig1Beta`, `fig1Phi2`, `fig1Phi2_isLabeling`,
  `fig1Phi2_height`: Figure 1 (`\label{labeling}`, `a-new-class.tex:62–80`, `labling.pdf`).
- `K4Graph`, `K6Graph`, `K6DeletedVerts`, `K4Enum`, `K6DelEnum`, `K4Graph_degree`,
  `K6Graph_degree`, `K4Graph_card_orientation`, `table1Rows`, `table1TupleSet`,
  `K4Graph_outdegreeTuples_eq`, `K4Graph_outdegreeTuples_card`, `table1Rows_fiber_ncard`,
  `table1Rows_sum_card`, `table1Rows_aBar`, `table1Rows_aTilde`, `K4Graph_outdegree_choose_sum`,
  `TM_K4Graph_ncard_bases`, `K6Delete_iso_K4`, `K6Delete_outdegreeTuples_eq`,
  `K6Delete_outdegree_choose_sum`, `TMDelete_K6Graph_ncard_bases`: Table 1 and Example 2.2.

## Source correspondence

- Section 1 (`a-new-class.tex`, lines 62–80, `labling.pdf`):
  - Figure 1 (`\label{labeling}`) labelings and `α(X)` example.
- Section 2 (`a-new-class.tex`, lines 185–217):
  - Table 1 and Example 2.2 (`\label{exam}`): `|D^+(K₄)| = 38`, `64` orientations, `918` bases for
    `TM(K₄)`, and `36000` bases for `TM(K₆, {v₅, v₆})`.
-/

public section

open Set Function
open scoped Graph Matroid

namespace Papers.arxiv_2402_17473

/-! ### 1. Finite Multigraph Helper -/

section EdgeEndsHelper

private def graphOfEdgeEnds {n m : ℕ} (ends : Fin m → Fin n × Fin n) :
    Graph (Fin n) (Fin m) where
  vertexSet := Set.univ
  IsLink e u v := s(u, v) = s((ends e).1, (ends e).2)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ h ↦ Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨(ends e).1, (ends e).2, rfl⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private lemma graphOfEdgeEnds_inc_iff {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (e : Fin m) (v : Fin n) :
    (graphOfEdgeEnds ends).Inc e v ↔ v = (ends e).1 ∨ v = (ends e).2 :=
  ⟨fun ⟨w, hw⟩ ↦ Sym2.mem_iff.mp (hw ▸ Sym2.mem_mk_left v w),
   fun h ↦ h.elim (fun he ↦ ⟨(ends e).2, he ▸ rfl⟩) (fun he ↦ ⟨(ends e).1, he ▸ Sym2.eq_swap⟩)⟩

private lemma graphOfEdgeEnds_isLoopAt_iff {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (e : Fin m) (v : Fin n) :
    (graphOfEdgeEnds ends).IsLoopAt e v ↔ (ends e).1 = v ∧ (ends e).2 = v := by
  rw [← Graph.isLink_self_iff]
  change s(v, v) = s((ends e).1, (ends e).2) ↔ _
  rw [Sym2.eq_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩),
    fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩⟩

private lemma graphOfEdgeEnds_degree {n m : ℕ} (ends : Fin m → Fin n × Fin n) (v : Fin n) :
    (graphOfEdgeEnds ends).degree v =
      (Finset.univ.filter fun e : Fin m ↦ (ends e).1 = v ∨ (ends e).2 = v).card +
        (Finset.univ.filter fun e : Fin m ↦ (ends e).1 = v ∧ (ends e).2 = v).card := by
  classical
  rw [(graphOfEdgeEnds ends).degree_eq_ncard_add_ncard_of_finite v]
  have hi : (graphOfEdgeEnds ends).incidenceSet v =
      ((Finset.univ.filter fun e : Fin m ↦ (ends e).1 = v ∨ (ends e).2 = v : Finset (Fin m)) :
        Set (Fin m)) := by
    ext e; simp [Graph.mem_incidenceSet, graphOfEdgeEnds_inc_iff]; tauto
  have hl : (graphOfEdgeEnds ends).loopSet v =
      ((Finset.univ.filter fun e : Fin m ↦ (ends e).1 = v ∧ (ends e).2 = v : Finset (Fin m)) :
        Set (Fin m)) := by
    ext e; simp [Graph.mem_loopSet, graphOfEdgeEnds_isLoopAt_iff]
  rw [hi, hl, Set.ncard_coe_finset, Set.ncard_coe_finset]

private lemma graphOfEdgeEnds_ncard_filter {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (p : Fin m → Prop) [DecidablePred p] :
    {e : E(graphOfEdgeEnds ends) | p e.1}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun e _ ↦ e.1) (fun _ h ↦ by simpa using h)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ⟨⟨e, trivial⟩, by simpa using he, rfl⟩)

end EdgeEndsHelper

/-! ### 2. Figure 1: Labeled Multigraphs and Non-Vacuity Witness -/

section Figure1

private def fig1EdgeEnds1 : Fin 12 → Fin 6 × Fin 6
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 3)
  | 4 => (1, 3) | 5 => (1, 2) | 6 => (3, 4) | 7 => (2, 4)
  | 8 => (2, 4) | 9 => (3, 5) | 10 => (4, 5) | 11 => (5, 5)

/-- The first multigraph in the labeling illustration, with six vertices, twelve edges, two loops,
and two pairs of parallel edges. -/
def fig1Graph1 : Graph (Fin 6) (Fin 12) := graphOfEdgeEnds fig1EdgeEnds1

private lemma fig1Graph1_def : fig1Graph1 = graphOfEdgeEnds fig1EdgeEnds1 := rfl

/-- Vertex set of `fig1Graph1`. -/
@[simp] theorem fig1Graph1_vertexSet : V(fig1Graph1) = Set.univ := (rfl)

/-- Edge set of `fig1Graph1`. -/
@[simp] theorem fig1Graph1_edgeSet : E(fig1Graph1) = Set.univ := (rfl)

/-- Every vertex of `fig1Graph1` has degree `4` (counting loops twice). -/
theorem fig1Graph1_degree (v : Fin 6) : fig1Graph1.degree v = 4 := by
  rw [fig1Graph1_def, graphOfEdgeEnds_degree]
  fin_cases v <;> decide

/-- The capacity vector `α = (1, 2, 2, 2, 2, 1)` on the six vertices of `fig1Graph1`. -/
def fig1Alpha : Fin 6 → ℕ := ![1, 2, 2, 2, 2, 1]

/-- Evaluation lemma for `fig1Alpha`. -/
@[simp]
theorem fig1Alpha_apply (v : Fin 6) : fig1Alpha v = (![1, 2, 2, 2, 2, 1] : Fin 6 → ℕ) v := (rfl)

private def fig1Phi1Val : Fin 12 → Option (Fin 6)
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 1 | 4 => some 3 | 5 => none
  | 6 => none | 7 => some 2 | 8 => some 4 | 9 => some 3 | 10 => some 4 | 11 => some 5

/-- The edge labeling `φ_α` on `fig1Graph1` (with `none` denoting `∞`). -/
def fig1Phi1 (e : E(fig1Graph1)) : Option (Fin 6) := fig1Phi1Val e.1

private lemma fig1Phi1_apply (e : E(fig1Graph1)) : fig1Phi1 e = fig1Phi1Val e.1 := rfl

private lemma fig1Graph1_inc_iff (e : Fin 12) (v : Fin 6) :
    fig1Graph1.Inc e v ↔ v = (fig1EdgeEnds1 e).1 ∨ v = (fig1EdgeEnds1 e).2 :=
  graphOfEdgeEnds_inc_iff fig1EdgeEnds1 e v

/-- `fig1Phi1` is a valid labeling of `fig1Graph1` with respect to `fig1Alpha`. -/
theorem fig1Phi1_isLabeling : IsLabeling fig1Graph1 fig1Alpha fig1Phi1 := by
  rw [isLabeling_iff_ncard]
  refine ⟨fun e v hv ↦ ?_, fun v _ ↦ ?_⟩
  · obtain ⟨e, he⟩ := e
    change fig1Graph1.Inc e v
    rw [fig1Graph1_inc_iff]
    rw [fig1Phi1_apply] at hv
    fin_cases e <;> simp only [fig1Phi1Val, Option.some.injEq, reduceCtorEq] at hv <;>
      subst hv <;> decide
  · change {e : E(graphOfEdgeEnds fig1EdgeEnds1) | fig1Phi1Val e.1 = some v}.ncard ≤ fig1Alpha v
    rw [graphOfEdgeEnds_ncard_filter fig1EdgeEnds1 (fun x ↦ fig1Phi1Val x = some v)]
    fin_cases v <;> decide

/-- The labeling `fig1Phi1` has height `10`. -/
theorem fig1Phi1_height : labelingHeight fig1Graph1 fig1Phi1 = 10 := by
  rw [labelingHeight_def]
  change {e : E(graphOfEdgeEnds fig1EdgeEnds1) | (fig1Phi1Val e.1).isSome = true}.ncard = 10
  rw [graphOfEdgeEnds_ncard_filter fig1EdgeEnds1 (fun x ↦ (fig1Phi1Val x).isSome = true)]
  decide

/-- The example subset `X` of `groundSet fig1Graph1` (with `0`-indexed vertices). -/
def fig1X : Set (Fin 6 × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (2, 1), (2, 3), (3, 4), (4, 4), (5, 1), (5, 2), (5, 3)}

private lemma fig1X_def :
    fig1X =
      {(0, 1), (0, 2), (0, 3), (0, 4), (2, 1), (2, 3), (3, 4), (4, 4), (5, 1), (5, 2), (5, 3)} :=
  rfl

/-- `fig1X` is a subset of `groundSet fig1Graph1`. -/
theorem fig1X_subset_groundSet : fig1X ⊆ groundSet fig1Graph1 := by
  intro p hp
  rw [fig1X_def] at hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [mem_groundSet, fig1Graph1_vertexSet, fig1Graph1_degree p.1]
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨trivial, by decide, by decide⟩

/-- The `α`-vector of `fig1X` equals `(4, 0, 2, 1, 1, 3)`. -/
theorem fig1X_alphaVec (v : Fin 6) :
    alphaVec fig1X v = (![4, 0, 2, 1, 1, 3] : Fin 6 → ℕ) v := by
  classical
  rw [alphaVec_def]
  let S : Finset ℕ := Finset.Icc 1 4
  have hsub : {i : ℕ | (v, i) ∈ fig1X} =
      ((S.filter fun i ↦ (v, i) ∈ fig1X : Finset ℕ) : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, S, Finset.mem_Icc]
    refine ⟨fun hi ↦ ?_, And.right⟩
    have hm := (mem_groundSet _ _).mp (fig1X_subset_groundSet hi)
    rw [fig1Graph1_degree v] at hm
    exact ⟨⟨hm.2.1, hm.2.2⟩, hi⟩
  rw [hsub, Set.ncard_coe_finset]
  simp only [fig1X_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases v <;> decide

/-- Intended-domain non-vacuity check on `fig1Graph1`: `TM fig1Graph1` is identically self-dual
and admits complementary `12`-element bases on a multigraph with loops and parallel edges. -/
theorem fig1Graph1_nonvacuous :
    ∃ B : Set (Fin 6 × ℕ),
      (TM fig1Graph1).IsBase B ∧
        (TM fig1Graph1).IsBase (groundSet fig1Graph1 \ B) ∧
        B.ncard = 12 ∧ (TM fig1Graph1)✶ = TM fig1Graph1 := by
  obtain ⟨B, hB⟩ := (TM fig1Graph1).exists_isBase
  refine ⟨B, hB, TM_compl_isBase_of_isBase hB, ?_, TM_dual_eq_self fig1Graph1⟩
  rw [hB.ncard_eq_rank, TM_rank, fig1Graph1_edgeSet, Set.ncard_univ, Nat.card_fin]

private def fig1EdgeEnds2 : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 0) | 1 => (1, 1) | 2 => (3, 3) | 3 => (4, 4) | 4 => (0, 1)
  | 5 => (0, 2) | 6 => (1, 2) | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

/-- The second multigraph in the labeling illustration, with five vertices, ten edges, and four
loops. -/
def fig1Graph2 : Graph (Fin 5) (Fin 10) := graphOfEdgeEnds fig1EdgeEnds2

private lemma fig1Graph2_def : fig1Graph2 = graphOfEdgeEnds fig1EdgeEnds2 := rfl

/-- Vertex set of `fig1Graph2`. -/
@[simp] theorem fig1Graph2_vertexSet : V(fig1Graph2) = Set.univ := (rfl)

/-- Edge set of `fig1Graph2`. -/
@[simp] theorem fig1Graph2_edgeSet : E(fig1Graph2) = Set.univ := (rfl)

/-- Every vertex of `fig1Graph2` has degree `4` (counting loops twice). -/
theorem fig1Graph2_degree (v : Fin 5) : fig1Graph2.degree v = 4 := by
  rw [fig1Graph2_def, graphOfEdgeEnds_degree]
  fin_cases v <;> decide

/-- The constant capacity vector `β = (4, 4, 4, 4, 4)` on the five vertices of `fig1Graph2`. -/
def fig1Beta : Fin 5 → ℕ := fun _ ↦ 4

/-- Evaluation lemma for `fig1Beta`. -/
@[simp] theorem fig1Beta_apply (v : Fin 5) : fig1Beta v = 4 := (rfl)

private def fig1Phi2Val : Fin 10 → Option (Fin 5)
  | 0 => none | 1 => none | 2 => none | 3 => none | 4 => some 0
  | 5 => some 0 | 6 => some 1 | 7 => some 3 | 8 => some 4 | 9 => some 3

/-- The edge labeling `φ_β` on `fig1Graph2` (with `none` denoting `∞`). -/
def fig1Phi2 (e : E(fig1Graph2)) : Option (Fin 5) := fig1Phi2Val e.1

private lemma fig1Phi2_apply (e : E(fig1Graph2)) : fig1Phi2 e = fig1Phi2Val e.1 := rfl

private lemma fig1Graph2_inc_iff (e : Fin 10) (v : Fin 5) :
    fig1Graph2.Inc e v ↔ v = (fig1EdgeEnds2 e).1 ∨ v = (fig1EdgeEnds2 e).2 :=
  graphOfEdgeEnds_inc_iff fig1EdgeEnds2 e v

/-- `fig1Phi2` is a valid labeling of `fig1Graph2` with respect to `fig1Beta`. -/
theorem fig1Phi2_isLabeling : IsLabeling fig1Graph2 fig1Beta fig1Phi2 := by
  rw [isLabeling_iff_ncard]
  refine ⟨fun e v hv ↦ ?_, fun v _ ↦ ?_⟩
  · obtain ⟨e, he⟩ := e
    change fig1Graph2.Inc e v
    rw [fig1Graph2_inc_iff]
    rw [fig1Phi2_apply] at hv
    fin_cases e <;> simp only [fig1Phi2Val, Option.some.injEq, reduceCtorEq] at hv <;>
      subst hv <;> decide
  · change {e : E(graphOfEdgeEnds fig1EdgeEnds2) | fig1Phi2Val e.1 = some v}.ncard ≤ fig1Beta v
    rw [graphOfEdgeEnds_ncard_filter fig1EdgeEnds2 (fun x ↦ fig1Phi2Val x = some v),
      fig1Beta_apply]
    fin_cases v <;> decide

/-- The labeling `fig1Phi2` has height `6`. -/
theorem fig1Phi2_height : labelingHeight fig1Graph2 fig1Phi2 = 6 := by
  rw [labelingHeight_def]
  change {e : E(graphOfEdgeEnds fig1EdgeEnds2) | (fig1Phi2Val e.1).isSome = true}.ncard = 6
  rw [graphOfEdgeEnds_ncard_filter fig1EdgeEnds2 (fun x ↦ (fig1Phi2Val x).isSome = true)]
  decide

end Figure1

/-! ### 3. Complete Graphs `K₄`, `K₆`, Table 1, and Binomial Sums -/

section Example22

/-- The complete graph `K₄` viewed as a multigraph `Graph (Fin 4) (Sym2 (Fin 4))`. -/
def K4Graph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))

/-- Definitional unfolding of `K4Graph`. -/
theorem K4Graph_def : K4Graph = Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4)) :=
  (rfl)

/-- Vertex set of `K4Graph`. -/
@[simp]
theorem K4Graph_vertexSet : V(K4Graph) = Set.univ :=
  (rfl)

private lemma K4Graph_isLink_iff (e : Sym2 (Fin 4)) (a b : Fin 4) :
    K4Graph.IsLink e a b ↔ e = s(a, b) ∧ a ≠ b := by
  rw [K4Graph_def, Graph.ofSimpleGraph_isLink]
  exact and_congr_right fun he ↦ by subst he; simp [SimpleGraph.completeGraph_eq_top]

private lemma K4Graph_edgeSet_iff (e : Sym2 (Fin 4)) :
    e ∈ E(K4Graph) ↔ e ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet := by
  rw [K4Graph_def, Graph.edgeSet_ofSimpleGraph]

/-- The complete graph `K₆` viewed as a multigraph `Graph (Fin 6) (Sym2 (Fin 6))`. -/
def K6Graph : Graph (Fin 6) (Sym2 (Fin 6)) :=
  Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 6))

/-- Definitional unfolding of `K6Graph`. -/
theorem K6Graph_def : K6Graph = Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 6)) :=
  (rfl)

/-- Vertex set of `K6Graph`. -/
@[simp]
theorem K6Graph_vertexSet : V(K6Graph) = Set.univ :=
  (rfl)

private lemma K6Graph_isLink_iff (e : Sym2 (Fin 6)) (x y : Fin 6) :
    K6Graph.IsLink e x y ↔ e = s(x, y) ∧ x ≠ y := by
  rw [K6Graph_def, Graph.ofSimpleGraph_isLink]
  exact and_congr_right fun he ↦ by subst he; simp [SimpleGraph.completeGraph_eq_top]

/-- The deleted vertex subset `W = {4, 5}` in `K₆` (corresponding to `{v₅, v₆}`). -/
def K6DeletedVerts : Set (Fin 6) :=
  {4, 5}

/-- Definitional unfolding of `K6DeletedVerts`. -/
theorem K6DeletedVerts_def : K6DeletedVerts = ({4, 5} : Set (Fin 6)) :=
  (rfl)

private lemma not_mem_K6DeletedVerts_iff (z : Fin 6) : z ∉ K6DeletedVerts ↔ z.1 < 4 := by
  rw [K6DeletedVerts_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases z <;> decide

private lemma mem_K6Delete_vertexSet (z : Fin 6) :
    z ∈ V(K6Graph.deleteVerts K6DeletedVerts) ↔ z.1 < 4 := by
  rw [Graph.vertexSet_deleteVerts, K6Graph_vertexSet, Set.mem_sdiff, not_mem_K6DeletedVerts_iff]
  exact and_iff_right (Set.mem_univ z)

/-- Canonical enumeration `Fin 4 ≃ V(K4Graph)`. -/
def K4Enum : Fin 4 ≃ V(K4Graph) where
  toFun v := ⟨v, Set.mem_univ _⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `K4Enum`. -/
@[simp]
theorem K4Enum_apply (i : Fin 4) : (K4Enum i).1 = i :=
  (rfl)

/-- Canonical enumeration `Fin 4 ≃ V(K6Graph.deleteVerts K6DeletedVerts)`. -/
def K6DelEnum : Fin 4 ≃ V(K6Graph.deleteVerts K6DeletedVerts) where
  toFun i := ⟨i.castLE (by decide), (mem_K6Delete_vertexSet _).mpr i.isLt⟩
  invFun v := ⟨v.1.1, (mem_K6Delete_vertexSet v.1).mp v.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

/-- Evaluation of `K6DelEnum`. -/
@[simp]
theorem K6DelEnum_apply (i : Fin 4) : (K6DelEnum i).1 = i.castLE (by decide) :=
  (rfl)

private lemma completeGraph_fin_degree {n : ℕ} (v : Fin n) :
    (SimpleGraph.completeGraph (Fin n)).degree v = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have htop : (SimpleGraph.completeGraph (Fin n)).neighborFinset v = {v}ᶜ := by
    ext w; simp [SimpleGraph.completeGraph_eq_top]
  rw [htop, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- Every vertex of `K₄` has degree `3`. -/
theorem K4Graph_degree (v : Fin 4) : K4Graph.degree v = 3 := by
  rw [K4Graph_def, Graph.degree_ofSimpleGraph, completeGraph_fin_degree]

/-- Every vertex of `K₆` has degree `5`. -/
theorem K6Graph_degree (v : Fin 6) : K6Graph.degree v = 5 := by
  rw [K6Graph_def, Graph.degree_ofSimpleGraph, completeGraph_fin_degree]

private def k4Edges : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

private def pairToFin6 (a b : Fin 4) : Fin 6 :=
  match a, b with
  | 0, 1 => 0 | 1, 0 => 0 | 0, 2 => 1 | 2, 0 => 1 | 0, 3 => 2 | 3, 0 => 2
  | 1, 2 => 3 | 2, 1 => 3 | 1, 3 => 4 | 3, 1 => 4 | 2, 3 => 5 | 3, 2 => 5 | _, _ => 0

private lemma pairToFin6_symm (a b : Fin 4) : pairToFin6 a b = pairToFin6 b a := by
  fin_cases a <;> fin_cases b <;> rfl

private def K4EdgeEquiv : Fin 6 ≃ E(K4Graph) where
  toFun k := ⟨s((k4Edges k).1, (k4Edges k).2), by
    rw [K4Graph_edgeSet_iff, SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top,
      SimpleGraph.top_adj]
    fin_cases k <;> decide⟩
  invFun e := Sym2.lift ⟨pairToFin6, pairToFin6_symm⟩ e.1
  left_inv k := by fin_cases k <;> rfl
  right_inv e := by
    obtain ⟨⟨⟨a, b⟩⟩, he⟩ := e
    rw [K4Graph_edgeSet_iff, SimpleGraph.mem_edgeSet, SimpleGraph.completeGraph_eq_top,
      SimpleGraph.top_adj] at he
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> first | exact (he rfl).elim | rfl | exact Sym2.eq_swap

private lemma K4Graph_isLink_k4Edges (k : Fin 6) :
    K4Graph.IsLink (K4EdgeEquiv k).1 (k4Edges k).1 (k4Edges k).2 := by
  rw [K4Graph_isLink_iff]
  exact ⟨rfl, by fin_cases k <;> decide⟩

private lemma k4Edges_fst_ne_snd (k : Fin 6) : (k4Edges k).1 ≠ (k4Edges k).2 := by
  fin_cases k <;> decide

private def K4OrientationInv (f : Fin 6 → Bool) : K4Graph.Orientation where
  tail e :=
    let k := K4EdgeEquiv.symm e
    ⟨if f k then (k4Edges k).1 else (k4Edges k).2, Set.mem_univ _⟩
  head e :=
    let k := K4EdgeEquiv.symm e
    ⟨if f k then (k4Edges k).2 else (k4Edges k).1, Set.mem_univ _⟩
  isLink e := by
    dsimp only
    have he : (K4EdgeEquiv (K4EdgeEquiv.symm e)).1 = e.1 :=
      congrArg Subtype.val (K4EdgeEquiv.apply_symm_apply e)
    have hlk := he ▸ K4Graph_isLink_k4Edges (K4EdgeEquiv.symm e)
    by_cases hfk : f (K4EdgeEquiv.symm e) = true
    · simpa [hfk] using hlk
    · simpa [hfk] using hlk.symm

private lemma K4OrientationInv_tail (f : Fin 6 → Bool) (e : E(K4Graph)) :
    ((K4OrientationInv f).tail e).1 =
      if f (K4EdgeEquiv.symm e) then (k4Edges (K4EdgeEquiv.symm e)).1
      else (k4Edges (K4EdgeEquiv.symm e)).2 :=
  rfl

private def K4OrientationEquiv : K4Graph.Orientation ≃ (Fin 6 → Bool) where
  toFun o k := decide ((o.tail (K4EdgeEquiv k)).1 = (k4Edges k).1)
  invFun := K4OrientationInv
  left_inv o := by
    apply Graph.Orientation.ext
    intro e
    obtain ⟨k, rfl⟩ := K4EdgeEquiv.surjective e
    apply Subtype.ext
    rw [K4OrientationInv_tail, Equiv.symm_apply_apply]
    rcases (o.tail_inc (K4EdgeEquiv k)).eq_or_eq_of_isLink (K4Graph_isLink_k4Edges k) with h | h
    · simp [h]
    · simp [h, (k4Edges_fst_ne_snd k).symm]
  right_inv f := by
    ext k
    change decide (((K4OrientationInv f).tail (K4EdgeEquiv k)).1 = (k4Edges k).1) = f k
    rw [K4OrientationInv_tail, Equiv.symm_apply_apply]
    cases h : f k
    · simp [k4Edges_fst_ne_snd k |>.symm]
    · simp

/-- `K₄` has exactly `64` orientations. -/
theorem K4Graph_card_orientation : Nat.card K4Graph.Orientation = 64 := by
  rw [Nat.card_congr K4OrientationEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  decide

private abbrev Bool6 := Bool × Bool × Bool × Bool × Bool × Bool

private def boolFunEquivBool6 : (Fin 6 → Bool) ≃ Bool6 where
  toFun f := (f 0, f 1, f 2, f 3, f 4, f 5)
  invFun b := ![b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private abbrev Nat4 := ℕ × ℕ × ℕ × ℕ
private def fun4ToNat4 (a : Fin 4 → ℕ) : Nat4 := (a 0, a 1, a 2, a 3)
private def nat4ToFun4 (q : Nat4) : Fin 4 → ℕ := ![q.1, q.2.1, q.2.2.1, q.2.2.2]

private lemma fun4ToNat4_injective : Injective fun4ToNat4 := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun p : Nat4 ↦ p.2.1) h
  · exact congrArg (fun p : Nat4 ↦ p.2.2.1) h
  · exact congrArg (fun p : Nat4 ↦ p.2.2.2) h

private lemma nat4ToFun4_fun4ToNat4 (a : Fin 4 → ℕ) : nat4ToFun4 (fun4ToNat4 a) = a := by
  ext i; fin_cases i <;> rfl

private def bool6OutdegQuad (b : Bool6) : Nat4 :=
  let (b0, b1, b2, b3, b4, b5) := b
  ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0),
   (if !b0 then 1 else 0) + (if b3 then 1 else 0) + (if b4 then 1 else 0),
   (if !b1 then 1 else 0) + (if !b3 then 1 else 0) + (if b5 then 1 else 0),
   (if !b2 then 1 else 0) + (if !b4 then 1 else 0) + (if !b5 then 1 else 0))

private lemma ite_k4_edge (b : Bool) {x y : Fin 4} (hxy : x ≠ y) (z : Fin 4) :
    (if (if b then x else y) = z then 1 else 0) =
      (if x == z then (if b then 1 else 0) else 0) +
        (if y == z then (if !b then 1 else 0) else 0) := by
  by_cases hx : x = z <;> by_cases hy : y = z
  · exact (hxy (hx.trans hy.symm)).elim
  all_goals cases b <;> simp [hx, hy]

private lemma orientationOutdeg_K4_eq (f : Fin 6 → Bool) :
    fun4ToNat4 (fun i ↦ orientationOutdeg (K4OrientationEquiv.symm f) (K4Enum i)) =
      bool6OutdegQuad (boolFunEquivBool6 f) := by
  have hcoord : ∀ i : Fin 4,
      orientationOutdeg (K4OrientationEquiv.symm f) (K4Enum i) =
        ∑ k : Fin 6, if (if f k then (k4Edges k).1 else (k4Edges k).2) = i then 1 else 0 := by
    intro i
    rw [orientationOutdeg_def]
    have hcard : {e : E(K4Graph) | (K4OrientationEquiv.symm f).tail e = K4Enum i}.ncard =
        (Finset.univ.filter fun k : Fin 6 ↦
          (if f k then (k4Edges k).1 else (k4Edges k).2) = i).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun e _ ↦ K4EdgeEquiv.symm e)
        (fun e he ↦ by
          simp only [Set.mem_ofPred_eq, Subtype.ext_iff, K4Enum_apply] at he
          change ((K4OrientationInv f).tail e).1 = i at he
          rw [K4OrientationInv_tail] at he
          simpa using he)
        (fun _ _ _ _ h ↦ K4EdgeEquiv.symm.injective h)
        (fun k hk ↦ ⟨K4EdgeEquiv k, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          change (K4OrientationInv f).tail (K4EdgeEquiv k) = K4Enum i
          apply Subtype.ext
          rw [K4OrientationInv_tail, Equiv.symm_apply_apply, K4Enum_apply]
          exact hk,
          Equiv.symm_apply_apply K4EdgeEquiv k⟩)
    rw [hcard, Finset.card_filter]
  have hf0 := hcoord 0
  have hf1 := hcoord 1
  have hf2 := hcoord 2
  have hf3 := hcoord 3
  have h0 : ∀ (k : Fin 6) (z : Fin 4),
      (if (if f k then (k4Edges k).1 else (k4Edges k).2) = z then 1 else 0) =
        (if (k4Edges k).1 == z then (if f k then 1 else 0) else 0) +
          (if (k4Edges k).2 == z then (if !f k then 1 else 0) else 0) :=
    fun k z ↦ ite_k4_edge (f k) (k4Edges_fst_ne_snd k) z
  simp only [Fin.sum_univ_six] at hf0 hf1 hf2 hf3
  simp only [h0] at hf0 hf1 hf2 hf3
  simp only [k4Edges, Fin.isValue] at hf0 hf1 hf2 hf3
  have hb0 : ((0 : Fin 4) == 0) = true := rfl
  have hb1 : ((0 : Fin 4) == 1) = false := rfl
  have hb2 : ((0 : Fin 4) == 2) = false := rfl
  have hb3 : ((0 : Fin 4) == 3) = false := rfl
  have hb4 : ((1 : Fin 4) == 0) = false := rfl
  have hb5 : ((1 : Fin 4) == 1) = true := rfl
  have hb6 : ((1 : Fin 4) == 2) = false := rfl
  have hb7 : ((1 : Fin 4) == 3) = false := rfl
  have hb8 : ((2 : Fin 4) == 0) = false := rfl
  have hb9 : ((2 : Fin 4) == 1) = false := rfl
  have hb10 : ((2 : Fin 4) == 2) = true := rfl
  have hb11 : ((2 : Fin 4) == 3) = false := rfl
  have hb12 : ((3 : Fin 4) == 0) = false := rfl
  have hb13 : ((3 : Fin 4) == 1) = false := rfl
  have hb14 : ((3 : Fin 4) == 2) = false := rfl
  have hb15 : ((3 : Fin 4) == 3) = true := rfl
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14,
    hb15, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hf0 hf1 hf2 hf3
  dsimp only [fun4ToNat4]
  change (orientationOutdeg _ _, _, _, _) = bool6OutdegQuad (f 0, f 1, f 2, f 3, f 4, f 5)
  rw [hf0, hf1, hf2, hf3]
  rfl

private def table1Nat4Rows : List (Nat4 × ℕ × ℕ × ℕ) :=
  [ ((0, 1, 2, 3), 1, 9, 500),   ((0, 1, 3, 2), 1, 9, 500),   ((0, 2, 1, 3), 1, 9, 500)
  , ((0, 2, 2, 2), 2, 27, 1000), ((0, 2, 3, 1), 1, 9, 500),   ((0, 3, 1, 2), 1, 9, 500)
  , ((0, 3, 2, 1), 1, 9, 500),   ((1, 0, 2, 3), 1, 9, 500),   ((1, 0, 3, 2), 1, 9, 500)
  , ((1, 1, 1, 3), 2, 27, 1250), ((1, 1, 2, 2), 4, 81, 2500), ((1, 1, 3, 1), 2, 27, 1250)
  , ((1, 2, 0, 3), 1, 9, 500),   ((1, 2, 1, 2), 4, 81, 2500), ((1, 2, 2, 1), 4, 81, 2500)
  , ((1, 2, 3, 0), 1, 9, 500),   ((1, 3, 0, 2), 1, 9, 500),   ((1, 3, 1, 1), 2, 27, 1250)
  , ((1, 3, 2, 0), 1, 9, 500),   ((2, 0, 1, 3), 1, 9, 500),   ((2, 0, 2, 2), 2, 27, 1000)
  , ((2, 0, 3, 1), 1, 9, 500),   ((2, 1, 0, 3), 1, 9, 500),   ((2, 1, 1, 2), 4, 81, 2500)
  , ((2, 1, 2, 1), 4, 81, 2500), ((2, 1, 3, 0), 1, 9, 500),   ((2, 2, 0, 2), 2, 27, 1000)
  , ((2, 2, 1, 1), 4, 81, 2500), ((2, 2, 2, 0), 2, 27, 1000), ((2, 3, 0, 1), 1, 9, 500)
  , ((2, 3, 1, 0), 1, 9, 500),   ((3, 0, 1, 2), 1, 9, 500),   ((3, 0, 2, 1), 1, 9, 500)
  , ((3, 1, 0, 2), 1, 9, 500),   ((3, 1, 1, 1), 2, 27, 1250), ((3, 1, 2, 0), 1, 9, 500)
  , ((3, 2, 0, 1), 1, 9, 500),   ((3, 2, 1, 0), 1, 9, 500)
  ]

/-- The `38` rows `(a, |a|, ā, ã)` of Table 1 (`D^+(K₄)` and the associated multiplicity and
binomial-product values for `K₄` and `K₆`). -/
def table1Rows : List ((Fin 4 → ℕ) × ℕ × ℕ × ℕ) :=
  table1Nat4Rows.map fun r ↦ (nat4ToFun4 r.1, r.2)

private lemma table1Rows_eq_map :
    table1Rows = table1Nat4Rows.map (fun r ↦ (nat4ToFun4 r.1, r.2)) :=
  rfl

/-- The finite set of all `38` outdegree tuples listed in Table 1. -/
noncomputable def table1TupleSet : Finset (Fin 4 → ℕ) :=
  by classical exact (table1Rows.map Prod.fst).toFinset

private lemma mem_table1TupleSet (a : Fin 4 → ℕ) :
    a ∈ table1TupleSet ↔ a ∈ table1Rows.map Prod.fst := by
  classical
  simp [table1TupleSet]

private def allBool2 : List Bool := [false, true]

private def allBool6 : List Bool6 :=
  allBool2.flatMap fun b0 ↦ allBool2.flatMap fun b1 ↦ allBool2.flatMap fun b2 ↦
  allBool2.flatMap fun b3 ↦ allBool2.flatMap fun b4 ↦
  allBool2.map fun b5 ↦ (b0, b1, b2, b3, b4, b5)

private lemma mem_allBool6 (b : Bool6) : b ∈ allBool6 := by
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  have h2 : ∀ x : Bool, x ∈ allBool2 := by decide
  simp only [allBool6, List.mem_flatMap, List.mem_map]
  exact ⟨b0, h2 b0, b1, h2 b1, b2, h2 b2, b3, h2 b3, b4, h2 b4, b5, h2 b5, rfl⟩

private lemma table1Nat4Rows_nodup : (table1Nat4Rows.map Prod.fst).Nodup := by decide

private lemma allBool6_mem_table1 :
    ∀ b ∈ allBool6, bool6OutdegQuad b ∈ table1Nat4Rows.map Prod.fst := by decide

private lemma table1_mem_allBool6 :
    ∀ r ∈ table1Nat4Rows, r.1 ∈ allBool6.map bool6OutdegQuad := by decide

private lemma table1Nat4Rows_fiber_card :
    ∀ r ∈ table1Nat4Rows,
      (Finset.univ.filter fun b : Bool6 ↦ bool6OutdegQuad b = r.1).card = r.2.1 := by decide

private lemma table1Nat4Rows_sum_card : (table1Nat4Rows.map (fun r ↦ r.2.1)).sum = 64 := by
  decide

private lemma table1Nat4Rows_aBar :
    ∀ r ∈ table1Nat4Rows,
      Nat.choose 3 r.1.1 * Nat.choose 3 r.1.2.1 * Nat.choose 3 r.1.2.2.1 *
        Nat.choose 3 r.1.2.2.2 = r.2.2.1 := by decide

private lemma table1Nat4Rows_aTilde :
    ∀ r ∈ table1Nat4Rows,
      Nat.choose 5 r.1.1 * Nat.choose 5 r.1.2.1 * Nat.choose 5 r.1.2.2.1 *
        Nat.choose 5 r.1.2.2.2 = r.2.2.2 := by decide

private lemma table1Nat4Rows_sum_aBar : (table1Nat4Rows.map (fun r ↦ r.2.2.1)).sum = 918 := by
  decide

private lemma table1Nat4Rows_sum_aTilde :
    (table1Nat4Rows.map (fun r ↦ r.2.2.2)).sum = 36000 := by decide

/-- The set of realized outdegree tuples `outdegreeTuples K4Graph K4Enum` equals
`table1TupleSet`. -/
theorem K4Graph_outdegreeTuples_eq :
    outdegreeTuples K4Graph K4Enum = table1TupleSet := by
  ext a
  rw [mem_outdegreeTuples, mem_table1TupleSet]
  have h1 : (∃ o : K4Graph.Orientation, ∀ i, a i = orientationOutdeg o (K4Enum i)) ↔
      ∃ b : Bool6, bool6OutdegQuad b = fun4ToNat4 a := by
    refine ⟨?_, fun ⟨b, hb⟩ ↦ ⟨K4OrientationEquiv.symm (boolFunEquivBool6.symm b), fun i ↦ ?_⟩⟩
    · rintro ⟨o, ho⟩
      refine ⟨boolFunEquivBool6 (K4OrientationEquiv o), ?_⟩
      rw [← orientationOutdeg_K4_eq (K4OrientationEquiv o)]
      have ho' : (fun i ↦ orientationOutdeg (K4OrientationEquiv.symm (K4OrientationEquiv o))
          (K4Enum i)) = a := funext fun i ↦ by simpa using (ho i).symm
      rw [ho']
    · have hq := orientationOutdeg_K4_eq (boolFunEquivBool6.symm b)
      rw [Equiv.apply_symm_apply] at hq
      exact (congrFun (fun4ToNat4_injective (hq.trans hb)) i).symm
  have h2 : (∃ b : Bool6, bool6OutdegQuad b = fun4ToNat4 a) ↔
      fun4ToNat4 a ∈ table1Nat4Rows.map Prod.fst := by
    refine ⟨fun ⟨b, hb⟩ ↦ hb ▸ allBool6_mem_table1 b (mem_allBool6 b), fun ha ↦ ?_⟩
    obtain ⟨r, hr, hrq⟩ := List.mem_map.mp ha
    obtain ⟨b, _, hb⟩ := List.mem_map.mp (table1_mem_allBool6 r hr)
    exact ⟨b, hb.trans hrq⟩
  have h3 : fun4ToNat4 a ∈ table1Nat4Rows.map Prod.fst ↔ a ∈ table1Rows.map Prod.fst := by
    simp only [table1Rows_eq_map, List.map_map, List.mem_map, Function.comp_def]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, by rw [h, nat4ToFun4_fun4ToNat4]⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨r, hr, by rw [← h]; simp [fun4ToNat4, nat4ToFun4]⟩⟩
  exact h1.trans (h2.trans h3)

private lemma table1Rows_nodup_tuples : (table1Rows.map Prod.fst).Nodup := by
  rw [table1Rows_eq_map, List.map_map]
  change ((table1Nat4Rows.map Prod.fst).map nat4ToFun4).Nodup
  exact table1Nat4Rows_nodup.map fun q₁ q₂ h ↦ by
    simpa [fun4ToNat4, nat4ToFun4] using congrArg fun4ToNat4 h

/-- `K₄` has exactly `38` outdegree equivalence classes (`|D^+(K₄)| = 38`). -/
theorem K4Graph_outdegreeTuples_card : (outdegreeTuples K4Graph K4Enum).card = 38 := by
  classical
  rw [K4Graph_outdegreeTuples_eq, table1TupleSet,
    List.toFinset_card_of_nodup table1Rows_nodup_tuples]
  rfl

/-- For every row `(a, |a|, ā, ã)` in Table 1, the number of orientations of `K₄` with outdegree
sequence `a` equals `|a|`. -/
theorem table1Rows_fiber_ncard :
    ∀ r ∈ table1Rows,
      {o : K4Graph.Orientation | (fun i ↦ orientationOutdeg o (K4Enum i)) = r.1}.ncard =
        r.2.1 := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (table1Rows_eq_map ▸ hr)
  let eqv : K4Graph.Orientation ≃ Bool6 := K4OrientationEquiv.trans boolFunEquivBool6
  have hnc : {o : K4Graph.Orientation | (fun i ↦ orientationOutdeg o (K4Enum i)) =
      nat4ToFun4 q.1}.ncard =
      (Finset.univ.filter fun b : Bool6 ↦ bool6OutdegQuad b = q.1).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun o _ ↦ eqv o) (fun o ho ↦ ?_) (fun _ _ _ _ h ↦ eqv.injective h)
      (fun b hb ↦ ⟨eqv.symm b, ?_, eqv.apply_symm_apply b⟩)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, eqv,
        Equiv.trans_apply]
      have hq' := orientationOutdeg_K4_eq (K4OrientationEquiv o)
      rw [Equiv.symm_apply_apply, show (fun i ↦ orientationOutdeg o (K4Enum i)) =
        nat4ToFun4 q.1 from ho] at hq'
      simpa [fun4ToNat4, nat4ToFun4] using hq'.symm
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hq' := orientationOutdeg_K4_eq (boolFunEquivBool6.symm b)
      rw [Equiv.apply_symm_apply] at hq'
      apply fun4ToNat4_injective
      simpa [eqv, fun4ToNat4, nat4ToFun4] using hq'.trans hb
  rw [hnc]
  exact table1Nat4Rows_fiber_card q hq

/-- The multiplicities `|a|` in Table 1 sum to `64`. -/
theorem table1Rows_sum_card : (table1Rows.map (fun r ↦ r.2.1)).sum = 64 := by
  rw [table1Rows_eq_map, List.map_map]
  exact table1Nat4Rows_sum_card

/-- Every row's `ā` entry in Table 1 equals the `K₄` degree binomial product. -/
theorem table1Rows_aBar :
    ∀ r ∈ table1Rows,
      (∏ i : Fin 4, Nat.choose (K4Graph.degree (K4Enum i).1) (r.1 i)) = r.2.2.1 := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (table1Rows_eq_map ▸ hr)
  simp only [K4Enum_apply, K4Graph_degree, Fin.prod_univ_four, nat4ToFun4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exact table1Nat4Rows_aBar q hq

/-- Every row's `ã` entry in Table 1 equals the `K₆` degree binomial product. -/
theorem table1Rows_aTilde :
    ∀ r ∈ table1Rows,
      (∏ i : Fin 4, Nat.choose (K6Graph.degree (K6DelEnum i).1) (r.1 i)) = r.2.2.2 := by
  intro r hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (table1Rows_eq_map ▸ hr)
  simp only [K6DelEnum_apply, K6Graph_degree, Fin.prod_univ_four, nat4ToFun4, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exact table1Nat4Rows_aTilde q hq

private lemma sum_table1TupleSet (F : (Fin 4 → ℕ) → ℕ) :
    ∑ a ∈ table1TupleSet, F a = (table1Rows.map (fun r ↦ F r.1)).sum := by
  classical
  rw [table1TupleSet, List.sum_toFinset _ table1Rows_nodup_tuples, List.map_map]
  rfl

/-- The binomial sum over `outdegreeTuples K4Graph K4Enum` equals `918`. -/
theorem K4Graph_outdegree_choose_sum :
    ∑ a ∈ outdegreeTuples K4Graph K4Enum,
        ∏ i : Fin 4, Nat.choose (K4Graph.degree (K4Enum i).1) (a i) = 918 := by
  rw [K4Graph_outdegreeTuples_eq, sum_table1TupleSet,
    List.map_congr_left (fun r hr ↦ table1Rows_aBar r hr), table1Rows_eq_map, List.map_map]
  exact table1Nat4Rows_sum_aBar

private def fin6ToFin4 (z : Fin 6) : Fin 4 :=
  if h : z.1 < 4 then ⟨z.1, h⟩ else 0

private lemma fin6ToFin4_castLE (i : Fin 4) : fin6ToFin4 (i.castLE (by decide)) = i := by
  simp [fin6ToFin4, i.isLt]

private lemma castLE_fin6ToFin4 {z : Fin 6} (hz : z.1 < 4) :
    (fin6ToFin4 z).castLE (by decide) = z := by
  ext; simp [fin6ToFin4, hz]

private lemma fin6ToFin4_inj {x y : Fin 6} (hx : x.1 < 4) (hy : y.1 < 4)
    (h : fin6ToFin4 x = fin6ToFin4 y) : x = y := by
  have h' := congrArg (Fin.castLE (m := 6) (by decide)) h
  rwa [castLE_fin6ToFin4 hx, castLE_fin6ToFin4 hy] at h'

private lemma K6Delete_isLink_iff (e : Sym2 (Fin 6)) (x y : Fin 6) :
    (K6Graph.deleteVerts K6DeletedVerts).IsLink e x y ↔
      e = s(x, y) ∧ x ≠ y ∧ x.1 < 4 ∧ y.1 < 4 := by
  rw [Graph.deleteVerts_isLink, K6Graph_isLink_iff, not_mem_K6DeletedVerts_iff,
    not_mem_K6DeletedVerts_iff, and_assoc]

/-- Deleting `{4, 5}` from `K₆` yields a multigraph isomorphic to `K₄`. -/
def K6Delete_iso_K4 : (K6Graph.deleteVerts K6DeletedVerts).Iso K4Graph where
  vertexEquiv := K6DelEnum.symm.trans K4Enum
  edgeEquiv :=
    { toFun := fun e ↦ ⟨Sym2.map fin6ToFin4 e.1, by
        obtain ⟨x, y, hxy⟩ := (K6Graph.deleteVerts K6DeletedVerts).exists_isLink_of_mem_edgeSet e.2
        obtain ⟨he, hne, hx, hy⟩ := (K6Delete_isLink_iff e.1 x y).mp hxy
        exact Graph.IsLink.edge_mem (x := fin6ToFin4 x) (y := fin6ToFin4 y) (by
          rw [K4Graph_isLink_iff, he, Sym2.map_mk]
          exact ⟨rfl, fun h ↦ hne (fin6ToFin4_inj hx hy h)⟩)⟩
      invFun := fun e ↦ ⟨Sym2.map (Fin.castLE (by decide)) e.1, by
        obtain ⟨a, b, hab⟩ := K4Graph.exists_isLink_of_mem_edgeSet e.2
        obtain ⟨he, hne⟩ := (K4Graph_isLink_iff e.1 a b).mp hab
        exact Graph.IsLink.edge_mem (x := a.castLE (by decide)) (y := b.castLE (by decide)) (by
          rw [K6Delete_isLink_iff, he, Sym2.map_mk]
          exact ⟨rfl, fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)), a.isLt, b.isLt⟩)⟩
      left_inv := fun e ↦ by
        obtain ⟨x, y, hxy⟩ := (K6Graph.deleteVerts K6DeletedVerts).exists_isLink_of_mem_edgeSet e.2
        obtain ⟨he, _, hx, hy⟩ := (K6Delete_isLink_iff e.1 x y).mp hxy
        apply Subtype.ext; dsimp only
        rw [he, Sym2.map_mk, Sym2.map_mk, castLE_fin6ToFin4 hx, castLE_fin6ToFin4 hy]
      right_inv := fun e ↦ by
        obtain ⟨a, b, hab⟩ := K4Graph.exists_isLink_of_mem_edgeSet e.2
        obtain ⟨he, _⟩ := (K4Graph_isLink_iff e.1 a b).mp hab
        apply Subtype.ext; dsimp only
        rw [he, Sym2.map_mk, Sym2.map_mk, fin6ToFin4_castLE, fin6ToFin4_castLE] }
  map_isLink_iff e x y := by
    have hx : x.1.1 < 4 := (mem_K6Delete_vertexSet x.1).mp x.2
    have hy : y.1.1 < 4 := (mem_K6Delete_vertexSet y.1).mp y.2
    have hfx : (K4Enum (K6DelEnum.symm x)).1 = fin6ToFin4 x.1 := by
      have hsub : (K6DelEnum.symm x).castLE (by decide) = x.1 :=
        congrArg Subtype.val (K6DelEnum.apply_symm_apply x)
      rw [K4Enum_apply, ← hsub, fin6ToFin4_castLE]
    have hfy : (K4Enum (K6DelEnum.symm y)).1 = fin6ToFin4 y.1 := by
      have hsub : (K6DelEnum.symm y).castLE (by decide) = y.1 :=
        congrArg Subtype.val (K6DelEnum.apply_symm_apply y)
      rw [K4Enum_apply, ← hsub, fin6ToFin4_castLE]
    obtain ⟨u, v, huv⟩ := (K6Graph.deleteVerts K6DeletedVerts).exists_isLink_of_mem_edgeSet e.2
    obtain ⟨he, _, hu, hv⟩ := (K6Delete_isLink_iff e.1 u v).mp huv
    dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [K4Graph_isLink_iff, K6Delete_isLink_iff, hfx, hfy, he, Sym2.map_mk]
    refine ⟨fun ⟨hs, hne⟩ ↦ ?_, fun ⟨hs, hne, _⟩ ↦ ?_⟩
    · refine ⟨?_, fun h ↦ hne (congrArg fin6ToFin4 h), hx, hy⟩
      simpa only [Sym2.map_mk, castLE_fin6ToFin4 hu, castLE_fin6ToFin4 hv,
        castLE_fin6ToFin4 hx, castLE_fin6ToFin4 hy] using
        congrArg (Sym2.map (Fin.castLE (m := 6) (by decide))) hs
    · refine ⟨?_, fun h ↦ hne (fin6ToFin4_inj hx hy h)⟩
      simpa only [Sym2.map_mk] using congrArg (Sym2.map fin6ToFin4) hs

private lemma K6Delete_iso_K4_vertexEquiv (x : V(K6Graph.deleteVerts K6DeletedVerts)) :
    K6Delete_iso_K4.vertexEquiv x = K4Enum (K6DelEnum.symm x) :=
  rfl

private def mapOrientation {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (Φ : G.Iso H) (o : G.Orientation) : H.Orientation where
  tail e := Φ.vertexEquiv (o.tail (Φ.edgeEquiv.symm e))
  head e := Φ.vertexEquiv (o.head (Φ.edgeEquiv.symm e))
  isLink e := by
    have h := (Φ.map_isLink_iff (Φ.edgeEquiv.symm e) (o.tail (Φ.edgeEquiv.symm e))
      (o.head (Φ.edgeEquiv.symm e))).mpr (o.isLink (Φ.edgeEquiv.symm e))
    simpa only [Equiv.apply_symm_apply] using h

private lemma orientationOutdeg_mapOrientation {α β α' β' : Type*} {G : Graph α β}
    {H : Graph α' β'} (Φ : G.Iso H) (o : G.Orientation) (v : V(G)) :
    orientationOutdeg (mapOrientation Φ o) (Φ.vertexEquiv v) = orientationOutdeg o v := by
  rw [orientationOutdeg_def, orientationOutdeg_def]
  refine Set.ncard_congr (fun e _ ↦ Φ.edgeEquiv.symm e)
    (fun e he ↦ Φ.vertexEquiv.injective he)
    (fun _ _ _ _ h ↦ Φ.edgeEquiv.symm.injective h)
    (fun e he ↦ ⟨Φ.edgeEquiv e, ?_, Φ.edgeEquiv.symm_apply_apply e⟩)
  change Φ.vertexEquiv (o.tail (Φ.edgeEquiv.symm (Φ.edgeEquiv e))) = Φ.vertexEquiv v
  rw [Φ.edgeEquiv.symm_apply_apply]
  exact congrArg Φ.vertexEquiv he

private def unmapOrientation {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (Φ : G.Iso H) (o : H.Orientation) : G.Orientation where
  tail e := Φ.vertexEquiv.symm (o.tail (Φ.edgeEquiv e))
  head e := Φ.vertexEquiv.symm (o.head (Φ.edgeEquiv e))
  isLink e :=
    (Φ.map_isLink_iff e (Φ.vertexEquiv.symm (o.tail (Φ.edgeEquiv e)))
      (Φ.vertexEquiv.symm (o.head (Φ.edgeEquiv e)))).mp
      (by simpa only [Equiv.apply_symm_apply] using o.isLink (Φ.edgeEquiv e))

private lemma orientationOutdeg_unmapOrientation {α β α' β' : Type*} {G : Graph α β}
    {H : Graph α' β'} (Φ : G.Iso H) (o : H.Orientation) (v : V(G)) :
    orientationOutdeg (unmapOrientation Φ o) v = orientationOutdeg o (Φ.vertexEquiv v) := by
  rw [orientationOutdeg_def, orientationOutdeg_def]
  refine Set.ncard_congr (fun e _ ↦ Φ.edgeEquiv e)
    (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Φ.edgeEquiv.injective h)
    (fun e he ↦ ⟨Φ.edgeEquiv.symm e, ?_, Φ.edgeEquiv.apply_symm_apply e⟩)
  · change Φ.vertexEquiv.symm (o.tail (Φ.edgeEquiv e)) = v at he
    change o.tail (Φ.edgeEquiv e) = Φ.vertexEquiv v
    rw [← he, Equiv.apply_symm_apply]
  · change Φ.vertexEquiv.symm (o.tail (Φ.edgeEquiv (Φ.edgeEquiv.symm e))) = v
    change o.tail e = Φ.vertexEquiv v at he
    rw [Equiv.apply_symm_apply, he, Equiv.symm_apply_apply]

/-- `K₆ \ {4, 5}` and `K₄` have the same `Finset` of realized outdegree tuples `D^+`. -/
theorem K6Delete_outdegreeTuples_eq :
    outdegreeTuples (K6Graph.deleteVerts K6DeletedVerts) K6DelEnum =
      outdegreeTuples K4Graph K4Enum := by
  ext a
  rw [mem_outdegreeTuples, mem_outdegreeTuples]
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨mapOrientation K6Delete_iso_K4 o, fun i ↦ ?_⟩
    have hv : K6Delete_iso_K4.vertexEquiv (K6DelEnum i) = K4Enum i := by
      rw [K6Delete_iso_K4_vertexEquiv, Equiv.symm_apply_apply]
    rw [← hv, orientationOutdeg_mapOrientation]
    exact ho i
  · rintro ⟨o, ho⟩
    refine ⟨unmapOrientation K6Delete_iso_K4 o, fun i ↦ ?_⟩
    have hv : K6Delete_iso_K4.vertexEquiv (K6DelEnum i) = K4Enum i := by
      rw [K6Delete_iso_K4_vertexEquiv, Equiv.symm_apply_apply]
    rw [orientationOutdeg_unmapOrientation, hv]
    exact ho i

/-- The binomial sum over `outdegreeTuples (K6Graph.deleteVerts K6DeletedVerts) K6DelEnum`
using `K₆` vertex degrees equals `36000`. -/
theorem K6Delete_outdegree_choose_sum :
    ∑ a ∈ outdegreeTuples (K6Graph.deleteVerts K6DeletedVerts) K6DelEnum,
        ∏ i : Fin 4, Nat.choose (K6Graph.degree (K6DelEnum i).1) (a i) = 36000 := by
  rw [K6Delete_outdegreeTuples_eq, K4Graph_outdegreeTuples_eq, sum_table1TupleSet]
  have hmap : table1Rows.map
      (fun r ↦ ∏ i : Fin 4, Nat.choose (K6Graph.degree (K6DelEnum i).1) (r.1 i)) =
      table1Rows.map (fun r ↦ r.2.2.2) :=
    List.map_congr_left fun r hr ↦ table1Rows_aTilde r hr
  rw [hmap, table1Rows_eq_map, List.map_map]
  exact table1Nat4Rows_sum_aTilde

/-- Example 2.2(a): the number of bases of `TM(K₄)` equals `918`. -/
theorem TM_K4Graph_ncard_bases :
    {B : Set (Fin 4 × ℕ) | (TM K4Graph).IsBase B}.ncard = 918 := by
  rw [TM_ncard_bases_eq K4Graph K4Enum, K4Graph_outdegree_choose_sum]

/-- `TM(K₄)` is bi-transversal and graphical transversal. -/
theorem TM_K4Graph_isBiTransversal : IsBiTransversalMatroid (TM K4Graph) := by
  rw [← TMDelete_empty K4Graph]
  exact TMDelete_isBiTransversal' K4Graph ∅

/-- `TM(K₄)` is a graphical transversal matroid. -/
theorem TM_K4Graph_isGraphicalTransversal : IsGraphicalTransversal (TM K4Graph) := by
  rw [← TMDelete_empty K4Graph]
  exact TMDelete_isGraphicalTransversal K4Graph ∅

/-- Example 2.2(b): the number of bases of `TM(K₆, {v₅, v₆})` equals `36000`. -/
theorem TMDelete_K6Graph_ncard_bases :
    {B : Set (Fin 6 × ℕ) | (TMDelete K6Graph K6DeletedVerts).IsBase B}.ncard = 36000 := by
  rw [TMDelete_ncard_bases_eq K6Graph K6DeletedVerts K6DelEnum, K6Delete_outdegree_choose_sum]

/-- `TM(K₆, {v₅, v₆})` is a bi-transversal matroid. -/
theorem TMDelete_K6Graph_isBiTransversal :
    IsBiTransversalMatroid (TMDelete K6Graph K6DeletedVerts) :=
  TMDelete_isBiTransversal' K6Graph K6DeletedVerts

/-- `TM(K₆, {v₅, v₆})` is a graphical transversal matroid. -/
theorem TMDelete_K6Graph_isGraphicalTransversal :
    IsGraphicalTransversal (TMDelete K6Graph K6DeletedVerts) :=
  TMDelete_isGraphicalTransversal K6Graph K6DeletedVerts

end Example22

end Papers.arxiv_2402_17473
