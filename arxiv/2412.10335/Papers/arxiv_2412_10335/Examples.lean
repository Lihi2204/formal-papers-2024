/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Brennan, Susan Morey, "Regular
   Edges, Matchings and Hilbert Series", arXiv:2412.10335, https://arxiv.org/abs/2412.10335,
   DOI: https://doi.org/10.1007/s10801-025-01495-3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10335.Defs
public import Papers.arxiv_2412_10335.HerzogHibi
public import Papers.arxiv_2412_10335.HilbertSeries
public import Papers.arxiv_2412_10335.RegularEdges
public import Papers.arxiv_2412_10335.RegularSequences
public import Papers.arxiv_2412_10335.WellCovered

import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_10335.AssociatedPrimes

/-!
# Illustrative Examples and Cohen–Macaulay Bipartite Consequences (Section 7)

This module formalizes the general Cohen–Macaulay bipartite corollary and the three worked
examples concluding Section 7 of Brennan and Morey, *Regular Edges, Matchings and Hilbert Series*
(`arXiv:2412.10335`):

- **Cohen–Macaulay bridge and general bipartite corollary** (Example 7.7, first paragraph):
  under the hypotheses of Theorem `\label{main}`, `G.EdgeRing k` is Cohen–Macaulay and its
  `h`-vector counts induced-matching subsets of the perfect matching. In particular, every
  Cohen–Macaulay bipartite graph in Herzog–Hibi normal form satisfies Theorem `\label{reg seq}`,
  Corollary `\label{CM}`, and Theorem `\label{main}`.
- **Example 7.7 (8-vertex Cohen–Macaulay bipartite graph)**: verifies the contracted graph
  `G_{e₁, e₂, e₃, e₄}`, the polarized graph `G^{e₁, e₂, e₃, e₄}`, and the exact `h`-vector
  `(1, 4, 1)` (recording that `h_2 = 1 ≠ 2`, correcting the printed `(1, 4, 2)` in the source
  preprint; see `README.md#formalization-notes`). Also serves as a joint non-vacuity witness for
  Theorems
  `\label{bipartite}`, Corollary `\label{CM}`, and the
  induced-matching degree bound.
- **Example 7.8 (7-vertex non-Cohen–Macaulay graph)**: verifies the maximal separable
  Property-`P` matching `[(x₂, x₁), (x₄, x₃), (x₇, x₆)]`, proves `example78Graph` is not
  well-covered (hence not Cohen–Macaulay), and computes the exact `h`-vector `(1, 3, -2, -1)`
  via the single non-loop difference formula.

Example 7.9 (non-edge linear binomial regular sequence) is formalized in `Example79.lean`.
-/

open MvPolynomial

namespace Papers.arxiv_2412_10335

public section

/-! ### 1. Cohen–Macaulay Bridge and General Bipartite Corollary (Example 7.7) -/

section CohenMacaulayBridge

/-- Combined Cohen–Macaulay, `h`-vector, and induced-matching degree bound under the hypotheses
of Theorem `\label{main}`: a finite simple graph `G` with a left-separable perfect matching `es`
of Property-`P` edges has a Cohen–Macaulay edge ring whose `h`-vector counts `i`-element induced
matchings inside `es` and has maximum support degree at most `indMatchNum G`. -/
theorem isCohenMacaulay_and_hVector_of_perfectMatching_separable {V : Type*} [Finite V]
    [DecidableEq V] (k : Type*) [Field k] {G : SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hperf : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hP : ∀ e ∈ es, HasPropertyP G e.1 e.2)
    (hsep : (LoopGraph.ofSimpleGraph G).IsLeftSeparableEdgeList es) :
    let M : Finset (Sym2 V) := (es.map fun e ↦ s(e.1, e.2)).toFinset
    let _ := Classical.decPred fun N : Finset (Sym2 V) ↦ G.IsInducedMatching (N : Set (Sym2 V))
    TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) ∧
      (∀ i : ℕ, edgeRingHVector k G i =
        (((M.powersetCard i).filter
          (fun N : Finset (Sym2 V) ↦ G.IsInducedMatching (N : Set (Sym2 V)))).card : ℤ)) ∧
      ((Finset.range (G.indepNum + 1)).filter (fun i ↦ edgeRingHVector k G i ≠ 0)).max'
          (hVector_support_nonempty k G) ≤
        indMatchNum G := by
  have hreg_e : ∀ e ∈ es, IsRegularEdge k G e.1 e.2 := fun e he ↦
    (isRegularEdge_iff_hasPropertyP k G e.1 e.2).mpr (hP e he)
  have hreg_seq :=
    isRegular_edgeSums_of_isSeparableEdgeList k G es hes hreg_e hsep.isSeparableEdgeList
  refine ⟨isCohenMacaulay_of_perfectMatching_separable k G es hes hperf hreg_seq.1,
    fun i ↦ edgeRingHVector_eq_card_inducedMatchings_subset k hes hperf hP hsep i,
    max_hVector_support_le_indMatchNum k hes hperf hreg_e hsep.isSeparableEdgeList⟩

/-- The diagonal matching `[(inl 0, inr 0), ..., (inl (n-1), inr (n-1))]` of a Herzog–Hibi
ordered bipartite graph on `Fin n ⊕ Fin n` is disjoint, covers all vertices, and is
left-separable. -/
theorem herzog_hibi_diagonal_isLeftSeparable {n : ℕ}
    (G : SimpleGraph (Fin n ⊕ Fin n))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hmatch : ∀ i : Fin n, G.Adj (Sum.inl i) (Sum.inr i))
    (horder : ∀ i j : Fin n, G.Adj (Sum.inl i) (Sum.inr j) → i ≤ j) :
    let es : List ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (List.finRange n).map fun i ↦ (Sum.inl i, Sum.inr i)
    (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es ∧
      (∀ v : Fin n ⊕ Fin n, ∃ e ∈ es, v = e.1 ∨ v = e.2) ∧
      (LoopGraph.ofSimpleGraph G).IsLeftSeparableEdgeList es := by
  intro es
  have hlen : es.length = n := by simp [es]
  have hget : ∀ (i : Fin es.length),
      es[i] = (Sum.inl (i.cast hlen), Sum.inr (i.cast hlen)) := by
    intro i; simp [es, Fin.ext_iff]
  have hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es := by
    rw [LoopGraph.isDisjointEdgeList_iff]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      exact (LoopGraph.adj_ofSimpleGraph_iff G _ _).mpr (hmatch k)
    · rw [List.flatMap_map, List.nodup_flatMap]
      refine ⟨fun i _ ↦ by simp, (List.nodup_finRange n).imp fun {i j} hij ↦ ?_⟩
      intro v hv₁ hv₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> simp_all
  have hperf : ∀ v : Fin n ⊕ Fin n, ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
    intro v; rcases v with i | i
    · exact ⟨(Sum.inl i, Sum.inr i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, Or.inl rfl⟩
    · exact ⟨(Sum.inl i, Sum.inr i), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, Or.inr rfl⟩
  have hsep : (LoopGraph.ofSimpleGraph G).IsLeftSeparableEdgeList es := by
    rw [LoopGraph.isLeftSeparableEdgeList_iff]
    intro i _
    rw [Set.eq_empty_iff_forall_notMem]
    intro v ⟨hvN, hvU⟩
    rw [LoopGraph.mem_neighborSet, LoopGraph.adj_ofSimpleGraph_iff] at hvN
    rw [hget i] at hvN
    simp only [LoopGraph.loops_ofSimpleGraph, Set.union_empty, Set.mem_iUnion,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hvU
    obtain ⟨j, hji, hvj⟩ := hvU
    rw [hget j] at hvj
    rcases hvj with rfl | rfl
    · rcases hbip _ _ hvN with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
    · have hle : i.cast hlen ≤ j.cast hlen := horder (i.cast hlen) (j.cast hlen) hvN.symm
      exact not_le_of_gt hji hle
  exact ⟨hes, hperf, hsep⟩

/-- General Cohen–Macaulay bipartite corollary (Example 7.7, first paragraph): if `G` is a
Cohen–Macaulay bipartite graph on `Fin n ⊕ Fin n` in Herzog–Hibi normal form, then the diagonal
matching `es` gives a regular sequence of edge sums on `G.EdgeRing k` and `edgeRingHVector k G i`
is the number of `i`-element subsets of the matching forming an induced matching of `G`. -/
theorem cm_bipartite_hVector_eq_card_inducedMatchings {n : ℕ} (k : Type*) [Field k]
    (G : SimpleGraph (Fin n ⊕ Fin n))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hmatch : ∀ i : Fin n, G.Adj (Sum.inl i) (Sum.inr i))
    (horder : ∀ i j : Fin n, G.Adj (Sum.inl i) (Sum.inr j) → i ≤ j)
    (hcm : TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k)) :
    let es : List ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (List.finRange n).map fun i ↦ (Sum.inl i, Sum.inr i)
    let M : Finset (Sym2 (Fin n ⊕ Fin n)) := (es.map fun e ↦ s(e.1, e.2)).toFinset
    let _ := Classical.decPred fun N : Finset (Sym2 (Fin n ⊕ Fin n)) ↦
      G.IsInducedMatching (N : Set (Sym2 (Fin n ⊕ Fin n)))
    RingTheory.Sequence.IsRegular (G.EdgeRing k)
        (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2) ∧
      ∀ i : ℕ, edgeRingHVector k G i =
        (((M.powersetCard i).filter
          (fun N : Finset (Sym2 (Fin n ⊕ Fin n)) ↦
            G.IsInducedMatching (N : Set (Sym2 (Fin n ⊕ Fin n))))).card : ℤ) := by
  intro es M _
  obtain ⟨hes, hperf, hsep⟩ := herzog_hibi_diagonal_isLeftSeparable G hbip hmatch horder
  have htrans : IsHerzogHibiTransitive G :=
    (herzog_hibi_theorem k G hbip hmatch horder).mp hcm
  have hP_diag : ∀ j : Fin n, HasPropertyP G (Sum.inl j) (Sum.inr j) :=
    (isHerzogHibiTransitive_iff_forall_hasPropertyP G hbip hmatch horder).mp htrans
  have hP : ∀ e ∈ es, HasPropertyP G e.1 e.2 := by
    intro e he; obtain ⟨j, _, rfl⟩ := List.mem_map.mp he; exact hP_diag j
  have hreg : ∀ e ∈ es, IsRegularEdge k G e.1 e.2 := fun e he ↦
    (isRegularEdge_iff_hasPropertyP k G e.1 e.2).mpr (hP e he)
  exact ⟨isRegular_edgeSums_of_isSeparableEdgeList k G es hes hreg hsep.isSeparableEdgeList,
    fun i ↦ edgeRingHVector_eq_card_inducedMatchings_subset k hes hperf hP hsep i⟩

end CohenMacaulayBridge

/-! ### 2. Example 7.7: 8-Vertex Cohen–Macaulay Bipartite Graph -/

section Example77

/-- The 8-vertex Cohen–Macaulay bipartite graph of Example 7.7 on `Fin 4 ⊕ Fin 4`
(`inl i = x_{i+1}`, `inr j = y_{j+1}`), with edges `{x_i, y_j}` for `i ≤ j` except `{x_3, y_4}`. -/
def example77Graph : SimpleGraph (Fin 4 ⊕ Fin 4) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => i ≤ j ∧ ¬ (i = 2 ∧ j = 3)
    | Sum.inr j, Sum.inl i => i ≤ j ∧ ¬ (i = 2 ∧ j = 3)
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Left-to-right adjacency in `example77Graph`. -/
@[simp]
theorem example77Graph_adj_inl_inr (i j : Fin 4) :
    example77Graph.Adj (Sum.inl i) (Sum.inr j) ↔ i ≤ j ∧ ¬ (i = 2 ∧ j = 3) := by
  rfl

/-- Right-to-left adjacency in `example77Graph`. -/
@[simp]
theorem example77Graph_adj_inr_inl (j i : Fin 4) :
    example77Graph.Adj (Sum.inr j) (Sum.inl i) ↔ i ≤ j ∧ ¬ (i = 2 ∧ j = 3) := by
  rfl

/-- No edges between left vertices in `example77Graph`. -/
@[simp]
theorem not_example77Graph_adj_inl_inl (i j : Fin 4) :
    ¬ example77Graph.Adj (Sum.inl i) (Sum.inl j) := by
  exact fun h ↦ h

/-- No edges between right vertices in `example77Graph`. -/
@[simp]
theorem not_example77Graph_adj_inr_inr (i j : Fin 4) :
    ¬ example77Graph.Adj (Sum.inr i) (Sum.inr j) := by
  exact fun h ↦ h

/-- The diagonal perfect matching `[(x₁, y₁), (x₂, y₂), (x₃, y₃), (x₄, y₄)]` of `example77Graph`. -/
def example77Matching : List ((Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)) :=
  (List.finRange 4).map fun i ↦ (Sum.inl i, Sum.inr i)

/-- Definitional unfolding of `example77Matching`. -/
theorem example77Matching_def :
    example77Matching = (List.finRange 4).map fun i ↦ (Sum.inl i, Sum.inr i) := by
  rfl

/-- `example77Graph` satisfies all Herzog–Hibi normal-form hypotheses and is Cohen–Macaulay. -/
theorem example77Graph_isCohenMacaulay (k : Type*) [Field k] :
    TauCeti.Ring.IsCohenMacaulay (example77Graph.EdgeRing k) := by
  have hbip : ∀ u v, example77Graph.Adj u v →
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h; cases u <;> cases v <;> simp at h ⊢
  have hmatch : ∀ i : Fin 4, example77Graph.Adj (Sum.inl i) (Sum.inr i) := by
    intro i; fin_cases i <;> simp
  have horder : ∀ i j : Fin 4, example77Graph.Adj (Sum.inl i) (Sum.inr j) → i ≤ j :=
    fun _ _ h ↦ h.1
  have htrans : IsHerzogHibiTransitive example77Graph := by
    rw [isHerzogHibiTransitive_iff]
    intro i j k hij hjk _ _
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  exact (herzog_hibi_theorem k example77Graph hbip hmatch horder).mpr htrans

/-- Exact `h`-vector of `example77Graph`, its contracted graph, and its polarized graph:
`(1, 4, 1)` (`h_0 = 1, h_1 = 4, h_2 = 1`, and `h_j = 0` for `j ≥ 3`). In particular, `h_2 ≠ 2`,
documenting the erratum in the source preprint's printed `(1, 4, 2)` (see
`README.md#formalization-notes`). -/
theorem example77Graph_hVector (k : Type*) [Field k] :
    let LG := LoopGraph.ofSimpleGraph example77Graph
    edgeRingHVector k example77Graph 0 = 1 ∧
      edgeRingHVector k example77Graph 1 = 4 ∧
      edgeRingHVector k example77Graph 2 = 1 ∧
      (∀ j ≥ 3, edgeRingHVector k example77Graph j = 0) ∧
      edgeRingHVector k example77Graph 2 ≠ 2 ∧
      (∀ j : ℕ, (LG.contractEdges example77Matching).hVector k j =
        edgeRingHVector k example77Graph j) ∧
      (∀ j : ℕ, (LG.polarizeEdges example77Matching).hVector k j =
        edgeRingHVector k example77Graph j) := by
  intro LG
  have hbip : ∀ u v, example77Graph.Adj u v →
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h; cases u <;> cases v <;> simp at h ⊢
  have hmatch : ∀ i : Fin 4, example77Graph.Adj (Sum.inl i) (Sum.inr i) := by
    intro i; fin_cases i <;> simp
  have horder : ∀ i j : Fin 4, example77Graph.Adj (Sum.inl i) (Sum.inr j) → i ≤ j :=
    fun _ _ h ↦ h.1
  obtain ⟨hes, hperf, hsep⟩ :=
    herzog_hibi_diagonal_isLeftSeparable example77Graph hbip hmatch horder
  have htrans : IsHerzogHibiTransitive example77Graph := by
    rw [isHerzogHibiTransitive_iff]
    intro i j k hij hjk _ _
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hP : ∀ e ∈ example77Matching, HasPropertyP example77Graph e.1 e.2 := by
    intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact (isHerzogHibiTransitive_iff_forall_hasPropertyP
      example77Graph hbip hmatch horder).mp htrans j
  have hreg : ∀ e ∈ example77Matching, LG.IsRegularEdge k e.1 e.2 := fun e he ↦
    (loopGraph_isRegularEdge_ofSimpleGraph_iff k example77Graph e.1 e.2).mpr
      ((isRegularEdge_iff_hasPropertyP k example77Graph e.1 e.2).mpr (hP e he))
  have hcon_eq : ∀ j, (LG.contractEdges example77Matching).hVector k j =
      edgeRingHVector k example77Graph j := fun j ↦ by
    rw [edgeRingHVector_def]
    exact LG.hVector_contractEdges k hes hreg hsep.isSeparableEdgeList j
  have hpol_eq : ∀ j, (LG.polarizeEdges example77Matching).hVector k j =
      edgeRingHVector k example77Graph j := fun j ↦ by
    rw [edgeRingHVector_def]
    exact LG.hVector_polarizeEdges k hes hreg hsep.isSeparableEdgeList j
  let C := LG.contractEdges example77Matching
  have hloops : C.loops = Set.univ := loops_contractEdges_of_perfectMatching hes hperf
  let K4m : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ i ≠ j ∧ ¬ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let eV : Fin 4 ≃ {v : Fin 4 ⊕ Fin 4 // v ∉ LoopGraph.removedVerts example77Matching} :=
    { toFun := fun i ↦ ⟨Sum.inl i, hes.fst_notMem_removedVerts
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩
      invFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | Sum.inl i, _ => i
        | Sum.inr j, hv => absurd ((LoopGraph.mem_removedVerts_iff example77Matching _).mpr
            ⟨(Sum.inl j, Sum.inr j), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩) hv
      left_inv := fun i ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with i | j
        · rfl
        · exact absurd ((LoopGraph.mem_removedVerts_iff example77Matching _).mpr
            ⟨(Sum.inl j, Sum.inr j), List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, rfl⟩) hv }
  have hiso : K4m ≃g C.base :=
    { toEquiv := eV
      map_rel_iff' := by
        intro i j
        have hi : (Sum.inl i, Sum.inr i) ∈ example77Matching :=
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        have hj : (Sum.inl j, Sum.inr j) ∈ example77Matching :=
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        by_cases hij : i = j
        · subst hij; simp [K4m]
        · have hne : (Sum.inl i : Fin 4 ⊕ Fin 4) ≠ Sum.inl j := fun h ↦ hij (Sum.inl.inj h)
          change C.base.Adj (eV i) (eV j) ↔ K4m.Adj i j
          have hstep := contractEdges_base_adj_of_perfectMatching (es := example77Matching)
            hes hperf hi hj hne
          change C.base.Adj ⟨Sum.inl i, _⟩ ⟨Sum.inl j, _⟩ ↔ _
          rw [hstep]
          simp only [K4m, not_example77Graph_adj_inl_inl, not_example77Graph_adj_inr_inr,
            example77Graph_adj_inl_inr, example77Graph_adj_inr_inl, false_or, or_false]
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide }
  have hface_eq : ∀ j : ℕ,
      edgeRingHVector k example77Graph j =
        (K4m.indepLowerSet.ofSetLowerSet.faceCount j : ℤ) := by
    intro j
    classical
    rw [← hcon_eq j, C.hVector_of_loops_eq_univ k hloops j]
    congr 1
    rw [LowerSet.faceCount_def, LowerSet.faceCount_def]
    refine Finset.card_bij (fun (S : Finset _) _ ↦ S.map hiso.symm.toEquiv.toEmbedding)
      (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun T hT ↦ ?_)
    · rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
        SimpleGraph.mem_indepLowerSet_iff] at hS ⊢
      refine ⟨fun a ha b hb hab hadj ↦ ?_, by rw [Finset.card_map, hS.2]⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
      exact hS.1 hx hy (fun h ↦ hab (congrArg _ h))
        ((hiso.symm.map_rel_iff (a := x) (b := y)).mp hadj)
    · refine ⟨T.map hiso.toEquiv.toEmbedding, ?_, ?_⟩
      · rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
          SimpleGraph.mem_indepLowerSet_iff] at hT ⊢
        refine ⟨fun a ha b hb hab hadj ↦ ?_, by rw [Finset.card_map, hT.2]⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
        exact hT.1 hx hy (fun h ↦ hab (congrArg _ h))
          ((hiso.map_rel_iff (a := x) (b := y)).mp hadj)
      · ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
        refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ?_, fun hx ↦ ⟨hiso x, ⟨x, hx, rfl⟩, by simp⟩⟩
        rw [hiso.symm_apply_apply] at hy; exact hy ▸ hz
  have hdec : ∀ (S : Finset (Fin 4)),
      K4m.IsIndepSet (S : Set (Fin 4)) ↔
        S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨ S = {2, 3} := by
    intro S
    have hK4m : ∀ a b : Fin 4, K4m.Adj a b ↔ a ≠ b ∧ ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) :=
      fun _ _ ↦ Iff.rfl
    constructor
    · intro hS
      by_cases h0 : (0 : Fin 4) ∈ S
      · right; left; ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h0⟩
        by_contra hne
        exact hS hx h0 hne ((hK4m x 0).mpr ⟨hne, by fin_cases x <;> decide⟩)
      · by_cases h1 : (1 : Fin 4) ∈ S
        · right; right; left; ext x; simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1⟩
          by_contra hne
          exact hS hx h1 hne ((hK4m x 1).mpr ⟨hne, by fin_cases x <;> decide⟩)
        · by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
          · right; right; right; right; right
            ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          · right; right; right; left
            ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          · right; right; right; right; left
            ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          · left
            ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp
      · simp
      · simp
      · simp
      · simp
      · intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact ((hK4m 2 3).mp hadj).2 (Or.inl ⟨rfl, rfl⟩)
        · exact ((hK4m 3 2).mp hadj).2 (Or.inr ⟨rfl, rfl⟩)
        · exact hab rfl
  have hfc0 : K4m.indepLowerSet.ofSetLowerSet.faceCount 0 = 1 := by
    rw [LowerSet.faceCount_def]
    have hset : K4m.indepLowerSet.ofSetLowerSet.facesOfCard 0 = {∅} := by
      ext S
      rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
        SimpleGraph.mem_indepLowerSet_iff, hdec, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hcard⟩; exact Finset.card_eq_zero.mp hcard
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
    rw [hset, Finset.card_singleton]
  have hfc1 : K4m.indepLowerSet.ofSetLowerSet.faceCount 1 = 4 := by
    rw [LowerSet.faceCount_def]
    have hset : K4m.indepLowerSet.ofSetLowerSet.facesOfCard 1 = {{0}, {1}, {2}, {3}} := by
      ext S
      rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
        SimpleGraph.mem_indepLowerSet_iff, hdec]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hcard⟩ <;> simp at hcard ⊢
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    rw [hset]; decide
  have hfc2 : K4m.indepLowerSet.ofSetLowerSet.faceCount 2 = 1 := by
    rw [LowerSet.faceCount_def]
    have hset : K4m.indepLowerSet.ofSetLowerSet.facesOfCard 2 = {{2, 3}} := by
      ext S
      rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
        SimpleGraph.mem_indepLowerSet_iff, hdec, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hcard⟩ <;> simp at hcard ⊢
      · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩
    rw [hset, Finset.card_singleton]
  have hfc_ge3 : ∀ j ≥ 3, K4m.indepLowerSet.ofSetLowerSet.faceCount j = 0 := by
    intro j hj
    rw [LowerSet.faceCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff, hdec] at hS
    rcases hS with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hcard⟩ <;> simp at hcard <;> omega
  refine ⟨by rw [hface_eq 0, hfc0]; rfl, by rw [hface_eq 1, hfc1]; rfl,
    by rw [hface_eq 2, hfc2]; rfl,
    fun j hj ↦ by rw [hface_eq j, hfc_ge3 j hj]; rfl,
    by rw [hface_eq 2, hfc2]; decide, hcon_eq, hpol_eq⟩

end Example77

/-! ### 3. Example 7.8: 7-Vertex Non-Cohen–Macaulay Graph -/

section Example78

/-- Decidable adjacency function for the 7-vertex graph of Example 7.8. -/
private def example78Adj (u v : Fin 7) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) || (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 4 && v == 5) || (u == 5 && v == 4) || (u == 5 && v == 6) || (u == 6 && v == 5) ||
  (u == 1 && v == 6) || (u == 6 && v == 1) || (u == 1 && v == 4) || (u == 4 && v == 1)

/-- The 7-vertex non-Cohen–Macaulay graph of Example 7.8 on `Fin 7` (`i = x_{i+1}`), with edges
`x₁x₂, x₂x₃, x₃x₄, x₄x₅, x₅x₆, x₆x₇, x₂x₇, x₂x₅`. -/
def example78Graph : SimpleGraph (Fin 7) where
  Adj u v := example78Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Local decidability of adjacency in `example78Graph`. -/
private local instance instDecidableRelExample78Graph : DecidableRel example78Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (example78Adj u v = true))

/-- Adjacency in `example78Graph`. -/
@[simp]
theorem example78Graph_adj (u v : Fin 7) :
    example78Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨
      (u = 1 ∧ v = 6) ∨ (u = 6 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := by
  fin_cases u <;> fin_cases v <;> decide

/-- Oriented maximal matching `[(x₂, x₁), (x₄, x₃), (x₇, x₆)]` of `example78Graph` (keeping
`x₂, x₄, x₇` and removing `x₁, x₃, x₆`, leaving `x₅ = 4` unmatched). -/
def example78Matching : List (Fin 7 × Fin 7) := [(1, 0), (3, 2), (6, 5)]

/-- Definitional unfolding of `example78Matching`. -/
theorem example78Matching_def : example78Matching = [(1, 0), (3, 2), (6, 5)] := by
  rfl

/-- `example78Graph` is neither well-covered nor Cohen–Macaulay: `{x₂, x₄, x₆}` (size 3) and
`{x₁, x₃, x₅, x₇}` (size 4) are maximal independent sets of distinct cardinalities. -/
theorem not_isWellCovered_and_not_isCohenMacaulay_example78Graph (k : Type*) [Field k] :
    ¬ IsWellCovered example78Graph ∧
      ¬ TauCeti.Ring.IsCohenMacaulay (example78Graph.EdgeRing k) := by
  have hnw : ¬ IsWellCovered example78Graph := by
    intro hwc
    rw [isWellCovered_def] at hwc
    let C₁ : Set (Fin 7) := {0, 2, 4, 6}
    let C₂ : Set (Fin 7) := {1, 3, 5}
    have hmvc1 : example78Graph.IsMinimalVertexCover C₁ := by
      rw [isMinimalVertexCover_iff_maximal_isIndepSet_compl]
      have hcompl : C₁ᶜ = ({1, 3, 5} : Set (Fin 7)) := by
        ext x; fin_cases x <;> simp [C₁]
      rw [hcompl]
      refine ⟨fun a ha b hb hab hadj ↦ ?_, fun T hT hST x hx ↦ ?_⟩
      · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact hab rfl | exact absurd hadj (by decide)
      · by_contra hxS
        have h1 : (1 : Fin 7) ∈ T := hST (Or.inl rfl)
        fin_cases x
        · exact hT hx h1 (by decide) (by decide)
        · exact hxS (Or.inl rfl)
        · exact hT hx h1 (by decide) (by decide)
        · exact hxS (Or.inr (Or.inl rfl))
        · exact hT hx h1 (by decide) (by decide)
        · exact hxS (Or.inr (Or.inr rfl))
        · exact hT hx h1 (by decide) (by decide)
    have hmvc2 : example78Graph.IsMinimalVertexCover C₂ := by
      rw [isMinimalVertexCover_iff_maximal_isIndepSet_compl]
      have hcompl : C₂ᶜ = ({0, 2, 4, 6} : Set (Fin 7)) := by
        ext x; fin_cases x <;> simp [C₂]
      rw [hcompl]
      refine ⟨fun a ha b hb hab hadj ↦ ?_, fun T hT hST x hx ↦ ?_⟩
      · rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          first | exact hab rfl | exact absurd hadj (by decide)
      · by_contra hxS
        have h0 : (0 : Fin 7) ∈ T := hST (Or.inl rfl)
        have h2 : (2 : Fin 7) ∈ T := hST (Or.inr (Or.inl rfl))
        have h4 : (4 : Fin 7) ∈ T := hST (Or.inr (Or.inr (Or.inl rfl)))
        fin_cases x
        · exact hxS (Or.inl rfl)
        · exact hT hx h0 (by decide) (by decide)
        · exact hxS (Or.inr (Or.inl rfl))
        · exact hT hx h2 (by decide) (by decide)
        · exact hxS (Or.inr (Or.inr (Or.inl rfl)))
        · exact hT hx h4 (by decide) (by decide)
        · exact hxS (Or.inr (Or.inr (Or.inr rfl)))
    have hcard : C₁.encard = C₂.encard := hwc hmvc1 hmvc2
    have hc1 : C₁.encard = 4 := by
      have h1 : C₁ = (({0, 2, 4, 6} : Finset (Fin 7)) : Set (Fin 7)) := by
        ext x; simp [C₁]
      rw [h1, Set.encard_coe_eq_coe_finsetCard]; decide
    have hc2 : C₂.encard = 3 := by
      have h2 : C₂ = (({1, 3, 5} : Finset (Fin 7)) : Set (Fin 7)) := by
        ext x; simp [C₂]
      rw [h2, Set.encard_coe_eq_coe_finsetCard]; decide
    rw [hc1, hc2] at hcard
    exact absurd hcard (by decide)
  exact ⟨hnw, fun hcm ↦ hnw (isWellCovered_of_isCohenMacaulay_edgeRing k example78Graph)⟩

/-- Verification of Example 7.8: `example78Matching` is a disjoint separable matching of
Property-`P` edges, `[x₂ + x₁, x₄ + x₃, x₇ + x₆]` is a regular sequence on
`example78Graph.EdgeRing k`, and the `h`-vector of `example78Graph`, its contraction, and its
polarization is `(1, 3, -2, -1)` (`h_j = 0` for `j ≥ 4`). -/
theorem example78Graph_hVector (k : Type*) [Field k] :
    let LG := LoopGraph.ofSimpleGraph example78Graph
    RingTheory.Sequence.IsRegular (example78Graph.EdgeRing k)
        (example78Matching.map fun e ↦
          example78Graph.edgeRingVar k e.1 + example78Graph.edgeRingVar k e.2) ∧
      edgeRingHVector k example78Graph 0 = 1 ∧
      edgeRingHVector k example78Graph 1 = 3 ∧
      edgeRingHVector k example78Graph 2 = -2 ∧
      edgeRingHVector k example78Graph 3 = -1 ∧
      (∀ j ≥ 4, edgeRingHVector k example78Graph j = 0) ∧
      (∀ j : ℕ, (LG.contractEdges example78Matching).hVector k j =
        edgeRingHVector k example78Graph j) ∧
      (∀ j : ℕ, (LG.polarizeEdges example78Matching).hVector k j =
        edgeRingHVector k example78Graph j) := by
  intro LG
  have hes : LG.IsDisjointEdgeList example78Matching := by
    rw [LoopGraph.isDisjointEdgeList_iff]
    refine ⟨fun e he ↦ ?_, by decide⟩
    simp only [example78Matching, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      exact (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide)
  have hP : ∀ e ∈ example78Matching, HasPropertyP example78Graph e.1 e.2 := by
    intro e he
    simp only [example78Matching, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      (rw [hasPropertyP_iff]; refine ⟨by decide, fun a b ha hb ↦ ?_⟩;
        fin_cases a <;> fin_cases b <;>
          first
          | exact ⟨by decide, by decide⟩
          | exact absurd ha (by decide)
          | exact absurd hb (by decide))
  have hreg_s : ∀ e ∈ example78Matching, IsRegularEdge k example78Graph e.1 e.2 := fun e he ↦
    (isRegularEdge_iff_hasPropertyP k example78Graph e.1 e.2).mpr (hP e he)
  have hreg : ∀ e ∈ example78Matching, LG.IsRegularEdge k e.1 e.2 := fun e he ↦
    (loopGraph_isRegularEdge_ofSimpleGraph_iff k example78Graph e.1 e.2).mpr (hreg_s e he)
  have hsep : LG.IsSeparableEdgeList example78Matching := by
    rw [LoopGraph.isSeparableEdgeList_iff]
    intro ⟨i, hi⟩ hi0
    have hi' : i < 3 := hi
    have hi0' : 0 < i := hi0
    interval_cases i
    · left
      rw [Set.eq_empty_iff_forall_notMem]
      intro v ⟨hvN, hvU⟩
      rw [LoopGraph.mem_neighborSet, LoopGraph.adj_ofSimpleGraph_iff] at hvN
      simp only [LG, LoopGraph.loops_ofSimpleGraph, Set.union_empty, Set.mem_iUnion,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hvU
      obtain ⟨⟨j, hj⟩, hji, hvj⟩ := hvU
      have hji' : j < 1 := hji
      interval_cases j
      change example78Graph.Adj v 3 at hvN
      change v = 1 ∨ v = 0 at hvj
      rcases hvj with rfl | rfl <;> exact absurd hvN (by decide)
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      intro v ⟨hvN, hvU⟩
      rw [LoopGraph.mem_neighborSet, LoopGraph.adj_ofSimpleGraph_iff] at hvN
      simp only [LG, LoopGraph.loops_ofSimpleGraph, Set.union_empty, Set.mem_iUnion,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hvU
      obtain ⟨⟨j, hj⟩, hji, hvj⟩ := hvU
      have hji' : j < 2 := hji
      change example78Graph.Adj v 5 at hvN
      interval_cases j
      · change v = 1 ∨ v = 0 at hvj
        rcases hvj with rfl | rfl <;> exact absurd hvN (by decide)
      · change v = 3 ∨ v = 2 at hvj
        rcases hvj with rfl | rfl <;> exact absurd hvN (by decide)
  have hseq := isRegular_edgeSums_of_isSeparableEdgeList k example78Graph example78Matching
    hes hreg_s hsep
  have hcon_eq : ∀ j, (LG.contractEdges example78Matching).hVector k j =
      edgeRingHVector k example78Graph j := fun j ↦ by
    rw [edgeRingHVector_def]; exact LG.hVector_contractEdges k hes hreg hsep j
  have hpol_eq : ∀ j, (LG.polarizeEdges example78Matching).hVector k j =
      edgeRingHVector k example78Graph j := fun j ↦ by
    rw [edgeRingHVector_def]; exact LG.hVector_polarizeEdges k hes hreg hsep j
  let C := LG.contractEdges example78Matching
  let W := {v : Fin 7 // v ∉ LoopGraph.removedVerts example78Matching}
  have hrem : ∀ a : Fin 7, a ∈ LoopGraph.removedVerts example78Matching ↔
      a = 0 ∨ a = 2 ∨ a = 5 := by
    intro a; simp [LoopGraph.mem_removedVerts_iff, example78Matching]
  let v1 : W := ⟨1, by rw [hrem]; decide⟩
  let v3 : W := ⟨3, by rw [hrem]; decide⟩
  let w : W := ⟨4, by rw [hrem]; decide⟩
  let v6 : W := ⟨6, by rw [hrem]; decide⟩
  have hcm : ∀ u : Fin 7, LoopGraph.collapseMap example78Matching u =
      if u = 0 then 1 else if u = 2 then 3 else if u = 5 then 6 else u := by
    intro u; fin_cases u <;> simp [example78Matching]
  have hcm_eq_4 : ∀ u : Fin 7, LoopGraph.collapseMap example78Matching u = 4 ↔ u = 4 := by
    intro u; rw [hcm]; fin_cases u <;> decide
  have hcm_eq_3 : ∀ u : Fin 7, LoopGraph.collapseMap example78Matching u = 3 ↔ u = 2 ∨ u = 3 := by
    intro u; rw [hcm]; fin_cases u <;> decide
  have hcm_eq_6 : ∀ u : Fin 7, LoopGraph.collapseMap example78Matching u = 6 ↔ u = 5 ∨ u = 6 := by
    intro u; rw [hcm]; fin_cases u <;> decide
  have hall : ∀ x : W, x = v1 ∨ x = v3 ∨ x = w ∨ x = v6 := by
    rintro ⟨a, ha⟩
    rw [hrem] at ha
    fin_cases a <;> simp_all [v1, v3, w, v6]
  have hv13 : v1 ≠ v3 := fun h ↦ by
    have h' : (1 : Fin 7) = 3 := congrArg Subtype.val h
    exact absurd h' (by decide)
  have hv1w : v1 ≠ w := fun h ↦ by
    have h' : (1 : Fin 7) = 4 := congrArg Subtype.val h
    exact absurd h' (by decide)
  have hv16 : v1 ≠ v6 := fun h ↦ by
    have h' : (1 : Fin 7) = 6 := congrArg Subtype.val h
    exact absurd h' (by decide)
  have hv3w : v3 ≠ w := fun h ↦ by
    have h' : (3 : Fin 7) = 4 := congrArg Subtype.val h
    exact absurd h' (by decide)
  have hv36 : v3 ≠ v6 := fun h ↦ by
    have h' : (3 : Fin 7) = 6 := congrArg Subtype.val h
    exact absurd h' (by decide)
  have hvw6 : w ≠ v6 := fun h ↦ by
    have h' : (4 : Fin 7) = 6 := congrArg Subtype.val h
    exact absurd h' (by decide)
  have hloops : C.loops = ({w} : Set W)ᶜ := by
    ext x
    rcases hall x with rfl | rfl | rfl | rfl
    · simp only [C, LoopGraph.mem_contractEdges_loops_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun _ ↦ hv1w,
        fun _ ↦ ⟨1, 0, (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
          by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩
    · simp only [C, LoopGraph.mem_contractEdges_loops_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun _ ↦ hv3w,
        fun _ ↦ ⟨3, 2, (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
          by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩
    · simp only [C, LoopGraph.mem_contractEdges_loops_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff, not_true_eq_false, iff_false]
      rintro ⟨u, v, huv, hu, hv⟩
      have huv' : example78Graph.Adj u v := (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv
      change LoopGraph.collapseMap example78Matching u = 4 at hu
      change LoopGraph.collapseMap example78Matching v = 4 at hv
      rw [hcm_eq_4] at hu hv
      subst hu; subst hv
      exact example78Graph.loopless.irrefl 4 huv'
    · simp only [C, LoopGraph.mem_contractEdges_loops_iff, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun _ ↦ hvw6.symm,
        fun _ ↦ ⟨6, 5, (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
          by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩
  have hno36 : ∀ u v : Fin 7, example78Graph.Adj u v →
      ¬ ((LoopGraph.collapseMap example78Matching u = 3 ∧
          LoopGraph.collapseMap example78Matching v = 6) ∨
         (LoopGraph.collapseMap example78Matching u = 6 ∧
          LoopGraph.collapseMap example78Matching v = 3)) := by
    intro u v huv h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hcm_eq_3] at hu; rw [hcm_eq_6] at hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact absurd huv (by decide)
    · rw [hcm_eq_6] at hu; rw [hcm_eq_3] at hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact absurd huv (by decide)
  have hadj_C : ∀ a b : W,
      C.base.Adj a b ↔ a ≠ b ∧ ¬ ((a = v3 ∧ b = v6) ∨ (a = v6 ∧ b = v3)) := by
    intro a b
    rcases hall a with rfl | rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl | rfl
    all_goals simp only [C, LoopGraph.contractEdges_base_adj_iff]
    any_goals exact ⟨fun ⟨h, _⟩ ↦ absurd rfl h, fun ⟨h, _⟩ ↦ absurd rfl h⟩
    · exact ⟨fun _ ↦ ⟨hv13, by tauto⟩, fun _ ↦ ⟨fun h ↦ hv13 (Subtype.ext h), 1, 2,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ ⟨hv1w, by tauto⟩, fun _ ↦ ⟨fun h ↦ hv1w (Subtype.ext h), 1, 4,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ ⟨hv16, by tauto⟩, fun _ ↦ ⟨fun h ↦ hv16 (Subtype.ext h), 1, 6,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ ⟨hv13.symm, by tauto⟩, fun _ ↦ ⟨fun h ↦ hv13.symm (Subtype.ext h), 1, 2,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ ⟨hv3w, by tauto⟩, fun _ ↦ ⟨fun h ↦ hv3w (Subtype.ext h), 3, 4,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun ⟨_, u, v, huv, h⟩ ↦
        absurd h (hno36 u v ((LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv)),
        fun ⟨_, hn⟩ ↦ by simp at hn⟩
    · exact ⟨fun _ ↦ ⟨hv1w.symm, by tauto⟩, fun _ ↦ ⟨fun h ↦ hv1w.symm (Subtype.ext h), 1, 4,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ ⟨hv3w.symm, by tauto⟩, fun _ ↦ ⟨fun h ↦ hv3w.symm (Subtype.ext h), 3, 4,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ ⟨hvw6, by tauto⟩, fun _ ↦ ⟨fun h ↦ hvw6 (Subtype.ext h), 4, 5,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ ⟨hv16.symm, by tauto⟩, fun _ ↦ ⟨fun h ↦ hv16.symm (Subtype.ext h), 1, 6,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
    · exact ⟨fun ⟨_, u, v, huv, h⟩ ↦
        absurd (Or.symm h) (hno36 u v ((LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv)),
        fun ⟨_, hn⟩ ↦ by simp at hn⟩
    · exact ⟨fun _ ↦ ⟨hvw6.symm, by tauto⟩, fun _ ↦ ⟨fun h ↦ hvw6.symm (Subtype.ext h), 4, 5,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcm]; rfl, by rw [hcm]; rfl⟩⟩⟩
  have hind_C : ∀ S : Finset W,
      C.base.IsIndepSet (S : Set W) ↔
        S = ∅ ∨ S = {v1} ∨ S = {v3} ∨ S = {w} ∨ S = {v6} ∨ S = {v3, v6} := by
    intro S
    constructor
    · intro hS
      by_cases h1 : v1 ∈ S
      · right; left; ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1⟩
        by_contra hne
        exact hS hx h1 hne ((hadj_C x v1).mpr ⟨hne, by
          rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact hv16 h
          · exact hv13 h⟩)
      · by_cases hw : w ∈ S
        · right; right; right; left; ext x; simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hw⟩
          by_contra hne
          exact hS hx hw hne ((hadj_C x w).mpr ⟨hne, by
            rintro (⟨_, h⟩ | ⟨_, h⟩)
            · exact hvw6 h
            · exact hv3w h.symm⟩)
        · by_cases h3 : v3 ∈ S <;> by_cases h6 : v6 ∈ S
          · right; right; right; right; right; ext x
            rcases hall x with rfl | rfl | rfl | rfl <;>
              simp [h1, hw, h3, h6, hv13, hv16, hv3w.symm, hvw6]
          · right; right; left; ext x
            rcases hall x with rfl | rfl | rfl | rfl <;>
              simp [h1, hw, h3, h6, hv13, hv3w.symm, hv36.symm]
          · right; right; right; right; left; ext x
            rcases hall x with rfl | rfl | rfl | rfl <;>
              simp [h1, hw, h3, h6, hv16, hv36, hvw6]
          · left; ext x
            rcases hall x with rfl | rfl | rfl | rfl <;> simp [h1, hw, h3, h6]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp
      · simp
      · simp
      · simp
      · simp
      · intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact ((hadj_C v3 v6).mp hadj).2 (Or.inl ⟨rfl, rfl⟩)
        · exact ((hadj_C v6 v3).mp hadj).2 (Or.inr ⟨rfl, rfl⟩)
        · exact hab rfl
  classical
  let Δ := C.base.indepLowerSet.ofSetLowerSet
  have hcard36 : ({v3, v6} : Finset W).card = 2 := Finset.card_pair hv36
  have hF0 : Δ.facesOfCard 0 = {∅} := by
    ext S; rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff, hind_C, Finset.mem_singleton]
    exact ⟨fun ⟨_, hc⟩ ↦ Finset.card_eq_zero.mp hc, fun h ↦ by subst h; exact ⟨Or.inl rfl, rfl⟩⟩
  have hF1 : Δ.facesOfCard 1 = {{v1}, {v3}, {w}, {v6}} := by
    ext S; rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff, hind_C]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hc⟩ <;> simp [hcard36] at hc ⊢
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hF2 : Δ.facesOfCard 2 = {{v3, v6}} := by
    ext S; rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff, hind_C, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hc⟩ <;> simp [hcard36] at hc ⊢
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hcard36⟩
  have hFge3 : ∀ j ≥ 3, Δ.facesOfCard j = ∅ := by
    intro j hj
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [LowerSet.mem_facesOfCard, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff, hind_C] at hS
    rcases hS with ⟨rfl | rfl | rfl | rfl | rfl | rfl, hc⟩ <;> simp [hcard36] at hc <;> omega
  have hh0 : edgeRingHVector k example78Graph 0 = 1 := by
    rw [← hcon_eq 0]; exact C.hVector_of_loops_eq_compl_singleton_zero k hloops
  have hh1 : edgeRingHVector k example78Graph 1 = 3 := by
    rw [← hcon_eq 1, C.hVector_of_loops_eq_compl_singleton_succ k hloops 0]
    change (Δ.faceCount 1 : ℤ) - ((Δ.facesOfCard 0).filter (w ∉ ·)).card = 3
    rw [LowerSet.faceCount_def, hF1, hF0]
    have hc1 : ({{v1}, {v3}, {w}, {v6}} : Finset (Finset W)).card = 4 := by
      simp [hv13, hv1w, hv16, hv3w, hv36, hvw6]
    have hc0 : (({∅} : Finset (Finset W)).filter (w ∉ ·)).card = 1 := by
      simp [Finset.filter_singleton]
    rw [hc1, hc0]; norm_num
  have hh2 : edgeRingHVector k example78Graph 2 = -2 := by
    rw [← hcon_eq 2, C.hVector_of_loops_eq_compl_singleton_succ k hloops 1]
    change (Δ.faceCount 2 : ℤ) - ((Δ.facesOfCard 1).filter (w ∉ ·)).card = -2
    rw [LowerSet.faceCount_def, hF2, hF1]
    have hc2 : ({{v3, v6}} : Finset (Finset W)).card = 1 := Finset.card_singleton _
    have hc1 : (({{v1}, {v3}, {w}, {v6}} : Finset (Finset W)).filter (w ∉ ·)).card = 3 := by
      have hfilt : ({{v1}, {v3}, {w}, {v6}} : Finset (Finset W)).filter (w ∉ ·) =
          {{v1}, {v3}, {v6}} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hwS⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd (Finset.mem_singleton_self w) hwS
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [hv1w.symm]⟩
          · exact ⟨Or.inr (Or.inl rfl), by simp [hv3w.symm]⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hvw6]⟩
      rw [hfilt]; simp [hv13, hv16, hv36]
    rw [hc2, hc1]; norm_num
  have hh3 : edgeRingHVector k example78Graph 3 = -1 := by
    rw [← hcon_eq 3, C.hVector_of_loops_eq_compl_singleton_succ k hloops 2]
    change (Δ.faceCount 3 : ℤ) - ((Δ.facesOfCard 2).filter (w ∉ ·)).card = -1
    rw [LowerSet.faceCount_def, hFge3 3 (le_refl 3), hF2]
    have hc2 : (({{v3, v6}} : Finset (Finset W)).filter (w ∉ ·)).card = 1 := by
      have hfilt : ({{v3, v6}} : Finset (Finset W)).filter (w ∉ ·) = {{v3, v6}} := by
        ext S; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; simp [hv3w.symm, hvw6]
      rw [hfilt, Finset.card_singleton]
    rw [Finset.card_empty, hc2]; norm_num
  have hhge4 : ∀ j ≥ 4, edgeRingHVector k example78Graph j = 0 := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 4 + m = (3 + m) + 1 by omega, ← hcon_eq ((3 + m) + 1),
      C.hVector_of_loops_eq_compl_singleton_succ k hloops (3 + m)]
    change (Δ.faceCount ((3 + m) + 1) : ℤ) - ((Δ.facesOfCard (3 + m)).filter (w ∉ ·)).card = 0
    rw [LowerSet.faceCount_def, hFge3 ((3 + m) + 1) (by omega), hFge3 (3 + m) (by omega)]
    simp
  exact ⟨hseq, hh0, hh1, hh2, hh3, hhge4, hcon_eq, hpol_eq⟩

end Example78

end

end Papers.arxiv_2412_10335
