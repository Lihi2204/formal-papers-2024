module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Finite Graphs, Greedy MIS, and Degree-3 Path Subdivision

This module defines explicit finite graphs (`BoundedGraph`) encoded in unary for Turing-machine
reductions, along with:
1. The polynomial-time greedy maximal independent set algorithm `BoundedGraph.greedyMIS` and its
   `1/4`-approximation guarantee on max-degree-3 graphs (`indepNum_le_four_mul_greedyMIS`).
2. The uniform `(2Δ - 1)`-vertex path subdivision gadget `subdivideToDegThree Δ G`, which
   reduces maximum degree to `≤ 3`, preserves simplicity of the edge list
   (`isSimpleEdgeList_subdivideToDegThree`), shifts the independence number by exactly
   `(Δ - 1) · |V(G)|` (`indepNum_subdivideToDegThree_eq`), and runs in polynomial time
   (`computableInPolyTime_subdivideToDegThree`).

These primitives support both **Lemma 4.3** (`BoundedDegreeMIS.lean`) and **Theorem 4.5**
(`EuclideanHardness.lean`) of Fahrbach et al. (`arXiv:2405.18754`).

## Main definitions

* `Papers.arxiv_2405_18754.BoundedGraph`, `Papers.arxiv_2405_18754.encBoundedGraph`.
* `Papers.arxiv_2405_18754.BoundedGraph.toSimpleGraph`, `.MaxDegLe`, `.IsSimpleEdgeList`,
  `.indepNum`, `.greedyMIS`.
* `Papers.arxiv_2405_18754.edgePort`, `Papers.arxiv_2405_18754.subdivideToDegThree`.

## Main results

* `Papers.arxiv_2405_18754.BoundedGraph.indepNum_le_four_mul_greedyMIS`,
  `Papers.arxiv_2405_18754.BoundedGraph.computableInPolyTime_greedyMIS`.
* `Papers.arxiv_2405_18754.maxDegLe_three_subdivideToDegThree`,
  `Papers.arxiv_2405_18754.isSimpleEdgeList_subdivideToDegThree`,
  `Papers.arxiv_2405_18754.indepNum_subdivideToDegThree_eq`,
  `Papers.arxiv_2405_18754.computableInPolyTime_subdivideToDegThree`.
-/

public section

namespace Papers.arxiv_2405_18754

open Turing.MultiTapeTM

private theorem list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Explicit finite graphs on `Fin numVertices` -/

/-- An explicit undirected graph on vertex set `Fin numVertices` given by an edge list. -/
@[ext]
structure BoundedGraph where
  /-- Number of vertices (`0, ..., numVertices - 1`). -/
  numVertices : ℕ
  /-- Undirected edges represented as pairs `(u, v)`. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `BoundedGraph` with unary vertex count and unary endpoints. -/
enc_structure encBoundedGraph : BoundedGraph where
  numVertices : encUnary,
  edges : (encList (encPair encUnary encUnary))

namespace BoundedGraph

/-- All edge endpoints lie in `0, ..., numVertices - 1` and have no self-loops. -/
@[expose] def IsWellFormed (G : BoundedGraph) : Prop :=
  ∀ e ∈ G.edges, e.1 < G.numVertices ∧ e.2 < G.numVertices ∧ e.1 ≠ e.2

/-- No two distinct positions in `G.edges` encode the same undirected edge `{u, v}`. -/
@[expose] def IsSimpleEdgeList (G : BoundedGraph) : Prop :=
  ∀ (i j : ℕ) (hi : i < G.edges.length) (hj : j < G.edges.length), i ≠ j →
    G.edges[i] ≠ G.edges[j] ∧ (G.edges[i].1 ≠ G.edges[j].2 ∨ G.edges[i].2 ≠ G.edges[j].1)

/-- The simple undirected graph on `Fin G.numVertices` induced by `G.edges`. -/
@[expose] def toSimpleGraph (G : BoundedGraph) : SimpleGraph (Fin G.numVertices) where
  Adj u v := u ≠ v ∧ ((u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem toSimpleGraph_adj_iff (G : BoundedGraph) (u v : Fin G.numVertices) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ((u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges) :=
  Iff.rfl

instance instDecidableRelAdj (G : BoundedGraph) : DecidableRel G.toSimpleGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ((u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges))
    (toSimpleGraph_adj_iff G u v).symm

/-- Maximum degree at most `Δ`. -/
@[expose] def MaxDegLe (G : BoundedGraph) (Δ : ℕ) : Prop :=
  ∀ v : Fin G.numVertices, G.toSimpleGraph.degree v ≤ Δ

/-- Predicate for independent sets of `G`. -/
@[expose] def IsIndepSet (G : BoundedGraph) (S : Finset (Fin G.numVertices)) : Prop :=
  G.toSimpleGraph.IsIndepSet (S : Set (Fin G.numVertices))

instance instDecidablePredIsIndepSet (G : BoundedGraph) : DecidablePred G.IsIndepSet :=
  fun S ↦ decidable_of_iff (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.toSimpleGraph.Adj u v) (by
    simp only [IsIndepSet, SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe])

/-- Convert a list of natural vertex indices into a `Finset (Fin G.numVertices)`. -/
def vertexFinset (G : BoundedGraph) (xs : List ℕ) : Finset (Fin G.numVertices) :=
  (xs.filterMap fun v ↦
    if h : v < G.numVertices then some (⟨v, h⟩ : Fin G.numVertices) else none).toFinset

theorem mem_vertexFinset_iff (G : BoundedGraph) (xs : List ℕ) (v : Fin G.numVertices) :
    v ∈ G.vertexFinset xs ↔ v.1 ∈ xs := by
  simp only [vertexFinset, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, heq⟩
    split_ifs at heq with hlt
    simp only [Option.some.injEq] at heq
    cases heq
    exact hx
  · intro hv
    exact ⟨v.1, hv, by simp [v.2]⟩

/-- Independence number `α(G)`: max cardinality of an independent `Finset (Fin G.numVertices)`. -/
def indepNum (G : BoundedGraph) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin G.numVertices) ↦ G.IsIndepSet S).sup Finset.card

theorem card_le_indepNum {G : BoundedGraph} {S : Finset (Fin G.numVertices)}
    (hS : G.IsIndepSet S) : S.card ≤ G.indepNum :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)

theorem exists_isIndepSet_card_eq_indepNum (G : BoundedGraph) :
    ∃ S : Finset (Fin G.numVertices), G.IsIndepSet S ∧ S.card = G.indepNum := by
  have hne : (Finset.univ.filter fun S : Finset (Fin G.numVertices) ↦ G.IsIndepSet S).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ ∅, ?_⟩⟩
    intro u hu
    simp at hu
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (Finset.mem_filter.1 hS).2, heq.symm⟩

/-! ### APX membership: polynomial-time greedy maximal independent set (`1/4`-approx) -/

/-- Boolean adjacency test in `G.edges` for vertex indices `u` and `v`. -/
def hasEdge (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  edges.any fun e ↦ (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

theorem hasEdge_eq_true_iff (edges : List (ℕ × ℕ)) (u v : ℕ) :
    hasEdge edges u v = true ↔ (u, v) ∈ edges ∨ (v, u) ∈ edges := by
  simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

/-- One greedy step: prepend vertex `v` if it is not adjacent to any vertex already in `acc`. -/
def greedyMISStep (edges : List (ℕ × ℕ)) (acc : List ℕ) (v : ℕ) : List ℕ :=
  if acc.any (fun u ↦ hasEdge edges u v) then acc else v :: acc

/-- Greedy maximal independent set algorithm scanning `0, 1, ..., G.numVertices - 1`. -/
def greedyMIS (G : BoundedGraph) : List ℕ :=
  (List.range G.numVertices).foldl (greedyMISStep G.edges) []

private theorem greedyMIS_foldl_inv (edges : List (ℕ × ℕ)) (l : List ℕ) (acc : List ℕ)
    (hacc_indep : ∀ u ∈ acc, ∀ v ∈ acc, u ≠ v → ¬ ((u, v) ∈ edges ∨ (v, u) ∈ edges)) :
    let res := l.foldl (greedyMISStep edges) acc
    (∀ u ∈ acc, u ∈ res) ∧
    (∀ u ∈ res, u ∈ acc ∨ u ∈ l) ∧
    (∀ u ∈ res, ∀ v ∈ res, u ≠ v → ¬ ((u, v) ∈ edges ∨ (v, u) ∈ edges)) ∧
    (∀ w ∈ l, w ∈ res ∨ ∃ u ∈ res, (u, w) ∈ edges ∨ (w, u) ∈ edges) := by
  induction l generalizing acc with
  | nil =>
    exact ⟨fun _ hu ↦ hu, fun _ hu ↦ Or.inl hu, hacc_indep, fun _ hw ↦ by simp at hw⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hstep_sub : ∀ u ∈ acc, u ∈ greedyMISStep edges acc x := by
      intro u hu
      unfold greedyMISStep
      split_ifs
      · exact hu
      · exact List.mem_cons_of_mem x hu
    have hstep_mem : ∀ u ∈ greedyMISStep edges acc x, u ∈ acc ∨ u = x := by
      intro u hu
      unfold greedyMISStep at hu
      split_ifs at hu
      · exact Or.inl hu
      · rcases List.mem_cons.1 hu with rfl | hu'
        · exact Or.inr rfl
        · exact Or.inl hu'
    have hstep_indep : ∀ u ∈ greedyMISStep edges acc x, ∀ v ∈ greedyMISStep edges acc x,
        u ≠ v → ¬ ((u, v) ∈ edges ∨ (v, u) ∈ edges) := by
      intro u hu v hv hne
      unfold greedyMISStep at hu hv
      split_ifs at hu hv with hany
      · exact hacc_indep u hu v hv hne
      · have hno : ∀ a ∈ acc, ¬ ((a, x) ∈ edges ∨ (x, a) ∈ edges) := by
          intro a ha
          have hf := List.any_eq_false.1 (Bool.eq_false_iff.2 hany) a ha
          rw [← hasEdge_eq_true_iff]
          simp [hf]
        rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
        · exact absurd rfl hne
        · exact fun h ↦ hno v hv' h.symm
        · exact hno u hu'
        · exact hacc_indep u hu' v hv' hne
    have hstep_x : x ∈ greedyMISStep edges acc x ∨
        ∃ u ∈ greedyMISStep edges acc x, (u, x) ∈ edges ∨ (x, u) ∈ edges := by
      unfold greedyMISStep
      split_ifs with hany
      · rw [List.any_eq_true] at hany
        obtain ⟨u, hu, he⟩ := hany
        exact Or.inr ⟨u, hu, (hasEdge_eq_true_iff edges u x).1 he⟩
      · exact Or.inl (List.mem_cons_self ..)
    obtain ⟨h1, h2, h3, h4⟩ := ih (greedyMISStep edges acc x) hstep_indep
    refine ⟨fun u hu ↦ h1 u (hstep_sub u hu), fun u hu ↦ ?_, h3, fun w hw ↦ ?_⟩
    · rcases h2 u hu with hu' | hu'
      · rcases hstep_mem u hu' with hu'' | rfl
        · exact Or.inl hu''
        · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem x hu')
    · rcases List.mem_cons.1 hw with rfl | hw'
      · rcases hstep_x with hx | ⟨u, hu, he⟩
        · exact Or.inl (h1 w hx)
        · exact Or.inr ⟨u, h1 u hu, he⟩
      · exact h4 w hw'

theorem greedyMIS_isIndepSet (G : BoundedGraph) :
    G.IsIndepSet (G.vertexFinset (greedyMIS G)) := by
  have hinv := greedyMIS_foldl_inv G.edges (List.range G.numVertices) []
    (fun _ h ↦ by simp at h)
  intro u hu v hv hne hadj
  rw [Finset.mem_coe, mem_vertexFinset_iff] at hu hv
  exact hinv.2.2.1 u.1 hu v.1 hv (fun heq ↦ hne (Fin.ext heq)) hadj.2

theorem greedyMIS_maximal (G : BoundedGraph) (v : Fin G.numVertices) :
    v ∈ G.vertexFinset (greedyMIS G) ∨
      ∃ u ∈ G.vertexFinset (greedyMIS G), G.toSimpleGraph.Adj u v := by
  have hinv := greedyMIS_foldl_inv G.edges (List.range G.numVertices) []
    (fun _ h ↦ by simp at h)
  rcases hinv.2.2.2 v.1 (List.mem_range.2 v.2) with hv | ⟨u, hu, he⟩
  · exact Or.inl ((mem_vertexFinset_iff G _ v).2 hv)
  · have hult : u < G.numVertices := by
      rcases hinv.2.1 u hu with h | h
      · simp at h
      · exact List.mem_range.1 h
    by_cases huv : u = v.1
    · subst huv
      exact Or.inl ((mem_vertexFinset_iff G _ v).2 hu)
    · refine Or.inr ⟨⟨u, hult⟩, (mem_vertexFinset_iff G _ ⟨u, hult⟩).2 hu, ?_⟩
      exact ⟨fun h ↦ huv (congrArg Fin.val h), he⟩

/-- On any graph of maximum degree at most `3`, `greedyMIS` achieves a `1/4`-approximation. -/
theorem indepNum_le_four_mul_greedyMIS {G : BoundedGraph} (hdeg : G.MaxDegLe 3) :
    G.indepNum ≤ 4 * (G.vertexFinset (greedyMIS G)).card := by
  obtain ⟨S, -, hScard⟩ := G.exists_isIndepSet_card_eq_indepNum
  rw [← hScard]
  let I := G.vertexFinset (greedyMIS G)
  have hsub : S ⊆ I.biUnion (fun u ↦ insert u (G.toSimpleGraph.neighborFinset u)) := by
    intro v _
    rcases greedyMIS_maximal G v with hv | ⟨u, hu, hadj⟩
    · exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_insert_self v _⟩
    · exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_insert_of_mem
        ((SimpleGraph.mem_neighborFinset ..).2 hadj)⟩
  calc S.card
      ≤ (I.biUnion (fun u ↦ insert u (G.toSimpleGraph.neighborFinset u))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ I, (insert u (G.toSimpleGraph.neighborFinset u)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ I, 4 := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have h1 : (insert u (G.toSimpleGraph.neighborFinset u)).card ≤
            (G.toSimpleGraph.neighborFinset u).card + 1 := Finset.card_insert_le _ _
        have h2 : (G.toSimpleGraph.neighborFinset u).card = G.toSimpleGraph.degree u :=
          SimpleGraph.card_neighborFinset_eq_degree (G := G.toSimpleGraph) (v := u)
        have h3 := hdeg u
        omega
    _ = 4 * I.card := by simp [Nat.mul_comm]

private theorem greedyMIS_foldl_prefix_bound (edges : List (ℕ × ℕ)) (n i : ℕ) :
    let acc := ((List.range n).take i).foldl (greedyMISStep edges) []
    acc.length ≤ n ∧ ∀ u ∈ acc, u < n := by
  have hgen : ∀ l : List ℕ, l.length ≤ n → (∀ u ∈ l, u < n) →
      let acc := l.foldl (greedyMISStep edges) []
      acc.length ≤ l.length ∧ ∀ u ∈ acc, u < n := by
    intro l _ hl
    have haux : ∀ (xs acc : List ℕ), (∀ u ∈ xs, u < n) → (∀ u ∈ acc, u < n) →
        (xs.foldl (greedyMISStep edges) acc).length ≤ acc.length + xs.length ∧
        ∀ u ∈ xs.foldl (greedyMISStep edges) acc, u < n := by
      intro xs
      induction xs with
      | nil => intro acc _ hacc; exact ⟨by simp, hacc⟩
      | cons x xs ih =>
        intro acc hxs hacc
        simp only [List.foldl_cons, List.length_cons]
        have hx : x < n := hxs x (List.mem_cons_self ..)
        have hxs' : ∀ u ∈ xs, u < n := fun u hu ↦ hxs u (List.mem_cons_of_mem x hu)
        have hstep_len : (greedyMISStep edges acc x).length ≤ acc.length + 1 := by
          unfold greedyMISStep; split_ifs <;> simp
        have hstep_lt : ∀ u ∈ greedyMISStep edges acc x, u < n := by
          intro u hu
          unfold greedyMISStep at hu
          split_ifs at hu
          · exact hacc u hu
          · rcases List.mem_cons.1 hu with rfl | hu'
            · exact hx
            · exact hacc u hu'
        have ih' := ih (greedyMISStep edges acc x) hxs' hstep_lt
        exact ⟨by omega, ih'.2⟩
    simpa using haux l [] hl (fun _ h ↦ by simp at h)
  have hlen : ((List.range n).take i).length ≤ n := by simp
  have hmem : ∀ u ∈ (List.range n).take i, u < n := fun u hu ↦
    List.mem_range.1 (List.mem_of_mem_take hu)
  have hr := hgen _ hlen hmem
  exact ⟨hr.1.trans hlen, hr.2⟩

theorem computableInPolyTime_greedyMIS :
    ComputableInPolyTime greedyMIS encBoundedGraph (encList encUnary) := by
  have hN : ComputableInPolyTime (fun G : BoundedGraph ↦ G.numVertices) encBoundedGraph encUnary :=
    encBoundedGraph_numVertices_polyTime (ComputableInPolyTime.id' (encIn := encBoundedGraph))
  have hE : ComputableInPolyTime (fun G : BoundedGraph ↦ G.edges) encBoundedGraph
      (encList (encPair encUnary encUnary)) :=
    encBoundedGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encBoundedGraph))
  let encE := encList (encPair encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ greedyMISStep p.1.1 p.1.2 p.2)
      (encPair (encPair encE (encList encUnary)) encUnary) (encList encUnary) := by
    unfold greedyMISStep
    have hed := (ComputableInPolyTime.fst (encPair encE (encList encUnary)) encUnary).trans
      (ComputableInPolyTime.fst encE (encList encUnary))
    have hacc := (ComputableInPolyTime.fst (encPair encE (encList encUnary)) encUnary).trans
      (ComputableInPolyTime.snd encE (encList encUnary))
    have hv := ComputableInPolyTime.snd (encPair encE (encList encUnary)) encUnary
    have hhas : ComputableInPolyTime
        (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ ↦ hasEdge q.1.1.1 q.2 q.1.2)
        (encPair (encPair (encPair encE (encList encUnary)) encUnary) encUnary) encBool := by
      unfold hasEdge
      let encP := encPair (encPair encE (encList encUnary)) encUnary
      have hq1 := ComputableInPolyTime.fst encP encUnary
      have hqe := hq1.trans hed
      have hqu := ComputableInPolyTime.snd encP encUnary
      have hqv := hq1.trans hv
      refine ComputableInPolyTime.anyWithInput hqe ?_
      have hl := ComputableInPolyTime.fst (encPair encP encUnary) (encPair encUnary encUnary)
      have he := ComputableInPolyTime.snd (encPair encP encUnary) (encPair encUnary encUnary)
      have he1 := he.fst'
      have he2 := he.snd'
      have hu' := hl.trans hqu
      have hv' := hl.trans hqv
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_beq he1 hu') (ComputableInPolyTime.unary_beq he2 hv'))
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_beq he1 hv') (ComputableInPolyTime.unary_beq he2 hu'))
    have hany : ComputableInPolyTime
        (fun p : (List (ℕ × ℕ) × List ℕ) × ℕ ↦ p.1.2.any (fun u ↦ hasEdge p.1.1 u p.2))
        (encPair (encPair encE (encList encUnary)) encUnary) encBool :=
      ComputableInPolyTime.anyWithInput hacc hhas
    exact ComputableInPolyTime.ite' hany hacc (hv.cons' hacc)
  have hB : PolyBounded (fun G : BoundedGraph ↦ (encBoundedGraph G).length)
      (fun G : BoundedGraph ↦ G.numVertices * (2 * G.numVertices + 1)) := by
    have hNbd : PolyBounded (fun G : BoundedGraph ↦ (encBoundedGraph G).length)
        (fun G : BoundedGraph ↦ G.numVertices) := hN.polyBounded
    exact hNbd.mul (((PolyBounded.const 2).mul hNbd).add (.const 1))
  refine ComputableInPolyTime.foldlWith (encP := encE) (encA := encUnary)
    (encB := encList encUnary) (encL := encList encUnary)
    hE (hN.trans ComputableInPolyTime.range) (.const []) hstep hB ?_
  intro G i _
  have hpre := greedyMIS_foldl_prefix_bound G.edges G.numVertices i
  have hlen_le := length_encList_le encUnary
    (((List.range G.numVertices).take i).foldl (greedyMISStep G.edges) [])
    (b := G.numVertices) (fun u hu ↦ by
      simp only [encUnary_apply, List.length_replicate]
      exact (hpre.2 u hu).le)
  exact hlen_le.trans (Nat.mul_le_mul_right _ hpre.1)

end BoundedGraph

/-! ### Uniform `(2Δ - 1)`-vertex path gadget reducing maximum degree to `≤ 3` -/

/-- Port index of edge occurrence `i` at endpoint `u`: number of earlier edges `j < i` incident
to `u`. -/
def edgePort (edges : List (ℕ × ℕ)) (i u : ℕ) : ℕ :=
  (edges.take i).countP fun d ↦ d.1 == u || d.2 == u

/-- Replace each vertex `x` by a path of `2Δ - 1` vertices (`x * (2Δ - 1) + t`) and attach the
`j`-th incident edge of `x` to even port `(x, 2j)`, producing a graph of max degree `≤ 3`. -/
def subdivideToDegThree (Δ : ℕ) (G : BoundedGraph) : BoundedGraph :=
  let L := 2 * Δ - 1
  let pathEdges := (List.range G.numVertices).flatMap fun x ↦
    (List.range (L - 1)).map fun t ↦ (x * L + t, x * L + t + 1)
  let crossEdges := (List.range G.edges.length).map fun i ↦
    let e := G.edges.getD i (0, 0)
    (e.1 * L + 2 * edgePort G.edges i e.1, e.2 * L + 2 * edgePort G.edges i e.2)
  ⟨G.numVertices * L, pathEdges ++ crossEdges⟩

private theorem edgePort_lt_of_incidence {edges : List (ℕ × ℕ)} {i u Δ : ℕ}
    (hi : i < edges.length) (hinc : edges.countP (fun d ↦ decide (d.1 = u ∨ d.2 = u)) ≤ Δ)
    (hmem : (edges.getD i (0, 0)).1 = u ∨ (edges.getD i (0, 0)).2 = u) :
    edgePort edges i u < Δ := by
  have hsplit : edges = edges.take i ++ (edges.getD i (0, 0)) :: edges.drop (i + 1) := by
    rw [list_getD_eq _ _ hi, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hpred : (fun d : ℕ × ℕ ↦ d.1 == u || d.2 == u) = fun d ↦ decide (d.1 = u ∨ d.2 = u) := by
    funext d
    by_cases h1 : d.1 = u <;> by_cases h2 : d.2 = u <;> simp [h1, h2]
  have hcnt : edges.countP (fun d ↦ decide (d.1 = u ∨ d.2 = u)) =
      edgePort edges i u + 1 +
        (edges.drop (i + 1)).countP (fun d ↦ decide (d.1 = u ∨ d.2 = u)) := by
    conv_lhs => rw [hsplit]
    rw [List.countP_append, List.countP_cons, edgePort, hpred]
    simp only [hmem, decide_true, ↓reduceIte]
    omega
  omega

private theorem edgePort_strictMono {edges : List (ℕ × ℕ)} {i j u : ℕ}
    (hij : i < j) (hj : j < edges.length)
    (hi_inc : (edges.getD i (0, 0)).1 = u ∨ (edges.getD i (0, 0)).2 = u) :
    edgePort edges i u < edgePort edges j u := by
  have hi : i < edges.length := hij.trans hj
  have htake : edges.take j = edges.take i ++ (edges.getD i (0, 0)) :: (edges.drop (i + 1)).take
      (j - i - 1) := by
    refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
    · simp only [List.length_take, List.length_append, List.length_cons, List.length_drop]
      omega
    · simp only [List.getElem_take]
      by_cases hki : k < i
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · by_cases hkeq : k = i
        · subst hkeq
          rw [List.getElem_append_right (by simp)]
          have hlen : (edges.take k).length = k := by simp; omega
          simp only [hlen, Nat.sub_self, List.getElem_cons_zero, list_getD_eq _ _ hi]
        · rw [List.getElem_append_right (by simp; omega)]
          have hlen : (edges.take i).length = i := by simp; omega
          have hpos : k - (edges.take i).length = (k - i - 1) + 1 := by omega
          simp only [hpos, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
          congr 1; omega
  unfold edgePort
  rw [htake, List.countP_append, List.countP_cons]
  have hcond : ((edges.getD i (0, 0)).1 == u || (edges.getD i (0, 0)).2 == u) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact hi_inc
  simp only [hcond, ↓reduceIte]
  omega

theorem isWellFormed_subdivideToDegThree {Δ : ℕ} (hΔ : 2 ≤ Δ) {G : BoundedGraph}
    (hwf : G.IsWellFormed)
    (hinc : ∀ x < G.numVertices, G.edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤ Δ) :
    (subdivideToDegThree Δ G).IsWellFormed := by
  intro d hd
  simp only [subdivideToDegThree, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range] at hd
  dsimp only [subdivideToDegThree]
  rcases hd with ⟨x, hx, t, ht, rfl⟩ | ⟨i, hi, rfl⟩
  · have hL : 3 ≤ 2 * Δ - 1 := by omega
    have hmul_le : (x + 1) * (2 * Δ - 1) ≤ G.numVertices * (2 * Δ - 1) :=
      Nat.mul_le_mul_right _ hx
    have hmul_eq : x * (2 * Δ - 1) + (2 * Δ - 1) = (x + 1) * (2 * Δ - 1) := by ring
    refine ⟨?_, ?_, by omega⟩
    · dsimp only; omega
    · dsimp only; omega
  · have he_mem : G.edges.getD i (0, 0) ∈ G.edges := by
      rw [list_getD_eq _ _ hi]; exact List.getElem_mem hi
    obtain ⟨h1, h2, hne⟩ := hwf _ he_mem
    have hp1 : edgePort G.edges i (G.edges.getD i (0, 0)).1 < Δ :=
      edgePort_lt_of_incidence hi (hinc _ h1) (Or.inl rfl)
    have hp2 : edgePort G.edges i (G.edges.getD i (0, 0)).2 < Δ :=
      edgePort_lt_of_incidence hi (hinc _ h2) (Or.inr rfl)
    have hlt1 : 2 * edgePort G.edges i (G.edges.getD i (0, 0)).1 < 2 * Δ - 1 := by omega
    have hlt2 : 2 * edgePort G.edges i (G.edges.getD i (0, 0)).2 < 2 * Δ - 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · have : ((G.edges.getD i (0, 0)).1 + 1) * (2 * Δ - 1) ≤ G.numVertices * (2 * Δ - 1) :=
        Nat.mul_le_mul_right _ h1
      nlinarith
    · have : ((G.edges.getD i (0, 0)).2 + 1) * (2 * Δ - 1) ≤ G.numVertices * (2 * Δ - 1) :=
        Nat.mul_le_mul_right _ h2
      nlinarith
    · intro heq
      have hdiv := congrArg (· / (2 * Δ - 1)) heq
      rw [Nat.mul_comm _ (2 * Δ - 1), Nat.mul_comm _ (2 * Δ - 1),
        Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2] at hdiv
      exact hne (by omega)

private theorem cross_edge_ports_lt {Δ : ℕ} (hΔ : 2 ≤ Δ) {G : BoundedGraph}
    (hwf : G.IsWellFormed)
    (hinc : ∀ x < G.numVertices, G.edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤ Δ)
    {i : ℕ} (hi : i < G.edges.length) :
    let e := G.edges.getD i (0, 0)
    e ∈ G.edges ∧ e.1 < G.numVertices ∧ e.2 < G.numVertices ∧ e.1 ≠ e.2 ∧
      2 * edgePort G.edges i e.1 < 2 * Δ - 1 ∧ 2 * edgePort G.edges i e.2 < 2 * Δ - 1 := by
  have he_mem : G.edges.getD i (0, 0) ∈ G.edges := by
    rw [list_getD_eq _ _ hi]; exact List.getElem_mem hi
  obtain ⟨h1, h2, hne⟩ := hwf _ he_mem
  have hp1 : 2 * edgePort G.edges i (G.edges.getD i (0, 0)).1 < 2 * Δ - 1 := by
    have := edgePort_lt_of_incidence hi (hinc _ h1) (Or.inl rfl); omega
  have hp2 : 2 * edgePort G.edges i (G.edges.getD i (0, 0)).2 < 2 * Δ - 1 := by
    have := edgePort_lt_of_incidence hi (hinc _ h2) (Or.inr rfl); omega
  exact ⟨he_mem, h1, h2, hne, hp1, hp2⟩

/-- Every vertex in `subdivideToDegThree Δ G` has degree at most `3`. -/
theorem maxDegLe_three_subdivideToDegThree {Δ : ℕ} (hΔ : 2 ≤ Δ) {G : BoundedGraph}
    (hwf : G.IsWellFormed)
    (hinc : ∀ x < G.numVertices, G.edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤ Δ) :
    (subdivideToDegThree Δ G).MaxDegLe 3 := by
  intro v
  let L := 2 * Δ - 1
  have hLpos : 0 < L := by dsimp [L]; omega
  let x := v.1 / L
  let t := v.1 % L
  have hx : x < G.numVertices := by
    have hv := v.2
    change v.1 < G.numVertices * L at hv
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ht : t < L := Nat.mod_lt v.1 hLpos
  let H := subdivideToDegThree Δ G
  let N := H.toSimpleGraph.neighborFinset v
  let Npath := N.filter fun w ↦ w.1 / L = x
  let Ncross := N.filter fun w ↦ w.1 / L ≠ x
  have hsplit : N.card = Npath.card + Ncross.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp [Npath, Ncross]; tauto
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hNpath : Npath.card ≤ 2 := by
    have hsub : Npath.image Fin.val ⊆ {v.1 - 1, v.1 + 1} := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨w, hw, rfl⟩ := hm
      obtain ⟨hwN, hwx⟩ := Finset.mem_filter.1 hw
      have hadj := (SimpleGraph.mem_neighborFinset ..).1 hwN
      have hmem_e : (v.1, w.1) ∈ H.edges ∨ (w.1, v.1) ∈ H.edges := hadj.2
      have hcases : ∀ a b, (a, b) ∈ H.edges → a / L = x → b / L = x →
          (a + 1 = b ∨ b + 1 = a) := by
        intro a b hab ha hb
        simp only [H, subdivideToDegThree, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range, Prod.mk.injEq] at hab
        rcases hab with ⟨x', -, t', -, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
        · exact Or.inl rfl
        · exfalso
          obtain ⟨_, _, _, hne, hp1, hp2⟩ := cross_edge_ports_lt hΔ hwf hinc hi
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp1, add_zero] at ha
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp2, add_zero] at hb
          exact hne (ha.trans hb.symm)
      have hadj1 : v.1 + 1 = w.1 ∨ w.1 + 1 = v.1 := by
        rcases hmem_e with h | h
        · exact hcases v.1 w.1 h rfl hwx
        · exact (hcases w.1 v.1 h hwx rfl).symm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj1 with h | h
      · exact Or.inr h.symm
      · exact Or.inl (by omega)
    calc Npath.card
        = (Npath.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ ({v.1 - 1, v.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hNcross : Ncross.card ≤ 1 := by
    refine Finset.card_le_one.2 fun w1 hw1 w2 hw2 ↦ ?_
    obtain ⟨hw1N, hw1x⟩ := Finset.mem_filter.1 hw1
    obtain ⟨hw2N, hw2x⟩ := Finset.mem_filter.1 hw2
    have hex_edge : ∀ w : Fin H.numVertices, w ∈ N → w.1 / L ≠ x →
        ∃ i < G.edges.length,
          let e := G.edges.getD i (0, 0)
          ((e.1 * L + 2 * edgePort G.edges i e.1 = v.1 ∧
            e.2 * L + 2 * edgePort G.edges i e.2 = w.1) ∨
           (e.1 * L + 2 * edgePort G.edges i e.1 = w.1 ∧
            e.2 * L + 2 * edgePort G.edges i e.2 = v.1)) := by
      intro w hwN hwx
      have hadj := (SimpleGraph.mem_neighborFinset ..).1 hwN
      have hno_path : ∀ a b, a / L ≠ b / L →
          (a, b) ∉ ((List.range G.numVertices).flatMap fun x' ↦
            (List.range (L - 1)).map fun t' ↦ (x' * L + t', x' * L + t' + 1)) := by
        intro a b hab hmem
        simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hmem
        obtain ⟨x', -, t', ht', rfl, rfl⟩ := hmem
        have h1 : (x' * L + t') / L = x' := by
          rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega), add_zero]
        have h2 : (x' * L + t' + 1) / L = x' := by
          rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hLpos,
            Nat.div_eq_of_lt (by omega), add_zero]
        exact hab (h1.trans h2.symm)
      rcases hadj.2 with h | h
      · simp only [H, subdivideToDegThree, List.mem_append] at h
        rcases h with hp | hc
        · exact absurd hp (hno_path v.1 w.1 (Ne.symm hwx))
        · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hc
          obtain ⟨i, hi, h1, h2⟩ := hc
          exact ⟨i, hi, Or.inl ⟨h1, h2⟩⟩
      · simp only [H, subdivideToDegThree, List.mem_append] at h
        rcases h with hp | hc
        · exact absurd hp (hno_path w.1 v.1 hwx)
        · simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at hc
          obtain ⟨i, hi, h1, h2⟩ := hc
          exact ⟨i, hi, Or.inr ⟨h1, h2⟩⟩
    obtain ⟨i1, hi1, h1⟩ := hex_edge w1 hw1N hw1x
    obtain ⟨i2, hi2, h2⟩ := hex_edge w2 hw2N hw2x
    have hport_eq : ∀ (i : ℕ) (hi : i < G.edges.length) (w : Fin H.numVertices),
        ((G.edges.getD i (0, 0)).1 * L + 2 * edgePort G.edges i (G.edges.getD i (0, 0)).1 = v.1 ∧
         (G.edges.getD i (0, 0)).2 * L + 2 * edgePort G.edges i (G.edges.getD i (0, 0)).2 = w.1) ∨
        ((G.edges.getD i (0, 0)).1 * L + 2 * edgePort G.edges i (G.edges.getD i (0, 0)).1 = w.1 ∧
         (G.edges.getD i (0, 0)).2 * L + 2 * edgePort G.edges i (G.edges.getD i (0, 0)).2 = v.1) →
        (((G.edges.getD i (0, 0)).1 = x ∨ (G.edges.getD i (0, 0)).2 = x) ∧
          2 * edgePort G.edges i x = t) := by
      intro i hi w hvw
      have he_mem : G.edges.getD i (0, 0) ∈ G.edges := by
        rw [list_getD_eq _ _ hi]; exact List.getElem_mem hi
      obtain ⟨hb1, hb2, -⟩ := hwf _ he_mem
      rcases hvw with ⟨hv1, _⟩ | ⟨_, hv2⟩
      · have hp1 : 2 * edgePort G.edges i (G.edges.getD i (0, 0)).1 < L := by
          have := edgePort_lt_of_incidence hi (hinc _ hb1) (Or.inl rfl); dsimp [L]; omega
        have hx_eq : (G.edges.getD i (0, 0)).1 = x := by
          have hdiv := congrArg (· / L) hv1
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp1, add_zero] at hdiv
          exact hdiv
        have ht_eq : 2 * edgePort G.edges i (G.edges.getD i (0, 0)).1 = t := by
          have hmod := congrArg (· % L) hv1
          rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1] at hmod
          exact hmod
        exact ⟨Or.inl hx_eq, hx_eq ▸ ht_eq⟩
      · have hp2 : 2 * edgePort G.edges i (G.edges.getD i (0, 0)).2 < L := by
          have := edgePort_lt_of_incidence hi (hinc _ hb2) (Or.inr rfl); dsimp [L]; omega
        have hx_eq : (G.edges.getD i (0, 0)).2 = x := by
          have hdiv := congrArg (· / L) hv2
          rw [Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp2, add_zero] at hdiv
          exact hdiv
        have ht_eq : 2 * edgePort G.edges i (G.edges.getD i (0, 0)).2 = t := by
          have hmod := congrArg (· % L) hv2
          rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2] at hmod
          exact hmod
        exact ⟨Or.inr hx_eq, hx_eq ▸ ht_eq⟩
    obtain ⟨hinc1, hp1⟩ := hport_eq i1 hi1 w1 h1
    obtain ⟨hinc2, hp2⟩ := hport_eq i2 hi2 w2 h2
    have hi_eq : i1 = i2 := by
      rcases lt_trichotomy i1 i2 with hlt | heq | hgt
      · have := edgePort_strictMono hlt hi2 hinc1; omega
      · exact heq
      · have := edgePort_strictMono hgt hi1 hinc2; omega
    subst hi_eq
    have hdiff_ends : (G.edges.getD i1 (0, 0)).1 * L +
          2 * edgePort G.edges i1 (G.edges.getD i1 (0, 0)).1 ≠
        (G.edges.getD i1 (0, 0)).2 * L +
          2 * edgePort G.edges i1 (G.edges.getD i1 (0, 0)).2 := by
      intro heq_v
      have he_mem : G.edges.getD i1 (0, 0) ∈ G.edges := by
        rw [list_getD_eq _ _ hi1]; exact List.getElem_mem hi1
      obtain ⟨hb1', hb2', hne⟩ := hwf _ he_mem
      have hp1' : 2 * edgePort G.edges i1 (G.edges.getD i1 (0, 0)).1 < L := by
        have := edgePort_lt_of_incidence hi1 (hinc _ hb1') (Or.inl rfl); dsimp [L]; omega
      have hp2' : 2 * edgePort G.edges i1 (G.edges.getD i1 (0, 0)).2 < L := by
        have := edgePort_lt_of_incidence hi1 (hinc _ hb2') (Or.inr rfl); dsimp [L]; omega
      have hdiv := congrArg (· / L) heq_v
      rw [Nat.mul_comm _ L, Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.mul_add_div hLpos,
        Nat.div_eq_of_lt hp1', Nat.div_eq_of_lt hp2'] at hdiv
      exact hne (by omega)
    have hw_eq : w1.1 = w2.1 := by
      rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
      · omega
      · exact absurd (ha1.trans hb2.symm) hdiff_ends
      · exact absurd (ha2.trans hb1.symm) hdiff_ends
      · omega
    exact Fin.ext hw_eq
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  change N.card ≤ 3
  omega

/-- The edge list of `subdivideToDegThree Δ G` has no duplicate or reversed-duplicate edges. -/
theorem isSimpleEdgeList_subdivideToDegThree {Δ : ℕ} (hΔ : 2 ≤ Δ) {G : BoundedGraph}
    (hwf : G.IsWellFormed)
    (hinc : ∀ x < G.numVertices, G.edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤ Δ) :
    (subdivideToDegThree Δ G).IsSimpleEdgeList := by
  let L := 2 * Δ - 1
  have hLpos : 0 < L := by dsimp [L]; omega
  let pathEdges := (List.range G.numVertices).flatMap fun x ↦
    (List.range (L - 1)).map fun t ↦ (x * L + t, x * L + t + 1)
  let crossEdges := (List.range G.edges.length).map fun i ↦
    let e := G.edges.getD i (0, 0)
    (e.1 * L + 2 * edgePort G.edges i e.1, e.2 * L + 2 * edgePort G.edges i e.2)
  have hpath_nodup : pathEdges.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun x _ ↦ (List.nodup_range (n := L - 1)).map fun t1 t2 h ↦ by
        have := congrArg Prod.fst h; dsimp at this; omega, ?_⟩
    refine (List.nodup_range (n := G.numVertices)).pairwise_of_forall_ne fun x1 _ x2 _ hne ↦ ?_
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    simp only [List.mem_map, List.mem_range] at hp1 hp2
    obtain ⟨t1, ht1, rfl⟩ := hp1
    obtain ⟨t2, ht2, heq⟩ := hp2
    have hfst := congrArg Prod.fst heq
    have hdiv := congrArg (· / L) hfst
    rw [Nat.mul_comm _ L, Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.mul_add_div hLpos,
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
    exact hne (by omega)
  have hpath_same_blk : ∀ p ∈ pathEdges, p.1 / L = p.2 / L ∧ p.1 < p.2 := by
    intro p hp
    simp only [pathEdges, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨x, -, t, ht, rfl⟩ := hp
    refine ⟨?_, by omega⟩
    have h1 : (x * L + t) / L = x := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega), add_zero]
    have h2 : (x * L + t + 1) / L = x := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega), add_zero]
    exact h1.trans h2.symm
  have hcross_diff_blk : ∀ p ∈ crossEdges, p.1 / L ≠ p.2 / L := by
    intro p hp
    simp only [crossEdges, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨_, _, _, hne, hp1, hp2⟩ := cross_edge_ports_lt hΔ hwf hinc hi
    have hd1 : ((G.edges.getD i (0, 0)).1 * L +
        2 * edgePort G.edges i (G.edges.getD i (0, 0)).1) / L = (G.edges.getD i (0, 0)).1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp1, add_zero]
    have hd2 : ((G.edges.getD i (0, 0)).2 * L +
        2 * edgePort G.edges i (G.edges.getD i (0, 0)).2) / L = (G.edges.getD i (0, 0)).2 := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp2, add_zero]
    dsimp only; rw [hd1, hd2]; exact hne
  have hcross_disj_end : ∀ (i1 i2 : ℕ) (hi1 : i1 < G.edges.length) (hi2 : i2 < G.edges.length),
      i1 ≠ i2 →
      let e1 := G.edges.getD i1 (0, 0)
      let e2 := G.edges.getD i2 (0, 0)
      e1.1 * L + 2 * edgePort G.edges i1 e1.1 ≠ e2.1 * L + 2 * edgePort G.edges i2 e2.1 ∧
      e1.1 * L + 2 * edgePort G.edges i1 e1.1 ≠ e2.2 * L + 2 * edgePort G.edges i2 e2.2 := by
    intro i1 i2 hi1 hi2 hne
    have hmem1 : G.edges.getD i1 (0, 0) ∈ G.edges := by
      rw [list_getD_eq _ _ hi1]; exact List.getElem_mem hi1
    have hmem2 : G.edges.getD i2 (0, 0) ∈ G.edges := by
      rw [list_getD_eq _ _ hi2]; exact List.getElem_mem hi2
    obtain ⟨ha1, -, -⟩ := hwf _ hmem1
    obtain ⟨ha2, hb2, -⟩ := hwf _ hmem2
    have hp1 : 2 * edgePort G.edges i1 (G.edges.getD i1 (0, 0)).1 < L := by
      have := edgePort_lt_of_incidence hi1 (hinc _ ha1) (Or.inl rfl); dsimp [L]; omega
    have haux : ∀ (u2 : ℕ),
        ((G.edges.getD i2 (0, 0)).1 = u2 ∨ (G.edges.getD i2 (0, 0)).2 = u2) →
        2 * edgePort G.edges i2 u2 < L →
        (G.edges.getD i1 (0, 0)).1 * L + 2 * edgePort G.edges i1 (G.edges.getD i1 (0, 0)).1 ≠
          u2 * L + 2 * edgePort G.edges i2 u2 := by
      intro u2 hu2 hpu2 heq
      have hdiv := congrArg (· / L) heq
      have hmod := congrArg (· % L) heq
      rw [Nat.mul_comm _ L, Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.mul_add_div hLpos,
        Nat.div_eq_of_lt hp1, Nat.div_eq_of_lt hpu2, add_zero, add_zero] at hdiv
      rw [Nat.mul_comm _ L, Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hpu2] at hmod
      rw [hdiv] at hmod
      rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
      · have := edgePort_strictMono hlt hi2 (Or.inl hdiv); omega
      · exact hne rfl
      · have := edgePort_strictMono hgt hi1 hu2; omega
    have hp2a : 2 * edgePort G.edges i2 (G.edges.getD i2 (0, 0)).1 < L := by
      have := edgePort_lt_of_incidence hi2 (hinc _ ha2) (Or.inl rfl); dsimp [L]; omega
    have hp2b : 2 * edgePort G.edges i2 (G.edges.getD i2 (0, 0)).2 < L := by
      have := edgePort_lt_of_incidence hi2 (hinc _ hb2) (Or.inr rfl); dsimp [L]; omega
    exact ⟨haux _ (Or.inl rfl) hp2a, haux _ (Or.inr rfl) hp2b⟩
  intro i j hi hj hne
  have hedges : (subdivideToDegThree Δ G).edges = pathEdges ++ crossEdges := rfl
  simp only [hedges] at hi hj ⊢
  by_cases hip : i < pathEdges.length <;> by_cases hjp : j < pathEdges.length
  · rw [List.getElem_append_left hip, List.getElem_append_left hjp]
    refine ⟨fun h ↦ hne ((List.Nodup.getElem_inj_iff hpath_nodup).1 h), ?_⟩
    have h1 := (hpath_same_blk _ (List.getElem_mem hip)).2
    have h2 := (hpath_same_blk _ (List.getElem_mem hjp)).2
    by_contra hnot
    rcases not_or.1 hnot with ⟨h1', h2'⟩
    rw [not_ne_iff] at h1' h2'; omega
  · rw [List.getElem_append_left hip, List.getElem_append_right (Nat.le_of_not_lt hjp)]
    have hjc : j - pathEdges.length < crossEdges.length := by
      simp only [List.length_append] at hj; omega
    have h1 := (hpath_same_blk _ (List.getElem_mem hip)).1
    have h2 := hcross_diff_blk _ (List.getElem_mem hjc)
    refine ⟨fun h ↦ h2 (by rw [← h]; exact h1), ?_⟩
    by_contra hnot
    rcases not_or.1 hnot with ⟨h1', h2'⟩
    rw [not_ne_iff] at h1' h2'
    exact h2 (by rw [← h1', ← h2']; exact h1.symm)
  · rw [List.getElem_append_right (Nat.le_of_not_lt hip), List.getElem_append_left hjp]
    have hic : i - pathEdges.length < crossEdges.length := by
      simp only [List.length_append] at hi; omega
    have h1 := hcross_diff_blk _ (List.getElem_mem hic)
    have h2 := (hpath_same_blk _ (List.getElem_mem hjp)).1
    refine ⟨fun h ↦ h1 (by rw [h]; exact h2), ?_⟩
    by_contra hnot
    rcases not_or.1 hnot with ⟨h1', h2'⟩
    rw [not_ne_iff] at h1' h2'
    exact h1 (by rw [h1', h2']; exact h2.symm)
  · rw [List.getElem_append_right (Nat.le_of_not_lt hip),
      List.getElem_append_right (Nat.le_of_not_lt hjp)]
    have hi' : i - pathEdges.length < G.edges.length := by
      simp only [List.length_append, crossEdges, List.length_map, List.length_range] at hi; omega
    have hj' : j - pathEdges.length < G.edges.length := by
      simp only [List.length_append, crossEdges, List.length_map, List.length_range] at hj; omega
    have hne' : i - pathEdges.length ≠ j - pathEdges.length := by omega
    have hdisj := hcross_disj_end (i - pathEdges.length) (j - pathEdges.length) hi' hj' hne'
    simp only [crossEdges, List.getElem_map, List.getElem_range]
    exact ⟨fun h ↦ hdisj.1 (congrArg Prod.fst h), Or.inl hdisj.2⟩

/-- Path independent-set lemma: on `{0, ..., 2k}` with consecutive-integer adjacency, every
independent subset `A` satisfies `|A| ≤ k + 1`, and equality forces all even positions `2j ∈ A`. -/
private theorem path_indep_card_le_and_even :
    ∀ (k : ℕ) (A : Finset ℕ),
      (∀ t ∈ A, t ≤ 2 * k) →
      (∀ t < 2 * k, ¬ (t ∈ A ∧ t + 1 ∈ A)) →
      A.card ≤ k + 1 ∧ (A.card = k + 1 → ∀ j ≤ k, 2 * j ∈ A)
  | 0, A, hle, _ => by
    have hsub : A ⊆ {0} := fun t ht ↦ Finset.mem_singleton.2 (by have := hle t ht; omega)
    have hcard : A.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    refine ⟨hcard, fun heq j hj ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have hEq : A = {0} := Finset.eq_of_subset_of_card_le hsub (by simp [heq])
    simp [hEq]
  | k + 1, A, hle, hno => by
    let A0 := A.filter (· ≤ 2 * k)
    let A1 := A.filter (· > 2 * k)
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : A0 ∪ A1 = A := by
      ext t
      simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
      by_cases ht : t ≤ 2 * k
      · simp [ht]
      · have hgt : 2 * k < t := by omega
        simp [ht, hgt]
    have hA_card : A.card = A0.card + A1.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hA0 := path_indep_card_le_and_even k A0
      (fun t ht ↦ (Finset.mem_filter.1 ht).2)
      (fun t ht ⟨h1, h2⟩ ↦ hno t (by omega)
        ⟨(Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h2).1⟩)
    have hA1_sub : A1 ⊆ {2 * k + 1, 2 * k + 2} := by
      intro t ht
      have h1 := hle t (Finset.mem_filter.1 ht).1
      have h2 := (Finset.mem_filter.1 ht).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hA1_card : A1.card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ A1.card := by omega
      have hEq : A1 = {2 * k + 1, 2 * k + 2} :=
        Finset.eq_of_subset_of_card_le hA1_sub (by
          have : ({2 * k + 1, 2 * k + 2} : Finset ℕ).card ≤ 2 := Finset.card_le_two
          omega)
      have hm1 : 2 * k + 1 ∈ A := (Finset.mem_filter.1 (hEq ▸ Finset.mem_insert_self ..)).1
      have hm2 : 2 * k + 2 ∈ A :=
        (Finset.mem_filter.1 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      exact hno (2 * k + 1) (by omega) ⟨hm1, hm2⟩
    refine ⟨by omega, fun heq j hj ↦ ?_⟩
    have hA0_eq : A0.card = k + 1 := by omega
    have hA1_eq : A1.card = 1 := by omega
    have heven0 := hA0.2 hA0_eq
    by_cases hjk : j ≤ k
    · exact (Finset.mem_filter.1 (heven0 j hjk)).1
    · have hj_eq : j = k + 1 := by omega
      subst hj_eq
      have h2k_in : 2 * k ∈ A := (Finset.mem_filter.1 (heven0 k le_rfl)).1
      have h2k1_not : 2 * k + 1 ∉ A := fun h ↦ hno (2 * k) (by omega) ⟨h2k_in, h⟩
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < A1.card)
      have ht_mem := hA1_sub ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
      rcases ht_mem with rfl | rfl
      · exact absurd (Finset.mem_filter.1 ht).1 h2k1_not
      · exact (Finset.mem_filter.1 ht).1

/-- Exact independence-number identity for the uniform `(2Δ - 1)`-vertex path gadget:
`α(subdivideToDegThree Δ G) = α(G) + (Δ - 1) · |V(G)|`. -/
theorem indepNum_subdivideToDegThree_eq {Δ : ℕ} (hΔ : 2 ≤ Δ) {G : BoundedGraph}
    (hwf : G.IsWellFormed)
    (hinc : ∀ x < G.numVertices, G.edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤ Δ) :
    (subdivideToDegThree Δ G).indepNum = G.indepNum + (Δ - 1) * G.numVertices := by
  classical
  let L := 2 * Δ - 1
  have hLpos : 0 < L := by dsimp [L]; omega
  let H := subdivideToDegThree Δ G
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hIindep, hIcard⟩ := H.exists_isIndepSet_card_eq_indepNum
    rw [← hIcard]
    let blk (x : Fin G.numVertices) : Finset ℕ :=
      ((Finset.univ : Finset (Fin L)).filter fun t ↦
        (⟨x.1 * L + t.1, by
          have : (x.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L x.2
          change x.1 * L + t.1 < G.numVertices * L
          nlinarith [t.2]⟩ : Fin H.numVertices) ∈ I).image Fin.val
    have hblk_prop : ∀ x : Fin G.numVertices,
        (blk x).card ≤ Δ ∧ ((blk x).card = Δ → ∀ j < Δ, 2 * j ∈ blk x) := by
      intro x
      have hpath := path_indep_card_le_and_even (Δ - 1) (blk x)
        (fun t ht ↦ by
          obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 ht
          have := t'.2; dsimp [L] at this; omega)
        (fun t ht ⟨h1, h2⟩ ↦ by
          obtain ⟨t1, ht1, ht1eq⟩ := Finset.mem_image.1 h1
          obtain ⟨t2, ht2, ht2eq⟩ := Finset.mem_image.1 h2
          have hm1 := (Finset.mem_filter.1 ht1).2
          have hm2 := (Finset.mem_filter.1 ht2).2
          have hne : (⟨x.1 * L + t1.1, by
              have : (x.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L x.2
              change x.1 * L + t1.1 < G.numVertices * L; nlinarith [t1.2]⟩ : Fin H.numVertices) ≠
            ⟨x.1 * L + t2.1, by
              have : (x.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L x.2
              change x.1 * L + t2.1 < G.numVertices * L; nlinarith [t2.2]⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hadj : H.toSimpleGraph.Adj
              ⟨x.1 * L + t1.1, by
                have : (x.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L x.2
                change x.1 * L + t1.1 < G.numVertices * L; nlinarith [t1.2]⟩
              ⟨x.1 * L + t2.1, by
                have : (x.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L x.2
                change x.1 * L + t2.1 < G.numVertices * L; nlinarith [t2.2]⟩ := by
            refine ⟨hne, Or.inl ?_⟩
            simp only [H, subdivideToDegThree, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_range, Prod.mk.injEq]
            exact Or.inl ⟨x.1, x.2, t1.1, by have hLdef : L = 2 * Δ - 1 := rfl; omega,
              rfl, by have hLdef : L = 2 * Δ - 1 := rfl; dsimp [L]; omega⟩
          exact hIindep hm1 hm2 hne hadj)
      refine ⟨by omega, fun heq j hj ↦ hpath.2 (by omega) j (by omega)⟩
    let S : Finset (Fin G.numVertices) := Finset.univ.filter fun x ↦ (blk x).card = Δ
    have hSindep : G.IsIndepSet S := by
      intro x hx y hy hxy hadj
      have hxfull := (Finset.mem_filter.1 hx).2
      have hyfull := (Finset.mem_filter.1 hy).2
      have hpair : ∀ (a b : Fin G.numVertices), a ≠ b → (blk a).card = Δ → (blk b).card = Δ →
          (a.1, b.1) ∉ G.edges := by
        intro a b hab ha hb hmem
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
        have hgetD : G.edges.getD i (0, 0) = (a.1, b.1) := by
          rw [list_getD_eq _ _ hi, hget]
        have hp1 : edgePort G.edges i a.1 < Δ := by
          refine edgePort_lt_of_incidence hi (hinc a.1 a.2) ?_
          rw [hgetD]; exact Or.inl rfl
        have hp2 : edgePort G.edges i b.1 < Δ := by
          refine edgePort_lt_of_incidence hi (hinc b.1 b.2) ?_
          rw [hgetD]; exact Or.inr rfl
        have hm1_blk := (hblk_prop a).2 ha (edgePort G.edges i a.1) hp1
        have hm2_blk := (hblk_prop b).2 hb (edgePort G.edges i b.1) hp2
        obtain ⟨t1, ht1, ht1eq⟩ := Finset.mem_image.1 hm1_blk
        obtain ⟨t2, ht2, ht2eq⟩ := Finset.mem_image.1 hm2_blk
        have hm1 := (Finset.mem_filter.1 ht1).2
        have hm2 := (Finset.mem_filter.1 ht2).2
        have hne_v : (⟨a.1 * L + t1.1, by
            have : (a.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L a.2
            change a.1 * L + t1.1 < G.numVertices * L; nlinarith [t1.2]⟩ : Fin H.numVertices) ≠
          ⟨b.1 * L + t2.1, by
            have : (b.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L b.2
            change b.1 * L + t2.1 < G.numVertices * L; nlinarith [t2.2]⟩ := by
          intro h
          have hval := congrArg Fin.val h
          dsimp at hval
          have hdiv := congrArg (· / L) hval
          rw [Nat.mul_comm _ L, Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.mul_add_div hLpos,
            Nat.div_eq_of_lt t1.2, Nat.div_eq_of_lt t2.2] at hdiv
          exact hab (Fin.ext (by omega))
        have hadj_H : H.toSimpleGraph.Adj
            ⟨a.1 * L + t1.1, by
              have : (a.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L a.2
              change a.1 * L + t1.1 < G.numVertices * L; nlinarith [t1.2]⟩
            ⟨b.1 * L + t2.1, by
              have : (b.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L b.2
              change b.1 * L + t2.1 < G.numVertices * L; nlinarith [t2.2]⟩ := by
          refine ⟨hne_v, Or.inl ?_⟩
          simp only [H, subdivideToDegThree, List.mem_append, List.mem_map, List.mem_range,
            Prod.mk.injEq]
          exact Or.inr ⟨i, hi, by rw [hgetD, ht1eq], by rw [hgetD, ht2eq]⟩
        exact hIindep hm1 hm2 hne_v hadj_H
      rcases hadj.2 with h | h
      · exact hpair x y hxy hxfull hyfull h
      · exact hpair y x hxy.symm hyfull hxfull h
    have hI_sum : I.card = ∑ x : Fin G.numVertices, (blk x).card := by
      have hcard_blk : ∀ x : Fin G.numVertices,
          (blk x).card = (I.filter fun v ↦ v.1 / L = x.1).card := by
        intro x
        rw [Finset.card_image_of_injective _ Fin.val_injective]
        refine Finset.card_bij
          (fun t _ ↦ (⟨x.1 * L + t.1, by
            have : (x.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L x.2
            change x.1 * L + t.1 < G.numVertices * L; nlinarith [t.2]⟩ : Fin H.numVertices))
          ?_ ?_ ?_
        · intro t ht
          refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).2, ?_⟩
          dsimp
          rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt t.2, add_zero]
        · intro t1 _ t2 _ heq
          have hval := congrArg Fin.val heq; dsimp at hval
          exact Fin.ext (by omega)
        · intro v hv
          obtain ⟨hvI, hvx⟩ := Finset.mem_filter.1 hv
          refine ⟨⟨v.1 % L, Nat.mod_lt v.1 hLpos⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · convert hvI using 1
            exact Fin.ext (by dsimp; rw [← hvx, Nat.mul_comm]; exact Nat.div_add_mod v.1 L)
          · exact Fin.ext (by dsimp; rw [← hvx, Nat.mul_comm]; exact Nat.div_add_mod v.1 L)
      simp_rw [hcard_blk]
      have hpart : I.card = ∑ x : Fin G.numVertices, (I.filter fun v ↦ v.1 / L = x.1).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · intro hvI
            have hvlt : v.1 / L < G.numVertices := by
              have := v.2; change v.1 < G.numVertices * L at this
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            exact ⟨⟨v.1 / L, hvlt⟩, hvI, rfl⟩
          · rintro ⟨_, hvI, _⟩; exact hvI
        · intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_filter]
          intro _ _ h1 h2
          exact hxy (Fin.ext (h1.symm.trans h2))
      exact hpart
    have hsum_le : ∑ x : Fin G.numVertices, (blk x).card ≤
        S.card + (Δ - 1) * G.numVertices := by
      have hterm : ∀ x : Fin G.numVertices,
          (blk x).card ≤ (if x ∈ S then 1 else 0) + (Δ - 1) := by
        intro x
        have hle := (hblk_prop x).1
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]; omega
        · simp only [hxS, ↓reduceIte, zero_add]
          have hne : (blk x).card ≠ Δ := fun h ↦ hxS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          omega
      calc ∑ x : Fin G.numVertices, (blk x).card
          ≤ ∑ x : Fin G.numVertices, ((if x ∈ S then 1 else 0) + (Δ - 1)) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (∑ x : Fin G.numVertices, if x ∈ S then 1 else 0) +
              ∑ _x : Fin G.numVertices, (Δ - 1) := Finset.sum_add_distrib
        _ = S.card + (Δ - 1) * G.numVertices := by
            simp [Nat.mul_comm]
    calc I.card
        = ∑ x : Fin G.numVertices, (blk x).card := hI_sum
      _ ≤ S.card + (Δ - 1) * G.numVertices := hsum_le
      _ ≤ G.indepNum + (Δ - 1) * G.numVertices :=
          Nat.add_le_add_right (BoundedGraph.card_le_indepNum hSindep) _
  · obtain ⟨S, hSindep, hScard⟩ := G.exists_isIndepSet_card_eq_indepNum
    let I : Finset (Fin H.numVertices) := Finset.univ.filter fun v ↦
      let x : Fin G.numVertices := ⟨v.1 / L, by
        have := v.2; change v.1 < G.numVertices * L at this
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      if x ∈ S then v.1 % L % 2 = 0 else v.1 % L % 2 = 1
    have hIindep : H.IsIndepSet I := by
      intro u hu v hv huv hadj
      have hpair : ∀ a b : Fin H.numVertices, a ∈ I → b ∈ I → (a.1, b.1) ∉ H.edges := by
        intro a b ha hb hmem
        simp only [H, subdivideToDegThree, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_range, Prod.mk.injEq] at hmem
        rcases hmem with ⟨x, hx, t, ht, ha_eq, hb_eq⟩ | ⟨i, hi, ha_eq, hb_eq⟩
        · have hax : a.1 / L = x := by
            rw [← ha_eq, Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega), add_zero]
          have hbx : b.1 / L = x := by
            rw [← hb_eq, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hLpos,
              Nat.div_eq_of_lt (by omega), add_zero]
          have hat : a.1 % L = t := by
            rw [← ha_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hbt : b.1 % L = t + 1 := by
            rw [← hb_eq, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hfa := (Finset.mem_filter.1 ha).2
          have hfb := (Finset.mem_filter.1 hb).2
          dsimp only at hfa hfb
          have hxe : (⟨a.1 / L, by
              have := a.2; change a.1 < G.numVertices * L at this
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) =
            ⟨b.1 / L, by
              have := b.2; change b.1 < G.numVertices * L at this
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ := Fin.ext (hax.trans hbx.symm)
          rw [hxe] at hfa
          split_ifs at hfa hfb <;> omega
        · obtain ⟨he_mem, _, _, hne, hp1, hp2⟩ := cross_edge_ports_lt hΔ hwf hinc hi
          have hax : a.1 / L = (G.edges.getD i (0, 0)).1 := by
            rw [← ha_eq, Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp1, add_zero]
          have hbx : b.1 / L = (G.edges.getD i (0, 0)).2 := by
            rw [← hb_eq, Nat.mul_comm _ L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hp2, add_zero]
          have hat : a.1 % L % 2 = 0 := by
            rw [← ha_eq, Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]; omega
          have hbt : b.1 % L % 2 = 0 := by
            rw [← hb_eq, Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]; omega
          have hfa := (Finset.mem_filter.1 ha).2
          have hfb := (Finset.mem_filter.1 hb).2
          dsimp only at hfa hfb
          have haS : (⟨a.1 / L, by
              have := a.2; change a.1 < G.numVertices * L at this
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) ∈ S := by
            by_contra hnot; simp only [hnot, ↓reduceIte] at hfa; omega
          have hbS : (⟨b.1 / L, by
              have := b.2; change b.1 < G.numVertices * L at this
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) ∈ S := by
            by_contra hnot; simp only [hnot, ↓reduceIte] at hfb; omega
          have hne_fin : (⟨a.1 / L, by
              have := a.2; change a.1 < G.numVertices * L at this
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) ≠
            ⟨b.1 / L, by
              have := b.2; change b.1 < G.numVertices * L at this
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ := by
            intro h; exact hne (hax.symm.trans ((congrArg Fin.val h).trans hbx))
          have hadj_G : G.toSimpleGraph.Adj
              ⟨a.1 / L, by
                have := a.2; change a.1 < G.numVertices * L at this
                exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
              ⟨b.1 / L, by
                have := b.2; change b.1 < G.numVertices * L at this
                exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ :=
            ⟨hne_fin, Or.inl (by dsimp; rw [hax, hbx]; exact he_mem)⟩
          exact hSindep haS hbS hne_fin hadj_G
      rcases hadj.2 with h | h
      · exact hpair u v hu hv h
      · exact hpair v u hv hu h
    have hIcard : I.card = S.card + (Δ - 1) * G.numVertices := by
      have hpart : I.card = ∑ x : Fin G.numVertices, (I.filter fun v ↦ v.1 / L = x.1).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · intro hvI
            have hvlt : v.1 / L < G.numVertices := by
              have := v.2; change v.1 < G.numVertices * L at this
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            exact ⟨⟨v.1 / L, hvlt⟩, hvI, rfl⟩
          · rintro ⟨_, hvI, _⟩; exact hvI
        · intro x _ y _ hxy
          change Disjoint _ _
          rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact hxy (Fin.ext (h1.symm.trans h2))
      have heach : ∀ x : Fin G.numVertices,
          (I.filter fun v ↦ v.1 / L = x.1).card = (if x ∈ S then 1 else 0) + (Δ - 1) := by
        intro x
        by_cases hxS : x ∈ S
        · simp only [hxS, ↓reduceIte]
          have heq : (I.filter fun v ↦ v.1 / L = x.1).card =
              (Finset.univ : Finset (Fin Δ)).card := by
            refine Finset.card_bij (fun v _ ↦ ⟨(v.1 % L) / 2, by
              have hLdef : L = 2 * Δ - 1 := rfl
              have := Nat.mod_lt v.1 hLpos; omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro v1 hv1 v2 hv2 heq
              obtain ⟨hv1I, hv1x⟩ := Finset.mem_filter.1 hv1
              obtain ⟨hv2I, hv2x⟩ := Finset.mem_filter.1 hv2
              have hf1 := (Finset.mem_filter.1 hv1I).2
              have hf2 := (Finset.mem_filter.1 hv2I).2
              dsimp only at hf1 hf2
              have hx1 : (⟨v1.1 / L, by
                  have := v1.2; change v1.1 < G.numVertices * L at this
                  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) = x :=
                Fin.ext hv1x
              have hx2 : (⟨v2.1 / L, by
                  have := v2.2; change v2.1 < G.numVertices * L at this
                  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) = x :=
                Fin.ext hv2x
              rw [hx1] at hf1; simp only [hxS, ↓reduceIte] at hf1
              rw [hx2] at hf2; simp only [hxS, ↓reduceIte] at hf2
              have hdiv_eq := congrArg Fin.val heq; dsimp at hdiv_eq
              have hmod_eq : v1.1 % L = v2.1 % L := by omega
              exact Fin.ext (by
                have h1 := Nat.div_add_mod v1.1 L
                have h2 := Nat.div_add_mod v2.1 L
                rw [hv1x] at h1; rw [hv2x] at h2
                omega)
            · intro j _
              let v : Fin H.numVertices := ⟨x.1 * L + 2 * j.1, by
                have : (x.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L x.2
                have hjlt : 2 * j.1 < L := by dsimp [L]; omega
                change x.1 * L + 2 * j.1 < G.numVertices * L; nlinarith⟩
              have hvx : v.1 / L = x.1 := by
                have hjlt : 2 * j.1 < L := by dsimp [L]; omega
                dsimp [v]; rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hjlt, add_zero]
              have hvt : v.1 % L = 2 * j.1 := by
                have hjlt : 2 * j.1 < L := by dsimp [L]; omega
                dsimp [v]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
              refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hvx⟩, ?_⟩
              · dsimp only
                have hxeq : (⟨v.1 / L, by
                    have := v.2; change v.1 < G.numVertices * L at this
                    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) = x :=
                  Fin.ext hvx
                rw [hxeq]; simp only [hxS, ↓reduceIte, hvt]; omega
              · exact Fin.ext (by dsimp; rw [hvt]; omega)
          rw [heq, Finset.card_univ, Fintype.card_fin]; omega
        · simp only [hxS, ↓reduceIte, zero_add]
          have heq : (I.filter fun v ↦ v.1 / L = x.1).card =
              (Finset.univ : Finset (Fin (Δ - 1))).card := by
            refine Finset.card_bij (fun v hv ↦ ⟨(v.1 % L) / 2, by
              obtain ⟨hvI, hvx⟩ := Finset.mem_filter.1 hv
              have hf := (Finset.mem_filter.1 hvI).2
              dsimp only at hf
              have hx1 : (⟨v.1 / L, by
                  have := v.2; change v.1 < G.numVertices * L at this
                  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) = x :=
                Fin.ext hvx
              rw [hx1] at hf; simp only [hxS, ↓reduceIte] at hf
              have hLdef : L = 2 * Δ - 1 := rfl
              have := Nat.mod_lt v.1 hLpos; omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro v1 hv1 v2 hv2 heq
              obtain ⟨hv1I, hv1x⟩ := Finset.mem_filter.1 hv1
              obtain ⟨hv2I, hv2x⟩ := Finset.mem_filter.1 hv2
              have hf1 := (Finset.mem_filter.1 hv1I).2
              have hf2 := (Finset.mem_filter.1 hv2I).2
              dsimp only at hf1 hf2
              have hx1 : (⟨v1.1 / L, by
                  have := v1.2; change v1.1 < G.numVertices * L at this
                  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) = x :=
                Fin.ext hv1x
              have hx2 : (⟨v2.1 / L, by
                  have := v2.2; change v2.1 < G.numVertices * L at this
                  exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) = x :=
                Fin.ext hv2x
              rw [hx1] at hf1; simp only [hxS, ↓reduceIte] at hf1
              rw [hx2] at hf2; simp only [hxS, ↓reduceIte] at hf2
              have hdiv_eq := congrArg Fin.val heq; dsimp at hdiv_eq
              have hmod_eq : v1.1 % L = v2.1 % L := by omega
              exact Fin.ext (by
                have h1 := Nat.div_add_mod v1.1 L
                have h2 := Nat.div_add_mod v2.1 L
                rw [hv1x] at h1; rw [hv2x] at h2
                omega)
            · intro j _
              let v : Fin H.numVertices := ⟨x.1 * L + (2 * j.1 + 1), by
                have : (x.1 + 1) * L ≤ G.numVertices * L := Nat.mul_le_mul_right L x.2
                have hjlt : 2 * j.1 + 1 < L := by dsimp [L]; omega
                change x.1 * L + (2 * j.1 + 1) < G.numVertices * L; nlinarith⟩
              have hvx : v.1 / L = x.1 := by
                have hjlt : 2 * j.1 + 1 < L := by dsimp [L]; omega
                dsimp [v]; rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hjlt, add_zero]
              have hvt : v.1 % L = 2 * j.1 + 1 := by
                have hjlt : 2 * j.1 + 1 < L := by dsimp [L]; omega
                dsimp [v]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
              refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hvx⟩, ?_⟩
              · dsimp only
                have hxeq : (⟨v.1 / L, by
                    have := v.2; change v.1 < G.numVertices * L at this
                    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin G.numVertices) = x :=
                  Fin.ext hvx
                rw [hxeq]; simp only [hxS, ↓reduceIte, hvt]; omega
              · exact Fin.ext (by dsimp; rw [hvt]; omega)
          rw [heq, Finset.card_univ, Fintype.card_fin]
      rw [hpart, Finset.sum_congr rfl fun x _ ↦ heach x, Finset.sum_add_distrib]
      simp [Nat.mul_comm]
    rw [← hScard, ← hIcard]
    exact BoundedGraph.card_le_indepNum hIindep

theorem computableInPolyTime_subdivideToDegThree (Δ : ℕ) :
    ComputableInPolyTime (subdivideToDegThree Δ) encBoundedGraph encBoundedGraph := by
  unfold subdivideToDegThree
  let L := 2 * Δ - 1
  have hN : ComputableInPolyTime (fun G : BoundedGraph ↦ G.numVertices) encBoundedGraph encUnary :=
    encBoundedGraph_numVertices_polyTime (ComputableInPolyTime.id' (encIn := encBoundedGraph))
  have hE : ComputableInPolyTime (fun G : BoundedGraph ↦ G.edges) encBoundedGraph
      (encList (encPair encUnary encUnary)) :=
    encBoundedGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encBoundedGraph))
  have hnumV : ComputableInPolyTime (fun G : BoundedGraph ↦ G.numVertices * L)
      encBoundedGraph encUnary :=
    ComputableInPolyTime.unary_mul' hN (.const L)
  have hpath_one : ComputableInPolyTime
      (fun x : ℕ ↦ (List.range (L - 1)).map fun t ↦ (x * L + t, x * L + t + 1))
      encUnary (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.mapWithInput
      (.const (encOut := encList encUnary) (List.range (L - 1))) ?_
    have hx := ComputableInPolyTime.fst encUnary encUnary
    have ht := ComputableInPolyTime.snd encUnary encUnary
    have hxL := ComputableInPolyTime.unary_mul' hx (.const L)
    have ha := ComputableInPolyTime.unary_add' hxL ht
    exact ha.prod (ComputableInPolyTime.unary_add' ha (.const 1))
  have hpath : ComputableInPolyTime
      (fun G : BoundedGraph ↦ (List.range G.numVertices).flatMap fun x ↦
        (List.range (L - 1)).map fun t ↦ (x * L + t, x * L + t + 1))
      encBoundedGraph (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.flatMapWithInput (hN.trans ComputableInPolyTime.range)
      ((ComputableInPolyTime.snd encBoundedGraph encUnary).trans hpath_one)
  let encGI := encPair encBoundedGraph encUnary
  have hG1 : ComputableInPolyTime (fun p : BoundedGraph × ℕ ↦ p.1) encGI encBoundedGraph :=
    ComputableInPolyTime.fst encBoundedGraph encUnary
  have hi1 : ComputableInPolyTime (fun p : BoundedGraph × ℕ ↦ p.2) encGI encUnary :=
    ComputableInPolyTime.snd encBoundedGraph encUnary
  have hE1 : ComputableInPolyTime (fun p : BoundedGraph × ℕ ↦ p.1.edges) encGI
      (encList (encPair encUnary encUnary)) := hG1.trans hE
  have hedge_i : ComputableInPolyTime (fun p : BoundedGraph × ℕ ↦ p.1.edges.getD p.2 (0, 0))
      encGI (encPair encUnary encUnary) :=
    ComputableInPolyTime.listGetDWithInput hE1 hi1 (0, 0)
  have htake_i : ComputableInPolyTime (fun p : BoundedGraph × ℕ ↦ p.1.edges.take p.2)
      encGI (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.listTakeWithInput hE1 hi1
  have hport_fn : ∀ (pick : ℕ × ℕ → ℕ),
      ComputableInPolyTime pick (encPair encUnary encUnary) encUnary →
      ComputableInPolyTime (fun p : BoundedGraph × ℕ ↦
        edgePort p.1.edges p.2 (pick (p.1.edges.getD p.2 (0, 0)))) encGI encUnary := by
    intro pick hpick
    unfold edgePort
    refine ComputableInPolyTime.countPWithInput htake_i ?_
    have hp := ComputableInPolyTime.fst encGI (encPair encUnary encUnary)
    have hd := ComputableInPolyTime.snd encGI (encPair encUnary encUnary)
    have hu := (hp.trans hedge_i).trans hpick
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq hd.fst' hu)
      (ComputableInPolyTime.unary_beq hd.snd' hu)
  have hp1 := hport_fn Prod.fst (ComputableInPolyTime.fst encUnary encUnary)
  have hp2 := hport_fn Prod.snd (ComputableInPolyTime.snd encUnary encUnary)
  have hcross_one : ComputableInPolyTime
      (fun p : BoundedGraph × ℕ ↦
        let e := p.1.edges.getD p.2 (0, 0)
        (e.1 * L + 2 * edgePort p.1.edges p.2 e.1, e.2 * L + 2 * edgePort p.1.edges p.2 e.2))
      encGI (encPair encUnary encUnary) :=
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hedge_i.fst' (.const L))
      (ComputableInPolyTime.unary_mul' (.const 2) hp1)).prod
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hedge_i.snd' (.const L))
      (ComputableInPolyTime.unary_mul' (.const 2) hp2))
  have hcross : ComputableInPolyTime
      (fun G : BoundedGraph ↦ (List.range G.edges.length).map fun i ↦
        let e := G.edges.getD i (0, 0)
        (e.1 * L + 2 * edgePort G.edges i e.1, e.2 * L + 2 * edgePort G.edges i e.2))
      encBoundedGraph (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.mapWithInput
      ((hE.trans (ComputableInPolyTime.length_list _)).trans ComputableInPolyTime.range) hcross_one
  exact encBoundedGraph_mk_polyTime hnumV (ComputableInPolyTime.listAppend' hpath hcross)

end Papers.arxiv_2405_18754
