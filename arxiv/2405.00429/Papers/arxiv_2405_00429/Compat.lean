module

public import PaperLib.Combinatorics.SimpleGraph.PartiteMatching.EdgePotential
public import PaperLib.Combinatorics.SimpleGraph.PartiteMatching.IntervalMatching
public import PaperLib.Combinatorics.SimpleGraph.PartiteMatching.PartiteGraph

/-!
# Compatibility Aliases for Relocated `PaperLib` Partite-Matching API

Re-exports declarations relocated from `SimpleGraph.*` and `Graph.*` to
`PaperLib.SimpleGraph.*` and `PaperLib.Graph.*` so that all existing public
signatures and field notation in `Papers.arxiv_2405_00429` remain unchanged.
-/

@[expose] public section

namespace SimpleGraph

/-- Compatibility alias for `PaperLib.SimpleGraph.EquipartiteSubgraph`. -/
abbrev EquipartiteSubgraph := @PaperLib.SimpleGraph.EquipartiteSubgraph

/-- Compatibility alias for `PaperLib.SimpleGraph.IsPotentialOn`. -/
abbrev IsPotentialOn := @PaperLib.SimpleGraph.IsPotentialOn

/-- Compatibility alias for `PaperLib.SimpleGraph.IsVertexInducedOn`. -/
abbrev IsVertexInducedOn := @PaperLib.SimpleGraph.IsVertexInducedOn

/-- Compatibility alias for `PaperLib.SimpleGraph.IsTMatching`. -/
abbrev IsTMatching := @PaperLib.SimpleGraph.IsTMatching

/-- Compatibility alias for `PaperLib.SimpleGraph.IsCoTMatching`. -/
abbrev IsCoTMatching := @PaperLib.SimpleGraph.IsCoTMatching

/-- Compatibility alias for `PaperLib.SimpleGraph.IsPartiteFreeTMatching`. -/
abbrev IsPartiteFreeTMatching := @PaperLib.SimpleGraph.IsPartiteFreeTMatching

/-- Compatibility alias for `PaperLib.SimpleGraph.IsPartiteCoveringCoTMatching`. -/
abbrev IsPartiteCoveringCoTMatching := @PaperLib.SimpleGraph.IsPartiteCoveringCoTMatching

/-- Compatibility alias for `PaperLib.SimpleGraph.IsRestrictedTMatching`. -/
abbrev IsRestrictedTMatching := @PaperLib.SimpleGraph.IsRestrictedTMatching

/-- Compatibility alias for `PaperLib.SimpleGraph.IsCoveringCoTMatching`. -/
abbrev IsCoveringCoTMatching := @PaperLib.SimpleGraph.IsCoveringCoTMatching

export PaperLib.SimpleGraph (bipartiteShift bipartiteShift_of_mem_left
  bipartiteShift_of_mem_right edgeDegree edgeDegree_def edgeDegree_empty
  edgeDegree_edgeFinset edgeDegree_sdiff_of_subset edgeSetWeight edgeSetWeight_def
  edgeSetWeight_empty edgeSetWeight_singleton edgeSetWeight_sdiff trianglePotential
  trianglePotential_def eq_trianglePotential_of_add trianglePotential_add_trianglePotential
  isPotentialOn_bipartite_shift_iff
  isCliqueFreeTMatching_def isCliqueFreeTMatching_iff isCliqueCoveringCoTMatching_def
  isCliqueCoveringCoTMatching_iff isCliqueFreeTMatching_iff_compl
  isCliqueCoveringCoTMatching_iff_compl isCliqueFreeTMatching_iff_isPartiteFreeTMatching
  isCliqueCoveringCoTMatching_iff_isPartiteCoveringCoTMatching)

section ForwardLemmas

variable {V : Type*}

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isPotentialOn_def`. -/
theorem isPotentialOn_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) (r : V → ℝ) :
    IsPotentialOn G w S r = (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → w s(u, v) = r u + r v) :=
  PaperLib.SimpleGraph.isPotentialOn_def G w S r

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isPotentialOn_iff`. -/
theorem isPotentialOn_iff (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) (r : V → ℝ) :
    IsPotentialOn G w S r ↔ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → w s(u, v) = r u + r v :=
  PaperLib.SimpleGraph.isPotentialOn_iff G w S r

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isVertexInducedOn_def`. -/
theorem isVertexInducedOn_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    IsVertexInducedOn G w S = (∃ r : V → ℝ, IsPotentialOn G w S r) :=
  PaperLib.SimpleGraph.isVertexInducedOn_def G w S

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isVertexInducedOn_iff`. -/
theorem isVertexInducedOn_iff (G : SimpleGraph V) (w : Sym2 V → ℝ) (S : Finset V) :
    IsVertexInducedOn G w S ↔ ∃ r : V → ℝ, IsPotentialOn G w S r :=
  PaperLib.SimpleGraph.isVertexInducedOn_iff G w S

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isTMatching_def`. -/
theorem isTMatching_def (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (M : Finset (Sym2 V)) :
    IsTMatching G t M = ((∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v : V, edgeDegree M v ≤ t) :=
  PaperLib.SimpleGraph.isTMatching_def G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isTMatching_iff`. -/
theorem isTMatching_iff (G : SimpleGraph V) [DecidableEq V] (t : ℕ) (M : Finset (Sym2 V)) :
    IsTMatching G t M ↔ (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v : V, edgeDegree M v ≤ t :=
  PaperLib.SimpleGraph.isTMatching_iff G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isTMatching_iff_subset_edgeFinset`. -/
theorem isTMatching_iff_subset_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) (M : Finset (Sym2 V)) :
    IsTMatching G t M ↔ M ⊆ G.edgeFinset ∧ ∀ v : V, edgeDegree M v ≤ t :=
  PaperLib.SimpleGraph.isTMatching_iff_subset_edgeFinset G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isCoTMatching_def`. -/
theorem isCoTMatching_def (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCoTMatching G t M = (M ⊆ G.edgeFinset ∧ IsTMatching G t (G.edgeFinset \ M)) :=
  PaperLib.SimpleGraph.isCoTMatching_def G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isCoTMatching_iff`. -/
theorem isCoTMatching_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCoTMatching G t M ↔ M ⊆ G.edgeFinset ∧ IsTMatching G t (G.edgeFinset \ M) :=
  PaperLib.SimpleGraph.isCoTMatching_iff G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isCoTMatching_iff_compl`. -/
theorem isCoTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsCoTMatching G t M ↔ IsTMatching G t (G.edgeFinset \ M) :=
  PaperLib.SimpleGraph.isCoTMatching_iff_compl t hM

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isTMatching_iff_compl`. -/
theorem isTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsTMatching G t M ↔ IsCoTMatching G t (G.edgeFinset \ M) :=
  PaperLib.SimpleGraph.isTMatching_iff_compl t hM

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isCoTMatching_iff_degree_le`. -/
theorem isCoTMatching_iff_degree_le [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (t : ℕ) (M : Finset (Sym2 V)) :
    IsCoTMatching G t M ↔ M ⊆ G.edgeFinset ∧ ∀ v : V, G.degree v ≤ edgeDegree M v + t :=
  PaperLib.SimpleGraph.isCoTMatching_iff_degree_le G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isCoTMatching_iff_of_degree_le`. -/
theorem isCoTMatching_iff_of_degree_le [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (hdeg : ∀ v : V, G.degree v ≤ t + 1) (M : Finset (Sym2 V)) :
    IsCoTMatching G t M ↔ M ⊆ G.edgeFinset ∧ ∀ v : V, G.degree v = t + 1 → 1 ≤ edgeDegree M v :=
  PaperLib.SimpleGraph.isCoTMatching_iff_of_degree_le G hdeg M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isPartiteFreeTMatching_def`. -/
theorem isPartiteFreeTMatching_def (G : SimpleGraph V) [DecidableEq V] (p q t : ℕ)
    (M : Finset (Sym2 V)) :
    IsPartiteFreeTMatching G p q t M =
      (IsTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ¬ H.edges ⊆ M) :=
  PaperLib.SimpleGraph.isPartiteFreeTMatching_def G p q t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isPartiteFreeTMatching_iff`. -/
theorem isPartiteFreeTMatching_iff (G : SimpleGraph V) [DecidableEq V] (p q t : ℕ)
    (M : Finset (Sym2 V)) :
    IsPartiteFreeTMatching G p q t M ↔
      IsTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ¬ H.edges ⊆ M :=
  PaperLib.SimpleGraph.isPartiteFreeTMatching_iff G p q t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isPartiteCoveringCoTMatching_def`. -/
theorem isPartiteCoveringCoTMatching_def (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (p q t : ℕ) (M : Finset (Sym2 V)) :
    IsPartiteCoveringCoTMatching G p q t M =
      (IsCoTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ∃ e ∈ H.edges, e ∈ M) :=
  PaperLib.SimpleGraph.isPartiteCoveringCoTMatching_def G p q t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isPartiteCoveringCoTMatching_iff`. -/
theorem isPartiteCoveringCoTMatching_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (p q t : ℕ) (M : Finset (Sym2 V)) :
    IsPartiteCoveringCoTMatching G p q t M ↔
      IsCoTMatching G t M ∧ ∀ H : EquipartiteSubgraph G p q, ∃ e ∈ H.edges, e ∈ M :=
  PaperLib.SimpleGraph.isPartiteCoveringCoTMatching_iff G p q t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isPartiteFreeTMatching_iff_compl`. -/
theorem isPartiteFreeTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    (p q t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsPartiteFreeTMatching G p q t M ↔
      IsPartiteCoveringCoTMatching G p q t (G.edgeFinset \ M) :=
  PaperLib.SimpleGraph.isPartiteFreeTMatching_iff_compl p q t hM

/-- Compatibility forwarding lemma for
`PaperLib.SimpleGraph.isPartiteCoveringCoTMatching_iff_compl`. -/
theorem isPartiteCoveringCoTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq V] (p q t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsPartiteCoveringCoTMatching G p q t M ↔
      IsPartiteFreeTMatching G p q t (G.edgeFinset \ M) :=
  PaperLib.SimpleGraph.isPartiteCoveringCoTMatching_iff_compl p q t hM

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isRestrictedTMatching_def`. -/
theorem isRestrictedTMatching_def (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsRestrictedTMatching G t M =
      (IsTMatching G t M ∧
        (∀ S : Finset V, G.IsNClique (t + 1) S → ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ M)) ∧
        ∀ H : EquipartiteSubgraph G 2 t, ¬ H.edges ⊆ M) :=
  PaperLib.SimpleGraph.isRestrictedTMatching_def G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isRestrictedTMatching_iff`. -/
theorem isRestrictedTMatching_iff (G : SimpleGraph V) [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsRestrictedTMatching G t M ↔
      IsTMatching G t M ∧
        (∀ S : Finset V, G.IsNClique (t + 1) S → ¬ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ M)) ∧
        ∀ H : EquipartiteSubgraph G 2 t, ¬ H.edges ⊆ M :=
  PaperLib.SimpleGraph.isRestrictedTMatching_iff G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isCoveringCoTMatching_def`. -/
theorem isCoveringCoTMatching_def (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCoveringCoTMatching G t M =
      (IsCoTMatching G t M ∧
        (∀ S : Finset V, G.IsNClique (t + 1) S → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ M) ∧
        ∀ H : EquipartiteSubgraph G 2 t, ∃ e ∈ H.edges, e ∈ M) :=
  PaperLib.SimpleGraph.isCoveringCoTMatching_def G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isCoveringCoTMatching_iff`. -/
theorem isCoveringCoTMatching_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V] (t : ℕ)
    (M : Finset (Sym2 V)) :
    IsCoveringCoTMatching G t M ↔
      IsCoTMatching G t M ∧
        (∀ S : Finset V, G.IsNClique (t + 1) S → ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ s(u, v) ∈ M) ∧
        ∀ H : EquipartiteSubgraph G 2 t, ∃ e ∈ H.edges, e ∈ M :=
  PaperLib.SimpleGraph.isCoveringCoTMatching_iff G t M

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isRestrictedTMatching_iff_compl`. -/
theorem isRestrictedTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsRestrictedTMatching G t M ↔ IsCoveringCoTMatching G t (G.edgeFinset \ M) :=
  PaperLib.SimpleGraph.isRestrictedTMatching_iff_compl t hM

/-- Compatibility forwarding lemma for `PaperLib.SimpleGraph.isCoveringCoTMatching_iff_compl`. -/
theorem isCoveringCoTMatching_iff_compl {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    (t : ℕ) {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) :
    IsCoveringCoTMatching G t M ↔ IsRestrictedTMatching G t (G.edgeFinset \ M) :=
  PaperLib.SimpleGraph.isCoveringCoTMatching_iff_compl t hM

/-- Compatibility forwarding lemma for
`PaperLib.SimpleGraph.isRestrictedTMatching_iff_isPartiteFreeTMatching_and`. -/
theorem isRestrictedTMatching_iff_isPartiteFreeTMatching_and {G : SimpleGraph V} [DecidableEq V]
    {t : ℕ} (ht : 1 ≤ t) (M : Finset (Sym2 V)) :
    IsRestrictedTMatching G t M ↔
      IsPartiteFreeTMatching G (t + 1) 1 t M ∧ IsPartiteFreeTMatching G 2 t t M :=
  PaperLib.SimpleGraph.isRestrictedTMatching_iff_isPartiteFreeTMatching_and ht M

/-- Compatibility forwarding lemma for
`PaperLib.SimpleGraph.isCoveringCoTMatching_iff_isPartiteCoveringCoTMatching_and`. -/
theorem isCoveringCoTMatching_iff_isPartiteCoveringCoTMatching_and {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableEq V] {t : ℕ} (ht : 1 ≤ t) (M : Finset (Sym2 V)) :
    IsCoveringCoTMatching G t M ↔
      IsPartiteCoveringCoTMatching G (t + 1) 1 t M ∧
        IsPartiteCoveringCoTMatching G 2 t t M :=
  PaperLib.SimpleGraph.isCoveringCoTMatching_iff_isPartiteCoveringCoTMatching_and ht M

end ForwardLemmas

end SimpleGraph

namespace Graph

/-- Compatibility alias for `PaperLib.Graph.edgeIncCard`. -/
noncomputable abbrev edgeIncCard := @PaperLib.Graph.edgeIncCard

/-- Compatibility alias for `PaperLib.Graph.IsIntervalMatching`. -/
abbrev IsIntervalMatching := @PaperLib.Graph.IsIntervalMatching

/-- Compatibility alias for `PaperLib.Graph.edgeWeightSum`. -/
abbrev edgeWeightSum := @PaperLib.Graph.edgeWeightSum

/-- Compatibility alias for `PaperLib.Graph.auxCapGraph`. -/
abbrev auxCapGraph := @PaperLib.Graph.auxCapGraph

/-- Compatibility alias for `PaperLib.Graph.auxCapLower`. -/
abbrev auxCapLower := @PaperLib.Graph.auxCapLower

/-- Compatibility alias for `PaperLib.Graph.auxCapUpper`. -/
abbrev auxCapUpper := @PaperLib.Graph.auxCapUpper

export PaperLib.Graph (
  isIntervalMatching_mono_bounds isIntervalMatching_zero_empty
  forall_le_of_exists_isIntervalMatching isIntervalMatching_univ_iff
  exists_isIntervalMatching_iff_forall_le_of_card_le finite_isIntervalMatching
  exists_minWeight_isIntervalMatching
  exists_maxWeight_isIntervalMatching exists_minCard_isIntervalMatching
  exists_maxCard_isIntervalMatching minIntervalMatchingCard maxIntervalMatchingCard
  minIntervalMatchingCard_def maxIntervalMatchingCard_def
  minIntervalMatchingCard_eq_card_iff maxIntervalMatchingCard_eq_card_iff
  exists_isIntervalMatching_card_eq_min exists_isIntervalMatching_card_eq_max
  exists_minCard_isIntervalMatching_degree_le vertexSet_auxCapGraph edgeSet_auxCapGraph
  auxCapGraph_isLink_inl auxCapGraph_isLink_inr auxCapGraph_inc_inl_inl
  auxCapGraph_inc_inl_inr auxCapGraph_inc_inr_inl auxCapGraph_inc_inr_inr
  exists_isIntervalMatching_auxCapGraph_iff exists_maxCard_isIntervalMatching_auxCapGraph
  exists_minCard_isIntervalMatching_of_auxCapGraph minCard_intervalMatching_eq_maxCard
  minIntervalMatchingCard_eq_sub_maxCard exists_minCard_and_maxCard_auxCapGraph
  toSimpleGraphEdgeFinset ofSimpleGraphEdgeFinset
  toSimpleGraphEdgeFinset_ofSimpleGraphEdgeFinset edgeIncCard_ofSimpleGraph
  edgeWeightSum_ofSimpleGraph isIntervalMatching_ofSimpleGraph_iff
  exists_minCard_isIntervalMatching_degree_le_ofSimpleGraph)

section ForwardLemmas

open scoped Graph

variable {α β : Type*} {G : Graph α β}

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_def`. -/
theorem edgeIncCard_def (G : Graph α β) (M : Finset E(G)) (v : V(G))
    [DecidablePred fun e : E(G) ↦ G.Inc e.1 v.1] :
    edgeIncCard G M v = (M.filter fun e ↦ G.Inc e.1 v.1).card :=
  PaperLib.Graph.edgeIncCard_def G M v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_empty`. -/
@[simp]
theorem edgeIncCard_empty (G : Graph α β) (v : V(G)) : edgeIncCard G ∅ v = 0 :=
  PaperLib.Graph.edgeIncCard_empty G v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_singleton`. -/
@[simp]
theorem edgeIncCard_singleton (G : Graph α β) (e : E(G)) (v : V(G))
    [Decidable (G.Inc e.1 v.1)] :
    edgeIncCard G {e} v = if G.Inc e.1 v.1 then 1 else 0 :=
  PaperLib.Graph.edgeIncCard_singleton G e v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_singleton_of_isLink`. -/
theorem edgeIncCard_singleton_of_isLink [DecidableEq V(G)] [G.Loopless] {e : E(G)}
    {u w : V(G)} (hlink : G.IsLink e.1 u.1 w.1) (v : V(G)) :
    edgeIncCard G {e} v = (if v = u then 1 else 0) + (if v = w then 1 else 0) :=
  PaperLib.Graph.edgeIncCard_singleton_of_isLink hlink v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_insert_of_notMem`. -/
theorem edgeIncCard_insert_of_notMem [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∉ M) (v : V(G)) [Decidable (G.Inc e.1 v.1)] :
    edgeIncCard G (insert e M) v = edgeIncCard G M v + if G.Inc e.1 v.1 then 1 else 0 :=
  PaperLib.Graph.edgeIncCard_insert_of_notMem he v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_insert_of_notMem_of_inc`. -/
theorem edgeIncCard_insert_of_notMem_of_inc [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∉ M) {v : V(G)} (hv : G.Inc e.1 v.1) :
    edgeIncCard G (insert e M) v = edgeIncCard G M v + 1 :=
  PaperLib.Graph.edgeIncCard_insert_of_notMem_of_inc he hv

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_insert_of_notMem_of_not_inc`. -/
theorem edgeIncCard_insert_of_notMem_of_not_inc [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∉ M) {v : V(G)} (hv : ¬ G.Inc e.1 v.1) :
    edgeIncCard G (insert e M) v = edgeIncCard G M v :=
  PaperLib.Graph.edgeIncCard_insert_of_notMem_of_not_inc he hv

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_erase_of_mem`. -/
theorem edgeIncCard_erase_of_mem [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∈ M) (v : V(G)) [Decidable (G.Inc e.1 v.1)] :
    edgeIncCard G (M.erase e) v = edgeIncCard G M v - if G.Inc e.1 v.1 then 1 else 0 :=
  PaperLib.Graph.edgeIncCard_erase_of_mem he v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_erase_of_mem_of_inc`. -/
theorem edgeIncCard_erase_of_mem_of_inc [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∈ M) {v : V(G)} (hv : G.Inc e.1 v.1) :
    edgeIncCard G (M.erase e) v + 1 = edgeIncCard G M v :=
  PaperLib.Graph.edgeIncCard_erase_of_mem_of_inc he hv

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_erase_of_mem_of_not_inc`. -/
theorem edgeIncCard_erase_of_mem_of_not_inc [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∈ M) {v : V(G)} (hv : ¬ G.Inc e.1 v.1) :
    edgeIncCard G (M.erase e) v = edgeIncCard G M v :=
  PaperLib.Graph.edgeIncCard_erase_of_mem_of_not_inc he hv

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_union_of_disjoint`. -/
theorem edgeIncCard_union_of_disjoint [DecidableEq E(G)] {M N : Finset E(G)}
    (hMN : Disjoint M N) (v : V(G)) :
    edgeIncCard G (M ∪ N) v = edgeIncCard G M v + edgeIncCard G N v :=
  PaperLib.Graph.edgeIncCard_union_of_disjoint hMN v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_sdiff_add_of_subset`. -/
theorem edgeIncCard_sdiff_add_of_subset [DecidableEq E(G)] {M N : Finset E(G)}
    (hNM : N ⊆ M) (v : V(G)) :
    edgeIncCard G (M \ N) v + edgeIncCard G N v = edgeIncCard G M v :=
  PaperLib.Graph.edgeIncCard_sdiff_add_of_subset hNM v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_sdiff_of_subset`. -/
theorem edgeIncCard_sdiff_of_subset [DecidableEq E(G)] {M N : Finset E(G)}
    (hNM : N ⊆ M) (v : V(G)) :
    edgeIncCard G (M \ N) v = edgeIncCard G M v - edgeIncCard G N v :=
  PaperLib.Graph.edgeIncCard_sdiff_of_subset hNM v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_mono`. -/
theorem edgeIncCard_mono {M N : Finset E(G)} (hMN : M ⊆ N) (v : V(G)) :
    edgeIncCard G M v ≤ edgeIncCard G N v :=
  PaperLib.Graph.edgeIncCard_mono hMN v

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_eq_of_subset_of_forall`. -/
theorem edgeIncCard_eq_of_subset_of_forall {M N : Finset E(G)} (hNM : N ⊆ M)
    {v : V(G)} (hinc : ∀ e ∈ M, G.Inc e.1 v.1 → e ∈ N) :
    edgeIncCard G M v = edgeIncCard G N v :=
  PaperLib.Graph.edgeIncCard_eq_of_subset_of_forall hNM hinc

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeIncCard_le_card`. -/
theorem edgeIncCard_le_card (G : Graph α β) (M : Finset E(G)) (v : V(G)) :
    edgeIncCard G M v ≤ M.card :=
  PaperLib.Graph.edgeIncCard_le_card G M v

/-- Compatibility forwarding lemma for
`PaperLib.Graph.edgeIncCard_univ_eq_card_incidentEdges`. -/
@[simp]
theorem edgeIncCard_univ_eq_card_incidentEdges (G : Graph α β) [Fintype G.edgeSet] (v : V(G)) :
    edgeIncCard G Finset.univ v = (G.incidentEdges {v}).card :=
  PaperLib.Graph.edgeIncCard_univ_eq_card_incidentEdges G v

/-- Compatibility forwarding lemma for `PaperLib.Graph.sum_edgeIncCard_eq_two_mul_card`. -/
theorem sum_edgeIncCard_eq_two_mul_card [Fintype V(G)] [G.Loopless] (M : Finset E(G)) :
    ∑ v : V(G), edgeIncCard G M v = 2 * M.card :=
  PaperLib.Graph.sum_edgeIncCard_eq_two_mul_card M

/-- Compatibility forwarding lemma for `PaperLib.Graph.isIntervalMatching_def`. -/
theorem isIntervalMatching_def (G : Graph α β) (l b : V(G) → ℕ) (M : Finset E(G)) :
    IsIntervalMatching G l b M ↔
      ∀ v : V(G), l v ≤ edgeIncCard G M v ∧ edgeIncCard G M v ≤ b v :=
  PaperLib.Graph.isIntervalMatching_def G l b M

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeWeightSum_def`. -/
theorem edgeWeightSum_def (G : Graph α β) (w : E(G) → ℝ) (M : Finset E(G)) :
    edgeWeightSum G w M = ∑ e ∈ M, w e :=
  PaperLib.Graph.edgeWeightSum_def G w M

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeWeightSum_empty`. -/
@[simp]
theorem edgeWeightSum_empty (G : Graph α β) (w : E(G) → ℝ) : edgeWeightSum G w ∅ = 0 :=
  PaperLib.Graph.edgeWeightSum_empty G w

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeWeightSum_singleton`. -/
@[simp]
theorem edgeWeightSum_singleton (G : Graph α β) (w : E(G) → ℝ) (e : E(G)) :
    edgeWeightSum G w {e} = w e :=
  PaperLib.Graph.edgeWeightSum_singleton G w e

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeWeightSum_insert_of_notMem`. -/
theorem edgeWeightSum_insert_of_notMem [DecidableEq E(G)] (w : E(G) → ℝ)
    {M : Finset E(G)} {e : E(G)} (he : e ∉ M) :
    edgeWeightSum G w (insert e M) = w e + edgeWeightSum G w M :=
  PaperLib.Graph.edgeWeightSum_insert_of_notMem w he

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeWeightSum_erase_of_mem`. -/
theorem edgeWeightSum_erase_of_mem [DecidableEq E(G)] (w : E(G) → ℝ)
    {M : Finset E(G)} {e : E(G)} (he : e ∈ M) :
    edgeWeightSum G w (M.erase e) = edgeWeightSum G w M - w e :=
  PaperLib.Graph.edgeWeightSum_erase_of_mem w he

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeWeightSum_union_of_disjoint`. -/
theorem edgeWeightSum_union_of_disjoint [DecidableEq E(G)] (w : E(G) → ℝ)
    {M N : Finset E(G)} (hMN : Disjoint M N) :
    edgeWeightSum G w (M ∪ N) = edgeWeightSum G w M + edgeWeightSum G w N :=
  PaperLib.Graph.edgeWeightSum_union_of_disjoint w hMN

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeWeightSum_sdiff_of_subset`. -/
theorem edgeWeightSum_sdiff_of_subset [DecidableEq E(G)] (w : E(G) → ℝ)
    {M N : Finset E(G)} (hNM : N ⊆ M) :
    edgeWeightSum G w (M \ N) = edgeWeightSum G w M - edgeWeightSum G w N :=
  PaperLib.Graph.edgeWeightSum_sdiff_of_subset w hNM

/-- Compatibility forwarding lemma for `PaperLib.Graph.edgeWeightSum_const_one`. -/
theorem edgeWeightSum_const_one (G : Graph α β) (M : Finset E(G)) :
    edgeWeightSum G (fun _ ↦ 1) M = (M.card : ℝ) :=
  PaperLib.Graph.edgeWeightSum_const_one G M

/-- Compatibility forwarding lemma for `PaperLib.Graph.auxCapLower_inl`. -/
@[simp]
theorem auxCapLower_inl (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    auxCapLower G l b ⟨.inl v, Set.mem_univ _⟩ = b v :=
  PaperLib.Graph.auxCapLower_inl G l b v

/-- Compatibility forwarding lemma for `PaperLib.Graph.auxCapLower_inr`. -/
@[simp]
theorem auxCapLower_inr (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    auxCapLower G l b ⟨.inr v, Set.mem_univ _⟩ = 0 :=
  PaperLib.Graph.auxCapLower_inr G l b v

/-- Compatibility forwarding lemma for `PaperLib.Graph.auxCapUpper_inl`. -/
@[simp]
theorem auxCapUpper_inl (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    auxCapUpper G l b ⟨.inl v, Set.mem_univ _⟩ = b v :=
  PaperLib.Graph.auxCapUpper_inl G l b v

/-- Compatibility forwarding lemma for `PaperLib.Graph.auxCapUpper_inr`. -/
@[simp]
theorem auxCapUpper_inr (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    auxCapUpper G l b ⟨.inr v, Set.mem_univ _⟩ = b v - l v :=
  PaperLib.Graph.auxCapUpper_inr G l b v

end ForwardLemmas

namespace IsBipartition
export PaperLib.Graph.IsBipartition (auxCapGraph)
end IsBipartition

end Graph

namespace Papers.arxiv_2405_00429

/-- Exposed smart constructor for `SimpleGraph.EquipartiteSubgraph` matching
`PaperLib.SimpleGraph.EquipartiteSubgraph.ofAdj`. -/
def mkEquipartiteSubgraph {V : Type*} {G : SimpleGraph V} {p q : ℕ}
    (classes : Finset (Finset V)) (two_le : 2 ≤ p) (one_le : 1 ≤ q)
    (card_classes : classes.card = p) (card_mem : ∀ c ∈ classes, c.card = q)
    (adj_of_ne : ∀ c₁ ∈ classes, ∀ c₂ ∈ classes, c₁ ≠ c₂ → ∀ u ∈ c₁, ∀ v ∈ c₂, G.Adj u v) :
    G.EquipartiteSubgraph p q where
  classes := classes
  two_le := two_le
  one_le := one_le
  card_classes := card_classes
  card_mem := card_mem
  pairwiseDisjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    G.loopless.irrefl v (adj_of_ne c₁ hc₁ c₂ hc₂ hne v hv₁ v hv₂)
  adj_of_ne := adj_of_ne

/-- Two equipartite subgraphs (possibly in different ambient graphs) with the same `classes`
have the same `verts`. -/
theorem eq_verts_of_classes_eq {V : Type*} {G₁ G₂ : SimpleGraph V} {p q : ℕ}
    {H₁ : G₁.EquipartiteSubgraph p q} {H₂ : G₂.EquipartiteSubgraph p q}
    (h : H₁.classes = H₂.classes) : H₁.verts = H₂.verts := by
  ext v; simp [PaperLib.SimpleGraph.EquipartiteSubgraph.mem_verts, h]

/-- Two equipartite subgraphs (possibly in different ambient graphs) with the same `classes`
have the same `edges`. -/
theorem eq_edges_of_classes_eq {V : Type*} [DecidableEq V] {G₁ G₂ : SimpleGraph V} {p q : ℕ}
    {H₁ : G₁.EquipartiteSubgraph p q} {H₂ : G₂.EquipartiteSubgraph p q}
    (h : H₁.classes = H₂.classes) : H₁.edges = H₂.edges := by
  ext e; simp [PaperLib.SimpleGraph.EquipartiteSubgraph.mem_edges, h]

end Papers.arxiv_2405_00429

