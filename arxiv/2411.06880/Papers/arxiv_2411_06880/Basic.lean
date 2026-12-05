module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme Ramos, Diogo Poças, Sérgio
   Pequito, "Distributed Graph Augmentation Protocols to Achieve Strong Connectivity in
   Multi-Agent Networks", arXiv:2411.06880v1, https://arxiv.org/abs/2411.06880v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Augmentation

/-!
# Minimum Cardinality Digraph Augmentation: Problem Formulation, Tight Edges, and Network Model

This module formalizes Section 2 and the foundational definitions and structural results of
Section 3 of Ramos, Poças, and Pequito, *"Distributed Graph Augmentation Protocols to Achieve
Strong Connectivity in Multi-Agent Networks"* (`arXiv:2411.06880v1`), in Lean with standard Lean
axioms, building on `PaperLib.Combinatorics.Digraph.Augmentation`:

1. **Minimum Cardinality Digraph Augmentation Problem (MCDAP) and Eswaran–Tarjan characterization**:
   `isMCDAPSolution`, `lemma_s_t` establishing `G.augmentationNumber = E'.card` for any optimal
   augmenting arc set `E'`, and `exists_mcdap_solution` producing a disjoint, loopless optimal
   augmenting arc set.
2. **Tight edges, single-edge reduction, and tight sets**:
   `isTightEdge` and `prop_tight`
   (`(G.insertArc t s).augmentationNumber = G.augmentationNumber - 1`);
   `isTightSet`, the concrete `Fin 6` witness `prop_tight_set_counterexample` refuting simultaneous
   tight-set reduction, and the sequential repair `prop_tight_set_repaired` for
   `Digraph.IsSequentialTightList`.
3. **Neighborhoods, SCC cut classification, and condensation DAG**:
   finite neighbor sets `inNeighborsFinset` and `outNeighborsFinset`, cut edge sets `outCutEdges`
   ($\mathcal{O}_{\mathcal{S}}$) and `inCutEdges` ($\mathcal{I}_{\mathcal{S}}$) characterizing the
   four-way SCC partition (`isStrictSource_iff_cutEdges`, `isStrictSink_iff_cutEdges`,
   `isMixed_iff_cutEdges`, `isIsolated_iff_cutEdges`), and the acyclic condensation digraph `sccDAG`
   with `sccDAG_isAcyclic`, `sccDAG_adj_iff`, and `sccDAG_reachable_iff`.
4. **Multi-agent network carrier and running example**:
   `DistributedNetwork` bundling a finite weakly connected digraph over linearly ordered unique
   agent IDs with decidable neighborhoods, `agentIdMin` selecting the lowest-ID representative of
   a nonempty vertex set, and the 6-vertex running example `runningNetwork : DistributedNetwork
   (Fin 6)`.

## Main declarations

- `Papers.arxiv_2411_06880.isMCDAPSolution`, `Papers.arxiv_2411_06880.lemma_s_t`,
  `Papers.arxiv_2411_06880.exists_mcdap_solution`
- `Papers.arxiv_2411_06880.isTightEdge`, `Papers.arxiv_2411_06880.prop_tight`,
  `Papers.arxiv_2411_06880.isTightSet`,
  `Papers.arxiv_2411_06880.prop_tight_set_counterexample`,
  `Papers.arxiv_2411_06880.prop_tight_set_repaired`
- `Papers.arxiv_2411_06880.inNeighborsFinset`, `Papers.arxiv_2411_06880.outNeighborsFinset`,
  `Papers.arxiv_2411_06880.outCutEdges`, `Papers.arxiv_2411_06880.inCutEdges`,
  `Papers.arxiv_2411_06880.outCutEdges_eq_empty_iff_isSink`,
  `Papers.arxiv_2411_06880.inCutEdges_eq_empty_iff_isSource`,
  `Papers.arxiv_2411_06880.isStrictSource_iff_cutEdges`,
  `Papers.arxiv_2411_06880.isStrictSink_iff_cutEdges`,
  `Papers.arxiv_2411_06880.isMixed_iff_cutEdges`,
  `Papers.arxiv_2411_06880.isIsolated_iff_cutEdges`
- `Papers.arxiv_2411_06880.sccDAG`, `Papers.arxiv_2411_06880.sccDAG_isAcyclic`,
  `Papers.arxiv_2411_06880.sccDAG_adj_iff`, `Papers.arxiv_2411_06880.sccDAG_reachable_iff`
- `Papers.arxiv_2411_06880.DistributedNetwork`, `Papers.arxiv_2411_06880.runningGraph`,
  `Papers.arxiv_2411_06880.runningNetwork`, `Papers.arxiv_2411_06880.agentIdMin`,
  `Papers.arxiv_2411_06880.agentIdMin_mem`, `Papers.arxiv_2411_06880.agentIdMin_le`

## Source correspondence

- `root.tex`:
  - Section 2, MCDAP problem statement: `isMCDAPSolution`, `exists_mcdap_solution`.
  - Section 2, Assumptions 1–4: `DistributedNetwork`, `agentIdMin`, `agentIdMin_mem`,
    `agentIdMin_le`.
  - Section 3, neighborhoods and cut sets (lines 474–478): `inNeighborsFinset`,
    `outNeighborsFinset`, `outCutEdges` ($\mathcal{O}_{\mathcal{S}}$), `inCutEdges`
    ($\mathcal{I}_{\mathcal{S}}$), `outCutEdges_eq_empty_iff_isSink`,
    `inCutEdges_eq_empty_iff_isSource`, `isStrictSource_iff_cutEdges`,
    `isStrictSink_iff_cutEdges`, `isMixed_iff_cutEdges`, `isIsolated_iff_cutEdges`.
  - Section 3, Lemma 1: `lemma_s_t`.
  - Section 3, tight edges and Proposition 1: `isTightEdge`, `prop_tight`.
  - Section 3, tight sets and Proposition 2: `isTightSet`, `prop_tight_set_counterexample`,
    `prop_tight_set_repaired` (see `README.md#formalization-notes`).
  - Section 3, condensation DAG (lines 677–679) and Running Example (Figure 1): `sccDAG`,
    `sccDAG_isAcyclic`, `sccDAG_adj_iff`, `sccDAG_reachable_iff`, `runningGraph`, `runningNetwork`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_06880

section MCDAP
variable {V : Type*}

/-- A finite arc set `E'` is a solution to the minimum cardinality digraph augmentation problem for
a digraph `G` if `(G ⊔ Digraph.ofArcSet E')` is strongly connected and `E'` minimizes cardinality
among all finite augmenting arc sets. -/
def isMCDAPSolution (G : Digraph V) (E' : Finset (V × V)) : Prop :=
  G.IsMinAugmentation E'

/-- Definitional unfolding of `isMCDAPSolution`. -/
lemma isMCDAPSolution_def (G : Digraph V) (E' : Finset (V × V)) :
    isMCDAPSolution G E' = G.IsMinAugmentation E' := rfl

/-- Characterization of `isMCDAPSolution`. -/
@[grind =] theorem isMCDAPSolution_iff {G : Digraph V} {E' : Finset (V × V)} :
    isMCDAPSolution G E' ↔ G.IsMinAugmentation E' := .rfl

/-- Every minimum cardinality augmenting arc set for a finite weakly connected digraph `G` has
cardinality equal to `G.augmentationNumber`. -/
theorem lemma_s_t [Finite V] {G : Digraph V} (hW : G.IsWeaklyConnected) {E' : Finset (V × V)}
    (hsol : isMCDAPSolution G E') : G.augmentationNumber = E'.card :=
  ((Digraph.isMinAugmentation_iff_card_eq_augmentationNumber hW E').mp hsol).2.symm

/-- Every finite weakly connected digraph admits a minimum cardinality augmenting arc set that is
disjoint from existing arcs, loopless, and has cardinality `G.augmentationNumber`. -/
theorem exists_mcdap_solution [Finite V] {G : Digraph V} (hW : G.IsWeaklyConnected) :
    ∃ E' : Finset (V × V),
      Disjoint (E' : Set (V × V)) G.arcSet ∧
      (∀ e ∈ E', e.1 ≠ e.2) ∧
      isMCDAPSolution G E' ∧
      E'.card = G.augmentationNumber := by
  obtain ⟨E', hdisj, hne, haug, hcard⟩ := hW.exists_isAugmentingArcSet_card_eq
  refine ⟨E', hdisj, hne, ?_, hcard⟩
  exact (Digraph.isMinAugmentation_iff_card_eq_augmentationNumber hW E').mpr ⟨haug, hcard⟩

end MCDAP

section TightEdgesAndSets
variable {V : Type*}

/-- An ordered pair `(t, s)` is a tight edge for `G` if `(t, s)` is absent from `G`, `s` lies in
a strict source SCC, `t` lies in a strict sink SCC, `t` is reachable from another strict source
SCC whenever there are multiple strict sources, and another strict sink SCC is reachable from `s`
whenever there are multiple strict sinks. -/
def isTightEdge (G : Digraph V) (t s : V) : Prop := G.IsTightArc t s

/-- Definitional unfolding of `isTightEdge`. -/
lemma isTightEdge_def (G : Digraph V) (t s : V) :
    isTightEdge G t s = G.IsTightArc t s := rfl

/-- Characterization of `isTightEdge`. -/
@[grind =] theorem isTightEdge_iff {G : Digraph V} {t s : V} :
    isTightEdge G t s ↔ G.IsTightArc t s := .rfl

/-- Inserting a single tight edge `(t, s)` into a finite weakly connected digraph `G` reduces
`G.augmentationNumber` by exactly `1`. -/
theorem prop_tight [Finite V] {G : Digraph V} (hW : G.IsWeaklyConnected) {t s : V}
    (ht : isTightEdge G t s) :
    (G.insertArc t s).augmentationNumber = G.augmentationNumber - 1 :=
  ht.augmentationNumber_insertArc hW

/-- A finite set `T` of ordered pairs is a simultaneous tight set for `G` if every edge in `T` is
tight for `G`, each edge joins distinct SCCs, and distinct edges in `T` have endpoints in pairwise
distinct SCCs of `G`. -/
def isTightSet (G : Digraph V) (T : Finset (V × V)) : Prop := G.IsSimultaneousTightSet T

/-- Definitional unfolding of `isTightSet`. -/
lemma isTightSet_def (G : Digraph V) (T : Finset (V × V)) :
    isTightSet G T = G.IsSimultaneousTightSet T := rfl

/-- Characterization of `isTightSet`. -/
@[grind =] theorem isTightSet_iff {G : Digraph V} {T : Finset (V × V)} :
    isTightSet G T ↔ G.IsSimultaneousTightSet T := .rfl

/-- Concrete 6-vertex witness showing that simultaneously inserting a tight set `T` of cardinality
`2` into a weakly connected digraph `G` with `G.augmentationNumber = 3` need not reduce the
augmentation number by `T.card`. -/
theorem prop_tight_set_counterexample :
    ∃ (G : Digraph (Fin 6)) (T : Finset (Fin 6 × Fin 6)),
      G.IsWeaklyConnected ∧ isTightSet G T ∧ T.card = 2 ∧
        G.augmentationNumber = 3 ∧
        (G ⊔ Digraph.ofArcSet (T : Set (Fin 6 × Fin 6))).augmentationNumber = 2 ∧
        (G ⊔ Digraph.ofArcSet (T : Set (Fin 6 × Fin 6))).augmentationNumber ≠
          G.augmentationNumber - T.card := by
  obtain ⟨G, T, hW, hT, hcard, haug, haug'⟩ :=
    Digraph.exists_fin_six_isSimultaneousTightSet_augmentationNumber_ne
  refine ⟨G, T, hW, hT, hcard, haug, haug', ?_⟩
  omega

/-- Sequential repair of tight-set reduction: inserting a sequentially tight list `L` edge-by-edge
into a finite weakly connected digraph `G` lowers `augmentationNumber` by `L.length`, with
`L.length ≤ G.augmentationNumber`. -/
theorem prop_tight_set_repaired [Finite V] {G : Digraph V} (hW : G.IsWeaklyConnected)
    {L : List (V × V)} (hL : G.IsSequentialTightList L) :
    (L.foldl (fun H e ↦ H.insertArc e.1 e.2) G).augmentationNumber =
        G.augmentationNumber - L.length ∧
      L.length ≤ G.augmentationNumber :=
  hL.augmentationNumber_foldl_insertArc hW

end TightEdgesAndSets

section NeighborhoodsAndCutClassification
variable {V : Type*}

/-- The finite set of in-neighbors `{u | G.Adj u v}` of a vertex `v` in a finite digraph `G`. -/
noncomputable def inNeighborsFinset [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ G.Adj u v

/-- Coercion characterization of `inNeighborsFinset`. -/
lemma inNeighborsFinset_def [Fintype V] (G : Digraph V) (v : V) :
    (inNeighborsFinset G v : Set V) = G.inNeighborSet v := by
  classical ext u; simp [inNeighborsFinset]

/-- Membership characterization for `inNeighborsFinset`. -/
@[simp, grind =] theorem mem_inNeighborsFinset_iff [Fintype V] {G : Digraph V} {u v : V} :
    u ∈ inNeighborsFinset G v ↔ G.Adj u v := by
  classical simp [inNeighborsFinset]

/-- The cardinality of `inNeighborsFinset G v` equals `G.inDegree v`. -/
theorem card_inNeighborsFinset [Fintype V] (G : Digraph V) (v : V) :
    (inNeighborsFinset G v).card = G.inDegree v := by
  rw [G.inDegree_eq_ncard, ← inNeighborsFinset_def, Set.ncard_coe_finset]

/-- The finite set of out-neighbors `{v | G.Adj u v}` of a vertex `u` in a finite digraph `G`. -/
noncomputable def outNeighborsFinset [Fintype V] (G : Digraph V) (u : V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.Adj u v

/-- Coercion characterization of `outNeighborsFinset`. -/
lemma outNeighborsFinset_def [Fintype V] (G : Digraph V) (u : V) :
    (outNeighborsFinset G u : Set V) = G.outNeighborSet u := by
  classical ext v; simp [outNeighborsFinset]

/-- Membership characterization for `outNeighborsFinset`. -/
@[simp, grind =] theorem mem_outNeighborsFinset_iff [Fintype V] {G : Digraph V} {u v : V} :
    v ∈ outNeighborsFinset G u ↔ G.Adj u v := by
  classical simp [outNeighborsFinset]

/-- The cardinality of `outNeighborsFinset G u` equals `G.outDegree u`. -/
theorem card_outNeighborsFinset [Fintype V] (G : Digraph V) (u : V) :
    (outNeighborsFinset G u).card = G.outDegree u := by
  rw [G.outDegree_eq_ncard, ← outNeighborsFinset_def, Set.ncard_coe_finset]

/-- The finite set of directed arcs of `G` starting in `S.carrier` and ending outside
`S.carrier`. -/
noncomputable def outCutEdges [Fintype V] (G : Digraph V) (S : G.SCC) : Finset (V × V) := by
  classical exact Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∈ S.carrier ∧
    e.2 ∉ S.carrier

/-- Membership characterization for `outCutEdges`. -/
@[simp, grind =] theorem mem_outCutEdges_iff [Fintype V] {G : Digraph V} {S : G.SCC}
    {e : V × V} :
    e ∈ outCutEdges G S ↔ G.Adj e.1 e.2 ∧ e.1 ∈ S.carrier ∧ e.2 ∉ S.carrier := by
  classical simp [outCutEdges]

/-- The finite set of directed arcs of `G` starting outside `S.carrier` and ending in
`S.carrier`. -/
noncomputable def inCutEdges [Fintype V] (G : Digraph V) (S : G.SCC) : Finset (V × V) := by
  classical exact Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∉ S.carrier ∧
    e.2 ∈ S.carrier

/-- Membership characterization for `inCutEdges`. -/
@[simp, grind =] theorem mem_inCutEdges_iff [Fintype V] {G : Digraph V} {S : G.SCC}
    {e : V × V} :
    e ∈ inCutEdges G S ↔ G.Adj e.1 e.2 ∧ e.1 ∉ S.carrier ∧ e.2 ∈ S.carrier := by
  classical simp [inCutEdges]

/-- An SCC `S` has no outgoing cut arcs if and only if `S` is a sink SCC. -/
theorem outCutEdges_eq_empty_iff_isSink [Fintype V] {G : Digraph V} {S : G.SCC} :
    outCutEdges G S = ∅ ↔ S.IsSink := by
  rw [Finset.eq_empty_iff_forall_notMem, Digraph.SCC.isSink_iff_forall_adj]
  constructor
  · intro h u hu v huv
    by_contra hv
    exact h (u, v) (mem_outCutEdges_iff.mpr ⟨huv, hu, hv⟩)
  · intro h e he
    rcases mem_outCutEdges_iff.mp he with ⟨huv, hu, hv⟩
    exact hv (h e.1 hu e.2 huv)

/-- An SCC `S` has no incoming cut arcs if and only if `S` is a source SCC. -/
theorem inCutEdges_eq_empty_iff_isSource [Fintype V] {G : Digraph V} {S : G.SCC} :
    inCutEdges G S = ∅ ↔ S.IsSource := by
  rw [Finset.eq_empty_iff_forall_notMem, Digraph.SCC.isSource_iff_forall_adj]
  constructor
  · intro h v hv u huv
    by_contra hu
    exact h (u, v) (mem_inCutEdges_iff.mpr ⟨huv, hu, hv⟩)
  · intro h e he
    rcases mem_inCutEdges_iff.mp he with ⟨huv, hu, hv⟩
    exact hu (h e.2 hv e.1 huv)

/-- An SCC `S` is a strict source if and only if `outCutEdges G S` is nonempty and
`inCutEdges G S` is empty. -/
theorem isStrictSource_iff_cutEdges [Fintype V] {G : Digraph V} {S : G.SCC} :
    S.IsStrictSource ↔ (outCutEdges G S).Nonempty ∧ inCutEdges G S = ∅ := by
  rw [Digraph.SCC.isStrictSource_iff, Finset.nonempty_iff_ne_empty, ne_eq,
    outCutEdges_eq_empty_iff_isSink, inCutEdges_eq_empty_iff_isSource, and_comm]

/-- An SCC `S` is a strict sink if and only if `outCutEdges G S` is empty and
`inCutEdges G S` is nonempty. -/
theorem isStrictSink_iff_cutEdges [Fintype V] {G : Digraph V} {S : G.SCC} :
    S.IsStrictSink ↔ outCutEdges G S = ∅ ∧ (inCutEdges G S).Nonempty := by
  rw [Digraph.SCC.isStrictSink_iff, Finset.nonempty_iff_ne_empty, ne_eq,
    outCutEdges_eq_empty_iff_isSink, inCutEdges_eq_empty_iff_isSource]

/-- An SCC `S` is mixed if and only if both `outCutEdges G S` and `inCutEdges G S` are
nonempty. -/
theorem isMixed_iff_cutEdges [Fintype V] {G : Digraph V} {S : G.SCC} :
    S.IsMixed ↔ (outCutEdges G S).Nonempty ∧ (inCutEdges G S).Nonempty := by
  rw [Digraph.SCC.isMixed_iff, Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty,
    ne_eq, ne_eq, outCutEdges_eq_empty_iff_isSink, inCutEdges_eq_empty_iff_isSource, and_comm]

/-- An SCC `S` is isolated if and only if both `outCutEdges G S` and `inCutEdges G S` are
empty. -/
theorem isIsolated_iff_cutEdges [Fintype V] {G : Digraph V} {S : G.SCC} :
    S.IsIsolated ↔ outCutEdges G S = ∅ ∧ inCutEdges G S = ∅ := by
  rw [Digraph.SCC.isIsolated_iff, outCutEdges_eq_empty_iff_isSink,
    inCutEdges_eq_empty_iff_isSource, and_comm]

end NeighborhoodsAndCutClassification

section CondensationDAG
variable {V : Type*}

/-- The directed acyclic graph (condensation) on the strongly connected components of `G`. -/
def sccDAG (G : Digraph V) : Digraph G.SCC := G.condensation

/-- Definitional unfolding of `sccDAG`. -/
lemma sccDAG_def (G : Digraph V) : sccDAG G = G.condensation := rfl

/-- The condensation digraph `sccDAG G` is acyclic. -/
theorem sccDAG_isAcyclic (G : Digraph V) : (sccDAG G).IsAcyclic :=
  G.isAcyclic_condensation

/-- Adjacency in `sccDAG G` connects distinct SCCs `C₁ ≠ C₂` whenever some directed arc of `G`
runs from a vertex in `C₁` to a vertex in `C₂`. -/
@[simp, grind =] theorem sccDAG_adj_iff {G : Digraph V} {C₁ C₂ : G.SCC} :
    (sccDAG G).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u ∈ C₁.carrier, ∃ v ∈ C₂.carrier, G.Adj u v := by
  rw [sccDAG_def, Digraph.condensation_adj]
  exact ⟨fun ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne, u, hu, v, hv, hadj⟩,
    fun ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne, u, v, hu, hv, hadj⟩⟩

/-- Reachability in `sccDAG G` coincides with the component reachability partial order
`C₁ ≤ C₂`. -/
theorem sccDAG_reachable_iff {G : Digraph V} {C₁ C₂ : G.SCC} :
    ReflTransGen (sccDAG G).Adj C₁ C₂ ↔ C₁ ≤ C₂ :=
  Digraph.reflTransGen_condensation_iff_le

end CondensationDAG

section MultiAgentNetwork

/-- A multi-agent communication network over a finite type `V` of linearly ordered unique agent
identifiers, equipped with a decidable, weakly connected directed communication graph. -/
structure DistributedNetwork (V : Type*) where
  /-- Finiteness of the agent set. -/
  [fintypeV : Fintype V]
  /-- Unique comparable agent identifiers. -/
  [idOrder : LinearOrder V]
  /-- Short-range directed communication graph between agents. -/
  graph : Digraph V
  /-- Decidable adjacency for local communication access. -/
  [decAdj : DecidableRel graph.Adj]
  /-- Weak connectivity of the short-range communication network. -/
  weaklyConnected : graph.IsWeaklyConnected

/-- Every distributed network has a nonempty agent set. -/
theorem DistributedNetwork.nonempty {V : Type*} (N : DistributedNetwork V) : Nonempty V :=
  N.weaklyConnected.nonempty

/-- The representative agent of a nonempty finite set `S` of agents, chosen as the minimum
identifier in `S`. -/
def agentIdMin {V : Type*} [LinearOrder V] (S : Finset V) (hS : S.Nonempty) : V :=
  S.min' hS

/-- The representative `agentIdMin S hS` belongs to `S`. -/
theorem agentIdMin_mem {V : Type*} [LinearOrder V] (S : Finset V) (hS : S.Nonempty) :
    agentIdMin S hS ∈ S :=
  Finset.min'_mem S hS

/-- Every member of `S` has identifier at least `agentIdMin S hS`. -/
theorem agentIdMin_le {V : Type*} [LinearOrder V] (S : Finset V) (hS : S.Nonempty)
    {x : V} (hx : x ∈ S) : agentIdMin S hS ≤ x :=
  Finset.min'_le S x hx

/-- The 6-vertex digraph of the paper's running example (reindexed 0-based on `Fin 6`, matching
agents `1..6` via `i ↦ i - 1`). -/
def runningGraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 0 ∧ v = 5)

/-- Adjacency characterization for `runningGraph`. -/
@[simp, grind =] theorem runningGraph_adj (u v : Fin 6) :
    runningGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 0 ∧ v = 5) := .rfl

/-- Arc-set equality for `runningGraph`. -/
theorem runningGraph_eq_ofArcSet :
    runningGraph =
      Digraph.ofArcSet {(0, 1), (1, 2), (2, 1), (3, 4), (4, 3), (4, 5), (0, 5)} := by
  ext u v
  simp [Digraph.ofArcSet_adj, Prod.mk.injEq]

/-- The running-example digraph `runningGraph` is weakly connected. -/
theorem runningGraph_isWeaklyConnected : runningGraph.IsWeaklyConnected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Fin 6, runningGraph.toSimpleGraphInclusive.Reachable x 0 := by
    have h01 : runningGraph.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, .inl (by simp)⟩
    have h12 : runningGraph.toSimpleGraphInclusive.Adj 1 2 := ⟨by decide, .inl (by simp)⟩
    have h05 : runningGraph.toSimpleGraphInclusive.Adj 0 5 := ⟨by decide, .inl (by simp)⟩
    have h45 : runningGraph.toSimpleGraphInclusive.Adj 4 5 := ⟨by decide, .inl (by simp)⟩
    have h34 : runningGraph.toSimpleGraphInclusive.Adj 3 4 := ⟨by decide, .inl (by simp)⟩
    intro x
    fin_cases x
    · exact .rfl
    · exact h01.reachable.symm
    · exact h12.reachable.symm.trans h01.reachable.symm
    · exact h34.reachable.trans (h45.reachable.trans h05.reachable.symm)
    · exact h45.reachable.trans h05.reachable.symm
    · exact h05.reachable.symm
  exact (h0 u).trans (h0 v).symm

/-- Decidable adjacency instance for `runningGraph`. -/
instance instDecidableRelRunningGraphAdj : DecidableRel runningGraph.Adj := fun u v ↦
  decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 0 ∧ v = 5))
    (runningGraph_adj u v).symm

/-- Non-degenerate instantiation of `DistributedNetwork` on the 6-vertex running example. -/
def runningNetwork : DistributedNetwork (Fin 6) where
  graph := runningGraph
  weaklyConnected := runningGraph_isWeaklyConnected

/-- The underlying digraph of `runningNetwork` is `runningGraph`. -/
@[simp] theorem runningNetwork_graph : runningNetwork.graph = runningGraph := rfl

private lemma runningGraph_scc0 : (runningGraph.toSCC 0).carrier = {0} := by
  have hsrc : runningGraph.IsSource 0 := fun u hu ↦ by
    rw [runningGraph_adj] at hu
    fin_cases u <;> simp at hu
  ext w
  simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hw0, _⟩ ↦ hsrc.eq_of_reflTransGen hw0, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

private lemma runningGraph_scc5 : (runningGraph.toSCC 5).carrier = {5} := by
  have hsink : runningGraph.IsSink 5 := fun w hw ↦ by
    rw [runningGraph_adj] at hw
    fin_cases w <;> simp at hw
  ext w
  simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h5w⟩ ↦ hsink.eq_of_reflTransGen h5w, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩

private lemma runningGraph_scc1 :
    (runningGraph.toSCC 1).carrier = {1, 2} ∧ (runningGraph.toSCC 1).IsSink := by
  refine Digraph.isSink_of_closed_adj ?_ ?_ (v := (1 : Fin 6)) (.inl rfl)
  · intro u hu w hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [.refl, .single (by simp), .single (by simp), .refl]
  · intro u hu w huw
    rcases hu with rfl | rfl <;>
    · rw [runningGraph_adj] at huw
      fin_cases w <;> simp_all [Set.mem_insert_iff]

private lemma runningGraph_scc3 :
    (runningGraph.toSCC 3).carrier = {3, 4} ∧ (runningGraph.toSCC 3).IsSource := by
  have hstrong : ∀ u ∈ ({3, 4} : Set (Fin 6)), ∀ w ∈ ({3, 4} : Set (Fin 6)),
      ReflTransGen runningGraph.Adj u w := by
    intro u hu w hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [.refl, .single (by simp), .single (by simp), .refl]
  have hclosed : ∀ v ∈ ({3, 4} : Set (Fin 6)), ∀ u : Fin 6, runningGraph.Adj u v →
      u ∈ ({3, 4} : Set (Fin 6)) := by
    intro v hv u huv
    rcases hv with rfl | rfl <;>
    · rw [runningGraph_adj] at huv
      fin_cases u <;> simp_all [Set.mem_insert_iff]
  have hcar : (runningGraph.toSCC 3).carrier = {3, 4} := by
    have hrt : ∀ v ∈ ({3, 4} : Set (Fin 6)), ∀ u : Fin 6,
        ReflTransGen runningGraph.Adj u v → u ∈ ({3, 4} : Set (Fin 6)) := by
      intro v hv u huv
      induction huv using ReflTransGen.head_induction_on with
      | refl => exact hv
      | head hxy _ ih => exact hclosed _ ih _ hxy
    ext u
    simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff]
    exact ⟨fun ⟨hu3, _⟩ ↦ hrt 3 (.inl rfl) u hu3,
      fun hu ↦ ⟨hstrong u hu 3 (.inl rfl), hstrong 3 (.inl rfl) u hu⟩⟩
  refine ⟨hcar, Digraph.SCC.isSource_iff_forall_adj.mpr fun v hv u huv ↦ ?_⟩
  rw [hcar] at hv ⊢
  exact hclosed v hv u huv

/-- The four SCCs of `runningNetwork` have lowest-ID representatives `0`, `1`, `3`, and `5`
(corresponding to `{1}`, `{2, 3}`, `{4, 5}`, and `{6}`). -/
theorem runningNetwork_scc_representatives :
    agentIdMin (runningGraph.toSCC 0).finset (runningGraph.toSCC 0).finset_nonempty = 0 ∧
      agentIdMin (runningGraph.toSCC 1).finset (runningGraph.toSCC 1).finset_nonempty = 1 ∧
      agentIdMin (runningGraph.toSCC 3).finset (runningGraph.toSCC 3).finset_nonempty = 3 ∧
      agentIdMin (runningGraph.toSCC 5).finset (runningGraph.toSCC 5).finset_nonempty = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_antisymm (agentIdMin_le _ _ (Digraph.SCC.mem_finset.mpr rfl)) (Fin.zero_le _)
  · refine le_antisymm (agentIdMin_le _ _ (Digraph.SCC.mem_finset.mpr rfl)) ?_
    have hm := agentIdMin_mem (runningGraph.toSCC 1).finset
      (runningGraph.toSCC 1).finset_nonempty
    rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, runningGraph_scc1.1] at hm
    exact hm.elim (fun h ↦ h.ge) fun h ↦ by rw [Set.mem_singleton_iff.mp h]; decide
  · refine le_antisymm (agentIdMin_le _ _ (Digraph.SCC.mem_finset.mpr rfl)) ?_
    have hm := agentIdMin_mem (runningGraph.toSCC 3).finset
      (runningGraph.toSCC 3).finset_nonempty
    rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, runningGraph_scc3.1] at hm
    exact hm.elim (fun h ↦ h.ge) fun h ↦ by rw [Set.mem_singleton_iff.mp h]; decide
  · refine le_antisymm (agentIdMin_le _ _ (Digraph.SCC.mem_finset.mpr rfl)) ?_
    have hm := agentIdMin_mem (runningGraph.toSCC 5).finset
      (runningGraph.toSCC 5).finset_nonempty
    rw [Digraph.SCC.mem_finset, ← Digraph.SCC.mem_carrier, runningGraph_scc5] at hm
    exact (Set.mem_singleton_iff.mp hm).ge

/-- In `runningNetwork`, `{(5, 0), (1, 3)}` (corresponding to `{(6, 1), (2, 4)}` in 1-based
indexing) is a valid MCDAP solution of cardinality `2`. -/
theorem runningNetwork_mcdap_solution :
    isMCDAPSolution runningNetwork.graph {(5, 0), (1, 3)} ∧
      runningNetwork.graph.augmentationNumber = 2 := by
  classical
  let E : Finset (Fin 6 × Fin 6) := {(5, 0), (1, 3)}
  have hE_aug : runningGraph.IsAugmentingArcSet (E : Set (Fin 6 × Fin 6)) := by
    let D' := runningGraph ⊔ Digraph.ofArcSet (E : Set (Fin 6 × Fin 6))
    have h01 : D'.Adj 0 1 := Or.inl (by simp)
    have h12 : D'.Adj 1 2 := Or.inl (by simp)
    have h21 : D'.Adj 2 1 := Or.inl (by simp)
    have h13 : D'.Adj 1 3 := Or.inr (by simp [E])
    have h34 : D'.Adj 3 4 := Or.inl (by simp)
    have h45 : D'.Adj 4 5 := Or.inl (by simp)
    have h50 : D'.Adj 5 0 := Or.inr (by simp [E])
    have hto0 : ∀ x : Fin 6, ReflTransGen D'.Adj x 0 := fun x ↦ by
      fin_cases x
      · exact .refl
      · exact ((ReflTransGen.single h13).tail h34).tail h45 |>.tail h50
      · exact (((ReflTransGen.single h21).tail h13).tail h34).tail h45 |>.tail h50
      · exact ((ReflTransGen.single h34).tail h45).tail h50
      · exact (ReflTransGen.single h45).tail h50
      · exact ReflTransGen.single h50
    have hfrom0 : ∀ y : Fin 6, ReflTransGen D'.Adj 0 y := fun y ↦ by
      fin_cases y
      · exact .refl
      · exact ReflTransGen.single h01
      · exact (ReflTransGen.single h01).tail h12
      · exact (ReflTransGen.single h01).tail h13
      · exact ((ReflTransGen.single h01).tail h13).tail h34
      · exact (((ReflTransGen.single h01).tail h13).tail h34).tail h45
    exact fun u v ↦ (hto0 u).trans (hfrom0 v)
  have hE_card : E.card = 2 := by decide
  have h0_src : (runningGraph.toSCC 0).IsStrictSource := by
    refine ⟨Digraph.SCC.isSource_iff_forall_adj.mpr fun v hv u huv ↦ ?_, fun hsink ↦ ?_⟩
    · rw [runningGraph_scc0, Set.mem_singleton_iff] at hv
      subst hv
      rw [runningGraph_adj] at huv
      fin_cases u <;> simp at huv
    · have h1mem : (1 : Fin 6) ∈ (runningGraph.toSCC 0).carrier :=
        hsink.mem_carrier_of_adj rfl (by simp : runningGraph.Adj 0 1)
      rw [runningGraph_scc0] at h1mem
      simp at h1mem
  have h3_src : (runningGraph.toSCC 3).IsStrictSource := by
    refine ⟨runningGraph_scc3.2, fun hsink ↦ ?_⟩
    have h4mem : (4 : Fin 6) ∈ (runningGraph.toSCC 3).carrier := by
      rw [runningGraph_scc3.1]; exact .inr rfl
    have h5mem : (5 : Fin 6) ∈ (runningGraph.toSCC 3).carrier :=
      hsink.mem_carrier_of_adj h4mem (by simp : runningGraph.Adj 4 5)
    rw [runningGraph_scc3.1] at h5mem
    simp at h5mem
  have hne_03 : runningGraph.toSCC 0 ≠ runningGraph.toSCC 3 := by
    intro h
    have h0mem : (0 : Fin 6) ∈ (runningGraph.toSCC 3).carrier := h
    rw [runningGraph_scc3.1] at h0mem
    simp at h0mem
  let f : Fin 2 → {C : runningGraph.SCC // C.IsStrictSource}
    | 0 => ⟨runningGraph.toSCC 0, h0_src⟩
    | 1 => ⟨runningGraph.toSCC 3, h3_src⟩
  have haug_ge : 2 ≤ runningGraph.augmentationNumber := by
    have hsub_inj : Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne_03 (congrArg Subtype.val hij)).elim
      · exact (hne_03 (congrArg Subtype.val hij).symm).elim
      · rfl
    have hcard_le : 2 ≤ runningGraph.sourceSCCCount := by
      rw [Digraph.sourceSCCCount_def]
      have hfin : Fintype {C : runningGraph.SCC // C.IsStrictSource} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_injective f hsub_inj
    exact hcard_le.trans (le_max_left _ _)
  have haug_le : runningGraph.augmentationNumber ≤ 2 := by
    simpa [hE_card] using hE_aug.augmentationNumber_le_card
  have haug_eq : runningGraph.augmentationNumber = 2 := le_antisymm haug_le haug_ge
  refine ⟨?_, haug_eq⟩
  exact (Digraph.isMinAugmentation_iff_card_eq_augmentationNumber
    runningGraph_isWeaklyConnected E).mpr ⟨hE_aug, hE_card.trans haug_eq.symm⟩

end MultiAgentNetwork

end Papers.arxiv_2411_06880
