module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Kenneth Langedal,
   Christian Schulz, "Accelerating Reductions Using Graph Neural Networks and a New Concurrent
   Local Search for the Maximum Weight Independent Set Problem", arXiv:2412.14198 (v1),
   https://arxiv.org/abs/2412.14198v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WeightedIndepSet

/-!
# Preliminaries and Exact Reduction Lifting for MWIS (`arXiv:2412.14198v1`)

Shared definitions, preliminary characterizations from Sections 1 and 2 of Großmann, Langedal, and
Schulz (`arXiv:2412.14198v1`), and reusable vertex/set inclusion-exclusion lifting lemmas for exact
maximum-weight independent set (MWIS) data reductions on canonical `SimpleGraph` carriers under
standard Lean axioms.

## Main declarations

- **Standing positivity & Section 2 preliminaries**:
  `Papers.arxiv_2412_14198.HasPositiveWeights`,
  `Papers.arxiv_2412_14198.isClique_compl_iff_isIndepSet`,
  `Papers.arxiv_2412_14198.isVertexCover_compl_of_maximal_isIndepSet`.
- **Single-edge addition**:
  `Papers.arxiv_2412_14198.addEdge`,
  `Papers.arxiv_2412_14198.addEdge_adj`,
  `Papers.arxiv_2412_14198.deleteEdges_addEdge_cancel`.
- **Exact vertex & vertex-set exclusion lifting**:
  `Papers.arxiv_2412_14198.liftDeleteVertex`,
  `Papers.arxiv_2412_14198.maxIndepWeight_eq_deleteVertex_of_exists_notMem`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_liftDeleteVertex_of_exists_notMem`,
  `Papers.arxiv_2412_14198.liftDeleteVertices`,
  `Papers.arxiv_2412_14198.maxIndepWeight_eq_deleteVertices_of_exists_disjoint`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_liftDeleteVertices_of_exists_disjoint`.
- **Exact closed-neighborhood inclusion lifting**:
  `Papers.arxiv_2412_14198.reconstructIncludeVertex`,
  `Papers.arxiv_2412_14198.maxIndepWeight_eq_deleteClosedNeighborhood_add_of_exists_mem`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_reconstructIncludeVertex_of_exists_mem`,
  `Papers.arxiv_2412_14198.reconstructIncludeFinset`,
  `Papers.arxiv_2412_14198.maxIndepWeight_eq_deleteSetClosedNeighborhood_add_of_exists_subset`,
  `Papers.arxiv_2412_14198.isMaxWeightIndepSet_reconstructIncludeFinset_of_exists_subset`.

## Source correspondence

- `tex_subfiles/10_introduction.tex` (lines 7–12) and
  `tex_subfiles/20_preliminaries.tex` (lines 5–12): positive vertex
  weights $\omega : V \to \mathbb{R}^+$, neighborhoods $N(v), N[v], N(U), N[U]$, induced subgraphs
  and vertex deletion $G - S, G - v$, free vertices, maximal independent sets, vertex-cover
  complement duality, and cliques in $\overline{G}$.
- `tex_subfiles/41_reduction_rules.tex` (lines 7–9): general
  offset and solution-reconstruction scheme for exact MWIS data reductions.
-/

public section

namespace Papers.arxiv_2412_14198

open SimpleGraph

/-! ### 1. Standing Weight Positivity and Section 2 Preliminaries -/

section Preliminaries

variable {V : Type*}

/-- Standing positivity condition $\omega : V \to \mathbb{R}^+$ (`20_preliminaries.tex`, line 5):
every vertex carries a strictly positive real weight. -/
def HasPositiveWeights (ω : V → ℝ) : Prop :=
  ∀ v : V, 0 < ω v

lemma hasPositiveWeights_def (ω : V → ℝ) :
    HasPositiveWeights ω = (∀ v : V, 0 < ω v) := by
  rfl

@[simp, grind =]
lemma hasPositiveWeights_iff (ω : V → ℝ) :
    HasPositiveWeights ω ↔ ∀ v : V, 0 < ω v := by
  rfl

/-- Strictly positive weights are in particular nonnegative at every vertex. -/
theorem HasPositiveWeights.nonneg {ω : V → ℝ} (hω : HasPositiveWeights ω) (v : V) :
    0 ≤ ω v :=
  (hω v).le

/-- Cliques in the complement graph $\overline{G}$ coincide with independent sets in $G$
(`20_preliminaries.tex`, line 11). -/
theorem isClique_compl_iff_isIndepSet (G : SimpleGraph V) (S : Set V) :
    Gᶜ.IsClique S ↔ G.IsIndepSet S := by
  constructor
  · intro h a ha b hb hab hadj
    exact (h ha hb hab).2 hadj
  · intro h a ha b hb hab
    exact ⟨hab, h ha hb hab⟩

/-- The complement of an inclusion-maximal independent set is a vertex cover
(`20_preliminaries.tex`, line 10). -/
theorem isVertexCover_compl_of_maximal_isIndepSet {G : SimpleGraph V} {I : Set V}
    (hI : Maximal G.IsIndepSet I) : G.IsVertexCover Iᶜ :=
  G.isVertexCover_compl.mpr hI.prop

/-- Two vertices having the same open neighborhood in a simple graph cannot be adjacent. -/
theorem not_adj_of_neighborSet_eq {G : SimpleGraph V} {u v : V}
    (hN : G.neighborSet u = G.neighborSet v) : ¬ G.Adj u v := by
  intro hadj
  have hv : v ∈ G.neighborSet u := hadj
  rw [hN] at hv
  exact G.loopless.irrefl v hv

end Preliminaries

/-! ### 2. Single-Edge Addition Surgery -/

section EdgeAddition

variable {V : Type*}

/-- Adds an undirected edge between `u` and `v` in `G` (no-op if `u = v` since `fromEdgeSet`
strips self-loops). -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ fromEdgeSet {s(u, v)}

lemma addEdge_def (G : SimpleGraph V) (u v : V) :
    addEdge G u v = G ⊔ fromEdgeSet {s(u, v)} := by
  rfl

@[simp]
lemma addEdge_adj (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (x y : V) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [addEdge_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine or_congr_right ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact huv
  · exact huv.symm

/-- Decidability of adjacency in `addEdge G u v`. -/
instance instDecidableRelAddEdgeAdj [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : DecidableRel (addEdge G u v).Adj := by
  intro x y
  rw [addEdge_def, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  infer_instance

/-- Deleting `{s(u, v)}` after adding it to a graph where `u` and `v` were non-adjacent recovers
the original graph `G`. -/
theorem deleteEdges_addEdge_cancel {G : SimpleGraph V} {u v : V} (hnadj : ¬ G.Adj u v) :
    (addEdge G u v).deleteEdges {s(u, v)} = G := by
  ext x y
  rw [deleteEdges_adj, Set.mem_singleton_iff, addEdge_def, sup_adj, fromEdgeSet_adj,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hadj | ⟨hpair, _⟩, hne⟩
    · exact hadj
    · exact (hne hpair).elim
  · intro hadj
    refine ⟨Or.inl hadj, fun hpair ↦ ?_⟩
    rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnadj hadj
    · exact hnadj hadj.symm

end EdgeAddition

/-! ### 3. Exact Vertex and Vertex-Set Exclusion Lifting -/

section ExclusionLifting

variable {V : Type*}

/-- Embeds a finset in `G.deleteVertex v` back into `V`. -/
def liftDeleteVertex {v : V} (I' : Finset {x : V // x ≠ v}) : Finset V :=
  I'.map ⟨Subtype.val, Subtype.val_injective⟩

lemma liftDeleteVertex_def {v : V} (I' : Finset {x : V // x ≠ v}) :
    liftDeleteVertex I' = I'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  rfl

@[simp, grind =]
lemma mem_liftDeleteVertex {v : V} {I' : Finset {x : V // x ≠ v}} {x : V} :
    x ∈ liftDeleteVertex I' ↔ ∃ y ∈ I', y.1 = x := by
  simp [liftDeleteVertex_def]

/-- The deleted vertex `v` never lies in `liftDeleteVertex I'`. -/
theorem notMem_liftDeleteVertex_self {v : V} (I' : Finset {x : V // x ≠ v}) :
    v ∉ liftDeleteVertex I' := by
  simp

@[simp]
lemma vertexWeight_liftDeleteVertex {M : Type*} [AddCommMonoid M] (ω : V → M) {v : V}
    (I' : Finset {x : V // x ≠ v}) :
    vertexSetWeight ω (liftDeleteVertex I') = vertexSetWeight (ω ∘ Subtype.val) I' := by
  rw [liftDeleteVertex_def, vertexSetWeight_map]
  rfl

/-- `liftDeleteVertex` preserves independent sets. -/
theorem isIndepSet_liftDeleteVertex {G : SimpleGraph V} {v : V} {I' : Finset {x : V // x ≠ v}}
    (hI' : (G.deleteVertex v).IsIndepSet (I' : Set {x : V // x ≠ v})) :
    G.IsIndepSet (liftDeleteVertex I' : Set V) := by
  rw [liftDeleteVertex_def, Finset.coe_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
  exact hI' ha hb (fun h ↦ hab (congrArg Subtype.val h)) ((G.deleteVertex_adj v a b).mpr hadj)

/-- Whenever `G` admits an MWIS omitting `v`, deleting `v` preserves `maxIndepWeight`. -/
theorem maxIndepWeight_eq_deleteVertex_of_exists_notMem [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} [Fintype {x : V // x ≠ v}]
    (hex : ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∉ I) :
    G.maxIndepWeight ω = (G.deleteVertex v).maxIndepWeight (ω ∘ Subtype.val) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hvI⟩ := hex
    let I' : Finset {x : V // x ≠ v} := Finset.univ.filter fun x ↦ x.1 ∈ I
    have hI'ind : (G.deleteVertex v).IsIndepSet (I' : Set {x : V // x ≠ v}) := by
      intro a ha b hb hab hadj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I'] at ha hb
      exact hI.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h)) hadj
    have hlift : liftDeleteVertex I' = I := by
      ext u
      simp only [mem_liftDeleteVertex, Finset.mem_filter, Finset.mem_univ, true_and, I']
      exact ⟨fun ⟨y, hy, hyu⟩ ↦ hyu ▸ hy,
        fun hu ↦ ⟨⟨u, fun h ↦ hvI (h ▸ hu)⟩, hu, rfl⟩⟩
    rw [← hI.vertexSetWeight_eq_maxIndepWeight, ← hlift, vertexWeight_liftDeleteVertex]
    exact vertexSetWeight_le_maxIndepWeight hI'ind
  · obtain ⟨I', hI', hmax⟩ := (G.deleteVertex v).exists_isMaxWeightIndepSet (ω ∘ Subtype.val)
    rw [← hmax, ← vertexWeight_liftDeleteVertex ω I']
    exact vertexSetWeight_le_maxIndepWeight (isIndepSet_liftDeleteVertex hI'.isIndepSet)

/-- Whenever `G` admits an MWIS omitting `v`, every MWIS of `G.deleteVertex v` lifts to an MWIS
of `G`. -/
theorem isMaxWeightIndepSet_liftDeleteVertex_of_exists_notMem [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {v : V} (hex : ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∉ I)
    {I' : Finset {x : V // x ≠ v}}
    (hI' : (G.deleteVertex v).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (liftDeleteVertex I') := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype {x : V // x ≠ v} := Fintype.ofFinite _
  rw [G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq]
  refine ⟨isIndepSet_liftDeleteVertex hI'.isIndepSet, ?_⟩
  rw [vertexWeight_liftDeleteVertex, hI'.vertexSetWeight_eq_maxIndepWeight,
    ← maxIndepWeight_eq_deleteVertex_of_exists_notMem hex]

/-- Embeds a finset in `G.induceCompl S` back into `V`. -/
def liftDeleteVertices {S : Set V} (I' : Finset {x : V // x ∉ S}) : Finset V :=
  I'.map ⟨Subtype.val, Subtype.val_injective⟩

lemma liftDeleteVertices_def {S : Set V} (I' : Finset {x : V // x ∉ S}) :
    liftDeleteVertices I' = I'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  rfl

@[simp, grind =]
lemma mem_liftDeleteVertices {S : Set V} {I' : Finset {x : V // x ∉ S}} {x : V} :
    x ∈ liftDeleteVertices I' ↔ ∃ y ∈ I', y.1 = x := by
  simp [liftDeleteVertices_def]

@[simp]
lemma vertexWeight_liftDeleteVertices {M : Type*} [AddCommMonoid M] (ω : V → M) {S : Set V}
    (I' : Finset {x : V // x ∉ S}) :
    vertexSetWeight ω (liftDeleteVertices I') = vertexSetWeight (ω ∘ Subtype.val) I' := by
  rw [liftDeleteVertices_def, vertexSetWeight_map]
  rfl

/-- `liftDeleteVertices` yields a finset disjoint from `S` in `Set V`. -/
theorem notMem_of_mem_liftDeleteVertices {S : Set V} {I' : Finset {x : V // x ∉ S}} {x : V}
    (hx : x ∈ liftDeleteVertices I') : x ∉ S := by
  obtain ⟨y, _, rfl⟩ := mem_liftDeleteVertices.mp hx
  exact y.2

/-- `liftDeleteVertices` preserves independent sets. -/
theorem isIndepSet_liftDeleteVertices {G : SimpleGraph V} {S : Set V}
    {I' : Finset {x : V // x ∉ S}}
    (hI' : (G.induceCompl S).IsIndepSet (I' : Set {x : V // x ∉ S})) :
    G.IsIndepSet (liftDeleteVertices I' : Set V) := by
  rw [liftDeleteVertices_def, Finset.coe_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
  exact hI' ha hb (fun h ↦ hab (congrArg Subtype.val h)) ((G.induceCompl_adj S a b).mpr hadj)

/-- Whenever `G` admits an MWIS avoiding `S`, deleting `S` preserves `maxIndepWeight`. -/
theorem maxIndepWeight_eq_deleteVertices_of_exists_disjoint [Fintype V] {G : SimpleGraph V}
    {ω : V → ℝ} {S : Set V} [Fintype {x : V // x ∉ S}]
    (hex : ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ ∀ u ∈ I, u ∉ S) :
    G.maxIndepWeight ω = (G.induceCompl S).maxIndepWeight (ω ∘ Subtype.val) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hdisj⟩ := hex
    let I' : Finset {x : V // x ∉ S} := Finset.univ.filter fun x ↦ x.1 ∈ I
    have hI'ind : (G.induceCompl S).IsIndepSet (I' : Set {x : V // x ∉ S}) := by
      intro a ha b hb hab hadj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I'] at ha hb
      exact hI.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h)) hadj
    have hlift : liftDeleteVertices I' = I := by
      ext u
      simp only [mem_liftDeleteVertices, Finset.mem_filter, Finset.mem_univ, true_and, I']
      exact ⟨fun ⟨y, hy, hyu⟩ ↦ hyu ▸ hy, fun hu ↦ ⟨⟨u, hdisj u hu⟩, hu, rfl⟩⟩
    rw [← hI.vertexSetWeight_eq_maxIndepWeight, ← hlift, vertexWeight_liftDeleteVertices]
    exact vertexSetWeight_le_maxIndepWeight hI'ind
  · obtain ⟨I', hI', hmax⟩ := (G.induceCompl S).exists_isMaxWeightIndepSet (ω ∘ Subtype.val)
    rw [← hmax, ← vertexWeight_liftDeleteVertices ω I']
    exact vertexSetWeight_le_maxIndepWeight (isIndepSet_liftDeleteVertices hI'.isIndepSet)

/-- Whenever `G` admits an MWIS avoiding `S`, every MWIS of `G.induceCompl S` lifts to an MWIS
of `G`. -/
theorem isMaxWeightIndepSet_liftDeleteVertices_of_exists_disjoint [Finite V] {G : SimpleGraph V}
    {ω : V → ℝ} {S : Set V} (hex : ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ ∀ u ∈ I, u ∉ S)
    {I' : Finset {x : V // x ∉ S}}
    (hI' : (G.induceCompl S).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (liftDeleteVertices I') := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype {x : V // x ∉ S} := Fintype.ofFinite _
  rw [G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq]
  refine ⟨isIndepSet_liftDeleteVertices hI'.isIndepSet, ?_⟩
  rw [vertexWeight_liftDeleteVertices, hI'.vertexSetWeight_eq_maxIndepWeight,
    ← maxIndepWeight_eq_deleteVertices_of_exists_disjoint hex]

end ExclusionLifting

/-! ### 4. Exact Closed-Neighborhood Inclusion Lifting -/

section InclusionLifting

variable {V : Type*}

/-- Reconstructs an independent set of `G` when including a single vertex `v` after solving on
`G.deleteClosedNeighborhood v`: `I = I' ∪ {v}`. -/
def reconstructIncludeVertex [DecidableEq V] {G : SimpleGraph V} (v : V)
    (I' : Finset {x : V // x ∉ G.closedNeighborSet v}) : Finset V :=
  insert v (liftDeleteVertices I')

lemma reconstructIncludeVertex_def [DecidableEq V] {G : SimpleGraph V} (v : V)
    (I' : Finset {x : V // x ∉ G.closedNeighborSet v}) :
    reconstructIncludeVertex v I' = insert v (liftDeleteVertices I') := by
  rfl

@[simp, grind =]
lemma mem_reconstructIncludeVertex [DecidableEq V] {G : SimpleGraph V} {v : V}
    {I' : Finset {x : V // x ∉ G.closedNeighborSet v}} {u : V} :
    u ∈ reconstructIncludeVertex v I' ↔ u = v ∨ ∃ y ∈ I', y.1 = u := by
  simp [reconstructIncludeVertex_def]

@[simp]
lemma vertexWeight_reconstructIncludeVertex [DecidableEq V] {M : Type*} [AddCommMonoid M]
    {G : SimpleGraph V} (ω : V → M) (v : V)
    (I' : Finset {x : V // x ∉ G.closedNeighborSet v}) :
    vertexSetWeight ω (reconstructIncludeVertex v I') =
      vertexSetWeight (ω ∘ Subtype.val) I' + ω v := by
  have hvnot : v ∉ liftDeleteVertices I' := fun hv ↦
    notMem_of_mem_liftDeleteVertices hv (G.self_mem_closedNeighborSet v)
  rw [reconstructIncludeVertex_def, vertexSetWeight_insert _ hvnot, vertexWeight_liftDeleteVertices,
    add_comm]

/-- `reconstructIncludeVertex v I'` is independent in `G` whenever `I'` is independent in
`G.deleteClosedNeighborhood v`. -/
theorem isIndepSet_reconstructIncludeVertex [DecidableEq V] {G : SimpleGraph V} {v : V}
    {I' : Finset {x : V // x ∉ G.closedNeighborSet v}}
    (hI' : (G.deleteClosedNeighborhood v).IsIndepSet
      (I' : Set {x : V // x ∉ G.closedNeighborSet v})) :
    G.IsIndepSet (reconstructIncludeVertex v I' : Set V) := by
  rw [reconstructIncludeVertex_def, Finset.coe_insert]
  intro a ha b hb hab hadj
  simp only [Set.mem_insert_iff, Finset.mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact hab rfl
  · exact notMem_of_mem_liftDeleteVertices hb ((G.mem_closedNeighborSet a b).mpr (Or.inr hadj))
  · exact notMem_of_mem_liftDeleteVertices ha
      ((G.mem_closedNeighborSet b a).mpr (Or.inr hadj.symm))
  · exact isIndepSet_liftDeleteVertices (S := G.closedNeighborSet v) hI' ha hb hab hadj

/-- Whenever `G` admits an MWIS containing `v`, deleting `N[v]` reduces `maxIndepWeight` by exact
offset `ω v`. -/
theorem maxIndepWeight_eq_deleteClosedNeighborhood_add_of_exists_mem [Fintype V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V} [Fintype {x : V // x ∉ G.closedNeighborSet v}]
    (hex : ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∈ I) :
    G.maxIndepWeight ω =
      (G.deleteClosedNeighborhood v).maxIndepWeight (ω ∘ Subtype.val) + ω v := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hvI⟩ := hex
    let I' : Finset {x : V // x ∉ G.closedNeighborSet v} :=
      Finset.univ.filter fun x ↦ x.1 ∈ I
    have hI'ind : (G.deleteClosedNeighborhood v).IsIndepSet
        (I' : Set {x : V // x ∉ G.closedNeighborSet v}) := by
      intro a ha b hb hab hadj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I'] at ha hb
      exact hI.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h)) hadj
    have hrec : reconstructIncludeVertex v I' = I := by
      ext u
      simp only [mem_reconstructIncludeVertex, Finset.mem_filter, Finset.mem_univ, true_and, I']
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact hvI
        · exact hy
      · intro huI
        by_cases huv : u = v
        · exact Or.inl huv
        · refine Or.inr ⟨⟨u, fun hmem ↦ ?_⟩, huI, rfl⟩
          rcases (G.mem_closedNeighborSet v u).mp hmem with rfl | hadj
          · exact huv rfl
          · exact hI.isIndepSet hvI huI (Ne.symm huv) hadj
    rw [← hI.vertexSetWeight_eq_maxIndepWeight, ← hrec, vertexWeight_reconstructIncludeVertex]
    linarith [vertexSetWeight_le_maxIndepWeight hI'ind (ω := ω ∘ Subtype.val)]
  · obtain ⟨I', hI', hmax⟩ :=
      (G.deleteClosedNeighborhood v).exists_isMaxWeightIndepSet (ω ∘ Subtype.val)
    rw [← hmax, ← vertexWeight_reconstructIncludeVertex ω v I']
    exact vertexSetWeight_le_maxIndepWeight (isIndepSet_reconstructIncludeVertex hI'.isIndepSet)

/-- Whenever `G` admits an MWIS containing `v`, every MWIS of `G.deleteClosedNeighborhood v`
reconstructs via `reconstructIncludeVertex v` to an MWIS of `G`. -/
theorem isMaxWeightIndepSet_reconstructIncludeVertex_of_exists_mem [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {v : V}
    (hex : ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ v ∈ I)
    {I' : Finset {x : V // x ∉ G.closedNeighborSet v}}
    (hI' : (G.deleteClosedNeighborhood v).IsMaxWeightIndepSet (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeVertex v I') := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype {x : V // x ∉ G.closedNeighborSet v} := Fintype.ofFinite _
  rw [G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq]
  refine ⟨isIndepSet_reconstructIncludeVertex hI'.isIndepSet, ?_⟩
  rw [vertexWeight_reconstructIncludeVertex, hI'.vertexSetWeight_eq_maxIndepWeight,
    ← maxIndepWeight_eq_deleteClosedNeighborhood_add_of_exists_mem hex]

/-- Reconstructs an independent set of `G` when including an independent finset `U` after solving
on `G - N[U]`: `I = I' ∪ U`. -/
def reconstructIncludeFinset [DecidableEq V] {G : SimpleGraph V} (U : Finset V)
    (I' : Finset {x : V // x ∉ G.setClosedNeighborSet (U : Set V)}) : Finset V :=
  liftDeleteVertices I' ∪ U

lemma reconstructIncludeFinset_def [DecidableEq V] {G : SimpleGraph V} (U : Finset V)
    (I' : Finset {x : V // x ∉ G.setClosedNeighborSet (U : Set V)}) :
    reconstructIncludeFinset U I' = liftDeleteVertices I' ∪ U := by
  rfl

@[simp, grind =]
lemma mem_reconstructIncludeFinset [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (U : Set V)}} {x : V} :
    x ∈ reconstructIncludeFinset U I' ↔ (∃ y ∈ I', y.1 = x) ∨ x ∈ U := by
  simp [reconstructIncludeFinset_def]

@[simp]
lemma vertexWeight_reconstructIncludeFinset [DecidableEq V] {M : Type*} [AddCommMonoid M]
    {G : SimpleGraph V} (ω : V → M) (U : Finset V)
    (I' : Finset {x : V // x ∉ G.setClosedNeighborSet (U : Set V)}) :
    vertexSetWeight ω (reconstructIncludeFinset U I') =
      vertexSetWeight (ω ∘ Subtype.val) I' + vertexSetWeight ω U := by
  have hdisj : Disjoint (liftDeleteVertices I') U := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    exact notMem_of_mem_liftDeleteVertices hx
      ((G.mem_setClosedNeighborSet (U : Set V) x).mpr (Or.inl hxU))
  rw [reconstructIncludeFinset_def, vertexSetWeight_union_disjoint ω hdisj,
    vertexWeight_liftDeleteVertices]

/-- If `U` is independent in `G` and `I'` is independent in `G - N[U]`, then
`reconstructIncludeFinset U I'` is independent in `G`. -/
theorem isIndepSet_reconstructIncludeFinset [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    (hU : G.IsIndepSet (U : Set V))
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (U : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet (U : Set V))).IsIndepSet
      (I' : Set {x : V // x ∉ G.setClosedNeighborSet (U : Set V)})) :
    G.IsIndepSet (reconstructIncludeFinset U I' : Set V) := by
  rw [reconstructIncludeFinset_def, Finset.coe_union]
  intro a ha b hb hab hadj
  simp only [Set.mem_union, Finset.mem_coe] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact isIndepSet_liftDeleteVertices hI' ha hb hab hadj
  · exact notMem_of_mem_liftDeleteVertices ha
      ((G.mem_setClosedNeighborSet (U : Set V) a).mpr (Or.inr ⟨b, hb, hadj.symm⟩))
  · exact notMem_of_mem_liftDeleteVertices hb
      ((G.mem_setClosedNeighborSet (U : Set V) b).mpr (Or.inr ⟨a, ha, hadj⟩))
  · exact hU ha hb hab hadj

/-- Whenever `U` is independent in `G` and `G` admits an MWIS containing `U`, deleting `N[U]`
reduces `maxIndepWeight` by exact offset `vertexSetWeight ω U`. -/
theorem maxIndepWeight_eq_deleteSetClosedNeighborhood_add_of_exists_subset [Fintype V]
    {G : SimpleGraph V} {ω : V → ℝ} {U : Finset V}
    [Fintype {x : V // x ∉ G.setClosedNeighborSet (U : Set V)}]
    (hU : G.IsIndepSet (U : Set V))
    (hex : ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ U ⊆ I) :
    G.maxIndepWeight ω =
      (G.induceCompl (G.setClosedNeighborSet (U : Set V))).maxIndepWeight
        (ω ∘ Subtype.val) + vertexSetWeight ω U := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hUI⟩ := hex
    let I' : Finset {x : V // x ∉ G.setClosedNeighborSet (U : Set V)} :=
      Finset.univ.filter fun x ↦ x.1 ∈ I
    have hI'ind : (G.induceCompl (G.setClosedNeighborSet (U : Set V))).IsIndepSet
        (I' : Set {x : V // x ∉ G.setClosedNeighborSet (U : Set V)}) := by
      intro a ha b hb hab hadj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I'] at ha hb
      exact hI.isIndepSet ha hb (fun h ↦ hab (Subtype.ext h)) hadj
    have hrec : reconstructIncludeFinset U I' = I := by
      ext x
      simp only [mem_reconstructIncludeFinset, Finset.mem_filter, Finset.mem_univ, true_and, I']
      constructor
      · rintro (⟨y, hy, rfl⟩ | hxU)
        · exact hy
        · exact hUI hxU
      · intro hxI
        by_cases hxU : x ∈ U
        · exact Or.inr hxU
        · refine Or.inl ⟨⟨x, fun hmem ↦ ?_⟩, hxI, rfl⟩
          rcases (G.mem_setClosedNeighborSet (U : Set V) x).mp hmem with hxU' | ⟨u, huU, hadj⟩
          · exact hxU hxU'
          · exact hI.isIndepSet (hUI huU) hxI (fun h ↦ hxU (h ▸ huU)) hadj
    rw [← hI.vertexSetWeight_eq_maxIndepWeight, ← hrec, vertexWeight_reconstructIncludeFinset]
    linarith [vertexSetWeight_le_maxIndepWeight hI'ind (ω := ω ∘ Subtype.val)]
  · obtain ⟨I', hI', hmax⟩ :=
      (G.induceCompl (G.setClosedNeighborSet (U : Set V))).exists_isMaxWeightIndepSet
        (ω ∘ Subtype.val)
    rw [← hmax, ← vertexWeight_reconstructIncludeFinset ω U I']
    exact vertexSetWeight_le_maxIndepWeight (isIndepSet_reconstructIncludeFinset hU hI'.isIndepSet)

/-- Whenever `U` is independent in `G` and `G` admits an MWIS containing `U`, every MWIS of
`G - N[U]` reconstructs via `reconstructIncludeFinset U` to an MWIS of `G`. -/
theorem isMaxWeightIndepSet_reconstructIncludeFinset_of_exists_subset [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {ω : V → ℝ} {U : Finset V} (hU : G.IsIndepSet (U : Set V))
    (hex : ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ U ⊆ I)
    {I' : Finset {x : V // x ∉ G.setClosedNeighborSet (U : Set V)}}
    (hI' : (G.induceCompl (G.setClosedNeighborSet (U : Set V))).IsMaxWeightIndepSet
      (ω ∘ Subtype.val) I') :
    G.IsMaxWeightIndepSet ω (reconstructIncludeFinset U I') := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype {x : V // x ∉ G.setClosedNeighborSet (U : Set V)} := Fintype.ofFinite _
  rw [G.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq]
  refine ⟨isIndepSet_reconstructIncludeFinset hU hI'.isIndepSet, ?_⟩
  rw [vertexWeight_reconstructIncludeFinset, hI'.vertexSetWeight_eq_maxIndepWeight,
    ← maxIndepWeight_eq_deleteSetClosedNeighborhood_add_of_exists_subset hU hex]

end InclusionLifting

end Papers.arxiv_2412_14198
