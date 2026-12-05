module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2409_16279.Defs

/-!
# Cop Territory, Robber Territory, Boundary Interfaces, and Walk Lifting

Combinatorial territory and interface infrastructure for planarised 1-plane graphs in Prosenjit
Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali, *On 1-Planar Graphs with Bounded
Cop-Number* (`arXiv:2409.16279`), formalized under standard Lean axioms on `SimpleGraph` and
`PlanarizedOnePlane`.

## Main declarations

- Kite edges and edge-induced subgraphs: `KiteEdge`, `KiteEdge.fst`, `KiteEdge.snd`,
  `KiteEdge.adj`, `KiteEdge.ne`, `KiteEdge.edgePair`, `KiteEdge.traceVerts`, `KiteEdge.crossing?`,
  `graphOfEdges`, `graphOfEdges_le`, `graphOfEdges_mono`, `graphOfEdges_univ`, `HasKiteEdgeIn`,
  `HasNoXCrossingIn`, `hasNoXCrossingIn_of_forall_hasKiteEdgeIn`.
- Cop and robber territories, boundary adjacency, and $\times$-crossing preservation:
  `copTerritoryEdges`, `copTerritory`, `nonCopEdges`, `robberAmbientGraph`,
  `robberTerritoryVerts`, `robberTerritoryEdges`, `robberTerritory`,
  `robberTerritoryVerts_disjoint_H`, `robberTerritory_adj_iff`, `robberTerritory_connected_on`,
  `robberTerritoryVerts_anti`, `robberTerritoryVerts_eq_of_mem`, `robberTerritory_hasNoXCrossing`,
  `adjEdgesOrig`, `adjVertsDummy`, `HasNeighborInRobber`, `neighborsInRobber`,
  `add_vertex_hasNoXCrossing`, `add_two_vertices_xCrossing_endpoints`,
  `exists_hasNeighborInRobber`.
- Interface invariance lemmas: `robberTerritoryVerts_eq_of_no_extra_neighbor`,
  `robberTerritoryEdges_eq_of_no_extra_neighbor`, `robberTerritory_eq_of_no_extra_neighbor`,
  `hasNeighborInRobber_iff_of_subset`, `neighborsInRobber_eq_of_no_extra_neighbor`,
  `interface_update`.
- Lifting walks into the planarisation: `KiteEdge.toWalk`, `liftEdge`, `liftWalk`,
  `shortcutLiftWalk`, `shortcutLiftWalk_isPath`, `shortcutLiftWalk_support_subset`,
  `inl_mem_liftWalk_support_iff`, `exists_crossed_edge_of_inr_mem_liftWalk_support`,
  `liftWalk_disjoint_of_edges_disjoint`, `shortcutLiftWalk_disjoint_of_edges_disjoint`,
  `not_mem_liftWalk_edges_inl_pair`, `not_mem_shortcutLiftWalk_edges_inl_pair`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16279

open Set SimpleGraph

universe u

/-! ### 1. Kite Edges and Induced Subgraphs -/

section KiteEdges

variable {V : Type u} {G : SimpleGraph V}

/-- An edge of `G` represented in a planarisation `P : PlanarizedOnePlane G`: either an uncrossed
edge between original vertices in `P.pGraph`, or the first or second crossed edge passing through
a dummy crossing vertex `c : P.C`. -/
inductive KiteEdge (P : PlanarizedOnePlane G) where
  | uncrossed (u v : V) (h : P.pGraph.Adj (.inl u) (.inl v))
  | crossedOne (c : P.C)
  | crossedTwo (c : P.C)

namespace KiteEdge

variable {P : PlanarizedOnePlane G}

/-- First endpoint of a kite edge in `V`. -/
def fst : KiteEdge P → V
  | .uncrossed u _ _ => u
  | .crossedOne c => (P.quad c).u₁
  | .crossedTwo c => (P.quad c).u₂

/-- Second endpoint of a kite edge in `V`. -/
def snd : KiteEdge P → V
  | .uncrossed _ v _ => v
  | .crossedOne c => (P.quad c).v₁
  | .crossedTwo c => (P.quad c).v₂

@[simp, grind =] theorem fst_uncrossed (u v : V) (h : P.pGraph.Adj (.inl u) (.inl v)) :
    (KiteEdge.uncrossed (P := P) u v h).fst = u := rfl
@[simp, grind =] theorem fst_crossedOne (c : P.C) :
    (KiteEdge.crossedOne (P := P) c).fst = (P.quad c).u₁ := rfl
@[simp, grind =] theorem fst_crossedTwo (c : P.C) :
    (KiteEdge.crossedTwo (P := P) c).fst = (P.quad c).u₂ := rfl
@[simp, grind =] theorem snd_uncrossed (u v : V) (h : P.pGraph.Adj (.inl u) (.inl v)) :
    (KiteEdge.uncrossed (P := P) u v h).snd = v := rfl
@[simp, grind =] theorem snd_crossedOne (c : P.C) :
    (KiteEdge.crossedOne (P := P) c).snd = (P.quad c).v₁ := rfl
@[simp, grind =] theorem snd_crossedTwo (c : P.C) :
    (KiteEdge.crossedTwo (P := P) c).snd = (P.quad c).v₂ := rfl

/-- Every kite edge joins adjacent vertices in `G`. -/
theorem adj : ∀ e : KiteEdge P, G.Adj e.fst e.snd
  | .uncrossed _ _ h => P.orig_adj_imp h
  | .crossedOne c => P.quad_adj_one c
  | .crossedTwo c => P.quad_adj_two c

/-- The two endpoints of a kite edge are distinct. -/
theorem ne (e : KiteEdge P) : e.fst ≠ e.snd := e.adj.ne

/-- Unordered endpoint pair of a kite edge in `Sym2 V`. -/
def edgePair (e : KiteEdge P) : Sym2 V := s(e.fst, e.snd)
theorem edgePair_def (e : KiteEdge P) : e.edgePair = s(e.fst, e.snd) := rfl
@[simp, grind =] theorem edgePair_uncrossed (u v : V) (h : P.pGraph.Adj (.inl u) (.inl v)) :
    (KiteEdge.uncrossed (P := P) u v h).edgePair = s(u, v) := rfl
@[simp, grind =] theorem edgePair_crossedOne (c : P.C) :
    (KiteEdge.crossedOne (P := P) c).edgePair = s((P.quad c).u₁, (P.quad c).v₁) := rfl
@[simp, grind =] theorem edgePair_crossedTwo (c : P.C) :
    (KiteEdge.crossedTwo (P := P) c).edgePair = s((P.quad c).u₂, (P.quad c).v₂) := rfl

/-- Characterization of when `e.edgePair = s(u, v)`. -/
theorem edgePair_eq_iff (e : KiteEdge P) {u v : V} :
    e.edgePair = s(u, v) ↔ (e.fst = u ∧ e.snd = v) ∨ (e.fst = v ∧ e.snd = u) :=
  Sym2.eq_iff

/-- Set of vertices in `V ⊕ P.C` traversed by `e` inside the planarisation `P.pGraph`. -/
def traceVerts : KiteEdge P → Set (V ⊕ P.C)
  | .uncrossed u v _ => {.inl u, .inl v}
  | .crossedOne c => {.inl (P.quad c).u₁, .inr c, .inl (P.quad c).v₁}
  | .crossedTwo c => {.inl (P.quad c).u₂, .inr c, .inl (P.quad c).v₂}

@[simp, grind =] theorem traceVerts_uncrossed (u v : V) (h : P.pGraph.Adj (.inl u) (.inl v)) :
    (KiteEdge.uncrossed (P := P) u v h).traceVerts = {.inl u, .inl v} := rfl
@[simp, grind =] theorem traceVerts_crossedOne (c : P.C) :
    (KiteEdge.crossedOne (P := P) c).traceVerts =
      {.inl (P.quad c).u₁, .inr c, .inl (P.quad c).v₁} := rfl
@[simp, grind =] theorem traceVerts_crossedTwo (c : P.C) :
    (KiteEdge.crossedTwo (P := P) c).traceVerts =
      {.inl (P.quad c).u₂, .inr c, .inl (P.quad c).v₂} := rfl

/-- Optional dummy crossing vertex traversed by a kite edge (`none` if uncrossed). -/
def crossing? : KiteEdge P → Option P.C
  | .uncrossed _ _ _ => none
  | .crossedOne c => some c
  | .crossedTwo c => some c

@[simp, grind =] theorem crossing?_uncrossed (u v : V) (h : P.pGraph.Adj (.inl u) (.inl v)) :
    (KiteEdge.uncrossed (P := P) u v h).crossing? = none := rfl
@[simp, grind =] theorem crossing?_crossedOne (c : P.C) :
    (KiteEdge.crossedOne (P := P) c).crossing? = some c := rfl
@[simp, grind =] theorem crossing?_crossedTwo (c : P.C) :
    (KiteEdge.crossedTwo (P := P) c).crossing? = some c := rfl

/-- The first endpoint of a kite edge belongs to its trace vertices. -/
theorem inl_fst_mem_traceVerts (e : KiteEdge P) : .inl e.fst ∈ e.traceVerts := by cases e <;> simp

/-- The second endpoint of a kite edge belongs to its trace vertices. -/
theorem inl_snd_mem_traceVerts (e : KiteEdge P) : .inl e.snd ∈ e.traceVerts := by cases e <;> simp

/-- An original vertex `.inl x` lies in `e.traceVerts` iff `x` is an endpoint of `e`. -/
@[simp, grind =]
theorem mem_traceVerts_inl_iff (e : KiteEdge P) (x : V) :
    .inl x ∈ e.traceVerts ↔ x = e.fst ∨ x = e.snd := by
  cases e <;> simp

/-- A dummy vertex `.inr c` lies in `e.traceVerts` iff `e.crossing? = some c`. -/
@[simp, grind =]
theorem mem_traceVerts_inr_iff (e : KiteEdge P) (c : P.C) :
    .inr c ∈ e.traceVerts ↔ e.crossing? = some c := by
  cases e <;> simp [eq_comm]

/-- If `e` crosses at `c`, then `.inr c` is adjacent in `P.pGraph` to `.inl e.fst`. -/
theorem dummy_adj_fst (e : KiteEdge P) {c : P.C} (hc : e.crossing? = some c) :
    P.pGraph.Adj (.inr c) (.inl e.fst) := by
  cases e with
  | uncrossed => simp at hc
  | crossedOne c' =>
    simp only [crossing?_crossedOne, Option.some.injEq] at hc
    subst hc; exact P.adj_u₁ c'
  | crossedTwo c' =>
    simp only [crossing?_crossedTwo, Option.some.injEq] at hc
    subst hc; exact P.adj_u₂ c'

/-- If `e` crosses at `c`, then `.inr c` is adjacent in `P.pGraph` to `.inl e.snd`. -/
theorem dummy_adj_snd (e : KiteEdge P) {c : P.C} (hc : e.crossing? = some c) :
    P.pGraph.Adj (.inr c) (.inl e.snd) := by
  cases e with
  | uncrossed => simp at hc
  | crossedOne c' =>
    simp only [crossing?_crossedOne, Option.some.injEq] at hc
    subst hc; exact P.adj_v₁ c'
  | crossedTwo c' =>
    simp only [crossing?_crossedTwo, Option.some.injEq] at hc
    subst hc; exact P.adj_v₂ c'

end KiteEdge

/-- The subgraph of `G` formed by a set `E : Set (KiteEdge P)` of kite edges. -/
def graphOfEdges (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) : SimpleGraph V where
  Adj u v := ∃ e ∈ E, e.edgePair = s(u, v)
  symm := ⟨fun _ _ ⟨e, he, hp⟩ ↦ ⟨e, he, hp.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ ⟨e, _, hp⟩ ↦ by
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact e.ne (h1.trans h2.symm)⟩

@[grind =]
theorem graphOfEdges_adj_iff (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) {u v : V} :
    (graphOfEdges P E).Adj u v ↔ ∃ e ∈ E, e.edgePair = s(u, v) := Iff.rfl

/-- Every subgraph induced by kite edges is a spanning subgraph of `G`. -/
theorem graphOfEdges_le (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) :
    graphOfEdges P E ≤ G := by
  intro u v ⟨e, _, hp⟩
  rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact e.adj
  · rw [← h1, ← h2]; exact e.adj.symm

/-- `graphOfEdges` is monotone in the set of kite edges. -/
theorem graphOfEdges_mono (P : PlanarizedOnePlane G) {E₁ E₂ : Set (KiteEdge P)} (hE : E₁ ⊆ E₂) :
    graphOfEdges P E₁ ≤ graphOfEdges P E₂ :=
  fun _ _ ⟨e, he, hp⟩ ↦ ⟨e, hE he, hp⟩

/-- The set of all kite edges recovers the full graph `G`. -/
theorem graphOfEdges_univ (P : PlanarizedOnePlane G) :
    graphOfEdges P Set.univ = G := by
  refine le_antisymm (graphOfEdges_le P Set.univ) fun u v huv ↦ ?_
  rcases P.edge_covered huv with hp | ⟨c, hopp⟩
  · exact ⟨KiteEdge.uncrossed u v hp, trivial, rfl⟩
  · rcases hopp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨KiteEdge.crossedOne c, trivial, rfl⟩
    · exact ⟨KiteEdge.crossedOne c, trivial, Sym2.eq_swap⟩
    · exact ⟨KiteEdge.crossedTwo c, trivial, rfl⟩
    · exact ⟨KiteEdge.crossedTwo c, trivial, Sym2.eq_swap⟩

/-- A crossing `c : P.C` has an uncrossed kite edge inside `E : Set (KiteEdge P)`. -/
def HasKiteEdgeIn (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) (c : P.C) : Prop :=
  ∃ a b : V, (P.quad c).IsConsecutive a b ∧
    ∃ h : P.pGraph.Adj (.inl a) (.inl b), KiteEdge.uncrossed a b h ∈ E
theorem hasKiteEdgeIn_def (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) (c : P.C) :
    HasKiteEdgeIn P E c =
      (∃ a b : V, (P.quad c).IsConsecutive a b ∧
        ∃ h : P.pGraph.Adj (.inl a) (.inl b), KiteEdge.uncrossed a b h ∈ E) := rfl
@[grind =]
theorem hasKiteEdgeIn_iff (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) (c : P.C) :
    HasKiteEdgeIn P E c ↔
      ∃ a b : V, (P.quad c).IsConsecutive a b ∧
        ∃ h : P.pGraph.Adj (.inl a) (.inl b), KiteEdge.uncrossed a b h ∈ E := Iff.rfl

/-- An uncrossed kite edge in `E` witnesses a consecutive edge in `graphOfEdges P E`. -/
theorem HasKiteEdgeIn.hasConsecutiveAdj {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)}
    {c : P.C} (h : HasKiteEdgeIn P E c) :
    ∃ a b : V, (P.quad c).IsConsecutive a b ∧ (graphOfEdges P E).Adj a b :=
  let ⟨a, b, hcons, hab, hmem⟩ := h
  ⟨a, b, hcons, KiteEdge.uncrossed a b hab, hmem, rfl⟩

/-- A set of kite edges `E` has no $\times$-crossing if every crossing whose two crossed edges both
belong to `E` has an adjacent pair of consecutive endpoints in `graphOfEdges P E`. -/
def HasNoXCrossingIn (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) : Prop :=
  ∀ c : P.C, KiteEdge.crossedOne c ∈ E → KiteEdge.crossedTwo c ∈ E →
    ∃ a b : V, (P.quad c).IsConsecutive a b ∧ (graphOfEdges P E).Adj a b
theorem hasNoXCrossingIn_def (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) :
    HasNoXCrossingIn P E =
      (∀ c : P.C, KiteEdge.crossedOne c ∈ E → KiteEdge.crossedTwo c ∈ E →
        ∃ a b : V, (P.quad c).IsConsecutive a b ∧ (graphOfEdges P E).Adj a b) := rfl
@[grind =]
theorem hasNoXCrossingIn_iff (P : PlanarizedOnePlane G) (E : Set (KiteEdge P)) :
    HasNoXCrossingIn P E ↔
      ∀ c : P.C, KiteEdge.crossedOne c ∈ E → KiteEdge.crossedTwo c ∈ E →
        ∃ a b : V, (P.quad c).IsConsecutive a b ∧ (graphOfEdges P E).Adj a b := Iff.rfl

/-- Having an uncrossed kite edge in `E` at every crossing present in `E` implies
`HasNoXCrossingIn P E`. -/
theorem hasNoXCrossingIn_of_forall_hasKiteEdgeIn {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)}
    (h : ∀ c : P.C, KiteEdge.crossedOne c ∈ E → KiteEdge.crossedTwo c ∈ E →
      HasKiteEdgeIn P E c) :
    HasNoXCrossingIn P E :=
  fun c h1 h2 ↦ (h c h1 h2).hasConsecutiveAdj

end KiteEdges

/-! ### 2. Cop Territory, Robber Territory, Adjacency, and $\times$-Crossing Preservation -/

section Territories

variable {V : Type u} {G : SimpleGraph V}

/-- Kite edges belonging to the cop territory of `H ⊆ V ⊕ P.C`: all edges whose trace in `P.pGraph`
intersects `H`. -/
def copTerritoryEdges (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) : Set (KiteEdge P) :=
  {e | (e.traceVerts ∩ H).Nonempty}
theorem copTerritoryEdges_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) :
    copTerritoryEdges P H = {e | (e.traceVerts ∩ H).Nonempty} := rfl
@[simp, grind =]
theorem mem_copTerritoryEdges_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C))
    (e : KiteEdge P) :
    e ∈ copTerritoryEdges P H ↔ (e.traceVerts ∩ H).Nonempty := Iff.rfl

/-- The cop territory subgraph $\mathcal{C}(H)$ of `G`. -/
def copTerritory (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) : SimpleGraph V :=
  graphOfEdges P (copTerritoryEdges P H)
theorem copTerritory_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) :
    copTerritory P H = graphOfEdges P (copTerritoryEdges P H) := rfl

/-- Kite edges disjoint from `H` in `P.pGraph`, forming the edge set of `G \ E(C(H))`. -/
def nonCopEdges (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) : Set (KiteEdge P) :=
  {e | Disjoint e.traceVerts H}
theorem nonCopEdges_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) :
    nonCopEdges P H = {e | Disjoint e.traceVerts H} := rfl
@[simp, grind =]
theorem mem_nonCopEdges_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (e : KiteEdge P) :
    e ∈ nonCopEdges P H ↔ Disjoint e.traceVerts H := Iff.rfl

/-- Enlarging `H` shrinks the set of non-cop kite edges. -/
theorem nonCopEdges_anti (P : PlanarizedOnePlane G) {H₁ H₂ : Set (V ⊕ P.C)} (hH : H₁ ⊆ H₂) :
    nonCopEdges P H₂ ⊆ nonCopEdges P H₁ :=
  fun _ he ↦ he.mono_right hH

/-- The ambient robber graph `G \ E(C(H))` formed by all kite edges disjoint from `H`. -/
def robberAmbientGraph (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) : SimpleGraph V :=
  graphOfEdges P (nonCopEdges P H)
theorem robberAmbientGraph_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) :
    robberAmbientGraph P H = graphOfEdges P (nonCopEdges P H) := rfl

/-- `robberAmbientGraph P H` is a spanning subgraph of `G`. -/
theorem robberAmbientGraph_le (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) :
    robberAmbientGraph P H ≤ G :=
  graphOfEdges_le P (nonCopEdges P H)

/-- Enlarging `H` shrinks the ambient robber graph. -/
theorem robberAmbientGraph_anti (P : PlanarizedOnePlane G) {H₁ H₂ : Set (V ⊕ P.C)} (hH : H₁ ⊆ H₂) :
    robberAmbientGraph P H₂ ≤ robberAmbientGraph P H₁ :=
  graphOfEdges_mono P (nonCopEdges_anti P hH)

/-- Endpoints of any edge in `robberAmbientGraph P H` avoid `H`. -/
theorem notMem_H_of_robberAmbientGraph_adj (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)}
    {u v : V} (hadj : (robberAmbientGraph P H).Adj u v) :
    .inl u ∉ H ∧ .inl v ∉ H := by
  obtain ⟨e, he, hp⟩ := hadj
  have hfst : .inl e.fst ∉ H := Set.disjoint_left.mp he e.inl_fst_mem_traceVerts
  have hsnd : .inl e.snd ∉ H := Set.disjoint_left.mp he e.inl_snd_mem_traceVerts
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfst, hsnd⟩
  · exact ⟨hsnd, hfst⟩

/-- Vertex set of the robber territory $\mathcal{R}(H)$ containing `r`: the connected component of
`r` in `robberAmbientGraph P H`. -/
def robberTerritoryVerts (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) : Set V :=
  {v : V | (robberAmbientGraph P H).Reachable r v}
theorem robberTerritoryVerts_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    robberTerritoryVerts P H r = {v : V | (robberAmbientGraph P H).Reachable r v} := rfl
@[grind =]
theorem mem_robberTerritoryVerts_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r v : V} :
    v ∈ robberTerritoryVerts P H r ↔ (robberAmbientGraph P H).Reachable r v := Iff.rfl

/-- Kite edges belonging to the robber territory $\mathcal{R}(H)$ containing `r`. -/
def robberTerritoryEdges (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    Set (KiteEdge P) :=
  {e ∈ nonCopEdges P H |
    e.fst ∈ robberTerritoryVerts P H r ∧ e.snd ∈ robberTerritoryVerts P H r}
theorem robberTerritoryEdges_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    robberTerritoryEdges P H r =
      {e ∈ nonCopEdges P H |
        e.fst ∈ robberTerritoryVerts P H r ∧ e.snd ∈ robberTerritoryVerts P H r} := rfl
@[grind =]
theorem mem_robberTerritoryEdges_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r : V}
    (e : KiteEdge P) :
    e ∈ robberTerritoryEdges P H r ↔
      Disjoint e.traceVerts H ∧
        e.fst ∈ robberTerritoryVerts P H r ∧ e.snd ∈ robberTerritoryVerts P H r := Iff.rfl

/-- The robber territory subgraph $\mathcal{R}(H)$ containing `r`. -/
def robberTerritory (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) : SimpleGraph V :=
  graphOfEdges P (robberTerritoryEdges P H r)
theorem robberTerritory_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    robberTerritory P H r = graphOfEdges P (robberTerritoryEdges P H r) := rfl

/-- The robber territory is a spanning subgraph of the ambient robber graph. -/
theorem robberTerritory_le_ambient (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    robberTerritory P H r ≤ robberAmbientGraph P H :=
  graphOfEdges_mono P fun _ he ↦ he.1

/-- The robber territory is a spanning subgraph of `G`. -/
theorem robberTerritory_le (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    robberTerritory P H r ≤ G :=
  (robberTerritory_le_ambient P H r).trans (robberAmbientGraph_le P H)

/-- The robber's own vertex belongs to its robber territory. -/
@[simp]
theorem mem_robberTerritoryVerts_self (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    r ∈ robberTerritoryVerts P H r :=
  SimpleGraph.Reachable.refl r

/-- Any vertex adjacent in `robberAmbientGraph P H` to a vertex of `robberTerritoryVerts P H r`
also lies in `robberTerritoryVerts P H r`. -/
theorem mem_robberTerritoryVerts_of_adj (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)} {r u v : V}
    (hu : u ∈ robberTerritoryVerts P H r) (hadj : (robberAmbientGraph P H).Adj u v) :
    v ∈ robberTerritoryVerts P H r :=
  hu.trans hadj.reachable

/-- If `.inl r ∉ H`, then every vertex of `robberTerritoryVerts P H r` avoids `H`. -/
theorem robberTerritoryVerts_disjoint_H (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)} {r : V}
    (hr : .inl r ∉ H) :
    ∀ v ∈ robberTerritoryVerts P H r, .inl v ∉ H := by
  intro v ⟨w⟩
  induction w with
  | nil => exact hr
  | cons hadj _ ih => exact ih (notMem_H_of_robberAmbientGraph_adj P hadj).2

/-- Adjacency in `robberTerritory P H r` is adjacency in `robberAmbientGraph P H` between vertices
of `robberTerritoryVerts P H r`. -/
theorem robberTerritory_adj_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r u v : V} :
    (robberTerritory P H r).Adj u v ↔
      u ∈ robberTerritoryVerts P H r ∧ v ∈ robberTerritoryVerts P H r ∧
        (robberAmbientGraph P H).Adj u v := by
  constructor
  · rintro ⟨e, ⟨he, hfst, hsnd⟩, hp⟩
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hfst, hsnd, e, he, rfl⟩
    · exact ⟨hsnd, hfst, e, he, Sym2.eq_swap⟩
  · rintro ⟨hu, hv, e, he, hp⟩
    refine ⟨e, ⟨he, ?_, ?_⟩, hp⟩ <;>
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

/-- Every vertex along a walk in `robberAmbientGraph P H` starting in `robberTerritoryVerts P H r`
stays in `robberTerritoryVerts P H r`. -/
theorem mem_robberTerritoryVerts_of_mem_ambient_support (P : PlanarizedOnePlane G)
    {H : Set (V ⊕ P.C)} {r u v : V} (w : (robberAmbientGraph P H).Walk u v)
    (hu : u ∈ robberTerritoryVerts P H r) :
    ∀ x ∈ w.support, x ∈ robberTerritoryVerts P H r := by
  induction w with
  | nil =>
    intro x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hu
  | cons hadj w' ih =>
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hu
    · exact ih (mem_robberTerritoryVerts_of_adj P hu hadj) x hx'

/-- Any two vertices in `robberTerritoryVerts P H r` are connected by a walk in
`robberTerritory P H r` whose entire support stays in `robberTerritoryVerts P H r`. -/
theorem robberTerritory_connected_on (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r u v : V}
    (hu : u ∈ robberTerritoryVerts P H r) (hv : v ∈ robberTerritoryVerts P H r) :
    ∃ w : (robberTerritory P H r).Walk u v, ∀ x ∈ w.support, x ∈ robberTerritoryVerts P H r := by
  obtain ⟨w⟩ := hu.symm.trans hv
  induction w with
  | nil =>
    refine ⟨.nil, fun x hx ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hu
  | @cons a b c hadj w' ih =>
    have hb : b ∈ robberTerritoryVerts P H r := mem_robberTerritoryVerts_of_adj P hu hadj
    have hadj' : (robberTerritory P H r).Adj a b :=
      (robberTerritory_adj_iff P H).mpr ⟨hu, hb, hadj⟩
    obtain ⟨w'', hw''⟩ := ih hb hv
    refine ⟨.cons hadj' w'', fun x hx ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hu
    · exact hw'' x hx'

/-- Any two vertices in `robberTerritoryVerts P H r` are reachable in `robberTerritory P H r`. -/
theorem robberTerritory_reachable_of_mem (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r u v : V}
    (hu : u ∈ robberTerritoryVerts P H r) (hv : v ∈ robberTerritoryVerts P H r) :
    (robberTerritory P H r).Reachable u v :=
  let ⟨w, _⟩ := robberTerritory_connected_on P H hu hv; ⟨w⟩

/-- Enlarging `H` shrinks `robberTerritoryVerts`. -/
theorem robberTerritoryVerts_anti (P : PlanarizedOnePlane G) {H₁ H₂ : Set (V ⊕ P.C)}
    (hH : H₁ ⊆ H₂) (r : V) :
    robberTerritoryVerts P H₂ r ⊆ robberTerritoryVerts P H₁ r :=
  fun _ ⟨w⟩ ↦ ⟨w.map (SimpleGraph.Hom.ofLE (robberAmbientGraph_anti P hH))⟩

/-- Enlarging `H` shrinks `robberTerritoryEdges`. -/
theorem robberTerritoryEdges_anti (P : PlanarizedOnePlane G) {H₁ H₂ : Set (V ⊕ P.C)}
    (hH : H₁ ⊆ H₂) (r : V) :
    robberTerritoryEdges P H₂ r ⊆ robberTerritoryEdges P H₁ r :=
  fun _ ⟨he, hfst, hsnd⟩ ↦
    ⟨nonCopEdges_anti P hH he, robberTerritoryVerts_anti P hH r hfst,
      robberTerritoryVerts_anti P hH r hsnd⟩

/-- Enlarging `H` shrinks the robber territory graph. -/
theorem robberTerritory_anti (P : PlanarizedOnePlane G) {H₁ H₂ : Set (V ⊕ P.C)}
    (hH : H₁ ⊆ H₂) (r : V) :
    robberTerritory P H₂ r ≤ robberTerritory P H₁ r :=
  graphOfEdges_mono P (robberTerritoryEdges_anti P hH r)

/-- Any vertex `r'` inside `robberTerritoryVerts P H r` generates the same robber territory
vertex set. -/
theorem robberTerritoryVerts_eq_of_mem (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)} {r r' : V}
    (hr' : r' ∈ robberTerritoryVerts P H r) :
    robberTerritoryVerts P H r' = robberTerritoryVerts P H r :=
  Set.ext fun _ ↦ ⟨fun h ↦ hr'.trans h, fun h ↦ hr'.symm.trans h⟩

/-- Any vertex `r'` inside `robberTerritoryVerts P H r` generates the same robber territory
edge set. -/
theorem robberTerritoryEdges_eq_of_mem (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)} {r r' : V}
    (hr' : r' ∈ robberTerritoryVerts P H r) :
    robberTerritoryEdges P H r' = robberTerritoryEdges P H r := by
  simp only [robberTerritoryEdges, robberTerritoryVerts_eq_of_mem P hr']

/-- Any vertex `r'` inside `robberTerritoryVerts P H r` generates the same robber territory
graph. -/
theorem robberTerritory_eq_of_mem (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)} {r r' : V}
    (hr' : r' ∈ robberTerritoryVerts P H r) :
    robberTerritory P H r' = robberTerritory P H r := by
  simp only [robberTerritory, robberTerritoryEdges_eq_of_mem P hr']

private lemma uncrossed_mem_robberTerritoryEdges {P : PlanarizedOnePlane G} {H : Set (V ⊕ P.C)}
    {r a b : V} (hr : .inl r ∉ H) (hab : P.pGraph.Adj (.inl a) (.inl b))
    (ha : a ∈ robberTerritoryVerts P H r) (hb : b ∈ robberTerritoryVerts P H r) :
    KiteEdge.uncrossed (P := P) a b hab ∈ robberTerritoryEdges P H r := by
  refine ⟨?_, ha, hb⟩
  rw [mem_nonCopEdges_iff, KiteEdge.traceVerts_uncrossed, Set.disjoint_left]
  rintro x (rfl | rfl) hxH
  · exact robberTerritoryVerts_disjoint_H P hr a ha hxH
  · exact robberTerritoryVerts_disjoint_H P hr b hb hxH

/-- If `P` has all uncrossed kite edges and `.inl r ∉ H`, then the robber territory has no
$\times$-crossing. -/
theorem robberTerritory_hasNoXCrossing (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) :
    HasNoXCrossingIn P (robberTerritoryEdges P H r) := by
  refine hasNoXCrossingIn_of_forall_hasKiteEdgeIn fun c h1 h2 ↦ ?_
  obtain ⟨a, b, hcons, hab⟩ := hK c
  have hmem : ∀ z ∈ (P.quad c).endpoints, z ∈ robberTerritoryVerts P H r := by
    intro z hz
    rw [CrossingQuad.mem_endpoints_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h1.2.1
    · exact h1.2.2
    · exact h2.2.1
    · exact h2.2.2
  exact ⟨a, b, hcons, hab, uncrossed_mem_robberTerritoryEdges hr hab
    (hmem a hcons.left_mem_endpoints) (hmem b hcons.right_mem_endpoints)⟩

/-- The boundary edge set $S_H(v)$ for an original vertex `v : V`: kite edges incident to `v` and
a vertex of `robberTerritoryVerts P H r` whose trace in `P.pGraph` meets `H` solely at `.inl v`. -/
def adjEdgesOrig (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) (v : V) :
    Set (KiteEdge P) :=
  {e | ((e.fst = v ∧ e.snd ∈ robberTerritoryVerts P H r) ∨
        (e.snd = v ∧ e.fst ∈ robberTerritoryVerts P H r)) ∧
       e.traceVerts ∩ H = {.inl v}}
theorem adjEdgesOrig_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r v : V) :
    adjEdgesOrig P H r v =
      {e | ((e.fst = v ∧ e.snd ∈ robberTerritoryVerts P H r) ∨
            (e.snd = v ∧ e.fst ∈ robberTerritoryVerts P H r)) ∧
           e.traceVerts ∩ H = {.inl v}} := rfl
@[grind =]
theorem mem_adjEdgesOrig_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r v : V}
    (e : KiteEdge P) :
    e ∈ adjEdgesOrig P H r v ↔
      ((e.fst = v ∧ e.snd ∈ robberTerritoryVerts P H r) ∨
       (e.snd = v ∧ e.fst ∈ robberTerritoryVerts P H r)) ∧
      e.traceVerts ∩ H = {.inl v} := Iff.rfl

/-- The boundary neighbor set $S_H(c)$ for a dummy crossing vertex `c : P.C`: vertices of
`robberTerritoryVerts P H r` adjacent to `.inr c` in `P.pGraph`. -/
def adjVertsDummy (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) (c : P.C) : Set V :=
  {w ∈ robberTerritoryVerts P H r | P.pGraph.Adj (.inr c) (.inl w)}
theorem adjVertsDummy_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) (c : P.C) :
    adjVertsDummy P H r c = {w ∈ robberTerritoryVerts P H r | P.pGraph.Adj (.inr c) (.inl w)} :=
  rfl
@[grind =]
theorem mem_adjVertsDummy_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r : V} {c : P.C}
    {w : V} :
    w ∈ adjVertsDummy P H r c ↔ w ∈ robberTerritoryVerts P H r ∧ P.pGraph.Adj (.inr c) (.inl w) :=
  Iff.rfl

/-- Predicate stating that `x ∈ H` has a boundary neighbor in the robber territory
`robberTerritoryVerts P H r`. -/
def HasNeighborInRobber (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V)
    (x : V ⊕ P.C) : Prop :=
  x ∈ H ∧
    match x with
    | .inl v => (adjEdgesOrig P H r v).Nonempty
    | .inr c => (adjVertsDummy P H r c).Nonempty
theorem hasNeighborInRobber_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V)
    (x : V ⊕ P.C) :
    HasNeighborInRobber P H r x =
      (x ∈ H ∧
        match x with
        | .inl v => (adjEdgesOrig P H r v).Nonempty
        | .inr c => (adjVertsDummy P H r c).Nonempty) := rfl
@[simp, grind =]
theorem hasNeighborInRobber_inl_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r v : V} :
    HasNeighborInRobber P H r (.inl v) ↔ .inl v ∈ H ∧ (adjEdgesOrig P H r v).Nonempty := Iff.rfl
@[simp, grind =]
theorem hasNeighborInRobber_inr_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r : V}
    {c : P.C} :
    HasNeighborInRobber P H r (.inr c) ↔ .inr c ∈ H ∧ (adjVertsDummy P H r c).Nonempty := Iff.rfl

/-- Every vertex satisfying `HasNeighborInRobber P H r` belongs to `H`. -/
theorem HasNeighborInRobber.mem_H {P : PlanarizedOnePlane G} {H : Set (V ⊕ P.C)} {r : V}
    {x : V ⊕ P.C} (h : HasNeighborInRobber P H r x) : x ∈ H := h.1

/-- Set of vertices of `H` adjacent to the robber territory `robberTerritoryVerts P H r`. -/
def neighborsInRobber (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) : Set (V ⊕ P.C) :=
  {x | HasNeighborInRobber P H r x}
theorem neighborsInRobber_def (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    neighborsInRobber P H r = {x | HasNeighborInRobber P H r x} := rfl
@[simp, grind =]
theorem mem_neighborsInRobber_iff (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) {r : V}
    {x : V ⊕ P.C} :
    x ∈ neighborsInRobber P H r ↔ HasNeighborInRobber P H r x := Iff.rfl

/-- `neighborsInRobber P H r` is a subset of `H`. -/
theorem neighborsInRobber_subset (P : PlanarizedOnePlane G) (H : Set (V ⊕ P.C)) (r : V) :
    neighborsInRobber P H r ⊆ H :=
  fun _ hx ↦ hx.1

private lemma uncrossed_mem_adjEdgesOrig_left {P : PlanarizedOnePlane G} {H : Set (V ⊕ P.C)}
    {r v b : V} (hr : .inl r ∉ H) (hv : .inl v ∈ H) (hb : b ∈ robberTerritoryVerts P H r)
    (hvb : P.pGraph.Adj (.inl v) (.inl b)) :
    KiteEdge.uncrossed (P := P) v b hvb ∈ adjEdgesOrig P H r v := by
  refine ⟨Or.inl ⟨rfl, hb⟩, Set.ext fun x ↦ ?_⟩
  simp only [KiteEdge.traceVerts_uncrossed, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hxH⟩ ↦ hx.elim id fun hxb ↦
      (robberTerritoryVerts_disjoint_H P hr b hb (hxb ▸ hxH)).elim,
    fun hx ↦ ⟨Or.inl hx, hx ▸ hv⟩⟩

private lemma uncrossed_mem_adjEdgesOrig_right {P : PlanarizedOnePlane G} {H : Set (V ⊕ P.C)}
    {r a v : V} (hr : .inl r ∉ H) (hv : .inl v ∈ H) (ha : a ∈ robberTerritoryVerts P H r)
    (hav : P.pGraph.Adj (.inl a) (.inl v)) :
    KiteEdge.uncrossed (P := P) a v hav ∈ adjEdgesOrig P H r v := by
  refine ⟨Or.inr ⟨rfl, ha⟩, Set.ext fun x ↦ ?_⟩
  simp only [KiteEdge.traceVerts_uncrossed, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hxH⟩ ↦ hx.elim
      (fun hxa ↦ (robberTerritoryVerts_disjoint_H P hr a ha (hxa ▸ hxH)).elim) id,
    fun hx ↦ ⟨Or.inr hx, hx ▸ hv⟩⟩

/-- Adding a single boundary vertex `v` and its incident boundary edges `adjEdgesOrig P H r v` to
the robber territory preserves the absence of $\times$-crossings. -/
theorem add_vertex_hasNoXCrossing (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) {v : V} (hv : .inl v ∈ H) :
    HasNoXCrossingIn P (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r v) := by
  refine hasNoXCrossingIn_of_forall_hasKiteEdgeIn fun c h1 h2 ↦ ?_
  have hmem_edge : ∀ {e : KiteEdge P}, e ∈ robberTerritoryEdges P H r ∪ adjEdgesOrig P H r v →
      (e.fst ∈ robberTerritoryVerts P H r ∨ e.fst = v) ∧
      (e.snd ∈ robberTerritoryVerts P H r ∨ e.snd = v) := by
    rintro e (he | he)
    · exact ⟨Or.inl he.2.1, Or.inl he.2.2⟩
    · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inr h1, Or.inl h2⟩
      · exact ⟨Or.inl h2, Or.inr h1⟩
  have hmem : ∀ z ∈ (P.quad c).endpoints, z ∈ robberTerritoryVerts P H r ∨ z = v := by
    intro z hz
    rw [CrossingQuad.mem_endpoints_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (hmem_edge h1).1
    · exact (hmem_edge h1).2
    · exact (hmem_edge h2).1
    · exact (hmem_edge h2).2
  obtain ⟨a, b, hcons, hab⟩ := hK c
  refine ⟨a, b, hcons, hab, ?_⟩
  rcases hmem a hcons.left_mem_endpoints with haR | rfl <;>
    rcases hmem b hcons.right_mem_endpoints with hbR | rfl
  · exact Or.inl (uncrossed_mem_robberTerritoryEdges hr hab haR hbR)
  · exact Or.inr (uncrossed_mem_adjEdgesOrig_right hr hv haR hab)
  · exact Or.inr (uncrossed_mem_adjEdgesOrig_left hr hv hbR hab)
  · exact (hcons.ne rfl).elim

/-- In the robber territory augmented by the boundary edges of two vertices `a, b ∈ H`, any
$\times$-crossing must have `a` and `b` as consecutive endpoints. -/
theorem add_two_vertices_xCrossing_endpoints (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (H : Set (V ⊕ P.C)) {r : V} (hr : .inl r ∉ H) {a b : V} (ha : .inl a ∈ H) (hb : .inl b ∈ H)
    (c : P.C)
    (h1 : KiteEdge.crossedOne c ∈
      robberTerritoryEdges P H r ∪ adjEdgesOrig P H r a ∪ adjEdgesOrig P H r b)
    (h2 : KiteEdge.crossedTwo c ∈
      robberTerritoryEdges P H r ∪ adjEdgesOrig P H r a ∪ adjEdgesOrig P H r b)
    (hno : ¬ ∃ x y : V, (P.quad c).IsConsecutive x y ∧
      (graphOfEdges P
        (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r a ∪ adjEdgesOrig P H r b)).Adj x y) :
    (P.quad c).IsConsecutive a b := by
  let E := robberTerritoryEdges P H r ∪ adjEdgesOrig P H r a ∪ adjEdgesOrig P H r b
  have hmem_edge : ∀ {e : KiteEdge P}, e ∈ E →
      (e.fst ∈ robberTerritoryVerts P H r ∨ e.fst = a ∨ e.fst = b) ∧
      (e.snd ∈ robberTerritoryVerts P H r ∨ e.snd = a ∨ e.snd = b) := by
    rintro e ((he | he) | he)
    · exact ⟨Or.inl he.2.1, Or.inl he.2.2⟩
    · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inr (Or.inl h1), Or.inl h2⟩
      · exact ⟨Or.inl h2, Or.inr (Or.inl h1)⟩
    · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Or.inr (Or.inr h1), Or.inl h2⟩
      · exact ⟨Or.inl h2, Or.inr (Or.inr h1)⟩
  have hmem : ∀ z ∈ (P.quad c).endpoints,
      z ∈ robberTerritoryVerts P H r ∨ z = a ∨ z = b := by
    intro z hz
    rw [CrossingQuad.mem_endpoints_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (hmem_edge h1).1
    · exact (hmem_edge h1).2
    · exact (hmem_edge h2).1
    · exact (hmem_edge h2).2
  obtain ⟨x, y, hcons, hxy⟩ := hK c
  have hnot_in : KiteEdge.uncrossed (P := P) x y hxy ∉ E :=
    fun hmemE ↦ hno ⟨x, y, hcons, KiteEdge.uncrossed x y hxy, hmemE, rfl⟩
  rcases hmem x hcons.left_mem_endpoints with hxR | rfl | rfl <;>
    rcases hmem y hcons.right_mem_endpoints with hyR | rfl | rfl
  · exact (hnot_in <| Or.inl <| Or.inl <| uncrossed_mem_robberTerritoryEdges hr hxy hxR hyR).elim
  · exact (hnot_in <| Or.inl <| Or.inr <| uncrossed_mem_adjEdgesOrig_right hr ha hxR hxy).elim
  · exact (hnot_in <| Or.inr <| uncrossed_mem_adjEdgesOrig_right hr hb hxR hxy).elim
  · exact (hnot_in <| Or.inl <| Or.inr <| uncrossed_mem_adjEdgesOrig_left hr ha hyR hxy).elim
  · exact (hcons.ne rfl).elim
  · exact hcons
  · exact (hnot_in <| Or.inr <| uncrossed_mem_adjEdgesOrig_left hr hb hyR hxy).elim
  · exact hcons.symm
  · exact (hcons.ne rfl).elim

private lemma exists_hasNeighborInRobber_of_boundary_edge (P : PlanarizedOnePlane G)
    {H : Set (V ⊕ P.C)} {r u z : V} (hr : .inl r ∉ H) (e : KiteEdge P)
    (hp : e.edgePair = s(u, z)) (hu : u ∈ robberTerritoryVerts P H r)
    (hz : z ∉ robberTerritoryVerts P H r) :
    ∃ x ∈ e.traceVerts ∩ H, HasNeighborInRobber P H r x := by
  have he_ne : (e.traceVerts ∩ H).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h
    exact hz (mem_robberTerritoryVerts_of_adj P hu ⟨e, h, hp⟩)
  have huH : .inl u ∉ H := robberTerritoryVerts_disjoint_H P hr u hu
  have hu_ep : u = e.fst ∨ u = e.snd := by
    rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  by_cases hdummy : ∃ c : P.C, .inr c ∈ e.traceVerts ∩ H
  · obtain ⟨c, hc_tr, hcH⟩ := hdummy
    have hcross : e.crossing? = some c := (e.mem_traceVerts_inr_iff c).mp hc_tr
    have hadj : P.pGraph.Adj (.inr c) (.inl u) := by
      rcases hu_ep with rfl | rfl
      · exact e.dummy_adj_fst hcross
      · exact e.dummy_adj_snd hcross
    exact ⟨.inr c, ⟨hc_tr, hcH⟩, hcH, u, hu, hadj⟩
  · push Not at hdummy
    have hall : ∀ y ∈ e.traceVerts ∩ H, y = .inl z := by
      rintro (w | c) ⟨hy_tr, hyH⟩
      · have hw : w = e.fst ∨ w = e.snd := (e.mem_traceVerts_inl_iff w).mp hy_tr
        have hw' : w = u ∨ w = z := by
          rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw
          · exact hw.symm
        rcases hw' with rfl | rfl
        · exact (huH hyH).elim
        · rfl
      · exact (hdummy c ⟨hy_tr, hyH⟩).elim
    obtain ⟨y₀, hy₀⟩ := he_ne
    have hz_mem : .inl z ∈ e.traceVerts ∩ H := hall y₀ hy₀ ▸ hy₀
    have hinter : e.traceVerts ∩ H = {.inl z} := Set.ext fun y ↦ ⟨hall y, fun hy ↦ hy ▸ hz_mem⟩
    have hep : (e.fst = z ∧ e.snd ∈ robberTerritoryVerts P H r) ∨
        (e.snd = z ∧ e.fst ∈ robberTerritoryVerts P H r) := by
      rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, hu⟩
      · exact Or.inl ⟨rfl, hu⟩
    exact ⟨.inl z, hz_mem, hz_mem.2, e, hep, hinter⟩

/-- In a connected graph `G`, if `H` is nonempty and avoids `.inl r`, then some vertex of `H` has
a neighbor in the robber territory `robberTerritoryVerts P H r`. -/
theorem exists_hasNeighborInRobber (P : PlanarizedOnePlane G) (hconn : G.Connected)
    {H : Set (V ⊕ P.C)} (hH : H.Nonempty) {r : V} (hr : .inl r ∉ H) :
    ∃ x ∈ H, HasNeighborInRobber P H r x := by
  have hfrom_out : ∀ v₀ : V, v₀ ∉ robberTerritoryVerts P H r →
      ∃ x ∈ H, HasNeighborInRobber P H r x := by
    intro v₀ hv₀
    obtain ⟨w⟩ := hconn r v₀
    have hstep : ∀ {a b : V} (w : G.Walk a b),
        a ∈ robberTerritoryVerts P H r → b ∉ robberTerritoryVerts P H r →
        ∃ u z : V, u ∈ robberTerritoryVerts P H r ∧ z ∉ robberTerritoryVerts P H r ∧ G.Adj u z := by
      intro a b w
      induction w with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a c b hadj w' ih =>
        intro ha hb
        by_cases hc : c ∈ robberTerritoryVerts P H r
        · exact ih hc hb
        · exact ⟨a, c, ha, hc, hadj⟩
    obtain ⟨u, z, hu, hz, hadj⟩ := hstep w (mem_robberTerritoryVerts_self P H r) hv₀
    obtain ⟨e, -, hp⟩ :=
      show (graphOfEdges P Set.univ).Adj u z from (graphOfEdges_univ P).symm ▸ hadj
    obtain ⟨x, hx, hnb⟩ := exists_hasNeighborInRobber_of_boundary_edge P hr e hp hu hz
    exact ⟨x, hx.2, hnb⟩
  obtain ⟨x₀, hx₀⟩ := hH
  cases x₀ with
  | inl v₀ => exact hfrom_out v₀ fun hv₀ ↦ robberTerritoryVerts_disjoint_H P hr v₀ hv₀ hx₀
  | inr c₀ =>
    by_cases hu₁ : (P.quad c₀).u₁ ∈ robberTerritoryVerts P H r
    · exact ⟨.inr c₀, hx₀, hx₀, (P.quad c₀).u₁, hu₁, P.adj_u₁ c₀⟩
    · exact hfrom_out (P.quad c₀).u₁ hu₁

end Territories

/-! ### 3. Interface Invariance Lemmas -/

section InterfaceInvariance

variable {V : Type u} {G : SimpleGraph V}

/-- If `J ⊆ L`, `.inl r ∉ L`, and no vertex of `L \ J` has a neighbor in the robber territory
of `L`, then `L` and `J` define the same robber territory vertex set. -/
theorem robberTerritoryVerts_eq_of_no_extra_neighbor (P : PlanarizedOnePlane G)
    {J L : Set (V ⊕ P.C)} {r : V} (hJL : J ⊆ L) (hrL : .inl r ∉ L)
    (hno : ∀ x ∈ L \ J, ¬ HasNeighborInRobber P L r x) :
    robberTerritoryVerts P L r = robberTerritoryVerts P J r := by
  refine Set.Subset.antisymm (robberTerritoryVerts_anti P hJL r) fun v ⟨w⟩ ↦ ?_
  have hwalk : ∀ {a b : V} (w : (robberAmbientGraph P J).Walk a b),
      a ∈ robberTerritoryVerts P L r → b ∈ robberTerritoryVerts P L r := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a c b hadj w' ih =>
      intro haL
      refine ih ?_
      by_contra hcL
      obtain ⟨e, heJ, hp⟩ := hadj
      obtain ⟨x, hx, hnb⟩ := exists_hasNeighborInRobber_of_boundary_edge P hrL e hp haL hcL
      exact hno x ⟨hx.2, Set.disjoint_left.mp heJ hx.1⟩ hnb
  exact hwalk w (mem_robberTerritoryVerts_self P L r)

/-- Under the interface condition on `J ⊆ L`, `L` and `J` define the same robber territory
kite edges. -/
theorem robberTerritoryEdges_eq_of_no_extra_neighbor (P : PlanarizedOnePlane G)
    {J L : Set (V ⊕ P.C)} {r : V} (hJL : J ⊆ L) (hrL : .inl r ∉ L)
    (hno : ∀ x ∈ L \ J, ¬ HasNeighborInRobber P L r x) :
    robberTerritoryEdges P L r = robberTerritoryEdges P J r := by
  have hV : robberTerritoryVerts P L r = robberTerritoryVerts P J r :=
    robberTerritoryVerts_eq_of_no_extra_neighbor P hJL hrL hno
  refine Set.Subset.antisymm (robberTerritoryEdges_anti P hJL r) fun e ⟨heJ, hfst, hsnd⟩ ↦ ?_
  have hfstL : e.fst ∈ robberTerritoryVerts P L r := hV.symm ▸ hfst
  have hsndL : e.snd ∈ robberTerritoryVerts P L r := hV.symm ▸ hsnd
  refine ⟨?_, hfstL, hsndL⟩
  rw [mem_nonCopEdges_iff, Set.disjoint_left]
  rintro (w | c) hy_tr hyL
  · rcases (e.mem_traceVerts_inl_iff w).mp hy_tr with rfl | rfl
    · exact robberTerritoryVerts_disjoint_H P hrL e.fst hfstL hyL
    · exact robberTerritoryVerts_disjoint_H P hrL e.snd hsndL hyL
  · have hcross : e.crossing? = some c := (e.mem_traceVerts_inr_iff c).mp hy_tr
    exact hno (.inr c) ⟨hyL, Set.disjoint_left.mp heJ hy_tr⟩
      ⟨hyL, e.fst, hfstL, e.dummy_adj_fst hcross⟩

/-- Under the interface condition on `J ⊆ L`, `L` and `J` define the same robber territory
graph. -/
theorem robberTerritory_eq_of_no_extra_neighbor (P : PlanarizedOnePlane G)
    {J L : Set (V ⊕ P.C)} {r : V} (hJL : J ⊆ L) (hrL : .inl r ∉ L)
    (hno : ∀ x ∈ L \ J, ¬ HasNeighborInRobber P L r x) :
    robberTerritory P L r = robberTerritory P J r := by
  simp only [robberTerritory, robberTerritoryEdges_eq_of_no_extra_neighbor P hJL hrL hno]

/-- Under the interface condition on `J ⊆ L`, boundary edges of any original vertex `.inl v ∈ J`
are the same with respect to `L` and `J`. -/
theorem adjEdgesOrig_eq_of_no_extra_neighbor (P : PlanarizedOnePlane G)
    {J L : Set (V ⊕ P.C)} {r v : V} (hJL : J ⊆ L) (hrL : .inl r ∉ L)
    (hno : ∀ x ∈ L \ J, ¬ HasNeighborInRobber P L r x) (hvJ : .inl v ∈ J) :
    adjEdgesOrig P L r v = adjEdgesOrig P J r v := by
  have hV : robberTerritoryVerts P L r = robberTerritoryVerts P J r :=
    robberTerritoryVerts_eq_of_no_extra_neighbor P hJL hrL hno
  ext e
  simp only [mem_adjEdgesOrig_iff, hV]
  refine and_congr_right fun hep ↦ ?_
  have hv_tr : .inl v ∈ e.traceVerts := by
    rcases hep with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact e.inl_fst_mem_traceVerts
    · exact e.inl_snd_mem_traceVerts
  constructor
  · intro hinterL
    refine Set.ext fun y ↦ ⟨fun ⟨hy_tr, hyJ⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hyL : y ∈ e.traceVerts ∩ L := ⟨hy_tr, hJL hyJ⟩
      rwa [hinterL] at hyL
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hv_tr, hvJ⟩
  · intro hinterJ
    refine Set.ext fun y ↦ ⟨fun ⟨hy_tr, hyL⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [Set.mem_singleton_iff]
      cases y with
      | inl w =>
        rcases (e.mem_traceVerts_inl_iff w).mp hy_tr with rfl | rfl
        · rcases hep with ⟨rfl, _⟩ | ⟨_, hfst⟩
          · rfl
          · exact (robberTerritoryVerts_disjoint_H P hrL e.fst (hV.symm ▸ hfst) hyL).elim
        · rcases hep with ⟨_, hsnd⟩ | ⟨rfl, _⟩
          · exact (robberTerritoryVerts_disjoint_H P hrL e.snd (hV.symm ▸ hsnd) hyL).elim
          · rfl
      | inr c =>
        exfalso
        have hcross : e.crossing? = some c := (e.mem_traceVerts_inr_iff c).mp hy_tr
        have hcJ : .inr c ∉ J := fun hcJ ↦ by
          have hmem : (.inr c : V ⊕ P.C) ∈ e.traceVerts ∩ J := ⟨hy_tr, hcJ⟩
          rw [hinterJ, Set.mem_singleton_iff] at hmem; cases hmem
        rcases hep with ⟨_, hsnd⟩ | ⟨_, hfst⟩
        · exact hno (.inr c) ⟨hyL, hcJ⟩ ⟨hyL, e.snd, hV.symm ▸ hsnd, e.dummy_adj_snd hcross⟩
        · exact hno (.inr c) ⟨hyL, hcJ⟩ ⟨hyL, e.fst, hV.symm ▸ hfst, e.dummy_adj_fst hcross⟩
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hv_tr, hJL hvJ⟩

/-- Under the interface condition on `J ⊆ L`, dummy boundary neighbors coincide for `L` and `J`. -/
theorem adjVertsDummy_eq_of_no_extra_neighbor (P : PlanarizedOnePlane G)
    {J L : Set (V ⊕ P.C)} {r : V} (hJL : J ⊆ L) (hrL : .inl r ∉ L)
    (hno : ∀ x ∈ L \ J, ¬ HasNeighborInRobber P L r x) (c : P.C) :
    adjVertsDummy P L r c = adjVertsDummy P J r c := by
  simp only [adjVertsDummy, robberTerritoryVerts_eq_of_no_extra_neighbor P hJL hrL hno]

/-- Under the interface condition on `J ⊆ L`, a vertex `x ∈ J` has a neighbor in the robber
territory with respect to `L` iff it does with respect to `J`. -/
theorem hasNeighborInRobber_iff_of_subset (P : PlanarizedOnePlane G)
    {J L : Set (V ⊕ P.C)} {r : V} (hJL : J ⊆ L) (hrL : .inl r ∉ L)
    (hno : ∀ x ∈ L \ J, ¬ HasNeighborInRobber P L r x) {x : V ⊕ P.C} (hx : x ∈ J) :
    HasNeighborInRobber P L r x ↔ HasNeighborInRobber P J r x := by
  cases x with
  | inl v =>
    simp only [hasNeighborInRobber_inl_iff,
      adjEdgesOrig_eq_of_no_extra_neighbor P hJL hrL hno hx]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ ⟨hJL hx, h⟩⟩
  | inr c =>
    simp only [hasNeighborInRobber_inr_iff,
      adjVertsDummy_eq_of_no_extra_neighbor P hJL hrL hno c]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ ⟨hJL hx, h⟩⟩

/-- Under the interface condition on `J ⊆ L`, `L` and `J` have the exact same set of vertices
adjacent to the robber territory. -/
theorem neighborsInRobber_eq_of_no_extra_neighbor (P : PlanarizedOnePlane G)
    {J L : Set (V ⊕ P.C)} {r : V} (hJL : J ⊆ L) (hrL : .inl r ∉ L)
    (hno : ∀ x ∈ L \ J, ¬ HasNeighborInRobber P L r x) :
    neighborsInRobber P L r = neighborsInRobber P J r := by
  ext x
  simp only [mem_neighborsInRobber_iff]
  refine ⟨fun hL ↦ ?_, fun hJ ↦ (hasNeighborInRobber_iff_of_subset P hJL hrL hno hJ.1).mpr hJ⟩
  have hxJ : x ∈ J := by_contra fun hxJ ↦ hno x ⟨hL.1, hxJ⟩ hL
  exact (hasNeighborInRobber_iff_of_subset P hJL hrL hno hxJ).mp hL

/-- Interface update lemma: when `J ⊆ L` interfaces `L` with the robber territory at `r`, and a
new guarded set `Q` covers every vertex of `J` that has a neighbor in the robber territory, then
after moving the robber to `r' ∈ robberTerritoryVerts P (L ∪ Q) r` avoiding `L ∪ Q`, `Q` interfaces
`L ∪ Q` with the new robber territory at `r'`. -/
theorem interface_update (P : PlanarizedOnePlane G) {J L Q : Set (V ⊕ P.C)} {r r' : V}
    (hJL : J ⊆ L)
    (hI3_no : ∀ x ∈ L \ J, ¬ HasNeighborInRobber P L r x)
    (hcover : ∀ x ∈ J, HasNeighborInRobber P J r x → x ∈ Q)
    (hr' : r' ∈ robberTerritoryVerts P (L ∪ Q) r)
    (hr'LQ : .inl r' ∉ L ∪ Q) :
    robberTerritoryVerts P (L ∪ Q) r' = robberTerritoryVerts P Q r' ∧
      ∀ x ∈ (L ∪ Q) \ Q, ¬ HasNeighborInRobber P (L ∪ Q) r' x := by
  have hrLQ : .inl r ∉ L ∪ Q := robberTerritoryVerts_disjoint_H P hr'LQ r hr'.symm
  have hrL : .inl r ∉ L := fun h ↦ hrLQ (Or.inl h)
  have hR_sub : robberTerritoryVerts P (L ∪ Q) r' ⊆ robberTerritoryVerts P L r := by
    rw [robberTerritoryVerts_eq_of_mem P hr']
    exact robberTerritoryVerts_anti P Set.subset_union_left r
  have hno_new : ∀ x ∈ (L ∪ Q) \ Q, ¬ HasNeighborInRobber P (L ∪ Q) r' x := by
    rintro x ⟨hxLQ, hxQ⟩ hnb
    have hxL : x ∈ L := hxLQ.resolve_right hxQ
    have hnbL : HasNeighborInRobber P L r x := by
      cases x with
      | inr c =>
        obtain ⟨_, w, hw, hadj⟩ := hnb
        exact ⟨hxL, w, hR_sub hw, hadj⟩
      | inl v =>
        obtain ⟨_, e, hep, hinterLQ⟩ := hnb
        have hepL : (e.fst = v ∧ e.snd ∈ robberTerritoryVerts P L r) ∨
            (e.snd = v ∧ e.fst ∈ robberTerritoryVerts P L r) := by
          rcases hep with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, hR_sub h2⟩
          · exact Or.inr ⟨h1, hR_sub h2⟩
        have hv_tr : .inl v ∈ e.traceVerts := by
          rcases hepL with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact e.inl_fst_mem_traceVerts
          · exact e.inl_snd_mem_traceVerts
        have hinterL : e.traceVerts ∩ L = {.inl v} := by
          refine Set.ext fun y ↦ ⟨fun ⟨hy_tr, hyL⟩ ↦ ?_, fun hy ↦ ?_⟩
          · have hyLQ : y ∈ e.traceVerts ∩ (L ∪ Q) := ⟨hy_tr, Or.inl hyL⟩
            rwa [hinterLQ] at hyLQ
          · rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hv_tr, hxL⟩
        exact ⟨hxL, e, hepL, hinterL⟩
    by_cases hxJ : x ∈ J
    · exact hxQ (hcover x hxJ ((hasNeighborInRobber_iff_of_subset P hJL hrL hI3_no hxJ).mp hnbL))
    · exact hI3_no x ⟨hxL, hxJ⟩ hnbL
  exact ⟨robberTerritoryVerts_eq_of_no_extra_neighbor P Set.subset_union_right hr'LQ hno_new,
    hno_new⟩

end InterfaceInvariance

/-! ### 4. Lifting Walks in `graphOfEdges` to Simple Paths in `P.pGraph` -/

section WalkLifting

variable {V : Type u} {G : SimpleGraph V}

/-- Lift a single kite edge witnessing `s(x, y)` to a 1-step (if uncrossed) or 2-step (if crossed)
walk in `P.pGraph` from `.inl x` to `.inl y`. -/
def KiteEdge.toWalk {P : PlanarizedOnePlane G} {x y : V} (e : KiteEdge P)
    (hp : e.edgePair = s(x, y)) : P.pGraph.Walk (.inl x) (.inl y) :=
  match e, hp with
  | .uncrossed u v h, hp =>
    SimpleGraph.Walk.cons
      (show P.pGraph.Adj (.inl x) (.inl y) by
        rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact h.symm) .nil
  | .crossedOne c, hp =>
    SimpleGraph.Walk.cons
      (show P.pGraph.Adj (.inl x) (.inr c) by
        rw [P.adj_dummy_iff]
        rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [← h1]; exact (P.quad c).u₁_mem_endpoints
        · rw [← h2]; exact (P.quad c).v₁_mem_endpoints)
      (SimpleGraph.Walk.cons
        (show P.pGraph.Adj (.inr c) (.inl y) by
          rw [P.dummy_adj_iff]
          rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact (P.quad c).v₁_mem_endpoints
          · rw [← h1]; exact (P.quad c).u₁_mem_endpoints) .nil)
  | .crossedTwo c, hp =>
    SimpleGraph.Walk.cons
      (show P.pGraph.Adj (.inl x) (.inr c) by
        rw [P.adj_dummy_iff]
        rcases Sym2.eq_iff.mp hp with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [← h1]; exact (P.quad c).u₂_mem_endpoints
        · rw [← h2]; exact (P.quad c).v₂_mem_endpoints)
      (SimpleGraph.Walk.cons
        (show P.pGraph.Adj (.inr c) (.inl y) by
          rw [P.dummy_adj_iff]
          rcases Sym2.eq_iff.mp hp with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [← h2]; exact (P.quad c).v₂_mem_endpoints
          · rw [← h1]; exact (P.quad c).u₂_mem_endpoints) .nil)

/-- The vertices supported by `e.toWalk hp` are precisely `e.traceVerts`. -/
theorem KiteEdge.mem_toWalk_support_iff {P : PlanarizedOnePlane G} {x y : V} (e : KiteEdge P)
    (hp : e.edgePair = s(x, y)) (z : V ⊕ P.C) :
    z ∈ (e.toWalk hp).support ↔ z ∈ e.traceVerts := by
  cases e with
  | uncrossed u v h =>
    simp only [toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, traceVerts_uncrossed, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  | crossedOne c =>
    simp only [toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, traceVerts_crossedOne, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [← h1, ← h2]; tauto)
  | crossedTwo c =>
    simp only [toWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, traceVerts_crossedTwo, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [← h1, ← h2]; tauto)

/-- An original vertex `.inl w` appears in `e.toWalk hp` iff `w = x` or `w = y`. -/
theorem KiteEdge.inl_mem_toWalk_support_iff {P : PlanarizedOnePlane G} {x y : V} (e : KiteEdge P)
    (hp : e.edgePair = s(x, y)) (w : V) :
    .inl w ∈ (e.toWalk hp).support ↔ w = x ∨ w = y := by
  rw [e.mem_toWalk_support_iff hp, e.mem_traceVerts_inl_iff]
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- A dummy vertex `.inr c` appears in `e.toWalk hp` iff `e.crossing? = some c`. -/
theorem KiteEdge.inr_mem_toWalk_support_iff {P : PlanarizedOnePlane G} {x y : V} (e : KiteEdge P)
    (hp : e.edgePair = s(x, y)) (c : P.C) :
    .inr c ∈ (e.toWalk hp).support ↔ e.crossing? = some c := by
  rw [e.mem_toWalk_support_iff hp, e.mem_traceVerts_inr_iff]

/-- Lift a single adjacency step in `graphOfEdges P E` to a walk in `P.pGraph` by selecting a
witnessing kite edge in `E`. -/
noncomputable def liftEdge (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)} {x y : V}
    (h : (graphOfEdges P E).Adj x y) : P.pGraph.Walk (.inl x) (.inl y) :=
  (Classical.choose h).toWalk (Classical.choose_spec h).2

/-- Every vertex in `liftEdge P h` belongs to `e.traceVerts` for a witnessing edge `e ∈ E` with
`e.edgePair = s(x, y)`. -/
theorem exists_edge_of_mem_liftEdge_support (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {x y : V} (h : (graphOfEdges P E).Adj x y) {z : V ⊕ P.C}
    (hz : z ∈ (liftEdge P h).support) :
    ∃ e ∈ E, e.edgePair = s(x, y) ∧ z ∈ e.traceVerts :=
  ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2,
    ((Classical.choose h).mem_toWalk_support_iff (Classical.choose_spec h).2 z).mp hz⟩

/-- An original vertex `.inl w` appears in `liftEdge P h` iff `w = x` or `w = y`. -/
theorem inl_mem_liftEdge_support_iff (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)} {x y : V}
    (h : (graphOfEdges P E).Adj x y) (w : V) :
    .inl w ∈ (liftEdge P h).support ↔ w = x ∨ w = y :=
  (Classical.choose h).inl_mem_toWalk_support_iff (Classical.choose_spec h).2 w

/-- Lift a walk in `graphOfEdges P E` to a walk in `P.pGraph` by lifting each edge step. -/
noncomputable def liftWalk (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)} :
    ∀ {a b : V}, (graphOfEdges P E).Walk a b → P.pGraph.Walk (.inl a) (.inl b)
  | _, _, .nil => .nil
  | _, _, .cons h w => (liftEdge P h).append (liftWalk P w)

/-- Shortcut a lifted walk in `P.pGraph` to a simple path with the same endpoints. -/
noncomputable def shortcutLiftWalk (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)} {a b : V}
    (w : (graphOfEdges P E).Walk a b) : P.pGraph.Walk (.inl a) (.inl b) :=
  let _ := Classical.decEq (V ⊕ P.C)
  ((liftWalk P w).toPath : P.pGraph.Walk (.inl a) (.inl b))

/-- `shortcutLiftWalk P w` is a simple path in `P.pGraph`. -/
theorem shortcutLiftWalk_isPath (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)} {a b : V}
    (w : (graphOfEdges P E).Walk a b) :
    (shortcutLiftWalk P w).IsPath := by
  let _ := Classical.decEq (V ⊕ P.C)
  exact (liftWalk P w).toPath.2

/-- The support of `shortcutLiftWalk P w` is a sublist of the support of `liftWalk P w`. -/
theorem shortcutLiftWalk_support_sublist (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {a b : V} (w : (graphOfEdges P E).Walk a b) :
    List.Sublist (shortcutLiftWalk P w).support (liftWalk P w).support := by
  let _ := Classical.decEq (V ⊕ P.C)
  exact SimpleGraph.Walk.support_bypass_sublist_support (liftWalk P w)

/-- Every vertex of `shortcutLiftWalk P w` appears in `liftWalk P w`. -/
theorem shortcutLiftWalk_support_subset (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {a b : V} (w : (graphOfEdges P E).Walk a b) :
    ∀ x ∈ (shortcutLiftWalk P w).support, x ∈ (liftWalk P w).support :=
  fun _ hx ↦ (shortcutLiftWalk_support_sublist P w).subset hx

/-- An original vertex `.inl z` appears in `liftWalk P w` iff `z` appears in `w.support`. -/
theorem inl_mem_liftWalk_support_iff (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {a b : V} (w : (graphOfEdges P E).Walk a b) (z : V) :
    .inl z ∈ (liftWalk P w).support ↔ z ∈ w.support := by
  induction w with
  | nil => simp [liftWalk]
  | @cons a c b h w' ih =>
    simp only [liftWalk, SimpleGraph.Walk.mem_support_append_iff, inl_mem_liftEdge_support_iff,
      ih, SimpleGraph.Walk.support_cons, List.mem_cons]
    have hc : c ∈ w'.support := w'.start_mem_support
    refine ⟨?_, ?_⟩
    · rintro ((rfl | rfl) | hz)
      · exact Or.inl rfl
      · exact Or.inr hc
      · exact Or.inr hz
    · rintro (rfl | hz)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hz

/-- Every original vertex `.inl z` in `shortcutLiftWalk P w` lies in `w.support`. -/
theorem mem_support_of_inl_mem_shortcutLiftWalk_support (P : PlanarizedOnePlane G)
    {E : Set (KiteEdge P)} {a b : V} (w : (graphOfEdges P E).Walk a b) {z : V}
    (hz : .inl z ∈ (shortcutLiftWalk P w).support) :
    z ∈ w.support :=
  (inl_mem_liftWalk_support_iff P w z).mp (shortcutLiftWalk_support_subset P w (.inl z) hz)

/-- Every vertex of `liftWalk P w` is either the start vertex `.inl a` or belongs to the trace of
an edge `e ∈ E` used in `w`. -/
theorem mem_liftWalk_support_imp_exists_edge (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {a b : V} (w : (graphOfEdges P E).Walk a b) {x : V ⊕ P.C}
    (hx : x ∈ (liftWalk P w).support) :
    x = .inl a ∨
      ∃ e ∈ E, x ∈ e.traceVerts ∧ e.fst ∈ w.support ∧ e.snd ∈ w.support ∧
        e.edgePair ∈ w.edges := by
  induction w with
  | nil =>
    simp only [liftWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact Or.inl hx
  | @cons a c b h w' ih =>
    have hfirst : ∀ {y : V ⊕ P.C}, y ∈ (liftEdge P h).support →
        ∃ e ∈ E, y ∈ e.traceVerts ∧ e.fst ∈ (SimpleGraph.Walk.cons h w').support ∧
          e.snd ∈ (SimpleGraph.Walk.cons h w').support ∧
          e.edgePair ∈ (SimpleGraph.Walk.cons h w').edges := by
      intro y hy
      obtain ⟨e, heE, hp, htr⟩ := exists_edge_of_mem_liftEdge_support P h hy
      have ha_mem : a ∈ (SimpleGraph.Walk.cons h w').support := by simp
      have hc_mem : c ∈ (SimpleGraph.Walk.cons h w').support := by simp [w'.start_mem_support]
      refine ⟨e, heE, htr, ?_, ?_, by simp [hp]⟩ <;>
        rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    simp only [liftWalk, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hx1 | hx2
    · exact Or.inr (hfirst hx1)
    · rcases ih hx2 with rfl | ⟨e, heE, htr, hfst, hsnd, hedge⟩
      · exact Or.inr (hfirst (liftEdge P h).end_mem_support)
      · exact Or.inr ⟨e, heE, htr, List.mem_cons_of_mem a hfst, List.mem_cons_of_mem a hsnd,
          List.mem_cons_of_mem s(a, c) hedge⟩

/-- Every dummy vertex `.inr c` in `liftWalk P w` comes from a crossed edge `e ∈ E` used in `w`
whose endpoints both lie in `w.support`. -/
theorem exists_crossed_edge_of_inr_mem_liftWalk_support (P : PlanarizedOnePlane G)
    {E : Set (KiteEdge P)} {a b : V} (w : (graphOfEdges P E).Walk a b) {c : P.C}
    (hc : .inr c ∈ (liftWalk P w).support) :
    ∃ e ∈ E, e.crossing? = some c ∧ e.fst ∈ w.support ∧ e.snd ∈ w.support ∧
      e.edgePair ∈ w.edges := by
  rcases mem_liftWalk_support_imp_exists_edge P w hc with h | ⟨e, heE, htr, hfst, hsnd, hedge⟩
  · cases h
  · exact ⟨e, heE, (e.mem_traceVerts_inr_iff c).mp htr, hfst, hsnd, hedge⟩

/-- Every dummy vertex `.inr c` in `shortcutLiftWalk P w` comes from a crossed edge `e ∈ E` used
in `w` whose endpoints both lie in `w.support`. -/
theorem exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support (P : PlanarizedOnePlane G)
    {E : Set (KiteEdge P)} {a b : V} (w : (graphOfEdges P E).Walk a b) {c : P.C}
    (hc : .inr c ∈ (shortcutLiftWalk P w).support) :
    ∃ e ∈ E, e.crossing? = some c ∧ e.fst ∈ w.support ∧ e.snd ∈ w.support ∧
      e.edgePair ∈ w.edges :=
  exists_crossed_edge_of_inr_mem_liftWalk_support P w
    (shortcutLiftWalk_support_subset P w (.inr c) hc)

/-- If every edge in `E` meets `S` only within `T`, and `.inl a ∈ S → .inl a ∈ T`, then
`liftWalk P w` meets `S` only within `T`. -/
theorem liftWalk_support_inter_subset (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {S T : Set (V ⊕ P.C)} {a b : V} (w : (graphOfEdges P E).Walk a b)
    (ha : .inl a ∈ S → .inl a ∈ T) (hE : ∀ e ∈ E, e.traceVerts ∩ S ⊆ T) :
    ∀ x ∈ (liftWalk P w).support, x ∈ S → x ∈ T := by
  intro x hx hxS
  rcases mem_liftWalk_support_imp_exists_edge P w hx with rfl | ⟨e, heE, htr, -, -, -⟩
  · exact ha hxS
  · exact hE e heE ⟨htr, hxS⟩

/-- If every edge in `E` meets `S` only within `T`, and `.inl a ∈ S → .inl a ∈ T`, then
`shortcutLiftWalk P w` meets `S` only within `T`. -/
theorem shortcutLiftWalk_support_inter_subset (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {S T : Set (V ⊕ P.C)} {a b : V} (w : (graphOfEdges P E).Walk a b)
    (ha : .inl a ∈ S → .inl a ∈ T) (hE : ∀ e ∈ E, e.traceVerts ∩ S ⊆ T) :
    ∀ x ∈ (shortcutLiftWalk P w).support, x ∈ S → x ∈ T :=
  fun x hx hxS ↦
    liftWalk_support_inter_subset P w ha hE x (shortcutLiftWalk_support_subset P w x hx) hxS

/-- If every edge in `E` is disjoint from `S` and `.inl a ∉ S`, then `liftWalk P w` avoids `S`. -/
theorem liftWalk_disjoint_of_edges_disjoint (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {S : Set (V ⊕ P.C)} {a b : V} (w : (graphOfEdges P E).Walk a b)
    (ha : .inl a ∉ S) (hE : ∀ e ∈ E, Disjoint e.traceVerts S) :
    ∀ x ∈ (liftWalk P w).support, x ∉ S :=
  fun x hx hxS ↦
    liftWalk_support_inter_subset (T := (∅ : Set (V ⊕ P.C))) P w (fun h ↦ (ha h).elim)
      (fun e heE _ ⟨hy1, hy2⟩ ↦ Set.disjoint_left.mp (hE e heE) hy1 hy2) x hx hxS

/-- If every edge in `E` is disjoint from `S` and `.inl a ∉ S`, then `shortcutLiftWalk P w`
avoids `S`. -/
theorem shortcutLiftWalk_disjoint_of_edges_disjoint (P : PlanarizedOnePlane G)
    {E : Set (KiteEdge P)} {S : Set (V ⊕ P.C)} {a b : V} (w : (graphOfEdges P E).Walk a b)
    (ha : .inl a ∉ S) (hE : ∀ e ∈ E, Disjoint e.traceVerts S) :
    ∀ x ∈ (shortcutLiftWalk P w).support, x ∉ S :=
  fun x hx ↦
    liftWalk_disjoint_of_edges_disjoint P w ha hE x (shortcutLiftWalk_support_subset P w x hx)

/-- If every edge in `E` meets `S` only at `x₀` and `.inl a ∈ S → .inl a = x₀`, then
`shortcutLiftWalk P w` meets `S` only at `x₀`. -/
theorem shortcutLiftWalk_inter_subset_singleton (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {S : Set (V ⊕ P.C)} {x₀ : V ⊕ P.C} {a b : V} (w : (graphOfEdges P E).Walk a b)
    (ha : .inl a ∈ S → .inl a = x₀) (hE : ∀ e ∈ E, e.traceVerts ∩ S ⊆ {x₀}) :
    ∀ x ∈ (shortcutLiftWalk P w).support, x ∈ S → x = x₀ :=
  shortcutLiftWalk_support_inter_subset (T := {x₀}) P w ha hE

/-- Any lifted walk inside `robberTerritory P H r` starting at `a ∈ robberTerritoryVerts P H r`
(with `.inl r ∉ H`) is completely disjoint from `H`. -/
theorem shortcutLiftWalk_robberTerritory_disjoint (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)}
    {r a b : V} (hr : .inl r ∉ H) (ha : a ∈ robberTerritoryVerts P H r)
    (w : (robberTerritory P H r).Walk a b) :
    ∀ x ∈ (shortcutLiftWalk P w).support, x ∉ H :=
  shortcutLiftWalk_disjoint_of_edges_disjoint P w
    (robberTerritoryVerts_disjoint_H P hr a ha) fun _ he ↦ he.1

/-- Any lifted walk in the robber territory augmented by `adjEdgesOrig P H r v` (starting at `v`
or in the robber territory) meets `H` only at `.inl v`. -/
theorem shortcutLiftWalk_add_vertex_inter_subset (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)}
    {r v a b : V} (hr : .inl r ∉ H) (ha : a ∈ robberTerritoryVerts P H r ∨ a = v)
    (w : (graphOfEdges P (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r v)).Walk a b) :
    ∀ x ∈ (shortcutLiftWalk P w).support, x ∈ H → x = .inl v := by
  refine shortcutLiftWalk_inter_subset_singleton P w ?_ ?_
  · intro haH
    rcases ha with haR | rfl
    · exact (robberTerritoryVerts_disjoint_H P hr a haR haH).elim
    · rfl
  · rintro e (he | he) y ⟨hy_tr, hyH⟩
    · exact (Set.disjoint_left.mp he.1 hy_tr hyH).elim
    · have : y ∈ e.traceVerts ∩ H := ⟨hy_tr, hyH⟩
      rwa [he.2] at this

/-- Any lifted walk in the robber territory augmented by `adjEdgesOrig P H r a` and
`adjEdgesOrig P H r b` (starting at `a`, `b`, or in the robber territory) meets `H` only in
`{.inl a, .inl b}`. -/
theorem shortcutLiftWalk_add_two_vertices_inter_subset (P : PlanarizedOnePlane G)
    {H : Set (V ⊕ P.C)} {r a b u v : V} (hr : .inl r ∉ H)
    (hu : u ∈ robberTerritoryVerts P H r ∨ u = a ∨ u = b)
    (w : (graphOfEdges P
      (robberTerritoryEdges P H r ∪ adjEdgesOrig P H r a ∪ adjEdgesOrig P H r b)).Walk u v) :
    ∀ x ∈ (shortcutLiftWalk P w).support, x ∈ H → x = .inl a ∨ x = .inl b := by
  refine shortcutLiftWalk_support_inter_subset (T := {.inl a, .inl b}) P w ?_ ?_
  · intro huH
    rcases hu with huR | rfl | rfl
    · exact (robberTerritoryVerts_disjoint_H P hr u huR huH).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro e ((he | he) | he) y ⟨hy_tr, hyH⟩
    · exact (Set.disjoint_left.mp he.1 hy_tr hyH).elim
    · have : y ∈ e.traceVerts ∩ H := ⟨hy_tr, hyH⟩
      rw [he.2, Set.mem_singleton_iff] at this
      exact Or.inl this
    · have : y ∈ e.traceVerts ∩ H := ⟨hy_tr, hyH⟩
      rw [he.2, Set.mem_singleton_iff] at this
      exact Or.inr this

/-- If every kite edge in `E` has at least one endpoint in `R` and neither `a₀` nor `b₀` lies in
`R`, then `s(.inl a₀, .inl b₀)` is not an edge of `liftWalk P w`. -/
theorem not_mem_liftWalk_edges_inl_pair (P : PlanarizedOnePlane G) {E : Set (KiteEdge P)}
    {R : Set V} (hE_R : ∀ e ∈ E, e.fst ∈ R ∨ e.snd ∈ R) {a₀ b₀ : V} (ha₀ : a₀ ∉ R)
    (hb₀ : b₀ ∉ R) {s t : V} (w : (graphOfEdges P E).Walk s t) :
    s((.inl a₀ : V ⊕ P.C), .inl b₀) ∉ (liftWalk P w).edges := by
  have hnot_toWalk : ∀ {x y : V} (e : KiteEdge P) (he : e ∈ E) (hp : e.edgePair = s(x, y)),
      s((.inl a₀ : V ⊕ P.C), .inl b₀) ∉ (e.toWalk hp).edges := by
    intro x y e he hp hmem
    cases e with
    | crossedOne c =>
      simp only [KiteEdge.toWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
        · cases h
        · cases h
      · rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨_, h⟩
        · cases h
        · cases h
    | crossedTwo c =>
      simp only [KiteEdge.toWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
        · cases h
        · cases h
      · rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨_, h⟩
        · cases h
        · cases h
    | uncrossed u v huv =>
      simp only [KiteEdge.toWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hxy : s(a₀, b₀) = s(x, y) := by
        rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Sum.inl.inj h1, Sum.inl.inj h2]
        · rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap]
      have huv_eq : s(u, v) = s(a₀, b₀) := hp.trans hxy.symm
      rcases hE_R (.uncrossed u v huv) he with huR | hvR
      · rcases Sym2.eq_iff.mp huv_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact ha₀ huR
        · exact hb₀ huR
      · rcases Sym2.eq_iff.mp huv_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hb₀ hvR
        · exact ha₀ hvR
  induction w with
  | nil => simp [liftWalk]
  | @cons s m t h w' ih =>
    simp only [liftWalk, SimpleGraph.Walk.edges_append, List.mem_append, not_or]
    exact ⟨hnot_toWalk (Classical.choose h) (Classical.choose_spec h).1
      (Classical.choose_spec h).2, ih⟩

/-- If every kite edge in `E` has at least one endpoint in `R` and neither `a₀` nor `b₀` lies in
`R`, then `s(.inl a₀, .inl b₀)` is not an edge of `shortcutLiftWalk P w`. -/
theorem not_mem_shortcutLiftWalk_edges_inl_pair (P : PlanarizedOnePlane G)
    {E : Set (KiteEdge P)} {R : Set V} (hE_R : ∀ e ∈ E, e.fst ∈ R ∨ e.snd ∈ R) {a₀ b₀ : V}
    (ha₀ : a₀ ∉ R) (hb₀ : b₀ ∉ R) {s t : V} (w : (graphOfEdges P E).Walk s t) :
    s((.inl a₀ : V ⊕ P.C), .inl b₀) ∉ (shortcutLiftWalk P w).edges := by
  intro hmem
  let _ := Classical.decEq (V ⊕ P.C)
  have hsub := SimpleGraph.Walk.edges_toPath_subset_edges (liftWalk P w)
  exact not_mem_liftWalk_edges_inl_pair P hE_R ha₀ hb₀ w (hsub hmem)

end WalkLifting

end Papers.arxiv_2409_16279

end
