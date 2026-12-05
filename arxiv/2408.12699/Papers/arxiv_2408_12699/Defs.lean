module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Silberger, "Eulerian Directed
   Multigraphs", arXiv:2408.12699v1, https://arxiv.org/abs/2408.12699. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.EulerianTrails
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Bidirected

/-!
# Directed Multigraph Definitions, Two-Way Multidigraphs, and Degree Matrices

Formalizes the foundational definitions and structural equivalences of Sections 1 and 2 of
Donald Silberger, *Eulerian Directed Multigraphs* (`arXiv:2408.12699v1`), under standard Lean
axioms on `DirectedMultigraph V E` and `Graph V E`, reusing canonical directed walk and Eulerian
trail carriers (`DirectedMultigraph.Arrow`, `DirectedMultigraph.Walk`,
`DirectedMultigraph.Walk.edgeList`, `DirectedMultigraph.IsEulerianTrail`) from
`PaperLib.Combinatorics.MatrixTree.EulerianTrails`.

## Main declarations

- `Papers.«arxiv-2408.12699».tailpoint`, `Papers.«arxiv-2408.12699».headpoint`,
  `Papers.«arxiv-2408.12699».orientMultigraph`,
  `Papers.«arxiv-2408.12699».orientMultigraphToGraphIso`,
  `Papers.«arxiv-2408.12699».IsNontrivialMultigraph`, `Papers.«arxiv-2408.12699».IsConnected`,
  `Papers.«arxiv-2408.12699».IsNontrivial`: directed edge endpoints, orientations of undirected
  multigraphs as multidigraphs, underlying connectivity, and nontriviality ($m \ge 1$ edges).
- `Papers.«arxiv-2408.12699».IsDicircuit`, `Papers.«arxiv-2408.12699».IsEulerianDipath`,
  `Papers.«arxiv-2408.12699».IsPathEulerian`, `Papers.«arxiv-2408.12699».IsEulerianDicircuit`,
  `Papers.«arxiv-2408.12699».IsCircuitEulerian`: dicircuits, Eulerian dipaths, Eulerian
  dicircuits, rotation of Eulerian dicircuits to any visited vertex, uniqueness of beginning and
  end vertices of Eulerian dipaths, and mutual exclusivity of `IsPathEulerian` and
  `IsCircuitEulerian` built directly on `DirectedMultigraph.Walk` and
  `DirectedMultigraph.IsEulerianTrail`.
- `Papers.«arxiv-2408.12699».TwoWayEdge`, `Papers.«arxiv-2408.12699».twoWay`,
  `Papers.«arxiv-2408.12699».twoWayReverse`, `Papers.«arxiv-2408.12699».IsTwoWay`,
  `Papers.«arxiv-2408.12699».MultidigraphIso`: two-way multidigraph $\overline{G}$ engendered by
  an undirected multigraph $G$, multidigraph isomorphisms, and characterizations of two-way
  multidigraphs via edge-reversing involutions and symmetric multiplicity matrices.
- `Papers.«arxiv-2408.12699».outDegree`, `Papers.«arxiv-2408.12699».inDegree`,
  `Papers.«arxiv-2408.12699».degree`, `Papers.«arxiv-2408.12699».totalDegree`,
  `Papers.«arxiv-2408.12699».IsIsolated`, `Papers.«arxiv-2408.12699».IsStronglyConnected`:
  vertex out-degree $\tau_\Delta$, in-degree $\eta_\Delta$, total degree $\mathtt{T}(\Delta)$,
  isolated vertices, and strong connectivity via common dicircuits.
- `Papers.«arxiv-2408.12699».edgeMultiplicity`, `Papers.«arxiv-2408.12699».adjMultMatrix`,
  `Papers.«arxiv-2408.12699».disjointUnion`, `Papers.«arxiv-2408.12699».submultidigraph`:
  directed edge multiplicity $\kappa_\Delta(x, y)$, multiplicity matrix $\mathbf{M}_\Gamma$,
  disjoint union $\Gamma_1 \cup \Gamma_2$, and edge-subset submultidigraphs.

## Source correspondence

- Section 1 (Introduction, multigraphs, diedges, orientations, tailpoint, headpoint):
  `tailpoint`, `headpoint`, `orientMultigraph`, `orientMultigraphToGraphIso`,
  `IsNontrivialMultigraph`, `IsConnected`, `IsNontrivial`.
- Section 1, Definitions 1.1 & 1.2 and endpoint/rotation remarks (via canonical
  `DirectedMultigraph.Walk` and `DirectedMultigraph.IsEulerianTrail`): `IsEulerianDipath`,
  `IsPathEulerian`, `IsEulerianDicircuit`, `IsCircuitEulerian`,
  `IsEulerianDicircuit.exists_at_of_mem_vertices`, `IsEulerianDipath.endpoints_eq`,
  `not_isCircuitEulerian_of_isPathEulerian`.
- Section 2, Definition 2: `TwoWayEdge`, `twoWay`, `twoWayReverse`, `IsTwoWay`,
  `isTwoWay_twoWay`, `isTwoWay_iff_exists_involution`.
- Section 2, degree notation, isolated vertices, and Definition 4: `outDegree`, `inDegree`,
  `degree`, `totalDegree`, `totalDegree_eq_two_mul_card`, `IsIsolated`, `IsDicircuit`,
  `IsStronglyConnected`, `isStronglyConnected_iff_forall_nonempty_walk`.
- Section 2, Definitions 7 & 8 and multidigraph unions/deletions: `edgeMultiplicity`,
  `sum_edgeMultiplicity_right_eq_outDegree`, `sum_edgeMultiplicity_left_eq_inDegree`,
  `adjMultMatrix`, `isTwoWay_iff_adjMultMatrix_isSymm`, `disjointUnion`, `submultidigraph`.

## Implementation notes

In Definition 7, $\kappa_\Delta(x, y)$ is introduced for circuit-Eulerian $\Delta$ and
immediately applied in Definition 8 and Proposition 9 to general multidigraphs $\Gamma$, so
`edgeMultiplicity` is defined for arbitrary finite-edge multidigraphs. By Footnote 3
($y \leftarrow x$ is identical to $x \to y$) and the single-loop basis step of Proposition 3, a
loop $xx$ in $G$ contributes one directed loop $x \to x$ to $\overline{G}$.
-/

public section

open scoped BigOperators Graph Sym2

namespace Papers.arxiv_2408_12699

/-! ### Endpoints, Orientations, Connectivity, and Nontriviality -/

section Basic

variable {V E : Type*}

/-- Tailpoint (source vertex) of a directed edge in a multidigraph. -/
def tailpoint (Δ : DirectedMultigraph V E) (e : E) : V := Δ.src e

/-- Definitional expansion of `tailpoint`. -/
theorem tailpoint_def (Δ : DirectedMultigraph V E) (e : E) : tailpoint Δ e = Δ.src e := by rfl

@[simp, grind =]
theorem tailpoint_apply (Δ : DirectedMultigraph V E) (e : E) : tailpoint Δ e = Δ.src e := by rfl

/-- Headpoint (target vertex) of a directed edge in a multidigraph. -/
def headpoint (Δ : DirectedMultigraph V E) (e : E) : V := Δ.tgt e

/-- Definitional expansion of `headpoint`. -/
theorem headpoint_def (Δ : DirectedMultigraph V E) (e : E) : headpoint Δ e = Δ.tgt e := by rfl

@[simp, grind =]
theorem headpoint_apply (Δ : DirectedMultigraph V E) (e : E) : headpoint Δ e = Δ.tgt e := by rfl

/-- Multidigraph obtained by orienting every edge of an undirected multigraph `G` according to
an orientation `o : G.Orientation`. -/
def orientMultigraph (G : Graph V E) (o : G.Orientation) : DirectedMultigraph V(G) E(G) where
  src := o.tail
  tgt := o.head

/-- Definitional expansion of `orientMultigraph`. -/
theorem orientMultigraph_def (G : Graph V E) (o : G.Orientation) :
    orientMultigraph G o = { src := o.tail, tgt := o.head } := by rfl

@[simp, grind =]
theorem orientMultigraph_src (G : Graph V E) (o : G.Orientation) (e : E(G)) :
    (orientMultigraph G o).src e = o.tail e := by rfl

@[simp, grind =]
theorem orientMultigraph_tgt (G : Graph V E) (o : G.Orientation) (e : E(G)) :
    (orientMultigraph G o).tgt e = o.head e := by rfl

/-- The underlying undirected multigraph of `orientMultigraph G o` is canonically isomorphic to
`G`. -/
def orientMultigraphToGraphIso (G : Graph V E) (o : G.Orientation) :
    (orientMultigraph G o).toGraph.Iso G where
  vertexEquiv :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, by simp⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  edgeEquiv :=
    { toFun := Subtype.val, invFun := fun e ↦ ⟨e, by simp⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_isLink_iff e x y := by
    rw [DirectedMultigraph.toGraph_isLink, Equiv.coe_fn_mk, Equiv.coe_fn_mk,
      orientMultigraph_src, orientMultigraph_tgt]
    constructor
    · intro h
      rcases (o.isLink e.1).eq_and_eq_or_eq_and_eq h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩
      · exact Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · rw [← h₁, ← h₂]; exact o.isLink e.1
      · rw [← h₁, ← h₂]; exact (o.isLink e.1).symm

/-- Vertex equivalence of `orientMultigraphToGraphIso` sends `x` to `x.1`. -/
@[grind =]
theorem orientMultigraphToGraphIso_vertexEquiv (G : Graph V E) (o : G.Orientation)
    (x : V((orientMultigraph G o).toGraph)) :
    (orientMultigraphToGraphIso G o).vertexEquiv x = x.1 := by rfl

/-- Edge equivalence of `orientMultigraphToGraphIso` sends `e` to `e.1`. -/
@[grind =]
theorem orientMultigraphToGraphIso_edgeEquiv (G : Graph V E) (o : G.Orientation)
    (e : E((orientMultigraph G o).toGraph)) :
    (orientMultigraphToGraphIso G o).edgeEquiv e = e.1 := by rfl

/-- An undirected multigraph is nontrivial when its edge set is nonempty ($m \ge 1$). -/
def IsNontrivialMultigraph (G : Graph V E) : Prop := E(G).Nonempty

/-- Definitional expansion of `IsNontrivialMultigraph`. -/
theorem isNontrivialMultigraph_def (G : Graph V E) :
    IsNontrivialMultigraph G ↔ E(G).Nonempty := Iff.rfl

@[simp, grind =]
theorem isNontrivialMultigraph_iff (G : Graph V E) :
    IsNontrivialMultigraph G ↔ E(G).Nonempty := Iff.rfl

/-- A multidigraph is connected if its underlying undirected multigraph is connected. -/
def IsConnected (Δ : DirectedMultigraph V E) : Prop := Δ.toGraph.Connected

/-- Definitional expansion of `IsConnected`. -/
theorem isConnected_def (Δ : DirectedMultigraph V E) :
    IsConnected Δ ↔ Δ.toGraph.Connected := Iff.rfl

@[simp, grind =]
theorem isConnected_iff (Δ : DirectedMultigraph V E) :
    IsConnected Δ ↔ Δ.toGraph.Connected := Iff.rfl

/-- Every connected multidigraph has a nonempty vertex type. -/
theorem IsConnected.nonempty_vertex {Δ : DirectedMultigraph V E} (h : IsConnected Δ) :
    Nonempty V := by
  obtain ⟨v, -⟩ := h.nonempty
  exact ⟨v⟩

/-- Connectivity of `orientMultigraph G o` is equivalent to connectivity of `G`. -/
theorem isConnected_orientMultigraph_iff (G : Graph V E) (o : G.Orientation) :
    IsConnected (orientMultigraph G o) ↔ G.Connected := by
  rw [isConnected_iff]
  exact (orientMultigraphToGraphIso G o).connected_iff.symm

/-- Underlying vertex valency in `orientMultigraph G o` agrees with `G.degree`. -/
theorem orientMultigraph_toGraph_degree_eq (G : Graph V E) (o : G.Orientation) (x : V(G)) :
    (orientMultigraph G o).toGraph.degree x = G.degree x.1 :=
  ((orientMultigraphToGraphIso G o).degree_eq ⟨x, by simp⟩).symm

/-- A multidigraph is nontrivial if it has at least one directed edge. -/
def IsNontrivial (Δ : DirectedMultigraph V E) : Prop := ∃ e : E, Δ.src e = Δ.src e

/-- Definitional expansion of `IsNontrivial`. -/
theorem isNontrivial_def (Δ : DirectedMultigraph V E) :
    IsNontrivial Δ ↔ ∃ e : E, Δ.src e = Δ.src e := Iff.rfl

@[simp, grind =]
theorem isNontrivial_iff (Δ : DirectedMultigraph V E) :
    IsNontrivial Δ ↔ Nonempty E :=
  ⟨fun ⟨e, _⟩ ↦ ⟨e⟩, fun ⟨e⟩ ↦ ⟨e, rfl⟩⟩

/-- For a finite edge type, `0 < Fintype.card E` holds if and only if `Δ` is nontrivial. -/
theorem card_pos_iff_isNontrivial [Fintype E] (Δ : DirectedMultigraph V E) :
    0 < Fintype.card E ↔ IsNontrivial Δ := by
  rw [isNontrivial_iff, Fintype.card_pos_iff]

/-- Orienting a multigraph preserves nontriviality. -/
theorem isNontrivial_orientMultigraph_iff (G : Graph V E) (o : G.Orientation) :
    IsNontrivial (orientMultigraph G o) ↔ IsNontrivialMultigraph G := by
  rw [isNontrivial_iff, isNontrivialMultigraph_iff]
  exact Set.nonempty_coe_sort

end Basic

/-! ### Degrees, Total Degree, and Isolated Vertices -/

section Degrees

variable {V E : Type*}

/-- Out-degree $\tau_\Delta(x)$ of a vertex `x` in a finite-edge multidigraph. -/
def outDegree (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (x : V) : ℕ := Δ.outdeg x

/-- Definitional expansion of `outDegree`. -/
theorem outDegree_def (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (x : V) :
    outDegree Δ x = Δ.outdeg x := by rfl

/-- In-degree $\eta_\Delta(x)$ of a vertex `x` in a finite-edge multidigraph. -/
def inDegree (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (x : V) : ℕ := Δ.indeg x

/-- Definitional expansion of `inDegree`. -/
theorem inDegree_def (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (x : V) :
    inDegree Δ x = Δ.indeg x := by rfl

/-- Degree $\delta_\Delta(x) = \tau_\Delta(x) + \eta_\Delta(x)$ of a vertex `x` in `Δ`. -/
def degree (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (x : V) : ℕ :=
  outDegree Δ x + inDegree Δ x

/-- Definitional expansion of `degree`. -/
theorem degree_def (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (x : V) :
    degree Δ x = outDegree Δ x + inDegree Δ x := by rfl

/-- Total degree $\mathtt{T}(\Delta) = \sum_{x \in V_\Delta} \delta_\Delta(x)$ of a finite
multidigraph. -/
def totalDegree (Δ : DirectedMultigraph V E) [Fintype V] [Fintype E] [DecidableEq V] : ℕ :=
  ∑ x : V, degree Δ x

/-- Definitional expansion of `totalDegree`. -/
theorem totalDegree_def (Δ : DirectedMultigraph V E) [Fintype V] [Fintype E] [DecidableEq V] :
    totalDegree Δ = ∑ x : V, degree Δ x := by rfl

/-- The sum of out-degrees over all vertices equals the number of directed edges. -/
theorem sum_outDegree_eq_card (Δ : DirectedMultigraph V E) [Fintype V] [Fintype E]
    [DecidableEq V] : ∑ x : V, outDegree Δ x = Fintype.card E :=
  Δ.sum_outdeg_eq_card

/-- The sum of in-degrees over all vertices equals the number of directed edges. -/
theorem sum_inDegree_eq_card (Δ : DirectedMultigraph V E) [Fintype V] [Fintype E]
    [DecidableEq V] : ∑ x : V, inDegree Δ x = Fintype.card E :=
  Δ.sum_indeg_eq_card

/-- Handshaking identity for multidigraphs: $\mathtt{T}(\Delta) = 2 |\overrightarrow{E}_\Delta|$. -/
theorem totalDegree_eq_two_mul_card (Δ : DirectedMultigraph V E) [Fintype V] [Fintype E]
    [DecidableEq V] : totalDegree Δ = 2 * Fintype.card E := by
  rw [totalDegree_def]
  simp only [degree_def, Finset.sum_add_distrib, sum_outDegree_eq_card, sum_inDegree_eq_card,
    two_mul]

/-- A vertex `v` is isolated in `Δ` if $\delta_\Delta(v) = 0$. -/
def IsIsolated (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (v : V) : Prop :=
  degree Δ v = 0

/-- Definitional expansion of `IsIsolated`. -/
theorem isIsolated_def (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (v : V) :
    IsIsolated Δ v ↔ degree Δ v = 0 := Iff.rfl

@[simp, grind =]
theorem isIsolated_iff (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (v : V) :
    IsIsolated Δ v ↔ outDegree Δ v = 0 ∧ inDegree Δ v = 0 := by
  rw [isIsolated_def, degree_def]; omega

/-- A vertex is isolated if and only if no directed edge has it as source or target. -/
theorem isIsolated_iff_forall_src_ne_and_tgt_ne (Δ : DirectedMultigraph V E) [Fintype E]
    [DecidableEq V] (v : V) :
    IsIsolated Δ v ↔ ∀ e : E, Δ.src e ≠ v ∧ Δ.tgt e ≠ v := by
  rw [isIsolated_iff, outDegree_def, inDegree_def, DirectedMultigraph.outdeg_def,
    DirectedMultigraph.indeg_def, Finset.card_eq_zero, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, Finset.eq_empty_iff_forall_notMem]
  simp only [DirectedMultigraph.mem_outEdges, DirectedMultigraph.mem_inEdges]
  exact ⟨fun ⟨h₁, h₂⟩ e ↦ ⟨h₁ e, h₂ e⟩, fun h ↦ ⟨fun e ↦ (h e).1, fun e ↦ (h e).2⟩⟩

end Degrees

/-! ### Directed Walks, Eulerian Dipaths, Eulerian Dicircuits, and Strong Connectivity -/

section Walks

variable {V E : Type*}

/-- The source of every edge traversed by a directed walk lies in its vertex list. -/
theorem src_mem_vertices_of_mem_edgeList (Δ : DirectedMultigraph V E) {s t : V}
    {p : Δ.Walk s t} {e : E} (he : e ∈ DirectedMultigraph.Walk.edgeList p) :
    Δ.src e ∈ p.vertices :=
  TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p
    ((DirectedMultigraph.Walk.mem_edgeList_iff p e).mp he)

/-- The target of every edge traversed by a directed walk lies in its vertex list. -/
theorem tgt_mem_vertices_of_mem_edgeList (Δ : DirectedMultigraph V E) {s t : V}
    {p : Δ.Walk s t} {e : E} (he : e ∈ DirectedMultigraph.Walk.edgeList p) :
    Δ.tgt e ∈ p.vertices := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _
    (List.mem_map_of_mem (f := fun a : Σ x y, Δ.Arrow x y ↦ a.2.1)
      ((DirectedMultigraph.Walk.mem_edgeList_iff p e).mp he))

/-- A closed directed walk of positive length is a dicircuit. -/
def IsDicircuit (Δ : DirectedMultigraph V E) {u : V} (p : Δ.Walk u u) : Prop := 0 < p.length

/-- Definitional expansion of `IsDicircuit`. -/
theorem isDicircuit_def (Δ : DirectedMultigraph V E) {u : V} (p : Δ.Walk u u) :
    IsDicircuit Δ p ↔ 0 < p.length := Iff.rfl

@[simp, grind =]
theorem isDicircuit_iff (Δ : DirectedMultigraph V E) {u : V} (p : Δ.Walk u u) :
    IsDicircuit Δ p ↔ 0 < p.length := Iff.rfl

/-- The trivial zero-length walk is not a dicircuit. -/
theorem not_isDicircuit_nil (Δ : DirectedMultigraph V E) (u : V) :
    ¬ IsDicircuit Δ (.nil u) := by
  simp [IsDicircuit]

private theorem mem_vertices_comp_iff (Δ : DirectedMultigraph V E) {s u t : V}
    (p₁ : Δ.Walk s u) (p₂ : Δ.Walk u t) (w : V) :
    w ∈ (p₁.comp p₂).vertices ↔ w ∈ p₁.vertices ∨ w ∈ p₂.vertices := by
  have hcomp : (p₁.comp p₂).vertices = p₁.vertices.dropLast ++ p₂.vertices :=
    TauCeti.ArrowWalk.vertices_comp p₁ p₂
  have hend : p₁.vertices.dropLast ++ [u] = p₁.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Δ.Arrow⟩ s u p₁
  have hstart : u ∈ p₂.vertices :=
    @Quiver.Path.start_mem_vertices V ⟨Δ.Arrow⟩ u t p₂
  rw [hcomp, List.mem_append]
  constructor
  · rintro (hw | hw)
    · left; rw [← hend]; exact List.mem_append_left _ hw
    · exact Or.inr hw
  · rintro (hw | hw)
    · rw [← hend, List.mem_append, List.mem_singleton] at hw
      exact hw.elim Or.inl (fun h ↦ Or.inr (h ▸ hstart))
    · exact Or.inr hw

/-- Any vertex visited by a dicircuit can serve as both beginning and end of a rotated dicircuit
visiting the exact same set of vertices and traversing a cyclic permutation of its edges. -/
theorem IsDicircuit.exists_at_of_mem_vertices {Δ : DirectedMultigraph V E} {v u : V}
    {p : Δ.Walk v v} (hp : IsDicircuit Δ p) (hu : u ∈ p.vertices) :
    ∃ q : Δ.Walk u u, IsDicircuit Δ q ∧
      (DirectedMultigraph.Walk.edgeList q).Perm (DirectedMultigraph.Walk.edgeList p) ∧
      ∀ w : V, w ∈ q.vertices ↔ w ∈ p.vertices := by
  obtain ⟨p₁, p₂, hp_eq⟩ : ∃ (p₁ : Δ.Walk v u) (p₂ : Δ.Walk u v), p = p₁.comp p₂ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Δ.Arrow⟩ v v p u hu
  refine ⟨p₂.comp p₁, ?_, ?_, fun w ↦ ?_⟩
  · rw [isDicircuit_iff] at hp ⊢
    have hlen₁ : p.length = p₁.length + p₂.length :=
      hp_eq ▸ @Quiver.Path.length_comp V ⟨Δ.Arrow⟩ v u p₁ v p₂
    have hlen₂ : (p₂.comp p₁).length = p₂.length + p₁.length :=
      @Quiver.Path.length_comp V ⟨Δ.Arrow⟩ u v p₂ u p₁
    omega
  · rw [hp_eq, DirectedMultigraph.Walk.edgeList_comp, DirectedMultigraph.Walk.edgeList_comp]
    exact List.perm_append_comm
  · rw [hp_eq, mem_vertices_comp_iff, mem_vertices_comp_iff, or_comm]

/-- An Eulerian dipath from `b` to `e` in `Δ` is a non-circuit Eulerian directed trail (`b ≠ e`).
-/
def IsEulerianDipath (Δ : DirectedMultigraph V E) {b e : V} (p : Δ.Walk b e) : Prop :=
  b ≠ e ∧ Δ.IsEulerianTrail p

/-- Definitional expansion of `IsEulerianDipath`. -/
theorem isEulerianDipath_def (Δ : DirectedMultigraph V E) {b e : V} (p : Δ.Walk b e) :
    IsEulerianDipath Δ p ↔ b ≠ e ∧ Δ.IsEulerianTrail p := Iff.rfl

@[simp, grind =]
theorem isEulerianDipath_iff (Δ : DirectedMultigraph V E) {b e : V} (p : Δ.Walk b e) :
    IsEulerianDipath Δ p ↔ b ≠ e ∧ Δ.IsEulerianTrail p := Iff.rfl

/-- A multidigraph is path-Eulerian if it admits an Eulerian dipath between distinct vertices. -/
def IsPathEulerian (Δ : DirectedMultigraph V E) : Prop :=
  ∃ (b e : V) (p : Δ.Walk b e), IsEulerianDipath Δ p

/-- Definitional expansion of `IsPathEulerian`. -/
theorem isPathEulerian_def (Δ : DirectedMultigraph V E) :
    IsPathEulerian Δ ↔ ∃ (b e : V) (p : Δ.Walk b e), IsEulerianDipath Δ p := Iff.rfl

/-- An Eulerian dicircuit at `v` in `Δ` is a closed Eulerian directed trail from `v` to `v`. -/
def IsEulerianDicircuit (Δ : DirectedMultigraph V E) {v : V} (p : Δ.Walk v v) : Prop :=
  Δ.IsEulerianTrail p

/-- Definitional expansion of `IsEulerianDicircuit`. -/
theorem isEulerianDicircuit_def (Δ : DirectedMultigraph V E) {v : V} (p : Δ.Walk v v) :
    IsEulerianDicircuit Δ p ↔ Δ.IsEulerianTrail p := Iff.rfl

@[simp, grind =]
theorem isEulerianDicircuit_iff (Δ : DirectedMultigraph V E) {v : V} (p : Δ.Walk v v) :
    IsEulerianDicircuit Δ p ↔ Δ.IsEulerianTrail p := Iff.rfl

/-- A multidigraph is circuit-Eulerian if it admits an Eulerian dicircuit at some vertex. -/
def IsCircuitEulerian (Δ : DirectedMultigraph V E) : Prop :=
  ∃ (v : V) (p : Δ.Walk v v), IsEulerianDicircuit Δ p

/-- Definitional expansion of `IsCircuitEulerian`. -/
theorem isCircuitEulerian_def (Δ : DirectedMultigraph V E) :
    IsCircuitEulerian Δ ↔ ∃ (v : V) (p : Δ.Walk v v), IsEulerianDicircuit Δ p := Iff.rfl

/-- In a nontrivial multidigraph, every Eulerian dicircuit has positive length and hence is a
dicircuit. -/
theorem IsEulerianDicircuit.isDicircuit [Nonempty E] {Δ : DirectedMultigraph V E} {v : V}
    {p : Δ.Walk v v} (hp : IsEulerianDicircuit Δ p) : IsDicircuit Δ p := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  rw [isDicircuit_iff, ← DirectedMultigraph.Walk.length_edgeList p,
    List.length_pos_iff_exists_mem]
  exact ⟨e₀, hp.mem_edgeList e₀⟩

/-- In a connected multidigraph, every vertex is visited by every Eulerian directed trail. -/
theorem isEulerianTrail_mem_vertices_of_isConnected {Δ : DirectedMultigraph V E} {s t : V}
    {p : Δ.Walk s t} (hp : Δ.IsEulerianTrail p) (hconn : IsConnected Δ) (x : V) :
    x ∈ p.vertices := by
  by_cases hxs : x = s
  · subst hxs; exact @Quiver.Path.start_mem_vertices V ⟨Δ.Arrow⟩ x t p
  · obtain ⟨_, ⟨w⟩⟩ :=
      Graph.reachable_def.mp (hconn.reachable (x := x) (y := s) (by simp) (by simp))
    cases w with
    | nil => exact absurd rfl hxs
    | cons e hlink _ =>
      rw [DirectedMultigraph.toGraph_isLink] at hlink
      rcases hlink with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact src_mem_vertices_of_mem_edgeList Δ (hp.mem_edgeList e)
      · exact tgt_mem_vertices_of_mem_edgeList Δ (hp.mem_edgeList e)

/-- Any vertex visited by an Eulerian dicircuit can serve as both the beginning and the end of an
Eulerian dicircuit of `Δ`. -/
theorem IsEulerianDicircuit.exists_at_of_mem_vertices {Δ : DirectedMultigraph V E} {v u : V}
    {p : Δ.Walk v v} (hp : IsEulerianDicircuit Δ p) (hu : u ∈ p.vertices) :
    ∃ q : Δ.Walk u u, IsEulerianDicircuit Δ q := by
  obtain ⟨p₁, p₂, hp_eq⟩ : ∃ (p₁ : Δ.Walk v u) (p₂ : Δ.Walk u v), p = p₁.comp p₂ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Δ.Arrow⟩ v v p u hu
  have hperm : (DirectedMultigraph.Walk.edgeList (p₂.comp p₁)).Perm
      (DirectedMultigraph.Walk.edgeList p) := by
    rw [hp_eq, DirectedMultigraph.Walk.edgeList_comp, DirectedMultigraph.Walk.edgeList_comp]
    exact List.perm_append_comm
  exact ⟨p₂.comp p₁, hperm.nodup_iff.mpr hp.nodup_edgeList,
    fun e ↦ hperm.mem_iff.mpr (hp.mem_edgeList e)⟩

/-- Every vertex in a multidigraph admitting an Eulerian dicircuit has equal out-degree and
in-degree. -/
theorem IsEulerianDicircuit.outDegree_eq_inDegree [Fintype E] [DecidableEq V]
    {Δ : DirectedMultigraph V E} {v : V} {p : Δ.Walk v v} (hp : IsEulerianDicircuit Δ p)
    (x : V) : outDegree Δ x = inDegree Δ x := by
  have h := hp.outdeg_add_ite_eq x
  rw [outDegree_def, inDegree_def]; omega

/-- Vertex degrees of an Eulerian dipath from `b` to `e`: $\tau_\Delta(b) = \eta_\Delta(b) + 1$,
$\eta_\Delta(e) = \tau_\Delta(e) + 1$, and $\tau_\Delta(x) = \eta_\Delta(x)$ off $\{b, e\}$. -/
theorem IsEulerianDipath.degree_conditions [Fintype E] [DecidableEq V]
    {Δ : DirectedMultigraph V E} {b e : V} {p : Δ.Walk b e} (hp : IsEulerianDipath Δ p) :
    outDegree Δ b = inDegree Δ b + 1 ∧ inDegree Δ e = outDegree Δ e + 1 ∧
      ∀ x : V, x ≠ b → x ≠ e → outDegree Δ x = inDegree Δ x := by
  obtain ⟨hbe, heul⟩ := hp
  simp_rw [outDegree_def, inDegree_def]
  refine ⟨?_, ?_, fun x hxb hxe ↦ ?_⟩
  · have hb := heul.outdeg_add_ite_eq b
    simp only [↓reduceIte, hbe] at hb; omega
  · have he := heul.outdeg_add_ite_eq e
    simp only [↓reduceIte, hbe.symm] at he; omega
  · have hx := heul.outdeg_add_ite_eq x
    simp only [hxe, hxb, ↓reduceIte] at hx; omega

/-- Uniqueness of beginning and end vertices across all Eulerian dipaths in a finite-edge
multidigraph. -/
theorem IsEulerianDipath.endpoints_eq [Finite E] {Δ : DirectedMultigraph V E}
    {b e b' e' : V} {p : Δ.Walk b e} {p' : Δ.Walk b' e'}
    (hp : IsEulerianDipath Δ p) (hp' : IsEulerianDipath Δ p') : b' = b ∧ e' = e := by
  classical
  cases nonempty_fintype E
  obtain ⟨hb, he, hrest⟩ := hp.degree_conditions
  obtain ⟨hb', he', -⟩ := hp'.degree_conditions
  constructor
  · by_contra hbb
    by_cases hbe' : b' = e
    · subst hbe'; omega
    · have := hrest b' hbb hbe'; omega
  · by_contra hee
    by_cases heb' : e' = b
    · subst heb'; omega
    · have := hrest e' heb' hee; omega

/-- A finite-edge path-Eulerian multidigraph is never circuit-Eulerian. -/
theorem not_isCircuitEulerian_of_isPathEulerian [Finite E] {Δ : DirectedMultigraph V E}
    (h : IsPathEulerian Δ) : ¬ IsCircuitEulerian Δ := by
  classical
  cases nonempty_fintype E
  obtain ⟨b, _, p, hp⟩ := h
  rintro ⟨_, c, hc⟩
  have hb := hp.degree_conditions.1
  have hbal := hc.outDegree_eq_inDegree b
  omega

/-- A finite-edge circuit-Eulerian multidigraph is never path-Eulerian. -/
theorem not_isPathEulerian_of_isCircuitEulerian [Finite E] {Δ : DirectedMultigraph V E}
    (h : IsCircuitEulerian Δ) : ¬ IsPathEulerian Δ :=
  fun hp ↦ not_isCircuitEulerian_of_isPathEulerian hp h

/-- A multidigraph `Δ` is strongly connected if every two distinct vertices of `Δ` occur in a
common dicircuit of `Δ`. -/
def IsStronglyConnected (Δ : DirectedMultigraph V E) : Prop :=
  ∀ x y : V, x ≠ y → ∃ (u : V) (c : Δ.Walk u u),
    IsDicircuit Δ c ∧ x ∈ c.vertices ∧ y ∈ c.vertices

/-- Definitional expansion of `IsStronglyConnected`. -/
theorem isStronglyConnected_def (Δ : DirectedMultigraph V E) :
    IsStronglyConnected Δ ↔ ∀ x y : V, x ≠ y → ∃ (u : V) (c : Δ.Walk u u),
      IsDicircuit Δ c ∧ x ∈ c.vertices ∧ y ∈ c.vertices := Iff.rfl

/-- Strong connectivity via common dicircuits is equivalent to mutual directed reachability
between all pairs of vertices. -/
theorem isStronglyConnected_iff_forall_nonempty_walk (Δ : DirectedMultigraph V E) :
    IsStronglyConnected Δ ↔ ∀ x y : V, Nonempty (Δ.Walk x y) := by
  constructor
  · intro h x y
    by_cases hxy : x = y
    · subst hxy; exact ⟨.nil x⟩
    · obtain ⟨u, c, hc, hx, hy⟩ := h x y hxy
      obtain ⟨q, -, -, hverts⟩ := hc.exists_at_of_mem_vertices hx
      obtain ⟨q₁, _, -⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Δ.Arrow⟩ x x q y ((hverts y).mpr hy)
      exact ⟨q₁⟩
  · intro h x y hxy
    obtain ⟨p⟩ := h x y
    obtain ⟨q⟩ := h y x
    have hp_pos : 0 < p.length := by
      by_contra hp0
      exact hxy (@Quiver.Path.eq_of_length_zero V ⟨Δ.Arrow⟩ x y p (Nat.eq_zero_of_not_pos hp0))
    have hlen : (p.comp q).length = p.length + q.length :=
      @Quiver.Path.length_comp V ⟨Δ.Arrow⟩ x y p x q
    refine ⟨x, p.comp q, by rw [isDicircuit_iff]; omega,
      @Quiver.Path.start_mem_vertices V ⟨Δ.Arrow⟩ x x (p.comp q), ?_⟩
    rw [mem_vertices_comp_iff]
    exact Or.inr (@Quiver.Path.start_mem_vertices V ⟨Δ.Arrow⟩ y x q)

/-- Every strongly connected multidigraph on a nonempty vertex type is connected. -/
theorem IsStronglyConnected.isConnected [Nonempty V] {Δ : DirectedMultigraph V E}
    (h : IsStronglyConnected Δ) : IsConnected Δ := by
  rw [isConnected_iff, Graph.connected_iff_forall_reachable]
  refine ⟨by simp, fun x y _ _ ↦ ?_⟩
  obtain ⟨p⟩ := (isStronglyConnected_iff_forall_nonempty_walk Δ).mp h x y
  exact DirectedMultigraph.Walk.toGraph_reachable p

/-- Every connected circuit-Eulerian multidigraph is strongly connected. -/
theorem IsCircuitEulerian.isStronglyConnected_of_isConnected {Δ : DirectedMultigraph V E}
    (heul : IsCircuitEulerian Δ) (hconn : IsConnected Δ) : IsStronglyConnected Δ := by
  obtain ⟨v, c, hc⟩ := heul
  intro x y hxy
  have hx : x ∈ c.vertices := isEulerianTrail_mem_vertices_of_isConnected hc hconn x
  have hy : y ∈ c.vertices := isEulerianTrail_mem_vertices_of_isConnected hc hconn y
  have hne : Nonempty E := by
    obtain ⟨_, ⟨w⟩⟩ :=
      Graph.reachable_def.mp (hconn.reachable (x := x) (y := y) (by simp) (by simp))
    cases w with
    | nil => exact absurd rfl hxy
    | cons e _ _ => exact ⟨e⟩
  exact ⟨v, c, hc.isDicircuit, hx, hy⟩

end Walks

/-! ### Multidigraph Isomorphisms -/

section Iso

variable {V E V' E' V'' E'' : Type*}

/-- Isomorphism between multidigraphs, consisting of vertex and edge equivalences commuting with
source and target maps. -/
@[ext]
structure MultidigraphIso (Γ : DirectedMultigraph V E) (Δ : DirectedMultigraph V' E') where
  /-- Equivalence on vertices. -/
  vertexEquiv : V ≃ V'
  /-- Equivalence on directed edges. -/
  edgeEquiv : E ≃ E'
  /-- Source preservation. -/
  map_src : ∀ e : E, Δ.src (edgeEquiv e) = vertexEquiv (Γ.src e)
  /-- Target preservation. -/
  map_tgt : ∀ e : E, Δ.tgt (edgeEquiv e) = vertexEquiv (Γ.tgt e)

namespace MultidigraphIso

/-- Identity isomorphism of a multidigraph. -/
def refl (Γ : DirectedMultigraph V E) : MultidigraphIso Γ Γ where
  vertexEquiv := Equiv.refl V
  edgeEquiv := Equiv.refl E
  map_src _ := by rfl
  map_tgt _ := by rfl

/-- Inverse of a multidigraph isomorphism. -/
def symm {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) : MultidigraphIso Δ Γ where
  vertexEquiv := Φ.vertexEquiv.symm
  edgeEquiv := Φ.edgeEquiv.symm
  map_src e := Φ.vertexEquiv.injective
    (by rw [Equiv.apply_symm_apply, ← Φ.map_src, Equiv.apply_symm_apply])
  map_tgt e := Φ.vertexEquiv.injective
    (by rw [Equiv.apply_symm_apply, ← Φ.map_tgt, Equiv.apply_symm_apply])

/-- Composition of multidigraph isomorphisms. -/
def trans {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    {Ξ : DirectedMultigraph V'' E''} (Φ : MultidigraphIso Γ Δ) (Ψ : MultidigraphIso Δ Ξ) :
    MultidigraphIso Γ Ξ where
  vertexEquiv := Φ.vertexEquiv.trans Ψ.vertexEquiv
  edgeEquiv := Φ.edgeEquiv.trans Ψ.edgeEquiv
  map_src e := by simp [Ψ.map_src, Φ.map_src]
  map_tgt e := by simp [Ψ.map_tgt, Φ.map_tgt]

/-- Induced isomorphism of underlying undirected multigraphs. -/
def toGraphIso {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) : Γ.toGraph.Iso Δ.toGraph where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨Φ.vertexEquiv x.1, by simp⟩,
      invFun := fun y ↦ ⟨Φ.vertexEquiv.symm y.1, by simp⟩,
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨Φ.edgeEquiv e.1, by simp⟩,
      invFun := fun e' ↦ ⟨Φ.edgeEquiv.symm e'.1, by simp⟩,
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  map_isLink_iff e x y := by
    change Δ.toGraph.IsLink (Φ.edgeEquiv e.1) (Φ.vertexEquiv x.1) (Φ.vertexEquiv y.1) ↔
      Γ.toGraph.IsLink e.1 x.1 y.1
    rw [DirectedMultigraph.toGraph_isLink, DirectedMultigraph.toGraph_isLink,
      Φ.map_src, Φ.map_tgt, Φ.vertexEquiv.injective.eq_iff, Φ.vertexEquiv.injective.eq_iff,
      Φ.vertexEquiv.injective.eq_iff, Φ.vertexEquiv.injective.eq_iff]

/-- Pushforward of a directed arrow along a multidigraph isomorphism. -/
def mapHom {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) {u v : V} (a : Γ.Arrow u v) :
    Δ.Arrow (Φ.vertexEquiv u) (Φ.vertexEquiv v) :=
  ⟨Φ.edgeEquiv a.1, by rw [Φ.map_src, a.2.1], by rw [Φ.map_tgt, a.2.2]⟩

/-- Pushforward of a directed walk along a multidigraph isomorphism. -/
def mapWalk {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) {s : V} :
    ∀ {t : V}, Γ.Walk s t → Δ.Walk (Φ.vertexEquiv s) (Φ.vertexEquiv t)
  | _, @Quiver.Path.nil _ .(_) _ => .nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a => (Φ.mapWalk p).cons (Φ.mapHom a)

@[simp, grind =]
theorem edgeList_mapWalk {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) {s t : V} (p : Γ.Walk s t) :
    DirectedMultigraph.Walk.edgeList (Φ.mapWalk p) =
      (DirectedMultigraph.Walk.edgeList p).map Φ.edgeEquiv := by
  induction p with
  | nil => simp [mapWalk]
  | @cons u w p a ih =>
    change Γ.Arrow u w at a
    change DirectedMultigraph.Walk.edgeList (TauCeti.ArrowWalk.cons (Φ.mapWalk p) (Φ.mapHom a)) =
      (DirectedMultigraph.Walk.edgeList (TauCeti.ArrowWalk.cons p a)).map Φ.edgeEquiv
    rw [DirectedMultigraph.Walk.edgeList_cons, DirectedMultigraph.Walk.edgeList_cons,
      List.map_append, ih, List.map_singleton]; rfl

/-- `mapWalk` preserves and reflects the Eulerian directed trail property. -/
theorem isEulerianTrail_mapWalk_iff {Γ : DirectedMultigraph V E}
    {Δ : DirectedMultigraph V' E'} (Φ : MultidigraphIso Γ Δ) {s t : V} (p : Γ.Walk s t) :
    Δ.IsEulerianTrail (Φ.mapWalk p) ↔ Γ.IsEulerianTrail p := by
  rw [DirectedMultigraph.isEulerianTrail_iff, DirectedMultigraph.isEulerianTrail_iff,
    edgeList_mapWalk, List.nodup_map_iff Φ.edgeEquiv.injective]
  refine and_congr_right fun _ ↦ ⟨fun h e ↦ ?_, fun h e' ↦ ?_⟩
  · simpa [List.mem_map_of_injective Φ.edgeEquiv.injective] using h (Φ.edgeEquiv e)
  · obtain ⟨e, rfl⟩ := Φ.edgeEquiv.surjective e'; exact List.mem_map_of_mem (h e)

/-- Multidigraph isomorphism preserves `IsCircuitEulerian`. -/
theorem isCircuitEulerian_iff {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) : IsCircuitEulerian Δ ↔ IsCircuitEulerian Γ :=
  ⟨fun ⟨v', p', hp'⟩ ↦ ⟨Φ.symm.vertexEquiv v', Φ.symm.mapWalk p',
      (Φ.symm.isEulerianTrail_mapWalk_iff p').mpr hp'⟩,
    fun ⟨v, p, hp⟩ ↦ ⟨Φ.vertexEquiv v, Φ.mapWalk p,
      (Φ.isEulerianTrail_mapWalk_iff p).mpr hp⟩⟩

/-- Multidigraph isomorphism preserves `IsPathEulerian`. -/
theorem isPathEulerian_iff {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) : IsPathEulerian Δ ↔ IsPathEulerian Γ :=
  ⟨fun ⟨b', e', p', hne, hp'⟩ ↦ ⟨Φ.symm.vertexEquiv b', Φ.symm.vertexEquiv e',
      Φ.symm.mapWalk p', Φ.symm.vertexEquiv.injective.ne hne,
      (Φ.symm.isEulerianTrail_mapWalk_iff p').mpr hp'⟩,
    fun ⟨b, e, p, hne, hp⟩ ↦ ⟨Φ.vertexEquiv b, Φ.vertexEquiv e, Φ.mapWalk p,
      Φ.vertexEquiv.injective.ne hne, (Φ.isEulerianTrail_mapWalk_iff p).mpr hp⟩⟩

/-- Multidigraph isomorphism preserves `IsConnected`. -/
theorem isConnected_iff {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) : IsConnected Δ ↔ IsConnected Γ := by
  rw [Papers.arxiv_2408_12699.isConnected_iff, Papers.arxiv_2408_12699.isConnected_iff]
  exact Φ.toGraphIso.connected_iff

/-- Multidigraph isomorphism preserves `IsNontrivial`. -/
theorem isNontrivial_iff {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) : IsNontrivial Δ ↔ IsNontrivial Γ := by
  rw [Papers.arxiv_2408_12699.isNontrivial_iff, Papers.arxiv_2408_12699.isNontrivial_iff]
  exact Φ.edgeEquiv.symm.nonempty_congr

/-- Multidigraph isomorphism preserves `IsStronglyConnected`. -/
theorem isStronglyConnected_iff {Γ : DirectedMultigraph V E} {Δ : DirectedMultigraph V' E'}
    (Φ : MultidigraphIso Γ Δ) : IsStronglyConnected Δ ↔ IsStronglyConnected Γ := by
  rw [isStronglyConnected_iff_forall_nonempty_walk,
    isStronglyConnected_iff_forall_nonempty_walk]
  constructor
  · intro h x y
    obtain ⟨p'⟩ := h (Φ.vertexEquiv x) (Φ.vertexEquiv y)
    exact ⟨@Quiver.Path.cast V ⟨Γ.Arrow⟩ _ _ x y (Φ.vertexEquiv.symm_apply_apply x)
      (Φ.vertexEquiv.symm_apply_apply y) (Φ.symm.mapWalk p')⟩
  · intro h x' y'
    obtain ⟨p⟩ := h (Φ.symm.vertexEquiv x') (Φ.symm.vertexEquiv y')
    exact ⟨@Quiver.Path.cast V' ⟨Δ.Arrow⟩ _ _ x' y' (Φ.vertexEquiv.apply_symm_apply x')
      (Φ.vertexEquiv.apply_symm_apply y') (Φ.mapWalk p)⟩

end MultidigraphIso

end Iso

/-! ### Two-Way Multidigraphs and Multiplicity Matrices -/

section TwoWayAndMatrices

universe u v

variable {V : Type u} {E : Type v}

/-- Edge type of the two-way multidigraph $\overline{G}$ engendered by an undirected multigraph
`G`, carrying one arrow in each direction for every non-loop edge and one directed loop for every
loop edge. -/
abbrev TwoWayEdge (G : Graph V E) : Type (max u v) :=
  Σ x y : V(G), G.BidirectedHom x y

/-- The two-way multidigraph $\overline{G}$ engendered by an undirected multigraph `G`. -/
def twoWay (G : Graph V E) : DirectedMultigraph V(G) (TwoWayEdge G) where
  src a := a.1
  tgt a := a.2.1

/-- Definitional expansion of `twoWay`. -/
theorem twoWay_def (G : Graph V E) :
    twoWay G = { src := fun a ↦ a.1, tgt := fun a ↦ a.2.1 } := by rfl

@[simp, grind =]
theorem twoWay_src (G : Graph V E) (a : TwoWayEdge G) : (twoWay G).src a = a.1 := by rfl

@[simp, grind =]
theorem twoWay_tgt (G : Graph V E) (a : TwoWayEdge G) : (twoWay G).tgt a = a.2.1 := by rfl

/-- Canonical arrow equivalence between `(twoWay G).Arrow` and `G.BidirectedHom`. -/
def twoWayHomEquiv (G : Graph V E) (x y : V(G)) :
    (twoWay G).Arrow x y ≃ G.BidirectedHom x y where
  toFun := fun ⟨⟨_, _, e, h⟩, hx, hy⟩ ↦
    ⟨e, by rw [twoWay_src] at hx; rw [twoWay_tgt] at hy; dsimp only at hx hy; subst hx hy; exact h⟩
  invFun b := ⟨⟨x, y, b⟩, by rfl, by rfl⟩
  left_inv := by rintro ⟨⟨_, _, _, _⟩, rfl, rfl⟩; rfl
  right_inv _ := by rfl

@[simp, grind =]
theorem twoWayHomEquiv_apply_val (G : Graph V E) {x y : V(G)}
    (a : (twoWay G).Arrow x y) : (twoWayHomEquiv G x y a).1 = a.1.2.2.1 := by
  rcases a with ⟨⟨_, _, _, _⟩, _, _⟩; rfl

@[simp, grind =]
theorem twoWayHomEquiv_symm_apply (G : Graph V E) {x y : V(G)} (b : G.BidirectedHom x y) :
    (twoWayHomEquiv G x y).symm b = ⟨⟨x, y, b⟩, by rfl, by rfl⟩ := by rfl

/-- Involutive reversal of directed edges in `TwoWayEdge G`, swapping opposite arrows of non-loop
edges and fixing loop arrows. -/
def twoWayReverse (G : Graph V E) : Equiv.Perm (TwoWayEdge G) where
  toFun a := ⟨a.2.1, a.1, ⟨a.2.2.1, a.2.2.2.symm⟩⟩
  invFun a := ⟨a.2.1, a.1, ⟨a.2.2.1, a.2.2.2.symm⟩⟩
  left_inv := fun ⟨_, _, _, _⟩ ↦ by rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ by rfl

@[simp, grind =]
theorem twoWayReverse_fst (G : Graph V E) (a : TwoWayEdge G) :
    (twoWayReverse G a).1 = a.2.1 := by rfl

@[simp, grind =]
theorem twoWayReverse_snd_fst (G : Graph V E) (a : TwoWayEdge G) :
    (twoWayReverse G a).2.1 = a.1 := by rfl

/-- Reversing a two-way arrow swaps its source to its target. -/
theorem twoWayReverse_src (G : Graph V E) (a : TwoWayEdge G) :
    (twoWay G).src (twoWayReverse G a) = (twoWay G).tgt a := by rfl

/-- Reversing a two-way arrow swaps its target to its source. -/
theorem twoWayReverse_tgt (G : Graph V E) (a : TwoWayEdge G) :
    (twoWay G).tgt (twoWayReverse G a) = (twoWay G).src a := by rfl

@[simp, grind =]
theorem twoWayReverse_involutive (G : Graph V E) (a : TwoWayEdge G) :
    twoWayReverse G (twoWayReverse G a) = a := by
  rcases a with ⟨_, _, _, _⟩; rfl

/-- `twoWay G` is nontrivial if and only if `G` is nontrivial. -/
theorem isNontrivial_twoWay_iff (G : Graph V E) :
    IsNontrivial (twoWay G) ↔ IsNontrivialMultigraph G := by
  rw [isNontrivial_iff, isNontrivialMultigraph_iff]
  refine ⟨fun ⟨⟨_, _, e, h⟩⟩ ↦ ⟨e, h.edge_mem⟩, fun ⟨e, he⟩ ↦ ?_⟩
  obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ⟨⟨⟨x, h.left_mem⟩, ⟨y, h.right_mem⟩, ⟨e, h⟩⟩⟩

private lemma twoWay_walk_to_reachable {G : Graph V E} {u v : V(G)}
    (p : (twoWay G).toGraph.Walk u v) : G.Reachable u.1 v.1 := by
  induction p with
  | @nil w => exact Graph.Reachable.refl w.2
  | cons a hlink _ ih =>
    rw [DirectedMultigraph.toGraph_isLink, twoWay_src, twoWay_tgt] at hlink
    rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact a.2.2.2.reachable.trans ih
    · exact a.2.2.2.symm.reachable.trans ih

private lemma graph_walk_to_twoWay_reachable {G : Graph V E} {u v : V}
    (p : G.Walk u v) (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    (twoWay G).toGraph.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | @nil w => exact Graph.Reachable.refl (by simp)
  | cons e hlink _ ih =>
    have hstep : (twoWay G).toGraph.IsLink ⟨⟨_, hu⟩, ⟨_, hlink.right_mem⟩, ⟨e, hlink⟩⟩
        ⟨_, hu⟩ ⟨_, hlink.right_mem⟩ := by
      rw [DirectedMultigraph.toGraph_isLink, twoWay_src, twoWay_tgt]; exact Or.inl ⟨rfl, rfl⟩
    exact hstep.reachable.trans (ih hlink.right_mem hv)

/-- `twoWay G` is connected if and only if `G` is connected. -/
theorem isConnected_twoWay_iff (G : Graph V E) : IsConnected (twoWay G) ↔ G.Connected := by
  rw [isConnected_iff]
  constructor
  · intro h
    obtain ⟨x₀, -⟩ := h.nonempty
    refine Graph.connected_iff_forall_reachable.mpr ⟨⟨x₀.1, x₀.2⟩, fun x y hx hy ↦ ?_⟩
    have hr : (twoWay G).toGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := h.reachable (by simp) (by simp)
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    exact twoWay_walk_to_reachable w
  · intro h
    obtain ⟨v₀, hv₀⟩ := h.nonempty
    refine Graph.connected_iff_forall_reachable.mpr ⟨⟨⟨v₀, hv₀⟩, by simp⟩, fun x y _ _ ↦ ?_⟩
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (h.reachable x.2 y.2)
    exact graph_walk_to_twoWay_reachable w x.2 y.2

/-- A multidigraph `Γ` on vertex type `V` is two-way if it arises from `twoWay G` for an
undirected multigraph `G` with vertex set `Set.univ` on `V` via a vertex-fixing edge bijection. -/
def IsTwoWay (Γ : DirectedMultigraph V E) : Prop :=
  ∃ (E₀ : Type v) (G : Graph V E₀), V(G) = Set.univ ∧
    ∃ φ : E ≃ TwoWayEdge G,
      (∀ e : E, ((twoWay G).src (φ e)).1 = Γ.src e) ∧
      (∀ e : E, ((twoWay G).tgt (φ e)).1 = Γ.tgt e)

/-- Definitional expansion of `IsTwoWay`. -/
theorem isTwoWay_def (Γ : DirectedMultigraph V E) :
    IsTwoWay Γ ↔ ∃ (E₀ : Type v) (G : Graph V E₀), V(G) = Set.univ ∧
      ∃ φ : E ≃ TwoWayEdge G,
        (∀ e : E, ((twoWay G).src (φ e)).1 = Γ.src e) ∧
        (∀ e : E, ((twoWay G).tgt (φ e)).1 = Γ.tgt e) := Iff.rfl

/-- Every witness of `IsTwoWay Γ` yields a `MultidigraphIso` between `twoWay G` and `Γ`. -/
theorem IsTwoWay.exists_multidigraphIso_twoWay {Γ : DirectedMultigraph V E} (h : IsTwoWay Γ) :
    ∃ (E₀ : Type v) (G : Graph V E₀), V(G) = Set.univ ∧
      Nonempty (MultidigraphIso (twoWay G) Γ) := by
  obtain ⟨E₀, G, hV, φ, hsrc, htgt⟩ := h
  let hvEquiv : V(G) ≃ V :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, hV.symm ▸ Set.mem_univ v⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine ⟨E₀, G, hV, ⟨{
    vertexEquiv := hvEquiv, edgeEquiv := φ.symm,
    map_src := fun a ↦ by have h1 := hsrc (φ.symm a); rw [φ.apply_symm_apply] at h1; exact h1.symm,
    map_tgt := fun a ↦ by have h1 := htgt (φ.symm a); rw [φ.apply_symm_apply] at h1; exact h1.symm
  }⟩⟩

private theorem twoWayEdge_ext {G : Graph V E} {a b : TwoWayEdge G}
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2.1 = b.2.2.1) : a = b := by
  rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
  dsimp only at h1 h2 h3; subst h1 h2 h3; rfl

/-- Characterization of `IsTwoWay Γ` by the existence of an involutive edge permutation reversing
tailpoints and headpoints and fixing every directed loop. -/
theorem isTwoWay_iff_exists_involution (Γ : DirectedMultigraph V E) :
    IsTwoWay Γ ↔ ∃ σ : Equiv.Perm E,
      (∀ e : E, σ (σ e) = e) ∧ (∀ e : E, Γ.src (σ e) = Γ.tgt e) ∧
        (∀ e : E, Γ.src e = Γ.tgt e → σ e = e) := by
  constructor
  · rintro ⟨E₀, G, _, φ, hsrc, htgt⟩
    refine ⟨φ.trans ((twoWayReverse G).trans φ.symm), fun e ↦ by simp, fun e ↦ ?_,
      fun e hloop ↦ ?_⟩
    · simp only [Equiv.trans_apply]
      have hs := hsrc (φ.symm (twoWayReverse G (φ e)))
      rw [φ.apply_symm_apply, twoWayReverse_src, htgt] at hs; exact hs.symm
    · simp only [Equiv.trans_apply]
      have hxy : ((twoWay G).src (φ e)).1 = ((twoWay G).tgt (φ e)).1 := by rw [hsrc, htgt, hloop]
      rcases hφ : φ e with ⟨x, y, e₀, hlink⟩
      rw [hφ, twoWay_src, twoWay_tgt] at hxy
      have hxy' : x = y := Subtype.ext hxy
      subst hxy'; exact φ.symm_apply_eq.mpr hφ.symm
  · rintro ⟨σ, hinv, hsrc_σ, hloop_σ⟩
    classical
    have htgt_σ : ∀ e : E, Γ.tgt (σ e) = Γ.src e := fun e ↦ by
      have h := hsrc_σ (σ e); rw [hinv] at h; exact h.symm
    let s : Setoid E := {
      r := fun e₁ e₂ ↦ e₁ = e₂ ∨ e₁ = σ e₂
      iseqv := {
        refl := fun _ ↦ Or.inl rfl
        symm := by rintro e₁ e₂ (rfl | rfl); exacts [Or.inl rfl, Or.inr (hinv e₂).symm]
        trans := by
          rintro e₁ e₂ e₃ (rfl | rfl) (rfl | rfl)
          exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (hinv e₃)]
      }
    }
    let G : Graph V (Quotient s) := {
      vertexSet := Set.univ, edgeSet := Set.univ
      IsLink := fun q x y ↦ ∃ e : E, Quotient.mk s e = q ∧
        ((Γ.src e = x ∧ Γ.tgt e = y) ∨ (Γ.src e = y ∧ Γ.tgt e = x))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨e, hq, h⟩ ↦ ⟨e, hq, h.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink := by
        rintro q x y z w ⟨e₁, rfl, h₁⟩ ⟨e₂, hq₂, h₂⟩
        rcases Quotient.exact hq₂.symm with rfl | rfl
        · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · have hs := hsrc_σ e₂; have ht := htgt_σ e₂
          rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      edge_mem_iff_exists_isLink := fun q ↦
        ⟨fun _ ↦ Quotient.inductionOn q fun e ↦
          ⟨Γ.src e, Γ.tgt e, e, rfl, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ trivial
    }
    let f : E → TwoWayEdge G := fun e ↦
      ⟨⟨Γ.src e, trivial⟩, ⟨Γ.tgt e, trivial⟩, ⟨Quotient.mk s e, e, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun e₁ e₂ hfe ↦ ?_, fun a ↦ ?_⟩
      · have hs : Γ.src e₁ = Γ.src e₂ := congrArg (fun b : TwoWayEdge G ↦ b.1.1) hfe
        have hq : Quotient.mk s e₁ = Quotient.mk s e₂ :=
          congrArg (fun b : TwoWayEdge G ↦ b.2.2.1) hfe
        rcases Quotient.exact hq with h | h
        · exact h
        · subst h; exact hloop_σ e₂ (by rw [← hs, hsrc_σ])
      · rcases a with ⟨⟨x, _⟩, ⟨y, _⟩, ⟨q, e, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
        · exact ⟨e, twoWayEdge_ext (Subtype.ext h1) (Subtype.ext h2) hq⟩
        · refine ⟨σ e, twoWayEdge_ext (Subtype.ext ?_) (Subtype.ext ?_) ?_⟩
          · change Γ.src (σ e) = x; rw [hsrc_σ]; exact h2
          · change Γ.tgt (σ e) = y; rw [htgt_σ]; exact h1
          · exact (Quotient.sound (Or.inr rfl)).trans hq
    exact ⟨Quotient s, G, rfl, Equiv.ofBijective f hbij, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every multidigraph `twoWay G` satisfies `IsTwoWay`. -/
theorem isTwoWay_twoWay (G : Graph V E) : IsTwoWay (twoWay G) := by
  rw [isTwoWay_iff_exists_involution]
  refine ⟨twoWayReverse G, twoWayReverse_involutive G, twoWayReverse_src G, fun a hloop ↦ ?_⟩
  rcases a with ⟨x, y, e, h⟩
  rw [twoWay_src, twoWay_tgt] at hloop; dsimp only at hloop; subst hloop; rfl

/-- Directed edge multiplicity $\kappa_\Delta(x, y)$: the number of distinct directed edges in `Δ`
from `x` to `y`. -/
def edgeMultiplicity (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V] (x y : V) : ℕ :=
  ((Δ.outEdges x).filter (fun e ↦ Δ.tgt e = y)).card

/-- Definitional expansion of `edgeMultiplicity`. -/
theorem edgeMultiplicity_def (Δ : DirectedMultigraph V E) [Fintype E] [DecidableEq V]
    (x y : V) : edgeMultiplicity Δ x y = ((Δ.outEdges x).filter (fun e ↦ Δ.tgt e = y)).card := by
  rfl

/-- `edgeMultiplicity Δ x y` equals the cardinality of the fiber of edges with source `x` and
target `y`. -/
theorem edgeMultiplicity_eq_card_filter_univ (Δ : DirectedMultigraph V E) [Fintype E]
    [DecidableEq V] (x y : V) :
    edgeMultiplicity Δ x y =
      (Finset.univ.filter (fun e : E ↦ Δ.src e = x ∧ Δ.tgt e = y)).card := by
  rw [edgeMultiplicity_def, Δ.outEdges_def, Finset.filter_filter]

/-- `edgeMultiplicity Δ x y` equals `Fintype.card (Δ.Arrow x y)`. -/
theorem edgeMultiplicity_eq_card_hom (Δ : DirectedMultigraph V E) [Fintype E]
    [DecidableEq V] (x y : V) : edgeMultiplicity Δ x y = Fintype.card (Δ.Arrow x y) := by
  rw [edgeMultiplicity_eq_card_filter_univ, Fintype.card_subtype]

/-- `0 < edgeMultiplicity Δ x y` holds if and only if there is a directed edge from `x` to `y`. -/
theorem edgeMultiplicity_pos_iff_nonempty_hom (Δ : DirectedMultigraph V E) [Fintype E]
    [DecidableEq V] (x y : V) : 0 < edgeMultiplicity Δ x y ↔ Nonempty (Δ.Arrow x y) := by
  rw [edgeMultiplicity_eq_card_hom, Fintype.card_pos_iff]

/-- Summing $\kappa_\Delta(x, y)$ over $y \in V_\Delta$ recovers $\tau_\Delta(x)$. -/
theorem sum_edgeMultiplicity_right_eq_outDegree (Δ : DirectedMultigraph V E) [Fintype V]
    [Fintype E] [DecidableEq V] (x : V) : ∑ y : V, edgeMultiplicity Δ x y = outDegree Δ x := by
  rw [outDegree_def, DirectedMultigraph.outdeg_def]
  simpa [edgeMultiplicity_def] using
    (Finset.card_eq_sum_card_fiberwise (f := Δ.tgt) (s := Δ.outEdges x) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Summing $\kappa_\Delta(y, x)$ over $y \in V_\Delta$ recovers $\eta_\Delta(x)$. -/
theorem sum_edgeMultiplicity_left_eq_inDegree (Δ : DirectedMultigraph V E) [Fintype V]
    [Fintype E] [DecidableEq V] (x : V) : ∑ y : V, edgeMultiplicity Δ y x = inDegree Δ x := by
  rw [inDegree_def, DirectedMultigraph.indeg_def]
  have hfib : (Δ.inEdges x).card =
      ∑ y : V, ((Δ.inEdges x).filter (fun e ↦ Δ.src e = y)).card :=
    Finset.card_eq_sum_card_fiberwise (f := Δ.src) (s := Δ.inEdges x) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [edgeMultiplicity_eq_card_filter_univ, Δ.inEdges_def, Finset.filter_filter]
  congr 1; ext e; simp [and_comm]

/-- On a finite-edge multidigraph, `IsTwoWay Γ` holds if and only if $\kappa_\Gamma(x, y) =
\kappa_\Gamma(y, x)$ for all $x, y \in V$. -/
theorem isTwoWay_iff_edgeMultiplicity_symm (Γ : DirectedMultigraph V E) [Fintype E]
    [DecidableEq V] : IsTwoWay Γ ↔ ∀ x y : V, edgeMultiplicity Γ x y = edgeMultiplicity Γ y x := by
  rw [isTwoWay_iff_exists_involution]
  constructor
  · rintro ⟨σ, hinv, hsrc_σ, -⟩ x y
    have htgt_σ : ∀ e : E, Γ.tgt (σ e) = Γ.src e := fun e ↦ by
      have h := hsrc_σ (σ e); rw [hinv] at h; exact h.symm
    rw [edgeMultiplicity_eq_card_filter_univ, edgeMultiplicity_eq_card_filter_univ]
    refine Finset.card_bij (fun e _ ↦ σ e) (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ σ.injective h)
      (fun e he ↦ ⟨σ e, ?_, hinv e⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨by rw [hsrc_σ, he.2], by rw [htgt_σ, he.1]⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨by rw [hsrc_σ, he.2], by rw [htgt_σ, he.1]⟩
  · intro hsym
    classical
    let base : ∀ u v : V, Γ.Arrow u v ≃ Γ.Arrow v u := fun u v ↦
      Fintype.equivOfCardEq (by
        rw [← edgeMultiplicity_eq_card_hom, ← edgeMultiplicity_eq_card_hom, hsym])
    let ψ : ∀ u v : V, Γ.Arrow u v ≃ Γ.Arrow v u := fun u v ↦
      if huv : u = v then huv ▸ Equiv.refl (Γ.Arrow u u)
      else if WellOrderingRel u v then base u v else (base v u).symm
    have hψ_loop : ∀ u : V, ∀ a : Γ.Arrow u u, ψ u u a = a := by
      intro u a; dsimp only [ψ]; split_ifs with h <;> first | rfl | exact absurd rfl h
    have hψ_inv : ∀ u v : V, ∀ a : Γ.Arrow u v, ψ v u (ψ u v a) = a := by
      intro u v a
      by_cases huv : u = v
      · subst huv; rw [hψ_loop, hψ_loop]
      · have hvu : ¬ v = u := Ne.symm huv
        by_cases hlt : WellOrderingRel u v
        · have hnlt : ¬ WellOrderingRel v u := asymm hlt
          have h_uv : ψ u v = base u v := by dsimp only [ψ]; split_ifs; rfl
          have h_vu : ψ v u = (base u v).symm := by dsimp only [ψ]; split_ifs; rfl
          rw [h_uv, h_vu, Equiv.symm_apply_apply]
        · have hgt : WellOrderingRel v u := by
            rcases trichotomous_of WellOrderingRel u v with h1 | h2 | h3
            · exact absurd h1 hlt
            · exact absurd h2 huv
            · exact h3
          have h_uv : ψ u v = (base v u).symm := by dsimp only [ψ]; split_ifs; rfl
          have h_vu : ψ v u = base v u := by dsimp only [ψ]; split_ifs; rfl
          rw [h_uv, h_vu, Equiv.apply_symm_apply]
    let totalEquiv : E ≃ Σ u v : V, Γ.Arrow u v :=
      { toFun := fun e ↦ ⟨Γ.src e, Γ.tgt e, ⟨e, rfl, rfl⟩⟩, invFun := fun x ↦ x.2.2.1,
        left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _, _, rfl, rfl⟩ ↦ rfl }
    let swapEquiv : Equiv.Perm (Σ u v : V, Γ.Arrow u v) :=
      { toFun := fun x ↦ ⟨x.2.1, x.1, ψ x.1 x.2.1 x.2.2⟩,
        invFun := fun x ↦ ⟨x.2.1, x.1, ψ x.1 x.2.1 x.2.2⟩,
        left_inv := fun ⟨u, v, a⟩ ↦ by simp [hψ_inv],
        right_inv := fun ⟨u, v, a⟩ ↦ by simp [hψ_inv] }
    have hswap : ∀ x, swapEquiv (swapEquiv x) = x := fun ⟨u, v, a⟩ ↦ by
      change (⟨u, v, ψ v u (ψ u v a)⟩ : Σ u v, Γ.Arrow u v) = ⟨u, v, a⟩; rw [hψ_inv]
    have hgen : ∀ (u v : V) (a : Γ.Arrow u v), u = v → (ψ u v a).1 = a.1 := by
      rintro u _ a rfl; exact congrArg Subtype.val (hψ_loop u a)
    refine ⟨totalEquiv.trans (swapEquiv.trans totalEquiv.symm), fun e ↦ ?_, fun e ↦ ?_,
      fun e hloop ↦ hgen (Γ.src e) (Γ.tgt e) ⟨e, rfl, rfl⟩ hloop⟩
    · simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [hswap (totalEquiv e), totalEquiv.symm_apply_apply]
    · exact (ψ (Γ.src e) (Γ.tgt e) ⟨e, rfl, rfl⟩).2.1

/-- Adjacency multiplicity matrix $\mathbf{M}_\Gamma$ of a multidigraph $\Gamma$ on `Fin n`,
whose $(i, j)$ entry is $\kappa_\Gamma(i, j)$. -/
def adjMultMatrix {n : ℕ} {E : Type*} [Fintype E] (Γ : DirectedMultigraph (Fin n) E) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ edgeMultiplicity Γ i j

/-- Definitional expansion of `adjMultMatrix`. -/
theorem adjMultMatrix_def {n : ℕ} {E : Type*} [Fintype E] (Γ : DirectedMultigraph (Fin n) E) :
    adjMultMatrix Γ = Matrix.of fun i j ↦ edgeMultiplicity Γ i j := by rfl

@[simp, grind =]
theorem adjMultMatrix_apply {n : ℕ} {E : Type*} [Fintype E] (Γ : DirectedMultigraph (Fin n) E)
    (i j : Fin n) : adjMultMatrix Γ i j = edgeMultiplicity Γ i j := by rfl

/-- Symmetry of $\mathbf{M}_\Gamma$ is equivalent to symmetry of $\kappa_\Gamma$. -/
theorem adjMultMatrix_isSymm_iff {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) :
    (adjMultMatrix Γ).IsSymm ↔ ∀ i j : Fin n, edgeMultiplicity Γ i j = edgeMultiplicity Γ j i := by
  rw [Matrix.IsSymm.ext_iff]; simp only [adjMultMatrix_apply]
  exact ⟨fun h i j ↦ (h i j).symm, fun h i j ↦ (h i j).symm⟩

/-- A finite-edge multidigraph $\Gamma$ on `Fin n` is two-way if and only if its multiplicity
matrix $\mathbf{M}_\Gamma$ is symmetric. -/
theorem isTwoWay_iff_adjMultMatrix_isSymm {n : ℕ} {E : Type*} [Fintype E]
    (Γ : DirectedMultigraph (Fin n) E) : IsTwoWay Γ ↔ (adjMultMatrix Γ).IsSymm := by
  rw [isTwoWay_iff_edgeMultiplicity_symm, adjMultMatrix_isSymm_iff]

end TwoWayAndMatrices

/-! ### Disjoint Unions and Submultidigraphs -/

section UnionsAndSubmultidigraphs

variable {V E E₁ E₂ : Type*}

/-- Disjoint edge union $\Gamma_1 \cup \Gamma_2$ of two multidigraphs on the same vertex type `V`
with disjoint edge types `E₁` and `E₂`. -/
def disjointUnion (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂) :
    DirectedMultigraph V (E₁ ⊕ E₂) where
  src := Sum.elim Γ₁.src Γ₂.src
  tgt := Sum.elim Γ₁.tgt Γ₂.tgt

/-- Definitional expansion of `disjointUnion`. -/
theorem disjointUnion_def (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂) :
    disjointUnion Γ₁ Γ₂ = { src := Sum.elim Γ₁.src Γ₂.src, tgt := Sum.elim Γ₁.tgt Γ₂.tgt } := by
  rfl

@[simp, grind =]
theorem disjointUnion_src_inl (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    (e : E₁) : (disjointUnion Γ₁ Γ₂).src (Sum.inl e) = Γ₁.src e := by rfl

@[simp, grind =]
theorem disjointUnion_src_inr (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    (e : E₂) : (disjointUnion Γ₁ Γ₂).src (Sum.inr e) = Γ₂.src e := by rfl

@[simp, grind =]
theorem disjointUnion_tgt_inl (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    (e : E₁) : (disjointUnion Γ₁ Γ₂).tgt (Sum.inl e) = Γ₁.tgt e := by rfl

@[simp, grind =]
theorem disjointUnion_tgt_inr (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    (e : E₂) : (disjointUnion Γ₁ Γ₂).tgt (Sum.inr e) = Γ₂.tgt e := by rfl

/-- Lift a directed walk in `Γ₁` into `disjointUnion Γ₁ Γ₂`. -/
def liftWalkLeft (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂) {s : V} :
    ∀ {t : V}, Γ₁.Walk s t → (disjointUnion Γ₁ Γ₂).Walk s t
  | _, @Quiver.Path.nil _ .(_) _ => .nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a =>
      (liftWalkLeft Γ₁ Γ₂ p).cons ⟨Sum.inl a.1, a.2⟩

/-- Lift a directed walk in `Γ₂` into `disjointUnion Γ₁ Γ₂`. -/
def liftWalkRight (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂) {s : V} :
    ∀ {t : V}, Γ₂.Walk s t → (disjointUnion Γ₁ Γ₂).Walk s t
  | _, @Quiver.Path.nil _ .(_) _ => .nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a =>
      (liftWalkRight Γ₁ Γ₂ p).cons ⟨Sum.inr a.1, a.2⟩

@[simp, grind =]
theorem edgeList_liftWalkLeft (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    {s t : V} (p : Γ₁.Walk s t) :
    DirectedMultigraph.Walk.edgeList (liftWalkLeft Γ₁ Γ₂ p) =
      (DirectedMultigraph.Walk.edgeList p).map Sum.inl := by
  induction p with
  | nil => simp [liftWalkLeft]
  | @cons u w p a ih =>
    change Γ₁.Arrow u w at a
    change DirectedMultigraph.Walk.edgeList
        (TauCeti.ArrowWalk.cons (liftWalkLeft Γ₁ Γ₂ p) ⟨Sum.inl a.1, a.2⟩) =
      (DirectedMultigraph.Walk.edgeList (TauCeti.ArrowWalk.cons p a)).map Sum.inl
    rw [DirectedMultigraph.Walk.edgeList_cons, DirectedMultigraph.Walk.edgeList_cons,
      List.map_append, ih, List.map_singleton]

@[simp, grind =]
theorem edgeList_liftWalkRight (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    {s t : V} (p : Γ₂.Walk s t) :
    DirectedMultigraph.Walk.edgeList (liftWalkRight Γ₁ Γ₂ p) =
      (DirectedMultigraph.Walk.edgeList p).map Sum.inr := by
  induction p with
  | nil => simp [liftWalkRight]
  | @cons u w p a ih =>
    change Γ₂.Arrow u w at a
    change DirectedMultigraph.Walk.edgeList
        (TauCeti.ArrowWalk.cons (liftWalkRight Γ₁ Γ₂ p) ⟨Sum.inr a.1, a.2⟩) =
      (DirectedMultigraph.Walk.edgeList (TauCeti.ArrowWalk.cons p a)).map Sum.inr
    rw [DirectedMultigraph.Walk.edgeList_cons, DirectedMultigraph.Walk.edgeList_cons,
      List.map_append, ih, List.map_singleton]

private lemma card_filter_sum_univ {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter (fun a ↦ P (Sum.inl a))).card +
      (Finset.univ.filter (fun b ↦ P (Sum.inr b))).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum]
  exact Fintype.card_congr
    { toFun := fun x ↦ match x with
        | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩
        | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
      invFun := fun x ↦ match x with
        | Sum.inl ⟨a, h⟩ => ⟨Sum.inl a, h⟩
        | Sum.inr ⟨b, h⟩ => ⟨Sum.inr b, h⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }

/-- Out-degree is additive across `disjointUnion`. -/
theorem outDegree_disjointUnion (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    [Fintype E₁] [Fintype E₂] [DecidableEq V] (x : V) :
    outDegree (disjointUnion Γ₁ Γ₂) x = outDegree Γ₁ x + outDegree Γ₂ x := by
  rw [outDegree_def, outDegree_def, outDegree_def, DirectedMultigraph.outdeg_def,
    DirectedMultigraph.outdeg_def, DirectedMultigraph.outdeg_def,
    DirectedMultigraph.outEdges_def, DirectedMultigraph.outEdges_def,
    DirectedMultigraph.outEdges_def, card_filter_sum_univ]
  rfl

/-- In-degree is additive across `disjointUnion`. -/
theorem inDegree_disjointUnion (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    [Fintype E₁] [Fintype E₂] [DecidableEq V] (x : V) :
    inDegree (disjointUnion Γ₁ Γ₂) x = inDegree Γ₁ x + inDegree Γ₂ x := by
  rw [inDegree_def, inDegree_def, inDegree_def, DirectedMultigraph.indeg_def,
    DirectedMultigraph.indeg_def, DirectedMultigraph.indeg_def,
    DirectedMultigraph.inEdges_def, DirectedMultigraph.inEdges_def,
    DirectedMultigraph.inEdges_def, card_filter_sum_univ]
  rfl

/-- Vertex degree is additive across `disjointUnion`. -/
theorem degree_disjointUnion (Γ₁ : DirectedMultigraph V E₁) (Γ₂ : DirectedMultigraph V E₂)
    [Fintype E₁] [Fintype E₂] [DecidableEq V] (x : V) :
    degree (disjointUnion Γ₁ Γ₂) x = degree Γ₁ x + degree Γ₂ x := by
  rw [degree_def, degree_def, degree_def, outDegree_disjointUnion, inDegree_disjointUnion]; omega

/-- Edge multiplicity is additive across `disjointUnion`. -/
theorem edgeMultiplicity_disjointUnion (Γ₁ : DirectedMultigraph V E₁)
    (Γ₂ : DirectedMultigraph V E₂) [Fintype E₁] [Fintype E₂] [DecidableEq V] (x y : V) :
    edgeMultiplicity (disjointUnion Γ₁ Γ₂) x y =
      edgeMultiplicity Γ₁ x y + edgeMultiplicity Γ₂ x y := by
  rw [edgeMultiplicity_eq_card_filter_univ, edgeMultiplicity_eq_card_filter_univ,
    edgeMultiplicity_eq_card_filter_univ, card_filter_sum_univ]
  rfl

/-- Submultidigraph of `Δ` on vertex set `V` keeping only the directed edges in `S : Set E`. -/
def submultidigraph (Δ : DirectedMultigraph V E) (S : Set E) : DirectedMultigraph V S where
  src e := Δ.src e.1
  tgt e := Δ.tgt e.1

/-- Definitional expansion of `submultidigraph`. -/
theorem submultidigraph_def (Δ : DirectedMultigraph V E) (S : Set E) :
    submultidigraph Δ S = { src := fun e ↦ Δ.src e.1, tgt := fun e ↦ Δ.tgt e.1 } := by rfl

@[simp, grind =]
theorem submultidigraph_src (Δ : DirectedMultigraph V E) (S : Set E) (e : S) :
    (submultidigraph Δ S).src e = Δ.src e.1 := by rfl

@[simp, grind =]
theorem submultidigraph_tgt (Δ : DirectedMultigraph V E) (S : Set E) (e : S) :
    (submultidigraph Δ S).tgt e = Δ.tgt e.1 := by rfl

/-- Lift a directed walk from `submultidigraph Δ S` into the ambient multidigraph `Δ`. -/
def liftWalkSubmultidigraph (Δ : DirectedMultigraph V E) (S : Set E) {s : V} :
    ∀ {t : V}, (submultidigraph Δ S).Walk s t → Δ.Walk s t
  | _, @Quiver.Path.nil _ .(_) _ => .nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a =>
      (liftWalkSubmultidigraph Δ S p).cons ⟨a.1.1, a.2⟩

@[simp, grind =]
theorem edgeList_liftWalkSubmultidigraph (Δ : DirectedMultigraph V E) (S : Set E)
    {s t : V} (p : (submultidigraph Δ S).Walk s t) :
    DirectedMultigraph.Walk.edgeList (liftWalkSubmultidigraph Δ S p) =
      (DirectedMultigraph.Walk.edgeList p).map Subtype.val := by
  induction p with
  | nil => simp [liftWalkSubmultidigraph]
  | @cons u w p a ih =>
    change (submultidigraph Δ S).Arrow u w at a
    change DirectedMultigraph.Walk.edgeList
        (TauCeti.ArrowWalk.cons (liftWalkSubmultidigraph Δ S p) ⟨a.1.1, a.2⟩) =
      (DirectedMultigraph.Walk.edgeList (TauCeti.ArrowWalk.cons p a)).map Subtype.val
    rw [DirectedMultigraph.Walk.edgeList_cons, DirectedMultigraph.Walk.edgeList_cons,
      List.map_append, ih, List.map_singleton]

/-- Canonical multidigraph isomorphism decomposing `Δ` into `submultidigraph Δ S` and its
complementary edge submultidigraph `submultidigraph Δ Sᶜ`. -/
def disjointUnionComplIso (Δ : DirectedMultigraph V E) (S : Set E) [DecidablePred (· ∈ S)] :
    MultidigraphIso (disjointUnion (submultidigraph Δ S) (submultidigraph Δ Sᶜ)) Δ where
  vertexEquiv := Equiv.refl V
  edgeEquiv := Equiv.Set.sumCompl S
  map_src e := by cases e <;> rfl
  map_tgt e := by cases e <;> rfl

/-- Canonical multidigraph isomorphism identifying the disjoint union of two edge-disjoint
submultidigraphs with `submultidigraph Δ (S₁ ∪ S₂)`. -/
noncomputable def disjointUnionSubmultidigraphIso (Δ : DirectedMultigraph V E)
    {S₁ S₂ : Set E} (hdisj : Disjoint S₁ S₂) :
    MultidigraphIso (disjointUnion (submultidigraph Δ S₁) (submultidigraph Δ S₂))
      (submultidigraph Δ (S₁ ∪ S₂)) where
  vertexEquiv := Equiv.refl V
  edgeEquiv := (@Equiv.Set.union E S₁ S₂ (Classical.decPred _) hdisj).symm
  map_src e := by cases e <;> rfl
  map_tgt e := by cases e <;> rfl

end UnionsAndSubmultidigraphs

end Papers.arxiv_2408_12699
