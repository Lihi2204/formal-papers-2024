module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.OperationsExt
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues

/-!
# Edge Attachment Construction and Iterated Pendant Graphs (Section 8)

Develops the edge-attachment hypergraph construction `attachEdge` and the iterated pendant
simple-graph recurrences used in the proof of Section 8 Theorem 8.3 of R. Vishnupriya and
R. Rajkumar, "New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`):

1. **Edge attachment and simplicity**: `attachInl`, `attachInr`, `attachEdge`, simplicity
   preservation (`isSimple_attachEdge`), and the unified-index pair criterion
   `pair_mem_unifiedIndex_iff_exists_edge_gt_two`.
2. **Iterated pendant graphs**: `pendantOne`, `pendantTwo`, `pendantThree`, direct adjacency
   characterizations, and exact characteristic polynomial expansions via
   `SimpleGraph.bridgeJoin` (`charpoly_adjMatrix_pendantOne`,
   `charpoly_adjMatrix_pendantTwo`, `charpoly_adjMatrix_pendantThree`).

All results are proved under standard Lean axioms.

## Main declarations

- `attachInl`, `attachInr`, `attachEdge`, `isSimple_attachEdge`,
  `pair_mem_unifiedIndex_iff_exists_edge_gt_two`.
- `pendantOne`, `pendantTwo`, `pendantThree`, `charpoly_adjMatrix_pendantOne`,
  `charpoly_adjMatrix_pendantTwo`, `charpoly_adjMatrix_pendantThree`.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 8 (`\label{sec8}`,
  lines 799--864): edge attachment `H'`, iterated pendant graphs `G_H^{(1)}`, `G_H^{(2)}`,
  `G_H^{(3)}`.

## Formalization Notes

None in the foundational constructions; Theorem 8.3(i)--(ii) errata are proved in
`OperationsAttach.lean`.
-/

public section

open scoped Finset Polynomial BigOperators Matrix

namespace Papers.arxiv_2411_07214

section Section8AttachDefs

/-! ### 1. Edge Attachment Construction and Simplicity -/

section AttachEdgeDef

variable {V E W : Type*}

/-- Left vertex embedding `V ↪ V ⊕ W` for `attachEdge`. -/
def attachInl (V W : Type*) : V ↪ V ⊕ W := ⟨Sum.inl, Sum.inl_injective⟩

/-- Right vertex embedding `W ↪ V ⊕ W` for `attachEdge`. -/
def attachInr (V W : Type*) : W ↪ V ⊕ W := ⟨Sum.inr, Sum.inr_injective⟩

@[simp, grind =]
lemma attachInl_apply (V W : Type*) (v : V) : attachInl V W v = Sum.inl v := by rfl

@[simp, grind =]
lemma attachInr_apply (V W : Type*) (w : W) : attachInr V W w = Sum.inr w := by rfl

/-- Attaching a new vertex set `S : Finset W` and new hyperedge `S ∪ {u, v}` to `H`. -/
noncomputable def attachEdge (H : MultiHypergraph V E) (u v : V) (S : Finset W) :
    MultiHypergraph (V ⊕ W) (E ⊕ Unit) where
  verts :=
    let _ := Classical.decEq V
    let _ := Classical.decEq W
    (insert u (insert v H.verts)).map (attachInl V W) ∪ S.map (attachInr V W)
  edges :=
    let _ := Classical.decEq E
    insert (Sum.inr () : E ⊕ Unit) (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩)
  inc
    | .inl e => (H.inc e).map (attachInl V W)
    | .inr () =>
      let _ := Classical.decEq V
      let _ := Classical.decEq W
      ({u, v} : Finset V).map (attachInl V W) ∪ S.map (attachInr V W)
  inc_subset_verts := by
    classical
    rintro (e | ⟨⟩) he z hz
    · rw [Finset.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩
      rw [Finset.mem_insert] at he
      have heH : e ∈ H.edges := by
        rcases he with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      rw [Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.decEq W) inferInstance]
      have hxV := H.inc_subset_verts heH hx
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxV), rfl⟩)
    · rw [Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.decEq W) inferInstance] at hz ⊢
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rw [Finset.mem_map] at hz1
        rcases hz1 with ⟨x, hx, rfl⟩
        refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, ?_, rfl⟩)
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ hz2
  inc_eq_empty_of_notMem := by
    classical
    rintro (e | ⟨⟩) he
    · have heH : e ∉ H.edges := fun h ↦
        he (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, h, rfl⟩))
      dsimp only
      rw [H.inc_eq_empty_of_notMem heH, Finset.map_empty]
    · exact absurd (Finset.mem_insert_self _ _) he

/-- Definitional unfolding of `attachEdge`. -/
lemma attachEdge_def (H : MultiHypergraph V E) (u v : V) (S : Finset W) :
    (attachEdge H u v S).verts =
        (let _ := Classical.decEq V; let _ := Classical.decEq W
        (insert u (insert v H.verts)).map (attachInl V W) ∪ S.map (attachInr V W)) ∧
      (attachEdge H u v S).edges =
        (let _ := Classical.decEq E
        insert (Sum.inr () : E ⊕ Unit) (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩)) ∧
      (∀ e : E, (attachEdge H u v S).inc (.inl e) = (H.inc e).map (attachInl V W)) ∧
      (attachEdge H u v S).inc (.inr ()) =
        (let _ := Classical.decEq V; let _ := Classical.decEq W
        ({u, v} : Finset V).map (attachInl V W) ∪ S.map (attachInr V W)) := by
  exact ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =]
lemma attachEdge_verts (H : MultiHypergraph V E) (u v : V) (S : Finset W) :
    (attachEdge H u v S).verts =
      let _ := Classical.decEq V; let _ := Classical.decEq W
      (insert u (insert v H.verts)).map (attachInl V W) ∪ S.map (attachInr V W) := by rfl

@[simp, grind =]
lemma attachEdge_edges (H : MultiHypergraph V E) (u v : V) (S : Finset W) :
    (attachEdge H u v S).edges =
      let _ := Classical.decEq E
      insert (Sum.inr () : E ⊕ Unit) (H.edges.map ⟨Sum.inl, Sum.inl_injective⟩) := by rfl

@[simp, grind =]
lemma attachEdge_inc_inl (H : MultiHypergraph V E) (u v : V) (S : Finset W) (e : E) :
    (attachEdge H u v S).inc (.inl e) = (H.inc e).map (attachInl V W) := by rfl

@[simp, grind =]
lemma attachEdge_inc_inr (H : MultiHypergraph V E) (u v : V) (S : Finset W) :
    (attachEdge H u v S).inc (.inr ()) =
      let _ := Classical.decEq V; let _ := Classical.decEq W
      ({u, v} : Finset V).map (attachInl V W) ∪ S.map (attachInr V W) := by rfl

/-- Vertex set of `attachEdge H u v S` when `u, v ∈ H.verts`. -/
lemma attachEdge_verts_of_mem (H : MultiHypergraph V E) {u v : V} (hu : u ∈ H.verts)
    (hv : v ∈ H.verts) (S : Finset W) :
    (attachEdge H u v S).verts =
      let _ := Classical.decEq V; let _ := Classical.decEq W
      H.verts.map (attachInl V W) ∪ S.map (attachInr V W) := by
  classical
  ext z
  simp only [attachEdge_verts, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
    attachInl_apply, attachInr_apply]
  constructor
  · rintro (⟨x, hxu | hxv | hx, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact Or.inl ⟨u, hu, congrArg (attachInl V W) hxu.symm⟩
    · exact Or.inl ⟨v, hv, congrArg (attachInl V W) hxv.symm⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact Or.inl ⟨x, Or.inr (Or.inr hx), rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩

/-- Attaching a nonempty new vertex set `S` together with `{u, v}` as a new edge preserves
simplicity. -/
theorem isSimple_attachEdge {H : MultiHypergraph V E} (hH : IsSimple H) (u v : V)
    {S : Finset W} (hS : S.Nonempty) : IsSimple (attachEdge H u v S) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hS
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · rcases e with e | ⟨⟩
    · have heH : e ∈ H.edges := by
        rw [attachEdge_edges, Subsingleton.elim (Classical.decEq E) inferInstance,
          Finset.mem_insert] at he
        rcases he with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      rw [attachEdge_inc_inl, Finset.card_map]
      exact hH.1 heH
    · rw [attachEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance,
        Subsingleton.elim (Classical.decEq W) inferInstance]
      have hdisj : Disjoint (({u, v} : Finset V).map (attachInl V W))
          (S.map (attachInr V W)) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, hcon⟩
        exact Sum.inl_ne_inr hcon.symm
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      have h1 : 1 ≤ #({u, v} : Finset V) := Finset.card_pos.mpr ⟨u, Finset.mem_insert_self _ _⟩
      have h2 : 1 ≤ #S := Finset.card_pos.mpr ⟨w₀, hw₀⟩
      omega
  · rcases e₁ with e₁ | ⟨⟩ <;> rcases e₂ with e₂ | ⟨⟩
    · have he₁H : e₁ ∈ H.edges := by
        rw [attachEdge_edges, Finset.mem_coe,
          Subsingleton.elim (Classical.decEq E) inferInstance, Finset.mem_insert] at he₁
        rcases he₁ with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      have he₂H : e₂ ∈ H.edges := by
        rw [attachEdge_edges, Finset.mem_coe,
          Subsingleton.elim (Classical.decEq E) inferInstance, Finset.mem_insert] at he₂
        rcases he₂ with h | h
        · exact absurd h (by simp)
        · exact (Finset.mem_map' _).mp h
      rw [attachEdge_inc_inl, attachEdge_inc_inl] at heq
      exact congrArg Sum.inl
        (hH.2 he₁H he₂H ((Finset.map_inj (f := attachInl V W)).mp heq))
    · exfalso
      have hm : attachInr V W w₀ ∈ (attachEdge H u v S).inc (.inl e₁) := by
        rw [heq, attachEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance,
          Subsingleton.elim (Classical.decEq W) inferInstance]
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨w₀, hw₀, rfl⟩)
      rw [attachEdge_inc_inl, Finset.mem_map] at hm
      rcases hm with ⟨_, _, hcon⟩
      exact Sum.inl_ne_inr hcon
    · exfalso
      have hm : attachInr V W w₀ ∈ (attachEdge H u v S).inc (.inl e₂) := by
        rw [← heq, attachEdge_inc_inr, Subsingleton.elim (Classical.decEq V) inferInstance,
          Subsingleton.elim (Classical.decEq W) inferInstance]
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨w₀, hw₀, rfl⟩)
      rw [attachEdge_inc_inl, Finset.mem_map] at hm
      rcases hm with ⟨_, _, hcon⟩
      exact Sum.inl_ne_inr hcon
    · rfl

/-- For distinct `u ≠ v`, `{u, v}` lies in `unifiedIndex H` iff `H` has an active edge of
cardinality `> 2` containing both `u` and `v`. -/
theorem pair_mem_unifiedIndex_iff_exists_edge_gt_two {H : MultiHypergraph V E} {u v : V}
    (huv : u ≠ v) :
    let _ := Classical.decEq V
    ({u, v} : Finset V) ∈ unifiedIndex H ↔
      ∃ e ∈ H.edges, 2 < #(H.inc e) ∧ u ∈ H.inc e ∧ v ∈ H.inc e := by
  classical
  intro _
  rw [mem_unifiedIndex_iff]
  constructor
  · rintro (⟨x, _, hx⟩ | ⟨e, he, _, hsub⟩)
    · exfalso
      have hcard := congrArg Finset.card hx
      rw [Finset.card_pair huv, Finset.card_singleton] at hcard
      omega
    · have hlt := Finset.card_lt_card hsub
      rw [Finset.card_pair huv] at hlt
      exact ⟨e, he, hlt, hsub.subset (Finset.mem_insert_self _ _),
        hsub.subset (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · rintro ⟨e, he, hgt, hu, hv⟩
    refine Or.inr ⟨e, he, ⟨u, Finset.mem_insert_self _ _⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.mp hx]; exact hv
    · have hcard := congrArg Finset.card heq
      rw [Finset.card_pair huv] at hcard
      omega

end AttachEdgeDef

/-! ### 2. Iterated Pendant Attachments on Simple Graphs -/

section IteratedPendants

/-- Attaching a single pendant vertex to `G` at `a`. -/
def pendantOne {α : Type*} (G : SimpleGraph α) (a : α) : SimpleGraph (α ⊕ Unit) :=
  SimpleGraph.bridgeJoin G (⊥ : SimpleGraph Unit) a ()

/-- Definitional unfolding of `pendantOne`. -/
lemma pendantOne_def {α : Type*} (G : SimpleGraph α) (a : α) :
    pendantOne G a = SimpleGraph.bridgeJoin G (⊥ : SimpleGraph Unit) a () := by rfl

/-- Attaching a second pendant vertex to `pendantOne G a` at `b`. -/
def pendantTwo {α : Type*} (G : SimpleGraph α) (a b : α) :
    SimpleGraph ((α ⊕ Unit) ⊕ Unit) :=
  SimpleGraph.bridgeJoin (pendantOne G a) (⊥ : SimpleGraph Unit) (.inl b) ()

/-- Definitional unfolding of `pendantTwo`. -/
lemma pendantTwo_def {α : Type*} (G : SimpleGraph α) (a b : α) :
    pendantTwo G a b =
      SimpleGraph.bridgeJoin (pendantOne G a) (⊥ : SimpleGraph Unit) (.inl b) () := by rfl

/-- Attaching a third pendant vertex to `pendantTwo G a b` at `c`. -/
def pendantThree {α : Type*} (G : SimpleGraph α) (a b c : α) :
    SimpleGraph (((α ⊕ Unit) ⊕ Unit) ⊕ Unit) :=
  SimpleGraph.bridgeJoin (pendantTwo G a b) (⊥ : SimpleGraph Unit) (.inl (.inl c)) ()

/-- Definitional unfolding of `pendantThree`. -/
lemma pendantThree_def {α : Type*} (G : SimpleGraph α) (a b c : α) :
    pendantThree G a b c =
      SimpleGraph.bridgeJoin (pendantTwo G a b) (⊥ : SimpleGraph Unit) (.inl (.inl c)) () :=
  by rfl

@[simp]
lemma pendantOne_adj_inl_inl {α : Type*} (G : SimpleGraph α) (a x y : α) :
    (pendantOne G a).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  rw [pendantOne_def, SimpleGraph.bridgeJoin_adj_inl_inl]

@[simp]
lemma pendantOne_adj_inl_inr {α : Type*} (G : SimpleGraph α) (a x : α) (w : Unit) :
    (pendantOne G a).Adj (.inl x) (.inr w) ↔ x = a := by
  cases w
  rw [pendantOne_def, SimpleGraph.bridgeJoin_adj_inl_inr]
  simp

@[simp]
lemma pendantOne_adj_inr_inl {α : Type*} (G : SimpleGraph α) (a : α) (w : Unit) (x : α) :
    (pendantOne G a).Adj (.inr w) (.inl x) ↔ x = a := by
  cases w
  rw [pendantOne_def, SimpleGraph.bridgeJoin_adj_inr_inl]
  simp

lemma pendantOne_adj_inr_inr {α : Type*} (G : SimpleGraph α) (a : α) (w z : Unit) :
    (pendantOne G a).Adj (.inr w) (.inr z) ↔ False := by
  rw [pendantOne_def, SimpleGraph.bridgeJoin_adj_inr_inr, SimpleGraph.bot_adj]

/-- Adjacency characterization from the pendant vertex of `pendantOne G a`. -/
lemma pendantOne_adj_inr_iff {α : Type*} (G : SimpleGraph α) (a : α) (y : α ⊕ Unit) :
    (pendantOne G a).Adj (.inr ()) y ↔ y = .inl a := by
  rcases y with x | ⟨⟩
  · simp [eq_comm]
  · simp

@[simp]
lemma pendantTwo_adj_inl_inl {α : Type*} (G : SimpleGraph α) (a b : α) (x y : α ⊕ Unit) :
    (pendantTwo G a b).Adj (.inl x) (.inl y) ↔ (pendantOne G a).Adj x y := by
  rw [pendantTwo_def, SimpleGraph.bridgeJoin_adj_inl_inl]

@[simp]
lemma pendantTwo_adj_inl_inr {α : Type*} (G : SimpleGraph α) (a b : α) (x : α ⊕ Unit)
    (w : Unit) :
    (pendantTwo G a b).Adj (.inl x) (.inr w) ↔ x = .inl b := by
  cases w
  rw [pendantTwo_def, SimpleGraph.bridgeJoin_adj_inl_inr]
  simp

@[simp]
lemma pendantTwo_adj_inr_inl {α : Type*} (G : SimpleGraph α) (a b : α) (w : Unit)
    (x : α ⊕ Unit) :
    (pendantTwo G a b).Adj (.inr w) (.inl x) ↔ x = .inl b := by
  cases w
  rw [pendantTwo_def, SimpleGraph.bridgeJoin_adj_inr_inl]
  simp

lemma pendantTwo_adj_inr_inr {α : Type*} (G : SimpleGraph α) (a b : α) (w z : Unit) :
    (pendantTwo G a b).Adj (.inr w) (.inr z) ↔ False := by
  rw [pendantTwo_def, SimpleGraph.bridgeJoin_adj_inr_inr, SimpleGraph.bot_adj]

/-- Adjacency characterization from the first pendant vertex in `pendantTwo G a b`. -/
lemma pendantTwo_adj_inl_inr_iff {α : Type*} (G : SimpleGraph α) (a b : α)
    (y : (α ⊕ Unit) ⊕ Unit) :
    (pendantTwo G a b).Adj (.inl (.inr ())) y ↔ y = .inl (.inl a) := by
  rcases y with x | ⟨⟩
  · rw [pendantTwo_adj_inl_inl, pendantOne_adj_inr_iff, Sum.inl.injEq]
  · rw [pendantTwo_adj_inl_inr]
    simp

/-- Adjacency characterization from the second pendant vertex in `pendantTwo G a b`. -/
lemma pendantTwo_adj_inr_iff {α : Type*} (G : SimpleGraph α) (a b : α)
    (y : (α ⊕ Unit) ⊕ Unit) :
    (pendantTwo G a b).Adj (.inr ()) y ↔ y = .inl (.inl b) := by
  rcases y with x | ⟨⟩
  · simp
  · simp

@[simp]
lemma pendantThree_adj_inl_inl {α : Type*} (G : SimpleGraph α) (a b c : α)
    (x y : (α ⊕ Unit) ⊕ Unit) :
    (pendantThree G a b c).Adj (.inl x) (.inl y) ↔ (pendantTwo G a b).Adj x y := by
  rw [pendantThree_def, SimpleGraph.bridgeJoin_adj_inl_inl]

@[simp]
lemma pendantThree_adj_inl_inr {α : Type*} (G : SimpleGraph α) (a b c : α)
    (x : (α ⊕ Unit) ⊕ Unit) (w : Unit) :
    (pendantThree G a b c).Adj (.inl x) (.inr w) ↔ x = .inl (.inl c) := by
  cases w
  rw [pendantThree_def, SimpleGraph.bridgeJoin_adj_inl_inr]
  simp

@[simp]
lemma pendantThree_adj_inr_inl {α : Type*} (G : SimpleGraph α) (a b c : α) (w : Unit)
    (x : (α ⊕ Unit) ⊕ Unit) :
    (pendantThree G a b c).Adj (.inr w) (.inl x) ↔ x = .inl (.inl c) := by
  cases w
  rw [pendantThree_def, SimpleGraph.bridgeJoin_adj_inr_inl]
  simp

lemma pendantThree_adj_inr_inr {α : Type*} (G : SimpleGraph α) (a b c : α) (w z : Unit) :
    (pendantThree G a b c).Adj (.inr w) (.inr z) ↔ False := by
  rw [pendantThree_def, SimpleGraph.bridgeJoin_adj_inr_inr, SimpleGraph.bot_adj]

/-- Adjacency characterization from the first pendant vertex in `pendantThree G a b c`. -/
lemma pendantThree_adj_inl_inl_inr_iff {α : Type*} (G : SimpleGraph α) (a b c : α)
    (y : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit) :
    (pendantThree G a b c).Adj (.inl (.inl (.inr ()))) y ↔ y = .inl (.inl (.inl a)) := by
  rcases y with x | ⟨⟩
  · rw [pendantThree_adj_inl_inl, pendantTwo_adj_inl_inr_iff, Sum.inl.injEq]
  · rw [pendantThree_adj_inl_inr]
    simp

/-- Adjacency characterization from the second pendant vertex in `pendantThree G a b c`. -/
lemma pendantThree_adj_inl_inr_iff {α : Type*} (G : SimpleGraph α) (a b c : α)
    (y : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit) :
    (pendantThree G a b c).Adj (.inl (.inr ())) y ↔ y = .inl (.inl (.inl b)) := by
  rcases y with x | ⟨⟩
  · rw [pendantThree_adj_inl_inl, pendantTwo_adj_inr_iff, Sum.inl.injEq]
  · rw [pendantThree_adj_inl_inr]
    simp

/-- Adjacency characterization from the third pendant vertex in `pendantThree G a b c`. -/
lemma pendantThree_adj_inr_iff {α : Type*} (G : SimpleGraph α) (a b c : α)
    (y : ((α ⊕ Unit) ⊕ Unit) ⊕ Unit) :
    (pendantThree G a b c).Adj (.inr ()) y ↔ y = .inl (.inl (.inl c)) := by
  rcases y with x | ⟨⟩
  · simp
  · simp

/-- Proof-irrelevance bridge for characteristic polynomials of induced subgraphs across different
`Fintype`, `DecidableEq`, and `DecidableRel` instances. -/
lemma charpoly_induce_eq_of_inst {α R : Type*} [CommRing R] (G : SimpleGraph α)
    {s : Set α} (f₁ f₂ : Fintype s) (d₁ d₂ : DecidableEq s)
    (r₁ r₂ : DecidableRel (G.induce s).Adj) :
    (@Matrix.charpoly R _ s d₁ f₁ (@SimpleGraph.adjMatrix R s (G.induce s) r₁ _ _)) =
      (@Matrix.charpoly R _ s d₂ f₂ (@SimpleGraph.adjMatrix R s (G.induce s) r₂ _ _)) := by
  cases Subsingleton.elim f₁ f₂
  cases Subsingleton.elim d₁ d₂
  cases Subsingleton.elim r₁ r₂
  rfl

/-- Normalize induced-subgraph characteristic polynomial instances to `Classical` ones. -/
lemma charpoly_induce_to_classical {α R : Type*} [Finite α] [CommRing R]
    (G : SimpleGraph α) (s : Set α) (f : Fintype s) (d : DecidableEq s)
    (r : DecidableRel (G.induce s).Adj) :
    (@Matrix.charpoly R _ s d f (@SimpleGraph.adjMatrix R s (G.induce s) r _ _)) =
      let _ := Classical.decEq s
      let _ : Fintype s := Fintype.ofFinite s
      let _ := Classical.decRel (G.induce s).Adj
      ((G.induce s).adjMatrix R).charpoly :=
  charpoly_induce_eq_of_inst G f (Fintype.ofFinite s) d (Classical.decEq s) r (Classical.decRel _)

private lemma charpoly_induce_unit_ne (R : Type*) [CommRing R]
    (f : Fintype ↑({w : Unit | w ≠ ()} : Set Unit))
    (d : DecidableEq ↑({w : Unit | w ≠ ()} : Set Unit))
    (r : DecidableRel ((⊥ : SimpleGraph Unit).induce {w : Unit | w ≠ ()}).Adj) :
    (@Matrix.charpoly R _ _ d f
      (@SimpleGraph.adjMatrix R _ ((⊥ : SimpleGraph Unit).induce {w : Unit | w ≠ ()}) r _ _)) =
      1 := by
  have : IsEmpty ↑({w : Unit | w ≠ ()} : Set Unit) := ⟨fun ⟨w, hw⟩ ↦ hw (Subsingleton.elim w ())⟩
  exact SimpleGraph.charpoly_adjMatrix_of_isEmpty _ R

private lemma charpoly_induce_ne_eq_notMem_singleton {α R : Type*} [Finite α] [CommRing R]
    (G : SimpleGraph α) (a : α) :
    (let _ := Classical.decEq ↑({x : α | x ≠ a} : Set α)
     let _ : Fintype ↑({x : α | x ≠ a} : Set α) := Fintype.ofFinite _
     let _ := Classical.decRel (G.induce {x : α | x ≠ a}).Adj
     ((G.induce {x : α | x ≠ a}).adjMatrix R).charpoly) =
    (let _ := Classical.decEq ↑({x : α | x ∉ ({a} : Finset α)} : Set α)
     let _ : Fintype ↑({x : α | x ∉ ({a} : Finset α)} : Set α) := Fintype.ofFinite _
     let _ := Classical.decRel (G.induce {x : α | x ∉ ({a} : Finset α)}).Adj
     ((G.induce {x : α | x ∉ ({a} : Finset α)}).adjMatrix R).charpoly) := by
  let _ := Classical.decEq ↑({x : α | x ≠ a} : Set α)
  let _ : Fintype ↑({x : α | x ≠ a} : Set α) := Fintype.ofFinite _
  let _ := Classical.decRel (G.induce {x : α | x ≠ a}).Adj
  let _ := Classical.decEq ↑({x : α | x ∉ ({a} : Finset α)} : Set α)
  let _ : Fintype ↑({x : α | x ∉ ({a} : Finset α)} : Set α) := Fintype.ofFinite _
  let _ := Classical.decRel (G.induce {x : α | x ∉ ({a} : Finset α)}).Adj
  let e : ↑({x : α | x ≠ a} : Set α) ≃ ↑({x : α | x ∉ ({a} : Finset α)} : Set α) :=
    { toFun := fun y ↦ ⟨y.1, Finset.notMem_singleton.mpr y.2⟩
      invFun := fun y ↦ ⟨y.1, Finset.notMem_singleton.mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hiso : G.induce {x : α | x ≠ a} ≃g G.induce {x : α | x ∉ ({a} : Finset α)} :=
    { toEquiv := e, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  exact hiso.charpoly_adjMatrix_eq R

/-- Substitution of equal deleted finsets in induced-subgraph characteristic polynomials. -/
lemma charpoly_induce_finset_eq {α R : Type*} [Finite α] [CommRing R]
    (G : SimpleGraph α) {D₁ D₂ : Finset α} (hD : D₁ = D₂) :
    (let _ := Classical.decEq ↑({x : α | x ∉ D₁} : Set α)
     let _ : Fintype ↑({x : α | x ∉ D₁} : Set α) := Fintype.ofFinite _
     let _ := Classical.decRel (G.induce {x : α | x ∉ D₁}).Adj
     ((G.induce {x : α | x ∉ D₁}).adjMatrix R).charpoly) =
    (let _ := Classical.decEq ↑({x : α | x ∉ D₂} : Set α)
     let _ : Fintype ↑({x : α | x ∉ D₂} : Set α) := Fintype.ofFinite _
     let _ := Classical.decRel (G.induce {x : α | x ∉ D₂}).Adj
     ((G.induce {x : α | x ∉ D₂}).adjMatrix R).charpoly) := by
  subst hD
  exact charpoly_induce_eq_of_inst G _ _ _ _ _ _

private def induceNeThenNotMemIso {α : Type*} [DecidableEq α] (G : SimpleGraph α) (c : α)
    (D : Finset ↑({x : α | x ≠ c} : Set α)) :
    (G.induce {x : α | x ≠ c}).induce {y | y ∉ D} ≃g
      G.induce {x | x ∉ insert c (D.map ⟨Subtype.val, Subtype.val_injective⟩)} where
  toEquiv :=
    { toFun y := ⟨y.1.1, by
        change y.1.1 ∉ insert c (D.map ⟨Subtype.val, Subtype.val_injective⟩)
        rw [Finset.mem_insert, Finset.mem_map]
        rintro (hxc | ⟨z, hzD, hzx⟩)
        · exact y.1.2 hxc
        · have hyz : y.1 = z := Subtype.ext hzx.symm
          exact y.2 (hyz ▸ hzD)⟩
      invFun x := ⟨⟨x.1, fun h ↦ x.2 (Finset.mem_insert.mpr (Or.inl h))⟩, by
        change (⟨x.1, _⟩ : ↑({x : α | x ≠ c} : Set α)) ∉ D
        intro hmem
        exact x.2 (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, hmem, rfl⟩))⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_rel_iff' {_ _} := Iff.rfl

/-- Characteristic polynomial of `pendantOne G a`. -/
theorem charpoly_adjMatrix_pendantOne {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (G : SimpleGraph α) [DecidableRel G.Adj] (a : α)
    [DecidableRel (pendantOne G a).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({a} : Finset α)}).Adj] :
    ((pendantOne G a).adjMatrix R).charpoly =
      Polynomial.X * (G.adjMatrix R).charpoly -
        ((G.induce {x : α | x ∉ ({a} : Finset α)}).adjMatrix R).charpoly := by
  classical
  have hiso : pendantOne G a ≃g SimpleGraph.bridgeJoin G (⊥ : SimpleGraph Unit) a () :=
    { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
  have hbridge :=
    SimpleGraph.charpoly_adjMatrix_bridgeJoin (R := R) G (⊥ : SimpleGraph Unit) a ()
  have hUnit : ((⊥ : SimpleGraph Unit).adjMatrix R).charpoly = Polynomial.X :=
    SimpleGraph.charpoly_adjMatrix_of_unique (⊥ : SimpleGraph Unit) R
  rw [hiso.charpoly_adjMatrix_eq R, hbridge, hUnit, charpoly_induce_unit_ne R,
    charpoly_induce_to_classical G {x : α | x ≠ a},
    charpoly_induce_ne_eq_notMem_singleton G a]
  conv_rhs => rw [charpoly_induce_to_classical G {x : α | x ∉ ({a} : Finset α)}]
  ring

private def pendantOneInduceNeIso {α : Type*} (G : SimpleGraph α) {a c : α} (hac : a ≠ c) :
    (pendantOne G a).induce {x : α ⊕ Unit | x ≠ .inl c} ≃g
      pendantOne (G.induce {x : α | x ≠ c}) ⟨a, hac⟩ where
  toEquiv :=
    { toFun
        | ⟨.inl x, hx⟩ => .inl ⟨x, fun h ↦ hx (congrArg Sum.inl h)⟩
        | ⟨.inr (), _⟩ => .inr ()
      invFun
        | .inl x => ⟨.inl x.1, fun h ↦ x.2 (Sum.inl.inj h)⟩
        | .inr () => ⟨.inr (), Sum.inr_ne_inl⟩
      left_inv
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr (), _⟩ => rfl
      right_inv
        | .inl ⟨_, _⟩ => rfl
        | .inr () => rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨x | ⟨⟩, hx⟩ <;> rcases y with ⟨y | ⟨⟩, hy⟩ <;>
      simp [Subtype.ext_iff]

/-- Characteristic polynomial of `pendantTwo G a b` for distinct `a ≠ b`. -/
theorem charpoly_adjMatrix_pendantTwo {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (G : SimpleGraph α) [DecidableRel G.Adj] {a b : α} (hab : a ≠ b)
    [DecidableRel (pendantTwo G a b).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({a} : Finset α)}).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({b} : Finset α)}).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({a, b} : Finset α)}).Adj] :
    ((pendantTwo G a b).adjMatrix R).charpoly =
      Polynomial.X ^ 2 * (G.adjMatrix R).charpoly -
        Polynomial.X * ((G.induce {x : α | x ∉ ({a} : Finset α)}).adjMatrix R).charpoly -
        Polynomial.X * ((G.induce {x : α | x ∉ ({b} : Finset α)}).adjMatrix R).charpoly +
        ((G.induce {x : α | x ∉ ({a, b} : Finset α)}).adjMatrix R).charpoly := by
  classical
  let _ := Classical.decRel (pendantOne G a).Adj
  let _ := Classical.decRel ((pendantOne G a).induce {x | x ≠ .inl b}).Adj
  let _ := Classical.decRel (G.induce {x | x ≠ b}).Adj
  let a' : ↑({x : α | x ≠ b} : Set α) := ⟨a, hab⟩
  let _ := Classical.decRel ((G.induce {x | x ≠ b}).induce {y | y ∉ ({a'} : Finset _)}).Adj
  have hiso : pendantTwo G a b ≃g
      SimpleGraph.bridgeJoin (pendantOne G a) (⊥ : SimpleGraph Unit) (.inl b) () :=
    { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
  have hp1 : ((pendantTwo G a b).adjMatrix R).charpoly =
      Polynomial.X * ((pendantOne G a).adjMatrix R).charpoly -
        (((pendantOne G a).induce {x | x ≠ .inl b}).adjMatrix R).charpoly := by
    have h := SimpleGraph.charpoly_adjMatrix_bridgeJoin (R := R)
      (pendantOne G a) (⊥ : SimpleGraph Unit) (.inl b) ()
    have hUnit : ((⊥ : SimpleGraph Unit).adjMatrix R).charpoly = Polynomial.X :=
      SimpleGraph.charpoly_adjMatrix_of_unique (⊥ : SimpleGraph Unit) R
    rw [hiso.charpoly_adjMatrix_eq R, h, hUnit, charpoly_induce_unit_ne R,
      charpoly_induce_to_classical (pendantOne G a) {x | x ≠ .inl b}]
    conv_rhs => rw [charpoly_induce_to_classical (pendantOne G a) {x | x ≠ .inl b}]
    ring
  have hdel :
      (((pendantOne G a).induce {x | x ≠ .inl b}).adjMatrix R).charpoly =
        Polynomial.X * ((G.induce {x | x ∉ ({b} : Finset α)}).adjMatrix R).charpoly -
          ((G.induce {x | x ∉ ({a, b} : Finset α)}).adjMatrix R).charpoly := by
    rw [(pendantOneInduceNeIso G hab).charpoly_adjMatrix_eq R,
      charpoly_adjMatrix_pendantOne (G.induce {x | x ≠ b}) a',
      charpoly_induce_to_classical G {x | x ≠ b},
      charpoly_induce_ne_eq_notMem_singleton G b,
      (induceNeThenNotMemIso G b {a'}).charpoly_adjMatrix_eq R]
    have hpair : insert b (({a'} : Finset ↑({x : α | x ≠ b} : Set α)).map
        ⟨Subtype.val, Subtype.val_injective⟩) = ({a, b} : Finset α) := by
      ext x; simp [a', or_comm]
    rw [charpoly_induce_to_classical G {x | x ∉ insert b (({a'} : Finset _).map _)},
      charpoly_induce_finset_eq G hpair]
    conv_rhs =>
      rw [charpoly_induce_to_classical G {x | x ∉ ({b} : Finset α)},
        charpoly_induce_to_classical G {x | x ∉ ({a, b} : Finset α)}]
  rw [hp1, charpoly_adjMatrix_pendantOne G a, hdel,
    charpoly_induce_to_classical G {x | x ∉ ({a} : Finset α)},
    charpoly_induce_to_classical G {x | x ∉ ({b} : Finset α)},
    charpoly_induce_to_classical G {x | x ∉ ({a, b} : Finset α)}]
  conv_rhs =>
    rw [charpoly_induce_to_classical G {x | x ∉ ({a} : Finset α)},
      charpoly_induce_to_classical G {x | x ∉ ({b} : Finset α)},
      charpoly_induce_to_classical G {x | x ∉ ({a, b} : Finset α)}]
  ring

private def pendantTwoInduceNeIso {α : Type*} (G : SimpleGraph α) {a b c : α}
    (hac : a ≠ c) (hbc : b ≠ c) :
    (pendantTwo G a b).induce {x : (α ⊕ Unit) ⊕ Unit | x ≠ .inl (.inl c)} ≃g
      pendantTwo (G.induce {x : α | x ≠ c}) ⟨a, hac⟩ ⟨b, hbc⟩ where
  toEquiv :=
    { toFun
        | ⟨.inl (.inl x), hx⟩ => .inl (.inl ⟨x, fun h ↦ hx (congrArg (Sum.inl ∘ Sum.inl) h)⟩)
        | ⟨.inl (.inr ()), _⟩ => .inl (.inr ())
        | ⟨.inr (), _⟩ => .inr ()
      invFun
        | .inl (.inl x) => ⟨.inl (.inl x.1), fun h ↦ x.2 (Sum.inl.inj (Sum.inl.inj h))⟩
        | .inl (.inr ()) => ⟨.inl (.inr ()), fun h ↦ Sum.inr_ne_inl (Sum.inl.inj h)⟩
        | .inr () => ⟨.inr (), Sum.inr_ne_inl⟩
      left_inv
        | ⟨.inl (.inl _), _⟩ => rfl
        | ⟨.inl (.inr ()), _⟩ => rfl
        | ⟨.inr (), _⟩ => rfl
      right_inv
        | .inl (.inl ⟨_, _⟩) => rfl
        | .inl (.inr ()) => rfl
        | .inr () => rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨(x | ⟨⟩) | ⟨⟩, hx⟩ <;> rcases y with ⟨(y | ⟨⟩) | ⟨⟩, hy⟩ <;>
      simp [Subtype.ext_iff]

/-- Characteristic polynomial of `pendantThree G a b c` for pairwise distinct `a, b, c`. -/
theorem charpoly_adjMatrix_pendantThree {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (G : SimpleGraph α) [DecidableRel G.Adj] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    [DecidableRel (pendantThree G a b c).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({a} : Finset α)}).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({b} : Finset α)}).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({c} : Finset α)}).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({a, b} : Finset α)}).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({a, c} : Finset α)}).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({b, c} : Finset α)}).Adj]
    [DecidableRel (G.induce {x : α | x ∉ ({a, b, c} : Finset α)}).Adj] :
    ((pendantThree G a b c).adjMatrix R).charpoly =
      Polynomial.X ^ 3 * (G.adjMatrix R).charpoly -
        Polynomial.X ^ 2 * ((G.induce {x : α | x ∉ ({a} : Finset α)}).adjMatrix R).charpoly -
        Polynomial.X ^ 2 * ((G.induce {x : α | x ∉ ({b} : Finset α)}).adjMatrix R).charpoly +
        Polynomial.X * ((G.induce {x : α | x ∉ ({a, b} : Finset α)}).adjMatrix R).charpoly -
        Polynomial.X ^ 2 * ((G.induce {x : α | x ∉ ({c} : Finset α)}).adjMatrix R).charpoly +
        Polynomial.X * ((G.induce {x : α | x ∉ ({a, c} : Finset α)}).adjMatrix R).charpoly +
        Polynomial.X * ((G.induce {x : α | x ∉ ({b, c} : Finset α)}).adjMatrix R).charpoly -
        ((G.induce {x : α | x ∉ ({a, b, c} : Finset α)}).adjMatrix R).charpoly := by
  classical
  let ac : ↑({x : α | x ≠ c} : Set α) := ⟨a, hac⟩
  let bc : ↑({x : α | x ≠ c} : Set α) := ⟨b, hbc⟩
  let _ := Classical.decRel (pendantTwo G a b).Adj
  let _ := Classical.decRel ((pendantTwo G a b).induce {x | x ≠ .inl (.inl c)}).Adj
  let _ := Classical.decRel (pendantTwo (G.induce {x | x ≠ c}) ac bc).Adj
  let _ := Classical.decRel (G.induce {x | x ≠ c}).Adj
  let _ := Classical.decRel ((G.induce {x | x ≠ c}).induce {y | y ∉ ({ac} : Finset _)}).Adj
  let _ := Classical.decRel ((G.induce {x | x ≠ c}).induce {y | y ∉ ({bc} : Finset _)}).Adj
  let _ :=
    Classical.decRel ((G.induce {x | x ≠ c}).induce {y | y ∉ ({ac, bc} : Finset _)}).Adj
  have hiso : pendantThree G a b c ≃g
      SimpleGraph.bridgeJoin (pendantTwo G a b) (⊥ : SimpleGraph Unit) (.inl (.inl c)) () :=
    { toEquiv := Equiv.refl _, map_rel_iff' := Iff.rfl }
  have hp2 : ((pendantThree G a b c).adjMatrix R).charpoly =
      Polynomial.X * ((pendantTwo G a b).adjMatrix R).charpoly -
        (((pendantTwo G a b).induce {x | x ≠ .inl (.inl c)}).adjMatrix R).charpoly := by
    have h := SimpleGraph.charpoly_adjMatrix_bridgeJoin (R := R)
      (pendantTwo G a b) (⊥ : SimpleGraph Unit) (.inl (.inl c)) ()
    have hUnit : ((⊥ : SimpleGraph Unit).adjMatrix R).charpoly = Polynomial.X :=
      SimpleGraph.charpoly_adjMatrix_of_unique (⊥ : SimpleGraph Unit) R
    rw [hiso.charpoly_adjMatrix_eq R, h, hUnit, charpoly_induce_unit_ne R,
      charpoly_induce_to_classical (pendantTwo G a b) {x | x ≠ .inl (.inl c)}]
    conv_rhs =>
      rw [charpoly_induce_to_classical (pendantTwo G a b) {x | x ≠ .inl (.inl c)}]
    ring
  have hab' : ac ≠ bc := fun h ↦ hab (congrArg Subtype.val h)
  have hdel :
      (((pendantTwo G a b).induce {x | x ≠ .inl (.inl c)}).adjMatrix R).charpoly =
        Polynomial.X ^ 2 * ((G.induce {x | x ∉ ({c} : Finset α)}).adjMatrix R).charpoly -
          Polynomial.X * ((G.induce {x | x ∉ ({a, c} : Finset α)}).adjMatrix R).charpoly -
          Polynomial.X * ((G.induce {x | x ∉ ({b, c} : Finset α)}).adjMatrix R).charpoly +
          ((G.induce {x | x ∉ ({a, b, c} : Finset α)}).adjMatrix R).charpoly := by
    rw [(pendantTwoInduceNeIso G hac hbc).charpoly_adjMatrix_eq R,
      charpoly_adjMatrix_pendantTwo (G.induce {x | x ≠ c}) hab',
      charpoly_induce_to_classical G {x | x ≠ c},
      charpoly_induce_ne_eq_notMem_singleton G c,
      (induceNeThenNotMemIso G c {ac}).charpoly_adjMatrix_eq R,
      (induceNeThenNotMemIso G c {bc}).charpoly_adjMatrix_eq R,
      (induceNeThenNotMemIso G c {ac, bc}).charpoly_adjMatrix_eq R]
    have h1 : insert c (({ac} : Finset ↑({x : α | x ≠ c} : Set α)).map
        ⟨Subtype.val, Subtype.val_injective⟩) = ({a, c} : Finset α) := by
      ext x; simp [ac, or_comm]
    have h2 : insert c (({bc} : Finset ↑({x : α | x ≠ c} : Set α)).map
        ⟨Subtype.val, Subtype.val_injective⟩) = ({b, c} : Finset α) := by
      ext x; simp [bc, or_comm]
    have h3 : insert c (({ac, bc} : Finset ↑({x : α | x ≠ c} : Set α)).map
        ⟨Subtype.val, Subtype.val_injective⟩) = ({a, b, c} : Finset α) := by
      ext x
      simp only [ac, bc, Finset.mem_insert, Finset.mem_map, Finset.mem_singleton,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact Or.inr (Or.inr rfl)
        · rcases hy with hya | hyb
          · exact Or.inl (congrArg Subtype.val hya)
          · exact Or.inr (Or.inl (congrArg Subtype.val hyb))
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨⟨x, hac⟩, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨⟨x, hbc⟩, Or.inr rfl, rfl⟩
        · exact Or.inl rfl
    rw [charpoly_induce_to_classical G {x | x ∉ insert c (({ac} : Finset _).map _)},
      charpoly_induce_to_classical G {x | x ∉ insert c (({bc} : Finset _).map _)},
      charpoly_induce_to_classical G {x | x ∉ insert c (({ac, bc} : Finset _).map _)},
      charpoly_induce_finset_eq G h1, charpoly_induce_finset_eq G h2,
      charpoly_induce_finset_eq G h3]
    conv_rhs =>
      rw [charpoly_induce_to_classical G {x | x ∉ ({c} : Finset α)},
        charpoly_induce_to_classical G {x | x ∉ ({a, c} : Finset α)},
        charpoly_induce_to_classical G {x | x ∉ ({b, c} : Finset α)},
        charpoly_induce_to_classical G {x | x ∉ ({a, b, c} : Finset α)}]
  rw [hp2, charpoly_adjMatrix_pendantTwo G hab, hdel,
    charpoly_induce_to_classical G {x | x ∉ ({a} : Finset α)},
    charpoly_induce_to_classical G {x | x ∉ ({b} : Finset α)},
    charpoly_induce_to_classical G {x | x ∉ ({c} : Finset α)},
    charpoly_induce_to_classical G {x | x ∉ ({a, b} : Finset α)},
    charpoly_induce_to_classical G {x | x ∉ ({a, c} : Finset α)},
    charpoly_induce_to_classical G {x | x ∉ ({b, c} : Finset α)},
    charpoly_induce_to_classical G {x | x ∉ ({a, b, c} : Finset α)}]
  conv_rhs =>
    rw [charpoly_induce_to_classical G {x | x ∉ ({a} : Finset α)},
      charpoly_induce_to_classical G {x | x ∉ ({b} : Finset α)},
      charpoly_induce_to_classical G {x | x ∉ ({c} : Finset α)},
      charpoly_induce_to_classical G {x | x ∉ ({a, b} : Finset α)},
      charpoly_induce_to_classical G {x | x ∉ ({a, c} : Finset α)},
      charpoly_induce_to_classical G {x | x ∉ ({b, c} : Finset α)},
      charpoly_induce_to_classical G {x | x ∉ ({a, b, c} : Finset α)}]
  ring

end IteratedPendants

end Section8AttachDefs

end Papers.arxiv_2411_07214
