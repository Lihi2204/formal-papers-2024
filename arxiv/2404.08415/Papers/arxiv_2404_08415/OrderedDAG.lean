module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Fintype.Basic
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.WellFounded

/-!
# Ordered Directed Acyclic Graphs, Relaxed $k$-ary Trees, DFS Postorder, and Compacted Trees

This module formalizes the ordered DAG and relaxed $k$-ary tree carriers, left-to-right DFS
postorder and spine structure, canonical postorder representatives, unfolded $k$-ary trees, and
compacted $k$-ary tree characterizations from Section 2 of Manosij Ghosh Dastidar and Michael
Wallner, *Asymptotics of relaxed $k$-ary trees* (`arXiv:2404.08415v1`).

## Main declarations

- `OrderedDAG`, `OrderedDAG.toQuiver`, `OrderedDAG.Iso`.
- `RelaxedTree`, `RelaxedTree.Iso`,
  `RelaxedTree.Iso.instSubsingletonIso`, `RelaxedTreeIsoClass`.
- `RelaxedTree.dfsPrePost`, `RelaxedTree.postorderList`,
  `RelaxedTree.postorder`, `RelaxedTree.discoverOrder`,
  `RelaxedTree.IsInternalEdge`, `RelaxedTree.IsPointer`,
  `RelaxedTree.IsInternalNode`, `RelaxedTree.IsCherry`,
  `PostorderRelaxedTree`, `relaxedTreeIsoClassEquivPostorder`.
- `KaryTree`, `RelaxedTree.unfoldTree`,
  `RelaxedTree.IsCompacted`, `CompactedTreeIsoClass`,
  `RelaxedTree.isCompacted_iff_children_injective`,
  `RelaxedTree.exists_isCherry_children_eq_of_not_isCompacted`.

## Source correspondence

- Section 2 (`main.tex` lines 234--297, 404--413): ordered DAGs, relaxed $k$-ary trees, DFS spine,
  internal edges, pointers, internal nodes, cherries, postorder labeling, compacted $k$-ary trees,
  and the child-tuple and cherry characterization of compacted $k$-ary trees.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2404_08415

/-! ### Ordered Directed Acyclic Graphs -/

section OrderedDAG
/-- Vertex type synonym equipping `V` with the slot-indexed `Quiver` of `children : V → List V`. -/
@[expose] def ChildrenQuiver {V : Type*} (_children : V → List V) : Type _ := V
/-- Canonical slot-indexed `Quiver` instance on `ChildrenQuiver children`. -/
instance instQuiverChildrenQuiver {V : Type*} (children : V → List V) :
    Quiver (ChildrenQuiver children) :=
  ⟨fun (u v : V) ↦ { idx : Fin (children u).length // (children u)[idx.1] = v }⟩
/-- Explicit `Quiver V` structure induced by `children : V → List V`. -/
@[expose, instance_reducible] def childrenQuiver {V : Type*} (children : V → List V) : Quiver V :=
  ⟨fun u v ↦ { idx : Fin (children u).length // (children u)[idx.1] = v }⟩
private theorem transGen_of_path_pos {V : Type*} {children : V → List V}
    {u v : ChildrenQuiver children} (p : Quiver.Path u v) (hp : 0 < p.length) :
    Relation.TransGen (fun a b : V ↦ b ∈ children a) u v := by
  induction p with
  | nil => cases hp
  | @cons b c q e ih =>
    have hmem : (c : V) ∈ children b := e.2 ▸ List.getElem_mem e.1.2
    exact (Nat.eq_zero_or_pos q.length).elim
      (fun h0 ↦ q.eq_of_length_zero h0 ▸ .single hmem) fun hpos ↦ (ih hpos).tail hmem
private theorem exists_path_pos_of_transGen {V : Type*} {children : V → List V} {u v : V}
    (h : Relation.TransGen (fun a b ↦ b ∈ children a) u v) :
    ∃ p : @Quiver.Path (ChildrenQuiver children) _ u v, 0 < p.length := by
  induction h with
  | @single b hmem =>
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    let u' : ChildrenQuiver children := u; let b' : ChildrenQuiver children := b
    exact ⟨(Quiver.Path.nil : Quiver.Path u' u').cons ⟨⟨i, hi⟩, heq⟩, Nat.zero_lt_succ _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, _⟩ := ih; obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hbc
    let b' : ChildrenQuiver children := b; let c' : ChildrenQuiver children := c
    exact ⟨p.cons (⟨⟨i, hi⟩, heq⟩ : b' ⟶ c'), Nat.zero_lt_succ _⟩
/-- Closed paths in `ChildrenQuiver children` all have length zero iff `Relation.TransGen` of child
membership is irreflexive. -/
theorem childrenQuiver_forall_length_eq_zero_iff_transGen_irrefl {V : Type*}
    (children : V → List V) :
    (∀ v : ChildrenQuiver children, ∀ p : Quiver.Path v v, p.length = 0) ↔
      ∀ x : V, ¬ Relation.TransGen (fun u v ↦ v ∈ children u) x x :=
  ⟨fun hacyc x htr ↦ let ⟨p, hp⟩ := exists_path_pos_of_transGen htr; (Nat.ne_of_gt hp) (hacyc x p),
    fun hirr v p ↦ Classical.byContradiction fun hne ↦
      hirr v (transGen_of_path_pos p (Nat.pos_of_ne_zero hne))⟩
/-- `TauCeti.Quiver.IsAcyclic` on `ChildrenQuiver children` iff `Relation.TransGen` of child
membership is irreflexive. -/
theorem childrenQuiver_isAcyclic_iff_transGen_irrefl {V : Type*} (children : V → List V) :
    TauCeti.Quiver.IsAcyclic (ChildrenQuiver children) ↔
      ∀ x : V, ¬ Relation.TransGen (fun u v ↦ v ∈ children u) x x :=
  TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero.trans
    (childrenQuiver_forall_length_eq_zero_iff_transGen_irrefl children)
/-- An *ordered directed acyclic graph* (ordered DAG) on vertex type `V` equips each vertex with a
left-to-right ordered list of outgoing edges (`children : V → List V`, permitting parallel edges)
such that every closed directed path has length zero. -/
@[ext] structure OrderedDAG (V : Type*) where
  /-- Left-to-right ordered list of children (outgoing edge targets) of each vertex. -/
  children : V → List V
  /-- Directed acyclicity: every closed directed path in the slot-indexed quiver has length zero. -/
  acyclic : ∀ v : ChildrenQuiver children, ∀ p : Quiver.Path v v, p.length = 0
namespace OrderedDAG
variable {V V₁ V₂ V₃ : Type*}
/-- Canonical slot-indexed `Quiver V` structure associated with an ordered DAG `G`. -/
@[expose, instance_reducible] def toQuiver (G : OrderedDAG V) : Quiver V :=
  childrenQuiver G.children
/-- Definitional unfolding of `OrderedDAG.toQuiver`. -/
theorem toQuiver_def (G : OrderedDAG V) : G.toQuiver = childrenQuiver G.children := rfl
/-- Vertex type synonym of `G` equipped with its canonical `Quiver` instance. -/
abbrev QuiverVertex (G : OrderedDAG V) : Type _ := ChildrenQuiver G.children
/-- Construct an `OrderedDAG` from irreflexivity of `Relation.TransGen` of child membership. -/
@[expose] def ofTransGenIrrefl (children : V → List V)
    (hirr : ∀ x : V, ¬ Relation.TransGen (fun u v ↦ v ∈ children u) x x) : OrderedDAG V :=
  ⟨children, (childrenQuiver_forall_length_eq_zero_iff_transGen_irrefl children).mpr hirr⟩
/-- The slot-indexed quiver of an ordered DAG satisfies `TauCeti.Quiver.IsAcyclic`. -/
theorem isAcyclic_quiverVertex (G : OrderedDAG V) : TauCeti.Quiver.IsAcyclic G.QuiverVertex :=
  TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero.mpr G.acyclic
/-- No vertex of an ordered DAG reaches itself by a non-empty chain of child steps. -/
theorem not_transGen_mem_children (G : OrderedDAG V) (x : V) :
    ¬ Relation.TransGen (fun u v ↦ v ∈ G.children u) x x :=
  (childrenQuiver_forall_length_eq_zero_iff_transGen_irrefl G.children).mp G.acyclic x
/-- Irreflexivity of `Relation.TransGen` of child membership in an ordered DAG. -/
theorem isIrrefl_transGen_mem_children (G : OrderedDAG V) :
    Std.Irrefl (Relation.TransGen fun u v ↦ v ∈ G.children u) := ⟨G.not_transGen_mem_children⟩
@[simp] theorem self_not_mem_children (G : OrderedDAG V) (x : V) : x ∉ G.children x :=
  fun hx ↦ G.not_transGen_mem_children x (Relation.TransGen.single hx)
/-- On a finite vertex type, transitive child reachability in an ordered DAG is well-founded. -/
theorem wellFounded_transGen_mem_children [Finite V] (G : OrderedDAG V) :
    WellFounded (Relation.TransGen fun u v ↦ v ∈ G.children u) := by
  have _ := G.isIrrefl_transGen_mem_children; exact Finite.wellFounded_of_trans_of_irrefl _
/-- On a finite vertex type, the upward parent relation `fun u v ↦ v ∈ G.children u` is
well-founded (sources are minimal). -/
theorem wellFounded_mem_children_flip [Finite V] (G : OrderedDAG V) :
    WellFounded (fun u v ↦ v ∈ G.children u) :=
  Subrelation.wf (fun {_ _} h ↦ Relation.TransGen.single h) G.wellFounded_transGen_mem_children
/-- On a finite vertex type, the downward child relation `fun w u ↦ w ∈ G.children u` is
well-founded (sinks are minimal). -/
theorem wellFounded_mem_children [Finite V] (G : OrderedDAG V) :
    WellFounded (fun w u ↦ w ∈ G.children u) := by
  let r : V → V → Prop := fun w u ↦ Relation.TransGen (fun a b ↦ b ∈ G.children a) u w
  have _ : IsTrans V r := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have _ : Std.Irrefl r := ⟨G.not_transGen_mem_children⟩
  exact Subrelation.wf (fun {_ _} h ↦ .single h) (Finite.wellFounded_of_trans_of_irrefl r)
/-- Bundled isomorphism between ordered DAGs `G₁` and `G₂`: a vertex bijection preserving ordered
child lists. -/
@[ext] structure Iso (G₁ : OrderedDAG V₁) (G₂ : OrderedDAG V₂) where
  /-- Underlying bijection on vertices. -/
  toEquiv : V₁ ≃ V₂
  /-- Compatibility with left-to-right ordered child lists. -/
  map_children : ∀ u : V₁, (G₁.children u).map toEquiv = G₂.children (toEquiv u)

namespace Iso
/-- Coercion of an ordered DAG isomorphism to a vertex function. -/
instance instCoeFun {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂} :
    CoeFun (Iso G₁ G₂) (fun _ ↦ V₁ → V₂) := ⟨fun e ↦ e.toEquiv⟩
@[simp, grind =] theorem map_children_eq {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂} (e : Iso G₁ G₂)
    (u : V₁) : (G₁.children u).map e = G₂.children (e u) := e.map_children u
@[simp, grind =] theorem mem_children_iff {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂} (e : Iso G₁ G₂)
    {u w : V₁} : e w ∈ G₂.children (e u) ↔ w ∈ G₁.children u := by
  rw [← e.map_children_eq u, List.mem_map_of_injective e.toEquiv.injective]
/-- Identity isomorphism of an ordered DAG. -/
@[expose] def refl (G : OrderedDAG V) : Iso G G := ⟨Equiv.refl V, fun _ ↦ by simp⟩
@[simp, grind =] theorem refl_apply (G : OrderedDAG V) (u : V) : Iso.refl G u = u := rfl
@[simp, grind =] theorem refl_toEquiv (G : OrderedDAG V) :
    (Iso.refl G).toEquiv = Equiv.refl V := rfl
/-- Inverse of an ordered DAG isomorphism. -/
@[expose] def symm {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂} (e : Iso G₁ G₂) : Iso G₂ G₁ where
  toEquiv := e.toEquiv.symm
  map_children v := by
    have h := congrArg (List.map e.toEquiv.symm) (e.map_children (e.toEquiv.symm v))
    rw [List.map_map, Equiv.symm_comp_self, List.map_id, e.toEquiv.apply_symm_apply] at h
    exact h.symm
@[simp, grind =] theorem symm_toEquiv {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂} (e : Iso G₁ G₂) :
    e.symm.toEquiv = e.toEquiv.symm := rfl
theorem symm_apply_apply {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂}
    (e : Iso G₁ G₂) (u : V₁) : e.symm (e u) = u := e.toEquiv.symm_apply_apply u
theorem apply_symm_apply {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂}
    (e : Iso G₁ G₂) (v : V₂) : e (e.symm v) = v := e.toEquiv.apply_symm_apply v
/-- Composition of ordered DAG isomorphisms. -/
@[expose] def trans {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂} {G₃ : OrderedDAG V₃}
    (e₁₂ : Iso G₁ G₂) (e₂₃ : Iso G₂ G₃) : Iso G₁ G₃ :=
  ⟨e₁₂.toEquiv.trans e₂₃.toEquiv, fun _ ↦ by simp [← List.map_map]⟩
@[simp, grind =] theorem trans_toEquiv {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂}
    {G₃ : OrderedDAG V₃} (e₁₂ : Iso G₁ G₂) (e₂₃ : Iso G₂ G₃) :
    (e₁₂.trans e₂₃).toEquiv = e₁₂.toEquiv.trans e₂₃.toEquiv := rfl
@[simp, grind =] theorem trans_apply {G₁ : OrderedDAG V₁} {G₂ : OrderedDAG V₂} {G₃ : OrderedDAG V₃}
    (e₁₂ : Iso G₁ G₂) (e₂₃ : Iso G₂ G₃) (u : V₁) : (e₁₂.trans e₂₃) u = e₂₃ (e₁₂ u) := rfl
end Iso
end OrderedDAG
end OrderedDAG

/-! ### Relaxed $k$-ary Trees, Reachability, Rigidity, and Isomorphism Classes -/

section RelaxedTree

/-- A *relaxed `k`-ary tree* on a finite vertex type `V` is an ordered DAG with a unique `source`
(in-degree `0`) and a unique `sink` (out-degree `0`) in which every non-sink vertex has exactly
`k` ordered outgoing edges. -/
structure RelaxedTree (k : ℕ) (V : Type*) [Fintype V] extends OrderedDAG V where
  /-- Unique source vertex (having no incoming edges). -/
  source : V
  /-- Exact characterization of `source` as the unique vertex absent from all child lists. -/
  eq_source_iff : ∀ v : V, v = source ↔ ∀ u : V, v ∉ children u
  /-- Unique sink vertex (having no outgoing edges). -/
  sink : V
  /-- Exact characterization of `sink` as the unique vertex with empty child list. -/
  eq_sink_iff : ∀ v : V, v = sink ↔ children v = []
  /-- Every vertex other than `sink` has out-degree `k`. -/
  length_children_of_ne_sink : ∀ v : V, v ≠ sink → (children v).length = k

namespace RelaxedTree
variable {k : ℕ} {V V₁ V₂ V₃ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype V₃]
/-- Two relaxed `k`-ary trees on `V` are equal iff they have the same ordered `children` lists. -/
@[ext] theorem ext {R₁ R₂ : RelaxedTree k V} (h : ∀ u : V, R₁.children u = R₂.children u) :
    R₁ = R₂ := by
  have hdag : R₁.toOrderedDAG = R₂.toOrderedDAG := OrderedDAG.ext (funext h)
  have hsrc : R₁.source = R₂.source :=
    ((R₁.eq_source_iff R₂.source).mpr fun u ↦ h u ▸ (R₂.eq_source_iff R₂.source).mp rfl u).symm
  have hsnk : R₁.sink = R₂.sink :=
    ((R₁.eq_sink_iff R₂.sink).mpr ((h R₂.sink).trans ((R₂.eq_sink_iff R₂.sink).mp rfl))).symm
  cases R₁; cases R₂; cases hdag; cases hsrc; cases hsnk; rfl
@[simp, grind =] theorem children_sink (R : RelaxedTree k V) : R.children R.sink = [] :=
  (R.eq_sink_iff R.sink).mp rfl
@[simp, grind =] theorem children_eq_nil_iff (R : RelaxedTree k V) {v : V} :
    R.children v = [] ↔ v = R.sink := (R.eq_sink_iff v).symm
theorem length_children_sink (R : RelaxedTree k V) :
    (R.children R.sink).length = 0 := by simp
@[simp] theorem source_not_mem_children (R : RelaxedTree k V) (u : V) :
    R.source ∉ R.children u := (R.eq_source_iff R.source).mp rfl u
/-- Every vertex other than `R.source` belongs to `R.children u` for some parent `u`. -/
theorem exists_mem_children_of_ne_source (R : RelaxedTree k V) {v : V} (hv : v ≠ R.source) :
    ∃ u : V, v ∈ R.children u := by
  by_contra h; push Not at h; exact hv ((R.eq_source_iff v).mpr h)
/-- Every relaxed `k`-ary tree has at least one vertex (`0 < Fintype.card V`). -/
theorem card_pos (R : RelaxedTree k V) : 0 < Fintype.card V := @Fintype.card_pos V _ ⟨R.source⟩
/-- The `i`-th child of a non-sink vertex `v` in a relaxed `k`-ary tree. -/
@[expose] def child (R : RelaxedTree k V) {v : V} (hv : v ≠ R.sink) (i : Fin k) : V :=
  (R.children v)[i.1]'(by rw [R.length_children_of_ne_sink v hv]; exact i.2)
/-- Definitional unfolding of `RelaxedTree.child`. -/
theorem child_def (R : RelaxedTree k V) {v : V} (hv : v ≠ R.sink) (i : Fin k) :
    R.child hv i = (R.children v)[i.1]'(by rw [R.length_children_of_ne_sink v hv]; exact i.2) := rfl
@[simp, grind =] theorem getElem_children_of_ne_sink (R : RelaxedTree k V) {v : V}
    (hv : v ≠ R.sink) (i : ℕ) (hi : i < (R.children v).length) :
    (R.children v)[i]'hi = R.child hv ⟨i, by rwa [R.length_children_of_ne_sink v hv] at hi⟩ := rfl
@[simp] theorem child_mem_children (R : RelaxedTree k V) {v : V} (hv : v ≠ R.sink) (i : Fin k) :
    R.child hv i ∈ R.children v := List.getElem_mem _
/-- For `v ≠ R.sink`, `R.children v` equals `List.ofFn (R.child hv)`. -/
theorem children_eq_ofFn (R : RelaxedTree k V) {v : V} (hv : v ≠ R.sink) :
    R.children v = List.ofFn (R.child hv) :=
  List.ext_getElem (by simp [R.length_children_of_ne_sink v hv]) fun _ _ _ ↦ by simp [child_def]
/-- Membership in `R.children v` (`v ≠ R.sink`) is witnessed by a slot `i : Fin k`. -/
theorem mem_children_iff_exists_child (R : RelaxedTree k V) {v w : V} (hv : v ≠ R.sink) :
    w ∈ R.children v ↔ ∃ i : Fin k, R.child hv i = w := by rw [R.children_eq_ofFn hv, List.mem_ofFn]
/-- Every vertex `v` in a relaxed `k`-ary tree is reachable from `R.source` along `R.children`. -/
theorem reachable_from_source (R : RelaxedTree k V) (v : V) :
    Relation.ReflTransGen (fun a b ↦ b ∈ R.children a) R.source v := by
  refine R.wellFounded_mem_children_flip.induction
    (C := fun x ↦ Relation.ReflTransGen (fun a b ↦ b ∈ R.children a) R.source x) v fun x ih ↦ ?_
  by_cases hx : x = R.source
  · exact hx ▸ Relation.ReflTransGen.refl
  · obtain ⟨u, hu⟩ := R.exists_mem_children_of_ne_source hx; exact (ih u hu).tail hu
/-- Every vertex `v` in a relaxed `k`-ary tree reaches `R.sink` along `R.children`. -/
theorem reaches_sink (R : RelaxedTree k V) (v : V) :
    Relation.ReflTransGen (fun a b ↦ b ∈ R.children a) v R.sink := by
  refine R.wellFounded_mem_children.induction
    (C := fun x ↦ Relation.ReflTransGen (fun a b ↦ b ∈ R.children a) x R.sink) v fun x ih ↦ ?_
  by_cases hx : x = R.sink
  · exact hx ▸ Relation.ReflTransGen.refl
  · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil (R.children x) (mt R.children_eq_nil_iff.mp hx)
    exact Relation.ReflTransGen.head hw (ih w hw)
/-- Bundled isomorphism between relaxed `k`-ary trees `R₁` and `R₂`. -/
@[ext] structure Iso (R₁ : RelaxedTree k V₁) (R₂ : RelaxedTree k V₂) where
  /-- Underlying bijection on vertices. -/
  toEquiv : V₁ ≃ V₂
  /-- Compatibility with left-to-right ordered child lists. -/
  map_children : ∀ u : V₁, (R₁.children u).map toEquiv = R₂.children (toEquiv u)

namespace Iso
/-- Underlying ordered DAG isomorphism of a relaxed-tree isomorphism. -/
@[expose] def toOrderedDAGIso {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂} (e : Iso R₁ R₂) :
    R₁.toOrderedDAG.Iso R₂.toOrderedDAG := ⟨e.toEquiv, e.map_children⟩
/-- Coercion of a relaxed-tree isomorphism to a vertex function. -/
instance instCoeFun {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂} :
    CoeFun (Iso R₁ R₂) (fun _ ↦ V₁ → V₂) := ⟨fun e ↦ e.toEquiv⟩
@[simp, grind =] theorem map_children_eq {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) (u : V₁) : (R₁.children u).map e = R₂.children (e u) := e.map_children u
@[simp, grind =] theorem mem_children_iff {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) {u w : V₁} : e w ∈ R₂.children (e u) ↔ w ∈ R₁.children u :=
  e.toOrderedDAGIso.mem_children_iff

/-- Every isomorphism of relaxed `k`-ary trees automatically preserves `source`. -/
@[simp, grind =] theorem map_source {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) : e R₁.source = R₂.source := by
  rw [R₂.eq_source_iff]; intro u₂; obtain ⟨u₁, rfl⟩ := e.toEquiv.surjective u₂
  exact mt e.mem_children_iff.mp (R₁.source_not_mem_children u₁)
/-- Every isomorphism of relaxed `k`-ary trees automatically preserves `sink`. -/
@[simp, grind =] theorem map_sink {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) : e R₁.sink = R₂.sink := by
  rw [R₂.eq_sink_iff, ← e.map_children_eq R₁.sink, R₁.children_sink, List.map_nil]
@[simp, grind =] theorem eq_sink_iff {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) {v : V₁} : e v = R₂.sink ↔ v = R₁.sink :=
  e.map_sink ▸ e.toEquiv.injective.eq_iff
@[simp, grind =] theorem eq_source_iff {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) {v : V₁} : e v = R₂.source ↔ v = R₁.source :=
  e.map_source ▸ e.toEquiv.injective.eq_iff
@[simp, grind =] theorem map_child {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) {v : V₁} (hv : v ≠ R₁.sink) (i : Fin k) :
    e (R₁.child hv i) = R₂.child (mt e.eq_sink_iff.mp hv) i := by
  have hget : ((R₁.children v).map e)[i.1]? = (R₂.children (e v))[i.1]? := by
    rw [e.map_children_eq v]
  rw [List.getElem?_map,
    List.getElem?_eq_getElem (by rw [R₁.length_children_of_ne_sink v hv]; exact i.2),
    List.getElem?_eq_getElem
      (by rw [R₂.length_children_of_ne_sink (e v) (mt e.eq_sink_iff.mp hv)]; exact i.2)] at hget
  exact Option.some.inj hget
/-- Identity isomorphism of a relaxed `k`-ary tree. -/
@[expose] def refl (R : RelaxedTree k V) : Iso R R := ⟨Equiv.refl V, fun _ ↦ by simp⟩
@[simp, grind =] theorem refl_apply (R : RelaxedTree k V) (u : V) : Iso.refl R u = u := rfl
@[simp, grind =] theorem refl_toEquiv (R : RelaxedTree k V) :
    (Iso.refl R).toEquiv = Equiv.refl V := rfl
/-- Inverse of a relaxed `k`-ary tree isomorphism. -/
@[expose] def symm {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂} (e : Iso R₁ R₂) : Iso R₂ R₁ :=
  ⟨e.toEquiv.symm, fun v ↦ e.toOrderedDAGIso.symm.map_children v⟩
@[simp, grind =] theorem symm_toEquiv {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) : e.symm.toEquiv = e.toEquiv.symm := rfl
theorem symm_apply_apply {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) (u : V₁) : e.symm (e u) = u := e.toEquiv.symm_apply_apply u
theorem apply_symm_apply {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) (v : V₂) : e (e.symm v) = v := e.toEquiv.apply_symm_apply v
/-- Composition of relaxed `k`-ary tree isomorphisms. -/
@[expose] def trans {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂} {R₃ : RelaxedTree k V₃}
    (e₁₂ : Iso R₁ R₂) (e₂₃ : Iso R₂ R₃) : Iso R₁ R₃ :=
  ⟨e₁₂.toEquiv.trans e₂₃.toEquiv, (e₁₂.toOrderedDAGIso.trans e₂₃.toOrderedDAGIso).map_children⟩
@[simp, grind =] theorem trans_apply {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    {R₃ : RelaxedTree k V₃} (e₁₂ : Iso R₁ R₂) (e₂₃ : Iso R₂ R₃) (u : V₁) :
    (e₁₂.trans e₂₃) u = e₂₃ (e₁₂ u) := rfl
/-- **Rigidity of relaxed `k`-ary trees**: at most one isomorphism exists between `R₁` and `R₂`. -/
instance instSubsingletonIso {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂} :
    Subsingleton (Iso R₁ R₂) := by
  refine ⟨fun e₁ e₂ ↦ Iso.ext <| Equiv.ext fun v ↦ ?_⟩
  refine R₁.wellFounded_mem_children_flip.induction (C := fun x ↦ e₁ x = e₂ x) v fun x ih ↦ ?_
  by_cases hx : x = R₁.source
  · subst hx; rw [e₁.map_source, e₂.map_source]
  · obtain ⟨u, hu⟩ := R₁.exists_mem_children_of_ne_source hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have h₁ : (R₂.children (e₁ u))[i]? = some (e₁ (R₁.children u)[i]) := by
      rw [← e₁.map_children_eq u, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    have h₂ : (R₂.children (e₂ u))[i]? = some (e₂ (R₁.children u)[i]) := by
      rw [← e₂.map_children_eq u, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    rw [ih u hu] at h₁; exact Option.some.inj (h₁.symm.trans h₂)

/-- Every automorphism of a relaxed `k`-ary tree is the identity. -/
theorem eq_refl {R : RelaxedTree k V} (e : Iso R R) : e = Iso.refl R :=
  Subsingleton.elim e (Iso.refl R)
end Iso

/-- Transport a relaxed `k`-ary tree across a bijection `e : V₁ ≃ V₂`. -/
@[expose] def relabel (R : RelaxedTree k V₁) (e : V₁ ≃ V₂) : RelaxedTree k V₂ where
  toOrderedDAG := OrderedDAG.ofTransGenIrrefl (fun v ↦ (R.children (e.symm v)).map e) fun v htr ↦ by
    have hpull : ∀ {a b : V₂},
        Relation.TransGen (fun x y ↦ y ∈ (R.children (e.symm x)).map e) a b →
          Relation.TransGen (fun x y ↦ y ∈ R.children x) (e.symm a) (e.symm b) := by
      intro a b h; induction h with
      | single hm => rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩; simpa using .single hw
      | tail _ hm ih => rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩; simpa using ih.tail hw
    exact R.not_transGen_mem_children (e.symm v) (hpull htr)
  source := e R.source
  eq_source_iff v := by
    refine ⟨fun h u ↦ ?_, fun h ↦ ?_⟩
    · subst h; change e R.source ∉ (R.children (e.symm u)).map e
      rw [List.mem_map_of_injective e.injective]; exact R.source_not_mem_children (e.symm u)
    · have h' : ∀ u₁ : V₁, e.symm v ∉ R.children u₁ := fun u₁ hm ↦ by
        have hu : v ∉ (R.children (e.symm (e u₁))).map e := h (e u₁)
        rw [e.symm_apply_apply] at hu; exact hu (by simpa using List.mem_map_of_mem (f := e) hm)
      simpa using congrArg e ((R.eq_source_iff (e.symm v)).mpr h')
  sink := e R.sink
  eq_sink_iff v := by
    change v = e R.sink ↔ (R.children (e.symm v)).map e = []
    rw [List.map_eq_nil_iff, R.children_eq_nil_iff]
    exact ⟨fun h ↦ by subst h; simp, fun h ↦ by simpa using congrArg e h⟩
  length_children_of_ne_sink v hv := by
    change ((R.children (e.symm v)).map e).length = k; rw [List.length_map]
    exact R.length_children_of_ne_sink (e.symm v) fun hs ↦
      hv (by simpa [hs] using (e.apply_symm_apply v).symm)
@[simp, grind =] theorem relabel_children (R : RelaxedTree k V₁) (e : V₁ ≃ V₂) (v : V₂) :
    (R.relabel e).children v = (R.children (e.symm v)).map e := rfl
/-- Canonical isomorphism `R.Iso (R.relabel e)` induced by `e : V₁ ≃ V₂`. -/
@[expose] def isoRelabel (R : RelaxedTree k V₁) (e : V₁ ≃ V₂) : R.Iso (R.relabel e) :=
  ⟨e, fun _ ↦ by simp⟩
@[simp, grind =] theorem isoRelabel_apply (R : RelaxedTree k V₁) (e : V₁ ≃ V₂) (u : V₁) :
    R.isoRelabel e u = e u := rfl
variable (k V) in
/-- Isomorphism setoid on `RelaxedTree k V`. -/
@[expose] def instSetoid : Setoid (RelaxedTree k V) where
  r R₁ R₂ := Nonempty (Iso R₁ R₂)
  iseqv := ⟨fun R ↦ ⟨Iso.refl R⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩
variable (k V) in
/-- Finite cardinality instance on `RelaxedTree k V`. -/
noncomputable instance instFintype : Fintype (RelaxedTree k V) := by
  classical
  let encode : RelaxedTree k V → V → Option (Fin k → V) := fun R v ↦
    if hv : v = R.sink then none else some (R.child hv)
  have henc : Function.Injective encode := fun R₁ R₂ h ↦ RelaxedTree.ext fun v ↦ by
    have hv := congrFun h v; dsimp only [encode] at hv; split at hv <;> split at hv
    · rename_i h₁ h₂
      exact (R₁.children_eq_nil_iff.mpr h₁).trans (R₂.children_eq_nil_iff.mpr h₂).symm
    · cases hv
    · cases hv
    · rename_i h₁ h₂; injection hv with hv'
      rw [R₁.children_eq_ofFn h₁, R₂.children_eq_ofFn h₂, hv']
  have _ : Finite (RelaxedTree k V) := Finite.of_injective encode henc
  exact Fintype.ofFinite (RelaxedTree k V)
end RelaxedTree
/-- Isomorphism classes of relaxed `k`-ary trees of total vertex size `n + 1`. -/
@[expose] def RelaxedTreeIsoClass (k n : ℕ) : Type :=
  Quotient (RelaxedTree.instSetoid k (Fin (n + 1)))
end RelaxedTree

/-! ### Left-to-Right DFS, Spine, Pointers, Cherries, and Canonical Postorder -/

section DFS

private theorem idxOf_append_cons_eq_length {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {a : α}
    (hn : (l₁ ++ a :: l₂).Nodup) : (l₁ ++ a :: l₂).idxOf a = l₁.length := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.nodup_cons] at hn
    simp [List.idxOf_cons_ne _ (fun h : x = a ↦ hn.1 (by simp [h])), ih hn.2]
private theorem append_cons_inj_left {α : Type*} {l l₁ l₂ l₁' l₂' : List α} {a : α}
    (hn : l.Nodup) (h₁ : l = l₁ ++ a :: l₂) (h₂ : l = l₁' ++ a :: l₂') : l₁ = l₁' := by
  classical
  have i₁ := idxOf_append_cons_eq_length (h₁ ▸ hn)
  have i₂ := idxOf_append_cons_eq_length (h₂ ▸ hn)
  rw [← h₁] at i₁; rw [← h₂] at i₂
  exact (List.append_inj (h₁.symm.trans h₂) (i₁.symm.trans i₂)).1
private theorem mem_left_iff_idxOf_lt {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {a x : α}
    (hn : (l₁ ++ a :: l₂).Nodup) :
    x ∈ l₁ ↔ (l₁ ++ a :: l₂).idxOf x < (l₁ ++ a :: l₂).idxOf a := by
  rw [idxOf_append_cons_eq_length hn]; induction l₁ with
  | nil => simp
  | cons y ys ih =>
    rw [List.cons_append, List.nodup_cons] at hn
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, List.idxOf_cons_ne _ (Ne.symm hxy), ih hn.2]
private theorem length_eq_card_of_nodup_mem {V : Type*} [Fintype V] {l : List V}
    (hn : l.Nodup) (hm : ∀ x : V, x ∈ l) : l.length = Fintype.card V := by
  classical
  rw [← l.toFinset_card_of_nodup hn]; congr 1; ext x; simp [hm x]
private noncomputable def equivOfNodupMem {V : Type*} [Fintype V] (l : List V)
    (hn : l.Nodup) (hm : ∀ x : V, x ∈ l) : V ≃ Fin (Fintype.card V) := by
  classical
  have hlen := length_eq_card_of_nodup_mem hn hm
  exact { toFun := fun x ↦ ⟨l.idxOf x, by rw [← hlen]; exact List.idxOf_lt_length_iff.mpr (hm x)⟩
          invFun := fun i ↦ l[i.1]'(by rw [hlen]; exact i.2)
          left_inv := fun x ↦ by simp
          right_inv := fun i ↦ Fin.ext (hn.idxOf_getElem i.1 (by rw [hlen]; exact i.2)) }
private theorem equivOfNodupMem_idxOf {V : Type*} [Fintype V] [DecidableEq V] (l : List V)
    (hn : l.Nodup) (hm : ∀ x : V, x ∈ l) (x : V) :
    (equivOfNodupMem l hn hm x).1 = l.idxOf x := by
  have hget : l[(equivOfNodupMem l hn hm x).1]'(by
      rw [length_eq_card_of_nodup_mem hn hm]; exact (equivOfNodupMem l hn hm x).2) = x :=
    (equivOfNodupMem l hn hm).symm_apply_apply x
  simpa [hget] using (hn.idxOf_getElem (equivOfNodupMem l hn hm x).1
    (by rw [length_eq_card_of_nodup_mem hn hm]; exact (equivOfNodupMem l hn hm x).2)).symm
private theorem equivOfNodupMem_lt_of_split {V : Type*} [Fintype V] {l l₁ l₂ : List V}
    {a x : V} (hn : l.Nodup) (hm : ∀ y : V, y ∈ l) (hsplit : l = l₁ ++ a :: l₂) (hx : x ∈ l₁) :
    equivOfNodupMem l hn hm x < equivOfNodupMem l hn hm a := by
  classical
  rw [Fin.lt_def, equivOfNodupMem_idxOf l hn hm x, equivOfNodupMem_idxOf l hn hm a]
  subst hsplit; exact (mem_left_iff_idxOf_lt hn).mp hx
private theorem mem_left_of_equivOfNodupMem_lt {V : Type*} [Fintype V] {l l₁ l₂ : List V}
    {a x : V} (hn : l.Nodup) (hm : ∀ y : V, y ∈ l) (hsplit : l = l₁ ++ a :: l₂)
    (hlt : (equivOfNodupMem l hn hm x).1 < (equivOfNodupMem l hn hm a).1) : x ∈ l₁ := by
  classical
  rw [equivOfNodupMem_idxOf l hn hm x, equivOfNodupMem_idxOf l hn hm a] at hlt
  subst hsplit; exact (mem_left_iff_idxOf_lt hn).mpr hlt
private theorem equivOfNodupMem_map_val {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) {l₁ : List V₁} {l₂ : List V₂} (hmap : l₁.map e = l₂)
    (hn₁ : l₁.Nodup) (hm₁ : ∀ x, x ∈ l₁) (hn₂ : l₂.Nodup) (hm₂ : ∀ y, y ∈ l₂) (u : V₁) :
    (equivOfNodupMem l₂ hn₂ hm₂ (e u)).1 = (equivOfNodupMem l₁ hn₁ hm₁ u).1 := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr e
  let k₁ := equivOfNodupMem l₁ hn₁ hm₁ u
  have hi₁ : k₁.1 < l₁.length := by rw [length_eq_card_of_nodup_mem hn₁ hm₁]; exact k₁.2
  have hi₂ : k₁.1 < l₂.length := by rw [length_eq_card_of_nodup_mem hn₂ hm₂, ← hcard]; exact k₁.2
  have hu_get : l₁[k₁.1]'hi₁ = u := (equivOfNodupMem l₁ hn₁ hm₁).symm_apply_apply u
  have hget : l₂[k₁.1]'hi₂ = e u := by
    have hm : (l₁.map e)[k₁.1]? = l₂[k₁.1]? := by rw [hmap]
    rw [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      hu_get] at hm; exact (Option.some.inj hm).symm
  let j : Fin (Fintype.card V₂) := ⟨k₁.1, by rw [← hcard]; exact k₁.2⟩
  have heq : (equivOfNodupMem l₂ hn₂ hm₂).symm j = e u := hget
  exact congrArg Fin.val ((equivOfNodupMem l₂ hn₂ hm₂).apply_symm_apply j ▸
    congrArg (equivOfNodupMem l₂ hn₂ hm₂) heq.symm)
private theorem combine_post_iff {α : Type*}
    {st_post st₀_pre cur_pre cur_post mid_pre mid_post : List α}
    (hp : st₀_pre <+: cur_pre) (hp_cm : cur_pre <+: mid_pre)
    (hiff : ∀ x, x ∈ cur_post ↔ x ∈ st_post ∨ (x ∈ cur_pre ∧ x ∉ st₀_pre))
    (hiff_m : ∀ x, x ∈ mid_post ↔ x ∈ cur_post ∨ (x ∈ mid_pre ∧ x ∉ cur_pre)) (x : α) :
    x ∈ mid_post ↔ x ∈ st_post ∨ (x ∈ mid_pre ∧ x ∉ st₀_pre) := by
  rw [hiff_m x, hiff x]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (hx_st | ⟨hx_cur, hx₀⟩) | ⟨hx_mid, hx_not_cur⟩
    · exact Or.inl hx_st
    · exact Or.inr ⟨hp_cm.subset hx_cur, hx₀⟩
    · exact Or.inr ⟨hx_mid, fun hx₀ ↦ hx_not_cur (hp.subset hx₀)⟩
  · rcases h with hx_st | ⟨hx_mid, hx_not₀⟩
    · exact Or.inl (Or.inl hx_st)
    · by_cases hx_cur : x ∈ cur_pre
      · exact Or.inl (Or.inr ⟨hx_cur, hx_not₀⟩)
      · exact Or.inr ⟨hx_mid, hx_cur⟩

namespace RelaxedTree
variable {k : ℕ} {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]
private abbrev Edge (R : RelaxedTree k V) : Type _ := Σ u : V, Fin (R.children u).length
private def edgeTarget (R : RelaxedTree k V) (e : Edge R) : V := (R.children e.1)[e.2.1]
private structure DFSState (R : RelaxedTree k V) where
  pre : List V
  post : List V
  edges : List (Edge R)
private noncomputable def stepSlot (R : RelaxedTree k V) (u : V)
    (rec : ∀ y, y ∈ R.children u → DFSState R → DFSState R)
    (cur : DFSState R) (i : Fin (R.children u).length) : DFSState R :=
  @dite _ ((R.children u)[i.1] ∈ cur.pre) (Classical.propDecidable _) (fun _ ↦ cur)
    (fun _ ↦ rec (R.children u)[i.1] (List.getElem_mem i.2)
      ⟨cur.pre, cur.post, cur.edges ++ [⟨u, i⟩]⟩)
private noncomputable def dfsVisit (R : RelaxedTree k V) : V → DFSState R → DFSState R :=
  R.wellFounded_mem_children.fix fun u rec st ↦
    @dite _ (u ∈ st.pre) (Classical.propDecidable _) (fun _ ↦ st) fun _ ↦
      let st₁ := (List.finRange (R.children u).length).foldl (stepSlot R u rec)
        ⟨st.pre ++ [u], st.post, st.edges⟩
      ⟨st₁.pre, st₁.post ++ [u], st₁.edges⟩
private noncomputable def dfsChildren (R : RelaxedTree k V) (u : V) (st : DFSState R) :
    DFSState R :=
  (List.finRange (R.children u).length).foldl (stepSlot R u fun y _ ↦ dfsVisit R y)
    ⟨st.pre ++ [u], st.post, st.edges⟩
private theorem dfsVisit_of_mem (R : RelaxedTree k V) {u : V} {st : DFSState R}
    (hu : u ∈ st.pre) : dfsVisit R u st = st := by
  unfold dfsVisit; rw [WellFounded.fix_eq]
  exact @dite_eq_left_iff _ (u ∈ st.pre) (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd hu h
private theorem dfsVisit_of_not_mem (R : RelaxedTree k V) {u : V} {st : DFSState R}
    (hu : u ∉ st.pre) :
    dfsVisit R u st = ⟨(dfsChildren R u st).pre, (dfsChildren R u st).post ++ [u],
      (dfsChildren R u st).edges⟩ := by
  unfold dfsVisit dfsChildren; rw [WellFounded.fix_eq]
  exact @dite_eq_right_iff _ (u ∈ st.pre) (Classical.propDecidable _) _ _ |>.mpr fun h ↦ absurd h hu
private theorem stepSlot_of_mem (R : RelaxedTree k V) {u : V} {cur : DFSState R}
    {i : Fin (R.children u).length} (hw : (R.children u)[i.1] ∈ cur.pre) :
    stepSlot R u (fun y _ ↦ dfsVisit R y) cur i = cur :=
  @dite_eq_left_iff _ ((R.children u)[i.1] ∈ cur.pre) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd hw h
private theorem stepSlot_of_not_mem (R : RelaxedTree k V) {u : V} {cur : DFSState R}
    {i : Fin (R.children u).length} (hw : (R.children u)[i.1] ∉ cur.pre) :
    stepSlot R u (fun y _ ↦ dfsVisit R y) cur i =
      dfsVisit R (R.children u)[i.1] ⟨cur.pre, cur.post, cur.edges ++ [⟨u, i⟩]⟩ :=
  @dite_eq_right_iff _ ((R.children u)[i.1] ∈ cur.pre) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd h hw
private noncomputable def dfsRun (R : RelaxedTree k V) : DFSState R :=
  dfsVisit R R.source ⟨[], [], []⟩

private structure DFSDelta (R : RelaxedTree k V) (u : V) (st st' : DFSState R) : Prop where
  exists_lists :
    ∃ (dp dq : List V) (de : List (Edge R)),
      st'.pre = st.pre ++ (u :: dp) ∧ st'.post = st.post ++ (dq ++ [u]) ∧
      st'.edges = st.edges ++ de ∧ de.map (edgeTarget R) = dp ∧
      (∀ x ∈ dp, Relation.TransGen (fun a b ↦ b ∈ R.children a) u x) ∧
      (∀ e ∈ de, ∃ l₁ l₂, u :: dp = l₁ ++ edgeTarget R e :: l₂ ∧ e.1 ∈ l₁)

private theorem dfsVisit_delta (R : RelaxedTree k V) :
    ∀ (u : V) (st : DFSState R), u ∉ st.pre → DFSDelta R u st (dfsVisit R u st) := by
  intro u; refine R.wellFounded_mem_children.induction
    (C := fun u ↦ ∀ st : DFSState R, u ∉ st.pre → DFSDelta R u st (dfsVisit R u st))
    u fun u ih st hu ↦ ?_
  rw [dfsVisit_of_not_mem R hu]; unfold dfsChildren
  suffices hfold : ∀ (l : List (Fin (R.children u).length)) (cur : DFSState R) (pref : List V),
      cur.pre = st.pre ++ (u :: pref) →
      ∃ (dp dq : List V) (de : List (Edge R)),
        (l.foldl (stepSlot R u fun y _ ↦ dfsVisit R y) cur).pre = cur.pre ++ dp ∧
        (l.foldl (stepSlot R u fun y _ ↦ dfsVisit R y) cur).post = cur.post ++ dq ∧
        (l.foldl (stepSlot R u fun y _ ↦ dfsVisit R y) cur).edges = cur.edges ++ de ∧
        de.map (edgeTarget R) = dp ∧
        (∀ x ∈ dp, Relation.TransGen (fun a b ↦ b ∈ R.children a) u x) ∧
        (∀ e ∈ de, ∃ l₁ l₂, (u :: (pref ++ dp)) = l₁ ++ edgeTarget R e :: l₂ ∧ e.1 ∈ l₁) by
    obtain ⟨dp, dq, de, hpre, hpost, hedg, hmap, hdp, heo⟩ :=
      hfold (List.finRange (R.children u).length) ⟨st.pre ++ [u], st.post, st.edges⟩ [] (by simp)
    exact ⟨⟨dp, dq, de, by simpa [List.append_assoc] using hpre,
      by rw [hpost]; simp [List.append_assoc], hedg, hmap, hdp, by simpa using heo⟩⟩
  intro l; induction l with
  | nil => exact fun _ _ _ ↦ ⟨[], [], [], by simp, by simp, by simp, rfl, by simp, by simp⟩
  | cons i ls ihl =>
    intro cur pref hcur
    have hw_mem : (R.children u)[i.1] ∈ R.children u := List.getElem_mem i.2
    by_cases hw : (R.children u)[i.1] ∈ cur.pre
    · simpa [List.foldl_cons, stepSlot_of_mem R hw] using ihl cur pref hcur
    · let curE : DFSState R := ⟨cur.pre, cur.post, cur.edges ++ [⟨u, i⟩]⟩
      obtain ⟨⟨dp₁, dq₁, de₁, hpre₁, hpost₁, hedg₁, hmap₁, hdp₁, heo₁⟩⟩ :=
        ih (R.children u)[i.1] hw_mem curE hw
      let mid := dfsVisit R (R.children u)[i.1] curE
      have hmid_pre : mid.pre = st.pre ++ (u :: (pref ++ ((R.children u)[i.1] :: dp₁))) := by
        change (dfsVisit R (R.children u)[i.1] curE).pre = _
        rw [hpre₁]; simp [curE, hcur, List.append_assoc]
      obtain ⟨dp₂, dq₂, de₂, hpre₂, hpost₂, hedg₂, hmap₂, hdp₂, heo₂⟩ :=
        ihl mid (pref ++ ((R.children u)[i.1] :: dp₁)) hmid_pre
      refine ⟨((R.children u)[i.1] :: dp₁) ++ dp₂, (dq₁ ++ [(R.children u)[i.1]]) ++ dq₂,
        (⟨u, i⟩ :: de₁) ++ de₂, ?_, ?_, ?_, by simp [edgeTarget, hmap₁, hmap₂], ?_, ?_⟩
      · simp [List.foldl_cons, stepSlot_of_not_mem R hw, mid, hpre₂, hpre₁, curE, List.append_assoc]
      · simp [List.foldl_cons, stepSlot_of_not_mem R hw, mid, hpost₂, hpost₁, curE,
          List.append_assoc]
      · simp [List.foldl_cons, stepSlot_of_not_mem R hw, mid, hedg₂, hedg₁, curE, List.append_assoc]
      · intro x hx
        exact (List.mem_append.mp hx).elim
          (fun hx₁ ↦ (List.mem_cons.mp hx₁).elim (fun h ↦ h ▸ .single hw_mem)
            fun h ↦ .head hw_mem (hdp₁ x h)) (hdp₂ x)
      · intro e he
        rcases List.mem_append.mp he with he₁ | he₂
        · rcases List.mem_cons.mp he₁ with rfl | he₁'
          · exact ⟨u :: pref, dp₁ ++ dp₂, by simp [edgeTarget], by simp⟩
          · obtain ⟨l₁, l₂, hl, he_in⟩ := heo₁ e he₁'
            refine ⟨(u :: pref) ++ l₁, l₂ ++ dp₂, ?_, List.mem_append_right _ he_in⟩
            have hl' : u :: (pref ++ ((R.children u)[i.1] :: dp₁ ++ dp₂)) =
                u :: (pref ++ ((l₁ ++ edgeTarget R e :: l₂) ++ dp₂)) := by rw [hl]
            simpa [List.append_assoc] using hl'
        · simpa [List.append_assoc] using heo₂ e he₂

private structure ValidState (R : RelaxedTree k V) (st : DFSState R) : Prop where
  pre_nodup : st.pre.Nodup
  post_nodup : st.post.Nodup
  post_subset_pre : ∀ x, x ∈ st.post → x ∈ st.pre
  closed : ∀ x ∈ st.post, ∀ w ∈ R.children x, w ∈ st.pre
  post_ord : ∀ x ∈ st.post, ∀ w ∈ R.children x, ∃ l₁ l₂, st.post = l₁ ++ x :: l₂ ∧ w ∈ l₁
  interval : ∀ x y p₁ p₂, st.post = p₁ ++ y :: p₂ → x ∈ p₁ →
    ¬ Relation.TransGen (fun a b ↦ b ∈ R.children a) y x →
    ∀ q₁ q₂, st.pre = q₁ ++ y :: q₂ → x ∈ q₁ ∧ ∀ w ∈ R.children x, w ∈ q₁

private theorem validState_push_pre (R : RelaxedTree k V) {st : DFSState R} {u : V}
    (hval : ValidState R st) (hu : u ∉ st.pre) :
    ValidState R ⟨st.pre ++ [u], st.post, st.edges⟩ := by
  have hn : (st.pre ++ [u]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hval.pre_nodup, List.nodup_singleton u, fun x hx y hy hxy ↦ by
      rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hu hx⟩
  refine ⟨hn, hval.post_nodup, fun x hx ↦ List.mem_append_left _ (hval.post_subset_pre x hx),
    fun x hx w hw ↦ List.mem_append_left _ (hval.closed x hx w hw), hval.post_ord,
    fun x y p₁ p₂ hp hx hno q₁ q₂ hq ↦ ?_⟩
  obtain ⟨r₁, r₂, hr⟩ :=
    List.append_of_mem (hval.post_subset_pre y (by dsimp only at hp; rw [hp]; simp))
  have hq_eq : q₁ = r₁ :=
    append_cons_inj_left hn hq (l₂' := r₂ ++ [u]) (by simp [hr, List.append_assoc])
  subst hq_eq; exact hval.interval x y p₁ p₂ hp hx hno q₁ r₂ hr

private theorem foldl_stepSlot_valid (R : RelaxedTree k V) {u : V} {st : DFSState R}
    (hanc : ∀ a ∈ st.pre, a ∉ st.post → Relation.TransGen (fun x y ↦ y ∈ R.children x) a u)
    (ih : ∀ y ∈ R.children u, ∀ s : DFSState R, ValidState R s → y ∉ s.pre →
      (∀ a ∈ s.pre, a ∉ s.post → Relation.TransGen (fun x y ↦ y ∈ R.children x) a y) →
      ValidState R (dfsVisit R y s) ∧
        (∀ x, x ∈ (dfsVisit R y s).post ↔ x ∈ s.post ∨ (x ∈ (dfsVisit R y s).pre ∧ x ∉ s.pre)))
    (l : List (Fin (R.children u).length)) (cur : DFSState R)
    (hc : ValidState R cur) (hp : st.pre ++ [u] <+: cur.pre)
    (hiff : ∀ x, x ∈ cur.post ↔ x ∈ st.post ∨ (x ∈ cur.pre ∧ x ∉ st.pre ++ [u])) :
    let out := l.foldl (stepSlot R u fun y _ ↦ dfsVisit R y) cur
    ValidState R out ∧ cur.pre <+: out.pre ∧
      (∀ x, x ∈ out.post ↔ x ∈ st.post ∨ (x ∈ out.pre ∧ x ∉ st.pre ++ [u])) ∧
      (∀ i ∈ l, (R.children u)[i.1] ∈ out.pre) := by
  induction l generalizing cur with
  | nil => exact ⟨hc, List.prefix_refl _, hiff, fun _ h ↦ nomatch h⟩
  | cons i ls ihl =>
    by_cases hw : (R.children u)[i.1] ∈ cur.pre
    · rw [List.foldl_cons, stepSlot_of_mem R hw]
      obtain ⟨hv_out, hp_out, hiff_out, hmem_out⟩ := ihl cur hc hp hiff
      exact ⟨hv_out, hp_out, hiff_out, fun j hj ↦
        (List.mem_cons.mp hj).elim (fun h ↦ h ▸ hp_out.subset hw) (hmem_out j)⟩
    · rw [List.foldl_cons, stepSlot_of_not_mem R hw]
      let curE : DFSState R := ⟨cur.pre, cur.post, cur.edges ++ [⟨u, i⟩]⟩
      have hcE : ValidState R curE :=
        ⟨hc.pre_nodup, hc.post_nodup, hc.post_subset_pre, hc.closed, hc.post_ord, hc.interval⟩
      have hanc_w : ∀ a ∈ curE.pre, a ∉ curE.post →
          Relation.TransGen (fun x y ↦ y ∈ R.children x) a (R.children u)[i.1] := by
        intro a ha_pre ha_post
        by_cases ha₀ : a ∈ st.pre ++ [u]
        · rcases List.mem_append.mp ha₀ with ha_st | ha_u
          · exact (hanc a ha_st fun hs ↦ ha_post ((hiff a).mpr (Or.inl hs))).tail
              (List.getElem_mem i.2)
          · rcases List.mem_singleton.mp ha_u with rfl; exact .single (List.getElem_mem i.2)
        · exact False.elim (ha_post ((hiff a).mpr (Or.inr ⟨ha_pre, ha₀⟩)))
      obtain ⟨hv_mid, hiff_mid⟩ := ih (R.children u)[i.1] (List.getElem_mem i.2) curE hcE hw hanc_w
      obtain ⟨⟨dp₁, _, _, hpre₁, _, _, _, _, _⟩⟩ := dfsVisit_delta R (R.children u)[i.1] curE hw
      let mid := dfsVisit R (R.children u)[i.1] curE
      have hp_cm : cur.pre <+: mid.pre := ⟨(R.children u)[i.1] :: dp₁, hpre₁.symm⟩
      obtain ⟨hv_out, hp_mo, hiff_out, hmem_out⟩ :=
        ihl mid hv_mid (hp.trans hp_cm) (combine_post_iff hp hp_cm hiff hiff_mid)
      refine ⟨hv_out, hp_cm.trans hp_mo, hiff_out, fun j hj ↦ ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hp_mo.subset (by
          rw [show mid.pre = cur.pre ++ ((R.children u)[j.1] :: dp₁) from hpre₁]; simp)
      · exact hmem_out j hj'

private theorem dfsVisit_valid (R : RelaxedTree k V) :
    ∀ (u : V) (st : DFSState R), ValidState R st → u ∉ st.pre →
      (∀ a ∈ st.pre, a ∉ st.post → Relation.TransGen (fun x y ↦ y ∈ R.children x) a u) →
      ValidState R (dfsVisit R u st) ∧
        (∀ x, x ∈ (dfsVisit R u st).post ↔
          x ∈ st.post ∨ (x ∈ (dfsVisit R u st).pre ∧ x ∉ st.pre)) := by
  intro u; refine R.wellFounded_mem_children.induction
    (C := fun u ↦ ∀ st : DFSState R, ValidState R st → u ∉ st.pre →
      (∀ a ∈ st.pre, a ∉ st.post → Relation.TransGen (fun x y ↦ y ∈ R.children x) a u) →
      ValidState R (dfsVisit R u st) ∧
        (∀ x, x ∈ (dfsVisit R u st).post ↔
          x ∈ st.post ∨ (x ∈ (dfsVisit R u st).pre ∧ x ∉ st.pre)))
    u fun u ih st hval hu hanc ↦ ?_
  obtain ⟨⟨dp_u, _, _, hpre_u, _, _, _, hdp_u, _⟩⟩ := dfsVisit_delta R u st hu
  rw [dfsVisit_of_not_mem R hu] at hpre_u ⊢
  obtain ⟨hv₁, hp₁, hiff₁, hall₁⟩ :=
    foldl_stepSlot_valid R hanc ih (List.finRange (R.children u).length)
      ⟨st.pre ++ [u], st.post, st.edges⟩ (validState_push_pre R hval hu) (List.prefix_refl _)
      fun x ↦ ⟨fun hx ↦ Or.inl hx, fun h ↦ h.elim id fun ⟨hx, hx'⟩ ↦ False.elim (hx' hx)⟩
  set st₁ := dfsChildren R u st
  change st₁.pre = st.pre ++ (u :: dp_u) at hpre_u; change ValidState R st₁ at hv₁
  change st.pre ++ [u] <+: st₁.pre at hp₁
  change ∀ x, x ∈ st₁.post ↔ x ∈ st.post ∨ (x ∈ st₁.pre ∧ x ∉ st.pre ++ [u]) at hiff₁
  have hu_in₁ : u ∈ st₁.pre := hp₁.subset (by simp)
  have hu_not_post₁ : u ∉ st₁.post := fun hm ↦
    ((hiff₁ u).mp hm).elim (fun hs ↦ hu (hval.post_subset_pre u hs)) fun ⟨_, hn₀⟩ ↦ hn₀ (by simp)
  have hch_pre₁ : ∀ w ∈ R.children u, w ∈ st₁.pre := fun w hw ↦ by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
    exact hall₁ ⟨idx, hidx⟩ (List.mem_finRange _)
  have hch_post₁ : ∀ w ∈ R.children u, w ∈ st₁.post := fun w hw ↦ by
    by_cases hw₀ : w ∈ st.pre ++ [u]
    · rcases List.mem_append.mp hw₀ with hw_st | hw_u
      · by_cases hw_sp : w ∈ st.post
        · exact (hiff₁ w).mpr (Or.inl hw_sp)
        · exact False.elim (R.not_transGen_mem_children w ((hanc w hw_st hw_sp).tail hw))
      · rw [List.mem_singleton] at hw_u; subst hw_u; exact False.elim (R.self_not_mem_children w hw)
    · exact (hiff₁ w).mpr (Or.inr ⟨hch_pre₁ w hw, hw₀⟩)
  have hpost_nodup : (st₁.post ++ [u]).Nodup := by
    rw [List.nodup_append]; exact ⟨hv₁.post_nodup, List.nodup_singleton u, fun x hx y hy hxy ↦ by
      rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hu_not_post₁ hx⟩
  refine ⟨⟨hv₁.pre_nodup, hpost_nodup, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx ↦ (List.mem_append.mp hx).elim (hv₁.post_subset_pre x) fun hxu ↦
      List.mem_singleton.mp hxu ▸ hu_in₁
  · exact fun x hx w hw ↦ (List.mem_append.mp hx).elim (fun hx₁ ↦ hv₁.closed x hx₁ w hw) fun hxu ↦
      List.mem_singleton.mp hxu ▸ hch_pre₁ w (List.mem_singleton.mp hxu ▸ hw)
  · intro x hx w hw; rcases List.mem_append.mp hx with hx₁ | hxu
    · obtain ⟨l₁, l₂, hsplit, hwl₁⟩ := hv₁.post_ord x hx₁ w hw
      exact ⟨l₁, l₂ ++ [u], by rw [hsplit]; simp [List.append_assoc], hwl₁⟩
    · rcases List.mem_singleton.mp hxu with rfl; exact ⟨st₁.post, [], rfl, hch_post₁ w hw⟩
  · intro x y p₁ p₂ hp hxp₁ hno q₁ q₂ hq; dsimp only at hp hq
    by_cases hyu : y = u
    · subst hyu
      have hp_eq : p₁ = st₁.post := append_cons_inj_left hpost_nodup hp (l₂' := []) (by simp)
      have hq_eq : q₁ = st.pre := append_cons_inj_left hv₁.pre_nodup hq hpre_u
      subst hp_eq hq_eq
      have hx_st_post : x ∈ st.post := by
        rcases (hiff₁ x).mp hxp₁ with hxs | ⟨hx_pre₁, hx_not₀⟩
        · exact hxs
        · rw [hpre_u] at hx_pre₁; rcases List.mem_append.mp hx_pre₁ with hx_st | hx_ud
          · exact False.elim (hx_not₀ (List.mem_append_left _ hx_st))
          · exact (List.mem_cons.mp hx_ud).elim (fun h ↦ False.elim (hu_not_post₁ (h ▸ hxp₁)))
              fun h ↦ False.elim (hno (hdp_u x h))
      exact ⟨hval.post_subset_pre x hx_st_post, hval.closed x hx_st_post⟩
    · have hy₁ : y ∈ st₁.post :=
        (List.mem_append.mp (by rw [hp]; simp : y ∈ st₁.post ++ [u])).resolve_right
          fun h ↦ hyu (List.mem_singleton.mp h)
      obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hy₁
      have hp_eq : p₁ = r₁ :=
        append_cons_inj_left hpost_nodup hp (l₂' := r₂ ++ [u]) (by simp [hr, List.append_assoc])
      subst hp_eq; exact hv₁.interval x y p₁ r₂ hr hxp₁ hno q₁ q₂ hq
  · intro x; change x ∈ st₁.post ++ [u] ↔ x ∈ st.post ∨ x ∈ st₁.pre ∧ x ∉ st.pre
    rw [List.mem_append, List.mem_singleton, hiff₁ x]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with (hx_st | ⟨hx_pre₁, hx_not₀⟩) | rfl
      · exact Or.inl hx_st
      · exact Or.inr ⟨hx_pre₁, fun hx_st ↦ hx_not₀ (List.mem_append_left _ hx_st)⟩
      · exact Or.inr ⟨hu_in₁, hu⟩
    · rcases h with hx_st | ⟨hx_pre₁, hx_not_st⟩
      · exact Or.inl (Or.inl hx_st)
      · by_cases hxu : x = u
        · exact Or.inr hxu
        · exact Or.inl (Or.inr ⟨hx_pre₁, fun hx₀ ↦ (List.mem_append.mp hx₀).elim hx_not_st
            fun hx_u ↦ hxu (List.mem_singleton.mp hx_u)⟩)
private theorem dfsRun_valid (R : RelaxedTree k V) :
    ValidState R (dfsRun R) ∧ ∀ x : V, x ∈ (dfsRun R).post ↔ x ∈ (dfsRun R).pre := by
  have hinit : ValidState R ⟨[], [], []⟩ :=
    { pre_nodup := List.nodup_nil
      post_nodup := List.nodup_nil
      post_subset_pre := fun _ h ↦ nomatch h
      closed := fun _ h ↦ nomatch h
      post_ord := fun _ h ↦ nomatch h
      interval := fun _ _ p₁ _ hp ↦ by dsimp only at hp; cases p₁ <;> cases hp }
  obtain ⟨hv, hiff⟩ := dfsVisit_valid R R.source ⟨[], [], []⟩ hinit (by simp) (fun _ h ↦ nomatch h)
  exact ⟨hv, fun x ↦ by unfold dfsRun; simpa using hiff x⟩

/-- Deterministic left-to-right DFS `(pre, post)` state transition from vertex `u`. -/
noncomputable def dfsPrePost (R : RelaxedTree k V) (u : V) (st : List V × List V) :
    List V × List V :=
  ((dfsVisit R u ⟨st.1, st.2, []⟩).pre, (dfsVisit R u ⟨st.1, st.2, []⟩).post)
/-- Visiting an already-discovered vertex `u ∈ st.1` leaves `(pre, post)` unchanged. -/
theorem dfsPrePost_of_mem (R : RelaxedTree k V) {u : V} {st : List V × List V} (hu : u ∈ st.1) :
    R.dfsPrePost u st = st := by unfold dfsPrePost; rw [dfsVisit_of_mem R hu]
private theorem dfsVisit_eq_dfsPrePost (R : RelaxedTree k V) :
    ∀ (u : V) (pre post : List V) (ed : List (Edge R)),
      ((dfsVisit R u ⟨pre, post, ed⟩).pre, (dfsVisit R u ⟨pre, post, ed⟩).post) =
        R.dfsPrePost u (pre, post) ∧
      (u ∉ pre → R.dfsPrePost u (pre, post) =
        let st₁ := (R.children u).foldl (fun cur w ↦ R.dfsPrePost w cur) (pre ++ [u], post)
        (st₁.1, st₁.2 ++ [u])) := by
  intro u; refine R.wellFounded_mem_children.induction
    (C := fun u ↦ ∀ (pre post : List V) (ed : List (Edge R)),
      ((dfsVisit R u ⟨pre, post, ed⟩).pre, (dfsVisit R u ⟨pre, post, ed⟩).post) =
        R.dfsPrePost u (pre, post) ∧
      (u ∉ pre → R.dfsPrePost u (pre, post) =
        let st₁ := (R.children u).foldl (fun cur w ↦ R.dfsPrePost w cur) (pre ++ [u], post)
        (st₁.1, st₁.2 ++ [u]))) u fun u ih pre post ed ↦ ?_
  by_cases hu : u ∈ pre
  · exact ⟨by unfold dfsPrePost; rw [dfsVisit_of_mem (st := ⟨pre, post, ed⟩) R hu,
        dfsVisit_of_mem (st := ⟨pre, post, []⟩) R hu], fun h ↦ absurd hu h⟩
  · suffices hf : ∀ (l : List (Fin (R.children u).length)) (p q : List V) (e : List (Edge R)),
        ((l.foldl (stepSlot R u fun y _ ↦ dfsVisit R y) ⟨p, q, e⟩).pre,
         (l.foldl (stepSlot R u fun y _ ↦ dfsVisit R y) ⟨p, q, e⟩).post) =
          (l.map fun i ↦ (R.children u)[i.1]).foldl (fun cur w ↦ R.dfsPrePost w cur) (p, q) by
      have hmap : (List.finRange (R.children u).length).map (fun i ↦ (R.children u)[i.1]) =
          R.children u := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have h1 := hf (List.finRange (R.children u).length) (pre ++ [u]) post ed
      have h2 := hf (List.finRange (R.children u).length) (pre ++ [u]) post []
      rw [hmap] at h1 h2
      have hv1 := dfsVisit_of_not_mem (st := ⟨pre, post, ed⟩) R hu
      have hv2 := dfsVisit_of_not_mem (st := ⟨pre, post, []⟩) R hu
      have h1f := congrArg Prod.fst h1; have h1s := congrArg Prod.snd h1
      have h2f := congrArg Prod.fst h2; have h2s := congrArg Prod.snd h2
      dsimp only at h1f h1s h2f h2s
      refine ⟨?_, fun _ ↦ ?_⟩
      · unfold dfsPrePost; rw [hv1, hv2]; unfold dfsChildren; dsimp only
        rw [h1f, h2f, h1s, h2s]
      · conv_lhs => unfold dfsPrePost; rw [hv2]; unfold dfsChildren
        dsimp only; rw [h2f, h2s]
    intro l; induction l with
    | nil => intros; rfl
    | cons i ls ihl =>
      intro p q e; by_cases hw : (R.children u)[i.1] ∈ p
      · rw [List.foldl_cons, stepSlot_of_mem (cur := ⟨p, q, e⟩) R hw, List.map_cons,
          List.foldl_cons, R.dfsPrePost_of_mem (st := (p, q)) hw]
        exact ihl p q e
      · rw [List.foldl_cons, stepSlot_of_not_mem (cur := ⟨p, q, e⟩) R hw, List.map_cons,
          List.foldl_cons]
        let nxt := dfsVisit R (R.children u)[i.1] ⟨p, q, e ++ [⟨u, i⟩]⟩
        have hm : (nxt.pre, nxt.post) = R.dfsPrePost (R.children u)[i.1] (p, q) :=
          (ih (R.children u)[i.1] (List.getElem_mem i.2) p q (e ++ [⟨u, i⟩])).1
        have hstep := ihl nxt.pre nxt.post nxt.edges
        simpa [nxt, hm] using hstep
/-- Visiting an undiscovered vertex `u ∉ st.1` pushes `u` to `pre`, folds `dfsPrePost` left-to-right
across `R.children u`, and appends `u` to `post`. -/
theorem dfsPrePost_of_not_mem (R : RelaxedTree k V) {u : V} {st : List V × List V}
    (hu : u ∉ st.1) : R.dfsPrePost u st =
      let st₁ := (R.children u).foldl (fun cur w ↦ R.dfsPrePost w cur) (st.1 ++ [u], st.2)
      (st₁.1, st₁.2 ++ [u]) := (dfsVisit_eq_dfsPrePost R u st.1 st.2 []).2 hu
/-- List of vertices of `R` in deterministic left-to-right DFS discovery order from `R.source`. -/
noncomputable def discoverList (R : RelaxedTree k V) : List V := (dfsRun R).pre
/-- List of vertices of `R` in deterministic left-to-right DFS postorder from `R.source`. -/
noncomputable def postorderList (R : RelaxedTree k V) : List V := (dfsRun R).post
/-- `R.discoverList` equals the first projection of `R.dfsPrePost R.source ([], [])`. -/
theorem discoverList_eq_dfsPrePost (R : RelaxedTree k V) :
    R.discoverList = (R.dfsPrePost R.source ([], [])).1 := by unfold discoverList dfsPrePost; rfl
/-- `R.postorderList` equals the second projection of `R.dfsPrePost R.source ([], [])`. -/
theorem postorderList_eq_dfsPrePost (R : RelaxedTree k V) :
    R.postorderList = (R.dfsPrePost R.source ([], [])).2 := by unfold postorderList dfsPrePost; rfl
/-- `R.discoverList` contains no duplicate vertices. -/
theorem nodup_discoverList (R : RelaxedTree k V) : R.discoverList.Nodup :=
  (dfsRun_valid R).1.pre_nodup
/-- `R.postorderList` contains no duplicate vertices. -/
theorem nodup_postorderList (R : RelaxedTree k V) : R.postorderList.Nodup :=
  (dfsRun_valid R).1.post_nodup
/-- Every vertex of `R` appears in `R.discoverList`. -/
@[simp] theorem mem_discoverList (R : RelaxedTree k V) (v : V) : v ∈ R.discoverList := by
  obtain ⟨hval, hiff⟩ := dfsRun_valid R
  obtain ⟨⟨dp, _, _, hpre, _, _, _, _, _⟩⟩ := dfsVisit_delta R R.source ⟨[], [], []⟩ (by simp)
  have hsrc : R.source ∈ R.discoverList := by unfold discoverList dfsRun; simp [hpre]
  have hreach := R.reachable_from_source v
  induction hreach with
  | refl => exact hsrc
  | @tail a b _ hab ih => exact hval.closed a ((hiff a).mpr ih) b hab
/-- Every vertex of `R` appears in `R.postorderList`. -/
@[simp] theorem mem_postorderList (R : RelaxedTree k V) (v : V) : v ∈ R.postorderList :=
  ((dfsRun_valid R).2 v).mpr (R.mem_discoverList v)
@[simp, grind =] theorem length_discoverList (R : RelaxedTree k V) :
    R.discoverList.length = Fintype.card V :=
  length_eq_card_of_nodup_mem R.nodup_discoverList R.mem_discoverList
@[simp, grind =] theorem length_postorderList (R : RelaxedTree k V) :
    R.postorderList.length = Fintype.card V :=
  length_eq_card_of_nodup_mem R.nodup_postorderList R.mem_postorderList
/-- Deterministic left-to-right DFS discovery order bijection `V ≃ Fin (Fintype.card V)`. -/
noncomputable def discoverOrder (R : RelaxedTree k V) : V ≃ Fin (Fintype.card V) :=
  equivOfNodupMem R.discoverList R.nodup_discoverList R.mem_discoverList
@[simp, grind =] theorem discoverOrder_symm_apply (R : RelaxedTree k V)
    (i : Fin (Fintype.card V)) :
    R.discoverOrder.symm i = R.discoverList[i.1]'(by rw [R.length_discoverList]; exact i.2) := by
  unfold discoverOrder; rfl
/-- Deterministic left-to-right DFS postorder bijection `V ≃ Fin (Fintype.card V)`. -/
noncomputable def postorder (R : RelaxedTree k V) : V ≃ Fin (Fintype.card V) :=
  equivOfNodupMem R.postorderList R.nodup_postorderList R.mem_postorderList
@[simp, grind =] theorem postorder_symm_apply (R : RelaxedTree k V) (i : Fin (Fintype.card V)) :
    R.postorder.symm i = R.postorderList[i.1]'(by rw [R.length_postorderList]; exact i.2) := by
  unfold postorder; rfl
/-- `R.source` is the first vertex (`0`) discovered by DFS. -/
@[simp, grind =] theorem discoverOrder_source (R : RelaxedTree k V) :
    R.discoverOrder R.source = ⟨0, R.card_pos⟩ := by
  apply R.discoverOrder.symm.injective
  obtain ⟨⟨dp, _, _, hpre, _, _, _, _, _⟩⟩ := dfsVisit_delta R R.source ⟨[], [], []⟩ (by simp)
  have hpre' : R.discoverList = R.source :: dp := by unfold discoverList dfsRun; simpa using hpre
  simp [hpre']
/-- `R.source` is the last vertex (`Fintype.card V - 1`) finished in DFS postorder. -/
@[simp, grind =] theorem postorder_source (R : RelaxedTree k V) :
    R.postorder R.source = ⟨Fintype.card V - 1, Nat.sub_lt R.card_pos Nat.one_pos⟩ := by
  apply R.postorder.symm.injective
  obtain ⟨⟨_, dq, _, _, hpost, _, _, _, _⟩⟩ := dfsVisit_delta R R.source ⟨[], [], []⟩ (by simp)
  have hpost' : R.postorderList = dq ++ [R.source] := by
    unfold postorderList dfsRun; simpa using hpost
  have hlen : dq.length = Fintype.card V - 1 := by
    have hl := R.length_postorderList
    rw [hpost', List.length_append, List.length_singleton] at hl; omega
  rw [R.postorder.symm_apply_apply, R.postorder_symm_apply]; simp [hpost', ← hlen]
/-- Every child `w ∈ R.children u` strictly precedes `u` in DFS postorder. -/
theorem postorder_lt_of_mem_children (R : RelaxedTree k V) {u w : V} (hw : w ∈ R.children u) :
    R.postorder w < R.postorder u := by
  obtain ⟨l₁, l₂, hsplit, hwl₁⟩ := (dfsRun_valid R).1.post_ord u (R.mem_postorderList u) w hw
  unfold postorder
  exact equivOfNodupMem_lt_of_split R.nodup_postorderList R.mem_postorderList hsplit hwl₁
/-- Every vertex reachable by a non-empty directed path strictly precedes its start in postorder. -/
theorem postorder_lt_of_transGen (R : RelaxedTree k V) {u w : V}
    (h : Relation.TransGen (fun a b ↦ b ∈ R.children a) u w) :
    R.postorder w < R.postorder u := by
  induction h with
  | single hw => exact R.postorder_lt_of_mem_children hw
  | tail _ hbc ih => exact lt_trans (R.postorder_lt_of_mem_children hbc) ih
/-- `R.sink` is the first vertex (`0`) finished in DFS postorder. -/
@[simp, grind =] theorem postorder_sink (R : RelaxedTree k V) :
    R.postorder R.sink = ⟨0, R.card_pos⟩ := by
  let x := R.postorder.symm ⟨0, R.card_pos⟩
  have hx0 : (R.postorder x).1 = 0 := by simp only [x, Equiv.apply_symm_apply]
  have hx_sink : x = R.sink := by
    rw [R.eq_sink_iff, List.eq_nil_iff_forall_not_mem]; intro w hw
    have hlt := R.postorder_lt_of_mem_children hw
    rw [Fin.lt_def, hx0] at hlt; exact Nat.not_lt_zero _ hlt
  rw [← hx_sink]; exact R.postorder.apply_symm_apply ⟨0, R.card_pos⟩

/-- Outgoing slot `i` of `u` is an *internal edge* (DFS spine edge) if it first discovers
`(R.children u)[i.1]` during left-to-right DFS from `R.source`. -/
def IsInternalEdge (R : RelaxedTree k V) (u : V) (i : Fin (R.children u).length) : Prop :=
  (⟨u, i⟩ : Edge R) ∈ (dfsRun R).edges
/-- Decidability instance on internal spine edges. -/
noncomputable instance instDecidableIsInternalEdge (R : RelaxedTree k V) (u : V)
    (i : Fin (R.children u).length) : Decidable (R.IsInternalEdge u i) :=
  Classical.propDecidable _
/-- Outgoing slot `i` of `u` is a *pointer* (external edge) if it is not an internal spine edge. -/
@[expose] def IsPointer (R : RelaxedTree k V) (u : V) (i : Fin (R.children u).length) : Prop :=
  ¬ R.IsInternalEdge u i
/-- Definitional unfolding of `RelaxedTree.IsPointer`. -/
theorem isPointer_def (R : RelaxedTree k V) (u : V) (i : Fin (R.children u).length) :
    R.IsPointer u i = ¬ R.IsInternalEdge u i := rfl
@[simp, grind =] theorem isPointer_iff (R : RelaxedTree k V) {u : V}
    {i : Fin (R.children u).length} : R.IsPointer u i ↔ ¬ R.IsInternalEdge u i := Iff.rfl
/-- Decidability instance on pointer edges. -/
noncomputable instance instDecidableIsPointer (R : RelaxedTree k V) (u : V)
    (i : Fin (R.children u).length) : Decidable (R.IsPointer u i) := Classical.propDecidable _
/-- A vertex `u` of `R` is an *internal node* if `u ≠ R.sink`. -/
@[expose] def IsInternalNode (R : RelaxedTree k V) (u : V) : Prop := u ≠ R.sink
/-- Definitional unfolding of `RelaxedTree.IsInternalNode`. -/
theorem isInternalNode_def (R : RelaxedTree k V) (u : V) : R.IsInternalNode u = (u ≠ R.sink) := rfl
@[simp, grind =] theorem isInternalNode_iff (R : RelaxedTree k V) {u : V} :
    R.IsInternalNode u ↔ u ≠ R.sink := Iff.rfl
/-- A vertex `u` of `R` is a *cherry* if it is an internal node whose outgoing edges are all
pointers. -/
@[expose] def IsCherry (R : RelaxedTree k V) (u : V) : Prop :=
  u ≠ R.sink ∧ ∀ i : Fin (R.children u).length, R.IsPointer u i
/-- Definitional unfolding of `RelaxedTree.IsCherry`. -/
theorem isCherry_def (R : RelaxedTree k V) (u : V) :
    R.IsCherry u = (u ≠ R.sink ∧ ∀ i : Fin (R.children u).length, R.IsPointer u i) := rfl
@[simp, grind =] theorem isCherry_iff (R : RelaxedTree k V) {u : V} :
    R.IsCherry u ↔ u ≠ R.sink ∧ ∀ i : Fin (R.children u).length, R.IsPointer u i := Iff.rfl

private theorem dfsRun_edges_spec (R : RelaxedTree k V) :
    R.discoverList = R.source :: (dfsRun R).edges.map (edgeTarget R) ∧
      ((dfsRun R).edges.map (edgeTarget R)).Nodup ∧
      ∀ e ∈ (dfsRun R).edges, ∃ l₁ l₂,
        R.discoverList = l₁ ++ edgeTarget R e :: l₂ ∧ e.1 ∈ l₁ := by
  obtain ⟨⟨dp, _, de, hpre, _, hedg, hmap, _, heo⟩⟩ :=
    dfsVisit_delta R R.source ⟨[], [], []⟩ (by simp)
  have hpre' : R.discoverList = R.source :: dp := by unfold discoverList dfsRun; simpa using hpre
  have hedg' : (dfsRun R).edges = de := by unfold dfsRun; simpa using hedg
  rw [hedg', hmap]
  have hn := R.nodup_discoverList; rw [hpre', List.nodup_cons] at hn
  exact ⟨hpre', hn.2, fun e he ↦ let ⟨l₁, l₂, hl, he₁⟩ := heo e he; ⟨l₁, l₂, hpre'.trans hl, he₁⟩⟩

/-- Every internal spine edge strictly increases `R.discoverOrder`. -/
theorem discoverOrder_lt_of_isInternalEdge (R : RelaxedTree k V) {u : V}
    {i : Fin (R.children u).length} (h : R.IsInternalEdge u i) :
    R.discoverOrder u < R.discoverOrder (R.children u)[i.1] := by
  obtain ⟨_, _, heo⟩ := dfsRun_edges_spec R; obtain ⟨l₁, l₂, hsplit, hul₁⟩ := heo ⟨u, i⟩ h
  unfold discoverOrder
  exact equivOfNodupMem_lt_of_split R.nodup_discoverList R.mem_discoverList hsplit hul₁
/-- No outgoing edge targets `R.source`. -/
theorem getElem_children_ne_source (R : RelaxedTree k V) (u : V)
    (i : Fin (R.children u).length) : (R.children u)[i.1] ≠ R.source :=
  fun hs ↦ R.source_not_mem_children u (hs ▸ List.getElem_mem i.2)
/-- **Spine parent uniqueness**: every vertex `w ≠ R.source` has a unique incoming internal edge. -/
theorem existsUnique_isInternalEdge_of_ne_source (R : RelaxedTree k V) {w : V} (hw : w ≠ R.source) :
    ∃! e : Σ u : V, Fin (R.children u).length,
      R.IsInternalEdge e.1 e.2 ∧ (R.children e.1)[e.2.1] = w := by
  obtain ⟨hpre, hnodup_map, _⟩ := dfsRun_edges_spec R
  have hw_mem : w ∈ (dfsRun R).edges.map (edgeTarget R) := by
    have hm := R.mem_discoverList w; rw [hpre, List.mem_cons] at hm; exact hm.resolve_left hw
  obtain ⟨e, he_mem, he_tgt⟩ := List.mem_map.mp hw_mem
  refine ⟨e, ⟨he_mem, he_tgt⟩, fun e' ⟨he'_mem, he'_tgt⟩ ↦ ?_⟩
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnodup_map)).mp hnodup_map
    e' he'_mem e he_mem (he'_tgt.trans he_tgt.symm)
/-- **Spanning arborescence property of the spine**: every vertex `v : V` is reachable from
`R.source` using only internal (spine) edges. -/
theorem spineReachable (R : RelaxedTree k V) (v : V) :
    Relation.ReflTransGen (fun a b ↦ ∃ i : Fin (R.children a).length,
      R.IsInternalEdge a i ∧ (R.children a)[i.1] = b) R.source v := by
  refine (InvImage.wf R.discoverOrder wellFounded_lt).induction
    (C := fun x ↦ Relation.ReflTransGen (fun a b ↦ ∃ i : Fin (R.children a).length,
      R.IsInternalEdge a i ∧ (R.children a)[i.1] = b) R.source x) v fun x ih ↦ ?_
  by_cases hx : x = R.source
  · exact hx ▸ Relation.ReflTransGen.refl
  · obtain ⟨⟨u, i⟩, ⟨hei, het⟩, _⟩ := R.existsUnique_isInternalEdge_of_ne_source hx
    exact (ih u (het ▸ R.discoverOrder_lt_of_isInternalEdge hei)).tail ⟨i, hei, het⟩
/-- The spine of `R` has exactly `Fintype.card V - 1` internal edges. -/
theorem card_isInternalEdge (R : RelaxedTree k V) :
    Fintype.card { e : Σ u : V, Fin (R.children u).length // R.IsInternalEdge e.1 e.2 } =
      Fintype.card V - 1 := by
  classical
  let parent (w : { v : V // v ≠ R.source }) := R.existsUnique_isInternalEdge_of_ne_source w.2
  let heq : { e : Σ u : V, Fin (R.children u).length // R.IsInternalEdge e.1 e.2 } ≃
      { v : V // v ≠ R.source } :=
    { toFun := fun ⟨⟨u, i⟩, _⟩ ↦ ⟨(R.children u)[i.1], R.getElem_children_ne_source u i⟩
      invFun := fun w ↦ ⟨Classical.choose (parent w).exists,
        (Classical.choose_spec (parent w).exists).1⟩
      left_inv := fun ⟨⟨u, i⟩, he⟩ ↦ Subtype.ext <|
        (parent ⟨(R.children u)[i.1], R.getElem_children_ne_source u i⟩).unique
          (Classical.choose_spec (parent _).exists) ⟨he, rfl⟩
      right_inv := fun w ↦ Subtype.ext (Classical.choose_spec (parent w).exists).2 }
  have hc1 : Fintype.card { v : V // v = R.source } = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨R.source, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl (fun v : V ↦ v = R.source), hc1]
/-- `R` has exactly `(k - 1) * (Fintype.card V - 1)` pointers (external edges). -/
theorem card_isPointer (R : RelaxedTree k V) :
    Fintype.card { e : Σ u : V, Fin (R.children u).length // R.IsPointer e.1 e.2 } =
      (k - 1) * (Fintype.card V - 1) := by
  have htot : Fintype.card (Σ u : V, Fin (R.children u).length) = k * (Fintype.card V - 1) := by
    classical
    rw [Fintype.card_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ R.sink)]
    have h0 : Fintype.card (Fin (R.children R.sink).length) = 0 := by simp
    rw [h0, zero_add]
    have hsum : ∑ u ∈ Finset.univ.erase R.sink, Fintype.card (Fin (R.children u).length) =
        ∑ _u ∈ Finset.univ.erase R.sink, k := Finset.sum_congr rfl fun u hu ↦ by
      rw [Fintype.card_fin, R.length_children_of_ne_sink u (Finset.ne_of_mem_erase hu)]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ R.sink),
      Finset.card_univ, Nat.nsmul_eq_mul, mul_comm]
  have hcongr : Fintype.card { e : Σ u : V, Fin (R.children u).length // R.IsPointer e.1 e.2 } =
      Fintype.card { e : Σ u : V, Fin (R.children u).length // ¬ R.IsInternalEdge e.1 e.2 } :=
    Fintype.card_congr (Equiv.refl _)
  rw [hcongr, Fintype.card_subtype_compl (fun e : Σ u : V, Fin (R.children u).length ↦
    R.IsInternalEdge e.1 e.2), htot, R.card_isInternalEdge, Nat.sub_one_mul]
/-- **DFS Ancestor / Interval Property**: if `(R.postorder u).1 < (R.postorder v).1` and there is
no non-empty directed path from `v` to `u`, then `(R.discoverOrder u).1 < (R.discoverOrder v).1`
and every child `w ∈ R.children u` satisfies `(R.discoverOrder w).1 < (R.discoverOrder v).1`. -/
theorem discoverOrder_lt_of_postorder_lt_of_not_transGen (R : RelaxedTree k V) {u v : V}
    (hpost_lt : (R.postorder u).1 < (R.postorder v).1)
    (hno_path : ¬ Relation.TransGen (fun a b ↦ b ∈ R.children a) v u) :
    (R.discoverOrder u).1 < (R.discoverOrder v).1 ∧
      ∀ w ∈ R.children u, (R.discoverOrder w).1 < (R.discoverOrder v).1 := by
  obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem (R.mem_postorderList v)
  obtain ⟨q₁, q₂, hq⟩ := List.append_of_mem (R.mem_discoverList v)
  have hu_p₁ := mem_left_of_equivOfNodupMem_lt R.nodup_postorderList R.mem_postorderList hp hpost_lt
  obtain ⟨hu_q₁, hch_q₁⟩ := (dfsRun_valid R).1.interval u v p₁ p₂ hp hu_p₁ hno_path q₁ q₂ hq
  unfold discoverOrder
  exact ⟨equivOfNodupMem_lt_of_split R.nodup_discoverList R.mem_discoverList hq hu_q₁,
    fun w hw ↦ equivOfNodupMem_lt_of_split R.nodup_discoverList R.mem_discoverList hq (hch_q₁ w hw)⟩

private theorem dfsVisit_pre_post_map {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : R₁.Iso R₂) : ∀ (u : V₁) (s₁ : DFSState R₁) (s₂ : DFSState R₂),
      s₁.pre.map e = s₂.pre → s₁.post.map e = s₂.post →
      (dfsVisit R₁ u s₁).pre.map e = (dfsVisit R₂ (e u) s₂).pre ∧
        (dfsVisit R₁ u s₁).post.map e = (dfsVisit R₂ (e u) s₂).post := by
  intro u; refine R₁.wellFounded_mem_children.induction
    (C := fun u ↦ ∀ (s₁ : DFSState R₁) (s₂ : DFSState R₂),
      s₁.pre.map e = s₂.pre → s₁.post.map e = s₂.post →
      (dfsVisit R₁ u s₁).pre.map e = (dfsVisit R₂ (e u) s₂).pre ∧
        (dfsVisit R₁ u s₁).post.map e = (dfsVisit R₂ (e u) s₂).post)
    u fun u ih s₁ s₂ hpre hpost ↦ ?_
  by_cases hu : u ∈ s₁.pre
  · rw [dfsVisit_of_mem R₁ hu, dfsVisit_of_mem R₂ (hpre ▸ List.mem_map_of_mem hu)]
    exact ⟨hpre, hpost⟩
  · have heu : e u ∉ s₂.pre := by
      rw [← hpre, List.mem_map_of_injective e.toEquiv.injective]; exact hu
    rw [dfsVisit_of_not_mem R₁ hu, dfsVisit_of_not_mem R₂ heu]; unfold dfsChildren
    have hlen : (R₁.children u).length = (R₂.children (e u)).length := by
      rw [← e.map_children_eq u, List.length_map]
    have hfold : ∀ (l : List (Fin (R₁.children u).length)) (c₁ : DFSState R₁) (c₂ : DFSState R₂),
        c₁.pre.map e = c₂.pre → c₁.post.map e = c₂.post →
        ((l.foldl (stepSlot R₁ u fun y _ ↦ dfsVisit R₁ y) c₁).pre.map e =
          ((l.map (Fin.cast hlen)).foldl (stepSlot R₂ (e u) fun y _ ↦ dfsVisit R₂ y) c₂).pre) ∧
        ((l.foldl (stepSlot R₁ u fun y _ ↦ dfsVisit R₁ y) c₁).post.map e =
          ((l.map (Fin.cast hlen)).foldl (stepSlot R₂ (e u) fun y _ ↦ dfsVisit R₂ y) c₂).post) := by
      intro l; induction l with
      | nil => exact fun _ _ hp hq ↦ ⟨hp, hq⟩
      | cons i ls ihl =>
        intro c₁ c₂ hp hq
        have hch : (R₂.children (e u))[(Fin.cast hlen i).1] = e (R₁.children u)[i.1] := by
          have hg : ((R₁.children u).map e)[i.1]? = (R₂.children (e u))[i.1]? := by
            rw [e.map_children_eq u]
          rw [List.getElem?_map, List.getElem?_eq_getElem i.2,
            List.getElem?_eq_getElem (by rw [← hlen]; exact i.2)] at hg
          exact (Option.some.inj hg).symm
        by_cases hw : (R₁.children u)[i.1] ∈ c₁.pre
        · rw [List.foldl_cons, stepSlot_of_mem R₁ hw, List.map_cons, List.foldl_cons,
            stepSlot_of_mem R₂ (hch ▸ hp ▸ List.mem_map_of_mem hw)]
          exact ihl c₁ c₂ hp hq
        · have hew : (R₂.children (e u))[(Fin.cast hlen i).1] ∉ c₂.pre := by
            rw [hch, ← hp, List.mem_map_of_injective e.toEquiv.injective]; exact hw
          rw [List.foldl_cons, stepSlot_of_not_mem R₁ hw, List.map_cons, List.foldl_cons,
            stepSlot_of_not_mem R₂ hew]
          obtain ⟨hp', hq'⟩ := ih (R₁.children u)[i.1] (List.getElem_mem i.2)
            ⟨c₁.pre, c₁.post, c₁.edges ++ [⟨u, i⟩]⟩
            ⟨c₂.pre, c₂.post, c₂.edges ++ [⟨e u, Fin.cast hlen i⟩]⟩ hp hq
          have hcongr : ∀ {x y : V₂} (hxy : x = y) (s : DFSState R₂),
              dfsVisit R₂ x s = dfsVisit R₂ y s := fun hxy _ ↦ by subst hxy; rfl
          rw [hcongr hch.symm] at hp' hq'; exact ihl _ _ hp' hq'
    have hfr : ∀ {a b : ℕ} (hab : a = b),
        (List.finRange a).map (Fin.cast hab) = List.finRange b := fun hab ↦ by subst hab; simp
    obtain ⟨hp₁, hq₁⟩ := hfold (List.finRange (R₁.children u).length)
      ⟨s₁.pre ++ [u], s₁.post, s₁.edges⟩ ⟨s₂.pre ++ [e u], s₂.post, s₂.edges⟩ (by simp [hpre]) hpost
    rw [hfr hlen] at hp₁ hq₁; exact ⟨hp₁, by simp [hq₁]⟩

namespace Iso
@[simp, grind =] theorem map_discoverList {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) : R₁.discoverList.map e = R₂.discoverList := by
  have h := (dfsVisit_pre_post_map e R₁.source ⟨[], [], []⟩ ⟨[], [], []⟩ rfl rfl).1
  unfold discoverList dfsRun; simpa [e.map_source] using h
@[simp, grind =] theorem map_postorderList {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) : R₁.postorderList.map e = R₂.postorderList := by
  have h := (dfsVisit_pre_post_map e R₁.source ⟨[], [], []⟩ ⟨[], [], []⟩ rfl rfl).2
  unfold postorderList dfsRun; simpa [e.map_source] using h
@[simp, grind =] theorem postorder_val_apply {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) (u : V₁) : (R₂.postorder (e u)).1 = (R₁.postorder u).1 :=
  equivOfNodupMem_map_val e.toEquiv e.map_postorderList
    R₁.nodup_postorderList R₁.mem_postorderList R₂.nodup_postorderList R₂.mem_postorderList u
@[simp, grind =] theorem discoverOrder_val_apply {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : Iso R₁ R₂) (u : V₁) : (R₂.discoverOrder (e u)).1 = (R₁.discoverOrder u).1 :=
  equivOfNodupMem_map_val e.toEquiv e.map_discoverList
    R₁.nodup_discoverList R₁.mem_discoverList R₂.nodup_discoverList R₂.mem_discoverList u
end Iso
end RelaxedTree

/-- Canonical postorder-labeled relaxed `k`-ary trees on `Fin (n + 1)`. -/
@[expose] def PostorderRelaxedTree (k n : ℕ) : Type :=
  { R : RelaxedTree k (Fin (n + 1)) //
      ∀ x : Fin (n + 1), Fin.cast (Fintype.card_fin (n + 1)) (R.postorder x) = x }
/-- Decidability instance for the canonical postorder-labeling predicate. -/
noncomputable instance instDecidablePredPostorderRelaxedTree (k n : ℕ) :
    DecidablePred (fun R : RelaxedTree k (Fin (n + 1)) ↦
      ∀ x : Fin (n + 1), Fin.cast (Fintype.card_fin (n + 1)) (R.postorder x) = x) :=
  Classical.decPred _
/-- Finite cardinality instance on `PostorderRelaxedTree k n`. -/
noncomputable instance instFintypePostorderRelaxedTree (k n : ℕ) :
    Fintype (PostorderRelaxedTree k n) := Subtype.fintype _

namespace PostorderRelaxedTree
@[simp, grind =] theorem postorder_cast {k n : ℕ} (P : PostorderRelaxedTree k n)
    (x : Fin (n + 1)) : Fin.cast (Fintype.card_fin (n + 1)) (P.1.postorder x) = x := P.2 x
@[simp, grind =] theorem postorder_val {k n : ℕ} (P : PostorderRelaxedTree k n)
    (x : Fin (n + 1)) : (P.1.postorder x).1 = x.1 := by
  have h := congrArg Fin.val (P.2 x); rwa [Fin.val_cast] at h
@[simp, grind =] theorem sink_eq {k n : ℕ} (P : PostorderRelaxedTree k n) : P.1.sink = 0 := by
  apply Fin.ext; rw [← P.postorder_val P.1.sink, P.1.postorder_sink]; rfl
@[simp, grind =] theorem source_eq {k n : ℕ} (P : PostorderRelaxedTree k n) :
    P.1.source = Fin.last n := by
  apply Fin.ext; rw [← P.postorder_val P.1.source, P.1.postorder_source]; simp
end PostorderRelaxedTree

private noncomputable def toPostorderRelaxedTree {k n : ℕ}
    (R : RelaxedTree k (Fin (n + 1))) : PostorderRelaxedTree k n :=
  let σ : Fin (n + 1) ≃ Fin (n + 1) := R.postorder.trans (finCongr (Fintype.card_fin (n + 1)))
  ⟨R.relabel σ, fun x ↦ Fin.ext <| by
    rw [Fin.val_cast]; have h := (R.isoRelabel σ).postorder_val_apply (σ.symm x)
    rw [RelaxedTree.isoRelabel_apply, σ.apply_symm_apply] at h
    exact h.trans (by simpa [σ] using congrArg Fin.val (σ.apply_symm_apply x))⟩
private theorem toPostorderRelaxedTree_eq_of_iso {k n : ℕ}
    {R₁ R₂ : RelaxedTree k (Fin (n + 1))} (φ : R₁.Iso R₂) :
    toPostorderRelaxedTree R₁ = toPostorderRelaxedTree R₂ := by
  let σ₁ : Fin (n + 1) ≃ Fin (n + 1) := R₁.postorder.trans (finCongr (Fintype.card_fin (n + 1)))
  let σ₂ : Fin (n + 1) ≃ Fin (n + 1) := R₂.postorder.trans (finCongr (Fintype.card_fin (n + 1)))
  set P₁ := toPostorderRelaxedTree R₁; set P₂ := toPostorderRelaxedTree R₂
  let ψ : P₁.1.Iso P₂.1 := (R₁.isoRelabel σ₁).symm.trans (φ.trans (R₂.isoRelabel σ₂))
  have hψ_id : ∀ x : Fin (n + 1), ψ x = x := fun x ↦ Fin.ext <| by
    have h := ψ.postorder_val_apply x; rwa [P₂.postorder_val (ψ x), P₁.postorder_val x] at h
  apply Subtype.ext; refine RelaxedTree.ext fun u ↦ ?_
  have hm := ψ.map_children_eq u
  have hfun : (ψ : Fin (n + 1) → Fin (n + 1)) = id := funext hψ_id
  rw [hfun, List.map_id] at hm; simpa [hψ_id u] using hm

/-- Canonical bijection between isomorphism classes of relaxed `k`-ary trees of size `n + 1` and
postorder-labeled relaxed `k`-ary trees on `Fin (n + 1)`. -/
noncomputable def relaxedTreeIsoClassEquivPostorder (k n : ℕ) :
    RelaxedTreeIsoClass k n ≃ PostorderRelaxedTree k n where
  toFun := Quotient.lift toPostorderRelaxedTree fun _ _ h ↦ h.elim toPostorderRelaxedTree_eq_of_iso
  invFun P := Quotient.mk (RelaxedTree.instSetoid k (Fin (n + 1))) P.1
  left_inv := Quotient.ind fun R ↦
    Quotient.sound ⟨(R.isoRelabel (R.postorder.trans (finCongr (Fintype.card_fin (n + 1))))).symm⟩
  right_inv P := by
    let σ : Fin (n + 1) ≃ Fin (n + 1) := P.1.postorder.trans (finCongr (Fintype.card_fin (n + 1)))
    have hσ_id : ∀ x : Fin (n + 1), σ x = x := P.2
    apply Subtype.ext; refine RelaxedTree.ext fun u ↦ ?_
    have hsymm : σ.symm u = u := σ.injective (by rw [σ.apply_symm_apply, hσ_id u])
    have hfun : (σ : Fin (n + 1) → Fin (n + 1)) = id := funext hσ_id
    change (P.1.children (σ.symm u)).map σ = P.1.children u; simp [hsymm, hfun]
@[simp, grind =] theorem relaxedTreeIsoClassEquivPostorder_symm_apply {k n : ℕ}
    (P : PostorderRelaxedTree k n) :
    (relaxedTreeIsoClassEquivPostorder k n).symm P =
      Quotient.mk (RelaxedTree.instSetoid k (Fin (n + 1))) P.1 := by
  unfold relaxedTreeIsoClassEquivPostorder; rfl
/-- Finite cardinality instance on `RelaxedTreeIsoClass k n`. -/
noncomputable instance instFintypeRelaxedTreeIsoClass (k n : ℕ) :
    Fintype (RelaxedTreeIsoClass k n) :=
  Fintype.ofEquiv (PostorderRelaxedTree k n) (relaxedTreeIsoClassEquivPostorder k n).symm
end DFS

/-! ### Unfolding `KaryTree`, Compacted Trees, and Cherry Characterization -/

section Compacted
/-- Plane full `k`-ary tree with unlabeled leaves and ordered `k`-tuples of subtrees at internal
nodes. -/
inductive KaryTree (k : ℕ) : Type
  | leaf : KaryTree k
  | node : (Fin k → KaryTree k) → KaryTree k
/-- Computable decidable equality on `KaryTree k`. -/
instance instDecidableEqKaryTree (k : ℕ) : DecidableEq (KaryTree k)
  | .leaf, .leaf => isTrue rfl
  | .leaf, .node _ => isFalse fun h ↦ by cases h
  | .node _, .leaf => isFalse fun h ↦ by cases h
  | .node f, .node g =>
    match @Fintype.decidableForallFintype (Fin k) (fun i ↦ f i = g i)
        (fun i ↦ instDecidableEqKaryTree k (f i) (g i)) inferInstance with
    | isTrue h => isTrue (congrArg KaryTree.node (funext h))
    | isFalse h => isFalse fun heq ↦ h (congrFun (KaryTree.node.inj heq))

namespace KaryTree
/-- Height of an unlabeled `k`-ary tree (`0` on `leaf`, `1 + max_i height (f i)` on `node f`). -/
@[expose] def height {k : ℕ} : KaryTree k → ℕ
  | .leaf => 0
  | .node f => 1 + ((List.finRange k).map fun i ↦ (f i).height).foldr max 0
@[simp, grind =] theorem height_leaf {k : ℕ} : (KaryTree.leaf : KaryTree k).height = 0 := rfl
@[simp, grind =] theorem height_node {k : ℕ} (f : Fin k → KaryTree k) :
    (KaryTree.node f).height = 1 + ((List.finRange k).map fun i ↦ (f i).height).foldr max 0 := rfl
private theorem le_foldr_max {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons z zs ih =>
    exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ Nat.le_max_left x _) fun h ↦
      le_trans (ih h) (Nat.le_max_right z _)
/-- Every child subtree has strictly smaller height than its parent node. -/
theorem height_lt_node {k : ℕ} (f : Fin k → KaryTree k) (i : Fin k) :
    (f i).height < (KaryTree.node f).height := by
  have hle := le_foldr_max (List.mem_map_of_mem (f := fun j : Fin k ↦ (f j).height)
    (List.mem_finRange i))
  rw [height_node]; omega
end KaryTree

namespace RelaxedTree
variable {k : ℕ} {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]
/-- Unfolded `k`-ary tree $T(v)$ associated with vertex `v` of a relaxed `k`-ary tree `R`. -/
noncomputable def unfoldTree (R : RelaxedTree k V) : V → KaryTree k :=
  R.wellFounded_mem_children.fix fun v rec ↦
    @dite _ (v = R.sink) (Classical.propDecidable _) (fun _ ↦ KaryTree.leaf)
      fun hv ↦ KaryTree.node fun i ↦ rec (R.child hv i) (R.child_mem_children hv i)
@[simp, grind =] theorem unfoldTree_sink (R : RelaxedTree k V) :
    R.unfoldTree R.sink = KaryTree.leaf := by
  unfold unfoldTree; rw [WellFounded.fix_eq]
  exact @dite_eq_left_iff _ (R.sink = R.sink) (Classical.propDecidable _) _ _ |>.mpr
    fun h ↦ absurd rfl h
@[simp, grind =] theorem unfoldTree_of_ne_sink (R : RelaxedTree k V) {v : V} (hv : v ≠ R.sink) :
    R.unfoldTree v = KaryTree.node fun i ↦ R.unfoldTree (R.child hv i) := by
  have h := WellFounded.fix_eq R.wellFounded_mem_children
    (fun v rec ↦ @dite _ (v = R.sink) (Classical.propDecidable _) (fun _ ↦ KaryTree.leaf)
      fun hv ↦ KaryTree.node fun i ↦ rec (R.child hv i) (R.child_mem_children hv i)) v
  change R.unfoldTree v = _ at h; split at h
  · rename_i hs; exact absurd hs hv
  · exact h
@[simp, grind =] theorem unfoldTree_eq_leaf_iff (R : RelaxedTree k V) {v : V} :
    R.unfoldTree v = KaryTree.leaf ↔ v = R.sink := by by_cases hv : v = R.sink <;> simp [hv]
/-- Every child `w ∈ R.children u` has strictly smaller unfolded tree height than `u`. -/
theorem height_unfoldTree_lt_of_mem_children (R : RelaxedTree k V) {u w : V}
    (hw : w ∈ R.children u) : (R.unfoldTree w).height < (R.unfoldTree u).height := by
  have hu : u ≠ R.sink := fun hs ↦ by simp [hs] at hw
  obtain ⟨i, rfl⟩ := (R.mem_children_iff_exists_child hu).mp hw; rw [R.unfoldTree_of_ne_sink hu]
  exact KaryTree.height_lt_node (fun j ↦ R.unfoldTree (R.child hu j)) i
/-- Every vertex reachable by a non-empty directed path has strictly smaller unfolded height. -/
theorem height_unfoldTree_lt_of_transGen (R : RelaxedTree k V) {u w : V}
    (h : Relation.TransGen (fun a b ↦ b ∈ R.children a) u w) :
    (R.unfoldTree w).height < (R.unfoldTree u).height := by
  induction h with
  | single hw => exact R.height_unfoldTree_lt_of_mem_children hw
  | tail _ hbc ih => exact lt_trans (R.height_unfoldTree_lt_of_mem_children hbc) ih
@[simp, grind =] theorem Iso.unfoldTree_apply {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂}
    (e : R₁.Iso R₂) (v : V₁) : R₂.unfoldTree (e v) = R₁.unfoldTree v := by
  refine R₁.wellFounded_mem_children.induction
    (C := fun x ↦ R₂.unfoldTree (e x) = R₁.unfoldTree x) v fun x ih ↦ ?_
  by_cases hx : x = R₁.sink
  · subst hx; simp
  · rw [R₁.unfoldTree_of_ne_sink hx, R₂.unfoldTree_of_ne_sink (mt e.eq_sink_iff.mp hx)]
    congr 1; funext i; rw [← e.map_child hx i, ih (R₁.child hx i) (R₁.child_mem_children hx i)]
/-- A relaxed `k`-ary tree `R` is *compacted* if distinct internal nodes have distinct associated
unfolded `k`-ary trees. -/
@[expose] def IsCompacted (R : RelaxedTree k V) : Prop :=
  ∀ u v : V, R.IsInternalNode u → R.IsInternalNode v → R.unfoldTree u = R.unfoldTree v → u = v
/-- Definitional unfolding of `RelaxedTree.IsCompacted`. -/
theorem isCompacted_def (R : RelaxedTree k V) :
    R.IsCompacted = (∀ u v : V, R.IsInternalNode u → R.IsInternalNode v →
      R.unfoldTree u = R.unfoldTree v → u = v) := rfl
@[simp, grind =] theorem isCompacted_iff (R : RelaxedTree k V) :
    R.IsCompacted ↔ ∀ u v : V, R.IsInternalNode u → R.IsInternalNode v →
      R.unfoldTree u = R.unfoldTree v → u = v := Iff.rfl
/-- `R.unfoldTree` is injective on all of `V` if and only if `R` is compacted. -/
theorem unfoldTree_injective_iff_isCompacted (R : RelaxedTree k V) :
    Function.Injective R.unfoldTree ↔ R.IsCompacted := by
  refine ⟨fun hinj u v _ _ h ↦ hinj h, fun hcomp u v h ↦ ?_⟩
  by_cases hu : u = R.sink
  · subst hu; rw [R.unfoldTree_sink] at h; exact (R.unfoldTree_eq_leaf_iff.mp h.symm).symm
  · by_cases hv : v = R.sink
    · subst hv; rw [R.unfoldTree_sink] at h; exact R.unfoldTree_eq_leaf_iff.mp h
    · exact hcomp u v hu hv h
/-- Isomorphisms of relaxed `k`-ary trees preserve and reflect `IsCompacted`. -/
theorem Iso.isCompacted_iff {R₁ : RelaxedTree k V₁} {R₂ : RelaxedTree k V₂} (e : R₁.Iso R₂) :
    R₁.IsCompacted ↔ R₂.IsCompacted := by
  refine ⟨fun h₁ u₂ v₂ hu₂ hv₂ heq ↦ ?_, fun h₂ u₁ v₁ hu₁ hv₁ heq ↦ ?_⟩
  · obtain ⟨u₁, rfl⟩ := e.toEquiv.surjective u₂; obtain ⟨v₁, rfl⟩ := e.toEquiv.surjective v₂
    rw [e.unfoldTree_apply, e.unfoldTree_apply] at heq
    exact congrArg e (h₁ u₁ v₁ (fun hs ↦ hu₂ (hs ▸ e.map_sink))
      (fun hs ↦ hv₂ (hs ▸ e.map_sink)) heq)
  · refine e.toEquiv.injective (h₂ (e u₁) (e v₁) (mt e.eq_sink_iff.mp hu₁)
      (mt e.eq_sink_iff.mp hv₁) ?_)
    rw [e.unfoldTree_apply, e.unfoldTree_apply, heq]
private theorem unfoldTree_eq_of_children_eq (R : RelaxedTree k V) {u v : V}
    (hu : R.IsInternalNode u) (hv : R.IsInternalNode v) (hch : R.children u = R.children v) :
    R.unfoldTree u = R.unfoldTree v := by
  rw [R.unfoldTree_of_ne_sink hu, R.unfoldTree_of_ne_sink hv]; congr 1; funext i
  have hget : (R.children u)[i.1]? = (R.children v)[i.1]? := by rw [hch]
  rw [List.getElem?_eq_getElem (by rw [R.length_children_of_ne_sink u hu]; exact i.2),
    List.getElem?_eq_getElem (by rw [R.length_children_of_ne_sink v hv]; exact i.2)] at hget
  exact congrArg R.unfoldTree (Option.some.inj hget)
private theorem exists_children_eq_of_unfoldTree_eq (R : RelaxedTree k V) :
    ∀ m : ℕ, ∀ u v : V, (R.unfoldTree u).height = m →
      R.IsInternalNode u → R.IsInternalNode v → u ≠ v → R.unfoldTree u = R.unfoldTree v →
      ∃ a b : V, R.IsInternalNode a ∧ R.IsInternalNode b ∧ a ≠ b ∧ R.children a = R.children b := by
  intro m; refine Nat.strong_induction_on m fun m ih u v hm hu hv huv heq ↦ ?_
  by_cases hch : R.children u = R.children v
  · exact ⟨u, v, hu, hv, huv, hch⟩
  · have hfn : R.child hu ≠ R.child hv := fun hf ↦
      hch (by rw [R.children_eq_ofFn hu, R.children_eq_ofFn hv, hf])
    have hex : ∃ i : Fin k, R.child hu i ≠ R.child hv i := by
      by_contra hall; push Not at hall; exact hfn (funext hall)
    obtain ⟨i, hi_ne⟩ := hex
    have hsub : R.unfoldTree (R.child hu i) = R.unfoldTree (R.child hv i) := by
      rw [R.unfoldTree_of_ne_sink hu, R.unfoldTree_of_ne_sink hv] at heq
      exact congrFun (KaryTree.node.inj heq) i
    have hui : R.IsInternalNode (R.child hu i) := fun hs ↦
      hi_ne (hs.trans (R.unfoldTree_eq_leaf_iff.mp (by rw [← hsub, hs, R.unfoldTree_sink])).symm)
    have hvi : R.IsInternalNode (R.child hv i) := fun hs ↦
      hi_ne ((R.unfoldTree_eq_leaf_iff.mp (by rw [hsub, hs, R.unfoldTree_sink])).trans hs.symm)
    exact ih _ (hm ▸ R.height_unfoldTree_lt_of_mem_children (R.child_mem_children hu i))
      (R.child hu i) (R.child hv i) rfl hui hvi hi_ne hsub

/-- **Compactedness via child-list injectivity**: a relaxed `k`-ary tree `R` is compacted if and
only if no two distinct internal nodes have identical ordered child lists. -/
theorem isCompacted_iff_children_injective (R : RelaxedTree k V) :
    R.IsCompacted ↔
      ∀ u v : V, R.IsInternalNode u → R.IsInternalNode v → R.children u = R.children v → u = v := by
  refine ⟨fun hcomp u v hu hv hch ↦ hcomp u v hu hv (R.unfoldTree_eq_of_children_eq hu hv hch),
    fun hinj u v hu hv heq ↦ ?_⟩
  by_contra huv
  obtain ⟨a, b, ha, hb, hab, hch⟩ := R.exists_children_eq_of_unfoldTree_eq _ u v rfl hu hv huv heq
  exact hab (hinj a b ha hb hch)

private theorem isCherry_of_children_eq_of_postorder_lt (R : RelaxedTree k V) {u v : V}
    (hu : R.IsInternalNode u) (hv : R.IsInternalNode v) (hch : R.children u = R.children v)
    (hpost : R.postorder u < R.postorder v) : R.IsCherry v := by
  have hunf := R.unfoldTree_eq_of_children_eq hu hv hch
  have hno : ¬ Relation.TransGen (fun a b ↦ b ∈ R.children a) v u := fun htr ↦
    Nat.lt_irrefl _ (hunf ▸ R.height_unfoldTree_lt_of_transGen htr)
  have hdisc := (R.discoverOrder_lt_of_postorder_lt_of_not_transGen hpost hno).2
  refine ⟨hv, fun i hint ↦ ?_⟩
  have hw_u : (R.children v)[i.1] ∈ R.children u := by rw [hch]; exact List.getElem_mem i.2
  exact Nat.lt_asymm (hdisc _ hw_u) (R.discoverOrder_lt_of_isInternalEdge hint)

/-- **Cherry witness for non-compacted relaxed `k`-ary trees**: if `R` is not compacted, there
exist internal nodes `u` and `v` with identical ordered children such that `v` is a cherry and `u`
strictly precedes `v` in DFS postorder. -/
theorem exists_isCherry_children_eq_of_not_isCompacted (R : RelaxedTree k V)
    (h : ¬ R.IsCompacted) :
    ∃ u v : V, R.IsInternalNode u ∧ R.IsInternalNode v ∧
      R.children u = R.children v ∧ R.IsCherry v ∧ R.postorder u < R.postorder v := by
  rw [R.isCompacted_iff_children_injective] at h; push Not at h
  obtain ⟨u, v, hu, hv, hch, huv⟩ := h
  rcases lt_or_gt_of_ne (fun hp : R.postorder u = R.postorder v ↦
    huv (R.postorder.injective hp)) with hlt | hgt
  · exact ⟨u, v, hu, hv, hch, R.isCherry_of_children_eq_of_postorder_lt hu hv hch hlt, hlt⟩
  · exact ⟨v, u, hv, hu, hch.symm,
      R.isCherry_of_children_eq_of_postorder_lt hv hu hch.symm hgt, hgt⟩
end RelaxedTree

/-- Isomorphism-invariant compactedness predicate on `RelaxedTreeIsoClass k n`. -/
@[expose] def RelaxedTreeIsoClass.IsCompacted {k n : ℕ} (C : RelaxedTreeIsoClass k n) : Prop :=
  Quotient.lift (s := RelaxedTree.instSetoid k (Fin (n + 1))) (fun R ↦ R.IsCompacted)
    (fun _ _ h ↦ Nonempty.elim h fun e ↦ propext e.isCompacted_iff) C
@[simp, grind =] theorem RelaxedTreeIsoClass.isCompacted_mk {k n : ℕ}
    (R : RelaxedTree k (Fin (n + 1))) :
    RelaxedTreeIsoClass.IsCompacted (Quotient.mk (RelaxedTree.instSetoid k (Fin (n + 1))) R) ↔
      R.IsCompacted := Iff.rfl
/-- Isomorphism classes of compacted `k`-ary trees of total vertex size `n + 1`. -/
@[expose] def CompactedTreeIsoClass (k n : ℕ) : Type :=
  { C : RelaxedTreeIsoClass k n // C.IsCompacted }
/-- Finite cardinality instance on `CompactedTreeIsoClass k n`. -/
noncomputable instance instFintypeCompactedTreeIsoClass (k n : ℕ) :
    Fintype (CompactedTreeIsoClass k n) := by classical exact Subtype.fintype _

/-! ### Non-Degenerate Concrete Benchmarks -/

private theorem acyclic_of_lt_fin {m : ℕ} (f : Fin m → List (Fin m))
    (hstep : ∀ a b : Fin m, b ∈ f a → b < a) :
    ∀ v : ChildrenQuiver f, ∀ p : Quiver.Path v v, p.length = 0 :=
  (childrenQuiver_forall_length_eq_zero_iff_transGen_irrefl f).mpr fun x htr ↦ by
    have hlt : ∀ {a b : Fin m}, Relation.TransGen (fun u v ↦ v ∈ f u) a b → b < a := by
      intro a b h; induction h with
      | single hm => exact hstep _ _ hm
      | tail _ hm ih => exact lt_trans (hstep _ _ hm) ih
    exact lt_irrefl x (hlt htr)
private def ternaryParallelChildren : Fin 3 → List (Fin 3)
  | ⟨0, _⟩ => [] | ⟨1, _⟩ => [0, 0, 0] | ⟨2, _⟩ => [1, 1, 1]

/-- Concrete ternary relaxed tree with `2` internal nodes (`Fin 3`) and parallel edges: sink `0`
with `[]`, cherry `1` with `[0, 0, 0]`, and source `2` with `[1, 1, 1]`. -/
def ternaryParallelRelaxedTree : RelaxedTree 3 (Fin 3) :=
  { children := ternaryParallelChildren
    acyclic := acyclic_of_lt_fin ternaryParallelChildren (by decide)
    source := 2, eq_source_iff := by decide, sink := 0, eq_sink_iff := by decide
    length_children_of_ne_sink := by decide }

/-- Positive benchmark: `ternaryParallelRelaxedTree` is compacted despite having parallel edges. -/
theorem isCompacted_ternaryParallelRelaxedTree : ternaryParallelRelaxedTree.IsCompacted := by
  rw [ternaryParallelRelaxedTree.isCompacted_iff_children_injective]
  have hdec : ∀ u v : Fin 3, u ≠ 0 → v ≠ 0 →
      ternaryParallelChildren u = ternaryParallelChildren v → u = v := by decide
  exact fun u v hu hv hch ↦ hdec u v hu hv hch

private def twinCherryBinaryChildren : Fin 4 → List (Fin 4)
  | ⟨0, _⟩ => [] | ⟨1, _⟩ => [0, 0] | ⟨2, _⟩ => [0, 0] | ⟨3, _⟩ => [1, 2]

/-- Concrete binary relaxed tree with `3` internal nodes (`Fin 4`) having twin cherries `1` and
`2` with identical children `[0, 0]` below source `3` (`[1, 2]`). -/
def twinCherryBinaryRelaxedTree : RelaxedTree 2 (Fin 4) :=
  { children := twinCherryBinaryChildren
    acyclic := acyclic_of_lt_fin twinCherryBinaryChildren (by decide)
    source := 3, eq_source_iff := by decide, sink := 0, eq_sink_iff := by decide
    length_children_of_ne_sink := by decide }

/-- Negative benchmark: `twinCherryBinaryRelaxedTree` is not compacted (`1` and `2` share child
list `[0, 0]`). -/
theorem not_isCompacted_twinCherryBinaryRelaxedTree :
    ¬ twinCherryBinaryRelaxedTree.IsCompacted := by
  rw [twinCherryBinaryRelaxedTree.isCompacted_iff_children_injective]; intro h
  have h1 : twinCherryBinaryRelaxedTree.IsInternalNode 1 := by
    rw [RelaxedTree.isInternalNode_iff]; decide
  have h2 : twinCherryBinaryRelaxedTree.IsInternalNode 2 := by
    rw [RelaxedTree.isInternalNode_iff]; decide
  exact absurd (h 1 2 h1 h2 rfl) (by decide)
end Compacted
end Papers.arxiv_2404_08415
