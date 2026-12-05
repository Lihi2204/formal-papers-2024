module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2401_07943.NimBackground

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Single

/-!
# Forest Nim and Tree Nim Positions and Game Digraphs

This module formalizes the Forest Nim and Tree Nim position and move infrastructure of Section 2
(and its Section 5 forest generalization) of Aidan Hennessey, *Tree and Tripod Nim*
(`arXiv:2401.07943v1`):

- `ForestNimPos V` and `TreeNimPos V` over an arbitrary vertex label type `V`, carrying finitely
  supported positive stack sizes `size : V →₀ ℕ` and an acyclic `SimpleGraph V` supported on active
  vertices;
- playable leaf predicate `ForestNimPos.IsPlayable`, move operation `ForestNimPos.move`, game
  digraphs `forestNimDigraph V` and `treeNimDigraph V`, normal-play outcome predicates `IsP` and
  `IsN`, agreement `TreeNimPos.isP_iff_toForestNimPos`, and injective relabeling invariance
  `ForestNimPos.isP_mapEmbedding_iff`.

## Main declarations

- `ForestNimPos`, `ForestNimPos.IsPlayable`, `ForestNimPos.move`, `forestNimDigraph`,
  `ForestNimPos.IsP`, `ForestNimPos.IsN`, `ForestNimPos.isP_mapEmbedding_iff`
- `TreeNimPos`, `treeNimDigraph`, `TreeNimPos.IsP`, `TreeNimPos.IsN`,
  `TreeNimPos.isP_iff_toForestNimPos`

## Source correspondence

- Section 2 (`main.tex`, lines 187–220, `arXiv:2401.07943v1`) and Section 5 (`main.tex`, line 662):
  Tree Nim and Forest Nim positions, playable leaves, and legal moves.

## Formalization Notes

None.
-/

public section

open Function Relation Set SimpleGraph

namespace Papers.arxiv_2401_07943

/-! ### Forest Nim and Tree Nim Positions and Game Digraphs -/

/-- A **Forest Nim position** over vertex label type `V`: a finitely supported stack-size function
`size : V →₀ ℕ` together with an acyclic `SimpleGraph V` whose edges connect active vertices
(`size.support`). -/
@[ext]
structure ForestNimPos (V : Type*) where
  /-- Stack size at each vertex (`0` for absent/exhausted vertices, positive on active vertices). -/
  size : V →₀ ℕ
  /-- Underlying undirected graph on `V`, supported on active vertices `size.support`. -/
  graph : SimpleGraph V
  /-- Every edge of `graph` connects two active vertices in `size.support`. -/
  adj_mem : ∀ ⦃u w : V⦄, graph.Adj u w → u ∈ size.support ∧ w ∈ size.support
  /-- The underlying graph is acyclic (a forest). -/
  acyclic : graph.IsAcyclic

namespace ForestNimPos

section Basic

variable {U V : Type*}

/-- Empty `0`-vertex Forest Nim position (terminal sink). -/
instance instZero : Zero (ForestNimPos V) :=
  ⟨⟨0, ⊥, fun _ _ h ↦ h.elim, SimpleGraph.isAcyclic_bot⟩⟩

@[simp] theorem zero_size : (0 : ForestNimPos V).size = 0 := by rfl
@[simp] theorem zero_graph : (0 : ForestNimPos V).graph = ⊥ := by rfl

/-- Finite set of active vertices (`0 < p.size v`) in `p`. -/
def verts (p : ForestNimPos V) : Finset V := p.size.support

theorem verts_def (p : ForestNimPos V) : p.verts = p.size.support := by rfl

@[simp, grind =]
theorem mem_verts_iff {p : ForestNimPos V} {v : V} : v ∈ p.verts ↔ 0 < p.size v := by
  rw [verts_def, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]

@[simp] theorem zero_verts : (0 : ForestNimPos V).verts = ∅ := by simp [verts_def]

/-- Any vertex outside `p.verts` has no neighbors in `p.graph`. -/
theorem neighborSet_eq_empty_of_notMem {p : ForestNimPos V} {v : V} (hv : v ∉ p.verts) :
    p.graph.neighborSet v = ∅ := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
  exact fun hvw ↦ hv (p.adj_mem hvw).1

/-- Any vertex outside `p.verts` is not reachable from any distinct vertex in `p.graph`. -/
theorem not_reachable_of_notMem {p : ForestNimPos V} {u v : V} (hv : v ∉ p.verts) (hne : u ≠ v) :
    ¬ p.graph.Reachable u v := by
  rintro ⟨w⟩
  cases w with
  | nil => exact hne rfl
  | @cons _ x _ hux w' =>
    have hmem : ∀ {a b : V} (q : p.graph.Walk a b), a ∈ p.verts → b ∈ p.verts := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons _ c _ hac _ ih => exact fun _ ↦ ih (p.adj_mem hac).2
    exact hv (hmem w' (p.adj_mem hux).2)

/-- Total number of coins across all active vertices in `p`. -/
def totalCoins (p : ForestNimPos V) : ℕ := p.size.sum fun _ k ↦ k

theorem totalCoins_def (p : ForestNimPos V) : p.totalCoins = p.size.sum fun _ k ↦ k := by rfl

@[simp] theorem zero_totalCoins : (0 : ForestNimPos V).totalCoins = 0 := by
  simp [totalCoins_def]

/-- `totalCoins p` equals the sum of `p.size v` over `v ∈ p.verts`. -/
theorem totalCoins_eq_sum_verts (p : ForestNimPos V) :
    p.totalCoins = ∑ v ∈ p.verts, p.size v := by
  rw [totalCoins_def, verts_def]; rfl

/-- A vertex `v` is **playable** (a leaf in play) in `p` if `v` is active (`0 < p.size v`) and has
at most one neighbor in `p.graph` (degree `0` or `1`). -/
def IsPlayable (p : ForestNimPos V) (v : V) : Prop :=
  v ∈ p.verts ∧ (p.graph.neighborSet v).Subsingleton

theorem isPlayable_def (p : ForestNimPos V) (v : V) :
    p.IsPlayable v = (v ∈ p.verts ∧ (p.graph.neighborSet v).Subsingleton) := by rfl

@[simp, grind =]
theorem isPlayable_iff {p : ForestNimPos V} {v : V} :
    p.IsPlayable v ↔ v ∈ p.verts ∧ (p.graph.neighborSet v).Subsingleton := by rfl

/-- Every degree-`1` leaf (`SimpleGraph.IsLeaf`) of `p.graph` is playable in `p`. -/
theorem isPlayable_of_isLeaf {p : ForestNimPos V} {v : V} (hv : p.graph.IsLeaf v) :
    p.IsPlayable v := by
  obtain ⟨w, hvw, huniq⟩ := hv
  exact ⟨(p.adj_mem hvw).1, fun a ha b hb ↦ (huniq a ha).trans (huniq b hb).symm⟩

/-- A Forest Nim position `p` is a **Tree Nim position** if the induced subgraph on its active
vertices is preconnected (empty when `p = 0`, and a connected tree when `p.verts` is nonempty). -/
def IsTreeNimPos (p : ForestNimPos V) : Prop :=
  (p.graph.induce (p.verts : Set V)).Preconnected

theorem isTreeNimPos_def (p : ForestNimPos V) :
    p.IsTreeNimPos = (p.graph.induce (p.verts : Set V)).Preconnected := by rfl

@[simp, grind =]
theorem isTreeNimPos_iff {p : ForestNimPos V} :
    p.IsTreeNimPos ↔ (p.graph.induce (p.verts : Set V)).Preconnected := by rfl

theorem isTreeNimPos_zero : (0 : ForestNimPos V).IsTreeNimPos := by
  intro x
  have hx : x.1 ∈ (0 : ForestNimPos V).verts := x.2
  simp at hx

/-- On a nonempty Tree Nim position, the induced subgraph on `p.verts` is a `SimpleGraph.IsTree`. -/
theorem IsTreeNimPos.isTree_induce {p : ForestNimPos V} (hp : p.IsTreeNimPos)
    (hne : p.verts.Nonempty) : (p.graph.induce (p.verts : Set V)).IsTree := by
  obtain ⟨v, hv⟩ := hne
  have : Nonempty (p.verts : Set V) := ⟨⟨v, hv⟩⟩
  exact ⟨⟨hp⟩, p.acyclic.induce _⟩

/-- Updating vertex `v` of `p` to stack size `m` (deleting edges incident to `v` when `m = 0`). -/
noncomputable def move (p : ForestNimPos V) (v : V) (m : ℕ) : ForestNimPos V where
  size := p.size.update v m
  graph := if m = 0 then p.graph.deleteIncidenceSet v else p.graph
  adj_mem u w hadj := by
    classical
    split_ifs at hadj with hm
    · subst hm
      rw [SimpleGraph.deleteIncidenceSet_adj] at hadj
      obtain ⟨hadj, huv, hwv⟩ := hadj
      obtain ⟨hu, hw⟩ := p.adj_mem hadj
      rw [Finsupp.support_update_zero]
      exact ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, Finset.mem_erase.mpr ⟨hwv, hw⟩⟩
    · obtain ⟨hu, hw⟩ := p.adj_mem hadj
      rw [Finsupp.support_update_ne_zero _ _ hm]
      exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hw⟩
  acyclic := by
    split_ifs with hm
    · exact p.acyclic.anti (p.graph.deleteIncidenceSet_le v)
    · exact p.acyclic

@[simp]
theorem move_size (p : ForestNimPos V) (v : V) (m : ℕ) :
    (p.move v m).size = p.size.update v m := by rfl

@[simp]
theorem move_graph (p : ForestNimPos V) (v : V) (m : ℕ) :
    (p.move v m).graph = if m = 0 then p.graph.deleteIncidenceSet v else p.graph := by rfl

theorem move_size_self (p : ForestNimPos V) (v : V) (m : ℕ) :
    (p.move v m).size v = m := by
  classical simp [move_size]

theorem move_size_of_ne (p : ForestNimPos V) {v u : V} (h : u ≠ v) (m : ℕ) :
    (p.move v m).size u = p.size u := by
  classical simp [move_size, Finsupp.update_apply, h]

theorem move_verts_zero [DecidableEq V] (p : ForestNimPos V) (v : V) :
    (p.move v 0).verts = p.verts.erase v := by
  rw [verts_def, move_size, Finsupp.support_update_zero, verts_def]

theorem move_verts_of_pos [DecidableEq V] (p : ForestNimPos V) (v : V) {m : ℕ} (hm : 0 < m) :
    (p.move v m).verts = insert v p.verts := by
  rw [verts_def, move_size, Finsupp.support_update_ne_zero _ _ (Nat.ne_of_gt hm), verts_def]

/-- Decreasing a vertex `v` from `p.size v` to `m < p.size v` strictly decreases `totalCoins`. -/
theorem totalCoins_move_lt {p : ForestNimPos V} {v : V} {m : ℕ} (hm : m < p.size v) :
    (p.move v m).totalCoins < p.totalCoins := by
  classical
  have hv : v ∈ p.verts := mem_verts_iff.mpr (lt_of_le_of_lt (Nat.zero_le m) hm)
  rw [totalCoins_eq_sum_verts, totalCoins_eq_sum_verts, ← Finset.insert_erase hv,
    Finset.sum_insert (Finset.notMem_erase v p.verts)]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [move_verts_zero]
    have hsum_eq : ∑ u ∈ p.verts.erase v, (p.move v 0).size u =
        ∑ u ∈ p.verts.erase v, p.size u :=
      Finset.sum_congr rfl fun u hu ↦ move_size_of_ne p (Finset.ne_of_mem_erase hu) 0
    rw [hsum_eq]; omega
  · rw [move_verts_of_pos p v hm_pos, Finset.insert_eq_of_mem hv]
    conv_lhs => rw [← Finset.insert_erase hv, Finset.sum_insert (Finset.notMem_erase v p.verts)]
    rw [move_size_self]
    have hsum_eq : ∑ u ∈ p.verts.erase v, (p.move v m).size u =
        ∑ u ∈ p.verts.erase v, p.size u :=
      Finset.sum_congr rfl fun u hu ↦ move_size_of_ne p (Finset.ne_of_mem_erase hu) m
    rw [hsum_eq]; omega

/-- Moving on a playable vertex preserves `IsTreeNimPos`. -/
theorem IsTreeNimPos.move {p : ForestNimPos V} (hp : p.IsTreeNimPos) {v : V}
    (hv : p.IsPlayable v) (m : ℕ) : (p.move v m).IsTreeNimPos := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [isTreeNimPos_iff, move_verts_zero]
    change ((p.graph.deleteIncidenceSet v).induce (p.verts.erase v : Set V)).Preconnected
    intro x y
    let x' : (p.verts : Set V) := ⟨x.1, Finset.erase_subset v p.verts x.2⟩
    let y' : (p.verts : Set V) := ⟨y.1, Finset.erase_subset v p.verts y.2⟩
    obtain ⟨w, hw⟩ := (hp x' y').exists_isPath
    have hnot_mem : ∀ {a b : (p.verts : Set V)} (q : (p.graph.induce (p.verts : Set V)).Walk a b),
        q.IsPath → a.1 ≠ v → b.1 ≠ v → ∀ z ∈ q.support, z.1 ≠ v := by
      intro a b q
      induction q with
      | nil =>
        intro _ hav _ z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ hav
      | @cons a c b hac rest ih =>
        intro hq hav hbv z hz
        have hcv : c.1 ≠ v := by
          intro hcv_eq
          cases rest with
          | nil => exact hbv hcv_eq
          | @cons _ d _ hcd rest' =>
            have had : a = d := Subtype.ext (hv.2 (hcv_eq ▸ hac.symm) (hcv_eq ▸ hcd))
            subst had
            have hnodup := hq.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1 (List.mem_cons_of_mem c rest'.start_mem_support)
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hav
        · exact ih hq.of_cons hcv hbv z hz'
    have hw_avoid := hnot_mem w hw (Finset.mem_erase.mp x.2).1 (Finset.mem_erase.mp y.2).1
    have liftWalk : ∀ {a b : (p.verts : Set V)} (q : (p.graph.induce (p.verts : Set V)).Walk a b)
        (havoid : ∀ z ∈ q.support, z.1 ≠ v),
        ((p.graph.deleteIncidenceSet v).induce (p.verts.erase v : Set V)).Reachable
          ⟨a.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨havoid a q.start_mem_support, a.2⟩)⟩
          ⟨b.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨havoid b q.end_mem_support, b.2⟩)⟩ := by
      intro a b q
      induction q with
      | nil => intro _; exact Reachable.refl _
      | @cons a c b hac rest ih =>
        intro havoid
        have hav : a.1 ≠ v := havoid a (Walk.start_mem_support _)
        have hcv : c.1 ≠ v := havoid c (by simp)
        have hadj : ((p.graph.deleteIncidenceSet v).induce (p.verts.erase v : Set V)).Adj
            ⟨a.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hav, a.2⟩)⟩
            ⟨c.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hcv, c.2⟩)⟩ :=
          SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hac, hav, hcv⟩
        exact hadj.reachable.trans (ih fun z hz ↦ havoid z (by simp [hz]))
    exact liftWalk w hw_avoid
  · rw [isTreeNimPos_iff, move_verts_of_pos p v hm_pos, move_graph,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hm_pos), Finset.insert_eq_of_mem hv.1]
    exact hp

end Basic

end ForestNimPos

/-- The impartial game digraph of **Forest Nim** on vertex label type `V`: `p` sees `q` if `q` is
obtained from `p` by strictly decreasing the stack size of a playable vertex. -/
def forestNimDigraph (V : Type*) : Digraph (ForestNimPos V) where
  Adj p q := ∃ v : V, p.IsPlayable v ∧ ∃ m < p.size v, q = p.move v m

theorem forestNimDigraph_def (V : Type*) :
    forestNimDigraph V =
      ⟨fun p q ↦ ∃ v : V, p.IsPlayable v ∧ ∃ m < p.size v, q = p.move v m⟩ := by rfl

@[simp, grind =]
theorem forestNimDigraph_adj {V : Type*} {p q : ForestNimPos V} :
    (forestNimDigraph V).Adj p q ↔
      ∃ v : V, p.IsPlayable v ∧ ∃ m < p.size v, q = p.move v m := by rfl

/-- Reverse adjacency of `forestNimDigraph V` is well-founded via `ForestNimPos.totalCoins`. -/
theorem wellFounded_forestNimDigraph (V : Type*) :
    WellFounded (flip (forestNimDigraph V).Adj) :=
  Digraph.wellFounded_flip_of_measure fun {_ _} ⟨_, _, _, hm, hq⟩ ↦
    hq ▸ ForestNimPos.totalCoins_move_lt hm

namespace ForestNimPos

section OutcomesAndMaps

variable {U V : Type*}

/-- `p` is a normal-play **P-position** in Forest Nim. -/
def IsP (p : ForestNimPos V) : Prop :=
  (forestNimDigraph V).IsPPosition (wellFounded_forestNimDigraph V) p

theorem isP_def (p : ForestNimPos V) :
    p.IsP = (forestNimDigraph V).IsPPosition (wellFounded_forestNimDigraph V) p := by rfl

@[grind =]
theorem isP_iff {p : ForestNimPos V} :
    p.IsP ↔ ∀ q : ForestNimPos V, (forestNimDigraph V).Adj p q → ¬ q.IsP := by
  rw [isP_def, Digraph.isPPosition_iff]
  rfl

/-- `p` is a normal-play **N-position** in Forest Nim. -/
def IsN (p : ForestNimPos V) : Prop :=
  (forestNimDigraph V).IsNPosition (wellFounded_forestNimDigraph V) p

theorem isN_def (p : ForestNimPos V) :
    p.IsN = (forestNimDigraph V).IsNPosition (wellFounded_forestNimDigraph V) p := by rfl

@[grind =]
theorem isN_iff {p : ForestNimPos V} :
    p.IsN ↔ ∃ q : ForestNimPos V, (forestNimDigraph V).Adj p q ∧ q.IsP := by
  rw [isN_def, Digraph.isNPosition_iff]
  rfl

@[simp]
theorem isN_iff_not_isP {p : ForestNimPos V} : p.IsN ↔ ¬ p.IsP := by
  rw [isN_def, isP_def, Digraph.isNPosition_iff_not_isPPosition]

@[simp]
theorem isP_zero : (0 : ForestNimPos V).IsP := by
  rw [isP_iff]
  rintro q ⟨v, ⟨hv, _⟩, _⟩
  simp at hv

private lemma isAcyclic_map {G : SimpleGraph U} (hG : G.IsAcyclic) (e : U ↪ V) :
    (G.map e).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_isBridge] at hG ⊢
  intro edge hedge
  induction edge using Sym2.ind with
  | _ x y =>
    change (G.map e).Adj x y at hedge
    obtain ⟨_, u, w, hadj, rfl, rfl⟩ := hedge
    have hbr : G.IsBridge s(u, w) := hG hadj
    rw [SimpleGraph.isBridge_iff] at hbr ⊢
    rintro ⟨q⟩
    have pull : ∀ {z₁ z₂ : V}, ((G.map e).deleteEdges {s(e u, e w)}).Walk z₁ z₂ →
        ∀ u' w' : U, e u' = z₁ → e w' = z₂ → (G.deleteEdges {s(u, w)}).Reachable u' w' := by
      intro z₁ z₂ q'
      induction q' with
      | nil =>
        intro u' w' hu' hw'
        cases e.injective (hu'.trans hw'.symm)
        exact Reachable.refl _
      | @cons z₁ z₂ z₃ hstep rest ih =>
        intro u' w' hu' hw'
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hstep
        obtain ⟨⟨_, a, b, hab, ha, hb⟩, hne_edge⟩ := hstep
        have hau' : a = u' := e.injective (ha.trans hu'.symm)
        subst hau'
        have hstep_u : (G.deleteEdges {s(u, w)}).Adj a b := by
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨hab, fun heq ↦ hne_edge ?_⟩
          rw [← ha, ← hb]
          simpa using congrArg (Sym2.map e) heq
        exact hstep_u.reachable.trans (ih b w' hb hw')
    exact hbr (pull q u w rfl rfl)

/-- Relabeling a `ForestNimPos U` along an injective vertex map `e : U ↪ V`. -/
noncomputable def mapEmbedding (e : U ↪ V) (p : ForestNimPos U) : ForestNimPos V where
  size := p.size.embDomain e
  graph := p.graph.map e
  adj_mem u w hadj := by
    obtain ⟨_, u', w', hadj', rfl, rfl⟩ := hadj
    obtain ⟨hu', hw'⟩ := p.adj_mem hadj'
    rw [Finsupp.support_embDomain]
    exact ⟨Finset.mem_map.mpr ⟨u', hu', rfl⟩, Finset.mem_map.mpr ⟨w', hw', rfl⟩⟩
  acyclic := isAcyclic_map p.acyclic e

@[simp]
theorem mapEmbedding_size (e : U ↪ V) (p : ForestNimPos U) :
    (p.mapEmbedding e).size = p.size.embDomain e := by rfl

@[simp]
theorem mapEmbedding_graph (e : U ↪ V) (p : ForestNimPos U) :
    (p.mapEmbedding e).graph = p.graph.map e := by rfl

@[simp]
theorem mapEmbedding_verts (e : U ↪ V) (p : ForestNimPos U) :
    (p.mapEmbedding e).verts = p.verts.map e := by
  rw [verts_def, mapEmbedding_size, Finsupp.support_embDomain, verts_def]

theorem mapEmbedding_size_apply (e : U ↪ V) (p : ForestNimPos U) (u : U) :
    (p.mapEmbedding e).size (e u) = p.size u :=
  Finsupp.embDomain_apply_self e p.size u

theorem isPlayable_mapEmbedding_iff (e : U ↪ V) (p : ForestNimPos U) (v : V) :
    (p.mapEmbedding e).IsPlayable v ↔ ∃ u : U, p.IsPlayable u ∧ e u = v := by
  rw [isPlayable_iff, mapEmbedding_verts, Finset.mem_map]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hsub⟩
    refine ⟨u, ⟨hu, fun a ha b hb ↦ e.injective ?_⟩, rfl⟩
    exact hsub ⟨e.injective.ne (p.graph.ne_of_adj ha), u, a, ha, rfl, rfl⟩
      ⟨e.injective.ne (p.graph.ne_of_adj hb), u, b, hb, rfl, rfl⟩
  · rintro ⟨u, ⟨hu, hsub⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, fun x hx y hy ↦ ?_⟩
    obtain ⟨_, u₁, a, ha, hu₁, rfl⟩ := hx
    obtain ⟨_, u₂, b, hb, hu₂, rfl⟩ := hy
    cases e.injective hu₁
    cases e.injective hu₂
    exact congrArg e (hsub ha hb)

theorem move_mapEmbedding (e : U ↪ V) (p : ForestNimPos U) (u : U) (m : ℕ) :
    (p.mapEmbedding e).move (e u) m = (p.move u m).mapEmbedding e := by
  classical
  ext x y
  · by_cases hx : x ∈ Set.range e
    · obtain ⟨u', rfl⟩ := hx
      by_cases hu' : u' = u
      · subst hu'; simp
      · rw [move_size_of_ne _ (e.injective.ne hu'), mapEmbedding_size_apply,
          mapEmbedding_size_apply, move_size_of_ne _ hu']
    · have hxu : x ≠ e u := fun h ↦ hx ⟨u, h.symm⟩
      rw [move_size_of_ne _ hxu, mapEmbedding_size, mapEmbedding_size,
        Finsupp.embDomain_of_notMem_range _ _ _ hx, Finsupp.embDomain_of_notMem_range _ _ _ hx]
  · simp only [move_graph, mapEmbedding_graph]
    split_ifs with hm
    · constructor
      · intro h
        rw [SimpleGraph.deleteIncidenceSet_adj] at h
        obtain ⟨⟨_, a, b, hab, rfl, rfl⟩, hau, hbu⟩ := h
        exact ⟨e.injective.ne (p.graph.ne_of_adj hab), a, b,
          SimpleGraph.deleteIncidenceSet_adj.mpr
            ⟨hab, mt (congrArg e) hau, mt (congrArg e) hbu⟩,
          rfl, rfl⟩
      · rintro ⟨_, a, b, hab, rfl, rfl⟩
        rw [SimpleGraph.deleteIncidenceSet_adj] at hab ⊢
        exact ⟨⟨e.injective.ne (p.graph.ne_of_adj hab.1), a, b, hab.1, rfl, rfl⟩,
          e.injective.ne hab.2.1, e.injective.ne hab.2.2⟩
    · rfl

/-- Injective vertex relabeling preserves and reflects Forest Nim moves. -/
theorem forestNimDigraph_adj_mapEmbedding_iff (e : U ↪ V) (p : ForestNimPos U)
    (q : ForestNimPos V) :
    (forestNimDigraph V).Adj (p.mapEmbedding e) q ↔
      ∃ p' : ForestNimPos U, (forestNimDigraph U).Adj p p' ∧ q = p'.mapEmbedding e := by
  rw [forestNimDigraph_adj]
  constructor
  · rintro ⟨v, hv, m, hm, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (isPlayable_mapEmbedding_iff e p v).mp hv
    rw [mapEmbedding_size_apply] at hm
    exact ⟨p.move u m, ⟨u, hu, m, hm, rfl⟩, move_mapEmbedding e p u m⟩
  · rintro ⟨_, ⟨u, hu, m, hm, rfl⟩, rfl⟩
    refine ⟨e u, (isPlayable_mapEmbedding_iff e p (e u)).mpr ⟨u, hu, rfl⟩, m, ?_,
      (move_mapEmbedding e p u m).symm⟩
    rwa [mapEmbedding_size_apply]

/-- Injective vertex relabeling preserves and reflects normal-play P-positions in Forest Nim. -/
@[simp]
theorem isP_mapEmbedding_iff (e : U ↪ V) (p : ForestNimPos U) :
    (p.mapEmbedding e).IsP ↔ p.IsP := by
  induction p using (wellFounded_forestNimDigraph U).induction with
  | h p ih =>
    rw [isP_iff, isP_iff]
    constructor
    · intro h p' hpp' hp'
      exact h (p'.mapEmbedding e)
        ((forestNimDigraph_adj_mapEmbedding_iff e p _).mpr ⟨p', hpp', rfl⟩)
        ((ih p' hpp').mpr hp')
    · intro h q hpq
      obtain ⟨p', hpp', rfl⟩ := (forestNimDigraph_adj_mapEmbedding_iff e p q).mp hpq
      exact (ih p' hpp').not.mpr (h p' hpp')

end OutcomesAndMaps

end ForestNimPos

/-- A **Tree Nim position** over vertex label type `V`: a `ForestNimPos V` whose active vertices
induce a preconnected subgraph (hence empty or a tree). -/
@[ext]
structure TreeNimPos (V : Type*) extends ForestNimPos V where
  /-- Active vertices induce a preconnected graph. -/
  isTreeNim : toForestNimPos.IsTreeNimPos

/-- The impartial game digraph of **Tree Nim** on vertex label type `V`. -/
def treeNimDigraph (V : Type*) : Digraph (TreeNimPos V) where
  Adj p q := (forestNimDigraph V).Adj p.toForestNimPos q.toForestNimPos

@[simp, grind =]
theorem treeNimDigraph_adj {V : Type*} {p q : TreeNimPos V} :
    (treeNimDigraph V).Adj p q ↔ (forestNimDigraph V).Adj p.toForestNimPos q.toForestNimPos := by
  rfl

/-- Reverse adjacency of `treeNimDigraph V` is well-founded. -/
theorem wellFounded_treeNimDigraph (V : Type*) :
    WellFounded (flip (treeNimDigraph V).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun p : TreeNimPos V ↦ p.totalCoins)
    fun {_ _} ⟨_, _, _, hm, hq⟩ ↦ hq ▸ ForestNimPos.totalCoins_move_lt hm

namespace TreeNimPos

variable {V : Type*}

instance instZero : Zero (TreeNimPos V) := ⟨⟨0, ForestNimPos.isTreeNimPos_zero⟩⟩

/-- Normal-play **P-position** in Tree Nim. -/
def IsP (p : TreeNimPos V) : Prop :=
  (treeNimDigraph V).IsPPosition (wellFounded_treeNimDigraph V) p

theorem isP_def (p : TreeNimPos V) :
    p.IsP = (treeNimDigraph V).IsPPosition (wellFounded_treeNimDigraph V) p := by rfl

/-- Normal-play **N-position** in Tree Nim. -/
def IsN (p : TreeNimPos V) : Prop :=
  (treeNimDigraph V).IsNPosition (wellFounded_treeNimDigraph V) p

theorem isN_def (p : TreeNimPos V) :
    p.IsN = (treeNimDigraph V).IsNPosition (wellFounded_treeNimDigraph V) p := by rfl

/-- Because every Forest Nim move from a Tree Nim position remains a Tree Nim position, `p.IsP`
in `TreeNimPos V` agrees with `p.toForestNimPos.IsP` in `ForestNimPos V`. -/
@[simp]
theorem isP_iff_toForestNimPos (p : TreeNimPos V) :
    p.IsP ↔ p.toForestNimPos.IsP := by
  induction p using (wellFounded_treeNimDigraph V).induction with
  | h p ih =>
    rw [isP_def, Digraph.isPPosition_iff, ForestNimPos.isP_iff]
    constructor
    · intro h q hpq
      obtain ⟨v, hv, m, hm, rfl⟩ := hpq
      let qTree : TreeNimPos V := ⟨p.toForestNimPos.move v m, p.isTreeNim.move hv m⟩
      have hpqTree : (treeNimDigraph V).Adj p qTree := ⟨v, hv, m, hm, rfl⟩
      exact (ih qTree hpqTree).not.mp (h qTree hpqTree)
    · intro h q hpq
      exact (ih q hpq).not.mpr (h q.toForestNimPos hpq)

@[simp]
theorem isN_iff_toForestNimPos (p : TreeNimPos V) :
    p.IsN ↔ p.toForestNimPos.IsN := by
  rw [isN_def, Digraph.isNPosition_iff_not_isPPosition, ForestNimPos.isN_iff_not_isP]
  exact (isP_iff_toForestNimPos p).not

theorem isN_iff_not_isP (p : TreeNimPos V) : p.IsN ↔ ¬ p.IsP := by
  rw [isN_def, isP_def, Digraph.isNPosition_iff_not_isPPosition]

end TreeNimPos

end Papers.arxiv_2401_07943
