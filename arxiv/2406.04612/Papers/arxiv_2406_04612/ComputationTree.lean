module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Siqing Li, Xin Cao, Won-Yong
   Shin, "Faithful and Accurate Self-Attention Attribution for Message Passing Neural Networks
   via the Computation Tree Viewpoint", arXiv:2406.04612 (v2), https://arxiv.org/abs/2406.04612.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.Combinatorics.Digraph.WalkCounting

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Computation Trees for Message-Passing Graph Attention Networks

This module formalizes the message-passing digraph and height-$L$ computation-tree constructions of
Section 3 of Yong-Min Shin, Siqing Li, Xin Cao, and Won-Yong Shin, *"Faithful and Accurate
Self-Attention Attribution for Message Passing Neural Networks via the Computation Tree Viewpoint"*
(`arXiv:2406.04612v2`):

1. **Self-looped GAT message-passing digraph (`gatDigraph`)**: maps an undirected `SimpleGraph V`
   to `G.toDigraph ⊔ Digraph.diagDigraph V`, capturing undirected edge symmetry together with
   mandatory self-loops in graph attention layers.
2. **Height-$L$ computation tree (`CompTreeNode`, `computationTree`)**: constructs the computation
   tree of height $L$ rooted at target vertex $v$ as a canonical `Digraph (CompTreeNode D L v)` and
   proves that it forms a `Digraph.IsStrictRootedInTree` of depth at most $L$ whose depth-$d$
   nodes have children at depth $d + 1$ in bijection with incoming graph neighbors directed towards
   the root $v$, together with hop-distance lower bounds on tree-node depths and the canonical
   correspondence (`CompTreeNode.graphWalkToRoot`, `CompTreeNode.ofGraphWalk`) with directed walks
   to $v$ of length at most $L$.

## Main declarations

- `Papers.arxiv_2406_04612.gatDigraph`
- `Papers.arxiv_2406_04612.gatDigraph_adj_self`
- `Papers.arxiv_2406_04612.isSymmetric_gatDigraph`
- `Papers.arxiv_2406_04612.CompTreeNode`
- `Papers.arxiv_2406_04612.compTreeRoot`
- `Papers.arxiv_2406_04612.computationTree`
- `Papers.arxiv_2406_04612.isStrictRootedInTree_computationTree`
- `Papers.arxiv_2406_04612.inTreeDepth_computationTree`
- `Papers.arxiv_2406_04612.depth_eq_succ_of_computationTree_adj`
- `Papers.arxiv_2406_04612.computationTree_childrenEquiv`
- `Papers.arxiv_2406_04612.not_exists_gatCompTreeNode_depth_lt_edist`
- `Papers.arxiv_2406_04612.not_exists_gatCompTreeNode_depth_lt_dist`
- `Papers.arxiv_2406_04612.walkEdges`
- `Papers.arxiv_2406_04612.CompTreeNode.ofGraphWalk`

## Source correspondence

- `main.tex` (`arXiv:2406.04612v2`):
  - Section 3.1 (`main.tex:227-228`) and Observation (O3) (`main.tex:275`): `gatDigraph`,
    `gatDigraph_adj`, `gatDigraph_adj_self`, `isSymmetric_gatDigraph`.
  - Observation (O2) (`main.tex:274`): `not_exists_compTreeNode_depth_lt_of_walk_lower_bound`,
    `reachable_of_compTreeNode`, `not_exists_gatCompTreeNode_depth_lt_edist`,
    `not_exists_gatCompTreeNode_depth_lt_dist`.
  - Definition 3.1 (`\label{definition:computationgraph}`, `main.tex:290-292`): `CompTreeNode`,
    `compTreeRoot`, `computationTree`, `isStrictRootedInTree_computationTree`,
    `inTreeDepth_computationTree`, `inTreeDepth_computationTree_le`,
    `depth_eq_succ_of_computationTree_adj`, `computationTree_childrenEquiv`,
    `CompTreeNode.graphWalkToRoot`, `CompTreeNode.ofGraphWalk`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04612

open Finset Function

/-! ### Self-Looped GAT Message-Passing Digraph -/

section GatDigraph

variable {V : Type*}

/-- The message-passing directed graph associated to an undirected graph `G : SimpleGraph V` in a
graph attention network, adjoining all self-loops (`Digraph.diagDigraph V`) to the symmetric
digraph `G.toDigraph`. -/
def gatDigraph (G : SimpleGraph V) : Digraph V :=
  G.toDigraph ⊔ Digraph.diagDigraph V

lemma gatDigraph_def (G : SimpleGraph V) :
    gatDigraph G = G.toDigraph ⊔ Digraph.diagDigraph V := by
  rfl

@[simp]
theorem gatDigraph_adj (G : SimpleGraph V) (u v : V) :
    (gatDigraph G).Adj u v ↔ G.Adj u v ∨ u = v := by
  rfl

/-- Every vertex has a self-loop in `gatDigraph G`, formalizing the standing self-attention
self-loop property of graph attention layers. -/
theorem gatDigraph_adj_self (G : SimpleGraph V) (v : V) :
    (gatDigraph G).Adj v v :=
  Or.inr rfl

/-- The message-passing digraph of an undirected `SimpleGraph V` is symmetric: directed edge
`(i, j)` belongs to `gatDigraph G` if and only if `(j, i)` does. -/
theorem isSymmetric_gatDigraph (G : SimpleGraph V) :
    (gatDigraph G).IsSymmetric := by
  intro u w huw
  rcases huw with h | rfl
  · exact Or.inl h.symm
  · exact Or.inr rfl

end GatDigraph

/-! ### Height-`L` Computation Tree as a Strict Rooted In-Tree -/

section ComputationTree

variable {V : Type*}

/-- A node in the height-`L` computation tree of `D : Digraph V` rooted at target vertex `v`,
consisting of its underlying graph vertex label `vertex : V` together with the branch path from the
root `v` in `D.reverse` of length at most `L`. -/
structure CompTreeNode (D : Digraph V) (L : ℕ) (v : V) where
  /-- Underlying graph vertex labeling this computation-tree node. -/
  vertex : V
  /-- Branch path from `v` to `vertex` in `D.reverse`, recording the sequence of ancestors towards
  the root `v`. -/
  branch : TauCeti.ArrowWalk D.reverse.AdjHom v vertex
  /-- Height bound ensuring the node sits at depth at most `L` from the root. -/
  depth_le : branch.length ≤ L

/-- Two computation-tree nodes are equal iff their sigma pairs `(vertex, branch)` coincide. -/
theorem CompTreeNode.ext_sigma {D : Digraph V} {L : ℕ} {v : V}
    {x y : CompTreeNode D L v}
    (h : (⟨x.vertex, x.branch⟩ : Σ u : V, TauCeti.ArrowWalk D.reverse.AdjHom v u) =
      ⟨y.vertex, y.branch⟩) : x = y := by
  cases x with
  | mk vx bx hx =>
    cases y with
    | mk vy by_ hy =>
      cases h
      rfl

/-- Depth of a computation-tree node from the root `v`. -/
abbrev CompTreeNode.depth {D : Digraph V} {L : ℕ} {v : V} (x : CompTreeNode D L v) : ℕ :=
  x.branch.length

/-- Every node in `CompTreeNode D L v` has depth at most `L`. -/
theorem CompTreeNode.depth_le_height {D : Digraph V} {L : ℕ} {v : V} (x : CompTreeNode D L v) :
    x.depth ≤ L :=
  x.depth_le

/-- The root node (at depth `0`, labeled by target vertex `v`) of the height-`L` computation tree
of `D`. -/
@[expose] def compTreeRoot (D : Digraph V) (L : ℕ) (v : V) : CompTreeNode D L v where
  vertex := v
  branch := TauCeti.ArrowWalk.nil v
  depth_le := Nat.zero_le L

@[simp]
theorem compTreeRoot_vertex (D : Digraph V) (L : ℕ) (v : V) :
    (compTreeRoot D L v).vertex = v := by
  rfl

@[simp]
theorem compTreeRoot_depth (D : Digraph V) (L : ℕ) (v : V) :
    (compTreeRoot D L v).depth = 0 := by
  rfl

/-- Given a computation-tree node `p` of depth `p.depth + 1 ≤ L` and an incoming graph edge
`D.Adj u p.vertex`, constructs the child node at depth `p.depth + 1` labeled by `u`. -/
@[expose] def CompTreeNode.child {D : Digraph V} {L : ℕ} {v : V} (p : CompTreeNode D L v) {u : V}
    (h : D.Adj u p.vertex) (hL : p.depth + 1 ≤ L) : CompTreeNode D L v where
  vertex := u
  branch := TauCeti.ArrowWalk.cons p.branch ⟨(D.reverse_adj p.vertex u).mpr h⟩
  depth_le := hL

@[simp]
theorem CompTreeNode.child_vertex {D : Digraph V} {L : ℕ} {v : V} (p : CompTreeNode D L v)
    {u : V} (h : D.Adj u p.vertex) (hL : p.depth + 1 ≤ L) :
    (p.child h hL).vertex = u := by
  rfl

@[simp]
theorem CompTreeNode.child_depth {D : Digraph V} {L : ℕ} {v : V} (p : CompTreeNode D L v)
    {u : V} (h : D.Adj u p.vertex) (hL : p.depth + 1 ≤ L) :
    (p.child h hL).depth = p.depth + 1 := by
  rfl

/-- Parent node of `x` in the computation tree (mapping the root to itself). -/
def CompTreeNode.parent {D : Digraph V} {L : ℕ} {v : V} (x : CompTreeNode D L v) :
    CompTreeNode D L v :=
  (@Quiver.Path.rec V ⟨D.reverse.AdjHom⟩ v
    (fun _ br ↦ TauCeti.ArrowWalk.length br ≤ L → CompTreeNode D L v)
    (fun _ ↦ compTreeRoot D L v)
    (fun {b _} q _ _ hle ↦
      have hq : TauCeti.ArrowWalk.length q + 1 ≤ L := hle
      ⟨b, q, Nat.le_of_succ_le hq⟩)
    x.vertex x.branch) x.depth_le

@[simp]
theorem CompTreeNode.parent_root (D : Digraph V) (L : ℕ) (v : V) :
    (compTreeRoot D L v).parent = compTreeRoot D L v := by
  rfl

@[simp]
theorem CompTreeNode.parent_child {D : Digraph V} {L : ℕ} {v : V} (p : CompTreeNode D L v)
    {u : V} (h : D.Adj u p.vertex) (hL : p.depth + 1 ≤ L) :
    (p.child h hL).parent = p := by
  rcases p with ⟨vp, bp, hp⟩
  rfl

/-- A computation-tree node equals `compTreeRoot D L v` if and only if its depth is `0`. -/
theorem CompTreeNode.eq_root_iff_depth_eq_zero {D : Digraph V} {L : ℕ} {v : V}
    {x : CompTreeNode D L v} :
    x = compTreeRoot D L v ↔ x.depth = 0 := by
  refine ⟨fun h ↦ h ▸ compTreeRoot_depth D L v, fun h ↦ ?_⟩
  rcases x with ⟨u, br, hle⟩
  cases br with
  | nil => rfl
  | cons q e => exact absurd h (Nat.succ_ne_zero _)

/-- Helper identifying any non-root constructor `⟨w, cons q e, hle⟩` as `CompTreeNode.child`. -/
private theorem eq_child_of_cons {D : Digraph V} {L : ℕ} {v b w : V}
    (q : TauCeti.ArrowWalk D.reverse.AdjHom v b) (e : D.reverse.AdjHom b w)
    (hle : (TauCeti.ArrowWalk.cons q e).length ≤ L)
    (hq : q.length + 1 ≤ L) :
    (⟨w, TauCeti.ArrowWalk.cons q e, hle⟩ : CompTreeNode D L v) =
      (⟨b, q, Nat.le_of_succ_le hq⟩ : CompTreeNode D L v).child
        ((D.reverse_adj b w).mp e.down) hq := by
  apply CompTreeNode.ext_sigma
  simp only [CompTreeNode.child]

/-- Every non-root computation-tree node has strictly greater depth than its parent. -/
theorem CompTreeNode.parent_depth_lt {D : Digraph V} {L : ℕ} {v : V}
    {x : CompTreeNode D L v} (hx : x ≠ compTreeRoot D L v) :
    x.parent.depth < x.depth := by
  rcases x with ⟨u, br, hle⟩
  cases br with
  | nil => exact absurd rfl hx
  | @cons b _ q e =>
    have hq : TauCeti.ArrowWalk.length q + 1 ≤ L := hle
    have hchild := eq_child_of_cons (L := L) q e hle hq
    change (⟨u, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ :
        CompTreeNode D L v).parent.depth <
      (⟨u, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ :
        CompTreeNode D L v).depth
    rw [hchild, CompTreeNode.parent_child, CompTreeNode.child_depth]
    exact Nat.lt_succ_self _

/-- The height-`L` computation tree of `D : Digraph V` rooted at target vertex `v`, realized as a
directed graph whose edges point from each depth-`(d + 1)` neighbor node `p.child h hL` towards its
depth-`d` parent `p`. -/
def computationTree (D : Digraph V) (L : ℕ) (v : V) : Digraph (CompTreeNode D L v) where
  Adj c p := ∃ (u : V) (h : D.Adj u p.vertex) (hL : p.depth + 1 ≤ L), c = p.child h hL

lemma computationTree_adj_def (D : Digraph V) (L : ℕ) (v : V)
    (c p : CompTreeNode D L v) :
    (computationTree D L v).Adj c p =
      ∃ (u : V) (h : D.Adj u p.vertex) (hL : p.depth + 1 ≤ L), c = p.child h hL := by
  rfl

/-- Adjacency in `computationTree D L v` is characterized by the parent map away from the root. -/
theorem computationTree_adj_iff_parent {D : Digraph V} {L : ℕ} {v : V}
    (c p : CompTreeNode D L v) :
    (computationTree D L v).Adj c p ↔ c ≠ compTreeRoot D L v ∧ c.parent = p := by
  constructor
  · rintro ⟨u, h, hL, rfl⟩
    refine ⟨?_, CompTreeNode.parent_child p h hL⟩
    intro hroot
    have hd : (p.child h hL).depth = 0 := by rw [hroot, compTreeRoot_depth]
    rw [CompTreeNode.child_depth] at hd
    exact Nat.succ_ne_zero p.depth hd
  · rintro ⟨hne, rfl⟩
    rcases c with ⟨u, br, hle⟩
    cases br with
    | nil => exact absurd rfl hne
    | @cons b _ q e =>
      have hq : TauCeti.ArrowWalk.length q + 1 ≤ L := hle
      have hchild := eq_child_of_cons (L := L) q e hle hq
      change (computationTree D L v).Adj
        ⟨u, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩
        (⟨u, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ : CompTreeNode D L v).parent
      rw [hchild, CompTreeNode.parent_child]
      exact ⟨u, (D.reverse_adj b u).mp e.down, hq, rfl⟩

/-- The computation tree `computationTree D L v` is a strict rooted in-tree (`IsStrictRootedInTree`)
with root `compTreeRoot D L v`. -/
theorem isStrictRootedInTree_computationTree (D : Digraph V) (L : ℕ) (v : V) :
    (computationTree D L v).IsStrictRootedInTree (compTreeRoot D L v) :=
  Digraph.isStrictRootedInTree_of_parentMap
    (computationTree D L v) (compTreeRoot D L v) CompTreeNode.parent CompTreeNode.depth
    computationTree_adj_iff_parent fun _ hu ↦ CompTreeNode.parent_depth_lt hu

/-- The in-tree depth of any node `x` in `computationTree D L v` equals `x.depth`. -/
@[simp]
theorem inTreeDepth_computationTree (D : Digraph V) (L : ℕ) (v : V)
    (x : CompTreeNode D L v) :
    (computationTree D L v).inTreeDepth (compTreeRoot D L v) x = x.depth := by
  rcases x with ⟨u, br, hle⟩
  induction br with
  | nil => exact Digraph.inTreeDepth_root (computationTree D L v) (compTreeRoot D L v)
  | @cons b w q e ih =>
    have hq : TauCeti.ArrowWalk.length q + 1 ≤ L := hle
    have hadj : D.Adj w b := (D.reverse_adj b w).mp e.down
    have hchild := eq_child_of_cons (L := L) q e hle hq
    change (computationTree D L v).inTreeDepth (compTreeRoot D L v)
      ⟨w, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ =
      (TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e).length
    rw [hchild]
    have htreeAdj :
        (computationTree D L v).Adj
          ((⟨b, q, Nat.le_of_succ_le hq⟩ : CompTreeNode D L v).child hadj hq)
          ⟨b, q, Nat.le_of_succ_le hq⟩ := ⟨w, hadj, hq, rfl⟩
    rw [(isStrictRootedInTree_computationTree D L v).inTreeDepth_eq_succ_of_adj htreeAdj]
    exact congrArg (· + 1) (ih (Nat.le_of_succ_le hq))

/-- Every node in `computationTree D L v` has in-tree depth at most `L` (height bound `L`). -/
theorem inTreeDepth_computationTree_le (D : Digraph V) (L : ℕ) (v : V)
    (x : CompTreeNode D L v) :
    (computationTree D L v).inTreeDepth (compTreeRoot D L v) x ≤ L := by
  rw [inTreeDepth_computationTree]
  exact x.depth_le

/-- Every directed edge `(c, p)` in `computationTree D L v` connects a child `c` at depth
`p.depth + 1` towards its parent `p` at depth `p.depth`. -/
theorem depth_eq_succ_of_computationTree_adj {D : Digraph V} {L : ℕ} {v : V}
    {c p : CompTreeNode D L v} (hadj : (computationTree D L v).Adj c p) :
    c.depth = p.depth + 1 := by
  have h := (isStrictRootedInTree_computationTree D L v).inTreeDepth_eq_succ_of_adj hadj
  simpa only [inTreeDepth_computationTree] using h

/-- For any computation-tree node `p` at depth `p.depth < L`, its children in
`computationTree D L v` sit at depth `p.depth + 1` with edges directed towards `p` (and hence
towards `v`) and correspond bijectively to incoming graph neighbors `{u : V // D.Adj u p.vertex}`.
-/
def computationTree_childrenEquiv {D : Digraph V} {L : ℕ} {v : V}
    (p : CompTreeNode D L v) (hp : p.depth < L) :
    (computationTree D L v).childrenSet p ≃ {u : V // D.Adj u p.vertex} where
  toFun c := ⟨c.1.vertex, by
    rcases (Digraph.mem_childrenSet_iff.mp c.2) with ⟨u, h, hL, hc⟩
    rw [hc, CompTreeNode.child_vertex]
    exact h⟩
  invFun u := ⟨p.child u.2 hp, Digraph.mem_childrenSet_iff.mpr ⟨u.1, u.2, hp, rfl⟩⟩
  left_inv c := by
    rcases c with ⟨c, hc⟩
    rcases (Digraph.mem_childrenSet_iff.mp hc) with ⟨u, h, hL, rfl⟩
    rfl
  right_inv u := by
    rcases u with ⟨u, hu⟩
    rfl

@[simp]
theorem computationTree_childrenEquiv_apply_coe {D : Digraph V} {L : ℕ} {v : V}
    (p : CompTreeNode D L v) (hp : p.depth < L)
    (c : (computationTree D L v).childrenSet p) :
    ((computationTree_childrenEquiv p hp c : {u : V // D.Adj u p.vertex}) : V) = c.1.vertex := by
  rfl

@[simp]
theorem computationTree_childrenEquiv_symm_apply_coe {D : Digraph V} {L : ℕ} {v : V}
    (p : CompTreeNode D L v) (hp : p.depth < L)
    (u : {u : V // D.Adj u p.vertex}) :
    ((computationTree_childrenEquiv p hp).symm u : CompTreeNode D L v) = p.child u.2 hp := by
  rfl

/-- Auxiliary recursion converting a reverse branch walk from `v` to `u` into a forward walk in `D`
from `u` to `v`. -/
private def branchToGraphWalk {D : Digraph V} {v u : V}
    (br : TauCeti.ArrowWalk D.reverse.AdjHom v u) : TauCeti.ArrowWalk D.AdjHom u v :=
  @Quiver.Path.rec V ⟨D.reverse.AdjHom⟩ v
    (fun w _ ↦ TauCeti.ArrowWalk D.AdjHom w v)
    (TauCeti.ArrowWalk.nil v)
    (fun {b c} _ e ih ↦
      TauCeti.ArrowWalk.comp
        (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil c) ⟨(D.reverse_adj b c).mp e.down⟩)
        ih)
    u br

private theorem branchToGraphWalk_nil {D : Digraph V} (v : V) :
    branchToGraphWalk (D := D) (TauCeti.ArrowWalk.nil v) = TauCeti.ArrowWalk.nil v :=
  rfl

private theorem branchToGraphWalk_cons {D : Digraph V} {v b c : V}
    (q : TauCeti.ArrowWalk D.reverse.AdjHom v b) (e : D.reverse.AdjHom b c) :
    branchToGraphWalk (D := D) (TauCeti.ArrowWalk.cons q e) =
      TauCeti.ArrowWalk.comp
        (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil c) ⟨(D.reverse_adj b c).mp e.down⟩)
        (branchToGraphWalk q) :=
  rfl

/-- Canonical directed walk in `D` from `x.vertex` to the root `v` of length `x.depth`. -/
def CompTreeNode.graphWalkToRoot {D : Digraph V} {L : ℕ} {v : V}
    (x : CompTreeNode D L v) : TauCeti.ArrowWalk D.AdjHom x.vertex v :=
  branchToGraphWalk x.branch

private theorem length_branchToGraphWalk {D : Digraph V} {v u : V}
    (br : TauCeti.ArrowWalk D.reverse.AdjHom v u) :
    (branchToGraphWalk br).length = br.length := by
  induction br with
  | nil => rfl
  | @cons b c q e ih =>
    let step : TauCeti.ArrowWalk D.AdjHom c b :=
      TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil c) ⟨(D.reverse_adj b c).mp e.down⟩
    have hlen := @Quiver.Path.length_comp V ⟨D.AdjHom⟩ c b step v (branchToGraphWalk q)
    have hstep : TauCeti.ArrowWalk.length step = 1 := rfl
    change TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.comp step (branchToGraphWalk q)) =
      TauCeti.ArrowWalk.length q + 1
    change TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.comp step (branchToGraphWalk q)) =
      TauCeti.ArrowWalk.length step + TauCeti.ArrowWalk.length (branchToGraphWalk q) at hlen
    rw [hlen, hstep, ih]
    omega

@[simp]
theorem CompTreeNode.length_graphWalkToRoot {D : Digraph V} {L : ℕ} {v : V}
    (x : CompTreeNode D L v) :
    x.graphWalkToRoot.length = x.depth :=
  length_branchToGraphWalk x.branch

/-- If every directed walk in `D` from `u` to `v` has length at least `k`, then `u` cannot appear
at any depth `k' < k` in `computationTree D L v`. -/
theorem not_exists_compTreeNode_depth_lt_of_walk_lower_bound
    {D : Digraph V} {L : ℕ} {v u : V} {k : ℕ}
    (hdist : ∀ p : TauCeti.ArrowWalk D.AdjHom u v, k ≤ p.length) :
    ¬ ∃ x : CompTreeNode D L v, x.vertex = u ∧ x.depth < k := by
  rintro ⟨x, rfl, hlt⟩
  exact Nat.not_lt_of_ge (hdist x.graphWalkToRoot)
    (x.length_graphWalkToRoot.symm ▸ hlt)

/-- Erasing self-loops from a directed walk in `gatDigraph G` yields an undirected walk in `G`
of at most the same length. -/
private theorem exists_simpleWalk_length_le {G : SimpleGraph V} {u v : V}
    (p : TauCeti.ArrowWalk (gatDigraph G).AdjHom u v) :
    ∃ w : G.Walk u v, w.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, Nat.zero_le 0⟩
  | @cons b c q e ih =>
    obtain ⟨w, hw⟩ := ih
    rcases (e.down : G.Adj b c ∨ b = c) with hadj | rfl
    · refine ⟨w.append (.cons hadj .nil), ?_⟩
      simp only [SimpleGraph.Walk.length_append]
      exact Nat.succ_le_succ hw
    · exact ⟨w, Nat.le_succ_of_le hw⟩

/-- Every node `x` appearing in `CompTreeNode (gatDigraph G) L v` is reachable from `v` in `G`. -/
theorem reachable_of_compTreeNode {G : SimpleGraph V} {L : ℕ} {v : V}
    (x : CompTreeNode (gatDigraph G) L v) :
    G.Reachable x.vertex v := by
  obtain ⟨w, -⟩ := exists_simpleWalk_length_le x.graphWalkToRoot
  exact w.reachable

/-- Any vertex `u` at extended shortest-path distance `G.edist u v` (`⊤` when `u` and `v` are in
different connected components) from target vertex `v` in `G` does not appear at any depth
`(x.depth : ℕ∞) < G.edist u v` in `computationTree (gatDigraph G) L v`. -/
theorem not_exists_gatCompTreeNode_depth_lt_edist
    {G : SimpleGraph V} {L : ℕ} (u v : V) :
    ¬ ∃ x : CompTreeNode (gatDigraph G) L v, x.vertex = u ∧ (x.depth : ℕ∞) < G.edist u v := by
  rintro ⟨x, rfl, hlt⟩
  obtain ⟨w, hw⟩ := exists_simpleWalk_length_le x.graphWalkToRoot
  rw [← x.length_graphWalkToRoot] at hlt
  have hle : G.edist x.vertex v ≤ (x.graphWalkToRoot.length : ℕ∞) :=
    (SimpleGraph.edist_le w).trans (Nat.cast_le.mpr hw)
  exact not_lt_of_ge hle hlt

/-- Any vertex `u` at shortest-path hop distance `G.dist u v` from target vertex `v` in `G` does
not appear at any depth `k' < G.dist u v` in `computationTree (gatDigraph G) L v` (and when
`¬ G.Reachable u v`, `reachable_of_compTreeNode` excludes `u` at every depth). -/
theorem not_exists_gatCompTreeNode_depth_lt_dist
    {G : SimpleGraph V} {L : ℕ} (u v : V) :
    ¬ ∃ x : CompTreeNode (gatDigraph G) L v, x.vertex = u ∧ x.depth < G.dist u v := by
  apply not_exists_compTreeNode_depth_lt_of_walk_lower_bound
  intro p
  obtain ⟨w, hw⟩ := exists_simpleWalk_length_le p
  exact (SimpleGraph.dist_le w).trans hw

/-- Decidable equality on `CompTreeNode D L v` when `V` has decidable equality. -/
instance instDecidableEqCompTreeNode [DecidableEq V] (D : Digraph V) (L : ℕ) (v : V) :
    DecidableEq (CompTreeNode D L v) := fun x y ↦
  if h : x.vertex = y.vertex ∧ x.branch.vertices = y.branch.vertices then
    isTrue (by
      rcases x with ⟨vx, bx, hx⟩
      rcases y with ⟨vy, by_, hy⟩
      rcases h with ⟨h1, h2⟩
      dsimp at h1 h2
      subst h1
      cases TauCeti.ArrowWalk.vertices_injective h2
      rfl)
  else
    isFalse fun hxy ↦ h (by subst hxy; exact ⟨rfl, rfl⟩)

/-- Finite type instance on `CompTreeNode D L v` when `V` is finite. -/
noncomputable instance instFintypeCompTreeNode [Fintype V] (D : Digraph V) (L : ℕ) (v : V) :
    Fintype (CompTreeNode D L v) := by
  classical
  refine
    { elems := (Finset.Iic L).attach.biUnion fun d ↦
        (Finset.univ : Finset V).biUnion fun u ↦
          ((D.reverse.finsetWalkLength d.1 v u).attach).map
            ⟨fun br ↦ ⟨u, br.1, (Digraph.mem_finsetWalkLength_iff.mp br.2).le.trans
              (Finset.mem_Iic.mp d.2)⟩, by
              intro a b hab
              ext
              have hv := congrArg (fun x : CompTreeNode D L v ↦
                (⟨x.vertex, x.branch⟩ : Σ w : V, TauCeti.ArrowWalk D.reverse.AdjHom v w)) hab
              exact eq_of_heq (Sigma.mk.inj_iff.mp hv).2⟩
      complete := fun x ↦ ?_ }
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ, Finset.mem_map,
    Subtype.exists]
  refine ⟨x.depth, Finset.mem_Iic.mpr x.depth_le, x.vertex, x.branch, ?_, ?_⟩
  · exact Digraph.mem_finsetWalkLength_iff.mpr rfl
  · rcases x with ⟨_, _, _⟩
    rfl

end ComputationTree

/-! ### Directed Walk Edge Sequences and Tree-Walk Lifting -/

section WalkCorrespondence

variable {V : Type*}

/-- Sequence of directed graph edges `(u, w)` traversed along a directed walk in `D`. -/
def walkEdges {D : Digraph V} {u w : V}
    (q : TauCeti.ArrowWalk D.AdjHom u w) : List (V × V) :=
  q.arrows.map fun a ↦ (a.1, a.2.1)

@[simp]
theorem walkEdges_nil {D : Digraph V} (u : V) :
    walkEdges (TauCeti.ArrowWalk.nil (Q := D.AdjHom) u) = [] := by
  simp [walkEdges, TauCeti.ArrowWalk.arrows_nil]

@[simp]
theorem walkEdges_cons {D : Digraph V} {u b w : V}
    (q : TauCeti.ArrowWalk D.AdjHom u b) (e : D.AdjHom b w) :
    walkEdges (TauCeti.ArrowWalk.cons q e) = walkEdges q ++ [(b, w)] := by
  simp [walkEdges, TauCeti.ArrowWalk.arrows_cons]

@[simp]
theorem walkEdges_comp {D : Digraph V} {u b w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u b) (q : TauCeti.ArrowWalk D.AdjHom b w) :
    walkEdges (TauCeti.ArrowWalk.comp p q) = walkEdges p ++ walkEdges q := by
  simp [walkEdges, TauCeti.ArrowWalk.arrows_comp]

@[simp]
theorem length_walkEdges {D : Digraph V} {u w : V}
    (q : TauCeti.ArrowWalk D.AdjHom u w) :
    (walkEdges q).length = q.length := by
  simp [walkEdges, TauCeti.ArrowWalk.length_arrows]

/-- Two directed walks in `D` with fixed endpoints are equal iff their edge lists `walkEdges`
coincide. -/
theorem walkEdges_injective {D : Digraph V} {u w : V} :
    Function.Injective (walkEdges (D := D) (u := u) (w := w)) := by
  intro p q hpq
  apply TauCeti.ArrowWalk.vertices_injective
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p,
    TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows q]
  have h2 := congrArg (List.map Prod.snd) hpq
  simp only [walkEdges, List.map_map] at h2
  exact congrArg (u :: ·) h2

@[simp]
theorem CompTreeNode.walkEdges_graphWalkToRoot_root (D : Digraph V) (L : ℕ) (v : V) :
    walkEdges (compTreeRoot D L v).graphWalkToRoot = [] := by
  change walkEdges (TauCeti.ArrowWalk.nil (Q := D.AdjHom) v) = []
  exact walkEdges_nil v

@[simp]
theorem CompTreeNode.walkEdges_graphWalkToRoot_child {D : Digraph V} {L : ℕ} {v : V}
    (p : CompTreeNode D L v) {u : V} (h : D.Adj u p.vertex) (hL : p.depth + 1 ≤ L) :
    walkEdges (p.child h hL).graphWalkToRoot =
      (u, p.vertex) :: walkEdges p.graphWalkToRoot := by
  rcases p with ⟨vp, bp, hp⟩
  change walkEdges
    (TauCeti.ArrowWalk.comp
      (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (Q := D.AdjHom) u) ⟨h⟩)
      (branchToGraphWalk bp)) =
    (u, vp) :: walkEdges (branchToGraphWalk bp)
  rw [walkEdges_comp, walkEdges_cons, walkEdges_nil]
  rfl

/-- Reverses a directed walk in `D` from `u` to `v` into a branch walk in `D.reverse` from `v`
to `u`. -/
private def reverseWalkToBranch {D : Digraph V} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) : TauCeti.ArrowWalk D.reverse.AdjHom v u :=
  @Quiver.Path.rec V ⟨D.AdjHom⟩ u
    (fun w _ ↦ TauCeti.ArrowWalk D.reverse.AdjHom w u)
    (TauCeti.ArrowWalk.nil u)
    (fun {b c} _ e ih ↦
      TauCeti.ArrowWalk.comp
        (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil c) ⟨(D.reverse_adj c b).mpr e.down⟩)
        ih)
    v q

private theorem length_reverseWalkToBranch {D : Digraph V} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) :
    (reverseWalkToBranch q).length = q.length := by
  induction q with
  | nil => rfl
  | @cons b c q' e ih =>
    let step : TauCeti.ArrowWalk D.reverse.AdjHom c b :=
      TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil c) ⟨(D.reverse_adj c b).mpr e.down⟩
    have hlen := @Quiver.Path.length_comp V ⟨D.reverse.AdjHom⟩ c b step u (reverseWalkToBranch q')
    have hstep : TauCeti.ArrowWalk.length step = 1 := rfl
    change TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.comp step (reverseWalkToBranch q')) =
      TauCeti.ArrowWalk.length q' + 1
    change TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.comp step (reverseWalkToBranch q')) =
      TauCeti.ArrowWalk.length step + TauCeti.ArrowWalk.length (reverseWalkToBranch q') at hlen
    rw [hlen, hstep, ih]
    omega

private theorem branchToGraphWalk_comp {D : Digraph V} {a b c : V}
    (p : TauCeti.ArrowWalk D.reverse.AdjHom a b)
    (q : TauCeti.ArrowWalk D.reverse.AdjHom b c) :
    walkEdges (branchToGraphWalk (D := D) (TauCeti.ArrowWalk.comp p q)) =
      walkEdges (branchToGraphWalk (D := D) q) ++
        walkEdges (branchToGraphWalk (D := D) p) := by
  induction q with
  | nil =>
    change walkEdges (branchToGraphWalk p) =
      walkEdges (TauCeti.ArrowWalk.nil b) ++ walkEdges (branchToGraphWalk p)
    rw [walkEdges_nil, List.nil_append]
  | @cons x y q' e ih =>
    have hcomp : TauCeti.ArrowWalk.comp p (TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q' e) =
      TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) (TauCeti.ArrowWalk.comp p q') e := rfl
    change walkEdges
      (branchToGraphWalk
        (TauCeti.ArrowWalk.comp p (TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q' e))) =
      walkEdges (branchToGraphWalk (TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q' e)) ++
        walkEdges (branchToGraphWalk p)
    rw [hcomp, branchToGraphWalk_cons, branchToGraphWalk_cons, walkEdges_comp, walkEdges_comp, ih,
      List.append_assoc]

private theorem walkEdges_branchToGraphWalk_reverseWalkToBranch {D : Digraph V} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) :
    walkEdges (branchToGraphWalk (D := D) (reverseWalkToBranch q)) = walkEdges q := by
  induction q with
  | nil =>
    change walkEdges (TauCeti.ArrowWalk.nil u) = walkEdges (TauCeti.ArrowWalk.nil u)
    rfl
  | @cons b c q' e ih =>
    change walkEdges
      (branchToGraphWalk
        (TauCeti.ArrowWalk.comp
          (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil c) ⟨(D.reverse_adj c b).mpr e.down⟩)
          (reverseWalkToBranch q'))) =
      walkEdges (TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e)
    rw [walkEdges_cons, branchToGraphWalk_comp, ih]
    rw [show TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil c) ⟨(D.reverse_adj c b).mpr e.down⟩ =
      TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) (TauCeti.ArrowWalk.nil c)
        ⟨(D.reverse_adj c b).mpr e.down⟩ from rfl]
    rw [branchToGraphWalk_cons, branchToGraphWalk_nil, walkEdges_comp, walkEdges_cons]
    simp [walkEdges, TauCeti.ArrowWalk.arrows_nil]

/-- Lifts any directed walk `q : TauCeti.ArrowWalk D.AdjHom u v` of length at most `L` ending at
target vertex `v` to the corresponding node of `computationTree D L v`. -/
def CompTreeNode.ofGraphWalk {D : Digraph V} {L : ℕ} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) (hq : q.length ≤ L) :
    CompTreeNode D L v where
  vertex := u
  branch := reverseWalkToBranch q
  depth_le := (length_reverseWalkToBranch q).trans_le hq

@[simp]
theorem CompTreeNode.ofGraphWalk_vertex {D : Digraph V} {L : ℕ} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) (hq : q.length ≤ L) :
    (CompTreeNode.ofGraphWalk q hq).vertex = u := by
  rfl

@[simp]
theorem CompTreeNode.ofGraphWalk_depth {D : Digraph V} {L : ℕ} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) (hq : q.length ≤ L) :
    (CompTreeNode.ofGraphWalk q hq).depth = q.length := by
  exact length_reverseWalkToBranch q

@[simp]
theorem CompTreeNode.walkEdges_graphWalkToRoot_ofGraphWalk {D : Digraph V} {L : ℕ} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) (hq : q.length ≤ L) :
    walkEdges (CompTreeNode.ofGraphWalk q hq).graphWalkToRoot = walkEdges q := by
  exact walkEdges_branchToGraphWalk_reverseWalkToBranch q

end WalkCorrespondence

end Papers.arxiv_2406_04612
