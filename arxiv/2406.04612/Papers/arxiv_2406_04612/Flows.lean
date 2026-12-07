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

public import Papers.arxiv_2406_04612.ComputationTree

/-!
# Flows in Message-Passing Computation Trees

This module formalizes Definition 3.2 and the flow--walk structural
correspondence of Yong-Min Shin, Siqing Li, Xin Cao, and Won-Yong Shin, *"Faithful and Accurate
Self-Attention Attribution for Message Passing Neural Networks via the Computation Tree Viewpoint"*
(`arXiv:2406.04612v2`):

1. **Computation-tree walks and edge projections (`treeWalkEdges`, `CompTreeNode.walkToRoot`)**:
   constructs the unique directed walk from each computation-tree node `x` to `compTreeRoot D L v`
   and identifies its underlying sequence of graph edges with `walkEdges x.graphWalkToRoot`.
2. **Flows (`flowsOfLength`, `flows`)**: defines the finite set $\Lambda_v^m(e_{i,j})$ of flows of
   length $m \in [1, L]$ starting from edge $e_{i,j}$ and ending at $v$, together with the
   cumulative flow set $\Lambda_v(e_{i,j}) = \bigcup_{m=1}^L \Lambda_v^m(e_{i,j})$.
3. **Endpoint properties and Flow--Walk Correspondence**: proves $\lambda(1) = e_{i,j}$,
   $\lambda(m) = e_{*,v}$, pairwise disjointness across lengths, and the exact bijection
   `flowsOfLength_eq_map_finsetWalkLength` between $\Lambda_v^m(e_{i,j})$ and
   `D.finsetWalkLength (m - 1) j v` whenever $e_{i,j}$ is an edge of $D$.

## Main declarations

- `Papers.arxiv_2406_04612.treeWalkEdges`
- `Papers.arxiv_2406_04612.CompTreeNode.walkToRoot`
- `Papers.arxiv_2406_04612.eq_walkToRoot_of_computationTree`
- `Papers.arxiv_2406_04612.treeWalkEdges_walkToRoot_injective`
- `Papers.arxiv_2406_04612.flowsOfLength`
- `Papers.arxiv_2406_04612.flows`
- `Papers.arxiv_2406_04612.mem_flowsOfLength_iff`
- `Papers.arxiv_2406_04612.flowsOfLength_eq_map_finsetWalkLength`
- `Papers.arxiv_2406_04612.first_edge_of_mem_flowsOfLength`
- `Papers.arxiv_2406_04612.last_edge_of_mem_flowsOfLength`
- `Papers.arxiv_2406_04612.first_edge_of_mem_flows`
- `Papers.arxiv_2406_04612.last_edge_of_mem_flows`

## Source correspondence

- `main.tex` (`arXiv:2406.04612v2`):
  - Definition 3.2 (`\label{definition:flow}`, `main.tex:294-298`): `treeWalkEdges`,
    `CompTreeNode.walkToRoot`, `flowsOfLength`, `flows`, `mem_flowsOfLength_iff`,
    `first_edge_of_mem_flowsOfLength`, `last_edge_of_mem_flowsOfLength`,
    `first_edge_of_mem_flows`, `last_edge_of_mem_flows`,
    `flowsOfLength_eq_map_finsetWalkLength`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04612

open Finset Function

section Flows

variable {V : Type*}

private theorem eq_child_of_cons {D : Digraph V} {L : ℕ} {v b w : V}
    (q : TauCeti.ArrowWalk D.reverse.AdjHom v b) (e : D.reverse.AdjHom b w)
    (hle : (TauCeti.ArrowWalk.cons q e).length ≤ L)
    (hq : q.length + 1 ≤ L) :
    (⟨w, TauCeti.ArrowWalk.cons q e, hle⟩ : CompTreeNode D L v) =
      (⟨b, q, Nat.le_of_succ_le hq⟩ : CompTreeNode D L v).child
        ((D.reverse_adj b w).mp e.down) hq :=
  CompTreeNode.ext_sigma rfl

/-- Sequence of underlying graph edges `(c.vertex, p.vertex)` sequentially traversed along a
directed walk in `computationTree D L v`. -/
def treeWalkEdges {D : Digraph V} {L : ℕ} {v : V} {x y : CompTreeNode D L v}
    (P : TauCeti.ArrowWalk (computationTree D L v).AdjHom x y) : List (V × V) :=
  P.arrows.map fun a ↦ (a.1.vertex, a.2.1.vertex)

@[simp]
theorem treeWalkEdges_nil {D : Digraph V} {L : ℕ} {v : V} (x : CompTreeNode D L v) :
    treeWalkEdges (TauCeti.ArrowWalk.nil (Q := (computationTree D L v).AdjHom) x) = [] := by
  simp [treeWalkEdges, TauCeti.ArrowWalk.arrows_nil]

@[simp]
theorem treeWalkEdges_comp {D : Digraph V} {L : ℕ} {v : V} {x y z : CompTreeNode D L v}
    (P : TauCeti.ArrowWalk (computationTree D L v).AdjHom x y)
    (Q : TauCeti.ArrowWalk (computationTree D L v).AdjHom y z) :
    treeWalkEdges (TauCeti.ArrowWalk.comp P Q) = treeWalkEdges P ++ treeWalkEdges Q := by
  simp [treeWalkEdges, TauCeti.ArrowWalk.arrows_comp]

@[simp]
theorem length_treeWalkEdges {D : Digraph V} {L : ℕ} {v : V} {x y : CompTreeNode D L v}
    (P : TauCeti.ArrowWalk (computationTree D L v).AdjHom x y) :
    (treeWalkEdges P).length = P.length := by
  simp [treeWalkEdges, TauCeti.ArrowWalk.length_arrows]

private def branchWalkToRoot {D : Digraph V} {L : ℕ} {v u : V}
    (br : TauCeti.ArrowWalk D.reverse.AdjHom v u)
    (hle : br.length ≤ L) :
    TauCeti.ArrowWalk (computationTree D L v).AdjHom ⟨u, br, hle⟩ (compTreeRoot D L v) :=
  (@Quiver.Path.rec V ⟨D.reverse.AdjHom⟩ v
    (fun w q ↦ (hq : TauCeti.ArrowWalk.length q ≤ L) →
      TauCeti.ArrowWalk (computationTree D L v).AdjHom ⟨w, q, hq⟩ (compTreeRoot D L v))
    (fun h0 ↦
      have hroot : (⟨v, TauCeti.ArrowWalk.nil v, h0⟩ : CompTreeNode D L v) =
          compTreeRoot D L v := rfl
      hroot ▸ TauCeti.ArrowWalk.nil (compTreeRoot D L v))
    (fun {b w} q e ih hq ↦
      have hq' : TauCeti.ArrowWalk.length q + 1 ≤ L := hq
      let hadj : D.Adj w b := (D.reverse_adj b w).mp e.down
      have hchild := eq_child_of_cons (L := L) q e hq hq'
      let c : CompTreeNode D L v := ⟨w, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hq⟩
      let p : CompTreeNode D L v := ⟨b, q, Nat.le_of_succ_le hq'⟩
      have hadjTree : (computationTree D L v).Adj c p := by
        rw [computationTree_adj_def]
        exact ⟨w, hadj, hq', hchild⟩
      TauCeti.ArrowWalk.comp
        (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil c) ⟨hadjTree⟩)
        (ih (Nat.le_of_succ_le hq')))
    u br) hle

/-- Unique directed walk in `computationTree D L v` from any node `x` to `compTreeRoot D L v`. -/
def CompTreeNode.walkToRoot {D : Digraph V} {L : ℕ} {v : V}
    (x : CompTreeNode D L v) :
    TauCeti.ArrowWalk (computationTree D L v).AdjHom x (compTreeRoot D L v) :=
  branchWalkToRoot x.branch x.depth_le

/-- Every directed walk in `computationTree D L v` from `x` to `compTreeRoot D L v` equals
`x.walkToRoot`. -/
theorem eq_walkToRoot_of_computationTree {D : Digraph V} {L : ℕ} {v : V}
    {x : CompTreeNode D L v}
    (P : TauCeti.ArrowWalk (computationTree D L v).AdjHom x (compTreeRoot D L v)) :
    P = x.walkToRoot := by
  obtain ⟨Q, -, huniq⟩ := (isStrictRootedInTree_computationTree D L v).2.2 x
  exact (huniq P trivial).trans (huniq x.walkToRoot trivial).symm

@[simp]
theorem CompTreeNode.length_walkToRoot {D : Digraph V} {L : ℕ} {v : V}
    (x : CompTreeNode D L v) :
    x.walkToRoot.length = x.depth := by
  have h := (isStrictRootedInTree_computationTree D L v).inTreeDepth_eq_length x.walkToRoot
  rw [inTreeDepth_computationTree] at h
  exact h.symm

@[simp]
theorem CompTreeNode.treeWalkEdges_walkToRoot_eq_walkEdges {D : Digraph V} {L : ℕ} {v : V}
    (x : CompTreeNode D L v) :
    treeWalkEdges x.walkToRoot = walkEdges x.graphWalkToRoot := by
  rcases x with ⟨u, br, hle⟩
  induction br with
  | nil =>
    have h0 : hle = Nat.zero_le L := Subsingleton.elim _ _
    subst h0
    change treeWalkEdges (compTreeRoot D L v).walkToRoot =
      walkEdges (compTreeRoot D L v).graphWalkToRoot
    have hnil : (compTreeRoot D L v).walkToRoot =
        TauCeti.ArrowWalk.nil (Q := (computationTree D L v).AdjHom) (compTreeRoot D L v) :=
      (eq_walkToRoot_of_computationTree
        (TauCeti.ArrowWalk.nil (Q := (computationTree D L v).AdjHom) (compTreeRoot D L v))).symm
    rw [hnil, treeWalkEdges_nil, CompTreeNode.walkEdges_graphWalkToRoot_root]
  | @cons b w q e ih =>
    have hq' : TauCeti.ArrowWalk.length q + 1 ≤ L := hle
    let hadj : D.Adj w b := (D.reverse_adj b w).mp e.down
    have hchild := eq_child_of_cons (L := L) q e hle hq'
    let p : CompTreeNode D L v := ⟨b, q, Nat.le_of_succ_le hq'⟩
    change treeWalkEdges
      (⟨w, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ :
        CompTreeNode D L v).walkToRoot =
      walkEdges
        (⟨w, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ :
          CompTreeNode D L v).graphWalkToRoot
    rw [hchild, CompTreeNode.walkEdges_graphWalkToRoot_child,
      ← ih (Nat.le_of_succ_le hq')]
    have hadjTree : (computationTree D L v).Adj (p.child hadj hq') p := by
      rw [computationTree_adj_def]
      exact ⟨w, hadj, hq', rfl⟩
    have hwalk : (p.child hadj hq').walkToRoot =
        TauCeti.ArrowWalk.comp
          (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (p.child hadj hq')) ⟨hadjTree⟩)
          p.walkToRoot :=
      (eq_walkToRoot_of_computationTree _).symm
    rw [hwalk, treeWalkEdges_comp]
    simp [treeWalkEdges, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, p]

/-- Prepending a child step `p.child h hL` prepends `(u, p.vertex)` to `treeWalkEdges p.walkToRoot`.
-/
theorem CompTreeNode.treeWalkEdges_walkToRoot_child {D : Digraph V} {L : ℕ} {v : V}
    (p : CompTreeNode D L v) {u : V} (h : D.Adj u p.vertex) (hL : p.depth + 1 ≤ L) :
    treeWalkEdges (p.child h hL).walkToRoot = (u, p.vertex) :: treeWalkEdges p.walkToRoot := by
  rw [CompTreeNode.treeWalkEdges_walkToRoot_eq_walkEdges,
    CompTreeNode.treeWalkEdges_walkToRoot_eq_walkEdges,
    CompTreeNode.walkEdges_graphWalkToRoot_child]

/-- Two computation-tree nodes have identical edge sequences to the root iff they are the same
computation-tree node. -/
theorem treeWalkEdges_walkToRoot_injective {D : Digraph V} {L : ℕ} {v : V} :
    Function.Injective (fun x : CompTreeNode D L v ↦ treeWalkEdges x.walkToRoot) := by
  intro x y hxy
  rcases x with ⟨ux, brx, hlex⟩
  induction brx generalizing y with
  | nil =>
    rcases y with ⟨uy, bry, hley⟩
    cases bry with
    | nil => rfl
    | @cons b _ q e =>
      have hlen := congrArg List.length hxy
      simp only [length_treeWalkEdges, CompTreeNode.length_walkToRoot] at hlen
      exact absurd hlen.symm (Nat.succ_ne_zero _)
  | @cons bx wx qx ex ih =>
    rcases y with ⟨uy, bry, hley⟩
    cases bry with
    | nil =>
      have hlen := congrArg List.length hxy
      simp only [length_treeWalkEdges, CompTreeNode.length_walkToRoot] at hlen
      exact absurd hlen (Nat.succ_ne_zero _)
    | @cons by_ _ qy ey =>
      have hqx : TauCeti.ArrowWalk.length qx + 1 ≤ L := hlex
      have hqy : TauCeti.ArrowWalk.length qy + 1 ≤ L := hley
      have hx_eq := eq_child_of_cons (L := L) qx ex hlex hqx
      have hy_eq := eq_child_of_cons (L := L) qy ey hley hqy
      change treeWalkEdges
          (⟨wx, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) qx ex, hlex⟩ :
            CompTreeNode D L v).walkToRoot
        = treeWalkEdges
          (⟨uy, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) qy ey, hley⟩ :
            CompTreeNode D L v).walkToRoot
        at hxy
      rw [hx_eq, hy_eq, CompTreeNode.treeWalkEdges_walkToRoot_child,
        CompTreeNode.treeWalkEdges_walkToRoot_child, List.cons.injEq, Prod.mk.injEq] at hxy
      rcases hxy with ⟨⟨hw, _⟩, htail⟩
      subst hw
      have hpxy : (⟨bx, qx, Nat.le_of_succ_le hqx⟩ : CompTreeNode D L v) =
          ⟨by_, qy, Nat.le_of_succ_le hqy⟩ :=
        ih (Nat.le_of_succ_le hqx) htail
      have hsig := congrArg
        (fun z : CompTreeNode D L v ↦
          (⟨z.vertex, z.branch⟩ : Σ u : V, TauCeti.ArrowWalk D.reverse.AdjHom v u)) hpxy
      cases hsig
      apply CompTreeNode.ext_sigma
      exact congrArg (fun f ↦ (⟨wx, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) qx f⟩ :
        Σ u : V, TauCeti.ArrowWalk D.reverse.AdjHom v u)) (Subsingleton.elim _ _)

/-- The finite set $\Lambda_v^m(e_{i,j})$ of flows of length `m` (`1 ≤ m ≤ L`) in
`computationTree D L v` starting from edge `(i, j)` and ending at the root `v`. -/
noncomputable def flowsOfLength [Fintype V] (D : Digraph V) (L : ℕ) (v : V)
    (m : ℕ) (i j : V) : Finset (List (V × V)) := by
  classical
  exact if 1 ≤ m ∧ m ≤ L then
    ((Finset.univ : Finset (CompTreeNode D L v)).filter fun x ↦
      x.depth = m ∧ (treeWalkEdges x.walkToRoot)[0]? = some (i, j)).image
        fun x ↦ treeWalkEdges x.walkToRoot
  else ∅

/-- The cumulative finite set $\Lambda_v(e_{i,j}) = \bigcup_{m=1}^L \Lambda_v^m(e_{i,j})$ of all
flows in `computationTree D L v` starting from edge `(i, j)` and ending at `v`. -/
noncomputable def flows [Fintype V] (D : Digraph V) (L : ℕ) (v i j : V) :
    Finset (List (V × V)) := by
  classical
  exact (Finset.Icc 1 L).biUnion fun m ↦ flowsOfLength D L v m i j

/-- Membership in `flowsOfLength D L v m i j` holds iff `1 ≤ m ≤ L` and `lam` is the sequence of
graph edges along a directed path of length `m` in `computationTree D L v` ending at
`compTreeRoot D L v` and starting with `(i, j)`. -/
theorem mem_flowsOfLength_iff [Fintype V] {D : Digraph V} {L m : ℕ} {v i j : V}
    {lam : List (V × V)} :
    lam ∈ flowsOfLength D L v m i j ↔
      1 ≤ m ∧ m ≤ L ∧
        ∃ (x : CompTreeNode D L v)
          (P : TauCeti.ArrowWalk (computationTree D L v).AdjHom x (compTreeRoot D L v)),
          P.length = m ∧ (treeWalkEdges P)[0]? = some (i, j) ∧ treeWalkEdges P = lam := by
  classical
  simp only [flowsOfLength]
  split_ifs with hm
  · simp only [hm, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hdep, hhead⟩, rfl⟩
      exact ⟨x, x.walkToRoot, x.length_walkToRoot.trans hdep, hhead, rfl⟩
    · rintro ⟨x, P, hlen, hhead, rfl⟩
      rw [eq_walkToRoot_of_computationTree P] at hlen hhead ⊢
      exact ⟨x, ⟨x.length_walkToRoot.symm.trans hlen, hhead⟩, rfl⟩
  · refine ⟨fun h ↦ absurd h (Finset.notMem_empty _), fun ⟨h1, h2, _⟩ ↦ (hm ⟨h1, h2⟩).elim⟩

@[simp]
theorem flowsOfLength_of_zero [Fintype V] (D : Digraph V) (L : ℕ) (v i j : V) :
    flowsOfLength D L v 0 i j = ∅ := by
  simp [flowsOfLength]

/-- No flows in `computationTree D L v` have length strictly exceeding the tree height `L`. -/
theorem flowsOfLength_of_gt [Fintype V] (D : Digraph V) {L m : ℕ} (hm : L < m) (v i j : V) :
    flowsOfLength D L v m i j = ∅ := by
  have hnot : ¬ (1 ≤ m ∧ m ≤ L) := fun h ↦ Nat.not_lt_of_ge h.2 hm
  simp [flowsOfLength, hnot]

/-- Every flow `lam ∈ flowsOfLength D L v m i j` has length `m`. -/
theorem length_of_mem_flowsOfLength [Fintype V] {D : Digraph V} {L m : ℕ} {v i j : V}
    {lam : List (V × V)} (h : lam ∈ flowsOfLength D L v m i j) :
    lam.length = m := by
  obtain ⟨_, _, _, P, hlen, _, rfl⟩ := mem_flowsOfLength_iff.mp h
  exact (length_treeWalkEdges P).trans hlen

/-- Flows of distinct lengths are disjoint. -/
theorem disjoint_flowsOfLength [Fintype V] (D : Digraph V) (L : ℕ) (v i j : V)
    {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (flowsOfLength D L v m₁ i j) (flowsOfLength D L v m₂ i j) := by
  classical
  rw [Finset.disjoint_left]
  intro lam h₁ h₂
  exact hne ((length_of_mem_flowsOfLength h₁).symm.trans (length_of_mem_flowsOfLength h₂))

/-- Membership in `flows D L v i j` iff membership in `flowsOfLength D L v m i j` for some
`m ∈ [1, L]`. -/
theorem mem_flows_iff [Fintype V] {D : Digraph V} {L : ℕ} {v i j : V} {lam : List (V × V)} :
    lam ∈ flows D L v i j ↔ ∃ m ∈ Finset.Icc 1 L, lam ∈ flowsOfLength D L v m i j := by
  classical
  simp [flows]

/-- The cardinality of `flows D L v i j` is the sum of `#(flowsOfLength D L v m i j)` over
`1 ≤ m ≤ L`. -/
theorem card_flows [Fintype V] (D : Digraph V) (L : ℕ) (v i j : V) :
    #(flows D L v i j) = ∑ m ∈ Finset.Icc 1 L, #(flowsOfLength D L v m i j) := by
  classical
  unfold flows
  convert Finset.card_biUnion (s := Finset.Icc 1 L) (t := fun m ↦ flowsOfLength D L v m i j) ?_
  intro m₁ _ m₂ _ hne
  exact disjoint_flowsOfLength D L v i j hne

/-- Summing a function over `flows D L v i j` equals summing over `m ∈ Finset.Icc 1 L` and
`flowsOfLength D L v m i j`. -/
theorem sum_flows {M : Type*} [Fintype V] [AddCommMonoid M]
    (D : Digraph V) (L : ℕ) (v i j : V) (f : List (V × V) → M) :
    ∑ lam ∈ flows D L v i j, f lam =
      ∑ m ∈ Finset.Icc 1 L, ∑ lam ∈ flowsOfLength D L v m i j, f lam := by
  classical
  unfold flows
  exact Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ disjoint_flowsOfLength D L v i j hne

/-- If `(i, j)` is not an edge of `D`, then `flowsOfLength D L v m i j` is empty. -/
theorem flowsOfLength_eq_empty_of_not_adj [Fintype V] {D : Digraph V} {L m : ℕ} {v i j : V}
    (hnadj : ¬ D.Adj i j) :
    flowsOfLength D L v m i j = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro lam hlam
  obtain ⟨_, _, x, P, _, hhead, _⟩ := mem_flowsOfLength_iff.mp hlam
  rw [eq_walkToRoot_of_computationTree P] at hhead
  rcases x with ⟨u, br, hle⟩
  cases br with
  | nil =>
    have h0 : hle = Nat.zero_le L := Subsingleton.elim _ _
    subst h0
    change (treeWalkEdges (compTreeRoot D L v).walkToRoot)[0]? = some (i, j) at hhead
    rw [CompTreeNode.treeWalkEdges_walkToRoot_eq_walkEdges,
      CompTreeNode.walkEdges_graphWalkToRoot_root] at hhead
    simp at hhead
  | @cons b _ q e =>
    have hq : TauCeti.ArrowWalk.length q + 1 ≤ L := hle
    have hchild := eq_child_of_cons (L := L) q e hle hq
    change (treeWalkEdges
      (⟨u, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ :
        CompTreeNode D L v).walkToRoot)[0]? = some (i, j) at hhead
    rw [hchild, CompTreeNode.treeWalkEdges_walkToRoot_child] at hhead
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hhead
    rcases hhead with ⟨rfl, rfl⟩
    exact hnadj ((D.reverse_adj b u).mp e.down)

/-- **Flow--Walk Correspondence**: for `1 ≤ m ≤ L` and `D.Adj i j`, the computation-tree flows
`flowsOfLength D L v m i j` ($\Lambda_v^m(e_{i,j})$) correspond bijectively via
`(i, j) :: walkEdges` to length-`(m - 1)` directed walks from `j` to `v` in
`D.finsetWalkLength (m - 1) j v`. -/
theorem flowsOfLength_eq_map_finsetWalkLength [Fintype V] {D : Digraph V} {L m : ℕ}
    (hm1 : 1 ≤ m) (hmL : m ≤ L) {v i j : V} (hadj : D.Adj i j) :
    flowsOfLength D L v m i j =
      (D.finsetWalkLength (m - 1) j v).map
        ⟨fun q ↦ (i, j) :: walkEdges q, fun _ _ h ↦
          walkEdges_injective (List.cons.inj h).2⟩ := by
  classical
  ext lam
  rw [mem_flowsOfLength_iff, Finset.mem_map]
  simp only [hm1, hmL, true_and, Digraph.mem_finsetWalkLength_iff]
  constructor
  · rintro ⟨x, P, hlen, hhead, rfl⟩
    rw [eq_walkToRoot_of_computationTree P] at hlen hhead ⊢
    rcases x with ⟨u, br, hle⟩
    cases br with
    | nil =>
      rw [CompTreeNode.length_walkToRoot] at hlen
      change 0 = m at hlen
      omega
    | @cons b _ q e =>
      have hq : TauCeti.ArrowWalk.length q + 1 ≤ L := hle
      have hchild := eq_child_of_cons (L := L) q e hle hq
      change (⟨u, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ :
        CompTreeNode D L v).walkToRoot.length = m at hlen
      change (treeWalkEdges
        (⟨u, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ :
          CompTreeNode D L v).walkToRoot)[0]? = some (i, j) at hhead
      change ∃ a, a.length = m - 1 ∧ (i, j) :: walkEdges a =
        treeWalkEdges
          (⟨u, TauCeti.ArrowWalk.cons (Q := D.reverse.AdjHom) q e, hle⟩ :
            CompTreeNode D L v).walkToRoot
      rw [hchild, CompTreeNode.treeWalkEdges_walkToRoot_child] at hhead ⊢
      rw [hchild, CompTreeNode.length_walkToRoot, CompTreeNode.child_depth] at hlen
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hhead
      rcases hhead with ⟨rfl, rfl⟩
      let p : CompTreeNode D L v := ⟨b, q, Nat.le_of_succ_le hq⟩
      refine ⟨p.graphWalkToRoot, ?_, ?_⟩
      · rw [p.length_graphWalkToRoot]
        change TauCeti.ArrowWalk.length q = m - 1
        change TauCeti.ArrowWalk.length q + 1 = m at hlen
        omega
      · exact (p.treeWalkEdges_walkToRoot_eq_walkEdges).symm |> congrArg ((u, b) :: ·)
  · rintro ⟨q, hqlen, rfl⟩
    have hqL : q.length ≤ L := by omega
    let p : CompTreeNode D L v := CompTreeNode.ofGraphWalk q hqL
    have hpL : p.depth + 1 ≤ L := by
      rw [CompTreeNode.ofGraphWalk_depth, hqlen]
      omega
    have hadj_p : D.Adj i p.vertex := by
      rw [CompTreeNode.ofGraphWalk_vertex]
      exact hadj
    let x : CompTreeNode D L v := p.child hadj_p hpL
    have hxedges : treeWalkEdges x.walkToRoot = (i, j) :: walkEdges q := by
      rw [CompTreeNode.treeWalkEdges_walkToRoot_child,
        CompTreeNode.treeWalkEdges_walkToRoot_eq_walkEdges,
        CompTreeNode.walkEdges_graphWalkToRoot_ofGraphWalk, CompTreeNode.ofGraphWalk_vertex]
    refine ⟨x, x.walkToRoot, ?_, ?_, hxedges⟩
    · rw [x.length_walkToRoot, CompTreeNode.child_depth, CompTreeNode.ofGraphWalk_depth, hqlen]
      omega
    · rw [hxedges]
      rfl

/-- Every flow `lam ∈ flowsOfLength D L v m i j` starts at `1`-indexed position `1` (`lam[0]?`)
with the edge `(i, j)` ($\lambda_{i,j,v}^m(1) = e_{i,j}$). -/
theorem first_edge_of_mem_flowsOfLength [Fintype V] {D : Digraph V} {L m : ℕ} {v i j : V}
    {lam : List (V × V)} (h : lam ∈ flowsOfLength D L v m i j) :
    lam[0]? = some (i, j) := by
  obtain ⟨_, _, _, _, _, hhead, rfl⟩ := mem_flowsOfLength_iff.mp h
  exact hhead

/-- Every flow `lam ∈ flowsOfLength D L v m i j` ends at `1`-indexed position `m` (`lam[m - 1]?`)
with an incoming edge `(u, v)` to the root `v` ($\lambda_{i,j,v}^m(m) = e_{*,v}$). -/
theorem last_edge_of_mem_flowsOfLength [Fintype V] {D : Digraph V} {L m : ℕ} {v i j : V}
    {lam : List (V × V)} (h : lam ∈ flowsOfLength D L v m i j) :
    ∃ u : V, D.Adj u v ∧ lam[m - 1]? = some (u, v) := by
  obtain ⟨hm1, hmL, _⟩ := mem_flowsOfLength_iff.mp h
  by_cases hadj : D.Adj i j
  · rw [flowsOfLength_eq_map_finsetWalkLength hm1 hmL hadj, Finset.mem_map] at h
    rcases h with ⟨q, hqmem, hlam⟩
    have hlam' : (i, j) :: walkEdges q = lam := hlam
    subst hlam'
    have hqlen : q.length = m - 1 := Digraph.mem_finsetWalkLength_iff.mp hqmem
    cases q with
    | nil =>
      refine ⟨i, hadj, ?_⟩
      have hm_eq : m = 1 := by
        change 0 = m - 1 at hqlen
        omega
      subst hm_eq
      rfl
    | @cons b _ q' e =>
      refine ⟨b, e.down, ?_⟩
      have hidx : m - 1 = (walkEdges (D := D) q').length + 1 := by
        rw [length_walkEdges]
        change TauCeti.ArrowWalk.length q' + 1 = m - 1 at hqlen
        exact hqlen.symm
      have hcons : walkEdges (D := D) (@Quiver.Path.cons V ⟨D.AdjHom⟩ j b v q' e) =
          walkEdges (D := D) q' ++ [(b, v)] := walkEdges_cons q' e
      change ((i, j) :: walkEdges (D := D) (@Quiver.Path.cons V ⟨D.AdjHom⟩ j b v q' e))[m - 1]? =
        some (b, v)
      rw [hcons, hidx, List.getElem?_cons_succ]
      simp
  · rw [flowsOfLength_eq_empty_of_not_adj hadj] at h
    exact absurd h (Finset.notMem_empty _)

/-- Every flow `lam ∈ flows D L v i j` ($\Lambda_v(e_{i,j})$) starts at `1`-indexed position `1`
(`lam[0]?`) with `(i, j)`. -/
theorem first_edge_of_mem_flows [Fintype V] {D : Digraph V} {L : ℕ} {v i j : V}
    {lam : List (V × V)} (h : lam ∈ flows D L v i j) :
    lam[0]? = some (i, j) := by
  obtain ⟨m, _, hm⟩ := mem_flows_iff.mp h
  exact first_edge_of_mem_flowsOfLength hm

/-- Every flow `lam ∈ flows D L v i j` ($\Lambda_v(e_{i,j})$) ends at its final `1`-indexed
position (`lam[lam.length - 1]?`) with an incoming edge `(u, v)` to the root `v`. -/
theorem last_edge_of_mem_flows [Fintype V] {D : Digraph V} {L : ℕ} {v i j : V}
    {lam : List (V × V)} (h : lam ∈ flows D L v i j) :
    ∃ u : V, D.Adj u v ∧ lam[lam.length - 1]? = some (u, v) := by
  obtain ⟨m, _, hm⟩ := mem_flows_iff.mp h
  rw [length_of_mem_flowsOfLength hm]
  exact last_edge_of_mem_flowsOfLength hm

end Flows

end Papers.arxiv_2406_04612
