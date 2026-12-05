module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajitesh Srivastava, Shang-Hua Teng,
   "Overcoming Non-Submodularity: Towards Constant Approximation for Network Immunization",
   arXiv:2410.19205, https://arxiv.org/abs/2410.19205. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19205.TreeProductDAG

/-!
# Reachability, Independence, and Hanging-Tree Factorization on `TreeProductDAG`

This module establishes the structural and probabilistic characterizations of live-edge
reachability on `treeProductDigraph h r w` used by `RefutationNodeImmunization.lean`:

* `upTreeIndep_treeProduct`: each upward bottom tree `B_m` forms an independent Galton–Watson
  binary tree with edge probability `3/4` and leaf activation probability `(3/4)^(h + 2)`.
* `liveProb_bot_left_right_reach`: exact reachability probability of the left and right subtrees of
  `B_m` at depth `r + 1`.
* `tp_reach_botRoot_iff`, `tp_surviving_botRoot_iff_of_targetRoots`, `tp_surviving_hangNode_iff`:
  exact characterizations of reachability and surviving reachability at bottom roots and hanging
  nodes.
* `tp_hang_marginal_factor` & `tp_hang_blocks_factor`: exact hanging-tree factorization showing
  that blocking a bottom root `botNode m (treeRoot r)` multiplies the expected saved count in `C_m`
  by `(3/4) · downTreeExpVal (3/4) w`.
* `tp_marginalGain_eq_sum`: marginal gain identity for unit utilities on `treeProductIC`.
-/

open Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

public section

/-- Leaf activation event for leaf `j` of upward bottom tree `B_m`: the unique path from `seed j`
through downward top tree `T_j` and bridge edge `topNode j (leafNode m) → botNode m (leafNode j)`
is live in `H`. -/
@[expose] def tpLeafAct (h r w : ℕ) (m : BinLeaf h) (j : BinLeaf r)
    (H : Digraph (TreeProductV h r w)) : Prop :=
  H.Adj (.seed j) (.topNode j (treeRoot h)) ∧
    downTreeReaches (TreeProductV.topNode j) H m ∧
    H.Adj (.topNode j (leafNode m)) (.botNode m (leafNode j))

/-- Edge support of `tpLeafAct h r w m j`: seed edge, downward top tree `T_j`, and bridge edge. -/
def tpLeafSupp (h r w : ℕ) (m : BinLeaf h) (j : BinLeaf r) :
    Finset (TreeProductV h r w × TreeProductV h r w) :=
  {(.seed j, .topNode j (treeRoot h)), (.topNode j (leafNode m), .botNode m (leafNode j))} ∪
    downTreeEdgeFinset (TreeProductV.topNode j)

/-- Edge set of hanging subtree `C_m` together with its entry edge
`botNode m (treeRoot r) → hangNode m (treeRoot w)`. -/
def tpHangEdges (h r w : ℕ) (m : BinLeaf h) :
    Finset (TreeProductV h r w × TreeProductV h r w) :=
  insert (.botNode m (treeRoot r), .hangNode m (treeRoot w))
    (downTreeEdgeFinset (TreeProductV.hangNode m))

/-- Predicate stating that `S` consists strictly of bottom-tree target roots
`botNode m (treeRoot r)`. -/
@[expose] def IsTargetRootSet {h r w : ℕ} (S : Finset (TreeProductV h r w)) : Prop :=
  ∀ v ∈ S, ∃ m : BinLeaf h, v = .botNode m (treeRoot r)

/-- Injectivity of `TreeProductV.topNode j`. -/
theorem topNode_inj {h r w : ℕ} (j : BinLeaf r) :
    Function.Injective (TreeProductV.topNode (h := h) (r := r) (w := w) j) :=
  fun _ _ hEq ↦ by injection hEq

/-- Injectivity of `TreeProductV.botNode m`. -/
theorem botNode_inj {h r w : ℕ} (m : BinLeaf h) :
    Function.Injective (TreeProductV.botNode (h := h) (r := r) (w := w) m) :=
  fun _ _ hEq ↦ by injection hEq

/-- Injectivity of `TreeProductV.hangNode m`. -/
theorem hangNode_inj {h r w : ℕ} (m : BinLeaf h) :
    Function.Injective (TreeProductV.hangNode (h := h) (r := r) (w := w) m) :=
  fun _ _ hEq ↦ by injection hEq

/-- `UpTreeIndep` instance for each upward bottom tree `B_m` in `treeProductIC h r w`, with leaf
activation probability `(3/4)^(h + 2)`. -/
theorem upTreeIndep_treeProduct (h r w : ℕ) (m : BinLeaf h) :
    UpTreeIndep (treeProductIC h r w) (TreeProductV.botNode m) (tpLeafSupp h r w m)
      (tpLeafAct h r w m) (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) where
  emb_inj := botNode_inj m
  tree_prob u v huv :=
    treeProductIC_edgeProb_of_adj (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, u, v, rfl, rfl, huv⟩))))
  leaf_dep j H₁ H₂ hEq := by
    have h1 : H₁.Adj (.seed j) (.topNode j (treeRoot h)) ↔
        H₂.Adj (.seed j) (.topNode j (treeRoot h)) :=
      hEq _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have h2 : downTreeReaches (TreeProductV.topNode j) H₁ m =
        downTreeReaches (TreeProductV.topNode j) H₂ m :=
      downTreeReaches_depends (TreeProductV.topNode j) m (H₁ := H₁) (H₂ := H₂) fun e he ↦
        hEq e (Finset.mem_union_right _ he)
    have h3 : H₁.Adj (.topNode j (leafNode m)) (.botNode m (leafNode j)) ↔
        H₂.Adj (.topNode j (leafNode m)) (.botNode m (leafNode j)) :=
      hEq _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    simp only [tpLeafAct, h1, h2, h3]
  leaf_disj j₁ j₂ hne := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_union.mp he1 with h1 | h1
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · rcases Finset.mem_union.mp he2 with h2 | h2
        · rcases Finset.mem_insert.mp h2 with hEq | h2'
          · exact hne (by have := (Prod.mk.inj hEq).1; injection this)
          · have := (Prod.mk.inj (Finset.mem_singleton.mp h2')).1; cases this
        · rcases (mem_downTreeEdgeFinset_iff (topNode_inj j₂)).mp h2 with ⟨_, _, _, hEq⟩
          have := (Prod.mk.inj hEq).1; cases this
      · rw [Finset.mem_singleton.mp h1'] at he2
        rcases Finset.mem_union.mp he2 with h2 | h2
        · rcases Finset.mem_insert.mp h2 with hEq | h2'
          · have := (Prod.mk.inj hEq).1; cases this
          · exact hne (by have := (Prod.mk.inj (Finset.mem_singleton.mp h2')).1; injection this)
        · rcases (mem_downTreeEdgeFinset_iff (topNode_inj j₂)).mp h2 with ⟨_, _, _, hEq⟩
          have := (Prod.mk.inj hEq).2; cases this
    · rcases (mem_downTreeEdgeFinset_iff (topNode_inj j₁)).mp h1 with ⟨_, _, _, rfl⟩
      rcases Finset.mem_union.mp he2 with h2 | h2
      · rcases Finset.mem_insert.mp h2 with hEq | h2'
        · have := (Prod.mk.inj hEq).1; cases this
        · have := (Prod.mk.inj (Finset.mem_singleton.mp h2')).2; cases this
      · rcases (mem_downTreeEdgeFinset_iff (topNode_inj j₂)).mp h2 with ⟨_, _, _, hEq⟩
        exact hne (by have := (Prod.mk.inj hEq).1; injection this)
  leaf_tree_disj j := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases (mem_upTreeEdgeFinset_iff (botNode_inj m)).mp he2 with ⟨_, _, _, rfl⟩
    rcases Finset.mem_union.mp he1 with h1 | h1
    · rcases Finset.mem_insert.mp h1 with hEq | h1'
      · have := (Prod.mk.inj hEq).1; cases this
      · have := (Prod.mk.inj (Finset.mem_singleton.mp h1')).1; cases this
    · rcases (mem_downTreeEdgeFinset_iff (topNode_inj j)).mp h1 with ⟨_, _, _, hEq⟩
      have := (Prod.mk.inj hEq).1; cases this
  leaf_prob j := by
    have hdisj1 : Disjoint {((TreeProductV.seed j : TreeProductV h r w),
          .topNode j (treeRoot h))}
        (downTreeEdgeFinset (TreeProductV.topNode (r := r) (w := w) j) ∪
          {(.topNode j (leafNode m), .botNode m (leafNode j))}) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_singleton]
      rintro (hmem | hEq)
      · rcases (mem_downTreeEdgeFinset_iff (topNode_inj j)).mp hmem with ⟨_, _, _, hEq⟩
        cases (Prod.mk.inj hEq).1
      · cases (Prod.mk.inj hEq).1
    have hdisj2 : Disjoint (downTreeEdgeFinset (TreeProductV.topNode (r := r) (w := w) j))
        {(.topNode j (leafNode m), .botNode m (leafNode j))} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      rcases (mem_downTreeEdgeFinset_iff (topNode_inj j)).mp hmem with ⟨_, _, _, hEq⟩
      cases (Prod.mk.inj hEq).2
    have hdep1 : DependsOnlyOnEdges {((TreeProductV.seed j : TreeProductV h r w),
          .topNode j (treeRoot h))}
        (fun H : Digraph (TreeProductV h r w) ↦ H.Adj (.seed j) (.topNode j (treeRoot h))) :=
      fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
    have hdep2 := downTreeReaches_depends (TreeProductV.topNode (r := r) (w := w) j) m
    have hdep3 : DependsOnlyOnEdges {((TreeProductV.topNode j (leafNode m) : TreeProductV h r w),
          .botNode m (leafNode j))}
        (fun H : Digraph (TreeProductV h r w) ↦
          H.Adj (.topNode j (leafNode m)) (.botNode m (leafNode j))) :=
      fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
    have hdep23 : DependsOnlyOnEdges
        (downTreeEdgeFinset (TreeProductV.topNode (r := r) (w := w) j) ∪
          {(.topNode j (leafNode m), .botNode m (leafNode j))})
        (fun H : Digraph (TreeProductV h r w) ↦
          downTreeReaches (TreeProductV.topNode j) H m ∧
            H.Adj (.topNode j (leafNode m)) (.botNode m (leafNode j))) := by
      intro H₁ H₂ hEq
      have ha := hdep2 (H₁ := H₁) (H₂ := H₂) fun e he ↦ hEq e (Finset.mem_union_left _ he)
      have hb := hdep3 (H₁ := H₁) (H₂ := H₂) fun e he ↦ hEq e (Finset.mem_union_right _ he)
      simp only [ha, hb]
    have hp_seed : (treeProductIC h r w).edgeProb (.seed j) (.topNode j (treeRoot h)) = 3 / 4 :=
      treeProductIC_edgeProb_of_adj (Or.inl ⟨j, rfl, rfl⟩)
    have hp_bridge : (treeProductIC h r w).edgeProb
        (.topNode j (leafNode m)) (.botNode m (leafNode j)) = 3 / 4 :=
      treeProductIC_edgeProb_of_adj (Or.inr (Or.inr (Or.inl ⟨j, m, rfl, rfl⟩)))
    have hp_top : ∀ u v : BinTreeNode h, upTreeAdj v u →
        (treeProductIC h r w).edgeProb (.topNode j u) (.topNode j v) = 3 / 4 :=
      fun u v huv ↦ treeProductIC_edgeProb_of_adj (Or.inr (Or.inl ⟨j, u, v, rfl, rfl, huv⟩))
    unfold tpLeafAct
    rw [liveProb_and_of_disjoint_support (treeProductIC h r w) hdisj1 hdep1 hdep23,
      liveProb_and_of_disjoint_support (treeProductIC h r w) hdisj2 hdep2 hdep3,
      liveProb_edge, liveProb_edge, hp_seed, hp_bridge,
      liveProb_downTreeReaches (treeProductIC h r w) (topNode_inj j) hp_top m]
    ring

/-- Probability that the left (resp. right) subtree of `B_m` reaches `botNode m .root` at depth
`r + 1` equals `(3 / 4) * (1 - qRec (3 / 4) ((3 / 4) ^ (h + 2)) r)`. -/
theorem liveProb_bot_left_right_reach (h r w : ℕ) (m : BinLeaf h) :
    liveProb (treeProductIC h (r + 1) w)
      (fun H ↦ ∃ l' : BinLeaf r,
        upTreeLeafReaches (TreeProductV.botNode m) (tpLeafAct h (r + 1) w m) H (.l l')) =
      (3 / 4 : ℝ) * (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r) ∧
    liveProb (treeProductIC h (r + 1) w)
      (fun H ↦ ∃ l' : BinLeaf r,
        upTreeLeafReaches (TreeProductV.botNode m) (tpLeafAct h (r + 1) w m) H (.r l')) =
      (3 / 4 : ℝ) * (1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r) := by
  have hI := upTreeIndep_treeProduct h (r + 1) w m
  have hIL := hI.left
  have hIR := hI.right
  have hpL_edge : liveProb (treeProductIC h (r + 1) w)
      (fun H ↦ H.Adj (.botNode m (.left (treeRoot r))) (.botNode m .root)) = 3 / 4 := by
    rw [liveProb_edge]
    exact hI.tree_prob (.left (treeRoot r)) .root (Or.inl ⟨rfl, rfl⟩)
  have hpR_edge : liveProb (treeProductIC h (r + 1) w)
      (fun H ↦ H.Adj (.botNode m (.right (treeRoot r))) (.botNode m .root)) = 3 / 4 := by
    rw [liveProb_edge]
    exact hI.tree_prob (.right (treeRoot r)) .root (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hdisjL := (disjoint_rootEdge_leftSub hI).symm
  have hdisjR := (disjoint_rootEdge_rightSub hI).symm
  have hdepL : DependsOnlyOnEdges
      (upTreeTotalSupport (fun u ↦ TreeProductV.botNode (h := h) (w := w) m (.left u))
        (fun x ↦ tpLeafSupp h (r + 1) w m (.l x)))
      (fun H ↦ ∃ l' : BinLeaf r,
        upTreeLeafReaches (fun u ↦ TreeProductV.botNode m (.left u))
          (fun x H' ↦ tpLeafAct h (r + 1) w m (.l x) H') H l') := by
    intro H₁ H₂ hEq
    exact propext (exists_congr fun l' ↦
      eq_iff_iff.mp (upTreeLeafReaches_depends
        (fun u ↦ TreeProductV.botNode m (.left u))
        (fun x ↦ tpLeafSupp h (r + 1) w m (.l x))
        (fun x H' ↦ tpLeafAct h (r + 1) w m (.l x) H')
        hIL.leaf_dep l' H₁ H₂ hEq))
  have hdepR : DependsOnlyOnEdges
      (upTreeTotalSupport (fun u ↦ TreeProductV.botNode (h := h) (w := w) m (.right u))
        (fun x ↦ tpLeafSupp h (r + 1) w m (.r x)))
      (fun H ↦ ∃ l' : BinLeaf r,
        upTreeLeafReaches (fun u ↦ TreeProductV.botNode m (.right u))
          (fun x H' ↦ tpLeafAct h (r + 1) w m (.r x) H') H l') := by
    intro H₁ H₂ hEq
    exact propext (exists_congr fun l' ↦
      eq_iff_iff.mp (upTreeLeafReaches_depends
        (fun u ↦ TreeProductV.botNode m (.right u))
        (fun x ↦ tpLeafSupp h (r + 1) w m (.r x))
        (fun x H' ↦ tpLeafAct h (r + 1) w m (.r x) H')
        hIR.leaf_dep l' H₁ H₂ hEq))
  have hdepEdgeL : DependsOnlyOnEdges
      {((TreeProductV.botNode m (.left (treeRoot r)) : TreeProductV h (r + 1) w),
        .botNode m .root)}
      (fun H ↦ H.Adj (.botNode m (.left (treeRoot r))) (.botNode m .root)) :=
    fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
  have hdepEdgeR : DependsOnlyOnEdges
      {((TreeProductV.botNode m (.right (treeRoot r)) : TreeProductV h (r + 1) w),
        .botNode m .root)}
      (fun H ↦ H.Adj (.botNode m (.right (treeRoot r))) (.botNode m .root)) :=
    fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
  constructor
  · have hcongr : liveProb (treeProductIC h (r + 1) w)
        (fun H ↦ ∃ l' : BinLeaf r,
          upTreeLeafReaches (TreeProductV.botNode m) (tpLeafAct h (r + 1) w m) H (.l l')) =
        liveProb (treeProductIC h (r + 1) w)
          (fun H ↦ (∃ l' : BinLeaf r,
            upTreeLeafReaches (fun u ↦ TreeProductV.botNode m (.left u))
              (fun x H' ↦ tpLeafAct h (r + 1) w m (.l x) H') H l') ∧
            H.Adj (.botNode m (.left (treeRoot r))) (.botNode m .root)) := by
      refine liveProb_congr _ fun H ↦ ?_
      simp only [upTreeLeafReaches_l]
      exact ⟨fun ⟨l', h1, h2⟩ ↦ ⟨⟨l', h1⟩, h2⟩, fun ⟨⟨l', h1⟩, h2⟩ ↦ ⟨l', h1, h2⟩⟩
    rw [hcongr, liveProb_and_of_disjoint_support _ hdisjL hdepL hdepEdgeL, hpL_edge]
    have hnot := liveProb_upTree_not_reach (treeProductIC h (r + 1) w) hIL
    have hex : liveProb (treeProductIC h (r + 1) w)
        (fun H ↦ ∃ l' : BinLeaf r,
          upTreeLeafReaches (fun u ↦ TreeProductV.botNode m (.left u))
            (fun x H' ↦ tpLeafAct h (r + 1) w m (.l x) H') H l') =
        1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r := by
      rw [← hnot, ← liveProb_not]
      refine liveProb_congr _ fun H ↦ by push Not; rfl
    rw [hex]; ring
  · have hcongr : liveProb (treeProductIC h (r + 1) w)
        (fun H ↦ ∃ l' : BinLeaf r,
          upTreeLeafReaches (TreeProductV.botNode m) (tpLeafAct h (r + 1) w m) H (.r l')) =
        liveProb (treeProductIC h (r + 1) w)
          (fun H ↦ (∃ l' : BinLeaf r,
            upTreeLeafReaches (fun u ↦ TreeProductV.botNode m (.right u))
              (fun x H' ↦ tpLeafAct h (r + 1) w m (.r x) H') H l') ∧
            H.Adj (.botNode m (.right (treeRoot r))) (.botNode m .root)) := by
      refine liveProb_congr _ fun H ↦ ?_
      simp only [upTreeLeafReaches_r]
      exact ⟨fun ⟨l', h1, h2⟩ ↦ ⟨⟨l', h1⟩, h2⟩, fun ⟨⟨l', h1⟩, h2⟩ ↦ ⟨l', h1, h2⟩⟩
    rw [hcongr, liveProb_and_of_disjoint_support _ hdisjR hdepR hdepEdgeR, hpR_edge]
    have hnot := liveProb_upTree_not_reach (treeProductIC h (r + 1) w) hIR
    have hex : liveProb (treeProductIC h (r + 1) w)
        (fun H ↦ ∃ l' : BinLeaf r,
          upTreeLeafReaches (fun u ↦ TreeProductV.botNode m (.right u))
            (fun x H' ↦ tpLeafAct h (r + 1) w m (.r x) H') H l') =
        1 - qRec (3 / 4) ((3 / 4 : ℝ) ^ (h + 2)) r := by
      rw [← hnot, ← liveProb_not]
      refine liveProb_congr _ fun H ↦ by push Not; rfl
    rw [hex]; ring

/-- No edge of `treeProductDigraph h r w` leaves `hangNode m _`. -/
theorem tp_hang_closed {h r w : ℕ} {H : Digraph (TreeProductV h r w)}
    (hle : H ≤ treeProductDigraph h r w) {m : BinLeaf h} {u : BinTreeNode w}
    {y : TreeProductV h r w} (hH : H.Adj (.hangNode m u) y) :
    ∃ v : BinTreeNode w, y = .hangNode m v ∧ upTreeAdj v u := by
  rcases hle hH with ⟨_, h1, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ |
      ⟨_, _, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨m', a, b, h1, rfl, hab⟩
  · cases h1
  · cases h1
  · cases h1
  · cases h1
  · cases h1
  · injection h1 with hm ha; subst hm; subst ha; exact ⟨b, rfl, hab⟩

/-- Any path in `H ≤ treeProductDigraph h r w` from a seed to `botNode m (treeRoot r)` decomposes
uniquely through some `j : BinLeaf r` with `upTreeLeafReaches (.botNode m) (tpLeafAct m) H j`. -/
theorem tp_reach_botRoot_iff {h r w : ℕ} {H : Digraph (TreeProductV h r w)}
    (hle : H ≤ treeProductDigraph h r w) (m : BinLeaf h) :
    TreeProductV.botNode m (treeRoot r) ∈ liveReachable H (treeProductSeeds h r w) ↔
      ∃ j : BinLeaf r, upTreeLeafReaches (.botNode m) (tpLeafAct h r w m) H j := by
  rw [← survivingNodes_empty]
  constructor
  · intro hsurv
    rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1 with ⟨j, _, rfl⟩
    have hpH : Relation.ReflTransGen H.Adj (.seed j) (.botNode m (treeRoot r)) :=
      hp.lift id fun _ _ hstep ↦ hstep.1
    have hstage : ∀ {v : TreeProductV h r w},
        Relation.ReflTransGen H.Adj (.seed j) v →
        v = .seed j ∨
        (∃ u : BinTreeNode h, v = .topNode j u ∧
          H.Adj (.seed j) (.topNode j (treeRoot h)) ∧
          Relation.ReflTransGen
            (fun a b : BinTreeNode h ↦ upTreeAdj b a ∧ H.Adj (.topNode j a) (.topNode j b))
            (treeRoot h) u) ∨
        (∃ (m' : BinLeaf h) (u : BinTreeNode r), v = .botNode m' u ∧
          tpLeafAct h r w m' j H ∧
          Relation.ReflTransGen
            (fun a b : BinTreeNode r ↦ upTreeAdj a b ∧ H.Adj (.botNode m' a) (.botNode m' b))
            (leafNode j) u) ∨
        (∃ (m' : BinLeaf h) (u : BinTreeNode w), v = .hangNode m' u) := by
      intro v hpv
      induction hpv with
      | refl => exact Or.inl rfl
      | tail _ hstep ih =>
        rcases ih with rfl | ⟨u, rfl, hsj, hpt⟩ | ⟨m', u, rfl, hact, hpb⟩ | ⟨m', u, rfl⟩
        · rcases hle hstep with ⟨j', hj, rfl⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ |
              ⟨_, _, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, h1, _, _⟩
          · injection hj with hj'; subst hj'
            exact Or.inr (Or.inl ⟨treeRoot h, rfl, hstep, .refl⟩)
          · cases h1
          · cases h1
          · cases h1
          · cases h1
          · cases h1
        · rcases hle hstep with ⟨_, h1, _⟩ | ⟨j', a, b, h1, rfl, hab⟩ | ⟨j', m', h1, rfl⟩ |
              ⟨_, _, _, h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, _, h1, _, _⟩
          · cases h1
          · injection h1 with hj ha; subst hj; subst ha
            exact Or.inr (Or.inl ⟨b, rfl, hsj, hpt.tail ⟨hab, hstep⟩⟩)
          · injection h1 with hj hu; subst hj; subst hu
            exact Or.inr (Or.inr (Or.inl ⟨m', leafNode j, rfl,
              ⟨hsj, (downTreeReaches_iff_treePath m').mpr hpt, hstep⟩, .refl⟩))
          · cases h1
          · cases h1
          · cases h1
        · rcases hle hstep with ⟨_, h1, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ |
              ⟨m'', a, b, h1, rfl, hab⟩ | ⟨m'', h1, rfl⟩ | ⟨_, _, _, h1, _, _⟩
          · cases h1
          · cases h1
          · cases h1
          · injection h1 with hm ha; subst hm; subst ha
            exact Or.inr (Or.inr (Or.inl ⟨m', b, rfl, hact, hpb.tail ⟨hab, hstep⟩⟩))
          · injection h1 with hm _; subst hm
            exact Or.inr (Or.inr (Or.inr ⟨m', treeRoot w, rfl⟩))
          · cases h1
        · rcases tp_hang_closed hle hstep with ⟨v', rfl, _⟩
          exact Or.inr (Or.inr (Or.inr ⟨m', v', rfl⟩))
    rcases hstage hpH with hbad | ⟨_, hbad, _, _⟩ | ⟨m', u, hEq, hact, hpb⟩ | ⟨_, _, hbad⟩
    · cases hbad
    · cases hbad
    · injection hEq with hm hu; subst hm; subst hu
      exact ⟨j, (upTreeLeafReaches_iff_treePath j).mpr ⟨hact, hpb⟩⟩
    · cases hbad
  · rintro ⟨j, hreach⟩
    rcases (upTreeLeafReaches_iff_treePath j).mp hreach with ⟨⟨hsj, hdown, hbridge⟩, hpb⟩
    have hpt := (downTreeReaches_iff_treePath m).mp hdown
    have hs_mem : TreeProductV.seed j ∈ treeProductSeeds h r w \ ∅ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, Finset.notMem_empty _⟩
    have hp1 : Relation.ReflTransGen (removeNodes H ∅).Adj
        (.topNode j (treeRoot h)) (.topNode j (leafNode m)) :=
      hpt.lift (TreeProductV.topNode j) fun _ _ hstep ↦
        ⟨hstep.2, Finset.notMem_empty _, Finset.notMem_empty _⟩
    have hp2 : Relation.ReflTransGen (removeNodes H ∅).Adj
        (.botNode m (leafNode j)) (.botNode m (treeRoot r)) :=
      hpb.lift (TreeProductV.botNode m) fun _ _ hstep ↦
        ⟨hstep.2, Finset.notMem_empty _, Finset.notMem_empty _⟩
    refine mem_survivingNodes.mpr ⟨.seed j, hs_mem, ?_⟩
    exact (Relation.ReflTransGen.head ⟨hsj, Finset.notMem_empty _, Finset.notMem_empty _⟩ hp1).trans
      (Relation.ReflTransGen.head ⟨hbridge, Finset.notMem_empty _, Finset.notMem_empty _⟩ hp2)

/-- Sufficient condition for `botNode m (treeRoot r)` to survive removal of `T`: an active leaf `j`
whose live path through `seed j`, `T_j`, and `B_m` avoids `T`. -/
theorem tp_surviving_botRoot_of_leaf_avoiding {h r w : ℕ}
    {H : Digraph (TreeProductV h r w)} {T : Finset (TreeProductV h r w)}
    {m : BinLeaf h} {j : BinLeaf r}
    (hreach : upTreeLeafReaches (.botNode m) (tpLeafAct h r w m) H j)
    (hs : TreeProductV.seed j ∉ T)
    (htop : ∀ u : BinTreeNode h, TreeProductV.topNode j u ∉ T)
    (hbot : ∀ u : BinTreeNode r,
      Relation.ReflTransGen
        (fun a b : BinTreeNode r ↦ upTreeAdj a b ∧ H.Adj (.botNode m a) (.botNode m b))
        (leafNode j) u → TreeProductV.botNode m u ∉ T) :
    TreeProductV.botNode m (treeRoot r) ∈ survivingNodes H (treeProductSeeds h r w) T := by
  rcases (upTreeLeafReaches_iff_treePath j).mp hreach with ⟨⟨hsj, hdown, hbridge⟩, hpb⟩
  have hpt := (downTreeReaches_iff_treePath m).mp hdown
  have hs_mem : TreeProductV.seed j ∈ treeProductSeeds h r w \ T :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hs⟩
  have hp1 : Relation.ReflTransGen (removeNodes H T).Adj
      (.topNode j (treeRoot h)) (.topNode j (leafNode m)) :=
    hpt.lift (TreeProductV.topNode j) fun a b hstep ↦ ⟨hstep.2, htop a, htop b⟩
  have hp2 : ∀ {u : BinTreeNode r},
      Relation.ReflTransGen
        (fun a b : BinTreeNode r ↦ upTreeAdj a b ∧ H.Adj (.botNode m a) (.botNode m b))
        (leafNode j) u →
      Relation.ReflTransGen (removeNodes H T).Adj (.botNode m (leafNode j)) (.botNode m u) := by
    intro u hpu
    induction hpu with
    | refl => exact .refl
    | tail hprev hstep ih =>
      exact ih.tail ⟨hstep.2, hbot _ hprev, hbot _ (hprev.tail hstep)⟩
  refine mem_survivingNodes.mpr ⟨.seed j, hs_mem, ?_⟩
  exact (Relation.ReflTransGen.head ⟨hsj, hs, htop (treeRoot h)⟩ hp1).trans
    (Relation.ReflTransGen.head ⟨hbridge, htop (leafNode m), hbot (leafNode j) .refl⟩ (hp2 hpb))

/-- When `S` is a target-root set, `botNode m (treeRoot r)` survives `S` iff it is not in `S`
and is reachable in `H`. -/
theorem tp_surviving_botRoot_iff_of_targetRoots {h r w : ℕ}
    {H : Digraph (TreeProductV h r w)} (hle : H ≤ treeProductDigraph h r w)
    {S : Finset (TreeProductV h r w)} (hS : IsTargetRootSet S) (m : BinLeaf h) :
    TreeProductV.botNode m (treeRoot r) ∈ survivingNodes H (treeProductSeeds h r w) S ↔
      TreeProductV.botNode m (treeRoot r) ∉ S ∧
        ∃ j : BinLeaf r, upTreeLeafReaches (.botNode m) (tpLeafAct h r w m) H j := by
  constructor
  · intro hsurv
    have hnotS : TreeProductV.botNode m (treeRoot r) ∉ S := by
      rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
      cases hp with
      | refl => exact (Finset.mem_sdiff.mp hs).2
      | tail _ hstep => exact hstep.2.2
    have hreach : TreeProductV.botNode m (treeRoot r) ∈
        liveReachable H (treeProductSeeds h r w) :=
      survivingNodes_subset_liveReachable H (treeProductSeeds h r w) S hsurv
    exact ⟨hnotS, (tp_reach_botRoot_iff hle m).mp hreach⟩
  · rintro ⟨hnotS, j, hreach⟩
    refine tp_surviving_botRoot_of_leaf_avoiding hreach
      (fun hmem ↦ by rcases hS _ hmem with ⟨_, hbad⟩; cases hbad)
      (fun u hmem ↦ by rcases hS _ hmem with ⟨_, hbad⟩; cases hbad)
      (fun u _ hmem ↦ ?_)
    rcases hS _ hmem with ⟨m', hEq⟩
    injection hEq with hm hu
    subst hm; subst hu
    exact hnotS hmem

/-- Exact characterization of surviving reachability to any hanging node `hangNode m u` whenever
`T` contains no node of `C_m`. -/
theorem tp_surviving_hangNode_iff {h r w : ℕ} {H : Digraph (TreeProductV h r w)}
    (hle : H ≤ treeProductDigraph h r w) {T : Finset (TreeProductV h r w)} {m : BinLeaf h}
    (hT : ∀ v : BinTreeNode w, TreeProductV.hangNode m v ∉ T) (u : BinTreeNode w) :
    TreeProductV.hangNode m u ∈ survivingNodes H (treeProductSeeds h r w) T ↔
      TreeProductV.botNode m (treeRoot r) ∈ survivingNodes H (treeProductSeeds h r w) T ∧
        H.Adj (.botNode m (treeRoot r)) (.hangNode m (treeRoot w)) ∧
        downTreeReachesNode (TreeProductV.hangNode m) H u := by
  constructor
  · intro hsurv
    rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
    have hpath : ∀ {y : TreeProductV h r w},
        Relation.ReflTransGen (removeNodes H T).Adj s y →
        ∀ v : BinTreeNode w, y = .hangNode m v →
          TreeProductV.botNode m (treeRoot r) ∈ survivingNodes H (treeProductSeeds h r w) T ∧
            H.Adj (.botNode m (treeRoot r)) (.hangNode m (treeRoot w)) ∧
            Relation.ReflTransGen
              (fun a b : BinTreeNode w ↦ upTreeAdj b a ∧ H.Adj (.hangNode m a) (.hangNode m b))
              (treeRoot w) v := by
      intro y hpy
      induction hpy with
      | refl =>
        intro v hv
        rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1 with ⟨_, _, hEq⟩
        rw [hv] at hEq; cases hEq
      | @tail a b hpa hab ih =>
        intro v hv; subst hv
        rcases hle hab.1 with ⟨_, _, h2⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, h2⟩ |
            ⟨_, _, _, _, h2, _⟩ | ⟨m', rfl, h2⟩ | ⟨m', a', b', rfl, h2, hba⟩
        · cases h2
        · cases h2
        · cases h2
        · cases h2
        · injection h2 with hm hv; subst hm; subst hv
          exact ⟨mem_survivingNodes.mpr ⟨s, hs, hpa⟩, hab.1, .refl⟩
        · injection h2 with hm hb; subst hm; subst hb
          rcases ih a' rfl with ⟨hbot, hedge, hpC⟩
          exact ⟨hbot, hedge, hpC.tail ⟨hba, hab.1⟩⟩
    rcases hpath hp u rfl with ⟨hbot, hedge, hpC⟩
    exact ⟨hbot, hedge, (downTreeReachesNode_iff_treePath u).mpr hpC⟩
  · rintro ⟨hbot, hedge, hdown⟩
    rcases mem_survivingNodes.mp hbot with ⟨s, hs, hp⟩
    have hbot_notT : TreeProductV.botNode m (treeRoot r) ∉ T := by
      cases hp with
      | refl => exact (Finset.mem_sdiff.mp hs).2
      | tail _ hstep => exact hstep.2.2
    have hpC : Relation.ReflTransGen (removeNodes H T).Adj
        (.hangNode m (treeRoot w)) (.hangNode m u) :=
      ((downTreeReachesNode_iff_treePath u).mp hdown).lift (TreeProductV.hangNode m)
        fun a b hstep ↦ ⟨hstep.2, hT a, hT b⟩
    refine mem_survivingNodes.mpr ⟨s, hs, ?_⟩
    exact hp.trans (.head ⟨hedge, hbot_notT, hT (treeRoot w)⟩ hpC)

/-- Helper: intersecting `H` with `treeProductDigraph h r w` yields a predicate on `botNode m`
depending only on edges outside `tpHangEdges h r w m`. -/
private lemma tp_surviving_botRoot_depends_nonHang {h r w : ℕ} (m : BinLeaf h)
    (U : Finset (TreeProductV h r w)) :
    DependsOnlyOnEdges (Finset.univ \ tpHangEdges h r w m)
      (fun H : Digraph (TreeProductV h r w) ↦
        TreeProductV.botNode m (treeRoot r) ∈
          survivingNodes
            (⟨fun a b ↦ H.Adj a b ∧ (treeProductDigraph h r w).Adj a b⟩ : Digraph _)
            (treeProductSeeds h r w) U) := by
  intro H₁ H₂ hEq
  let G := treeProductDigraph h r w
  have hdir : ∀ (A B : Digraph (TreeProductV h r w)),
      (∀ e ∈ Finset.univ \ tpHangEdges h r w m, A.Adj e.1 e.2 ↔ B.Adj e.1 e.2) →
      TreeProductV.botNode m (treeRoot r) ∈
        survivingNodes (⟨fun a b ↦ A.Adj a b ∧ G.Adj a b⟩ : Digraph _)
          (treeProductSeeds h r w) U →
      TreeProductV.botNode m (treeRoot r) ∈
        survivingNodes (⟨fun a b ↦ B.Adj a b ∧ G.Adj a b⟩ : Digraph _)
          (treeProductSeeds h r w) U := by
    intro A B hAB hsurv
    rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
    have hconv : ∀ {y : TreeProductV h r w},
        Relation.ReflTransGen
          (removeNodes (⟨fun a b ↦ A.Adj a b ∧ G.Adj a b⟩ : Digraph _) U).Adj s y →
        (∀ v : BinTreeNode w, y ≠ .hangNode m v) →
        Relation.ReflTransGen
          (removeNodes (⟨fun a b ↦ B.Adj a b ∧ G.Adj a b⟩ : Digraph _) U).Adj s y := by
      intro y hpy hy
      induction hpy with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        have ha : ∀ v : BinTreeNode w, a ≠ .hangNode m v := by
          rintro v rfl
          rcases tp_hang_closed (H := ⟨fun x y ↦ A.Adj x y ∧ G.Adj x y⟩)
              (fun _ _ h ↦ h.2) hab.1 with ⟨v', rfl, _⟩
          exact hy v' rfl
        have hnotHang : (a, b) ∉ tpHangEdges h r w m := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with hEq' | hmem'
          · exact hy (treeRoot w) (Prod.mk.inj hEq').2
          · rcases (mem_downTreeEdgeFinset_iff (hangNode_inj m)).mp hmem' with ⟨_, v', _, hEq'⟩
            exact hy v' (Prod.mk.inj hEq').2
        have hB : B.Adj a b :=
          (hAB (a, b) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotHang⟩)).mp hab.1.1
        exact (ih ha).tail ⟨⟨hB, hab.1.2⟩, hab.2.1, hab.2.2⟩
    exact mem_survivingNodes.mpr ⟨s, hs, hconv hp fun v hbad ↦ by cases hbad⟩
  exact propext ⟨hdir H₁ H₂ hEq, hdir H₂ H₁ fun e he ↦ (hEq e he).symm⟩

/-- Unified hanging-tree factorization for any event on `C_m` that splits on `H ≤ G` into a
non-hanging event `P_bot` plus the hanging entry edge and `downTreeReachesNode`. -/
private lemma tp_hang_factor_of_equiv {h r w : ℕ} (m : BinLeaf h)
    {P_bot : Digraph (TreeProductV h r w) → Prop}
    {P_hang : BinTreeNode w → Digraph (TreeProductV h r w) → Prop}
    (hdep_bot : DependsOnlyOnEdges (Finset.univ \ tpHangEdges h r w m)
      (fun H ↦ P_bot ⟨fun a b ↦ H.Adj a b ∧ (treeProductDigraph h r w).Adj a b⟩))
    (hequiv : ∀ (u : BinTreeNode w) (H : Digraph (TreeProductV h r w)),
      H ≤ treeProductDigraph h r w →
      (P_hang u H ↔ P_bot H ∧ H.Adj (.botNode m (treeRoot r)) (.hangNode m (treeRoot w)) ∧
        downTreeReachesNode (TreeProductV.hangNode m) H u)) :
    ∑ u : BinTreeNode w, liveProb (treeProductIC h r w) (P_hang u) =
      liveProb (treeProductIC h r w) P_bot * ((3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
  have hdisj_out : Disjoint (Finset.univ \ tpHangEdges h r w m) (tpHangEdges h r w m) :=
    Finset.sdiff_disjoint
  have hp_hangRoot :
      (treeProductIC h r w).edgeProb (.botNode m (treeRoot r)) (.hangNode m (treeRoot w)) =
        3 / 4 :=
    treeProductIC_edgeProb_of_adj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩)))))
  have hp_hang : ∀ u v : BinTreeNode w, upTreeAdj v u →
      (treeProductIC h r w).edgeProb (.hangNode m u) (.hangNode m v) = 3 / 4 :=
    fun u v huv ↦ treeProductIC_edgeProb_of_adj
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, u, v, rfl, rfl, huv⟩)))))
  have hterm : ∀ u : BinTreeNode w,
      liveProb (treeProductIC h r w) (P_hang u) =
      liveProb (treeProductIC h r w) P_bot *
        ((3 / 4 : ℝ) *
          liveProb (treeProductIC h r w) (fun H ↦ downTreeReachesNode (.hangNode m) H u)) := by
    intro u
    have hcongr1 : liveProb (treeProductIC h r w) (P_hang u) =
        liveProb (treeProductIC h r w)
          (fun H ↦ P_bot ⟨fun a b ↦ H.Adj a b ∧ (treeProductDigraph h r w).Adj a b⟩ ∧
            (H.Adj (.botNode m (treeRoot r)) (.hangNode m (treeRoot w)) ∧
              downTreeReachesNode (.hangNode m) H u)) := by
      refine liveProb_congr_of_le (treeProductIC h r w) fun H hle ↦ ?_
      have hHG : (⟨fun a b ↦ H.Adj a b ∧ (treeProductDigraph h r w).Adj a b⟩ : Digraph _) = H := by
        ext a b; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hle h⟩⟩
      rw [hHG, hequiv u H hle]
    have hcongr2 : liveProb (treeProductIC h r w) P_bot =
        liveProb (treeProductIC h r w)
          (fun H ↦ P_bot ⟨fun a b ↦ H.Adj a b ∧ (treeProductDigraph h r w).Adj a b⟩) := by
      refine liveProb_congr_of_le (treeProductIC h r w) fun H hle ↦ ?_
      have hHG : (⟨fun a b ↦ H.Adj a b ∧ (treeProductDigraph h r w).Adj a b⟩ : Digraph _) = H := by
        ext a b; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hle h⟩⟩
      rw [hHG]
    have hdep_hang : DependsOnlyOnEdges (tpHangEdges h r w m)
        (fun H : Digraph (TreeProductV h r w) ↦
          H.Adj (.botNode m (treeRoot r)) (.hangNode m (treeRoot w)) ∧
            downTreeReachesNode (.hangNode m) H u) := by
      intro H₁ H₂ hEq
      have ha := hEq _ (Finset.mem_insert_self _ _)
      have hb := downTreeReachesNode_depends (TreeProductV.hangNode (h := h) (r := r) m) u
        (H₁ := H₁) (H₂ := H₂) fun e he ↦ hEq e (Finset.mem_insert_of_mem he)
      simp only [ha, hb]
    have hdisj_root : Disjoint
        {((TreeProductV.botNode m (treeRoot r) : TreeProductV h r w),
          .hangNode m (treeRoot w))}
        (downTreeEdgeFinset (TreeProductV.hangNode (h := h) (r := r) m)) := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      rcases (mem_downTreeEdgeFinset_iff (hangNode_inj m)).mp hmem with ⟨_, _, _, hEq⟩
      cases (Prod.mk.inj hEq).1
    have hdep_root : DependsOnlyOnEdges
        {((TreeProductV.botNode m (treeRoot r) : TreeProductV h r w),
          .hangNode m (treeRoot w))}
        (fun H : Digraph (TreeProductV h r w) ↦
          H.Adj (.botNode m (treeRoot r)) (.hangNode m (treeRoot w))) :=
      fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
    rw [hcongr1, liveProb_and_of_disjoint_support _ hdisj_out hdep_bot hdep_hang, ← hcongr2,
      liveProb_and_of_disjoint_support _ hdisj_root hdep_root
        (downTreeReachesNode_depends (TreeProductV.hangNode m) u),
      liveProb_edge, hp_hangRoot]
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_liveProb_downTreeReachesNode (treeProductIC h r w) (hangNode_inj m) hp_hang]

/-- **Hanging-Tree Factorization for `marginalBlock`**: when `S` and `x` avoid `C_m`, the sum of
marginal blocking probabilities over `C_m` equals
`P(marginalBlock t_m {x} S) * ((3/4) * downTreeExpVal (3/4) w)`. -/
theorem tp_hang_marginal_factor {h r w : ℕ} {S : Finset (TreeProductV h r w)}
    {x : TreeProductV h r w} {m : BinLeaf h}
    (hS : ∀ v : BinTreeNode w, TreeProductV.hangNode m v ∉ S)
    (hx : ∀ v : BinTreeNode w, x ≠ .hangNode m v) :
    ∑ u : BinTreeNode w,
        liveProb (treeProductIC h r w)
          (fun H ↦ marginalBlock H (treeProductSeeds h r w) (.hangNode m u) {x} S) =
      liveProb (treeProductIC h r w)
        (fun H ↦ marginalBlock H (treeProductSeeds h r w) (.botNode m (treeRoot r)) {x} S) *
        ((3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
  have hxS : ∀ v : BinTreeNode w, TreeProductV.hangNode m v ∉ ({x} ∪ S) := by
    intro v hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact hx v (Finset.mem_singleton.mp h1).symm
    · exact hS v h2
  refine tp_hang_factor_of_equiv m ?_ ?_
  · intro H₁ H₂ hEq
    have h0 := tp_surviving_botRoot_depends_nonHang m ∅ H₁ H₂ hEq
    have h1 := tp_surviving_botRoot_depends_nonHang m S H₁ H₂ hEq
    have h2 := tp_surviving_botRoot_depends_nonHang m ({x} ∪ S) H₁ H₂ hEq
    dsimp only at h0 h1 h2
    simp only [marginalBlock_iff, blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty]
    rw [h0, h1, h2]
  · intro u H hle
    simp only [marginalBlock_iff, blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty]
    rw [tp_surviving_hangNode_iff hle (fun _ ↦ Finset.notMem_empty _) u,
      tp_surviving_hangNode_iff hle hxS u, tp_surviving_hangNode_iff hle hS u]
    tauto

/-- **Hanging-Tree Factorization for `blocksTarget`**: when `T` avoids `C_m`, the sum of saving
probabilities over `C_m` equals `P(blocksTarget t_m T) * ((3/4) * downTreeExpVal (3/4) w)`. -/
theorem tp_hang_blocks_factor {h r w : ℕ} {T : Finset (TreeProductV h r w)} {m : BinLeaf h}
    (hT : ∀ v : BinTreeNode w, TreeProductV.hangNode m v ∉ T) :
    ∑ u : BinTreeNode w,
        liveProb (treeProductIC h r w)
          (fun H ↦ blocksTarget H (treeProductSeeds h r w) (.hangNode m u) T) =
      liveProb (treeProductIC h r w)
        (fun H ↦ blocksTarget H (treeProductSeeds h r w) (.botNode m (treeRoot r)) T) *
        ((3 / 4 : ℝ) * downTreeExpVal (3 / 4) w) := by
  refine tp_hang_factor_of_equiv m ?_ ?_
  · intro H₁ H₂ hEq
    have h0 := tp_surviving_botRoot_depends_nonHang m ∅ H₁ H₂ hEq
    have h1 := tp_surviving_botRoot_depends_nonHang m T H₁ H₂ hEq
    dsimp only at h0 h1
    simp only [blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty]
    rw [h0, h1]
  · intro u H hle
    simp only [blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty]
    rw [tp_surviving_hangNode_iff hle (fun _ ↦ Finset.notMem_empty _) u,
      tp_surviving_hangNode_iff hle hT u]
    tauto

/-- Sum of `marginalBlock` probabilities over `TreeProductV h r w` equals
`immunizationObj (insert x S) - immunizationObj S` for uniform unit utilities `fun _ ↦ 1`. -/
theorem tp_marginalGain_eq_sum {h r w : ℕ} (S : Finset (TreeProductV h r w))
    (x : TreeProductV h r w) :
    immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w) (insert x S) -
      immunizationObj (treeProductIC h r w) (fun _ ↦ 1) (treeProductSeeds h r w) S =
      ∑ t : TreeProductV h r w,
        liveProb (treeProductIC h r w)
          (fun H ↦ marginalBlock H (treeProductSeeds h r w) t {x} S) := by
  rw [immunizationObj_eq_sum_savedProb, immunizationObj_eq_sum_savedProb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [one_mul]
  have h1 : insert x S = {x} ∪ S := by ext v; simp
  rw [h1]
  have hsplit : liveProb (treeProductIC h r w)
      (fun H ↦ blocksTarget H (treeProductSeeds h r w) t ({x} ∪ S)) =
      liveProb (treeProductIC h r w)
        (fun H ↦ blocksTarget H (treeProductSeeds h r w) t S) +
      liveProb (treeProductIC h r w)
        (fun H ↦ marginalBlock H (treeProductSeeds h r w) t {x} S) := by
    rw [← liveProb_or_of_disjoint]
    · refine liveProb_congr _ fun H ↦ ?_
      simp only [marginalBlock_iff]
      constructor
      · intro hblk
        by_cases hS : blocksTarget H (treeProductSeeds h r w) t S
        · exact Or.inl hS
        · exact Or.inr ⟨hblk, hS⟩
      · rintro (hS | ⟨hblk, _⟩)
        · exact blocksTarget_mono Finset.subset_union_right hS
        · exact hblk
    · intro H ⟨hS, _, hnotS⟩; exact hnotS hS
  linarith

end

end Papers.arxiv_2410_19205
