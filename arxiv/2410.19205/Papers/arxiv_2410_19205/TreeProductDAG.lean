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

public import Papers.arxiv_2410_19205.BinaryTreeCalculus

/-!
# Downward Tree Calculus and the Bounded-Degree `TreeProductDAG` Construction

This module builds the structural and numerical ingredients for the uniform-unit-utility Case-2
refutation of Theorem `thm:small_deg` (Node Immunization, `main.tex:498-500`) and Theorem
`thm:gen-immunization` (Group Immunization, `main.tex:660-662`) in
`RefutationNodeImmunization.lean`:

1. **Downward binary-tree live-edge calculus**:
   * `downTreeReaches` & `liveProb_downTreeReaches`: a downward root-to-leaf path in an embedded
     depth-`h` binary tree with edge probability `p` is live with exact probability `p ^ h`.
   * `downTreeCount`, `downTreeExpVal`, `liveExpect_downTreeCount`: the expected number of nodes
     reachable from the root in a downward binary tree of depth `w` and edge probability `p` equals
     `downTreeExpVal p w` (`≥ (3/2)^w` for `p = 3/4`).
2. **Multi-phase rational bounds on `(qRec, rRec)` for small `p₀`**:
   * Proves `qRec (3/4) ((3/4)^155) 143 ≤ 1/4`, `qRec (3/4) ((3/4)^155) 144 ≤ 1/4`, and
     `2^9 * rRec (3/4) ((3/4)^155) 144 ≤ 1/4`.
3. **The bounded-degree DAG `treeProductDigraph h r w`**:
   * `2^r` seeds feeding `2^r` downward top trees of depth `h`, bridged 1-to-1 into `2^h` upward
     bottom trees of depth `r`, each feeding a downward hanging tree of depth `w`.
   * Every vertex has total degree at most `3` (`totalDegree_treeProductDigraph_le_three`) and
     uniform edge probability `3/4`, so `0 < maxEffectiveDegree ≤ 7` and `1/200 < approxFactor λ`.
-/

open Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

public section

/-! ## Downward Binary-Tree Edge Support, Path Probability, and Expected Reachable Size -/

section DownTreeCalculus

/-- Directed edges of an embedded **downward** binary tree on `BinTreeNode h`: the reverse of
`upTreeEdgeFinset emb`. -/
def downTreeEdgeFinset {V : Type*} [DecidableEq V] :
    {h : ℕ} → (BinTreeNode h → V) → Finset (V × V)
  | 0, _ => ∅
  | h + 1, emb =>
      {(emb .root, emb (.left (treeRoot h))), (emb .root, emb (.right (treeRoot h)))} ∪
        downTreeEdgeFinset (fun u ↦ emb (.left u)) ∪
        downTreeEdgeFinset (fun u ↦ emb (.right u))

/-- Membership characterization for `downTreeEdgeFinset emb`. -/
theorem mem_downTreeEdgeFinset_iff {V : Type*} [DecidableEq V] :
    ∀ {h : ℕ} {emb : BinTreeNode h → V} (_ : Function.Injective emb) {e : V × V},
      e ∈ downTreeEdgeFinset emb ↔
        ∃ u v : BinTreeNode h, upTreeAdj v u ∧ e = (emb u, emb v)
  | 0, _, _, _ => by simp [downTreeEdgeFinset, upTreeAdj]
  | h + 1, emb, hinj, e => by
    have hinjL : Function.Injective (fun u : BinTreeNode h ↦ emb (.left u)) :=
      fun _ _ hEq ↦ BinTreeNode.left_injective (hinj hEq)
    have hinjR : Function.Injective (fun u : BinTreeNode h ↦ emb (.right u)) :=
      fun _ _ hEq ↦ BinTreeNode.right_injective (hinj hEq)
    simp only [downTreeEdgeFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_downTreeEdgeFinset_iff hinjL, mem_downTreeEdgeFinset_iff hinjR]
    constructor
    · rintro (((rfl | rfl) | ⟨u, v, huv, rfl⟩) | ⟨u, v, huv, rfl⟩)
      · exact ⟨.root, .left (treeRoot h), Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨.root, .right (treeRoot h), Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
      · exact ⟨.left u, .left v, Or.inr (Or.inr (Or.inl ⟨v, u, rfl, rfl, huv⟩)), rfl⟩
      · exact ⟨.right u, .right v, Or.inr (Or.inr (Or.inr ⟨v, u, rfl, rfl, huv⟩)), rfl⟩
    · rintro ⟨u, v, huv, rfl⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨v', u', rfl, rfl, h'⟩ | ⟨v', u', rfl, rfl, h'⟩
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inr ⟨u', v', h', rfl⟩)
      · exact Or.inr ⟨u', v', h', rfl⟩

/-- Left and right downward subtrees have disjoint edge supports when `emb` is injective. -/
theorem disjoint_downTreeEdgeFinset_left_right {V : Type*} [DecidableEq V] {h : ℕ}
    {emb : BinTreeNode (h + 1) → V} (hinj : Function.Injective emb) :
    Disjoint (downTreeEdgeFinset (fun u ↦ emb (.left u)))
      (downTreeEdgeFinset (fun u ↦ emb (.right u))) := by
  have hinjL : Function.Injective (fun u : BinTreeNode h ↦ emb (.left u)) :=
    fun _ _ hEq ↦ BinTreeNode.left_injective (hinj hEq)
  have hinjR : Function.Injective (fun u : BinTreeNode h ↦ emb (.right u)) :=
    fun _ _ hEq ↦ BinTreeNode.right_injective (hinj hEq)
  rw [Finset.disjoint_left]
  intro e heL heR
  rcases (mem_downTreeEdgeFinset_iff hinjL).mp heL with ⟨u, _, _, rfl⟩
  rcases (mem_downTreeEdgeFinset_iff hinjR).mp heR with ⟨a, _, _, hEq⟩
  have h1 := hinj (Prod.mk.inj hEq).1
  cases h1

/-- Root-to-left-child edge is disjoint from both downward subtrees and from the root-to-right-child
edge when `emb` is injective. -/
theorem rootLeft_notMem_downTreeEdgeFinset {V : Type*} [DecidableEq V] {h : ℕ}
    {emb : BinTreeNode (h + 1) → V} (hinj : Function.Injective emb) :
    (emb .root, emb (.left (treeRoot h))) ∉ downTreeEdgeFinset (fun u ↦ emb (.left u)) ∧
    (emb .root, emb (.left (treeRoot h))) ∉ downTreeEdgeFinset (fun u ↦ emb (.right u)) := by
  have hinjL : Function.Injective (fun u : BinTreeNode h ↦ emb (.left u)) :=
    fun _ _ hEq ↦ BinTreeNode.left_injective (hinj hEq)
  have hinjR : Function.Injective (fun u : BinTreeNode h ↦ emb (.right u)) :=
    fun _ _ hEq ↦ BinTreeNode.right_injective (hinj hEq)
  constructor
  · intro hmem
    rcases (mem_downTreeEdgeFinset_iff hinjL).mp hmem with ⟨u, _, _, hEq⟩
    cases hinj (Prod.mk.inj hEq).1
  · intro hmem
    rcases (mem_downTreeEdgeFinset_iff hinjR).mp hmem with ⟨u, _, _, hEq⟩
    cases hinj (Prod.mk.inj hEq).1

/-- Root-to-right-child edge is disjoint from both downward subtrees when `emb` is injective. -/
theorem rootRight_notMem_downTreeEdgeFinset {V : Type*} [DecidableEq V] {h : ℕ}
    {emb : BinTreeNode (h + 1) → V} (hinj : Function.Injective emb) :
    (emb .root, emb (.right (treeRoot h))) ∉ downTreeEdgeFinset (fun u ↦ emb (.left u)) ∧
    (emb .root, emb (.right (treeRoot h))) ∉ downTreeEdgeFinset (fun u ↦ emb (.right u)) := by
  have hinjL : Function.Injective (fun u : BinTreeNode h ↦ emb (.left u)) :=
    fun _ _ hEq ↦ BinTreeNode.left_injective (hinj hEq)
  have hinjR : Function.Injective (fun u : BinTreeNode h ↦ emb (.right u)) :=
    fun _ _ hEq ↦ BinTreeNode.right_injective (hinj hEq)
  constructor
  · intro hmem
    rcases (mem_downTreeEdgeFinset_iff hinjL).mp hmem with ⟨u, _, _, hEq⟩
    cases hinj (Prod.mk.inj hEq).1
  · intro hmem
    rcases (mem_downTreeEdgeFinset_iff hinjR).mp hmem with ⟨u, _, _, hEq⟩
    cases hinj (Prod.mk.inj hEq).1

/-- Recursive predicate that the unique downward path in `BinTreeNode h` from `treeRoot h` to
`leafNode l` is completely live in `H`. -/
@[expose] def downTreeReaches {V : Type*} :
    {h : ℕ} → (BinTreeNode h → V) → Digraph V → BinLeaf h → Prop
  | 0, _, _, .here => True
  | h + 1, emb, H, .l x =>
      H.Adj (emb .root) (emb (.left (treeRoot h))) ∧
        downTreeReaches (fun u ↦ emb (.left u)) H x
  | h + 1, emb, H, .r x =>
      H.Adj (emb .root) (emb (.right (treeRoot h))) ∧
        downTreeReaches (fun u ↦ emb (.right u)) H x

/-- Equivalence between `downTreeReaches` and live downward paths on `BinTreeNode h`. -/
theorem downTreeReaches_iff_treePath {V : Type*} :
    ∀ {h : ℕ} {emb : BinTreeNode h → V} {H : Digraph V} (l : BinLeaf h),
      downTreeReaches emb H l ↔
        Relation.ReflTransGen (fun a b : BinTreeNode h ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
          (treeRoot h) (leafNode l)
  | 0, _, _, .here => by simp [downTreeReaches, treeRoot, leafNode, Relation.ReflTransGen.refl]
  | h + 1, emb, H, .l x => by
    have ih := downTreeReaches_iff_treePath (h := h) (emb := fun u ↦ emb (.left u)) (H := H) x
    simp only [downTreeReaches, ih, leafNode_l]
    constructor
    · rintro ⟨hroot, hp⟩
      have hlift : Relation.ReflTransGen
          (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
          (.left (treeRoot h)) (.left (leafNode x)) :=
        hp.lift BinTreeNode.left (fun _ _ hstep ↦
          ⟨Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, hstep.1⟩)), hstep.2⟩)
      exact .head ⟨Or.inl ⟨rfl, rfl⟩, hroot⟩ hlift
    · intro hp
      have hproj : ∀ {w' : BinTreeNode h},
          Relation.ReflTransGen
            (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
            (.left (treeRoot h)) (.left w') →
          Relation.ReflTransGen
            (fun a b : BinTreeNode h ↦ upTreeAdj b a ∧ H.Adj (emb (.left a)) (emb (.left b)))
            (treeRoot h) w' := by
        intro w' hp'
        generalize hw : BinTreeNode.left w' = z at hp'
        induction hp' generalizing w' with
        | refl => exact (BinTreeNode.left_injective hw) ▸ .refl
        | tail _ hstep ihp =>
          subst hw
          rcases hstep.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨v', u', h1, rfl, huv⟩ | ⟨_, _, h1, _, _⟩
          · rw [BinTreeNode.left_injective h1]
          · cases h1
          · rw [← BinTreeNode.left_injective h1] at huv
            exact (ihp rfl).tail ⟨huv, hstep.2⟩
          · cases h1
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨b, hstep, hrest⟩
      · cases heq
      · rcases hstep.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
        · exact ⟨hstep.2, hproj hrest⟩
        · exfalso
          have hstayR : ∀ {w : BinTreeNode (h + 1)},
              Relation.ReflTransGen
                (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
                (.right (treeRoot h)) w →
              ∃ w' : BinTreeNode h, w = .right w' := by
            intro w hp'
            induction hp' with
            | refl => exact ⟨treeRoot h, rfl⟩
            | tail _ hs ihp =>
              rcases ihp with ⟨u', rfl⟩
              rcases hs.1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2, _⟩ | ⟨v', _, rfl, _, _⟩
              · cases h2
              · cases h2
              · cases h2
              · exact ⟨v', rfl⟩
          rcases hstayR hrest with ⟨_, hbad⟩
          cases hbad
        · cases h2
        · cases h2
  | h + 1, emb, H, .r x => by
    have ih := downTreeReaches_iff_treePath (h := h) (emb := fun u ↦ emb (.right u)) (H := H) x
    simp only [downTreeReaches, ih, leafNode_r]
    constructor
    · rintro ⟨hroot, hp⟩
      have hlift : Relation.ReflTransGen
          (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
          (.right (treeRoot h)) (.right (leafNode x)) :=
        hp.lift BinTreeNode.right (fun _ _ hstep ↦
          ⟨Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, hstep.1⟩)), hstep.2⟩)
      exact .head ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hroot⟩ hlift
    · intro hp
      have hproj : ∀ {w' : BinTreeNode h},
          Relation.ReflTransGen
            (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
            (.right (treeRoot h)) (.right w') →
          Relation.ReflTransGen
            (fun a b : BinTreeNode h ↦ upTreeAdj b a ∧ H.Adj (emb (.right a)) (emb (.right b)))
            (treeRoot h) w' := by
        intro w' hp'
        generalize hw : BinTreeNode.right w' = z at hp'
        induction hp' generalizing w' with
        | refl => exact (BinTreeNode.right_injective hw) ▸ .refl
        | tail _ hstep ihp =>
          subst hw
          rcases hstep.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _, _⟩ | ⟨v', u', h1, rfl, huv⟩
          · cases h1
          · rw [BinTreeNode.right_injective h1]
          · cases h1
          · rw [← BinTreeNode.right_injective h1] at huv
            exact (ihp rfl).tail ⟨huv, hstep.2⟩
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨b, hstep, hrest⟩
      · cases heq
      · rcases hstep.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
        · exfalso
          have hstayL : ∀ {w : BinTreeNode (h + 1)},
              Relation.ReflTransGen
                (fun a b : BinTreeNode (h + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
                (.left (treeRoot h)) w →
              ∃ w' : BinTreeNode h, w = .left w' := by
            intro w hp'
            induction hp' with
            | refl => exact ⟨treeRoot h, rfl⟩
            | tail _ hs ihp =>
              rcases ihp with ⟨u', rfl⟩
              rcases hs.1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨v', _, rfl, _, _⟩ | ⟨_, _, _, h2, _⟩
              · cases h2
              · cases h2
              · exact ⟨v', rfl⟩
              · cases h2
          rcases hstayL hrest with ⟨_, hbad⟩
          cases hbad
        · exact ⟨hstep.2, hproj hrest⟩
        · cases h2
        · cases h2

/-- `downTreeReaches emb · l` depends only on `downTreeEdgeFinset emb`. -/
theorem downTreeReaches_depends {V : Type*} [DecidableEq V] :
    ∀ {h : ℕ} (emb : BinTreeNode h → V) (l : BinLeaf h),
      DependsOnlyOnEdges (downTreeEdgeFinset emb) (fun H ↦ downTreeReaches emb H l)
  | 0, _, .here, _, _, _ => rfl
  | h + 1, emb, .l x, H₁, H₂, hEq => by
    have hroot : H₁.Adj (emb .root) (emb (.left (treeRoot h))) ↔
        H₂.Adj (emb .root) (emb (.left (treeRoot h))) :=
      hEq _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
    have hsub : downTreeReaches (fun u ↦ emb (.left u)) H₁ x =
        downTreeReaches (fun u ↦ emb (.left u)) H₂ x :=
      downTreeReaches_depends (fun u ↦ emb (.left u)) x (H₁ := H₁) (H₂ := H₂) fun e he ↦
        hEq e (Finset.mem_union_left _ (Finset.mem_union_right _ he))
    simp only [downTreeReaches, hroot, hsub]
  | h + 1, emb, .r x, H₁, H₂, hEq => by
    have hroot : H₁.Adj (emb .root) (emb (.right (treeRoot h))) ↔
        H₂.Adj (emb .root) (emb (.right (treeRoot h))) :=
      hEq _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hsub : downTreeReaches (fun u ↦ emb (.right u)) H₁ x =
        downTreeReaches (fun u ↦ emb (.right u)) H₂ x :=
      downTreeReaches_depends (fun u ↦ emb (.right u)) x (H₁ := H₁) (H₂ := H₂) fun e he ↦
        hEq e (Finset.mem_union_right _ he)
    simp only [downTreeReaches, hroot, hsub]

/-- Exact probability of a live downward root-to-leaf path in an embedded binary tree with uniform
edge probability `p`. -/
theorem liveProb_downTreeReaches {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) :
    ∀ {h : ℕ} {emb : BinTreeNode h → V} (_ : Function.Injective emb) {p : ℝ}
      (_ : ∀ u v : BinTreeNode h, upTreeAdj v u → IC.edgeProb (emb u) (emb v) = p)
      (l : BinLeaf h),
      liveProb IC (fun H ↦ downTreeReaches emb H l) = p ^ h
  | 0, _, _, _, _, .here => by
    simp only [downTreeReaches, liveProb_true, pow_zero]
  | h + 1, emb, hinj, p, hp, .l x => by
    have hinjL : Function.Injective (fun u : BinTreeNode h ↦ emb (.left u)) :=
      fun _ _ hEq ↦ BinTreeNode.left_injective (hinj hEq)
    have hpL : ∀ u v : BinTreeNode h, upTreeAdj v u →
        IC.edgeProb (emb (.left u)) (emb (.left v)) = p :=
      fun u v huv ↦ hp (.left u) (.left v) (Or.inr (Or.inr (Or.inl ⟨v, u, rfl, rfl, huv⟩)))
    have hdisj : Disjoint {(emb .root, emb (.left (treeRoot h)))}
        (downTreeEdgeFinset (fun u ↦ emb (.left u))) :=
      Finset.disjoint_singleton_left.mpr (rootLeft_notMem_downTreeEdgeFinset hinj).1
    have hdep1 : DependsOnlyOnEdges {(emb .root, emb (.left (treeRoot h)))}
        (fun H : Digraph V ↦ H.Adj (emb .root) (emb (.left (treeRoot h)))) :=
      fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
    have hdep2 := downTreeReaches_depends (fun u ↦ emb (.left u)) x
    simp only [downTreeReaches]
    rw [liveProb_and_of_disjoint_support IC hdisj hdep1 hdep2, liveProb_edge,
      hp .root (.left (treeRoot h)) (Or.inl ⟨rfl, rfl⟩),
      liveProb_downTreeReaches IC hinjL hpL x, pow_succ']
  | h + 1, emb, hinj, p, hp, .r x => by
    have hinjR : Function.Injective (fun u : BinTreeNode h ↦ emb (.right u)) :=
      fun _ _ hEq ↦ BinTreeNode.right_injective (hinj hEq)
    have hpR : ∀ u v : BinTreeNode h, upTreeAdj v u →
        IC.edgeProb (emb (.right u)) (emb (.right v)) = p :=
      fun u v huv ↦ hp (.right u) (.right v) (Or.inr (Or.inr (Or.inr ⟨v, u, rfl, rfl, huv⟩)))
    have hdisj : Disjoint {(emb .root, emb (.right (treeRoot h)))}
        (downTreeEdgeFinset (fun u ↦ emb (.right u))) :=
      Finset.disjoint_singleton_left.mpr (rootRight_notMem_downTreeEdgeFinset hinj).2
    have hdep1 : DependsOnlyOnEdges {(emb .root, emb (.right (treeRoot h)))}
        (fun H : Digraph V ↦ H.Adj (emb .root) (emb (.right (treeRoot h)))) :=
      fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
    have hdep2 := downTreeReaches_depends (fun u ↦ emb (.right u)) x
    simp only [downTreeReaches]
    rw [liveProb_and_of_disjoint_support IC hdisj hdep1 hdep2, liveProb_edge,
      hp .root (.right (treeRoot h)) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      liveProb_downTreeReaches IC hinjR hpR x, pow_succ']

/-- Recursive predicate that `u : BinTreeNode w` is reachable from `treeRoot w` along downward
edges in `H`. -/
@[expose] def downTreeReachesNode {V : Type*} :
    {w : ℕ} → (BinTreeNode w → V) → Digraph V → BinTreeNode w → Prop
  | 0, _, _, .leaf => True
  | _ + 1, _, _, .root => True
  | w + 1, emb, H, .left u =>
      H.Adj (emb .root) (emb (.left (treeRoot w))) ∧
        downTreeReachesNode (fun a ↦ emb (.left a)) H u
  | w + 1, emb, H, .right u =>
      H.Adj (emb .root) (emb (.right (treeRoot w))) ∧
        downTreeReachesNode (fun a ↦ emb (.right a)) H u

/-- Equivalence between `downTreeReachesNode` and downward paths on `BinTreeNode w`. -/
theorem downTreeReachesNode_iff_treePath {V : Type*} :
    ∀ {w : ℕ} {emb : BinTreeNode w → V} {H : Digraph V} (u : BinTreeNode w),
      downTreeReachesNode emb H u ↔
        Relation.ReflTransGen (fun a b : BinTreeNode w ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
          (treeRoot w) u
  | 0, _, _, .leaf => by simp [downTreeReachesNode, treeRoot, Relation.ReflTransGen.refl]
  | _ + 1, _, _, .root => by simp [downTreeReachesNode, treeRoot, Relation.ReflTransGen.refl]
  | w + 1, emb, H, .left u => by
    have ih := downTreeReachesNode_iff_treePath (w := w) (emb := fun a ↦ emb (.left a)) (H := H) u
    simp only [downTreeReachesNode, ih]
    constructor
    · rintro ⟨hroot, hp⟩
      have hlift : Relation.ReflTransGen
          (fun a b : BinTreeNode (w + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
          (.left (treeRoot w)) (.left u) :=
        hp.lift BinTreeNode.left (fun _ _ hstep ↦
          ⟨Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, hstep.1⟩)), hstep.2⟩)
      exact .head ⟨Or.inl ⟨rfl, rfl⟩, hroot⟩ hlift
    · intro hp
      have hproj : ∀ {w' : BinTreeNode w},
          Relation.ReflTransGen
            (fun a b : BinTreeNode (w + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
            (.left (treeRoot w)) (.left w') →
          Relation.ReflTransGen
            (fun a b : BinTreeNode w ↦ upTreeAdj b a ∧ H.Adj (emb (.left a)) (emb (.left b)))
            (treeRoot w) w' := by
        intro w' hp'
        generalize hw : BinTreeNode.left w' = z at hp'
        induction hp' generalizing w' with
        | refl => exact (BinTreeNode.left_injective hw) ▸ .refl
        | tail _ hstep ihp =>
          subst hw
          rcases hstep.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨v', u', h1, rfl, huv⟩ | ⟨_, _, h1, _, _⟩
          · rw [BinTreeNode.left_injective h1]
          · cases h1
          · rw [← BinTreeNode.left_injective h1] at huv
            exact (ihp rfl).tail ⟨huv, hstep.2⟩
          · cases h1
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨b, hstep, hrest⟩
      · cases heq
      · rcases hstep.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
        · exact ⟨hstep.2, hproj hrest⟩
        · exfalso
          have hstayR : ∀ {z : BinTreeNode (w + 1)},
              Relation.ReflTransGen
                (fun a b : BinTreeNode (w + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
                (.right (treeRoot w)) z →
              ∃ z' : BinTreeNode w, z = .right z' := by
            intro z hp'
            induction hp' with
            | refl => exact ⟨treeRoot w, rfl⟩
            | tail _ hs ihp =>
              rcases ihp with ⟨u', rfl⟩
              rcases hs.1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, _, h2, _⟩ | ⟨v', _, rfl, _, _⟩
              · cases h2
              · cases h2
              · cases h2
              · exact ⟨v', rfl⟩
          rcases hstayR hrest with ⟨_, hbad⟩
          cases hbad
        · cases h2
        · cases h2
  | w + 1, emb, H, .right u => by
    have ih := downTreeReachesNode_iff_treePath (w := w) (emb := fun a ↦ emb (.right a)) (H := H) u
    simp only [downTreeReachesNode, ih]
    constructor
    · rintro ⟨hroot, hp⟩
      have hlift : Relation.ReflTransGen
          (fun a b : BinTreeNode (w + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
          (.right (treeRoot w)) (.right u) :=
        hp.lift BinTreeNode.right (fun _ _ hstep ↦
          ⟨Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, hstep.1⟩)), hstep.2⟩)
      exact .head ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hroot⟩ hlift
    · intro hp
      have hproj : ∀ {w' : BinTreeNode w},
          Relation.ReflTransGen
            (fun a b : BinTreeNode (w + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
            (.right (treeRoot w)) (.right w') →
          Relation.ReflTransGen
            (fun a b : BinTreeNode w ↦ upTreeAdj b a ∧ H.Adj (emb (.right a)) (emb (.right b)))
            (treeRoot w) w' := by
        intro w' hp'
        generalize hw : BinTreeNode.right w' = z at hp'
        induction hp' generalizing w' with
        | refl => exact (BinTreeNode.right_injective hw) ▸ .refl
        | tail _ hstep ihp =>
          subst hw
          rcases hstep.1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, _, _⟩ | ⟨v', u', h1, rfl, huv⟩
          · cases h1
          · rw [BinTreeNode.right_injective h1]
          · cases h1
          · rw [← BinTreeNode.right_injective h1] at huv
            exact (ihp rfl).tail ⟨huv, hstep.2⟩
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨b, hstep, hrest⟩
      · cases heq
      · rcases hstep.1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, h2, _⟩ | ⟨_, _, _, h2, _⟩
        · exfalso
          have hstayL : ∀ {z : BinTreeNode (w + 1)},
              Relation.ReflTransGen
                (fun a b : BinTreeNode (w + 1) ↦ upTreeAdj b a ∧ H.Adj (emb a) (emb b))
                (.left (treeRoot w)) z →
              ∃ z' : BinTreeNode w, z = .left z' := by
            intro z hp'
            induction hp' with
            | refl => exact ⟨treeRoot w, rfl⟩
            | tail _ hs ihp =>
              rcases ihp with ⟨u', rfl⟩
              rcases hs.1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨v', _, rfl, _, _⟩ | ⟨_, _, _, h2, _⟩
              · cases h2
              · cases h2
              · exact ⟨v', rfl⟩
              · cases h2
          rcases hstayL hrest with ⟨_, hbad⟩
          cases hbad
        · exact ⟨hstep.2, hproj hrest⟩
        · cases h2
        · cases h2

/-- `downTreeReachesNode emb · u` depends only on `downTreeEdgeFinset emb`. -/
theorem downTreeReachesNode_depends {V : Type*} [DecidableEq V] :
    ∀ {w : ℕ} (emb : BinTreeNode w → V) (u : BinTreeNode w),
      DependsOnlyOnEdges (downTreeEdgeFinset emb) (fun H ↦ downTreeReachesNode emb H u)
  | 0, _, .leaf, _, _, _ => rfl
  | _ + 1, _, .root, _, _, _ => rfl
  | w + 1, emb, .left u, H₁, H₂, hEq => by
    have hroot : H₁.Adj (emb .root) (emb (.left (treeRoot w))) ↔
        H₂.Adj (emb .root) (emb (.left (treeRoot w))) :=
      hEq _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))
    have hsub := downTreeReachesNode_depends (fun a ↦ emb (.left a)) u (H₁ := H₁) (H₂ := H₂)
      fun e he ↦ hEq e (Finset.mem_union_left _ (Finset.mem_union_right _ he))
    simp only [downTreeReachesNode, hroot, hsub]
  | w + 1, emb, .right u, H₁, H₂, hEq => by
    have hroot : H₁.Adj (emb .root) (emb (.right (treeRoot w))) ↔
        H₂.Adj (emb .root) (emb (.right (treeRoot w))) :=
      hEq _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hsub := downTreeReachesNode_depends (fun a ↦ emb (.right a)) u (H₁ := H₁) (H₂ := H₂)
      fun e he ↦ hEq e (Finset.mem_union_right _ he)
    simp only [downTreeReachesNode, hroot, hsub]

/-- Expected number of reachable nodes in a depth-`w` downward complete binary tree with edge
probability `p`: `W(0) = 1`, `W(w + 1) = 1 + 2 p W(w)`. -/
@[expose] def downTreeExpVal (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | w + 1 => 1 + 2 * p * downTreeExpVal p w

/-- Exact sum of reachability probabilities across all nodes of an embedded depth-`w` downward
binary tree with uniform edge probability `p`. -/
theorem sum_liveProb_downTreeReachesNode {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) :
    ∀ {w : ℕ} {emb : BinTreeNode w → V} (_ : Function.Injective emb) {p : ℝ}
      (_ : ∀ u v : BinTreeNode w, upTreeAdj v u → IC.edgeProb (emb u) (emb v) = p),
      ∑ u : BinTreeNode w, liveProb IC (fun H ↦ downTreeReachesNode emb H u) = downTreeExpVal p w
  | 0, _, _, _, _ => by
    have h1 : (Finset.univ : Finset (BinTreeNode 0)) = {.leaf} := by
      ext u; cases u; simp
    rw [h1, Finset.sum_singleton]
    simp [downTreeReachesNode, liveProb_true, downTreeExpVal]
  | w + 1, emb, hinj, p, hp => by
    have hinjL : Function.Injective (fun a : BinTreeNode w ↦ emb (.left a)) :=
      fun _ _ hEq ↦ BinTreeNode.left_injective (hinj hEq)
    have hinjR : Function.Injective (fun a : BinTreeNode w ↦ emb (.right a)) :=
      fun _ _ hEq ↦ BinTreeNode.right_injective (hinj hEq)
    have hpL : ∀ u v : BinTreeNode w, upTreeAdj v u →
        IC.edgeProb (emb (.left u)) (emb (.left v)) = p :=
      fun u v huv ↦ hp (.left u) (.left v) (Or.inr (Or.inr (Or.inl ⟨v, u, rfl, rfl, huv⟩)))
    have hpR : ∀ u v : BinTreeNode w, upTreeAdj v u →
        IC.edgeProb (emb (.right u)) (emb (.right v)) = p :=
      fun u v huv ↦ hp (.right u) (.right v) (Or.inr (Or.inr (Or.inr ⟨v, u, rfl, rfl, huv⟩)))
    let eSplit : BinTreeNode (w + 1) ≃ Unit ⊕ (BinTreeNode w ⊕ BinTreeNode w) :=
      { toFun := fun
          | .root => Sum.inl ()
          | .left u => Sum.inr (Sum.inl u)
          | .right u => Sum.inr (Sum.inr u)
        invFun := fun
          | Sum.inl () => .root
          | Sum.inr (Sum.inl u) => .left u
          | Sum.inr (Sum.inr u) => .right u
        left_inv := fun u ↦ by cases u <;> rfl
        right_inv := fun x ↦ by rcases x with ⟨⟩ | (u | u) <;> rfl }
    have hdecomp := Fintype.sum_equiv eSplit
      (fun u : BinTreeNode (w + 1) ↦ liveProb IC (fun H ↦ downTreeReachesNode emb H u))
      (fun x ↦ liveProb IC (fun H ↦ downTreeReachesNode emb H (eSplit.symm x)))
      (fun u ↦ by simp)
    rw [hdecomp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    dsimp only [eSplit, Equiv.coe_fn_symm_mk]
    have hroot : liveProb IC (fun H ↦ downTreeReachesNode emb H .root) = 1 := by
      simp [downTreeReachesNode, liveProb_true]
    have hL : ∑ u : BinTreeNode w, liveProb IC (fun H ↦ downTreeReachesNode emb H (.left u)) =
        p * downTreeExpVal p w := by
      have hterm : ∀ u : BinTreeNode w,
          liveProb IC (fun H ↦ downTreeReachesNode emb H (.left u)) =
            p * liveProb IC (fun H ↦ downTreeReachesNode (fun a ↦ emb (.left a)) H u) := by
        intro u
        have hdisj : Disjoint {(emb .root, emb (.left (treeRoot w)))}
            (downTreeEdgeFinset (fun a ↦ emb (.left a))) :=
          Finset.disjoint_singleton_left.mpr (rootLeft_notMem_downTreeEdgeFinset hinj).1
        have hdep1 : DependsOnlyOnEdges {(emb .root, emb (.left (treeRoot w)))}
            (fun H : Digraph V ↦ H.Adj (emb .root) (emb (.left (treeRoot w)))) :=
          fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
        simp only [downTreeReachesNode]
        rw [liveProb_and_of_disjoint_support IC hdisj hdep1
            (downTreeReachesNode_depends (fun a ↦ emb (.left a)) u),
          liveProb_edge, hp .root (.left (treeRoot w)) (Or.inl ⟨rfl, rfl⟩)]
      simp_rw [hterm, ← Finset.mul_sum, sum_liveProb_downTreeReachesNode IC hinjL hpL]
    have hR : ∑ u : BinTreeNode w, liveProb IC (fun H ↦ downTreeReachesNode emb H (.right u)) =
        p * downTreeExpVal p w := by
      have hterm : ∀ u : BinTreeNode w,
          liveProb IC (fun H ↦ downTreeReachesNode emb H (.right u)) =
            p * liveProb IC (fun H ↦ downTreeReachesNode (fun a ↦ emb (.right a)) H u) := by
        intro u
        have hdisj : Disjoint {(emb .root, emb (.right (treeRoot w)))}
            (downTreeEdgeFinset (fun a ↦ emb (.right a))) :=
          Finset.disjoint_singleton_left.mpr (rootRight_notMem_downTreeEdgeFinset hinj).2
        have hdep1 : DependsOnlyOnEdges {(emb .root, emb (.right (treeRoot w)))}
            (fun H : Digraph V ↦ H.Adj (emb .root) (emb (.right (treeRoot w)))) :=
          fun _ _ hEq ↦ propext (hEq _ (Finset.mem_singleton_self _))
        simp only [downTreeReachesNode]
        rw [liveProb_and_of_disjoint_support IC hdisj hdep1
            (downTreeReachesNode_depends (fun a ↦ emb (.right a)) u),
          liveProb_edge, hp .root (.right (treeRoot w)) (Or.inr (Or.inl ⟨rfl, rfl⟩))]
      simp_rw [hterm, ← Finset.mul_sum, sum_liveProb_downTreeReachesNode IC hinjR hpR]
    rw [hroot, hL, hR]
    simp only [downTreeExpVal]
    ring

/-- Exponential lower bound `(3 / 2)^w ≤ downTreeExpVal (3 / 4) w`. -/
theorem downTreeExpVal_threeQuarters_ge (w : ℕ) :
    (3 / 2 : ℝ) ^ w ≤ downTreeExpVal (3 / 4) w := by
  induction w with
  | zero => simp [downTreeExpVal]
  | succ k ih =>
    simp only [downTreeExpVal, pow_succ']
    linarith

/-- Cardinality upper bound `Fintype.card (BinTreeNode h) ≤ 2 ^ (h + 1)`. -/
theorem card_binTreeNode_le (h : ℕ) : Fintype.card (BinTreeNode h) ≤ 2 ^ (h + 1) := by
  have hexact : ∀ n : ℕ, Fintype.card (BinTreeNode n) + 1 = 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h1 : Fintype.card (BinTreeNode 0) = 1 := by
        have heq : (Finset.univ : Finset (BinTreeNode 0)) = {.leaf} := by ext u; cases u; simp
        rw [← Finset.card_univ, heq, Finset.card_singleton]
      omega
    | succ k ih =>
      have hcard : Fintype.card (BinTreeNode (k + 1)) =
          1 + (Fintype.card (BinTreeNode k) + Fintype.card (BinTreeNode k)) := by
        rw [Fintype.card_congr (binTreeNodeSuccEquiv k), Fintype.card_sum, Fintype.card_sum,
          Fintype.card_unit]
      rw [pow_succ']
      omega
  have := hexact h
  omega

end DownTreeCalculus

/-! ## Multi-Phase Recurrence Bounds for `qRec (3/4) p₀ n` and `rRec (3/4) p₀ n` -/

section MultiPhaseRecurrence

/-- Every iterate `qRec (3/4) p₀ n` lies in `[0, 1]` whenever `p₀ ∈ [0, 1]`. -/
theorem qRec_mem_Icc {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (n : ℕ) :
    0 ≤ qRec (3 / 4) p₀ n ∧ qRec (3 / 4) p₀ n ≤ 1 := by
  induction n with
  | zero => rw [qRec_zero]; constructor <;> linarith
  | succ k ih =>
    rw [qRec_succ]
    refine ⟨sq_nonneg _, ?_⟩
    nlinarith [ih.1, ih.2]

/-- Monotonicity of one step of `qRec (3/4)` on `[0, 1]`. -/
private lemma qRec_step_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 - 3 / 4 + 3 / 4 * x) ^ 2 ≤ (1 - 3 / 4 + 3 / 4 * y) ^ 2 := by
  nlinarith

/-- Phase-1 amplification: while `q ≥ 8/9`, `1 - q` multiplies by at least `23/16` per level. -/
private lemma qRec_phase1_step {q : ℝ} (hq89 : 8 / 9 ≤ q) (hq1 : q ≤ 1) :
    (23 / 16 : ℝ) * (1 - q) ≤ 1 - (1 - 3 / 4 + 3 / 4 * q) ^ 2 := by
  nlinarith

/-- After `r1` levels, if `(23/16)^r1 * p₀ ≥ 1/9` then `qRec (3/4) p₀ r1 ≤ 8/9`. -/
theorem qRec_le_eightNinths_of_phase1 {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) {r1 : ℕ}
    (hamp : (1 / 9 : ℝ) ≤ (23 / 16 : ℝ) ^ r1 * p₀) :
    qRec (3 / 4) p₀ r1 ≤ 8 / 9 := by
  have haux : ∀ k : ℕ, qRec (3 / 4) p₀ k ≤ 8 / 9 ∨
      (23 / 16 : ℝ) ^ k * p₀ ≤ 1 - qRec (3 / 4) p₀ k := by
    intro k
    induction k with
    | zero =>
      right; simp [qRec_zero]
    | succ m ih =>
      rcases ih with hm | hm
      · left
        have hnonneg := (qRec_mem_Icc hp0 hp1 m).1
        have hstep := qRec_step_mono hnonneg hm
        have hnum : (1 - 3 / 4 + 3 / 4 * (8 / 9 : ℝ)) ^ 2 ≤ 8 / 9 := by norm_num
        rw [qRec_succ]
        linarith
      · by_cases hcur : qRec (3 / 4) p₀ m ≤ 8 / 9
        · left
          have hnonneg := (qRec_mem_Icc hp0 hp1 m).1
          have hstep := qRec_step_mono hnonneg hcur
          have hnum : (1 - 3 / 4 + 3 / 4 * (8 / 9 : ℝ)) ^ 2 ≤ 8 / 9 := by norm_num
          rw [qRec_succ]
          linarith
        · right
          have hq89 : 8 / 9 ≤ qRec (3 / 4) p₀ m := le_of_not_ge hcur
          have hq1 := (qRec_mem_Icc hp0 hp1 m).2
          have hstep := qRec_phase1_step hq89 hq1
          rw [qRec_succ, pow_succ']
          nlinarith
  rcases haux r1 with hle | hge
  · exact hle
  · linarith

/-- Phase-2 transition: 8 levels take any `q ≤ 8/9` down to `q ≤ 1/4`. -/
theorem qRec_add_eight_le_quarter {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) {n : ℕ}
    (hn : qRec (3 / 4) p₀ n ≤ 8 / 9) :
    qRec (3 / 4) p₀ (n + 8) ≤ 1 / 4 := by
  have step : ∀ {m : ℕ} {b c : ℝ}, qRec (3 / 4) p₀ m ≤ b →
      (1 - 3 / 4 + 3 / 4 * b) ^ 2 ≤ c → qRec (3 / 4) p₀ (m + 1) ≤ c := by
    intro m b c hm hbc
    have h0 := (qRec_mem_Icc hp0 hp1 m).1
    exact le_trans (qRec_step_mono h0 hm) hbc
  have h1 : qRec (3 / 4) p₀ (n + 1) ≤ 85 / 100 := step hn (by norm_num)
  have h2 : qRec (3 / 4) p₀ (n + 2) ≤ 79 / 100 := step h1 (by norm_num)
  have h3 : qRec (3 / 4) p₀ (n + 3) ≤ 71 / 100 := step h2 (by norm_num)
  have h4 : qRec (3 / 4) p₀ (n + 4) ≤ 62 / 100 := step h3 (by norm_num)
  have h5 : qRec (3 / 4) p₀ (n + 5) ≤ 52 / 100 := step h4 (by norm_num)
  have h6 : qRec (3 / 4) p₀ (n + 6) ≤ 41 / 100 := step h5 (by norm_num)
  have h7 : qRec (3 / 4) p₀ (n + 7) ≤ 32 / 100 := step h6 (by norm_num)
  exact step h7 (by norm_num)

/-- Once `qRec (3/4) p₀ n ≤ 1/4`, it remains `≤ 1/4` at all higher levels `n + k`. -/
theorem qRec_add_le_quarter {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) {n : ℕ}
    (hn : qRec (3 / 4) p₀ n ≤ 1 / 4) (k : ℕ) :
    qRec (3 / 4) p₀ (n + k) ≤ 1 / 4 := by
  induction k with
  | zero => simpa using hn
  | succ m ih =>
    have h0 := (qRec_mem_Icc hp0 hp1 (n + m)).1
    have hstep := qRec_step_mono h0 ih
    have hnum : (1 - 3 / 4 + 3 / 4 * (1 / 4 : ℝ)) ^ 2 ≤ 1 / 4 := by norm_num
    rw [← Nat.add_assoc]
    exact le_trans hstep hnum

/-- Universal upper bound `0 ≤ rRec (3/4) p₀ n ≤ 1 - qRec (3/4) p₀ n ≤ 1` for all `p₀ ∈ [0, 1]`. -/
theorem rRec_bounds {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (n : ℕ) :
    0 ≤ rRec (3 / 4) p₀ n ∧ rRec (3 / 4) p₀ n ≤ 1 - qRec (3 / 4) p₀ n := by
  induction n with
  | zero => rw [rRec_zero, qRec_zero]; constructor <;> linarith
  | succ k ih =>
    have hq := qRec_mem_Icc hp0 hp1 k
    rw [rRec_succ, qRec_succ]
    constructor
    · nlinarith [ih.1, hq.1]
    · nlinarith [ih.1, ih.2, hq.1, hq.2]

/-- Phase-3 exponential decay: once `qRec (3/4) p₀ n ≤ 1/4`, `rRec` decays by at least `21/32` per
level. -/
theorem rRec_add_le_pow {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) {n : ℕ}
    (hn : qRec (3 / 4) p₀ n ≤ 1 / 4) (k : ℕ) :
    rRec (3 / 4) p₀ (n + k) ≤ (21 / 32 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    have hq := (qRec_mem_Icc hp0 hp1 n).1
    have hr := (rRec_bounds hp0 hp1 n).2
    linarith
  | succ m ih =>
    have hqm := qRec_add_le_quarter hp0 hp1 hn m
    have hrm0 := (rRec_bounds hp0 hp1 (n + m)).1
    rw [← Nat.add_assoc, pow_succ', rRec_succ]
    nlinarith

/-- Certified concrete parameters for `TreeProductDAG` (`h = 153, r = 144, p₀ = (3/4)^155`):
`q_{143} ≤ 1/4`, `q_{144} ≤ 1/4`, and `2^9 · r_{144} ≤ 1/4`. -/
theorem treeProduct_concrete_params :
    qRec (3 / 4) ((3 / 4 : ℝ) ^ 155) 143 ≤ 1 / 4 ∧
    qRec (3 / 4) ((3 / 4 : ℝ) ^ 155) 144 ≤ 1 / 4 ∧
    (2 : ℝ) ^ 9 * rRec (3 / 4) ((3 / 4 : ℝ) ^ 155) 144 ≤ 1 / 4 := by
  have hp0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ 155 := by positivity
  have hp1 : (3 / 4 : ℝ) ^ 155 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hamp : (1 / 9 : ℝ) ≤ (23 / 16 : ℝ) ^ 117 * (3 / 4 : ℝ) ^ 155 := by norm_num
  have hq117 : qRec (3 / 4) ((3 / 4 : ℝ) ^ 155) 117 ≤ 8 / 9 :=
    qRec_le_eightNinths_of_phase1 hp0 hp1 hamp
  have hq125 : qRec (3 / 4) ((3 / 4 : ℝ) ^ 155) 125 ≤ 1 / 4 :=
    qRec_add_eight_le_quarter hp0 hp1 hq117
  have hq143 : qRec (3 / 4) ((3 / 4 : ℝ) ^ 155) 143 ≤ 1 / 4 :=
    qRec_add_le_quarter hp0 hp1 hq125 18
  have hq144 : qRec (3 / 4) ((3 / 4 : ℝ) ^ 155) 144 ≤ 1 / 4 :=
    qRec_add_le_quarter hp0 hp1 hq125 19
  have hr144 : rRec (3 / 4) ((3 / 4 : ℝ) ^ 155) 144 ≤ (21 / 32 : ℝ) ^ 19 :=
    rRec_add_le_pow hp0 hp1 hq125 19
  have hnum : (2 : ℝ) ^ 9 * (21 / 32 : ℝ) ^ 19 ≤ 1 / 4 := by norm_num
  exact ⟨hq143, hq144, by linarith⟩

end MultiPhaseRecurrence

/-! ## The Bounded-Degree `TreeProductDAG` Graph Family -/

section TreeProductGraph

/-- Vertices of the uniform-unit-utility Node Immunization counterexample DAG
`TreeProductV h r w`:
* `seed j` (`2^r` seeds),
* `topNode j u` (`2^r` vertex-disjoint downward binary trees of depth `h`),
* `botNode m u` (`2^h` vertex-disjoint upward binary trees of depth `r`),
* `hangNode m u` (`2^h` vertex-disjoint downward hanging binary trees of depth `w`). -/
inductive TreeProductV (h r w : ℕ) : Type
  /-- Initially infected seed `j`. -/
  | seed (j : BinLeaf r) : TreeProductV h r w
  /-- Node `u` of downward top tree `T_j`. -/
  | topNode (j : BinLeaf r) (u : BinTreeNode h) : TreeProductV h r w
  /-- Node `u` of upward bottom tree `B_m`. -/
  | botNode (m : BinLeaf h) (u : BinTreeNode r) : TreeProductV h r w
  /-- Node `u` of downward hanging tree `C_m`. -/
  | hangNode (m : BinLeaf h) (u : BinTreeNode w) : TreeProductV h r w
  deriving DecidableEq

/-- Equivalence splitting `TreeProductV h r w` into its four vertex blocks. -/
@[expose] def treeProductVEquiv (h r w : ℕ) :
    TreeProductV h r w ≃
      (BinLeaf r ⊕ (BinLeaf r × BinTreeNode h)) ⊕
        ((BinLeaf h × BinTreeNode r) ⊕ (BinLeaf h × BinTreeNode w)) where
  toFun
    | .seed j => Sum.inl (Sum.inl j)
    | .topNode j u => Sum.inl (Sum.inr (j, u))
    | .botNode m u => Sum.inr (Sum.inl (m, u))
    | .hangNode m u => Sum.inr (Sum.inr (m, u))
  invFun
    | Sum.inl (Sum.inl j) => .seed j
    | Sum.inl (Sum.inr (j, u)) => .topNode j u
    | Sum.inr (Sum.inl (m, u)) => .botNode m u
    | Sum.inr (Sum.inr (m, u)) => .hangNode m u
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (j | ⟨j, u⟩) | (⟨m, u⟩ | ⟨m, u⟩) <;> rfl

/-- Inverse of `treeProductVEquiv` on the seed branch. -/
theorem treeProductVEquiv_symm_seed (h r w : ℕ) (j : BinLeaf r) :
    (treeProductVEquiv h r w).symm (Sum.inl (Sum.inl j)) = .seed j := rfl

/-- Inverse of `treeProductVEquiv` on the top-tree branch. -/
theorem treeProductVEquiv_symm_topNode (h r w : ℕ) (p : BinLeaf r × BinTreeNode h) :
    (treeProductVEquiv h r w).symm (Sum.inl (Sum.inr p)) = .topNode p.1 p.2 := rfl

/-- Inverse of `treeProductVEquiv` on the bottom-tree branch. -/
theorem treeProductVEquiv_symm_botNode (h r w : ℕ) (p : BinLeaf h × BinTreeNode r) :
    (treeProductVEquiv h r w).symm (Sum.inr (Sum.inl p)) = .botNode p.1 p.2 := rfl

/-- Inverse of `treeProductVEquiv` on the hanging-tree branch. -/
theorem treeProductVEquiv_symm_hangNode (h r w : ℕ) (p : BinLeaf h × BinTreeNode w) :
    (treeProductVEquiv h r w).symm (Sum.inr (Sum.inr p)) = .hangNode p.1 p.2 := rfl

/-- `Fintype` instance on `TreeProductV h r w`. -/
instance instFintypeTreeProductV (h r w : ℕ) : Fintype (TreeProductV h r w) :=
  Fintype.ofEquiv _ (treeProductVEquiv h r w).symm

/-- `Nonempty` instance on `TreeProductV h r w`. -/
instance instNonemptyTreeProductV (h r w : ℕ) : Nonempty (TreeProductV h r w) :=
  ⟨.botNode (default_binLeaf h) (treeRoot r)⟩
where
  /-- Canonical witness leaf of `BinLeaf n`. -/
  default_binLeaf : (n : ℕ) → BinLeaf n
    | 0 => .here
    | n + 1 => .l (default_binLeaf n)

/-- Directed adjacency of `treeProductDigraph h r w`:
1. `seed j → topNode j (treeRoot h)`,
2. downward tree edges inside each `T_j`,
3. bridge edges `topNode j (leafNode m) → botNode m (leafNode j)`,
4. upward tree edges inside each `B_m`,
5. hanging root edge `botNode m (treeRoot r) → hangNode m (treeRoot w)`,
6. downward tree edges inside each `C_m`. -/
@[expose] def treeProductDigraph (h r w : ℕ) : Digraph (TreeProductV h r w) where
  Adj u v :=
    (∃ j : BinLeaf r, u = .seed j ∧ v = .topNode j (treeRoot h)) ∨
    (∃ (j : BinLeaf r) (a b : BinTreeNode h),
      u = .topNode j a ∧ v = .topNode j b ∧ upTreeAdj b a) ∨
    (∃ (j : BinLeaf r) (m : BinLeaf h),
      u = .topNode j (leafNode m) ∧ v = .botNode m (leafNode j)) ∨
    (∃ (m : BinLeaf h) (a b : BinTreeNode r),
      u = .botNode m a ∧ v = .botNode m b ∧ upTreeAdj a b) ∨
    (∃ m : BinLeaf h,
      u = .botNode m (treeRoot r) ∧ v = .hangNode m (treeRoot w)) ∨
    (∃ (m : BinLeaf h) (a b : BinTreeNode w),
      u = .hangNode m a ∧ v = .hangNode m b ∧ upTreeAdj b a)

/-- Independent Cascade model on `treeProductDigraph h r w` with uniform edge probability `3/4`. -/
noncomputable def treeProductIC (h r w : ℕ) :
    IndependentCascadeModel (treeProductDigraph h r w) where
  edgeProb u v := by classical exact if (treeProductDigraph h r w).Adj u v then 3 / 4 else 0
  edgeProb_nonneg u v := by classical split_ifs <;> linarith
  edgeProb_le_one u v := by classical split_ifs <;> linarith
  edgeProb_eq_zero_of_not_adj u v hnot := by classical simp [hnot]

/-- Edge probability formula for `treeProductIC h r w`. -/
theorem treeProductIC_edgeProb_of_adj {h r w : ℕ} {u v : TreeProductV h r w}
    (hadj : (treeProductDigraph h r w).Adj u v) :
    (treeProductIC h r w).edgeProb u v = 3 / 4 := by
  classical
  simp [treeProductIC, hadj]

/-- Initial seed set `I = {seed j | j : BinLeaf r}` (cardinality `2^r`). -/
@[expose] def treeProductSeeds (h r w : ℕ) : Finset (TreeProductV h r w) :=
  Finset.univ.image TreeProductV.seed

/-- Optimal immunization cut `S* = {topNode j (treeRoot h) | j : BinLeaf r}` (cardinality `2^r`,
disjoint from `I`). -/
@[expose] def treeProductOptCut (h r w : ℕ) : Finset (TreeProductV h r w) :=
  Finset.univ.image (fun j : BinLeaf r ↦ TreeProductV.topNode j (treeRoot h))

/-- Explicit image representation of `treeProductOptCut`. -/
theorem treeProductOptCut_eq_image (h r w : ℕ) :
    treeProductOptCut h r w =
      Finset.univ.image (fun j : BinLeaf r ↦ TreeProductV.topNode j (treeRoot h)) := rfl

/-- Every vertex of `treeProductDigraph h r w` has total degree at most `3`. -/
theorem totalDegree_treeProductDigraph_le_three (h r w : ℕ) (v : TreeProductV h r w) :
    totalDegree (treeProductDigraph h r w) v ≤ 3 := by
  classical
  rw [totalDegree_eq_card]
  have hsplit_deg : ∀ {A B : Finset (TreeProductV h r w × TreeProductV h r w)},
      incidentEdges (treeProductDigraph h r w) v ⊆ A ∪ B →
      A.card ≤ 1 → B.card ≤ 2 →
      (incidentEdges (treeProductDigraph h r w) v).card ≤ 3 := by
    intro A B hsub hA hB
    have h := le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
    omega
  cases v with
  | seed j =>
    have hsub : incidentEdges (treeProductDigraph h r w) (.seed j) ⊆
        {(.seed j, .topNode j (treeRoot h))} := by
      intro e he
      rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
      · rcases hadj with ⟨j', h1', h2'⟩ | ⟨_, _, _, h1', _, _⟩ | ⟨_, _, h1', _⟩ |
            ⟨_, _, _, h1', _, _⟩ | ⟨_, h1', _⟩ | ⟨_, _, _, h1', _, _⟩
        · have hj : j' = j := by have := h1'.symm.trans h1; injection this
          subst hj; exact Finset.mem_singleton.mpr (Prod.ext h1' h2')
        · exact False.elim (by have := h1'.symm.trans h1; cases this)
        · exact False.elim (by have := h1'.symm.trans h1; cases this)
        · exact False.elim (by have := h1'.symm.trans h1; cases this)
        · exact False.elim (by have := h1'.symm.trans h1; cases this)
        · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · rcases hadj with ⟨_, _, h2'⟩ | ⟨_, _, _, _, h2', _⟩ | ⟨_, _, _, h2'⟩ |
            ⟨_, _, _, _, h2', _⟩ | ⟨_, _, h2'⟩ | ⟨_, _, _, _, h2', _⟩ <;>
          exact False.elim (by have := h2'.symm.trans h2; cases this)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | topNode j u =>
    -- In-edges ≤ 1 (either from `seed j` if `u = treeRoot h`, or parent in `T_j`),
    -- out-edges ≤ 2 (either to `botNode m (leafNode j)` if `u = leafNode m`, or children in `T_j`).
    let inSet : Finset (TreeProductV h r w × TreeProductV h r w) :=
      if u = treeRoot h then {(.seed j, .topNode j (treeRoot h))}
      else (Finset.univ.filter fun a : BinTreeNode h ↦ upTreeAdj u a).image
        (fun a ↦ (.topNode j a, .topNode j u))
    let outSet : Finset (TreeProductV h r w × TreeProductV h r w) :=
      if hm : ∃ m : BinLeaf h, u = leafNode m then
        {(.topNode j (leafNode hm.choose), .botNode hm.choose (leafNode j))}
      else (Finset.univ.filter fun b : BinTreeNode h ↦ upTreeAdj b u).image
        (fun b ↦ (.topNode j u, .topNode j b))
    have hin_card : inSet.card ≤ 1 := by
      dsimp only [inSet]
      split_ifs
      · simp
      · exact le_trans (Finset.card_image_le (f := fun a ↦
          (TreeProductV.topNode j a, TreeProductV.topNode j u))) (upTreeAdj_out_card_le_one u)
    have hout_card : outSet.card ≤ 2 := by
      dsimp only [outSet]
      split_ifs
      · simp
      · exact le_trans (Finset.card_image_le (f := fun b ↦
          (TreeProductV.topNode j u, TreeProductV.topNode j b))) (upTreeAdj_in_card_le_two u)
    refine hsplit_deg ?_ hin_card hout_card
    intro e he
    rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
    · refine Finset.mem_union_right _ ?_
      dsimp only [outSet]
      rcases hadj with ⟨_, h1', _⟩ | ⟨j', a, b, h1', h2', hab⟩ | ⟨j', m, h1', h2'⟩ |
          ⟨_, _, _, h1', _, _⟩ | ⟨_, h1', _⟩ | ⟨_, _, _, h1', _, _⟩
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · have hj : j' = j := by have := h1'.symm.trans h1; injection this
        have ha : a = u := by have := h1'.symm.trans h1; injection this
        subst hj; subst ha
        split_ifs with hm
        · rcases hm with ⟨m, rfl⟩
          exact False.elim (not_upTreeAdj_leaf b m hab)
        · exact Finset.mem_image.mpr
            ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext h1'.symm h2'.symm⟩
      · have hj : j' = j := by have := h1'.symm.trans h1; injection this
        have hu : u = leafNode m := by have := h1.symm.trans h1'; injection this
        subst hj
        have hm : ∃ m' : BinLeaf h, u = leafNode m' := ⟨m, hu⟩
        simp only [hm, ↓reduceDIte]
        have hmEq : hm.choose = m := leafNode_injective (hm.choose_spec.symm.trans hu)
        rw [hmEq]
        exact Finset.mem_singleton.mpr (Prod.ext h1' h2')
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
    · refine Finset.mem_union_left _ ?_
      dsimp only [inSet]
      rcases hadj with ⟨j', h1', h2'⟩ | ⟨j', a, b, h1', h2', hab⟩ | ⟨_, _, _, h2'⟩ |
          ⟨_, _, _, _, h2', _⟩ | ⟨_, _, h2'⟩ | ⟨_, _, _, _, h2', _⟩
      · have hj : j' = j := by have := h2'.symm.trans h2; injection this
        have hu : u = treeRoot h := by have := h2.symm.trans h2'; injection this
        subst hj; simp only [hu, ↓reduceIte]
        exact Finset.mem_singleton.mpr (Prod.ext h1' h2')
      · have hj : j' = j := by have := h2'.symm.trans h2; injection this
        have hb : b = u := by have := h2'.symm.trans h2; injection this
        subst hj; subst hb
        split_ifs with hr
        · subst hr; exact False.elim (not_upTreeAdj_root a hab)
        · exact Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext h1'.symm h2'.symm⟩
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
  | botNode m u =>
    -- Out-edges ≤ 1 (to `hangNode m (treeRoot w)` if `u = treeRoot r`, else parent in `B_m`),
    -- in-edges ≤ 2 (from `topNode j (leafNode m)` if `u = leafNode j`, else children in `B_m`).
    let outSet : Finset (TreeProductV h r w × TreeProductV h r w) :=
      if u = treeRoot r then {(.botNode m (treeRoot r), .hangNode m (treeRoot w))}
      else (Finset.univ.filter fun b : BinTreeNode r ↦ upTreeAdj u b).image
        (fun b ↦ (.botNode m u, .botNode m b))
    let inSet : Finset (TreeProductV h r w × TreeProductV h r w) :=
      if hj : ∃ j : BinLeaf r, u = leafNode j then
        {(.topNode hj.choose (leafNode m), .botNode m (leafNode hj.choose))}
      else (Finset.univ.filter fun a : BinTreeNode r ↦ upTreeAdj a u).image
        (fun a ↦ (.botNode m a, .botNode m u))
    have hout_card : outSet.card ≤ 1 := by
      dsimp only [outSet]
      split_ifs
      · simp
      · exact le_trans (Finset.card_image_le (f := fun b ↦
          (TreeProductV.botNode m u, TreeProductV.botNode m b))) (upTreeAdj_out_card_le_one u)
    have hin_card : inSet.card ≤ 2 := by
      dsimp only [inSet]
      split_ifs
      · simp
      · exact le_trans (Finset.card_image_le (f := fun a ↦
          (TreeProductV.botNode m a, TreeProductV.botNode m u))) (upTreeAdj_in_card_le_two u)
    refine hsplit_deg ?_ hout_card hin_card
    intro e he
    rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
    · refine Finset.mem_union_left _ ?_
      dsimp only [outSet]
      rcases hadj with ⟨_, h1', _⟩ | ⟨_, _, _, h1', _, _⟩ | ⟨_, _, h1', _⟩ |
          ⟨m', a, b, h1', h2', hab⟩ | ⟨m', h1', h2'⟩ | ⟨_, _, _, h1', _, _⟩
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · have hm : m' = m := by have := h1'.symm.trans h1; injection this
        have ha : a = u := by have := h1'.symm.trans h1; injection this
        subst hm; subst ha
        split_ifs with hr
        · subst hr; exact False.elim (not_upTreeAdj_root b hab)
        · exact Finset.mem_image.mpr
            ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext h1'.symm h2'.symm⟩
      · have hm : m' = m := by have := h1'.symm.trans h1; injection this
        have hu : u = treeRoot r := by have := h1.symm.trans h1'; injection this
        subst hm; simp only [hu, ↓reduceIte]
        exact Finset.mem_singleton.mpr (Prod.ext h1' h2')
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
    · refine Finset.mem_union_right _ ?_
      dsimp only [inSet]
      rcases hadj with ⟨_, _, h2'⟩ | ⟨_, _, _, _, h2', _⟩ | ⟨j', m', h1', h2'⟩ |
          ⟨m', a, b, h1', h2', hab⟩ | ⟨_, _, h2'⟩ | ⟨_, _, _, _, h2', _⟩
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · have hm : m' = m := by have := h2'.symm.trans h2; injection this
        have hu : u = leafNode j' := by have := h2.symm.trans h2'; injection this
        subst hm
        have hj : ∃ j : BinLeaf r, u = leafNode j := ⟨j', hu⟩
        simp only [hj, ↓reduceDIte]
        have hjEq : hj.choose = j' := leafNode_injective (hj.choose_spec.symm.trans hu)
        rw [hjEq]
        exact Finset.mem_singleton.mpr (Prod.ext h1' h2')
      · have hm : m' = m := by have := h2'.symm.trans h2; injection this
        have hb : b = u := by have := h2'.symm.trans h2; injection this
        subst hm; subst hb
        split_ifs with hj
        · rcases hj with ⟨j, rfl⟩
          exact False.elim (not_upTreeAdj_leaf a j hab)
        · exact Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext h1'.symm h2'.symm⟩
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
  | hangNode m u =>
    let inSet : Finset (TreeProductV h r w × TreeProductV h r w) :=
      if u = treeRoot w then {(.botNode m (treeRoot r), .hangNode m (treeRoot w))}
      else (Finset.univ.filter fun a : BinTreeNode w ↦ upTreeAdj u a).image
        (fun a ↦ (.hangNode m a, .hangNode m u))
    let outSet : Finset (TreeProductV h r w × TreeProductV h r w) :=
      (Finset.univ.filter fun b : BinTreeNode w ↦ upTreeAdj b u).image
        (fun b ↦ (.hangNode m u, .hangNode m b))
    have hin_card : inSet.card ≤ 1 := by
      dsimp only [inSet]
      split_ifs
      · simp
      · exact le_trans (Finset.card_image_le (f := fun a ↦
          (TreeProductV.hangNode m a, TreeProductV.hangNode m u))) (upTreeAdj_out_card_le_one u)
    have hout_card : outSet.card ≤ 2 :=
      le_trans (Finset.card_image_le (f := fun b ↦
        (TreeProductV.hangNode m u, TreeProductV.hangNode m b))) (upTreeAdj_in_card_le_two u)
    refine hsplit_deg ?_ hin_card hout_card
    intro e he
    rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
    · refine Finset.mem_union_right _ ?_
      dsimp only [outSet]
      rcases hadj with ⟨_, h1', _⟩ | ⟨_, _, _, h1', _, _⟩ | ⟨_, _, h1', _⟩ |
          ⟨_, _, _, h1', _, _⟩ | ⟨_, h1', _⟩ | ⟨m', a, b, h1', h2', hab⟩
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · exact False.elim (by have := h1'.symm.trans h1; cases this)
      · have hm : m' = m := by have := h1'.symm.trans h1; injection this
        have ha : a = u := by have := h1'.symm.trans h1; injection this
        subst hm; subst ha
        exact Finset.mem_image.mpr
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext h1'.symm h2'.symm⟩
    · refine Finset.mem_union_left _ ?_
      dsimp only [inSet]
      rcases hadj with ⟨_, _, h2'⟩ | ⟨_, _, _, _, h2', _⟩ | ⟨_, _, _, h2'⟩ |
          ⟨_, _, _, _, h2', _⟩ | ⟨m', h1', h2'⟩ | ⟨m', a, b, h1', h2', hab⟩
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · exact False.elim (by have := h2'.symm.trans h2; cases this)
      · have hm : m' = m := by have := h2'.symm.trans h2; injection this
        have hu : u = treeRoot w := by have := h2.symm.trans h2'; injection this
        subst hm; simp only [hu, ↓reduceIte]
        exact Finset.mem_singleton.mpr (Prod.ext h1' h2')
      · have hm : m' = m := by have := h2'.symm.trans h2; injection this
        have hb : b = u := by have := h2'.symm.trans h2; injection this
        subst hm; subst hb
        split_ifs with hr
        · subst hr; exact False.elim (not_upTreeAdj_root a hab)
        · exact Finset.mem_image.mpr
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext h1'.symm h2'.symm⟩

/-- `treeProductIC h r w` has `0 < maxEffectiveDegree ≤ 7` (for all `h r w : ℕ`, since every
`botNode m (treeRoot r)` has the outgoing hanging-root edge with probability `3/4`). -/
theorem maxEffectiveDegree_treeProductIC_bounds (h r w : ℕ) :
    0 < maxEffectiveDegree (treeProductIC h r w) ∧
      maxEffectiveDegree (treeProductIC h r w) ≤ 7 := by
  constructor
  · classical
    let m₀ : BinLeaf h := instNonemptyTreeProductV.default_binLeaf h
    have hle := le_maxEffectiveDegree (treeProductIC h r w) (.botNode m₀ (treeRoot r))
    have hadj : (treeProductDigraph h r w).Adj
        (.botNode m₀ (treeRoot r)) (.hangNode m₀ (treeRoot w)) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m₀, rfl, rfl⟩))))
    have hmem : (TreeProductV.botNode m₀ (treeRoot r),
        TreeProductV.hangNode m₀ (treeRoot w)) ∈
        incidentEdges (treeProductDigraph h r w) (.botNode m₀ (treeRoot r)) :=
      mem_incidentEdges.mpr ⟨hadj, Or.inl rfl⟩
    have hp1 : maxIncidentProb (treeProductIC h r w) (.botNode m₀ (treeRoot r)) ≤ 3 / 4 := by
      refine maxIncidentProb_le (treeProductIC h r w) _ (by norm_num) fun e _ ↦ ?_
      simp only [treeProductIC]; split_ifs <;> norm_num
    have hp2 : (3 / 4 : ℝ) ≤ maxIncidentProb (treeProductIC h r w) (.botNode m₀ (treeRoot r)) := by
      have := le_maxIncidentProb (treeProductIC h r w) hmem
      simpa [treeProductIC, hadj] using this
    have hpeq : maxIncidentProb (treeProductIC h r w) (.botNode m₀ (treeRoot r)) = 3 / 4 :=
      le_antisymm hp1 hp2
    have hd1 : 1 ≤ totalDegree (treeProductDigraph h r w) (.botNode m₀ (treeRoot r)) := by
      rw [totalDegree_eq_card]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    have heff : 0 < effectiveDegree (treeProductIC h r w) (.botNode m₀ (treeRoot r)) := by
      rw [effectiveDegree_eq_rpow, hpeq]
      have hexp :
          -((totalDegree (treeProductDigraph h r w) (.botNode m₀ (treeRoot r)) : ℝ) / 2) < 0 := by
        have : (1 : ℝ) ≤ totalDegree (treeProductDigraph h r w) (.botNode m₀ (treeRoot r)) := by
          exact_mod_cast hd1
        linarith
      have hgt := Real.one_lt_rpow_of_pos_of_lt_one_of_neg
        (show (0 : ℝ) < 1 - 3 / 4 by norm_num) (show (1 - 3 / 4 : ℝ) < 1 by norm_num) hexp
      linarith
    exact lt_of_lt_of_le heff hle
  · refine maxEffectiveDegree_le (treeProductIC h r w) fun u ↦ ?_
    rw [← effectiveDegree_threeQuarters_three]
    refine effectiveDegree_le_of_le (treeProductIC h r w) u (by norm_num) ?_
      (totalDegree_treeProductDigraph_le_three h r w u)
    refine maxIncidentProb_le (treeProductIC h r w) u (by norm_num) fun e _ ↦ ?_
    classical
    simp only [treeProductIC]; split_ifs <;> norm_num

end TreeProductGraph

end

end Papers.arxiv_2410_19205
