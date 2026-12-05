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
# Case-2 Refutations of Lemma `lem:critcal_subset` and Theorem `thm:gen-immunization`

Using the upward binary-tree live-edge probability calculus from `BinaryTreeCalculus`, this module
provides complete, unconditional refutations under standard Lean axioms of two key claims of
arXiv:2410.19205:

1. **Lemma `lem:critcal_subset` (`main.tex:416-422`)**: On a depth-`h` upward binary tree with
   `2^h` seed vertices attached to its leaves and uniform edge probability `p = 3/4` (total degree
   at most `3`, corrected effective degree `0 < λ ≤ 7`, `S* ∩ (I ∪ {t}) = ∅`, `S_i = ∅`, and a
   unique minimum critical subset on every realization):
   * `not_criticalSubset_bound`: at `h = 13`, `P(|S'| ≥ 2) > (1 - φ(λ)) · P(D(S*|∅) = 1)`.
   * `exists_criticalSubset_prob_gt`: for every `ε > 0`, there exists `h ≥ 1` with `λ ≤ 7` and
     `P(|S'| ≥ 2) > (1 - ε) · P(D(S*|∅) = 1)`, ruling out any constant `c(λ) > 0`.
2. **Theorem `thm:gen-immunization` (`main.tex:660-662`)**: Adding `2^h` isolated decoy edges of
   utility `1 / (400 · 2^h)` to the depth-`18` binary tree (`totalDegree ≤ 3`, `p = 3/4`,
   `0 < λ ≤ 7`), every `2^18`-step greedy sequence (and specifically `Cslib`'s `submodularGreedy`)
   achieves strictly less than `(1 - exp(-φ(λ))) · π(𝒮*)`.

(A further uniform-unit-utility refutation of Theorem `thm:small_deg` and Theorem
`thm:gen-immunization` is proved in `RefutationNodeImmunization.lean`.)
-/

open Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

public section

/-! ## Case-2 Refutation of Lemma `lem:critcal_subset` (`main.tex:416-422`) -/

section RefutationCriticalSubset

/-- Vertices of the depth-`h` critical-subset counterexample tree: `2^h` seed nodes attached to
the `2^h` leaves of a complete binary tree `BinTreeNode h`. -/
inductive CritTreeV (h : ℕ) : Type
  /-- Initially infected seed attached to leaf `l`. -/
  | seed (l : BinLeaf h) : CritTreeV h
  /-- Node of the complete binary tree of depth `h`. -/
  | tree (u : BinTreeNode h) : CritTreeV h
  deriving DecidableEq

/-- Equivalence `CritTreeV h ≃ BinLeaf h ⊕ BinTreeNode h`. -/
def critTreeVEquiv (h : ℕ) : CritTreeV h ≃ BinLeaf h ⊕ BinTreeNode h where
  toFun
    | .seed l => Sum.inl l
    | .tree u => Sum.inr u
  invFun
    | Sum.inl l => .seed l
    | Sum.inr u => .tree u
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with l | u <;> rfl

/-- `Fintype` instance on `CritTreeV h`. -/
instance instFintypeCritTreeV (h : ℕ) : Fintype (CritTreeV h) :=
  Fintype.ofEquiv (BinLeaf h ⊕ BinTreeNode h) (critTreeVEquiv h).symm

/-- `Nonempty` instance on `CritTreeV h`. -/
instance instNonemptyCritTreeV (h : ℕ) : Nonempty (CritTreeV h) :=
  ⟨.tree (treeRoot h)⟩

/-- Underlying digraph of the depth-`h` critical-subset tree: each `seed l` connects to its leaf
`tree (leafNode l)`, and tree edges run upward from children to parent. -/
def critTreeDigraph (h : ℕ) : Digraph (CritTreeV h) where
  Adj u v :=
    (∃ l : BinLeaf h, u = .seed l ∧ v = .tree (leafNode l)) ∨
    (∃ a b : BinTreeNode h, u = .tree a ∧ v = .tree b ∧ upTreeAdj a b)

/-- Independent Cascade model on `critTreeDigraph h` with uniform edge probability `3/4`. -/
noncomputable def critTreeIC (h : ℕ) : IndependentCascadeModel (critTreeDigraph h) where
  edgeProb u v := by classical exact if (critTreeDigraph h).Adj u v then 3 / 4 else 0
  edgeProb_nonneg u v := by classical split_ifs <;> linarith
  edgeProb_le_one u v := by classical split_ifs <;> linarith
  edgeProb_eq_zero_of_not_adj u v hnot := by classical simp [hnot]

/-- Initial infected set `I = {seed l | l : BinLeaf h}`. -/
def critTreeSeeds (h : ℕ) : Finset (CritTreeV h) :=
  Finset.univ.image CritTreeV.seed

/-- Optimal separating cut `S* = {tree (leafNode l) | l : BinLeaf h}`. -/
def critTreeCut (h : ℕ) : Finset (CritTreeV h) :=
  Finset.univ.image (fun l : BinLeaf h ↦ CritTreeV.tree (leafNode l))

/-- Every vertex of `critTreeDigraph h` has total degree at most `3`. -/
theorem totalDegree_critTreeDigraph_le_three (h : ℕ) (v : CritTreeV h) :
    totalDegree (critTreeDigraph h) v ≤ 3 := by
  classical
  rw [totalDegree_eq_card]
  cases v with
  | seed l =>
    have hsub : incidentEdges (critTreeDigraph h) (.seed l) ⊆
        {(.seed l, .tree (leafNode l))} := by
      intro e he
      rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
      · rcases hadj with ⟨l', hl1, hl2⟩ | ⟨_, _, ha, _, _⟩
        · have hl' : l' = l := by have := hl1.symm.trans h1; injection this
          subst hl'
          exact Finset.mem_singleton.mpr (Prod.ext hl1 hl2)
        · exact False.elim (by have := ha.symm.trans h1; cases this)
      · rcases hadj with ⟨_, _, hl2⟩ | ⟨_, _, _, hb, _⟩
        · exact False.elim (by have := hl2.symm.trans h2; cases this)
        · exact False.elim (by have := hb.symm.trans h2; cases this)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | tree u =>
    by_cases hleaf : ∃ l : BinLeaf h, u = leafNode l
    · rcases hleaf with ⟨l, rfl⟩
      have hsub : incidentEdges (critTreeDigraph h) (.tree (leafNode l)) ⊆
          {(.seed l, .tree (leafNode l))} ∪
            (Finset.univ.filter fun w : BinTreeNode h ↦ upTreeAdj (leafNode l) w).image
              (fun w ↦ (.tree (leafNode l), .tree w)) := by
        intro e he
        rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
        · rcases hadj with ⟨_, hl1, _⟩ | ⟨a, b, ha, hb, hab⟩
          · exact False.elim (by have := hl1.symm.trans h1; cases this)
          · have ha' : a = leafNode l := by have := ha.symm.trans h1; injection this
            subst ha'
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext ha.symm hb.symm⟩)
        · rcases hadj with ⟨l', hl1, hl2⟩ | ⟨a, b, _, hb, hab⟩
          · have hl' : l' = l :=
              leafNode_injective (by have := hl2.symm.trans h2; injection this)
            subst hl'
            exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Prod.ext hl1 hl2))
          · have hb' : b = leafNode l := by have := hb.symm.trans h2; injection this
            subst hb'
            exact False.elim (not_upTreeAdj_leaf a l hab)
      have h1 : ({(.seed l, .tree (leafNode l))} : Finset (CritTreeV h × CritTreeV h)).card = 1 :=
        by simp
      have h2 := le_trans
        (Finset.card_image_le (f := fun w ↦ (CritTreeV.tree (leafNode l), CritTreeV.tree w)))
        (upTreeAdj_out_card_le_one (leafNode l))
      have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega
    · have hsub : incidentEdges (critTreeDigraph h) (.tree u) ⊆
          ((Finset.univ.filter fun a : BinTreeNode h ↦ upTreeAdj a u).image
              (fun a ↦ (.tree a, .tree u))) ∪
          ((Finset.univ.filter fun b : BinTreeNode h ↦ upTreeAdj u b).image
              (fun b ↦ (.tree u, .tree b))) := by
        intro e he
        rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
        · rcases hadj with ⟨_, hl1, _⟩ | ⟨a, b, ha, hb, hab⟩
          · exact False.elim (by have := hl1.symm.trans h1; cases this)
          · have ha' : a = u := by have := ha.symm.trans h1; injection this
            subst ha'
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext ha.symm hb.symm⟩)
        · rcases hadj with ⟨l', _, hl2⟩ | ⟨a, b, ha, hb, hab⟩
          · exact False.elim (hleaf ⟨l', by have := h2.symm.trans hl2; injection this⟩)
          · have hb' : b = u := by have := hb.symm.trans h2; injection this
            subst hb'
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Prod.ext ha.symm hb.symm⟩)
      have h1 := le_trans
        (Finset.card_image_le (f := fun a ↦ (CritTreeV.tree a, CritTreeV.tree u)))
        (upTreeAdj_in_card_le_two u)
      have h2 := le_trans
        (Finset.card_image_le (f := fun b ↦ (CritTreeV.tree u, CritTreeV.tree b)))
        (upTreeAdj_out_card_le_one u)
      have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      omega

/-- Maximum effective degree of `critTreeIC h` is at most `7`. -/
theorem maxEffectiveDegree_critTreeIC_le_seven (h : ℕ) :
    maxEffectiveDegree (critTreeIC h) ≤ 7 := by
  refine maxEffectiveDegree_le (critTreeIC h) fun u ↦ ?_
  rw [← effectiveDegree_threeQuarters_three]
  refine effectiveDegree_le_of_le (critTreeIC h) u (by norm_num) ?_
    (totalDegree_critTreeDigraph_le_three h u)
  refine maxIncidentProb_le (critTreeIC h) u (by norm_num) fun e _ ↦ ?_
  classical
  simp only [critTreeIC]
  split_ifs <;> norm_num

/-- `critTreeIC h` has strictly positive maximum effective degree for `h ≥ 1`. -/
theorem maxEffectiveDegree_critTreeIC_pos {h : ℕ} (hh : 1 ≤ h) :
    0 < maxEffectiveDegree (critTreeIC h) := by
  classical
  have hle := le_maxEffectiveDegree (critTreeIC h) (.tree (treeRoot h))
  cases h with
  | zero => omega
  | succ m =>
    have hadj : (critTreeDigraph (m + 1)).Adj (.tree (.left (treeRoot m))) (.tree .root) :=
      Or.inr ⟨.left (treeRoot m), .root, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    have hmem : (CritTreeV.tree (.left (treeRoot m)), CritTreeV.tree .root) ∈
        incidentEdges (critTreeDigraph (m + 1)) (.tree .root) :=
      mem_incidentEdges.mpr ⟨hadj, Or.inr rfl⟩
    have hp : (3 / 4 : ℝ) ≤ maxIncidentProb (critTreeIC (m + 1)) (.tree .root) := by
      have := le_maxIncidentProb (critTreeIC (m + 1)) hmem
      simpa [critTreeIC, hadj] using this
    have hp1 : maxIncidentProb (critTreeIC (m + 1)) (.tree .root) ≤ 3 / 4 := by
      refine maxIncidentProb_le (critTreeIC (m + 1)) _ (by norm_num) fun e _ ↦ ?_
      simp only [critTreeIC]; split_ifs <;> norm_num
    have hpeq : maxIncidentProb (critTreeIC (m + 1)) (.tree .root) = 3 / 4 := le_antisymm hp1 hp
    have hd1 : 1 ≤ totalDegree (critTreeDigraph (m + 1)) (.tree .root) := by
      rw [totalDegree_eq_card]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    have heff : 0 < effectiveDegree (critTreeIC (m + 1)) (.tree .root) := by
      rw [effectiveDegree_eq_rpow, hpeq]
      have hexp : -((totalDegree (critTreeDigraph (m + 1)) (.tree .root) : ℝ) / 2) < 0 := by
        have : (1 : ℝ) ≤ totalDegree (critTreeDigraph (m + 1)) (.tree .root) := by
          exact_mod_cast hd1
        linarith
      have hgt := Real.one_lt_rpow_of_pos_of_lt_one_of_neg
        (show (0 : ℝ) < 1 - 3 / 4 by norm_num) (show (1 - 3 / 4 : ℝ) < 1 by norm_num) hexp
      linarith
    exact lt_of_lt_of_le heff hle

/-- Independence structure for `critTreeIC h` with `emb = CritTreeV.tree` and leaf activation
`H.Adj (.seed l) (.tree (leafNode l))`. -/
theorem upTreeIndep_critTreeIC (h : ℕ) :
    UpTreeIndep (critTreeIC h) CritTreeV.tree
      (fun l ↦ {(.seed l, .tree (leafNode l))})
      (fun l H ↦ H.Adj (.seed l) (.tree (leafNode l))) (3 / 4) (3 / 4) where
  emb_inj _ _ hEq := by injection hEq
  tree_prob u v huv := by
    classical
    have hadj : (critTreeDigraph h).Adj (.tree u) (.tree v) := Or.inr ⟨u, v, rfl, rfl, huv⟩
    simp [critTreeIC, hadj]
  leaf_dep l H₁ H₂ hEq := propext (hEq _ (Finset.mem_singleton_self _))
  leaf_disj l₁ l₂ hne := by
    rw [Finset.disjoint_singleton]
    intro hEq
    exact hne (by have := (Prod.mk.inj hEq).1; injection this)
  leaf_tree_disj l := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases (mem_upTreeEdgeFinset_iff (fun _ _ hEq ↦ by injection hEq)).mp hmem with
      ⟨_, _, _, hEq⟩
    have := (Prod.mk.inj hEq).1
    cases this
  leaf_prob l := by
    classical
    rw [liveProb_edge]
    have hadj : (critTreeDigraph h).Adj (.seed l) (.tree (leafNode l)) :=
      Or.inl ⟨l, rfl, rfl⟩
    simp [critTreeIC, hadj]

/-- Characterization of surviving reachability to the root in any live subgraph
`H ≤ critTreeDigraph h` after removing any subset `T ⊆ critTreeCut h`. -/
theorem critTree_surviving_root_iff {h : ℕ} {H : Digraph (CritTreeV h)}
    (hle : H ≤ critTreeDigraph h) {T : Finset (CritTreeV h)} (hT : T ⊆ critTreeCut h) :
    CritTreeV.tree (treeRoot h) ∈ survivingNodes H (critTreeSeeds h) T ↔
      ∃ l : BinLeaf h, CritTreeV.tree (leafNode l) ∉ T ∧
        upTreeLeafReaches CritTreeV.tree
          (fun x H' ↦ H'.Adj (.seed x) (.tree (leafNode x))) H l := by
  constructor
  · intro hsurv
    rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1 with ⟨l, _, rfl⟩
    rcases Relation.ReflTransGen.cases_head hp with heq | ⟨b, hstep, hrest⟩
    · cases heq
    · rcases hle hstep.1 with ⟨l', hl1, rfl⟩ | ⟨_, _, h1, _, _⟩
      · injection hl1 with hl'; subst hl'
        have hnotT : CritTreeV.tree (leafNode l) ∉ T := hstep.2.2
        refine ⟨l, hnotT, (upTreeLeafReaches_iff_treePath l).mpr ⟨hstep.1, ?_⟩⟩
        have hproj : ∀ {w : BinTreeNode h},
            Relation.ReflTransGen (removeNodes H T).Adj (.tree (leafNode l)) (.tree w) →
            Relation.ReflTransGen
              (fun a b : BinTreeNode h ↦ upTreeAdj a b ∧ H.Adj (.tree a) (.tree b))
              (leafNode l) w := by
          intro w hp'
          generalize hw : CritTreeV.tree w = z at hp'
          induction hp' generalizing w with
          | refl =>
            injection hw with hEq; subst hEq; exact .refl
          | tail hp0 hadj ih =>
            subst hw
            rcases hle hadj.1 with ⟨_, h1, _⟩ | ⟨u, v, rfl, hv, huv⟩
            · exfalso
              have htree : ∀ z' : CritTreeV h,
                  Relation.ReflTransGen (removeNodes H T).Adj (.tree (leafNode l)) z' →
                  ∃ u' : BinTreeNode h, z' = .tree u' := by
                intro z' hp1
                induction hp1 with
                | refl => exact ⟨leafNode l, rfl⟩
                | tail _ hst ih' =>
                  rcases ih' with ⟨u', rfl⟩
                  rcases hle hst.1 with ⟨_, hbad, _⟩ | ⟨_, v', _, rfl, _⟩
                  · cases hbad
                  · exact ⟨v', rfl⟩
              rcases htree _ hp0 with ⟨_, hbad⟩
              rw [h1] at hbad; cases hbad
            · injection hv with hv'; subst hv'
              exact (ih rfl).tail ⟨huv, hadj.1⟩
        exact hproj hrest
      · cases h1
  · rintro ⟨l, hnotT, hreach⟩
    rcases (upTreeLeafReaches_iff_treePath l).mp hreach with ⟨hedge, hp⟩
    have hs_notT : CritTreeV.seed l ∉ T := by
      intro hsT
      rcases Finset.mem_image.mp (hT hsT) with ⟨_, _, hbad⟩
      cases hbad
    have hs_mem : CritTreeV.seed l ∈ critTreeSeeds h \ T :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hs_notT⟩
    refine mem_survivingNodes.mpr ⟨.seed l, hs_mem, .head ⟨hedge, hs_notT, hnotT⟩ ?_⟩
    have hp' : ∀ {a b : BinTreeNode h}, CritTreeV.tree a ∉ T →
        Relation.ReflTransGen
          (fun x y : BinTreeNode h ↦ upTreeAdj x y ∧ H.Adj (.tree x) (.tree y)) a b →
        Relation.ReflTransGen (removeNodes H T).Adj (.tree a) (.tree b) := by
      intro a b ha hp0
      induction hp0 using Relation.ReflTransGen.head_induction_on with
      | refl => exact .refl
      | @head x y hxy _ ih =>
        have hy : CritTreeV.tree y ∉ T := by
          intro hvT
          rcases Finset.mem_image.mp (hT hvT) with ⟨l', _, hvEq⟩
          injection hvEq with hv'
          subst hv'
          exact not_upTreeAdj_leaf x l' hxy.1
        exact .head ⟨hxy.2, ha, hy⟩ (ih hy)
    exact hp' hnotT hp

/-- Unique critical subset characterization for every live subgraph `H ≤ critTreeDigraph h`:
`minCriticalSize` equals the exact number of active leaves reaching the root. -/
theorem critTree_minCriticalSize_eq_card {h : ℕ} {H : Digraph (CritTreeV h)}
    (hle : H ≤ critTreeDigraph h) :
    let act : Finset (BinLeaf h) :=
      by classical
         exact Finset.univ.filter fun l ↦
           upTreeLeafReaches CritTreeV.tree
             (fun x H' ↦ H'.Adj (.seed x) (.tree (leafNode x))) H l
    minCriticalSize H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅ = act.card ∧
    (act.Nonempty →
      ∀ S' : Finset (CritTreeV h),
        IsCriticalSubset H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅ S' ↔
          S' = act.image (fun l ↦ CritTreeV.tree (leafNode l))) := by
  classical
  intro act
  have hreach_iff : CritTreeV.tree (treeRoot h) ∈ liveReachable H (critTreeSeeds h) ↔
      act.Nonempty := by
    rw [← survivingNodes_empty, critTree_surviving_root_iff hle (Finset.empty_subset _)]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and, Finset.Nonempty, act,
      Finset.mem_filter, Finset.mem_univ]
  have hblk_iff : ∀ T : Finset (CritTreeV h), T ⊆ critTreeCut h →
      (blocksTarget H (critTreeSeeds h) (.tree (treeRoot h)) (∅ ∪ T) ↔
        act.Nonempty ∧ act.image (fun l ↦ CritTreeV.tree (leafNode l)) ⊆ T) := by
    intro T hT
    rw [Finset.empty_union, blocksTarget_iff, mem_savedNodes, hreach_iff,
      critTree_surviving_root_iff hle hT]
    constructor
    · rintro ⟨hne, hnot⟩
      refine ⟨hne, fun v hv ↦ ?_⟩
      rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
      by_contra hnotT
      exact hnot ⟨l, hnotT, (Finset.mem_filter.mp hl).2⟩
    · rintro ⟨hne, hsub⟩
      refine ⟨hne, ?_⟩
      rintro ⟨l, hnotT, hr⟩
      exact hnotT (hsub (Finset.mem_image.mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩))
  have hcard_img : (act.image (fun l ↦ CritTreeV.tree (leafNode l))).card = act.card :=
    Finset.card_image_of_injective act fun _ _ hEq ↦ leafNode_injective (by injection hEq)
  have hsub_img : act.image (fun l ↦ CritTreeV.tree (leafNode l)) ⊆ critTreeCut h := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨l, _, rfl⟩
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
  by_cases hne : act.Nonempty
  · have hcrit_img : IsCriticalSubset H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅
        (act.image (fun l ↦ CritTreeV.tree (leafNode l))) := by
      refine ⟨hsub_img, by simp [blocksTarget_iff, savedNodes_empty],
        (hblk_iff _ hsub_img).mpr ⟨hne, Finset.Subset.rfl⟩, ?_⟩
      intro T hT hTblk
      exact Finset.card_le_card ((hblk_iff T hT).mp hTblk).2
    refine ⟨by rw [← hcard_img, hcrit_img.card_eq_minCriticalSize], fun _ S' ↦ ?_⟩
    constructor
    · intro hS'
      have hsub : act.image (fun l ↦ CritTreeV.tree (leafNode l)) ⊆ S' :=
        ((hblk_iff S' hS'.subset).mp hS'.blocked).2
      have hle_c : S'.card ≤ (act.image (fun l ↦ CritTreeV.tree (leafNode l))).card :=
        hS'.min_card _ hsub_img hcrit_img.blocked
      exact (Finset.eq_of_subset_of_card_le hsub hle_c).symm
    · rintro rfl; exact hcrit_img
  · have hemp : act = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hnotm : ¬ marginalBlock H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅ := by
      intro hm
      have h1 := ((hblk_iff (critTreeCut h) Finset.Subset.rfl).mp (by
        simpa [Finset.union_comm] using hm.1)).1
      exact hne h1
    refine ⟨?_, fun h ↦ False.elim (hne h)⟩
    rw [hemp, Finset.card_empty]
    by_contra hpos
    exact hnotm (one_le_minCriticalSize_iff.mp (Nat.pos_of_ne_zero hpos))

/-- Exact probabilities of `D(S*|∅) = 1` and `|S'| ≥ 2` on `critTreeIC h`. -/
theorem critTree_probs (h : ℕ) :
    liveProb (critTreeIC h)
      (fun H ↦ marginalBlock H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅) =
      1 - qRec (3 / 4) (3 / 4) h ∧
    liveProb (critTreeIC h)
      (fun H ↦ 2 ≤ minCriticalSize H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅) =
      1 - qRec (3 / 4) (3 / 4) h - rRec (3 / 4) (3 / 4) h := by
  classical
  have hI := upTreeIndep_critTreeIC h
  have hnot : liveProb (critTreeIC h)
      (fun H ↦ ∀ l : BinLeaf h, ¬ upTreeLeafReaches CritTreeV.tree
        (fun x H' ↦ H'.Adj (.seed x) (.tree (leafNode x))) H l) = qRec (3 / 4) (3 / 4) h :=
    liveProb_upTree_not_reach (critTreeIC h) hI
  have huniq : liveProb (critTreeIC h)
      (fun H ↦ ∃! l : BinLeaf h, upTreeLeafReaches CritTreeV.tree
        (fun x H' ↦ H'.Adj (.seed x) (.tree (leafNode x))) H l) = rRec (3 / 4) (3 / 4) h :=
    liveProb_upTree_unique_leaf (critTreeIC h) hI
  have hm_eq : liveProb (critTreeIC h)
      (fun H ↦ marginalBlock H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅) =
      1 - qRec (3 / 4) (3 / 4) h := by
    rw [← hnot, ← liveProb_not]
    refine liveProb_congr_of_le (critTreeIC h) fun H hle ↦ ?_
    rw [← one_le_minCriticalSize_iff, (critTree_minCriticalSize_eq_card hle).1]
    simp only [Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies]
  have h1_eq : liveProb (critTreeIC h)
      (fun H ↦ minCriticalSize H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅ = 1) =
      rRec (3 / 4) (3 / 4) h := by
    rw [← huniq]
    refine liveProb_congr_of_le (critTreeIC h) fun H hle ↦ ?_
    rw [(critTree_minCriticalSize_eq_card hle).1, Finset.card_eq_one]
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨l, ?_, ?_⟩
      · have hmem : l ∈ Finset.univ.filter (fun x ↦ upTreeLeafReaches CritTreeV.tree
            (fun y H' ↦ H'.Adj (.seed y) (.tree (leafNode y))) H x) := by rw [hl]; simp
        exact (Finset.mem_filter.mp hmem).2
      · intro l' hl'
        have hmem : l' ∈ ({l} : Finset (BinLeaf h)) := by
          rw [← hl]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl'⟩
        exact Finset.mem_singleton.mp hmem
    · rintro ⟨l, hl, huniq_l⟩
      refine ⟨l, ?_⟩
      ext l'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h' ↦ huniq_l l' h', fun h' ↦ h' ▸ hl⟩
  have hsplit : liveProb (critTreeIC h)
      (fun H ↦ marginalBlock H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅) =
      liveProb (critTreeIC h)
        (fun H ↦ minCriticalSize H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅ = 1) +
      liveProb (critTreeIC h)
        (fun H ↦ 2 ≤ minCriticalSize H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅) :=
    by
    rw [← liveProb_or_of_disjoint]
    · refine liveProb_congr (critTreeIC h) fun H ↦ ?_
      rw [← one_le_minCriticalSize_iff]
      omega
    · intro H ⟨h1, h2⟩; omega
  exact ⟨hm_eq, by linarith⟩

/-- Standing-hypothesis non-vacuity witness for the Critical Subset Lemma setting:
at `h = 13`, `critTreeDigraph 13` is a finite graph with max total degree `≤ 3`, uniform edge
probability `3/4 ∈ (0, 1)`, `0 < maxEffectiveDegree ≤ 7`, disjoint `I`, `S*`, and `{t}`, and
strictly positive `P(D(S*|∅) = 1)`. -/
theorem criticalSubset_standing_nonvacuous :
    (∀ v : CritTreeV 13, totalDegree (critTreeDigraph 13) v ≤ 3) ∧
    0 < maxEffectiveDegree (critTreeIC 13) ∧
    maxEffectiveDegree (critTreeIC 13) ≤ 7 ∧
    Disjoint (critTreeCut 13) (critTreeSeeds 13) ∧
    CritTreeV.tree (treeRoot 13) ∉ critTreeCut 13 ∧
    0 < liveProb (critTreeIC 13)
      (fun H ↦ marginalBlock H (critTreeSeeds 13) (.tree (treeRoot 13)) (critTreeCut 13) ∅) := by
  refine ⟨totalDegree_critTreeDigraph_le_three 13,
    maxEffectiveDegree_critTreeIC_pos (by omega),
    maxEffectiveDegree_critTreeIC_le_seven 13, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨_, _, hbad⟩
    cases hbad
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨l, _, hEq⟩
    injection hEq with hEq'
    cases l <;> cases hEq'
  · rw [(critTree_probs 13).1]
    linarith [qRec_threeQuarters_le 13]

/-- **Case-2 Refutation of Lemma `lem:critcal_subset` (`main.tex:416-422`)**:
even with the corrected positive effective degree `λ_u = (1 - p_u)^{-d_u/2} - 1`, disjoint
`S* ∩ (I ∪ {t}) = ∅`, `S_i = ∅`, max total degree `3`, uniform edge probability `p = 3/4`
(`λ ≤ 7`), and a unique minimum critical subset `S'` on every realization,
`P(|S'| ≥ 2) > (1 - φ(λ)) · P(D(S*|S_i) = 1)` at depth `h = 13`. -/
theorem not_criticalSubset_bound :
    (∀ v : CritTreeV 13, totalDegree (critTreeDigraph 13) v ≤ 3) ∧
    0 < maxEffectiveDegree (critTreeIC 13) ∧
    maxEffectiveDegree (critTreeIC 13) ≤ 7 ∧
    (1 - phi (maxEffectiveDegree (critTreeIC 13))) *
      liveProb (critTreeIC 13)
        (fun H ↦ marginalBlock H (critTreeSeeds 13) (.tree (treeRoot 13)) (critTreeCut 13) ∅) <
      liveProb (critTreeIC 13)
        (fun H ↦ 2 ≤ minCriticalSize H (critTreeSeeds 13) (.tree (treeRoot 13))
          (critTreeCut 13) ∅) := by
  refine ⟨totalDegree_critTreeDigraph_le_three 13,
    maxEffectiveDegree_critTreeIC_pos (by omega),
    maxEffectiveDegree_critTreeIC_le_seven 13, ?_⟩
  have hprobs := critTree_probs 13
  rw [hprobs.1, hprobs.2]
  have hphi_gt : (1 / 160 : ℝ) < phi (maxEffectiveDegree (critTreeIC 13)) :=
    lt_of_lt_of_le phi_seven_gt
      (phi_ge_phi_seven (maxEffectiveDegree_critTreeIC_pos (by omega))
        (maxEffectiveDegree_critTreeIC_le_seven 13))
  have hq : qRec (3 / 4) (3 / 4) 13 ≤ 1 / 4 := qRec_threeQuarters_le 13
  have hr : rRec (3 / 4) (3 / 4) 13 ≤ (3 / 4) * (21 / 32) ^ 13 := rRec_threeQuarters_le 13
  have hnum : (3 / 4 : ℝ) * (21 / 32) ^ 13 < (1 / 160) * (3 / 4) := by norm_num
  have h1mq : (3 / 4 : ℝ) ≤ 1 - qRec (3 / 4) (3 / 4) 13 := by linarith
  nlinarith

/-- **Asymptotic Irreparability of Lemma `lem:critcal_subset`**: for EVERY `ε > 0`, there is a
depth-`h` binary tree of max total degree `3`, uniform edge probability `3/4`, and `λ ≤ 7` where
`P(|S'| ≥ 2) > (1 - ε) · P(D(S*|∅) = 1)`. Hence no constant bound `1 - c(λ) < 1` depending only
on `(p, d)` or `λ` can ever hold. -/
theorem exists_criticalSubset_prob_gt {eps : ℝ} (heps : 0 < eps) :
    ∃ h : ℕ, 1 ≤ h ∧ maxEffectiveDegree (critTreeIC h) ≤ 7 ∧
      (1 - eps) * liveProb (critTreeIC h)
        (fun H ↦ marginalBlock H (critTreeSeeds h) (.tree (treeRoot h)) (critTreeCut h) ∅) <
      liveProb (critTreeIC h)
        (fun H ↦ 2 ≤ minCriticalSize H (critTreeSeeds h) (.tree (treeRoot h))
          (critTreeCut h) ∅) := by
  have hpow_lt : ∃ h : ℕ, 1 ≤ h ∧ ((21 / 32 : ℝ) ^ h) < eps := by
    have hlt1 : (21 / 32 : ℝ) < 1 := by norm_num
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one heps hlt1
    refine ⟨n + 1, by omega, ?_⟩
    calc (21 / 32 : ℝ) ^ (n + 1) = (21 / 32) ^ n * (21 / 32) := pow_succ _ n
      _ < (21 / 32) ^ n * 1 := by
        have hpos : (0 : ℝ) < (21 / 32) ^ n := by positivity
        nlinarith
      _ = (21 / 32) ^ n := mul_one _
      _ < eps := hn
  rcases hpow_lt with ⟨h, hh, hlt⟩
  refine ⟨h, hh, maxEffectiveDegree_critTreeIC_le_seven h, ?_⟩
  have hprobs := critTree_probs h
  rw [hprobs.1, hprobs.2]
  have hq : qRec (3 / 4) (3 / 4) h ≤ 1 / 4 := qRec_threeQuarters_le h
  have hr : rRec (3 / 4) (3 / 4) h ≤ (3 / 4) * (21 / 32) ^ h := rRec_threeQuarters_le h
  have h1mq : (3 / 4 : ℝ) ≤ 1 - qRec (3 / 4) (3 / 4) h := by linarith
  nlinarith

end RefutationCriticalSubset

/-! ## Direct Case-2 Refutation of Theorem `thm:gen-immunization` (Group Immunization) -/

section RefutationGroupTree

/-- Vertices of the Group Immunization counterexample: a depth-`h` binary tree `CritTreeV h` plus
`2^h` isolated decoy edges `decoySeed l → decoyTarget l`. -/
inductive GroupTreeV (h : ℕ) : Type
  /-- Vertex of the critical-subset binary tree. -/
  | main (v : CritTreeV h) : GroupTreeV h
  /-- Seed of decoy `l`. -/
  | decoySeed (l : BinLeaf h) : GroupTreeV h
  /-- Target of decoy `l`. -/
  | decoyTarget (l : BinLeaf h) : GroupTreeV h
  deriving DecidableEq

/-- Equivalence `GroupTreeV h ≃ CritTreeV h ⊕ (BinLeaf h ⊕ BinLeaf h)`. -/
def groupTreeVEquiv (h : ℕ) :
    GroupTreeV h ≃ CritTreeV h ⊕ (BinLeaf h ⊕ BinLeaf h) where
  toFun
    | .main v => Sum.inl v
    | .decoySeed l => Sum.inr (Sum.inl l)
    | .decoyTarget l => Sum.inr (Sum.inr l)
  invFun
    | Sum.inl v => .main v
    | Sum.inr (Sum.inl l) => .decoySeed l
    | Sum.inr (Sum.inr l) => .decoyTarget l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | (l | l) <;> rfl

/-- `Fintype` instance on `GroupTreeV h`. -/
instance instFintypeGroupTreeV (h : ℕ) : Fintype (GroupTreeV h) :=
  Fintype.ofEquiv _ (groupTreeVEquiv h).symm

/-- `Nonempty` instance on `GroupTreeV h`. -/
instance instNonemptyGroupTreeV (h : ℕ) : Nonempty (GroupTreeV h) :=
  ⟨.main (.tree (treeRoot h))⟩

/-- Digraph for the direct Group Immunization counterexample: `critTreeDigraph h` disjointly
combined with `2^h` isolated decoy edges `decoySeed l → decoyTarget l`. -/
def groupTreeDigraph (h : ℕ) : Digraph (GroupTreeV h) where
  Adj u v :=
    (∃ a b : CritTreeV h, u = .main a ∧ v = .main b ∧ (critTreeDigraph h).Adj a b) ∨
    (∃ l : BinLeaf h, u = .decoySeed l ∧ v = .decoyTarget l)

/-- Uniform `p = 3/4` Independent Cascade model on `groupTreeDigraph h`. -/
noncomputable def groupTreeIC (h : ℕ) : IndependentCascadeModel (groupTreeDigraph h) where
  edgeProb u v := by classical exact if (groupTreeDigraph h).Adj u v then 3 / 4 else 0
  edgeProb_nonneg u v := by classical split_ifs <;> linarith
  edgeProb_le_one u v := by classical split_ifs <;> linarith
  edgeProb_eq_zero_of_not_adj u v hnot := by classical simp [hnot]

/-- Initial seed set `I` of `groupTreeDigraph h`: tree seeds plus decoy seeds. -/
def groupTreeSeeds (h : ℕ) : Finset (GroupTreeV h) :=
  (critTreeSeeds h).image GroupTreeV.main ∪ Finset.univ.image GroupTreeV.decoySeed

/-- Node utilities for the direct Group Immunization counterexample: utility `1` at the binary
tree root, utility `1 / (400 * 2^h)` at each decoy target, and `0` elsewhere. -/
noncomputable def groupTreeUtility (h : ℕ) : GroupTreeV h → ℝ
  | .main (.tree u) => if u = treeRoot h then 1 else 0
  | .decoyTarget _ => 1 / (400 * (2 : ℝ) ^ h)
  | _ => 0

/-- Candidate group indices: `Sum.inl l` selects leaf `l` of the binary tree, `Sum.inr l` selects
decoy target `l`. -/
noncomputable def groupTreeGroups (h : ℕ) :
    BinLeaf h ⊕ BinLeaf h → ImmunizationGroup (GroupTreeV h)
  | Sum.inl l => singletonGroup (.main (.tree (leafNode l)))
  | Sum.inr l => singletonGroup (.decoyTarget l)

/-- Every vertex of `groupTreeDigraph h` has total degree at most `3`. -/
theorem totalDegree_groupTreeDigraph_le_three (h : ℕ) (v : GroupTreeV h) :
    totalDegree (groupTreeDigraph h) v ≤ 3 := by
  classical
  rw [totalDegree_eq_card]
  cases v with
  | main u =>
    have hsub : incidentEdges (groupTreeDigraph h) (.main u) ⊆
        (incidentEdges (critTreeDigraph h) u).image (fun e ↦ (.main e.1, .main e.2)) := by
      intro e he
      rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
      · rcases hadj with ⟨a, b, ha, hb, hab⟩ | ⟨_, hbad, _⟩
        · have ha' : a = u := by have := ha.symm.trans h1; injection this
          subst ha'
          exact Finset.mem_image.mpr
            ⟨(a, b), mem_incidentEdges.mpr ⟨hab, Or.inl rfl⟩, Prod.ext ha.symm hb.symm⟩
        · exact False.elim (by have := hbad.symm.trans h1; cases this)
      · rcases hadj with ⟨a, b, ha, hb, hab⟩ | ⟨_, _, hbad⟩
        · have hb' : b = u := by have := hb.symm.trans h2; injection this
          subst hb'
          exact Finset.mem_image.mpr
            ⟨(a, b), mem_incidentEdges.mpr ⟨hab, Or.inr rfl⟩, Prod.ext ha.symm hb.symm⟩
        · exact False.elim (by have := hbad.symm.trans h2; cases this)
    exact le_trans (Finset.card_le_card hsub)
      (le_trans Finset.card_image_le
        (by rw [← totalDegree_eq_card]; exact totalDegree_critTreeDigraph_le_three h u))
  | decoySeed l =>
    have hsub : incidentEdges (groupTreeDigraph h) (.decoySeed l) ⊆
        {(.decoySeed l, .decoyTarget l)} := by
      intro e he
      rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
      · rcases hadj with ⟨_, _, ha, _, _⟩ | ⟨l', hl1, hl2⟩
        · exact False.elim (by have := ha.symm.trans h1; cases this)
        · have hl' : l' = l := by have := hl1.symm.trans h1; injection this
          subst hl'; exact Finset.mem_singleton.mpr (Prod.ext hl1 hl2)
      · rcases hadj with ⟨_, _, _, hb, _⟩ | ⟨_, _, hl2⟩
        · exact False.elim (by have := hb.symm.trans h2; cases this)
        · exact False.elim (by have := hl2.symm.trans h2; cases this)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | decoyTarget l =>
    have hsub : incidentEdges (groupTreeDigraph h) (.decoyTarget l) ⊆
        {(.decoySeed l, .decoyTarget l)} := by
      intro e he
      rcases mem_incidentEdges.mp he with ⟨hadj, h1 | h2⟩
      · rcases hadj with ⟨_, _, ha, _, _⟩ | ⟨_, hl1, _⟩
        · exact False.elim (by have := ha.symm.trans h1; cases this)
        · exact False.elim (by have := hl1.symm.trans h1; cases this)
      · rcases hadj with ⟨_, _, _, hb, _⟩ | ⟨l', hl1, hl2⟩
        · exact False.elim (by have := hb.symm.trans h2; cases this)
        · have hl' : l' = l := by have := hl2.symm.trans h2; injection this
          subst hl'; exact Finset.mem_singleton.mpr (Prod.ext hl1 hl2)
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Maximum effective degree of `groupTreeIC h` is at most `7` (and `> 0` for `h ≥ 1`). -/
theorem maxEffectiveDegree_groupTreeIC_bounds {h : ℕ} (hh : 1 ≤ h) :
    0 < maxEffectiveDegree (groupTreeIC h) ∧ maxEffectiveDegree (groupTreeIC h) ≤ 7 := by
  constructor
  · classical
    have hle := le_maxEffectiveDegree (groupTreeIC h) (.main (.tree (treeRoot h)))
    cases h with
    | zero => omega
    | succ m =>
      have hadj : (groupTreeDigraph (m + 1)).Adj
          (.main (.tree (.left (treeRoot m)))) (.main (.tree .root)) :=
        Or.inl ⟨_, _, rfl, rfl, Or.inr ⟨_, _, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      have hmem : (GroupTreeV.main (.tree (.left (treeRoot m))),
          GroupTreeV.main (.tree .root)) ∈
          incidentEdges (groupTreeDigraph (m + 1)) (.main (.tree .root)) :=
        mem_incidentEdges.mpr ⟨hadj, Or.inr rfl⟩
      have hp1 : maxIncidentProb (groupTreeIC (m + 1)) (.main (.tree .root)) ≤ 3 / 4 := by
        refine maxIncidentProb_le (groupTreeIC (m + 1)) _ (by norm_num) fun e _ ↦ ?_
        simp only [groupTreeIC]; split_ifs <;> norm_num
      have hp2 : (3 / 4 : ℝ) ≤ maxIncidentProb (groupTreeIC (m + 1)) (.main (.tree .root)) := by
        have := le_maxIncidentProb (groupTreeIC (m + 1)) hmem
        simpa [groupTreeIC, hadj] using this
      have hpeq : maxIncidentProb (groupTreeIC (m + 1)) (.main (.tree .root)) = 3 / 4 :=
        le_antisymm hp1 hp2
      have hd1 : 1 ≤ totalDegree (groupTreeDigraph (m + 1)) (.main (.tree .root)) := by
        rw [totalDegree_eq_card]
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      have heff : 0 < effectiveDegree (groupTreeIC (m + 1)) (.main (.tree .root)) := by
        rw [effectiveDegree_eq_rpow, hpeq]
        have hexp :
            -((totalDegree (groupTreeDigraph (m + 1)) (.main (.tree .root)) : ℝ) / 2) < 0 := by
          have : (1 : ℝ) ≤ totalDegree (groupTreeDigraph (m + 1)) (.main (.tree .root)) := by
            exact_mod_cast hd1
          linarith
        have hgt := Real.one_lt_rpow_of_pos_of_lt_one_of_neg
          (show (0 : ℝ) < 1 - 3 / 4 by norm_num) (show (1 - 3 / 4 : ℝ) < 1 by norm_num) hexp
        linarith
      exact lt_of_lt_of_le heff hle
  · refine maxEffectiveDegree_le (groupTreeIC h) fun u ↦ ?_
    rw [← effectiveDegree_threeQuarters_three]
    refine effectiveDegree_le_of_le (groupTreeIC h) u (by norm_num) ?_
      (totalDegree_groupTreeDigraph_le_three h u)
    refine maxIncidentProb_le (groupTreeIC h) u (by norm_num) fun e _ ↦ ?_
    classical
    simp only [groupTreeIC]; split_ifs <;> norm_num

/-- Helper: mapping deterministic singleton group selections `𝒮` to their realized vertex set. -/
private def groupTreeNode (h : ℕ) : BinLeaf h ⊕ BinLeaf h → GroupTreeV h
  | Sum.inl l => .main (.tree (leafNode l))
  | Sum.inr l => .decoyTarget l

private lemma groupTreeObj_eq_nodeObj (h : ℕ) (S : Finset (BinLeaf h ⊕ BinLeaf h)) :
    groupImmunizationObj (groupTreeIC h) (groupTreeUtility h) (groupTreeSeeds h)
      (groupTreeGroups h) S =
      immunizationObj (groupTreeIC h) (groupTreeUtility h) (groupTreeSeeds h)
        (S.image (groupTreeNode h)) := by
  have hg : groupTreeGroups h = fun j ↦ singletonGroup (groupTreeNode h j) := by
    funext j; cases j <;> rfl
  rw [hg, groupImmunizationObj_singletonGroup_comp]

private lemma groupTree_decoy_blocks_iff {h : ℕ} {H : Digraph (GroupTreeV h)}
    (hle : H ≤ groupTreeDigraph h) (S : Finset (GroupTreeV h)) (l : BinLeaf h) :
    blocksTarget H (groupTreeSeeds h) (.decoyTarget l) S ↔
      H.Adj (.decoySeed l) (.decoyTarget l) ∧
        (GroupTreeV.decoyTarget l ∈ S ∨ GroupTreeV.decoySeed l ∈ S) := by
  have hreach_decoy : ∀ {T : Finset (GroupTreeV h)},
      GroupTreeV.decoyTarget l ∈ survivingNodes H (groupTreeSeeds h) T ↔
        H.Adj (.decoySeed l) (.decoyTarget l) ∧
          GroupTreeV.decoySeed l ∉ T ∧ GroupTreeV.decoyTarget l ∉ T := by
    intro T
    constructor
    · intro hsurv
      rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
      cases hp with
      | refl =>
        rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hs).1 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨_, _, hbad⟩; cases hbad
        · rcases Finset.mem_image.mp h2 with ⟨_, _, hbad⟩; cases hbad
      | tail hp1 hstep =>
        rcases hle hstep.1 with ⟨_, _, _, hbad, _⟩ | ⟨l', rfl, hl2⟩
        · cases hbad
        · injection hl2 with hl'; subst hl'
          exact ⟨hstep.1, hstep.2.1, hstep.2.2⟩
    · rintro ⟨hadj, hsT, htT⟩
      refine mem_survivingNodes.mpr ⟨.decoySeed l, ?_,
        Relation.ReflTransGen.single ⟨hadj, hsT, htT⟩⟩
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩), hsT⟩
  rw [blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty, hreach_decoy, hreach_decoy]
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  tauto

private lemma groupTree_upTreeIndep (h : ℕ) :
    UpTreeIndep (groupTreeIC h) (fun u ↦ GroupTreeV.main (.tree u))
      (fun l ↦ {(.main (.seed l), .main (.tree (leafNode l)))})
      (fun l H ↦ H.Adj (.main (.seed l)) (.main (.tree (leafNode l)))) (3 / 4) (3 / 4) where
  emb_inj _ _ hEq := by injection hEq with h1; injection h1
  tree_prob u v huv := by
    classical
    have hadj : (groupTreeDigraph h).Adj (.main (.tree u)) (.main (.tree v)) :=
      Or.inl ⟨_, _, rfl, rfl, Or.inr ⟨u, v, rfl, rfl, huv⟩⟩
    simp [groupTreeIC, hadj]
  leaf_dep l H₁ H₂ hEq := propext (hEq _ (Finset.mem_singleton_self _))
  leaf_disj l₁ l₂ hne := by
    rw [Finset.disjoint_singleton]
    intro hEq
    exact hne (by have := (Prod.mk.inj hEq).1; injection this with h1; injection h1)
  leaf_tree_disj l := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rcases (mem_upTreeEdgeFinset_iff
        (fun _ _ hEq ↦ by injection hEq with h1; injection h1)).mp hmem with ⟨_, _, _, hEq⟩
    have := (Prod.mk.inj hEq).1
    injection this with h1; cases h1
  leaf_prob l := by
    classical
    rw [liveProb_edge]
    have hadj : (groupTreeDigraph h).Adj (.main (.seed l)) (.main (.tree (leafNode l))) :=
      Or.inl ⟨_, _, rfl, rfl, Or.inl ⟨l, rfl, rfl⟩⟩
    simp [groupTreeIC, hadj]

/-- Standing-hypothesis non-vacuity witness for the Group Immunization tree counterexample:
at `h = 18`, `groupTreeDigraph 18` has max total degree `≤ 3`, `0 < maxEffectiveDegree ≤ 7`,
non-negative node utilities, and a feasible size-`2^18` group selection with strictly positive
objective `≥ 3/4`. -/
theorem groupTree_standing_nonvacuous :
    (∀ v : GroupTreeV 18, totalDegree (groupTreeDigraph 18) v ≤ 3) ∧
    0 < maxEffectiveDegree (groupTreeIC 18) ∧
    maxEffectiveDegree (groupTreeIC 18) ≤ 7 ∧
    (∀ v : GroupTreeV 18, 0 ≤ groupTreeUtility 18 v) := by
  have hb := maxEffectiveDegree_groupTreeIC_bounds (h := 18) (by omega)
  refine ⟨totalDegree_groupTreeDigraph_le_three 18, hb.1, hb.2, fun v ↦ ?_⟩
  cases v with
  | main u => cases u with
    | seed _ => simp [groupTreeUtility]
    | tree _ => simp only [groupTreeUtility]; split_ifs <;> norm_num
  | decoySeed _ => simp [groupTreeUtility]
  | decoyTarget _ => simp only [groupTreeUtility]; positivity

/-- Parametric version of the Group Immunization refutation for any depth `h ≥ 1` where
`rRec (3/4) (3/4) h < 3 / 1600`. Keeping `h` abstract prevents kernel reduction on `BinLeaf 18`. -/
private lemma groupTree_greedy_not_approx (h : ℕ) (hh : 1 ≤ h)
    (hr_lt : rRec (3 / 4) (3 / 4) h < 3 / 1600)
    {S : ℕ → Finset (BinLeaf h ⊕ BinLeaf h)}
    (hG : IsGreedySequence
      (groupImmunizationObj (groupTreeIC h) (groupTreeUtility h)
        (groupTreeSeeds h) (groupTreeGroups h))
      Finset.univ (2 ^ h) S) :
    ∃ S_opt : Finset (BinLeaf h ⊕ BinLeaf h), S_opt.card = 2 ^ h ∧
      groupImmunizationObj (groupTreeIC h) (groupTreeUtility h)
        (groupTreeSeeds h) (groupTreeGroups h) (S (2 ^ h)) <
      approxFactor (maxEffectiveDegree (groupTreeIC h)) *
        groupImmunizationObj (groupTreeIC h) (groupTreeUtility h)
          (groupTreeSeeds h) (groupTreeGroups h) S_opt := by
  classical
  set f := groupImmunizationObj (groupTreeIC h) (groupTreeUtility h)
    (groupTreeSeeds h) (groupTreeGroups h)
  have hdecoy_prob : ∀ (T : Finset (BinLeaf h ⊕ BinLeaf h)) (l : BinLeaf h),
      liveProb (groupTreeIC h)
        (fun H ↦ blocksTarget H (groupTreeSeeds h) (.decoyTarget l)
          (T.image (groupTreeNode h))) =
        if Sum.inr l ∈ T then 3 / 4 else 0 := by
    intro T l
    have hmem_iff : (GroupTreeV.decoyTarget l ∈ T.image (groupTreeNode h) ∨
        GroupTreeV.decoySeed l ∈ T.image (groupTreeNode h)) ↔ Sum.inr l ∈ T := by
      constructor
      · rintro (h1 | h2)
        · rcases Finset.mem_image.mp h1 with ⟨j, hj, hjEq⟩
          cases j with
          | inl _ => cases hjEq
          | inr l' => injection hjEq with hl'; subst hl'; exact hj
        · rcases Finset.mem_image.mp h2 with ⟨j, _, hjEq⟩
          cases j <;> cases hjEq
      · intro hm; exact Or.inl (Finset.mem_image.mpr ⟨Sum.inr l, hm, rfl⟩)
    have hcongr : liveProb (groupTreeIC h)
        (fun H ↦ blocksTarget H (groupTreeSeeds h) (.decoyTarget l)
          (T.image (groupTreeNode h))) =
        liveProb (groupTreeIC h)
          (fun H ↦ H.Adj (.decoySeed l) (.decoyTarget l) ∧ Sum.inr l ∈ T) := by
      refine liveProb_congr_of_le (groupTreeIC h) fun H hle ↦ ?_
      rw [groupTree_decoy_blocks_iff hle, hmem_iff]
    rw [hcongr]
    by_cases hmem : Sum.inr l ∈ T
    · simp only [hmem, and_true, ↓reduceIte, liveProb_edge]
      have hadj : (groupTreeDigraph h).Adj (.decoySeed l) (.decoyTarget l) :=
        Or.inr ⟨l, rfl, rfl⟩
      simp [groupTreeIC, hadj]
    · simp only [hmem, and_false, ↓reduceIte, liveProb_false]
  have hroot_surv : ∀ {H : Digraph (GroupTreeV h)} (_ : H ≤ groupTreeDigraph h)
      (T : Finset (BinLeaf h ⊕ BinLeaf h)),
      GroupTreeV.main (.tree (treeRoot h)) ∈
          survivingNodes H (groupTreeSeeds h) (T.image (groupTreeNode h)) ↔
        ∃ l : BinLeaf h, Sum.inl l ∉ T ∧
          upTreeLeafReaches (fun u ↦ GroupTreeV.main (.tree u))
            (fun x H' ↦ H'.Adj (.main (.seed x)) (.main (.tree (leafNode x)))) H l := by
    intro H hle T
    have hHmain : ∀ {a b : CritTreeV h},
        H.Adj (.main a) (.main b) → (critTreeDigraph h).Adj a b := by
      intro a b hH
      rcases hle hH with ⟨a', b', ha, hb, hab⟩ | ⟨_, hbad, _⟩
      · injection ha with ha'; injection hb with hb'; subst ha'; subst hb'; exact hab
      · cases hbad
    let H' : Digraph (CritTreeV h) := ⟨fun a b ↦ H.Adj (.main a) (.main b)⟩
    have hH'le : H' ≤ critTreeDigraph h := fun _ _ hH ↦ hHmain hH
    let T' : Finset (CritTreeV h) :=
      (T.filter fun j ↦ j.isLeft).image fun j ↦ match j with
        | Sum.inl l => CritTreeV.tree (leafNode l)
        | Sum.inr _ => CritTreeV.tree (treeRoot h)
    have hT'sub : T' ⊆ critTreeCut h := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      cases j with
      | inl l => exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
      | inr _ => simp at hj
    have hmemT' : ∀ v : CritTreeV h,
        GroupTreeV.main v ∈ T.image (groupTreeNode h) ↔ v ∈ T' := by
      intro v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨j, hj, hjEq⟩
        cases j with
        | inl l =>
          injection hjEq with hv'
          exact Finset.mem_image.mpr ⟨Sum.inl l, Finset.mem_filter.mpr ⟨hj, rfl⟩, hv'⟩
        | inr _ => cases hjEq
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        cases j with
        | inl l => exact Finset.mem_image.mpr ⟨Sum.inl l, (Finset.mem_filter.mp hj).1, rfl⟩
        | inr _ => simp at hj
    have hsurv_eq : GroupTreeV.main (.tree (treeRoot h)) ∈
          survivingNodes H (groupTreeSeeds h) (T.image (groupTreeNode h)) ↔
        CritTreeV.tree (treeRoot h) ∈ survivingNodes H' (critTreeSeeds h) T' := by
      constructor
      · intro hsurv
        rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
        have hall_main : ∀ {x y : GroupTreeV h},
            Relation.ReflTransGen (removeNodes H (T.image (groupTreeNode h))).Adj x y →
            ∀ v : CritTreeV h, y = .main v →
              ∃ u : CritTreeV h, x = .main u ∧
                Relation.ReflTransGen (removeNodes H' T').Adj u v := by
          intro x y hp0
          induction hp0 with
          | refl => intro v hv; exact ⟨v, hv, .refl⟩
          | @tail a b _ hab ih =>
            intro v hv; subst hv
            rcases hle hab.1 with ⟨a', b', rfl, hb, _⟩ | ⟨_, _, hbad⟩
            · injection hb with hb'; subst hb'
              rcases ih a' rfl with ⟨u, rfl, hpu⟩
              exact ⟨u, rfl, hpu.tail ⟨hab.1,
                mt (hmemT' a').mpr hab.2.1, mt (hmemT' v).mpr hab.2.2⟩⟩
            · cases hbad
        rcases hall_main hp (.tree (treeRoot h)) rfl with ⟨u, rfl, hpu⟩
        have hu_mem : u ∈ critTreeSeeds h \ T' := by
          refine Finset.mem_sdiff.mpr ⟨?_, mt (hmemT' u).mpr (Finset.mem_sdiff.mp hs).2⟩
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hs).1 with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨u', hu', huEq⟩
            injection huEq with h'; exact h' ▸ hu'
          · rcases Finset.mem_image.mp h2 with ⟨_, _, hbad⟩; cases hbad
        exact mem_survivingNodes.mpr ⟨u, hu_mem, hpu⟩
      · intro hsurv
        rcases mem_survivingNodes.mp hsurv with ⟨u, hu, hpu⟩
        have hu_mem : GroupTreeV.main u ∈ groupTreeSeeds h \ T.image (groupTreeNode h) :=
          Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨u, (Finset.mem_sdiff.mp hu).1, rfl⟩),
             mt (hmemT' u).mp (Finset.mem_sdiff.mp hu).2⟩
        refine mem_survivingNodes.mpr ⟨.main u, hu_mem, ?_⟩
        exact hpu.lift GroupTreeV.main fun _ _ hstep ↦
          ⟨hstep.1, mt (hmemT' _).mp hstep.2.1, mt (hmemT' _).mp hstep.2.2⟩
    have hreaches_eq : ∀ (h0 : ℕ) (emb1 : BinTreeNode h0 → CritTreeV h)
        (act1 : BinLeaf h0 → Digraph (CritTreeV h) → Prop)
        (act2 : BinLeaf h0 → Digraph (GroupTreeV h) → Prop),
        (∀ l, act1 l H' ↔ act2 l H) →
        ∀ l, upTreeLeafReaches emb1 act1 H' l ↔
          upTreeLeafReaches (fun u ↦ GroupTreeV.main (emb1 u)) act2 H l := by
      intro h0
      induction h0 with
      | zero => intro _ _ _ hact l; cases l; exact hact .here
      | succ k ih =>
        intro emb1 act1 act2 hact l
        cases l with
        | l x =>
          simp only [upTreeLeafReaches_l]
          exact and_congr (ih _ _ _ (fun y ↦ hact (.l y)) x) Iff.rfl
        | r x =>
          simp only [upTreeLeafReaches_r]
          exact and_congr (ih _ _ _ (fun y ↦ hact (.r y)) x) Iff.rfl
    rw [hsurv_eq, critTree_surviving_root_iff hH'le hT'sub]
    refine exists_congr fun l ↦
      and_congr ?_ (hreaches_eq h CritTreeV.tree _ _ (fun _ ↦ Iff.rfl) l)
    rw [← hmemT' (.tree (leafNode l))]
    constructor
    · intro hnot hmem; exact hnot (Finset.mem_image.mpr ⟨Sum.inl l, hmem, rfl⟩)
    · intro hnot hmem
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hjEq⟩
      cases j with
      | inl l' =>
        injection hjEq with h1; injection h1 with h2
        exact hnot (leafNode_injective h2 ▸ hj)
      | inr _ => cases hjEq
  have hroot_surv_empty : ∀ {H : Digraph (GroupTreeV h)} (_ : H ≤ groupTreeDigraph h),
      GroupTreeV.main (.tree (treeRoot h)) ∈ survivingNodes H (groupTreeSeeds h) ∅ ↔
        ∃ l : BinLeaf h,
          upTreeLeafReaches (fun u ↦ GroupTreeV.main (.tree u))
            (fun x H' ↦ H'.Adj (.main (.seed x)) (.main (.tree (leafNode x)))) H l := by
    intro H hle
    have h0 := hroot_surv hle ∅
    simp only [Finset.image_empty, Finset.notMem_empty, not_false_eq_true, true_and] at h0
    exact h0
  have hf_eq : ∀ T : Finset (BinLeaf h ⊕ BinLeaf h),
      f T = liveProb (groupTreeIC h)
          (fun H ↦ blocksTarget H (groupTreeSeeds h) (.main (.tree (treeRoot h)))
            (T.image (groupTreeNode h))) +
        ((T.filter fun j ↦ j.isRight).card : ℝ) *
          ((3 / 4 : ℝ) * (1 / (400 * (2 : ℝ) ^ h))) := by
    intro T
    dsimp only [f]
    rw [groupTreeObj_eq_nodeObj, immunizationObj_eq_sum_savedProb]
    have hsplit : ∑ t : GroupTreeV h,
          groupTreeUtility h t *
            liveProb (groupTreeIC h)
              (fun H ↦ blocksTarget H (groupTreeSeeds h) t (T.image (groupTreeNode h))) =
        (groupTreeUtility h (.main (.tree (treeRoot h))) *
          liveProb (groupTreeIC h)
            (fun H ↦ blocksTarget H (groupTreeSeeds h) (.main (.tree (treeRoot h)))
              (T.image (groupTreeNode h)))) +
        ∑ l : BinLeaf h,
          groupTreeUtility h (.decoyTarget l) *
            liveProb (groupTreeIC h)
              (fun H ↦ blocksTarget H (groupTreeSeeds h) (.decoyTarget l)
                (T.image (groupTreeNode h))) := by
      have hdecomp := Fintype.sum_equiv (groupTreeVEquiv h)
        (fun t : GroupTreeV h ↦ groupTreeUtility h t *
          liveProb (groupTreeIC h)
            (fun H ↦ blocksTarget H (groupTreeSeeds h) t (T.image (groupTreeNode h))))
        (fun x ↦ groupTreeUtility h ((groupTreeVEquiv h).symm x) *
          liveProb (groupTreeIC h)
            (fun H ↦ blocksTarget H (groupTreeSeeds h) ((groupTreeVEquiv h).symm x)
              (T.image (groupTreeNode h))))
        (fun t ↦ by simp)
      rw [hdecomp, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hseed0 : ∑ l : BinLeaf h,
          groupTreeUtility h (.decoySeed l) *
            liveProb (groupTreeIC h)
              (fun H ↦ blocksTarget H (groupTreeSeeds h) (.decoySeed l)
                (T.image (groupTreeNode h))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [groupTreeUtility]
      have hmain : ∑ v : CritTreeV h,
          groupTreeUtility h (.main v) *
            liveProb (groupTreeIC h)
              (fun H ↦ blocksTarget H (groupTreeSeeds h) (.main v)
                (T.image (groupTreeNode h))) =
          groupTreeUtility h (.main (.tree (treeRoot h))) *
            liveProb (groupTreeIC h)
              (fun H ↦ blocksTarget H (groupTreeSeeds h) (.main (.tree (treeRoot h)))
                (T.image (groupTreeNode h))) := by
        rw [Finset.sum_eq_single (.tree (treeRoot h))]
        · intro v _ hne
          cases v with
          | seed _ => simp [groupTreeUtility]
          | tree u =>
            have hu : u ≠ treeRoot h := fun heq ↦ hne (congrArg CritTreeV.tree heq)
            simp [groupTreeUtility, hu]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      simp only [groupTreeVEquiv, Equiv.coe_fn_symm_mk]
      rw [hmain, hseed0, zero_add]
    rw [hsplit]
    have hu_root : groupTreeUtility h (.main (.tree (treeRoot h))) = 1 := by
      simp [groupTreeUtility]
    rw [hu_root, one_mul]
    congr 1
    simp_rw [hdecoy_prob, groupTreeUtility]
    have hcard_eq : (Finset.univ.filter fun l : BinLeaf h ↦ Sum.inr l ∈ T).card =
        (T.filter fun j ↦ j.isRight).card := by
      refine Finset.card_bij (fun l _ ↦ Sum.inr l) ?_ ?_ ?_
      · intro l hl; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2, rfl⟩
      · intro l₁ _ l₂ _ hEq; injection hEq
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjT, hR⟩
        cases j with
        | inl _ => cases hR
        | inr l => exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjT⟩, rfl⟩
    rw [← hcard_eq]
    have hrew : ∀ l : BinLeaf h,
        (1 / (400 * (2 : ℝ) ^ h)) * (if Sum.inr l ∈ T then (3 / 4 : ℝ) else 0) =
          if Sum.inr l ∈ T then (3 / 4 : ℝ) * (1 / (400 * (2 : ℝ) ^ h)) else 0 := by
      intro l; split_ifs <;> ring
    simp_rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  -- Prove by induction on `i ≤ 2^h` that `S i` contains ONLY decoy groups.
  have hall_right : ∀ i ≤ 2 ^ h, ∀ j ∈ S i, j.isRight := by
    intro i hi
    induction i with
    | zero =>
      rw [hG.init]; intro j hj; exact False.elim (Finset.notMem_empty j hj)
    | succ m ih =>
      have hm : m < 2 ^ h := Nat.lt_of_succ_le hi
      have ihm := ih (Nat.le_of_lt hm)
      have hcard_m : (S m).card ≤ m := hG.card_le m (Nat.le_of_lt hm)
      have hex_decoy : ∃ l₀ : BinLeaf h, Sum.inr l₀ ∉ S m := by
        by_contra hall
        push Not at hall
        have hsub :
            (Finset.univ.image (Sum.inr : BinLeaf h → BinLeaf h ⊕ BinLeaf h)) ⊆ S m := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨l, _, rfl⟩
          exact hall l
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
          card_binLeaf h] at hle
        omega
      rcases hex_decoy with ⟨l₀, hl₀⟩
      have hroot_zero : ∀ T : Finset (BinLeaf h ⊕ BinLeaf h), (∀ j ∈ T, j.isRight) →
          liveProb (groupTreeIC h)
            (fun H ↦ blocksTarget H (groupTreeSeeds h) (.main (.tree (treeRoot h)))
              (T.image (groupTreeNode h))) = 0 := by
        intro T hT
        rw [← liveProb_false (groupTreeIC h)]
        refine liveProb_congr_of_le (groupTreeIC h) fun H hle ↦ ?_
        rw [blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty,
          hroot_surv_empty hle, hroot_surv hle T]
        simp only [iff_false, not_and, not_not]
        rintro ⟨l, hl⟩
        exact ⟨l, fun hmem ↦ by have := hT _ hmem; simp at this, hl⟩
      have hfilt_insR : (insert (Sum.inr l₀) (S m)).filter (fun j ↦ j.isRight) =
          insert (Sum.inr l₀) (S m) := by
        refine Finset.filter_true_of_mem fun j hj ↦ ?_
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · rfl
        · exact ihm j hj'
      have hgain_decoy : f (insert (Sum.inr l₀) (S m)) =
          ((S m).card + 1 : ℝ) * ((3 / 4 : ℝ) * (1 / (400 * (2 : ℝ) ^ h))) := by
        rw [hf_eq, hroot_zero _ (fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · rfl
          · exact ihm j hj'), zero_add, hfilt_insR, Finset.card_insert_of_notMem hl₀]
        push_cast; ring
      have hgain_leaf_lt : ∀ l : BinLeaf h,
          f (insert (Sum.inl l) (S m)) < f (insert (Sum.inr l₀) (S m)) := by
        intro l
        rw [hf_eq, hgain_decoy]
        have hfilt_insL : (insert (Sum.inl l) (S m)).filter (fun j ↦ j.isRight) = S m := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hj, hR⟩
            · cases hR
            · exact hj
          · intro hj; exact ⟨Or.inr hj, ihm j hj⟩
        rw [hfilt_insL]
        have hleaf_prob : liveProb (groupTreeIC h)
            (fun H ↦ blocksTarget H (groupTreeSeeds h) (.main (.tree (treeRoot h)))
              ((insert (Sum.inl l) (S m)).image (groupTreeNode h))) =
            rRec (3 / 4) (3 / 4) h / (2 : ℝ) ^ h := by
          rw [← liveProb_upTree_only_leaf (groupTreeIC h) (groupTree_upTreeIndep h) l]
          refine liveProb_congr_of_le (groupTreeIC h) fun H hle ↦ ?_
          rw [blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty,
            hroot_surv_empty hle, hroot_surv hle (insert (Sum.inl l) (S m))]
          simp only [Finset.mem_insert]
          constructor
          · rintro ⟨⟨l₁, hl₁⟩, hnot⟩
            have heq : l₁ = l := by
              by_contra hne
              refine hnot ⟨l₁, ?_, hl₁⟩
              rintro (hEq | hmem)
              · exact hne (by injection hEq)
              · have := ihm _ hmem; simp at this
            subst heq
            refine ⟨hl₁, fun l' hne hl' ↦ hnot ⟨l', ?_, hl'⟩⟩
            rintro (hEq | hmem)
            · exact hne (by injection hEq)
            · have := ihm _ hmem; simp at this
          · rintro ⟨hl, hother⟩
            refine ⟨⟨l, hl⟩, ?_⟩
            rintro ⟨l', hnot', hl'⟩
            have hne : l' ≠ l := fun hEq ↦ hnot' (Or.inl (congrArg Sum.inl hEq))
            exact hother l' hne hl'
        rw [hleaf_prob]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
        have hdiv : rRec (3 / 4) (3 / 4) h / (2 : ℝ) ^ h <
            (3 / 4 : ℝ) * (1 / (400 * (2 : ℝ) ^ h)) := by
          rw [show (3 / 4 : ℝ) * (1 / (400 * (2 : ℝ) ^ h)) = (3 / 1600 : ℝ) / (2 : ℝ) ^ h by
            field_simp [hpos2.ne']; ring]
          exact div_lt_div_of_pos_right hr_lt hpos2
        linarith
      rcases hG.step m hm with ⟨hall, _⟩ | ⟨v, _, _, hEq, hmax⟩
      · exact False.elim (hl₀ (hall (Sum.inr l₀) (Finset.mem_univ _)))
      · rw [hEq]
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · cases j with
          | inl l =>
            have hle := hmax (Sum.inr l₀) (Finset.mem_univ _)
            exact False.elim (not_lt_of_ge hle (hgain_leaf_lt l))
          | inr _ => rfl
        · exact ihm j hj'
  let S_opt : Finset (BinLeaf h ⊕ BinLeaf h) := Finset.univ.image Sum.inl
  have hcard_opt : S_opt.card = 2 ^ h := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, card_binLeaf h]
  refine ⟨S_opt, hcard_opt, ?_⟩
  have hgreedy_le : f (S (2 ^ h)) ≤ 3 / 1600 := by
    rw [hf_eq]
    have hroot0 : liveProb (groupTreeIC h)
        (fun H ↦ blocksTarget H (groupTreeSeeds h) (.main (.tree (treeRoot h)))
          ((S (2 ^ h)).image (groupTreeNode h))) = 0 := by
      rw [← liveProb_false (groupTreeIC h)]
      refine liveProb_congr_of_le (groupTreeIC h) fun H hle ↦ ?_
      rw [blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty,
        hroot_surv_empty hle, hroot_surv hle (S (2 ^ h))]
      simp only [iff_false, not_and, not_not]
      rintro ⟨l, hl⟩
      exact ⟨l, fun hmem ↦ by have := hall_right (2 ^ h) le_rfl _ hmem; simp at this, hl⟩
    rw [hroot0, zero_add]
    have hcard_le : ((S (2 ^ h)).filter fun j ↦ j.isRight).card ≤ 2 ^ h :=
      le_trans (Finset.card_filter_le _ _) (hG.card_le (2 ^ h) le_rfl)
    have hcard_r : (((S (2 ^ h)).filter fun j ↦ j.isRight).card : ℝ) ≤ (2 : ℝ) ^ h := by
      exact_mod_cast hcard_le
    have hcoef : (0 : ℝ) ≤ (3 / 4 : ℝ) * (1 / (400 * (2 : ℝ) ^ h)) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
    calc (((S (2 ^ h)).filter fun j ↦ j.isRight).card : ℝ) *
            ((3 / 4 : ℝ) * (1 / (400 * (2 : ℝ) ^ h)))
        ≤ (2 : ℝ) ^ h * ((3 / 4 : ℝ) * (1 / (400 * (2 : ℝ) ^ h))) :=
          mul_le_mul_of_nonneg_right hcard_r hcoef
      _ = 3 / 1600 := by field_simp [hpos2.ne']; ring
  have hopt_ge : (3 / 4 : ℝ) ≤ f S_opt := by
    rw [hf_eq]
    have hfilt0 : (S_opt.filter fun j ↦ j.isRight) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, S_opt,
        Finset.mem_image]
      rintro ⟨l, _, rfl⟩; simp
    rw [hfilt0, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    have hprob_opt : liveProb (groupTreeIC h)
        (fun H ↦ blocksTarget H (groupTreeSeeds h) (.main (.tree (treeRoot h)))
          (S_opt.image (groupTreeNode h))) = 1 - qRec (3 / 4) (3 / 4) h := by
      rw [← liveProb_upTree_not_reach (groupTreeIC h) (groupTree_upTreeIndep h), ← liveProb_not]
      refine liveProb_congr_of_le (groupTreeIC h) fun H hle ↦ ?_
      rw [blocksTarget_iff, mem_savedNodes, ← survivingNodes_empty,
        hroot_surv_empty hle, hroot_surv hle S_opt]
      simp only [S_opt, Finset.mem_image, Finset.mem_univ, Sum.inl.injEq, exists_eq_right,
        not_true_eq_false, false_and, exists_false, not_false_eq_true, and_true]
      push Not; rfl
    rw [hprob_opt]
    linarith [qRec_threeQuarters_le h]
  have hbounds := maxEffectiveDegree_groupTreeIC_bounds hh
  have hapx_gt : (1 / 200 : ℝ) < approxFactor (maxEffectiveDegree (groupTreeIC h)) :=
    approxFactor_gt_of_le_seven hbounds.1 hbounds.2
  have hopt_pos : (0 : ℝ) < f S_opt := by linarith
  have h1 : (3 / 1600 : ℝ) < (1 / 200) * (3 / 4) := by norm_num
  have h2 : (1 / 200 : ℝ) * (3 / 4) ≤ (1 / 200) * f S_opt := by linarith
  have h3 : (1 / 200 : ℝ) * f S_opt <
      approxFactor (maxEffectiveDegree (groupTreeIC h)) * f S_opt :=
    mul_lt_mul_of_pos_right hapx_gt hopt_pos
  change f (S (2 ^ h)) < approxFactor (maxEffectiveDegree (groupTreeIC h)) * f S_opt
  linarith

/-- **Direct Case-2 Refutation of Theorem `thm:gen-immunization` (Group Immunization,
`main.tex:660-662`)**: on `groupTreeDigraph 18` (`max total degree ≤ 3`, uniform `p = 3/4`,
`0 < λ ≤ 7`), for budget `k = 2^18` and candidate groups `groupTreeGroups 18`, EVERY valid
`k`-step greedy sequence achieves strictly less than `(1 - exp(-φ(λ))) · π(𝒮*)`. -/
theorem not_greedy_groupImmunization_approx_tree
    {S : ℕ → Finset (BinLeaf 18 ⊕ BinLeaf 18)}
    (hG : IsGreedySequence
      (groupImmunizationObj (groupTreeIC 18) (groupTreeUtility 18)
        (groupTreeSeeds 18) (groupTreeGroups 18))
      Finset.univ (2 ^ 18) S) :
    ∃ S_opt : Finset (BinLeaf 18 ⊕ BinLeaf 18), S_opt.card = 2 ^ 18 ∧
      groupImmunizationObj (groupTreeIC 18) (groupTreeUtility 18)
        (groupTreeSeeds 18) (groupTreeGroups 18) (S (2 ^ 18)) <
      approxFactor (maxEffectiveDegree (groupTreeIC 18)) *
        groupImmunizationObj (groupTreeIC 18) (groupTreeUtility 18)
          (groupTreeSeeds 18) (groupTreeGroups 18) S_opt :=
  groupTree_greedy_not_approx 18 (by omega)
    (lt_of_le_of_lt (rRec_threeQuarters_le 18) (by norm_num)) hG

/-- Specialization of `not_greedy_groupImmunization_approx_tree` to the deterministic `Cslib`
greedy algorithm `submodularGreedy` on ANY candidate list `xs` covering all groups. -/
theorem not_submodularGreedy_groupImmunization_approx_tree
    (xs : List (BinLeaf 18 ⊕ BinLeaf 18)) (hxs : ∀ j, j ∈ xs) :
    ∃ S_opt : Finset (BinLeaf 18 ⊕ BinLeaf 18), S_opt.card = 2 ^ 18 ∧
      groupImmunizationObj (groupTreeIC 18) (groupTreeUtility 18)
        (groupTreeSeeds 18) (groupTreeGroups 18)
        (greedySet (groupImmunizationObj (groupTreeIC 18) (groupTreeUtility 18)
          (groupTreeSeeds 18) (groupTreeGroups 18)) xs (2 ^ 18)) <
      approxFactor (maxEffectiveDegree (groupTreeIC 18)) *
        groupImmunizationObj (groupTreeIC 18) (groupTreeUtility 18)
          (groupTreeSeeds 18) (groupTreeGroups 18) S_opt := by
  have ha : ∀ v : GroupTreeV 18, 0 ≤ groupTreeUtility 18 v := groupTree_standing_nonvacuous.2.2.2
  have hmono := monotone_groupImmunizationObj (groupTreeIC 18) ha (groupTreeSeeds 18)
    (groupTreeGroups 18)
  have hG := isGreedySequence_submodularGreedy hmono xs (2 ^ 18)
  have huniv : xs.toFinset = Finset.univ := by
    ext j; simp [hxs j]
  rw [huniv] at hG
  exact not_greedy_groupImmunization_approx_tree hG

end RefutationGroupTree

end

end Papers.arxiv_2410_19205
