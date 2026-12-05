module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Inenaga, "Faster and Simpler
   Online Computation of String Net Frequency", arXiv:2410.06837,
   https://arxiv.org/abs/2410.06837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06837.WeinerFinalize

import Mathlib.Tactic.Linarith

/-!
# Weiner Online Suffix-Tree Updates: Non-Splitting Cases (`none` and Hard Weiner Link)

This module implements and verifies the two structural suffix-tree transition cases of Weiner's
algorithm (`main.tex`, Section 3.3) that attach the new leaf `a :: S` without splitting an edge:

* `prependTreeNone`: `lowestWeinerAncestor S a = none` (new character `a` does not occur in `S`),
  attaching `a :: S` directly under root `0`.
* `prependTreeHard`: `lowestWeinerAncestor S a = some v` with a hard Weiner link
  `W_link_a(v) = a :: v`, attaching `a :: S` directly under `a :: v`.

## Main definitions

* `prependTreeNone`, `prependTreeHard`.

## Main results

* `prependTreeNone_spec`, `prependTreeHard_spec`: exact `PreNFState` preservation and
  `O((|climbedToV| + 1) log σ)` comparison cost bounds.
-/

public section

namespace Papers.arxiv_2410_06837

open Cslib.DataStructure

variable {α : Type} [LinearOrder α]

/-- Suffix-tree update for Case 1 (`lowestWeinerAncestor S a = none`): inserts `a`-Weiner links
along `pathToV`, attaches the new leaf `a :: S` under root `0`, and pushes `a` to `revText`. -/
def prependTreeNone (st : WeinerNFState α) (a : α) (pathToV : List ℕ) :
    WeinerNFState α × ℕ :=
  let n := st.revText.size
  let currLeafId := st.currLeaf
  let newLeafId := st.nodes.size
  let (nodes1, cW1) := applyWLinks st.nodes a newLeafId currLeafId pathToV
  if h0 : 0 < nodes1.size then
    let rootNd := nodes1[0]'h0
    let iqRoot := BTree.insertQ 2 a newLeafId rootNd.children
    let cChild := iqRoot.countQueries BTree.orderOracle + 1
    let nodes2 := nodes1.set 0 { rootNd with children := iqRoot.eval BTree.orderOracle } h0
    let newLeaf : STNode α :=
      { parent := some 0
        depth := n + 1
        suffixLen := n + 1
        isLeaf := true
        children := .leaf
        wlinks := .leaf
        slink := some currLeafId
        nf := 0
        activeSlot := none }
    ({ revText := st.revText.push a
       nodes := nodes2.push newLeaf
       currLeaf := newLeafId
       active := st.active }, cW1 + cChild)
  else (st, cW1)

/-- Specification of `prependTreeNone`: produces a valid `PreNFState` for `a :: S` in
comparison cost `≤ (|climbedToV S a| + 1) * B(σ)`. -/
theorem prependTreeNone_spec {sentinel a : α} {S : List α} {st : WeinerNFState α}
    {pathToV : List ℕ} {σ : ℕ}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) (hσ : S.toFinset.card ≤ σ)
    (hnone : lowestWeinerAncestor S a = none)
    (hpathNodup : pathToV.Nodup)
    (hpathLt : ∀ i ∈ pathToV, i < st.nodes.size)
    (hpathIff : ∀ i (hi : i < st.nodes.size), i ∈ pathToV ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedToV S a)
    (hpathLen : pathToV.length = (climbedToV S a).card) :
    let res := prependTreeNone st a pathToV
    PreNFState sentinel res.1 S a ∧
    res.1.nodes.size = st.nodes.size + 1 ∧
    (∀ i (hi : i < st.nodes.size) (hi' : i < res.1.nodes.size),
      nodeStr res.1.revText (res.1.nodes[i]'hi') = nodeStr st.revText (st.nodes[i]'hi)) ∧
    res.2 ≤ ((climbedToV S a).card + 1) * btreeOpBound σ := by
  have hS := hv.sentinel_ok
  have hCons : EndsWithUniqueSentinel sentinel (a :: S) := endsWithUniqueSentinel_cons hS ha
  have hocc0 : occ S [a] = 0 := (lowestWeinerAncestor_eq_none_iff hS).mp hnone
  have hnodes_iff : ∀ x, IsSuffixTreeNode (a :: S) x ↔ IsSuffixTreeNode S x ∨ x = a :: S :=
    fun _ => isSuffixTreeNode_cons_of_none hS ha hnone
  have hnodesPos := hv.nodes_pos
  have hcurrLt := hv.currLeaf_lt
  dsimp only [prependTreeNone]
  set n := st.revText.size
  have hnEq : n = S.length := hv.revText_size_eq
  set newLeafId := st.nodes.size
  set wlRes := applyWLinks st.nodes a newLeafId st.currLeaf pathToV
  have hwlSpec := applyWLinks_spec (nodes := st.nodes) (a := a) (targetId := newLeafId)
    (hardId := st.currLeaf) (σ := σ) hpathNodup hpathLt hv.wlinks_wf
    (fun i _ hi => (hv.wlinks_size_le_alphabet hi).trans hσ)
  rcases hwlSpec with ⟨hwlSz, hwlNodes, hwlCost⟩
  have h0 : 0 < wlRes.1.size := hwlSz.symm ▸ hv.nodes_pos
  simp only [h0, ↓reduceDIte, BTree.eval_insertQ]
  set rootNd := wlRes.1[0]'h0
  set iqRoot := BTree.insertQ 2 a newLeafId rootNd.children
  set nodes2 := wlRes.1.set 0
    { rootNd with children := BTree.insert 2 a newLeafId rootNd.children } h0
  set newLeaf : STNode α :=
    { parent := some 0, depth := n + 1, suffixLen := n + 1, isLeaf := true,
      children := .leaf, wlinks := .leaf, slink := some st.currLeaf, nf := 0, activeSlot := none }
  set nodes3 := nodes2.push newLeaf
  have hsz2 : nodes2.size = st.nodes.size := (Array.size_set h0).trans hwlSz
  have hsz3 : nodes3.size = st.nodes.size + 1 := by rw [Array.size_push, hsz2]
  have hrevEq : (st.revText.push a).toList.reverse = a :: S := by
    rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append,
      hv.revText_eq]
  have hnewLeafStr : nodeStr (st.revText.push a) newLeaf = a :: S :=
    nodeStr_of_full_text hrevEq (by simp [newLeaf, n]) (by simp [newLeaf, n])
  have hold_fields : ∀ i (hi : i < st.nodes.size) (hi3 : i < nodes3.size),
      (nodes3[i]'hi3).parent = (st.nodes[i]'hi).parent ∧
      (nodes3[i]'hi3).depth = (st.nodes[i]'hi).depth ∧
      (nodes3[i]'hi3).suffixLen = (st.nodes[i]'hi).suffixLen ∧
      (nodes3[i]'hi3).isLeaf = (st.nodes[i]'hi).isLeaf ∧
      (nodes3[i]'hi3).slink = (st.nodes[i]'hi).slink ∧
      (nodes3[i]'hi3).nf = (st.nodes[i]'hi).nf ∧
      (nodes3[i]'hi3).activeSlot = (st.nodes[i]'hi).activeSlot ∧
      (nodes3[i]'hi3).wlinks = (wlRes.1[i]'(hwlSz.symm ▸ hi)).wlinks ∧
      (nodes3[i]'hi3).children =
        if i = 0 then BTree.insert 2 a newLeafId (st.nodes[0]'hv.nodes_pos).children
        else (st.nodes[i]'hi).children := by
    intro i hi hi3
    have hi2 : i < nodes2.size := hsz2.symm ▸ hi
    have hwl := hwlNodes i hi (hwlSz.symm ▸ hi)
    rw [Array.getElem_push_lt hi2]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [nodes2, Array.getElem_set_self, ↓reduceIte]
      exact ⟨hwl.1, hwl.2.1, hwl.2.2.1, hwl.2.2.2.1, hwl.2.2.2.2.2.1, hwl.2.2.2.2.2.2.1,
        hwl.2.2.2.2.2.2.2.1, rfl, by rw [hwl.2.2.2.2.1]⟩
    · simp only [nodes2, Array.getElem_set, Ne.symm hi0, hi0, ↓reduceIte]
      exact ⟨hwl.1, hwl.2.1, hwl.2.2.1, hwl.2.2.2.1, hwl.2.2.2.2.2.1, hwl.2.2.2.2.2.2.1,
        hwl.2.2.2.2.2.2.2.1, trivial, hwl.2.2.2.2.1⟩
  have hold_str : ∀ i (hi : i < st.nodes.size) (hi3 : i < nodes3.size),
      nodeStr (st.revText.push a) (nodes3[i]'hi3) = nodeStr st.revText (st.nodes[i]'hi) := by
    intro i hi hi3
    have hf := hold_fields i hi hi3
    have hpush : nodeStr (st.revText.push a) (nodes3[i]'hi3) =
        nodeStr st.revText (nodes3[i]'hi3) :=
      nodeStr_push a (hf.2.2.1.symm ▸ hv.suffixLen_le i hi)
    rw [hpush]; exact nodeStr_congr hf.2.1 hf.2.2.1
  have hnew_get : nodes3[newLeafId]'(by omega) = newLeaf := by
    have hltP : newLeafId < (nodes2.push newLeaf).size := by rw [Array.size_push, hsz2]; omega
    change (nodes2.push newLeaf)[newLeafId]'hltP = newLeaf
    have : newLeafId = nodes2.size := hsz2.symm
    simp only [this, Array.getElem_push_eq]
  have hroot_ch_wf : BTree.IsWF 2 rootNd.children := by
    have hwl0 := hwlNodes 0 hv.nodes_pos h0
    rw [hwl0.2.2.2.2.1]; exact hv.children_wf 0 hv.nodes_pos
  have hcChild : iqRoot.countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ := by
    have hwl0 := hwlNodes 0 hv.nodes_pos h0
    refine btree_insertQ_cost_le hroot_ch_wf ?_ a newLeafId
    rw [hwl0.2.2.2.2.1]
    exact (hv.children_size_le_alphabet hv.nodes_pos).trans hσ
  have hpreState : PreNFState sentinel
      { revText := st.revText.push a, nodes := nodes3, currLeaf := newLeafId, active := st.active }
      S a :=
    { sentinel_ok := hCons
      revText_eq := hrevEq
      nodes_pos := by dsimp only; omega
      root_parent := (hold_fields 0 hv.nodes_pos (by omega)).1.trans hv.root_parent
      root_depth := (hold_fields 0 hv.nodes_pos (by omega)).2.1.trans hv.root_depth
      root_suffixLen := (hold_fields 0 hv.nodes_pos (by omega)).2.2.1.trans hv.root_suffixLen
      root_isLeaf := (hold_fields 0 hv.nodes_pos (by omega)).2.2.2.1.trans hv.root_isLeaf
      root_slink := (hold_fields 0 hv.nodes_pos (by omega)).2.2.2.2.1.trans hv.root_slink
      currLeaf_lt := by dsimp only; omega
      currLeaf_str := by dsimp only; rw [hnew_get]; exact hnewLeafStr
      depth_le_suffixLen := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.1, (hold_fields i hlt hi).2.2.1]
          exact hv.depth_le_suffixLen i hlt
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get]
      suffixLen_le := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.1, Array.size_push]
          exact (hv.suffixLen_le i hlt).trans (Nat.le_succ _)
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, Array.size_push]
      isNode := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [hold_str i hlt hi]; exact (hnodes_iff _).mpr (Or.inl (hv.isNode i hlt))
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr]; exact (hnodes_iff _).mpr (Or.inr rfl)
      isLeaf_iff := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1, hold_str i hlt hi, isLeafNode_cons_iff,
            hv.isLeaf_iff i hlt]
          have hne : nodeStr st.revText (st.nodes[i]'hlt) ≠ a :: S := by
            intro hEq
            have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode i hlt)).length_le
            rw [hEq] at h1; simp at h1
          simp [hne]
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr, isLeafNode_cons_iff]; simp [newLeaf]
      leaf_suffixLen := fun i hi hlf => by
        dsimp only at hi hlf ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1] at hlf
          rw [(hold_fields i hlt hi).2.2.1, (hold_fields i hlt hi).2.1]
          exact hv.leaf_suffixLen i hlt hlf
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get]
      node_inj := fun i hi j hj hEq => by
        dsimp only at hi hj hEq
        by_cases hiLt : i < st.nodes.size <;> by_cases hjLt : j < st.nodes.size
        · rw [hold_str i hiLt hi, hold_str j hjLt hj] at hEq
          exact hv.node_inj i hiLt j hjLt hEq
        · have hjEq : j = newLeafId := by omega
          subst hjEq; rw [hold_str i hiLt hi, hnew_get, hnewLeafStr] at hEq
          have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode i hiLt)).length_le
          rw [hEq] at h1; simp at h1
        · have hiEq : i = newLeafId := by omega
          subst hiEq; rw [hnew_get, hnewLeafStr, hold_str j hjLt hj] at hEq
          have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
          rw [← hEq] at h1; simp at h1
        · omega
      node_surj := fun w hw => by
        rcases (hnodes_iff w).mp hw with hwS | rfl
        · obtain ⟨i, hi, hiStr⟩ := hv.node_surj w hwS
          exact ⟨i, by dsimp only; omega, (hold_str i hi (by omega)).trans hiStr⟩
        · exact ⟨newLeafId, by dsimp only; omega, by dsimp only; rw [hnew_get]; exact hnewLeafStr⟩
      parent_spec := fun i hi hpos => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · obtain ⟨p, hp, hpar, hparStr⟩ := hv.parent_spec i hlt hpos
          refine ⟨p, by omega, (hold_fields i hlt hi).1.trans hpar, ?_⟩
          rw [hold_str i hlt hi, hold_str p hp (by omega),
            parentNode_cons_of_no_split hnodes_iff (hv.isNode i hlt)
              (hv.str_ne_nil_of_pos hlt hpos)]
          exact hparStr
        · have hEq : i = newLeafId := by omega
          subst hEq
          refine ⟨0, by omega, by rw [hnew_get], ?_⟩
          rw [hnew_get, hnewLeafStr, hold_str 0 hv.nodes_pos (by omega), hv.root_str]
          exact parentNode_cons_new_leaf_of_none hS ha hnone
      children_wf := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.2]
          split_ifs
          · exact (hv.children_wf 0 hv.nodes_pos).insert a newLeafId
          · exact hv.children_wf i hlt
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get]; exact btree_isWF_leaf
      children_spec := fun i hi c j => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.2, hold_str i hlt hi]
          split_ifs with hi0
          · subst hi0
            rw [BTree.lookup_insert (hv.children_wf 0 hv.nodes_pos), hv.root_str]
            by_cases hca : c = a
            · subst c
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨by omega, ?_⟩
                rw [hnew_get, hnewLeafStr, outEdgeChar_iff, isEdge_iff_parentNode]
                exact ⟨⟨(hnodes_iff _).mpr (Or.inr rfl),
                  parentNode_cons_new_leaf_of_none hS ha hnone⟩, ⟨S, rfl⟩⟩
              · rintro ⟨hj, hout⟩
                by_cases hjLt : j < st.nodes.size
                · exfalso
                  rw [hold_str j hjLt hj, outEdgeChar_iff] at hout
                  have hocc : 0 < occ S [a] :=
                    occ_pos_of_isInfix (List.cons_ne_nil a [])
                      (hout.2.isInfix.trans (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)))
                  omega
                · omega
            · simp only [hca, ↓reduceIte, hv.children_spec 0 hv.nodes_pos c j, hv.root_str]
              constructor
              · rintro ⟨hj, hout⟩
                refine ⟨by omega, ?_⟩
                rw [hold_str j hj (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
                obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
                obtain ⟨hjN, hpar⟩ := isEdge_iff_parentNode.mp hedge
                have hjNe : nodeStr st.revText (st.nodes[j]'hj) ≠ [] := by
                  intro h0; rw [h0] at hpre; simp at hpre
                exact ⟨⟨(hnodes_iff _).mpr (Or.inl hjN),
                  (parentNode_cons_of_no_split hnodes_iff hjN hjNe).trans hpar⟩, hpre⟩
              · rintro ⟨hj, hout⟩
                by_cases hjLt : j < st.nodes.size
                · refine ⟨hjLt, ?_⟩
                  rw [hold_str j hjLt hj, outEdgeChar_iff, isEdge_iff_parentNode] at hout
                  have hjNe : nodeStr st.revText (st.nodes[j]'hjLt) ≠ [] := by
                    intro h0; rw [h0] at hout; simp at hout
                  rw [parentNode_cons_of_no_split hnodes_iff (hv.isNode j hjLt) hjNe] at hout
                  exact outEdgeChar_iff.mpr ⟨isEdge_iff_parentNode.mpr
                    ⟨hv.isNode j hjLt, hout.1.2⟩, hout.2⟩
                · exfalso
                  have hjEq : j = newLeafId := by omega
                  subst hjEq
                  rw [hnew_get, hnewLeafStr, outEdgeChar_iff] at hout
                  exact hca (List.cons_prefix_cons.mp hout.2).1
          · rw [hv.children_spec i hlt c j]
            constructor
            · rintro ⟨hj, hout⟩
              refine ⟨by omega, ?_⟩
              rw [hold_str j hj (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
              obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
              obtain ⟨hjN, hpar⟩ := isEdge_iff_parentNode.mp hedge
              have hjNe : nodeStr st.revText (st.nodes[j]'hj) ≠ [] := by
                intro h0; rw [h0] at hpre; simp at hpre
              exact ⟨⟨(hnodes_iff _).mpr (Or.inl hjN),
                (parentNode_cons_of_no_split hnodes_iff hjN hjNe).trans hpar⟩, hpre⟩
            · rintro ⟨hj, hout⟩
              by_cases hjLt : j < st.nodes.size
              · refine ⟨hjLt, ?_⟩
                rw [hold_str j hjLt hj, outEdgeChar_iff, isEdge_iff_parentNode] at hout
                have hjNe : nodeStr st.revText (st.nodes[j]'hjLt) ≠ [] := by
                  intro h0; rw [h0] at hout; simp at hout
                rw [parentNode_cons_of_no_split hnodes_iff (hv.isNode j hjLt) hjNe] at hout
                exact outEdgeChar_iff.mpr ⟨isEdge_iff_parentNode.mpr
                  ⟨hv.isNode j hjLt, hout.1.2⟩, hout.2⟩
              · exfalso
                have hjEq : j = newLeafId := by omega
                subst hjEq
                rw [hnew_get, hnewLeafStr, outEdgeChar_iff, isEdge_iff_parentNode,
                  parentNode_cons_new_leaf_of_none hS ha hnone] at hout
                have h0 := Option.some.inj hout.1.2
                exact hv.str_ne_nil_of_pos hlt (by omega) h0.symm
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr]
          dsimp only [newLeaf]
          simp only [BTree.lookup_leaf, reduceCtorEq, false_iff, not_exists]
          intro hj hout
          obtain ⟨_, hpre⟩ := outEdgeChar_iff.mp hout
          have h1 := hpre.length_le
          have h2 : (nodeStr (st.revText.push a) (nodes3[j]'hj)).length ≤ (a :: S).length := by
            by_cases hjLt : j < st.nodes.size
            · rw [hold_str j hjLt hj]
              have := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
              simp only [List.length_cons]; omega
            · have : j = newLeafId := by omega
              subst this; rw [hnew_get, hnewLeafStr]
          simp only [List.length_append, List.length_singleton] at h1; omega
      wlinks_wf := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.1]
          exact (hwlNodes i hlt (hwlSz.symm ▸ hlt)).2.2.2.2.2.2.2.2.1
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get]; exact btree_isWF_leaf
      wlinks_spec := fun i hi c j isHard => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.1, hold_str i hlt hi]
          have hwl := hwlNodes i hlt (hwlSz.symm ▸ hlt)
          by_cases hmem : i ∈ pathToV
          · rw [hwl.2.2.2.2.2.2.2.2.2.2 hmem, BTree.lookup_insert (hv.wlinks_wf i hlt)]
            obtain ⟨_, hiPre, hiNone⟩ := mem_climbedToV_iff.mp ((hpathIff i hlt).mp hmem)
            by_cases hca : c = a
            · subst c
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
              rw [weinerLink_cons_of_none hS ha (hv.isNode i hlt) hiPre hiNone]
              constructor
              · rintro ⟨rfl, hhardEq⟩
                refine ⟨by omega, by rw [hnew_get, hnewLeafStr], ?_⟩
                rw [hnew_get, hnewLeafStr, isHardWeinerLink_eq_iff,
                  weinerLink_cons_of_none hS ha (hv.isNode i hlt) hiPre hiNone, ← hhardEq,
                  decide_eq_true_eq]
                simp only [true_and, List.cons.injEq, true_and]
                exact ⟨fun h => by subst h; exact hv.currLeaf_str.symm,
                  fun h => hv.node_inj i hlt st.currLeaf hv.currLeaf_lt
                    (h.symm.trans hv.currLeaf_str.symm)⟩
              · rintro ⟨hj, hEq, hhardIff⟩
                have hjEq : j = newLeafId := by
                  by_contra hne
                  have hjLt : j < st.nodes.size := by omega
                  rw [hold_str j hjLt hj] at hEq
                  have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
                  rw [← Option.some.inj hEq] at h1; simp at h1
                subst hjEq
                rw [hnew_get, hnewLeafStr, isHardWeinerLink_eq_iff,
                  weinerLink_cons_of_none hS ha (hv.isNode i hlt) hiPre hiNone] at hhardIff
                refine ⟨rfl, ?_⟩
                rw [Bool.eq_iff_iff, decide_eq_true_eq, hhardIff]
                simp only [true_and, List.cons.injEq, true_and]
                exact ⟨fun h => by subst h; exact hv.currLeaf_str.symm,
                  fun h => hv.node_inj i hlt st.currLeaf hv.currLeaf_lt
                    (h.symm.trans hv.currLeaf_str.symm)⟩
            · simp only [hca, ↓reduceIte, hv.wlinks_spec i hlt c j isHard,
                weinerLink_cons_of_ne hS ha (hv.isNode i hlt) hca]
              constructor
              · rintro ⟨hj, hwlEq, hhardIff⟩
                refine ⟨by omega, by rw [hold_str j hj (by omega)]; exact hwlEq, ?_⟩
                rw [hold_str j hj (by omega), isHardWeinerLink_eq_iff,
                  weinerLink_cons_of_ne hS ha (hv.isNode i hlt) hca]
                rwa [isHardWeinerLink_eq_iff] at hhardIff
              · rintro ⟨hj, hwlEq, hhardIff⟩
                have hjLt : j < st.nodes.size := by
                  by_contra hge
                  have hjEq : j = newLeafId := by omega
                  subst hjEq; rw [hnew_get, hnewLeafStr] at hwlEq
                  have h1 := (isInfix_of_isSuffixTreeNode
                    (weinerLink_eq_some_iff.mp hwlEq).2.1).length_le
                  simp at h1
                rw [hold_str j hjLt hj] at hwlEq hhardIff
                rw [isHardWeinerLink_eq_iff, weinerLink_cons_of_ne hS ha (hv.isNode i hlt) hca]
                  at hhardIff
                exact ⟨hjLt, hwlEq, by rwa [isHardWeinerLink_eq_iff]⟩
          · rw [hwl.2.2.2.2.2.2.2.2.2.1 hmem, hv.wlinks_spec i hlt c j isHard]
            have hnotPre : ¬ nodeStr st.revText (st.nodes[i]'hlt) <+: S := by
              intro hpre
              apply hmem
              rw [hpathIff i hlt, mem_climbedToV_iff]
              refine ⟨hv.isNode i hlt, hpre, ?_⟩
              by_contra hne
              have hocc := (weinerLink_isSome_iff.mp (Option.isSome_iff_ne_none.mpr hne)).2
              have hle : occ S (a :: nodeStr st.revText (st.nodes[i]'hlt)) ≤ occ S [a] :=
                occ_le_of_prefix ⟨_, rfl⟩
              omega
            have hwlSame : weinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hlt)) =
                weinerLink S c (nodeStr st.revText (st.nodes[i]'hlt)) := by
              by_cases hca : c = a
              · subst c; exact weinerLink_cons_of_not_prefix hS ha (hv.isNode i hlt) hnotPre
              · exact weinerLink_cons_of_ne hS ha (hv.isNode i hlt) hca
            rw [hwlSame]
            constructor
            · rintro ⟨hj, hwlEq, hhardIff⟩
              refine ⟨by omega, by rw [hold_str j hj (by omega)]; exact hwlEq, ?_⟩
              rw [hold_str j hj (by omega), isHardWeinerLink_eq_iff, hwlSame]
              rwa [isHardWeinerLink_eq_iff] at hhardIff
            · rintro ⟨hj, hwlEq, hhardIff⟩
              have hjLt : j < st.nodes.size := by
                by_contra hge
                have hjEq : j = newLeafId := by omega
                subst hjEq; rw [hnew_get, hnewLeafStr] at hwlEq
                have h1 := (isInfix_of_isSuffixTreeNode
                  (weinerLink_eq_some_iff.mp hwlEq).2.1).length_le
                simp at h1
              rw [hold_str j hjLt hj] at hwlEq hhardIff
              rw [isHardWeinerLink_eq_iff, hwlSame] at hhardIff
              exact ⟨hjLt, hwlEq, by rwa [isHardWeinerLink_eq_iff]⟩
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr]
          dsimp only [newLeaf]
          simp only [BTree.lookup_leaf, reduceCtorEq, false_iff, not_exists]
          intro hj hwl
          have hocc := (weinerLink_isSome_iff.mp (by rw [hwl.1]; rfl)).2
          have h1 := (isInfix_of_occ_pos hocc).length_le
          simp at h1
      leaf_slink_spec := fun i hi hlf => by
        dsimp only at hi hlf ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1] at hlf
          obtain ⟨j, hj, hsl, htail⟩ := hv.leaf_slink_spec i hlt hlf
          refine ⟨j, by omega, (hold_fields i hlt hi).2.2.2.2.1.trans hsl, ?_⟩
          rw [hold_str j hj (by omega), hold_str i hlt hi]; exact htail
        · have hEq : i = newLeafId := by omega
          subst hEq
          refine ⟨st.currLeaf, by omega, by rw [hnew_get], ?_⟩
          rw [hold_str st.currLeaf hv.currLeaf_lt (by omega), hv.currLeaf_str,
            hnew_get, hnewLeafStr]; rfl
      old_nf_eq := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.1, hold_str i hlt hi]; exact hv.nf_eq i hlt
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr]
          symm
          apply netFreq_eq_zero_of_not_node hS
          intro hnode
          have h1 := (isInfix_of_isSuffixTreeNode hnode).length_le; simp at h1
      active_inv :=
        { active_lt := fun s hs => by dsimp only; have := hv.active_lt s hs; omega
          activeSlot_none := fun i hi hnf => by
            dsimp only at hi hnf ⊢
            by_cases hlt : i < st.nodes.size
            · rw [(hold_fields i hlt hi).2.2.2.2.2.1] at hnf
              rw [(hold_fields i hlt hi).2.2.2.2.2.2.1]
              exact hv.activeSlot_none i hlt hnf
            · have hEq : i = newLeafId := by omega
              subst hEq; rw [hnew_get]
          activeSlot_some := fun i hi hpos => by
            dsimp only at hi hpos ⊢
            by_cases hlt : i < st.nodes.size
            · rw [(hold_fields i hlt hi).2.2.2.2.2.1] at hpos
              obtain ⟨s, hs, h1, h2⟩ := hv.activeSlot_some i hlt hpos
              exact ⟨s, hs, (hold_fields i hlt hi).2.2.2.2.2.2.1.trans h1, h2⟩
            · have hEq : i = newLeafId := by omega
              subst hEq; rw [hnew_get] at hpos; change 0 < 0 at hpos; omega
          active_inv := fun s hs => by
            dsimp only at hs ⊢
            have hid := hv.active_lt s hs
            rw [(hold_fields _ hid (by omega)).2.2.2.2.2.2.1,
              (hold_fields _ hid (by omega)).2.2.2.2.2.1]
            exact hv.active_inv s hs } }
  refine ⟨hpreState, hsz3, fun i hi hi' => hold_str i hi hi', ?_⟩
  rw [hpathLen] at hwlCost
  have hmul : ((climbedToV S a).card + 1) * btreeOpBound σ =
      (climbedToV S a).card * btreeOpBound σ + btreeOpBound σ := by
    rw [Nat.add_mul, Nat.one_mul]
  exact (Nat.add_le_add hwlCost hcChild).trans (by rw [hmul])

/-- Suffix-tree update for Case 2 (`lowestWeinerAncestor S a = some v` with hard Weiner link
`W_link_a(v) = a :: v`): inserts `a`-Weiner links along `pathToV`, attaches the new leaf `a :: S`
under `avId`, and pushes `a` to `revText`. -/
def prependTreeHard (st : WeinerNFState α) (a : α) (pathToV : List ℕ)
    (vId avId : ℕ) : WeinerNFState α × ℕ :=
  let n := st.revText.size
  let currLeafId := st.currLeaf
  let newLeafId := st.nodes.size
  let (nodes1, cW1) := applyWLinks st.nodes a newLeafId currLeafId pathToV
  if hvId : vId < st.nodes.size then
    if havId : avId < nodes1.size then
      let vDepth := (st.nodes[vId]'hvId).depth
      if hbv : vDepth < n then
        let b_v := st.revText[n - 1 - vDepth]'(by omega)
        let avNd := nodes1[avId]'havId
        let iqAv := BTree.insertQ 2 b_v newLeafId avNd.children
        let cChild := iqAv.countQueries BTree.orderOracle + 1
        let nodes2 := nodes1.set avId { avNd with children := iqAv.eval BTree.orderOracle } havId
        let newLeaf : STNode α :=
          { parent := some avId
            depth := n + 1
            suffixLen := n + 1
            isLeaf := true
            children := .leaf
            wlinks := .leaf
            slink := some currLeafId
            nf := 0
            activeSlot := none }
        ({ revText := st.revText.push a
           nodes := nodes2.push newLeaf
           currLeaf := newLeafId
           active := st.active }, cW1 + cChild)
      else (st, cW1)
    else (st, cW1)
  else (st, cW1)

/-- Specification of `prependTreeHard`: produces a valid `PreNFState` for `a :: S` in
comparison cost `≤ (|climbedToV S a| + 1) * B(σ)`. -/
theorem prependTreeHard_spec {sentinel a : α} {S : List α} {st : WeinerNFState α}
    {pathToV : List ℕ} {vId avId σ : ℕ}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) (hσ : S.toFinset.card ≤ σ)
    (hvId : vId < st.nodes.size) (havId : avId < st.nodes.size)
    (hvEq : lowestWeinerAncestor S a = some (nodeStr st.revText (st.nodes[vId]'hvId)))
    (hhard : IsHardWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
      (nodeStr st.revText (st.nodes[avId]'havId)))
    (hpathNodup : pathToV.Nodup)
    (hpathLt : ∀ i ∈ pathToV, i < st.nodes.size)
    (hpathIff : ∀ i (hi : i < st.nodes.size), i ∈ pathToV ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedToV S a)
    (hpathLen : pathToV.length = (climbedToV S a).card) :
    let res := prependTreeHard st a pathToV vId avId
    PreNFState sentinel res.1 S a ∧
    res.1.nodes.size = st.nodes.size + 1 ∧
    (∀ i (hi : i < st.nodes.size) (hi' : i < res.1.nodes.size),
      nodeStr res.1.revText (res.1.nodes[i]'hi') = nodeStr st.revText (st.nodes[i]'hi)) ∧
    res.2 ≤ ((climbedToV S a).card + 1) * btreeOpBound σ := by
  have hS := hv.sentinel_ok
  have hCons : EndsWithUniqueSentinel sentinel (a :: S) := endsWithUniqueSentinel_cons hS ha
  have hnodesPos := hv.nodes_pos
  have hcurrLt := hv.currLeaf_lt
  set v := nodeStr st.revText (st.nodes[vId]'hvId)
  have havStr : nodeStr st.revText (st.nodes[avId]'havId) = a :: v :=
    (isHardWeinerLink_eq_iff.mp hhard).2
  have hhardV : IsHardWeinerLink S a v (a :: v) := havStr ▸ hhard
  have havNodeS : IsSuffixTreeNode S (a :: v) := isHardWeinerLink_iff.mp hhardV
  have hnodes_iff : ∀ x, IsSuffixTreeNode (a :: S) x ↔ IsSuffixTreeNode S x ∨ x = a :: S :=
    fun _ => isSuffixTreeNode_cons_of_hard hS ha hvEq hhardV
  obtain ⟨hvPre, hvOcc, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hvEq
  have hvLen : v.length = (st.nodes[vId]'hvId).depth :=
    length_nodeStr (hv.depth_le_suffixLen vId hvId) (hv.suffixLen_le vId hvId)
  set n := st.revText.size
  have hnEq : n = S.length := hv.revText_size_eq
  have hbv : (st.nodes[vId]'hvId).depth < st.revText.size := by
    obtain ⟨i, _, hpre⟩ := occ_pos_iff.mp hvOcc
    have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
  have hbvPre : v ++ [st.revText[n - 1 - (st.nodes[vId]'hvId).depth]'(by omega)] <+: S := by
    have hcurDepth : (st.nodes[st.currLeaf]'hv.currLeaf_lt).depth = n := by
      rw [← length_nodeStr (hv.depth_le_suffixLen _ hv.currLeaf_lt)
        (hv.suffixLen_le _ hv.currLeaf_lt), hv.currLeaf_str, hnEq]
    have hcurSuf : (st.nodes[st.currLeaf]'hv.currLeaf_lt).suffixLen = n := by
      have hlf := (hv.isLeaf_iff st.currLeaf hv.currLeaf_lt).mpr
        (by rw [hv.currLeaf_str]; exact isLeafNode_iff.mpr ⟨List.suffix_rfl, hS.ne_nil⟩)
      rw [hv.leaf_suffixLen st.currLeaf hv.currLeaf_lt hlf, hcurDepth]
    have hpre := prefix_append_revText_getElem hv.revText_eq
      (hv.depth_le_suffixLen st.currLeaf hv.currLeaf_lt)
      (hv.suffixLen_le st.currLeaf hv.currLeaf_lt)
      (pos := (st.nodes[vId]'hvId).depth) (by omega)
    rw [hv.currLeaf_str] at hpre
    have htake : S.take (st.nodes[vId]'hvId).depth = v := by
      rw [← hvLen]; exact (List.prefix_iff_eq_take.mp hvPre).symm
    simpa only [hcurSuf, htake] using hpre
  set b_v := st.revText[n - 1 - (st.nodes[vId]'hvId).depth]'(by omega)
  have hav_bv_not : ¬ 0 < occ S ((a :: v) ++ [b_v]) := by
    intro hpos
    have hle := (hvMax (v ++ [b_v]) hbvPre hpos).length_le
    simp only [List.length_append, List.length_singleton] at hle; omega
  dsimp only [prependTreeHard]
  set newLeafId := st.nodes.size
  set wlRes := applyWLinks st.nodes a newLeafId st.currLeaf pathToV
  have hwlSpec := applyWLinks_spec (nodes := st.nodes) (a := a) (targetId := newLeafId)
    (hardId := st.currLeaf) (σ := σ) hpathNodup hpathLt hv.wlinks_wf
    (fun i _ hi => (hv.wlinks_size_le_alphabet hi).trans hσ)
  rcases hwlSpec with ⟨hwlSz, hwlNodes, hwlCost⟩
  have havId1 : avId < wlRes.1.size := hwlSz.symm ▸ havId
  have hvId' : vId < st.nodes.size := hvId
  have hbv' : (st.nodes[vId]'hvId').depth < st.revText.size := hbv
  simp only [hvId', havId1, hbv', ↓reduceDIte, BTree.eval_insertQ]
  set avNd := wlRes.1[avId]'havId1
  set iqAv := BTree.insertQ 2 b_v newLeafId avNd.children
  set nodes2 := wlRes.1.set avId
    { avNd with children := BTree.insert 2 b_v newLeafId avNd.children } havId1
  set newLeaf : STNode α :=
    { parent := some avId, depth := n + 1, suffixLen := n + 1, isLeaf := true,
      children := .leaf, wlinks := .leaf, slink := some st.currLeaf, nf := 0, activeSlot := none }
  set nodes3 := nodes2.push newLeaf
  have hsz2 : nodes2.size = st.nodes.size := (Array.size_set havId1).trans hwlSz
  have hsz3 : nodes3.size = st.nodes.size + 1 := by rw [Array.size_push, hsz2]
  have hrevEq : (st.revText.push a).toList.reverse = a :: S := by
    rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append,
      hv.revText_eq]
  have hnewLeafStr : nodeStr (st.revText.push a) newLeaf = a :: S :=
    nodeStr_of_full_text hrevEq (by simp [newLeaf, n]) (by simp [newLeaf, n])
  have hold_fields : ∀ i (hi : i < st.nodes.size) (hi3 : i < nodes3.size),
      (nodes3[i]'hi3).parent = (st.nodes[i]'hi).parent ∧
      (nodes3[i]'hi3).depth = (st.nodes[i]'hi).depth ∧
      (nodes3[i]'hi3).suffixLen = (st.nodes[i]'hi).suffixLen ∧
      (nodes3[i]'hi3).isLeaf = (st.nodes[i]'hi).isLeaf ∧
      (nodes3[i]'hi3).slink = (st.nodes[i]'hi).slink ∧
      (nodes3[i]'hi3).nf = (st.nodes[i]'hi).nf ∧
      (nodes3[i]'hi3).activeSlot = (st.nodes[i]'hi).activeSlot ∧
      (nodes3[i]'hi3).wlinks = (wlRes.1[i]'(hwlSz.symm ▸ hi)).wlinks ∧
      (nodes3[i]'hi3).children =
        if i = avId then BTree.insert 2 b_v newLeafId (st.nodes[avId]'havId).children
        else (st.nodes[i]'hi).children := by
    intro i hi hi3
    have hi2 : i < nodes2.size := hsz2.symm ▸ hi
    have hwl := hwlNodes i hi (hwlSz.symm ▸ hi)
    rw [Array.getElem_push_lt hi2]
    by_cases hiAv : i = avId
    · subst i
      simp only [nodes2, Array.getElem_set_self, ↓reduceIte]
      exact ⟨hwl.1, hwl.2.1, hwl.2.2.1, hwl.2.2.2.1, hwl.2.2.2.2.2.1, hwl.2.2.2.2.2.2.1,
        hwl.2.2.2.2.2.2.2.1, rfl, by rw [hwl.2.2.2.2.1]⟩
    · simp only [nodes2, Array.getElem_set, Ne.symm hiAv, hiAv, ↓reduceIte]
      exact ⟨hwl.1, hwl.2.1, hwl.2.2.1, hwl.2.2.2.1, hwl.2.2.2.2.2.1, hwl.2.2.2.2.2.2.1,
        hwl.2.2.2.2.2.2.2.1, trivial, hwl.2.2.2.2.1⟩
  have hold_str : ∀ i (hi : i < st.nodes.size) (hi3 : i < nodes3.size),
      nodeStr (st.revText.push a) (nodes3[i]'hi3) = nodeStr st.revText (st.nodes[i]'hi) := by
    intro i hi hi3
    have hf := hold_fields i hi hi3
    have hpush : nodeStr (st.revText.push a) (nodes3[i]'hi3) =
        nodeStr st.revText (nodes3[i]'hi3) :=
      nodeStr_push a (hf.2.2.1.symm ▸ hv.suffixLen_le i hi)
    rw [hpush]; exact nodeStr_congr hf.2.1 hf.2.2.1
  have hnew_get : nodes3[newLeafId]'(by omega) = newLeaf := by
    have hltP : newLeafId < (nodes2.push newLeaf).size := by rw [Array.size_push, hsz2]; omega
    change (nodes2.push newLeaf)[newLeafId]'hltP = newLeaf
    have : newLeafId = nodes2.size := hsz2.symm
    simp only [this, Array.getElem_push_eq]
  have hav_ch_wf : BTree.IsWF 2 avNd.children := by
    have hwlAv' := hwlNodes avId havId havId1
    rw [hwlAv'.2.2.2.2.1]; exact hv.children_wf avId havId
  have hcChild : iqAv.countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ := by
    have hwlAv' := hwlNodes avId havId havId1
    refine btree_insertQ_cost_le hav_ch_wf ?_ b_v newLeafId
    rw [hwlAv'.2.2.2.2.1]
    exact (hv.children_size_le_alphabet havId).trans hσ
  have hpreState : PreNFState sentinel
      { revText := st.revText.push a, nodes := nodes3, currLeaf := newLeafId, active := st.active }
      S a :=
    { sentinel_ok := hCons
      revText_eq := hrevEq
      nodes_pos := by dsimp only; omega
      root_parent := (hold_fields 0 hv.nodes_pos (by omega)).1.trans hv.root_parent
      root_depth := (hold_fields 0 hv.nodes_pos (by omega)).2.1.trans hv.root_depth
      root_suffixLen := (hold_fields 0 hv.nodes_pos (by omega)).2.2.1.trans hv.root_suffixLen
      root_isLeaf := (hold_fields 0 hv.nodes_pos (by omega)).2.2.2.1.trans hv.root_isLeaf
      root_slink := (hold_fields 0 hv.nodes_pos (by omega)).2.2.2.2.1.trans hv.root_slink
      currLeaf_lt := by dsimp only; omega
      currLeaf_str := by dsimp only; rw [hnew_get]; exact hnewLeafStr
      depth_le_suffixLen := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.1, (hold_fields i hlt hi).2.2.1]
          exact hv.depth_le_suffixLen i hlt
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get]
      suffixLen_le := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.1, Array.size_push]
          exact (hv.suffixLen_le i hlt).trans (Nat.le_succ _)
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, Array.size_push]
      isNode := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [hold_str i hlt hi]; exact (hnodes_iff _).mpr (Or.inl (hv.isNode i hlt))
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr]; exact (hnodes_iff _).mpr (Or.inr rfl)
      isLeaf_iff := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1, hold_str i hlt hi, isLeafNode_cons_iff,
            hv.isLeaf_iff i hlt]
          have hne : nodeStr st.revText (st.nodes[i]'hlt) ≠ a :: S := by
            intro hEq
            have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode i hlt)).length_le
            rw [hEq] at h1; simp at h1
          simp [hne]
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr, isLeafNode_cons_iff]; simp [newLeaf]
      leaf_suffixLen := fun i hi hlf => by
        dsimp only at hi hlf ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1] at hlf
          rw [(hold_fields i hlt hi).2.2.1, (hold_fields i hlt hi).2.1]
          exact hv.leaf_suffixLen i hlt hlf
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get]
      node_inj := fun i hi j hj hEq => by
        dsimp only at hi hj hEq
        by_cases hiLt : i < st.nodes.size <;> by_cases hjLt : j < st.nodes.size
        · rw [hold_str i hiLt hi, hold_str j hjLt hj] at hEq
          exact hv.node_inj i hiLt j hjLt hEq
        · have hjEq : j = newLeafId := by omega
          subst hjEq; rw [hold_str i hiLt hi, hnew_get, hnewLeafStr] at hEq
          have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode i hiLt)).length_le
          rw [hEq] at h1; simp at h1
        · have hiEq : i = newLeafId := by omega
          subst hiEq; rw [hnew_get, hnewLeafStr, hold_str j hjLt hj] at hEq
          have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
          rw [← hEq] at h1; simp at h1
        · omega
      node_surj := fun w hw => by
        rcases (hnodes_iff w).mp hw with hwS | rfl
        · obtain ⟨i, hi, hiStr⟩ := hv.node_surj w hwS
          exact ⟨i, by dsimp only; omega, (hold_str i hi (by omega)).trans hiStr⟩
        · exact ⟨newLeafId, by dsimp only; omega, by dsimp only; rw [hnew_get]; exact hnewLeafStr⟩
      parent_spec := fun i hi hpos => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · obtain ⟨p, hp, hpar, hparStr⟩ := hv.parent_spec i hlt hpos
          refine ⟨p, by omega, (hold_fields i hlt hi).1.trans hpar, ?_⟩
          rw [hold_str i hlt hi, hold_str p hp (by omega),
            parentNode_cons_of_no_split hnodes_iff (hv.isNode i hlt)
              (hv.str_ne_nil_of_pos hlt hpos)]
          exact hparStr
        · have hEq : i = newLeafId := by omega
          subst hEq
          refine ⟨avId, by omega, by rw [hnew_get], ?_⟩
          rw [hnew_get, hnewLeafStr, hold_str avId havId (by omega), havStr]
          exact parentNode_cons_new_leaf_of_some hS ha hvEq
      children_wf := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.2]
          split_ifs
          · exact (hv.children_wf avId havId).insert b_v newLeafId
          · exact hv.children_wf i hlt
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get]; exact btree_isWF_leaf
      children_spec := fun i hi c j => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.2, hold_str i hlt hi]
          split_ifs with hiAv
          · subst i
            rw [BTree.lookup_insert (hv.children_wf avId havId), havStr]
            by_cases hcb : c = b_v
            · subst c
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨by omega, ?_⟩
                rw [hnew_get, hnewLeafStr, outEdgeChar_iff, isEdge_iff_parentNode]
                exact ⟨⟨(hnodes_iff _).mpr (Or.inr rfl),
                  parentNode_cons_new_leaf_of_some hS ha hvEq⟩,
                  List.cons_prefix_cons.mpr ⟨rfl, hbvPre⟩⟩
              · rintro ⟨hj, hout⟩
                by_cases hjLt : j < st.nodes.size
                · exfalso
                  rw [hold_str j hjLt hj, outEdgeChar_iff] at hout
                  have hocc : 0 < occ S ((a :: v) ++ [b_v]) :=
                    occ_pos_of_isInfix (List.cons_ne_nil a _)
                      (hout.2.isInfix.trans (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)))
                  exact hav_bv_not hocc
                · omega
            · simp only [hcb, ↓reduceIte, hv.children_spec avId havId c j, havStr]
              constructor
              · rintro ⟨hj, hout⟩
                refine ⟨by omega, ?_⟩
                rw [hold_str j hj (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
                obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
                obtain ⟨hjN, hpar⟩ := isEdge_iff_parentNode.mp hedge
                have hjNe : nodeStr st.revText (st.nodes[j]'hj) ≠ [] := by
                  intro h0; rw [h0] at hpre; simp at hpre
                exact ⟨⟨(hnodes_iff _).mpr (Or.inl hjN),
                  (parentNode_cons_of_no_split hnodes_iff hjN hjNe).trans hpar⟩, hpre⟩
              · rintro ⟨hj, hout⟩
                by_cases hjLt : j < st.nodes.size
                · refine ⟨hjLt, ?_⟩
                  rw [hold_str j hjLt hj, outEdgeChar_iff, isEdge_iff_parentNode] at hout
                  have hjNe : nodeStr st.revText (st.nodes[j]'hjLt) ≠ [] := by
                    intro h0; rw [h0] at hout; simp at hout
                  rw [parentNode_cons_of_no_split hnodes_iff (hv.isNode j hjLt) hjNe] at hout
                  exact outEdgeChar_iff.mpr ⟨isEdge_iff_parentNode.mpr
                    ⟨hv.isNode j hjLt, hout.1.2⟩, hout.2⟩
                · exfalso
                  have hjEq : j = newLeafId := by omega
                  subst hjEq
                  rw [hnew_get, hnewLeafStr, outEdgeChar_iff] at hout
                  have h1 : v ++ [c] <+: S := (List.cons_prefix_cons.mp hout.2).2
                  obtain ⟨t1, ht1⟩ := h1
                  obtain ⟨t2, ht2⟩ := hbvPre
                  have hEq := ht1.trans ht2.symm
                  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
                    List.cons.injEq] at hEq
                  exact hcb hEq.1
          · rw [hv.children_spec i hlt c j]
            constructor
            · rintro ⟨hj, hout⟩
              refine ⟨by omega, ?_⟩
              rw [hold_str j hj (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
              obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
              obtain ⟨hjN, hpar⟩ := isEdge_iff_parentNode.mp hedge
              have hjNe : nodeStr st.revText (st.nodes[j]'hj) ≠ [] := by
                intro h0; rw [h0] at hpre; simp at hpre
              exact ⟨⟨(hnodes_iff _).mpr (Or.inl hjN),
                (parentNode_cons_of_no_split hnodes_iff hjN hjNe).trans hpar⟩, hpre⟩
            · rintro ⟨hj, hout⟩
              by_cases hjLt : j < st.nodes.size
              · refine ⟨hjLt, ?_⟩
                rw [hold_str j hjLt hj, outEdgeChar_iff, isEdge_iff_parentNode] at hout
                have hjNe : nodeStr st.revText (st.nodes[j]'hjLt) ≠ [] := by
                  intro h0; rw [h0] at hout; simp at hout
                rw [parentNode_cons_of_no_split hnodes_iff (hv.isNode j hjLt) hjNe] at hout
                exact outEdgeChar_iff.mpr ⟨isEdge_iff_parentNode.mpr
                  ⟨hv.isNode j hjLt, hout.1.2⟩, hout.2⟩
              · exfalso
                have hjEq : j = newLeafId := by omega
                subst hjEq
                rw [hnew_get, hnewLeafStr, outEdgeChar_iff, isEdge_iff_parentNode,
                  parentNode_cons_new_leaf_of_some hS ha hvEq] at hout
                have hEq := Option.some.inj hout.1.2
                exact hiAv (hv.node_inj i hlt avId havId (hEq.symm.trans havStr.symm))
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr]
          dsimp only [newLeaf]
          simp only [BTree.lookup_leaf, reduceCtorEq, false_iff, not_exists]
          intro hj hout
          obtain ⟨_, hpre⟩ := outEdgeChar_iff.mp hout
          have h1 := hpre.length_le
          have h2 : (nodeStr (st.revText.push a) (nodes3[j]'hj)).length ≤ (a :: S).length := by
            by_cases hjLt : j < st.nodes.size
            · rw [hold_str j hjLt hj]
              have := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
              simp only [List.length_cons]; omega
            · have : j = newLeafId := by omega
              subst this; rw [hnew_get, hnewLeafStr]
          simp only [List.length_append, List.length_singleton] at h1; omega
      wlinks_wf := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.1]
          exact (hwlNodes i hlt (hwlSz.symm ▸ hlt)).2.2.2.2.2.2.2.2.1
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get]; exact btree_isWF_leaf
      wlinks_spec := fun i hi c j isHard => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.1, hold_str i hlt hi]
          have hwl := hwlNodes i hlt (hwlSz.symm ▸ hlt)
          by_cases hmem : i ∈ pathToV
          · rw [hwl.2.2.2.2.2.2.2.2.2.2 hmem, BTree.lookup_insert (hv.wlinks_wf i hlt)]
            obtain ⟨_, hiPre, hiNone⟩ := mem_climbedToV_iff.mp ((hpathIff i hlt).mp hmem)
            by_cases hca : c = a
            · subst c
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
              rw [weinerLink_cons_of_none hS ha (hv.isNode i hlt) hiPre hiNone]
              constructor
              · rintro ⟨rfl, hhardEq⟩
                refine ⟨by omega, by rw [hnew_get, hnewLeafStr], ?_⟩
                rw [hnew_get, hnewLeafStr, isHardWeinerLink_eq_iff,
                  weinerLink_cons_of_none hS ha (hv.isNode i hlt) hiPre hiNone, ← hhardEq,
                  decide_eq_true_eq]
                simp only [true_and, List.cons.injEq, true_and]
                exact ⟨fun h => by subst h; exact hv.currLeaf_str.symm,
                  fun h => hv.node_inj i hlt st.currLeaf hv.currLeaf_lt
                    (h.symm.trans hv.currLeaf_str.symm)⟩
              · rintro ⟨hj, hEq, hhardIff⟩
                have hjEq : j = newLeafId := by
                  by_contra hne
                  have hjLt : j < st.nodes.size := by omega
                  rw [hold_str j hjLt hj] at hEq
                  have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
                  rw [← Option.some.inj hEq] at h1; simp at h1
                subst hjEq
                rw [hnew_get, hnewLeafStr, isHardWeinerLink_eq_iff,
                  weinerLink_cons_of_none hS ha (hv.isNode i hlt) hiPre hiNone] at hhardIff
                refine ⟨rfl, ?_⟩
                rw [Bool.eq_iff_iff, decide_eq_true_eq, hhardIff]
                simp only [true_and, List.cons.injEq, true_and]
                exact ⟨fun h => by subst h; exact hv.currLeaf_str.symm,
                  fun h => hv.node_inj i hlt st.currLeaf hv.currLeaf_lt
                    (h.symm.trans hv.currLeaf_str.symm)⟩
            · simp only [hca, ↓reduceIte, hv.wlinks_spec i hlt c j isHard,
                weinerLink_cons_of_ne hS ha (hv.isNode i hlt) hca]
              constructor
              · rintro ⟨hj, hwlEq, hhardIff⟩
                refine ⟨by omega, by rw [hold_str j hj (by omega)]; exact hwlEq, ?_⟩
                rw [hold_str j hj (by omega), isHardWeinerLink_eq_iff,
                  weinerLink_cons_of_ne hS ha (hv.isNode i hlt) hca]
                rwa [isHardWeinerLink_eq_iff] at hhardIff
              · rintro ⟨hj, hwlEq, hhardIff⟩
                have hjLt : j < st.nodes.size := by
                  by_contra hge
                  have hjEq : j = newLeafId := by omega
                  subst hjEq; rw [hnew_get, hnewLeafStr] at hwlEq
                  have h1 := (isInfix_of_isSuffixTreeNode
                    (weinerLink_eq_some_iff.mp hwlEq).2.1).length_le
                  simp at h1
                rw [hold_str j hjLt hj] at hwlEq hhardIff
                rw [isHardWeinerLink_eq_iff, weinerLink_cons_of_ne hS ha (hv.isNode i hlt) hca]
                  at hhardIff
                exact ⟨hjLt, hwlEq, by rwa [isHardWeinerLink_eq_iff]⟩
          · rw [hwl.2.2.2.2.2.2.2.2.2.1 hmem, hv.wlinks_spec i hlt c j isHard]
            have hwlSame : weinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hlt)) =
                weinerLink S c (nodeStr st.revText (st.nodes[i]'hlt)) := by
              by_cases hca : c = a
              · subst c
                by_cases hpre : nodeStr st.revText (st.nodes[i]'hlt) <+: S
                · have hneNone : weinerLink S a (nodeStr st.revText (st.nodes[i]'hlt)) ≠ none := by
                    intro h0; exact hmem ((hpathIff i hlt).mpr
                      (mem_climbedToV_iff.mpr ⟨hv.isNode i hlt, hpre, h0⟩))
                  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hneNone
                  have hiOcc : 0 < occ S (a :: nodeStr st.revText (st.nodes[i]'hlt)) :=
                    (weinerLink_isSome_iff.mp (by rw [hy]; rfl)).2
                  rw [hy]
                  exact weinerLink_cons_of_le_hard hS ha hy havNodeS (hvMax _ hpre hiOcc) hvPre
                · exact weinerLink_cons_of_not_prefix hS ha (hv.isNode i hlt) hpre
              · exact weinerLink_cons_of_ne hS ha (hv.isNode i hlt) hca
            rw [hwlSame]
            constructor
            · rintro ⟨hj, hwlEq, hhardIff⟩
              refine ⟨by omega, by rw [hold_str j hj (by omega)]; exact hwlEq, ?_⟩
              rw [hold_str j hj (by omega), isHardWeinerLink_eq_iff, hwlSame]
              rwa [isHardWeinerLink_eq_iff] at hhardIff
            · rintro ⟨hj, hwlEq, hhardIff⟩
              have hjLt : j < st.nodes.size := by
                by_contra hge
                have hjEq : j = newLeafId := by omega
                subst hjEq; rw [hnew_get, hnewLeafStr] at hwlEq
                have h1 := (isInfix_of_isSuffixTreeNode
                  (weinerLink_eq_some_iff.mp hwlEq).2.1).length_le
                simp at h1
              rw [hold_str j hjLt hj] at hwlEq hhardIff
              rw [isHardWeinerLink_eq_iff, hwlSame] at hhardIff
              exact ⟨hjLt, hwlEq, by rwa [isHardWeinerLink_eq_iff]⟩
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr]
          dsimp only [newLeaf]
          simp only [BTree.lookup_leaf, reduceCtorEq, false_iff, not_exists]
          intro hj hwl
          have hocc := (weinerLink_isSome_iff.mp (by rw [hwl.1]; rfl)).2
          have h1 := (isInfix_of_occ_pos hocc).length_le; simp at h1
      leaf_slink_spec := fun i hi hlf => by
        dsimp only at hi hlf ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1] at hlf
          obtain ⟨j, hj, hsl, htail⟩ := hv.leaf_slink_spec i hlt hlf
          refine ⟨j, by omega, (hold_fields i hlt hi).2.2.2.2.1.trans hsl, ?_⟩
          rw [hold_str j hj (by omega), hold_str i hlt hi]; exact htail
        · have hEq : i = newLeafId := by omega
          subst hEq
          refine ⟨st.currLeaf, by omega, by rw [hnew_get], ?_⟩
          rw [hold_str st.currLeaf hv.currLeaf_lt (by omega), hv.currLeaf_str,
            hnew_get, hnewLeafStr]; rfl
      old_nf_eq := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.1, hold_str i hlt hi]; exact hv.nf_eq i hlt
        · have hEq : i = newLeafId := by omega
          subst hEq; rw [hnew_get, hnewLeafStr]
          symm
          apply netFreq_eq_zero_of_not_node hS
          intro hnode
          have h1 := (isInfix_of_isSuffixTreeNode hnode).length_le; simp at h1
      active_inv :=
        { active_lt := fun s hs => by dsimp only; have := hv.active_lt s hs; omega
          activeSlot_none := fun i hi hnf => by
            dsimp only at hi hnf ⊢
            by_cases hlt : i < st.nodes.size
            · rw [(hold_fields i hlt hi).2.2.2.2.2.1] at hnf
              rw [(hold_fields i hlt hi).2.2.2.2.2.2.1]
              exact hv.activeSlot_none i hlt hnf
            · have hEq : i = newLeafId := by omega
              subst hEq; rw [hnew_get]
          activeSlot_some := fun i hi hpos => by
            dsimp only at hi hpos ⊢
            by_cases hlt : i < st.nodes.size
            · rw [(hold_fields i hlt hi).2.2.2.2.2.1] at hpos
              obtain ⟨s, hs, h1, h2⟩ := hv.activeSlot_some i hlt hpos
              exact ⟨s, hs, (hold_fields i hlt hi).2.2.2.2.2.2.1.trans h1, h2⟩
            · have hEq : i = newLeafId := by omega
              subst hEq; rw [hnew_get] at hpos; change 0 < 0 at hpos; omega
          active_inv := fun s hs => by
            dsimp only at hs ⊢
            have hid := hv.active_lt s hs
            rw [(hold_fields _ hid (by omega)).2.2.2.2.2.2.1,
              (hold_fields _ hid (by omega)).2.2.2.2.2.1]
            exact hv.active_inv s hs } }
  refine ⟨hpreState, hsz3, fun i hi hi' => hold_str i hi hi', ?_⟩
  rw [hpathLen] at hwlCost
  have hmul : ((climbedToV S a).card + 1) * btreeOpBound σ =
      (climbedToV S a).card * btreeOpBound σ + btreeOpBound σ := by
    rw [Nat.add_mul, Nat.one_mul]
  exact (Nat.add_le_add hwlCost hcChild).trans (by rw [hmul])

end Papers.arxiv_2410_06837
