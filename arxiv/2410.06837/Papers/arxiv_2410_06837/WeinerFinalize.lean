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

public import Papers.arxiv_2410_06837.WeinerTransition

import Mathlib.Tactic.Linarith

/-!
# Shared Pre-NF Invariant and `O(1)` Online Net-Frequency / Delta Finalizer

This module factors the common post-tree-update phase shared across all three Weiner transition
cases (`none`, hard Weiner link, soft Weiner link):

* `PreNFState`: representation invariant right after updating `STree(S) → STree(aS)` and Weiner
  links, while `nf` and `active` still hold the old `S` net frequencies (and `0` on new nodes).
* `NFTargetsSpec`: couples the up to four optional update node IDs `(inc1, inc2, dec1, dec2)` to
  `typeICond`, `typeIICond`, `typeIII1Cond`, and `typeIII2Cond`.
* `applyNFUpdates`, `computeNFDelta`: `O(1)` sequential `setNodeNF` updates and duplicate-free
  Problem-1 symmetric-difference emission.

## Main definitions

* `PreNFState`, `NFTargetsSpec`, `applyNFUpdates`, `computeNFDelta`.

## Main results

* `endsWithUniqueSentinel_cons`, `weinerLink_cons_of_le_hard`, `nodeStr_take_of_prefix`.
* `applyNFAndDelta_spec`: upgrades any `PreNFState` + `NFTargetsSpec` into a full
  `ValidState sentinel stFinal (a :: S)` plus an exact, duplicate-free Problem-1 delta decoding to
  `symmDiff (posNetFreq (a :: S)) (posNetFreq S)`.
-/

public section

namespace Papers.arxiv_2410_06837

open Cslib.DataStructure

/-! ### Helper lemmas for sentinel preservation and unchanged Weiner links -/

section Helpers

variable {α : Type} [LinearOrder α]

omit [LinearOrder α] in
/-- Prepending a non-sentinel character preserves `EndsWithUniqueSentinel`. -/
theorem endsWithUniqueSentinel_cons {sentinel a : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    EndsWithUniqueSentinel sentinel (a :: S) := by
  obtain ⟨T, rfl, hT⟩ := endsWithUniqueSentinel_iff.mp hS
  rw [endsWithUniqueSentinel_iff]
  refine ⟨a :: T, rfl, fun hmem => ?_⟩
  rcases List.mem_cons.mp hmem with rfl | hmemT
  · exact ha rfl
  · exact hT hmemT

/-- If `w <+: u <+: S` and `a :: u` is already a node of `STree(S)`, then `weinerLink S a w` is
completely unchanged when prepending `a` to `S`. -/
theorem weinerLink_cons_of_le_hard {sentinel a : α} {S w u y : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hwlink : weinerLink S a w = some y)
    (huNode : IsSuffixTreeNode S (a :: u)) (hwu : w <+: u) (huS : u <+: S) :
    weinerLink (a :: S) a w = some y := by
  obtain ⟨hwNode, hyNode, haw_y, hyMin⟩ := weinerLink_eq_some_iff.mp hwlink
  have hy_au : y <+: a :: u := hyMin (a :: u) huNode (List.cons_prefix_cons.mpr ⟨rfl, hwu⟩)
  rw [weinerLink_eq_some_iff]
  refine ⟨(isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hwNode),
    (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl hyNode), haw_y, fun x hxNode haw_x => ?_⟩
  rcases (isSuffixTreeNode_cons_iff hS ha).mp hxNode with hxS | rfl | ⟨v', hv', rfl⟩
  · exact hyMin x hxS haw_x
  · exact hy_au.trans (List.cons_prefix_cons.mpr ⟨rfl, huS⟩)
  · obtain ⟨_, _, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hv'
    have huOcc : 0 < occ S (a :: u) :=
      occ_pos_of_isInfix (List.cons_ne_nil a u) (isInfix_of_isSuffixTreeNode huNode)
    exact hy_au.trans (List.cons_prefix_cons.mpr ⟨rfl, hvMax u huS huOcc⟩)

omit [LinearOrder α] in
/-- Truncating a node's depth to the length of a prefix `w <+: nodeStr revText nd` decodes
to `w`. -/
theorem nodeStr_take_of_prefix {revText : Array α} {nd : STNode α} {w : List α}
    (hd : nd.depth ≤ nd.suffixLen) (hk : nd.suffixLen ≤ revText.size)
    (hpre : w <+: nodeStr revText nd) :
    nodeStr revText { nd with depth := w.length } = w := by
  have hlen : w.length ≤ nd.depth := by
    have := hpre.length_le; rwa [length_nodeStr hd hk] at this
  rw [← nodeStr_take_eq hlen]
  exact (List.prefix_iff_eq_take.mp hpre).symm

/-- Under a unique sentinel, any string not in `STree(S)` has net frequency `0`. -/
theorem netFreq_eq_zero_of_not_node {sentinel : α} {S w : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (hnot : ¬ IsSuffixTreeNode S w) :
    netFreq S w = 0 := by
  by_contra hne
  have hm := isMaximalRepeat_of_netFreq_pos (Nat.pos_of_ne_zero hne)
  exact hnot (isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_iff.mpr
    (hS.isRightMaximal_iff_two_le_card_rightExt.mp (isMaximalRepeat_iff.mp hm).2)))))

end Helpers

/-! ### Shared pre-NF invariant and unified `O(1)` NF + Problem-1 delta finalizer -/

section FinalizeNF

variable {α : Type} [LinearOrder α]

/-- Intermediate state invariant right after updating the suffix tree and Weiner links for
`a :: S`, while `nf` and `active` still hold the old `S` net frequencies (with `0` on new nodes). -/
structure PreNFState (sentinel : α) (st : WeinerNFState α) (S : List α) (a : α) : Prop where
  /-- `a :: S` terminates with the unique sentinel. -/
  sentinel_ok : EndsWithUniqueSentinel sentinel (a :: S)
  /-- `revText` equals `(a :: S).reverse`. -/
  revText_eq : st.revText.toList.reverse = a :: S
  /-- The node arena is nonempty (root `0`). -/
  nodes_pos : 0 < st.nodes.size
  /-- Root metadata. -/
  root_parent : (st.nodes[0]'nodes_pos).parent = none
  root_depth : (st.nodes[0]'nodes_pos).depth = 0
  root_suffixLen : (st.nodes[0]'nodes_pos).suffixLen = 0
  root_isLeaf : (st.nodes[0]'nodes_pos).isLeaf = false
  root_slink : (st.nodes[0]'nodes_pos).slink = none
  /-- `currLeaf` represents `a :: S`. -/
  currLeaf_lt : st.currLeaf < st.nodes.size
  currLeaf_str : nodeStr st.revText (st.nodes[st.currLeaf]'currLeaf_lt) = a :: S
  /-- Per-node bounds and suffix-tree validity. -/
  depth_le_suffixLen : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).depth ≤ (st.nodes[i]'hi).suffixLen
  suffixLen_le : ∀ i (hi : i < st.nodes.size), (st.nodes[i]'hi).suffixLen ≤ st.revText.size
  isNode : ∀ i (hi : i < st.nodes.size),
    IsSuffixTreeNode (a :: S) (nodeStr st.revText (st.nodes[i]'hi))
  isLeaf_iff : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).isLeaf = true ↔ IsLeafNode (a :: S) (nodeStr st.revText (st.nodes[i]'hi))
  leaf_suffixLen : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).isLeaf = true → (st.nodes[i]'hi).suffixLen = (st.nodes[i]'hi).depth
  /-- Bijection with `STree(a :: S)`. -/
  node_inj : ∀ i (hi : i < st.nodes.size) j (hj : j < st.nodes.size),
    nodeStr st.revText (st.nodes[i]'hi) = nodeStr st.revText (st.nodes[j]'hj) → i = j
  node_surj : ∀ w, IsSuffixTreeNode (a :: S) w →
    ∃ i, ∃ hi : i < st.nodes.size, nodeStr st.revText (st.nodes[i]'hi) = w
  /-- Parent, child, Weiner-link, and leaf-slink invariants for `a :: S`. -/
  parent_spec : ∀ i (hi : i < st.nodes.size), 0 < i →
    ∃ p, ∃ hp : p < st.nodes.size, (st.nodes[i]'hi).parent = some p ∧
      parentNode (a :: S) (nodeStr st.revText (st.nodes[i]'hi)) =
        some (nodeStr st.revText (st.nodes[p]'hp))
  children_wf : ∀ i (hi : i < st.nodes.size), BTree.IsWF 2 (st.nodes[i]'hi).children
  children_spec : ∀ i (hi : i < st.nodes.size) (c : α) (j : ℕ),
    BTree.lookup c (st.nodes[i]'hi).children = some j ↔
      ∃ hj : j < st.nodes.size,
        outEdgeChar (a :: S) (nodeStr st.revText (st.nodes[i]'hi))
          (nodeStr st.revText (st.nodes[j]'hj)) c
  wlinks_wf : ∀ i (hi : i < st.nodes.size), BTree.IsWF 2 (st.nodes[i]'hi).wlinks
  wlinks_spec : ∀ i (hi : i < st.nodes.size) (c : α) (j : ℕ) (isHard : Bool),
    BTree.lookup c (st.nodes[i]'hi).wlinks = some (j, isHard) ↔
      ∃ hj : j < st.nodes.size,
        weinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hi)) =
          some (nodeStr st.revText (st.nodes[j]'hj)) ∧
        (isHard = true ↔
          IsHardWeinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hi))
            (nodeStr st.revText (st.nodes[j]'hj)))
  leaf_slink_spec : ∀ i (hi : i < st.nodes.size), (st.nodes[i]'hi).isLeaf = true →
    ∃ j, ∃ hj : j < st.nodes.size, (st.nodes[i]'hi).slink = some j ∧
      nodeStr st.revText (st.nodes[j]'hj) = (nodeStr st.revText (st.nodes[i]'hi)).tail
  /-- Pre-update net frequencies equal `netFreq S` (`0` on newly created nodes). -/
  old_nf_eq : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).nf = netFreq S (nodeStr st.revText (st.nodes[i]'hi))
  /-- Active list invariants still hold before applying the NF updates. -/
  active_inv : ActiveInv st

/-- Specification coupling the four optional update node IDs to `typeICond`, `typeIICond`,
`typeIII1Cond`, and `typeIII2Cond`. -/
structure NFTargetsSpec (st : WeinerNFState α) (S : List α) (a : α)
    (inc1 inc2 dec1 dec2 : Option ℕ) : Prop where
  /-- Type (i) target node ID characterization. -/
  inc1_iff : ∀ i (hi : i < st.nodes.size),
    inc1 = some i ↔ typeICond S a (nodeStr st.revText (st.nodes[i]'hi))
  /-- Type (i) target node ID bound. -/
  inc1_lt : ∀ i, inc1 = some i → i < st.nodes.size
  /-- Type (ii) target node ID characterization. -/
  inc2_iff : ∀ i (hi : i < st.nodes.size),
    inc2 = some i ↔ typeIICond S a (nodeStr st.revText (st.nodes[i]'hi))
  /-- Type (ii) target node ID bound. -/
  inc2_lt : ∀ i, inc2 = some i → i < st.nodes.size
  /-- Type (iii)-1 target node ID characterization. -/
  dec1_iff : ∀ i (hi : i < st.nodes.size),
    dec1 = some i ↔ typeIII1Cond S a (nodeStr st.revText (st.nodes[i]'hi))
  /-- Type (iii)-1 target node ID bound. -/
  dec1_lt : ∀ i, dec1 = some i → i < st.nodes.size
  /-- Type (iii)-2 target node ID characterization. -/
  dec2_iff : ∀ i (hi : i < st.nodes.size),
    dec2 = some i ↔ typeIII2Cond S a (nodeStr st.revText (st.nodes[i]'hi))
  /-- Type (iii)-2 target node ID bound. -/
  dec2_lt : ∀ i, dec2 = some i → i < st.nodes.size

private def applyOptInc (st : WeinerNFState α) : Option ℕ → WeinerNFState α
  | none => st
  | some id =>
    if h : id < st.nodes.size then setNodeNF st id ((st.nodes[id]'h).nf + 1) else st

private def applyOptDec (st : WeinerNFState α) : Option ℕ → WeinerNFState α
  | none => st
  | some id =>
    if h : id < st.nodes.size then setNodeNF st id ((st.nodes[id]'h).nf - 1) else st

/-- Applies the up to four `O(1)` online net-frequency updates (`inc1`, `inc2`, `dec1`, `dec2`)
sequentially via `setNodeNF`. -/
def applyNFUpdates (st : WeinerNFState α) (inc1 inc2 dec1 dec2 : Option ℕ) : WeinerNFState α :=
  applyOptDec (applyOptDec (applyOptInc (applyOptInc st inc1) inc2) dec1) dec2

private def dedupNatList : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x ∈ xs then dedupNatList xs else x :: dedupNatList xs

private theorem dedupNatList_nodup (l : List ℕ) : (dedupNatList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    dsimp only [dedupNatList]
    split_ifs with hmem
    · exact ih
    · refine List.nodup_cons.mpr ⟨fun hx => hmem ?_, ih⟩
      clear ih hmem
      induction xs with
      | nil => simp [dedupNatList] at hx
      | cons y ys ihy =>
        dsimp only [dedupNatList] at hx
        split_ifs at hx with hy
        · exact List.mem_cons_of_mem y (ihy hx)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem y (ihy hx')

private theorem mem_dedupNatList_iff (x : ℕ) (l : List ℕ) : x ∈ dedupNatList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupNatList]
  | cons y ys ih =>
    dsimp only [dedupNatList]
    split_ifs with hy
    · rw [ih, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun hEq => hEq ▸ hy) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

private def emitNodeDelta (stOld stNew : WeinerNFState α) (id : ℕ) : List (ℕ × ℕ × ℕ) :=
  if hOld : id < stOld.nodes.size then
    if hNew : id < stNew.nodes.size then
      let oldNF := (stOld.nodes[id]'hOld).nf
      let ndNew := stNew.nodes[id]'hNew
      let newNF := ndNew.nf
      if oldNF == newNF then []
      else
        let startPos := stNew.revText.size - ndNew.suffixLen
        let len := ndNew.depth
        (if 0 < newNF then [(startPos, len, newNF)] else []) ++
        (if 0 < oldNF then [(startPos, len, oldNF)] else [])
    else []
  else []

/-- Emits the duplicate-free Problem-1 symmetric-difference spans `(startPos, len, freq)` from the
deduplicated touched node IDs in `O(1)` time. -/
def computeNFDelta (stOld stNew : WeinerNFState α)
    (inc1 inc2 dec1 dec2 : Option ℕ) : List (ℕ × ℕ × ℕ) :=
  let raw := [inc1, inc2, dec1, dec2].filterMap id
  (dedupNatList raw).flatMap (emitNodeDelta stOld stNew)

omit [LinearOrder α] in
private theorem applyOptInc_spec {st : WeinerNFState α} {opt : Option ℕ}
    (hact : ActiveInv st) (hlt : ∀ id, opt = some id → id < st.nodes.size) :
    let st' := applyOptInc st opt
    st'.revText = st.revText ∧ st'.currLeaf = st.currLeaf ∧ st'.nodes.size = st.nodes.size ∧
    (∀ i (hi : i < st.nodes.size) (hi' : i < st'.nodes.size),
      (st'.nodes[i]'hi').parent = (st.nodes[i]'hi).parent ∧
      (st'.nodes[i]'hi').depth = (st.nodes[i]'hi).depth ∧
      (st'.nodes[i]'hi').suffixLen = (st.nodes[i]'hi).suffixLen ∧
      (st'.nodes[i]'hi').isLeaf = (st.nodes[i]'hi).isLeaf ∧
      (st'.nodes[i]'hi').children = (st.nodes[i]'hi).children ∧
      (st'.nodes[i]'hi').wlinks = (st.nodes[i]'hi).wlinks ∧
      (st'.nodes[i]'hi').slink = (st.nodes[i]'hi).slink ∧
      (st'.nodes[i]'hi').nf =
        (st.nodes[i]'hi).nf + if opt = some i then 1 else 0) ∧
    ActiveInv st' := by
  cases opt with
  | none =>
    dsimp only [applyOptInc]
    refine ⟨rfl, rfl, rfl, fun i hi _ => ?_, hact⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
  | some id =>
    have hid : id < st.nodes.size := hlt id rfl
    dsimp only [applyOptInc]
    simp only [hid, ↓reduceDIte]
    obtain ⟨hr, hc, hs, hnd, hact'⟩ := setNodeNF_spec hact hid (newNF := (st.nodes[id]'hid).nf + 1)
    refine ⟨hr, hc, hs, fun i hi hi' => ?_, hact'⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hnd i hi hi'
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rw [h8]
    by_cases hEq : i = id
    · subst hEq; simp
    · simp [hEq, Ne.symm hEq]

omit [LinearOrder α] in
private theorem applyOptDec_spec {st : WeinerNFState α} {opt : Option ℕ}
    (hact : ActiveInv st) (hlt : ∀ id, opt = some id → id < st.nodes.size) :
    let st' := applyOptDec st opt
    st'.revText = st.revText ∧ st'.currLeaf = st.currLeaf ∧ st'.nodes.size = st.nodes.size ∧
    (∀ i (hi : i < st.nodes.size) (hi' : i < st'.nodes.size),
      (st'.nodes[i]'hi').parent = (st.nodes[i]'hi).parent ∧
      (st'.nodes[i]'hi').depth = (st.nodes[i]'hi).depth ∧
      (st'.nodes[i]'hi').suffixLen = (st.nodes[i]'hi).suffixLen ∧
      (st'.nodes[i]'hi').isLeaf = (st.nodes[i]'hi).isLeaf ∧
      (st'.nodes[i]'hi').children = (st.nodes[i]'hi).children ∧
      (st'.nodes[i]'hi').wlinks = (st.nodes[i]'hi).wlinks ∧
      (st'.nodes[i]'hi').slink = (st.nodes[i]'hi).slink ∧
      (st'.nodes[i]'hi').nf =
        (st.nodes[i]'hi).nf - if opt = some i then 1 else 0) ∧
    ActiveInv st' := by
  cases opt with
  | none =>
    dsimp only [applyOptDec]
    refine ⟨rfl, rfl, rfl, fun i hi _ => ?_, hact⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
  | some id =>
    have hid : id < st.nodes.size := hlt id rfl
    dsimp only [applyOptDec]
    simp only [hid, ↓reduceDIte]
    obtain ⟨hr, hc, hs, hnd, hact'⟩ := setNodeNF_spec hact hid (newNF := (st.nodes[id]'hid).nf - 1)
    refine ⟨hr, hc, hs, fun i hi hi' => ?_, hact'⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hnd i hi hi'
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    rw [h8]
    by_cases hEq : i = id
    · subst hEq; simp
    · simp [hEq, Ne.symm hEq]

/-- Upgrades any `PreNFState` + `NFTargetsSpec` into a full `ValidState sentinel stFinal (a :: S)`
and proves that `computeNFDelta` decodes to a duplicate-free listing of
`symmDiff (posNetFreq (a :: S)) (posNetFreq S)`. -/
theorem applyNFAndDelta_spec {sentinel a : α} {S : List α} {stTree : WeinerNFState α}
    {inc1 inc2 dec1 dec2 : Option ℕ}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel)
    (hpre : PreNFState sentinel stTree S a)
    (htgt : NFTargetsSpec stTree S a inc1 inc2 dec1 dec2) :
    let stFinal := applyNFUpdates stTree inc1 inc2 dec1 dec2
    let delta := computeNFDelta stTree stFinal inc1 inc2 dec1 dec2
    ValidState sentinel stFinal (a :: S) ∧
    (delta.map fun t => (decodeSpan (a :: S) t.1 t.2.1, t.2.2)).Nodup ∧
    (delta.map fun t => (decodeSpan (a :: S) t.1 t.2.1, t.2.2)).toFinset =
      symmDiff (posNetFreq (a :: S)) (posNetFreq S) := by
  set st1 := applyOptInc stTree inc1
  obtain ⟨hr1, hc1, hs1, hn1, ha1⟩ := applyOptInc_spec hpre.active_inv htgt.inc1_lt
  set st2 := applyOptInc st1 inc2
  obtain ⟨hr2, hc2, hs2, hn2, ha2⟩ :=
    applyOptInc_spec ha1 (fun id h => hs1.symm ▸ htgt.inc2_lt id h)
  set st3 := applyOptDec st2 dec1
  obtain ⟨hr3, hc3, hs3, hn3, ha3⟩ :=
    applyOptDec_spec ha2 (fun id h => (hs2.trans hs1).symm ▸ htgt.dec1_lt id h)
  set stFinal := applyOptDec st3 dec2
  obtain ⟨hr4, hc4, hs4, hn4, ha4⟩ :=
    applyOptDec_spec ha3 (fun id h => (hs3.trans (hs2.trans hs1)).symm ▸ htgt.dec2_lt id h)
  have hrev : stFinal.revText = stTree.revText := hr4.trans (hr3.trans (hr2.trans hr1))
  have hcur : stFinal.currLeaf = stTree.currLeaf := hc4.trans (hc3.trans (hc2.trans hc1))
  have hsz : stFinal.nodes.size = stTree.nodes.size := hs4.trans (hs3.trans (hs2.trans hs1))
  have hfield : ∀ i (hi : i < stTree.nodes.size) (hi' : i < stFinal.nodes.size),
      (stFinal.nodes[i]'hi').parent = (stTree.nodes[i]'hi).parent ∧
      (stFinal.nodes[i]'hi').depth = (stTree.nodes[i]'hi).depth ∧
      (stFinal.nodes[i]'hi').suffixLen = (stTree.nodes[i]'hi).suffixLen ∧
      (stFinal.nodes[i]'hi').isLeaf = (stTree.nodes[i]'hi).isLeaf ∧
      (stFinal.nodes[i]'hi').children = (stTree.nodes[i]'hi).children ∧
      (stFinal.nodes[i]'hi').wlinks = (stTree.nodes[i]'hi).wlinks ∧
      (stFinal.nodes[i]'hi').slink = (stTree.nodes[i]'hi).slink ∧
      (stFinal.nodes[i]'hi').nf =
        netFreq (a :: S) (nodeStr stTree.revText (stTree.nodes[i]'hi)) := by
    intro i hi hi'
    have h1 := hn1 i hi (hs1.symm ▸ hi)
    have h2 := hn2 i (hs1.symm ▸ hi) ((hs2.trans hs1).symm ▸ hi)
    have h3 := hn3 i ((hs2.trans hs1).symm ▸ hi) ((hs3.trans (hs2.trans hs1)).symm ▸ hi)
    have h4 := hn4 i ((hs3.trans (hs2.trans hs1)).symm ▸ hi) hi'
    refine ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)),
      h4.2.1.trans (h3.2.1.trans (h2.2.1.trans h1.2.1)),
      h4.2.2.1.trans (h3.2.2.1.trans (h2.2.2.1.trans h1.2.2.1)),
      h4.2.2.2.1.trans (h3.2.2.2.1.trans (h2.2.2.2.1.trans h1.2.2.2.1)),
      h4.2.2.2.2.1.trans (h3.2.2.2.2.1.trans (h2.2.2.2.2.1.trans h1.2.2.2.2.1)),
      h4.2.2.2.2.2.1.trans (h3.2.2.2.2.2.1.trans (h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1)),
      h4.2.2.2.2.2.2.1.trans (h3.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1)),
      ?_⟩
    have hnfEq : (stFinal.nodes[i]'hi').nf =
        (((stTree.nodes[i]'hi).nf + if inc1 = some i then 1 else 0) +
          if inc2 = some i then 1 else 0) -
          (if dec1 = some i then 1 else 0) -
          (if dec2 = some i then 1 else 0) := by
      have := h4.2.2.2.2.2.2.2
      rw [h3.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2, h1.2.2.2.2.2.2.2] at this
      exact this
    rw [hpre.old_nf_eq i hi] at hnfEq
    classical
    have hmaster := netFreq_cons_add_eq hS ha (w := nodeStr stTree.revText (stTree.nodes[i]'hi))
    have hcI : (if inc1 = some i then (1 : ℕ) else 0) =
        (if typeICond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) then 1 else 0) := by
      by_cases h : inc1 = some i
      · simp [h, (htgt.inc1_iff i hi).mp h]
      · have h' : ¬ typeICond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) :=
          fun hc => h ((htgt.inc1_iff i hi).mpr hc)
        simp [h, h']
    have hcII : (if inc2 = some i then (1 : ℕ) else 0) =
        (if typeIICond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) then 1 else 0) := by
      by_cases h : inc2 = some i
      · simp [h, (htgt.inc2_iff i hi).mp h]
      · have h' : ¬ typeIICond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) :=
          fun hc => h ((htgt.inc2_iff i hi).mpr hc)
        simp [h, h']
    have hcIII1 : (if dec1 = some i then (1 : ℕ) else 0) =
        (if typeIII1Cond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) then 1 else 0) := by
      by_cases h : dec1 = some i
      · simp [h, (htgt.dec1_iff i hi).mp h]
      · have h' : ¬ typeIII1Cond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) :=
          fun hc => h ((htgt.dec1_iff i hi).mpr hc)
        simp [h, h']
    have hcIII2 : (if dec2 = some i then (1 : ℕ) else 0) =
        (if typeIII2Cond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) then 1 else 0) := by
      by_cases h : dec2 = some i
      · simp [h, (htgt.dec2_iff i hi).mp h]
      · have h' : ¬ typeIII2Cond S a (nodeStr stTree.revText (stTree.nodes[i]'hi)) :=
          fun hc => h ((htgt.dec2_iff i hi).mpr hc)
        simp [h, h']
    rw [hcI, hcII, hcIII1, hcIII2] at hnfEq
    rw [hnfEq]
    omega
  have hstr : ∀ i (hi : i < stTree.nodes.size) (hi' : i < stFinal.nodes.size),
      nodeStr stFinal.revText (stFinal.nodes[i]'hi') =
        nodeStr stTree.revText (stTree.nodes[i]'hi) := by
    intro i hi hi'
    have hf := hfield i hi hi'
    rw [hrev]
    exact nodeStr_congr hf.2.1 hf.2.2.1
  have hvFinal : ValidState sentinel stFinal (a :: S) :=
    { sentinel_ok := hpre.sentinel_ok
      revText_eq := hrev ▸ hpre.revText_eq
      nodes_pos := hsz ▸ hpre.nodes_pos
      root_parent := (hfield 0 hpre.nodes_pos (hsz ▸ hpre.nodes_pos)).1.trans hpre.root_parent
      root_depth := (hfield 0 hpre.nodes_pos (hsz ▸ hpre.nodes_pos)).2.1.trans hpre.root_depth
      root_suffixLen :=
        (hfield 0 hpre.nodes_pos (hsz ▸ hpre.nodes_pos)).2.2.1.trans hpre.root_suffixLen
      root_isLeaf :=
        (hfield 0 hpre.nodes_pos (hsz ▸ hpre.nodes_pos)).2.2.2.1.trans hpre.root_isLeaf
      root_slink :=
        (hfield 0 hpre.nodes_pos (hsz ▸ hpre.nodes_pos)).2.2.2.2.2.2.1.trans hpre.root_slink
      currLeaf_lt := by rw [hcur, hsz]; exact hpre.currLeaf_lt
      currLeaf_str := by
        have hlt0 : stFinal.currLeaf < stTree.nodes.size := by rw [hcur]; exact hpre.currLeaf_lt
        rw [hstr _ hlt0 (by rw [hcur, hsz]; exact hpre.currLeaf_lt)]
        simp only [hcur]; exact hpre.currLeaf_str
      depth_le_suffixLen := fun i hi' => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.1, (hfield i hi hi').2.2.1]
        exact hpre.depth_le_suffixLen i hi
      suffixLen_le := fun i hi' => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.2.1, hrev]
        exact hpre.suffixLen_le i hi
      isNode := fun i hi' => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [hstr i hi hi']; exact hpre.isNode i hi
      isLeaf_iff := fun i hi' => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.2.2.1, hstr i hi hi']; exact hpre.isLeaf_iff i hi
      leaf_suffixLen := fun i hi' hlf => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.2.2.1] at hlf
        rw [(hfield i hi hi').2.2.1, (hfield i hi hi').2.1]
        exact hpre.leaf_suffixLen i hi hlf
      node_inj := fun i hi' j hj' hEq => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        have hj : j < stTree.nodes.size := hsz ▸ hj'
        rw [hstr i hi hi', hstr j hj hj'] at hEq
        exact hpre.node_inj i hi j hj hEq
      node_surj := fun w hw => by
        obtain ⟨i, hi, hiStr⟩ := hpre.node_surj w hw
        exact ⟨i, hsz.symm ▸ hi, (hstr i hi (hsz.symm ▸ hi)).trans hiStr⟩
      parent_spec := fun i hi' hpos => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        obtain ⟨p, hp, hpar, hparStr⟩ := hpre.parent_spec i hi hpos
        refine ⟨p, hsz.symm ▸ hp, (hfield i hi hi').1.trans hpar, ?_⟩
        rw [hstr i hi hi', hstr p hp (hsz.symm ▸ hp)]; exact hparStr
      children_wf := fun i hi' => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.2.2.2.1]; exact hpre.children_wf i hi
      children_spec := fun i hi' c j => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.2.2.2.1, hpre.children_spec i hi c j]
        constructor
        · rintro ⟨hj, hout⟩
          refine ⟨hsz.symm ▸ hj, ?_⟩
          rw [hstr i hi hi', hstr j hj (hsz.symm ▸ hj)]; exact hout
        · rintro ⟨hj', hout⟩
          have hj : j < stTree.nodes.size := hsz ▸ hj'
          rw [hstr i hi hi', hstr j hj hj'] at hout
          exact ⟨hj, hout⟩
      wlinks_wf := fun i hi' => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.2.2.2.2.1]; exact hpre.wlinks_wf i hi
      wlinks_spec := fun i hi' c j isHard => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.2.2.2.2.1, hpre.wlinks_spec i hi c j isHard]
        constructor
        · rintro ⟨hj, hwl, hh⟩
          refine ⟨hsz.symm ▸ hj, ?_, ?_⟩
          · rw [hstr i hi hi', hstr j hj (hsz.symm ▸ hj)]; exact hwl
          · rw [hstr i hi hi', hstr j hj (hsz.symm ▸ hj)]; exact hh
        · rintro ⟨hj', hwl, hh⟩
          have hj : j < stTree.nodes.size := hsz ▸ hj'
          rw [hstr i hi hi', hstr j hj hj'] at hwl hh
          exact ⟨hj, hwl, hh⟩
      leaf_slink_spec := fun i hi' hlf => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [(hfield i hi hi').2.2.2.1] at hlf
        obtain ⟨j, hj, hsl, htail⟩ := hpre.leaf_slink_spec i hi hlf
        refine ⟨j, hsz.symm ▸ hj, (hfield i hi hi').2.2.2.2.2.2.1.trans hsl, ?_⟩
        rw [hstr i hi hi', hstr j hj (hsz.symm ▸ hj)]; exact htail
      nf_eq := fun i hi' => by
        have hi : i < stTree.nodes.size := hsz ▸ hi'
        rw [hstr i hi hi']; exact (hfield i hi hi').2.2.2.2.2.2.2
      active_lt := ha4.active_lt
      activeSlot_none := ha4.activeSlot_none
      activeSlot_some := ha4.activeSlot_some
      active_inv := ha4.active_inv }
  -- Prove delta `Nodup` and `toFinset = symmDiff (posNetFreq (a :: S)) (posNetFreq S)`
  set raw := [inc1, inc2, dec1, dec2].filterMap id
  set ids := dedupNatList raw
  have hidsLt : ∀ id ∈ ids, id < stTree.nodes.size := by
    intro id hid
    rw [mem_dedupNatList_iff] at hid
    simp only [raw, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id_eq] at hid
    rcases hid with ⟨opt, rfl | rfl | rfl | rfl, hEq⟩
    · exact htgt.inc1_lt id hEq
    · exact htgt.inc2_lt id hEq
    · exact htgt.dec1_lt id hEq
    · exact htgt.dec2_lt id hEq
  let decFn : ℕ × ℕ × ℕ → List α × ℕ := fun t => (decodeSpan (a :: S) t.1 t.2.1, t.2.2)
  have hemit_decode : ∀ id (hid : id < stTree.nodes.size),
      (emitNodeDelta stTree stFinal id).map decFn =
        let w := nodeStr stTree.revText (stTree.nodes[id]'hid)
        let oldNF := netFreq S w
        let newNF := netFreq (a :: S) w
        if oldNF = newNF then []
        else (if 0 < newNF then [(w, newNF)] else []) ++
             (if 0 < oldNF then [(w, oldNF)] else []) := by
    intro id hid
    have hid' : id < stFinal.nodes.size := hsz.symm ▸ hid
    dsimp only [emitNodeDelta]
    simp only [hid, hid', ↓reduceDIte]
    have hnfO : (stTree.nodes[id]'hid).nf =
        netFreq S (nodeStr stTree.revText (stTree.nodes[id]'hid)) :=
      hpre.old_nf_eq id hid
    have hnfN : (stFinal.nodes[id]'hid').nf =
        netFreq (a :: S) (nodeStr stTree.revText (stTree.nodes[id]'hid)) :=
      (hfield id hid hid').2.2.2.2.2.2.2
    have hdec : decodeSpan (a :: S)
        (stFinal.revText.size - (stFinal.nodes[id]'hid').suffixLen)
        (stFinal.nodes[id]'hid').depth = nodeStr stTree.revText (stTree.nodes[id]'hid) := by
      have hlenRev : stFinal.revText.size = (a :: S).length := hvFinal.revText_size_eq
      rw [hlenRev, ← nodeStr_eq_decodeSpan hvFinal.revText_eq
        (hlenRev ▸ hvFinal.suffixLen_le id hid')]
      exact hstr id hid hid'
    rw [hnfO, hnfN]
    by_cases hEq : netFreq S (nodeStr stTree.revText (stTree.nodes[id]'hid)) =
        netFreq (a :: S) (nodeStr stTree.revText (stTree.nodes[id]'hid))
    · simp [hEq]
    · have hbeq : (netFreq S (nodeStr stTree.revText (stTree.nodes[id]'hid)) ==
          netFreq (a :: S) (nodeStr stTree.revText (stTree.nodes[id]'hid))) = false :=
        beq_false_of_ne hEq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hEq, List.map_append]
      congr 1
      · split_ifs <;> simp [decFn, hdec]
      · split_ifs <;> simp [decFn, hdec]
  have hnodup_map : ((computeNFDelta stTree stFinal inc1 inc2 dec1 dec2).map decFn).Nodup := by
    change ((ids.flatMap (emitNodeDelta stTree stFinal)).map decFn).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro id hid
      have hidLt := hidsLt id hid
      rw [hemit_decode id hidLt]
      dsimp only
      split_ifs with hEq hN hO
      · exact List.nodup_nil
      · simp [List.nodup_cons, Ne.symm hEq]
      · simp
      · simp
      · exact List.nodup_nil
    · refine (dedupNatList_nodup raw).imp_of_mem ?_
      intro id₁ id₂ h1 h2 hne p hp1 hp2
      have h1Lt := hidsLt id₁ h1
      have h2Lt := hidsLt id₂ h2
      dsimp only at hp1 hp2
      rw [hemit_decode id₁ h1Lt] at hp1
      rw [hemit_decode id₂ h2Lt] at hp2
      have hp1_fst : p.1 = nodeStr stTree.revText (stTree.nodes[id₁]'h1Lt) := by
        dsimp only at hp1
        split_ifs at hp1 <;>
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false,
            false_or] at hp1
        · rcases hp1 with rfl | rfl <;> rfl
        · rw [hp1]
        · rw [hp1]
      have hp2_fst : p.1 = nodeStr stTree.revText (stTree.nodes[id₂]'h2Lt) := by
        dsimp only at hp2
        split_ifs at hp2 <;>
          simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false,
            false_or] at hp2
        · rcases hp2 with rfl | rfl <;> rfl
        · rw [hp2]
        · rw [hp2]
      exact hne (hpre.node_inj id₁ h1Lt id₂ h2Lt (hp1_fst.symm.trans hp2_fst))
  have hfinset : ((computeNFDelta stTree stFinal inc1 inc2 dec1 dec2).map decFn).toFinset =
      symmDiff (posNetFreq (a :: S)) (posNetFreq S) := by
    ext ⟨w, k⟩
    change (w, k) ∈ ((ids.flatMap (emitNodeDelta stTree stFinal)).map decFn).toFinset ↔ _
    rw [List.mem_toFinset, List.map_flatMap, List.mem_flatMap, Finset.mem_symmDiff,
      mem_posNetFreq_iff, mem_posNetFreq_iff]
    constructor
    · rintro ⟨id, hid, hmem⟩
      have hidLt := hidsLt id hid
      rw [hemit_decode id hidLt] at hmem
      dsimp only at hmem
      split_ifs at hmem with hEq hN hO1 hO2
      · simp at hmem
      · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨⟨isMaximalRepeat_of_netFreq_pos hN, hN, rfl⟩, fun h => hEq h.2.2.symm⟩
        · exact Or.inr ⟨⟨isMaximalRepeat_of_netFreq_pos hO1, hO1, rfl⟩, fun h => hEq h.2.2⟩
      · simp only [List.append_nil, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact Or.inl ⟨⟨isMaximalRepeat_of_netFreq_pos hN, hN, rfl⟩, fun h => hEq h.2.2.symm⟩
      · simp only [List.nil_append, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact Or.inr ⟨⟨isMaximalRepeat_of_netFreq_pos hO2, hO2, rfl⟩, fun h => hEq h.2.2⟩
      · simp at hmem
    · intro hsym
      have hneNF : netFreq (a :: S) w ≠ netFreq S w := by
        intro hEq
        rcases hsym with ⟨⟨_, hkPos, rfl⟩, hnot⟩ | ⟨⟨_, hkPos, rfl⟩, hnot⟩
        · exact hnot ⟨isMaximalRepeat_of_netFreq_pos (by omega), by omega, hEq⟩
        · exact hnot ⟨isMaximalRepeat_of_netFreq_pos (by omega), by omega, hEq.symm⟩
      have hwNode : IsSuffixTreeNode (a :: S) w := by
        rcases hsym with ⟨⟨hm, _, _⟩, _⟩ | ⟨⟨hm, _, _⟩, _⟩
        · exact isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_iff.mpr
            ((hpre.sentinel_ok.isRightMaximal_iff_two_le_card_rightExt).mp
              (isMaximalRepeat_iff.mp hm).2))))
        · exact (isSuffixTreeNode_cons_iff hS ha).mpr (Or.inl (isSuffixTreeNode_iff.mpr
            (Or.inr (Or.inl (isInternalBranchingNode_iff.mpr
              ((hS.isRightMaximal_iff_two_le_card_rightExt).mp
                (isMaximalRepeat_iff.mp hm).2))))))
      obtain ⟨id, hid, hidStr⟩ := hpre.node_surj w hwNode
      have hidMem : id ∈ ids := by
        rw [mem_dedupNatList_iff]
        simp only [raw, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id_eq]
        rcases update_cond_of_netFreq_ne hS ha hneNF with h1 | h2 | h3 | h4
        · exact ⟨inc1, Or.inl rfl, (htgt.inc1_iff id hid).mpr (hidStr.symm ▸ h1)⟩
        · exact ⟨inc2, Or.inr (Or.inl rfl), (htgt.inc2_iff id hid).mpr (hidStr.symm ▸ h2)⟩
        · exact ⟨dec1, Or.inr (Or.inr (Or.inl rfl)), (htgt.dec1_iff id hid).mpr (hidStr.symm ▸ h3)⟩
        · exact ⟨dec2, Or.inr (Or.inr (Or.inr rfl)), (htgt.dec2_iff id hid).mpr (hidStr.symm ▸ h4)⟩
      refine ⟨id, hidMem, ?_⟩
      rw [hemit_decode id hid]
      dsimp only
      rw [hidStr]
      have hneSym : netFreq S w ≠ netFreq (a :: S) w := Ne.symm hneNF
      simp only [hneSym, ↓reduceIte, List.mem_append]
      rcases hsym with ⟨⟨_, hkPos, rfl⟩, _⟩ | ⟨⟨_, hkPos, rfl⟩, _⟩
      · left; have hpos : 0 < netFreq (a :: S) w := by omega
        simp [hpos]
      · right; have hpos : 0 < netFreq S w := by omega
        simp [hpos]
  exact ⟨hvFinal, hnodup_map, hfinset⟩

end FinalizeNF

end Papers.arxiv_2410_06837
