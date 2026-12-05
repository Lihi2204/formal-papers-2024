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

public import Papers.arxiv_2410_06837.OnlineNFUpdate
public import CslibFrontier.DataStructure.BTree.Comparisons.Insert

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Concrete Online Suffix-Tree & Net-Frequency Data Structure

This module defines the concrete `O(n)`-space data structure `WeinerNFState α` implementing
Weiner's online suffix tree augmented with per-node net-frequency counters and an `O(1)`
swap-with-last active list `active` (`\mathcal{L}` in `main.tex:378-393`), using balanced 2-3-4
B-trees (`Cslib.DataStructure.BTree` of minimum degree `t = 2`) for child edges and Weiner links.

## Main definitions

* `btreeOpBound`: explicit `O(log σ)` comparison bound `4 * (log₂((σ + 1) / 2) + 1) + 1`.
* `STNode`, `WeinerNFState`: concrete suffix-tree node and online state storing the reversed text
  `revText`, node arena `nodes`, current full-text leaf `currLeaf`, and dense positive-NF list
  `active`.
* `nodeStr`, `decodeSpan`: substring decoders from `(revText, suffixLen, depth)` (invariant under
  prepending characters to `S`).
* `stateSpace`: total stored words (`revText`, `nodes`, all B-tree child/Weiner-link entries, and
  `active`).
* `ValidState`, `ActiveInv`: representation invariant coupling `WeinerNFState` to `STree(S)`,
  `weinerLink S`, `netFreq S`, and `posNetFreq S`.
* `initState`, `setNodeNF`: initialization for `[sentinel]` and `O(1)` swap-with-last update of a
  node's net frequency and `active` membership.

## Main results

* `btree_isWF_leaf`, `btreeOpBound_le_log`, `btree_lookupQ_cost_le`, `btree_insertQ_cost_le`:
  order-2 B-tree well-formedness and `O(log σ)` comparison cost bounds.
* `validState_init`: `initState sentinel` validly represents `[sentinel]`.
* `ValidState.stateSpace_le`: `stateSpace st ≤ 9 * S.length` (`O(n)` total space).
* `setNodeNF_spec`: exact preservation of active-list invariants and non-`nf` fields in `O(1)`.
-/

public section

namespace Papers.arxiv_2410_06837

open Cslib.DataStructure

/-! ### B-tree helper lemmas for `t = 2` (2-3-4 trees) -/

/-- Upper bound `B(σ) = 4 * (log₂((σ + 1) / 2) + 1) + 1` on the comparison cost of a single
order-2 B-tree lookup or insertion on a tree with at most `σ` keys. -/
@[expose] def btreeOpBound (σ : ℕ) : ℕ :=
  4 * (Nat.log 2 ((σ + 1) / 2) + 1) + 1

/-- Explicit `O(log σ)` comparison bound for `btreeOpBound`: for `σ ≥ 1`,
`btreeOpBound σ ≤ 4 * Nat.log 2 σ + 5`. -/
theorem btreeOpBound_le_log {σ : ℕ} (hσ : 1 ≤ σ) :
    btreeOpBound σ ≤ 4 * Nat.log 2 σ + 5 := by
  unfold btreeOpBound
  have hlog : Nat.log 2 ((σ + 1) / 2) ≤ Nat.log 2 σ :=
    Nat.log_mono_right (by omega)
  omega

/-- The empty B-tree is well-formed for minimum degree `t = 2`. -/
theorem btree_isWF_leaf {α β : Type} [LinearOrder α] :
    BTree.IsWF 2 (.leaf : BTree α β) :=
  BTree.Occupied.isWF (by omega) .leaf .leaf List.isSortedAssoc_nil

private theorem list_lookup_map_snd {α β γ : Type} [BEq α] (f : β → γ) (k : α)
    (l : List (α × β)) :
    List.lookup k (l.map fun p => (p.1, f p.2)) = (List.lookup k l).map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.map_cons, List.lookup_cons]
    cases (k == k') <;> simp [ih]

/-- `BTree.lookup` commutes with `BTree.map` on well-formed B-trees. -/
theorem btree_lookup_map {α β γ : Type} [LinearOrder α] {tr : BTree α β}
    (h : BTree.IsWF 2 tr) (f : β → γ) (k : α) :
    BTree.lookup k (tr.map f) = (BTree.lookup k tr).map f := by
  rw [BTree.lookup_eq ((BTree.isWF_map f).mpr h), BTree.lookup_eq h, BTree.toList_map]
  exact list_lookup_map_snd f k tr.toList

/-- The number of entries in a well-formed B-tree equals the cardinality of the Finset of keys
in any superset `U` for which `lookup` succeeds. -/
theorem btree_size_eq_card_filter {α β : Type} [LinearOrder α] {tr : BTree α β}
    (h : BTree.IsWF 2 tr) {U : Finset α}
    (hsub : ∀ k, (BTree.lookup k tr).isSome → k ∈ U) :
    tr.size = (U.filter fun k => (BTree.lookup k tr).isSome).card := by
  have hnodup : tr.keys.Nodup := by
    have hpw : tr.keys.Pairwise (· < ·) := by
      rw [BTree.keys_def]
      exact List.isSortedAssoc_iff_pairwise.mp h.sorted
    exact hpw.imp ne_of_lt
  have hlen : tr.size = tr.keys.length := by
    rw [← BTree.length_toList, BTree.keys_def, List.length_map]
  have hfin : tr.keys.toFinset = U.filter fun k => (BTree.lookup k tr).isSome := by
    ext k
    rw [List.mem_toFinset, Finset.mem_filter, ← BTree.contains_iff_mem_keys h,
      BTree.contains_eq_isSome_lookup]
    exact ⟨fun hk => ⟨hsub k hk, hk⟩, fun hk => hk.2⟩
  rw [hlen, ← List.toFinset_card_of_nodup hnodup, hfin]

/-- If every key present in a well-formed B-tree lies in `U`, then `tr.size ≤ U.card`. -/
theorem btree_size_le_card {α β : Type} [LinearOrder α] {tr : BTree α β}
    (h : BTree.IsWF 2 tr) {U : Finset α}
    (hsub : ∀ k, (BTree.lookup k tr).isSome → k ∈ U) :
    tr.size ≤ U.card := by
  rw [btree_size_eq_card_filter h hsub]
  exact Finset.card_filter_le U _

/-- A counted `BTree.lookupQ` on a well-formed tree with `size ≤ σ` costs at most
`btreeOpBound σ` (including 1 unit of overhead). -/
theorem btree_lookupQ_cost_le {α β : Type} [LinearOrder α] {tr : BTree α β} {σ : ℕ}
    (h : BTree.IsWF 2 tr) (hsz : tr.size ≤ σ) (k : α) :
    (BTree.lookupQ k tr).countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ := by
  have h1 := BTree.countQueries_lookupQ_le_log BTree.orderOracle h k
  have hlog : Nat.log 2 ((tr.size + 1) / 2) ≤ Nat.log 2 ((σ + 1) / 2) :=
    Nat.log_mono_right (Nat.div_le_div_right (by omega))
  unfold btreeOpBound
  omega

/-- A counted `BTree.insertQ` on a well-formed tree with `size ≤ σ` costs at most
`btreeOpBound σ` (including 1 unit of overhead). -/
theorem btree_insertQ_cost_le {α β : Type} [LinearOrder α] {tr : BTree α β} {σ : ℕ}
    (h : BTree.IsWF 2 tr) (hsz : tr.size ≤ σ) (k : α) (v : β) :
    (BTree.insertQ 2 k v tr).countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ := by
  have h1 := BTree.countQueries_insertQ_le_log (k := k) (v := v) BTree.orderOracle h
  have hlog : Nat.log 2 ((tr.size + 1) / 2) ≤ Nat.log 2 ((σ + 1) / 2) :=
    Nat.log_mono_right (Nat.div_le_div_right (by omega))
  unfold btreeOpBound
  omega

/-! ### Concrete suffix-tree node and state definitions -/

/-- A node of the concrete online suffix tree augmented with Weiner links and net frequency. -/
structure STNode (α : Type) where
  /-- Parent node ID (`none` for root `0`). -/
  parent : Option ℕ
  /-- String depth `|w|` of the node string `w`. -/
  depth : ℕ
  /-- Length `k` of a witness suffix of `S` whose prefix of length `depth` equals `w`.
      For a leaf, `suffixLen = depth`; invariant under prepending characters to `S`. -/
  suffixLen : ℕ
  /-- Whether this node is a leaf of `STree(S)`. -/
  isLeaf : Bool
  /-- Outgoing suffix-tree edges indexed by their first character (2-3-4 B-tree). -/
  children : BTree α ℕ
  /-- Outgoing Weiner links indexed by prepended character, storing `(targetId, isHard)`. -/
  wlinks : BTree α (ℕ × Bool)
  /-- Suffix link `slink(a :: x) = x` (maintained on leaves for Type (iii)-1 in `O(1)`). -/
  slink : Option ℕ
  /-- Maintained net frequency `φ_S(w)`. -/
  nf : ℕ
  /-- Position of this node ID in `active` (`none` iff `nf = 0`). -/
  activeSlot : Option ℕ

/-- Concrete online Weiner suffix-tree + net-frequency state. -/
structure WeinerNFState (α : Type) where
  /-- Reversed text `S.reverse` (prepending `a` is `revText.push a` in `O(1)`). -/
  revText : Array α
  /-- Arena of explicit nodes of `STree(S)` (`0` is always the root `[]`). -/
  nodes : Array (STNode α)
  /-- Node ID of the leaf representing the entire text `S`. -/
  currLeaf : ℕ
  /-- Dense array of node IDs with positive net frequency (`\mathcal{L}` in `main.tex`). -/
  active : Array ℕ

/-- Decodes the string represented by a concrete node from the reversed text `revText`. -/
@[expose] def nodeStr {α : Type} (revText : Array α) (nd : STNode α) : List α :=
  ((revText.toList.take nd.suffixLen).reverse).take nd.depth

/-- Decodes a `(startPos, len)` span into the corresponding substring of `S`. -/
@[expose] def decodeSpan {α : Type} (S : List α) (startPos len : ℕ) : List α :=
  (S.drop startPos).take len

/-- Total stored words of `WeinerNFState`: reversed text, node arena, all child B-tree entries,
all Weiner-link B-tree entries, and the dense active list. -/
@[expose] def stateSpace {α : Type} (st : WeinerNFState α) : ℕ :=
  st.revText.size +
  st.nodes.size +
  (st.nodes.toList.map fun nd => nd.children.size).sum +
  (st.nodes.toList.map fun nd => nd.wlinks.size).sum +
  st.active.size

/-! ### `revText` and `nodeStr` indexing lemmas -/

/-- Reversing the first `k` elements of `revText` gives the suffix of length `k` of `S`. -/
theorem revText_take_reverse {α : Type} {revText : Array α} {S : List α} {k : ℕ}
    (hrev : revText.toList.reverse = S) (hk : k ≤ S.length) :
    (revText.toList.take k).reverse = S.drop (S.length - k) := by
  rw [← hrev, List.length_reverse, List.drop_reverse]
  have hlen : revText.toList.length - (revText.toList.length - k) = k := by
    have : k ≤ revText.toList.length := by rwa [← List.length_reverse, hrev]
    omega
  rw [hlen]

/-- `nodeStr` agrees with `decodeSpan S (S.length - nd.suffixLen) nd.depth`. -/
theorem nodeStr_eq_decodeSpan {α : Type} {revText : Array α} {S : List α} {nd : STNode α}
    (hrev : revText.toList.reverse = S) (hk : nd.suffixLen ≤ S.length) :
    nodeStr revText nd = decodeSpan S (S.length - nd.suffixLen) nd.depth := by
  unfold nodeStr decodeSpan
  rw [revText_take_reverse hrev hk]

/-- Indexing into `decodeSpan S startPos len` equals indexing into `S.drop startPos`. -/
theorem getElem_decodeSpan {α : Type} {S : List α} {startPos len k : ℕ}
    (hk : k < (decodeSpan S startPos len).length) :
    (decodeSpan S startPos len)[k]'hk =
      (S.drop startPos)[k]'(by
        unfold decodeSpan at hk; rw [List.length_take] at hk; omega) := by
  unfold decodeSpan
  exact List.getElem_take

/-- `nodeStr` depends only on a node's `depth` and `suffixLen`. -/
theorem nodeStr_congr {α : Type} {revText : Array α} {nd₁ nd₂ : STNode α}
    (hd : nd₁.depth = nd₂.depth) (hs : nd₁.suffixLen = nd₂.suffixLen) :
    nodeStr revText nd₁ = nodeStr revText nd₂ := by
  unfold nodeStr
  rw [hd, hs]

/-- Taking a prefix of length `k ≤ nd.depth` of `nodeStr revText nd` equals `nodeStr` at
depth `k`. -/
theorem nodeStr_take_eq {α : Type} {revText : Array α} {nd : STNode α} {k : ℕ}
    (hk : k ≤ nd.depth) :
    (nodeStr revText nd).take k = nodeStr revText { nd with depth := k } := by
  unfold nodeStr
  rw [List.take_take, Nat.min_eq_left hk]

/-- When `nd.suffixLen = nd.depth`, `nodeStr revText nd` is the full reversed prefix
`(revText.toList.take nd.suffixLen).reverse`. -/
theorem nodeStr_of_suffixLen_eq_depth {α : Type} {revText : Array α} {nd : STNode α}
    (h : nd.suffixLen = nd.depth) :
    nodeStr revText nd = (revText.toList.take nd.suffixLen).reverse := by
  unfold nodeStr
  rw [h, List.take_of_length_le
    (by rw [List.length_reverse, List.length_take]; exact Nat.min_le_left _ _)]

/-- When `nd.depth = revText.size`, `nd.suffixLen = revText.size`, and `revText.toList.reverse = S`,
`nodeStr revText nd = S`. -/
theorem nodeStr_of_full_text {α : Type} {revText : Array α} {S : List α} {nd : STNode α}
    (hrev : revText.toList.reverse = S) (hd : nd.depth = revText.size)
    (hs : nd.suffixLen = revText.size) :
    nodeStr revText nd = S := by
  unfold nodeStr
  have hlen : revText.toList.length = revText.size := Array.length_toList
  rw [hs, hd, ← hlen, List.take_length, hrev,
    List.take_of_length_le (by rw [← hrev, List.length_reverse])]

/-- Length of `nodeStr` equals `nd.depth` whenever `nd.depth ≤ nd.suffixLen ≤ revText.size`. -/
theorem length_nodeStr {α : Type} {revText : Array α} {nd : STNode α}
    (hd : nd.depth ≤ nd.suffixLen) (hk : nd.suffixLen ≤ revText.size) :
    (nodeStr revText nd).length = nd.depth := by
  unfold nodeStr
  rw [List.length_take, List.length_reverse, List.length_take]
  simp only [Array.length_toList]
  omega

/-- Appending a new character to `revText` (prepending to `S`) leaves `nodeStr` unchanged on
every existing node. -/
theorem nodeStr_push {α : Type} {revText : Array α} {nd : STNode α} (a : α)
    (hk : nd.suffixLen ≤ revText.size) :
    nodeStr (revText.push a) nd = nodeStr revText nd := by
  unfold nodeStr
  rw [Array.toList_push, List.take_append_of_le_length (by simpa using hk)]

/-- Character at offset `pos < k` of the suffix of length `k` is `revText[k - 1 - pos]`. -/
theorem revText_getElem_eq_suffix_getElem {α : Type} {revText : Array α} {S : List α}
    {k pos : ℕ} (hrev : revText.toList.reverse = S)
    (hk : k ≤ revText.size) (hpos : pos < k) :
    revText[k - 1 - pos]'(by omega) =
      (S.drop (S.length - k))[pos]'(by
        have hSlen : S.length = revText.size := by rw [← hrev, List.length_reverse]; simp
        rw [List.length_drop]; omega) := by
  have hSlen : S.length = revText.size := by rw [← hrev, List.length_reverse]; simp
  have htake : (revText.toList.take k).reverse = S.drop (S.length - k) :=
    revText_take_reverse hrev (by omega)
  have hlen_take : (revText.toList.take k).length = k := by
    rw [List.length_take, Nat.min_eq_left (by simpa using hk)]
  have hidx : (S.drop (S.length - k))[pos]'(by rw [List.length_drop]; omega) =
      ((revText.toList.take k).reverse)[pos]'(by
        rw [List.length_reverse, hlen_take]; exact hpos) := by
    congr 1; exact htake.symm
  rw [hidx, List.getElem_reverse]
  simp only [hlen_take, List.getElem_take]
  rfl

/-- Prefix extension along a witness suffix: if `pos < nd.depth ≤ nd.suffixLen ≤ revText.size`,
then `(nodeStr revText nd).take pos ++ [revText[nd.suffixLen - 1 - pos]] <+: nodeStr revText nd`. -/
theorem prefix_append_revText_getElem {α : Type} {revText : Array α} {S : List α}
    {nd : STNode α} {pos : ℕ} (hrev : revText.toList.reverse = S)
    (hd : nd.depth ≤ nd.suffixLen) (hk : nd.suffixLen ≤ revText.size) (hpos : pos < nd.depth) :
    (nodeStr revText nd).take pos ++ [revText[nd.suffixLen - 1 - pos]'(by omega)] <+:
      nodeStr revText nd := by
  have hSlen : S.length = revText.size := by rw [← hrev, List.length_reverse]; simp
  have hch := revText_getElem_eq_suffix_getElem hrev hk (by omega : pos < nd.suffixLen)
  have hstr : nodeStr revText nd = (S.drop (S.length - nd.suffixLen)).take nd.depth :=
    nodeStr_eq_decodeSpan hrev (by omega)
  have htake_pos : (nodeStr revText nd).take (pos + 1) =
      (nodeStr revText nd).take pos ++
        [(nodeStr revText nd)[pos]'(by rw [length_nodeStr hd hk]; exact hpos)] :=
    List.take_succ_eq_append_getElem (by rw [length_nodeStr hd hk]; exact hpos)
  have hget : (nodeStr revText nd)[pos]'(by rw [length_nodeStr hd hk]; exact hpos) =
      revText[nd.suffixLen - 1 - pos]'(by omega) := by
    rw [hch]
    simp only [hstr, List.getElem_take]
  rw [← hget, ← htake_pos]
  exact List.take_prefix (pos + 1) (nodeStr revText nd)

/-- For `k < revText.size`, `revText[k]` is the unique character immediately preceding the suffix
of length `k` in `S`. -/
theorem revText_getElem_cons_suffix {α : Type} {revText : Array α} {S : List α} {k : ℕ}
    (hrev : revText.toList.reverse = S) (hk : k < revText.size) :
    revText[k] :: (revText.toList.take k).reverse = (revText.toList.take (k + 1)).reverse ∧
      revText[k] :: (revText.toList.take k).reverse <:+ S := by
  have hSlen : S.length = revText.size := by rw [← hrev, List.length_reverse]; simp
  have h1 : revText.toList.take (k + 1) = revText.toList.take k ++ [revText[k]] := by
    have h := List.take_succ_eq_append_getElem (l := revText.toList) (i := k) (by simpa using hk)
    simpa only [Array.getElem_toList] using h
  have h2 : (revText.toList.take (k + 1)).reverse =
      revText[k] :: (revText.toList.take k).reverse := by
    rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append]
  refine ⟨h2.symm, ?_⟩
  rw [h2.symm, revText_take_reverse hrev (by omega)]
  exact List.drop_suffix _ S

/-! ### Full representation invariant `ValidState` -/

/-- Full representation invariant coupling a concrete `WeinerNFState α` to a sentinel-terminated
string `S` (`EndsWithUniqueSentinel sentinel S`), its suffix tree `STree(S)`, its Weiner links,
its net frequencies `φ_S`, and its positive net-frequency set `NF^+(S)`. -/
structure ValidState {α : Type} [LinearOrder α] (sentinel : α)
    (st : WeinerNFState α) (S : List α) : Prop where
  /-- `S` terminates with the unique sentinel. -/
  sentinel_ok : EndsWithUniqueSentinel sentinel S
  /-- `revText` is the exact reverse of `S`. -/
  revText_eq : st.revText.toList.reverse = S
  /-- The node arena is nonempty (index `0` is the root `[]`). -/
  nodes_pos : 0 < st.nodes.size
  /-- Root `0` metadata. -/
  root_parent : (st.nodes[0]'nodes_pos).parent = none
  root_depth : (st.nodes[0]'nodes_pos).depth = 0
  root_suffixLen : (st.nodes[0]'nodes_pos).suffixLen = 0
  root_isLeaf : (st.nodes[0]'nodes_pos).isLeaf = false
  root_slink : (st.nodes[0]'nodes_pos).slink = none
  /-- `currLeaf` points to the leaf representing `S`. -/
  currLeaf_lt : st.currLeaf < st.nodes.size
  currLeaf_str : nodeStr st.revText (st.nodes[st.currLeaf]'currLeaf_lt) = S
  /-- Per-node bounds, string validity, and leaf/suffix-link metadata. -/
  depth_le_suffixLen : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).depth ≤ (st.nodes[i]'hi).suffixLen
  suffixLen_le : ∀ i (hi : i < st.nodes.size), (st.nodes[i]'hi).suffixLen ≤ st.revText.size
  isNode : ∀ i (hi : i < st.nodes.size), IsSuffixTreeNode S (nodeStr st.revText (st.nodes[i]'hi))
  isLeaf_iff : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).isLeaf = true ↔ IsLeafNode S (nodeStr st.revText (st.nodes[i]'hi))
  leaf_suffixLen : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).isLeaf = true → (st.nodes[i]'hi).suffixLen = (st.nodes[i]'hi).depth
  /-- Bijection between `Fin st.nodes.size` and `suffixTreeNodes S`. -/
  node_inj : ∀ i (hi : i < st.nodes.size) j (hj : j < st.nodes.size),
    nodeStr st.revText (st.nodes[i]'hi) = nodeStr st.revText (st.nodes[j]'hj) → i = j
  node_surj : ∀ w, IsSuffixTreeNode S w →
    ∃ i, ∃ hi : i < st.nodes.size, nodeStr st.revText (st.nodes[i]'hi) = w
  /-- Parent pointers match `parentNode S`. -/
  parent_spec : ∀ i (hi : i < st.nodes.size), 0 < i →
    ∃ p, ∃ hp : p < st.nodes.size, (st.nodes[i]'hi).parent = some p ∧
      parentNode S (nodeStr st.revText (st.nodes[i]'hi)) =
        some (nodeStr st.revText (st.nodes[p]'hp))
  /-- Child 2-3-4 B-trees are well-formed and match `outEdgeChar S`. -/
  children_wf : ∀ i (hi : i < st.nodes.size), BTree.IsWF 2 (st.nodes[i]'hi).children
  children_spec : ∀ i (hi : i < st.nodes.size) (c : α) (j : ℕ),
    BTree.lookup c (st.nodes[i]'hi).children = some j ↔
      ∃ hj : j < st.nodes.size,
        outEdgeChar S (nodeStr st.revText (st.nodes[i]'hi))
          (nodeStr st.revText (st.nodes[j]'hj)) c
  /-- Weiner-link 2-3-4 B-trees are well-formed and match `weinerLink S` and `IsHardWeinerLink`. -/
  wlinks_wf : ∀ i (hi : i < st.nodes.size), BTree.IsWF 2 (st.nodes[i]'hi).wlinks
  wlinks_spec : ∀ i (hi : i < st.nodes.size) (c : α) (j : ℕ) (isHard : Bool),
    BTree.lookup c (st.nodes[i]'hi).wlinks = some (j, isHard) ↔
      ∃ hj : j < st.nodes.size,
        weinerLink S c (nodeStr st.revText (st.nodes[i]'hi)) =
          some (nodeStr st.revText (st.nodes[j]'hj)) ∧
        (isHard = true ↔
          IsHardWeinerLink S c (nodeStr st.revText (st.nodes[i]'hi))
            (nodeStr st.revText (st.nodes[j]'hj)))
  /-- Suffix links on leaves point to `w.tail`. -/
  leaf_slink_spec : ∀ i (hi : i < st.nodes.size), (st.nodes[i]'hi).isLeaf = true →
    ∃ j, ∃ hj : j < st.nodes.size, (st.nodes[i]'hi).slink = some j ∧
      nodeStr st.revText (st.nodes[j]'hj) = (nodeStr st.revText (st.nodes[i]'hi)).tail
  /-- Maintained net frequency equals `netFreq S`. -/
  nf_eq : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).nf = netFreq S (nodeStr st.revText (st.nodes[i]'hi))
  /-- Dense active-list invariants for `active` (`\mathcal{L}`). -/
  active_lt : ∀ slot (hs : slot < st.active.size), st.active[slot]'hs < st.nodes.size
  activeSlot_none : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).nf = 0 → (st.nodes[i]'hi).activeSlot = none
  activeSlot_some : ∀ i (hi : i < st.nodes.size), 0 < (st.nodes[i]'hi).nf →
    ∃ slot, ∃ hs : slot < st.active.size,
      (st.nodes[i]'hi).activeSlot = some slot ∧ st.active[slot]'hs = i
  active_inv : ∀ slot (hs : slot < st.active.size),
    let id := st.active[slot]'hs
    let hid := active_lt slot hs
    (st.nodes[id]'hid).activeSlot = some slot ∧ 0 < (st.nodes[id]'hid).nf

namespace ValidState

variable {α : Type} [LinearOrder α] {sentinel : α} {st : WeinerNFState α} {S : List α}

/-- `revText.size = S.length`. -/
theorem revText_size_eq (hv : ValidState sentinel st S) : st.revText.size = S.length := by
  rw [← hv.revText_eq, List.length_reverse]; simp

/-- Root `0` decodes to `[]`. -/
theorem root_str (hv : ValidState sentinel st S) :
    nodeStr st.revText (st.nodes[0]'hv.nodes_pos) = [] := by
  unfold nodeStr; rw [hv.root_depth]; rfl

/-- Non-root nodes decode to nonempty strings. -/
theorem str_ne_nil_of_pos (hv : ValidState sentinel st S) {i : ℕ} (hi : i < st.nodes.size)
    (hpos : 0 < i) : nodeStr st.revText (st.nodes[i]'hi) ≠ [] := by
  intro h0
  have heq : i = 0 := hv.node_inj i hi 0 hv.nodes_pos (h0.trans hv.root_str.symm)
  omega

/-- Every key in a node's `children` B-tree occurs in `S`. -/
theorem children_key_mem (hv : ValidState sentinel st S) {i : ℕ} (hi : i < st.nodes.size) {c : α}
    (hdef : (BTree.lookup c (st.nodes[i]'hi).children).isSome) : c ∈ S.toFinset := by
  obtain ⟨j, hjEq⟩ := Option.isSome_iff_exists.mp hdef
  obtain ⟨hj, hout⟩ := (hv.children_spec i hi c j).mp hjEq
  obtain ⟨_, hpre⟩ := outEdgeChar_iff.mp hout
  have hmem : c ∈ nodeStr st.revText (st.nodes[j]'hj) := by
    obtain ⟨t, ht⟩ := hpre
    rw [← ht]
    simp
  have hinf := isInfix_of_isSuffixTreeNode (hv.isNode j hj)
  exact List.mem_toFinset.mpr (hinf.subset hmem)

/-- Every key in a node's `wlinks` B-tree occurs in `S`. -/
theorem wlinks_key_mem (hv : ValidState sentinel st S) {i : ℕ} (hi : i < st.nodes.size) {c : α}
    (hdef : (BTree.lookup c (st.nodes[i]'hi).wlinks).isSome) : c ∈ S.toFinset := by
  obtain ⟨⟨j, isHard⟩, hjEq⟩ := Option.isSome_iff_exists.mp hdef
  obtain ⟨_, hwlink, _⟩ := (hv.wlinks_spec i hi c j isHard).mp hjEq
  have hocc : 0 < occ S (c :: nodeStr st.revText (st.nodes[i]'hi)) :=
    (weinerLink_isSome_iff.mp (by rw [hwlink]; rfl)).2
  have hinf := isInfix_of_occ_pos hocc
  exact List.mem_toFinset.mpr (hinf.subset List.mem_cons_self)

/-- Every `children` B-tree has size at most `S.toFinset.card`. -/
theorem children_size_le_alphabet (hv : ValidState sentinel st S) {i : ℕ} (hi : i < st.nodes.size) :
    (st.nodes[i]'hi).children.size ≤ S.toFinset.card :=
  btree_size_le_card (hv.children_wf i hi) (fun _ h => hv.children_key_mem hi h)

/-- Every `wlinks` B-tree has size at most `S.toFinset.card`. -/
theorem wlinks_size_le_alphabet (hv : ValidState sentinel st S) {i : ℕ} (hi : i < st.nodes.size) :
    (st.nodes[i]'hi).wlinks.size ≤ S.toFinset.card :=
  btree_size_le_card (hv.wlinks_wf i hi) (fun _ h => hv.wlinks_key_mem hi h)

/-- The number of nodes in the arena equals `(suffixTreeNodes S).card`. -/
theorem nodes_size_eq (hv : ValidState sentinel st S) :
    st.nodes.size = (suffixTreeNodes S).card := by
  symm
  rw [← Finset.card_range st.nodes.size]
  refine Finset.card_bij (fun w hw => (hv.node_surj w (mem_suffixTreeNodes_iff.mp hw)).choose)
    ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_range.mpr (hv.node_surj w (mem_suffixTreeNodes_iff.mp hw)).choose_spec.1
  · intro w₁ hw₁ w₂ hw₂ hEq
    have h1 := (hv.node_surj w₁ (mem_suffixTreeNodes_iff.mp hw₁)).choose_spec.2
    have h2 := (hv.node_surj w₂ (mem_suffixTreeNodes_iff.mp hw₂)).choose_spec.2
    rw [← h1, ← h2]
    congr 1
    simp only [hEq]
  · intro i hi
    have hilt : i < st.nodes.size := Finset.mem_range.mp hi
    refine ⟨nodeStr st.revText (st.nodes[i]'hilt),
      mem_suffixTreeNodes_iff.mpr (hv.isNode i hilt), ?_⟩
    have hspec := (hv.node_surj _ (hv.isNode i hilt)).choose_spec
    exact hv.node_inj _ hspec.1 i hilt hspec.2

private theorem sum_map_array_eq_fin {β : Type} (arr : Array β) (g : β → ℕ) :
    (arr.toList.map g).sum = ∑ i : Fin arr.size, g (arr[i.1]'i.2) := by
  have hlist : arr.toList = List.ofFn fun i : Fin arr.size => arr[i.1]'i.2 := by
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂; simp
  rw [hlist, List.map_ofFn, Fin.sum_univ_def, List.ofFn_eq_map]
  rfl

/-- Total child B-tree entries across all nodes is at most `(suffixTreeNodes S).card`. -/
theorem sum_children_size_le (hv : ValidState sentinel st S) :
    (st.nodes.toList.map fun nd => nd.children.size).sum ≤ (suffixTreeNodes S).card := by
  let f : Fin st.nodes.size → Finset (ℕ × α) := fun i =>
    (S.toFinset.filter fun c => (BTree.lookup c (st.nodes[i.1]'i.2).children).isSome).image
      fun c => (i.1, c)
  have hsum_eq : (st.nodes.toList.map fun nd => nd.children.size).sum =
      ∑ i : Fin st.nodes.size, (f i).card := by
    rw [sum_map_array_eq_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f]
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact btree_size_eq_card_filter (hv.children_wf i.1 i.2) (fun _ h => hv.children_key_mem i.2 h)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin st.nodes.size))) f := by
    intro i _ j _ hij
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro p hi hj
    simp only [f, Finset.mem_image] at hi hj
    obtain ⟨c₁, _, rfl⟩ := hi
    obtain ⟨c₂, _, hEq⟩ := hj
    exact hij (Fin.ext (Prod.mk.inj hEq).1.symm)
  have hbi : (Finset.univ.biUnion f).card ≤ st.nodes.size := by
    calc (Finset.univ.biUnion f).card
        ≤ (Finset.range st.nodes.size).card := by
          refine Finset.card_le_card_of_injOn
            (fun p => if hp : p.1 < st.nodes.size then
                (BTree.lookup p.2 (st.nodes[p.1]'hp).children).getD 0 else 0)
            ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, f,
              Finset.mem_image, Finset.mem_filter] at hp
            obtain ⟨i, c, ⟨_, hdef⟩, rfl⟩ := hp
            obtain ⟨j, hjEq⟩ := Option.isSome_iff_exists.mp hdef
            obtain ⟨hj, _⟩ := (hv.children_spec i.1 i.2 c j).mp hjEq
            simp only [i.2, ↓reduceDIte, hjEq, Option.getD_some, Finset.mem_coe, Finset.mem_range]
            exact hj
          · intro p₁ hp₁ p₂ hp₂ hEq
            simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, f,
              Finset.mem_image, Finset.mem_filter] at hp₁ hp₂
            obtain ⟨i₁, c₁, ⟨_, hdef₁⟩, rfl⟩ := hp₁
            obtain ⟨i₂, c₂, ⟨_, hdef₂⟩, rfl⟩ := hp₂
            obtain ⟨j₁, hj₁Eq⟩ := Option.isSome_iff_exists.mp hdef₁
            obtain ⟨j₂, hj₂Eq⟩ := Option.isSome_iff_exists.mp hdef₂
            simp only [i₁.2, i₂.2, ↓reduceDIte, hj₁Eq, hj₂Eq, Option.getD_some] at hEq
            subst hEq
            obtain ⟨_, hout₁⟩ := (hv.children_spec i₁.1 i₁.2 c₁ j₁).mp hj₁Eq
            obtain ⟨_, hout₂⟩ := (hv.children_spec i₂.1 i₂.2 c₂ j₁).mp hj₂Eq
            obtain ⟨hedge₁, hpre₁⟩ := outEdgeChar_iff.mp hout₁
            obtain ⟨hedge₂, hpre₂⟩ := outEdgeChar_iff.mp hout₂
            have hpar₁ := (isEdge_iff_parentNode.mp hedge₁).2
            have hpar₂ := (isEdge_iff_parentNode.mp hedge₂).2
            have hstrEq := Option.some.inj (hpar₁.symm.trans hpar₂)
            have hiEq : i₁.1 = i₂.1 := hv.node_inj i₁.1 i₁.2 i₂.1 i₂.2 hstrEq
            have hcEq : c₁ = c₂ := by
              rw [hstrEq] at hpre₁
              obtain ⟨t₁, ht₁⟩ := hpre₁
              obtain ⟨t₂, ht₂⟩ := hpre₂
              have h := ht₁.trans ht₂.symm
              simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
                List.cons.injEq] at h
              exact h.1
            exact Prod.ext hiEq hcEq
      _ = st.nodes.size := Finset.card_range _
  rw [hsum_eq, ← Finset.card_biUnion hdisj, ← hv.nodes_size_eq]
  exact hbi

/-- Total Weiner-link B-tree entries across all nodes equals `(weinerLinks S).card`. -/
theorem sum_wlinks_size_eq (hv : ValidState sentinel st S) :
    (st.nodes.toList.map fun nd => nd.wlinks.size).sum = (weinerLinks S).card := by
  let f : Fin st.nodes.size → Finset (List α × α) := fun i =>
    (S.toFinset.filter fun c => (BTree.lookup c (st.nodes[i.1]'i.2).wlinks).isSome).map
      ⟨fun c => (nodeStr st.revText (st.nodes[i.1]'i.2), c),
       fun _ _ h => (Prod.mk.inj h).2⟩
  have hsum_eq : (st.nodes.toList.map fun nd => nd.wlinks.size).sum =
      ∑ i : Fin st.nodes.size, (f i).card := by
    rw [sum_map_array_eq_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, Finset.card_map]
    exact btree_size_eq_card_filter (hv.wlinks_wf i.1 i.2) (fun _ h => hv.wlinks_key_mem i.2 h)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin st.nodes.size))) f := by
    intro i _ j _ hij
    change Disjoint (f i) (f j)
    rw [Finset.disjoint_left]
    intro p hi hj
    simp only [f, Finset.mem_map] at hi hj
    obtain ⟨c₁, _, rfl⟩ := hi
    obtain ⟨c₂, _, hEq⟩ := hj
    exact hij (Fin.ext (hv.node_inj j.1 j.2 i.1 i.2 (Prod.mk.inj hEq).1).symm)
  have hbi : Finset.univ.biUnion f = weinerLinks S := by
    ext ⟨w, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_map,
      Finset.mem_filter, mem_weinerLinks_iff]
    constructor
    · rintro ⟨i, c', ⟨_, hdef⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      obtain ⟨⟨j, isHard⟩, hjEq⟩ := Option.isSome_iff_exists.mp hdef
      obtain ⟨_, hwlink, _⟩ := (hv.wlinks_spec i.1 i.2 c' j isHard).mp hjEq
      exact ⟨hv.isNode i.1 i.2, (weinerLink_isSome_iff.mp (by rw [hwlink]; rfl)).2⟩
    · rintro ⟨hwNode, hocc⟩
      obtain ⟨y, hwlink⟩ := Option.isSome_iff_exists.mp
        (weinerLink_isSome_iff.mpr ⟨hwNode, hocc⟩)
      obtain ⟨i, hi, hiStr⟩ := hv.node_surj w hwNode
      have hyNode : IsSuffixTreeNode S y := (weinerLink_eq_some_iff.mp hwlink).2.1
      obtain ⟨j, hj, hjStr⟩ := hv.node_surj y hyNode
      have hlook : BTree.lookup c (st.nodes[i]'hi).wlinks =
          some (j, decide (y = c :: w)) :=
        (hv.wlinks_spec i hi c j _).mpr ⟨hj, by rw [hiStr, hjStr]; exact hwlink, by
          rw [hiStr, hjStr, isHardWeinerLink_eq_iff, hwlink]
          simp only [decide_eq_true_eq, true_and]⟩
      have hdef : (BTree.lookup c (st.nodes[i]'hi).wlinks).isSome := by rw [hlook]; rfl
      exact ⟨⟨i, hi⟩, c, ⟨hv.wlinks_key_mem hi hdef, hdef⟩, Prod.ext hiStr rfl⟩
  rw [hsum_eq, ← Finset.card_biUnion hdisj, hbi]

/-- `st.active.size` equals `(posNetFreq S).card`. -/
theorem active_size_eq (hv : ValidState sentinel st S) :
    st.active.size = (posNetFreq S).card := by
  symm
  rw [← Finset.card_range st.active.size]
  have hNodeOf : ∀ p : List α × ℕ, p ∈ posNetFreq S → IsSuffixTreeNode S p.1 := fun p hp => by
    obtain ⟨hmr, _, _⟩ := mem_posNetFreq_iff.mp hp
    exact isSuffixTreeNode_iff.mpr (Or.inr (Or.inl (isInternalBranchingNode_iff.mpr
      (hv.sentinel_ok.isRightMaximal_iff_two_le_card_rightExt.mp (isMaximalRepeat_iff.mp hmr).2))))
  have hNfPos : ∀ (p : List α × ℕ) (hp : p ∈ posNetFreq S),
      0 < (st.nodes[(hv.node_surj p.1 (hNodeOf p hp)).choose]'
        (hv.node_surj p.1 (hNodeOf p hp)).choose_spec.1).nf := fun p hp => by
    rw [hv.nf_eq, (hv.node_surj p.1 (hNodeOf p hp)).choose_spec.2]
    have := (mem_posNetFreq_iff.mp hp).2.1; omega
  refine Finset.card_bij
    (fun p hp =>
      let hi := hv.node_surj p.1 (hNodeOf p hp)
      (hv.activeSlot_some hi.choose hi.choose_spec.1 (hNfPos p hp)).choose)
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_range]
    exact (hv.activeSlot_some _ _ (hNfPos p hp)).choose_spec.1
  · intro p₁ hp₁ p₂ hp₂ hEq
    have h1 := (hv.activeSlot_some _ _ (hNfPos p₁ hp₁)).choose_spec
    have h2 := (hv.activeSlot_some _ _ (hNfPos p₂ hp₂)).choose_spec
    have hidEq : (hv.node_surj p₁.1 (hNodeOf p₁ hp₁)).choose =
        (hv.node_surj p₂.1 (hNodeOf p₂ hp₂)).choose := by
      rw [← h1.2.2, ← h2.2.2]; congr 1
    have hwEq : p₁.1 = p₂.1 := by
      rw [← (hv.node_surj p₁.1 (hNodeOf p₁ hp₁)).choose_spec.2,
        ← (hv.node_surj p₂.1 (hNodeOf p₂ hp₂)).choose_spec.2]
      congr 1; simp only [hidEq]
    have hnfEq : p₁.2 = p₂.2 := by
      rw [(mem_posNetFreq_iff.mp hp₁).2.2, (mem_posNetFreq_iff.mp hp₂).2.2, hwEq]
    exact Prod.ext hwEq hnfEq
  · intro slot hslot
    have hs : slot < st.active.size := Finset.mem_range.mp hslot
    let id := st.active[slot]'hs
    have hid : id < st.nodes.size := hv.active_lt slot hs
    have hinv := hv.active_inv slot hs
    have hpos : 0 < netFreq S (nodeStr st.revText (st.nodes[id]'hid)) := by
      rw [← hv.nf_eq id hid]; exact hinv.2
    have hmem : (nodeStr st.revText (st.nodes[id]'hid),
        netFreq S (nodeStr st.revText (st.nodes[id]'hid))) ∈ posNetFreq S :=
      mem_posNetFreq_iff.mpr ⟨isMaximalRepeat_of_netFreq_pos hpos, by omega, rfl⟩
    refine ⟨_, hmem, ?_⟩
    have hi_spec := (hv.node_surj _ (hNodeOf _ hmem)).choose_spec
    have hidEq : (hv.node_surj _ (hNodeOf _ hmem)).choose = id :=
      hv.node_inj _ hi_spec.1 id hid hi_spec.2
    have hslot_spec := (hv.activeSlot_some _ _ (hNfPos _ hmem)).choose_spec
    have hopt : some (hv.activeSlot_some _ _ (hNfPos _ hmem)).choose = some slot := by
      rw [← hslot_spec.2.1]; simp only [hidEq]; exact hinv.1
    exact Option.some.inj hopt

/-- **`O(n)` Total Space Bound (`main.tex:639, 1104, 1118-1120`)**:
every valid state representing a sentinel-terminated string `S` uses at most `9 * S.length`
words of space across text, nodes, child B-trees, Weiner-link B-trees, and the active list. -/
theorem stateSpace_le (hv : ValidState sentinel st S) :
    stateSpace st ≤ 9 * S.length := by
  unfold stateSpace
  have h1 : st.revText.size = S.length := hv.revText_size_eq
  have h2 : st.nodes.size ≤ 2 * S.length := by
    rw [hv.nodes_size_eq]; exact card_suffixTreeNodes_le_two_mul hv.sentinel_ok
  have h3 : (st.nodes.toList.map fun nd => nd.children.size).sum ≤ 2 * S.length :=
    hv.sum_children_size_le.trans (card_suffixTreeNodes_le_two_mul hv.sentinel_ok)
  have h4 : (st.nodes.toList.map fun nd => nd.wlinks.size).sum ≤ 3 * S.length := by
    rw [hv.sum_wlinks_size_eq]; exact card_weinerLinks_le_three_mul hv.sentinel_ok
  have h5 : st.active.size ≤ S.length := by
    rw [hv.active_size_eq]
    exact (card_posNetFreq_le hv.sentinel_ok).trans (Nat.sub_le _ _)
  omega

end ValidState

/-! ### Initialization for `[sentinel]` -/

/-- Initializes the concrete online data structure on the 1-character sentinel string `[sentinel]`.
Node `0` is root `[]` with child `(sentinel, 1)` and hard Weiner link `(sentinel, (1, true))`;
node `1` is leaf `[sentinel]`. -/
def initState {α : Type} [LinearOrder α] (sentinel : α) : WeinerNFState α :=
  let root : STNode α :=
    { parent := none, depth := 0, suffixLen := 0, isLeaf := false,
      children := BTree.insert 2 sentinel 1 .leaf,
      wlinks := BTree.insert 2 sentinel (1, true) .leaf,
      slink := none, nf := 0, activeSlot := none }
  let leaf : STNode α :=
    { parent := some 0, depth := 1, suffixLen := 1, isLeaf := true,
      children := .leaf, wlinks := .leaf, slink := some 0, nf := 0, activeSlot := none }
  { revText := #[sentinel], nodes := #[root, leaf], currLeaf := 1, active := #[] }

/-- `initState sentinel` validly represents `[sentinel]`. -/
theorem validState_init {α : Type} [LinearOrder α] (sentinel : α) :
    ValidState sentinel (initState sentinel) [sentinel] := by
  have hS : EndsWithUniqueSentinel sentinel [sentinel] :=
    endsWithUniqueSentinel_iff.mpr ⟨[], rfl, by simp⟩
  have hsz : (initState sentinel).nodes.size = 2 := rfl
  have h0lt : 0 < (initState sentinel).nodes.size := by omega
  have h1lt : 1 < (initState sentinel).nodes.size := by omega
  have hwf0 : BTree.IsWF 2 (BTree.insert 2 sentinel (1 : ℕ) .leaf) :=
    btree_isWF_leaf.insert sentinel 1
  have hwf0w : BTree.IsWF 2 (BTree.insert 2 sentinel ((1 : ℕ), true) .leaf) :=
    btree_isWF_leaf.insert sentinel (1, true)
  have hroot_str : nodeStr #[sentinel] ((initState sentinel).nodes[0]'h0lt) = [] := rfl
  have hleaf_str : nodeStr #[sentinel] ((initState sentinel).nodes[1]'h1lt) = [sentinel] := rfl
  have hleaf_node : IsLeafNode [sentinel] [sentinel] :=
    isLeafNode_iff.mpr ⟨List.suffix_rfl, by simp⟩
  have hnot_branch : ∀ w, ¬ IsInternalBranchingNode [sentinel] w := by
    intro w hint
    have h2 : 2 ≤ occ [sentinel] w :=
      (isInternalBranchingNode_iff.mp hint).trans (card_rightExt_le_occ [sentinel] w)
    have hle : occ [sentinel] w ≤ 1 := by
      rw [occ_eq_card]
      have hsub : occPositions [sentinel] w ⊆ Finset.range 1 := fun i hi =>
        Finset.mem_range.mpr (mem_occPositions_iff.mp hi).1
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    omega
  have hnodes_iff : ∀ w, IsSuffixTreeNode [sentinel] w ↔ w = [] ∨ w = [sentinel] := by
    intro w
    rw [isSuffixTreeNode_iff]
    constructor
    · rintro (rfl | hint | hleaf)
      · exact Or.inl rfl
      · exact absurd hint (hnot_branch w)
      · obtain ⟨hsuf, hne⟩ := isLeafNode_iff.mp hleaf
        rw [List.suffix_cons_iff] at hsuf
        rcases hsuf with rfl | hnil
        · exact Or.inr rfl
        · exact absurd (List.suffix_nil.mp hnil) hne
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hleaf_node)
  have hnf0 : ∀ w, netFreq [sentinel] w = 0 := by
    intro w
    by_contra hne
    have hmr := isMaximalRepeat_of_netFreq_pos (by omega : 0 < netFreq [sentinel] w)
    exact hnot_branch w (isInternalBranchingNode_iff.mpr
      (hS.isRightMaximal_iff_two_le_card_rightExt.mp (isMaximalRepeat_iff.mp hmr).2))
  refine
    { sentinel_ok := hS
      revText_eq := rfl
      nodes_pos := h0lt
      root_parent := rfl
      root_depth := rfl
      root_suffixLen := rfl
      root_isLeaf := rfl
      root_slink := rfl
      currLeaf_lt := h1lt
      currLeaf_str := hleaf_str
      depth_le_suffixLen := fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> exact le_rfl
      suffixLen_le := fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact Nat.zero_le _
        · exact le_rfl
      isNode := fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact isSuffixTreeNode_nil _
        · exact isSuffixTreeNode_iff.mpr (Or.inr (Or.inr hleaf_node))
      isLeaf_iff := fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · change false = true ↔ IsLeafNode [sentinel] []
          simp [isLeafNode_iff]
        · change true = true ↔ IsLeafNode [sentinel] [sentinel]
          simp [hleaf_node]
      leaf_suffixLen := fun i hi hl => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · cases hl
        · rfl
      node_inj := fun i hi j hj hEq => by
        have hi' : i = 0 ∨ i = 1 := by omega
        have hj' : j = 0 ∨ j = 1 := by omega
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · rfl
        · exfalso; change [] = [sentinel] at hEq; simp at hEq
        · exfalso; change [sentinel] = [] at hEq; simp at hEq
        · rfl
      node_surj := fun w hw => by
        rcases (hnodes_iff w).mp hw with rfl | rfl
        · exact ⟨0, h0lt, hroot_str⟩
        · exact ⟨1, h1lt, hleaf_str⟩
      parent_spec := fun i hi hpos => by
        have : i = 1 := by omega
        subst this
        refine ⟨0, h0lt, rfl, ?_⟩
        change parentNode [sentinel] [sentinel] = some []
        rw [parentNode_eq_some_iff]
        refine ⟨isSuffixTreeNode_nil _, List.nil_prefix, by simp, fun x hx _ _ => ?_⟩
        exact (hnodes_iff x).mp hx
      children_wf := fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact hwf0
        · exact btree_isWF_leaf
      children_spec := fun i hi c j => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · change BTree.lookup c (BTree.insert 2 sentinel 1 .leaf) = some j ↔ _
          rw [BTree.lookup_insert btree_isWF_leaf, BTree.lookup_leaf]
          constructor
          · intro h
            split_ifs at h with hc
            · subst c; cases h
              refine ⟨h1lt, ?_⟩
              change outEdgeChar [sentinel] [] [sentinel] sentinel
              exact outEdgeChar_iff.mpr ⟨isEdge_iff.mpr
                ⟨isSuffixTreeNode_nil _, isSuffixTreeNode_iff.mpr (Or.inr (Or.inr hleaf_node)),
                 List.nil_prefix, by simp, fun x hx _ _ => (hnodes_iff x).mp hx⟩, by simp⟩
          · rintro ⟨hj, hout⟩
            have hj' : j = 0 ∨ j = 1 := by omega
            rcases hj' with rfl | rfl
            · change outEdgeChar [sentinel] [] [] c at hout
              exact absurd rfl (isEdge_iff.mp (outEdgeChar_iff.mp hout).1).2.2.2.1
            · change outEdgeChar [sentinel] [] [sentinel] c at hout
              have hpre := (outEdgeChar_iff.mp hout).2
              rw [List.nil_append] at hpre
              have hc : c = sentinel := (List.cons_prefix_cons.mp hpre).1
              simp [hc]
        · change BTree.lookup c (.leaf : BTree α ℕ) = some j ↔ _
          rw [BTree.lookup_leaf]
          simp only [reduceCtorEq, false_iff, not_exists]
          intro hj hout
          have hj' : j = 0 ∨ j = 1 := by omega
          rcases hj' with rfl | rfl
          · change outEdgeChar [sentinel] [sentinel] [] c at hout
            have hlen := (outEdgeChar_iff.mp hout).2.length_le; simp at hlen
          · change outEdgeChar [sentinel] [sentinel] [sentinel] c at hout
            exact (isEdge_iff.mp (outEdgeChar_iff.mp hout).1).2.2.2.1 rfl
      wlinks_wf := fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact hwf0w
        · exact btree_isWF_leaf
      wlinks_spec := fun i hi c j isHard => by
        have hi' : i = 0 ∨ i = 1 := by omega
        rcases hi' with rfl | rfl
        · change BTree.lookup c (BTree.insert 2 sentinel (1, true) .leaf) = some (j, isHard) ↔ _
          rw [BTree.lookup_insert btree_isWF_leaf, BTree.lookup_leaf]
          constructor
          · intro h
            split_ifs at h with hc
            · subst c; cases h
              refine ⟨h1lt, ?_, ?_⟩
              · change weinerLink [sentinel] sentinel [] = some [sentinel]
                rw [weinerLink_eq_some_iff]
                refine ⟨isSuffixTreeNode_nil _,
                  isSuffixTreeNode_iff.mpr (Or.inr (Or.inr hleaf_node)), List.prefix_rfl,
                  fun x hx hpre => ?_⟩
                rcases (hnodes_iff x).mp hx with rfl | rfl
                · simp at hpre
                · exact List.prefix_rfl
              · change true = true ↔ IsHardWeinerLink [sentinel] sentinel [] [sentinel]
                rw [isHardWeinerLink_iff]
                simp [isSuffixTreeNode_iff, hleaf_node]
          · rintro ⟨hj, hwlink, hHard⟩
            have hj' : j = 0 ∨ j = 1 := by omega
            rcases hj' with rfl | rfl
            · change weinerLink [sentinel] c [] = some [] at hwlink
              have hpre := (weinerLink_eq_some_iff.mp hwlink).2.2.1; simp at hpre
            · change weinerLink [sentinel] c [] = some [sentinel] at hwlink
              change isHard = true ↔ IsHardWeinerLink [sentinel] c [] [sentinel] at hHard
              have hpre := (weinerLink_eq_some_iff.mp hwlink).2.2.1
              have hc : c = sentinel := (List.cons_prefix_cons.mp hpre).1
              subst c
              have htrue : isHard = true :=
                hHard.mpr (isHardWeinerLink_iff.mpr
                  (isSuffixTreeNode_iff.mpr (Or.inr (Or.inr hleaf_node))))
              simp [htrue]
        · change BTree.lookup c (.leaf : BTree α (ℕ × Bool)) = some (j, isHard) ↔ _
          rw [BTree.lookup_leaf]
          simp only [reduceCtorEq, false_iff, not_exists]
          rintro hj ⟨hwlink, _⟩
          change weinerLink [sentinel] c [sentinel] = some _ at hwlink
          have hocc := (weinerLink_isSome_iff.mp (by rw [hwlink]; rfl)).2
          obtain ⟨k, hk, hpre⟩ := occ_pos_iff.mp hocc
          have hlen := hpre.length_le; simp at hk hlen; omega
      leaf_slink_spec := fun i hi hl => by
        have : i = 1 := by
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl
          · cases hl
          · rfl
        subst this
        exact ⟨0, h0lt, rfl, rfl⟩
      nf_eq := fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · change 0 = netFreq [sentinel] []; exact (hnf0 []).symm
        · change 0 = netFreq [sentinel] [sentinel]; exact (hnf0 [sentinel]).symm
      active_lt := fun slot hs => by simp [initState] at hs
      activeSlot_none := fun i hi _ => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      activeSlot_some := fun i hi hpos => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · change 0 < 0 at hpos; omega
        · change 0 < 0 at hpos; omega
      active_inv := fun slot hs => by simp [initState] at hs }

/-! ### `O(1)` swap-with-last active-list maintenance (`setNodeNF`) -/

/-- Active-list invariants extracted from `ValidState` so `setNodeNF` can be verified once and
reused across all four online net-frequency update sites. -/
structure ActiveInv {α : Type} (st : WeinerNFState α) : Prop where
  /-- Every entry of `active` is a valid node ID. -/
  active_lt : ∀ slot (hs : slot < st.active.size), st.active[slot]'hs < st.nodes.size
  /-- Nodes with `nf = 0` have `activeSlot = none`. -/
  activeSlot_none : ∀ i (hi : i < st.nodes.size),
    (st.nodes[i]'hi).nf = 0 → (st.nodes[i]'hi).activeSlot = none
  /-- Nodes with `nf > 0` appear in `active` at their recorded `activeSlot`. -/
  activeSlot_some : ∀ i (hi : i < st.nodes.size), 0 < (st.nodes[i]'hi).nf →
    ∃ slot, ∃ hs : slot < st.active.size,
      (st.nodes[i]'hi).activeSlot = some slot ∧ st.active[slot]'hs = i
  /-- Every slot in `active` points back to itself and has positive `nf`. -/
  active_inv : ∀ slot (hs : slot < st.active.size),
    let id := st.active[slot]'hs
    let hid := active_lt slot hs
    (st.nodes[id]'hid).activeSlot = some slot ∧ 0 < (st.nodes[id]'hid).nf

private def setNodeNFWithSlot {α : Type} (st : WeinerNFState α) (idx newNF : ℕ)
    (hidx : idx < st.nodes.size) : Option ℕ → WeinerNFState α
  | none =>
    let nd := st.nodes[idx]'hidx
    if newNF == 0 then
      { st with nodes := st.nodes.set idx { nd with nf := 0 } hidx }
    else
      let slot := st.active.size
      { st with
        nodes := st.nodes.set idx { nd with nf := newNF, activeSlot := some slot } hidx
        active := st.active.push idx }
  | some slot =>
    let nd := st.nodes[idx]'hidx
    if newNF == 0 then
      if hlast : 0 < st.active.size then
        let lastSlot := st.active.size - 1
        let lastId := st.active[lastSlot]'(by omega)
        if slot == lastSlot then
          { st with
            nodes := st.nodes.set idx { nd with nf := 0, activeSlot := none } hidx
            active := st.active.pop }
        else
          let nodes1 := st.nodes.set idx { nd with nf := 0, activeSlot := none } hidx
          let nodes2 :=
            if hlastId : lastId < nodes1.size then
              let lastNd := nodes1[lastId]'hlastId
              nodes1.set lastId { lastNd with activeSlot := some slot } hlastId
            else nodes1
          { st with
            nodes := nodes2
            active :=
              if hslotLt : slot < st.active.size then
                (st.active.set slot lastId hslotLt).pop
              else st.active.pop }
      else st
    else
      { st with nodes := st.nodes.set idx { nd with nf := newNF } hidx }

/-- Updates node `idx`'s net frequency to `newNF` and maintains `active`/`activeSlot` in `O(1)`
time using swap-with-last removal. -/
def setNodeNF {α : Type} (st : WeinerNFState α) (idx newNF : ℕ) : WeinerNFState α :=
  if hidx : idx < st.nodes.size then
    setNodeNFWithSlot st idx newNF hidx (st.nodes[idx]'hidx).activeSlot
  else st

/-- `setNodeNF` leaves `revText`, `currLeaf`, `nodes.size`, and all non-`nf`/non-`activeSlot`
node fields unchanged, updates `nf` at `idx` to `newNF`, and preserves `ActiveInv`. -/
theorem setNodeNF_spec {α : Type} {st : WeinerNFState α} {idx newNF : ℕ}
    (hact : ActiveInv st) (hidx : idx < st.nodes.size) :
    let st' := setNodeNF st idx newNF
    st'.revText = st.revText ∧
    st'.currLeaf = st.currLeaf ∧
    st'.nodes.size = st.nodes.size ∧
    (∀ i (hi : i < st.nodes.size) (hi' : i < st'.nodes.size),
      (st'.nodes[i]'hi').parent = (st.nodes[i]'hi).parent ∧
      (st'.nodes[i]'hi').depth = (st.nodes[i]'hi).depth ∧
      (st'.nodes[i]'hi').suffixLen = (st.nodes[i]'hi).suffixLen ∧
      (st'.nodes[i]'hi').isLeaf = (st.nodes[i]'hi).isLeaf ∧
      (st'.nodes[i]'hi').children = (st.nodes[i]'hi).children ∧
      (st'.nodes[i]'hi').wlinks = (st.nodes[i]'hi).wlinks ∧
      (st'.nodes[i]'hi').slink = (st.nodes[i]'hi).slink ∧
      (st'.nodes[i]'hi').nf = if i = idx then newNF else (st.nodes[i]'hi).nf) ∧
    ActiveInv st' := by
  dsimp only
  unfold setNodeNF
  simp only [hidx, ↓reduceDIte]
  rcases Option.eq_none_or_eq_some (st.nodes[idx]'hidx).activeSlot with hslot | ⟨slot, hslot⟩
  · simp only [hslot, setNodeNFWithSlot]
    have hnf_old : (st.nodes[idx]'hidx).nf = 0 := by
      by_contra hne
      obtain ⟨s, _, hs, _⟩ := hact.activeSlot_some idx hidx (by omega)
      rw [hslot] at hs; simp at hs
    by_cases h0 : newNF = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Array.size_set, true_and]
      refine ⟨fun i hi hi' => ?_, ?_⟩
      · by_cases hiEq : i = idx
        · subst hiEq; simp [Array.getElem_set_self]
        · simp [Array.getElem_set, Ne.symm hiEq, hiEq]
      · refine ⟨fun s hs => by simpa using hact.active_lt s hs,
          fun i hi hnf => by
            have hi0 : i < st.nodes.size := by rw [Array.size_set] at hi; exact hi
            by_cases hiEq : i = idx
            · subst hiEq; simp [Array.getElem_set_self]
            · simp only [Array.getElem_set, Ne.symm hiEq, ↓reduceIte] at hnf ⊢
              exact hact.activeSlot_none i hi0 hnf,
          fun i hi hpos => by
            have hi0 : i < st.nodes.size := by rw [Array.size_set] at hi; exact hi
            by_cases hiEq : i = idx
            · subst hiEq; simp [Array.getElem_set_self] at hpos
            · simp only [Array.getElem_set, Ne.symm hiEq, ↓reduceIte] at hpos ⊢
              exact hact.activeSlot_some i hi0 hpos,
          fun s hs => by
            have hne : st.active[s]'hs ≠ idx := by
              intro hEq; have hpos := (hact.active_inv s hs).2
              simp only [hEq] at hpos; omega
            simp only [Array.getElem_set, Ne.symm hne, ↓reduceIte]
            exact hact.active_inv s hs⟩
    · have hbeq : (newNF == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Array.size_set, true_and]
      refine ⟨fun i hi hi' => ?_, ?_⟩
      · by_cases hiEq : i = idx
        · subst hiEq; simp [Array.getElem_set_self]
        · simp [Array.getElem_set, Ne.symm hiEq, hiEq]
      · refine ⟨fun s hs => by
          rw [Array.size_push] at hs
          by_cases hlt : s < st.active.size
          · rw [Array.getElem_push_lt hlt]; exact (hact.active_lt s hlt).trans_eq (by simp)
          · have hsEq : s = st.active.size := by omega
            subst hsEq; rw [Array.getElem_push_eq]; simpa using hidx,
          fun i hi hnf => by
            have hi0 : i < st.nodes.size := by rw [Array.size_set] at hi; exact hi
            by_cases hiEq : i = idx
            · subst hiEq; simp only [Array.getElem_set_self] at hnf; exact absurd hnf h0
            · simp only [Array.getElem_set, Ne.symm hiEq, ↓reduceIte] at hnf ⊢
              exact hact.activeSlot_none i hi0 hnf,
          fun i hi hpos => by
            have hi0 : i < st.nodes.size := by rw [Array.size_set] at hi; exact hi
            by_cases hiEq : i = idx
            · subst hiEq
              refine ⟨st.active.size, by rw [Array.size_push]; omega,
                by simp [Array.getElem_set_self], by rw [Array.getElem_push_eq]⟩
            · simp only [Array.getElem_set, Ne.symm hiEq, ↓reduceIte] at hpos ⊢
              obtain ⟨s, hs, h1, h2⟩ := hact.activeSlot_some i hi0 hpos
              exact ⟨s, by rw [Array.size_push]; omega, h1,
                by rw [Array.getElem_push_lt hs]; exact h2⟩,
          fun s hs => by
            rw [Array.size_push] at hs
            by_cases hlt : s < st.active.size
            · simp only [Array.getElem_push_lt hlt]
              have hne : st.active[s]'hlt ≠ idx := by
                intro hEq; have hpos := (hact.active_inv s hlt).2
                simp only [hEq] at hpos; omega
              simp only [Array.getElem_set, Ne.symm hne, ↓reduceIte]
              exact hact.active_inv s hlt
            · have hsEq : s = st.active.size := by omega
              subst hsEq
              simp only [Array.getElem_push_eq, Array.getElem_set_self]
              exact ⟨trivial, by omega⟩⟩
  · simp only [hslot, setNodeNFWithSlot]
    have hnf_pos : 0 < (st.nodes[idx]'hidx).nf := by
      by_contra h0
      have := hact.activeSlot_none idx hidx (by omega)
      rw [hslot] at this; simp at this
    obtain ⟨slot', hslot'Lt, hslot'Eq, hactSlot⟩ := hact.activeSlot_some idx hidx hnf_pos
    have hslotEq : slot' = slot := Option.some.inj (hslot'Eq.symm.trans hslot)
    subst slot'
    have hactivePos : 0 < st.active.size := by omega
    by_cases h0 : newNF = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, hactivePos, ↓reduceDIte]
      have hlastLt : st.active.size - 1 < st.active.size := by omega
      have hlastIdLt : st.active[st.active.size - 1]'hlastLt < st.nodes.size :=
        hact.active_lt (st.active.size - 1) hlastLt
      have hlastInv := hact.active_inv (st.active.size - 1) hlastLt
      by_cases hsl : slot = st.active.size - 1
      · simp only [hsl, beq_self_eq_true, ↓reduceIte, Array.size_set, true_and]
        refine ⟨fun i hi hi' => ?_, ?_⟩
        · by_cases hiEq : i = idx
          · subst hiEq; simp [Array.getElem_set_self]
          · simp [Array.getElem_set, Ne.symm hiEq, hiEq]
        · refine ⟨fun s hs => by
            rw [Array.size_pop] at hs
            rw [Array.getElem_pop]
            exact (hact.active_lt s (by omega)).trans_eq (by simp),
            fun i hi hnf => by
              have hi0 : i < st.nodes.size := by rw [Array.size_set] at hi; exact hi
              by_cases hiEq : i = idx
              · subst hiEq; simp [Array.getElem_set_self]
              · simp only [Array.getElem_set, Ne.symm hiEq, ↓reduceIte] at hnf ⊢
                exact hact.activeSlot_none i hi0 hnf,
            fun i hi hpos => by
              have hi0 : i < st.nodes.size := by rw [Array.size_set] at hi; exact hi
              by_cases hiEq : i = idx
              · subst hiEq; simp [Array.getElem_set_self] at hpos
              · simp only [Array.getElem_set, Ne.symm hiEq, ↓reduceIte] at hpos ⊢
                obtain ⟨s, hs, h1, h2⟩ := hact.activeSlot_some i hi0 hpos
                have hsNe : s ≠ st.active.size - 1 := by
                  intro hEq; subst hEq; simp only [← hsl, hactSlot] at h2; exact hiEq h2.symm
                exact ⟨s, by rw [Array.size_pop]; omega, h1, by rw [Array.getElem_pop]; exact h2⟩,
            fun s hs => by
              rw [Array.size_pop] at hs
              simp only [Array.getElem_pop]
              have hne : st.active[s]'(by omega) ≠ idx := by
                intro hEq
                have h1 := (hact.active_inv s (by omega)).1
                simp only [hEq, hslot] at h1
                have := Option.some.inj h1; omega
              simp only [Array.getElem_set, Ne.symm hne, ↓reduceIte]
              exact hact.active_inv s (by omega)⟩
      · have hbeq : (slot == st.active.size - 1) = false := beq_false_of_ne hsl
        have hlastNeIdx : st.active[st.active.size - 1]'hlastLt ≠ idx := by
          intro hEq; have h1 := hlastInv.1; simp only [hEq, hslot] at h1
          exact hsl (Option.some.inj h1)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Array.size_set, hlastIdLt, hslot'Lt,
          ↓reduceDIte, true_and]
        have hpopSize :
            ((st.active.set slot (st.active[st.active.size - 1]'hlastLt) hslot'Lt).pop).size =
              st.active.size - 1 := by simp
        refine ⟨fun i hi hi' => ?_, ?_⟩
        · by_cases hiLast : i = st.active[st.active.size - 1]'hlastLt
          · simp [hiLast, Array.getElem_set, Ne.symm hlastNeIdx, hlastNeIdx]
          · simp only [Array.getElem_set, Ne.symm hiLast, ↓reduceIte]
            by_cases hiIdx : i = idx
            · subst hiIdx; simp
            · simp [Ne.symm hiIdx, hiIdx]
        · refine ⟨fun s hs => by
            rw [hpopSize] at hs
            rw [Array.getElem_pop, Array.getElem_set]
            split_ifs with hse
            · simpa using hlastIdLt
            · simpa using hact.active_lt s (by omega),
            fun i hi hnf => by
              have hi0 : i < st.nodes.size := by rw [Array.size_set, Array.size_set] at hi; exact hi
              by_cases hiLast : i = st.active[st.active.size - 1]'hlastLt
              · simp only [hiLast, Array.getElem_set, ↓reduceIte, Ne.symm hlastNeIdx] at hnf
                have := hlastInv.2; omega
              · simp only [Array.getElem_set, Ne.symm hiLast, ↓reduceIte] at hnf ⊢
                by_cases hiIdx : i = idx
                · subst hiIdx; simp
                · simp only [Ne.symm hiIdx, ↓reduceIte] at hnf ⊢
                  exact hact.activeSlot_none i hi0 hnf,
            fun i hi hpos => by
              have hi0 : i < st.nodes.size := by rw [Array.size_set, Array.size_set] at hi; exact hi
              by_cases hiLast : i = st.active[st.active.size - 1]'hlastLt
              · refine ⟨slot, by rw [hpopSize]; omega, by simp [hiLast, Array.getElem_set], ?_⟩
                rw [Array.getElem_pop, Array.getElem_set]; simp [hiLast]
              · simp only [Array.getElem_set, Ne.symm hiLast, ↓reduceIte] at hpos ⊢
                by_cases hiIdx : i = idx
                · subst hiIdx; simp at hpos
                · simp only [Ne.symm hiIdx, ↓reduceIte] at hpos ⊢
                  obtain ⟨s, hs, h1, h2⟩ := hact.activeSlot_some i hi0 hpos
                  have hsNeLast : s ≠ st.active.size - 1 := by
                    intro hEq; subst hEq; exact hiLast h2.symm
                  have hsNeSlot : s ≠ slot := by
                    intro hEq; subst hEq; rw [hactSlot] at h2; exact hiIdx h2.symm
                  refine ⟨s, by rw [hpopSize]; omega, h1, ?_⟩
                  rw [Array.getElem_pop, Array.getElem_set]
                  simp [Ne.symm hsNeSlot, h2],
            fun s hs => by
              rw [hpopSize] at hs
              simp only [Array.getElem_pop, Array.getElem_set]
              by_cases hse : slot = s
              · subst hse
                simp only [↓reduceIte, Ne.symm hlastNeIdx]
                exact ⟨trivial, hlastInv.2⟩
              · simp only [hse, ↓reduceIte]
                have hneIdx : st.active[s]'(by omega) ≠ idx := by
                  intro hEq; have h1 := (hact.active_inv s (by omega)).1
                  simp only [hEq, hslot] at h1; exact hse (Option.some.inj h1)
                have hneLast : st.active[s]'(by omega) ≠ st.active[st.active.size - 1]'hlastLt := by
                  intro hEq; have h1 := (hact.active_inv s (by omega)).1
                  simp only [hEq, hlastInv.1] at h1; have := Option.some.inj h1; omega
                simp only [Ne.symm hneLast, Ne.symm hneIdx, ↓reduceIte]
                exact hact.active_inv s (by omega)⟩
    · have hbeq : (newNF == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Array.size_set, true_and]
      refine ⟨fun i hi hi' => ?_, ?_⟩
      · by_cases hiEq : i = idx
        · subst hiEq; simp [Array.getElem_set_self]
        · simp [Array.getElem_set, Ne.symm hiEq, hiEq]
      · refine ⟨fun s hs => by simpa using hact.active_lt s hs,
          fun i hi hnf => by
            have hi0 : i < st.nodes.size := by rw [Array.size_set] at hi; exact hi
            by_cases hiEq : i = idx
            · subst hiEq; simp only [Array.getElem_set_self] at hnf; exact absurd hnf h0
            · simp only [Array.getElem_set, Ne.symm hiEq, ↓reduceIte] at hnf ⊢
              exact hact.activeSlot_none i hi0 hnf,
          fun i hi hpos => by
            have hi0 : i < st.nodes.size := by rw [Array.size_set] at hi; exact hi
            by_cases hiEq : i = idx
            · subst hiEq
              exact ⟨slot, hslot'Lt, by simp [Array.getElem_set_self], hactSlot⟩
            · simp only [Array.getElem_set, Ne.symm hiEq, ↓reduceIte] at hpos ⊢
              exact hact.activeSlot_some i hi0 hpos,
          fun s hs => by
            by_cases hEq : st.active[s]'hs = idx
            · simp only [hEq, Array.getElem_set_self]
              have h1 := (hact.active_inv s hs).1; simp only [hEq, hslot] at h1
              exact ⟨h1, by omega⟩
            · simp only [Array.getElem_set, Ne.symm hEq, ↓reduceIte]
              exact hact.active_inv s hs⟩

end Papers.arxiv_2410_06837
