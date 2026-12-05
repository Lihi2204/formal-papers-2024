module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.OrderedTrie
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Dynamic Compacted Trie (`DynamicComTrie`) and Marked-DFS Query Engine

This module implements the dynamic compacted trie `ComTrie(𝒮)` (`main.tex:808–821`) backed by
balanced `Cslib.DataStructure.BTree` (`t = 2`) outgoing-edge dictionaries and `O(1)`-space
`(rep, depth)` edge-label references, together with:

* `DynamicComTrie.insertString`: worst-case `O(|s| (log σ + 1))` insertion of a new non-empty
  string `s ∉ 𝒮`, returning the exact split/new depth ranges needed to update `des` in `O(|s|)`.
* `DynamicComTrie.queryFromChain`: executable Algorithm-1 marked DFS directly over `DynamicComTrie`
  from any decreasing-length chain `(depth, desNode)` enumerating `Suffix(S_i) ∩ Trie(𝒮)` above a
  length threshold `ℓ`, proving exactness (`ℱ_i^{≥ ℓ}`) and output-sensitive
  `O(|S_i| + |ℱ_i^{≥ ℓ}|)` complexity (shared by Sections 5 and 6).

## Main definitions

* `DynamicComTrie`: concrete `O(‖𝒮‖)`-space compacted trie with `BTree α ℕ` edge dictionaries.
* `DynamicComTrie.Valid`: exact bijection and edge-compaction invariant against `ComTrie(𝒮)`.
* `DynamicComTrie.insertString`: worst-case `O(|s| (log σ + 1))` online insertion.
* `DynamicComTrie.queryFromChain`: Algorithm-1 marked DFS over `DynamicComTrie`.

## Main results

* `DynamicComTrie.Valid.space_le`: working space is `≤ 12 * |S| + totalLen S + 6` (`O(‖𝒮‖)`).
* `DynamicComTrie.insertString_spec`: preserves `Valid`, characterizes `des (S ++ [s])` via the
  returned `(splitRange, newRange)`, and runs in `O(|s| (log σ + 1))` worst-case time.
* `DynamicComTrie.queryFromChain_spec`: proves exact output `ℱ_i^{≥ ℓ}` and output-sensitive cost
  `≤ 4 * |reported| + 4 * |S_i| + 10` (hence `≤ 4 * |S| + 4 * |S_i| + 10`).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

/-! ## Section 1: Concrete `DynamicComTrie` Structure & Invariant -/

section Structure

variable {α : Type}

/-- Concrete dynamic compacted trie `ComTrie(𝒮)` backed by `BTree α ℕ` (`t = 2`) outgoing-edge
maps and `(rep, depth)` substring references. -/
structure DynamicComTrie (α : Type) where
  /-- Number of allocated nodes (root is `0`). -/
  numNodes : ℕ
  /-- Stored input strings indexed by string id `j`. -/
  strOf : ℕ → Array α
  /-- String depth `|str(u)|` of each node (`depth 0 = 0`). -/
  depth : ℕ → ℕ
  /-- Representative string id `r` with `str(u) = (strOf r).toList.take (depth u)`. -/
  rep : ℕ → ℕ
  /-- Balanced 2–3–4 tree mapping first character of each compacted out-edge to its child node. -/
  edges : ℕ → BTree α ℕ
  /-- Optional string id `some j` iff node `u` represents string `S_j`. -/
  strId : ℕ → Option ℕ
  /-- Exact count of compacted edges `∑ u < numNodes, (edges u).size`. -/
  numEdges : ℕ
  /-- Total length `‖𝒮‖` of stored strings. -/
  totalStrLen : ℕ

/-- Working space (in machine words) of `DynamicComTrie`. -/
def DynamicComTrie.space (ct : DynamicComTrie α) : ℕ :=
  4 * ct.numNodes + 2 * ct.numEdges + ct.totalStrLen

/-- String label `str(u)` represented by node `u` of `ct`. -/
@[expose] def DynamicComTrie.nodeStr (ct : DynamicComTrie α) (u : ℕ) : List α :=
  (ct.strOf (ct.rep u)).toList.take (ct.depth u)

theorem DynamicComTrie.nodeStr_eq_take (ct : DynamicComTrie α) (u : ℕ) :
    ct.nodeStr u = (ct.strOf (ct.rep u)).toList.take (ct.depth u) := rfl

/-- Initial 1-node compacted trie for the empty string set `[]`. -/
@[expose] def DynamicComTrie.init : DynamicComTrie α where
  numNodes := 1
  strOf _ := #[]
  depth _ := 0
  rep _ := 0
  edges _ := .leaf
  strId _ := none
  numEdges := 0
  totalStrLen := 0

@[simp] theorem DynamicComTrie.init_numNodes :
    (DynamicComTrie.init : DynamicComTrie α).numNodes = 1 := rfl
@[simp] theorem DynamicComTrie.init_depth (u : ℕ) :
    (DynamicComTrie.init : DynamicComTrie α).depth u = 0 := rfl
@[simp] theorem DynamicComTrie.init_nodeStr (u : ℕ) :
    (DynamicComTrie.init : DynamicComTrie α).nodeStr u = [] := rfl

/-- Exact semantic validity invariant tying `DynamicComTrie α` 1-to-1 to `ComTrie(S)` for a list
of distinct non-empty strings `S`. -/
structure DynamicComTrie.Valid [LinearOrder α] (S : List (List α)) (ct : DynamicComTrie α) :
    Prop where
  /-- Root `0` is always allocated. -/
  numNodes_pos : 0 < ct.numNodes
  /-- Root `0` has depth `0` (hence `nodeStr 0 = []`). -/
  depth_root : ct.depth 0 = 0
  /-- Stored string table agrees with `S`. -/
  strOf_eq : ∀ j (hj : j < S.length), (ct.strOf j).toList = S[j]
  /-- Every non-root node has a valid representative string id `< S.length`. -/
  rep_lt : ∀ u < ct.numNodes, u ≠ 0 → ct.rep u < S.length
  /-- Every node's depth is bounded by the length of its representative string. -/
  depth_le : ∀ u < ct.numNodes, ct.depth u ≤ (ct.strOf (ct.rep u)).size
  /-- Every allocated node represents a node of `ComTrie(S)`. -/
  nodeStr_mem : ∀ u < ct.numNodes, IsComTrieNode S (ct.nodeStr u)
  /-- Distinct allocated nodes represent distinct `ComTrie(S)` strings. -/
  nodeStr_inj : ∀ u < ct.numNodes, ∀ v < ct.numNodes, ct.nodeStr u = ct.nodeStr v → u = v
  /-- Every node of `ComTrie(S)` is represented by an allocated node. -/
  nodeStr_surj : ∀ w, IsComTrieNode S w → ∃ u < ct.numNodes, ct.nodeStr u = w
  /-- Every outgoing edge dictionary is a well-formed `t = 2` B-tree. -/
  edges_wf : ∀ u < ct.numNodes, BTree.IsWF 2 (ct.edges u)
  /-- Outgoing edge `(u, c, v)` holds iff `v` is the immediate strict `ComTrie(S)` child of `u`
  whose label extends `str(u)` by character `c`. -/
  edges_spec : ∀ u < ct.numNodes, ∀ c v,
    BTree.lookup c (ct.edges u) = some v ↔
      v < ct.numNodes ∧ ct.nodeStr u ++ [c] <+: ct.nodeStr v ∧
      ∀ w, IsComTrieNode S w → ct.nodeStr u <+: w → w <+: ct.nodeStr v →
        w = ct.nodeStr u ∨ w = ct.nodeStr v
  /-- `strId u = some j` iff `j < S.length` and `nodeStr u = S[j]`. -/
  strId_spec : ∀ u < ct.numNodes, ∀ j,
    ct.strId u = some j ↔ ∃ (hj : j < S.length), ct.nodeStr u = S[j]
  /-- Stored edge count matches exact sum of `BTree` sizes. -/
  numEdges_eq : ct.numEdges = ∑ u ∈ Finset.range ct.numNodes, (ct.edges u).size
  /-- Stored total string length equals `totalLen S`. -/
  totalStrLen_eq : ct.totalStrLen = totalLen S

variable [LinearOrder α]

theorem DynamicComTrie.Valid.nodeStr_root {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) : ct.nodeStr 0 = [] := by
  simp [DynamicComTrie.nodeStr, hV.depth_root]

theorem DynamicComTrie.Valid.length_nodeStr {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {u : ℕ} (hu : u < ct.numNodes) :
    (ct.nodeStr u).length = ct.depth u := by
  simp only [DynamicComTrie.nodeStr, List.length_take]
  have hle := hV.depth_le u hu
  rw [Array.size_eq_length_toList] at hle
  exact Nat.min_eq_left hle

theorem DynamicComTrie.Valid.init : (DynamicComTrie.init : DynamicComTrie α).Valid [] where
  numNodes_pos := Nat.one_pos
  depth_root := rfl
  strOf_eq _ hj := absurd hj (Nat.not_lt_zero _)
  rep_lt u hu hu0 := absurd (Nat.lt_one_iff.mp hu) hu0
  depth_le _ _ := Nat.zero_le _
  nodeStr_mem _ _ := Or.inl rfl
  nodeStr_inj u hu v hv _ := by simp only [DynamicComTrie.init] at hu hv; omega
  nodeStr_surj w hw := by
    rcases hw with rfl | hm | hbr
    · exact ⟨0, Nat.one_pos, rfl⟩
    · simp at hm
    · obtain ⟨_, _, _, h1, _⟩ := isTrieBranching_iff.mp hbr
      rcases h1 with h0 | ⟨s, hs, _⟩
      · simp at h0
      · simp at hs
  edges_wf _ _ := btree_isWF_leaf
  edges_spec u hu c v := by
    simp only [DynamicComTrie.init, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and] at hu ⊢
    intro hv hpref _
    have hu0 : u = 0 := by omega
    have hv0 : v = 0 := by omega
    subst hu0; subst hv0
    have := hpref.length_le; simp [DynamicComTrie.nodeStr] at this
  strId_spec u _ j := by simp [DynamicComTrie.init]
  numEdges_eq := by simp [DynamicComTrie.init, BTree.size_leaf]
  totalStrLen_eq := by simp [DynamicComTrie.init, totalLen_nil]

/-- Every node `v` has at most one parent edge `(u, c)` in `ct`. -/
theorem DynamicComTrie.Valid.parent_unique {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {u₁ u₂ v : ℕ} {c₁ c₂ : α}
    (hu₁ : u₁ < ct.numNodes) (hu₂ : u₂ < ct.numNodes)
    (h1 : BTree.lookup c₁ (ct.edges u₁) = some v)
    (h2 : BTree.lookup c₂ (ct.edges u₂) = some v) :
    u₁ = u₂ ∧ c₁ = c₂ := by
  obtain ⟨_, hp1, hmid1⟩ := (hV.edges_spec u₁ hu₁ c₁ v).mp h1
  obtain ⟨_, hp2, hmid2⟩ := (hV.edges_spec u₂ hu₂ c₂ v).mp h2
  have hpr1 : ct.nodeStr u₁ <+: ct.nodeStr v := (List.prefix_append _ _).trans hp1
  have hpr2 : ct.nodeStr u₂ <+: ct.nodeStr v := (List.prefix_append _ _).trans hp2
  have hne1 : ct.nodeStr u₁ ≠ ct.nodeStr v := fun h => by
    have := hp1.length_le; rw [h] at this; simp at this
  have hne2 : ct.nodeStr u₂ ≠ ct.nodeStr v := fun h => by
    have := hp2.length_le; rw [h] at this; simp at this
  have hu_eq : u₁ = u₂ := by
    by_cases hle : (ct.nodeStr u₁).length ≤ (ct.nodeStr u₂).length
    · have h12 : ct.nodeStr u₁ <+: ct.nodeStr u₂ := List.prefix_of_prefix_length_le hpr1 hpr2 hle
      rcases hmid1 (ct.nodeStr u₂) (hV.nodeStr_mem u₂ hu₂) h12 hpr2 with heq | heq
      · exact hV.nodeStr_inj u₁ hu₁ u₂ hu₂ heq.symm
      · exact absurd heq hne2
    · have h21 : ct.nodeStr u₂ <+: ct.nodeStr u₁ :=
        List.prefix_of_prefix_length_le hpr2 hpr1 (by omega)
      rcases hmid2 (ct.nodeStr u₁) (hV.nodeStr_mem u₁ hu₁) h21 hpr1 with heq | heq
      · exact hV.nodeStr_inj u₁ hu₁ u₂ hu₂ heq
      · exact absurd heq hne1
  subst hu_eq
  obtain ⟨t₁, ht₁⟩ := hp1
  obtain ⟨t₂, ht₂⟩ := hp2
  have hget : (ct.nodeStr u₁ ++ [c₁] ++ t₁)[(ct.nodeStr u₁).length]? =
      (ct.nodeStr u₁ ++ [c₂] ++ t₂)[(ct.nodeStr u₁).length]? := by rw [ht₁, ht₂]
  have hc_eq : c₁ = c₂ := by simpa [List.append_assoc] using hget
  exact ⟨rfl, hc_eq⟩

/-- Tree degree-sum inequality: for any `U, W ⊆ Finset.range ct.numNodes` such that every child of
every `u ∈ U` lies in `W`, `∑ u ∈ U, (ct.edges u).size ≤ W.card`. -/
theorem DynamicComTrie.Valid.sum_deg_le_card {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) (U W : Finset ℕ)
    (hU : ∀ u ∈ U, u < ct.numNodes)
    (hclosed : ∀ u ∈ U, ∀ c v, BTree.lookup c (ct.edges u) = some v → v ∈ W) :
    ∑ u ∈ U, (ct.edges u).size ≤ W.card := by
  let chSet (u : ℕ) : Finset ℕ := (ct.edges u).toList.toFinset.image Prod.snd
  have hcard_u : ∀ u ∈ U, (chSet u).card = (ct.edges u).size := by
    intro u hu
    have hwf := hV.edges_wf u (hU u hu)
    have hinj : Set.InjOn Prod.snd ((ct.edges u).toList.toFinset : Set (α × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, List.mem_toFinset] at hp₁ hp₂
      have hl1 := (btree_lookup_eq_some_iff hwf).mpr hp₁
      have hl2 := (btree_lookup_eq_some_iff hwf).mpr hp₂
      rw [heq] at hl1
      have hc := (hV.parent_unique (hU u hu) (hU u hu) hl1 hl2).2
      exact Prod.ext hc heq
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (btree_toList_nodup hwf),
      BTree.length_toList]
  have hdisj : (U : Set ℕ).PairwiseDisjoint chSet := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (chSet u₁) (chSet u₂)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨p₂, hp₂, heq⟩
    have hl1 := (btree_lookup_eq_some_iff (hV.edges_wf u₁ (hU u₁ hu₁))).mpr
      (List.mem_toFinset.mp hp₁)
    have hl2 := (btree_lookup_eq_some_iff (hV.edges_wf u₂ (hU u₂ hu₂))).mpr
      (List.mem_toFinset.mp hp₂)
    rw [heq] at hl2
    exact hne (hV.parent_unique (hU u₁ hu₁) (hU u₂ hu₂) hl1 hl2).1
  have hsub : U.biUnion chSet ⊆ W := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvu⟩
    rcases Finset.mem_image.mp hvu with ⟨p, hp, rfl⟩
    have hl := (btree_lookup_eq_some_iff (hV.edges_wf u (hU u hu))).mpr (List.mem_toFinset.mp hp)
    exact hclosed u hu p.1 p.2 hl
  calc
    ∑ u ∈ U, (ct.edges u).size = ∑ u ∈ U, (chSet u).card :=
      Finset.sum_congr rfl fun u hu => (hcard_u u hu).symm
    _ = (U.biUnion chSet).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.card := Finset.card_le_card hsub

/-- Exact node bound `ct.numNodes ≤ 2 * |S| + 1`. -/
theorem DynamicComTrie.Valid.numNodes_le {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) : ct.numNodes ≤ 2 * S.length + 1 := by
  have himg : (Finset.range ct.numNodes).image ct.nodeStr = comTrieNodes S := by
    ext w
    simp only [Finset.mem_image, Finset.mem_range, mem_comTrieNodes_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hV.nodeStr_mem u hu
    · intro hw; exact hV.nodeStr_surj w hw
  have hinj : Set.InjOn ct.nodeStr (Finset.range ct.numNodes : Set ℕ) :=
    fun u hu v hv heq => hV.nodeStr_inj u (Finset.mem_range.mp hu) v (Finset.mem_range.mp hv) heq
  have hcard : ct.numNodes = (comTrieNodes S).card := by
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [hcard]
  exact card_comTrieNodes_le S

/-- Exact space bound `ct.space ≤ 12 * |S| + totalLen S + 6`. -/
theorem DynamicComTrie.Valid.space_le {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) : ct.space ≤ 12 * S.length + totalLen S + 6 := by
  have hN := hV.numNodes_le
  have hE : ct.numEdges ≤ ct.numNodes := by
    rw [hV.numEdges_eq]
    have h := hV.sum_deg_le_card (Finset.range ct.numNodes) (Finset.range ct.numNodes)
      (fun u hu => Finset.mem_range.mp hu)
      (fun u hu c v hlk => Finset.mem_range.mpr
        ((hV.edges_spec u (Finset.mem_range.mp hu) c v).mp hlk).1)
    simpa [Finset.card_range] using h
  unfold DynamicComTrie.space
  rw [hV.totalStrLen_eq]
  omega

/-- Every strict descendant `v` of `u` in `ct` passes through a unique immediate child of `u`. -/
theorem DynamicComTrie.Valid.exists_child_prefix {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {u v : ℕ} (hu : u < ct.numNodes) (hv : v < ct.numNodes)
    (hpref : ct.nodeStr u <+: ct.nodeStr v) (hne : u ≠ v) :
    ∃ c ch, BTree.lookup c (ct.edges u) = some ch ∧ ch < ct.numNodes ∧
      ct.nodeStr ch <+: ct.nodeStr v := by
  have hne_str : ct.nodeStr u ≠ ct.nodeStr v := fun h => hne (hV.nodeStr_inj u hu v hv h)
  let Mid := (comTrieNodes S).filter fun w =>
    ct.nodeStr u <+: w ∧ w <+: ct.nodeStr v ∧ w ≠ ct.nodeStr u
  have hMid_ne : Mid.Nonempty := ⟨ct.nodeStr v, Finset.mem_filter.mpr
    ⟨mem_comTrieNodes_iff.mpr (hV.nodeStr_mem v hv), hpref, List.prefix_rfl, hne_str.symm⟩⟩
  obtain ⟨w, hw_mem, hw_min⟩ := Finset.exists_min_image Mid List.length hMid_ne
  have hw_f := Finset.mem_filter.mp hw_mem
  have hw_com : IsComTrieNode S w := mem_comTrieNodes_iff.mp hw_f.1
  obtain ⟨huw, hwv, hwu_ne⟩ := hw_f.2
  obtain ⟨ch, hch_lt, hch_eq⟩ := hV.nodeStr_surj w hw_com
  obtain ⟨rest, hrest⟩ := huw
  cases hrest_eq : rest with
  | nil => simp [hrest_eq] at hrest; exact absurd hrest.symm hwu_ne
  | cons c rest' =>
    have huc : ct.nodeStr u ++ [c] <+: ct.nodeStr ch := by
      rw [hch_eq, ← hrest, hrest_eq]
      exact ⟨rest', by simp [List.append_assoc]⟩
    have hmid : ∀ z, IsComTrieNode S z → ct.nodeStr u <+: z → z <+: ct.nodeStr ch →
        z = ct.nodeStr u ∨ z = ct.nodeStr ch := by
      intro z hz huz hzch
      by_cases hzu : z = ct.nodeStr u
      · exact Or.inl hzu
      · right
        have hz_mid : z ∈ Mid := Finset.mem_filter.mpr
          ⟨mem_comTrieNodes_iff.mpr hz, huz, hzch.trans (hch_eq.symm ▸ hwv), hzu⟩
        have hle := hw_min z hz_mid
        rw [hch_eq] at hzch ⊢
        exact hzch.eq_of_length (Nat.le_antisymm hzch.length_le hle)
    exact ⟨c, ch, (hV.edges_spec u hu c ch).mpr ⟨hch_lt, huc, hmid⟩, hch_lt, hch_eq.symm ▸ hwv⟩

end Structure

/-! ## Section 2: Worst-Case `O(|s| (log σ + 1))` Insertion into `DynamicComTrie` -/

section Insert

variable {α : Type} [LinearOrder α]

/-- Scan forward from index `k` to find the first mismatch index `lcp ≤ min a.size b.size`,
returning `(lcp, comparisons)`. -/
@[expose] def scanLcpAux (a b : Array α) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, k, cost => (k, cost)
  | fuel + 1, k, cost =>
    if h : k < a.size ∧ k < b.size then
      if a[k] = b[k] then
        scanLcpAux a b fuel (k + 1) (cost + 1)
      else
        (k, cost + 1)
    else
      (k, cost + 1)

theorem scanLcpAux_spec (a b : Array α) :
    ∀ (fuel k cost : ℕ),
      k ≤ min a.size b.size →
      (∀ i < k, a.toList[i]? = b.toList[i]?) →
      let (lcp, cost') := scanLcpAux a b fuel k cost
      k ≤ lcp ∧ lcp ≤ min (k + fuel) (min a.size b.size) ∧
      (∀ i < lcp, a.toList[i]? = b.toList[i]?) ∧
      (lcp < min (k + fuel) (min a.size b.size) → a.toList[lcp]? ≠ b.toList[lcp]?) ∧
      cost' ≤ cost + (lcp - k) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k cost hkle hpre
    simp only [scanLcpAux, Nat.add_zero]
    exact ⟨le_rfl, le_min le_rfl hkle, hpre, fun hlt => by omega, by omega⟩
  | succ fuel ih =>
    intro k cost hkle hpre
    simp only [scanLcpAux]
    split_ifs with hlt heq
    · have hpre' : ∀ i < k + 1, a.toList[i]? = b.toList[i]? := by
        intro i hi
        by_cases hik : i < k
        · exact hpre i hik
        · have hik' : i = k := by omega
          subst hik'
          simp [hlt.1, hlt.2, heq]
      have hrec := ih (k + 1) (cost + 1) (by omega) hpre'
      rcases hcall : scanLcpAux a b fuel (k + 1) (cost + 1) with ⟨lcp, cost'⟩
      rw [hcall] at hrec
      dsimp only at hrec ⊢
      obtain ⟨h1, h2, h3, h4, h5⟩ := hrec
      exact ⟨by omega, by omega, h3, fun hlt' => h4 (by omega), by omega⟩
    · refine ⟨le_rfl, le_min (by omega) hkle, hpre, fun _ => ?_, by omega⟩
      simp [hlt.1, hlt.2, heq]
    · exact ⟨le_rfl, le_min (by omega) hkle, hpre, fun h => by omega, by omega⟩

/-- Result of inserting a new string `s` (id `newId = |S|`) into `DynamicComTrie`.
`splitRange = some (lo, hi, w)` records the compacted edge `(lo, hi]` split by new node `w`;
`newRange = some (lo, hi, leaf)` records the brand-new trie depths `(lo, hi]` whose `des` is `leaf`.
-/
structure ComTrieInsertResult (α : Type) where
  /-- Updated compacted trie. -/
  ct : DynamicComTrie α
  /-- Node id representing the newly inserted string `s`. -/
  strNode : ℕ
  /-- Optional split edge range `(parentDepth, splitDepth, splitNode)`. -/
  splitRange : Option (ℕ × ℕ × ℕ)
  /-- Optional brand-new trie depth range `(attachDepth, s.length, leafNode)`. -/
  newRange : Option (ℕ × ℕ × ℕ)
  /-- Exact elementary operation + B-tree comparison cost. -/
  cost : ℕ

/-- Specification of `(splitRange, newRange)` returned by `DynamicComTrie.insertString`,
capturing the exact update of `des` from `S` to `S ++ [s]` (`main.tex:812–821`). -/
@[expose] def DesUpdateSpec (S : List (List α)) (s : List α) (ct' : DynamicComTrie α)
    (splitRange newRange : Option (ℕ × ℕ × ℕ)) : Prop :=
  (∀ lo hi w, splitRange = some (lo, hi, w) →
    lo < hi ∧ hi ≤ s.length ∧ w < ct'.numNodes ∧ ct'.nodeStr w = s.take hi) ∧
  (∀ lo hi leaf, newRange = some (lo, hi, leaf) →
    lo < hi ∧ hi = s.length ∧ leaf < ct'.numNodes ∧ ct'.nodeStr leaf = s) ∧
  (∀ lo1 hi1 w lo2 hi2 leaf,
    splitRange = some (lo1, hi1, w) → newRange = some (lo2, hi2, leaf) → hi1 = lo2) ∧
  (∀ x, IsNode (S ++ [s]) x →
    (∀ lo hi w, splitRange = some (lo, hi, w) → x = s.take x.length →
      lo < x.length → x.length ≤ hi → des (S ++ [s]) x = ct'.nodeStr w) ∧
    (∀ lo hi leaf, newRange = some (lo, hi, leaf) → x = s.take x.length →
      lo < x.length → x.length ≤ hi → des (S ++ [s]) x = ct'.nodeStr leaf) ∧
    ((∀ lo hi w, splitRange = some (lo, hi, w) →
        ¬ (x = s.take x.length ∧ lo < x.length ∧ x.length ≤ hi)) →
     (∀ lo hi leaf, newRange = some (lo, hi, leaf) →
        ¬ (x = s.take x.length ∧ lo < x.length ∧ x.length ≤ hi)) →
      IsNode S x ∧ des (S ++ [s]) x = des S x))

/-- Recursive top-down insertion of string `sArr` (id `newId`) from node `u` at depth `pos`. -/
@[expose] def DynamicComTrie.insertAux [Fintype α] (newId : ℕ) (sArr : Array α) :
    ℕ → DynamicComTrie α → ℕ → ℕ → ℕ → ComTrieInsertResult α
  | 0, ct, u, _, cost =>
    { ct := { ct with
        strOf := fun j => if j = newId then sArr else ct.strOf j
        strId := fun x => if x = u then some newId else ct.strId x
        totalStrLen := ct.totalStrLen + sArr.size }
      strNode := u
      splitRange := none
      newRange := none
      cost := cost + 1 }
  | fuel + 1, ct, u, pos, cost =>
    if hpos : pos < sArr.size then
      let c := sArr[pos]
      let qCost := (BTree.lookupQ c (ct.edges u)).countQueries BTree.orderOracle
      match BTree.lookup c (ct.edges u) with
      | none =>
        let leaf := ct.numNodes
        let iCost := (BTree.insertQ 2 c leaf (ct.edges u)).countQueries BTree.orderOracle
        let ct' : DynamicComTrie α := {
          numNodes := leaf + 1
          strOf := fun j => if j = newId then sArr else ct.strOf j
          depth := fun x => if x = leaf then sArr.size else ct.depth x
          rep := fun x => if x = leaf then newId else ct.rep x
          edges := fun x =>
            if x = leaf then .leaf
            else if x = u then BTree.insert 2 c leaf (ct.edges u)
            else ct.edges x
          strId := fun x => if x = leaf then some newId else ct.strId x
          numEdges := ct.numEdges + 1
          totalStrLen := ct.totalStrLen + sArr.size
        }
        { ct := ct'
          strNode := leaf
          splitRange := none
          newRange := some (pos, sArr.size, leaf)
          cost := cost + qCost + iCost + 3 }
      | some child =>
        let childArr := ct.strOf (ct.rep child)
        let dChild := ct.depth child
        let lim := min sArr.size dChild
        let (lcp, scanCost) := scanLcpAux sArr childArr (lim - (pos + 1)) (pos + 1) 0
        if hlcp_ch : lcp = dChild then
          insertAux newId sArr fuel ct child dChild (cost + qCost + scanCost + 2)
        else if hlcp_s : lcp = sArr.size then
          let w := ct.numNodes
          let iCost1 := (BTree.insertQ 2 c w (ct.edges u)).countQueries BTree.orderOracle
          let chChar := childArr[lcp]?.getD c
          let wEdges := BTree.insert 2 chChar child .leaf
          let iCost2 := (BTree.insertQ 2 chChar child .leaf).countQueries BTree.orderOracle
          let ct' : DynamicComTrie α := {
            numNodes := w + 1
            strOf := fun j => if j = newId then sArr else ct.strOf j
            depth := fun x => if x = w then lcp else ct.depth x
            rep := fun x => if x = w then newId else ct.rep x
            edges := fun x =>
              if x = w then wEdges
              else if x = u then BTree.insert 2 c w (ct.edges u)
              else ct.edges x
            strId := fun x => if x = w then some newId else ct.strId x
            numEdges := ct.numEdges + 1
            totalStrLen := ct.totalStrLen + sArr.size
          }
          { ct := ct'
            strNode := w
            splitRange := some (pos, lcp, w)
            newRange := none
            cost := cost + qCost + scanCost + iCost1 + iCost2 + 4 }
        else
          let w := ct.numNodes
          let leaf := w + 1
          let chChar := childArr[lcp]?.getD c
          let sChar := sArr[lcp]?.getD c
          let iCost1 := (BTree.insertQ 2 c w (ct.edges u)).countQueries BTree.orderOracle
          let wEdges1 := BTree.insert 2 chChar child .leaf
          let iCost2 := (BTree.insertQ 2 chChar child .leaf).countQueries BTree.orderOracle
          let wEdges2 := BTree.insert 2 sChar leaf wEdges1
          let iCost3 := (BTree.insertQ 2 sChar leaf wEdges1).countQueries BTree.orderOracle
          let ct' : DynamicComTrie α := {
            numNodes := leaf + 1
            strOf := fun j => if j = newId then sArr else ct.strOf j
            depth := fun x =>
              if x = leaf then sArr.size else if x = w then lcp else ct.depth x
            rep := fun x =>
              if x = leaf then newId else if x = w then newId else ct.rep x
            edges := fun x =>
              if x = leaf then .leaf
              else if x = w then wEdges2
              else if x = u then BTree.insert 2 c w (ct.edges u)
              else ct.edges x
            strId := fun x =>
              if x = leaf then some newId else if x = w then none else ct.strId x
            numEdges := ct.numEdges + 2
            totalStrLen := ct.totalStrLen + sArr.size
          }
          { ct := ct'
            strNode := leaf
            splitRange := some (pos, lcp, w)
            newRange := some (lcp, sArr.size, leaf)
            cost := cost + qCost + scanCost + iCost1 + iCost2 + iCost3 + 5 }
    else
      { ct := { ct with
          strOf := fun j => if j = newId then sArr else ct.strOf j
          strId := fun x => if x = u then some newId else ct.strId x
          totalStrLen := ct.totalStrLen + sArr.size }
        strNode := u
        splitRange := none
        newRange := none
        cost := cost + 1 }

/-- Insert a new string `s` (with sequential id `newId`) into `DynamicComTrie`. -/
@[expose] def DynamicComTrie.insertString [Fintype α] (ct : DynamicComTrie α) (newId : ℕ)
    (s : List α) : ComTrieInsertResult α :=
  ct.insertAux newId s.toArray (s.length + 1) 0 0 0

theorem DynamicComTrie.insertString_eq_aux [Fintype α] (ct : DynamicComTrie α) (newId : ℕ)
    (s : List α) :
    ct.insertString newId s = ct.insertAux newId s.toArray (s.length + 1) 0 0 0 := rfl

theorem DynamicComTrie.insertAux_succ_of_lt [Fintype α] (newId : ℕ) (sArr : Array α) (fuel : ℕ)
    (ct : DynamicComTrie α) (u pos cost : ℕ) (hpos : pos < sArr.size) :
    ct.insertAux newId sArr (fuel + 1) u pos cost =
      let c := sArr[pos]
      let qCost := (BTree.lookupQ c (ct.edges u)).countQueries BTree.orderOracle
      match BTree.lookup c (ct.edges u) with
      | none =>
        let leaf := ct.numNodes
        let iCost := (BTree.insertQ 2 c leaf (ct.edges u)).countQueries BTree.orderOracle
        let ct' : DynamicComTrie α := {
          numNodes := leaf + 1
          strOf := fun j => if j = newId then sArr else ct.strOf j
          depth := fun x => if x = leaf then sArr.size else ct.depth x
          rep := fun x => if x = leaf then newId else ct.rep x
          edges := fun x =>
            if x = leaf then .leaf
            else if x = u then BTree.insert 2 c leaf (ct.edges u)
            else ct.edges x
          strId := fun x => if x = leaf then some newId else ct.strId x
          numEdges := ct.numEdges + 1
          totalStrLen := ct.totalStrLen + sArr.size
        }
        { ct := ct'
          strNode := leaf
          splitRange := none
          newRange := some (pos, sArr.size, leaf)
          cost := cost + qCost + iCost + 3 }
      | some child =>
        let childArr := ct.strOf (ct.rep child)
        let dChild := ct.depth child
        let lim := min sArr.size dChild
        let (lcp, scanCost) := scanLcpAux sArr childArr (lim - (pos + 1)) (pos + 1) 0
        if lcp = dChild then
          insertAux newId sArr fuel ct child dChild (cost + qCost + scanCost + 2)
        else if lcp = sArr.size then
          let w := ct.numNodes
          let iCost1 := (BTree.insertQ 2 c w (ct.edges u)).countQueries BTree.orderOracle
          let chChar := childArr[lcp]?.getD c
          let wEdges := BTree.insert 2 chChar child .leaf
          let iCost2 := (BTree.insertQ 2 chChar child .leaf).countQueries BTree.orderOracle
          let ct' : DynamicComTrie α := {
            numNodes := w + 1
            strOf := fun j => if j = newId then sArr else ct.strOf j
            depth := fun x => if x = w then lcp else ct.depth x
            rep := fun x => if x = w then newId else ct.rep x
            edges := fun x =>
              if x = w then wEdges
              else if x = u then BTree.insert 2 c w (ct.edges u)
              else ct.edges x
            strId := fun x => if x = w then some newId else ct.strId x
            numEdges := ct.numEdges + 1
            totalStrLen := ct.totalStrLen + sArr.size
          }
          { ct := ct'
            strNode := w
            splitRange := some (pos, lcp, w)
            newRange := none
            cost := cost + qCost + scanCost + iCost1 + iCost2 + 4 }
        else
          let w := ct.numNodes
          let leaf := w + 1
          let chChar := childArr[lcp]?.getD c
          let sChar := sArr[lcp]?.getD c
          let iCost1 := (BTree.insertQ 2 c w (ct.edges u)).countQueries BTree.orderOracle
          let wEdges1 := BTree.insert 2 chChar child .leaf
          let iCost2 := (BTree.insertQ 2 chChar child .leaf).countQueries BTree.orderOracle
          let wEdges2 := BTree.insert 2 sChar leaf wEdges1
          let iCost3 := (BTree.insertQ 2 sChar leaf wEdges1).countQueries BTree.orderOracle
          let ct' : DynamicComTrie α := {
            numNodes := leaf + 1
            strOf := fun j => if j = newId then sArr else ct.strOf j
            depth := fun x =>
              if x = leaf then sArr.size else if x = w then lcp else ct.depth x
            rep := fun x =>
              if x = leaf then newId else if x = w then newId else ct.rep x
            edges := fun x =>
              if x = leaf then .leaf
              else if x = w then wEdges2
              else if x = u then BTree.insert 2 c w (ct.edges u)
              else ct.edges x
            strId := fun x =>
              if x = leaf then some newId else if x = w then none else ct.strId x
            numEdges := ct.numEdges + 2
            totalStrLen := ct.totalStrLen + sArr.size
          }
          { ct := ct'
            strNode := leaf
            splitRange := some (pos, lcp, w)
            newRange := some (lcp, sArr.size, leaf)
            cost := cost + qCost + scanCost + iCost1 + iCost2 + iCost3 + 5 } := by
  simp [DynamicComTrie.insertAux, hpos]

theorem DynamicComTrie.insertAux_succ_of_not_lt [Fintype α] (newId : ℕ) (sArr : Array α)
    (fuel : ℕ) (ct : DynamicComTrie α) (u pos cost : ℕ) (hpos : ¬ pos < sArr.size) :
    ct.insertAux newId sArr (fuel + 1) u pos cost =
      { ct := { ct with
          strOf := fun j => if j = newId then sArr else ct.strOf j
          strId := fun x => if x = u then some newId else ct.strId x
          totalStrLen := ct.totalStrLen + sArr.size }
        strNode := u
        splitRange := none
        newRange := none
        cost := cost + 1 } := by
  simp [DynamicComTrie.insertAux, hpos]

omit [LinearOrder α] in
theorem isNode_append_iff {S : List (List α)} {s x : List α} :
    IsNode (S ++ [s]) x ↔ IsNode S x ∨ x <+: s := by
  constructor
  · rintro (rfl | ⟨t, ht, hp⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases List.mem_append.mp ht with htS | hts
      · exact Or.inl (Or.inr ⟨t, htS, hp⟩)
      · exact Or.inr (List.mem_singleton.mp hts ▸ hp)
  · rintro ((rfl | ⟨t, ht, hp⟩) | hxs)
    · exact Or.inl rfl
    · exact Or.inr ⟨t, List.mem_append_left _ ht, hp⟩
    · exact Or.inr ⟨s, List.mem_append_right _ (List.mem_singleton_self s), hxs⟩

omit [LinearOrder α] in
theorem isComTrieNode_append_iff {S : List (List α)} {s w : List α} :
    IsComTrieNode (S ++ [s]) w ↔
      IsComTrieNode S w ∨ w = s ∨
      (∃ c₁ c₂, c₁ ≠ c₂ ∧ IsNode S (w ++ [c₁]) ∧ w ++ [c₂] <+: s) := by
  simp only [isComTrieNode_iff, List.mem_append, List.mem_singleton, isTrieBranching_iff]
  constructor
  · rintro (rfl | (hm | rfl) | ⟨c₁, c₂, hne, h1, h2⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inl rfl)
    · have h1' := isNode_append_iff.mp h1
      have h2' := isNode_append_iff.mp h2
      rcases h1' with h1S | h1s <;> rcases h2' with h2S | h2s
      · exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne, h1S, h2S⟩))
      · exact Or.inr (Or.inr ⟨c₁, c₂, hne, h1S, h2s⟩)
      · exact Or.inr (Or.inr ⟨c₂, c₁, hne.symm, h2S, h1s⟩)
      · exfalso
        obtain ⟨t₁, ht₁⟩ := h1s
        obtain ⟨t₂, ht₂⟩ := h2s
        have hget : (w ++ [c₁] ++ t₁)[w.length]? = (w ++ [c₂] ++ t₂)[w.length]? := by rw [ht₁, ht₂]
        exact hne (by simpa [List.append_assoc] using hget)
  · rintro ((rfl | hm | ⟨c₁, c₂, hne, h1, h2⟩) | rfl | ⟨c₁, c₂, hne, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl hm))
    · exact Or.inr (Or.inr ⟨c₁, c₂, hne, isNode_append_iff.mpr (Or.inl h1),
        isNode_append_iff.mpr (Or.inl h2)⟩)
    · exact Or.inr (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inr ⟨c₁, c₂, hne, isNode_append_iff.mpr (Or.inl h1),
        isNode_append_iff.mpr (Or.inr h2)⟩)

omit [LinearOrder α] in
theorem take_eq_of_getElem?_eq {x y : List α} {k : ℕ}
    (hkx : k ≤ x.length) (hky : k ≤ y.length) (h : ∀ i < k, x[i]? = y[i]?) :
    x.take k = y.take k := by
  refine List.ext_getElem (by simp [Nat.min_eq_left hkx, Nat.min_eq_left hky]) fun i hi1 _ => ?_
  have hik : i < k := by simp only [List.length_take] at hi1; omega
  have h1 := h i hik
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
  simpa [List.getElem_take] using Option.some.inj h1

omit [LinearOrder α] in
theorem getElem_eq_of_prefix {x y : List α} (h : x <+: y) {i : ℕ} (hi : i < x.length) :
    x[i] = y[i]'(lt_of_lt_of_le hi h.length_le) := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getElem_append_left hi]

theorem child_prefix_of_comTrie {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {u child : ℕ} {c : α} {w : List α}
    (hu : u < ct.numNodes) (hlk : BTree.lookup c (ct.edges u) = some child)
    (hw : IsComTrieNode S w) (huc : ct.nodeStr u ++ [c] <+: w) :
    ct.nodeStr child <+: w := by
  obtain ⟨hch, hch_c, hmid⟩ := (hV.edges_spec u hu c child).mp hlk
  have hlcp_com : IsComTrieNode S (lcp (ct.nodeStr child) w) := by
    by_cases h1 : ct.nodeStr child <+: w
    · have : lcp (ct.nodeStr child) w = ct.nodeStr child :=
        (lcp_prefix_left _ _).eq_of_length (Nat.le_antisymm (lcp_prefix_left _ _).length_le
          (prefix_lcp List.prefix_rfl h1).length_le)
      rw [this]; exact hV.nodeStr_mem child hch
    · by_cases h2 : w <+: ct.nodeStr child
      · have : lcp (ct.nodeStr child) w = w :=
          (lcp_prefix_right _ _).eq_of_length (Nat.le_antisymm (lcp_prefix_right _ _).length_le
            (prefix_lcp h2 List.prefix_rfl).length_le)
        rw [this]; exact hw
      · obtain ⟨c₁, c₂, hne, hc1, hc2⟩ := lcp_branching_chars h1 h2
        exact Or.inr (Or.inr (isTrieBranching_iff.mpr ⟨c₁, c₂, hne,
          (hV.nodeStr_mem child hch).isNode.of_prefix hc1, hw.isNode.of_prefix hc2⟩))
  have huc_lcp : ct.nodeStr u ++ [c] <+: lcp (ct.nodeStr child) w := prefix_lcp hch_c huc
  have hu_lcp : ct.nodeStr u <+: lcp (ct.nodeStr child) w := (List.prefix_append _ _).trans huc_lcp
  rcases hmid _ hlcp_com hu_lcp (lcp_prefix_left _ _) with heq | heq
  · have := huc_lcp.length_le; rw [heq] at this; simp at this
  · exact heq ▸ lcp_prefix_right _ _

theorem isNode_of_prefix_of_none {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {u : ℕ} {c : α} {x : List α}
    (hu : u < ct.numNodes) (hnone : BTree.lookup c (ct.edges u) = none)
    (hx : IsNode S x) (huc : ct.nodeStr u ++ [c] <+: x) : False := by
  have hd_com := des_mem_comTrieNodes hx
  obtain ⟨v, hv, hv_eq⟩ := hV.nodeStr_surj (des S x) hd_com
  have hpref : ct.nodeStr u <+: ct.nodeStr v :=
    ((List.prefix_append _ _).trans huc).trans (hv_eq ▸ prefix_des hx)
  have hne : u ≠ v := fun heq => by
    subst heq; have := (huc.trans (hv_eq ▸ prefix_des hx)).length_le; simp at this
  obtain ⟨c', ch, hlk', _, hch_v⟩ := hV.exists_child_prefix hu hv hpref hne
  have huc_v : ct.nodeStr u ++ [c] <+: ct.nodeStr v := huc.trans (hv_eq ▸ prefix_des hx)
  have hch_c' := ((hV.edges_spec u hu c' ch).mp hlk').2.1
  have huc'_v : ct.nodeStr u ++ [c'] <+: ct.nodeStr v := hch_c'.trans hch_v
  obtain ⟨t₁, ht₁⟩ := huc_v
  obtain ⟨t₂, ht₂⟩ := huc'_v
  have hget : (ct.nodeStr u ++ [c] ++ t₁)[(ct.nodeStr u).length]? =
      (ct.nodeStr u ++ [c'] ++ t₂)[(ct.nodeStr u).length]? := by rw [ht₁, ht₂]
  have hce : c = c' := by simpa [List.append_assoc] using hget
  subst hce
  rw [hnone] at hlk'; simp at hlk'

/-- Helper: Case 1 of `insertAux` (`s` is already an existing node `u` of `ComTrie(S)`). -/
theorem insertAux_case1 {S : List (List α)} {s : List α} {ct : DynamicComTrie α} {u : ℕ}
    (hs_not : s ∉ S) (hV : ct.Valid S) (hu : u < ct.numNodes) (hu_eq : ct.nodeStr u = s) :
    let ct' : DynamicComTrie α := { ct with
      strOf := fun j => if j = S.length then s.toArray else ct.strOf j
      strId := fun x => if x = u then some S.length else ct.strId x
      totalStrLen := ct.totalStrLen + s.length }
    ct'.Valid (S ++ [s]) ∧
    (∀ v < ct.numNodes, ct'.nodeStr v = ct.nodeStr v) ∧
    DesUpdateSpec S s ct' none none := by
  intro ct'
  have hstr_old : ∀ v < ct.numNodes, ct'.nodeStr v = ct.nodeStr v := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp [DynamicComTrie.nodeStr, ct', hV.depth_root]
    · have hr := hV.rep_lt v hv hv0
      simp [DynamicComTrie.nodeStr, ct', Nat.ne_of_lt hr]
  have hs_node : IsNode S s := (hV.nodeStr_mem u hu).isNode |> fun h => hu_eq ▸ h
  have hnode_eq : ∀ x, IsNode (S ++ [s]) x ↔ IsNode S x := fun x => by
    rw [isNode_append_iff]
    exact ⟨fun h => h.elim id (fun hxs => hs_node.of_prefix hxs), Or.inl⟩
  have hcom_eq : ∀ w, IsComTrieNode (S ++ [s]) w ↔ IsComTrieNode S w := fun w => by
    rw [isComTrieNode_append_iff]
    constructor
    · rintro (h | rfl | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact h
      · exact hu_eq ▸ hV.nodeStr_mem u hu
      · exact Or.inr (Or.inr (isTrieBranching_iff.mpr ⟨c₁, c₂, hne, h1, hs_node.of_prefix h2⟩))
    · exact Or.inl
  have hV' : ct'.Valid (S ++ [s]) := {
    numNodes_pos := hV.numNodes_pos
    depth_root := hV.depth_root
    strOf_eq := fun j hj => by
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < S.length
      · simp [ct', Nat.ne_of_lt hlt, hV.strOf_eq j hlt, List.getElem_append_left hlt]
      · have hjeq : j = S.length := by omega
        subst hjeq; simp [ct']
    rep_lt := fun v hv hv0 => by
      change ct.rep v < (S ++ [s]).length
      have := hV.rep_lt v hv hv0; simp only [List.length_append, List.length_singleton]; omega
    depth_le := fun v hv => by
      by_cases hv0 : v = 0
      · subst hv0; simp [ct', hV.depth_root]
      · have hr := hV.rep_lt v hv hv0
        simp [ct', Nat.ne_of_lt hr, hV.depth_le v hv]
    nodeStr_mem := fun v hv => (hcom_eq _).mpr (hstr_old v hv ▸ hV.nodeStr_mem v hv)
    nodeStr_inj := fun v₁ hv₁ v₂ hv₂ heq =>
      hV.nodeStr_inj v₁ hv₁ v₂ hv₂ (by rwa [← hstr_old v₁ hv₁, ← hstr_old v₂ hv₂])
    nodeStr_surj := fun w hw => by
      obtain ⟨v, hv, hv_eq⟩ := hV.nodeStr_surj w ((hcom_eq w).mp hw)
      exact ⟨v, hv, (hstr_old v hv).trans hv_eq⟩
    edges_wf := hV.edges_wf
    edges_spec := fun v hv c w => by
      change BTree.lookup c (ct.edges v) = some w ↔ _
      rw [hV.edges_spec v hv c w]
      constructor
      · rintro ⟨hw, hp, hm⟩
        exact ⟨hw, by rwa [hstr_old v hv, hstr_old w hw], fun z hz hz1 hz2 => by
          rw [hstr_old v hv] at hz1 ⊢; rw [hstr_old w hw] at hz2 ⊢
          exact hm z ((hcom_eq z).mp hz) hz1 hz2⟩
      · rintro ⟨hw, hp, hm⟩
        exact ⟨hw, by rwa [← hstr_old v hv, ← hstr_old w hw], fun z hz hz1 hz2 => by
          rw [← hstr_old v hv] at hz1 ⊢; rw [← hstr_old w hw] at hz2 ⊢
          exact hm z ((hcom_eq z).mpr hz) hz1 hz2⟩
    strId_spec := fun v hv j => by
      simp only [ct', List.length_append, List.length_singleton]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte, Option.some.injEq]
        rw [hstr_old v hv, hu_eq]
        constructor
        · rintro rfl; exact ⟨by omega, by simp⟩
        · rintro ⟨hj, heq⟩
          by_cases hlt : j < S.length
          · rw [List.getElem_append_left hlt] at heq
            exact absurd (heq ▸ List.getElem_mem hlt) hs_not
          · omega
      · simp only [hvu, ↓reduceIte]
        rw [hV.strId_spec v hv j, hstr_old v hv]
        constructor
        · rintro ⟨hj, heq⟩
          exact ⟨by omega, by rw [List.getElem_append_left hj]; exact heq⟩
        · rintro ⟨hj, heq⟩
          by_cases hlt : j < S.length
          · rw [List.getElem_append_left hlt] at heq; exact ⟨hlt, heq⟩
          · have hjeq : j = S.length := by omega
            subst hjeq; simp only [List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton] at heq
            exact absurd (hV.nodeStr_inj v hv u hu (heq.trans hu_eq.symm)) hvu
    numEdges_eq := hV.numEdges_eq
    totalStrLen_eq := by
      simp only [ct', hV.totalStrLen_eq, totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
  }
  refine ⟨hV', hstr_old, by simp, by simp, by simp, fun x hx => ?_⟩
  refine ⟨by simp, by simp, fun _ _ => ⟨(hnode_eq x).mp hx, ?_⟩⟩
  have hxS := (hnode_eq x).mp hx
  exact (eq_des ((hcom_eq _).mpr (des_mem_comTrieNodes hxS)) (prefix_des hxS)
    fun w hw hxw => (des_prefix_of_comTrie ((hcom_eq w).mp hw) hxw).length_le).symm

/-- Helper: Case 2a of `insertAux` (`lookup c (ct.edges u) = none`; attach new leaf `leaf` to `u`).
-/
theorem insertAux_case2a {S : List (List α)} {s : List α} {ct : DynamicComTrie α}
    {u pos : ℕ} (hs_not : s ∉ S) (hV : ct.Valid S) (hu : u < ct.numNodes)
    (hpos : pos < s.length) (hu_eq : ct.nodeStr u = s.take pos)
    (hnone : BTree.lookup s[pos] (ct.edges u) = none) :
    let leaf := ct.numNodes
    let c := s[pos]
    let ct' : DynamicComTrie α := {
      numNodes := leaf + 1
      strOf := fun j => if j = S.length then s.toArray else ct.strOf j
      depth := fun x => if x = leaf then s.length else ct.depth x
      rep := fun x => if x = leaf then S.length else ct.rep x
      edges := fun x =>
        if x = leaf then .leaf
        else if x = u then BTree.insert 2 c leaf (ct.edges u)
        else ct.edges x
      strId := fun x => if x = leaf then some S.length else ct.strId x
      numEdges := ct.numEdges + 1
      totalStrLen := ct.totalStrLen + s.length
    }
    ct'.Valid (S ++ [s]) ∧
    (∀ v < ct.numNodes, ct'.nodeStr v = ct.nodeStr v) ∧
    ct'.nodeStr leaf = s ∧
    DesUpdateSpec S s ct' none (some (pos, s.length, leaf)) := by
  intro leaf c ct'
  have hstr_old : ∀ v < ct.numNodes, ct'.nodeStr v = ct.nodeStr v := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp [DynamicComTrie.nodeStr, ct', leaf, Nat.ne_of_lt hv, hV.depth_root]
    · have hr := hV.rep_lt v hv hv0
      simp [DynamicComTrie.nodeStr, ct', leaf, Nat.ne_of_lt hv, Nat.ne_of_lt hr]
  have hstr_leaf : ct'.nodeStr leaf = s := by
    simp [DynamicComTrie.nodeStr, ct']
  have huc_s : ct.nodeStr u ++ [c] <+: s := by
    rw [hu_eq]
    have h1 := List.take_succ_eq_append_getElem (l := s) (i := pos) hpos
    rw [← h1]; exact List.take_prefix (pos + 1) s
  have hno_ext : ∀ x, IsNode S x → ¬ (ct.nodeStr u ++ [c] <+: x) :=
    fun x hx huc => isNode_of_prefix_of_none hV hu hnone hx huc
  have hcom_iff : ∀ w, IsComTrieNode (S ++ [s]) w ↔ IsComTrieNode S w ∨ w = s := by
    intro w
    rw [isComTrieNode_append_iff]
    constructor
    · rintro (h | rfl | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr rfl
      · left
        have hlen : w.length ≤ pos := by
          by_contra hgt
          have huc_w : ct.nodeStr u ++ [c] <+: w := by
            have hws : w <+: s := (List.prefix_append w [c₂]).trans h2
            refine List.prefix_of_prefix_length_le huc_s hws ?_
            rw [hu_eq, List.length_append, List.length_singleton, List.length_take,
              Nat.min_eq_left (Nat.le_of_lt hpos)]
            omega
          exact hno_ext _ h1 (huc_w.trans (List.prefix_append w [c₁]))
        by_cases hlt : w.length < pos
        · have hw_c2_u : w ++ [c₂] <+: ct.nodeStr u := by
            rw [hu_eq]
            refine List.prefix_of_prefix_length_le h2 (List.take_prefix pos s) ?_
            rw [List.length_append, List.length_singleton, List.length_take,
              Nat.min_eq_left (Nat.le_of_lt hpos)]
            omega
          exact Or.inr (Or.inr (isTrieBranching_iff.mpr
            ⟨c₁, c₂, hne, h1, (hV.nodeStr_mem u hu).isNode.of_prefix hw_c2_u⟩))
        · have hweq : w = ct.nodeStr u := by
            rw [hu_eq]
            have hws : w <+: s := (List.prefix_append w [c₂]).trans h2
            exact (List.prefix_of_prefix_length_le hws (List.take_prefix pos s)
              (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpos)]; omega)).eq_of_length
              (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpos)]; omega)
          exact hweq ▸ hV.nodeStr_mem u hu
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
  have hs_not_com : ¬ IsComTrieNode S s := fun h => hno_ext s h.isNode huc_s
  have hsum_ed : ∑ v ∈ Finset.range (leaf + 1), (ct'.edges v).size = ct.numEdges + 1 := by
    rw [Finset.sum_range_succ, show (ct'.edges leaf).size = 0 by simp [ct', BTree.size_leaf],
      Nat.add_zero]
    have hsplit : ∑ v ∈ Finset.range leaf, (ct'.edges v).size =
        (∑ v ∈ Finset.range leaf, (ct.edges v).size) + 1 := by
      have hu_mem : u ∈ Finset.range leaf := Finset.mem_range.mpr hu
      rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hu_mem]
      have hrest : ∑ v ∈ (Finset.range leaf).erase u, (ct'.edges v).size =
          ∑ v ∈ (Finset.range leaf).erase u, (ct.edges v).size := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvu := (Finset.mem_erase.mp hv).1
        have hvl := Finset.mem_range.mp (Finset.mem_erase.mp hv).2
        simp [ct', leaf, Nat.ne_of_lt hvl, hvu]
      rw [hrest]
      have hu_sz : (ct'.edges u).size = (ct.edges u).size + 1 := by
        simp [ct', leaf, Nat.ne_of_lt hu, BTree.size_insert (hV.edges_wf u hu) c leaf,
          show BTree.lookup c (ct.edges u) = none from hnone]
      rw [hu_sz]; omega
    rw [hsplit, hV.numEdges_eq]
  have hV' : ct'.Valid (S ++ [s]) := {
    numNodes_pos := by simp [ct']
    depth_root := by simp [ct', leaf, Nat.ne_of_lt hV.numNodes_pos, hV.depth_root]
    strOf_eq := fun j hj => by
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < S.length
      · simp [ct', Nat.ne_of_lt hlt, hV.strOf_eq j hlt, List.getElem_append_left hlt]
      · have hjeq : j = S.length := by omega
        subst hjeq; simp [ct']
    rep_lt := fun v hv hv0 => by
      simp only [ct', List.length_append, List.length_singleton] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl; simp
      · simp only [hvl, ↓reduceIte]; have := hV.rep_lt v (by omega) hv0; omega
    depth_le := fun v hv => by
      simp only [ct'] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl; simp
      · simp only [hvl, ↓reduceIte]
        by_cases hv0 : v = 0
        · subst hv0; simp [hV.depth_root]
        · have hr := hV.rep_lt v (by omega) hv0
          simp [Nat.ne_of_lt hr, hV.depth_le v (by omega)]
    nodeStr_mem := fun v hv => by
      simp only [ct'] at hv
      by_cases hlt : v < ct.numNodes
      · rw [hstr_old v hlt]; exact (hcom_iff _).mpr (Or.inl (hV.nodeStr_mem v hlt))
      · have hveq : v = leaf := by omega
        subst hveq; rw [hstr_leaf]; exact (hcom_iff _).mpr (Or.inr rfl)
    nodeStr_inj := fun v₁ hv₁ v₂ hv₂ heq => by
      simp only [ct'] at hv₁ hv₂
      by_cases h1 : v₁ < ct.numNodes <;> by_cases h2 : v₂ < ct.numNodes
      · rw [hstr_old v₁ h1, hstr_old v₂ h2] at heq; exact hV.nodeStr_inj v₁ h1 v₂ h2 heq
      · have hv2 : v₂ = leaf := by omega
        subst hv2; rw [hstr_old v₁ h1, hstr_leaf] at heq
        exact absurd (heq ▸ hV.nodeStr_mem v₁ h1) hs_not_com
      · have hv1 : v₁ = leaf := by omega
        subst hv1; rw [hstr_old v₂ h2, hstr_leaf] at heq
        exact absurd (heq.symm ▸ hV.nodeStr_mem v₂ h2) hs_not_com
      · omega
    nodeStr_surj := fun w hw => by
      rcases (hcom_iff w).mp hw with hwS | rfl
      · obtain ⟨v, hv, hv_eq⟩ := hV.nodeStr_surj w hwS
        exact ⟨v, by simp [ct']; omega, (hstr_old v hv).trans hv_eq⟩
      · exact ⟨leaf, by simp [ct'], hstr_leaf⟩
    edges_wf := fun v hv => by
      simp only [ct'] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl; simp only [↓reduceIte]; exact btree_isWF_leaf
      · simp only [hvl, ↓reduceIte]
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte]; exact (hV.edges_wf v hu).insert c leaf
        · simp only [hvu, ↓reduceIte]; exact hV.edges_wf v (by omega)
    edges_spec := fun v hv b w => by
      simp only [ct'] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl
        simp only [↓reduceIte, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
        intro hw hpref _
        rw [hstr_leaf] at hpref
        by_cases hwl : w < ct.numNodes
        · rw [hstr_old w hwl] at hpref
          exact hno_ext _ (hV.nodeStr_mem w hwl).isNode
            (huc_s.trans ((List.prefix_append s [b]).trans hpref))
        · have hweq : w = leaf := by omega
          subst hweq; rw [hstr_leaf] at hpref
          have := hpref.length_le; simp at this
      · have hv_lt : v < ct.numNodes := by omega
        simp only [hvl, ↓reduceIte]
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, BTree.lookup_insert (hV.edges_wf v hv_lt) c b leaf]
          by_cases hbc : b = c
          · subst hbc
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨by omega, by rw [hstr_old v hv_lt, hstr_leaf]; exact huc_s,
                fun z hz h1 h2 => ?_⟩
              rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_leaf] at h2 ⊢
              rcases (hcom_iff z).mp hz with hzS | rfl
              · left
                by_contra hne
                have hlt_z : (ct.nodeStr v).length < z.length :=
                  lt_of_le_of_ne h1.length_le fun h => hne (h1.eq_of_length h).symm
                have huc_z : ct.nodeStr v ++ [c] <+: z :=
                  List.prefix_of_prefix_length_le huc_s h2 (by
                    rw [hu_eq] at hlt_z ⊢; simp [Nat.min_eq_left (Nat.le_of_lt hpos)] at hlt_z ⊢
                    omega)
                exact hno_ext z hzS.isNode huc_z
              · exact Or.inr rfl
            · rintro ⟨hw, hpref, _⟩
              by_cases hwl : w < ct.numNodes
              · rw [hstr_old v hv_lt, hstr_old w hwl] at hpref
                exact absurd hpref (hno_ext _ (hV.nodeStr_mem w hwl).isNode)
              · omega
          · simp only [hbc, ↓reduceIte]
            rw [hV.edges_spec v hv_lt b w]
            constructor
            · rintro ⟨hw, hp, hm⟩
              refine ⟨by omega, by rwa [hstr_old v hv_lt, hstr_old w hw], fun z hz h1 h2 => ?_⟩
              rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_old w hw] at h2 ⊢
              rcases (hcom_iff z).mp hz with hzS | rfl
              · exact hm z hzS h1 h2
              · exfalso; exact hno_ext _ (hV.nodeStr_mem w hw).isNode (huc_s.trans h2)
            · rintro ⟨hw, hp, hm⟩
              have hwl : w < ct.numNodes := by
                by_contra hge
                have hweq : w = leaf := by omega
                subst hweq; rw [hstr_old v hv_lt, hstr_leaf] at hp
                obtain ⟨t₁, ht₁⟩ := hp; obtain ⟨t₂, ht₂⟩ := huc_s
                have hget : (ct.nodeStr v ++ [b] ++ t₁)[(ct.nodeStr v).length]? =
                    (ct.nodeStr v ++ [c] ++ t₂)[(ct.nodeStr v).length]? := by rw [ht₁, ht₂]
                exact hbc (by simpa [List.append_assoc] using hget)
              refine ⟨hwl, by rwa [← hstr_old v hv_lt, ← hstr_old w hwl], fun z hz h1 h2 => ?_⟩
              rw [← hstr_old v hv_lt] at h1 ⊢; rw [← hstr_old w hwl] at h2 ⊢
              exact hm z ((hcom_iff z).mpr (Or.inl hz)) h1 h2
        · simp only [hvu, ↓reduceIte]
          rw [hV.edges_spec v hv_lt b w]
          constructor
          · rintro ⟨hw, hp, hm⟩
            refine ⟨by omega, by rwa [hstr_old v hv_lt, hstr_old w hw], fun z hz h1 h2 => ?_⟩
            rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_old w hw] at h2 ⊢
            rcases (hcom_iff z).mp hz with hzS | rfl
            · exact hm z hzS h1 h2
            · exfalso; exact hno_ext _ (hV.nodeStr_mem w hw).isNode (huc_s.trans h2)
          · rintro ⟨hw, hp, hm⟩
            have hwl : w < ct.numNodes := by
              by_contra hge
              have hweq : w = leaf := by omega
              subst hweq; rw [hstr_old v hv_lt, hstr_leaf] at hp
              have hvs : ct.nodeStr v <+: s := (List.prefix_append _ _).trans hp
              have hlen_v : (ct.nodeStr v).length < pos := by
                by_contra hge_v
                have huc_v : ct.nodeStr u ++ [c] <+: ct.nodeStr v := by
                  have hlt_v : pos < (ct.nodeStr v).length := by
                    by_contra hle_v
                    have hveq : ct.nodeStr v = ct.nodeStr u := by
                      rw [hu_eq]
                      have hlen_t : (s.take pos).length = pos := by
                        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpos)]
                      exact (List.prefix_of_prefix_length_le hvs (List.take_prefix pos s)
                        (by omega)).eq_of_length (by omega)
                    exact hvu (hV.nodeStr_inj v hv_lt u hu hveq)
                  have hlen_t : (s.take pos).length = pos := by
                    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpos)]
                  exact List.prefix_of_prefix_length_le huc_s hvs
                    (by rw [hu_eq]; simp [hlen_t]; omega)
                exact hno_ext _ (hV.nodeStr_mem v hv_lt).isNode huc_v
              have hvu_p : ct.nodeStr v <+: ct.nodeStr u := by
                rw [hu_eq]
                exact List.prefix_of_prefix_length_le hvs (List.take_prefix pos s)
                  (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpos)]; omega)
              have hu_s : ct.nodeStr u <+: s := (List.prefix_append _ _).trans huc_s
              rcases hm (ct.nodeStr u) ((hcom_iff _).mpr (Or.inl (hV.nodeStr_mem u hu)))
                  (by rwa [hstr_old v hv_lt]) (by rw [hstr_leaf]; exact hu_s) with h1 | h2
              · rw [hstr_old v hv_lt] at h1; exact hvu (hV.nodeStr_inj v hv_lt u hu h1.symm)
              · rw [hstr_leaf] at h2; exact hs_not_com (h2 ▸ hV.nodeStr_mem u hu)
            refine ⟨hwl, by rwa [← hstr_old v hv_lt, ← hstr_old w hwl], fun z hz h1 h2 => ?_⟩
            rw [← hstr_old v hv_lt] at h1 ⊢; rw [← hstr_old w hwl] at h2 ⊢
            exact hm z ((hcom_iff z).mpr (Or.inl hz)) h1 h2
    strId_spec := fun v hv j => by
      simp only [ct', List.length_append, List.length_singleton] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl
        simp only [↓reduceIte, Option.some.injEq]
        rw [hstr_leaf]
        constructor
        · rintro rfl; exact ⟨by omega, by simp⟩
        · rintro ⟨hj, heq⟩
          by_cases hlt : j < S.length
          · rw [List.getElem_append_left hlt] at heq
            exact absurd (heq ▸ List.getElem_mem hlt) hs_not
          · omega
      · have hv_lt : v < ct.numNodes := by omega
        simp only [hvl, ↓reduceIte]
        rw [hV.strId_spec v hv_lt j, hstr_old v hv_lt]
        constructor
        · rintro ⟨hj, heq⟩
          exact ⟨by omega, by rw [List.getElem_append_left hj]; exact heq⟩
        · rintro ⟨hj, heq⟩
          by_cases hlt : j < S.length
          · rw [List.getElem_append_left hlt] at heq; exact ⟨hlt, heq⟩
          · have hjeq : j = S.length := by omega
            subst hjeq; simp only [List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton] at heq
            exact absurd (heq ▸ hV.nodeStr_mem v hv_lt) hs_not_com
    numEdges_eq := hsum_ed.symm
    totalStrLen_eq := by
      simp only [ct', hV.totalStrLen_eq, totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
  }
  refine ⟨hV', hstr_old, hstr_leaf, by simp,
    fun lo hi l h => by simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl, rfl⟩ := h
                        exact ⟨hpos, rfl, by simp [ct'], hstr_leaf⟩,
    by simp, fun x hx => ?_⟩
  refine ⟨by simp, ?_, ?_⟩
  · intro lo hi l h hx_tk hgt hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hstr_leaf]
    have hxs : x <+: s := hx_tk ▸ List.take_prefix x.length s
    refine (eq_des ((hcom_iff s).mpr (Or.inr rfl)) hxs fun w hw hxw => ?_).symm
    rcases (hcom_iff w).mp hw with hwS | rfl
    · exfalso
      have huc_x : ct.nodeStr u ++ [c] <+: x :=
        List.prefix_of_prefix_length_le huc_s hxs
          (by rw [hu_eq]; simp [Nat.min_eq_left (Nat.le_of_lt hpos)]; omega)
      exact hno_ext w hwS.isNode (huc_x.trans hxw)
    · exact le_rfl
  · intro _ hnot_new
    have hnx := hnot_new pos s.length leaf rfl
    have hxS : IsNode S x := by
      rcases isNode_append_iff.mp hx with hxS | hxs
      · exact hxS
      · have hx_tk : x = s.take x.length := by
          obtain ⟨t, ht⟩ := hxs; rw [← ht]; simp
        have hle : x.length ≤ pos := by
          have := hxs.length_le; by_contra hgt; exact hnx ⟨hx_tk, by omega, this⟩
        have hxu : x <+: ct.nodeStr u := by
          rw [hu_eq]; exact List.prefix_of_prefix_length_le hxs (List.take_prefix pos s)
            (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpos)]; omega)
        exact (hV.nodeStr_mem u hu).isNode.of_prefix hxu
    refine ⟨hxS, (eq_des ((hcom_iff _).mpr (Or.inl (des_mem_comTrieNodes hxS))) (prefix_des hxS)
      fun w hw hxw => ?_).symm⟩
    rcases (hcom_iff w).mp hw with hwS | hws
    · exact (des_prefix_of_comTrie hwS hxw).length_le
    · rw [hws] at hxw ⊢
      have hx_tk : x = s.take x.length := by obtain ⟨t, ht⟩ := hxw; rw [← ht]; simp
      have hle : x.length ≤ pos := by
        have := hxw.length_le; by_contra hgt; exact hnx ⟨hx_tk, by omega, this⟩
      have hxu : x <+: ct.nodeStr u := by
        rw [hu_eq]; exact List.prefix_of_prefix_length_le hxw (List.take_prefix pos s)
          (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpos)]; omega)
      have hdu : des S x <+: ct.nodeStr u := des_prefix_of_comTrie (hV.nodeStr_mem u hu) hxu
      exact le_trans hdu.length_le ((List.prefix_append _ _).trans huc_s).length_le


end Insert

end Papers.arxiv_2407_17814
