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

public import Papers.arxiv_2407_17814.SuffixTreeComHelpers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Compacted-Trie Deletion Helpers and Node Contraction (`contractComNode`)

Updates the induced compacted trie (`ComTrieValid S → ComTrieValid (S.erase i)`) in worst-case
`O(|S_i| + log σ)` time before Phase 2 removes the suffixes of `S_i` from `STree`
(`main.tex:899–940`).

## Main definitions

* `ConcreteSTree.clearTrieAncestors`: clears `inTrie`/`desPtr` along the `parent` chain up to
  `stopNode`.
* `ConcreteSTree.contractComNode`: contracts a single non-root degree-1 non-string node out of
  `ComTrie` in `O(depth w + log σ)`.
* `ConcreteSTree.comTrieDelete`: full Phase 1 compacted-trie deletion (`O(|S_i| + log σ)`).

## Main results

* `btree_toList_eq_singleton_of_size_one`, `btree_exists_two_of_two_le_size`: size-1 and
  size-`≥ 2` `BTree` structural witnesses.
* `ConcreteSTree.comTrieDelete_spec`: upgrades `ComTrieValid S` to `ComTrieValid (S.erase i)` while
  preserving `CoreValidRep (activeOcc S) ∅` in worst-case `O(|S_i| + log σ)` time.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section ComTrieContract

variable {α : Type} [LinearOrder α]

/-! ## `BTree` Size-1 and Size-`≥ 2` Helpers -/

/-- A well-formed `BTree` of size `1` has a unique `(k, v)` entry in `toList` and `lookup`. -/
theorem btree_toList_eq_singleton_of_size_one {tr : BTree α ℕ} (h : BTree.IsWF 2 tr)
    (hsz : tr.size = 1) :
    ∃ k v, tr.toList = [(k, v)] ∧ BTree.lookup k tr = some v ∧
      ∀ k', k' ≠ k → BTree.lookup k' tr = none := by
  have hlen : tr.toList.length = 1 := by rw [BTree.length_toList, hsz]
  rcases htl : tr.toList with _ | ⟨⟨k, v⟩, rest⟩
  · rw [htl] at hlen; simp at hlen
  · cases rest with
    | cons _ _ => rw [htl] at hlen; simp at hlen
    | nil =>
      refine ⟨k, v, rfl, (btree_lookup_eq_some_iff h).mpr (by simp [htl]), fun k' hne => ?_⟩
      rcases hlk : BTree.lookup k' tr with _ | v'
      · rfl
      · have hm := (btree_lookup_eq_some_iff h).mp hlk
        rw [htl, List.mem_singleton] at hm
        exact absurd (congrArg Prod.fst hm) hne

/-- A well-formed `BTree` of size `≥ 2` has two entries with distinct keys. -/
theorem btree_exists_two_of_two_le_size {tr : BTree α ℕ} (h : BTree.IsWF 2 tr)
    (hsz : 2 ≤ tr.size) :
    ∃ k₁ v₁ k₂ v₂, k₁ ≠ k₂ ∧ BTree.lookup k₁ tr = some v₁ ∧ BTree.lookup k₂ tr = some v₂ := by
  have hlen : 2 ≤ tr.toList.length := by rw [BTree.length_toList]; exact hsz
  rcases htl : tr.toList with _ | ⟨⟨k₁, v₁⟩, rest⟩
  · rw [htl] at hlen; simp at hlen
  · rcases rest with _ | ⟨⟨k₂, v₂⟩, rest'⟩
    · rw [htl] at hlen; simp at hlen
    · have hnd : tr.keys.Nodup := by simpa [BTree.keys] using h.sorted.nodup_keys
      rw [BTree.keys, htl] at hnd
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      refine ⟨k₁, v₁, k₂, v₂, hnd.1.1,
        (btree_lookup_eq_some_iff h).mpr (by simp [htl]),
        (btree_lookup_eq_some_iff h).mpr (by simp [htl])⟩

/-- A well-formed `BTree` of size `0` is empty on all lookups. -/
theorem btree_lookup_none_of_size_zero {tr : BTree α ℕ} (h : BTree.IsWF 2 tr)
    (hsz : tr.size = 0) (k : α) : BTree.lookup k tr = none := by
  rcases hlk : BTree.lookup k tr with _ | v
  · rfl
  · exfalso
    have hm := (btree_lookup_eq_some_iff h).mp hlk
    have hlen : tr.toList.length = 0 := by rw [BTree.length_toList, hsz]
    rw [List.eq_nil_of_length_eq_zero hlen] at hm
    simp at hm

/-! ## `clearTrieAncestors` -/

/-- Walk `parent` upward from `v` while `v ≠ stopNode`, clearing `inTrie := false` and
`desPtr := 0`, returning `(st', steps)`. -/
@[expose] def ConcreteSTree.clearTrieAncestors (st : ConcreteSTree α) (stopNode : ℕ) :
    ℕ → ℕ → ConcreteSTree α × ℕ
  | 0, _ => (st, 0)
  | fuel + 1, v =>
    if v = stopNode then (st, 0)
    else
      let st1 : ConcreteSTree α := {
        st with
        inTrie := fun x => if x = v then false else st.inTrie x
        desPtr := fun x => if x = v then 0 else st.desPtr x
      }
      match st.parent v with
      | none => (st1, 1)
      | some u =>
        let (st2, steps) := st1.clearTrieAncestors stopNode fuel u
        (st2, steps + 1)

theorem ConcreteSTree.clearTrieAncestors_spec
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {stopNode : ℕ} (hstop : stopNode ∈ st.activeNodes) :
    ∀ fuel v, v ∈ st.activeNodes → label stopNode <+: label v →
      st.depth v - st.depth stopNode ≤ fuel →
      let (st', steps) := st.clearTrieAncestors stopNode fuel v
      steps ≤ st.depth v - st.depth stopNode ∧
      st'.CoreValidRep occ pending label sufList lN lL lC lLO lR ∧
      st'.activeNodes = st.activeNodes ∧ st'.activeStrIds = st.activeStrIds ∧
      st'.strArr = st.strArr ∧ st'.totalStrLen = st.totalStrLen ∧
      st'.depth = st.depth ∧ st'.parent = st.parent ∧ st'.edges = st.edges ∧
      st'.strNode = st.strNode ∧ st'.strId = st.strId ∧ st'.comEdges = st.comEdges ∧
      st'.comParent = st.comParent ∧ st'.numComEdges = st.numComEdges ∧
      (∀ x ∈ st.activeNodes,
        st'.inTrie x =
          if label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode
          then false else st.inTrie x) ∧
      (∀ x ∈ st.activeNodes,
        st'.desPtr x =
          if label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode
          then 0 else st.desPtr x) := by
  intro fuel
  induction fuel generalizing st with
  | zero =>
    intro v hv hpre hle
    have hveq : v = stopNode := hC.label_inj v hv stopNode hstop (by
      refine (hpre.eq_of_length ?_).symm
      rw [← hC.depth_eq v hv, ← hC.depth_eq stopNode hstop]
      have := hpre.length_le; rw [← hC.depth_eq v hv, ← hC.depth_eq stopNode hstop] at this; omega)
    subst hveq
    refine ⟨Nat.zero_le _, hC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro x hx
      have hnot : ¬ (label v <+: label x ∧ label x <+: label v ∧ x ≠ v) := fun ⟨h1, h2, hne⟩ =>
        hne (hC.label_inj x hx v hv (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)))
      simp [hnot]
    · intro x hx
      have hnot : ¬ (label v <+: label x ∧ label x <+: label v ∧ x ≠ v) := fun ⟨h1, h2, hne⟩ =>
        hne (hC.label_inj x hx v hv (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)))
      simp [hnot]
  | succ fuel ih =>
    intro v hv hpre hle
    simp only [ConcreteSTree.clearTrieAncestors]
    split_ifs with hvs
    · subst hvs
      refine ⟨Nat.zero_le _, hC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro x hx
        have hnot : ¬ (label v <+: label x ∧ label x <+: label v ∧ x ≠ v) := fun ⟨h1, h2, hne⟩ =>
          hne (hC.label_inj x hx v hv (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)))
        simp [hnot]
      · intro x hx
        have hnot : ¬ (label v <+: label x ∧ label x <+: label v ∧ x ≠ v) := fun ⟨h1, h2, hne⟩ =>
          hne (hC.label_inj x hx v hv (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)))
        simp [hnot]
    · have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have hnil := List.prefix_nil.mp (hC.label_root ▸ hpre)
        exact hvs (hC.label_inj 0 hv stopNode hstop (hC.label_root.trans hnil.symm))
      obtain ⟨u, hu, c, hpar, _⟩ := hC.parent_spec v hv hv0
      rw [hpar]; dsimp only
      obtain ⟨_, huv_p, hlt, hno⟩ := parent_no_between hC hv hv0 hpar
      have hsu : label stopNode <+: label u := hno stopNode hstop hpre (Ne.symm hvs)
      set st1 : ConcreteSTree α := {
        st with
        inTrie := fun x => if x = v then false else st.inTrie x
        desPtr := fun x => if x = v then 0 else st.desPtr x
      }
      have hC1 : st1.CoreValidRep occ pending label sufList lN lL lC lLO lR := {
        occ_bounds := hC.occ_bounds, root_mem := hC.root_mem, numActive_eq := hC.numActive_eq,
        lt_next := hC.lt_next, label_root := hC.label_root, depth_eq := hC.depth_eq,
        label_mem := hC.label_mem, label_inj := hC.label_inj, label_surj := hC.label_surj,
        edges_wf := hC.edges_wf, edges_spec := hC.edges_spec, parent_root := hC.parent_root,
        parent_spec := hC.parent_spec, slink_root := hC.slink_root, slink_spec := hC.slink_spec,
        sufDLL := hC.sufDLL, sufCount_eq := hC.sufCount_eq, sufList_mem := hC.sufList_mem,
        totalSuf_eq := hC.totalSuf_eq, lot_valid := hC.lot_valid, lotNodes_eq := hC.lotNodes_eq,
        lotLeaves_eq := hC.lotLeaves_eq, lotChildren_mem := hC.lotChildren_mem,
        numEdges_eq := hC.numEdges_eq
      }
      have hst1_u : st1.depth u = st.depth u := rfl
      have hst1_s : st1.depth stopNode = st.depth stopNode := rfl
      have hsu_dep : st.depth stopNode ≤ st.depth u := by
        rw [hC.depth_eq stopNode hstop, hC.depth_eq u hu]; exact hsu.length_le
      have hrec := ih hC1 hstop u hu hsu (by omega)
      rcases hcall : st1.clearTrieAncestors stopNode fuel u with ⟨st2, steps⟩
      rw [hcall] at hrec; dsimp only at hrec ⊢
      obtain ⟨hsteps, hC2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hin2, hdes2⟩ := hrec
      refine ⟨by omega, hC2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, ?_⟩
      · intro x hx
        rw [hin2 x hx]
        have hxv_iff : (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode) ↔
            x = v ∨ (label stopNode <+: label x ∧ label x <+: label u ∧ x ≠ stopNode) := by
          constructor
          · rintro ⟨h1', h2', h3'⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨h1', hno x hx h2' hxv, h3'⟩
          · rintro (rfl | ⟨h1', h2', h3'⟩)
            · exact ⟨hpre, List.prefix_rfl, hvs⟩
            · exact ⟨h1', h2'.trans huv_p, h3'⟩
        by_cases hxv : x = v
        · subst hxv
          have hnot_xu : ¬ (label x <+: label u) := fun hxu => by
            have := hxu.length_le; rw [← hC.depth_eq x hx, ← hC.depth_eq u hu] at this; omega
          simp [st1, hnot_xu, hpre, hvs]
        · have heq : (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode) ↔
              (label stopNode <+: label x ∧ label x <+: label u ∧ x ≠ stopNode) := by
            simpa [hxv] using hxv_iff
          simp [st1, hxv, heq]
      · intro x hx
        rw [hdes2 x hx]
        have hxv_iff : (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode) ↔
            x = v ∨ (label stopNode <+: label x ∧ label x <+: label u ∧ x ≠ stopNode) := by
          constructor
          · rintro ⟨h1', h2', h3'⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨h1', hno x hx h2' hxv, h3'⟩
          · rintro (rfl | ⟨h1', h2', h3'⟩)
            · exact ⟨hpre, List.prefix_rfl, hvs⟩
            · exact ⟨h1', h2'.trans huv_p, h3'⟩
        by_cases hxv : x = v
        · subst hxv
          have hnot_xu : ¬ (label x <+: label u) := fun hxu => by
            have := hxu.length_le; rw [← hC.depth_eq x hx, ← hC.depth_eq u hu] at this; omega
          simp [st1, hnot_xu, hpre, hvs]
        · have heq : (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode) ↔
              (label stopNode <+: label x ∧ label x <+: label u ∧ x ≠ stopNode) := by
            simpa [hxv] using hxv_iff
          simp [st1, hxv, heq]

/-! ## Compacted-Trie Node Contraction (`contractComNode`) -/

/-- Contract a single non-root degree-1 node `w` out of `ComTrie`, replacing edge `(p, w, d)` by
`(p, d)` and repointing `desPtr` along `(p, w]` to `d` in worst-case `O(depth w + log σ)`. -/
@[expose] def ConcreteSTree.contractComNode (st : ConcreteSTree α) (w : ℕ) :
    ConcreteSTree α × ℕ :=
  let p := (st.comParent w).getD 0
  match (st.comEdges w).toList, st.nodeChar w (st.depth p) with
  | [(_, d)], some cp =>
    let insCost := (BTree.insertQ 2 cp d (st.comEdges p)).countQueries BTree.orderOracle
    let (stP, pSteps) := st.paintAncestors p false d (st.depth w - st.depth p) w
    let st' : ConcreteSTree α := {
      stP with
      comParent := fun x =>
        if x = w then none else if x = d then some p else stP.comParent x
      comEdges := fun x =>
        if x = w then .leaf
        else if x = p then BTree.insert 2 cp d (stP.comEdges p)
        else stP.comEdges x
      numComEdges := stP.numComEdges - 1
    }
    (st', insCost + pSteps + 4)
  | _, _ => (st, 1)

/-- Intermediate compacted-trie invariant for `S'` with one redundant non-root degree-1 node `w`
scheduled for contraction by `contractComNode`. -/
structure ConcreteSTree.ComTrieWithRedundant (S' : ActiveSet α) (w : ℕ)
    (st : ConcreteSTree α) (label : ℕ → List α) : Prop where
  w_mem : w ∈ st.activeNodes
  w_ne_zero : w ≠ 0
  w_not_com : ¬ IsActiveComTrieNode S' (label w)
  w_size_one : (st.comEdges w).size = 1
  strNode_spec : ∀ j ∈ S'.ids, st.strNode j ∈ st.activeNodes ∧ label (st.strNode j) = S'.strOf j
  strId_spec : ∀ v ∈ st.activeNodes, ∀ j, st.strId v = some j ↔ j ∈ S'.ids ∧ label v = S'.strOf j
  inTrie_spec : ∀ v ∈ st.activeNodes, st.inTrie v = true ↔ IsActiveTrieNode S' (label v)
  desPtr_spec : ∀ v ∈ st.activeNodes, st.inTrie v = true →
    st.desPtr v ∈ st.activeNodes ∧
    (IsActiveComTrieNode S' (label (st.desPtr v)) ∨ st.desPtr v = w) ∧
    label v <+: label (st.desPtr v) ∧
    ∀ z, (IsActiveComTrieNode S' z ∨ z = label w) → label v <+: z →
      (label (st.desPtr v)).length ≤ z.length
  comEdges_wf : ∀ v ∈ st.activeNodes, BTree.IsWF 2 (st.comEdges v)
  comEdges_spec : ∀ u ∈ st.activeNodes, ∀ c v,
    BTree.lookup c (st.comEdges u) = some v ↔
      (IsActiveComTrieNode S' (label u) ∨ u = w) ∧
      v ∈ st.activeNodes ∧ (IsActiveComTrieNode S' (label v) ∨ v = w) ∧
      label u ++ [c] <+: label v ∧
      ∀ z, (IsActiveComTrieNode S' z ∨ z = label w) → label u <+: z → z <+: label v →
        z = label u ∨ z = label v
  comParent_root : st.comParent 0 = none
  comParent_spec : ∀ v ∈ st.activeNodes, v ≠ 0 → (IsActiveComTrieNode S' (label v) ∨ v = w) →
    ∃ u ∈ st.activeNodes, ∃ c, st.comParent v = some u ∧ BTree.lookup c (st.comEdges u) = some v
  comEdges_nonCom : ∀ u ∈ st.activeNodes, ¬ (IsActiveComTrieNode S' (label u) ∨ u = w) →
    st.comEdges u = .leaf
  numComEdges_eq : st.numComEdges = ∑ v ∈ st.activeNodes, (st.comEdges v).size

/-- Contraction of the redundant node `w` restores full `ComTrieValid S'` in
`≤ 4 * (Nat.log 2 σ + 1) + st.depth w + 4`. -/
theorem ConcreteSTree.contractComNode_spec [Fintype α] {S' : ActiveSet α} {w : ℕ}
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    (hR : st.ComTrieWithRedundant S' w label) :
    let (st', cost) := st.contractComNode w
    cost ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + st.depth w + 4 ∧
    st'.CoreValidRep occ pending label sufList lN lL lC lLO lR ∧
    st'.ComTrieValid S' label ∧
    st'.activeNodes = st.activeNodes ∧ st'.activeStrIds = st.activeStrIds ∧
    st'.strArr = st.strArr ∧ st'.totalStrLen = st.totalStrLen := by
  obtain ⟨cd, d, htl_w, hlk_wd, hlk_w_none⟩ :=
    btree_toList_eq_singleton_of_size_one (hR.comEdges_wf w hR.w_mem) hR.w_size_one
  obtain ⟨_, hd_mem, hd_com_or, hwd_ext, hmid_wd⟩ := (hR.comEdges_spec w hR.w_mem cd d).mp hlk_wd
  have hwd_pre : label w <+: label d := (List.prefix_append _ _).trans hwd_ext
  have hlen_wd : (label w).length < (label d).length := by
    have := hwd_ext.length_le; simp at this; omega
  have hdw : d ≠ w := fun h => by rw [h] at hlen_wd; omega
  have hd_com : IsActiveComTrieNode S' (label d) := hd_com_or.resolve_right hdw
  have hd0 : d ≠ 0 := fun h => by rw [h, hC.label_root] at hlen_wd; simp at hlen_wd
  obtain ⟨p, hp_mem, cp_old, hcp_w, hlk_pw⟩ :=
    hR.comParent_spec w hR.w_mem hR.w_ne_zero (Or.inr rfl)
  obtain ⟨hp_com_or, _, _, hpw_ext, hmid_pw⟩ := (hR.comEdges_spec p hp_mem cp_old w).mp hlk_pw
  have hpw_pre : label p <+: label w := (List.prefix_append _ _).trans hpw_ext
  have hlen_pw : (label p).length < (label w).length := by
    have := hpw_ext.length_le; simp at this; omega
  have hpw_ne : p ≠ w := fun h => by rw [h] at hlen_pw; omega
  have hp_com : IsActiveComTrieNode S' (label p) := hp_com_or.resolve_right hpw_ne
  have hpd_ne : p ≠ d := fun h => by rw [h] at hlen_pw; omega
  obtain ⟨cp, hnc_p, hpw_ext'⟩ := nodeChar_prefix_ext hC hp_mem hR.w_mem hpw_pre hpw_ne
  have hcp_eq : cp = cp_old := by
    obtain ⟨r₁, hr₁⟩ := hpw_ext'; obtain ⟨r₂, hr₂⟩ := hpw_ext
    have hget : (label p ++ [cp] ++ r₁)[(label p).length]? =
        (label p ++ [cp_old] ++ r₂)[(label p).length]? := by rw [hr₁, hr₂]
    simpa [List.append_assoc] using hget
  subst hcp_eq
  dsimp only [ConcreteSTree.contractComNode]
  simp only [hcp_w, Option.getD_some, htl_w, hnc_p]
  have hpaint := ConcreteSTree.paintAncestors_spec hC hp_mem false d
    (st.depth w - st.depth p) w hR.w_mem hpw_pre (le_refl _)
  rcases hpt : st.paintAncestors p false d (st.depth w - st.depth p) w with ⟨stP, pSteps⟩
  rw [hpt] at hpaint; dsimp only at hpaint ⊢
  obtain ⟨hpSteps, hCP, hpAct, hpIds, hpStr, hpTot, hpDep, hpPar, hpEdg, hpSN, hpSI, hpCE,
    hpCP, hpNCE, hpIn, hpDes⟩ := hpaint
  have hwf_p := hR.comEdges_wf p hp_mem
  have hcost_ins := btree_insertQ_cost_le hwf_p cp d
  have hsz_p : (BTree.insert 2 cp d (st.comEdges p)).size = (st.comEdges p).size := by
    rw [BTree.size_insert hwf_p cp d, hlk_pw]; simp
  -- Every `ComTrie(S')` node `z` with `label w <+: z` satisfies `label d <+: z`!
  have hdz_of_w : ∀ z, IsActiveComTrieNode S' z → label w <+: z → label d <+: z := by
    intro z hzc hwz
    have hzw_ne : z ≠ label w := fun h => hR.w_not_com (h ▸ hzc)
    have hlt_wz : (label w).length < z.length :=
      lt_of_le_of_ne hwz.length_le fun h => hzw_ne (hwz.eq_of_length h).symm
    obtain ⟨r, hr⟩ := hwz
    cases r with
    | nil => exfalso; rw [List.append_nil] at hr; exact hzw_ne hr.symm
    | cons b rest =>
      have hwb : label w ++ [b] <+: z := ⟨rest, by simpa [List.append_assoc] using hr⟩
      have hbc : b = cd := by
        by_contra hne
        have hbt : IsActiveTrieNode S' (label w ++ [b]) :=
          (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
            ((obs_suffix_tree_induced S').1 (mem_activeComTrieNodes_iff.mpr hzc)))).of_prefix hwb
        have hct : IsActiveTrieNode S' (label w ++ [cd]) :=
          (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
            ((obs_suffix_tree_induced S').1
              (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix hwd_ext
        exact hR.w_not_com (Or.inr (Or.inr ⟨b, cd, hne, hbt, hct⟩))
      subst b
      -- `label w ++ [cd]` is a prefix of both `label d` and `z`; if they diverge before `label d`,
      -- their LCP is branching in `Trie(S')` (hence in `ComTrie(S')`) strictly between `w` and `d`!
      by_contra hnot
      have hle_dz : (label d).length ≤ z.length := by
        by_contra hgt
        have hzd : z <+: label d := by
          -- Wait: if `z.length < (label d).length` and `z` diverges from `label d` at `k <
          -- z.length`,
          -- LCP is strictly between `w` and `d`; if `z <+: label d`, contradicts `hmid_wd`!
          by_contra hnotz
          have hna : ¬ ∀ k < z.length, z[k]? = (label d)[k]? := by
            intro hall; apply hnotz
            refine ⟨(label d).drop z.length, List.ext_getElem? fun k => ?_⟩
            by_cases hk : k < z.length
            · rw [List.getElem?_append_left hk, hall k hk]
            · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
          push Not at hna; classical
          set k := Nat.find hna; have hk := Nat.find_spec hna; change k < _ ∧ _ at hk
          set m := z.take k
          have htk : m = (label d).take k := List.ext_getElem? fun j => by
            by_cases hj : j < k
            · simp only [m, List.getElem?_take_of_lt hj]
              by_contra hneq; exact Nat.find_min hna hj ⟨by omega, hneq⟩
            · simp [m, show ¬ j < k by omega]
          have hwk : (label w ++ [cd]).length ≤ k := by
            by_contra hlt'
            have h1 : z[k]? = (label w ++ [cd])[k]? := by
              obtain ⟨r₁, hr₁⟩ := hwb; rw [← hr₁, List.getElem?_append_left (by omega)]
            have h2 : (label d)[k]? = (label w ++ [cd])[k]? := by
              obtain ⟨r₂, hr₂⟩ := hwd_ext; rw [← hr₂, List.getElem?_append_left (by omega)]
            exact hk.2 (h1.trans h2.symm)
          have hwm : label w ++ [cd] <+: m :=
            List.prefix_of_prefix_length_le hwb (List.take_prefix k z) (by simp [m] at hwk ⊢; omega)
          have hm_com : IsActiveComTrieNode S' m := by
            have hk2 : k < (label d).length := by omega
            set c₁ := z[k]'(hk.1); set c₂ := (label d)[k]'hk2
            have hcne : c₁ ≠ c₂ := fun h => hk.2 <|
              (List.getElem?_eq_getElem hk.1).trans
                ((congrArg some h).trans (List.getElem?_eq_getElem hk2).symm)
            have h1 : m ++ [c₁] <+: z := by
              have : z.take (k + 1) = m ++ [c₁] := List.take_succ_eq_append_getElem hk.1
              rw [← this]; exact List.take_prefix _ _
            have h2 : m ++ [c₂] <+: label d := by
              have : (label d).take (k + 1) = m ++ [c₂] := by
                rw [List.take_succ_eq_append_getElem hk2, ← htk]
              rw [← this]; exact List.take_prefix _ _
            exact Or.inr (Or.inr ⟨c₁, c₂, hcne,
              (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
                ((obs_suffix_tree_induced S').1
                  (mem_activeComTrieNodes_iff.mpr hzc)))).of_prefix h1,
              (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
                ((obs_suffix_tree_induced S').1
                  (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix h2⟩)
          rcases hmid_wd m (Or.inl hm_com) ((List.prefix_append _ _).trans hwm)
              (htk ▸ List.take_prefix k _) with h1 | h2
          · have := hwm.length_le; rw [h1] at this; simp at this
          · have := congrArg List.length h2; simp [m] at this; omega
        rcases hmid_wd z (Or.inl hzc) ((List.prefix_append _ _).trans hwb) hzd with h1 | h2
        · exact hzw_ne h1
        · rw [h2] at hgt; omega
      have hna : ¬ ∀ k < (label d).length, (label d)[k]? = z[k]? := by
        intro hall; apply hnot
        refine ⟨z.drop (label d).length, List.ext_getElem? fun k => ?_⟩
        by_cases hk : k < (label d).length
        · rw [List.getElem?_append_left hk, hall k hk]
        · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
      push Not at hna; classical
      set k := Nat.find hna; have hk := Nat.find_spec hna; change k < _ ∧ _ at hk
      set m := (label d).take k
      have htk : m = z.take k := List.ext_getElem? fun j => by
        by_cases hj : j < k
        · simp only [m, List.getElem?_take_of_lt hj]
          by_contra hneq; exact Nat.find_min hna hj ⟨by omega, hneq⟩
        · simp [m, show ¬ j < k by omega]
      have hwk : (label w ++ [cd]).length ≤ k := by
        by_contra hlt'
        have h1 : (label d)[k]? = (label w ++ [cd])[k]? := by
          obtain ⟨r₁, hr₁⟩ := hwd_ext; rw [← hr₁, List.getElem?_append_left (by omega)]
        have h2 : z[k]? = (label w ++ [cd])[k]? := by
          obtain ⟨r₂, hr₂⟩ := hwb; rw [← hr₂, List.getElem?_append_left (by omega)]
        exact hk.2 (h1.trans h2.symm)
      have hwm : label w ++ [cd] <+: m :=
        List.prefix_of_prefix_length_le hwd_ext (List.take_prefix k _) (by simp [m] at hwk ⊢; omega)
      have hm_com : IsActiveComTrieNode S' m := by
        have hk2 : k < z.length := by omega
        set c₁ := (label d)[k]'(hk.1); set c₂ := z[k]'hk2
        have hcne : c₁ ≠ c₂ := fun h => hk.2 <|
          (List.getElem?_eq_getElem hk.1).trans
            ((congrArg some h).trans (List.getElem?_eq_getElem hk2).symm)
        have h1 : m ++ [c₁] <+: label d := by
          have : (label d).take (k + 1) = m ++ [c₁] := List.take_succ_eq_append_getElem hk.1
          rw [← this]; exact List.take_prefix _ _
        have h2 : m ++ [c₂] <+: z := by
          have : z.take (k + 1) = m ++ [c₂] := by
            rw [List.take_succ_eq_append_getElem hk2, ← htk]
          rw [← this]; exact List.take_prefix _ _
        exact Or.inr (Or.inr ⟨c₁, c₂, hcne,
          (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
            ((obs_suffix_tree_induced S').1
              (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix h1,
          (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
            ((obs_suffix_tree_induced S').1
              (mem_activeComTrieNodes_iff.mpr hzc)))).of_prefix h2⟩)
      rcases hmid_wd m (Or.inl hm_com) ((List.prefix_append _ _).trans hwm)
          (List.take_prefix k _) with h1 | h2
      · have := hwm.length_le; rw [h1] at this; simp at this
      · have := congrArg List.length h2; simp [m] at this; omega
  -- Similarly, any `ComTrie(S')` node `z` extending `label p ++ [cp]` has `label d <+: z`!
  have hdz_of_p : ∀ z, IsActiveComTrieNode S' z → label p ++ [cp] <+: z → label d <+: z := by
    intro z hzc hpz
    have hwz : label w <+: z := by
      -- Since `label p ++ [cp] <+: label w` and `label p ++ [cp] <+: z`, if `¬ label w <+: z`,
      -- either `z <+: label w` strictly (contradicting `hmid_pw`), or they diverge at `m` strictly
      -- between `p` and `w` (branching in `Trie(S')`, contradicting `hmid_pw`)!
      by_contra hnot
      by_cases hle : (label w).length ≤ z.length
      · have hna : ¬ ∀ k < (label w).length, (label w)[k]? = z[k]? := by
          intro hall; apply hnot
          refine ⟨z.drop (label w).length, List.ext_getElem? fun k => ?_⟩
          by_cases hk : k < (label w).length
          · rw [List.getElem?_append_left hk, hall k hk]
          · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
        push Not at hna; classical
        set k := Nat.find hna; have hk := Nat.find_spec hna; change k < _ ∧ _ at hk
        set m := (label w).take k
        have htk : m = z.take k := List.ext_getElem? fun j => by
          by_cases hj : j < k
          · simp only [m, List.getElem?_take_of_lt hj]
            by_contra hneq; exact Nat.find_min hna hj ⟨by omega, hneq⟩
          · simp [m, show ¬ j < k by omega]
        have hpk : (label p ++ [cp]).length ≤ k := by
          by_contra hlt'
          have h1 : (label w)[k]? = (label p ++ [cp])[k]? := by
            obtain ⟨r₁, hr₁⟩ := hpw_ext'; rw [← hr₁, List.getElem?_append_left (by omega)]
          have h2 : z[k]? = (label p ++ [cp])[k]? := by
            obtain ⟨r₂, hr₂⟩ := hpz; rw [← hr₂, List.getElem?_append_left (by omega)]
          exact hk.2 (h1.trans h2.symm)
        have hpm : label p ++ [cp] <+: m :=
          List.prefix_of_prefix_length_le hpw_ext' (List.take_prefix k _)
            (by simp [m] at hpk ⊢; omega)
        have hm_com : IsActiveComTrieNode S' m := by
          have hk2 : k < z.length := by omega
          set c₁ := (label w)[k]'(hk.1); set c₂ := z[k]'hk2
          have hcne : c₁ ≠ c₂ := fun h => hk.2 <|
            (List.getElem?_eq_getElem hk.1).trans
              ((congrArg some h).trans (List.getElem?_eq_getElem hk2).symm)
          have h1 : m ++ [c₁] <+: label w := by
            have : (label w).take (k + 1) = m ++ [c₁] := List.take_succ_eq_append_getElem hk.1
            rw [← this]; exact List.take_prefix _ _
          have h2 : m ++ [c₂] <+: z := by
            have : z.take (k + 1) = m ++ [c₂] := by
              rw [List.take_succ_eq_append_getElem hk2, ← htk]
            rw [← this]; exact List.take_prefix _ _
          have hwt : IsActiveTrieNode S' (label w) :=
            (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
              ((obs_suffix_tree_induced S').1
                (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix hwd_pre
          exact Or.inr (Or.inr ⟨c₁, c₂, hcne, hwt.of_prefix h1,
            (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
              ((obs_suffix_tree_induced S').1
                (mem_activeComTrieNodes_iff.mpr hzc)))).of_prefix h2⟩)
        rcases hmid_pw m (Or.inl hm_com) ((List.prefix_append _ _).trans hpm)
            (List.take_prefix k _) with h1 | h2
        · have := hpm.length_le; rw [h1] at this; simp at this
        · have := congrArg List.length h2; simp [m] at this; omega
      · have hna : ¬ ∀ k < z.length, z[k]? = (label w)[k]? := by
          intro hall
          have hzw : z <+: label w := by
            refine ⟨(label w).drop z.length, List.ext_getElem? fun k => ?_⟩
            by_cases hk : k < z.length
            · rw [List.getElem?_append_left hk, hall k hk]
            · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
          rcases hmid_pw z (Or.inl hzc) ((List.prefix_append _ _).trans hpz) hzw with h1 | h2
          · have := hpz.length_le; rw [h1] at this; simp at this
          · exact hR.w_not_com (h2 ▸ hzc)
        push Not at hna; classical
        set k := Nat.find hna; have hk := Nat.find_spec hna; change k < _ ∧ _ at hk
        set m := z.take k
        have htk : m = (label w).take k := List.ext_getElem? fun j => by
          by_cases hj : j < k
          · simp only [m, List.getElem?_take_of_lt hj]
            by_contra hneq; exact Nat.find_min hna hj ⟨by omega, hneq⟩
          · simp [m, show ¬ j < k by omega]
        have hpk : (label p ++ [cp]).length ≤ k := by
          by_contra hlt'
          have h1 : z[k]? = (label p ++ [cp])[k]? := by
            obtain ⟨r₁, hr₁⟩ := hpz; rw [← hr₁, List.getElem?_append_left (by omega)]
          have h2 : (label w)[k]? = (label p ++ [cp])[k]? := by
            obtain ⟨r₂, hr₂⟩ := hpw_ext'; rw [← hr₂, List.getElem?_append_left (by omega)]
          exact hk.2 (h1.trans h2.symm)
        have hpm : label p ++ [cp] <+: m :=
          List.prefix_of_prefix_length_le hpz (List.take_prefix k z)
            (by simp [m] at hpk ⊢; omega)
        have hm_com : IsActiveComTrieNode S' m := by
          have hk2 : k < (label w).length := by omega
          set c₁ := z[k]'(hk.1); set c₂ := (label w)[k]'hk2
          have hcne : c₁ ≠ c₂ := fun h => hk.2 <|
            (List.getElem?_eq_getElem hk.1).trans
              ((congrArg some h).trans (List.getElem?_eq_getElem hk2).symm)
          have h1 : m ++ [c₁] <+: z := by
            have : z.take (k + 1) = m ++ [c₁] := List.take_succ_eq_append_getElem hk.1
            rw [← this]; exact List.take_prefix _ _
          have h2 : m ++ [c₂] <+: label w := by
            have : (label w).take (k + 1) = m ++ [c₂] := by
              rw [List.take_succ_eq_append_getElem hk2, ← htk]
            rw [← this]; exact List.take_prefix _ _
          have hwt : IsActiveTrieNode S' (label w) :=
            (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
              ((obs_suffix_tree_induced S').1
                (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix hwd_pre
          exact Or.inr (Or.inr ⟨c₁, c₂, hcne,
            (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S').2.1
              ((obs_suffix_tree_induced S').1 (mem_activeComTrieNodes_iff.mpr hzc)))).of_prefix h1,
            hwt.of_prefix h2⟩)
        rcases hmid_pw m (Or.inl hm_com) ((List.prefix_append _ _).trans hpm)
            (htk ▸ List.take_prefix k _) with h1 | h2
        · have := hpm.length_le; rw [h1] at this; simp at this
        · have := congrArg List.length h2; simp [m] at this; omega
    exact hdz_of_w z hzc hwz
  refine ⟨by omega,
    { occ_bounds := hCP.occ_bounds, root_mem := hCP.root_mem, numActive_eq := hCP.numActive_eq,
      lt_next := hCP.lt_next, label_root := hCP.label_root, depth_eq := hCP.depth_eq,
      label_mem := hCP.label_mem, label_inj := hCP.label_inj, label_surj := hCP.label_surj,
      edges_wf := hCP.edges_wf, edges_spec := hCP.edges_spec, parent_root := hCP.parent_root,
      parent_spec := hCP.parent_spec, slink_root := hCP.slink_root, slink_spec := hCP.slink_spec,
      sufDLL := hCP.sufDLL, sufCount_eq := hCP.sufCount_eq, sufList_mem := hCP.sufList_mem,
      totalSuf_eq := hCP.totalSuf_eq, lot_valid := hCP.lot_valid, lotNodes_eq := hCP.lotNodes_eq,
      lotLeaves_eq := hCP.lotLeaves_eq, lotChildren_mem := hCP.lotChildren_mem,
      numEdges_eq := hCP.numEdges_eq },
    { strNode_spec := fun j hj => by rw [hpAct, hpSN]; exact hR.strNode_spec j hj
      strId_spec := fun v hv j => by rw [hpAct] at hv; rw [hpSI]; exact hR.strId_spec v hv j
      inTrie_spec := fun v hv => by
        rw [hpAct] at hv; rw [hpIn v hv]; simp [hR.inTrie_spec v hv]
      desPtr_spec := fun v hv hvin => by
        rw [hpAct] at hv
        have hvin0 : st.inTrie v = true := by simpa [hpIn v hv] using hvin
        have hvt : IsActiveTrieNode S' (label v) := (hR.inTrie_spec v hv).mp hvin0
        rw [hpDes v hv]
        split_ifs with hbet
        · refine ⟨hpAct ▸ hd_mem, ?_⟩
          refine (activeDes_unique_of_com hvt hd_com (hbet.2.1.trans hwd_pre)
            fun z hzc hvz hzd => ?_).symm
          have hpz : label p <+: z := hbet.1.trans hvz
          by_cases hle : z.length ≤ (label w).length
          · have hzw : z <+: label w := List.prefix_of_prefix_length_le hzd hwd_pre hle
            rcases hmid_pw z (Or.inl hzc) hpz hzw with h1 | h2
            · exfalso
              have := hvz.length_le; rw [h1] at this
              exact hbet.2.2 (hC.label_inj v hv p hp_mem
                (hbet.1.eq_of_length (le_antisymm hbet.1.length_le this)).symm)
            · exact absurd (h2 ▸ hzc) hR.w_not_com
          · have hwz : label w <+: z := List.prefix_of_prefix_length_le hwd_pre hzd (by omega)
            rcases hmid_wd z (Or.inl hzc) hwz hzd with h1 | h2
            · exact absurd (h1 ▸ hzc) hR.w_not_com
            · exact h2
        · obtain ⟨hdv, hdv_com_or, hdv_pre, hdv_min⟩ := hR.desPtr_spec v hv hvin0
          have hdv_ne_w : st.desPtr v ≠ w := by
            intro heq; apply hbet
            have hvw : label v <+: label w := heq ▸ hdv_pre
            have hpv : label p <+: label v := by
              by_cases hle : (label p).length ≤ (label v).length
              · exact List.prefix_of_prefix_length_le hpw_pre hvw hle
              · exfalso
                have hvp : label v <+: label p :=
                  List.prefix_of_prefix_length_le hvw hpw_pre (by omega)
                have h1 := hdv_min (label p) (Or.inl hp_com) hvp
                rw [heq] at h1; omega
            refine ⟨hpv, hvw, fun hvp => ?_⟩
            subst v
            have h1 := hdv_min (label p) (Or.inl hp_com) List.prefix_rfl
            rw [heq] at h1; omega
          have hdv_com : IsActiveComTrieNode S' (label (st.desPtr v)) :=
            hdv_com_or.resolve_right hdv_ne_w
          refine ⟨hpAct ▸ hdv, ?_⟩
          refine (activeDes_unique_of_com hvt hdv_com hdv_pre fun z hzc hvz hzd => ?_).symm
          have h1 := hdv_min z (Or.inl hzc) hvz
          exact hzd.eq_of_length (le_antisymm hzd.length_le h1)
      comEdges_wf := fun v hv => by
        rw [hpAct] at hv; dsimp only; rw [hpCE]
        split_ifs with h1 h2
        · exact btree_isWF_leaf
        · subst h2; exact hwf_p.insert cp d
        · exact hR.comEdges_wf v hv
      comEdges_spec := fun x hx b v => by
        rw [hpAct] at hx ⊢; dsimp only; rw [hpCE]
        by_cases hxw : x = w
        · subst hxw; simp [BTree.lookup_leaf, hR.w_not_com]
        · simp only [hxw, ↓reduceIte]
          by_cases hxp : x = p
          · subst x
            simp only [↓reduceIte, BTree.lookup_insert hwf_p]
            by_cases hbc : b = cp
            · subst b
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨hp_com, hd_mem, hd_com, hpw_ext'.trans hwd_pre, fun z hzc hpz hzd => ?_⟩
                by_cases hle : z.length ≤ (label w).length
                · rcases hmid_pw z (Or.inl hzc) hpz
                      (List.prefix_of_prefix_length_le hzd hwd_pre hle) with h1 | h2
                  · exact Or.inl h1
                  · exact absurd (h2 ▸ hzc) hR.w_not_com
                · rcases hmid_wd z (Or.inl hzc)
                      (List.prefix_of_prefix_length_le hwd_pre hzd (by omega)) hzd with h1 | h2
                  · exact absurd (h1 ▸ hzc) hR.w_not_com
                  · exact Or.inr h2
              · rintro ⟨_, hvo, hvc, hpre, hmid⟩
                have hdv : label d <+: label v := hdz_of_p (label v) hvc hpre
                rcases hmid (label d) hd_com (hpw_pre.trans hwd_pre) hdv with h1 | h2
                · exact absurd (hC.label_inj d hd_mem p hp_mem h1) hpd_ne.symm
                · exact hC.label_inj d hd_mem v hvo h2
            · simp only [hbc, ↓reduceIte, hR.comEdges_spec p hp_mem b v]
              constructor
              · rintro ⟨_, hvo, hvc_or, hpre, hmid⟩
                have hvw : v ≠ w := fun h => by
                  subst h
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hpw_ext'
                  have hget : (label p ++ [b] ++ r₁)[(label p).length]? =
                      (label p ++ [cp] ++ r₂)[(label p).length]? := by rw [hr₁, hr₂]
                  exact hbc (by simpa [List.append_assoc] using hget)
                exact ⟨hp_com, hvo, hvc_or.resolve_right hvw, hpre,
                  fun z hzc hpz hzv => hmid z (Or.inl hzc) hpz hzv⟩
              · rintro ⟨_, hvo, hvc, hpre, hmid⟩
                refine ⟨Or.inl hp_com, hvo, Or.inl hvc, hpre, fun z hzc hpz hzv => ?_⟩
                rcases hzc with hzc0 | rfl
                · exact hmid z hzc0 hpz hzv
                · exfalso
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hpw_ext'
                  obtain ⟨t, ht⟩ := hzv
                  have h1 : (label p ++ [b] ++ r₁)[(label p).length]? =
                      (label w)[(label p).length]? := by
                    rw [hr₁, ← ht, List.getElem?_append_left hlen_pw]
                  have h2 : (label p ++ [cp] ++ r₂)[(label p).length]? =
                      (label w)[(label p).length]? := by rw [hr₂]
                  exact hbc (by simpa [List.append_assoc] using h1.trans h2.symm)
          · simp only [hxp, ↓reduceIte, hR.comEdges_spec x hx b v]
            constructor
            · rintro ⟨hxc_or, hvo, hvc_or, hpre, hmid⟩
              have hvw : v ≠ w := fun h => by
                subst v
                have hxw_p : label x <+: label w := (List.prefix_append _ _).trans hpre
                have hlen_x : (label x).length < (label w).length := by
                  have := hpre.length_le; simp at this; omega
                by_cases hle : (label x).length ≤ (label p).length
                · rcases hmid (label p) (Or.inl hp_com)
                      (List.prefix_of_prefix_length_le hxw_p hpw_pre hle) hpw_pre with h1 | h2
                  · exact hxp (hC.label_inj x hx p hp_mem h1.symm)
                  · exact hpw_ne (hC.label_inj p hp_mem w hR.w_mem h2)
                · rcases hmid_pw (label x) (hxc_or.imp_right fun (h : x = w) => h ▸ rfl)
                      (List.prefix_of_prefix_length_le hpw_pre hxw_p (by omega)) hxw_p with h1 | h2
                  · exact hxp (hC.label_inj x hx p hp_mem h1)
                  · rw [h2] at hlen_x; omega
              exact ⟨hxc_or.resolve_right hxw, hvo, hvc_or.resolve_right hvw, hpre,
                fun z hzc hxz hzv => hmid z (Or.inl hzc) hxz hzv⟩
            · rintro ⟨hxc, hvo, hvc, hpre, hmid⟩
              refine ⟨Or.inl hxc, hvo, Or.inl hvc, hpre, fun z hzc hxz hzv => ?_⟩
              rcases hzc with hzc0 | rfl
              · exact hmid z hzc0 hxz hzv
              · exfalso
                have hlen_xw : (label x).length < (label w).length :=
                  lt_of_le_of_ne hxz.length_le fun h =>
                    hxw (hC.label_inj x hx w hR.w_mem (hxz.eq_of_length h))
                by_cases hle : (label x).length ≤ (label p).length
                · rcases hmid (label p) hp_com (List.prefix_of_prefix_length_le hxz hpw_pre hle)
                      (hpw_pre.trans hzv) with h1 | h2
                  · exact hxp (hC.label_inj x hx p hp_mem h1.symm)
                  · have := hzv.length_le; rw [← h2] at this; omega
                · rcases hmid_pw (label x) (Or.inl hxc)
                      (List.prefix_of_prefix_length_le hpw_pre hxz (by omega)) hxz with h1 | h2
                  · exact hxp (hC.label_inj x hx p hp_mem h1)
                  · rw [h2] at hlen_xw; omega
      comParent_root := by
        rw [hpCP]; simp [hR.w_ne_zero.symm, hd0.symm, hR.comParent_root]
      comParent_spec := fun v hv hv0 hvc => by
        rw [hpAct] at hv ⊢; rw [hpCP, hpCE]
        have hvw : v ≠ w := fun h => hR.w_not_com (h ▸ hvc)
        by_cases hvd : v = d
        · subst hvd
          exact ⟨p, hp_mem, cp, by simp [hvw], by simp [hpw_ne, BTree.lookup_insert hwf_p]⟩
        · obtain ⟨u, hu_mem, b, hcp_v, hlk_uv⟩ := hR.comParent_spec v hv hv0 (Or.inl hvc)
          have huw : u ≠ w := fun h => by
            subst h
            have hbc : b = cd := by
              by_contra hne; rw [hlk_w_none b hne] at hlk_uv; simp at hlk_uv
            rw [hbc, hlk_wd] at hlk_uv; exact hvd (Option.some.inj hlk_uv).symm
          refine ⟨u, hu_mem, b, by simp [hvw, hvd, hcp_v], ?_⟩
          simp only [huw, ↓reduceIte]
          by_cases hup : u = p
          · subst hup
            have hbc : b ≠ cp := fun h => by
              rw [h, hlk_pw] at hlk_uv; exact hvw (Option.some.inj hlk_uv).symm
            simp [BTree.lookup_insert hwf_p, hbc, hlk_uv]
          · simp [hup, hlk_uv]
      comEdges_nonCom := fun x hx hnc => by
        rw [hpAct] at hx; rw [hpCE]
        by_cases hxw : x = w
        · simp [hxw]
        · have hxp : x ≠ p := fun h => hnc (h ▸ hp_com)
          simp [hxw, hxp, hR.comEdges_nonCom x hx (by simp [hnc, hxw])]
      numComEdges_eq := by
        dsimp only; rw [hpAct, hpNCE, hpCE]
        have hsum : ∑ x ∈ st.activeNodes, (if x = w then BTree.leaf
            else if x = p then BTree.insert 2 cp d (st.comEdges p)
            else st.comEdges x).size + 1 = ∑ x ∈ st.activeNodes, (st.comEdges x).size := by
          rw [← Finset.add_sum_erase _ _ hR.w_mem,
            ← Finset.add_sum_erase _ (fun x => (st.comEdges x).size) hR.w_mem]
          simp only [↓reduceIte, BTree.size_leaf, Nat.zero_add, hR.w_size_one]
          have hrest : ∑ x ∈ st.activeNodes.erase w, (if x = w then BTree.leaf
              else if x = p then BTree.insert 2 cp d (st.comEdges p)
              else st.comEdges x).size =
              ∑ x ∈ st.activeNodes.erase w, (st.comEdges x).size := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
            simp only [hxw, ↓reduceIte]
            split_ifs with hxp
            · subst hxp; exact hsz_p
            · rfl
          rw [hrest]; omega
        rw [hR.numComEdges_eq]; omega },
    hpAct, hpIds, hpStr, hpTot⟩


end ComTrieContract

end Papers.arxiv_2407_17814
