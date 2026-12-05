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

public import Papers.arxiv_2407_17814.SuffixTreeComDelete
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Phase 2 Suffix-Tree Deletion Primitives (`delOccQ`, `removeSufKeepNode`, `removeSufContractNode`)

Provides the suffix-closed intermediate occurrence family `delOccQ S i q` for Phase 2 of string
deletion from `ConcreteSTree` (`main.tex:899–940`), shared intrusive suffix-DLL removal and
`ComTrieValid` preservation helpers, and the non-leaf suffix-removal primitives (Cases D1, D2,
and D3).

## Main definitions

* `delOccQ`: intermediate suffix-occurrence set `activeOcc (S.erase i) ∪ {(i, r) | q ≤ r < |S_i|}`.
* `ConcreteSTree.removeSufKeepNode`: removes suffix `p` from node `v` when `v` remains active
  (Cases D1 `sufCount v ≥ 2` and D2 `sufCount v = 1 ∧ deg v ≥ 2`).
* `ConcreteSTree.removeSufContractNode`: removes the sole suffix `p` from degree-1 non-root node
  `v` and contracts `v` between its parent `u` and child `d` (Case D3).

## Main results

* `delOccQ_zero`, `delOccQ_length`, `delOccQ_succ`, `delOccQ_suffix_closed`.
* `sufListRemove_dll_spec`: intrusive DLL and count preservation for `ConcreteSTree.sufListRemove`.
* `comTrieValid_of_erase_nodes`: `ComTrieValid S'` preservation when deleting nodes outside
  `STree(S')`.
* `ConcreteSTree.removeSufKeepNode_spec`, `ConcreteSTree.removeSufContractNode_spec`.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section SuffixTreeDeleteOps

variable {α : Type} [LinearOrder α]

/-! ## Suffix-Closed Intermediate Occurrence Set `delOccQ` -/

omit [LinearOrder α] in
/-- Intermediate occurrence set after deleting the first `q` suffixes `(i, 0), …, (i, q - 1)` of
`S_i` from `activeOcc S`. Suffix-closed for every `q ≤ |S_i|`. -/
@[expose] def delOccQ (S : ActiveSet α) (i q : ℕ) : Finset (ℕ × ℕ) :=
  activeOcc (S.erase i) ∪ ((Finset.range (S.strOf i).length).filter (q ≤ ·)).image (fun r => (i, r))

omit [LinearOrder α] in
theorem mem_delOccQ_iff {S : ActiveSet α} {i q : ℕ} {p : ℕ × ℕ} :
    p ∈ delOccQ S i q ↔
      (p.1 ∈ S.ids ∧ p.1 ≠ i ∧ p.2 < (S.strOf p.1).length) ∨
      (p.1 = i ∧ q ≤ p.2 ∧ p.2 < (S.strOf i).length) := by
  simp only [delOccQ, Finset.mem_union, mem_activeOcc_iff, ActiveSet.erase_ids,
    ActiveSet.erase_strOf, Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (⟨⟨hne, hj⟩, hlt⟩ | ⟨r, ⟨hrl, hqr⟩, rfl⟩)
    · simp only [hne, ↓reduceIte] at hlt; exact Or.inl ⟨hj, hne, hlt⟩
    · exact Or.inr ⟨rfl, hqr, hrl⟩
  · rintro (⟨hj, hne, hlt⟩ | ⟨hpi, hqp, hpl⟩)
    · left; refine ⟨⟨hne, hj⟩, ?_⟩; simpa [hne] using hlt
    · right; exact ⟨p.2, ⟨hpl, hqp⟩, Prod.ext hpi.symm rfl⟩

omit [LinearOrder α] in
theorem delOccQ_zero {S : ActiveSet α} {i : ℕ} (hi : i ∈ S.ids) :
    delOccQ S i 0 = activeOcc S := by
  ext p; rw [mem_delOccQ_iff, mem_activeOcc_iff]
  constructor
  · rintro (⟨hj, _, hlt⟩ | ⟨hpi, _, hpl⟩)
    · exact ⟨hj, hlt⟩
    · exact ⟨hpi ▸ hi, hpi ▸ hpl⟩
  · rintro ⟨hj, hlt⟩
    by_cases hpi : p.1 = i
    · exact Or.inr ⟨hpi, Nat.zero_le _, hpi ▸ hlt⟩
    · exact Or.inl ⟨hj, hpi, hlt⟩

omit [LinearOrder α] in
theorem delOccQ_length (S : ActiveSet α) (i : ℕ) :
    delOccQ S i (S.strOf i).length = activeOcc (S.erase i) := by
  ext p
  simp only [mem_delOccQ_iff, mem_activeOcc_iff, ActiveSet.erase_ids, ActiveSet.erase_strOf,
    Finset.mem_erase]
  constructor
  · rintro (⟨hj, hne, hlt⟩ | ⟨_, hge, hlt⟩)
    · exact ⟨⟨hne, hj⟩, by simpa [hne] using hlt⟩
    · omega
  · rintro ⟨⟨hne, hj⟩, hlt⟩
    exact Or.inl ⟨hj, hne, by simpa [hne] using hlt⟩

omit [LinearOrder α] in
theorem delOccQ_succ {S : ActiveSet α} {i q : ℕ} :
    delOccQ S i (q + 1) = (delOccQ S i q).erase (i, q) := by
  ext p; simp only [Finset.mem_erase, mem_delOccQ_iff, ne_eq, Prod.ext_iff]
  constructor
  · rintro (⟨hj, hne, hlt⟩ | ⟨hpi, hqp, hpl⟩)
    · exact ⟨fun h => hne h.1, Or.inl ⟨hj, hne, hlt⟩⟩
    · exact ⟨fun h => by omega, Or.inr ⟨hpi, by omega, hpl⟩⟩
  · rintro ⟨hne, ⟨hj, hni, hlt⟩ | ⟨hpi, hqp, hpl⟩⟩
    · exact Or.inl ⟨hj, hni, hlt⟩
    · refine Or.inr ⟨hpi, ?_, hpl⟩
      have : p.2 ≠ q := fun h => hne ⟨hpi, h⟩
      omega

omit [LinearOrder α] in
theorem mem_delOccQ_self {S : ActiveSet α} {i q : ℕ} (hq : q < (S.strOf i).length) :
    (i, q) ∈ delOccQ S i q :=
  mem_delOccQ_iff.mpr (Or.inr ⟨rfl, le_refl _, hq⟩)

omit [LinearOrder α] in
theorem activeOcc_erase_subset_delOccQ (S : ActiveSet α) (i q : ℕ) :
    activeOcc (S.erase i) ⊆ delOccQ S i q :=
  Finset.subset_union_left

omit [LinearOrder α] in
/-- Every `delOccQ S i q` is suffix-closed: if `w ≠ []` is an `IsOccNode`, so is `w.tail`. -/
theorem delOccQ_suffix_closed {S : ActiveSet α} {strArr : ℕ → Array α} {i q : ℕ}
    (hi : i ∈ S.ids) (hstr : ∀ j ∈ S.ids, (strArr j).toList = S.strOf j)
    {w : List α} (hw : w ≠ []) (hnode : IsOccNode strArr (delOccQ S i q) w) :
    IsOccNode strArr (delOccQ S i q) w.tail := by
  have hstep : ∀ p ∈ delOccQ S i q, p.2 + 1 < (strArr p.1).size →
      (p.1, p.2 + 1) ∈ delOccQ S i q := by
    intro p hp hlt
    rw [mem_delOccQ_iff] at hp ⊢
    rcases hp with ⟨hj, hne, _⟩ | ⟨hpi, hqp, _⟩
    · have hsz : (strArr p.1).size = (S.strOf p.1).length := by
        rw [← Array.length_toList, hstr p.1 hj]
      exact Or.inl ⟨hj, hne, by dsimp only; omega⟩
    · have hsz : (strArr p.1).size = (S.strOf i).length := by
        rw [hpi, ← Array.length_toList, hstr i hi]
      exact Or.inr ⟨hpi, by omega, by omega⟩
  have hsub_tail : ∀ u : List α, 2 ≤ u.length →
      OccSubstr strArr (delOccQ S i q) u → OccSubstr strArr (delOccQ S i q) u.tail := by
    intro u hlen hu
    rcases hu with rfl | ⟨p, hp, hpre⟩
    · simp at hlen
    · have hlt : p.2 + 1 < (strArr p.1).size := by
        have := hpre.length_le
        simp only [List.length_drop, Array.length_toList] at this; omega
      have hp1 := hstep p hp hlt
      have ht := isPrefix_tail hpre
      rw [List.tail_drop] at ht
      exact Or.inr ⟨(p.1, p.2 + 1), hp1, ht⟩
  by_cases ht_nil : w.tail = []
  · rw [ht_nil]; exact Or.inl rfl
  · rcases hnode with rfl | ⟨p, hp, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩
    · exact absurd rfl hw
    · have hw_len : 2 ≤ w.length := by
        cases w with
        | nil => exact absurd rfl hw
        | cons _ rest =>
          cases rest with
          | nil => simp at ht_nil
          | cons _ _ => simp
      have hlt : p.2 + 1 < (strArr p.1).size := by
        have := congrArg List.length hEq
        simp only [List.length_drop, Array.length_toList] at this; omega
      refine Or.inr (Or.inl ⟨(p.1, p.2 + 1), hstep p hp hlt, ?_⟩)
      rw [← hEq, List.tail_drop]
    · have hlen1 : 2 ≤ (w ++ [c₁]).length := by
        have : 1 ≤ w.length := List.length_pos_iff.mpr hw; simp; omega
      have hlen2 : 2 ≤ (w ++ [c₂]).length := by
        have : 1 ≤ w.length := List.length_pos_iff.mpr hw; simp; omega
      refine Or.inr (Or.inr ⟨c₁, c₂, hne, ?_, ?_⟩)
      · have h := hsub_tail (w ++ [c₁]) hlen1 h1
        rwa [List.tail_append_of_ne_nil hw] at h
      · have h := hsub_tail (w ++ [c₂]) hlen2 h2
        rwa [List.tail_append_of_ne_nil hw] at h

/-! ## Shared Deletion Helpers -/

omit [LinearOrder α] in
/-- A `Nodup` list containing `x` whose elements are all equal to `x` equals `[x]`. -/
theorem nodup_eq_singleton_of_forall {β : Type} {L : List β} {x : β}
    (hnd : L.Nodup) (hx : x ∈ L) (hall : ∀ y ∈ L, y = x) : L = [x] := by
  cases L with
  | nil => simp at hx
  | cons a rest =>
    have ha : a = x := hall a List.mem_cons_self
    subst ha
    cases rest with
    | nil => rfl
    | cons b rest' =>
      have hb : b = a := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.nodup_cons] at hnd
      exact absurd (hb ▸ List.mem_cons_self) hnd.1

/-- Shared intrusive suffix-DLL preservation lemma for `ConcreteSTree.sufListRemove`. -/
theorem sufListRemove_dll_spec
    {occ st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ ∅ st label sufList lN lL lC lLO lR)
    {v : ℕ} {p : ℕ × ℕ} (hv : v ∈ st.activeNodes) (hp : p ∈ sufList v) :
    let st1 := st.sufListRemove v p
    let sufList' : ℕ → List (ℕ × ℕ) :=
      fun x => if x = v then (sufList v).erase p else sufList x
    (∀ x ∈ st.activeNodes, IsSufDLL (st1.sufHead x) st1.sufPrev st1.sufNext (sufList' x)) ∧
    (∀ x ∈ st.activeNodes, st1.sufCount x = (sufList' x).length) ∧
    (∀ x ∈ st.activeNodes, ∀ r,
      r ∈ sufList' x ↔ r ∈ occ.erase p ∧ (st.strArr r.1).toList.drop r.2 = label x) ∧
    st1.totalSufEntries = (occ.erase p).card := by
  intro st1 sufList'
  have hp_not_other : ∀ x ∈ st.activeNodes, x ≠ v → p ∉ sufList x := by
    intro x hx hxv hpx
    have h1 := ((hC.sufList_mem x hx p).mp hpx).2
    have h2 := ((hC.sufList_mem v hv p).mp hp).2
    exact hxv (hC.label_inj x hx v hv (h1.symm.trans h2))
  have hdll_v := hC.sufDLL v hv
  obtain ⟨kp, hkp, hpk⟩ := List.mem_iff_getElem.mp hp
  have hprv_mem : ∀ r, st.sufPrev p = some r → r ∈ sufList v := by
    intro r hr
    rw [← hpk, hdll_v.prev_eq kp hkp] at hr
    by_cases h0 : kp = 0
    · simp only [h0, ↓reduceDIte] at hr; cases hr
    · simp only [h0, ↓reduceDIte, Option.some.injEq] at hr; exact hr ▸ List.getElem_mem _
  have hnxt_mem : ∀ r, st.sufNext p = some r → r ∈ sufList v := by
    intro r hr
    rw [← hpk, hdll_v.next_eq kp hkp] at hr
    by_cases hlt : kp + 1 < (sufList v).length
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hr; exact hr ▸ List.getElem_mem _
    · simp only [hlt, ↓reduceDIte] at hr; cases hr
  have hdll_all : ∀ x ∈ st.activeNodes,
      IsSufDLL (st1.sufHead x) st1.sufPrev st1.sufNext (sufList' x) := by
    intro x hx
    by_cases hxv : x = v
    · subst x
      have hE := hdll_v.erase hp
      simpa [st1, sufList'] using hE
    · simp only [sufList', hxv, ↓reduceIte]
      refine (hC.sufDLL x hx).congr
        (by simp [st1, hxv])
        (fun r hr => ?_) (fun r hr => ?_)
      · have hrp : r ≠ p := fun h => hp_not_other x hx hxv (h ▸ hr)
        have hrn : st.sufNext p ≠ some r := fun h => by
          have hm := hnxt_mem r h
          have h1 := ((hC.sufList_mem x hx r).mp hr).2
          have h2 := ((hC.sufList_mem v hv r).mp hm).2
          exact hxv (hC.label_inj x hx v hv (h1.symm.trans h2))
        simp [st1, hrp, hrn]
      · have hrp : r ≠ p := fun h => hp_not_other x hx hxv (h ▸ hr)
        have hrpr : st.sufPrev p ≠ some r := fun h => by
          have hm := hprv_mem r h
          have h1 := ((hC.sufList_mem x hx r).mp hr).2
          have h2 := ((hC.sufList_mem v hv r).mp hm).2
          exact hxv (hC.label_inj x hx v hv (h1.symm.trans h2))
        simp [st1, hrp, hrpr]
  have hcnt_all : ∀ x ∈ st.activeNodes, st1.sufCount x = (sufList' x).length := by
    intro x hx
    by_cases hxv : x = v
    · subst x
      simp only [st1, sufList', ConcreteSTree.sufListRemove_sufCount, ↓reduceIte]
      rw [hC.sufCount_eq v hv, List.length_erase_of_mem hp]
    · simp only [st1, sufList', ConcreteSTree.sufListRemove_sufCount, hxv, ↓reduceIte]
      exact hC.sufCount_eq x hx
  have hmem_all : ∀ x ∈ st.activeNodes, ∀ r,
      r ∈ sufList' x ↔ r ∈ occ.erase p ∧ (st.strArr r.1).toList.drop r.2 = label x := by
    intro x hx r
    by_cases hxv : x = v
    · subst x
      simp only [sufList', ↓reduceIte, hdll_v.nodup.mem_erase_iff, hC.sufList_mem v hv r,
        Finset.mem_erase]
      tauto
    · simp only [sufList', hxv, ↓reduceIte, hC.sufList_mem x hx r, Finset.mem_erase]
      constructor
      · rintro ⟨hr, hlab⟩
        have hrp : r ≠ p := fun h => hp_not_other x hx hxv
          (h ▸ (hC.sufList_mem x hx r).mpr ⟨hr, hlab⟩)
        exact ⟨⟨hrp, hr⟩, hlab⟩
      · rintro ⟨⟨_, hr⟩, hlab⟩; exact ⟨hr, hlab⟩
  have htot : st1.totalSufEntries = (occ.erase p).card := by
    simp only [st1, ConcreteSTree.sufListRemove_totalSufEntries]
    rw [hC.totalSuf_eq, Finset.card_erase_of_mem ((hC.sufList_mem v hv p).mp hp).1]
  exact ⟨hdll_all, hcnt_all, hmem_all, htot⟩

/-- Exact child count of `2 * u` in `LeafOrderTree`:
`(lC (2 * u)).length = (if 0 < st.sufCount u then 1 else 0) + (st.edges u).size`. -/
theorem lotChildren_length_eq
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {u : ℕ} (hu : u ∈ st.activeNodes) :
    (lC (2 * u)).length = (if 0 < st.sufCount u then 1 else 0) + (st.edges u).size := by
  have h2u : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hnd : (lC (2 * u)).Nodup := (hC.lot_valid.sib (2 * u) h2u).nodup
  have hwf := hC.edges_wf u hu
  let edgeSet : Finset ℕ := ((st.edges u).toList.map (fun e => 2 * e.2)).toFinset
  have hedge_nd : ((st.edges u).toList.map (fun e => 2 * e.2)).Nodup := by
    rw [List.nodup_map_iff_inj_on (btree_toList_nodup hwf)]
    intro e₁ he₁ e₂ he₂ hEq
    have hc_eq : e₁.2 = e₂.2 := by omega
    have h1 := (hC.edges_spec u hu e₁.1 e₁.2).mp ((btree_lookup_eq_some_iff hwf).mpr he₁)
    have h2 := (hC.edges_spec u hu e₂.1 e₂.2).mp ((btree_lookup_eq_some_iff hwf).mpr he₂)
    obtain ⟨r₁, hr₁⟩ := h1.2.1; obtain ⟨r₂, hr₂⟩ := hc_eq ▸ h2.2.1
    have hget : (label u ++ [e₁.1] ++ r₁)[(label u).length]? =
        (label u ++ [e₂.1] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
    have ha_eq : e₁.1 = e₂.1 := by simpa [List.append_assoc] using hget
    exact Prod.ext ha_eq hc_eq
  have hedge_card : edgeSet.card = (st.edges u).size := by
    rw [List.toFinset_card_of_nodup hedge_nd, List.length_map, BTree.length_toList]
  have hset_eq : (lC (2 * u)).toFinset =
      (if 0 < st.sufCount u then {2 * u + 1} else ∅) ∪ edgeSet := by
    ext z
    simp only [List.mem_toFinset, hC.lotChildren_mem u hu z, Finset.mem_union,
      edgeSet, List.mem_map, Prod.exists]
    constructor
    · rintro (⟨c, v, hlk, rfl⟩ | ⟨hpos, rfl⟩)
      · exact Or.inr ⟨c, v, (btree_lookup_eq_some_iff hwf).mp hlk, rfl⟩
      · exact Or.inl (by simp [hpos])
    · rintro (hz | ⟨c, v, hm, rfl⟩)
      · split_ifs at hz with hpos
        · rw [Finset.mem_singleton] at hz; exact Or.inr ⟨hpos, hz⟩
        · simp at hz
      · exact Or.inl ⟨c, v, (btree_lookup_eq_some_iff hwf).mpr hm, rfl⟩
  have hdisj : Disjoint (if 0 < st.sufCount u then ({2 * u + 1} : Finset ℕ) else ∅) edgeSet := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [edgeSet, List.mem_toFinset, List.mem_map, Prod.exists] at hz2
    obtain ⟨_, v, _, rfl⟩ := hz2
    split_ifs at hz1 with hpos
    · rw [Finset.mem_singleton] at hz1; omega
    · simp at hz1
  rw [← List.toFinset_card_of_nodup hnd, hset_eq, Finset.card_union_of_disjoint hdisj, hedge_card]
  split_ifs <;> simp

/-- Shared `ComTrieValid S'` preservation when deleting suffix-tree nodes that lie outside
`STree(S')` (leaving all `ComTrie` fields untouched). -/
theorem comTrieValid_of_erase_nodes
    {S' : ActiveSet α} {occ' : Finset (ℕ × ℕ)} {label : ℕ → List α}
    {st st' : ConcreteSTree α}
    (hT : st.ComTrieValid S' label)
    (hstr_S' : ∀ j ∈ S'.ids, (st.strArr j).toList = S'.strOf j)
    (hsub_occ : activeOcc S' ⊆ occ')
    (hact_sub : st'.activeNodes ⊆ st.activeNodes)
    (hsurv : ∀ x ∈ st.activeNodes, IsOccNode st.strArr occ' (label x) → x ∈ st'.activeNodes)
    (hSN : st'.strNode = st.strNode) (hSI : st'.strId = st.strId)
    (hIn : st'.inTrie = st.inTrie) (hDes : st'.desPtr = st.desPtr)
    (hCE : st'.comEdges = st.comEdges) (hCP : st'.comParent = st.comParent)
    (hNCE : st'.numComEdges = st.numComEdges) :
    st'.ComTrieValid S' label := by
  have hcom_mem : ∀ x ∈ st.activeNodes, IsActiveComTrieNode S' (label x) →
      x ∈ st'.activeNodes := fun x hx hcom =>
    hsurv x hx (((isOccNode_activeOcc_iff hstr_S').mpr
      (mem_streeInducedTrieNodes_iff.mp
        ((obs_suffix_tree_induced S').1 (mem_activeComTrieNodes_iff.mpr hcom))).1).mono hsub_occ)
  exact {
    strNode_spec := fun j hj => by
      obtain ⟨hm, hl⟩ := hT.strNode_spec j hj
      rw [hSN]
      exact ⟨hcom_mem _ hm (Or.inr (Or.inl ⟨j, hj, hl.symm⟩)), hl⟩
    strId_spec := fun v hv j => by rw [hSI]; exact hT.strId_spec v (hact_sub hv) j
    inTrie_spec := fun v hv => by rw [hIn]; exact hT.inTrie_spec v (hact_sub hv)
    desPtr_spec := fun v hv hvin => by
      rw [hIn] at hvin; rw [hDes]
      obtain ⟨hdm, hdl⟩ := hT.desPtr_spec v (hact_sub hv) hvin
      have hdc : IsActiveComTrieNode S' (label (st.desPtr v)) :=
        hdl ▸ (activeDes_spec ((hT.inTrie_spec v (hact_sub hv)).mp hvin)).1
      exact ⟨hcom_mem _ hdm hdc, hdl⟩
    comEdges_wf := fun v hv => by rw [hCE]; exact hT.comEdges_wf v (hact_sub hv)
    comEdges_spec := fun u hu c v => by
      rw [hCE, hT.comEdges_spec u (hact_sub hu) c v]
      constructor
      · rintro ⟨huc, hvm, hvc, hpre, hmid⟩
        exact ⟨huc, hcom_mem v hvm hvc, hvc, hpre, hmid⟩
      · rintro ⟨huc, hvm, hvc, hpre, hmid⟩
        exact ⟨huc, hact_sub hvm, hvc, hpre, hmid⟩
    comParent_root := by rw [hCP]; exact hT.comParent_root
    comParent_spec := fun v hv hv0 hvc => by
      rw [hCP, hCE]
      obtain ⟨u, hu, c, hcp, hlk⟩ := hT.comParent_spec v (hact_sub hv) hv0 hvc
      have huc := ((hT.comEdges_spec u hu c v).mp hlk).1
      exact ⟨u, hcom_mem u hu huc, c, hcp, hlk⟩
    comEdges_nonCom := fun u hu hnc => by rw [hCE]; exact hT.comEdges_nonCom u (hact_sub hu) hnc
    numComEdges_eq := by
      rw [hNCE, hCE, hT.numComEdges_eq]
      symm
      refine Finset.sum_subset hact_sub fun x hx hx_not => ?_
      have hnc : ¬ IsActiveComTrieNode S' (label x) := fun hc => hx_not (hcom_mem x hx hc)
      rw [hT.comEdges_nonCom x hx hnc]; rfl
  }

/-! ## Op D1 / D2: `removeSufKeepNode` -/

/-- Cases D1 (`sufCount v ≥ 2`) and D2 (`sufCount v = 1 ∧ (edges v).size ≥ 2`) of Phase 2
suffix deletion: removes `p` from `v`'s suffix list, and removes leaf `2 * v + 1` from `lot`
when `sufCount v = 1` (`O(1)` worst-case). -/
@[expose] def ConcreteSTree.removeSufKeepNode (st : ConcreteSTree α) (v : ℕ) (p : ℕ × ℕ) :
    ConcreteSTree α :=
  let st1 := st.sufListRemove v p
  if st.sufCount v = 1 then
    { st1 with lot := st1.lot.removeLeaf (2 * v) (2 * v + 1) }
  else st1

theorem ConcreteSTree.removeSufKeepNode_spec
    {S' : ActiveSet α} {occ st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ ∅ st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S' label)
    (hstr_S' : ∀ j ∈ S'.ids, (st.strArr j).toList = S'.strOf j)
    {v : ℕ} {p : ℕ × ℕ}
    (hsub_occ : activeOcc S' ⊆ occ.erase p)
    (hv : v ∈ st.activeNodes) (hp : p ∈ sufList v)
    (hkeep : 2 ≤ st.sufCount v ∨ 2 ≤ (st.edges v).size) :
    let st' := st.removeSufKeepNode v p
    let sufList' := fun x => if x = v then (sufList v).erase p else sufList x
    ∃ lL' lC' lLO',
      st'.CoreValidRep (occ.erase p) ∅ label sufList' lN lL' lC' lLO' lR ∧
      st'.ComTrieValid S' label ∧
      st'.activeNodes = st.activeNodes ∧ st'.slink = st.slink ∧
      st'.strArr = st.strArr ∧ st'.activeStrIds = st.activeStrIds ∧
      st'.totalStrLen = st.totalStrLen := by
  intro st' sufList'
  obtain ⟨hdll1, hcnt1, hmem1, htot1⟩ := sufListRemove_dll_spec hC hv hp
  have hp_lab : (st.strArr p.1).toList.drop p.2 = label v := ((hC.sufList_mem v hv p).mp hp).2
  -- Show `OccSubstr` and `IsOccNode` are IDENTICAL on `occ.erase p` and `occ`!
  have hsub_surv : OccSubstr st.strArr (occ.erase p) (label v) := by
    rcases hkeep with hsc2 | hdeg2
    · have hlen_ge : 2 ≤ (sufList v).length := by rw [← hC.sufCount_eq v hv]; exact hsc2
      have hne : ((sufList v).erase p) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_erase_of_mem hp] at this; simp at this; omega
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hr_occ, hr_lab⟩ := (hmem1 v hv r).mp (by simpa [sufList'] using hr)
      exact Or.inr ⟨r, hr_occ, hr_lab ▸ List.prefix_rfl⟩
    · obtain ⟨c₁, d₁, _, _, _, hlk1, _⟩ :=
        btree_exists_two_of_two_le_size (hC.edges_wf v hv) hdeg2
      obtain ⟨hd1, hvd1, _⟩ := (hC.edges_spec v hv c₁ d₁).mp hlk1
      obtain ⟨r, hr_occ, _, hr_pre⟩ := hC.nodeWitness_spec hd1 (fun h => by
        have := hvd1.length_le; rw [h, hC.label_root] at this; simp at this)
      have hrp : r ≠ p := fun h => by
        subst h; have := (hvd1.trans hr_pre).length_le
        rw [hp_lab] at this; simp at this
      exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr_occ⟩,
        ((List.prefix_append _ _).trans hvd1).trans hr_pre⟩
  have hsub_iff : ∀ w, OccSubstr st.strArr (occ.erase p) w ↔ OccSubstr st.strArr occ w :=
    fun w => by
    constructor
    · exact OccSubstr.mono (Finset.erase_subset p occ)
    · rintro (rfl | ⟨r, hr, hwr⟩)
      · exact Or.inl rfl
      · by_cases hrp : r = p
        · subst hrp; exact hsub_surv.of_prefix (hp_lab ▸ hwr)
        · exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, hwr⟩
  have hnode_v : IsOccNode st.strArr (occ.erase p) (label v) := by
    rcases hkeep with hsc2 | hdeg2
    · have hlen_ge : 2 ≤ (sufList v).length := by rw [← hC.sufCount_eq v hv]; exact hsc2
      have hne : ((sufList v).erase p) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_erase_of_mem hp] at this; simp at this; omega
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hr_occ, hr_lab⟩ := (hmem1 v hv r).mp (by simpa [sufList'] using hr)
      exact Or.inr (Or.inl ⟨r, hr_occ, hr_lab⟩)
    · obtain ⟨c₁, d₁, c₂, d₂, hne12, hlk1, hlk2⟩ :=
        btree_exists_two_of_two_le_size (hC.edges_wf v hv) hdeg2
      obtain ⟨hd1, hvd1, _⟩ := (hC.edges_spec v hv c₁ d₁).mp hlk1
      obtain ⟨hd2, hvd2, _⟩ := (hC.edges_spec v hv c₂ d₂).mp hlk2
      exact Or.inr (Or.inr ⟨c₁, c₂, hne12,
        (hsub_iff _).mpr ((hC.label_mem d₁ hd1).occSubstr.of_prefix hvd1),
        (hsub_iff _).mpr ((hC.label_mem d₂ hd2).occSubstr.of_prefix hvd2)⟩)
  have hnode_iff : ∀ w, IsOccNode st.strArr (occ.erase p) w ↔ IsOccNode st.strArr occ w := by
    intro w; constructor
    · exact IsOccNode.mono (Finset.erase_subset p occ)
    · rintro (rfl | ⟨r, hr, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl rfl
      · by_cases hrp : r = p
        · subst hrp; rw [← hEq, hp_lab]; exact hnode_v
        · exact Or.inr (Or.inl ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, hEq⟩)
      · exact Or.inr (Or.inr ⟨c₁, c₂, hne, (hsub_iff _).mpr h1, (hsub_iff _).mpr h2⟩)
  obtain ⟨hact, hslk, hstr, hids, htlen, hna, hnxt, hdep, hpar, hedg, hsc, hsh, hsp, hsn, htot,
    hne⟩ :
      st'.activeNodes = st.activeNodes ∧ st'.slink = st.slink ∧
      st'.strArr = st.strArr ∧ st'.activeStrIds = st.activeStrIds ∧
      st'.totalStrLen = st.totalStrLen ∧ st'.numActiveNodes = st.numActiveNodes ∧
      st'.nextNodeId = st.nextNodeId ∧ st'.depth = st.depth ∧ st'.parent = st.parent ∧
      st'.edges = st.edges ∧ st'.sufCount = (st.sufListRemove v p).sufCount ∧
      st'.sufHead = (st.sufListRemove v p).sufHead ∧
      st'.sufPrev = (st.sufListRemove v p).sufPrev ∧
      st'.sufNext = (st.sufListRemove v p).sufNext ∧
      st'.totalSufEntries = (st.sufListRemove v p).totalSufEntries ∧
      st'.numEdges = st.numEdges := by
    dsimp only [st', ConcreteSTree.removeSufKeepNode]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  have hT' : st'.ComTrieValid S' label := by
    refine comTrieValid_of_erase_nodes hT hstr_S' hsub_occ
      (hact ▸ Finset.Subset.rfl) (fun x hx _ => hact ▸ hx) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals dsimp only [st', ConcreteSTree.removeSufKeepNode]; split_ifs <;> rfl
  by_cases hsc1 : st.sufCount v = 1
  · -- Case D2: remove leaf `2 * v + 1` from `LeafOrderTree`!
    have hdeg2 : 2 ≤ (st.edges v).size := hkeep.resolve_left (by omega)
    have h2v_mem : 2 * v ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hpos_v : 0 < st.sufCount v := by omega
    have h2v1_leaf : 2 * v + 1 ∈ lL :=
      hC.lotLeaves_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hpos_v⟩, rfl⟩
    have h2v1_ch : 2 * v + 1 ∈ lC (2 * v) :=
      (hC.lotChildren_mem v hv (2 * v + 1)).mpr (Or.inr ⟨hpos_v, rfl⟩)
    have hlen_lC : (lC (2 * v)).length ≥ 3 := by
      rw [lotChildren_length_eq hC hv]; simp [hpos_v]; omega
    have hlot' := LeafOrderTree.removeLeaf_valid hC.lot_valid h2v_mem h2v1_leaf h2v1_ch
      (Or.inr (Or.inl hlen_lC))
    have hlot_eq : st'.lot = st.lot.removeLeaf (2 * v) (2 * v + 1) := by
      dsimp only [st', ConcreteSTree.removeSufKeepNode]; simp [hsc1]
    refine ⟨lL.erase (2 * v + 1),
      fun x => if x = 2 * v then (lC (2 * v)).erase (2 * v + 1) else lC x,
      fun x => (lLO x).erase (2 * v + 1),
      { occ_bounds := fun r hr => hstr ▸ hC.occ_bounds r (Finset.mem_of_mem_erase hr)
        root_mem := hact ▸ hC.root_mem
        numActive_eq := by rw [hna, hact]; exact hC.numActive_eq
        lt_next := fun x hx => by rw [hnxt]; exact hC.lt_next x (hact ▸ hx)
        label_root := hC.label_root
        depth_eq := fun x hx => by rw [hdep]; exact hC.depth_eq x (hact ▸ hx)
        label_mem := fun x hx => by rw [hstr, hnode_iff]; exact hC.label_mem x (hact ▸ hx)
        label_inj := fun x hx y hy => hC.label_inj x (hact ▸ hx) y (hact ▸ hy)
        label_surj := fun w hw => by
          rw [hstr, hnode_iff] at hw
          obtain ⟨x, hx, hl⟩ := hC.label_surj w hw
          exact ⟨x, hact ▸ hx, hl⟩
        edges_wf := fun x hx => by rw [hedg]; exact hC.edges_wf x (hact ▸ hx)
        edges_spec := fun u hu c w => by
          rw [hedg, hact, hstr, hC.edges_spec u (hact ▸ hu) c w]
          simp only [hnode_iff]
        parent_root := by rw [hpar]; exact hC.parent_root
        parent_spec := fun x hx hx0 => by
          rw [hpar, hedg, hact]; exact hC.parent_spec x (hact ▸ hx) hx0
        slink_root := by rw [hslk]; exact hC.slink_root
        slink_spec := fun x hx hx0 hxp => by
          rw [hslk, hact]; exact hC.slink_spec x (hact ▸ hx) hx0 hxp
        sufDLL := fun x hx => by rw [hsh, hsp, hsn]; exact hdll1 x (hact ▸ hx)
        sufCount_eq := fun x hx => by rw [hsc]; exact hcnt1 x (hact ▸ hx)
        sufList_mem := fun x hx r => by rw [hstr]; exact hmem1 x (hact ▸ hx) r
        totalSuf_eq := by rw [htot]; exact htot1
        lot_valid := hlot_eq ▸ hlot'
        lotNodes_eq := by rw [hact]; exact hC.lotNodes_eq
        lotLeaves_eq := by
          rw [hact, hsc, hC.lotLeaves_eq]
          ext z; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
            ConcreteSTree.sufListRemove_sufCount]
          constructor
          · rintro ⟨hzne, x, ⟨hx, hpos⟩, rfl⟩
            refine ⟨x, ⟨hx, ?_⟩, rfl⟩
            have hxv : x ≠ v := fun h => hzne (by omega)
            simpa [hxv] using hpos
          · rintro ⟨x, ⟨hx, hpos⟩, rfl⟩
            by_cases hxv : x = v
            · subst x; simp [hsc1] at hpos
            · simp only [hxv, ↓reduceIte] at hpos
              exact ⟨by omega, x, ⟨hx, hpos⟩, rfl⟩
        lotChildren_mem := fun u hu z => by
          rw [hact] at hu
          rw [hedg, hsc]
          simp only [ConcreteSTree.sufListRemove_sufCount]
          by_cases huv : u = v
          · subst u
            simp only [↓reduceIte, (hC.lot_valid.sib (2 * v) h2v_mem).nodup.mem_erase_iff,
              hC.lotChildren_mem v hv z, hsc1, Nat.sub_self, Nat.lt_irrefl, false_and, or_false]
            constructor
            · rintro ⟨hzne, h1 | ⟨_, rfl⟩⟩
              · exact h1
              · exact absurd rfl hzne
            · rintro ⟨c, w, hlk, rfl⟩
              exact ⟨by omega, Or.inl ⟨c, w, hlk, rfl⟩⟩
          · have h2ne : 2 * u ≠ 2 * v := by omega
            simp only [h2ne, ↓reduceIte, hC.lotChildren_mem u hu z, huv]
        numEdges_eq := by rw [hne, hact, hedg]; exact hC.numEdges_eq },
      hT', hact, hslk, hstr, hids, htlen⟩
  · -- Case D1: `st.sufCount v ≥ 2`, so `st.lot` does NOT change at all!
    have hsc2 : 2 ≤ st.sufCount v := by
      have hpos : 1 ≤ st.sufCount v := by
        rw [hC.sufCount_eq v hv]; exact List.length_pos_iff.mpr (List.ne_nil_of_mem hp)
      omega
    have hlot_eq : st'.lot = st.lot := by
      dsimp only [st', ConcreteSTree.removeSufKeepNode]; simp [hsc1]
    have hpos_iff : ∀ x, 0 < st'.sufCount x ↔ 0 < st.sufCount x := fun x => by
      rw [hsc]
      simp only [ConcreteSTree.sufListRemove_sufCount]
      split_ifs with hxv
      · subst x; omega
      · rfl
    refine ⟨lL, lC, lLO,
      { occ_bounds := fun r hr => hstr ▸ hC.occ_bounds r (Finset.mem_of_mem_erase hr)
        root_mem := hact ▸ hC.root_mem
        numActive_eq := by rw [hna, hact]; exact hC.numActive_eq
        lt_next := fun x hx => by rw [hnxt]; exact hC.lt_next x (hact ▸ hx)
        label_root := hC.label_root
        depth_eq := fun x hx => by rw [hdep]; exact hC.depth_eq x (hact ▸ hx)
        label_mem := fun x hx => by rw [hstr, hnode_iff]; exact hC.label_mem x (hact ▸ hx)
        label_inj := fun x hx y hy => hC.label_inj x (hact ▸ hx) y (hact ▸ hy)
        label_surj := fun w hw => by
          rw [hstr, hnode_iff] at hw
          obtain ⟨x, hx, hl⟩ := hC.label_surj w hw
          exact ⟨x, hact ▸ hx, hl⟩
        edges_wf := fun x hx => by rw [hedg]; exact hC.edges_wf x (hact ▸ hx)
        edges_spec := fun u hu c w => by
          rw [hedg, hact, hstr, hC.edges_spec u (hact ▸ hu) c w]
          simp only [hnode_iff]
        parent_root := by rw [hpar]; exact hC.parent_root
        parent_spec := fun x hx hx0 => by
          rw [hpar, hedg, hact]; exact hC.parent_spec x (hact ▸ hx) hx0
        slink_root := by rw [hslk]; exact hC.slink_root
        slink_spec := fun x hx hx0 hxp => by
          rw [hslk, hact]; exact hC.slink_spec x (hact ▸ hx) hx0 hxp
        sufDLL := fun x hx => by rw [hsh, hsp, hsn]; exact hdll1 x (hact ▸ hx)
        sufCount_eq := fun x hx => by rw [hsc]; exact hcnt1 x (hact ▸ hx)
        sufList_mem := fun x hx r => by rw [hstr]; exact hmem1 x (hact ▸ hx) r
        totalSuf_eq := by rw [htot]; exact htot1
        lot_valid := hlot_eq ▸ hC.lot_valid
        lotNodes_eq := by rw [hact]; exact hC.lotNodes_eq
        lotLeaves_eq := by
          rw [hact, hC.lotLeaves_eq]
          ext z; simp only [Finset.mem_image, Finset.mem_filter, hpos_iff]
        lotChildren_mem := fun u hu z => by
          rw [hact] at hu
          rw [hedg, hC.lotChildren_mem u hu z, hpos_iff u]
        numEdges_eq := by rw [hne, hact, hedg]; exact hC.numEdges_eq },
      hT', hact, hslk, hstr, hids, htlen⟩

/-! ## Op D3: `removeSufContractNode` -/

/-- Case D3 (`sufCount v = 1 ∧ (edges v).size = 1`, `v ≠ 0`) of Phase 2 suffix deletion:
removes `p` from `v`, contracts `v` out of `edges`/`parent`/`lot` between `u = parent v` and its
sole child `d`, in worst-case `O(log σ + 1)` time. -/
@[expose] def ConcreteSTree.removeSufContractNode (st : ConcreteSTree α) (v : ℕ) (p : ℕ × ℕ) :
    ConcreteSTree α × ℕ :=
  let u := (st.parent v).getD 0
  match (st.edges v).toList, st.nodeChar v (st.depth u) with
  | [(_, d)], some a =>
    let insCost := (BTree.insertQ 2 a d (st.edges u)).countQueries BTree.orderOracle
    let st1 := st.sufListRemove v p
    let lot1 := st1.lot.removeLeaf (2 * v) (2 * v + 1)
    let lot2 := lot1.contractNode (2 * u) (2 * v) (2 * d)
    let st2 : ConcreteSTree α := {
      st1 with
      activeNodes := st1.activeNodes.erase v
      numActiveNodes := st1.numActiveNodes - 1
      edges := fun x =>
        if x = v then .leaf
        else if x = u then BTree.insert 2 a d (st1.edges u)
        else st1.edges x
      parent := fun x =>
        if x = d then some u
        else if x = v then none
        else st1.parent x
      slink := fun x => if x = v then none else st1.slink x
      lot := lot2
      numEdges := st1.numEdges - 1
    }
    (st2, insCost + 4)
  | _, _ => (st, 1)

theorem ConcreteSTree.removeSufContractNode_spec [Fintype α]
    {S' : ActiveSet α} {occ st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ ∅ st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S' label)
    (hstr_S' : ∀ j ∈ S'.ids, (st.strArr j).toList = S'.strOf j)
    {v : ℕ} {p : ℕ × ℕ}
    (hsub_occ : activeOcc S' ⊆ occ.erase p)
    (hclosed : ∀ w, w ≠ [] → IsOccNode st.strArr (occ.erase p) w →
      IsOccNode st.strArr (occ.erase p) w.tail)
    (hv : v ∈ st.activeNodes) (hv0 : v ≠ 0)
    (hp : p ∈ sufList v) (hsc1 : st.sufCount v = 1) (hdeg1 : (st.edges v).size = 1) :
    let (st', cost) := st.removeSufContractNode v p
    let sufList' := fun x => if x = v then (sufList v).erase p else sufList x
    cost ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + 4 ∧
    ∃ lN' lL' lC' lLO',
      st'.CoreValidRep (occ.erase p) ∅ label sufList' lN' lL' lC' lLO' lR ∧
      st'.ComTrieValid S' label ∧
      st'.activeNodes = st.activeNodes.erase v ∧
      (∀ x ≠ v, st'.slink x = st.slink x) ∧
      st'.strArr = st.strArr ∧ st'.activeStrIds = st.activeStrIds ∧
      st'.totalStrLen = st.totalStrLen := by
  dsimp only [ConcreteSTree.removeSufContractNode]
  obtain ⟨hdll1, hcnt1, hmem1, htot1⟩ := sufListRemove_dll_spec hC hv hp
  have hp_lab : (st.strArr p.1).toList.drop p.2 = label v := ((hC.sufList_mem v hv p).mp hp).2
  have hwf_v := hC.edges_wf v hv
  obtain ⟨cd, d, htl_v, hlk_vd, hlk_v_none⟩ := btree_toList_eq_singleton_of_size_one hwf_v hdeg1
  obtain ⟨hd_mem, hvd_ext, hmid_vd⟩ := (hC.edges_spec v hv cd d).mp hlk_vd
  have hvd_pre : label v <+: label d := (List.prefix_append _ _).trans hvd_ext
  have hlen_vd : (label v).length < (label d).length := by
    have := hvd_ext.length_le; simp at this; omega
  have hdv : d ≠ v := fun h => by rw [h] at hlen_vd; omega
  have hd0 : d ≠ 0 := fun h => by rw [h, hC.label_root] at hlen_vd; simp at hlen_vd
  obtain ⟨u, hu_mem, a_old, hpar_v, hlk_uv⟩ := hC.parent_spec v hv hv0
  obtain ⟨_, huv_ext, hmid_uv⟩ := (hC.edges_spec u hu_mem a_old v).mp hlk_uv
  have huv_pre : label u <+: label v := (List.prefix_append _ _).trans huv_ext
  have hlen_uv : (label u).length < (label v).length := by
    have := huv_ext.length_le; simp at this; omega
  have huv_ne : u ≠ v := fun h => by rw [h] at hlen_uv; omega
  have hud_ne : u ≠ d := fun h => by rw [h] at hlen_uv; omega
  obtain ⟨a, hnc_u, huv_ext'⟩ := nodeChar_prefix_ext hC hu_mem hv huv_pre huv_ne
  have ha_eq : a = a_old := by
    obtain ⟨r₁, hr₁⟩ := huv_ext'; obtain ⟨r₂, hr₂⟩ := huv_ext
    have hget : (label u ++ [a] ++ r₁)[(label u).length]? =
        (label u ++ [a_old] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
    simpa [List.append_assoc] using hget
  subst a_old
  simp only [hpar_v, Option.getD_some, htl_v, hnc_u]
  -- `OccSubstr` is unchanged because `d` has a surviving suffix in `occ.erase p`!
  have hsub_surv : OccSubstr st.strArr (occ.erase p) (label v) := by
    obtain ⟨r, hr_occ, _, hr_pre⟩ := hC.nodeWitness_spec hd_mem hd0
    have hrp : r ≠ p := fun h => by
      subst h; have := (hvd_ext.trans hr_pre).length_le
      rw [hp_lab] at this; simp at this
    exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr_occ⟩, hvd_pre.trans hr_pre⟩
  have hsub_iff : ∀ w, OccSubstr st.strArr (occ.erase p) w ↔ OccSubstr st.strArr occ w :=
    fun w => by
    constructor
    · exact OccSubstr.mono (Finset.erase_subset p occ)
    · rintro (rfl | ⟨r, hr, hwr⟩)
      · exact Or.inl rfl
      · by_cases hrp : r = p
        · subst hrp; exact hsub_surv.of_prefix (hp_lab ▸ hwr)
        · exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, hwr⟩
  -- `label v` is NO LONGER an `IsOccNode` in `occ.erase p`:
  have hv_not_node : ¬ IsOccNode st.strArr (occ.erase p) (label v) := by
    rintro (hnil | ⟨r, hr, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
    · exact hv0 (hC.label_inj v hv 0 hC.root_mem (hnil.trans hC.label_root.symm))
    · have hr_mem : r ∈ (sufList v).erase p := by
        simpa using (hmem1 v hv r).mpr ⟨hr, hEq⟩
      have hlen0 : ((sufList v).erase p).length = 0 := by
        rw [List.length_erase_of_mem hp, ← hC.sufCount_eq v hv, hsc1]
      rw [List.eq_nil_of_length_eq_zero hlen0] at hr_mem; simp at hr_mem
    · have hex_ed : ∀ ch, OccSubstr st.strArr occ (label v ++ [ch]) →
          ∃ y, BTree.lookup ch (st.edges v) = some y := by
        intro ch hch
        rcases hch with hnil | ⟨r, hr, hpre⟩
        · simp at hnil
        · obtain ⟨y, hy, hy_lab⟩ := hC.label_surj _ (Or.inr (Or.inl ⟨r, hr, rfl⟩))
          have hvy : v ≠ y := fun h => by
            have := (h ▸ hy_lab ▸ hpre).length_le; simp at this
          obtain ⟨ch', c', hlk', _, hc'y⟩ :=
            hC.exists_child_prefix hv hy ((List.prefix_append _ _).trans (hy_lab ▸ hpre)) hvy
          have hch_eq : ch' = ch := by
            obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec v hv ch' c').mp hlk').2.1.trans hc'y
            obtain ⟨r₂, hr₂⟩ := hy_lab ▸ hpre
            have hget : (label v ++ [ch'] ++ r₁)[(label v).length]? =
                (label v ++ [ch] ++ r₂)[(label v).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          exact ⟨c', hch_eq ▸ hlk'⟩
      obtain ⟨y₁, hy₁⟩ := hex_ed c₁ ((hsub_iff _).mp h1)
      obtain ⟨y₂, hy₂⟩ := hex_ed c₂ ((hsub_iff _).mp h2)
      have h1c : c₁ = cd := by by_contra hne'; rw [hlk_v_none c₁ hne'] at hy₁; simp at hy₁
      have h2c : c₂ = cd := by by_contra hne'; rw [hlk_v_none c₂ hne'] at hy₂; simp at hy₂
      exact hne (h1c.trans h2c.symm)
  have hnode_iff : ∀ w, IsOccNode st.strArr (occ.erase p) w ↔
      IsOccNode st.strArr occ w ∧ w ≠ label v := by
    intro w; constructor
    · intro hw; exact ⟨hw.mono (Finset.erase_subset p occ), fun h => hv_not_node (h ▸ hw)⟩
    · rintro ⟨rfl | ⟨r, hr, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩, hnw⟩
      · exact Or.inl rfl
      · have hrp : r ≠ p := fun h => hnw (hEq.symm.trans (h ▸ hp_lab))
        exact Or.inr (Or.inl ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, hEq⟩)
      · exact Or.inr (Or.inr ⟨c₁, c₂, hne, (hsub_iff _).mpr h1, (hsub_iff _).mpr h2⟩)
  -- Helper: any surviving `IsOccNode` extending `label u ++ [a]` has `label d <+: z`.
  have hdz_of_ua : ∀ z, IsOccNode st.strArr (occ.erase p) z → label u ++ [a] <+: z →
      label d <+: z := by
    intro z hzn huz
    obtain ⟨y, hy, hy_lab⟩ := hC.label_surj z ((hnode_iff z).mp hzn).1
    have huy : u ≠ y := fun h => by
      have := (h ▸ hy_lab ▸ huz).length_le; simp at this
    obtain ⟨a', c', hlk', _, hc'y⟩ :=
      hC.exists_child_prefix hu_mem hy ((List.prefix_append _ _).trans (hy_lab ▸ huz)) huy
    have ha' : a' = a := by
      obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu_mem a' c').mp hlk').2.1.trans hc'y
      obtain ⟨r₂, hr₂⟩ := hy_lab ▸ huz
      have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
          (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
      simpa [List.append_assoc] using hget
    have hc'v : c' = v := Option.some.inj ((ha' ▸ hlk').symm.trans hlk_uv)
    subst c'
    have hvy : v ≠ y := fun h => ((hnode_iff z).mp hzn).2 (hy_lab.symm.trans (h ▸ rfl))
    obtain ⟨ch', c'', hlk'', _, hc''y⟩ := hC.exists_child_prefix hv hy hc'y hvy
    have hch' : ch' = cd := by by_contra hne; rw [hlk_v_none ch' hne] at hlk''; simp at hlk''
    have hc''d : c'' = d := Option.some.inj ((hch' ▸ hlk'').symm.trans hlk_vd)
    exact hy_lab ▸ hc''d ▸ hc''y
  -- `LeafOrderTree` step 1 (`removeLeaf`) + step 2 (`contractNode`):
  have h2u_mem : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩
  have h2v_mem : 2 * v ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hpos_v : 0 < st.sufCount v := by omega
  have h2v1_leaf : 2 * v + 1 ∈ lL :=
    hC.lotLeaves_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hpos_v⟩, rfl⟩
  have h2v1_ch : 2 * v + 1 ∈ lC (2 * v) :=
    (hC.lotChildren_mem v hv (2 * v + 1)).mpr (Or.inr ⟨hpos_v, rfl⟩)
  have h2d_ch : 2 * d ∈ lC (2 * v) :=
    (hC.lotChildren_mem v hv (2 * d)).mpr (Or.inl ⟨cd, d, hlk_vd, rfl⟩)
  have h2v_ch : 2 * v ∈ lC (2 * u) :=
    (hC.lotChildren_mem u hu_mem (2 * v)).mpr (Or.inl ⟨a, v, hlk_uv, rfl⟩)
  have hlen_lC_v : (lC (2 * v)).length ≥ 2 := by
    rw [lotChildren_length_eq hC hv]; simp [hpos_v, hdeg1]
  have hlot1_base := LeafOrderTree.removeLeaf_validBase hC.lot_valid.toValidBase
    h2v_mem h2v1_leaf h2v1_ch (Or.inr hlen_lC_v)
  dsimp only at hlot1_base
  have h2v_erase_eq : (lC (2 * v)).erase (2 * v + 1) = [2 * d] := by
    have hnd_v := (hC.lot_valid.sib (2 * v) h2v_mem).nodup
    refine nodup_eq_singleton_of_forall (hnd_v.erase _)
      ((hnd_v.mem_erase_iff).mpr ⟨by omega, h2d_ch⟩) fun z hz => ?_
    obtain ⟨hne, hzm⟩ := hnd_v.mem_erase_iff.mp hz
    rcases (hC.lotChildren_mem v hv z).mp hzm with ⟨c', w', hlk', rfl⟩ | ⟨_, rfl⟩
    · have hc' : c' = cd := by by_contra hne'; rw [hlk_v_none c' hne'] at hlk'; simp at hlk'
      have hw' : w' = d := Option.some.inj ((hc' ▸ hlk').symm.trans hlk_vd)
      rw [hw']
    · exact absurd rfl hne
  have hNR1 : ∀ x ∈ lN, x ≠ 0 → x ≠ 2 * v →
      ((if x = 2 * v then (lC (2 * v)).erase (2 * v + 1) else lC x).length ≥ 2 ∨
        ∃ ℓ ∈ lL.erase (2 * v + 1),
          (if x = 2 * v then (lC (2 * v)).erase (2 * v + 1) else lC x) = [ℓ]) := by
    intro x hx hx0 hxv
    simp only [hxv, ↓reduceIte]
    rcases hC.lot_valid.nonroot_children x hx hx0 with h2 | ⟨ℓ, hℓ, h1⟩
    · exact Or.inl h2
    · have hne : ℓ ≠ 2 * v + 1 := fun h =>
        hC.lot_valid.children_disj (2 * v) h2v_mem x hx (Ne.symm hxv) (2 * v + 1) h2v1_ch
          (by rw [h1, ← h]; simp)
      exact Or.inr ⟨ℓ, Finset.mem_erase.mpr ⟨hne, hℓ⟩, h1⟩
  have h2v_ch1 : 2 * v ∈ (if 2 * u =
    2 * v then (lC (2 * v)).erase (2 * v + 1) else lC (2 * u)) := by
    simp [show 2 * u ≠ 2 * v by omega, h2v_ch]
  have hlot2 := LeafOrderTree.contractNode_valid (c := 2 * d) hlot1_base hNR1 h2u_mem h2v_mem
    (by omega) h2v_ch1 (by simp only [↓reduceIte, h2v_erase_eq])
  have hwf_u := hC.edges_wf u hu_mem
  have hcost_ins := btree_insertQ_cost_le hwf_u a d
  have hsz_u : (BTree.insert 2 a d (st.edges u)).size = (st.edges u).size := by
    rw [BTree.size_insert hwf_u a d, hlk_uv]; simp
  set st1 := st.sufListRemove v p
  set st2 : ConcreteSTree α := {
    st1 with
    activeNodes := st1.activeNodes.erase v
    numActiveNodes := st1.numActiveNodes - 1
    edges := fun x =>
      if x = v then .leaf
      else if x = u then BTree.insert 2 a d (st1.edges u)
      else st1.edges x
    parent := fun x =>
      if x = d then some u
      else if x = v then none
      else st1.parent x
    slink := fun x => if x = v then none else st1.slink x
    lot := (st1.lot.removeLeaf (2 * v) (2 * v + 1)).contractNode (2 * u) (2 * v) (2 * d)
    numEdges := st1.numEdges - 1
  }
  have hT2 : st2.ComTrieValid S' label :=
    comTrieValid_of_erase_nodes hT hstr_S' hsub_occ (Finset.erase_subset v _)
      (fun x hx hxn => Finset.mem_erase.mpr ⟨fun h => hv_not_node (h ▸ hxn), hx⟩)
      rfl rfl rfl rfl rfl rfl rfl
  refine ⟨by omega, lN.erase (2 * v), lL.erase (2 * v + 1),
    fun x => if x = 2 * u then LeafOrderTree.listReplace (lC (2 * u)) (2 * v) (2 * d)
      else if x = 2 * v then (lC (2 * v)).erase (2 * v + 1) else lC x,
    fun x => (lLO x).erase (2 * v + 1),
    { occ_bounds := fun r hr => hC.occ_bounds r (Finset.mem_of_mem_erase hr)
      root_mem := Finset.mem_erase.mpr ⟨hv0.symm, hC.root_mem⟩
      numActive_eq := by
        simp only [st2, st1, ConcreteSTree.sufListRemove_numActiveNodes,
          ConcreteSTree.sufListRemove_activeNodes]
        rw [Finset.card_erase_of_mem hv, hC.numActive_eq]
      lt_next := fun x hx => hC.lt_next x (Finset.mem_of_mem_erase hx)
      label_root := hC.label_root
      depth_eq := fun x hx => hC.depth_eq x (Finset.mem_of_mem_erase hx)
      label_mem := fun x hx =>
        (hnode_iff _).mpr ⟨hC.label_mem x (Finset.mem_of_mem_erase hx),
          fun h => (Finset.mem_erase.mp hx).1 (hC.label_inj x (Finset.mem_of_mem_erase hx) v hv h)⟩
      label_inj := fun x hx y hy =>
        hC.label_inj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      label_surj := fun w hw => by
        obtain ⟨hw0, hnw⟩ := (hnode_iff w).mp hw
        obtain ⟨x, hx, hxl⟩ := hC.label_surj w hw0
        exact ⟨x, Finset.mem_erase.mpr ⟨fun h => hnw (hxl.symm.trans (h ▸ rfl)), hx⟩, hxl⟩
      edges_wf := fun x hx => by
        have hxv := (Finset.mem_erase.mp hx).1
        have hxm := (Finset.mem_erase.mp hx).2
        simp only [st2, st1, ConcreteSTree.sufListRemove_edges, hxv, ↓reduceIte]
        split_ifs with hxu
        · subst x; exact hwf_u.insert a d
        · exact hC.edges_wf x hxm
      edges_spec := fun x hx b w => by
        have hxv := (Finset.mem_erase.mp hx).1
        have hxm := (Finset.mem_erase.mp hx).2
        simp only [st2, st1, ConcreteSTree.sufListRemove_edges,
          ConcreteSTree.sufListRemove_activeNodes, hxv, ↓reduceIte]
        by_cases hxu : x = u
        · subst x
          simp only [↓reduceIte, BTree.lookup_insert hwf_u]
          by_cases hba : b = a
          · subst b
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨Finset.mem_erase.mpr ⟨hdv, hd_mem⟩, huv_ext'.trans hvd_pre,
                fun z hzn huz hzd => ?_⟩
              obtain ⟨hz0, hznv⟩ := (hnode_iff z).mp hzn
              by_cases hle : z.length ≤ (label v).length
              · rcases hmid_uv z hz0 huz (List.prefix_of_prefix_length_le hzd hvd_pre hle) with
                    h1 | h2
                · exact Or.inl h1
                · exact absurd h2 hznv
              · rcases hmid_vd z hz0 (List.prefix_of_prefix_length_le hvd_pre hzd (by omega))
                    hzd with h1 | h2
                · exact absurd h1 hznv
                · exact Or.inr h2
            · rintro ⟨hwm, hpre, hmid⟩
              have hwn : IsOccNode st.strArr (occ.erase p) (label w) :=
                (hnode_iff _).mpr ⟨hC.label_mem w (Finset.mem_of_mem_erase hwm),
                  fun h => (Finset.mem_erase.mp hwm).1
                    (hC.label_inj w (Finset.mem_of_mem_erase hwm) v hv h)⟩
              have hdw : label d <+: label w := hdz_of_ua (label w) hwn hpre
              have hdn : IsOccNode st.strArr (occ.erase p) (label d) :=
                (hnode_iff _).mpr ⟨hC.label_mem d hd_mem,
                  fun h => hdv (hC.label_inj d hd_mem v hv h)⟩
              rcases hmid (label d) hdn (huv_pre.trans hvd_pre) hdw with h1 | h2
              · exact absurd (hC.label_inj d hd_mem u hu_mem h1) hud_ne.symm
              · exact hC.label_inj d hd_mem w (Finset.mem_of_mem_erase hwm) h2
          · simp only [hba, ↓reduceIte, hC.edges_spec u hu_mem b w]
            constructor
            · rintro ⟨hwm, hpre, hmid⟩
              have hwv : w ≠ v := fun h => by
                subst w
                obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := huv_ext'
                have hget : (label u ++ [b] ++ r₁)[(label u).length]? =
                    (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                exact hba (by simpa [List.append_assoc] using hget)
              exact ⟨Finset.mem_erase.mpr ⟨hwv, hwm⟩, hpre,
                fun z hzn huz hzw => hmid z ((hnode_iff z).mp hzn).1 huz hzw⟩
            · rintro ⟨hwm, hpre, hmid⟩
              refine ⟨Finset.mem_of_mem_erase hwm, hpre, fun z hz0 huz hzw => ?_⟩
              have hznv : z ≠ label v := by
                intro hEq; rw [hEq] at hzw
                obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := huv_ext'.trans hzw
                have hget : (label u ++ [b] ++ r₁)[(label u).length]? =
                    (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                exact hba (by simpa [List.append_assoc] using hget)
              exact hmid z ((hnode_iff z).mpr ⟨hz0, hznv⟩) huz hzw
        · simp only [hxu, ↓reduceIte, hC.edges_spec x hxm b w]
          constructor
          · rintro ⟨hwm, hpre, hmid⟩
            have hwv : w ≠ v := fun h => by
              subst w
              have hxv_p : label x <+: label v := (List.prefix_append _ _).trans hpre
              have hlen_x : (label x).length < (label v).length := by
                have := hpre.length_le; simp at this; omega
              by_cases hle : (label x).length ≤ (label u).length
              · rcases hmid (label u) (hC.label_mem u hu_mem)
                    (List.prefix_of_prefix_length_le hxv_p huv_pre hle) huv_pre with h1 | h2
                · exact hxu (hC.label_inj x hxm u hu_mem h1.symm)
                · exact huv_ne (hC.label_inj u hu_mem v hv h2)
              · rcases hmid_uv (label x) (hC.label_mem x hxm)
                    (List.prefix_of_prefix_length_le huv_pre hxv_p (by omega)) hxv_p with h1 | h2
                · exact hxu (hC.label_inj x hxm u hu_mem h1)
                · rw [h2] at hlen_x; omega
            exact ⟨Finset.mem_erase.mpr ⟨hwv, hwm⟩, hpre,
              fun z hzn hxz hzw => hmid z ((hnode_iff z).mp hzn).1 hxz hzw⟩
          · rintro ⟨hwm, hpre, hmid⟩
            refine ⟨Finset.mem_of_mem_erase hwm, hpre, fun z hz0 hxz hzw => ?_⟩
            have hznv : z ≠ label v := by
              intro hEq; rw [hEq] at hxz hzw
              have hlen_xv : (label x).length < (label v).length :=
                lt_of_le_of_ne hxz.length_le fun h =>
                  hxv (hC.label_inj x hxm v hv (hxz.eq_of_length h))
              by_cases hle : (label x).length ≤ (label u).length
              · rcases hmid (label u) ((hnode_iff _).mpr ⟨hC.label_mem u hu_mem,
                    fun h => huv_ne (hC.label_inj u hu_mem v hv h)⟩)
                    (List.prefix_of_prefix_length_le hxz huv_pre hle) (huv_pre.trans hzw) with
                    h1 | h2
                · exact hxu (hC.label_inj x hxm u hu_mem h1.symm)
                · have := hzw.length_le; rw [← h2] at this; omega
              · rcases hmid_uv (label x) (hC.label_mem x hxm)
                    (List.prefix_of_prefix_length_le huv_pre hxz (by omega)) hxz with h1 | h2
                · exact hxu (hC.label_inj x hxm u hu_mem h1)
                · rw [h2] at hlen_xv; omega
            exact hmid z ((hnode_iff z).mpr ⟨hz0, hznv⟩) hxz hzw
      parent_root := by
        simp [st2, st1, hd0.symm, hv0.symm, hC.parent_root]
      parent_spec := fun w hw hw0 => by
        have hwv := (Finset.mem_erase.mp hw).1
        have hwm := (Finset.mem_erase.mp hw).2
        simp only [st2, st1, ConcreteSTree.sufListRemove_parent,
          ConcreteSTree.sufListRemove_edges, ConcreteSTree.sufListRemove_activeNodes]
        by_cases hwd : w = d
        · subst w
          exact ⟨u, Finset.mem_erase.mpr ⟨huv_ne, hu_mem⟩, a, by simp,
            by simp [huv_ne, BTree.lookup_insert hwf_u]⟩
        · obtain ⟨x, hx, b, hpar_w, hlk_xw⟩ := hC.parent_spec w hwm hw0
          have hxv : x ≠ v := fun h => by
            subst x
            have hbc : b = cd := by by_contra hne; rw [hlk_v_none b hne] at hlk_xw; simp at hlk_xw
            rw [hbc, hlk_vd] at hlk_xw; exact hwd (Option.some.inj hlk_xw).symm
          refine ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, b, by simp [hwd, hwv, hpar_w], ?_⟩
          simp only [hxv, ↓reduceIte]
          by_cases hxu : x = u
          · subst x
            have hba : b ≠ a := fun h => by
              rw [h, hlk_uv] at hlk_xw; exact hwv (Option.some.inj hlk_xw).symm
            simp [BTree.lookup_insert hwf_u, hba, hlk_xw]
          · simp [hxu, hlk_xw]
      slink_root := by
        simp [st2, st1, hv0.symm, hC.slink_root]
      slink_spec := fun x hx hx0 _ => by
        have hxv := (Finset.mem_erase.mp hx).1
        have hxm := (Finset.mem_erase.mp hx).2
        obtain ⟨sx, hsx, hsl, hxl⟩ := hC.slink_spec x hxm hx0 (by simp)
        have hxn : IsOccNode st.strArr (occ.erase p) (label x) :=
          (hnode_iff _).mpr ⟨hC.label_mem x hxm, fun h => hxv (hC.label_inj x hxm v hv h)⟩
        have hx_ne_nil : label x ≠ [] := fun h =>
          hx0 (hC.label_inj x hxm 0 hC.root_mem (h.trans hC.label_root.symm))
        have hsx_n : IsOccNode st.strArr (occ.erase p) (label sx) :=
          hxl ▸ hclosed (label x) hx_ne_nil hxn
        have hsxv : sx ≠ v := fun h => hv_not_node (h ▸ hsx_n)
        exact ⟨sx, Finset.mem_erase.mpr ⟨hsxv, hsx⟩, by
          simp [st2, st1, hxv, hsl], hxl⟩
      sufDLL := fun x hx => hdll1 x (Finset.mem_of_mem_erase hx)
      sufCount_eq := fun x hx => hcnt1 x (Finset.mem_of_mem_erase hx)
      sufList_mem := fun x hx r => hmem1 x (Finset.mem_of_mem_erase hx) r
      totalSuf_eq := htot1
      lot_valid := by
        have hlot_eq : st2.lot =
            (st.lot.removeLeaf (2 * v) (2 * v + 1)).contractNode (2 * u) (2 * v) (2 * d) := rfl
        have hch_eq : (fun x => if x = 2 * u then
              LeafOrderTree.listReplace
                (if 2 * u = 2 * v then (lC (2 * v)).erase (2 * v + 1) else lC (2 * u))
                (2 * v) (2 * d)
            else if x = 2 * v then (lC (2 * v)).erase (2 * v + 1) else lC x) =
            (fun x => if x = 2 * u then LeafOrderTree.listReplace (lC (2 * u)) (2 * v) (2 * d)
              else if x = 2 * v then (lC (2 * v)).erase (2 * v + 1) else lC x) := by
          funext x; simp [show 2 * u ≠ 2 * v by omega]
        rw [hlot_eq, ← hch_eq]; exact hlot2
      lotNodes_eq := by
        simp only [st2, st1, ConcreteSTree.sufListRemove_activeNodes]
        rw [hC.lotNodes_eq]
        ext z; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hz, x, hx, rfl⟩; exact ⟨x, ⟨fun h => hz (by omega), hx⟩, rfl⟩
        · rintro ⟨x, ⟨hxv, hx⟩, rfl⟩; exact ⟨by omega, x, hx, rfl⟩
      lotLeaves_eq := by
        rw [hC.lotLeaves_eq]
        ext z
        simp only [st2, st1, ConcreteSTree.sufListRemove_activeNodes,
          ConcreteSTree.sufListRemove_sufCount, Finset.mem_erase, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro ⟨hz, x, ⟨hx, hpos⟩, rfl⟩
          have hxv : x ≠ v := fun h => hz (by omega)
          exact ⟨x, ⟨⟨hxv, hx⟩, by simpa [hxv] using hpos⟩, rfl⟩
        · rintro ⟨x, ⟨⟨hxv, hx⟩, hpos⟩, rfl⟩
          simp only [hxv, ↓reduceIte] at hpos
          exact ⟨by omega, x, ⟨hx, hpos⟩, rfl⟩
      lotChildren_mem := fun x hx z => by
        have hxv := (Finset.mem_erase.mp hx).1
        have hxm := (Finset.mem_erase.mp hx).2
        simp only [st2, st1, ConcreteSTree.sufListRemove_edges,
          ConcreteSTree.sufListRemove_sufCount]
        have h2ne : 2 * x ≠ 2 * v := by omega
        by_cases hxu : x = u
        · subst x
          simp only [↓reduceIte, huv_ne,
            LeafOrderTree.mem_listReplace_iff (hC.lot_valid.sib (2 * u) h2u_mem).nodup h2v_ch,
            hC.lotChildren_mem u hu_mem z, BTree.lookup_insert hwf_u]
          constructor
          · rintro (rfl | ⟨⟨c, w, hlk, rfl⟩ | ⟨hpos, rfl⟩, hzne⟩)
            · exact Or.inl ⟨a, d, by simp, rfl⟩
            · have hca : c ≠ a := fun h => by
                rw [h, hlk_uv] at hlk; exact hzne (by rw [Option.some.inj hlk])
              exact Or.inl ⟨c, w, by simp [hca, hlk], rfl⟩
            · exact Or.inr ⟨hpos, rfl⟩
          · rintro (⟨c, w, hlk, rfl⟩ | ⟨hpos, rfl⟩)
            · by_cases hca : c = a
              · simp only [hca, ↓reduceIte, Option.some.injEq] at hlk
                exact Or.inl (by rw [hlk])
              · simp only [hca, ↓reduceIte] at hlk
                have hwv : w ≠ v := fun h => by
                  subst w
                  obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu_mem c v).mp hlk).2.1
                  obtain ⟨r₂, hr₂⟩ := huv_ext'
                  have hget : (label u ++ [c] ++ r₁)[(label u).length]? =
                      (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                  exact hca (by simpa [List.append_assoc] using hget)
                exact Or.inr ⟨Or.inl ⟨c, w, hlk, rfl⟩, by omega⟩
            · exact Or.inr ⟨Or.inr ⟨hpos, rfl⟩, by omega⟩
        · have h2xu : 2 * x ≠ 2 * u := by omega
          simp only [h2xu, h2ne, hxv, hxu, ↓reduceIte, hC.lotChildren_mem x hxm z]
      numEdges_eq := by
        simp only [st2, st1, ConcreteSTree.sufListRemove_numEdges,
          ConcreteSTree.sufListRemove_activeNodes, ConcreteSTree.sufListRemove_edges]
        rw [hC.numEdges_eq]
        have hsum : ∑ x ∈ st.activeNodes.erase v,
            (if x = v then BTree.leaf else if x = u then BTree.insert 2 a d (st.edges u)
              else st.edges x).size = ∑ x ∈ st.activeNodes.erase v, (st.edges x).size := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxv := (Finset.mem_erase.mp hx).1
          simp only [hxv, ↓reduceIte]
          split_ifs with hxu
          · subst x; exact hsz_u
          · rfl
        rw [hsum, ← Finset.add_sum_erase _ (fun x => (st.edges x).size) hv, hdeg1]; omega },
    hT2, rfl, fun x hxv => by simp [st1, hxv],
    rfl, rfl, rfl⟩

end SuffixTreeDeleteOps

end Papers.arxiv_2407_17814
