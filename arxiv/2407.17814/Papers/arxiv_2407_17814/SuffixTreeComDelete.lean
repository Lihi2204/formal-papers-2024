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

public import Papers.arxiv_2407_17814.SuffixTreeComContract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Phase 1 of Suffix-Tree Deletion: Compacted-Trie Deletion (`comTrieDelete`)

Updates the induced compacted trie (`ComTrieValid S → ComTrieValid (S.erase i)`) in worst-case
`O(|S_i| + log σ)` time before Phase 2 removes the suffixes of `S_i` from `STree`
(`main.tex:899–940`).

## Main definitions

* `ConcreteSTree.comTrieDelete`: full Phase 1 compacted-trie deletion (`O(|S_i| + log σ)`).

## Main results

* `ConcreteSTree.comTrieDelete_spec`: upgrades `ComTrieValid S` to `ComTrieValid (S.erase i)` while
  preserving `CoreValidRep (activeOcc S) ∅` in worst-case `O(|S_i| + log σ)` time.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section ComTrieDelete

variable {α : Type} [LinearOrder α]

/-! ## Phase 1: `comTrieDelete` -/

/-- Phase 1 of suffix-tree deletion (`main.tex:899–940`): updates `ComTrieValid S` to
`ComTrieValid (S.erase i)` in worst-case `O(|S_i| + log σ)` time while keeping `CoreValidRep`
untouched. -/
@[expose] def ConcreteSTree.comTrieDelete (st : ConcreteSTree α) (i : ℕ) :
    ConcreteSTree α × ℕ :=
  let v0 := st.strNode i
  let deg := (st.comEdges v0).size
  if 2 ≤ deg then
    -- Case A: `v0` has `≥ 2` `ComTrie` children, so it stays branching in `ComTrie(S.erase i)`.
    ({ st with strId := fun x => if x = v0 then none else st.strId x }, 2)
  else if deg = 1 then
    -- Case B: `v0` has 1 `ComTrie` child; clear `strId` and contract `v0` out of `ComTrie`.
    let st1 : ConcreteSTree α := { st with strId := fun x => if x = v0 then none else st.strId x }
    let (st2, cCost) := st1.contractComNode v0
    (st2, cCost + 2)
  else
    -- Case C: `v0` is a `ComTrie` leaf. Clear `inTrie` on `(q0, v0]`, erase edge `(q0, v0)`,
    -- and contract `q0` if it becomes a non-root degree-1 non-string node.
    let q0 := (st.comParent v0).getD 0
    match st.nodeChar v0 (st.depth q0) with
    | none => (st, 1)
    | some c0 =>
      let erCost := (BTree.eraseQ 2 c0 (st.comEdges q0)).countQueries BTree.orderOracle
      let ceQ' := BTree.erase 2 c0 (st.comEdges q0)
      let (st1, cSteps) := st.clearTrieAncestors q0 (st.depth v0 - st.depth q0) v0
      let st2 : ConcreteSTree α := {
        st1 with
        strId := fun x => if x = v0 then none else st1.strId x
        comParent := fun x => if x = v0 then none else st1.comParent x
        comEdges := fun x => if x = v0 then .leaf else if x = q0 then ceQ' else st1.comEdges x
        numComEdges := st1.numComEdges - 1
      }
      if q0 ≠ 0 && (st2.strId q0).isNone && ceQ'.size = 1 then
        let (st3, kCost) := st2.contractComNode q0
        (st3, erCost + cSteps + kCost + 5)
      else
        (st2, erCost + cSteps + 4)

omit [LinearOrder α] in
/-- Helper: characterizing `Trie(S.erase i)` and `ComTrie(S.erase i)` when `S.strOf i` is a strict
prefix of another active string in `S` (`deg ≥ 1`). -/
private theorem trie_com_erase_of_proper_prefix {S : ActiveSet α} {i : ℕ} (hi : i ∈ S.ids)
    (hpref : ∃ j ∈ S.ids, j ≠ i ∧ S.strOf i <+: S.strOf j) :
    (∀ w, IsActiveTrieNode (S.erase i) w ↔ IsActiveTrieNode S w) ∧
    (∀ w, IsActiveComTrieNode (S.erase i) w ↔
      IsActiveComTrieNode S w ∧ (w = S.strOf i → IsActiveTrieBranching S w)) := by
  obtain ⟨j0, hj0, hji0, hpre0⟩ := hpref
  have htrie : ∀ w, IsActiveTrieNode (S.erase i) w ↔ IsActiveTrieNode S w := by
    intro w
    simp only [isActiveTrieNode_iff, ActiveSet.erase_ids, ActiveSet.erase_strOf, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨j, ⟨hne, hj⟩, hpre⟩)
      · exact Or.inl rfl
      · simp only [hne, ↓reduceIte] at hpre; exact Or.inr ⟨j, hj, hpre⟩
    · rintro (rfl | ⟨j, hj, hpre⟩)
      · exact Or.inl rfl
      · by_cases hji : j = i
        · subst hji
          exact Or.inr ⟨j0, ⟨hji0, hj0⟩, by simpa [hji0] using hpre.trans hpre0⟩
        · exact Or.inr ⟨j, ⟨hji, hj⟩, by simpa [hji] using hpre⟩
  refine ⟨htrie, fun w => ?_⟩
  simp only [isActiveComTrieNode_iff, isActiveTrieBranching_iff, htrie]
  simp only [ActiveSet.erase_ids, ActiveSet.erase_strOf, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨j, ⟨hne, hj⟩, hEq⟩ | hbr)
    · exact ⟨Or.inl rfl, fun h => absurd h.symm (S.nonempty i hi)⟩
    · simp only [hne, ↓reduceIte] at hEq
      refine ⟨Or.inr (Or.inl ⟨j, hj, hEq⟩), fun hw => ?_⟩
      exfalso; exact hne (S.injOn hj hi (hEq.trans hw))
    · exact ⟨Or.inr (Or.inr hbr), fun _ => hbr⟩
  · rintro ⟨rfl | ⟨j, hj, hEq⟩ | hbr, hcond⟩
    · exact Or.inl rfl
    · by_cases hji : j = i
      · subst hji; exact Or.inr (Or.inr (hcond hEq.symm))
      · exact Or.inr (Or.inl ⟨j, ⟨hji, hj⟩, by simpa [hji] using hEq⟩)
    · exact Or.inr (Or.inr hbr)

/-- Helper: characterizing `Trie(S.erase i)` and `ComTrie(S.erase i)` when `S.strOf i` is a leaf of
`ComTrie(S)` with parent `qStr` (`deg = 0`). -/
private theorem trie_com_erase_leaf {S : ActiveSet α} {i : ℕ} {qStr : List α} (hi : i ∈ S.ids)
    (hq_in : IsActiveTrieNode (S.erase i) qStr)
    (hq_pre : qStr <+: S.strOf i) (hq_ne : qStr ≠ S.strOf i)
    (hno_branch : ∀ w, qStr <+: w → w <+: S.strOf i → w ≠ qStr →
      ∀ j ∈ S.ids, j ≠ i → ¬ (w <+: S.strOf j)) :
    (∀ w, IsActiveTrieNode (S.erase i) w ↔
      IsActiveTrieNode S w ∧ ¬ (qStr <+: w ∧ w <+: S.strOf i ∧ w ≠ qStr)) ∧
    (∀ w, IsActiveComTrieNode (S.erase i) w ↔
      IsActiveComTrieNode S w ∧ w ≠ S.strOf i ∧
        (w = qStr → IsActiveComTrieNode (S.erase i) qStr)) := by
  have htrie : ∀ w, IsActiveTrieNode (S.erase i) w ↔
      IsActiveTrieNode S w ∧ ¬ (qStr <+: w ∧ w <+: S.strOf i ∧ w ≠ qStr) := by
    intro w
    simp only [isActiveTrieNode_iff, ActiveSet.erase_ids, ActiveSet.erase_strOf, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨j, ⟨hne, hj⟩, hpre⟩)
      · exact ⟨Or.inl rfl, fun ⟨h1, _, hne⟩ => hne (List.prefix_nil.mp h1).symm⟩
      · simp only [hne, ↓reduceIte] at hpre
        exact ⟨Or.inr ⟨j, hj, hpre⟩, fun ⟨h1, h2, h3⟩ => hno_branch w h1 h2 h3 j hj hne hpre⟩
    · rintro ⟨rfl | ⟨j, hj, hpre⟩, hnot⟩
      · exact Or.inl rfl
      · by_cases hji : j = i
        · subst hji
          by_cases hle : w.length ≤ qStr.length
          · simpa [isActiveTrieNode_iff, ActiveSet.erase_ids, ActiveSet.erase_strOf,
              Finset.mem_erase] using
              hq_in.of_prefix (List.prefix_of_prefix_length_le hpre hq_pre hle)
          · exfalso; apply hnot
            refine ⟨List.prefix_of_prefix_length_le hq_pre hpre (by omega), hpre, fun h => by
              rw [h] at hle; omega⟩
        · exact Or.inr ⟨j, ⟨hji, hj⟩, by simpa [hji] using hpre⟩
  refine ⟨htrie, fun w => ?_⟩
  constructor
  · intro hwc
    have hwt : IsActiveTrieNode (S.erase i) w :=
      mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced (S.erase i)).2.1
        ((obs_suffix_tree_induced (S.erase i)).1 (mem_activeComTrieNodes_iff.mpr hwc)))
    have hne_si : w ≠ S.strOf i := fun h =>
      ((htrie w).mp hwt).2 ⟨h ▸ hq_pre, h ▸ List.prefix_rfl, h ▸ hq_ne.symm⟩
    refine ⟨?_, hne_si, fun h => h ▸ hwc⟩
    rcases hwc with rfl | ⟨j, hj, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩
    · exact Or.inl rfl
    · have hje := Finset.mem_erase.mp hj
      simp only [ActiveSet.erase_strOf_ne _ _ hje.1] at hEq
      exact Or.inr (Or.inl ⟨j, hje.2, hEq⟩)
    · exact Or.inr (Or.inr ⟨c₁, c₂, hne, ((htrie _).mp h1).1, ((htrie _).mp h2).1⟩)
  · rintro ⟨hwc, hne_si, hq_ok⟩
    by_cases hwq : w = qStr
    · exact hwq ▸ hq_ok hwq
    · rcases hwc with rfl | ⟨j, hj, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩
      · exact Or.inl rfl
      · have hji : j ≠ i := fun h => hne_si (hEq.symm.trans (h ▸ rfl))
        exact Or.inr (Or.inl ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, by simpa [hji] using hEq⟩)
      · have hnot_in : ∀ c₁ c₂, c₁ ≠ c₂ → IsActiveTrieNode S (w ++ [c₁]) →
            IsActiveTrieNode S (w ++ [c₂]) →
            ¬ (qStr <+: w ++ [c₁] ∧ w ++ [c₁] <+: S.strOf i ∧ w ++ [c₁] ≠ qStr) := by
          intro a b hab ha hb ⟨hqa, hai, hane⟩
          have hw_ge : qStr.length ≤ w.length := by
            by_contra hlt
            have haq : w ++ [a] <+: qStr :=
              List.prefix_of_prefix_length_le hai hq_pre (by simp; omega)
            exact hane (haq.eq_of_length (le_antisymm haq.length_le hqa.length_le))
          have hqw : qStr <+: w :=
            List.prefix_of_prefix_length_le hqa (List.prefix_append w [a]) hw_ge
          have hwi : w <+: S.strOf i := (List.prefix_append w [a]).trans hai
          rcases hb with hnil | ⟨j, hj, hbj⟩
          · simp at hnil
          · have hji : j ≠ i := by
              intro h; subst h
              obtain ⟨r₁, hr₁⟩ := hai; obtain ⟨r₂, hr₂⟩ := hbj
              have hget : (w ++ [a] ++ r₁)[w.length]? = (w ++ [b] ++ r₂)[w.length]? := by
                rw [hr₁, hr₂]
              exact hab (by simpa [List.append_assoc] using hget)
            exact hno_branch w hqw hwi hwq j hj hji ((List.prefix_append w [b]).trans hbj)
        exact Or.inr (Or.inr ⟨c₁, c₂, hne,
          (htrie _).mpr ⟨h1, hnot_in c₁ c₂ hne h1 h2⟩,
          (htrie _).mpr ⟨h2, hnot_in c₂ c₁ hne.symm h2 h1⟩⟩)

/-- **Phase 1 deletion correctness and worst-case `O(|S_i| + log σ)` bound**:
`st.comTrieDelete i` upgrades `ComTrieValid S` to `ComTrieValid (S.erase i)` while preserving
`CoreValidRep (activeOcc S) ∅`, `activeNodes`, `strArr`, `activeStrIds`, and `totalStrLen`, with
cost `≤ 8 * (Nat.log 2 σ + 1) + 2 * (S.strOf i).length + 9`. -/
theorem ConcreteSTree.comTrieDelete_spec [Fintype α] {S : ActiveSet α}
    {st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) (activeOcc S) ∅
      st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    (hstr : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j) {i : ℕ} (hi : i ∈ S.ids) :
    let (st', cost) := st.comTrieDelete i
    cost ≤ 8 * (Nat.log 2 (Fintype.card α) + 1) + 2 * (S.strOf i).length + 9 ∧
    st'.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR ∧
    st'.ComTrieValid (S.erase i) label ∧
    st'.activeNodes = st.activeNodes ∧ st'.activeStrIds = st.activeStrIds ∧
    st'.strArr = st.strArr ∧ st'.totalStrLen = st.totalStrLen := by
  dsimp only [ConcreteSTree.comTrieDelete]
  set S' := S.erase i
  set v0 := st.strNode i
  obtain ⟨hv0_mem, hv0_lab⟩ : v0 ∈ st.activeNodes ∧ label v0 = S.strOf i := hT.strNode_spec i hi
  have hv0_ne0 : v0 ≠ 0 := fun h => S.nonempty i hi (hv0_lab.symm.trans (h ▸ hC.label_root))
  have hv0_dep : st.depth v0 = (S.strOf i).length := by rw [hC.depth_eq v0 hv0_mem, hv0_lab]
  have hv0_com : IsActiveComTrieNode S (label v0) := Or.inr (Or.inl ⟨i, hi, hv0_lab.symm⟩)
  have hwf_v0 := hT.comEdges_wf v0 hv0_mem
  have hex_com_child : ∀ u ∈ st.activeNodes, IsActiveComTrieNode S (label u) →
      ∀ ch, IsActiveTrieNode S (label u ++ [ch]) →
      ∃ y, BTree.lookup ch (st.comEdges u) = some y := by
    intro u hu hu_com ch hch
    obtain ⟨hd_com, hpre, hsh⟩ := activeDes_spec hch
    have hd_occ : IsOccNode st.strArr (activeOcc S) (activeDes S (label u ++ [ch])) :=
      (isOccNode_activeOcc_iff hstr).mpr
        (mem_streeInducedTrieNodes_iff.mp ((obs_suffix_tree_induced S).1
          (mem_activeComTrieNodes_iff.mpr hd_com))).1
    obtain ⟨y, hy_mem, hy_lab⟩ := hC.label_surj _ hd_occ
    refine ⟨y, (hT.comEdges_spec u hu ch y).mpr ⟨hu_com, hy_mem, hy_lab ▸ hd_com,
      hy_lab ▸ hpre, fun z hzc huz hzy => ?_⟩⟩
    by_cases hzu : z = label u
    · exact Or.inl hzu
    · right
      have hlen_gt : (label u).length < z.length :=
        lt_of_le_of_ne huz.length_le fun h => hzu (huz.eq_of_length h).symm
      have hch_z : label u ++ [ch] <+: z :=
        List.prefix_of_prefix_length_le (hy_lab ▸ hpre) hzy (by simp; omega)
      have hle := hsh z hzc hch_z
      exact hzy.eq_of_length (le_antisymm hzy.length_le (hy_lab ▸ hle))
  have hchild_prop : ∀ c d, BTree.lookup c (st.comEdges v0) = some d →
      ∃ j ∈ S.ids, j ≠ i ∧ S.strOf i <+: S.strOf j := by
    intro c d hlk
    obtain ⟨_, hd_mem, hd_com, hvd_ext, _⟩ := (hT.comEdges_spec v0 hv0_mem c d).mp hlk
    have hd_trie : IsActiveTrieNode S (label d) := mem_activeTrieNodes_iff.mp
      ((obs_suffix_tree_induced S).2.1
        ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd_com)))
    rcases hd_trie with hnil | ⟨j, hj, hdj⟩
    · exfalso; have := hvd_ext.length_le; rw [hnil] at this; simp at this
    · have hji : j ≠ i := fun h => by
        subst h; have := (hvd_ext.trans hdj).length_le; rw [hv0_lab] at this; simp at this
      exact ⟨j, hj, hji, hv0_lab ▸ ((List.prefix_append _ _).trans hvd_ext).trans hdj⟩
  by_cases hdeg2 : 2 ≤ (st.comEdges v0).size
  · -- Case A: `2 ≤ (st.comEdges v0).size` (`v0` stays branching in `ComTrie(S')`).
    simp only [hdeg2, ↓reduceIte]
    obtain ⟨c₁, d₁, c₂, d₂, hne12, hlk1, hlk2⟩ := btree_exists_two_of_two_le_size hwf_v0 hdeg2
    obtain ⟨htrie_iff, hcom_iff⟩ := trie_com_erase_of_proper_prefix hi (hchild_prop c₁ d₁ hlk1)
    have hv0_br : IsActiveTrieBranching S (S.strOf i) := by
      obtain ⟨_, _, hd1, h1, _⟩ := (hT.comEdges_spec v0 hv0_mem c₁ d₁).mp hlk1
      obtain ⟨_, _, hd2, h2, _⟩ := (hT.comEdges_spec v0 hv0_mem c₂ d₂).mp hlk2
      refine ⟨c₁, c₂, hne12, ?_, ?_⟩
      · rw [← hv0_lab]
        exact (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
          ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd1)))).of_prefix h1
      · rw [← hv0_lab]
        exact (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
          ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd2)))).of_prefix h2
    have hcom_eq : ∀ w, IsActiveComTrieNode S' w ↔ IsActiveComTrieNode S w := fun w => by
      rw [hcom_iff]; exact ⟨And.left, fun h => ⟨h, fun hw => hw ▸ hv0_br⟩⟩
    have hdes_eq : ∀ w, IsActiveTrieNode S w → activeDes S' w = activeDes S w := fun w hw => by
      obtain ⟨hc, hwp, hsh⟩ := activeDes_spec hw
      refine activeDes_unique_of_com ((htrie_iff w).mpr hw) ((hcom_eq _).mpr hc) hwp
        fun z hzc hwz hzd => ?_
      exact hzd.eq_of_length (le_antisymm hzd.length_le (hsh z ((hcom_eq z).mp hzc) hwz))
    refine ⟨by omega,
      { occ_bounds := hC.occ_bounds, root_mem := hC.root_mem, numActive_eq := hC.numActive_eq,
        lt_next := hC.lt_next, label_root := hC.label_root, depth_eq := hC.depth_eq,
        label_mem := hC.label_mem, label_inj := hC.label_inj, label_surj := hC.label_surj,
        edges_wf := hC.edges_wf, edges_spec := hC.edges_spec, parent_root := hC.parent_root,
        parent_spec := hC.parent_spec, slink_root := hC.slink_root, slink_spec := hC.slink_spec,
        sufDLL := hC.sufDLL, sufCount_eq := hC.sufCount_eq, sufList_mem := hC.sufList_mem,
        totalSuf_eq := hC.totalSuf_eq, lot_valid := hC.lot_valid, lotNodes_eq := hC.lotNodes_eq,
        lotLeaves_eq := hC.lotLeaves_eq, lotChildren_mem := hC.lotChildren_mem,
        numEdges_eq := hC.numEdges_eq },
      { strNode_spec := fun j hj => by
          have hje := Finset.mem_erase.mp hj
          simpa [S', hje.1] using hT.strNode_spec j hje.2
        strId_spec := fun v hv j => by
          by_cases hvv : v = v0
          · subst hvv
            simp only [↓reduceIte, reduceCtorEq, false_iff, S', ActiveSet.erase_ids,
              ActiveSet.erase_strOf, Finset.mem_erase, not_and]
            rintro ⟨hne, hj⟩ hEq
            simp only [hne, ↓reduceIte] at hEq
            exact hne (S.injOn hj hi (hEq.symm.trans hv0_lab))
          · simp only [hvv, ↓reduceIte, hT.strId_spec v hv j, S', ActiveSet.erase_ids,
              ActiveSet.erase_strOf, Finset.mem_erase]
            constructor
            · rintro ⟨hj, hEq⟩
              have hji : j ≠ i := fun h => hvv (hC.label_inj v hv v0 hv0_mem
                (hEq.trans (h ▸ hv0_lab.symm)))
              exact ⟨⟨hji, hj⟩, by simpa [hji] using hEq⟩
            · rintro ⟨⟨hji, hj⟩, hEq⟩
              exact ⟨hj, by simpa [hji] using hEq⟩
        inTrie_spec := fun v hv => by rw [hT.inTrie_spec v hv, htrie_iff]
        desPtr_spec := fun v hv hvin => by
          obtain ⟨hdm, hdl⟩ := hT.desPtr_spec v hv hvin
          exact ⟨hdm, hdl.trans (hdes_eq _ ((hT.inTrie_spec v hv).mp hvin)).symm⟩
        comEdges_wf := hT.comEdges_wf
        comEdges_spec := fun u hu c v => by simp only [hT.comEdges_spec u hu c v, hcom_eq]
        comParent_root := hT.comParent_root
        comParent_spec := fun v hv hv0 hvc => hT.comParent_spec v hv hv0 ((hcom_eq _).mp hvc)
        comEdges_nonCom := fun u hu hnc => hT.comEdges_nonCom u hu fun h => hnc ((hcom_eq _).mpr h)
        numComEdges_eq := hT.numComEdges_eq },
      trivial, trivial, trivial, trivial⟩
  · simp only [hdeg2, ↓reduceIte]
    by_cases hdeg1 : (st.comEdges v0).size = 1
    · -- Case B: `(st.comEdges v0).size = 1`: clear `strId v0` and contract `v0` out of `ComTrie`!
      simp only [hdeg1, ↓reduceIte]
      obtain ⟨c₁, d₁, _, hlk1, hlk_none⟩ := btree_toList_eq_singleton_of_size_one hwf_v0 hdeg1
      obtain ⟨htrie_iff, hcom_iff⟩ := trie_com_erase_of_proper_prefix hi (hchild_prop c₁ d₁ hlk1)
      have hv0_not_br : ¬ IsActiveTrieBranching S (S.strOf i) := by
        rintro ⟨a, b, hab, ha, hb⟩
        obtain ⟨y₁, hy₁⟩ := hex_com_child v0 hv0_mem hv0_com a (hv0_lab ▸ ha)
        obtain ⟨y₂, hy₂⟩ := hex_com_child v0 hv0_mem hv0_com b (hv0_lab ▸ hb)
        have ha1 : a = c₁ := by by_contra hne; rw [hlk_none a hne] at hy₁; simp at hy₁
        have hb1 : b = c₁ := by by_contra hne; rw [hlk_none b hne] at hy₂; simp at hy₂
        exact hab (ha1.trans hb1.symm)
      have hv0_not_com' : ¬ IsActiveComTrieNode S' (label v0) := fun hc =>
        hv0_not_br (hv0_lab ▸ (((hcom_iff _).mp hc).2 hv0_lab))
      have hcom_or : ∀ w, (IsActiveComTrieNode S' w ∨ w = label v0) ↔ IsActiveComTrieNode S w := by
        intro w; constructor
        · rintro (hc | rfl)
          · exact ((hcom_iff w).mp hc).1
          · exact hv0_com
        · intro hc
          by_cases hw : w = label v0
          · exact Or.inr hw
          · exact Or.inl ((hcom_iff w).mpr ⟨hc, fun h => absurd (h.trans hv0_lab.symm) hw⟩)
      have hcom_node : ∀ x ∈ st.activeNodes,
          (IsActiveComTrieNode S' (label x) ∨ x = v0) ↔ IsActiveComTrieNode S (label x) := by
        intro x hx; rw [← hcom_or (label x)]
        exact or_congr_right ⟨fun h => h ▸ rfl, fun h => hC.label_inj x hx v0 hv0_mem h⟩
      set st1 : ConcreteSTree α := { st with strId := fun x => if x = v0 then none else st.strId x }
      have hC1 : st1.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR := {
        occ_bounds := hC.occ_bounds, root_mem := hC.root_mem, numActive_eq := hC.numActive_eq,
        lt_next := hC.lt_next, label_root := hC.label_root, depth_eq := hC.depth_eq,
        label_mem := hC.label_mem, label_inj := hC.label_inj, label_surj := hC.label_surj,
        edges_wf := hC.edges_wf, edges_spec := hC.edges_spec, parent_root := hC.parent_root,
        parent_spec := hC.parent_spec, slink_root := hC.slink_root, slink_spec := hC.slink_spec,
        sufDLL := hC.sufDLL, sufCount_eq := hC.sufCount_eq, sufList_mem := hC.sufList_mem,
        totalSuf_eq := hC.totalSuf_eq, lot_valid := hC.lot_valid, lotNodes_eq := hC.lotNodes_eq,
        lotLeaves_eq := hC.lotLeaves_eq, lotChildren_mem := hC.lotChildren_mem,
        numEdges_eq := hC.numEdges_eq }
      have hR1 : st1.ComTrieWithRedundant S' v0 label := {
        w_mem := hv0_mem, w_ne_zero := hv0_ne0, w_not_com := hv0_not_com', w_size_one := hdeg1
        strNode_spec := fun j hj => by
          have hje := Finset.mem_erase.mp hj
          simpa [st1, S', hje.1] using hT.strNode_spec j hje.2
        strId_spec := fun v hv j => by
          dsimp only [st1]
          by_cases hvv : v = v0
          · subst hvv
            simp only [↓reduceIte, reduceCtorEq, false_iff, S', ActiveSet.erase_ids,
              ActiveSet.erase_strOf, Finset.mem_erase, not_and]
            rintro ⟨hne, hj⟩ hEq
            simp only [hne, ↓reduceIte] at hEq
            exact hne (S.injOn hj hi (hEq.symm.trans hv0_lab))
          · simp only [hvv, ↓reduceIte, hT.strId_spec v hv j, S', ActiveSet.erase_ids,
              ActiveSet.erase_strOf, Finset.mem_erase]
            constructor
            · rintro ⟨hj, hEq⟩
              have hji : j ≠ i := fun h => hvv (hC.label_inj v hv v0 hv0_mem
                (hEq.trans (h ▸ hv0_lab.symm)))
              exact ⟨⟨hji, hj⟩, by simpa [hji] using hEq⟩
            · rintro ⟨⟨hji, hj⟩, hEq⟩
              exact ⟨hj, by simpa [hji] using hEq⟩
        inTrie_spec := fun v hv => by rw [hT.inTrie_spec v hv, htrie_iff]
        desPtr_spec := fun v hv hvin => by
          obtain ⟨hdm, hdl⟩ := hT.desPtr_spec v hv hvin
          obtain ⟨hc, hwp, hsh⟩ := activeDes_spec ((hT.inTrie_spec v hv).mp hvin)
          refine ⟨hdm, (hcom_node _ hdm).mpr (hdl ▸ hc), hdl ▸ hwp, fun z hzc hvz => ?_⟩
          rw [hdl]; exact hsh z ((hcom_or z).mp hzc) hvz
        comEdges_wf := hT.comEdges_wf
        comEdges_spec := fun u hu c v => by
          rw [hT.comEdges_spec u hu c v, hcom_node u hu]
          refine and_congr_right fun _ => and_congr_right fun hv => ?_
          rw [hcom_node v hv]
          simp only [hcom_or]
        comParent_root := hT.comParent_root
        comParent_spec := fun v hv hv0 hvc => hT.comParent_spec v hv hv0 ((hcom_node v hv).mp hvc)
        comEdges_nonCom := fun u hu hnc =>
          hT.comEdges_nonCom u hu fun h => hnc ((hcom_node u hu).mpr h)
        numComEdges_eq := hT.numComEdges_eq }
      have hcon := ConcreteSTree.contractComNode_spec hC1 hR1
      rcases hcc : st1.contractComNode v0 with ⟨st2, cCost⟩
      rw [hcc] at hcon; dsimp only at hcon ⊢
      obtain ⟨hcCost, hC2, hT2, hact2, hids2, hstr2, htot2⟩ := hcon
      have hdv0 : st1.depth v0 = (S.strOf i).length := hv0_dep
      exact ⟨by omega, hC2, hT2, hact2, hids2, hstr2, htot2⟩
    · -- Case C: `(st.comEdges v0).size = 0` (`v0` is a `ComTrie` leaf).
      simp only [hdeg1, ↓reduceIte]
      have hdeg0 : (st.comEdges v0).size = 0 := by omega
      have hlk_v0_none := btree_lookup_none_of_size_zero hwf_v0 hdeg0
      obtain ⟨q0, hq0_mem, c0_old, hcp_v0, hlk_q0v0⟩ :=
        hT.comParent_spec v0 hv0_mem hv0_ne0 hv0_com
      obtain ⟨hq0_com, _, _, hq0v0_ext, hmid_q0v0⟩ :=
        (hT.comEdges_spec q0 hq0_mem c0_old v0).mp hlk_q0v0
      have hq0v0_pre : label q0 <+: label v0 := (List.prefix_append _ _).trans hq0v0_ext
      have hlen_q0v0 : (label q0).length < (label v0).length := by
        have := hq0v0_ext.length_le; simp at this; omega
      have hq0_ne_v0 : q0 ≠ v0 := fun h => by rw [h] at hlen_q0v0; omega
      obtain ⟨c0, hnc_q0, hq0v0_ext'⟩ :=
        nodeChar_prefix_ext hC hq0_mem hv0_mem hq0v0_pre hq0_ne_v0
      have hc0_eq : c0 = c0_old := by
        obtain ⟨r₁, hr₁⟩ := hq0v0_ext'; obtain ⟨r₂, hr₂⟩ := hq0v0_ext
        have hget : (label q0 ++ [c0] ++ r₁)[(label q0).length]? =
            (label q0 ++ [c0_old] ++ r₂)[(label q0).length]? := by rw [hr₁, hr₂]
        simpa [List.append_assoc] using hget
      subst c0_old
      simp only [hcp_v0, Option.getD_some, hnc_q0]
      have hv0_no_ext : ∀ ch, ¬ IsActiveTrieNode S (label v0 ++ [ch]) := fun ch hch => by
        obtain ⟨y, hy⟩ := hex_com_child v0 hv0_mem hv0_com ch hch
        rw [hlk_v0_none ch] at hy; simp at hy
      have hno_branch : ∀ w, label q0 <+: w → w <+: S.strOf i → w ≠ label q0 →
          ∀ j ∈ S.ids, j ≠ i → ¬ (w <+: S.strOf j) := by
        intro w hqw hwi hne_q j hj hji hwj
        have hne_ij : S.strOf i ≠ S.strOf j := fun h => hji (S.injOn hi hj h).symm
        by_cases hij : S.strOf i <+: S.strOf j
        · obtain ⟨r, hr⟩ := hij
          cases r with
          | nil => rw [List.append_nil] at hr; exact hne_ij hr
          | cons ch rest =>
            exact hv0_no_ext ch (Or.inr ⟨j, hj, hv0_lab.symm ▸ ⟨rest, by
              simpa [List.append_assoc] using hr⟩⟩)
        · by_cases hji_p : S.strOf j <+: S.strOf i
          · have hqj : label q0 <+: S.strOf j := hqw.trans hwj
            rcases hmid_q0v0 (S.strOf j) (Or.inr (Or.inl ⟨j, hj, rfl⟩)) hqj
                (hv0_lab.symm ▸ hji_p) with h1 | h2
            · have := hqw.length_le; have := hwj.length_le; rw [h1] at this
              exact hne_q (hqw.eq_of_length (le_antisymm hqw.length_le (by omega))).symm
            · exact hne_ij (hv0_lab.symm.trans h2.symm)
          · have hna : ¬ ∀ k < (S.strOf i).length, (S.strOf i)[k]? = (S.strOf j)[k]? := by
              intro hall; apply hij
              refine ⟨(S.strOf j).drop (S.strOf i).length, List.ext_getElem? fun k => ?_⟩
              by_cases hk : k < (S.strOf i).length
              · rw [List.getElem?_append_left hk, hall k hk]
              · have hle_ij : (S.strOf i).length ≤ (S.strOf j).length := by
                  by_contra hlt
                  apply hji_p
                  refine ⟨(S.strOf i).drop (S.strOf j).length, List.ext_getElem? fun k' => ?_⟩
                  by_cases hk' : k' < (S.strOf j).length
                  · rw [List.getElem?_append_left hk', (hall k' (by omega)).symm]
                  · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
                rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
            push Not at hna; classical
            set k := Nat.find hna; have hk := Nat.find_spec hna; change k < _ ∧ _ at hk
            have hk_lt_j : k < (S.strOf j).length := by
              by_contra hge
              apply hji_p
              refine ⟨(S.strOf i).drop (S.strOf j).length, List.ext_getElem? fun t => ?_⟩
              by_cases ht : t < (S.strOf j).length
              · rw [List.getElem?_append_left ht]
                by_contra hneq; exact Nat.find_min hna (by omega) ⟨by omega, Ne.symm hneq⟩
              · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
            set m := (S.strOf i).take k
            have htk : m = (S.strOf j).take k := List.ext_getElem? fun t => by
              by_cases ht : t < k
              · simp only [m, List.getElem?_take_of_lt ht]
                by_contra hneq; exact Nat.find_min hna ht ⟨by omega, hneq⟩
              · simp [m, show ¬ t < k by omega]
            have hwk : w.length ≤ k := by
              by_contra hlt
              have h1 : (S.strOf i)[k]? = w[k]? := by
                obtain ⟨r₁, hr₁⟩ := hwi; rw [← hr₁, List.getElem?_append_left (by omega)]
              have h2 : (S.strOf j)[k]? = w[k]? := by
                obtain ⟨r₂, hr₂⟩ := hwj; rw [← hr₂, List.getElem?_append_left (by omega)]
              exact hk.2 (h1.trans h2.symm)
            have hwm : w <+: m :=
              List.prefix_of_prefix_length_le hwi (List.take_prefix k _) (by simp [m]; omega)
            have hm_com : IsActiveComTrieNode S m := by
              set c₁ := (S.strOf i)[k]'(hk.1); set c₂ := (S.strOf j)[k]'hk_lt_j
              have hcne : c₁ ≠ c₂ := fun h => hk.2 <|
                (List.getElem?_eq_getElem hk.1).trans
                  ((congrArg some h).trans (List.getElem?_eq_getElem hk_lt_j).symm)
              have h1 : m ++ [c₁] <+: S.strOf i := by
                have : (S.strOf i).take (k + 1) = m ++ [c₁] := List.take_succ_eq_append_getElem hk.1
                rw [← this]; exact List.take_prefix _ _
              have h2 : m ++ [c₂] <+: S.strOf j := by
                have : (S.strOf j).take (k + 1) = m ++ [c₂] := by
                  rw [List.take_succ_eq_append_getElem hk_lt_j, ← htk]
                rw [← this]; exact List.take_prefix _ _
              exact Or.inr (Or.inr ⟨c₁, c₂, hcne, Or.inr ⟨i, hi, h1⟩, Or.inr ⟨j, hj, h2⟩⟩)
            rcases hmid_q0v0 m hm_com (hqw.trans hwm) (hv0_lab.symm ▸ List.take_prefix k _) with
                h1 | h2
            · have := hwm.length_le; rw [h1] at this
              exact hne_q (hqw.eq_of_length (le_antisymm hqw.length_le (by omega))).symm
            · have := congrArg List.length h2; rw [hv0_lab] at this; simp [m] at this; omega
      have hwf_q0 := hT.comEdges_wf q0 hq0_mem
      set ceQ' := BTree.erase 2 c0 (st.comEdges q0)
      have hwf_ceQ' : BTree.IsWF 2 ceQ' := hwf_q0.erase c0
      have hsz_ceQ' : ceQ'.size + 1 = (st.comEdges q0).size := by
        have hpos : 0 < (st.comEdges q0).size := by
          by_contra h0; push Not at h0
          have := btree_lookup_none_of_size_zero hwf_q0 (Nat.eq_zero_of_le_zero h0) c0
          rw [hlk_q0v0] at this; simp at this
        have hsz : ceQ'.size =
            if (BTree.lookup c0 (st.comEdges q0)).isSome then (st.comEdges q0).size - 1
            else (st.comEdges q0).size := BTree.size_erase hwf_q0 c0
        rw [hlk_q0v0] at hsz; simp only [Option.isSome_some, ↓reduceIte] at hsz; omega
      have herCost := btree_eraseQ_cost_le hwf_q0 c0
      have hceQ'_lk : ∀ b, BTree.lookup b ceQ' = if b =
        c0 then none else BTree.lookup b (st.comEdges q0) :=
        fun b => BTree.lookup_erase hwf_q0 c0 b
      have hother_child_trie' : ∀ b d, b ≠ c0 → BTree.lookup b (st.comEdges q0) = some d →
          IsActiveTrieNode S' (label q0 ++ [b]) ∧ IsActiveTrieNode S' (label q0) := by
        intro b d hbc hlk_qd
        obtain ⟨_, _, hd_com, hqd_ext, _⟩ := (hT.comEdges_spec q0 hq0_mem b d).mp hlk_qd
        have hd_t : IsActiveTrieNode S (label d) := mem_activeTrieNodes_iff.mp
          ((obs_suffix_tree_induced S).2.1
            ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd_com)))
        rcases hd_t with hnil | ⟨j, hj, hdj⟩
        · exfalso; have := hqd_ext.length_le; rw [hnil] at this; simp at this
        · have hji : j ≠ i := by
            intro h; subst h
            obtain ⟨r₁, hr₁⟩ := hqd_ext.trans hdj
            obtain ⟨r₂, hr₂⟩ := hv0_lab ▸ hq0v0_ext
            have hget : (label q0 ++ [b] ++ r₁)[(label q0).length]? =
                (label q0 ++ [c0] ++ r₂)[(label q0).length]? := by rw [hr₁, hr₂]
            exact hbc (by simpa [List.append_assoc] using hget)
          have hpre_b : label q0 ++ [b] <+: S'.strOf j := by
            simpa [S', hji] using hqd_ext.trans hdj
          have hj' : j ∈ S'.ids := Finset.mem_erase.mpr ⟨hji, hj⟩
          exact ⟨Or.inr ⟨j, hj', hpre_b⟩, Or.inr ⟨j, hj', (List.prefix_append _ _).trans hpre_b⟩⟩
      have hq0_other_of_nonStr : q0 ≠ 0 → (st.strId q0).isNone = true →
          ∃ b d, b ≠ c0 ∧ BTree.lookup b (st.comEdges q0) = some d := by
        intro hq0_0 hnone
        have hq0_c := hq0_com
        rcases hq0_c with hnil | ⟨j, hj, hEq⟩ | ⟨a, b, hab, ha, hb⟩
        · exact absurd (hC.label_inj q0 hq0_mem 0 hC.root_mem (hnil.trans hC.label_root.symm)) hq0_0
        · have hsi := (hT.strId_spec q0 hq0_mem j).mpr ⟨hj, hEq.symm⟩
          rw [hsi] at hnone; simp at hnone
        · by_cases hac : a = c0
          · obtain ⟨d, hd⟩ := hex_com_child q0 hq0_mem hq0_com b hb
            exact ⟨b, d, fun h => hab (hac.trans h.symm), hd⟩
          · obtain ⟨d, hd⟩ := hex_com_child q0 hq0_mem hq0_com a ha
            exact ⟨a, d, hac, hd⟩
      have hq0_trie' : IsActiveTrieNode S' (label q0) := by
        by_cases hq0_0 : q0 = 0
        · rw [hq0_0, hC.label_root]; exact Or.inl rfl
        · rcases hsi : st.strId q0 with _ | j
          · obtain ⟨b, d, hbc, hlk⟩ := hq0_other_of_nonStr hq0_0 (by simp [hsi])
            exact (hother_child_trie' b d hbc hlk).2
          · obtain ⟨hj, hEq⟩ := (hT.strId_spec q0 hq0_mem j).mp hsi
            have hji : j ≠ i := fun h => hq0_ne_v0 (hC.label_inj q0 hq0_mem v0 hv0_mem
              (hEq.trans (h ▸ hv0_lab.symm)))
            exact Or.inr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩,
              by simpa [S', hji] using hEq ▸ List.prefix_rfl⟩
      obtain ⟨htrie_iff, hcom_iff⟩ := trie_com_erase_leaf hi hq0_trie' (hv0_lab ▸ hq0v0_pre)
        (fun h => hq0_ne_v0 (hC.label_inj q0 hq0_mem v0 hv0_mem (h.trans hv0_lab.symm))) hno_branch
      have hcl := ConcreteSTree.clearTrieAncestors_spec hC hq0_mem
        (st.depth v0 - st.depth q0) v0 hv0_mem hq0v0_pre (le_refl _)
      rcases hcl_eq : st.clearTrieAncestors q0 (st.depth v0 - st.depth q0) v0 with ⟨st1, cSteps⟩
      rw [hcl_eq] at hcl; dsimp only at hcl ⊢
      obtain ⟨hcSteps, hC1, hcAct, hcIds, hcStr, hcTot, hcDep, hcPar, hcEdg, hcSN, hcSI, hcCE,
        hcCP, hcNCE, hcIn, hcDes⟩ := hcl
      set st2 : ConcreteSTree α := {
        st1 with
        strId := fun x => if x = v0 then none else st1.strId x
        comParent := fun x => if x = v0 then none else st1.comParent x
        comEdges := fun x => if x = v0 then .leaf else if x = q0 then ceQ' else st1.comEdges x
        numComEdges := st1.numComEdges - 1
      }
      have hC2 : st2.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR := {
        occ_bounds := hC1.occ_bounds, root_mem := hC1.root_mem, numActive_eq := hC1.numActive_eq,
        lt_next := hC1.lt_next, label_root := hC1.label_root, depth_eq := hC1.depth_eq,
        label_mem := hC1.label_mem, label_inj := hC1.label_inj, label_surj := hC1.label_surj,
        edges_wf := hC1.edges_wf, edges_spec := hC1.edges_spec, parent_root := hC1.parent_root,
        parent_spec := hC1.parent_spec, slink_root := hC1.slink_root, slink_spec := hC1.slink_spec,
        sufDLL := hC1.sufDLL, sufCount_eq := hC1.sufCount_eq, sufList_mem := hC1.sufList_mem,
        totalSuf_eq := hC1.totalSuf_eq, lot_valid := hC1.lot_valid, lotNodes_eq := hC1.lotNodes_eq,
        lotLeaves_eq := hC1.lotLeaves_eq, lotChildren_mem := hC1.lotChildren_mem,
        numEdges_eq := hC1.numEdges_eq }
      -- Shared invariants of `st2` phrased over `P w := IsActiveComTrieNode S w ∧ w ≠ label v0`:
      let P : List α → Prop := fun w => IsActiveComTrieNode S w ∧ w ≠ label v0
      have hstrNode2 : ∀ j ∈ S'.ids, st2.strNode j ∈ st2.activeNodes ∧
          label (st2.strNode j) = S'.strOf j := fun j hj => by
        have hje := Finset.mem_erase.mp hj
        dsimp only [st2]; rw [hcAct, hcSN]
        simpa [S', hje.1] using hT.strNode_spec j hje.2
      have hstrId2 : ∀ v ∈ st2.activeNodes, ∀ j,
          st2.strId v = some j ↔ j ∈ S'.ids ∧ label v = S'.strOf j := fun v hv j => by
        dsimp only [st2] at hv ⊢; rw [hcAct] at hv; rw [hcSI]
        by_cases hvv : v = v0
        · subst hvv
          simp only [↓reduceIte, reduceCtorEq, false_iff, S', ActiveSet.erase_ids,
            ActiveSet.erase_strOf, Finset.mem_erase, not_and]
          rintro ⟨hne, hj⟩ hEq
          simp only [hne, ↓reduceIte] at hEq
          exact hne (S.injOn hj hi (hEq.symm.trans hv0_lab))
        · simp only [hvv, ↓reduceIte, hT.strId_spec v hv j, S', ActiveSet.erase_ids,
            ActiveSet.erase_strOf, Finset.mem_erase]
          constructor
          · rintro ⟨hj, hEq⟩
            have hji : j ≠ i := fun h => hvv (hC.label_inj v hv v0 hv0_mem
              (hEq.trans (h ▸ hv0_lab.symm)))
            exact ⟨⟨hji, hj⟩, by simpa [hji] using hEq⟩
          · rintro ⟨⟨hji, hj⟩, hEq⟩
            exact ⟨hj, by simpa [hji] using hEq⟩
      have hinTrie2 : ∀ v ∈ st2.activeNodes,
          st2.inTrie v = true ↔ IsActiveTrieNode S' (label v) := fun v hv => by
        dsimp only [st2] at hv ⊢; rw [hcAct] at hv; rw [hcIn v hv, htrie_iff, ← hT.inTrie_spec v hv,
          ← hv0_lab]
        have hne_iff : (v ≠ q0) ↔ (label v ≠ label q0) :=
          ⟨fun h h' => h (hC.label_inj v hv q0 hq0_mem h'), fun h h' => h (h' ▸ rfl)⟩
        by_cases hbet : label q0 <+: label v ∧ label v <+: label v0 ∧ v ≠ q0
        · simp [hbet, hne_iff.mp hbet.2.2]
        · have hbet' : ¬ (label q0 <+: label v ∧ label v <+: label v0 ∧ label v ≠ label q0) :=
            fun h => hbet ⟨h.1, h.2.1, hne_iff.mpr h.2.2⟩
          simp [hbet, hbet']
      have hdes2 : ∀ v ∈ st2.activeNodes, st2.inTrie v = true →
          st2.desPtr v ∈ st2.activeNodes ∧ P (label (st2.desPtr v)) ∧
          label v <+: label (st2.desPtr v) ∧
          ∀ z, P z → label v <+: z → (label (st2.desPtr v)).length ≤ z.length := by
        intro v hv hvin
        have hvt' : IsActiveTrieNode S' (label v) := (hinTrie2 v hv).mp hvin
        dsimp only [st2] at hv hvin ⊢; rw [hcAct] at hv ⊢
        have hnot_bet : ¬ (label q0 <+: label v ∧ label v <+: label v0 ∧ v ≠ q0) := by
          intro hbet; rw [hcIn v hv] at hvin; simp [hbet] at hvin
        have hvin0 : st.inTrie v = true := by rw [hcIn v hv] at hvin; simpa [hnot_bet] using hvin
        rw [hcDes v hv]; simp only [hnot_bet, ↓reduceIte]
        obtain ⟨hdm, hdl⟩ := hT.desPtr_spec v hv hvin0
        obtain ⟨hc, hwp, hsh⟩ := activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)
        have hne_v0 : label (st.desPtr v) ≠ label v0 := by
          intro hEq
          have hv_v0 : label v <+: label v0 := hEq ▸ hdl ▸ hwp
          have hle_vq0 : (label v).length ≤ (label q0).length := by
            by_contra hgt; apply hnot_bet
            exact ⟨List.prefix_of_prefix_length_le hq0v0_pre hv_v0 (by omega), hv_v0,
              fun h => by rw [h] at hgt; omega⟩
          have hvq0 : label v <+: label q0 :=
            List.prefix_of_prefix_length_le hv_v0 hq0v0_pre hle_vq0
          have h1 := hsh (label q0) hq0_com hvq0
          rw [← hdl, hEq] at h1; omega
        exact ⟨hdm, ⟨hdl ▸ hc, hne_v0⟩, hdl ▸ hwp,
          fun z hz hvz => by rw [hdl]; exact hsh z hz.1 hvz⟩
      have hcomEdges_wf2 : ∀ v ∈ st2.activeNodes, BTree.IsWF 2 (st2.comEdges v) := fun v hv => by
        dsimp only [st2] at hv ⊢; rw [hcAct] at hv; rw [hcCE]
        split_ifs with h1 h2
        · exact btree_isWF_leaf
        · exact hwf_ceQ'
        · exact hT.comEdges_wf v hv
      have hcomEdges2 : ∀ u ∈ st2.activeNodes, ∀ b v,
          BTree.lookup b (st2.comEdges u) = some v ↔
            P (label u) ∧ v ∈ st2.activeNodes ∧ P (label v) ∧
            label u ++ [b] <+: label v ∧
            ∀ z, P z → label u <+: z → z <+: label v → z = label u ∨ z = label v := by
        intro u hu b v
        dsimp only [st2] at hu ⊢; rw [hcAct] at hu ⊢; rw [hcCE]
        by_cases huv : u = v0
        · subst u
          simp only [↓reduceIte, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
          intro hPu; exact absurd rfl hPu.2
        · simp only [huv, ↓reduceIte]
          by_cases huq : u = q0
          · subst u
            simp only [↓reduceIte, hceQ'_lk]
            by_cases hbc : b = c0
            · subst b
              simp only [↓reduceIte, reduceCtorEq, false_iff, not_and]
              rintro _ hv_mem ⟨hv_com, hv_nev⟩ hpre _
              have hv_t : IsActiveTrieNode S (label v) := mem_activeTrieNodes_iff.mp
                ((obs_suffix_tree_induced S).2.1
                  ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hv_com)))
              rcases hv_t with hnil | ⟨j, hj, hvj⟩
              · have := hpre.length_le; rw [hnil] at this; simp at this
              · by_cases hji : j = i
                · subst hji
                  rcases hmid_q0v0 (label v) hv_com ((List.prefix_append _ _).trans hpre)
                      (hv0_lab.symm ▸ hvj) with h1 | h2
                  · have := hpre.length_le; rw [h1] at this; simp at this
                  · exact hv_nev h2
                · exact hno_branch (label q0 ++ [c0]) (List.prefix_append _ _)
                    (hv0_lab ▸ hq0v0_ext) (fun h => by have := congrArg List.length h; simp at this)
                    j hj hji (hpre.trans hvj)
            · simp only [hbc, ↓reduceIte, hT.comEdges_spec q0 hq0_mem b v]
              constructor
              · rintro ⟨_, hv_mem, hv_com, hpre, hmid⟩
                have hv_nev : label v ≠ label v0 := by
                  intro hEq
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hq0v0_ext
                  rw [hEq] at hr₁
                  have hget : (label q0 ++ [b] ++ r₁)[(label q0).length]? =
                      (label q0 ++ [c0] ++ r₂)[(label q0).length]? := by rw [hr₁, hr₂]
                  exact hbc (by simpa [List.append_assoc] using hget)
                exact ⟨⟨hq0_com, fun h => hq0_ne_v0 (hC.label_inj q0 hq0_mem v0 hv0_mem h)⟩,
                  hv_mem, ⟨hv_com, hv_nev⟩, hpre, fun z hz hqz hzv => hmid z hz.1 hqz hzv⟩
              · rintro ⟨_, hv_mem, ⟨hv_com, _⟩, hpre, hmid⟩
                refine ⟨hq0_com, hv_mem, hv_com, hpre, fun z hzc hqz hzv => ?_⟩
                have hz_nev : z ≠ label v0 := by
                  intro hEq; rw [hEq] at hzv
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hq0v0_ext.trans hzv
                  have hget : (label q0 ++ [b] ++ r₁)[(label q0).length]? =
                      (label q0 ++ [c0] ++ r₂)[(label q0).length]? := by rw [hr₁, hr₂]
                  exact hbc (by simpa [List.append_assoc] using hget)
                exact hmid z ⟨hzc, hz_nev⟩ hqz hzv
          · simp only [huq, ↓reduceIte, hT.comEdges_spec u hu b v]
            constructor
            · rintro ⟨hu_com, hv_mem, hv_com, hpre, hmid⟩
              have hv_nev : label v ≠ label v0 := by
                intro hEq
                have huv_p : label u <+: label v0 := hEq ▸ (List.prefix_append _ _).trans hpre
                by_cases hle : (label u).length ≤ (label q0).length
                · have huq_p : label u <+: label q0 :=
                    List.prefix_of_prefix_length_le huv_p hq0v0_pre hle
                  rcases hmid (label q0) hq0_com huq_p (hEq.symm ▸ hq0v0_pre) with h1 | h2
                  · exact huq (hC.label_inj u hu q0 hq0_mem h1.symm)
                  · exact hq0_ne_v0 (hC.label_inj q0 hq0_mem v0 hv0_mem (h2.trans hEq))
                · have hqu_p : label q0 <+: label u :=
                    List.prefix_of_prefix_length_le hq0v0_pre huv_p (by omega)
                  rcases hmid_q0v0 (label u) hu_com hqu_p huv_p with h1 | h2
                  · exact huq (hC.label_inj u hu q0 hq0_mem h1)
                  · exact huv (hC.label_inj u hu v0 hv0_mem h2)
              exact ⟨⟨hu_com, fun h => huv (hC.label_inj u hu v0 hv0_mem h)⟩,
                hv_mem, ⟨hv_com, hv_nev⟩, hpre, fun z hz huz hzv => hmid z hz.1 huz hzv⟩
            · rintro ⟨⟨hu_com, _⟩, hv_mem, ⟨hv_com, hv_nev⟩, hpre, hmid⟩
              refine ⟨hu_com, hv_mem, hv_com, hpre, fun z hzc huz hzv => ?_⟩
              have hz_nev : z ≠ label v0 := by
                intro hEq; rw [hEq] at hzv
                obtain ⟨r, hr⟩ := hzv
                cases r with
                | nil => rw [List.append_nil] at hr; exact hv_nev hr.symm
                | cons ch rest =>
                  have hv_t : IsActiveTrieNode S (label v) := mem_activeTrieNodes_iff.mp
                    ((obs_suffix_tree_induced S).2.1
                      ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hv_com)))
                  exact hv0_no_ext ch (hv_t.of_prefix ⟨rest, by
                    simpa [List.append_assoc] using hr⟩)
              exact hmid z ⟨hzc, hz_nev⟩ huz hzv
      have hcomParent_root2 : st2.comParent 0 = none := by
        dsimp only [st2]; rw [hcCP]; simp [hv0_ne0.symm, hT.comParent_root]
      have hcomParent2 : ∀ v ∈ st2.activeNodes, v ≠ 0 → P (label v) →
          ∃ u ∈ st2.activeNodes, ∃ b,
            st2.comParent v = some u ∧ BTree.lookup b (st2.comEdges u) = some v := by
        intro v hv hv0 hPv
        dsimp only [st2] at hv ⊢; rw [hcAct] at hv ⊢; rw [hcCP, hcCE]
        have hvv0 : v ≠ v0 := fun h => hPv.2 (h ▸ rfl)
        obtain ⟨u, hu, b, hcp, hlk⟩ := hT.comParent_spec v hv hv0 hPv.1
        have huv0 : u ≠ v0 := fun h => by
          rw [h, hlk_v0_none b] at hlk; simp at hlk
        refine ⟨u, hu, b, by simp [hvv0, hcp], ?_⟩
        simp only [huv0, ↓reduceIte]
        by_cases huq : u = q0
        · subst u
          have hbc : b ≠ c0 := fun h => by
            rw [h, hlk_q0v0] at hlk; exact hvv0 (Option.some.inj hlk).symm
          simp [hceQ'_lk, hbc, hlk]
        · simp [huq, hlk]
      have hcomEdges_nonCom2 : ∀ u ∈ st2.activeNodes, ¬ P (label u) → st2.comEdges u = .leaf := by
        intro u hu hnu
        dsimp only [st2] at hu ⊢; rw [hcAct] at hu; rw [hcCE]
        by_cases huv : u = v0
        · simp [huv]
        · have huq : u ≠ q0 := fun h =>
            hnu ⟨h ▸ hq0_com, fun h' => hq0_ne_v0 (hC.label_inj q0 hq0_mem v0 hv0_mem (h ▸ h'))⟩
          simp only [huv, huq, ↓reduceIte]
          exact hT.comEdges_nonCom u hu fun hc => hnu ⟨hc,
            fun h => huv (hC.label_inj u hu v0 hv0_mem h)⟩
      have hnumComEdges2 : st2.numComEdges = ∑ v ∈ st2.activeNodes, (st2.comEdges v).size := by
        dsimp only [st2]; rw [hcAct, hcNCE, hcCE]
        have hsum : ∑ x ∈ st.activeNodes,
            (if x = v0 then BTree.leaf else if x = q0 then ceQ' else st.comEdges x).size + 1 =
            ∑ x ∈ st.activeNodes, (st.comEdges x).size := by
          rw [← Finset.add_sum_erase _ _ hq0_mem,
            ← Finset.add_sum_erase _ (fun x => (st.comEdges x).size) hq0_mem]
          simp only [hq0_ne_v0, ↓reduceIte]
          have hrest : ∑ x ∈ st.activeNodes.erase q0,
              (if x = v0 then BTree.leaf else if x = q0 then ceQ' else st.comEdges x).size =
              ∑ x ∈ st.activeNodes.erase q0, (st.comEdges x).size := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxq : x ≠ q0 := (Finset.mem_erase.mp hx).1
            by_cases hxv : x = v0
            · subst x; simp [BTree.size_leaf, hdeg0]
            · simp [hxv, hxq]
          rw [hrest]; omega
        rw [hT.numComEdges_eq]; omega
      have hst2_fields : st2.activeNodes = st.activeNodes ∧ st2.activeStrIds = st.activeStrIds ∧
          st2.strArr = st.strArr ∧ st2.totalStrLen = st.totalStrLen :=
        ⟨hcAct, hcIds, hcStr, hcTot⟩
      have hq0_strId_eq : st2.strId q0 = st.strId q0 := by
        dsimp only [st2]; rw [hcSI]; simp [hq0_ne_v0]
      have hq0_strId_1 : st2.strId q0 = st1.strId q0 := by
        dsimp only [st2]; simp [hq0_ne_v0]
      simp only [hq0_ne_v0, ↓reduceIte]
      by_cases hcond : (q0 ≠ 0 && (st1.strId q0).isNone && ceQ'.size = 1) = true
      · -- Subcase C1: `q0` becomes redundant in `ComTrie(S')`; contract `q0`!
        simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨hq0_0, hq0_none1⟩, hceQ'_sz1⟩ := hcond
        have hq0_none : (st2.strId q0).isNone = true := by rw [hq0_strId_1]; exact hq0_none1
        have hq0_not_com' : ¬ IsActiveComTrieNode S' (label q0) := by
          rintro (hnil | ⟨j, hj, hEq⟩ | ⟨a, b, hab, ha, hb⟩)
          · exact hq0_0 (hC.label_inj q0 hq0_mem 0 hC.root_mem (hnil.trans hC.label_root.symm))
          · have hsi := (hstrId2 q0 (hcAct ▸ hq0_mem) j).mpr ⟨hj, hEq.symm⟩
            rw [hsi] at hq0_none; simp at hq0_none
          · obtain ⟨c₁, d₁, _, hlk1, hlk_none⟩ :=
              btree_toList_eq_singleton_of_size_one hwf_ceQ' hceQ'_sz1
            have hch_ceQ : ∀ ch, IsActiveTrieNode S' (label q0 ++ [ch]) →
                ∃ y, BTree.lookup ch ceQ' = some y := by
              intro ch hch
              have hch_S : IsActiveTrieNode S (label q0 ++ [ch]) := ((htrie_iff _).mp hch).1
              obtain ⟨y, hy⟩ := hex_com_child q0 hq0_mem hq0_com ch hch_S
              have hne_c0 : ch ≠ c0 := by
                intro h; subst h
                exact ((htrie_iff _).mp hch).2 ⟨List.prefix_append _ _, hv0_lab ▸ hq0v0_ext,
                  fun h' => by have := congrArg List.length h'; simp at this⟩
              exact ⟨y, by simp [hceQ'_lk, hne_c0, hy]⟩
            obtain ⟨y₁, hy₁⟩ := hch_ceQ a ha
            obtain ⟨y₂, hy₂⟩ := hch_ceQ b hb
            have ha1 : a = c₁ := by by_contra hne; rw [hlk_none a hne] at hy₁; simp at hy₁
            have hb1 : b = c₁ := by by_contra hne; rw [hlk_none b hne] at hy₂; simp at hy₂
            exact hab (ha1.trans hb1.symm)
        have hP_iff : ∀ w, (IsActiveComTrieNode S' w ∨ w = label q0) ↔ P w := by
          intro w; rw [hcom_iff]; constructor
          · rintro (⟨hc, hne, _⟩ | rfl)
            · exact ⟨hc, hv0_lab.symm ▸ hne⟩
            · exact ⟨hq0_com, fun h => hq0_ne_v0 (hC.label_inj q0 hq0_mem v0 hv0_mem h)⟩
          · rintro ⟨hc, hne⟩
            by_cases hwq : w = label q0
            · exact Or.inr hwq
            · exact Or.inl ⟨hc, hv0_lab ▸ hne, fun h => absurd h hwq⟩
        have hP_node : ∀ x ∈ st2.activeNodes,
            (IsActiveComTrieNode S' (label x) ∨ x = q0) ↔ P (label x) := by
          intro x hx; rw [← hP_iff (label x)]
          exact or_congr_right ⟨fun h => h ▸ rfl,
            fun h => hC2.label_inj x hx q0 (hcAct ▸ hq0_mem) h⟩
        have hR2 : st2.ComTrieWithRedundant S' q0 label := {
          w_mem := hcAct ▸ hq0_mem, w_ne_zero := hq0_0, w_not_com := hq0_not_com'
          w_size_one := by dsimp only [st2]; rw [hcCE]; simp [hq0_ne_v0, hceQ'_sz1]
          strNode_spec := hstrNode2, strId_spec := hstrId2, inTrie_spec := hinTrie2
          desPtr_spec := fun v hv hvin => by
            obtain ⟨hdm, hPd, hvp, hmin⟩ := hdes2 v hv hvin
            exact ⟨hdm, (hP_node _ hdm).mpr hPd, hvp,
              fun z hzc hvz => hmin z ((hP_iff z).mp hzc) hvz⟩
          comEdges_wf := hcomEdges_wf2
          comEdges_spec := fun u hu b v => by
            rw [hcomEdges2 u hu b v, hP_node u hu]
            refine and_congr_right fun _ => and_congr_right fun hv => ?_
            rw [hP_node v hv]; simp only [hP_iff]
          comParent_root := hcomParent_root2
          comParent_spec := fun v hv hv0 hvc => hcomParent2 v hv hv0 ((hP_node v hv).mp hvc)
          comEdges_nonCom := fun u hu hnc =>
            hcomEdges_nonCom2 u hu fun h => hnc ((hP_node u hu).mpr h)
          numComEdges_eq := hnumComEdges2 }
        have hcon := ConcreteSTree.contractComNode_spec hC2 hR2
        rcases hcc : st2.contractComNode q0 with ⟨st3, kCost⟩
        rw [hcc] at hcon; dsimp only at hcon ⊢
        obtain ⟨hkCost, hC3, hT3, hact3, hids3, hstr3, htot3⟩ := hcon
        have hdq0_le : st.depth q0 ≤ st.depth v0 := by
          rw [hC.depth_eq q0 hq0_mem, hC.depth_eq v0 hv0_mem]; omega
        have hdq0_2 : st2.depth q0 = st.depth q0 := by dsimp only [st2]; rw [hcDep]
        exact ⟨by omega, hC3, hT3, hact3.trans hst2_fields.1, hids3.trans hst2_fields.2.1,
          hstr3.trans hst2_fields.2.2.1, htot3.trans hst2_fields.2.2.2⟩
      · -- Subcase C2: `q0` stays in `ComTrie(S')`; `st2` already satisfies `ComTrieValid S'`!
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hq0_com' : IsActiveComTrieNode S' (label q0) := by
          by_cases hq0_0 : q0 = 0
          · rw [hq0_0, hC.label_root]; exact Or.inl rfl
          · rcases hsi : st2.strId q0 with _ | j
            · have hsz_ne1 : ceQ'.size ≠ 1 := by
                intro h1; apply hcond
                simp [hq0_0, ← hq0_strId_1, hsi, h1]
              obtain ⟨b0, d0, hbc0, hlk0⟩ :=
                hq0_other_of_nonStr hq0_0 (by rw [← hq0_strId_eq, hsi]; rfl)
              have hsz_pos : 0 < ceQ'.size := by
                by_contra h0; push Not at h0
                have := btree_lookup_none_of_size_zero hwf_ceQ' (Nat.eq_zero_of_le_zero h0) b0
                simp [hceQ'_lk, hbc0, hlk0] at this
              obtain ⟨c₁, d₁, c₂, d₂, hne12, hlk1, hlk2⟩ :=
                btree_exists_two_of_two_le_size hwf_ceQ' (by omega)
              have hc1_ne : c₁ ≠ c0 := fun h => by simp [hceQ'_lk, h] at hlk1
              have hc2_ne : c₂ ≠ c0 := fun h => by simp [hceQ'_lk, h] at hlk2
              simp only [hceQ'_lk, hc1_ne, ↓reduceIte] at hlk1
              simp only [hceQ'_lk, hc2_ne, ↓reduceIte] at hlk2
              exact Or.inr (Or.inr ⟨c₁, c₂, hne12,
                (hother_child_trie' c₁ d₁ hc1_ne hlk1).1,
                (hother_child_trie' c₂ d₂ hc2_ne hlk2).1⟩)
            · obtain ⟨hj, hEq⟩ := (hstrId2 q0 (hcAct ▸ hq0_mem) j).mp hsi
              exact Or.inr (Or.inl ⟨j, hj, hEq.symm⟩)
        have hP_iff : ∀ w, IsActiveComTrieNode S' w ↔ P w := fun w => by
          rw [hcom_iff]; exact ⟨fun ⟨hc, hne, _⟩ => ⟨hc, hv0_lab.symm ▸ hne⟩,
            fun ⟨hc, hne⟩ => ⟨hc, hv0_lab ▸ hne, fun hw => hw ▸ hq0_com'⟩⟩
        refine ⟨by omega, hC2,
          { strNode_spec := hstrNode2, strId_spec := hstrId2, inTrie_spec := hinTrie2
            desPtr_spec := fun v hv hvin => by
              obtain ⟨hdm, hPd, hvp, hmin⟩ := hdes2 v hv hvin
              refine ⟨hdm, (activeDes_unique_of_com ((hinTrie2 v hv).mp hvin)
                ((hP_iff _).mpr hPd) hvp fun z hzc hvz hzd => ?_).symm⟩
              exact hzd.eq_of_length (le_antisymm hzd.length_le (hmin z ((hP_iff z).mp hzc) hvz))
            comEdges_wf := hcomEdges_wf2
            comEdges_spec := fun u hu b v => by simp only [hcomEdges2 u hu b v, hP_iff]
            comParent_root := hcomParent_root2
            comParent_spec := fun v hv hv0 hvc => hcomParent2 v hv hv0 ((hP_iff _).mp hvc)
            comEdges_nonCom := fun u hu hnc =>
              hcomEdges_nonCom2 u hu fun h => hnc ((hP_iff _).mpr h)
            numComEdges_eq := hnumComEdges2 },
          hst2_fields.1, hst2_fields.2.1, hst2_fields.2.2.1, hst2_fields.2.2.2⟩

end ComTrieDelete

end Papers.arxiv_2407_17814

