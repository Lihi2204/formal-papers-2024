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
# Full Suffix-Tree Insertion, Theorem 3 (`theo_STree_insert`), and Section 6.1 Forward Query

Completes Phase 2 (`comTrieInsertOutside`, `comTrieInsert`) and combines it with Phase 1
(`streeInsertOnly`) to establish **Theorem 3** (`theo_STree_insert`, `main.tex:611–617`) and
Section 6.1 forward insertion+query (`main.tex:873–897`).

## Main definitions

* `ConcreteSTree.comTrieInsertOutside`, `ConcreteSTree.comTrieInsert`: Phase 2 `ComTrie` update.
* `ConcreteSTree.insertString`: full online insertion into `ConcreteSTree`.
* `ConcreteSTree.insertAndQueryForward`: Section 6.1 insertion followed by `queryForward`.

## Main results

* `ConcreteSTree.insertString_spec`: establishes `Valid (S.insert i s hcan)` in worst-case
  `O(|s| (log σ + 1))` time.
* `theo_STree_insert`: **Theorem 3** (`main.tex:611–617`).
* `ConcreteSTree.insertAndQueryForward_spec`: Section 6.1 (`main.tex:873–897`) forward APSP bound.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section ComTrieInsert

variable {α : Type} [LinearOrder α]

/-- Case 2 of Phase 2 (`st.inTrie fullNode = false`): inserts `fullNode` into `ComTrie(S)`. -/
@[expose] def ConcreteSTree.comTrieInsertOutside (st : ConcreteSTree α) (i fullNode : ℕ) :
    ConcreteSTree α × ℕ :=
  -- Case 2: `fullNode` is outside `Trie(S)`. Walk up to deepest `Trie(S)` ancestor `p`.
  let (p, fSteps) := st.findTrieAncestor (st.depth fullNode) fullNode
  let d := st.desPtr p
  if d = p then
    -- Case 2a: `p` is already in `ComTrie(S)`. Attach `fullNode` as a new `ComTrie` child of `p`.
    match st.nodeChar fullNode (st.depth p) with
    | some cNew =>
      let insCost := (BTree.insertQ 2 cNew fullNode (st.comEdges p)).countQueries BTree.orderOracle
      let (stP, pSteps) := st.paintAncestors p true fullNode (st.depth fullNode - st.depth p)
        fullNode
      let st' : ConcreteSTree α := {
        stP with
        strNode := fun j => if j = i then fullNode else stP.strNode j
        strId := fun x => if x = fullNode then some i else stP.strId x
        comParent := fun x => if x = fullNode then some p else stP.comParent x
        comEdges := fun x =>
          if x = p then BTree.insert 2 cNew fullNode (stP.comEdges p)
          else stP.comEdges x
        numComEdges := stP.numComEdges + 1
      }
      (st', fSteps + insCost + pSteps + 4)
    | none => (st, fSteps + 1)
  else
    -- Case 2b: `p` splits `ComTrie(S)` edge `(q, d)` and gains new child `fullNode`.
    let q := (st.comParent d).getD 0
    match st.nodeChar p (st.depth q), st.nodeChar d (st.depth p),
        st.nodeChar fullNode (st.depth p) with
    | some cq, some cd, some cNew =>
      let insCost := (BTree.insertQ 2 cq p (st.comEdges q)).countQueries BTree.orderOracle
      let (stP1, pSteps1) := st.paintAncestors p true fullNode (st.depth fullNode - st.depth p)
        fullNode
      let (stP2, pSteps2) := stP1.paintAncestors q false p (stP1.depth p - stP1.depth q) p
      let st' : ConcreteSTree α := {
        stP2 with
        strNode := fun j => if j = i then fullNode else stP2.strNode j
        strId := fun x => if x = fullNode then some i else stP2.strId x
        comParent := fun x =>
          if x = fullNode then some p
          else if x = p then some q
          else if x = d then some p
          else stP2.comParent x
        comEdges := fun x =>
          if x = p then BTree.insert 2 cNew fullNode (BTree.insert 2 cd d .leaf)
          else if x = q then BTree.insert 2 cq p (stP2.comEdges q)
          else stP2.comEdges x
        numComEdges := stP2.numComEdges + 2
      }
      (st', fSteps + insCost + pSteps1 + pSteps2 + 6)
    | _, _, _ => (st, fSteps + 1)


/-- Phase 2 Case 2 (`st.inTrie fullNode = false`) correctness and `O(|s| + log σ)` cost bound. -/
theorem ConcreteSTree.comTrieInsertOutside_spec [Fintype α] {S : ActiveSet α}
    {i : ℕ} {s : List α} {hcan : S.CanInsert i s}
    {st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) (activeOcc (S.insert i s hcan)) ∅
      st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    (hids : st.activeStrIds = (S.insert i s hcan).ids)
    (hstr : ∀ j, (st.strArr j).toList = (S.insert i s hcan).strOf j)
    (htot : st.totalStrLen = (S.insert i s hcan).totalLen)
    {fullNode : ℕ} (hfull_mem : fullNode ∈ st.activeNodes) (hfull_lab : label fullNode = s)
    (hin_full : ¬ st.inTrie fullNode = true) :
    let (st', cost) := st.comTrieInsertOutside i fullNode
    st'.Valid (S.insert i s hcan) ∧
    cost ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + 3 * s.length + 6 := by
  set S' := S.insert i s hcan
  have hstr_S : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j := fun j hj => by
    have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
    simpa [S', hne] using hstr j
  have hsub_occ : activeOcc S ⊆ activeOcc S' := by
    rw [← occQ_length_eq hcan]; exact activeOcc_subset_occQ S i s.length
  have hfull0 : fullNode ≠ 0 := by
    intro h0; subst h0; exact hcan.1 (hfull_lab.symm.trans hC.label_root)
  have hfull_dep : st.depth fullNode = s.length := by rw [hC.depth_eq fullNode hfull_mem, hfull_lab]
  have hfull_not_str : ∀ j ∈ S.ids, S.strOf j ≠ label fullNode := fun j hj =>
    hfull_lab.symm ▸ hcan.2.2 j hj
  dsimp only [ConcreteSTree.comTrieInsertOutside]
  have hs_not_trie : ¬ IsActiveTrieNode S s := fun ht =>
    hin_full ((hT.inTrie_spec fullNode hfull_mem).mpr (hfull_lab.symm ▸ ht))
  have hfind := ConcreteSTree.findTrieAncestor_spec hC hT hstr_S hsub_occ
    (st.depth fullNode) fullNode hfull_mem (le_refl _)
  rcases hfd : st.findTrieAncestor (st.depth fullNode) fullNode with ⟨p, fSteps⟩
  rw [hfd] at hfind; dsimp only at hfind ⊢
  obtain ⟨hp_mem, hp_in, hpf_pre, hfSteps, hfalse_bet, hp_max⟩ := hfind
  have hp_trie : IsActiveTrieNode S (label p) := (hT.inTrie_spec p hp_mem).mp hp_in
  obtain ⟨htrie_iff, hcom_iff⟩ :=
    trie_com_insert_outside hcan hs_not_trie hp_trie (hfull_lab ▸ hpf_pre)
      (fun w hwt hws => hp_max w hwt (hfull_lab.symm ▸ hws))
  have hfp_ne : fullNode ≠ p := fun h => hin_full (h ▸ hp_in)
  have hs_not_com : ¬ IsActiveComTrieNode S (label fullNode) := fun hc =>
    hs_not_trie (hfull_lab ▸ mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
      ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hc))))
  set d := st.desPtr p
  obtain ⟨hd_mem, hd_lab⟩ := hT.desPtr_spec p hp_mem hp_in
  split_ifs with hdeq
  · -- Case 2a: `d = p` (`p` is ALREADY in `ComTrie(S)`). Attach `fullNode` under `p`!
    have hp_com : IsActiveComTrieNode S (label p) :=
      hdeq ▸ hd_lab ▸ (activeDes_spec hp_trie).1
    have hcom_iff' : ∀ w, IsActiveComTrieNode S' w ↔ IsActiveComTrieNode S w ∨ w = s := by
      intro w; rw [hcom_iff]
      exact ⟨fun h => h.elim Or.inl fun h2 => h2.elim (fun hw => Or.inl (hw ▸ hp_com)) Or.inr,
        fun h => h.elim Or.inl fun hw => Or.inr (Or.inr hw)⟩
    obtain ⟨cNew, hnc_new, hpf_ext⟩ :=
      nodeChar_prefix_ext hC hp_mem hfull_mem hpf_pre (Ne.symm hfp_ne)
    rw [hnc_new]; dsimp only
    have hlk_none : BTree.lookup cNew (st.comEdges p) = none := by
      rcases hlk : BTree.lookup cNew (st.comEdges p) with _ | y
      · rfl
      · exfalso
        obtain ⟨_, _, hy_com, hpy_ext, _⟩ := (hT.comEdges_spec p hp_mem cNew y).mp hlk
        have h1 : IsActiveTrieNode S (label p ++ [cNew]) :=
          (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
            ((obs_suffix_tree_induced S).1
              (mem_activeComTrieNodes_iff.mpr hy_com)))).of_prefix hpy_ext
        have := (hp_max _ h1 hpf_ext).length_le; simp at this
    have hpaint := ConcreteSTree.paintAncestors_spec hC hp_mem true fullNode
      (st.depth fullNode - st.depth p) fullNode hfull_mem hpf_pre (le_refl _)
    rcases hpt : st.paintAncestors p true fullNode (st.depth fullNode - st.depth p) fullNode with
      ⟨stP, pSteps⟩
    rw [hpt] at hpaint; dsimp only at hpaint ⊢
    obtain ⟨hpSteps, hCP, hpAct, hpIds, hpStr, hpTot, hpDep, hpPar, hpEdg, hpSN, hpSI, hpCE,
      hpCP, hpNCE, hpIn, hpDes⟩ := hpaint
    have hwf_p := hT.comEdges_wf p hp_mem
    have hcost_ins := btree_insertQ_cost_le hwf_p cNew fullNode
    have hsz_p : (BTree.insert 2 cNew fullNode (st.comEdges p)).size =
      (st.comEdges p).size + 1 := by
      rw [BTree.size_insert hwf_p cNew fullNode, hlk_none]; rfl
    have hpcNew_not : ¬ IsActiveTrieNode S (label p ++ [cNew]) := fun h => by
      have := (hp_max _ h hpf_ext).length_le; simp at this
    refine ⟨⟨hpIds ▸ hids, hpStr ▸ hstr, hpTot ▸ htot, label, sufList, lN, lL, lC, lLO, lR,
      { occ_bounds := hCP.occ_bounds, root_mem := hCP.root_mem, numActive_eq := hCP.numActive_eq,
        lt_next := hCP.lt_next, label_root := hCP.label_root, depth_eq := hCP.depth_eq,
        label_mem := hCP.label_mem, label_inj := hCP.label_inj, label_surj := hCP.label_surj,
        edges_wf := hCP.edges_wf, edges_spec := hCP.edges_spec, parent_root := hCP.parent_root,
        parent_spec := hCP.parent_spec, slink_root := hCP.slink_root, slink_spec := hCP.slink_spec,
        sufDLL := hCP.sufDLL, sufCount_eq := hCP.sufCount_eq, sufList_mem := hCP.sufList_mem,
        totalSuf_eq := hCP.totalSuf_eq, lot_valid := hCP.lot_valid, lotNodes_eq := hCP.lotNodes_eq,
        lotLeaves_eq := hCP.lotLeaves_eq, lotChildren_mem := hCP.lotChildren_mem,
        numEdges_eq := hCP.numEdges_eq },
      { strNode_spec := fun j hj => by
          rw [hpAct, hpSN]
          rcases Finset.mem_insert.mp hj with rfl | hjo
          · simpa [S', hfull_lab] using hfull_mem
          · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
            simpa [S', hne] using hT.strNode_spec j hjo
        strId_spec := fun v hv j => by
          rw [hpAct] at hv; rw [hpSI]
          by_cases hvf : v = fullNode
          · subst hvf
            simp only [↓reduceIte, Option.some.injEq, S', ActiveSet.insert_ids,
              ActiveSet.insert_strOf, Finset.mem_insert]
            constructor
            · rintro rfl; exact ⟨Or.inl rfl, by simp [hfull_lab]⟩
            · rintro ⟨rfl | hjo, hEq⟩
              · rfl
              · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
                simp only [hne, ↓reduceIte] at hEq
                exact absurd hEq.symm (hfull_not_str j hjo)
          · simp only [hvf, ↓reduceIte, hT.strId_spec v hv j, S', ActiveSet.insert_ids,
              ActiveSet.insert_strOf, Finset.mem_insert]
            constructor
            · rintro ⟨hjo, hEq⟩
              have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
              exact ⟨Or.inr hjo, by simpa [hne] using hEq⟩
            · rintro ⟨rfl | hjo, hEq⟩
              · simp only [↓reduceIte] at hEq
                exact absurd (hC.label_inj v hv fullNode hfull_mem (hEq.trans hfull_lab.symm)) hvf
              · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
                exact ⟨hjo, by simpa [hne] using hEq⟩
        inTrie_spec := fun v hv => by
          rw [hpAct] at hv; rw [hpIn v hv, htrie_iff, ← hT.inTrie_spec v hv, ← hfull_lab]
          simp only [Bool.true_and, decide_eq_true_eq]
          split_ifs with hbet
          · simp [hbet.2.1]
          · constructor
            · intro h; exact Or.inl h
            · rintro (h | hvf)
              · exact h
              · by_cases hle : (label v).length ≤ (label p).length
                · exact (hT.inTrie_spec v hv).mpr
                    (hp_trie.of_prefix (List.prefix_of_prefix_length_le hvf hpf_pre hle))
                · exfalso; apply hbet
                  refine ⟨List.prefix_of_prefix_length_le hpf_pre hvf (by omega), hvf, fun h => by
                    rw [h] at hle; omega⟩
        desPtr_spec := fun v hv hvin => by
          rw [hpAct] at hv; rw [hpDes v hv]
          have hvt : IsActiveTrieNode S' (label v) := by
            rw [hpIn v hv] at hvin
            simp only [Bool.true_and, decide_eq_true_eq] at hvin
            split_ifs at hvin with hbet
            · exact (htrie_iff _).mpr (Or.inr (hfull_lab ▸ hbet.2.1))
            · exact (htrie_iff _).mpr (Or.inl ((hT.inTrie_spec v hv).mp hvin))
          split_ifs with hbet
          · refine ⟨hpAct ▸ hfull_mem, ?_⟩
            refine (activeDes_unique_of_com hvt ((hcom_iff' _).mpr (Or.inr hfull_lab)) hbet.2.1
              fun z hzc hvz hzf => ?_).symm
            rcases (hcom_iff' z).mp hzc with hzc0 | rfl
            · exfalso
              have hz_t : IsActiveTrieNode S z := mem_activeTrieNodes_iff.mp
                ((obs_suffix_tree_induced S).2.1
                  ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hzc0)))
              have hzp := hp_max z hz_t hzf
              have hvp : label v <+: label p := hvz.trans hzp
              exact hbet.2.2 (hC.label_inj v hv p hp_mem
                (hvp.eq_of_length (le_antisymm hvp.length_le hbet.1.length_le)))
            · exact hfull_lab.symm
          · have hvin0 : st.inTrie v = true := by
              rw [hpIn v hv] at hvin; simpa [hbet] using hvin
            obtain ⟨hdv, hdv_lab⟩ := hT.desPtr_spec v hv hvin0
            refine ⟨hpAct ▸ hdv, ?_⟩
            have hdv_com : IsActiveComTrieNode S (label (st.desPtr v)) :=
              hdv_lab ▸ (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).1
            have hdv_pre : label v <+: label (st.desPtr v) :=
              hdv_lab ▸ (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).2.1
            refine (activeDes_unique_of_com hvt ((hcom_iff' _).mpr (Or.inl hdv_com)) hdv_pre
              fun z hzc hvz hzd => ?_).symm
            rcases (hcom_iff' z).mp hzc with hzc0 | rfl
            · have h1 := (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).2.2 z hzc0 hvz
              rw [← hdv_lab] at h1
              exact hzd.eq_of_length (le_antisymm hzd.length_le h1)
            · exfalso
              exact hs_not_trie ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                ((obs_suffix_tree_induced S).1
                  (mem_activeComTrieNodes_iff.mpr hdv_com)))).of_prefix hzd)
        comEdges_wf := fun v hv => by
          rw [hpAct] at hv; dsimp only; rw [hpCE]
          split_ifs with hvp
          · subst hvp; exact hwf_p.insert cNew fullNode
          · exact hT.comEdges_wf v hv
        comEdges_spec := fun x hx b v => by
          rw [hpAct] at hx ⊢; dsimp only; rw [hpCE]
          by_cases hxp : x = p
          · subst x
            simp only [↓reduceIte, BTree.lookup_insert hwf_p]
            by_cases hbn : b = cNew
            · subst b
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨(hcom_iff' _).mpr (Or.inl hp_com), hfull_mem,
                  (hcom_iff' _).mpr (Or.inr hfull_lab), hpf_ext, fun z hzc hpz hzf => ?_⟩
                rcases (hcom_iff' z).mp hzc with hzc0 | rfl
                · left
                  have hzt : IsActiveTrieNode S z := mem_activeTrieNodes_iff.mp
                    ((obs_suffix_tree_induced S).2.1
                      ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hzc0)))
                  have hzp := hp_max z hzt hzf
                  exact hzp.eq_of_length (le_antisymm hzp.length_le hpz.length_le)
                · exact Or.inr hfull_lab.symm
              · rintro ⟨_, hvo, hv_com, hpre, _⟩
                rcases (hcom_iff' (label v)).mp hv_com with hv0 | hv_eq
                · exfalso
                  exact hpcNew_not ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                    ((obs_suffix_tree_induced S).1
                      (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix hpre)
                · exact (hC.label_inj v hvo fullNode hfull_mem (hv_eq.trans hfull_lab.symm)).symm
            · simp only [hbn, ↓reduceIte, hT.comEdges_spec p hp_mem b v]
              constructor
              · rintro ⟨hp0, hvo, hv0, hpre, hmid⟩
                refine ⟨(hcom_iff' _).mpr (Or.inl hp0), hvo, (hcom_iff' _).mpr (Or.inl hv0),
                  hpre, fun z hzc hpz hzv => ?_⟩
                rcases (hcom_iff' z).mp hzc with hzc0 | rfl
                · exact hmid z hzc0 hpz hzv
                · exfalso
                  exact hs_not_trie ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                    ((obs_suffix_tree_induced S).1
                      (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix hzv)
              · rintro ⟨_, hvo, hv_com, hpre, hmid⟩
                rcases (hcom_iff' (label v)).mp hv_com with hv0 | hv_eq
                · exact ⟨hp_com, hvo, hv0, hpre,
                    fun z hzc0 hpz hzv => hmid z ((hcom_iff' z).mpr (Or.inl hzc0)) hpz hzv⟩
                · exfalso
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hpf_ext
                  rw [hv_eq, ← hfull_lab] at hr₁
                  have hget : (label p ++ [b] ++ r₁)[(label p).length]? =
                      (label p ++ [cNew] ++ r₂)[(label p).length]? := by rw [hr₁, hr₂]
                  exact hbn (by simpa [List.append_assoc] using hget)
          · simp only [hxp, ↓reduceIte, hT.comEdges_spec x hx b v]
            constructor
            · rintro ⟨hx0, hvo, hv0, hpre, hmid⟩
              refine ⟨(hcom_iff' _).mpr (Or.inl hx0), hvo, (hcom_iff' _).mpr (Or.inl hv0),
                hpre, fun z hzc hxz hzv => ?_⟩
              rcases (hcom_iff' z).mp hzc with hzc0 | rfl
              · exact hmid z hzc0 hxz hzv
              · exfalso
                exact hs_not_trie ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                  ((obs_suffix_tree_induced S).1
                    (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix hzv)
            · rintro ⟨hx_com, hvo, hv_com, hpre, hmid⟩
              have hx0 : IsActiveComTrieNode S (label x) := by
                rcases (hcom_iff' _).mp hx_com with hx0 | hx_eq
                · exact hx0
                · exfalso
                  rcases (hcom_iff' (label v)).mp hv_com with hv0 | hv_eq
                  · exact hs_not_trie ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                      ((obs_suffix_tree_induced S).1
                        (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix
                        (hx_eq ▸ (List.prefix_append _ _).trans hpre))
                  · have := hpre.length_le; rw [hx_eq, hv_eq] at this; simp at this
              rcases (hcom_iff' (label v)).mp hv_com with hv0 | hv_eq
              · exact ⟨hx0, hvo, hv0, hpre,
                  fun z hzc0 hxz hzv => hmid z ((hcom_iff' z).mpr (Or.inl hzc0)) hxz hzv⟩
              · exfalso
                have hx_t : IsActiveTrieNode S (label x) := mem_activeTrieNodes_iff.mp
                  ((obs_suffix_tree_induced S).2.1
                    ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hx0)))
                have hxp_p : label x <+: label p :=
                  hp_max _ hx_t (hfull_lab.symm ▸ hv_eq ▸ (List.prefix_append _ _).trans hpre)
                rcases hmid (label p) ((hcom_iff' _).mpr (Or.inl hp_com))
                    hxp_p (hv_eq.symm ▸ hfull_lab.symm ▸ hpf_pre) with h1 | h2
                · exact hxp (hC.label_inj x hx p hp_mem h1.symm)
                · exact hs_not_trie (hv_eq ▸ h2 ▸ hp_trie)
        comParent_root := by rw [hpCP]; simp [hfull0.symm, hT.comParent_root]
        comParent_spec := fun v hv hv0 hvc => by
          rw [hpAct] at hv ⊢; rw [hpCP, hpCE]
          by_cases hvf : v = fullNode
          · subst hvf
            exact ⟨p, hp_mem, cNew, by simp, by simp [BTree.lookup_insert hwf_p]⟩
          · have hv0' : IsActiveComTrieNode S (label v) :=
              ((hcom_iff' _).mp hvc).resolve_right fun h =>
                hvf (hC.label_inj v hv fullNode hfull_mem (h.trans hfull_lab.symm))
            obtain ⟨q', hq'm, b', hcp', hlk'⟩ := hT.comParent_spec v hv hv0 hv0'
            refine ⟨q', hq'm, b', by simp [hvf, hcp'], ?_⟩
            by_cases hq'p : q' = p
            · subst hq'p
              have hbn : b' ≠ cNew := fun h => by rw [h, hlk_none] at hlk'; simp at hlk'
              simp [BTree.lookup_insert hwf_p, hbn, hlk']
            · simp [hq'p, hlk']
        comEdges_nonCom := fun x hx hnc => by
          rw [hpAct] at hx; rw [hpCE]
          have hxp : x ≠ p := fun h => hnc (h ▸ (hcom_iff' _).mpr (Or.inl hp_com))
          simp [hxp, hT.comEdges_nonCom x hx fun h => hnc ((hcom_iff' _).mpr (Or.inl h))]
        numComEdges_eq := by
          rw [hpAct, hpNCE, hpCE]
          have hsum : ∑ x ∈ st.activeNodes, (if x = p then
              BTree.insert 2 cNew fullNode (st.comEdges p) else st.comEdges x).size =
              (∑ x ∈ st.activeNodes, (st.comEdges x).size) + 1 := by
            rw [← Finset.add_sum_erase _ _ hp_mem,
              ← Finset.add_sum_erase _ (fun x => (st.comEdges x).size) hp_mem]
            simp only [↓reduceIte, hsz_p]
            have hrest : ∑ x ∈ st.activeNodes.erase p,
                (if x = p then BTree.insert 2 cNew fullNode (st.comEdges p)
                  else st.comEdges x).size =
                ∑ x ∈ st.activeNodes.erase p, (st.comEdges x).size :=
              Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
            rw [hrest]; omega
          rw [hsum, hT.numComEdges_eq] }⟩, by omega⟩
  · -- Case 2b: `d ≠ p` (`p ∉ ComTrie(S)`): split `(q, d)` at `p` and attach `fullNode`.
    have hd_com : IsActiveComTrieNode S (label d) := hd_lab ▸ (activeDes_spec hp_trie).1
    have hpd_pre : label p <+: label d := hd_lab ▸ (activeDes_spec hp_trie).2.1
    have hp_not_com : ¬ IsActiveComTrieNode S (label p) := fun hpc => by
      have h1 := (activeDes_spec hp_trie).2.2 (label p) hpc List.prefix_rfl
      have h2 : (label d).length ≤ (label p).length := hd_lab ▸ h1
      exact hdeq (hC.label_inj d hd_mem p hp_mem
        (hpd_pre.eq_of_length (le_antisymm hpd_pre.length_le h2)).symm)
    have hp0 : p ≠ 0 := fun h => hp_not_com (h ▸ hC.label_root.symm ▸ Or.inl rfl)
    have hd0 : d ≠ 0 := by
      intro h0; rw [h0] at hpd_pre
      have := List.prefix_nil.mp (hC.label_root ▸ hpd_pre)
      exact hp0 (hC.label_inj p hp_mem 0 hC.root_mem (this.trans hC.label_root.symm))
    obtain ⟨q, hq_mem, cq_old, hcp_d, hlk_qd⟩ := hT.comParent_spec d hd_mem hd0 hd_com
    simp only [hcp_d, Option.getD_some]
    obtain ⟨hq_com, _, _, hqd_ext, hmid_qd⟩ := (hT.comEdges_spec q hq_mem cq_old d).mp hlk_qd
    have hqd_pre : label q <+: label d := (List.prefix_append _ _).trans hqd_ext
    have hpq : p ≠ q := fun h => hp_not_com (h ▸ hq_com)
    have hfd_ne : fullNode ≠ d := fun h => hs_not_com (h ▸ hd_com)
    have hfq_ne : fullNode ≠ q := fun h => hs_not_com (h ▸ hq_com)
    have hqp_pre : label q <+: label p := by
      by_cases hle : (label q).length ≤ (label p).length
      · exact List.prefix_of_prefix_length_le hqd_pre hpd_pre hle
      · exfalso
        have hpq' : label p <+: label q :=
          List.prefix_of_prefix_length_le hpd_pre hqd_pre (by omega)
        have h1 := (activeDes_spec hp_trie).2.2 (label q) hq_com hpq'
        have h2 : (label d).length ≤ (label q).length := hd_lab ▸ h1
        have := hqd_ext.length_le; simp at this; omega
    obtain ⟨cq, hnc_q, hqp_ext⟩ := nodeChar_prefix_ext hC hq_mem hp_mem hqp_pre (Ne.symm hpq)
    obtain ⟨cd, hnc_d, hpd_ext⟩ := nodeChar_prefix_ext hC hp_mem hd_mem hpd_pre (Ne.symm hdeq)
    obtain ⟨cNew, hnc_new, hpf_ext⟩ :=
      nodeChar_prefix_ext hC hp_mem hfull_mem hpf_pre (Ne.symm hfp_ne)
    rw [hnc_q, hnc_d, hnc_new]; dsimp only
    have hcq_eq : cq = cq_old := by
      obtain ⟨r₁, hr₁⟩ := hqp_ext.trans hpd_pre
      obtain ⟨r₂, hr₂⟩ := hqd_ext
      have hget : (label q ++ [cq] ++ r₁)[(label q).length]? =
          (label q ++ [cq_old] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
      simpa [List.append_assoc] using hget
    subst hcq_eq
    have hpcNew_not : ¬ IsActiveTrieNode S (label p ++ [cNew]) := fun h => by
      have := (hp_max _ h hpf_ext).length_le; simp at this
    have hcd_trie : IsActiveTrieNode S (label p ++ [cd]) :=
      (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
        ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix hpd_ext
    have hne_cn_cd : cNew ≠ cd := fun h => hpcNew_not (h ▸ hcd_trie)
    have hpaint1 := ConcreteSTree.paintAncestors_spec hC hp_mem true fullNode
      (st.depth fullNode - st.depth p) fullNode hfull_mem hpf_pre (le_refl _)
    rcases hpt1 : st.paintAncestors p true fullNode (st.depth fullNode - st.depth p) fullNode with
      ⟨stP1, pSteps1⟩
    rw [hpt1] at hpaint1; dsimp only at hpaint1 ⊢
    obtain ⟨hpSteps1, hCP1, hpAct1, hpIds1, hpStr1, hpTot1, hpDep1, hpPar1, hpEdg1, hpSN1, hpSI1,
      hpCE1, hpCP1, hpNCE1, hpIn1, hpDes1⟩ := hpaint1
    have hpaint2 := ConcreteSTree.paintAncestors_spec hCP1 (hpAct1 ▸ hq_mem) false p
      (stP1.depth p - stP1.depth q) p (hpAct1 ▸ hp_mem) hqp_pre (le_refl _)
    rcases hpt2 : stP1.paintAncestors q false p (stP1.depth p - stP1.depth q) p with
      ⟨stP2, pSteps2⟩
    rw [hpt2] at hpaint2; dsimp only at hpaint2 ⊢
    obtain ⟨hpSteps2, hCP2, hpAct2, hpIds2, hpStr2, hpTot2, hpDep2, hpPar2, hpEdg2, hpSN2, hpSI2,
      hpCE2, hpCP2, hpNCE2, hpIn2, hpDes2⟩ := hpaint2
    have hwf_q := hT.comEdges_wf q hq_mem
    have hwf_p1 : BTree.IsWF 2 (BTree.insert 2 cd d (.leaf : BTree α ℕ)) :=
      btree_isWF_leaf.insert cd d
    have hwf_p : BTree.IsWF 2 (BTree.insert 2 cNew fullNode (BTree.insert 2 cd d .leaf)) :=
      hwf_p1.insert cNew fullNode
    have hcost_ins := btree_insertQ_cost_le hwf_q cq p
    have hsz_q : (BTree.insert 2 cq p (st.comEdges q)).size = (st.comEdges q).size := by
      rw [BTree.size_insert hwf_q cq p, hlk_qd]; simp
    have hsz_p : (BTree.insert 2 cNew fullNode (BTree.insert 2 cd d (.leaf : BTree α ℕ))).size =
        2 := by
      simp [BTree.size_insert hwf_p1, BTree.lookup_insert btree_isWF_leaf, hne_cn_cd,
        BTree.lookup_leaf, BTree.size_insert btree_isWF_leaf, BTree.size_leaf]
    have hlen_qp : (label q).length < (label p).length :=
      lt_of_le_of_ne hqp_pre.length_le fun h => hpq (hC.label_inj p hp_mem q hq_mem
        (hqp_pre.eq_of_length h).symm)
    have hlen_pd : (label p).length < (label d).length :=
      lt_of_le_of_ne hpd_pre.length_le fun h => hdeq (hC.label_inj d hd_mem p hp_mem
        (hpd_pre.eq_of_length h).symm)
    have hlen_pf : (label p).length < (label fullNode).length :=
      lt_of_le_of_ne hpf_pre.length_le fun h => hfp_ne (hC.label_inj fullNode hfull_mem p hp_mem
        (hpf_pre.eq_of_length h).symm)
    have hno_strad : ∀ x ∈ st.activeNodes, ∀ b y, BTree.lookup b (st.comEdges x) = some y →
        label x <+: label p → label p <+: label y → x = q ∧ y = d ∧ b = cq := by
      intro x hx b y hlk_xy hxp hpy
      obtain ⟨hx_com, _, _, hxy_ext, hmid_xy⟩ := (hT.comEdges_spec x hx b y).mp hlk_xy
      have hxq : x = q := by
        by_cases hle : (label x).length ≤ (label q).length
        · have hxq_p : label x <+: label q := List.prefix_of_prefix_length_le hxp hqp_pre hle
          rcases hmid_xy (label q) hq_com hxq_p (hqp_pre.trans hpy) with h1 | h2
          · exact hC.label_inj x hx q hq_mem h1.symm
          · exfalso; have := hpy.length_le; rw [← h2] at this; omega
        · have hqx_p : label q <+: label x := List.prefix_of_prefix_length_le hqp_pre hxp (by omega)
          rcases hmid_qd (label x) hx_com hqx_p (hxp.trans hpd_pre) with h1 | h2
          · exact hC.label_inj x hx q hq_mem h1
          · exfalso; have := hxp.length_le; rw [h2] at this; omega
      subst x
      have hbc : b = cq := by
        obtain ⟨r₁, hr₁⟩ := hxy_ext; obtain ⟨r₂, hr₂⟩ := hqp_ext
        obtain ⟨t, ht⟩ := hpy
        have h1 : (label q ++ [b] ++ r₁)[(label q).length]? = (label p)[(label q).length]? := by
          rw [hr₁, ← ht, List.getElem?_append_left hlen_qp]
        have h2 : (label q ++ [cq] ++ r₂)[(label q).length]? = (label p)[(label q).length]? := by
          rw [hr₂]
        have h3 := h1.trans h2.symm
        simpa [List.append_assoc] using h3
      subst b
      exact ⟨rfl, Option.some.inj (hlk_xy.symm.trans hlk_qd), rfl⟩
    have hdv_of_q_cq : ∀ v, IsActiveComTrieNode S (label v) →
        label q ++ [cq] <+: label v → label d <+: label v := by
      intro v hvc0 hpre
      have hqc_trie : IsActiveTrieNode S (label q ++ [cq]) := hp_trie.of_prefix hqp_ext
      have hdes_qc : activeDes S (label q ++ [cq]) = label d := by
        refine activeDes_unique_of_com hqc_trie hd_com hqd_ext fun z hzc h1z h2z => ?_
        rcases hmid_qd z hzc ((List.prefix_append _ _).trans h1z) h2z with h1 | h2
        · exfalso; have := h1z.length_le; rw [h1] at this; simp at this
        · exact h2
      have hle_dv : (label d).length ≤ (label v).length := by
        rw [← hdes_qc]; exact (activeDes_spec hqc_trie).2.2 _ hvc0 hpre
      by_contra hnot
      have hex_div : ∃ k, k < (label d).length ∧ k < (label v).length ∧
          (label d).take k = (label v).take k ∧ (label d)[k]? ≠ (label v)[k]? := by
        have hna : ¬ ∀ k < (label d).length, (label d)[k]? = (label v)[k]? := by
          intro hall; apply hnot
          refine ⟨(label v).drop (label d).length, List.ext_getElem? fun k => ?_⟩
          by_cases hk : k < (label d).length
          · rw [List.getElem?_append_left hk, hall k hk]
          · rw [List.getElem?_append_right (by omega), List.getElem?_drop]; congr 1; omega
        push Not at hna; classical
        let k := Nat.find hna; have hk := Nat.find_spec hna
        refine ⟨k, hk.1, by omega, List.ext_getElem? fun j => ?_, hk.2⟩
        by_cases hj : j < k
        · simp only [List.getElem?_take_of_lt hj]
          by_contra hneq; exact Nat.find_min hna hj ⟨by omega, hneq⟩
        · simp [show ¬ j < k by omega]
      obtain ⟨k, hk1, hk2, htk, hdiff⟩ := hex_div
      set m := (label d).take k
      have hm_len : m.length = k := by simp [m]; omega
      have hqm : label q ++ [cq] <+: m := by
        have hle_k : (label q ++ [cq]).length ≤ k := by
          by_contra hgt
          have h1 : (label d)[k]? = (label q ++ [cq])[k]? := by
            obtain ⟨r, hr⟩ := hqd_ext; rw [← hr, List.getElem?_append_left (by omega)]
          have h2 : (label v)[k]? = (label q ++ [cq])[k]? := by
            obtain ⟨r, hr⟩ := hpre; rw [← hr, List.getElem?_append_left (by omega)]
          exact hdiff (h1.trans h2.symm)
        exact List.prefix_of_prefix_length_le hqd_ext (List.take_prefix k _) (by omega)
      have hm_com : IsActiveComTrieNode S m := by
        set c₁ := (label d)[k]; set c₂ := (label v)[k]
        have hcne : c₁ ≠ c₂ := fun h => hdiff (by
          rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]; exact congrArg some h)
        have h1 : m ++ [c₁] <+: label d := by
          have : (label d).take (k + 1) = m ++ [c₁] := List.take_succ_eq_append_getElem hk1
          rw [← this]; exact List.take_prefix _ _
        have h2 : m ++ [c₂] <+: label v := by
          have : (label v).take (k + 1) = m ++ [c₂] := by
            rw [List.take_succ_eq_append_getElem hk2, ← htk]
          rw [← this]; exact List.take_prefix _ _
        exact Or.inr (Or.inr ⟨c₁, c₂, hcne,
          (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
            ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix h1,
          (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
            ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hvc0)))).of_prefix h2⟩)
      rcases hmid_qd m hm_com ((List.prefix_append _ _).trans hqm) (List.take_prefix k _) with
          h1 | h2
      · have := hqm.length_le; rw [h1] at this; simp at this
      · have := congrArg List.length h2; omega
    refine ⟨⟨hpIds2 ▸ hpIds1 ▸ hids, hpStr2 ▸ hpStr1 ▸ hstr, hpTot2 ▸ hpTot1 ▸ htot,
      label, sufList, lN, lL, lC, lLO, lR,
      { occ_bounds := hCP2.occ_bounds, root_mem := hCP2.root_mem, numActive_eq := hCP2.numActive_eq,
        lt_next := hCP2.lt_next, label_root := hCP2.label_root, depth_eq := hCP2.depth_eq,
        label_mem := hCP2.label_mem, label_inj := hCP2.label_inj, label_surj := hCP2.label_surj,
        edges_wf := hCP2.edges_wf, edges_spec := hCP2.edges_spec, parent_root := hCP2.parent_root,
        parent_spec := hCP2.parent_spec, slink_root := hCP2.slink_root, slink_spec :=
          hCP2.slink_spec,
        sufDLL := hCP2.sufDLL, sufCount_eq := hCP2.sufCount_eq, sufList_mem := hCP2.sufList_mem,
        totalSuf_eq := hCP2.totalSuf_eq, lot_valid := hCP2.lot_valid, lotNodes_eq :=
          hCP2.lotNodes_eq,
        lotLeaves_eq := hCP2.lotLeaves_eq, lotChildren_mem := hCP2.lotChildren_mem,
        numEdges_eq := hCP2.numEdges_eq },
      { strNode_spec := fun j hj => by
          rw [hpAct2, hpAct1, hpSN2, hpSN1]
          rcases Finset.mem_insert.mp hj with rfl | hjo
          · simpa [S', hfull_lab] using hfull_mem
          · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
            simpa [S', hne] using hT.strNode_spec j hjo
        strId_spec := fun v hv j => by
          rw [hpAct2, hpAct1] at hv; rw [hpSI2, hpSI1]
          by_cases hvf : v = fullNode
          · subst hvf
            simp only [↓reduceIte, Option.some.injEq, S', ActiveSet.insert_ids,
              ActiveSet.insert_strOf, Finset.mem_insert]
            constructor
            · rintro rfl; exact ⟨Or.inl rfl, by simp [hfull_lab]⟩
            · rintro ⟨rfl | hjo, hEq⟩
              · rfl
              · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
                simp only [hne, ↓reduceIte] at hEq
                exact absurd hEq.symm (hfull_not_str j hjo)
          · simp only [hvf, ↓reduceIte, hT.strId_spec v hv j, S', ActiveSet.insert_ids,
              ActiveSet.insert_strOf, Finset.mem_insert]
            constructor
            · rintro ⟨hjo, hEq⟩
              have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
              exact ⟨Or.inr hjo, by simpa [hne] using hEq⟩
            · rintro ⟨rfl | hjo, hEq⟩
              · simp only [↓reduceIte] at hEq
                exact absurd (hC.label_inj v hv fullNode hfull_mem (hEq.trans hfull_lab.symm)) hvf
              · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
                exact ⟨hjo, by simpa [hne] using hEq⟩
        inTrie_spec := fun v hv => by
          rw [hpAct2, hpAct1] at hv
          rw [hpIn2 v (hpAct1 ▸ hv)]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hpIn1 v hv, htrie_iff, ← hT.inTrie_spec v hv, ← hfull_lab]
          simp only [Bool.true_and, decide_eq_true_eq]
          split_ifs with hbet
          · simp [hbet.2.1]
          · constructor
            · intro h; exact Or.inl h
            · rintro (h | hvf)
              · exact h
              · by_cases hle : (label v).length ≤ (label p).length
                · exact (hT.inTrie_spec v hv).mpr
                    (hp_trie.of_prefix (List.prefix_of_prefix_length_le hvf hpf_pre hle))
                · exfalso; apply hbet
                  refine ⟨List.prefix_of_prefix_length_le hpf_pre hvf (by omega), hvf, fun h => by
                    rw [h] at hle; omega⟩
        desPtr_spec := fun v hv hvin => by
          rw [hpAct2, hpAct1] at hv
          rw [hpDes2 v (hpAct1 ▸ hv)]
          have hvt : IsActiveTrieNode S' (label v) := by
            rw [hpIn2 v (hpAct1 ▸ hv)] at hvin
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hvin
            rw [hpIn1 v hv] at hvin
            simp only [Bool.true_and, decide_eq_true_eq] at hvin
            split_ifs at hvin with hbet1
            · exact (htrie_iff _).mpr (Or.inr (hfull_lab ▸ hbet1.2.1))
            · exact (htrie_iff _).mpr (Or.inl ((hT.inTrie_spec v hv).mp hvin))
          split_ifs with hbet2
          · refine ⟨hpAct2 ▸ hpAct1 ▸ hp_mem, ?_⟩
            refine (activeDes_unique_of_com hvt ((hcom_iff _).mpr (Or.inr (Or.inl rfl)))
              hbet2.2.1 fun z hzc hvz hzp => ?_).symm
            rcases (hcom_iff z).mp hzc with hzc0 | rfl | rfl
            · exfalso
              rcases hmid_qd z hzc0 (hbet2.1.trans hvz) (hzp.trans hpd_pre) with h1 | h2
              · have := hvz.length_le; rw [h1] at this
                exact hbet2.2.2 (hC.label_inj v hv q hq_mem
                  (hbet2.1.eq_of_length (le_antisymm hbet2.1.length_le this)).symm)
              · have := hzp.length_le; rw [h2] at this; omega
            · rfl
            · exfalso; have := hzp.length_le; rw [← hfull_lab] at this; omega
          · rw [hpDes1 v hv]
            split_ifs with hbet1
            · refine ⟨hpAct2 ▸ hpAct1 ▸ hfull_mem, ?_⟩
              refine (activeDes_unique_of_com hvt ((hcom_iff _).mpr (Or.inr (Or.inr hfull_lab)))
                hbet1.2.1 fun z hzc hvz hzf => ?_).symm
              rcases (hcom_iff z).mp hzc with hzc0 | rfl | rfl
              · exfalso
                have hzt : IsActiveTrieNode S z := mem_activeTrieNodes_iff.mp
                  ((obs_suffix_tree_induced S).2.1
                    ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hzc0)))
                have hvp := hvz.trans (hp_max z hzt hzf)
                exact hbet1.2.2 (hC.label_inj v hv p hp_mem
                  (hvp.eq_of_length (le_antisymm hvp.length_le hbet1.1.length_le)))
              · exfalso
                exact hbet1.2.2 (hC.label_inj v hv p hp_mem
                  (hvz.eq_of_length (le_antisymm hvz.length_le hbet1.1.length_le)))
              · exact hfull_lab.symm
            · have hvin0 : st.inTrie v = true := by
                rw [hpIn2 v (hpAct1 ▸ hv)] at hvin
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hvin
                rw [hpIn1 v hv] at hvin
                simpa [hbet1] using hvin
              obtain ⟨hdv, hdv_lab⟩ := hT.desPtr_spec v hv hvin0
              refine ⟨hpAct2 ▸ hpAct1 ▸ hdv, ?_⟩
              have hdv_com : IsActiveComTrieNode S (label (st.desPtr v)) :=
                hdv_lab ▸ (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).1
              have hdv_pre : label v <+: label (st.desPtr v) :=
                hdv_lab ▸ (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).2.1
              refine (activeDes_unique_of_com hvt ((hcom_iff _).mpr (Or.inl hdv_com)) hdv_pre
                fun z hzc hvz hzd => ?_).symm
              rcases (hcom_iff z).mp hzc with hzc0 | rfl | rfl
              · have h1 := (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).2.2 z hzc0 hvz
                rw [← hdv_lab] at h1
                exact hzd.eq_of_length (le_antisymm hzd.length_le h1)
              · exfalso; apply hbet2
                have hqv : label q <+: label v := by
                  by_cases hle : (label q).length ≤ (label v).length
                  · exact List.prefix_of_prefix_length_le hqp_pre hvz hle
                  · exfalso
                    have hvq : label v <+: label q :=
                      List.prefix_of_prefix_length_le hvz hqp_pre (by omega)
                    have h1 := (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).2.2
                      (label q) hq_com hvq
                    rw [← hdv_lab] at h1
                    have := hzd.length_le; omega
                refine ⟨hqv, hvz, fun h => ?_⟩
                subst v
                have h1 := (activeDes_spec ((hT.inTrie_spec q hq_mem).mp hvin0)).2.2
                  (label q) hq_com List.prefix_rfl
                rw [← hdv_lab] at h1; have := hzd.length_le; omega
              · exfalso
                exact hs_not_trie ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                  ((obs_suffix_tree_induced S).1
                    (mem_activeComTrieNodes_iff.mpr hdv_com)))).of_prefix hzd)
        comEdges_wf := fun v hv => by
          rw [hpAct2, hpAct1] at hv; dsimp only; rw [hpCE2, hpCE1]
          split_ifs with h1 h2
          · exact hwf_p
          · subst h2; exact hwf_q.insert cq p
          · exact hT.comEdges_wf v hv
        comEdges_spec := fun x hx b v => by
          rw [hpAct2, hpAct1] at hx ⊢; dsimp only; rw [hpCE2, hpCE1]
          by_cases hxp : x = p
          · subst x
            simp only [↓reduceIte, BTree.lookup_insert hwf_p1,
              BTree.lookup_insert btree_isWF_leaf, BTree.lookup_leaf]
            by_cases hbn : b = cNew
            · subst b
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨(hcom_iff _).mpr (Or.inr (Or.inl rfl)), hfull_mem,
                  (hcom_iff _).mpr (Or.inr (Or.inr hfull_lab)), hpf_ext, fun z hzc hpz hzf => ?_⟩
                rcases (hcom_iff z).mp hzc with hzc0 | rfl | rfl
                · left
                  have hzt : IsActiveTrieNode S z := mem_activeTrieNodes_iff.mp
                    ((obs_suffix_tree_induced S).2.1
                      ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hzc0)))
                  have hzp := hp_max z hzt hzf
                  exact hzp.eq_of_length (le_antisymm hzp.length_le hpz.length_le)
                · exact Or.inl rfl
                · exact Or.inr hfull_lab.symm
              · rintro ⟨_, hvo, hv_com, hpre, _⟩
                rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq | hv_eq
                · exfalso
                  exact hpcNew_not ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                    ((obs_suffix_tree_induced S).1
                      (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix hpre)
                · exfalso; have := hpre.length_le; rw [hv_eq] at this; simp at this
                · exact (hC.label_inj v hvo fullNode hfull_mem (hv_eq.trans hfull_lab.symm)).symm
            · simp only [hbn, ↓reduceIte]
              by_cases hbd : b = cd
              · subst b
                simp only [↓reduceIte, Option.some.injEq]
                constructor
                · rintro rfl
                  refine ⟨(hcom_iff _).mpr (Or.inr (Or.inl rfl)), hd_mem,
                    (hcom_iff _).mpr (Or.inl hd_com), hpd_ext, fun z hzc hpz hzd => ?_⟩
                  rcases (hcom_iff z).mp hzc with hzc0 | rfl | rfl
                  · rcases hmid_qd z hzc0 (hqp_pre.trans hpz) hzd with h1 | h2
                    · exfalso; have := hpz.length_le; rw [h1] at this; omega
                    · exact Or.inr h2
                  · exact Or.inl rfl
                  · exfalso
                    exact hs_not_trie ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                      ((obs_suffix_tree_induced S).1
                        (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix hzd)
                · rintro ⟨_, hvo, hv_com, hpre, hmid⟩
                  rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq | hv_eq
                  · have hdv_p := hdv_of_q_cq v hv0
                      (hqp_ext.trans ((List.prefix_append _ _).trans hpre))
                    rcases hmid (label d) ((hcom_iff _).mpr (Or.inl hd_com)) hpd_pre hdv_p with
                        h1 | h2
                    · exact absurd (hC.label_inj d hd_mem p hp_mem h1) hdeq
                    · exact hC.label_inj d hd_mem v hvo h2
                  · exfalso; have := hpre.length_le; rw [hv_eq] at this; simp at this
                  · exfalso
                    obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hpf_ext
                    rw [hv_eq, ← hfull_lab] at hr₁
                    have hget : (label p ++ [cd] ++ r₁)[(label p).length]? =
                        (label p ++ [cNew] ++ r₂)[(label p).length]? := by rw [hr₁, hr₂]
                    have hEq : cd = cNew := by simpa [List.append_assoc] using hget
                    exact hne_cn_cd hEq.symm
              · simp only [hbd, ↓reduceIte, reduceCtorEq, false_iff, not_and]
                rintro _ hvo hv_com hpre _
                rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq | hv_eq
                · have hb_t : IsActiveTrieNode S (label p ++ [b]) :=
                    (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                      ((obs_suffix_tree_induced S).1
                        (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix hpre
                  exact hp_not_com (Or.inr (Or.inr ⟨b, cd, hbd, hb_t, hcd_trie⟩))
                · have := hpre.length_le; rw [hv_eq] at this; simp at this
                · obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hpf_ext
                  rw [hv_eq, ← hfull_lab] at hr₁
                  have hget : (label p ++ [b] ++ r₁)[(label p).length]? =
                      (label p ++ [cNew] ++ r₂)[(label p).length]? := by rw [hr₁, hr₂]
                  exact hbn (by simpa [List.append_assoc] using hget)
          · simp only [hxp, ↓reduceIte]
            by_cases hxq : x = q
            · subst x
              simp only [↓reduceIte, BTree.lookup_insert hwf_q]
              by_cases hbc : b = cq
              · subst b
                simp only [↓reduceIte, Option.some.injEq]
                constructor
                · rintro rfl
                  refine ⟨(hcom_iff _).mpr (Or.inl hq_com), hp_mem,
                    (hcom_iff _).mpr (Or.inr (Or.inl rfl)), hqp_ext, fun z hzc hqz hzp => ?_⟩
                  rcases (hcom_iff z).mp hzc with hzc0 | rfl | rfl
                  · rcases hmid_qd z hzc0 hqz (hzp.trans hpd_pre) with h1 | h2
                    · exact Or.inl h1
                    · exfalso; have := hzp.length_le; rw [h2] at this; omega
                  · exact Or.inr rfl
                  · exfalso; have := hzp.length_le; rw [← hfull_lab] at this; omega
                · rintro ⟨_, hvo, hv_com, hpre, hmid⟩
                  rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq | hv_eq
                  · exfalso
                    have hdv_p := hdv_of_q_cq v hv0 hpre
                    rcases hmid (label p) ((hcom_iff _).mpr (Or.inr (Or.inl rfl)))
                        hqp_pre (hpd_pre.trans hdv_p) with h1 | h2
                    · exact hpq (hC.label_inj p hp_mem q hq_mem h1)
                    · exact hp_not_com (h2 ▸ hv0)
                  · exact (hC.label_inj v hvo p hp_mem hv_eq).symm
                  · exfalso
                    rcases hmid (label p) ((hcom_iff _).mpr (Or.inr (Or.inl rfl)))
                        hqp_pre (hv_eq.symm ▸ hfull_lab.symm ▸ hpf_pre) with h1 | h2
                    · exact hpq (hC.label_inj p hp_mem q hq_mem h1)
                    · have := congrArg List.length h2; rw [hv_eq, ← hfull_lab] at this; omega
              · simp only [hbc, ↓reduceIte, hT.comEdges_spec q hq_mem b v]
                constructor
                · rintro ⟨hq0, hvo, hv0, hpre, hmid⟩
                  refine ⟨(hcom_iff _).mpr (Or.inl hq0), hvo, (hcom_iff _).mpr (Or.inl hv0),
                    hpre, fun z hzc hqz hzv => ?_⟩
                  rcases (hcom_iff z).mp hzc with hzc0 | rfl | rfl
                  · exact hmid z hzc0 hqz hzv
                  · exfalso
                    have := hno_strad q hq_mem b v
                      ((hT.comEdges_spec q hq_mem b v).mpr ⟨hq0, hvo, hv0, hpre, hmid⟩) hqz hzv
                    exact hbc this.2.2
                  · exfalso
                    exact hs_not_trie ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                      ((obs_suffix_tree_induced S).1
                        (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix hzv)
                · rintro ⟨_, hvo, hv_com, hpre, hmid⟩
                  rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq | hv_eq
                  · exact ⟨hq_com, hvo, hv0, hpre,
                      fun z hzc0 hqz hzv => hmid z ((hcom_iff z).mpr (Or.inl hzc0)) hqz hzv⟩
                  · exfalso
                    obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hqp_ext
                    rw [hv_eq] at hr₁
                    have hget : (label q ++ [b] ++ r₁)[(label q).length]? =
                        (label q ++ [cq] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
                    exact hbc (by simpa [List.append_assoc] using hget)
                  · exfalso
                    obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hqp_ext.trans hpf_pre
                    rw [hv_eq, ← hfull_lab] at hr₁
                    have hget : (label q ++ [b] ++ r₁)[(label q).length]? =
                        (label q ++ [cq] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
                    exact hbc (by simpa [List.append_assoc] using hget)
            · simp only [hxq, ↓reduceIte, hT.comEdges_spec x hx b v]
              constructor
              · rintro ⟨hx0, hvo, hv0, hpre, hmid⟩
                refine ⟨(hcom_iff _).mpr (Or.inl hx0), hvo, (hcom_iff _).mpr (Or.inl hv0),
                  hpre, fun z hzc hxz hzv => ?_⟩
                rcases (hcom_iff z).mp hzc with hzc0 | rfl | rfl
                · exact hmid z hzc0 hxz hzv
                · exfalso
                  have := hno_strad x hx b v
                    ((hT.comEdges_spec x hx b v).mpr ⟨hx0, hvo, hv0, hpre, hmid⟩) hxz hzv
                  exact hxq this.1
                · exfalso
                  exact hs_not_trie ((mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                    ((obs_suffix_tree_induced S).1
                      (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix hzv)
              · rintro ⟨hx_com, hvo, hv_com, hpre, hmid⟩
                have hx0 : IsActiveComTrieNode S (label x) := by
                  rcases (hcom_iff _).mp hx_com with hx0 | hx_eq | hx_eq
                  · exact hx0
                  · exact absurd (hC.label_inj x hx p hp_mem hx_eq) hxp
                  · exfalso
                    rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq | hv_eq
                    · exact hs_not_trie ((mem_activeTrieNodes_iff.mp
                        ((obs_suffix_tree_induced S).2.1
                          ((obs_suffix_tree_induced S).1
                            (mem_activeComTrieNodes_iff.mpr hv0)))).of_prefix
                          (hx_eq ▸ (List.prefix_append _ _).trans hpre))
                    · have := hpre.length_le; rw [hx_eq, hv_eq,
                      ← hfull_lab] at this; simp at this; omega
                    · have := hpre.length_le; rw [hx_eq, hv_eq] at this; simp at this
                rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq | hv_eq
                · exact ⟨hx0, hvo, hv0, hpre,
                    fun z hzc0 hxz hzv => hmid z ((hcom_iff z).mpr (Or.inl hzc0)) hxz hzv⟩
                · exfalso
                  have hxp_p : label x <+: label p := hv_eq ▸ (List.prefix_append _ _).trans hpre
                  have hlen_x : (label x).length < (label p).length := by
                    have := hpre.length_le; rw [hv_eq] at this; simp at this; omega
                  by_cases hle : (label x).length ≤ (label q).length
                  · have hxq_p : label x <+: label q :=
                      List.prefix_of_prefix_length_le hxp_p hqp_pre hle
                    rcases hmid (label q) ((hcom_iff _).mpr (Or.inl hq_com))
                        hxq_p (hv_eq.symm ▸ hqp_pre) with h1 | h2
                    · exact hxq (hC.label_inj x hx q hq_mem h1.symm)
                    · exact hpq (hC.label_inj p hp_mem q hq_mem (hv_eq.symm.trans h2.symm))
                  · have hqx_p : label q <+: label x :=
                      List.prefix_of_prefix_length_le hqp_pre hxp_p (by omega)
                    rcases hmid_qd (label x) hx0 hqx_p (hxp_p.trans hpd_pre) with h1 | h2
                    · exact hxq (hC.label_inj x hx q hq_mem h1)
                    · rw [h2] at hlen_x; omega
                · exfalso
                  have hx_t : IsActiveTrieNode S (label x) := mem_activeTrieNodes_iff.mp
                    ((obs_suffix_tree_induced S).2.1
                      ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hx0)))
                  have hxp_p : label x <+: label p :=
                    hp_max _ hx_t (hfull_lab.symm ▸ hv_eq ▸ (List.prefix_append _ _).trans hpre)
                  rcases hmid (label p) ((hcom_iff _).mpr (Or.inr (Or.inl rfl)))
                      hxp_p (hv_eq.symm ▸ hfull_lab.symm ▸ hpf_pre) with h1 | h2
                  · exact hxp (hC.label_inj x hx p hp_mem h1.symm)
                  · exact hs_not_trie (hv_eq ▸ h2 ▸ hp_trie)
        comParent_root := by
          rw [hpCP2, hpCP1]; simp [hfull0.symm, hp0.symm, hd0.symm, hT.comParent_root]
        comParent_spec := fun v hv hv0 hvc => by
          rw [hpAct2, hpAct1] at hv ⊢; rw [hpCP2, hpCP1, hpCE2, hpCE1]
          by_cases hvf : v = fullNode
          · subst hvf
            exact ⟨p, hp_mem, cNew, by simp, by simp [BTree.lookup_insert hwf_p1]⟩
          · by_cases hvp : v = p
            · subst hvp
              exact ⟨q, hq_mem, cq, by simp [hvf], by simp [hpq.symm, BTree.lookup_insert hwf_q]⟩
            · by_cases hvd : v = d
              · subst hvd
                exact ⟨p, hp_mem, cd, by simp [hvf, hvp],
                  by simp [BTree.lookup_insert hwf_p1, hne_cn_cd.symm,
                    BTree.lookup_insert btree_isWF_leaf]⟩
              · have hv0' : IsActiveComTrieNode S (label v) := by
                  rcases (hcom_iff _).mp hvc with h1 | h2 | h3
                  · exact h1
                  · exact absurd (hC.label_inj v hv p hp_mem h2) hvp
                  · exact absurd
                      (hC.label_inj v hv fullNode hfull_mem (h3.trans hfull_lab.symm)) hvf
                obtain ⟨q', hq'm, b', hcp', hlk'⟩ := hT.comParent_spec v hv hv0 hv0'
                have hq'p : q' ≠ p := fun h =>
                  hp_not_com (h ▸ ((hT.comEdges_spec q' hq'm b' v).mp hlk').1)
                refine ⟨q', hq'm, b', by simp [hvf, hvp, hvd, hcp'], ?_⟩
                simp only [hq'p, ↓reduceIte]
                by_cases hq'q : q' = q
                · subst hq'q
                  have hbc : b' ≠ cq := fun h => by
                    rw [h, hlk_qd] at hlk'; exact hvd (Option.some.inj hlk').symm
                  simp [BTree.lookup_insert hwf_q, hbc, hlk']
                · simp [hq'q, hlk']
        comEdges_nonCom := fun x hx hnc => by
          rw [hpAct2, hpAct1] at hx; rw [hpCE2, hpCE1]
          have hxp : x ≠ p := fun h => hnc (h ▸ (hcom_iff _).mpr (Or.inr (Or.inl rfl)))
          have hxq : x ≠ q := fun h => hnc (h ▸ (hcom_iff _).mpr (Or.inl hq_com))
          simp [hxp, hxq, hT.comEdges_nonCom x hx fun h => hnc ((hcom_iff _).mpr (Or.inl h))]
        numComEdges_eq := by
          rw [hpAct2, hpAct1, hpNCE2, hpNCE1, hpCE2, hpCE1]
          have hsum : ∑ x ∈ st.activeNodes, (if x = p then
              BTree.insert 2 cNew fullNode (BTree.insert 2 cd d .leaf)
              else if x = q then BTree.insert 2 cq p (st.comEdges q)
              else st.comEdges x).size = (∑ x ∈ st.activeNodes, (st.comEdges x).size) + 2 := by
            rw [← Finset.add_sum_erase _ _ hp_mem,
              ← Finset.add_sum_erase _ (fun x => (st.comEdges x).size) hp_mem]
            have hp0_sz : (st.comEdges p).size = 0 := by
              rw [hT.comEdges_nonCom p hp_mem hp_not_com]; rfl
            simp only [↓reduceIte, hsz_p, hp0_sz, Nat.zero_add]
            have hrest : ∑ x ∈ st.activeNodes.erase p,
                (if x = p then BTree.insert 2 cNew fullNode (BTree.insert 2 cd d .leaf)
                  else if x = q then BTree.insert 2 cq p (st.comEdges q)
                  else st.comEdges x).size =
                ∑ x ∈ st.activeNodes.erase p, (st.comEdges x).size := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
              simp only [hxp, ↓reduceIte]
              split_ifs with hxq
              · subst hxq; exact hsz_q
              · rfl
            rw [hrest]; omega
          rw [hsum, hT.numComEdges_eq] }⟩, by
      rw [hpDep1] at hpSteps2
      have hdp_le : st.depth p ≤ st.depth fullNode := by
        rw [hC.depth_eq p hp_mem, hC.depth_eq fullNode hfull_mem]; exact hpf_pre.length_le
      omega⟩


/-- Phase 2 of suffix-tree insertion: updates `ComTrieValid S` to `ComTrieValid (S.insert i s hcan)`
in worst-case `O(|s| + log σ)` time (`main.tex:873–897`). -/
@[expose] def ConcreteSTree.comTrieInsert (st : ConcreteSTree α) (i fullNode : ℕ) :
    ConcreteSTree α × ℕ :=
  if st.inTrie fullNode then st.comTrieInsertInTrie i fullNode
  else st.comTrieInsertOutside i fullNode

theorem ConcreteSTree.comTrieInsert_spec [Fintype α] {S : ActiveSet α}
    {i : ℕ} {s : List α} {hcan : S.CanInsert i s}
    {st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) (activeOcc (S.insert i s hcan)) ∅
      st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    (hids : st.activeStrIds = (S.insert i s hcan).ids)
    (hstr : ∀ j, (st.strArr j).toList = (S.insert i s hcan).strOf j)
    (htot : st.totalStrLen = (S.insert i s hcan).totalLen)
    {fullNode : ℕ} (hfull_mem : fullNode ∈ st.activeNodes) (hfull_lab : label fullNode = s) :
    let (st', cost) := st.comTrieInsert i fullNode
    st'.Valid (S.insert i s hcan) ∧
    cost ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + 3 * s.length + 6 := by
  dsimp only [ConcreteSTree.comTrieInsert]
  split_ifs with hin
  · exact ConcreteSTree.comTrieInsertInTrie_spec hC hT hids hstr htot hfull_mem hfull_lab hin
  · exact ConcreteSTree.comTrieInsertOutside_spec hC hT hids hstr htot hfull_mem hfull_lab hin

/-! ## Full Insertion (`insertString`), Theorem 3 (`theo_STree_insert`), and Section 6.1 -/

/-- Full online insertion of a fresh non-empty string `(i, s)` into `ConcreteSTree`
(`main.tex:611–617, 873–897`), returning `(st', cost)`. -/
@[expose] def ConcreteSTree.insertString (st : ConcreteSTree α) (i : ℕ) (s : List α) :
    ConcreteSTree α × ℕ :=
  let (st1, fullNode, cost1) := st.streeInsertOnly i s
  let (st2, cost2) := st1.comTrieInsert i fullNode
  (st2, cost1 + cost2)

/-- Exact correctness, `O(n)` space, and worst-case `O(|s| (log σ + 1))` time bound for
`ConcreteSTree.insertString`. -/
theorem ConcreteSTree.insertString_spec [Fintype α] {S : ActiveSet α} {st : ConcreteSTree α}
    (hV : st.Valid S) {i : ℕ} {s : List α} (hcan : S.CanInsert i s) :
    let (st', cost) := st.insertString i s
    st'.Valid (S.insert i s hcan) ∧
    st'.space ≤ 44 * (S.insert i s hcan).totalLen + 20 ∧
    cost ≤ 24 * s.length * (Nat.log 2 (Fintype.card α) + 1) + 36 * s.length + 7 := by
  have h1 := ConcreteSTree.streeInsertOnly_spec hV hcan
  dsimp only [ConcreteSTree.insertString]
  dsimp only at h1
  rcases hst1 : st.streeInsertOnly i s with ⟨st1, fullNode, cost1⟩
  rw [hst1] at h1; dsimp only at h1
  obtain ⟨hids, hstr, htot, hcost1, label, sufList, lN, lL, lC, lLO, lR,
    hC1, hT1, hfn_mem, hfn_lab⟩ := h1
  have h2 := ConcreteSTree.comTrieInsert_spec hC1 hT1 hids hstr htot hfn_mem hfn_lab
  dsimp only at h2 ⊢
  rcases hst2 : st1.comTrieInsert i fullNode with ⟨st2, cost2⟩
  rw [hst2] at h2
  obtain ⟨hV2, hcost2⟩ := h2
  have hs_pos : 1 ≤ s.length := List.length_pos_iff.mpr hcan.1
  have hmul : 4 * (Nat.log 2 (Fintype.card α) + 1) ≤
      4 * s.length * (Nat.log 2 (Fintype.card α) + 1) := by
    have : 4 ≤ 4 * s.length := Nat.le_mul_of_pos_right 4 hs_pos
    exact Nat.mul_le_mul_right _ this
  refine ⟨hV2, hV2.space_le, ?_⟩
  have hadd : 20 * s.length * (Nat.log 2 (Fintype.card α) + 1) +
      4 * s.length * (Nat.log 2 (Fintype.card α) + 1) =
      24 * s.length * (Nat.log 2 (Fintype.card α) + 1) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  omega

/-- **Theorem 3** (`theo:STree_insert`, `main.tex:611–617`):
Given a generalized Weiner suffix tree `STree(𝒮)` for an active set `𝒮` of strings over a
linearly ordered finite alphabet `α` of size `σ`, inserting a fresh non-empty string `S_i` updates
`STree(𝒮)` to `STree(𝒮 ∪ {S_i})` in `O(‖𝒮 ∪ {S_i}‖)` space and worst-case
`O(|S_i| (log σ + 1))` time. -/
theorem theo_STree_insert [Fintype α] {S : ActiveSet α} {st : ConcreteSTree α}
    (hV : st.Valid S) {i : ℕ} {s : List α} (hcan : S.CanInsert i s) :
    ∃ st' cost,
      st' = (st.insertString i s).1 ∧
      cost = (st.insertString i s).2 ∧
      st'.Valid (S.insert i s hcan) ∧
      st'.space ≤ 44 * (S.insert i s hcan).totalLen + 20 ∧
      cost ≤ 24 * s.length * (Nat.log 2 (Fintype.card α) + 1) + 36 * s.length + 7 := by
  have h := st.insertString_spec hV hcan
  rcases hres : st.insertString i s with ⟨st', cost⟩
  rw [hres] at h
  exact ⟨st', cost, rfl, rfl, h⟩

/-- Section 6.1 (`main.tex:873–897`): insert `(i, s)` into `ConcreteSTree` and immediately report
all length-bounded forward overlaps `ℱ_i^{≥ ℓ}`. -/
@[expose] def ConcreteSTree.insertAndQueryForward (st : ConcreteSTree α) (i ℓ : ℕ) (s : List α) :
    ConcreteSTree α × Finset (ℕ × ℕ × ℕ) × ℕ :=
  let (st', insCost) := st.insertString i s
  let (overlaps, qCost) := st'.queryForward i ℓ
  (st', overlaps, insCost + qCost)

/-- **Section 6.1 forward insertion + query soundness (`main.tex:873–897`)**:
inserts `(i, s)` into `ConcreteSTree` and computes exact `ℱ_i^{≥ ℓ}` in `O(‖𝒮'‖)` space and
worst-case `O(|s| (log σ + 1) + |ℱ_i^{≥ ℓ}|)` time (and `|ℱ_i^{≥ ℓ}| ≤ |𝒮'|`). -/
theorem ConcreteSTree.insertAndQueryForward_spec [Fintype α] {S : ActiveSet α}
    {st : ConcreteSTree α} (hV : st.Valid S) {i : ℕ} {s : List α} (hcan : S.CanInsert i s)
    (ℓ : ℕ) :
    let S' := S.insert i s hcan
    let (st', overlaps, cost) := st.insertAndQueryForward i ℓ s
    st'.Valid S' ∧
    st'.space ≤ 44 * S'.totalLen + 20 ∧
    overlaps = S'.forwardOverlapsBounded i ℓ ∧
    overlaps.card ≤ S'.card ∧
    cost ≤ 24 * s.length * (Nat.log 2 (Fintype.card α) + 1) +
      41 * s.length + 4 * overlaps.card + 22 := by
  have h1 := st.insertString_spec hV hcan
  dsimp only [ConcreteSTree.insertAndQueryForward]
  dsimp only at h1
  rcases hins : st.insertString i s with ⟨st', insCost⟩
  rw [hins] at h1
  obtain ⟨hV', hsp', hci⟩ := h1
  have h2 := hV'.queryForward_spec (i := i) (Finset.mem_insert_self i S.ids) ℓ
  dsimp only at h2 ⊢
  rcases hq : st'.queryForward i ℓ with ⟨overlaps, qCost⟩
  rw [hq] at h2
  obtain ⟨hov, hcq, hcard⟩ := h2
  have hlen : ((S.insert i s hcan).strOf i).length = s.length := by simp
  rw [hlen] at hcq
  exact ⟨hV', hsp', hov, hcard, by omega⟩

end ComTrieInsert

end Papers.arxiv_2407_17814
