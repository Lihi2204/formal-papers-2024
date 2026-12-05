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

public import Papers.arxiv_2407_17814.SuffixTreeScan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# McCreight Online Suffix-Tree Insertion Loop and Worst-Case Bound (Sections 3.4 & 6.1)

Proves `mcCreightStep_spec`, `mcCreightLoop_spec`, and `ConcreteSTree.streeInsertOnly_spec`,
establishing worst-case `O(|s| (log σ + 1))` online insertion into the generalized Weiner suffix
tree while preserving `ComTrieValid S` via Observation 2 (`obs_suffix_tree_induced`).

## Main definitions

* `mcCreightLoop`: executes all `|s|` McCreight steps in decreasing suffix length.
* `ConcreteSTree.streeInsertOnly`: Phase 1 suffix-tree insertion returning
  `(st', fullStrNode, cost)`.

## Main results

* `mcCreightStep_spec`, `mcCreightLoop_spec`: exact potential inequalities and invariant
  preservation.
* `ConcreteSTree.streeInsertOnly_spec`: `CoreValidRep (activeOcc (S.insert i s hcan)) ∅` and
  `ComTrieValid S` in worst-case `O(|s| (log σ + 1))` time.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section McCreightLoop

variable {α : Type} [LinearOrder α]

omit [LinearOrder α] in
private theorem take_drop_tail {l : List α} {q d : ℕ} (hd : 0 < d) :
    ((l.drop q).take d).tail = (l.drop (q + 1)).take (d - 1) := by
  have hd1 : d = (d - 1) + 1 := by omega
  conv_lhs => rw [hd1, take_tail_eq, List.tail_drop]

omit [LinearOrder α] in
private theorem tail_take_succ_drop_pred {s : List α} {q d : ℕ} (hq : q > 0) :
    ((s.drop (q - 1)).take (d + 1)).tail = (s.drop q).take d := by
  rw [take_tail_eq, List.tail_drop, show q - 1 + 1 = q by omega]

omit [LinearOrder α] in
private theorem mcInv_strProps {S : ActiveSet α} {i : ℕ} {s : Array α}
    {hcan : S.CanInsert i s.toList} {q : ℕ} {st : ConcreteSTree α}
    (hstr : ∀ j, (st.strArr j).toList = (S.insert i s.toList hcan).strOf j)
    (hq : q < s.size) :
    (∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j) ∧
    (st.strArr i).toList = s.toList ∧
    (st.strArr i).size = s.size ∧
    q < (st.strArr i).size ∧
    activeOcc S ⊆ occQ S i q ∧
    (i, q) ∉ occQ S i q ∧
    (st.strArr i).toList.drop q = s.toList.drop q ∧
    (s.toList.drop q).length = s.size - q := by
  have hstr_S : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j := fun j hj => by
    have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
    simpa [ActiveSet.insert_strOf_ne S i s.toList hcan hne] using hstr j
  have hstr_i : (st.strArr i).toList = s.toList := by
    simpa [ActiveSet.insert_strOf_self] using hstr i
  have hsize_i : (st.strArr i).size = s.size := by
    have := congrArg List.length hstr_i; simpa using this
  exact ⟨hstr_S, hstr_i, hsize_i, by omega, activeOcc_subset_occQ S i q,
    mem_occQ_not_mem hcan.2.1, by rw [hstr_i], by simp⟩

private theorem mcInv_fastScan_onEdge [Fintype α] {S : ActiveSet α} {i : ℕ} {s : Array α}
    {q : ℕ} {ms : McCreightState α} {label sufList lN lL lC lLO lR}
    (hC : ms.st.CoreValidRep (occQ S i q) (mcPending ms.pendingHead ms.pendingLeaf)
      label sufList lN lL lC lLO lR)
    (hq : q < s.size)
    (hanc : ms.anchor ∈ ms.st.activeNodes)
    (htd_le : ms.targetDepth ≤ s.size - q)
    (hanc_pre : label ms.anchor <+: (s.toList.drop q).take ms.targetDepth)
    (htd_sub : OccSubstr ms.st.strArr (occQ S i q) ((s.toList.drop q).take ms.targetDepth))
    {x c hops fcost : ℕ} {a ch : α}
    (hfs : ms.st.fastScan s q ms.targetDepth (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor =
      (.onEdge x c a ch, hops, fcost)) :
    x ∈ ms.st.activeNodes ∧ BTree.lookup a (ms.st.edges x) = some c ∧
    ms.st.depth x < ms.targetDepth ∧ ms.targetDepth < ms.st.depth c ∧
    label x <+: (s.toList.drop q).take ms.targetDepth ∧
    (s.toList.drop q).take ms.targetDepth <+: label c ∧
    (s.toList.drop q).take ms.targetDepth ++ [ch] <+: label c ∧
    ms.st.depth ms.anchor + hops ≤ ms.st.depth x ∧
    fcost ≤ (hops + 1) * (4 * (Nat.log 2 (Fintype.card α) + 1) + 4) := by
  have hf := ConcreteSTree.fastScan_spec hC (s := s) (q := q) (targetDepth := ms.targetDepth)
    (by omega) htd_sub (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor hanc hanc_pre le_rfl
  rw [hfs] at hf; exact hf

private theorem mcInv_fastScan_atNode [Fintype α] {S : ActiveSet α} {i : ℕ} {s : Array α}
    {q : ℕ} {ms : McCreightState α} {label sufList lN lL lC lLO lR}
    (hC : ms.st.CoreValidRep (occQ S i q) (mcPending ms.pendingHead ms.pendingLeaf)
      label sufList lN lL lC lLO lR)
    (hq : q < s.size)
    (hanc : ms.anchor ∈ ms.st.activeNodes)
    (htd_le : ms.targetDepth ≤ s.size - q)
    (hanc_pre : label ms.anchor <+: (s.toList.drop q).take ms.targetDepth)
    (htd_sub : OccSubstr ms.st.strArr (occQ S i q) ((s.toList.drop q).take ms.targetDepth))
    {x0 hops fcost : ℕ}
    (hfs : ms.st.fastScan s q ms.targetDepth (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor =
      (.atNode x0, hops, fcost)) :
    x0 ∈ ms.st.activeNodes ∧ label x0 = (s.toList.drop q).take ms.targetDepth ∧
    ms.st.depth ms.anchor + hops ≤ ms.st.depth x0 ∧
    fcost ≤ (hops + 1) * (4 * (Nat.log 2 (Fintype.card α) + 1) + 4) ∧
    ms.st.depth x0 = ms.targetDepth := by
  have hf := ConcreteSTree.fastScan_spec hC (s := s) (q := q) (targetDepth := ms.targetDepth)
    (by omega) htd_sub (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor hanc hanc_pre le_rfl
  rw [hfs] at hf
  obtain ⟨hx0, hx0_lab, hdh, hfc⟩ := hf
  have hdx0 : ms.st.depth x0 = ms.targetDepth := by
    rw [hC.depth_eq x0 hx0, hx0_lab, List.length_take, List.length_drop, Array.length_toList]
    omega
  exact ⟨hx0, hx0_lab, hdh, hfc, hdx0⟩

private theorem mcCreightStep_onEdge_spec [Fintype α] {S : ActiveSet α} {i : ℕ} {s : Array α}
    {hcan : S.CanInsert i s.toList} {q : ℕ} {ms : McCreightState α}
    (hinv : McCreightInv S i s hcan q ms) (hq : q < s.size)
    {x c hops fcost : ℕ} {a ch : α}
    (hfs : ms.st.fastScan s q ms.targetDepth (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor =
      (.onEdge x c a ch, hops, fcost)) :
    let (ms', hops', matched, cost) := mcCreightStep ms i s q
    let B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
    McCreightInv S i s hcan (q + 1) ms' ∧
    ms.st.depth ms.anchor + hops' ≤ ms'.st.depth ms'.anchor + 1 ∧
    ms.targetDepth + matched ≤ ms'.targetDepth + 1 ∧
    cost ≤ (hops' + matched + 3) * B + 12 := by
  rw [mcCreightStep_of_onEdge hfs]; dsimp only
  obtain ⟨_, hids, hstr, htot, label, sufList, lN, lL, lC, lLO, lR,
    hC, hT, hanc, hanc_le, htd_le, hanc_pre, htd_sub, hnone_inv, hhead_inv, hleaf_inv,
    hfull_inv⟩ := hinv
  obtain ⟨hstr_S, hstr_i, hsize_i, hp_bd, hsub_S, hp_not, hw_eq, hw_len⟩ := mcInv_strProps hstr hq
  set B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
  obtain ⟨hx, hlk, hdx_lt, htd_lt_dc, hx_pre, htc, hch_ext, hdh, hfc⟩ :=
    mcInv_fastScan_onEdge hC hq hanc htd_le hanc_pre htd_sub hfs
  have hdx : ms.st.depth x = (label x).length := hC.depth_eq x hx
  have hdc : ms.st.depth c = (label c).length := hC.depth_eq c ((hC.edges_spec x hx a c).mp hlk).1
  have htd_len : ((s.toList.drop q).take ms.targetDepth).length = ms.targetDepth := by
    simp only [List.length_take, List.length_drop, Array.length_toList]; omega
  have hx_ne_head : ∀ w, ms.pendingHead = some w → x ≠ w := fun w hw hEq => by
    obtain ⟨hw_act, _, _, _, _, hw_lab, _⟩ := hhead_inv w hw
    have := congrArg List.length (hEq ▸ hw_lab)
    simp only [List.length_take, List.length_drop, Array.length_toList] at this; omega
  have hx_ne_leaf : ∀ v, ms.pendingLeaf = some v → x ≠ v := fun v hv hEq => by
    obtain ⟨hv_act, _, _, _, hv_lab⟩ := hleaf_inv v hv
    have := congrArg List.length (hEq ▸ hv_lab)
    simp only [List.length_drop, Array.length_toList] at this; omega
  have hx_not_pend : x ∉ mcPending ms.pendingHead ms.pendingLeaf := by
    rw [mem_mcPending_iff, not_or]
    exact ⟨fun h => hx_ne_head x h rfl, fun h => hx_ne_leaf x h rfl⟩
  by_cases hrem : ms.targetDepth = s.size - q
  · simp only [hrem, ↓reduceIte]
    -- Op C: `ms.targetDepth = s.size - q`, so `ms.pendingHead = none`!
    have hhead_none : ms.pendingHead = none := by
      cases hh : ms.pendingHead with
      | none => rfl
      | some w =>
        obtain ⟨_, _, _, hlt, _⟩ := hhead_inv w hh; omega
    have htake_all : (s.toList.drop q).take ms.targetDepth = s.toList.drop q :=
      List.take_of_length_le (by simp; omega)
    rw [htake_all] at hx_pre htc hch_ext
    have hpu : (ms.st.strArr i).toList.drop q ≠ label x := fun h => by
      rw [hw_eq] at h; have := congrArg List.length h; omega
    have hp_ne_c : (ms.st.strArr i).toList.drop q ≠ label c := fun h => by
      rw [hw_eq] at h; have := congrArg List.length h; omega
    have hsp := ConcreteSTree.splitEdgeMark_spec hC hT hstr_S hsub_S hx hlk hp_not hp_bd
      (hw_eq.symm ▸ hx_pre) (hw_eq.symm ▸ htc) hpu hp_ne_c (hw_eq.symm ▸ hch_ext)
    dsimp only at hsp
    have hlen_eq : ((ms.st.strArr i).toList.drop q).length = s.size - q := by
      rw [hw_eq, hw_len]
    rw [hlen_eq] at hsp
    have hsm_f := ms.st.splitEdgeMark_fields x c a ch (s.size - q) (i, q)
    rcases hsm : ms.st.splitEdgeMark x c a ch (s.size - q) (i, q) with ⟨st1, wNode, opCost⟩
    rw [hsm] at hsp hsm_f; dsimp only at hsp hsm_f ⊢
    obtain ⟨hw_id, hw_not, hopc, lN1, lL1, lC1, lLO1, lR1, hC1, hT1⟩ := hsp
    set label1 : ℕ → List α := fun y => if y = wNode then s.toList.drop q else label y
    have hlab1_eq : (fun y => if y = wNode then (ms.st.strArr i).toList.drop q else label y) =
        label1 := by funext y; rw [hw_eq]
    rw [hlab1_eq] at hC1 hT1
    have hw0 : wNode ≠ 0 := fun h => hw_not (h ▸ hC.root_mem)
    have hx_ne_w : x ≠ wNode := fun h => hw_not (h ▸ hx)
    have hst1_fields : st1.activeStrIds = ms.st.activeStrIds ∧ st1.strArr = ms.st.strArr ∧
        st1.totalStrLen = ms.st.totalStrLen ∧
        st1.activeNodes = Insert.insert wNode ms.st.activeNodes := hsm_f
    have hw1_mem : wNode ∈ st1.activeNodes := hst1_fields.2.2.2 ▸ Finset.mem_insert_self _ _
    -- `st2 = st1` since `ms.pendingHead = none`
    have hst2_eq : st1.resolveOptSlink ms.pendingHead wNode = st1 := by simp [hhead_none]
    -- Resolve `pendingLeaf`:
    have hpend1 : Insert.insert wNode (mcPending ms.pendingHead ms.pendingLeaf) =
        mcPending (some wNode) ms.pendingLeaf := by
      ext y; simp [mem_mcPending_iff, hhead_none, eq_comm]
    have hC3 : (st1.resolveOptSlink ms.pendingLeaf wNode).CoreValidRep (occQ S i (q + 1))
        (mcPending none (some wNode)) label1 (fun y => if y = wNode then [(i, q)] else sufList y)
        lN1 lL1 lC1 lLO1 lR1 := by
      rw [occQ_succ]
      cases hl : ms.pendingLeaf with
      | none =>
        simpa [hhead_none, hl] using hC1
      | some v =>
        obtain ⟨hv_act, hv0, _, _, hv_lab⟩ := hleaf_inv v hl
        have hvw : v ≠ wNode := fun h => hw_not (h ▸ hv_act)
        have hpend_eq : (Insert.insert wNode (mcPending ms.pendingHead (some v))).erase v =
            mcPending none (some wNode) := by
          ext y
          simp only [hhead_none, mcPending_none_some, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hyv, h1 | h2⟩
            · exact h1
            · exact absurd h2 hyv
          · intro h; subst h; exact ⟨hvw.symm, Or.inl rfl⟩
        rw [← hpend_eq]
        rw [hl] at hC1
        refine ConcreteSTree.setSlink_spec hC1 hv0 hw1_mem ?_
        simp only [label1, ↓reduceIte, hvw, hv_lab, List.tail_drop, show q - 1 + 1 = q by omega]
    set st3 := (st1.resolveOptSlink ms.pendingHead wNode).resolveOptSlink ms.pendingLeaf wNode
    have hC3' : st3.CoreValidRep (occQ S i (q + 1)) (mcPending none (some wNode)) label1
        (fun y => if y = wNode then [(i, q)] else sufList y) lN1 lL1 lC1 lLO1 lR1 := by
      simpa [st3, hst2_eq] using hC3
    have hT3 : st3.ComTrieValid S label1 :=
      comTrieValid_resolveOptSlink (comTrieValid_resolveOptSlink hT1 _ _) _ _
    have hC4 : (if q + 1 = s.size then st3.setSlink wNode 0 else st3).CoreValidRep
        (occQ S i (q + 1)) (mcPending none (if q + 1 = s.size then none else some wNode))
        label1 (fun y => if y = wNode then [(i, q)] else sufList y) lN1 lL1 lC1 lLO1 lR1 := by
      split_ifs with hlast
      · have he : (mcPending none (some wNode)).erase wNode = mcPending none none := by
          ext y; simp
        rw [← he]
        refine ConcreteSTree.setSlink_spec hC3' hw0 hC3'.root_mem ?_
        exact tail_eq_label_root_of_length_one hC3'.label_root (by simp [label1]; omega)
      · exact hC3'
    set st4 := if q + 1 = s.size then st3.setSlink wNode 0 else st3
    have hT4 : st4.ComTrieValid S label1 := by
      dsimp only [st4]; split_ifs
      · exact comTrieValid_setSlink hT3 _ _
      · exact hT3
    have hst4_act : st4.activeNodes = Insert.insert wNode ms.st.activeNodes := by
      have h3 : st3.activeNodes = st1.activeNodes := by
        dsimp only [st3]; rw [hst2_eq]
        cases ms.pendingLeaf <;> rfl
      have h4 : st4.activeNodes = st3.activeNodes := by dsimp only [st4]; split_ifs <;> rfl
      rw [h4, h3, hst1_fields.2.2.2]
    have hst4_str : st4.strArr = ms.st.strArr := by
      have h3 : st3.strArr = st1.strArr := by
        dsimp only [st3]; rw [hst2_eq]; cases ms.pendingLeaf <;> rfl
      have h4 : st4.strArr = st3.strArr := by dsimp only [st4]; split_ifs <;> rfl
      rw [h4, h3, hst1_fields.2.1]
    have hx4 : x ∈ st4.activeNodes := hst4_act ▸ Finset.mem_insert_of_mem hx
    have hx_not4 : x ∉ mcPending none (if q + 1 = s.size then none else some wNode) := by
      split_ifs <;> simp [hx_ne_w]
    obtain ⟨hnanc_mem, hnanc_lab, hnanc_dep⟩ := nextAnchor_spec hC4 hx4 hx_not4
    have hx_dep4 : st4.depth x = ms.st.depth x := by
      rw [hC4.depth_eq x hx4, hC.depth_eq x hx]; simp [label1, hx_ne_w]
    have hlab1_x : label1 x = label x := by simp [label1, hx_ne_w]
    have hnext_pre : label1 (st4.nextAnchor x) <+:
        (s.toList.drop (q + 1)).take (s.size - q - 1) := by
      rw [hnanc_lab, hlab1_x]
      have h1 : (label x).tail <+: (s.toList.drop q).tail := isPrefix_tail hx_pre
      rw [List.tail_drop] at h1
      rwa [List.take_of_length_le (by simp; omega)]
    have hnext_sub : OccSubstr st4.strArr (occQ S i (q + 1))
        ((s.toList.drop (q + 1)).take (s.size - q - 1)) := by
      rw [hst4_str, List.take_of_length_le (by simp; omega)]
      have h1 := occSubstr_tail_occQ_succ hstr_S (hw_eq ▸ htc |> (hC.label_mem c
        ((hC.edges_spec x hx a c).mp hlk).1).occSubstr.of_prefix)
      simpa [hw_eq, List.tail_drop] using h1
    refine ⟨{
      q_le := by omega
      activeStrIds_eq := by
        have : st4.activeStrIds = st1.activeStrIds := by
          dsimp only [st4, st3]; rw [hst2_eq]
          split_ifs <;> cases ms.pendingLeaf <;> rfl
        rw [this, hst1_fields.1, hids]
      strArr_eq := fun j => by rw [hst4_str]; exact hstr j
      totalStrLen_eq := by
        have : st4.totalStrLen = st1.totalStrLen := by
          dsimp only [st4, st3]; rw [hst2_eq]
          split_ifs <;> cases ms.pendingLeaf <;> rfl
        rw [this, hst1_fields.2.2.1, htot]
      exists_rep := ⟨label1, _, lN1, lL1, lC1, lLO1, lR1, hC4, hT4, hnanc_mem,
        by dsimp only; omega, by dsimp only; omega, hnext_pre, hnext_sub,
        fun _ => Or.inr (by dsimp only; omega),
        fun _ h => by simp at h,
        fun v hv => by
          dsimp only at hv ⊢
          by_cases hlast : q + 1 = s.size
          · simp [hlast] at hv
          · simp only [hlast, ↓reduceIte, Option.some.injEq] at hv; subst v
            refine ⟨hst4_act ▸ Finset.mem_insert_self _ _, hw0, by omega, by omega, ?_⟩
            simp [label1]
        , fun _ => by
          dsimp only; split_ifs with hq0
          · exact ⟨hst4_act ▸ Finset.mem_insert_self _ _, by simp [label1, hq0]⟩
          · obtain ⟨hfm, hfl⟩ := hfull_inv (by omega)
            have hfw : ms.fullStrNode ≠ wNode := fun h => hw_not (h ▸ hfm)
            exact ⟨hst4_act ▸ Finset.mem_insert_of_mem hfm, by simp [label1, hfw, hfl]⟩⟩
    }, by omega, by omega, ?_⟩
    have hmul : (hops + 1) * B + B ≤ (hops + 0 + 3) * B := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B (by omega)
    change fcost ≤ (hops + 1) * B at hfc
    omega
  · simp only [hrem, ↓reduceIte]
    -- Op D: `ms.targetDepth < s.size - q`, so `ms.pendingHead = some wPrev` (unless impossible!)
    have htd_lt : ms.targetDepth < s.size - q := by omega
    have hq_td_lt : q + ms.targetDepth < s.size := by omega
    rw [Array.getElem?_eq_getElem hq_td_lt]; dsimp only
    set nc := s[q + ms.targetDepth]
    -- Prove `nc ≠ ch`!
    have hne_ch : nc ≠ ch := by
      cases hh : ms.pendingHead with
      | none =>
        exfalso
        rcases hnone_inv hh with h1 | h2 <;> omega
      | some wPrev =>
        obtain ⟨_, _, _, _, _, _, chOld, hne_old, hsub_old⟩ := hhead_inv wPrev hh
        have hch_eq : ch = chOld := by
          by_contra hne
          have hmid := ((hC.edges_spec x hx a c).mp hlk).2.2
          have hbranch : IsOccNode ms.st.strArr (occQ S i q)
              ((s.toList.drop q).take ms.targetDepth) :=
            Or.inr (Or.inr ⟨ch, chOld, hne,
              (hC.label_mem c ((hC.edges_spec x hx a c).mp hlk).1).occSubstr.of_prefix hch_ext,
              hsub_old⟩)
          rcases hmid _ hbranch hx_pre htc with h1 | h2
          · have := congrArg List.length h1; omega
          · have := congrArg List.length h2; omega
        intro hEq
        apply hne_old
        rw [Array.getElem?_eq_getElem hq_td_lt, ← hch_eq, ← hEq]
    -- Now run `splitEdgeAttach_spec`!
    have hnc_ext : (s.toList.drop q).take ms.targetDepth ++ [nc] <+: s.toList.drop q := by
      have htk : (s.toList.drop q).take (ms.targetDepth + 1) =
          (s.toList.drop q).take ms.targetDepth ++ [nc] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp [nc, List.getElem_drop]
      rw [← htk]; exact List.take_prefix _ _
    have hsp := ConcreteSTree.splitEdgeAttach_spec hC hT hstr_S hsub_S hx hlk hp_not hp_bd
      hne_ch (by omega) (by omega) (hw_eq.symm ▸ hx_pre) (hw_eq.symm ▸ htc)
      (hw_eq.symm ▸ hch_ext) (hw_eq.symm ▸ hnc_ext)
    dsimp only at hsp
    have hlen_eq : ((ms.st.strArr i).toList.drop q).length = s.size - q := by
      rw [hw_eq, hw_len]
    rw [hlen_eq] at hsp
    have hsa_f := ms.st.splitEdgeAttach_fields x c a ch nc ms.targetDepth (s.size - q) (i, q)
    rcases hsa : ms.st.splitEdgeAttach x c a ch nc ms.targetDepth (s.size - q) (i, q) with
      ⟨st1, wNode, z, opCost⟩
    rw [hsa] at hsp hsa_f; dsimp only at hsp hsa_f ⊢
    obtain ⟨hw_id, hz_id, hw_not, hz_not, hopc, lN1, lL1, lC1, lLO1, lR1, hC1, hT1⟩ := hsp
    set pStr := (s.toList.drop q).take ms.targetDepth
    set label1 : ℕ → List α :=
      fun y => if y = z then s.toList.drop q else if y = wNode then pStr else label y
    have hlab1_eq : (fun y => if y = z then (ms.st.strArr i).toList.drop q
        else if y = wNode then ((ms.st.strArr i).toList.drop q).take ms.targetDepth
        else label y) = label1 := by funext y; simp only [hw_eq, label1, pStr]
    rw [hlab1_eq] at hC1 hT1
    have hzw : z ≠ wNode := by omega
    have hw0 : wNode ≠ 0 := fun h => hw_not (h ▸ hC.root_mem)
    have hz0 : z ≠ 0 := fun h => hz_not (h ▸ hC.root_mem)
    have hst1_fields : st1.activeStrIds = ms.st.activeStrIds ∧ st1.strArr = ms.st.strArr ∧
        st1.totalStrLen = ms.st.totalStrLen ∧
        st1.activeNodes = Insert.insert z (Insert.insert wNode ms.st.activeNodes) := hsa_f
    have hw1_mem : wNode ∈ st1.activeNodes :=
      hst1_fields.2.2.2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hz1_mem : z ∈ st1.activeNodes :=
      hst1_fields.2.2.2 ▸ Finset.mem_insert_self _ _
    -- Step 1: resolve `pendingHead` to `wNode`
    set st2 := st1.resolveOptSlink ms.pendingHead wNode
    have hC2 : st2.CoreValidRep (occQ S i (q + 1))
        (Insert.insert z (Insert.insert wNode (mcPending none ms.pendingLeaf)))
        label1 (fun y => if y = z then [(i, q)] else if y = wNode then [] else sufList y)
        lN1 lL1 lC1 lLO1 lR1 := by
      rw [occQ_succ]
      cases hh : ms.pendingHead with
      | none =>
        simpa [st2, hh] using hC1
      | some wPrev =>
        obtain ⟨hw_act, hwP0, hq0, _, _, hw_lab, _⟩ := hhead_inv wPrev hh
        have hwPz : wPrev ≠ z := fun h => hz_not (h ▸ hw_act)
        have hwPw : wPrev ≠ wNode := fun h => hw_not (h ▸ hw_act)
        have hwP_ne_leaf : ∀ v, ms.pendingLeaf = some v → wPrev ≠ v := fun v hv hEq => by
          obtain ⟨_, _, _, _, hv_lab⟩ := hleaf_inv v hv
          have h1 := congrArg List.length (hEq ▸ hw_lab)
          have h2 := congrArg List.length hv_lab
          simp only [List.length_take, List.length_drop, Array.length_toList] at h1 h2; omega
        have hpeq : (Insert.insert z (Insert.insert wNode (mcPending (some wPrev)
            ms.pendingLeaf))).erase wPrev =
            Insert.insert z (Insert.insert wNode (mcPending none ms.pendingLeaf)) := by
          ext y
          simp only [Finset.mem_erase, Finset.mem_insert, mem_mcPending_iff, Option.some.injEq,
            reduceCtorEq, false_or]
          constructor
          · rintro ⟨hy, rfl | rfl | h1 | hy'⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd h1.symm hy
            · exact Or.inr (Or.inr hy')
          · rintro (rfl | rfl | hy')
            · exact ⟨hwPz.symm, Or.inl rfl⟩
            · exact ⟨hwPw.symm, Or.inr (Or.inl rfl)⟩
            · exact ⟨(hwP_ne_leaf y hy').symm, Or.inr (Or.inr (Or.inr hy'))⟩
        rw [← hpeq]; rw [hh] at hC1
        dsimp only [st2]; rw [hh]
        refine ConcreteSTree.setSlink_spec hC1 hwP0 hw1_mem ?_
        simp only [label1, hzw.symm, ↓reduceIte, hwPz, hwPw, hw_lab, pStr]
        exact (tail_take_succ_drop_pred hq0).symm
    -- Step 2: resolve `pendingLeaf` to `z`
    set st3 := st2.resolveOptSlink ms.pendingLeaf z
    have hst2_act : st2.activeNodes = st1.activeNodes := by
      dsimp only [st2]; cases ms.pendingHead <;> rfl
    have hC3 : st3.CoreValidRep (occQ S i (q + 1)) (mcPending (some wNode) (some z))
        label1 (fun y => if y = z then [(i, q)] else if y = wNode then [] else sufList y)
        lN1 lL1 lC1 lLO1 lR1 := by
      cases hl : ms.pendingLeaf with
      | none =>
        have hpeq : Insert.insert z (Insert.insert wNode (mcPending none none)) =
            mcPending (some wNode) (some z) := by ext y; simp; tauto
        rw [← hpeq]; simpa [st3, hl] using hC2
      | some v =>
        obtain ⟨hv_act, hv0, hq0, _, hv_lab⟩ := hleaf_inv v hl
        have hvz : v ≠ z := fun h => hz_not (h ▸ hv_act)
        have hvw : v ≠ wNode := fun h => hw_not (h ▸ hv_act)
        have hpeq : (Insert.insert z (Insert.insert wNode (mcPending none (some v)))).erase v =
            mcPending (some wNode) (some z) := by
          ext y
          simp only [mcPending_none_some, mcPending_some_some, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hy, rfl | rfl | h1⟩
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact absurd h1 hy
          · rintro (rfl | rfl)
            · exact ⟨hvw.symm, Or.inr (Or.inl rfl)⟩
            · exact ⟨hvz.symm, Or.inl rfl⟩
        rw [← hpeq]; rw [hl] at hC2
        dsimp only [st3]; rw [hl]
        refine ConcreteSTree.setSlink_spec hC2 hv0 (hst2_act ▸ hz1_mem) ?_
        simp only [label1, ↓reduceIte, hvz, hvw, hv_lab, List.tail_drop,
          show q - 1 + 1 = q by omega]
    -- Step 3: if `ms.targetDepth = 1`, set `slink wNode 0`
    set st4 := if ms.targetDepth = 1 then st3.setSlink wNode 0 else st3
    have hC4 : st4.CoreValidRep (occQ S i (q + 1))
        (mcPending (if ms.targetDepth = 1 then none else some wNode) (some z))
        label1 (fun y => if y = z then [(i, q)] else if y = wNode then [] else sufList y)
        lN1 lL1 lC1 lLO1 lR1 := by
      dsimp only [st4]
      split_ifs with h1
      · have hpeq : (mcPending (some wNode) (some z)).erase wNode = mcPending none (some z) := by
          ext y; simp only [mcPending_some_some, mcPending_none_some, Finset.mem_erase,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hy, h⟩ => h.resolve_left hy, fun h => ⟨h ▸ hzw, Or.inr h⟩⟩
        rw [← hpeq]
        refine ConcreteSTree.setSlink_spec hC3 hw0 hC3.root_mem ?_
        exact tail_eq_label_root_of_length_one hC3.label_root
          (by simp [label1, hzw.symm, htd_len, h1])
      · exact hC3
    -- Step 4: `q + 1 = s.size` is impossible since `ms.targetDepth ≥ 1` and `< s.size - q`!
    have hnot_last : q + 1 ≠ s.size := by omega
    set st5 := if q + 1 = s.size then st4.setSlink z 0 else st4
    have hst5_eq : st5 = st4 := by simp [st5, hnot_last]
    have hT5 : st5.ComTrieValid S label1 := by
      rw [hst5_eq]; dsimp only [st4]; split_ifs
      · exact comTrieValid_setSlink
          (comTrieValid_resolveOptSlink (comTrieValid_resolveOptSlink hT1 _ _) _ _) _ _
      · exact comTrieValid_resolveOptSlink (comTrieValid_resolveOptSlink hT1 _ _) _ _
    have hC5 : st5.CoreValidRep (occQ S i (q + 1))
        (mcPending (if ms.targetDepth = 1 then none else some wNode)
          (if q + 1 = s.size then none else some z))
        label1 (fun y => if y = z then [(i, q)] else if y = wNode then [] else sufList y)
        lN1 lL1 lC1 lLO1 lR1 := by
      simpa [hst5_eq, hnot_last] using hC4
    have hst5_act : st5.activeNodes =
        Insert.insert z (Insert.insert wNode ms.st.activeNodes) := by
      have h3 : st3.activeNodes = st1.activeNodes := by
        dsimp only [st3]; cases ms.pendingLeaf <;> exact hst2_act
      have h4 : st4.activeNodes = st3.activeNodes := by dsimp only [st4]; split_ifs <;> rfl
      rw [hst5_eq, h4, h3, hst1_fields.2.2.2]
    have hst5_str : st5.strArr = ms.st.strArr := by
      have h2 : st2.strArr = st1.strArr := by dsimp only [st2]; cases ms.pendingHead <;> rfl
      have h3 : st3.strArr = st2.strArr := by dsimp only [st3]; cases ms.pendingLeaf <;> rfl
      have h4 : st4.strArr = st3.strArr := by dsimp only [st4]; split_ifs <;> rfl
      rw [hst5_eq, h4, h3, h2, hst1_fields.2.1]
    have hx5 : x ∈ st5.activeNodes :=
      hst5_act ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    have hxw : x ≠ wNode := fun h => hw_not (h ▸ hx)
    have hxz : x ≠ z := fun h => hz_not (h ▸ hx)
    have hx_not5 : x ∉ mcPending (if ms.targetDepth = 1 then none else some wNode)
        (if q + 1 = s.size then none else some z) := by
      split_ifs <;> simp [hxw, hxz]
    obtain ⟨hnanc_mem, hnanc_lab, hnanc_dep⟩ := nextAnchor_spec hC5 hx5 hx_not5
    have hx_dep5 : st5.depth x = ms.st.depth x := by
      rw [hC5.depth_eq x hx5, hC.depth_eq x hx]; simp [label1, hxz, hxw]
    have hlab1_x : label1 x = label x := by simp [label1, hxz, hxw]
    set nextAnc := if ms.targetDepth = 1 then 0 else st5.nextAnchor x
    have hna_mem : nextAnc ∈ st5.activeNodes := by
      dsimp only [nextAnc]; split_ifs
      · exact hC5.root_mem
      · exact hnanc_mem
    have hna_dep : st5.depth nextAnc = if ms.targetDepth = 1 then 0 else ms.st.depth x - 1 := by
      dsimp only [nextAnc]; split_ifs
      · simp [hC5.depth_eq 0 hC5.root_mem, hC5.label_root]
      · omega
    have hna_pre : label1 nextAnc <+: (s.toList.drop (q + 1)).take (ms.targetDepth - 1) := by
      dsimp only [nextAnc]; split_ifs with h1
      · simp [hC5.label_root]
      · rw [hnanc_lab, hlab1_x, ← take_drop_tail (by omega)]
        exact isPrefix_tail hx_pre
    have hnext_sub : OccSubstr st5.strArr (occQ S i (q + 1))
        ((s.toList.drop (q + 1)).take (ms.targetDepth - 1)) := by
      rw [hst5_str, ← take_drop_tail (by omega)]
      exact occSubstr_tail_occQ_succ hstr_S htd_sub
    refine ⟨{
      q_le := by omega
      activeStrIds_eq := by
        have : st5.activeStrIds = st1.activeStrIds := by
          rw [hst5_eq]; dsimp only [st4, st3, st2]
          split_ifs <;> cases ms.pendingLeaf <;> cases ms.pendingHead <;> rfl
        rw [this, hst1_fields.1, hids]
      strArr_eq := fun j => by rw [hst5_str]; exact hstr j
      totalStrLen_eq := by
        have : st5.totalStrLen = st1.totalStrLen := by
          rw [hst5_eq]; dsimp only [st4, st3, st2]
          split_ifs <;> cases ms.pendingLeaf <;> cases ms.pendingHead <;> rfl
        rw [this, hst1_fields.2.2.1, htot]
      exists_rep := ⟨label1, _, lN1, lL1, lC1, lLO1, lR1, hC5, hT5, hna_mem,
        by dsimp only; rw [hna_dep]; split_ifs <;> omega, by dsimp only; omega,
        hna_pre, hnext_sub,
        fun hnone => by
          dsimp only at hnone ⊢
          by_cases h1 : ms.targetDepth = 1
          · left; rw [hna_dep]; simp [h1]
          · simp [h1] at hnone
        , fun w hw => by
          dsimp only at hw ⊢
          by_cases h1 : ms.targetDepth = 1
          · simp [h1] at hw
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hw; subst w
            refine ⟨hst5_act ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hw0,
              by omega, by omega, by rw [hna_dep]; simp [h1]; omega,
              by simp [label1, hzw.symm, pStr, show ms.targetDepth - 1 + 1 = ms.targetDepth by
                omega], ch, ?_, ?_⟩
            · have hIdx : q + 1 + (ms.targetDepth - 1) = q + ms.targetDepth := by omega
              rw [hIdx, Array.getElem?_eq_getElem hq_td_lt]
              exact fun h => hne_ch (Option.some.inj h)
            · rw [hst5_str]
              have h1' := occSubstr_tail_occQ_succ hstr_S
                ((hC.label_mem c ((hC.edges_spec x hx a c).mp hlk).1).occSubstr.of_prefix hch_ext)
              have hne_p : pStr ≠ [] := by
                intro h; rw [h] at htd_len; simp at htd_len; omega
              have htail_app : (pStr ++ [ch]).tail =
                  (s.toList.drop (q + 1)).take (ms.targetDepth - 1) ++ [ch] := by
                rw [List.tail_append_of_ne_nil hne_p, take_drop_tail (by omega)]
              rwa [htail_app] at h1'
        , fun v hv => by
          dsimp only at hv; simp only [hnot_last, ↓reduceIte] at hv
          injection hv with hv; subst hv
          exact ⟨hst5_act ▸ Finset.mem_insert_self _ _, hz0, by omega, by omega,
            by simp [label1]⟩
        , fun _ => by
          dsimp only; split_ifs with hq0
          · exact ⟨hst5_act ▸ Finset.mem_insert_self _ _, by simp [label1, hq0]⟩
          · obtain ⟨hfm, hfl⟩ := hfull_inv (by omega)
            have hfz : ms.fullStrNode ≠ z := fun h => hz_not (h ▸ hfm)
            have hfw : ms.fullStrNode ≠ wNode := fun h => hw_not (h ▸ hfm)
            exact ⟨hst5_act ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hfm),
              by simp [label1, hfz, hfw, hfl]⟩⟩
    }, by rw [hna_dep]; split_ifs <;> omega, by omega, ?_⟩
    have hmul : (hops + 1) * B + B ≤ (hops + 0 + 3) * B := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B (by omega)
    change fcost ≤ (hops + 1) * B at hfc
    omega

private theorem mcCreightStep_atNode_noBranch_spec [Fintype α] {S : ActiveSet α} {i : ℕ}
    {s : Array α} {hcan : S.CanInsert i s.toList} {q : ℕ} {ms : McCreightState α}
    (hinv : McCreightInv S i s hcan q ms) (hq : q < s.size)
    {x0 hops fcost matched scost : ℕ} {sres : SlowScanRes α}
    (hfs : ms.st.fastScan s q ms.targetDepth (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor =
      (.atNode x0, hops, fcost))
    (hss : (ms.st.resolveOptSlink ms.pendingHead x0).slowScan s q
      (s.size - (q + (ms.st.resolveOptSlink ms.pendingHead x0).depth x0) + 1) x0 =
      (sres, matched, scost))
    (hnb : ∀ u c a ch nc d, sres ≠ .onEdgeBranch u c a ch nc d) :
    let (ms', hops', matched', cost) := mcCreightStep ms i s q
    let B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
    McCreightInv S i s hcan (q + 1) ms' ∧
    ms.st.depth ms.anchor + hops' ≤ ms'.st.depth ms'.anchor + 1 ∧
    ms.targetDepth + matched' ≤ ms'.targetDepth + 1 ∧
    cost ≤ (hops' + matched' + 3) * B + 12 := by
  set B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
  obtain ⟨_, hids, hstr, htot, label, sufList, lN, lL, lC, lLO, lR,
    hC, hT, hanc, hanc_le, htd_le, hanc_pre, htd_sub, hnone_inv, hhead_inv, hleaf_inv,
    hfull_inv⟩ := hinv
  obtain ⟨hstr_S, hstr_i, hsize_i, hp_bd, hsub_S, hp_not, hw_eq, hw_len⟩ := mcInv_strProps hstr hq
  rw [mcCreightStep_of_atNode hfs]; dsimp only
  obtain ⟨hx0, hx0_lab, hdh, hfc, hdx0⟩ :=
    mcInv_fastScan_atNode hC hq hanc htd_le hanc_pre htd_sub hfs
  -- Step 1: resolve `pendingHead` to `x0`
  set st0 := ms.st.resolveOptSlink ms.pendingHead x0
  have hC0 : st0.CoreValidRep (occQ S i q) (mcPending none ms.pendingLeaf)
      label sufList lN lL lC lLO lR := by
    refine resolveOptSlink_head hC hx0 fun w hw => ?_
    obtain ⟨_, hw0, hq0, _, _, hw_lab, _⟩ := hhead_inv w hw
    refine ⟨hw0, ?_, fun v hv hEq => ?_⟩
    · rw [hx0_lab, hw_lab]; exact (tail_take_succ_drop_pred hq0).symm
    · obtain ⟨_, _, _, _, hv_lab⟩ := hleaf_inv v hv
      have h1 := congrArg List.length (hEq ▸ hw_lab)
      have h2 := congrArg List.length hv_lab
      simp only [List.length_take, List.length_drop, Array.length_toList] at h1 h2; omega
  have hT0 : st0.ComTrieValid S label := comTrieValid_resolveOptSlink hT _ _
  have hst0_eq : st0.activeNodes = ms.st.activeNodes ∧ st0.depth = ms.st.depth ∧
      st0.strArr = ms.st.strArr ∧ st0.activeStrIds = ms.st.activeStrIds ∧
      st0.totalStrLen = ms.st.totalStrLen := by
    dsimp only [st0]; cases ms.pendingHead <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hdx0_0 : st0.depth x0 = ms.st.depth x0 := by rw [hst0_eq.2.1]
  have hx0_0 : x0 ∈ st0.activeNodes := hst0_eq.1 ▸ hx0
  have hx0_pre : label x0 <+: s.toList.drop q := hx0_lab ▸ List.take_prefix _ _
  have hsscan := ConcreteSTree.slowScan_spec hC0 (by omega) (s := s) (q := q)
    (s.size - (q + st0.depth x0) + 1) x0 hx0_0 hx0_pre (le_refl _)
  dsimp only at hsscan ⊢
  rw [hss] at hsscan ⊢; dsimp only at hsscan ⊢
  have hstr0_S : ∀ j ∈ S.ids, (st0.strArr j).toList = S.strOf j := by
    rw [hst0_eq.2.2.1]; exact hstr_S
  have hw0_eq : (st0.strArr i).toList.drop q = s.toList.drop q := by
    rw [hst0_eq.2.2.1, hw_eq]
  have hp_bd0 : q < (st0.strArr i).size := by rw [hst0_eq.2.2.1]; exact hp_bd
  cases sres with
  | atNodeEnd u =>
    dsimp only
    obtain ⟨hu, hu_lab, hdu_ge, hdm, hsc⟩ := hsscan
    have hu_not_leaf : ∀ v, ms.pendingLeaf = some v → u ≠ v := fun v hv hEq => by
      obtain ⟨_, _, _, _, hv_lab⟩ := hleaf_inv v hv
      have := congrArg List.length (hEq ▸ hu_lab)
      have h2 := congrArg List.length hv_lab
      simp only [List.length_drop, Array.length_toList] at this h2; omega
    have hmk := ConcreteSTree.markSufAt_spec hC0 hT0 hu hp_not hp_bd0 (hw0_eq.trans hu_lab.symm)
    dsimp only at hmk
    obtain ⟨lL1, lC1, lLO1, lR1, hC1, hT1⟩ := hmk
    set st1 := st0.markSufAt u (i, q)
    have hst1_fields : st1.activeNodes = st0.activeNodes ∧ st1.depth = st0.depth ∧
        st1.strArr = st0.strArr ∧ st1.activeStrIds = st0.activeStrIds ∧
        st1.totalStrLen = st0.totalStrLen := st0.markSufAt_fields u (i, q)
    set st2 := st1.resolveOptSlink ms.pendingLeaf u
    have hC2 : st2.CoreValidRep (occQ S i (q + 1)) (mcPending none none) label
        (fun y => if y = u then (i, q) :: sufList u else sufList y)
        lN lL1 lC1 lLO1 lR1 := by
      rw [occQ_succ, mcPending_none_none]
      refine resolveOptSlink_leaf hC1 (hst1_fields.1 ▸ hu) fun v hv => ?_
      obtain ⟨_, hv0, hq0, _, hv_lab⟩ := hleaf_inv v hv
      exact ⟨hv0, by rw [hu_lab, hv_lab, List.tail_drop, show q - 1 + 1 = q by omega]⟩
    have hT2 : st2.ComTrieValid S label := comTrieValid_resolveOptSlink hT1 _ _
    have hst2_eq : st2.activeNodes = st0.activeNodes ∧ st2.depth = st0.depth ∧
        st2.strArr = st0.strArr ∧ st2.activeStrIds = st0.activeStrIds ∧
        st2.totalStrLen = st0.totalStrLen := by
      dsimp only [st2]; cases ms.pendingLeaf <;> exact hst1_fields
    have hu2 : u ∈ st2.activeNodes := hst2_eq.1 ▸ hu
    obtain ⟨hnanc_mem, hnanc_lab, hnanc_dep⟩ := nextAnchor_spec hC2 hu2 (by simp)
    have hnext_pre : label (st2.nextAnchor u) <+:
        (s.toList.drop (q + 1)).take (st2.depth (st2.nextAnchor u)) := by
      rw [hnanc_lab, hu_lab, List.tail_drop]
      have : (s.toList.drop (q + 1)).length = st2.depth (st2.nextAnchor u) := by
        rw [hC2.depth_eq _ hnanc_mem, hnanc_lab, hu_lab, List.tail_drop]
      rw [← this, List.take_length]
    have hnext_sub : OccSubstr st2.strArr (occQ S i (q + 1))
        ((s.toList.drop (q + 1)).take (st2.depth (st2.nextAnchor u))) := by
      have hEq : (s.toList.drop (q + 1)).take (st2.depth (st2.nextAnchor u)) =
          label (st2.nextAnchor u) := by
        refine (List.IsPrefix.eq_of_length hnext_pre ?_).symm
        rw [List.length_take, hC2.depth_eq _ hnanc_mem, hnanc_lab, hu_lab, List.tail_drop]
        simp
      rw [hEq]; exact (hC2.label_mem _ hnanc_mem).occSubstr
    refine ⟨{
      q_le := by omega
      activeStrIds_eq := by rw [hst2_eq.2.2.2.1, hst0_eq.2.2.2.1, hids]
      strArr_eq := fun j => by rw [hst2_eq.2.2.1, hst0_eq.2.2.1]; exact hstr j
      totalStrLen_eq := by rw [hst2_eq.2.2.2.2, hst0_eq.2.2.2.2, htot]
      exists_rep := ⟨label, _, lN, lL1, lC1, lLO1, lR1, hC2, hT2, hnanc_mem, le_refl _,
        by dsimp only; rw [hnanc_dep, hst2_eq.2.1, hC0.depth_eq u hu, hu_lab, hw_len]; omega,
        hnext_pre, hnext_sub, fun _ => Or.inl rfl, fun _ h => by simp at h,
        fun _ h => by simp at h,
        fun _ => by
          dsimp only; split_ifs with hq0
          · exact ⟨hu2, by simpa [hq0] using hu_lab⟩
          · obtain ⟨hfm, hfl⟩ := hfull_inv (by omega)
            exact ⟨hst2_eq.1 ▸ hst0_eq.1 ▸ hfm, hfl⟩⟩
    }, by rw [hnanc_dep, hst2_eq.2.1, hst0_eq.2.1] at *; omega,
       by rw [hnanc_dep, hst2_eq.2.1, hst0_eq.2.1] at *; omega, ?_⟩
    have hmul : (hops + 1) * B + (matched + 1) * B ≤ (hops + matched + 3) * B := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right B (by omega)
    change fcost ≤ (hops + 1) * B at hfc; change scost ≤ (matched + 1) * B at hsc
    omega
  | atNodeNew u a =>
    dsimp only
    obtain ⟨hu, hlk_none, hua_pre, hdu_ge, hdm, hsc⟩ := hsscan
    have hat := ConcreteSTree.attachLeafAt_spec hC0 hT0 hstr0_S hsub_S hu hlk_none hp_not
      hp_bd0 (hw0_eq.symm ▸ hua_pre)
    dsimp only at hat
    have hlen_eq : ((st0.strArr i).toList.drop q).length = s.size - q := by
      rw [hw0_eq, hw_len]
    rw [hlen_eq] at hat
    have haa_f := st0.attachLeafAt_fields u a (s.size - q) (i, q)
    rcases haa : st0.attachLeafAt u a (s.size - q) (i, q) with ⟨st1, z, opCost⟩
    rw [haa] at hat haa_f; dsimp only at hat haa_f ⊢
    obtain ⟨hz_id, hz_not, hopc, lN1, lL1, lC1, lLO1, lR1, hC1, hT1⟩ := hat
    set label1 : ℕ → List α := fun y => if y = z then s.toList.drop q else label y
    have hlab1_eq : (fun y => if y = z then (st0.strArr i).toList.drop q else label y) =
        label1 := by funext y; rw [hw0_eq]
    rw [hlab1_eq] at hC1 hT1
    have hz0 : z ≠ 0 := fun h => hz_not (h ▸ hC0.root_mem)
    have huz : u ≠ z := fun h => hz_not (h ▸ hu)
    have hst1_fields : st1.activeStrIds = st0.activeStrIds ∧ st1.strArr = st0.strArr ∧
        st1.totalStrLen = st0.totalStrLen ∧
        st1.activeNodes = Insert.insert z st0.activeNodes := haa_f
    have hz1_mem : z ∈ st1.activeNodes := hst1_fields.2.2.2 ▸ Finset.mem_insert_self _ _
    set st2 := st1.resolveOptSlink ms.pendingLeaf z
    have hC2 : st2.CoreValidRep (occQ S i (q + 1)) (mcPending none (some z)) label1
        (fun y => if y = z then [(i, q)] else sufList y) lN1 lL1 lC1 lLO1 lR1 := by
      rw [occQ_succ]
      cases hl : ms.pendingLeaf with
      | none =>
        have hpeq : Insert.insert z (mcPending none none) = mcPending none (some z) := by
          ext y; simp
        simpa [st2, hl, hpeq] using hC1
      | some v =>
        obtain ⟨hv_act, hv0, hq0, _, hv_lab⟩ := hleaf_inv v hl
        have hvz : v ≠ z := fun h => hz_not (hst0_eq.1 ▸ h ▸ hv_act)
        have hpeq : (Insert.insert z (mcPending none (some v))).erase v =
            mcPending none (some z) := by
          ext y
          simp only [mcPending_none_some, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun ⟨hy, h⟩ => h.resolve_right hy, fun h => ⟨h ▸ hvz.symm, Or.inl h⟩⟩
        rw [← hpeq]; rw [hl] at hC1
        dsimp only [st2]; rw [hl]
        refine ConcreteSTree.setSlink_spec hC1 hv0 hz1_mem ?_
        simp only [label1, ↓reduceIte, hvz, hv_lab, List.tail_drop, show q - 1 + 1 = q by omega]
    set st3 := if q + 1 = s.size then st2.setSlink z 0 else st2
    have hC3 : st3.CoreValidRep (occQ S i (q + 1))
        (mcPending none (if q + 1 = s.size then none else some z)) label1
        (fun y => if y = z then [(i, q)] else sufList y) lN1 lL1 lC1 lLO1 lR1 := by
      dsimp only [st3]; split_ifs with hlast
      · have he : (mcPending none (some z)).erase z = mcPending none none := by ext y; simp
        rw [← he]
        refine ConcreteSTree.setSlink_spec hC2 hz0 hC2.root_mem ?_
        exact tail_eq_label_root_of_length_one hC2.label_root (by simp [label1]; omega)
      · exact hC2
    have hT3 : st3.ComTrieValid S label1 := by
      dsimp only [st3]; split_ifs
      · exact comTrieValid_setSlink (comTrieValid_resolveOptSlink hT1 _ _) _ _
      · exact comTrieValid_resolveOptSlink hT1 _ _
    have hst3_act : st3.activeNodes = Insert.insert z st0.activeNodes := by
      have h2 : st2.activeNodes = st1.activeNodes := by
        dsimp only [st2]; cases ms.pendingLeaf <;> rfl
      have h3 : st3.activeNodes = st2.activeNodes := by dsimp only [st3]; split_ifs <;> rfl
      rw [h3, h2, hst1_fields.2.2.2]
    have hst3_str : st3.strArr = st0.strArr := by
      have h2 : st2.strArr = st1.strArr := by dsimp only [st2]; cases ms.pendingLeaf <;> rfl
      have h3 : st3.strArr = st2.strArr := by dsimp only [st3]; split_ifs <;> rfl
      rw [h3, h2, hst1_fields.2.1]
    have hu3 : u ∈ st3.activeNodes := hst3_act ▸ Finset.mem_insert_of_mem hu
    have hu_not3 : u ∉ mcPending none (if q + 1 = s.size then none else some z) := by
      split_ifs <;> simp [huz]
    obtain ⟨hnanc_mem, hnanc_lab, hnanc_dep⟩ := nextAnchor_spec hC3 hu3 hu_not3
    have hu_dep3 : st3.depth u = st0.depth u := by
      rw [hC3.depth_eq u hu3, hC0.depth_eq u hu]; simp [label1, huz]
    have hlab1_u : label1 u = label u := by simp [label1, huz]
    have hu_len_lt : st0.depth u < s.size - q := by
      have := hua_pre.length_le; rw [hC0.depth_eq u hu]; simp at this; omega
    have hnext_pre : label1 (st3.nextAnchor u) <+:
        (s.toList.drop (q + 1)).take (st3.depth (st3.nextAnchor u)) := by
      rw [hnanc_lab, hlab1_u]
      have h1 := isPrefix_tail ((List.prefix_append _ _).trans hua_pre)
      rw [List.tail_drop] at h1
      have hlen : (label u).tail.length = st3.depth (st3.nextAnchor u) := by
        rw [hC3.depth_eq _ hnanc_mem, hnanc_lab, hlab1_u]
      exact List.prefix_of_prefix_length_le h1 (List.take_prefix _ _)
        (by rw [hlen, List.length_take, List.length_drop, Array.length_toList]; omega)
    have hnext_sub : OccSubstr st3.strArr (occQ S i (q + 1))
        ((s.toList.drop (q + 1)).take (st3.depth (st3.nextAnchor u))) := by
      have hEq : (s.toList.drop (q + 1)).take (st3.depth (st3.nextAnchor u)) =
          label1 (st3.nextAnchor u) := by
        refine (List.IsPrefix.eq_of_length hnext_pre ?_).symm
        rw [← hC3.depth_eq _ hnanc_mem, List.length_take, List.length_drop, Array.length_toList]
        omega
      rw [hEq]; exact (hC3.label_mem _ hnanc_mem).occSubstr
    refine ⟨{
      q_le := by omega
      activeStrIds_eq := by
        have : st3.activeStrIds = st1.activeStrIds := by
          dsimp only [st3, st2]; split_ifs <;> cases ms.pendingLeaf <;> rfl
        rw [this, hst1_fields.1, hst0_eq.2.2.2.1, hids]
      strArr_eq := fun j => by rw [hst3_str, hst0_eq.2.2.1]; exact hstr j
      totalStrLen_eq := by
        have : st3.totalStrLen = st1.totalStrLen := by
          dsimp only [st3, st2]; split_ifs <;> cases ms.pendingLeaf <;> rfl
        rw [this, hst1_fields.2.2.1, hst0_eq.2.2.2.2, htot]
      exists_rep := ⟨label1, _, lN1, lL1, lC1, lLO1, lR1, hC3, hT3, hnanc_mem, le_refl _,
        by dsimp only; omega, hnext_pre, hnext_sub, fun _ => Or.inl rfl, fun _ h => by simp at h,
        fun v hv => by
          dsimp only at hv ⊢
          by_cases hlast : q + 1 = s.size
          · simp [hlast] at hv
          · simp only [hlast, ↓reduceIte, Option.some.injEq] at hv; subst v
            exact ⟨hst3_act ▸ Finset.mem_insert_self _ _, hz0, by omega, by omega,
              by simp [label1]⟩
        , fun _ => by
          dsimp only; split_ifs with hq0
          · exact ⟨hst3_act ▸ Finset.mem_insert_self _ _, by simp [label1, hq0]⟩
          · obtain ⟨hfm, hfl⟩ := hfull_inv (by omega)
            have hfz : ms.fullStrNode ≠ z := fun h => hz_not (hst0_eq.1 ▸ h ▸ hfm)
            exact ⟨hst3_act ▸ Finset.mem_insert_of_mem (hst0_eq.1 ▸ hfm),
              by simp [label1, hfz, hfl]⟩⟩
    }, by omega, by omega, ?_⟩
    have hmul : (hops + 1) * B + (matched + 1) * B + B ≤ (hops + matched + 3) * B := by
      rw [← Nat.add_mul, ← Nat.succ_mul]; exact Nat.mul_le_mul_right B (by omega)
    change fcost ≤ (hops + 1) * B at hfc; change scost ≤ (matched + 1) * B at hsc
    omega
  | onEdgeEnd u c a ch =>
    dsimp only
    obtain ⟨hu, hlk, hup, hpc, hpu, hp_ne_c, hch_ext, hdu_ge, hdm, hsc⟩ := hsscan
    have hsp := ConcreteSTree.splitEdgeMark_spec hC0 hT0 hstr0_S hsub_S hu hlk hp_not hp_bd0
      (hw0_eq.symm ▸ hup) (hw0_eq.symm ▸ hpc) (hw0_eq.symm ▸ hpu) (hw0_eq.symm ▸ hp_ne_c)
      (hw0_eq.symm ▸ hch_ext)
    dsimp only at hsp
    have hlen_eq : ((st0.strArr i).toList.drop q).length = s.size - q := by
      rw [hw0_eq, hw_len]
    rw [hlen_eq] at hsp
    have hsm_f := st0.splitEdgeMark_fields u c a ch (s.size - q) (i, q)
    rcases hsm : st0.splitEdgeMark u c a ch (s.size - q) (i, q) with ⟨st1, wNode, opCost⟩
    rw [hsm] at hsp hsm_f; dsimp only at hsp hsm_f ⊢
    obtain ⟨hw_id, hw_not, hopc, lN1, lL1, lC1, lLO1, lR1, hC1, hT1⟩ := hsp
    set label1 : ℕ → List α := fun y => if y = wNode then s.toList.drop q else label y
    have hlab1_eq : (fun y => if y = wNode then (st0.strArr i).toList.drop q else label y) =
        label1 := by funext y; rw [hw0_eq]
    rw [hlab1_eq] at hC1 hT1
    have hw0 : wNode ≠ 0 := fun h => hw_not (h ▸ hC0.root_mem)
    have huw : u ≠ wNode := fun h => hw_not (h ▸ hu)
    have hst1_fields : st1.activeStrIds = st0.activeStrIds ∧ st1.strArr = st0.strArr ∧
        st1.totalStrLen = st0.totalStrLen ∧
        st1.activeNodes = Insert.insert wNode st0.activeNodes := hsm_f
    have hw1_mem : wNode ∈ st1.activeNodes := hst1_fields.2.2.2 ▸ Finset.mem_insert_self _ _
    set st2 := st1.resolveOptSlink ms.pendingLeaf wNode
    have hC2 : st2.CoreValidRep (occQ S i (q + 1)) (mcPending none (some wNode)) label1
        (fun y => if y = wNode then [(i, q)] else sufList y) lN1 lL1 lC1 lLO1 lR1 := by
      rw [occQ_succ]
      cases hl : ms.pendingLeaf with
      | none =>
        have hpeq : Insert.insert wNode (mcPending none none) = mcPending none (some wNode) := by
          ext y; simp
        simpa [st2, hl, hpeq] using hC1
      | some v =>
        obtain ⟨hv_act, hv0, hq0, _, hv_lab⟩ := hleaf_inv v hl
        have hvw : v ≠ wNode := fun h => hw_not (hst0_eq.1 ▸ h ▸ hv_act)
        have hpeq : (Insert.insert wNode (mcPending none (some v))).erase v =
            mcPending none (some wNode) := by
          ext y
          simp only [mcPending_none_some, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun ⟨hy, h⟩ => h.resolve_right hy, fun h => ⟨h ▸ hvw.symm, Or.inl h⟩⟩
        rw [← hpeq]; rw [hl] at hC1
        dsimp only [st2]; rw [hl]
        refine ConcreteSTree.setSlink_spec hC1 hv0 hw1_mem ?_
        simp only [label1, ↓reduceIte, hvw, hv_lab, List.tail_drop, show q - 1 + 1 = q by omega]
    set st3 := if q + 1 = s.size then st2.setSlink wNode 0 else st2
    have hC3 : st3.CoreValidRep (occQ S i (q + 1))
        (mcPending none (if q + 1 = s.size then none else some wNode)) label1
        (fun y => if y = wNode then [(i, q)] else sufList y) lN1 lL1 lC1 lLO1 lR1 := by
      dsimp only [st3]; split_ifs with hlast
      · have he : (mcPending none (some wNode)).erase wNode = mcPending none none := by ext y; simp
        rw [← he]
        refine ConcreteSTree.setSlink_spec hC2 hw0 hC2.root_mem ?_
        exact tail_eq_label_root_of_length_one hC2.label_root (by simp [label1]; omega)
      · exact hC2
    have hT3 : st3.ComTrieValid S label1 := by
      dsimp only [st3]; split_ifs
      · exact comTrieValid_setSlink (comTrieValid_resolveOptSlink hT1 _ _) _ _
      · exact comTrieValid_resolveOptSlink hT1 _ _
    have hst3_act : st3.activeNodes = Insert.insert wNode st0.activeNodes := by
      have h2 : st2.activeNodes = st1.activeNodes := by
        dsimp only [st2]; cases ms.pendingLeaf <;> rfl
      have h3 : st3.activeNodes = st2.activeNodes := by dsimp only [st3]; split_ifs <;> rfl
      rw [h3, h2, hst1_fields.2.2.2]
    have hst3_str : st3.strArr = st0.strArr := by
      have h2 : st2.strArr = st1.strArr := by dsimp only [st2]; cases ms.pendingLeaf <;> rfl
      have h3 : st3.strArr = st2.strArr := by dsimp only [st3]; split_ifs <;> rfl
      rw [h3, h2, hst1_fields.2.1]
    have hu3 : u ∈ st3.activeNodes := hst3_act ▸ Finset.mem_insert_of_mem hu
    have hu_not3 : u ∉ mcPending none (if q + 1 = s.size then none else some wNode) := by
      split_ifs <;> simp [huw]
    obtain ⟨hnanc_mem, hnanc_lab, hnanc_dep⟩ := nextAnchor_spec hC3 hu3 hu_not3
    have hu_dep3 : st3.depth u = st0.depth u := by
      rw [hC3.depth_eq u hu3, hC0.depth_eq u hu]; simp [label1, huw]
    have hlab1_u : label1 u = label u := by simp [label1, huw]
    have hdu_lt : st0.depth u < s.size - q := by
      have := lt_of_le_of_ne hup.length_le fun h => hpu (hup.eq_of_length h).symm
      rw [hC0.depth_eq u hu]; omega
    have hnext_pre : label1 (st3.nextAnchor u) <+:
        (s.toList.drop (q + 1)).take (s.size - q - 1) := by
      rw [hnanc_lab, hlab1_u]
      have h1 := isPrefix_tail hup
      rw [List.tail_drop] at h1
      rwa [List.take_of_length_le (by simp; omega)]
    have hnext_sub : OccSubstr st3.strArr (occQ S i (q + 1))
        ((s.toList.drop (q + 1)).take (s.size - q - 1)) := by
      rw [hst3_str, hst0_eq.2.2.1, List.take_of_length_le (by simp; omega)]
      have h1 := occSubstr_tail_occQ_succ hstr_S
        ((hC.label_mem c (hst0_eq.1 ▸ ((hC0.edges_spec u hu a c).mp hlk).1)).occSubstr.of_prefix
          hpc)
      simpa [List.tail_drop] using h1
    refine ⟨{
      q_le := by omega
      activeStrIds_eq := by
        have : st3.activeStrIds = st1.activeStrIds := by
          dsimp only [st3, st2]; split_ifs <;> cases ms.pendingLeaf <;> rfl
        rw [this, hst1_fields.1, hst0_eq.2.2.2.1, hids]
      strArr_eq := fun j => by rw [hst3_str, hst0_eq.2.2.1]; exact hstr j
      totalStrLen_eq := by
        have : st3.totalStrLen = st1.totalStrLen := by
          dsimp only [st3, st2]; split_ifs <;> cases ms.pendingLeaf <;> rfl
        rw [this, hst1_fields.2.2.1, hst0_eq.2.2.2.2, htot]
      exists_rep := ⟨label1, _, lN1, lL1, lC1, lLO1, lR1, hC3, hT3, hnanc_mem,
        by dsimp only; omega, by dsimp only; omega, hnext_pre, hnext_sub,
        fun _ => Or.inr (by dsimp only; omega),
        fun _ h => by simp at h,
        fun v hv => by
          dsimp only at hv ⊢
          by_cases hlast : q + 1 = s.size
          · simp [hlast] at hv
          · simp only [hlast, ↓reduceIte, Option.some.injEq] at hv; subst v
            exact ⟨hst3_act ▸ Finset.mem_insert_self _ _, hw0, by omega, by omega,
              by simp [label1]⟩
        , fun _ => by
          dsimp only; split_ifs with hq0
          · exact ⟨hst3_act ▸ Finset.mem_insert_self _ _, by simp [label1, hq0]⟩
          · obtain ⟨hfm, hfl⟩ := hfull_inv (by omega)
            have hfw : ms.fullStrNode ≠ wNode := fun h => hw_not (hst0_eq.1 ▸ h ▸ hfm)
            exact ⟨hst3_act ▸ Finset.mem_insert_of_mem (hst0_eq.1 ▸ hfm),
              by simp [label1, hfw, hfl]⟩⟩
    }, by omega, by omega, ?_⟩
    have hmul : (hops + 1) * B + (matched + 1) * B + B ≤ (hops + matched + 3) * B := by
      rw [← Nat.add_mul, ← Nat.succ_mul]; exact Nat.mul_le_mul_right B (by omega)
    change fcost ≤ (hops + 1) * B at hfc; change scost ≤ (matched + 1) * B at hsc
    omega
  | onEdgeBranch u c a ch nc d => exact absurd rfl (hnb u c a ch nc d)

private theorem mcCreightStep_atNode_branch_spec [Fintype α] {S : ActiveSet α} {i : ℕ}
    {s : Array α} {hcan : S.CanInsert i s.toList} {q : ℕ} {ms : McCreightState α}
    (hinv : McCreightInv S i s hcan q ms) (hq : q < s.size)
    {x0 hops fcost u c d matched scost : ℕ} {a ch nc : α}
    (hfs : ms.st.fastScan s q ms.targetDepth (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor =
      (.atNode x0, hops, fcost))
    (hss : (ms.st.resolveOptSlink ms.pendingHead x0).slowScan s q
      (s.size - (q + (ms.st.resolveOptSlink ms.pendingHead x0).depth x0) + 1) x0 =
      (.onEdgeBranch u c a ch nc d, matched, scost)) :
    let (ms', hops', matched', cost) := mcCreightStep ms i s q
    let B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
    McCreightInv S i s hcan (q + 1) ms' ∧
    ms.st.depth ms.anchor + hops' ≤ ms'.st.depth ms'.anchor + 1 ∧
    ms.targetDepth + matched' ≤ ms'.targetDepth + 1 ∧
    cost ≤ (hops' + matched' + 3) * B + 12 := by
  set B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
  obtain ⟨_, hids, hstr, htot, label, sufList, lN, lL, lC, lLO, lR,
    hC, hT, hanc, hanc_le, htd_le, hanc_pre, htd_sub, hnone_inv, hhead_inv, hleaf_inv,
    hfull_inv⟩ := hinv
  obtain ⟨hstr_S, hstr_i, hsize_i, hp_bd, hsub_S, hp_not, hw_eq, hw_len⟩ := mcInv_strProps hstr hq
  rw [mcCreightStep_of_atNode hfs]; dsimp only
  obtain ⟨hx0, hx0_lab, hdh, hfc, hdx0⟩ :=
    mcInv_fastScan_atNode hC hq hanc htd_le hanc_pre htd_sub hfs
  set st0 := ms.st.resolveOptSlink ms.pendingHead x0
  have hC0 : st0.CoreValidRep (occQ S i q) (mcPending none ms.pendingLeaf)
      label sufList lN lL lC lLO lR := by
    refine resolveOptSlink_head hC hx0 fun w hw => ?_
    obtain ⟨_, hw0, hq0, _, _, hw_lab, _⟩ := hhead_inv w hw
    refine ⟨hw0, ?_, fun v hv hEq => ?_⟩
    · rw [hx0_lab, hw_lab]; exact (tail_take_succ_drop_pred hq0).symm
    · obtain ⟨_, _, _, _, hv_lab⟩ := hleaf_inv v hv
      have h1 := congrArg List.length (hEq ▸ hw_lab)
      have h2 := congrArg List.length hv_lab
      simp only [List.length_take, List.length_drop, Array.length_toList] at h1 h2; omega
  have hT0 : st0.ComTrieValid S label := comTrieValid_resolveOptSlink hT _ _
  have hst0_eq : st0.activeNodes = ms.st.activeNodes ∧ st0.depth = ms.st.depth ∧
      st0.strArr = ms.st.strArr ∧ st0.activeStrIds = ms.st.activeStrIds ∧
      st0.totalStrLen = ms.st.totalStrLen := by
    dsimp only [st0]; cases ms.pendingHead <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hdx0_0 : st0.depth x0 = ms.st.depth x0 := by rw [hst0_eq.2.1]
  have hx0_0 : x0 ∈ st0.activeNodes := hst0_eq.1 ▸ hx0
  have hx0_pre : label x0 <+: s.toList.drop q := hx0_lab ▸ List.take_prefix _ _
  have hsscan := ConcreteSTree.slowScan_spec hC0 (by omega) (s := s) (q := q)
    (s.size - (q + st0.depth x0) + 1) x0 hx0_0 hx0_pre (le_refl _)
  dsimp only at hsscan ⊢
  rw [hss] at hsscan ⊢; dsimp only at hsscan ⊢
  have hstr0_S : ∀ j ∈ S.ids, (st0.strArr j).toList = S.strOf j := by
    rw [hst0_eq.2.2.1]; exact hstr_S
  have hw0_eq : (st0.strArr i).toList.drop q = s.toList.drop q := by
    rw [hst0_eq.2.2.1, hw_eq]
  have hp_bd0 : q < (st0.strArr i).size := by rw [hst0_eq.2.2.1]; exact hp_bd
  obtain ⟨hu, hlk, hne_ch, hdu_lt, hdc_gt, hup, hpc, hch_ext, hnc_ext,
    hdu_ge, hdm, hsc⟩ := hsscan
  have hsp := ConcreteSTree.splitEdgeAttach_spec hC0 hT0 hstr0_S hsub_S hu hlk hp_not hp_bd0
    hne_ch hdu_lt hdc_gt (hw0_eq.symm ▸ hup) (hw0_eq.symm ▸ hpc)
    (hw0_eq.symm ▸ hch_ext) (hw0_eq.symm ▸ hnc_ext)
  dsimp only at hsp
  have hlen_eq : ((st0.strArr i).toList.drop q).length = s.size - q := by
    rw [hw0_eq, hw_len]
  rw [hlen_eq] at hsp
  rcases hsa : st0.splitEdgeAttach u c a ch nc d (s.size - q) (i, q) with
    ⟨st1, wNode, z, opCost⟩
  rw [hsa] at hsp; dsimp only at hsp ⊢
  obtain ⟨hw_id, hz_id, hw_not, hz_not, hopc, lN1, lL1, lC1, lLO1, lR1, hC1, hT1⟩ := hsp
  set pStr := (s.toList.drop q).take d
  set label1 : ℕ → List α :=
    fun y => if y = z then s.toList.drop q else if y = wNode then pStr else label y
  have hlab1_eq : (fun y => if y = z then (st0.strArr i).toList.drop q
      else if y = wNode then ((st0.strArr i).toList.drop q).take d
      else label y) = label1 := by funext y; simp only [hw0_eq, label1, pStr]
  rw [hlab1_eq] at hC1 hT1
  have hzw : z ≠ wNode := by omega
  have hw0 : wNode ≠ 0 := fun h => hw_not (h ▸ hC0.root_mem)
  have hz0 : z ≠ 0 := fun h => hz_not (h ▸ hC0.root_mem)
  have huw : u ≠ wNode := fun h => hw_not (h ▸ hu)
  have huz : u ≠ z := fun h => hz_not (h ▸ hu)
  have hd_lt_rem : d < s.size - q := by
    have h1 := hnc_ext.length_le
    simp only [pStr, List.length_append, List.length_singleton, List.length_take,
      List.length_drop, Array.length_toList] at h1
    omega
  have hp_len : pStr.length = d := by
    simp only [pStr, List.length_take, List.length_drop, Array.length_toList]; omega
  have hnot_last : q + 1 ≠ s.size := by omega
  have hst1_fields : st1.activeStrIds = st0.activeStrIds ∧ st1.strArr = st0.strArr ∧
      st1.totalStrLen = st0.totalStrLen ∧
      st1.activeNodes = Insert.insert z (Insert.insert wNode st0.activeNodes) := by
    have hsf := st0.splitEdgeAttach_fields u c a ch nc d (s.size - q) (i, q)
    rw [hsa] at hsf
    exact hsf
  have hz1_mem : z ∈ st1.activeNodes := hst1_fields.2.2.2 ▸ Finset.mem_insert_self _ _
  set st2 := st1.resolveOptSlink ms.pendingLeaf z
  have hC2 : st2.CoreValidRep (occQ S i (q + 1)) (mcPending (some wNode) (some z)) label1
      (fun y => if y = z then [(i, q)] else if y = wNode then [] else sufList y)
      lN1 lL1 lC1 lLO1 lR1 := by
    rw [occQ_succ]
    cases hl : ms.pendingLeaf with
    | none =>
      have hpeq : Insert.insert z (Insert.insert wNode (mcPending none none)) =
          mcPending (some wNode) (some z) := by
        ext y; simp; tauto
      rw [← hpeq]; simpa [st2, hl] using hC1
    | some v =>
      obtain ⟨hv_act, hv0, hq0, _, hv_lab⟩ := hleaf_inv v hl
      have hvz : v ≠ z := fun h => hz_not (hst0_eq.1 ▸ h ▸ hv_act)
      have hvw : v ≠ wNode := fun h => hw_not (hst0_eq.1 ▸ h ▸ hv_act)
      have hpeq : (Insert.insert z (Insert.insert wNode (mcPending none (some v)))).erase v =
          mcPending (some wNode) (some z) := by
        ext y
        simp only [mem_mcPending_iff, Finset.mem_erase, Finset.mem_insert,
          Option.some.injEq, reduceCtorEq, false_or]
        constructor
        · rintro ⟨hy, rfl | rfl | h1⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd h1.symm hy
        · rintro (h1 | h2)
          · subst h1; exact ⟨hvw.symm, Or.inr (Or.inl rfl)⟩
          · subst h2; exact ⟨hvz.symm, Or.inl rfl⟩
      rw [← hpeq]; rw [hl] at hC1
      dsimp only [st2]; rw [hl, ConcreteSTree.resolveOptSlink_some]
      refine ConcreteSTree.setSlink_spec hC1 hv0 hz1_mem ?_
      simp only [label1, ↓reduceIte, hvz, hvw, hv_lab, List.tail_drop,
        show q - 1 + 1 = q by omega]
  set st3 := if d = 1 then st2.setSlink wNode 0 else st2
  have hC3 : st3.CoreValidRep (occQ S i (q + 1))
      (mcPending (if d = 1 then none else some wNode) (some z)) label1
      (fun y => if y = z then [(i, q)] else if y = wNode then [] else sufList y)
      lN1 lL1 lC1 lLO1 lR1 := by
    dsimp only [st3]; split_ifs with h1
    · have hpeq : (mcPending (some wNode) (some z)).erase wNode = mcPending none (some z) := by
        ext y; simp only [mem_mcPending_iff, Finset.mem_erase,
          Option.some.injEq, reduceCtorEq, false_or]
        exact ⟨fun ⟨hy, h⟩ => h.resolve_left (Ne.symm hy),
          fun h => ⟨h ▸ hzw, Or.inr h⟩⟩
      rw [← hpeq]
      refine ConcreteSTree.setSlink_spec hC2 hw0 hC2.root_mem ?_
      exact tail_eq_label_root_of_length_one hC2.label_root
        (by simp [label1, hzw.symm, hp_len, h1])
    · exact hC2
  set st4 := if q + 1 = s.size then st3.setSlink z 0 else st3
  have hst4_eq : st4 = st3 := by simp [st4, hnot_last]
  have hC4 : st4.CoreValidRep (occQ S i (q + 1))
      (mcPending (if d = 1 then none else some wNode)
        (if q + 1 = s.size then none else some z)) label1
      (fun y => if y = z then [(i, q)] else if y = wNode then [] else sufList y)
      lN1 lL1 lC1 lLO1 lR1 := by
    simpa [hst4_eq, hnot_last] using hC3
  have hT4 : st4.ComTrieValid S label1 := by
    rw [hst4_eq]; dsimp only [st3]; split_ifs
    · exact comTrieValid_setSlink (comTrieValid_resolveOptSlink hT1 _ _) _ _
    · exact comTrieValid_resolveOptSlink hT1 _ _
  have hst4_act : st4.activeNodes = Insert.insert z (Insert.insert wNode st0.activeNodes) := by
    have h2 : st2.activeNodes = st1.activeNodes := by
      dsimp only [st2]; cases ms.pendingLeaf <;> rfl
    have h3 : st3.activeNodes = st2.activeNodes := by dsimp only [st3]; split_ifs <;> rfl
    rw [hst4_eq, h3, h2, hst1_fields.2.2.2]
  have hst4_str : st4.strArr = st0.strArr := by
    have h2 : st2.strArr = st1.strArr := by dsimp only [st2]; cases ms.pendingLeaf <;> rfl
    have h3 : st3.strArr = st2.strArr := by dsimp only [st3]; split_ifs <;> rfl
    rw [hst4_eq, h3, h2, hst1_fields.2.1]
  have hu4 : u ∈ st4.activeNodes :=
    hst4_act ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  have hu_not4 : u ∉ mcPending (if d = 1 then none else some wNode)
      (if q + 1 = s.size then none else some z) := by
    split_ifs <;> simp [huw, huz]
  obtain ⟨hnanc_mem, hnanc_lab, hnanc_dep⟩ := nextAnchor_spec hC4 hu4 hu_not4
  have hu_dep4 : st4.depth u = st0.depth u := by
    rw [hC4.depth_eq u hu4, hC0.depth_eq u hu]; simp [label1, huz, huw]
  have hlab1_u : label1 u = label u := by simp [label1, huz, huw]
  set nextAnc := if d = 1 then 0 else st4.nextAnchor u
  have hna_mem : nextAnc ∈ st4.activeNodes := by
    dsimp only [nextAnc]; split_ifs
    · exact hC4.root_mem
    · exact hnanc_mem
  have hna_dep : st4.depth nextAnc = if d = 1 then 0 else st0.depth u - 1 := by
    dsimp only [nextAnc]; split_ifs
    · simp [hC4.depth_eq 0 hC4.root_mem, hC4.label_root]
    · omega
  have hna_pre : label1 nextAnc <+: (s.toList.drop (q + 1)).take (d - 1) := by
    dsimp only [nextAnc]; split_ifs with h1
    · simp [hC4.label_root]
    · rw [hnanc_lab, hlab1_u, ← take_drop_tail (by omega)]
      exact isPrefix_tail hup
  have hnext_sub : OccSubstr st4.strArr (occQ S i (q + 1))
      ((s.toList.drop (q + 1)).take (d - 1)) := by
    rw [hst4_str, hst0_eq.2.2.1, ← take_drop_tail (by omega)]
    have hc_old : c ∈ ms.st.activeNodes := hst0_eq.1 ▸ ((hC0.edges_spec u hu a c).mp hlk).1
    exact occSubstr_tail_occQ_succ hstr_S ((hC.label_mem c hc_old).occSubstr.of_prefix hpc)
  have hnc_eq_s : s[q + d]? = some nc := by
    obtain ⟨r, hr⟩ := hnc_ext
    have h1 : (s.toList.drop q)[d]? = some nc := by
      have ha := List.getElem?_append_right (l₁ := pStr) (l₂ := [nc] ++ r) (i := d) (by omega)
      simp only [hp_len, Nat.sub_self, List.cons_append, List.getElem?_cons_zero] at ha
      rw [← hr, List.append_assoc]; exact ha
    rw [List.getElem?_drop] at h1
    rw [Array.getElem?_eq_getElem (by omega)]
    rw [List.getElem?_eq_getElem (by simp; omega)] at h1
    exact h1
  refine ⟨{
    q_le := by omega
    activeStrIds_eq := by
      have : st4.activeStrIds = st1.activeStrIds := by
        rw [hst4_eq]; dsimp only [st3, st2]; split_ifs <;> cases ms.pendingLeaf <;> rfl
      rw [this, hst1_fields.1, hst0_eq.2.2.2.1, hids]
    strArr_eq := fun j => by rw [hst4_str, hst0_eq.2.2.1]; exact hstr j
    totalStrLen_eq := by
      have : st4.totalStrLen = st1.totalStrLen := by
        rw [hst4_eq]; dsimp only [st3, st2]; split_ifs <;> cases ms.pendingLeaf <;> rfl
      rw [this, hst1_fields.2.2.1, hst0_eq.2.2.2.2, htot]
    exists_rep := ⟨label1, _, lN1, lL1, lC1, lLO1, lR1, hC4, hT4, hna_mem,
      by dsimp only; rw [hna_dep, hC0.depth_eq u hu]; split_ifs <;> omega, by dsimp only; omega,
      hna_pre, hnext_sub,
      fun hnone => by
        dsimp only at hnone ⊢
        by_cases h1 : d = 1
        · left; rw [hna_dep]; simp [h1]
        · simp [h1] at hnone
      , fun w hw => by
        dsimp only at hw ⊢
        by_cases h1 : d = 1
        · simp [h1] at hw
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hw; subst w
          refine ⟨hst4_act ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hw0,
            by omega, by omega, by rw [hna_dep, hC0.depth_eq u hu]; simp [h1]; omega,
            by simp [label1, hzw.symm, pStr, show d - 1 + 1 = d by omega], ch, ?_, ?_⟩
          · have hIdx : q + 1 + (d - 1) = q + d := by omega
            rw [hIdx, hnc_eq_s]
            exact fun h => hne_ch (Option.some.inj h)
          · rw [hst4_str, hst0_eq.2.2.1]
            have hc_old : c ∈ ms.st.activeNodes :=
              hst0_eq.1 ▸ ((hC0.edges_spec u hu a c).mp hlk).1
            have h1' := occSubstr_tail_occQ_succ hstr_S
              ((hC.label_mem c hc_old).occSubstr.of_prefix hch_ext)
            have hne_p : pStr ≠ [] := by intro h; rw [h] at hp_len; simp at hp_len; omega
            have htail_app : (pStr ++ [ch]).tail =
                (s.toList.drop (q + 1)).take (d - 1) ++ [ch] := by
              rw [List.tail_append_of_ne_nil hne_p, take_drop_tail (by omega)]
            rwa [htail_app] at h1'
      , fun v hv => by
        dsimp only at hv; simp only [hnot_last, ↓reduceIte] at hv
        injection hv with hv; subst hv
        exact ⟨hst4_act ▸ Finset.mem_insert_self _ _, hz0, by omega, by omega,
          by simp [label1]⟩
      , fun _ => by
        dsimp only; split_ifs with hq0
        · exact ⟨hst4_act ▸ Finset.mem_insert_self _ _, by simp [label1, hq0]⟩
        · obtain ⟨hfm, hfl⟩ := hfull_inv (by omega)
          have hfz : ms.fullStrNode ≠ z := fun h => hz_not (hst0_eq.1 ▸ h ▸ hfm)
          have hfw : ms.fullStrNode ≠ wNode := fun h => hw_not (hst0_eq.1 ▸ h ▸ hfm)
          exact ⟨hst4_act ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (hst0_eq.1 ▸ hfm)),
            by simp [label1, hfz, hfw, hfl]⟩⟩
  }, by rw [hna_dep]; split_ifs <;> omega, by omega, ?_⟩
  have hmul : (hops + 1) * B + (matched + 1) * B + B ≤ (hops + matched + 3) * B := by
    rw [← Nat.add_mul, ← Nat.succ_mul]; exact Nat.mul_le_mul_right B (by omega)
  change fcost ≤ (hops + 1) * B at hfc; change scost ≤ (matched + 1) * B at hsc
  omega


/-- Single-step invariant preservation and exact potential inequalities
`a_q + hops ≤ a_{q+1} + 1` and `d_q + matched ≤ d_{q+1} + 1` for `mcCreightStep`. -/
theorem mcCreightStep_spec [Fintype α] {S : ActiveSet α} {i : ℕ} {s : Array α}
    {hcan : S.CanInsert i s.toList} {q : ℕ} {ms : McCreightState α}
    (hinv : McCreightInv S i s hcan q ms) (hq : q < s.size) :
    let (ms', hops, matched, cost) := mcCreightStep ms i s q
    let B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
    McCreightInv S i s hcan (q + 1) ms' ∧
    ms.st.depth ms.anchor + hops ≤ ms'.st.depth ms'.anchor + 1 ∧
    ms.targetDepth + matched ≤ ms'.targetDepth + 1 ∧
    cost ≤ (hops + matched + 3) * B + 12 := by
  rcases hfs : ms.st.fastScan s q ms.targetDepth (ms.targetDepth - ms.st.depth ms.anchor)
      ms.anchor with ⟨fres, hops, fcost⟩
  cases fres with
  | onEdge x c a ch => exact mcCreightStep_onEdge_spec hinv hq hfs
  | atNode x0 =>
    set st0 := ms.st.resolveOptSlink ms.pendingHead x0
    rcases hss : st0.slowScan s q (s.size - (q + st0.depth x0) + 1) x0 with
      ⟨sres, matched, scost⟩
    cases sres with
    | onEdgeBranch u c a ch nc d => exact mcCreightStep_atNode_branch_spec hinv hq hfs hss
    | atNodeEnd u =>
      exact mcCreightStep_atNode_noBranch_spec hinv hq hfs hss (fun _ _ _ _ _ _ h => by simp at h)
    | atNodeNew u a =>
      exact mcCreightStep_atNode_noBranch_spec hinv hq hfs hss (fun _ _ _ _ _ _ h => by simp at h)
    | onEdgeEnd u c a ch =>
      exact mcCreightStep_atNode_noBranch_spec hinv hq hfs hss (fun _ _ _ _ _ _ h => by simp at h)

/-- Execute steps `q, q + 1, …, s.size - 1` of McCreight's insertion loop, returning
`(finalState, totalHops, totalMatched, totalCost)`. -/
@[expose] def mcCreightLoop (ms : McCreightState α) (i : ℕ) (s : Array α) :
    ℕ → ℕ → McCreightState α × ℕ × ℕ × ℕ
  | 0, _ => (ms, 0, 0, 0)
  | rem + 1, q =>
    let (ms1, h1, m1, c1) := mcCreightStep ms i s q
    let (msF, hR, mR, cR) := mcCreightLoop ms1 i s rem (q + 1)
    (msF, h1 + hR, m1 + mR, c1 + cR)

theorem mcCreightLoop_spec [Fintype α] {S : ActiveSet α} {i : ℕ} {s : Array α}
    {hcan : S.CanInsert i s.toList} :
    ∀ rem q ms, q + rem = s.size → McCreightInv S i s hcan q ms →
      let (msF, totH, totM, totC) := mcCreightLoop ms i s rem q
      let B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
      McCreightInv S i s hcan s.size msF ∧
      ms.st.depth ms.anchor + totH ≤ msF.st.depth msF.anchor + rem ∧
      ms.targetDepth + totM ≤ msF.targetDepth + rem ∧
      totC ≤ (totH + totM + 3 * rem) * B + 12 * rem := by
  set B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
  intro rem
  induction rem with
  | zero =>
    intro q ms hqr hinv
    have hqeq : q = s.size := by omega
    subst hqeq
    exact ⟨hinv, by omega, by omega, by omega⟩
  | succ rem ih =>
    intro q ms hqr hinv
    simp only [mcCreightLoop]
    have hstep := mcCreightStep_spec hinv (by omega)
    rcases hst : mcCreightStep ms i s q with ⟨ms1, h1, m1, c1⟩
    rw [hst] at hstep; dsimp only at hstep ⊢
    obtain ⟨hinv1, ha1, hd1, hc1⟩ := hstep
    have hrec := ih (q + 1) ms1 (by omega) hinv1
    rcases hlp : mcCreightLoop ms1 i s rem (q + 1) with ⟨msF, hR, mR, cR⟩
    rw [hlp] at hrec; dsimp only at hrec ⊢
    obtain ⟨hinvF, haR, hdR, hcR⟩ := hrec
    refine ⟨hinvF, by omega, by omega, ?_⟩
    have hmul : (h1 + m1 + 3) * B + (hR + mR + 3 * rem) * B =
        (h1 + hR + (m1 + mR) + 3 * (rem + 1)) * B := by
      rw [← Nat.add_mul]; congr 1; omega
    change c1 ≤ (h1 + m1 + 3) * B + 12 at hc1
    omega

/-- Phase 1 of suffix-tree insertion: loads `(i, s)` and runs McCreight's online insertion loop,
returning `(st', fullStrNode, cost)`. -/
@[expose] def ConcreteSTree.streeInsertOnly (st : ConcreteSTree α) (i : ℕ) (s : List α) :
    ConcreteSTree α × ℕ × ℕ :=
  let arr := s.toArray
  let st0 := st.loadString i s
  let initMs : McCreightState α := {
    st := st0, anchor := 0, targetDepth := 0,
    pendingHead := none, pendingLeaf := none, fullStrNode := 0
  }
  let (msF, _, _, loopCost) := mcCreightLoop initMs i arr arr.size 0
  (msF.st, msF.fullStrNode, loopCost + s.length + 1)

/-- **Phase 1 soundness and worst-case `O(|s| (log σ + 1))` bound**:
after `st.streeInsertOnly i s`, `CoreValidRep (activeOcc (S.insert i s hcan)) ∅` holds,
`ComTrieValid S` is preserved, `label fullStrNode = s`, and the total cost is at most
`20 * s.length * (Nat.log 2 σ + 1) + 33 * s.length + 1`. -/
theorem ConcreteSTree.streeInsertOnly_spec [Fintype α] {S : ActiveSet α} {st : ConcreteSTree α}
    (hV : st.Valid S) {i : ℕ} {s : List α} (hcan : S.CanInsert i s) :
    let (st', fullNode, cost) := st.streeInsertOnly i s
    st'.activeStrIds = (S.insert i s hcan).ids ∧
    (∀ j, (st'.strArr j).toList = (S.insert i s hcan).strOf j) ∧
    st'.totalStrLen = (S.insert i s hcan).totalLen ∧
    cost ≤ 20 * s.length * (Nat.log 2 (Fintype.card α) + 1) + 33 * s.length + 1 ∧
    ∃ label sufList lN lL lC lLO lR,
      st'.CoreValidRep (activeOcc (S.insert i s hcan)) ∅ label sufList lN lL lC lLO lR ∧
      st'.ComTrieValid S label ∧
      fullNode ∈ st'.activeNodes ∧ label fullNode = s := by
  obtain ⟨hids, hstr, htot, label, sufList, lN, lL, lC, lLO, lR, hC, hT⟩ := hV
  set arr := s.toArray
  have hcan_arr : S.CanInsert i arr.toList := by simpa [arr] using hcan
  have hload := ConcreteSTree.loadString_spec hstr hC hT hcan
  dsimp only at hload
  obtain ⟨hC0, hT0, hstr0⟩ := hload
  set initMs : McCreightState α := {
    st := st.loadString i s, anchor := 0, targetDepth := 0,
    pendingHead := none, pendingLeaf := none, fullStrNode := 0
  }
  have hinit : McCreightInv S i arr hcan_arr 0 initMs := {
    q_le := Nat.zero_le _
    activeStrIds_eq := by simp [initMs, hids]
    strArr_eq := fun j => by simpa [initMs, arr] using hstr0 j
    totalStrLen_eq := by simp [initMs, htot, arr]
    exists_rep := ⟨label, sufList, lN, lL, lC, lLO, lR,
      by simpa [initMs, occQ_zero] using hC0, hT0, hC0.root_mem,
      by simp [initMs, hC.depth_eq 0 hC.root_mem, hC.label_root], Nat.zero_le _,
      by simp [initMs, hC0.label_root], Or.inl rfl,
      fun _ => Or.inl (by simp [initMs, hC.depth_eq 0 hC.root_mem, hC.label_root]),
      fun _ h => by simp [initMs] at h, fun _ h => by simp [initMs] at h, fun h => by omega⟩
  }
  have hloop := mcCreightLoop_spec (hcan := hcan_arr) arr.size 0 initMs (by omega) hinit
  dsimp only [ConcreteSTree.streeInsertOnly]
  rcases hlp : mcCreightLoop initMs i arr arr.size 0 with ⟨msF, totH, totM, totC⟩
  rw [hlp] at hloop; dsimp only at hloop ⊢
  obtain ⟨hinvF, haF, hdF, hcF⟩ := hloop
  obtain ⟨_, hidsF, hstrF, htotF, labelF, sufListF, lN', lL', lC', lLO', lR',
    hCF, hTF, hancF, hancF_le, htdF_le, _, _, _, hheadF, hleafF, hfullF⟩ := hinvF
  have htdF_zero : msF.targetDepth = 0 := by omega
  have hancF_zero : msF.st.depth msF.anchor = 0 := by omega
  have hheadF_none : msF.pendingHead = none := by
    cases hh : msF.pendingHead with
    | none => rfl
    | some w => obtain ⟨_, _, _, hlt, _⟩ := hheadF w hh; omega
  have hleafF_none : msF.pendingLeaf = none := by
    cases hl : msF.pendingLeaf with
    | none => rfl
    | some v => obtain ⟨_, _, _, hlt, _⟩ := hleafF v hl; omega
  have hpendF : mcPending msF.pendingHead msF.pendingLeaf = ∅ := by
    simp [hheadF_none, hleafF_none]
  have hoccF : occQ S i arr.size = activeOcc (S.insert i s hcan) := by
    simpa [arr] using occQ_length_eq hcan
  have hs_pos : 0 < arr.size := by
    simp only [arr, List.size_toArray]; exact List.length_pos_iff.mpr hcan.1
  obtain ⟨hfn_mem, hfn_lab⟩ := hfullF hs_pos
  rw [hpendF, hoccF] at hCF
  refine ⟨hidsF, fun j => by simpa [arr] using hstrF j,
    by rw [htotF, ActiveSet.totalLen_insert]; simp [arr], ?_,
    labelF, sufListF, lN', lL', lC', lLO', lR', hCF, hTF, hfn_mem, by simpa [arr] using hfn_lab⟩
  have htotH_le : totH ≤ s.length := by
    have : initMs.st.depth initMs.anchor = 0 := by
      simp [initMs, hC.depth_eq 0 hC.root_mem, hC.label_root]
    have hsz : arr.size = s.length := by simp [arr]
    omega
  have htotM_le : totM ≤ s.length := by
    have hsz : arr.size = s.length := by simp [arr]
    omega
  have hsz : arr.size = s.length := by simp [arr]
  have hB : (totH + totM + 3 * arr.size) * (4 * (Nat.log 2 (Fintype.card α) + 1) + 4) ≤
      (5 * s.length) * (4 * (Nat.log 2 (Fintype.card α) + 1) + 4) :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp : 5 * s.length * (4 * (Nat.log 2 (Fintype.card α) + 1) + 4) =
      20 * s.length * (Nat.log 2 (Fintype.card α) + 1) + 20 * s.length := by
    rw [Nat.mul_add]
    congr 1
    · rw [← Nat.mul_assoc, Nat.mul_comm (5 * s.length) 4, ← Nat.mul_assoc,
        Nat.mul_comm 4 5, Nat.mul_assoc]
    · rw [Nat.mul_comm, ← Nat.mul_assoc]
  omega

end McCreightLoop

end Papers.arxiv_2407_17814
