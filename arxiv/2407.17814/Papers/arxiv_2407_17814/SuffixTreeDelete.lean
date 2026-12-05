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

public import Papers.arxiv_2407_17814.SuffixTreeDeleteLeaf

/-!
# Worst-Case `O(|S_i| log σ)` Suffix-Tree Deletion (`ConcreteSTree.deleteString`)

Completes Section 6.2 (`main.tex:903–929`) of Kikuchi & Inenaga (arXiv:2407.17814) by assembling
the per-suffix deletion dispatcher `removeSufStep`, the suffix-link walk `streeDeleteLoop`, string
unloading `unloadString`, and full worst-case `O(|S_i| (log σ + 1))` string deletion
`ConcreteSTree.deleteString`.

## Main definitions

* `ConcreteSTree.removeSufStep`: single-suffix deletion step following `slink(v)`.
* `ConcreteSTree.streeDeleteLoop`: suffix-link deletion loop over all `|S_i|` suffixes of `S_i`.
* `ConcreteSTree.unloadString`: removes `S_i` from `strArr` and `activeStrIds`.
* `ConcreteSTree.deleteString`: full Phase 1 (`comTrieDelete`) + Phase 2 (`streeDeleteLoop` +
  `unloadString`) string deletion.

## Main results

* `ConcreteSTree.deleteString_spec`: `deleteString` preserves `ConcreteSTree.Valid (S.erase i)`,
  maintains `space ≤ 44 * (S.erase i).totalLen + 20`, and runs in worst-case
  `O(|S_i| (log σ + 1))` time.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section SuffixTreeDelete

variable {α : Type} [LinearOrder α]

/-! ## Single-Suffix Deletion Step `removeSufStep` & Loop `streeDeleteLoop` -/

/-- Single-suffix deletion step (`main.tex:903–929`): deletes suffix `p = (i, q)` from node `v`,
reads `nextV = (st.slink v).getD 0` BEFORE any node deletion, dispatches across Cases D1/D2
(`removeSufKeepNode`), D3 (`removeSufContractNode`), D4a (`removeSufLeafKeepParent`), and D4b
(`removeSufLeafContractParent`), and returns `(st', nextV, cost)`. -/
@[expose] def ConcreteSTree.removeSufStep (st : ConcreteSTree α) (v : ℕ) (p : ℕ × ℕ) :
    ConcreteSTree α × ℕ × ℕ :=
  let nextV := (st.slink v).getD 0
  if 2 ≤ st.sufCount v ∨ 2 ≤ (st.edges v).size then
    (st.removeSufKeepNode v p, nextV, 3)
  else if (st.edges v).size = 1 then
    let (st', c) := st.removeSufContractNode v p
    (st', nextV, c + 1)
  else
    let u := (st.parent v).getD 0
    match st.nodeChar v (st.depth u) with
    | some a =>
      let delCost := (BTree.eraseQ 2 a (st.edges u)).countQueries BTree.orderOracle
      let uEdges' := BTree.erase 2 a (st.edges u)
      if u ≠ 0 ∧ st.sufCount u = 0 ∧ uEdges'.size = 1 then
        let (st', c) := st.removeSufLeafContractParent v u uEdges' delCost p
        (st', nextV, c + 2)
      else
        let (st', c) := st.removeSufLeafKeepParent v u uEdges' delCost p
        (st', nextV, c + 2)
    | none => (st, nextV, 1)

theorem ConcreteSTree.removeSufStep_spec [Fintype α]
    {S : ActiveSet α} {i q : ℕ} (hi : i ∈ S.ids) (hq : q < (S.strOf i).length)
    {st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) (delOccQ S i q) ∅ st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid (S.erase i) label)
    (hstr : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j)
    {v : ℕ} (hv : v ∈ st.activeNodes) (hv_lab : label v = (S.strOf i).drop q) :
    let (st', nextV, cost) := st.removeSufStep v (i, q)
    let sufList' := fun x => if x = v then (sufList v).erase (i, q) else sufList x
    cost ≤ 8 * (Nat.log 2 (Fintype.card α) + 1) + 8 ∧
    (q + 1 < (S.strOf i).length →
      nextV ∈ st'.activeNodes ∧ label nextV = (S.strOf i).drop (q + 1)) ∧
    ∃ lN' lL' lC' lLO',
      st'.CoreValidRep (delOccQ S i (q + 1)) ∅ label sufList' lN' lL' lC' lLO' lR ∧
      st'.ComTrieValid (S.erase i) label ∧
      st'.strArr = st.strArr ∧ st'.activeStrIds = st.activeStrIds ∧
      st'.totalStrLen = st.totalStrLen := by
  dsimp only [ConcreteSTree.removeSufStep]
  have hp_mem : (i, q) ∈ sufList v :=
    (hC.sufList_mem v hv (i, q)).mpr ⟨mem_delOccQ_self hq, by rw [hstr i hi, hv_lab]⟩
  have hstr_S' : ∀ j ∈ (S.erase i).ids, (st.strArr j).toList = (S.erase i).strOf j := fun j hj => by
    have hje := Finset.mem_erase.mp hj
    simpa [hje.1] using hstr j hje.2
  have hsub_occ : activeOcc (S.erase i) ⊆ (delOccQ S i q).erase (i, q) := by
    rw [← delOccQ_succ]; exact activeOcc_erase_subset_delOccQ S i (q + 1)
  have hclosed : ∀ w, w ≠ [] → IsOccNode st.strArr ((delOccQ S i q).erase (i, q)) w →
      IsOccNode st.strArr ((delOccQ S i q).erase (i, q)) w.tail := by
    rw [← delOccQ_succ]
    intro w hw hwn; exact delOccQ_suffix_closed hi hstr hw hwn
  have hv0 : v ≠ 0 := fun h => by
    have hlen := congrArg List.length hv_lab
    rw [h, hC.label_root] at hlen; simp at hlen; omega
  obtain ⟨sv, hsv_mem, hsl_v, hsv_lab⟩ := hC.slink_spec v hv hv0 (by simp)
  have hnext_eq : (st.slink v).getD 0 = sv := by rw [hsl_v]; rfl
  have hsv_drop : label sv = (S.strOf i).drop (q + 1) := by
    rw [hsv_lab, hv_lab, List.tail_drop]
  have hsv_ne_v : sv ≠ v := fun h => by
    have hlen := congrArg List.length hsv_drop
    rw [h, hv_lab] at hlen; simp at hlen; omega
  have hsv_suf_pos : q + 1 < (S.strOf i).length → 0 < st.sufCount sv := by
    intro hq1
    have hmem_sv : (i, q + 1) ∈ sufList sv :=
      (hC.sufList_mem sv hsv_mem (i, q + 1)).mpr
        ⟨mem_delOccQ_iff.mpr (Or.inr ⟨rfl, by omega, hq1⟩), by rw [hstr i hi, hsv_drop]⟩
    rw [hC.sufCount_eq sv hsv_mem]
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem_sv)
  have hsc_pos : 1 ≤ st.sufCount v := by
    rw [hC.sufCount_eq v hv]; exact List.length_pos_iff.mpr (List.ne_nil_of_mem hp_mem)
  rw [hnext_eq]
  by_cases hkeep : 2 ≤ st.sufCount v ∨ 2 ≤ (st.edges v).size
  · simp only [hkeep, ↓reduceIte]
    obtain ⟨lL', lC', lLO', hC', hT', hact', _, hstr', hids', htot'⟩ :=
      ConcreteSTree.removeSufKeepNode_spec hC hT hstr_S' hsub_occ hv hp_mem hkeep
    rw [← delOccQ_succ] at hC'
    exact ⟨by omega, fun _ => ⟨hact' ▸ hsv_mem, hsv_drop⟩,
      lN, lL', lC', lLO', hC', hT', hstr', hids', htot'⟩
  · simp only [hkeep, ↓reduceIte]
    have hsc1 : st.sufCount v = 1 := by omega
    by_cases hdeg1 : (st.edges v).size = 1
    · simp only [hdeg1, ↓reduceIte]
      have hcon := ConcreteSTree.removeSufContractNode_spec hC hT hstr_S' hsub_occ hclosed
        hv hv0 hp_mem hsc1 hdeg1
      rcases hrc : st.removeSufContractNode v (i, q) with ⟨st', c⟩
      rw [hrc] at hcon; dsimp only at hcon ⊢
      obtain ⟨hc, lN', lL', lC', lLO', hC', hT', hact', _, hstr', hids', htot'⟩ := hcon
      rw [← delOccQ_succ] at hC'
      exact ⟨by omega, fun _ => ⟨hact' ▸ Finset.mem_erase.mpr ⟨hsv_ne_v, hsv_mem⟩, hsv_drop⟩,
        lN', lL', lC', lLO', hC', hT', hstr', hids', htot'⟩
    · simp only [hdeg1, ↓reduceIte]
      have hdeg0 : (st.edges v).size = 0 := by omega
      obtain ⟨u, hu_mem, a_old, hpar_v, hlk_uv⟩ := hC.parent_spec v hv hv0
      obtain ⟨_, huv_ext, _⟩ := (hC.edges_spec u hu_mem a_old v).mp hlk_uv
      have huv_pre : label u <+: label v := (List.prefix_append _ _).trans huv_ext
      have huv_ne : u ≠ v := fun h => by
        have := huv_ext.length_le; rw [h] at this; simp at this
      obtain ⟨a, hnc_u, huv_ext'⟩ := nodeChar_prefix_ext hC hu_mem hv huv_pre huv_ne
      have ha_eq : a = a_old := by
        obtain ⟨r₁, hr₁⟩ := huv_ext'; obtain ⟨r₂, hr₂⟩ := huv_ext
        have hget : (label u ++ [a] ++ r₁)[(label u).length]? =
            (label u ++ [a_old] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
        simpa [List.append_assoc] using hget
      subst a_old
      simp only [hpar_v, Option.getD_some, hnc_u]
      have hdelCost := btree_eraseQ_cost_le (hC.edges_wf u hu_mem) a
      by_cases hcon_u : u ≠ 0 ∧ st.sufCount u = 0 ∧ (BTree.erase 2 a (st.edges u)).size = 1
      · simp only [hcon_u.1, hcon_u.2.1, hcon_u.2.2, ne_eq, not_false_eq_true, and_self,
          ↓reduceIte]
        have hspec := ConcreteSTree.removeSufLeafContractParent_spec
          (delCost := (BTree.eraseQ 2 a (st.edges u)).countQueries BTree.orderOracle)
          hC hT hstr_S' hsub_occ hclosed hv hv0 hu_mem hcon_u.1 hp_mem hsc1 hdeg0 hlk_uv
          hcon_u.2.1 hcon_u.2.2
        rcases hrc : st.removeSufLeafContractParent v u (BTree.erase 2 a (st.edges u))
            ((BTree.eraseQ 2 a (st.edges u)).countQueries BTree.orderOracle) (i, q) with ⟨st', c⟩
        rw [hrc] at hspec; dsimp only at hspec ⊢
        obtain ⟨hc, lN', lL', lC', lLO', hC', hT', hact', _, hstr', hids', htot'⟩ := hspec
        rw [← delOccQ_succ] at hC'
        refine ⟨by omega, fun hq1 => ?_, lN', lL', lC', lLO', hC', hT', hstr', hids', htot'⟩
        have hsv_ne_u : sv ≠ u := fun h => by
          have hpos := hsv_suf_pos hq1; rw [h, hcon_u.2.1] at hpos; omega
        exact ⟨hact' ▸ Finset.mem_erase.mpr ⟨hsv_ne_u, Finset.mem_erase.mpr ⟨hsv_ne_v, hsv_mem⟩⟩,
          hsv_drop⟩
      · simp only [hcon_u, ↓reduceIte]
        obtain ⟨_, _, _, hu_deg2⟩ := leaf_delete_occ_char hC hv hu_mem hp_mem hsc1 hdeg0 hlk_uv
        have hu_keep : u = 0 ∨ 0 < st.sufCount u ∨ 2 ≤ (BTree.erase 2 a (st.edges u)).size := by
          by_cases hu0 : u = 0
          · exact Or.inl hu0
          · by_cases hscu : st.sufCount u = 0
            · right; right
              have hsz2 := hu_deg2 hu0 hscu
              have hsz_er := BTree.size_erase (hC.edges_wf u hu_mem) a
              rw [hlk_uv] at hsz_er; simp only [Option.isSome_some, ↓reduceIte] at hsz_er
              have hne1 : (BTree.erase 2 a (st.edges u)).size ≠ 1 := fun h => hcon_u ⟨hu0, hscu, h⟩
              omega
            · exact Or.inr (Or.inl (by omega))
        have hspec := ConcreteSTree.removeSufLeafKeepParent_spec
          (delCost := (BTree.eraseQ 2 a (st.edges u)).countQueries BTree.orderOracle)
          hC hT hstr_S' hsub_occ hclosed hv hv0 hu_mem hp_mem hsc1 hdeg0 hlk_uv hu_keep
        rcases hrc : st.removeSufLeafKeepParent v u (BTree.erase 2 a (st.edges u))
            ((BTree.eraseQ 2 a (st.edges u)).countQueries BTree.orderOracle) (i, q) with ⟨st', c⟩
        rw [hrc] at hspec; dsimp only at hspec ⊢
        obtain ⟨hc, lN', lL', lC', lLO', hC', hT', hact', _, hstr', hids', htot'⟩ := hspec
        rw [← delOccQ_succ] at hC'
        exact ⟨by omega, fun _ => ⟨hact' ▸ Finset.mem_erase.mpr ⟨hsv_ne_v, hsv_mem⟩, hsv_drop⟩,
          lN', lL', lC', lLO', hC', hT', hstr', hids', htot'⟩

/-- Phase 2 suffix-link deletion loop: removes `rem` consecutive suffixes
`(i, q), …, (i, q + rem - 1)` starting from `v` (representing `(S.strOf i).drop q`), in
worst-case `O(rem · (log σ + 1))` time. -/
@[expose] def ConcreteSTree.streeDeleteLoop (st : ConcreteSTree α) (i : ℕ) :
    ℕ → ℕ → ℕ → ConcreteSTree α × ℕ
  | 0, _, _ => (st, 0)
  | rem + 1, q, v =>
    let (st1, nextV, c1) := st.removeSufStep v (i, q)
    let (st2, c2) := st1.streeDeleteLoop i rem (q + 1) nextV
    (st2, c1 + c2)

theorem ConcreteSTree.streeDeleteLoop_spec [Fintype α]
    {S : ActiveSet α} {i : ℕ} (hi : i ∈ S.ids) :
    ∀ rem q v, q + rem = (S.strOf i).length →
    ∀ {st label sufList lN lL lC lLO lR},
      ConcreteSTree.CoreValidRep (α := α) (delOccQ S i q) ∅ st label sufList lN lL lC lLO lR →
      st.ComTrieValid (S.erase i) label →
      (∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j) →
      (q < (S.strOf i).length → v ∈ st.activeNodes ∧ label v = (S.strOf i).drop q) →
      let (st', cost) := st.streeDeleteLoop i rem q v
      cost ≤ rem * (8 * (Nat.log 2 (Fintype.card α) + 1) + 8) ∧
      ∃ sufList' lN' lL' lC' lLO',
        st'.CoreValidRep (activeOcc (S.erase i)) ∅ label sufList' lN' lL' lC' lLO' lR ∧
        st'.ComTrieValid (S.erase i) label ∧
        st'.strArr = st.strArr ∧ st'.activeStrIds = st.activeStrIds ∧
        st'.totalStrLen = st.totalStrLen := by
  intro rem
  induction rem with
  | zero =>
    intro q v hqr st label sufList lN lL lC lLO lR hC hT _ _
    dsimp only [ConcreteSTree.streeDeleteLoop]
    have hq_eq : q = (S.strOf i).length := by omega
    rw [hq_eq, delOccQ_length] at hC
    exact ⟨Nat.zero_le _, sufList, lN, lL, lC, lLO, hC, hT, rfl, rfl, rfl⟩
  | succ rem ih =>
    intro q v hqr st label sufList lN lL lC lLO lR hC hT hstr hv_hyp
    dsimp only [ConcreteSTree.streeDeleteLoop]
    have hq_lt : q < (S.strOf i).length := by omega
    obtain ⟨hv_mem, hv_lab⟩ := hv_hyp hq_lt
    have hstep := ConcreteSTree.removeSufStep_spec hi hq_lt hC hT hstr hv_mem hv_lab
    rcases hrs : st.removeSufStep v (i, q) with ⟨st1, nextV, c1⟩
    rw [hrs] at hstep; dsimp only at hstep ⊢
    obtain ⟨hc1, hnext, lN1, lL1, lC1, lLO1, hC1, hT1, hstr1, hids1, htot1⟩ := hstep
    have hrec := ih (q + 1) nextV (by omega) hC1 hT1 (fun j hj => hstr1 ▸ hstr j hj) hnext
    rcases hrl : st1.streeDeleteLoop i rem (q + 1) nextV with ⟨st2, c2⟩
    rw [hrl] at hrec; dsimp only at hrec ⊢
    obtain ⟨hc2, sufList2, lN2, lL2, lC2, lLO2, hC2, hT2, hstr2, hids2, htot2⟩ := hrec
    refine ⟨?_, sufList2, lN2, lL2, lC2, lLO2, hC2, hT2, hstr2.trans hstr1, hids2.trans hids1,
      htot2.trans htot1⟩
    have hmul : (rem + 1) * (8 * (Nat.log 2 (Fintype.card α) + 1) + 8) =
        rem * (8 * (Nat.log 2 (Fintype.card α) + 1) + 8) +
        (8 * (Nat.log 2 (Fintype.card α) + 1) + 8) := Nat.succ_mul _ _
    omega

/-! ## String Unloading & Full `ConcreteSTree.deleteString` -/

/-- Unloads deleted string `S_i` from `strArr`, `activeStrIds`, `totalStrLen`, and `strNode`. -/
@[expose] def ConcreteSTree.unloadString (st : ConcreteSTree α) (i : ℕ) : ConcreteSTree α :=
  { st with
    strArr := fun j => if j = i then #[] else st.strArr j
    activeStrIds := st.activeStrIds.erase i
    totalStrLen := st.totalStrLen - (st.strArr i).size
    strNode := fun j => if j = i then 0 else st.strNode j }

private theorem ConcreteSTree.unloadString_spec
    {S : ActiveSet α} {i : ℕ} (hi : i ∈ S.ids)
    {st label sufList lN lL lC lLO lR}
    (hactIds : st.activeStrIds = S.ids)
    (hstr : ∀ j, (st.strArr j).toList = S.strOf j)
    (htot : st.totalStrLen = S.totalLen)
    (hC : ConcreteSTree.CoreValidRep (α := α) (activeOcc (S.erase i)) ∅
      st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid (S.erase i) label) :
    (st.unloadString i).Valid (S.erase i) := by
  set st' := st.unloadString i
  have hstr_eq_ne : ∀ r ∈ activeOcc (S.erase i), st'.strArr r.1 = st.strArr r.1 := fun r hr => by
    have hne : r.1 ≠ i := (Finset.mem_erase.mp (mem_activeOcc_iff.mp hr).1).1
    simp [st', ConcreteSTree.unloadString, hne]
  have hsub_iff : ∀ w, OccSubstr st'.strArr (activeOcc (S.erase i)) w ↔
      OccSubstr st.strArr (activeOcc (S.erase i)) w := fun w => by
    constructor <;> rintro (rfl | ⟨r, hr, hpre⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, (hstr_eq_ne r hr) ▸ hpre⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, (hstr_eq_ne r hr).symm ▸ hpre⟩
  have hnode_iff : ∀ w, IsOccNode st'.strArr (activeOcc (S.erase i)) w ↔
      IsOccNode st.strArr (activeOcc (S.erase i)) w := fun w => by
    constructor <;> rintro (rfl | ⟨r, hr, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨r, hr, (hstr_eq_ne r hr) ▸ hEq⟩)
    · exact Or.inr (Or.inr ⟨c₁, c₂, hne, (hsub_iff _).mp h1, (hsub_iff _).mp h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨r, hr, (hstr_eq_ne r hr).symm ▸ hEq⟩)
    · exact Or.inr (Or.inr ⟨c₁, c₂, hne, (hsub_iff _).mpr h1, (hsub_iff _).mpr h2⟩)
  refine ⟨by simp [st', ConcreteSTree.unloadString, hactIds], fun j => ?_, ?_,
    label, sufList, lN, lL, lC, lLO, lR, ?_, ?_⟩
  · dsimp only [st', ConcreteSTree.unloadString]
    rw [ActiveSet.erase_strOf]
    split_ifs with hji
    · rfl
    · exact hstr j
  · dsimp only [st', ConcreteSTree.unloadString]
    have hsz : (st.strArr i).size = (S.strOf i).length := by rw [← Array.length_toList, hstr i]
    have hsum : S.totalLen = (S.strOf i).length + (S.erase i).totalLen := by
      have := ActiveSet.totalLen_erase S hi; omega
    omega
  · exact {
      occ_bounds := fun r hr => by rw [hstr_eq_ne r hr]; exact hC.occ_bounds r hr
      root_mem := hC.root_mem, numActive_eq := hC.numActive_eq, lt_next := hC.lt_next
      label_root := hC.label_root, depth_eq := hC.depth_eq
      label_mem := fun v hv => (hnode_iff _).mpr (hC.label_mem v hv)
      label_inj := hC.label_inj
      label_surj := fun w hw => hC.label_surj w ((hnode_iff w).mp hw)
      edges_wf := hC.edges_wf
      edges_spec := fun u hu c v => by
        change BTree.lookup c (st.edges u) = some v ↔
          v ∈ st.activeNodes ∧ label u ++ [c] <+: label v ∧
          ∀ w, IsOccNode st'.strArr (activeOcc (S.erase i)) w →
            label u <+: w → w <+: label v → w = label u ∨ w = label v
        rw [hC.edges_spec u hu c v]
        refine and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun w => by rw [hnode_iff w]
      parent_root := hC.parent_root, parent_spec := hC.parent_spec
      slink_root := hC.slink_root, slink_spec := hC.slink_spec
      sufDLL := hC.sufDLL, sufCount_eq := hC.sufCount_eq
      sufList_mem := fun v hv r => by
        rw [hC.sufList_mem v hv r]
        exact and_congr_right fun hr => by rw [hstr_eq_ne r hr]
      totalSuf_eq := hC.totalSuf_eq, lot_valid := hC.lot_valid, lotNodes_eq := hC.lotNodes_eq
      lotLeaves_eq := hC.lotLeaves_eq, lotChildren_mem := hC.lotChildren_mem
      numEdges_eq := hC.numEdges_eq }
  · exact {
      strNode_spec := fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simpa [st', ConcreteSTree.unloadString, hji] using hT.strNode_spec j hj
      strId_spec := hT.strId_spec, inTrie_spec := hT.inTrie_spec, desPtr_spec := hT.desPtr_spec
      comEdges_wf := hT.comEdges_wf, comEdges_spec := hT.comEdges_spec
      comParent_root := hT.comParent_root, comParent_spec := hT.comParent_spec
      comEdges_nonCom := hT.comEdges_nonCom, numComEdges_eq := hT.numComEdges_eq }

/-- Full worst-case `O(|S_i| (log σ + 1))` string deletion from `ConcreteSTree`
(`main.tex:903–929`): Phase 1 removes `S_i` from `ComTrie` (`comTrieDelete`), Phase 2 deletes all
`|S_i|` suffixes of `S_i` along suffix links (`streeDeleteLoop`), and `unloadString` removes `S_i`
from storage. -/
@[expose] def ConcreteSTree.deleteString (st : ConcreteSTree α) (i : ℕ) :
    ConcreteSTree α × ℕ :=
  let v0 := st.strNode i
  let len := (st.strArr i).size
  let (st1, c1) := st.comTrieDelete i
  let (st2, c2) := st1.streeDeleteLoop i len 0 v0
  (st2.unloadString i, c1 + c2 + 1)

/-- **Worst-Case Suffix-Tree Deletion Theorem (`main.tex:903–929`)**:
`ConcreteSTree.deleteString` deletes `S_i` (`i ∈ S.ids`) in worst-case
`O(|S_i| (log σ + 1))` time while maintaining `ConcreteSTree.Valid (S.erase i)` and `O(‖S'‖)`
space (`≤ 44 * (S.erase i).totalLen + 20`). -/
theorem ConcreteSTree.deleteString_spec [Fintype α]
    {S : ActiveSet α} {st : ConcreteSTree α} (hV : st.Valid S) {i : ℕ} (hi : i ∈ S.ids) :
    let (st', cost) := st.deleteString i
    st'.Valid (S.erase i) ∧
    st'.space ≤ 44 * (S.erase i).totalLen + 20 ∧
    cost ≤ 16 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) +
      10 * (S.strOf i).length + 10 := by
  dsimp only [ConcreteSTree.deleteString]
  obtain ⟨hactIds, hstr, htot, label, sufList, lN, lL, lC, lLO, lR, hC, hT⟩ := hV
  have hlen_arr : (st.strArr i).size = (S.strOf i).length := by rw [← Array.length_toList, hstr i]
  have hlen_pos : 1 ≤ (S.strOf i).length := List.length_pos_iff.mpr (S.nonempty i hi)
  obtain ⟨hv0_mem, hv0_lab⟩ := hT.strNode_spec i hi
  have hcom := ConcreteSTree.comTrieDelete_spec hC hT (fun j _ => hstr j) hi
  rcases hcd : st.comTrieDelete i with ⟨st1, c1⟩
  rw [hcd] at hcom; dsimp only at hcom ⊢
  obtain ⟨hc1, hC1, hT1, hact1, hids1, hstr1, htot1⟩ := hcom
  rw [← delOccQ_zero hi] at hC1
  have hloop := ConcreteSTree.streeDeleteLoop_spec hi (S.strOf i).length 0 (st.strNode i)
    (Nat.zero_add _) hC1 hT1 (fun j _ => hstr1 ▸ hstr j)
    (fun _ => ⟨hact1 ▸ hv0_mem, by simpa using hv0_lab⟩)
  rw [hlen_arr]
  rcases hdl : st1.streeDeleteLoop i (S.strOf i).length 0 (st.strNode i) with ⟨st2, c2⟩
  rw [hdl] at hloop; dsimp only at hloop ⊢
  obtain ⟨hc2, sufList2, lN2, lL2, lC2, lLO2, hC2, hT2, hstr2, hids2, htot2⟩ := hloop
  have hV' : (st2.unloadString i).Valid (S.erase i) :=
    ConcreteSTree.unloadString_spec hi (hids2.trans (hids1.trans hactIds))
      (fun j => by rw [hstr2, hstr1]; exact hstr j) (htot2.trans (htot1.trans htot)) hC2 hT2
  refine ⟨hV', hV'.space_le, ?_⟩
  have hmul1 : 8 * (Nat.log 2 (Fintype.card α) + 1) ≤
      8 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 8 hlen_pos)
  have hmul2 : (S.strOf i).length * (8 * (Nat.log 2 (Fintype.card α) + 1) + 8) =
      8 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) + 8 * (S.strOf i).length := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (S.strOf i).length 8]
  have hadd : 8 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) +
      8 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) =
      16 * (S.strOf i).length * (Nat.log 2 (Fintype.card α) + 1) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  omega

end SuffixTreeDelete

end Papers.arxiv_2407_17814
