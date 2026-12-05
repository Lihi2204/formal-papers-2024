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

public import Papers.arxiv_2407_17814.SuffixTreeInsertOps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Edge-Splitting Suffix-Tree Insertion Primitives (`splitEdgeMark`, `splitEdgeAttach`)

Worst-case `O(log σ + 1)` edge-splitting primitives for `ConcreteSTree`, updating `LeafOrderTree`
and preserving `ComTrieValid S` via Observation 2 (`obs_suffix_tree_induced`, `main.tex:880–888`).

## Main definitions

* `ConcreteSTree.splitEdgeMark`: splits edge `(u, c)` at a new non-branching Weiner suffix node.
* `ConcreteSTree.splitEdgeAttach`: splits edge `(u, c)` at a new branching node `w` and attaches a
  new suffix leaf `z` under `w`.

## Main results

* `ConcreteSTree.splitEdgeMark_spec`, `ConcreteSTree.splitEdgeAttach_spec`: exact invariant
  preservation and `O(log σ + 1)` comparison cost bounds.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section InsertOps

open ConcreteSTree (sufListPush_activeNodes sufListPush_nextNodeId sufListPush_depth
  sufListPush_strArr sufListPush_edges sufListPush_parent sufListPush_slink
  sufListPush_sufHead sufListPush_sufPrev sufListPush_sufNext sufListPush_sufCount
  sufListPush_totalSufEntries sufListPush_numEdges sufListPush_strId sufListPush_inTrie
  sufListPush_desPtr sufListPush_comEdges sufListPush_comParent sufListPush_numComEdges)

variable {α : Type} [LinearOrder α]

/-! ## Op C: `splitEdgeMark` -/

/-- Split edge `(u, c)` (first char `a`) at fresh non-branching Weiner suffix node `wNode` of
depth `d`, recording suffix occurrence `p = (i, q)` at `wNode` and copying `inTrie`/`desPtr` from
`c` per Observation 2 (`main.tex:884–887`). -/
@[expose] def ConcreteSTree.splitEdgeMark (st : ConcreteSTree α) (u c : ℕ) (a chChar : α) (d : ℕ)
    (p : ℕ × ℕ) : ConcreteSTree α × ℕ × ℕ :=
  let wNode := st.nextNodeId
  let ins1Cost := (BTree.insertQ 2 a wNode (st.edges u)).countQueries BTree.orderOracle
  let wEdges := BTree.insert 2 chChar c .leaf
  let lot' := st.lot.splitEdgeAndAddLeaf (2 * u) (2 * c) (2 * wNode) (2 * wNode + 1)
  let st1 : ConcreteSTree α := {
    st with
    activeNodes := Insert.insert wNode st.activeNodes
    numActiveNodes := st.numActiveNodes + 1
    nextNodeId := wNode + 1
    depth := fun x => if x = wNode then d else st.depth x
    parent := fun x => if x = wNode then some u else if x = c then some wNode else st.parent x
    edges := fun x =>
      if x = wNode then wEdges
      else if x = u then BTree.insert 2 a wNode (st.edges u)
      else st.edges x
    slink := fun x => if x = wNode then none else st.slink x
    sufCount := fun x => if x = wNode then 0 else st.sufCount x
    sufHead := fun x => if x = wNode then none else st.sufHead x
    lot := lot'
    strId := fun x => if x = wNode then none else st.strId x
    inTrie := fun x => if x = wNode then st.inTrie c else st.inTrie x
    desPtr := fun x => if x = wNode then st.desPtr c else st.desPtr x
    comParent := fun x => if x = wNode then none else st.comParent x
    comEdges := fun x => if x = wNode then .leaf else st.comEdges x
    numEdges := st.numEdges + 1
  }
  (st1.sufListPush wNode p, wNode, ins1Cost + 5)

theorem ConcreteSTree.splitEdgeMark_fields (st : ConcreteSTree α) (u c : ℕ) (a chChar : α)
    (d : ℕ) (p : ℕ × ℕ) :
    let (st1, wNode, _) := st.splitEdgeMark u c a chChar d p
    st1.activeStrIds = st.activeStrIds ∧ st1.strArr = st.strArr ∧
    st1.totalStrLen = st.totalStrLen ∧ st1.activeNodes = Insert.insert wNode st.activeNodes :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ConcreteSTree.splitEdgeMark_spec [Fintype α] {S : ActiveSet α}
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    (hstr : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j)
    (hsub : activeOcc S ⊆ occ)
    {u c : ℕ} {a chChar : α} {p : ℕ × ℕ}
    (hu : u ∈ st.activeNodes) (hlk : BTree.lookup a (st.edges u) = some c)
    (hp_not : p ∉ occ) (hp_bd : p.2 < (st.strArr p.1).size)
    (hup : label u <+: (st.strArr p.1).toList.drop p.2)
    (hpc : (st.strArr p.1).toList.drop p.2 <+: label c)
    (hpu : (st.strArr p.1).toList.drop p.2 ≠ label u)
    (hp_ne_c : (st.strArr p.1).toList.drop p.2 ≠ label c)
    (hch_ext : (st.strArr p.1).toList.drop p.2 ++ [chChar] <+: label c) :
    let w := (st.strArr p.1).toList.drop p.2
    let (st', wNode, cost) := st.splitEdgeMark u c a chChar w.length p
    wNode = st.nextNodeId ∧ wNode ∉ st.activeNodes ∧
    cost ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + 5 ∧
    ∃ lN' lL' lC' lLO' lR',
      st'.CoreValidRep (Insert.insert p occ) (Insert.insert wNode pending)
        (fun x => if x = wNode then w else label x)
        (fun x => if x = wNode then [p] else sufList x) lN' lL' lC' lLO' lR' ∧
      st'.ComTrieValid S (fun x => if x = wNode then w else label x) := by
  dsimp only [ConcreteSTree.splitEdgeMark]
  set w := (st.strArr p.1).toList.drop p.2
  set wNode := st.nextNodeId
  set occ' := Insert.insert p occ
  set label' : ℕ → List α := fun x => if x = wNode then w else label x
  set sufList' : ℕ → List (ℕ × ℕ) := fun x => if x = wNode then [p] else sufList x
  obtain ⟨hc, huc, hmid_uc⟩ := (hC.edges_spec u hu a c).mp hlk
  have hw_not : wNode ∉ st.activeNodes := fun hm => Nat.lt_irrefl wNode (hC.lt_next wNode hm)
  have hw0 : wNode ≠ 0 := fun h => hw_not (h ▸ hC.root_mem)
  have hwu : wNode ≠ u := fun h => hw_not (h ▸ hu)
  have hwc : wNode ≠ c := fun h => hw_not (h ▸ hc)
  have hc_ne_u : c ≠ u := fun h => by
    have := huc.length_le; rw [h] at this; simp at this
  have hlen_u : (label u).length < w.length :=
    lt_of_le_of_ne hup.length_le fun h => hpu (hup.eq_of_length h).symm
  have hlen_c : w.length < (label c).length :=
    lt_of_le_of_ne hpc.length_le fun h => hp_ne_c (hpc.eq_of_length h)
  have hw_not_occ : ¬ IsOccNode st.strArr occ w := fun hm =>
    (hmid_uc w hm hup hpc).elim hpu hp_ne_c
  have hsub_iff : ∀ x, OccSubstr st.strArr occ' x ↔ OccSubstr st.strArr occ x := fun x => by
    constructor
    · rintro (rfl | ⟨r, hr, hxr⟩)
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hr with rfl | hro
        · exact (hC.label_mem c hc).occSubstr.of_prefix (hxr.trans hpc)
        · exact Or.inr ⟨r, hro, hxr⟩
    · exact OccSubstr.mono (Finset.subset_insert p occ)
  have hnode_iff : ∀ x, IsOccNode st.strArr occ' x ↔ IsOccNode st.strArr occ x ∨ x = w :=
    fun x => by
    constructor
    · rintro (rfl | ⟨r, hr, hxr⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases Finset.mem_insert.mp hr with rfl | hro
        · exact Or.inr hxr.symm
        · exact Or.inl (Or.inr (Or.inl ⟨r, hro, hxr⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne, (hsub_iff _).mp h1, (hsub_iff _).mp h2⟩))
    · rintro (ho | rfl)
      · exact ho.mono (Finset.subset_insert p occ)
      · exact Or.inr (Or.inl ⟨p, Finset.mem_insert_self _ _, rfl⟩)
  have huc_w : label u ++ [a] <+: w :=
    List.prefix_of_prefix_length_le huc hpc (by simp; omega)
  have h2u : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have h2c_mem : 2 * c ∈ lC (2 * u) := (hC.lotChildren_mem u hu _).mpr (Or.inl ⟨a, c, hlk, rfl⟩)
  have h2w_not_N : 2 * wNode ∉ lN := by
    rw [hC.lotNodes_eq, Finset.mem_image]; rintro ⟨v, hv, hEq⟩; exact hw_not ((by omega : v =
      wNode) ▸ hv)
  have h2w_not_L : 2 * wNode ∉ lL := fun hm => by have := hC.lot_valid.leaves_odd _ hm; omega
  have h2w1_not_N : 2 * wNode + 1 ∉ lN := fun hm => by have := hC.lot_valid.nodes_even _ hm; omega
  have h2w1_not_L : 2 * wNode + 1 ∉ lL := by
    rw [hC.lotLeaves_eq, Finset.mem_image]
    rintro ⟨v, hv, hEq⟩; exact hw_not ((by omega : v = wNode) ▸ (Finset.mem_filter.mp hv).1)
  obtain ⟨lC', lLO', lR', hlot', hlC_other, hlC_u, hlC_w, _⟩ :=
    LeafOrderTree.splitEdgeAndAddLeaf_valid hC.lot_valid h2u h2c_mem h2w_not_N h2w_not_L (by omega)
      h2w1_not_N h2w1_not_L (by omega) (lot_parent_ok_of_edge hC hu hlk)
  have hwf_u := hC.edges_wf u hu
  have hcost_le := btree_insertQ_cost_le hwf_u a wNode
  have hsz_ins_u : (BTree.insert 2 a wNode (st.edges u)).size = (st.edges u).size := by
    rw [BTree.size_insert hwf_u a wNode, hlk]; simp
  have hsz_w : (BTree.insert 2 chChar c (.leaf : BTree α ℕ)).size = 1 := by
    rw [BTree.size_insert btree_isWF_leaf chChar c, BTree.lookup_leaf, BTree.size_leaf]; simp
  obtain ⟨hin_w, hnot_com_w, hdes_w⟩ := split_inTrie_and_des hC hstr hsub hu hlk hup hpc hpu hp_ne_c
  refine ⟨rfl, hw_not, by omega, Insert.insert (2 * wNode) lN, Insert.insert (2 * wNode + 1) lL,
    lC', lLO', lR', ?_, ?_⟩
  · exact {
      occ_bounds := fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hro
        · exact hp_bd
        · exact hC.occ_bounds r hro
      root_mem := Finset.mem_insert_of_mem hC.root_mem
      numActive_eq := by
        simp [Finset.card_insert_of_notMem hw_not, hC.numActive_eq]
      lt_next := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_nextNodeId, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · omega
        · have := hC.lt_next v hvo; omega
      label_root := by simp [label', hw0.symm, hC.label_root]
      depth_eq := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_depth, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [label']
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [label', hvw, hC.depth_eq v hvo]
      label_mem := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_strArr, Finset.mem_insert] at hv ⊢
        rw [hnode_iff]
        rcases hv with rfl | hvo
        · exact Or.inr (by simp [label'])
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [label', hvw, ↓reduceIte]; exact Or.inl (hC.label_mem v hvo)
      label_inj := fun x hx y hy heq => by
        simp only [sufListPush_activeNodes, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxo <;> rcases hy with rfl | hyo
        · rfl
        · exfalso
          have hyw : y ≠ wNode := fun h => hw_not (h ▸ hyo)
          simp only [label', ↓reduceIte, hyw] at heq
          exact hw_not_occ (heq ▸ hC.label_mem y hyo)
        · exfalso
          have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [label', ↓reduceIte, hxw] at heq
          exact hw_not_occ (heq.symm ▸ hC.label_mem x hxo)
        · have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          have hyw : y ≠ wNode := fun h => hw_not (h ▸ hyo)
          simp only [label', hxw, hyw, ↓reduceIte] at heq
          exact hC.label_inj x hxo y hyo heq
      label_surj := fun x hx => by
        rcases (hnode_iff x).mp hx with hxo | rfl
        · obtain ⟨v, hvo, hveq⟩ := hC.label_surj x hxo
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          exact ⟨v, Finset.mem_insert_of_mem hvo, by simp [label', hvw, hveq]⟩
        · exact ⟨wNode, Finset.mem_insert_self _ _, by simp [label']⟩
      edges_wf := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_edges, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [btree_isWF_leaf.insert]
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [hvw, ↓reduceIte]
          split_ifs with hvu
          · subst hvu; exact hwf_u.insert a wNode
          · exact hC.edges_wf v hvo
      edges_spec := fun x hx b v => by
        simp only [sufListPush_activeNodes, sufListPush_edges, sufListPush_strArr,
          Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxo
        · simp only [↓reduceIte, BTree.lookup_insert btree_isWF_leaf, BTree.lookup_leaf]
          by_cases hbc : b = chChar
          · subst b
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨Or.inr hc, by simp [label', hwc.symm, hch_ext], fun y hy hwy hyc => ?_⟩
              simp only [label', hwc.symm, ↓reduceIte] at hwy hyc ⊢
              rcases (hnode_iff y).mp hy with hyo | rfl
              · rcases hmid_uc y hyo (hup.trans hwy) hyc with h1 | h2
                · exfalso; have := hwy.length_le; rw [h1] at this; omega
                · exact Or.inr h2
              · exact Or.inl rfl
            · rintro ⟨rfl | hvo, hpre, hmid⟩
              · exfalso
                simp only [label', ↓reduceIte] at hpre
                have := hpre.length_le; simp at this
              · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                simp only [label', hvw, ↓reduceIte] at hpre hmid
                have huv : label u <+: label v := hup.trans ((List.prefix_append _ _).trans hpre)
                have hne_uv : u ≠ v := fun h => by
                  have := (h ▸ (List.prefix_append _ _).trans hpre).length_le; omega
                obtain ⟨a', c', hlk', _, hc'v⟩ := hC.exists_child_prefix hu hvo huv hne_uv
                have ha' : a' = a := by
                  obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'v
                  obtain ⟨r₂, hr₂⟩ := huc_w.trans ((List.prefix_append _ _).trans hpre)
                  have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
                      (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                  simpa [List.append_assoc] using hget
                subst ha'
                have hc'c : c' = c := Option.some.inj (hlk'.symm.trans hlk)
                subst c'
                rcases hmid (label c) ((hnode_iff _).mpr (Or.inl (hC.label_mem c hc)))
                    hpc hc'v with h1 | h2
                · exact absurd h1.symm hp_ne_c
                · exact hC.label_inj c hc v hvo h2
          · simp only [hbc, ↓reduceIte, reduceCtorEq, false_iff, not_and]
            rintro (rfl | hvo) hpre _
            · simp only [label', ↓reduceIte] at hpre; have := hpre.length_le; simp at this
            · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
              simp only [label', hvw, ↓reduceIte] at hpre
              have hne_uv : u ≠ v := fun h => by
                have := (h ▸ (List.prefix_append _ _).trans hpre).length_le; omega
              obtain ⟨a', c', hlk', _, hc'v⟩ := hC.exists_child_prefix hu hvo
                (hup.trans ((List.prefix_append _ _).trans hpre)) hne_uv
              have ha' : a' = a := by
                obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'v
                obtain ⟨r₂, hr₂⟩ := huc_w.trans ((List.prefix_append _ _).trans hpre)
                have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
                    (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                simpa [List.append_assoc] using hget
              subst ha'
              have hc'c : c' = c := Option.some.inj (hlk'.symm.trans hlk)
              subst c'
              obtain ⟨r₁, hr₁⟩ := hch_ext.trans hc'v
              obtain ⟨r₂, hr₂⟩ := hpre
              have hget : (w ++ [chChar] ++ r₁)[w.length]? = (w ++ [b] ++ r₂)[w.length]? := by
                rw [hr₁, hr₂]
              have hEq : chChar = b := by simpa [List.append_assoc] using hget
              exact hbc hEq.symm
        · have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [hxw, ↓reduceIte]
          by_cases hxu : x = u
          · subst x
            simp only [↓reduceIte, BTree.lookup_insert hwf_u]
            by_cases hba : b = a
            · subst b
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨Or.inl rfl, by simp [label', hwu.symm, huc_w], fun y hy huy hyw => ?_⟩
                simp only [label', hwu.symm, ↓reduceIte] at huy hyw ⊢
                rcases (hnode_iff y).mp hy with hyo | rfl
                · rcases hmid_uc y hyo huy (hyw.trans hpc) with h1 | h2
                  · exact Or.inl h1
                  · exfalso; have := hyw.length_le; rw [h2] at this; omega
                · exact Or.inr rfl
              · rintro ⟨rfl | hvo, hpre, hmid⟩
                · rfl
                · exfalso
                  have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                  simp only [label', hwu.symm, hvw, ↓reduceIte] at hpre hmid
                  have hne_uv : u ≠ v := fun h => by
                    have := (h ▸ hpre).length_le; simp at this
                  obtain ⟨a', c', hlk', _, hc'v⟩ :=
                    hC.exists_child_prefix hu hvo ((List.prefix_append _ _).trans hpre) hne_uv
                  have ha' : a' = a := by
                    obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'v
                    obtain ⟨r₂, hr₂⟩ := hpre
                    have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
                        (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                    simpa [List.append_assoc] using hget
                  subst ha'
                  have hc'c : c' = c := Option.some.inj (hlk'.symm.trans hlk)
                  subst hc'c
                  rcases hmid w ((hnode_iff w).mpr (Or.inr rfl)) hup (hpc.trans hc'v) with h1 | h2
                  · exact hpu h1
                  · exact hw_not_occ (h2 ▸ hC.label_mem v hvo)
            · simp only [hba, ↓reduceIte, hC.edges_spec u hu b v]
              constructor
              · rintro ⟨hvo, hpre, hmid⟩
                have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                refine ⟨Or.inr hvo, by simp [label', hwu.symm, hvw, hpre], fun y hy huy hyv => ?_⟩
                simp only [label', hwu.symm, hvw, ↓reduceIte] at huy hyv ⊢
                rcases (hnode_iff y).mp hy with hyo | rfl
                · exact hmid y hyo huy hyv
                · exfalso
                  have := edge_straddle_eq_of_split hC hu hlk hup hpc hpu hp_ne_c hu
                    ((hC.edges_spec u hu b v).mpr ⟨hvo, hpre, hmid⟩) huy hyv
                  exact hba this.2.2
              · rintro ⟨rfl | hvo, hpre, hmid⟩
                · exfalso
                  simp only [label', hwu.symm, ↓reduceIte] at hpre
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := huc_w
                  have hget : (label u ++ [b] ++ r₁)[(label u).length]? =
                      (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                  exact hba (by simpa [List.append_assoc] using hget)
                · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                  simp only [label', hwu.symm, hvw, ↓reduceIte] at hpre hmid
                  exact ⟨hvo, hpre,
                    fun y hy huy hyv => hmid y ((hnode_iff y).mpr (Or.inl hy)) huy hyv⟩
          · simp only [hxu, ↓reduceIte, hC.edges_spec x hxo b v]
            constructor
            · rintro ⟨hvo, hpre, hmid⟩
              have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
              refine ⟨Or.inr hvo, by simp [label', hxw, hvw, hpre], fun y hy hxy hyv => ?_⟩
              simp only [label', hxw, hvw, ↓reduceIte] at hxy hyv ⊢
              rcases (hnode_iff y).mp hy with hyo | rfl
              · exact hmid y hyo hxy hyv
              · exfalso
                have := edge_straddle_eq_of_split hC hu hlk hup hpc hpu hp_ne_c hxo
                  ((hC.edges_spec x hxo b v).mpr ⟨hvo, hpre, hmid⟩) hxy hyv
                exact hxu this.1
            · rintro ⟨rfl | hvo, hpre, hmid⟩
              · exfalso
                simp only [label', hxw, ↓reduceIte] at hpre hmid
                have hxw_p : label x <+: w := (List.prefix_append _ _).trans hpre
                have hxc_p : label x <+: label c := hxw_p.trans hpc
                have hlen_x : (label x).length < w.length := by
                  have := hpre.length_le; simp at this; omega
                by_cases hle : (label x).length ≤ (label u).length
                · have hxu_p : label x <+: label u := List.prefix_of_prefix_length_le hxw_p hup hle
                  rcases hmid (label u)
                    ((hnode_iff _).mpr (Or.inl (hC.label_mem u hu))) hxu_p hup with h1 | h2
                  · exact hxu (hC.label_inj x hxo u hu h1.symm)
                  · exact hpu h2.symm
                · have hux_p : label u <+: label x :=
                  List.prefix_of_prefix_length_le hup hxw_p (by omega)
                  rcases hmid_uc (label x) (hC.label_mem x hxo) hux_p hxc_p with h1 | h2
                  · exact hxu (hC.label_inj x hxo u hu h1)
                  · rw [h2] at hlen_x; omega
              · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                simp only [label', hxw, hvw, ↓reduceIte] at hpre hmid
                exact ⟨hvo, hpre,
                  fun y hy hxy hyv => hmid y ((hnode_iff y).mpr (Or.inl hy)) hxy hyv⟩
      parent_root := by
        have hc0 : c ≠ 0 := fun h => by
          have := huc.length_le; rw [h, hC.label_root] at this; simp at this
        simp [hw0.symm, hc0.symm, hC.parent_root]
      parent_spec := fun v hv hv0 => by
        simp only [sufListPush_activeNodes, sufListPush_parent, sufListPush_edges,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · exact ⟨u, Or.inr hu, a, by simp, by simp [hwu.symm, BTree.lookup_insert hwf_u]⟩
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          by_cases hvc : v = c
          · subst hvc
            exact ⟨wNode, Or.inl rfl, chChar, by simp [hvw],
              by simp [BTree.lookup_insert btree_isWF_leaf]⟩
          · obtain ⟨q, hqo, b, hpar, hlk_q⟩ := hC.parent_spec v hvo hv0
            have hqw : q ≠ wNode := fun h => hw_not (h ▸ hqo)
            refine ⟨q, Or.inr hqo, b, by simp [hvw, hvc, hpar], ?_⟩
            simp only [hqw, ↓reduceIte]
            by_cases hqu : q = u
            · subst hqu
              have hba : b ≠ a := fun h => by
                rw [h, hlk] at hlk_q; exact hvc (Option.some.inj hlk_q).symm
              simp [BTree.lookup_insert hwf_u, hba, hlk_q]
            · simp [hqu, hlk_q]
      slink_root := by simp [hw0.symm, hC.slink_root]
      slink_spec := fun v hv hv0 hvp => by
        simp only [sufListPush_activeNodes, sufListPush_slink, Finset.mem_insert] at hv ⊢
        have hvw : v ≠ wNode := fun h => hvp (h ▸ Finset.mem_insert_self _ _)
        have hvo : v ∈ st.activeNodes := hv.resolve_left hvw
        have hnot : v ∉ pending := fun hm => hvp (Finset.mem_insert_of_mem hm)
        obtain ⟨sv, hsv, hsl, hlab⟩ := hC.slink_spec v hvo hv0 hnot
        have hsvw : sv ≠ wNode := fun h => hw_not (h ▸ hsv)
        exact ⟨sv, Or.inr hsv, by simp [hvw, hsl], by simp [label', hvw, hsvw, hlab]⟩
      sufDLL := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_sufHead, sufListPush_sufPrev,
          sufListPush_sufNext, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simpa [sufList'] using (IsSufDLL.nil st.sufPrev st.sufNext).push (List.not_mem_nil (a :=
          p))
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [sufList', hvw, ↓reduceIte]
          refine (hC.sufDLL v hvo).congr rfl (fun y hy => ?_) (fun y hy => ?_)
          · have hyp : y ≠ p := fun h => hp_not ((hC.sufList_mem v hvo p).mp (h ▸ hy)).1
            simp [hyp]
          · have hyp : y ≠ p := fun h => hp_not ((hC.sufList_mem v hvo p).mp (h ▸ hy)).1
            simp [hyp]
      sufCount_eq := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_sufCount, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [sufList']
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [sufList', hvw, hC.sufCount_eq v hvo]
      sufList_mem := fun v hv r => by
        simp only [sufListPush_activeNodes, sufListPush_strArr, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp only [sufList', label', ↓reduceIte, List.mem_singleton, occ', Finset.mem_insert]
          exact ⟨fun h => ⟨Or.inl h, by rw [h]⟩,
            fun ⟨hr, hstr⟩ => hr.elim id fun hro => absurd (Or.inr (Or.inl ⟨r, hro,
              hstr⟩)) hw_not_occ⟩
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [sufList', label', hvw, ↓reduceIte, hC.sufList_mem v hvo r, occ',
            Finset.mem_insert]
          exact ⟨fun ⟨hro, hstr⟩ => ⟨Or.inr hro, hstr⟩,
            fun ⟨hr, hstr⟩ => hr.elim (fun hrp => by
              rw [hrp] at hstr
              have hweq : w = label v := hstr
              exact absurd (hweq ▸ hC.label_mem v hvo) hw_not_occ)
              (fun hro => ⟨hro, hstr⟩)⟩
      totalSuf_eq := by
        simp only [sufListPush_totalSufEntries, hC.totalSuf_eq, occ',
          Finset.card_insert_of_notMem hp_not]
      lot_valid := hlot'
      lotNodes_eq := by simp [Finset.image_insert, hC.lotNodes_eq]
      lotLeaves_eq := by
        ext y
        simp only [sufListPush_activeNodes, sufListPush_sufCount, Finset.mem_insert,
          hC.lotLeaves_eq, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨v, ⟨hvo, hpos⟩, rfl⟩)
          · exact ⟨wNode, ⟨Or.inl rfl, by simp⟩, rfl⟩
          · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
            exact ⟨v, ⟨Or.inr hvo, by simp [hvw, hpos]⟩, rfl⟩
        · rintro ⟨v, ⟨rfl | hvo, hpos⟩, rfl⟩
          · exact Or.inl rfl
          · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
            simp only [hvw, ↓reduceIte] at hpos
            exact Or.inr ⟨v, ⟨hvo, hpos⟩, rfl⟩
      lotChildren_mem := fun x hx y => by
        simp only [sufListPush_activeNodes, sufListPush_edges, sufListPush_sufCount,
          Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxo
        · rw [hlC_w y]
          simp only [↓reduceIte, BTree.lookup_insert btree_isWF_leaf, BTree.lookup_leaf]
          constructor
          · rintro (rfl | rfl)
            · exact Or.inl ⟨chChar, c, by simp, rfl⟩
            · exact Or.inr ⟨Nat.zero_lt_one, rfl⟩
          · rintro (⟨b, v, hlk_b, rfl⟩ | ⟨_, rfl⟩)
            · by_cases hbc : b = chChar
              · subst hbc; simp only [↓reduceIte,
                Option.some.injEq] at hlk_b; subst hlk_b; exact Or.inl rfl
              · simp [hbc] at hlk_b
            · exact Or.inr rfl
        · have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [hxw, ↓reduceIte]
          by_cases hxu : x = u
          · subst x
            simp only [↓reduceIte]
            have hnd_u := (hC.lot_valid.sib (2 * u) h2u).nodup
            rw [hlC_u, LeafOrderTree.mem_listReplace_iff hnd_u h2c_mem, hC.lotChildren_mem u hu]
            simp only [BTree.lookup_insert hwf_u]
            constructor
            · rintro (rfl | ⟨⟨b, v, hlk_b, rfl⟩ | ⟨hpos, rfl⟩, hne⟩)
              · exact Or.inl ⟨a, wNode, by simp, rfl⟩
              · have hba : b ≠ a := fun h => by
                  rw [h, hlk] at hlk_b; exact hne (congrArg (2 * ·) (Option.some.inj hlk_b).symm)
                exact Or.inl ⟨b, v, by simp [hba, hlk_b], rfl⟩
              · exact Or.inr ⟨hpos, rfl⟩
            · rintro (⟨b, v, hlk_b, rfl⟩ | ⟨hpos, rfl⟩)
              · by_cases hba : b = a
                · subst b; simp only [↓reduceIte,
                  Option.some.injEq] at hlk_b; subst hlk_b; exact Or.inl rfl
                · simp only [hba, ↓reduceIte] at hlk_b
                  have hvc : v ≠ c := fun h => by
                    subst v
                    have hp1 := ((hC.edges_spec u hu b c).mp hlk_b).2.1
                    obtain ⟨r₁, hr₁⟩ := hp1; obtain ⟨r₂, hr₂⟩ := huc
                    have hget : (label u ++ [b] ++ r₁)[(label u).length]? =
                        (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                    exact hba (by simpa [List.append_assoc] using hget)
                  exact Or.inr ⟨Or.inl ⟨b, v, hlk_b, rfl⟩, by omega⟩
              · exact Or.inr ⟨Or.inr ⟨hpos, rfl⟩, by omega⟩
          · simp only [hxu, ↓reduceIte]
            have h2x : 2 * x ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨x, hxo, rfl⟩
            rw [hlC_other (2 * x) h2x (by omega), hC.lotChildren_mem x hxo y]
      numEdges_eq := by
        simp only [sufListPush_numEdges, sufListPush_activeNodes, sufListPush_edges,
          Finset.sum_insert hw_not, ↓reduceIte, hsz_w]
        have hsum : ∑ v ∈ st.activeNodes, (if v = wNode then BTree.insert 2 chChar c .leaf
            else if v = u then BTree.insert 2 a wNode (st.edges u) else st.edges v).size =
            ∑ v ∈ st.activeNodes, (st.edges v).size := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hv)
          simp only [hvw, ↓reduceIte]
          split_ifs with hvu
          · subst hvu; exact hsz_ins_u
          · rfl
        rw [hsum, hC.numEdges_eq]; omega
    }
  · exact {
      strNode_spec := fun j hj => by
        obtain ⟨hn, hl⟩ := hT.strNode_spec j hj
        have hnw : st.strNode j ≠ wNode := fun h => hw_not (h ▸ hn)
        exact ⟨Finset.mem_insert_of_mem hn, by simp [label', hnw, hl]⟩
      strId_spec := fun v hv j => by
        simp only [sufListPush_activeNodes, sufListPush_strId, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp only [↓reduceIte, reduceCtorEq, false_iff, label', not_and]
          intro hj hEq; exact hnot_com_w (Or.inr (Or.inl ⟨j, hj, hEq.symm⟩))
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [hvw, label', hT.strId_spec v hvo j]
      inTrie_spec := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_inTrie, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp only [↓reduceIte, label', hT.inTrie_spec c hc, hin_w]
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [hvw, label', hT.inTrie_spec v hvo]
      desPtr_spec := fun v hv hin => by
        simp only [sufListPush_activeNodes, sufListPush_inTrie, sufListPush_desPtr,
          Finset.mem_insert] at hv hin ⊢
        rcases hv with rfl | hvo
        · simp only [↓reduceIte, label'] at hin ⊢
          obtain ⟨hd, hdl⟩ := hT.desPtr_spec c hc hin
          have hdw : st.desPtr c ≠ wNode := fun h => hw_not (h ▸ hd)
          exact ⟨Or.inr hd, by simp [hdw, hdl, hdes_w ((hT.inTrie_spec c hc).mp hin)]⟩
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [hvw, ↓reduceIte] at hin ⊢
          obtain ⟨hd, hdl⟩ := hT.desPtr_spec v hvo hin
          have hdw : st.desPtr v ≠ wNode := fun h => hw_not (h ▸ hd)
          exact ⟨Or.inr hd, by simp [label', hvw, hdw, hdl]⟩
      comEdges_wf := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_comEdges, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp [btree_isWF_leaf]
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [hvw, hT.comEdges_wf v hvo]
      comEdges_spec := fun x hx b v => by
        simp only [sufListPush_activeNodes, sufListPush_comEdges, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxo
        · simp [BTree.lookup_leaf, label', hnot_com_w]
        · have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [hxw, ↓reduceIte, label', hT.comEdges_spec x hxo b v]
          constructor
          · rintro ⟨hxc, hvo, hvc, hpre, hmid⟩
            have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
            exact ⟨hxc, Or.inr hvo, by simp [hvw, hvc], by simp [hvw, hpre],
              by simpa [hvw] using hmid⟩
          · rintro ⟨hxc, rfl | hvo, hvc, hpre, hmid⟩
            · simp only [↓reduceIte] at hvc; exact absurd hvc hnot_com_w
            · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
              simp only [hvw, ↓reduceIte] at hvc hpre hmid
              exact ⟨hxc, hvo, hvc, hpre, hmid⟩
      comParent_root := by simp [hw0.symm, hT.comParent_root]
      comParent_spec := fun v hv hv0 hvc => by
        simp only [sufListPush_activeNodes, sufListPush_comParent, sufListPush_comEdges,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | hvo
        · simp only [label', ↓reduceIte] at hvc; exact absurd hvc hnot_com_w
        · have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [label', hvw, ↓reduceIte] at hvc ⊢
          obtain ⟨q, hqo, b, hcp, hlk_q⟩ := hT.comParent_spec v hvo hv0 hvc
          have hqw : q ≠ wNode := fun h => hw_not (h ▸ hqo)
          exact ⟨q, Or.inr hqo, b, hcp, by simp [hqw, hlk_q]⟩
      comEdges_nonCom := fun x hx hnc => by
        simp only [sufListPush_activeNodes, sufListPush_comEdges, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hxo
        · simp
        · have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [hxw, ↓reduceIte, label'] at hnc ⊢
          exact hT.comEdges_nonCom x hxo hnc
      numComEdges_eq := by
        simp only [sufListPush_numComEdges, sufListPush_activeNodes, sufListPush_comEdges,
          Finset.sum_insert hw_not, ↓reduceIte, BTree.size_leaf, Nat.zero_add]
        rw [hT.numComEdges_eq]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvw : v ≠ wNode := fun h => hw_not (h ▸ hv)
        simp [hvw]
    }

/-! ## Op D: `splitEdgeAttach` -/

/-- Split edge `(u, c)` (first char `a`) at fresh branching node `wNode` of depth `d` and attach
new suffix leaf `z = wNode + 1` of depth `dz` along `newChar ≠ chChar`, copying `inTrie`/`desPtr`
from `c` to `wNode` (`main.tex:884–887`) and updating `LeafOrderTree` via `splitEdgeAndAddLeaf` +
`wrapLeaf` (`O(log σ + 1)`). -/
@[expose] def ConcreteSTree.splitEdgeAttach (st : ConcreteSTree α) (u c : ℕ)
    (a chChar newChar : α) (d dz : ℕ) (p : ℕ × ℕ) : ConcreteSTree α × ℕ × ℕ × ℕ :=
  let wNode := st.nextNodeId
  let z := wNode + 1
  let ins1Cost := (BTree.insertQ 2 a wNode (st.edges u)).countQueries BTree.orderOracle
  let wEdges := BTree.insert 2 newChar z (BTree.insert 2 chChar c .leaf)
  let lot1 := st.lot.splitEdgeAndAddLeaf (2 * u) (2 * c) (2 * wNode) (2 * z + 1)
  let lot2 := lot1.wrapLeaf (2 * wNode) (2 * z + 1) (2 * z)
  let st1 : ConcreteSTree α := {
    st with
    activeNodes := Insert.insert z (Insert.insert wNode st.activeNodes)
    numActiveNodes := st.numActiveNodes + 2
    nextNodeId := z + 1
    depth := fun x => if x = z then dz else if x = wNode then d else st.depth x
    parent := fun x =>
      if x = z then some wNode
      else if x = wNode then some u
      else if x = c then some wNode
      else st.parent x
    edges := fun x =>
      if x = z then .leaf
      else if x = wNode then wEdges
      else if x = u then BTree.insert 2 a wNode (st.edges u)
      else st.edges x
    slink := fun x => if x = z ∨ x = wNode then none else st.slink x
    sufCount := fun x => if x = z ∨ x = wNode then 0 else st.sufCount x
    sufHead := fun x => if x = z ∨ x = wNode then none else st.sufHead x
    lot := lot2
    strId := fun x => if x = z ∨ x = wNode then none else st.strId x
    inTrie := fun x => if x = z then false else if x = wNode then st.inTrie c else st.inTrie x
    desPtr := fun x => if x = z then 0 else if x = wNode then st.desPtr c else st.desPtr x
    comParent := fun x => if x = z ∨ x = wNode then none else st.comParent x
    comEdges := fun x => if x = z ∨ x = wNode then .leaf else st.comEdges x
    numEdges := st.numEdges + 2
  }
  (st1.sufListPush z p, wNode, z, ins1Cost + 8)

theorem ConcreteSTree.splitEdgeAttach_fields (st : ConcreteSTree α) (u c : ℕ)
    (a chChar newChar : α) (d dz : ℕ) (p : ℕ × ℕ) :
    let (st1, wNode, z, _) := st.splitEdgeAttach u c a chChar newChar d dz p
    st1.activeStrIds = st.activeStrIds ∧ st1.strArr = st.strArr ∧
    st1.totalStrLen = st.totalStrLen ∧
    st1.activeNodes = Insert.insert z (Insert.insert wNode st.activeNodes) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ConcreteSTree.splitEdgeAttach_spec [Fintype α] {S : ActiveSet α}
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    (hstr : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j)
    (hsub : activeOcc S ⊆ occ)
    {u c : ℕ} {a chChar newChar : α} {d : ℕ} {p : ℕ × ℕ}
    (hu : u ∈ st.activeNodes) (hlk : BTree.lookup a (st.edges u) = some c)
    (hp_not : p ∉ occ) (hp_bd : p.2 < (st.strArr p.1).size)
    (hne_ch : newChar ≠ chChar)
    (hdu : (label u).length < d) (hdc : d < (label c).length)
    (hup : label u <+: ((st.strArr p.1).toList.drop p.2).take d)
    (hpc : ((st.strArr p.1).toList.drop p.2).take d <+: label c)
    (hch_ext : ((st.strArr p.1).toList.drop p.2).take d ++ [chChar] <+: label c)
    (hnew_ext : ((st.strArr p.1).toList.drop p.2).take d ++ [newChar] <+:
      (st.strArr p.1).toList.drop p.2) :
    let w := (st.strArr p.1).toList.drop p.2
    let pStr := w.take d
    let (st', wNode, z, cost) := st.splitEdgeAttach u c a chChar newChar d w.length p
    wNode = st.nextNodeId ∧ z = st.nextNodeId + 1 ∧ wNode ∉ st.activeNodes ∧ z ∉ st.activeNodes ∧
    cost ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + 8 ∧
    ∃ lN' lL' lC' lLO' lR',
      st'.CoreValidRep (Insert.insert p occ) (Insert.insert z (Insert.insert wNode pending))
        (fun x => if x = z then w else if x = wNode then pStr else label x)
        (fun x => if x = z then [p] else if x = wNode then [] else sufList x)
        lN' lL' lC' lLO' lR' ∧
      st'.ComTrieValid S (fun x => if x = z then w else if x = wNode then pStr else label x) := by
  dsimp only [ConcreteSTree.splitEdgeAttach]
  set w := (st.strArr p.1).toList.drop p.2
  set pStr := w.take d
  set wNode := st.nextNodeId
  set z := wNode + 1
  set occ' := Insert.insert p occ
  set label' : ℕ → List α := fun x => if x = z then w else if x = wNode then pStr else label x
  set sufList' : ℕ → List (ℕ × ℕ) :=
    fun x => if x = z then [p] else if x = wNode then [] else sufList x
  obtain ⟨hc, huc, hmid_uc⟩ := (hC.edges_spec u hu a c).mp hlk
  have hw_not : wNode ∉ st.activeNodes := fun hm => Nat.lt_irrefl wNode (hC.lt_next wNode hm)
  have hz_not : z ∉ st.activeNodes := fun hm => by have := hC.lt_next z hm; omega
  have hzw : z ≠ wNode := by omega
  have hw0 : wNode ≠ 0 := fun h => hw_not (h ▸ hC.root_mem)
  have hz0 : z ≠ 0 := fun h => hz_not (h ▸ hC.root_mem)
  have hwu : wNode ≠ u := fun h => hw_not (h ▸ hu)
  have hzu : z ≠ u := fun h => hz_not (h ▸ hu)
  have hwc : wNode ≠ c := fun h => hw_not (h ▸ hc)
  have hzc : z ≠ c := fun h => hz_not (h ▸ hc)
  have hpStr_len : pStr.length = d := by
    have h1 := hnew_ext.length_le; simp only [List.length_append, List.length_singleton, pStr,
      List.length_take] at h1 ⊢; omega
  have hdw : d < w.length := by
    have h1 := hnew_ext.length_le; simp only [List.length_append, List.length_singleton,
      hpStr_len] at h1; omega
  have hpu : pStr ≠ label u := fun h => by rw [h] at hpStr_len; omega
  have hp_ne_c : pStr ≠ label c := fun h => by rw [h] at hpStr_len; omega
  have hpStr_not_occ : ¬ IsOccNode st.strArr occ pStr := fun hm =>
    (hmid_uc pStr hm hup hpc).elim hpu hp_ne_c
  have hpNew_not_sub : ¬ OccSubstr st.strArr occ (pStr ++ [newChar]) := fun h =>
    hpStr_not_occ (Or.inr (Or.inr ⟨newChar, chChar, hne_ch, h,
      (hC.label_mem c hc).occSubstr.of_prefix hch_ext⟩))
  have hw_not_sub : ¬ OccSubstr st.strArr occ w := fun hw => hpNew_not_sub (hw.of_prefix hnew_ext)
  have hw_not_trie : ¬ IsActiveTrieNode S w := fun ht =>
    hw_not_sub (((occSubstr_activeOcc_iff hstr).mpr ht.isActiveSubstr).mono hsub)
  have hw_not_com : ¬ IsActiveComTrieNode S w := fun hc' =>
    hw_not_trie (mem_activeTrieNodes_iff.mp
      ((obs_suffix_tree_induced S).2.1
        ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hc'))))
  have hsub_iff : ∀ x, OccSubstr st.strArr occ' x ↔ OccSubstr st.strArr occ x ∨ x <+: w :=
    fun x => by
      simp only [occSubstr_iff, occ', Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨r, rfl | hro, hxr⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hxr
        · exact Or.inl (Or.inr ⟨r, hro, hxr⟩)
      · rintro ((rfl | ⟨r, hro, hxr⟩) | hxw)
        · exact Or.inl rfl
        · exact Or.inr ⟨r, Or.inr hro, hxr⟩
        · exact Or.inr ⟨p, Or.inl rfl, hxw⟩
  have hnode_iff : ∀ x, IsOccNode st.strArr occ' x ↔
      IsOccNode st.strArr occ x ∨ x = pStr ∨ x = w := fun x => by
    constructor
    · rintro (rfl | ⟨r, hr, hxr⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl (Or.inl rfl)
      · rcases Finset.mem_insert.mp hr with rfl | hro
        · exact Or.inr (Or.inr hxr.symm)
        · exact Or.inl (Or.inr (Or.inl ⟨r, hro, hxr⟩))
      · rcases (hsub_iff _).mp h1 with h1o | h1w <;> rcases (hsub_iff _).mp h2 with h2o | h2w
        · exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne, h1o, h2o⟩))
        · by_cases hxd : x.length ≤ d
          · by_cases hxeq : x = pStr
            · exact Or.inr (Or.inl hxeq)
            · have hlt : x.length < d := lt_of_le_of_ne hxd fun h =>
                hxeq ((List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans h2w)
                  (List.take_prefix d w) (by rw [hpStr_len]; omega)).eq_of_length
                    (by change x.length = pStr.length; rw [hpStr_len]; exact h))
              have h2p : x ++ [c₂] <+: pStr :=
                List.prefix_of_prefix_length_le h2w (List.take_prefix d w)
                  (by simp only [List.length_append, List.length_singleton]; omega)
              exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne, h1o,
                (hC.label_mem c hc).occSubstr.of_prefix (h2p.trans hpc)⟩))
          · exfalso
            have hpx : pStr ++ [newChar] <+: x :=
              List.prefix_of_prefix_length_le hnew_ext ((List.prefix_append _ _).trans h2w)
                (by simp [hpStr_len]; omega)
            exact hpNew_not_sub (h1o.of_prefix (hpx.trans (List.prefix_append x [c₁])))
        · by_cases hxd : x.length ≤ d
          · by_cases hxeq : x = pStr
            · exact Or.inr (Or.inl hxeq)
            · have hlt : x.length < d := lt_of_le_of_ne hxd fun h =>
                hxeq ((List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans h1w)
                  (List.take_prefix d w) (by rw [hpStr_len]; omega)).eq_of_length
                    (by change x.length = pStr.length; rw [hpStr_len]; exact h))
              have h1p : x ++ [c₁] <+: pStr :=
                List.prefix_of_prefix_length_le h1w (List.take_prefix d w)
                  (by simp only [List.length_append, List.length_singleton]; omega)
              exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne,
                (hC.label_mem c hc).occSubstr.of_prefix (h1p.trans hpc), h2o⟩))
          · exfalso
            have hpx : pStr ++ [newChar] <+: x :=
              List.prefix_of_prefix_length_le hnew_ext ((List.prefix_append _ _).trans h1w)
                (by simp [hpStr_len]; omega)
            exact hpNew_not_sub (h2o.of_prefix (hpx.trans (List.prefix_append x [c₂])))
        · exfalso
          obtain ⟨r₁, hr₁⟩ := h1w; obtain ⟨r₂, hr₂⟩ := h2w
          have hget : (x ++ [c₁] ++ r₁)[x.length]? = (x ++ [c₂] ++ r₂)[x.length]? := by
            rw [hr₁, hr₂]
          exact hne (by simpa [List.append_assoc] using hget)
    · rintro (ho | rfl | rfl)
      · exact ho.mono (Finset.subset_insert p occ)
      · exact Or.inr (Or.inr ⟨newChar, chChar, hne_ch, (hsub_iff _).mpr (Or.inr hnew_ext),
          (hsub_iff _).mpr (Or.inl ((hC.label_mem c hc).occSubstr.of_prefix hch_ext))⟩)
      · exact Or.inr (Or.inl ⟨p, Finset.mem_insert_self _ _, rfl⟩)
  have huc_p : label u ++ [a] <+: pStr :=
    List.prefix_of_prefix_length_le huc hpc (by simp [hpStr_len]; omega)
  have h2u : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have h2c_mem : 2 * c ∈ lC (2 * u) := (hC.lotChildren_mem u hu _).mpr (Or.inl ⟨a, c, hlk, rfl⟩)
  have h2w_not_N : 2 * wNode ∉ lN := by
    rw [hC.lotNodes_eq, Finset.mem_image]; rintro ⟨v, hv, hEq⟩; exact hw_not ((by omega : v =
      wNode) ▸ hv)
  have h2w_not_L : 2 * wNode ∉ lL := fun hm => by have := hC.lot_valid.leaves_odd _ hm; omega
  have h2z_not_N : 2 * z ∉ Insert.insert (2 * wNode) lN := by
    simp only [Finset.mem_insert, hC.lotNodes_eq, Finset.mem_image, not_or]
    exact ⟨by omega, fun ⟨v, hv, hEq⟩ => hz_not ((by omega : v = z) ▸ hv)⟩
  have h2z_not_L : 2 * z ∉ Insert.insert (2 * z + 1) lL := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, fun hm => by have := hC.lot_valid.leaves_odd _ hm; omega⟩
  have h2z1_not_N : 2 * z + 1 ∉ lN := fun hm => by have := hC.lot_valid.nodes_even _ hm; omega
  have h2z1_not_L : 2 * z + 1 ∉ lL := by
    rw [hC.lotLeaves_eq, Finset.mem_image]
    rintro ⟨v, hv, hEq⟩; exact hz_not ((by omega : v = z) ▸ (Finset.mem_filter.mp hv).1)
  obtain ⟨lC1, lLO1, lR1, hlot1, hlC1_other, hlC1_u, hlC1_w, _⟩ :=
    LeafOrderTree.splitEdgeAndAddLeaf_valid hC.lot_valid h2u h2c_mem h2w_not_N h2w_not_L (by omega)
      h2z1_not_N h2z1_not_L (by omega) (lot_parent_ok_of_edge hC hu hlk)
  have hw_ok1 : 2 * wNode = 0 ∨ (lC1 (2 * wNode)).length ≥ 2 := by
    right
    have hnd1 := (hlot1.sib (2 * wNode) (Finset.mem_insert_self _ _)).nodup
    have h1lt : 1 < (lC1 (2 * wNode)).toFinset.card := Finset.one_lt_card_iff.mpr
      ⟨2 * c, 2 * z + 1, List.mem_toFinset.mpr ((hlC1_w _).mpr (Or.inl rfl)),
        List.mem_toFinset.mpr ((hlC1_w _).mpr (Or.inr rfl)), by omega⟩
    rw [List.toFinset_card_of_nodup hnd1] at h1lt; omega
  have hlot2 := LeafOrderTree.wrapLeaf_valid hlot1 (Finset.mem_insert_self (2 * wNode) lN)
    ((hlC1_w _).mpr (Or.inr rfl)) (Finset.mem_insert_self _ _) h2z_not_N h2z_not_L (by omega) hw_ok1
  have hwf_u := hC.edges_wf u hu
  have hwf_w1 : BTree.IsWF 2 (BTree.insert 2 chChar c (.leaf : BTree α ℕ)) :=
    btree_isWF_leaf.insert chChar c
  have hwf_w : BTree.IsWF 2 (BTree.insert 2 newChar z (BTree.insert 2 chChar c .leaf)) :=
    hwf_w1.insert newChar z
  have hsz_ins_u : (BTree.insert 2 a wNode (st.edges u)).size = (st.edges u).size := by
    rw [BTree.size_insert hwf_u a wNode, hlk]; simp
  have hsz_w : (BTree.insert 2 newChar z (BTree.insert 2 chChar c (.leaf : BTree α ℕ))).size =
    2 := by
    simp [BTree.size_insert hwf_w1, BTree.lookup_insert btree_isWF_leaf, hne_ch,
      BTree.lookup_leaf, BTree.size_insert btree_isWF_leaf, BTree.size_leaf]
  have hcost_le := btree_insertQ_cost_le hwf_u a wNode
  obtain ⟨hin_w, hnot_com_w, hdes_w⟩ := split_inTrie_and_des hC hstr hsub hu hlk hup hpc hpu hp_ne_c
  refine ⟨rfl, rfl, hw_not, hz_not, by omega,
    Insert.insert (2 * z) (Insert.insert (2 * wNode) lN), Insert.insert (2 * z + 1) lL,
    (fun x => if x = 2 * z then [2 * z + 1]
      else if x = 2 * wNode then LeafOrderTree.listReplace (lC1 (2 * wNode)) (2 * z + 1) (2 * z)
      else lC1 x),
    (fun x => if x = 2 * z then lLO1 (2 * z + 1) else lLO1 x),
    (fun x => if x = 2 * z then 2 * lR1 (2 * wNode) + 1 else 2 * lR1 x), ?_, ?_⟩
  · exact {
      occ_bounds := fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hro
        · exact hp_bd
        · exact hC.occ_bounds r hro
      root_mem := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC.root_mem)
      numActive_eq := by
        have hz_not1 : z ∉ Insert.insert wNode st.activeNodes := by simp [hzw, hz_not]
        simp [Finset.card_insert_of_notMem hz_not1,
          Finset.card_insert_of_notMem hw_not, hC.numActive_eq]
      lt_next := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_nextNodeId, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · omega
        · omega
        · have := hC.lt_next v hvo; omega
      label_root := by simp [label', hz0.symm, hw0.symm, hC.label_root]
      depth_eq := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_depth, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simp [label']
        · simp [label', hzw.symm, hpStr_len]
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [label', hvz, hvw, hC.depth_eq v hvo]
      label_mem := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_strArr, Finset.mem_insert] at hv ⊢
        rw [hnode_iff]
        rcases hv with rfl | rfl | hvo
        · exact Or.inr (Or.inr (by simp [label']))
        · exact Or.inr (Or.inl (by simp [label', hzw.symm]))
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [label', hvz, hvw, ↓reduceIte]; exact Or.inl (hC.label_mem v hvo)
      label_inj := fun x hx y hy heq => by
        simp only [sufListPush_activeNodes, Finset.mem_insert] at hx hy
        rcases hx with rfl | rfl | hxo <;> rcases hy with rfl | rfl | hyo
        · rfl
        · exfalso; simp only [label', ↓reduceIte, hzw.symm] at heq
          have := congrArg List.length heq; rw [hpStr_len] at this; omega
        · exfalso
          have hyz : y ≠ z := fun h => hz_not (h ▸ hyo)
          have hyw : y ≠ wNode := fun h => hw_not (h ▸ hyo)
          simp only [label', ↓reduceIte, hyz, hyw] at heq
          exact hw_not_sub (heq ▸ (hC.label_mem y hyo).occSubstr)
        · exfalso; simp only [label', ↓reduceIte, hzw.symm] at heq
          have := congrArg List.length heq; rw [hpStr_len] at this; omega
        · rfl
        · exfalso
          have hyz : y ≠ z := fun h => hz_not (h ▸ hyo)
          have hyw : y ≠ wNode := fun h => hw_not (h ▸ hyo)
          simp only [label', hzw.symm, ↓reduceIte, hyz, hyw] at heq
          exact hpStr_not_occ (heq ▸ hC.label_mem y hyo)
        · exfalso
          have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [label', ↓reduceIte, hxz, hxw] at heq
          exact hw_not_sub (heq.symm ▸ (hC.label_mem x hxo).occSubstr)
        · exfalso
          have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [label', hzw.symm, ↓reduceIte, hxz, hxw] at heq
          exact hpStr_not_occ (heq.symm ▸ hC.label_mem x hxo)
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          have hyz : y ≠ z := fun h => hz_not (h ▸ hyo)
          have hyw : y ≠ wNode := fun h => hw_not (h ▸ hyo)
          simp only [label', hxz, hxw, hyz, hyw, ↓reduceIte] at heq
          exact hC.label_inj x hxo y hyo heq
      label_surj := fun x hx => by
        rcases (hnode_iff x).mp hx with hxo | rfl | rfl
        · obtain ⟨v, hvo, hveq⟩ := hC.label_surj x hxo
          have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvo),
            by simp [label', hvz, hvw, hveq]⟩
        · exact ⟨wNode, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            by simp [label', hzw.symm]⟩
        · exact ⟨z, Finset.mem_insert_self _ _, by simp [label']⟩
      edges_wf := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_edges, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simp [btree_isWF_leaf]
        · simp [hzw.symm, hwf_w]
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [hvz, hvw, ↓reduceIte]
          split_ifs with hvu
          · subst hvu; exact hwf_u.insert a wNode
          · exact hC.edges_wf v hvo
      edges_spec := fun x hx b v => by
        simp only [sufListPush_activeNodes, sufListPush_edges, sufListPush_strArr,
          Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hxo
        · simp only [↓reduceIte, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
          rintro (rfl | rfl | hvo) hpre
          · have := hpre.length_le; simp [label'] at this
          · have := hpre.length_le; simp [label', hzw.symm, hpStr_len] at this; omega
          · exfalso
            have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
            have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
            simp only [label', ↓reduceIte, hvz, hvw] at hpre
            exact hw_not_sub
              ((hC.label_mem v hvo).occSubstr.of_prefix ((List.prefix_append _ _).trans hpre))
        · simp only [hzw.symm, ↓reduceIte, BTree.lookup_insert hwf_w1,
            BTree.lookup_insert btree_isWF_leaf, BTree.lookup_leaf]
          by_cases hbn : b = newChar
          · subst b
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨Or.inl rfl, by simp [label', hzw.symm, hnew_ext], fun y hy hpy hyw => ?_⟩
              simp only [label', hzw.symm, ↓reduceIte] at hpy hyw ⊢
              rcases (hnode_iff y).mp hy with hyo | rfl | rfl
              · left
                by_contra hne
                have hlt : d < y.length := by
                  have := lt_of_le_of_ne hpy.length_le fun h => hne (hpy.eq_of_length h).symm
                  rw [hpStr_len] at this; exact this
                have hpn_y : pStr ++ [newChar] <+: y :=
                  List.prefix_of_prefix_length_le hnew_ext hyw (by simp [hpStr_len]; omega)
                exact hpNew_not_sub (hyo.occSubstr.of_prefix hpn_y)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro ⟨rfl | rfl | hvo, hpre, _⟩
              · rfl
              · exfalso; simp only [label', hzw.symm, ↓reduceIte] at hpre
                have := hpre.length_le; simp at this
              · exfalso
                have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                simp only [label', hzw.symm, hvz, hvw, ↓reduceIte] at hpre
                exact hpNew_not_sub ((hC.label_mem v hvo).occSubstr.of_prefix hpre)
          · simp only [hbn, ↓reduceIte]
            by_cases hbc : b = chChar
            · subst b
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨Or.inr (Or.inr hc), by simp [label', hzw.symm, hzc.symm, hwc.symm, hch_ext],
                  fun y hy hpy hyc => ?_⟩
                simp only [label', hzw.symm, hzc.symm, hwc.symm, ↓reduceIte] at hpy hyc ⊢
                rcases (hnode_iff y).mp hy with hyo | rfl | rfl
                · rcases hmid_uc y hyo (hup.trans hpy) hyc with h1 | h2
                  · exfalso; have := hpy.length_le; rw [h1, hpStr_len] at this; omega
                  · exact Or.inr h2
                · exact Or.inl rfl
                · exact absurd ((hC.label_mem c hc).occSubstr.of_prefix hyc) hw_not_sub
              · rintro ⟨rfl | rfl | hvo, hpre, hmid⟩
                · exfalso
                  simp only [label', hzw.symm, ↓reduceIte] at hpre
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hnew_ext
                  have hget : (pStr ++ [chChar] ++ r₁)[pStr.length]? =
                      (pStr ++ [newChar] ++ r₂)[pStr.length]? := by rw [hr₁, hr₂]
                  have hEq : chChar = newChar := by simpa [List.append_assoc] using hget
                  exact hne_ch hEq.symm
                · exfalso; simp only [label', hzw.symm, ↓reduceIte] at hpre
                  have := hpre.length_le; simp at this
                · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                  have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                  simp only [label', hzw.symm, hvz, hvw, ↓reduceIte] at hpre hmid
                  have huv : label u <+: label v := hup.trans ((List.prefix_append _ _).trans hpre)
                  have hne_uv : u ≠ v := fun h => by
                    have := (h ▸ (List.prefix_append _ _).trans hpre).length_le
                    rw [hpStr_len] at this; omega
                  obtain ⟨a', c', hlk', _, hc'v⟩ := hC.exists_child_prefix hu hvo huv hne_uv
                  have ha' : a' = a := by
                    obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'v
                    obtain ⟨r₂, hr₂⟩ := huc_p.trans ((List.prefix_append _ _).trans hpre)
                    have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
                        (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                    simpa [List.append_assoc] using hget
                  subst ha'
                  have hc'c : c' = c := Option.some.inj (hlk'.symm.trans hlk)
                  subst c'
                  rcases hmid (label c)
                    ((hnode_iff _).mpr (Or.inl (hC.label_mem c hc))) hpc hc'v with h1 | h2
                  · exact absurd h1.symm hp_ne_c
                  · exact hC.label_inj c hc v hvo h2
            · simp only [hbc, ↓reduceIte, reduceCtorEq, false_iff, not_and]
              rintro (rfl | rfl | hvo) hpre _
              · simp only [label', hzw.symm, ↓reduceIte] at hpre
                obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hnew_ext
                have hget : (pStr ++ [b] ++ r₁)[pStr.length]? =
                    (pStr ++ [newChar] ++ r₂)[pStr.length]? := by rw [hr₁, hr₂]
                exact hbn (by simpa [List.append_assoc] using hget)
              · simp only [label', hzw.symm, ↓reduceIte] at hpre
                have := hpre.length_le; simp at this
              · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                simp only [label', hzw.symm, hvz, hvw, ↓reduceIte] at hpre
                exact hpStr_not_occ (Or.inr (Or.inr ⟨b, chChar, hbc,
                  (hC.label_mem v hvo).occSubstr.of_prefix hpre,
                  (hC.label_mem c hc).occSubstr.of_prefix hch_ext⟩))
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [hxz, hxw, ↓reduceIte]
          by_cases hxu : x = u
          · subst x
            simp only [↓reduceIte, BTree.lookup_insert hwf_u]
            by_cases hba : b = a
            · subst b
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨Or.inr (Or.inl rfl), by simp [label', hzu.symm, hwu.symm, hzw.symm, huc_p],
                  fun y hy huy hyp => ?_⟩
                simp only [label', hzu.symm, hwu.symm, hzw.symm, ↓reduceIte] at huy hyp ⊢
                rcases (hnode_iff y).mp hy with hyo | rfl | rfl
                · rcases hmid_uc y hyo huy (hyp.trans hpc) with h1 | h2
                  · exact Or.inl h1
                  · exfalso; have := hyp.length_le; rw [h2, hpStr_len] at this; omega
                · exact Or.inr rfl
                · exfalso; have := hyp.length_le; rw [hpStr_len] at this; omega
              · rintro ⟨rfl | rfl | hvo, hpre, hmid⟩
                · exfalso
                  simp only [label', hzu.symm, hwu.symm, ↓reduceIte] at hpre hmid
                  rcases hmid pStr ((hnode_iff pStr).mpr (Or.inr (Or.inl rfl))) hup
                      (List.take_prefix d w) with h1 | h2
                  · exact hpu h1
                  · have := congrArg List.length h2; rw [hpStr_len] at this; omega
                · rfl
                · exfalso
                  have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                  have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                  simp only [label', hzu.symm, hwu.symm, hvz, hvw, ↓reduceIte] at hpre hmid
                  have hne_uv : u ≠ v := fun h => by have := (h ▸ hpre).length_le; simp at this
                  obtain ⟨a', c', hlk', _, hc'v⟩ :=
                    hC.exists_child_prefix hu hvo ((List.prefix_append _ _).trans hpre) hne_uv
                  have ha' : a' = a := by
                    obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'v
                    obtain ⟨r₂, hr₂⟩ := hpre
                    have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
                        (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                    simpa [List.append_assoc] using hget
                  subst ha'
                  have hc'c : c' = c := Option.some.inj (hlk'.symm.trans hlk)
                  subst hc'c
                  rcases hmid pStr ((hnode_iff pStr).mpr (Or.inr (Or.inl rfl))) hup
                      (hpc.trans hc'v) with h1 | h2
                  · exact hpu h1
                  · exact hpStr_not_occ (h2 ▸ hC.label_mem v hvo)
            · simp only [hba, ↓reduceIte, hC.edges_spec u hu b v]
              constructor
              · rintro ⟨hvo, hpre, hmid⟩
                have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                refine ⟨Or.inr (Or.inr hvo), by simp [label', hzu.symm, hwu.symm, hvz, hvw, hpre],
                  fun y hy huy hyv => ?_⟩
                simp only [label', hzu.symm, hwu.symm, hvz, hvw, ↓reduceIte] at huy hyv ⊢
                rcases (hnode_iff y).mp hy with hyo | rfl | rfl
                · exact hmid y hyo huy hyv
                · exfalso
                  have := edge_straddle_eq_of_split hC hu hlk hup hpc hpu hp_ne_c hu
                    ((hC.edges_spec u hu b v).mpr ⟨hvo, hpre, hmid⟩) huy hyv
                  exact hba this.2.2
                · exact absurd ((hC.label_mem v hvo).occSubstr.of_prefix hyv) hw_not_sub
              · rintro ⟨rfl | rfl | hvo, hpre, hmid⟩
                · exfalso
                  simp only [label', hzu.symm, hwu.symm, ↓reduceIte] at hpre
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := huc_p.trans (List.take_prefix d w)
                  have hget : (label u ++ [b] ++ r₁)[(label u).length]? =
                      (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                  exact hba (by simpa [List.append_assoc] using hget)
                · exfalso
                  simp only [label', hzu.symm, hwu.symm, hzw.symm, ↓reduceIte] at hpre
                  obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := huc_p
                  have hget : (label u ++ [b] ++ r₁)[(label u).length]? =
                      (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                  exact hba (by simpa [List.append_assoc] using hget)
                · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                  have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                  simp only [label', hzu.symm, hwu.symm, hvz, hvw, ↓reduceIte] at hpre hmid
                  exact ⟨hvo, hpre,
                    fun y hy huy hyv => hmid y ((hnode_iff y).mpr (Or.inl hy)) huy hyv⟩
          · simp only [hxu, ↓reduceIte, hC.edges_spec x hxo b v]
            constructor
            · rintro ⟨hvo, hpre, hmid⟩
              have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
              have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
              refine ⟨Or.inr (Or.inr hvo), by simp [label', hxz, hxw, hvz, hvw, hpre],
                fun y hy hxy hyv => ?_⟩
              simp only [label', hxz, hxw, hvz, hvw, ↓reduceIte] at hxy hyv ⊢
              rcases (hnode_iff y).mp hy with hyo | rfl | rfl
              · exact hmid y hyo hxy hyv
              · exfalso
                have := edge_straddle_eq_of_split hC hu hlk hup hpc hpu hp_ne_c hxo
                  ((hC.edges_spec x hxo b v).mpr ⟨hvo, hpre, hmid⟩) hxy hyv
                exact hxu this.1
              · exact absurd ((hC.label_mem v hvo).occSubstr.of_prefix hyv) hw_not_sub
            · rintro ⟨rfl | rfl | hvo, hpre, hmid⟩
              · exfalso
                simp only [label', hxz, hxw, ↓reduceIte] at hpre hmid
                have hxw_p : label x <+: w := (List.prefix_append _ _).trans hpre
                have hxd_le : (label x).length ≤ d := by
                  by_contra hgt
                  have hpx : pStr ++ [newChar] <+: label x :=
                    List.prefix_of_prefix_length_le hnew_ext hxw_p (by simp [hpStr_len]; omega)
                  exact hpNew_not_sub ((hC.label_mem x hxo).occSubstr.of_prefix hpx)
                have hxp : label x <+: pStr :=
                  List.prefix_of_prefix_length_le hxw_p (List.take_prefix d w)
                    (by rw [hpStr_len]; exact hxd_le)
                rcases hmid pStr ((hnode_iff pStr).mpr (Or.inr (Or.inl rfl)))
                    hxp (List.take_prefix d w) with h1 | h2
                · exact hpStr_not_occ (h1 ▸ hC.label_mem x hxo)
                · have := congrArg List.length h2; rw [hpStr_len] at this; omega
              · exfalso
                simp only [label', hxz, hxw, hzw.symm, ↓reduceIte] at hpre hmid
                have hxp : label x <+: pStr := (List.prefix_append _ _).trans hpre
                have hlen_x : (label x).length < d := by
                  have := hpre.length_le; rw [hpStr_len] at this; simp at this; omega
                by_cases hle : (label x).length ≤ (label u).length
                · have hxu_p : label x <+: label u := List.prefix_of_prefix_length_le hxp hup hle
                  rcases hmid (label u)
                    ((hnode_iff _).mpr (Or.inl (hC.label_mem u hu))) hxu_p hup with h1 | h2
                  · exact hxu (hC.label_inj x hxo u hu h1.symm)
                  · exact hpu h2.symm
                · have hux_p : label u <+: label x :=
                  List.prefix_of_prefix_length_le hup hxp (by omega)
                  rcases hmid_uc (label x) (hC.label_mem x hxo) hux_p (hxp.trans hpc) with h1 | h2
                  · exact hxu (hC.label_inj x hxo u hu h1)
                  · rw [h2] at hlen_x; omega
              · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
                have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
                simp only [label', hxz, hxw, hvz, hvw, ↓reduceIte] at hpre hmid
                exact ⟨hvo, hpre,
                  fun y hy hxy hyv => hmid y ((hnode_iff y).mpr (Or.inl hy)) hxy hyv⟩
      parent_root := by
        have hc0 : c ≠ 0 := fun h => by
          have := huc.length_le; rw [h, hC.label_root] at this; simp at this
        simp [hz0.symm, hw0.symm, hc0.symm, hC.parent_root]
      parent_spec := fun v hv hv0 => by
        simp only [sufListPush_activeNodes, sufListPush_parent, sufListPush_edges,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · exact ⟨wNode, Or.inr (Or.inl rfl), newChar, by simp,
            by simp [hzw.symm, BTree.lookup_insert hwf_w1]⟩
        · exact ⟨u, Or.inr (Or.inr hu), a, by simp [hzw.symm],
            by simp [hzu.symm, hwu.symm, BTree.lookup_insert hwf_u]⟩
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          by_cases hvc : v = c
          · subst hvc
            exact ⟨wNode, Or.inr (Or.inl rfl), chChar, by simp [hvz, hvw],
              by simp [hzw.symm, BTree.lookup_insert hwf_w1, hne_ch.symm,
                BTree.lookup_insert btree_isWF_leaf]⟩
          · obtain ⟨q, hqo, b, hpar, hlk_q⟩ := hC.parent_spec v hvo hv0
            have hqz : q ≠ z := fun h => hz_not (h ▸ hqo)
            have hqw : q ≠ wNode := fun h => hw_not (h ▸ hqo)
            refine ⟨q, Or.inr (Or.inr hqo), b, by simp [hvz, hvw, hvc, hpar], ?_⟩
            simp only [hqz, hqw, ↓reduceIte]
            by_cases hqu : q = u
            · subst hqu
              have hba : b ≠ a := fun h => by
                rw [h, hlk] at hlk_q; exact hvc (Option.some.inj hlk_q).symm
              simp [BTree.lookup_insert hwf_u, hba, hlk_q]
            · simp [hqu, hlk_q]
      slink_root := by simp [hz0.symm, hw0.symm, hC.slink_root]
      slink_spec := fun v hv hv0 hvp => by
        simp only [sufListPush_activeNodes, sufListPush_slink, Finset.mem_insert] at hv ⊢
        have hvz : v ≠ z := fun h => hvp (h ▸ Finset.mem_insert_self _ _)
        have hvw : v ≠ wNode :=
          fun h => hvp (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hvo : v ∈ st.activeNodes := (hv.resolve_left hvz).resolve_left hvw
        have hnot : v ∉ pending := fun hm =>
          hvp (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
        obtain ⟨sv, hsv, hsl, hlab⟩ := hC.slink_spec v hvo hv0 hnot
        have hsvz : sv ≠ z := fun h => hz_not (h ▸ hsv)
        have hsvw : sv ≠ wNode := fun h => hw_not (h ▸ hsv)
        exact ⟨sv, Or.inr (Or.inr hsv), by simp [hvz, hvw, hsl],
          by simp [label', hvz, hvw, hsvz, hsvw, hlab]⟩
      sufDLL := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_sufHead, sufListPush_sufPrev,
          sufListPush_sufNext, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simpa [sufList'] using (IsSufDLL.nil st.sufPrev st.sufNext).push (List.not_mem_nil (a :=
          p))
        · simp only [sufList', hzw.symm, ↓reduceIte, or_true]
          exact IsSufDLL.nil _ _
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [sufList', hvz, hvw, ↓reduceIte, or_self]
          refine (hC.sufDLL v hvo).congr rfl (fun y hy => ?_) (fun y hy => ?_)
          · have hyp : y ≠ p := fun h => hp_not ((hC.sufList_mem v hvo p).mp (h ▸ hy)).1
            simp [hyp]
          · have hyp : y ≠ p := fun h => hp_not ((hC.sufList_mem v hvo p).mp (h ▸ hy)).1
            simp [hyp]
      sufCount_eq := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_sufCount, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simp [sufList']
        · simp [sufList', hzw.symm]
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [sufList', hvz, hvw, hC.sufCount_eq v hvo]
      sufList_mem := fun v hv r => by
        simp only [sufListPush_activeNodes, sufListPush_strArr, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simp only [sufList', label', ↓reduceIte, List.mem_singleton, occ', Finset.mem_insert]
          exact ⟨fun h => ⟨Or.inl h, by rw [h]⟩,
            fun ⟨hr, hstr⟩ => hr.elim id fun hro => absurd (Or.inr ⟨r, hro,
              hstr ▸ List.prefix_rfl⟩) hw_not_sub⟩
        · simp only [sufList', label', hzw.symm, ↓reduceIte, List.not_mem_nil, false_iff, occ',
            Finset.mem_insert, not_and]
          rintro (rfl | hro) hstr
          · have hEq : w.length = d := by
              have hlen := congrArg List.length hstr
              rw [hpStr_len] at hlen; exact hlen
            omega
          · exact hpStr_not_occ (Or.inr (Or.inl ⟨r, hro, hstr⟩))
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [sufList', label', hvz, hvw, ↓reduceIte, hC.sufList_mem v hvo r, occ',
            Finset.mem_insert]
          exact ⟨fun ⟨hro, hstr⟩ => ⟨Or.inr hro, hstr⟩,
            fun ⟨hr, hstr⟩ => hr.elim (fun hrp => by
              rw [hrp] at hstr
              have hweq : w = label v := hstr
              exact absurd (hweq ▸ (hC.label_mem v hvo).occSubstr) hw_not_sub)
              (fun hro => ⟨hro, hstr⟩)⟩
      totalSuf_eq := by
        simp only [sufListPush_totalSufEntries, hC.totalSuf_eq, occ',
          Finset.card_insert_of_notMem hp_not]
      lot_valid := hlot2
      lotNodes_eq := by simp [Finset.image_insert, hC.lotNodes_eq]
      lotLeaves_eq := by
        ext y
        simp only [sufListPush_activeNodes, sufListPush_sufCount, Finset.mem_insert,
          hC.lotLeaves_eq, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨v, ⟨hvo, hpos⟩, rfl⟩)
          · exact ⟨z, ⟨Or.inl rfl, by simp⟩, rfl⟩
          · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
            have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
            exact ⟨v, ⟨Or.inr (Or.inr hvo), by simp [hvz, hvw, hpos]⟩, rfl⟩
        · rintro ⟨v, ⟨rfl | rfl | hvo, hpos⟩, rfl⟩
          · exact Or.inl rfl
          · simp [hzw.symm] at hpos
          · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
            have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
            simp only [hvz, hvw, or_self, ↓reduceIte] at hpos
            exact Or.inr ⟨v, ⟨hvo, hpos⟩, rfl⟩
      lotChildren_mem := fun x hx y => by
        simp only [sufListPush_activeNodes, sufListPush_edges, sufListPush_sufCount,
          Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hxo
        · simp [BTree.lookup_leaf]
        · simp only [show 2 * wNode ≠ 2 * z by omega, ↓reduceIte, hzw.symm, or_true]
          have hnd1 := (hlot1.sib (2 * wNode) (Finset.mem_insert_self _ _)).nodup
          rw [LeafOrderTree.mem_listReplace_iff hnd1 ((hlC1_w _).mpr (Or.inr rfl)), hlC1_w]
          simp only [BTree.lookup_insert hwf_w1, BTree.lookup_insert btree_isWF_leaf,
            BTree.lookup_leaf, lt_self_iff_false, false_and, or_false]
          constructor
          · rintro (rfl | ⟨rfl | rfl, hne⟩)
            · exact ⟨newChar, z, by simp, rfl⟩
            · exact ⟨chChar, c, by simp [hne_ch.symm], rfl⟩
            · exact absurd rfl hne
          · rintro ⟨b, v, hlk_b, rfl⟩
            by_cases hbn : b = newChar
            · subst hbn; simp only [↓reduceIte,
              Option.some.injEq] at hlk_b; subst hlk_b; exact Or.inl rfl
            · simp only [hbn, ↓reduceIte] at hlk_b
              by_cases hbc : b = chChar
              · subst hbc; simp only [↓reduceIte, Option.some.injEq] at hlk_b; subst hlk_b
                exact Or.inr ⟨Or.inl rfl, by omega⟩
              · simp [hbc] at hlk_b
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [show 2 * x ≠ 2 * z by omega, show 2 * x ≠ 2 * wNode by omega,
            ↓reduceIte, hxz, hxw, or_self]
          by_cases hxu : x = u
          · subst x
            simp only [↓reduceIte]
            have hnd_u := (hC.lot_valid.sib (2 * u) h2u).nodup
            rw [hlC1_u, LeafOrderTree.mem_listReplace_iff hnd_u h2c_mem, hC.lotChildren_mem u hu]
            simp only [BTree.lookup_insert hwf_u]
            constructor
            · rintro (rfl | ⟨⟨b, v, hlk_b, rfl⟩ | ⟨hpos, rfl⟩, hne⟩)
              · exact Or.inl ⟨a, wNode, by simp, rfl⟩
              · have hba : b ≠ a := fun h => by
                  rw [h, hlk] at hlk_b; exact hne (congrArg (2 * ·) (Option.some.inj hlk_b).symm)
                exact Or.inl ⟨b, v, by simp [hba, hlk_b], rfl⟩
              · exact Or.inr ⟨hpos, rfl⟩
            · rintro (⟨b, v, hlk_b, rfl⟩ | ⟨hpos, rfl⟩)
              · by_cases hba : b = a
                · subst b; simp only [↓reduceIte,
                  Option.some.injEq] at hlk_b; subst hlk_b; exact Or.inl rfl
                · simp only [hba, ↓reduceIte] at hlk_b
                  have hvc : v ≠ c := fun h => by
                    subst v
                    have hp1 := ((hC.edges_spec u hu b c).mp hlk_b).2.1
                    obtain ⟨r₁, hr₁⟩ := hp1; obtain ⟨r₂, hr₂⟩ := huc
                    have hget : (label u ++ [b] ++ r₁)[(label u).length]? =
                        (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                    exact hba (by simpa [List.append_assoc] using hget)
                  exact Or.inr ⟨Or.inl ⟨b, v, hlk_b, rfl⟩, by omega⟩
              · exact Or.inr ⟨Or.inr ⟨hpos, rfl⟩, by omega⟩
          · simp only [hxu, ↓reduceIte]
            have h2x : 2 * x ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨x, hxo, rfl⟩
            rw [hlC1_other (2 * x) h2x (by omega), hC.lotChildren_mem x hxo y]
      numEdges_eq := by
        have hz_not1 : z ∉ Insert.insert wNode st.activeNodes := by simp [hzw, hz_not]
        simp only [sufListPush_numEdges, sufListPush_activeNodes, sufListPush_edges,
          Finset.sum_insert hz_not1, Finset.sum_insert hw_not, ↓reduceIte, BTree.size_leaf,
          Nat.zero_add, hzw.symm, hsz_w]
        have hsum : ∑ v ∈ st.activeNodes, (if v = z then (BTree.leaf : BTree α ℕ)
            else if v = wNode then BTree.insert 2 newChar z (BTree.insert 2 chChar c .leaf)
            else if v = u then BTree.insert 2 a wNode (st.edges u) else st.edges v).size =
            ∑ v ∈ st.activeNodes, (st.edges v).size := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvz : v ≠ z := fun h => hz_not (h ▸ hv)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hv)
          simp only [hvz, hvw, ↓reduceIte]
          split_ifs with hvu
          · subst hvu; exact hsz_ins_u
          · rfl
        rw [hsum, hC.numEdges_eq]; omega
    }
  · exact {
      strNode_spec := fun j hj => by
        obtain ⟨hn, hl⟩ := hT.strNode_spec j hj
        have hnz : st.strNode j ≠ z := fun h => hz_not (h ▸ hn)
        have hnw : st.strNode j ≠ wNode := fun h => hw_not (h ▸ hn)
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hn),
          by simp [label', hnz, hnw, hl]⟩
      strId_spec := fun v hv j => by
        simp only [sufListPush_activeNodes, sufListPush_strId, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simp only [true_or, ↓reduceIte, reduceCtorEq, false_iff, label', not_and]
          intro hj hEq; exact hw_not_trie (Or.inr ⟨j, hj, hEq ▸ List.prefix_rfl⟩)
        · simp only [or_true, ↓reduceIte, reduceCtorEq, false_iff, label', hzw.symm, not_and]
          intro hj hEq; exact hnot_com_w (Or.inr (Or.inl ⟨j, hj, hEq.symm⟩))
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [hvz, hvw, label', hT.strId_spec v hvo j]
      inTrie_spec := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_inTrie, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simp [label', hw_not_trie]
        · simp [label', hzw.symm, hT.inTrie_spec c hc, hin_w]
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [hvz, hvw, label', hT.inTrie_spec v hvo]
      desPtr_spec := fun v hv hin => by
        simp only [sufListPush_activeNodes, sufListPush_inTrie, sufListPush_desPtr,
          Finset.mem_insert] at hv hin ⊢
        rcases hv with rfl | rfl | hvo
        · simp at hin
        · simp only [hzw.symm, ↓reduceIte, label'] at hin ⊢
          obtain ⟨hd, hdl⟩ := hT.desPtr_spec c hc hin
          have hdz : st.desPtr c ≠ z := fun h => hz_not (h ▸ hd)
          have hdw : st.desPtr c ≠ wNode := fun h => hw_not (h ▸ hd)
          exact ⟨Or.inr (Or.inr hd), by simp [hdz, hdw, hdl, hdes_w ((hT.inTrie_spec c hc).mp hin)]⟩
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [hvz, hvw, ↓reduceIte] at hin ⊢
          obtain ⟨hd, hdl⟩ := hT.desPtr_spec v hvo hin
          have hdz : st.desPtr v ≠ z := fun h => hz_not (h ▸ hd)
          have hdw : st.desPtr v ≠ wNode := fun h => hw_not (h ▸ hd)
          exact ⟨Or.inr (Or.inr hd), by simp [label', hvz, hvw, hdz, hdw, hdl]⟩
      comEdges_wf := fun v hv => by
        simp only [sufListPush_activeNodes, sufListPush_comEdges, Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simp [btree_isWF_leaf]
        · simp [btree_isWF_leaf]
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp [hvz, hvw, hT.comEdges_wf v hvo]
      comEdges_spec := fun x hx b v => by
        simp only [sufListPush_activeNodes, sufListPush_comEdges, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hxo
        · simp [BTree.lookup_leaf, label', hw_not_com]
        · simp [BTree.lookup_leaf, label', hzw.symm, hnot_com_w]
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [hxz, hxw, or_self, ↓reduceIte, label', hT.comEdges_spec x hxo b v]
          constructor
          · rintro ⟨hxc, hvo, hvc, hpre, hmid⟩
            have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
            have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
            exact ⟨hxc, Or.inr (Or.inr hvo), by simp [hvz, hvw, hvc], by simp [hvz, hvw, hpre],
              by simpa [hvz, hvw] using hmid⟩
          · rintro ⟨hxc, rfl | rfl | hvo, hvc, hpre, hmid⟩
            · simp only [↓reduceIte] at hvc; exact absurd hvc hw_not_com
            · simp only [hzw.symm, ↓reduceIte] at hvc; exact absurd hvc hnot_com_w
            · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
              have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
              simp only [hvz, hvw, ↓reduceIte] at hvc hpre hmid
              exact ⟨hxc, hvo, hvc, hpre, hmid⟩
      comParent_root := by simp [hz0.symm, hw0.symm, hT.comParent_root]
      comParent_spec := fun v hv hv0 hvc => by
        simp only [sufListPush_activeNodes, sufListPush_comParent, sufListPush_comEdges,
          Finset.mem_insert] at hv ⊢
        rcases hv with rfl | rfl | hvo
        · simp only [label', ↓reduceIte] at hvc; exact absurd hvc hw_not_com
        · simp only [label', hzw.symm, ↓reduceIte] at hvc; exact absurd hvc hnot_com_w
        · have hvz : v ≠ z := fun h => hz_not (h ▸ hvo)
          have hvw : v ≠ wNode := fun h => hw_not (h ▸ hvo)
          simp only [label', hvz, hvw, or_self, ↓reduceIte] at hvc ⊢
          obtain ⟨q, hqo, b, hcp, hlk_q⟩ := hT.comParent_spec v hvo hv0 hvc
          have hqz : q ≠ z := fun h => hz_not (h ▸ hqo)
          have hqw : q ≠ wNode := fun h => hw_not (h ▸ hqo)
          exact ⟨q, Or.inr (Or.inr hqo), b, hcp, by simp [hqz, hqw, hlk_q]⟩
      comEdges_nonCom := fun x hx hnc => by
        simp only [sufListPush_activeNodes, sufListPush_comEdges, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | rfl | hxo
        · simp
        · simp
        · have hxz : x ≠ z := fun h => hz_not (h ▸ hxo)
          have hxw : x ≠ wNode := fun h => hw_not (h ▸ hxo)
          simp only [hxz, hxw, or_self, ↓reduceIte, label'] at hnc ⊢
          exact hT.comEdges_nonCom x hxo hnc
      numComEdges_eq := by
        have hz_not1 : z ∉ Insert.insert wNode st.activeNodes := by simp [hzw, hz_not]
        simp only [sufListPush_numComEdges, sufListPush_activeNodes, sufListPush_comEdges,
          Finset.sum_insert hz_not1, Finset.sum_insert hw_not, true_or, or_true, ↓reduceIte,
          BTree.size_leaf, Nat.zero_add]
        rw [hT.numComEdges_eq]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvz : v ≠ z := fun h => hz_not (h ▸ hv)
        have hvw : v ≠ wNode := fun h => hw_not (h ▸ hv)
        simp [hvz, hvw]
    }

end InsertOps

end Papers.arxiv_2407_17814
