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

public import Papers.arxiv_2407_17814.SuffixTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Worst-Case `O(|S_i| + |ℱ_i^{≥ ℓ}|)` Forward Overlap Queries on `ConcreteSTree` (Section 6.1)

Suffix-link climb + Algorithm-1 marked DFS directly over the induced `ComTrie(𝒮)` stored inside
`ConcreteSTree` (`main.tex:876–892`), computing exact `ℱ_i^{≥ ℓ}` in worst-case
`O(|S_i| + |ℱ_i^{≥ ℓ}|)` operations.

## Main definitions

* `STreeQueryState`: mutable DFS traversal state (marked set, visited set, reported overlaps,
  exact operation cost).
* `ConcreteSTree.collectSlinkChain`: climbs suffix links from `strNode i` while `depth ≥ ℓ`,
  filtering by `inTrie`.
* `ConcreteSTree.comDfsSubtree`, `ConcreteSTree.comQueryFromChainAux`, `ConcreteSTree.queryForward`:
  Algorithm-1 marked DFS over `st.comEdges`.

## Main results

* `ConcreteSTree.Valid.queryForward_spec`: `st.queryForward i ℓ` returns exact
  `S.forwardOverlapsBounded i ℓ` in worst-case `≤ 4 * |reported| + 5 * |S_i| + 15` operations.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section ForwardQuery

variable {α : Type} [LinearOrder α]

/-- Mutable traversal state for Algorithm-1 marked DFS directly over `ConcreteSTree.comEdges`. -/
structure STreeQueryState where
  /-- Set of marked `ComTrie` node ids (`M`). -/
  marked : Finset ℕ
  /-- Set of all `ComTrie` node ids visited during DFS (`V`). -/
  visited : Finset ℕ
  /-- Reported triples `(i, j, |lspo(S_i, S_j)|)`. -/
  reported : Finset (ℕ × ℕ × ℕ)
  /-- Exact operation count. -/
  cost : ℕ

/-- Climb suffix links from `v` while `depth v ≥ ℓ`, collecting `(depth v, desPtr v)` for every
node with `inTrie v = true` (`main.tex:876–889`). -/
@[expose] def ConcreteSTree.collectSlinkChain (st : ConcreteSTree α) (ℓ : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | 0, _ => ([], 1)
  | fuel + 1, v =>
    if st.depth v < ℓ then ([], 1)
    else
      let head := if st.inTrie v then [(st.depth v, st.desPtr v)] else []
      if v = 0 then (head, 2)
      else
        match st.slink v with
        | none => (head, 2)
        | some sv =>
          let (rest, c) := st.collectSlinkChain ℓ fuel sv
          (head ++ rest, c + 2)

/-- Marked subtree DFS over `st.comEdges` from `ComTrie` node `u`, reporting `(i, j, depth)` for
every active string endpoint `j` in the unmarked subtree rooted at `u` (`main.tex:642–646`). -/
@[expose] def ConcreteSTree.comDfsSubtree (st : ConcreteSTree α) (i depth : ℕ) :
    ℕ → ℕ → STreeQueryState → STreeQueryState
  | 0, _, qst => qst
  | fuel + 1, u, qst =>
    let qst1 : STreeQueryState := {
      marked := qst.marked
      visited := Insert.insert u qst.visited
      reported := match st.strId u with
        | some j => Insert.insert (i, j, depth) qst.reported
        | none => qst.reported
      cost := qst.cost + 1
    }
    (st.comEdges u).toList.foldl (fun acc kv =>
      if kv.2 ∈ acc.marked then
        { acc with cost := acc.cost + 1 }
      else
        st.comDfsSubtree i depth fuel kv.2 { acc with cost := acc.cost + 1 }) qst1

/-- Algorithm-1 outer loop over a decreasing-depth `(depth, desNode)` chain. -/
@[expose] def ConcreteSTree.comQueryFromChainAux (st : ConcreteSTree α) (i dfsFuel : ℕ) :
    List (ℕ × ℕ) → STreeQueryState → STreeQueryState
  | [], qst => qst
  | (depth, u) :: rest, qst =>
    if u ∈ qst.marked then
      st.comQueryFromChainAux i dfsFuel rest { qst with cost := qst.cost + 1 }
    else
      let qst1 := st.comDfsSubtree i depth dfsFuel u { qst with cost := qst.cost + 1 }
      let qst2 := { qst1 with marked := Insert.insert u qst1.marked, cost := qst1.cost + 1 }
      st.comQueryFromChainAux i dfsFuel rest qst2

/-- **Forward overlap query (`main.tex:876–892`)**: given active string id `i` and length threshold
`ℓ`, computes `ℱ_i^{≥ ℓ}` in worst-case `O(|S_i| + |ℱ_i^{≥ ℓ}|)` time directly on `ConcreteSTree`.
-/
@[expose] def ConcreteSTree.queryForward (st : ConcreteSTree α) (i ℓ : ℕ) :
    Finset (ℕ × ℕ × ℕ) × ℕ :=
  let v₀ := st.strNode i
  let (chain, cChain) := st.collectSlinkChain ℓ (st.depth v₀ + 1) v₀
  let qst := st.comQueryFromChainAux i (st.numActiveNodes + 1) chain ⟨∅, ∅, ∅, 0⟩
  (qst.reported, cChain + qst.cost + qst.marked.card + 1)

private theorem comTrie_exists_child_prefix
    {S : ActiveSet α} {st : ConcreteSTree α} {label sufList lN lL lC lLO lR}
    (hC : st.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label) (hstr : ∀ j, (st.strArr j).toList = S.strOf j)
    {u w : ℕ} (hu : u ∈ st.activeNodes) (hw : w ∈ st.activeNodes)
    (hu_com : IsActiveComTrieNode S (label u)) (hw_com : IsActiveComTrieNode S (label w))
    (huw : label u <+: label w) (hne : u ≠ w) :
    ∃ c v, BTree.lookup c (st.comEdges u) = some v ∧ v ∈ st.activeNodes ∧
      IsActiveComTrieNode S (label v) ∧ label v <+: label w := by
  classical
  have hlt : (label u).length < (label w).length :=
    lt_of_le_of_ne huw.length_le fun hlen =>
      hne (hC.label_inj u hu w hw (huw.eq_of_length hlen))
  let S_mid := st.activeNodes.filter fun x =>
    IsActiveComTrieNode S (label x) ∧ label u <+: label x ∧ label x <+: label w ∧
      (label u).length < (label x).length
  have hS_ne : S_mid.Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨hw, hw_com, huw, List.prefix_rfl, hlt⟩⟩
  obtain ⟨v, hv_mem, hv_min⟩ := S_mid.exists_min_image (fun x => (label x).length) hS_ne
  have hv_f := Finset.mem_filter.mp hv_mem
  have hv_act : v ∈ st.activeNodes := hv_f.1
  obtain ⟨hv_com, huv, hvw, hlt_v⟩ := hv_f.2
  set c := (label v)[(label u).length]'hlt_v
  have huc : label u ++ [c] <+: label v := by
    have h1 := List.take_succ_eq_append_getElem (l := label v) (i := (label u).length) hlt_v
    have htk : (label v).take (label u).length = label u := by
      obtain ⟨r, hr⟩ := huv; rw [← hr]; simp
    rw [htk] at h1; rw [← h1]; exact List.take_prefix _ _
  refine ⟨c, v, (hT.comEdges_spec u hu c v).mpr
    ⟨hu_com, hv_act, hv_com, huc, fun z hz huz hzv => ?_⟩, hv_act, hv_com, hvw⟩
  by_cases hzu : z = label u
  · exact Or.inl hzu
  · right
    have hlt_z : (label u).length < z.length :=
      lt_of_le_of_ne huz.length_le fun hlen => hzu (huz.eq_of_length hlen).symm
    have hz_stree : IsSTreeNode S z :=
      (mem_streeInducedTrieNodes_iff.mp
        ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hz))).1
    obtain ⟨x, hx_act, hx_eq⟩ := hC.label_surj z
      ((isOccNode_activeOcc_iff (fun j _ => hstr j)).mpr hz_stree)
    have hx_in : x ∈ S_mid := Finset.mem_filter.mpr
      ⟨hx_act, hx_eq ▸ hz, hx_eq ▸ huz, hx_eq ▸ hzv.trans hvw, hx_eq ▸ hlt_z⟩
    have hle := hv_min x hx_in
    rw [hx_eq] at hle
    exact hzv.eq_of_length (Nat.le_antisymm hzv.length_le hle)

private def comSubtreeCard (st : ConcreteSTree α) (label : ℕ → List α) (u : ℕ) : ℕ :=
  (st.activeNodes.filter fun w => label u <+: label w).card

private theorem comSubtreeCard_le (st : ConcreteSTree α) (label : ℕ → List α) (u : ℕ) :
    comSubtreeCard st label u ≤ st.activeNodes.card :=
  Finset.card_filter_le _ _

private theorem comSubtreeCard_child_lt
    {S : ActiveSet α} {st : ConcreteSTree α} {label}
    (hT : st.ComTrieValid S label) {u ch : ℕ} {c : α}
    (hu : u ∈ st.activeNodes) (hlk : BTree.lookup c (st.comEdges u) = some ch) :
    comSubtreeCard st label ch < comSubtreeCard st label u := by
  obtain ⟨_, hch, _, huc, _⟩ := (hT.comEdges_spec u hu c ch).mp hlk
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, fun heq => ?_⟩)
  · have hwf := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwf.1, ((List.prefix_append _ _).trans huc).trans hwf.2⟩
  · have hu_in : u ∈ st.activeNodes.filter fun w => label ch <+: label w := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨hu, List.prefix_rfl⟩
    have h1 := (Finset.mem_filter.mp hu_in).2.length_le
    have h2 := huc.length_le; simp at h2; omega

private def STreeUnmarkedReach (S : ActiveSet α) (st : ConcreteSTree α) (label : ℕ → List α)
    (M : Finset ℕ) (u w : ℕ) : Prop :=
  w ∈ st.activeNodes ∧ IsActiveComTrieNode S (label w) ∧ label u <+: label w ∧
    ∀ m ∈ M, m ∈ st.activeNodes → label u <+: label m → ¬ label m <+: label w

private theorem streeUnmarkedReach_disjoint_children
    {S : ActiveSet α} {st : ConcreteSTree α} {label} (hT : st.ComTrieValid S label)
    {M : Finset ℕ} {u c₁ c₂ : ℕ} {a₁ a₂ : α} (hu : u ∈ st.activeNodes)
    (h1 : BTree.lookup a₁ (st.comEdges u) = some c₁)
    (h2 : BTree.lookup a₂ (st.comEdges u) = some c₂) (hne : a₁ ≠ a₂) {w : ℕ}
    (hr1 : STreeUnmarkedReach S st label M c₁ w) (hr2 : STreeUnmarkedReach S st label M c₂ w) :
    False := by
  have hp1 := ((hT.comEdges_spec u hu a₁ c₁).mp h1).2.2.2.1.trans hr1.2.2.1
  have hp2 := ((hT.comEdges_spec u hu a₂ c₂).mp h2).2.2.2.1.trans hr2.2.2.1
  obtain ⟨r₁, hr₁⟩ := hp1; obtain ⟨r₂, hr₂⟩ := hp2
  have hget : (label u ++ [a₁] ++ r₁)[(label u).length]? =
      (label u ++ [a₂] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
  exact hne (by simpa [List.append_assoc] using hget)

private theorem streeUnmarkedReach_of_child
    {S : ActiveSet α} {st : ConcreteSTree α} {label sufList lN lL lC lLO lR}
    (hC : st.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    {M : Finset ℕ} (hM_com : ∀ m ∈ M, m ∈ st.activeNodes ∧ IsActiveComTrieNode S (label m))
    {u ch w : ℕ} {a : α} (hu : u ∈ st.activeNodes) (huM : u ∉ M)
    (hlk : BTree.lookup a (st.comEdges u) = some ch) :
    STreeUnmarkedReach S st label M ch w → STreeUnmarkedReach S st label M u w := by
  rintro ⟨hw, hw_com, hchw, hnom⟩
  obtain ⟨_, hch, _, huc, hmid⟩ := (hT.comEdges_spec u hu a ch).mp hlk
  refine ⟨hw, hw_com, ((List.prefix_append _ _).trans huc).trans hchw,
    fun m hm hm_act hum hmw => ?_⟩
  have hcm : label ch <+: label m := by
    have hmu : m ≠ u := fun h => huM (h ▸ hm)
    by_cases hle : (label m).length ≤ (label ch).length
    · have hmc : label m <+: label ch := List.prefix_of_prefix_length_le hmw hchw hle
      rcases hmid (label m) (hM_com m hm).2 hum hmc with h1 | h2
      · exact absurd (hC.label_inj m hm_act u hu h1) hmu
      · rw [h2]
    · exact List.prefix_of_prefix_length_le hchw hmw (by omega)
  exact hnom m hm hm_act hcm hmw

private theorem streeUnmarkedReach_iff_eq_or_child
    {S : ActiveSet α} {st : ConcreteSTree α} {label sufList lN lL lC lLO lR}
    (hC : st.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label) (hstr : ∀ j, (st.strArr j).toList = S.strOf j)
    {M : Finset ℕ} (hM_com : ∀ m ∈ M, m ∈ st.activeNodes ∧ IsActiveComTrieNode S (label m))
    {u w : ℕ} (hu : u ∈ st.activeNodes) (hu_com : IsActiveComTrieNode S (label u)) (huM : u ∉ M) :
    STreeUnmarkedReach S st label M u w ↔
      w = u ∨ ∃ a ch, BTree.lookup a (st.comEdges u) = some ch ∧ ch ∉ M ∧
        STreeUnmarkedReach S st label M ch w := by
  constructor
  · rintro ⟨hw, hw_com, huw, hnom⟩
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      obtain ⟨a, ch, hlk, hch, _, hchw⟩ :=
        comTrie_exists_child_prefix hC hT hstr hu hw hu_com hw_com huw (Ne.symm hwu)
      have huch := ((hT.comEdges_spec u hu a ch).mp hlk).2.2.2.1
      have hchM : ch ∉ M := fun hm =>
        hnom ch hm hch ((List.prefix_append _ _).trans huch) hchw
      refine ⟨a, ch, hlk, hchM, hw, hw_com, hchw, fun m hm hm_act hcm hmw =>
        hnom m hm hm_act (((List.prefix_append _ _).trans huch).trans hcm) hmw⟩
  · rintro (hwu | ⟨a, ch, hlk, _, hreach⟩)
    · subst w
      refine ⟨hu, hu_com, List.prefix_rfl, fun m hm hm_act hum hmu => ?_⟩
      have hmeq : m = u := hC.label_inj m hm_act u hu
        (hum.eq_of_length (Nat.le_antisymm hum.length_le hmu.length_le)).symm
      exact huM (hmeq ▸ hm)
    · exact streeUnmarkedReach_of_child hC hT hM_com hu huM hlk hreach

private theorem comDfsSubtree_spec
    {S : ActiveSet α} {st : ConcreteSTree α} {label sufList lN lL lC lLO lR}
    (hC : st.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label) (hstr : ∀ j, (st.strArr j).toList = S.strOf j)
    (i depth : ℕ) :
    ∀ (fuel u : ℕ) (qst : STreeQueryState),
      u ∈ st.activeNodes →
      IsActiveComTrieNode S (label u) →
      comSubtreeCard st label u ≤ fuel →
      u ∉ qst.marked →
      (∀ m ∈ qst.marked, m ∈ st.activeNodes ∧ IsActiveComTrieNode S (label m)) →
      (∀ w ∈ qst.visited, w ∈ st.activeNodes) →
      (∀ w, STreeUnmarkedReach S st label qst.marked u w → w ∉ qst.visited) →
      let qst' := st.comDfsSubtree i depth fuel u qst
      qst'.marked = qst.marked ∧
      (∀ w, w ∈ qst'.visited ↔ w ∈ qst.visited ∨ STreeUnmarkedReach S st label qst.marked u w) ∧
      (∀ e, e ∈ qst'.reported ↔ e ∈ qst.reported ∨
        ∃ w j, STreeUnmarkedReach S st label qst.marked u w ∧ st.strId w = some j ∧
          e = (i, j, depth)) ∧
      qst'.cost = qst.cost + ∑ w ∈ qst'.visited \ qst.visited, ((st.comEdges w).size + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u qst hu _ hcard
    have hpos : 0 < comSubtreeCard st label u :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, List.prefix_rfl⟩⟩
    omega
  | succ fuel ih =>
    intro u qst hu hu_com hcard huM hM_com hvis_act hdisj
    dsimp only [ConcreteSTree.comDfsSubtree]
    set qst1 : STreeQueryState := {
      marked := qst.marked
      visited := Insert.insert u qst.visited
      reported := match st.strId u with
        | some j => Insert.insert (i, j, depth) qst.reported
        | none => qst.reported
      cost := qst.cost + 1
    }
    have hu_not_vis : u ∉ qst.visited :=
      hdisj u ((streeUnmarkedReach_iff_eq_or_child hC hT hstr hM_com hu hu_com huM).mpr
        (Or.inl rfl))
    have hwf := hT.comEdges_wf u hu
    have hnd := btree_toList_nodup hwf
    have hfold : ∀ (L : List (α × ℕ)) (acc : STreeQueryState),
        L.Nodup →
        (∀ kv ∈ L, kv ∈ (st.comEdges u).toList) →
        acc.marked = qst.marked →
        (∀ w ∈ acc.visited, w ∈ st.activeNodes) →
        (∀ kv ∈ L, ∀ w, kv.2 ∉ qst.marked →
          STreeUnmarkedReach S st label qst.marked kv.2 w → w ∉ acc.visited) →
        let res := L.foldl (fun a kv =>
          if kv.2 ∈ a.marked then { a with cost := a.cost + 1 }
          else st.comDfsSubtree i depth fuel kv.2 { a with cost := a.cost + 1 }) acc
        res.marked = qst.marked ∧
        (∀ w, w ∈ res.visited ↔ w ∈ acc.visited ∨
          ∃ kv ∈ L, kv.2 ∉ qst.marked ∧ STreeUnmarkedReach S st label qst.marked kv.2 w) ∧
        (∀ e, e ∈ res.reported ↔ e ∈ acc.reported ∨
          ∃ kv ∈ L, kv.2 ∉ qst.marked ∧ ∃ w j,
            STreeUnmarkedReach S st label qst.marked kv.2 w ∧ st.strId w = some j ∧
            e = (i, j, depth)) ∧
        res.cost = acc.cost + L.length +
          ∑ w ∈ res.visited \ acc.visited, ((st.comEdges w).size + 1) := by
      intro L
      induction L with
      | nil =>
        intro acc _ _ hM _ _
        refine ⟨hM, fun _ => by simp, fun _ => by simp, by simp⟩
      | cons kv rest ihr =>
        intro acc hndL hsubL hM hacc_act hacc_disj
        rcases kv with ⟨a, ch⟩
        have hnd_r := (List.nodup_cons.mp hndL).2
        have hnot_r := (List.nodup_cons.mp hndL).1
        have hlk : BTree.lookup a (st.comEdges u) = some ch :=
          (btree_lookup_eq_some_iff hwf).mpr (hsubL (a, ch) List.mem_cons_self)
        obtain ⟨_, hch_act, hch_com, _, _⟩ := (hT.comEdges_spec u hu a ch).mp hlk
        have hsub_r : ∀ p ∈ rest, p ∈ (st.comEdges u).toList :=
          fun p hp => hsubL p (List.mem_cons_of_mem _ hp)
        simp only [List.foldl_cons, List.length_cons]
        by_cases hchM : ch ∈ qst.marked
        · have hchMa : ch ∈ acc.marked := hM ▸ hchM
          simp only [hchMa, ↓reduceIte]
          have h1 := ihr { acc with cost := acc.cost + 1 } hnd_r hsub_r hM hacc_act
            (fun p hp w hpM hr => hacc_disj p (List.mem_cons_of_mem _ hp) w hpM hr)
          dsimp only at h1 ⊢
          refine ⟨h1.1, fun w => ?_, fun e => ?_, ?_⟩
          · rw [h1.2.1]; constructor
            · rintro (hw | ⟨p, hp, hpM, hr⟩)
              · exact Or.inl hw
              · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpM, hr⟩
            · rintro (hw | ⟨p, hp, hpM, hr⟩)
              · exact Or.inl hw
              · rcases List.mem_cons.mp hp with rfl | hpr
                · exact absurd hchM hpM
                · exact Or.inr ⟨p, hpr, hpM, hr⟩
          · rw [h1.2.2.1]; constructor
            · rintro (he | ⟨p, hp, hpM, w, j, hr, hsj, rfl⟩)
              · exact Or.inl he
              · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpM, w, j, hr, hsj, rfl⟩
            · rintro (he | ⟨p, hp, hpM, w, j, hr, hsj, rfl⟩)
              · exact Or.inl he
              · rcases List.mem_cons.mp hp with rfl | hpr
                · exact absurd hchM hpM
                · exact Or.inr ⟨p, hpr, hpM, w, j, hr, hsj, rfl⟩
          · omega
        · have hchMa : ch ∉ acc.marked := hM ▸ hchM
          simp only [hchMa, ↓reduceIte]
          have hcard_ch : comSubtreeCard st label ch ≤ fuel := by
            have := comSubtreeCard_child_lt hT hu hlk; omega
          have hstep := ih ch { acc with cost := acc.cost + 1 } hch_act hch_com hcard_ch hchMa
            (hM ▸ hM_com) hacc_act
            (fun w hr => hacc_disj (a, ch) List.mem_cons_self w hchM (hM ▸ hr))
          set acc1 := st.comDfsSubtree i depth fuel ch { acc with cost := acc.cost + 1 }
          have hacc1_M : acc1.marked = qst.marked := hstep.1.trans hM
          have hacc1_act : ∀ w ∈ acc1.visited, w ∈ st.activeNodes := fun w hw => by
            rcases (hstep.2.1 w).mp hw with h | hr
            · exact hacc_act w h
            · exact hr.1
          have hacc1_disj : ∀ p ∈ rest, ∀ w, p.2 ∉ qst.marked →
              STreeUnmarkedReach S st label qst.marked p.2 w → w ∉ acc1.visited := by
            intro p hp w hpM hr hw1
            rcases (hstep.2.1 w).mp hw1 with h | hrch
            · exact hacc_disj p (List.mem_cons_of_mem _ hp) w hpM hr h
            · have hlk_p := (btree_lookup_eq_some_iff hwf).mpr (hsub_r p hp)
              have hne_a : a ≠ p.1 := by
                intro heq
                have hch_eq : ch = p.2 := Option.some.inj (hlk.symm.trans (heq ▸ hlk_p))
                rcases p with ⟨pa, pch⟩
                dsimp only at heq hch_eq
                subst heq; subst hch_eq
                exact hnot_r hp
              exact streeUnmarkedReach_disjoint_children hT hu hlk hlk_p hne_a (hM ▸ hrch) hr
          have hrest := ihr acc1 hnd_r hsub_r hacc1_M hacc1_act hacc1_disj
          dsimp only at hstep hrest ⊢
          refine ⟨hrest.1, fun w => ?_, fun e => ?_, ?_⟩
          · rw [hrest.2.1, hstep.2.1, hM]
            constructor
            · rintro ((hw | hrch) | ⟨p, hp, hpM, hr⟩)
              · exact Or.inl hw
              · exact Or.inr ⟨(a, ch), List.mem_cons_self, hchM, hrch⟩
              · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpM, hr⟩
            · rintro (hw | ⟨p, hp, hpM, hr⟩)
              · exact Or.inl (Or.inl hw)
              · rcases List.mem_cons.mp hp with rfl | hpr
                · exact Or.inl (Or.inr hr)
                · exact Or.inr ⟨p, hpr, hpM, hr⟩
          · rw [hrest.2.2.1, hstep.2.2.1, hM]
            constructor
            · rintro ((he | ⟨w, j, hrch, hsj, rfl⟩) | ⟨p, hp, hpM, w, j, hr, hsj, rfl⟩)
              · exact Or.inl he
              · exact Or.inr ⟨(a, ch), List.mem_cons_self, hchM, w, j, hrch, hsj, rfl⟩
              · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpM, w, j, hr, hsj, rfl⟩
            · rintro (he | ⟨p, hp, hpM, w, j, hr, hsj, rfl⟩)
              · exact Or.inl (Or.inl he)
              · rcases List.mem_cons.mp hp with rfl | hpr
                · exact Or.inl (Or.inr ⟨w, j, hr, hsj, rfl⟩)
                · exact Or.inr ⟨p, hpr, hpM, w, j, hr, hsj, rfl⟩
          · set res := rest.foldl (fun a kv =>
              if kv.2 ∈ a.marked then { a with cost := a.cost + 1 }
              else st.comDfsSubtree i depth fuel kv.2 { a with cost := a.cost + 1 }) acc1
            have hsub1 : acc.visited ⊆ acc1.visited :=
              fun w hw => (hstep.2.1 w).mpr (Or.inl hw)
            have hsub2 : acc1.visited ⊆ res.visited :=
              fun w hw => (hrest.2.1 w).mpr (Or.inl hw)
            have hsplit : res.visited \ acc.visited =
                (res.visited \ acc1.visited) ∪ (acc1.visited \ acc.visited) := by
              ext w; simp only [Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨h1, h2⟩
                by_cases h : w ∈ acc1.visited
                · exact Or.inr ⟨h, h2⟩
                · exact Or.inl ⟨h1, h⟩
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨h1, fun ha => h2 (hsub1 ha)⟩
                · exact ⟨hsub2 h1, h2⟩
            have hd_sdiff : Disjoint (res.visited \ acc1.visited) (acc1.visited \ acc.visited) := by
              rw [Finset.disjoint_left]
              intro w h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
            rw [hsplit, Finset.sum_union hd_sdiff]
            have h1 := hstep.2.2.2; have h2 := hrest.2.2.2
            omega
    have hqst1_disj : ∀ kv ∈ (st.comEdges u).toList, ∀ w, kv.2 ∉ qst.marked →
        STreeUnmarkedReach S st label qst.marked kv.2 w → w ∉ qst1.visited := by
      intro kv hkv w hkvM hr hw1
      have hlk := (btree_lookup_eq_some_iff hwf).mpr hkv
      rcases Finset.mem_insert.mp hw1 with hwu | hwo
      · subst w
        have h1 := ((hT.comEdges_spec u hu kv.1 kv.2).mp hlk).2.2.2.1.length_le
        have h2 := hr.2.2.1.length_le; simp at h1; omega
      · exact hdisj w (streeUnmarkedReach_of_child hC hT hM_com hu huM hlk hr) hwo
    have hres := hfold (st.comEdges u).toList qst1 hnd (fun _ h => h) rfl
      (fun w hw => (Finset.mem_insert.mp hw).elim (fun h => h ▸ hu) (hvis_act w)) hqst1_disj
    dsimp only at hres ⊢
    refine ⟨hres.1, fun w => ?_, fun e => ?_, ?_⟩
    · rw [hres.2.1, streeUnmarkedReach_iff_eq_or_child hC hT hstr hM_com hu hu_com huM]
      simp only [qst1, Finset.mem_insert, btree_lookup_eq_some_iff hwf]
      constructor
      · rintro ((rfl | hw) | ⟨⟨a, ch⟩, hmem, hchM, hr⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hw
        · exact Or.inr (Or.inr ⟨a, ch, hmem, hchM, hr⟩)
      · rintro (hw | rfl | ⟨a, ch, hmem, hchM, hr⟩)
        · exact Or.inl (Or.inr hw)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨(a, ch), hmem, hchM, hr⟩
    · rw [hres.2.2.1]
      constructor
      · rintro (he | ⟨⟨a, ch⟩, hmem, hchM, w, j, hr, hsj, rfl⟩)
        · dsimp only [qst1] at he
          cases hsu : st.strId u with
          | none => rw [hsu] at he; exact Or.inl he
          | some ju =>
            rw [hsu] at he
            rcases Finset.mem_insert.mp he with rfl | he0
            · exact Or.inr ⟨u, ju, (streeUnmarkedReach_iff_eq_or_child hC hT hstr hM_com hu
                hu_com huM).mpr (Or.inl rfl), hsu, rfl⟩
            · exact Or.inl he0
        · have hlk := (btree_lookup_eq_some_iff hwf).mpr hmem
          exact Or.inr ⟨w, j, streeUnmarkedReach_of_child hC hT hM_com hu huM hlk hr, hsj, rfl⟩
      · rintro (he | ⟨w, j, hr, hsj, rfl⟩)
        · left; dsimp only [qst1]; cases st.strId u <;> simp [he]
        · rcases (streeUnmarkedReach_iff_eq_or_child hC hT hstr hM_com hu hu_com huM).mp hr with
            rfl | ⟨a, ch, hlk, hchM, hrch⟩
          · left; dsimp only [qst1]; rw [hsj]; exact Finset.mem_insert_self _ _
          · exact Or.inr ⟨(a, ch), (btree_lookup_eq_some_iff hwf).mp hlk, hchM, w, j, hrch, hsj,
              rfl⟩
    · set res := (st.comEdges u).toList.foldl (fun a kv =>
        if kv.2 ∈ a.marked then { a with cost := a.cost + 1 }
        else st.comDfsSubtree i depth fuel kv.2 { a with cost := a.cost + 1 }) qst1
      have hsub1 : qst1.visited ⊆ res.visited := fun w hw => (hres.2.1 w).mpr (Or.inl hw)
      have hsplit : res.visited \ qst.visited = Insert.insert u (res.visited \ qst1.visited) := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, qst1]
        constructor
        · rintro ⟨hw, hw0⟩
          by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr ⟨hw, by simp [hwu, hw0]⟩
        · rintro (rfl | ⟨hw, hwn⟩)
          · exact ⟨hsub1 (Finset.mem_insert_self _ _), hu_not_vis⟩
          · exact ⟨hw, fun h => hwn (Or.inr h)⟩
      have hu_not_sdiff : u ∉ res.visited \ qst1.visited := by simp [qst1]
      rw [hsplit, Finset.sum_insert hu_not_sdiff]
      have hcost := hres.2.2.2
      rw [BTree.length_toList] at hcost
      dsimp only [qst1] at hcost ⊢
      omega

private theorem collectSlinkChain_spec
    {S : ActiveSet α} {st : ConcreteSTree α} {label sufList lN lL lC lLO lR}
    (hC : st.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label) (ℓ : ℕ) :
    ∀ (fuel v : ℕ), v ∈ st.activeNodes → (label v).length < fuel →
      let (chain, cost) := st.collectSlinkChain ℓ fuel v
      ∃ (xList : List (List α)) (hlen : chain.length = xList.length),
        (∀ idx (hi : idx < xList.length),
          (chain[idx]'(by omega)).1 = (xList[idx]'hi).length ∧
          (chain[idx]'(by omega)).2 ∈ st.activeNodes ∧
          label (chain[idx]'(by omega)).2 = activeDes S (xList[idx]'hi)) ∧
        (∀ x, x ∈ xList ↔ x <:+ label v ∧ IsActiveTrieNode S x ∧ ℓ ≤ x.length) ∧
        xList.Pairwise (fun x y => y.length < x.length) ∧
        cost ≤ 2 * (label v).length + 2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro v hv hlt
    dsimp only [ConcreteSTree.collectSlinkChain]
    rw [hC.depth_eq v hv]
    by_cases hltℓ : (label v).length < ℓ
    · simp only [hltℓ, ↓reduceIte]
      refine ⟨[], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun x => ?_,
        List.Pairwise.nil, by omega⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      intro hsuf _ hge; have := hsuf.length_le; omega
    · simp only [hltℓ, ↓reduceIte]
      have hgeℓ : ℓ ≤ (label v).length := by omega
      by_cases hv0 : v = 0
      · subst hv0
        have hl0 : label 0 = [] := hC.label_root
        have hin0 : st.inTrie 0 = true := (hT.inTrie_spec 0 hv).mpr (hl0 ▸ Or.inl rfl)
        obtain ⟨hd0_act, hd0_eq⟩ := hT.desPtr_spec 0 hv hin0
        simp only [↓reduceIte, hin0]
        refine ⟨[[]], rfl, ?_, fun x => ?_, List.pairwise_singleton _ _, by omega⟩
        · intro idx hi
          have h0 : idx = 0 := by simp at hi; omega
          subst h0
          simp only [List.getElem_cons_zero, hl0, hd0_act, hd0_eq, and_self]
        · rw [hl0]
          simp only [List.mem_singleton, List.suffix_nil]
          exact ⟨fun h => ⟨h, h ▸ Or.inl rfl, h ▸ by rw [hl0] at hgeℓ; exact hgeℓ⟩, fun h => h.1⟩
      · simp only [hv0, ↓reduceIte]
        obtain ⟨sv, hsv_act, hslink, hsv_eq⟩ := hC.slink_spec v hv hv0 (Finset.notMem_empty _)
        have hne_lv : label v ≠ [] :=
          fun h => hv0 (hC.label_inj v hv 0 hC.root_mem (h.trans hC.label_root.symm))
        have hlen_sv : (label sv).length + 1 = (label v).length := by
          rw [hsv_eq, List.length_tail]; have := List.length_pos_iff.mpr hne_lv; omega
        have hrec := ih sv hsv_act (by omega)
        simp only [hslink]
        set rest := (st.collectSlinkChain ℓ fuel sv).1
        set crest := (st.collectSlinkChain ℓ fuel sv).2
        dsimp only at hrec ⊢
        obtain ⟨xRest, hlen_r, hidx_r, hmem_r, hpw_r, hcost_r⟩ := hrec
        have hsuf_sv : ∀ x, x <:+ label sv ↔ x <:+ label v ∧ x ≠ label v := by
          intro x
          obtain ⟨a, t, hlv⟩ := List.exists_cons_of_ne_nil hne_lv
          have ht : label sv = t := by rw [hsv_eq, hlv]; rfl
          rw [ht, hlv]
          constructor
          · intro hxt
            refine ⟨hxt.trans (List.suffix_cons a t), fun hEq => ?_⟩
            have := hxt.length_le; rw [hEq] at this; simp at this
          · rintro ⟨hxat, hne⟩
            rcases List.suffix_cons_iff.mp hxat with hEq | hxt
            · exact absurd hEq hne
            · exact hxt
        by_cases hin : st.inTrie v = true
        · simp only [hin, ↓reduceIte, List.singleton_append]
          obtain ⟨hd_act, hd_eq⟩ := hT.desPtr_spec v hv hin
          refine ⟨label v :: xRest, by simp [hlen_r], ?_, fun x => ?_, ?_, by omega⟩
          · intro idx hi
            cases idx with
            | zero => exact ⟨rfl, hd_act, hd_eq⟩
            | succ k => exact hidx_r k (by simpa using hi)
          · rw [List.mem_cons, hmem_r, hsuf_sv]
            have htv : IsActiveTrieNode S (label v) := (hT.inTrie_spec v hv).mp hin
            constructor
            · rintro (rfl | ⟨⟨hs, _⟩, ht, hl⟩)
              · exact ⟨List.suffix_rfl, htv, hgeℓ⟩
              · exact ⟨hs, ht, hl⟩
            · rintro ⟨hs, ht, hl⟩
              by_cases hEq : x = label v
              · exact Or.inl hEq
              · exact Or.inr ⟨⟨hs, hEq⟩, ht, hl⟩
          · refine List.Pairwise.cons (fun y hy => ?_) hpw_r
            have hys := ((hmem_r y).mp hy).1
            have := hys.length_le; omega
        · have hnot_in : st.inTrie v = false := Bool.eq_false_iff.mpr hin
          simp only [hnot_in, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          refine ⟨xRest, hlen_r, hidx_r, fun x => ?_, hpw_r, by omega⟩
          rw [hmem_r, hsuf_sv]
          have hnt : ¬ IsActiveTrieNode S (label v) := fun h => hin ((hT.inTrie_spec v hv).mpr h)
          exact ⟨fun ⟨⟨hs, _⟩, ht, hl⟩ => ⟨hs, ht, hl⟩,
            fun ⟨hs, ht, hl⟩ => ⟨⟨hs, fun hEq => hnt (hEq ▸ ht)⟩, ht, hl⟩⟩

private theorem activeDes_eq_of_prefix_of_length_lt {S : ActiveSet α} {v₁ v₂ : List α}
    (hv₁ : IsActiveTrieNode S v₁) (hv₂ : IsActiveTrieNode S v₂)
    (hlt : v₂.length < v₁.length) (hpref : activeDes S v₁ <+: activeDes S v₂) :
    activeDes S v₁ = activeDes S v₂ := by
  obtain ⟨hd1_com, hv1d, _⟩ := activeDes_spec hv₁
  obtain ⟨_, hv2d, _⟩ := activeDes_spec hv₂
  have hv2_d1 : v₂ <+: activeDes S v₁ :=
    List.prefix_of_prefix_length_le hv2d hpref (by have := hv1d.length_le; omega)
  have hd2_d1 : activeDes S v₂ <+: activeDes S v₁ := activeDes_prefix_of_comTrie hd1_com hv2_d1
  exact hpref.eq_of_length (Nat.le_antisymm hpref.length_le hd2_d1.length_le)

private theorem comQueryFromChainAux_spec
    {S : ActiveSet α} {st : ConcreteSTree α} {label sufList lN lL lC lLO lR}
    (hC : st.CoreValidRep (activeOcc S) ∅ label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label) (hstr : ∀ j, (st.strArr j).toList = S.strOf j)
    (i : ℕ) :
    ∀ (chain : List (ℕ × ℕ)) (xList : List (List α)) (qst : STreeQueryState)
      (hlen : chain.length = xList.length),
      (∀ idx (hi : idx < xList.length),
        (chain[idx]'(by omega)).1 = (xList[idx]'hi).length ∧
        (chain[idx]'(by omega)).2 ∈ st.activeNodes ∧
        label (chain[idx]'(by omega)).2 = activeDes S (xList[idx]'hi)) →
      (∀ x ∈ xList, IsActiveTrieNode S x) →
      xList.Pairwise (fun x y => y.length < x.length) →
      (∀ m ∈ qst.marked, m ∈ st.activeNodes ∧ IsActiveComTrieNode S (label m)) →
      (∀ m ∈ qst.marked, ∀ x ∈ xList, ¬ label m <+: activeDes S x ∨ label m = activeDes S x) →
      (∀ w ∈ qst.visited, w ∈ st.activeNodes) →
      (∀ w ∈ qst.visited, ∀ x ∈ xList,
        (∀ m ∈ qst.marked, ¬ label m <+: label w) → ¬ activeDes S x <+: label w) →
      let qst' := st.comQueryFromChainAux i (st.numActiveNodes + 1) chain qst
      (∀ m, m ∈ qst'.marked ↔ m ∈ qst.marked ∨ ∃ p ∈ chain, m = p.2) ∧
      (∀ w, w ∈ qst'.visited ↔ w ∈ qst.visited ∨
        (w ∈ st.activeNodes ∧ IsActiveComTrieNode S (label w) ∧
          (∀ m ∈ qst.marked, ¬ label m <+: label w) ∧
          ∃ x ∈ xList, activeDes S x <+: label w)) ∧
      (∀ e, e ∈ qst'.reported ↔ e ∈ qst.reported ∨
        ∃ w j, w ∈ st.activeNodes ∧ IsActiveComTrieNode S (label w) ∧ st.strId w = some j ∧
          (∀ m ∈ qst.marked, ¬ label m <+: label w) ∧
          ∃ x ∈ xList, activeDes S x <+: label w ∧
            (∀ y ∈ xList, activeDes S y <+: label w → y.length ≤ x.length) ∧
            e = (i, j, x.length)) ∧
      qst'.cost ≤ qst.cost + 2 * chain.length +
        ∑ w ∈ qst'.visited \ qst.visited, ((st.comEdges w).size + 1) := by
  intro chain
  induction chain with
  | nil =>
    intro xList qst hlen _ _ _ _ _ _ _
    cases xList with
    | nil =>
      refine ⟨fun _ => by simp [ConcreteSTree.comQueryFromChainAux],
        fun _ => by simp [ConcreteSTree.comQueryFromChainAux],
        fun _ => by simp [ConcreteSTree.comQueryFromChainAux],
        by simp [ConcreteSTree.comQueryFromChainAux]⟩
    | cons _ _ => simp at hlen
  | cons du rest ih =>
    intro xList qst hlen hidx hx_trie hpw hM_com hM_ant hvis_act hvis_disj
    cases xList with
    | nil => simp at hlen
    | cons x xRest =>
      rcases du with ⟨d, u⟩
      have hlen_r : rest.length = xRest.length := by simpa using hlen
      have h0 := hidx 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      obtain ⟨hd_eq, hu_act, hu_des⟩ := h0
      have hx_t : IsActiveTrieNode S x := hx_trie x List.mem_cons_self
      have hu_com : IsActiveComTrieNode S (label u) := hu_des ▸ (activeDes_spec hx_t).1
      have hidx_r : ∀ idx (hi : idx < xRest.length),
          (rest[idx]'(by omega)).1 = (xRest[idx]'hi).length ∧
          (rest[idx]'(by omega)).2 ∈ st.activeNodes ∧
          label (rest[idx]'(by omega)).2 = activeDes S (xRest[idx]'hi) := fun idx hi => by
        have h := hidx (idx + 1) (by simpa using hi)
        exact h
      have hx_trie_r : ∀ y ∈ xRest, IsActiveTrieNode S y :=
        fun y hy => hx_trie y (List.mem_cons_of_mem _ hy)
      have hpw_r := (List.pairwise_cons.mp hpw).2
      have hx_gt : ∀ y ∈ xRest, y.length < x.length := (List.pairwise_cons.mp hpw).1
      have hnot_strict : ∀ y ∈ xRest,
          ¬ activeDes S x <+: activeDes S y ∨ activeDes S x = activeDes S y := by
        intro y hy
        by_cases hp : activeDes S x <+: activeDes S y
        · exact Or.inr (activeDes_eq_of_prefix_of_length_lt hx_t (hx_trie_r y hy) (hx_gt y hy) hp)
        · exact Or.inl hp
      dsimp only [ConcreteSTree.comQueryFromChainAux]
      by_cases huM : u ∈ qst.marked
      · simp only [huM, ↓reduceIte]
        have hrest := ih xRest { qst with cost := qst.cost + 1 } hlen_r hidx_r hx_trie_r hpw_r
          hM_com (fun m hm y hy => hM_ant m hm y (List.mem_cons_of_mem _ hy))
          hvis_act (fun w hw y hy => hvis_disj w hw y (List.mem_cons_of_mem _ hy))
        dsimp only at hrest ⊢
        refine ⟨fun m => ?_, fun w => ?_, fun e => ?_, ?_⟩
        · rw [hrest.1]; constructor
          · rintro (hm | ⟨p, hp, rfl⟩)
            · exact Or.inl hm
            · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
          · rintro (hm | ⟨p, hp, rfl⟩)
            · exact Or.inl hm
            · rcases List.mem_cons.mp hp with rfl | hpr
              · exact Or.inl huM
              · exact Or.inr ⟨p, hpr, rfl⟩
        · rw [hrest.2.1]; constructor
          · rintro (hw | ⟨hw_act, hw_com, hnom, y, hy, hyw⟩)
            · exact Or.inl hw
            · exact Or.inr ⟨hw_act, hw_com, hnom, y, List.mem_cons_of_mem _ hy, hyw⟩
          · rintro (hw | ⟨hw_act, hw_com, hnom, y, hy, hyw⟩)
            · exact Or.inl hw
            · rcases List.mem_cons.mp hy with rfl | hyr
              · exact absurd (hu_des ▸ hyw) (hnom u huM)
              · exact Or.inr ⟨hw_act, hw_com, hnom, y, hyr, hyw⟩
        · rw [hrest.2.2.1]; constructor
          · rintro (he | ⟨w, j, hw_act, hw_com, hsj, hnom, y, hy, hyw, hmax, rfl⟩)
            · exact Or.inl he
            · refine Or.inr ⟨w, j, hw_act, hw_com, hsj, hnom, y, List.mem_cons_of_mem _ hy, hyw,
                fun z hz hzw => ?_, rfl⟩
              rcases List.mem_cons.mp hz with rfl | hzr
              · exact absurd (hu_des ▸ hzw) (hnom u huM)
              · exact hmax z hzr hzw
          · rintro (he | ⟨w, j, hw_act, hw_com, hsj, hnom, y, hy, hyw, hmax, rfl⟩)
            · exact Or.inl he
            · rcases List.mem_cons.mp hy with rfl | hyr
              · exact absurd (hu_des ▸ hyw) (hnom u huM)
              · exact Or.inr ⟨w, j, hw_act, hw_com, hsj, hnom, y, hyr, hyw,
                  fun z hz hzw => hmax z (List.mem_cons_of_mem _ hz) hzw, rfl⟩
        · have hc := hrest.2.2.2; simp only [List.length_cons] at *; omega
      · simp only [huM, ↓reduceIte]
        have hreach_iff : ∀ w, STreeUnmarkedReach S st label qst.marked u w ↔
            w ∈ st.activeNodes ∧ IsActiveComTrieNode S (label w) ∧
              (∀ m ∈ qst.marked, ¬ label m <+: label w) ∧ activeDes S x <+: label w := by
          intro w
          simp only [STreeUnmarkedReach, hu_des]
          constructor
          · rintro ⟨hw_act, hw_com, hxw, hnom⟩
            refine ⟨hw_act, hw_com, fun m hm hmw => ?_, hxw⟩
            have hm_act := (hM_com m hm).1
            by_cases hle : (label m).length ≤ (activeDes S x).length
            · have hmx : label m <+: activeDes S x := List.prefix_of_prefix_length_le hmw hxw hle
              rcases hM_ant m hm x List.mem_cons_self with hno | heq
              · exact hno hmx
              · exact huM ((hC.label_inj m hm_act u hu_act (heq.trans hu_des.symm)) ▸ hm)
            · exact hnom m hm hm_act (List.prefix_of_prefix_length_le hxw hmw (by omega)) hmw
          · rintro ⟨hw_act, hw_com, hnom, hxw⟩
            exact ⟨hw_act, hw_com, hxw, fun m hm _ _ hmw => hnom m hm hmw⟩
        have hcard_u : comSubtreeCard st label u ≤ st.numActiveNodes + 1 := by
          have := comSubtreeCard_le st label u; rw [hC.numActive_eq]; omega
        have hstep := comDfsSubtree_spec hC hT hstr i d (st.numActiveNodes + 1) u
          { qst with cost := qst.cost + 1 } hu_act hu_com hcard_u huM hM_com hvis_act
          (fun w hr hwv => by
            obtain ⟨_, _, hnom, hxw⟩ := (hreach_iff w).mp hr
            exact hvis_disj w hwv x List.mem_cons_self hnom hxw)
        set qst1 := st.comDfsSubtree i d (st.numActiveNodes + 1) u { qst with cost := qst.cost + 1 }
        set qst2 : STreeQueryState :=
          { qst1 with marked := Insert.insert u qst1.marked, cost := qst1.cost + 1 }
        have hq2_M : qst2.marked = Insert.insert u qst.marked := by simp [qst2, hstep.1]
        have hq2_M_com : ∀ m ∈ qst2.marked, m ∈ st.activeNodes ∧ IsActiveComTrieNode S (label m) :=
          fun m hm => by
            rw [hq2_M] at hm
            rcases Finset.mem_insert.mp hm with rfl | hmo
            · exact ⟨hu_act, hu_com⟩
            · exact hM_com m hmo
        have hq2_M_ant : ∀ m ∈ qst2.marked, ∀ y ∈ xRest,
            ¬ label m <+: activeDes S y ∨ label m = activeDes S y := by
          intro m hm y hy; rw [hq2_M] at hm
          rcases Finset.mem_insert.mp hm with rfl | hmo
          · rw [hu_des]; exact hnot_strict y hy
          · exact hM_ant m hmo y (List.mem_cons_of_mem _ hy)
        have hq2_vis_act : ∀ w ∈ qst2.visited, w ∈ st.activeNodes := fun w hw => by
          rcases (hstep.2.1 w).mp hw with h | hr
          · exact hvis_act w h
          · exact hr.1
        have hq2_vis_disj : ∀ w ∈ qst2.visited, ∀ y ∈ xRest,
            (∀ m ∈ qst2.marked, ¬ label m <+: label w) → ¬ activeDes S y <+: label w := by
          intro w hw y hy hnom hyw
          have hnom0 : ∀ m ∈ qst.marked, ¬ label m <+: label w :=
            fun m hm => hnom m (hq2_M ▸ Finset.mem_insert_of_mem hm)
          have hnou : ¬ activeDes S x <+: label w :=
            hu_des ▸ hnom u (hq2_M ▸ Finset.mem_insert_self _ _)
          rcases (hstep.2.1 w).mp hw with hwo | hr
          · exact hvis_disj w hwo y (List.mem_cons_of_mem _ hy) hnom0 hyw
          · exact hnou ((hreach_iff w).mp hr).2.2.2
        have hrest := ih xRest qst2 hlen_r hidx_r hx_trie_r hpw_r hq2_M_com hq2_M_ant
          hq2_vis_act hq2_vis_disj
        dsimp only at hstep hrest ⊢
        refine ⟨fun m => ?_, fun w => ?_, fun e => ?_, ?_⟩
        · rw [hrest.1, hq2_M]
          simp only [Finset.mem_insert, List.mem_cons]
          constructor
          · rintro ((hmu | hm) | ⟨p, hp, rfl⟩)
            · exact Or.inr ⟨(d, u), Or.inl rfl, hmu⟩
            · exact Or.inl hm
            · exact Or.inr ⟨p, Or.inr hp, rfl⟩
          · rintro (hm | ⟨p, rfl | hp, rfl⟩)
            · exact Or.inl (Or.inr hm)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨p, hp, rfl⟩
        · rw [hrest.2.1, hstep.2.1, hreach_iff, hq2_M]
          simp only [Finset.mem_insert, forall_eq_or_imp, hu_des]
          constructor
          · rintro ((hw | ⟨hw_act, hw_com, hnom, hxw⟩) |
              ⟨hw_act, hw_com, ⟨_, hnom⟩, y, hy, hyw⟩)
            · exact Or.inl hw
            · exact Or.inr ⟨hw_act, hw_com, hnom, x, List.mem_cons_self, hxw⟩
            · exact Or.inr ⟨hw_act, hw_com, hnom, y, List.mem_cons_of_mem _ hy, hyw⟩
          · rintro (hw | ⟨hw_act, hw_com, hnom, y, hy, hyw⟩)
            · exact Or.inl (Or.inl hw)
            · by_cases hxw : activeDes S x <+: label w
              · exact Or.inl (Or.inr ⟨hw_act, hw_com, hnom, hxw⟩)
              · rcases List.mem_cons.mp hy with rfl | hyr
                · exact absurd hyw hxw
                · exact Or.inr ⟨hw_act, hw_com, ⟨hxw, hnom⟩, y, hyr, hyw⟩
        · rw [hrest.2.2.1, hstep.2.2.1, hq2_M]
          simp only [Finset.mem_insert, forall_eq_or_imp, hu_des, hd_eq]
          constructor
          · rintro ((he | ⟨w, j, hr, hsj, rfl⟩) |
              ⟨w, j, hw_act, hw_com, hsj, ⟨hnou, hnom⟩, y, hy, hyw, hmax, rfl⟩)
            · exact Or.inl he
            · obtain ⟨hw_act, hw_com, hnom, hxw⟩ := (hreach_iff w).mp hr
              refine Or.inr ⟨w, j, hw_act, hw_com, hsj, hnom, x, List.mem_cons_self, hxw,
                fun z hz _ => ?_, rfl⟩
              rcases List.mem_cons.mp hz with rfl | hzr
              · exact le_rfl
              · exact le_of_lt (hx_gt z hzr)
            · refine Or.inr ⟨w, j, hw_act, hw_com, hsj, hnom, y, List.mem_cons_of_mem _ hy, hyw,
                fun z hz hzw => ?_, rfl⟩
              rcases List.mem_cons.mp hz with rfl | hzr
              · exact absurd hzw hnou
              · exact hmax z hzr hzw
          · rintro (he | ⟨w, j, hw_act, hw_com, hsj, hnom, y, hy, hyw, hmax, rfl⟩)
            · exact Or.inl (Or.inl he)
            · by_cases hxw : activeDes S x <+: label w
              · have hyl_eq : y.length = x.length := by
                  have h1 := hmax x List.mem_cons_self hxw
                  rcases List.mem_cons.mp hy with rfl | hyr
                  · rfl
                  · have h2 := hx_gt y hyr; omega
                rw [hyl_eq]
                exact Or.inl (Or.inr ⟨w, j, (hreach_iff w).mpr ⟨hw_act, hw_com, hnom, hxw⟩, hsj,
                  rfl⟩)
              · rcases List.mem_cons.mp hy with rfl | hyr
                · exact absurd hyw hxw
                · exact Or.inr ⟨w, j, hw_act, hw_com, hsj, ⟨hxw, hnom⟩, y, hyr, hyw,
                    fun z hz hzw => hmax z (List.mem_cons_of_mem _ hz) hzw, rfl⟩
        · set qst' := st.comQueryFromChainAux i (st.numActiveNodes + 1) rest qst2
          have hsub1 : qst.visited ⊆ qst2.visited := fun w hw => (hstep.2.1 w).mpr (Or.inl hw)
          have hsub2 : qst2.visited ⊆ qst'.visited := fun w hw => (hrest.2.1 w).mpr (Or.inl hw)
          have hsplit : qst'.visited \ qst.visited =
              (qst'.visited \ qst2.visited) ∪ (qst2.visited \ qst.visited) := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases h : w ∈ qst2.visited
              · exact Or.inr ⟨h, h2⟩
              · exact Or.inl ⟨h1, h⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, fun ha => h2 (hsub1 ha)⟩
              · exact ⟨hsub2 h1, h2⟩
          have hd_sdiff : Disjoint (qst'.visited \ qst2.visited) (qst2.visited \ qst.visited) := by
            rw [Finset.disjoint_left]
            intro w h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          rw [hsplit, Finset.sum_union hd_sdiff]
          have hc1 := hstep.2.2.2; have hc2 := hrest.2.2.2
          simp only [List.length_cons, qst2] at hc1 hc2 ⊢
          omega

/-- **Forward overlap query specification (`main.tex:876–892`)**:
on any valid `ConcreteSTree` for `S` and any active string id `i ∈ S.ids`, `st.queryForward i ℓ`
computes the exact bounded forward overlap set `S.forwardOverlapsBounded i ℓ` in worst-case
`O(|S_i| + |ℱ_i^{≥ ℓ}|)` operations (`≤ 4 * |reported| + 5 * |S_i| + 15`). -/
theorem ConcreteSTree.Valid.queryForward_spec {S : ActiveSet α} {st : ConcreteSTree α}
    (hV : st.Valid S) {i : ℕ} (hi : i ∈ S.ids) (ℓ : ℕ) :
    let (reported, cost) := st.queryForward i ℓ
    reported = S.forwardOverlapsBounded i ℓ ∧
    cost ≤ 4 * reported.card + 5 * (S.strOf i).length + 15 ∧
    reported.card ≤ S.card := by
  obtain ⟨_, hstr, _, label, sufList, lN, lL, lC, lLO, lR, hC, hT⟩ := hV
  obtain ⟨hv0_act, hv0_eq⟩ := hT.strNode_spec i hi
  unfold ConcreteSTree.queryForward
  dsimp only
  have hcol := collectSlinkChain_spec hC hT ℓ (st.depth (st.strNode i) + 1) (st.strNode i)
    hv0_act (by rw [hC.depth_eq _ hv0_act]; omega)
  set chain := (st.collectSlinkChain ℓ (st.depth (st.strNode i) + 1) (st.strNode i)).1
  set cChain := (st.collectSlinkChain ℓ (st.depth (st.strNode i) + 1) (st.strNode i)).2
  dsimp only at hcol ⊢
  obtain ⟨xList, hlen_x, hidx_x, hmem_x, hpw_x, hcost_c⟩ := hcol
  have hq := comQueryFromChainAux_spec hC hT hstr i chain xList ⟨∅, ∅, ∅, 0⟩ hlen_x hidx_x
    (fun x hx => ((hmem_x x).mp hx).2.1) hpw_x
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ h => absurd h (Finset.notMem_empty _))
  set qst := st.comQueryFromChainAux i (st.numActiveNodes + 1) chain ⟨∅, ∅, ∅, 0⟩
  obtain ⟨hMark, hVis, hRep, hCost⟩ := hq
  dsimp only at hMark hVis hRep hCost
  -- Step 1: exactness `qst.reported = S.forwardOverlapsBounded i ℓ`.
  have hrep_eq : qst.reported = S.forwardOverlapsBounded i ℓ := by
    ext ⟨a, b, len⟩
    rw [hRep]
    simp only [Finset.notMem_empty, false_or, ActiveSet.forwardOverlapsBounded_eq_filter,
      ActiveSet.forwardOverlaps_eq_image, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨w, j, hw_act, _, hsj, _, x, hx, hxw, hmax, ha, hb, hlen⟩
      subst a; subst b; subst len
      obtain ⟨hj, hw_str⟩ := (hT.strId_spec w hw_act j).mp hsj
      obtain ⟨hx_suf, hx_trie, hx_ge⟩ := (hmem_x x).mp hx
      rw [hv0_eq] at hx_suf
      have hx_pref : x <+: S.strOf j := hw_str ▸ ((activeDes_spec hx_trie).2.1.trans hxw)
      have hlen_lspo : x.length = (lspo (S.strOf i) (S.strOf j)).length := by
        refine Nat.le_antisymm (length_le_lspo hx_suf hx_pref) ?_
        set ov := lspo (S.strOf i) (S.strOf j)
        have hov_suf : ov <:+ S.strOf i := lspo_suffix _ _
        have hov_pref : ov <+: S.strOf j := lspo_prefix _ _
        have hov_trie : IsActiveTrieNode S ov := Or.inr ⟨j, hj, hov_pref⟩
        have hov_ge : ℓ ≤ ov.length := le_trans hx_ge (length_le_lspo hx_suf hx_pref)
        have hov_in : ov ∈ xList := (hmem_x ov).mpr ⟨hv0_eq.symm ▸ hov_suf, hov_trie, hov_ge⟩
        have hov_des : activeDes S ov <+: label w :=
          activeDes_prefix_of_comTrie (Or.inr (Or.inl ⟨j, hj, hw_str.symm⟩))
            (hw_str.symm ▸ hov_pref)
        exact hmax ov hov_in hov_des
      exact ⟨⟨j, hj, rfl, rfl, hlen_lspo.symm⟩, hx_ge⟩
    · rintro ⟨⟨j, hj, ha, hb, hlen_eq⟩, hℓ⟩
      subst a; subst b; subst len
      set ov := lspo (S.strOf i) (S.strOf j)
      set w := st.strNode j
      obtain ⟨hw_act, hw_eq⟩ := hT.strNode_spec j hj
      have hw_com : IsActiveComTrieNode S (label w) := Or.inr (Or.inl ⟨j, hj, hw_eq.symm⟩)
      have hsj : st.strId w = some j := (hT.strId_spec w hw_act j).mpr ⟨hj, hw_eq⟩
      have hov_suf : ov <:+ S.strOf i := lspo_suffix _ _
      have hov_pref : ov <+: S.strOf j := lspo_prefix _ _
      have hov_trie : IsActiveTrieNode S ov := Or.inr ⟨j, hj, hov_pref⟩
      have hov_in : ov ∈ xList := (hmem_x ov).mpr ⟨hv0_eq.symm ▸ hov_suf, hov_trie, hℓ⟩
      have hov_des : activeDes S ov <+: label w :=
        activeDes_prefix_of_comTrie hw_com (hw_eq.symm ▸ hov_pref)
      refine ⟨w, j, hw_act, hw_com, hsj, fun _ h => False.elim h,
        ov, hov_in, hov_des, fun y hy hyw => ?_, rfl, rfl, rfl⟩
      obtain ⟨hy_suf, hy_trie, _⟩ := (hmem_x y).mp hy
      have hy_pref : y <+: S.strOf j := hw_eq ▸ ((activeDes_spec hy_trie).2.1.trans hyw)
      exact length_le_lspo (hv0_eq ▸ hy_suf) hy_pref
  -- Step 2: output cardinality bound `≤ S.card`.
  have hcard_le : qst.reported.card ≤ S.card := by
    rw [hrep_eq]
    calc
      (S.forwardOverlapsBounded i ℓ).card ≤ (S.forwardOverlaps i).card := Finset.card_filter_le _ _
      _ ≤ S.ids.card := Finset.card_image_le
      _ = S.card := rfl
  -- Step 3: output-sensitive cost bound `≤ 4 * |reported| + 5 * |S_i| + 15`.
  have hchain_le : chain.length ≤ (S.strOf i).length + 1 := by
    rw [hlen_x]
    have hnd_x : xList.Nodup := hpw_x.imp fun h heq => by rw [heq] at h; omega
    have hsub : xList.toFinset ⊆ suffixesFinset (S.strOf i) := by
      intro x hx
      rw [mem_suffixesFinset_iff]
      exact hv0_eq ▸ ((hmem_x x).mp (List.mem_toFinset.mp hx)).1
    have hsuf_card : (suffixesFinset (S.strOf i)).card ≤ (S.strOf i).length + 1 := by
      have hnil : [] ∈ suffixesFinset (S.strOf i) := mem_suffixesFinset_iff.mpr List.nil_suffix
      have h1 := card_suffixesFinset_erase_nil (S.strOf i)
      rw [Finset.card_erase_of_mem hnil] at h1
      have hpos : 0 < (suffixesFinset (S.strOf i)).card := Finset.card_pos.mpr ⟨[], hnil⟩
      omega
    calc
      xList.length = xList.toFinset.card := (List.toFinset_card_of_nodup hnd_x).symm
      _ ≤ (suffixesFinset (S.strOf i)).card := Finset.card_le_card hsub
      _ ≤ (S.strOf i).length + 1 := hsuf_card
  have hmark_le : qst.marked.card ≤ chain.length := by
    have hsub : qst.marked ⊆ (chain.map Prod.snd).toFinset := by
      intro m hm
      rcases (hMark m).mp hm with h0 | ⟨p, hp, rfl⟩
      · exact absurd h0 (Finset.notMem_empty _)
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    calc
      qst.marked.card ≤ (chain.map Prod.snd).toFinset.card := Finset.card_le_card hsub
      _ ≤ (chain.map Prod.snd).length := List.toFinset_card_le _
      _ = chain.length := List.length_map _
  have hV_act : ∀ w ∈ qst.visited, w ∈ st.activeNodes ∧ IsActiveComTrieNode S (label w) := by
    intro w hw
    rcases (hVis w).mp hw with h0 | ⟨hw_act, hw_com, _, _⟩
    · exact absurd h0 (Finset.notMem_empty _)
    · exact ⟨hw_act, hw_com⟩
  have hdeg_sum : ∑ w ∈ qst.visited, (st.comEdges w).size ≤ qst.visited.card := by
    let childSet (w : ℕ) : Finset ℕ := (st.comEdges w).toList.toFinset.image Prod.snd
    have hcard_eq : ∀ w ∈ qst.visited, (st.comEdges w).size = (childSet w).card := by
      intro w hw
      have hw_act := (hV_act w hw).1
      have hwf := hT.comEdges_wf w hw_act
      have hinj : Set.InjOn Prod.snd ((st.comEdges w).toList.toFinset : Set (α × ℕ)) := by
        rintro ⟨c₁, v₁⟩ h1 ⟨c₂, v₂⟩ h2 heq
        dsimp only at heq; subst heq
        have hp1 := ((hT.comEdges_spec w hw_act c₁ v₁).mp
          ((btree_lookup_eq_some_iff hwf).mpr (List.mem_toFinset.mp h1))).2.2.2.1
        have hp2 := ((hT.comEdges_spec w hw_act c₂ v₁).mp
          ((btree_lookup_eq_some_iff hwf).mpr (List.mem_toFinset.mp h2))).2.2.2.1
        obtain ⟨r₁, hr₁⟩ := hp1; obtain ⟨r₂, hr₂⟩ := hp2
        have hget : (label w ++ [c₁] ++ r₁)[(label w).length]? =
            (label w ++ [c₂] ++ r₂)[(label w).length]? := by rw [hr₁, hr₂]
        exact Prod.ext (by simpa [List.append_assoc] using hget) rfl
      rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup (btree_toList_nodup hwf),
        BTree.length_toList]
    have hdisj : Set.PairwiseDisjoint (qst.visited : Set ℕ) childSet := by
      intro u₁ hu₁ u₂ hu₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      have hu1_act := (hV_act u₁ hu₁).1; have hu2_act := (hV_act u₂ hu₂).1
      rcases Finset.mem_image.mp hv₁ with ⟨⟨c₁, v₁⟩, h1, hveq1⟩
      rcases Finset.mem_image.mp hv₂ with ⟨⟨c₂, v₂⟩, h2, hveq2⟩
      dsimp only at hveq1 hveq2; rw [hveq1] at h1; rw [hveq2] at h2
      have hs1 := (hT.comEdges_spec u₁ hu1_act c₁ v).mp
        ((btree_lookup_eq_some_iff (hT.comEdges_wf u₁ hu1_act)).mpr (List.mem_toFinset.mp h1))
      have hs2 := (hT.comEdges_spec u₂ hu2_act c₂ v).mp
        ((btree_lookup_eq_some_iff (hT.comEdges_wf u₂ hu2_act)).mpr (List.mem_toFinset.mp h2))
      have hle1 : (label u₁).length < (label v).length := by
        have := hs1.2.2.2.1.length_le; simp at this; omega
      have hle2 : (label u₂).length < (label v).length := by
        have := hs2.2.2.2.1.length_le; simp at this; omega
      have hu1_v : label u₁ <+: label v := (List.prefix_append _ _).trans hs1.2.2.2.1
      have hu2_v : label u₂ <+: label v := (List.prefix_append _ _).trans hs2.2.2.2.1
      by_cases hlen : (label u₁).length ≤ (label u₂).length
      · rcases hs1.2.2.2.2 (label u₂) hs2.1 (List.prefix_of_prefix_length_le hu1_v hu2_v hlen)
            hu2_v with hEq | hEq
        · exact hne (hC.label_inj u₁ hu1_act u₂ hu2_act hEq.symm)
        · rw [hEq] at hle2; omega
      · rcases hs2.2.2.2.2 (label u₁) hs1.1 (List.prefix_of_prefix_length_le hu2_v hu1_v (by omega))
            hu1_v with hEq | hEq
        · exact hne (hC.label_inj u₁ hu1_act u₂ hu2_act hEq)
        · rw [hEq] at hle1; omega
    have hsub : qst.visited.biUnion childSet ⊆ qst.visited := by
      intro ch hch
      rcases Finset.mem_biUnion.mp hch with ⟨w, hw, hcw⟩
      rcases Finset.mem_image.mp hcw with ⟨⟨c, ch'⟩, hm, rfl⟩
      have hw_act := (hV_act w hw).1
      have hlk := (btree_lookup_eq_some_iff (hT.comEdges_wf w hw_act)).mpr (List.mem_toFinset.mp hm)
      rcases (hVis w).mp hw with h0 | ⟨_, _, _, x, hx, hxw⟩
      · exact absurd h0 (Finset.notMem_empty _)
      · obtain ⟨_, hch_act, hch_com, hwc, _⟩ := (hT.comEdges_spec w hw_act c ch').mp hlk
        exact (hVis ch').mpr (Or.inr ⟨hch_act, hch_com, fun _ h => absurd h (Finset.notMem_empty _),
          x, hx, hxw.trans ((List.prefix_append _ _).trans hwc)⟩)
    calc
      ∑ w ∈ qst.visited, (st.comEdges w).size = ∑ w ∈ qst.visited, (childSet w).card :=
        Finset.sum_congr rfl hcard_eq
      _ = (qst.visited.biUnion childSet).card := (Finset.card_biUnion hdisj).symm
      _ ≤ qst.visited.card := Finset.card_le_card hsub
  let B := qst.visited.filter fun w => 2 ≤ (st.comEdges w).size
  let A := qst.visited.filter fun w => ¬ 2 ≤ (st.comEdges w).size
  have hAB : qst.visited.card = B.card + A.card :=
    (Finset.card_filter_add_card_filter_not (s := qst.visited)
      (p := fun w => 2 ≤ (st.comEdges w).size)).symm
  have h2B : 2 * B.card ≤ qst.visited.card := by
    calc
      2 * B.card = ∑ _w ∈ B, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ B, (st.comEdges w).size := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w ∈ qst.visited, (st.comEdges w).size :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ qst.visited.card := hdeg_sum
  have hA_card : A.card ≤ qst.reported.card + 1 := by
    let A_id := A.filter fun w => (st.strId w).isSome
    let A_nonid := A.filter fun w => ¬ (st.strId w).isSome
    have hA_split : A.card = A_id.card + A_nonid.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hAnonid : A_nonid.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      have hroot : ∀ w ∈ A_nonid, label w = [] := by
        intro w hw
        have hwA := (Finset.mem_filter.mp hw).1
        have hw_nid := (Finset.mem_filter.mp hw).2
        have hw_vis := (Finset.mem_filter.mp hwA).1
        have hw_deg : (st.comEdges w).size < 2 := by have := (Finset.mem_filter.mp hwA).2; omega
        obtain ⟨hw_act, hw_com⟩ := hV_act w hw_vis
        rcases hw_com with h0 | ⟨j, hj, hjeq⟩ | ⟨c₁, c₂, hne, h1, h2⟩
        · exact h0
        · exfalso
          have hsome : st.strId w = some j := (hT.strId_spec w hw_act j).mpr ⟨hj, hjeq.symm⟩
          simp [hsome] at hw_nid
        · exfalso
          have hd1_com : IsActiveComTrieNode S (activeDes S (label w ++ [c₁])) :=
            (activeDes_spec h1).1
          have hd2_com : IsActiveComTrieNode S (activeDes S (label w ++ [c₂])) :=
            (activeDes_spec h2).1
          have hd1_st : IsSTreeNode S (activeDes S (label w ++ [c₁])) :=
            (mem_streeInducedTrieNodes_iff.mp
              ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd1_com))).1
          have hd2_st : IsSTreeNode S (activeDes S (label w ++ [c₂])) :=
            (mem_streeInducedTrieNodes_iff.mp
              ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd2_com))).1
          obtain ⟨d₁, hd₁_act, hd₁_eq⟩ := hC.label_surj _
            ((isOccNode_activeOcc_iff (fun j _ => hstr j)).mpr hd1_st)
          obtain ⟨d₂, hd₂_act, hd₂_eq⟩ := hC.label_surj _
            ((isOccNode_activeOcc_iff (fun j _ => hstr j)).mpr hd2_st)
          have hp1 : label w ++ [c₁] <+: label d₁ := hd₁_eq.symm ▸ (activeDes_spec h1).2.1
          have hp2 : label w ++ [c₂] <+: label d₂ := hd₂_eq.symm ▸ (activeDes_spec h2).2.1
          have hne1 : w ≠ d₁ := fun h => by have := (h ▸ hp1).length_le; simp at this
          have hne2 : w ≠ d₂ := fun h => by have := (h ▸ hp2).length_le; simp at this
          obtain ⟨a₁, ch₁, hlk1, _, _, hch1⟩ := comTrie_exists_child_prefix hC hT hstr hw_act
            hd₁_act (Or.inr (Or.inr ⟨c₁, c₂, hne, h1, h2⟩)) (hd₁_eq ▸ hd1_com)
            ((List.prefix_append _ _).trans hp1) hne1
          obtain ⟨a₂, ch₂, hlk2, _, _, hch2⟩ := comTrie_exists_child_prefix hC hT hstr hw_act
            hd₂_act (Or.inr (Or.inr ⟨c₁, c₂, hne, h1, h2⟩)) (hd₂_eq ▸ hd2_com)
            ((List.prefix_append _ _).trans hp2) hne2
          have ha1 : a₁ = c₁ := by
            have h1' := ((hT.comEdges_spec w hw_act a₁ ch₁).mp hlk1).2.2.2.1.trans hch1
            obtain ⟨r₁, hr₁⟩ := h1'; obtain ⟨r₂, hr₂⟩ := hp1
            have hget : (label w ++ [a₁] ++ r₁)[(label w).length]? =
                (label w ++ [c₁] ++ r₂)[(label w).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          have ha2 : a₂ = c₂ := by
            have h2' := ((hT.comEdges_spec w hw_act a₂ ch₂).mp hlk2).2.2.2.1.trans hch2
            obtain ⟨r₁, hr₁⟩ := h2'; obtain ⟨r₂, hr₂⟩ := hp2
            have hget : (label w ++ [a₂] ++ r₁)[(label w).length]? =
                (label w ++ [c₂] ++ r₂)[(label w).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          subst ha1; subst ha2
          have hwf := hT.comEdges_wf w hw_act
          have hmem1 := (btree_lookup_eq_some_iff hwf).mp hlk1
          have hmem2 := (btree_lookup_eq_some_iff hwf).mp hlk2
          have h1lt : 1 < (st.comEdges w).toList.toFinset.card :=
            Finset.one_lt_card_iff.mpr ⟨(a₁, ch₁), (a₂, ch₂),
              List.mem_toFinset.mpr hmem1, List.mem_toFinset.mpr hmem2,
              fun h => hne (Prod.mk.inj h).1⟩
          have hlen_eq : (st.comEdges w).toList.toFinset.card = (st.comEdges w).size := by
            rw [List.toFinset_card_of_nodup (btree_toList_nodup hwf), BTree.length_toList]
          omega
      exact hC.label_inj w₁ (hV_act w₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1).1
        w₂ (hV_act w₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1).1
        ((hroot w₁ hw₁).trans (hroot w₂ hw₂).symm)
    have hAid : A_id.card ≤ qst.reported.card := by
      have hex : ∀ w ∈ A_id, ∃ e ∈ qst.reported, ∃ j, st.strId w = some j ∧ e.2.1 = j := by
        intro w hw
        have hwA := (Finset.mem_filter.mp hw).1
        have hwsome := (Finset.mem_filter.mp hw).2
        have hw_vis := (Finset.mem_filter.mp hwA).1
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hwsome
        rcases (hVis w).mp hw_vis with h0 | ⟨hw_act, hw_com, _, x, hx, hxw⟩
        · exact absurd h0 (Finset.notMem_empty _)
        · let Cw := xList.toFinset.filter fun y => activeDes S y <+: label w
          have hCw_ne : Cw.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hxw⟩⟩
          obtain ⟨xm, hxm, hmax⟩ := Finset.exists_max_image Cw List.length hCw_ne
          have hxm_f := Finset.mem_filter.mp hxm
          refine ⟨(i, j, xm.length), (hRep _).mpr (Or.inr ⟨w, j, hw_act, hw_com, hj,
            fun _ h => absurd h (Finset.notMem_empty _), xm, List.mem_toFinset.mp hxm_f.1, hxm_f.2,
            fun y hy hyw => hmax y (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hyw⟩), rfl⟩),
            j, hj, rfl⟩
      classical
      let f : ℕ → ℕ × ℕ × ℕ := fun w =>
        if h : w ∈ A_id then Classical.choose (hex w h) else (0, 0, 0)
      have hf_mem : ∀ w ∈ A_id, f w ∈ qst.reported := fun w hw => by
        simp only [f, dite_eq_left hw]; exact (Classical.choose_spec (hex w hw)).1
      have hf_inj : Set.InjOn f (A_id : Set ℕ) := by
        intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_coe] at hw₁ hw₂
        have hs1 := Classical.choose_spec (hex w₁ hw₁)
        have hs2 := Classical.choose_spec (hex w₂ hw₂)
        obtain ⟨j₁, hj₁, he1⟩ := hs1.2
        obtain ⟨j₂, hj₂, he2⟩ := hs2.2
        have hfeq : Classical.choose (hex w₁ hw₁) = Classical.choose (hex w₂ hw₂) := by
          simpa [f, hw₁, hw₂] using heq
        have hjeq : j₁ = j₂ := by rw [← he1, hfeq, he2]
        subst hjeq
        have hw1_act := (hV_act w₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1).1
        have hw2_act := (hV_act w₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1).1
        have h1 := ((hT.strId_spec w₁ hw1_act j₁).mp hj₁).2
        have h2 := ((hT.strId_spec w₂ hw2_act j₁).mp hj₂).2
        exact hC.label_inj w₁ hw1_act w₂ hw2_act (h1.trans h2.symm)
      calc
        A_id.card = (A_id.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ qst.reported.card := Finset.card_le_card fun e he => by
          rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩; exact hf_mem w hw
    omega
  have hsum_cost : ∑ w ∈ qst.visited, ((st.comEdges w).size + 1) ≤ 2 * qst.visited.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; omega
  simp only [Finset.sdiff_empty, Nat.zero_add] at hCost
  rw [hv0_eq] at hcost_c
  refine ⟨hrep_eq, by omega, hcard_le⟩

end ForwardQuery

end Papers.arxiv_2407_17814
