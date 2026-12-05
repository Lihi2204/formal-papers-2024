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

public import Papers.arxiv_2407_17814.DynamicComTrie
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Algorithm-1 Marked DFS Query Engine Directly on `DynamicComTrie`

This module formalizes the marked-DFS query pass (`DynamicComTrie.queryFromChain`) over a
`DynamicComTrie` given any strictly decreasing-length chain `(depth, desNode)` enumerating
`Suffix(S_i) ∩ Trie(𝒮)` above a threshold `ℓ`, shared by both the DAWG-based dynamic algorithm
(Section 5) and the suffix-tree-based fully dynamic algorithm (Section 6).

## Main definitions

* `DynamicQueryState`: mutable DFS traversal state (marked set, visited set, reported overlaps,
  exact operation cost).
* `DynamicComTrie.dfsSubtree`: unmarked subtree DFS over `BTree.toList`.
* `DynamicComTrie.queryFromChain`: Algorithm-1 outer loop with explicit unmarking cost.

## Main results

* `DynamicComTrie.queryFromChain_spec`: proves exact reported overlap set `ℱ_i^{≥ ℓ}` and
  output-sensitive complexity `≤ 4 * |reported| + 4 * |S_i| + 12`.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

/-! ## Section 3: Algorithm-1 Marked DFS Directly on `DynamicComTrie` -/

section Query

variable {α : Type} [LinearOrder α]

/-- Mutable traversal state for marked-DFS Algorithm 1 over `DynamicComTrie`. -/
structure DynamicQueryState where
  /-- Set of marked `DynamicComTrie` node ids (`M`). -/
  marked : Finset ℕ
  /-- Set of all `DynamicComTrie` node ids visited during DFS (`V`). -/
  visited : Finset ℕ
  /-- Reported triples `(i, j, |lspo(S_i, S_j)|)`. -/
  reported : Finset (ℕ × ℕ × ℕ)
  /-- Exact operation count (node visits, child-edge inspections, mark checks). -/
  cost : ℕ

/-- Marked subtree DFS over `DynamicComTrie` from node `u`, reporting `(i, j, depth)` for every
string endpoint `j` in the unmarked subtree rooted at `u` (`main.tex:642–646`). -/
@[expose] def DynamicComTrie.dfsSubtree (ct : DynamicComTrie α) (i depth : ℕ) :
    ℕ → ℕ → DynamicQueryState → DynamicQueryState
  | 0, _, st => st
  | fuel + 1, u, st =>
    let st1 : DynamicQueryState := {
      marked := st.marked
      visited := Insert.insert u st.visited
      reported := match ct.strId u with
        | some j => Insert.insert (i, j, depth) st.reported
        | none => st.reported
      cost := st.cost + 1
    }
    (ct.edges u).toList.foldl (fun acc kv =>
      if kv.2 ∈ acc.marked then
        { acc with cost := acc.cost + 1 }
      else
        ct.dfsSubtree i depth fuel kv.2 { acc with cost := acc.cost + 1 }) st1

/-- Algorithm 1 outer loop over a pre-collected decreasing-depth chain `[(depth, desNode), ...]`
(`main.tex:636–650, 795–802`): visits each `(depth, u)` in order, running `dfsSubtree` if `u` is
not yet marked, and marks `u`. -/
@[expose] def DynamicComTrie.queryFromChainAux (ct : DynamicComTrie α) (i dfsFuel : ℕ) :
    List (ℕ × ℕ) → DynamicQueryState → DynamicQueryState
  | [], st => st
  | (depth, u) :: rest, st =>
    if u ∈ st.marked then
      ct.queryFromChainAux i dfsFuel rest { st with cost := st.cost + 1 }
    else
      let st1 := ct.dfsSubtree i depth dfsFuel u { st with cost := st.cost + 1 }
      let st2 := { st1 with marked := Insert.insert u st1.marked, cost := st1.cost + 1 }
      ct.queryFromChainAux i dfsFuel rest st2

/-- Entry point for Algorithm 1 on `DynamicComTrie` given chain `[(depth, desNode), ...]`. -/
@[expose] def DynamicComTrie.queryFromChain (ct : DynamicComTrie α) (i : ℕ)
    (chain : List (ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) × ℕ :=
  let st := ct.queryFromChainAux i (ct.numNodes + 1) chain ⟨∅, ∅, ∅, 0⟩
  -- Include explicit `|st.marked|` unmarking cost at the end of Step (3).
  (st.reported, st.cost + st.marked.card + 1)

/-- Number of `DynamicComTrie` nodes in the subtree of `u` (strictly decreasing on every child edge,
always bounded by `ct.numNodes`). -/
private def subtreeCard (ct : DynamicComTrie α) (u : ℕ) : ℕ :=
  ((Finset.range ct.numNodes).filter fun w => ct.nodeStr u <+: ct.nodeStr w).card

private theorem subtreeCard_pos {ct : DynamicComTrie α} {u : ℕ} (hu : u < ct.numNodes) :
    0 < subtreeCard ct u :=
  Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, List.prefix_rfl⟩⟩

private theorem subtreeCard_le {ct : DynamicComTrie α} (u : ℕ) :
    subtreeCard ct u ≤ ct.numNodes := by
  calc
    subtreeCard ct u ≤ (Finset.range ct.numNodes).card := Finset.card_filter_le _ _
    _ = ct.numNodes := Finset.card_range _

private theorem subtreeCard_child_lt {S : List (List α)} {ct : DynamicComTrie α} (hV : ct.Valid S)
    {u ch : ℕ} {c : α} (hu : u < ct.numNodes) (hlk : BTree.lookup c (ct.edges u) = some ch) :
    subtreeCard ct ch < subtreeCard ct u := by
  obtain ⟨hch, huc, _⟩ := (hV.edges_spec u hu c ch).mp hlk
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, fun heq => ?_⟩)
  · have hwf := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwf.1, ((List.prefix_append _ _).trans huc).trans hwf.2⟩
  · have hu_in : u ∈ (Finset.range ct.numNodes).filter fun w => ct.nodeStr ch <+: ct.nodeStr w := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, List.prefix_rfl⟩
    have h1 := (Finset.mem_filter.mp hu_in).2.length_le
    have h2 := huc.length_le; simp at h2; omega

/-- Helper: reachability from `u` in `ct` avoiding `M` coincides with `str(u) <+: str(w)` and
no `m ∈ M` satisfies `str(u) <+: str(m) <+: str(w)`. -/
private def UnmarkedReach (ct : DynamicComTrie α) (M : Finset ℕ) (u w : ℕ) : Prop :=
  w < ct.numNodes ∧ ct.nodeStr u <+: ct.nodeStr w ∧
    ∀ m ∈ M, m < ct.numNodes → ct.nodeStr u <+: ct.nodeStr m → ¬ ct.nodeStr m <+: ct.nodeStr w

private theorem unmarkedReach_disjoint_children {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {M : Finset ℕ} {u c₁ c₂ : ℕ} {a₁ a₂ : α} (hu : u < ct.numNodes)
    (h1 : BTree.lookup a₁ (ct.edges u) = some c₁) (h2 : BTree.lookup a₂ (ct.edges u) = some c₂)
    (hne : a₁ ≠ a₂) {w : ℕ} (hr1 : UnmarkedReach ct M c₁ w) (hr2 : UnmarkedReach ct M c₂ w) :
    False := by
  have hp1 := (((hV.edges_spec u hu a₁ c₁).mp h1).2.1).trans hr1.2.1
  have hp2 := (((hV.edges_spec u hu a₂ c₂).mp h2).2.1).trans hr2.2.1
  obtain ⟨r₁, hr₁⟩ := hp1; obtain ⟨r₂, hr₂⟩ := hp2
  have hget : (ct.nodeStr u ++ [a₁] ++ r₁)[(ct.nodeStr u).length]? =
      (ct.nodeStr u ++ [a₂] ++ r₂)[(ct.nodeStr u).length]? := by rw [hr₁, hr₂]
  exact hne (by simpa [List.append_assoc] using hget)

private theorem unmarkedReach_of_child {S : List (List α)} {ct : DynamicComTrie α} (hV : ct.Valid S)
    {M : Finset ℕ} {u ch w : ℕ} {a : α} (hu : u < ct.numNodes) (huM : u ∉ M)
    (hlk : BTree.lookup a (ct.edges u) = some ch) :
    UnmarkedReach ct M ch w → UnmarkedReach ct M u w := by
  rintro ⟨hw, hchw, hnom⟩
  obtain ⟨hch, huc, hmid⟩ := (hV.edges_spec u hu a ch).mp hlk
  refine ⟨hw, ((List.prefix_append _ _).trans huc).trans hchw, fun m hm hm_lt hum hmw => ?_⟩
  have hcm : ct.nodeStr ch <+: ct.nodeStr m := by
    have hmu : m ≠ u := fun h => huM (h ▸ hm)
    by_cases hle : (ct.nodeStr m).length ≤ (ct.nodeStr ch).length
    · have hmc : ct.nodeStr m <+: ct.nodeStr ch := List.prefix_of_prefix_length_le hmw hchw hle
      rcases hmid (ct.nodeStr m) (hV.nodeStr_mem m hm_lt) hum hmc with h1 | h2
      · exact absurd (hV.nodeStr_inj m hm_lt u hu h1) hmu
      · rw [h2]
    · exact List.prefix_of_prefix_length_le hchw hmw (by omega)
  exact hnom m hm hm_lt hcm hmw

private theorem unmarkedReach_iff_eq_or_child {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {M : Finset ℕ} {u w : ℕ} (hu : u < ct.numNodes) (huM : u ∉ M) :
    UnmarkedReach ct M u w ↔
      w = u ∨ ∃ a ch, BTree.lookup a (ct.edges u) = some ch ∧ ch ∉ M ∧
        UnmarkedReach ct M ch w := by
  constructor
  · rintro ⟨hw, huw, hnom⟩
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      obtain ⟨a, ch, hlk, hch, hchw⟩ := hV.exists_child_prefix hu hw huw (Ne.symm hwu)
      have huch := ((hV.edges_spec u hu a ch).mp hlk).2.1
      have hchM : ch ∉ M := fun hm =>
        hnom ch hm hch ((List.prefix_append _ _).trans huch) hchw
      refine ⟨a, ch, hlk, hchM, hw, hchw, fun m hm hm_lt hcm hmw =>
        hnom m hm hm_lt (((List.prefix_append _ _).trans huch).trans hcm) hmw⟩
  · rintro (hwu | ⟨a, ch, hlk, _, hreach⟩)
    · rw [hwu]
      refine ⟨hu, List.prefix_rfl, fun m hm hm_lt hum hmu => ?_⟩
      have hmeq : m = u := hV.nodeStr_inj m hm_lt u hu
        (hum.eq_of_length (Nat.le_antisymm hum.length_le hmu.length_le)).symm
      exact huM (hmeq ▸ hm)
    · exact unmarkedReach_of_child hV hu huM hlk hreach

private theorem dfsSubtree_spec {S : List (List α)} {ct : DynamicComTrie α} (hV : ct.Valid S)
    (i depth : ℕ) :
    ∀ (fuel u : ℕ) (st : DynamicQueryState),
      u < ct.numNodes →
      subtreeCard ct u ≤ fuel →
      u ∉ st.marked →
      (∀ w ∈ st.visited, w < ct.numNodes) →
      (∀ w, UnmarkedReach ct st.marked u w → w ∉ st.visited) →
      let st' := ct.dfsSubtree i depth fuel u st
      st'.marked = st.marked ∧
      (∀ w, w ∈ st'.visited ↔ w ∈ st.visited ∨ UnmarkedReach ct st.marked u w) ∧
      (∀ e, e ∈ st'.reported ↔ e ∈ st.reported ∨
        ∃ w j, UnmarkedReach ct st.marked u w ∧ ct.strId w = some j ∧ e = (i, j, depth)) ∧
      st'.cost = st.cost +
        ∑ w ∈ st'.visited \ st.visited, ((ct.edges w).size + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u st hu hfuel _ _ _
    have := subtreeCard_pos hu; omega
  | succ fuel ih =>
    intro u st hu hfuel huM hvis_lt hdisj_init
    simp only [DynamicComTrie.dfsSubtree]
    let st1 : DynamicQueryState := {
      marked := st.marked
      visited := Insert.insert u st.visited
      reported := match ct.strId u with
        | some j => Insert.insert (i, j, depth) st.reported
        | none => st.reported
      cost := st.cost + 1
    }
    have hu_not_vis : u ∉ st.visited :=
      hdisj_init u ((unmarkedReach_iff_eq_or_child hV hu huM).mpr (Or.inl rfl))
    -- Fold invariant over any suffix `xs` of `(ct.edges u).toList`.
    have hfold : ∀ (xs : List (α × ℕ)) (acc : DynamicQueryState),
        xs.Nodup →
        (xs.map Prod.fst).Nodup →
        (∀ kv ∈ xs, BTree.lookup kv.1 (ct.edges u) = some kv.2) →
        acc.marked = st.marked →
        (∀ w ∈ acc.visited, w < ct.numNodes) →
        (∀ kv ∈ xs, kv.2 ∉ st.marked → ∀ w, UnmarkedReach ct st.marked kv.2 w → w ∉ acc.visited) →
        let acc' := xs.foldl (fun a kv =>
          if kv.2 ∈ a.marked then { a with cost := a.cost + 1 }
          else ct.dfsSubtree i depth fuel kv.2 { a with cost := a.cost + 1 }) acc
        acc'.marked = st.marked ∧
        (∀ w, w ∈ acc'.visited ↔ w ∈ acc.visited ∨
          ∃ kv ∈ xs, kv.2 ∉ st.marked ∧ UnmarkedReach ct st.marked kv.2 w) ∧
        (∀ e, e ∈ acc'.reported ↔ e ∈ acc.reported ∨
          ∃ kv ∈ xs, kv.2 ∉ st.marked ∧
            ∃ w j, UnmarkedReach ct st.marked kv.2 w ∧ ct.strId w = some j ∧ e = (i, j, depth)) ∧
        acc'.cost = acc.cost + xs.length +
          ∑ w ∈ acc'.visited \ acc.visited, ((ct.edges w).size + 1) := by
      intro xs
      induction xs with
      | nil =>
        intro acc _ _ _ hM _ _
        simp [hM]
      | cons kv rest ihr =>
        intro acc hnd hnd_k hlk_xs hM hacc_lt hacc_disj
        dsimp only
        simp only [List.foldl_cons]
        have hkv_lk : BTree.lookup kv.1 (ct.edges u) = some kv.2 := hlk_xs kv List.mem_cons_self
        have hch_lt : kv.2 < ct.numNodes := ((hV.edges_spec u hu kv.1 kv.2).mp hkv_lk).1
        have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
        have hnd_kr : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd_k).2
        have hk_not_r : kv.1 ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd_k).1
        have hlk_r : ∀ p ∈ rest, BTree.lookup p.1 (ct.edges u) = some p.2 :=
          fun p hp => hlk_xs p (List.mem_cons_of_mem kv hp)
        by_cases hkvM : kv.2 ∈ st.marked
        · have hkvM' : kv.2 ∈ acc.marked := hM.symm ▸ hkvM
          simp only [hkvM', ↓reduceIte]
          have hrec := ihr { acc with cost := acc.cost + 1 } hnd_r hnd_kr hlk_r hM hacc_lt
            (fun p hp => hacc_disj p (List.mem_cons_of_mem kv hp))
          dsimp only at hrec ⊢
          obtain ⟨hM', hV', hR', hC'⟩ := hrec
          refine ⟨hM', fun w => ?_, fun e => ?_, ?_⟩
          · rw [hV' w]; simp [hkvM]
          · rw [hR' e]; simp [hkvM]
          · simp only [List.length_cons]; omega
        · have hkvM' : kv.2 ∉ acc.marked := hM.symm ▸ hkvM
          simp only [hkvM', ↓reduceIte]
          have hsub_lt : subtreeCard ct kv.2 ≤ fuel := by
            have := subtreeCard_child_lt hV hu hkv_lk; omega
          have hstep := ih kv.2 { acc with cost := acc.cost + 1 } hch_lt hsub_lt
            (hM.symm ▸ hkvM) hacc_lt
            (fun w hw => hacc_disj kv List.mem_cons_self hkvM w (hM ▸ hw))
          dsimp only at hstep ⊢
          set mid := ct.dfsSubtree i depth fuel kv.2 { acc with cost := acc.cost + 1 }
          obtain ⟨hM1, hV1, hR1, hC1⟩ := hstep
          rw [hM] at hM1 hV1 hR1
          have hmid_lt : ∀ w ∈ mid.visited, w < ct.numNodes := fun w hw =>
            ((hV1 w).mp hw).elim (hacc_lt w) (fun hr => hr.1)
          have hmid_disj : ∀ p ∈ rest, p.2 ∉ st.marked → ∀ w,
              UnmarkedReach ct st.marked p.2 w → w ∉ mid.visited := by
            intro p hp hpM w hpw hwm
            rcases (hV1 w).mp hwm with hacc_w | hkv_w
            · exact hacc_disj p (List.mem_cons_of_mem kv hp) hpM w hpw hacc_w
            · have hne_k : kv.1 ≠ p.1 := fun heq => hk_not_r (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
              exact unmarkedReach_disjoint_children hV hu hkv_lk (hlk_r p hp) hne_k hkv_w hpw
          have hrec := ihr mid hnd_r hnd_kr hlk_r hM1 hmid_lt hmid_disj
          dsimp only at hrec ⊢
          set acc' := rest.foldl (fun a kv =>
            if kv.2 ∈ a.marked then { a with cost := a.cost + 1 }
            else ct.dfsSubtree i depth fuel kv.2 { a with cost := a.cost + 1 }) mid
          obtain ⟨hM2, hV2, hR2, hC2⟩ := hrec
          have hacc_sub_mid : acc.visited ⊆ mid.visited := fun w hw => (hV1 w).mpr (Or.inl hw)
          have hmid_sub_acc' : mid.visited ⊆ acc'.visited := fun w hw => (hV2 w).mpr (Or.inl hw)
          have hdiff_split : acc'.visited \ acc.visited =
              (acc'.visited \ mid.visited) ∪ (mid.visited \ acc.visited) := by
            ext w; simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨ha', hna⟩
              by_cases hm : w ∈ mid.visited
              · exact Or.inr ⟨hm, hna⟩
              · exact Or.inl ⟨ha', hm⟩
            · rintro (⟨ha', hm⟩ | ⟨hm, hna⟩)
              · exact ⟨ha', fun ha => hm (hacc_sub_mid ha)⟩
              · exact ⟨hmid_sub_acc' hm, hna⟩
          have hdiff_disj : Disjoint (acc'.visited \ mid.visited) (mid.visited \ acc.visited) := by
            rw [Finset.disjoint_left]
            intro w h1 h2
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          refine ⟨hM2, fun w => ?_, fun e => ?_, ?_⟩
          · rw [hV2 w, hV1 w]
            simp only [List.mem_cons, exists_eq_or_imp, hkvM, not_false_eq_true, true_and, or_assoc]
          · rw [hR2 e, hR1 e]
            simp only [List.mem_cons, exists_eq_or_imp, hkvM, not_false_eq_true, true_and, or_assoc]
          · rw [hdiff_split, Finset.sum_union hdiff_disj, hC2, hC1]
            simp only [List.length_cons]
            omega
    have hwf_u := hV.edges_wf u hu
    have hnd_u := btree_toList_nodup hwf_u
    have hnd_ku : ((ct.edges u).toList.map Prod.fst).Nodup := by
      simpa [BTree.keys] using hwf_u.sorted.nodup_keys
    have hlk_u : ∀ kv ∈ (ct.edges u).toList, BTree.lookup kv.1 (ct.edges u) = some kv.2 :=
      fun kv hkv => (btree_lookup_eq_some_iff hwf_u).mpr hkv
    have hst1_lt : ∀ w ∈ st1.visited, w < ct.numNodes := fun w hw => by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hu
      · exact hvis_lt w hw'
    have hst1_disj : ∀ kv ∈ (ct.edges u).toList, kv.2 ∉ st.marked → ∀ w,
        UnmarkedReach ct st.marked kv.2 w → w ∉ st1.visited := by
      intro kv hkv _ w hkw hwm
      rcases Finset.mem_insert.mp hwm with hwu | hw'
      · rw [hwu] at hkw
        have huc := ((hV.edges_spec u hu kv.1 kv.2).mp (hlk_u kv hkv)).2.1
        have h1 := huc.length_le; have h2 := hkw.2.1.length_le; simp at h1; omega
      · exact hdisj_init w (unmarkedReach_of_child hV hu huM (hlk_u kv hkv) hkw) hw'
    have hres := hfold (ct.edges u).toList st1 hnd_u hnd_ku hlk_u rfl hst1_lt hst1_disj
    dsimp only at hres ⊢
    set st' := (ct.edges u).toList.foldl (fun a kv =>
      if kv.2 ∈ a.marked then { a with cost := a.cost + 1 }
      else ct.dfsSubtree i depth fuel kv.2 { a with cost := a.cost + 1 }) st1
    obtain ⟨hM', hV', hR', hC'⟩ := hres
    have hreach_child_iff : ∀ w,
        (∃ kv ∈ (ct.edges u).toList, kv.2 ∉ st.marked ∧ UnmarkedReach ct st.marked kv.2 w) ↔
        (∃ a ch, BTree.lookup a (ct.edges u) = some ch ∧ ch ∉ st.marked ∧
          UnmarkedReach ct st.marked ch w) := fun w => by
      constructor
      · rintro ⟨⟨a, ch⟩, hmem, hM_ch, hr⟩; exact ⟨a, ch, hlk_u _ hmem, hM_ch, hr⟩
      · rintro ⟨a, ch, hlk, hM_ch, hr⟩
        exact ⟨(a, ch), (btree_lookup_eq_some_iff hwf_u).mp hlk, hM_ch, hr⟩
    have hvis_eq : ∀ w, w ∈ st'.visited ↔ w ∈ st.visited ∨ UnmarkedReach ct st.marked u w := by
      intro w
      rw [hV' w, unmarkedReach_iff_eq_or_child hV hu huM, hreach_child_iff w]
      simp only [st1, Finset.mem_insert]
      constructor
      · rintro ((rfl | hw) | hr)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hw
        · exact Or.inr (Or.inr hr)
      · rintro (hw | rfl | hr)
        · exact Or.inl (Or.inr hw)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hr
    have hst1_diff : st'.visited \ st.visited = Insert.insert u (st'.visited \ st1.visited) := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_insert, st1]
      constructor
      · rintro ⟨hw', hnw⟩
        by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr ⟨hw', fun h => h.elim hwu hnw⟩
      · rintro (hwu | ⟨hw', hn1⟩)
        · rw [hwu]
          exact ⟨(hV' u).mpr (Or.inl (Finset.mem_insert_self u _)), hu_not_vis⟩
        · exact ⟨hw', fun h => hn1 (Or.inr h)⟩
    have hu_not_diff : u ∉ st'.visited \ st1.visited := by
      simp [st1]
    refine ⟨hM', hvis_eq, fun e => ?_, ?_⟩
    · rw [hR' e]
      constructor
      · intro he
        rcases he with he1 | ⟨kv, hkv, _, w, j, hrw, hj, rfl⟩
        · simp only [st1] at he1
          cases hid : ct.strId u with
          | none => rw [hid] at he1; exact Or.inl he1
          | some j =>
            rw [hid] at he1
            rcases Finset.mem_insert.mp he1 with rfl | he0
            · exact Or.inr ⟨u, j, (unmarkedReach_iff_eq_or_child hV hu huM).mpr (Or.inl rfl),
                hid, rfl⟩
            · exact Or.inl he0
        · exact Or.inr ⟨w, j, unmarkedReach_of_child hV hu huM (hlk_u kv hkv) hrw, hj, rfl⟩
      · rintro (he0 | ⟨w, j, hrw, hj, rfl⟩)
        · left; simp only [st1]
          cases ct.strId u with
          | none => exact he0
          | some _ => exact Finset.mem_insert_of_mem he0
        · rcases (unmarkedReach_iff_eq_or_child hV hu huM).mp hrw with rfl | ⟨a, ch, hlk, hchM, hrc⟩
          · left; simp [st1, hj]
          · right
            exact ⟨(a, ch), (btree_lookup_eq_some_iff hwf_u).mp hlk, hchM, w, j, hrc, hj, rfl⟩
    · rw [hst1_diff, Finset.sum_insert hu_not_diff, hC', BTree.length_toList]
      simp only [st1]; omega

/-- Inductive invariant for `DynamicComTrie.queryFromChainAux` over a strictly decreasing-depth
chain `chain` of `(x.length, u)` pairs representing `xList : List (List α)`. -/
private theorem queryFromChainAux_spec {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) (i : ℕ) :
    ∀ (xList : List (List α)) (chain : List (ℕ × ℕ)) (st : DynamicQueryState),
      (hlen : xList.length = chain.length) →
      (∀ k (hk : k < xList.length),
        IsNode S xList[k] ∧
        (chain[k]'(hlen ▸ hk)).1 = xList[k].length ∧
        (chain[k]'(hlen ▸ hk)).2 < ct.numNodes ∧
        ct.nodeStr (chain[k]'(hlen ▸ hk)).2 = des S xList[k]) →
      xList.Pairwise (fun a b => b.length < a.length) →
      (∀ m ∈ st.marked, m < ct.numNodes) →
      (∀ w ∈ st.visited, w < ct.numNodes) →
      (∀ m ∈ st.marked, ∀ x ∈ xList, ¬ (ct.nodeStr m <+: des S x ∧ ct.nodeStr m ≠ des S x)) →
      (∀ w, w ∈ st.visited ↔ ∃ m ∈ st.marked, ct.nodeStr m <+: ct.nodeStr w ∧ w < ct.numNodes) →
      let st' := ct.queryFromChainAux i (ct.numNodes + 1) chain st
      (∀ m, m ∈ st'.marked ↔ m ∈ st.marked ∨
        ∃ x ∈ xList, m < ct.numNodes ∧ ct.nodeStr m = des S x) ∧
      (∀ w, w ∈ st'.visited ↔ w ∈ st.visited ∨
        (w < ct.numNodes ∧ (∀ m ∈ st.marked, ¬ ct.nodeStr m <+: ct.nodeStr w) ∧
          ∃ x ∈ xList, des S x <+: ct.nodeStr w)) ∧
      (∀ e, e ∈ st'.reported ↔ e ∈ st.reported ∨
        ∃ w j, w < ct.numNodes ∧ ct.strId w = some j ∧
          (∀ m ∈ st.marked, ¬ ct.nodeStr m <+: ct.nodeStr w) ∧
          ∃ x ∈ xList, des S x <+: ct.nodeStr w ∧
            (∀ y ∈ xList, des S y <+: ct.nodeStr w → y.length ≤ x.length) ∧
            e = (i, j, x.length)) ∧
      st'.cost ≤ st.cost + 2 * chain.length +
        ∑ w ∈ st'.visited \ st.visited, ((ct.edges w).size + 1) := by
  intro xList
  induction xList with
  | nil =>
    intro chain st hlen _ _ _ _ _ _
    cases chain with
    | nil => simp [DynamicComTrie.queryFromChainAux]
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    intro chain st hlen hcorr hpw hM_lt hV_lt hnom_init hvis_char
    cases chain with
    | nil => simp at hlen
    | cons du chRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx0 := hcorr 0 (by simp)
      simp only [List.getElem_cons_zero] at hx0
      obtain ⟨hx_node, hdu1, hu_lt, hu_eq⟩ := hx0
      have hpw_cons := List.pairwise_cons.mp hpw
      have hrest_lt : ∀ y ∈ rest, y.length < x.length := hpw_cons.1
      have hcorr_r : ∀ k (hk : k < rest.length),
          IsNode S rest[k] ∧ (chRest[k]'(hlen ▸ hk)).1 = rest[k].length ∧
          (chRest[k]'(hlen ▸ hk)).2 < ct.numNodes ∧
          ct.nodeStr (chRest[k]'(hlen ▸ hk)).2 = des S rest[k] := fun k hk => by
        have h := hcorr (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h
        exact h
      simp only [DynamicComTrie.queryFromChainAux]
      by_cases huM : du.2 ∈ st.marked
      · simp only [huM, ↓reduceIte]
        have hrec := ih chRest { st with cost := st.cost + 1 } hlen hcorr_r hpw_cons.2
          hM_lt hV_lt (fun m hm y hy => hnom_init m hm y (List.mem_cons_of_mem x hy)) hvis_char
        dsimp only at hrec ⊢
        obtain ⟨hM', hV', hR', hC'⟩ := hrec
        refine ⟨fun m => ?_, fun w => ?_, fun e => ?_, ?_⟩
        · rw [hM' m]
          constructor
          · rintro (hm | ⟨y, hy, hmlt, hmeq⟩)
            · exact Or.inl hm
            · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hmlt, hmeq⟩
          · rintro (hm | ⟨y, hy, hmlt, hmeq⟩)
            · exact Or.inl hm
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact Or.inl (hV.nodeStr_inj m hmlt du.2 hu_lt (hmeq.trans hu_eq.symm) ▸ huM)
              · exact Or.inr ⟨y, hy', hmlt, hmeq⟩
        · rw [hV' w]
          constructor
          · rintro (hw | ⟨hwlt, hnom, y, hy, hyw⟩)
            · exact Or.inl hw
            · exact Or.inr ⟨hwlt, hnom, y, List.mem_cons_of_mem x hy, hyw⟩
          · rintro (hw | ⟨hwlt, hnom, y, hy, hyw⟩)
            · exact Or.inl hw
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact absurd (hu_eq.symm ▸ hyw) (hnom du.2 huM)
              · exact Or.inr ⟨hwlt, hnom, y, hy', hyw⟩
        · rw [hR' e]
          constructor
          · rintro (he | ⟨w, j, hwlt, hj, hnom, y, hy, hyw, hmax, rfl⟩)
            · exact Or.inl he
            · refine Or.inr ⟨w, j, hwlt, hj, hnom, y, List.mem_cons_of_mem x hy, hyw,
                fun z hz hzw => ?_, rfl⟩
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact absurd (hu_eq.symm ▸ hzw) (hnom du.2 huM)
              · exact hmax z hz' hzw
          · rintro (he | ⟨w, j, hwlt, hj, hnom, y, hy, hyw, hmax, rfl⟩)
            · exact Or.inl he
            · rcases List.mem_cons.mp hy with rfl | hy'
              · exact absurd (hu_eq.symm ▸ hyw) (hnom du.2 huM)
              · exact Or.inr ⟨w, j, hwlt, hj, hnom, y, hy', hyw,
                  fun z hz hzw => hmax z (List.mem_cons_of_mem x hz) hzw, rfl⟩
        · simp only [List.length_cons]; omega
      · simp only [huM, ↓reduceIte]
        have hu_no_m : ∀ m ∈ st.marked, ¬ ct.nodeStr m <+: ct.nodeStr du.2 := by
          intro m hm hmu
          by_cases heq : ct.nodeStr m = ct.nodeStr du.2
          · exact huM (hV.nodeStr_inj m (hM_lt m hm) du.2 hu_lt heq ▸ hm)
          · exact hnom_init m hm x List.mem_cons_self ⟨hu_eq ▸ hmu, hu_eq ▸ heq⟩
        have hreach_iff : ∀ w, UnmarkedReach ct st.marked du.2 w ↔
            w < ct.numNodes ∧ des S x <+: ct.nodeStr w ∧
              ∀ m ∈ st.marked, ¬ ct.nodeStr m <+: ct.nodeStr w := by
          intro w
          constructor
          · rintro ⟨hw, huw, hnom⟩
            refine ⟨hw, hu_eq ▸ huw, fun m hm hmw => ?_⟩
            by_cases hle : (ct.nodeStr m).length ≤ (ct.nodeStr du.2).length
            · exact hu_no_m m hm (List.prefix_of_prefix_length_le hmw huw hle)
            · exact hnom m hm (hM_lt m hm) (List.prefix_of_prefix_length_le huw hmw (by omega)) hmw
          · rintro ⟨hw, hxw, hnom⟩
            exact ⟨hw, hu_eq.symm ▸ hxw, fun m hm _ _ hmw => hnom m hm hmw⟩
        have hdisj_u : ∀ w, UnmarkedReach ct st.marked du.2 w → w ∉ st.visited := by
          intro w hrw hwm
          obtain ⟨m, hm, hmw, _⟩ := (hvis_char w).mp hwm
          exact ((hreach_iff w).mp hrw).2.2 m hm hmw
        have hsub := dfsSubtree_spec hV i du.1 (ct.numNodes + 1) du.2
          { st with cost := st.cost + 1 }
          hu_lt (Nat.le_succ_of_le (subtreeCard_le du.2)) huM hV_lt hdisj_u
        dsimp only at hsub ⊢
        set st1 := ct.dfsSubtree i du.1 (ct.numNodes + 1) du.2 { st with cost := st.cost + 1 }
        obtain ⟨hM1, hV1, hR1, hC1⟩ := hsub
        let st2 : DynamicQueryState :=
          { st1 with marked := Insert.insert du.2 st1.marked, cost := st1.cost + 1 }
        have hM2_lt : ∀ m ∈ st2.marked, m < ct.numNodes := fun m hm => by
          simp only [st2, hM1, Finset.mem_insert] at hm
          exact hm.elim (fun h => h ▸ hu_lt) (hM_lt m)
        have hV2_lt : ∀ w ∈ st2.visited, w < ct.numNodes := fun w hw =>
          ((hV1 w).mp hw).elim (hV_lt w) (fun hr => hr.1)
        have hnom2 : ∀ m ∈ st2.marked, ∀ y ∈ rest,
            ¬ (ct.nodeStr m <+: des S y ∧ ct.nodeStr m ≠ des S y) := by
          intro m hm y hy ⟨hpref, hne⟩
          simp only [st2, hM1, Finset.mem_insert] at hm
          rcases hm with rfl | hm0
          · rw [hu_eq] at hpref hne
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
            have hy_node : IsNode S rest[k] := (hcorr_r k hk).1
            have hy_lt : rest[k].length < x.length := hrest_lt _ (List.getElem_mem hk)
            exact hne (des_eq_of_prefix_of_length_lt hx_node hy_node hy_lt hpref)
          · exact hnom_init m hm0 y (List.mem_cons_of_mem x hy) ⟨hpref, hne⟩
        have hvis2_char : ∀ w, w ∈ st2.visited ↔
            ∃ m ∈ st2.marked, ct.nodeStr m <+: ct.nodeStr w ∧ w < ct.numNodes := by
          intro w
          change w ∈ st1.visited ↔ _
          rw [hV1 w, hvis_char w, hreach_iff w]
          simp only [st2, hM1, Finset.mem_insert, exists_eq_or_imp, hu_eq]
          constructor
          · rintro (⟨m, hm, hmw, hw⟩ | ⟨hw, hxw, _⟩)
            · exact Or.inr ⟨m, hm, hmw, hw⟩
            · exact Or.inl ⟨hxw, hw⟩
          · rintro (⟨hxw, hw⟩ | ⟨m, hm, hmw, hw⟩)
            · by_cases hcov : ∃ m ∈ st.marked, ct.nodeStr m <+: ct.nodeStr w
              · rcases hcov with ⟨m, hm, hmw⟩; exact Or.inl ⟨m, hm, hmw, hw⟩
              · push Not at hcov; exact Or.inr ⟨hw, hxw, hcov⟩
            · exact Or.inl ⟨m, hm, hmw, hw⟩
        have hrec := ih chRest st2 hlen hcorr_r hpw_cons.2 hM2_lt hV2_lt hnom2 hvis2_char
        dsimp only at hrec ⊢
        set st' := ct.queryFromChainAux i (ct.numNodes + 1) chRest st2
        obtain ⟨hM', hV', hR', hC'⟩ := hrec
        have hst_sub_st1 : st.visited ⊆ st1.visited := fun w hw => (hV1 w).mpr (Or.inl hw)
        have hst1_sub_st' : st1.visited ⊆ st'.visited := fun w hw => (hV' w).mpr (Or.inl hw)
        have hdiff_split : st'.visited \ st.visited =
            (st'.visited \ st1.visited) ∪ (st1.visited \ st.visited) := by
          ext w; simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨ha', hna⟩
            by_cases hm : w ∈ st1.visited
            · exact Or.inr ⟨hm, hna⟩
            · exact Or.inl ⟨ha', hm⟩
          · rintro (⟨ha', hm⟩ | ⟨hm, hna⟩)
            · exact ⟨ha', fun ha => hm (hst_sub_st1 ha)⟩
            · exact ⟨hst1_sub_st' hm, hna⟩
        have hdiff_disj : Disjoint (st'.visited \ st1.visited) (st1.visited \ st.visited) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        refine ⟨fun m => ?_, fun w => ?_, fun e => ?_, ?_⟩
        · rw [hM' m]
          simp only [st2, hM1, Finset.mem_insert, List.mem_cons, exists_eq_or_imp]
          constructor
          · rintro ((rfl | hm0) | ⟨y, hy, hmlt, hmeq⟩)
            · exact Or.inr (Or.inl ⟨hu_lt, hu_eq⟩)
            · exact Or.inl hm0
            · exact Or.inr (Or.inr ⟨y, hy, hmlt, hmeq⟩)
          · rintro (hm0 | ⟨hmlt, hmeq⟩ | ⟨y, hy, hmlt, hmeq⟩)
            · exact Or.inl (Or.inr hm0)
            · exact Or.inl (Or.inl (hV.nodeStr_inj m hmlt du.2 hu_lt (hmeq.trans hu_eq.symm)))
            · exact Or.inr ⟨y, hy, hmlt, hmeq⟩
        · rw [hV' w]
          change w ∈ st1.visited ∨ _ ↔ _
          rw [hV1 w, hreach_iff w]
          simp only [st2, hM1, Finset.mem_insert, forall_eq_or_imp, hu_eq, List.mem_cons,
            exists_eq_or_imp]
          constructor
          · rintro ((hw0 | ⟨hwlt, hxw, hnom⟩) | ⟨hwlt, ⟨_, hnom⟩, y, hy, hyw⟩)
            · exact Or.inl hw0
            · exact Or.inr ⟨hwlt, hnom, Or.inl hxw⟩
            · exact Or.inr ⟨hwlt, hnom, Or.inr ⟨y, hy, hyw⟩⟩
          · rintro (hw0 | ⟨hwlt, hnom, hxw | ⟨y, hy, hyw⟩⟩)
            · exact Or.inl (Or.inl hw0)
            · exact Or.inl (Or.inr ⟨hwlt, hxw, hnom⟩)
            · by_cases hx_cov : des S x <+: ct.nodeStr w
              · exact Or.inl (Or.inr ⟨hwlt, hx_cov, hnom⟩)
              · exact Or.inr ⟨hwlt, ⟨hx_cov, hnom⟩, y, hy, hyw⟩
        · rw [hR' e]
          change e ∈ st1.reported ∨ _ ↔ _
          rw [hR1 e]
          simp only [st2, hM1, Finset.mem_insert, forall_eq_or_imp, hu_eq]
          constructor
          · rintro ((he0 | ⟨w, j, hrw, hj, rfl⟩) |
                ⟨w, j, hwlt, hj, ⟨hnx, hnom⟩, y, hy, hyw, hmax, rfl⟩)
            · exact Or.inl he0
            · obtain ⟨hwlt, hxw, hnom⟩ := (hreach_iff w).mp hrw
              refine Or.inr ⟨w, j, hwlt, hj, hnom, x, List.mem_cons_self, hxw,
                fun z hz _ => ?_, by rw [hdu1]⟩
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact le_rfl
              · exact le_of_lt (hrest_lt z hz')
            · refine Or.inr ⟨w, j, hwlt, hj, hnom, y, List.mem_cons_of_mem x hy, hyw,
                fun z hz hzw => ?_, rfl⟩
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact absurd hzw hnx
              · exact hmax z hz' hzw
          · rintro (he0 | ⟨w, j, hwlt, hj, hnom, z, hz, hzw, hmax, rfl⟩)
            · exact Or.inl (Or.inl he0)
            · rcases List.mem_cons.mp hz with rfl | hz'
              · exact Or.inl (Or.inr ⟨w, j, (hreach_iff w).mpr ⟨hwlt, hzw, hnom⟩, hj, by rw [hdu1]⟩)
              · have hnx : ¬ des S x <+: ct.nodeStr w := fun hxw => by
                  have h1 := hmax x List.mem_cons_self hxw
                  have h2 := hrest_lt z hz'
                  omega
                exact Or.inr ⟨w, j, hwlt, hj, ⟨hnx, hnom⟩, z, hz', hzw,
                  fun y hy hyw => hmax y (List.mem_cons_of_mem x hy) hyw, rfl⟩
        · rw [hdiff_split, Finset.sum_union hdiff_disj]
          change st'.cost ≤ st2.cost + 2 * chRest.length +
            ∑ w ∈ st'.visited \ st1.visited, ((ct.edges w).size + 1) at hC'
          simp only [st2, List.length_cons] at hC' ⊢
          omega

/-- **Correctness and output-sensitive complexity of `DynamicComTrie.queryFromChain`**
(`main.tex:636–650, 795–802`):
Given any valid `DynamicComTrie` for `S`, query string index `i < S.length`, threshold `ℓ`, and
strictly decreasing-length chain `chain` matching `xList = {x <:+ S[i] | IsNode S x ∧ ℓ ≤ |x|}`,
`ct.queryFromChain i chain` reports the exact set `ℱ_i^{≥ ℓ}` in
`≤ 4 * |reported| + 3 * |chain| + 7` operations (which is `≤ 4 * |reported| + 3 * |S[i]| + 10`
and `≤ 4 * |S| + 3 * |S[i]| + 10`). -/
theorem DynamicComTrie.queryFromChain_spec {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {i : ℕ} (hi : i < S.length) (ℓ : ℕ)
    {xList : List (List α)} {chain : List (ℕ × ℕ)}
    (hlen : xList.length = chain.length)
    (hcorr : ∀ k (hk : k < xList.length),
      IsNode S xList[k] ∧
      (chain[k]'(hlen ▸ hk)).1 = xList[k].length ∧
      (chain[k]'(hlen ▸ hk)).2 < ct.numNodes ∧
      ct.nodeStr (chain[k]'(hlen ▸ hk)).2 = des S xList[k])
    (hpw : xList.Pairwise (fun a b => b.length < a.length))
    (hmem_x : ∀ x, x ∈ xList ↔ x <:+ S[i] ∧ IsNode S x ∧ ℓ ≤ x.length) :
    let (reported, cost) := ct.queryFromChain i chain
    reported = ((Finset.range S.length).image fun j =>
      (i, j, (lspo S[i] (strAt S j)).length)).filter (fun e => ℓ ≤ e.2.2) ∧
    cost ≤ 4 * reported.card + 3 * chain.length + 7 := by
  have hspec := queryFromChainAux_spec hV i xList chain ⟨∅, ∅, ∅, 0⟩ hlen hcorr hpw
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ => by simp)
  unfold DynamicComTrie.queryFromChain
  dsimp only at hspec ⊢
  set st := ct.queryFromChainAux i (ct.numNodes + 1) chain ⟨∅, ∅, ∅, 0⟩
  obtain ⟨hM, hVis, hRep, hCost⟩ := hspec
  have hrep_eq : st.reported = ((Finset.range S.length).image fun j =>
      (i, j, (lspo S[i] (strAt S j)).length)).filter (fun e => ℓ ≤ e.2.2) := by
    ext e
    rw [hRep e]
    simp only [Finset.notMem_empty, false_or, IsEmpty.forall_iff, implies_true, true_and,
      Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨w, j, hwlt, hj, x, hx, hxw, hmax, rfl⟩
      obtain ⟨hj_lt, hw_eq⟩ := (hV.strId_spec w hwlt j).mp hj
      obtain ⟨hxsuf, hxnode, hxℓ⟩ := (hmem_x x).mp hx
      have hxpref : x <+: S[j] :=
        (prefix_mem_iff_des_prefix hxnode (List.getElem_mem hj_lt)).mpr (hw_eq ▸ hxw)
      have hxlspo : x = lspo S[i] S[j] := by
        refine eq_lspo hxsuf hxpref fun u hus huj => ?_
        by_cases huℓ : ℓ ≤ u.length
        · have hu_node : IsNode S u := Or.inr ⟨S[j], List.getElem_mem hj_lt, huj⟩
          have hu_mem : u ∈ xList := (hmem_x u).mpr ⟨hus, hu_node, huℓ⟩
          have hu_des : des S u <+: ct.nodeStr w :=
            hw_eq.symm ▸ (prefix_mem_iff_des_prefix hu_node (List.getElem_mem hj_lt)).mp huj
          exact hmax u hu_mem hu_des
        · omega
      exact ⟨⟨j, hj_lt, by rw [strAt_eq_getElem hj_lt, hxlspo]⟩, hxℓ⟩
    · rintro ⟨⟨j, hj_lt, rfl⟩, hℓ⟩
      rw [strAt_eq_getElem hj_lt] at hℓ ⊢
      obtain ⟨w, hwlt, hw_eq⟩ := hV.nodeStr_surj S[j] (Or.inr (Or.inl (List.getElem_mem hj_lt)))
      have hj_id : ct.strId w = some j := (hV.strId_spec w hwlt j).mpr ⟨hj_lt, hw_eq⟩
      set x := lspo S[i] S[j]
      have hx_node : IsNode S x := Or.inr ⟨S[j], List.getElem_mem hj_lt, lspo_prefix S[i] S[j]⟩
      have hx_mem : x ∈ xList := (hmem_x x).mpr ⟨lspo_suffix S[i] S[j], hx_node, hℓ⟩
      have hx_des : des S x <+: ct.nodeStr w :=
        hw_eq.symm ▸ (prefix_mem_iff_des_prefix hx_node (List.getElem_mem hj_lt)).mp
          (lspo_prefix S[i] S[j])
      refine ⟨w, j, hwlt, hj_id, x, hx_mem, hx_des, fun y hy hyw => ?_, rfl⟩
      obtain ⟨hysuf, hynode, _⟩ := (hmem_x y).mp hy
      have hypref : y <+: S[j] :=
        (prefix_mem_iff_des_prefix hynode (List.getElem_mem hj_lt)).mpr (hw_eq ▸ hyw)
      exact length_le_lspo hysuf hypref
  refine ⟨hrep_eq, ?_⟩
  have hM_card : st.marked.card ≤ chain.length := by
    have hsub : st.marked ⊆ (chain.map Prod.snd).toFinset := by
      intro m hm
      rcases (hM m).mp hm with h0 | ⟨x, hx, hmlt, hmeq⟩
      · exact absurd h0 (Finset.notMem_empty _)
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        have hck := hcorr k hk
        have hm_eq : m = chain[k].2 := hV.nodeStr_inj m hmlt chain[k].2 hck.2.2.1
          (hmeq.trans hck.2.2.2.symm)
        rw [hm_eq, List.mem_toFinset]
        exact List.mem_map.mpr ⟨chain[k], List.getElem_mem (by omega), rfl⟩
    calc
      st.marked.card ≤ (chain.map Prod.snd).toFinset.card := Finset.card_le_card hsub
      _ ≤ (chain.map Prod.snd).length := List.toFinset_card_le _
      _ = chain.length := List.length_map _
  have hV_lt : ∀ w ∈ st.visited, w < ct.numNodes := fun w hw => by
    rcases (hVis w).mp hw with h0 | ⟨hwlt, _, _⟩
    · exact absurd h0 (Finset.notMem_empty _)
    · exact hwlt
  have hdeg_sum : ∑ w ∈ st.visited, (ct.edges w).size ≤ st.visited.card := by
    refine hV.sum_deg_le_card st.visited st.visited hV_lt fun w hw c ch hlk => ?_
    rcases (hVis w).mp hw with h0 | ⟨hwlt, _, x, hx, hxw⟩
    · exact absurd h0 (Finset.notMem_empty _)
    · obtain ⟨hch, hwc, _⟩ := (hV.edges_spec w hwlt c ch).mp hlk
      exact (hVis ch).mpr (Or.inr ⟨hch, fun _ h => absurd h (Finset.notMem_empty _),
        x, hx, hxw.trans ((List.prefix_append _ _).trans hwc)⟩)
  let B := st.visited.filter fun w => 2 ≤ (ct.edges w).size
  let A := st.visited.filter fun w => ¬ 2 ≤ (ct.edges w).size
  have hAB : st.visited.card = B.card + A.card :=
    (Finset.card_filter_add_card_filter_not (s := st.visited)
      (p := fun w => 2 ≤ (ct.edges w).size)).symm
  have h2B : 2 * B.card ≤ st.visited.card := by
    calc
      2 * B.card = ∑ _w ∈ B, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ B, (ct.edges w).size := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w ∈ st.visited, (ct.edges w).size :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ st.visited.card := hdeg_sum
  have hA_card : A.card ≤ st.reported.card + 1 := by
    let A_id := A.filter fun w => (ct.strId w).isSome
    let A_nonid := A.filter fun w => ¬ (ct.strId w).isSome
    have hA_split : A.card = A_id.card + A_nonid.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hAnonid : A_nonid.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      have hroot : ∀ w ∈ A_nonid, ct.nodeStr w = [] := by
        intro w hw
        have hwA := (Finset.mem_filter.mp hw).1
        have hw_nid := (Finset.mem_filter.mp hw).2
        have hw_vis := (Finset.mem_filter.mp hwA).1
        have hw_deg : (ct.edges w).size < 2 := by have := (Finset.mem_filter.mp hwA).2; omega
        have hwlt := hV_lt w hw_vis
        rcases hV.nodeStr_mem w hwlt with h0 | hmem | hbr
        · exact h0
        · exfalso
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
          have hsome : ct.strId w = some j := (hV.strId_spec w hwlt j).mpr ⟨hj, hj_eq.symm⟩
          simp [hsome] at hw_nid
        · exfalso
          obtain ⟨c₁, c₂, hne, h1, h2⟩ := isTrieBranching_iff.mp hbr
          obtain ⟨d₁, hd₁_lt, hd₁_eq⟩ := hV.nodeStr_surj _ (des_mem_comTrieNodes h1)
          obtain ⟨d₂, hd₂_lt, hd₂_eq⟩ := hV.nodeStr_surj _ (des_mem_comTrieNodes h2)
          have hp1 : ct.nodeStr w ++ [c₁] <+: ct.nodeStr d₁ := hd₁_eq.symm ▸ prefix_des h1
          have hp2 : ct.nodeStr w ++ [c₂] <+: ct.nodeStr d₂ := hd₂_eq.symm ▸ prefix_des h2
          have hne1 : w ≠ d₁ := fun h => by have := (h ▸ hp1).length_le; simp at this
          have hne2 : w ≠ d₂ := fun h => by have := (h ▸ hp2).length_le; simp at this
          obtain ⟨a₁, ch₁, hlk1, _, hch1⟩ :=
            hV.exists_child_prefix hwlt hd₁_lt ((List.prefix_append _ _).trans hp1) hne1
          obtain ⟨a₂, ch₂, hlk2, _, hch2⟩ :=
            hV.exists_child_prefix hwlt hd₂_lt ((List.prefix_append _ _).trans hp2) hne2
          have ha1 : a₁ = c₁ := by
            have h1' := ((hV.edges_spec w hwlt a₁ ch₁).mp hlk1).2.1.trans hch1
            obtain ⟨r₁, hr₁⟩ := h1'; obtain ⟨r₂, hr₂⟩ := hp1
            have hget : (ct.nodeStr w ++ [a₁] ++ r₁)[(ct.nodeStr w).length]? =
                (ct.nodeStr w ++ [c₁] ++ r₂)[(ct.nodeStr w).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          have ha2 : a₂ = c₂ := by
            have h2' := ((hV.edges_spec w hwlt a₂ ch₂).mp hlk2).2.1.trans hch2
            obtain ⟨r₁, hr₁⟩ := h2'; obtain ⟨r₂, hr₂⟩ := hp2
            have hget : (ct.nodeStr w ++ [a₂] ++ r₁)[(ct.nodeStr w).length]? =
                (ct.nodeStr w ++ [c₂] ++ r₂)[(ct.nodeStr w).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          subst ha1; subst ha2
          have hwf := hV.edges_wf w hwlt
          have hmem1 : (a₁, ch₁) ∈ (ct.edges w).toList := (btree_lookup_eq_some_iff hwf).mp hlk1
          have hmem2 : (a₂, ch₂) ∈ (ct.edges w).toList := (btree_lookup_eq_some_iff hwf).mp hlk2
          have hp_ne : (a₁, ch₁) ≠ (a₂, ch₂) := fun h => hne (Prod.mk.inj h).1
          have h1lt : 1 < (ct.edges w).toList.toFinset.card :=
            Finset.one_lt_card_iff.mpr ⟨(a₁, ch₁), (a₂, ch₂),
              List.mem_toFinset.mpr hmem1, List.mem_toFinset.mpr hmem2, hp_ne⟩
          have hlen_eq : (ct.edges w).toList.toFinset.card = (ct.edges w).size := by
            rw [List.toFinset_card_of_nodup (btree_toList_nodup hwf), BTree.length_toList]
          omega
      exact hV.nodeStr_inj w₁ (hV_lt w₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1)
        w₂ (hV_lt w₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1)
        ((hroot w₁ hw₁).trans (hroot w₂ hw₂).symm)
    have hAid : A_id.card ≤ st.reported.card := by
      have hex : ∀ w ∈ A_id, ∃ e ∈ st.reported, ∃ j, ct.strId w = some j ∧ e.2.1 = j := by
        intro w hw
        have hwA := (Finset.mem_filter.mp hw).1
        have hwsome := (Finset.mem_filter.mp hw).2
        have hw_vis := (Finset.mem_filter.mp hwA).1
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hwsome
        rcases (hVis w).mp hw_vis with h0 | ⟨hwlt, _, x, hx, hxw⟩
        · exact absurd h0 (Finset.notMem_empty _)
        · let Cw := xList.toFinset.filter fun y => des S y <+: ct.nodeStr w
          have hCw_ne : Cw.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hxw⟩⟩
          obtain ⟨xm, hxm, hmax⟩ := Finset.exists_max_image Cw List.length hCw_ne
          have hxm_f := Finset.mem_filter.mp hxm
          refine ⟨(i, j, xm.length), (hRep _).mpr (Or.inr ⟨w, j, hwlt, hj,
            fun _ h => absurd h (Finset.notMem_empty _), xm, List.mem_toFinset.mp hxm_f.1, hxm_f.2,
            fun y hy hyw => hmax y (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hyw⟩), rfl⟩),
            j, hj, rfl⟩
      classical
      let f : ℕ → ℕ × ℕ × ℕ := fun w =>
        if h : w ∈ A_id then Classical.choose (hex w h) else (0, 0, 0)
      have hf_mem : ∀ w ∈ A_id, f w ∈ st.reported := fun w hw => by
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
        have hw1_lt := hV_lt w₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).1
        have hw2_lt := hV_lt w₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).1
        have h1 := ((hV.strId_spec w₁ hw1_lt j₁).mp hj₁).2
        have h2 := ((hV.strId_spec w₂ hw2_lt j₁).mp hj₂).2
        exact hV.nodeStr_inj w₁ hw1_lt w₂ hw2_lt (h1.trans h2.symm)
      calc
        A_id.card = (A_id.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ st.reported.card := Finset.card_le_card fun e he => by
          rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩; exact hf_mem w hw
    omega
  have hsum_cost : ∑ w ∈ st.visited, ((ct.edges w).size + 1) ≤ 2 * st.visited.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]; omega
  simp only [Finset.sdiff_empty, Nat.zero_add] at hCost
  omega

end Query

end Papers.arxiv_2407_17814
