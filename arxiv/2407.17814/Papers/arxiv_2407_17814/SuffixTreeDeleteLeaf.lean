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

public import Papers.arxiv_2407_17814.SuffixTreeDeleteOps

/-!
# Worst-Case `O(log σ)` Suffix-Tree Leaf Deletion (Cases D4a & D4b)

Implements leaf deletion for Phase 2 of Section 6.2 (`main.tex:903–929`) of Kikuchi & Inenaga
(arXiv:2407.17814): erasing the sole suffix at a suffix-tree leaf `v` (`sufCount v = 1`,
`(edges v).size = 0`), either keeping its parent `u` (Case D4a) or contracting `u` into its
parent `q` and sole surviving child `d` (Case D4b).

## Main definitions

* `ConcreteSTree.removeSufLeafKeepParent`: Case D4a leaf deletion (parent survives).
* `ConcreteSTree.removeSufLeafContractParent`: Case D4b leaf deletion with parent contraction.

## Main results

* `leaf_delete_occ_char`: exact `OccSubstr` and `IsOccNode` characterization on leaf deletion.
* `ConcreteSTree.removeSufLeafKeepParent_spec`, `ConcreteSTree.removeSufLeafContractParent_spec`.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section SuffixTreeDeleteLeaf

variable {α : Type} [LinearOrder α]

/-! ## Shared Leaf-Deletion Characterization (`OccSubstr` & `IsOccNode`) -/

/-- Exact `OccSubstr` and non-parent `IsOccNode` characterization when erasing the sole suffix `p`
of a leaf `v ≠ 0` (`sufCount v = 1`, `(edges v).size = 0`) with parent edge `(u, a) ↦ v`. -/
theorem leaf_delete_occ_char
    {occ st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ ∅ st label sufList lN lL lC lLO lR)
    {v u : ℕ} {a : α} {p : ℕ × ℕ}
    (hv : v ∈ st.activeNodes) (hu : u ∈ st.activeNodes)
    (hp : p ∈ sufList v) (hsc1 : st.sufCount v = 1) (hdeg0 : (st.edges v).size = 0)
    (hlk_uv : BTree.lookup a (st.edges u) = some v) :
    (∀ w ∈ st.activeNodes, w ≠ v → ¬ label v <+: label w) ∧
    (∀ w, OccSubstr st.strArr (occ.erase p) w ↔
      OccSubstr st.strArr occ w ∧ ¬ (label u ++ [a] <+: w)) ∧
    (∀ w, w ≠ label u →
      (IsOccNode st.strArr (occ.erase p) w ↔ IsOccNode st.strArr occ w ∧ w ≠ label v)) ∧
    (u ≠ 0 → st.sufCount u = 0 → 2 ≤ (st.edges u).size) := by
  have hp_lab : (st.strArr p.1).toList.drop p.2 = label v := ((hC.sufList_mem v hv p).mp hp).2
  have hwf_v := hC.edges_wf v hv
  have hwf_u := hC.edges_wf u hu
  have hlk_v_none := btree_lookup_none_of_size_zero hwf_v hdeg0
  obtain ⟨_, huv_ext, _⟩ := (hC.edges_spec u hu a v).mp hlk_uv
  have huv_pre : label u <+: label v := (List.prefix_append _ _).trans huv_ext
  have huv_ne : u ≠ v := fun h => by
    have := huv_ext.length_le; rw [h] at this; simp at this
  have hno_child_v : ∀ w ∈ st.activeNodes, w ≠ v → ¬ label v <+: label w := by
    intro w hw hwv hvw
    obtain ⟨c, _, hlk, _, _⟩ := hC.exists_child_prefix hv hw hvw hwv.symm
    rw [hlk_v_none c] at hlk; simp at hlk
  have heq_p_of_ua : ∀ r ∈ occ, label u ++ [a] <+: (st.strArr r.1).toList.drop r.2 → r = p := by
    intro r hr hpre
    obtain ⟨y, hy, hy_lab⟩ := hC.label_surj _ (Or.inr (Or.inl ⟨r, hr, rfl⟩))
    have huy : u ≠ y := fun h => by
      have := (h ▸ hy_lab ▸ hpre).length_le; simp at this
    obtain ⟨a', c', hlk', _, hc'y⟩ :=
      hC.exists_child_prefix hu hy ((List.prefix_append _ _).trans (hy_lab ▸ hpre)) huy
    have ha' : a' = a := by
      obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'y
      obtain ⟨r₂, hr₂⟩ := hy_lab ▸ hpre
      have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
          (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
      simpa [List.append_assoc] using hget
    have hc'v : c' = v := Option.some.inj ((ha' ▸ hlk').symm.trans hlk_uv)
    subst c'
    have hyv : y = v := by
      by_contra hne; exact hno_child_v y hy hne hc'y
    subst y
    have hr_mem : r ∈ sufList v := (hC.sufList_mem v hv r).mpr ⟨hr, hy_lab.symm⟩
    have hlen1 : (sufList v).length = 1 := by rw [← hC.sufCount_eq v hv, hsc1]
    rcases hL : sufList v with _ | ⟨x, rest⟩
    · rw [hL] at hlen1; simp at hlen1
    · rcases rest with _ | ⟨_, _⟩
      · rw [hL, List.mem_singleton] at hr_mem hp; exact hr_mem.trans hp.symm
      · rw [hL] at hlen1; simp at hlen1
  have hu_deg2 : u ≠ 0 → st.sufCount u = 0 → 2 ≤ (st.edges u).size := by
    intro hu0 hsc0
    rcases hC.label_mem u hu with hnil | ⟨r, hr, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩
    · exact absurd (hC.label_inj u hu 0 hC.root_mem (hnil.trans hC.label_root.symm)) hu0
    · have hr_mem : r ∈ sufList u := (hC.sufList_mem u hu r).mpr ⟨hr, hEq⟩
      have hpos : 0 < (sufList u).length := List.length_pos_iff.mpr (List.ne_nil_of_mem hr_mem)
      rw [← hC.sufCount_eq u hu, hsc0] at hpos; omega
    · have hex_ed : ∀ ch, OccSubstr st.strArr occ (label u ++ [ch]) →
          ∃ y, BTree.lookup ch (st.edges u) = some y := by
        intro ch hch
        rcases hch with hnil | ⟨r, hr, hpre⟩
        · simp at hnil
        · obtain ⟨y, hy, hy_lab⟩ := hC.label_surj _ (Or.inr (Or.inl ⟨r, hr, rfl⟩))
          have huy : u ≠ y := fun h => by
            have := (h ▸ hy_lab ▸ hpre).length_le; simp at this
          obtain ⟨ch', c', hlk', _, hc'y⟩ :=
            hC.exists_child_prefix hu hy ((List.prefix_append _ _).trans (hy_lab ▸ hpre)) huy
          have hch_eq : ch' = ch := by
            obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu ch' c').mp hlk').2.1.trans hc'y
            obtain ⟨r₂, hr₂⟩ := hy_lab ▸ hpre
            have hget : (label u ++ [ch'] ++ r₁)[(label u).length]? =
                (label u ++ [ch] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          exact ⟨c', hch_eq ▸ hlk'⟩
      obtain ⟨y₁, hy₁⟩ := hex_ed c₁ h1
      obtain ⟨y₂, hy₂⟩ := hex_ed c₂ h2
      by_contra hlt; push Not at hlt
      have hsz1 : (st.edges u).size = 1 := by
        have hpos : 0 < (st.edges u).size := by
          by_contra h0; push Not at h0
          have := btree_lookup_none_of_size_zero hwf_u (Nat.eq_zero_of_le_zero h0) c₁
          rw [hy₁] at this; simp at this
        omega
      obtain ⟨c0, _, _, _, hnone⟩ := btree_toList_eq_singleton_of_size_one hwf_u hsz1
      have h1e : c₁ = c0 := by by_contra h; rw [hnone c₁ h] at hy₁; simp at hy₁
      have h2e : c₂ = c0 := by by_contra h; rw [hnone c₂ h] at hy₂; simp at hy₂
      exact hne (h1e.trans h2e.symm)
  have hu_surv : OccSubstr st.strArr (occ.erase p) (label u) := by
    by_cases hu0 : u = 0
    · rw [hu0, hC.label_root]; exact Or.inl rfl
    · by_cases hsc0 : st.sufCount u = 0
      · have hdeg2 := hu_deg2 hu0 hsc0
        obtain ⟨c₁, d₁, c₂, d₂, hne12, hlk1, hlk2⟩ := btree_exists_two_of_two_le_size hwf_u hdeg2
        have hex_other : ∃ c d, c ≠ a ∧ BTree.lookup c (st.edges u) = some d := by
          by_cases hc1 : c₁ = a
          · exact ⟨c₂, d₂, fun h => hne12 (hc1.trans h.symm), hlk2⟩
          · exact ⟨c₁, d₁, hc1, hlk1⟩
        obtain ⟨c, d, hca, hlk_ud⟩ := hex_other
        obtain ⟨hd_mem, hud_ext, _⟩ := (hC.edges_spec u hu c d).mp hlk_ud
        have hd0 : d ≠ 0 := fun h => by
          have := hud_ext.length_le; rw [h, hC.label_root] at this; simp at this
        obtain ⟨r, hr_occ, _, hr_pre⟩ := hC.nodeWitness_spec hd_mem hd0
        have hrp : r ≠ p := fun h => by
          subst h
          obtain ⟨r₁, hr₁⟩ := hud_ext.trans hr_pre
          obtain ⟨r₂, hr₂⟩ := huv_ext
          rw [hp_lab] at hr₁
          have hget : (label u ++ [c] ++ r₁)[(label u).length]? =
              (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
          exact hca (by simpa [List.append_assoc] using hget)
        exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr_occ⟩,
          ((List.prefix_append _ _).trans hud_ext).trans hr_pre⟩
      · have hne : sufList u ≠ [] := fun hnil => hsc0 (by rw [hC.sufCount_eq u hu, hnil]; rfl)
        obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨hr_occ, hr_lab⟩ := (hC.sufList_mem u hu r).mp hr
        have hrp : r ≠ p :=
          fun h => huv_ne (hC.label_inj u hu v hv (hr_lab.symm.trans (h ▸ hp_lab)))
        exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr_occ⟩, hr_lab ▸ List.prefix_rfl⟩
  have hsub_iff : ∀ w, OccSubstr st.strArr (occ.erase p) w ↔
      OccSubstr st.strArr occ w ∧ ¬ (label u ++ [a] <+: w) := by
    intro w; constructor
    · intro hw
      refine ⟨hw.mono (Finset.erase_subset p occ), fun hua => ?_⟩
      rcases hw with rfl | ⟨r, hr, hwr⟩
      · simp at hua
      · exact (Finset.mem_erase.mp hr).1
          (heq_p_of_ua r (Finset.mem_of_mem_erase hr) (hua.trans hwr))
    · rintro ⟨rfl | ⟨r, hr, hwr⟩, hnua⟩
      · exact Or.inl rfl
      · by_cases hrp : r = p
        · subst hrp
          rw [hp_lab] at hwr
          have hwu : w <+: label u := by
            by_contra hnot
            have hlt : (label u).length < w.length := by
              by_contra hle; push Not at hle
              exact hnot (List.prefix_of_prefix_length_le hwr huv_pre hle)
            exact hnua (List.prefix_of_prefix_length_le huv_ext hwr (by simp; omega))
          exact hu_surv.of_prefix hwu
        · exact Or.inr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, hwr⟩
  have hnode_ne_u : ∀ w, w ≠ label u →
      (IsOccNode st.strArr (occ.erase p) w ↔ IsOccNode st.strArr occ w ∧ w ≠ label v) := by
    intro w hwu; constructor
    · intro hw
      refine ⟨hw.mono (Finset.erase_subset p occ), fun hEq => ?_⟩
      exact ((hsub_iff w).mp hw.occSubstr).2 (hEq ▸ huv_ext)
    · rintro ⟨hw, hwv⟩
      have hnua : ¬ (label u ++ [a] <+: w) := by
        intro hua
        obtain ⟨y, hy, hy_lab⟩ := hC.label_surj w hw
        have huy : u ≠ y := fun h => by
          have := (h ▸ hy_lab ▸ hua).length_le; simp at this
        obtain ⟨a', c', hlk', _, hc'y⟩ :=
          hC.exists_child_prefix hu hy ((List.prefix_append _ _).trans (hy_lab ▸ hua)) huy
        have ha' : a' = a := by
          obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'y
          obtain ⟨r₂, hr₂⟩ := hy_lab ▸ hua
          have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
              (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
          simpa [List.append_assoc] using hget
        have hc'v : c' = v := Option.some.inj ((ha' ▸ hlk').symm.trans hlk_uv)
        subst c'
        have hyv : y ≠ v := fun h => hwv (hy_lab.symm.trans (h ▸ rfl))
        exact hno_child_v y hy hyv hc'y
      rcases hw with rfl | ⟨r, hr, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩
      · exact Or.inl rfl
      · have hrp : r ≠ p := fun h => hwv (hEq.symm.trans (h ▸ hp_lab))
        exact Or.inr (Or.inl ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, hEq⟩)
      · have hnot_ext : ∀ c, ¬ (label u ++ [a] <+: w ++ [c]) := by
          intro c hpre
          have hle : (label u).length ≤ w.length := by
            have := hpre.length_le; simp at this; omega
          have huw : label u <+: w :=
            List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans hpre)
              (List.prefix_append _ _) hle
          have hlt : (label u).length < w.length :=
            lt_of_le_of_ne hle fun h => hwu (huw.eq_of_length h).symm
          exact hnua (List.prefix_of_prefix_length_le hpre (List.prefix_append _ _)
            (by simp; omega))
        exact Or.inr (Or.inr ⟨c₁, c₂, hne,
          (hsub_iff _).mpr ⟨h1, hnot_ext c₁⟩, (hsub_iff _).mpr ⟨h2, hnot_ext c₂⟩⟩)
  exact ⟨hno_child_v, hsub_iff, hnode_ne_u, hu_deg2⟩

/-! ## Op D4a: `removeSufLeafKeepParent` -/

/-- Case D4a (`sufCount v = 1`, `(edges v).size = 0`, `v ≠ 0`, and parent `u` survives in
`occ.erase p`) of Phase 2 suffix deletion: deletes `v` and replaces `edges u` by `uEdges'` in
worst-case `O(log σ + 1)` time. -/
@[expose] def ConcreteSTree.removeSufLeafKeepParent (st : ConcreteSTree α) (v u : ℕ)
    (uEdges' : BTree α ℕ) (delCost : ℕ) (p : ℕ × ℕ) : ConcreteSTree α × ℕ :=
  let st1 := st.sufListRemove v p
  let lot1 := st1.lot.contractNode (2 * u) (2 * v) (2 * v + 1)
  let lot2 := lot1.removeLeaf (2 * u) (2 * v + 1)
  let st2 : ConcreteSTree α := {
    st1 with
    activeNodes := st1.activeNodes.erase v
    numActiveNodes := st1.numActiveNodes - 1
    edges := fun x =>
      if x = v then .leaf
      else if x = u then uEdges'
      else st1.edges x
    parent := fun x => if x = v then none else st1.parent x
    slink := fun x => if x = v then none else st1.slink x
    lot := lot2
    numEdges := st1.numEdges - 1
  }
  (st2, delCost + 4)

theorem ConcreteSTree.removeSufLeafKeepParent_spec
    {S' : ActiveSet α} {occ st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ ∅ st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S' label)
    (hstr_S' : ∀ j ∈ S'.ids, (st.strArr j).toList = S'.strOf j)
    {v u : ℕ} {a : α} {delCost : ℕ} {p : ℕ × ℕ}
    (hsub_occ : activeOcc S' ⊆ occ.erase p)
    (hclosed : ∀ w, w ≠ [] → IsOccNode st.strArr (occ.erase p) w →
      IsOccNode st.strArr (occ.erase p) w.tail)
    (hv : v ∈ st.activeNodes) (hv0 : v ≠ 0) (hu : u ∈ st.activeNodes)
    (hp : p ∈ sufList v) (hsc1 : st.sufCount v = 1) (hdeg0 : (st.edges v).size = 0)
    (hlk_uv : BTree.lookup a (st.edges u) = some v)
    (hu_keep : u = 0 ∨ 0 < st.sufCount u ∨ 2 ≤ (BTree.erase 2 a (st.edges u)).size) :
    let (st', cost) := st.removeSufLeafKeepParent v u (BTree.erase 2 a (st.edges u)) delCost p
    let sufList' := fun x => if x = v then (sufList v).erase p else sufList x
    cost = delCost + 4 ∧
    ∃ lN' lL' lC' lLO',
      st'.CoreValidRep (occ.erase p) ∅ label sufList' lN' lL' lC' lLO' lR ∧
      st'.ComTrieValid S' label ∧
      st'.activeNodes = st.activeNodes.erase v ∧
      (∀ x ≠ v, st'.slink x = st.slink x) ∧
      st'.strArr = st.strArr ∧ st'.activeStrIds = st.activeStrIds ∧
      st'.totalStrLen = st.totalStrLen := by
  dsimp only [ConcreteSTree.removeSufLeafKeepParent]
  obtain ⟨hdll1, hcnt1, hmem1, htot1⟩ := sufListRemove_dll_spec hC hv hp
  obtain ⟨hno_child_v, hsub_iff, hnode_ne_u, _⟩ :=
    leaf_delete_occ_char hC hv hu hp hsc1 hdeg0 hlk_uv
  have hwf_v := hC.edges_wf v hv
  have hwf_u := hC.edges_wf u hu
  have hlk_v_none := btree_lookup_none_of_size_zero hwf_v hdeg0
  obtain ⟨_, huv_ext, hmid_uv⟩ := (hC.edges_spec u hu a v).mp hlk_uv
  have huv_pre : label u <+: label v := (List.prefix_append _ _).trans huv_ext
  have huv_ne : u ≠ v := fun h => by
    have := huv_ext.length_le; rw [h] at this; simp at this
  set uEdges' := BTree.erase 2 a (st.edges u)
  have hwf_u' : BTree.IsWF 2 uEdges' := hwf_u.erase a
  have hlk_u' : ∀ b, BTree.lookup b uEdges' = if b = a then none else BTree.lookup b (st.edges u) :=
    fun b => BTree.lookup_erase hwf_u a b
  have hsz_u' : uEdges'.size + 1 = (st.edges u).size := by
    have hpos : 0 < (st.edges u).size := by
      by_contra h0; push Not at h0
      have := btree_lookup_none_of_size_zero hwf_u (Nat.eq_zero_of_le_zero h0) a
      rw [hlk_uv] at this; simp at this
    have hsz : uEdges'.size =
        if (BTree.lookup a (st.edges u)).isSome then (st.edges u).size - 1
        else (st.edges u).size := BTree.size_erase hwf_u a
    rw [hlk_uv] at hsz; simp only [Option.isSome_some, ↓reduceIte] at hsz; omega
  have hu_node' : IsOccNode st.strArr (occ.erase p) (label u) := by
    rcases hu_keep with rfl | hpos | hdeg2
    · rw [hC.label_root]; exact Or.inl rfl
    · have hne : sufList u ≠ [] :=
      fun hnil => by rw [hC.sufCount_eq u hu, hnil] at hpos; simp at hpos
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hr_occ, hr_lab⟩ := (hmem1 u hu r).mp (by simpa [huv_ne] using hr)
      exact Or.inr (Or.inl ⟨r, hr_occ, hr_lab⟩)
    · obtain ⟨c₁, d₁, c₂, d₂, hne12, hlk1, hlk2⟩ := btree_exists_two_of_two_le_size hwf_u' hdeg2
      have hc1 : c₁ ≠ a := fun h => by simp [hlk_u', h] at hlk1
      have hc2 : c₂ ≠ a := fun h => by simp [hlk_u', h] at hlk2
      simp only [hlk_u', hc1, ↓reduceIte] at hlk1
      simp only [hlk_u', hc2, ↓reduceIte] at hlk2
      have hsub_ext : ∀ c d, c ≠ a → BTree.lookup c (st.edges u) = some d →
          OccSubstr st.strArr (occ.erase p) (label u ++ [c]) := by
        intro c d hca hlk
        obtain ⟨hd_mem, hud_ext, _⟩ := (hC.edges_spec u hu c d).mp hlk
        refine (hsub_iff _).mpr ⟨(hC.label_mem d hd_mem).occSubstr.of_prefix hud_ext, fun hua => ?_⟩
        obtain ⟨r, hr⟩ := hua
        have hget : (label u ++ [a] ++ r)[(label u).length]? =
            (label u ++ [c])[(label u).length]? := by rw [hr]
        exact hca (by simpa [List.append_assoc] using hget.symm)
      exact Or.inr (Or.inr ⟨c₁, c₂, hne12, hsub_ext c₁ d₁ hc1 hlk1, hsub_ext c₂ d₂ hc2 hlk2⟩)
  have hnode_iff : ∀ w, IsOccNode st.strArr (occ.erase p) w ↔
      IsOccNode st.strArr occ w ∧ w ≠ label v := by
    intro w
    by_cases hwu : w = label u
    · subst w
      exact ⟨fun h => ⟨h.mono (Finset.erase_subset p occ),
          fun hEq => huv_ne (hC.label_inj u hu v hv hEq)⟩,
        fun _ => hu_node'⟩
    · exact hnode_ne_u w hwu
  have hv_not_node : ¬ IsOccNode st.strArr (occ.erase p) (label v) := fun h =>
    ((hnode_iff _).mp h).2 rfl
  have h2u_mem : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have h2v_mem : 2 * v ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hpos_v : 0 < st.sufCount v := by omega
  have h2v1_leaf : 2 * v + 1 ∈ lL :=
    hC.lotLeaves_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hpos_v⟩, rfl⟩
  have h2v1_ch : 2 * v + 1 ∈ lC (2 * v) :=
    (hC.lotChildren_mem v hv (2 * v + 1)).mpr (Or.inr ⟨hpos_v, rfl⟩)
  have h2v_ch : 2 * v ∈ lC (2 * u) :=
    (hC.lotChildren_mem u hu (2 * v)).mpr (Or.inl ⟨a, v, hlk_uv, rfl⟩)
  have h2v_eq : lC (2 * v) = [2 * v + 1] := by
    refine nodup_eq_singleton_of_forall (hC.lot_valid.sib (2 * v) h2v_mem).nodup
      h2v1_ch fun z hz => ?_
    rcases (hC.lotChildren_mem v hv z).mp hz with ⟨c', _, hlk', _⟩ | ⟨_, rfl⟩
    · rw [hlk_v_none c'] at hlk'; simp at hlk'
    · rfl
  have hNR0 : ∀ x ∈ lN, x ≠ 0 → x ≠ 2 * v →
      (lC x).length ≥ 2 ∨ ∃ ℓ ∈ lL, lC x = [ℓ] :=
    fun x hx hx0 _ => hC.lot_valid.nonroot_children x hx hx0
  have hlot1 := LeafOrderTree.contractNode_valid (c := 2 * v + 1) hC.lot_valid.toValidBase
    hNR0 h2u_mem h2v_mem (by omega) h2v_ch h2v_eq
  dsimp only at hlot1
  let lC1 : ℕ → List ℕ :=
    fun x => if x = 2 * u then LeafOrderTree.listReplace (lC (2 * u)) (2 * v) (2 * v + 1) else lC x
  have h2u_mem1 : 2 * u ∈ lN.erase (2 * v) := Finset.mem_erase.mpr ⟨by omega, h2u_mem⟩
  have h2v1_ch1 : 2 * v + 1 ∈ lC1 (2 * u) := by
    simp only [lC1, ↓reduceIte,
      LeafOrderTree.mem_listReplace_iff (hC.lot_valid.sib (2 * u) h2u_mem).nodup h2v_ch, true_or]
  have h2v1_not_u : 2 * v + 1 ∉ lC (2 * u) := fun hm =>
    hC.lot_valid.children_disj (2 * v) h2v_mem (2 * u) h2u_mem (by omega) (2 * v + 1) h2v1_ch hm
  have hlC1_len : (lC1 (2 * u)).length =
    (if 0 < st.sufCount u then 1 else 0) + (st.edges u).size := by
    simp only [lC1, ↓reduceIte, LeafOrderTree.listReplace_length]
    exact lotChildren_length_eq hC hu
  have hlC1_erase_mem : ∀ z, z ∈ (lC1 (2 * u)).erase (2 * v + 1) ↔ z ∈ lC (2 * u) ∧ z ≠ 2 * v := by
    intro z
    have hnd1 := (hlot1.sib (2 * u) h2u_mem1).nodup
    simp only [lC1, ↓reduceIte] at hnd1 ⊢
    rw [hnd1.mem_erase_iff,
      LeafOrderTree.mem_listReplace_iff (hC.lot_valid.sib (2 * u) h2u_mem).nodup h2v_ch]
    constructor
    · rintro ⟨hne, rfl | h⟩
      · exact absurd rfl hne
      · exact h
    · rintro ⟨hz, hzv⟩
      exact ⟨fun h => h2v1_not_u (h ▸ hz), Or.inr ⟨hz, hzv⟩⟩
  have hcond_rm : 2 * u = 0 ∨ (lC1 (2 * u)).length ≥ 3 ∨
      ∃ ℓ' ∈ lL, ℓ' ≠ 2 * v + 1 ∧ (lC1 (2 * u)).erase (2 * v + 1) = [ℓ'] := by
    rcases hu_keep with rfl | hpos | hdeg2
    · exact Or.inl rfl
    · by_cases hsz0 : uEdges'.size = 0
      · right; right
        have h2u1_leaf : 2 * u + 1 ∈ lL :=
          hC.lotLeaves_eq ▸ Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hpos⟩, rfl⟩
        refine ⟨2 * u + 1, h2u1_leaf, by omega, nodup_eq_singleton_of_forall
          ((hlot1.sib (2 * u) h2u_mem1).nodup.erase _)
          ((hlC1_erase_mem _).mpr ⟨(hC.lotChildren_mem u hu _).mpr (Or.inr ⟨hpos, rfl⟩), by omega⟩)
          fun z hz => ?_⟩
        obtain ⟨hzu, hzv⟩ := (hlC1_erase_mem z).mp hz
        rcases (hC.lotChildren_mem u hu z).mp hzu with ⟨c, w, hlk, rfl⟩ | ⟨_, rfl⟩
        · have hca : c = a := by
            by_contra hne
            have h0 := btree_lookup_none_of_size_zero hwf_u' hsz0 c
            simp only [hlk_u', hne, ↓reduceIte, hlk] at h0; cases h0
          rw [hca, hlk_uv] at hlk
          exact absurd (congrArg (2 * ·) (Option.some.inj hlk).symm) hzv
        · rfl
      · right; left; rw [hlC1_len]; simp [hpos]; omega
    · right; left; rw [hlC1_len]; omega
  have hlot2 := LeafOrderTree.removeLeaf_valid hlot1 h2u_mem1 h2v1_leaf h2v1_ch1 hcond_rm
  dsimp only at hlot2
  set st1 := st.sufListRemove v p
  set st2 : ConcreteSTree α := {
    st1 with
    activeNodes := st1.activeNodes.erase v
    numActiveNodes := st1.numActiveNodes - 1
    edges := fun x =>
      if x = v then .leaf
      else if x = u then uEdges'
      else st1.edges x
    parent := fun x => if x = v then none else st1.parent x
    slink := fun x => if x = v then none else st1.slink x
    lot := (st1.lot.contractNode (2 * u) (2 * v) (2 * v + 1)).removeLeaf (2 * u) (2 * v + 1)
    numEdges := st1.numEdges - 1
  }
  have hT2 : st2.ComTrieValid S' label :=
    comTrieValid_of_erase_nodes hT hstr_S' hsub_occ (Finset.erase_subset v _)
      (fun x hx hxn => Finset.mem_erase.mpr ⟨fun h => hv_not_node (h ▸ hxn), hx⟩)
      rfl rfl rfl rfl rfl rfl rfl
  refine ⟨rfl, lN.erase (2 * v), lL.erase (2 * v + 1),
    fun x => if x = 2 * u then (lC1 (2 * u)).erase (2 * v + 1) else lC1 x,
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
        · exact hwf_u'
        · exact hC.edges_wf x hxm
      edges_spec := fun x hx b w => by
        have hxv := (Finset.mem_erase.mp hx).1
        have hxm := (Finset.mem_erase.mp hx).2
        simp only [st2, st1, ConcreteSTree.sufListRemove_edges,
          ConcreteSTree.sufListRemove_activeNodes, hxv, ↓reduceIte]
        by_cases hxu : x = u
        · subst x
          simp only [↓reduceIte, hlk_u']
          by_cases hba : b = a
          · subst b
            simp only [↓reduceIte, reduceCtorEq, false_iff, not_and]
            intro hwm hpre _
            have hwn : IsOccNode st.strArr (occ.erase p) (label w) :=
              (hnode_iff _).mpr ⟨hC.label_mem w (Finset.mem_of_mem_erase hwm),
                fun h => (Finset.mem_erase.mp hwm).1
                  (hC.label_inj w (Finset.mem_of_mem_erase hwm) v hv h)⟩
            exact ((hsub_iff _).mp hwn.occSubstr).2 hpre
          · simp only [hba, ↓reduceIte, hC.edges_spec u hu b w]
            constructor
            · rintro ⟨hwm, hpre, hmid⟩
              have hwv : w ≠ v := fun h => by
                subst w
                obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := huv_ext
                have hget : (label u ++ [b] ++ r₁)[(label u).length]? =
                    (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                exact hba (by simpa [List.append_assoc] using hget)
              exact ⟨Finset.mem_erase.mpr ⟨hwv, hwm⟩, hpre,
                fun z hzn huz hzw => hmid z ((hnode_iff z).mp hzn).1 huz hzw⟩
            · rintro ⟨hwm, hpre, hmid⟩
              refine ⟨Finset.mem_of_mem_erase hwm, hpre, fun z hz0 huz hzw => ?_⟩
              have hznv : z ≠ label v := fun h =>
                hno_child_v w (Finset.mem_of_mem_erase hwm) (Finset.mem_erase.mp hwm).1 (h ▸ hzw)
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
              · rcases hmid (label u) (hC.label_mem u hu)
                    (List.prefix_of_prefix_length_le hxv_p huv_pre hle) huv_pre with h1 | h2
                · exact hxu (hC.label_inj x hxm u hu h1.symm)
                · exact huv_ne (hC.label_inj u hu v hv h2)
              · rcases hmid_uv (label x) (hC.label_mem x hxm)
                    (List.prefix_of_prefix_length_le huv_pre hxv_p (by omega)) hxv_p with h1 | h2
                · exact hxu (hC.label_inj x hxm u hu h1)
                · rw [h2] at hlen_x; omega
            exact ⟨Finset.mem_erase.mpr ⟨hwv, hwm⟩, hpre,
              fun z hzn hxz hzw => hmid z ((hnode_iff z).mp hzn).1 hxz hzw⟩
          · rintro ⟨hwm, hpre, hmid⟩
            refine ⟨Finset.mem_of_mem_erase hwm, hpre, fun z hz0 hxz hzw => ?_⟩
            have hznv : z ≠ label v := fun h =>
              hno_child_v w (Finset.mem_of_mem_erase hwm) (Finset.mem_erase.mp hwm).1 (h ▸ hzw)
            exact hmid z ((hnode_iff z).mpr ⟨hz0, hznv⟩) hxz hzw
      parent_root := by
        simp [st2, st1, hv0.symm, hC.parent_root]
      parent_spec := fun w hw hw0 => by
        have hwv := (Finset.mem_erase.mp hw).1
        have hwm := (Finset.mem_erase.mp hw).2
        simp only [st2, st1, ConcreteSTree.sufListRemove_parent,
          ConcreteSTree.sufListRemove_edges, ConcreteSTree.sufListRemove_activeNodes]
        obtain ⟨x, hx, b, hpar_w, hlk_xw⟩ := hC.parent_spec w hwm hw0
        have hxv : x ≠ v := fun h => by rw [h, hlk_v_none b] at hlk_xw; simp at hlk_xw
        refine ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, b, by simp [hwv, hpar_w], ?_⟩
        simp only [hxv, ↓reduceIte]
        by_cases hxu : x = u
        · subst x
          have hba : b ≠ a := fun h => by
            rw [h, hlk_uv] at hlk_xw; exact hwv (Option.some.inj hlk_xw).symm
          simp [hlk_u', hba, hlk_xw]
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
      lot_valid := hlot2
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
        by_cases hxu : x = u
        · subst x
          simp only [↓reduceIte, huv_ne, hlC1_erase_mem z, hC.lotChildren_mem u hu z, hlk_u']
          constructor
          · rintro ⟨⟨c, w, hlk, rfl⟩ | ⟨hpos, rfl⟩, hzne⟩
            · have hca : c ≠ a := fun h => by
                rw [h, hlk_uv] at hlk; exact hzne (by rw [Option.some.inj hlk])
              exact Or.inl ⟨c, w, by simp [hca, hlk], rfl⟩
            · exact Or.inr ⟨hpos, rfl⟩
          · rintro (⟨c, w, hlk, rfl⟩ | ⟨hpos, rfl⟩)
            · by_cases hca : c = a
              · simp [hca] at hlk
              · simp only [hca, ↓reduceIte] at hlk
                have hwv : w ≠ v := fun h => by
                  subst w
                  obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu c v).mp hlk).2.1
                  obtain ⟨r₂, hr₂⟩ := huv_ext
                  have hget : (label u ++ [c] ++ r₁)[(label u).length]? =
                      (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
                  exact hca (by simpa [List.append_assoc] using hget)
                exact ⟨Or.inl ⟨c, w, hlk, rfl⟩, by omega⟩
            · exact ⟨Or.inr ⟨hpos, rfl⟩, by omega⟩
        · have h2xu : 2 * x ≠ 2 * u := by omega
          simp only [h2xu, lC1, hxv, hxu, ↓reduceIte, hC.lotChildren_mem x hxm z]
      numEdges_eq := by
        simp only [st2, st1, ConcreteSTree.sufListRemove_numEdges,
          ConcreteSTree.sufListRemove_activeNodes, ConcreteSTree.sufListRemove_edges]
        rw [hC.numEdges_eq]
        have hsum : ∑ x ∈ st.activeNodes.erase v,
            (if x = v then BTree.leaf else if x = u then uEdges' else st.edges x).size =
            (∑ x ∈ st.activeNodes.erase v, (st.edges x).size) - 1 := by
          have hu_er : u ∈ st.activeNodes.erase v := Finset.mem_erase.mpr ⟨huv_ne, hu⟩
          rw [← Finset.add_sum_erase _ _ hu_er,
            ← Finset.add_sum_erase _ (fun x => (st.edges x).size) hu_er]
          simp only [huv_ne, ↓reduceIte]
          have hrest : ∑ x ∈ (st.activeNodes.erase v).erase u,
              (if x = v then BTree.leaf else if x = u then uEdges' else st.edges x).size =
              ∑ x ∈ (st.activeNodes.erase v).erase u, (st.edges x).size :=
            Finset.sum_congr rfl fun x hx => by
              have h1 := (Finset.mem_erase.mp hx).1
              have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [h1, h2]
          rw [hrest]; omega
        rw [hsum, ← Finset.add_sum_erase _ (fun x => (st.edges x).size) hv, hdeg0]; omega },
    hT2, rfl, fun x hxv => by simp [st1, hxv],
    rfl, rfl, rfl⟩

/-! ## Op D4b: `removeSufLeafContractParent` -/

/-- Case D4b (`sufCount v = 1`, `(edges v).size = 0`, `v ≠ 0`, and parent `u ≠ 0` has
`sufCount u = 0` and `(uEdges').size = 1`): deletes leaf `v` and contracts `u` between
`q = parent u` and its sole remaining child `d`, in worst-case `O(log σ + 1)` time. -/
@[expose] def ConcreteSTree.removeSufLeafContractParent (st : ConcreteSTree α) (v u : ℕ)
    (uEdges' : BTree α ℕ) (delCost : ℕ) (p : ℕ × ℕ) : ConcreteSTree α × ℕ :=
  let q := (st.parent u).getD 0
  match uEdges'.toList, st.nodeChar u (st.depth q) with
  | [(_, d)], some b =>
    let insCost := (BTree.insertQ 2 b d (st.edges q)).countQueries BTree.orderOracle
    let st1 := st.sufListRemove v p
    let lot1 := st1.lot.contractNode (2 * u) (2 * v) (2 * v + 1)
    let lot2 := lot1.removeLeaf (2 * u) (2 * v + 1)
    let lot3 := lot2.contractNode (2 * q) (2 * u) (2 * d)
    let st2 : ConcreteSTree α := {
      st1 with
      activeNodes := (st1.activeNodes.erase v).erase u
      numActiveNodes := st1.numActiveNodes - 2
      edges := fun x =>
        if x = v ∨ x = u then .leaf
        else if x = q then BTree.insert 2 b d (st1.edges q)
        else st1.edges x
      parent := fun x =>
        if x = d then some q
        else if x = v ∨ x = u then none
        else st1.parent x
      slink := fun x => if x = v ∨ x = u then none else st1.slink x
      lot := lot3
      numEdges := st1.numEdges - 2
    }
    (st2, delCost + insCost + 6)
  | _, _ => (st, delCost + 1)

theorem ConcreteSTree.removeSufLeafContractParent_spec [Fintype α]
    {S' : ActiveSet α} {occ st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ ∅ st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S' label)
    (hstr_S' : ∀ j ∈ S'.ids, (st.strArr j).toList = S'.strOf j)
    {v u : ℕ} {a : α} {delCost : ℕ} {p : ℕ × ℕ}
    (hsub_occ : activeOcc S' ⊆ occ.erase p)
    (hclosed : ∀ w, w ≠ [] → IsOccNode st.strArr (occ.erase p) w →
      IsOccNode st.strArr (occ.erase p) w.tail)
    (hv : v ∈ st.activeNodes) (hv0 : v ≠ 0) (hu : u ∈ st.activeNodes) (hu0 : u ≠ 0)
    (hp : p ∈ sufList v) (hsc1 : st.sufCount v = 1) (hdeg0 : (st.edges v).size = 0)
    (hlk_uv : BTree.lookup a (st.edges u) = some v)
    (hscu0 : st.sufCount u = 0) (hsz1 : (BTree.erase 2 a (st.edges u)).size = 1) :
    let (st', cost) := st.removeSufLeafContractParent v u (BTree.erase 2 a (st.edges u)) delCost p
    let sufList' := fun x => if x = v then (sufList v).erase p else sufList x
    cost ≤ delCost + 4 * (Nat.log 2 (Fintype.card α) + 1) + 6 ∧
    ∃ lN' lL' lC' lLO',
      st'.CoreValidRep (occ.erase p) ∅ label sufList' lN' lL' lC' lLO' lR ∧
      st'.ComTrieValid S' label ∧
      st'.activeNodes = (st.activeNodes.erase v).erase u ∧
      (∀ x, x ≠ v → x ≠ u → st'.slink x = st.slink x) ∧
      st'.strArr = st.strArr ∧ st'.activeStrIds = st.activeStrIds ∧
      st'.totalStrLen = st.totalStrLen := by
  dsimp only [ConcreteSTree.removeSufLeafContractParent]
  obtain ⟨hdll1, hcnt1, hmem1, htot1⟩ := sufListRemove_dll_spec hC hv hp
  obtain ⟨hno_child_v, hsub_iff, hnode_ne_u, _⟩ :=
    leaf_delete_occ_char hC hv hu hp hsc1 hdeg0 hlk_uv
  have hwf_v := hC.edges_wf v hv
  have hwf_u := hC.edges_wf u hu
  have hlk_v_none := btree_lookup_none_of_size_zero hwf_v hdeg0
  obtain ⟨_, huv_ext, hmid_uv⟩ := (hC.edges_spec u hu a v).mp hlk_uv
  have huv_pre : label u <+: label v := (List.prefix_append _ _).trans huv_ext
  have hlen_uv : (label u).length < (label v).length := by
    have := huv_ext.length_le; simp at this; omega
  have huv_ne : u ≠ v := fun h => by rw [h] at hlen_uv; omega
  set uEdges' := BTree.erase 2 a (st.edges u)
  have hwf_u' : BTree.IsWF 2 uEdges' := hwf_u.erase a
  have hlk_u' : ∀ b, BTree.lookup b uEdges' = if b = a then none else BTree.lookup b (st.edges u) :=
    fun b => BTree.lookup_erase hwf_u a b
  have hsz_u : (st.edges u).size = 2 := by
    have hpos : 0 < (st.edges u).size := by
      by_contra h0; push Not at h0
      have := btree_lookup_none_of_size_zero hwf_u (Nat.eq_zero_of_le_zero h0) a
      rw [hlk_uv] at this; simp at this
    have hsz : uEdges'.size =
        if (BTree.lookup a (st.edges u)).isSome then (st.edges u).size - 1
        else (st.edges u).size := BTree.size_erase hwf_u a
    rw [hlk_uv] at hsz; simp only [Option.isSome_some, ↓reduceIte] at hsz; omega
  obtain ⟨cd, d, htl_u', hlk_u'_d, hlk_u'_none⟩ := btree_toList_eq_singleton_of_size_one hwf_u' hsz1
  have hcd_ne_a : cd ≠ a := fun h => by simp [hlk_u', h] at hlk_u'_d
  have hlk_ud : BTree.lookup cd (st.edges u) = some d := by
    simpa [hlk_u', hcd_ne_a] using hlk_u'_d
  obtain ⟨hd_mem, hud_ext, hmid_ud⟩ := (hC.edges_spec u hu cd d).mp hlk_ud
  have hud_pre : label u <+: label d := (List.prefix_append _ _).trans hud_ext
  have hlen_ud : (label u).length < (label d).length := by
    have := hud_ext.length_le; simp at this; omega
  have hdu : d ≠ u := fun h => by rw [h] at hlen_ud; omega
  have hdv : d ≠ v := fun h => by
    subst d
    obtain ⟨r₁, hr₁⟩ := hud_ext; obtain ⟨r₂, hr₂⟩ := huv_ext
    have hget : (label u ++ [cd] ++ r₁)[(label u).length]? =
        (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
    exact hcd_ne_a (by simpa [List.append_assoc] using hget)
  have hd0 : d ≠ 0 := fun h => by rw [h, hC.label_root] at hlen_ud; simp at hlen_ud
  obtain ⟨q, hq_mem, b_old, hpar_u, hlk_qu⟩ := hC.parent_spec u hu hu0
  obtain ⟨_, hqu_ext, hmid_qu⟩ := (hC.edges_spec q hq_mem b_old u).mp hlk_qu
  have hqu_pre : label q <+: label u := (List.prefix_append _ _).trans hqu_ext
  have hlen_qu : (label q).length < (label u).length := by
    have := hqu_ext.length_le; simp at this; omega
  have hqu_ne : q ≠ u := fun h => by rw [h] at hlen_qu; omega
  have hqv_ne : q ≠ v := fun h => by rw [h] at hlen_qu; omega
  have hqd_ne : q ≠ d := fun h => by rw [h] at hlen_qu; omega
  obtain ⟨b, hnc_q, hqu_ext'⟩ := nodeChar_prefix_ext hC hq_mem hu hqu_pre hqu_ne
  have hb_eq : b = b_old := by
    obtain ⟨r₁, hr₁⟩ := hqu_ext'; obtain ⟨r₂, hr₂⟩ := hqu_ext
    have hget : (label q ++ [b] ++ r₁)[(label q).length]? =
        (label q ++ [b_old] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
    simpa [List.append_assoc] using hget
  subst b_old
  simp only [hpar_u, Option.getD_some, htl_u', hnc_q]
  have hu_not_node : ¬ IsOccNode st.strArr (occ.erase p) (label u) := by
    rintro (hnil | ⟨r, hr, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
    · exact hu0 (hC.label_inj u hu 0 hC.root_mem (hnil.trans hC.label_root.symm))
    · have hr_mem : r ∈ sufList u := (hC.sufList_mem u hu r).mpr ⟨Finset.mem_of_mem_erase hr, hEq⟩
      have hpos : 0 < (sufList u).length := List.length_pos_iff.mpr (List.ne_nil_of_mem hr_mem)
      rw [← hC.sufCount_eq u hu, hscu0] at hpos; omega
    · have hch_eq_cd : ∀ ch, OccSubstr st.strArr (occ.erase p) (label u ++ [ch]) → ch = cd := by
        intro ch hch
        obtain ⟨hch0, hnua⟩ := (hsub_iff _).mp hch
        have hcha : ch ≠ a := fun h => hnua (h ▸ List.prefix_rfl)
        rcases hch0 with hnil | ⟨r, hr, hpre⟩
        · simp at hnil
        · obtain ⟨y, hy, hy_lab⟩ := hC.label_surj _ (Or.inr (Or.inl ⟨r, hr, rfl⟩))
          have huy : u ≠ y := fun h => by
            have := (h ▸ hy_lab ▸ hpre).length_le; simp at this
          obtain ⟨ch', c', hlk', _, hc'y⟩ :=
            hC.exists_child_prefix hu hy ((List.prefix_append _ _).trans (hy_lab ▸ hpre)) huy
          have hch_eq : ch' = ch := by
            obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu ch' c').mp hlk').2.1.trans hc'y
            obtain ⟨r₂, hr₂⟩ := hy_lab ▸ hpre
            have hget : (label u ++ [ch'] ++ r₁)[(label u).length]? =
                (label u ++ [ch] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          have hlk_ch : BTree.lookup ch uEdges' = some c' := by
            rw [hlk_u']; simp only [hcha, ↓reduceIte]; exact hch_eq ▸ hlk'
          by_contra hne'; rw [hlk_u'_none ch hne'] at hlk_ch; simp at hlk_ch
      exact hne ((hch_eq_cd c₁ h1).trans (hch_eq_cd c₂ h2).symm)
  have hnode_iff : ∀ w, IsOccNode st.strArr (occ.erase p) w ↔
      IsOccNode st.strArr occ w ∧ w ≠ label v ∧ w ≠ label u := by
    intro w
    by_cases hwu : w = label u
    · subst w; exact ⟨fun h => absurd h hu_not_node, fun h => absurd rfl h.2.2⟩
    · rw [hnode_ne_u w hwu]; tauto
  have hv_not_node : ¬ IsOccNode st.strArr (occ.erase p) (label v) := fun h =>
    ((hnode_iff _).mp h).2.1 rfl
  have hdz_of_qb : ∀ z, IsOccNode st.strArr (occ.erase p) z → label q ++ [b] <+: z →
      label d <+: z := by
    intro z hzn hqz
    obtain ⟨hz0, _, hznu⟩ := (hnode_iff z).mp hzn
    obtain ⟨y, hy, hy_lab⟩ := hC.label_surj z hz0
    have hqy : q ≠ y := fun h => by
      have := (h ▸ hy_lab ▸ hqz).length_le; simp at this
    obtain ⟨b', c', hlk', _, hc'y⟩ :=
      hC.exists_child_prefix hq_mem hy ((List.prefix_append _ _).trans (hy_lab ▸ hqz)) hqy
    have hb' : b' = b := by
      obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec q hq_mem b' c').mp hlk').2.1.trans hc'y
      obtain ⟨r₂, hr₂⟩ := hy_lab ▸ hqz
      have hget : (label q ++ [b'] ++ r₁)[(label q).length]? =
          (label q ++ [b] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
      simpa [List.append_assoc] using hget
    have hc'u : c' = u := Option.some.inj ((hb' ▸ hlk').symm.trans hlk_qu)
    subst c'
    have huy : u ≠ y := fun h => hznu (hy_lab.symm.trans (h ▸ rfl))
    obtain ⟨ch', c'', hlk'', _, hc''y⟩ := hC.exists_child_prefix hu hy hc'y huy
    have hch'a : ch' ≠ a := fun h => by
      have h1 : label u ++ [a] <+: z :=
        h ▸ hy_lab ▸ ((hC.edges_spec u hu ch' c'').mp hlk'').2.1.trans hc''y
      exact ((hsub_iff z).mp hzn.occSubstr).2 h1
    have hch'cd : ch' = cd := by
      by_contra hne
      have h0 := hlk_u'_none ch' hne
      simp only [hlk_u', hch'a, ↓reduceIte, hlk''] at h0; cases h0
    have hc''d : c'' = d := Option.some.inj ((hch'cd ▸ hlk'').symm.trans hlk_ud)
    exact hy_lab ▸ hc''d ▸ hc''y
  have h2q_mem : 2 * q ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨q, hq_mem, rfl⟩
  have h2u_mem : 2 * u ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have h2v_mem : 2 * v ∈ lN := hC.lotNodes_eq ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hpos_v : 0 < st.sufCount v := by omega
  have h2v1_leaf : 2 * v + 1 ∈ lL :=
    hC.lotLeaves_eq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hpos_v⟩, rfl⟩
  have h2v1_ch : 2 * v + 1 ∈ lC (2 * v) :=
    (hC.lotChildren_mem v hv (2 * v + 1)).mpr (Or.inr ⟨hpos_v, rfl⟩)
  have h2v_ch : 2 * v ∈ lC (2 * u) :=
    (hC.lotChildren_mem u hu (2 * v)).mpr (Or.inl ⟨a, v, hlk_uv, rfl⟩)
  have h2d_ch : 2 * d ∈ lC (2 * u) :=
    (hC.lotChildren_mem u hu (2 * d)).mpr (Or.inl ⟨cd, d, hlk_ud, rfl⟩)
  have h2u_ch : 2 * u ∈ lC (2 * q) :=
    (hC.lotChildren_mem q hq_mem (2 * u)).mpr (Or.inl ⟨b, u, hlk_qu, rfl⟩)
  have h2v_eq : lC (2 * v) = [2 * v + 1] := by
    refine nodup_eq_singleton_of_forall (hC.lot_valid.sib (2 * v) h2v_mem).nodup
      h2v1_ch fun z hz => ?_
    rcases (hC.lotChildren_mem v hv z).mp hz with ⟨c', _, hlk', _⟩ | ⟨_, rfl⟩
    · rw [hlk_v_none c'] at hlk'; simp at hlk'
    · rfl
  have hNR0 : ∀ x ∈ lN, x ≠ 0 → x ≠ 2 * v →
      (lC x).length ≥ 2 ∨ ∃ ℓ ∈ lL, lC x = [ℓ] :=
    fun x hx hx0 _ => hC.lot_valid.nonroot_children x hx hx0
  have hlot1 := LeafOrderTree.contractNode_valid (c := 2 * v + 1) hC.lot_valid.toValidBase
    hNR0 h2u_mem h2v_mem (by omega) h2v_ch h2v_eq
  dsimp only at hlot1
  let lC1 : ℕ → List ℕ :=
    fun x => if x = 2 * u then LeafOrderTree.listReplace (lC (2 * u)) (2 * v) (2 * v + 1) else lC x
  have h2u_mem1 : 2 * u ∈ lN.erase (2 * v) := Finset.mem_erase.mpr ⟨by omega, h2u_mem⟩
  have h2q_mem1 : 2 * q ∈ lN.erase (2 * v) := Finset.mem_erase.mpr ⟨by omega, h2q_mem⟩
  have h2v1_ch1 : 2 * v + 1 ∈ lC1 (2 * u) := by
    simp only [lC1, ↓reduceIte,
      LeafOrderTree.mem_listReplace_iff (hC.lot_valid.sib (2 * u) h2u_mem).nodup h2v_ch, true_or]
  have h2v1_not_u : 2 * v + 1 ∉ lC (2 * u) := fun hm =>
    hC.lot_valid.children_disj (2 * v) h2v_mem (2 * u) h2u_mem (by omega) (2 * v + 1) h2v1_ch hm
  have hlC1_len : (lC1 (2 * u)).length = 2 := by
    simp only [lC1, ↓reduceIte, LeafOrderTree.listReplace_length]
    rw [lotChildren_length_eq hC hu]; simp [hscu0, hsz_u]
  have hlot2_base := LeafOrderTree.removeLeaf_validBase hlot1.toValidBase
    h2u_mem1 h2v1_leaf h2v1_ch1 (Or.inr (by dsimp only [lC1] at hlC1_len; omega))
  dsimp only at hlot2_base
  let lC2 : ℕ → List ℕ := fun x => if x = 2 * u then (lC1 (2 * u)).erase (2 * v + 1) else lC1 x
  have h2u_erase_eq : (lC1 (2 * u)).erase (2 * v + 1) = [2 * d] := by
    have hnd1 := (hlot1.sib (2 * u) h2u_mem1).nodup
    have hnd_u := (hC.lot_valid.sib (2 * u) h2u_mem).nodup
    have hmem_er : ∀ z, z ∈ (lC1 (2 * u)).erase (2 * v + 1) ↔ z ∈ lC (2 * u) ∧ z ≠ 2 * v := by
      intro z
      simp only [lC1, ↓reduceIte] at hnd1 ⊢
      rw [hnd1.mem_erase_iff, LeafOrderTree.mem_listReplace_iff hnd_u h2v_ch]
      constructor
      · rintro ⟨hne, rfl | h⟩
        · exact absurd rfl hne
        · exact h
      · rintro ⟨hz, hzv⟩
        exact ⟨fun h => h2v1_not_u (h ▸ hz), Or.inr ⟨hz, hzv⟩⟩
    refine nodup_eq_singleton_of_forall (hnd1.erase _) ((hmem_er _).mpr ⟨h2d_ch, by omega⟩)
      fun z hz => ?_
    obtain ⟨hzu, hzv⟩ := (hmem_er z).mp hz
    rcases (hC.lotChildren_mem u hu z).mp hzu with ⟨c', w', hlk', rfl⟩ | ⟨hpos, _⟩
    · have hc'a : c' ≠ a := fun h => by
        rw [h, hlk_uv] at hlk'; exact hzv (congrArg (2 * ·) (Option.some.inj hlk').symm)
      have hc'cd : c' = cd := by
        by_contra hne
        have h0 := hlk_u'_none c' hne
        simp only [hlk_u', hc'a, ↓reduceIte, hlk'] at h0; cases h0
      have hw'd : w' = d := Option.some.inj ((hc'cd ▸ hlk').symm.trans hlk_ud)
      rw [hw'd]
    · omega
  have hNR2 : ∀ x ∈ lN.erase (2 * v), x ≠ 0 → x ≠ 2 * u →
      ((lC2 x).length ≥ 2 ∨ ∃ ℓ ∈ lL.erase (2 * v + 1), lC2 x = [ℓ]) := by
    intro x hx hx0 hxu
    simp only [lC2, hxu, ↓reduceIte]
    rcases hlot1.nonroot_children x hx hx0 with h2 | ⟨ℓ, hℓ, h1⟩
    · exact Or.inl h2
    · have hne : ℓ ≠ 2 * v + 1 := fun h =>
        hlot1.children_disj (2 * u) h2u_mem1 x hx (Ne.symm hxu) (2 * v + 1) h2v1_ch1
          (by rw [h1, ← h]; simp)
      exact Or.inr ⟨ℓ, Finset.mem_erase.mpr ⟨hne, hℓ⟩, h1⟩
  have h2u_ch2 : 2 * u ∈ lC2 (2 * q) := by
    simp only [lC2, lC1, show 2 * q ≠ 2 * u by omega, ↓reduceIte]; exact h2u_ch
  have hlot3 := LeafOrderTree.contractNode_valid (c := 2 * d) hlot2_base hNR2
    h2q_mem1 h2u_mem1 (by omega) h2u_ch2 (by simpa only [lC1, ↓reduceIte] using h2u_erase_eq)
  dsimp only at hlot3
  have hwf_q := hC.edges_wf q hq_mem
  have hcost_ins := btree_insertQ_cost_le hwf_q b d
  have hsz_q : (BTree.insert 2 b d (st.edges q)).size = (st.edges q).size := by
    rw [BTree.size_insert hwf_q b d, hlk_qu]; simp
  set st1 := st.sufListRemove v p
  set st2 : ConcreteSTree α := {
    st1 with
    activeNodes := (st1.activeNodes.erase v).erase u
    numActiveNodes := st1.numActiveNodes - 2
    edges := fun x =>
      if x = v ∨ x = u then .leaf
      else if x = q then BTree.insert 2 b d (st1.edges q)
      else st1.edges x
    parent := fun x =>
      if x = d then some q
      else if x = v ∨ x = u then none
      else st1.parent x
    slink := fun x => if x = v ∨ x = u then none else st1.slink x
    lot := ((st1.lot.contractNode (2 * u) (2 * v) (2 * v + 1)).removeLeaf (2 * u) (2 * v + 1))
      |>.contractNode (2 * q) (2 * u) (2 * d)
    numEdges := st1.numEdges - 2
  }
  have hact_sub : st2.activeNodes ⊆ st.activeNodes :=
    (Finset.erase_subset u _).trans (Finset.erase_subset v _)
  have hT2 : st2.ComTrieValid S' label :=
    comTrieValid_of_erase_nodes hT hstr_S' hsub_occ hact_sub
      (fun x hx hxn => Finset.mem_erase.mpr
        ⟨fun h => hu_not_node (h ▸ hxn), Finset.mem_erase.mpr ⟨fun h => hv_not_node (h ▸ hxn), hx⟩⟩)
      rfl rfl rfl rfl rfl rfl rfl
  let lC3 : ℕ → List ℕ :=
    fun x => if x = 2 * q then LeafOrderTree.listReplace (lC (2 * q)) (2 * u) (2 * d) else lC2 x
  have hlot3_eq : (fun x => if x =
    2 * q then LeafOrderTree.listReplace (lC2 (2 * q)) (2 * u) (2 * d)
      else lC2 x) = lC3 := by
    funext x
    by_cases hxq : x = 2 * q
    · subst x; simp only [lC3, lC2, lC1, show 2 * q ≠ 2 * u by omega, ↓reduceIte]
    · simp only [lC3, hxq, ↓reduceIte]
  refine ⟨by omega, (lN.erase (2 * v)).erase (2 * u), lL.erase (2 * v + 1), lC3,
    fun x => (lLO x).erase (2 * v + 1),
    { occ_bounds := fun r hr => hC.occ_bounds r (Finset.mem_of_mem_erase hr)
      root_mem := Finset.mem_erase.mpr ⟨hu0.symm, Finset.mem_erase.mpr ⟨hv0.symm, hC.root_mem⟩⟩
      numActive_eq := by
        simp only [st2, st1, ConcreteSTree.sufListRemove_numActiveNodes,
          ConcreteSTree.sufListRemove_activeNodes]
        have hu_in : u ∈ st.activeNodes.erase v := Finset.mem_erase.mpr ⟨huv_ne, hu⟩
        rw [Finset.card_erase_of_mem hu_in, Finset.card_erase_of_mem hv, hC.numActive_eq]
        omega
      lt_next := fun x hx => hC.lt_next x (hact_sub hx)
      label_root := hC.label_root
      depth_eq := fun x hx => hC.depth_eq x (hact_sub hx)
      label_mem := fun x hx =>
        (hnode_iff _).mpr ⟨hC.label_mem x (hact_sub hx),
          fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            (hC.label_inj x (hact_sub hx) v hv h),
          fun h => (Finset.mem_erase.mp hx).1 (hC.label_inj x (hact_sub hx) u hu h)⟩
      label_inj := fun x hx y hy => hC.label_inj x (hact_sub hx) y (hact_sub hy)
      label_surj := fun w hw => by
        obtain ⟨hw0, hnwv, hnwu⟩ := (hnode_iff w).mp hw
        obtain ⟨x, hx, hxl⟩ := hC.label_surj w hw0
        exact ⟨x, Finset.mem_erase.mpr ⟨fun h => hnwu (hxl.symm.trans (h ▸ rfl)),
          Finset.mem_erase.mpr ⟨fun h => hnwv (hxl.symm.trans (h ▸ rfl)), hx⟩⟩, hxl⟩
      edges_wf := fun x hx => by
        have hxu := (Finset.mem_erase.mp hx).1
        have hxv := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxm := hact_sub hx
        simp only [st2, st1, ConcreteSTree.sufListRemove_edges, hxv, hxu, or_self, ↓reduceIte]
        split_ifs with hxq
        · subst x; exact hwf_q.insert b d
        · exact hC.edges_wf x hxm
      edges_spec := fun x hx ch w => by
        have hxu := (Finset.mem_erase.mp hx).1
        have hxv := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxm := hact_sub hx
        simp only [st2, st1, ConcreteSTree.sufListRemove_edges,
          ConcreteSTree.sufListRemove_activeNodes, hxv, hxu, or_self, ↓reduceIte]
        by_cases hxq : x = q
        · subst x
          simp only [↓reduceIte, BTree.lookup_insert hwf_q]
          by_cases hchb : ch = b
          · subst ch
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨Finset.mem_erase.mpr ⟨hdu, Finset.mem_erase.mpr ⟨hdv, hd_mem⟩⟩,
                hqu_ext'.trans hud_pre, fun z hzn hqz hzd => ?_⟩
              obtain ⟨hz0, _, hznu⟩ := (hnode_iff z).mp hzn
              by_cases hle : z.length ≤ (label u).length
              · rcases hmid_qu z hz0 hqz (List.prefix_of_prefix_length_le hzd hud_pre hle) with
                    h1 | h2
                · exact Or.inl h1
                · exact absurd h2 hznu
              · rcases hmid_ud z hz0 (List.prefix_of_prefix_length_le hud_pre hzd (by omega))
                    hzd with h1 | h2
                · exact absurd h1 hznu
                · exact Or.inr h2
            · rintro ⟨hwm, hpre, hmid⟩
              have hwn : IsOccNode st.strArr (occ.erase p) (label w) :=
                (hnode_iff _).mpr ⟨hC.label_mem w (hact_sub hwm),
                  fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1
                    (hC.label_inj w (hact_sub hwm) v hv h),
                  fun h => (Finset.mem_erase.mp hwm).1 (hC.label_inj w (hact_sub hwm) u hu h)⟩
              have hdw : label d <+: label w := hdz_of_qb (label w) hwn hpre
              have hdn : IsOccNode st.strArr (occ.erase p) (label d) :=
                (hnode_iff _).mpr ⟨hC.label_mem d hd_mem,
                  fun h => hdv (hC.label_inj d hd_mem v hv h),
                  fun h => hdu (hC.label_inj d hd_mem u hu h)⟩
              rcases hmid (label d) hdn (hqu_pre.trans hud_pre) hdw with h1 | h2
              · exact absurd (hC.label_inj d hd_mem q hq_mem h1) hqd_ne.symm
              · exact hC.label_inj d hd_mem w (hact_sub hwm) h2
          · simp only [hchb, ↓reduceIte, hC.edges_spec q hq_mem ch w]
            constructor
            · rintro ⟨hwm, hpre, hmid⟩
              have hwu : w ≠ u := fun h => by
                subst w
                obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hqu_ext'
                have hget : (label q ++ [ch] ++ r₁)[(label q).length]? =
                    (label q ++ [b] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
                exact hchb (by simpa [List.append_assoc] using hget)
              have hwv : w ≠ v := fun h => by
                subst w
                obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hqu_ext'.trans huv_pre
                have hget : (label q ++ [ch] ++ r₁)[(label q).length]? =
                    (label q ++ [b] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
                exact hchb (by simpa [List.append_assoc] using hget)
              exact ⟨Finset.mem_erase.mpr ⟨hwu, Finset.mem_erase.mpr ⟨hwv, hwm⟩⟩, hpre,
                fun z hzn hqz hzw => hmid z ((hnode_iff z).mp hzn).1 hqz hzw⟩
            · rintro ⟨hwm, hpre, hmid⟩
              refine ⟨hact_sub hwm, hpre, fun z hz0 hqz hzw => ?_⟩
              have hznv : z ≠ label v := fun h =>
                hno_child_v w (hact_sub hwm) (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1
                  (h ▸ hzw)
              have hznu : z ≠ label u := fun h => by
                rw [h] at hzw
                obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hqu_ext'.trans hzw
                have hget : (label q ++ [ch] ++ r₁)[(label q).length]? =
                    (label q ++ [b] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
                exact hchb (by simpa [List.append_assoc] using hget)
              exact hmid z ((hnode_iff z).mpr ⟨hz0, hznv, hznu⟩) hqz hzw
        · simp only [hxq, ↓reduceIte, hC.edges_spec x hxm ch w]
          constructor
          · rintro ⟨hwm, hpre, hmid⟩
            have hwu : w ≠ u := fun h => by
              subst w
              have hxu_p : label x <+: label u := (List.prefix_append _ _).trans hpre
              have hlen_x : (label x).length < (label u).length := by
                have := hpre.length_le; simp at this; omega
              by_cases hle : (label x).length ≤ (label q).length
              · rcases hmid (label q) (hC.label_mem q hq_mem)
                    (List.prefix_of_prefix_length_le hxu_p hqu_pre hle) hqu_pre with h1 | h2
                · exact hxq (hC.label_inj x hxm q hq_mem h1.symm)
                · exact hqu_ne (hC.label_inj q hq_mem u hu h2)
              · rcases hmid_qu (label x) (hC.label_mem x hxm)
                    (List.prefix_of_prefix_length_le hqu_pre hxu_p (by omega)) hxu_p with h1 | h2
                · exact hxq (hC.label_inj x hxm q hq_mem h1)
                · rw [h2] at hlen_x; omega
            have hwv : w ≠ v := fun h => by
              subst w
              have hxv_p : label x <+: label v := (List.prefix_append _ _).trans hpre
              have hlen_x : (label x).length < (label v).length := by
                have := hpre.length_le; simp at this; omega
              by_cases hle : (label x).length ≤ (label u).length
              · rcases hmid (label u) (hC.label_mem u hu)
                    (List.prefix_of_prefix_length_le hxv_p huv_pre hle) huv_pre with h1 | h2
                · exact hxu (hC.label_inj x hxm u hu h1.symm)
                · exact huv_ne (hC.label_inj u hu v hv h2)
              · rcases hmid_uv (label x) (hC.label_mem x hxm)
                    (List.prefix_of_prefix_length_le huv_pre hxv_p (by omega)) hxv_p with h1 | h2
                · exact hxu (hC.label_inj x hxm u hu h1)
                · rw [h2] at hlen_x; omega
            exact ⟨Finset.mem_erase.mpr ⟨hwu, Finset.mem_erase.mpr ⟨hwv, hwm⟩⟩, hpre,
              fun z hzn hxz hzw => hmid z ((hnode_iff z).mp hzn).1 hxz hzw⟩
          · rintro ⟨hwm, hpre, hmid⟩
            refine ⟨hact_sub hwm, hpre, fun z hz0 hxz hzw => ?_⟩
            have hznv : z ≠ label v := fun h =>
              hno_child_v w (hact_sub hwm) (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1
                (h ▸ hzw)
            have hznu : z ≠ label u := fun h => by
              rw [h] at hxz hzw
              have hlen_xu : (label x).length < (label u).length :=
                lt_of_le_of_ne hxz.length_le fun hEq =>
                  hxu (hC.label_inj x hxm u hu (hxz.eq_of_length hEq))
              by_cases hle : (label x).length ≤ (label q).length
              · have hqn : IsOccNode st.strArr (occ.erase p) (label q) :=
                  (hnode_iff _).mpr ⟨hC.label_mem q hq_mem,
                    fun h' => hqv_ne (hC.label_inj q hq_mem v hv h'),
                    fun h' => hqu_ne (hC.label_inj q hq_mem u hu h')⟩
                rcases hmid (label q) hqn (List.prefix_of_prefix_length_le hxz hqu_pre hle)
                    (hqu_pre.trans hzw) with h1 | h2
                · exact hxq (hC.label_inj x hxm q hq_mem h1.symm)
                · have := hzw.length_le; rw [← h2] at this; omega
              · rcases hmid_qu (label x) (hC.label_mem x hxm)
                    (List.prefix_of_prefix_length_le hqu_pre hxz (by omega)) hxz with h1 | h2
                · exact hxq (hC.label_inj x hxm q hq_mem h1)
                · rw [h2] at hlen_xu; omega
            exact hmid z ((hnode_iff z).mpr ⟨hz0, hznv, hznu⟩) hxz hzw
      parent_root := by
        simp [st2, st1, hd0.symm, hv0.symm, hu0.symm, hC.parent_root]
      parent_spec := fun w hw hw0 => by
        have hwu := (Finset.mem_erase.mp hw).1
        have hwv := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        have hwm := hact_sub hw
        simp only [st2, st1, ConcreteSTree.sufListRemove_parent,
          ConcreteSTree.sufListRemove_edges, ConcreteSTree.sufListRemove_activeNodes]
        by_cases hwd : w = d
        · subst w
          exact ⟨q, Finset.mem_erase.mpr ⟨hqu_ne, Finset.mem_erase.mpr ⟨hqv_ne, hq_mem⟩⟩, b,
            by simp, by simp [hqv_ne, hqu_ne, BTree.lookup_insert hwf_q]⟩
        · obtain ⟨x, hx, ch, hpar_w, hlk_xw⟩ := hC.parent_spec w hwm hw0
          have hxv : x ≠ v := fun h => by rw [h, hlk_v_none ch] at hlk_xw; simp at hlk_xw
          have hxu : x ≠ u := fun h => by
            subst x
            have hcha : ch ≠ a := fun h' => by
              rw [h', hlk_uv] at hlk_xw; exact hwv (Option.some.inj hlk_xw).symm
            have hchcd : ch = cd := by
              by_contra hne
              have h0 := hlk_u'_none ch hne
              simp only [hlk_u', hcha, ↓reduceIte, hlk_xw] at h0; cases h0
            rw [hchcd, hlk_ud] at hlk_xw; exact hwd (Option.some.inj hlk_xw).symm
          refine ⟨x, Finset.mem_erase.mpr ⟨hxu, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩, ch,
            by simp [hwd, hwv, hwu, hpar_w], ?_⟩
          simp only [hxv, hxu, or_self, ↓reduceIte]
          by_cases hxq : x = q
          · subst x
            have hchb : ch ≠ b := fun h => by
              rw [h, hlk_qu] at hlk_xw; exact hwu (Option.some.inj hlk_xw).symm
            simp [BTree.lookup_insert hwf_q, hchb, hlk_xw]
          · simp [hxq, hlk_xw]
      slink_root := by
        simp [st2, st1, hv0.symm, hu0.symm, hC.slink_root]
      slink_spec := fun x hx hx0 _ => by
        have hxu := (Finset.mem_erase.mp hx).1
        have hxv := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxm := hact_sub hx
        obtain ⟨sx, hsx, hsl, hxl⟩ := hC.slink_spec x hxm hx0 (by simp)
        have hxn : IsOccNode st.strArr (occ.erase p) (label x) :=
          (hnode_iff _).mpr ⟨hC.label_mem x hxm,
            fun h => hxv (hC.label_inj x hxm v hv h),
            fun h => hxu (hC.label_inj x hxm u hu h)⟩
        have hx_ne_nil : label x ≠ [] := fun h =>
          hx0 (hC.label_inj x hxm 0 hC.root_mem (h.trans hC.label_root.symm))
        have hsx_n : IsOccNode st.strArr (occ.erase p) (label sx) :=
          hxl ▸ hclosed (label x) hx_ne_nil hxn
        have hsxv : sx ≠ v := fun h => hv_not_node (h ▸ hsx_n)
        have hsxu : sx ≠ u := fun h => hu_not_node (h ▸ hsx_n)
        exact ⟨sx, Finset.mem_erase.mpr ⟨hsxu, Finset.mem_erase.mpr ⟨hsxv, hsx⟩⟩,
          by simp [st2, st1, hxv, hxu, hsl], hxl⟩
      sufDLL := fun x hx => hdll1 x (hact_sub hx)
      sufCount_eq := fun x hx => hcnt1 x (hact_sub hx)
      sufList_mem := fun x hx r => hmem1 x (hact_sub hx) r
      totalSuf_eq := htot1
      lot_valid := by rw [← hlot3_eq]; exact hlot3
      lotNodes_eq := by
        simp only [st2, st1, ConcreteSTree.sufListRemove_activeNodes]
        rw [hC.lotNodes_eq]
        ext z; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hzu, hzv, x, hx, rfl⟩
          exact ⟨x, ⟨fun h => hzu (by omega), fun h => hzv (by omega), hx⟩, rfl⟩
        · rintro ⟨x, ⟨hxu, hxv, hx⟩, rfl⟩
          exact ⟨by omega, by omega, x, hx, rfl⟩
      lotLeaves_eq := by
        rw [hC.lotLeaves_eq]
        ext z
        simp only [st2, st1, ConcreteSTree.sufListRemove_activeNodes,
          ConcreteSTree.sufListRemove_sufCount, Finset.mem_erase, Finset.mem_image,
          Finset.mem_filter]
        constructor
        · rintro ⟨hz, x, ⟨hx, hpos⟩, rfl⟩
          have hxv : x ≠ v := fun h => hz (by omega)
          have hxu : x ≠ u := fun h => by rw [h, hscu0] at hpos; omega
          exact ⟨x, ⟨⟨hxu, hxv, hx⟩, by simpa [hxv] using hpos⟩, rfl⟩
        · rintro ⟨x, ⟨⟨_, hxv, hx⟩, hpos⟩, rfl⟩
          simp only [hxv, ↓reduceIte] at hpos
          exact ⟨by omega, x, ⟨hx, hpos⟩, rfl⟩
      lotChildren_mem := fun x hx z => by
        have hxu := (Finset.mem_erase.mp hx).1
        have hxv := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxm := hact_sub hx
        simp only [st2, st1, ConcreteSTree.sufListRemove_edges,
          ConcreteSTree.sufListRemove_sufCount]
        by_cases hxq : x = q
        · subst x
          simp only [lC3, ↓reduceIte, hqv_ne, hqu_ne, or_self,
            LeafOrderTree.mem_listReplace_iff (hC.lot_valid.sib (2 * q) h2q_mem).nodup h2u_ch,
            hC.lotChildren_mem q hq_mem z, BTree.lookup_insert hwf_q]
          constructor
          · rintro (rfl | ⟨⟨c, w, hlk, rfl⟩ | ⟨hpos, rfl⟩, hzne⟩)
            · exact Or.inl ⟨b, d, by simp, rfl⟩
            · have hcb : c ≠ b := fun h => by
                rw [h, hlk_qu] at hlk; exact hzne (by rw [Option.some.inj hlk])
              exact Or.inl ⟨c, w, by simp [hcb, hlk], rfl⟩
            · exact Or.inr ⟨hpos, rfl⟩
          · rintro (⟨c, w, hlk, rfl⟩ | ⟨hpos, rfl⟩)
            · by_cases hcb : c = b
              · simp only [hcb, ↓reduceIte, Option.some.injEq] at hlk
                exact Or.inl (by rw [hlk])
              · simp only [hcb, ↓reduceIte] at hlk
                have hwu : w ≠ u := fun h => by
                  subst w
                  obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec q hq_mem c u).mp hlk).2.1
                  obtain ⟨r₂, hr₂⟩ := hqu_ext'
                  have hget : (label q ++ [c] ++ r₁)[(label q).length]? =
                      (label q ++ [b] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
                  exact hcb (by simpa [List.append_assoc] using hget)
                exact Or.inr ⟨Or.inl ⟨c, w, hlk, rfl⟩, by omega⟩
            · exact Or.inr ⟨Or.inr ⟨hpos, rfl⟩, by omega⟩
        · have h2xq : 2 * x ≠ 2 * q := by omega
          have h2xu : 2 * x ≠ 2 * u := by omega
          simp only [lC3, lC2, lC1, h2xq, h2xu, hxv, hxu, hxq, or_self, ↓reduceIte,
            hC.lotChildren_mem x hxm z]
      numEdges_eq := by
        simp only [st2, st1, ConcreteSTree.sufListRemove_numEdges,
          ConcreteSTree.sufListRemove_activeNodes, ConcreteSTree.sufListRemove_edges]
        rw [hC.numEdges_eq]
        have hu_er : u ∈ st.activeNodes.erase v := Finset.mem_erase.mpr ⟨huv_ne, hu⟩
        have hsum : ∑ x ∈ (st.activeNodes.erase v).erase u,
            (if x = v ∨ x = u then BTree.leaf
              else if x = q then BTree.insert 2 b d (st.edges q)
              else st.edges x).size =
            ∑ x ∈ (st.activeNodes.erase v).erase u, (st.edges x).size := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxu := (Finset.mem_erase.mp hx).1
          have hxv := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp only [hxv, hxu, or_self, ↓reduceIte]
          split_ifs with hxq
          · subst x; exact hsz_q
          · rfl
        rw [hsum, ← Finset.add_sum_erase _ (fun x => (st.edges x).size) hv,
          ← Finset.add_sum_erase _ (fun x => (st.edges x).size) hu_er, hdeg0, hsz_u]; omega },
    hT2, rfl, fun x hxv hxu => by
      simp [st1, hxv, hxu],
    rfl, rfl, rfl⟩

end SuffixTreeDeleteLeaf

end Papers.arxiv_2407_17814
