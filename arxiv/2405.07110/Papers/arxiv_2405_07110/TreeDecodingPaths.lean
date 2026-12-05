module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07110.HopDistance
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeBijection
public import Papers.arxiv_2405_07110.TreeDecoding
public import Papers.arxiv_2405_07110.TreeRepresentation

/-!
# Decoded Tree Path Structure of Segment Sublists

This module connects any sublist `s` of the `i`-th segment `segment v i`
(`1 ≤ i ≤ max 1 (n - 1)`) of `v : TreeRepresentation n` to the decoded phylogenetic tree
`decode v : PhylogeneticTree n` (`Proposition 2`,
`results.tex` lines 285–295).

## Source correspondence

- `results.tex` (`\label{prop:HOP_forest}`, lines 285–295):
  `isAncestor_of_mem_ltsPath`, `decode_lts_props`, `segment_eq_lts`,
  `decode_segment_sublist_props`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

section DecodedSegmentPaths

private theorem isAncestor_getLast_of_mem_minDescPath {n : ℕ} (T : PhylogeneticTree n)
    (c w : Fin (2 * n)) (hw : w ∈ T.minDescPath c) :
    T.IsAncestor w ((T.minDescPath c).getLast (minDescPath_ne_nil T c)) := by
  have heq : T.minDescPath c =
      if hne : (T.children c).Nonempty then c :: T.minDescPath (T.minChild c) else [c] := by
    rw [PhylogeneticTree.minDescPath_def]
  split_ifs at heq with hne
  · simp only [heq, List.getLast_cons (minDescPath_ne_nil T (T.minChild c))]
    rw [heq, List.mem_cons] at hw
    rcases hw with hw_eq | hw'
    · rw [hw_eq]; have hch := T.minChild_mem_children hne
      rw [PhylogeneticTree.mem_children_iff] at hch
      have hp := T.isAncestor_parent_of_ne_root hch.1; rw [hch.2] at hp
      exact T.isAncestor_trans hp (mem_minDescPath_props T (T.minChild c) _
        (List.getLast_mem (minDescPath_ne_nil T (T.minChild c)))).1
    · exact isAncestor_getLast_of_mem_minDescPath T (T.minChild c) w hw'
  · simp only [heq, List.mem_singleton] at hw; rw [hw]
    exact (mem_minDescPath_props T c _ (List.getLast_mem (minDescPath_ne_nil T c))).1
termination_by 2 * n - T.depth c
decreasing_by exact depth_minChild_lt T hne

private theorem isAncestor_of_sublist_pair_minDescPath {n : ℕ} (T : PhylogeneticTree n)
    (c w₁ w₂ : Fin (2 * n)) (hsub : List.Sublist [w₁, w₂] (T.minDescPath c)) :
    T.IsAncestor w₁ w₂ := by
  have heq : T.minDescPath c =
      if hne : (T.children c).Nonempty then c :: T.minDescPath (T.minChild c) else [c] := by
    rw [PhylogeneticTree.minDescPath_def]
  split_ifs at heq with hne
  · rw [heq] at hsub; cases hsub with
    | cons _ hsub' => exact isAncestor_of_sublist_pair_minDescPath T (T.minChild c) w₁ w₂ hsub'
    | cons_cons _ hsub' =>
      have hw₂ : w₂ ∈ T.minDescPath (T.minChild c) := List.singleton_sublist.mp hsub'
      have hch := T.minChild_mem_children hne; rw [PhylogeneticTree.mem_children_iff] at hch
      have hp := T.isAncestor_parent_of_ne_root hch.1; rw [hch.2] at hp
      exact T.isAncestor_trans hp (mem_minDescPath_props T (T.minChild c) w₂ hw₂).1
  · rw [heq] at hsub; cases hsub with
    | cons _ hsub' => cases hsub'
    | cons_cons _ hsub' => cases hsub'
termination_by 2 * n - T.depth c
decreasing_by exact depth_minChild_lt T hne

/-- Every vertex `w` on path `T.ltsPath i` (`1 ≤ i ≤ n`) lies between the starting node
`T.nodeOfLabel i` and leaf `⟨i - 1, _⟩` in the ancestor order of `T`. -/
theorem isAncestor_of_mem_ltsPath {n : ℕ} (T : PhylogeneticTree n) {i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) {w : Fin (2 * n)} (hw : w ∈ T.ltsPath i) :
    T.IsAncestor (T.nodeOfLabel i) w ∧ T.IsAncestor w ⟨i - 1, by omega⟩ := by
  obtain ⟨c_max, hc_max, hmin_cmax, hpath⟩ := ltsPath_spec T hi1 hin
  have hgl : (T.minDescPath c_max).getLast (minDescPath_ne_nil T c_max) = ⟨i - 1, by omega⟩ := by
    rw [getLast_minDescPath]; ext; dsimp; omega
  rw [hpath, List.mem_cons] at hw
  rcases hw with rfl | hw'
  · have hch := (T.mem_children_iff).mp hc_max
    have hp := T.isAncestor_parent_of_ne_root hch.1; rw [hch.2] at hp
    have hlast_mem := List.getLast_mem (minDescPath_ne_nil T c_max)
    have h1 := (mem_minDescPath_props T c_max _ hlast_mem).1; rw [hgl] at h1
    exact ⟨PhylogeneticTree.IsAncestor.refl, T.isAncestor_trans hp h1⟩
  · have hch := (T.mem_children_iff).mp hc_max
    have hp := T.isAncestor_parent_of_ne_root hch.1; rw [hch.2] at hp
    have h2 := isAncestor_getLast_of_mem_minDescPath T c_max w hw'; rw [hgl] at h2
    exact ⟨T.isAncestor_trans hp (mem_minDescPath_props T c_max w hw').1, h2⟩

/-- In `decode v`, every entry of `(decode v).lts i` (`1 ≤ i ≤ n`) labels an internal vertex on
`(decode v).ltsPath i` above leaf `⟨i - 1, _⟩`, and ordered pairs preserve ancestor order. -/
theorem decode_lts_props {n : ℕ} (v : TreeRepresentation n) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (∀ x ∈ (decode v).lts i, ∃ (hx1 : 1 ≤ x) (hxn : x ≤ n),
      (decode v).nodeOfLabel x = ⟨n + x - 1, by omega⟩ ∧
      ⟨n + x - 1, by omega⟩ ∈ (decode v).ltsPath i ∧
      (decode v).IsAncestor ⟨n + x - 1, by omega⟩ ⟨i - 1, by omega⟩) ∧
    (∀ x y, List.Sublist [x, y] ((decode v).lts i) →
      ∃ (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n),
        (decode v).IsAncestor ⟨n + x - 1, by omega⟩ ⟨n + y - 1, by omega⟩) := by
  set T := decode v
  obtain ⟨c_max, _, _, hpath⟩ := ltsPath_spec T hi1 hin
  have hlts_map : T.lts i = ((T.minDescPath c_max).dropLast).map T.nodeLabel := by
    dsimp [PhylogeneticTree.lts_def]; rw [hpath]; rfl
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [hlts_map, List.mem_map] at hx; obtain ⟨w, hw, rfl⟩ := hx
    have hnl := mem_dropLast_minDescPath_nonleaf T c_max w hw
    obtain ⟨hx1, hxn⟩ := nodeLabel_bounds T hnl
    have hw_eq : w = ⟨n + T.nodeLabel w - 1, by omega⟩ :=
      (nodeOfLabel_nodeLabel T hnl).symm.trans (decode_nodeOfLabel_eq v hx1 hxn)
    have hw_path : w ∈ T.ltsPath i := by
      rw [hpath]; exact List.mem_cons_of_mem _ ((List.dropLast_sublist _).mem hw)
    exact ⟨hx1, hxn, decode_nodeOfLabel_eq v hx1 hxn, hw_eq ▸ hw_path,
      hw_eq ▸ (isAncestor_of_mem_ltsPath T hi1 hin hw_path).2⟩
  · rw [hlts_map] at hxy; obtain ⟨ws, hws_sub, hws_map⟩ := List.sublist_map_iff.mp hxy
    cases ws with
    | nil => simp at hws_map
    | cons w₁ rest => cases rest with
      | nil => simp at hws_map
      | cons w₂ rest' => cases rest' with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hws_map
          obtain ⟨rfl, rfl⟩ := hws_map
          have hsub_md := hws_sub.trans (List.dropLast_sublist _)
          have hnl1 := mem_dropLast_minDescPath_nonleaf T c_max w₁
            (hws_sub.subset List.mem_cons_self)
          have hnl2 := mem_dropLast_minDescPath_nonleaf T c_max w₂
            (hws_sub.subset (List.mem_cons_of_mem _ List.mem_cons_self))
          obtain ⟨hx1, hxn⟩ := nodeLabel_bounds T hnl1
          obtain ⟨hy1, hyn⟩ := nodeLabel_bounds T hnl2
          have hw1_eq : w₁ = ⟨n + T.nodeLabel w₁ - 1, by omega⟩ :=
            (nodeOfLabel_nodeLabel T hnl1).symm.trans (decode_nodeOfLabel_eq v hx1 hxn)
          have hw2_eq : w₂ = ⟨n + T.nodeLabel w₂ - 1, by omega⟩ :=
            (nodeOfLabel_nodeLabel T hnl2).symm.trans (decode_nodeOfLabel_eq v hy1 hyn)
          exact ⟨hx1, hxn, hy1, hyn,
            hw1_eq ▸ hw2_eq ▸ isAncestor_of_sublist_pair_minDescPath T c_max w₁ w₂ hsub_md⟩
        | cons _ _ => simp at hws_map

/-- For `v : TreeRepresentation n` and `1 ≤ i ≤ max 1 (n - 1)`, the `i`-th segment `segment v i`
equals `1 :: (decode v).lts 1` when `i = 1` and `(decode v).lts i` when `2 ≤ i`. -/
theorem segment_eq_lts {n : ℕ} (v : TreeRepresentation n) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) :
    segment v i = if i = 1 then 1 :: (decode v).lts 1 else (decode v).lts i := by
  have hn := v.pos_of_nonempty; have hin : i ≤ n := by omega
  change (v.1.drop (if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1)).take
    (secondIdx v.1 i - (if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1)) = _
  set lo := if i ≤ 1 then 0 else secondIdx v.1 (i - 1) + 1
  set hi := secondIdx v.1 i
  have hlo_le : lo ≤ hi := by
    dsimp [lo, hi]; split_ifs with h1
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt (v.secondIdx_pred_lt_secondIdx (by omega) hin)
  have hdt : (v.1.drop lo).take (hi - lo) = (v.1.take hi).drop lo := by
    rw [List.drop_take]
  rw [hdt]; split_ifs with h1
  · subst h1
    have h1_le : 1 ≤ hi := by dsimp [hi]; have := firstIdx_lt_secondIdx v.1 1; omega
    have hhi_lt : hi < v.1.length := by rw [v.length_eq]; exact v.secondIdx_lt_length' le_rfl hn
    have hcons : v.1.take hi = 1 :: (v.1.take hi).drop 1 := by
      rw [← List.take_append_drop 1 (v.1.take hi), List.take_take, Nat.min_eq_left h1_le,
        show (1 : ℕ) = 0 + 1 by rfl, List.take_add_one,
        List.getElem?_eq_getElem (by omega : 0 < v.1.length)]
      simp [v.getElem_zero]
    have hd_eq : (v.1.take hi).drop 1 = (decode v).lts 1 := by
      simpa using (decode_lts_eq_drop_take v le_rfl hn).symm
    dsimp [lo]; simpa [hd_eq] using hcons
  · have hnot1 : ¬(i ≤ 1) := by omega
    have hd_eq := decode_lts_eq_drop_take v hi1 hin
    dsimp [lo, hi]; simp only [h1, hnot1, ↓reduceIte] at hd_eq ⊢; exact hd_eq.symm

/-- Any sublist `s` of `segment v i` (`1 ≤ i ≤ max 1 (n - 1)`) consists of labels `x` whose decoded
vertices `⟨n + x - 1, _⟩ = (decode v).nodeOfLabel x` lie on `(decode v).ltsPath i` above leaf
`⟨i - 1, _⟩` in descending ancestor order. -/
theorem decode_segment_sublist_props {n : ℕ} (v : TreeRepresentation n) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) {s : List ℕ}
    (hsub : List.Sublist s (segment v i)) :
    (∀ x ∈ s, ∃ (hx1 : 1 ≤ x) (hxn : x ≤ n),
      (decode v).nodeOfLabel x = ⟨n + x - 1, by omega⟩ ∧
      ⟨n + x - 1, by omega⟩ ∈ (decode v).ltsPath i ∧
      (decode v).IsAncestor ⟨n + x - 1, by omega⟩ ⟨i - 1, by omega⟩) ∧
    (∀ x y, List.Sublist [x, y] s →
      ∃ (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n),
        (decode v).IsAncestor ⟨n + x - 1, by omega⟩ ⟨n + y - 1, by omega⟩) := by
  have hn := v.pos_of_nonempty; have hin : i ≤ n := by omega
  obtain ⟨hlts_el, hlts_pair⟩ := decode_lts_props v hi1 hin
  rw [segment_eq_lts v hi1 hi2] at hsub
  split_ifs at hsub with h1
  · subst h1
    have hr_eq : (⟨n + 1 - 1, by omega⟩ : Fin (2 * n)) = (decode v).root :=
      Fin.ext (by simp [decode_root_def])
    have hnol1 := decode_nodeOfLabel_eq v le_rfl hn
    have hmem_p : (decode v).root ∈ (decode v).ltsPath 1 := by
      rw [← hr_eq, ← hnol1]; dsimp [PhylogeneticTree.ltsPath_def]; split_ifs <;> simp
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · rcases List.mem_cons.mp (hsub.subset hx) with rfl | hx'
      · exact ⟨le_rfl, hn, hnol1, hr_eq.symm ▸ hmem_p,
          hr_eq.symm ▸ (decode v).root_isAncestor _⟩
      · exact hlts_el x hx'
    · rcases List.sublist_cons_iff.mp (hxy.trans hsub) with hxy' | ⟨w', hcons_eq, hxy'⟩
      · exact hlts_pair x y hxy'
      · simp only [List.cons.injEq] at hcons_eq
        obtain ⟨rfl, rfl⟩ := hcons_eq
        obtain ⟨hy1, hyn, _, _, _⟩ := hlts_el y (List.singleton_sublist.mp hxy')
        exact ⟨le_rfl, hn, hy1, hyn, hr_eq.symm ▸ (decode v).root_isAncestor _⟩
  · exact ⟨fun x hx ↦ hlts_el x (hsub.subset hx), fun x y hxy ↦ hlts_pair x y (hxy.trans hsub)⟩

end DecodedSegmentPaths

end Papers.arxiv_2405_07110
