module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Dempsey, Leo van Iersel, Mark Jones,
   Norbert Zeh, "A Simple 4-Approximation Algorithm for Maximum Agreement Forests on Multiple
   Unrooted Binary Trees", arXiv:2409.08440, https://arxiv.org/abs/2409.08440. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08440.Quartets

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Cherries and Lemma 2.1 (`lem:quartet-isomorphic`)

This module proves **Lemma 2.1** (`lem:quartet-isomorphic`, `main.tex:251-253`; Colonius–Schulze)
of Dempsey, van Iersel, Jones, and Zeh (`arXiv:2409.08440`): two binary phylogenetic trees on the
same leaf set `X` are isomorphic if and only if they have no incompatible quartets.

## Main definitions

* `IsCherry`: two distinct leaves `a, b` sharing a common neighbor in `T`.

## Main results

* `BinaryPhyloTree.exists_cherry`: every binary phylogenetic tree on `n ≥ 3` taxa has a cherry.
* `quartet_isomorphic` (**Lemma 2.1**): `T₁.IsIso T₂ ↔ ∀ Q, ¬ IsIncompatibleQuartet T₁ T₂ Q`.
* `restrictIso_iff_no_incompatible_quartets`: restriction corollary on any nonempty `Y ⊆ X`.
-/

public section

namespace Papers.arxiv_2409_08440

open SimpleGraph

universe u

variable {X : Type u}

/-- Extract four pairwise distinct elements from a set of `ncard = 4`. -/
theorem ncard_eq_four_iff {α : Type u} {s : Set α} :
    s.ncard = 4 ↔
      ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  constructor
  · intro h4
    have hfin : s.Finite := Set.finite_of_ncard_ne_zero (by omega)
    obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : s.ncard ≠ 0)
    have h3 : (s \ {a}).ncard = 3 := by
      have h1 : insert a (s \ {a}) = s := by ext x; simp [ha]
      have h2 := Set.ncard_insert_of_notMem (a := a) (s := s \ {a}) (by simp)
        (hfin.subset fun _ h ↦ h.1)
      rw [h1, h4] at h2
      omega
    obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (s \ {a}).ncard ≠ 0)
    have hba : b ≠ a := hb.2
    have h2 : ((s \ {a}) \ {b}).ncard = 2 := by
      have h1 : insert b ((s \ {a}) \ {b}) = s \ {a} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨⟨hxs, hxa⟩, _⟩)
          · exact hb
          · exact ⟨hxs, hxa⟩
        · rintro ⟨hxs, hxa⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · exact Or.inr ⟨⟨hxs, hxa⟩, hxb⟩
      have h2' := Set.ncard_insert_of_notMem (a := b) (s := (s \ {a}) \ {b}) (by simp)
        (hfin.subset fun _ h ↦ h.1.1)
      rw [h1, h3] at h2'
      omega
    obtain ⟨c, d, hcd, hpair⟩ := Set.ncard_eq_two.mp h2
    have hc : c ∈ (s \ {a}) \ {b} := by rw [hpair]; simp
    have hd : d ∈ (s \ {a}) \ {b} := by rw [hpair]; simp
    refine ⟨a, b, c, d, hba.symm, Ne.symm hc.1.2, Ne.symm hd.1.2, Ne.symm hc.2,
      Ne.symm hd.2, hcd, ?_⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · have hx' : x ∈ (s \ {a}) \ {b} := ⟨⟨hx, hxa⟩, hxb⟩
          rw [hpair] at hx'
          rcases hx' with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ha
      · exact hb.1
      · exact hc.1.1
      · exact hd.1.1
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
      Set.ncard_insert_of_notMem (by simp [hbc, hbd]), Set.ncard_pair hcd]

/-- Two distinct leaves `a, b` form a *cherry* in `T` if they share a common neighbor. -/
def BinaryPhyloTree.IsCherry (T : BinaryPhyloTree X) (a b : X) : Prop :=
  a ≠ b ∧ ∃ u : T.V, T.graph.Adj (T.leaf a) u ∧ T.graph.Adj (T.leaf b) u

/-- Every binary phylogenetic tree on `n ≥ 3` taxa has a cherry. -/
theorem BinaryPhyloTree.exists_cherry (T : BinaryPhyloTree X) (h3 : 3 ≤ Nat.card X) :
    ∃ a b : X, T.IsCherry a b := by
  classical
  have := T.finite_V
  let _ : Fintype T.V := Fintype.ofFinite T.V
  obtain ⟨r⟩ := T.nonempty_X
  let Internals : Finset T.V := Finset.univ.filter (fun v ↦ (T.graph.neighborSet v).ncard = 3)
  have hInt_ne : Internals.Nonempty := by
    have hV := T.card_V_eq
    rw [Nat.card_eq_fintype_card] at hV
    have hL : T.graph.leaves.card = Nat.card X := by
      have himg : T.graph.leaves = (Set.toFinite (Set.range T.leaf)).toFinset := by
        ext v
        simp only [mem_leaves_iff_ncard_eq_one, Set.Finite.mem_toFinset, ← T.mem_range_leaf_iff]
      rw [himg, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← Set.image_univ,
        Set.ncard_image_of_injective _ T.leaf.injective, Set.ncard_univ]
    have hI : 0 < T.graph.internalNodes.card := by
      have := T.graph.card_leaves_add_card_internalNodes; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hI
    exact ⟨u, Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, (T.isTernary.mem_internalNodes_iff_ncard_eq_three).mp hu⟩⟩
  obtain ⟨u, huI, humax⟩ := Internals.exists_max_image (fun v ↦ T.graph.dist (T.leaf r) v) hInt_ne
  have hu3 : (T.graph.neighborSet u).ncard = 3 := (Finset.mem_filter.mp huI).2
  obtain ⟨c₁, c₂, h12, -, -, hc1, hc2, -⟩ :=
    T.isTernary.exists_two_children_of_internal (T.ncard_neighborSet_leaf r) hu3
  have hc1_leaf : (T.graph.neighborSet c₁).ncard = 1 := by
    rcases T.isTernary.ncard_neighborSet c₁ with h1 | h3'
    · exact h1
    · exfalso
      have hle := humax c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h3'⟩)
      have hd := (T.isTree.isChild_iff_adj_and_dist_eq.mp hc1).2
      omega
  have hc2_leaf : (T.graph.neighborSet c₂).ncard = 1 := by
    rcases T.isTernary.ncard_neighborSet c₂ with h1 | h3'
    · exact h1
    · exfalso
      have hle := humax c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, h3'⟩)
      have hd := (T.isTree.isChild_iff_adj_and_dist_eq.mp hc2).2
      omega
  obtain ⟨a, ha⟩ := T.mem_range_leaf_iff.mpr hc1_leaf
  obtain ⟨b, hb⟩ := T.mem_range_leaf_iff.mpr hc2_leaf
  refine ⟨a, b, fun hab ↦ h12 (ha.symm.trans (by rw [hab]; exact hb)), u, ?_, ?_⟩
  · rw [ha]; exact hc1.adj.symm
  · rw [hb]; exact hc2.adj.symm

/-- A leaf `x` with neighbor `u` cannot be the ancestor of any other vertex `z ≠ T.leaf x`
in the tree rooted at `u`. -/
private theorem not_mem_sector_leaf (T : BinaryPhyloTree X) {x : X} {u z : T.V}
    (hxu : T.graph.Adj (T.leaf x) u) (hxz : z ≠ T.leaf x) :
    z ∉ T.isTree.sector u (T.leaf x) := by
  intro hmem
  have h1 : (T.isTree.uniquePath (T.leaf x) z).snd = u := by
    obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp (T.ncard_neighborSet_leaf x)
    have h1' : u ∈ T.graph.neighborSet (T.leaf x) := hxu
    have h2' : (T.isTree.uniquePath (T.leaf x) z).snd ∈ T.graph.neighborSet (T.leaf x) :=
      (T.isTree.uniquePath (T.leaf x) z).adj_snd (Walk.not_nil_of_ne hxz.symm)
    rw [ht, Set.mem_singleton_iff] at h1' h2'
    exact h2'.trans h1'.symm
  have hda := T.isTree.dist_add_dist_eq_of_mem_uniquePath_support
    ((T.isTree.uniquePath (T.leaf x) z).getVert_mem_support 1)
  have hda' := T.isTree.isAncestor_iff_dist_add_dist_eq.mp hmem
  have hget1 : (T.isTree.uniquePath (T.leaf x) z).getVert 1 = u := h1
  rw [hget1, SimpleGraph.dist_comm (u := T.leaf x) (v := u)] at hda
  have hpos := T.isTree.connected.pos_dist_of_ne hxu.ne'
  omega

/-- If `{a, b}` is a cherry in `T₁` and `T₁, T₂` have no incompatible quartets, then `{a, b}` is
also a cherry in `T₂`. -/
private theorem cherry_preserved_of_no_incompatible_quartets (T₁ T₂ : BinaryPhyloTree X)
    (h4 : 4 ≤ Nat.card X) (hno : ∀ Q : Set X, ¬ IsIncompatibleQuartet T₁ T₂ Q)
    {a b : X} (hch : T₁.IsCherry a b) : T₂.IsCherry a b := by
  obtain ⟨hab, u₁, ha1, hb1⟩ := hch
  refine ⟨hab, ?_⟩
  obtain ⟨ua, hua⟩ := Set.nonempty_of_ncard_ne_zero (by rw [T₂.ncard_neighborSet_leaf a]; omega)
  obtain ⟨ub, hub⟩ := Set.nonempty_of_ncard_ne_zero (by rw [T₂.ncard_neighborSet_leaf b]; omega)
  by_cases heq : ua = ub
  · exact ⟨ua, hua, heq ▸ hub⟩
  · exfalso
    have hnot_leaf : ∀ (x : X) (w : T₂.V), T₂.graph.Adj (T₂.leaf x) w →
        (T₂.graph.neighborSet w).ncard = 3 := by
      intro x w hxw
      rcases T₂.isTernary.ncard_neighborSet w with h1 | h3
      · exfalso
        obtain ⟨y, hy⟩ := T₂.mem_range_leaf_iff.mpr h1
        have hdegx : T₂.graph.neighborSet (T₂.leaf x) = {w} := by
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T₂.ncard_neighborSet_leaf x)
          have hmem : w ∈ T₂.graph.neighborSet (T₂.leaf x) := hxw
          rw [hz, Set.mem_singleton_iff] at hmem; rwa [← hmem] at hz
        have hdegw : T₂.graph.neighborSet w = {T₂.leaf x} := by
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h1
          have hmem : T₂.leaf x ∈ T₂.graph.neighborSet w := hxw.symm
          rw [hz, Set.mem_singleton_iff] at hmem; rwa [← hmem] at hz
        have hsub : (Set.univ : Set X) ⊆ {x, y} := by
          intro z _
          by_contra hnot
          have hzx : z ≠ x := fun h ↦ hnot (Or.inl h)
          have hzy : z ≠ y := fun h ↦ hnot (Or.inr h)
          let p := T₂.isTree.uniquePath (T₂.leaf x) (T₂.leaf z)
          have hp1 : p.snd = w := by
            have hmem : p.snd ∈ T₂.graph.neighborSet (T₂.leaf x) :=
              p.adj_snd (Walk.not_nil_of_ne (fun h ↦ hzx (T₂.leaf.injective h.symm)))
            rw [hdegx, Set.mem_singleton_iff] at hmem; exact hmem
          have hp_pos : 0 < p.length := by
            rw [T₂.isTree.uniquePath_length_eq_dist]
            exact T₂.isTree.connected.pos_dist_of_ne (fun h ↦ hzx (T₂.leaf.injective h.symm))
          have hlen2 : 2 ≤ p.length := by
            by_contra hlt
            have hlen1 : p.length = 1 := by omega
            have hget : p.snd = T₂.leaf z := by
              have := Walk.getVert_length p; rw [hlen1] at this; exact this
            exact hzy (T₂.leaf.injective (hget.symm.trans (hp1.trans hy.symm)))
          have hp2 : p.getVert 2 = T₂.leaf x := by
            have h12 : T₂.graph.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
            have hp1' : p.getVert 1 = w := hp1
            rw [hp1'] at h12
            have hmem : p.getVert 2 ∈ T₂.graph.neighborSet w := h12
            rw [hdegw, Set.mem_singleton_iff] at hmem; exact hmem
          have hnd := (T₂.isTree.uniquePath_isPath (T₂.leaf x) (T₂.leaf z)).support_nodup
          have e0 : p.support[0]'(by rw [Walk.length_support]; omega) = T₂.leaf x := by simp [p]
          have e2 : p.support[2]'(by rw [Walk.length_support]; omega) = T₂.leaf x :=
            (Walk.getVert_eq_support_getElem p (by omega)).symm.trans hp2
          have := (List.Nodup.getElem_inj_iff hnd).mp (e0.trans e2.symm); omega
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_univ] at this
        have hle2 : ({x, y} : Set X).ncard ≤ 2 :=
          (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])
        omega
      · exact h3
    have hua3 : (T₂.graph.neighborSet ua).ncard = 3 := hnot_leaf a ua hua
    have hub3 : (T₂.graph.neighborSet ub).ncard = 3 := hnot_leaf b ub hub
    let sa := (T₂.isTree.uniquePath ua ub).snd
    have hsa_adj : T₂.graph.Adj ua sa := (isTree_mem_sector_snd_uniquePath T₂.isTree heq).1
    have hsa_sec : ub ∈ T₂.isTree.sector ua sa := (isTree_mem_sector_snd_uniquePath T₂.isTree heq).2
    let sb := (T₂.isTree.uniquePath ub ua).snd
    have hsb_adj : T₂.graph.Adj ub sb :=
      (isTree_mem_sector_snd_uniquePath T₂.isTree (Ne.symm heq)).1
    have hsb_sec : ua ∈ T₂.isTree.sector ub sb :=
      (isTree_mem_sector_snd_uniquePath T₂.isTree (Ne.symm heq)).2
    obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, ha_x1, ha_x2, ha_x3, hall_a⟩ :=
      T₂.isTernary.exists_three_adj hua3
    have exists_wa : ∃ wa, T₂.graph.Adj ua wa ∧ wa ≠ T₂.leaf a ∧ wa ≠ sa := by
      rcases hall_a (T₂.leaf a) hua.symm with h1 | h1 | h1 <;>
        rcases hall_a sa hsa_adj with h2 | h2 | h2
      · exact ⟨x₂, ha_x2, h1 ▸ hx12.symm, h2 ▸ hx12.symm⟩
      · exact ⟨x₃, ha_x3, h1 ▸ hx13.symm, h2 ▸ hx23.symm⟩
      · exact ⟨x₂, ha_x2, h1 ▸ hx12.symm, h2 ▸ hx23⟩
      · exact ⟨x₃, ha_x3, h1 ▸ hx23.symm, h2 ▸ hx13.symm⟩
      · exact ⟨x₁, ha_x1, h1 ▸ hx12, h2 ▸ hx12⟩
      · exact ⟨x₁, ha_x1, h1 ▸ hx12, h2 ▸ hx13⟩
      · exact ⟨x₂, ha_x2, h1 ▸ hx23, h2 ▸ hx12.symm⟩
      · exact ⟨x₁, ha_x1, h1 ▸ hx13, h2 ▸ hx12⟩
      · exact ⟨x₁, ha_x1, h1 ▸ hx13, h2 ▸ hx13⟩
    obtain ⟨wa, hwa_adj, hwa_a, hwa_sa⟩ := exists_wa
    obtain ⟨y₁, y₂, y₃, hy12, hy13, hy23, hb_y1, hb_y2, hb_y3, hall_b⟩ :=
      T₂.isTernary.exists_three_adj hub3
    have exists_wb : ∃ wb, T₂.graph.Adj ub wb ∧ wb ≠ T₂.leaf b ∧ wb ≠ sb := by
      rcases hall_b (T₂.leaf b) hub.symm with h1 | h1 | h1 <;>
        rcases hall_b sb hsb_adj with h2 | h2 | h2
      · exact ⟨y₂, hb_y2, h1 ▸ hy12.symm, h2 ▸ hy12.symm⟩
      · exact ⟨y₃, hb_y3, h1 ▸ hy13.symm, h2 ▸ hy23.symm⟩
      · exact ⟨y₂, hb_y2, h1 ▸ hy12.symm, h2 ▸ hy23⟩
      · exact ⟨y₃, hb_y3, h1 ▸ hy23.symm, h2 ▸ hy13.symm⟩
      · exact ⟨y₁, hb_y1, h1 ▸ hy12, h2 ▸ hy12⟩
      · exact ⟨y₁, hb_y1, h1 ▸ hy12, h2 ▸ hy13⟩
      · exact ⟨y₂, hb_y2, h1 ▸ hy23, h2 ▸ hy12.symm⟩
      · exact ⟨y₁, hb_y1, h1 ▸ hy13, h2 ▸ hy12⟩
      · exact ⟨y₁, hb_y1, h1 ▸ hy13, h2 ▸ hy13⟩
    obtain ⟨wb, hwb_adj, hwb_b, hwb_sb⟩ := exists_wb
    obtain ⟨c, hc_sec⟩ := T₂.exists_leaf_in_sector (r := ua) hwa_adj.ne'
    obtain ⟨d, hd_sec⟩ := T₂.exists_leaf_in_sector (r := ub) hwb_adj.ne'
    have hdisj_wa_sa : Disjoint (T₂.isTree.sector ua wa) (T₂.isTree.sector ua sa) :=
      T₂.isTree.disjoint_sector_of_isChild_ne ⟨hwa_adj, T₂.isTree.isAncestor_root ua wa⟩
        ⟨hsa_adj, T₂.isTree.isAncestor_root ua sa⟩ hwa_sa
    have ha_not_sa : T₂.leaf a ∉ T₂.isTree.sector ua sa := by
      have hne_as : T₂.leaf a ≠ sa := fun h ↦
        not_mem_sector_leaf T₂ hua (fun h' ↦ by
          have := T₂.ncard_neighborSet_leaf a; rw [← h'] at this; omega) (h ▸ hsa_sec)
      exact Set.disjoint_left.mp
        (T₂.isTree.disjoint_sector_of_isChild_ne ⟨hua.symm, T₂.isTree.isAncestor_root ua _⟩
          ⟨hsa_adj, T₂.isTree.isAncestor_root ua sa⟩ hne_as)
        (T₂.isTree.self_mem_sector ua (T₂.leaf a))
    have hPac_sub : ∀ z ∈ (T₂.isTree.uniquePath (T₂.leaf a) (T₂.leaf c)).support,
        z ∉ T₂.isTree.sector ua sa := by
      intro z hz
      have happ := isTree_uniquePath_append_of_disjoint_sectors T₂.isTree hua.symm hwa_adj
        hwa_a.symm (T₂.isTree.self_mem_sector ua (T₂.leaf a)) hc_sec
      rw [← happ, Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · have hstep : T₂.isTree.uniquePath (T₂.leaf a) ua = Walk.cons hua Walk.nil :=
          (T₂.isTree.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil
            (by simp [hua.ne]))).symm
        rw [hstep] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ha_not_sa
        · rcases List.mem_cons.mp hz' with rfl | hnil
          · intro hmem; exact hsa_adj.ne (T₂.isTree.isAncestor_root_iff.mp hmem).symm
          · exact absurd hnil List.not_mem_nil
      · by_cases hzu : z = ua
        · subst hzu
          intro hmem; exact hsa_adj.ne (T₂.isTree.isAncestor_root_iff.mp hmem).symm
        · exact Set.disjoint_left.mp hdisj_wa_sa
            (isTree_mem_sector_of_mem_uniquePath T₂.isTree hwa_adj hc_sec hz hzu)
    have hsub_sa : ∀ z, z ∉ T₂.isTree.sector ub sb → z ∈ T₂.isTree.sector ua sa := by
      intro z hz
      have hdisj_z : ∀ w ∈ (T₂.isTree.uniquePath ua ub).support,
          w ∈ (T₂.isTree.uniquePath ub z).support → w = ub := by
        intro w hw1 hw2
        by_contra hwub
        rw [← T₂.isTree.uniquePath_reverse ub ua, Walk.support_reverse, List.mem_reverse] at hw1
        have hwsb : w ∈ T₂.isTree.sector ub sb :=
          isTree_mem_sector_of_mem_uniquePath T₂.isTree hsb_adj hsb_sec hw1 hwub
        have h1 := T₂.isTree.uniquePath_append_of_mem_support hw2
        have hsb_mem : sb ∈ (T₂.isTree.uniquePath ub z).support := by
          rw [← h1, Walk.mem_support_append_iff]; exact Or.inl hwsb
        exact hz hsb_mem
      have hpath : ((T₂.isTree.uniquePath ua ub).append (T₂.isTree.uniquePath ub z)).IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        have hp1 := (T₂.isTree.uniquePath_isPath ua ub).support_nodup
        have hp2 := (T₂.isTree.uniquePath_isPath ub z).support_nodup
        refine List.nodup_append.mpr ⟨hp1, hp2.tail, fun x hx1 y hy hxy ↦ ?_⟩
        subst hxy
        have hxub := hdisj_z x hx1 (List.mem_of_mem_tail hy)
        subst hxub
        have hhead : (T₂.isTree.uniquePath x z).support =
            x :: (T₂.isTree.uniquePath x z).support.tail := by
          cases hq : T₂.isTree.uniquePath x z <;> simp
        rw [hhead, List.nodup_cons] at hp2
        exact hp2.1 hy
      have heq' := T₂.isTree.uniquePath_eq_of_isPath hpath
      change sa ∈ (T₂.isTree.uniquePath ua z).support
      rw [← heq', Walk.mem_support_append_iff]
      exact Or.inl hsa_sec
    have hPbd_sub : ∀ z ∈ (T₂.isTree.uniquePath (T₂.leaf b) (T₂.leaf d)).support,
        z ∈ T₂.isTree.sector ua sa := by
      intro z hz
      apply hsub_sa z
      have happ := isTree_uniquePath_append_of_disjoint_sectors T₂.isTree hub.symm hwb_adj
        hwb_b.symm (T₂.isTree.self_mem_sector ub (T₂.leaf b)) hd_sec
      rw [← happ, Walk.mem_support_append_iff] at hz
      have hdisj_wb_sb : Disjoint (T₂.isTree.sector ub wb) (T₂.isTree.sector ub sb) :=
        T₂.isTree.disjoint_sector_of_isChild_ne ⟨hwb_adj, T₂.isTree.isAncestor_root ub wb⟩
          ⟨hsb_adj, T₂.isTree.isAncestor_root ub sb⟩ hwb_sb
      have hb_not_sb : T₂.leaf b ∉ T₂.isTree.sector ub sb := by
        have hne_bs : T₂.leaf b ≠ sb := fun h ↦
          not_mem_sector_leaf T₂ hub (fun h' ↦ by
            have := T₂.ncard_neighborSet_leaf b; rw [← h'] at this; omega) (h ▸ hsb_sec)
        exact Set.disjoint_left.mp
          (T₂.isTree.disjoint_sector_of_isChild_ne ⟨hub.symm, T₂.isTree.isAncestor_root ub _⟩
            ⟨hsb_adj, T₂.isTree.isAncestor_root ub sb⟩ hne_bs)
          (T₂.isTree.self_mem_sector ub (T₂.leaf b))
      rcases hz with hz | hz
      · have hstep : T₂.isTree.uniquePath (T₂.leaf b) ub = Walk.cons hub Walk.nil :=
          (T₂.isTree.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil
            (by simp [hub.ne]))).symm
        rw [hstep] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hb_not_sb
        · rcases List.mem_cons.mp hz' with rfl | hnil
          · intro hmem; exact hsb_adj.ne (T₂.isTree.isAncestor_root_iff.mp hmem).symm
          · exact absurd hnil List.not_mem_nil
      · by_cases hzu : z = ub
        · subst hzu
          intro hmem; exact hsb_adj.ne (T₂.isTree.isAncestor_root_iff.mp hmem).symm
        · exact Set.disjoint_left.mp hdisj_wb_sb
            (isTree_mem_sector_of_mem_uniquePath T₂.isTree hwb_adj hd_sec hz hzu)
    have hac : a ≠ c := by
      intro h; subst h
      have hdisj := T₂.isTree.disjoint_sector_of_isChild_ne
        ⟨hua.symm, T₂.isTree.isAncestor_root ua _⟩
        ⟨hwa_adj, T₂.isTree.isAncestor_root ua wa⟩ hwa_a.symm
      exact Set.disjoint_left.mp hdisj (T₂.isTree.self_mem_sector ua (T₂.leaf a)) hc_sec
    have hbd : b ≠ d := by
      intro h; subst h
      have hdisj := T₂.isTree.disjoint_sector_of_isChild_ne
        ⟨hub.symm, T₂.isTree.isAncestor_root ub _⟩
        ⟨hwb_adj, T₂.isTree.isAncestor_root ub wb⟩ hwb_b.symm
      exact Set.disjoint_left.mp hdisj (T₂.isTree.self_mem_sector ub (T₂.leaf b)) hd_sec
    have hdisj2 : PathsDisjoint T₂ a c b d := by
      rw [pathsDisjoint_iff, Set.disjoint_left]
      intro z hz1 hz2
      rw [T₂.isTree.mem_verts_pathSubgraph_iff] at hz1 hz2
      exact hPac_sub z hz1 (hPbd_sub z hz2)
    have hdisj2' := (pathsDisjoint_iff T₂ a c b d).mp hdisj2
    have had : a ≠ d := fun h ↦ Set.disjoint_left.mp hdisj2'
      (T₂.isTree.left_mem_verts_pathSubgraph _ _)
      (by rw [h]; exact T₂.isTree.right_mem_verts_pathSubgraph _ _)
    have hbc : b ≠ c := fun h ↦ Set.disjoint_left.mp hdisj2'
      (by rw [← h]; exact T₂.isTree.right_mem_verts_pathSubgraph _ _)
      (T₂.isTree.left_mem_verts_pathSubgraph _ _)
    have hcd : c ≠ d := fun h ↦ Set.disjoint_left.mp hdisj2'
      (T₂.isTree.right_mem_verts_pathSubgraph _ _)
      (by rw [h]; exact T₂.isTree.right_mem_verts_pathSubgraph _ _)
    have hsp2 : T₂.HasQuartetSplit a c b d :=
      (T₂.hasQuartetSplit_iff_pathsDisjoint hac hab had hbc.symm hcd hbd).mpr hdisj2
    have hdisj1 : PathsDisjoint T₁ a b c d := by
      have hp1 : T₁.isTree.uniquePath (T₁.leaf a) (T₁.leaf b) =
          Walk.cons ha1 (Walk.cons hb1.symm Walk.nil) := by
        apply (T₁.isTree.uniquePath_eq_of_isPath _).symm
        refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hb1.ne'])) ?_
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h1 | h2)
        · exact ha1.ne h1
        · exact hab (T₁.leaf.injective h2)
      have hu1_3 : (T₁.graph.neighborSet u₁).ncard = 3 := by
        have := T₁.finite_V
        rcases T₁.isTernary.ncard_neighborSet u₁ with h1 | h3
        · exfalso
          have hsub : ({T₁.leaf a, T₁.leaf b} : Set T₁.V) ⊆ T₁.graph.neighborSet u₁ := by
            intro z hz; rcases hz with rfl | rfl <;> [exact ha1.symm; exact hb1.symm]
          have := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_pair (fun h ↦ hab (T₁.leaf.injective h))] at this; omega
        · exact h3
      obtain ⟨z₁, z₂, z₃, hz12, hz13, hz23, hu_z1, hu_z2, hu_z3, hall1⟩ :=
        T₁.isTernary.exists_three_adj hu1_3
      have hthird : ∃ w₃, T₁.graph.Adj u₁ w₃ ∧
          ∀ w, T₁.graph.Adj u₁ w → w = T₁.leaf a ∨ w = T₁.leaf b ∨ w = w₃ := by
        rcases hall1 (T₁.leaf a) ha1.symm with h1 | h1 | h1 <;>
          rcases hall1 (T₁.leaf b) hb1.symm with h2 | h2 | h2
        · exact (hab (T₁.leaf.injective (h1.trans h2.symm))).elim
        · exact ⟨z₃, hu_z3, fun w hw ↦ by
            rcases hall1 w hw with rfl | rfl | rfl
            · exact Or.inl h1.symm
            · exact Or.inr (Or.inl h2.symm)
            · exact Or.inr (Or.inr rfl)⟩
        · exact ⟨z₂, hu_z2, fun w hw ↦ by
            rcases hall1 w hw with rfl | rfl | rfl
            · exact Or.inl h1.symm
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl h2.symm)⟩
        · exact ⟨z₃, hu_z3, fun w hw ↦ by
            rcases hall1 w hw with rfl | rfl | rfl
            · exact Or.inr (Or.inl h2.symm)
            · exact Or.inl h1.symm
            · exact Or.inr (Or.inr rfl)⟩
        · exact (hab (T₁.leaf.injective (h1.trans h2.symm))).elim
        · exact ⟨z₁, hu_z1, fun w hw ↦ by
            rcases hall1 w hw with rfl | rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl h1.symm
            · exact Or.inr (Or.inl h2.symm)⟩
        · exact ⟨z₂, hu_z2, fun w hw ↦ by
            rcases hall1 w hw with rfl | rfl | rfl
            · exact Or.inr (Or.inl h2.symm)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl h1.symm⟩
        · exact ⟨z₁, hu_z1, fun w hw ↦ by
            rcases hall1 w hw with rfl | rfl | rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl h2.symm)
            · exact Or.inl h1.symm⟩
        · exact (hab (T₁.leaf.injective (h1.trans h2.symm))).elim
      obtain ⟨w₃, hw3_adj, hw3_all⟩ := hthird
      have hmem_w3 : ∀ x : X, x ≠ a → x ≠ b → T₁.leaf x ∈ T₁.isTree.sector u₁ w₃ := by
        intro x hxa hxb
        have hne : u₁ ≠ T₁.leaf x := fun h ↦ by
          have := T₁.ncard_neighborSet_leaf x; rw [← h] at this; omega
        obtain ⟨hadj, hsec⟩ := isTree_mem_sector_snd_uniquePath T₁.isTree hne
        rcases hw3_all _ hadj with hs | hs | hs
        · exact (not_mem_sector_leaf T₁ ha1 (fun e ↦ hxa (T₁.leaf.injective e)) (hs ▸ hsec)).elim
        · exact (not_mem_sector_leaf T₁ hb1 (fun e ↦ hxb (T₁.leaf.injective e)) (hs ▸ hsec)).elim
        · rwa [← hs]
      have hc_w3 := hmem_w3 c hac.symm hbc.symm
      have hd_w3 := hmem_w3 d had.symm hbd.symm
      rw [pathsDisjoint_iff, Set.disjoint_left]
      intro z hz1 hz2
      rw [T₁.isTree.mem_verts_pathSubgraph_iff] at hz1 hz2
      have hz_w3 : z ∈ T₁.isTree.sector u₁ w₃ := by
        have hsub : (T₁.isTree.pathSubgraph (T₁.leaf c) (T₁.leaf d)).verts ⊆
            (T₁.isTree.pathSubgraph (T₁.leaf c) w₃).verts ∪
            (T₁.isTree.pathSubgraph w₃ (T₁.leaf d)).verts :=
          T₁.isTree.verts_pathSubgraph_subset_union (T₁.leaf c) w₃ (T₁.leaf d)
        rcases hsub ((T₁.isTree.mem_verts_pathSubgraph_iff).mpr hz2) with hzc | hzd
        · rw [T₁.isTree.mem_verts_pathSubgraph_iff, ← T₁.isTree.uniquePath_reverse w₃ (T₁.leaf c),
            Walk.support_reverse, List.mem_reverse] at hzc
          have h1 := T₁.isTree.uniquePath_append_of_mem_support hc_w3
          have hzd1 := T₁.isTree.dist_add_dist_eq_of_mem_uniquePath_support hzc
          have hzd2 := T₁.isTree.isAncestor_iff_dist_add_dist_eq.mp hc_w3
          have hzm : z ∈ (T₁.isTree.uniquePath u₁ (T₁.leaf c)).support := by
            rw [← h1, Walk.mem_support_append_iff]; exact Or.inr hzc
          have hzd3 := T₁.isTree.dist_add_dist_eq_of_mem_uniquePath_support hzm
          exact T₁.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        · rw [T₁.isTree.mem_verts_pathSubgraph_iff] at hzd
          have h1 := T₁.isTree.uniquePath_append_of_mem_support hd_w3
          have hzd1 := T₁.isTree.dist_add_dist_eq_of_mem_uniquePath_support hzd
          have hzd2 := T₁.isTree.isAncestor_iff_dist_add_dist_eq.mp hd_w3
          have hzm : z ∈ (T₁.isTree.uniquePath u₁ (T₁.leaf d)).support := by
            rw [← h1, Walk.mem_support_append_iff]; exact Or.inr hzd
          have hzd3 := T₁.isTree.dist_add_dist_eq_of_mem_uniquePath_support hzm
          exact T₁.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      rw [hp1, Walk.support_cons, Walk.support_cons, Walk.support_nil] at hz1
      rcases List.mem_cons.mp hz1 with rfl | hz1'
      · have hne_aw : T₁.leaf a ≠ w₃ := fun h ↦
          not_mem_sector_leaf T₁ ha1 (fun e ↦ hac (T₁.leaf.injective e.symm)) (h ▸ hc_w3)
        exact Set.disjoint_left.mp
          (T₁.isTree.disjoint_sector_of_isChild_ne ⟨ha1.symm, T₁.isTree.isAncestor_root u₁ _⟩
            ⟨hw3_adj, T₁.isTree.isAncestor_root u₁ w₃⟩ hne_aw)
          (T₁.isTree.self_mem_sector u₁ (T₁.leaf a)) hz_w3
      · rcases List.mem_cons.mp hz1' with rfl | hz1''
        · exact hw3_adj.ne (T₁.isTree.isAncestor_root_iff.mp hz_w3).symm
        · rcases List.mem_cons.mp hz1'' with rfl | hnil
          · have hne_bw : T₁.leaf b ≠ w₃ := fun h ↦
              not_mem_sector_leaf T₁ hb1 (fun e ↦ hbc (T₁.leaf.injective e.symm)) (h ▸ hc_w3)
            exact Set.disjoint_left.mp
              (T₁.isTree.disjoint_sector_of_isChild_ne ⟨hb1.symm, T₁.isTree.isAncestor_root u₁ _⟩
                ⟨hw3_adj, T₁.isTree.isAncestor_root u₁ w₃⟩ hne_bw)
              (T₁.isTree.self_mem_sector u₁ (T₁.leaf b)) hz_w3
          · exact absurd hnil List.not_mem_nil
    have hsp1 : T₁.HasQuartetSplit a b c d :=
      (T₁.hasQuartetSplit_iff_pathsDisjoint hab hac had hbc hbd hcd).mpr hdisj1
    apply hno {a, b, c, d}
    rw [isIncompatibleQuartet_iff]
    refine ⟨?_, fun hiso ↦ ?_⟩
    · rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
        Set.ncard_insert_of_notMem (by simp [hbc, hbd]), Set.ncard_pair hcd]
    · have h2eq := ((T₁.restrictIso_quartet_iff T₂ hab hac had hbc hbd hcd).mp hiso).2.1
      exact (T₁.not_hasQuartetSplit_swap hsp1).1 (h2eq.mpr hsp2)

/-- Pruning one leaf `b` of a cherry `{a, b}` in `T₁` and `T₂` allows extending any isomorphism
between `T₁|_{X \ {b}}` and `T₂|_{X \ {b}}` to an isomorphism `T₁ ≅ T₂`. -/
private theorem cherry_prune_extend_iso (T₁ T₂ : BinaryPhyloTree X)
    {a b : X} (hch1 : T₁.IsCherry a b) (hch2 : T₂.IsCherry a b)
    (hY : ({x : X | x ≠ b} : Set X).Nontrivial)
    (hiso' : (T₁.restrictPhylo {x : X | x ≠ b} hY).IsIso (T₂.restrictPhylo {x : X | x ≠ b} hY)) :
    T₁.IsIso T₂ := by
  classical
  let Y : Set X := {x : X | x ≠ b}
  obtain ⟨hab, u₁, ha1, hb1⟩ := hch1
  obtain ⟨-, u₂, ha2, hb2⟩ := hch2
  have hprune (T : BinaryPhyloTree X) (u : T.V)
      (ha : T.graph.Adj (T.leaf a) u) (hb : T.graph.Adj (T.leaf b) u) :
      ∃ w : T.V, T.graph.Adj u w ∧ w ≠ T.leaf a ∧ w ≠ T.leaf b ∧ w ≠ u ∧
        (∀ z : T.V, T.graph.Adj u z ↔ z = T.leaf a ∨ z = T.leaf b ∨ z = w) ∧
        (T.subtree Y).verts = {z : T.V | z ≠ T.leaf b} ∧
        (∀ z : (T.subtree Y).verts, ((T.subtree Y).coe.neighborSet z).ncard = 2 ↔ z.1 = u) ∧
        (∀ x y : (T.restrictPhylo Y hY).V,
          (T.restrictPhylo Y hY).graph.Adj x y ↔
            (x.1.1 = T.leaf a ∧ y.1.1 = w) ∨ (x.1.1 = w ∧ y.1.1 = T.leaf a) ∨
            T.graph.Adj x.1.1 y.1.1) := by
    have := T.finite_V
    have hu3 : (T.graph.neighborSet u).ncard = 3 := by
      rcases T.isTernary.ncard_neighborSet u with h1 | h3
      · exfalso
        have hsub : ({T.leaf a, T.leaf b} : Set T.V) ⊆ T.graph.neighborSet u := by
          intro z hz; rcases hz with rfl | rfl <;> [exact ha.symm; exact hb.symm]
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair (fun h ↦ hab (T.leaf.injective h))] at this; omega
      · exact h3
    obtain ⟨z₁, z₂, z₃, hz12, hz13, hz23, hu1, hu2, hu3', hall⟩ :=
      T.isTernary.exists_three_adj hu3
    have hthird : ∃ w, T.graph.Adj u w ∧ w ≠ T.leaf a ∧ w ≠ T.leaf b ∧
        ∀ z, T.graph.Adj u z ↔ z = T.leaf a ∨ z = T.leaf b ∨ z = w := by
      rcases hall (T.leaf a) ha.symm with h1 | h1 | h1 <;>
        rcases hall (T.leaf b) hb.symm with h2 | h2 | h2
      · exact (hab (T.leaf.injective (h1.trans h2.symm))).elim
      · exact ⟨z₃, hu3', h1 ▸ hz13.symm, h2 ▸ hz23.symm, fun z ↦
          ⟨fun hz ↦ by rcases hall z hz with rfl | rfl | rfl <;> [exact Or.inl h1.symm;
            exact Or.inr (Or.inl h2.symm); exact Or.inr (Or.inr rfl)],
           by rintro (rfl | rfl | rfl) <;> [exact ha.symm; exact hb.symm; exact hu3']⟩⟩
      · exact ⟨z₂, hu2, h1 ▸ hz12.symm, h2 ▸ hz23, fun z ↦
          ⟨fun hz ↦ by rcases hall z hz with rfl | rfl | rfl <;> [exact Or.inl h1.symm;
            exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl h2.symm)],
           by rintro (rfl | rfl | rfl) <;> [exact ha.symm; exact hb.symm; exact hu2]⟩⟩
      · exact ⟨z₃, hu3', h1 ▸ hz23.symm, h2 ▸ hz13.symm, fun z ↦
          ⟨fun hz ↦ by rcases hall z hz with rfl | rfl | rfl <;> [exact Or.inr (Or.inl h2.symm);
            exact Or.inl h1.symm; exact Or.inr (Or.inr rfl)],
           by rintro (rfl | rfl | rfl) <;> [exact ha.symm; exact hb.symm; exact hu3']⟩⟩
      · exact (hab (T.leaf.injective (h1.trans h2.symm))).elim
      · exact ⟨z₁, hu1, h1 ▸ hz12, h2 ▸ hz13, fun z ↦
          ⟨fun hz ↦ by rcases hall z hz with rfl | rfl | rfl <;> [exact Or.inr (Or.inr rfl);
            exact Or.inl h1.symm; exact Or.inr (Or.inl h2.symm)],
           by rintro (rfl | rfl | rfl) <;> [exact ha.symm; exact hb.symm; exact hu1]⟩⟩
      · exact ⟨z₂, hu2, h1 ▸ hz23, h2 ▸ hz12.symm, fun z ↦
          ⟨fun hz ↦ by rcases hall z hz with rfl | rfl | rfl <;> [exact Or.inr (Or.inl h2.symm);
            exact Or.inr (Or.inr rfl); exact Or.inl h1.symm],
           by rintro (rfl | rfl | rfl) <;> [exact ha.symm; exact hb.symm; exact hu2]⟩⟩
      · exact ⟨z₁, hu1, h1 ▸ hz13, h2 ▸ hz12, fun z ↦
          ⟨fun hz ↦ by rcases hall z hz with rfl | rfl | rfl <;> [exact Or.inr (Or.inr rfl);
            exact Or.inr (Or.inl h2.symm); exact Or.inl h1.symm],
           by rintro (rfl | rfl | rfl) <;> [exact ha.symm; exact hb.symm; exact hu1]⟩⟩
      · exact (hab (T.leaf.injective (h1.trans h2.symm))).elim
    obtain ⟨w, huw, hwa, hwb, hall_u⟩ := hthird
    have hverts : (T.subtree Y).verts = {z : T.V | z ≠ T.leaf b} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hz hzb
        subst hzb
        obtain ⟨x, hx, y, hy, hmem⟩ := (T.mem_subtree_verts_iff hY.nonempty).mp hz
        obtain ⟨k, hkl, hkv⟩ := List.getElem_of_mem hmem
        let p := T.isTree.uniquePath (T.leaf x) (T.leaf y)
        have hkp : k < p.length + 1 := by simpa [Walk.length_support] using hkl
        have hkv' : p.getVert k = T.leaf b := by
          rw [← Walk.getVert_eq_support_getElem p (by omega)] at hkv; exact hkv
        have hk0 : 0 < k := by
          by_contra h0; have hk_eq : k = 0 := by omega
          rw [hk_eq, Walk.getVert_zero] at hkv'; exact hx (T.leaf.injective hkv')
        have hkl' : k < p.length := by
          by_contra hge; have hk_eq : k = p.length := by omega
          rw [hk_eq, Walk.getVert_length] at hkv'; exact hy (T.leaf.injective hkv')
        have haL : T.graph.Adj (T.leaf b) (p.getVert (k - 1)) := by
          rw [← hkv']; have := p.adj_getVert_succ (i := k - 1) (by omega)
          rw [show k - 1 + 1 = k by omega] at this; exact this.symm
        have haR : T.graph.Adj (T.leaf b) (p.getVert (k + 1)) := by
          rw [← hkv']; exact p.adj_getVert_succ hkl'
        have hneLR : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
          intro heq
          have hnd := (T.isTree.uniquePath_isPath (T.leaf x) (T.leaf y)).support_nodup
          have e1 : p.support[k - 1]'(by rw [Walk.length_support]; omega) = p.getVert (k - 1) :=
            (Walk.getVert_eq_support_getElem p (by omega)).symm
          have e2 : p.support[k + 1]'(by rw [Walk.length_support]; omega) = p.getVert (k + 1) :=
            (Walk.getVert_eq_support_getElem p (by omega)).symm
          have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans (heq.trans e2.symm)); omega
        have hsub : ({p.getVert (k - 1), p.getVert (k + 1)} : Set T.V) ⊆
            T.graph.neighborSet (T.leaf b) := by
          intro t ht; rcases ht with rfl | rfl <;> assumption
        have := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair hneLR, T.ncard_neighborSet_leaf b] at this; omega
      · intro hzb
        rcases T.isTernary.ncard_neighborSet z with h1 | h3
        · obtain ⟨x, rfl⟩ := T.mem_range_leaf_iff.mpr h1
          exact T.leaf_mem_subtree_verts (fun hxb ↦ hzb (congrArg T.leaf hxb))
        · obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, hz1, hz2, hz3, -⟩ :=
            T.isTernary.exists_three_adj h3
          obtain ⟨x₁, hx₁⟩ := T.exists_leaf_in_sector (r := z) hz1.ne'
          obtain ⟨x₂, hx₂⟩ := T.exists_leaf_in_sector (r := z) hz2.ne'
          obtain ⟨x₃, hx₃⟩ := T.exists_leaf_in_sector (r := z) hz3.ne'
          have hdisj12 := T.isTree.disjoint_sector_of_isChild_ne
            ⟨hz1, T.isTree.isAncestor_root z v₁⟩ ⟨hz2, T.isTree.isAncestor_root z v₂⟩ hv12
          have hdisj13 := T.isTree.disjoint_sector_of_isChild_ne
            ⟨hz1, T.isTree.isAncestor_root z v₁⟩ ⟨hz3, T.isTree.isAncestor_root z v₃⟩ hv13
          have hdisj23 := T.isTree.disjoint_sector_of_isChild_ne
            ⟨hz2, T.isTree.isAncestor_root z v₂⟩ ⟨hz3, T.isTree.isAncestor_root z v₃⟩ hv23
          have hne12 : x₁ ≠ x₂ := fun h ↦ Set.disjoint_left.mp hdisj12 hx₁ (h ▸ hx₂)
          have hne13 : x₁ ≠ x₃ := fun h ↦ Set.disjoint_left.mp hdisj13 hx₁ (h ▸ hx₃)
          have hne23 : x₂ ≠ x₃ := fun h ↦ Set.disjoint_left.mp hdisj23 hx₂ (h ▸ hx₃)
          by_cases h1b : x₁ = b
          · exact (T.mem_subtree_verts_iff hY.nonempty).mpr
              ⟨x₂, fun h ↦ hne12 (h1b.trans h.symm), x₃, fun h ↦ hne13 (h1b.trans h.symm),
                isTree_mem_uniquePath_of_disjoint_sectors T.isTree hz2 hz3 hv23 hx₂ hx₃⟩
          · by_cases h2b : x₂ = b
            · exact (T.mem_subtree_verts_iff hY.nonempty).mpr
                ⟨x₁, h1b, x₃, fun h ↦ hne23 (h2b.trans h.symm),
                  isTree_mem_uniquePath_of_disjoint_sectors T.isTree hz1 hz3 hv13 hx₁ hx₃⟩
            · exact (T.mem_subtree_verts_iff hY.nonempty).mpr
                ⟨x₁, h1b, x₂, h2b,
                  isTree_mem_uniquePath_of_disjoint_sectors T.isTree hz1 hz2 hv12 hx₁ hx₂⟩
    have hdeg2 : ∀ z : (T.subtree Y).verts,
        ((T.subtree Y).coe.neighborSet z).ncard = 2 ↔ z.1 = u := by
      intro z
      by_cases hzu : z.1 = u
      · simp only [hzu, iff_true]
        have himg : Subtype.val '' (T.subtree Y).coe.neighborSet z = {T.leaf a, w} := by
          ext t
          simp only [Set.mem_image, mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨t', ht', rfl⟩
            have hadj : T.graph.Adj u t'.1 := hzu ▸ (T.subtree Y).adj_sub ht'
            have hne_b : t'.1 ≠ T.leaf b := (Set.ext_iff.mp hverts t'.1).mp t'.2
            rcases (hall_u t'.1).mp hadj with h | h | h
            · exact Or.inl h
            · exact (hne_b h).elim
            · exact Or.inr h
          · rintro (rfl | htw)
            · have hm : T.leaf a ∈ (T.subtree Y).verts := by
                rw [hverts]; exact fun h ↦ hab (T.leaf.injective h)
              exact ⟨⟨T.leaf a, hm⟩,
                (T.subtree_adj_iff hY.nonempty).mpr ⟨z.2, hm, hzu.symm ▸ ha.symm⟩, rfl⟩
            · rw [htw]
              have hm : w ∈ (T.subtree Y).verts := by rw [hverts]; exact hwb
              exact ⟨⟨w, hm⟩,
                (T.subtree_adj_iff hY.nonempty).mpr ⟨z.2, hm, hzu.symm ▸ huw⟩, rfl⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_pair hwa.symm]
      · simp only [hzu, iff_false]
        have hnot_b : ¬ T.graph.Adj z.1 (T.leaf b) := by
          intro hzb
          obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp (T.ncard_neighborSet_leaf b)
          have h1' : u ∈ T.graph.neighborSet (T.leaf b) := hb
          have h2' : z.1 ∈ T.graph.neighborSet (T.leaf b) := hzb.symm
          rw [ht, Set.mem_singleton_iff] at h1' h2'
          exact hzu (h2'.trans h1'.symm)
        have himg : Subtype.val '' (T.subtree Y).coe.neighborSet z = T.graph.neighborSet z.1 := by
          ext t
          simp only [Set.mem_image, mem_neighborSet]
          constructor
          · rintro ⟨t', ht', rfl⟩; exact (T.subtree Y).adj_sub ht'
          · intro hzt
            have htb : t ≠ T.leaf b := fun h ↦ hnot_b (h ▸ hzt)
            have hm : t ∈ (T.subtree Y).verts := by rw [hverts]; exact htb
            exact ⟨⟨t, hm⟩, (T.subtree_adj_iff hY.nonempty).mpr ⟨z.2, hm, hzt⟩, rfl⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
        rcases T.isTernary.ncard_neighborSet z.1 with h1 | h3 <;> omega
    have hadj_R : ∀ x y : (T.restrictPhylo Y hY).V,
        (T.restrictPhylo Y hY).graph.Adj x y ↔
          (x.1.1 = T.leaf a ∧ y.1.1 = w) ∨ (x.1.1 = w ∧ y.1.1 = T.leaf a) ∨
          T.graph.Adj x.1.1 y.1.1 := by
      intro x y
      change (T.restrict Y).Adj x y ↔ _
      rw [T.restrict_eq_suppressDegTwo Y]
      have hsup : (suppressDegTwo (T.subtree Y).coe).Adj x y ↔
          x ≠ y ∧ ∃ p : (T.subtree Y).coe.Walk x.1 y.1, p.IsPath ∧
            ∀ w ∈ p.support, w ≠ x.1 → w ≠ y.1 →
              ((T.subtree Y).coe.neighborSet w).ncard = 2 :=
        @suppressDegTwo_adj _ (T.subtree Y).coe x y
      rw [hsup]
      constructor
      · rintro ⟨hne, p, hp, hdeg⟩
        generalize hx' : x.1 = x' at p hp hdeg
        generalize hy' : y.1 = y' at p hp hdeg
        have hx1 : x'.1 = x.1.1 := congrArg Subtype.val hx'.symm
        have hy1 : y'.1 = y.1.1 := congrArg Subtype.val hy'.symm
        cases p with
        | nil => exact (hne (Subtype.ext (hx'.trans hy'.symm))).elim
        | @cons _ m _ hxm rest =>
          cases rest with
          | nil =>
            right; right
            exact (T.subtree Y).adj_sub hxm
          | @cons _ m₂ _ hmm2 rest' =>
            have hm_u : m.1 = u := (hdeg2 m).mp (hdeg m (by simp) hxm.ne' (by
              intro hmy
              have hnd := hp.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.2.1 (hmy ▸ Walk.end_mem_support rest')))
            cases rest' with
            | nil =>
              have hxm' : T.graph.Adj u x.1.1 := by
                have := (T.subtree Y).adj_sub hxm
                rw [← hx', hm_u] at this; exact this.symm
              have hmy' : T.graph.Adj u y.1.1 := by
                have := (T.subtree Y).adj_sub hmm2
                rw [← hy', hm_u] at this; exact this
              have hx_ne_b : x.1.1 ≠ T.leaf b := (Set.ext_iff.mp hverts x.1.1).mp x.1.2
              have hy_ne_b : y.1.1 ≠ T.leaf b := (Set.ext_iff.mp hverts y.1.1).mp y.1.2
              have hxy_ne : x.1.1 ≠ y.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
              rcases (hall_u x.1.1).mp hxm' with h1 | h1 | h1 <;>
                rcases (hall_u y.1.1).mp hmy' with h2 | h2 | h2
              · exact (hxy_ne (h1.trans h2.symm)).elim
              · exact (hy_ne_b h2).elim
              · exact Or.inl ⟨hx1.trans h1, hy1.trans h2⟩
              · exact (hx_ne_b h1).elim
              · exact (hx_ne_b h1).elim
              · exact (hx_ne_b h1).elim
              · exact Or.inr (Or.inl ⟨hx1.trans h1, hy1.trans h2⟩)
              · exact (hy_ne_b h2).elim
              · exact (hxy_ne (h1.trans h2.symm)).elim
            | @cons _ m₃ _ hm23 rest'' =>
              exfalso
              have hm2_u : m₂.1 = u := (hdeg2 m₂).mp (hdeg m₂ (by simp)
                (by
                  intro heq
                  have hnd := hp.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  exact hnd.1 (Or.inr (Or.inl heq.symm)))
                (by
                  intro heq
                  have hnd := hp.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  exact hnd.2.2.1 (heq ▸ Walk.end_mem_support rest'')))
              exact hmm2.ne (Subtype.ext (hm_u.trans hm2_u.symm))
      · rintro (⟨hxa, hyw⟩ | ⟨hxw, hya⟩ | hxy)
        · have hne : x ≠ y := fun h ↦
            hwa (hyw.symm.trans ((congrArg (fun z ↦ z.1.1) h).symm.trans hxa))
          have hu_mem : u ∈ (T.subtree Y).verts := by rw [hverts]; exact hb.ne'
          have h1 : (T.subtree Y).coe.Adj x.1 ⟨u, hu_mem⟩ :=
            (T.subtree_adj_iff hY.nonempty).mpr ⟨x.1.2, hu_mem, hxa.symm ▸ ha⟩
          have h2 : (T.subtree Y).coe.Adj ⟨u, hu_mem⟩ y.1 :=
            (T.subtree_adj_iff hY.nonempty).mpr ⟨hu_mem, y.1.2, hyw.symm ▸ huw⟩
          refine ⟨hne, Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, ?_⟩
          · refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2.ne])) ?_
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false]
            rintro (e1 | e2)
            · exact h1.ne e1
            · exact hne (Subtype.ext e2)
          · intro z hz hzx hzy
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact (hzx rfl).elim
            · exact (hdeg2 ⟨u, hu_mem⟩).mpr rfl
            · exact (hzy rfl).elim
        · have hne : x ≠ y := fun h ↦
            hwa (hxw.symm.trans ((congrArg (fun z ↦ z.1.1) h).trans hya))
          have hu_mem : u ∈ (T.subtree Y).verts := by rw [hverts]; exact hb.ne'
          have h1 : (T.subtree Y).coe.Adj x.1 ⟨u, hu_mem⟩ :=
            (T.subtree_adj_iff hY.nonempty).mpr ⟨x.1.2, hu_mem, hxw.symm ▸ huw.symm⟩
          have h2 : (T.subtree Y).coe.Adj ⟨u, hu_mem⟩ y.1 :=
            (T.subtree_adj_iff hY.nonempty).mpr ⟨hu_mem, y.1.2, hya.symm ▸ ha.symm⟩
          refine ⟨hne, Walk.cons h1 (Walk.cons h2 Walk.nil), ?_, ?_⟩
          · refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2.ne])) ?_
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false]
            rintro (e1 | e2)
            · exact h1.ne e1
            · exact hne (Subtype.ext e2)
          · intro z hz hzx hzy
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact (hzx rfl).elim
            · exact (hdeg2 ⟨u, hu_mem⟩).mpr rfl
            · exact (hzy rfl).elim
        · have hne : x.1 ≠ y.1 := fun h ↦ hxy.ne (congrArg Subtype.val h)
          have h1 : (T.subtree Y).coe.Adj x.1 y.1 :=
            (T.subtree_adj_iff hY.nonempty).mpr ⟨x.1.2, y.1.2, hxy⟩
          refine ⟨fun h ↦ hne (congrArg Subtype.val h), Walk.cons h1 Walk.nil,
            Walk.IsPath.cons Walk.IsPath.nil (by simp [hne]), ?_⟩
          intro z hz hzx hzy
          rw [Walk.support_cons, Walk.support_nil] at hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact (hzx rfl).elim
          · rcases List.mem_cons.mp hz' with rfl | hnil
            · exact (hzy rfl).elim
            · exact absurd hnil List.not_mem_nil
    exact ⟨w, huw, hwa, hwb, huw.ne', hall_u, hverts, hdeg2, hadj_R⟩
  obtain ⟨w₁, huw1, hwa1, hwb1, hwu1, hall1, hv1, hd1, hadj1⟩ := hprune T₁ u₁ ha1 hb1
  obtain ⟨w₂, huw2, hwa2, hwb2, hwu2, hall2, hv2, hd2, hadj2⟩ := hprune T₂ u₂ ha2 hb2
  obtain ⟨φ', hφ'⟩ := BinaryPhyloTree.isIso_iff.mp hiso'
  let toR1 (v : T₁.V) (hbv : v ≠ T₁.leaf b) (huv : v ≠ u₁) : (T₁.restrictPhylo Y hY).V :=
    ⟨⟨v, by rw [hv1]; exact hbv⟩, fun h ↦ huv ((hd1 _).mp h)⟩
  let toR2 (v : T₂.V) (hbv : v ≠ T₂.leaf b) (huv : v ≠ u₂) : (T₂.restrictPhylo Y hY).V :=
    ⟨⟨v, by rw [hv2]; exact hbv⟩, fun h ↦ huv ((hd2 _).mp h)⟩
  have hφ'a : φ' (toR1 (T₁.leaf a) (fun h ↦ hab (T₁.leaf.injective h)) ha1.ne) =
      toR2 (T₂.leaf a) (fun h ↦ hab (T₂.leaf.injective h)) ha2.ne := by
    have h1 : toR1 (T₁.leaf a) (fun h ↦ hab (T₁.leaf.injective h)) ha1.ne =
        (T₁.restrictPhylo Y hY).leaf ⟨a, hab⟩ :=
      Subtype.ext (Subtype.ext (BinaryPhyloTree.restrictLeaf_val T₁ Y a hab).symm)
    have h2 : toR2 (T₂.leaf a) (fun h ↦ hab (T₂.leaf.injective h)) ha2.ne =
        (T₂.restrictPhylo Y hY).leaf ⟨a, hab⟩ :=
      Subtype.ext (Subtype.ext (BinaryPhyloTree.restrictLeaf_val T₂ Y a hab).symm)
    rw [h1, h2]
    exact hφ' ⟨a, hab⟩
  have hφ'w : (φ' (toR1 w₁ hwb1 hwu1)).1.1 = w₂ := by
    have hadj_aw1 : (T₁.restrictPhylo Y hY).graph.Adj
        (toR1 (T₁.leaf a) (fun h ↦ hab (T₁.leaf.injective h)) ha1.ne) (toR1 w₁ hwb1 hwu1) :=
      (hadj1 _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    have hadj_aw2 : (T₂.restrictPhylo Y hY).graph.Adj
        (toR2 (T₂.leaf a) (fun h ↦ hab (T₂.leaf.injective h)) ha2.ne)
        (φ' (toR1 w₁ hwb1 hwu1)) := by
      rw [← hφ'a]; exact φ'.map_rel_iff.mpr hadj_aw1
    rcases (hadj2 _ _).mp hadj_aw2 with ⟨-, hw⟩ | ⟨h1, -⟩ | hraw
    · exact hw
    · exact (hwa2 h1.symm).elim
    · exfalso
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T₂.ncard_neighborSet_leaf a)
      have h1' : u₂ ∈ T₂.graph.neighborSet (T₂.leaf a) := ha2
      have h2' : (φ' (toR1 w₁ hwb1 hwu1)).1.1 ∈ T₂.graph.neighborSet (T₂.leaf a) := hraw
      rw [hz, Set.mem_singleton_iff] at h1' h2'
      exact (φ' (toR1 w₁ hwb1 hwu1)).2 ((hd2 _).mpr (h2'.trans h1'.symm))
  let f : T₁.V → T₂.V := fun v ↦
    if h1 : v = T₁.leaf b then T₂.leaf b
    else if h2 : v = u₁ then u₂
    else (φ' (toR1 v h1 h2)).1.1
  let g : T₂.V → T₁.V := fun v ↦
    if h1 : v = T₂.leaf b then T₁.leaf b
    else if h2 : v = u₂ then u₁
    else (φ'.symm (toR2 v h1 h2)).1.1
  have hR1_ne_b : ∀ x : (T₁.restrictPhylo Y hY).V, x.1.1 ≠ T₁.leaf b := fun x ↦
    (Set.ext_iff.mp hv1 x.1.1).mp x.1.2
  have hR1_ne_u : ∀ x : (T₁.restrictPhylo Y hY).V, x.1.1 ≠ u₁ := fun x h ↦ x.2 ((hd1 _).mpr h)
  have hR2_ne_b : ∀ x : (T₂.restrictPhylo Y hY).V, x.1.1 ≠ T₂.leaf b := fun x ↦
    (Set.ext_iff.mp hv2 x.1.1).mp x.1.2
  have hR2_ne_u : ∀ x : (T₂.restrictPhylo Y hY).V, x.1.1 ≠ u₂ := fun x h ↦ x.2 ((hd2 _).mpr h)
  have hnot_a_w1 : ¬ T₁.graph.Adj (T₁.leaf a) w₁ := by
    intro h
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T₁.ncard_neighborSet_leaf a)
    have h1' : u₁ ∈ T₁.graph.neighborSet (T₁.leaf a) := ha1
    have h2' : w₁ ∈ T₁.graph.neighborSet (T₁.leaf a) := h
    rw [hz, Set.mem_singleton_iff] at h1' h2'
    exact hwu1 (h2'.trans h1'.symm)
  have hnot_a_w2 : ¬ T₂.graph.Adj (T₂.leaf a) w₂ := by
    intro h
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (T₂.ncard_neighborSet_leaf a)
    have h1' : u₂ ∈ T₂.graph.neighborSet (T₂.leaf a) := ha2
    have h2' : w₂ ∈ T₂.graph.neighborSet (T₂.leaf a) := h
    rw [hz, Set.mem_singleton_iff] at h1' h2'
    exact hwu2 (h2'.trans h1'.symm)
  have hf_b : f (T₁.leaf b) = T₂.leaf b := by simp [f]
  have hf_u : f u₁ = u₂ := by simp [f, hb1.ne']
  have hf_a : f (T₁.leaf a) = T₂.leaf a := by
    simp only [f, show T₁.leaf a ≠ T₁.leaf b from fun h ↦ hab (T₁.leaf.injective h),
      ha1.ne, ↓reduceDIte]
    exact congrArg (fun z ↦ z.1.1) hφ'a
  have hf_w : f w₁ = w₂ := by
    simp only [f, hwb1, hwu1, ↓reduceDIte]
    exact hφ'w
  have hleft : Function.LeftInverse g f := by
    intro v
    by_cases h1 : v = T₁.leaf b
    · subst h1; simp [f, g]
    · by_cases h2 : v = u₁
      · subst h2; simp [f, g, hb1.ne', hb2.ne']
      · simp only [f, g, h1, h2, hR2_ne_b, hR2_ne_u, ↓reduceDIte]
        have hsub : toR2 (φ' (toR1 v h1 h2)).1.1 (hR2_ne_b _) (hR2_ne_u _) =
            φ' (toR1 v h1 h2) := Subtype.ext (Subtype.ext rfl)
        rw [hsub, φ'.symm_apply_apply]
  have hright : Function.RightInverse g f := by
    intro v
    by_cases h1 : v = T₂.leaf b
    · subst h1; simp [f, g]
    · by_cases h2 : v = u₂
      · subst h2; simp [f, g, hb1.ne', hb2.ne']
      · simp only [f, g, h1, h2, hR1_ne_b, hR1_ne_u, ↓reduceDIte]
        have hsub : toR1 (φ'.symm (toR2 v h1 h2)).1.1 (hR1_ne_b _) (hR1_ne_u _) =
            φ'.symm (toR2 v h1 h2) := Subtype.ext (Subtype.ext rfl)
        rw [hsub, φ'.apply_symm_apply]
  have hfinj : Function.Injective f := hleft.injective
  have hadj_b1 : ∀ z, T₁.graph.Adj (T₁.leaf b) z ↔ z = u₁ := by
    intro z
    constructor
    · intro h
      obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp (T₁.ncard_neighborSet_leaf b)
      have h1' : u₁ ∈ T₁.graph.neighborSet (T₁.leaf b) := hb1
      have h2' : z ∈ T₁.graph.neighborSet (T₁.leaf b) := h
      rw [ht, Set.mem_singleton_iff] at h1' h2'; exact h2'.trans h1'.symm
    · rintro rfl; exact hb1
  have hadj_b2 : ∀ z, T₂.graph.Adj (T₂.leaf b) z ↔ z = u₂ := by
    intro z
    constructor
    · intro h
      obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp (T₂.ncard_neighborSet_leaf b)
      have h1' : u₂ ∈ T₂.graph.neighborSet (T₂.leaf b) := hb2
      have h2' : z ∈ T₂.graph.neighborSet (T₂.leaf b) := h
      rw [ht, Set.mem_singleton_iff] at h1' h2'; exact h2'.trans h1'.symm
    · rintro rfl; exact hb2
  rw [BinaryPhyloTree.isIso_iff]
  refine ⟨⟨⟨f, g, hleft, hright⟩, ?_⟩, ?_⟩
  · intro x y
    change T₂.graph.Adj (f x) (f y) ↔ T₁.graph.Adj x y
    by_cases hxb : x = T₁.leaf b
    · subst hxb; rw [hf_b, hadj_b2, hadj_b1, ← hf_u, hfinj.eq_iff]
    · by_cases hyb : y = T₁.leaf b
      · subst hyb; rw [hf_b, adj_comm, hadj_b2, adj_comm, hadj_b1, ← hf_u, hfinj.eq_iff]
      · by_cases hxu : x = u₁
        · subst hxu
          rw [hf_u, hall2, hall1, ← hf_a, ← hf_b, ← hf_w,
            hfinj.eq_iff, hfinj.eq_iff, hfinj.eq_iff]
        · by_cases hyu : y = u₁
          · subst hyu
            rw [hf_u, adj_comm, hall2, adj_comm, hall1, ← hf_a, ← hf_b, ← hf_w,
              hfinj.eq_iff, hfinj.eq_iff, hfinj.eq_iff]
          · have hfx : f x = (φ' (toR1 x hxb hxu)).1.1 := by
              simp only [f, hxb, hxu, ↓reduceDIte]
            have hfy : f y = (φ' (toR1 y hyb hyu)).1.1 := by
              simp only [f, hyb, hyu, ↓reduceDIte]
            have hiff := (hadj2 (φ' (toR1 x hxb hxu)) (φ' (toR1 y hyb hyu))).symm.trans
              (φ'.map_rel_iff.trans (hadj1 (toR1 x hxb hxu) (toR1 y hyb hyu)))
            rw [← hfx, ← hfy] at hiff
            change _ ↔ (x = T₁.leaf a ∧ y = w₁) ∨ (x = w₁ ∧ y = T₁.leaf a) ∨
              T₁.graph.Adj x y at hiff
            rw [← hf_a, ← hf_w, hfinj.eq_iff, hfinj.eq_iff, hfinj.eq_iff, hfinj.eq_iff] at hiff
            by_cases h1 : (x = T₁.leaf a ∧ y = w₁) ∨ (x = w₁ ∧ y = T₁.leaf a)
            · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨fun h ↦ (hnot_a_w2 (hf_a ▸ hf_w ▸ h)).elim, fun h ↦ (hnot_a_w1 h).elim⟩
              · exact ⟨fun h ↦ (hnot_a_w2 (hf_a ▸ hf_w ▸ h.symm)).elim,
                  fun h ↦ (hnot_a_w1 h.symm).elim⟩
            · push Not at h1
              rcases h1 with ⟨h1a, h1b⟩
              have hleft_false : ¬ (x = T₁.leaf a ∧ y = w₁) := fun h ↦ h1a h.1 h.2
              have hright_false : ¬ (x = w₁ ∧ y = T₁.leaf a) := fun h ↦ h1b h.1 h.2
              simpa [hleft_false, hright_false] using hiff
  · intro x
    by_cases hxb : x = b
    · subst hxb; exact hf_b
    · have := T₁.finite_V
      have hne_b : T₁.leaf x ≠ T₁.leaf b := fun h ↦ hxb (T₁.leaf.injective h)
      have hne_u : T₁.leaf x ≠ u₁ := fun h ↦ by
        have := T₁.ncard_neighborSet_leaf x
        have hu3 : (T₁.graph.neighborSet u₁).ncard = 3 := by
          rcases T₁.isTernary.ncard_neighborSet u₁ with h1 | h3
          · exfalso
            have hsub : ({T₁.leaf a, T₁.leaf b} : Set T₁.V) ⊆ T₁.graph.neighborSet u₁ := by
              intro z hz; rcases hz with rfl | rfl <;> [exact ha1.symm; exact hb1.symm]
            have := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_pair (fun h' ↦ hab (T₁.leaf.injective h'))] at this; omega
          · exact h3
        rw [h] at this; omega
      change f (T₁.leaf x) = T₂.leaf x
      simp only [f, hne_b, hne_u, ↓reduceDIte]
      have hleaf1 : toR1 (T₁.leaf x) hne_b hne_u = (T₁.restrictPhylo Y hY).leaf ⟨x, hxb⟩ :=
        Subtype.ext (Subtype.ext (BinaryPhyloTree.restrictLeaf_val T₁ Y x hxb).symm)
      rw [hleaf1, hφ' ⟨x, hxb⟩]
      exact BinaryPhyloTree.restrictLeaf_val T₂ Y x hxb

/-- **Lemma 2.1** (`lem:quartet-isomorphic`, `main.tex:251-253`; Colonius–Schulze):
Two binary phylogenetic trees `T₁` and `T₂` on the same leaf set `X` are isomorphic if and only
if they have no incompatible quartets. -/
theorem quartet_isomorphic {X : Type u} (T₁ T₂ : BinaryPhyloTree X) :
    T₁.IsIso T₂ ↔ ∀ Q : Set X, ¬ IsIncompatibleQuartet T₁ T₂ Q := by
  constructor
  · intro hiso Q hinc
    obtain ⟨hcard4, hnot⟩ := isIncompatibleQuartet_iff.mp hinc
    apply hnot
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hQeq⟩ := ncard_eq_four_iff.mp hcard4
    subst hQeq
    rw [T₁.restrictIso_quartet_iff T₂ hab hac had hbc hbd hcd]
    obtain ⟨φ, hφ⟩ := BinaryPhyloTree.isIso_iff.mp hiso
    have hpd_iff : ∀ p q r s : X, PathsDisjoint T₁ p q r s ↔ PathsDisjoint T₂ p q r s := by
      intro p q r s
      have hmap : ∀ u v : X, φ '' (T₁.isTree.pathSubgraph (T₁.leaf u) (T₁.leaf v)).verts =
          (T₂.isTree.pathSubgraph (T₂.leaf u) (T₂.leaf v)).verts := by
        intro u v
        ext w
        simp only [Set.mem_image, T₁.isTree.mem_verts_pathSubgraph_iff,
          T₂.isTree.mem_verts_pathSubgraph_iff]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hd1 := T₁.isTree.dist_add_dist_eq_of_mem_uniquePath_support hz
          have hd_eq : ∀ x y : T₁.V, T₂.graph.dist (φ x) (φ y) = T₁.graph.dist x y :=
            fun x y ↦ φ.dist_eq x y
          rw [← T₂.isTree.isAncestor_def, T₂.isTree.isAncestor_iff_dist_add_dist_eq,
            ← hφ u, ← hφ v, hd_eq, hd_eq, hd_eq]
          exact hd1
        · intro hw
          refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
          have hd2 := T₂.isTree.dist_add_dist_eq_of_mem_uniquePath_support hw
          have hd_eq : ∀ x y : T₂.V, T₁.graph.dist (φ.symm x) (φ.symm y) = T₂.graph.dist x y :=
            fun x y ↦ φ.symm.dist_eq x y
          rw [← T₁.isTree.isAncestor_def, T₁.isTree.isAncestor_iff_dist_add_dist_eq]
          have h1 : T₁.leaf u = φ.symm (T₂.leaf u) := by rw [← hφ u, φ.symm_apply_apply]
          have h2 : T₁.leaf v = φ.symm (T₂.leaf v) := by rw [← hφ v, φ.symm_apply_apply]
          rw [h1, h2, hd_eq, hd_eq, hd_eq]
          exact hd2
      rw [pathsDisjoint_iff, pathsDisjoint_iff, ← hmap, ← hmap,
        Set.disjoint_image_iff φ.injective]
    refine ⟨?_, ?_, ?_⟩
    · rw [T₁.hasQuartetSplit_iff_pathsDisjoint hab hac had hbc hbd hcd,
        T₂.hasQuartetSplit_iff_pathsDisjoint hab hac had hbc hbd hcd]
      exact hpd_iff a b c d
    · rw [T₁.hasQuartetSplit_iff_pathsDisjoint hac hab had hbc.symm hcd hbd,
        T₂.hasQuartetSplit_iff_pathsDisjoint hac hab had hbc.symm hcd hbd]
      exact hpd_iff a c b d
    · rw [T₁.hasQuartetSplit_iff_pathsDisjoint had hab hac hbd.symm hcd.symm hbc,
        T₂.hasQuartetSplit_iff_pathsDisjoint had hab hac hbd.symm hcd.symm hbc]
      exact hpd_iff a d b c
  · suffices h : ∀ n : ℕ, ∀ {Y : Type u} (S₁ S₂ : BinaryPhyloTree Y),
        Nat.card Y = n → (∀ Q : Set Y, ¬ IsIncompatibleQuartet S₁ S₂ Q) → S₁.IsIso S₂ from
      h (Nat.card X) T₁ T₂ rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Y S₁ S₂ hcard hno
      have h2 : 2 ≤ n := by
        have := S₁.two_le_ncard_univ; rw [Set.ncard_univ, hcard] at this; exact this
      by_cases hn2 : n = 2
      · exact S₁.isIso_of_card_eq_two S₂ (hcard.trans hn2)
      · by_cases hn3 : n = 3
        · exact S₁.isIso_of_card_eq_three S₂ (hcard.trans hn3)
        · have h4 : 4 ≤ n := by omega
          obtain ⟨a, b, hch1⟩ := S₁.exists_cherry (by omega)
          have hch2 : S₂.IsCherry a b :=
            cherry_preserved_of_no_incompatible_quartets S₁ S₂ (by omega) hno hch1
          let Z : Set Y := {x : Y | x ≠ b}
          have hZcard : Z.ncard = n - 1 := by
            have := S₁.finite_X
            have h1 : insert b Z = Set.univ := by ext x; simp [Z, em]
            have h2 := Set.ncard_insert_of_notMem (a := b) (s := Z) (by simp [Z]) (Set.toFinite _)
            rw [h1, Set.ncard_univ, hcard] at h2
            omega
          have hZnt : Z.Nontrivial := by
            have := S₁.finite_X
            obtain ⟨x₁, hx₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Z.ncard ≠ 0)
            have hdiff : (Z \ {x₁}).ncard = Z.ncard - 1 := by
              have h1 : insert x₁ (Z \ {x₁}) = Z := by ext y; simp [hx₁]
              have h2 := Set.ncard_insert_of_notMem (a := x₁) (s := Z \ {x₁}) (by simp)
                (Set.toFinite _)
              rw [h1] at h2; omega
            obtain ⟨x₂, hx₂⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Z \ {x₁}).ncard ≠ 0)
            exact ⟨x₁, hx₁, x₂, hx₂.1, Ne.symm hx₂.2⟩
          have hnoZ : ∀ Q' : Set Z, ¬ IsIncompatibleQuartet (S₁.restrictPhylo Z hZnt)
              (S₂.restrictPhylo Z hZnt) Q' := by
            intro Q' hinc'
            obtain ⟨h4', hnot'⟩ := isIncompatibleQuartet_iff.mp hinc'
            obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hQ'eq⟩ := ncard_eq_four_iff.mp h4'
            subst hQ'eq
            have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
            have hpr' : p.1 ≠ r.1 := fun h ↦ hpr (Subtype.ext h)
            have hps' : p.1 ≠ s.1 := fun h ↦ hps (Subtype.ext h)
            have hqr' : q.1 ≠ r.1 := fun h ↦ hqr (Subtype.ext h)
            have hqs' : q.1 ≠ s.1 := fun h ↦ hqs (Subtype.ext h)
            have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Subtype.ext h)
            have hcardY : ({p.1, q.1, r.1, s.1} : Set Y).ncard = 4 := by
              rw [Set.ncard_insert_of_notMem (by simp [hpq', hpr', hps']),
                Set.ncard_insert_of_notMem (by simp [hqr', hqs']), Set.ncard_pair hrs']
            have hisoY : S₁.RestrictIso S₂ {p.1, q.1, r.1, s.1} := by
              by_contra hnotY
              exact hno {p.1, q.1, r.1, s.1} (isIncompatibleQuartet_iff.mpr ⟨hcardY, hnotY⟩)
            have hsplitsY :=
              (S₁.restrictIso_quartet_iff S₂ hpq' hpr' hps' hqr' hqs' hrs').mp hisoY
            apply hnot'
            rw [(S₁.restrictPhylo Z hZnt).restrictIso_quartet_iff (S₂.restrictPhylo Z hZnt)
              hpq hpr hps hqr hqs hrs]
            simp only [BinaryPhyloTree.restrictPhylo_hasQuartetSplit_iff]
            exact hsplitsY
          have hZ_natcard : Nat.card Z = n - 1 := by
            rw [Nat.card_coe_set_eq, hZcard]
          have hiso' : (S₁.restrictPhylo Z hZnt).IsIso (S₂.restrictPhylo Z hZnt) :=
            ih (n - 1) (by omega) (S₁.restrictPhylo Z hZnt) (S₂.restrictPhylo Z hZnt)
              hZ_natcard hnoZ
          exact cherry_prune_extend_iso S₁ S₂ hch1 hch2 hZnt hiso'

/-- **Corollary of Lemma 2.1 on restricted subtrees**: for any nonempty subset `Y ⊆ X`,
`T₁|_Y ≅ T₂|_Y` if and only if `T₁` and `T₂` have no incompatible quartet contained in `Y`. -/
theorem restrictIso_iff_no_incompatible_quartets {X : Type u} (T₁ T₂ : BinaryPhyloTree X)
    {Y : Set X} (hY : Y.Nonempty) :
    T₁.RestrictIso T₂ Y ↔ ∀ Q ⊆ Y, ¬ IsIncompatibleQuartet T₁ T₂ Q := by
  by_cases hnt : Y.Nontrivial
  · rw [T₁.restrictIso_iff_isIso_restrictPhylo T₂ hnt, quartet_isomorphic]
    constructor
    · intro hno Q hQY hinc
      obtain ⟨h4, hnot⟩ := isIncompatibleQuartet_iff.mp hinc
      obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := ncard_eq_four_iff.mp h4
      have hp : p ∈ Y := hQY (by simp)
      have hq : q ∈ Y := hQY (by simp)
      have hr : r ∈ Y := hQY (by simp)
      have hs : s ∈ Y := hQY (by simp)
      let p' : Y := ⟨p, hp⟩
      let q' : Y := ⟨q, hq⟩
      let r' : Y := ⟨r, hr⟩
      let s' : Y := ⟨s, hs⟩
      have hpq' : p' ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
      have hpr' : p' ≠ r' := fun h ↦ hpr (congrArg Subtype.val h)
      have hps' : p' ≠ s' := fun h ↦ hps (congrArg Subtype.val h)
      have hqr' : q' ≠ r' := fun h ↦ hqr (congrArg Subtype.val h)
      have hqs' : q' ≠ s' := fun h ↦ hqs (congrArg Subtype.val h)
      have hrs' : r' ≠ s' := fun h ↦ hrs (congrArg Subtype.val h)
      have hcard' : ({p', q', r', s'} : Set Y).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by simp [hpq', hpr', hps']),
          Set.ncard_insert_of_notMem (by simp [hqr', hqs']), Set.ncard_pair hrs']
      have hiso' : (T₁.restrictPhylo Y hnt).RestrictIso (T₂.restrictPhylo Y hnt)
          {p', q', r', s'} := by
        by_contra hn
        exact hno {p', q', r', s'} (isIncompatibleQuartet_iff.mpr ⟨hcard', hn⟩)
      have hsp' := ((T₁.restrictPhylo Y hnt).restrictIso_quartet_iff (T₂.restrictPhylo Y hnt)
        hpq' hpr' hps' hqr' hqs' hrs').mp hiso'
      simp only [BinaryPhyloTree.restrictPhylo_hasQuartetSplit_iff] at hsp'
      exact hnot ((T₁.restrictIso_quartet_iff T₂ hpq hpr hps hqr hqs hrs).mpr hsp')
    · intro hno Q' hinc'
      obtain ⟨h4', hnot'⟩ := isIncompatibleQuartet_iff.mp hinc'
      obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := ncard_eq_four_iff.mp h4'
      have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      have hpr' : p.1 ≠ r.1 := fun h ↦ hpr (Subtype.ext h)
      have hps' : p.1 ≠ s.1 := fun h ↦ hps (Subtype.ext h)
      have hqr' : q.1 ≠ r.1 := fun h ↦ hqr (Subtype.ext h)
      have hqs' : q.1 ≠ s.1 := fun h ↦ hqs (Subtype.ext h)
      have hrs' : r.1 ≠ s.1 := fun h ↦ hrs (Subtype.ext h)
      have hsub : ({p.1, q.1, r.1, s.1} : Set X) ⊆ Y := by
        intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> exact Subtype.prop _
      have hcard : ({p.1, q.1, r.1, s.1} : Set X).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by simp [hpq', hpr', hps']),
          Set.ncard_insert_of_notMem (by simp [hqr', hqs']), Set.ncard_pair hrs']
      have hiso : T₁.RestrictIso T₂ {p.1, q.1, r.1, s.1} := by
        by_contra hn
        exact hno {p.1, q.1, r.1, s.1} hsub (isIncompatibleQuartet_iff.mpr ⟨hcard, hn⟩)
      have hsp := (T₁.restrictIso_quartet_iff T₂ hpq' hpr' hps' hqr' hqs' hrs').mp hiso
      apply hnot'
      rw [(T₁.restrictPhylo Y hnt).restrictIso_quartet_iff (T₂.restrictPhylo Y hnt)
        hpq hpr hps hqr hqs hrs]
      simp only [BinaryPhyloTree.restrictPhylo_hasQuartetSplit_iff]
      exact hsp
  · obtain ⟨a, ha⟩ := hY
    have hYeq : Y = {a} := by
      ext x
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ ha⟩
      by_contra hne
      exact hnt ⟨x, hx, a, ha, hne⟩
    subst hYeq
    constructor
    · intro _ Q hQ hinc
      have := T₁.finite_X
      have hle : Q.ncard ≤ ({a} : Set X).ncard := Set.ncard_le_ncard hQ (Set.toFinite _)
      rw [Set.ncard_singleton] at hle
      have h4 := (isIncompatibleQuartet_iff.mp hinc).1
      omega
    · intro _
      rw [BinaryPhyloTree.restrictIso_iff]
      have huniq : ∀ (T : BinaryPhyloTree X)
          (v : {w : (T.subtree {a}).verts | ((T.subtree {a}).coe.neighborSet w).ncard ≠ 2}),
          v = T.restrictLeaf {a} a (Set.mem_singleton a) := by
        intro T v
        apply Subtype.ext; apply Subtype.ext
        rw [BinaryPhyloTree.restrictLeaf_val]
        have hv : v.1.1 ∈ (T.graph.subtreeHull (T.leaf '' {a})).verts := by
          have hmem : v.1.1 ∈ (T.subtree {a}).verts := v.1.2
          have heq := congrArg Subgraph.verts (T.subtree_eq_subtreeHull {a})
          exact heq ▸ hmem
        rw [Set.image_singleton, verts_subtreeHull_singleton, Set.mem_singleton_iff] at hv
        exact hv
      refine ⟨⟨⟨fun _ ↦ T₂.restrictLeaf {a} a (Set.mem_singleton a),
        fun _ ↦ T₁.restrictLeaf {a} a (Set.mem_singleton a),
        fun v ↦ (huniq T₁ v).symm, fun v ↦ (huniq T₂ v).symm⟩, ?_⟩, ?_⟩
      · intro u v
        rw [huniq T₁ u, huniq T₁ v]
        simp
      · intro x hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        rfl

end Papers.arxiv_2409_08440
