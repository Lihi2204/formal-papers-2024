module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maidoun Mortada, Olivier Togni, "Further
   results and questions on S-packing coloring of subcubic graphs", arXiv:2407.07424,
   https://arxiv.org/abs/2407.07424, DOI: https://doi.org/10.1016/j.disc.2024.114376. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07424.OneSaturatedWeights

/-!
# Claim 1.2 and Sharp Repaired Adjacency for `1`-Saturated Subcubic Graphs

This module formalizes Section 2, Claim 1.2 of Maidoun Mortada and Olivier Togni,
*Further Results and Questions on $S$-Packing Coloring of Subcubic Graphs* (`arXiv:2407.07424`,
*Discrete Mathematics*, 2025), proving that any two distinct bad siblings of a bad vertex in a
`1`-saturated subcubic graph with minimum degree at least `2` are adjacent (`badSibling_adj_of_ne`),
and in particular that non-adjacent bad siblings of a bad `2`-vertex coincide
(`badTwo_at_most_one_nonadj_badSibling`) while distinct bad siblings of a weak bad `3`-vertex
are adjacent (`weakBadThree_badSiblings_adj`).
-/

@[expose] public section

namespace Papers.arxiv_2407_07424

open SimpleGraph
/-! ### 4. Claim 1.2 — Sharp Repaired Form -/

section Claim12

variable {V : Type*}

private lemma weakBadThree_inNbrs [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {u : V} (hu : IsWeakBadThree G S u) :
    ∃ x y : V, x ≠ y ∧ inNbrs G S u = {x, y} := by
  classical
  obtain ⟨_, hu3, hcard⟩ := hu
  have hsum := inNbrs_card_add_complNbrs_card G S u
  have hdeg : G.degree u = 3 := isKVertex_iff_degree_eq.mp hu3
  have hin2 : (inNbrs G S u).card = 2 := by omega
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hin2
  exact ⟨x, y, hxy, hset⟩

private lemma badTwo_inNbrs [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {u : V} (hu : IsBadTwo G S u) :
    ∃ x : V, inNbrs G S u = {x} := by
  classical
  obtain ⟨_, hu2, hcard⟩ := hu
  have hsum := inNbrs_card_add_complNbrs_card G S u
  have hdeg : G.degree u = 2 := isKVertex_iff_degree_eq.mp hu2
  have hin1 : (inNbrs G S u).card = 1 := by omega
  obtain ⟨x, hset⟩ := Finset.card_eq_one.mp hin1
  exact ⟨x, hset⟩

private lemma badVertex_two_inNbrs_eq [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {b f : V}
    (hbad : IsBadVertex G S b) (hb2 : IsKVertex G 2 b) (hfS : f ∈ S) (hfb : G.Adj f b) :
    inNbrs G S b = {f} := by
  have hbc1 : (complNbrs G S b).card = 1 := by
    rcases hbad with h | h | h
    · exact h.2.2
    · exact absurd (h.2.1.2.symm.trans hb2.2) (by omega)
    · exact absurd (h.2.1.2.symm.trans hb2.2) (by omega)
  obtain ⟨f', hf'⟩ := badTwo_inNbrs ⟨by
    rcases hbad with h | h | h <;> exact h.1, hb2, hbc1⟩
  have hfmem : f ∈ inNbrs G S b := (mem_inNbrs G S b f).mpr ⟨hfb.symm, hfS⟩
  rw [hf', Finset.mem_singleton] at hfmem
  rw [hf', hfmem]

/-- **Claim 1.2, Part 1**: no mid bad `3`-vertex has a bad sibling. -/
theorem midBadThree_no_badSibling [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsMaxWeightIndepSet G S) {u : V} (hu : IsMidBadThree G S u) :
    ¬ ∃ v : V, IsBadSibling G S u v := by
  classical
  rintro ⟨v, ⟨huS, hvS, huv_ne, hnadj, x, ⟨hxS, _, hxu⟩, ⟨_, _, hxv⟩⟩, hvbad⟩
  obtain ⟨x', hinu, hx'3⟩ := midBadThree_inNbrs hG hmin hS hu
  have hx_mem : x ∈ inNbrs G S u := (mem_inNbrs G S u x).mpr ⟨hxu.symm, hxS⟩
  rw [hinu, Finset.mem_singleton] at hx_mem
  rw [← hx_mem] at hinu hx'3
  have hv_two : IsKVertex G 2 v :=
    adj_two_of_one_saturated hG hmin hx'3 hu.2.1 hxu hxv huv_ne.symm
  have hinv : inNbrs G S v = {x} := badVertex_two_inNbrs_eq hvbad hv_two hxS hxv
  let S' := (S \ {x}) ∪ {u, v}
  have hind : G.IsIndepSet (S' : Set V) := by
    intro a ha b hb hab
    simp only [S', Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ⟨haS, hax⟩ | hau | hav <;> rcases hb with ⟨hbS, hbx⟩ | hbu | hbv
    · exact hS.1 haS hbS hab
    · intro hadj
      rw [hbu] at hadj
      have hmem : a ∈ inNbrs G S u := (mem_inNbrs G S u a).mpr ⟨hadj.symm, haS⟩
      rw [hinu, Finset.mem_singleton] at hmem; exact hax hmem
    · intro hadj
      rw [hbv] at hadj
      have hmem : a ∈ inNbrs G S v := (mem_inNbrs G S v a).mpr ⟨hadj.symm, haS⟩
      rw [hinv, Finset.mem_singleton] at hmem; exact hax hmem
    · intro hadj
      rw [hau] at hadj
      have hmem : b ∈ inNbrs G S u := (mem_inNbrs G S u b).mpr ⟨hadj, hbS⟩
      rw [hinu, Finset.mem_singleton] at hmem; exact hbx hmem
    · exact absurd (hau.trans hbu.symm) hab
    · rw [hau, hbv]; exact hnadj
    · intro hadj
      rw [hav] at hadj
      have hmem : b ∈ inNbrs G S v := (mem_inNbrs G S v b).mpr ⟨hadj, hbS⟩
      rw [hinv, Finset.mem_singleton] at hmem; exact hbx hmem
    · rw [hav, hbu]; exact fun hadj ↦ hnadj hadj.symm
    · exact absurd (hav.trans hbv.symm) hab
  have hRS : ({x} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hxS
  have hdisj : Disjoint S ({u, v} : Finset V) := by
    rw [Finset.disjoint_right]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have hrep : phiWeight20 G S' + phiWeight20 G ({x} : Finset V) =
      phiWeight20 G S + phiWeight20 G ({u, v} : Finset V) :=
    phiWeight20_replace G hRS hdisj
  have hphiR : phiWeight20 G ({x} : Finset V) ≤ 20 := by
    simp only [phiWeight20_def, Finset.sum_singleton]
    exact vertexWeight20_le_twenty G x
  have hphiA : phiWeight20 G ({u, v} : Finset V) = vertexWeight20 G u + vertexWeight20 G v := by
    simp only [phiWeight20_def, Finset.sum_pair huv_ne]
  have hphiu : 14 ≤ vertexWeight20 G u := vertexWeight20_ge_fourteen_of_three hu.2.1
  have hphiv : vertexWeight20 G v = 7 := vertexWeight20_eq_seven_of_two hv_two
  have hle := hS.2 S' hind
  omega

/-- Any two distinct bad siblings of a bad `2`-vertex are adjacent. -/
theorem badTwo_badSibling_adj_of_ne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {u v w : V}
    (hu2 : IsBadTwo G S u) (hv : IsBadSibling G S u v) (hw : IsBadSibling G S u w)
    (hvw : v ≠ w) :
    G.Adj v w := by
  classical
  by_contra hnadj
  obtain ⟨⟨huS, hvS, huv_ne, hn_uv, xv, ⟨hxvS, _, hxv_adj⟩, ⟨_, _, hvv_adj⟩⟩, hv_bad⟩ := hv
  obtain ⟨⟨_, hwS, huw_ne, hn_uw, xw, ⟨hxwS, _, hxw_adj⟩, ⟨_, _, hww_adj⟩⟩, hw_bad⟩ := hw
  obtain ⟨x, hinu⟩ := badTwo_inNbrs hu2
  have hxv_eq : xv = x := by
    have hm : xv ∈ inNbrs G S u := (mem_inNbrs G S u xv).mpr ⟨hxv_adj.symm, hxvS⟩
    rwa [hinu, Finset.mem_singleton] at hm
  have hxw_eq : xw = x := by
    have hm : xw ∈ inNbrs G S u := (mem_inNbrs G S u xw).mpr ⟨hxw_adj.symm, hxwS⟩
    rwa [hinu, Finset.mem_singleton] at hm
  rw [← hxv_eq] at hinu hxw_eq
  rw [hxw_eq] at hxwS hxw_adj hww_adj
  have hx3 : IsKVertex G 3 xv := by
    have hsub : ({u, v, w} : Finset V) ⊆ G.neighborFinset xv := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [mem_neighborFinset]
      rcases ha with rfl | rfl | rfl
      · exact hxv_adj
      · exact hvv_adj
      · exact hww_adj
    have hle : G.degree xv ≤ 3 := (isSubcubic_iff_degree_le_three.mp hG.1) xv
    have hge : 3 ≤ G.degree xv := by
      calc 3 = ({u, v, w} : Finset V).card := by
            rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]), Finset.card_pair hvw]
        _ ≤ (G.neighborFinset xv).card := Finset.card_le_card hsub
        _ = G.degree xv := card_neighborFinset_eq_degree G xv
    exact isKVertex_iff_degree_eq.mpr (by omega)
  have hphiu : vertexWeight20 G u = 7 := vertexWeight20_eq_seven_of_two hu2.2.1
  have hphix : vertexWeight20 G xv ≤ 20 := vertexWeight20_le_twenty G xv
  have hvw_not_both3 : ¬ (IsKVertex G 3 v ∧ IsKVertex G 3 w) := fun ⟨hv3, hw3⟩ ↦
    hvw (unique_three_neighbor_of_one_saturated hG hx3 hv3 hw3 hvv_adj hww_adj)
  have hv_deg : G.degree v = 2 ∨ G.degree v = 3 := by
    have h1 := hmin v; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) v; omega
  have hw_deg : G.degree w = 2 ∨ G.degree w = 3 := by
    have h1 := hmin w; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) w; omega
  let R := inNbrs G S v ∪ inNbrs G S w
  have hRS : R ⊆ S := fun a ha ↦ by
    rcases Finset.mem_union.mp ha with h | h
    · exact ((mem_inNbrs G S v a).mp h).2
    · exact ((mem_inNbrs G S w a).mp h).2
  have hphiR_lt : phiWeight20 G R < vertexWeight20 G u + vertexWeight20 G v + vertexWeight20 G w :=
      by
    rcases hv_deg with hv2 | hv3 <;> rcases hw_deg with hw2 | hw3
    · have hinv := badVertex_two_inNbrs_eq hv_bad (isKVertex_iff_degree_eq.mpr hv2) hxvS hvv_adj
      have hinw := badVertex_two_inNbrs_eq hw_bad (isKVertex_iff_degree_eq.mpr hw2) hxvS hww_adj
      have hReq : R = {xv} := by
        ext a; simp only [R, hinv, hinw, Finset.mem_union, Finset.mem_singleton]; tauto
      rw [hReq, phiWeight20_def, Finset.sum_singleton, hphiu,
        vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hv2),
        vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hw2)]
      omega
    · have hinv := badVertex_two_inNbrs_eq hv_bad (isKVertex_iff_degree_eq.mpr hv2) hxvS hvv_adj
      have hw3' := isKVertex_iff_degree_eq.mpr hw3
      rcases hw_bad with h | hw_weak | h_mid
      · exact absurd (h.2.1.2.symm.trans hw3'.2) (by omega)
      · obtain ⟨z1, z2, hz12, hinw⟩ := weakBadThree_inNbrs hw_weak
        have hxmem : xv ∈ inNbrs G S w := (mem_inNbrs G S w xv).mpr ⟨hww_adj.symm, hxvS⟩
        rw [hinw, Finset.mem_insert, Finset.mem_singleton] at hxmem
        have hz_ex : ∃ z : V, z ≠ xv ∧ inNbrs G S w = {xv, z} := by
          rcases hxmem with rfl | rfl
          · exact ⟨z2, hz12.symm, hinw⟩
          · exact ⟨z1, hz12, by rw [hinw, Finset.pair_comm]⟩
        obtain ⟨z, hzx, hinw'⟩ := hz_ex
        have hzmem : z ∈ inNbrs G S w := by rw [hinw']; simp
        obtain ⟨hwz, hzS⟩ := (mem_inNbrs G S w z).mp hzmem
        have hz2 : IsKVertex G 2 z :=
          adj_two_of_one_saturated hG hmin hw3' hx3 hww_adj.symm hwz hzx
        have hReq : R = insert z {xv} := by
          ext a; simp only [R, hinv, hinw', Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]; tauto
        have hz_not_x : z ∉ ({xv} : Finset V) := Finset.notMem_singleton.mpr hzx
        rw [hReq, phiWeight20_def, Finset.sum_insert hz_not_x, Finset.sum_singleton, hphiu,
          vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hv2),
          vertexWeight20_eq_seven_of_two hz2]
        have hphiw : 14 ≤ vertexWeight20 G w := vertexWeight20_ge_fourteen_of_three hw3'
        omega
      · obtain ⟨f, hf, _⟩ := midBadThree_inNbrs hG hmin hS.1 h_mid
        have hxmem : xv ∈ inNbrs G S w := (mem_inNbrs G S w xv).mpr ⟨hww_adj.symm, hxvS⟩
        rw [hf, Finset.mem_singleton] at hxmem
        rw [← hxmem] at hf
        have hReq : R = {xv} := by
          ext a; simp only [R, hinv, hf, Finset.mem_union, Finset.mem_singleton]; tauto
        rw [hReq, phiWeight20_def, Finset.sum_singleton, hphiu,
          vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hv2)]
        have hphiw : 14 ≤ vertexWeight20 G w := vertexWeight20_ge_fourteen_of_three hw3'
        omega
    · have hinw := badVertex_two_inNbrs_eq hw_bad (isKVertex_iff_degree_eq.mpr hw2) hxvS hww_adj
      have hv3' := isKVertex_iff_degree_eq.mpr hv3
      rcases hv_bad with h | hv_weak | h_mid
      · exact absurd (h.2.1.2.symm.trans hv3'.2) (by omega)
      · obtain ⟨z1, z2, hz12, hinv⟩ := weakBadThree_inNbrs hv_weak
        have hxmem : xv ∈ inNbrs G S v := (mem_inNbrs G S v xv).mpr ⟨hvv_adj.symm, hxvS⟩
        rw [hinv, Finset.mem_insert, Finset.mem_singleton] at hxmem
        have hz_ex : ∃ z : V, z ≠ xv ∧ inNbrs G S v = {xv, z} := by
          rcases hxmem with rfl | rfl
          · exact ⟨z2, hz12.symm, hinv⟩
          · exact ⟨z1, hz12, by rw [hinv, Finset.pair_comm]⟩
        obtain ⟨z, hzx, hinv'⟩ := hz_ex
        have hzmem : z ∈ inNbrs G S v := by rw [hinv']; simp
        obtain ⟨hvz, hzS⟩ := (mem_inNbrs G S v z).mp hzmem
        have hz2 : IsKVertex G 2 z :=
          adj_two_of_one_saturated hG hmin hv3' hx3 hvv_adj.symm hvz hzx
        have hReq : R = insert z {xv} := by
          ext a; simp only [R, hinv', hinw, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]; tauto
        have hz_not_x : z ∉ ({xv} : Finset V) := Finset.notMem_singleton.mpr hzx
        rw [hReq, phiWeight20_def, Finset.sum_insert hz_not_x, Finset.sum_singleton, hphiu,
          vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hw2),
          vertexWeight20_eq_seven_of_two hz2]
        have hphiv : 14 ≤ vertexWeight20 G v := vertexWeight20_ge_fourteen_of_three hv3'
        omega
      · obtain ⟨f, hf, _⟩ := midBadThree_inNbrs hG hmin hS.1 h_mid
        have hxmem : xv ∈ inNbrs G S v := (mem_inNbrs G S v xv).mpr ⟨hvv_adj.symm, hxvS⟩
        rw [hf, Finset.mem_singleton] at hxmem
        rw [← hxmem] at hf
        have hReq : R = {xv} := by
          ext a; simp only [R, hf, hinw, Finset.mem_union, Finset.mem_singleton]; tauto
        rw [hReq, phiWeight20_def, Finset.sum_singleton, hphiu,
          vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hw2)]
        have hphiv : 14 ≤ vertexWeight20 G v := vertexWeight20_ge_fourteen_of_three hv3'
        omega
    · exact absurd ⟨isKVertex_iff_degree_eq.mpr hv3, isKVertex_iff_degree_eq.mpr hw3⟩ hvw_not_both3
  let S' := (S \ R) ∪ {u, v, w}
  have hind : G.IsIndepSet (S' : Set V) := by
    intro a ha b hb hab
    simp only [S', Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have h_not_S : ∀ {s y : V}, s ∈ S → s ∉ R →
        y ∈ ({u, v, w} : Finset V) → ¬ G.Adj s y := fun {s y} hs hsR hy hadj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyu | hyv | hyw
      · rw [hyu] at hadj
        have hm : s ∈ inNbrs G S u := (mem_inNbrs G S u s).mpr ⟨hadj.symm, hs⟩
        rw [hinu, Finset.mem_singleton] at hm
        subst hm
        exact hsR (Finset.mem_union_left _ ((mem_inNbrs G S v s).mpr ⟨hvv_adj.symm, hs⟩))
      · rw [hyv] at hadj
        exact hsR (Finset.mem_union_left _ ((mem_inNbrs G S v s).mpr ⟨hadj.symm, hs⟩))
      · rw [hyw] at hadj
        exact hsR (Finset.mem_union_right _ ((mem_inNbrs G S w s).mpr ⟨hadj.symm, hs⟩))
    rcases ha with ⟨haS, haR⟩ | rfl | rfl | rfl <;>
      rcases hb with ⟨hbS, hbR⟩ | rfl | rfl | rfl
    · exact hS.1.1 haS hbS hab
    · exact h_not_S haS haR (by simp)
    · exact h_not_S haS haR (by simp)
    · exact h_not_S haS haR (by simp)
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact absurd rfl hab
    · exact hn_uv
    · exact hn_uw
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact fun h ↦ hn_uv h.symm
    · exact absurd rfl hab
    · exact hnadj
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact fun h ↦ hn_uw h.symm
    · exact fun h ↦ hnadj h.symm
    · exact absurd rfl hab
  have hdisj3 : Disjoint S ({u, v, w} : Finset V) := by
    rw [Finset.disjoint_right]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hrep : phiWeight20 G S' + phiWeight20 G R =
      phiWeight20 G S + phiWeight20 G ({u, v, w} : Finset V) :=
    phiWeight20_replace G hRS hdisj3
  have hphiA3 : phiWeight20 G ({u, v, w} : Finset V) =
      vertexWeight20 G u + vertexWeight20 G v + vertexWeight20 G w := by
    have huv' : u ∉ ({v, w} : Finset V) := by simp [huv_ne, huw_ne]
    simp only [phiWeight20_def, Finset.sum_insert huv', Finset.sum_pair hvw]
    omega
  have hle := hS.1.2 S' hind
  omega

private lemma weakBadThree_sameFather_badSiblings_adj [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {u v w x y : V}
    (hu3 : IsWeakBadThree G S u) (hvS : v ∉ S) (hwS : w ∉ S)
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hvw : v ≠ w)
    (hn_uv : ¬ G.Adj u v) (hn_uw : ¬ G.Adj u w) (hnadj : ¬ G.Adj v w)
    (hxS : x ∈ S) (hyS : y ∈ S) (hyx : y ≠ x) (hinu : inNbrs G S u = {x, y})
    (hxv_adj : G.Adj x v) (hww_adj : G.Adj x w)
    (hv_bad : IsBadVertex G S v) (hw_bad : IsBadVertex G S w) :
    False := by
  classical
  have hxu_adj : G.Adj x u := ((mem_inNbrs G S u x).mp (by rw [hinu]; simp)).1.symm
  have huy_adj : G.Adj u y := ((mem_inNbrs G S u y).mp (by rw [hinu]; simp)).1
  have hx3 : IsKVertex G 3 x := by
    have hsub : ({u, v, w} : Finset V) ⊆ G.neighborFinset x := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rw [mem_neighborFinset]
      rcases ha with rfl | rfl | rfl
      · exact hxu_adj
      · exact hxv_adj
      · exact hww_adj
    have hle := (isSubcubic_iff_degree_le_three.mp hG.1) x
    have hge : 3 ≤ G.degree x := by
      calc 3 = ({u, v, w} : Finset V).card := by
            rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]), Finset.card_pair hvw]
        _ ≤ (G.neighborFinset x).card := Finset.card_le_card hsub
        _ = G.degree x := card_neighborFinset_eq_degree G x
    exact isKVertex_iff_degree_eq.mpr (by omega)
  have hv2 := adj_two_of_one_saturated hG hmin hx3 hu3.2.1 hxu_adj hxv_adj huv_ne.symm
  have hw2 := adj_two_of_one_saturated hG hmin hx3 hu3.2.1 hxu_adj hww_adj huw_ne.symm
  have hy2 := adj_two_of_one_saturated hG hmin hu3.2.1 hx3 hxu_adj.symm huy_adj hyx
  have hinv := badVertex_two_inNbrs_eq hv_bad hv2 hxS hxv_adj
  have hinw := badVertex_two_inNbrs_eq hw_bad hw2 hxS hww_adj
  let R := ({x, y} : Finset V)
  have hRS : R ⊆ S := by
    intro a ha; simp only [R, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  let S' := (S \ R) ∪ {u, v, w}
  have hind : G.IsIndepSet (S' : Set V) := by
    intro a ha b hb hab
    simp only [S', Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have h_not_S : ∀ {s z : V}, s ∈ S → s ∉ R →
        z ∈ ({u, v, w} : Finset V) → ¬ G.Adj s z := fun {s z} hs hsR hz hadj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzv | hzw
      · rw [hzu] at hadj
        have hm : s ∈ inNbrs G S u := (mem_inNbrs G S u s).mpr ⟨hadj.symm, hs⟩
        rw [hinu, Finset.mem_insert, Finset.mem_singleton] at hm
        apply hsR
        simp only [R, Finset.mem_insert, Finset.mem_singleton]
        exact hm
      · rw [hzv] at hadj
        have hm : s ∈ inNbrs G S v := (mem_inNbrs G S v s).mpr ⟨hadj.symm, hs⟩
        rw [hinv, Finset.mem_singleton] at hm
        exact hsR (by simp [R, hm])
      · rw [hzw] at hadj
        have hm : s ∈ inNbrs G S w := (mem_inNbrs G S w s).mpr ⟨hadj.symm, hs⟩
        rw [hinw, Finset.mem_singleton] at hm
        exact hsR (by simp [R, hm])
    rcases ha with ⟨haS, haR⟩ | rfl | rfl | rfl <;>
      rcases hb with ⟨hbS, hbR⟩ | rfl | rfl | rfl
    · exact hS.1.1 haS hbS hab
    · exact h_not_S haS haR (by simp)
    · exact h_not_S haS haR (by simp)
    · exact h_not_S haS haR (by simp)
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact absurd rfl hab
    · exact hn_uv
    · exact hn_uw
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact fun h ↦ hn_uv h.symm
    · exact absurd rfl hab
    · exact hnadj
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact fun h ↦ hn_uw h.symm
    · exact fun h ↦ hnadj h.symm
    · exact absurd rfl hab
  have hdisj3 : Disjoint S ({u, v, w} : Finset V) := by
    rw [Finset.disjoint_right]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hu3.1
    · exact hvS
    · exact hwS
  have hrep : phiWeight20 G S' + phiWeight20 G R =
      phiWeight20 G S + phiWeight20 G ({u, v, w} : Finset V) :=
    phiWeight20_replace G hRS hdisj3
  have hphiR : phiWeight20 G R ≤ 27 := by
    simp only [R, phiWeight20_def, Finset.sum_pair hyx.symm]
    have h1 := vertexWeight20_le_twenty G x
    have h2 := vertexWeight20_eq_seven_of_two hy2
    omega
  have hphiA3 : phiWeight20 G ({u, v, w} : Finset V) =
      vertexWeight20 G u + vertexWeight20 G v + vertexWeight20 G w := by
    have huv' : u ∉ ({v, w} : Finset V) := by simp [huv_ne, huw_ne]
    simp only [phiWeight20_def, Finset.sum_insert huv', Finset.sum_pair hvw]
    omega
  have hphiu := vertexWeight20_ge_fourteen_of_three hu3.2.1
  have hphiv := vertexWeight20_eq_seven_of_two hv2
  have hphiw := vertexWeight20_eq_seven_of_two hw2
  have hle := hS.1.2 S' hind
  omega

private lemma weakBadThree_diffFather_wlog [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {u v1 w1 x1 y1 : V}
    (hu3 : IsWeakBadThree G S u)
    (hv1S : v1 ∉ S) (hw1S : w1 ∉ S) (hv1w1 : v1 ≠ w1) (huv1 : u ≠ v1) (huw1 : u ≠ w1)
    (hnuv1 : ¬ G.Adj u v1) (hnuw1 : ¬ G.Adj u w1) (hnvw1 : ¬ G.Adj v1 w1)
    (hx1S : x1 ∈ S) (hy1S : y1 ∈ S) (hx1y1 : x1 ≠ y1) (hinu1 : inNbrs G S u = {x1, y1})
    (hxv1 : G.Adj x1 v1) (hyw1 : G.Adj y1 w1) (hnyv1 : ¬ G.Adj y1 v1) (hnxw1 : ¬ G.Adj x1 w1)
    (hv1P : IsP12Vertex G S v1) (hw1P : IsP12Vertex G S w1)
    (hx1_two : IsKVertex G 2 x1) :
    False := by
  classical
  have hv1bad : IsBadVertex G S v1 := isP12Vertex_isBadVertex hv1P
  have hw1bad : IsBadVertex G S w1 := isP12Vertex_isBadVertex hw1P
  have huS : u ∉ S := hu3.1
  have hdisj1 : Disjoint S ({u, v1, w1} : Finset V) := by
    rw [Finset.disjoint_right]
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hphiA1 : phiWeight20 G ({u, v1, w1} : Finset V) =
      vertexWeight20 G u + vertexWeight20 G v1 + vertexWeight20 G w1 := by
    have huv' : u ∉ ({v1, w1} : Finset V) := by simp [huv1, huw1]
    simp only [phiWeight20_def, Finset.sum_insert huv', Finset.sum_pair hv1w1]
    omega
  have hux1 : G.Adj u x1 := ((mem_inNbrs G S u x1).mp (by rw [hinu1]; simp)).1
  have huy1 : G.Adj u y1 := ((mem_inNbrs G S u y1).mp (by rw [hinu1]; simp)).1
  have hv1_struct : (inNbrs G S v1 = {x1} ∧ vertexWeight20 G v1 = 7) ∨
      (∃ z1 : V, z1 ∈ S ∧ z1 ≠ x1 ∧ z1 ≠ y1 ∧ inNbrs G S v1 = {x1, z1} ∧
        G.Adj v1 z1 ∧ IsWeakBadThree G S v1 ∧
        ((IsKVertex G 2 z1 ∧ vertexWeight20 G z1 = 7 ∧ 14 ≤ vertexWeight20 G v1) ∨
         (IsKVertex G 3 z1 ∧ vertexWeight20 G z1 = 20 ∧ vertexWeight20 G v1 = 20))) := by
    have hdv1 : G.degree v1 = 2 ∨ G.degree v1 = 3 := by
      have h1 := hmin v1; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) v1; omega
    rcases hdv1 with hv1_2 | hv1_3
    · exact Or.inl ⟨badVertex_two_inNbrs_eq hv1bad
        (isKVertex_iff_degree_eq.mpr hv1_2) hx1S hxv1,
        vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hv1_2)⟩
    · have hv1_3' := isKVertex_iff_degree_eq.mpr hv1_3
      have hv1_weak : IsWeakBadThree G S v1 := by
        rcases hv1bad with h | h | h
        · exact absurd (h.2.1.2.symm.trans hv1_3'.2) (by omega)
        · exact h
        · obtain ⟨f, hf, hf3⟩ := midBadThree_inNbrs hG hmin hS.1 h
          have hm : x1 ∈ inNbrs G S v1 := (mem_inNbrs G S v1 x1).mpr ⟨hxv1.symm, hx1S⟩
          rw [hf, Finset.mem_singleton] at hm
          rw [← hm] at hf3
          exact absurd (hx1_two.2.symm.trans hf3.2) (by omega)
      obtain ⟨a1, a2, ha12, hinv1⟩ := weakBadThree_inNbrs hv1_weak
      have hm : x1 ∈ inNbrs G S v1 := (mem_inNbrs G S v1 x1).mpr ⟨hxv1.symm, hx1S⟩
      rw [hinv1, Finset.mem_insert, Finset.mem_singleton] at hm
      have hz1_ex : ∃ z1 : V, z1 ≠ x1 ∧ inNbrs G S v1 = {x1, z1} := by
        rcases hm with rfl | rfl
        · exact ⟨a2, ha12.symm, hinv1⟩
        · exact ⟨a1, ha12, by rw [hinv1, Finset.pair_comm]⟩
      obtain ⟨z1, hz1x, hinv1'⟩ := hz1_ex
      have hz1m : z1 ∈ inNbrs G S v1 := by rw [hinv1']; simp
      obtain ⟨hv1z1, hz1S⟩ := (mem_inNbrs G S v1 z1).mp hz1m
      have hz1y : z1 ≠ y1 := fun h ↦ hnyv1 (h ▸ hv1z1.symm)
      have hdz1 : G.degree z1 = 2 ∨ G.degree z1 = 3 := by
        have h1 := hmin z1; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) z1; omega
      refine Or.inr ⟨z1, hz1S, hz1x, hz1y, hinv1', hv1z1, hv1_weak, ?_⟩
      rcases hdz1 with hz1_2 | hz1_3
      · exact Or.inl ⟨isKVertex_iff_degree_eq.mpr hz1_2,
          vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hz1_2),
          vertexWeight20_ge_fourteen_of_three hv1_3'⟩
      · have hz1_3' := isKVertex_iff_degree_eq.mpr hz1_3
        exact Or.inr ⟨hz1_3',
          vertexWeight20_eq_twenty_of_adj_three hz1_3' hv1_3' hv1z1.symm,
          vertexWeight20_eq_twenty_of_adj_three hv1_3' hz1_3' hv1z1⟩
  have hw1_struct : (inNbrs G S w1 = {y1} ∧ vertexWeight20 G w1 = 7) ∨
      (∃ z2 : V, z2 ∈ S ∧ z2 ≠ y1 ∧ z2 ≠ x1 ∧ inNbrs G S w1 = {y1, z2} ∧
        G.Adj w1 z2 ∧ IsWeakBadThree G S w1 ∧
        ((IsKVertex G 2 z2 ∧ vertexWeight20 G z2 = 7 ∧ 14 ≤ vertexWeight20 G w1) ∨
         (IsKVertex G 3 z2 ∧ vertexWeight20 G z2 = 20 ∧ vertexWeight20 G w1 = 20))) := by
    have hdw1 : G.degree w1 = 2 ∨ G.degree w1 = 3 := by
      have h1 := hmin w1; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) w1; omega
    rcases hdw1 with hw1_2 | hw1_3
    · exact Or.inl ⟨badVertex_two_inNbrs_eq hw1bad
        (isKVertex_iff_degree_eq.mpr hw1_2) hy1S hyw1,
        vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hw1_2)⟩
    · have hw1_3' := isKVertex_iff_degree_eq.mpr hw1_3
      have hw1_weak : IsWeakBadThree G S w1 := by
        rcases hw1bad with h | h | h
        · exact absurd (h.2.1.2.symm.trans hw1_3'.2) (by omega)
        · exact h
        · obtain ⟨f, hf, hf3⟩ := midBadThree_inNbrs hG hmin hS.1 h
          have hm : y1 ∈ inNbrs G S w1 := (mem_inNbrs G S w1 y1).mpr ⟨hyw1.symm, hy1S⟩
          rw [hf, Finset.mem_singleton] at hm
          rw [← hm] at hf3
          exact absurd (unique_three_neighbor_of_one_saturated hG hf3 hu3.2.1 hw1_3'
            huy1.symm hyw1) huw1
      obtain ⟨a1, a2, ha12, hinw1⟩ := weakBadThree_inNbrs hw1_weak
      have hm : y1 ∈ inNbrs G S w1 := (mem_inNbrs G S w1 y1).mpr ⟨hyw1.symm, hy1S⟩
      rw [hinw1, Finset.mem_insert, Finset.mem_singleton] at hm
      have hz2_ex : ∃ z2 : V, z2 ≠ y1 ∧ inNbrs G S w1 = {y1, z2} := by
        rcases hm with rfl | rfl
        · exact ⟨a2, ha12.symm, hinw1⟩
        · exact ⟨a1, ha12, by rw [hinw1, Finset.pair_comm]⟩
      obtain ⟨z2, hz2y, hinw1'⟩ := hz2_ex
      have hz2m : z2 ∈ inNbrs G S w1 := by rw [hinw1']; simp
      obtain ⟨hw1z2, hz2S⟩ := (mem_inNbrs G S w1 z2).mp hz2m
      have hz2x : z2 ≠ x1 := fun h ↦ hnxw1 (h ▸ hw1z2.symm)
      have hdz2 : G.degree z2 = 2 ∨ G.degree z2 = 3 := by
        have h1 := hmin z2; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) z2; omega
      refine Or.inr ⟨z2, hz2S, hz2y, hz2x, hinw1', hw1z2, hw1_weak, ?_⟩
      rcases hdz2 with hz2_2 | hz2_3
      · exact Or.inl ⟨isKVertex_iff_degree_eq.mpr hz2_2,
          vertexWeight20_eq_seven_of_two (isKVertex_iff_degree_eq.mpr hz2_2),
          vertexWeight20_ge_fourteen_of_three hw1_3'⟩
      · have hz2_3' := isKVertex_iff_degree_eq.mpr hz2_3
        exact Or.inr ⟨hz2_3',
          vertexWeight20_eq_twenty_of_adj_three hz2_3' hw1_3' hw1z2.symm,
          vertexWeight20_eq_twenty_of_adj_three hw1_3' hz2_3' hw1z2⟩
  let R1 := inNbrs G S v1 ∪ inNbrs G S w1
  have hR1S : R1 ⊆ S := fun a ha ↦ by
    rcases Finset.mem_union.mp ha with h | h
    · exact ((mem_inNbrs G S v1 a).mp h).2
    · exact ((mem_inNbrs G S w1 a).mp h).2
  let S1 := (S \ R1) ∪ {u, v1, w1}
  have hS1_ind : G.IsIndepSet (S1 : Set V) := by
    intro a ha b hb hab
    simp only [S1, Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have h_not_S : ∀ {s z : V}, s ∈ S → s ∉ R1 →
        z ∈ ({u, v1, w1} : Finset V) → ¬ G.Adj s z := fun {s z} hs hsR hz hadj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzv1 | hzw1
      · rw [hzu] at hadj
        have hm : s ∈ inNbrs G S u := (mem_inNbrs G S u s).mpr ⟨hadj.symm, hs⟩
        rw [hinu1, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hsR (Finset.mem_union_left _ ((mem_inNbrs G S v1 s).mpr ⟨hxv1.symm, hs⟩))
        · exact hsR (Finset.mem_union_right _ ((mem_inNbrs G S w1 s).mpr ⟨hyw1.symm, hs⟩))
      · rw [hzv1] at hadj
        exact hsR (Finset.mem_union_left _ ((mem_inNbrs G S v1 s).mpr ⟨hadj.symm, hs⟩))
      · rw [hzw1] at hadj
        exact hsR (Finset.mem_union_right _ ((mem_inNbrs G S w1 s).mpr ⟨hadj.symm, hs⟩))
    rcases ha with ⟨haS, haR⟩ | rfl | rfl | rfl <;>
      rcases hb with ⟨hbS, hbR⟩ | rfl | rfl | rfl
    · exact hS.1.1 haS hbS hab
    · exact h_not_S haS haR (by simp)
    · exact h_not_S haS haR (by simp)
    · exact h_not_S haS haR (by simp)
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact absurd rfl hab
    · exact hnuv1
    · exact hnuw1
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact fun h ↦ hnuv1 h.symm
    · exact absurd rfl hab
    · exact hnvw1
    · exact fun h ↦ h_not_S hbS hbR (by simp) h.symm
    · exact fun h ↦ hnuw1 h.symm
    · exact fun h ↦ hnvw1 h.symm
    · exact absurd rfl hab
  have hphix1 : vertexWeight20 G x1 = 7 := vertexWeight20_eq_seven_of_two hx1_two
  have hphiu : 14 ≤ vertexWeight20 G u := vertexWeight20_ge_fourteen_of_three hu3.2.1
  have hphiy1 : vertexWeight20 G y1 ≤ 20 := vertexWeight20_le_twenty G y1
  have hR1_sub : R1 ⊆ ({x1, y1} : Finset V) ∪ (inNbrs G S v1 \ {x1}) ∪
      (inNbrs G S w1 \ {y1}) := by
    intro a ha
    simp only [R1, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at ha ⊢
    rcases ha with h | h
    · by_cases hax : a = x1
      · left; left; left; exact hax
      · left; right; exact ⟨h, hax⟩
    · by_cases hay : a = y1
      · left; left; right; exact hay
      · right; exact ⟨h, hay⟩
  have hphiR1_le : phiWeight20 G R1 ≤
      vertexWeight20 G x1 + vertexWeight20 G y1 +
        phiWeight20 G (inNbrs G S v1 \ {x1}) + phiWeight20 G (inNbrs G S w1 \ {y1}) := by
    have h1 : phiWeight20 G R1 ≤
        phiWeight20 G (({x1, y1} : Finset V) ∪ (inNbrs G S v1 \ {x1}) ∪
          (inNbrs G S w1 \ {y1})) :=
      Finset.sum_le_sum_of_subset hR1_sub
    have hu1 := Finset.sum_union_inter
      (s₁ := ({x1, y1} : Finset V) ∪ (inNbrs G S v1 \ {x1}))
      (s₂ := inNbrs G S w1 \ {y1}) (f := vertexWeight20 G)
    have hu2 := Finset.sum_union_inter
      (s₁ := ({x1, y1} : Finset V))
      (s₂ := inNbrs G S v1 \ {x1}) (f := vertexWeight20 G)
    have h3 : phiWeight20 G ({x1, y1} : Finset V) =
        vertexWeight20 G x1 + vertexWeight20 G y1 := by
      simp only [phiWeight20_def, Finset.sum_pair hx1y1]
    simp only [phiWeight20_def] at h1 h3 ⊢
    omega
  change phiWeight20 G R1 ≤ _ at hphiR1_le
  have h_three_in_R_not_weak : ∀ {R' : Finset V} {z t : V},
      R' ⊆ S → z ∈ R' → t ∈ ({u, v1, w1} : Finset V) →
      IsKVertex G 3 z → IsKVertex G 3 t → G.Adj z t →
      (∀ q : V, q ∈ ({u, v1, w1} : Finset V) → q ≠ t → ¬ G.Adj z q) →
      ¬ IsWeakBadThree G ((S \ R') ∪ {u, v1, w1}) z := by
    intro R' z t hR'S hzR htA hz3 ht3 hzt hzq hwk
    have hzS : z ∈ S := hR'S hzR
    have hz_deg : G.degree z = 3 := isKVertex_iff_degree_eq.mp hz3
    have hsum := inNbrs_card_add_complNbrs_card G ((S \ R') ∪ {u, v1, w1}) z
    have hin_eq : inNbrs G ((S \ R') ∪ {u, v1, w1}) z = {t} := by
      ext q
      simp only [mem_inNbrs, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨fun ⟨hzq', hqS'⟩ ↦ ?_, fun hq ↦ hq ▸ ⟨hzt, Or.inr htA⟩⟩
      rcases hqS' with ⟨hqS, _⟩ | hqA
      · exact absurd hzq' (hS.1.1 hzS hqS (fun h ↦ G.loopless.irrefl z (h ▸ hzq')))
      · by_contra hqt
        exact hzq q hqA hqt hzq'
    rw [hin_eq, Finset.card_singleton] at hsum
    have hc1 := hwk.2.2
    omega
  have htheta_drop : ∀ {R' : Finset V},
      R' ⊆ S →
      IsWeakBadThree G S v1 →
      (∀ a : V, a ∈ R' → a ≠ y1 → ¬ IsWeakBadThree G ((S \ R') ∪ {u, v1, w1}) a) →
      (∀ a : V, a ∉ S → a ∉ ({u, v1, w1} : Finset V) → IsKVertex G 3 a →
        ∀ r ∈ R', ¬ G.Adj a r) →
      thetaCount G ((S \ R') ∪ {u, v1, w1}) < thetaCount G S := by
    intro R' _ hv1_wk hR'no hnoR'
    set S' := (S \ R') ∪ {u, v1, w1}
    have hsub : (Finset.univ.filter fun a ↦ IsWeakBadThree G S' a) ⊆
        insert y1 ((Finset.univ.filter fun a ↦ IsWeakBadThree G S a) \ {u, v1}) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      by_cases hay : a = y1
      · exact Or.inl hay
      · refine Or.inr ⟨?_, ?_⟩
        · by_cases haS : a ∈ S
          · have haR' : a ∈ R' := by
              by_contra ha_not
              exact ha.1 (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haS, ha_not⟩))
            exact absurd ha (hR'no a haR' hay)
          · have haA : a ∉ ({u, v1, w1} : Finset V) := fun hm ↦
              ha.1 (Finset.mem_union_right _ hm)
            have hsub_compl : complNbrs G S' a ⊆ complNbrs G S a := by
              intro b hb
              simp only [mem_complNbrs, S', Finset.mem_union, Finset.mem_sdiff] at hb ⊢
              exact ⟨hb.1, fun hbS ↦ hb.2 (Or.inl ⟨hbS, fun hbR ↦
                hnoR' a haS haA ha.2.1 b hbR hb.1⟩)⟩
            have hge1 : 1 ≤ (complNbrs G S a).card := by
              calc 1 = (complNbrs G S' a).card := ha.2.2.symm
                _ ≤ (complNbrs G S a).card := Finset.card_le_card hsub_compl
            have hle2 : (complNbrs G S a).card ≤ 2 := complNbrs_card_le_two hG hmin hS.1 haS
            by_cases hc1 : (complNbrs G S a).card = 1
            · exact ⟨haS, ha.2.1, hc1⟩
            · have ha_mid : IsMidBadThree G S a := ⟨haS, ha.2.1, by omega⟩
              obtain ⟨b1, b2, _, _, hset_ab, hb1_2, hb2_2, _, _⟩ :=
                midBadThree_complNbrs hG hmin hS.1 ha_mid
              have hsub_compl' : complNbrs G S a ⊆ complNbrs G S' a := by
                intro b hb
                have hb2 : IsKVertex G 2 b := by
                  rw [hset_ab, Finset.mem_insert, Finset.mem_singleton] at hb
                  rcases hb with rfl | rfl
                  · exact hb1_2.2.1
                  · exact hb2_2.2.1
                simp only [mem_complNbrs, S', Finset.mem_union, Finset.mem_sdiff,
                  Finset.mem_insert, Finset.mem_singleton] at hb ⊢
                refine ⟨hb.1, ?_⟩
                rintro (⟨hbS', _⟩ | rfl | rfl | rfl)
                · exact hb.2 hbS'
                · exact absurd (hb2.2.symm.trans hu3.2.1.2) (by omega)
                · exact absurd (hb2.2.symm.trans hv1_wk.2.1.2) (by omega)
                · rcases hw1P with hw1_wk | ⟨hw1_two, hnot_mid⟩
                  · exact absurd (hb2.2.symm.trans hw1_wk.2.1.2) (by omega)
                  · have ha_eq : a = badNbr G S b :=
                      eq_badNbr_of_adj_notMem hw1_two.2.2 hb.1.symm haS
                    exact hnot_mid (ha_eq ▸ ha_mid)
              have heq_c : (complNbrs G S' a).card = (complNbrs G S a).card :=
                le_antisymm (Finset.card_le_card hsub_compl) (Finset.card_le_card hsub_compl')
              have hc1' := ha.2.2
              omega
        · intro huv_mem
          rcases huv_mem with rfl | rfl
          · exact ha.1 (Finset.mem_union_right _ (by simp))
          · exact ha.1 (Finset.mem_union_right _ (by simp))
    have hu_mem : u ∈ (Finset.univ.filter fun a ↦ IsWeakBadThree G S a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu3⟩
    have hv1_mem : v1 ∈ (Finset.univ.filter fun a ↦ IsWeakBadThree G S a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1_wk⟩
    have hpair_sub : ({u, v1} : Finset V) ⊆
        (Finset.univ.filter fun a ↦ IsWeakBadThree G S a) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have hcard_pair : ({u, v1} : Finset V).card = 2 := Finset.card_pair huv1
    have hge2 : 2 ≤ thetaCount G S := by
      rw [thetaCount_def]
      calc 2 = ({u, v1} : Finset V).card := hcard_pair.symm
        _ ≤ (Finset.univ.filter fun a ↦ IsWeakBadThree G S a).card :=
          Finset.card_le_card hpair_sub
    have hcard_sdiff : ((Finset.univ.filter fun a ↦ IsWeakBadThree G S a) \ {u, v1}).card =
        thetaCount G S - 2 := by
      rw [Finset.card_sdiff_of_subset hpair_sub, hcard_pair, thetaCount_def]
    have hlt : thetaCount G S' < thetaCount G S := by
      rw [thetaCount_def]
      calc (Finset.univ.filter fun a ↦ IsWeakBadThree G S' a).card
          ≤ (insert y1 ((Finset.univ.filter fun a ↦ IsWeakBadThree G S a) \ {u, v1})).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.univ.filter fun a ↦ IsWeakBadThree G S a) \ {u, v1}).card + 1 :=
            Finset.card_insert_le _ _
        _ < thetaCount G S := by omega
    exact hlt
  have hrep : phiWeight20 G S1 + phiWeight20 G R1 =
      phiWeight20 G S + phiWeight20 G ({u, v1, w1} : Finset V) :=
    phiWeight20_replace G hR1S hdisj1
  have hphiR1_eq : phiWeight20 G R1 = ∑ v ∈ R1, vertexWeight20 G v := phiWeight20_def G R1
  have hle := hS.1.2 S1 hS1_ind
  have hy1_eq7_of_w1_three : IsWeakBadThree G S w1 → vertexWeight20 G y1 = 7 := by
    intro hw1_wk
    have hy1_2' : IsKVertex G 2 y1 := by
      have h1 := hmin y1; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) y1
      by_contra hnot2
      have hdeg_ne2 : G.degree y1 ≠ 2 := fun h2' ↦ hnot2 (isKVertex_iff_degree_eq.mpr h2')
      have hy1_3 : IsKVertex G 3 y1 := isKVertex_iff_degree_eq.mpr (by omega)
      exact huw1 (unique_three_neighbor_of_one_saturated hG hy1_3 hu3.2.1 hw1_wk.2.1
        huy1.symm hyw1)
    exact vertexWeight20_eq_seven_of_two hy1_2'
  rcases hv1_struct with ⟨hinv1_eq, hphiv1⟩ |
      ⟨z1, hz1S, hz1x, hz1y, hinv1_eq, hv1z1, hv1_wk, hz1_cases⟩
  · have hdiff_v1 : inNbrs G S v1 \ {x1} = ∅ := by simp [hinv1_eq]
    rcases hw1_struct with ⟨hinw1_eq, hphiw1⟩ |
        ⟨z2, hz2S, hz2y, hz2x, hinw1_eq, hw1z2, hw1_wk, hz2_cases⟩
    · have hdiff_w1 : inNbrs G S w1 \ {y1} = ∅ := by simp [hinw1_eq]
      simp only [hdiff_v1, hdiff_w1, phiWeight20_def, Finset.sum_empty] at hphiR1_le
      omega
    · have hy1_w7 := hy1_eq7_of_w1_three hw1_wk
      have hdiff_w1 : inNbrs G S w1 \ {y1} = {z2} := by
        ext a
        simp only [hinw1_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨h, ha⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, h ▸ hz2y⟩⟩
        rcases h with rfl | rfl
        · exact absurd rfl ha
        · rfl
      simp only [hdiff_v1, hdiff_w1, phiWeight20_def, Finset.sum_empty, Finset.sum_singleton]
        at hphiR1_le
      rcases hz2_cases with ⟨_, hz2_w, hw1_w⟩ | ⟨_, hz2_w, hw1_w⟩ <;> omega
  · have hdiff_v1 : inNbrs G S v1 \ {x1} = {z1} := by
      ext a
      simp only [hinv1_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨h, ha⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, h ▸ hz1x⟩⟩
      rcases h with rfl | rfl
      · exact absurd rfl ha
      · rfl
    rcases hz1_cases with ⟨_, hz1_w, hv1_w⟩ | ⟨hz1_3, hz1_w, hv1_w⟩
    · rcases hw1_struct with ⟨hinw1_eq, hphiw1⟩ |
          ⟨z2, hz2S, hz2y, hz2x, hinw1_eq, hw1z2, hw1_wk, hz2_cases⟩
      · have hdiff_w1 : inNbrs G S w1 \ {y1} = ∅ := by simp [hinw1_eq]
        simp only [hdiff_v1, hdiff_w1, phiWeight20_def, Finset.sum_empty, Finset.sum_singleton]
          at hphiR1_le
        omega
      · have hy1_w7 := hy1_eq7_of_w1_three hw1_wk
        have hdiff_w1 : inNbrs G S w1 \ {y1} = {z2} := by
          ext a
          simp only [hinw1_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨h, ha⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, h ▸ hz2y⟩⟩
          rcases h with rfl | rfl
          · exact absurd rfl ha
          · rfl
        simp only [hdiff_v1, hdiff_w1, phiWeight20_def, Finset.sum_singleton] at hphiR1_le
        rcases hz2_cases with ⟨_, hz2_w, hw1_w⟩ | ⟨_, hz2_w, hw1_w⟩ <;> omega
    · rcases hw1_struct with ⟨hinw1_eq, hphiw1⟩ |
          ⟨z2, hz2S, hz2y, hz2x, hinw1_eq, hw1z2, hw1_wk, hz2_cases⟩
      · have hdiff_w1 : inNbrs G S w1 \ {y1} = ∅ := by simp [hinw1_eq]
        simp only [hdiff_v1, hdiff_w1, phiWeight20_def, Finset.sum_empty, Finset.sum_singleton]
          at hphiR1_le
        by_cases hy1_7 : vertexWeight20 G y1 = 7
        · omega
        · have hy1_3 : IsKVertex G 3 y1 := by
            have h1 := hmin y1; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) y1
            by_contra hnot3
            have hdeg_ne3 : G.degree y1 ≠ 3 := fun h3 ↦ hnot3 (isKVertex_iff_degree_eq.mpr h3)
            have := vertexWeight20_eq_seven_of_two
              ((isKVertex_iff_degree_eq (G := G) (v := y1)).mpr (by omega))
            omega
          have hy1_eq20 : vertexWeight20 G y1 = 20 :=
            vertexWeight20_eq_twenty_of_adj_three hy1_3 hu3.2.1 huy1.symm
          have hu_eq20 : vertexWeight20 G u = 20 :=
            vertexWeight20_eq_twenty_of_adj_three hu3.2.1 hy1_3 huy1
          have hphi_eq : phiWeight20 G S1 = phiWeight20 G S := by omega
          have hS1_max : IsMaxWeightIndepSet G S1 :=
            ⟨hS1_ind, fun T hT ↦ by have := hS.1.2 T hT; omega⟩
          have hR1_eq : R1 = {x1, y1, z1} := by
            ext a
            simp only [R1, hinv1_eq, hinw1_eq, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            tauto
          have htheta_lt : thetaCount G S1 < thetaCount G S := by
            refine htheta_drop hR1S hv1_wk ?_ ?_
            · intro a haR hay hwk
              rw [hR1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at haR
              rcases haR with hax | hay' | haz1
              · rw [hax] at hwk
                exact absurd (hwk.2.1.2.symm.trans hx1_two.2) (by omega)
              · exact hay hay'
              · rw [haz1] at hwk
                refine h_three_in_R_not_weak hR1S
                  (by rw [hR1_eq]; simp) (by simp) hz1_3 hv1_wk.2.1 hv1z1.symm ?_ hwk
                intro q hq hqv hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with hqu | hqv' | hqw
                · rw [hqu] at hadj
                  have hm : z1 ∈ inNbrs G S u := (mem_inNbrs G S u z1).mpr ⟨hadj.symm, hz1S⟩
                  rw [hinu1, Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with hzx | hzy
                  · exact hz1x hzx
                  · exact hz1y hzy
                · exact hqv hqv'
                · rw [hqw] at hadj
                  have hm : z1 ∈ inNbrs G S w1 := (mem_inNbrs G S w1 z1).mpr ⟨hadj.symm, hz1S⟩
                  rw [hinw1_eq, Finset.mem_singleton] at hm
                  exact hz1y hm
            · intro a haS haA ha3 r hr har
              rw [hR1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with hrx | hry | hrz1
              · rw [hrx] at har
                have hsub : ({u, v1, a} : Finset V) ⊆ G.neighborFinset x1 := by
                  intro b hb
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                  rw [mem_neighborFinset]
                  rcases hb with hbu | hbv1 | hba
                  · rw [hbu]; exact hux1.symm
                  · rw [hbv1]; exact ((mem_inNbrs G S v1 x1).mp (by rw [hinv1_eq]; simp)).1.symm
                  · rw [hba]; exact har.symm
                have hua : u ≠ a := fun h ↦ haA (by simp [h])
                have hv1a : v1 ≠ a := fun h ↦ haA (by simp [h])
                have hle3 : 3 ≤ G.degree x1 := by
                  calc 3 = ({u, v1, a} : Finset V).card := by
                        rw [Finset.card_insert_of_notMem (by simp [huv1, hua]),
                          Finset.card_pair hv1a]
                    _ ≤ (G.neighborFinset x1).card := Finset.card_le_card hsub
                    _ = G.degree x1 := card_neighborFinset_eq_degree G x1
                have hdx2 : G.degree x1 = 2 := isKVertex_iff_degree_eq.mp hx1_two
                omega
              · rw [hry] at har
                have hua : a ≠ u := fun h ↦ haA (by simp [h])
                exact hua (unique_three_neighbor_of_one_saturated hG hy1_3 ha3 hu3.2.1
                  har.symm huy1.symm)
              · rw [hrz1] at har
                have hv1a : a ≠ v1 := fun h ↦ haA (by simp [h])
                exact hv1a (unique_three_neighbor_of_one_saturated hG hz1_3 ha3 hv1_wk.2.1
                  har.symm hv1z1.symm)
          have htheta_le := hS.2 S1 hS1_max
          omega
      · have hy1_w7 := hy1_eq7_of_w1_three hw1_wk
        have hy1_2' : IsKVertex G 2 y1 := by
          have h1 := hmin y1; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) y1
          by_contra hnot2
          have hdeg_ne2 : G.degree y1 ≠ 2 := fun h2' ↦ hnot2 (isKVertex_iff_degree_eq.mpr h2')
          have hy1_3 : IsKVertex G 3 y1 := isKVertex_iff_degree_eq.mpr (by omega)
          exact huw1 (unique_three_neighbor_of_one_saturated hG hy1_3 hu3.2.1 hw1_wk.2.1
            huy1.symm hyw1)
        have hdiff_w1 : inNbrs G S w1 \ {y1} = {z2} := by
          ext a
          simp only [hinw1_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨h, ha⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, h ▸ hz2y⟩⟩
          rcases h with rfl | rfl
          · exact absurd rfl ha
          · rfl
        simp only [hdiff_v1, hdiff_w1, phiWeight20_def, Finset.sum_singleton] at hphiR1_le
        rcases hz2_cases with ⟨_, hz2_w, hw1_w⟩ | ⟨hz2_3, hz2_w, hw1_w⟩
        · omega
        · have hz1z2 : z1 ≠ z2 := fun h ↦ by
            subst h
            exact hv1w1 (unique_three_neighbor_of_one_saturated hG hz1_3 hv1_wk.2.1 hw1_wk.2.1
              hv1z1.symm hw1z2.symm)
          by_cases hstrict : phiWeight20 G S < phiWeight20 G S1
          · omega
          · have hphi_eq : phiWeight20 G S1 = phiWeight20 G S := by omega
            have hS1_max : IsMaxWeightIndepSet G S1 :=
              ⟨hS1_ind, fun T hT ↦ by have := hS.1.2 T hT; omega⟩
            have hR1_eq : R1 = {x1, y1, z1, z2} := by
              ext a
              simp only [R1, hinv1_eq, hinw1_eq, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]
              tauto
            have htheta_lt : thetaCount G S1 < thetaCount G S := by
              refine htheta_drop hR1S hv1_wk ?_ ?_
              · intro a haR hay hwk
                rw [hR1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
                  Finset.mem_singleton] at haR
                rcases haR with hax | hay' | haz1 | haz2
                · rw [hax] at hwk
                  exact absurd (hwk.2.1.2.symm.trans hx1_two.2) (by omega)
                · exact hay hay'
                · rw [haz1] at hwk
                  refine h_three_in_R_not_weak hR1S
                    (by rw [hR1_eq]; simp) (by simp) hz1_3 hv1_wk.2.1 hv1z1.symm ?_ hwk
                  intro q hq hqv hadj
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with hqu | hqv' | hqw
                  · rw [hqu] at hadj
                    have hm : z1 ∈ inNbrs G S u := (mem_inNbrs G S u z1).mpr ⟨hadj.symm, hz1S⟩
                    rw [hinu1, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with hzx | hzy
                    · exact hz1x hzx
                    · exact hz1y hzy
                  · exact hqv hqv'
                  · rw [hqw] at hadj
                    have hm : z1 ∈ inNbrs G S w1 := (mem_inNbrs G S w1 z1).mpr ⟨hadj.symm, hz1S⟩
                    rw [hinw1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with hzy | hzz2
                    · exact hz1y hzy
                    · exact hz1z2 hzz2
                · rw [haz2] at hwk
                  refine h_three_in_R_not_weak hR1S
                    (by rw [hR1_eq]; simp) (by simp) hz2_3 hw1_wk.2.1 hw1z2.symm ?_ hwk
                  intro q hq hqw hadj
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with hqu | hqv' | hqw'
                  · rw [hqu] at hadj
                    have hm : z2 ∈ inNbrs G S u := (mem_inNbrs G S u z2).mpr ⟨hadj.symm, hz2S⟩
                    rw [hinu1, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with hzx | hzy
                    · exact hz2x hzx
                    · exact hz2y hzy
                  · rw [hqv'] at hadj
                    have hm : z2 ∈ inNbrs G S v1 := (mem_inNbrs G S v1 z2).mpr ⟨hadj.symm, hz2S⟩
                    rw [hinv1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with hzx | hzz1
                    · exact hz2x hzx
                    · exact hz1z2 hzz1.symm
                  · exact hqw hqw'
              · intro a haS haA ha3 r hr har
                rw [hR1_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
                  Finset.mem_singleton] at hr
                rcases hr with hrx | hry | hrz1 | hrz2
                · rw [hrx] at har
                  have hsub : ({u, v1, a} : Finset V) ⊆ G.neighborFinset x1 := by
                    intro b hb
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                    rw [mem_neighborFinset]
                    rcases hb with hbu | hbv1 | hba
                    · rw [hbu]; exact hux1.symm
                    · rw [hbv1]; exact ((mem_inNbrs G S v1 x1).mp (by rw [hinv1_eq]; simp)).1.symm
                    · rw [hba]; exact har.symm
                  have hua : u ≠ a := fun h ↦ haA (by simp [h])
                  have hv1a : v1 ≠ a := fun h ↦ haA (by simp [h])
                  have hle3 : 3 ≤ G.degree x1 := by
                    calc 3 = ({u, v1, a} : Finset V).card := by
                          rw [Finset.card_insert_of_notMem (by simp [huv1, hua]),
                            Finset.card_pair hv1a]
                      _ ≤ (G.neighborFinset x1).card := Finset.card_le_card hsub
                      _ = G.degree x1 := card_neighborFinset_eq_degree G x1
                  have hdx2 : G.degree x1 = 2 := isKVertex_iff_degree_eq.mp hx1_two
                  omega
                · rw [hry] at har
                  have hsub : ({u, w1, a} : Finset V) ⊆ G.neighborFinset y1 := by
                    intro b hb
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                    rw [mem_neighborFinset]
                    rcases hb with hbu | hbw1 | hba
                    · rw [hbu]; exact huy1.symm
                    · rw [hbw1]; exact ((mem_inNbrs G S w1 y1).mp (by rw [hinw1_eq]; simp)).1.symm
                    · rw [hba]; exact har.symm
                  have hua : u ≠ a := fun h ↦ haA (by simp [h])
                  have hw1a : w1 ≠ a := fun h ↦ haA (by simp [h])
                  have hle3 : 3 ≤ G.degree y1 := by
                    calc 3 = ({u, w1, a} : Finset V).card := by
                          rw [Finset.card_insert_of_notMem (by simp [huw1, hua]),
                            Finset.card_pair hw1a]
                      _ ≤ (G.neighborFinset y1).card := Finset.card_le_card hsub
                      _ = G.degree y1 := card_neighborFinset_eq_degree G y1
                  have hdy2 : G.degree y1 = 2 := isKVertex_iff_degree_eq.mp hy1_2'
                  omega
                · rw [hrz1] at har
                  have hv1a : a ≠ v1 := fun h ↦ haA (by simp [h])
                  exact hv1a (unique_three_neighbor_of_one_saturated hG hz1_3 ha3 hv1_wk.2.1
                    har.symm hv1z1.symm)
                · rw [hrz2] at har
                  have hw1a : a ≠ w1 := fun h ↦ haA (by simp [h])
                  exact hw1a (unique_three_neighbor_of_one_saturated hG hz2_3 ha3 hw1_wk.2.1
                    har.symm hw1z2.symm)
            have htheta_le := hS.2 S1 hS1_max
            omega

/-- **Claim 1.2, Part 2 (sharp repaired form)**: any two distinct bad siblings
`v ≠ w` of a bad vertex `u` lying on maximal paths of type $\mathcal{P}_1$ or $\mathcal{P}_2$
are adjacent (`G.Adj v w`). In particular, a bad `2`-vertex has at most one non-adjacent bad
sibling, and any two distinct bad siblings of a weak bad `3`-vertex not on a $\mathcal{P}_3$ path
form a $\mathcal{P}_1$ path in $G[\overline{S}]$. -/
theorem badSibling_adj_of_ne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {u v w : V}
    (hu : IsBadVertex G S u) (hv : IsBadSibling G S u v) (hw : IsBadSibling G S u w)
    (hvP : IsP12Vertex G S v) (hwP : IsP12Vertex G S w)
    (hvw : v ≠ w) :
    G.Adj v w := by
  classical
  rcases hu with hu2 | hu3 | hu_mid
  · exact badTwo_badSibling_adj_of_ne hG hmin hS hu2 hv hw hvw
  · by_contra hnadj
    obtain ⟨⟨huS, hvS, huv_ne, hn_uv, xv, ⟨hxvS, _, hxv_adj⟩, ⟨_, _, hvv_adj⟩⟩, hv_bad⟩ := hv
    obtain ⟨⟨_, hwS, huw_ne, hn_uw, xw, ⟨hxwS, _, hxw_adj⟩, ⟨_, _, hww_adj⟩⟩, hw_bad⟩ := hw
    obtain ⟨f1, f2, hf12, hinu⟩ := weakBadThree_inNbrs hu3
    have hxv_mem : xv ∈ inNbrs G S u := (mem_inNbrs G S u xv).mpr ⟨hxv_adj.symm, hxvS⟩
    have hxw_mem : xw ∈ inNbrs G S u := (mem_inNbrs G S u xw).mpr ⟨hxw_adj.symm, hxwS⟩
    simp only [hinu, Finset.mem_insert, Finset.mem_singleton] at hxv_mem hxw_mem
    by_cases hsame : xv = xw
    · subst hsame
      have hy_ex : ∃ y : V, y ≠ xv ∧ inNbrs G S u = {xv, y} := by
        rcases hxv_mem with rfl | rfl
        · exact ⟨f2, hf12.symm, hinu⟩
        · exact ⟨f1, hf12, by rw [hinu, Finset.pair_comm]⟩
      obtain ⟨y, hyx, hinu'⟩ := hy_ex
      have hyS : y ∈ S := ((mem_inNbrs G S u y).mp (by rw [hinu']; simp)).2
      exact weakBadThree_sameFather_badSiblings_adj hG hmin hS hu3 hvS hwS huv_ne huw_ne hvw
        hn_uv hn_uw hnadj hxvS hyS hyx hinu' hvv_adj hww_adj hv_bad hw_bad
    · have hinu_pair : inNbrs G S u = {xv, xw} := by
        ext a
        rw [hinu]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hxv_mem with h1 | h1 <;> rcases hxw_mem with h2 | h2
        · exact absurd (h1.trans h2.symm) hsame
        · subst h1 h2; tauto
        · subst h1 h2; tauto
        · exact absurd (h1.trans h2.symm) hsame
      have hnxw_v : ¬ G.Adj xw v := fun hadj ↦
        weakBadThree_sameFather_badSiblings_adj hG hmin hS hu3 hvS hwS huv_ne huw_ne hvw
          hn_uv hn_uw hnadj hxwS hxvS hsame
          (by rw [hinu_pair, Finset.pair_comm]) hadj hww_adj hv_bad hw_bad
      have hnxv_w : ¬ G.Adj xv w := fun hadj ↦
        weakBadThree_sameFather_badSiblings_adj hG hmin hS hu3 hvS hwS huv_ne huw_ne hvw
          hn_uv hn_uw hnadj hxvS hxwS (Ne.symm hsame)
          hinu_pair hvv_adj hadj hv_bad hw_bad
      have hxv_deg : G.degree xv = 2 ∨ G.degree xv = 3 := by
        have h1 := hmin xv; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) xv; omega
      rcases hxv_deg with hxv2 | hxv3
      · exact weakBadThree_diffFather_wlog hG hmin hS hu3 hvS hwS hvw huv_ne huw_ne
          hn_uv hn_uw hnadj hxvS hxwS hsame hinu_pair hvv_adj hww_adj hnxw_v hnxv_w
          hvP hwP (isKVertex_iff_degree_eq.mpr hxv2)
      · have hxw2 : IsKVertex G 2 xw :=
          adj_two_of_one_saturated hG hmin hu3.2.1 (isKVertex_iff_degree_eq.mpr hxv3)
            hxv_adj.symm hxw_adj.symm (Ne.symm hsame)
        exact weakBadThree_diffFather_wlog hG hmin hS hu3 hwS hvS hvw.symm huw_ne huv_ne
          hn_uw hn_uv (fun h ↦ hnadj h.symm) hxwS hxvS (Ne.symm hsame)
          (by rw [hinu_pair, Finset.pair_comm]) hww_adj hvv_adj hnxv_w hnxw_v
          hwP hvP hxw2
  · exact absurd ⟨v, hv⟩ (midBadThree_no_badSibling hG hmin hS.1 hu_mid)

/-- **Claim 1.2, Corollary (bad `2`-vertices)**: any two non-adjacent bad
siblings of a bad `2`-vertex coincide. -/
theorem badTwo_at_most_one_nonadj_badSibling [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {u v w : V}
    (hu : IsBadTwo G S u) (hv : IsBadSibling G S u v) (hw : IsBadSibling G S u w)
    (hvP : IsP12Vertex G S v) (hwP : IsP12Vertex G S w)
    (hnadj : ¬ G.Adj v w) :
    v = w := by
  by_contra hvw
  exact hnadj (badSibling_adj_of_ne hG hmin hS (Or.inl hu) hv hw hvP hwP hvw)

/-- **Claim 1.2, Corollary (weak bad `3`-vertices)**: any two distinct bad
siblings of a weak bad `3`-vertex not on a $\mathcal{P}_3$ path are adjacent. -/
theorem weakBadThree_badSiblings_adj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {u v w : V}
    (hu : IsWeakBadThree G S u) (hv : IsBadSibling G S u v) (hw : IsBadSibling G S u w)
    (hvP : IsP12Vertex G S v) (hwP : IsP12Vertex G S w)
    (hvw : v ≠ w) :
    G.Adj v w :=
  badSibling_adj_of_ne hG hmin hS (Or.inr (Or.inl hu)) hv hw hvP hwP hvw

end Claim12

end Papers.arxiv_2407_07424
