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

public import Papers.arxiv_2407_07424.OneSaturatedClaims13to15

/-!
# Theorem 1: `(1, 1, 3, 3)`-Packing Coloring of `1`-Saturated Subcubic Graphs

This module completes the formalization of Section 2 of Maidoun Mortada and Olivier Togni,
*Further Results and Questions on $S$-Packing Coloring of Subcubic Graphs* (`arXiv:2407.07424`,
*Discrete Mathematics*, 2025), proving Theorem 1: every finite `1`-saturated
subcubic graph is `(1, 1, 3, 3)`-packing colorable
(`isPackingColorable_one_one_three_three_of_isSaturatedSubcubic_one`).
-/

@[expose] public section

namespace Papers.arxiv_2407_07424

open SimpleGraph
/-! ### 6. Theorem 1: `(1, 1, 3, 3)`-Packing Coloring of `1`-Saturated Graphs -/

section Theorem1

variable {V : Type*}

private lemma exists_isOptimalIndepSet [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsOptimalIndepSet G S := by
  classical
  let indepSets := Finset.univ.filter fun T : Finset V ↦ G.IsIndepSet (T : Set V)
  have hne0 : indepSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let maxPhi := indepSets.sup (phiWeight20 G)
  let maxSets := indepSets.filter fun T : Finset V ↦ phiWeight20 G T = maxPhi
  obtain ⟨T0, hT0mem, hT0eq⟩ := Finset.exists_mem_eq_sup indepSets hne0 (phiWeight20 G)
  have hne1 : maxSets.Nonempty :=
    ⟨T0, Finset.mem_filter.mpr ⟨hT0mem, hT0eq.symm⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image maxSets (thetaCount G) hne1
  obtain ⟨hSindep_mem, hSphi⟩ := Finset.mem_filter.mp hSmem
  have hSind : G.IsIndepSet (S : Set V) := (Finset.mem_filter.mp hSindep_mem).2
  have hSmax : IsMaxWeightIndepSet G S := by
    refine ⟨hSind, fun T hT ↦ ?_⟩
    have hTmem : T ∈ indepSets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
    rw [hSphi]
    exact Finset.le_sup (f := phiWeight20 G) hTmem
  refine ⟨S, hSmax, fun T hT ↦ ?_⟩
  have hTphi : phiWeight20 G T = maxPhi :=
    le_antisymm (hSphi ▸ hSmax.2 T hT.1) (hSphi ▸ hT.2 S hSind)
  have hTmem : T ∈ maxSets := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.1⟩, hTphi⟩
  exact hSmin T hTmem

private lemma sib_near_midBadThree_other_far [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1) (hmin : ∀ v : V, 2 ≤ G.degree v)
    {S : Finset V} (hS : IsOptimalIndepSet G S) {B' : Finset V} (hB' : IsBadSet G S B')
    {v w : V} (hv : IsSibIn G S B' v) (hwB' : w ∈ B') (hvw_sib : IsBadSibling G S v w)
    {u : V} (hu : IsMidBadThree G S u) (hdist : G.edist u v ≤ 3) :
    ∀ u₂ : V, IsMidBadThree G S u₂ → (3 : ℕ∞) < G.edist u₂ w := by
  classical
  have hvP := hB'.1 v hv.1
  have hv_wk : IsWeakBadThree G S v := by
    rcases hvP with h | ⟨hv2, _⟩
    · exact h
    · exact absurd ((claim14_dist_gt_three hG hmin hS hB').2.2 hu hv hv2) (not_lt_of_ge hdist)
  obtain ⟨x, hx_mem, y, hy_mem, hxy⟩ :=
    midBadThree_edist_le_three_imp_exists_adj hG hmin hS.1 hu hvP hdist
  obtain ⟨u1, u2, _, _, hsetu, hu1_2, hu2_2, hbu1, hbu2⟩ := midBadThree_complNbrs hG hmin hS.1 hu
  rw [hsetu, Finset.mem_insert, Finset.mem_singleton] at hx_mem
  have hx_props : IsBadTwo G S x ∧ badNbr G S x = u := by
    rcases hx_mem with rfl | rfl
    · exact ⟨hu1_2, hbu1⟩
    · exact ⟨hu2_2, hbu2⟩
  obtain ⟨hvy, hyS⟩ := (mem_inNbrs G S v y).mp hy_mem
  have hinx : inNbrs G S x = {y} := badTwo_inNbrs_eq_of_mem hx_props.1 hyS hxy
  obtain ⟨y2, hy2_ne, hy2S, hvy2, hinv_eq, hy12_le, hy12_eq⟩ :=
    weakBadThree_inNbrs_pair_of_mem hG hmin hv_wk hy_mem
  obtain ⟨⟨_, _, hvw_ne, hn_vw, yw, ⟨hywS, _, hvyw⟩, ⟨_, _, hwyw⟩⟩, _⟩ := hvw_sib
  have hyw_mem : yw ∈ ({y, y2} : Finset V) :=
    hinv_eq ▸ (mem_inNbrs G S v yw).mpr ⟨hvyw.symm, hywS⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyw_mem
  intro u₂ hu₂
  by_contra hle2
  push Not at hle2
  have hwP := hB'.1 w hwB'
  have hw_wk : IsWeakBadThree G S w := by
    rcases hwP with h | ⟨hw2, _⟩
    · exact h
    · have hw_sib : IsSibIn G S B' w :=
        ⟨hwB', v, hv.1,
          ⟨⟨hw2.1, hv_wk.1, hvw_ne.symm, fun h ↦ hn_vw h.symm, yw,
              ⟨hywS, hw2.1, hwyw⟩, ⟨hywS, hv_wk.1, hvyw⟩⟩,
            isP12Vertex_isBadVertex hvP⟩⟩
      exact absurd ((claim14_dist_gt_three hG hmin hS hB').2.2 hu₂ hw_sib hw2)
        (not_lt_of_ge hle2)
  obtain ⟨x₂, hx2_mem, ywf, hywf_mem, hx2ywf⟩ :=
    midBadThree_edist_le_three_imp_exists_adj hG hmin hS.1 hu₂ hwP hle2
  obtain ⟨u1', u2', _, _, hsetu2, hu1'_2, hu2'_2, hbu1', hbu2'⟩ :=
    midBadThree_complNbrs hG hmin hS.1 hu₂
  rw [hsetu2, Finset.mem_insert, Finset.mem_singleton] at hx2_mem
  have hx2_props : IsBadTwo G S x₂ ∧ badNbr G S x₂ = u₂ := by
    rcases hx2_mem with rfl | rfl
    · exact ⟨hu1'_2, hbu1'⟩
    · exact ⟨hu2'_2, hbu2'⟩
  obtain ⟨hwywf, hywfS⟩ := (mem_inNbrs G S w ywf).mp hywf_mem
  have hinx2 : inNbrs G S x₂ = {ywf} := badTwo_inNbrs_eq_of_mem hx2_props.1 hywfS hx2ywf
  have hyw_inw : yw ∈ inNbrs G S w := (mem_inNbrs G S w yw).mpr ⟨hwyw.symm, hywS⟩
  obtain ⟨yw2, hyw2_ne, hyw2S, hwyw2, hinw_eq, _, _⟩ :=
    weakBadThree_inNbrs_pair_of_mem hG hmin hw_wk hyw_inw
  have hywf_cases : ywf = yw ∨ ywf = yw2 := by
    have hm : ywf ∈ ({yw, yw2} : Finset V) := hinw_eq ▸ hywf_mem
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hxv : x ≠ v := fun h ↦ absurd (hx_props.1.2.1.2.symm.trans (h ▸ hv_wk.2.1.2)) (by omega)
  have hxw : x ≠ w := fun h ↦ absurd (hx_props.1.2.1.2.symm.trans (h ▸ hw_wk.2.1.2)) (by omega)
  have hx2v : x₂ ≠ v := fun h ↦ absurd (hx2_props.1.2.1.2.symm.trans (h ▸ hv_wk.2.1.2)) (by omega)
  have hx2w : x₂ ≠ w := fun h ↦ absurd (hx2_props.1.2.1.2.symm.trans (h ▸ hw_wk.2.1.2)) (by omega)
  have hnxv : ¬ G.Adj x v := fun hadj ↦ by
    have hv_eq := eq_badNbr_of_adj_notMem hx_props.1.2.2 hadj hv_wk.1
    rw [hx_props.2] at hv_eq
    rw [hv_eq] at hv_wk
    exact absurd (hu.2.2.symm.trans hv_wk.2.2) (by omega)
  have hnxw : ¬ G.Adj x w := fun hadj ↦ by
    have hw_eq := eq_badNbr_of_adj_notMem hx_props.1.2.2 hadj hw_wk.1
    rw [hx_props.2] at hw_eq
    rw [hw_eq] at hw_wk
    exact absurd (hu.2.2.symm.trans hw_wk.2.2) (by omega)
  have hnx2v : ¬ G.Adj x₂ v := fun hadj ↦ by
    have hv_eq := eq_badNbr_of_adj_notMem hx2_props.1.2.2 hadj hv_wk.1
    rw [hx2_props.2] at hv_eq
    rw [hv_eq] at hv_wk
    exact absurd (hu₂.2.2.symm.trans hv_wk.2.2) (by omega)
  have hnx2w : ¬ G.Adj x₂ w := fun hadj ↦ by
    have hw_eq := eq_badNbr_of_adj_notMem hx2_props.1.2.2 hadj hw_wk.1
    rw [hx2_props.2] at hw_eq
    rw [hw_eq] at hw_wk
    exact absurd (hu₂.2.2.symm.trans hw_wk.2.2) (by omega)
  by_cases hxx2 : x = x₂
  · subst hxx2
    have hywf_y : ywf = y := by
      have hm : ywf ∈ ({y} : Finset V) := hinx ▸ (by rw [hinx2]; simp)
      exact Finset.mem_singleton.mp hm
    rw [hywf_y] at hwywf
    have hy_inw : y ∈ ({yw, yw2} : Finset V) :=
      hinw_eq ▸ (mem_inNbrs G S w y).mpr ⟨hwywf, hyS⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_inw
    have hy3 : IsKVertex G 3 y := by
      have hsub : ({v, w, x} : Finset V) ⊆ G.neighborFinset y := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [mem_neighborFinset]
        rcases ha with rfl | rfl | rfl
        · exact hvy.symm
        · exact hwywf.symm
        · exact hxy.symm
      have hle := (isSubcubic_iff_degree_le_three.mp hG.1) y
      have hge : 3 ≤ G.degree y := by
        calc 3 = ({v, w, x} : Finset V).card := by
              rw [Finset.card_insert_of_notMem (by simp [hvw_ne, hxv.symm]),
                Finset.card_pair hxw.symm]
          _ ≤ (G.neighborFinset y).card := Finset.card_le_card hsub
          _ = G.degree y := card_neighborFinset_eq_degree G y
      exact isKVertex_iff_degree_eq.mpr (by omega)
    let R : Finset V := {yw2, y, y2}
    have hRS : R ⊆ S := by
      intro a ha
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have hphiR : phiWeight20 G R ≤ 34 := by
      have hy12_27 := hy12_eq (Or.inl hy3)
      rcases hy_inw with hy_yw | hy_yw2
      · have hyw2_2 : IsKVertex G 2 yw2 := by
          have hnot3 : ¬ IsKVertex G 3 yw2 := fun h ↦
            hyw2_ne (unique_three_neighbor_of_one_saturated hG hw_wk.2.1 (hy_yw ▸ hy3) h
              hwyw.symm hwyw2).symm
          have hle := (isSubcubic_iff_degree_le_three.mp hG.1) yw2
          have hge := hmin yw2
          have hne3 : G.degree yw2 ≠ 3 := fun h3 ↦ hnot3 (isKVertex_iff_degree_eq.mpr h3)
          exact isKVertex_iff_degree_eq.mpr (by omega)
        have h1 :
            phiWeight20 G R ≤ vertexWeight20 G yw2 + vertexWeight20 G y + vertexWeight20 G y2 :=
          phiWeight20_triple_le G yw2 y y2 hy2_ne.symm
        rw [vertexWeight20_eq_seven_of_two hyw2_2] at h1
        omega
      · have hReq : R = {y, y2} := Finset.insert_eq_of_mem (by simp [hy_yw2])
        rw [hReq, phiWeight20_def, Finset.sum_pair hy2_ne.symm]
        omega
    let A : Finset V := {v, w, x}
    let S' := (S \ R) ∪ A
    have hind : G.IsIndepSet (S' : Set V) := by
      intro a ha b hb hab
      simp only [S', A, Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      have h_not_S : ∀ {s z : V}, s ∈ S → s ∉ R → z ∈ A → ¬ G.Adj s z :=
        fun {s z} hs hsR hz hadj ↦ by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzv | hzw | hzx
        · rw [hzv] at hadj
          have hm : s ∈ ({y, y2} : Finset V) := hinv_eq ▸ (mem_inNbrs G S v s).mpr ⟨hadj.symm, hs⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> exact hsR (by simp [R])
        · rw [hzw] at hadj
          have hm : s ∈ ({yw, yw2} : Finset V) :=
            hinw_eq ▸ (mem_inNbrs G S w s).mpr ⟨hadj.symm, hs⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · rcases hyw_mem with h1 | h1 <;> exact hsR (by simp [R, h1])
          · exact hsR (by simp [R])
        · rw [hzx] at hadj
          have hm : s ∈ ({y} : Finset V) := hinx ▸ (mem_inNbrs G S x s).mpr ⟨hadj.symm, hs⟩
          rw [Finset.mem_singleton] at hm
          exact hsR (by simp [R, hm])
      rcases ha with ⟨haS, haR⟩ | rfl | rfl | rfl <;>
        rcases hb with ⟨hbS, hbR⟩ | rfl | rfl | rfl
      · exact hS.1.1 haS hbS hab
      · exact h_not_S haS haR (by simp [A])
      · exact h_not_S haS haR (by simp [A])
      · exact h_not_S haS haR (by simp [A])
      · exact fun h ↦ h_not_S hbS hbR (by simp [A]) h.symm
      · exact absurd rfl hab
      · exact hn_vw
      · exact fun h ↦ hnxv h.symm
      · exact fun h ↦ h_not_S hbS hbR (by simp [A]) h.symm
      · exact fun h ↦ hn_vw h.symm
      · exact absurd rfl hab
      · exact fun h ↦ hnxw h.symm
      · exact fun h ↦ h_not_S hbS hbR (by simp [A]) h.symm
      · exact hnxv
      · exact hnxw
      · exact absurd rfl hab
    have hdisj : Disjoint S A := by
      rw [Finset.disjoint_right]
      intro a ha
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hv_wk.1
      · exact hw_wk.1
      · exact hx_props.1.1
    have hrep : phiWeight20 G S' + phiWeight20 G R = phiWeight20 G S + phiWeight20 G A :=
      phiWeight20_replace G hRS hdisj
    have hphiA : 35 ≤ phiWeight20 G A := by
      have hv_notA : v ∉ ({w, x} : Finset V) := by simp [hvw_ne, hxv.symm]
      simp only [A, phiWeight20_def, Finset.sum_insert hv_notA, Finset.sum_pair hxw.symm,
        vertexWeight20_eq_seven_of_two hx_props.1.2.1]
      have := vertexWeight20_ge_fourteen_of_three hv_wk.2.1
      have := vertexWeight20_ge_fourteen_of_three hw_wk.2.1
      omega
    have hle : phiWeight20 G S' ≤ phiWeight20 G S := hS.1.2 S' hind
    omega
  · have hnx_x2 : ¬ G.Adj x x₂ := fun hadj ↦ by
      have hx2_eq := eq_badNbr_of_adj_notMem hx_props.1.2.2 hadj hx2_props.1.1
      rw [hx_props.2] at hx2_eq
      rw [hx2_eq] at hx2_props
      exact absurd (hu.2.1.2.symm.trans hx2_props.1.2.1.2) (by omega)
    let R : Finset V := {yw2, y, y2}
    have hRS : R ⊆ S := by
      intro a ha
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    let A : Finset V := {v, w, x, x₂}
    have hdisj : Disjoint S A := by
      rw [Finset.disjoint_right]
      intro a ha
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hv_wk.1
      · exact hw_wk.1
      · exact hx_props.1.1
      · exact hx2_props.1.1
    let S' := (S \ R) ∪ A
    have hind : G.IsIndepSet (S' : Set V) := by
      intro a ha b hb hab
      simp only [S', A, Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      have h_not_S : ∀ {s z : V}, s ∈ S → s ∉ R → z ∈ A → ¬ G.Adj s z :=
        fun {s z} hs hsR hz hadj ↦ by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzv | hzw | hzx | hzx2
        · rw [hzv] at hadj
          have hm : s ∈ ({y, y2} : Finset V) := hinv_eq ▸ (mem_inNbrs G S v s).mpr ⟨hadj.symm, hs⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> exact hsR (by simp [R])
        · rw [hzw] at hadj
          have hm : s ∈ ({yw, yw2} : Finset V) :=
            hinw_eq ▸ (mem_inNbrs G S w s).mpr ⟨hadj.symm, hs⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · rcases hyw_mem with h1 | h1 <;> exact hsR (by simp [R, h1])
          · exact hsR (by simp [R])
        · rw [hzx] at hadj
          have hm : s ∈ ({y} : Finset V) := hinx ▸ (mem_inNbrs G S x s).mpr ⟨hadj.symm, hs⟩
          rw [Finset.mem_singleton] at hm
          exact hsR (by simp [R, hm])
        · rw [hzx2] at hadj
          have hm : s ∈ ({ywf} : Finset V) := hinx2 ▸ (mem_inNbrs G S x₂ s).mpr ⟨hadj.symm, hs⟩
          rw [Finset.mem_singleton] at hm
          rcases hywf_cases with hywf_eq | hywf_eq
          · rw [hywf_eq] at hm
            rcases hyw_mem with h1 | h1 <;> exact hsR (by simp [R, hm, h1])
          · rw [hywf_eq] at hm
            exact hsR (by simp [R, hm])
      rcases ha with ⟨haS, haR⟩ | rfl | rfl | rfl | rfl <;>
        rcases hb with ⟨hbS, hbR⟩ | rfl | rfl | rfl | rfl
      · exact hS.1.1 haS hbS hab
      · exact h_not_S haS haR (by simp [A])
      · exact h_not_S haS haR (by simp [A])
      · exact h_not_S haS haR (by simp [A])
      · exact h_not_S haS haR (by simp [A])
      · exact fun h ↦ h_not_S hbS hbR (by simp [A]) h.symm
      · exact absurd rfl hab
      · exact hn_vw
      · exact fun h ↦ hnxv h.symm
      · exact fun h ↦ hnx2v h.symm
      · exact fun h ↦ h_not_S hbS hbR (by simp [A]) h.symm
      · exact fun h ↦ hn_vw h.symm
      · exact absurd rfl hab
      · exact fun h ↦ hnxw h.symm
      · exact fun h ↦ hnx2w h.symm
      · exact fun h ↦ h_not_S hbS hbR (by simp [A]) h.symm
      · exact hnxv
      · exact hnxw
      · exact absurd rfl hab
      · exact hnx_x2
      · exact fun h ↦ h_not_S hbS hbR (by simp [A]) h.symm
      · exact hnx2v
      · exact hnx2w
      · exact fun h ↦ hnx_x2 h.symm
      · exact absurd rfl hab
    have hrep : phiWeight20 G S' + phiWeight20 G R = phiWeight20 G S + phiWeight20 G A :=
      phiWeight20_replace G hRS hdisj
    have hle : phiWeight20 G S' ≤ phiWeight20 G S := hS.1.2 S' hind
    have hR_bound :
        phiWeight20 G R ≤ vertexWeight20 G yw2 + vertexWeight20 G y + vertexWeight20 G y2 :=
      phiWeight20_triple_le G yw2 y y2 hy2_ne.symm
    by_cases hyw2_3 : IsKVertex G 3 yw2
    · have hw20 : vertexWeight20 G w = 20 :=
        vertexWeight20_eq_twenty_of_adj_three hw_wk.2.1 hyw2_3 hwyw2
      have hyw2_20 : vertexWeight20 G yw2 = 20 :=
        vertexWeight20_eq_twenty_of_adj_three hyw2_3 hw_wk.2.1 hwyw2.symm
      have hphiA48 : 48 ≤ phiWeight20 G A := by
        have hv_not : v ∉ ({w, x, x₂} : Finset V) := by simp [hvw_ne, hxv.symm, hx2v.symm]
        have hw_not : w ∉ ({x, x₂} : Finset V) := by simp [hxw.symm, hx2w.symm]
        simp only [A, phiWeight20_def, Finset.sum_insert hv_not, Finset.sum_insert hw_not,
          Finset.sum_pair hxx2, hw20, vertexWeight20_eq_seven_of_two hx_props.1.2.1,
          vertexWeight20_eq_seven_of_two hx2_props.1.2.1]
        have := vertexWeight20_ge_fourteen_of_three hv_wk.2.1
        omega
      omega
    · have hyw2_2 : IsKVertex G 2 yw2 := by
        have hle' := (isSubcubic_iff_degree_le_three.mp hG.1) yw2
        have hge' := hmin yw2
        have hne3 : G.degree yw2 ≠ 3 := fun h3 ↦ hyw2_3 (isKVertex_iff_degree_eq.mpr h3)
        exact isKVertex_iff_degree_eq.mpr (by omega)
      have hphiA_base : 42 ≤ phiWeight20 G A := by
        have hv_not : v ∉ ({w, x, x₂} : Finset V) := by simp [hvw_ne, hxv.symm, hx2v.symm]
        have hw_not : w ∉ ({x, x₂} : Finset V) := by simp [hxw.symm, hx2w.symm]
        simp only [A, phiWeight20_def, Finset.sum_insert hv_not, Finset.sum_insert hw_not,
          Finset.sum_pair hxx2, vertexWeight20_eq_seven_of_two hx_props.1.2.1,
          vertexWeight20_eq_seven_of_two hx2_props.1.2.1]
        have := vertexWeight20_ge_fourteen_of_three hv_wk.2.1
        have := vertexWeight20_ge_fourteen_of_three hw_wk.2.1
        omega
      have := vertexWeight20_eq_seven_of_two hyw2_2
      omega

private lemma isPackingColorable_one_one_three_three_of_min_deg_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSaturatedSubcubic G 1)
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    G.IsPackingColorable [1, 1, 3, 3] := by
  classical
  obtain ⟨S, hS⟩ := exists_isOptimalIndepSet G
  obtain ⟨B, hB, hBmax⟩ := exists_max_gammaCount_isBadSet hG hmin hS.1
  obtain ⟨hB', hB'max, hB'lon2⟩ := replaceLonelyThree_spec hG hmin hS.1 hB hBmax
  set B' := replaceLonelyThree G S B
  have h14 := claim14_dist_gt_three hG hmin hS hB'
  let sibOf : V → V := fun u ↦
    if h : IsSibIn G S B' u then Classical.choose h.2 else u
  have hsibOf_spec : ∀ {u : V}, IsSibIn G S B' u →
      sibOf u ∈ B' ∧ IsBadSibling G S u (sibOf u) ∧ IsSibIn G S B' (sibOf u) ∧
      sibOf (sibOf u) = u := by
    intro u hu
    have h1 : sibOf u = Classical.choose hu.2 := by simp only [sibOf, hu, ↓reduceDIte]
    obtain ⟨hvB', huv_sib⟩ := Classical.choose_spec hu.2
    rw [← h1] at hvB' huv_sib
    have hv_sib : IsSibIn G S B' (sibOf u) :=
      ⟨hvB', u, hu.1, ⟨AreSiblings.symm huv_sib.1, isP12Vertex_isBadVertex (hB'.1 u hu.1)⟩⟩
    have h2 : sibOf (sibOf u) = Classical.choose hv_sib.2 := by
      simp only [sibOf, hv_sib, ↓reduceDIte]
    obtain ⟨hwB', hvw_sib⟩ := Classical.choose_spec hv_sib.2
    rw [← h2] at hwB' hvw_sib
    have hwu : sibOf (sibOf u) = u :=
      IsBadSet.at_most_one_badSibling hG hmin hS hB' (isP12Vertex_isBadVertex (hB'.1 _ hvB'))
        hwB' hu.1 hvw_sib ⟨AreSiblings.symm huv_sib.1, isP12Vertex_isBadVertex (hB'.1 u hu.1)⟩
    exact ⟨hvB', huv_sib, hv_sib, hwu⟩
  let goodLonely : V → Prop := fun u ↦
    ∀ w : V, IsLonelyIn G S B' w → (3 : ℕ∞) < G.edist u w
  let nearMidBad : V → Prop := fun u ↦
    ∃ z : V, IsMidBadThree G S z ∧ G.edist z u ≤ 3
  let chosenSib : V → V := fun u ↦
    let v := sibOf u
    if nearMidBad u then u
    else if nearMidBad v then v
    else if goodLonely u ∧ goodLonely v then
      if WellOrderingRel u v then u else v
    else if goodLonely u then u else v
  have hnear_other_far : ∀ {u : V}, IsSibIn G S B' u → nearMidBad u → ¬ nearMidBad (sibOf u) := by
    intro u hu ⟨z, hz_mid, hz_le⟩ ⟨z₂, hz2_mid, hz2_le⟩
    obtain ⟨hwB', huv_sib, _, _⟩ := hsibOf_spec hu
    exact not_lt_of_ge hz2_le
      (sib_near_midBadThree_other_far hG hmin hS hB' hu hwB' huv_sib hz_mid hz_le z₂ hz2_mid)
  have hchosenSib_symm : ∀ {u : V}, IsSibIn G S B' u → chosenSib (sibOf u) = chosenSib u := by
    intro u hu
    obtain ⟨_, _, hv_sib, hinv⟩ := hsibOf_spec hu
    simp only [chosenSib, hinv]
    by_cases hnu : nearMidBad u
    · have hnv : ¬ nearMidBad (sibOf u) := hnear_other_far hu hnu
      simp [hnu, hnv]
    · by_cases hnv : nearMidBad (sibOf u)
      · simp [hnu, hnv]
      · simp only [hnu, hnv, ↓reduceIte]
        by_cases hgu : goodLonely u <;> by_cases hgv : goodLonely (sibOf u)
        · simp only [hgu, hgv, and_self, ↓reduceIte]
          split_ifs with h1 h2 h3
          · exact absurd h2 (asymm h1)
          · rfl
          · rfl
          · have hne : u ≠ sibOf u := (hsibOf_spec hu).2.1.1.2.2.1
            rcases trichotomous_of WellOrderingRel u (sibOf u) with hlt | heq | hgt
            · exact absurd hlt h3
            · exact absurd heq hne
            · exact absurd hgt h1
        · simp [hgu, hgv]
        · simp [hgu, hgv]
        · rcases claim15_twin_dist_lonely hG hmin hS hB' hB'max hu hv_sib
              (hsibOf_spec hu).2.1.1 with h1 | h2
          · exact absurd h1 hgu
          · exact absurd h2 hgv
  have hchosenSib_prop : ∀ {u : V}, IsSibIn G S B' u →
      (chosenSib u = u ∨ chosenSib u = sibOf u) ∧
      IsSibIn G S B' (chosenSib u) ∧
      (¬ nearMidBad (chosenSib u) → goodLonely (chosenSib u)) ∧
      ¬ nearMidBad (sibOf (chosenSib u)) := by
    intro u hu
    obtain ⟨_, huv_sib, hv_sib, hinv⟩ := hsibOf_spec hu
    have h15 := claim15_twin_dist_lonely hG hmin hS hB' hB'max hu hv_sib huv_sib.1
    by_cases hnu : nearMidBad u
    · have hnv : ¬ nearMidBad (sibOf u) := hnear_other_far hu hnu
      dsimp only [chosenSib]
      rw [ite_eq_left hnu]
      exact ⟨Or.inl rfl, hu, fun h ↦ absurd hnu h, hnv⟩
    · by_cases hnv : nearMidBad (sibOf u)
      · dsimp only [chosenSib]
        rw [ite_eq_right hnu, ite_eq_left hnv]
        exact ⟨Or.inr rfl, hv_sib, fun h ↦ absurd hnv h, by rw [hinv]; exact hnu⟩
      · dsimp only [chosenSib]
        rw [ite_eq_right hnu, ite_eq_right hnv]
        by_cases hgu : goodLonely u <;> by_cases hgv : goodLonely (sibOf u)
        · rw [ite_eq_left ⟨hgu, hgv⟩]
          split_ifs
          · exact ⟨Or.inl rfl, hu, fun _ ↦ hgu, hnv⟩
          · exact ⟨Or.inr rfl, hv_sib, fun _ ↦ hgv, by rw [hinv]; exact hnu⟩
        · rw [ite_eq_right (fun h ↦ hgv h.2), ite_eq_left hgu]
          exact ⟨Or.inl rfl, hu, fun _ ↦ hgu, hnv⟩
        · rw [ite_eq_right (fun h ↦ hgu h.1), ite_eq_right hgu]
          exact ⟨Or.inr rfl, hv_sib, fun _ ↦ hgv, by rw [hinv]; exact hnu⟩
        · rcases h15 with h1 | h2
          · exact absurd h1 hgu
          · exact absurd h2 hgv
  -- A sib `x` chosen for `C₁` (`chosenSib x = x`) that is near a mid bad 3-vertex AND not
  -- `goodLonely` is swapped with its bad neighbor `badNbr G S x` (which goes into `C₂` while
  -- `x` goes into `C₃`).
  let isSwappedSib : V → Prop := fun x ↦
    IsSibIn G S B' x ∧ chosenSib x = x ∧ nearMidBad x ∧ ¬ goodLonely x
  let isSwappedNbr : V → Prop := fun y ↦
    ∃ x : V, isSwappedSib x ∧ y = badNbr G S x
  let inC1 : V → Prop := fun x ↦
    IsLonelyIn G S B' x ∨
    (IsSibIn G S B' x ∧ chosenSib x = x ∧ ¬ isSwappedSib x) ∨
    (IsSibIn G S B' x ∧ isSwappedSib (sibOf x))
  let inC2 : V → Prop := fun x ↦
    IsMidBadThree G S x ∨
    (IsSibIn G S B' x ∧ chosenSib x ≠ x ∧ ¬ isSwappedSib (sibOf x)) ∨
    isSwappedNbr x
  let c : V → Fin 4 := fun x ↦
    if x ∈ S then 0
    else if inC1 x then 2
    else if inC2 x then 3
    else 1
  refine ⟨c, ?_⟩
  rw [isPackingColoring_iff_edist]
  intro x y hxy hcol
  have hcx_cases : c x = 0 ∨ c x = 1 ∨ c x = 2 ∨ c x = 3 := by
    rcases c x with ⟨i, hi⟩
    interval_cases i <;> simp
  rcases hcx_cases with hcx | hcx | hcx | hcx
  · -- Color `0`: `S` (distance bound `1`)
    have hxS : x ∈ S := by
      simp only [c] at hcx
      split_ifs at hcx with hx <;> first | exact hx | simp at hcx
    have hyS : y ∈ S := by
      rw [hcx] at hcol
      simp only [c] at hcol
      split_ifs at hcol with hy <;> first | exact hy | simp at hcol
    simp only [hcx]
    change (1 : ℕ∞) < G.edist x y
    by_contra hle
    push Not at hle
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    · exact hS.1.1 hxS hyS hxy hadj
    · exact hxy rfl
  · -- Color `1`: `C₃ = (V \ S) \ (C₁ ∪ C₂)` (distance bound `1`)
    have hx_props : x ∉ S ∧ ¬ inC1 x ∧ ¬ inC2 x := by
      simp only [c] at hcx
      split_ifs at hcx with hx1 hx2 hx3 <;> simp at hcx
      exact ⟨hx1, hx2, hx3⟩
    have hy_props : y ∉ S ∧ ¬ inC1 y ∧ ¬ inC2 y := by
      rw [hcx] at hcol
      simp only [c] at hcol
      split_ifs at hcol with hy1 hy2 hy3 <;> simp at hcol
      exact ⟨hy1, hy2, hy3⟩
    simp only [hcx]
    change (1 : ℕ∞) < G.edist x y
    by_contra hle
    push Not at hle
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
    · have hswapped_nbr_of_B' : ∀ {z : V}, z ∈ B' → ¬ inC1 z → ¬ inC2 z →
          isSwappedNbr (badNbr G S z) := by
        intro z hzB' hzn1 hzn2
        by_cases hzsib : IsSibIn G S B' z
        · by_cases hch : chosenSib z = z
          · have hsw : isSwappedSib z := by
              by_contra hnsw
              exact hzn1 (Or.inr (Or.inl ⟨hzsib, hch, hnsw⟩))
            exact ⟨z, hsw, rfl⟩
          · have hsw_sib : isSwappedSib (sibOf z) := by
              by_contra hnsw_sib
              exact hzn2 (Or.inr (Or.inl ⟨hzsib, hch, hnsw_sib⟩))
            exact absurd (Or.inr (Or.inr ⟨hzsib, hsw_sib⟩)) hzn1
        · exact absurd (Or.inl ⟨hzB', fun h ↦ hzsib ⟨hzB', h⟩⟩) hzn1
      have h_not_B'_and_nbr_not_C2 : ∀ {a b : V}, a ∈ B' → ¬ inC1 a → ¬ inC2 a → ¬ inC2 b →
          b ≠ badNbr G S a := fun haB' han1 han2 hbn2 hbeq ↦
        hbn2 (Or.inr (Or.inr (hbeq ▸ hswapped_nbr_of_B' haB' han1 han2)))
      have hx_not_mid : ¬ IsMidBadThree G S x := fun hmid ↦ hx_props.2.2 (Or.inl hmid)
      have hy_not_mid : ¬ IsMidBadThree G S y := fun hmid ↦ hy_props.2.2 (Or.inl hmid)
      have hx_deg : G.degree x = 2 ∨ G.degree x = 3 := by
        have h1 := hmin x; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) x; omega
      have hy_deg : G.degree y = 2 ∨ G.degree y = 3 := by
        have h1 := hmin y; have h2 := (isSubcubic_iff_degree_le_three.mp hG.1) y; omega
      rcases hx_deg with hx2 | hx3 <;> rcases hy_deg with hy2 | hy3
      · have hx2' := isKVertex_iff_degree_eq.mpr hx2
        have hy2' := isKVertex_iff_degree_eq.mpr hy2
        have hxc1 : (complNbrs G S x).card = 1 := by
          have h1 := complNbrs_card_le_one_of_two hG hmin hS.1 hx_props.1 hx2'
          have h2 : 1 ≤ (complNbrs G S x).card :=
            Finset.card_pos.mpr ⟨y, (mem_complNbrs G S x y).mpr ⟨hadj, hy_props.1⟩⟩
          omega
        have hbx : badNbr G S x = y := (eq_badNbr_of_adj_notMem hxc1 hadj hy_props.1).symm
        have hxP : IsP12Vertex G S x :=
          Or.inr ⟨⟨hx_props.1, hx2', hxc1⟩, by rw [hbx]; exact hy_not_mid⟩
        by_cases hxB' : x ∈ B'
        · exact h_not_B'_and_nbr_not_C2 hxB' hx_props.2.1 hx_props.2.2 hy_props.2.2 hbx.symm
        · have hyB' : y ∈ B' := by rw [← hbx]; exact ((hB'.2 x hxP).not_left.mp hxB')
          have hyc1 : (complNbrs G S y).card = 1 := by
            have h1 := complNbrs_card_le_one_of_two hG hmin hS.1 hy_props.1 hy2'
            have h2 : 1 ≤ (complNbrs G S y).card :=
              Finset.card_pos.mpr ⟨x, (mem_complNbrs G S y x).mpr ⟨hadj.symm, hx_props.1⟩⟩
            omega
          have hby : badNbr G S y = x := (eq_badNbr_of_adj_notMem hyc1 hadj.symm hx_props.1).symm
          exact h_not_B'_and_nbr_not_C2 hyB' hy_props.2.1 hy_props.2.2 hx_props.2.2 hby.symm
      · have hy3' := isKVertex_iff_degree_eq.mpr hy3
        have hyc1 : (complNbrs G S y).card = 1 := by
          have h1 := complNbrs_card_le_two hG hmin hS.1 hy_props.1
          have h2 : 1 ≤ (complNbrs G S y).card :=
            Finset.card_pos.mpr ⟨x, (mem_complNbrs G S y x).mpr ⟨hadj.symm, hx_props.1⟩⟩
          have hne2 : (complNbrs G S y).card ≠ 2 := fun hc2 ↦
            hy_not_mid ⟨hy_props.1, hy3', hc2⟩
          omega
        have hby : badNbr G S y = x := (eq_badNbr_of_adj_notMem hyc1 hadj.symm hx_props.1).symm
        have hyP : IsP12Vertex G S y := Or.inl ⟨hy_props.1, hy3', hyc1⟩
        by_cases hyB' : y ∈ B'
        · exact h_not_B'_and_nbr_not_C2 hyB' hy_props.2.1 hy_props.2.2 hx_props.2.2 hby.symm
        · have hxB' : x ∈ B' := by rw [← hby]; exact ((hB'.2 y hyP).not_left.mp hyB')
          have hx2' := isKVertex_iff_degree_eq.mpr hx2
          have hxc1 : (complNbrs G S x).card = 1 := by
            have h1 := complNbrs_card_le_one_of_two hG hmin hS.1 hx_props.1 hx2'
            have h2 : 1 ≤ (complNbrs G S x).card :=
              Finset.card_pos.mpr ⟨y, (mem_complNbrs G S x y).mpr ⟨hadj, hy_props.1⟩⟩
            omega
          have hbx : badNbr G S x = y := (eq_badNbr_of_adj_notMem hxc1 hadj hy_props.1).symm
          exact h_not_B'_and_nbr_not_C2 hxB' hx_props.2.1 hx_props.2.2 hy_props.2.2 hbx.symm
      · have hx3' := isKVertex_iff_degree_eq.mpr hx3
        have hxc1 : (complNbrs G S x).card = 1 := by
          have h1 := complNbrs_card_le_two hG hmin hS.1 hx_props.1
          have h2 : 1 ≤ (complNbrs G S x).card :=
            Finset.card_pos.mpr ⟨y, (mem_complNbrs G S x y).mpr ⟨hadj, hy_props.1⟩⟩
          have hne2 : (complNbrs G S x).card ≠ 2 := fun hc2 ↦
            hx_not_mid ⟨hx_props.1, hx3', hc2⟩
          omega
        have hbx : badNbr G S x = y := (eq_badNbr_of_adj_notMem hxc1 hadj hy_props.1).symm
        have hxP : IsP12Vertex G S x := Or.inl ⟨hx_props.1, hx3', hxc1⟩
        by_cases hxB' : x ∈ B'
        · exact h_not_B'_and_nbr_not_C2 hxB' hx_props.2.1 hx_props.2.2 hy_props.2.2 hbx.symm
        · have hyB' : y ∈ B' := by rw [← hbx]; exact ((hB'.2 x hxP).not_left.mp hxB')
          have hy2' := isKVertex_iff_degree_eq.mpr hy2
          have hyc1 : (complNbrs G S y).card = 1 := by
            have h1 := complNbrs_card_le_one_of_two hG hmin hS.1 hy_props.1 hy2'
            have h2 : 1 ≤ (complNbrs G S y).card :=
              Finset.card_pos.mpr ⟨x, (mem_complNbrs G S y x).mpr ⟨hadj.symm, hx_props.1⟩⟩
            omega
          have hby : badNbr G S y = x := (eq_badNbr_of_adj_notMem hyc1 hadj.symm hx_props.1).symm
          exact h_not_B'_and_nbr_not_C2 hyB' hy_props.2.1 hy_props.2.2 hx_props.2.2 hby.symm
      · exact claim11_no_adj_three_vertices_in_compl hG hmin hS.1 hx_props.1 hy_props.1
          (isKVertex_iff_degree_eq.mpr hx3) (isKVertex_iff_degree_eq.mpr hy3) hadj
    · exact hxy rfl
  · -- Color `2`: `C₁` (distance bound `3`)
    have hxC1 : inC1 x := by
      simp only [c] at hcx
      split_ifs at hcx with hx1 hx2 <;> simp at hcx
      exact hx2
    have hyC1 : inC1 y := by
      rw [hcx] at hcol
      simp only [c] at hcol
      split_ifs at hcol with hy1 hy2 <;> simp at hcol
      exact hy2
    simp only [hcx]
    change (3 : ℕ∞) < G.edist x y
    have hgood_of_C1_sib : ∀ {z : V},
        (IsSibIn G S B' z ∧ chosenSib z = z ∧ ¬ isSwappedSib z) ∨
        (IsSibIn G S B' z ∧ isSwappedSib (sibOf z)) →
        goodLonely z := by
      rintro z (⟨hzsib, hzch, hznsw⟩ | ⟨hzsib, hsw_sib⟩)
      · by_cases hnear : nearMidBad z
        · by_contra hng
          exact hznsw ⟨hzsib, hzch, hnear, hng⟩
        · have h := (hchosenSib_prop hzsib).2.2.1
          rw [hzch] at h
          exact h hnear
      · obtain ⟨_, huv_sib, hv_sib, _⟩ := hsibOf_spec hzsib
        rcases claim15_twin_dist_lonely hG hmin hS hB' hB'max hzsib hv_sib huv_sib.1 with
          h1 | h2
        · exact h1
        · exact absurd h2 hsw_sib.2.2.2
    have hnot_swapped_of_C1_sib : ∀ {z : V},
        (IsSibIn G S B' z ∧ chosenSib z = z ∧ ¬ isSwappedSib z) ∨
        (IsSibIn G S B' z ∧ isSwappedSib (sibOf z)) →
        ¬ isSwappedSib z := by
      rintro z (⟨_, _, hznsw⟩ | ⟨hzsib, hsw_sib⟩) hsw
      · exact hznsw hsw
      · have hne : z ≠ sibOf z := (hsibOf_spec hzsib).2.1.1.2.2.1
        have hsymm := hchosenSib_symm hzsib
        rw [hsw_sib.2.1, hsw.2.1] at hsymm
        exact hne hsymm.symm
    have hsib_of_C1_sib : ∀ {z : V},
        (IsSibIn G S B' z ∧ chosenSib z = z ∧ ¬ isSwappedSib z) ∨
        (IsSibIn G S B' z ∧ isSwappedSib (sibOf z)) →
        IsSibIn G S B' z := fun h ↦ h.elim (·.1) (·.1)
    rcases hxC1 with hxlon | hxsib_c1 <;> rcases hyC1 with hylon | hysib_c1
    · exact (claim13_lonely_dist hG hmin hS.1 hB' hB'max hxlon hylon hxy).2.2
    · rw [SimpleGraph.edist_comm]
      exact hgood_of_C1_sib hysib_c1 x hxlon
    · exact hgood_of_C1_sib hxsib_c1 y hylon
    · have hxsib := hsib_of_C1_sib hxsib_c1
      have hysib := hsib_of_C1_sib hysib_c1
      refine h14.1 hxsib hysib hxy fun h_sib ↦ ?_
      have hsy_eq : sibOf x = y :=
        IsBadSet.at_most_one_badSibling hG hmin hS hB' (isP12Vertex_isBadVertex (hB'.1 x hxsib.1))
          (hsibOf_spec hxsib).1 hysib.1 (hsibOf_spec hxsib).2.1
          ⟨h_sib, isP12Vertex_isBadVertex (hB'.1 y hysib.1)⟩
      rcases hxsib_c1 with ⟨_, hxch, hxnsw⟩ | ⟨_, hsw_sx⟩
      · rcases hysib_c1 with ⟨_, hych, _⟩ | ⟨_, hsw_sy⟩
        · have hsymm := hchosenSib_symm hxsib
          rw [hsy_eq, hych, hxch] at hsymm
          exact hxy hsymm.symm
        · rw [← hsy_eq, (hsibOf_spec hxsib).2.2.2] at hsw_sy
          exact hnot_swapped_of_C1_sib (Or.inl ⟨hxsib, hxch, hxnsw⟩) hsw_sy
      · rw [hsy_eq] at hsw_sx
        exact hnot_swapped_of_C1_sib hysib_c1 hsw_sx
  · -- Color `3`: `C₂` (distance bound `3`)
    have hxC2 : inC2 x := by
      simp only [c] at hcx
      split_ifs at hcx with hx1 hx2 hx3 <;> simp at hcx
      exact hx3
    have hyC2 : inC2 y := by
      rw [hcx] at hcol
      simp only [c] at hcol
      split_ifs at hcol with hy1 hy2 hy3 <;> simp at hcol
      exact hy3
    simp only [hcx]
    change (3 : ℕ∞) < G.edist x y
    have hnot_near_of_C2_sib : ∀ {z : V}, IsSibIn G S B' z → chosenSib z ≠ z → ¬ nearMidBad z := by
      intro z hzsib hzch
      have hch_z : chosenSib z = sibOf z :=
        (hchosenSib_prop hzsib).1.resolve_left hzch
      have hfar := (hchosenSib_prop hzsib).2.2.2
      rw [hch_z, (hsibOf_spec hzsib).2.2.2] at hfar
      exact hfar
    have hswappedNbr_props : ∀ {w : V}, isSwappedNbr w →
        ∃ s z yz : V, isSwappedSib s ∧ w = badNbr G S s ∧ IsBadTwo G S w ∧ badNbr G S w = s ∧
          w ∉ B' ∧ IsLonelyIn G S B' z ∧ IsBadTwo G S z ∧ yz ∈ S ∧
          inNbrs G S w = {yz} ∧ inNbrs G S z = {yz} := by
      rintro w ⟨s, hssw, rfl⟩
      have hsP := hB'.1 s hssw.1.1
      have hs_wk : IsWeakBadThree G S s := by
        rcases hsP with h | ⟨hs2, _⟩
        · exact h
        · obtain ⟨u, hu_mid, hu_le⟩ := hssw.2.2.1
          exact absurd ((claim14_dist_gt_three hG hmin hS hB').2.2 hu_mid hssw.1 hs2)
            (not_lt_of_ge hu_le)
      obtain ⟨hw2, hinv_s⟩ := badNbr_of_weakBadThree hG hmin hS.1 hs_wk
      have hwnotB' : badNbr G S s ∉ B' := (hB'.2 s hsP).mp hssw.1.1
      have hng := hssw.2.2.2
      unfold goodLonely at hng
      push Not at hng
      obtain ⟨z, hzlon, hz_le⟩ := hng
      have hz2 : IsBadTwo G S z := hB'lon2 z hzlon
      rcases lonely_edist_le_three_imp_exists_adj hG hmin hS hB' hssw.1 hzlon hz_le with
        ⟨yf, hyf_mem, hyfz'⟩ | ⟨yz, hyz_mem, hwyz⟩
      · exfalso
        set z' := badNbr G S z
        have hzP := hB'.1 z hzlon.1
        obtain ⟨hz'P, hinv_z⟩ := isP12Vertex_badNbr_invol_local hG hmin hS.1 hzP
        have hz'notB' : z' ∉ B' := (hB'.2 z hzP).mp hzlon.1
        have hz'ne_z : z' ≠ z := badNbr_ne (isP12Vertex_complNbrs_card_local hzP)
        have hsz' : s ≠ z' := fun h ↦ hz'notB' (h ▸ hssw.1.1)
        have hnsz' : ¬ G.Adj s z' := fun hadj ↦ by
          have hs_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hz'P)
            hadj.symm hs_wk.1
          rw [hinv_z] at hs_eq
          exact hzlon.2 (hs_eq ▸ hssw.1.2)
        obtain ⟨hsyf, hyfS⟩ := (mem_inNbrs G S s yf).mp hyf_mem
        have hz's_sib : IsBadSibling G S z' s :=
          ⟨⟨isP12Vertex_notMem_local hz'P, hs_wk.1, hsz'.symm, fun h ↦ hnsz' h.symm,
            yf, ⟨hyfS, isP12Vertex_notMem_local hz'P, hyfz'⟩, ⟨hyfS, hs_wk.1, hsyf.symm⟩⟩,
            isP12Vertex_isBadVertex hsP⟩
        let B1 : Finset V := insert z' (B'.erase z)
        have hB1 : IsBadSet G S B1 := by
          refine ⟨fun a ha ↦ ?_, fun a haP ↦ ?_⟩
          · simp only [B1, Finset.mem_insert, Finset.mem_erase] at ha
            rcases ha with rfl | ⟨_, haB'⟩
            · exact hz'P
            · exact hB'.1 a haB'
          · obtain ⟨_, hainv⟩ := isP12Vertex_badNbr_invol_local hG hmin hS.1 haP
            simp only [B1, Finset.mem_insert, Finset.mem_erase]
            by_cases haz : a = z
            · subst haz
              refine ⟨fun hmem _ ↦ ?_, fun hnot ↦ False.elim (hnot (Or.inl rfl))⟩
              rcases hmem with h1 | ⟨h2, _⟩
              · exact hz'ne_z h1.symm
              · exact h2 rfl
            · by_cases haz' : a = z'
              · subst haz'
                rw [hinv_z]
                refine ⟨fun _ hmem ↦ ?_, fun _ ↦ Or.inl rfl⟩
                rcases hmem with h1 | ⟨h2, _⟩
                · exact haz h1.symm
                · exact h2 rfl
              · have ha'z : badNbr G S a ≠ z := fun h ↦ haz' (by rw [← hainv, h])
                have ha'z' : badNbr G S a ≠ z' := fun h ↦ haz (by rw [← hainv, h, hinv_z])
                have hiff := hB'.2 a haP
                refine ⟨fun hmem hmem' ↦ ?_, fun hnot ↦ ?_⟩
                · rcases hmem with h1 | ⟨_, haB'⟩
                  · exact haz' h1
                  · rcases hmem' with h2 | ⟨_, ha'B'⟩
                    · exact ha'z' h2
                    · exact (hiff.mp haB') ha'B'
                · exact Or.inr ⟨haz, hiff.mpr fun ha'B' ↦ hnot (Or.inr ⟨ha'z, ha'B'⟩)⟩
        have hsub : insert z' (B'.filter fun a ↦ IsSibIn G S B' a) ⊆
            B1.filter fun a ↦ IsSibIn G S B1 a := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_filter] at ha ⊢
          rcases ha with rfl | ⟨haB', _, b, hbB', hab⟩
          · have hz'B1 : z' ∈ B1 := Finset.mem_insert_self _ _
            have hsB1 : s ∈ B1 :=
              Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨fun h ↦ hzlon.2 (h ▸ hssw.1.2), hssw.1.1⟩)
            exact ⟨hz'B1, hz'B1, s, hsB1, hz's_sib⟩
          · have haz : a ≠ z := fun h ↦ hzlon.2 ⟨b, hbB', h ▸ hab⟩
            have hbz : b ≠ z := fun h ↦ hzlon.2 ⟨a, haB',
              ⟨AreSiblings.symm (h ▸ hab.1), isP12Vertex_isBadVertex (hB'.1 a haB')⟩⟩
            have haB1 : a ∈ B1 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haz, haB'⟩)
            have hbB1 : b ∈ B1 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbz, hbB'⟩)
            exact ⟨haB1, haB1, b, hbB1, hab⟩
        have hz'_not_mem : z' ∉ B'.filter fun a ↦ IsSibIn G S B' a := fun h ↦
          hz'notB' (Finset.mem_filter.mp h).1
        have hlt : gammaCount G S B' < gammaCount G S B1 := by
          simp only [gammaCount_def]
          calc (B'.filter fun a ↦ IsSibIn G S B' a).card
              < (insert z' (B'.filter fun a ↦ IsSibIn G S B' a)).card :=
                Finset.card_lt_card (Finset.ssubset_insert hz'_not_mem)
            _ ≤ (B1.filter fun a ↦ IsSibIn G S B1 a).card := Finset.card_le_card hsub
        have hle := hB'max B1 hB1
        omega
      · obtain ⟨hzyz, hyzS⟩ := (mem_inNbrs G S z yz).mp hyz_mem
        exact ⟨s, z, yz, hssw, rfl, hw2, hinv_s, hwnotB', hzlon, hz2, hyzS,
          badTwo_inNbrs_eq_of_mem hw2 hyzS hwyz,
          badTwo_inNbrs_eq_of_mem hz2 hyzS hzyz⟩
    -- Helper: if `yz ∈ S` is adjacent to two `2`-vertices `w, z` (`inNbrs G S w = {yz}`,
    -- `inNbrs G S z = {yz}`) and also adjacent to a third bad vertex `b ∉ {w, z}` (`b ∉ S`),
    -- we get a `21 > 20` or `34 > 27` contradiction with `hS.1`.
    have h_two_with_yz_not_adj_third : ∀ {w z yz b : V},
        IsBadTwo G S w → IsBadTwo G S z → yz ∈ S →
        inNbrs G S w = {yz} → inNbrs G S z = {yz} →
        w ≠ z → ¬ G.Adj w z →
        (IsBadTwo G S b ∨ IsWeakBadThree G S b) →
        b ≠ w → b ≠ z → ¬ G.Adj b w → ¬ G.Adj b z →
        ¬ G.Adj b yz := by
      intro w z yz b hw2 hz2 hyzS hinw hinz hwz hnwz hb hbw hbz hnbw hnbz hbyz
      have hwyz : G.Adj w yz := ((mem_inNbrs G S w yz).mp (by rw [hinw]; simp)).1
      have hzyz : G.Adj z yz := ((mem_inNbrs G S z yz).mp (by rw [hinz]; simp)).1
      have hb_notS : b ∉ S := hb.elim (·.1) (·.1)
      rcases hb with hb2 | hb_wk
      · have hinb : inNbrs G S b = {yz} := badTwo_inNbrs_eq_of_mem hb2 hyzS hbyz
        let A : Finset V := {w, z, b}
        let S' := (S \ {yz}) ∪ A
        have hdisj : Disjoint S A := by
          rw [Finset.disjoint_right]; intro a ha
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact hw2.1
          · exact hz2.1
          · exact hb_notS
        have hind : G.IsIndepSet (S' : Set V) := by
          intro a ha c hc hac
          simp only [S', A, Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert,
            Finset.coe_singleton, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hc
          have h_not_S : ∀ {q r : V}, q ∈ S → q ≠ yz → r ∈ A → ¬ G.Adj q r :=
            fun {q r} hq hqyz hr hadj ↦ by
            simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hrw | hrz | hrb
            · rw [hrw] at hadj
              exact hqyz (Finset.mem_singleton.mp (hinw ▸ (mem_inNbrs G S w q).mpr ⟨hadj.symm, hq⟩))
            · rw [hrz] at hadj
              exact hqyz (Finset.mem_singleton.mp (hinz ▸ (mem_inNbrs G S z q).mpr ⟨hadj.symm, hq⟩))
            · rw [hrb] at hadj
              exact hqyz (Finset.mem_singleton.mp (hinb ▸ (mem_inNbrs G S b q).mpr ⟨hadj.symm, hq⟩))
          rcases ha with ⟨haS, hayz⟩ | rfl | rfl | rfl <;>
            rcases hc with ⟨hcS, hcyz⟩ | rfl | rfl | rfl
          · exact hS.1.1 haS hcS hac
          · exact h_not_S haS hayz (by simp [A])
          · exact h_not_S haS hayz (by simp [A])
          · exact h_not_S haS hayz (by simp [A])
          · exact fun h ↦ h_not_S hcS hcyz (by simp [A]) h.symm
          · exact absurd rfl hac
          · exact hnwz
          · exact fun h ↦ hnbw h.symm
          · exact fun h ↦ h_not_S hcS hcyz (by simp [A]) h.symm
          · exact fun h ↦ hnwz h.symm
          · exact absurd rfl hac
          · exact fun h ↦ hnbz h.symm
          · exact fun h ↦ h_not_S hcS hcyz (by simp [A]) h.symm
          · exact hnbw
          · exact hnbz
          · exact absurd rfl hac
        have hrep : phiWeight20 G S' + phiWeight20 G ({yz} : Finset V) =
            phiWeight20 G S + phiWeight20 G A :=
          phiWeight20_replace G (Finset.singleton_subset_iff.mpr hyzS) hdisj
        have hphiR : phiWeight20 G ({yz} : Finset V) ≤ 20 := by
          simp only [phiWeight20_def, Finset.sum_singleton]; exact vertexWeight20_le_twenty G yz
        have hphiA : phiWeight20 G A = 21 := by
          have hw_not : w ∉ insert z ({b} : Finset V) := by simp [hwz, hbw.symm]
          have hz_not : z ∉ ({b} : Finset V) := by simp [hbz.symm]
          simp only [A, phiWeight20_def, Finset.sum_insert hw_not, Finset.sum_insert hz_not,
            Finset.sum_singleton,
            vertexWeight20_eq_seven_of_two hw2.2.1, vertexWeight20_eq_seven_of_two hz2.2.1,
            vertexWeight20_eq_seven_of_two hb2.2.1]
          rfl
        have hle : phiWeight20 G S' ≤ phiWeight20 G S := hS.1.2 S' hind
        omega
      · have hyz_inb : yz ∈ inNbrs G S b := (mem_inNbrs G S b yz).mpr ⟨hbyz, hyzS⟩
        obtain ⟨yb2, hyb2_ne, hyb2S, hbyb2, hinb_eq, _, _⟩ :=
          weakBadThree_inNbrs_pair_of_mem hG hmin hb_wk hyz_inb
        have hyz3 : IsKVertex G 3 yz := by
          have hsub : ({w, z, b} : Finset V) ⊆ G.neighborFinset yz := by
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rw [mem_neighborFinset]
            rcases ha with rfl | rfl | rfl
            · exact hwyz.symm
            · exact hzyz.symm
            · exact hbyz.symm
          have hle := (isSubcubic_iff_degree_le_three.mp hG.1) yz
          have hge : 3 ≤ G.degree yz := by
            calc 3 = ({w, z, b} : Finset V).card := by
                  rw [Finset.card_insert_of_notMem (by simp [hwz, hbw.symm]),
                    Finset.card_pair hbz.symm]
              _ ≤ (G.neighborFinset yz).card := Finset.card_le_card hsub
              _ = G.degree yz := card_neighborFinset_eq_degree G yz
          exact isKVertex_iff_degree_eq.mpr (by omega)
        have hyb2_2 : IsKVertex G 2 yb2 := by
          have hnot3 : ¬ IsKVertex G 3 yb2 := fun h ↦
            hyb2_ne (unique_three_neighbor_of_one_saturated hG hb_wk.2.1 hyz3 h hbyz hbyb2).symm
          have hle := (isSubcubic_iff_degree_le_three.mp hG.1) yb2
          have hge := hmin yb2
          have hne3 : G.degree yb2 ≠ 3 := fun h3 ↦ hnot3 (isKVertex_iff_degree_eq.mpr h3)
          exact isKVertex_iff_degree_eq.mpr (by omega)
        let R : Finset V := {yz, yb2}
        let A : Finset V := {w, z, b}
        let S' := (S \ R) ∪ A
        have hRS : R ⊆ S := by
          intro a ha; simp only [R, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl <;> assumption
        have hdisj : Disjoint S A := by
          rw [Finset.disjoint_right]; intro a ha
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact hw2.1
          · exact hz2.1
          · exact hb_notS
        have hind : G.IsIndepSet (S' : Set V) := by
          intro a ha c hc hac
          simp only [S', A, Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert,
            Finset.coe_singleton, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hc
          have h_not_S : ∀ {q r : V}, q ∈ S → q ∉ R → r ∈ A → ¬ G.Adj q r :=
            fun {q r} hq hqR hr hadj ↦ by
            simp only [A, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with hrw | hrz | hrb
            · rw [hrw] at hadj
              have hm : q ∈ ({yz} : Finset V) := hinw ▸ (mem_inNbrs G S w q).mpr ⟨hadj.symm, hq⟩
              exact hqR (by simp [R, Finset.mem_singleton.mp hm])
            · rw [hrz] at hadj
              have hm : q ∈ ({yz} : Finset V) := hinz ▸ (mem_inNbrs G S z q).mpr ⟨hadj.symm, hq⟩
              exact hqR (by simp [R, Finset.mem_singleton.mp hm])
            · rw [hrb] at hadj
              have hm : q ∈ ({yz, yb2} : Finset V) :=
                hinb_eq ▸ (mem_inNbrs G S b q).mpr ⟨hadj.symm, hq⟩
              exact hqR hm
          rcases ha with ⟨haS, haR⟩ | rfl | rfl | rfl <;>
            rcases hc with ⟨hcS, hcR⟩ | rfl | rfl | rfl
          · exact hS.1.1 haS hcS hac
          · exact h_not_S haS haR (by simp [A])
          · exact h_not_S haS haR (by simp [A])
          · exact h_not_S haS haR (by simp [A])
          · exact fun h ↦ h_not_S hcS hcR (by simp [A]) h.symm
          · exact absurd rfl hac
          · exact hnwz
          · exact fun h ↦ hnbw h.symm
          · exact fun h ↦ h_not_S hcS hcR (by simp [A]) h.symm
          · exact fun h ↦ hnwz h.symm
          · exact absurd rfl hac
          · exact fun h ↦ hnbz h.symm
          · exact fun h ↦ h_not_S hcS hcR (by simp [A]) h.symm
          · exact hnbw
          · exact hnbz
          · exact absurd rfl hac
        have hrep : phiWeight20 G S' + phiWeight20 G R = phiWeight20 G S + phiWeight20 G A :=
          phiWeight20_replace G hRS hdisj
        have hphiR : phiWeight20 G R = 27 := by
          simp only [R, phiWeight20_def, Finset.sum_pair hyb2_ne.symm,
            vertexWeight20_eq_twenty_of_adj_three hyz3 hb_wk.2.1 hbyz.symm,
            vertexWeight20_eq_seven_of_two hyb2_2]
        have hphiA : phiWeight20 G A = 34 := by
          have hw_not : w ∉ insert z ({b} : Finset V) := by simp [hwz, hbw.symm]
          have hz_not : z ∉ ({b} : Finset V) := by simp [hbz.symm]
          simp only [A, phiWeight20_def, Finset.sum_insert hw_not, Finset.sum_insert hz_not,
            Finset.sum_singleton,
            vertexWeight20_eq_seven_of_two hw2.2.1, vertexWeight20_eq_seven_of_two hz2.2.1,
            vertexWeight20_eq_twenty_of_adj_three hb_wk.2.1 hyz3 hbyz]
          rfl
        have hle : phiWeight20 G S' ≤ phiWeight20 G S := hS.1.2 S' hind
        omega
    -- Distance > 3 from any `isSwappedNbr` `w` to any mid bad 3-vertex `u₂`:
    have hswapped_dist_mid : ∀ {w u₂ : V}, isSwappedNbr w → IsMidBadThree G S u₂ →
        (3 : ℕ∞) < G.edist w u₂ := by
      intro w u₂ hsw hu2
      obtain ⟨s, z, yz, hssw, hw_eq, hw2, hinv_s, hwnotB', hzlon, hz2, hyzS, hinw, hinz⟩ :=
        hswappedNbr_props hsw
      subst hw_eq
      set w := badNbr G S s
      have hsP := hB'.1 s hssw.1.1
      have hwz : w ≠ z := fun h ↦ hwnotB' (h ▸ hzlon.1)
      have hnwz : ¬ G.Adj w z := fun hadj ↦ by
        have hz_eq := eq_badNbr_of_adj_notMem hw2.2.2 hadj hz2.1
        rw [hinv_s] at hz_eq; exact hzlon.2 (hz_eq ▸ hssw.1.2)
      have hwu2 : w ≠ u₂ := fun h ↦ absurd (hw2.2.1.2.symm.trans (h ▸ hu2.2.1.2)) (by omega)
      have hnwu2 : ¬ G.Adj w u₂ := fun hadj ↦ by
        have hu2_eq := eq_badNbr_of_adj_notMem hw2.2.2 hadj hu2.1
        rw [hinv_s] at hu2_eq
        rcases hsP with h1 | ⟨h2, _⟩
        · exact absurd ((hu2_eq ▸ hu2.2.2).symm.trans h1.2.2) (by decide)
        · exact absurd ((hu2_eq ▸ hu2.2.1.2).symm.trans h2.2.1.2) (by decide)
      refine edist_gt_three_compl hG hmin hS.1 hw2.1 hu2.1 hwu2 hnwu2 ?_ ?_ ?_
      · rintro a ⟨hwa, hau2⟩
        by_cases haS : a ∈ S
        · exact midBadThree_no_badSibling hG hmin hS.1 hu2 ⟨w, ⟨hu2.1, hw2.1, hwu2.symm,
            fun h ↦ hnwu2 h.symm, a, ⟨haS, hu2.1, hau2⟩, ⟨haS, hw2.1, hwa.symm⟩⟩, Or.inl hw2⟩
        · have haw : a = s := by rw [← hinv_s]; exact eq_badNbr_of_adj_notMem hw2.2.2 hwa haS
          rw [haw] at hau2
          have hsu2 : s ∈ complNbrs G S u₂ :=
            (mem_complNbrs G S u₂ s).mpr ⟨hau2.symm, isP12Vertex_notMem_local hsP⟩
          obtain ⟨u1', u2', _, _, hsetu2, _, _, hbu1', hbu2'⟩ :=
            midBadThree_complNbrs hG hmin hS.1 hu2
          rw [hsetu2, Finset.mem_insert, Finset.mem_singleton] at hsu2
          have hbs : badNbr G S s = u₂ := by rcases hsu2 with rfl | rfl <;> assumption
          exact hwu2 hbs
      · intro a ha b hb hab
        rw [complNbrs_eq_singleton_badNbr hw2.2.2, hinv_s, Finset.mem_singleton] at ha
        rw [ha] at hab
        obtain ⟨hu2b, hbS⟩ := (mem_inNbrs G S u₂ b).mp hb
        have hsu2 : s ≠ u₂ := fun h ↦ by
          rcases hsP with h1 | ⟨h2, _⟩
          · exact absurd
              (((h ▸ hu2.2.2) : (complNbrs G S s).card = 2).symm.trans h1.2.2) (by decide)
          · exact absurd
              (((h ▸ hu2.2.1.2) : (G.neighborSet s).ncard = 3).symm.trans h2.2.1.2) (by decide)
        have hnsu2 : ¬ G.Adj s u₂ := fun hadj ↦ by
          have hu2_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hsP) hadj hu2.1
          exact hwu2 hu2_eq.symm
        exact midBadThree_no_badSibling hG hmin hS.1 hu2 ⟨s, ⟨hu2.1, isP12Vertex_notMem_local hsP,
          hsu2.symm, fun h ↦ hnsu2 h.symm, b, ⟨hbS, hu2.1, hu2b.symm⟩,
          ⟨hbS, isP12Vertex_notMem_local hsP, hab.symm⟩⟩, isP12Vertex_isBadVertex hsP⟩
      · intro a ha b hb hab
        rw [hinw, Finset.mem_singleton] at ha
        rw [ha] at hab
        obtain ⟨u1', u2', _, _, hsetu2, hu1'_2, hu2'_2, hbu1', hbu2'⟩ :=
          midBadThree_complNbrs hG hmin hS.1 hu2
        rw [hsetu2, Finset.mem_insert, Finset.mem_singleton] at hb
        have hb_props : IsBadTwo G S b ∧ badNbr G S b = u₂ := by
          rcases hb with rfl | rfl
          · exact ⟨hu1'_2, hbu1'⟩
          · exact ⟨hu2'_2, hbu2'⟩
        have hbw : b ≠ w := fun h ↦ by
          have heq : u₂ = s := by rw [← hb_props.2, h, hinv_s]
          rcases hsP with h1 | ⟨h2, _⟩
          · exact absurd ((heq ▸ hu2.2.2).symm.trans h1.2.2) (by decide)
          · exact absurd ((heq ▸ hu2.2.1.2).symm.trans h2.2.1.2) (by decide)
        have hbz : b ≠ z := fun h ↦ by
          have hbu2 : badNbr G S z = u₂ := by rw [← h]; exact hb_props.2
          rcases hB'.1 z hzlon.1 with h1 | ⟨_, hnot_mid⟩
          · exact absurd (hz2.2.1.2.symm.trans h1.2.1.2) (by decide)
          · exact hnot_mid (hbu2.symm ▸ hu2)
        have hnbw : ¬ G.Adj b w := fun hadj ↦ by
          have hw_eq := eq_badNbr_of_adj_notMem hb_props.1.2.2 hadj hw2.1
          rw [hb_props.2] at hw_eq; exact hwu2 hw_eq
        have hnbz : ¬ G.Adj b z := fun hadj ↦ by
          have hz_eq := eq_badNbr_of_adj_notMem hb_props.1.2.2 hadj hz2.1
          rw [hb_props.2] at hz_eq
          rcases hB'.1 u₂ (hz_eq ▸ hzlon.1) with h1 | ⟨h2, _⟩
          · exact absurd (hu2.2.2.symm.trans h1.2.2) (by decide)
          · exact absurd (hu2.2.1.2.symm.trans h2.2.1.2) (by decide)
        exact h_two_with_yz_not_adj_third hw2 hz2 hyzS hinw hinz hwz hnwz
          (Or.inl hb_props.1) hbw hbz hnbw hnbz hab.symm
    -- Distance > 3 from any `isSwappedNbr` `w` to any `C₂`-sib `q`:
    have hswapped_dist_C2_sib : ∀ {w q : V}, isSwappedNbr w → IsSibIn G S B' q →
        chosenSib q ≠ q → ¬ isSwappedSib (sibOf q) →
        (3 : ℕ∞) < G.edist w q := by
      intro w q hsw hqsib hqch hqnsw_sib
      obtain ⟨s, z, yz, hssw, hw_eq, hw2, hinv_s, hwnotB', hzlon, hz2, hyzS, hinw, hinz⟩ :=
        hswappedNbr_props hsw
      subst hw_eq
      set w := badNbr G S s
      have hsP := hB'.1 s hssw.1.1
      have hqP := hB'.1 q hqsib.1
      set q' := badNbr G S q
      obtain ⟨hq'P, hinv_q⟩ := isP12Vertex_badNbr_invol_local hG hmin hS.1 hqP
      have hq'notB' : q' ∉ B' := (hB'.2 q hqP).mp hqsib.1
      have hqs : q ≠ s := fun h ↦ hqch (h ▸ hssw.2.1)
      have hq_not_sib_s : q ≠ sibOf s := fun h ↦
        hqnsw_sib (by rw [h, (hsibOf_spec hssw.1).2.2.2]; exact hssw)
      have hwz : w ≠ z := fun h ↦ hwnotB' (h ▸ hzlon.1)
      have hnwz : ¬ G.Adj w z := fun hadj ↦ by
        have hz_eq := eq_badNbr_of_adj_notMem hw2.2.2 hadj hz2.1
        rw [hinv_s] at hz_eq; exact hzlon.2 (hz_eq ▸ hssw.1.2)
      have hwq : w ≠ q := fun h ↦ hwnotB' (h ▸ hqsib.1)
      have hnwq : ¬ G.Adj w q := fun hadj ↦ by
        have hq_eq := eq_badNbr_of_adj_notMem hw2.2.2 hadj (isP12Vertex_notMem_local hqP)
        rw [hinv_s] at hq_eq; exact hqs hq_eq
      refine edist_gt_three_compl hG hmin hS.1 hw2.1
        (isP12Vertex_notMem_local hqP) hwq hnwq ?_ ?_ ?_
      · rintro a ⟨hwa, haq⟩
        by_cases haS : a ∈ S
        · have hayz : a = yz := Finset.mem_singleton.mp
            (hinw ▸ (mem_inNbrs G S w a).mpr ⟨hwa, haS⟩)
          rw [hayz] at haq
          have hzyz : G.Adj z yz := ((mem_inNbrs G S z yz).mp (by rw [hinz]; simp)).1
          have hqz : q ≠ z := fun h ↦ hzlon.2 (h ▸ hqsib.2)
          exact hzlon.2 ⟨q, hqsib.1, ⟨⟨hz2.1, isP12Vertex_notMem_local hqP, hqz.symm,
            fun h ↦ IsBadSet.no_adj hB' hqsib.1 hzlon.1 h.symm, yz,
            ⟨hyzS, hz2.1, hzyz.symm⟩, ⟨hyzS, isP12Vertex_notMem_local hqP, haq⟩⟩,
            isP12Vertex_isBadVertex hqP⟩⟩
        · have haw : a = s := by rw [← hinv_s]; exact eq_badNbr_of_adj_notMem hw2.2.2 hwa haS
          rw [haw] at haq
          have hsq' : s = q' := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hqP)
            haq.symm (isP12Vertex_notMem_local hsP)
          exact hq'notB' (hsq' ▸ hssw.1.1)
      · intro a ha b hb hab
        rw [complNbrs_eq_singleton_badNbr hw2.2.2, hinv_s, Finset.mem_singleton] at ha
        rw [ha] at hab
        obtain ⟨hqb, hbS⟩ := (mem_inNbrs G S q b).mp hb
        have hsq_sib : IsBadSibling G S s q :=
          ⟨⟨hsP.elim (·.1) (·.1.1), isP12Vertex_notMem_local hqP, hqs.symm,
            fun h ↦ IsBadSet.no_adj hB' hqsib.1 hssw.1.1 h.symm, b,
            ⟨hbS, hsP.elim (·.1) (·.1.1), hab.symm⟩, ⟨hbS, isP12Vertex_notMem_local hqP, hqb.symm⟩⟩,
            isP12Vertex_isBadVertex hqP⟩
        have hq_eq : sibOf s = q :=
          IsBadSet.at_most_one_badSibling hG hmin hS hB' (isP12Vertex_isBadVertex hsP)
            (hsibOf_spec hssw.1).1 hqsib.1 (hsibOf_spec hssw.1).2.1 hsq_sib
        exact hq_not_sib_s hq_eq.symm
      · intro a ha b hb hab
        rw [hinw, Finset.mem_singleton] at ha
        rw [complNbrs_eq_singleton_badNbr (isP12Vertex_complNbrs_card_local hqP),
          Finset.mem_singleton] at hb
        rw [ha, hb] at hab
        have hq'w : q' ≠ w := fun h ↦ by
          change badNbr G S q = w at h
          have heq : q = s := by rw [← hinv_q, h, hinv_s]
          exact hqs heq
        have hq'z : q' ≠ z := fun h ↦ hq'notB' (h ▸ hzlon.1)
        have hnq'w : ¬ G.Adj q' w := fun hadj ↦ by
          have hw_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hq'P) hadj hw2.1
          rw [hinv_q] at hw_eq; exact hwq hw_eq
        have hnq'z : ¬ G.Adj q' z := fun hadj ↦ by
          have hz_eq := eq_badNbr_of_adj_notMem (isP12Vertex_complNbrs_card_local hq'P) hadj hz2.1
          rw [hinv_q] at hz_eq; exact hzlon.2 (hz_eq ▸ hqsib.2)
        have hq'23 : IsBadTwo G S q' ∨ IsWeakBadThree G S q' := by
          rcases hq'P with h | ⟨h, _⟩
          · exact Or.inr h
          · exact Or.inl h
        exact h_two_with_yz_not_adj_third hw2 hz2 hyzS hinw hinz hwz hnwz
          hq'23 hq'w hq'z hnq'w hnq'z hab.symm
    -- Distance > 3 between any two distinct `isSwappedNbr` vertices `w₁ ≠ w₂`:
    have hswapped_dist_swapped : ∀ {w₁ w₂ : V}, isSwappedNbr w₁ → isSwappedNbr w₂ → w₁ ≠ w₂ →
        (3 : ℕ∞) < G.edist w₁ w₂ := by
      intro w₁ w₂ hsw1 hsw2 hw12
      obtain ⟨s₁, z₁, yz₁, hssw1, hw1_eq, hw1_2, hinv_s1, hw1_notB', hz1_lon, hz1_2, hyz1S,
        hinw1, hinz1⟩ := hswappedNbr_props hsw1
      obtain ⟨s₂, z₂, yz₂, hssw2, hw2_eq, hw2_2, hinv_s2, hw2_notB', hz2_lon, hz2_2, hyz2S,
        hinw2, hinz2⟩ := hswappedNbr_props hsw2
      subst hw1_eq hw2_eq
      set w₁ := badNbr G S s₁
      set w₂ := badNbr G S s₂
      have hs1P := hB'.1 s₁ hssw1.1.1
      have hs2P := hB'.1 s₂ hssw2.1.1
      have hs12 : s₁ ≠ s₂ := fun h ↦ hw12 (by simp [w₁, w₂, h])
      have hw1z1 : w₁ ≠ z₁ := fun h ↦ hw1_notB' (h ▸ hz1_lon.1)
      have hnw1z1 : ¬ G.Adj w₁ z₁ := fun hadj ↦ by
        have hz_eq := eq_badNbr_of_adj_notMem hw1_2.2.2 hadj hz1_2.1
        rw [hinv_s1] at hz_eq; exact hz1_lon.2 (hz_eq ▸ hssw1.1.2)
      have hnw12 : ¬ G.Adj w₁ w₂ := fun hadj ↦ by
        have hw2_eq := eq_badNbr_of_adj_notMem hw1_2.2.2 hadj hw2_2.1
        rw [hinv_s1] at hw2_eq; exact hw2_notB' (hw2_eq ▸ hssw1.1.1)
      refine edist_gt_three_compl hG hmin hS.1 hw1_2.1 hw2_2.1 hw12 hnw12 ?_ ?_ ?_
      · rintro a ⟨hw1a, haw2⟩
        by_cases haS : a ∈ S
        · have hayz1 : a = yz₁ := Finset.mem_singleton.mp
            (hinw1 ▸ (mem_inNbrs G S w₁ a).mpr ⟨hw1a, haS⟩)
          rw [hayz1] at haw2
          have hw2yz1 : G.Adj w₂ yz₁ := haw2.symm
          have hw2_not_z1 : w₂ ≠ z₁ := fun h ↦ hw2_notB' (h ▸ hz1_lon.1)
          have hnw2_z1 : ¬ G.Adj w₂ z₁ := fun hadj ↦ by
            have hz_eq := eq_badNbr_of_adj_notMem hw2_2.2.2 hadj hz1_2.1
            rw [hinv_s2] at hz_eq; exact hz1_lon.2 (hz_eq ▸ hssw2.1.2)
          exact h_two_with_yz_not_adj_third hw1_2 hz1_2 hyz1S hinw1 hinz1 hw1z1 hnw1z1
            (Or.inl hw2_2) hw12.symm hw2_not_z1 (fun h ↦ hnw12 h.symm) hnw2_z1 hw2yz1
        · have haw1 : a = s₁ := by rw [← hinv_s1]; exact eq_badNbr_of_adj_notMem hw1_2.2.2 hw1a haS
          have haw2' : a = s₂ := by
            rw [← hinv_s2]; exact eq_badNbr_of_adj_notMem hw2_2.2.2 haw2.symm haS
          exact hs12 (haw1.symm.trans haw2')
      · intro a ha b hb hab
        rw [complNbrs_eq_singleton_badNbr hw1_2.2.2, hinv_s1, Finset.mem_singleton] at ha
        rw [hinw2, Finset.mem_singleton] at hb
        rw [ha, hb] at hab
        have hs1_w2 : s₁ ≠ w₂ := fun h ↦ hw2_notB' (h ▸ hssw1.1.1)
        have hs1_z2 : s₁ ≠ z₂ := fun h ↦ hz2_lon.2 (h ▸ hssw1.1.2)
        have hns1_w2 : ¬ G.Adj s₁ w₂ := fun hadj ↦ by
          have hs1_eq := eq_badNbr_of_adj_notMem hw2_2.2.2 hadj.symm
            (isP12Vertex_notMem_local hs1P)
          rw [hinv_s2] at hs1_eq; exact hs12 hs1_eq
        have hns1_z2 : ¬ G.Adj s₁ z₂ := IsBadSet.no_adj hB' hssw1.1.1 hz2_lon.1
        have hw2z2 : w₂ ≠ z₂ := fun h ↦ hw2_notB' (h ▸ hz2_lon.1)
        have hnw2z2 : ¬ G.Adj w₂ z₂ := fun hadj ↦ by
          have hz_eq := eq_badNbr_of_adj_notMem hw2_2.2.2 hadj hz2_2.1
          rw [hinv_s2] at hz_eq; exact hz2_lon.2 (hz_eq ▸ hssw2.1.2)
        have hs1_23 : IsBadTwo G S s₁ ∨ IsWeakBadThree G S s₁ := by
          rcases hs1P with h | ⟨h, _⟩
          · exact Or.inr h
          · exact Or.inl h
        exact h_two_with_yz_not_adj_third hw2_2 hz2_2 hyz2S hinw2 hinz2 hw2z2 hnw2z2
          hs1_23 hs1_w2 hs1_z2 hns1_w2 hns1_z2 hab
      · intro a ha b hb hab
        rw [hinw1, Finset.mem_singleton] at ha
        rw [complNbrs_eq_singleton_badNbr hw2_2.2.2, hinv_s2, Finset.mem_singleton] at hb
        rw [ha, hb] at hab
        have hs2_w1 : s₂ ≠ w₁ := fun h ↦ hw1_notB' (h ▸ hssw2.1.1)
        have hs2_z1 : s₂ ≠ z₁ := fun h ↦ hz1_lon.2 (h ▸ hssw2.1.2)
        have hns2_w1 : ¬ G.Adj s₂ w₁ := fun hadj ↦ by
          have hs2_eq := eq_badNbr_of_adj_notMem hw1_2.2.2 hadj.symm
            (isP12Vertex_notMem_local hs2P)
          rw [hinv_s1] at hs2_eq; exact hs12 hs2_eq.symm
        have hns2_z1 : ¬ G.Adj s₂ z₁ := IsBadSet.no_adj hB' hssw2.1.1 hz1_lon.1
        have hs2_23 : IsBadTwo G S s₂ ∨ IsWeakBadThree G S s₂ := by
          rcases hs2P with h | ⟨h, _⟩
          · exact Or.inr h
          · exact Or.inl h
        exact h_two_with_yz_not_adj_third hw1_2 hz1_2 hyz1S hinw1 hinz1 hw1z1 hnw1z1
          hs2_23 hs2_w1 hs2_z1 hns2_w1 hns2_z1 hab.symm
    rcases hxC2 with hxmid | ⟨hxsib, hxch, hxnsw_sib⟩ | hxsw
    · rcases hyC2 with hymid | ⟨hysib, hych, hynsw_sib⟩ | hysw
      · exact h14.2.1 hxmid hymid hxy
      · by_cases hy2 : IsBadTwo G S y
        · exact h14.2.2 hxmid hysib hy2
        · by_contra! hle
          exact hnot_near_of_C2_sib hysib hych ⟨x, hxmid, hle⟩
      · rw [SimpleGraph.edist_comm]
        exact hswapped_dist_mid hysw hxmid
    · rcases hyC2 with hymid | ⟨hysib, hych, hynsw_sib⟩ | hysw
      · by_cases hx2 : IsBadTwo G S x
        · rw [SimpleGraph.edist_comm]; exact h14.2.2 hymid hxsib hx2
        · by_contra! hle
          rw [SimpleGraph.edist_comm] at hle
          exact hnot_near_of_C2_sib hxsib hxch ⟨y, hymid, hle⟩
      · refine h14.1 hxsib hysib hxy fun h_sib ↦ ?_
        have hsy_eq : sibOf x = y :=
          IsBadSet.at_most_one_badSibling hG hmin hS hB' (isP12Vertex_isBadVertex (hB'.1 x hxsib.1))
            (hsibOf_spec hxsib).1 hysib.1 (hsibOf_spec hxsib).2.1
            ⟨h_sib, isP12Vertex_isBadVertex (hB'.1 y hysib.1)⟩
        have hch_x : chosenSib x = sibOf x :=
          (hchosenSib_prop hxsib).1.resolve_left hxch
        have hsymm := hchosenSib_symm hxsib
        rw [hsy_eq, hch_x, hsy_eq] at hsymm
        exact hych hsymm
      · rw [SimpleGraph.edist_comm]
        exact hswapped_dist_C2_sib hysw hxsib hxch hxnsw_sib
    · rcases hyC2 with hymid | ⟨hysib, hych, hynsw_sib⟩ | hysw
      · exact hswapped_dist_mid hxsw hymid
      · exact hswapped_dist_C2_sib hxsw hysib hych hynsw_sib
      · exact hswapped_dist_swapped hxsw hysw hxy

private lemma isSaturatedSubcubic_induce_ne {V : Type*} (G : SimpleGraph V) (v : V)
    (hG : IsSaturatedSubcubic G 1) :
    IsSaturatedSubcubic (G.comap (Subtype.val : {w : V // w ≠ v} → V)) 1 := by
  set G' := G.comap (Subtype.val : {w : V // w ≠ v} → V)
  refine ⟨fun u ↦ ?_, fun u hu3 ↦ ?_⟩
  · have hinj : Set.InjOn (Subtype.val : {w : V // w ≠ v} → V) (G'.neighborSet u) :=
      Subtype.val_injective.injOn
    have hsub : (Subtype.val : {w : V // w ≠ v} → V) '' G'.neighborSet u ⊆ G.neighborSet u.1 := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    have hfin : (G'.neighborSet u).Finite :=
      Set.Finite.of_finite_image ((hG.1 u.1).1.subset hsub) hinj
    have hle : (G'.neighborSet u).ncard ≤ 3 := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact ((Set.ncard_le_ncard hsub (hG.1 u.1).1).trans (hG.1 u.1).2)
    exact ⟨hfin, hle⟩
  · have hsub : (Subtype.val : {w : V // w ≠ v} → V) '' G'.neighborSet u ⊆ G.neighborSet u.1 := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    have hncard_img : ((Subtype.val : {w : V // w ≠ v} → V) '' G'.neighborSet u).ncard = 3 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hu3.2
    have heq_img : (Subtype.val : {w : V // w ≠ v} → V) '' G'.neighborSet u = G.neighborSet u.1 :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [hncard_img]; exact (hG.1 u.1).2) (hG.1 u.1).1
    have hu3_G : IsKVertex G 3 u.1 := ⟨(hG.1 u.1).1, by rw [← heq_img, hncard_img]⟩
    have hsub3 : (Subtype.val : {w : V // w ≠ v} → V) ''
        {w : {w : V // w ≠ v} | G'.Adj u w ∧ IsKVertex G' 3 w} ⊆
        {z : V | G.Adj u.1 z ∧ IsKVertex G 3 z} := by
      rintro _ ⟨w, ⟨huw, hw3⟩, rfl⟩
      have hsub_w : (Subtype.val : {w : V // w ≠ v} → V) '' G'.neighborSet w ⊆
          G.neighborSet w.1 := by
        rintro _ ⟨z, hz, rfl⟩; exact hz
      have hncard_w : ((Subtype.val : {w : V // w ≠ v} → V) '' G'.neighborSet w).ncard = 3 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hw3.2
      have heq_w : (Subtype.val : {w : V // w ≠ v} → V) '' G'.neighborSet w = G.neighborSet w.1 :=
        Set.eq_of_subset_of_ncard_le hsub_w (by rw [hncard_w]; exact (hG.1 w.1).2) (hG.1 w.1).1
      exact ⟨huw, (hG.1 w.1).1, by rw [← heq_w, hncard_w]⟩
    have hfin3 : {z : V | G.Adj u.1 z ∧ IsKVertex G 3 z}.Finite :=
      (hG.1 u.1).1.subset fun _ hz ↦ hz.1
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard hsub3 hfin3).trans (hG.2 u.1 hu3_G)

private lemma isPackingColorable_one_one_three_three_of_fintype :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsSaturatedSubcubic G 1 → G.IsPackingColorable [1, 1, 3, 3] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG
    classical
    by_cases hdeg1 : ∃ v : V, G.degree v ≤ 1
    · obtain ⟨v, hv⟩ := hdeg1
      let V' := {w : V // w ≠ v}
      let G' := G.comap (Subtype.val : V' → V)
      have hcard' : Fintype.card V' < n := by
        have hcomp : Fintype.card V' = Fintype.card V - Fintype.card {w : V // w = v} :=
          Fintype.card_subtype_compl (· = v)
        have huniq : Fintype.card {w : V // w = v} = 1 :=
          Fintype.card_unique
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      obtain ⟨c', hc'⟩ := ih (Fintype.card V') hcard' G' rfl (isSaturatedSubcubic_induce_ne G v hG)
      let c : V → Fin 4 := fun w ↦
        if hw : w = v then
          if hnbr : (G.neighborFinset v).Nonempty then
            if c' ⟨hnbr.choose,
              G.ne_of_adj (mem_neighborFinset G v _ |>.mp hnbr.choose_spec).symm⟩ = 0
            then 1 else 0
          else 0
        else c' ⟨w, hw⟩
      refine ⟨c, ?_⟩
      rw [isPackingColoring_iff_edist] at hc' ⊢
      intro x y hxy hcol
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact absurd (hxv.trans hyv.symm) hxy
      · subst hxv
        have hcx_val : c x =
            if hnbr : (G.neighborFinset x).Nonempty then
              if c' ⟨hnbr.choose,
                G.ne_of_adj (mem_neighborFinset G x _ |>.mp hnbr.choose_spec).symm⟩ = 0
              then 1 else 0
            else 0 := by simp only [c, ↓reduceDIte]
        have hcx_le : [1, 1, 3, 3][c x] = 1 := by
          simp only [hcx_val]
          split_ifs <;> rfl
        rw [hcx_le]
        by_contra hle
        push Not at hle
        rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
        · have hnbr : (G.neighborFinset x).Nonempty := ⟨y, (mem_neighborFinset G x y).mpr hadj⟩
          have hy_eq : y = hnbr.choose := by
            have h1 : (G.neighborFinset x).card ≤ 1 := by
              rw [card_neighborFinset_eq_degree]; exact hv
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
              (le_antisymm h1 (Nat.succ_le_of_lt (Finset.card_pos.mpr hnbr)))
            have hyz : y = z := by
              have hm : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hadj
              rwa [hz, Finset.mem_singleton] at hm
            have hcz : hnbr.choose = z :=
              Finset.mem_singleton.mp (hz ▸ hnbr.choose_spec)
            exact hyz.trans hcz.symm
          have hcx_val' : c x =
              if c' ⟨hnbr.choose,
                G.ne_of_adj (mem_neighborFinset G x _ |>.mp hnbr.choose_spec).symm⟩ = 0
              then 1 else 0 := by
            simp only [c, ↓reduceDIte, hnbr]
          have hcy_val : c y = c' ⟨y, hyv⟩ := by simp [c, hyv]
          rw [hcx_val', hcy_val] at hcol
          have hsub_eq : (⟨hnbr.choose, G.ne_of_adj
            (mem_neighborFinset G x _ |>.mp hnbr.choose_spec).symm⟩ : V') =
              ⟨y, hyv⟩ := Subtype.ext hy_eq.symm
          rw [hsub_eq] at hcol
          split_ifs at hcol with h0
          · rw [h0] at hcol; exact absurd hcol (by decide)
          · exact h0 hcol.symm
        · exact hxy rfl
      · subst hyv
        have hcy_val : c y =
            if hnbr : (G.neighborFinset y).Nonempty then
              if c' ⟨hnbr.choose,
                G.ne_of_adj (mem_neighborFinset G y _ |>.mp hnbr.choose_spec).symm⟩ = 0
              then 1 else 0
            else 0 := by simp only [c, ↓reduceDIte]
        have hcy_le : [1, 1, 3, 3][c x] = 1 := by
          simp only [hcol, hcy_val]
          split_ifs <;> rfl
        rw [hcy_le]
        by_contra hle
        push Not at hle
        rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | rfl
        · have hnbr : (G.neighborFinset y).Nonempty := ⟨x, (mem_neighborFinset G y x).mpr hadj.symm⟩
          have hx_eq : x = hnbr.choose := by
            have h1 : (G.neighborFinset y).card ≤ 1 := by
              rw [card_neighborFinset_eq_degree]; exact hv
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
              (le_antisymm h1 (Nat.succ_le_of_lt (Finset.card_pos.mpr hnbr)))
            have hxz : x = z := by
              have hm : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr hadj.symm
              rwa [hz, Finset.mem_singleton] at hm
            have hcz : hnbr.choose = z :=
              Finset.mem_singleton.mp (hz ▸ hnbr.choose_spec)
            exact hxz.trans hcz.symm
          have hcy_val' : c y =
              if c' ⟨hnbr.choose,
                G.ne_of_adj (mem_neighborFinset G y _ |>.mp hnbr.choose_spec).symm⟩ = 0
              then 1 else 0 := by
            simp only [c, ↓reduceDIte, hnbr]
          have hcx_val : c x = c' ⟨x, hxv⟩ := by simp [c, hxv]
          rw [hcx_val, hcy_val'] at hcol
          have hsub_eq : (⟨hnbr.choose, G.ne_of_adj
            (mem_neighborFinset G y _ |>.mp hnbr.choose_spec).symm⟩ : V') =
              ⟨x, hxv⟩ := Subtype.ext hx_eq.symm
          rw [hsub_eq] at hcol
          split_ifs at hcol with h0
          · rw [h0] at hcol; exact absurd hcol (by decide)
          · exact h0 hcol
        · exact hxy rfl
      · have hcx_val : c x = c' ⟨x, hxv⟩ := by simp [c, hxv]
        have hcy_val : c y = c' ⟨y, hyv⟩ := by simp [c, hyv]
        have hne' : (⟨x, hxv⟩ : V') ≠ ⟨y, hyv⟩ := fun h ↦ hxy (congrArg Subtype.val h)
        have hcol' : c' ⟨x, hxv⟩ = c' ⟨y, hyv⟩ := by rw [← hcx_val, ← hcy_val, hcol]
        have hlt' := hc' hne' hcol'
        simp only [hcx_val]
        have hbypass : ∀ (k : ℕ) {a b : V} (ha : a ≠ v) (hb : b ≠ v) (p : G.Walk a b),
            p.length ≤ k → ∃ p' : G'.Walk ⟨a, ha⟩ ⟨b, hb⟩, p'.length ≤ p.length := by
          intro k
          induction k with
          | zero =>
            intro a b ha hb p hp0
            cases p with
            | nil => exact ⟨.nil, le_rfl⟩
            | cons _ _ => simp at hp0
          | succ k ihk =>
            intro a b ha hb p hpk
            cases p with
            | nil => exact ⟨.nil, le_rfl⟩
            | @cons _ u _ hadj q =>
              by_cases huv : u = v
              · subst huv
                cases q with
                | nil => exact absurd rfl hb
                | @cons _ w _ hadj2 q2 =>
                  have haw : a = w := by
                    have h1 : (G.neighborFinset u).card ≤ 1 := by
                      rw [card_neighborFinset_eq_degree]; exact hv
                    have ha_mem : a ∈ G.neighborFinset u := (mem_neighborFinset G u a).mpr hadj.symm
                    have hw_mem : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr hadj2
                    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
                      (le_antisymm h1 (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a, ha_mem⟩)))
                    rw [hz, Finset.mem_singleton] at ha_mem hw_mem
                    exact ha_mem.trans hw_mem.symm
                  subst haw
                  have hq2k : q2.length ≤ k := by
                    change q2.length + 1 + 1 ≤ k + 1 at hpk; omega
                  obtain ⟨q2', hq2'⟩ := ihk ha hb q2 hq2k
                  refine ⟨q2', ?_⟩
                  change q2'.length ≤ q2.length + 1 + 1; omega
              · have hqk : q.length ≤ k := by
                  change q.length + 1 ≤ k + 1 at hpk; omega
                obtain ⟨q', hq'⟩ := ihk huv hb q hqk
                refine ⟨.cons (show G'.Adj ⟨a, ha⟩ ⟨u, huv⟩ from hadj) q', ?_⟩
                change q'.length + 1 ≤ q.length + 1; omega
        by_contra hle
        push Not at hle
        have hval : ([1, 1, 3, 3] : List ℕ)[c' ⟨x, hxv⟩] ≤ 3 := by
          have hmem : ([1, 1, 3, 3] : List ℕ)[c' ⟨x, hxv⟩] ∈ ([1, 1, 3, 3] : List ℕ) :=
            List.getElem_mem _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h <;> rw [h] <;> decide
        have hd_le3 : (↑(([1, 1, 3, 3] : List ℕ)[c' ⟨x, hxv⟩]) : ℕ∞) ≤ (3 : ℕ∞) :=
          Nat.cast_le.mpr hval
        have hed_ne_top : G.edist x y ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (le_trans hle hd_le3) (by decide))
        have hreach : G.Reachable x y := SimpleGraph.edist_ne_top_iff_reachable.mp hed_ne_top
        obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_dist
        have hdist_coe : (G.dist x y : ℕ∞) = G.edist x y := ENat.natCast_toNat hed_ne_top
        obtain ⟨p', hp'⟩ := hbypass p.length hxv hyv p le_rfl
        have hed'_le : G'.edist ⟨x, hxv⟩ ⟨y, hyv⟩ ≤ (p'.length : ℕ∞) :=
          SimpleGraph.edist_le p'
        have hp'_le : (p'.length : ℕ∞) ≤ (p.length : ℕ∞) := Nat.cast_le.mpr hp'
        rw [hp_len, hdist_coe] at hp'_le
        exact not_lt_of_ge (le_trans hed'_le (le_trans hp'_le hle)) hlt'
    · push Not at hdeg1
      exact isPackingColorable_one_one_three_three_of_min_deg_two hG fun v ↦ by
        have := hdeg1 v; omega

/-- **Theorem 1** of `arXiv:2407.07424`: every finite `1`-saturated subcubic
graph is `(1, 1, 3, 3)`-packing colorable. -/
theorem isPackingColorable_one_one_three_three_of_isSaturatedSubcubic_one
    {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsSaturatedSubcubic G 1) :
    G.IsPackingColorable [1, 1, 3, 3] := by
  cases nonempty_fintype V
  classical
  exact isPackingColorable_one_one_three_three_of_fintype (Fintype.card V) G rfl hG

end Theorem1

end Papers.arxiv_2407_07424
