module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedCase321

/-!
# Section 4 Case 3.2: Eliminating `partX0Star = ∅` and `partX0Prime.Nonempty`

Formalizes Section 4 Case 3.2 (`\label{double2}`, `main.tex` lines 1010–1071) of Xu and Zhou
(`arXiv:2406.17820`, under standard Lean axioms):

* **Case 3.2.1 (`(partY1 G X Y).Nonempty`)**: imported from `ConstrainedCase321`
  (`case321_common_Y` and `case321_disjoint_Y`).
* **Case 3.2.2 (`partY1 G X Y = ∅`)**: applies `part_eq1_slack_of_partX0Prime_nonempty` (`≤ 5`),
  excludes `(|X₀'|, |Y₂'|, |Y₂|) = (1, 1, 1)` by a 7-cycle `DCC₁` at `u`, and rotates `Y` from `v`
  to `u` (`adjSpectralRadius_lt_rotateEdges_finset`) while splitting at `u`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph
open scoped Matrix

/-! ### 1. Case 3.2.2 (`partY1 = ∅`, `w ∈ partY2Prime`) -/

section Case322

private lemma case322_partY1_empty {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V) (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hX0p : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty)
    (hY1 : partY1 G (G.neighborFinset u) (Finset.univ \ insert u (G.neighborFinset u)) = ∅) :
    False := by
  classical
  set X := G.neighborFinset u; set Y := Finset.univ \ insert u X
  obtain ⟨x₀, hx₀p⟩ := hX0p
  obtain ⟨hx₀0, w, hwU, hx₀w⟩ := mem_partX0Prime_iff_adj_partY1_union_partY2Prime.mp hx₀p
  have hw2p : w ∈ partY2Prime G X Y := (Finset.mem_union.mp hwU).resolve_left
    (fun h ↦ Finset.notMem_empty w (hY1 ▸ h))
  obtain ⟨hwY, v, hv2c, hvw⟩ := mem_partY2Prime_iff.mp hw2p
  have hslack : (partX0Prime G X Y).card + (partX1 G X).card + 2 * (partX2Center G X).card +
      3 * (partY0 G X Y).card + 2 * (partY0Prime G X Y).card + (partY1 G X Y).card +
      (partY2Prime G X Y).card + (partY2 G X Y).card ≤ 5 :=
    part_eq1_slack_of_partX0Prime_nonempty hDCC1 hconn h5 hspec hx_eig (hx_pos u)
      hx_max hcut hX0s ⟨x₀, hx₀p⟩ (Or.inl hY1)
  have h1leX0p : 1 ≤ (partX0Prime G X Y).card := Finset.card_pos.mpr ⟨x₀, hx₀p⟩
  have h1leX2c : 1 ≤ (partX2Center G X).card := Finset.card_pos.mpr ⟨v, hv2c⟩
  have h1leY2p : 1 ≤ (partY2Prime G X Y).card := Finset.card_pos.mpr ⟨w, hw2p⟩
  have hX1_e : partX1 G X = ∅ := by
    obtain ⟨m, hm⟩ := two_dvd_card_partX1 G X
    exact Finset.card_eq_zero.mp (by omega)
  have hY0_e : partY0 G X Y = ∅ := Finset.card_eq_zero.mp (by omega)
  have hY0p_e : partY0Prime G X Y = ∅ := Finset.card_eq_zero.mp (by omega)
  have hX2c_eq : partX2Center G X = {v} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr hv2c) (by rw [Finset.card_singleton]; omega)).symm
  have hY_union : Y = partY2Prime G X Y ∪ partY2 G X Y := by
    have hU := partY_union_eq G X Y
    rw [hY0_e, hY0p_e, hY1] at hU; simp only [Finset.empty_union] at hU; exact hU.symm
  have hY2_e : partY2 G X Y = ∅ := by
    by_contra hne
    obtain ⟨w', hw'2⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have h1leY2 : 1 ≤ (partY2 G X Y).card := Finset.card_pos.mpr ⟨w', hw'2⟩
    have hX0p_c : (partX0Prime G X Y).card = 1 := by omega
    have hY2p_c : (partY2Prime G X Y).card = 1 := by omega
    have hY2_c : (partY2 G X Y).card = 1 := by omega
    have hX0p_eq : partX0Prime G X Y = {x₀} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hx₀p) (by rw [Finset.card_singleton, hX0p_c])).symm
    have hX0_eq : partX0 G X = {x₀} := (mem_partX0Prime_eq_partX0 hX0s).symm.trans hX0p_eq
    have hY2p_eq : partY2Prime G X Y = {w} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hw2p) (by rw [Finset.card_singleton, hY2p_c])).symm
    have hY2_eq : partY2 G X Y = {w'} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hw'2) (by rw [Finset.card_singleton, hY2_c])).symm
    obtain ⟨hw'Y, p₁, hp₁P2, hp₁w'⟩ := mem_partY2_iff.mp hw'2
    obtain ⟨c, hcC, p₂, hp₂P2, hp₂₁, hdc2, hfc, _, _⟩ :=
      exists_other_pendant_of_mem_partX2PendantTwo
        (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u) hp₁P2
    have hc_eq : c = v := Finset.mem_singleton.mp (hX2c_eq ▸ hcC)
    have hX2_card : (partX2 G X).card = 3 := by
      have hsum := sum_degIn_partX2Center (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u)
      change ∑ c ∈ partX2Center G X, degIn G X c =
        (partX2 G X).card - (partX2Center G X).card at hsum
      have hdc2' : degIn G X v = 2 := hc_eq ▸ hdc2
      rw [hX2c_eq, Finset.sum_singleton, hdc2', Finset.card_singleton] at hsum
      have h32 := three_mul_card_partX2Center_le_card_partX2
        (isP4FreeOn_neighborFinset_of_not_hasDCC1 hDCC1 u)
      change 3 * (partX2Center G X).card ≤ (partX2 G X).card at h32
      rw [hX2c_eq, Finset.card_singleton] at h32; omega
    have hY_c : Y.card = 2 := by
      have hYc : Y.card = (partY0 G X Y).card + (partY0Prime G X Y).card +
          (partY1 G X Y).card + (partY2Prime G X Y).card + (partY2 G X Y).card :=
        card_partY_eq hDCC1 u
      rw [hY0_e, hY0p_e, hY1] at hYc; simp only [Finset.card_empty] at hYc; omega
    have hspec_bd : 3 * (Fintype.card V - 3) ≤
        X.card + 2 * inducedEdgeCount G X + crossEdgeCount G X Y :=
      three_mul_sub_three_le_neighborhood_bound h5 hspec hx_eig (hx_pos u) hx_max
    have hn : Fintype.card V = 1 + (partX0Star G X Y).card + (partX0Prime G X Y).card +
        (partX1 G X).card + (partX2 G X).card + (partX3 G X).card + (partY0 G X Y).card +
        (partY0Prime G X Y).card + (partY1 G X Y).card + (partY2Prime G X Y).card +
        (partY2 G X Y).card := card_eq_one_add_parts hDCC1 u
    have hXcard := card_eq_sum_card_partX G X
    have heX : 2 * inducedEdgeCount G X = (partX1 G X).card + 2 * (partX2 G X).card -
        2 * (partX2Center G X).card + 2 * (partX3 G X).card := two_mul_inducedEdgeCount_X hDCC1 u
    have heXY : crossEdgeCount G X Y = crossEdgeCount G (partX0Prime G X Y) Y +
        crossEdgeCount G (partX1 G X) Y + crossEdgeCount G (partX2 G X) Y :=
      crossEdgeCount_X_Y_eq_of_partX0Star_empty hDCC1 hconn hcut hX0s
    have hX0s_c : (partX0Star G X Y).card = 0 := by
      dsimp only [X, Y]; rw [hX0s, Finset.card_empty]
    have hX0_c : (partX0 G X).card = 1 := by rw [hX0_eq, Finset.card_singleton]
    have hX1_c : (partX1 G X).card = 0 := by rw [hX1_e, Finset.card_empty]
    have hX2c_c : (partX2Center G X).card = 1 := by rw [hX2c_eq, Finset.card_singleton]
    have hY0_c : (partY0 G X Y).card = 0 := by
      dsimp only [X, Y]; rw [hY0_e, Finset.card_empty]
    have hY0p_c : (partY0Prime G X Y).card = 0 := by
      dsimp only [X, Y]; rw [hY0p_e, Finset.card_empty]
    have hY1_c : (partY1 G X Y).card = 0 := by dsimp only [X, Y]; rw [hY1, Finset.card_empty]
    have heX1 : crossEdgeCount G (partX1 G X) Y = 0 := by
      rw [hX1_e, crossEdgeCount_eq_sum_degIn_left]; simp
    have hfc' : X.filter (G.Adj v) = {p₁, p₂} := hc_eq ▸ hfc
    have hvp₁ : G.Adj v p₁ :=
      (Finset.mem_filter.mp (hfc' ▸ Finset.mem_insert_self p₁ {p₂})).2
    have hvp₂ : G.Adj v p₂ :=
      (Finset.mem_filter.mp (hfc' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))).2
    have hnx₀w' : ¬ G.Adj x₀ w' := fun h ↦ by
      have hsub := filter_adj_subset_of_mem_partX2PendantTwo hDCC1 hp₁P2 hp₂P2 hp₂₁
        ⟨v, hv2c, hvp₁.symm, hvp₂.symm⟩ hw'Y hp₁w'
      rcases Finset.mem_insert.mp (hsub (Finset.mem_filter.mpr
          ⟨(mem_partX0_iff.mp hx₀0).1, h.symm⟩)) with hx_eq | hx_eq
      · exact ne_of_mem_partX0_mem_partX2 hx₀0 (mem_partX2PendantTwo_iff.mp hp₁P2).1 hx_eq
      · exact ne_of_mem_partX0_mem_partX2 hx₀0 (mem_partX2PendantTwo_iff.mp hp₂P2).1
          (Finset.mem_singleton.mp hx_eq)
    have hww' : w ≠ w' := by
      have hd := (disjoint_partY hDCC1 u).2.2
      change Disjoint (partY2 G X Y) (partY2Prime G X Y) at hd
      exact fun h ↦ Finset.disjoint_left.mp hd hw'2 (h ▸ hw2p)
    have hY_pair : Y = {w, w'} := by
      have hU := hY_union; rw [hY2p_eq, hY2_eq, Finset.singleton_union] at hU; exact hU
    have heX0_le : crossEdgeCount G (partX0Prime G X Y) Y ≤ 1 := by
      rw [hX0p_eq, crossEdgeCount_eq_sum_degIn_left, Finset.sum_singleton, degIn_apply, hY_pair]
      have hsub : ({w, w'} : Finset V).filter (G.Adj x₀) ⊆ {w} := fun z hz ↦
        Finset.mem_singleton.mpr ((Finset.mem_insert.mp (Finset.mem_filter.mp hz).1).resolve_right
          fun h ↦ hnx₀w' ((Finset.mem_singleton.mp h) ▸ (Finset.mem_filter.mp hz).2))
      exact (Finset.card_le_card hsub).trans (by simp)
    have hX2_sub : partX2Center G X ⊆ partX2 G X := fun _ h ↦ (mem_partX2Center_iff.mp h).1
    have heX2_eq : crossEdgeCount G (partX2 G X) Y =
        crossEdgeCount G (partX2Center G X) Y +
          crossEdgeCount G (partX2 G X \ partX2Center G X) Y := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hX2_sub,
        crossEdgeCount_union_left G Finset.disjoint_sdiff]
    have heX2c : crossEdgeCount G (partX2Center G X) Y =
        crossEdgeCount G (partX2Center G X) (partY2Prime G X Y) ∧
        crossEdgeCount G (partX2Center G X) (partY2Prime G X Y) = (partY2Prime G X Y).card :=
      crossEdgeCount_partX2Center_eq hDCC1 hconn hcut
    have heX2p : crossEdgeCount G (partX2 G X \ partX2Center G X) Y =
        crossEdgeCount G (partX2PendantTwo G X) (partY2 G X Y) ∧
        crossEdgeCount G (partX2PendantTwo G X) (partY2 G X Y) ≤ 2 * (partY2 G X Y).card :=
      crossEdgeCount_partX2_sdiff_center_eq hDCC1 hconn hcut
    have heX2p_eq : crossEdgeCount G (partX2PendantTwo G X) (partY2 G X Y) = 2 := by
      dsimp only [X, Y] at *; omega
    have hp₂w' : G.Adj p₂ w' := by
      by_contra h
      have hsub : (partX2PendantTwo G X).filter (G.Adj w') ⊆ {p₁} := fun z hz ↦ by
        obtain ⟨hzP2, hw'z⟩ := Finset.mem_filter.mp hz
        have hsub0 := filter_adj_subset_of_mem_partX2PendantTwo hDCC1 hp₁P2 hp₂P2 hp₂₁
          ⟨v, hv2c, hvp₁.symm, hvp₂.symm⟩ hw'Y hp₁w'
        rcases Finset.mem_insert.mp (hsub0 (Finset.mem_filter.mpr
            ⟨(mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hzP2).1).1, hw'z⟩)) with rfl | h2
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp h2 ▸ hw'z.symm) h
      have hcard_le : ((partX2PendantTwo G X).filter (G.Adj w')).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      rw [hY2_eq, crossEdgeCount_eq_sum_degIn_right, Finset.sum_singleton, degIn_apply]
        at heX2p_eq
      omega
    have hx₀X := (mem_partX0_iff.mp hx₀0).1
    have hp₁X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hp₁P2).1).1
    have hp₂X := (mem_partX2_iff.mp (mem_partX2PendantTwo_iff.mp hp₂P2).1).1
    have hvX := (mem_partX2_iff.mp (mem_partX2Center_iff.mp hv2c).1).1
    have hup₁ := (G.mem_neighborFinset u p₁).mp hp₁X
    have hup₂ := (G.mem_neighborFinset u p₂).mp hp₂X
    have huv := (G.mem_neighborFinset u v).mp hvX
    have hux₀ := (G.mem_neighborFinset u x₀).mp hx₀X
    have hv_ne_p₁ : v ≠ p₁ := fun h ↦ (mem_partX2PendantTwo_iff.mp hp₁P2).2.1 (h ▸ hv2c)
    have hv_ne_p₂ : v ≠ p₂ := fun h ↦ (mem_partX2PendantTwo_iff.mp hp₂P2).2.1 (h ▸ hv2c)
    have hx₀_ne_v : x₀ ≠ v := ne_of_mem_partX0_mem_partX2Center hx₀0 hv2c
    have hx₀_ne_p₁ : x₀ ≠ p₁ :=
      ne_of_mem_partX0_mem_partX2 hx₀0 (mem_partX2PendantTwo_iff.mp hp₁P2).1
    have hx₀_ne_p₂ : x₀ ≠ p₂ :=
      ne_of_mem_partX0_mem_partX2 hx₀0 (mem_partX2PendantTwo_iff.mp hp₂P2).1
    have hnd : [u, p₁, w', p₂, v, w, x₀].Nodup := nodup_seven_of
      ⟨⟨hup₁.ne, (ne_u_of_mem_Y hw'Y).symm, hup₂.ne, huv.ne, (ne_u_of_mem_Y hwY).symm, hux₀.ne⟩,
       ⟨ne_of_mem_X_mem_Y hp₁X hw'Y, hp₂₁.symm, hv_ne_p₁.symm, ne_of_mem_X_mem_Y hp₁X hwY,
        hx₀_ne_p₁.symm⟩,
       ⟨(ne_of_mem_X_mem_Y hp₂X hw'Y).symm, (ne_of_mem_X_mem_Y hvX hw'Y).symm, hww'.symm,
        (ne_of_mem_X_mem_Y hx₀X hw'Y).symm⟩,
       ⟨hv_ne_p₂.symm, ne_of_mem_X_mem_Y hp₂X hwY, hx₀_ne_p₂.symm⟩,
       ⟨ne_of_mem_X_mem_Y hvX hwY, hx₀_ne_v.symm⟩, (ne_of_mem_X_mem_Y hx₀X hwY).symm⟩
    exact hDCC1 (hasDCC1_cycle7 hnd hup₁ hp₁w' hp₂w'.symm hvp₂.symm hvw hx₀w.symm hux₀.symm
      hv_ne_p₂.symm (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) hup₂ huv)
  -- Now Y₂ = ∅, so Y = Y₂' ⊆ N_G(v) \ insert u X, and |X₀'| + |Y| ≤ 3
  have hY_eq_Y2p : Y = partY2Prime G X Y := by
    have hU := hY_union; rw [hY2_e, Finset.union_empty] at hU; exact hU
  have hY_sub : Y ⊆ G.neighborFinset v \ insert u (G.neighborFinset u) := fun y hy ↦ by
    obtain ⟨hyY, c, hcC, hcy⟩ := mem_partY2Prime_iff.mp (hY_eq_Y2p ▸ hy)
    have hcv : c = v := Finset.mem_singleton.mp (hX2c_eq ▸ hcC)
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v y).mpr (hcv ▸ hcy),
      (Finset.mem_sdiff.mp hyY).2⟩
  let G' : SimpleGraph V := G.rotateEdges u v (Y : Set V)
  have hlt : G.adjSpectralRadius < G'.adjSpectralRadius :=
    adjSpectralRadius_lt_rotateEdges_finset hx_pos hx_eig hY_sub ⟨w, hwY⟩ (hx_max v)
  let A : Set V := (insert u (partX0Prime G X Y ∪ Y) : Finset V)
  let B : Set V := {z : V | z = u ∨ z ∈ partX2 G X ∪ partX3 G X}
  have hinter : (A ∩ B).Subsingleton := fun a ⟨haA, haB⟩ b ⟨hbA, hbB⟩ ↦ by
    have mem_u : ∀ {z : V}, z ∈ A → z ∈ B → z = u := fun {z} hzA hzB ↦
      (Finset.mem_insert.mp hzA).elim id fun hzU ↦ hzB.elim id fun hz23 ↦
        (Finset.mem_union.mp hzU).elim
          (fun hz0 ↦ (Finset.mem_union.mp hz23).elim
            (fun hz2 ↦ False.elim
              (ne_of_mem_partX0_mem_partX2 (partX0Prime_subset_partX0 hz0) hz2 rfl))
            (fun hz3 ↦ False.elim
              (ne_of_mem_partX0_mem_partX3 (partX0Prime_subset_partX0 hz0) hz3 rfl)))
          (fun hzY ↦ (Finset.mem_union.mp hz23).elim
            (fun hz2 ↦ False.elim (ne_of_mem_X_mem_Y (mem_partX2_iff.mp hz2).1 hzY rfl))
            (fun hz3 ↦ False.elim (ne_of_mem_X_mem_Y (mem_partX3_iff.mp hz3).1 hzY rfl)))
    exact (mem_u haA haB).trans (mem_u hbA hbB).symm
  have hcov_AB : ∀ z : V, z ∈ A ∨ z ∈ B := fun z ↦ by
    by_cases hzu : z = u
    · rw [hzu]; exact .inl (Finset.mem_coe.mpr (Finset.mem_insert_self u _))
    · by_cases hzX : z ∈ X
      · have hm := partX_union_eq G X ▸ hzX; simp only [Finset.mem_union] at hm
        rcases hm with ((hz0 | hz1) | hz2) | hz3
        · exact .inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
            ((mem_partX0Prime_eq_partX0 hX0s).symm ▸ hz0))))
        · exact absurd hz1 (hX1_e ▸ Finset.notMem_empty z)
        · exact .inr (.inr (Finset.mem_union_left _ hz2))
        · exact .inr (.inr (Finset.mem_union_right _ hz3))
      · exact .inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
            Finset.mem_insert.not.mpr (not_or.mpr ⟨hzu, hzX⟩)⟩))))
  have hno_cross : ∀ a b : V, a ∈ A → a ∉ B → b ∈ B → b ∉ A → ¬ G'.Adj a b := by
    intro a b haA haB hbB hbA hab
    have haU : a ∈ partX0Prime G X Y ∪ Y := (Finset.mem_insert.mp haA).resolve_left
      fun h ↦ haB (h ▸ .inl rfl)
    have hb23 : b ∈ partX2 G X ∪ partX3 G X := hbB.resolve_left
      fun h ↦ hbA (by rw [h]; exact Finset.mem_coe.mpr (Finset.mem_insert_self u _))
    have hau : a ≠ u := fun h ↦ haB (h ▸ .inl rfl)
    have hbu : b ≠ u := fun h ↦
      hbA (by rw [h]; exact Finset.mem_coe.mpr (Finset.mem_insert_self u _))
    rw [SimpleGraph.rotateEdges_adj] at hab
    rcases hab with ⟨hGab, hndel⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rcases Finset.mem_union.mp haU with ha0 | haY <;>
        rcases Finset.mem_union.mp hb23 with hb2 | hb3
      · exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (partX0Prime_subset_partX0 ha0)).2 b
          (mem_partX2_iff.mp hb2).1 hGab
      · exact degIn_eq_zero_iff.mp (mem_partX0_iff.mp (partX0Prime_subset_partX0 ha0)).2 b
          (mem_partX3_iff.mp hb3).1 hGab
      · by_cases hbv : b = v
        · have hnu : ¬ G.Adj u a := fun h ↦ (Finset.mem_sdiff.mp haY).2
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset u a).mpr h))
          exact hndel (.inr ⟨hbv, haY, hbv ▸ hGab.symm, hau, hnu⟩)
        · by_cases hbP2 : b ∈ partX2PendantTwo G X
          · exact Finset.notMem_empty a (hY2_e ▸ mem_partY2_iff.mpr ⟨haY, b, hbP2, hGab.symm⟩)
          · have hb_notC : b ∉ partX2Center G X :=
              fun h ↦ hbv (Finset.mem_singleton.mp (hX2c_eq ▸ h))
            exact absurd hGab.symm (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX2_sdiff
              hDCC1 hconn hcut (Finset.mem_sdiff.mpr ⟨hb2, Finset.mem_union.not.mpr
                (not_or.mpr ⟨hb_notC, hbP2⟩)⟩)) a haY)
      · exact absurd hGab.symm
          (degIn_eq_zero_iff.mp (degIn_partY_eq_zero_of_mem_partX3 hDCC1 hconn hcut hb3) a haY)
    · exact absurd rfl hau
    · exact absurd rfl hbu
  have hsep : ∀ ⦃a b : V⦄, G'.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B) := fun a b hab ↦ by
    rcases hcov_AB a with haA | haB <;> rcases hcov_AB b with hbA | hbB
    · exact .inl ⟨haA, hbA⟩
    · by_cases haB' : a ∈ B
      · exact .inr ⟨haB', hbB⟩
      · by_cases hbA' : b ∈ A
        · exact .inl ⟨haA, hbA'⟩
        · exact absurd hab (hno_cross a b haA haB' hbB hbA')
    · by_cases hbB' : b ∈ B
      · exact .inr ⟨haB, hbB'⟩
      · by_cases haA' : a ∈ A
        · exact .inl ⟨haA', hbA⟩
        · exact absurd hab.symm (hno_cross b a hbA hbB' haB haA')
    · exact .inr ⟨haB, hbB⟩
  have hA_not : ¬ HasDCC1 (G'.induce A) := by
    have hA_card : Fintype.card A ≤ 4 := by
      have hA_eq : Fintype.card A = (insert u (partX0Prime G X Y ∪ Y)).card := by
        convert Fintype.card_coe (insert u (partX0Prime G X Y ∪ Y))
      have h1 := Finset.card_insert_le u (partX0Prime G X Y ∪ Y)
      have h2 := Finset.card_union_le (partX0Prime G X Y) Y
      have hYc : Y.card = (partY2Prime G X Y).card := congrArg Finset.card hY_eq_Y2p
      omega
    exact not_hasDCC1_of_card_le_four hA_card
  have hB_not : ¬ HasDCC1 (G'.induce B) := fun h ↦ by
    have hB_notY : ∀ z ∈ B, z ∉ Y := fun z hzB hzY ↦ hzB.elim (ne_u_of_mem_Y hzY) fun hz23 ↦
      (Finset.mem_union.mp hz23).elim
        (fun hz2 ↦ ne_of_mem_X_mem_Y (mem_partX2_iff.mp hz2).1 hzY rfl)
        (fun hz3 ↦ ne_of_mem_X_mem_Y (mem_partX3_iff.mp hz3).1 hzY rfl)
    let isoB : G'.induce B ≃g G.induce B :=
      { toEquiv := Equiv.refl B
        map_rel_iff' := fun {a b} ↦ by
          change (G.induce B).Adj a b ↔ (G'.induce B).Adj a b
          rw [induce_adj, induce_adj, SimpleGraph.rotateEdges_adj]
          exact ⟨fun hG ↦ .inl ⟨hG, fun h' ↦ h'.elim
              (fun h1 ↦ hB_notY b.1 b.2 h1.2.1) (fun h2 ↦ hB_notY a.1 a.2 h2.2.1)⟩,
            fun h ↦ h.elim (·.1) fun h' ↦ h'.elim
              (fun h1 ↦ absurd h1.2.1 (hB_notY b.1 b.2))
              (fun h2 ↦ absurd h2.2.1 (hB_notY a.1 a.2))⟩ }
    exact hDCC1 (HasDCC1.of_embedding (.induce B) ((Iso.hasDCC1_iff isoB).mp h))
  have hG'_notDCC1 : ¬ HasDCC1 G' := by
    rw [hasDCC1_iff_of_subsingleton_inter hinter hsep]; exact not_or.mpr ⟨hA_not, hB_not⟩
  exact absurd (@hmax G' _ hG'_notDCC1) (not_le_of_gt hlt)

end Case322

/-! ### 2. Main Section 4 Case 3.2 Elimination Theorem -/

/-- Section 4 Case 3.2 (`\label{double2}`, `main.tex` lines 1010–1071): under maximality and
`dcc1SpectralBound n ≤ ρ(G)`, the case `partX0Star G X Y = ∅` and `(partX0Prime G X Y).Nonempty`
is impossible. -/
theorem case32_partX0Prime_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h5 : 5 ≤ Fintype.card V)
    (hDCC1 : ¬ HasDCC1 G) (hconn : G.Connected)
    (hmax : ∀ (H : SimpleGraph V) (dH : DecidableRel H.Adj),
      ¬ HasDCC1 H → @SimpleGraph.adjSpectralRadius V _ H dH ≤ G.adjSpectralRadius)
    (hspec : dcc1SpectralBound (Fintype.card V) ≤ G.adjSpectralRadius) {x : V → ℝ} {u : V}
    (hx_pos : ∀ i, 0 < x i) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hx_max : ∀ v, x v ≤ x u) (hcut : ∀ v ≠ u, ¬ IsCutVertex G v)
    (hX0s : partX0Star G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅)
    (hX0p : (partX0Prime G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u))).Nonempty) : False := by
  by_cases hY1 : partY1 G (G.neighborFinset u)
      (Finset.univ \ insert u (G.neighborFinset u)) = ∅
  · exact case322_partY1_empty h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0s hX0p hY1
  · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hY1
    by_cases hcom : ∃ v₁ ∈ partX1 G (G.neighborFinset u),
        ∃ v₂ ∈ partX1 G (G.neighborFinset u), G.Adj v₁ v₂ ∧
          ¬ Disjoint ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₁))
            ((Finset.univ \ insert u (G.neighborFinset u)).filter (G.Adj v₂))
    · exact case321_common_Y h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0s hX0p hcom
    · push Not at hcom
      exact case321_disjoint_Y h5 hDCC1 hconn hmax hspec hx_pos hx_eig hx_max hcut hX0s hX0p
        hw hcom

end Papers.arxiv_2406_17820

end
