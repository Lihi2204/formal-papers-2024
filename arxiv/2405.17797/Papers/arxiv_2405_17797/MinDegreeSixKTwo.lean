module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dania Mezher, Moussa Daamouch, "A note on
   the second neighborhood problem for $k$-anti-transitive and $m$-free digraphs",
   arXiv:2405.17797, https://arxiv.org/abs/2405.17797. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17797.MinDegreeSixStepA

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Minimum Out-Degree Six Analysis (`k = 2` Branch, Part II)

This module proves structural lemmas (`|X| = 5` and non-intersection of `R_2` neighborhoods)
and settles the `∀ r ∈ R, 2 ≤ d^+_R(r)` branch for `D.minOutDegree = 6` under
`¬ HasSeymourVertex D` (`not_minOutDegree_eq_six_of_forall_two_le`), using Step A from
`MinDegreeSixStepA.lean` and supporting `MinDegreeBound.lean`.

## Main declarations

- `one_le_secondLayerIn_of_le_four`
- `sdiff_outNeighborIn_subset_secondLayerX`
- `X_ncard_eq_five_of_forall_two_le`
- `exists_not_mem_union_of_R2_two`
- `not_minOutDegree_eq_six_of_forall_two_le`
-/

public section

open Digraph Finset Function

namespace Papers.arxiv_2405_17797

section MinDegreeSixKTwo

variable {V : Type*}

/-- If `d^+_R(u) ∈ {3, 4}` and `2 ≤ d^+_R(x)` for all `x ∈ R`, then `1 ≤ |R₂(u)|`. -/
lemma one_le_secondLayerIn_of_le_four [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} (hR_ge2 : ∀ x ∈ R, 2 ≤ outDegreeIn D R x) {u : V}
    (hu_pos : 1 ≤ outDegreeIn D R u) (hu_le4 : outDegreeIn D R u ≤ 4) :
    1 ≤ (secondLayerIn D R u).ncard := by
  obtain ⟨r₁, hr₁, hle⟩ := exists_adj_R2_bound hD (R := R) (r := u) hu_pos
  have h1 := hR_ge2 r₁ hr₁.2
  omega

/-- For `r' ∈ outNeighborIn D R u` with `outNeighborIn D X r' = X`,
`X \ outNeighborIn D X u ⊆ secondLayerX D v u`. -/
lemma sdiff_outNeighborIn_subset_secondLayerX {D : Digraph V} {v u r' : V}
    (hr' : r' ∈ outNeighborIn D (D.outNeighborSet v) u)
    (hr'X : outNeighborIn D (D.secondOutNeighborSet v) r' = D.secondOutNeighborSet v) :
    D.secondOutNeighborSet v \ outNeighborIn D (D.secondOutNeighborSet v) u ⊆
      secondLayerX D v u := by
  intro z ⟨hzX, hnot⟩
  refine mem_secondLayerX_iff.mpr ⟨hzX, fun huz ↦ hnot ⟨huz, hzX⟩, r', .inl hr', ?_⟩
  exact (mem_outNeighborIn_iff.mp (hr'X.symm ▸ hzX)).1

/-- In `D.minOutDegree = 6` with `∀ r ∈ R, 2 ≤ d^+_R(r)`, we must have `|X| = 5`. -/
lemma X_ncard_eq_five_of_forall_two_le [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hδ : D.minOutDegree = 6)
    (hR_ge2 : ∀ r ∈ D.outNeighborSet v, 2 ≤ outDegreeIn D (D.outNeighborSet v) r) :
    (D.secondOutNeighborSet v).ncard = 5 := by
  classical
  set R := D.outNeighborSet v
  set X := D.secondOutNeighborSet v
  have hRcard : R.ncard = 6 := by rw [← D.outDegree_def, hv, hδ]
  have hv_not : ¬ D.IsSeymourVertex v := fun h ↦ hno ⟨v, h⟩
  have hX_le5 : X.ncard ≤ 5 := by
    have hXdef : D.secondOutDegree v = X.ncard := D.secondOutDegree_def v
    rw [Digraph.isSeymourVertex_iff, hv, hXdef, hδ] at hv_not; omega
  have hsumR_ub : ∑ r ∈ toFinsetUniv R, outDegreeIn D R r ≤ 15 := by
    have h := two_mul_sum_outDegreeIn_le hD R; rw [hRcard] at h; omega
  have hX_ge4 : 4 ≤ X.ncard := by
    by_contra hlt
    have hX_le3 : X.ncard ≤ 3 := by omega
    have hR_ge3 : ∀ r ∈ R, 3 ≤ outDegreeIn D R r := by
      intro r hr
      have h1 : D.minOutDegree ≤ outDegreeIn D R r + outDegreeIn D X r :=
        minOutDegree_le_R_add_X hD hr
      have h2 : outDegreeIn D X r ≤ X.ncard := by
        rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      omega
    have hsum_ge18 : ∑ _r ∈ toFinsetUniv R, 3 ≤ ∑ r ∈ toFinsetUniv R, outDegreeIn D R r :=
      Finset.sum_le_sum fun r hr ↦ hR_ge3 r (mem_toFinsetUniv.mp hr)
    rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard] at hsum_ge18
    omega
  by_contra hne5
  have hX4 : X.ncard = 4 := by omega
  have hmin_eq2 : ∃ r₀ ∈ R, outDegreeIn D R r₀ = 2 := by
    by_contra hno2
    push Not at hno2
    have hR_ge3 : ∀ r ∈ R, 3 ≤ outDegreeIn D R r := fun r hr ↦ by
      have := hR_ge2 r hr; have := hno2 r hr; omega
    have hsum_ge18 : ∑ _r ∈ toFinsetUniv R, 3 ≤ ∑ r ∈ toFinsetUniv R, outDegreeIn D R r :=
      Finset.sum_le_sum fun r hr ↦ hR_ge3 r (mem_toFinsetUniv.mp hr)
    rw [Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard] at hsum_ge18
    omega
  obtain ⟨r₀, hr₀R, hr₀_deg2⟩ := hmin_eq2
  have hr₀_X_eq4 : outDegreeIn D X r₀ = 4 := by
    have h1 : D.minOutDegree ≤ outDegreeIn D R r₀ + outDegreeIn D X r₀ :=
      minOutDegree_le_R_add_X hD hr₀R
    have h2 : outDegreeIn D X r₀ ≤ X.ncard := by
      rw [outDegreeIn_def]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
    omega
  obtain ⟨hr₀_setX, _⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD (hr₀_X_eq4.trans hX4.symm)
  have hr₀_R2 : 2 ≤ (secondLayerIn D R r₀).ncard :=
    two_le_secondLayerIn_of_eq_two hD hR_ge2 hr₀_deg2
  have hm₀ : (secondLayerIn D R r₀).ncard + (reachBackR D v r₀).ncard +
      (secondLayerX D v r₀).ncard + (unionExtOutSet D v (outNeighborIn D X r₀)).ncard + 1 ≤
      outDegreeIn D R r₀ + outDegreeIn D X r₀ := master_bound_R hD hno hr₀R
  rw [hr₀_setX, hr₀_deg2, hr₀_X_eq4] at hm₀
  have hEX_le3 : (unionExtOutSet D v X).ncard ≤ 3 := by omega
  have hsumRX : (∑ z ∈ toFinsetUniv X, outDegreeIn D R z) + D.minOutDegree * D.minOutDegree ≤
      D.minOutDegree * X.ncard + ∑ r ∈ toFinsetUniv R, outDegreeIn D R r :=
    sum_outDegreeIn_R_on_X_le hD hv
  have hsum_tot : X.ncard * D.minOutDegree ≤
      (∑ z ∈ toFinsetUniv X, outDegreeIn D R z) + (∑ z ∈ toFinsetUniv X, outDegreeIn D X z) +
        (∑ z ∈ toFinsetUniv X, extOutDegree D v z) := sum_R_X_ext_ge_mul hD v
  have hsumX_le12 : 2 * ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 12 := by
    have h := two_mul_sum_outDegreeIn_le hD X; rw [hX4] at h; omega
  have hext_ub : ∑ z ∈ toFinsetUniv X, extOutDegree D v z ≤
      X.ncard * (unionExtOutSet D v X).ncard := sum_extOutDegree_le_mul_union D v X
  rw [hδ, hX4] at hsumRX hsum_tot
  rw [hX4] at hext_ub
  omega

/-- Structural lemma on `R_2 = {r ∈ R | d^+_R(r) = 2}`: if `2 ≤ d^+_R(x)` for all `x ∈ R`,
`R_2.Nonempty`, and `|R₂(r)| = 2` for all `r ∈ R_2`, then no `u ∈ R \ R_2` lies in
`⋂_{r ∈ R_2} (N^+_R(r) ∪ R₂(r))`. -/
lemma exists_not_mem_union_of_R2_two [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    {R : Set V} (hR_ge2 : ∀ x ∈ R, 2 ≤ outDegreeIn D R x)
    (hR2_ne : ({r ∈ R | outDegreeIn D R r = 2}).Nonempty)
    (hR2_lay : ∀ r ∈ R, outDegreeIn D R r = 2 → (secondLayerIn D R r).ncard = 2)
    {u : V} (huR : u ∈ R) (hu_ge3 : 3 ≤ outDegreeIn D R u) :
    ∃ r ∈ R, outDegreeIn D R r = 2 ∧ u ∉ outNeighborIn D R r ∪ secondLayerIn D R r := by
  classical
  by_contra h_all
  push Not at h_all
  have hno_adj : ∀ r' ∈ R, outDegreeIn D R r' = 2 → ¬ D.Adj r' u := by
    intro r' hr' hr'_deg hr'u
    have hu_in : u ∈ outNeighborIn D R r' := ⟨hr'u, huR⟩
    have hsing_sdiff : (outNeighborIn D R r' \ {u}).ncard = 1 := by
      have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard (outNeighborIn D R r') {u}
        (Set.toFinite _)
      have hi : outNeighborIn D R r' ∩ {u} = {u} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hu_in)
      rw [hi, Set.ncard_singleton, ← outDegreeIn_def, hr'_deg] at hp
      omega
    obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp hsing_sdiff
    have hc_in : c ∈ outNeighborIn D R r' := (hc_eq ▸ Set.mem_singleton c).1
    have hNr'_eq : outNeighborIn D R r' = {u, c} := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ ?_, ?_⟩
      · by_cases hwu : w = u
        · exact .inl hwu
        · exact .inr (Set.mem_singleton_iff.mp (hc_eq ▸ ⟨hw, hwu⟩))
      · rintro (rfl | rfl) <;> assumption
    have hsub_u : outNeighborIn D R u \ {c} ⊆ secondLayerIn D R r' := by
      intro y ⟨hy, hyc⟩
      refine mem_secondLayerIn_iff.mpr ⟨hy.2, ?_, ?_, u, hu_in, hy.1⟩
      · rintro rfl; exact hD hr'u hy.1
      · intro hr'y
        rcases (hNr'_eq ▸ ⟨hr'y, hy.2⟩ : y ∈ ({u, c} : Set V)) with rfl | rfl
        · exact hD.isLoopless.not_adj_self _ hy.1
        · exact hyc rfl
    have hc_le_lay := Set.ncard_le_ncard hsub_u (Set.toFinite _)
    rw [hR2_lay r' hr' hr'_deg] at hc_le_lay
    have hpart_u := Set.ncard_inter_add_ncard_sdiff_eq_ncard (outNeighborIn D R u) {c}
      (Set.toFinite _)
    have hinter_u_le : (outNeighborIn D R u ∩ {c}).ncard ≤ 1 := by
      have h1 := Set.ncard_le_ncard (Set.inter_subset_right (s := outNeighborIn D R u)
        (t := {c})) (Set.toFinite _)
      rwa [Set.ncard_singleton] at h1
    rw [← outDegreeIn_def] at hpart_u
    have hc_in_u : c ∈ outNeighborIn D R u := by
      have hpos : 0 < (outNeighborIn D R u ∩ {c}).ncard := by omega
      obtain ⟨w, hw1, hw2⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      exact (Set.mem_singleton_iff.mp hw2) ▸ hw1
    have hnot_cu : ¬ D.Adj c u := hD hc_in_u.1
    have hlay_eq_u : secondLayerIn D R r' = outNeighborIn D R u \ {c} := by
      refine (Set.eq_of_subset_of_ncard_le hsub_u ?_ (Set.toFinite _)).symm
      rw [hR2_lay r' hr' hr'_deg]; omega
    have hsub_c : outNeighborIn D R c ⊆ secondLayerIn D R r' := by
      intro y hy
      refine mem_secondLayerIn_iff.mpr ⟨hy.2, ?_, ?_, c, hc_in, hy.1⟩
      · rintro rfl; exact hD hc_in.1 hy.1
      · intro hr'y
        rcases (hNr'_eq ▸ ⟨hr'y, hy.2⟩ : y ∈ ({u, c} : Set V)) with rfl | rfl
        · exact hnot_cu hy.1
        · exact hD.isLoopless.not_adj_self _ hy.1
    have hc_nc := Set.ncard_le_ncard hsub_c (Set.toFinite _)
    rw [← outDegreeIn_def, hR2_lay r' hr' hr'_deg] at hc_nc
    have hcR_ge2 := hR_ge2 c hc_in.2
    have hc_deg2 : outDegreeIn D R c = 2 := by omega
    have hNc_eq : outNeighborIn D R c = secondLayerIn D R r' :=
      Set.eq_of_subset_of_ncard_le hsub_c
        (by rw [← outDegreeIn_def, hc_deg2, hR2_lay r' hr' hr'_deg]) (Set.toFinite _)
    rcases h_all c hc_in.2 hc_deg2 with hcu_1 | hcu_2
    · exact hnot_cu hcu_1.1
    · obtain ⟨_, _, _, y, hy_c, hyu⟩ := mem_secondLayerIn_iff.mp hcu_2
      exact hD (hlay_eq_u ▸ hNc_eq ▸ hy_c).1.1 hyu
  obtain ⟨r, hrR, hr_deg2⟩ := hR2_ne
  obtain ⟨a, b, hab, hNr_eq⟩ := Set.ncard_eq_two.mp (show (outNeighborIn D R r).ncard = 2 by
    rw [← outDegreeIn_def]; exact hr_deg2)
  have ha_in : a ∈ outNeighborIn D R r := hNr_eq ▸ by simp
  have hb_in : b ∈ outNeighborIn D R r := hNr_eq ▸ by simp
  have hstep : ∀ x y : V, x ∈ outNeighborIn D R r → y ∈ outNeighborIn D R r →
      x ≠ y → ¬ D.Adj x y → False := by
    intro x y hx hy hxy hnot
    have hsub_x : outNeighborIn D R x ⊆ secondLayerIn D R r := by
      intro w hw
      refine mem_secondLayerIn_iff.mpr ⟨hw.2, ?_, ?_, x, hx, hw.1⟩
      · rintro rfl; exact hD hx.1 hw.1
      · intro hrw
        have hxm : x ∈ ({a, b} : Set V) := hNr_eq ▸ hx
        have hym : y ∈ ({a, b} : Set V) := hNr_eq ▸ hy
        have hwm : w ∈ ({a, b} : Set V) := hNr_eq ▸ ⟨hrw, hw.2⟩
        rcases hxm with rfl | rfl <;> rcases hym with rfl | rfl <;>
          rcases hwm with rfl | rfl
        all_goals
          first
          | exact absurd rfl hxy
          | exact hD.isLoopless.not_adj_self _ hw.1
          | exact hnot hw.1
    have hx_nc := Set.ncard_le_ncard hsub_x (Set.toFinite _)
    rw [← outDegreeIn_def, hR2_lay r hrR hr_deg2] at hx_nc
    have hxR_ge2 := hR_ge2 x hx.2
    have hx_deg2 : outDegreeIn D R x = 2 := by omega
    have hNx_eq : outNeighborIn D R x = secondLayerIn D R r :=
      Set.eq_of_subset_of_ncard_le hsub_x
        (by rw [← outDegreeIn_def, hx_deg2, hR2_lay r hrR hr_deg2]) (Set.toFinite _)
    rcases h_all r hrR hr_deg2 with hru | hru2
    · exact hno_adj r hrR hr_deg2 hru.1
    · exact hno_adj x hx.2 hx_deg2 (hNx_eq.symm ▸ hru2).1
  by_cases hba : D.Adj b a
  · exact hstep a b ha_in hb_in hab (hD hba)
  · exact hstep b a hb_in ha_in hab.symm hba

/-- Settles the `k = 2` branch (`∀ r ∈ R, 2 ≤ d^+_R(r)`) for `D.minOutDegree = 6`. -/
lemma not_minOutDegree_eq_six_of_forall_two_le [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hno : ¬ HasSeymourVertex D) {v : V} (hv : D.outDegree v = D.minOutDegree)
    (hδ : D.minOutDegree = 6)
    (hR_ge2 : ∀ x ∈ D.outNeighborSet v, 2 ≤ outDegreeIn D (D.outNeighborSet v) x) :
    False := by
  classical
  set R := D.outNeighborSet v
  set X := D.secondOutNeighborSet v
  set EX := unionExtOutSet D v X
  have hRcard : R.ncard = 6 := by rw [← D.outDegree_def, hv, hδ]
  have hXcard : X.ncard = 5 := X_ncard_eq_five_of_forall_two_le hD hno hv hδ hR_ge2
  have hstepA : ∀ r ∈ R, outDegreeIn D R r = 2 → outDegreeIn D X r = 5 :=
    outDegreeIn_X_eq_five_of_R2 hD hno hv hδ hXcard hR_ge2
  have hsumR_ub : ∑ r ∈ toFinsetUniv R, outDegreeIn D R r ≤ 15 := by
    have h := two_mul_sum_outDegreeIn_le hD R; rw [hRcard] at h; omega
  have hsumX_ub : ∑ z ∈ toFinsetUniv X, outDegreeIn D X z ≤ 10 := by
    have h := two_mul_sum_outDegreeIn_le hD X; rw [hXcard] at h; omega
  set R₂ := {r ∈ R | outDegreeIn D R r = 2}
  have hfilt_R2 : (toFinsetUniv R).filter (· ∈ R₂) = toFinsetUniv R₂ := by
    ext r; simp only [Finset.mem_filter, mem_toFinsetUniv, and_iff_right_iff_imp]; exact fun h ↦ h.1
  have hR2_ge3 : 3 ≤ R₂.ncard := by
    have h1 : ∑ _r ∈ toFinsetUniv R, 3 ≤
        ∑ r ∈ toFinsetUniv R, (outDegreeIn D R r + (if r ∈ R₂ then 1 else 0)) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrR := mem_toFinsetUniv.mp hr
      by_cases hr2 : r ∈ R₂
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h), hr2.2]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr2)]
        have := hR_ge2 r hrR
        have : outDegreeIn D R r ≠ 2 := fun h ↦ hr2 ⟨hrR, h⟩
        omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard,
      Finset.sum_boole, Nat.cast_id, hfilt_R2] at h1
    omega
  obtain ⟨r₀, hr₀⟩ : R₂.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hEX_le4 : EX.ncard ≤ 4 := by
    have hr₀X := hstepA r₀ hr₀.1 hr₀.2
    have hr₀_2 : outDegreeIn D R r₀ = 2 := hr₀.2
    obtain ⟨hr₀_setX, _⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD (hr₀X.trans hXcard.symm)
    have h2 : 2 ≤ (secondLayerIn D R r₀).ncard := two_le_secondLayerIn_of_eq_two hD hR_ge2 hr₀.2
    have hm := master_bound_R hD hno hr₀.1
    rw [hr₀_setX] at hm
    change (secondLayerIn D R r₀).ncard + (reachBackR D v r₀).ncard +
      (secondLayerX D v r₀).ncard + EX.ncard + 1 ≤
      outDegreeIn D R r₀ + outDegreeIn D X r₀ at hm
    omega
  by_cases hEX_le3 : EX.ncard ≤ 3
  · have hsumRX_lb : 21 + R₂.ncard ≤ ∑ r ∈ toFinsetUniv R, outDegreeIn D X r := by
      have h1 : ∑ r ∈ toFinsetUniv R, (6 + (if r ∈ R₂ then 1 else 0)) ≤
          ∑ r ∈ toFinsetUniv R, (outDegreeIn D R r + outDegreeIn D X r) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrR := mem_toFinsetUniv.mp hr
        by_cases hr2 : r ∈ R₂
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h), hr2.2, hstepA r hrR hr2.2]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr2)]
          have h2 := minOutDegree_le_R_add_X hD hrR
          change D.minOutDegree ≤ outDegreeIn D R r + outDegreeIn D X r at h2
          omega
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard,
        Finset.sum_boole, Nat.cast_id, hfilt_R2] at h1
      omega
    have hsumRX_ub : ∑ r ∈ toFinsetUniv R, outDegreeIn D X r ≤ 25 := by
      rw [sum_outDegreeIn_eq_sum_inDegreeFrom]
      have hs : ∑ z ∈ toFinsetUniv X, inDegreeFrom D R z ≤
          ∑ z ∈ toFinsetUniv X, (outDegreeIn D X z + 3) :=
        Finset.sum_le_sum fun z hz ↦ by
          have h1 := inDegreeFrom_R_le_X_add_ext hD hv z
          have h2 := extOutDegree_le_unionExtOutSet (D := D) (v := v) (mem_toFinsetUniv.mp hz)
          change inDegreeFrom D R z ≤ outDegreeIn D X z + extOutDegree D v z at h1
          change extOutDegree D v z ≤ EX.ncard at h2
          omega
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv,
        hXcard] at hs
      omega
    have hR2_le4 : R₂.ncard ≤ 4 := by omega
    have hex_u : ∃ u ∈ R, u ∉ R₂ ∧ outDegreeIn D X u ≤ 3 := by
      by_contra hno_u
      push Not at hno_u
      have h1 : ∑ r ∈ toFinsetUniv R, (4 + (if r ∈ R₂ then 1 else 0)) ≤
          ∑ r ∈ toFinsetUniv R, outDegreeIn D X r := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrR := mem_toFinsetUniv.mp hr
        by_cases hr2 : r ∈ R₂
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h), hstepA r hrR hr2.2]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr2)]; exact hno_u r hrR hr2
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard,
        Finset.sum_boole, Nat.cast_id, hfilt_R2] at h1
      omega
    obtain ⟨u, huR, hu_notR2, hu_X_le3⟩ := hex_u
    have hu_R_ge3 : 3 ≤ outDegreeIn D R u := by
      have := hR_ge2 u huR; have : outDegreeIn D R u ≠ 2 := fun h ↦ hu_notR2 ⟨huR, h⟩; omega
    have hu_R_le4 : outDegreeIn D R u ≤ 4 := by
      by_contra hgt4
      have h1 : ∑ r ∈ toFinsetUniv R, (3 + (if r = u then 2 else 0)) ≤
          ∑ r ∈ toFinsetUniv R, (outDegreeIn D R r + (if r ∈ R₂ then 1 else 0)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrR := mem_toFinsetUniv.mp hr
        by_cases hru : r = u
        · subst hru
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hu_notR2)]
          omega
        · by_cases hr2 : r ∈ R₂
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hru),
              ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h), hr2.2]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hru),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hr2)]
            have := hR_ge2 r hrR; have : outDegreeIn D R r ≠ 2 := fun h ↦ hr2 ⟨hrR, h⟩; omega
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv, hRcard,
        Finset.sum_ite_eq', mem_toFinsetUniv, huR, ite_true, Finset.sum_boole, Nat.cast_id,
        hfilt_R2] at h1
      omega
    have hu_inter_ne : (outNeighborIn D R u ∩ R₂).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hdisj : Disjoint (outNeighborIn D R u) R₂ := Set.disjoint_iff_inter_eq_empty.mpr hemp
      have hsub : outNeighborIn D R u ∪ R₂ ⊆ R \ {u} := by
        rintro x (hx | hx)
        · exact ⟨hx.2, (hD.isLoopless.ne_of_adj hx.1).symm⟩
        · exact ⟨hx.1, fun heq ↦ hu_notR2 (heq ▸ hx)⟩
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← outDegreeIn_def] at hc
      have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {u} (Set.toFinite _)
      rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr huR), Set.ncard_singleton,
        hRcard] at hp
      omega
    obtain ⟨r', hr'_in, hr'_R2⟩ := hu_inter_ne
    have hr'_X5 := hstepA r' hr'_R2.1 hr'_R2.2
    obtain ⟨hr'_setX, _⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD (hr'_X5.trans hXcard.symm)
    have hX2_ge : 5 ≤ (secondLayerX D v u).ncard + outDegreeIn D X u := by
      have hc := Set.ncard_le_ncard (sdiff_outNeighborIn_subset_secondLayerX hr'_in hr'_setX)
        (Set.toFinite _)
      have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard X (outNeighborIn D X u) (Set.toFinite _)
      have hi : X ∩ outNeighborIn D X u = outNeighborIn D X u :=
        Set.inter_eq_right.mpr fun _ h ↦ h.2
      rw [hi, ← outDegreeIn_def, hXcard] at hp
      change (X \ outNeighborIn D X u).ncard ≤ (secondLayerX D v u).ncard at hc
      omega
    have hu_lay_pos : 1 ≤ (secondLayerIn D R u).ncard :=
      one_le_secondLayerIn_of_le_four hD hR_ge2 (by omega) hu_R_le4
    have hm_u := master_bound_R hD hno huR
    have hEu_ub : 7 + (unionExtOutSet D v (outNeighborIn D X u)).ncard ≤
        outDegreeIn D R u + 2 * outDegreeIn D X u := by
      change (secondLayerIn D R u).ncard + (reachBackR D v u).ncard +
        (secondLayerX D v u).ncard + (unionExtOutSet D v (outNeighborIn D X u)).ncard + 1 ≤
        outDegreeIn D R u + outDegreeIn D X u at hm_u
      omega
    have h_ub_sum : ∀ k m : ℕ, (unionExtOutSet D v (outNeighborIn D X u)).ncard ≤ k →
        k + m = 3 → ∑ r ∈ toFinsetUniv R, outDegreeIn D X r + outDegreeIn D X u * m ≤ 25 := by
      intro k m hk hkm
      rw [sum_outDegreeIn_eq_sum_inDegreeFrom]
      have hs : ∑ z ∈ toFinsetUniv X, (inDegreeFrom D R z +
            (if z ∈ outNeighborIn D X u then m else 0)) ≤
          ∑ z ∈ toFinsetUniv X, (outDegreeIn D X z + 3) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        have hzX := mem_toFinsetUniv.mp hz
        have h1 := inDegreeFrom_R_le_X_add_ext hD hv z
        change inDegreeFrom D R z ≤ outDegreeIn D X z + extOutDegree D v z at h1
        by_cases hzu : z ∈ outNeighborIn D X u
        · have h2 := extOutDegree_le_unionExtOutSet (D := D) (v := v) hzu
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzu h)]; omega
        · have h2 := extOutDegree_le_unionExtOutSet (D := D) (v := v) hzX
          change extOutDegree D v z ≤ EX.ncard at h2
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzu)]; omega
      have hsum_ite : ∑ z ∈ toFinsetUniv X, (if z ∈ outNeighborIn D X u then m else 0) =
          outDegreeIn D X u * m := by
        have hfilt_eq : (toFinsetUniv X).filter (· ∈ outNeighborIn D X u) =
            toFinsetUniv (outNeighborIn D X u) := by
          ext z; simp only [Finset.mem_filter, mem_toFinsetUniv, and_iff_right_iff_imp]
          exact fun h ↦ h.2
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hfilt_eq, card_toFinsetUniv,
          ← outDegreeIn_def]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ite, Finset.sum_const,
        smul_eq_mul, card_toFinsetUniv, hXcard] at hs
      omega
    rcases (show outDegreeIn D R u = 3 ∨ (outDegreeIn D R u = 4 ∧ outDegreeIn D X u = 2) ∨
        (outDegreeIn D R u = 4 ∧ outDegreeIn D X u = 3) by
      have h2 := minOutDegree_le_R_add_X hD huR
      change D.minOutDegree ≤ outDegreeIn D R u + outDegreeIn D X u at h2
      omega) with hu3 | ⟨hu4, huX2⟩ | ⟨hu4, huX3⟩
    · have huX3 : outDegreeIn D X u = 3 := by
        have h2 := minOutDegree_le_R_add_X hD huR
        change D.minOutDegree ≤ outDegreeIn D R u + outDegreeIn D X u at h2
        omega
      have hbad := h_ub_sum 2 1 (by omega) rfl
      omega
    · have hbad := h_ub_sum 1 2 (by omega) rfl
      omega
    · have hR2_eq4 : R₂.ncard = 4 := by
        have h1 : ∑ r ∈ toFinsetUniv R, (3 + (if r = u then 1 else 0)) ≤
            ∑ r ∈ toFinsetUniv R, (outDegreeIn D R r + (if r ∈ R₂ then 1 else 0)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrR := mem_toFinsetUniv.mp hr
          by_cases hru : r = u
          · subst hru
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hu_notR2)]
            omega
          · by_cases hr2 : r ∈ R₂
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hru),
                ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h), hr2.2]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hru),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hr2)]
              have := hR_ge2 r hrR; have : outDegreeIn D R r ≠ 2 := fun h ↦ hr2 ⟨hrR, h⟩; omega
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv,
          hRcard, Finset.sum_ite_eq', mem_toFinsetUniv, huR, ite_true, Finset.sum_boole,
          Nat.cast_id, hfilt_R2] at h1
        omega
      have hex_u' : ∃ u' ∈ R, u' ≠ u ∧ u' ∉ R₂ := by
        by_contra hno_u'
        push Not at hno_u'
        have hsub : R \ {u} ⊆ R₂ := fun x ⟨hxR, hxu⟩ ↦ hno_u' x hxR hxu
        have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
        have hp := Set.ncard_inter_add_ncard_sdiff_eq_ncard R {u} (Set.toFinite _)
        rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr huR), Set.ncard_singleton,
          hRcard] at hp
        omega
      obtain ⟨u', hu'R, hu'_ne, hu'_notR2⟩ := hex_u'
      have hu'_R3 : outDegreeIn D R u' = 3 := by
        have h1 : ∑ r ∈ toFinsetUniv R, (2 + (if r = u then 2 else 0) +
              (if r = u' then outDegreeIn D R u' - 2 else 0)) ≤
            ∑ r ∈ toFinsetUniv R, outDegreeIn D R r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrR := mem_toFinsetUniv.mp hr
          by_cases hru : r = u
          · rw [hru, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hu'_ne.symm)]
            omega
          · by_cases hru' : r = u'
            · have := hR_ge2 u' hu'R
              rw [hru', ite_eq_right_iff.mpr (fun h ↦ absurd h (hru' ▸ hru)),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
              omega
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hru),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hru')]
              have := hR_ge2 r hrR; omega
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_toFinsetUniv,
          hRcard, Finset.sum_ite_eq', mem_toFinsetUniv, huR, hu'R, ite_true] at h1
        have := hR_ge2 u' hu'R
        have : outDegreeIn D R u' ≠ 2 := fun h ↦ hu'_notR2 ⟨hu'R, h⟩
        omega
      have hu'_X3 : 3 ≤ outDegreeIn D X u' := by
        have h2 := minOutDegree_le_R_add_X hD hu'R
        change D.minOutDegree ≤ outDegreeIn D R u' + outDegreeIn D X u' at h2
        omega
      have hbad_sum : ∑ r ∈ toFinsetUniv R, ((if r ∈ R₂ then 5 else 0) +
            (if r = u then 3 else 0) + (if r = u' then 3 else 0)) ≤
          ∑ r ∈ toFinsetUniv R, outDegreeIn D X r := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrR := mem_toFinsetUniv.mp hr
        by_cases hr2 : r ∈ R₂
        · have hru : r ≠ u := fun h ↦ hu_notR2 (h ▸ hr2)
          have hru' : r ≠ u' := fun h ↦ hu'_notR2 (h ▸ hr2)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hru),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hru'), hstepA r hrR hr2.2]
        · by_cases hru : r = u
          · subst hru
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr2),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hu'_ne.symm), huX3]
          · by_cases hru' : r = u'
            · subst hru'
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr2),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hru),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
              omega
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr2),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hru),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hru')]
              omega
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_toFinsetUniv, huR, hu'R,
        ite_true] at hbad_sum
      have hsum_5 : ∑ r ∈ toFinsetUniv R, (if r ∈ R₂ then 5 else 0) = 5 * R₂.ncard := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hfilt_R2, card_toFinsetUniv,
          mul_comm]
      rw [hsum_5] at hbad_sum
      omega
  · have hEX_eq4 : EX.ncard = 4 := by omega
    have hR2_prop : ∀ r ∈ R, outDegreeIn D R r = 2 →
        (secondLayerIn D R r).ncard = 2 ∧ reachBackR D v r = ∅ ∧
          outNeighborIn D X r = X ∧ inDegreeFrom D X r = 0 := by
      intro r hrR hr2
      have hrX := hstepA r hrR hr2
      obtain ⟨hr_setX, hr_in0⟩ := outNeighborIn_eq_and_inDegreeFrom_zero hD (hrX.trans hXcard.symm)
      have hlay_ge2 := two_le_secondLayerIn_of_eq_two hD hR_ge2 hr2
      have hm := master_bound_R hD hno hrR
      rw [hr_setX] at hm
      change (secondLayerIn D R r).ncard + (reachBackR D v r).ncard +
        (secondLayerX D v r).ncard + EX.ncard + 1 ≤
        outDegreeIn D R r + outDegreeIn D X r at hm
      exact ⟨by omega, (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega), hr_setX, hr_in0⟩
    have hinR_all0 : ∀ u ∈ R, inDegreeFrom D X u = 0 := by
      intro u huR
      by_cases hu2 : outDegreeIn D R u = 2
      · exact (hR2_prop u huR hu2).2.2.2
      · have hu_ge3 : 3 ≤ outDegreeIn D R u := by have := hR_ge2 u huR; omega
        obtain ⟨r, hrR, hr2, hu_not⟩ := exists_not_mem_union_of_R2_two hD hR_ge2 ⟨r₀, hr₀⟩
          (fun r hr h ↦ (hR2_prop r hr h).1) huR hu_ge3
        obtain ⟨_, hrb_emp, hr_setX, _⟩ := hR2_prop r hrR hr2
        rw [inDegreeFrom_def, Set.ncard_eq_zero (Set.toFinite _)]
        ext z
        simp only [mem_inNeighborFrom_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzX hzu
        have hne : u ≠ r := fun h ↦ by subst h; exact hu2 hr2
        exact Set.notMem_empty u (hrb_emp ▸ mem_reachBackR_iff.mpr ⟨huR, hne,
          fun hru ↦ hu_not (.inl ⟨hru, huR⟩), fun hu2' ↦ hu_not (.inr hu2'),
          z, hr_setX.symm ▸ hzX, hzu⟩)
    have hzR0 : ∀ z ∈ X, outDegreeIn D R z = 0 := by
      have hsum0 : ∑ z ∈ toFinsetUniv X, outDegreeIn D R z = 0 := by
        rw [sum_outDegreeIn_eq_sum_inDegreeFrom]
        exact Finset.sum_eq_zero fun w hw ↦ hinR_all0 w (mem_toFinsetUniv.mp hw)
      intro z hz
      exact (Finset.sum_eq_zero_iff.mp hsum0) z (mem_toFinsetUniv.mpr hz)
    exact contradiction_of_all_outDegreeIn_R_zero_six hD hno hδ hXcard hEX_le4 hzR0

end MinDegreeSixKTwo

end Papers.arxiv_2405_17797
